module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu, "Lower Bounds for Set-Blocked
   Clauses Proofs", lipics-stacs-2024-59, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.59.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_stacs_2024_59.ERNormalization
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cook's Polynomial-Size Extended Resolution Proof for Unary PHP

Formalizes Cook's polynomial-size extended resolution (`ER`) refutation of the unary pigeonhole
principle `PHP_{m+1}^m` parameterized by an arbitrary variable-injective literal table `L`.
Used as Stage 2 of the polynomial-size `ER` upper bound for the bit pigeonhole principle
`BPHPNat k`.

## Main definitions

* `unaryPigeonClause`, `unaryHoleClause`, `unaryPHP`: unary pigeonhole principle over a literal
  table `L : ℕ → ℕ → Literal ℕ`.
* `VarTableInj`: distinct-variable injectivity condition on `L`.
* `ChainSteps`: sequence of valid pure resolution (`IsResolvent`) derivation steps.

## Main results

* `unaryPHP_er_refutation`: every formula `Γ` containing `unaryPHP m L` (with variables `< nextVar`)
  admits an `ER` refutation `(steps, added)` with `(extFormula steps).card + added.length ≤
  16 * (m + 1) ^ 4`.
-/

public section

namespace Papers.lipics_stacs_2024_59

open Cslib.Logic.PL

/-! ### Helper combinators for extension sequences and pure resolution chains -/

theorem isExtSeq_append {V : Type*} [DecidableEq V] {Γ : ClauseSet V}
    {s₁ s₂ : List (V × Literal V × Literal V)}
    (h1 : IsExtSeq Γ s₁) (h2 : IsExtSeq (Γ ∪ extFormula s₁) s₂) :
    IsExtSeq Γ (s₁ ++ s₂) := by
  induction s₁ generalizing Γ with
  | nil => simpa [extFormula_nil] using h2
  | cons s rest ih =>
    rcases s with ⟨x, p, q⟩
    rcases h1 with ⟨hx, hxp, hxq, hpq, hrest⟩
    refine ⟨hx, hxp, hxq, hpq, ih hrest ?_⟩
    simpa [extFormula_cons, Finset.union_assoc] using h2

theorem extFormula_append {V : Type*} [DecidableEq V]
    (s₁ s₂ : List (V × Literal V × Literal V)) :
    extFormula (s₁ ++ s₂) = extFormula s₁ ∪ extFormula s₂ := by
  induction s₁ with
  | nil => simp [extFormula_nil]
  | cons s rest ih =>
    rcases s with ⟨x, p, q⟩
    simp [extFormula_cons, ih, Finset.union_assoc]

theorem isExtSeq_of_subset {V : Type*} [DecidableEq V] {Γ Δ : ClauseSet V}
    (hsub : Γ ⊆ Δ) {steps : List (V × Literal V × Literal V)}
    (h : IsExtSeq Δ steps) : IsExtSeq Γ steps := by
  induction steps generalizing Γ Δ with
  | nil => trivial
  | cons s rest ih =>
    rcases s with ⟨x, p, q⟩
    rcases h with ⟨hx, hxp, hxq, hpq, hrest⟩
    refine ⟨fun hxΓ => hx (formulaVars_mono hsub hxΓ), hxp, hxq, hpq,
      ih (Finset.union_subset_union_left hsub) hrest⟩

theorem isResolvent_resolve_general {V : Type*} [DecidableEq V] {Γ : ClauseSet V}
    {C₁ C₂ R : Finset (Literal V)} (hC₁ : C₁ ∈ Γ) (hC₂ : C₂ ∈ Γ)
    (l : Literal V) (hl₁ : l ∈ C₁) (hl₂ : l.negate ∈ C₂)
    (hR : IsClause R) (hReq : R = C₁.erase l ∪ C₂.erase l.negate) :
    IsResolvent Γ R := by
  rcases l with ⟨v, b⟩
  cases b
  · exact ⟨hR, C₂, hC₂, C₁, hC₁, v, by simpa [Std.Sat.Literal.negate] using hl₂, hl₁,
      by rw [hReq, Finset.union_comm]; simp [Std.Sat.Literal.negate]⟩
  · exact ⟨hR, C₁, hC₁, C₂, hC₂, v, hl₁, by simpa [Std.Sat.Literal.negate] using hl₂, hReq⟩

theorem isClause_of_sub_nontaut {V : Type*} {C : Finset (Literal V)}
    (h : ∀ l₁ ∈ C, ∀ l₂ ∈ C, l₁.negate ≠ l₂) : IsClause C := by
  rintro ⟨l, hl, hnl⟩
  exact h l hl l.negate hnl rfl

/-- A list of clauses each derived by pure binary resolution (`IsResolvent`) from `Φ` and prior
clauses in the list. Because no weakening is used, no new variables are ever introduced. -/
@[expose] def ChainSteps {V : Type*} [DecidableEq V] (Φ : ClauseSet V)
    (cs : List (Finset (Literal V))) : Prop :=
  ∀ t (ht : t < cs.length), IsResolvent (addClauses Φ (cs.take t)) (cs[t]'ht)

theorem chainSteps_nil {V : Type*} [DecidableEq V] (Φ : ClauseSet V) :
    ChainSteps Φ [] := fun _ ht => by simp at ht

theorem chainSteps_singleton {V : Type*} [DecidableEq V] {Φ : ClauseSet V}
    {C : Finset (Literal V)} (h : IsResolvent Φ C) : ChainSteps Φ [C] := by
  intro t ht
  simp only [List.length_singleton] at ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa [addClauses_nil] using h

theorem chainSteps_mono {V : Type*} [DecidableEq V] {Φ Ψ : ClauseSet V}
    (hsub : Φ ⊆ Ψ) {cs : List (Finset (Literal V))} (h : ChainSteps Φ cs) :
    ChainSteps Ψ cs := by
  intro t ht
  refine isResolvent_mono ?_ (h t ht)
  intro D hD
  rw [addClauses_eq_union, Finset.mem_union] at hD ⊢
  exact hD.imp (fun hΦ => hsub hΦ) id

theorem chainSteps_append {V : Type*} [DecidableEq V] {Φ : ClauseSet V}
    {cs₁ cs₂ : List (Finset (Literal V))}
    (h1 : ChainSteps Φ cs₁) (h2 : ChainSteps (addClauses Φ cs₁) cs₂) :
    ChainSteps Φ (cs₁ ++ cs₂) := by
  intro t ht
  by_cases hlt : t < cs₁.length
  · rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    exact h1 t hlt
  · have hj : t - cs₁.length < cs₂.length := by rw [List.length_append] at ht; omega
    have hle : cs₁.length ≤ t := Nat.le_of_not_lt hlt
    rw [List.take_append, List.take_of_length_le hle, List.getElem_append_right hle]
    have hadd : addClauses Φ (cs₁ ++ cs₂.take (t - cs₁.length)) =
        addClauses (addClauses Φ cs₁) (cs₂.take (t - cs₁.length)) := by
      rw [addClauses_eq_union, addClauses_eq_union, addClauses_eq_union, List.toFinset_append,
        Finset.union_assoc]
    rw [hadd]
    exact h2 (t - cs₁.length) hj

theorem chainSteps_range_map (m : ℕ) (P : ℕ → Finset (Literal ℕ)) (Φ : ClauseSet ℕ)
    (hP0 : P 0 ∈ Φ)
    (hstep : ∀ j < m, ∀ Ψ, P j ∈ Ψ → Φ ⊆ Ψ → IsResolvent Ψ (P (j + 1))) :
    ChainSteps Φ ((List.range m).map fun j => P (j + 1)) := by
  intro t ht
  rw [List.length_map, List.length_range] at ht
  rw [List.getElem_map, List.getElem_range]
  refine hstep t ht _ ?_ (fun D hD => mem_addClauses.2 (Or.inl hD))
  cases t with
  | zero => simpa [addClauses_nil] using hP0
  | succ s =>
    rw [mem_addClauses]
    right
    rw [List.mem_take_iff_getElem]
    exact ⟨s, by simp; omega, by simp⟩

theorem litSetVars_isResolvent_sub {V : Type*} [DecidableEq V] {Γ : ClauseSet V}
    {C : Finset (Literal V)} {S : Finset V}
    (hΓ : ∀ D ∈ Γ, litSetVars D ⊆ S) (h : IsResolvent Γ C) :
    litSetVars C ⊆ S := by
  rcases h with ⟨_, C₁, h₁, C₂, h₂, _, _, _, rfl⟩
  intro u hu
  rw [litSetVars_union, Finset.mem_union] at hu
  rcases hu with hu | hu
  · exact hΓ C₁ h₁ (litSetVars_mono (Finset.erase_subset _ _) hu)
  · exact hΓ C₂ h₂ (litSetVars_mono (Finset.erase_subset _ _) hu)

theorem formulaVars_addClauses_chainSteps_lt {Φ : ClauseSet ℕ}
    {cs : List (Finset (Literal ℕ))} {bound : ℕ}
    (hΦ : ∀ v ∈ formulaVars Φ, v < bound) (hcs : ChainSteps Φ cs) :
    ∀ v ∈ formulaVars (addClauses Φ cs), v < bound := by
  have htake : ∀ n ≤ cs.length, ∀ v ∈ formulaVars (addClauses Φ (cs.take n)), v < bound := by
    intro n
    induction n with
    | zero =>
      intro _ v hv
      simpa [addClauses_nil] using hΦ v hv
    | succ k ih =>
      intro hk v hv
      have hk_lt : k < cs.length := by omega
      have hprev := ih (by omega)
      have hres := hcs k hk_lt
      have hC_sub : litSetVars (cs[k]'hk_lt) ⊆ Finset.range bound :=
        litSetVars_isResolvent_sub
          (fun D hD u hu =>
            Finset.mem_range.2 (hprev u (mem_formulaVars.2 ⟨D, hD, mem_litSetVars.1 hu⟩)))
          hres
      rw [List.take_succ_eq_append_getElem hk_lt] at hv
      rw [addClauses_eq_union, List.toFinset_append, List.toFinset_cons, List.toFinset_nil] at hv
      rw [mem_formulaVars] at hv
      rcases hv with ⟨D, hD, hvD⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hD
      rcases hD with hDΦ | hDtake | rfl
      · exact hΦ v (mem_formulaVars.2 ⟨D, hDΦ, hvD⟩)
      · exact hprev v (mem_formulaVars.2 ⟨D,
          addClauses_eq_union Φ (cs.take k) ▸ Finset.mem_union_right _ hDtake, hvD⟩)
      · exact Finset.mem_range.1 (hC_sub (mem_litSetVars.2 hvD))
  simpa using htake cs.length le_rfl

theorem isResProof_of_chainSteps {V : Type*} [DecidableEq V] {Φ : ClauseSet V}
    {cs rest : List (Finset (Literal V))}
    (hcs : ChainSteps Φ cs) (hrest : IsResProof (addClauses Φ cs) rest) :
    IsResProof Φ (cs ++ rest) :=
  isClauseProof_append (fun i hi => Or.inl (hcs i hi)) hrest

/-! ### Unary pigeonhole principle over a literal table -/

/-- Pigeon clause `{L x h | h < m}` for unary PHP. -/
@[expose] def unaryPigeonClause (m : ℕ) (L : ℕ → ℕ → Literal ℕ) (x : ℕ) :
    Finset (Literal ℕ) :=
  (Finset.range m).image fun h => L x h

/-- Hole clause `{(L x h).negate, (L y h).negate}` for unary PHP. -/
@[expose] def unaryHoleClause (L : ℕ → ℕ → Literal ℕ) (x y h : ℕ) :
    Finset (Literal ℕ) :=
  {(L x h).negate, (L y h).negate}

/-- Unary pigeonhole principle `PHP_{m+1}^m` over a literal table `L`. -/
@[expose] def unaryPHP (m : ℕ) (L : ℕ → ℕ → Literal ℕ) : ClauseSet ℕ :=
  ((Finset.range (m + 1)).image fun x => unaryPigeonClause m L x) ∪
  (((Finset.range (m + 1)).product (Finset.range (m + 1))).filter (fun p => p.1 ≠ p.2)).biUnion
    fun p => (Finset.range m).image fun h => unaryHoleClause L p.1 p.2 h

theorem mem_unaryPigeonClause {m : ℕ} {L : ℕ → ℕ → Literal ℕ} {x : ℕ} {l : Literal ℕ} :
    l ∈ unaryPigeonClause m L x ↔ ∃ h < m, L x h = l := by
  simp [unaryPigeonClause, Finset.mem_image, Finset.mem_range]

theorem unaryHoleClause_eq (L : ℕ → ℕ → Literal ℕ) (x y h : ℕ) :
    unaryHoleClause L x y h = {(L x h).negate, (L y h).negate} := rfl

theorem mem_unaryPHP {m : ℕ} {L : ℕ → ℕ → Literal ℕ} {C : Finset (Literal ℕ)} :
    C ∈ unaryPHP m L ↔
      (∃ x < m + 1, unaryPigeonClause m L x = C) ∨
      ∃ x < m + 1, ∃ y < m + 1, x ≠ y ∧ ∃ h < m, unaryHoleClause L x y h = C := by
  simp only [unaryPHP, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_biUnion,
    Finset.mem_filter, Prod.exists]
  constructor
  · rintro (h | ⟨x, y, ⟨hxy_prod, hxy⟩, h, hh, rfl⟩)
    · exact Or.inl h
    · rcases Finset.mem_product.1 hxy_prod with ⟨hx, hy⟩
      exact Or.inr ⟨x, Finset.mem_range.1 hx, y, Finset.mem_range.1 hy, hxy, h, hh, rfl⟩
  · rintro (h | ⟨x, hx, y, hy, hxy, h, hh, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, y, ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hx, Finset.mem_range.2 hy⟩,
        hxy⟩, h, hh, rfl⟩

theorem mem_unaryPHP_pigeon {m : ℕ} {L : ℕ → ℕ → Literal ℕ} {x : ℕ} (hx : x < m + 1) :
    unaryPigeonClause m L x ∈ unaryPHP m L :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, Finset.mem_range.2 hx, rfl⟩)

theorem mem_unaryPHP_hole {m : ℕ} {L : ℕ → ℕ → Literal ℕ} {x y h : ℕ}
    (hx : x < m + 1) (hy : y < m + 1) (hxy : x ≠ y) (hh : h < m) :
    unaryHoleClause L x y h ∈ unaryPHP m L := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(x, y), ?_, ?_⟩)
  · simp [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hx, hy, hxy]
  · exact Finset.mem_image.2 ⟨h, Finset.mem_range.2 hh, rfl⟩

/-- Injectivity condition on the variables of `L` for `x < m + 1`, `h < m`. -/
@[expose] def VarTableInj (m : ℕ) (L : ℕ → ℕ → Literal ℕ) : Prop :=
  ∀ x₁ < m + 1, ∀ h₁ < m, ∀ x₂ < m + 1, ∀ h₂ < m,
    (L x₁ h₁).1 = (L x₂ h₂).1 → x₁ = x₂ ∧ h₁ = h₂

/-! ### Deriving new pigeon and hole clauses in Cook's reduction -/

/-- Derive `{L'(i, j) | j < m}` from `unaryPHP (m + 1) L` and the extension clauses defining
`a(i, j) = L i m ∧ L (m+1) j` and `(L'(i, j)).negate = ¬ L i j ∧ ¬ a(i, j)`. -/
private theorem derive_new_pigeon {m : ℕ} {L : ℕ → ℕ → Literal ℕ}
    (hinj : VarTableInj (m + 1) L)
    (aVar bVar : ℕ → ℕ → ℕ)
    (ha_fresh : ∀ i j, i < m + 1 → j < m →
      (∀ x < m + 2, ∀ h < m + 1, aVar i j ≠ (L x h).1) ∧
      (∀ i' j', i' < m + 1 → j' < m → (aVar i j = aVar i' j' → i = i' ∧ j = j')) ∧
      (∀ i' j', aVar i j ≠ bVar i' j'))
    (hb_fresh : ∀ i j, i < m + 1 → j < m →
      (∀ x < m + 2, ∀ h < m + 1, bVar i j ≠ (L x h).1) ∧
      (∀ i' j', i' < m + 1 → j' < m → (bVar i j = bVar i' j' → i = i' ∧ j = j')))
    {Φ : ClauseSet ℕ} (hphp : unaryPHP (m + 1) L ⊆ Φ)
    (ha_mem : ∀ i < m + 1, ∀ j < m,
      {(aVar i j, true), (L i m).negate, (L (m + 1) j).negate} ∈ Φ)
    (hb1_mem : ∀ i < m + 1, ∀ j < m,
      {(bVar i j, false), (L i j).negate} ∈ Φ)
    (hb2_mem : ∀ i < m + 1, ∀ j < m,
      {(bVar i j, false), (aVar i j, false)} ∈ Φ)
    {i : ℕ} (hi : i < m + 1) :
    let L' : ℕ → ℕ → Literal ℕ := fun x h => (bVar x h, false)
    ∃ cs : List (Finset (Literal ℕ)),
      ChainSteps Φ cs ∧
      unaryPigeonClause m L' i ∈ addClauses Φ cs ∧
      cs.length ≤ 3 * m + 3 := by
  intro L'
  let C₀ : Finset (Literal ℕ) :=
    ((Finset.range m).image fun j => L (m + 1) j) ∪ {(L i m).negate}
  have hL_not_neg : ∀ x₁ < m + 2, ∀ h₁ < m + 1, ∀ x₂ < m + 2, ∀ h₂ < m + 1,
      (x₁, h₁) ≠ (x₂, h₂) → (L x₁ h₁).1 ≠ (L x₂ h₂).1 := by
    intro x₁ hx₁ h₁ hh₁ x₂ hx₂ h₂ hh₂ hne heq
    rcases hinj x₁ hx₁ h₁ hh₁ x₂ hx₂ h₂ hh₂ heq with ⟨rfl, rfl⟩
    exact hne rfl
  have hneg_ne : ∀ l : Literal ℕ, l.negate ≠ l := fun ⟨_, b⟩ => by
    cases b <;> simp [Std.Sat.Literal.negate]
  have fst_neg : ∀ l : Literal ℕ, l.negate.1 = l.1 := fun ⟨_, _⟩ => rfl
  have hf_fst_ne : ∀ {l₁ l₂ : Literal ℕ}, l₁.1 ≠ l₂.1 → l₁.negate ≠ l₂ := by
    intro ⟨_, _⟩ ⟨_, _⟩ hne heq
    apply hne
    simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq
  have hC₀_clause : IsClause C₀ := by
    apply isClause_of_sub_nontaut
    intro l₁ hl₁ l₂ hl₂ hneg
    rcases Finset.mem_union.1 hl₁ with h1 | h1 <;>
    rcases Finset.mem_union.1 hl₂ with h2 | h2
    · rcases Finset.mem_image.1 h1 with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨j₂, hj₂, rfl⟩
      rw [Finset.mem_range] at hj₁ hj₂
      by_cases hj : j₁ = j₂
      · subst hj; exact hneg_ne _ hneg
      · exact hf_fst_ne (hL_not_neg (m + 1) (by omega) j₁ (by omega) (m + 1) (by omega) j₂
          (by omega) (by simp [hj])) hneg
    · rcases Finset.mem_image.1 h1 with ⟨j₁, hj₁, rfl⟩
      rw [Finset.mem_singleton] at h2; subst h2
      rw [Finset.mem_range] at hj₁
      exact hf_fst_ne (by
        rw [fst_neg]
        exact hL_not_neg (m + 1) (by omega) j₁ (by omega) i (by omega) m (by omega)
          (by simp; omega)) hneg
    · rw [Finset.mem_singleton] at h1; subst h1
      rcases Finset.mem_image.1 h2 with ⟨j₂, hj₂, rfl⟩
      rw [Finset.mem_range] at hj₂
      exact hf_fst_ne (by
        rw [fst_neg]
        exact hL_not_neg i (by omega) m (by omega) (m + 1) (by omega) j₂ (by omega)
          (by simp; omega)) hneg
    · rw [Finset.mem_singleton] at h1 h2; subst h1; subst h2
      exact hneg_ne _ hneg
  have hstep₀ : IsResolvent Φ C₀ := by
    have hpig := hphp (mem_unaryPHP_pigeon (m := m + 1) (L := L) (x := m + 1) (by omega))
    have hhole := hphp (mem_unaryPHP_hole (m := m + 1) (L := L) (x := i) (y := m + 1) (h := m)
      (by omega) (by omega) (by omega) (by omega))
    refine isResolvent_resolve_general hpig hhole (L (m + 1) m) ?_ ?_ hC₀_clause ?_
    · exact mem_unaryPigeonClause.2 ⟨m, by omega, rfl⟩
    · simp [unaryHoleClause]
    · ext l
      simp only [C₀, Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_range,
        unaryPigeonClause, unaryHoleClause, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · left
          refine ⟨?_, j, by omega, rfl⟩
          intro heq
          have := hL_not_neg (m + 1) (by omega) j (by omega) (m + 1) (by omega) m (by omega)
            (by simp; omega)
          exact this (congrArg Prod.fst heq)
        · right
          refine ⟨?_, Or.inl rfl⟩
          have hneq : (L i m).1 ≠ (L (m + 1) m).1 :=
            hL_not_neg i (by omega) m (by omega) (m + 1) (by omega) m (by omega) (by simp; omega)
          intro heq
          exact hneq (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq)
      · rintro (⟨hne, j, hj, rfl⟩ | ⟨hne, h1 | h2⟩)
        · have hjm : j ≠ m := fun h => hne (by subst h; rfl)
          exact Or.inl ⟨j, by omega, rfl⟩
        · exact Or.inr h1
        · exact absurd h2 hne
  let phase1 (k : ℕ) : Finset (Literal ℕ) :=
    ((Finset.range k).image fun j => (aVar i j, true)) ∪
    (((Finset.range m).filter fun j => k ≤ j).image fun j => L (m + 1) j) ∪
    {(L i m).negate}
  have hp1_clause : ∀ k ≤ m, IsClause (phase1 k) := by
    intro k hk
    apply isClause_of_sub_nontaut
    intro l₁ hl₁ l₂ hl₂ hneg
    have parse : ∀ l ∈ phase1 k,
        (∃ j < m, l = (aVar i j, true)) ∨ (∃ j < m, l = L (m + 1) j) ∨ l = (L i m).negate := by
      intro l hl
      rcases Finset.mem_union.1 hl with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · rcases Finset.mem_image.1 h1 with ⟨j, hj, rfl⟩
          exact Or.inl ⟨j, by rw [Finset.mem_range] at hj; omega, rfl⟩
        · rcases Finset.mem_image.1 h2 with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter, Finset.mem_range] at hj
          exact Or.inr (Or.inl ⟨j, hj.1, rfl⟩)
      · exact Or.inr (Or.inr (Finset.mem_singleton.1 h3))
    rcases parse l₁ hl₁ with ⟨j₁, hj₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ | rfl <;>
    rcases parse l₂ hl₂ with ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | rfl
    · simp [Std.Sat.Literal.negate] at hneg
    · exact hf_fst_ne ((ha_fresh i j₁ hi hj₁).1 (m + 1) (by omega) j₂ (by omega)) hneg
    · exact hf_fst_ne (by
        rw [fst_neg]
        exact (ha_fresh i j₁ hi hj₁).1 i (by omega) m (by omega)) hneg
    · exact hf_fst_ne ((ha_fresh i j₂ hi hj₂).1 (m + 1) (by omega) j₁ (by omega)).symm hneg
    · by_cases h12 : j₁ = j₂
      · subst h12; exact hneg_ne _ hneg
      · exact hf_fst_ne (hL_not_neg (m + 1) (by omega) j₁ (by omega) (m + 1) (by omega) j₂
          (by omega) (by simp [h12])) hneg
    · exact hf_fst_ne (by
        rw [fst_neg]
        exact hL_not_neg (m + 1) (by omega) j₁ (by omega) i (by omega) m (by omega)
          (by simp; omega)) hneg
    · exact hf_fst_ne (by
        rw [fst_neg]
        exact ((ha_fresh i j₂ hi hj₂).1 i (by omega) m (by omega)).symm) hneg
    · exact hf_fst_ne (by
        rw [fst_neg]
        exact hL_not_neg i (by omega) m (by omega) (m + 1) (by omega) j₂ (by omega)
          (by simp; omega)) hneg
    · exact hneg_ne _ hneg
  have hp1_zero : phase1 0 = C₀ := by
    ext l
    simp only [phase1, C₀, Finset.range_zero, Finset.image_empty, Finset.empty_union,
      Nat.zero_le, Finset.filter_true]
  let seq1 : List (Finset (Literal ℕ)) := (List.range m).map fun j => phase1 (j + 1)
  have hseq1_step : ∀ j < m, ∀ Ψ, phase1 j ∈ Ψ → Φ ⊆ Ψ → IsResolvent Ψ (phase1 (j + 1)) := by
    intro j hj Ψ hpj hΦΨ
    have ha := hΦΨ (ha_mem i hi j hj)
    refine isResolvent_resolve_general hpj ha (L (m + 1) j) ?_ ?_ (hp1_clause (j + 1) (by omega)) ?_
    · simp only [phase1, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter]
      left; right; exact ⟨j, ⟨hj, le_rfl⟩, rfl⟩
    · simp
    · ext l
      simp only [phase1, Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_range,
        Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((⟨x, hx, rfl⟩ | ⟨x, ⟨hx, hkx⟩, rfl⟩) | rfl)
        · by_cases hxj : x = j
          · subst hxj
            right
            refine ⟨?_, Or.inl rfl⟩
            intro heq
            exact (ha_fresh i x hi hj).1 (m + 1) (by omega) x (by omega) (congrArg Prod.fst heq)
          · left
            refine ⟨?_, Or.inl (Or.inl ⟨x, by omega, rfl⟩)⟩
            intro heq
            exact (ha_fresh i x hi (by omega)).1 (m + 1) (by omega) j (by omega)
              (congrArg Prod.fst heq)
        · left
          refine ⟨?_, Or.inl (Or.inr ⟨x, ⟨hx, by omega⟩, rfl⟩)⟩
          intro heq
          have := hL_not_neg (m + 1) (by omega) x (by omega) (m + 1) (by omega) j (by omega)
            (by simp; omega)
          exact this (congrArg Prod.fst heq)
        · left
          refine ⟨?_, Or.inr rfl⟩
          intro heq
          have := hL_not_neg i (by omega) m (by omega) (m + 1) (by omega) j (by omega)
            (by simp; omega)
          exact this (by rw [← fst_neg (L i m)]; exact congrArg Prod.fst heq)
      · rintro (⟨hne, (⟨x, hx, rfl⟩ | ⟨x, ⟨hx, hkx⟩, rfl⟩) | rfl⟩ | ⟨hne, rfl | rfl | h3⟩)
        · left; left; exact ⟨x, by omega, rfl⟩
        · have hxj : x ≠ j := fun h => hne (by subst h; rfl)
          left; right; exact ⟨x, ⟨hx, by omega⟩, rfl⟩
        · right; rfl
        · left; left; exact ⟨j, by omega, rfl⟩
        · right; rfl
        · exact absurd h3 hne
  let C₁ : Finset (Literal ℕ) :=
    ((Finset.range m).image fun j => L i j) ∪ ((Finset.range m).image fun j => (aVar i j, true))
  have hC₁_clause : IsClause C₁ := by
    apply isClause_of_sub_nontaut
    intro l₁ hl₁ l₂ hl₂ hneg
    have parse : ∀ l ∈ C₁, (∃ j < m, l = L i j) ∨ (∃ j < m, l = (aVar i j, true)) := by
      intro l hl
      rcases Finset.mem_union.1 hl with h1 | h2
      · rcases Finset.mem_image.1 h1 with ⟨j, hj, rfl⟩
        exact Or.inl ⟨j, Finset.mem_range.1 hj, rfl⟩
      · rcases Finset.mem_image.1 h2 with ⟨j, hj, rfl⟩
        exact Or.inr ⟨j, Finset.mem_range.1 hj, rfl⟩
    rcases parse l₁ hl₁ with ⟨j₁, hj₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ <;>
    rcases parse l₂ hl₂ with ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩
    · by_cases hj : j₁ = j₂
      · subst hj; exact hneg_ne _ hneg
      · exact hf_fst_ne (hL_not_neg i (by omega) j₁ (by omega) i (by omega) j₂ (by omega)
          (by simp [hj])) hneg
    · exact hf_fst_ne ((ha_fresh i j₂ hi hj₂).1 i (by omega) j₁ (by omega)).symm hneg
    · exact hf_fst_ne ((ha_fresh i j₁ hi hj₁).1 i (by omega) j₂ (by omega)) hneg
    · simp [Std.Sat.Literal.negate] at hneg
  have hstep₁ : ∀ Ψ, phase1 m ∈ Ψ → Φ ⊆ Ψ → IsResolvent Ψ C₁ := by
    intro Ψ hpm hΦΨ
    have hpig := hΦΨ (hphp (mem_unaryPHP_pigeon (m := m + 1) (L := L) (x := i) (by omega)))
    refine isResolvent_resolve_general hpig hpm (L i m) ?_ ?_ hC₁_clause ?_
    · exact mem_unaryPigeonClause.2 ⟨m, by omega, rfl⟩
    · simp [phase1]
    · ext l
      simp only [C₁, phase1, unaryPigeonClause, Finset.mem_union, Finset.mem_erase,
        Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · left
          refine ⟨?_, j, by omega, rfl⟩
          intro heq
          have := hL_not_neg i (by omega) j (by omega) i (by omega) m (by omega) (by simp; omega)
          exact this (congrArg Prod.fst heq)
        · right
          refine ⟨?_, Or.inl (Or.inl ⟨j, hj, rfl⟩)⟩
          intro heq
          exact (ha_fresh i j hi hj).1 i (by omega) m (by omega)
            (by rw [← fst_neg (L i m)]; exact congrArg Prod.fst heq)
      · rintro (⟨hne, j, hj, rfl⟩ | ⟨hne, (⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hmj⟩, rfl⟩) | rfl⟩)
        · have hjm : j ≠ m := fun h => hne (by subst h; rfl)
          exact Or.inl ⟨j, by omega, rfl⟩
        · exact Or.inr ⟨j, hj, rfl⟩
        · omega
        · exact absurd rfl hne
  let phase2 (k : ℕ) : Finset (Literal ℕ) :=
    ((Finset.range k).image fun j => L' i j) ∪
    (((Finset.range m).filter fun j => k ≤ j).image fun j => L i j) ∪
    ((Finset.range m).image fun j => (aVar i j, true))
  have hp2_clause : ∀ k ≤ m, IsClause (phase2 k) := by
    intro k hk
    apply isClause_of_sub_nontaut
    intro l₁ hl₁ l₂ hl₂ hneg
    have getV : ∀ l ∈ phase2 k, (∃ j < m, l = (bVar i j, false)) ∨ (∃ j < m, l = L i j) ∨
        (∃ j < m, l = (aVar i j, true)) := by
      intro l hl
      rcases Finset.mem_union.1 hl with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · rcases Finset.mem_image.1 h1 with ⟨j, hj, rfl⟩
          exact Or.inl ⟨j, by rw [Finset.mem_range] at hj; omega, rfl⟩
        · rcases Finset.mem_image.1 h2 with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter, Finset.mem_range] at hj
          exact Or.inr (Or.inl ⟨j, hj.1, rfl⟩)
      · rcases Finset.mem_image.1 h3 with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inr ⟨j, Finset.mem_range.1 hj, rfl⟩)
    rcases getV l₁ hl₁ with ⟨j₁, hj₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ <;>
    rcases getV l₂ hl₂ with ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩
    · simp [Std.Sat.Literal.negate] at hneg
    · exact hf_fst_ne ((hb_fresh i j₁ hi hj₁).1 i (by omega) j₂ (by omega)) hneg
    · exact hf_fst_ne ((ha_fresh i j₂ hi hj₂).2.2 i j₁).symm hneg
    · exact hf_fst_ne ((hb_fresh i j₂ hi hj₂).1 i (by omega) j₁ (by omega)).symm hneg
    · by_cases h12 : j₁ = j₂
      · subst h12; exact hneg_ne _ hneg
      · exact hf_fst_ne (hL_not_neg i (by omega) j₁ (by omega) i (by omega) j₂ (by omega)
          (by simp [h12])) hneg
    · exact hf_fst_ne ((ha_fresh i j₂ hi hj₂).1 i (by omega) j₁ (by omega)).symm hneg
    · exact hf_fst_ne ((ha_fresh i j₁ hi hj₁).2.2 i j₂) hneg
    · exact hf_fst_ne ((ha_fresh i j₁ hi hj₁).1 i (by omega) j₂ (by omega)) hneg
    · simp [Std.Sat.Literal.negate] at hneg
  have hp2_zero : phase2 0 = C₁ := by
    ext l
    simp only [phase2, C₁, Finset.range_zero, Finset.image_empty, Finset.empty_union,
      Nat.zero_le, Finset.filter_true]
  let seq2 : List (Finset (Literal ℕ)) := (List.range m).map fun j => phase2 (j + 1)
  have hseq2_step : ∀ j < m, ∀ Ψ, phase2 j ∈ Ψ → Φ ⊆ Ψ → IsResolvent Ψ (phase2 (j + 1)) := by
    intro j hj Ψ hpj hΦΨ
    have hb1 := hΦΨ (hb1_mem i hi j hj)
    refine isResolvent_resolve_general hpj hb1 (L i j) ?_ ?_ (hp2_clause (j + 1) (by omega)) ?_
    · simp only [phase2, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter]
      left; right; exact ⟨j, ⟨hj, le_rfl⟩, rfl⟩
    · simp
    · ext l
      simp only [phase2, L', Finset.mem_union, Finset.mem_erase, Finset.mem_image,
        Finset.mem_range, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((⟨x, hx, rfl⟩ | ⟨x, ⟨hx, hkx⟩, rfl⟩) | ⟨x, hx, rfl⟩)
        · by_cases hxj : x = j
          · subst hxj
            right
            refine ⟨?_, Or.inl rfl⟩
            intro heq
            exact (hb_fresh i x hi hj).1 i (by omega) x (by omega) (congrArg Prod.fst heq)
          · left
            refine ⟨?_, Or.inl (Or.inl ⟨x, by omega, rfl⟩)⟩
            intro heq
            exact (hb_fresh i x hi (by omega)).1 i (by omega) j (by omega) (congrArg Prod.fst heq)
        · left
          refine ⟨?_, Or.inl (Or.inr ⟨x, ⟨hx, by omega⟩, rfl⟩)⟩
          intro heq
          have := hL_not_neg i (by omega) x (by omega) i (by omega) j (by omega) (by simp; omega)
          exact this (congrArg Prod.fst heq)
        · left
          refine ⟨?_, Or.inr ⟨x, hx, rfl⟩⟩
          intro heq
          exact (ha_fresh i x hi hx).1 i (by omega) j (by omega) (congrArg Prod.fst heq)
      · rintro (⟨hne, (⟨x, hx, rfl⟩ | ⟨x, ⟨hx, hkx⟩, rfl⟩) | ⟨x, hx, rfl⟩⟩ | ⟨hne, rfl | h2⟩)
        · left; left; exact ⟨x, by omega, rfl⟩
        · have hxj : x ≠ j := fun h => hne (by subst h; rfl)
          left; right; exact ⟨x, ⟨hx, by omega⟩, rfl⟩
        · right; exact ⟨x, hx, rfl⟩
        · left; left; exact ⟨j, by omega, rfl⟩
        · exact absurd h2 hne
  let phase3 (k : ℕ) : Finset (Literal ℕ) :=
    ((Finset.range m).image fun j => L' i j) ∪
    (((Finset.range m).filter fun j => k ≤ j).image fun j => (aVar i j, true))
  have hp3_clause : ∀ k ≤ m, IsClause (phase3 k) := by
    intro k hk
    apply isClause_of_sub_nontaut
    intro l₁ hl₁ l₂ hl₂ hneg
    simp only [phase3, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter]
      at hl₁ hl₂
    rcases hl₁ with ⟨j₁, hj₁, rfl⟩ | ⟨j₁, ⟨hj₁, _⟩, rfl⟩ <;>
    rcases hl₂ with ⟨j₂, hj₂, rfl⟩ | ⟨j₂, ⟨hj₂, _⟩, rfl⟩
    · simp [L', Std.Sat.Literal.negate] at hneg
    · exact hf_fst_ne ((ha_fresh i j₂ hi hj₂).2.2 i j₁).symm hneg
    · exact hf_fst_ne ((ha_fresh i j₁ hi hj₁).2.2 i j₂) hneg
    · simp [Std.Sat.Literal.negate] at hneg
  have hp3_zero : phase3 0 = phase2 m := by
    ext l
    simp only [phase3, phase2, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_filter, Nat.zero_le, and_true]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨j, hj, rfl⟩
    · rintro ((⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hmj⟩, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact Or.inl ⟨j, hj, rfl⟩
      · omega
      · exact Or.inr ⟨j, hj, rfl⟩
  have hp3_m : phase3 m = unaryPigeonClause m L' i := by
    ext l
    simp only [phase3, unaryPigeonClause, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_filter]
    constructor
    · rintro (h | ⟨j, ⟨hj, hmj⟩, _⟩)
      · exact h
      · omega
    · exact Or.inl
  let seq3 : List (Finset (Literal ℕ)) := (List.range m).map fun j => phase3 (j + 1)
  have hseq3_step : ∀ j < m, ∀ Ψ, phase3 j ∈ Ψ → Φ ⊆ Ψ → IsResolvent Ψ (phase3 (j + 1)) := by
    intro j hj Ψ hpj hΦΨ
    have hb2 := hΦΨ (hb2_mem i hi j hj)
    refine isResolvent_resolve_general hpj hb2 (aVar i j, true) ?_ ?_ (hp3_clause (j +
      1) (by omega))
      ?_
    · simp only [phase3, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter]
      right; exact ⟨j, ⟨hj, le_rfl⟩, rfl⟩
    · simp [Std.Sat.Literal.negate]
    · ext l
      simp only [phase3, L', Finset.mem_union, Finset.mem_erase, Finset.mem_image,
        Finset.mem_range, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, ⟨hx, hkx⟩, rfl⟩)
        · left
          refine ⟨?_, Or.inl ⟨x, hx, rfl⟩⟩
          intro heq
          exact (ha_fresh i j hi hj).2.2 i x (congrArg Prod.fst heq).symm
        · left
          refine ⟨?_, Or.inr ⟨x, ⟨hx, by omega⟩, rfl⟩⟩
          intro heq
          have heq' := (ha_fresh i j hi hj).2.1 i x hi (by omega) (congrArg Prod.fst heq).symm
          omega
      · rintro (⟨hne, ⟨x, hx, rfl⟩ | ⟨x, ⟨hx, hkx⟩, rfl⟩⟩ | ⟨hne, rfl | h2⟩)
        · exact Or.inl ⟨x, hx, rfl⟩
        · have hxj : x ≠ j := fun h => hne (by subst h; rfl)
          exact Or.inr ⟨x, ⟨hx, by omega⟩, rfl⟩
        · exact Or.inl ⟨j, hj, rfl⟩
        · simp only [Std.Sat.Literal.negate] at hne h2
          exact absurd h2 hne
  let Φ₁ := addClauses Φ [C₀]
  have hc1 : ChainSteps Φ [C₀] := chainSteps_singleton hstep₀
  have hc_seq1 : ChainSteps Φ₁ seq1 :=
    chainSteps_range_map m phase1 Φ₁ (hp1_zero ▸ mem_addClauses.2 (Or.inr List.mem_cons_self))
      fun j hj Ψ hpj hsub => hseq1_step j hj Ψ hpj fun D hD =>
        hsub (mem_addClauses.2 (Or.inl hD))
  let Φ₂ := addClauses Φ₁ seq1
  have hpm_in_Φ₂ : phase1 m ∈ Φ₂ := by
    cases m with
    | zero => simp [Φ₂, Φ₁, seq1, hp1_zero, addClauses_nil, addClauses_cons]
    | succ m' =>
      refine mem_addClauses.2 (Or.inr (List.mem_map.2 ⟨m', List.mem_range.2 (by omega), rfl⟩))
  have hc_c1 : ChainSteps Φ₂ [C₁] := chainSteps_singleton
    (hstep₁ Φ₂ hpm_in_Φ₂ fun D hD => mem_addClauses.2 (Or.inl (mem_addClauses.2 (Or.inl hD))))
  let Φ₃ := addClauses Φ₂ [C₁]
  have hc_seq2 : ChainSteps Φ₃ seq2 :=
    chainSteps_range_map m phase2 Φ₃
      (hp2_zero ▸ mem_addClauses.2 (Or.inr List.mem_cons_self))
      fun j hj Ψ hpj hsub => hseq2_step j hj Ψ hpj fun D hD =>
        hsub (mem_addClauses.2 (Or.inl (mem_addClauses.2 (Or.inl (mem_addClauses.2 (Or.inl hD))))))
  let Φ₄ := addClauses Φ₃ seq2
  have hp2m_in_Φ₄ : phase2 m ∈ Φ₄ := by
    cases m with
    | zero => simp [Φ₄, Φ₃, seq2, hp2_zero, addClauses_nil, addClauses_cons]
    | succ m' =>
      refine mem_addClauses.2 (Or.inr (List.mem_map.2 ⟨m', List.mem_range.2 (by omega), rfl⟩))
  have hc_seq3 : ChainSteps Φ₄ seq3 :=
    chainSteps_range_map m phase3 Φ₄ (hp3_zero ▸ hp2m_in_Φ₄)
      fun j hj Ψ hpj hsub => hseq3_step j hj Ψ hpj fun D hD =>
        hsub (mem_addClauses.2 (Or.inl (mem_addClauses.2 (Or.inl (mem_addClauses.2
          (Or.inl (mem_addClauses.2 (Or.inl hD))))))))
  let cs := [C₀] ++ seq1 ++ [C₁] ++ seq2 ++ seq3
  have hchain : ChainSteps Φ cs := by
    have hadd_app : ∀ (Ψ : ClauseSet ℕ) (a b : List (Finset (Literal ℕ))),
        addClauses Ψ (a ++ b) = addClauses (addClauses Ψ a) b := by
      intro Ψ a b
      rw [addClauses_eq_union, List.toFinset_append, addClauses_eq_union, addClauses_eq_union,
        Finset.union_assoc]
    have ha1 := chainSteps_append hc1 hc_seq1
    have ha1eq : addClauses Φ ([C₀] ++ seq1) = Φ₂ := hadd_app Φ [C₀] seq1
    have ha2 := chainSteps_append ha1 (ha1eq ▸ hc_c1)
    have ha2eq : addClauses Φ ([C₀] ++ seq1 ++ [C₁]) = Φ₃ := by
      rw [hadd_app, ha1eq]
    have ha3 := chainSteps_append ha2 (ha2eq ▸ hc_seq2)
    have ha3eq : addClauses Φ ([C₀] ++ seq1 ++ [C₁] ++ seq2) = Φ₄ := by
      rw [hadd_app, ha2eq]
    exact chainSteps_append ha3 (ha3eq ▸ hc_seq3)
  refine ⟨cs, hchain, ?_, ?_⟩
  · rw [← hp3_m]
    cases m with
    | zero =>
      rw [hp3_zero, hp2_zero]
      exact mem_addClauses.2 (Or.inr (by simp [cs]))
    | succ m' =>
      exact mem_addClauses.2 (Or.inr (List.mem_append_right _
        (List.mem_map.2 ⟨m', List.mem_range.2 (by omega), rfl⟩)))
  · simp [cs, seq1, seq2, seq3]; omega

/-- Derive a new unary hole clause `{(bVar x j, false).negate, (bVar y j, false).negate}` for
`x ≠ y` from `unaryPHP (m + 1) L` and the extension clauses defining `a(i, j)` and `b(i, j)`. -/
private theorem derive_new_hole {m : ℕ} {L : ℕ → ℕ → Literal ℕ}
    (hinj : VarTableInj (m + 1) L)
    (aVar bVar : ℕ → ℕ → ℕ)
    (ha_fresh : ∀ i j, i < m + 1 → j < m →
      (∀ x < m + 2, ∀ h < m + 1, aVar i j ≠ (L x h).1) ∧
      (∀ i' j', i' < m + 1 → j' < m → (aVar i j = aVar i' j' → i = i' ∧ j = j')) ∧
      (∀ i' j', aVar i j ≠ bVar i' j'))
    (hb_fresh : ∀ i j, i < m + 1 → j < m →
      (∀ x < m + 2, ∀ h < m + 1, bVar i j ≠ (L x h).1) ∧
      (∀ i' j', i' < m + 1 → j' < m → (bVar i j = bVar i' j' → i = i' ∧ j = j')))
    {Φ : ClauseSet ℕ} (hphp : unaryPHP (m + 1) L ⊆ Φ)
    (ha1_mem : ∀ i < m + 1, ∀ j < m, {(aVar i j, false), L i m} ∈ Φ)
    (ha2_mem : ∀ i < m + 1, ∀ j < m, {(aVar i j, false), L (m + 1) j} ∈ Φ)
    (hb_mem : ∀ i < m + 1, ∀ j < m,
      {(bVar i j, true), L i j, (aVar i j, true)} ∈ Φ)
    {x y j : ℕ} (hx : x < m + 1) (hy : y < m + 1) (hxy : x ≠ y) (hj : j < m) :
    let L' : ℕ → ℕ → Literal ℕ := fun u h => (bVar u h, false)
    ∃ cs : List (Finset (Literal ℕ)),
      ChainSteps Φ cs ∧
      unaryHoleClause L' x y j ∈ addClauses Φ cs ∧
      cs.length ≤ 10 := by
  intro L'
  have hL_not_neg : ∀ x₁ < m + 2, ∀ h₁ < m + 1, ∀ x₂ < m + 2, ∀ h₂ < m + 1,
      (x₁, h₁) ≠ (x₂, h₂) → (L x₁ h₁).1 ≠ (L x₂ h₂).1 := by
    intro x₁ hx₁ h₁ hh₁ x₂ hx₂ h₂ hh₂ hne heq
    rcases hinj x₁ hx₁ h₁ hh₁ x₂ hx₂ h₂ hh₂ heq with ⟨rfl, rfl⟩
    exact hne rfl
  have hxy_var : bVar x j ≠ bVar y j := fun heq =>
    hxy ((hb_fresh x j hx hj).2 y j hy hj heq).1
  have hxa_var : ∀ u < m + 1, bVar u j ≠ aVar u j := fun u hu heq =>
    (ha_fresh u j hu hj).2.2 u j heq.symm
  have hxy_a : aVar x j ≠ aVar y j := fun heq =>
    hxy ((ha_fresh x j hx hj).2.1 y j hy hj heq).1
  have hbL : ∀ u₁ < m + 1, ∀ u₂ < m + 2, ∀ h < m + 1, bVar u₁ j ≠ (L u₂ h).1 :=
    fun u₁ hu₁ u₂ hu₂ h hh => (hb_fresh u₁ j hu₁ hj).1 u₂ hu₂ h hh
  have haL : ∀ u₁ < m + 1, ∀ u₂ < m + 2, ∀ h < m + 1, aVar u₁ j ≠ (L u₂ h).1 :=
    fun u₁ hu₁ u₂ hu₂ h hh => (ha_fresh u₁ j hu₁ hj).1 u₂ hu₂ h hh
  have hba_cross2 : bVar y j ≠ aVar x j := fun heq => (ha_fresh x j hx hj).2.2 y j heq.symm
  have hc_clause : ∀ a b : Literal ℕ, a.1 ≠ b.1 → IsClause ({a, b} : Finset (Literal ℕ)) := by
    intro ⟨_, _⟩ ⟨_, _⟩ hne ⟨l, hl, hnl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl hnl
    have hneq : ∀ c : Literal ℕ, c.negate ≠ c := fun ⟨_, e⟩ => by
      cases e <;> simp [Std.Sat.Literal.negate]
    rcases hl with rfl | rfl <;> rcases hnl with h | h
    · exact hneq _ h
    · exact hne (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
    · exact hne (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst h).symm)
    · exact hneq _ h
  have hc3_clause : ∀ a b c : Literal ℕ, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 →
      IsClause ({a, b, c} : Finset (Literal ℕ)) := by
    intro a b c hab hac hbc ⟨l, hl, hnl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl hnl
    have hneq : ∀ u : Literal ℕ, u.negate ≠ u := fun ⟨_, e⟩ => by
      cases e <;> simp [Std.Sat.Literal.negate]
    have fst_n : ∀ u v : Literal ℕ, u.1 ≠ v.1 → u.negate ≠ v := fun ⟨_, _⟩ ⟨_, _⟩ hne heq =>
      hne (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq)
    rcases hl with h1 | h1 | h1 <;> rcases hnl with h2 | h2 | h2
    · rw [h1] at h2; exact hneq _ h2
    · rw [h1] at h2; exact fst_n a b hab h2
    · rw [h1] at h2; exact fst_n a c hac h2
    · rw [h1] at h2; exact fst_n b a hab.symm h2
    · rw [h1] at h2; exact hneq _ h2
    · rw [h1] at h2; exact fst_n b c hbc h2
    · rw [h1] at h2; exact fst_n c a hac.symm h2
    · rw [h1] at h2; exact fst_n c b hbc.symm h2
    · rw [h1] at h2; exact hneq _ h2
  let h0 := hphp (mem_unaryPHP_hole (m := m + 1) (L := L) (x := x) (y := y) (h := j)
    (by omega) (by omega) hxy (by omega))
  let cU1 : Finset (Literal ℕ) := {(aVar x j, false), (L y j).negate}
  let cU2 : Finset (Literal ℕ) := {(aVar x j, false), (bVar y j, true), (aVar y j, true)}
  let cV1 : Finset (Literal ℕ) := {(aVar x j, false), (L y m).negate}
  let cV2 : Finset (Literal ℕ) := {(aVar x j, false), (aVar y j, false)}
  let cW1 : Finset (Literal ℕ) := {(aVar x j, false), (bVar y j, true)}
  let cW2 : Finset (Literal ℕ) := {(bVar x j, true), (bVar y j, true), L x j}
  let cX1 : Finset (Literal ℕ) := {(aVar y j, false), (L x j).negate}
  let cX2 : Finset (Literal ℕ) := {(bVar y j, true), (aVar y j, true), (L x j).negate}
  let cX3 : Finset (Literal ℕ) := {(bVar y j, true), (L x j).negate}
  let cFinal : Finset (Literal ℕ) := unaryHoleClause L' x y j
  have hcFinal_eq : cFinal = {(bVar x j, true), (bVar y j, true)} := by
    simp [cFinal, unaryHoleClause, L', Std.Sat.Literal.negate]
  have h1 : IsResolvent Φ cU1 := by
    refine isResolvent_resolve_general (hphp (mem_unaryPHP_hole (m := m + 1) (L := L)
      (x := y) (y := m + 1) (h := j) (by omega) (by omega) (by omega) (by omega)))
      (ha2_mem x hx j hj) (L (m + 1) j).negate ?_ ?_ ?_ ?_
    · simp [unaryHoleClause]
    · simp [Std.Sat.Literal.negate]
    · exact hc_clause _ _ (by
        simpa [Std.Sat.Literal.negate] using (haL x hx y (by omega) j (by omega)))
    · ext l
      simp only [cU1, unaryHoleClause, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, Std.Sat.Literal.negate]
      have hne1 : (L y j).1 ≠ (L (m + 1) j).1 :=
        hL_not_neg y (by omega) j (by omega) (m + 1) (by omega) j (by omega) (by simp; omega)
      have hne2 : aVar x j ≠ (L (m + 1) j).1 := haL x hx (m + 1) (by omega) j (by omega)
      constructor
      · rintro (rfl | rfl)
        · right; refine ⟨fun heq => hne2 (congrArg Prod.fst heq), Or.inl rfl⟩
        · left; refine ⟨fun heq => hne1 (by simpa using congrArg Prod.fst heq), Or.inl rfl⟩
      · rintro (⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩)
        · exact Or.inr rfl
        · exact absurd rfl h
        · exact Or.inl rfl
        · simp at h
  have h2 : IsResolvent (addClauses Φ [cU1]) cU2 := by
    refine isResolvent_resolve_general (mem_addClauses.2 (Or.inr List.mem_cons_self))
      (mem_addClauses.2 (Or.inl (hb_mem y hy j hj))) (L y j).negate ?_ ?_ ?_ ?_
    · simp [cU1]
    · simp [Std.Sat.Literal.negate]
    · exact hc3_clause _ _ _ hba_cross2.symm hxy_a (hxa_var y hy)
    · ext l
      have hne1 : aVar x j ≠ (L y j).1 := haL x hx y (by omega) j (by omega)
      have hne2 : bVar y j ≠ (L y j).1 := hbL y hy y (by omega) j (by omega)
      have hne3 : aVar y j ≠ (L y j).1 := haL y hy y (by omega) j (by omega)
      simp only [cU2, cU1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, Std.Sat.Literal.negate]
      constructor
      · rintro (rfl | rfl | rfl)
        · left; refine ⟨fun heq => hne1 (by simpa using congrArg Prod.fst heq), Or.inl rfl⟩
        · right; refine ⟨fun heq => hne2 (congrArg Prod.fst heq), Or.inl rfl⟩
        · right; refine ⟨fun heq => hne3 (congrArg Prod.fst heq), Or.inr (Or.inr rfl)⟩
      · rintro (⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl | rfl⟩)
        · exact Or.inl rfl
        · simp at h
        · exact Or.inr (Or.inl rfl)
        · simp at h
        · exact Or.inr (Or.inr rfl)
  have h3 : IsResolvent (addClauses Φ [cU1, cU2]) cV1 := by
    have hmem_h : unaryHoleClause L x y m ∈ addClauses Φ [cU1, cU2] :=
      mem_addClauses.2 (Or.inl (hphp (mem_unaryPHP_hole (m := m + 1) (L := L)
        (x := x) (y := y) (h := m) (by omega) (by omega) hxy (by omega))))
    have hmem_a : {(aVar x j, false), L x m} ∈ addClauses Φ [cU1, cU2] :=
      mem_addClauses.2 (Or.inl (ha1_mem x hx j hj))
    refine isResolvent_resolve_general hmem_h hmem_a (L x m).negate ?_ ?_ ?_ ?_
    · simp [unaryHoleClause]
    · simp [Std.Sat.Literal.negate]
    · exact hc_clause _ _ (by
        simpa [Std.Sat.Literal.negate] using (haL x hx y (by omega) m (by omega)))
    · ext l
      have hne1 : (L y m).1 ≠ (L x m).1 :=
        hL_not_neg y (by omega) m (by omega) x (by omega) m (by omega) (by simp [hxy.symm])
      have hne2 : aVar x j ≠ (L x m).1 := haL x hx x (by omega) m (by omega)
      simp only [cV1, unaryHoleClause, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, Std.Sat.Literal.negate]
      constructor
      · rintro (rfl | rfl)
        · right; refine ⟨fun heq => hne2 (congrArg Prod.fst heq), Or.inl rfl⟩
        · left; refine ⟨fun heq => hne1 (by simpa using congrArg Prod.fst heq), Or.inr rfl⟩
      · rintro (⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩)
        · exact absurd rfl h
        · exact Or.inr rfl
        · exact Or.inl rfl
        · simp at h
  have h4 : IsResolvent (addClauses Φ [cU1, cU2, cV1]) cV2 := by
    have hV1 : cV1 ∈ addClauses Φ [cU1, cU2, cV1] := mem_addClauses.2 (Or.inr (by simp))
    have hmem_a : {(aVar y j, false), L y m} ∈ addClauses Φ [cU1, cU2, cV1] :=
      mem_addClauses.2 (Or.inl (ha1_mem y hy j hj))
    refine isResolvent_resolve_general hV1 hmem_a (L y m).negate ?_ ?_ ?_ ?_
    · simp [cV1]
    · simp [Std.Sat.Literal.negate]
    · exact hc_clause _ _ hxy_a
    · ext l
      have hne1 : aVar x j ≠ (L y m).1 := haL x hx y (by omega) m (by omega)
      have hne2 : aVar y j ≠ (L y m).1 := haL y hy y (by omega) m (by omega)
      simp only [cV2, cV1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, Std.Sat.Literal.negate]
      constructor
      · rintro (rfl | rfl)
        · left; refine ⟨fun heq => hne1 (by simpa using congrArg Prod.fst heq), Or.inl rfl⟩
        · right; refine ⟨fun heq => hne2 (congrArg Prod.fst heq), Or.inl rfl⟩
      · rintro (⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩)
        · exact Or.inl rfl
        · simp at h
        · exact Or.inr rfl
        · simp at h
  have h5 : IsResolvent (addClauses Φ [cU1, cU2, cV1, cV2]) cW1 := by
    have hU2 : cU2 ∈ addClauses Φ [cU1, cU2, cV1, cV2] := mem_addClauses.2 (Or.inr (by simp))
    have hV2 : cV2 ∈ addClauses Φ [cU1, cU2, cV1, cV2] := mem_addClauses.2 (Or.inr (by simp))
    refine isResolvent_resolve_general hU2 hV2 (aVar y j, true) ?_ ?_ ?_ ?_
    · simp [cU2]
    · simp [cV2, Std.Sat.Literal.negate]
    · exact hc_clause _ _ hba_cross2.symm
    · ext l
      simp only [cW1, cU2, cV2, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, Std.Sat.Literal.negate]
      constructor
      · rintro (rfl | rfl)
        · left; refine ⟨fun heq => hxy_a (congrArg Prod.fst heq), Or.inl rfl⟩
        · left; refine ⟨fun heq => hxa_var y hy (congrArg Prod.fst heq), Or.inr (Or.inl rfl)⟩
      · rintro (⟨h, rfl | rfl | rfl⟩ | ⟨h, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl h
        · exact Or.inl rfl
        · simp at h
  have h6 : IsResolvent (addClauses Φ [cU1, cU2, cV1, cV2, cW1]) cW2 := by
    have hbx : {(bVar x j, true), L x j, (aVar x j, true)} ∈
        addClauses Φ [cU1, cU2, cV1, cV2, cW1] := mem_addClauses.2 (Or.inl (hb_mem x hx j hj))
    have hW1 : cW1 ∈ addClauses Φ [cU1, cU2, cV1, cV2, cW1] := mem_addClauses.2 (Or.inr (by simp))
    refine isResolvent_resolve_general hbx hW1 (aVar x j, true) ?_ ?_ ?_ ?_
    · simp
    · simp [cW1, Std.Sat.Literal.negate]
    · exact hc3_clause _ _ _ hxy_var (hbL x hx x (by omega) j (by omega))
        (hbL y hy x (by omega) j (by omega))
    · ext l
      have hL_ax : (L x j).1 ≠ aVar x j := (haL x hx x (by omega) j (by omega)).symm
      simp only [cW2, cW1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, Std.Sat.Literal.negate]
      constructor
      · rintro (rfl | rfl | rfl)
        · left; refine ⟨fun heq => hxa_var x hx (congrArg Prod.fst heq), Or.inl rfl⟩
        · right; refine ⟨fun heq => hba_cross2 (congrArg Prod.fst heq), Or.inr rfl⟩
        · left; refine ⟨fun heq => hL_ax (congrArg Prod.fst heq), Or.inr (Or.inl rfl)⟩
      · rintro (⟨h, rfl | rfl | rfl⟩ | ⟨h, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl h
        · simp at h
        · exact Or.inr (Or.inl rfl)
  have h7 : IsResolvent (addClauses Φ [cU1, cU2, cV1, cV2, cW1, cW2]) cX1 := by
    have hmem_hx : unaryHoleClause L x (m + 1) j ∈
        addClauses Φ [cU1, cU2, cV1, cV2, cW1, cW2] :=
      mem_addClauses.2 (Or.inl (hphp (mem_unaryPHP_hole (m := m + 1) (L := L)
        (x := x) (y := m + 1) (h := j) (by omega) (by omega) (by omega) (by omega))))
    have hmem_ay : {(aVar y j, false), L (m + 1) j} ∈
        addClauses Φ [cU1, cU2, cV1, cV2, cW1, cW2] :=
      mem_addClauses.2 (Or.inl (ha2_mem y hy j hj))
    refine isResolvent_resolve_general hmem_hx hmem_ay (L (m + 1) j).negate ?_ ?_ ?_ ?_
    · simp [unaryHoleClause]
    · simp [Std.Sat.Literal.negate]
    · exact hc_clause _ _ (by
        simpa [Std.Sat.Literal.negate] using (haL y hy x (by omega) j (by omega)))
    · ext l
      have hne1 : (L x j).1 ≠ (L (m + 1) j).1 :=
        hL_not_neg x (by omega) j (by omega) (m + 1) (by omega) j (by omega) (by simp; omega)
      have hne2 : aVar y j ≠ (L (m + 1) j).1 := haL y hy (m + 1) (by omega) j (by omega)
      simp only [cX1, unaryHoleClause, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, Std.Sat.Literal.negate]
      constructor
      · rintro (rfl | rfl)
        · right; refine ⟨fun heq => hne2 (congrArg Prod.fst heq), Or.inl rfl⟩
        · left; refine ⟨fun heq => hne1 (by simpa using congrArg Prod.fst heq), Or.inl rfl⟩
      · rintro (⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩)
        · exact Or.inr rfl
        · exact absurd rfl h
        · exact Or.inl rfl
        · simp at h
  have h8 : IsResolvent (addClauses Φ [cU1, cU2, cV1, cV2, cW1, cW2, cX1]) cX2 := by
    have hmem_h : unaryHoleClause L x y j ∈ addClauses Φ [cU1, cU2, cV1, cV2, cW1, cW2, cX1] :=
      mem_addClauses.2 (Or.inl h0)
    have hby : {(bVar y j, true), L y j, (aVar y j, true)} ∈
        addClauses Φ [cU1, cU2, cV1, cV2, cW1, cW2, cX1] :=
      mem_addClauses.2 (Or.inl (hb_mem y hy j hj))
    refine isResolvent_resolve_general hmem_h hby (L y j).negate ?_ ?_ ?_ ?_
    · simp [unaryHoleClause]
    · simp [Std.Sat.Literal.negate]
    · exact hc3_clause _ _ _ (hxa_var y hy) (by
        simpa [Std.Sat.Literal.negate] using hbL y hy x (by omega) j (by omega))
        (by simpa [Std.Sat.Literal.negate] using haL y hy x (by omega) j (by omega))
    · ext l
      have hne1 : (L x j).1 ≠ (L y j).1 :=
        hL_not_neg x (by omega) j (by omega) y (by omega) j (by omega) (by simp [hxy])
      have hne2 : bVar y j ≠ (L y j).1 := hbL y hy y (by omega) j (by omega)
      have hne3 : aVar y j ≠ (L y j).1 := haL y hy y (by omega) j (by omega)
      simp only [cX2, unaryHoleClause, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, Std.Sat.Literal.negate]
      constructor
      · rintro (rfl | rfl | rfl)
        · right; refine ⟨fun heq => hne2 (congrArg Prod.fst heq), Or.inl rfl⟩
        · right; refine ⟨fun heq => hne3 (congrArg Prod.fst heq), Or.inr (Or.inr rfl)⟩
        · left; refine ⟨fun heq => hne1 (by simpa using congrArg Prod.fst heq), Or.inl rfl⟩
      · rintro (⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl | rfl⟩)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl h
        · exact Or.inl rfl
        · simp at h
        · exact Or.inr (Or.inl rfl)
  have h9 : IsResolvent (addClauses Φ [cU1, cU2, cV1, cV2, cW1, cW2, cX1, cX2]) cX3 := by
    have hX1 : cX1 ∈ addClauses Φ [cU1, cU2, cV1, cV2, cW1, cW2, cX1, cX2] :=
      mem_addClauses.2 (Or.inr (by simp))
    have hX2 : cX2 ∈ addClauses Φ [cU1, cU2, cV1, cV2, cW1, cW2, cX1, cX2] :=
      mem_addClauses.2 (Or.inr (by simp))
    refine isResolvent_resolve_general hX2 hX1 (aVar y j, true) ?_ ?_ ?_ ?_
    · simp [cX2]
    · simp [cX1, Std.Sat.Literal.negate]
    · exact hc_clause _ _ (by
        simpa [Std.Sat.Literal.negate] using hbL y hy x (by omega) j (by omega))
    · ext l
      simp only [cX3, cX2, cX1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, Std.Sat.Literal.negate]
      constructor
      · rintro (rfl | rfl)
        · left; refine ⟨fun heq => hxa_var y hy (congrArg Prod.fst heq), Or.inl rfl⟩
        · left; refine ⟨fun heq => haL y hy x (by omega) j (by omega)
            (by simpa using (congrArg Prod.fst heq).symm), Or.inr (Or.inr rfl)⟩
      · rintro (⟨h, rfl | rfl | rfl⟩ | ⟨h, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact absurd rfl h
        · exact Or.inr rfl
        · simp at h
        · exact Or.inr rfl
  have h10 : IsResolvent (addClauses Φ [cU1, cU2, cV1, cV2, cW1, cW2, cX1, cX2, cX3]) cFinal := by
    have hW2 : cW2 ∈ addClauses Φ [cU1, cU2, cV1, cV2, cW1, cW2, cX1, cX2, cX3] :=
      mem_addClauses.2 (Or.inr (by simp))
    have hX3 : cX3 ∈ addClauses Φ [cU1, cU2, cV1, cV2, cW1, cW2, cX1, cX2, cX3] :=
      mem_addClauses.2 (Or.inr (by simp))
    refine isResolvent_resolve_general hW2 hX3 (L x j) ?_ ?_ ?_ ?_
    · simp [cW2]
    · simp [cX3]
    · rw [hcFinal_eq]; exact hc_clause _ _ hxy_var
    · rw [hcFinal_eq]
      ext l
      simp only [cW2, cX3, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · left; refine ⟨fun heq => hbL x hx x (by omega) j (by omega) (congrArg Prod.fst heq),
            Or.inl rfl⟩
        · left; refine ⟨fun heq => hbL y hy x (by omega) j (by omega) (congrArg Prod.fst heq),
            Or.inr (Or.inl rfl)⟩
      · rintro (⟨h, rfl | rfl | rfl⟩ | ⟨h, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl h
        · exact Or.inr rfl
        · exact absurd rfl h
  let cs := [cU1, cU2, cV1, cV2, cW1, cW2, cX1, cX2, cX3, cFinal]
  refine ⟨cs, ?_, mem_addClauses.2 (Or.inr (by simp [cs, cFinal])), by simp [cs]⟩
  intro t ht
  simp only [cs, List.length_cons, List.length_nil] at ht
  rcases Nat.lt_succ_iff.1 ht with ht9
  interval_cases t <;> simp only [cs, List.take, List.getElem_cons_zero, List.getElem_cons_succ]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10

/-! ### Cook's polynomial-size ER refutation of `unaryPHP m L` -/

/-- Cook's polynomial-size `ER` refutation of `unaryPHP m L`. -/
theorem unaryPHP_er_refutation (m : ℕ) :
    ∀ (L : ℕ → ℕ → Literal ℕ) (nextVar : ℕ),
      (∀ x < m + 1, ∀ h < m, (L x h).1 < nextVar) →
      VarTableInj m L →
      ∀ (Γ : ClauseSet ℕ),
        (∀ v ∈ formulaVars Γ, v < nextVar) →
        unaryPHP m L ⊆ Γ →
        ∃ (steps : List (ℕ × Literal ℕ × Literal ℕ)) (added : List (Finset (Literal ℕ))),
          IsExtSeq Γ steps ∧
          IsResProof (Γ ∪ extFormula steps) added ∧
          (extFormula steps).card + added.length ≤ 16 * (m + 1) ^ 4 := by
  induction m with
  | zero =>
    intro L nextVar _ _ Γ _ hphp
    have h0 : ∅ ∈ Γ := hphp (by
      simpa [unaryPigeonClause] using mem_unaryPHP_pigeon (m := 0) (L := L) (x := 0) (by omega))
    refine ⟨[], [], trivial, by simpa [extFormula_nil, isResProof_nil_iff] using h0,
      by simp [extFormula_nil]⟩
  | succ m ih =>
    intro L nextVar hbound hinj Γ hΓbound hphp
    let aVar : ℕ → ℕ → ℕ := fun i j => nextVar + 2 * (i * m + j)
    let bVar : ℕ → ℕ → ℕ := fun i j => nextVar + 2 * (i * m + j) + 1
    let L' : ℕ → ℕ → Literal ℕ := fun i j => (bVar i j, false)
    let pairs := (List.range (m + 1)).flatMap fun i => (List.range m).map fun j => (i, j)
    let extOfPair : ℕ × ℕ → List (ℕ × Literal ℕ × Literal ℕ)
      | (i, j) => [(aVar i j, L i m, L (m + 1) j),
                   (bVar i j, (L i j).negate, (aVar i j, false))]
    let steps₁ := pairs.flatMap extOfPair
    have hpair_lt : ∀ i < m + 1, ∀ j < m, i * m + j < (m + 1) * m := by
      intro i hi j hj
      calc i * m + j < i * m + m := by omega
        _ = (i + 1) * m := by ring
        _ ≤ (m + 1) * m := Nat.mul_le_mul_right m (by omega)
    have hnew_lt : ∀ i < m + 1, ∀ j < m,
        aVar i j < nextVar + 2 * ((m + 1) * m) ∧ bVar i j < nextVar + 2 * ((m + 1) * m) := by
      intro i hi j hj
      have h1 := hpair_lt i hi j hj
      simp only [aVar, bVar]; omega
    have ha_fresh : ∀ i j, i < m + 1 → j < m →
        (∀ x < m + 2, ∀ h < m + 1, aVar i j ≠ (L x h).1) ∧
        (∀ i' j', i' < m + 1 → j' < m → (aVar i j = aVar i' j' → i = i' ∧ j = j')) ∧
        (∀ i' j', aVar i j ≠ bVar i' j') := by
      intro i j _ hj
      refine ⟨fun x hx h hh => ?_, fun i' j' _ hj' heq => ?_,
        fun i' j' => by simp [aVar, bVar]; omega⟩
      · have := hbound x hx h hh; simp [aVar]; omega
      · have h1 : i * m + j = i' * m + j' := by simp [aVar] at heq; omega
        have hi_eq : i = i' := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : i * m + j < i' * m := by nlinarith
            omega
          · have : i' * m + j' < i * m := by nlinarith
            omega
        subst hi_eq
        exact ⟨rfl, by omega⟩
    have hb_fresh : ∀ i j, i < m + 1 → j < m →
        (∀ x < m + 2, ∀ h < m + 1, bVar i j ≠ (L x h).1) ∧
        (∀ i' j', i' < m + 1 → j' < m → (bVar i j = bVar i' j' → i = i' ∧ j = j')) := by
      intro i j _ hj
      refine ⟨fun x hx h hh => ?_, fun i' j' _ hj' heq => ?_⟩
      · have := hbound x hx h hh; simp [bVar]; omega
      · have h1 : i * m + j = i' * m + j' := by simp [bVar] at heq; omega
        have hi_eq : i = i' := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : i * m + j < i' * m := by nlinarith
            omega
          · have : i' * m + j' < i * m := by nlinarith
            omega
        subst hi_eq
        exact ⟨rfl, by omega⟩
    have hL_ne : ∀ i < m + 1, ∀ j < m,
        L i m ≠ (L (m + 1) j).negate ∧ (L i j).negate ≠ (aVar i j, true) := by
      intro i hi j hj
      constructor
      · intro heq
        have hv : (L i m).1 = (L (m + 1) j).1 := by
          simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq
        have := hinj i (by omega) m (by omega) (m + 1) (by omega) j (by omega) hv
        omega
      · intro heq
        have hv := congrArg Prod.fst heq
        simp only [Std.Sat.Literal.negate] at hv
        exact (ha_fresh i j hi hj).1 i (by omega) j (by omega) hv.symm
    have hext_seq_aux : ∀ (ps : List (ℕ × ℕ)) (Δ : ClauseSet ℕ),
        (∀ p ∈ ps, p.1 < m + 1 ∧ p.2 < m) →
        ps.Nodup →
        (∀ p ∈ ps, aVar p.1 p.2 ∉ formulaVars Δ ∧ bVar p.1 p.2 ∉ formulaVars Δ) →
        IsExtSeq Δ (ps.flatMap extOfPair) ∧
        (∀ C, C ∈ extFormula (ps.flatMap extOfPair) ↔
          ∃ p ∈ ps, C ∈ extTriple (aVar p.1 p.2) (L p.1 m) (L (m + 1) p.2) ∨
            C ∈ extTriple (bVar p.1 p.2) (L p.1 p.2).negate (aVar p.1 p.2, false)) := by
      intro ps
      induction ps with
      | nil => intro Δ _ _ _; simp [isExtSeq_nil, extFormula_nil]
      | cons p rest ih' =>
        rcases p with ⟨i, j⟩
        intro Δ hbounds hnodup hnot
        rcases hbounds (i, j) List.mem_cons_self with ⟨hi, hj⟩
        have haΔ := (hnot (i, j) List.mem_cons_self).1
        have hbΔ := (hnot (i, j) List.mem_cons_self).2
        have hax1 : aVar i j ≠ (L i m).1 := (ha_fresh i j hi hj).1 i (by omega) m (by omega)
        have hax2 : aVar i j ≠ (L (m + 1) j).1 :=
          (ha_fresh i j hi hj).1 (m + 1) (by omega) j (by omega)
        have ha_neg := (hL_ne i hi j hj).1
        have hbx1 : bVar i j ≠ (L i j).negate.1 := by
          simpa [Std.Sat.Literal.negate] using (hb_fresh i j hi hj).1 i (by omega) j (by omega)
        have hbx2 : bVar i j ≠ aVar i j := ((ha_fresh i j hi hj).2.2 i j).symm
        have hb_neg : (L i j).negate ≠ Std.Sat.Literal.negate (aVar i j, false) :=
          (hL_ne i hi j hj).2
        have hnot_rest : ∀ p ∈ rest,
            aVar p.1 p.2 ∉ formulaVars (Δ ∪ extTriple (aVar i j) (L i m) (L (m + 1) j) ∪
              extTriple (bVar i j) (L i j).negate (aVar i j, false)) ∧
            bVar p.1 p.2 ∉ formulaVars (Δ ∪ extTriple (aVar i j) (L i m) (L (m + 1) j) ∪
              extTriple (bVar i j) (L i j).negate (aVar i j, false)) := by
          intro ⟨i', j'⟩ hmem
          rcases hbounds (i', j') (List.mem_cons_of_mem _ hmem) with ⟨hi', hj'⟩
          have hpne : (i, j) ≠ (i', j') := fun heq =>
            (List.nodup_cons.1 hnodup).1 (heq ▸ hmem)
          have hmem_old := hnot (i', j') (List.mem_cons_of_mem _ hmem)
          simp only [formulaVars_union, Finset.mem_union, mem_formulaVars_extTriple, not_or]
          refine ⟨⟨⟨hmem_old.1, ?_⟩, ?_⟩, ⟨⟨hmem_old.2, ?_⟩, ?_⟩⟩
          · refine ⟨fun h => hpne (Prod.ext ((ha_fresh i' j' hi' hj').2.1 i j hi hj h).1.symm
              ((ha_fresh i' j' hi' hj').2.1 i j hi hj h).2.symm),
              (ha_fresh i' j' hi' hj').1 i (by omega) m (by omega),
              (ha_fresh i' j' hi' hj').1 (m + 1) (by omega) j (by omega)⟩
          · refine ⟨fun h => (ha_fresh i' j' hi' hj').2.2 i j h,
              by simpa [Std.Sat.Literal.negate] using
                (ha_fresh i' j' hi' hj').1 i (by omega) j (by omega),
              fun h => hpne (Prod.ext ((ha_fresh i' j' hi' hj').2.1 i j hi hj h).1.symm
                ((ha_fresh i' j' hi' hj').2.1 i j hi hj h).2.symm)⟩
          · refine ⟨fun h => (ha_fresh i j hi hj).2.2 i' j' h.symm,
              (hb_fresh i' j' hi' hj').1 i (by omega) m (by omega),
              (hb_fresh i' j' hi' hj').1 (m + 1) (by omega) j (by omega)⟩
          · refine ⟨fun h => hpne (Prod.ext ((hb_fresh i' j' hi' hj').2 i j hi hj h).1.symm
              ((hb_fresh i' j' hi' hj').2 i j hi hj h).2.symm),
              by simpa [Std.Sat.Literal.negate] using
                (hb_fresh i' j' hi' hj').1 i (by omega) j (by omega),
              fun h => (ha_fresh i j hi hj).2.2 i' j' h.symm⟩
        have hb_not_T1 :
            bVar i j ∉ formulaVars (Δ ∪ extTriple (aVar i j) (L i m) (L (m + 1) j)) := by
          rw [formulaVars_union, Finset.mem_union, mem_formulaVars_extTriple]
          rintro (h | h | h | h)
          · exact hbΔ h
          · exact hbx2 h
          · exact (hb_fresh i j hi hj).1 i (by omega) m (by omega) h
          · exact (hb_fresh i j hi hj).1 (m + 1) (by omega) j (by omega) h
        obtain ⟨hseq_rest, hmem_rest⟩ := ih'
          (Δ ∪ extTriple (aVar i j) (L i m) (L (m + 1) j) ∪
            extTriple (bVar i j) (L i j).negate (aVar i j, false))
          (fun p hp => hbounds p (List.mem_cons_of_mem _ hp))
          (List.nodup_cons.1 hnodup).2 hnot_rest
        refine ⟨⟨haΔ, hax1, hax2, ha_neg, hb_not_T1, hbx1, hbx2, hb_neg, hseq_rest⟩, ?_⟩
        intro C
        rw [List.flatMap_cons, extFormula_append]
        simp only [extOfPair, extFormula_cons, extFormula_nil, Finset.union_empty, Finset.mem_union,
          List.mem_cons]
        rw [hmem_rest C]
        constructor
        · rintro ((h | h) | ⟨p, hp, hC⟩)
          · exact ⟨(i, j), Or.inl rfl, Or.inl h⟩
          · exact ⟨(i, j), Or.inl rfl, Or.inr h⟩
          · exact ⟨p, Or.inr hp, hC⟩
        · rintro ⟨p, rfl | hp, hC | hC⟩
          · exact Or.inl (Or.inl hC)
          · exact Or.inl (Or.inr hC)
          · exact Or.inr ⟨p, hp, Or.inl hC⟩
          · exact Or.inr ⟨p, hp, Or.inr hC⟩
    have hpairs_bounds : ∀ p ∈ pairs, p.1 < m + 1 ∧ p.2 < m := by
      intro ⟨i, j⟩ hp
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hp
      rcases hp with ⟨i', hi', j', hj', rfl, rfl⟩
      exact ⟨hi', hj'⟩
    have hpairs_nodup : pairs.Nodup := by
      refine List.nodup_flatMap.2 ⟨fun i _ =>
        List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range,
        List.nodup_range.imp fun hne a ha1 ha2 => ?_⟩
      simp only [List.mem_map, List.mem_range] at ha1 ha2
      rcases ha1 with ⟨_, _, rfl⟩; rcases ha2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    have hpairs_notΓ :
        ∀ p ∈ pairs, aVar p.1 p.2 ∉ formulaVars Γ ∧ bVar p.1 p.2 ∉ formulaVars Γ := by
      intro ⟨i, j⟩ _
      have ha_ge : nextVar ≤ aVar i j := by simp [aVar]
      have hb_ge : nextVar ≤ bVar i j := by simp [bVar]; omega
      dsimp only
      exact ⟨fun h => absurd (hΓbound _ h) (by omega), fun h => absurd (hΓbound _ h) (by omega)⟩
    obtain ⟨hseq1, hmem_ext1⟩ := hext_seq_aux pairs Γ hpairs_bounds hpairs_nodup hpairs_notΓ
    let Φ₁ := Γ ∪ extFormula steps₁
    have hmem_pair : ∀ i < m + 1, ∀ j < m, (i, j) ∈ pairs := fun i hi j hj => by
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, hi, j, hj, rfl⟩
    have ha_mem : ∀ i < m + 1, ∀ j < m,
        {(aVar i j, true), (L i m).negate, (L (m + 1) j).negate} ∈ Φ₁ := by
      intro i hi j hj
      refine Finset.mem_union_right _ ((hmem_ext1 _).2 ⟨(i, j), hmem_pair i hi j hj, Or.inl ?_⟩)
      simp [mem_extTriple]
    have ha1_mem : ∀ i < m + 1, ∀ j < m, {(aVar i j, false), L i m} ∈ Φ₁ := fun i hi j hj =>
      Finset.mem_union_right _ ((hmem_ext1 _).2 ⟨(i, j), hmem_pair i hi j hj,
        Or.inl (by simp [mem_extTriple])⟩)
    have ha2_mem : ∀ i < m + 1, ∀ j < m, {(aVar i j, false), L (m + 1) j} ∈ Φ₁ := fun i hi j hj =>
      Finset.mem_union_right _ ((hmem_ext1 _).2 ⟨(i, j), hmem_pair i hi j hj,
        Or.inl (by simp [mem_extTriple])⟩)
    have hb1_mem : ∀ i < m + 1, ∀ j < m, {(bVar i j, false), (L i j).negate} ∈ Φ₁ :=
      fun i hi j hj =>
      Finset.mem_union_right _ ((hmem_ext1 _).2 ⟨(i, j), hmem_pair i hi j hj,
        Or.inr (by simp [mem_extTriple])⟩)
    have hb2_mem : ∀ i < m + 1, ∀ j < m,
        {(bVar i j, false), (aVar i j, false)} ∈ Φ₁ := fun i hi j hj =>
      Finset.mem_union_right _ ((hmem_ext1 _).2 ⟨(i, j), hmem_pair i hi j hj,
        Or.inr (by simp [mem_extTriple, Std.Sat.Literal.negate])⟩)
    have hb_mem : ∀ i < m + 1, ∀ j < m, {(bVar i j, true), L i j, (aVar i j, true)} ∈ Φ₁ := by
      intro i hi j hj
      refine Finset.mem_union_right _ ((hmem_ext1 _).2 ⟨(i, j), hmem_pair i hi j hj, Or.inr ?_⟩)
      simp [mem_extTriple, Std.Sat.Literal.negate]
    have hphp_Φ₁ : unaryPHP (m + 1) L ⊆ Φ₁ := hphp.trans Finset.subset_union_left
    have hpig_chain : ∀ i < m + 1, ∀ Ψ, Φ₁ ⊆ Ψ →
        ∃ cs : List (Finset (Literal ℕ)), ChainSteps Ψ cs ∧
          unaryPigeonClause m L' i ∈ addClauses Ψ cs ∧ cs.length ≤ 3 * m + 3 := by
      intro i hi Ψ hΨ
      exact derive_new_pigeon hinj aVar bVar ha_fresh hb_fresh (hphp_Φ₁.trans hΨ)
        (fun i' hi' j hj => hΨ (ha_mem i' hi' j hj))
        (fun i' hi' j hj => hΨ (hb1_mem i' hi' j hj))
        (fun i' hi' j hj => hΨ (hb2_mem i' hi' j hj)) hi
    have build_pigs : ∀ (l : List ℕ), (∀ i ∈ l, i < m + 1) →
        ∃ cs : List (Finset (Literal ℕ)), ChainSteps Φ₁ cs ∧
          (∀ i ∈ l, unaryPigeonClause m L' i ∈ addClauses Φ₁ cs) ∧
          cs.length ≤ l.length * (3 * m + 3) := by
      intro l hl
      induction l with
      | nil => exact ⟨[], chainSteps_nil _, fun _ h => by simp at h, by simp⟩
      | cons i rest ih' =>
        obtain ⟨cs1, hcs1, hmem1, hlen1⟩ := ih' fun x hx => hl x (List.mem_cons_of_mem _ hx)
        obtain ⟨cs2, hcs2, hmem2, hlen2⟩ := hpig_chain i (hl i List.mem_cons_self)
          (addClauses Φ₁ cs1) fun D hD => mem_addClauses.2 (Or.inl hD)
        refine ⟨cs1 ++ cs2, chainSteps_append hcs1 hcs2, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · simpa [addClauses_eq_union, List.toFinset_append, Finset.union_assoc] using hmem2
          · rw [addClauses_eq_union, List.toFinset_append, ← Finset.union_assoc]
            exact Finset.mem_union_left _ (by rw [← addClauses_eq_union]; exact hmem1 x hx)
        · rw [List.length_append, List.length_cons, Nat.succ_mul]; omega
    obtain ⟨cs_pigs, hcs_pigs, hpigs_mem, hcs_pigs_len⟩ :=
      build_pigs (List.range (m + 1)) fun i hi => List.mem_range.1 hi
    let holeTriples : List (ℕ × ℕ × ℕ) :=
      ((List.range (m + 1)).flatMap fun x =>
        (List.range (m + 1)).flatMap fun y =>
          (List.range m).map fun j => (x, y, j)).filter fun p => p.1 ≠ p.2.1
    have hhole_triples_len : holeTriples.length ≤ (m + 1) * (m + 1) * m := by
      have h1 : holeTriples.length ≤ ((List.range (m + 1)).flatMap fun x =>
        (List.range (m + 1)).flatMap fun y =>
          (List.range m).map fun j => (x, y, j)).length := List.length_filter_le _ _
      have h2 : ∀ l₁ l₂ l₃ : List ℕ,
          (l₁.flatMap fun x => l₂.flatMap fun y => l₃.map fun j => (x, y, j)).length =
            l₁.length * (l₂.length * l₃.length) := by
        intro l₁ l₂ l₃
        induction l₁ with
        | nil => simp
        | cons x r ih1 =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, ih1]
          have hsub : (l₂.flatMap fun y => l₃.map fun j => (x, y, j)).length =
              l₂.length * l₃.length := by
            induction l₂ with
            | nil => simp
            | cons _ r2 ih2 => simp [ih2, Nat.succ_mul]; omega
          rw [hsub, Nat.succ_mul]; omega
      rw [h2, List.length_range, List.length_range] at h1
      nlinarith
    have build_holes : ∀ (l : List (ℕ × ℕ × ℕ)),
        (∀ p ∈ l, p.1 < m + 1 ∧ p.2.1 < m + 1 ∧ p.2.2 < m ∧ p.1 ≠ p.2.1) →
        ∃ cs : List (Finset (Literal ℕ)), ChainSteps (addClauses Φ₁ cs_pigs) cs ∧
          (∀ p ∈ l, unaryHoleClause L' p.1 p.2.1 p.2.2 ∈ addClauses (addClauses Φ₁ cs_pigs) cs) ∧
          cs.length ≤ l.length * 10 := by
      intro l hl
      induction l with
      | nil => exact ⟨[], chainSteps_nil _, fun _ h => by simp at h, by simp⟩
      | cons p rest ih' =>
        rcases p with ⟨x, y, j⟩
        obtain ⟨cs1, hcs1, hmem1, hlen1⟩ := ih' fun p hp => hl p (List.mem_cons_of_mem _ hp)
        rcases hl (x, y, j) List.mem_cons_self with ⟨hx, hy, hj, hxy⟩
        let Ψ := addClauses (addClauses Φ₁ cs_pigs) cs1
        have hΦ₁Ψ : Φ₁ ⊆ Ψ := fun D hD =>
          mem_addClauses.2 (Or.inl (mem_addClauses.2 (Or.inl hD)))
        obtain ⟨cs2, hcs2, hmem2, hlen2⟩ := derive_new_hole hinj aVar bVar ha_fresh hb_fresh
          (hphp_Φ₁.trans hΦ₁Ψ) (fun i' hi' j' hj' => hΦ₁Ψ (ha1_mem i' hi' j' hj'))
          (fun i' hi' j' hj' => hΦ₁Ψ (ha2_mem i' hi' j' hj'))
          (fun i' hi' j' hj' => hΦ₁Ψ (hb_mem i' hi' j' hj')) hx hy hxy hj
        refine ⟨cs1 ++ cs2, chainSteps_append hcs1 hcs2, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · simpa [Ψ, addClauses_eq_union, List.toFinset_append, Finset.union_assoc] using hmem2
          · rw [addClauses_eq_union, List.toFinset_append, ← Finset.union_assoc]
            exact Finset.mem_union_left _ (by rw [← addClauses_eq_union]; exact hmem1 p hp)
        · rw [List.length_append, List.length_cons, Nat.succ_mul]; omega
    obtain ⟨cs_holes, hcs_holes, hholes_mem, hcs_holes_len⟩ := build_holes holeTriples (by
      intro ⟨x, y, j⟩ hp
      simp only [holeTriples, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
        decide_eq_true_eq] at hp
      rcases hp with ⟨⟨x', hx', y', hy', j', hj', heq⟩, hne⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨hx', hy', hj', hne⟩)
    let nextVar' := nextVar + 2 * ((m + 1) * m)
    let Φ₂ := addClauses (addClauses Φ₁ cs_pigs) cs_holes
    have hphp' : unaryPHP m L' ⊆ Φ₂ := by
      intro C hC
      simp only [unaryPHP, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Finset.mem_biUnion, Finset.mem_filter] at hC
      rcases hC with ⟨x, hx, rfl⟩ | ⟨⟨x, y⟩, ⟨hxy_prod, hxy⟩, j, hj, rfl⟩
      · exact mem_addClauses.2 (Or.inl (hpigs_mem x (List.mem_range.2 hx)))
      · rcases Finset.mem_product.1 hxy_prod with ⟨hx, hy⟩
        rw [Finset.mem_range] at hx hy
        refine hholes_mem (x, y, j) ?_
        simp only [holeTriples, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
          decide_eq_true_eq]
        exact ⟨⟨x, hx, y, hy, j, hj, rfl⟩, hxy⟩
    have hbound' : ∀ x < m + 1, ∀ h < m, (L' x h).1 < nextVar' := fun x hx h hh =>
      (hnew_lt x hx h hh).2
    have hinj' : VarTableInj m L' := fun x₁ hx₁ h₁ hh₁ x₂ hx₂ h₂ hh₂ heq =>
      (hb_fresh x₁ h₁ hx₁ hh₁).2 x₂ h₂ hx₂ hh₂ heq
    have hΦ₁bound : ∀ v ∈ formulaVars Φ₁, v < nextVar' := by
      intro v hv
      rw [formulaVars_union, Finset.mem_union] at hv
      rcases hv with hv | hv
      · have := hΓbound v hv; omega
      · rw [mem_formulaVars] at hv
        rcases hv with ⟨C, hC, hvC⟩
        rcases (hmem_ext1 C).1 hC with ⟨⟨i, j⟩, hp, hC1 | hC2⟩
        · rcases hpairs_bounds (i, j) hp with ⟨hi, hj⟩
          have hvT : v ∈ formulaVars (extTriple (aVar i j) (L i m) (L (m + 1) j)) :=
            mem_formulaVars.2 ⟨C, hC1, hvC⟩
          rw [mem_formulaVars_extTriple] at hvT
          rcases hvT with rfl | rfl | rfl
          · exact (hnew_lt i hi j hj).1
          · have := hbound i (by omega) m (by omega); omega
          · have := hbound (m + 1) (by omega) j (by omega); omega
        · rcases hpairs_bounds (i, j) hp with ⟨hi, hj⟩
          have hvT : v ∈ formulaVars (extTriple (bVar i j) (L i j).negate (aVar i j, false)) :=
            mem_formulaVars.2 ⟨C, hC2, hvC⟩
          rw [mem_formulaVars_extTriple] at hvT
          rcases hvT with rfl | rfl | rfl
          · exact (hnew_lt i hi j hj).2
          · have := hbound i (by omega) j (by omega)
            simpa [Std.Sat.Literal.negate] using Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)
          · exact (hnew_lt i hi j hj).1
    have hΦ₂bound : ∀ v ∈ formulaVars Φ₂, v < nextVar' :=
      formulaVars_addClauses_chainSteps_lt
        (formulaVars_addClauses_chainSteps_lt hΦ₁bound hcs_pigs) hcs_holes
    obtain ⟨steps₂, added₂, hseq2_Φ₂, hres2, hlen2⟩ :=
      ih L' nextVar' hbound' hinj' Φ₂ hΦ₂bound hphp'
    have hΦ₁_sub_Φ₂ : Φ₁ ⊆ Φ₂ := fun D hD =>
      mem_addClauses.2 (Or.inl (mem_addClauses.2 (Or.inl hD)))
    have hseq2_Φ₁ : IsExtSeq Φ₁ steps₂ := isExtSeq_of_subset hΦ₁_sub_Φ₂ hseq2_Φ₂
    have hseq_all : IsExtSeq Γ (steps₁ ++ steps₂) := isExtSeq_append hseq1 hseq2_Φ₁
    have hchain_all : ChainSteps (Φ₁ ∪ extFormula steps₂) (cs_pigs ++ cs_holes) :=
      chainSteps_mono Finset.subset_union_left (chainSteps_append hcs_pigs hcs_holes)
    have hadd_eq : addClauses (Φ₁ ∪ extFormula steps₂) (cs_pigs ++ cs_holes) =
        Φ₂ ∪ extFormula steps₂ := by
      simp only [Φ₂, addClauses_eq_union, List.toFinset_append]
      ext C
      simp only [Finset.mem_union]
      tauto
    have hres_all : IsResProof (Γ ∪ extFormula (steps₁ ++ steps₂))
        ((cs_pigs ++ cs_holes) ++ added₂) := by
      rw [extFormula_append, ← Finset.union_assoc]
      exact isResProof_of_chainSteps hchain_all (hadd_eq ▸ hres2)
    refine ⟨steps₁ ++ steps₂, (cs_pigs ++ cs_holes) ++ added₂, hseq_all, hres_all, ?_⟩
    have hsteps1_len : steps₁.length = 2 * ((m + 1) * m) := by
      have hp_len : pairs.length = (m + 1) * m := by
        have haux : ∀ l₁ l₂ : List ℕ,
            (l₁.flatMap fun i => l₂.map fun j => (i, j)).length = l₁.length * l₂.length := by
          intro l₁ l₂
          induction l₁ with
          | nil => simp
          | cons _ r ih1 => simp [ih1, Nat.succ_mul]; omega
        rw [haux, List.length_range, List.length_range]
      have hfm : ∀ ps : List (ℕ × ℕ), (ps.flatMap extOfPair).length = 2 * ps.length := by
        intro ps
        induction ps with
        | nil => simp
        | cons p r ih1 =>
          rcases p with ⟨a, b⟩
          simp [extOfPair, ih1]; omega
      rw [hfm, hp_len]
    have hcard1 : (extFormula steps₁).card ≤ 6 * ((m + 1) * m) := by
      have := card_extFormula_le steps₁
      omega
    have hcard_all : (extFormula (steps₁ ++ steps₂)).card ≤
        (extFormula steps₁).card + (extFormula steps₂).card := by
      rw [extFormula_append]
      exact Finset.card_union_le _ _
    rw [List.length_append, List.length_append]
    rw [List.length_range] at hcs_pigs_len
    have hholes_bound : cs_holes.length ≤ (m + 1) * (m + 1) * m * 10 :=
      hcs_holes_len.trans (Nat.mul_le_mul_right 10 hhole_triples_len)
    have hpoly : 6 * ((m + 1) * m) + (m + 1) * (3 * m + 3) + (m + 1) * (m + 1) * m * 10 +
        16 * (m + 1) ^ 4 ≤ 16 * (m + 1 + 1) ^ 4 := by
      nlinarith [sq_nonneg m, sq_nonneg (m + 1)]
    omega

end Papers.lipics_stacs_2024_59

end
