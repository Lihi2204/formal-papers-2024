module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cynthia Kop, "A weakly monotonic, logically
   constrained, HORPO-variant", arXiv:2406.18493, https://arxiv.org/abs/2406.18493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Termination
public import Papers.arxiv_2406_18493.Unconstrained

/-!
# Computability and Well-Foundedness of Unconstrained HORPO

Formalization of Definition 2, Lemmas 6–8 (`lem:computability:basics`,
`lem:wellfounded:induction`, `lem:functionscomputable`), and Corollary 2
(`main.tex:360-497`) of Cynthia Kop, *A weakly monotonic, logically constrained,
HORPO-variant* (`arXiv:2406.18493`).

## Main definitions

* `Papers.arxiv_2406_18493.filterArgs`: filtered argument list `[sᵢ | i ∈ π(f)]`.
* `Papers.arxiv_2406_18493.LexRel`: lexicographic extension `(≈, ⊐)_lex` on lists.
* `Papers.arxiv_2406_18493.TerminatingTerm`: termination of a term under `⊐`
  (Definition 2, `main.tex:364`, reusing `Relation.SN` from Cslib).
* `Papers.arxiv_2406_18493.ComputableAt` and `Papers.arxiv_2406_18493.Computable`:
  computability predicate defined by structural recursion on type structures
  (Definition 2, `main.tex:366-368`).

## Main results

* `Papers.arxiv_2406_18493.computable_var`, `Papers.arxiv_2406_18493.Computable.terminating`,
  `Papers.arxiv_2406_18493.Computable.of_ge`: Lemma 6 (`lem:computability:basics`,
  `main.tex:371-380`).
* `Papers.arxiv_2406_18493.computable_of_rpo` and
  `Papers.arxiv_2406_18493.wellfounded_induction`: Lemma 7 (`lem:wellfounded:induction`,
  `main.tex:429-438`).
* `Papers.arxiv_2406_18493.functions_computable`: Lemma 8 (`lem:functionscomputable`,
  `main.tex:471-473`).
* `Papers.arxiv_2406_18493.gt_terminating` and
  `Papers.arxiv_2406_18493.gt_terminating_typed`: Corollary 2 (`main.tex:495-497`).
-/

public section

namespace Papers.arxiv_2406_18493

universe u v

/-! ### Filtered argument lists and lexicographic extension -/

/-- Filter elements of a list `xs` starting at 0-based index `k` by membership in `π`. -/
@[expose] public def filterArgsFrom {α : Type*} (π : Finset ℕ) : ℕ → List α → List α
  | _, [] => []
  | k, a :: xs =>
      if k ∈ π then a :: filterArgsFrom π (k + 1) xs else filterArgsFrom π (k + 1) xs

/-- Filtered argument list `[sᵢ | i ∈ π ∩ {0, …, n - 1}]`. -/
@[expose] public def filterArgs {α : Type*} (π : Finset ℕ) (xs : List α) : List α :=
  filterArgsFrom π 0 xs

/-- Filtering never increases list length. -/
public theorem filterArgsFrom_length_le {α : Type*} (π : Finset ℕ) (k : ℕ) (xs : List α) :
    (filterArgsFrom π k xs).length ≤ xs.length := by
  induction xs generalizing k with
  | nil => exact le_refl 0
  | cons a xs ih =>
    simp only [filterArgsFrom, List.length_cons]
    split_ifs
    · have := ih (k + 1); simp only [List.length_cons]; omega
    · have := ih (k + 1); omega

/-- Filtering never increases list length. -/
public theorem filterArgs_length_le {α : Type*} (π : Finset ℕ) (xs : List α) :
    (filterArgs π xs).length ≤ xs.length :=
  filterArgsFrom_length_le π 0 xs

/-- Membership characterization for `filterArgsFrom`. -/
public theorem mem_filterArgsFrom_iff {α : Type*} {π : Finset ℕ} {k : ℕ} {xs : List α} {a : α} :
    a ∈ filterArgsFrom π k xs ↔
      ∃ (i : ℕ) (hi : i < xs.length), k + i ∈ π ∧ xs[i] = a := by
  induction xs generalizing k with
  | nil => simp [filterArgsFrom]
  | cons x xs ih =>
    simp only [filterArgsFrom]
    split_ifs with hk
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, hmem, hget⟩)
        · exact ⟨0, by simp, by simpa using hk, rfl⟩
        · refine ⟨i + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hmem, ?_⟩
          simpa using hget
      · rintro ⟨i, hi, hmem, hget⟩
        cases i with
        | zero => exact Or.inl hget.symm
        | succ i =>
          refine Or.inr ⟨i, by simp at hi; omega, ?_, ?_⟩
          · simpa [Nat.add_assoc, Nat.add_comm 1 i] using hmem
          · simpa using hget
    · rw [ih]
      constructor
      · rintro ⟨i, hi, hmem, hget⟩
        refine ⟨i + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hmem, ?_⟩
        simpa using hget
      · rintro ⟨i, hi, hmem, hget⟩
        cases i with
        | zero => exact absurd (by simpa using hmem) hk
        | succ i =>
          refine ⟨i, by simp at hi; omega, ?_, ?_⟩
          · simpa [Nat.add_assoc, Nat.add_comm 1 i] using hmem
          · simpa using hget

/-- Membership characterization for `filterArgs`. -/
public theorem mem_filterArgs_iff {α : Type*} {π : Finset ℕ} {xs : List α} {a : α} :
    a ∈ filterArgs π xs ↔ ∃ (i : ℕ) (hi : i < xs.length), i ∈ π ∧ xs[i] = a := by
  simpa [filterArgs] using mem_filterArgsFrom_iff (π := π) (k := 0) (xs := xs) (a := a)

/-- Lexicographic extension `(eqR, gtR)_lex` on lists (`main.tex:435,464-466`). -/
inductive LexRel {α : Type*} (eqR gtR : α → α → Prop) : List α → List α → Prop where
  | head {a b : α} {xs ys : List α} :
      gtR a b → LexRel eqR gtR (a :: xs) (b :: ys)
  | tail {a b : α} {xs ys : List α} :
      eqR a b → LexRel eqR gtR xs ys → LexRel eqR gtR (a :: xs) (b :: ys)

/-- Filtered lists satisfy `LexRel` whenever their filters agree through a witnessing index `i`
at which `gtR` holds and before which `eqR` holds on all regarded indices. -/
private theorem lexRel_filterArgsFrom {α : Type*} {eqR gtR : α → α → Prop}
    {π₁ π₂ : Finset ℕ} {k : ℕ} {ss ts : List α} {i : ℕ}
    (his : i < ss.length) (hit : i < ts.length)
    (hmem₁ : k + i ∈ π₁)
    (hpref : ∀ j ≤ i, k + j ∈ π₁ ↔ k + j ∈ π₂)
    (heq : ∀ (j : ℕ) (hjs : j < ss.length) (hjt : j < ts.length),
      j < i → k + j ∈ π₁ → eqR ss[j] ts[j])
    (hgt : gtR ss[i] ts[i]) :
    LexRel eqR gtR (filterArgsFrom π₁ k ss) (filterArgsFrom π₂ k ts) := by
  induction i generalizing k ss ts with
  | zero =>
    cases ss with
    | nil => simp at his
    | cons s ss =>
      cases ts with
      | nil => simp at hit
      | cons t ts =>
        have hk₁ : k ∈ π₁ := by simpa using hmem₁
        have hk₂ : k ∈ π₂ := (hpref 0 (le_refl 0)).mp hk₁
        simp only [filterArgsFrom, hk₁, hk₂, ↓reduceIte]
        exact .head hgt
  | succ i ih =>
    cases ss with
    | nil => simp at his
    | cons s ss =>
      cases ts with
      | nil => simp at hit
      | cons t ts =>
        have his' : i < ss.length := by simp at his; omega
        have hit' : i < ts.length := by simp at hit; omega
        have hmem₁' : k + 1 + i ∈ π₁ := by
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using hmem₁
        have hpref' : ∀ j ≤ i, k + 1 + j ∈ π₁ ↔ k + 1 + j ∈ π₂ := by
          intro j hj
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hpref (j + 1) (Nat.succ_le_succ hj)
        have heq' : ∀ (j : ℕ) (hjs : j < ss.length) (hjt : j < ts.length),
            j < i → k + 1 + j ∈ π₁ → eqR ss[j] ts[j] := by
          intro j hjs hjt hji hmj
          have hmj' : k + (j + 1) ∈ π₁ := by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hmj
          exact heq (j + 1) (Nat.succ_lt_succ hjs) (Nat.succ_lt_succ hjt)
            (Nat.succ_lt_succ hji) hmj'
        have hgt' : gtR ss[i] ts[i] := by simpa using hgt
        have hrec := ih his' hit' hmem₁' hpref' heq' hgt'
        have hiff0 : k ∈ π₁ ↔ k ∈ π₂ := by simpa using hpref 0 (Nat.zero_le _)
        by_cases hk₁ : k ∈ π₁
        · have hk₂ : k ∈ π₂ := hiff0.mp hk₁
          simp only [filterArgsFrom, hk₁, hk₂, ↓reduceIte]
          have h0 : eqR s t :=
            heq 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ i)
              (by simpa using hk₁)
          exact .tail h0 hrec
        · have hk₂ : k ∉ π₂ := fun h ↦ hk₁ (hiff0.mpr h)
          simp only [filterArgsFrom, hk₁, hk₂, ↓reduceIte]
          exact hrec

/-- Filtered lists satisfy `LexRel` at offset `0`. -/
public theorem lexRel_filterArgs {α : Type*} {eqR gtR : α → α → Prop}
    {π₁ π₂ : Finset ℕ} {ss ts : List α} {i : ℕ}
    (his : i < ss.length) (hit : i < ts.length)
    (hmem₁ : i ∈ π₁)
    (hpref : ∀ j ≤ i, j ∈ π₁ ↔ j ∈ π₂)
    (heq : ∀ (j : ℕ) (hjs : j < ss.length) (hjt : j < ts.length),
      j < i → j ∈ π₁ → eqR ss[j] ts[j])
    (hgt : gtR ss[i] ts[i]) :
    LexRel eqR gtR (filterArgs π₁ ss) (filterArgs π₂ ts) :=
  lexRel_filterArgsFrom his hit (by simpa using hmem₁)
    (fun j hj ↦ by simpa using hpref j hj)
    (fun j hjs hjt hji hmj ↦ heq j hjs hjt hji (by simpa using hmj)) hgt

/-- Bounded-length lists whose elements all satisfy a predicate `C`. -/
private abbrev BoundedList {α : Type*} (C : α → Prop) (B : ℕ) : Type _ :=
  { xs : List α // xs.length ≤ B ∧ ∀ x ∈ xs, C x }

/-- Well-foundedness of `LexRel eqR gtR` on lists of length `≤ B` whose elements lie in a
subset `C` on which `gtR` is well-founded and left-compatible with `eqR` (`main.tex:482-486`). -/
private theorem lexRel_acc_bounded {α : Type*} {eqR gtR : α → α → Prop} {C : α → Prop}
    (heq_refl : ∀ x, C x → eqR x x)
    (heq_trans : ∀ {x y z}, eqR x y → eqR y z → eqR x z)
    (hcomp : ∀ {x y z}, eqR x y → gtR y z → gtR x z)
    (hAcc : ∀ x, C x → Acc (fun b a ↦ gtR a b) x) :
    ∀ (B : ℕ) (xs : BoundedList C B),
      Acc (fun ys xs : BoundedList C B ↦ LexRel eqR gtR xs.1 ys.1) xs := by
  intro B
  induction B with
  | zero =>
    intro ⟨xs, hlen, _⟩
    refine Acc.intro _ fun ⟨ys, _, _⟩ hlex ↦ ?_
    cases xs with
    | nil => cases hlex
    | cons _ _ => simp at hlen
  | succ B ihB =>
    have hcons : ∀ (a : α), C a →
        ∀ (a' : α) (ha' : C a'), eqR a a' →
        ∀ (rest : BoundedList C B),
        Acc (fun ys xs : BoundedList C (B + 1) ↦ LexRel eqR gtR xs.1 ys.1)
          ⟨a' :: rest.1, by simp only [List.length_cons]; have := rest.2.1; omega,
            fun x hx ↦ by
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact ha'
              · exact rest.2.2 x hx'⟩ := by
      intro a ha
      induction hAcc a ha with
      | intro a _ iha =>
        intro a' ha' haa' rest
        induction ihB rest generalizing a' with
        | intro rest _ ihrest =>
          refine Acc.intro _ fun ⟨ys, hlen_ys, hC_ys⟩ hlex ↦ ?_
          cases ys with
          | nil => cases hlex
          | cons b ys' =>
            have hb : C b := hC_ys b (by simp)
            let hys' : BoundedList C B :=
              ⟨ys', by simp only [List.length_cons] at hlen_ys; omega,
                fun x hx ↦ hC_ys x (by simp [hx])⟩
            cases hlex with
            | head hgt =>
              exact iha b (hcomp haa' hgt) hb b hb (heq_refl b hb) hys'
            | tail heq hlex' =>
              exact ihrest hys' hlex' b hb (heq_trans haa' heq)
    intro ⟨xs, hlen, hC⟩
    cases xs with
    | nil =>
      refine Acc.intro _ fun ⟨ys, _, _⟩ hlex ↦ ?_
      cases hlex
    | cons a rest =>
      have ha : C a := hC a (by simp)
      let hrest : BoundedList C B :=
        ⟨rest, by simp only [List.length_cons] at hlen; omega,
          fun x hx ↦ hC x (by simp [hx])⟩
      exact hcons a ha a ha (heq_refl a ha) hrest

/-! ### Definition 2: Terminating and computable terms (`main.tex:363-369`) -/

/-- A term `s` is terminating if it is strongly normalizing under `⊐` (Definition 2,
`main.tex:364`), reusing `Relation.SN` from Cslib. -/
public abbrev TerminatingTerm {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var)
    (s : RawTerm Sym Var) : Prop :=
  Relation.SN (Gt S) s

/-- Equivalence with the paper's no-infinite-descending-sequence formulation (`main.tex:364`),
directly via `Cslib`'s `Relation.SN.iff_isEmpty_chain`. -/
public theorem terminatingTerm_iff_no_chain {Sym : Type u} {Var : Type v}
    {S : HORPOSystem Sym Var} {s : RawTerm Sym Var} :
    TerminatingTerm S s ↔
      IsEmpty { f : ℕ → RawTerm Sym Var | f 0 = s ∧ ∀ n, Gt S (f n) (f (n + 1)) } :=
  Relation.SN.iff_isEmpty_chain

/-- Type-indexed computability predicate (Definition 2, `main.tex:366-368`), defined by
structural recursion on collapsed type structures. -/
public def ComputableAt {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var) :
    TypeStruct → RawTerm Sym Var → Prop
  | .base _, s =>
      HasType S.symType S.varType s (.base PUnit.unit) ∧ TerminatingTerm S s
  | .arrow σ τ, s =>
      HasType S.symType S.varType s (.arrow σ τ) ∧
      ∀ u, ComputableAt S σ u → ComputableAt S τ (.app s u)

/-- A term `s` is computable if it is computable at its type structure (`main.tex:366-368`). -/
public def Computable {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var)
    (s : RawTerm Sym Var) : Prop :=
  ∃ τ, ComputableAt S τ s

/-- A `ComputableAt S τ s` term has type structure `τ`. -/
public theorem ComputableAt.hasType {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {τ : TypeStruct} {s : RawTerm Sym Var} (h : ComputableAt S τ s) :
    HasType S.symType S.varType s τ := by
  cases τ with
  | base u => cases u; exact h.1
  | arrow σ τ => exact h.1

/-- Application of computable terms is computable. -/
public theorem ComputableAt.app {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {σ τ : TypeStruct} {s u : RawTerm Sym Var}
    (hs : ComputableAt S (.arrow σ τ) s) (hu : ComputableAt S σ u) :
    ComputableAt S τ (.app s u) :=
  hs.2 u hu

/-- `ComputableAt` agrees with `Computable` given a typing derivation. -/
public theorem computableAt_iff_computable {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {τ : TypeStruct} {s : RawTerm Sym Var}
    (hs : HasType S.symType S.varType s τ) :
    ComputableAt S τ s ↔ Computable S s := by
  constructor
  · intro h; exact ⟨τ, h⟩
  · rintro ⟨τ', h'⟩
    have heq : τ' = τ := h'.hasType.unique hs
    exact heq ▸ h'

/-- Spine characterization of `ComputableAt`: `s :: σ₁ ⇒ … ⇒ σₘ ⇒ ι` is computable iff
for all computable `t₁ :: σ₁, …, tₘ :: σₘ`, `s t₁ ⋯ tₘ` is terminating (`main.tex:366-368`). -/
public theorem computableAt_iff_applyList {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {τ : TypeStruct} {s : RawTerm Sym Var} :
    ComputableAt S τ s ↔
      HasType S.symType S.varType s τ ∧
      ∀ ts, List.Forall₂ (fun t σ ↦ ComputableAt S σ t) ts (argTypes τ) →
        TerminatingTerm S (applyList s ts) := by
  induction τ generalizing s with
  | base u =>
    cases u
    simp only [ComputableAt, argTypes_base]
    constructor
    · rintro ⟨hs, hterm⟩
      refine ⟨hs, fun ts hfa ↦ ?_⟩
      cases hfa
      exact hterm
    · rintro ⟨hs, hall⟩
      exact ⟨hs, hall [] .nil⟩
  | arrow σ τ _ ihτ =>
    simp only [ComputableAt, argTypes_arrow]
    constructor
    · rintro ⟨hs, happ⟩
      refine ⟨hs, fun ts hfa ↦ ?_⟩
      cases hfa with
      | cons hu hrest =>
        exact (ihτ.mp (happ _ hu)).2 _ hrest
    · rintro ⟨hs, hall⟩
      refine ⟨hs, fun u hu ↦ ihτ.mpr ⟨.app hs hu.hasType, fun ts hrest ↦ ?_⟩⟩
      exact hall (u :: ts) (.cons hu hrest)

/-- Iterated application of computable terms to a computable head is computable. -/
public theorem ComputableAt.applyList {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {σs : List TypeStruct} {τ : TypeStruct} {s : RawTerm Sym Var}
    {ts : List (RawTerm Sym Var)}
    (hs : ComputableAt S (mkArrowList σs τ) s)
    (hts : List.Forall₂ (fun t σ ↦ ComputableAt S σ t) ts σs) :
    ComputableAt S τ (applyList s ts) := by
  induction hts generalizing s with
  | nil => exact hs
  | cons ht _ ih => exact ih (hs.app ht)

/-! ### Helper lemmas for iterated application monotonicity -/

/-- Iterated `EqRel` application monotonicity on a spine of arguments. -/
private theorem eqRel_applyList_left {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} {us : List (RawTerm Sym Var)} {σs : List TypeStruct}
    {τ : TypeStruct}
    (hs : HasType S.symType S.varType s (mkArrowList σs τ))
    (hus : List.Forall₂ (HasType S.symType S.varType) us σs)
    (hst : EqRel S s t) :
    EqRel S (applyList s us) (applyList t us) := by
  induction hus generalizing s t with
  | nil => exact hst
  | cons hu _ ih =>
    exact ih (.app hs hu) (hst.app_mono hs hu (EqRel.refl S hu))

/-- Iterated `Gt.leftmono` on a spine of arguments. -/
private theorem gt_applyList_left {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} {us : List (RawTerm Sym Var)} {σs : List TypeStruct}
    {τ : TypeStruct}
    (hs : HasType S.symType S.varType s (mkArrowList σs τ))
    (hus : List.Forall₂ (HasType S.symType S.varType) us σs)
    (hst : Gt S s t) :
    Gt S (applyList s us) (applyList t us) := by
  induction hus generalizing s t with
  | nil => exact hst
  | cons hu _ ih =>
    exact ih (.app hs hu) (Gt.leftmono hst hs (Ge.refl S hu) hu)

/-- A componentwise weak decrease with at least one strict decrease implies `LexRel`. -/
private theorem lexRel_of_ge_and_gt {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {ss ts : List (RawTerm Sym Var)}
    (hLen : ss.length = ts.length)
    (hge : ∀ (j : ℕ) (hj : j < ss.length), Ge S ss[j] (ts[j]'(hLen ▸ hj)))
    (i : ℕ) (hi : i < ss.length) (hgt : Gt S ss[i] (ts[i]'(hLen ▸ hi))) :
    LexRel (EqRel S) (Gt S) ss ts := by
  induction ss generalizing ts i with
  | nil => simp at hi
  | cons s ss ih =>
    cases ts with
    | nil => simp at hLen
    | cons t ts =>
      cases i with
      | zero => exact .head hgt
      | succ i =>
        have hLen' : ss.length = ts.length := by simpa using hLen
        have h0 := hge 0 (by simp)
        cases h0 with
        | ge_gt h0gt => exact .head h0gt
        | ge_eq h0eq =>
          refine .tail h0eq (ih hLen' (fun j hj ↦ ?_) i (by simp at hi; omega) ?_)
          · exact hge (j + 1) (Nat.succ_lt_succ hj)
          · exact hgt

/-- Filtered componentwise weak decrease with at least one strict decrease implies `LexRel`
on filtered argument lists. -/
private theorem lexRel_filterArgsFrom_of_ge_and_gt {Sym : Type u} {Var : Type v}
    {S : HORPOSystem Sym Var} {π : Finset ℕ} {k : ℕ}
    {ss ts : List (RawTerm Sym Var)}
    (hLen : ss.length = ts.length)
    (hge : ∀ (j : ℕ) (hj : j < ss.length), k + j ∈ π → Ge S ss[j] (ts[j]'(hLen ▸ hj)))
    (i : ℕ) (hi : i < ss.length) (hmem : k + i ∈ π)
    (hgt : Gt S ss[i] (ts[i]'(hLen ▸ hi))) :
    LexRel (EqRel S) (Gt S) (filterArgsFrom π k ss) (filterArgsFrom π k ts) := by
  induction ss generalizing k ts i with
  | nil => simp at hi
  | cons s ss ih =>
    cases ts with
    | nil => simp at hLen
    | cons t ts =>
      have hLen' : ss.length = ts.length := by simpa using hLen
      cases i with
      | zero =>
        have hk : k ∈ π := by simpa using hmem
        simp only [filterArgsFrom, hk, ↓reduceIte]
        exact .head hgt
      | succ i =>
        have hi' : i < ss.length := by simp at hi; omega
        have hmem' : k + 1 + i ∈ π := by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hmem
        have hge' : ∀ (j : ℕ) (hj : j < ss.length), k + 1 + j ∈ π →
            Ge S ss[j] (ts[j]'(hLen' ▸ hj)) := by
          intro j hj hmj
          have hmj' : k + (j + 1) ∈ π := by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hmj
          exact hge (j + 1) (Nat.succ_lt_succ hj) hmj'
        have hrec := ih hLen' hge' i hi' hmem' (by simpa using hgt)
        by_cases hk : k ∈ π
        · simp only [filterArgsFrom, hk, ↓reduceIte]
          have h0 := hge 0 (by simp) (by simpa using hk)
          cases h0 with
          | ge_gt h0gt => exact .head h0gt
          | ge_eq h0eq => exact .tail h0eq hrec
        · simp only [filterArgsFrom, hk, ↓reduceIte]
          exact hrec

/-! ### Lemma 6 (`lem:computability:basics`, `main.tex:371-426`) -/

/-- Mutual induction proving all three clauses of Lemma 6 (`lem:computability:basics`,
`main.tex:371-426`) simultaneously by strong induction on `typeSize τ`. -/
private theorem computability_basics_aux {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var) :
    ∀ (τ : TypeStruct),
      (∀ x : Var, S.varType x = τ → ComputableAt S τ (.var x)) ∧
      (∀ s, ComputableAt S τ s → TerminatingTerm S s) ∧
      (∀ s t, ComputableAt S τ s → Ge S s t → ComputableAt S τ t) := by
  intro τ
  induction hsz : typeSize τ using Nat.strong_induction_on generalizing τ with
  | ind n ih =>
    have ih_arg : ∀ σ ∈ argTypes τ,
        (∀ x : Var, S.varType x = σ → ComputableAt S σ (.var x)) ∧
        (∀ s, ComputableAt S σ s → TerminatingTerm S s) ∧
        (∀ s t, ComputableAt S σ s → Ge S s t → ComputableAt S σ t) := by
      intro σ hσ
      exact ih (typeSize σ) (hsz ▸ typeSize_lt_of_mem_argTypes hσ) σ rfl
    refine ⟨?_, ?_, ?_⟩
    · -- Part (1): Every variable `x :: τ` is computable.
      intro x hx
      rw [computableAt_iff_applyList]
      refine ⟨hx ▸ HasType.var x, fun ts hts ↦ ?_⟩
      let C : RawTerm Sym Var → Prop := fun u ↦ ∃ σ ∈ argTypes τ, ComputableAt S σ u
      have hAccLex : ∀ (xs : BoundedList C (argTypes τ).length),
          Acc (fun ys xs : BoundedList C (argTypes τ).length ↦
            LexRel (EqRel S) (Gt S) xs.1 ys.1) xs := by
        refine lexRel_acc_bounded
          (fun u ⟨σ, _, hcu⟩ ↦ EqRel.refl S hcu.hasType)
          (fun h₁ h₂ ↦ h₁.trans h₂)
          (fun h₁ h₂ ↦ h₁.comp_gt h₂)
          (fun u ⟨σ, hσ, hcu⟩ ↦ (ih_arg σ hσ).2.1 u hcu)
          (argTypes τ).length
      have hts_len : ts.length = (argTypes τ).length := hts.length_eq
      have hts_C : ∀ u ∈ ts, C u := by
        intro u hu
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        have hiσ : i < (argTypes τ).length := hts_len ▸ hi
        exact ⟨(argTypes τ)[i], List.getElem_mem hiσ,
          (List.forall₂_iff_get.mp hts).2 i hi hiσ⟩
      have hmain : ∀ (xs : BoundedList C (argTypes τ).length),
          List.Forall₂ (fun t σ ↦ ComputableAt S σ t) xs.1 (argTypes τ) →
          TerminatingTerm S (applyList (.var x) xs.1) := by
        intro xs
        induction hAccLex xs with
        | intro xs _ ihxs =>
          intro hfa
          refine Relation.SN.intro fun w hw ↦ ?_
          have hw_mono : ∃ ts', w = applyList (.var x) ts' ∧
              ∃ (hLen : xs.1.length = ts'.length),
                (∀ (j : ℕ) (hj : j < xs.1.length), Ge S xs.1[j] (ts'[j]'(hLen ▸ hj))) ∧
                (∃ (i : ℕ) (hi : i < xs.1.length), Gt S xs.1[i] (ts'[i]'(hLen ▸ hi))) := by
            generalize hs : applyList (.var x) xs.1 = s at hw
            cases hw with
            | @gt_mono y ss' ts' _ _ _ hLen hge i hi hgt =>
              obtain ⟨rfl, rfl⟩ := applyList_var_inj hs.symm
              exact ⟨ts', rfl, hLen, hge, i, hi, hgt⟩
            | @gt_args f g ss' ts' _ _ _ _ _ _ _ _ _ _ _ _ =>
              exact absurd hs (applyList_var_ne_sym x f xs.1 ss')
            | gt_rpo _ _ hrpo =>
              cases hrpo with
              | @rpo_select f ss' _ _ _ _ _ _ _ _ _ _ =>
                exact absurd hs (applyList_var_ne_sym x f xs.1 ss')
              | @rpo_appl f ss' _ _ _ _ _ _ _ _ _ =>
                exact absurd hs (applyList_var_ne_sym x f xs.1 ss')
              | @rpo_copy f _ ss' _ _ _ _ _ _ _ _ =>
                exact absurd hs (applyList_var_ne_sym x f xs.1 ss')
              | @rpo_lex f _ ss' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                exact absurd hs (applyList_var_ne_sym x f xs.1 ss')
          obtain ⟨ts', rfl, hLen, hge, i, hi, hgt⟩ := hw_mono
          have hfa' : List.Forall₂ (fun t σ ↦ ComputableAt S σ t) ts' (argTypes τ) := by
            rw [List.forall₂_iff_get]
            have hlen_ts' : ts'.length = (argTypes τ).length := hLen.symm.trans hfa.length_eq
            refine ⟨hlen_ts', fun j hj hjσ ↦ ?_⟩
            have hjx : j < xs.1.length := hLen ▸ hj
            have hcj := (List.forall₂_iff_get.mp hfa).2 j hjx hjσ
            exact (ih_arg (argTypes τ)[j] (List.getElem_mem hjσ)).2.2 _ _ hcj (hge j hjx)
          have hts'_C : ∀ u ∈ ts', C u := by
            intro u hu
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
            have hjσ : j < (argTypes τ).length := hLen.symm.trans hfa.length_eq ▸ hj
            exact ⟨(argTypes τ)[j], List.getElem_mem hjσ,
              (List.forall₂_iff_get.mp hfa').2 j hj hjσ⟩
          let ys : BoundedList C (argTypes τ).length :=
            ⟨ts', le_of_eq (hLen.symm.trans hfa.length_eq), hts'_C⟩
          exact ihxs ys (lexRel_of_ge_and_gt hLen hge i hi hgt) hfa'
      exact hmain ⟨ts, le_of_eq hts_len, hts_C⟩ hts
    · -- Part (2): Every computable term `s :: τ` is terminating.
      intro s hs
      have hex : ∀ σs : List TypeStruct, (∀ σ ∈ σs, σ ∈ argTypes τ) →
          ∃ xs : List (RawTerm Sym Var),
            List.Forall₂ (fun t σ ↦ ComputableAt S σ t) xs σs := by
        intro σs
        induction σs with
        | nil => intro _; exact ⟨[], .nil⟩
        | cons σ σs ihσ =>
          intro hsub
          obtain ⟨x, hx⟩ := S.var_inhabited σ
          have hx_comp : ComputableAt S σ (.var x) :=
            (ih_arg σ (hsub σ (by simp))).1 x hx
          obtain ⟨xs, hxs⟩ := ihσ (fun σ' hσ' ↦ hsub σ' (by simp [hσ']))
          exact ⟨.var x :: xs, .cons hx_comp hxs⟩
      obtain ⟨xs, hxs⟩ := hex (argTypes τ) (fun _ h ↦ h)
      have hterm_app : TerminatingTerm S (applyList s xs) :=
        (computableAt_iff_applyList.mp hs).2 xs hxs
      have hxs_ty : List.Forall₂ (HasType S.symType S.varType) xs (argTypes τ) :=
        hxs.imp (fun _ _ h ↦ h.hasType)
      have hs_ty : HasType S.symType S.varType s
          (mkArrowList (argTypes τ) (.base (retSort τ))) := by
        simpa [mkArrowList_argTypes_retSort] using hs.hasType
      have hstep : ∀ a b, HasType S.symType S.varType a τ → Gt S a b →
          Gt S (applyList a xs) (applyList b xs) := by
        intro a b ha hab
        exact gt_applyList_left ((mkArrowList_argTypes_retSort τ).symm ▸ ha) hxs_ty hab
      have hsn : ∀ t, HasType S.symType S.varType t τ →
          TerminatingTerm S (applyList t xs) → TerminatingTerm S t := by
        intro t
        have hsn_gen : ∀ u, TerminatingTerm S u →
            ∀ t, HasType S.symType S.varType t τ → u = applyList t xs → TerminatingTerm S t := by
          intro u hu
          induction hu with
          | intro u _ ihu =>
            intro t ht rfl
            refine Relation.SN.intro fun t' htt' ↦ ?_
            exact ihu (applyList t' xs) (hstep t t' ht htt') t' (Gt.hasType_right htt' ht) rfl
        intro ht hterm_t
        exact hsn_gen (applyList t xs) hterm_t t ht rfl
      exact hsn s hs.hasType hterm_app
    · -- Part (3): Computability is downward-closed under `⊒`.
      intro s t hs hge
      rw [computableAt_iff_applyList] at hs ⊢
      obtain ⟨hs_ty, hs_term⟩ := hs
      refine ⟨Ge.hasType_right hge hs_ty, fun us hus ↦ ?_⟩
      have hus_ty : List.Forall₂ (HasType S.symType S.varType) us (argTypes τ) :=
        hus.imp (fun _ _ h ↦ h.hasType)
      have hterm_s : TerminatingTerm S (applyList s us) := hs_term us hus
      cases hge with
      | ge_eq heq =>
        have heq_app : EqRel S (applyList s us) (applyList t us) :=
          eqRel_applyList_left ((mkArrowList_argTypes_retSort τ).symm ▸ hs_ty) hus_ty heq
        refine Relation.SN.intro fun w hw ↦ ?_
        exact hterm_s.of_rel (heq_app.comp_gt hw)
      | ge_gt hgt =>
        have hgt_app : Gt S (applyList s us) (applyList t us) :=
          gt_applyList_left ((mkArrowList_argTypes_retSort τ).symm ▸ hs_ty) hus_ty hgt
        exact hterm_s.of_rel hgt_app

/-- Lemma 6, part 1 (`lem:computability:basics:vars`, `main.tex:373-374`):
every variable is computable. -/
public theorem computable_var {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var) (x : Var) :
    Computable S (.var x) :=
  ⟨S.varType x, (computability_basics_aux S (S.varType x)).1 x rfl⟩

/-- Lemma 6, part 2 (`lem:computability:basics:compterm`, `main.tex:375-376`):
every computable term is terminating. -/
public theorem Computable.terminating {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s : RawTerm Sym Var} (h : Computable S s) :
    TerminatingTerm S s := by
  obtain ⟨τ, hτ⟩ := h
  exact (computability_basics_aux S τ).2.1 s hτ

/-- Lemma 6, part 3 (`lem:computability:basics:decrease`, `main.tex:377-378`):
if `s` is computable and `s ⊒ t`, then `t` is computable. -/
public theorem Computable.of_ge {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} (hs : Computable S s) (hge : Ge S s t) :
    Computable S t := by
  obtain ⟨τ, hτ⟩ := hs
  exact ⟨τ, (computability_basics_aux S τ).2.2 s t hτ hge⟩

/-- Replacing unfiltered arguments of a computable function symbol by variables yields an
equivalent computable term, hence `g t₁ ⋯ tₖ` is computable whenever `g` and its regarded
arguments are computable (`main.tex:449-451`). -/
private theorem computable_sym_applyList_of_filtered {Sym : Type u} {Var : Type v}
    {S : HORPOSystem Sym Var} {g : Sym} {ts : List (RawTerm Sym Var)} {τ : TypeStruct}
    (hg : Computable S (.sym g))
    (ht : HasType S.symType S.varType (applyList (.sym g) ts) τ)
    (hargs : ∀ (i : ℕ) (hi : i < ts.length), i ∈ S.filter g → Computable S ts[i]) :
    Computable S (applyList (.sym g) ts) := by
  classical
  obtain ⟨σs, hh, hfa⟩ := hasType_applyList_iff.mp ht
  have hty_eq : S.symType g = mkArrowList σs τ := (HasType.sym g).unique hh
  have hlen : ts.length = σs.length := hfa.length_eq
  let ts' : List (RawTerm Sym Var) :=
    List.ofFn fun (i : Fin ts.length) ↦
      if i.1 ∈ S.filter g then ts[i.1]
      else .var (Classical.choose (S.var_inhabited (σs[i.1]'(hlen ▸ i.2))))
  have hlen' : ts'.length = ts.length := by simp [ts']
  have hfa' : List.Forall₂ (fun t σ ↦ ComputableAt S σ t) ts' σs := by
    rw [List.forall₂_iff_get]
    refine ⟨hlen'.trans hlen, fun i hi hiσ ↦ ?_⟩
    have hi_ts : i < ts.length := hlen' ▸ hi
    change ComputableAt S σs[i] ts'[i]
    have hget : ts'[i] = if i ∈ S.filter g then ts[i]
        else .var (Classical.choose (S.var_inhabited σs[i])) := by
      simp [ts']
    rw [hget]
    split_ifs with hmem
    · have hty_i : HasType S.symType S.varType ts[i] σs[i] :=
        (List.forall₂_iff_get.mp hfa).2 i hi_ts hiσ
      exact (computableAt_iff_computable hty_i).mpr (hargs i hi_ts hmem)
    · have hspec := Classical.choose_spec (S.var_inhabited σs[i])
      exact (computability_basics_aux S σs[i]).1 _ hspec
  have hg_at : ComputableAt S (mkArrowList σs τ) (.sym g) :=
    (computableAt_iff_computable (hty_eq ▸ HasType.sym g)).mpr hg
  have hcomp' : Computable S (applyList (.sym g) ts') :=
    ⟨τ, hg_at.applyList hfa'⟩
  have hty' : HasType S.symType S.varType (applyList (.sym g) ts') τ :=
    (hg_at.applyList hfa').hasType
  have heq : EqRel S (applyList (.sym g) ts') (applyList (.sym g) ts) := by
    refine .args hty' ht rfl (S.precEq_refl g) rfl hlen' fun i hi hmem ↦ ?_
    have hi_ts : i < ts.length := hlen' ▸ hi
    have hget : ts'[i] = ts[i] := by simp [ts', hmem]
    rw [hget]
    have hty_i : HasType S.symType S.varType ts[i] (σs[i]'(hlen ▸ hi_ts)) :=
      (List.forall₂_iff_get.mp hfa).2 i hi_ts (hlen ▸ hi_ts)
    exact EqRel.refl S hty_i
  exact hcomp'.of_ge (.ge_eq heq)

/-! ### Lemma 7 (`lem:wellfounded:induction`, `main.tex:429-469`) -/

/-- Lemma 7 (`lem:wellfounded:induction`, sharpened form requiring computability on regarded
arguments in hypothesis (3), `main.tex:429-469`): if `f s₁ ⋯ sₙ ⊐⊐ t`, then `t` is computable. -/
public theorem computable_of_rpo {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {f : Sym} {ss : List (RawTerm Sym Var)} {t : RawTerm Sym Var}
    (h1 : ∀ g, S.precGt f g → Computable S (.sym g))
    (h2 : ∀ (i : ℕ) (hi : i < ss.length), i ∈ S.filter f → Computable S ss[i])
    (h3 : ∀ (g : Sym) (ts : List (RawTerm Sym Var)),
      S.precEq f g →
      HasType S.symType S.varType (applyList (.sym g) ts) (.base PUnit.unit) →
      (∀ (j : ℕ) (hj : j < ts.length), j ∈ S.filter g → Computable S ts[j]) →
      LexRel (EqRel S) (Gt S) (filterArgs (S.filter f) ss) (filterArgs (S.filter g) ts) →
      TerminatingTerm S (applyList (.sym g) ts))
    (hrpo : Rpo S (applyList (.sym f) ss) t) :
    Computable S t := by
  have hgen : ∀ {k : DecKind} {s t : RawTerm Sym Var}, DecRel S k s t →
      k = .rpo → s = applyList (.sym f) ss → Computable S t := by
    intro k s t hrel
    induction hrel with
    | ge_eq _ => intro hk; cases hk
    | ge_gt _ _ => intro hk; cases hk
    | gt_mono _ _ _ _ _ _ _ _ _ => intro hk; cases hk
    | gt_args _ _ _ _ _ _ _ _ _ _ _ _ _ => intro hk; cases hk
    | gt_rpo _ _ _ _ => intro hk; cases hk
    | @rpo_select f' ss' t' _ _ _ _ _ i hi hmem hge _ =>
      intro _ hs
      obtain ⟨rfl, rfl⟩ := applyList_sym_inj hs
      exact (h2 i hi hmem).of_ge hge
    | @rpo_appl f' ss' t₀ ts _ τt _ ht _ _ _ ih₀ ihs =>
      intro _ hs
      obtain ⟨rfl, rfl⟩ := applyList_sym_inj hs
      obtain ⟨σs, ht₀, hfa⟩ := hasType_applyList_iff.mp ht
      have hc₀ : ComputableAt S (mkArrowList σs τt) t₀ :=
        (computableAt_iff_computable ht₀).mpr (ih₀ rfl rfl)
      have hcs : List.Forall₂ (fun u σ ↦ ComputableAt S σ u) ts σs := by
        rw [List.forall₂_iff_get]
        refine ⟨hfa.length_eq, fun i hi hiσ ↦ ?_⟩
        have hty_i := (List.forall₂_iff_get.mp hfa).2 i hi hiσ
        exact (computableAt_iff_computable hty_i).mpr (ihs i hi rfl rfl)
      exact ⟨τt, hc₀.applyList hcs⟩
    | @rpo_copy f' g ss' ts _ _ _ ht _ hpgt _ ih =>
      intro _ hs
      obtain ⟨rfl, rfl⟩ := applyList_sym_inj hs
      exact computable_sym_applyList_of_filtered (h1 g hpgt) ht
        (fun i hi hmem ↦ ih i hi hmem rfl rfl)
    | @rpo_lex f' g ss' ts _ τt _ ht _ hpeq i his hit hmemf hmemg hpref heqs hgt _ _ ihrpo =>
      intro _ hs
      obtain ⟨rfl, rfl⟩ := applyList_sym_inj hs.symm
      refine ⟨τt, computableAt_iff_applyList.mpr ⟨ht, fun us hus ↦ ?_⟩⟩
      rw [← applyList_append]
      have hus_ty : List.Forall₂ (HasType S.symType S.varType) us (argTypes τt) :=
        hus.imp (fun _ _ h ↦ h.hasType)
      have hfull_ty : HasType S.symType S.varType (applyList (.sym g) (ts ++ us))
          (.base PUnit.unit) := by
        rw [applyList_append]
        have hr : retSort τt = PUnit.unit := rfl
        have ht' : HasType S.symType S.varType (applyList (.sym g) ts)
            (mkArrowList (argTypes τt) (.base PUnit.unit)) :=
          hr ▸ (mkArrowList_argTypes_retSort τt).symm ▸ ht
        exact hasType_applyList_iff.mpr ⟨argTypes τt, ht', hus_ty⟩
      have hcomp_all : ∀ (j : ℕ) (hj : j < (ts ++ us).length), j ∈ S.filter g →
          Computable S (ts ++ us)[j] := by
        intro j hj hmemj
        by_cases hlt_ts : j < ts.length
        · rw [List.getElem_append_left hlt_ts]
          rcases lt_trichotomy j i with hji | rfl | hij
          · have hmemf_j : j ∈ S.filter f := (hpref j (le_of_lt hji)).mpr hmemj
            have hjs : j < ss.length := lt_trans hji his
            exact (h2 j hjs hmemf_j).of_ge (.ge_eq (heqs j hjs hlt_ts hji hmemf_j))
          · exact (h2 j his hmemf).of_ge (.ge_gt hgt)
          · exact ihrpo j hlt_ts hij hmemj rfl rfl
        · have hge_ts : ts.length ≤ j := Nat.le_of_not_lt hlt_ts
          have hsub : j - ts.length < us.length := by
            simp only [List.length_append] at hj; omega
          rw [List.getElem_append_right hge_ts]
          have hsubσ : j - ts.length < (argTypes τt).length := hus.length_eq ▸ hsub
          exact ⟨(argTypes τt)[j - ts.length], (List.forall₂_iff_get.mp hus).2 _ hsub hsubσ⟩
      have hit' : i < (ts ++ us).length := by simp; omega
      have hlex : LexRel (EqRel S) (Gt S) (filterArgs (S.filter f) ss)
          (filterArgs (S.filter g) (ts ++ us)) := by
        refine lexRel_filterArgs his hit' hmemf hpref (fun j hjs hjt hji hmemj ↦ ?_) ?_
        · have hjt' : j < ts.length := lt_trans hji hit
          rw [List.getElem_append_left hjt']
          exact heqs j hjs hjt' hji hmemj
        · rw [List.getElem_append_left hit]
          exact hgt
      exact h3 g (ts ++ us) hpeq hfull_ty hcomp_all hlex
  exact hgen hrpo rfl rfl

/-- Lemma 7 (`lem:wellfounded:induction`, literal statement, `main.tex:429-438`):
follows directly from the sharper `computable_of_rpo`. -/
public theorem wellfounded_induction {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {f : Sym} {ss : List (RawTerm Sym Var)} {t : RawTerm Sym Var}
    (h1 : ∀ g, S.precGt f g → Computable S (.sym g))
    (h2 : ∀ (i : ℕ) (hi : i < ss.length), i ∈ S.filter f → Computable S ss[i])
    (h3 : ∀ (g : Sym) (ts : List (RawTerm Sym Var)),
      S.precEq f g →
      LexRel (EqRel S) (Gt S) (filterArgs (S.filter f) ss) (filterArgs (S.filter g) ts) →
      TerminatingTerm S (applyList (.sym g) ts))
    (hrpo : Rpo S (applyList (.sym f) ss) t) :
    Computable S t :=
  computable_of_rpo h1 h2 (fun g ts hpeq _ _ hlex ↦ h3 g ts hpeq hlex) hrpo

/-! ### Lemma 8 (`lem:functionscomputable`) and Corollary 2 (`main.tex:471-497`) -/

/-- Lemma 8 (`lem:functionscomputable`, `main.tex:471-493`): every function symbol is computable. -/
public theorem functions_computable {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var)
    (f : Sym) : Computable S (.sym f) := by
  induction S.precGt_wf.apply f with
  | intro f _ ih_prec =>
    obtain ⟨B, hB⟩ := S.arity_bounded f
    have hAccLex : ∀ (xs : BoundedList (Computable S) B),
        Acc (fun ys xs : BoundedList (Computable S) B ↦
          LexRel (EqRel S) (Gt S) xs.1 ys.1) xs :=
      lexRel_acc_bounded
        (fun u ⟨_, hcu⟩ ↦ EqRel.refl S hcu.hasType)
        (fun h₁ h₂ ↦ h₁.trans h₂)
        (fun h₁ h₂ ↦ h₁.comp_gt h₂)
        (fun u hu ↦ hu.terminating)
        B
    have hmain : ∀ (xs : BoundedList (Computable S) B),
        ∀ (g : Sym) (ss : List (RawTerm Sym Var)),
          S.precEq f g →
          HasType S.symType S.varType (applyList (.sym g) ss) (.base PUnit.unit) →
          (∀ (i : ℕ) (hi : i < ss.length), i ∈ S.filter g → Computable S ss[i]) →
          filterArgs (S.filter g) ss = xs.1 →
          TerminatingTerm S (applyList (.sym g) ss) := by
      intro xs
      induction hAccLex xs with
      | intro xs _ ihxs =>
        intro g ss hfg hty hcomp hxs_eq
        refine Relation.SN.intro fun t hgt ↦ ?_
        generalize hs : applyList (.sym g) ss = s at hgt
        cases hgt with
        | @gt_mono x ss' ts' _ _ _ _ _ _ _ _ =>
          exact absurd hs.symm (applyList_var_ne_sym x g ss' ss)
        | @gt_args g' h ss' ts' τ' hs' ht' _ hgh hfilt hLen hge i hi hmem hgti =>
          obtain ⟨rfl, rfl⟩ := applyList_sym_inj hs.symm
          have hτ' : τ' = .base PUnit.unit := hs'.unique hty
          subst hτ'
          have hfh : S.precEq f h := S.precEq_trans hfg hgh
          have hcomp_t : ∀ (j : ℕ) (hj : j < ts'.length), j ∈ S.filter h →
              Computable S ts'[j] := by
            intro j hj hmemj
            have hj' : j < ss'.length := hLen ▸ hj
            have hmemg : j ∈ S.filter g' := hfilt ▸ hmemj
            exact (hcomp j hj' hmemg).of_ge (hge j hj' hmemg)
          have hts'_len : (filterArgs (S.filter h) ts').length ≤ B := by
            have hle1 := filterArgs_length_le (S.filter h) ts'
            obtain ⟨har, _⟩ := hasType_applyList_arg ht' (.sym h)
            simp only [arity_base, add_zero] at har
            have hle2 : arity (S.symType h) ≤ B := hB h hfh
            omega
          let ys : BoundedList (Computable S) B :=
            ⟨filterArgs (S.filter h) ts', hts'_len, fun u hu ↦ by
              obtain ⟨j, hj, hmemj, rfl⟩ := mem_filterArgs_iff.mp hu
              exact hcomp_t j hj hmemj⟩
          have hlex : LexRel (EqRel S) (Gt S) xs.1 ys.1 := by
            rw [← hxs_eq]
            change LexRel (EqRel S) (Gt S) (filterArgs (S.filter g') ss')
              (filterArgs (S.filter h) ts')
            rw [← hfilt]
            exact lexRel_filterArgsFrom_of_ge_and_gt hLen
              (fun j hj hmj ↦ hge j hj (by simpa using hmj))
              i hi (by simpa using hmem) hgti
          exact ihxs ys hlex h ts' hfh ht' hcomp_t rfl
        | gt_rpo _ _ hrpo =>
          rw [← hs] at hrpo
          have ht_comp : Computable S t := by
            refine computable_of_rpo
              (fun h hgh ↦ ih_prec h (S.precEq_precGt_trans hfg hgh))
              hcomp
              (fun h ts hgh ht' hcomp_t hlex ↦ ?_)
              hrpo
            have hfh : S.precEq f h := S.precEq_trans hfg hgh
            have hts_len : (filterArgs (S.filter h) ts).length ≤ B := by
              have hle1 := filterArgs_length_le (S.filter h) ts
              obtain ⟨har, _⟩ := hasType_applyList_arg ht' (.sym h)
              simp only [arity_base, add_zero] at har
              have hle2 : arity (S.symType h) ≤ B := hB h hfh
              omega
            let ys : BoundedList (Computable S) B :=
              ⟨filterArgs (S.filter h) ts, hts_len, fun u hu ↦ by
                obtain ⟨j, hj, hmemj, rfl⟩ := mem_filterArgs_iff.mp hu
                exact hcomp_t j hj hmemj⟩
            exact ihxs ys (hxs_eq ▸ hlex) h ts hfh ht' hcomp_t rfl
          exact ht_comp.terminating
    refine ⟨S.symType f, computableAt_iff_applyList.mpr ⟨.sym f, fun ss hss ↦ ?_⟩⟩
    have hss_ty : List.Forall₂ (HasType S.symType S.varType) ss (argTypes (S.symType f)) :=
      hss.imp (fun _ _ h ↦ h.hasType)
    have hfull_ty : HasType S.symType S.varType (applyList (.sym f) ss) (.base PUnit.unit) := by
      have hr : retSort (S.symType f) = PUnit.unit := rfl
      have hf' : HasType S.symType S.varType (.sym f)
          (mkArrowList (argTypes (S.symType f)) (.base PUnit.unit)) :=
        hr ▸ (mkArrowList_argTypes_retSort (S.symType f)).symm ▸ HasType.sym f
      exact hasType_applyList_iff.mpr ⟨argTypes (S.symType f), hf', hss_ty⟩
    have hcomp_ss : ∀ (i : ℕ) (hi : i < ss.length), i ∈ S.filter f → Computable S ss[i] := by
      intro i hi _
      have hiσ : i < (argTypes (S.symType f)).length := hss.length_eq ▸ hi
      exact ⟨(argTypes (S.symType f))[i], (List.forall₂_iff_get.mp hss).2 i hi hiσ⟩
    have hlen_le : (filterArgs (S.filter f) ss).length ≤ B := by
      have hle1 := filterArgs_length_le (S.filter f) ss
      have hle2 : ss.length = arity (S.symType f) := hss.length_eq
      have hle3 : arity (S.symType f) ≤ B := hB f (S.precEq_refl f)
      omega
    let xs : BoundedList (Computable S) B :=
      ⟨filterArgs (S.filter f) ss, hlen_le, fun u hu ↦ by
        obtain ⟨i, hi, hmemi, rfl⟩ := mem_filterArgs_iff.mp hu
        exact hcomp_ss i hi hmemi⟩
    exact hmain xs f ss (S.precEq_refl f) hfull_ty hcomp_ss rfl

/-- Every well-typed term is computable. -/
public theorem all_wellTyped_computable {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var)
    {s : RawTerm Sym Var} {τ : TypeStruct}
    (hs : HasType S.symType S.varType s τ) :
    Computable S s := by
  induction hs with
  | var x => exact computable_var S x
  | sym f => exact functions_computable S f
  | app hs' ht' ihs iht =>
    have hc_s := (computableAt_iff_computable hs').mpr ihs
    have hc_t := (computableAt_iff_computable ht').mpr iht
    exact ⟨_, hc_s.app hc_t⟩

/-- Corollary 2 (`main.tex:495-497`): `⊐` is well-founded (terminating) on all terms. -/
public theorem gt_terminating {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var) :
    Relation.Terminating (Gt S) := by
  rw [Relation.Terminating.iff_forall_sn]
  intro s
  refine Relation.SN.intro fun t hst ↦ ?_
  obtain ⟨τ, _, ht⟩ := Gt.same_type hst
  exact (all_wellTyped_computable S ht).terminating

/-- Corollary 2 (`main.tex:495-497`), restricted to well-typed terms `TypedTerm`. -/
public theorem gt_terminating_typed {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var) :
    Relation.Terminating (fun s t : TypedTerm S.symType S.varType ↦ Gt S s.1 t.1) := by
  rw [Relation.Terminating.iff_forall_sn]
  intro ⟨s, hs⟩
  obtain ⟨τ, hτ⟩ := hs.exists_type
  have hsn : Relation.SN (Gt S) s := (all_wellTyped_computable S hτ).terminating
  exact Relation.SN.onFun_of_image (f := Subtype.val) hsn

end Papers.arxiv_2406_18493
