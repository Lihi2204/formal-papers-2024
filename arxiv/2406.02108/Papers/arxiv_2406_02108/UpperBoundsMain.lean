module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reijo Jaakkola, Antti Kuusisto, Miikka
   Vilander, "Description Complexity of Unary Structures in First-Order Logic with Links to
   Entropy", arXiv:2406.02108v1, https://arxiv.org/abs/2406.02108v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02108.UpperBounds
public import Papers.arxiv_2406_02108.FormulaSizeGame

/-!
# Linear-Size Upper Bound Formulas for Unary Structures (Part 2)

Completes Section 3 (`sec:upperbounds`) of Jaakkola, Kuusisto, and Vilander, *Description
Complexity of Unary Structures in First-Order Logic with Links to Entropy* (`arXiv:2406.02108`),
constructing the parallel upper-bound counting sentence `χ(T, m)` and deriving the full `FO` and
bounded-rank `FO_d` linear upper bounds on description complexity.

## Main declarations

- `exFromTwo`, `thetaUpperStep`, `thetaUpperAux`, `thetaUpperBody`, `chiUpper`:
  parallel linear-size upper-bound counting sentence `χ(T, m)` with quantifier rank `≤ max m_i + 1`
  and size `≤ 3 * max m_i + 6 * |τ| * |T| - 2 * |τ|`.
- `secondLargestCount_typeCount_eq_secondMaxTypeCount`: agreement between the `Finset.sup`
  formulation `secondLargestCount (typeCount M)` and the sorted-list `secondMaxTypeCount M`.
- `phiModel`, `psiModel`, `descriptionComplexity_le_min`,
  `descriptionComplexity_le_two_mul_add_cTau`: complete defining sentences `φ(M)` and `ψ(M)`,
  the full `FO` upper bound `C(M) ≤ min (3 * |π_ℓ| + c_τ, 6 * |π_{ℓ-1}| + c_τ)`, and the global
  corollary `C(M) ≤ 2 * n + c_τ`.
- `maxBelowD`, `phiDModel`, `dDescriptionComplexity_le_general`,
  `dDescriptionComplexity_le_of_secondLargest_lt`,
  `dDescriptionComplexity_le_six_mul_sub_three_add_cTau`: bounded-rank `FO_d` upper bounds
  `C_d(M) ≤ 3 * d + 3 * m_r + c_τ`, `C_d(M) ≤ 6 * m_{t-1} + c_τ` when `m_{t-1} < d`, and
  `C_d(M) ≤ 6 * d - 3 + c_τ`.

## Source correspondence

- Source preprint `uusi_arxiv.tex`, Section 3 (`sec:upperbounds`):
  - Parallel upper-bound counting formula `χ(T, m)`: `chiUpper`, `isSentence_chiUpper`,
    `quantifierRank_chiUpper_le`, `size_chiUpper_le`, `satSentence_chiUpper_iff`.
  - Theorem `thm:upper-bound`: `phiModel`, `psiModel`, `descriptionComplexity_le_min`.
  - Corollary `cor:maximum-description-complexity`: `descriptionComplexity_le_two_mul_add_cTau`.
  - Theorem `thm:d-upper-bound`: `maxBelowD`, `phiDModel`, `dDescriptionComplexity_le_general`,
    `dDescriptionComplexity_le_of_secondLargest_lt`.
  - Global `FO_d` corollary following `thm:d-upper-bound`:
    `dDescriptionComplexity_le_six_mul_sub_three_add_cTau`.

## Formalization notes

Note that `Nonempty τ` and `1 ≤ d` are stated explicitly, matching the
paper's conventions `τ = {P_1, ..., P_k}` with `k ≥ 1` and `d ≥ 1`).
-/

@[expose] public section

namespace Papers.arxiv_2406_02108

open FirstOrder FirstOrder.Language

noncomputable section

section LocalHelpers

private lemma fv_eq {τ : Type*} (x y : ℕ) : (UnaryFormula.eq (τ := τ) x y).freeVars = {x, y} := by
  simp
private lemma fv_or {τ : Type*} (φ ψ : UnaryFormula τ) :
    (UnaryFormula.or φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by simp
private lemma fv_and {τ : Type*} (φ ψ : UnaryFormula τ) :
    (UnaryFormula.and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by simp
private lemma fv_all {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.all x φ).freeVars = φ.freeVars.erase x := by simp
private lemma fv_ex {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.ex x φ).freeVars = φ.freeVars.erase x := by simp

private lemma ac_eq {τ : Type*} (x y : ℕ) : (UnaryFormula.eq (τ := τ) x y).atomCount = 1 := by simp
private lemma ac_or {τ : Type*} (φ ψ : UnaryFormula τ) :
    (UnaryFormula.or φ ψ).atomCount = φ.atomCount + ψ.atomCount := by simp
private lemma ac_and {τ : Type*} (φ ψ : UnaryFormula τ) :
    (UnaryFormula.and φ ψ).atomCount = φ.atomCount + ψ.atomCount := by simp
private lemma ac_all {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.all x φ).atomCount = φ.atomCount := by simp
private lemma ac_ex {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.ex x φ).atomCount = φ.atomCount := by simp

private lemma qc_all {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.all x φ).quantifierCount = φ.quantifierCount + 1 := by simp
private lemma qc_ex {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.ex x φ).quantifierCount = φ.quantifierCount + 1 := by simp

private lemma qr_and {τ : Type*} (φ ψ : UnaryFormula τ) :
    (UnaryFormula.and φ ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by simp
private lemma qr_all {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.all x φ).quantifierRank = φ.quantifierRank + 1 := by simp
private lemma qr_ex {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.ex x φ).quantifierRank = φ.quantifierRank + 1 := by simp

private lemma sz_and {τ : Type*} (φ ψ : UnaryFormula τ) :
    (UnaryFormula.and φ ψ).size = φ.size + ψ.size + 1 := by simp
private lemma sz_all_eq {τ : Type*} : (UnaryFormula.all (τ := τ) 0 (.eq 0 0)).size = 2 := by simp
private lemma qr_all_eq {τ : Type*} :
    (UnaryFormula.all (τ := τ) 0 (.eq 0 0)).quantifierRank = 1 := by simp
private lemma isSentence_all_eq {τ : Type*} : (UnaryFormula.all (τ := τ) 0 (.eq 0 0)).IsSentence :=
  by rw [UnaryFormula.isSentence_def]; simp

private lemma satSentence_all_eq {τ : Type*} {n : ℕ} (M' : UnaryModel τ n) :
    SatSentence M' (.all 0 (.eq 0 0)) := by
  rw [satSentence_def, realize_all]
  exact fun a ↦ ⟨a, a, Interp.update_self _ _ _, Interp.update_self _ _ _, rfl⟩

private lemma isSentence_and {τ : Type*} {φ ψ : UnaryFormula τ}
    (hφ : φ.IsSentence) (hψ : ψ.IsSentence) : (UnaryFormula.and φ ψ).IsSentence := by
  rw [UnaryFormula.isSentence_def] at hφ hψ ⊢; rw [fv_and, hφ, hψ, Finset.union_empty]

private lemma isQF_neg {τ : Type*} (φ : UnaryFormula τ) : φ.neg.IsQF ↔ φ.IsQF := by
  simp [UnaryFormula.isQF_iff_quantifierRank_eq_zero]

private lemma realize_eq_of_eq {τ M : Type*} {S : (unaryLang τ).Structure M} {s : Interp M}
    {x y : ℕ} {a b : M} (hx : s x = some a) (hy : s y = some b) :
    Realize S s (.eq x y) ↔ a = b := by
  change (∃ u v, s x = some u ∧ s y = some v ∧ u = v) ↔ a = b
  simp [hx, hy, eq_comm]

private lemma sum_map_const {α : Type*} (L : List α) (f : α → ℕ) (c : ℕ)
    (hc : ∀ x ∈ L, f x = c) : (L.map f).sum = c * L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      hc a List.mem_cons_self, ih (fun x hx ↦ hc x (List.mem_cons_of_mem _ hx))]
    ring

private lemma bigOr_atomCount {τ : Type*} :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ), L ≠ [] →
      (UnaryFormula.bigOr L dflt).atomCount = (L.map UnaryFormula.atomCount).sum
  | [], _, hL => absurd rfl hL
  | [_], dflt, _ => by simp
  | φ :: ψ :: rest, dflt, _ => by
    rw [UnaryFormula.bigOr_cons_cons, ac_or,
      bigOr_atomCount (ψ :: rest) dflt (List.cons_ne_nil _ _)]
    simp

private lemma bigAnd_atomCount {τ : Type*} :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ), L ≠ [] →
      (UnaryFormula.bigAnd L dflt).atomCount = (L.map UnaryFormula.atomCount).sum
  | [], _, hL => absurd rfl hL
  | [_], dflt, _ => by simp
  | φ :: ψ :: rest, dflt, _ => by
    rw [UnaryFormula.bigAnd_cons_cons, ac_and,
      bigAnd_atomCount (ψ :: rest) dflt (List.cons_ne_nil _ _)]
    simp

private lemma bigOr_ind_ne {τ : Type*} (P : UnaryFormula τ → Prop)
    (hOr : ∀ φ ψ, P φ → P ψ → P (.or φ ψ)) :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ),
      L ≠ [] → (∀ φ ∈ L, P φ) → P (UnaryFormula.bigOr L dflt)
  | [], _, hL, _ => absurd rfl hL
  | [φ], dflt, _, hL => by simp [hL φ (by simp)]
  | φ :: ψ :: rest, dflt, _, hL => by
    rw [UnaryFormula.bigOr_cons_cons]
    exact hOr _ _ (hL φ (by simp))
      (bigOr_ind_ne P hOr (ψ :: rest) dflt (List.cons_ne_nil _ _) fun χ hχ ↦ hL χ (by simp [hχ]))

private lemma bigAnd_ind_ne {τ : Type*} (P : UnaryFormula τ → Prop)
    (hAnd : ∀ φ ψ, P φ → P ψ → P (.and φ ψ)) :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ),
      L ≠ [] → (∀ φ ∈ L, P φ) → P (UnaryFormula.bigAnd L dflt)
  | [], _, hL, _ => absurd rfl hL
  | [φ], dflt, _, hL => by simp [hL φ (by simp)]
  | φ :: ψ :: rest, dflt, _, hL => by
    rw [UnaryFormula.bigAnd_cons_cons]
    exact hAnd _ _ (hL φ (by simp))
      (bigAnd_ind_ne P hAnd (ψ :: rest) dflt (List.cons_ne_nil _ _) fun χ hχ ↦ hL χ (by simp [hχ]))

private lemma isQF_bigOr {τ : Type*} {L : List (UnaryFormula τ)} {dflt : UnaryFormula τ}
    (hL : L ≠ []) (h : ∀ φ ∈ L, φ.IsQF) : (UnaryFormula.bigOr L dflt).IsQF :=
  bigOr_ind_ne UnaryFormula.IsQF (fun _ _ h₁ h₂ ↦ ⟨h₁, h₂⟩) L dflt hL h

private lemma isQF_bigAnd {τ : Type*} {L : List (UnaryFormula τ)} {dflt : UnaryFormula τ}
    (hL : L ≠ []) (h : ∀ φ ∈ L, φ.IsQF) : (UnaryFormula.bigAnd L dflt).IsQF :=
  bigAnd_ind_ne UnaryFormula.IsQF (fun _ _ h₁ h₂ ↦ ⟨h₁, h₂⟩) L dflt hL h

private lemma freeVars_bigOr_subset {τ : Type*} {S : Finset ℕ}
    {L : List (UnaryFormula τ)} {dflt : UnaryFormula τ}
    (hL : L ≠ []) (h : ∀ φ ∈ L, φ.freeVars ⊆ S) : (UnaryFormula.bigOr L dflt).freeVars ⊆ S :=
  bigOr_ind_ne (fun φ ↦ φ.freeVars ⊆ S) (fun _ _ ↦ Finset.union_subset) L dflt hL h

private lemma freeVars_bigAnd_subset {τ : Type*} {S : Finset ℕ}
    {L : List (UnaryFormula τ)} {dflt : UnaryFormula τ}
    (hL : L ≠ []) (h : ∀ φ ∈ L, φ.freeVars ⊆ S) : (UnaryFormula.bigAnd L dflt).freeVars ⊆ S :=
  bigAnd_ind_ne (fun φ ↦ φ.freeVars ⊆ S) (fun _ _ ↦ Finset.union_subset) L dflt hL h

private lemma freeVars_typeFormula_subset_of_mem {τ : Type*} [Fintype τ] [DecidableEq τ]
    {S : Finset ℕ} (π : UnaryType τ) {x : ℕ} (hx : x ∈ S) : (typeFormula π x).freeVars ⊆ S :=
  (freeVars_typeFormula_subset π x).trans (Finset.singleton_subset_iff.2 hx)

private lemma atomCount_typeFormula {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    (π : UnaryType τ) (x : ℕ) : (typeFormula π x).atomCount = Fintype.card τ := by
  have hne : ((Finset.univ : Finset τ).toList.map fun P ↦
      if P ∈ π then UnaryFormula.pred P x else UnaryFormula.npred P x) ≠ [] := by
    simp [Finset.univ_nonempty.ne_empty]
  rw [typeFormula_def, bigAnd_atomCount _ (.eq x x) hne, List.map_map,
    sum_map_const _ _ 1 (fun P _ ↦ by dsimp; split_ifs <;> simp)]
  simp

private lemma realize_neg_typeFormula {τ M : Type*} [Fintype τ] [DecidableEq τ]
    (S : (unaryLang τ).Structure M) (π : UnaryType τ) {x : ℕ} {s : Interp M} {a : M}
    (hx : s x = some a) : Realize S s (typeFormula π x).neg ↔ typeOf S a ≠ π := by
  have hdom : (↑(typeFormula π x).freeVars : Set ℕ) ⊆ s.dom := fun y hy ↦ by
    have hyx : y = x := Finset.mem_singleton.1 (freeVars_typeFormula_subset π x hy)
    subst hyx; simp [Interp.mem_dom_iff, hx]
  rw [realize_neg_iff S (typeFormula π x) hdom, realize_typeFormula S π hx]

private lemma foldr_max_mem : ∀ {m : List ℕ}, m ≠ [] → m.foldr max 0 ∈ m
  | [], hm => absurd rfl hm
  | [_], _ => by simp
  | a :: b :: t', _ => by
    change max a ((b :: t').foldr max 0) ∈ a :: b :: t'
    rcases max_choice a ((b :: t').foldr max 0) with h | h
    · rw [h]; exact List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem _ (foldr_max_mem (List.cons_ne_nil _ _))

private lemma le_foldr_max {m : List ℕ} : ∀ {c : ℕ}, c ∈ m → c ≤ m.foldr max 0 := by
  induction m with
  | nil => intro c hc; simp at hc
  | cons a t ih =>
    intro c hc; simp only [List.mem_cons, List.foldr_cons] at hc ⊢
    rcases hc with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

private lemma foldr_max_le {m : List ℕ} {B : ℕ} (h : ∀ c ∈ m, c ≤ B) : m.foldr max 0 ≤ B := by
  induction m with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun c hc ↦ h c (List.mem_cons_of_mem _ hc))

private lemma nodup_zip_eq_fst {α β : Type*} {L : List α} (hL : L.Nodup) {M : List β}
    {p₁ p₂ : α × β} (hp₁ : p₁ ∈ L.zip M) (hp₂ : p₂ ∈ L.zip M) (hfst : p₁.1 = p₂.1) : p₁ = p₂ := by
  obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.1 hp₁
  obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.1 hp₂
  rw [List.length_zip] at hi₁ hi₂
  have h1 : p₁ = (L[i₁], M[i₁]) := by rw [← hget₁, List.getElem_zip]
  have h2 : p₂ = (L[i₂], M[i₂]) := by rw [← hget₂, List.getElem_zip]
  have hLi : L[i₁] = L[i₂] := by
    have := congrArg Prod.fst h1; have := congrArg Prod.fst h2; simp_all
  have hinj := List.nodup_iff_injective_getElem.1 hL
  have hi_eq : i₁ = i₂ := Fin.ext_iff.1 (@hinj ⟨i₁, by omega⟩ ⟨i₂, by omega⟩ hLi)
  subst hi_eq; rw [h1, h2]

private lemma nodup_zip_notMem_drop {α β : Type*} {L : List α} (hL : L.Nodup) {M : List β}
    {p : α × β} (hp : p ∈ L.zip M) : p.1 ∉ L.drop M.length := by
  intro hdrop
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hp
  rw [List.length_zip] at hi
  obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.1 hdrop
  rw [List.length_drop] at hj; rw [List.getElem_drop] at hgetj
  have hLi : L[i] = L[M.length + j] := by
    have hp1 : p.1 = L[i] := by rw [← hget, List.getElem_zip]
    exact hp1 ▸ hgetj.symm
  have hinj := List.nodup_iff_injective_getElem.1 hL
  have heq := @hinj ⟨i, by omega⟩ ⟨M.length + j, by omega⟩ hLi
  simp only [Fin.mk.injEq] at heq; omega

private lemma mem_zip_or_drop_of_mem {α β : Type*} {L : List α} {M : List β}
    (hlen : M.length ≤ L.length) {a : α} (ha : a ∈ L) :
    (∃ p ∈ L.zip M, p.1 = a) ∨ a ∈ L.drop M.length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  by_cases him : i < M.length
  · refine Or.inl ⟨(L[i], M[i]), List.mem_iff_getElem.2 ⟨i, by simp [Nat.min_eq_right hlen, him],
      by simp [List.getElem_zip]⟩, rfl⟩
  · refine Or.inr (List.mem_iff_getElem.2 ⟨i - M.length, by rw [List.length_drop]; omega, ?_⟩)
    rw [List.getElem_drop]; congr 1; omega

private lemma zip_append_map {α β : Type*} (f : α → β) :
    ∀ (A B : List α), (A ++ B).zip (A.map f) = A.map (fun a ↦ (a, f a))
  | [], _ => by simp
  | a :: as, B => by simp [zip_append_map f as B]

private lemma fourteen_mul_add_le_cTau {τ : Type*} [Fintype τ] [Nonempty τ] {t : ℕ}
    (ht : t ≤ 2 ^ Fintype.card τ) : 14 * Fintype.card τ * t + t ≤ cTau τ := by
  have hk : 1 ≤ Fintype.card τ := Fintype.card_pos
  rw [cTau_def]
  calc 14 * Fintype.card τ * t + t
      ≤ 14 * Fintype.card τ * t + Fintype.card τ * t :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left t hk) _
    _ = 15 * Fintype.card τ * t := by ring
    _ ≤ 15 * Fintype.card τ * 2 ^ Fintype.card τ := Nat.mul_le_mul_left _ ht

private lemma thirty_le_cTau {τ : Type*} [Fintype τ] [Nonempty τ] : 30 ≤ cTau τ := by
  have hk : 1 ≤ Fintype.card τ := Fintype.card_pos
  have hpow : 2 ≤ 2 ^ Fintype.card τ :=
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ Fintype.card τ := Nat.pow_le_pow_right (by omega) hk
  rw [cTau_def]
  calc 30 = 15 * 1 * 2 := by norm_num
    _ ≤ 15 * Fintype.card τ * 2 ^ Fintype.card τ :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 15 hk) hpow

private lemma eq_of_realizedTypes_nil {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    {M : UnaryModel τ n} (hT : realizedTypes M = []) (M' : UnaryModel τ n) : M' = M := by
  have hn0 : n = 0 := by
    by_contra hne; exact (realizedTypes_ne_nil_iff M).2 (Nat.pos_of_ne_zero hne) hT
  subst hn0; ext P a; exact Fin.elim0 a

private lemma typeCount_eq_of_eq_on_erase {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    {M' M : UnaryModel τ n} (π₀ : UnaryType τ)
    (heq : ∀ π : UnaryType τ, π ≠ π₀ → typeCount M' π = typeCount M π) :
    ∀ π : UnaryType τ, typeCount M' π = typeCount M π := by
  intro π
  by_cases hπ : π = π₀
  · subst hπ
    have hsum' := sum_typeCount M'; have hsum := sum_typeCount M
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π)] at hsum' hsum
    have herase : ∑ σ ∈ Finset.univ.erase π, typeCount M' σ =
        ∑ σ ∈ Finset.univ.erase π, typeCount M σ :=
      Finset.sum_congr rfl fun σ hσ ↦ heq σ (Finset.mem_erase.1 hσ).1
    omega
  · exact heq π hπ

end LocalHelpers

section UpperBoundFormula

/-- Existential quantifier prefix `∃ x_{k+1} ... ∃ x_2` binding variables `2, ..., k + 1`. -/
def exFromTwo {τ : Type*} : ℕ → UnaryFormula τ → UnaryFormula τ
  | 0, φ => φ
  | k + 1, φ => .ex (k + 2) (exFromTwo k φ)

private lemma freeVars_exFromTwo {τ : Type*} : ∀ (k : ℕ) (φ : UnaryFormula τ),
    (exFromTwo k φ).freeVars = φ.freeVars \ Finset.Icc 2 (k + 1)
  | 0, φ => by simp [exFromTwo]
  | k + 1, φ => by
    rw [exFromTwo, fv_ex, freeVars_exFromTwo k φ]
    ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_Icc]
    exact ⟨fun ⟨hn, hm, hc⟩ ↦ ⟨hm, fun ⟨a, b⟩ ↦ hc ⟨a, by omega⟩⟩,
      fun ⟨hm, hc⟩ ↦ ⟨fun heq ↦ hc ⟨by omega, by omega⟩, hm, fun ⟨a, b⟩ ↦ hc ⟨a, by omega⟩⟩⟩

private lemma quantifierRank_exFromTwo {τ : Type*} : ∀ (k : ℕ) (φ : UnaryFormula τ),
    (exFromTwo k φ).quantifierRank = φ.quantifierRank + k
  | 0, _ => rfl
  | k + 1, φ => by rw [exFromTwo, qr_ex, quantifierRank_exFromTwo k φ]; omega

private lemma quantifierCount_exFromTwo {τ : Type*} : ∀ (k : ℕ) (φ : UnaryFormula τ),
    (exFromTwo k φ).quantifierCount = φ.quantifierCount + k
  | 0, _ => rfl
  | k + 1, φ => by rw [exFromTwo, qc_ex, quantifierCount_exFromTwo k φ]; omega

private lemma atomCount_exFromTwo {τ : Type*} : ∀ (k : ℕ) (φ : UnaryFormula τ),
    (exFromTwo k φ).atomCount = φ.atomCount
  | 0, _ => rfl
  | k + 1, φ => by rw [exFromTwo, ac_ex, atomCount_exFromTwo k φ]

private def updateFromTwo {M : Type*} {k : ℕ} (s : Interp M) (f : Fin k → M) : Interp M :=
  fun x ↦ if _ : 2 ≤ x ∧ x ≤ k + 1 then some (f ⟨x - 2, by omega⟩) else s x

private lemma updateFromTwo_snoc {M : Type*} {k : ℕ} (s : Interp M) (f : Fin k → M) (a : M) :
    updateFromTwo (s.update (k + 2) a) f = updateFromTwo s (Fin.snoc f a) := by
  funext x; dsimp only [updateFromTwo]
  by_cases hx : 2 ≤ x ∧ x ≤ k + 1
  · have hx1 : 2 ≤ x ∧ x ≤ k + 2 := ⟨hx.1, by omega⟩
    rw [dite_eq_left hx, dite_eq_left hx1]; congr 1
    have hi : (⟨x - 2, by omega⟩ : Fin (k + 1)) = (⟨x - 2, by omega⟩ : Fin k).castSucc := rfl
    rw [hi, Fin.snoc_castSucc]
  · by_cases hxeq : x = k + 2
    · subst hxeq
      have hx1 : 2 ≤ k + 2 ∧ k + 2 ≤ k + 2 := ⟨by omega, le_rfl⟩
      rw [dite_eq_right hx, dite_eq_left hx1, Interp.update_self]; congr 1
      have heq : (⟨k + 2 - 2, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
      rw [heq, Fin.snoc_last]
    · rw [dite_eq_right hx, dite_eq_right (by omega : ¬ (2 ≤ x ∧ x ≤ k + 2)),
        Interp.update_of_ne _ hxeq]

private lemma realize_exFromTwo {τ M : Type*} (S : (unaryLang τ).Structure M)
    (φ : UnaryFormula τ) : ∀ (k : ℕ) (s : Interp M),
      Realize S s (exFromTwo k φ) ↔ ∃ f : Fin k → M, Realize S (updateFromTwo s f) φ
  | 0, s => by
    have hupd : ∀ f : Fin 0 → M, updateFromTwo s f = s := fun _ ↦ by
      funext x; dsimp only [updateFromTwo]
      rw [dite_eq_right (by omega : ¬ (2 ≤ x ∧ x ≤ 1))]
    simp only [exFromTwo, hupd]
    exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | k + 1, s => by
    simp only [exFromTwo, realize_ex, realize_exFromTwo S φ k, updateFromTwo_snoc]
    exact ⟨fun ⟨a, f, hf⟩ ↦ ⟨Fin.snoc f a, hf⟩,
      fun ⟨g, hg⟩ ↦ ⟨g (Fin.last k), Fin.init g, by simpa [Fin.snoc_init_self] using hg⟩⟩

/-- Fuel-indexed recursive core for `thetaUpperAux`. -/
def thetaUpperStep {τ : Type*} [Fintype τ] [DecidableEq τ]
    (pairs : List (UnaryType τ × ℕ)) (m_r : ℕ) : ℕ → ℕ → UnaryFormula τ
  | 0, _ =>
    let eqMr := pairs.filter (fun p ↦ p.2 = m_r)
    .or (.eq 0 m_r)
      (UnaryFormula.bigOr
        (eqMr.map fun p ↦ .and (typeFormula p.1 1) (typeFormula p.1 0).neg) (.eq 0 0))
  | fuel + 1, i =>
    let eqI := pairs.filter (fun p ↦ p.2 = i)
    let next := thetaUpperStep pairs m_r fuel (i + 1)
    if eqI = [] then .or (.eq 0 i) next
    else .or (.eq 0 i)
      (.or
        (UnaryFormula.bigOr
          (eqI.map fun p ↦ .and (typeFormula p.1 1) (typeFormula p.1 0).neg) (.eq 0 0))
        (.and (UnaryFormula.bigAnd (eqI.map fun p ↦ (typeFormula p.1 1).neg) (.eq 0 0)) next))

/-- Recursive subformula `θ_i` for parallel upper-bound counting from `i` up to `m_r`. -/
def thetaUpperAux {τ : Type*} [Fintype τ] [DecidableEq τ]
    (pairs : List (UnaryType τ × ℕ)) (m_r i : ℕ) : UnaryFormula τ :=
  thetaUpperStep pairs m_r (m_r - i) i

/-- Quantifier-free body of `χ(T, m)` before wrapping quantifiers (for `1 ≤ m_r`). -/
def thetaUpperBody {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) : UnaryFormula τ :=
  let m_r := m.foldr max 0
  let theta1 := thetaUpperAux (T.zip m) m_r 1
  let ignored := T.drop m.length
  if ignored = [] then theta1
  else .or (UnaryFormula.bigOr (ignored.map fun π ↦ typeFormula π 1) (.eq 0 0)) theta1

/-- Parallel linear-size upper-bound sentence `χ(T, m)` checking `∀ i ≤ r, |π_i|_M ≤ m_i`.
Returns `∀ x, x = x` when `max m = 0`. -/
def chiUpper {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) : UnaryFormula τ :=
  let m_r := m.foldr max 0
  if m_r = 0 then .all 0 (.eq 0 0)
  else .all 1 (exFromTwo (m_r - 1) (.all 0 (thetaUpperBody T m)))

/-- Definitional unfolding of `chiUpper`. -/
lemma chiUpper_def {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) :
    chiUpper T m = if m.foldr max 0 = 0 then .all 0 (.eq 0 0)
      else .all 1 (exFromTwo (m.foldr max 0 - 1) (.all 0 (thetaUpperBody T m))) := rfl

private lemma isQF_thetaUpperStep {τ : Type*} [Fintype τ] [DecidableEq τ]
    (pairs : List (UnaryType τ × ℕ)) (m_r : ℕ) :
    ∀ (fuel i : ℕ), (thetaUpperStep pairs m_r fuel i).IsQF
  | 0, _ => by
    dsimp only [thetaUpperStep]; refine ⟨by simp, ?_⟩
    by_cases he : pairs.filter (fun p ↦ p.2 = m_r) = []
    · rw [he, List.map_nil, UnaryFormula.bigOr_nil]; simp
    · refine isQF_bigOr (mt List.map_eq_nil_iff.1 he) fun φ hφ ↦ ?_
      rcases List.mem_map.1 hφ with ⟨p, _, rfl⟩
      exact ⟨isQF_typeFormula p.1 1, (isQF_neg _).2 (isQF_typeFormula p.1 0)⟩
  | fuel + 1, i => by
    dsimp only [thetaUpperStep]
    have ih := isQF_thetaUpperStep pairs m_r fuel (i + 1)
    split_ifs with he
    · exact ⟨by simp, ih⟩
    · refine ⟨by simp, ⟨isQF_bigOr (mt List.map_eq_nil_iff.1 he) fun φ hφ ↦ ?_,
        ⟨isQF_bigAnd (mt List.map_eq_nil_iff.1 he) fun φ hφ ↦ ?_, ih⟩⟩⟩
      · rcases List.mem_map.1 hφ with ⟨p, _, rfl⟩
        exact ⟨isQF_typeFormula p.1 1, (isQF_neg _).2 (isQF_typeFormula p.1 0)⟩
      · rcases List.mem_map.1 hφ with ⟨p, _, rfl⟩
        exact (isQF_neg _).2 (isQF_typeFormula p.1 1)

private lemma isQF_thetaUpperBody {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) : (thetaUpperBody T m).IsQF := by
  dsimp only [thetaUpperBody]
  have h1 : (thetaUpperAux (T.zip m) (m.foldr max 0) 1).IsQF := isQF_thetaUpperStep _ _ _ _
  split_ifs with hign
  · exact h1
  · refine ⟨isQF_bigOr (mt List.map_eq_nil_iff.1 hign) fun φ hφ ↦ ?_, h1⟩
    rcases List.mem_map.1 hφ with ⟨π, _, rfl⟩; exact isQF_typeFormula π 1

private lemma freeVars_thetaUpperStep_subset {τ : Type*} [Fintype τ] [DecidableEq τ]
    (pairs : List (UnaryType τ × ℕ)) {m_r : ℕ} (hmr : 1 ≤ m_r) :
    ∀ (fuel i : ℕ), 1 ≤ i → i + fuel = m_r →
      (thetaUpperStep pairs m_r fuel i).freeVars ⊆ insert 0 (Finset.Icc 1 m_r)
  | 0, _, _, _ => by
    dsimp only [thetaUpperStep]; rw [fv_or]
    have h1mem : 1 ∈ insert 0 (Finset.Icc 1 m_r) :=
      Finset.mem_insert_of_mem (Finset.mem_Icc.2 ⟨le_rfl, hmr⟩)
    refine Finset.union_subset ?_ ?_
    · rw [fv_eq]; intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.1 hx']
        exact Finset.mem_insert_of_mem (Finset.mem_Icc.2 ⟨hmr, le_rfl⟩)
    · by_cases he : pairs.filter (fun p ↦ p.2 = m_r) = []
      · rw [he, List.map_nil, UnaryFormula.bigOr_nil, fv_eq]; intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.1 hx']; exact Finset.mem_insert_self _ _
      · refine freeVars_bigOr_subset (mt List.map_eq_nil_iff.1 he) fun φ hφ ↦ ?_
        rcases List.mem_map.1 hφ with ⟨p, _, rfl⟩
        rw [fv_and, UnaryFormula.freeVars_neg]
        exact Finset.union_subset (freeVars_typeFormula_subset_of_mem p.1 h1mem)
          (freeVars_typeFormula_subset_of_mem p.1 (Finset.mem_insert_self _ _))
  | fuel + 1, i, hi, hsum => by
    dsimp only [thetaUpperStep]
    have ih := freeVars_thetaUpperStep_subset pairs hmr fuel (i + 1) (by omega) (by omega)
    have h1mem : 1 ∈ insert 0 (Finset.Icc 1 m_r) :=
      Finset.mem_insert_of_mem (Finset.mem_Icc.2 ⟨le_rfl, hmr⟩)
    have heq_sub : (UnaryFormula.eq (τ := τ) 0 i).freeVars ⊆ insert 0 (Finset.Icc 1 m_r) := by
      rw [fv_eq]; intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.1 hx']
        exact Finset.mem_insert_of_mem (Finset.mem_Icc.2 ⟨hi, by omega⟩)
    split_ifs with he
    · rw [fv_or]; exact Finset.union_subset heq_sub ih
    · rw [fv_or, fv_or, fv_and]
      refine Finset.union_subset heq_sub (Finset.union_subset ?_ (Finset.union_subset ?_ ih))
      · refine freeVars_bigOr_subset (mt List.map_eq_nil_iff.1 he) fun φ hφ ↦ ?_
        rcases List.mem_map.1 hφ with ⟨p, _, rfl⟩
        rw [fv_and, UnaryFormula.freeVars_neg]
        exact Finset.union_subset (freeVars_typeFormula_subset_of_mem p.1 h1mem)
          (freeVars_typeFormula_subset_of_mem p.1 (Finset.mem_insert_self _ _))
      · refine freeVars_bigAnd_subset (mt List.map_eq_nil_iff.1 he) fun φ hφ ↦ ?_
        rcases List.mem_map.1 hφ with ⟨p, _, rfl⟩
        rw [UnaryFormula.freeVars_neg]; exact freeVars_typeFormula_subset_of_mem p.1 h1mem

private lemma freeVars_thetaUpperBody_subset {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) (hmr : 1 ≤ m.foldr max 0) :
    (thetaUpperBody T m).freeVars ⊆ insert 0 (Finset.Icc 1 (m.foldr max 0)) := by
  dsimp only [thetaUpperBody]
  have h1 : (thetaUpperAux (T.zip m) (m.foldr max 0) 1).freeVars ⊆
      insert 0 (Finset.Icc 1 (m.foldr max 0)) :=
    freeVars_thetaUpperStep_subset (T.zip m) hmr (m.foldr max 0 - 1) 1 le_rfl (by omega)
  split_ifs with hign
  · exact h1
  · rw [fv_or]
    refine Finset.union_subset (freeVars_bigOr_subset (mt List.map_eq_nil_iff.1 hign)
      fun φ hφ ↦ ?_) h1
    rcases List.mem_map.1 hφ with ⟨π, _, rfl⟩
    exact freeVars_typeFormula_subset_of_mem π
      (Finset.mem_insert_of_mem (Finset.mem_Icc.2 ⟨le_rfl, hmr⟩))

/-- `chiUpper T m` is always a first-order sentence. -/
theorem isSentence_chiUpper {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) : (chiUpper T m).IsSentence := by
  rw [chiUpper_def]
  split_ifs with h0
  · exact isSentence_all_eq
  · rw [UnaryFormula.isSentence_def, fv_all, freeVars_exFromTwo, fv_all,
      Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_Icc] at hx
    rcases Finset.mem_insert.1 (freeVars_thetaUpperBody_subset T m (by omega) hx.2.1.2) with
      rfl | hx_icc
    · exact hx.2.1.1 rfl
    · rw [Finset.mem_Icc] at hx_icc; exact hx.2.2 ⟨by omega, by omega⟩

/-- Quantifier rank of `chiUpper T m` is at most `max m + 1`. -/
theorem quantifierRank_chiUpper_le {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) :
    (chiUpper T m).quantifierRank ≤ m.foldr max 0 + 1 := by
  rw [chiUpper_def]
  split_ifs with h0
  · rw [qr_all_eq]; omega
  · rw [qr_all, quantifierRank_exFromTwo, qr_all,
      (UnaryFormula.isQF_iff_quantifierRank_eq_zero _).1 (isQF_thetaUpperBody T m)]
    omega

private lemma atomCount_thetaUpperStep {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    (pairs : List (UnaryType τ × ℕ)) {m_r : ℕ}
    (hle : ∀ p ∈ pairs, p.2 ≤ m_r) (hex : ∃ p ∈ pairs, p.2 = m_r) :
    ∀ (fuel i : ℕ), i + fuel = m_r →
      (thetaUpperStep pairs m_r fuel i).atomCount +
          Fintype.card τ * (pairs.filter (fun p ↦ p.2 = m_r)).length =
        (fuel + 1) + 3 * Fintype.card τ * (pairs.filter (fun p ↦ decide (i ≤ p.2))).length
  | 0, i, hsum => by
    have himr : i = m_r := by omega
    subst himr; dsimp only [thetaUpperStep]
    have hfilt_eq : pairs.filter (fun p ↦ decide (i ≤ p.2)) = pairs.filter (fun p ↦ p.2 = i) :=
      List.filter_congr fun p hp ↦ by have := hle p hp; simp only [decide_eq_decide]; omega
    have hne : pairs.filter (fun p ↦ p.2 = i) ≠ [] := by
      obtain ⟨p, hp, hpeq⟩ := hex
      exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hp, by simpa using hpeq⟩)
    rw [ac_or, ac_eq, bigOr_atomCount _ _ (mt List.map_eq_nil_iff.1 hne), List.map_map,
      hfilt_eq, sum_map_const _ _ (2 * Fintype.card τ) (fun p _ ↦ by
        dsimp; rw [UnaryFormula.atomCount_neg, atomCount_typeFormula, atomCount_typeFormula,
          two_mul])]
    ring
  | fuel + 1, i, hsum => by
    dsimp only [thetaUpperStep]
    have ih := atomCount_thetaUpperStep pairs hle hex fuel (i + 1) (by omega)
    split_ifs with he
    · have hfilt_eq : pairs.filter (fun p ↦ decide (i ≤ p.2)) =
          pairs.filter (fun p ↦ decide (i + 1 ≤ p.2)) :=
        List.filter_congr fun p hp ↦ by
          have hne_p : p.2 ≠ i := fun heq ↦ by
            have hm : p ∈ pairs.filter (fun p ↦ p.2 = i) :=
              List.mem_filter.2 ⟨hp, by simpa using heq⟩
            rw [he] at hm; simp at hm
          simp only [decide_eq_decide]; omega
      rw [ac_or, ac_eq, hfilt_eq]; omega
    · have hpart : (pairs.filter (fun p ↦ decide (i ≤ p.2))).length =
          (pairs.filter (fun p ↦ p.2 = i)).length +
            (pairs.filter (fun p ↦ decide (i + 1 ≤ p.2))).length := by
        clear ih he hsum hex hle
        induction pairs with
        | nil => simp
        | cons p ps ihp =>
          simp only [List.filter_cons, decide_eq_true_eq]
          by_cases h1 : p.2 = i <;> by_cases h2 : i ≤ p.2 <;> by_cases h3 : i + 1 ≤ p.2 <;>
            simp [h1, h2, h3] at ihp ⊢ <;> omega
      rw [ac_or, ac_eq, ac_or, ac_and,
        bigOr_atomCount _ _ (mt List.map_eq_nil_iff.1 he),
        bigAnd_atomCount _ _ (mt List.map_eq_nil_iff.1 he), List.map_map, List.map_map,
        sum_map_const _ _ (2 * Fintype.card τ) (fun p _ ↦ by
          dsimp; rw [UnaryFormula.atomCount_neg, atomCount_typeFormula, atomCount_typeFormula,
            two_mul]),
        sum_map_const _ _ (Fintype.card τ) (fun p _ ↦ by
          dsimp; rw [UnaryFormula.atomCount_neg, atomCount_typeFormula]),
        hpart, mul_add]
      have hlin : 2 * Fintype.card τ * (pairs.filter (fun p ↦ p.2 = i)).length +
          Fintype.card τ * (pairs.filter (fun p ↦ p.2 = i)).length =
          3 * Fintype.card τ * (pairs.filter (fun p ↦ p.2 = i)).length := by ring
      omega

/-- Size bound for `chiUpper T m`: at most `3 * max m + 6 * |τ| * |T| - 2 * |τ|`. -/
theorem size_chiUpper_le {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {T : List (UnaryType τ)} (hT : T ≠ []) {m : List ℕ} (hm : m ≠ [])
    (hlen : m.length ≤ T.length) (hpos : ∀ c ∈ m, 1 ≤ c) :
    (chiUpper T m).size ≤
      3 * m.foldr max 0 + 6 * Fintype.card τ * T.length - 2 * Fintype.card τ := by
  have h1 : 1 ≤ m.foldr max 0 := hpos _ (foldr_max_mem hm)
  have hne0 : m.foldr max 0 ≠ 0 := by omega
  have hzip : (T.zip m).length = m.length := by simp [Nat.min_eq_right hlen]
  have hle_p : ∀ p ∈ T.zip m, p.2 ≤ m.foldr max 0 := fun p hp ↦
    le_foldr_max (List.of_mem_zip hp).2
  have hex_p : ∃ p ∈ T.zip m, p.2 = m.foldr max 0 := by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 (foldr_max_mem hm)
    exact ⟨(T.zip m)[i]'(by omega), List.getElem_mem (by omega), by simp [List.getElem_zip, heq]⟩
  have hmr_len : 1 ≤ ((T.zip m).filter (fun p ↦ p.2 = m.foldr max 0)).length := by
    obtain ⟨p, hp, hpeq⟩ := hex_p
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨hp, by simpa using hpeq⟩)
  have hatom1 : (thetaUpperAux (T.zip m) (m.foldr max 0) 1).atomCount + Fintype.card τ ≤
      m.foldr max 0 + 3 * Fintype.card τ * m.length := by
    have hstep := atomCount_thetaUpperStep (T.zip m) hle_p hex_p (m.foldr max 0 - 1) 1 (by omega)
    have hfilt : (T.zip m).filter (fun p ↦ decide (1 ≤ p.2)) = T.zip m :=
      List.filter_eq_self.2 fun p hp ↦ by simpa using hpos p.2 (List.of_mem_zip hp).2
    rw [hfilt, hzip] at hstep
    have hk_le : Fintype.card τ ≤
        Fintype.card τ * ((T.zip m).filter (fun p ↦ p.2 = m.foldr max 0)).length :=
      Nat.le_mul_of_pos_right _ hmr_len
    rw [thetaUpperAux]; omega
  have hatom_body : (thetaUpperBody T m).atomCount + Fintype.card τ ≤
      m.foldr max 0 + 3 * Fintype.card τ * T.length := by
    dsimp only [thetaUpperBody]
    split_ifs with hign
    · exact hatom1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlen) _)
    · rw [ac_or, bigOr_atomCount _ _ (mt List.map_eq_nil_iff.1 hign), List.map_map,
        sum_map_const _ _ (Fintype.card τ) (fun π _ ↦ by dsimp; rw [atomCount_typeFormula]),
        List.length_drop]
      have hmul : Fintype.card τ * (T.length - m.length) + 3 * Fintype.card τ * m.length ≤
          3 * Fintype.card τ * T.length :=
        calc Fintype.card τ * (T.length - m.length) + 3 * Fintype.card τ * m.length
            ≤ 3 * Fintype.card τ * (T.length - m.length) + 3 * Fintype.card τ * m.length :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
          _ = 3 * Fintype.card τ * ((T.length - m.length) + m.length) := by ring
          _ = 3 * Fintype.card τ * T.length := by rw [Nat.sub_add_cancel hlen]
      omega
  have ht1 : 1 ≤ T.length := List.length_pos_of_ne_nil hT
  rw [chiUpper_def, ite_eq_right hne0,
    UnaryFormula.size_eq_two_mul_atomCount_add_quantifierCount_sub_one,
    ac_all, atomCount_exFromTwo, ac_all, qc_all, quantifierCount_exFromTwo, qc_all,
    (UnaryFormula.isQF_iff_quantifierCount_eq_zero _).1 (isQF_thetaUpperBody T m)]
  have hlin : 2 * (3 * Fintype.card τ * T.length) = 6 * Fintype.card τ * T.length := by ring
  exact Nat.le_sub_of_add_le (by omega)

private lemma realize_thetaUpperStep_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M' : UnaryModel τ n) (pairs : List (UnaryType τ × ℕ)) {m_r : ℕ}
    (hle : ∀ p ∈ pairs, p.2 ≤ m_r) {p₀ : UnaryType τ × ℕ} (hp₀ : p₀ ∈ pairs)
    (huniq : ∀ p ∈ pairs, p.1 = p₀.1 → p = p₀) {s : Interp (Fin n)} {y : Fin n} {x : ℕ → Fin n}
    (hy : s 0 = some y) (hx : ∀ j, 1 ≤ j → j ≤ m_r → s j = some (x j))
    (htx1 : typeOf M' (x 1) = p₀.1) :
    ∀ (fuel i : ℕ), 1 ≤ i → i + fuel = m_r → i ≤ p₀.2 →
      (Realize M' s (thetaUpperStep pairs m_r fuel i) ↔
        (∃ j, i ≤ j ∧ j ≤ p₀.2 ∧ y = x j) ∨ typeOf M' y ≠ p₀.1)
  | 0, i, hi1, hsum, hip₀ => by
    have himr : i = m_r := by omega
    subst himr; dsimp only [thetaUpperStep]
    have hp₀_eq : p₀.2 = i := le_antisymm (hle p₀ hp₀) hip₀
    have hx1 : s 1 = some (x 1) := hx 1 le_rfl (by omega)
    have hne_mr : pairs.filter (fun p ↦ p.2 = i) ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.2 ⟨hp₀, by simpa using hp₀_eq⟩)
    rw [realize_or, realize_eq_of_eq hy (hx i hi1 le_rfl),
      realize_bigOr _ _ _ _ (mt List.map_eq_nil_iff.1 hne_mr)]
    constructor
    · rintro (heq | ⟨φ, hφ, hsat⟩)
      · exact Or.inl ⟨i, le_rfl, hip₀, heq⟩
      · rcases List.mem_map.1 hφ with ⟨p, hp, rfl⟩
        rw [realize_and, realize_typeFormula M' p.1 hx1,
          realize_neg_typeFormula M' p.1 hy] at hsat
        have hp_eq := huniq p (List.mem_filter.1 hp).1 (hsat.1.symm.trans htx1)
        exact Or.inr (hp_eq ▸ hsat.2)
    · rintro (⟨j, hj1, hj2, hyeq⟩ | hne_t)
      · exact Or.inl (show j = i by omega ▸ hyeq)
      · refine Or.inr ⟨.and (typeFormula p₀.1 1) (typeFormula p₀.1 0).neg,
          List.mem_map.2 ⟨p₀, List.mem_filter.2 ⟨hp₀, by simpa using hp₀_eq⟩, rfl⟩, ?_⟩
        rw [realize_and, realize_typeFormula M' p₀.1 hx1, realize_neg_typeFormula M' p₀.1 hy]
        exact ⟨htx1, hne_t⟩
  | fuel + 1, i, hi1, hsum, hip₀ => by
    dsimp only [thetaUpperStep]
    have hx1 : s 1 = some (x 1) := hx 1 le_rfl (by omega)
    have hxi : s i = some (x i) := hx i hi1 (by omega)
    by_cases hp₀_eq : p₀.2 = i
    · have hne_i : pairs.filter (fun p ↦ p.2 = i) ≠ [] :=
        List.ne_nil_of_mem (List.mem_filter.2 ⟨hp₀, by simpa using hp₀_eq⟩)
      rw [ite_eq_right hne_i, realize_or, realize_eq_of_eq hy hxi, realize_or,
        realize_bigOr _ _ _ _ (mt List.map_eq_nil_iff.1 hne_i), realize_and,
        realize_bigAnd _ _ _ _ (mt List.map_eq_nil_iff.1 hne_i)]
      constructor
      · rintro (heq | ⟨φ, hφ, hsat⟩ | ⟨hall, _⟩)
        · exact Or.inl ⟨i, le_rfl, hip₀, heq⟩
        · rcases List.mem_map.1 hφ with ⟨p, hp, rfl⟩
          rw [realize_and, realize_typeFormula M' p.1 hx1,
            realize_neg_typeFormula M' p.1 hy] at hsat
          have hp_eq := huniq p (List.mem_filter.1 hp).1 (hsat.1.symm.trans htx1)
          exact Or.inr (hp_eq ▸ hsat.2)
        · have hnot := hall (typeFormula p₀.1 1).neg
            (List.mem_map.2 ⟨p₀, List.mem_filter.2 ⟨hp₀, by simpa using hp₀_eq⟩, rfl⟩)
          rw [realize_neg_typeFormula M' p₀.1 hx1] at hnot; exact absurd htx1 hnot
      · rintro (⟨j, hj1, hj2, hyeq⟩ | hne_t)
        · exact Or.inl (show j = i by omega ▸ hyeq)
        · refine Or.inr (Or.inl ⟨.and (typeFormula p₀.1 1) (typeFormula p₀.1 0).neg,
            List.mem_map.2 ⟨p₀, List.mem_filter.2 ⟨hp₀, by simpa using hp₀_eq⟩, rfl⟩, ?_⟩)
          rw [realize_and, realize_typeFormula M' p₀.1 hx1, realize_neg_typeFormula M' p₀.1 hy]
          exact ⟨htx1, hne_t⟩
    · have ih := realize_thetaUpperStep_iff M' pairs hle hp₀ huniq hy hx htx1
        fuel (i + 1) (by omega) (by omega) (by omega)
      by_cases hnil : pairs.filter (fun p ↦ p.2 = i) = []
      · rw [ite_eq_left hnil, realize_or, realize_eq_of_eq hy hxi, ih]
        constructor
        · rintro (heq | ⟨j, hj1, hj2, hyeq⟩ | hne_t)
          · exact Or.inl ⟨i, le_rfl, hip₀, heq⟩
          · exact Or.inl ⟨j, by omega, hj2, hyeq⟩
          · exact Or.inr hne_t
        · rintro (⟨j, hj1, hj2, hyeq⟩ | hne_t)
          · by_cases hji : j = i
            · exact Or.inl (hji ▸ hyeq)
            · exact Or.inr (Or.inl ⟨j, by omega, hj2, hyeq⟩)
          · exact Or.inr (Or.inr hne_t)
      · rw [ite_eq_right hnil, realize_or, realize_eq_of_eq hy hxi, realize_or,
          realize_bigOr _ _ _ _ (mt List.map_eq_nil_iff.1 hnil), realize_and,
          realize_bigAnd _ _ _ _ (mt List.map_eq_nil_iff.1 hnil), ih]
        have hp_ne : ∀ p ∈ pairs.filter (fun p ↦ p.2 = i), typeOf M' (x 1) ≠ p.1 := fun p hp h ↦ by
          rcases List.mem_filter.1 hp with ⟨hp_mem, hp_eq⟩
          simp only [decide_eq_true_eq] at hp_eq
          exact hp₀_eq (huniq p hp_mem (h.symm.trans htx1) ▸ hp_eq)
        have hall_true : ∀ φ ∈ (pairs.filter (fun p ↦ p.2 = i)).map
            (fun p ↦ (typeFormula p.1 1).neg), Realize M' s φ := fun φ hφ ↦ by
          rcases List.mem_map.1 hφ with ⟨p, hp, rfl⟩
          exact (realize_neg_typeFormula M' p.1 hx1).2 (hp_ne p hp)
        constructor
        · rintro (heq | ⟨φ, hφ, hsat⟩ | ⟨_, ⟨j, hj1, hj2, hyeq⟩ | hne_t⟩)
          · exact Or.inl ⟨i, le_rfl, hip₀, heq⟩
          · rcases List.mem_map.1 hφ with ⟨p, hp, rfl⟩
            rw [realize_and, realize_typeFormula M' p.1 hx1] at hsat
            exact absurd hsat.1 (hp_ne p hp)
          · exact Or.inl ⟨j, by omega, hj2, hyeq⟩
          · exact Or.inr hne_t
        · rintro (⟨j, hj1, hj2, hyeq⟩ | hne_t)
          · by_cases hji : j = i
            · exact Or.inl (hji ▸ hyeq)
            · exact Or.inr (Or.inr ⟨hall_true, Or.inl ⟨j, by omega, hj2, hyeq⟩⟩)
          · exact Or.inr (Or.inr ⟨hall_true, Or.inr hne_t⟩)

private lemma interp_chi_eval {n m_r : ℕ} (hn : 0 < n) (hmr : 1 ≤ m_r)
    (a y : Fin n) (f : Fin (m_r - 1) → Fin n) :
    let x : ℕ → Fin n := fun j ↦
      if j = 1 then a else if _ : 2 ≤ j ∧ j ≤ m_r then f ⟨j - 2, by omega⟩ else ⟨0, hn⟩
    let s := (updateFromTwo (emptyInterp.update 1 a) f).update 0 y
    s 0 = some y ∧ x 1 = a ∧ ∀ j, 1 ≤ j → j ≤ m_r → s j = some (x j) := by
  refine ⟨Interp.update_self _ _ _, by simp, fun j hj1 hj2 ↦ ?_⟩
  rw [Interp.update_of_ne _ (by omega : j ≠ 0)]
  by_cases hj : j = 1
  · subst hj; dsimp only [updateFromTwo]
    rw [dite_eq_right (by omega : ¬ (2 ≤ 1 ∧ 1 ≤ m_r - 1 + 1)), Interp.update_self]; simp
  · have h2a : 2 ≤ j ∧ j ≤ m_r - 1 + 1 := ⟨by omega, by omega⟩
    have h2b : 2 ≤ j ∧ j ≤ m_r := ⟨by omega, hj2⟩
    dsimp only [updateFromTwo]
    rw [dite_eq_left h2a, ite_eq_right hj, dite_eq_left h2b]

/-- Semantic characterization of `chiUpper T m`: on models realizing precisely `T`, `χ(T, m)` holds
iff `|π_i|_{M'} ≤ m_i` for every zipped pair `(π_i, m_i)`. -/
theorem satSentence_chiUpper_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (hn : 0 < n) (M' : UnaryModel τ n) {T : List (UnaryType τ)} (hT_nodup : T.Nodup)
    (hreal : ∀ π : UnaryType τ, 0 < typeCount M' π ↔ π ∈ T)
    {m : List ℕ} (hlen : m.length ≤ T.length) (hpos : ∀ c ∈ m, 1 ≤ c) :
    SatSentence M' (chiUpper T m) ↔ ∀ p ∈ T.zip m, typeCount M' p.1 ≤ p.2 := by
  rw [chiUpper_def]
  split_ifs with h0
  · have hm_nil : m = [] := by by_contra hne; have := hpos _ (foldr_max_mem hne); omega
    subst hm_nil; simp [satSentence_all_eq M']
  · have hmr1 : 1 ≤ m.foldr max 0 := by omega
    have hle_p : ∀ p ∈ T.zip m, p.2 ≤ m.foldr max 0 := fun p hp ↦
      le_foldr_max (List.of_mem_zip hp).2
    rw [satSentence_def, realize_all]
    simp_rw [realize_exFromTwo, realize_all]
    constructor
    · intro hsat p₀ hp₀
      obtain ⟨a, ha_type⟩ := (typeCount_pos_iff M' p₀.1).1 ((hreal p₀.1).2 (List.of_mem_zip hp₀).1)
      obtain ⟨f, hf⟩ := hsat a
      let x : ℕ → Fin n := fun j ↦
        if j = 1 then a else if _ : 2 ≤ j ∧ j ≤ m.foldr max 0 then f ⟨j - 2, by omega⟩ else ⟨0, hn⟩
      have hnot_ign : p₀.1 ∉ T.drop m.length := nodup_zip_notMem_drop hT_nodup hp₀
      have hcov : Finset.univ.filter (fun y : Fin n ↦ typeOf M' y = p₀.1) ⊆
          (Finset.Icc 1 p₀.2).image x := by
        intro y hy
        have hty : typeOf M' y = p₀.1 := (Finset.mem_filter.1 hy).2
        obtain ⟨hy0, hx1, hxj⟩ := interp_chi_eval hn hmr1 a y f
        have hy_sat := hf y
        let s := (updateFromTwo (emptyInterp.update 1 a) f).update 0 y
        have haux : Realize M' s (thetaUpperAux (T.zip m) (m.foldr max 0) 1) := by
          change Realize M' s (thetaUpperBody T m) at hy_sat
          dsimp only [thetaUpperBody] at hy_sat
          by_cases hign : T.drop m.length = []
          · rwa [ite_eq_left hign] at hy_sat
          · rw [ite_eq_right hign, realize_or] at hy_sat
            rcases hy_sat with hign_sat | hrest
            · rw [realize_bigOr _ _ _ _ (mt List.map_eq_nil_iff.1 hign)] at hign_sat
              rcases hign_sat with ⟨φ, hφ, hsat_φ⟩
              rcases List.mem_map.1 hφ with ⟨π, hπ, rfl⟩
              rw [realize_typeFormula M' π (hxj 1 le_rfl hmr1), hx1, ha_type] at hsat_φ
              exact absurd (hsat_φ.symm ▸ hπ) hnot_ign
            · exact hrest
        have hstep := (realize_thetaUpperStep_iff M' (T.zip m) hle_p hp₀
          (fun p hp heq ↦ nodup_zip_eq_fst hT_nodup hp hp₀ heq) hy0 hxj (hx1 ▸ ha_type)
          (m.foldr max 0 - 1) 1 le_rfl (by omega) (hpos p₀.2 (List.of_mem_zip hp₀).2)).1 haux
        rcases hstep with ⟨j, hj1, hj2, hyeq⟩ | hne_t
        · exact Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, hj2⟩, hyeq.symm⟩
        · exact absurd hty hne_t
      calc typeCount M' p₀.1
          = (Finset.univ.filter (fun y : Fin n ↦ typeOf M' y = p₀.1)).card := typeCount_def M' p₀.1
        _ ≤ ((Finset.Icc 1 p₀.2).image x).card := Finset.card_le_card hcov
        _ ≤ (Finset.Icc 1 p₀.2).card := Finset.card_image_le
        _ = p₀.2 := by rw [Nat.card_Icc]; omega
    · intro hle_cnt a
      let π₁ := typeOf M' a
      have hπ₁_T : π₁ ∈ T := (hreal π₁).1 ((typeCount_pos_iff M' π₁).2 ⟨a, rfl⟩)
      rcases mem_zip_or_drop_of_mem hlen hπ₁_T with ⟨p₀, hp₀, hp₀_fst⟩ | hign_mem
      · let S := Finset.univ.filter (fun z : Fin n ↦ typeOf M' z = p₀.1)
        have haS : a ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hp₀_fst.symm⟩
        have hS_le : S.card ≤ p₀.2 := by rw [← typeCount_def]; exact hle_cnt p₀ hp₀
        let S' := S.erase a
        have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem haS
        let eS' : Fin S'.card ≃ S' := S'.equivFin.symm
        let f : Fin (m.foldr max 0 - 1) → Fin n := fun j ↦
          if h : j.1 < S'.card then (eS' ⟨j.1, h⟩).1 else a
        refine ⟨f, fun y ↦ ?_⟩
        obtain ⟨hy0, hx1, hxj⟩ := interp_chi_eval hn hmr1 a y f
        let x : ℕ → Fin n := fun j ↦
          if j = 1 then a else if _ : 2 ≤ j ∧ j ≤ m.foldr max 0 then f ⟨j - 2, by omega⟩
          else ⟨0, hn⟩
        let s := (updateFromTwo (emptyInterp.update 1 a) f).update 0 y
        have hp₀_pos : 1 ≤ p₀.2 := hpos p₀.2 (List.of_mem_zip hp₀).2
        have haux : Realize M' s (thetaUpperAux (T.zip m) (m.foldr max 0) 1) := by
          rw [thetaUpperAux, realize_thetaUpperStep_iff M' (T.zip m) hle_p hp₀
            (fun p hp heq ↦ nodup_zip_eq_fst hT_nodup hp hp₀ heq) hy0 hxj (hx1 ▸ hp₀_fst.symm)
            (m.foldr max 0 - 1) 1 le_rfl (by omega) hp₀_pos]
          by_cases hty : typeOf M' y = p₀.1
          · left
            by_cases hya : y = a
            · exact ⟨1, le_rfl, hp₀_pos, hya.trans hx1.symm⟩
            · have hyS' : y ∈ S' := Finset.mem_erase.2
                ⟨hya, Finset.mem_filter.2 ⟨Finset.mem_univ _, hty⟩⟩
              let k := eS'.symm ⟨y, hyS'⟩
              have hk_lt : k.1 < S'.card := k.2
              have hle_mr : p₀.2 ≤ m.foldr max 0 := hle_p p₀ hp₀
              refine ⟨k.1 + 2, by omega, by omega, ?_⟩
              have hx_eval : x (k.1 + 2) = (eS' k).1 := by
                have h2 : 2 ≤ k.1 + 2 ∧ k.1 + 2 ≤ m.foldr max 0 := ⟨by omega, by omega⟩
                have hne1 : k.1 + 2 ≠ 1 := by omega
                simp only [x, hne1, ↓reduceIte, h2, ↓reduceDIte, f, Nat.add_sub_cancel, hk_lt]
                rfl
              change y = x (k.1 + 2)
              rw [hx_eval, Equiv.apply_symm_apply]
          · exact Or.inr hty
        change Realize M' s (thetaUpperBody T m); dsimp only [thetaUpperBody]
        split_ifs
        · exact haux
        · exact (realize_or _ _ _ _).2 (Or.inr haux)
      · refine ⟨fun _ ↦ a, fun y ↦ ?_⟩
        obtain ⟨_, hx1, hxj⟩ := interp_chi_eval hn hmr1 a y (fun _ ↦ a)
        have hign : T.drop m.length ≠ [] := List.ne_nil_of_mem hign_mem
        dsimp only [thetaUpperBody]; rw [ite_eq_right hign, realize_or]
        refine Or.inl ((realize_bigOr _ _ _ _ (mt List.map_eq_nil_iff.1 hign)).2
          ⟨typeFormula π₁ 1, List.mem_map.2 ⟨π₁, hign_mem, rfl⟩,
            (realize_typeFormula M' π₁ (hx1 ▸ hxj 1 le_rfl hmr1)).2 rfl⟩)

end UpperBoundFormula

section AgreementLemma

private lemma secondLargestCount_eq_sup_erase {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) {a₂ : α} (hmax : ∀ a : α, f a ≤ f a₂) :
    secondLargestCount f = (Finset.univ.erase a₂).sup f := by
  apply le_antisymm
  · rw [secondLargestCount_def]
    refine Finset.sup_le fun a _ ↦ Finset.sup_le fun b hb ↦ ?_
    have hba : b ≠ a := (Finset.mem_erase.1 hb).1
    by_cases ha : a = a₂
    · exact (min_le_right _ _).trans (Finset.le_sup (f := f)
        (Finset.mem_erase.2 ⟨ha ▸ hba, Finset.mem_univ b⟩))
    · exact (min_le_left _ _).trans (Finset.le_sup (f := f)
        (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩))
  · refine Finset.sup_le fun a ha ↦ ?_
    have hne : a ≠ a₂ := (Finset.mem_erase.1 ha).1
    rw [secondLargestCount_def]
    calc f a = min (f a) (f a₂) := (min_eq_left (hmax a)).symm
      _ ≤ (Finset.univ.erase a).sup (fun b ↦ min (f a) (f b)) :=
        Finset.le_sup (f := fun b ↦ min (f a) (f b))
          (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ a₂⟩)
      _ ≤ Finset.univ.sup (fun x ↦ (Finset.univ.erase x).sup fun b ↦ min (f x) (f b)) :=
        Finset.le_sup (f := fun x ↦ (Finset.univ.erase x).sup fun b ↦ min (f x) (f b))
          (Finset.mem_univ a)

/-- `secondLargestCount (typeCount M)` agrees with the sorted-list `secondMaxTypeCount M`. -/
theorem secondLargestCount_typeCount_eq_secondMaxTypeCount
    {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) :
    secondLargestCount (typeCount M) = secondMaxTypeCount M := by
  obtain ⟨π₂, hπ₂_max, hsec_eq⟩ := exists_max_secondMax_types M
  rw [hsec_eq]
  exact secondLargestCount_eq_sup_erase (typeCount M) fun π ↦
    hπ₂_max ▸ typeCount_le_maxTypeCount M π

end AgreementLemma

section FullFOUpperBounds

private lemma size_support_phiLower_chiUpper_le {τ : Type*} [Fintype τ] [DecidableEq τ]
    [Nonempty τ] {T : List (UnaryType τ)} (hT : T ≠ []) (ht_pow : T.length ≤ 2 ^ Fintype.card τ)
    {m₁ m₂ : List ℕ} (hlen₁ : m₁.length ≤ T.length) (hlen₂ : m₂.length ≤ T.length)
    (hpos₁ : ∀ c ∈ m₁, 1 ≤ c) (hpos₂ : ∀ c ∈ m₂, 1 ≤ c)
    {B₁ B₂ : ℕ} (hB₁ : m₁.foldr max 0 ≤ B₁) (hB₂ : m₂.foldr max 0 ≤ B₂) :
    (UnaryFormula.and (realizedSupportFormula T) (.and (phiLower T m₁) (chiUpper T m₂))).size ≤
      3 * B₁ + 3 * B₂ + cTau τ := by
  let P := Fintype.card τ * T.length
  have hP : 1 ≤ P := Nat.mul_pos Fintype.card_pos (List.length_pos_of_ne_nil hT)
  have h4 : 4 * Fintype.card τ * T.length = 4 * P := by ring
  have h6 : 6 * Fintype.card τ * T.length = 6 * P := by ring
  have h14 : 14 * Fintype.card τ * T.length = 14 * P := by ring
  have hsup : (realizedSupportFormula T).size = 4 * P + T.length := by
    rw [size_realizedSupportFormula hT, h4]
  have hc : 14 * P + T.length ≤ cTau τ := by
    rw [← h14]; exact fourteen_mul_add_le_cTau ht_pow
  have hsz₁ : (phiLower T m₁).size + 2 ≤ 3 * B₁ + 4 * P := by
    by_cases hm₁ : m₁ = []
    · subst hm₁; rw [phiLower_def]; simp; omega
    · have := size_phiLower_le hT hm₁ hlen₁ hpos₁; rw [h4] at this; omega
  have hsz₂ : (chiUpper T m₂).size ≤ 3 * B₂ + 6 * P := by
    by_cases hm₂ : m₂ = []
    · subst hm₂; rw [chiUpper_def]; simp; omega
    · have := size_chiUpper_le hT hm₂ hlen₂ hpos₂; rw [h6] at this; omega
  rw [sz_and, sz_and]; omega

/-- First complete defining sentence `φ(M)` bounding every realized type from below
(`uusi_arxiv.tex`, proof of `thm:upper-bound`). -/
def phiModel {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) :
    UnaryFormula τ :=
  let T := realizedTypes M
  if T = [] then .all 0 (.eq 0 0)
  else .and (realizedSupportFormula T) (phiLower T (T.map (typeCount M)))

/-- Definitional unfolding of `phiModel`. -/
lemma phiModel_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) :
    phiModel M =
      if realizedTypes M = [] then .all 0 (.eq 0 0)
      else .and (realizedSupportFormula (realizedTypes M))
        (phiLower (realizedTypes M) ((realizedTypes M).map (typeCount M))) := rfl

/-- Second complete defining sentence `ψ(M)` bounding all non-largest realized types from below
and above (`uusi_arxiv.tex`, proof of `thm:upper-bound`). -/
def psiModel {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) :
    UnaryFormula τ :=
  let T := realizedTypes M
  if T = [] then .all 0 (.eq 0 0)
  else
    let m := T.dropLast.map (typeCount M)
    .and (realizedSupportFormula T) (.and (phiLower T m) (chiUpper T m))

/-- Definitional unfolding of `psiModel`. -/
lemma psiModel_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) :
    psiModel M =
      if realizedTypes M = [] then .all 0 (.eq 0 0)
      else
        let m := (realizedTypes M).dropLast.map (typeCount M)
        .and (realizedSupportFormula (realizedTypes M))
          (.and (phiLower (realizedTypes M) m) (chiUpper (realizedTypes M) m)) := rfl

/-- `phiModel M` defines the isomorphism class of `M`. -/
theorem definesModel_phiModel {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : DefinesModel M (phiModel M) := by
  rw [definesModel_def, phiModel_def]
  split_ifs with hT
  · refine ⟨isSentence_all_eq, fun M' ↦ ?_⟩
    rw [eq_of_realizedTypes_nil hT M']
    exact ⟨fun _ ↦ Isomorphic.refl M, fun _ ↦ satSentence_all_eq M⟩
  · have hn : 0 < n := (realizedTypes_ne_nil_iff M).1 hT
    let m := (realizedTypes M).map (typeCount M)
    have hzip : (realizedTypes M).zip m = (realizedTypes M).map (fun π ↦ (π, typeCount M π)) := by
      simpa using zip_append_map (typeCount M) (realizedTypes M) []
    have hpos : ∀ c ∈ m, 1 ≤ c := fun c hc ↦ by
      rcases List.mem_map.1 hc with ⟨π, hπ, rfl⟩; exact (mem_realizedTypes_iff M π).1 hπ
    have hlen : m.length ≤ (realizedTypes M).length := by simp [m]
    refine ⟨isSentence_and (isSentence_realizedSupportFormula hT)
      (isSentence_phiLower (realizedTypes M) m), fun M' ↦ ?_⟩
    rw [satSentence_def, realize_and, ← satSentence_def, ← satSentence_def,
      satSentence_realizedSupportFormula_iff M' hT]
    constructor
    · rintro ⟨hreal, hphi⟩
      have hge := (satSentence_phiLower_iff hn M' (nodup_realizedTypes M) hreal hlen hpos).1 hphi
      have hle : ∀ π : UnaryType τ, typeCount M π ≤ typeCount M' π := fun π ↦ by
        by_cases hmem : π ∈ realizedTypes M
        · exact hge (π, typeCount M π) (hzip ▸ List.mem_map.2 ⟨π, hmem, rfl⟩)
        · have h0 : typeCount M π = 0 := by
            by_contra hne; exact hmem ((mem_realizedTypes_iff M π).2 (Nat.pos_of_ne_zero hne))
          omega
      have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun π _ ↦ hle π).1
        (by rw [sum_typeCount M, sum_typeCount M'])
      exact (isomorphic_iff_typeCount_eq M' M).2 fun π ↦ (heq π (Finset.mem_univ π)).symm
    · intro hiso
      have hreal : ∀ π : UnaryType τ, 0 < typeCount M' π ↔ π ∈ realizedTypes M := fun π ↦ by
        rw [← hiso.typeCount_eq π, mem_realizedTypes_iff]
      refine ⟨hreal, (satSentence_phiLower_iff hn M' (nodup_realizedTypes M) hreal hlen hpos).2
        fun p hp ↦ ?_⟩
      rw [hzip] at hp; rcases List.mem_map.1 hp with ⟨π, _, rfl⟩
      rw [← hiso.typeCount_eq π]

/-- Size bound for `phiModel M`: at most `3 * maxTypeCount M + cTau τ`. -/
theorem size_phiModel_le {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ] {n : ℕ}
    (M : UnaryModel τ n) : (phiModel M).size ≤ 3 * maxTypeCount M + cTau τ := by
  rw [phiModel_def]
  split_ifs with hT
  · have hc := thirty_le_cTau (τ := τ); rw [sz_all_eq]; omega
  · let P := Fintype.card τ * (realizedTypes M).length
    have hP : 1 ≤ P := Nat.mul_pos Fintype.card_pos (List.length_pos_of_ne_nil hT)
    have h4 : 4 * Fintype.card τ * (realizedTypes M).length = 4 * P := by ring
    have h14 : 14 * Fintype.card τ * (realizedTypes M).length = 14 * P := by ring
    have hm : (realizedTypes M).map (typeCount M) ≠ [] := mt List.map_eq_nil_iff.1 hT
    have hpos : ∀ c ∈ (realizedTypes M).map (typeCount M), 1 ≤ c := fun c hc ↦ by
      rcases List.mem_map.1 hc with ⟨π, hπ, rfl⟩; exact (mem_realizedTypes_iff M π).1 hπ
    have hmr_le : ((realizedTypes M).map (typeCount M)).foldr max 0 ≤ maxTypeCount M :=
      foldr_max_le fun c hc ↦ by
        rcases List.mem_map.1 hc with ⟨π, _, rfl⟩; exact typeCount_le_maxTypeCount M π
    have hsup : (realizedSupportFormula (realizedTypes M)).size =
        4 * P + (realizedTypes M).length := by rw [size_realizedSupportFormula hT, h4]
    have hlow := size_phiLower_le hT hm (by simp) hpos
    rw [h4] at hlow
    have hc : 14 * P + (realizedTypes M).length ≤ cTau τ := by
      rw [← h14]; exact fourteen_mul_add_le_cTau (realizedTypes_length_le M)
    rw [sz_and]; omega

private lemma typeCount_le_secondMaxTypeCount_of_mem_dropLast {τ : Type*} [Fintype τ]
    [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) {π : UnaryType τ}
    (hπ : π ∈ (realizedTypes M).dropLast) : typeCount M π ≤ secondMaxTypeCount M := by
  rw [List.dropLast_eq_take] at hπ
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hπ
  rw [List.length_take] at hi
  have h1 : ¬ (realizedTypes M).length ≤ 1 := by omega
  rw [List.getElem_take, secondMaxTypeCount_def, dite_eq_right h1]
  by_cases heq : i = (realizedTypes M).length - 2
  · subst heq; exact le_rfl
  · exact (List.pairwise_iff_getElem.1 (pairwise_realizedTypes M)) i
      ((realizedTypes M).length - 2) (by omega) (by omega) (by omega)

/-- Quantifier rank of `psiModel M` is at most `secondMaxTypeCount M + 1`. -/
theorem quantifierRank_psiModel_le {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : (psiModel M).quantifierRank ≤ secondMaxTypeCount M + 1 := by
  rw [psiModel_def]; dsimp only
  split_ifs with hT
  · rw [qr_all_eq]; omega
  · have hmr_le : ((realizedTypes M).dropLast.map (typeCount M)).foldr max 0 ≤
        secondMaxTypeCount M := foldr_max_le fun c hc ↦ by
      rcases List.mem_map.1 hc with ⟨π, hπ, rfl⟩
      exact typeCount_le_secondMaxTypeCount_of_mem_dropLast M hπ
    have hsup := quantifierRank_realizedSupportFormula hT
    have hlow := quantifierRank_phiLower_le (realizedTypes M)
      ((realizedTypes M).dropLast.map (typeCount M))
    have hchi := quantifierRank_chiUpper_le (realizedTypes M)
      ((realizedTypes M).dropLast.map (typeCount M))
    rw [qr_and, qr_and]; omega

/-- `psiModel M` defines the isomorphism class of `M`. -/
theorem definesModel_psiModel {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : DefinesModel M (psiModel M) := by
  rw [definesModel_def, psiModel_def]; dsimp only
  split_ifs with hT
  · refine ⟨isSentence_all_eq, fun M' ↦ ?_⟩
    rw [eq_of_realizedTypes_nil hT M']
    exact ⟨fun _ ↦ Isomorphic.refl M, fun _ ↦ satSentence_all_eq M⟩
  · have hn : 0 < n := (realizedTypes_ne_nil_iff M).1 hT
    let m := (realizedTypes M).dropLast.map (typeCount M)
    have hlen_m : m.length ≤ (realizedTypes M).length := by simp [m]
    have hpos : ∀ c ∈ m, 1 ≤ c := fun c hc ↦ by
      rcases List.mem_map.1 hc with ⟨π, hπ, rfl⟩
      exact (mem_realizedTypes_iff M π).1 (List.dropLast_subset _ hπ)
    have hsplit : realizedTypes M = (realizedTypes M).dropLast ++ [(realizedTypes M).getLast hT] :=
      (List.dropLast_append_getLast hT).symm
    have hzip : (realizedTypes M).zip m =
        (realizedTypes M).dropLast.map (fun π ↦ (π, typeCount M π)) := by
      conv_lhs => rw [hsplit]
      exact zip_append_map (typeCount M) (realizedTypes M).dropLast [(realizedTypes M).getLast hT]
    refine ⟨isSentence_and (isSentence_realizedSupportFormula hT)
      (isSentence_and (isSentence_phiLower _ m) (isSentence_chiUpper _ m)), fun M' ↦ ?_⟩
    rw [satSentence_def, realize_and, realize_and, ← satSentence_def, ← satSentence_def,
      ← satSentence_def, satSentence_realizedSupportFormula_iff M' hT]
    constructor
    · rintro ⟨hreal, hlow, hchi⟩
      have hge := (satSentence_phiLower_iff hn M' (nodup_realizedTypes M) hreal hlen_m hpos).1 hlow
      have hle := (satSentence_chiUpper_iff hn M' (nodup_realizedTypes M) hreal hlen_m hpos).1 hchi
      refine (isomorphic_iff_typeCount_eq M' M).2
        (typeCount_eq_of_eq_on_erase ((realizedTypes M).getLast hT) fun π hne ↦ ?_)
      by_cases hmem : π ∈ realizedTypes M
      · have hmem' : π ∈ (realizedTypes M).dropLast := by
          rw [hsplit, List.mem_append, List.mem_singleton] at hmem; exact hmem.resolve_right hne
        have hp : (π, typeCount M π) ∈ (realizedTypes M).zip m :=
          hzip ▸ List.mem_map.2 ⟨π, hmem', rfl⟩
        exact le_antisymm (hle _ hp) (hge _ hp)
      · have h0' : typeCount M' π = 0 := by
          by_contra hpos'; exact hmem ((hreal π).1 (Nat.pos_of_ne_zero hpos'))
        have h0 : typeCount M π = 0 := by
          by_contra hpos'; exact hmem ((mem_realizedTypes_iff M π).2 (Nat.pos_of_ne_zero hpos'))
        omega
    · intro hiso
      have hreal : ∀ π : UnaryType τ, 0 < typeCount M' π ↔ π ∈ realizedTypes M := fun π ↦ by
        rw [← hiso.typeCount_eq π, mem_realizedTypes_iff]
      refine ⟨hreal,
        (satSentence_phiLower_iff hn M' (nodup_realizedTypes M) hreal hlen_m hpos).2 fun p hp ↦ ?_,
        (satSentence_chiUpper_iff hn M' (nodup_realizedTypes M) hreal hlen_m hpos).2 fun p hp ↦ ?_⟩
      · rw [hzip] at hp; rcases List.mem_map.1 hp with ⟨π, _, rfl⟩; rw [← hiso.typeCount_eq π]
      · rw [hzip] at hp; rcases List.mem_map.1 hp with ⟨π, _, rfl⟩; rw [← hiso.typeCount_eq π]

/-- Size bound for `psiModel M`: at most `6 * secondMaxTypeCount M + cTau τ`. -/
theorem size_psiModel_le {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ] {n : ℕ}
    (M : UnaryModel τ n) : (psiModel M).size ≤ 6 * secondMaxTypeCount M + cTau τ := by
  rw [psiModel_def]; dsimp only
  split_ifs with hT
  · have hc := thirty_le_cTau (τ := τ); rw [sz_all_eq]; omega
  · have hpos : ∀ c ∈ (realizedTypes M).dropLast.map (typeCount M), 1 ≤ c := fun c hc ↦ by
      rcases List.mem_map.1 hc with ⟨π, hπ, rfl⟩
      exact (mem_realizedTypes_iff M π).1 (List.dropLast_subset _ hπ)
    have hmr_le : ((realizedTypes M).dropLast.map (typeCount M)).foldr max 0 ≤
        secondMaxTypeCount M := foldr_max_le fun c hc ↦ by
      rcases List.mem_map.1 hc with ⟨π, hπ, rfl⟩
      exact typeCount_le_secondMaxTypeCount_of_mem_dropLast M hπ
    exact (size_support_phiLower_chiUpper_le hT (realizedTypes_length_le M)
      (by simp) (by simp) hpos hpos hmr_le hmr_le).trans (by omega)

/-- Main FO upper bound (`thm:upper-bound`):
`C(M) ≤ min (3 * |π_ℓ| + c_τ, 6 * |π_{ℓ-1}| + c_τ)`. -/
theorem descriptionComplexity_le_min {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {n : ℕ} (M : UnaryModel τ n) :
    descriptionComplexity M ≤
      min (3 * maxTypeCount M + cTau τ) (6 * secondMaxTypeCount M + cTau τ) :=
  le_min
    ((descriptionComplexity_le_of_defines (definesModel_phiModel M)).trans (size_phiModel_le M))
    ((descriptionComplexity_le_of_defines (definesModel_psiModel M)).trans (size_psiModel_le M))

/-- Global FO upper bound (`cor:maximum-description-complexity`): `C(M) ≤ 2 * n + c_τ`. -/
theorem descriptionComplexity_le_two_mul_add_cTau {τ : Type*} [Fintype τ] [Nonempty τ]
    {n : ℕ} (M : UnaryModel τ n) :
    descriptionComplexity M ≤ 2 * n + cTau τ := by
  classical
  have hmin := descriptionComplexity_le_min M
  have hsum := secondMaxTypeCount_add_maxTypeCount_le M
  omega

end FullFOUpperBounds

section BoundedRankUpperBounds

/-- Largest entry of `equivDTuple d M` strictly below `d` (`0` if all types have count `≥ d`). -/
def maxBelowD {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) : ℕ :=
  (Finset.univ.filter fun π : UnaryType τ ↦ equivDTuple d M π < d).sup (equivDTuple d M)

/-- Definitional unfolding of `maxBelowD`. -/
lemma maxBelowD_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) :
    maxBelowD d M =
      (Finset.univ.filter fun π : UnaryType τ ↦ equivDTuple d M π < d).sup (equivDTuple d M) :=
  rfl

/-- For `1 ≤ d`, `maxBelowD d M` is strictly less than `d`. -/
theorem maxBelowD_lt {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    (hd : 1 ≤ d) (M : UnaryModel τ n) : maxBelowD d M < d := by
  have hle : maxBelowD d M ≤ d - 1 := by
    rw [maxBelowD_def]
    refine Finset.sup_le fun π hπ ↦ ?_
    have hlt : equivDTuple d M π < d := (Finset.mem_filter.1 hπ).2; omega
  omega

private lemma lt_of_mem_takeWhile {α : Type*} (f : α → ℕ) (d : ℕ) :
    ∀ {L : List α} {a : α}, a ∈ L.takeWhile (fun x ↦ decide (f x < d)) → f a < d
  | [], _, ha => by simp at ha
  | x :: xs, a, ha => by
    by_cases hx : f x < d
    · simp only [List.takeWhile_cons, hx, decide_true, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | hmem
      · exact hx
      · exact lt_of_mem_takeWhile f d hmem
    · simp [hx] at ha

private lemma le_of_mem_dropWhile_pairwise {α : Type*} (f : α → ℕ) (d : ℕ) :
    ∀ {L : List α}, L.Pairwise (fun a b ↦ f a ≤ f b) →
      ∀ a ∈ L.dropWhile (fun x ↦ decide (f x < d)), d ≤ f a
  | [], _, _, ha => by simp at ha
  | x :: xs, hp, a, ha => by
    rw [List.pairwise_cons] at hp
    by_cases hx : f x < d
    · simp only [List.dropWhile_cons, hx, decide_true, ↓reduceIte] at ha
      exact le_of_mem_dropWhile_pairwise f d hp.2 a ha
    · simp only [List.dropWhile_cons, hx, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons] at ha
      rcases ha with rfl | hmem
      · omega
      · have := hp.1 a hmem; omega

/-- General `FO_d`-defining sentence `φ_d(M)` for the `≡_d`-equivalence class of `M`
(`uusi_arxiv.tex`, proof of `thm:d-upper-bound`). -/
def phiDModel {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) : UnaryFormula τ :=
  let T := realizedTypes M
  if T = [] then .all 0 (.eq 0 0)
  else
    let mAll := T.map (equivDTuple d M)
    let mLt := (T.takeWhile (fun π ↦ decide (typeCount M π < d))).map (typeCount M)
    .and (realizedSupportFormula T) (.and (phiLower T mAll) (chiUpper T mLt))

/-- Definitional unfolding of `phiDModel`. -/
lemma phiDModel_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) :
    phiDModel d M =
      let T := realizedTypes M
      if T = [] then .all 0 (.eq 0 0)
      else
        let mAll := T.map (equivDTuple d M)
        let mLt := (T.takeWhile (fun π ↦ decide (typeCount M π < d))).map (typeCount M)
        .and (realizedSupportFormula T) (.and (phiLower T mAll) (chiUpper T mLt)) := rfl

private lemma foldr_max_mLt_le {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) :
    (((realizedTypes M).takeWhile (fun π ↦ decide (typeCount M π < d))).map
      (typeCount M)).foldr max 0 ≤ maxBelowD d M :=
  foldr_max_le fun c hc ↦ by
    rcases List.mem_map.1 hc with ⟨π, hπ, rfl⟩
    have hπ_lt : typeCount M π < d := lt_of_mem_takeWhile (typeCount M) d hπ
    have heqv : equivDTuple d M π = typeCount M π := by
      rw [equivDTuple_def, min_eq_left hπ_lt.le]
    rw [← heqv, maxBelowD_def]
    exact Finset.le_sup (f := equivDTuple d M)
      (Finset.mem_filter.2 ⟨Finset.mem_univ π, heqv ▸ hπ_lt⟩)

private lemma quantifierRank_phiDModel_le {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    (hd : 1 ≤ d) (M : UnaryModel τ n) : (phiDModel d M).quantifierRank ≤ d := by
  rw [phiDModel_def]; dsimp only
  split_ifs with hT
  · rw [qr_all_eq]; exact hd
  · have hmAll_le : ((realizedTypes M).map (equivDTuple d M)).foldr max 0 ≤ d :=
      foldr_max_le fun c hc ↦ by
        rcases List.mem_map.1 hc with ⟨π, _, rfl⟩; rw [equivDTuple_def]; exact min_le_right _ _
    have hmLt_le := foldr_max_mLt_le d M
    have hmax_lt := maxBelowD_lt hd M
    have hsup := quantifierRank_realizedSupportFormula hT
    have hlow := quantifierRank_phiLower_le (realizedTypes M)
      ((realizedTypes M).map (equivDTuple d M))
    have hchi := quantifierRank_chiUpper_le (realizedTypes M)
      (((realizedTypes M).takeWhile (fun π ↦ decide (typeCount M π < d))).map (typeCount M))
    rw [qr_and, qr_and]; omega

private lemma definesClass_phiDModel {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    (hd : 1 ≤ d) (M : UnaryModel τ n) : DefinesClass d M (phiDModel d M) := by
  rw [definesClass_def, phiDModel_def]; dsimp only
  split_ifs with hT
  · refine ⟨isSentence_all_eq, fun M' ↦ ?_⟩
    rw [eq_of_realizedTypes_nil hT M']
    exact ⟨fun _ ↦ equivD_refl d M, fun _ ↦ satSentence_all_eq M⟩
  · have hn : 0 < n := (realizedTypes_ne_nil_iff M).1 hT
    let Tlt := (realizedTypes M).takeWhile (fun π ↦ decide (typeCount M π < d))
    let Tge := (realizedTypes M).dropWhile (fun π ↦ decide (typeCount M π < d))
    let mAll := (realizedTypes M).map (equivDTuple d M)
    let mLt := Tlt.map (typeCount M)
    have hsplit : realizedTypes M = Tlt ++ Tge :=
      (List.takeWhile_append_dropWhile
        (p := fun π ↦ decide (typeCount M π < d)) (l := realizedTypes M)).symm
    have hlen_all : mAll.length ≤ (realizedTypes M).length := by simp [mAll]
    have hlen_lt : mLt.length ≤ (realizedTypes M).length := by
      rw [List.length_map, hsplit, List.length_append]; omega
    have hzip_all : (realizedTypes M).zip mAll =
        (realizedTypes M).map (fun π ↦ (π, equivDTuple d M π)) := by
      simpa using zip_append_map (equivDTuple d M) (realizedTypes M) []
    have hzip_lt : (realizedTypes M).zip mLt = Tlt.map (fun π ↦ (π, typeCount M π)) := by
      conv_lhs => rw [hsplit]
      exact zip_append_map (typeCount M) Tlt Tge
    have hpos_all : ∀ c ∈ mAll, 1 ≤ c := fun c hc ↦ by
      rcases List.mem_map.1 hc with ⟨π, hπ, rfl⟩
      have := (mem_realizedTypes_iff M π).1 hπ; rw [equivDTuple_def]; omega
    have hpos_lt : ∀ c ∈ mLt, 1 ≤ c := fun c hc ↦ by
      rcases List.mem_map.1 hc with ⟨π, hπ, rfl⟩
      have hπT : π ∈ realizedTypes M := by rw [hsplit]; exact List.mem_append_left Tge hπ
      exact (mem_realizedTypes_iff M π).1 hπT
    refine ⟨isSentence_and (isSentence_realizedSupportFormula hT)
      (isSentence_and (isSentence_phiLower _ mAll) (isSentence_chiUpper _ mLt)), fun M' ↦ ?_⟩
    rw [satSentence_def, realize_and, realize_and, ← satSentence_def, ← satSentence_def,
      ← satSentence_def, satSentence_realizedSupportFormula_iff M' hT]
    constructor
    · rintro ⟨hreal, hlow, hchi⟩
      have hge := (satSentence_phiLower_iff hn M' (nodup_realizedTypes M) hreal
        hlen_all hpos_all).1 hlow
      have hle := (satSentence_chiUpper_iff hn M' (nodup_realizedTypes M) hreal
        hlen_lt hpos_lt).1 hchi
      rw [equivD_iff_symm]; intro π
      by_cases hmem : π ∈ realizedTypes M
      · have hlo : min (typeCount M π) d ≤ typeCount M' π := by
          have h := hge (π, equivDTuple d M π) (hzip_all ▸ List.mem_map.2 ⟨π, hmem, rfl⟩)
          dsimp only at h; rwa [equivDTuple_def] at h
        have hmem_sp : π ∈ Tlt ++ Tge := hsplit ▸ hmem
        rcases List.mem_append.1 hmem_sp with hmem_lt | hmem_ge
        · have hlt_π : typeCount M π < d := lt_of_mem_takeWhile (typeCount M) d hmem_lt
          have hhi : typeCount M' π ≤ typeCount M π :=
            hle (π, typeCount M π) (hzip_lt ▸ List.mem_map.2 ⟨π, hmem_lt, rfl⟩)
          omega
        · have hge_π : d ≤ typeCount M π :=
            le_of_mem_dropWhile_pairwise (typeCount M) d (pairwise_realizedTypes M) π hmem_ge
          omega
      · have h0' : typeCount M' π = 0 := by
          by_contra hne; exact hmem ((hreal π).1 (Nat.pos_of_ne_zero hne))
        have h0 : typeCount M π = 0 := by
          by_contra hne; exact hmem ((mem_realizedTypes_iff M π).2 (Nat.pos_of_ne_zero hne))
        omega
    · intro heqv
      have hsym := (equivD_iff_symm d M' M).1 heqv
      have hreal : ∀ π : UnaryType τ, 0 < typeCount M' π ↔ π ∈ realizedTypes M := fun π ↦ by
        rw [mem_realizedTypes_iff]; have := hsym π; omega
      refine ⟨hreal,
        (satSentence_phiLower_iff hn M' (nodup_realizedTypes M) hreal hlen_all hpos_all).2
          fun p hp ↦ ?_,
        (satSentence_chiUpper_iff hn M' (nodup_realizedTypes M) hreal hlen_lt hpos_lt).2
          fun p hp ↦ ?_⟩
      · rw [hzip_all] at hp; rcases List.mem_map.1 hp with ⟨π, _, rfl⟩
        dsimp only; have := hsym π; rw [equivDTuple_def]; omega
      · rw [hzip_lt] at hp; rcases List.mem_map.1 hp with ⟨π, hπ, rfl⟩
        dsimp only
        have hlt_π : typeCount M π < d := lt_of_mem_takeWhile (typeCount M) d hπ
        have := hsym π; omega

private lemma size_phiDModel_le {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ] {n d : ℕ}
    (hd : 1 ≤ d) (M : UnaryModel τ n) :
    (phiDModel d M).size ≤ 3 * d + 3 * maxBelowD d M + cTau τ := by
  rw [phiDModel_def]; dsimp only
  split_ifs with hT
  · have hc := thirty_le_cTau (τ := τ); rw [sz_all_eq]; omega
  · let Tlt := (realizedTypes M).takeWhile (fun π ↦ decide (typeCount M π < d))
    let Tge := (realizedTypes M).dropWhile (fun π ↦ decide (typeCount M π < d))
    let mAll := (realizedTypes M).map (equivDTuple d M)
    let mLt := Tlt.map (typeCount M)
    have hsplit : realizedTypes M = Tlt ++ Tge :=
      (List.takeWhile_append_dropWhile
        (p := fun π ↦ decide (typeCount M π < d)) (l := realizedTypes M)).symm
    have hlen_lt : mLt.length ≤ (realizedTypes M).length := by
      rw [List.length_map, hsplit, List.length_append]; omega
    have hpos_all : ∀ c ∈ mAll, 1 ≤ c := fun c hc ↦ by
      rcases List.mem_map.1 hc with ⟨π, hπ, rfl⟩
      have := (mem_realizedTypes_iff M π).1 hπ; rw [equivDTuple_def]; omega
    have hpos_lt : ∀ c ∈ mLt, 1 ≤ c := fun c hc ↦ by
      rcases List.mem_map.1 hc with ⟨π, hπ, rfl⟩
      have hπT : π ∈ realizedTypes M := by rw [hsplit]; exact List.mem_append_left Tge hπ
      exact (mem_realizedTypes_iff M π).1 hπT
    have hmAll_le : mAll.foldr max 0 ≤ d := foldr_max_le fun c hc ↦ by
      rcases List.mem_map.1 hc with ⟨π, _, rfl⟩; rw [equivDTuple_def]; exact min_le_right _ _
    exact size_support_phiLower_chiUpper_le hT (realizedTypes_length_le M) (by simp [mAll])
      hlen_lt hpos_all hpos_lt hmAll_le (foldr_max_mLt_le d M)

/-- General `FO_d` upper bound (`thm:d-upper-bound`, part 1):
`C_d(M) ≤ 3 * d + 3 * maxBelowD d M + c_τ`. -/
theorem dDescriptionComplexity_le_general {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {n d : ℕ} (hd : 1 ≤ d) (M : UnaryModel τ n) :
    dDescriptionComplexity d M ≤ 3 * d + 3 * maxBelowD d M + cTau τ :=
  (dDescriptionComplexity_le_of_defines (definesClass_phiDModel hd M)
    (quantifierRank_phiDModel_le hd M)).trans (size_phiDModel_le hd M)

/-- Tighter `FO_d` upper bound (`thm:d-upper-bound`, part 2): when the second largest coordinate
`m_{t-1}` of `equivDTuple d M` is strictly below `d`, `C_d(M) ≤ 6 * m_{t-1} + c_τ`. -/
theorem dDescriptionComplexity_le_of_secondLargest_lt
    {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ] {n d : ℕ}
    (M : UnaryModel τ n) (hsec : secondLargestCount (equivDTuple d M) < d) :
    dDescriptionComplexity d M ≤ 6 * secondLargestCount (equivDTuple d M) + cTau τ := by
  obtain ⟨π₂, hπ₂_max, hsec_eq⟩ := exists_max_secondMax_types M
  have hmax_d : ∀ π : UnaryType τ, equivDTuple d M π ≤ equivDTuple d M π₂ := fun π ↦ by
    have hle : typeCount M π ≤ typeCount M π₂ := hπ₂_max ▸ typeCount_le_maxTypeCount M π
    rw [equivDTuple_def, equivDTuple_def]; omega
  have hsec_sup : secondLargestCount (equivDTuple d M) =
      (Finset.univ.erase π₂).sup (equivDTuple d M) :=
    secondLargestCount_eq_sup_erase (equivDTuple d M) hmax_d
  have hlt_other : ∀ π : UnaryType τ, π ≠ π₂ → typeCount M π < d := fun π hne ↦ by
    have hle_sup : equivDTuple d M π ≤ secondLargestCount (equivDTuple d M) := by
      rw [hsec_sup]
      exact Finset.le_sup (f := equivDTuple d M) (Finset.mem_erase.2 ⟨hne, Finset.mem_univ π⟩)
    have hlt_min : equivDTuple d M π < d := lt_of_le_of_lt hle_sup hsec
    rw [equivDTuple_def] at hlt_min; omega
  have heq_sec : secondMaxTypeCount M = secondLargestCount (equivDTuple d M) := by
    rw [hsec_eq, hsec_sup]
    refine Finset.sup_congr rfl fun π hπ ↦ ?_
    have hlt := hlt_other π (Finset.mem_erase.1 hπ).1
    rw [equivDTuple_def, min_eq_left hlt.le]
  have hdef_cls : DefinesClass d M (psiModel M) := by
    have hdef := definesModel_psiModel M
    rw [definesModel_def] at hdef; rw [definesClass_def]
    refine ⟨hdef.1, fun M' ↦ (hdef.2 M').trans ⟨fun hiso ↦ hiso.equivD d, fun heqv ↦ ?_⟩⟩
    have hsym := (equivD_iff_symm d M' M).1 heqv
    refine (isomorphic_iff_typeCount_eq M' M).2 (typeCount_eq_of_eq_on_erase π₂ fun π hne ↦ ?_)
    have hlt := hlt_other π hne; have := hsym π; omega
  have hqr : (psiModel M).quantifierRank ≤ d := by
    have := quantifierRank_psiModel_le M; omega
  have hsz : (psiModel M).size ≤ 6 * secondLargestCount (equivDTuple d M) + cTau τ := by
    rw [← heq_sec]; exact size_psiModel_le M
  exact (dDescriptionComplexity_le_of_defines hdef_cls hqr).trans hsz

/-- Global `FO_d` upper bound (corollary following `thm:d-upper-bound`):
`C_d(M) ≤ 6 * d - 3 + c_τ`. -/
theorem dDescriptionComplexity_le_six_mul_sub_three_add_cTau
    {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ] {n d : ℕ}
    (hd : 1 ≤ d) (M : UnaryModel τ n) :
    dDescriptionComplexity d M ≤ 6 * d - 3 + cTau τ := by
  have hgen := dDescriptionComplexity_le_general hd M
  have hlt := maxBelowD_lt hd M
  omega

end BoundedRankUpperBounds

end

end Papers.arxiv_2406_02108
