module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio J. Calderón Martín and José M. Sánchez Delgado, "On the Structure of Graded Lie
Superalgebras", arXiv:2403.08494 (v1, 2024-03-13; DOI 10.1142/S0217732312501428),
https://arxiv.org/abs/2403.08494. Original paper copyright (c) 2012/2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2403.08494/README.md. -/

public import Papers.arxiv_2403_08494.Basic
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Connections in the Group Support and Direct Sum Decompositions

This module formalizes Section 2 of Antonio J. Calderón Martín and José M. Sánchez Delgado,
*On the Structure of Graded Lie Superalgebras* (`arXiv:2403.08494v1`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2403_08494.IsConnectionSeq`, `Papers.arxiv_2403_08494.IsConnected`,
  `Papers.arxiv_2403_08494.connClass`: `Σ_G`-connections and equivalence classes `𝔺_g`.
- `Papers.arxiv_2403_08494.isEquivalence_isConnected` (`\label{pro1}`),
  `Papers.arxiv_2403_08494.connSetoid`, `Papers.arxiv_2403_08494.connClass_closed`
  (`\label{C_g cerrado}`).
- `Papers.arxiv_2403_08494.connOneSubmodule`,
  `Papers.arxiv_2403_08494.connSupportSubmodule`,
  `Papers.arxiv_2403_08494.connIdeal`: the submodules `𝔏_{𝔺_g, 1}`, `V_{𝔺_g}`, and
  `𝔏_{𝔺_g} = 𝔏_{𝔺_g, 1} ⊕ V_{𝔺_g}` (`\label{suma16}`).
- `Papers.arxiv_2403_08494.bracketSubmodule_connIdeal_self_le`,
  `Papers.arxiv_2403_08494.bracketSubmodule_connIdeal_eq_bot_of_notMem` (`\label{pro2}`).
- `Papers.arxiv_2403_08494.isGradedIdeal_connIdeal`,
  `Papers.arxiv_2403_08494.isConnected_and_one_eq_of_isGrSimple` (`\label{teo1}`).
- `Papers.arxiv_2403_08494.idealOfQuotient`,
  `Papers.arxiv_2403_08494.top_eq_complement_sup_iSup_idealOfQuotient` (`\label{teo2}`),
  `Papers.arxiv_2403_08494.isInternal_idealOfQuotient_of_center_eq_bot` (`\label{co1}`).

## Source correspondence

- `main.tex`, Section 2:
  `\label{pro1}`, `\label{C_g cerrado}`, `\label{suma16}`, `\label{pro2}`, `\label{teo1}`,
  `\label{teo2}`, `\label{co1}`.
-/

@[expose] public section

namespace Papers.arxiv_2403_08494

open Superalgebra

/-! ### Connections in a symmetric subset of an abelian group -/

section Connections

variable {G : Type*} [CommGroup G]

/-- A nonempty list `gs : List G` is an `S`-connection from `g` to `g'` if all entries lie in
`S`, its head is `g`, every nonempty proper prefix has product in `S`, and its total product is
`g'` or `g'⁻¹`. -/
def IsConnectionSeq (S : Set G) (g g' : G) (gs : List G) : Prop :=
  gs ≠ [] ∧
    (∀ x ∈ gs, x ∈ S) ∧
    gs.head? = some g ∧
    (∀ k : ℕ, 1 ≤ k → k < gs.length → (gs.take k).prod ∈ S) ∧
    (gs.prod = g' ∨ gs.prod = g'⁻¹)

theorem isConnectionSeq_def (S : Set G) (g g' : G) (gs : List G) :
    IsConnectionSeq S g g' gs =
      (gs ≠ [] ∧
        (∀ x ∈ gs, x ∈ S) ∧
        gs.head? = some g ∧
        (∀ k : ℕ, 1 ≤ k → k < gs.length → (gs.take k).prod ∈ S) ∧
        (gs.prod = g' ∨ gs.prod = g'⁻¹)) := rfl

@[simp, grind =]
theorem isConnectionSeq_iff {S : Set G} {g g' : G} {gs : List G} :
    IsConnectionSeq S g g' gs ↔
      gs ≠ [] ∧
        (∀ x ∈ gs, x ∈ S) ∧
        gs.head? = some g ∧
        (∀ k : ℕ, 1 ≤ k → k < gs.length → (gs.take k).prod ∈ S) ∧
        (gs.prod = g' ∨ gs.prod = g'⁻¹) :=
  Iff.rfl

/-- `g` is `S`-connected to `g'` if `g, g' ∈ S` and there exists an `S`-connection sequence from
`g` to `g'`. -/
def IsConnected (S : Set G) (g g' : G) : Prop :=
  g ∈ S ∧ g' ∈ S ∧ ∃ gs : List G, IsConnectionSeq S g g' gs

theorem isConnected_def (S : Set G) (g g' : G) :
    IsConnected S g g' = (g ∈ S ∧ g' ∈ S ∧ ∃ gs : List G, IsConnectionSeq S g g' gs) := rfl

@[simp, grind =]
theorem isConnected_iff {S : Set G} {g g' : G} :
    IsConnected S g g' ↔ g ∈ S ∧ g' ∈ S ∧ ∃ gs : List G, IsConnectionSeq S g g' gs :=
  Iff.rfl

/-- The `S`-connected component `𝔺_g = {g' ∈ S | IsConnected S g g'}` of `g`. -/
def connClass (S : Set G) (g : G) : Set G :=
  {g' : G | IsConnected S g g'}

theorem connClass_def (S : Set G) (g : G) : connClass S g = {g' : G | IsConnected S g g'} := rfl

@[simp, grind =]
theorem mem_connClass_iff {S : Set G} {g g' : G} :
    g' ∈ connClass S g ↔ IsConnected S g g' := Iff.rfl

/-- Reflexivity of `IsConnected S` on `S`. -/
theorem isConnected_refl {S : Set G} {g : G} (hg : g ∈ S) : IsConnected S g g :=
  ⟨hg, hg, [g], List.cons_ne_nil _ _, fun _ hx ↦ by simp_all, rfl,
    fun k hk1 hklen ↦ by simp at hklen; omega, Or.inl (by simp)⟩

/-- Any `g ∈ S` is `S`-connected to `g⁻¹` when `g⁻¹ ∈ S`. -/
theorem isConnected_inv {S : Set G} {g : G} (hg : g ∈ S) (hgi : g⁻¹ ∈ S) :
    IsConnected S g g⁻¹ :=
  ⟨hg, hgi, [g], List.cons_ne_nil _ _, fun _ hx ↦ by simp_all, rfl,
    fun k hk1 hklen ↦ by simp at hklen; omega, Or.inr (by simp)⟩

/-- Two elements `g` and `g'` in `S` with `g * g' ∈ S` are `S`-connected via `[g, g']`. -/
theorem isConnected_of_mul_mem {S : Set G} {g g' : G} (hg : g ∈ S) (hg' : g' ∈ S)
    (hmul : g * g' ∈ S) : IsConnected S g (g * g') := by
  refine ⟨hg, hmul, [g, g'], List.cons_ne_nil _ _, fun x hx ↦ ?_, rfl, fun k hk1 hklen ↦ ?_,
    Or.inl (by simp)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · simp only [List.length_cons, List.length_nil, Nat.zero_add] at hklen
    have hk : k = 1 := by omega
    subst hk
    simpa using hg

private lemma prod_map_inv_comm (l : List G) : (l.map (·⁻¹)).prod = l.prod⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, mul_inv_rev, mul_comm]

private lemma prod_reverse_comm (l : List G) : l.reverse.prod = l.prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, mul_comm]

/-- Prefix-product identity for the reversed inverse tail `gs.prod :: gs.tail.reverse.map (·⁻¹)`. -/
theorem take_tail_reverse_inv_eq (gs : List G) {k : ℕ} (hk1 : 1 ≤ k) (hklen : k ≤ gs.length) :
    ((gs.prod :: gs.tail.reverse.map (·⁻¹)).take k).prod =
      (gs.take (gs.length + 1 - k)).prod := by
  cases gs with
  | nil => simp at hklen; omega
  | cons a t =>
    simp only [List.length_cons] at hklen ⊢
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [List.take_succ_cons, List.prod_cons, List.tail_cons, List.map_reverse]
    rw [List.take_reverse, List.length_map, ← List.map_drop, prod_reverse_comm, prod_map_inv_comm]
    have hsplit := congrArg List.prod (List.take_append_drop (t.length - m) t)
    rw [List.prod_append] at hsplit
    have hlen : t.length + 1 + 1 - (m + 1) = (t.length - m) + 1 := by omega
    rw [hlen, List.take_succ_cons, List.prod_cons]
    calc
      (a * t.prod) * (t.drop (t.length - m)).prod⁻¹
          = a * (t.prod * (t.drop (t.length - m)).prod⁻¹) := mul_assoc _ _ _
      _ = a * ((t.take (t.length - m)).prod * (t.drop (t.length - m)).prod *
            (t.drop (t.length - m)).prod⁻¹) := by rw [hsplit]
      _ = a * (t.take (t.length - m)).prod := by
            rw [mul_assoc, mul_inv_cancel, mul_one]

private lemma take_tail_reverse_eq (gs : List G) {k : ℕ} (hk1 : 1 ≤ k) (hklen : k ≤ gs.length) :
    ((gs.prod⁻¹ :: gs.tail.reverse).take k).prod =
      ((gs.take (gs.length + 1 - k)).prod)⁻¹ := by
  cases gs with
  | nil => simp at hklen; omega
  | cons a t =>
    simp only [List.length_cons] at hklen ⊢
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [List.take_succ_cons, List.prod_cons, List.tail_cons]
    rw [List.take_reverse, prod_reverse_comm]
    have hsplit := congrArg List.prod (List.take_append_drop (t.length - m) t)
    rw [List.prod_append] at hsplit
    have hlen : t.length + 1 + 1 - (m + 1) = (t.length - m) + 1 := by omega
    rw [hlen, List.take_succ_cons, List.prod_cons, ← hsplit]
    simp only [mul_inv_rev]
    rw [mul_comm (t.drop _).prod⁻¹, mul_assoc, mul_assoc, mul_comm a⁻¹,
      ← mul_assoc _ _ a⁻¹, inv_mul_cancel, one_mul]

/-- Symmetry of `IsConnected S` when `S` is closed under inversion (`\label{pro1}`). -/
theorem isConnected_symm {S : Set G} (hinv : ∀ x ∈ S, x⁻¹ ∈ S) {g g' : G}
    (h : IsConnected S g g') : IsConnected S g' g := by
  rcases h with ⟨hg, hg', gs, hne, hmem, hhead, hpref, hprod⟩
  refine ⟨hg', hg, ?_⟩
  rcases hprod with hprod | hprod
  · refine ⟨g' :: gs.tail.reverse.map (·⁻¹), List.cons_ne_nil _ _, ?_, rfl, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.mem_map, List.mem_reverse] at hx
      rcases hx with rfl | ⟨y, hy, rfl⟩
      · exact hg'
      · exact hinv y (hmem y (List.mem_of_mem_tail hy))
    · intro k hk1 hklen
      have hglen : k ≤ gs.length := by
        cases gs with
        | nil => exact absurd rfl hne
        | cons a t => simp only [List.length_cons, List.length_map, List.length_reverse,
            List.length_tail] at hklen ⊢; omega
      have hrew := take_tail_reverse_inv_eq gs hk1 hglen
      rw [← hprod, hrew]
      by_cases hk1' : k = 1
      · subst hk1'
        simpa [hprod] using hg'
      · have hpos : 1 ≤ gs.length + 1 - k := by omega
        have hlt : gs.length + 1 - k < gs.length := by omega
        exact hpref (gs.length + 1 - k) hpos hlt
    · have hglen : gs.length ≤ gs.length := le_rfl
      have hrew := take_tail_reverse_inv_eq gs (Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne))
        hglen
      have hlen_eq : (g' :: gs.tail.reverse.map (·⁻¹)).length = gs.length := by
        cases gs with
        | nil => exact absurd rfl hne
        | cons a t => simp
      rw [← List.take_length (l := g' :: gs.tail.reverse.map (·⁻¹)), hlen_eq, ← hprod, hrew]
      cases gs with
      | nil => exact absurd rfl hne
      | cons a t =>
        simp only [List.length_cons]
        have ha : a = g := by simpa using hhead
        subst ha
        exact Or.inl (by simp)
  · refine ⟨g' :: gs.tail.reverse, List.cons_ne_nil _ _, ?_, rfl, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.mem_reverse] at hx
      rcases hx with rfl | hy
      · exact hg'
      · exact hmem x (List.mem_of_mem_tail hy)
    · intro k hk1 hklen
      have hglen : k ≤ gs.length := by
        cases gs with
        | nil => exact absurd rfl hne
        | cons a t => simp only [List.length_cons, List.length_reverse,
            List.length_tail] at hklen ⊢; omega
      have hrew := take_tail_reverse_eq gs hk1 hglen
      have hg'eq : g' = gs.prod⁻¹ := by rw [hprod, inv_inv]
      rw [hg'eq, hrew]
      by_cases hk1' : k = 1
      · subst hk1'
        simpa [← hg'eq] using hg'
      · have hpos : 1 ≤ gs.length + 1 - k := by omega
        have hlt : gs.length + 1 - k < gs.length := by omega
        exact hinv _ (hpref (gs.length + 1 - k) hpos hlt)
    · have hglen : gs.length ≤ gs.length := le_rfl
      have hrew := take_tail_reverse_eq gs (Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne))
        hglen
      have hlen_eq : (g' :: gs.tail.reverse).length = gs.length := by
        cases gs with
        | nil => exact absurd rfl hne
        | cons a t => simp
      have hg'eq : g' = gs.prod⁻¹ := by rw [hprod, inv_inv]
      rw [← List.take_length (l := g' :: gs.tail.reverse), hlen_eq, hg'eq, hrew]
      cases gs with
      | nil => exact absurd rfl hne
      | cons a t =>
        simp only [List.length_cons]
        have ha : a = g := by simpa using hhead
        subst ha
        exact Or.inr (by simp)

/-- Transitivity of `IsConnected S` when `S` is closed under inversion (`\label{pro1}`). -/
theorem isConnected_trans {S : Set G} (hinv : ∀ x ∈ S, x⁻¹ ∈ S) {g g' g'' : G}
    (h₁ : IsConnected S g g') (h₂ : IsConnected S g' g'') : IsConnected S g g'' := by
  rcases h₁ with ⟨hg, hg', gs₁, hne₁, hmem₁, hhead₁, hpref₁, hprod₁⟩
  rcases h₂ with ⟨_, hg'', gs₂, hne₂, hmem₂, hhead₂, hpref₂, hprod₂⟩
  refine ⟨hg, hg'', ?_⟩
  cases hgs₂ : gs₂ with
  | nil => exact absurd hgs₂ hne₂
  | cons a₂ t₂ =>
    rw [hgs₂] at hne₂ hmem₂ hhead₂ hpref₂ hprod₂
    have ha₂ : a₂ = g' := by simpa using hhead₂
    rw [ha₂] at hmem₂ hpref₂ hprod₂
    cases t₂ with
    | nil =>
      refine ⟨gs₁, hne₁, hmem₁, hhead₁, hpref₁, ?_⟩
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod₂
      rcases hprod₁ with hp₁ | hp₁ <;> rcases hprod₂ with hp₂ | hp₂
      · exact Or.inl (hp₁.trans hp₂)
      · exact Or.inr (hp₁.trans hp₂)
      · exact Or.inr (by rw [hp₁, hp₂])
      · exact Or.inl (by rw [hp₁, hp₂, inv_inv])
    | cons b₂ s₂ =>
      rcases hprod₁ with hprod₁ | hprod₁
      · refine ⟨gs₁ ++ b₂ :: s₂, List.append_ne_nil_of_left_ne_nil hne₁ _, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx₁ | hx₂
          · exact hmem₁ x hx₁
          · exact hmem₂ x (List.mem_cons_of_mem g' hx₂)
        · cases gs₁ with
          | nil => exact absurd rfl hne₁
          | cons a₁ t₁ => simpa using hhead₁
        · intro k hk1 hklen
          rw [List.length_append] at hklen
          by_cases hk : k < gs₁.length
          · rw [List.take_append_of_le_length (Nat.le_of_lt hk)]
            exact hpref₁ k hk1 hk
          · have hkge : gs₁.length ≤ k := Nat.le_of_not_lt hk
            rw [List.take_append, List.prod_append, List.take_of_length_le hkge, hprod₁]
            by_cases hkeq : k = gs₁.length
            · subst hkeq
              simpa using hg'
            · have hpos : 1 ≤ k - gs₁.length + 1 := by omega
              have hlt : k - gs₁.length + 1 < (g' :: b₂ :: s₂).length := by
                simp only [List.length_cons] at hklen ⊢; omega
              have hsub := hpref₂ (k - gs₁.length + 1) hpos hlt
              simpa [List.take_succ_cons, List.prod_cons] using hsub
        · rw [List.prod_append, hprod₁]
          simpa [List.prod_cons] using hprod₂
      · refine ⟨gs₁ ++ (b₂ :: s₂).map (·⁻¹), List.append_ne_nil_of_left_ne_nil hne₁ _,
          ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx₁ | hx₂
          · exact hmem₁ x hx₁
          · rcases List.mem_map.mp hx₂ with ⟨y, hy, rfl⟩
            exact hinv y (hmem₂ y (List.mem_cons_of_mem g' hy))
        · cases gs₁ with
          | nil => exact absurd rfl hne₁
          | cons a₁ t₁ => simpa using hhead₁
        · intro k hk1 hklen
          rw [List.length_append, List.length_map] at hklen
          by_cases hk : k < gs₁.length
          · rw [List.take_append_of_le_length (Nat.le_of_lt hk)]
            exact hpref₁ k hk1 hk
          · have hkge : gs₁.length ≤ k := Nat.le_of_not_lt hk
            rw [List.take_append, List.prod_append, List.take_of_length_le hkge, hprod₁,
              ← List.map_take, prod_map_inv_comm]
            by_cases hkeq : k = gs₁.length
            · subst hkeq
              simpa using hinv g' hg'
            · have hpos : 1 ≤ k - gs₁.length + 1 := by omega
              have hlt : k - gs₁.length + 1 < (g' :: b₂ :: s₂).length := by
                simp only [List.length_cons] at hklen ⊢; omega
              have hsub := hinv _ (hpref₂ (k - gs₁.length + 1) hpos hlt)
              simpa [List.take_succ_cons, List.prod_cons, mul_inv_rev, mul_comm] using hsub
        · rw [List.prod_append, hprod₁, prod_map_inv_comm]
          have hmul : g'⁻¹ * (b₂ :: s₂).prod⁻¹ = (g' :: b₂ :: s₂).prod⁻¹ := by
            simp [List.prod_cons, mul_inv_rev, mul_comm]
          rw [hmul]
          rcases hprod₂ with hp₂ | hp₂
          · exact Or.inr (by simp [hp₂])
          · exact Or.inl (by simp [hp₂])

/-- On a symmetric subset `S ⊆ G`, `S`-connectedness is an equivalence relation (`\label{pro1}`). -/
theorem isEquivalence_isConnected {S : Set G} (hinv : ∀ x ∈ S, x⁻¹ ∈ S) :
    Equivalence (fun a b : ↥S ↦ IsConnected S a.1 b.1) where
  refl x := isConnected_refl x.2
  symm h := isConnected_symm hinv h
  trans h₁ h₂ := isConnected_trans hinv h₁ h₂

/-- The `Setoid` on `↥S` induced by `S`-connectedness (`\label{pro1}`). -/
def connSetoid {S : Set G} (hinv : ∀ x ∈ S, x⁻¹ ∈ S) : Setoid ↥S where
  r a b := IsConnected S a.1 b.1
  iseqv := isEquivalence_isConnected hinv

/-- Every element in `connClass S g` has its inverse in `connClass S g`. -/
theorem inv_mem_connClass {S : Set G} (hinv : ∀ x ∈ S, x⁻¹ ∈ S) {g g' : G}
    (hg' : g' ∈ connClass S g) : g'⁻¹ ∈ connClass S g :=
  isConnected_trans hinv hg' (isConnected_inv hg'.2.1 (hinv g' hg'.2.1))

/-- If `h ∉ connClass S g`, then `connClass S g` and `connClass S h` are disjoint. -/
theorem disjoint_connClass_of_notMem {S : Set G} (hinv : ∀ x ∈ S, x⁻¹ ∈ S) {g h : G}
    (hnot : h ∉ connClass S g) : Disjoint (connClass S g) (connClass S h) := by
  rw [Set.disjoint_left]
  intro x hxg hxh
  apply hnot
  exact isConnected_trans hinv hxg (isConnected_symm hinv hxh)

/-- If `g' ∈ connClass S g`, then `connClass S g' = connClass S g`. -/
theorem connClass_eq_of_mem {S : Set G} (hinv : ∀ x ∈ S, x⁻¹ ∈ S) {g g' : G}
    (hg' : g' ∈ connClass S g) : connClass S g' = connClass S g := by
  ext x
  exact ⟨fun hx ↦ isConnected_trans hinv hg' hx,
    fun hx ↦ isConnected_trans hinv (isConnected_symm hinv hg') hx⟩

/-- Closure of `connClass S g` under products in `S` (`\label{C_g cerrado}`): if `g' ∈ 𝔺_g`
and `g'', g' * g'' ∈ S`, then `g'' ∈ 𝔺_g` and `g' * g'' ∈ 𝔺_g`. -/
theorem connClass_closed {S : Set G} (hinv : ∀ x ∈ S, x⁻¹ ∈ S) {g g' g'' : G}
    (hg' : g' ∈ connClass S g) (hg'' : g'' ∈ S) (hmul : g' * g'' ∈ S) :
    g'' ∈ connClass S g ∧ g' * g'' ∈ connClass S g := by
  have h1 : IsConnected S g' (g' * g'') := isConnected_of_mul_mem hg'.2.1 hg'' hmul
  have hmul' : IsConnected S g (g' * g'') := isConnected_trans hinv hg' h1
  have h2 : IsConnected S (g' * g'') g'' := by
    have hmul2 := isConnected_of_mul_mem hmul (hinv g' hg'.2.1) (by
      simpa [mul_assoc, mul_inv_cancel, mul_one, mul_comm g' g''] using hg'')
    simpa [mul_assoc, mul_inv_cancel, mul_one, mul_comm g' g''] using hmul2
  exact ⟨isConnected_trans hinv hmul' h2, hmul'⟩

end Connections

/-! ### Associated graded ideals `𝔏_{𝔺_g}` and decompositions -/

section ConnectedIdeals

variable {R L G : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [CommGroup G]
variable (ℒ : ZMod 2 → Submodule R L) (𝔏 : G → Submodule R L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The `𝔏 1`-part `𝔏_{𝔺_g, 1} = ∑_{g' ∈ 𝔺_g} [𝔏 g', 𝔏 g'⁻¹]` of the ideal associated to `𝔺_g`. -/
def connOneSubmodule (g : G) : Submodule R L :=
  ⨆ g' ∈ connClass (support 𝔏) g, bracketSubmodule ℒ (𝔏 g') (𝔏 g'⁻¹)

theorem connOneSubmodule_def (g : G) :
    connOneSubmodule ℒ 𝔏 g =
      ⨆ g' ∈ connClass (support 𝔏) g, bracketSubmodule ℒ (𝔏 g') (𝔏 g'⁻¹) := rfl

/-- The non-identity part `V_{𝔺_g} = ∑_{g' ∈ 𝔺_g} 𝔏 g'` associated to `𝔺_g`. -/
def connSupportSubmodule (g : G) : Submodule R L :=
  ⨆ g' ∈ connClass (support 𝔏) g, 𝔏 g'

theorem connSupportSubmodule_def (g : G) :
    connSupportSubmodule 𝔏 g = ⨆ g' ∈ connClass (support 𝔏) g, 𝔏 g' := rfl

/-- The graded ideal `𝔏_{𝔺_g} = 𝔏_{𝔺_g, 1} ⊔ V_{𝔺_g}` associated to `𝔺_g`. -/
def connIdeal (g : G) : Submodule R L :=
  connOneSubmodule ℒ 𝔏 g ⊔ connSupportSubmodule 𝔏 g

theorem connIdeal_def (g : G) :
    connIdeal ℒ 𝔏 g = connOneSubmodule ℒ 𝔏 g ⊔ connSupportSubmodule 𝔏 g := rfl

/-- `connOneSubmodule ℒ 𝔏 g` is contained in `𝔏 1`. -/
theorem connOneSubmodule_le_one [IsGroupGraded ℒ 𝔏] (g : G) :
    connOneSubmodule ℒ 𝔏 g ≤ 𝔏 1 := by
  refine iSup₂_le fun g' _ ↦ ?_
  simpa only [mul_inv_cancel] using bracketSubmodule_grading_le ℒ 𝔏 g' g'⁻¹

/-- `connOneSubmodule ℒ 𝔏 g` is contained in `supportOneSubmodule ℒ 𝔏`. -/
theorem connOneSubmodule_le_supportOneSubmodule (g : G) :
    connOneSubmodule ℒ 𝔏 g ≤ supportOneSubmodule ℒ 𝔏 :=
  iSup₂_le fun g' hg' ↦ le_iSup₂_of_le g' hg'.2.1 le_rfl

/-- `connOneSubmodule ℒ 𝔏 g` is a `ZMod 2`-graded submodule. -/
theorem isGradedSubmodule_connOneSubmodule [IsGroupGraded ℒ 𝔏] (g : G) :
    Superalgebra.IsGradedSubmodule ℒ (connOneSubmodule ℒ 𝔏 g) := by
  intro i
  change connOneSubmodule ℒ 𝔏 g ≤ (connOneSubmodule ℒ 𝔏 g).comap (proj ℒ i)
  refine iSup₂_le fun g' hg' x hx ↦ ?_
  change proj ℒ i x ∈ connOneSubmodule ℒ 𝔏 g
  exact Submodule.mem_iSup_of_mem g' <| Submodule.mem_iSup_of_mem hg' <|
    isGradedSubmodule_bracketSubmodule ℒ (IsGroupGraded.graded_piece g')
      (IsGroupGraded.graded_piece g'⁻¹) i x hx

/-- `connSupportSubmodule 𝔏 g` is a `ZMod 2`-graded submodule. -/
theorem isGradedSubmodule_connSupportSubmodule [IsGroupGraded ℒ 𝔏] (g : G) :
    Superalgebra.IsGradedSubmodule ℒ (connSupportSubmodule 𝔏 g) := by
  intro i
  change connSupportSubmodule 𝔏 g ≤ (connSupportSubmodule 𝔏 g).comap (proj ℒ i)
  refine iSup₂_le fun g' hg' x hx ↦ ?_
  change proj ℒ i x ∈ connSupportSubmodule 𝔏 g
  exact Submodule.mem_iSup_of_mem g' <| Submodule.mem_iSup_of_mem hg' <|
    IsGroupGraded.graded_piece g' i x hx

/-- `connIdeal ℒ 𝔏 g` is a `ZMod 2`-graded submodule. -/
theorem isGradedSubmodule_connIdeal [IsGroupGraded ℒ 𝔏] (g : G) :
    Superalgebra.IsGradedSubmodule ℒ (connIdeal ℒ 𝔏 g) := by
  intro i x hx
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  rw [map_add]
  exact Submodule.add_mem_sup
    (isGradedSubmodule_connOneSubmodule ℒ 𝔏 g i a ha)
    (isGradedSubmodule_connSupportSubmodule ℒ 𝔏 g i b hb)

/-- Parity-even and parity-odd decomposition of `connOneSubmodule ℒ 𝔏 g` (`\label{suma16}`). -/
theorem connOneSubmodule_eq_even_sup_odd [IsGroupGraded ℒ 𝔏] (g : G) :
    connOneSubmodule ℒ 𝔏 g =
      (⨆ g' ∈ connClass (support 𝔏) g,
        bracketSubmodule ℒ (𝔏 g' ⊓ ℒ 0) (𝔏 g'⁻¹ ⊓ ℒ 0) ⊔
          bracketSubmodule ℒ (𝔏 g' ⊓ ℒ 1) (𝔏 g'⁻¹ ⊓ ℒ 1)) ⊔
      (⨆ g' ∈ connClass (support 𝔏) g,
        bracketSubmodule ℒ (𝔏 g' ⊓ ℒ 0) (𝔏 g'⁻¹ ⊓ ℒ 1) ⊔
          bracketSubmodule ℒ (𝔏 g' ⊓ ℒ 1) (𝔏 g'⁻¹ ⊓ ℒ 0)) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun g' hg' ↦ ?_
    have hpiece0 : 𝔏 g' = (𝔏 g' ⊓ ℒ 0) ⊔ (𝔏 g' ⊓ ℒ 1) :=
      (IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g').symm
    have hpiece1 : 𝔏 g'⁻¹ = (𝔏 g'⁻¹ ⊓ ℒ 0) ⊔ (𝔏 g'⁻¹ ⊓ ℒ 1) :=
      (IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g'⁻¹).symm
    rw [hpiece0, hpiece1, bracketSubmodule_sup_left, bracketSubmodule_sup_right,
      bracketSubmodule_sup_right]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · exact le_sup_of_le_left (le_iSup₂_of_le g' hg' le_sup_left)
    · exact le_sup_of_le_right (le_iSup₂_of_le g' hg' le_sup_left)
    · exact le_sup_of_le_right (le_iSup₂_of_le g' hg' le_sup_right)
    · exact le_sup_of_le_left (le_iSup₂_of_le g' hg' le_sup_right)
  · refine sup_le (iSup₂_le fun g' hg' ↦ sup_le ?_ ?_) (iSup₂_le fun g' hg' ↦ sup_le ?_ ?_)
    · exact le_iSup₂_of_le g' hg' (bracketSubmodule_mono ℒ inf_le_left inf_le_left)
    · exact le_iSup₂_of_le g' hg' (bracketSubmodule_mono ℒ inf_le_left inf_le_left)
    · exact le_iSup₂_of_le g' hg' (bracketSubmodule_mono ℒ inf_le_left inf_le_left)
    · exact le_iSup₂_of_le g' hg' (bracketSubmodule_mono ℒ inf_le_left inf_le_left)

/-- The even and odd summands in `\label{suma16}` are disjoint. -/
theorem disjoint_connOneSubmodule_even_odd [IsGroupGraded ℒ 𝔏] (g : G) :
    Disjoint
      (⨆ g' ∈ connClass (support 𝔏) g,
        bracketSubmodule ℒ (𝔏 g' ⊓ ℒ 0) (𝔏 g'⁻¹ ⊓ ℒ 0) ⊔
          bracketSubmodule ℒ (𝔏 g' ⊓ ℒ 1) (𝔏 g'⁻¹ ⊓ ℒ 1))
      (⨆ g' ∈ connClass (support 𝔏) g,
        bracketSubmodule ℒ (𝔏 g' ⊓ ℒ 0) (𝔏 g'⁻¹ ⊓ ℒ 1) ⊔
          bracketSubmodule ℒ (𝔏 g' ⊓ ℒ 1) (𝔏 g'⁻¹ ⊓ ℒ 0)) := by
  refine (Superalgebra.isCompl ℒ).disjoint.mono ?_ ?_
  · refine iSup₂_le fun g' _ ↦ sup_le ?_ ?_
    · exact (bracketSubmodule_piece_le ℒ 𝔏 g' g'⁻¹ 0 0).trans inf_le_right
    · exact (bracketSubmodule_piece_le ℒ 𝔏 g' g'⁻¹ 1 1).trans inf_le_right
  · refine iSup₂_le fun g' _ ↦ sup_le ?_ ?_
    · exact (bracketSubmodule_piece_le ℒ 𝔏 g' g'⁻¹ 0 1).trans inf_le_right
    · exact (bracketSubmodule_piece_le ℒ 𝔏 g' g'⁻¹ 1 0).trans inf_le_right

private lemma decompose_eq_zero_on_connSupport [DecidableEq G] [DirectSum.Decomposition 𝔏]
    {g k : G} (hk : k ∉ connClass (support 𝔏) g) {y : L} (hy : y ∈ connSupportSubmodule 𝔏 g) :
    (DirectSum.decompose 𝔏 y k : L) = 0 := by
  let kerK : Submodule R L :=
    { carrier := {z : L | (DirectSum.decompose 𝔏 z k : L) = 0}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by simp_all [DirectSum.decompose_add]
      smul_mem' := fun r x hx ↦ by
        change (DirectSum.decompose 𝔏 (r • x) k : L) = 0
        rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul, hx, smul_zero] }
  have hle : connSupportSubmodule 𝔏 g ≤ kerK := by
    refine iSup₂_le fun g' hg' z hz ↦ ?_
    have hne : g' ≠ k := fun heq ↦ hk (heq ▸ hg')
    exact DirectSum.decompose_of_mem_ne 𝔏 hz hne
  exact hle hy

/-- `connOneSubmodule ℒ 𝔏 g` and `connSupportSubmodule 𝔏 g` are disjoint when `𝔏` is an internal
direct sum. -/
theorem disjoint_connOneSubmodule_connSupportSubmodule [DecidableEq G] [DirectSum.Decomposition 𝔏]
    [IsGroupGraded ℒ 𝔏] (g : G) :
    Disjoint (connOneSubmodule ℒ 𝔏 g) (connSupportSubmodule 𝔏 g) := by
  rw [Submodule.disjoint_def]
  intro x hx1 hxS
  have hxone : x ∈ 𝔏 1 := connOneSubmodule_le_one ℒ 𝔏 g hx1
  have hdec : (DirectSum.decompose 𝔏 x 1 : L) = x :=
    DirectSum.decompose_of_mem_same 𝔏 hxone
  have h1not : (1 : G) ∉ connClass (support 𝔏) g := fun h1 ↦ h1.2.1.1 rfl
  rw [← hdec, decompose_eq_zero_on_connSupport 𝔏 h1not hxS]

/-- `connIdeal ℒ 𝔏 g` is `G`-homogeneous. -/
theorem isHomogeneous_connIdeal [DecidableEq G] [DirectSum.Decomposition 𝔏]
    [IsGroupGraded ℒ 𝔏] (g : G) :
    DirectSum.SetLike.IsHomogeneous 𝔏 (connIdeal ℒ 𝔏 g) := by
  intro k x hx
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  refine Submodule.add_mem_sup ?_ ?_
  · have ha1 : a ∈ 𝔏 1 := connOneSubmodule_le_one ℒ 𝔏 g ha
    by_cases hk1 : k = 1
    · subst hk1
      rw [DirectSum.decompose_of_mem_same 𝔏 ha1]
      exact ha
    · rw [DirectSum.decompose_of_mem_ne 𝔏 ha1 (Ne.symm hk1)]
      exact zero_mem _
  · let homK : Submodule R L :=
      { carrier := {z : L | (DirectSum.decompose 𝔏 z k : L) ∈ connSupportSubmodule 𝔏 g}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by
          simpa [DirectSum.decompose_add] using add_mem ha hb
        smul_mem' := fun r x hx ↦ by
          change (DirectSum.decompose 𝔏 (r • x) k : L) ∈ connSupportSubmodule 𝔏 g
          rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul]
          exact Submodule.smul_mem _ r hx }
    have hle : connSupportSubmodule 𝔏 g ≤ homK := by
      refine iSup₂_le fun g' hg' z hz ↦ ?_
      change (DirectSum.decompose 𝔏 z k : L) ∈ connSupportSubmodule 𝔏 g
      by_cases hgk : g' = k
      · subst hgk
        rw [DirectSum.decompose_of_mem_same 𝔏 hz]
        exact Submodule.mem_iSup_of_mem g' <| Submodule.mem_iSup_of_mem hg' hz
      · rw [DirectSum.decompose_of_mem_ne 𝔏 hz hgk]
        exact zero_mem _
    exact hle hb

/-- Invariance of `connOneSubmodule ℒ 𝔏 g` under brackets with `𝔏 1`. -/
private lemma bracketSubmodule_connOne_one_le [IsGroupGraded ℒ 𝔏] (g : G) :
    bracketSubmodule ℒ (connOneSubmodule ℒ 𝔏 g) (𝔏 1) ≤ connOneSubmodule ℒ 𝔏 g := by
  rw [connOneSubmodule_def, bracketSubmodule_iSup_left]
  refine iSup_le fun g' ↦ ?_
  rw [bracketSubmodule_iSup_left]
  refine iSup_le fun hg' ↦ ?_
  refine (bracketSubmodule_jacobi_right_le ℒ (IsGroupGraded.graded_piece g')
    (IsGroupGraded.graded_piece g'⁻¹) (𝔏 1)).trans (sup_le ?_ ?_)
  · refine le_iSup₂_of_le g' hg' <| bracketSubmodule_mono ℒ le_rfl ?_
    simpa only [mul_one] using bracketSubmodule_grading_le ℒ 𝔏 g'⁻¹ 1
  · have hle : bracketSubmodule ℒ (𝔏 g') (𝔏 1) ≤ 𝔏 g' :=
      (bracketSubmodule_grading_le ℒ 𝔏 g' 1).trans_eq (by rw [mul_one])
    have hbr1 : bracketSubmodule ℒ (𝔏 g'⁻¹) (bracketSubmodule ℒ (𝔏 g') (𝔏 1)) ≤
        bracketSubmodule ℒ (𝔏 g'⁻¹) (𝔏 g') :=
      bracketSubmodule_mono ℒ le_rfl hle
    exact hbr1.trans <| (bracketSubmodule_comm ℒ (IsGroupGraded.graded_piece g'⁻¹)
      (IsGroupGraded.graded_piece g')).le.trans (le_iSup₂_of_le g' hg' le_rfl)

/-- Self-bracket invariance `[𝔏_{𝔺_g}, 𝔏_{𝔺_g}] ≤ 𝔏_{𝔺_g}` (`\label{pro2}` part 1). -/
theorem bracketSubmodule_connIdeal_self_le [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏] (g : G) :
    bracketSubmodule ℒ (connIdeal ℒ 𝔏 g) (connIdeal ℒ 𝔏 g) ≤ connIdeal ℒ 𝔏 g := by
  have hinv : ∀ x ∈ support 𝔏, x⁻¹ ∈ support 𝔏 :=
    fun _ hx ↦ IsSymmetricSupport.inv_mem_support ℒ hx
  have h1V : bracketSubmodule ℒ (connOneSubmodule ℒ 𝔏 g) (connSupportSubmodule 𝔏 g) ≤
      connSupportSubmodule 𝔏 g := by
    rw [connSupportSubmodule_def, bracketSubmodule_iSup_right]
    refine iSup_le fun g' ↦ ?_
    rw [bracketSubmodule_iSup_right]
    refine iSup_le fun hg' ↦ ?_
    refine (bracketSubmodule_mono ℒ (connOneSubmodule_le_one ℒ 𝔏 g) le_rfl).trans ?_
    have hle : bracketSubmodule ℒ (𝔏 1) (𝔏 g') ≤ 𝔏 g' :=
      (bracketSubmodule_grading_le ℒ 𝔏 1 g').trans_eq (by rw [one_mul])
    exact hle.trans (le_iSup₂_of_le g' hg' le_rfl)
  have hV1 : bracketSubmodule ℒ (connSupportSubmodule 𝔏 g) (connOneSubmodule ℒ 𝔏 g) ≤
      connSupportSubmodule 𝔏 g := by
    rw [bracketSubmodule_comm ℒ (isGradedSubmodule_connSupportSubmodule ℒ 𝔏 g)
      (isGradedSubmodule_connOneSubmodule ℒ 𝔏 g)]
    exact h1V
  have hVV : bracketSubmodule ℒ (connSupportSubmodule 𝔏 g) (connSupportSubmodule 𝔏 g) ≤
      connIdeal ℒ 𝔏 g := by
    rw [connSupportSubmodule_def, bracketSubmodule_iSup_left]
    refine iSup_le fun g' ↦ ?_
    rw [bracketSubmodule_iSup_left]
    refine iSup_le fun hg' ↦ ?_
    rw [bracketSubmodule_iSup_right]
    refine iSup_le fun g'' ↦ ?_
    rw [bracketSubmodule_iSup_right]
    refine iSup_le fun hg'' ↦ ?_
    by_cases heq : g'' = g'⁻¹
    · subst heq
      exact le_sup_of_le_left (le_iSup₂_of_le g' hg' le_rfl)
    · by_cases hbot : 𝔏 (g' * g'') = ⊥
      · exact (bracketSubmodule_grading_le ℒ 𝔏 g' g'').trans (by rw [hbot]; exact bot_le)
      · have hne1 : g' * g'' ≠ 1 := fun h1 ↦ heq (eq_inv_of_mul_eq_one_right h1)
        have hmul_sup : g' * g'' ∈ support 𝔏 := ⟨hne1, hbot⟩
        have hmul_conn : g' * g'' ∈ connClass (support 𝔏) g :=
          (connClass_closed hinv hg' hg''.2.1 hmul_sup).2
        exact (bracketSubmodule_grading_le ℒ 𝔏 g' g'').trans
          (le_sup_of_le_right (le_iSup₂_of_le (g' * g'') hmul_conn le_rfl))
  have h11 : bracketSubmodule ℒ (connOneSubmodule ℒ 𝔏 g) (connOneSubmodule ℒ 𝔏 g) ≤
      connOneSubmodule ℒ 𝔏 g :=
    (bracketSubmodule_mono ℒ le_rfl (connOneSubmodule_le_one ℒ 𝔏 g)).trans
      (bracketSubmodule_connOne_one_le ℒ 𝔏 g)
  rw [connIdeal_def, bracketSubmodule_sup_left, bracketSubmodule_sup_right,
    bracketSubmodule_sup_right]
  refine sup_le (sup_le (le_sup_of_le_left h11) (le_sup_of_le_right h1V))
    (sup_le (le_sup_of_le_right hV1) hVV)

/-- Vanishing of `[𝔏_{𝔺_g}, 𝔏_{𝔺_h}] = ⊥` whenever `h ∉ 𝔺_g` (`\label{pro2}` part 2). -/
theorem bracketSubmodule_connIdeal_eq_bot_of_notMem [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏]
    {g h : G} (hnot : h ∉ connClass (support 𝔏) g) :
    bracketSubmodule ℒ (connIdeal ℒ 𝔏 g) (connIdeal ℒ 𝔏 h) = ⊥ := by
  have hinv : ∀ x ∈ support 𝔏, x⁻¹ ∈ support 𝔏 :=
    fun _ hx ↦ IsSymmetricSupport.inv_mem_support ℒ hx
  have hdisj : Disjoint (connClass (support 𝔏) g) (connClass (support 𝔏) h) :=
    disjoint_connClass_of_notMem hinv hnot
  have hVV : bracketSubmodule ℒ (connSupportSubmodule 𝔏 g) (connSupportSubmodule 𝔏 h) = ⊥ := by
    rw [eq_bot_iff, connSupportSubmodule_def, bracketSubmodule_iSup_left]
    refine iSup_le fun g' ↦ ?_
    rw [bracketSubmodule_iSup_left]
    refine iSup_le fun hg' ↦ ?_
    rw [connSupportSubmodule_def, bracketSubmodule_iSup_right]
    refine iSup_le fun h' ↦ ?_
    rw [bracketSubmodule_iSup_right]
    refine iSup_le fun hh' ↦ ?_
    by_cases hbot : 𝔏 (g' * h') = ⊥
    · exact (bracketSubmodule_grading_le ℒ 𝔏 g' h').trans (by rw [hbot])
    · exfalso
      by_cases h1 : g' * h' = 1
      · have heq : h' = g'⁻¹ := eq_inv_of_mul_eq_one_right h1
        have hh'g : h' ∈ connClass (support 𝔏) g := heq ▸ inv_mem_connClass hinv hg'
        exact (Set.disjoint_left.mp hdisj hh'g hh').elim
      · have hmul : g' * h' ∈ support 𝔏 := ⟨h1, hbot⟩
        have hh'g : h' ∈ connClass (support 𝔏) g :=
          (connClass_closed hinv hg' hh'.2.1 hmul).1
        exact (Set.disjoint_left.mp hdisj hh'g hh').elim
  have h1V : bracketSubmodule ℒ (connOneSubmodule ℒ 𝔏 g) (connSupportSubmodule 𝔏 h) = ⊥ := by
    rw [eq_bot_iff, connOneSubmodule_def, bracketSubmodule_iSup_left]
    refine iSup_le fun g' ↦ ?_
    rw [bracketSubmodule_iSup_left]
    refine iSup_le fun hg' ↦ ?_
    refine (bracketSubmodule_jacobi_right_le ℒ (IsGroupGraded.graded_piece g')
      (IsGroupGraded.graded_piece g'⁻¹) (connSupportSubmodule 𝔏 h)).trans (sup_le ?_ ?_)
    · have hle : bracketSubmodule ℒ (𝔏 g'⁻¹) (connSupportSubmodule 𝔏 h) ≤ ⊥ := by
        rw [← hVV]
        exact bracketSubmodule_mono ℒ
          (le_iSup₂_of_le g'⁻¹ (inv_mem_connClass hinv hg') le_rfl) le_rfl
      rw [le_bot_iff.mp hle, bracketSubmodule_bot_right]
    · have hle : bracketSubmodule ℒ (𝔏 g') (connSupportSubmodule 𝔏 h) ≤ ⊥ := by
        rw [← hVV]
        exact bracketSubmodule_mono ℒ (le_iSup₂_of_le g' hg' le_rfl) le_rfl
      rw [le_bot_iff.mp hle, bracketSubmodule_bot_right]
  have hV1 : bracketSubmodule ℒ (connSupportSubmodule 𝔏 g) (connOneSubmodule ℒ 𝔏 h) = ⊥ := by
    rw [eq_bot_iff, connOneSubmodule_def, bracketSubmodule_iSup_right]
    refine iSup_le fun h' ↦ ?_
    rw [bracketSubmodule_iSup_right]
    refine iSup_le fun hh' ↦ ?_
    refine (bracketSubmodule_jacobi_le ℒ (isGradedSubmodule_connSupportSubmodule ℒ 𝔏 g)
      (IsGroupGraded.graded_piece h') (𝔏 h'⁻¹)).trans (sup_le ?_ ?_)
    · have hle : bracketSubmodule ℒ (connSupportSubmodule 𝔏 g) (𝔏 h') ≤ ⊥ := by
        rw [← hVV]
        exact bracketSubmodule_mono ℒ le_rfl (le_iSup₂_of_le h' hh' le_rfl)
      rw [le_bot_iff.mp hle, bracketSubmodule_bot_left]
    · have hle : bracketSubmodule ℒ (connSupportSubmodule 𝔏 g) (𝔏 h'⁻¹) ≤ ⊥ := by
        rw [← hVV]
        exact bracketSubmodule_mono ℒ le_rfl
          (le_iSup₂_of_le h'⁻¹ (inv_mem_connClass hinv hh') le_rfl)
      rw [le_bot_iff.mp hle, bracketSubmodule_bot_right]
  have h11 : bracketSubmodule ℒ (connOneSubmodule ℒ 𝔏 g) (connOneSubmodule ℒ 𝔏 h) = ⊥ := by
    rw [eq_bot_iff, connOneSubmodule_def, bracketSubmodule_iSup_left]
    refine iSup_le fun g' ↦ ?_
    rw [bracketSubmodule_iSup_left]
    refine iSup_le fun hg' ↦ ?_
    refine (bracketSubmodule_jacobi_right_le ℒ (IsGroupGraded.graded_piece g')
      (IsGroupGraded.graded_piece g'⁻¹) (connOneSubmodule ℒ 𝔏 h)).trans (sup_le ?_ ?_)
    · have hle : bracketSubmodule ℒ (𝔏 g'⁻¹) (connOneSubmodule ℒ 𝔏 h) ≤ ⊥ := by
        rw [← hV1]
        exact bracketSubmodule_mono ℒ
          (le_iSup₂_of_le g'⁻¹ (inv_mem_connClass hinv hg') le_rfl) le_rfl
      rw [le_bot_iff.mp hle, bracketSubmodule_bot_right]
    · have hle : bracketSubmodule ℒ (𝔏 g') (connOneSubmodule ℒ 𝔏 h) ≤ ⊥ := by
        rw [← hV1]
        exact bracketSubmodule_mono ℒ (le_iSup₂_of_le g' hg' le_rfl) le_rfl
      rw [le_bot_iff.mp hle, bracketSubmodule_bot_right]
  simp only [connIdeal_def, bracketSubmodule_sup_left, bracketSubmodule_sup_right,
    h11, h1V, hV1, hVV, sup_idem]

/-- For every `g : G`, `connIdeal ℒ 𝔏 g` is a graded ideal of `(L, ℒ, 𝔏)` (`\label{teo1}`
part 1). -/
theorem isGradedIdeal_connIdeal [DecidableEq G] [DirectSum.Decomposition 𝔏]
    [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏] (g : G) :
    IsGradedIdeal ℒ 𝔏 (connIdeal ℒ 𝔏 g) := by
  refine isGradedIdeal_of_bracketSubmodule_grading_le (ℒ := ℒ) (𝔏 := 𝔏)
    (isHomogeneous_connIdeal ℒ 𝔏 g) (isGradedSubmodule_connIdeal ℒ 𝔏 g) fun k ↦ ?_
  by_cases hk1 : k = 1
  · subst hk1
    rw [connIdeal_def, bracketSubmodule_sup_left]
    refine sup_le ?_ ?_
    · exact le_sup_of_le_left (bracketSubmodule_connOne_one_le ℒ 𝔏 g)
    · rw [connSupportSubmodule_def, bracketSubmodule_iSup_left]
      refine iSup_le fun g' ↦ ?_
      rw [bracketSubmodule_iSup_left]
      refine iSup_le fun hg' ↦ le_sup_of_le_right ?_
      have hle : bracketSubmodule ℒ (𝔏 g') (𝔏 1) ≤ 𝔏 g' :=
        (bracketSubmodule_grading_le ℒ 𝔏 g' 1).trans_eq (by rw [mul_one])
      exact hle.trans (le_iSup₂_of_le g' hg' le_rfl)
  · by_cases hbot : 𝔏 k = ⊥
    · rw [hbot, bracketSubmodule_bot_right]; exact bot_le
    · have hksup : k ∈ support 𝔏 := ⟨hk1, hbot⟩
      by_cases hmem : k ∈ connClass (support 𝔏) g
      · have hk_le : 𝔏 k ≤ connIdeal ℒ 𝔏 g :=
          le_sup_of_le_right (le_iSup₂_of_le k hmem le_rfl)
        exact (bracketSubmodule_mono ℒ le_rfl hk_le).trans
          (bracketSubmodule_connIdeal_self_le ℒ 𝔏 g)
      · have hk_le : 𝔏 k ≤ connIdeal ℒ 𝔏 k :=
          le_sup_of_le_right (le_iSup₂_of_le k (isConnected_refl hksup) le_rfl)
        have hbot_br := bracketSubmodule_connIdeal_eq_bot_of_notMem ℒ 𝔏 hmem
        exact (bracketSubmodule_mono ℒ le_rfl hk_le).trans (by rw [hbot_br]; exact bot_le)

/-- If `(L, ℒ, 𝔏)` is gr-simple with nonempty `G`-support, then any two elements of `Σ_G` are
`Σ_G`-connected and `𝔏 1 = ∑_{g ∈ Σ_G} [𝔏 g, 𝔏 g⁻¹]` (`\label{teo1}` part 2). -/
theorem isConnected_and_one_eq_of_isGrSimple [DecidableEq G] [DirectSum.Decomposition 𝔏]
    [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏] [IsGrSimple ℒ 𝔏]
    (hne : (support 𝔏).Nonempty) :
    (∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g') ∧
      𝔏 1 = supportOneSubmodule ℒ 𝔏 := by
  have htop : ∀ g ∈ support 𝔏, connIdeal ℒ 𝔏 g = ⊤ := fun g hg ↦ by
    have hne_bot : connIdeal ℒ 𝔏 g ≠ ⊥ := by
      intro hbot
      apply hg.2
      rw [eq_bot_iff, ← hbot]
      exact le_sup_of_le_right (le_iSup₂_of_le g (isConnected_refl hg) le_rfl)
    rcases IsGrSimple.eq_bot_or_eq_top (ℒ := ℒ) (𝔏 := 𝔏) (connIdeal ℒ 𝔏 g)
        (isGradedIdeal_connIdeal ℒ 𝔏 g) with hb | ht
    · exact absurd hb hne_bot
    · exact ht
  constructor
  · intro g hg g' hg'
    have hmem : ∀ x ∈ 𝔏 g', x ∈ connIdeal ℒ 𝔏 g := fun x _ ↦ (htop g hg) ▸ trivial
    by_contra hnot
    apply hg'.2
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxc : x ∈ connIdeal ℒ 𝔏 g := hmem x hx
    rcases Submodule.mem_sup.mp hxc with ⟨a, ha, b, hb, hab⟩
    have ha1 : a ∈ 𝔏 1 := connOneSubmodule_le_one ℒ 𝔏 g ha
    have hdec := congrArg (fun z : L ↦ (DirectSum.decompose 𝔏 z g' : L)) hab.symm
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same 𝔏 hx,
      DirectSum.decompose_of_mem_ne 𝔏 ha1 hg'.1.symm, zero_add] at hdec
    exact hdec.trans (decompose_eq_zero_on_connSupport 𝔏 hnot hb)
  · refine le_antisymm ?_ (supportOneSubmodule_le_one ℒ 𝔏)
    rcases hne with ⟨g₀, hg₀⟩
    intro x hx1
    have hxc : x ∈ connIdeal ℒ 𝔏 g₀ := (htop g₀ hg₀) ▸ trivial
    rcases Submodule.mem_sup.mp hxc with ⟨a, ha, b, hb, hab⟩
    have ha1 : a ∈ 𝔏 1 := connOneSubmodule_le_one ℒ 𝔏 g₀ ha
    have h1not : (1 : G) ∉ connClass (support 𝔏) g₀ := fun h1 ↦ h1.2.1.1 rfl
    have hb0 : (DirectSum.decompose 𝔏 b 1 : L) = 0 :=
      decompose_eq_zero_on_connSupport 𝔏 h1not hb
    have hdec := congrArg (fun z : L ↦ (DirectSum.decompose 𝔏 z 1 : L)) hab.symm
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same 𝔏 hx1,
      DirectSum.decompose_of_mem_same 𝔏 ha1, hb0, add_zero] at hdec
    rw [hdec]
    exact connOneSubmodule_le_supportOneSubmodule ℒ 𝔏 g₀ ha

/-- The `connSetoid` on `↥(support 𝔏)` for a symmetric group-graded Lie superalgebra. -/
def supportConnSetoid [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏] :
    Setoid ↥(support 𝔏) :=
  connSetoid (fun _ hx ↦ IsSymmetricSupport.inv_mem_support ℒ hx)

/-- The graded ideal `I_{[g]}` indexed by an equivalence class `[g] ∈ Σ_G / ∼`. -/
def idealOfQuotient [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏]
    (q : Quotient (supportConnSetoid ℒ 𝔏)) : Submodule R L :=
  Quotient.liftOn q (fun g ↦ connIdeal ℒ 𝔏 g.1) fun a b hab ↦ by
    have hinv : ∀ x ∈ support 𝔏, x⁻¹ ∈ support 𝔏 :=
      fun _ hx ↦ IsSymmetricSupport.inv_mem_support ℒ hx
    have hcls : connClass (support 𝔏) a.1 = connClass (support 𝔏) b.1 :=
      (connClass_eq_of_mem hinv hab).symm
    simp only [connIdeal, connOneSubmodule, connSupportSubmodule, hcls]

@[simp, grind =]
theorem idealOfQuotient_mk [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏]
    (g : ↥(support 𝔏)) :
    idealOfQuotient ℒ 𝔏 (Quotient.mk (supportConnSetoid ℒ 𝔏) g) = connIdeal ℒ 𝔏 g.1 := rfl

theorem isGradedIdeal_idealOfQuotient [DecidableEq G] [DirectSum.Decomposition 𝔏]
    [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏]
    (q : Quotient (supportConnSetoid ℒ 𝔏)) :
    IsGradedIdeal ℒ 𝔏 (idealOfQuotient ℒ 𝔏 q) :=
  Quotient.inductionOn q fun g ↦ isGradedIdeal_connIdeal ℒ 𝔏 g.1

theorem bracketSubmodule_idealOfQuotient_eq_bot [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏]
    {q q' : Quotient (supportConnSetoid ℒ 𝔏)} (hne : q ≠ q') :
    bracketSubmodule ℒ (idealOfQuotient ℒ 𝔏 q) (idealOfQuotient ℒ 𝔏 q') = ⊥ := by
  refine Quotient.inductionOn₂ q q' (fun a b hne' ↦ ?_) hne
  apply bracketSubmodule_connIdeal_eq_bot_of_notMem
  intro hmem
  apply hne'
  exact Quotient.sound hmem

/-- Decomposition of `L` as `U + ∑_{[g] ∈ Σ_G / ∼} I_{[g]}` for any submodule `U` satisfying
`U ⊔ supportOneSubmodule ℒ 𝔏 = 𝔏 1`, with `[I_{[g]}, I_{[g']}] = 0` for `[g] ≠ [g']`
(`\label{teo2}`). -/
theorem top_eq_complement_sup_iSup_idealOfQuotient [DecidableEq G] [DirectSum.Decomposition 𝔏]
    [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏] {U : Submodule R L}
    (hU : U ⊔ supportOneSubmodule ℒ 𝔏 = 𝔏 1) :
    U ⊔ (⨆ q : Quotient (supportConnSetoid ℒ 𝔏), idealOfQuotient ℒ 𝔏 q) = ⊤ ∧
      (∀ q : Quotient (supportConnSetoid ℒ 𝔏), IsGradedIdeal ℒ 𝔏 (idealOfQuotient ℒ 𝔏 q)) ∧
      (∀ q q' : Quotient (supportConnSetoid ℒ 𝔏), q ≠ q' →
        bracketSubmodule ℒ (idealOfQuotient ℒ 𝔏 q) (idealOfQuotient ℒ 𝔏 q') = ⊥) := by
  refine ⟨?_, fun q ↦ isGradedIdeal_idealOfQuotient ℒ 𝔏 q,
    fun _ _ hne ↦ bracketSubmodule_idealOfQuotient_eq_bot ℒ 𝔏 hne⟩
  rw [eq_top_iff,
    ← DirectSum.IsInternal.submodule_iSup_eq_top (DirectSum.Decomposition.isInternal 𝔏)]
  refine iSup_le fun g ↦ ?_
  by_cases hg1 : g = 1
  · subst hg1
    rw [← hU]
    refine sup_le le_sup_left ?_
    refine iSup₂_le fun g' hg' ↦ ?_
    refine le_sup_of_le_right ?_
    refine le_iSup_of_le (Quotient.mk (supportConnSetoid ℒ 𝔏) ⟨g', hg'⟩) ?_
    rw [idealOfQuotient_mk]
    exact le_sup_of_le_left (le_iSup₂_of_le g' (isConnected_refl hg') le_rfl)
  · by_cases hbot : 𝔏 g = ⊥
    · rw [hbot]; exact bot_le
    · have hgsup : g ∈ support 𝔏 := ⟨hg1, hbot⟩
      refine le_sup_of_le_right <|
        le_iSup_of_le (Quotient.mk (supportConnSetoid ℒ 𝔏) ⟨g, hgsup⟩) ?_
      rw [idealOfQuotient_mk]
      exact le_sup_of_le_right (le_iSup₂_of_le g (isConnected_refl hgsup) le_rfl)

/-- When `centerSubmodule ℒ = ⊥` and `𝔏 1 = ∑_{g ∈ Σ_G} [𝔏 g, 𝔏 g⁻¹]`, `L` is the internal direct
sum `⨁_{[g] ∈ Σ_G / ∼} I_{[g]}` of the graded ideals `I_{[g]}` (`\label{co1}`). -/
theorem isInternal_idealOfQuotient_of_center_eq_bot [DecidableEq G] [DirectSum.Decomposition 𝔏]
    [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏]
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏) :
    iSupIndep (idealOfQuotient ℒ 𝔏) ∧
      (⨆ q : Quotient (supportConnSetoid ℒ 𝔏), idealOfQuotient ℒ 𝔏 q) = ⊤ ∧
      (∀ q : Quotient (supportConnSetoid ℒ 𝔏), IsGradedIdeal ℒ 𝔏 (idealOfQuotient ℒ 𝔏 q)) ∧
      (∀ q q' : Quotient (supportConnSetoid ℒ 𝔏), q ≠ q' →
        bracketSubmodule ℒ (idealOfQuotient ℒ 𝔏 q) (idealOfQuotient ℒ 𝔏 q') = ⊥) := by
  have hteo := top_eq_complement_sup_iSup_idealOfQuotient ℒ 𝔏 (U := ⊥)
    (by rw [bot_sup_eq, hone])
  have hsup : (⨆ q : Quotient (supportConnSetoid ℒ 𝔏), idealOfQuotient ℒ 𝔏 q) = ⊤ := by
    simpa only [bot_sup_eq] using hteo.1
  have hindep : iSupIndep (idealOfQuotient ℒ 𝔏) := by
    rw [iSupIndep_def]
    intro q
    rw [Submodule.disjoint_def]
    intro x hxq hxrest
    have hxZ : x ∈ LieSuperalgebra.centerSubmodule ℒ := by
      rw [LieSuperalgebra.mem_centerSubmodule_iff]
      intro y
      have hright : (⨆ q', idealOfQuotient ℒ 𝔏 q') ≤
          LinearMap.ker (LieSuperalgebra.bracket ℒ x) := by
        refine iSup_le fun q' z hz ↦ ?_
        change LieSuperalgebra.bracket ℒ x z = 0
        by_cases hqq : q' = q
        · subst hqq
          have hleft : (⨆ q'' ≠ q', idealOfQuotient ℒ 𝔏 q'') ≤
              LinearMap.ker ((LieSuperalgebra.bracket ℒ).flip z) := by
            refine iSup₂_le fun q'' hne u hu ↦ ?_
            change LieSuperalgebra.bracket ℒ u z = 0
            exact (Submodule.mem_bot R).mp <|
              (hteo.2.2 q'' q' hne) ▸ bracket_mem_bracketSubmodule ℒ hu hz
          exact hleft hxrest
        · exact (Submodule.mem_bot R).mp <|
            (hteo.2.2 q q' (Ne.symm hqq)) ▸ bracket_mem_bracketSubmodule ℒ hxq hz
      exact hright (hsup ▸ trivial)
    exact (Submodule.mem_bot R).mp (hZ ▸ hxZ)
  exact ⟨hindep, hsup, hteo.2.1, hteo.2.2⟩

end ConnectedIdeals

section FieldComplement

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G] [DecidableEq G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [DirectSum.Decomposition 𝔏]

/-- Vector-space version of `\label{teo2}` over a field `K`: existence of a complementary subspace
`U` of `supportOneSubmodule ℒ 𝔏` inside `𝔏 1` yielding `L = U + ∑_{[g]} I_{[g]}`. -/
theorem exists_complement_sup_iSup_idealOfQuotient
    [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏] :
    ∃ U : Submodule K L, U ≤ 𝔏 1 ∧
      Disjoint U (supportOneSubmodule ℒ 𝔏) ∧
      U ⊔ supportOneSubmodule ℒ 𝔏 = 𝔏 1 ∧
      U ⊔ (⨆ q : Quotient (supportConnSetoid ℒ 𝔏), idealOfQuotient ℒ 𝔏 q) = ⊤ := by
  obtain ⟨U₀, hU₀⟩ := exists_isCompl ((supportOneSubmodule ℒ 𝔏).comap (𝔏 1).subtype)
  have hsup1 : U₀.map (𝔏 1).subtype ⊔ supportOneSubmodule ℒ 𝔏 = 𝔏 1 := by
    refine le_antisymm (sup_le (Submodule.map_subtype_le _ _) (supportOneSubmodule_le_one ℒ 𝔏)) ?_
    intro x hx1
    have hmem : (⟨x, hx1⟩ : ↥(𝔏 1)) ∈
        (supportOneSubmodule ℒ 𝔏).comap (𝔏 1).subtype ⊔ U₀ := hU₀.sup_eq_top ▸ trivial
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
    have hsum : (a : L) + (b : L) = x := congrArg Subtype.val hab
    rw [← hsum, add_comm]
    exact Submodule.add_mem_sup (Submodule.mem_map.mpr ⟨b, hb, rfl⟩) ha
  refine ⟨U₀.map (𝔏 1).subtype, Submodule.map_subtype_le _ _, ?_, hsup1,
    (top_eq_complement_sup_iSup_idealOfQuotient ℒ 𝔏 hsup1).1⟩
  rw [Submodule.disjoint_def]
  intro x hxU hxS
  rcases Submodule.mem_map.mp hxU with ⟨⟨y, hy1⟩, hyU₀, rfl⟩
  have hy0 : (⟨y, hy1⟩ : ↥(𝔏 1)) ∈
      (supportOneSubmodule ℒ 𝔏).comap (𝔏 1).subtype ⊓ U₀ := ⟨hxS, hyU₀⟩
  rw [hU₀.inf_eq_bot] at hy0
  exact congrArg Subtype.val ((Submodule.mem_bot K).mp hy0)

end FieldComplement

end Papers.arxiv_2403_08494
