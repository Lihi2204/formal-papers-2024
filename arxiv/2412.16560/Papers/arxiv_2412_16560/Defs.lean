module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Schnoebelen, Isa Vialard, "On the
   piecewise complexity of words", arXiv:2412.16560, https://arxiv.org/abs/2412.16560. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.Congruences.Basic
public import Mathlib.Computability.Language
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Sublists

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise Complexity of Words: Core Definitions

Core definitions and basic API for Philippe Schnoebelen and Isa Vialard,
"On the piecewise complexity of words" (`arXiv:2412.16560`, Sections 2–4).

## Main definitions

* `SimonEquiv`: Simon's congruence `u ~_k v` of order `k` (same subwords of length `≤ k`).
* `SimonSubword`: the subword-ordered refinement `u ≲_k v` (`u ~_k v ∧ u.Sublist v`).
* `IsDistinguisher`: a word separating `u` and `v` under the subword ordering.
* `subwordDist`: the subword similarity `δ(u, v) : ENat`.
* `rightDist`, `leftDist`: the side distances `r(u, t)` and `ℓ(t, u)` in `ENat`.
* `rightDistLetter`, `leftDistLetter`: finite-valued side distances `r(u, a)` and `ℓ(a, u)` in `ℕ`.
* `langPiecewiseComplexity`: the piecewise complexity `h(L) : ENat` of a language.
* `piecewiseComplexity`: the piecewise complexity `h(u) : ℕ` of a word.
* `IsReduced`: Simon's `m`-reduced words.
* `minimalityIndex`: the piecewise minimality index `ρ(u) : ℕ`.
* `IsShuffle`: interleaving / shuffle of two words `w ∈ u ⧢ v`.
* `rVector`, `lVector`, `rTable`, `lTable`: side-distance vectors and tables.

## Main results

* Congruence, monotonicity, mirror-symmetry (`reverse`), and finite-index properties of
  `SimonEquiv`.
* Characterization of `subwordDist` via shortest distinguishers (`eq-delta-distinguisher` and
  `eq-delta-distinguisher-2`).
* Basic boundary values for `piecewiseComplexity` and `minimalityIndex`.
-/

public section

namespace Papers.arxiv_2412_16560

universe u

section SimonCongruence

variable {A : Type u}

/-- Simon's congruence of order `k`: two words have the same subwords of length at most `k`. -/
def SimonEquiv (k : ℕ) (u v : List A) : Prop :=
  ∀ s : List A, s.length ≤ k → (s.Sublist u ↔ s.Sublist v)

/-- The subword-ordered refinement `u ≲_k v` of Simon's congruence (`u ~_k v ∧ u.Sublist v`). -/
def SimonSubword (k : ℕ) (u v : List A) : Prop :=
  SimonEquiv k u v ∧ u.Sublist v

/-- A word `s` is a distinguisher (separator) of `u` and `v` if it is a subword of exactly one
of them. -/
def IsDistinguisher (s u v : List A) : Prop :=
  (s.Sublist u ∧ ¬ s.Sublist v) ∨ (¬ s.Sublist u ∧ s.Sublist v)

/-- Unfolding lemma for `SimonEquiv`. -/
theorem simonEquiv_iff {k : ℕ} {u v : List A} :
    SimonEquiv k u v ↔ ∀ s : List A, s.length ≤ k → (s.Sublist u ↔ s.Sublist v) :=
  Iff.rfl

/-- Constructor for `SimonEquiv`. -/
theorem SimonEquiv.mk {k : ℕ} {u v : List A}
    (h : ∀ s : List A, s.length ≤ k → (s.Sublist u ↔ s.Sublist v)) : SimonEquiv k u v := h

/-- Elimination for `SimonEquiv`. -/
theorem SimonEquiv.sublist_iff {k : ℕ} {u v : List A} (h : SimonEquiv k u v)
    {s : List A} (hs : s.length ≤ k) : s.Sublist u ↔ s.Sublist v := h s hs

/-- Unfolding lemma for `SimonSubword`. -/
theorem simonSubword_iff {k : ℕ} {u v : List A} :
    SimonSubword k u v ↔ SimonEquiv k u v ∧ u.Sublist v :=
  Iff.rfl

/-- Constructor for `SimonSubword`. -/
theorem SimonSubword.mk {k : ℕ} {u v : List A} (h1 : SimonEquiv k u v) (h2 : u.Sublist v) :
    SimonSubword k u v := ⟨h1, h2⟩

/-- Equivalence projection of `SimonSubword`. -/
theorem SimonSubword.equiv {k : ℕ} {u v : List A} (h : SimonSubword k u v) : SimonEquiv k u v :=
  h.1

/-- Sublist projection of `SimonSubword`. -/
theorem SimonSubword.sublist {k : ℕ} {u v : List A} (h : SimonSubword k u v) : u.Sublist v :=
  h.2

/-- Unfolding lemma for `IsDistinguisher`. -/
theorem isDistinguisher_iff {s u v : List A} :
    IsDistinguisher s u v ↔ (s.Sublist u ∧ ¬ s.Sublist v) ∨ (¬ s.Sublist u ∧ s.Sublist v) :=
  Iff.rfl

/-- Left constructor for `IsDistinguisher`. -/
theorem IsDistinguisher.of_left {s u v : List A} (h1 : s.Sublist u) (h2 : ¬ s.Sublist v) :
    IsDistinguisher s u v := Or.inl ⟨h1, h2⟩

/-- Right constructor for `IsDistinguisher`. -/
theorem IsDistinguisher.of_right {s u v : List A} (h1 : ¬ s.Sublist u) (h2 : s.Sublist v) :
    IsDistinguisher s u v := Or.inr ⟨h1, h2⟩

/-- `IsDistinguisher` expressed as negation of `↔`. -/
theorem isDistinguisher_iff_not_iff {s u v : List A} :
    IsDistinguisher s u v ↔ ¬ (s.Sublist u ↔ s.Sublist v) := by
  simp only [IsDistinguisher]
  tauto

/-- `IsDistinguisher` is symmetric in `u` and `v`. -/
theorem IsDistinguisher.symm {s u v : List A} (h : IsDistinguisher s u v) :
    IsDistinguisher s v u := by
  simp only [IsDistinguisher] at h ⊢
  tauto

/-- `SimonEquiv k` is reflexive. -/
@[refl]
theorem SimonEquiv.refl (k : ℕ) (u : List A) : SimonEquiv k u u :=
  fun _ _ ↦ Iff.rfl

/-- `SimonEquiv k` is symmetric. -/
@[symm]
theorem SimonEquiv.symm {k : ℕ} {u v : List A} (h : SimonEquiv k u v) : SimonEquiv k v u :=
  fun s hs ↦ (h s hs).symm

/-- `SimonEquiv k` is transitive. -/
@[trans]
theorem SimonEquiv.trans {k : ℕ} {u v w : List A} (h1 : SimonEquiv k u v)
    (h2 : SimonEquiv k v w) : SimonEquiv k u w :=
  fun s hs ↦ (h1 s hs).trans (h2 s hs)

/-- `SimonEquiv k` is an equivalence relation. -/
theorem equivalence_simonEquiv (k : ℕ) : Equivalence (SimonEquiv (A := A) k) :=
  ⟨SimonEquiv.refl k, SimonEquiv.symm, SimonEquiv.trans⟩

/-- Every pair of words is `~_0`-equivalent. -/
@[simp]
theorem simonEquiv_zero (u v : List A) : SimonEquiv 0 u v := by
  intro s hs
  have hnil : s = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hs)
  subst hnil
  simp

/-- Monotonicity of Simon's congruence hierarchy: `k₁ ≤ k₂` implies `~_{k₂} ⊆ ~_{k₁}`. -/
theorem SimonEquiv.mono {k₁ k₂ : ℕ} {u v : List A} (hk : k₁ ≤ k₂) (h : SimonEquiv k₂ u v) :
    SimonEquiv k₁ u v :=
  fun s hs ↦ h s (hs.trans hk)

/-- `SimonEquiv` is invariant under word reversal. -/
theorem simonEquiv_reverse_iff {k : ℕ} {u v : List A} :
    SimonEquiv k u.reverse v.reverse ↔ SimonEquiv k u v := by
  constructor
  · intro h s hs
    have hr := h s.reverse (by simpa using hs)
    simpa [List.reverse_sublist] using hr
  · intro h s hs
    have hr := h s.reverse (by simpa using hs)
    rw [← List.reverse_sublist (l₁ := s), List.reverse_reverse,
      ← List.reverse_sublist (l₁ := s), List.reverse_reverse]
    exact hr

/-- `SimonSubword` is invariant under word reversal. -/
theorem simonSubword_reverse_iff {k : ℕ} {u v : List A} :
    SimonSubword k u.reverse v.reverse ↔ SimonSubword k u v := by
  simp only [SimonSubword, simonEquiv_reverse_iff, List.reverse_sublist]

/-- A subword of a concatenation splits into subwords of the two factors. -/
theorem sublist_append_iff {s u v : List A} :
    s.Sublist (u ++ v) ↔ ∃ s₁ s₂, s₁ ++ s₂ = s ∧ s₁.Sublist u ∧ s₂.Sublist v := by
  constructor
  · intro h
    induction u generalizing s with
    | nil =>
      exact ⟨[], s, rfl, List.nil_sublist _, by simpa using h⟩
    | cons a u ih =>
      cases h with
      | cons _ h' =>
        obtain ⟨s₁, s₂, rfl, h1, h2⟩ := ih h'
        exact ⟨s₁, s₂, rfl, h1.cons a, h2⟩
      | cons_cons _ h' =>
        obtain ⟨s₁, s₂, rfl, h1, h2⟩ := ih h'
        exact ⟨a :: s₁, s₂, rfl, h1.cons_cons a, h2⟩
  · rintro ⟨s₁, s₂, rfl, h1, h2⟩
    exact h1.append h2

/-- Simon's congruence is a monoid congruence with respect to concatenation. -/
theorem SimonEquiv.append {k : ℕ} {u₁ u₂ v₁ v₂ : List A}
    (h1 : SimonEquiv k u₁ v₁) (h2 : SimonEquiv k u₂ v₂) :
    SimonEquiv k (u₁ ++ u₂) (v₁ ++ v₂) := by
  intro s hs
  simp only [sublist_append_iff]
  constructor
  · rintro ⟨s₁, s₂, rfl, hs1, hs2⟩
    have hl1 : s₁.length ≤ k := by simp only [List.length_append] at hs; omega
    have hl2 : s₂.length ≤ k := by simp only [List.length_append] at hs; omega
    exact ⟨s₁, s₂, rfl, (h1 s₁ hl1).mp hs1, (h2 s₂ hl2).mp hs2⟩
  · rintro ⟨s₁, s₂, rfl, hs1, hs2⟩
    have hl1 : s₁.length ≤ k := by simp only [List.length_append] at hs; omega
    have hl2 : s₂.length ≤ k := by simp only [List.length_append] at hs; omega
    exact ⟨s₁, s₂, rfl, (h1 s₁ hl1).mpr hs1, (h2 s₂ hl2).mpr hs2⟩

/-- `SimonSubword` is a precongruence with respect to concatenation. -/
theorem SimonSubword.append {k : ℕ} {u₁ u₂ v₁ v₂ : List A}
    (h1 : SimonSubword k u₁ v₁) (h2 : SimonSubword k u₂ v₂) :
    SimonSubword k (u₁ ++ u₂) (v₁ ++ v₂) :=
  ⟨h1.1.append h2.1, h1.2.append h2.2⟩

/-- `SimonEquiv k` packages as a `Cslib` `Language.Congruence`. -/
@[instance_reducible]
def simonCongruence (k : ℕ) : Language.Congruence A where
  r := SimonEquiv k
  iseqv := equivalence_simonEquiv k
  left_cov := ⟨fun _ _ _ h ↦ (SimonEquiv.refl k _).append h⟩
  right_cov := ⟨fun _ _ _ h ↦ h.append (SimonEquiv.refl k _)⟩

/-- The underlying relation of `simonCongruence k` is `SimonEquiv k`. -/
theorem simonCongruence_r (k : ℕ) (u v : List A) :
    (simonCongruence k).r u v ↔ SimonEquiv k u v :=
  Iff.rfl

/-- Two words that are `~_k`-equivalent for `k ≥ max |u| |v|` are equal. -/
theorem eq_of_simonEquiv_of_length_le {k : ℕ} {u v : List A}
    (h : SimonEquiv k u v) (hu : u.length ≤ k) (hv : v.length ≤ k) : u = v := by
  have huv : u.Sublist v := (h u hu).mp (List.Sublist.refl u)
  have hvu : v.Sublist u := (h v hv).mpr (List.Sublist.refl v)
  exact huv.antisymm hvu

/-- Two words are equal iff they are `~_k`-equivalent for every `k`. -/
theorem eq_iff_forall_simonEquiv {u v : List A} :
    u = v ↔ ∀ k, SimonEquiv k u v := by
  constructor
  · rintro rfl k
    exact SimonEquiv.refl k u
  · intro h
    exact eq_of_simonEquiv_of_length_le (h (max u.length v.length)) (le_max_left _ _)
      (le_max_right _ _)

/-- A word `u` is uniquely determined by `~_{u.length + 1}`. -/
theorem eq_of_simonEquiv_length_succ {u v : List A}
    (h : SimonEquiv (u.length + 1) u v) : u = v := by
  have huv : u.Sublist v := (h u (Nat.le_succ _)).mp (List.Sublist.refl u)
  by_contra hne
  have hlt : u.length < v.length := by
    have hle := huv.length_le
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exact absurd (huv.eq_of_length heq) hne
  have htake : (v.take (u.length + 1)).Sublist v := List.take_sublist _ _
  have hlen : (v.take (u.length + 1)).length ≤ u.length + 1 := List.length_take_le _ _
  have hsub : (v.take (u.length + 1)).Sublist u := (h _ hlen).mpr htake
  have hlen2 := hsub.length_le
  rw [List.length_take, Nat.min_eq_left hlt] at hlen2
  omega

/-- Any two distinct words admit a distinguisher of length at most `min |u| |v| + 1`. -/
theorem exists_distinguisher_of_ne {u v : List A} (hne : u ≠ v) :
    ∃ s : List A, IsDistinguisher s u v ∧ s.length ≤ min u.length v.length + 1 := by
  by_cases hle : u.length ≤ v.length
  · have hnot : ¬ SimonEquiv (u.length + 1) u v := fun h ↦ hne (eq_of_simonEquiv_length_succ h)
    simp only [SimonEquiv, not_forall] at hnot
    obtain ⟨s, hslen, hsiff⟩ := hnot
    exact ⟨s, isDistinguisher_iff_not_iff.mpr hsiff, by omega⟩
  · have hnot : ¬ SimonEquiv (v.length + 1) v u :=
      fun h ↦ hne (eq_of_simonEquiv_length_succ h).symm
    simp only [SimonEquiv, not_forall] at hnot
    obtain ⟨s, hslen, hsiff⟩ := hnot
    exact ⟨s, (isDistinguisher_iff_not_iff.mpr hsiff).symm, by omega⟩

/-- Two words are `~_1`-equivalent iff they have the same alphabet (set of occurring letters). -/
theorem simonEquiv_one_iff {u v : List A} :
    SimonEquiv 1 u v ↔ ∀ a : A, a ∈ u ↔ a ∈ v := by
  constructor
  · intro h a
    have ha := h [a] (by simp)
    simpa [List.singleton_sublist] using ha
  · intro h s hs
    match s with
    | [] => simp
    | [a] => simpa [List.singleton_sublist] using h a
    | a :: b :: t => simp at hs

/-- Over a finite alphabet `A`, Simon's congruence `~_k` has finite index (Section 2). -/
theorem finite_quotient_simonEquiv [Finite A] (k : ℕ) :
    Finite (Quotient (simonCongruence (A := A) k).eq) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let S := { s : List A // s.length ≤ k }
  have : Fintype S := by
    let f : S → Fin (k + 1) × (Fin k → Option A) :=
      fun ⟨s, hs⟩ ↦ (⟨s.length, Nat.lt_succ_of_le hs⟩, fun i ↦ s[i.1]?)
    refine Fintype.ofInjective f ?_
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ h
    have hlen : s₁.length = s₂.length := by
      have h1 := congrArg (fun p ↦ (p.1 : ℕ)) h
      simpa [f] using h1
    apply Subtype.ext
    apply List.ext_getElem hlen
    intro i hi₁ hi₂
    have h2 : s₁[i]? = s₂[i]? := by
      have := congrFun (congrArg Prod.snd h) ⟨i, lt_of_lt_of_le hi₁ hs₁⟩
      simpa [f] using this
    rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at h2
    exact Option.some.inj h2
  let φ : Quotient (simonCongruence (A := A) k).eq → (S → Bool) :=
    Quotient.lift (fun u s ↦ decide (s.1.Sublist u)) (by
      intro u v huv
      funext ⟨s, hs⟩
      exact decide_eq_decide.mpr (huv s hs))
  refine Finite.of_injective φ ?_
  intro x y hxy
  induction x using Quotient.ind with
  | _ u =>
    induction y using Quotient.ind with
    | _ v =>
      apply Quotient.sound
      intro s hs
      have hval := congrFun hxy ⟨s, hs⟩
      simpa [φ] using hval

end SimonCongruence

section SubwordDistance

variable {A : Type u}

/-- Subword similarity ("distance") `δ(u, v) = max {k | u ~_k v} ∈ ℕ ∪ {∞}`
(Eq. `eq-delta-distinguisher`). -/
noncomputable def subwordDist (u v : List A) : ENat :=
  ⨆ (k : ℕ) (_ : SimonEquiv k u v), (k : ENat)

/-- Right side distance `r(u, t) = δ(u, u ++ t)` (Eq. `eq-def-r`). -/
noncomputable def rightDist (u t : List A) : ENat :=
  subwordDist u (u ++ t)

/-- Left side distance `ℓ(t, u) = δ(t ++ u, u)` (Eq. `eq-def-l`). -/
noncomputable def leftDist (t u : List A) : ENat :=
  subwordDist (t ++ u) u

/-- When `u ≠ v`, there exists a natural number `k` such that `¬ SimonEquiv k u v`. -/
private theorem exists_not_simonEquiv_of_ne {u v : List A} (hne : u ≠ v) :
    ∃ k : ℕ, ¬ SimonEquiv k u v := by
  obtain ⟨s, hs, _⟩ := exists_distinguisher_of_ne hne
  exact ⟨s.length, fun h ↦ isDistinguisher_iff_not_iff.mp hs (h s le_rfl)⟩

/-- `subwordDist u v` is `⊤` iff `u = v`. -/
@[simp]
theorem subwordDist_eq_top_iff {u v : List A} :
    subwordDist u v = ⊤ ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨m, hm⟩ := exists_not_simonEquiv_of_ne hne
    have hle : subwordDist u v ≤ (m : ENat) := by
      refine iSup₂_le fun k hk ↦ ?_
      have hkm : k ≤ m := by
        by_contra hgt
        exact hm (hk.mono (by omega))
      exact Nat.cast_le.mpr hkm
    rw [h] at hle
    exact (ENat.natCast_lt_top m).not_ge hle
  · rintro rfl
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    lift c to ℕ using hc.ne_top
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self c))
      (le_iSup₂ (f := fun (k : ℕ) (_ : SimonEquiv k u u) ↦ (k : ENat))
        (c + 1) (SimonEquiv.refl (c + 1) u))

/-- `subwordDist u u = ⊤`. -/
@[simp]
theorem subwordDist_self (u : List A) : subwordDist u u = ⊤ :=
  subwordDist_eq_top_iff.mpr rfl

/-- `subwordDist` is symmetric. -/
theorem subwordDist_comm (u v : List A) : subwordDist u v = subwordDist v u := by
  simp only [subwordDist]
  congr 1
  ext k
  exact iSup_congr_Prop ⟨SimonEquiv.symm, SimonEquiv.symm⟩ fun _ ↦ rfl

/-- `subwordDist` is invariant under reversal. -/
@[simp]
theorem subwordDist_reverse (u v : List A) :
    subwordDist u.reverse v.reverse = subwordDist u v := by
  simp only [subwordDist]
  congr 1
  ext k
  exact iSup_congr_Prop simonEquiv_reverse_iff fun _ ↦ rfl

/-- Mirror identity: `ℓ(t, u) = r(u.reverse, t.reverse)`. -/
theorem leftDist_eq_rightDist_reverse (t u : List A) :
    leftDist t u = rightDist u.reverse t.reverse := by
  rw [leftDist, rightDist, subwordDist_comm, ← subwordDist_reverse]
  simp

/-- Mirror identity: `r(u, t) = ℓ(t.reverse, u.reverse)`. -/
theorem rightDist_eq_leftDist_reverse (u t : List A) :
    rightDist u t = leftDist t.reverse u.reverse := by
  rw [leftDist_eq_rightDist_reverse, List.reverse_reverse, List.reverse_reverse]

/-- Fundamental order characterization: `(k : ENat) ≤ δ(u, v) ↔ u ~_k v`. -/
theorem coe_le_subwordDist_iff {k : ℕ} {u v : List A} :
    (k : ENat) ≤ subwordDist u v ↔ SimonEquiv k u v := by
  constructor
  · intro h
    by_cases heq : u = v
    · subst heq; exact SimonEquiv.refl k u
    · by_contra hnot
      have hle : subwordDist u v ≤ ((k - 1 : ℕ) : ENat) := by
        refine iSup₂_le fun m hm ↦ ?_
        have hlt : m < k := by
          by_contra hge
          exact hnot (hm.mono (Nat.le_of_not_lt hge))
        exact Nat.cast_le.mpr (by omega)
      have hpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hp
        · exact absurd (simonEquiv_zero u v) hnot
        · exact hp
      have htrans := h.trans hle
      have : k ≤ k - 1 := Nat.cast_le.mp htrans
      omega
  · intro h
    exact le_iSup₂ (f := fun (m : ℕ) (_ : SimonEquiv m u v) ↦ (m : ENat)) k h

/-- Equivalent form: `δ(u, v) < k ↔ ¬ u ~_k v`. -/
theorem subwordDist_lt_coe_iff {k : ℕ} {u v : List A} :
    subwordDist u v < (k : ENat) ↔ ¬ SimonEquiv k u v := by
  rw [← not_le, coe_le_subwordDist_iff]

/-- If `s` is a distinguisher of `u` and `v`, then `δ(u, v) < |s|`. -/
theorem subwordDist_lt_length_of_isDistinguisher {s u v : List A}
    (hs : IsDistinguisher s u v) : subwordDist u v < (s.length : ENat) :=
  subwordDist_lt_coe_iff.mpr fun h ↦ isDistinguisher_iff_not_iff.mp hs (h s le_rfl)

/-- If `s` is a distinguisher of `u` and `v`, then `δ(u, v) ≤ |s| - 1`. -/
theorem subwordDist_le_pred_of_isDistinguisher {s u v : List A}
    (hs : IsDistinguisher s u v) : subwordDist u v ≤ ((s.length - 1 : ℕ) : ENat) := by
  have hlt := subwordDist_lt_length_of_isDistinguisher hs
  have hpos : 0 < s.length := by
    by_contra h0
    have hnil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [IsDistinguisher] at hs
  cases hd : subwordDist u v with
  | top => rw [hd] at hlt; exact absurd hlt (not_lt_of_ge le_top)
  | coe n =>
    rw [hd] at hlt
    exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)

/-- Eq. `eq-delta-distinguisher-2`: for `u ≠ v`, `δ(u, v) = (|s| - 1 : ENat)` where `s` is a
shortest distinguisher of `u` and `v`. -/
theorem exists_shortest_distinguisher {u v : List A} (hne : u ≠ v) :
    ∃ s : List A, IsDistinguisher s u v ∧
      (∀ t : List A, IsDistinguisher t u v → s.length ≤ t.length) ∧
      subwordDist u v = ((s.length - 1 : ℕ) : ENat) := by
  classical
  have hex : ∃ n : ℕ, ∃ s : List A, IsDistinguisher s u v ∧ s.length = n := by
    obtain ⟨s, hs, _⟩ := exists_distinguisher_of_ne hne
    exact ⟨s.length, s, hs, rfl⟩
  obtain ⟨s, hs, hslen⟩ := Nat.find_spec hex
  have hmin : ∀ t : List A, IsDistinguisher t u v → s.length ≤ t.length := by
    intro t ht
    rw [hslen]
    exact Nat.find_min' hex ⟨t, ht, rfl⟩
  have hpos : 0 < s.length := by
    by_contra h0
    have hnil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [IsDistinguisher] at hs
  refine ⟨s, hs, hmin, le_antisymm (subwordDist_le_pred_of_isDistinguisher hs) ?_⟩
  rw [coe_le_subwordDist_iff]
  intro t ht
  by_contra hnot
  have htd := isDistinguisher_iff_not_iff.mpr hnot
  have := hmin t htd
  omega

/-- For any distinguisher `s` of `u` and `v` attaining the minimal length,
`δ(u, v) = (|s| - 1 : ENat)`. -/
theorem subwordDist_eq_pred_of_shortest_distinguisher {s u v : List A}
    (hs : IsDistinguisher s u v)
    (hmin : ∀ t : List A, IsDistinguisher t u v → s.length ≤ t.length) :
    subwordDist u v = ((s.length - 1 : ℕ) : ENat) := by
  have hne : u ≠ v := by
    rintro rfl
    simp [IsDistinguisher] at hs
  obtain ⟨s₀, hs₀, hmin₀, hδ⟩ := exists_shortest_distinguisher hne
  have heq : s.length = s₀.length := le_antisymm (hmin s₀ hs₀) (hmin₀ s hs)
  rw [hδ, heq]

/-- `rightDist u [] = ⊤`. -/
@[simp]
theorem rightDist_nil (u : List A) : rightDist u [] = ⊤ := by
  simp [rightDist]

/-- `leftDist [] u = ⊤`. -/
@[simp]
theorem leftDist_nil (u : List A) : leftDist [] u = ⊤ := by
  simp [leftDist]

/-- `rightDist u t` is finite iff `t ≠ []`. -/
theorem rightDist_ne_top_iff {u t : List A} : rightDist u t ≠ ⊤ ↔ t ≠ [] := by
  simp [rightDist, subwordDist_eq_top_iff]

/-- `leftDist t u` is finite iff `t ≠ []`. -/
theorem leftDist_ne_top_iff {t u : List A} : leftDist t u ≠ ⊤ ↔ t ≠ [] := by
  simp [leftDist, subwordDist_eq_top_iff]

/-- Natural-number right side distance `r(u, a)` for a single letter `a`. -/
noncomputable def rightDistLetter (u : List A) (a : A) : ℕ :=
  (rightDist u [a]).toNat

/-- Natural-number left side distance `ℓ(a, u)` for a single letter `a`. -/
noncomputable def leftDistLetter (a : A) (u : List A) : ℕ :=
  (leftDist [a] u).toNat

/-- Cast bridge: `(rightDistLetter u a : ENat) = rightDist u [a]`. -/
@[norm_cast]
theorem coe_rightDistLetter (u : List A) (a : A) :
    (rightDistLetter u a : ENat) = rightDist u [a] :=
  ENat.natCast_toNat (rightDist_ne_top_iff.mpr (List.cons_ne_nil a []))

/-- Cast bridge: `(leftDistLetter a u : ENat) = leftDist [a] u`. -/
@[norm_cast]
theorem coe_leftDistLetter (a : A) (u : List A) :
    (leftDistLetter a u : ENat) = leftDist [a] u :=
  ENat.natCast_toNat (leftDist_ne_top_iff.mpr (List.cons_ne_nil a []))

/-- Mirror identity for single-letter side distances: `ℓ(a, u) = r(u.reverse, a)`. -/
theorem leftDistLetter_eq_rightDistLetter_reverse (a : A) (u : List A) :
    leftDistLetter a u = rightDistLetter u.reverse a := by
  rw [leftDistLetter, rightDistLetter, leftDist_eq_rightDist_reverse, List.reverse_singleton]

/-- Mirror identity for single-letter side distances: `r(u, a) = ℓ(a, u.reverse)`. -/
theorem rightDistLetter_eq_leftDistLetter_reverse (u : List A) (a : A) :
    rightDistLetter u a = leftDistLetter a u.reverse := by
  rw [leftDistLetter_eq_rightDistLetter_reverse, List.reverse_reverse]

/-- `rightDist u t = subwordDist u (u ++ t)`. -/
theorem rightDist_eq_subwordDist (u t : List A) : rightDist u t = subwordDist u (u ++ t) := by rfl

/-- `leftDist t u = subwordDist (t ++ u) u`. -/
theorem leftDist_eq_subwordDist (t u : List A) : leftDist t u = subwordDist (t ++ u) u := by rfl

/-- Upper bound on `r(u, a)` from a distinguisher of `u` and `u ++ [a]`. -/
theorem rightDistLetter_lt_length_of_distinguisher {s u : List A} {a : A}
    (hs : IsDistinguisher s u (u ++ [a])) : rightDistLetter u a < s.length := by
  have hlt := subwordDist_lt_length_of_isDistinguisher hs
  rw [← rightDist_eq_subwordDist, ← coe_rightDistLetter] at hlt
  exact Nat.cast_lt.mp hlt

/-- Upper bound on `ℓ(a, u)` from a distinguisher of `a :: u` and `u`. -/
theorem leftDistLetter_lt_length_of_distinguisher {s u : List A} {a : A}
    (hs : IsDistinguisher s (a :: u) u) : leftDistLetter a u < s.length := by
  have hlt := subwordDist_lt_length_of_isDistinguisher hs
  rw [← List.singleton_append, ← leftDist_eq_subwordDist, ← coe_leftDistLetter] at hlt
  exact Nat.cast_lt.mp hlt

/-- Order characterization of `rightDistLetter`: `k ≤ r(u, a) ↔ u ~_k u ++ [a]`. -/
theorem le_rightDistLetter_iff {k : ℕ} {u : List A} {a : A} :
    k ≤ rightDistLetter u a ↔ SimonEquiv k u (u ++ [a]) := by
  rw [← Nat.cast_le (α := ENat), coe_rightDistLetter, rightDist, coe_le_subwordDist_iff]

/-- Order characterization of `leftDistLetter`: `k ≤ ℓ(a, u) ↔ a :: u ~_k u`. -/
theorem le_leftDistLetter_iff {k : ℕ} {a : A} {u : List A} :
    k ≤ leftDistLetter a u ↔ SimonEquiv k (a :: u) u := by
  rw [← Nat.cast_le (α := ENat), coe_leftDistLetter, leftDist, List.singleton_append,
    coe_le_subwordDist_iff]

/-- For every `u` and `a`, there is a shortest distinguisher `t ++ [a]` of `u` and `u ++ [a]`
with `t.Sublist u`, `¬ (t ++ [a]).Sublist u`, and `t.length = r(u, a)`. -/
theorem exists_rightDistLetter_distinguisher (u : List A) (a : A) :
    ∃ t : List A, t.Sublist u ∧ ¬ (t ++ [a]).Sublist u ∧ t.length = rightDistLetter u a := by
  have hne : u ≠ u ++ [a] := by
    intro h
    have := congrArg List.length h
    simp at this
  obtain ⟨s, hs, _, hδ⟩ := exists_shortest_distinguisher hne
  have hsub : s.Sublist (u ++ [a]) ∧ ¬ s.Sublist u := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (h1.trans (List.sublist_append_left u [a])) h2
    · exact ⟨h2, h1⟩
  have hsne : s ≠ [] := by
    rintro rfl
    exact hsub.2 (List.nil_sublist u)
  rcases List.eq_nil_or_concat s with rfl | ⟨t, b, rfl⟩
  · exact absurd rfl hsne
  rw [List.concat_eq_append] at hsub hδ
  have hba : b = a := by
    by_contra hba
    obtain ⟨s₁, s₂, heq, hs1, hs2⟩ := sublist_append_iff.mp hsub.1
    cases hs2 with
    | cons _ h2' =>
      cases h2'
      rw [List.append_nil] at heq
      exact hsub.2 (heq ▸ hs1)
    | cons_cons _ h2' =>
      cases h2'
      have hlast : (s₁ ++ [a]).getLast (List.append_ne_nil_of_right_ne_nil _ (by simp)) =
          (t ++ [b]).getLast (List.append_ne_nil_of_right_ne_nil _ (by simp)) := by
        simp [heq]
      simp at hlast
      exact hba hlast.symm
  subst hba
  have ht : t.Sublist u := by
    obtain ⟨s₁, s₂, heq, hs1, hs2⟩ := sublist_append_iff.mp hsub.1
    cases hs2 with
    | cons _ h2' =>
      cases h2'
      rw [List.append_nil] at heq
      exact absurd (heq ▸ hs1) hsub.2
    | cons_cons _ h2' =>
      cases h2'
      have hts : s₁ = t := List.append_inj_left' heq rfl
      exact hts ▸ hs1
  have hlen : t.length = rightDistLetter u b := by
    have h1 : (rightDistLetter u b : ENat) = ((t.length : ℕ) : ENat) := by
      rw [coe_rightDistLetter, rightDist, hδ]
      simp
    exact (Nat.cast_inj (R := ENat)).mp h1.symm
  exact ⟨t, ht, hsub.2, hlen⟩

/-- Mirror version: for every `a` and `u`, there is a shortest distinguisher `a :: t` of `a :: u`
and `u` with `t.Sublist u`, `¬ (a :: t).Sublist u`, and `t.length = ℓ(a, u)`. -/
theorem exists_leftDistLetter_distinguisher (a : A) (u : List A) :
    ∃ t : List A, t.Sublist u ∧ ¬ (a :: t).Sublist u ∧ t.length = leftDistLetter a u := by
  obtain ⟨t, ht, hnt, hlen⟩ := exists_rightDistLetter_distinguisher u.reverse a
  refine ⟨t.reverse, ?_, ?_, ?_⟩
  · rw [← List.reverse_sublist, List.reverse_reverse]
    exact ht
  · intro h
    have hr : (a :: t.reverse).reverse.Sublist u.reverse := List.reverse_sublist.mpr h
    simp only [List.reverse_cons, List.reverse_reverse] at hr
    exact hnt hr
  · rw [List.length_reverse, hlen, leftDistLetter_eq_rightDistLetter_reverse]

end SubwordDistance

section PiecewiseComplexity

variable {A : Type u}

/-- A language `L` is `k`-piecewise-testable (`k`-PT) if it is saturated by `~_k`. -/
def IsPiecewiseTestable (k : ℕ) (L : Language A) : Prop :=
  ∀ u v : List A, SimonEquiv k u v → (u ∈ L ↔ v ∈ L)

/-- Characterization of `IsPiecewiseTestable k L`. -/
theorem isPiecewiseTestable_iff {k : ℕ} {L : Language A} :
    IsPiecewiseTestable k L ↔ ∀ u v : List A, SimonEquiv k u v → (u ∈ L ↔ v ∈ L) :=
  Iff.rfl

/-- The piecewise complexity `h(L) ∈ ℕ ∪ {∞}` of a language `L` (Section 3.1). -/
noncomputable def langPiecewiseComplexity (L : Language A) : ENat :=
  ⨅ (k : ℕ) (_ : IsPiecewiseTestable k L), (k : ENat)

/-- Every word `u` is uniquely determined by `~_{u.length + 1}`. -/
private theorem exists_piecewiseComplexity (u : List A) :
    { n : ℕ | ∀ v : List A, SimonEquiv n u v → u = v }.Nonempty :=
  ⟨u.length + 1, fun _ h ↦ eq_of_simonEquiv_length_succ h⟩

/-- The piecewise complexity `h(u) = min {n | ∀ v, u ~_n v → u = v}` of a word `u`
(Section 3.1). -/
noncomputable def piecewiseComplexity (u : List A) : ℕ :=
  sInf { n : ℕ | ∀ v : List A, SimonEquiv n u v → u = v }

/-- Specification of `piecewiseComplexity`: `u` is uniquely determined modulo `~_{h(u)}`. -/
theorem eq_of_simonEquiv_piecewiseComplexity {u v : List A}
    (h : SimonEquiv (piecewiseComplexity u) u v) : u = v :=
  Nat.sInf_mem (exists_piecewiseComplexity u) v h

/-- Order characterization: `h(u) ≤ n ↔ ∀ v, u ~_n v → u = v`. -/
theorem piecewiseComplexity_le_iff {u : List A} {n : ℕ} :
    piecewiseComplexity u ≤ n ↔ ∀ v : List A, SimonEquiv n u v → u = v := by
  constructor
  · intro hle v hv
    exact eq_of_simonEquiv_piecewiseComplexity (hv.mono hle)
  · intro h
    exact Nat.sInf_le h

/-- Strict inequality characterization: `n < h(u) ↔ ∃ v ≠ u, u ~_n v`. -/
theorem lt_piecewiseComplexity_iff {u : List A} {n : ℕ} :
    n < piecewiseComplexity u ↔ ∃ v : List A, u ≠ v ∧ SimonEquiv n u v := by
  rw [← not_le, piecewiseComplexity_le_iff]
  push Not
  exact ⟨fun ⟨v, hv, hne⟩ ↦ ⟨v, hne, hv⟩, fun ⟨v, hne, hv⟩ ↦ ⟨v, hv, hne⟩⟩

/-- For any `v ≠ u`, `δ(u, v) < h(u)`. -/
theorem subwordDist_lt_piecewiseComplexity {u v : List A} (hne : u ≠ v) :
    subwordDist u v < (piecewiseComplexity u : ENat) :=
  subwordDist_lt_coe_iff.mpr fun h ↦ hne (eq_of_simonEquiv_piecewiseComplexity h)

/-- Upper bound `h(u) ≤ |u| + 1`. -/
theorem piecewiseComplexity_le_length_succ (u : List A) :
    piecewiseComplexity u ≤ u.length + 1 :=
  piecewiseComplexity_le_iff.mpr fun _ h ↦ eq_of_simonEquiv_length_succ h

/-- Bridge between language and word piecewise complexity: `h({u}) = (h(u) : ENat)`. -/
theorem langPiecewiseComplexity_singleton (u : List A) :
    langPiecewiseComplexity ({u} : Language A) = (piecewiseComplexity u : ENat) := by
  apply le_antisymm
  · refine iInf₂_le (piecewiseComplexity u) ?_
    intro x y hxy
    exact ⟨fun hx ↦ (eq_of_simonEquiv_piecewiseComplexity (hx ▸ hxy)).symm,
      fun hy ↦ (eq_of_simonEquiv_piecewiseComplexity (hy ▸ hxy.symm)).symm⟩
  · refine le_iInf₂ fun k hk ↦ Nat.cast_le.mpr ?_
    rw [piecewiseComplexity_le_iff]
    intro v hv
    exact ((hk u v hv).mp rfl).symm

/-- Reversal invariance: `h(u.reverse) = h(u)`. -/
@[simp]
theorem piecewiseComplexity_reverse (u : List A) :
    piecewiseComplexity u.reverse = piecewiseComplexity u := by
  apply le_antisymm
  · rw [piecewiseComplexity_le_iff]
    intro v hv
    have hr : SimonEquiv (piecewiseComplexity u) u v.reverse := by
      rw [← simonEquiv_reverse_iff, List.reverse_reverse]
      exact hv
    have := eq_of_simonEquiv_piecewiseComplexity hr
    simp [this]
  · rw [piecewiseComplexity_le_iff]
    intro v hv
    have hr : SimonEquiv (piecewiseComplexity u.reverse) u.reverse v.reverse :=
      simonEquiv_reverse_iff.mpr hv
    exact List.reverse_injective (eq_of_simonEquiv_piecewiseComplexity hr)

/-- For an empty alphabet, `h([]) = 0` (Remark 3.5). -/
theorem piecewiseComplexity_nil_of_isEmpty [IsEmpty A] :
    piecewiseComplexity ([] : List A) = 0 := by
  refine Nat.eq_zero_of_le_zero (piecewiseComplexity_le_iff.mpr ?_)
  intro v _
  cases v with
  | nil => rfl
  | cons a _ => exact IsEmpty.elim ‹IsEmpty A› a

/-- For a non-empty alphabet, `h([]) = 1` (Remark 3.5). -/
@[simp]
theorem piecewiseComplexity_nil [Nonempty A] :
    piecewiseComplexity ([] : List A) = 1 := by
  apply le_antisymm
  · exact piecewiseComplexity_le_length_succ []
  · rw [Nat.one_le_iff_ne_zero]
    intro h0
    obtain ⟨a⟩ := ‹Nonempty A›
    have h := eq_of_simonEquiv_piecewiseComplexity (u := []) (v := [a]) (by rw [h0]; simp)
    cases h

/-- Example (Section 3.1): `h(a^n) = n + 1` for any letter `a`. -/
theorem piecewiseComplexity_replicate (a : A) (n : ℕ) :
    piecewiseComplexity (List.replicate n a) = n + 1 := by
  apply le_antisymm
  · simpa using piecewiseComplexity_le_length_succ (List.replicate n a)
  · rw [← Nat.lt_iff_add_one_le, lt_piecewiseComplexity_iff]
    refine ⟨List.replicate (n + 1) a, ?_, ?_⟩
    · intro h
      have := congrArg List.length h
      simp at this
    · intro s hs
      constructor
      · intro hsub
        exact hsub.trans ((List.replicate_sublist_replicate a).mpr (Nat.le_succ n))
      · intro hsub
        have hall : ∀ b ∈ s, b = a := fun b hb ↦
          List.eq_of_mem_replicate (hsub.subset hb)
        have hrep : s = List.replicate s.length a :=
          List.eq_replicate_iff.mpr ⟨rfl, hall⟩
        rw [hrep, List.replicate_sublist_replicate]
        exact hs

/-- Definition (Section 3.2, after Simon 1972): a word `u` is `m`-reduced if `u ≁_m u'` for all
strict subwords `u'` of `u`. -/
def IsReduced (m : ℕ) (u : List A) : Prop :=
  ∀ u' : List A, u'.Sublist u → u' ≠ u → ¬ SimonEquiv m u u'

/-- Unfolding lemma for `IsReduced`. -/
theorem isReduced_iff {m : ℕ} {u : List A} :
    IsReduced m u ↔ ∀ u' : List A, u'.Sublist u → u' ≠ u → ¬ SimonEquiv m u u' :=
  Iff.rfl

/-- Constructor for `IsReduced`. -/
theorem IsReduced.mk {m : ℕ} {u : List A}
    (h : ∀ u' : List A, u'.Sublist u → u' ≠ u → ¬ SimonEquiv m u u') : IsReduced m u := h

/-- Elimination for `IsReduced`. -/
theorem IsReduced.not_simonEquiv {m : ℕ} {u u' : List A} (h : IsReduced m u)
    (hsub : u'.Sublist u) (hne : u' ≠ u) : ¬ SimonEquiv m u u' := h u' hsub hne

/-- `IsReduced` is monotone in `m`. -/
theorem IsReduced.mono {m₁ m₂ : ℕ} {u : List A} (hm : m₁ ≤ m₂) (h : IsReduced m₁ u) :
    IsReduced m₂ u :=
  fun u' hsub hne heq ↦ h u' hsub hne (heq.mono hm)

/-- Every word `u` is `u.length`-reduced. -/
theorem isReduced_length (u : List A) : IsReduced u.length u := by
  intro u' hsub hne heq
  have hu' : u'.length ≤ u.length := hsub.length_le
  exact hne (eq_of_simonEquiv_of_length_le heq le_rfl hu').symm

/-- Reversal invariance: `u.reverse` is `m`-reduced iff `u` is `m`-reduced. -/
theorem isReduced_reverse_iff {m : ℕ} {u : List A} :
    IsReduced m u.reverse ↔ IsReduced m u := by
  constructor
  · intro h u' hsub hne heq
    exact h u'.reverse (List.reverse_sublist.mpr hsub)
      (fun hrev ↦ hne (List.reverse_injective hrev)) (simonEquiv_reverse_iff.mpr heq)
  · intro h u' hsub hne heq
    refine h u'.reverse ?_ ?_ ?_
    · rw [← List.reverse_sublist, List.reverse_reverse]
      exact hsub
    · intro hrev
      exact hne (by simp [← hrev])
    · rw [← simonEquiv_reverse_iff, List.reverse_reverse]
      exact heq

private theorem exists_isReduced (u : List A) : { m : ℕ | IsReduced m u }.Nonempty :=
  ⟨u.length, isReduced_length u⟩

/-- The piecewise minimality index `ρ(u) = min {m | u is m-reduced}` (Section 3.2). -/
noncomputable def minimalityIndex (u : List A) : ℕ :=
  sInf { m : ℕ | IsReduced m u }

/-- `u` is `ρ(u)`-reduced. -/
theorem isReduced_minimalityIndex (u : List A) : IsReduced (minimalityIndex u) u :=
  Nat.sInf_mem (exists_isReduced u)

/-- Order characterization: `ρ(u) ≤ m ↔ IsReduced m u`. -/
theorem minimalityIndex_le_iff {u : List A} {m : ℕ} :
    minimalityIndex u ≤ m ↔ IsReduced m u :=
  ⟨fun h ↦ (isReduced_minimalityIndex u).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Strict inequality characterization: `m < ρ(u) ↔ ¬ IsReduced m u`. -/
theorem lt_minimalityIndex_iff {u : List A} {m : ℕ} :
    m < minimalityIndex u ↔ ¬ IsReduced m u := by
  rw [← not_le, minimalityIndex_le_iff]

/-- Upper bound `ρ(u) ≤ |u|`. -/
theorem minimalityIndex_le_length (u : List A) : minimalityIndex u ≤ u.length :=
  minimalityIndex_le_iff.mpr (isReduced_length u)

/-- Reversal invariance: `ρ(u.reverse) = ρ(u)`. -/
@[simp]
theorem minimalityIndex_reverse (u : List A) :
    minimalityIndex u.reverse = minimalityIndex u := by
  apply le_antisymm
  · rw [minimalityIndex_le_iff, isReduced_reverse_iff]
    exact isReduced_minimalityIndex u
  · rw [minimalityIndex_le_iff, ← isReduced_reverse_iff]
    exact isReduced_minimalityIndex u.reverse

/-- `ρ([]) = 0` (Section 3.2). -/
@[simp]
theorem minimalityIndex_nil : minimalityIndex ([] : List A) = 0 := by
  refine Nat.eq_zero_of_le_zero (minimalityIndex_le_iff.mpr ?_)
  intro u' hsub hne
  exact absurd (List.sublist_nil.mp hsub) hne

/-- `ρ(a^n) = n` for any letter `a` (Section 3.2). -/
theorem minimalityIndex_replicate (a : A) (n : ℕ) :
    minimalityIndex (List.replicate n a) = n := by
  cases n with
  | zero => simp
  | succ k =>
    apply le_antisymm
    · simpa using minimalityIndex_le_length (List.replicate (k + 1) a)
    · rw [← Nat.lt_iff_add_one_le, lt_minimalityIndex_iff]
      intro hred
      refine hred (List.replicate k a)
        ((List.replicate_sublist_replicate a).mpr (Nat.le_succ k)) ?_ ?_
      · intro h
        have := congrArg List.length h
        simp at this
      · intro s hs
        constructor
        · intro hsub
          have hall : ∀ b ∈ s, b = a := fun b hb ↦ List.eq_of_mem_replicate (hsub.subset hb)
          rw [List.eq_replicate_iff.mpr ⟨rfl, hall⟩, List.replicate_sublist_replicate]
          exact hs
        · intro hsub
          exact hsub.trans ((List.replicate_sublist_replicate a).mpr (Nat.le_succ k))

/-- If `u` is non-empty, then `0 < ρ(u)`. -/
theorem minimalityIndex_pos_of_ne_nil {u : List A} (hu : u ≠ []) :
    0 < minimalityIndex u := by
  rw [lt_minimalityIndex_iff]
  intro hred
  exact hred [] (List.nil_sublist u) hu.symm (simonEquiv_zero u [])

end PiecewiseComplexity

section ShuffleAndTables

variable {A : Type u}

/-- Shuffle (interleaving) relation `IsShuffle u v w`, corresponding to `w ∈ u ⧢ v`
(Section 3.6). -/
inductive IsShuffle : List A → List A → List A → Prop
  | nil : IsShuffle [] [] []
  | cons_left (a : A) {u v w : List A} : IsShuffle u v w → IsShuffle (a :: u) v (a :: w)
  | cons_right (b : A) {u v w : List A} : IsShuffle u v w → IsShuffle u (b :: v) (b :: w)

/-- Shuffling with the empty word on the right yields the word itself. -/
theorem isShuffle_nil_right_iff {u w : List A} : IsShuffle u [] w ↔ w = u := by
  constructor
  · intro h
    generalize hv : ([] : List A) = v at h
    induction h with
    | nil => rfl
    | cons_left a _ ih => simp [ih hv]
    | cons_right _ _ _ => cases hv
  · rintro rfl
    induction w with
    | nil => exact .nil
    | cons a w ih => exact .cons_left a ih

/-- Symmetry of shuffle: `w ∈ u ⧢ v ↔ w ∈ v ⧢ u`. -/
theorem IsShuffle.symm {u v w : List A} (h : IsShuffle u v w) : IsShuffle v u w := by
  induction h with
  | nil => exact .nil
  | cons_left a _ ih => exact .cons_right a ih
  | cons_right b _ ih => exact .cons_left b ih

/-- Shuffling with the empty word on the left yields the word itself. -/
theorem isShuffle_nil_left_iff {v w : List A} : IsShuffle [] v w ↔ w = v :=
  ⟨fun h ↦ isShuffle_nil_right_iff.mp h.symm, fun h ↦ (isShuffle_nil_right_iff.mpr h).symm⟩

/-- Concatenation is a shuffle: `u ++ v ∈ u ⧢ v`. -/
theorem isShuffle_append (u v : List A) : IsShuffle u v (u ++ v) := by
  induction u with
  | nil => exact isShuffle_nil_left_iff.mpr rfl
  | cons a u ih => exact .cons_left a ih

/-- Length of a shuffle: `w ∈ u ⧢ v → |w| = |u| + |v|`. -/
theorem IsShuffle.length_eq {u v w : List A} (h : IsShuffle u v w) :
    w.length = u.length + v.length := by
  induction h with
  | nil => rfl
  | cons_left _ _ ih => simp [ih]; omega
  | cons_right _ _ ih => simp [ih]; omega

/-- Concatenating two shuffles yields a shuffle. -/
theorem IsShuffle.append_shuffles {u₁ u₂ v₁ v₂ w₁ w₂ : List A}
    (h1 : IsShuffle u₁ v₁ w₁) (h2 : IsShuffle u₂ v₂ w₂) :
    IsShuffle (u₁ ++ u₂) (v₁ ++ v₂) (w₁ ++ w₂) := by
  induction h1 with
  | nil => simpa using h2
  | cons_left a _ ih => exact .cons_left a ih
  | cons_right b _ ih => exact .cons_right b ih

/-- Reversal preserves shuffle. -/
theorem IsShuffle.reverse {u v w : List A} (h : IsShuffle u v w) :
    IsShuffle u.reverse v.reverse w.reverse := by
  induction h with
  | nil => exact .nil
  | cons_left a _ ih =>
    simpa using ih.append_shuffles (IsShuffle.cons_left a .nil)
  | cons_right b _ ih =>
    simpa using ih.append_shuffles (IsShuffle.cons_right b .nil)

/-- Letter counts add under shuffle. -/
theorem IsShuffle.count_eq [DecidableEq A] {u v w : List A} (h : IsShuffle u v w) (a : A) :
    w.count a = u.count a + v.count a := by
  induction h with
  | nil => simp
  | cons_left x _ ih => simp [List.count_cons, ih]; omega
  | cons_right y _ ih => simp [List.count_cons, ih]; omega

/-- Characterization of shuffling with a single letter `a`: insertion at some position. -/
theorem isShuffle_singleton_right_iff {u w : List A} {a : A} :
    IsShuffle u [a] w ↔ ∃ u₁ u₂, u = u₁ ++ u₂ ∧ w = u₁ ++ a :: u₂ := by
  constructor
  · intro h
    generalize hv : [a] = v at h
    induction h generalizing a with
    | nil => cases hv
    | cons_left x _ ih =>
      obtain ⟨u₁, u₂, rfl, rfl⟩ := ih hv
      exact ⟨x :: u₁, u₂, rfl, rfl⟩
    | cons_right y h' _ =>
      cases hv
      have heq := isShuffle_nil_right_iff.mp h'
      exact ⟨[], _, rfl, by simp [heq]⟩
  · rintro ⟨u₁, u₂, rfl, rfl⟩
    have h1 : IsShuffle u₁ [] u₁ := isShuffle_nil_right_iff.mpr rfl
    have h2 : IsShuffle u₂ [a] (a :: u₂) :=
      .cons_right a (isShuffle_nil_right_iff.mpr rfl)
    simpa using h1.append_shuffles h2

/-- Splitting a shuffle with `v ++ [a]`: there is an intermediate word `w' ∈ u ⧢ v` with
`w ∈ w' ⧢ [a]` (used in Proposition `prop-h-mono-shuffle`). -/
theorem isShuffle_concat_right {u v w : List A} {a : A}
    (h : IsShuffle u (v ++ [a]) w) :
    ∃ w', IsShuffle u v w' ∧ IsShuffle w' [a] w := by
  have hr := h.reverse
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hr
  generalize hu : u.reverse = ur at hr
  generalize hv : v.reverse = vr at hr
  generalize hw : w.reverse = wr at hr
  have aux : ∀ ur vr wr : List A, IsShuffle ur (a :: vr) wr →
      ∃ w', IsShuffle ur vr w' ∧ IsShuffle w' [a] wr := by
    intro ur vr wr hsh
    generalize hcons : a :: vr = v' at hsh
    induction hsh generalizing vr with
    | nil => cases hcons
    | cons_left x _ ih =>
      obtain ⟨w', h1, h2⟩ := ih vr hcons
      exact ⟨x :: w', .cons_left x h1, .cons_left x h2⟩
    | cons_right y h' _ =>
      cases hcons
      exact ⟨_, h', .cons_right a (isShuffle_nil_right_iff.mpr rfl)⟩
  obtain ⟨wr', h1, h2⟩ := aux ur vr wr hr
  refine ⟨wr'.reverse, ?_, ?_⟩
  · have h1r := h1.reverse
    rw [← hu, ← hv, List.reverse_reverse, List.reverse_reverse] at h1r
    exact h1r
  · have h2r := h2.reverse
    rw [← hw, List.reverse_reverse, List.reverse_singleton] at h2r
    exact h2r

/-- Equivalence between inductive `IsShuffle` and the interleaving factorization characterization
`w = u₁ v₁ ⋯ uₙ vₙ` of Section 3.6. -/
theorem isShuffle_iff_exists_interleaving {u v w : List A} :
    IsShuffle u v w ↔
      ∃ ps : List (List A × List A),
        (ps.map Prod.fst).flatten = u ∧
        (ps.map Prod.snd).flatten = v ∧
        (ps.map fun p ↦ p.1 ++ p.2).flatten = w := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons_left a _ ih =>
      obtain ⟨ps, hu, hv, hw⟩ := ih
      exact ⟨([a], []) :: ps, by simp [hu], by simp [hv], by simp [hw]⟩
    | cons_right b _ ih =>
      obtain ⟨ps, hu, hv, hw⟩ := ih
      exact ⟨([], [b]) :: ps, by simp [hu], by simp [hv], by simp [hw]⟩
  · rintro ⟨ps, rfl, rfl, rfl⟩
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      simpa using (isShuffle_append p.1 p.2).append_shuffles ih

/-- The `r`-table entry `r(u(0, i), a)` for `0 ≤ i ≤ |u|` and `a : A` (Section 4). -/
noncomputable def rTable (u : List A) (i : ℕ) (a : A) : ℕ :=
  rightDistLetter (u.take i) a

/-- The `ℓ`-table entry `ℓ(a, u(i, |u|))` for `0 ≤ i ≤ |u|` and `a : A` (Section 4). -/
noncomputable def lTable (u : List A) (i : ℕ) (a : A) : ℕ :=
  leftDistLetter a (u.drop i)

/-- Formula for `rTable`. -/
theorem rTable_eq (u : List A) (i : ℕ) (a : A) : rTable u i a = rightDistLetter (u.take i) a :=
  by rfl

/-- Formula for `lTable`. -/
theorem lTable_eq (u : List A) (i : ℕ) (a : A) : lTable u i a = leftDistLetter a (u.drop i) :=
  by rfl

/-- The `r`-vector of `u` (Definition `def-r-l-vectors`), 0-indexed:
`(rVector u)[i] = r(u.take i, u[i])`. -/
noncomputable def rVector (u : List A) : List ℕ :=
  List.ofFn fun i : Fin u.length ↦ rightDistLetter (u.take i.1) u[i.1]

/-- The `ℓ`-vector of `u` (Definition `def-r-l-vectors`), 0-indexed:
`(lVector u)[i] = ℓ(u[i], u.drop (i + 1))`. -/
noncomputable def lVector (u : List A) : List ℕ :=
  List.ofFn fun i : Fin u.length ↦ leftDistLetter u[i.1] (u.drop (i.1 + 1))

/-- Length of `rVector u`. -/
@[simp]
theorem length_rVector (u : List A) : (rVector u).length = u.length := by
  simp [rVector]

/-- Length of `lVector u`. -/
@[simp]
theorem length_lVector (u : List A) : (lVector u).length = u.length := by
  simp [lVector]

/-- Indexing into `rVector u`. -/
@[simp]
theorem getElem_rVector (u : List A) (i : ℕ) (hi : i < (rVector u).length) :
    (rVector u)[i] = rightDistLetter (u.take i) (u[i]'(by simpa using hi)) := by
  simp [rVector]

/-- Indexing into `lVector u`. -/
@[simp]
theorem getElem_lVector (u : List A) (i : ℕ) (hi : i < (lVector u).length) :
    (lVector u)[i] = leftDistLetter (u[i]'(by simpa using hi)) (u.drop (i + 1)) := by
  simp [lVector]

/-- Mirror identity: `lVector u = (rVector u.reverse).reverse`. -/
theorem lVector_eq_reverse_rVector_reverse (u : List A) :
    lVector u = (rVector u.reverse).reverse := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  have hi : i < u.length := by simpa using hi₁
  rw [getElem_lVector, List.getElem_reverse, getElem_rVector]
  simp only [length_rVector, List.length_reverse]
  rw [leftDistLetter_eq_rightDistLetter_reverse]
  congr 1
  · rw [List.take_reverse]
    congr 2
    omega
  · rw [List.getElem_reverse]
    congr 1
    omega

end ShuffleAndTables

end Papers.arxiv_2412_16560
