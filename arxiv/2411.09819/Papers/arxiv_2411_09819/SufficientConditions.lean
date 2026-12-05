module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranjal Jain, Shuo Li, "On the Partial Sum
   of Subword-Counting Sequences", arXiv:2411.09819 (v1), https://arxiv.org/abs/2411.09819.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09819.Cycles
public import Papers.arxiv_2411_09819.Eigenvalues
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sufficient Conditions and Single-Run Characterization

This module formalizes Section 6 Part 1 of `arXiv:2411.09819`: the bridge
between `firstOneCountInCycle` and `cycleFirstOnes`, the concatenation family,
the power-of-two characterization of constant words `a^ℓ`, cycle-length upper
bounds on alternating-run words and factor-free words, the long-prefix criterion, and compiling
counterexamples documenting three statement discrepancies in the source preprint.

## Main declarations

- `Papers.arxiv_2411_09819.firstOneCountInCycle_eq_cycleFirstOnes`: equivalence between the
  orbit-permutation count and `cycleFirstOnes`.
- `Papers.arxiv_2411_09819.simple_propertyQ`: Theorem `\label{simple}`.
- `Papers.arxiv_2411_09819.one_run_propertyP`: Theorem `\label{one-run}`.
- `Papers.arxiv_2411_09819.IsFactor`, `Papers.arxiv_2411_09819.oppositeWord`,
  `Papers.arxiv_2411_09819.sameWord`: factor predicate and alternating-run word constructors.
- `Papers.arxiv_2411_09819.opposite_cycleLen_le`,
  `Papers.arxiv_2411_09819.same_cycleLen_le`,
  `Papers.arxiv_2411_09819.cycleLen_le_of_not_isInfix`: `\label{opposite}`, and
  Corollary `\label{upper-bound}`.
- `Papers.arxiv_2411_09819.S_eq_self_iff`,
  `Papers.arxiv_2411_09819.S_eq_self_and_T_eq_false_iff`,
  `Papers.arxiv_2411_09819.T_eq_false_iff`,
  `Papers.arxiv_2411_09819.long_prefix_propertyQ`,
  `Papers.arxiv_2411_09819.long_prefix_unitLast_propertyQ`,
  `Papers.arxiv_2411_09819.long_prefix_propertyP`: Remark and Theorem `\label{long-prefix}`.
- `Papers.arxiv_2411_09819.errata_imp_suff_cond_counterexample`,
  `Papers.arxiv_2411_09819.errata_long_prefix_counterexample`,
  `Papers.arxiv_2411_09819.errata_S_eq_self_remark_counterexample`: compiling counterexamples
  to the unamended source statements of `\label{imp-suff-cond}`, and the
  Remark at lines 1024–1026.

## Source correspondence

Formalizes lines 921–1103 of `subwords-counting.tex` under standard
Lean axioms.

## Formalization Notes

Documents three source statement discrepancies with compiling counterexamples: missing `b = w_1`
in `\label{imp-suff-cond}`, `"w satisfies Property P"` instead of `"a^k \overline{a} w satisfies
Property P"` in `\label{long-prefix}`, and the omitted `r > 1` restriction in `S_b(w)(u) = u` in
the Remark at lines 1024–1026 (repaired via `S_eq_self_iff` and `S_eq_self_and_T_eq_false_iff`).
-/

namespace Papers.arxiv_2411_09819

public section

open Filter

/-! ### Bridge between `firstOneCountInCycle` and `cycleFirstOnes` -/

/-- Equivalence between `firstOneCountInCycle` on `orbit w u` and `cycleFirstOnes`. -/
theorem firstOneCountInCycle_eq_cycleFirstOnes {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : Bool)
    (w u : Fin ℓ → Bool) (u' : orbit w u) :
    firstOneCountInCycle hℓ b w u u' = cycleFirstOnes hℓ b w u'.1 := by
  rw [firstOneCountInCycle_def, cycleFirstOnes_def]
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ ↦ Subtype.ext) ?_
  · rcases Finset.mem_filter.mp hx with ⟨hxcyc, hx0⟩
    rcases mem_permCycle.mp hxcyc with ⟨n, hn⟩
    exact Finset.mem_filter.mpr ⟨mem_sCycle.mpr ⟨n, by rw [← SPermOrbit_pow_apply, hn]⟩, hx0⟩
  · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hycyc, hy0⟩
    rcases mem_sCycle.mp hycyc with ⟨n, hn⟩
    refine ⟨⟨y, sCycle_subset_orbit_of_mem u'.2 hycyc⟩, Finset.mem_filter.mpr
      ⟨mem_permCycle.mpr ⟨n, Subtype.ext (by rw [SPermOrbit_pow_apply, hn])⟩, hy0⟩, rfl⟩

/-! ### General word-splitting and block-action lemmas -/

private lemma list_ofFn_constWord (ℓ : ℕ) (a : Bool) :
    List.ofFn (constWord ℓ a) = List.replicate ℓ a := by
  apply List.ext_getElem (by simp); intro i _ _; simp [constWord_apply]

private lemma list_ofFn_allZero (ℓ : ℕ) :
    List.ofFn (allZero ℓ) = List.replicate ℓ false := by
  apply List.ext_getElem (by simp); intro i _ _; simp [allZero_apply]

private lemma list_ofFn_unitLast {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    List.ofFn (unitLast (ℓ := ℓ)) = List.replicate (ℓ - 1) false ++ [true] := by
  apply List.ext_getElem (by simp; omega); intro i _ h2; by_cases hi : i < ℓ - 1
  · rw [List.getElem_append_left (by simp; omega)]; simp [unitLast_apply, show i + 1 ≠ ℓ by omega]
  · have hieq : i = ℓ - 1 := by
      simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil] at h2; omega
    subst hieq; rw [List.getElem_append_right (by simp)]; simp [unitLast_apply, hℓ]

private lemma list_ofFn_append {m n : ℕ} (f : Fin m → Bool) (g : Fin n → Bool) :
    List.ofFn (Fin.append f g) = List.ofFn f ++ List.ofFn g := by
  apply List.ext_getElem (by simp); intro i h1 _
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]; split_ifs with h
  · rw [show (⟨i, by simp only [List.length_ofFn] at h1; exact h1⟩ : Fin (m + n)) =
      Fin.castAdd n ⟨i, h⟩ from rfl, Fin.append_left]
  · rw [show (⟨i, by simp only [List.length_ofFn] at h1; exact h1⟩ : Fin (m + n)) =
      Fin.natAdd m ⟨i - m, by simp only [List.length_ofFn] at h1; omega⟩ from
        Fin.ext (by simp; omega), Fin.append_right]

private lemma S_iterate_wordXor {ℓ : ℕ} (a : Bool) (w u₁ u₂ : Fin ℓ → Bool) (n : ℕ) :
    (S a w)^[n] (wordXor u₁ u₂) = wordXor ((S a w)^[n] u₁) ((S a w)^[n] u₂) := by
  rw [← SWord_replicate, SWord_wordXor, SWord_replicate, SWord_replicate]

private lemma S_iterate_allZero {ℓ : ℕ} (a : Bool) (w : Fin ℓ → Bool) (n : ℕ) :
    (S a w)^[n] (allZero ℓ) = allZero ℓ := by rw [← SWord_replicate, SWord_allZero]

private lemma S_iterate_comp_cast {m n : ℕ} (h : m = n) (a : Bool) (w u : Fin m → Bool) (t : ℕ) :
    (S a (w ∘ Fin.cast h.symm))^[t] (u ∘ Fin.cast h.symm) = ((S a w)^[t] u) ∘ Fin.cast h.symm := by
  subst h; rfl

private lemma propertyQ_comp_cast {m n : ℕ} (h : m = n) (w u : Fin m → Bool) :
    PropertyQ (w ∘ Fin.cast h.symm) (u ∘ Fin.cast h.symm) ↔ PropertyQ w u := by subst h; rfl

private lemma ofList_eq_of_eq {xs ys : List Bool} (h : xs = ys) (p : Fin xs.length) :
    ofList xs p = ofList ys ⟨p.val, h ▸ p.isLt⟩ := by subst h; rfl

private lemma ofList_cast_eq_of_list_ofFn {xs : List Bool} {n m : ℕ} (hle : m = xs.length)
    (hdim : n = m) {f : Fin n → Bool} (h : xs = List.ofFn f) :
    ofList xs ∘ Fin.cast hle = f ∘ Fin.cast hdim.symm := by
  subst h hdim; ext i; simp [ofList_apply]

private lemma ofList_append_left {xs ys : List Bool} {p : Fin (xs ++ ys).length}
    (h : p.val < xs.length) : ofList (xs ++ ys) p = ofList xs ⟨p.val, h⟩ := by
  simp [ofList_apply, List.getElem_append_left h]

private lemma ofList_append_right {xs ys : List Bool} {p : Fin (xs ++ ys).length}
    (h : xs.length ≤ p.val) : ofList (xs ++ ys) p =
      ofList ys ⟨p.val - xs.length, by have := p.isLt; simp at this; omega⟩ := by
  simp [ofList_apply, List.getElem_append_right h]

/-- `S a w u = u` iff every position `j > 0` where `u j = true` has `w j = !a`. -/
theorem S_eq_self_iff {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    S a w u = u ↔ ∀ j : Fin ℓ, 0 < j.val → u j = true → w j = !a := by
  constructor
  · intro hS j hj huj; have hi : (j.val - 1) + 1 < ℓ := by omega
    have hpt := congr_fun hS ⟨j.val - 1, by omega⟩
    rw [S_apply_lt a w u hi, show (⟨(j.val - 1) + 1, hi⟩ : Fin ℓ) = j from
      Fin.ext (by dsimp; omega), huj, Bool.and_true] at hpt
    cases ha : a <;> cases hw : w j <;> cases hui : u ⟨j.val - 1, by omega⟩ <;> simp_all
  · intro hcond; ext i; rw [S_apply]; split_ifs with hi
    · cases huj : u ⟨i.val + 1, hi⟩
      · simp
      · have := hcond ⟨i.val + 1, hi⟩ (by simp) huj
        cases ha : a <;> cases hw : w ⟨i.val + 1, hi⟩ <;> simp_all
    · rfl

/-- `S a w u = u ∧ T a w u = false` iff every position `j` where `u j = true` has `w j = !a`. -/
theorem S_eq_self_and_T_eq_false_iff {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    (S a w u = u ∧ T a w u = false) ↔ ∀ j : Fin ℓ, u j = true → w j = !a := by
  rw [S_eq_self_iff]; constructor
  · rintro ⟨hS, hT⟩ j huj; by_cases hj0 : 0 < j.val
    · exact hS j hj0 huj
    · rw [show j = ⟨0, j.pos⟩ from Fin.ext (by simp; omega)] at huj ⊢
      rw [T_eq_of_pos j.pos, huj, Bool.and_true] at hT
      cases ha : a <;> cases hw : w ⟨0, j.pos⟩ <;> simp_all
  · intro hcond; refine ⟨fun j _ huj ↦ hcond j huj, ?_⟩; rw [T_def]; split_ifs with hℓ
    · cases hu0 : u ⟨0, hℓ⟩
      · simp
      · have := hcond ⟨0, hℓ⟩ hu0; cases ha : a <;> simp_all
    · rfl

/-- `T a w u = false` iff `a` is not the first letter of `w` or `1` is not the first letter
of `u`. -/
theorem T_eq_false_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Bool) (w u : Fin ℓ → Bool) :
    T a w u = false ↔ w ⟨0, hℓ⟩ ≠ a ∨ u ⟨0, hℓ⟩ ≠ true := by
  rw [T_eq_of_pos hℓ]
  cases ha : a <;> cases hw : w ⟨0, hℓ⟩ <;> cases hu : u ⟨0, hℓ⟩ <;> simp

private lemma append_apply_lt {m n : ℕ} (f : Fin m → Bool) (g : Fin n → Bool)
    (i : Fin (m + n)) (h : i.val < m) : Fin.append f g i = f ⟨i.val, h⟩ :=
  Fin.append_left f g ⟨i.val, h⟩

private lemma append_apply_ge {m n : ℕ} (f : Fin m → Bool) (g : Fin n → Bool)
    (i : Fin (m + n)) (h : m ≤ i.val) : Fin.append f g i = g ⟨i.val - m, by omega⟩ := by
  conv_lhs =>
    rw [show i = Fin.natAdd m ⟨i.val - m, by omega⟩ from Fin.ext (by simp; omega),
      Fin.append_right]

private lemma append_assoc_eq {a b c : ℕ} (f : Fin a → Bool) (g : Fin b → Bool)
    (h : Fin c → Bool) : Fin.append f (Fin.append g h) =
      Fin.append (Fin.append f g) h ∘ Fin.cast (Nat.add_assoc a b c).symm := by
  ext p; simp only [Function.comp_apply]; by_cases hp1 : p.val < a
  · rw [append_apply_lt _ _ _ hp1, append_apply_lt _ _ _ (by simp; omega),
      append_apply_lt _ _ _ (by simp; omega)]; rfl
  · by_cases hp2 : p.val < a + b
    · rw [append_apply_ge _ _ _ (by omega), append_apply_lt _ _ _ (by simp; omega),
        append_apply_lt _ _ _ (by simp; omega), append_apply_ge _ _ _ (by simp; omega)]; rfl
    · rw [append_apply_ge _ _ _ (by omega), append_apply_ge _ _ _ (by simp; omega),
        append_apply_ge _ _ _ (by simp; omega)]; congr 1; ext; simp; omega

private lemma S_prefix_block {m r : ℕ} (a : Bool)
    (w₁ : Fin m → Bool) (w₂ : Fin r → Bool) (u₁ : Fin m → Bool) :
    S a (Fin.append w₁ w₂) (Fin.append u₁ (allZero r)) = Fin.append (S a w₁ u₁) (allZero r) := by
  ext i; rw [S_apply]; by_cases hi : i.val < m
  · rw [append_apply_lt _ _ _ hi, append_apply_lt _ _ _ hi, S_apply]
    by_cases hi1 : i.val + 1 < m
    · simp only [hi1, show i.val + 1 < m + r by omega, ↓reduceDIte]
      rw [append_apply_lt _ _ _ (by dsimp; omega), append_apply_lt _ _ _ (by dsimp; omega)]
    · simp only [hi1, ↓reduceDIte]; split_ifs
      · rw [append_apply_ge u₁ (allZero r) _ (by dsimp; omega), allZero_apply]; simp
      · rfl
  · rw [append_apply_ge _ _ _ (by omega), append_apply_ge _ _ _ (by omega), allZero_apply]
    split_ifs
    · rw [append_apply_ge u₁ (allZero r) _ (by dsimp; omega), allZero_apply]; simp
    · rfl

private lemma S_suffix_block {k m : ℕ} (a : Bool)
    (w₁ : Fin k → Bool) (w₂ : Fin m → Bool) (u₂ : Fin m → Bool)
    (hguard : k = 0 ∨ ∃ hm : 0 < m, w₂ ⟨0, hm⟩ = !a) :
    S a (Fin.append w₁ w₂) (Fin.append (allZero k) u₂) = Fin.append (allZero k) (S a w₂ u₂) := by
  ext i; rw [S_apply]; by_cases hi : i.val < k
  · rw [append_apply_lt _ _ _ hi, append_apply_lt _ _ _ hi, allZero_apply]; split_ifs with hi1
    · by_cases hi' : i.val + 1 < k
      · rw [append_apply_lt (allZero k) u₂ _ (by dsimp; exact hi'), allZero_apply]; simp
      · rcases hguard with rfl | ⟨hm, hw2⟩
        · omega
        · rw [append_apply_ge w₁ w₂ _ (by dsimp; omega),
            show (⟨(⟨i.val + 1, hi1⟩ : Fin (k + m)).val - k, by dsimp; omega⟩ : Fin m) =
              ⟨0, hm⟩ from Fin.ext (by dsimp; omega), hw2]; cases a <;> simp
    · rfl
  · rw [append_apply_ge _ _ _ (by omega), append_apply_ge _ _ _ (by omega), S_apply]
    by_cases hi1 : i.val + 1 < k + m
    · have hi2 : (i.val - k) + 1 < m := by omega
      simp only [hi1, hi2, ↓reduceDIte]
      rw [append_apply_ge w₁ w₂ _ (by dsimp; omega),
        append_apply_ge (allZero k) u₂ _ (by dsimp; omega),
        show (⟨(⟨i.val + 1, hi1⟩ : Fin (k + m)).val - k, by dsimp; omega⟩ : Fin m) =
          ⟨(i.val - k) + 1, hi2⟩ from Fin.ext (by dsimp; omega)]
    · simp only [hi1, show ¬ ((i.val - k) + 1 < m) by omega, ↓reduceDIte]

private lemma S_iterate_prefix_block {m r : ℕ} (a : Bool)
    (w₁ : Fin m → Bool) (w₂ : Fin r → Bool) (u₁ : Fin m → Bool) (n : ℕ) :
    (S a (Fin.append w₁ w₂))^[n] (Fin.append u₁ (allZero r)) =
      Fin.append ((S a w₁)^[n] u₁) (allZero r) := by
  induction n with | zero => simp | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', S_prefix_block]

private lemma S_iterate_suffix_block {k m : ℕ} (a : Bool)
    (w₁ : Fin k → Bool) (w₂ : Fin m → Bool) (u₂ : Fin m → Bool)
    (hguard : k = 0 ∨ ∃ hm : 0 < m, w₂ ⟨0, hm⟩ = !a) (n : ℕ) :
    (S a (Fin.append w₁ w₂))^[n] (Fin.append (allZero k) u₂) =
      Fin.append (allZero k) ((S a w₂)^[n] u₂) := by
  induction n with | zero => simp | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact S_suffix_block a w₁ w₂ ((S a w₂)^[n] u₂) hguard

private lemma S_iterate_eq_self_of_basisWord {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool)
    (N : ℕ) (h : ∀ i : Fin ℓ, u i = true → (S a w)^[N] (basisWord i) = basisWord i) :
    (S a w)^[N] u = u := by
  let pref : ℕ → Fin ℓ → Bool := fun k i ↦ if i.val < k then u i else false
  have hpref : ∀ k ≤ ℓ, (S a w)^[N] (pref k) = pref k := fun k hk ↦ by
    induction k with
    | zero =>
      rw [show pref 0 = allZero ℓ from funext fun _ ↦ by simp [pref, allZero_apply],
        S_iterate_allZero]
    | succ k ih =>
      by_cases huk : u ⟨k, hk⟩ = true
      · have hsplit : pref (k + 1) = wordXor (pref k) (basisWord ⟨k, hk⟩) := by
          ext i; rw [wordXor_apply, basisWord_apply]; dsimp only [pref]
          rcases lt_trichotomy i.val k with hik | hieq | hgt
          · simp [hik, show i.val < k + 1 by omega, show i ≠ ⟨k, hk⟩ from Fin.ne_of_val_ne hik.ne]
          · simp [show i = ⟨k, hk⟩ from Fin.ext hieq, huk]
          · simp [show ¬ (i.val < k) by omega, show ¬ (i.val < k + 1) by omega,
              show i ≠ ⟨k, hk⟩ from Fin.ne_of_val_ne hgt.ne']
        rw [hsplit, S_iterate_wordXor, ih (Nat.le_of_succ_le hk), h ⟨k, hk⟩ huk]
      · rw [show pref (k + 1) = pref k from by
            ext i; by_cases hieq : i.val = k
            · simp [pref, show i = ⟨k, hk⟩ from Fin.ext hieq, Bool.eq_false_iff.mpr huk]
            · simp [pref, show i.val < k + 1 ↔ i.val < k by omega],
          ih (Nat.le_of_succ_le hk)]
  simpa [show pref ℓ = u from funext fun i ↦ by simp [pref, i.isLt]] using hpref ℓ le_rfl

private lemma cycleLen_dvd_of_basisWord {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) {N : ℕ}
    (h : ∀ i : Fin ℓ, u i = true → cycleLen a w (basisWord i) ∣ N) :
    cycleLen a w u ∣ N :=
  (cycleLen_dvd_iff a w u).mpr <| S_iterate_eq_self_of_basisWord a w u N fun i hi ↦
    (cycleLen_dvd_iff a w (basisWord i)).mp (h i hi)

private lemma cycleLen_basisWord_block_dvd {ℓ : ℕ} (a : Bool) (w : Fin ℓ → Bool)
    {l r : ℕ} (hlr : l < r) (hr : r ≤ ℓ)
    (hhead : l = 0 ∨ w ⟨l, by omega⟩ = !a)
    (htail : ∀ j : Fin ℓ, l < j.val → j.val < r → w j = a)
    {i : Fin ℓ} (hli : l ≤ i.val) (hir : i.val < r) :
    cycleLen a w (basisWord i) ∣ 2 ^ Nat.clog 2 (r - l) := by
  let k := l; let m := r - l; let r' := ℓ - r
  have hm : 0 < m := by omega
  have hdim : k + m + r' = ℓ := by omega
  let w₁ : Fin k → Bool := fun t ↦ w ⟨t.val, by omega⟩
  let w₂ : Fin m → Bool := fun t ↦ w ⟨k + t.val, by omega⟩
  let w₃ : Fin r' → Bool := fun t ↦ w ⟨k + m + t.val, by omega⟩
  let u₂ : Fin m → Bool := basisWord ⟨i.val - k, by omega⟩
  have hw_eq : w = (Fin.append (Fin.append w₁ w₂) w₃) ∘ Fin.cast hdim.symm := by
    ext j; simp only [Function.comp_apply]
    by_cases hj1 : j.val < k
    · rw [append_apply_lt _ _ _ (by simp; omega), append_apply_lt _ _ _ (by simp; omega)]; rfl
    · by_cases hj2 : j.val < k + m
      · rw [append_apply_lt _ _ _ (by simp; omega), append_apply_ge _ _ _ (by simp; omega)]
        dsimp only [w₂]; congr 1; ext; dsimp; omega
      · rw [append_apply_ge _ _ _ (by simp; omega)]; dsimp only [w₃]; congr 1; ext; dsimp; omega
  have hu_eq : basisWord i =
      (Fin.append (Fin.append (allZero k) u₂) (allZero r')) ∘ Fin.cast hdim.symm := by
    ext j; simp only [Function.comp_apply, basisWord_apply]
    by_cases hj1 : j.val < k
    · rw [append_apply_lt _ _ _ (by simp; omega), append_apply_lt _ _ _ (by simp; omega),
        allZero_apply]; simp [Fin.ne_of_val_ne (by omega : j.val ≠ i.val)]
    · by_cases hj2 : j.val < k + m
      · rw [append_apply_lt _ _ _ (by simp; omega), append_apply_ge _ _ _ (by simp; omega)]
        simp [u₂, basisWord_apply, Fin.ext_iff]; omega
      · rw [append_apply_ge _ _ _ (by simp; omega), allZero_apply]
        simp [Fin.ne_of_val_ne (by omega : j.val ≠ i.val)]
  have hSw₂ : S a w₂ = S a (constWord m a) := by
    ext v t; rw [S_apply, S_apply]; split_ifs with ht
    · rw [show w₂ ⟨t.val + 1, ht⟩ = a from htail ⟨k + (t.val + 1), by omega⟩
        (by dsimp [k]; omega) (by dsimp [k, m] at ht ⊢; omega), constWord_apply]
    · rfl
  have hper : (S a w₂)^[2 ^ Nat.clog 2 m] u₂ = u₂ := by
    rw [hSw₂]; exact (cycleLen_dvd_iff a (constWord m a) u₂).mp (cycleLen_constWord_dvd a u₂)
  rw [cycleLen_dvd_iff, hw_eq, hu_eq, S_iterate_comp_cast hdim, S_iterate_prefix_block,
    S_iterate_suffix_block a w₁ w₂ u₂ (hhead.imp id fun hw ↦ ⟨hm, by simpa [w₂, k] using hw⟩),
    hper]

private lemma odd_cycleFirstOnes_prefix_block {m r : ℕ} (a : Bool)
    (W : Fin (2 ^ m + r) → Bool) (W_suf : Fin r → Bool)
    (u₀ : Fin (2 ^ m + r) → Bool) (u_suf : Fin r → Bool)
    (hu₀ : u₀ = wordXor (Fin.append unitLast (allZero r)) (Fin.append (allZero (2 ^ m)) u_suf))
    (hstep : ∀ n : ℕ, (S a W)^[n] u₀ =
      wordXor (Fin.append ((S a (constWord (2 ^ m) a))^[n] unitLast) (allZero r))
        (Fin.append (allZero (2 ^ m)) ((S a W_suf)^[n] u_suf)))
    (hdvd_suf : cycleLen a W_suf u_suf ∣ 2 ^ m) :
    Odd (cycleFirstOnes (by have := Nat.one_le_two_pow (n := m); omega : 1 ≤ 2 ^ m + r)
      a W u₀) := by
  have hk1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hclog : Nat.clog 2 (2 ^ m) = m := Nat.clog_pow 2 m (by omega)
  have hcyc : cycleLen a W u₀ = 2 ^ m := by
    apply Nat.dvd_antisymm
    · rw [cycleLen_dvd_iff, hstep (2 ^ m),
        (cycleLen_dvd_iff a (constWord (2 ^ m) a) unitLast).mp (by
          simpa [hclog] using cycleLen_constWord_dvd a (unitLast (ℓ := 2 ^ m))),
        (cycleLen_dvd_iff a W_suf u_suf).mp hdvd_suf, ← hu₀]
    · have hper := (cycleLen_dvd_iff a W u₀).mp dvd_rfl
      rw [hstep (cycleLen a W u₀)] at hper
      have hdiv : cycleLen a (constWord (2 ^ m) a) unitLast ∣ cycleLen a W u₀ := by
        rw [cycleLen_dvd_iff]; ext p
        simpa [hu₀, wordXor_apply, Fin.append_left, allZero_apply] using
          congr_fun hper (Fin.castAdd r p)
      rwa [cycleLen_constWord_unitLast hk1 a, hclog] at hdiv
  have hfirst : cycleFirstOnes (by omega : 1 ≤ 2 ^ m + r) a W u₀ =
      cycleFirstOnes hk1 a (constWord (2 ^ m) a) unitLast := by
    rw [cycleFirstOnes_eq_range, cycleFirstOnes_eq_range, hcyc,
      cycleLen_constWord_unitLast hk1 a, hclog]
    congr 1; refine Finset.filter_congr fun n _ ↦ ?_; rw [hstep n]
    have h0L : (⟨0, by omega⟩ : Fin (2 ^ m + r)) = Fin.castAdd r ⟨0, hk1⟩ := Fin.ext rfl
    simp only [wordXor_apply, h0L, Fin.append_left, allZero_apply, Bool.xor_false]
  rw [hfirst, odd_cycleFirstOnes_constWord_iff hk1 a]; exact ⟨m, rfl⟩

/-! ### Concatenation family `\label{simple}` -/

private lemma allZero_append {m n : ℕ} :
    Fin.append (allZero m) (allZero n) = allZero (m + n) := by
  ext i; by_cases hi : i.val < m
  · rw [append_apply_lt _ _ _ hi, allZero_apply, allZero_apply]
  · rw [append_apply_ge _ _ _ (by omega), allZero_apply, allZero_apply]

/-- Theorem `\label{simple}`: for `k > 1` a power of `2` and `1 < j ≤ k`, the pair
`(a^k w !a a^{j-1}, 0^{k-1} 1 0^{|w|+j-1} 1)` satisfies *Property Q*. -/
theorem simple_propertyQ (a : Bool) (w : List Bool) {k j : ℕ}
    (hk1 : 1 < k) (hk2 : ∃ m : ℕ, k = 2 ^ m) (hj1 : 1 < j) (hjk : j ≤ k) :
    let w' := List.replicate k a ++ w ++ [!a] ++ List.replicate (j - 1) a
    let u' := List.replicate (k - 1) false ++ [true] ++
      List.replicate (w.length + j - 1) false ++ [true]
    PropertyQ (ofList w') (ofList u' ∘ Fin.cast (by simp [w', u']; omega)) := by
  intro w' u'
  have hu'_len : w'.length = u'.length := by simp [w', u']; omega
  let W_suf : Fin j → Bool := fun i ↦ if i.val = 0 then !a else a
  let W : Fin (k + (w.length + j)) → Bool :=
    Fin.append (constWord k a) (Fin.append (ofList w) W_suf)
  let U : Fin (k + (w.length + j)) → Bool :=
    Fin.append (unitLast (ℓ := k)) (Fin.append (allZero w.length) (unitLast (ℓ := j)))
  have hdim : k + (w.length + j) = w'.length := by simp [w']; omega
  have hWsuf : List.ofFn W_suf = [!a] ++ List.replicate (j - 1) a := by
    apply List.ext_getElem (by simp; omega); intro i _ _
    by_cases hi : i = 0
    · subst hi; simp [W_suf]
    · rw [List.getElem_append_right (by simp; omega)]; simp [W_suf, hi]
  have hw'_eq : ofList w' = W ∘ Fin.cast hdim.symm :=
    ofList_cast_eq_of_list_ofFn rfl hdim (by
      dsimp only [w', W]
      rw [list_ofFn_append, list_ofFn_append, list_ofFn_constWord, list_ofFn_ofList, hWsuf]
      simp only [List.append_assoc])
  have hu'_eq : ofList u' ∘ Fin.cast hu'_len = U ∘ Fin.cast hdim.symm :=
    ofList_cast_eq_of_list_ofFn hu'_len hdim (by
      dsimp only [u', U]
      rw [list_ofFn_append, list_ofFn_append, list_ofFn_unitLast (by omega : 1 ≤ k),
        list_ofFn_allZero, list_ofFn_unitLast (by omega : 1 ≤ j),
        show w.length + j - 1 = w.length + (j - 1) by omega, List.replicate_add]
      simp only [List.append_assoc])
  have hST : S (!a) W U = U ∧ T (!a) W U = false := by
    rw [S_eq_self_and_T_eq_false_iff]; intro p hp; have hplt := p.isLt
    by_cases hp1 : p.val < k
    · dsimp only [W]; rw [append_apply_lt _ _ _ hp1, constWord_apply, Bool.not_not]
    · dsimp only [U] at hp; rw [append_apply_ge _ _ _ (by omega)] at hp
      by_cases hp2 : p.val - k < w.length
      · rw [append_apply_lt _ _ _ (by dsimp; exact hp2), allZero_apply] at hp
        exact absurd hp Bool.false_ne_true
      · rw [append_apply_ge _ _ _ (by dsimp; omega), unitLast_apply, decide_eq_true_eq] at hp
        dsimp only at hp; dsimp only [W]
        rw [append_apply_ge _ _ _ (by omega), append_apply_ge _ _ _ (by simp; omega)]
        simp [W_suf, show p.val - k - w.length ≠ 0 by omega]
  have hS_suf : S a W_suf = S a (constWord j a) := by
    ext v q; rw [S_apply, S_apply]; split_ifs <;> simp [W_suf]
  have hU_split : U = wordXor (Fin.append (unitLast (ℓ := k)) (allZero (w.length + j)))
      (Fin.append (allZero k) (Fin.append (allZero w.length) (unitLast (ℓ := j)))) := by
    ext p; rw [wordXor_apply]; dsimp only [U]
    by_cases hp : p.val < k
    · rw [append_apply_lt _ _ _ hp, append_apply_lt _ _ _ hp, append_apply_lt _ _ _ hp,
        allZero_apply, Bool.xor_false]
    · rw [append_apply_ge (unitLast (ℓ := k)) _ p (by omega),
        append_apply_ge (unitLast (ℓ := k)) _ p (by omega),
        append_apply_ge (allZero k) _ p (by omega), allZero_apply, Bool.false_xor]
  have hW_step : ∀ n : ℕ, (S a W)^[n] U =
      wordXor (Fin.append ((S a (constWord k a))^[n] unitLast) (allZero (w.length + j)))
        (Fin.append (allZero k)
          (Fin.append (allZero w.length) ((S a (constWord j a))^[n] unitLast))) := fun n ↦ by
    rw [hU_split, S_iterate_wordXor]; congr 1
    · exact S_iterate_prefix_block a (constWord k a) (Fin.append (ofList w) W_suf) unitLast n
    · have hcast : (k + w.length) + j = k + (w.length + j) := Nat.add_assoc k w.length j
      have hU2_assoc : ∀ v : Fin j → Bool,
          Fin.append (allZero k) (Fin.append (allZero w.length) v) =
            Fin.append (allZero (k + w.length)) v ∘ Fin.cast hcast.symm := fun v ↦ by
        rw [append_assoc_eq (allZero k) (allZero w.length) v, allZero_append]
      rw [show W = Fin.append (Fin.append (constWord k a) (ofList w)) W_suf ∘
            Fin.cast hcast.symm from append_assoc_eq (constWord k a) (ofList w) W_suf,
        hU2_assoc unitLast, S_iterate_comp_cast hcast,
        S_iterate_suffix_block a _ W_suf unitLast (Or.inr ⟨by omega, by simp [W_suf]⟩) n,
        hS_suf, ← hU2_assoc]
  rcases hk2 with ⟨m, rfl⟩
  let W_r := Fin.append (ofList w) W_suf
  let u_r := Fin.append (allZero w.length) (unitLast (ℓ := j))
  have hS_ur : ∀ n : ℕ, (S a W_r)^[n] u_r =
      Fin.append (allZero w.length) ((S a (constWord j a))^[n] unitLast) := fun n ↦ by
    rw [S_iterate_suffix_block a (ofList w) W_suf unitLast
      (Or.inr ⟨by omega, by simp [W_suf]⟩) n, hS_suf]
  have hdvd_r : cycleLen a W_r u_r ∣ 2 ^ m := by
    rw [cycleLen_dvd_iff, hS_ur, (cycleLen_dvd_iff a (constWord j a) unitLast).mp
      ((cycleLen_constWord_dvd a unitLast).trans
        (Nat.pow_dvd_pow 2 ((Nat.clog_le_iff_le_pow (by omega)).mpr hjk)))]
  rw [hw'_eq, hu'_eq, propertyQ_comp_cast hdim]
  refine imp_suff_cond_propertyQ (by omega) W U (!a) a
    (by dsimp only [W]; rw [append_apply_lt _ _ _ (by dsimp; omega), constWord_apply])
    hST.1 hST.2 ⟨⟨U, self_mem_orbit _ _⟩, ?_⟩
  rw [firstOneCountInCycle_eq_cycleFirstOnes]
  exact odd_cycleFirstOnes_prefix_block a W W_r U u_r hU_split
    (fun n ↦ by rw [hW_step n, hS_ur n]) hdvd_r

/-! ### Single-run characterization `\label{one-run}` -/

private lemma one_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) : (1 : Matrix ι ι ℂ).toEuclideanLin v = v := by
  ext i; change Matrix.mulVec (1 : Matrix ι ι ℂ) v.ofLp i = v i; simp

private lemma partialSumVec_pow_two_sub_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w u : Fin ℓ → Bool) (n : ℕ) :
    partialSumVec w u (2 ^ n - 1) =
      vec w u 0 + ∑ i ∈ Finset.range n, ((M w u).toEuclideanLin ^ i) (vec w u 1) := by
  induction n with
  | zero => simp [partialSumVec_def]
  | succ n ih =>
    have hidx : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have := Nat.one_le_two_pow (n := n); rw [pow_succ, mul_two]; omega
    rw [hidx, partialSumVec_two_mul_add_one hℓ w u (2 ^ n - 1), ih, map_add, constVec_def,
      map_sub, LinearMap.sub_apply, one_toEuclideanLin, map_sum,
      Finset.sum_congr rfl (fun i _ ↦ show (M w u).toEuclideanLin
        (((M w u).toEuclideanLin ^ i) (vec w u 1)) =
          ((M w u).toEuclideanLin ^ (i + 1)) (vec w u 1) by rw [pow_succ']; rfl),
      Finset.sum_range_succ' (fun i ↦ ((M w u).toEuclideanLin ^ i) (vec w u 1)) n,
      pow_zero, one_apply_eq_self]
    abel

private lemma norm_one_add_lt_two_of_norm_eq_one_ne_one {z : ℂ}
    (hnorm : ‖z‖ = 1) (hne : z ≠ 1) : ‖1 + z‖ < 2 := by
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    simpa [Complex.normSq_apply, hnorm] using Complex.normSq_eq_norm_sq z
  have hre_lt : z.re < 1 := lt_of_le_of_ne (by nlinarith) fun hre1 ↦
    hne (Complex.ext hre1 (by simp only [Complex.one_im]; nlinarith))
  have hsq2 : ‖1 + z‖ ^ 2 < 2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]; nlinarith
  nlinarith [norm_nonneg (1 + z)]

private lemma sum_pm_one_ne_zero {N : ℕ} (f : Fin N → ℂ)
    (hf : ∀ q, f q = 1 ∨ f q = -1) (s : Finset (Fin N))
    (hs : ∀ q ∈ s, f q = 1) (hcard : N < 2 * s.card) : (∑ q : Fin N, f q) ≠ 0 := by
  intro h0; have hre0 : (∑ q : Fin N, f q).re = 0 := by rw [h0, Complex.zero_re]
  rw [Complex.re_sum, ← Finset.sum_add_sum_compl s] at hre0
  have h1 : ∑ q ∈ s, (f q).re = (s.card : ℝ) := by
    rw [Finset.sum_congr rfl fun q hq ↦ by rw [hs q hq, Complex.one_re],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : -((sᶜ.card : ℝ)) ≤ ∑ q ∈ sᶜ, (f q).re :=
    (by simp [nsmul_eq_mul] : -((sᶜ.card : ℝ)) = ∑ _q ∈ sᶜ, (-1 : ℝ)).symm ▸
      Finset.sum_le_sum fun q _ ↦ by rcases hf q with h | h <;> rw [h] <;> norm_num
  have hcompl : (s.card : ℝ) + (sᶜ.card : ℝ) = N := by
    exact_mod_cast
      (by simpa [Finset.card_compl, Fintype.card_fin] using Finset.card_add_card_compl s)
  have hcardR : (N : ℝ) < 2 * (s.card : ℝ) := by exact_mod_cast hcard
  linarith

private lemma card_filter_lt_of_le {M k : ℕ} (hk : k ≤ M) :
    (Finset.univ.filter (fun q : Fin M ↦ q.val < k)).card = k := by
  trans (Finset.univ : Finset (Fin k)).card
  · refine Finset.card_bij (fun q hq ↦ (⟨q.val, (Finset.mem_filter.mp hq).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val (n := k)) heq))
      (fun r _ ↦ ⟨⟨r.val, lt_of_lt_of_le r.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩)
  · simp

private lemma orbit_constWord_eq_sCycle {ℓ : ℕ} (a : Bool) (u : Fin ℓ → Bool) :
    orbit (constWord ℓ a) u = sCycle a (constWord ℓ a) u := by
  refine Finset.Subset.antisymm (fun x hx ↦ ?_) (sCycle_subset_orbit a _ _)
  rcases mem_orbit.mp hx with ⟨h, rfl⟩; clear hx
  induction h with | nil => simp [SWord_nil] | cons c h ih =>
    rw [SWord_cons]; rcases mem_sCycle.mp ih with ⟨n, hn⟩; rw [← hn]
    by_cases hca : c = a
    · subst hca; exact mem_sCycle.mpr ⟨n + 1, by rw [Function.iterate_succ_apply']⟩
    · have hnot : c = !a := by cases c <;> cases a <;> simp_all
      subst hnot; rw [S_constWord_not]; exact mem_sCycle.mpr ⟨n, rfl⟩

private lemma isCyclicPerm_SPermOrbit_constWord {ℓ : ℕ} (a : Bool) (u : Fin ℓ → Bool) :
    IsCyclicPerm (SPermOrbit a (constWord ℓ a) u) := by
  rw [isCyclicPerm_iff]; refine ⟨⟨⟨u, self_mem_orbit _ _⟩⟩, fun x y ↦ ?_⟩
  rcases mem_sCycle.mp (by rw [← orbit_constWord_eq_sCycle]; exact x.2) with ⟨i, hi⟩
  rcases mem_sCycle.mp (by rw [← orbit_constWord_eq_sCycle]; exact y.2) with ⟨j, hj⟩
  let L := cycleLen a (constWord ℓ a) u
  have hm : i % L < L := Nat.mod_lt i (cycleLen_pos a (constWord ℓ a) u)
  refine ⟨(L - i % L) + j, Subtype.ext ?_⟩
  rw [SPermOrbit_pow_apply, ← show (S a (constWord ℓ a))^[i % L] u = x.1 by
      rw [iterate_mod_cycleLen, hi], ← Function.iterate_add_apply,
    show (L - i % L) + j + i % L = j + L by omega, Function.iterate_add_apply, iterate_cycleLen, hj]

private lemma card_filter_T_constWord {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Bool) :
    (Finset.univ.filter (fun y : orbit (constWord ℓ a) unitLast ↦
      T a (constWord ℓ a) y.1 = true)).card = cycleFirstOnes hℓ a (constWord ℓ a) unitLast := by
  rw [cycleFirstOnes_def]
  refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ Finset.mem_filter.mpr
    ⟨by rw [← orbit_constWord_eq_sCycle]; exact y.2, by
      simpa [T_eq_of_pos (by omega : 0 < ℓ), constWord_apply] using
        (Finset.mem_filter.mp hy).2⟩) (fun _ _ _ _ ↦ Subtype.ext) ?_
  intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyS, hy0⟩
  refine ⟨⟨y, sCycle_subset_orbit a _ _ hyS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  simpa [T_eq_of_pos (by omega : 0 < ℓ), constWord_apply] using hy0

private lemma vec_one_constWord_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Bool)
    (u' : orbit (constWord ℓ a) unitLast) :
    vec (constWord ℓ a) unitLast 1 u' =
      if a = false then 1 else if u'.1 ⟨0, by omega⟩ then (-1 : ℂ) else 1 := by
  have h0 : 0 < ℓ := by omega
  rw [vec_apply, bracket_def]
  have hsum : (∑ i : Fin ℓ,
      if u'.1 i then s ((List.ofFn (constWord ℓ a)).take (i.val + 1)) 1 else 0) =
      if u'.1 ⟨0, h0⟩ then (if a then 1 else 0) else 0 := by
    rw [Finset.sum_eq_single ⟨0, h0⟩]
    · have htake : (List.ofFn (constWord ℓ a)).take 1 = [a] := by
        rw [list_ofFn_constWord, List.take_replicate, Nat.min_eq_left (by omega)]; rfl
      simp only [htake]; cases u'.1 ⟨0, h0⟩ <;> cases a <;> simp
    · intro i _ hne; have hi0 : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      rw [s_one_of_two_le (by simp; omega)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]; cases a <;> cases u'.1 ⟨0, h0⟩ <;> simp

private lemma constWord_inner_ne_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Bool)
    (hnot : ¬ ∃ m : ℕ, ℓ = 2 ^ m) :
    let w := constWord ℓ a
    let u₀ : orbit w unitLast := ⟨unitLast, self_mem_orbit w unitLast⟩
    inner ℂ (cyclicOneEigenvector (SPermOrbit a w unitLast) (fun x ↦ T a w x.1)
      (isCyclicPerm_SPermOrbit_constWord a unitLast) u₀) (vec w unitLast 1) ≠ 0 := by
  intro w u₀; let L := Nat.clog 2 ℓ
  have hL2 : 2 ≤ L := by
    by_contra hlt; have hLle := (Nat.clog_le_iff_le_pow (by omega)).mp (show L ≤ 1 by omega)
    exact hnot ⟨1, by omega⟩
  have hpow2 : 2 ^ L = 2 * 2 ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  have hpow_gt : ℓ < 2 ^ L :=
    lt_of_le_of_ne ((Nat.clog_le_iff_le_pow (by omega)).mp (le_refl L)) fun h ↦ hnot ⟨L, h⟩
  have hlt_pow : 2 ^ (L - 1) < ℓ := by
    by_contra hle; push Not at hle; have := (Nat.clog_le_iff_le_pow (by omega)).mpr hle; omega
  let σ := SPermOrbit a w unitLast
  let εT : orbit w unitLast → Bool := fun x ↦ T a w x.1
  let hcyc := isCyclicPerm_SPermOrbit_constWord (ℓ := ℓ) a (unitLast (ℓ := ℓ))
  let x := cyclicOneEigenvector σ εT hcyc u₀
  have hcard : Fintype.card (orbit w unitLast) = 2 ^ L := by
    rw [Fintype.card_coe, orbit_constWord_eq_sCycle, ← cycleLen_def,
      cycleLen_constWord_unitLast (by omega) a]
  let R := Finset.univ.filter (fun y : orbit w unitLast ↦ εT y = true)
  have hR_even : Even R.card := by
    rw [card_filter_T_constWord (by omega : 1 ≤ ℓ) a, ← Nat.not_odd_iff_even,
      odd_cycleFirstOnes_constWord_iff (by omega) a]; exact hnot
  have hpre : ∀ r < ℓ - 1, ((S a w)^[r] unitLast) ⟨0, by omega⟩ = false := fun r hr ↦ by
    rw [← SWord_replicate]; exact SWord_unitLast_prefix_zeros (List.replicate r a) w
      (by simp; omega) ⟨0, by omega⟩ (by simp; omega)
  have hε_eq : ∀ r : ℕ, εT ((σ ^ r) u₀) = ((S a w)^[r] unitLast) ⟨0, by omega⟩ := fun r ↦ by
    dsimp only [εT, σ, u₀]; rw [T_eq_of_pos (by omega : 0 < ℓ), SPermOrbit_pow_apply]; simp [w]
  have hx_lt : ∀ q < ℓ, x ((σ ^ q) u₀) = 1 := fun q hq ↦ by
    rw [cyclicOneEigenvector_pow_apply σ εT hcyc u₀ (by rw [hcard]; omega)]
    have hfilt : (Finset.range (Fintype.card (orbit w unitLast))).filter
        (fun r ↦ q ≤ r ∧ εT ((σ ^ r) u₀) = true) =
        (Finset.range (Fintype.card (orbit w unitLast))).filter
        (fun r ↦ 0 ≤ r ∧ εT ((σ ^ r) u₀) = true) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨hr, _, hT⟩ ↦ ⟨hr, Nat.zero_le _, hT⟩, fun ⟨hr, _, hT⟩ ↦ ⟨hr, ?_, hT⟩⟩
      by_contra hlt; rw [hε_eq r, hpre r (by omega)] at hT; exact Bool.false_ne_true hT
    have hcnt : ((Finset.range (Fintype.card (orbit w unitLast))).filter
        (fun r ↦ 0 ≤ r ∧ εT ((σ ^ r) u₀) = true)).card = R.card :=
      Finset.card_bij (fun r _ ↦ (σ ^ r) u₀)
        (fun _ hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.2⟩)
        (fun r₁ hr₁ r₂ hr₂ heq ↦ congrArg Fin.val ((cyclicEquiv hcyc u₀).injective
          (a₁ := ⟨r₁, Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1⟩)
          (a₂ := ⟨r₂, Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1⟩) (by
            simpa [cyclicEquiv_apply] using heq)))
        (fun y hy ↦ ⟨((cyclicEquiv hcyc u₀).symm y).val, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ((cyclicEquiv hcyc u₀).symm y).isLt, Nat.zero_le _, by
            rw [← cyclicEquiv_apply hcyc u₀, Equiv.apply_symm_apply]
            exact (Finset.mem_filter.mp hy).2⟩,
          by rw [← cyclicEquiv_apply hcyc u₀, Equiv.apply_symm_apply]⟩)
    rw [hfilt, hcnt, hR_even.neg_one_pow]
  rw [PiLp.inner_apply, ← Equiv.sum_comp (cyclicEquiv hcyc u₀)]
  let f : Fin (Fintype.card (orbit w unitLast)) → ℂ := fun q ↦
    starRingEnd ℂ (x ((σ ^ q.val) u₀)) * vec w unitLast 1 ((σ ^ q.val) u₀)
  rw [show (∑ q : Fin (Fintype.card (orbit w unitLast)),
      inner ℂ (x (cyclicEquiv hcyc u₀ q)) (vec w unitLast 1 (cyclicEquiv hcyc u₀ q))) =
      ∑ q, f q from Finset.sum_congr rfl fun q _ ↦ by rw [cyclicEquiv_apply, RCLike.inner_apply']]
  have hf_pm : ∀ q, f q = 1 ∨ f q = -1 := fun q ↦ by
    have hv : vec w unitLast 1 ((σ ^ q.val) u₀) = 1 ∨
        vec w unitLast 1 ((σ ^ q.val) u₀) = -1 := by
      rw [vec_one_constWord_apply hℓ a]; split_ifs <;> simp
    rcases cyclicOneEigenvector_entry_pm_one σ εT hcyc u₀ ((σ ^ q.val) u₀) with hx1 | hx1 <;>
      rcases hv with hv1 | hv1 <;> · dsimp only [f]; rw [hx1, hv1]; simp
  have hf_one : ∀ q : Fin (Fintype.card (orbit w unitLast)),
      q.val < (if a then ℓ - 1 else ℓ) → f q = 1 := fun q hq ↦ by
    have hql : q.val < ℓ := by split_ifs at hq <;> omega
    dsimp only [f]; rw [hx_lt q.val hql, vec_one_constWord_apply hℓ a]
    by_cases ha : a = false
    · simp [ha]
    · have ha' : a = true := Bool.eq_true_of_not_eq_false ha
      rw [show ((σ ^ q.val) u₀).1 ⟨0, by omega⟩ = false from by
        dsimp only [σ]; rw [SPermOrbit_pow_apply, hpre q.val (by simpa [ha'] using hq)]]
      simp [ha']
  by_cases ha : a = false
  · refine sum_pm_one_ne_zero f hf_pm
      (Finset.univ.filter fun q : Fin (Fintype.card (orbit w unitLast)) ↦ q.val < ℓ)
      (fun q hq ↦ hf_one q (by simpa [ha] using (Finset.mem_filter.mp hq).2))
      (by rw [card_filter_lt_of_le (by rw [hcard]; omega), hcard]; omega)
  · have ha' : a = true := Bool.eq_true_of_not_eq_false ha
    by_cases hbig : 2 ^ (L - 1) + 2 ≤ ℓ
    · refine sum_pm_one_ne_zero f hf_pm
        (Finset.univ.filter fun q : Fin (Fintype.card (orbit w unitLast)) ↦ q.val < ℓ - 1)
        (fun q hq ↦ hf_one q (by simpa [ha'] using (Finset.mem_filter.mp hq).2))
        (by rw [card_filter_lt_of_le (by rw [hcard]; omega), hcard]; omega)
    · have hℓeq : ℓ = 2 ^ (L - 1) + 1 := by omega
      have hhalf : (S a w)^[2 ^ (L - 1)] unitLast = wordXor (basisWord ⟨0, by omega⟩) unitLast := by
        ext i; rw [S_constWord_iterate_pow_two, wordXor_apply, basisWord_apply, unitLast_apply]
        by_cases hi0 : i.val = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; split_ifs with h
          · simp [unitLast_apply, hℓeq]
          · dsimp at h; omega
        · simp [show ¬ (i.val + 2 ^ (L - 1) < ℓ) by omega,
            show i ≠ ⟨0, by omega⟩ from fun h ↦ hi0 (congrArg Fin.val h)]
      have hge_one : ∀ q, 2 ^ (L - 1) ≤ q → q < 2 ^ L →
          ((S a w)^[q] unitLast) ⟨0, by omega⟩ = true := fun q hql hqr ↦ by
        let r := q - 2 ^ (L - 1)
        rw [show q = r + 2 ^ (L - 1) by omega, Function.iterate_add_apply, hhalf, S_iterate_wordXor]
        have hfix0 : (S a w)^[r] (basisWord ⟨0, by omega⟩) = basisWord ⟨0, by omega⟩ := by
          induction r with | zero => simp | succ r' ih =>
            rw [Function.iterate_succ_apply', ih, S_basisWord_zero]
        rw [wordXor_apply, hfix0, basisWord_apply, hpre r (by omega)]; simp
      have h1_le : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
      let q₀ : Fin (Fintype.card (orbit w unitLast)) := ⟨2 ^ L - 1, by rw [hcard]; omega⟩
      let s0 := Finset.univ.filter
        (fun q : Fin (Fintype.card (orbit w unitLast)) ↦ q.val < 2 ^ (L - 1))
      refine sum_pm_one_ne_zero f hf_pm (insert q₀ s0) (fun q hq ↦ ?_)
        (by rw [Finset.card_insert_of_notMem (by simp [s0, q₀]; omega),
          card_filter_lt_of_le (by rw [hcard]; omega), hcard]; omega)
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · have hsing : (Finset.range (Fintype.card (orbit w unitLast))).filter
            (fun r ↦ q₀.val ≤ r ∧ εT ((σ ^ r) u₀) = true) = ({2 ^ L - 1} : Finset ℕ) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hcard, q₀]
          refine ⟨fun ⟨hr1, hr2, _⟩ ↦ by omega, fun hr ↦ ?_⟩
          subst hr; exact ⟨by omega, le_rfl, by rw [hε_eq]; exact hge_one _ (by omega) (by omega)⟩
        have hxq : x ((σ ^ q₀.val) u₀) = -1 := by
          rw [cyclicOneEigenvector_pow_apply σ εT hcyc u₀ q₀.isLt, hsing, Finset.card_singleton,
            pow_one]
        have hvq : vec w unitLast 1 ((σ ^ q₀.val) u₀) = -1 := by
          rw [vec_one_constWord_apply hℓ a]; dsimp only [σ, q₀]
          rw [SPermOrbit_pow_apply, hge_one (2 ^ L - 1) (by omega) (by omega)]; simp [ha']
        dsimp only [f]; rw [hxq, hvq]; simp
      · exact hf_one q (by
          have hqlt : q.val < 2 ^ (L - 1) := (Finset.mem_filter.mp hqs).2
          simp only [ha', ↓reduceIte]; omega)

/-- Theorem `\label{one-run}`: for `a ∈ {0, 1}` and `ℓ ≥ 2`, `a^ℓ` satisfies *Property P* iff `ℓ`
is a power of `2`. -/
theorem one_run_propertyP (a : Bool) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    PropertyP (List.replicate ℓ a) ↔ ∃ m : ℕ, ℓ = 2 ^ m := by
  constructor
  · intro hP; by_contra hnot
    let w := constWord ℓ a
    let u₀ : orbit w unitLast := ⟨unitLast, self_mem_orbit w unitLast⟩
    let σ := SPermOrbit a w unitLast
    let εT : orbit w unitLast → Bool := fun x ↦ T a w x.1
    let hcyc := isCyclicPerm_SPermOrbit_constWord (ℓ := ℓ) a (unitLast (ℓ := ℓ))
    let b := cyclicEigenbasis σ εT hcyc u₀
    have hMnot : MBit (!a) w unitLast = 1 := by
      ext x y; rw [MBit_apply, S_constWord_not]
      rw [show T (!a) w x.1 = false from by
        rw [T_eq_of_pos (by omega : 0 < ℓ)]
        simp [w, constWord_apply, show (a == !a) = false by cases a <;> rfl]]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [show x.1 ≠ y.1 from fun h ↦ hxy (Subtype.ext h), Matrix.one_apply_ne hxy]
    have hMlin : ∀ v : EuclideanSpace ℂ (orbit w unitLast),
        (M w unitLast).toEuclideanLin v = (signedPermMatrix σ εT).toEuclideanLin v + v := fun v ↦ by
      have hadd : M w unitLast = signedPermMatrix σ εT + 1 := by
        rw [M_eq, M₀_eq, M₁_eq, ← MBit_eq_signedPermMatrix a w unitLast]
        cases a
        · rw [Bool.not_false] at hMnot; rw [hMnot]
        · rw [Bool.not_true] at hMnot; rw [hMnot, add_comm]
      rw [hadd, map_add, LinearMap.add_apply, one_toEuclideanLin]
    let μ : Fin (Fintype.card (orbit w unitLast)) → ℂ := fun p ↦ 1 + cyclicEigenval εT p
    have hb_eig : ∀ p, (M w unitLast).toEuclideanLin (b p) = μ p • b p := fun p ↦ by
      rw [hMlin, cyclicEigenbasis_eigenvector σ εT hcyc u₀ p, add_comm, add_smul, one_smul]
    have hb_pow : ∀ p i, ((M w unitLast).toEuclideanLin ^ i) (b p) = (μ p) ^ i • b p := fun p i ↦ by
      induction i with | zero => simp | succ i ih =>
        rw [pow_succ']
        change (M w unitLast).toEuclideanLin (((M w unitLast).toEuclideanLin ^ i) (b p)) = _
        rw [ih, map_smul, hb_eig, smul_smul, mul_comm, pow_succ']
    have hR_even : Even (Finset.univ.filter (fun y : orbit w unitLast ↦ εT y = true)).card := by
      rw [card_filter_T_constWord (by omega : 1 ≤ ℓ) a, ← Nat.not_odd_iff_even,
        odd_cycleFirstOnes_constWord_iff (by omega) a]; exact hnot
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, cyclicEigenval εT p₀ = 1 := by
      rcases (sign_cyclic_eigenvalue_iff σ εT hcyc 1).mp
        ((sign_cyclic_hasEigenvalue_one_iff σ εT hcyc).mpr hR_even) with ⟨p₀, hp₀⟩
      exact ⟨p₀, hp₀.symm⟩
    have hμ_p₀ : μ p₀ = 2 := by simp [μ, hp₀]; norm_num
    have hce_norm : ∀ p, ‖cyclicEigenval εT p‖ = 1 := fun p ↦ by
      rw [cyclicEigenval_def, norm_pow, show Real.pi * Complex.I /
          (Fintype.card (orbit w unitLast) : ℂ) =
        ((Real.pi / (Fintype.card (orbit w unitLast) : ℝ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hμ_lt : ∀ p ≠ p₀, ‖μ p‖ < 2 := fun p hp ↦ norm_one_add_lt_two_of_norm_eq_one_ne_one
      (hce_norm p) (fun h ↦ hp (cyclicEigenval_injective εT (h.trans hp₀.symm)))
    let c₀ : ℂ := inner ℂ (b p₀) (vec w unitLast 1) * b p₀ u₀
    have hc₀_ne : c₀ ≠ 0 := by
      have hscale_ne : ((1 / √(Fintype.card (orbit w unitLast) : ℝ) : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero, one_div]
        exact inv_ne_zero (Real.sqrt_pos.mpr
          (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u₀⟩))).ne'
      dsimp only [c₀, b]
      rw [cyclicEigenbasis_apply_eq_smul, cyclicEigenvec_eq_cyclicOneEigenvector σ εT hcyc u₀ hp₀,
        inner_smul_left, PiLp.smul_apply, smul_eq_mul, Complex.conj_ofReal]
      exact mul_ne_zero (mul_ne_zero hscale_ne (constWord_inner_ne_zero hℓ a hnot))
        (mul_ne_zero hscale_ne (cyclicOneEigenvector_entry_ne_zero σ εT hcyc u₀ u₀))
    have hV_formula : ∀ n : ℕ,
        partialSumVec w unitLast (2 ^ n - 1) u₀ = vec w unitLast 0 u₀ +
          ∑ p, inner ℂ (b p) (vec w unitLast 1) * (∑ i ∈ Finset.range n, (μ p) ^ i) * b p u₀ :=
      fun n ↦ by
      rw [partialSumVec_pow_two_sub_one (by omega : 1 ≤ ℓ) w unitLast n, PiLp.add_apply]; congr 1
      conv_lhs =>
        lhs; rhs; ext i
        rw [(b.sum_repr' (vec w unitLast 1)).symm, map_sum]; arg 2; ext p; rw [map_smul, hb_pow p i]
      rw [Finset.sum_comm, show ∀ (g : Fin (Fintype.card (orbit w unitLast)) →
          EuclideanSpace ℂ (orbit w unitLast)), (∑ x, g x) u₀ = ∑ x, g x u₀ from fun _ ↦ by simp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [show ∀ (g : ℕ → EuclideanSpace ℂ (orbit w unitLast)),
        (∑ x ∈ Finset.range n, g x) u₀ = ∑ x ∈ Finset.range n, g x u₀ from fun _ ↦ by simp]
      simp only [PiLp.smul_apply, smul_eq_mul, ← mul_assoc]; rw [← Finset.sum_mul, ← Finset.mul_sum]
    have htend_rem : ∀ p ≠ p₀, Tendsto (fun n : ℕ ↦ inner ℂ (b p) (vec w unitLast 1) *
        (∑ i ∈ Finset.range n, (μ p) ^ i) * b p u₀ / (2 : ℂ) ^ n) atTop (nhds 0) := fun p hp ↦ by
      have hsub1 : μ p - 1 ≠ 0 := by
        dsimp only [μ]; rw [add_sub_cancel_left]; intro h; have := hce_norm p; simp [h] at this
      have hrew : ∀ n : ℕ, inner ℂ (b p) (vec w unitLast 1) *
            (∑ i ∈ Finset.range n, (μ p) ^ i) * b p u₀ / (2 : ℂ) ^ n =
          (inner ℂ (b p) (vec w unitLast 1) * b p u₀ / (μ p - 1)) *
            ((μ p / 2) ^ n - (1 / 2 : ℂ) ^ n) := fun n ↦ by
        rw [geom_sum_eq (sub_ne_zero.mp hsub1), div_pow, one_div_pow]
        have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num); field_simp [hsub1, h2n]
      simp_rw [hrew]
      have ht1 : Tendsto (fun n : ℕ ↦ (μ p / 2) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one <| by
          rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [hμ_lt p hp]
      simpa using (ht1.sub (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simp; norm_num :
        ‖(1 / 2 : ℂ)‖ < 1))).const_mul (inner ℂ (b p) (vec w unitLast 1) * b p u₀ / (μ p - 1))
    have htend_c₀ : Tendsto (fun n : ℕ ↦
        partialSumVec w unitLast (2 ^ n - 1) u₀ / (2 : ℂ) ^ n) atTop (nhds c₀) := by
      have hsplit : ∀ n : ℕ, partialSumVec w unitLast (2 ^ n - 1) u₀ / (2 : ℂ) ^ n =
          (vec w unitLast 0 u₀ - c₀) * (1 / 2 : ℂ) ^ n + c₀ +
            ∑ p ∈ Finset.univ.erase p₀, (inner ℂ (b p) (vec w unitLast 1) *
              (∑ i ∈ Finset.range n, (μ p) ^ i) * b p u₀ / (2 : ℂ) ^ n) := fun n ↦ by
        rw [hV_formula n, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
          show ∑ i ∈ Finset.range n, (μ p₀) ^ i = (2 : ℂ) ^ n - 1 by
            simp_rw [hμ_p₀, geom_sum_eq (by norm_num : (2 : ℂ) ≠ 1)]; norm_num, one_div_pow]
        have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        simp only [c₀, add_div, Finset.sum_div]; field_simp [h2n]; ring
      simp_rw [hsplit]
      have h1 : Tendsto (fun n : ℕ ↦ (vec w unitLast 0 u₀ - c₀) * (1 / 2 : ℂ) ^ n)
          atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          (by simp; norm_num : ‖(1 / 2 : ℂ)‖ < 1)).const_mul (vec w unitLast 0 u₀ - c₀)
      have hsum_t : ∀ s : Finset (Fin (Fintype.card (orbit w unitLast))),
          (∀ p ∈ s, p ≠ p₀) → Tendsto (fun n : ℕ ↦ ∑ p ∈ s, (inner ℂ (b p) (vec w unitLast 1) *
            (∑ i ∈ Finset.range n, (μ p) ^ i) * b p u₀ / (2 : ℂ) ^ n)) atTop (nhds 0) :=
        fun s ↦ by
        classical induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert p s hps ih =>
          intro hs; simp_rw [Finset.sum_insert hps]
          simpa using (htend_rem p (hs p (Finset.mem_insert_self p s))).add
            (ih fun q hq ↦ hs q (Finset.mem_insert_of_mem hq))
      have ht := (h1.add (tendsto_const_nhds (x := c₀))).add
        (hsum_t (Finset.univ.erase p₀) fun p hp ↦ (Finset.mem_erase.mp hp).1)
      simpa using ht
    have htend_norm : Tendsto (fun n : ℕ ↦
        ‖partialSumVec w unitLast (2 ^ n - 1) u₀‖ / (2 : ℝ) ^ n) atTop (nhds ‖c₀‖) :=
      htend_c₀.norm.congr fun n ↦ by rw [norm_div, norm_pow]; norm_num
    rw [propertyP_iff] at hP; rcases hP with ⟨ε, hε, hO⟩
    rw [Asymptotics.isBigO_iff] at hO; rcases hO with ⟨C, hC⟩; rw [eventually_atTop] at hC
    rcases hC with ⟨N₀, hN₀⟩; let ε' := min ε (1 / 2 : ℝ)
    have hε'0 : 0 < ε' := lt_min hε (by norm_num)
    have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
    have hbound : ∀ᶠ n : ℕ in atTop,
        ‖partialSumVec w unitLast (2 ^ n - 1) u₀‖ / (2 : ℝ) ^ n ≤
          max C 0 * ((2 : ℝ) ^ (-ε')) ^ n := by
      rw [eventually_atTop]; refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
      have hpow_ge : 1 ≤ 2 ^ n - 1 := by
        have := Nat.le_self_pow (by have := le_trans (le_max_right _ _) hn; omega : n ≠ 0) 2; omega
      have hspec := hN₀ (2 ^ n - 1)
        (le_trans (le_trans (le_max_left _ _) hn) (Nat.le_sub_one_of_lt Nat.lt_two_pow_self))
      have hcast : ‖partialSumVec w unitLast (2 ^ n - 1) u₀‖ =
          ‖∑ k ∈ Finset.range (2 ^ n - 1 + 1), (-1 : ℝ) ^ s (List.ofFn w) k‖ := by
        have hsum : ((∑ k ∈ Finset.range (2 ^ n - 1 + 1), (-1 : ℝ) ^ s (List.ofFn w) k : ℝ) : ℂ) =
            partialSumVec w unitLast (2 ^ n - 1) u₀ := by
          rw [partialSumVec_apply]; push_cast; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [bracket_unitLast (by omega : 1 ≤ ℓ) w k, ← Nat.div_add_mod (s (List.ofFn w) k) 2]
          simp [pow_add, pow_mul]
        rw [← Complex.norm_real, hsum]
      rw [← list_ofFn_constWord ℓ a] at hspec; rw [hcast]
      have hpow_le : ((2 ^ n - 1 : ℕ) : ℝ) ^ (1 - ε) ≤ (2 ^ n : ℝ) ^ (1 - ε') :=
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpow_ge)
          (by linarith [min_le_left ε (1 / 2)])).trans
          (Real.rpow_le_rpow (by linarith) (by exact_mod_cast Nat.sub_le (2 ^ n) 1) (by linarith))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hspec
      have h2_eq : (2 ^ n : ℝ) ^ (1 - ε') / (2 : ℝ) ^ n = ((2 : ℝ) ^ (-ε')) ^ n := by
        rw [show (2 ^ n : ℝ) = ((2 : ℝ) ^ (n : ℝ)) by rw [Real.rpow_natCast],
          ← Real.rpow_mul (by norm_num), ← Real.rpow_sub (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-ε')) n, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      calc ‖∑ k ∈ Finset.range (2 ^ n - 1 + 1), (-1 : ℝ) ^ s (List.ofFn w) k‖ / (2 : ℝ) ^ n
          ≤ C * ((2 ^ n - 1 : ℕ) : ℝ) ^ (1 - ε) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right hspec (by positivity)
        _ ≤ max C 0 * (2 ^ n : ℝ) ^ (1 - ε') / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right (mul_le_mul (le_max_left C 0) hpow_le
              (Real.rpow_nonneg (by linarith) _) (le_max_right C 0)) (by positivity)
        _ = max C 0 * ((2 : ℝ) ^ (-ε')) ^ n := by rw [mul_div_assoc, h2_eq]
    have htend_rhs : Tendsto (fun n : ℕ ↦ max C 0 * ((2 : ℝ) ^ (-ε')) ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).const_mul (max C 0)
    exact (norm_pos_iff.mpr hc₀_ne).not_ge (le_of_tendsto_of_tendsto htend_norm htend_rhs hbound)
  · rintro ⟨m, rfl⟩
    let w := constWord (2 ^ m) a; rw [← list_ofFn_constWord (2 ^ m) a]
    refine imp_suff_cond_propertyP hℓ w ⟨⟨unitLast, self_mem_orbit w unitLast⟩, ?_⟩
    rw [firstOneCountInCycle_eq_cycleFirstOnes]
    simpa [w, constWord_apply] using (odd_cycleFirstOnes_constWord_iff Nat.one_le_two_pow a).mpr
      ⟨m, rfl⟩

/-! ### Alternating-run bounds and upper-bound corollary -/

/-- Consecutive factor (infix) relation `v <:+: w` on binary lists. -/
def IsFactor (v w : List Bool) : Prop :=
  v <:+: w

@[simp]
lemma isFactor_iff (v w : List Bool) : IsFactor v w ↔ v <:+: w := by rfl

/-- Alternating-run word `(!a)^{j_m} a^{i_m} ... (!a)^{j_1} a^{i_1}` formed from block lengths
`js` and `is`. -/
def oppositeWord (a : Bool) : List ℕ → List ℕ → List Bool
  | j :: js, i :: is => List.replicate j (!a) ++ List.replicate i a ++ oppositeWord a js is
  | _, _ => []

@[simp]
lemma oppositeWord_nil_left (a : Bool) (is : List ℕ) : oppositeWord a [] is = [] := by rfl

@[simp]
lemma oppositeWord_nil_right (a : Bool) (js : List ℕ) : oppositeWord a js [] = [] := by
  cases js <;> rfl

@[simp]
lemma oppositeWord_cons (a : Bool) (j i : ℕ) (js is : List ℕ) :
    oppositeWord a (j :: js) (i :: is) =
      List.replicate j (!a) ++ List.replicate i a ++ oppositeWord a js is := by rfl

/-- Alternating-run word `a^{i_{m+1}} (!a)^{j_m} a^{i_m} ... (!a)^{j_1} a^{i_1}`. -/
def sameWord (a : Bool) (iTop : ℕ) (js is : List ℕ) : List Bool :=
  List.replicate iTop a ++ oppositeWord a js is

lemma sameWord_def (a : Bool) (iTop : ℕ) (js is : List ℕ) :
    sameWord a iTop js is = List.replicate iTop a ++ oppositeWord a js is := by rfl

private lemma max_pow2 (x y : ℕ) : max (2 ^ x) (2 ^ y) = 2 ^ max x y := by
  rcases le_total x y with h | h <;> simp [h, Nat.pow_le_pow_right (by omega : 0 < 2) h]

private lemma foldr_pow2_eq (f : ℕ → ℕ) (xs : List ℕ) :
    xs.foldr (fun r acc ↦ max (2 ^ f r) acc) 1 =
      2 ^ (xs.foldr (fun r acc ↦ max (f r) acc) 0) := by
  induction xs with | nil => simp | cons x xs ih => simp only [List.foldr_cons, ih, max_pow2]

private lemma mem_le_foldr_max (f : ℕ → ℕ) {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    f x ≤ xs.foldr (fun r acc ↦ max (f r) acc) 0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private lemma cycleLen_dvd_of_block_bound {ℓ M : ℕ} (a : Bool) (w u : Fin ℓ → Bool)
    (hblk : ∀ p : Fin ℓ, w p = a →
      ∃ l r : ℕ, l ≤ p.val ∧ p.val < r ∧ r ≤ ℓ ∧
        (l = 0 ∨ ∃ hl : l < ℓ, w ⟨l, hl⟩ = !a) ∧
        (∀ q : Fin ℓ, l < q.val → q.val < r → w q = a) ∧ Nat.clog 2 (r - l) ≤ M) :
    cycleLen a w u ∣ 2 ^ M := by
  refine cycleLen_dvd_of_basisWord a w u fun p _ ↦ ?_; cases hwp : w p == a
  · have hnot : w p = !a := by cases a <;> cases h : w p <;> simp_all
    have hS : S a w (basisWord p) = basisWord p := by simpa [hnot] using S_basisWord_not_self w p
    rw [show cycleLen a w (basisWord p) = 1 from
      Nat.eq_one_of_dvd_one ((cycleLen_dvd_iff a w (basisWord p)).mpr (by simpa using hS))]
    exact one_dvd _
  · rcases hblk p (by simpa using hwp) with ⟨l, r, hlp, hpr, hrℓ, hhead, htail, hclog⟩
    exact (cycleLen_basisWord_block_dvd a w (by omega) hrℓ
      (hhead.imp id fun ⟨_, hw⟩ ↦ hw) htail hlp hpr).trans (Nat.pow_dvd_pow 2 hclog)

private lemma block_append_shift_eq {w xs ys : List Bool} (hW : w = xs ++ ys) {a b : Bool}
    {l r L : ℕ} (hxs : xs.length = L) (hlr : l < r) (hr : r ≤ ys.length)
    (hhead : ∃ hl : l < ys.length, ofList ys ⟨l, hl⟩ = b)
    (htail : ∀ q : Fin ys.length, l < q.val → q.val < r → ofList ys q = a) :
    L + r ≤ w.length ∧ (∃ hl' : L + l < w.length, ofList w ⟨L + l, hl'⟩ = b) ∧
      (∀ q : Fin w.length, L + l < q.val → q.val < L + r → ofList w q = a) := by
  subst hW hxs; refine ⟨by simp [hr], ⟨by simp; omega, ?_⟩, fun q hq1 hq2 ↦ ?_⟩
  · rw [ofList_append_right (by dsimp; omega)]
    rcases hhead with ⟨hl, hw⟩; convert hw using 2; ext; dsimp; omega
  · rw [ofList_append_right (by omega)]
    exact htail ⟨q.val - xs.length, by have := q.isLt; simp at this; omega⟩
      (by dsimp; omega) (by dsimp; omega)

private lemma prefix_two_runs_block {w : List Bool} {b₁ b₂ : ℕ} {c₁ c₂ : Bool} {ys : List Bool}
    (hW : w = (List.replicate b₁ c₁ ++ List.replicate b₂ c₂) ++ ys) (hb₁ : 1 ≤ b₁) :
    (∃ hl : b₁ - 1 < w.length, ofList w ⟨b₁ - 1, hl⟩ = c₁) ∧
    (∀ q : Fin w.length, b₁ - 1 < q.val → q.val < b₁ + b₂ → ofList w q = c₂) := by
  subst hW; refine ⟨⟨by simp; omega, ?_⟩, fun q hql hqr ↦ ?_⟩
  · rw [ofList_append_left (by simp; omega), ofList_append_left (by simp; omega)]
    simp [ofList_apply]
  · rw [ofList_append_left (by simp; omega), ofList_append_right (by simp; omega)]
    simp [ofList_apply]

private lemma oppositeWord_block_a (a : Bool) {js is : List ℕ} (hlen : js.length = is.length)
    (hjs : ∀ j ∈ js, 1 ≤ j) (p : Fin (oppositeWord a js is).length)
    (hp : ofList (oppositeWord a js is) p = a) :
    ∃ l r : ℕ, l < p.val ∧ p.val < r ∧ r ≤ (oppositeWord a js is).length ∧
      (∃ hl : l < (oppositeWord a js is).length, ofList (oppositeWord a js is) ⟨l, hl⟩ = !a) ∧
      (∀ q : Fin (oppositeWord a js is).length, l < q.val → q.val < r →
        ofList (oppositeWord a js is) q = a) ∧ ∃ x ∈ is, r - l = x + 1 := by
  induction js generalizing is with
  | nil => exact Fin.elim0 (by simpa using p)
  | cons j js ih =>
    cases is with | nil => simp at hlen | cons i is =>
      have hj1 : 1 ≤ j := hjs j List.mem_cons_self
      have hW : oppositeWord a (j :: js) (i :: is) =
          (List.replicate j (!a) ++ List.replicate i a) ++ oppositeWord a js is := rfl
      have hp_eq := hp; rw [ofList_eq_of_eq hW p] at hp_eq
      by_cases hpji : p.val < j + i
      · rw [ofList_append_left (by simp [hpji])] at hp_eq
        by_cases hpj : p.val < j
        · rw [ofList_append_left (by simp [hpj])] at hp_eq
          cases a <;> simp [ofList_apply] at hp_eq
        · have hpre := prefix_two_runs_block hW hj1
          exact ⟨j - 1, j + i, by omega, hpji, by simp [hW], hpre.1, hpre.2,
            i, List.mem_cons_self, by omega⟩
      · rw [ofList_append_right (by simp; omega)] at hp_eq
        rcases ih (by simpa using hlen) (fun x hx ↦ hjs x (List.mem_cons_of_mem _ hx)) _ hp_eq
          with ⟨l, r, hlp, hpr, hrℓ, hhead, htail, x, hx, hsub⟩
        simp only [List.length_append, List.length_replicate] at hlp hpr
        have hsh := block_append_shift_eq hW
          (by simp : (List.replicate j (!a) ++ List.replicate i a).length = j + i)
          (by omega : l < r) hrℓ hhead htail
        exact ⟨j + i + l, j + i + r, by omega, by omega, hsh.1, hsh.2.1, hsh.2.2,
          x, List.mem_cons_of_mem _ hx, by omega⟩

private lemma sameWord_block_not (a : Bool) (iTop : ℕ) {js is : List ℕ}
    (hiTop : 1 ≤ iTop) (hlen : js.length = is.length) (his : ∀ i ∈ is, 1 ≤ i)
    (p : Fin (sameWord a iTop js is).length) (hp : ofList (sameWord a iTop js is) p = !a) :
    ∃ l r : ℕ, l < p.val ∧ p.val < r ∧ r ≤ (sameWord a iTop js is).length ∧
      (∃ hl : l < (sameWord a iTop js is).length, ofList (sameWord a iTop js is) ⟨l, hl⟩ = a) ∧
      (∀ q : Fin (sameWord a iTop js is).length, l < q.val → q.val < r →
        ofList (sameWord a iTop js is) q = !a) ∧ ∃ y ∈ js, r - l = y + 1 := by
  induction js generalizing iTop is with
  | nil =>
    have h0 : sameWord a iTop [] is = List.replicate iTop a := by simp [sameWord_def]
    rw [ofList_eq_of_eq h0] at hp; cases a <;> simp [ofList_apply] at hp
  | cons j js ih =>
    cases is with | nil => simp at hlen | cons i is =>
      have hS : sameWord a iTop (j :: js) (i :: is) =
          (List.replicate iTop a ++ List.replicate j (!a)) ++ sameWord a i js is := by
        simp [sameWord_def, oppositeWord_cons, List.append_assoc]
      have hp_eq := hp; rw [ofList_eq_of_eq hS p] at hp_eq
      by_cases hp2 : p.val < iTop + j
      · rw [ofList_append_left (by simp [hp2])] at hp_eq
        by_cases hp1 : p.val < iTop
        · rw [ofList_append_left (by simp [hp1])] at hp_eq
          cases a <;> simp [ofList_apply] at hp_eq
        · have hpre := prefix_two_runs_block hS hiTop
          exact ⟨iTop - 1, iTop + j, by omega, hp2, by simp [hS], hpre.1, hpre.2,
            j, List.mem_cons_self, by omega⟩
      · rw [ofList_append_right (by simp; omega)] at hp_eq
        rcases ih i (his i List.mem_cons_self) (by simpa using hlen)
            (fun x hx ↦ his x (List.mem_cons_of_mem _ hx)) _ hp_eq
          with ⟨l, r, hlp, hpr, hrℓ, hhead, htail, y, hy, hsub⟩
        simp only [List.length_append, List.length_replicate] at hlp hpr
        have hsh := block_append_shift_eq hS
          (by simp : (List.replicate iTop a ++ List.replicate j (!a)).length = iTop + j)
          (by omega : l < r) hrℓ hhead htail
        exact ⟨iTop + j + l, iTop + j + r, by omega, by omega, hsh.1, hsh.2.1, hsh.2.2,
          y, List.mem_cons_of_mem _ hy, by omega⟩

/-- Lemma `\label{opposite}`: cycle-length upper bounds for `oppositeWord a (jTop :: js)
(iTop :: is)`. -/
theorem opposite_cycleLen_le (a : Bool) (jTop iTop : ℕ) (js is : List ℕ)
    (hjTop : 1 ≤ jTop) (hiTop : 1 ≤ iTop) (hlen : js.length = is.length)
    (hjs : ∀ j ∈ js, 1 ≤ j) (his : ∀ i ∈ is, 1 ≤ i) :
    (∀ u : Fin (oppositeWord a (jTop :: js) (iTop :: is)).length → Bool,
      cycleLen a (ofList (oppositeWord a (jTop :: js) (iTop :: is))) u ≤
        (iTop :: is).foldr (fun r acc ↦ max (2 ^ Nat.clog 2 (r + 1)) acc) 1) ∧
    (∀ u : Fin (oppositeWord a (jTop :: js) (iTop :: is)).length → Bool,
      cycleLen (!a) (ofList (oppositeWord a (jTop :: js) (iTop :: is))) u ≤
        max (2 ^ Nat.clog 2 jTop)
          (js.foldr (fun r acc ↦ max (2 ^ Nat.clog 2 (r + 1)) acc) 1)) := by
  have hjs_all : ∀ j ∈ jTop :: js, 1 ≤ j := fun j hj ↦
    (List.mem_cons.mp hj).elim (fun h ↦ h ▸ hjTop) (hjs j)
  constructor
  · intro u; rw [foldr_pow2_eq]
    refine Nat.le_of_dvd (Nat.pow_pos (by omega)) (cycleLen_dvd_of_block_bound a _ u fun p hp ↦ ?_)
    rcases oppositeWord_block_a a (by simpa using hlen) hjs_all p hp with
      ⟨l, r, hlp, hpr, hrℓ, hhead, htail, x, hx, hsub⟩
    exact ⟨l, r, hlp.le, hpr, hrℓ, Or.inr hhead, htail,
      by rw [hsub]; exact mem_le_foldr_max (fun r ↦ Nat.clog 2 (r + 1)) hx⟩
  · intro u; rw [foldr_pow2_eq, max_pow2]
    refine Nat.le_of_dvd (Nat.pow_pos (by omega))
      (cycleLen_dvd_of_block_bound (!a) _ u fun p hp ↦ ?_)
    have hsplit : oppositeWord a (jTop :: js) (iTop :: is) =
        List.replicate jTop (!a) ++ sameWord a iTop js is := by
      simp [sameWord_def, List.append_assoc]
    by_cases hpj : p.val < jTop
    · refine ⟨0, jTop, Nat.zero_le _, hpj, by simp [hsplit], Or.inl rfl, fun q _ hqr ↦ ?_,
        le_max_left _ _⟩
      rw [ofList_eq_of_eq hsplit, ofList_append_left (by simp [hqr])]; simp [ofList_apply]
    · have hp_eq := hp; rw [ofList_eq_of_eq hsplit, ofList_append_right (by simp; omega)] at hp_eq
      rcases sameWord_block_not a iTop hiTop hlen his _ hp_eq with
        ⟨l, r, hlp, hpr, hrℓ, ⟨hl, hw⟩, htail, y, hy, hsub⟩
      simp only [List.length_replicate] at hlp hpr
      have hsh := block_append_shift_eq hsplit (by simp : (List.replicate jTop (!a)).length = jTop)
        (by omega : l < r) hrℓ ⟨hl, by simpa using hw⟩ htail
      refine ⟨jTop + l, jTop + r, by omega, by omega, hsh.1,
        Or.inr (by rcases hsh.2.1 with ⟨hl', hw'⟩; exact ⟨hl', by simpa using hw'⟩),
        hsh.2.2, le_trans ?_ (le_max_right _ _)⟩
      rw [show jTop + r - (jTop + l) = y + 1 by omega]
      exact mem_le_foldr_max (fun r ↦ Nat.clog 2 (r + 1)) hy

/-- Lemma `\label{same}`: cycle-length upper bounds for `sameWord a iTop js is`. -/
theorem same_cycleLen_le (a : Bool) (iTop : ℕ) (js is : List ℕ)
    (hiTop : 1 ≤ iTop) (hlen : js.length = is.length)
    (hjs : ∀ j ∈ js, 1 ≤ j) (his : ∀ i ∈ is, 1 ≤ i) :
    (∀ u : Fin (sameWord a iTop js is).length → Bool,
      cycleLen a (ofList (sameWord a iTop js is)) u ≤
        max (2 ^ Nat.clog 2 iTop)
          (is.foldr (fun r acc ↦ max (2 ^ Nat.clog 2 (r + 1)) acc) 1)) ∧
    (∀ u : Fin (sameWord a iTop js is).length → Bool,
      cycleLen (!a) (ofList (sameWord a iTop js is)) u ≤
        js.foldr (fun r acc ↦ max (2 ^ Nat.clog 2 (r + 1)) acc) 1) := by
  constructor
  · intro u; rw [foldr_pow2_eq, max_pow2]
    refine Nat.le_of_dvd (Nat.pow_pos (by omega)) (cycleLen_dvd_of_block_bound a _ u fun p hp ↦ ?_)
    have hsplit : sameWord a iTop js is = List.replicate iTop a ++ oppositeWord a js is := rfl
    by_cases hpi : p.val < iTop
    · refine ⟨0, iTop, Nat.zero_le _, hpi, by simp [hsplit], Or.inl rfl, fun q _ hqr ↦ ?_,
        le_max_left _ _⟩
      rw [ofList_eq_of_eq hsplit, ofList_append_left (by simp [hqr])]; simp [ofList_apply]
    · have hp_eq := hp; rw [ofList_eq_of_eq hsplit, ofList_append_right (by simp; omega)] at hp_eq
      rcases oppositeWord_block_a a hlen hjs _ hp_eq with
        ⟨l, r, hlp, hpr, hrℓ, hhead, htail, x, hx, hsub⟩
      simp only [List.length_replicate] at hlp hpr
      have hsh := block_append_shift_eq hsplit (by simp : (List.replicate iTop a).length = iTop)
        (by omega : l < r) hrℓ hhead htail
      refine ⟨iTop + l, iTop + r, by omega, by omega, hsh.1, Or.inr hsh.2.1, hsh.2.2,
        le_trans ?_ (le_max_right _ _)⟩
      rw [show iTop + r - (iTop + l) = x + 1 by omega]
      exact mem_le_foldr_max (fun r ↦ Nat.clog 2 (r + 1)) hx
  · intro u; rw [foldr_pow2_eq]
    refine Nat.le_of_dvd (Nat.pow_pos (by omega))
      (cycleLen_dvd_of_block_bound (!a) _ u fun p hp ↦ ?_)
    rcases sameWord_block_not a iTop hiTop hlen his p hp with
      ⟨l, r, hlp, hpr, hrℓ, ⟨hl, hhead⟩, htail, y, hy, hsub⟩
    exact ⟨l, r, hlp.le, hpr, hrℓ, Or.inr ⟨hl, by simpa using hhead⟩, htail,
      by rw [hsub]; exact mem_le_foldr_max (fun r ↦ Nat.clog 2 (r + 1)) hy⟩

private lemma replicate_isInfix_of_forall {w : List Bool} {a : Bool} {L R : ℕ}
    (hLR : L ≤ R) (hR : R ≤ w.length)
    (h : ∀ j : Fin w.length, L ≤ j.val → j.val < R → ofList w j = a) :
    List.replicate (R - L) a <:+: w := by
  have hsub : (w.drop L).take (R - L) = List.replicate (R - L) a := by
    apply List.ext_getElem (by simp; omega); intro i _ h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
    simpa [ofList_apply] using h ⟨L + i, by simp at h2; omega⟩ (by dsimp; omega)
      (by dsimp; simp at h2; omega)
  refine ⟨w.take L, w.drop R, ?_⟩
  rw [← hsub, List.append_assoc,
    show (w.drop L).take (R - L) ++ w.drop R = w.drop L by
      rw [show w.drop R = (w.drop L).drop (R - L) by rw [List.drop_drop, Nat.add_sub_cancel' hLR],
        List.take_append_drop], List.take_append_drop]

/-- Divisibility form of Corollary `\label{upper-bound}`: if `k = 2 ^ m` and `a^k` is not a
factor of `w`, then every cycle length of `S_a(w)` divides `k`. -/
theorem cycleLen_dvd_of_not_isInfix (a : Bool) (w : List Bool) {k : ℕ}
    (hk : ∃ m : ℕ, k = 2 ^ m) (hfac : ¬ IsFactor (List.replicate k a) w)
    (u : Fin w.length → Bool) : cycleLen a (ofList w) u ∣ k := by
  rcases hk with ⟨m, rfl⟩
  refine cycleLen_dvd_of_block_bound a (ofList w) u fun p hp ↦ ?_
  let snot := Finset.univ.filter (fun j : Fin w.length ↦ j.val < p.val ∧ ofList w j = !a)
  have hrun_of : ∀ lStart : ℕ, (∀ j ∈ snot, j.val < lStart) →
      ∀ j : Fin w.length, lStart ≤ j.val → j.val < p.val + 1 → ofList w j = a := by
    intro lStart hmax j hj1 hj2; by_cases hjp : j = p
    · rwa [hjp]
    · cases hja : ofList w j == a
      · have hjnot : ofList w j = !a := by cases a <;> cases h : ofList w j <;> simp_all
        have := hmax j (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_of_le_of_ne (by omega) (fun heq ↦ hjp (Fin.ext heq)), hjnot⟩)
        omega
      · simpa using hja
  have hlt_of : ∀ lStart ≤ p.val + 1,
      (∀ j : Fin w.length, lStart ≤ j.val → j.val < p.val + 1 → ofList w j = a) →
      (p.val + 1) - lStart < 2 ^ m := by
    intro lStart hle hrun; by_contra hge; push Not at hge; apply hfac; rw [isFactor_iff]
    exact List.IsInfix.trans
      (List.IsPrefix.isInfix ⟨List.replicate ((p.val + 1) - lStart - 2 ^ m) a,
        by rw [← List.replicate_add, Nat.add_sub_cancel' hge]⟩)
      (replicate_isInfix_of_forall hle p.isLt hrun)
  by_cases hne : snot.Nonempty
  · let q₀ := snot.max' hne; have hq₀ := Finset.mem_filter.mp (snot.max'_mem hne)
    have hrun := hrun_of (q₀.val + 1) fun j hj ↦ Nat.lt_succ_of_le (snot.le_max' j hj)
    have hlt := hlt_of (q₀.val + 1) (Nat.le_succ_of_le hq₀.2.1) hrun
    exact ⟨q₀.val, p.val + 1, hq₀.2.1.le, by omega, p.isLt, Or.inr ⟨q₀.isLt, hq₀.2.2⟩,
      hrun, (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)⟩
  · have hrun := hrun_of 0 fun j hj ↦ absurd ⟨j, hj⟩ hne
    have hlt := hlt_of 0 (Nat.zero_le _) hrun
    exact ⟨0, p.val + 1, Nat.zero_le _, by omega, p.isLt, Or.inl rfl,
      fun q _ h2 ↦ hrun q (Nat.zero_le _) h2, (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)⟩

/-- Corollary `\label{upper-bound}`: if `k` is a power of `2` and `a^k` is not a factor of `w`,
then every cycle of `S_a(w)` has length at most `k`. -/
theorem cycleLen_le_of_not_isInfix (a : Bool) (w : List Bool) {k : ℕ}
    (hk : ∃ m : ℕ, k = 2 ^ m) (hfac : ¬ IsFactor (List.replicate k a) w)
    (u : Fin w.length → Bool) : cycleLen a (ofList w) u ≤ k := by
  rcases hk with ⟨m, rfl⟩
  exact Nat.le_of_dvd (Nat.pow_pos (by omega)) (cycleLen_dvd_of_not_isInfix a w ⟨m, rfl⟩ hfac u)

/-! ### Long-prefix criterion -/

private lemma list_ofFn_finCases {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    List.ofFn (Fin.cases b u) = b :: List.ofFn u := by
  apply List.ext_getElem (by simp); intro i h1 _
  cases i with | zero => simp [Fin.cases_zero] | succ i =>
    have hi : i < n := by simp only [List.length_ofFn] at h1; exact Nat.succ_lt_succ_iff.mp h1
    rw [List.getElem_ofFn,
      show (⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (n + 1)) = Fin.succ ⟨i, hi⟩ from rfl,
      Fin.cases_succ]; simp

private lemma orbit_walk_to {ℓ : ℕ} (w u₀ : Fin ℓ → Bool) {goal : ℕ} (hgoal : goal < ℓ) :
    ∀ d : ℕ, ∀ v ∈ orbit w u₀, ∀ hlt : goal + d < ℓ,
      (∀ j : Fin ℓ, j.val < goal + d → v j = false) → v ⟨goal + d, hlt⟩ = true →
      ∃ u'' ∈ orbit w u₀,
        (∀ j : Fin ℓ, j.val < goal → u'' j = false) ∧ u'' ⟨goal, hgoal⟩ = true := by
  intro d; induction d with
  | zero => intro v hv _ hz ht; exact ⟨v, hv, hz, by simpa using ht⟩
  | succ d ih =>
    intro v hv hlt hz ht
    have hstep := S_prefix_zero_one w v (i := goal + d + 1) hlt (by omega) hz ht
    refine ih (S (w ⟨goal + d + 1, hlt⟩) w v) (S_mem_orbit _ hv) (by omega)
      (fun j hj ↦ hstep.1 j (by omega)) ?_
    convert hstep.2 using 2; ext; simp

private lemma long_prefix_aux (w : List Bool) (a : Bool) {k : ℕ}
    (hk : ∃ m : ℕ, k = 2 ^ m) (hfac : ¬ IsFactor (List.replicate k a) w)
    (U : Fin (k + (w.length + 1)) → Bool) (a_fix : Bool)
    (hS : S a_fix (Fin.append (constWord k a) (ofList ((!a) :: w))) U = U)
    (hT : T a_fix (Fin.append (constWord k a) (ofList ((!a) :: w))) U = false)
    (u'' : Fin (k + (w.length + 1)) → Bool)
    (hu''_orb : u'' ∈ orbit (Fin.append (constWord k a) (ofList ((!a) :: w))) U)
    (hu''_lt : ∀ j : Fin (k + (w.length + 1)), j.val < k - 1 → u'' j = false)
    (hu''_eq : u'' ⟨k - 1,
      by have hk1 : 1 ≤ k := let ⟨m, hm⟩ := hk; hm ▸ Nat.one_le_two_pow; omega⟩ = true) :
    PropertyQ (Fin.append (constWord k a) (ofList ((!a) :: w))) U := by
  have hk1 : 1 ≤ k := let ⟨m, hm⟩ := hk; hm ▸ Nat.one_le_two_pow
  let W_suf : Fin (w.length + 1) → Bool := ofList ((!a) :: w)
  let W : Fin (k + (w.length + 1)) → Bool := Fin.append (constWord k a) W_suf
  let u''_suf : Fin (w.length + 1) → Bool := fun t ↦ u'' ⟨k + t.val, by omega⟩
  have hu''_split : u'' = wordXor (Fin.append unitLast (allZero (w.length + 1)))
      (Fin.append (allZero k) u''_suf) := by
    ext i; rw [wordXor_apply]; by_cases hik : i.val < k
    · rw [append_apply_lt _ _ _ hik, append_apply_lt _ _ _ hik, unitLast_apply, allZero_apply,
        Bool.xor_false]
      by_cases hi1 : i.val + 1 = k
      · rw [decide_eq_true hi1, show i = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega), hu''_eq]
      · rw [decide_eq_false hi1, hu''_lt i (by omega)]
    · rw [append_apply_ge _ _ _ (by omega), append_apply_ge _ _ _ (by omega), allZero_apply,
        Bool.false_xor]; dsimp only [u''_suf]; congr 1; ext; dsimp; omega
  have hW_step : ∀ n : ℕ, (S a W)^[n] u'' =
      wordXor (Fin.append ((S a (constWord k a))^[n] unitLast) (allZero (w.length + 1)))
        (Fin.append (allZero k) ((S a W_suf)^[n] u''_suf)) := fun n ↦ by
    rw [hu''_split, S_iterate_wordXor, S_iterate_prefix_block,
      S_iterate_suffix_block a (constWord k a) W_suf u''_suf (Or.inr ⟨by omega, by simp [W_suf]⟩)]
  have hnfac_suf : ¬ IsFactor (List.replicate k a) ((!a) :: w) := by
    intro ⟨s, t, hst⟩; apply hfac; rw [isFactor_iff]; cases s with
    | nil =>
      rw [List.nil_append] at hst
      have h0 : (List.replicate k a ++ t)[0]'(by simp; omega) = ((!a) :: w)[0]'(by simp) := by
        simp [hst]
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate,
        List.getElem_cons_zero] at h0; cases a <;> simp at h0
    | cons c s => rw [List.cons_append] at hst; exact ⟨s, t, (List.cons.inj hst).2⟩
  rcases hk with ⟨m, rfl⟩
  refine imp_suff_cond_propertyQ (by omega) W U a_fix a
    (by dsimp only [W]; rw [append_apply_lt _ _ _ (by dsimp; omega), constWord_apply])
    hS hT ⟨⟨u'', hu''_orb⟩, ?_⟩
  rw [firstOneCountInCycle_eq_cycleFirstOnes]
  exact odd_cycleFirstOnes_prefix_block a W W_suf u'' u''_suf hu''_split hW_step
    (cycleLen_dvd_of_not_isInfix a ((!a) :: w) ⟨m, rfl⟩ hnfac_suf u''_suf)

/-- Theorem `\label{long-prefix}` (general form): if `k` is a power of `2`, `a^k` is not a
factor of `w`, `u ≠ 0^{|w|}`, `S_b(w)(u) = u`, and `T_b(w)(u) = 0`, then `(a^k !a w, 0^{k+1} u)`
satisfies *Property Q*. -/
theorem long_prefix_propertyQ (w : List Bool) (a : Bool) {k : ℕ}
    (hk : ∃ m : ℕ, k = 2 ^ m) (hfac : ¬ IsFactor (List.replicate k a) w)
    (u : Fin w.length → Bool) (hu : u ≠ allZero w.length) (b : Bool)
    (hS : S b (ofList w) u = u) (hT : T b (ofList w) u = false) :
    let w' := List.replicate k a ++ [!a] ++ w
    let u' := List.replicate (k + 1) false ++ List.ofFn u
    PropertyQ (ofList w') (ofList u' ∘ Fin.cast (by simp [w', u']; omega)) := by
  intro w' u'
  have hk1 : 1 ≤ k := let ⟨m, hm⟩ := hk; hm ▸ Nat.one_le_two_pow
  have hdim : k + (w.length + 1) = w'.length := by simp [w']
  have hu'_len : w'.length = u'.length := by simp [w', u']; omega
  let W_suf : Fin (w.length + 1) → Bool := ofList ((!a) :: w)
  let W : Fin (k + (w.length + 1)) → Bool := Fin.append (constWord k a) W_suf
  let U : Fin (k + (w.length + 1)) → Bool := Fin.append (allZero k) (Fin.cases false u)
  have hU_le : ∀ p : Fin (k + (w.length + 1)), p.val ≤ k → U p = false := fun p hp ↦ by
    dsimp only [U]; by_cases hpk : p.val < k
    · rw [append_apply_lt _ _ _ hpk, allZero_apply]
    · rw [append_apply_ge _ _ _ (by omega),
        show (⟨p.val - k, by omega⟩ : Fin (w.length + 1)) = 0 from Fin.ext (by dsimp; omega)]
      exact Fin.cases_zero
  have hU_gt : ∀ (p : Fin (k + (w.length + 1))) (hp : k + 1 ≤ p.val),
      U p = u ⟨p.val - (k + 1), by have := p.isLt; omega⟩ := fun p hp ↦ by
    dsimp only [U]; rw [append_apply_ge _ _ _ (by omega),
      show (⟨p.val - k, by omega⟩ : Fin (w.length + 1)) =
        Fin.succ ⟨p.val - (k + 1), by have := p.isLt; omega⟩ from Fin.ext (by dsimp; omega)]
    exact Fin.cases_succ _
  have hw'_eq : ofList w' = W ∘ Fin.cast hdim.symm :=
    ofList_cast_eq_of_list_ofFn rfl hdim (by
      dsimp only [w', W, W_suf]
      rw [list_ofFn_append, list_ofFn_constWord, list_ofFn_ofList, List.append_assoc]; rfl)
  have hu'_eq : ofList u' ∘ Fin.cast hu'_len = U ∘ Fin.cast hdim.symm :=
    ofList_cast_eq_of_list_ofFn hu'_len hdim (by
      dsimp only [u', U]; rw [list_ofFn_append, list_ofFn_allZero, list_ofFn_finCases,
        show List.replicate (k + 1) false = List.replicate k false ++ [false] from
          List.replicate_succ', List.append_assoc]; rfl)
  have hST : S b W U = U ∧ T b W U = false := by
    rw [S_eq_self_and_T_eq_false_iff]; intro p hp
    by_cases hp_le : p.val ≤ k
    · exact absurd (hU_le p hp_le ▸ hp) Bool.false_ne_true
    · have hp_gt : k + 1 ≤ p.val := by omega
      rw [hU_gt p hp_gt] at hp
      have hw_eq := (S_eq_self_and_T_eq_false_iff b (ofList w) u).mp ⟨hS, hT⟩
        ⟨p.val - (k + 1), by have := p.isLt; omega⟩ hp
      dsimp only [W, W_suf]; rw [append_apply_ge _ _ _ (by omega), ofList_apply, Fin.getElem_fin]
      simpa [ofList_apply, show p.val - k = (p.val - (k + 1)) + 1 by omega] using hw_eq
  let posSet := Finset.univ.filter (fun j : Fin w.length ↦ u j = true)
  have hpos_ne : posSet.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; apply hu; ext j
    cases huj : u j
    · simp [allZero_apply]
    · have hm : j ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj⟩
      rw [hem] at hm; simp at hm
  let r₀ := posSet.min' hpos_ne
  have hU_lt : ∀ j : Fin (k + (w.length + 1)), j.val < (k - 1) + (r₀.val + 2) → U j = false :=
    fun j hj ↦ by
    by_cases hjk : j.val ≤ k
    · exact hU_le j hjk
    · have hj_gt : k + 1 ≤ j.val := by omega
      rw [hU_gt j hj_gt]
      cases hur : u ⟨j.val - (k + 1), by have := j.isLt; omega⟩
      · rfl
      · have hle := posSet.min'_le ⟨j.val - (k + 1), by have := j.isLt; omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur⟩)
        change r₀.val ≤ j.val - (k + 1) at hle; omega
  have hU_eq : U ⟨(k - 1) + (r₀.val + 2), by have := r₀.isLt; omega⟩ = true := by
    rw [hU_gt _ (by dsimp; omega)]
    convert (Finset.mem_filter.mp (posSet.min'_mem hpos_ne)).2 using 2; ext; dsimp; omega
  obtain ⟨u'', hu''_orb, hu''_lt, hu''_eq⟩ := orbit_walk_to W U (goal := k - 1) (by omega)
    (r₀.val + 2) U (self_mem_orbit W U) (by have := r₀.isLt; omega) hU_lt hU_eq
  rw [hw'_eq, hu'_eq, propertyQ_comp_cast hdim]
  exact long_prefix_aux w a hk hfac U b hST.1 hST.2 u'' hu''_orb hu''_lt hu''_eq

/-- Repaired first part of Theorem `\label{long-prefix}`: `(a^k !a w, 0^{k+|w|} 1)` satisfies
*Property Q* whenever `k` is a power of `2` and `a^k` is not a factor of `w` (including when
`w.length ≤ 1`). -/
theorem long_prefix_unitLast_propertyQ (w : List Bool) (a : Bool) {k : ℕ}
    (hk : ∃ m : ℕ, k = 2 ^ m) (hfac : ¬ IsFactor (List.replicate k a) w) :
    PropertyQ (ofList (List.replicate k a ++ [!a] ++ w)) unitLast := by
  have hk1 : 1 ≤ k := let ⟨m, hm⟩ := hk; hm ▸ Nat.one_le_two_pow
  cases hw : w.length with
  | zero =>
    have hwnil : w = [] := List.length_eq_zero_iff.mp hw; subst hwnil
    have hdim : k + (([] : List Bool).length + 1) =
        (List.replicate k a ++ [!a] ++ []).length := by simp
    let W : Fin (k + (([] : List Bool).length + 1)) → Bool :=
      Fin.append (constWord k a) (ofList ((!a) :: []))
    have hW_eq : ofList (List.replicate k a ++ [!a] ++ []) = W ∘ Fin.cast hdim.symm :=
      ofList_cast_eq_of_list_ofFn rfl hdim (by
        dsimp only [W]
        rw [list_ofFn_append, list_ofFn_constWord, list_ofFn_ofList, List.append_nil])
    have hU_eq : (unitLast : Fin (List.replicate k a ++ [!a] ++ []).length → Bool) =
        (unitLast : Fin (k + (([] : List Bool).length + 1)) → Bool) ∘ Fin.cast hdim.symm := by
      ext i; simp [unitLast_apply]
    have hST : S a W unitLast = unitLast ∧ T a W unitLast = false := by
      rw [S_eq_self_and_T_eq_false_iff]; intro j hj; rw [unitLast_apply, decide_eq_true_eq] at hj
      have hjk : j.val = k := by simp at hj ⊢; omega
      dsimp only [W]; rw [append_apply_ge _ _ _ (by omega)]; simp [hjk]
    obtain ⟨u'', hu''_orb, hu''_lt, hu''_eq⟩ :=
      orbit_walk_to W unitLast (goal := k - 1) (by omega) 1 unitLast (self_mem_orbit W unitLast)
        (by simp; omega) (fun j hj ↦ by simp [unitLast_apply]; omega)
        (by simp [unitLast_apply]; omega)
    rw [hW_eq, hU_eq, propertyQ_comp_cast hdim]
    exact long_prefix_aux [] a hk hfac unitLast a hST.1 hST.2 u'' hu''_orb hu''_lt hu''_eq
  | succ m =>
    have hw_pos : 1 ≤ w.length := by omega
    let b := !(w[w.length - 1]'(by omega))
    have hST : S b (ofList w) unitLast = unitLast ∧ T b (ofList w) unitLast = false := by
      rw [S_eq_self_and_T_eq_false_iff]; intro j hj; rw [unitLast_apply, decide_eq_true_eq] at hj
      simp [b, ofList_apply, Fin.getElem_fin, show j.val = w.length - 1 by omega]
    have hne : (unitLast : Fin w.length → Bool) ≠ allZero w.length := fun h ↦ by
      have := congr_fun h ⟨w.length - 1, by omega⟩
      simp [unitLast_apply, allZero_apply, Nat.sub_add_cancel hw_pos] at this
    have hQ := long_prefix_propertyQ w a hk hfac unitLast hne b hST.1 hST.2
    have hunit : (unitLast : Fin (List.replicate k a ++ [!a] ++ w).length → Bool) =
        ofList (List.replicate (k + 1) false ++ List.ofFn (unitLast (ℓ := w.length))) ∘
          Fin.cast (by simp; omega) := by
      refine (ofList_cast_eq_of_list_ofFn (by simp; omega)
        (rfl : (List.replicate k a ++ [!a] ++ w).length = _) ?_).symm
      rw [list_ofFn_unitLast hw_pos,
        list_ofFn_unitLast (ℓ := (List.replicate k a ++ [!a] ++ w).length) (by simp; omega),
        ← List.append_assoc, ← List.replicate_add]
      congr 2; simp; omega
    rw [hunit]; exact hQ

/-- Repaired first part of Theorem `\label{long-prefix}` for *Property P*: `a^k !a w` satisfies
*Property P* whenever `k` is a power of `2` and `a^k` is not a factor of `w`. -/
theorem long_prefix_propertyP (w : List Bool) (a : Bool) {k : ℕ}
    (hk : ∃ m : ℕ, k = 2 ^ m) (hfac : ¬ IsFactor (List.replicate k a) w) :
    PropertyP (List.replicate k a ++ [!a] ++ w) := by
  have hP := propertyP_of_propertyQ_unitLast (by simp; omega) _
    (long_prefix_unitLast_propertyQ w a hk hfac)
  rwa [list_ofFn_ofList] at hP

/-! ### Compiling `README.md#formalization-notes` counterexamples -/

private lemma not_propertyP_three_false : ¬ PropertyP [false, false, false] := by
  rw [show ([false, false, false] : List Bool) = List.replicate 3 false from rfl,
    one_run_propertyP false (by omega : 2 ≤ 3)]
  rintro ⟨m, hm⟩; rcases le_or_gt m 1 with hm1 | hm2
  · have : 2 ^ m ≤ 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl <;> norm_num
    omega
  · have : 4 ≤ 2 ^ m := (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by omega) hm2
    omega

/-- Counterexample showing Theorem `\label{imp-suff-cond}` fails without the hypothesis `b = w_1`:
for `w = 000`, `u = 001`, `a = 1`, `b = 1`, `S_a(w)(u) = u`, `T_a(w)(u) = 0`, and the cycle of
`S_b(w)` containing `S_{00}(w)(u) = 101` has `1` (odd) word starting with `1`, yet neither
`(w, u)` satisfies *Property Q* nor `w` satisfies *Property P*. -/
theorem errata_imp_suff_cond_counterexample :
    let w : Fin 3 → Bool := constWord 3 false
    let u : Fin 3 → Bool := unitLast
    S true w u = u ∧ T true w u = false ∧
      (∃ u' : orbit w u, Odd (firstOneCountInCycle (by omega) true w u u')) ∧
      ¬ PropertyQ w u ∧ ¬ PropertyP (List.ofFn w) := by
  intro w u
  have hST : S true w u = u ∧ T true w u = false :=
    (S_eq_self_and_T_eq_false_iff true w u).mpr fun j _ ↦ by simp [w, constWord_apply]
  let u' : orbit w u := ⟨SWord [false, false] w u, SWord_mem_orbit w u [false, false]⟩
  have hu'0 : u'.1 ⟨0, by omega⟩ = true := by
    simp [u', SWord_cons, SWord_nil, S_apply, w, u, unitLast_apply, constWord_apply]
  have hcyc : firstOneCountInCycle (by omega) true w u u' = 1 := by
    rw [firstOneCountInCycle_eq_cycleFirstOnes, cycleFirstOnes_def]
    have hsing : sCycle true w u'.1 = {u'.1} := by
      ext x; rw [mem_sCycle, Finset.mem_singleton]
      exact ⟨fun ⟨n, hn⟩ ↦ by
        rw [← hn]; clear hn; induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih]; exact S_constWord_not false u'.1,
        fun hx ↦ ⟨0, hx.symm⟩⟩
    rw [hsing, Finset.filter_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hu'0 h,
      Finset.card_singleton]
  have hnotP : ¬ PropertyP (List.ofFn w) := by
    rw [list_ofFn_constWord]; exact not_propertyP_three_false
  exact ⟨hST.1, hST.2, ⟨u', by rw [hcyc]; exact odd_one⟩,
    fun hQ ↦ hnotP (propertyP_of_propertyQ_unitLast (by omega) w hQ), hnotP⟩

/-- Counterexample showing the literal `"In particular, w satisfies Property P"` sentence of
Theorem `\label{long-prefix}` fails: for `w = 000`, `a = 0`, `k = 4`, `k` is a power of `2` and
`0^4` is not a factor of `w`, yet `w` does not satisfy *Property P* (while `0^4 1 0^3` does). -/
theorem errata_long_prefix_counterexample :
    let w : List Bool := [false, false, false]
    let a : Bool := false
    let k : ℕ := 4
    (∃ m : ℕ, k = 2 ^ m) ∧ ¬ IsFactor (List.replicate k a) w ∧ ¬ PropertyP w ∧
      PropertyP (List.replicate k a ++ [!a] ++ w) := by
  intro w a k
  have hk : ∃ m : ℕ, k = 2 ^ m := ⟨2, rfl⟩
  have hfac : ¬ IsFactor (List.replicate k a) w := fun h ↦ by
    have hle := h.length_le; simp [k, w] at hle
  exact ⟨hk, hfac, not_propertyP_three_false, long_prefix_propertyP w a hk hfac⟩

/-- Counterexample showing the Remark after Theorem `\label{long-prefix}` fails at `r = 1`:
for `w = 01`, `u = 10`, and `b = 0`, `S_b(w)(u) = u` holds even though `u_1 = 1` and
`w_1 = 0 ≠ \overline{b}` (while `T_b(w)(u) = 1`). -/
theorem errata_S_eq_self_remark_counterexample :
    let w : Fin 2 → Bool := ![false, true]
    let u : Fin 2 → Bool := ![true, false]
    S false w u = u ∧ T false w u = true ∧ u ⟨0, by omega⟩ = true ∧
      w ⟨0, by omega⟩ ≠ !false := by
  intro w u
  refine ⟨(S_eq_self_iff (ℓ := 2) false w u).mpr fun j hj0 huj ↦ ?_,
    ?_, rfl, by decide⟩
  · rcases j with ⟨_ | _ | _, hj⟩
    · simp at hj0
    · simp [u] at huj
    · omega
  · rw [T_eq_of_pos (by omega)]
    rfl

end

end Papers.arxiv_2411_09819
