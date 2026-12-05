module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Pudwell, "On an Erdős-Szekeres Game",
   arXiv:2411.17875, https://arxiv.org/abs/2411.17875, DOI:
   https://doi.org/10.46298/dmtcs.14855. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import PaperLib.Combinatorics.PermutationPattern.RecordStatistics
public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns

/-!
# Seidenberg Pairs, Erdős–Szekeres Theorem, and the Two-Player Permutation Game

This module formalizes Sections 1 and 2 (with normal-play game rules from Section 7) of Lara
Pudwell, *On an Erdős-Szekeres Game* (`arXiv:2411.17875`, DMTCS vol. 27:1, 2026), under standard
Lean axioms:
1. Seidenberg pairs `seidenbergPair`, longest ending monotone subsequence lengths `incEndLen` and
   `decEndLen`, injectivity, the Erdős–Szekeres theorem, and sharpness of `(a - 1) * (b - 1)`.
2. One-entry extension `extendPerm`, quadrant sets `seidenbergShadedSet` / `seidenbergElimSet`,
   Proposition 1 (`prop_legal_moves_quadrant`), and the `π = 163425` benchmark.
3. Competitive misère and normal permutation games (`playTrace`, `gameEndTurn`, `PermStrategy`),
   the avoidance digraph `miserePermDigraph`, and P/N determinacy.

## Main declarations

- `Papers.arxiv_2411_17875.incEndLen`, `Papers.arxiv_2411_17875.decEndLen`,
  `Papers.arxiv_2411_17875.seidenbergPair`, `Papers.arxiv_2411_17875.seidenbergPair_injective`
- `Papers.arxiv_2411_17875.avoids_monotone_length_le`, `Papers.arxiv_2411_17875.erdos_szekeres`,
  `Papers.arxiv_2411_17875.erdos_szekeres_patternPerm`,
  `Papers.arxiv_2411_17875.exists_perm_avoids_monotone`
- `Papers.arxiv_2411_17875.extendPerm`, `Papers.arxiv_2411_17875.seidenbergShadedSet`,
  `Papers.arxiv_2411_17875.seidenbergElimSet`, `Papers.arxiv_2411_17875.IsQuadOpenEdgeAdj`,
  `Papers.arxiv_2411_17875.prop_legal_moves_quadrant`
- `Papers.arxiv_2411_17875.HasForbiddenMonotone`, `Papers.arxiv_2411_17875.PermPos`,
  `Papers.arxiv_2411_17875.PermStrategy`, `Papers.arxiv_2411_17875.playTrace`,
  `Papers.arxiv_2411_17875.gameEndTurn`
- `Papers.arxiv_2411_17875.PlayerOneWinsMisere`, `Papers.arxiv_2411_17875.PlayerTwoWinsMisere`,
  `Papers.arxiv_2411_17875.PlayerOneWinsNormal`, `Papers.arxiv_2411_17875.PlayerTwoWinsNormal`
- `Papers.arxiv_2411_17875.AvoidsPerm`, `Papers.arxiv_2411_17875.miserePermDigraph`,
  `Papers.arxiv_2411_17875.playerOneWinsMisere_iff_perm_isNPosition`,
  `Papers.arxiv_2411_17875.playerTwoWinsMisere_iff_perm_isPPosition`,
  `Papers.arxiv_2411_17875.playerOneWinsMisere_iff_not_playerTwoWinsMisere`

## Source correspondence

- `ESgame_final.tex`: Section 1 (`\label{T:ES}`, lines 50–78),
  Section 2 (`\label{P:legalmoves}`, Figures 1–2, lines 101–156), Section 7.1 (lines 1481–1489).

## Formalization Notes

None.
-/

@[expose] public section

open Function

namespace Papers.arxiv_2411_17875

/-! ### 1. Seidenberg pairs and the Erdős–Szekeres theorem -/

section SeidenbergAndErdosSzekeres

/-- Maximum element of a list of natural numbers (`0` on `[]`). -/
def listMaxNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

private lemma le_listMaxNat_of_mem {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → x ≤ listMaxNat l
  | _ :: _, hx => (List.mem_cons.mp hx).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hm ↦ (le_listMaxNat_of_mem hm).trans (le_max_right _ _)

private lemma listMaxNat_le_iff {b : ℕ} : ∀ {l : List ℕ}, listMaxNat l ≤ b ↔ ∀ x ∈ l, x ≤ b
  | [] => by simp [listMaxNat]
  | _ :: _ => by
    simp only [listMaxNat, max_le_iff, List.mem_cons, forall_eq_or_imp, listMaxNat_le_iff]

private lemma listMaxNat_map_eq_sup {α : Type*} (l : List α) [DecidableEq α] (f : α → ℕ) :
    listMaxNat (l.map f) = l.toFinset.sup f := by
  refine le_antisymm (listMaxNat_le_iff.mpr fun y hy ↦ ?_) (Finset.sup_le fun a ha ↦ ?_)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact Finset.le_sup (f := f) (List.mem_toFinset.mpr ha)
  · exact le_listMaxNat_of_mem (List.mem_map.mpr ⟨a, List.mem_toFinset.mp ha, rfl⟩)

/-- Fuel-bounded dynamic-programming helper for longest End-subsequences under a relation `R`. -/
def monoEndLenAux {n : ℕ} (R : Fin n → Fin n → Bool) : ℕ → Fin n → ℕ
  | 0, _ => 1
  | fuel + 1, i =>
    1 + listMaxNat (((List.finRange n).filter fun j ↦ decide (j < i) && R j i).map
      (monoEndLenAux R fuel))

private lemma monoEndLenAux_step {n : ℕ} (R : Fin n → Fin n → Bool) :
    ∀ (fuel : ℕ) (i : Fin n), i.val ≤ fuel →
      monoEndLenAux R (fuel + 1) i = monoEndLenAux R fuel i
  | 0, i, hi => by
    have h0 : ((List.finRange n).filter fun j ↦ decide (j < i) && R j i) = [] :=
      List.filter_eq_nil_iff.mpr fun j _ ↦ by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hj; have : j.val < i.val := hj; omega
    dsimp only [monoEndLenAux]; rw [h0]; rfl
  | fuel + 1, i, hi => by
    simp only [monoEndLenAux]; congr 2
    refine List.map_congr_left fun j hj ↦ ?_
    have hcond := (List.mem_filter.mp hj).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have : j.val < i.val := hcond.1
    exact monoEndLenAux_step R fuel j (by omega)

private lemma monoEndLenAux_eq_of_le {n : ℕ} (R : Fin n → Fin n → Bool) {i : Fin n} {fuel : ℕ}
    (h : i.val ≤ fuel) : monoEndLenAux R fuel i = monoEndLenAux R i.val i := by
  induction fuel, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (monoEndLenAux_step R k i hk).trans ih

private lemma monoEndLenAux_rec {n : ℕ} (R : Fin n → Fin n → Bool) (i : Fin n) :
    monoEndLenAux R i.val i =
      1 + (Finset.univ.filter fun j : Fin n ↦ j < i ∧ R j i = true).sup
        (fun j ↦ monoEndLenAux R j.val j) := by
  rw [← monoEndLenAux_step R i.val i le_rfl, monoEndLenAux]; congr 1
  have hmap : (((List.finRange n).filter fun j ↦ decide (j < i) && R j i).map
      (monoEndLenAux R i.val)) =
      ((List.finRange n).filter fun j ↦ decide (j < i) && R j i).map
        (fun j ↦ monoEndLenAux R j.val j) :=
    List.map_congr_left fun j hj ↦ by
      have hcond := (List.mem_filter.mp hj).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have : j.val < i.val := hcond.1
      exact monoEndLenAux_eq_of_le R (by omega)
  rw [hmap, listMaxNat_map_eq_sup]; congr 1; ext j; simp

/-- Length of the longest strictly increasing subsequence of `π : Equiv.Perm (Fin n)` ending at
position `i : Fin n`. -/
def incEndLen {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  monoEndLenAux (fun j k ↦ decide (π j < π k)) i.val i

/-- Recursive dynamic-programming characterization of `incEndLen`. -/
theorem incEndLen_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    incEndLen π i =
      1 + (Finset.univ.filter fun j : Fin n ↦ j < i ∧ π j < π i).sup (incEndLen π) := by
  change monoEndLenAux (fun j k ↦ decide (π j < π k)) i.val i = _
  rw [monoEndLenAux_rec]
  exact congrArg (1 + ·) (Finset.sup_congr (by ext j; simp) fun _ _ ↦ rfl)

/-- Length of the longest strictly decreasing subsequence of `π : Equiv.Perm (Fin n)` ending at
position `i : Fin n`. -/
def decEndLen {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  monoEndLenAux (fun j k ↦ decide (π k < π j)) i.val i

/-- Recursive dynamic-programming characterization of `decEndLen`. -/
theorem decEndLen_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    decEndLen π i =
      1 + (Finset.univ.filter fun j : Fin n ↦ j < i ∧ π i < π j).sup (decEndLen π) := by
  change monoEndLenAux (fun j k ↦ decide (π k < π j)) i.val i = _
  rw [monoEndLenAux_rec]
  exact congrArg (1 + ·) (Finset.sup_congr (by ext j; simp) fun _ _ ↦ rfl)

/-- Value complementation (`Fin.revPerm * π`) exchanges `decEndLen` and `incEndLen`. -/
theorem decEndLen_eq_incEndLen_revPerm_mul {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    decEndLen π i = incEndLen (Fin.revPerm * π) i := by
  induction i using (measure (Fin.val : Fin n → ℕ)).wf.induction with
  | h i ih =>
    rw [decEndLen_def, incEndLen_def]
    refine congrArg (1 + ·) (Finset.sup_congr ?_ fun j hj ↦ ih j (Finset.mem_filter.mp hj).2.1)
    ext j; simp [Equiv.Perm.mul_apply, Fin.rev_lt_rev]

@[simp, grind =] theorem incEndLen_revPerm_mul {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    incEndLen (Fin.revPerm * π) i = decEndLen π i :=
  (decEndLen_eq_incEndLen_revPerm_mul π i).symm

@[simp, grind =] theorem decEndLen_revPerm_mul {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    decEndLen (Fin.revPerm * π) i = incEndLen π i := by
  rw [decEndLen_eq_incEndLen_revPerm_mul]
  have hrev : (Fin.revPerm : Equiv.Perm (Fin n)) * (Fin.revPerm * π) = π := by
    ext x; simp [Equiv.Perm.mul_apply]
  rw [hrev]

/-- Every entry ends an increasing subsequence of length at least `1`. -/
theorem one_le_incEndLen {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : 1 ≤ incEndLen π i := by
  rw [incEndLen_def]; omega
/-- Every entry ends a decreasing subsequence of length at least `1`. -/
theorem one_le_decEndLen {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : 1 ≤ decEndLen π i := by
  rw [decEndLen_def]; omega

/-- If `i < j` and `π i < π j`, then `incEndLen π i < incEndLen π j`. -/
theorem incEndLen_lt_of_lt {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n}
    (hij : i < j) (hπ : π i < π j) : incEndLen π i < incEndLen π j := by
  rw [incEndLen_def π j]
  have := Finset.le_sup (s := Finset.univ.filter fun k : Fin n ↦ k < j ∧ π k < π j)
    (f := incEndLen π) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, hπ⟩)
  omega

/-- If `i < j` and `π j < π i`, then `decEndLen π i < decEndLen π j`. -/
theorem decEndLen_lt_of_gt {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n}
    (hij : i < j) (hπ : π j < π i) : decEndLen π i < decEndLen π j := by
  rw [decEndLen_eq_incEndLen_revPerm_mul, decEndLen_eq_incEndLen_revPerm_mul]
  exact incEndLen_lt_of_lt hij (by simpa [Equiv.Perm.mul_apply, Fin.rev_lt_rev] using hπ)

/-- Every entry with `2 ≤ incEndLen π i` has an immediate predecessor `j < i` with `π j < π i` and
`incEndLen π j + 1 = incEndLen π i`. -/
theorem exists_pred_incEndLen {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n}
    (h : 2 ≤ incEndLen π i) :
    ∃ j : Fin n, j < i ∧ π j < π i ∧ incEndLen π j + 1 = incEndLen π i := by
  set S := Finset.univ.filter fun j : Fin n ↦ j < i ∧ π j < π i
  have hdef : incEndLen π i = 1 + S.sup (incEndLen π) := incEndLen_def π i
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    rw [hemp] at hdef; change incEndLen π i = 1 + 0 at hdef; omega
  obtain ⟨j, hjS, hjsup⟩ := Finset.exists_mem_eq_sup S hne (incEndLen π)
  obtain ⟨_, hji, hπji⟩ := Finset.mem_filter.mp hjS
  exact ⟨j, hji, hπji, by omega⟩

/-- Every entry with `2 ≤ decEndLen π i` has an immediate predecessor `j < i` with `π i < π j` and
`decEndLen π j + 1 = decEndLen π i`. -/
theorem exists_pred_decEndLen {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n}
    (h : 2 ≤ decEndLen π i) :
    ∃ j : Fin n, j < i ∧ π i < π j ∧ decEndLen π j + 1 = decEndLen π i := by
  rw [decEndLen_eq_incEndLen_revPerm_mul] at h
  obtain ⟨j, hji, hπji, hlen⟩ := exists_pred_incEndLen h
  simp only [Equiv.Perm.mul_apply, incEndLen_revPerm_mul] at hπji hlen
  exact ⟨j, hji, Fin.rev_lt_rev.mp hπji, hlen⟩

/-- Position `i` has `decEndLen π i = 1` if and only if `i` is a left-to-right maximum of `π`. -/
@[simp, grind =] theorem decEndLen_eq_one_iff_isLeftToRightMaxAt {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : Fin n) : decEndLen π i = 1 ↔ π.IsLeftToRightMaxAt i := by
  rw [Equiv.Perm.isLeftToRightMaxAt_iff]
  refine ⟨fun h1 j hji ↦ ?_, fun hmax ↦ ?_⟩
  · rcases lt_trichotomy (π j) (π i) with hlt | heq | hgt
    · exact hlt
    · exact absurd (π.injective heq) hji.ne
    · have := decEndLen_lt_of_gt hji hgt; have := one_le_decEndLen π j; omega
  · have hemp : (Finset.univ.filter fun j : Fin n ↦ j < i ∧ π i < π j) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun ⟨hji, hgt⟩ ↦ not_lt_of_gt hgt (hmax j hji)
    rw [decEndLen_def, hemp, Finset.sup_empty]; rfl

/-- Position `i` has `incEndLen π i = 1` if and only if `i` is a left-to-right minimum of `π`. -/
@[simp, grind =]
theorem incEndLen_eq_one_iff_isLeftToRightMinAt {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    incEndLen π i = 1 ↔ π.IsLeftToRightMinAt i := by
  rw [← decEndLen_revPerm_mul, decEndLen_eq_one_iff_isLeftToRightMaxAt,
    ← Equiv.Perm.mem_lmaxSet_iff, Equiv.Perm.lmaxSet_revPerm_mul, Equiv.Perm.mem_lminSet_iff]

/-- Exact subsequence characterization of `incEndLen`: `k ≤ incEndLen π i` holds iff `k = 0` or
there is a strictly increasing position map `f : Fin k ↪o Fin n` ending at `i` on which `π` is
strictly increasing. -/
theorem le_incEndLen_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) (k : ℕ) :
    k ≤ incEndLen π i ↔
      k = 0 ∨ ∃ f : Fin k ↪o Fin n,
        (∀ a b : Fin k, a < b → π (f a) < π (f b)) ∧
          ∀ hk : 0 < k, f ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = i := by
  induction k generalizing i with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨fun _ ↦ .inr ?_, fun _ ↦ one_le_incEndLen π i⟩
      exact ⟨OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ i) (fun a b hab ↦ by omega),
        fun a b hab ↦ by omega, fun _ ↦ rfl⟩
    | succ m =>
      constructor
      · intro hle
        obtain ⟨j, hji, hπji, hjlen⟩ := exists_pred_incEndLen (π := π) (i := i) (by omega)
        rcases (ih j).mp (by omega) with h0 | ⟨g, hgmono, hgend⟩
        · omega
        · let lastM : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
          have hgm : g lastM = j := hgend (Nat.zero_lt_succ m)
          let fn : Fin (m + 2) → Fin n := Fin.lastCases i g
          have hfn_pos : StrictMono fn := by
            intro a b hab
            refine Fin.lastCases (motive := fun b ↦ ∀ a, a < b → fn a < fn b) ?_ ?_ b a hab
            · intro a ha
              rcases Fin.eq_castSucc_of_ne_last (Fin.ne_of_lt ha) with ⟨a', rfl⟩
              simp only [fn, Fin.lastCases_castSucc, Fin.lastCases_last]
              exact (g.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ a'.isLt))).trans_lt
                (hgm.trans_lt hji)
            · intro b' a hab'
              rcases Fin.eq_castSucc_of_ne_last
                (Fin.ne_of_lt (hab'.trans (Fin.castSucc_lt_last b'))) with ⟨a', rfl⟩
              simp only [fn, Fin.lastCases_castSucc]
              exact g.strictMono (Fin.castSucc_lt_castSucc_iff.mp hab')
          refine .inr ⟨OrderEmbedding.ofStrictMono fn hfn_pos, fun a b hab ↦ ?_, fun _ ↦ ?_⟩
          · refine Fin.lastCases
              (motive := fun b ↦ ∀ a, a < b → π (fn a) < π (fn b)) ?_ ?_ b a hab
            · intro a ha
              rcases Fin.eq_castSucc_of_ne_last (Fin.ne_of_lt ha) with ⟨a', rfl⟩
              simp only [fn, Fin.lastCases_castSucc, Fin.lastCases_last]
              rcases lt_or_eq_of_le
                (Fin.le_def.mpr (Nat.le_of_lt_succ a'.isLt) : a' ≤ lastM) with hlt | rfl
              · exact (hgmono a' lastM hlt).trans (hgm ▸ hπji)
              · exact hgm ▸ hπji
            · intro b' a hab'
              rcases Fin.eq_castSucc_of_ne_last
                (Fin.ne_of_lt (hab'.trans (Fin.castSucc_lt_last b'))) with ⟨a', rfl⟩
              simp only [fn, Fin.lastCases_castSucc]
              exact hgmono a' b' (Fin.castSucc_lt_castSucc_iff.mp hab')
          · change fn (Fin.last (m + 1)) = i; exact Fin.lastCases_last
      · rintro (h0 | ⟨f, hfmono, hfend⟩)
        · omega
        · let f' : Fin (m + 1) ↪o Fin n := Fin.castSuccOrderEmb.trans f
          let j : Fin n := f ⟨m, by omega⟩
          have hj_le : m + 1 ≤ incEndLen π j :=
            (ih j).mpr <| .inr ⟨f', fun a b hab ↦ hfmono a.castSucc b.castSucc hab, fun _ ↦ rfl⟩
          have hlast : f ⟨m + 1, by omega⟩ = i := hfend (Nat.zero_lt_succ _)
          have hlt_idx : (⟨m, by omega⟩ : Fin (m + 2)) < ⟨m + 1, by omega⟩ :=
            Fin.lt_def.mpr (Nat.lt_succ_self m)
          have hji : j < i := hlast ▸ f.strictMono hlt_idx
          have hπji : π j < π i := hlast ▸ hfmono _ _ hlt_idx
          have hlt_len : incEndLen π j < incEndLen π i := incEndLen_lt_of_lt hji hπji
          omega

/-- Exact subsequence characterization of `decEndLen`: `k ≤ decEndLen π i` holds iff `k = 0` or
there is a strictly increasing position map `f : Fin k ↪o Fin n` ending at `i` on which `π` is
strictly decreasing. -/
theorem le_decEndLen_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) (k : ℕ) :
    k ≤ decEndLen π i ↔
      k = 0 ∨ ∃ f : Fin k ↪o Fin n,
        (∀ a b : Fin k, a < b → π (f b) < π (f a)) ∧
          ∀ hk : 0 < k, f ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = i := by
  rw [decEndLen_eq_incEndLen_revPerm_mul, le_incEndLen_iff]
  simp [Equiv.Perm.mul_apply, Fin.rev_lt_rev]

/-- The Seidenberg pair `(a_i, d_i) = (incEndLen π i, decEndLen π i)` associated to position `i` of
`π : Equiv.Perm (Fin n)`. -/
def seidenbergPair {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ × ℕ :=
  (incEndLen π i, decEndLen π i)

theorem seidenbergPair_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    seidenbergPair π i = (incEndLen π i, decEndLen π i) := rfl

@[simp, grind =] theorem fst_seidenbergPair {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (seidenbergPair π i).1 = incEndLen π i := rfl
@[simp, grind =] theorem snd_seidenbergPair {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (seidenbergPair π i).2 = decEndLen π i := rfl

/-- Distinct positions of `π` have distinct Seidenberg pairs. -/
theorem seidenbergPair_injective {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Injective (seidenbergPair π) := by
  have hlt : ∀ {i j : Fin n}, i < j → seidenbergPair π i ≠ seidenbergPair π j := by
    intro i j hij heq
    obtain ⟨hinc, hdec⟩ := Prod.mk.inj heq
    rcases lt_or_gt_of_ne (π.injective.ne hij.ne) with hπ | hπ
    · exact (incEndLen_lt_of_lt hij hπ).ne hinc
    · exact (decEndLen_lt_of_gt hij hπ).ne hdec
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (hlt h)
  · exact h
  · exact absurd hij.symm (hlt h)

/-- `π : Equiv.Perm (Fin n)` contains the increasing pattern `I_a` (`0 < a`) if and only if some
position `i : Fin n` has `a ≤ incEndLen π i`. -/
theorem containsPattern_increasingPerm_iff {a n : ℕ} (ha : 0 < a) (π : Equiv.Perm (Fin n)) :
    π.ContainsPattern (PatternPerm.increasingPerm a ha) ↔ ∃ i : Fin n, a ≤ incEndLen π i := by
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨e, hiso⟩
    exact ⟨e ⟨a - 1, Nat.sub_lt ha Nat.one_pos⟩,
      (le_incEndLen_iff π _ a).mpr (.inr ⟨e, fun x y hxy ↦ (hiso x y).mpr hxy, fun _ ↦ rfl⟩)⟩
  · rintro ⟨i, hi⟩
    rcases (le_incEndLen_iff π i a).mp hi with rfl | ⟨f, hfmono, _⟩
    · exact absurd ha (Nat.lt_irrefl 0)
    · refine ⟨f, fun x y ↦ ?_⟩
      have hsm : StrictMono (fun z : Fin a ↦ π (f z)) := fun _ _ h ↦ hfmono _ _ h
      exact hsm.lt_iff_lt

/-- `π : Equiv.Perm (Fin n)` contains the decreasing pattern `J_b` (`0 < b`) if and only if some
position `i : Fin n` has `b ≤ decEndLen π i`. -/
theorem containsPattern_decreasingPerm_iff {b n : ℕ} (hb : 0 < b) (π : Equiv.Perm (Fin n)) :
    π.ContainsPattern (PatternPerm.decreasingPerm b hb) ↔ ∃ i : Fin n, b ≤ decEndLen π i := by
  have hcomp : PatternPerm.decreasingPerm b hb = (PatternPerm.increasingPerm b hb).complement :=
    (PatternPerm.complement_increasingPerm b hb).symm
  rw [hcomp, ← Equiv.Perm.containsPattern_revPerm_mul_iff,
    containsPattern_increasingPerm_iff hb (Fin.revPerm * π)]
  simp only [incEndLen_revPerm_mul]

/-- If `π : Equiv.Perm (Fin n)` avoids both `I_a` and `J_b` (`0 < a`, `0 < b`), then
`n ≤ (a - 1) * (b - 1)`. -/
theorem avoids_monotone_length_le {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (π : Equiv.Perm (Fin n))
    (hI : π.AvoidsPattern (PatternPerm.increasingPerm a ha))
    (hJ : π.AvoidsPattern (PatternPerm.decreasingPerm b hb)) :
    n ≤ (a - 1) * (b - 1) := by
  have hI' : ∀ i : Fin n, incEndLen π i ≤ a - 1 := by
    rw [Equiv.Perm.avoidsPattern_iff, containsPattern_increasingPerm_iff] at hI
    push Not at hI; intro i; have := hI i; omega
  have hJ' : ∀ i : Fin n, decEndLen π i ≤ b - 1 := by
    rw [Equiv.Perm.avoidsPattern_iff, containsPattern_decreasingPerm_iff] at hJ
    push Not at hJ; intro i; have := hJ i; omega
  have hcard : n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
  have hbox : (Finset.Icc 1 (a - 1) ×ˢ Finset.Icc 1 (b - 1)).card = (a - 1) * (b - 1) := by
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [hcard, ← hbox]
  refine Finset.card_le_card_of_injOn (seidenbergPair π) (fun i _ ↦ ?_)
    (fun _ _ _ _ h ↦ seidenbergPair_injective π h)
  exact Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨one_le_incEndLen π i, hI' i⟩,
     Finset.mem_Icc.mpr ⟨one_le_decEndLen π i, hJ' i⟩⟩

/-- **Erdős–Szekeres Theorem** on `Equiv.Perm (Fin n)`: every permutation of length
`n ≥ (a - 1) * (b - 1) + 1` (`0 < a`, `0 < b`) contains either an increasing subsequence of length
`a` or a decreasing subsequence of length `b`. -/
theorem erdos_szekeres {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : (a - 1) * (b - 1) + 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    π.ContainsPattern (PatternPerm.increasingPerm a ha) ∨
      π.ContainsPattern (PatternPerm.decreasingPerm b hb) := by
  by_contra! h
  have := avoids_monotone_length_le ha hb π h.1 h.2
  omega

/-- **Erdős–Szekeres Theorem** in the permutation pattern poset `PatternPerm`. -/
theorem erdos_szekeres_patternPerm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (π : PatternPerm)
    (hn : (a - 1) * (b - 1) + 1 ≤ π.size) :
    PatternPerm.increasingPerm a ha ≤ π ∨ PatternPerm.decreasingPerm b hb ≤ π := by
  simpa only [Equiv.Perm.containsPattern_iff_le_ofPerm π.size_pos, PatternPerm.ofPerm_perm] using
    erdos_szekeres ha hb hn π.perm

/-- Sharpness of the Erdős–Szekeres bound: for all `a, b > 0`, there exists a permutation of length
`(a - 1) * (b - 1)` avoiding both `I_a` and `J_b`, constructed as `a - 1` increasing blocks of
decreasing runs of length `b - 1`. -/
theorem exists_perm_avoids_monotone {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ π : Equiv.Perm (Fin ((a - 1) * (b - 1))),
      π.AvoidsPattern (PatternPerm.increasingPerm a ha) ∧
        π.AvoidsPattern (PatternPerm.decreasingPerm b hb) := by
  set A := a - 1
  set B := b - 1
  by_cases hB : B = 0
  · refine ⟨1, ?_, ?_⟩ <;>
    · rw [Equiv.Perm.avoidsPattern_iff]; intro hc
      have hsz := Equiv.Perm.size_le_of_containsPattern hc
      simp only [PatternPerm.size_increasingPerm, PatternPerm.size_decreasingPerm, hB,
        Nat.mul_zero] at hsz; omega
  · have hBpos : 0 < B := Nat.pos_of_ne_zero hB
    let toF : Fin (A * B) → Fin (A * B) := fun i ↦
      ⟨(i.val / B) * B + (B - 1 - i.val % B), by
        have hq : i.val / B < A := Nat.div_lt_of_lt_mul (i.isLt.trans_eq (Nat.mul_comm A B))
        have hr : B - 1 - i.val % B < B := by omega
        calc (i.val / B) * B + (B - 1 - i.val % B)
          _ < (i.val / B) * B + B := Nat.add_lt_add_left hr _
          _ = (i.val / B + 1) * B := by ring
          _ ≤ A * B := Nat.mul_le_mul_right B hq⟩
    have hinv : Function.Involutive toF := fun i ↦ Fin.ext <| by
      dsimp only [toF]
      set q := i.val / B; set r := i.val % B
      have hr : r < B := Nat.mod_lt i.val hBpos
      have hr' : B - 1 - r < B := by omega
      have hdiv : (q * B + (B - 1 - r)) / B = q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hr', Nat.zero_add]
      have hmod : (q * B + (B - 1 - r)) % B = B - 1 - r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
      have hqr : B * q + r = i.val := Nat.div_add_mod i.val B
      rw [hdiv, hmod]; have : q * B = B * q := Nat.mul_comm q B; omega
    let π : Equiv.Perm (Fin (A * B)) := ⟨toF, toF, hinv, hinv⟩
    have hlt_imp : ∀ {i j : Fin (A * B)}, i < j →
        (π i < π j → i.val / B < j.val / B) ∧
        (π j < π i → i.val / B = j.val / B ∧ i.val % B < j.val % B) := by
      intro i j hij
      have hij_val : i.val < j.val := hij
      have hqi := Nat.div_add_mod i.val B
      have hri : i.val % B < B := Nat.mod_lt i.val hBpos
      have hrj : j.val % B < B := Nat.mod_lt j.val hBpos
      have hle_q : i.val / B ≤ j.val / B := Nat.div_le_div_right hij_val.le
      constructor
      · intro hπlt
        have hπval : (i.val / B) * B + (B - 1 - i.val % B) <
            (j.val / B) * B + (B - 1 - j.val % B) := hπlt
        by_contra hnotlt
        have heq_q : i.val / B = j.val / B := by omega
        have hqj := Nat.div_add_mod j.val B
        rw [heq_q] at hπval hqi; omega
      · intro hπgt
        have hπval : (j.val / B) * B + (B - 1 - j.val % B) <
            (i.val / B) * B + (B - 1 - i.val % B) := hπgt
        have heq_q : i.val / B = j.val / B := by
          by_contra hne_q
          have hlt_q : i.val / B + 1 ≤ j.val / B := by omega
          have hbound : (i.val / B) * B + (B - 1 - i.val % B) < (j.val / B) * B :=
            calc (i.val / B) * B + (B - 1 - i.val % B)
              _ < (i.val / B) * B + B := by omega
              _ = (i.val / B + 1) * B := by ring
              _ ≤ (j.val / B) * B := Nat.mul_le_mul_right B hlt_q
          omega
        exact ⟨heq_q, by rw [heq_q] at hπval; omega⟩
    refine ⟨π, ?_, ?_⟩
    · rw [Equiv.Perm.avoidsPattern_iff, containsPattern_increasingPerm_iff ha]
      rintro ⟨i, hi⟩
      rcases (le_incEndLen_iff π i a).mp hi with rfl | ⟨f, hfmono, _⟩
      · omega
      · let g : Fin a → Fin A := fun x ↦
          ⟨(f x).val / B, Nat.div_lt_of_lt_mul ((f x).isLt.trans_eq (Nat.mul_comm A B))⟩
        have hginj : Function.Injective g := fun x y hxy ↦ by
          rcases lt_trichotomy x y with hlt | heq | hgt
          · exact absurd (congrArg Fin.val hxy) ((hlt_imp (f.strictMono hlt)).1 (hfmono x y hlt)).ne
          · exact heq
          · exact absurd (congrArg Fin.val hxy)
              ((hlt_imp (f.strictMono hgt)).1 (hfmono y x hgt)).ne'
        have hcard := Fintype.card_le_of_injective g hginj
        simp only [Fintype.card_fin] at hcard; omega
    · rw [Equiv.Perm.avoidsPattern_iff, containsPattern_decreasingPerm_iff hb]
      rintro ⟨i, hi⟩
      rcases (le_decEndLen_iff π i b).mp hi with rfl | ⟨f, hfanti, _⟩
      · omega
      · let g : Fin b → Fin B := fun x ↦ ⟨(f x).val % B, Nat.mod_lt _ hBpos⟩
        have hginj : Function.Injective g := fun x y hxy ↦ by
          rcases lt_trichotomy x y with hlt | heq | hgt
          · exact absurd (congrArg Fin.val hxy)
              (((hlt_imp (f.strictMono hlt)).2 (hfanti x y hlt)).2).ne
          · exact heq
          · exact absurd (congrArg Fin.val hxy)
              (((hlt_imp (f.strictMono hgt)).2 (hfanti y x hgt)).2).ne'
        have hcard := Fintype.card_le_of_injective g hginj
        simp only [Fintype.card_fin] at hcard; omega

end SeidenbergAndErdosSzekeres

/-! ### 2. Permutation extension and quadrant legal moves -/

section ExtensionAndQuadrant

/-- Computable one-entry extension of `π : Equiv.Perm (Fin n)` by appending value `v : Fin (n + 1)`
at `Fin.last n` and shifting existing values via `v.succAbove`. -/
def extendPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases v (fun i ↦ v.succAbove (π i))
  invFun := Fin.succAboveCases v (Fin.last n) (fun y ↦ (π.symm y).castSucc)
  left_inv i := Fin.lastCases (by simp) (fun j ↦ by simp) i
  right_inv x := Fin.succAboveCases v (by simp) (fun y ↦ by simp) x

@[simp, grind =]
theorem extendPerm_last {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n + 1)) :
    extendPerm π v (Fin.last n) = v := by
  change Fin.lastCases v (fun i ↦ v.succAbove (π i)) (Fin.last n) = v
  exact Fin.lastCases_last

@[simp, grind =]
theorem extendPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n + 1)) (i : Fin n) :
    extendPerm π v i.castSucc = v.succAbove (π i) := by
  change Fin.lastCases v (fun j ↦ v.succAbove (π j)) i.castSucc = v.succAbove (π i)
  exact Fin.lastCases_castSucc i

/-- Restricting `extendPerm π v` to the first `n` positions is order-isomorphic to `π`. -/
theorem isOrderIsomorphic_extendPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n))
    (v : Fin (n + 1)) :
    IsOrderIsomorphic (fun i : Fin n ↦ extendPerm π v i.castSucc) π := fun i j ↦ by
  simp only [extendPerm_castSucc, Fin.succAbove_lt_succAbove_iff]

private lemma succAbove_lt_self_iff_val_lt {n : ℕ} (v : Fin (n + 1)) (y : Fin n) :
    v.succAbove y < v ↔ y.val < v.val := by
  rw [Fin.succAbove]
  split_ifs with h
  · have hy : y.val < v.val := h; exact ⟨fun _ ↦ hy, fun _ ↦ h⟩
  · have hv : v.val ≤ y.val := not_lt.mp h
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ absurd hlt (not_lt.mpr hv)⟩
    have : y.val + 1 < v.val := hlt; omega

/-- Extending `π` at the end leaves `incEndLen` unchanged on all earlier positions. -/
@[simp, grind =]
theorem incEndLen_extendPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n + 1))
    (i : Fin n) :
    incEndLen (extendPerm π v) i.castSucc = incEndLen π i := by
  induction i using (measure (Fin.val : Fin n → ℕ)).wf.induction with
  | h i ih =>
    rw [incEndLen_def, incEndLen_def]; congr 1
    refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (Finset.sup_le fun k hk ↦ ?_)
    · obtain ⟨_, hji, hπji⟩ := Finset.mem_filter.mp hj
      rcases Fin.eq_castSucc_of_ne_last
        (Fin.ne_of_lt (hji.trans_le (Fin.le_last i.castSucc))) with ⟨k, rfl⟩
      have hki : k < i := Fin.castSucc_lt_castSucc_iff.mp hji
      rw [ih k hki]
      exact Finset.le_sup (f := incEndLen π) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki,
        by simpa only [extendPerm_castSucc, Fin.succAbove_lt_succAbove_iff] using hπji⟩)
    · obtain ⟨_, hki, hπki⟩ := Finset.mem_filter.mp hk
      rw [← ih k hki]
      refine Finset.le_sup (f := incEndLen (extendPerm π v)) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ k.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hki, ?_⟩)
      simpa only [extendPerm_castSucc, Fin.succAbove_lt_succAbove_iff] using hπki

private lemma revPerm_mul_succAbove {n : ℕ} (v : Fin (n + 1)) (y : Fin n) :
    v.rev.succAbove y.rev = (v.succAbove y).rev := by
  simp only [Fin.succAbove]
  split_ifs with h1 h2 h2
  · have : y.rev.val < v.rev.val := h1; have : y.val < v.val := h2
    have hvr := Fin.val_rev v; have hyr := Fin.val_rev y; omega
  · ext; simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ]; omega
  · ext; simp only [Fin.val_succ, Fin.val_rev, Fin.val_castSucc]; omega
  · have : v.rev.val ≤ y.rev.val := not_lt.mp h1; have : v.val ≤ y.val := not_lt.mp h2
    have hvr := Fin.val_rev v; have hyr := Fin.val_rev y; omega

private lemma revPerm_mul_extendPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n + 1)) :
    Fin.revPerm * extendPerm π v = extendPerm (Fin.revPerm * π) v.rev := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [Equiv.Perm.mul_apply]
  · simp [Equiv.Perm.mul_apply, revPerm_mul_succAbove]

/-- Extending `π` at the end leaves `decEndLen` unchanged on all earlier positions. -/
@[simp, grind =]
theorem decEndLen_extendPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n + 1))
    (i : Fin n) :
    decEndLen (extendPerm π v) i.castSucc = decEndLen π i := by
  rw [decEndLen_eq_incEndLen_revPerm_mul, revPerm_mul_extendPerm, incEndLen_extendPerm_castSucc,
    incEndLen_revPerm_mul]

/-- Formula for `incEndLen` at the newly appended final entry `Fin.last n` of `extendPerm π v`. -/
@[simp, grind =]
theorem incEndLen_extendPerm_last {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n + 1)) :
    incEndLen (extendPerm π v) (Fin.last n) =
      1 + (Finset.univ.filter fun i : Fin n ↦ (π i).val < v.val).sup (incEndLen π) := by
  rw [incEndLen_def]; congr 1
  refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (Finset.sup_le fun i hi ↦ ?_)
  · obtain ⟨_, hjlast, hπj⟩ := Finset.mem_filter.mp hj
    rcases Fin.eq_castSucc_of_ne_last (Fin.ne_of_lt hjlast) with ⟨i, rfl⟩
    rw [incEndLen_extendPerm_castSucc]
    rw [extendPerm_castSucc, extendPerm_last, succAbove_lt_self_iff_val_lt] at hπj
    exact Finset.le_sup (f := incEndLen π) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hπj⟩)
  · rw [← incEndLen_extendPerm_castSucc π v i]
    refine Finset.le_sup (f := incEndLen (extendPerm π v)) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i.castSucc, Fin.castSucc_lt_last i, ?_⟩)
    rw [extendPerm_castSucc, extendPerm_last, succAbove_lt_self_iff_val_lt]
    exact (Finset.mem_filter.mp hi).2

/-- Formula for `decEndLen` at the newly appended final entry `Fin.last n` of `extendPerm π v`. -/
@[simp, grind =]
theorem decEndLen_extendPerm_last {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n + 1)) :
    decEndLen (extendPerm π v) (Fin.last n) =
      1 + (Finset.univ.filter fun i : Fin n ↦ v.val ≤ (π i).val).sup (decEndLen π) := by
  rw [decEndLen_eq_incEndLen_revPerm_mul, revPerm_mul_extendPerm, incEndLen_extendPerm_last]
  congr 1; refine Finset.sup_congr ?_ fun i _ ↦ incEndLen_revPerm_mul π i
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
    Fin.revPerm_apply, Fin.val_rev]
  have := (π i).isLt; have := v.isLt; omega

@[simp, grind =]
theorem seidenbergPair_extendPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n + 1))
    (i : Fin n) :
    seidenbergPair (extendPerm π v) i.castSucc = seidenbergPair π i :=
  Prod.ext (incEndLen_extendPerm_castSucc π v i) (decEndLen_extendPerm_castSucc π v i)

/-- On turn `1` (`n = 0`), extending the empty permutation shades cell `(1, 1)`. -/
theorem seidenbergPair_extendPerm_zero (π : Equiv.Perm (Fin 0)) (v : Fin 1) :
    seidenbergPair (extendPerm π v) (Fin.last 0) = (1, 1) := by
  ext <;> simp [seidenbergPair]

/-- Extending `π` preserves left-to-right maxima at all earlier positions. -/
theorem isLeftToRightMaxAt_extendPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n))
    (v : Fin (n + 1)) (i : Fin n) :
    (extendPerm π v).IsLeftToRightMaxAt i.castSucc ↔ π.IsLeftToRightMaxAt i := by
  rw [← decEndLen_eq_one_iff_isLeftToRightMaxAt, decEndLen_extendPerm_castSucc,
    decEndLen_eq_one_iff_isLeftToRightMaxAt]

/-- The newly appended entry `Fin.last n` is a left-to-right maximum of `extendPerm π v` if and
only if `v = Fin.last n` (the largest available value). -/
theorem isLeftToRightMaxAt_extendPerm_last {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n + 1)) :
    (extendPerm π v).IsLeftToRightMaxAt (Fin.last n) ↔ v = Fin.last n := by
  rw [← decEndLen_eq_one_iff_isLeftToRightMaxAt, decEndLen_extendPerm_last]
  constructor
  · intro h1
    by_contra hne
    have hvlt : v.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ v.isLt) fun heq ↦ hne (Fin.ext heq)
    let i₀ : Fin n := π.symm ⟨n - 1, by omega⟩
    have hi₀ : v.val ≤ (π i₀).val := by simp only [i₀, Equiv.apply_symm_apply]; omega
    have hge := Finset.le_sup (s := Finset.univ.filter fun i : Fin n ↦ v.val ≤ (π i).val)
      (f := decEndLen π) (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩)
    have := one_le_decEndLen π i₀; omega
  · rintro rfl
    have hemp : (Finset.univ.filter fun i : Fin n ↦ (Fin.last n).val ≤ (π i).val) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last,
        Finset.notMem_empty, iff_false]
      have := (π i).isLt; omega
    rw [hemp, Finset.sup_empty]; rfl

/-- The finset of Seidenberg pairs (shaded board cells) of `π : Equiv.Perm (Fin n)`. -/
def seidenbergShadedSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  Finset.univ.image (seidenbergPair π)

theorem seidenbergShadedSet_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    seidenbergShadedSet π = Finset.univ.image (seidenbergPair π) := rfl

@[simp, grind =] theorem mem_seidenbergShadedSet {n : ℕ} {π : Equiv.Perm (Fin n)} {p : ℕ × ℕ} :
    p ∈ seidenbergShadedSet π ↔ ∃ i : Fin n, seidenbergPair π i = p := by
  simp [seidenbergShadedSet]

@[simp, grind =] theorem card_seidenbergShadedSet {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (seidenbergShadedSet π).card = n := by
  rw [seidenbergShadedSet, Finset.card_image_of_injective _ (seidenbergPair_injective π),
    Finset.card_fin]

/-- Eliminated quadrant cells `{(c*, r*) | 1 ≤ c* ≤ a_i, 1 ≤ r* ≤ d_i}` of `π`. -/
def seidenbergElimSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin n)).biUnion fun i ↦
    Finset.Icc 1 (incEndLen π i) ×ˢ Finset.Icc 1 (decEndLen π i)

theorem seidenbergElimSet_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    seidenbergElimSet π = (Finset.univ : Finset (Fin n)).biUnion fun i ↦
      Finset.Icc 1 (incEndLen π i) ×ˢ Finset.Icc 1 (decEndLen π i) := rfl

@[simp, grind =] theorem mem_seidenbergElimSet {n : ℕ} {π : Equiv.Perm (Fin n)} {p : ℕ × ℕ} :
    p ∈ seidenbergElimSet π ↔
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ∃ i : Fin n, p.1 ≤ incEndLen π i ∧ p.2 ≤ decEndLen π i := by
  simp only [seidenbergElimSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_product, Finset.mem_Icc]
  exact ⟨fun ⟨i, ⟨h1, hi1⟩, ⟨h2, hi2⟩⟩ ↦ ⟨h1, h2, i, hi1, hi2⟩,
    fun ⟨h1, h2, i, hi1, hi2⟩ ↦ ⟨i, ⟨h1, hi1⟩, ⟨h2, hi2⟩⟩⟩

@[simp, grind =] theorem seidenbergElimSet_zero (π : Equiv.Perm (Fin 0)) :
    seidenbergElimSet π = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hp ↦ Fin.elim0 (mem_seidenbergElimSet.mp hp).2.2.choose

/-- Every shaded cell of `π` belongs to the eliminated set `seidenbergElimSet π`. -/
theorem seidenbergShadedSet_subset_seidenbergElimSet {n : ℕ} (π : Equiv.Perm (Fin n)) :
    seidenbergShadedSet π ⊆ seidenbergElimSet π := fun _ hp ↦ by
  rcases mem_seidenbergShadedSet.mp hp with ⟨i, rfl⟩
  exact mem_seidenbergElimSet.mpr ⟨one_le_incEndLen π i, one_le_decEndLen π i, i, le_rfl, le_rfl⟩

/-- `seidenbergElimSet π` is downward-closed in the positive quadrant `ℕ≥1 × ℕ≥1`. -/
theorem mem_seidenbergElimSet_of_le {n : ℕ} {π : Equiv.Perm (Fin n)} {p q : ℕ × ℕ}
    (hq : q ∈ seidenbergElimSet π) (hp1 : 1 ≤ p.1) (hp2 : 1 ≤ p.2)
    (hle1 : p.1 ≤ q.1) (hle2 : p.2 ≤ q.2) : p ∈ seidenbergElimSet π := by
  obtain ⟨_, _, i, hi1, hi2⟩ := mem_seidenbergElimSet.mp hq
  exact mem_seidenbergElimSet.mpr ⟨hp1, hp2, i, hle1.trans hi1, hle2.trans hi2⟩

/-- Extending `π` by `v` adjoins `[1, c_{n+1}] × [1, r_{n+1}]` to `seidenbergElimSet π`. -/
theorem seidenbergElimSet_extendPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n + 1)) :
    seidenbergElimSet (extendPerm π v) = seidenbergElimSet π ∪
      Finset.Icc 1 (incEndLen (extendPerm π v) (Fin.last n)) ×ˢ
        Finset.Icc 1 (decEndLen (extendPerm π v) (Fin.last n)) := by
  ext p; simp only [Finset.mem_union, mem_seidenbergElimSet, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2, j, hj1, hj2⟩ ↦ Fin.lastCases (fun hl1 hl2 ↦ .inr ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩)
    (fun i hi1 hi2 ↦ .inl ⟨h1, h2, i, ?_, ?_⟩) j hj1 hj2, ?_⟩
  · simpa only [incEndLen_extendPerm_castSucc] using hi1
  · simpa only [decEndLen_extendPerm_castSucc] using hi2
  · rintro (⟨h1, h2, i, hi1, hi2⟩ | ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩)
    · exact ⟨h1, h2, i.castSucc, by simpa only [incEndLen_extendPerm_castSucc] using hi1,
        by simpa only [decEndLen_extendPerm_castSucc] using hi2⟩
    · exact ⟨h1, h2, Fin.last n, hl1, hl2⟩

/-- A positive quadrant cell `p = (c, r)` is open (not in `S`) and edge-adjacent to `S`. -/
def IsQuadOpenEdgeAdj (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p ∉ S ∧ ((p.1 - 1, p.2) ∈ S ∨ (p.1, p.2 - 1) ∈ S)

theorem isQuadOpenEdgeAdj_def (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    IsQuadOpenEdgeAdj S p ↔
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p ∉ S ∧ ((p.1 - 1, p.2) ∈ S ∨ (p.1, p.2 - 1) ∈ S) := Iff.rfl

@[simp, grind =] theorem isQuadOpenEdgeAdj_iff {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    IsQuadOpenEdgeAdj S p ↔
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p ∉ S ∧ ((p.1 - 1, p.2) ∈ S ∨ (p.1, p.2 - 1) ∈ S) := Iff.rfl

instance instDecidableIsQuadOpenEdgeAdj (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    Decidable (IsQuadOpenEdgeAdj S p) :=
  inferInstanceAs
    (Decidable (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p ∉ S ∧ ((p.1 - 1, p.2) ∈ S ∨ (p.1, p.2 - 1) ∈ S)))

private lemma seidenbergElimSet_revPerm_mul {n : ℕ} (π : Equiv.Perm (Fin n)) :
    seidenbergElimSet (Fin.revPerm * π) = (seidenbergElimSet π).image Prod.swap := by
  ext ⟨r, c⟩
  simp [mem_seidenbergElimSet, and_comm, and_left_comm]

private lemma exists_extendPerm_of_left_adj {n c r : ℕ} (π : Equiv.Perm (Fin n))
    (hc1 : 1 ≤ c) (hr1 : 1 ≤ r) (hnotMem : (c, r) ∉ seidenbergElimSet π)
    (hadjL : (c - 1, r) ∈ seidenbergElimSet π) :
    ∃ v : Fin (n + 1), seidenbergPair (extendPerm π v) (Fin.last n) = (c, r) := by
  set L : Finset ℕ :=
    insert 0 ((Finset.univ.filter fun m : Fin n ↦ r ≤ decEndLen π m).image fun m ↦ (π m).val + 1)
  set U : Finset ℕ :=
    insert n ((Finset.univ.filter fun i : Fin n ↦ c ≤ incEndLen π i).image fun i ↦ (π i).val)
  have hLne : L.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hUne : U.Nonempty := ⟨n, Finset.mem_insert_self _ _⟩
  set wL := L.max' hLne
  set wU := U.min' hUne
  have hwLU : wL ≤ wU := by
    rcases Finset.mem_insert.mp (Finset.max'_mem L hLne) with h0 | hx'
    · omega
    · obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp hx'
      have hmr : r ≤ decEndLen π m := (Finset.mem_filter.mp hm).2
      rcases Finset.mem_insert.mp (Finset.min'_mem U hUne) with hn_eq | hy'
      · have := (π m).isLt; omega
      · obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp hy'
        have hic : c ≤ incEndLen π i := (Finset.mem_filter.mp hi).2
        by_contra! hgt
        rcases lt_trichotomy i m with him | rfl | hmi
        · have hπim : π i < π m :=
            lt_of_le_of_ne (Fin.le_def.mpr (by omega)) (π.injective.ne him.ne)
          have := incEndLen_lt_of_lt him hπim
          exact hnotMem (mem_seidenbergElimSet.mpr ⟨hc1, hr1, m, by omega, hmr⟩)
        · exact hnotMem (mem_seidenbergElimSet.mpr ⟨hc1, hr1, i, hic, hmr⟩)
        · have hπim : π i < π m :=
            lt_of_le_of_ne (Fin.le_def.mpr (by omega)) (π.injective.ne hmi.ne')
          have := decEndLen_lt_of_gt hmi hπim
          exact hnotMem (mem_seidenbergElimSet.mpr ⟨hc1, hr1, i, hic, by omega⟩)
  have hwUn : wU ≤ n := Finset.min'_le U n (Finset.mem_insert_self _ _)
  let v : Fin (n + 1) := ⟨wL, by omega⟩
  have hcle : incEndLen (extendPerm π v) (Fin.last n) ≤ c := by
    rw [incEndLen_extendPerm_last]; dsimp only [v]
    have hsup : (Finset.univ.filter fun i : Fin n ↦ (π i).val < wL).sup (incEndLen π) ≤ c - 1 :=
      Finset.sup_le fun i hi ↦ by
        have hiw : (π i).val < wL := (Finset.mem_filter.mp hi).2
        by_contra! hci
        have := Finset.min'_le U _ (Finset.mem_insert_of_mem <|
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩, rfl⟩)
        omega
    omega
  have hrle : decEndLen (extendPerm π v) (Fin.last n) ≤ r := by
    rw [decEndLen_extendPerm_last]; dsimp only [v]
    have hsup : (Finset.univ.filter fun m : Fin n ↦ wL ≤ (π m).val).sup (decEndLen π) ≤ r - 1 :=
      Finset.sup_le fun m hm ↦ by
        have hwm : wL ≤ (π m).val := (Finset.mem_filter.mp hm).2
        by_contra! hrm
        have := Finset.le_max' L _ (Finset.mem_insert_of_mem <|
          Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, by omega⟩, rfl⟩)
        omega
    omega
  obtain ⟨hc2, _, m₀, hm₀c, hm₀r⟩ := mem_seidenbergElimSet.mp hadjL
  dsimp only at hc2 hm₀c hm₀r
  have hm₀wL : (π m₀).val < wL := Nat.lt_of_succ_le <| Finset.le_max' L _ <|
    Finset.mem_insert_of_mem <|
      Finset.mem_image.mpr ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀r⟩, rfl⟩
  have hcge : c ≤ incEndLen (extendPerm π v) (Fin.last n) := by
    rw [incEndLen_extendPerm_last]; dsimp only [v]
    have hle := Finset.le_sup (s := Finset.univ.filter fun i : Fin n ↦ (π i).val < wL)
      (f := incEndLen π) (Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀wL⟩)
    omega
  have hrge : r ≤ decEndLen (extendPerm π v) (Fin.last n) := by
    by_cases hr_one : r = 1
    · subst hr_one; exact one_le_decEndLen _ _
    · rcases Finset.mem_insert.mp (Finset.max'_mem L hLne) with hwL0 | hwL_img
      · omega
      · obtain ⟨m₁, hm₁, hm₁eq⟩ := Finset.mem_image.mp hwL_img
        have hm₁r : r ≤ decEndLen π m₁ := (Finset.mem_filter.mp hm₁).2
        obtain ⟨k, _, hπm₁k, hklen⟩ := exists_pred_decEndLen (π := π) (i := m₁) (by omega)
        have hwLk : wL ≤ (π k).val := by have : (π m₁).val < (π k).val := hπm₁k; omega
        rw [decEndLen_extendPerm_last]; dsimp only [v]
        have hle := Finset.le_sup (s := Finset.univ.filter fun i : Fin n ↦ wL ≤ (π i).val)
          (f := decEndLen π) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hwLk⟩)
        omega
  exact ⟨v, Prod.ext (le_antisymm hcle hcge) (le_antisymm hrle hrge)⟩

/-- Exact characterization of legal next moves on the quadrant: for `0 < n` and any
`π : Equiv.Perm (Fin n)`, a cell `p = (c, r)` arises as the Seidenberg pair of the newly appended
entry in `extendPerm π v` for some `v : Fin (n + 1)` if and only if `p` is an open positive
quadrant cell edge-adjacent to `seidenbergElimSet π`. -/
theorem prop_legal_moves_quadrant {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) (p : ℕ × ℕ) :
    (∃ v : Fin (n + 1), seidenbergPair (extendPerm π v) (Fin.last n) = p) ↔
      IsQuadOpenEdgeAdj (seidenbergElimSet π) p := by
  rcases p with ⟨c, r⟩
  have hsup0 : ((∅ : Finset (Fin n)).sup (incEndLen π) = 0) ∧
      ((∅ : Finset (Fin n)).sup (decEndLen π) = 0) := ⟨rfl, rfl⟩
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hc, hr⟩ := Prod.mk.inj hv
    simp only [incEndLen_extendPerm_last, decEndLen_extendPerm_last] at hc hr
    set A := Finset.univ.filter fun i : Fin n ↦ (π i).val < v.val
    set B := Finset.univ.filter fun i : Fin n ↦ v.val ≤ (π i).val
    have hc1 : 1 ≤ c := by omega
    have hr1 : 1 ≤ r := by omega
    have hnotMem : (c, r) ∉ seidenbergElimSet π := fun hmem ↦ by
      obtain ⟨_, _, m, hmc, hmr⟩ := mem_seidenbergElimSet.mp hmem
      by_cases hmv : (π m).val < v.val
      · have hle := Finset.le_sup (s := A) (f := incEndLen π)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmv⟩)
        omega
      · have hle := Finset.le_sup (s := B) (f := decEndLen π)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ m, Nat.not_lt.mp hmv⟩)
        omega
    refine ⟨hc1, hr1, hnotMem, ?_⟩
    by_cases hc2 : c = 1
    · have hr2 : 2 ≤ r := by
        let m₀ : Fin n := ⟨0, hn⟩
        by_cases hm₀ : (π m₀).val < v.val
        · have hle := Finset.le_sup (s := A) (f := incEndLen π)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀⟩)
          have := one_le_incEndLen π m₀; omega
        · have hle := Finset.le_sup (s := B) (f := decEndLen π)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, Nat.not_lt.mp hm₀⟩)
          have := one_le_decEndLen π m₀; omega
      have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
        rw [hemp, hsup0.2] at hr; omega
      obtain ⟨m, _, hmsup⟩ := Finset.exists_mem_eq_sup B hBne (decEndLen π)
      exact .inr (mem_seidenbergElimSet.mpr ⟨hc1, by omega, m,
        by have := one_le_incEndLen π m; omega, by omega⟩)
    · by_cases hr2 : r = 1
      · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
          rw [hemp, hsup0.1] at hc; omega
        obtain ⟨i, _, hisup⟩ := Finset.exists_mem_eq_sup A hAne (incEndLen π)
        exact .inl (mem_seidenbergElimSet.mpr ⟨by omega, hr1, i,
          by omega, by have := one_le_decEndLen π i; omega⟩)
      · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
          rw [hemp, hsup0.1] at hc; omega
        have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
          rw [hemp, hsup0.2] at hr; omega
        obtain ⟨i, hiA, hisup⟩ := Finset.exists_mem_eq_sup A hAne (incEndLen π)
        obtain ⟨m, hmB, hmsup⟩ := Finset.exists_mem_eq_sup B hBne (decEndLen π)
        have hπim : π i < π m :=
          Fin.lt_def.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hmB).2)
        rcases lt_or_gt_of_ne (fun heq ↦ hπim.ne (congrArg π heq)) with him | hmi
        · have := incEndLen_lt_of_lt him hπim
          exact .inr (mem_seidenbergElimSet.mpr ⟨hc1, by omega, m, by omega, by omega⟩)
        · have := decEndLen_lt_of_gt hmi hπim
          exact .inl (mem_seidenbergElimSet.mpr ⟨by omega, hr1, i, by omega, by omega⟩)
  · rintro ⟨hc1, hr1, hnotMem, hadjL | hadjU⟩
    · exact exists_extendPerm_of_left_adj π hc1 hr1 hnotMem hadjL
    · have hnotMem' : (r, c) ∉ seidenbergElimSet (Fin.revPerm * π) := fun hm ↦ by
        rw [seidenbergElimSet_revPerm_mul] at hm
        obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp hm
        cases heq; exact hnotMem hxy
      have hadj' : (r - 1, c) ∈ seidenbergElimSet (Fin.revPerm * π) := by
        rw [seidenbergElimSet_revPerm_mul]; exact Finset.mem_image.mpr ⟨(c, r - 1), hadjU, rfl⟩
      obtain ⟨u, hu⟩ := exists_extendPerm_of_left_adj (Fin.revPerm * π) hr1 hc1 hnotMem' hadj'
      refine ⟨u.rev, ?_⟩
      have hext : extendPerm (Fin.revPerm * π) u = Fin.revPerm * extendPerm π u.rev := by
        rw [revPerm_mul_extendPerm, Fin.rev_rev]
      rw [hext] at hu
      obtain ⟨h1, h2⟩ := Prod.mk.inj hu
      simp only [incEndLen_revPerm_mul, decEndLen_revPerm_mul] at h1 h2
      exact Prod.ext h2 h1

/-- Concrete benchmark permutation `π = 163425` on `Fin 6`. -/
def examplePerm163425 : Equiv.Perm (Fin 6) :=
  (PatternPerm.ofList [1, 6, 3, 4, 2, 5] (by decide) (by decide) (by decide)).perm

/-- Computable verification of the shaded cells, eliminated cells, and all seven one-step move
pairs for `π = 163425`. -/
theorem examplePerm163425_board_and_moves :
    (List.finRange 6).map (seidenbergPair examplePerm163425) =
      [(1, 1), (2, 1), (2, 2), (3, 2), (2, 3), (4, 2)] ∧
    seidenbergElimSet examplePerm163425 \ seidenbergShadedSet examplePerm163425 =
      {(3, 1), (4, 1), (1, 2), (1, 3)} ∧
    (List.finRange 7).map (fun v ↦ seidenbergPair (extendPerm examplePerm163425 v) (Fin.last 6)) =
      [(1, 4), (2, 4), (3, 3), (3, 3), (4, 3), (5, 2), (5, 1)] := by
  decide

end ExtensionAndQuadrant

/-! ### 3. Competitive two-player permutation games and avoidance digraph determinacy -/

section PermutationGame

/-- A permutation `π : Equiv.Perm (Fin n)` contains a forbidden monotone pattern for the `(a, b)`
Erdős–Szekeres game when either `0 < a` and `π` contains `I_a`, or `0 < b` and `π` contains
`J_b`. -/
def HasForbiddenMonotone (a b : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  (∃ ha : 0 < a, π.ContainsPattern (PatternPerm.increasingPerm a ha)) ∨
    (∃ hb : 0 < b, π.ContainsPattern (PatternPerm.decreasingPerm b hb))

theorem hasForbiddenMonotone_def (a b : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    HasForbiddenMonotone a b π ↔
      (∃ ha : 0 < a, π.ContainsPattern (PatternPerm.increasingPerm a ha)) ∨
        (∃ hb : 0 < b, π.ContainsPattern (PatternPerm.decreasingPerm b hb)) := Iff.rfl

/-- Computable decidability of `HasForbiddenMonotone`. -/
instance instDecidableHasForbiddenMonotone (a b : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (HasForbiddenMonotone a b π) :=
  let dI : Decidable (∃ ha : 0 < a, π.ContainsPattern (PatternPerm.increasingPerm a ha)) :=
    if ha : 0 < a then
      decidable_of_iff (π.ContainsPattern (PatternPerm.increasingPerm a ha))
        ⟨fun h ↦ ⟨ha, h⟩, fun ⟨_, h⟩ ↦ h⟩
    else isFalse fun ⟨h, _⟩ ↦ ha h
  let dJ : Decidable (∃ hb : 0 < b, π.ContainsPattern (PatternPerm.decreasingPerm b hb)) :=
    if hb : 0 < b then
      decidable_of_iff (π.ContainsPattern (PatternPerm.decreasingPerm b hb))
        ⟨fun h ↦ ⟨hb, h⟩, fun ⟨_, h⟩ ↦ h⟩
    else isFalse fun ⟨h, _⟩ ↦ hb h
  @instDecidableOr _ _ dI dJ

/-- No length-`0` permutation contains a forbidden monotone pattern. -/
@[simp]
theorem not_hasForbiddenMonotone_zero (a b : ℕ) {π : Equiv.Perm (Fin 0)} :
    ¬ HasForbiddenMonotone a b π := by
  rintro (⟨ha, hc⟩ | ⟨hb, hc⟩) <;> exact Equiv.Perm.not_containsPattern_zero π _ hc

/-- For positive `a` and `b`, `HasForbiddenMonotone a b π` reduces directly to containing `I_a` or
`J_b`. -/
theorem hasForbiddenMonotone_iff {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (π : Equiv.Perm (Fin n)) :
    HasForbiddenMonotone a b π ↔
      π.ContainsPattern (PatternPerm.increasingPerm a ha) ∨
        π.ContainsPattern (PatternPerm.decreasingPerm b hb) :=
  ⟨fun h ↦ h.elim (fun ⟨_, hc⟩ ↦ .inl hc) (fun ⟨_, hc⟩ ↦ .inr hc),
   fun h ↦ h.elim (fun hc ↦ .inl ⟨ha, hc⟩) (fun hc ↦ .inr ⟨hb, hc⟩)⟩

/-- Seidenberg-pair characterization of `HasForbiddenMonotone` for `0 < a` and `0 < b`. -/
theorem hasForbiddenMonotone_iff_exists_endLen {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (π : Equiv.Perm (Fin n)) :
    HasForbiddenMonotone a b π ↔ ∃ i : Fin n, a ≤ incEndLen π i ∨ b ≤ decEndLen π i := by
  rw [hasForbiddenMonotone_iff ha hb, containsPattern_increasingPerm_iff ha,
    containsPattern_decreasingPerm_iff hb, exists_or]

/-- For `0 < a` and `0 < b`, `π` avoids both forbidden monotone patterns if and only if its
eliminated quadrant set lies inside `[1, a - 1] × [1, b - 1]`. -/
theorem not_hasForbiddenMonotone_iff_seidenbergElimSet_subset {a b n : ℕ} (ha : 0 < a)
    (hb : 0 < b) (π : Equiv.Perm (Fin n)) :
    ¬ HasForbiddenMonotone a b π ↔
      seidenbergElimSet π ⊆ Finset.Icc 1 (a - 1) ×ˢ Finset.Icc 1 (b - 1) := by
  rw [hasForbiddenMonotone_iff_exists_endLen ha hb]; push Not
  constructor
  · intro h p hp
    obtain ⟨h1, h2, i, hi1, hi2⟩ := mem_seidenbergElimSet.mp hp
    obtain ⟨hia, hib⟩ := h i
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, Finset.mem_Icc.mpr ⟨h2, by omega⟩⟩
  · intro hsub i
    have hmem : seidenbergPair π i ∈ seidenbergElimSet π :=
      seidenbergShadedSet_subset_seidenbergElimSet π (mem_seidenbergShadedSet.mpr ⟨i, rfl⟩)
    obtain ⟨hc, hr⟩ := Finset.mem_product.mp (hsub hmem)
    have hca := (Finset.mem_Icc.mp hc).2; have hrb := (Finset.mem_Icc.mp hr).2
    dsimp [seidenbergPair] at hca hrb; omega

/-- Pattern containment is preserved under appending an entry via `extendPerm`. -/
theorem containsPattern_extendPerm {n : ℕ} {π : Equiv.Perm (Fin n)} {ρ : PatternPerm}
    (h : π.ContainsPattern ρ) (v : Fin (n + 1)) :
    (extendPerm π v).ContainsPattern ρ := by
  obtain ⟨e, hiso⟩ := (Equiv.Perm.containsPattern_iff_exists_orderEmbedding π ρ).mp h
  exact (Equiv.Perm.containsPattern_iff_exists_orderEmbedding _ ρ).mpr
    ⟨e.trans Fin.castSuccOrderEmb, ((isOrderIsomorphic_extendPerm_castSucc π v).comp e).trans hiso⟩

/-- Forbidden monotone pattern containment is preserved under `extendPerm`. -/
theorem HasForbiddenMonotone.extendPerm {a b n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : HasForbiddenMonotone a b π) (v : Fin (n + 1)) :
    HasForbiddenMonotone a b (Papers.arxiv_2411_17875.extendPerm π v) :=
  h.elim (fun ⟨ha, hc⟩ ↦ .inl ⟨ha, containsPattern_extendPerm hc v⟩)
    (fun ⟨hb, hc⟩ ↦ .inr ⟨hb, containsPattern_extendPerm hc v⟩)

/-- Exact characterization of `HasForbiddenMonotone` on `extendPerm π v` (`0 < a`, `0 < b`). -/
theorem hasForbiddenMonotone_extendPerm_iff {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (π : Equiv.Perm (Fin n)) (v : Fin (n + 1)) :
    HasForbiddenMonotone a b (extendPerm π v) ↔
      HasForbiddenMonotone a b π ∨
        a ≤ incEndLen (extendPerm π v) (Fin.last n) ∨
        b ≤ decEndLen (extendPerm π v) (Fin.last n) := by
  rw [hasForbiddenMonotone_iff_exists_endLen ha hb, hasForbiddenMonotone_iff_exists_endLen ha hb]
  refine ⟨fun ⟨j, hj⟩ ↦ Fin.lastCases (fun hl ↦ .inr hl) (fun i hi ↦ .inl ⟨i, ?_⟩) j hj, ?_⟩
  · simpa only [incEndLen_extendPerm_castSucc, decEndLen_extendPerm_castSucc] using hi
  · rintro (⟨i, hi⟩ | hlast)
    · exact ⟨i.castSucc,
        by simpa only [incEndLen_extendPerm_castSucc, decEndLen_extendPerm_castSucc] using hi⟩
    · exact ⟨Fin.last n, hlast⟩

/-- A permutation game position `(n, π)` consisting of a length `n : ℕ` and a permutation
`π : Equiv.Perm (Fin n)`. -/
abbrev PermPos : Type := Σ n : ℕ, Equiv.Perm (Fin n)

/-- Initial empty permutation position `(0, 1)`. -/
def initPermPos : PermPos := ⟨0, 1⟩

theorem initPermPos_def : initPermPos = ⟨0, 1⟩ := rfl
@[simp, grind =] theorem fst_initPermPos : initPermPos.1 = 0 := rfl
@[simp, grind =] theorem snd_initPermPos : initPermPos.2 = 1 := rfl

/-- A full-information permutation game strategy choosing for every length `n` and current
permutation `π : Equiv.Perm (Fin n)` the next entry `v : Fin (n + 1)` to append. -/
abbrev PermStrategy : Type := ∀ n : ℕ, Equiv.Perm (Fin n) → Fin (n + 1)

/-- Alternating play trace generated by Player 1 strategy `σ` (moving at even step indices `t`)
and Player 2 strategy `τ` (moving at odd step indices `t`). -/
def playTrace (σ τ : PermStrategy) : ℕ → PermPos
  | 0 => initPermPos
  | t + 1 =>
    let p := playTrace σ τ t
    ⟨p.1 + 1, extendPerm p.2 (if Even t then σ p.1 p.2 else τ p.1 p.2)⟩

@[simp, grind =] theorem playTrace_zero (σ τ : PermStrategy) : playTrace σ τ 0 = initPermPos := rfl

theorem playTrace_succ (σ τ : PermStrategy) (t : ℕ) :
    playTrace σ τ (t + 1) =
      ⟨(playTrace σ τ t).1 + 1,
        extendPerm (playTrace σ τ t).2
          (if Even t then σ (playTrace σ τ t).1 (playTrace σ τ t).2
           else τ (playTrace σ τ t).1 (playTrace σ τ t).2)⟩ := rfl

theorem playTrace_succ_of_even {σ τ : PermStrategy} {t : ℕ} (ht : Even t) :
    playTrace σ τ (t + 1) =
      ⟨(playTrace σ τ t).1 + 1,
        extendPerm (playTrace σ τ t).2 (σ (playTrace σ τ t).1 (playTrace σ τ t).2)⟩ := by
  rw [playTrace_succ, ite_eq_left ht]

theorem playTrace_succ_of_odd {σ τ : PermStrategy} {t : ℕ} (ht : Odd t) :
    playTrace σ τ (t + 1) =
      ⟨(playTrace σ τ t).1 + 1,
        extendPerm (playTrace σ τ t).2 (τ (playTrace σ τ t).1 (playTrace σ τ t).2)⟩ := by
  rw [playTrace_succ, ite_eq_right (Nat.not_even_iff_odd.mpr ht)]

@[simp, grind =]
theorem fst_playTrace (σ τ : PermStrategy) (t : ℕ) : (playTrace σ τ t).1 = t := by
  induction t with
  | zero => rfl
  | succ _ ih => simp [playTrace_succ, ih]

/-- Once a forbidden monotone pattern appears along `playTrace σ τ`, it persists at all subsequent
turns. -/
theorem hasForbiddenMonotone_playTrace_mono {a b : ℕ} {σ τ : PermStrategy} {s t : ℕ}
    (hst : s ≤ t) (h : HasForbiddenMonotone a b (playTrace σ τ s).2) :
    HasForbiddenMonotone a b (playTrace σ τ t).2 := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.extendPerm _

/-- By the Erdős–Szekeres theorem, every play trace with `0 < a` and `0 < b` creates a forbidden
monotone pattern within `(a - 1) * (b - 1) + 1` moves. -/
theorem exists_hasForbiddenMonotone_playTrace {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (σ τ : PermStrategy) :
    ∃ t ≤ (a - 1) * (b - 1) + 1, HasForbiddenMonotone a b (playTrace σ τ t).2 := by
  let N := (a - 1) * (b - 1) + 1
  have hlen : (a - 1) * (b - 1) + 1 ≤ (playTrace σ τ N).1 := by simp [N]
  exact ⟨N, le_rfl, (hasForbiddenMonotone_iff ha hb _).mpr
    (erdos_szekeres ha hb hlen (playTrace σ τ N).2)⟩

/-- Candidate stopping turns `≤ (a - 1) * (b - 1) + 1` at which `playTrace σ τ` has formed a
forbidden monotone pattern. -/
def gameEndTurnSet (a b : ℕ) (σ τ : PermStrategy) : Finset ℕ :=
  (Finset.range ((a - 1) * (b - 1) + 2)).filter fun t ↦ HasForbiddenMonotone a b (playTrace σ τ t).2

theorem gameEndTurnSet_nonempty {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (σ τ : PermStrategy) : (gameEndTurnSet a b σ τ).Nonempty := by
  obtain ⟨t, htle, ht⟩ := exists_hasForbiddenMonotone_playTrace ha hb σ τ
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht⟩⟩

/-- Computable first turn `t` at which `playTrace σ τ t` contains a forbidden monotone pattern in
the `(a, b)`-game (`0 < a`, `0 < b`). -/
def gameEndTurn (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (σ τ : PermStrategy) : ℕ :=
  (gameEndTurnSet a b σ τ).min' (gameEndTurnSet_nonempty ha hb σ τ)

/-- At `gameEndTurn`, the permutation contains a forbidden monotone pattern. -/
theorem hasForbiddenMonotone_gameEndTurn {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (σ τ : PermStrategy) :
    HasForbiddenMonotone a b (playTrace σ τ (gameEndTurn a b ha hb σ τ)).2 :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (gameEndTurnSet a b σ τ) (gameEndTurnSet_nonempty ha hb σ τ))).2

/-- `gameEndTurn` is bounded above by `(a - 1) * (b - 1) + 1`. -/
theorem gameEndTurn_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (σ τ : PermStrategy) :
    gameEndTurn a b ha hb σ τ ≤ (a - 1) * (b - 1) + 1 := by
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp
    (Finset.min'_mem (gameEndTurnSet a b σ τ) (gameEndTurnSet_nonempty ha hb σ τ))).1
  dsimp only [gameEndTurn]; omega

/-- `gameEndTurn` is the least turn at which `HasForbiddenMonotone` holds. -/
theorem gameEndTurn_le_of_hasForbiddenMonotone {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {σ τ : PermStrategy} {t : ℕ} (ht : HasForbiddenMonotone a b (playTrace σ τ t).2) :
    gameEndTurn a b ha hb σ τ ≤ t := by
  by_cases hlt : t < (a - 1) * (b - 1) + 2
  · exact Finset.min'_le (gameEndTurnSet a b σ τ) t
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ht⟩)
  · have := gameEndTurn_le ha hb σ τ; omega

/-- Strictly before `gameEndTurn`, no forbidden monotone pattern has been formed. -/
theorem not_hasForbiddenMonotone_of_lt_gameEndTurn {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {σ τ : PermStrategy} {s : ℕ} (hs : s < gameEndTurn a b ha hb σ τ) :
    ¬ HasForbiddenMonotone a b (playTrace σ τ s).2 :=
  fun h ↦ not_le_of_gt hs (gameEndTurn_le_of_hasForbiddenMonotone ha hb h)

/-- At least one move is made before `gameEndTurn` (`1 ≤ gameEndTurn`). -/
theorem one_le_gameEndTurn {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (σ τ : PermStrategy) :
    1 ≤ gameEndTurn a b ha hb σ τ := by
  by_contra! h0
  have heq : gameEndTurn a b ha hb σ τ = 0 := by omega
  have hforb := hasForbiddenMonotone_gameEndTurn ha hb σ τ
  rw [heq, playTrace_zero] at hforb
  exact not_hasForbiddenMonotone_zero a b hforb

/-- Exact uniqueness characterization of `gameEndTurn`. -/
@[simp]
theorem gameEndTurn_eq_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {σ τ : PermStrategy} {t : ℕ} :
    gameEndTurn a b ha hb σ τ = t ↔
      HasForbiddenMonotone a b (playTrace σ τ t).2 ∧
        ∀ s < t, ¬ HasForbiddenMonotone a b (playTrace σ τ s).2 := by
  refine ⟨?_, fun ⟨ht, hmin⟩ ↦ le_antisymm (gameEndTurn_le_of_hasForbiddenMonotone ha hb ht) ?_⟩
  · rintro rfl
    exact ⟨hasForbiddenMonotone_gameEndTurn ha hb σ τ,
      fun _ hs ↦ not_hasForbiddenMonotone_of_lt_gameEndTurn ha hb hs⟩
  · by_contra! hlt; exact hmin _ hlt (hasForbiddenMonotone_gameEndTurn ha hb σ τ)

/-- `σ` is a winning misère strategy for Player 1 in the `(a, b)`-game if against every Player 2
strategy `τ`, the first forbidden monotone pattern occurs after an even number `t` of moves. -/
def IsWinningMisereStrategyP1 (a b : ℕ) (σ : PermStrategy) : Prop :=
  ∀ τ : PermStrategy, ∃ t : ℕ,
    Even t ∧ HasForbiddenMonotone a b (playTrace σ τ t).2 ∧
      ∀ s < t, ¬ HasForbiddenMonotone a b (playTrace σ τ s).2

/-- `τ` is a winning misère strategy for Player 2 in the `(a, b)`-game if against every Player 1
strategy `σ`, the first forbidden monotone pattern occurs after an odd number `t` of moves. -/
def IsWinningMisereStrategyP2 (a b : ℕ) (τ : PermStrategy) : Prop :=
  ∀ σ : PermStrategy, ∃ t : ℕ,
    Odd t ∧ HasForbiddenMonotone a b (playTrace σ τ t).2 ∧
      ∀ s < t, ¬ HasForbiddenMonotone a b (playTrace σ τ s).2

/-- `σ` is a winning normal-play strategy for Player 1 in the `(a, b)`-game if against every
Player 2 strategy `τ`, the first forbidden monotone pattern occurs after an odd number `t` of
moves. -/
def IsWinningNormalStrategyP1 (a b : ℕ) (σ : PermStrategy) : Prop :=
  ∀ τ : PermStrategy, ∃ t : ℕ,
    Odd t ∧ HasForbiddenMonotone a b (playTrace σ τ t).2 ∧
      ∀ s < t, ¬ HasForbiddenMonotone a b (playTrace σ τ s).2

/-- `τ` is a winning normal-play strategy for Player 2 in the `(a, b)`-game if against every
Player 1 strategy `σ`, the first forbidden monotone pattern occurs after an even number `t` of
moves. -/
def IsWinningNormalStrategyP2 (a b : ℕ) (τ : PermStrategy) : Prop :=
  ∀ σ : PermStrategy, ∃ t : ℕ,
    Even t ∧ HasForbiddenMonotone a b (playTrace σ τ t).2 ∧
      ∀ s < t, ¬ HasForbiddenMonotone a b (playTrace σ τ s).2

/-- Player 1 has a winning strategy in the misère `(a, b)` permutation game. -/
def PlayerOneWinsMisere (a b : ℕ) : Prop := ∃ σ : PermStrategy, IsWinningMisereStrategyP1 a b σ
/-- Player 2 has a winning strategy in the misère `(a, b)` permutation game. -/
def PlayerTwoWinsMisere (a b : ℕ) : Prop := ∃ τ : PermStrategy, IsWinningMisereStrategyP2 a b τ
/-- Player 1 has a winning strategy in the normal-play `(a, b)` permutation game. -/
def PlayerOneWinsNormal (a b : ℕ) : Prop := ∃ σ : PermStrategy, IsWinningNormalStrategyP1 a b σ
/-- Player 2 has a winning strategy in the normal-play `(a, b)` permutation game. -/
def PlayerTwoWinsNormal (a b : ℕ) : Prop := ∃ τ : PermStrategy, IsWinningNormalStrategyP2 a b τ

theorem playerOneWinsMisere_def (a b : ℕ) :
    PlayerOneWinsMisere a b ↔ ∃ σ : PermStrategy, IsWinningMisereStrategyP1 a b σ := Iff.rfl
theorem playerTwoWinsMisere_def (a b : ℕ) :
    PlayerTwoWinsMisere a b ↔ ∃ τ : PermStrategy, IsWinningMisereStrategyP2 a b τ := Iff.rfl
theorem playerOneWinsNormal_def (a b : ℕ) :
    PlayerOneWinsNormal a b ↔ ∃ σ : PermStrategy, IsWinningNormalStrategyP1 a b σ := Iff.rfl
theorem playerTwoWinsNormal_def (a b : ℕ) :
    PlayerTwoWinsNormal a b ↔ ∃ τ : PermStrategy, IsWinningNormalStrategyP2 a b τ := Iff.rfl

private lemma exists_least_turn_iff_gameEndTurn {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (P : ℕ → Prop) (σ τ : PermStrategy) :
    (∃ t : ℕ, P t ∧ HasForbiddenMonotone a b (playTrace σ τ t).2 ∧
      ∀ s < t, ¬ HasForbiddenMonotone a b (playTrace σ τ s).2) ↔
    P (gameEndTurn a b ha hb σ τ) := by
  simp only [← gameEndTurn_eq_iff ha hb]
  exact ⟨fun ⟨_, hp, heq⟩ ↦ heq.symm ▸ hp, fun hp ↦ ⟨_, hp, rfl⟩⟩

/-- Characterization of `IsWinningMisereStrategyP1` via `gameEndTurn` (`0 < a`, `0 < b`). -/
theorem isWinningMisereStrategyP1_iff_gameEndTurn {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (σ : PermStrategy) :
    IsWinningMisereStrategyP1 a b σ ↔ ∀ τ : PermStrategy, Even (gameEndTurn a b ha hb σ τ) :=
  forall_congr' (exists_least_turn_iff_gameEndTurn ha hb Even σ)

/-- Characterization of `IsWinningMisereStrategyP2` via `gameEndTurn` (`0 < a`, `0 < b`). -/
theorem isWinningMisereStrategyP2_iff_gameEndTurn {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (τ : PermStrategy) :
    IsWinningMisereStrategyP2 a b τ ↔ ∀ σ : PermStrategy, Odd (gameEndTurn a b ha hb σ τ) :=
  forall_congr' fun σ ↦ exists_least_turn_iff_gameEndTurn ha hb Odd σ τ

/-- Characterization of `IsWinningNormalStrategyP1` via `gameEndTurn` (`0 < a`, `0 < b`). -/
theorem isWinningNormalStrategyP1_iff_gameEndTurn {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (σ : PermStrategy) :
    IsWinningNormalStrategyP1 a b σ ↔ ∀ τ : PermStrategy, Odd (gameEndTurn a b ha hb σ τ) :=
  forall_congr' (exists_least_turn_iff_gameEndTurn ha hb Odd σ)

/-- Characterization of `IsWinningNormalStrategyP2` via `gameEndTurn` (`0 < a`, `0 < b`). -/
theorem isWinningNormalStrategyP2_iff_gameEndTurn {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (τ : PermStrategy) :
    IsWinningNormalStrategyP2 a b τ ↔ ∀ σ : PermStrategy, Even (gameEndTurn a b ha hb σ τ) :=
  forall_congr' fun σ ↦ exists_least_turn_iff_gameEndTurn ha hb Even σ τ

private lemma eq_of_least_turn {P : ℕ → Prop} {t₁ t₂ : ℕ} (ht₁ : P t₁)
    (hmin₁ : ∀ s < t₁, ¬ P s) (ht₂ : P t₂) (hmin₂ : ∀ s < t₂, ¬ P s) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact absurd ht₁ (hmin₂ t₁ hlt)
  · exact heq
  · exact absurd ht₂ (hmin₁ t₂ hgt)

/-- Both players cannot simultaneously possess winning strategies in the misère `(a, b)`-game. -/
theorem not_playerOneWinsMisere_and_playerTwoWinsMisere (a b : ℕ) :
    ¬ (PlayerOneWinsMisere a b ∧ PlayerTwoWinsMisere a b) := by
  rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
  obtain ⟨t₁, hev, ht₁, hmin₁⟩ := hσ τ; obtain ⟨t₂, hodd, ht₂, hmin₂⟩ := hτ σ
  exact (Nat.not_even_iff_odd.mpr (eq_of_least_turn ht₁ hmin₁ ht₂ hmin₂ ▸ hodd)) hev

/-- Both players cannot simultaneously possess winning strategies in the normal-play
`(a, b)`-game. -/
theorem not_playerOneWinsNormal_and_playerTwoWinsNormal (a b : ℕ) :
    ¬ (PlayerOneWinsNormal a b ∧ PlayerTwoWinsNormal a b) := by
  rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
  obtain ⟨t₁, hodd, ht₁, hmin₁⟩ := hσ τ; obtain ⟨t₂, hev, ht₂, hmin₂⟩ := hτ σ
  exact (Nat.not_even_iff_odd.mpr hodd) (eq_of_least_turn ht₁ hmin₁ ht₂ hmin₂ ▸ hev)

/-! ### 4. Impartial avoidance digraph and misère game determinacy -/

/-- Subtype of valid (non-losing) permutation positions avoiding `I_a` and `J_b`. -/
abbrev AvoidsPerm (a b : ℕ) : Type := { p : PermPos // ¬ HasForbiddenMonotone a b p.2 }

/-- Impartial normal-play game digraph on `AvoidsPerm a b` representing legal avoiding moves of the
misère `(a, b)` permutation game (so a player with no move to an avoiding permutation loses). -/
def miserePermDigraph (a b : ℕ) : Digraph (AvoidsPerm a b) where
  Adj p q := ∃ v : Fin (p.1.1 + 1), q.1 = ⟨p.1.1 + 1, extendPerm p.1.2 v⟩

theorem miserePermDigraph_def (a b : ℕ) :
    miserePermDigraph a b =
      ⟨fun p q ↦ ∃ v : Fin (p.1.1 + 1), q.1 = ⟨p.1.1 + 1, extendPerm p.1.2 v⟩⟩ := rfl

@[simp, grind =]
theorem miserePermDigraph_adj_iff {a b : ℕ} {p q : AvoidsPerm a b} :
    (miserePermDigraph a b).Adj p q ↔
      ∃ v : Fin (p.1.1 + 1), q.1 = ⟨p.1.1 + 1, extendPerm p.1.2 v⟩ := Iff.rfl

/-- For `0 < a` and `0 < b`, every avoiding permutation has length at most `(a - 1) * (b - 1)`, so
the reverse move relation of `miserePermDigraph a b` is well-founded. -/
theorem miserePermDigraph_wellFounded_flip {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    WellFounded (flip (miserePermDigraph a b).Adj) := by
  refine Digraph.wellFounded_flip_of_measure
    (f := fun p : AvoidsPerm a b ↦ (a - 1) * (b - 1) - p.1.1) fun {p q} hpq ↦ ?_
  obtain ⟨v, hv⟩ := hpq
  have hqlen : q.1.1 = p.1.1 + 1 := congrArg Sigma.fst hv
  have hmax : q.1.1 ≤ (a - 1) * (b - 1) := by
    have hnot := (hasForbiddenMonotone_iff ha hb q.1.2).not.mp q.2
    push Not at hnot; exact avoids_monotone_length_le ha hb q.1.2 hnot.1 hnot.2
  omega

/-- Every vertex of `miserePermDigraph a b` has at most `n + 1` outgoing moves, so
`miserePermDigraph a b` is out-locally finite. -/
theorem miserePermDigraph_isOutLocallyFinite (a b : ℕ) :
    (miserePermDigraph a b).IsOutLocallyFinite := fun p ↦ by
  have hsub : Subtype.val '' (miserePermDigraph a b).outNeighborSet p ⊆
      Set.range (fun v : Fin (p.1.1 + 1) ↦ (⟨p.1.1 + 1, extendPerm p.1.2 v⟩ : PermPos)) := by
    rintro _ ⟨q, ⟨v, hv⟩, rfl⟩; exact ⟨v, hv.symm⟩
  exact Set.Finite.of_finite_image ((Set.finite_range _).subset hsub) Subtype.val_injective.injOn

private lemma exists_winning_move_of_isNPosition {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} {π : Equiv.Perm (Fin n)} (hav : ¬ HasForbiddenMonotone a b π)
    (hN : (miserePermDigraph a b).IsNPosition (miserePermDigraph_wellFounded_flip ha hb)
      ⟨⟨n, π⟩, hav⟩) :
    ∃ (v : Fin (n + 1)) (hq : ¬ HasForbiddenMonotone a b (extendPerm π v)),
      (miserePermDigraph a b).IsPPosition (miserePermDigraph_wellFounded_flip ha hb)
        ⟨⟨n + 1, extendPerm π v⟩, hq⟩ := by
  obtain ⟨⟨⟨m, ω⟩, hq⟩, ⟨v, hv⟩, hP⟩ := hN
  dsimp only at hv; cases hv; exact ⟨v, hq, hP⟩

private noncomputable def positionalMisereStrategy (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    PermStrategy := fun n π ↦ by
  classical
  exact if h : ∃ hav : ¬ HasForbiddenMonotone a b π,
      (miserePermDigraph a b).IsNPosition (miserePermDigraph_wellFounded_flip ha hb) ⟨⟨n, π⟩, hav⟩
    then (exists_winning_move_of_isNPosition ha hb h.1 h.2).choose else 0

private lemma positionalMisereStrategy_spec {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (p : AvoidsPerm a b)
    (hN : (miserePermDigraph a b).IsNPosition (miserePermDigraph_wellFounded_flip ha hb) p) :
    let v := positionalMisereStrategy a b ha hb p.1.1 p.1.2
    ∃ hq : ¬ HasForbiddenMonotone a b (extendPerm p.1.2 v),
      (miserePermDigraph a b).IsPPosition (miserePermDigraph_wellFounded_flip ha hb)
        ⟨⟨p.1.1 + 1, extendPerm p.1.2 v⟩, hq⟩ := by
  classical
  rcases p with ⟨⟨n, π⟩, hav⟩
  have hex : ∃ hav' : ¬ HasForbiddenMonotone a b π,
      (miserePermDigraph a b).IsNPosition (miserePermDigraph_wellFounded_flip ha hb)
        ⟨⟨n, π⟩, hav'⟩ := ⟨hav, hN⟩
  have hv : positionalMisereStrategy a b ha hb n π =
      (exists_winning_move_of_isNPosition ha hb hex.1 hex.2).choose := by
    unfold positionalMisereStrategy; exact dite_eq_left hex
  dsimp only; rw [hv]; exact (exists_winning_move_of_isNPosition ha hb hex.1 hex.2).choose_spec

private lemma playerOneWinsMisere_of_isNPosition {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hinit : (miserePermDigraph a b).IsNPosition (miserePermDigraph_wellFounded_flip ha hb)
      ⟨initPermPos, not_hasForbiddenMonotone_zero a b⟩) :
    PlayerOneWinsMisere a b := by
  let σ := positionalMisereStrategy a b ha hb
  refine ⟨σ, (isWinningMisereStrategyP1_iff_gameEndTurn ha hb σ).mpr fun τ ↦ ?_⟩
  set T := gameEndTurn a b ha hb σ τ
  have hstepP : ∀ k : ℕ, (hk : 2 * k < T) →
      (miserePermDigraph a b).IsNPosition (miserePermDigraph_wellFounded_flip ha hb)
        ⟨playTrace σ τ (2 * k), not_hasForbiddenMonotone_of_lt_gameEndTurn ha hb hk⟩ →
      ∃ hq : ¬ HasForbiddenMonotone a b (playTrace σ τ (2 * k + 1)).2,
        (miserePermDigraph a b).IsPPosition (miserePermDigraph_wellFounded_flip ha hb)
          ⟨playTrace σ τ (2 * k + 1), hq⟩ := fun k hk hN ↦ by
    set p₀ : AvoidsPerm a b :=
      ⟨playTrace σ τ (2 * k), not_hasForbiddenMonotone_of_lt_gameEndTurn ha hb hk⟩
    obtain ⟨hq₁, hP₁⟩ := positionalMisereStrategy_spec ha hb p₀ hN
    have heq₁ : playTrace σ τ (2 * k + 1) =
        ⟨p₀.1.1 + 1, extendPerm p₀.1.2 (σ p₀.1.1 p₀.1.2)⟩ := playTrace_succ_of_even ⟨k, by omega⟩
    exact ⟨heq₁ ▸ hq₁,
      (Subtype.ext heq₁ : (⟨playTrace σ τ (2 * k + 1), heq₁ ▸ hq₁⟩ : AvoidsPerm a b) =
        ⟨⟨p₀.1.1 + 1, extendPerm p₀.1.2 (σ p₀.1.1 p₀.1.2)⟩, hq₁⟩) ▸ hP₁⟩
  have hinv : ∀ k : ℕ, (hk : 2 * k < T) →
      (miserePermDigraph a b).IsNPosition (miserePermDigraph_wellFounded_flip ha hb)
        ⟨playTrace σ τ (2 * k), not_hasForbiddenMonotone_of_lt_gameEndTurn ha hb hk⟩ := by
    intro k; induction k with
    | zero => exact fun _ ↦ hinit
    | succ k ih =>
      intro hk1
      obtain ⟨hq₁, hP₁⟩ := hstepP k (by omega) (ih (by omega))
      exact (Digraph.isPPosition_iff_forall_isNPosition.mp hP₁)
        ⟨playTrace σ τ (2 * (k + 1)), not_hasForbiddenMonotone_of_lt_gameEndTurn ha hb hk1⟩
        ⟨τ _ _, playTrace_succ_of_odd ⟨k, rfl⟩⟩
  by_contra hnotEven
  obtain ⟨k, hTk⟩ := Nat.not_even_iff_odd.mp hnotEven
  obtain ⟨hq₁, _⟩ := hstepP k (by omega) (hinv k (by omega))
  exact hq₁ (hTk ▸ hasForbiddenMonotone_gameEndTurn ha hb σ τ)

private lemma playerTwoWinsMisere_of_isPPosition {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hinit : (miserePermDigraph a b).IsPPosition (miserePermDigraph_wellFounded_flip ha hb)
      ⟨initPermPos, not_hasForbiddenMonotone_zero a b⟩) :
    PlayerTwoWinsMisere a b := by
  let τ := positionalMisereStrategy a b ha hb
  refine ⟨τ, (isWinningMisereStrategyP2_iff_gameEndTurn ha hb τ).mpr fun σ ↦ ?_⟩
  set T := gameEndTurn a b ha hb σ τ
  have hstepP : ∀ k : ℕ, (hk0 : 2 * k < T) → (hk1 : 2 * k + 1 < T) →
      (miserePermDigraph a b).IsPPosition (miserePermDigraph_wellFounded_flip ha hb)
        ⟨playTrace σ τ (2 * k), not_hasForbiddenMonotone_of_lt_gameEndTurn ha hb hk0⟩ →
      ∃ hq : ¬ HasForbiddenMonotone a b (playTrace σ τ (2 * k + 2)).2,
        (miserePermDigraph a b).IsPPosition (miserePermDigraph_wellFounded_flip ha hb)
          ⟨playTrace σ τ (2 * k + 2), hq⟩ := fun k hk0 hk1 hP₀ ↦ by
    let p₁ : AvoidsPerm a b :=
      ⟨playTrace σ τ (2 * k + 1), not_hasForbiddenMonotone_of_lt_gameEndTurn ha hb hk1⟩
    have hN₁ := (Digraph.isPPosition_iff_forall_isNPosition.mp hP₀) p₁
      ⟨σ _ _, playTrace_succ_of_even ⟨k, by omega⟩⟩
    obtain ⟨hq₂, hP₂⟩ := positionalMisereStrategy_spec ha hb p₁ hN₁
    have heq₂ : playTrace σ τ (2 * k + 2) =
        ⟨p₁.1.1 + 1, extendPerm p₁.1.2 (τ p₁.1.1 p₁.1.2)⟩ := playTrace_succ_of_odd ⟨k, rfl⟩
    exact ⟨heq₂ ▸ hq₂,
      (Subtype.ext heq₂ : (⟨playTrace σ τ (2 * k + 2), heq₂ ▸ hq₂⟩ : AvoidsPerm a b) =
        ⟨⟨p₁.1.1 + 1, extendPerm p₁.1.2 (τ p₁.1.1 p₁.1.2)⟩, hq₂⟩) ▸ hP₂⟩
  have hinv : ∀ k : ℕ, (hk : 2 * k < T) →
      (miserePermDigraph a b).IsPPosition (miserePermDigraph_wellFounded_flip ha hb)
        ⟨playTrace σ τ (2 * k), not_hasForbiddenMonotone_of_lt_gameEndTurn ha hb hk⟩ := by
    intro k; induction k with
    | zero => exact fun _ ↦ hinit
    | succ k ih =>
      intro hk2
      exact (hstepP k (by omega) (by omega) (ih (by omega))).2
  by_contra hnotOdd
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnotOdd
  have h1 : 1 ≤ T := one_le_gameEndTurn ha hb σ τ
  rcases m with _ | k
  · omega
  · have hTk : T = 2 * k + 2 := by omega
    obtain ⟨hq₂, _⟩ := hstepP k (by omega) (by omega) (hinv k (by omega))
    exact hq₂ (hTk ▸ hasForbiddenMonotone_gameEndTurn ha hb σ τ)

/-- Player 1 has a winning strategy in the misère `(a, b)` permutation game (`0 < a`, `0 < b`) if
and only if the empty initial permutation is an `N`-position of `miserePermDigraph a b`. -/
theorem playerOneWinsMisere_iff_perm_isNPosition {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    PlayerOneWinsMisere a b ↔
      (miserePermDigraph a b).IsNPosition (miserePermDigraph_wellFounded_flip ha hb)
        ⟨initPermPos, not_hasForbiddenMonotone_zero a b⟩ := by
  refine ⟨fun h1 ↦ ?_, playerOneWinsMisere_of_isNPosition ha hb⟩
  by_contra hnotN
  have hP := (Digraph.isNPosition_iff_not_isPPosition.not_left).mp hnotN
  exact not_playerOneWinsMisere_and_playerTwoWinsMisere a b
    ⟨h1, playerTwoWinsMisere_of_isPPosition ha hb hP⟩

/-- Player 2 has a winning strategy in the misère `(a, b)` permutation game (`0 < a`, `0 < b`) if
and only if the empty initial permutation is a `P`-position of `miserePermDigraph a b`. -/
theorem playerTwoWinsMisere_iff_perm_isPPosition {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    PlayerTwoWinsMisere a b ↔
      (miserePermDigraph a b).IsPPosition (miserePermDigraph_wellFounded_flip ha hb)
        ⟨initPermPos, not_hasForbiddenMonotone_zero a b⟩ := by
  refine ⟨fun h2 ↦ ?_, playerTwoWinsMisere_of_isPPosition ha hb⟩
  by_contra hnotP
  have hN := Digraph.isNPosition_iff_not_isPPosition.mpr hnotP
  exact not_playerOneWinsMisere_and_playerTwoWinsMisere a b
    ⟨playerOneWinsMisere_of_isNPosition ha hb hN, h2⟩

/-- Determinacy of the misère `(a, b)` permutation game (`0 < a`, `0 < b`): Player 1 has a winning
strategy if and only if Player 2 does not. -/
theorem playerOneWinsMisere_iff_not_playerTwoWinsMisere {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    PlayerOneWinsMisere a b ↔ ¬ PlayerTwoWinsMisere a b := by
  rw [playerOneWinsMisere_iff_perm_isNPosition ha hb,
    playerTwoWinsMisere_iff_perm_isPPosition ha hb,
    Digraph.isNPosition_iff_not_isPPosition]

/-- Sprague–Grundy characterization of a Player 1 misère win (`0 < a`, `0 < b`). -/
theorem playerOneWinsMisere_iff_perm_grundy_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    PlayerOneWinsMisere a b ↔
      0 < (miserePermDigraph a b).grundy (miserePermDigraph_wellFounded_flip ha hb)
        (miserePermDigraph_isOutLocallyFinite a b)
        ⟨initPermPos, not_hasForbiddenMonotone_zero a b⟩ := by
  rw [playerOneWinsMisere_iff_perm_isNPosition ha hb, Digraph.grundy_pos_iff_isNPosition]

/-- Sprague–Grundy characterization of a Player 2 misère win (`0 < a`, `0 < b`). -/
theorem playerTwoWinsMisere_iff_perm_grundy_eq_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    PlayerTwoWinsMisere a b ↔
      (miserePermDigraph a b).grundy (miserePermDigraph_wellFounded_flip ha hb)
        (miserePermDigraph_isOutLocallyFinite a b)
        ⟨initPermPos, not_hasForbiddenMonotone_zero a b⟩ = 0 := by
  rw [playerTwoWinsMisere_iff_perm_isPPosition ha hb, Digraph.grundy_eq_zero_iff_isPPosition]

end PermutationGame

end Papers.arxiv_2411_17875
