module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE,
   ANDREW SCOONES, JAMES WORRELL, "Transcendence for Pisot morphic words over an algebraic
   base", arXiv:2405.05279, https://arxiv.org/abs/2405.05279, DOI:
   https://doi.org/10.1017/etds.2026.10324. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.CoincidencePillar
public import Papers.arxiv_2405_05279.BalancedPairBlocks
public import Papers.arxiv_2405_05279.ThueMorseEchoing
public import Papers.arxiv_2405_05279.Transcendence

/-!
# Balanced-Pair Coincidence Termination, Echoing Pisot Words, and the Cobham–Pisot Dichotomy

Formalization of the balanced-pair echoing criterion for primitive substitution fixed points,
echoing for irreducible Pisot substitutions, and the resulting Cobham–Pisot rational-transcendental
dichotomy over algebraic bases `β : ℂ` with `1 < ‖β‖`.

The combinatorial balanced-pair echoing criterion
(`isEventuallyPeriodic_or_isEchoing_of_terminatesWithCoincidence` and
`isEchoing_of_terminatesWithCoincidence`) is proved under standard Lean axioms. The Pisot echoing
theorems and Cobham–Pisot transcendence corollaries combine this criterion with
`transcendental_or_mem_adjoin_of_isEchoing` and the canonical Hollander–Solomyak and Barge–Diamond
megatheorems from `PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.CoincidencePillar`
(unconditionally over binary alphabets, and assuming
`SymbolicDynamics.Substitution.PisotSubstitutionConjecture` over arbitrary finite alphabets).

## Main declarations

* `isEventuallyPeriodic_or_isEchoing_of_terminatesWithCoincidence`,
  `isEchoing_of_terminatesWithCoincidence`: proof under standard Lean axioms that any fixed point
  of a primitive substitution on which the balanced-pair algorithm terminates with coincidence is
  either eventually periodic or echoing (and hence echoing).
* `isEchoing_of_hasPureDiscreteSpectrum`, `isEchoing_of_isIrreduciblePisot_card_eq_two`,
  `isEchoing_of_isIrreduciblePisot_pisotConjecture`: echoing for fixed points of irreducible Pisot
  substitutions unconditionally on two-letter alphabets and conditionally under
  `PisotSubstitutionConjecture` on general finite alphabets.
* `transcendental_or_mem_adjoin_of_binary_pisot_fixedPoint`,
  `transcendental_or_mem_adjoin_of_binary_pisot_morphic`,
  `transcendental_or_mem_adjoin_of_pisot_fixedPoint_pisotConjecture`,
  `transcendental_or_mem_adjoin_of_pisot_morphic_pisotConjecture`: Cobham–Pisot dichotomy for fixed
  points and morphic codings of irreducible Pisot substitutions over algebraic bases `1 < ‖β‖`.

## Source correspondence

Corresponds to `CobhamPisotarXiv.tex` (`arXiv:2405.05279`):
* `\label{lem:binary}` (lines 797–905):
  `isEventuallyPeriodic_or_isEchoing_of_terminatesWithCoincidence`,
  `isEchoing_of_terminatesWithCoincidence` (with the un-anchored Thue–Morse counterexample exported
  via `ThueMorseEchoing`).
* `\label{thm:binary}` (lines 780–795): `isEchoing_of_hasPureDiscreteSpectrum`,
  `isEchoing_of_isIrreduciblePisot_card_eq_two`,
  `isEchoing_of_isIrreduciblePisot_pisotConjecture`.
* Abstract & Section 1 (lines 145–149, 230–248):
  `transcendental_or_mem_adjoin_of_binary_pisot_fixedPoint`,
  `transcendental_or_mem_adjoin_of_binary_pisot_morphic`,
  `transcendental_or_mem_adjoin_of_pisot_fixedPoint_pisotConjecture`,
  `transcendental_or_mem_adjoin_of_pisot_morphic_pisotConjecture`.

## Formalization Notes

* Statement discrepancy (`\label{lem:binary}`, `CobhamPisotarXiv.tex:797-805` vs `811-812`): the
  stated hypothesis asks only for a finite set `Γ` of balanced pairs satisfying
  `SatisfiesCoincidenceCondition φ Γ`, omitting return-pair anchoring (`TerminatesWithCoincidence`,
  used at lines 811–812). See `ThueMorseEchoing` for the formal counterexample
  `exists_primitive_satisfiesCoincidenceCondition_not_eventuallyPeriodic_not_echoing`.
-/

public section

open Finset Function InfiniteWord IntermediateField SymbolicDynamics.Substitution
  PaperLib.SymbolicDynamics.Substitution

namespace Papers.arxiv_2405_05279

/-! ### Lifted Balanced-Pair Words and Alternating Mismatch Runs -/

section LiftedWordAndRuns

private lemma min'_Icc_eq {a b : ℕ} (hab : a ≤ b) (hne : (Finset.Icc a b).Nonempty) :
    (Finset.Icc a b).min' hne = a :=
  le_antisymm (Finset.min'_le _ a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
    (Finset.le_min' _ _ _ fun _ hx ↦ (Finset.mem_Icc.mp hx).1)

private lemma max'_Icc_eq {a b : ℕ} (hab : a ≤ b) (hne : (Finset.Icc a b).Nonempty) :
    (Finset.Icc a b).max' hne = b :=
  le_antisymm (Finset.max'_le _ _ _ fun _ hx ↦ (Finset.mem_Icc.mp hx).2)
    (Finset.le_max' _ b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))

private lemma exists_lifted_word_iterate {α : Type*} [Fintype α] [DecidableEq α]
    {φ : α → List α} (hne : IsNonErasing φ) {u : ℕ → α} (hu : IsFixedPoint φ u)
    (hur : IsUniformlyRecurrentOneSided u) {x : List α} (hx : IsNonemptyPrefix x u)
    {Γ : Finset (List α × List α)} (hΓ_closed : IsBalancedPairClosed φ Γ)
    (hΓ_ret : ∀ p ∈ returnBalancedPairs u x, ∀ q ∈ decomposeBalancedPair p, q ∈ Γ)
    (n₀ : ℕ) :
    ∃ (w : ℕ → List α × List α) (B : ℕ → List (List α × List α)) (hB : ∀ r : ℕ, B r ≠ []),
      (∀ r : ℕ, w r ∈ Γ) ∧
      (∀ r : ℕ, B r = (applyWord (balancedLift φ))^[n₀] [w r]) ∧
      (∀ k : ℕ, concatBlocks B hB k ∈ Γ) ∧
      IsSliceRealization (fun k ↦ (concatBlocks B hB k).1) u 0 ∧
      IsSliceRealization (fun k ↦ (concatBlocks B hB k).2) u
        (((applyWord φ)^[n₀] x).length) := by
  let occSub : ℕ → {i : ℕ // infSlice u i x.length = x} :=
    Nat.rec ⟨0, hx.2⟩ fun _ prev ↦
      let h := exists_isConsecutiveOccurrence_of_isUniformlyRecurrent hur prev.2
      ⟨h.choose, h.choose_spec.2.2.1⟩
  let occ : ℕ → ℕ := fun m ↦ (occSub m).1
  have hocc_consec : ∀ m : ℕ, IsConsecutiveOccurrence u x (occ m) (occ (m + 1)) := fun m ↦
    (exists_isConsecutiveOccurrence_of_isUniformlyRecurrent hur (occSub m).2).choose_spec
  let retPair : ℕ → List α × List α := fun m ↦
    (infSlice u (occ m) (occ (m + 1) - occ m),
      infSlice u (occ m + x.length) (occ (m + 1) - occ m))
  have hret_mem : ∀ m : ℕ, retPair m ∈ returnBalancedPairs u x := fun m ↦
    ⟨occ m, occ (m + 1), hocc_consec m, rfl⟩
  have hret_bal : ∀ m : ℕ, IsBalancedPair (retPair m) := fun m ↦
    isBalancedPair_of_mem_returnBalancedPairs (hret_mem m)
  let D : ℕ → List (List α × List α) := fun m ↦ decomposeBalancedPair (retPair m)
  have hD_ne : ∀ m : ℕ, D m ≠ [] := fun m hd ↦ by
    have hfst := (decomposeBalancedPair_spec (hret_bal m)).2.1
    change (D m).flatMap Prod.fst = _ at hfst; rw [hd, List.flatMap_nil] at hfst
    exact (hret_bal m).1 hfst.symm
  let w : ℕ → List α × List α := concatBlocks D hD_ne
  have hw_mem : ∀ r : ℕ, w r ∈ Γ := fun r ↦ by
    dsimp only [w]
    rw [concatBlocks_def]
    exact hΓ_ret _ (hret_mem (blockIdx D hD_ne r)) _ (List.getElem_mem _)
  have hw1_ne : ∀ r : ℕ, (w r).1 ≠ [] := fun r ↦ (hΓ_closed.1 (w r) (hw_mem r)).1.1
  have hw2_ne : ∀ r : ℕ, (w r).2 ≠ [] := fun r ↦ (hΓ_closed.1 (w r) (hw_mem r)).1.2.1
  have hS_ret : ∀ K : ℕ, IsSliceRealization
      (fun m ↦ infSlice u (occ m + K) (occ (m + 1) - occ m)) u K :=
    fun K ↦ isSliceRealization_iff.mpr fun R ↦ by
      have hcum : ∀ N : ℕ,
          cumLen (fun m ↦ infSlice u (occ m + K) (occ (m + 1) - occ m)) N = occ N := fun N ↦ by
        induction N with
        | zero => rw [cumLen_zero]; rfl
        | succ M ih =>
          rw [cumLen_succ, ih, length_infSlice, Nat.add_sub_cancel' (hocc_consec M).1.le]
      rw [hcum R]
      induction R with
      | zero => rfl
      | succ M ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
        conv_rhs =>
          rw [show occ (M + 1) = occ M + (occ (M + 1) - occ M) from
            (Nat.add_sub_cancel' (hocc_consec M).1.le).symm,
            infSlice_add, Nat.add_comm K (occ M)]
  have hS_D1 : IsSliceRealization (fun m ↦ (D m).flatMap Prod.fst) u 0 := by
    have hfn : (fun m ↦ (D m).flatMap Prod.fst) =
        fun m ↦ infSlice u (occ m + 0) (occ (m + 1) - occ m) :=
      funext fun m ↦ (decomposeBalancedPair_spec (hret_bal m)).2.1
    rw [hfn]; exact hS_ret 0
  have hS_D2 : IsSliceRealization (fun m ↦ (D m).flatMap Prod.snd) u x.length := by
    have hfn : (fun m ↦ (D m).flatMap Prod.snd) =
        fun m ↦ infSlice u (occ m + x.length) (occ (m + 1) - occ m) :=
      funext fun m ↦ (decomposeBalancedPair_spec (hret_bal m)).2.2
    rw [hfn]; exact hS_ret x.length
  have hS_w1 : IsSliceRealization (fun r ↦ (w r).1) u 0 :=
    isSliceRealization_concatBlocks hD_ne Prod.fst hw1_ne hS_D1
  have hS_w2 : IsSliceRealization (fun r ↦ (w r).2) u x.length :=
    isSliceRealization_concatBlocks hD_ne Prod.snd hw2_ne hS_D2
  let B : ℕ → List (List α × List α) := fun r ↦ (applyWord (balancedLift φ))^[n₀] [w r]
  have hB1_eq : (fun r ↦ (B r).flatMap Prod.fst) = fun r ↦ (applyWord φ)^[n₀] (w r).1 :=
    funext fun r ↦ by
      simpa using flatMap_fst_applyWord_balancedLift_iterate hne n₀
        (l := [w r]) (fun _ hq ↦ (List.mem_singleton.mp hq) ▸
          (hΓ_closed.1 (w r) (hw_mem r)).isBalancedPair)
  have hB2_eq : (fun r ↦ (B r).flatMap Prod.snd) = fun r ↦ (applyWord φ)^[n₀] (w r).2 :=
    funext fun r ↦ by
      simpa using flatMap_snd_applyWord_balancedLift_iterate hne n₀
        (l := [w r]) (fun _ hq ↦ (List.mem_singleton.mp hq) ▸
          (hΓ_closed.1 (w r) (hw_mem r)).isBalancedPair)
  have hB : ∀ r : ℕ, B r ≠ [] := fun r hr ↦ by
    have hnil : (B r).flatMap Prod.fst = [] := by rw [hr]; rfl
    exact hne.applyWord_iterate_ne_nil n₀ (hw1_ne r) ((congrFun hB1_eq r).symm.trans hnil)
  have hw'_mem : ∀ k : ℕ, concatBlocks B hB k ∈ Γ := fun k ↦ by
    rw [concatBlocks_def]
    exact hΓ_closed.mem_applyWord_balancedLift_iterate n₀
      (fun _ hq ↦ (List.mem_singleton.mp hq) ▸ hw_mem _) _ (List.getElem_mem _)
  have hw'1_ne : ∀ k : ℕ, (concatBlocks B hB k).1 ≠ [] := fun k ↦
    (hΓ_closed.1 _ (hw'_mem k)).1.1
  have hw'2_ne : ∀ k : ℕ, (concatBlocks B hB k).2 ≠ [] := fun k ↦
    (hΓ_closed.1 _ (hw'_mem k)).1.2.1
  have hS_B1 : IsSliceRealization (fun r ↦ (B r).flatMap Prod.fst) u 0 := by
    rw [hB1_eq]; simpa using isSliceRealization_applyWord_iterate hu hS_w1 n₀
  have hS_B2 : IsSliceRealization (fun r ↦ (B r).flatMap Prod.snd) u
      (((applyWord φ)^[n₀] x).length) := by
    rw [hB2_eq, ← hx.2]; exact isSliceRealization_applyWord_iterate hu hS_w2 n₀
  exact ⟨w, B, hB, hw_mem, fun _ ↦ rfl, hw'_mem,
    isSliceRealization_concatBlocks hB Prod.fst hw'1_ne hS_B1,
    isSliceRealization_concatBlocks hB Prod.snd hw'2_ne hS_B2⟩

private lemma infinite_mismatches_of_not_eventuallyPeriodic {α : Type*} [DecidableEq α]
    {u : ℕ → α} (hnot_ev : ¬ IsEventuallyPeriodicOneSided u) {t₀ : ℕ} (ht₀ : 0 < t₀)
    {w' : ℕ → List α × List α} (hw'_bal : ∀ k : ℕ, IsBalancedPair (w' k))
    (h1 : ∀ k : ℕ, (w' k).1 ≠ []) (hS1 : IsSliceRealization (fun k ↦ (w' k).1) u 0)
    (h2 : ∀ k : ℕ, (w' k).2 ≠ []) (hS2 : IsSliceRealization (fun k ↦ (w' k).2) u t₀) :
    ∀ N : ℕ, ∃ k ≥ N, (w' k).1.length ≠ 1 := by
  by_contra! hfin; obtain ⟨K₀, hK₀⟩ := hfin
  have htop := concatBlocks_of_isSliceRealization h1 hS1
  have hbot := concatBlocks_of_isSliceRealization h2 hS2
  have hcum_eq : cumLen (fun k ↦ (w' k).1) = cumLen (fun k ↦ (w' k).2) :=
    funext fun r ↦ cumLen_congr fun k _ ↦ (hw'_bal k).length_eq
  refine hnot_ev ⟨t₀, ht₀, cumLen (fun k ↦ (w' k).1) K₀, fun j hj ↦ ?_⟩
  let k := blockIdx (fun k ↦ (w' k).1) h1 j
  have hb : cumLen (fun r ↦ (w' r).1) k ≤ j ∧ j < cumLen (fun r ↦ (w' r).1) (k + 1) :=
    blockIdx_bounds h1 j
  obtain ⟨hb1, hb2⟩ := hb
  have hk_ge : K₀ ≤ k := by
    by_contra hlt
    have := (cumLen_strictMono h1).monotone (by omega : k + 1 ≤ K₀)
    omega
  obtain ⟨a, ha_eq⟩ := isCoincidence_iff_isBalancedPair_length_one.mpr ⟨hw'_bal k, hK₀ k hk_ge⟩
  have h2_b1 : cumLen (fun r ↦ (w' r).2) k ≤ j := hcum_eq ▸ hb1
  have h2_b2 : j < cumLen (fun r ↦ (w' r).2) (k + 1) := hcum_eq ▸ hb2
  have hlt1 : j - cumLen (fun r ↦ (w' r).1) k < (w' k).1.length := by
    have := cumLen_succ (fun r ↦ (w' r).1) k; omega
  have hlt2 : j - cumLen (fun r ↦ (w' r).2) k < (w' k).2.length := by
    have := cumLen_succ (fun r ↦ (w' r).2) k; omega
  have hu_j : u j = ((w' k).1)[j - cumLen (fun r ↦ (w' r).1) k]'hlt1 := by
    simpa using (congrFun htop j).symm.trans (concatBlocks_eq_getElem h1 hb1 hb2 hlt1)
  have hu_jt : u (j + t₀) = ((w' k).2)[j - cumLen (fun r ↦ (w' r).2) k]'hlt2 :=
    (congrFun hbot j).symm.trans (concatBlocks_eq_getElem h2 h2_b1 h2_b2 hlt2)
  have heq12 : (w' k).1 = (w' k).2 := by rw [ha_eq]
  rw [hu_jt, hu_j]
  revert hlt1 hlt2
  rw [← hcum_eq, heq12]
  intros; rfl

private lemma exists_alternating_runs {β : Type*} {P : β → Bool} {w : ℕ → β}
    (h0 : P (w 0) = false) (h_true : ∀ N : ℕ, ∃ m > N, P (w m) = true)
    (h_false : ∀ N : ℕ, ∃ m > N, P (w m) = false) :
    ∃ aRun bRun : ℕ → ℕ,
      aRun 0 = 0 ∧
      (∀ j : ℕ, aRun j < bRun (j + 1) ∧ bRun (j + 1) < aRun (j + 1)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ m ∈ Finset.Ico (bRun j) (aRun j), P (w m) = true) ∧
      (∀ m : ℕ, P (w m) = true → ∃ j : ℕ, 1 ≤ j ∧ bRun j ≤ m ∧ m < aRun j) := by
  let nextTrue : ℕ → ℕ := fun a ↦ Nat.find (h_true a)
  let nextFalse : ℕ → ℕ := fun b ↦ Nat.find (h_false b)
  let aRun : ℕ → ℕ := Nat.rec 0 fun _ a ↦ nextFalse (nextTrue a)
  let bRun : ℕ → ℕ := fun j ↦ match j with | 0 => 0 | j' + 1 => nextTrue (aRun j')
  have hspecT : ∀ a : ℕ, a < nextTrue a ∧ P (w (nextTrue a)) = true := fun a ↦
    Nat.find_spec (h_true a)
  have hminT : ∀ (a m : ℕ), m < nextTrue a → ¬ (a < m ∧ P (w m) = true) := fun a _ hm ↦
    Nat.find_min (h_true a) hm
  have hspecF : ∀ b : ℕ, b < nextFalse b ∧ P (w (nextFalse b)) = false := fun b ↦
    Nat.find_spec (h_false b)
  have hminF : ∀ (b m : ℕ), m < nextFalse b → ¬ (b < m ∧ P (w m) = false) := fun b _ hm ↦
    Nat.find_min (h_false b) hm
  have ha_false : ∀ j : ℕ, P (w (aRun j)) = false := fun j ↦ by
    cases j with | zero => exact h0 | succ j' => exact (hspecF (nextTrue (aRun j'))).2
  have hab_lt : ∀ j : ℕ, aRun j < bRun (j + 1) ∧ bRun (j + 1) < aRun (j + 1) := fun j ↦
    ⟨(hspecT (aRun j)).1, (hspecF (nextTrue (aRun j))).1⟩
  have hIco_true : ∀ j : ℕ, 1 ≤ j → ∀ m ∈ Finset.Ico (bRun j) (aRun j), P (w m) = true := by
    intro j hj1 m hm; cases j with
    | zero => omega
    | succ j' =>
      obtain ⟨hbm, hma⟩ := Finset.mem_Ico.mp hm
      rcases eq_or_lt_of_le hbm with rfl | hgt
      · exact (hspecT (aRun j')).2
      · by_contra hnot
        exact hminF (nextTrue (aRun j')) m hma ⟨hgt, Bool.eq_false_iff.mpr hnot⟩
  have ha_strict : StrictMono aRun :=
    strictMono_nat_of_lt_succ fun j ↦ (hab_lt j).1.trans (hab_lt j).2
  have hex_gt : ∀ m : ℕ, ∃ j : ℕ, m < aRun (j + 1) := fun m ↦
    ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) (ha_strict.id_le (m + 1))⟩
  refine ⟨aRun, bRun, rfl, hab_lt, hIco_true, fun m hm_true ↦ ?_⟩
  let j₀ := Nat.find (hex_gt m)
  have hlt_succ : m < aRun (j₀ + 1) := Nat.find_spec (hex_gt m)
  have hge_a : aRun j₀ ≤ m := by
    cases hj₀ : j₀ with
    | zero => exact Nat.zero_le m
    | succ q => have := Nat.find_min (hex_gt m) (show q < j₀ by omega); omega
  have hge_b : bRun (j₀ + 1) ≤ m := by
    by_contra hlt_b
    rcases eq_or_lt_of_le hge_a with heq | hgt_a
    · rw [← heq, ha_false j₀] at hm_true; exact Bool.false_ne_true hm_true
    · exact hminT (aRun j₀) m (lt_of_not_ge hlt_b) ⟨hgt_a, hm_true⟩
  exact ⟨j₀ + 1, Nat.succ_pos j₀, hge_b, hlt_succ⟩

private lemma card_ge_two_of_not_eventuallyPeriodic {α : Type*} [Fintype α] {u : ℕ → α}
    (hnot_ev : ¬ IsEventuallyPeriodicOneSided u) : 2 ≤ Fintype.card α := by
  by_contra hlt
  have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact hnot_ev ⟨1, zero_lt_one, 0, fun _ _ ↦ Subsingleton.elim _ _⟩

private lemma two_mul_length_le_applyWord_pow_pos {α : Type*} [Fintype α] [DecidableEq α]
    {φ : α → List α} {K : ℕ} (hK : ∀ i j : α, 0 < (incidenceMatrix φ ^ K) i j)
    (hcard : 2 ≤ Fintype.card α) (v : List α) :
    2 * v.length ≤ ((applyWord φ)^[K] v).length := by
  have hletter : ∀ a : α, 2 ≤ ((applyWord φ)^[K] [a]).length := fun a ↦ by
    rw [length_applyWord_iterate_singleton_eq_sum]
    calc 2 ≤ Fintype.card α := hcard
      _ = ∑ _j : α, 1 := by simp
      _ ≤ ∑ j : α, (incidenceMatrix φ ^ K) a j := Finset.sum_le_sum fun j _ ↦ hK a j
  induction v with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, show a :: t = [a] ++ t from rfl, applyWord_iterate_append,
      List.length_append]
    have := hletter a; omega

private lemma prefix_mismatch_card_le {α : Type*} [Fintype α] [DecidableEq α]
    {φ : α → List α} (hne : IsNonErasing φ) {Γ : Finset (List α × List α)}
    (hΓ_closed : IsBalancedPairClosed φ Γ) {L_max : ℕ} (hL_max_ge : ∀ q ∈ Γ, q.1.length ≤ L_max)
    {n₀ : ℕ} {η : ℝ} (hη : 0 < η)
    (hn₀_mis : ∀ p ∈ Γ,
      (mismatchFstLen ((applyWord (balancedLift φ))^[n₀] [p]) : ℝ) ≤
        η * (((applyWord φ)^[n₀] p.1).length : ℝ))
    {w : ℕ → List α × List α} (hw_mem : ∀ r : ℕ, w r ∈ Γ)
    {B : ℕ → List (List α × List α)} (hB : ∀ r : ℕ, B r ≠ [])
    (hB_def : ∀ r : ℕ, B r = (applyWord (balancedLift φ))^[n₀] [w r]) (N : ℕ) :
    let B_max := Γ.sup fun p ↦ ((applyWord (balancedLift φ))^[n₀] [p]).length
    (((Finset.range N).filter fun k ↦ decide ((concatBlocks B hB k).1.length ≠ 1)).card : ℝ) ≤
      η * (L_max : ℝ) * ((N : ℝ) + (B_max : ℝ)) := by
  intro B_max
  let w' := concatBlocks B hB
  let R := blockIdx B hB N
  obtain ⟨_, hR2⟩ := blockIdx_bounds hB N
  have hsub : ((Finset.range N).filter fun k ↦ decide ((w' k).1.length ≠ 1)) ⊆
      (Finset.range (cumLen B (R + 1))).filter fun k ↦ decide ((w' k).1.length ≠ 1) :=
    Finset.filter_subset_filter _ (Finset.range_mono hR2.le)
  have hcard_eq :
      ((Finset.range (cumLen B (R + 1))).filter fun k ↦ decide ((w' k).1.length ≠ 1)).card =
      (((List.range (R + 1)).flatMap B).filter fun q ↦ decide (q.1.length ≠ 1)).length := by
    rw [← infSlice_concatBlocks_zero hB (R + 1)]
    generalize cumLen B (R + 1) = M; induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.range_add_one, Finset.filter_insert, infSlice_add, zero_add, infSlice_one,
        List.filter_append, List.length_append, ← ih]
      dsimp only [w']
      by_cases h : (concatBlocks B hB M).1.length = 1
      · simp [h]
      · simp [h]
  have hflat_len : ∀ l : List (List α × List α), (∀ q ∈ l, q ∈ Γ) →
      (l.flatMap Prod.fst).length ≤ L_max * l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons q t iht =>
      intro hl
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have hqL := hL_max_ge q (hl q (List.mem_cons_self ..))
      have htL := iht fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)
      calc q.1.length + (t.flatMap Prod.fst).length ≤ L_max + L_max * t.length :=
            Nat.add_le_add hqL htL
        _ = L_max * (t.length + 1) := by ring
  have hlist_le : ∀ m : ℕ,
      ((((List.range m).flatMap B).filter fun q ↦ decide (q.1.length ≠ 1)).length : ℝ) ≤
        η * (L_max : ℝ) * (cumLen B m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp [cumLen_zero]
    | succ m ihm =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append,
        List.length_append, Nat.cast_add, cumLen_succ, Nat.cast_add, mul_add]
      refine add_le_add ihm ?_
      have hB_in_Γ : ∀ q ∈ B m, q ∈ Γ := by
        rw [hB_def m]
        exact hΓ_closed.mem_applyWord_balancedLift_iterate n₀
          (fun _ hr ↦ (List.mem_singleton.mp hr) ▸ hw_mem m)
      have hc1 : ((B m).filter fun q ↦ decide (q.1.length ≠ 1)).length ≤ mismatchFstLen (B m) :=
        count_mismatch_le_mismatchFstLen (B m) fun q hq ↦ (hΓ_closed.1 q (hB_in_Γ q hq)).1.1
      have hc2 : (mismatchFstLen (B m) : ℝ) ≤ η * (((applyWord φ)^[n₀] (w m).1).length : ℝ) := by
        rw [hB_def m]; exact hn₀_mis (w m) (hw_mem m)
      have hc3 : ((applyWord φ)^[n₀] (w m).1).length ≤ L_max * (B m).length := by
        have hfst := flatMap_fst_applyWord_balancedLift_iterate hne n₀
          (l := [w m]) (fun _ hr ↦ (List.mem_singleton.mp hr) ▸
            (hΓ_closed.1 (w m) (hw_mem m)).isBalancedPair)
        rw [List.flatMap_singleton, ← hB_def m] at hfst
        rw [← hfst]
        exact hflat_len (B m) hB_in_Γ
      calc (((B m).filter fun q ↦ decide (q.1.length ≠ 1)).length : ℝ)
          ≤ (mismatchFstLen (B m) : ℝ) := Nat.cast_le.mpr hc1
        _ ≤ η * (((applyWord φ)^[n₀] (w m).1).length : ℝ) := hc2
        _ ≤ η * ((L_max * (B m).length : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc3) hη.le
        _ = η * (L_max : ℝ) * ((B m).length : ℝ) := by push_cast; ring
  have hBR_le : (B R).length ≤ B_max := by
    rw [hB_def R]
    exact Finset.le_sup (f := fun p ↦ ((applyWord (balancedLift φ))^[n₀] [p]).length) (hw_mem R)
  have hcum_le : cumLen B (R + 1) ≤ N + B_max := by
    have hb1 := (blockIdx_bounds hB N).1
    have hcs := cumLen_succ B R
    change cumLen B R ≤ N at hb1
    omega
  calc (((Finset.range N).filter fun k ↦ decide ((w' k).1.length ≠ 1)).card : ℝ)
      ≤ (((Finset.range (cumLen B (R + 1))).filter
          fun k ↦ decide ((w' k).1.length ≠ 1)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ = ((((List.range (R + 1)).flatMap B).filter
          fun q ↦ decide (q.1.length ≠ 1)).length : ℝ) := by rw [hcard_eq]
    _ ≤ η * (L_max : ℝ) * (cumLen B (R + 1) : ℝ) := hlist_le (R + 1)
    _ ≤ η * (L_max : ℝ) * ((N : ℝ) + (B_max : ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcum_le) (by positivity)

end LiftedWordAndRuns

/-! ### Balanced-Pair Coincidence Termination Implies Eventual Periodicity or Echoing -/

section BalancedPairEchoingCriterion

/-- **Balanced-pair echoing criterion**: if `φ : α → List α` is a primitive substitution over a
finite alphabet `α`, `u : ℕ → α` is a fixed point of `φ`, and the balanced-pair algorithm on
`(u, x)` terminates with coincidence (`TerminatesWithCoincidence φ u x`), then `u` is either
eventually periodic or echoing. -/
theorem isEventuallyPeriodic_or_isEchoing_of_terminatesWithCoincidence
    {α : Type*} [Fintype α] [DecidableEq α] {φ : α → List α}
    (hprim : IsPrimitive φ) {u : ℕ → α} (hu : IsFixedPoint φ u)
    {x : List α} (hterm : TerminatesWithCoincidence φ u x) :
    InfiniteWord.IsEventuallyPeriodicOneSided u ∨ IsEchoing u := by
  by_cases hev : InfiniteWord.IsEventuallyPeriodicOneSided u
  · exact Or.inl hev
  right; rw [isEchoing_iff]; intro ε hε
  obtain ⟨hx, Γ, hcoinc, hΓ_ret⟩ := terminatesWithCoincidence_iff.mp hterm
  have hne : IsNonErasing φ := hprim.isNonErasing
  have hur : IsUniformlyRecurrentOneSided u :=
    hprim.isUniformlyRecurrentOneSided_of_isFixedPoint hu
  have _ : Nonempty α := ⟨u 0⟩
  have hα_univ : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  have hcard2 : 2 ≤ Fintype.card α := card_ge_two_of_not_eventuallyPeriodic hev
  obtain ⟨_, K_prim, _, hK_prim⟩ := isPrimitive_iff_exists_pow_pos.mp hprim
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hprim.exists_length_ratio_bound
  obtain ⟨p_ret, hp_ret⟩ := returnBalancedPairs_nonempty_of_isUniformlyRecurrent hur hx
  have hdec_ne : decomposeBalancedPair p_ret ≠ [] := fun hd ↦ by
    have hfst := (decomposeBalancedPair_spec (isBalancedPair_of_mem_returnBalancedPairs hp_ret)).2.1
    rw [hd, List.flatMap_nil] at hfst
    exact (isBalancedPair_of_mem_returnBalancedPairs hp_ret).1 hfst.symm
  obtain ⟨q_ret, hq_ret⟩ := List.exists_mem_of_ne_nil _ hdec_ne
  have hΓ_ne : Γ.Nonempty := ⟨q_ret, hΓ_ret p_ret hp_ret q_ret hq_ret⟩
  let L_max : ℕ := max 1 (Γ.sup fun q ↦ q.1.length)
  have hL_max_pos : 1 ≤ L_max := le_max_left _ _
  have hL_max_ge : ∀ q ∈ Γ, q.1.length ≤ L_max := fun q hq ↦
    (Finset.le_sup (f := fun r ↦ r.1.length) hq).trans (le_max_right _ _)
  let C_Γ : ℕ := L_max * c₀
  have hC_Γ_pos : 0 < C_Γ := Nat.mul_pos hL_max_pos hc₀_pos
  let η : ℝ := ε / (8 * (C_Γ : ℝ) * (L_max : ℝ))
  have hη_pos : 0 < η := by positivity
  obtain ⟨n₀, hn₀_coinc, hn₀_mis⟩ :=
    exists_iterate_coincidence_and_mismatch_bound hprim hcoinc hΓ_ne hη_pos
  obtain ⟨w, B, hB, hw_mem, hB_def, hw'_mem, hS_w'1, hS_w'2⟩ :=
    exists_lifted_word_iterate hne hu hur hx hcoinc.1 hΓ_ret n₀
  let w' : ℕ → List α × List α := concatBlocks B hB
  have hw'_bal : ∀ k : ℕ, IsBalancedPair (w' k) := fun k ↦
    (hcoinc.1.1 (w' k) (hw'_mem k)).isBalancedPair
  have hw'1_ne : ∀ k : ℕ, (w' k).1 ≠ [] := fun k ↦ (hw'_bal k).1
  have hw'2_ne : ∀ k : ℕ, (w' k).2 ≠ [] := fun k ↦ (hw'_bal k).2.1
  have ht₀_pos : 0 < ((applyWord φ)^[n₀] x).length :=
    List.length_pos_of_ne_nil (hne.applyWord_iterate_ne_nil n₀ hx.1)
  have hinf_mis : ∀ N : ℕ, ∃ k ≥ N, (w' k).1.length ≠ 1 :=
    infinite_mismatches_of_not_eventuallyPeriodic hev ht₀_pos hw'_bal hw'1_ne hS_w'1 hw'2_ne hS_w'2
  have hinf_coinc : ∀ N : ℕ, ∃ k ≥ N, (w' k).1.length = 1 := fun N ↦ by
    obtain ⟨q_c, hq_c, hc_prop⟩ := hn₀_coinc (w N) (hw_mem N)
    rw [← hB_def N] at hq_c
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hq_c
    have hk1 : cumLen B N ≤ cumLen B N + idx := Nat.le_add_right _ _
    have hk2 : cumLen B N + idx < cumLen B (N + 1) := by rw [cumLen_succ]; omega
    refine ⟨cumLen B N + idx, ((cumLen_strictMono hB).id_le N).trans hk1, ?_⟩
    rw [show w' (cumLen B N + idx) = (B N)[idx] by
      simpa using concatBlocks_eq_getElem hB hk1 hk2 (by omega)]
    exact (isCoincidence_iff_isBalancedPair_length_one.mp hc_prop).2
  let cut₀ : ℕ := (hinf_coinc 0).choose
  have hcut₀_eq : (w' cut₀).1.length = 1 := (hinf_coinc 0).choose_spec.2
  let w'' : ℕ → List α × List α := fun m ↦ w' (cut₀ + m)
  obtain ⟨aRun, bRun, haRun0, habRun_lt, hIco_mis, hcov_runs⟩ :=
    exists_alternating_runs (P := fun q : List α × List α ↦ decide (q.1.length ≠ 1))
      (w := w'') (by change decide ((w' (cut₀ + 0)).1.length ≠ 1) = false; simp [hcut₀_eq])
      (fun N ↦ by
        obtain ⟨k, hk, h1⟩ := hinf_mis (cut₀ + N + 1)
        refine ⟨k - cut₀, by omega, ?_⟩
        change decide ((w' (cut₀ + (k - cut₀))).1.length ≠ 1) = true
        rw [show cut₀ + (k - cut₀) = k by omega]
        exact decide_eq_true h1)
      (fun N ↦ by
        obtain ⟨k, hk, h1⟩ := hinf_coinc (cut₀ + N + 1)
        refine ⟨k - cut₀, by omega, ?_⟩
        change decide ((w' (cut₀ + (k - cut₀))).1.length ≠ 1) = false
        rw [show cut₀ + (k - cut₀) = k by omega]
        simp [h1])
  let dStep : ℕ → ℕ := fun n ↦ n * K_prim
  let topBlk : ℕ → ℕ → List α := fun n k ↦ (applyWord φ)^[dStep n] (w' k).1
  let botBlk : ℕ → ℕ → List α := fun n k ↦ (applyWord φ)^[dStep n] (w' k).2
  have htop_ne : ∀ n k : ℕ, topBlk n k ≠ [] := fun n k ↦
    hne.applyWord_iterate_ne_nil _ (hw'1_ne k)
  have hbot_ne : ∀ n k : ℕ, botBlk n k ≠ [] := fun n k ↦
    hne.applyWord_iterate_ne_nil _ (hw'2_ne k)
  have htop_bot_len : ∀ n k : ℕ, (topBlk n k).length = (botBlk n k).length := fun n k ↦ by
    have hbal : ∀ d : ℕ, IsBalancedPair ((mapPair φ)^[d] (w' k)) := fun d ↦ by
      induction d with
      | zero => exact hw'_bal k
      | succ d ih => rw [Function.iterate_succ_apply']; exact IsBalancedPair.mapPair hne ih
    have h := (hbal (dStep n)).length_eq
    rwa [mapPair_iterate] at h
  let posN : ℕ → ℕ → ℕ := fun n m ↦ cumLen (fun l ↦ topBlk n (cut₀ + l)) m
  have hpos_strict : ∀ n : ℕ, StrictMono (posN n) := fun n ↦
    cumLen_strictMono fun l ↦ htop_ne n (cut₀ + l)
  let r : ℕ → ℕ := fun n ↦ cumLen (topBlk n) cut₀
  let t : ℕ → ℕ := fun n ↦ ((applyWord φ)^[dStep n + n₀] x).length
  let s : ℕ → ℕ := fun n ↦ r n + t n
  let I : ℕ → ℕ → Finset ℕ := fun n j ↦
    match j with
    | 0 => {0}
    | j' + 1 => Finset.Icc (posN n (bRun (j' + 1))) (posN n (aRun (j' + 1)) - 1)
  have hmin_len : ∀ n : ℕ, ∃ μ > 0,
      (∀ v : List α, v ≠ [] → μ ≤ ((applyWord φ)^[dStep n] v).length) ∧
      (∀ v : List α, ((applyWord φ)^[dStep n] v).length ≤ v.length * c₀ * μ) := fun n ↦ by
    obtain ⟨b₀, _, hb₀⟩ :=
      Finset.exists_mem_eq_inf' hα_univ fun b : α ↦ ((applyWord φ)^[dStep n] [b]).length
    refine ⟨((applyWord φ)^[dStep n] [b₀]).length,
      List.length_pos_of_ne_nil (hne.applyWord_iterate_ne_nil _ (List.cons_ne_nil b₀ [])),
      fun v hv ↦ ?_, fun v ↦ length_applyWord_iterate_le_mul hc₀ (dStep n) v b₀⟩
    cases v with
    | nil => exact (hv rfl).elim
    | cons a tail =>
      rw [show a :: tail = [a] ++ tail from rfl, applyWord_iterate_append, List.length_append]
      have : ((applyWord φ)^[dStep n] [b₀]).length ≤ ((applyWord φ)^[dStep n] [a]).length := by
        rw [← hb₀]; exact Finset.inf'_le _ (Finset.mem_univ a)
      omega
  have hrs : ∀ n : ℕ, r n < s n := fun n ↦
    Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil (hne.applyWord_iterate_ne_nil _ hx.1))
  have hInt : ∀ n j : ℕ, IsNatInterval (I n j) := fun n j ↦ by
    cases j with
    | zero => exact isNatInterval_singleton 0
    | succ j' => have := (hpos_strict n) (habRun_lt j').2; exact isNatInterval_Icc (by omega)
  have hLt : ∀ n j : ℕ, NatIntervalLt (I n j) (I n (j + 1)) := fun n j ↦ by
    cases j with
    | zero =>
      refine natIntervalLt_iff.mpr fun a ha b hb ↦ ?_
      rw [Finset.mem_singleton.mp ha]
      have hb_min : posN n (bRun 1) ≤ b := (Finset.mem_Icc.mp hb).1
      have h01 : aRun 0 < bRun 1 := (habRun_lt 0).1
      have hb1_pos : 0 < bRun 1 := by omega
      have hpos1 : posN n 0 < posN n (bRun 1) := (hpos_strict n) hb1_pos
      have hz : posN n 0 = 0 := cumLen_zero _
      omega
    | succ j' =>
      refine natIntervalLt_iff.mpr fun a ha b hb ↦ ?_
      have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).1
      have := (hpos_strict n) (habRun_lt (j' + 1)).1; have := (hpos_strict n) (habRun_lt j').2
      omega
  have hcov : ∀ n i : ℕ, u (i + s n) ≠ u (i + r n) → ∃ j : ℕ, 1 ≤ j ∧ i ∈ I n j := by
    intro n i hmis
    have htop_u : concatBlocks (topBlk n) (htop_ne n) = u := by
      simpa using concatBlocks_of_isSliceRealization (htop_ne n)
        (isSliceRealization_applyWord_iterate hu hS_w'1 (dStep n))
    have hbot_u : concatBlocks (botBlk n) (hbot_ne n) = fun l ↦ u (l + t n) := by
      have hS := isSliceRealization_applyWord_iterate hu hS_w'2 (dStep n)
      have ht0 : infSlice u 0 (((applyWord φ)^[n₀] x).length) = (applyWord φ)^[n₀] x := by
        have := applyWord_iterate_infSlice_shift hu n₀ 0 x.length
        simpa [hx.2] using this.symm
      rw [ht0, ← Function.iterate_add_apply] at hS
      exact concatBlocks_of_isSliceRealization (hbot_ne n) hS
    have hcum_eq : cumLen (topBlk n) = cumLen (botBlk n) :=
      funext fun k ↦ cumLen_congr fun l _ ↦ htop_bot_len n l
    let k := blockIdx (topBlk n) (htop_ne n) (i + r n)
    have hkb : cumLen (topBlk n) k ≤ i + r n ∧ i + r n < cumLen (topBlk n) (k + 1) :=
      blockIdx_bounds (htop_ne n) (i + r n)
    obtain ⟨hkb1, hkb2⟩ := hkb
    have hk_ge : cut₀ ≤ k := by
      by_contra hlt
      have hmono := (cumLen_strictMono (htop_ne n)).monotone (by omega : k + 1 ≤ cut₀)
      have hr_def : cumLen (topBlk n) cut₀ = r n := rfl
      omega
    have hwk_not1 : (w' k).1.length ≠ 1 := fun heq1 ↦ by
      obtain ⟨a, ha_eq⟩ := isCoincidence_iff_isBalancedPair_length_one.mpr ⟨hw'_bal k, heq1⟩
      have htb_eq : topBlk n k = botBlk n k := by dsimp only [topBlk, botBlk]; rw [ha_eq]
      have hlt1 : i + r n - cumLen (topBlk n) k < (topBlk n k).length := by
        have := cumLen_succ (topBlk n) k; omega
      have h2b1 : cumLen (botBlk n) k ≤ i + r n := hcum_eq ▸ hkb1
      have h2b2 : i + r n < cumLen (botBlk n) (k + 1) := hcum_eq ▸ hkb2
      have hlt2 : i + r n - cumLen (botBlk n) k < (botBlk n k).length := by
        have := cumLen_succ (botBlk n) k; omega
      have v1 : u (i + r n) = (topBlk n k)[i + r n - cumLen (topBlk n) k]'hlt1 :=
        (congrFun htop_u (i + r n)).symm.trans
          (concatBlocks_eq_getElem (htop_ne n) hkb1 hkb2 hlt1)
      have v2 : u (i + s n) = (botBlk n k)[i + r n - cumLen (botBlk n) k]'hlt2 := by
        rw [show i + s n = (i + r n) + t n by dsimp only [s]; omega]
        exact (congrFun hbot_u (i + r n)).symm.trans
          (concatBlocks_eq_getElem (hbot_ne n) h2b1 h2b2 hlt2)
      apply hmis; rw [v2, v1]; revert hlt1 hlt2; rw [← hcum_eq, htb_eq]; intros; rfl
    have hw''_not1 : decide ((w'' (k - cut₀)).1.length ≠ 1) = true := by
      change decide ((w' (cut₀ + (k - cut₀))).1.length ≠ 1) = true
      rw [show cut₀ + (k - cut₀) = k by omega]
      exact decide_eq_true hwk_not1
    obtain ⟨j, hj1, hbj, haj⟩ := hcov_runs (k - cut₀) hw''_not1
    cases j with
    | zero => omega
    | succ j' =>
      refine ⟨j' + 1, Nat.succ_pos j', Finset.mem_Icc.mpr ?_⟩
      have hcb : cumLen (topBlk n) (cut₀ + bRun (j' + 1)) = r n + posN n (bRun (j' + 1)) :=
        (cumLen_add (topBlk n) cut₀ (bRun (j' + 1))).trans
          (by rw [← cumLen_def (fun l ↦ topBlk n (cut₀ + l))])
      have hca : cumLen (topBlk n) (cut₀ + aRun (j' + 1)) = r n + posN n (aRun (j' + 1)) :=
        (cumLen_add (topBlk n) cut₀ (aRun (j' + 1))).trans
          (by rw [← cumLen_def (fun l ↦ topBlk n (cut₀ + l))])
      have hle1 := (cumLen_strictMono (htop_ne n)).monotone
        (show cut₀ + bRun (j' + 1) ≤ k by omega)
      have hle2 := (cumLen_strictMono (htop_ne n)).monotone
        (show k + 1 ≤ cut₀ + aRun (j' + 1) by omega)
      omega
  have hden : ∃ δ₀ : ℕ, 1 ≤ δ₀ ∧ ∃ n_start : ℕ, ∀ δ ≥ δ₀, ∀ n ≥ n_start,
      ∀ hneS : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty,
        finsetDensity ((Finset.Icc 1 δ).biUnion (I n)) hneS ≤ ε := by
    let B_max : ℕ := Γ.sup fun p ↦ ((applyWord (balancedLift φ))^[n₀] [p]).length
    refine ⟨cut₀ + B_max + 1, by omega, 0, fun δ hδ n _ hneS ↦ ?_⟩
    have hδ1 : 1 ≤ δ := by omega
    obtain ⟨μ, hμ_pos, hμ_lo, hμ_hi⟩ := hmin_len n
    have ha_strict : StrictMono aRun :=
      strictMono_nat_of_lt_succ fun q ↦ (habRun_lt q).1.trans (habRun_lt q).2
    have hdisj_I : Set.PairwiseDisjoint (Finset.Icc 1 δ : Set ℕ) (I n) :=
      fun j₁ _ j₂ _ hne_j ↦ (lt_or_gt_of_ne hne_j).elim
        (fun h ↦ (NatIntervalLt.of_chain_lt (fun q ↦ (hInt n q).nonempty) (hLt n) h).disjoint)
        (fun h ↦ (NatIntervalLt.of_chain_lt (fun q ↦ (hInt n q).nonempty) (hLt n) h).disjoint.symm)
    have hdisj_run : Set.PairwiseDisjoint (Finset.Icc 1 δ : Set ℕ)
        (fun j ↦ Finset.Ico (bRun j) (aRun j)) := by
      intro j₁ hj₁ j₂ hj₂ hne_j
      wlog hlt : j₁ < j₂ generalizing j₁ j₂
      · exact (this hj₂ hj₁ hne_j.symm (lt_of_le_of_ne (not_lt.mp hlt) hne_j.symm)).symm
      refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ ?_
      cases j₂ with
      | zero => exact absurd (Finset.mem_Icc.mp hj₂).1 (by omega)
      | succ q₂ =>
        have := (Finset.mem_Ico.mp hm₁).2; have := (Finset.mem_Ico.mp hm₂).1
        have := ha_strict.monotone (by omega : j₁ ≤ q₂); have := (habRun_lt q₂).1; omega
    have hcard_I : ∀ j ∈ Finset.Icc 1 δ,
        (I n j).card = ∑ m ∈ Finset.Ico (bRun j) (aRun j), (topBlk n (cut₀ + m)).length := by
      intro j hj; cases j with
      | zero => exact absurd (Finset.mem_Icc.mp hj).1 (by omega)
      | succ j' =>
        have hlt_p := (hpos_strict n) (habRun_lt j').2
        have hadd := cumLen_add (fun l ↦ topBlk n (cut₀ + l)) (bRun (j' + 1))
          (aRun (j' + 1) - bRun (j' + 1))
        rw [Nat.add_sub_cancel' (habRun_lt j').2.le] at hadd
        change posN n (aRun (j' + 1)) = posN n (bRun (j' + 1)) + _ at hadd
        change (Finset.Icc (posN n (bRun (j' + 1))) (posN n (aRun (j' + 1)) - 1)).card = _
        rw [Nat.card_Icc, Finset.sum_Ico_eq_sum_range]; omega
    let M_δ := (Finset.Icc 1 δ).biUnion fun j ↦ Finset.Ico (bRun j) (aRun j)
    have hM_sub : M_δ ⊆ (Finset.range (aRun δ)).filter fun m ↦ decide ((w'' m).1.length ≠ 1) := by
      intro m hm; obtain ⟨j, hj, hmj⟩ := Finset.mem_biUnion.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_Ico.mp hmj).2 (ha_strict.monotone (Finset.mem_Icc.mp hj).2)),
        hIco_mis j (Finset.mem_Icc.mp hj).1 m hmj⟩
    have hnum_le : ((Finset.Icc 1 δ).biUnion (I n)).card ≤
        ((Finset.range (cut₀ + aRun δ)).filter fun k ↦ decide ((w' k).1.length ≠ 1)).card *
          C_Γ * μ := by
      rw [Finset.card_biUnion hdisj_I, Finset.sum_congr rfl hcard_I,
        ← Finset.sum_biUnion hdisj_run]
      have hsum_le : ∑ m ∈ M_δ, (topBlk n (cut₀ + m)).length ≤ M_δ.card * (C_Γ * μ) := by
        simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum fun m _ ↦
          (hμ_hi (w' (cut₀ + m)).1).trans (Nat.mul_le_mul_right μ
            (Nat.mul_le_mul_right c₀ (hL_max_ge _ (hw'_mem _))))
      have hshift_le :
          ((Finset.range (aRun δ)).filter fun m ↦ decide ((w'' m).1.length ≠ 1)).card ≤
          ((Finset.range (cut₀ + aRun δ)).filter fun k ↦ decide ((w' k).1.length ≠ 1)).card :=
        Finset.card_le_card_of_injOn (fun m ↦ cut₀ + m)
          (fun m hm ↦ by
            dsimp only
            obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
            have hm_lt : m < aRun δ := Finset.mem_range.mp hm1
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm2⟩)
          (fun a _ b _ h ↦ by dsimp only at h; omega)
      calc ∑ m ∈ M_δ, (topBlk n (cut₀ + m)).length ≤ M_δ.card * (C_Γ * μ) := hsum_le
        _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_le_card hM_sub).trans hshift_le)
        _ = _ := (Nat.mul_assoc _ C_Γ μ).symm
    have haRun_2δ : 2 * δ ≤ aRun δ := by
      clear hM_sub hnum_le hdisj_I hdisj_run hcard_I hneS hδ hδ1
      induction δ with | zero => simp | succ q ihq => have := habRun_lt q; omega
    have hpos_ge : aRun δ * μ ≤ posN n (aRun δ) := by
      dsimp only [posN]
      rw [cumLen_def]
      simpa [Finset.sum_const, smul_eq_mul] using
        Finset.sum_le_sum fun l (_ : l ∈ Finset.range (aRun δ)) ↦ hμ_lo _ (hw'1_ne (cut₀ + l))
    have hmax_eq : ((Finset.Icc 1 δ).biUnion (I n)).max' hneS = posN n (aRun δ) - 1 := by
      rw [max'_biUnion_Icc_one_eq_max' (fun q ↦ (hInt n q).nonempty) (hLt n) hδ1 hneS]
      cases δ with
      | zero => omega
      | succ q =>
        have := (hpos_strict n) (habRun_lt q).2
        exact max'_Icc_eq (by omega) _
    have hpos2 : 2 ≤ posN n (aRun δ) := by
      have : 2 * δ ≤ aRun δ * μ := haRun_2δ.trans (Nat.le_mul_of_pos_right _ hμ_pos); omega
    have hden_lb : (aRun δ : ℝ) * (μ : ℝ) / 2 ≤
        (((Finset.Icc 1 δ).biUnion (I n)).max' hneS : ℝ) := by
      rw [hmax_eq, Nat.cast_sub (by omega : 1 ≤ posN n (aRun δ))]
      have : (2 : ℝ) ≤ (posN n (aRun δ) : ℝ) := by exact_mod_cast hpos2
      have : (aRun δ : ℝ) * (μ : ℝ) ≤ (posN n (aRun δ) : ℝ) := by exact_mod_cast hpos_ge
      linarith
    have hlb_pos : (0 : ℝ) < (aRun δ : ℝ) * (μ : ℝ) / 2 := by
      have : 0 < aRun δ := by omega
      positivity
    rw [finsetDensity_def, div_le_iff₀ (by linarith)]
    have hmis_R := prefix_mismatch_card_le hne hcoinc.1 hL_max_ge hη_pos hn₀_mis hw_mem hB hB_def
      (cut₀ + aRun δ)
    have hextra : (cut₀ : ℝ) + (B_max : ℝ) ≤ (aRun δ : ℝ) := by
      exact_mod_cast (by omega : cut₀ + B_max ≤ aRun δ)
    calc (((Finset.Icc 1 δ).biUnion (I n)).card : ℝ)
        ≤ (((Finset.range (cut₀ + aRun δ)).filter
            fun k ↦ decide ((w' k).1.length ≠ 1)).card : ℝ) * (C_Γ : ℝ) * (μ : ℝ) := by
          exact_mod_cast hnum_le
      _ ≤ (η * (L_max : ℝ) * (((cut₀ + aRun δ : ℕ) : ℝ) + (B_max : ℝ))) *
            (C_Γ : ℝ) * (μ : ℝ) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmis_R (Nat.cast_nonneg C_Γ)) (Nat.cast_nonneg μ)
      _ ≤ (η * (L_max : ℝ) * (2 * (aRun δ : ℝ))) * (C_Γ : ℝ) * (μ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity))
            (Nat.cast_nonneg C_Γ)) (Nat.cast_nonneg μ)
      _ = (ε / 2) * ((aRun δ : ℝ) * (μ : ℝ) / 2) := by
          dsimp only [η]; field_simp [hC_Γ_pos.ne', (show (L_max : ℝ) ≠ 0 by positivity)]; ring
      _ ≤ ε * (((Finset.Icc 1 δ).biUnion (I n)).max' hneS : ℝ) :=
          (mul_le_mul_of_nonneg_right (by linarith) hlb_pos.le).trans
            (mul_le_mul_of_nonneg_left hden_lb hε.le)
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun n ↦ by
    have hr_le : r n ≤ r (n + 1) := by
      dsimp only [r]
      rw [cumLen_def, cumLen_def]
      exact Finset.sum_le_sum fun k _ ↦ by
        have hstep : topBlk (n + 1) k = (applyWord φ)^[K_prim] (topBlk n k) := by
          dsimp only [topBlk, dStep]; rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply]
        rw [hstep]
        have := two_mul_length_le_applyWord_pow_pos hK_prim hcard2 (topBlk n k); omega
    have ht_lt : t n < t (n + 1) := by
      have hstep : (applyWord φ)^[dStep (n + 1) + n₀] x =
          (applyWord φ)^[K_prim] ((applyWord φ)^[dStep n + n₀] x) := by
        dsimp only [dStep]
        rw [Nat.succ_mul, show n * K_prim + K_prim + n₀ = K_prim + (n * K_prim + n₀) by ring,
          Function.iterate_add_apply]
      have hpos_t : 0 < t n :=
        List.length_pos_of_ne_nil (hne.applyWord_iterate_ne_nil (dStep n + n₀) hx.1)
      have h2 : 2 * t n ≤ t (n + 1) := by
        dsimp only [t]; rw [hstep]; exact two_mul_length_le_applyWord_pow_pos hK_prim hcard2 _
      omega
    dsimp only [s]; omega
  let x₀ := (applyWord φ)^[n₀] x
  have hx₀_ne : x₀ ≠ [] := hne.applyWord_iterate_ne_nil n₀ hx.1
  let C_s : ℕ := (cut₀ * L_max + x₀.length) * c₀
  have hCs_pos : 0 < C_s :=
    Nat.mul_pos (Nat.add_pos_right _ (List.length_pos_of_ne_nil hx₀_ne)) hc₀_pos
  have hs_le_Cs : ∀ (n μ : ℕ),
      (∀ v : List α, ((applyWord φ)^[dStep n] v).length ≤ v.length * c₀ * μ) →
      s n ≤ C_s * μ := fun n μ hμ_hi ↦ by
    have hr_ub : r n ≤ cut₀ * (L_max * c₀ * μ) := by
      dsimp only [r]
      rw [cumLen_def]
      simpa [Finset.sum_const, smul_eq_mul] using
        Finset.sum_le_sum fun k (_ : k ∈ Finset.range cut₀) ↦
          (hμ_hi (w' k).1).trans (Nat.mul_le_mul_right μ
            (Nat.mul_le_mul_right c₀ (hL_max_ge _ (hw'_mem k))))
    have ht_ub : t n ≤ x₀.length * c₀ * μ := by
      rw [show t n = ((applyWord φ)^[dStep n] x₀).length by
        dsimp only [t, x₀]; rw [Function.iterate_add_apply]]
      exact hμ_hi x₀
    dsimp only [s, C_s]
    calc r n + t n ≤ cut₀ * (L_max * c₀ * μ) + x₀.length * c₀ * μ := Nat.add_le_add hr_ub ht_ub
      _ = (cut₀ * L_max + x₀.length) * c₀ * μ := by ring
  have hgap1 : ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁,
      c₁ * (s n : ℝ) ≤ ((s n - r n : ℕ) : ℝ) := by
    refine ⟨1 / (C_s : ℝ), by positivity, 0, fun n _ ↦ ?_⟩
    obtain ⟨μ, _, hμ_lo, hμ_hi⟩ := hmin_len n
    have ht_ge : μ ≤ s n - r n := by
      rw [show s n - r n = ((applyWord φ)^[dStep n] x₀).length by
        dsimp only [s, t, x₀]; rw [Function.iterate_add_apply]; omega]
      exact hμ_lo x₀ hx₀_ne
    rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (C_s : ℝ))]
    exact_mod_cast (hs_le_Cs n μ hμ_hi).trans (Nat.mul_le_mul_left C_s ht_ge)
  have hgap2 : ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ j : ℕ, ∀ h₁ h₂,
      c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ) := by
    refine ⟨1 / (C_s : ℝ), by positivity, 0, fun n _ j h₁ h₂ ↦ ?_⟩
    obtain ⟨μ, _, hμ_lo, hμ_hi⟩ := hmin_len n
    have hdist_ge : μ ≤ natSetDist (I n j) (I n (j + 1)) h₁ h₂ := by
      rw [natSetDist_eq_min_sub_max (hLt n j)]
      cases j with
      | zero =>
        have hlt1 : posN n (bRun 1) < posN n (aRun 1) := (hpos_strict n) (habRun_lt 0).2
        rw [Finset.mem_singleton.mp ((I n 0).max'_mem h₁),
          show (I n (0 + 1)).min' h₂ = posN n (bRun 1) from
            min'_Icc_eq (a := posN n (bRun 1)) (b := posN n (aRun 1) - 1) (by omega) h₂,
          Nat.sub_zero]
        have hp1 : μ ≤ posN n 1 := by
          dsimp only [posN]
          rw [cumLen_one]
          exact hμ_lo _ (hw'1_ne (cut₀ + 0))
        have h01 : aRun 0 < bRun 1 := (habRun_lt 0).1
        exact hp1.trans ((hpos_strict n).monotone (by omega))
      | succ j' =>
        have hlt_j := (hpos_strict n) (habRun_lt j').2
        have hlt_j1 := (hpos_strict n) (habRun_lt (j' + 1)).2
        rw [show (I n (j' + 1)).max' h₁ = posN n (aRun (j' + 1)) - 1 from
            max'_Icc_eq (by omega) h₁,
          show (I n (j' + 1 + 1)).min' h₂ = posN n (bRun (j' + 1 + 1)) from
            min'_Icc_eq (by omega) h₂]
        have hstep : posN n (aRun (j' + 1)) + (topBlk n (cut₀ + aRun (j' + 1))).length ≤
            posN n (bRun (j' + 1 + 1)) := by
          have hab1 := (habRun_lt (j' + 1)).1
          calc posN n (aRun (j' + 1)) + (topBlk n (cut₀ + aRun (j' + 1))).length
              = posN n (aRun (j' + 1) + 1) := (cumLen_succ _ _).symm
            _ ≤ posN n (bRun (j' + 1 + 1)) := (hpos_strict n).monotone (by omega)
        have hμ_blk : μ ≤ (topBlk n (cut₀ + aRun (j' + 1))).length :=
          hμ_lo _ (hw'1_ne (cut₀ + aRun (j' + 1)))
        omega
    rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (C_s : ℝ))]
    exact_mod_cast (hs_le_Cs n μ hμ_hi).trans (Nat.mul_le_mul_left C_s hdist_ge)
  exact ⟨r, s, I, hrs, fun _ ↦ rfl, hInt, hLt, hcov, hden, hs_mono, hgap1, hgap2⟩

/-- Every fixed point `u` of a primitive substitution `φ` on which the balanced-pair algorithm
terminates with coincidence is echoing. -/
theorem isEchoing_of_terminatesWithCoincidence
    {α : Type*} [Fintype α] [DecidableEq α] {φ : α → List α}
    (hprim : IsPrimitive φ) {u : ℕ → α} (hu : IsFixedPoint φ u)
    {x : List α} (hterm : TerminatesWithCoincidence φ u x) :
    IsEchoing u :=
  (isEventuallyPeriodic_or_isEchoing_of_terminatesWithCoincidence hprim hu hterm).elim
    isEchoing_of_isEventuallyPeriodicOneSided id

end BalancedPairEchoingCriterion

/-! ### Echoing Pisot Substitutions and the Cobham–Pisot Dichotomy -/

section PisotEchoingAndDichotomy

/-- Every fixed point `u` of an irreducible Pisot substitution `φ` with pure discrete spectrum is
echoing. -/
theorem isEchoing_of_hasPureDiscreteSpectrum
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α} (hu : IsFixedPoint φ u)
    (hpds : HasPureDiscreteSpectrum φ) :
    IsEchoing u := by
  obtain ⟨x, _, hterm⟩ := exists_terminatesWithCoincidence_of_hasPureDiscreteSpectrum hφ hu hpds
  exact isEchoing_of_terminatesWithCoincidence hφ.isPrimitive hu hterm

/-- **Unconditional binary Pisot echoing**: every fixed point `u` of an irreducible Pisot
substitution `φ` over a two-letter finite alphabet `α` (`Fintype.card α = 2`) is echoing. -/
theorem isEchoing_of_isIrreduciblePisot_card_eq_two
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 2)
    {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α} (hu : IsFixedPoint φ u) :
    IsEchoing u := by
  let _ : TopologicalSpace α := ⊥
  have _ : DiscreteTopology α := ⟨rfl⟩
  obtain ⟨x, _, hterm⟩ :=
    exists_terminatesWithCoincidence_of_isIrreduciblePisot_card_eq_two hcard hφ hu
  exact isEchoing_of_terminatesWithCoincidence hφ.isPrimitive hu hterm

/-- **Conditional general Pisot echoing**: assuming `PisotSubstitutionConjecture`, every fixed point
`u` of an irreducible Pisot substitution `φ` over any finite alphabet `α` is echoing. -/
theorem isEchoing_of_isIrreduciblePisot_pisotConjecture
    (hconj : PisotSubstitutionConjecture) {α : Type*} [Fintype α] [DecidableEq α]
    {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α} (hu : IsFixedPoint φ u) :
    IsEchoing u := by
  let _ : TopologicalSpace α := ⊥
  have _ : DiscreteTopology α := ⟨rfl⟩
  obtain ⟨x, _, hterm⟩ :=
    exists_terminatesWithCoincidence_of_pisotSubstitutionConjecture hconj hφ hu
  exact isEchoing_of_terminatesWithCoincidence hφ.isPrimitive hu hterm

/-- **Unconditional binary Cobham–Pisot dichotomy (fixed points)**: for any fixed point
`u : ℕ → Fin 2` of an irreducible Pisot substitution `φ : Fin 2 → List (Fin 2)` and any
`ℚ`-algebraic complex number `β` with `1 < ‖β‖`, `wordValue u β` is either transcendental over `ℚ`
or belongs to `IntermediateField.adjoin ℚ {β}`. -/
theorem transcendental_or_mem_adjoin_of_binary_pisot_fixedPoint
    {φ : Fin 2 → List (Fin 2)} (hφ : IsIrreduciblePisot φ) {u : ℕ → Fin 2} (hu : IsFixedPoint φ u)
    {β : ℂ} (hβ_alg : IsAlgebraic ℚ β) (hβ_norm : 1 < ‖β‖) :
    Transcendental ℚ (wordValue u β) ∨
      wordValue u β ∈ IntermediateField.adjoin ℚ ({β} : Set ℂ) :=
  transcendental_or_mem_adjoin_of_isEchoing
    (isEchoing_of_isIrreduciblePisot_card_eq_two (Fintype.card_fin 2) hφ hu) hβ_alg hβ_norm

/-- **Unconditional binary Cobham–Pisot dichotomy (morphic codings)**: for any fixed point
`u : ℕ → α` of an irreducible Pisot substitution `φ : α → List α` on a two-letter alphabet
(`Fintype.card α = 2`), any letter coding `g : α → Fin b`, and any `ℚ`-algebraic complex number
`β` with `1 < ‖β‖`, `wordValue (g ∘ u) β` is either transcendental over `ℚ` or belongs to
`IntermediateField.adjoin ℚ {β}`. -/
theorem transcendental_or_mem_adjoin_of_binary_pisot_morphic
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 2)
    {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α} (hu : IsFixedPoint φ u)
    {b : ℕ} (g : α → Fin b) {β : ℂ} (hβ_alg : IsAlgebraic ℚ β) (hβ_norm : 1 < ‖β‖) :
    Transcendental ℚ (wordValue (g ∘ u) β) ∨
      wordValue (g ∘ u) β ∈ IntermediateField.adjoin ℚ ({β} : Set ℂ) :=
  transcendental_or_mem_adjoin_of_isEchoing
    ((isEchoing_of_isIrreduciblePisot_card_eq_two hcard hφ hu).comp g) hβ_alg hβ_norm

/-- **Conditional Cobham–Pisot dichotomy (fixed points)**: assuming `PisotSubstitutionConjecture`,
for any fixed point `u : ℕ → Fin b` of an irreducible Pisot substitution `φ : Fin b → List (Fin b)`
and any `ℚ`-algebraic complex number `β` with `1 < ‖β‖`, `wordValue u β` is either transcendental
over `ℚ` or belongs to `IntermediateField.adjoin ℚ {β}`. -/
theorem transcendental_or_mem_adjoin_of_pisot_fixedPoint_pisotConjecture
    (hconj : PisotSubstitutionConjecture) {b : ℕ}
    {φ : Fin b → List (Fin b)} (hφ : IsIrreduciblePisot φ) {u : ℕ → Fin b} (hu : IsFixedPoint φ u)
    {β : ℂ} (hβ_alg : IsAlgebraic ℚ β) (hβ_norm : 1 < ‖β‖) :
    Transcendental ℚ (wordValue u β) ∨
      wordValue u β ∈ IntermediateField.adjoin ℚ ({β} : Set ℂ) :=
  transcendental_or_mem_adjoin_of_isEchoing
    (isEchoing_of_isIrreduciblePisot_pisotConjecture hconj hφ hu) hβ_alg hβ_norm

/-- **Conditional Cobham–Pisot dichotomy (morphic codings)**: assuming
`PisotSubstitutionConjecture`, for any fixed point `u : ℕ → α` of an irreducible Pisot substitution
`φ : α → List α` over a finite alphabet `α`, any letter coding `g : α → Fin b`, and any
`ℚ`-algebraic complex number `β` with `1 < ‖β‖`, `wordValue (g ∘ u) β` is either transcendental
over `ℚ` or belongs to `IntermediateField.adjoin ℚ {β}`. -/
theorem transcendental_or_mem_adjoin_of_pisot_morphic_pisotConjecture
    (hconj : PisotSubstitutionConjecture) {α : Type*} [Fintype α] [DecidableEq α]
    {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α} (hu : IsFixedPoint φ u)
    {b : ℕ} (g : α → Fin b) {β : ℂ} (hβ_alg : IsAlgebraic ℚ β) (hβ_norm : 1 < ‖β‖) :
    Transcendental ℚ (wordValue (g ∘ u) β) ∨
      wordValue (g ∘ u) β ∈ IntermediateField.adjoin ℚ ({β} : Set ℂ) :=
  transcendental_or_mem_adjoin_of_isEchoing
    ((isEchoing_of_isIrreduciblePisot_pisotConjecture hconj hφ hu).comp g) hβ_alg hβ_norm

end PisotEchoingAndDichotomy

end Papers.arxiv_2405_05279
