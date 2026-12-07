module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Dun Qiu, "On a family of
   universal cycles for multi-dimensional permutations", arXiv:2408.05984,
   https://arxiv.org/abs/2408.05984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05984.GreedyUniversalCycle
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Row-Complement Family of Universal Cycles for Multi-Dimensional Permutations

This module formalizes Remark 2.7 and the accompanying $U_{3;3}$, $U_3 = 142342$, and
non-universal-cycle counterexamples from Sections 1.6 and 2 of Sergey Kitaev and Dun Qiu,
*"On a family of universal cycles for multi-dimensional permutations"* (`arXiv:2408.05984`), under
standard Lean axioms:

1. **Row-complementation and preservation of universal cycles (Section 2, Remark 2.7)**:
   `WordMatrix.rowComplement U mask` complements the rows of an $r \times L$ word matrix `U`
   selected by `mask : Fin r → Bool` by sorting the distinct letters appearing in each selected row
   and swapping the smallest letter with the largest letter, the second smallest with the second
   largest, and so on (leaving unselected rows unchanged). We prove that row-complementation
   preserves row distinctness (`WordMatrix.hasDistinctRows_rowComplement`), acts on cyclic
   $n$-window reduced forms by left-multiplying selected rows by `Fin.revPerm`
   (`WordMatrix.red_cyclicWindow_rowComplement`), and preserves the universal cycle property on any
   universal cycle (`IsMultiDimPermUniversalCycle.rowComplement`), including words with globally
   repeated letters such as $U_3 = 142342$ (`exampleUCycle142342`,
   `exampleUCycle142342_isUniversalCycle`, `exampleUCycle142342_rowComplement`).
2. **Cardinality $2^{d-1}$ of the greedy u-cycle family (Section 2, Remark 2.7)**:
   For $d \ge 2$ and $n \ge 2$, $L = (n!)^{d-1}$ is even, so on any row-distinct
   $(d - 1) \times L$ word matrix every row has $L$ distinct letters and no entry is fixed by
   row-complementation. Consequently, the $2^{d-1}$ row-complements already have pairwise distinct
   prefixes of length $n - 1$ (`rowComplement_prefix_injective`), yielding $2^{d-1}$ distinct
   universal cycles when applied to `greedyCycle d n hn` (`rowComplement_greedyCycle_injective`,
   `card_greedyCycleFamily`).
3. **Explicit $U_{3;3}$ illustration and negative witnesses for row reversal and cyclic shift**:
   We verify the explicit $2 \times 36$ universal cycle $U_{3;3}$ from Section 2
   (`exampleUCycle33_isUniversalCycle`), confirm that complementing its second row yields the
   exact matrix displayed after Remark 2.7 (`exampleUCycle33_rowComplement_snd`), and prove that
   reversing row 1 (`exampleUCycle33_rowReverse_not_ucycle`) or cyclically shifting row 1 by 1
   (`exampleUCycle33_rowCyclicShift_not_ucycle`) fails to produce a universal cycle for
   $3$-dimensional $3$-permutations.

## Main declarations

- `WordMatrix.rowComplement`, `WordMatrix.rowComplement_apply_lt_iff_of_mask`,
  `WordMatrix.rowComplement_apply_of_not_mask`, `WordMatrix.rowComplement_apply_eq_iff`,
  `WordMatrix.hasDistinctRows_rowComplement`, `WordMatrix.red_cyclicWindow_rowComplement`,
  `IsMultiDimPermUniversalCycle.rowComplement`
- `rowComplement_prefix_injective`, `rowComplement_greedyCycle_injective`, `card_greedyCycleFamily`
- `exampleUCycle33`, `exampleUCycle33ComplementSnd`, `exampleUCycle33_isUniversalCycle`,
  `exampleUCycle33_rowComplement_snd`
- `exampleUCycle142342`, `exampleUCycle142342_isUniversalCycle`, `exampleUCycle142342_rowComplement`
- `WordMatrix.rowReverse`, `WordMatrix.rowCyclicShift`,
  `exampleUCycle33_rowReverse_not_ucycle`, `exampleUCycle33_rowCyclicShift_not_ucycle`
-/

public section

namespace Papers.arxiv_2408_05984

open Finset Function

section RowComplementAndUniversalCycles

/-- Complement the rows of an $r \times L$ word matrix `U` selected by `mask : Fin r → Bool` by
swapping the smallest letter with the largest letter, the next smallest with the next largest,
and so on within each selected row (leaving unselected rows unchanged). -/
def WordMatrix.rowComplement {r L : ℕ} (U : WordMatrix r L ℕ) (mask : Fin r → Bool) :
    WordMatrix r L ℕ :=
  fun j c ↦
    if mask j then
      let S := (Finset.univ.image (U j)).sort (· ≤ ·)
      let idx := S.length - 1 - S.idxOf (U j c)
      if h : idx < S.length then S[idx] else U j c
    else U j c

lemma WordMatrix.rowComplement_def {r L : ℕ} (U : WordMatrix r L ℕ) (mask : Fin r → Bool) :
    U.rowComplement mask =
      fun j c ↦
        if mask j then
          let S := (Finset.univ.image (U j)).sort (· ≤ ·)
          let idx := S.length - 1 - S.idxOf (U j c)
          if h : idx < S.length then S[idx] else U j c
        else U j c := by
  rfl

@[simp, grind =]
theorem WordMatrix.rowComplement_apply {r L : ℕ} (U : WordMatrix r L ℕ) (mask : Fin r → Bool)
    (j : Fin r) (c : Fin L) :
    U.rowComplement mask j c =
      if mask j then
        let S := (Finset.univ.image (U j)).sort (· ≤ ·)
        let idx := S.length - 1 - S.idxOf (U j c)
        if h : idx < S.length then S[idx] else U j c
      else U j c := by
  rfl

private lemma sort_pairwise_lt (A : Finset ℕ) : (A.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (A.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort A (· ≤ ·)
  have hne : (A.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup A (· ≤ ·)
  exact (hle.and hne).imp fun {a b} ⟨hab, hne'⟩ ↦ lt_of_le_of_ne hab hne'

private lemma sort_getElem_lt_iff {A : Finset ℕ} {i j : ℕ}
    (hi : i < (A.sort (· ≤ ·)).length) (hj : j < (A.sort (· ≤ ·)).length) :
    (A.sort (· ≤ ·))[i] < (A.sort (· ≤ ·))[j] ↔ i < j := by
  have hpw := List.pairwise_iff_getElem.mp (sort_pairwise_lt A)
  refine ⟨fun hlt ↦ ?_, fun hij ↦ hpw i j hi hj hij⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (hpw j i hj hi hji) (lt_asymm hlt)

private lemma sort_getElem_eq_iff {A : Finset ℕ} {i j : ℕ}
    (hi : i < (A.sort (· ≤ ·)).length) (hj : j < (A.sort (· ≤ ·)).length) :
    (A.sort (· ≤ ·))[i] = (A.sort (· ≤ ·))[j] ↔ i = j := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  rcases lt_trichotomy i j with hij | heq' | hji
  · exact absurd heq (ne_of_lt ((sort_getElem_lt_iff hi hj).mpr hij))
  · exact heq'
  · exact absurd heq.symm (ne_of_lt ((sort_getElem_lt_iff hj hi).mpr hji))

private lemma sort_idxOf_eq_card_lt {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    (A.sort (· ≤ ·)).idxOf x = #{y ∈ A | y < x} := by
  let S := A.sort (· ≤ ·)
  have hxS : x ∈ S := (Finset.mem_sort (· ≤ ·)).mpr hx
  have hltS : S.idxOf x < S.length := List.idxOf_lt_length_of_mem hxS
  have hget : S[S.idxOf x] = x := List.getElem_idxOf hltS
  have hbij : #{y ∈ A | y < x} =
      (Finset.univ.filter fun t : Fin S.length ↦ t.1 < S.idxOf x).card := by
    refine Finset.card_bij (fun y hy ↦ ⟨S.idxOf y, List.idxOf_lt_length_of_mem
        ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hy).1)⟩) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hyS : y ∈ S := (Finset.mem_sort (· ≤ ·)).mpr hy.1
      have hlt_y : S.idxOf y < S.length := List.idxOf_lt_length_of_mem hyS
      rw [← sort_getElem_lt_iff hlt_y hltS, List.getElem_idxOf hlt_y, hget]
      exact hy.2
    · intro y₁ hy₁ y₂ hy₂ h
      have h1S : y₁ ∈ S := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hy₁).1
      have h2S : y₂ ∈ S := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hy₂).1
      have hidx : S.idxOf y₁ = S.idxOf y₂ := congrArg Fin.val h
      have he1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h1S)
      have he2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h2S)
      rw [← he1, ← he2]
      simp only [hidx]
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨S[t.1], Finset.mem_filter.mpr
        ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem t.2), ?_⟩, ?_⟩
      · have hlt : S[t.1] < S[S.idxOf x] := (sort_getElem_lt_iff t.2 hltS).mpr ht.2
        rwa [hget] at hlt
      · apply Fin.ext
        have ht_mem : S[t.1] ∈ S := List.getElem_mem t.2
        have ht_lt := List.idxOf_lt_length_of_mem ht_mem
        exact (sort_getElem_eq_iff ht_lt t.2).mp (List.getElem_idxOf ht_lt)
  rw [hbij]
  have hfilt : (Finset.univ.filter fun t : Fin S.length ↦ t.1 < S.idxOf x) =
      Finset.Iio ⟨S.idxOf x, hltS⟩ := by
    ext t
    simp [Fin.lt_def]
  rw [hfilt, Fin.card_Iio]

private lemma sort_complement_eq {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A)
    (hcard : #{z ∈ A | z < y} + #{z ∈ A | z < x} + 1 = A.card) :
    let S := A.sort (· ≤ ·)
    let idx := S.length - 1 - S.idxOf x
    (if h : idx < S.length then S[idx] else x) = y := by
  dsimp only
  set S := A.sort (· ≤ ·)
  have hxS : x ∈ S := (Finset.mem_sort (· ≤ ·)).mpr hx
  have hyS : y ∈ S := (Finset.mem_sort (· ≤ ·)).mpr hy
  have hlt_x : S.idxOf x < S.length := List.idxOf_lt_length_of_mem hxS
  have hlt_y : S.idxOf y < S.length := List.idxOf_lt_length_of_mem hyS
  have hlen : S.length = A.card := Finset.length_sort (· ≤ ·)
  have heq_idx : S.length - 1 - S.idxOf x = S.idxOf y := by
    have hx' : S.idxOf x = #{z ∈ A | z < x} := sort_idxOf_eq_card_lt hx
    have hy' : S.idxOf y = #{z ∈ A | z < y} := sort_idxOf_eq_card_lt hy
    omega
  split_ifs with hidx
  · have hget_y : S[S.idxOf y] = y := List.getElem_idxOf hlt_y
    rw [← hget_y]
    simp only [heq_idx]
  · exfalso
    omega

/-- On complemented rows (`mask j = true`), `WordMatrix.rowComplement` reverses strict order. -/
theorem WordMatrix.rowComplement_apply_lt_iff_of_mask {r L : ℕ} (U : WordMatrix r L ℕ)
    {mask : Fin r → Bool} {j : Fin r} (hm : mask j = true) (c₁ c₂ : Fin L) :
    U.rowComplement mask j c₁ < U.rowComplement mask j c₂ ↔ U j c₂ < U j c₁ := by
  simp only [WordMatrix.rowComplement_apply, hm, ↓reduceIte]
  set S := (Finset.univ.image (U j)).sort (· ≤ ·)
  have h1S : U j c₁ ∈ S :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ c₁))
  have h2S : U j c₂ ∈ S :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ c₂))
  have hlt1 : S.idxOf (U j c₁) < S.length := List.idxOf_lt_length_of_mem h1S
  have hlt2 : S.idxOf (U j c₂) < S.length := List.idxOf_lt_length_of_mem h2S
  split_ifs with h1 h2
  · rw [sort_getElem_lt_iff h1 h2]
    have hidx_lt : S.idxOf (U j c₂) < S.idxOf (U j c₁) ↔ U j c₂ < U j c₁ := by
      rw [← sort_getElem_lt_iff hlt2 hlt1, List.getElem_idxOf hlt2, List.getElem_idxOf hlt1]
    rw [← hidx_lt]
    omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- On uncomplemented rows (`mask j = false`), `WordMatrix.rowComplement` leaves entries
unchanged. -/
theorem WordMatrix.rowComplement_apply_of_not_mask {r L : ℕ} (U : WordMatrix r L ℕ)
    {mask : Fin r → Bool} {j : Fin r} (hm : mask j = false) (c : Fin L) :
    U.rowComplement mask j c = U j c := by
  simp [WordMatrix.rowComplement_apply, hm]

/-- Within every row, `WordMatrix.rowComplement` preserves entry equality and distinctness. -/
theorem WordMatrix.rowComplement_apply_eq_iff {r L : ℕ} (U : WordMatrix r L ℕ)
    (mask : Fin r → Bool) (j : Fin r) (c₁ c₂ : Fin L) :
    U.rowComplement mask j c₁ = U.rowComplement mask j c₂ ↔ U j c₁ = U j c₂ := by
  by_cases hm : mask j
  · simp only [WordMatrix.rowComplement_apply, hm, ↓reduceIte]
    set S := (Finset.univ.image (U j)).sort (· ≤ ·)
    have h1S : U j c₁ ∈ S :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ c₁))
    have h2S : U j c₂ ∈ S :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ c₂))
    have hlt1 : S.idxOf (U j c₁) < S.length := List.idxOf_lt_length_of_mem h1S
    have hlt2 : S.idxOf (U j c₂) < S.length := List.idxOf_lt_length_of_mem h2S
    split_ifs with h1 h2
    · rw [sort_getElem_eq_iff h1 h2]
      have hidx_eq : S.idxOf (U j c₁) = S.idxOf (U j c₂) ↔ U j c₁ = U j c₂ := by
        rw [← sort_getElem_eq_iff hlt1 hlt2, List.getElem_idxOf hlt1, List.getElem_idxOf hlt2]
      rw [← hidx_eq]
      omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · have hmf : mask j = false := Bool.eq_false_iff.mpr hm
    simp [WordMatrix.rowComplement_apply, hmf]

/-- Row-complementation preserves the property of having distinct elements in each row. -/
theorem WordMatrix.hasDistinctRows_rowComplement {r L : ℕ} {U : WordMatrix r L ℕ}
    (hU : U.HasDistinctRows) (mask : Fin r → Bool) :
    (U.rowComplement mask).HasDistinctRows :=
  fun j _ _ heq ↦ hU j ((WordMatrix.rowComplement_apply_eq_iff U mask j _ _).mp heq)

/-- When row `j` of `U` has distinct elements, the standardized value `(U.red j c).1` equals the
number of entries in row `j` strictly smaller than `U j c`. -/
theorem WordMatrix.red_val_eq_card_lt {r L : ℕ} {U : WordMatrix r L ℕ}
    (hU : U.HasDistinctRows) (j : Fin r) (c : Fin L) :
    (U.red j c).1 = #{c' : Fin L | U j c' < U j c} := by
  have hfilt : (Finset.univ.filter fun c' : Fin L ↦ U j c' < U j c) =
      Finset.univ.image (fun t : Fin (U.red j c).1 ↦ (U.red j).symm ⟨t.1, by omega⟩) := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [← WordMatrix.red_apply_lt_iff_of_injective (hU j)]
    refine ⟨fun hlt ↦ ⟨⟨(U.red j c').1, hlt⟩, (U.red j).symm_apply_apply c'⟩, ?_⟩
    rintro ⟨t, rfl⟩
    simp only [Equiv.apply_symm_apply]
    exact t.2
  rw [hfilt, Finset.card_image_of_injective _ (fun t₁ t₂ h ↦
    Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val ((U.red j).symm.injective h))),
    Finset.card_univ, Fintype.card_fin]

/-- Complementing rows of a word matrix `U` acts on the reduced form of any cyclic $n$-window
having distinct row entries by left-multiplying each complemented row by `Fin.revPerm`. -/
theorem WordMatrix.red_cyclicWindow_rowComplement {d n L : ℕ} (hL : 0 < L)
    {U : WordMatrix (d - 1) L ℕ} (k : ℕ)
    (hwinU : (U.cyclicWindow k n hL).HasDistinctRows) (mask : Fin (d - 1) → Bool) :
    ((U.rowComplement mask).cyclicWindow k n hL).red =
      fun j ↦ if mask j then Fin.revPerm * ((U.cyclicWindow k n hL).red j)
              else (U.cyclicWindow k n hL).red j := by
  have hwinC : ((U.rowComplement mask).cyclicWindow k n hL).HasDistinctRows :=
    fun j i₁ i₂ heq ↦ hwinU j ((WordMatrix.rowComplement_apply_eq_iff U mask j _ _).mp heq)
  symm
  apply WordMatrix.eq_red_of_lt_iff
  intro j i₁ i₂
  have hnot_tie :
      ¬ ((U.rowComplement mask).cyclicWindow k n hL j i₁ =
          (U.rowComplement mask).cyclicWindow k n hL j i₂ ∧ i₁ < i₂) :=
    fun ⟨heq, hlt⟩ ↦ absurd (hwinC j heq) hlt.ne
  rw [or_iff_left hnot_tie]
  let c₁ : Fin L := ⟨(k + i₁.1) % L, Nat.mod_lt _ hL⟩
  let c₂ : Fin L := ⟨(k + i₂.1) % L, Nat.mod_lt _ hL⟩
  by_cases hm : mask j
  · simp only [hm, ↓reduceIte, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev,
      WordMatrix.red_apply_lt_iff_of_injective (hwinU j), WordMatrix.cyclicWindow_apply]
    exact (WordMatrix.rowComplement_apply_lt_iff_of_mask U hm c₁ c₂).symm
  · have hmf : mask j = false := Bool.eq_false_iff.mpr hm
    simp only [hmf, Bool.false_eq_true, ↓reduceIte,
      WordMatrix.red_apply_lt_iff_of_injective (hwinU j), WordMatrix.cyclicWindow_apply,
      WordMatrix.rowComplement_apply_of_not_mask U hmf]

/-- **Remark 2.7 (Row-complementation preserves universal cycles)**: complementing any subset of
rows of a universal cycle `U` for $d$-dimensional $n$-permutations yields another universal cycle
for $d$-dimensional $n$-permutations. -/
theorem IsMultiDimPermUniversalCycle.rowComplement {d n L : ℕ} {U : WordMatrix (d - 1) L ℕ}
    (hU : IsMultiDimPermUniversalCycle d n U) (mask : Fin (d - 1) → Bool) :
    IsMultiDimPermUniversalCycle d n (U.rowComplement mask) := by
  obtain ⟨hL, hdist, hbij⟩ := hU
  have hL_pos : 0 < L := by
    have := Nat.factorial_pos n
    exact hL ▸ Nat.pow_pos this
  have hdistC : ∀ k : Fin ((n.factorial) ^ (d - 1)),
      ((U.rowComplement mask).cyclicWindow k.1 n hL_pos).HasDistinctRows :=
    fun k j _ _ heq ↦ hdist k j ((WordMatrix.rowComplement_apply_eq_iff U mask j _ _).mp heq)
  refine ⟨hL, hdistC, ?_⟩
  let act (P : MultiDimPerm d n) : MultiDimPerm d n :=
    fun j ↦ if mask j then Fin.revPerm * P j else P j
  have hact_inv : Function.Involutive act := by
    intro P
    funext j
    dsimp only [act]
    split_ifs with hm
    · ext x
      simp
    · rfl
  have hcomp :
      (fun k : Fin ((n.factorial) ^ (d - 1)) ↦
        ((U.rowComplement mask).cyclicWindow k.1 n hL_pos).red) =
      act ∘ (fun k : Fin ((n.factorial) ^ (d - 1)) ↦ (U.cyclicWindow k.1 n hL_pos).red) := by
    funext k
    exact WordMatrix.red_cyclicWindow_rowComplement hL_pos k.1 (hdist k) mask
  rw [hcomp]
  exact hact_inv.bijective.comp hbij

end RowComplementAndUniversalCycles

section GreedyCycleFamilyCardinality

/-- For $d \ge 2$ and $n \ge 2$, the $2^{d-1}$ row-complements of any row-distinct
$(d - 1) \times (n!)^{d-1}$ word matrix already have pairwise distinct prefixes of length
$n - 1$. -/
theorem rowComplement_prefix_injective {d n L : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hL : L = (n.factorial) ^ (d - 1)) {U : WordMatrix (d - 1) L ℕ} (hU : U.HasDistinctRows) :
    Function.Injective
      (fun mask : Fin (d - 1) → Bool ↦
        (U.rowComplement mask).window 0 (n - 1)
          (by
            have hn_le : n ≤ (n.factorial) ^ (d - 1) := by
              calc n ≤ n.factorial := Nat.self_le_factorial n
                _ = (n.factorial) ^ 1 := (pow_one _).symm
                _ ≤ (n.factorial) ^ (d - 1) :=
                  Nat.pow_le_pow_right (Nat.factorial_pos n) (by omega)
            omega)) := by
  intro mask₁ mask₂ h
  have h2L : 2 ∣ L := by
    rw [hL]
    exact dvd_pow (Nat.dvd_factorial (by omega) hn) (by omega)
  obtain ⟨m, hmL⟩ := h2L
  funext j
  let c₀ : Fin L := ⟨0, by
    have := Nat.pow_pos (Nat.factorial_pos n) (n := d - 1)
    omega⟩
  set A := Finset.univ.image (U j)
  set S := A.sort (· ≤ ·)
  have hA_card : A.card = L := by
    rw [Finset.card_image_of_injective _ (hU j), Finset.card_univ, Fintype.card_fin]
  have hS_len : S.length = L := (Finset.length_sort (· ≤ ·)).trans hA_card
  have hc₀S : U j c₀ ∈ S :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ c₀))
  have hltS : S.idxOf (U j c₀) < S.length := List.idxOf_lt_length_of_mem hc₀S
  have hget_c₀ : S[S.idxOf (U j c₀)] = U j c₀ := List.getElem_idxOf hltS
  have hcomp_ne :
      (if h : S.length - 1 - S.idxOf (U j c₀) < S.length then
          S[S.length - 1 - S.idxOf (U j c₀)]
        else U j c₀) ≠ U j c₀ := by
    split_ifs with hlt
    · intro heq
      have hidx_eq := (sort_getElem_eq_iff hlt hltS).mp (heq.trans hget_c₀.symm)
      omega
    · omega
  have hcol := congrFun (congrFun h j) ⟨0, by omega⟩
  simp only [WordMatrix.window_apply, WordMatrix.rowComplement_apply, Nat.zero_add] at hcol
  cases h1 : mask₁ j <;> cases h2 : mask₂ j
  · rfl
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hcol
    exact absurd hcol.symm hcomp_ne
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hcol
    exact absurd hcol hcomp_ne
  · rfl

/-- Applying all $2^{d-1}$ row-complement masks to the greedy universal cycle `greedyCycle d n hn`
produces pairwise distinct matrices. -/
theorem rowComplement_greedyCycle_injective {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    Function.Injective
      (fun mask : Fin (d - 1) → Bool ↦ (greedyCycle d n hn).rowComplement mask) := by
  intro mask₁ mask₂ h
  apply rowComplement_prefix_injective hd hn rfl (greedyCycle_hasDistinctRows d n hn)
  exact congrArg
    (fun M : WordMatrix (d - 1) ((n.factorial) ^ (d - 1)) ℕ ↦
      M.window 0 (n - 1)
        (by
          have hn_le : n ≤ (n.factorial) ^ (d - 1) := by
            calc n ≤ n.factorial := Nat.self_le_factorial n
              _ = (n.factorial) ^ 1 := (pow_one _).symm
              _ ≤ (n.factorial) ^ (d - 1) :=
                Nat.pow_le_pow_right (Nat.factorial_pos n) (by omega)
          omega)) h

/-- **Remark 2.7 (Family of $2^{d-1}$ universal cycles)**: for every $d \ge 2$ and $n \ge 2$,
row-complementation generates $2^{d-1}$ distinct universal cycles for $d$-dimensional
$n$-permutations from `greedyCycle d n hn`. -/
theorem card_greedyCycleFamily {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    (Finset.univ.image
      (fun mask : Fin (d - 1) → Bool ↦ (greedyCycle d n hn).rowComplement mask)).card =
      2 ^ (d - 1) := by
  rw [Finset.card_image_of_injective _ (rowComplement_greedyCycle_injective hd hn),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end GreedyCycleFamilyCardinality

section ConcreteComplementIllustrationAndCounterexamples

/-- The explicit $2 \times 36$ universal cycle $U_{3;3}$ for $3$-dimensional $3$-permutations
displayed in Section 2 of the paper. -/
@[expose] def exampleUCycle33 : WordMatrix 2 36 ℕ :=
  ![![35, 36, 34, 33, 32, 31, 30, 26, 29, 25, 28, 24, 27, 23, 3, 22, 2, 21,
      1, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 16, 17, 18, 19, 20],
    ![35, 36, 34, 2, 3, 1, 33, 32, 31, 4, 6, 5, 7, 9, 30, 8, 11, 10,
      28, 29, 27, 26, 12, 14, 13, 16, 25, 15, 18, 17, 23, 24, 22, 19, 21, 20]]

/-- The explicit $2 \times 36$ universal cycle obtained by complementing the second row of
$U_{3;3}$, displayed after Remark 2.7 in Section 2 of the paper. -/
@[expose] def exampleUCycle33ComplementSnd : WordMatrix 2 36 ℕ :=
  ![![35, 36, 34, 33, 32, 31, 30, 26, 29, 25, 28, 24, 27, 23, 3, 22, 2, 21,
      1, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 16, 17, 18, 19, 20],
    ![2, 1, 3, 35, 34, 36, 4, 5, 6, 33, 31, 32, 30, 28, 7, 29, 26, 27,
      9, 8, 10, 11, 25, 23, 24, 21, 12, 22, 19, 20, 14, 13, 15, 18, 16, 17]]

private lemma exampleUCycle33_hasDistinctRows : exampleUCycle33.HasDistinctRows := by
  rw [WordMatrix.hasDistinctRows_iff]
  decide

private lemma exampleUCycle33_cyclicWindow_hasDistinctRows (k : ℕ) :
    (exampleUCycle33.cyclicWindow k 3 (by decide)).HasDistinctRows := by
  intro j i₁ i₂ h
  have hcol :
      (⟨(k + i₁.1) % 36, Nat.mod_lt _ (by decide)⟩ : Fin 36) =
        ⟨(k + i₂.1) % 36, Nat.mod_lt _ (by decide)⟩ :=
    exampleUCycle33_hasDistinctRows j h
  have hmod : k + i₁.1 ≡ k + i₂.1 [MOD 36] := congrArg Fin.val hcol
  have hmod' : i₁.1 ≡ i₂.1 [MOD 36] := Nat.ModEq.add_left_cancel' k hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'
  exact Fin.ext hmod'

private lemma exampleUCycle33_orderIso_inj :
    ∀ k₁ k₂ : Fin 36,
      (∀ (j : Fin 2) (i₁ i₂ : Fin 3),
        exampleUCycle33.cyclicWindow k₁.1 3 (by decide) j i₁ <
          exampleUCycle33.cyclicWindow k₁.1 3 (by decide) j i₂ ↔
        exampleUCycle33.cyclicWindow k₂.1 3 (by decide) j i₁ <
          exampleUCycle33.cyclicWindow k₂.1 3 (by decide) j i₂) →
      k₁ = k₂ := by
  decide

private lemma exampleUCycle33_cyclicWindow_injective :
    Function.Injective
      (fun k : Fin ((3).factorial ^ (3 - 1)) ↦
        (exampleUCycle33.cyclicWindow k.1 3 (by decide)).red) := by
  intro k₁ k₂ h
  dsimp only at h
  have hk := exampleUCycle33_orderIso_inj ⟨k₁.1, k₁.2⟩ ⟨k₂.1, k₂.2⟩ fun j i₁ i₂ ↦ by
    rw [← WordMatrix.red_apply_lt_iff_of_injective
          (exampleUCycle33_cyclicWindow_hasDistinctRows k₁.1 j),
      ← WordMatrix.red_apply_lt_iff_of_injective
          (exampleUCycle33_cyclicWindow_hasDistinctRows k₂.1 j),
      h]
  exact Fin.ext (congrArg Fin.val hk)

/-- Verification that the explicit $2 \times 36$ matrix $U_{3;3}$ from Section 2 is a universal
cycle for $3$-dimensional $3$-permutations. -/
theorem exampleUCycle33_isUniversalCycle :
    IsMultiDimPermUniversalCycle 3 3 exampleUCycle33 := by
  refine ⟨by decide, fun k ↦ exampleUCycle33_cyclicWindow_hasDistinctRows k.1, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨exampleUCycle33_cyclicWindow_injective, ?_⟩
  rw [Fintype.card_fin, MultiDimPerm.card]

private lemma exampleUCycle33_row1_image :
    Finset.univ.image (exampleUCycle33 1) = Finset.Icc 1 36 := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
    have hb : ∀ c' : Fin 36, 1 ≤ exampleUCycle33 1 c' ∧ exampleUCycle33 1 c' ≤ 36 := by decide
    exact Finset.mem_Icc.mpr (hb c)
  · rw [Finset.card_image_of_injective _ (exampleUCycle33_hasDistinctRows 1),
      Finset.card_univ, Fintype.card_fin]
    decide

private lemma card_filter_lt_Icc_one {n y : ℕ} (hyn : y ≤ n) :
    #{z ∈ Finset.Icc 1 n | z < y} = y - 1 := by
  have hfilt : (Finset.Icc 1 n).filter (· < y) = Finset.Ico 1 y := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hfilt, Nat.card_Ico]

/-- Complementing the second row (`mask = ![false, true]`) of `exampleUCycle33` yields the exact
$2 \times 36$ universal cycle displayed after Remark 2.7 in Section 2 of the paper. -/
theorem exampleUCycle33_rowComplement_snd :
    ∀ (j : Fin 2) (c : Fin 36),
      (exampleUCycle33.rowComplement ![false, true]) j c =
        exampleUCycle33ComplementSnd j c := by
  intro j c
  fin_cases j
  · have hrow0 : ∀ c' : Fin 36, exampleUCycle33 0 c' = exampleUCycle33ComplementSnd 0 c' := by
      decide
    simpa [WordMatrix.rowComplement_apply_of_not_mask exampleUCycle33
      (by decide : (![false, true] : Fin 2 → Bool) 0 = false)] using hrow0 c
  · have hsum : ∀ c' : Fin 36,
        exampleUCycle33 1 c' + exampleUCycle33ComplementSnd 1 c' = 37 := by
      decide
    have hmem_x : exampleUCycle33 1 c ∈ Finset.univ.image (exampleUCycle33 1) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ c)
    have hx_icc := Finset.mem_Icc.mp (exampleUCycle33_row1_image ▸ hmem_x)
    have hsc := hsum c
    have hy_icc : exampleUCycle33ComplementSnd 1 c ∈ Finset.Icc 1 36 := by
      rw [Finset.mem_Icc]
      omega
    have hmem_y : exampleUCycle33ComplementSnd 1 c ∈ Finset.univ.image (exampleUCycle33 1) :=
      exampleUCycle33_row1_image ▸ hy_icc
    have hcard :
        #{z ∈ Finset.univ.image (exampleUCycle33 1) | z < exampleUCycle33ComplementSnd 1 c} +
          #{z ∈ Finset.univ.image (exampleUCycle33 1) | z < exampleUCycle33 1 c} + 1 =
          (Finset.univ.image (exampleUCycle33 1)).card := by
      rw [exampleUCycle33_row1_image, card_filter_lt_Icc_one (Finset.mem_Icc.mp hy_icc).2,
        card_filter_lt_Icc_one hx_icc.2]
      simp only [Nat.card_Icc]
      omega
    rw [WordMatrix.rowComplement_apply]
    split_ifs with hm
    · exact sort_complement_eq hmem_x hmem_y hcard
    · simp at hm

/-- The $4$-letter universal cycle $U_3 = 142342$ for $3$-permutations from Section 1.6 of the
paper, which repeats letters globally (`4` and `2`) while keeping every cyclic $3$-window
distinct. -/
@[expose] def exampleUCycle142342 : WordMatrix 1 6 ℕ :=
  ![![1, 4, 2, 3, 4, 2]]

private lemma exampleUCycle142342_cyclicWindow_hasDistinctRows (k : Fin 6) :
    (exampleUCycle142342.cyclicWindow k.1 3 (by decide)).HasDistinctRows := by
  intro j i₁ i₂ h
  fin_cases k <;> fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp_all [exampleUCycle142342]

private lemma exampleUCycle142342_orderIso_inj :
    ∀ k₁ k₂ : Fin 6,
      (∀ (j : Fin 1) (i₁ i₂ : Fin 3),
        exampleUCycle142342.cyclicWindow k₁.1 3 (by decide) j i₁ <
          exampleUCycle142342.cyclicWindow k₁.1 3 (by decide) j i₂ ↔
        exampleUCycle142342.cyclicWindow k₂.1 3 (by decide) j i₁ <
          exampleUCycle142342.cyclicWindow k₂.1 3 (by decide) j i₂) →
      k₁ = k₂ := by
  decide

/-- Verification that the $4$-letter word $U_3 = 142342$ from Section 1.6 satisfies
`IsMultiDimPermUniversalCycle 2 3`. -/
theorem exampleUCycle142342_isUniversalCycle :
    IsMultiDimPermUniversalCycle 2 3 exampleUCycle142342 := by
  refine ⟨by decide, fun k ↦ exampleUCycle142342_cyclicWindow_hasDistinctRows k, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun k₁ k₂ h ↦ ?_, by rw [Fintype.card_fin, MultiDimPerm.card]⟩
  dsimp only at h
  have hk := exampleUCycle142342_orderIso_inj ⟨k₁.1, k₁.2⟩ ⟨k₂.1, k₂.2⟩ fun j i₁ i₂ ↦ by
    rw [← WordMatrix.red_apply_lt_iff_of_injective
          (exampleUCycle142342_cyclicWindow_hasDistinctRows k₁ j),
      ← WordMatrix.red_apply_lt_iff_of_injective
          (exampleUCycle142342_cyclicWindow_hasDistinctRows k₂ j),
      h]
  exact Fin.ext (congrArg Fin.val hk)

/-- Complementing the $4$-letter universal cycle $142342$ swaps $1 \leftrightarrow 4$ and
$2 \leftrightarrow 3$ to yield the $4$-letter universal cycle $413213$. -/
theorem exampleUCycle142342_rowComplement :
    exampleUCycle142342.rowComplement ![true] = ![![4, 1, 3, 2, 1, 3]] ∧
      IsMultiDimPermUniversalCycle 2 3 (exampleUCycle142342.rowComplement ![true]) := by
  refine ⟨?_, exampleUCycle142342_isUniversalCycle.rowComplement ![true]⟩
  funext j c
  fin_cases j
  have himg : Finset.univ.image (exampleUCycle142342 0) = Finset.Icc 1 4 := by decide
  have hsum : ∀ c' : Fin 6,
      exampleUCycle142342 0 c' + (![![4, 1, 3, 2, 1, 3]] : WordMatrix 1 6 ℕ) 0 c' = 5 := by
    decide
  have hmem_x : exampleUCycle142342 0 c ∈ Finset.univ.image (exampleUCycle142342 0) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ c)
  have hx_icc := Finset.mem_Icc.mp (himg ▸ hmem_x)
  have hsc := hsum c
  have hy_icc : (![![4, 1, 3, 2, 1, 3]] : WordMatrix 1 6 ℕ) 0 c ∈ Finset.Icc 1 4 := by
    rw [Finset.mem_Icc]
    omega
  have hmem_y : (![![4, 1, 3, 2, 1, 3]] : WordMatrix 1 6 ℕ) 0 c ∈
      Finset.univ.image (exampleUCycle142342 0) :=
    himg ▸ hy_icc
  have hcard :
      #{z ∈ Finset.univ.image (exampleUCycle142342 0) |
          z < (![![4, 1, 3, 2, 1, 3]] : WordMatrix 1 6 ℕ) 0 c} +
        #{z ∈ Finset.univ.image (exampleUCycle142342 0) | z < exampleUCycle142342 0 c} + 1 =
        (Finset.univ.image (exampleUCycle142342 0)).card := by
    rw [himg, card_filter_lt_Icc_one (Finset.mem_Icc.mp hy_icc).2,
      card_filter_lt_Icc_one hx_icc.2]
    simp only [Nat.card_Icc]
    omega
  rw [WordMatrix.rowComplement_apply]
  split_ifs with hm
  · exact sort_complement_eq hmem_x hmem_y hcard
  · simp at hm

/-- Reverse row `j₀` of an $r \times L$ word matrix `M`, leaving all other rows unchanged. -/
def WordMatrix.rowReverse {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (j₀ : Fin r) :
    WordMatrix r L α :=
  fun j c ↦ if j = j₀ then M j c.rev else M j c

lemma WordMatrix.rowReverse_def {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (j₀ : Fin r) :
    M.rowReverse j₀ = fun j c ↦ if j = j₀ then M j c.rev else M j c := by
  rfl

@[simp, grind =]
theorem WordMatrix.rowReverse_apply {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (j₀ : Fin r)
    (j : Fin r) (c : Fin L) :
    M.rowReverse j₀ j c = if j = j₀ then M j c.rev else M j c := by
  rfl

/-- Cyclically shift row `j₀` of an $r \times L$ word matrix `M` left by `s` positions modulo `L`,
leaving all other rows unchanged. -/
def WordMatrix.rowCyclicShift {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (j₀ : Fin r)
    (s : ℕ) (hL : 0 < L) : WordMatrix r L α :=
  fun j c ↦ if j = j₀ then M j ⟨(c.1 + s) % L, Nat.mod_lt _ hL⟩ else M j c

lemma WordMatrix.rowCyclicShift_def {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (j₀ : Fin r)
    (s : ℕ) (hL : 0 < L) :
    M.rowCyclicShift j₀ s hL =
      fun j c ↦ if j = j₀ then M j ⟨(c.1 + s) % L, Nat.mod_lt _ hL⟩ else M j c := by
  rfl

@[simp, grind =]
theorem WordMatrix.rowCyclicShift_apply {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (j₀ : Fin r)
    (s : ℕ) (hL : 0 < L) (j : Fin r) (c : Fin L) :
    M.rowCyclicShift j₀ s hL j c =
      if j = j₀ then M j ⟨(c.1 + s) % L, Nat.mod_lt _ hL⟩ else M j c := by
  rfl

/-- **Remark 2.7 (Row reversal can fail for multi-dimensional permutations)**: reversing the second
row of the $3$-dimensional $3$-permutation universal cycle $U_{3;3}$ fails to produce a universal
cycle, because the cyclic $3$-windows starting at columns $1$ and $12$ both reduce to
`((2, 1, 0), (1, 0, 2))`. -/
theorem exampleUCycle33_rowReverse_not_ucycle :
    ¬ IsMultiDimPermUniversalCycle 3 3 (exampleUCycle33.rowReverse 1) := by
  intro h
  have hinj := h.2.2.1
  let k₁ : Fin ((3).factorial ^ (3 - 1)) := ⟨1, by decide⟩
  let k₂ : Fin ((3).factorial ^ (3 - 1)) := ⟨12, by decide⟩
  have heq :
      ((exampleUCycle33.rowReverse 1).cyclicWindow k₁.1 3 (by decide)).red =
        ((exampleUCycle33.rowReverse 1).cyclicWindow k₂.1 3 (by decide)).red := by
    apply WordMatrix.red_eq_red_of_lt_iff
    decide
  exact absurd (hinj heq) (by decide)

/-- **Remark 2.7 (Row cyclic shift can fail for multi-dimensional permutations)**: cyclically
shifting the second row of the $3$-dimensional $3$-permutation universal cycle $U_{3;3}$ left by
$1$ fails to produce a universal cycle, because the cyclic $3$-windows starting at columns $2$
and $12$ both reduce to `((2, 1, 0), (1, 2, 0))`. -/
theorem exampleUCycle33_rowCyclicShift_not_ucycle :
    ¬ IsMultiDimPermUniversalCycle 3 3 (exampleUCycle33.rowCyclicShift 1 1 (by decide)) := by
  intro h
  have hinj := h.2.2.1
  let k₁ : Fin ((3).factorial ^ (3 - 1)) := ⟨2, by decide⟩
  let k₂ : Fin ((3).factorial ^ (3 - 1)) := ⟨12, by decide⟩
  have heq :
      ((exampleUCycle33.rowCyclicShift 1 1 (by decide)).cyclicWindow k₁.1 3 (by decide)).red =
        ((exampleUCycle33.rowCyclicShift 1 1 (by decide)).cyclicWindow k₂.1 3 (by decide)).red := by
    apply WordMatrix.red_eq_red_of_lt_iff
    decide
  exact absurd (hinj heq) (by decide)

end ConcreteComplementIllustrationAndCounterexamples

end Papers.arxiv_2408_05984
