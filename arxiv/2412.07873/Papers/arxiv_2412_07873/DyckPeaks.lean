module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Butler, Kimberly Hadaway,
   Victoria Lenius, Preston Martens, and Marshall Moats, "Lucky cars and lucky spots in parking
   functions", arXiv:2412.07873 (v1), https://arxiv.org/abs/2412.07873. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Narayana
public import Papers.arxiv_2412_07873.DyckBijection

import Mathlib.Tactic.FieldSimp
import PaperLib.Combinatorics.Enumerative.DyckPeaks

/-!
# Dyck Path Peaks, Anti-Diagonal Reflection, and Peak-Splitting Decomposition

Formalization of Dyck path peaks (`HasPeakAt`), their correspondence with lucky cars and spots
in weakly-decreasing parking functions, the
anti-diagonal reflection involution (`antiDiagReflect`), and the peak-splitting equivalence
(`peakSplitEquiv`) from Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and
Marshall Moats, *Lucky cars and lucky spots in parking functions*
(`lucky.tex`, `arXiv:2412.07873v1`, Section 4).

## Main declarations

- `Papers.arxiv_2412_07873.HasPeakAt`,
  `Papers.arxiv_2412_07873.hasPeakAt_def`,
  `Papers.arxiv_2412_07873.hasPeakAt_iff`,
  `Papers.arxiv_2412_07873.instDecidableHasPeakAt`,
  `Papers.arxiv_2412_07873.hasPeakAt_imp_le`,
  `Papers.arxiv_2412_07873.hasPeakAt_iff_weaklyDec`.
- `Papers.arxiv_2412_07873.antiDiagReflect`,
  `Papers.arxiv_2412_07873.antiDiagReflect_vertex`,
  `Papers.arxiv_2412_07873.hasPeakAt_antiDiagReflect`.
- `Papers.arxiv_2412_07873.peakSplitEquiv`.
- `Papers.arxiv_2412_07873.peakFinset`,
  `Papers.arxiv_2412_07873.peakCount`,
  `Papers.arxiv_2412_07873.card_northEastDyckPath_peaks_eq_narayana`,
  `Papers.arxiv_2412_07873.mul_card_northEastDyckPath_peaks`,
  `Papers.arxiv_2412_07873.card_northEastDyckPath_peaks_rat`,
  `Papers.arxiv_2412_07873.card_northEastDyckPath_peaks_zero`.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`, Section 4, lines 456–538):
- Dyck path peak correspondence and anti-diagonal reflection symmetry: `HasPeakAt`,
  `hasPeakAt_iff_weaklyDec`, `hasPeakAt_imp_le`, `antiDiagReflect`, `hasPeakAt_antiDiagReflect`,
  `peakSplitEquiv`.
- **Remark 4.1** (lines 482–484): Narayana number count for size-`n` Dyck paths with `k` peaks:
  `card_northEastDyckPath_peaks_eq_narayana`, `mul_card_northEastDyckPath_peaks`,
  `card_northEastDyckPath_peaks_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07873

open PaperLib.CylindricPartition

section PeakListHelpers

private theorem count_false_map_not (s : List Bool) :
    (s.map Bool.not).count false = s.count true := by
  induction s with
  | nil => simp
  | cons b s ih => cases b <;> simp [ih]

private theorem count_true_map_not (s : List Bool) :
    (s.map Bool.not).count true = s.count false := by
  induction s with
  | nil => simp
  | cons b s ih => cases b <;> simp [ih]

private theorem map_not_reverse_invol (s : List Bool) :
    (s.reverse.map Bool.not).reverse.map Bool.not = s := by
  rw [← List.map_reverse, List.reverse_reverse, List.map_map,
    show Bool.not ∘ Bool.not = id from funext Bool.not_not, List.map_id]

private theorem count_false_take_reverse_not (s : List Bool) (m : ℕ) :
    ((s.reverse.map Bool.not).take m).count false = (s.drop (s.length - m)).count true := by
  rw [← List.map_take, count_false_map_not, List.take_reverse, List.count_reverse]

private theorem count_true_take_reverse_not (s : List Bool) (m : ℕ) :
    ((s.reverse.map Bool.not).take m).count true = (s.drop (s.length - m)).count false := by
  rw [← List.map_take, count_true_map_not, List.take_reverse, List.count_reverse]

end PeakListHelpers

/-! ### 6. Peaks, Anti-Diagonal Reflection, and Peak-Splitting Decomposition -/

/-- Predicate asserting that `P : NorthEastDyckPath n` has a peak at `(j, y + 1)`, i.e.,
contains the consecutive North--East steps `(j, y) → (j, y + 1) → (j + 1, y + 1)`. -/
@[expose, nolint defsWithUnderscore]
def HasPeakAt {n : ℕ} (P : NorthEastDyckPath n) (j y : Fin n) : Prop :=
  P.1.vertex (y.1 + j.1) = ((j.1 : ℤ), (y.1 : ℤ)) ∧
    P.1.vertex (y.1 + j.1 + 1) = ((j.1 : ℤ), (y.1 : ℤ) + 1) ∧
    P.1.vertex (y.1 + j.1 + 2) = ((j.1 : ℤ) + 1, (y.1 : ℤ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2412_07873.HasPeakAt`. -/
theorem hasPeakAt_def {n : ℕ} (P : NorthEastDyckPath n) (j y : Fin n) :
    HasPeakAt P j y =
      (P.1.vertex (y.1 + j.1) = ((j.1 : ℤ), (y.1 : ℤ)) ∧
        P.1.vertex (y.1 + j.1 + 1) = ((j.1 : ℤ), (y.1 : ℤ) + 1) ∧
        P.1.vertex (y.1 + j.1 + 2) = ((j.1 : ℤ) + 1, (y.1 : ℤ) + 1)) := rfl

/-- Characterization of `Papers.arxiv_2412_07873.HasPeakAt`. -/
theorem hasPeakAt_iff {n : ℕ} {P : NorthEastDyckPath n} {j y : Fin n} :
    HasPeakAt P j y ↔
      P.1.vertex (y.1 + j.1) = ((j.1 : ℤ), (y.1 : ℤ)) ∧
        P.1.vertex (y.1 + j.1 + 1) = ((j.1 : ℤ), (y.1 : ℤ) + 1) ∧
        P.1.vertex (y.1 + j.1 + 2) = ((j.1 : ℤ) + 1, (y.1 : ℤ) + 1) := Iff.rfl

/-- Decidability instance for `Papers.arxiv_2412_07873.HasPeakAt`. -/
@[nolint defsWithUnderscore]
instance instDecidableHasPeakAt {n : ℕ} (P : NorthEastDyckPath n) (j y : Fin n) :
    Decidable (HasPeakAt P j y) :=
  decidable_of_iff
    (P.1.vertex (y.1 + j.1) = ((j.1 : ℤ), (y.1 : ℤ)) ∧
      P.1.vertex (y.1 + j.1 + 1) = ((j.1 : ℤ), (y.1 : ℤ) + 1) ∧
      P.1.vertex (y.1 + j.1 + 2) = ((j.1 : ℤ) + 1, (y.1 : ℤ) + 1))
    hasPeakAt_iff.symm

/-- Every peak `(j, y + 1)` of a Dyck path lies on or above `y = x`, so `j ≤ y`. -/
theorem hasPeakAt_imp_le {n : ℕ} {P : NorthEastDyckPath n} {j y : Fin n}
    (h : HasPeakAt P j y) : j.1 ≤ y.1 := by
  have hlen : y.1 + j.1 ≤ P.1.steps.length := by have := P.1.length_eq; omega
  have hdiag := (isAboveDiag_iff.mp P.2) (y.1 + j.1) hlen
  rw [(hasPeakAt_iff.mp h).1] at hdiag
  exact Int.ofNat_le.mp hdiag

/-- Peak characterization of lucky cars in weakly-decreasing parking functions:
car `i` prefers spot `j` and no earlier car `r < i` prefers `j` if and only if
the corresponding Dyck path `P` has a peak `(j, i.rev) → (j, i.rev + 1) → (j + 1, i.rev + 1)`. -/
theorem hasPeakAt_iff_weaklyDec {n : ℕ} (P : NorthEastDyckPath n) (i j : Fin n) :
    HasPeakAt P j i.rev ↔
      (dyckEquivWeaklyDecPF n P).1 i = j ∧
        ∀ r < i, (dyckEquivWeaklyDecPF n P).1 r ≠ j := by
  rw [hasPeakAt_iff]
  simp only [dyckEquivWeaklyDecPF_apply]
  constructor
  · rintro ⟨hv1, hv2, hv3⟩
    have hna : northAbscissa P i.rev = j :=
      Fin.ext ((eq_northAbscissa_iff P i.rev j.1).mpr ⟨hv1, hv2⟩).symm
    refine ⟨hna, fun r hr heq ↦ ?_⟩
    have hr_rev : i.rev.1 + 1 ≤ r.rev.1 := Fin.rev_lt_rev.mpr hr
    have hr_v2 := northAbscissa_vertex_succ P r.rev
    rw [heq] at hr_v2
    have hmono := P.1.vertex_mono_fst (show i.rev.1 + j.1 + 2 ≤ r.rev.1 + j.1 + 1 by omega)
    rw [hv3, hr_v2] at hmono; dsimp only at hmono; omega
  · rintro ⟨hna, hprev⟩
    have hv1 := northAbscissa_vertex P i.rev
    have hv2 := northAbscissa_vertex_succ P i.rev
    rw [hna] at hv1 hv2
    refine ⟨hv1, hv2, ?_⟩
    have hlen : P.1.steps.length = 2 * n := by have := P.1.length_eq; omega
    have hk_lt : i.rev.1 + j.1 + 1 < P.1.steps.length := by omega
    have hs := P.1.vertex_succ hk_lt
    cases hb : P.1.steps[i.rev.1 + j.1 + 1]'hk_lt
    · rw [hb, stepDelta_false, hv2] at hs; exact hs
    · exfalso
      have hir : i.rev.1 + 1 < n := by
        by_contra hge
        have hsnd := P.1.vertex_snd_le_end (i.rev.1 + j.1 + 2)
        rw [hb, stepDelta_true, hv2] at hs
        have h_eq : (P.1.vertex (i.rev.1 + j.1 + 2)).2 = ((i.rev.1 : ℤ) + 1) + 1 := by rw [hs]
        dsimp only at hsnd; omega
      let y' : Fin n := ⟨i.rev.1 + 1, hir⟩
      let r : Fin n := y'.rev
      have hr : r < i := by
        change y'.rev < i; rw [Fin.rev_lt_iff]; exact Nat.lt_succ_self i.rev.1
      have heq_y' : (northAbscissa P y').1 = j.1 := by
        symm; rw [eq_northAbscissa_iff_step]
        have hy_add : y'.1 + j.1 = i.rev.1 + j.1 + 1 := by dsimp [y']; omega
        refine ⟨?_, ?_⟩
        · rw [hy_add, List.getElem?_eq_getElem hk_lt, hb]
        · rw [hy_add, hv2]
          simp [y', Nat.cast_add]
      exact hprev r hr (by rw [show r.rev = y' from Fin.rev_rev y']; exact Fin.ext heq_y')

private def antiDiagReflectFun (n : ℕ) (P : NorthEastDyckPath n) : NorthEastDyckPath n :=
  ⟨⟨P.1.steps.reverse.map Bool.not, by
    rw [endPoint_origin, count_false_map_not, count_true_map_not,
      List.count_reverse, List.count_reverse]
    have hcf := P.1.count_false; have hct := P.1.count_true; ext <;> dsimp only <;> omega⟩, by
    rw [isAboveDiag_origin_iff]
    intro m hm
    have hlen : P.1.steps.length = 2 * n := by have := P.1.length_eq; omega
    have hlen' : (P.1.steps.reverse.map Bool.not).length = 2 * n := by simpa using hlen
    rw [hlen'] at hm
    rw [count_false_take_reverse_not, count_true_take_reverse_not, hlen]
    have hsplit := P.1.steps.take_append_drop (2 * n - m)
    have hcf_split : (P.1.steps.take (2 * n - m)).count false +
        (P.1.steps.drop (2 * n - m)).count false = n := by
      have hcf := P.1.count_false; rw [← List.count_append, hsplit]; omega
    have hct_split : (P.1.steps.take (2 * n - m)).count true +
        (P.1.steps.drop (2 * n - m)).count true = n := by
      have hct := P.1.count_true; rw [← List.count_append, hsplit]; omega
    have hdiag := (isAboveDiag_origin_iff P.1).mp P.2 (2 * n - m) (by omega)
    omega⟩

/-- Anti-diagonal reflection involution `(x, y) ↦ (n - y, n - x)` on size-`n` Dyck paths,
implemented on step sequences as `steps ↦ steps.reverse.map Bool.not`. -/
@[nolint defsWithUnderscore]
def antiDiagReflect (n : ℕ) : NorthEastDyckPath n ≃ NorthEastDyckPath n where
  toFun := antiDiagReflectFun n
  invFun := antiDiagReflectFun n
  left_inv P := by
    apply Subtype.ext; apply LatticePath.ext; dsimp only [antiDiagReflectFun]
    exact map_not_reverse_invol P.1.steps
  right_inv P := by
    apply Subtype.ext; apply LatticePath.ext; dsimp only [antiDiagReflectFun]
    exact map_not_reverse_invol P.1.steps

@[simp, grind =]
theorem antiDiagReflect_steps {n : ℕ} (P : NorthEastDyckPath n) :
    (antiDiagReflect n P).1.steps = P.1.steps.reverse.map Bool.not := by rfl

@[simp, grind =]
theorem antiDiagReflect_symm (n : ℕ) :
    (antiDiagReflect n).symm = antiDiagReflect n := by rfl

@[simp, grind =]
theorem antiDiagReflect_antiDiagReflect {n : ℕ} (P : NorthEastDyckPath n) :
    antiDiagReflect n (antiDiagReflect n P) = P :=
  (antiDiagReflect n).left_inv P

/-- Vertex transformation under anti-diagonal reflection `antiDiagReflect n`:
for every `m : ℕ`, the `m`-th vertex of `antiDiagReflect n P` equals
`(n - (P.1.vertex (2 * n - m)).2, n - (P.1.vertex (2 * n - m)).1)`. -/
theorem antiDiagReflect_vertex {n : ℕ} (P : NorthEastDyckPath n) (m : ℕ) :
    (antiDiagReflect n P).1.vertex m =
      ((n : ℤ) - (P.1.vertex (2 * n - m)).2, (n : ℤ) - (P.1.vertex (2 * n - m)).1) := by
  have hlen : P.1.steps.length = 2 * n := by have := P.1.length_eq; omega
  rw [vertex_origin, antiDiagReflect_steps, count_false_take_reverse_not,
    count_true_take_reverse_not, hlen, vertex_origin]
  have hsplit := P.1.steps.take_append_drop (2 * n - m)
  have hcf_split : (P.1.steps.take (2 * n - m)).count false +
      (P.1.steps.drop (2 * n - m)).count false = n := by
    have hcf := P.1.count_false; rw [← List.count_append, hsplit]; omega
  have hct_split : (P.1.steps.take (2 * n - m)).count true +
      (P.1.steps.drop (2 * n - m)).count true = n := by
    have hct := P.1.count_true; rw [← List.count_append, hsplit]; omega
  ext <;> dsimp only <;> omega

/-- Anti-diagonal reflection swaps peaks at `(j, y)` with peaks at `(y.rev, j.rev)`. -/
theorem hasPeakAt_antiDiagReflect {n : ℕ} (P : NorthEastDyckPath n) (j y : Fin n) :
    HasPeakAt (antiDiagReflect n P) y.rev j.rev ↔ HasPeakAt P j y := by
  have hv : ∀ (Q : NorthEastDyckPath n) (a b : Fin n),
      HasPeakAt Q a b → HasPeakAt (antiDiagReflect n Q) b.rev a.rev := by
    intro Q a b hQ
    rw [hasPeakAt_iff] at hQ ⊢
    have hk0 : 2 * n - (a.rev.1 + b.rev.1) = b.1 + a.1 + 2 := by
      simp only [Fin.val_rev]; omega
    have hk1 : 2 * n - (a.rev.1 + b.rev.1 + 1) = b.1 + a.1 + 1 := by
      simp only [Fin.val_rev]; omega
    have hk2 : 2 * n - (a.rev.1 + b.rev.1 + 2) = b.1 + a.1 := by
      simp only [Fin.val_rev]; omega
    rw [antiDiagReflect_vertex Q _, antiDiagReflect_vertex Q _, antiDiagReflect_vertex Q _,
      hk0, hk1, hk2, hQ.1, hQ.2.1, hQ.2.2]
    rw [Fin.val_rev, Fin.val_rev, Int.natCast_sub a.2, Int.natCast_sub b.2,
      Nat.cast_succ, Nat.cast_succ]
    refine ⟨?_, ?_, ?_⟩ <;> (refine Prod.ext ?_ ?_ <;> dsimp only <;> omega)
  refine ⟨fun h ↦ ?_, hv P j y⟩
  simpa [Fin.rev_rev, antiDiagReflect_antiDiagReflect] using hv (antiDiagReflect n P) y.rev j.rev h

section PeakSplit

private theorem split_steps_of_hasPeakAt {n : ℕ} {P : NorthEastDyckPath n} {j y : Fin n}
    (hP : HasPeakAt P j y) :
    P.1.steps =
      P.1.steps.take (y.1 + j.1) ++ [true, false] ++ P.1.steps.drop (y.1 + j.1 + 2) := by
  rw [hasPeakAt_iff] at hP
  obtain ⟨hm1, hs1⟩ := getElem_of_vertex_succ_true P.1 (m := y.1 + j.1)
    (by rw [hP.1, hP.2.1]) (by rw [hP.1, hP.2.1])
  obtain ⟨hm2, hs2⟩ := getElem_of_vertex_succ_false P.1 (m := y.1 + j.1 + 1)
    (by rw [hP.2.1, hP.2.2]) (by rw [hP.2.1, hP.2.2])
  have htake1 : P.1.steps.take (y.1 + j.1 + 1) = P.1.steps.take (y.1 + j.1) ++ [true] := by
    rw [List.take_succ_eq_append_getElem hm1]
    rw [List.getElem?_eq_getElem hm1] at hs1; rw [Option.some.inj hs1]
  have htake2 : P.1.steps.take (y.1 + j.1 + 2) =
      P.1.steps.take (y.1 + j.1) ++ [true, false] := by
    rw [List.take_succ_eq_append_getElem hm2, htake1, List.append_assoc]
    rw [List.getElem?_eq_getElem hm2] at hs2; rw [Option.some.inj hs2]; rfl
  rw [← htake2, List.take_append_drop]

private theorem peakSplit_fst_endPoint {n : ℕ} {P : NorthEastDyckPath n} {j y : Fin n}
    (hP : HasPeakAt P j y) :
    endPoint (0, 0) (P.1.steps.take (y.1 + j.1)) = ((j.1 : ℤ), (y.1 : ℤ)) := by
  rw [← P.1.vertex_def]; exact (hasPeakAt_iff.mp hP).1

private theorem peakSplit_fst_aboveDiag {n : ℕ} {P : NorthEastDyckPath n} {j y : Fin n}
    (hP : HasPeakAt P j y) :
    IsAboveDiag (⟨P.1.steps.take (y.1 + j.1), peakSplit_fst_endPoint hP⟩ :
      LatticePath (0, 0) ((j.1 : ℤ), (y.1 : ℤ))) := by
  rw [isAboveDiag_origin_iff]; intro m hm
  have hm_le : m ≤ y.1 + j.1 := by
    have htake_le := List.length_take_le (y.1 + j.1) P.1.steps
    change m ≤ (P.1.steps.take (y.1 + j.1)).length at hm; omega
  have hm_len : m ≤ P.1.steps.length := by have := P.1.length_eq; omega
  rw [List.take_take, Nat.min_eq_left hm_le]
  exact (isAboveDiag_origin_iff P.1).mp P.2 m hm_len

private theorem peakSplit_snd_endPoint {n : ℕ} {P : NorthEastDyckPath n} {j y : Fin n}
    (hP : HasPeakAt P j y) :
    endPoint (0, 0) ((P.1.steps.drop (y.1 + j.1 + 2)).reverse.map Bool.not) =
      (((n - 1 - y.1 : ℕ) : ℤ), ((n - 1 - j.1 : ℕ) : ℤ)) := by
  have hsplit := split_steps_of_hasPeakAt hP
  have hcf := P.1.count_false; have hct := P.1.count_true
  have hv := peakSplit_fst_endPoint hP; rw [endPoint_origin] at hv
  have hcf_take : (P.1.steps.take (y.1 + j.1)).count false = j.1 := by
    have := congrArg Prod.fst hv; dsimp only at this; omega
  have hct_take : (P.1.steps.take (y.1 + j.1)).count true = y.1 := by
    have := congrArg Prod.snd hv; dsimp only at this; omega
  have hcf_drop : (P.1.steps.drop (y.1 + j.1 + 2)).count false = n - 1 - j.1 := by
    have hs : P.1.steps.count false = (P.1.steps.take (y.1 + j.1)).count false + 1 +
        (P.1.steps.drop (y.1 + j.1 + 2)).count false := by
      conv_lhs => rw [hsplit, List.count_append, List.count_append]; simp
    omega
  have hct_drop : (P.1.steps.drop (y.1 + j.1 + 2)).count true = n - 1 - y.1 := by
    have hs : P.1.steps.count true = (P.1.steps.take (y.1 + j.1)).count true + 1 +
        (P.1.steps.drop (y.1 + j.1 + 2)).count true := by
      conv_lhs => rw [hsplit, List.count_append, List.count_append]; simp
    omega
  rw [endPoint_origin, count_false_map_not, count_true_map_not,
    List.count_reverse, List.count_reverse, hcf_drop, hct_drop]

private theorem peakSplit_snd_aboveDiag {n : ℕ} {P : NorthEastDyckPath n} {j y : Fin n}
    (hP : HasPeakAt P j y) :
    IsAboveDiag (⟨(P.1.steps.drop (y.1 + j.1 + 2)).reverse.map Bool.not,
      peakSplit_snd_endPoint hP⟩ :
      LatticePath (0, 0) (((n - 1 - y.1 : ℕ) : ℤ), ((n - 1 - j.1 : ℕ) : ℤ))) := by
  rw [isAboveDiag_origin_iff]; intro m hm
  set s₂ := P.1.steps.drop (y.1 + j.1 + 2)
  have hlenP : P.1.steps.length = 2 * n := by have := P.1.length_eq; omega
  have hlen2 : s₂.length = 2 * n - (y.1 + j.1 + 2) := by simp [s₂, List.length_drop, hlenP]
  have hm' : m ≤ s₂.length := by simpa [s₂] using hm
  rw [count_false_take_reverse_not, count_true_take_reverse_not]
  set r := y.1 + j.1 + 2 + (s₂.length - m)
  have hr_le : r ≤ P.1.steps.length := by omega
  have hdrop_eq : s₂.drop (s₂.length - m) = P.1.steps.drop r := by
    simp [s₂, r, List.drop_drop]
  rw [hdrop_eq]
  have hsplit := P.1.steps.take_append_drop r
  have hcf_split : (P.1.steps.take r).count false + (P.1.steps.drop r).count false = n := by
    have hcf := P.1.count_false; rw [← List.count_append, hsplit]; omega
  have hct_split : (P.1.steps.take r).count true + (P.1.steps.drop r).count true = n := by
    have hct := P.1.count_true; rw [← List.count_append, hsplit]; omega
  have hdiag := (isAboveDiag_origin_iff P.1).mp P.2 r hr_le
  omega

private theorem peakMerge_endPoint {n : ℕ} {j y : Fin n}
    (P₁ : AboveDiagPath j.1 y.1) (P₂ : AboveDiagPath (n - 1 - y.1) (n - 1 - j.1)) :
    endPoint (0, 0) (P₁.1.steps ++ [true, false] ++ P₂.1.steps.reverse.map Bool.not) =
      ((n : ℤ), (n : ℤ)) := by
  have h1f := P₁.1.count_false; have h1t := P₁.1.count_true
  have h2f := P₂.1.count_false; have h2t := P₂.1.count_true
  rw [endPoint_origin, List.count_append, List.count_append, List.count_append, List.count_append,
    count_false_map_not, count_true_map_not, List.count_reverse, List.count_reverse]
  have htf : ([true, false] : List Bool).count false = 1 := by decide
  have htt : ([true, false] : List Bool).count true = 1 := by decide
  rw [htf, htt]; ext <;> dsimp only <;> omega

private theorem peakMerge_aboveDiag {n : ℕ} {j y : Fin n} (hjy : j.1 ≤ y.1)
    (P₁ : AboveDiagPath j.1 y.1) (P₂ : AboveDiagPath (n - 1 - y.1) (n - 1 - j.1)) :
    IsAboveDiag (⟨P₁.1.steps ++ [true, false] ++ P₂.1.steps.reverse.map Bool.not,
      peakMerge_endPoint P₁ P₂⟩ : LatticePath (0, 0) ((n : ℤ), (n : ℤ))) := by
  rw [isAboveDiag_origin_iff]; intro m hm
  have hlen1 : P₁.1.steps.length = j.1 + y.1 := by have := P₁.1.length_eq; omega
  have hlen2 : P₂.1.steps.length = (n - 1 - y.1) + (n - 1 - j.1) := by
    have := P₂.1.length_eq; omega
  have h1f := P₁.1.count_false; have h1t := P₁.1.count_true
  have h2f := P₂.1.count_false; have h2t := P₂.1.count_true
  rcases le_or_gt m (j.1 + y.1) with hm1 | hm1
  · have hm1' : m ≤ (P₁.1.steps ++ [true, false]).length := by simp [hlen1]; omega
    rw [List.take_append_of_le_length hm1', List.take_append_of_le_length (by omega)]
    exact (isAboveDiag_origin_iff P₁.1).mp P₁.2 m (by omega)
  · rcases eq_or_lt_of_le (show j.1 + y.1 + 1 ≤ m by omega) with rfl | hm2
    · have htake : (P₁.1.steps ++ [true, false] ++ P₂.1.steps.reverse.map Bool.not).take
          (j.1 + y.1 + 1) = P₁.1.steps ++ [true] := by
        rw [List.take_append_of_le_length (by simp [hlen1]), List.take_append,
          List.take_of_length_le (by omega), show j.1 + y.1 + 1 - P₁.1.steps.length = 1 by omega]
        rfl
      rw [htake, List.count_append, List.count_append]; simp; omega
    · set d := m - (j.1 + y.1 + 2)
      have hm_le : m ≤ 2 * n := by
        change m ≤ (P₁.1.steps ++ [true, false] ++ P₂.1.steps.reverse.map Bool.not).length at hm
        simp [List.length_append, hlen1, hlen2] at hm; omega
      have htake : (P₁.1.steps ++ [true, false] ++ P₂.1.steps.reverse.map Bool.not).take m =
          P₁.1.steps ++ [true, false] ++ (P₂.1.steps.reverse.map Bool.not).take d := by
        rw [List.take_append, List.take_of_length_le (by simp [hlen1]; omega)]
        simp [d, List.length_append, hlen1]
      rw [htake, List.count_append, List.count_append, List.count_append, List.count_append,
        count_false_take_reverse_not, count_true_take_reverse_not]
      have htf : ([true, false] : List Bool).count false = 1 := by decide
      have htt : ([true, false] : List Bool).count true = 1 := by decide
      rw [htf, htt]
      have hsplit2 := P₂.1.steps.take_append_drop (P₂.1.steps.length - d)
      have h2f_split : (P₂.1.steps.take (P₂.1.steps.length - d)).count false +
          (P₂.1.steps.drop (P₂.1.steps.length - d)).count false = n - 1 - y.1 := by
        rw [← List.count_append, hsplit2]; omega
      have h2t_split : (P₂.1.steps.take (P₂.1.steps.length - d)).count true +
          (P₂.1.steps.drop (P₂.1.steps.length - d)).count true = n - 1 - j.1 := by
        rw [← List.count_append, hsplit2]; omega
      have hdiag2 := (isAboveDiag_origin_iff P₂.1).mp P₂.2 (P₂.1.steps.length - d) (by omega)
      omega

end PeakSplit

/-- Peak-splitting equivalence: for `j ≤ y`, Dyck paths of size `n` having a peak
`(j, y) → (j, y + 1) → (j + 1, y + 1)` correspond bijectively to pairs of above-diagonal paths
of dimensions `(j, y)` and `(n - 1 - y, n - 1 - j)`. -/
@[nolint defsWithUnderscore]
def peakSplitEquiv {n : ℕ} (j y : Fin n) (hjy : j.1 ≤ y.1) :
    {P : NorthEastDyckPath n // HasPeakAt P j y} ≃
      AboveDiagPath j.1 y.1 × AboveDiagPath (n - 1 - y.1) (n - 1 - j.1) where
  toFun P :=
    (⟨⟨P.1.1.steps.take (y.1 + j.1), peakSplit_fst_endPoint P.2⟩, peakSplit_fst_aboveDiag P.2⟩,
      ⟨⟨(P.1.1.steps.drop (y.1 + j.1 + 2)).reverse.map Bool.not, peakSplit_snd_endPoint P.2⟩,
        peakSplit_snd_aboveDiag P.2⟩)
  invFun Q :=
    ⟨⟨⟨Q.1.1.steps ++ [true, false] ++ Q.2.1.steps.reverse.map Bool.not,
        peakMerge_endPoint Q.1 Q.2⟩, peakMerge_aboveDiag hjy Q.1 Q.2⟩, by
      rw [hasPeakAt_iff]
      have hlen1 : Q.1.1.steps.length = y.1 + j.1 := by have := Q.1.1.length_eq; omega
      have h1f := Q.1.1.count_false; have h1t := Q.1.1.count_true
      have htake0 : (Q.1.1.steps ++ [true, false] ++ Q.2.1.steps.reverse.map Bool.not).take
          (y.1 + j.1) = Q.1.1.steps := by
        rw [List.take_append_of_le_length (by simp [hlen1]),
          List.take_append_of_le_length hlen1.ge, List.take_of_length_le hlen1.le]
      have htake1 : (Q.1.1.steps ++ [true, false] ++ Q.2.1.steps.reverse.map Bool.not).take
          (y.1 + j.1 + 1) = Q.1.1.steps ++ [true] := by
        rw [List.take_append_of_le_length (by simp [hlen1]), List.take_append,
          List.take_of_length_le (by omega), show y.1 + j.1 + 1 - Q.1.1.steps.length = 1 by omega]
        rfl
      have htake2 : (Q.1.1.steps ++ [true, false] ++ Q.2.1.steps.reverse.map Bool.not).take
          (y.1 + j.1 + 2) = Q.1.1.steps ++ [true, false] := by
        rw [List.take_append_of_le_length (by simp [hlen1]),
          List.take_of_length_le (by simp [hlen1])]
      refine ⟨?_, ?_, ?_⟩
      · rw [vertex_origin, htake0]; refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
      · rw [vertex_origin, htake1, List.count_append, List.count_append]
        simp only [List.count_singleton, Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
        refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
      · rw [vertex_origin, htake2, List.count_append, List.count_append]
        have htf : ([true, false] : List Bool).count false = 1 := by decide
        have htt : ([true, false] : List Bool).count true = 1 := by decide
        rw [htf, htt]; refine Prod.ext ?_ ?_ <;> dsimp only <;> omega⟩
  left_inv P := by
    apply Subtype.ext; apply Subtype.ext; apply LatticePath.ext; dsimp only
    rw [map_not_reverse_invol]; exact (split_steps_of_hasPeakAt P.2).symm
  right_inv Q := by
    ext1
    · apply Subtype.ext; apply LatticePath.ext; dsimp only
      have hlen1 : Q.1.1.steps.length = y.1 + j.1 := by have := Q.1.1.length_eq; omega
      rw [List.take_append_of_le_length (by simp [hlen1]),
        List.take_append_of_le_length hlen1.ge, List.take_of_length_le hlen1.le]
    · apply Subtype.ext; apply LatticePath.ext; dsimp only
      have hlen1 : (Q.1.1.steps ++ [true, false]).length = y.1 + j.1 + 2 := by
        have := Q.1.1.length_eq
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      rw [List.drop_append, List.drop_of_length_le hlen1.le, hlen1, Nat.sub_self, List.drop_zero,
        List.nil_append, map_not_reverse_invol]

@[simp, grind =]
theorem peakSplitEquiv_apply_fst_steps {n : ℕ} (j y : Fin n) (hjy : j.1 ≤ y.1)
    (P : {P : NorthEastDyckPath n // HasPeakAt P j y}) :
    ((peakSplitEquiv j y hjy P).1).1.steps = P.1.1.steps.take (y.1 + j.1) := by rfl

@[simp, grind =]
theorem peakSplitEquiv_apply_snd_steps {n : ℕ} (j y : Fin n) (hjy : j.1 ≤ y.1)
    (P : {P : NorthEastDyckPath n // HasPeakAt P j y}) :
    ((peakSplitEquiv j y hjy P).2).1.steps =
      (P.1.1.steps.drop (y.1 + j.1 + 2)).reverse.map Bool.not := by rfl

@[simp, grind =]
theorem peakSplitEquiv_symm_apply_steps {n : ℕ} (j y : Fin n) (hjy : j.1 ≤ y.1)
    (Q : AboveDiagPath j.1 y.1 × AboveDiagPath (n - 1 - y.1) (n - 1 - j.1)) :
    ((peakSplitEquiv j y hjy).symm Q).1.1.steps =
      Q.1.1.steps ++ [true, false] ++ Q.2.1.steps.reverse.map Bool.not := by rfl

/-! ### 7. Narayana Enumeration of Dyck Path Peaks -/

section NarayanaPeaks

/-- Finset of all peak coordinates `(j, y) : Fin n × Fin n` of `P : NorthEastDyckPath n`. -/
@[expose, nolint defsWithUnderscore] def peakFinset {n : ℕ} (P : NorthEastDyckPath n) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ HasPeakAt P p.1 p.2

/-- Definitional unfolding of `Papers.arxiv_2412_07873.peakFinset`. -/
theorem peakFinset_def {n : ℕ} (P : NorthEastDyckPath n) :
    peakFinset P = Finset.univ.filter fun p ↦ HasPeakAt P p.1 p.2 := rfl

@[simp, grind =]
theorem mem_peakFinset {n : ℕ} {P : NorthEastDyckPath n} {p : Fin n × Fin n} :
    p ∈ peakFinset P ↔ HasPeakAt P p.1 p.2 := by
  simp [peakFinset_def]

/-- The number of peaks of a size-`n` Dyck path `P`. -/
@[expose, nolint defsWithUnderscore] def peakCount {n : ℕ} (P : NorthEastDyckPath n) : ℕ :=
  (peakFinset P).card

/-- Definitional unfolding of `Papers.arxiv_2412_07873.peakCount`. -/
theorem peakCount_def {n : ℕ} (P : NorthEastDyckPath n) :
    peakCount P = (peakFinset P).card := rfl

private def peakStepIndices (s : List Bool) : Finset ℕ :=
  (Finset.range s.length).filter fun idx ↦ s[idx]? = some true ∧ s[idx + 1]? = some false

private theorem peakCount_eq_card_peakStepIndices {n : ℕ} (P : NorthEastDyckPath n) :
    peakCount P = (peakStepIndices P.1.steps).card := by
  rw [peakCount_def, peakFinset_def]
  refine Finset.card_bij (fun p _ ↦ p.2.1 + p.1.1) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun idx hidx ↦ ?_)
  · have hpk : HasPeakAt P p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hpk' := hasPeakAt_iff.mp hpk
    obtain ⟨hm1, hs1⟩ := getElem_of_vertex_succ_true P.1 (m := p.2.1 + p.1.1)
      (by rw [hpk'.1, hpk'.2.1]) (by rw [hpk'.1, hpk'.2.1])
    obtain ⟨_, hs2⟩ := getElem_of_vertex_succ_false P.1 (m := p.2.1 + p.1.1 + 1)
      (by rw [hpk'.2.1, hpk'.2.2]) (by rw [hpk'.2.1, hpk'.2.2])
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1, hs1, hs2⟩
  · have h1 := (hasPeakAt_iff.mp (Finset.mem_filter.mp hp₁).2).1
    have h2 := (hasPeakAt_iff.mp (Finset.mem_filter.mp hp₂).2).1
    rw [heq, h2] at h1
    have hj : p₁.1 = p₂.1 := Fin.ext (by
      have := congrArg Prod.fst h1; dsimp only at this; omega)
    have hy : p₁.2 = p₂.2 := Fin.ext (by
      have := congrArg Prod.snd h1; dsimp only at this; omega)
    exact Prod.ext hj hy
  · simp only [peakStepIndices, Finset.mem_filter, Finset.mem_range] at hidx
    rcases hidx with ⟨hidx_lt, hs1, hs2⟩
    have hidx1_lt : idx + 1 < P.1.steps.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hs2
      cases hs2
    set j₀ := (P.1.steps.take idx).count false
    set y₀ := (P.1.steps.take idx).count true
    have hjy_sum : y₀ + j₀ = idx := by
      have hlen : (P.1.steps.take idx).length = idx := List.length_take_of_le (by omega)
      have hsum : (P.1.steps.take idx).count false + (P.1.steps.take idx).count true =
          (P.1.steps.take idx).length := by
        induction (P.1.steps.take idx) with
        | nil => simp
        | cons b l ih => cases b <;> simp <;> omega
      omega
    have htake1 : P.1.steps.take (idx + 1) = P.1.steps.take idx ++ [true] := by
      rw [List.take_succ_eq_append_getElem hidx_lt]
      rw [List.getElem?_eq_getElem hidx_lt] at hs1
      rw [Option.some.inj hs1]
    have htake2 : P.1.steps.take (idx + 2) = P.1.steps.take idx ++ [true, false] := by
      rw [List.take_succ_eq_append_getElem hidx1_lt, htake1, List.append_assoc]
      rw [List.getElem?_eq_getElem hidx1_lt] at hs2
      rw [Option.some.inj hs2]; rfl
    have hy₀_lt : y₀ < n := by
      have hsub := (List.take_prefix (idx + 1) P.1.steps).sublist.count_le true
      have hct := P.1.count_true
      rw [htake1, List.count_append] at hsub
      dsimp only at hct; simp at hsub; omega
    have hj₀_lt : j₀ < n := by
      have hsub := (List.take_prefix (idx + 2) P.1.steps).sublist.count_le false
      have hcf := P.1.count_false
      rw [htake2, List.count_append] at hsub
      have htf : ([true, false] : List Bool).count false = 1 := by decide
      dsimp only at hcf; rw [htf] at hsub; omega
    refine ⟨(⟨j₀, hj₀_lt⟩, ⟨y₀, hy₀_lt⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hjy_sum⟩
    rw [hasPeakAt_iff, hjy_sum, vertex_origin, vertex_origin, vertex_origin, htake1, htake2,
      List.count_append, List.count_append, List.count_append, List.count_append]
    have htf : ([true, false] : List Bool).count false = 1 := by decide
    have htt : ([true, false] : List Bool).count true = 1 := by decide
    simp only [List.count_singleton, Bool.true_beq, Bool.false_eq_true,
      ↓reduceIte, htf, htt, Nat.add_zero]
    refine ⟨rfl, rfl, ?_⟩
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]

private theorem peakStepIndices_eq_dyckWord_peakFinset {n : ℕ} (P : NorthEastDyckPath n) :
    peakStepIndices P.1.steps = (northEastDyckPathEquivDyckWord n P).1.peakFinset := by
  ext idx
  simp only [peakStepIndices, Finset.mem_filter, Finset.mem_range,
    DyckWord.mem_peakFinset, DyckWord.isPeak_def, northEastDyckPathEquivDyckWord_apply_toList,
    List.getElem?_map]
  have hlen : P.1.steps.length = 2 * n := by have := P.1.length_eq; omega
  have hconv : ∀ m : ℕ,
      ((P.1.steps[m]?.map fun b ↦ if b then DyckStep.U else DyckStep.D) =
          some DyckStep.U ↔ P.1.steps[m]? = some true) ∧
      ((P.1.steps[m]?.map fun b ↦ if b then DyckStep.U else DyckStep.D) =
          some DyckStep.D ↔ P.1.steps[m]? = some false) := by
    intro m; cases P.1.steps[m]? with
    | none => simp
    | some b => cases b <;> simp
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨(hconv idx).1.mpr h1, (hconv (idx + 1)).2.mpr h2⟩
  · rintro ⟨h1, h2⟩
    have h1' := (hconv idx).1.mp h1
    have hlt : idx < P.1.steps.length := by
      by_contra hge
      rw [List.getElem?_eq_none (not_lt.mp hge)] at h1'
      cases h1'
    exact ⟨hlt, h1', (hconv (idx + 1)).2.mp h2⟩

private theorem peakCount_eq_dyckWord_peakFinset_card {n : ℕ} (P : NorthEastDyckPath n) :
    peakCount P = (northEastDyckPathEquivDyckWord n P).1.peakFinset.card := by
  rw [peakCount_eq_card_peakStepIndices, peakStepIndices_eq_dyckWord_peakFinset]

/-- **Remark 4.1 (Narayana numbers, Dyck path form)**: the number of size-`n` Dyck paths with
exactly `k` peaks equals `PaperLib.Nat.narayanaNumber n k`. -/
theorem card_northEastDyckPath_peaks_eq_narayana (n k : ℕ) :
    (Finset.univ.filter fun P : NorthEastDyckPath n ↦ peakCount P = k).card =
      PaperLib.Nat.narayanaNumber n k := by
  have heq := Finset.card_equiv (northEastDyckPathEquivDyckWord n)
    (s := Finset.univ.filter fun P : NorthEastDyckPath n ↦ peakCount P = k)
    (t := Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
      p.1.peakFinset.card = k)
    (fun P ↦ by simp [peakCount_eq_dyckWord_peakFinset_card])
  rw [heq, DyckWord.card_filter_peakFinset_eq_narayana]

/-- **Remark 4.1 (cleared-denominator form)**: for `1 ≤ n` and `1 ≤ k`,
`k * #{P : NorthEastDyckPath n | peakCount P = k} = (n - 1).choose (k - 1) * n.choose (k - 1)`. -/
theorem mul_card_northEastDyckPath_peaks {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k * (Finset.univ.filter fun P : NorthEastDyckPath n ↦ peakCount P = k).card =
      (n - 1).choose (k - 1) * n.choose (k - 1) := by
  rw [card_northEastDyckPath_peaks_eq_narayana]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using PaperLib.Nat.mul_narayanaNumber_succ m r

/-- **Remark 4.1 (rational form)**: for `1 ≤ n` and `1 ≤ k`, the number of size-`n` Dyck paths
with exactly `k` peaks equals `(1 / k) * (n - 1).choose (k - 1) * n.choose (k - 1)`. -/
theorem card_northEastDyckPath_peaks_rat {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((Finset.univ.filter fun P : NorthEastDyckPath n ↦ peakCount P = k).card : ℚ) =
      (1 / (k : ℚ)) * ((n - 1).choose (k - 1) : ℚ) * (n.choose (k - 1) : ℚ) := by
  have hmul : (k : ℚ) * ((Finset.univ.filter fun P : NorthEastDyckPath n ↦
      peakCount P = k).card : ℚ) =
      ((n - 1).choose (k - 1) : ℚ) * (n.choose (k - 1) : ℚ) := by
    exact_mod_cast mul_card_northEastDyckPath_peaks hn hk
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]
  linarith

/-- For `1 ≤ n`, no size-`n` Dyck path has `0` peaks. -/
theorem card_northEastDyckPath_peaks_zero {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun P : NorthEastDyckPath n ↦ peakCount P = 0).card = 0 := by
  rw [card_northEastDyckPath_peaks_eq_narayana,
    PaperLib.Nat.narayanaNumber_eq_zero_of_zero (by omega)]

end NarayanaPeaks

end Papers.arxiv_2412_07873
