module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Papers.arxiv_2410_04860.MotzkinPaths

/-!
# Catalan Enumeration of Bicolored Motzkin Paths

This module formalizes the step-doubling and contraction bijections of `arXiv:2410.04860`:
1. Step-doubling bijections `motzPathEquivDyckWord` and `motz1PathEquivDyckWord` showing
   $|\mathrm{Motz}(n)| = C_{n+1}$ and $|\mathrm{Motz}^1(n)| = C_n$.
2. Contraction bijections `phiMotz2` and `phiMotz12` showing $|\mathrm{Motz}^2(n)| = C_n$ and
   $|\mathrm{Motz}^{1,2}(n)| = C_{n-1}$.
3. Disjoint-union bijection `twoRowRectSigmaEquivMotz12` giving
   $|\bigsqcup_{2b + k = n} \mathrm{SYT}^{+k}(2 \times b)| = C_{n-1}$ for $n \ge 2$.

All declarations are proved under standard Lean axioms.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v2`, lines 438–483).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04860

open TauCeti

/-! ### Step-doubling and contraction $\phi$: Catalan enumeration of Motzkin families -/

/-- Pair of Dyck steps associated to a single bicolored step under step-doubling. -/
def stepPairToDyck : BicoloredStep → DyckStep × DyckStep
  | .U => (.U, .U) | .D => (.D, .D) | .u => (.D, .U) | .d => (.U, .D)
/-- Inverse of `stepPairToDyck`, recovering a bicolored step from a pair of Dyck steps. -/
def dyckPairToStep : DyckStep × DyckStep → BicoloredStep
  | (.U, .U) => .U | (.D, .D) => .D | (.D, .U) => .u | (.U, .D) => .d
@[simp] theorem dyckPairToStep_stepPairToDyck (s : BicoloredStep) :
    dyckPairToStep (stepPairToDyck s) = s := by cases s <;> rfl
@[simp] theorem stepPairToDyck_dyckPairToStep (p : DyckStep × DyckStep) :
    stepPairToDyck (dyckPairToStep p) = p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- Double every bicolored step in `w` into two `DyckStep`s. -/
def doubleSteps : List BicoloredStep → List DyckStep
  | [] => []
  | s :: rest => (stepPairToDyck s).1 :: (stepPairToDyck s).2 :: doubleSteps rest
/-- Contract adjacent pairs of `DyckStep`s into `BicoloredStep`s. -/
def undoubleSteps : List DyckStep → List BicoloredStep
  | a :: b :: rest => dyckPairToStep (a, b) :: undoubleSteps rest
  | _ => []

@[simp] theorem length_doubleSteps (w : List BicoloredStep) :
    (doubleSteps w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [doubleSteps, List.length_cons, ih]; omega
@[simp] theorem undoubleSteps_doubleSteps (w : List BicoloredStep) :
    undoubleSteps (doubleSteps w) = w := by
  induction w with | nil => rfl | cons _ _ ih => simp [doubleSteps, undoubleSteps, ih]
private lemma doubleSteps_undoubleSteps_of_even :
    ∀ (L : List DyckStep) (m : ℕ),
      L.length = 2 * m → doubleSteps (undoubleSteps L) = L ∧ (undoubleSteps L).length = m
  | [], 0, _ => ⟨rfl, rfl⟩
  | [], _ + 1, h | _ :: _ :: _, 0, h => by simp at h
  | [_], _, h => by simp at h; omega
  | _ :: _ :: rest, m + 1, h => by
    simp only [List.length_cons] at h
    rcases doubleSteps_undoubleSteps_of_even rest m (by omega) with ⟨h1, h2⟩
    exact ⟨by simp [undoubleSteps, doubleSteps, h1], by simp [undoubleSteps, h2]⟩
private lemma count_U_cons_U (L : List DyckStep) :
    (DyckStep.U :: L).count .U = L.count .U + 1 := by simp
private lemma count_D_cons_U (L : List DyckStep) : (DyckStep.U :: L).count .D = L.count .D := by
  simp
private lemma count_U_cons_D (L : List DyckStep) : (DyckStep.D :: L).count .U = L.count .U := by
  simp
private lemma count_D_cons_D (L : List DyckStep) :
    (DyckStep.D :: L).count .D = L.count .D + 1 := by simp
private lemma count_U_singleton_D : [DyckStep.D].count .U = 0 := by decide
private lemma count_D_singleton_D : [DyckStep.D].count .D = 1 := by decide
private lemma count_doubleSteps_diff (w : List BicoloredStep) :
    ((doubleSteps w).count .U : ℤ) - ((doubleSteps w).count .D : ℤ) =
      2 * ((upCount w : ℤ) - (downCount w : ℤ)) := by
  induction w with
  | nil => simp [doubleSteps]
  | cons s _ ih =>
    cases s <;> simp only [doubleSteps, stepPairToDyck, count_U_cons_U, count_D_cons_U,
      count_U_cons_D, count_D_cons_D, upCount_cons, downCount_cons, reduceCtorEq, ↓reduceIte] <;>
      omega
private lemma take_doubleSteps_two_mul (w : List BicoloredStep) (j : ℕ) :
    (doubleSteps w).take (2 * j) = doubleSteps (w.take j) := by
  induction w generalizing j with
  | nil => simp [doubleSteps]
  | cons _ _ ih =>
    rcases j with _ | j; · simp [doubleSteps]
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]; simp [doubleSteps, ih j]
private lemma count_take_doubleSteps_even (w : List BicoloredStep) (j : ℕ) :
    (((doubleSteps w).take (2 * j)).count .U : ℤ) -
      (((doubleSteps w).take (2 * j)).count .D : ℤ) = 2 * prefixHeight w j := by
  rw [take_doubleSteps_two_mul, count_doubleSteps_diff, prefixHeight_eq_upCount_sub_downCount]
private lemma count_take_doubleSteps_odd (w : List BicoloredStep) {j : ℕ} (hj : j < w.length) :
    (((doubleSteps w).take (2 * j + 1)).count .U : ℤ) -
      (((doubleSteps w).take (2 * j + 1)).count .D : ℤ) =
      2 * prefixHeight w j + (if w[j] = .U ∨ w[j] = .d then 1 else -1) := by
  induction w generalizing j with
  | nil => simp at hj
  | cons s rest ih =>
    rcases j with _ | j; · cases s <;> simp [doubleSteps, stepPairToDyck]
    simp only [List.length_cons] at hj; rw [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega]
    simp only [doubleSteps, List.take_succ_cons, prefixHeight_cons_succ, List.getElem_cons_succ]
    have hrest := ih (j := j) (by omega)
    cases s <;> simp only [stepPairToDyck, count_U_cons_U, count_D_cons_U, count_U_cons_D,
      count_D_cons_D, stepDelta_U, stepDelta_D, stepDelta_u, stepDelta_d] <;> omega
private lemma dyckWord_semilength_eq (p : DyckWord) {m : ℕ} (h : p.toList.length = 2 * m) :
    p.semilength = m := by have h2 := p.two_mul_semilength_eq_length; omega
/-- Step-doubling bijection between `Motz1Path n` and Dyck words of semilength $n$. -/
def motz1PathEquivDyckWord (n : ℕ) :
    Motz1Path n ≃ {p : DyckWord // p.semilength = n} where
  toFun P :=
    have hbal : (doubleSteps P.toList).count .U = (doubleSteps P.toList).count .D := by
      have h := count_doubleSteps_diff P.toList; have hz := P.upCount_eq_downCount; omega
    ⟨{ toList := doubleSteps P.toList
       count_U_eq_count_D := hbal
       count_D_le_count_U := fun k ↦ by
         rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
         · have hev := count_take_doubleSteps_even P.toList j
           have hnn := P.nonneg.prefixHeight_nonneg j; omega
         · rcases lt_or_ge j P.toList.length with hj | hj
           · have hodd := count_take_doubleSteps_odd P.toList hj
             have hnn := P.nonneg.prefixHeight_nonneg j
             have hnn1 := P.nonneg.prefixHeight_nonneg (j + 1)
             rw [prefixHeight_succ_of_lt P.toList hj] at hnn1
             have hu : P.toList[j] = .u → 0 < prefixHeight P.toList j :=
               fun hju ↦ noUmberAtZero_iff.mp P.no_umber_zero ⟨j, hj⟩ hju
             cases hs : P.toList[j] with
             | U => simp only [hs, stepDelta_U, true_or, ↓reduceIte] at hodd hnn1; omega
             | D =>
               simp only [hs, stepDelta_D, reduceCtorEq, or_self, ↓reduceIte] at hodd hnn1; omega
             | u =>
               have hpos := hu hs
               simp only [hs, reduceCtorEq, or_self, ↓reduceIte] at hodd; omega
             | d => simp only [hs, stepDelta_d, or_true, ↓reduceIte] at hodd hnn1; omega
           · rw [List.take_of_length_le (by rw [length_doubleSteps]; omega), hbal] },
     dyckWord_semilength_eq _ (by rw [length_doubleSteps, P.length_eq])⟩
  invFun p :=
    have hplen : p.1.toList.length = 2 * n := (p.2 ▸ p.1.two_mul_semilength_eq_length).symm
    have hpair := doubleSteps_undoubleSteps_of_even p.1.toList n hplen
    { toList := undoubleSteps p.1.toList
      length_eq := hpair.2
      nonneg := isNonnegPath_iff.mpr fun j _ ↦ by
        have hev := count_take_doubleSteps_even (undoubleSteps p.1.toList) j
        have hle := p.1.count_D_le_count_U (2 * j); rw [hpair.1] at hev; omega
      end_zero := by
        have hev := count_doubleSteps_diff (undoubleSteps p.1.toList)
        rw [hpair.1, p.1.count_U_eq_count_D] at hev
        rw [prefixHeight_of_length_le hpair.2.le]; omega
      no_umber_zero := noUmberAtZero_iff.mpr fun j hju ↦ by
        have hodd := count_take_doubleSteps_odd (undoubleSteps p.1.toList) j.2
        have hle := p.1.count_D_le_count_U (2 * j.1 + 1)
        have hju' : (undoubleSteps p.1.toList)[j.1] = .u := hju
        rw [hpair.1, ite_eq_right_iff.mpr (by simp [hju'])] at hodd; omega }
  left_inv P := Motz1Path.ext (undoubleSteps_doubleSteps P.toList)
  right_inv p := Subtype.ext (DyckWord.ext
    (doubleSteps_undoubleSteps_of_even p.1.toList n
      (p.2 ▸ p.1.two_mul_semilength_eq_length).symm).1)
private lemma dyckWord_mid_decomp {n : ℕ} (p : {p : DyckWord // p.semilength = n + 1}) :
    DyckStep.U :: (p.1.toList.dropLast.tail ++ [DyckStep.D]) = p.1.toList ∧
      p.1.toList.dropLast.tail.length = 2 * n := by
  have hp_ne : p.1 ≠ 0 := fun h0 ↦ by have hs := p.2; rw [h0, DyckWord.semilength_zero] at hs; omega
  have hcons : DyckStep.U :: (p.1.toList.dropLast.tail ++ [DyckStep.D]) = p.1.toList := by
    simpa only [List.cons_append] using p.1.cons_tail_dropLast_concat hp_ne
  have hplen : p.1.toList.length = 2 * (n + 1) := (p.2 ▸ p.1.two_mul_semilength_eq_length).symm
  have hc := congrArg List.length hcons
  simp only [List.length_cons, List.length_append, List.length_nil, hplen] at hc
  exact ⟨hcons, by omega⟩
/-- Framed step-doubling bijection (`U :: (doubleSteps w ++ [D])`) between `MotzPath n` and Dyck
words of semilength $n + 1$. -/
def motzPathEquivDyckWord (n : ℕ) :
    MotzPath n ≃ {p : DyckWord // p.semilength = n + 1} where
  toFun P :=
    let L := DyckStep.U :: (doubleSteps P.toList ++ [DyckStep.D])
    have hLlen : L.length = 2 * (n + 1) := by
      simp only [L, List.length_cons, List.length_append, List.length_nil, length_doubleSteps,
        P.length_eq]; omega
    have hbal : L.count .U = L.count .D := by
      have h := count_doubleSteps_diff P.toList; have hz := P.upCount_eq_downCount
      simp only [L, count_U_cons_U, count_D_cons_U, List.count_append, count_U_singleton_D,
        count_D_singleton_D]; omega
    ⟨{ toList := L
       count_U_eq_count_D := hbal
       count_D_le_count_U := fun k ↦ by
         rcases k with _ | k; · simp [L]
         rcases le_or_gt k (2 * n) with hk | hk
         · have hk' : k ≤ (doubleSteps P.toList).length := by
             rw [length_doubleSteps, P.length_eq]; exact hk
           rw [show L.take (k + 1) = DyckStep.U :: (doubleSteps P.toList).take k by
             simp only [L, List.take_succ_cons, List.take_append_of_le_length hk'],
             count_U_cons_U, count_D_cons_U]
           rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
           · have hev := count_take_doubleSteps_even P.toList j
             have hnn := P.nonneg.prefixHeight_nonneg j; omega
           · have hjlt : j < P.toList.length := by rw [P.length_eq]; omega
             have hodd := count_take_doubleSteps_odd P.toList hjlt
             have hnn := P.nonneg.prefixHeight_nonneg j; split_ifs at hodd <;> omega
         · rw [List.take_of_length_le (by omega), hbal] },
     dyckWord_semilength_eq _ hLlen⟩
  invFun p :=
    have hmid := dyckWord_mid_decomp p
    have hpair := doubleSteps_undoubleSteps_of_even p.1.toList.dropLast.tail n hmid.2
    { toList := undoubleSteps p.1.toList.dropLast.tail
      length_eq := hpair.2
      nonneg := isNonnegPath_iff.mpr fun j hj ↦ by
        have hev := count_take_doubleSteps_even (undoubleSteps p.1.toList.dropLast.tail) j
        have hle := p.1.count_D_le_count_U (2 * j + 1)
        have htake : p.1.toList.take (2 * j + 1) =
            DyckStep.U :: p.1.toList.dropLast.tail.take (2 * j) := by
          conv_lhs => rw [← hmid.1]
          rw [List.take_succ_cons,
            List.take_append_of_le_length (by rw [hmid.2]; rw [hpair.2] at hj; omega)]
        rw [htake, count_U_cons_U, count_D_cons_U] at hle; rw [hpair.1] at hev; omega
      end_zero := by
        have hev := count_doubleSteps_diff (undoubleSteps p.1.toList.dropLast.tail)
        have hbal := p.1.count_U_eq_count_D
        rw [← hmid.1, count_U_cons_U, count_D_cons_U, List.count_append, List.count_append,
          count_U_singleton_D, count_D_singleton_D] at hbal
        rw [hpair.1] at hev; rw [prefixHeight_of_length_le hpair.2.le]; omega }
  left_inv P := MotzPath.ext (by
    change undoubleSteps ((DyckStep.U :: (doubleSteps P.toList ++ [DyckStep.D])).dropLast.tail) = _
    rw [← List.cons_append, List.dropLast_concat, List.tail_cons, undoubleSteps_doubleSteps])
  right_inv p := by
    have hmid := dyckWord_mid_decomp p; refine Subtype.ext (DyckWord.ext ?_)
    change DyckStep.U :: (doubleSteps (undoubleSteps _) ++ [DyckStep.D]) = p.1.toList
    rw [(doubleSteps_undoubleSteps_of_even _ n hmid.2).1]; exact hmid.1
/-- Unconstrained bicolored Motzkin paths of length $n$ are enumerated by $C_{n+1}$. -/
theorem card_motzPath (n : ℕ) : Fintype.card (MotzPath n) = catalan (n + 1) := by
  rw [Fintype.card_congr (motzPathEquivDyckWord n), DyckWord.card_dyckWord_semilength_eq_catalan]
/-- Bicolored Motzkin paths of length $n$ with no umber steps at height $0$ are enumerated by
$C_n$. -/
theorem card_motz1Path (n : ℕ) : Fintype.card (Motz1Path n) = catalan n := by
  rw [Fintype.card_congr (motz1PathEquivDyckWord n), DyckWord.card_dyckWord_semilength_eq_catalan]
/-- Contraction map $\phi$ on step lists: contracts the first occurrence of `(U, D)` to `d` and
`(u, D)` to `D`, or drops the final step when no down step occurs. -/
def phiList : List BicoloredStep → List BicoloredStep
  | [] | [_] => []
  | .U :: .D :: rest => .d :: rest | .u :: .D :: rest => .D :: rest
  | s :: rest => s :: phiList rest
/-- Expansion map inverse to `phiList`: expands the first occurrence of `d` to `(U, D)` and `D`
to `(u, D)`, or appends `u` when neither `d` nor `D` occurs. -/
def psiList : List BicoloredStep → List BicoloredStep
  | [] => [.u]
  | .U :: v => .U :: psiList v | .u :: v => .u :: psiList v
  | .d :: v => .U :: .D :: v | .D :: v => .u :: .D :: v
@[simp] theorem length_psiList (v : List BicoloredStep) : (psiList v).length = v.length + 1 := by
  induction v with | nil => rfl | cons s _ ih => cases s <;> simp [psiList, ih]
private lemma psiList_ne_nil (v : List BicoloredStep) : psiList v ≠ [] := by
  cases v with | nil => simp [psiList] | cons s _ => cases s <;> simp [psiList]
private lemma head_psiList_ne_D (v : List BicoloredStep) :
    (psiList v).head (psiList_ne_nil v) ≠ .D := by
  cases v with | nil => simp [psiList] | cons s _ => cases s <;> simp [psiList]
@[simp] theorem phiList_psiList (v : List BicoloredStep) : phiList (psiList v) = v := by
  induction v with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | d | D => rfl
    | U | u =>
      simp only [psiList]; rcases hps : psiList rest with _ | ⟨t, tail⟩
      · exact False.elim (psiList_ne_nil rest hps)
      · have ht : t ≠ .D := by simpa [hps] using head_psiList_ne_D rest
        cases t <;> first | exact False.elim (ht rfl) | (dsimp only [phiList]; rw [← hps, ih])
private lemma prefixHeight_psiList_end (v : List BicoloredStep) :
    prefixHeight (psiList v) (psiList v).length = prefixHeight v v.length := by
  induction v with
  | nil => simp [psiList]
  | cons s _ ih => rw [prefixHeight_length] at ih ⊢; cases s <;> simp [psiList] at ih ⊢ <;> omega
private lemma upCount_add_umberCount_psiList (v : List BicoloredStep) :
    upCount (psiList v) + umberCount (psiList v) = upCount v + umberCount v + 1 := by
  induction v with
  | nil => simp [psiList]
  | cons s _ ih => cases s <;> simp [psiList, upCount_cons, umberCount_cons] at ih ⊢ <;> omega
private lemma nonneg_psiList_iff (v : List BicoloredStep) (h : ℤ) :
    (∀ j, 0 ≤ h + prefixHeight (psiList v) j) ↔ (∀ j, 0 ≤ h + prefixHeight v j) := by
  induction v generalizing h with
  | nil =>
    refine ⟨fun H _ ↦ by simpa using H 0, fun H j ↦ ?_⟩
    have h0 : 0 ≤ h := by simpa using H 0
    rcases j with _ | _ <;> simp [psiList] <;> omega
  | cons s rest ih =>
    cases s with
    | d | D =>
      refine ⟨fun H j ↦ ?_, fun H j ↦ ?_⟩
      · rcases j with _ | k; · simpa using H 0
        have hk := H (k + 2); simp [psiList] at hk ⊢; omega
      · have h0 : 0 ≤ h := by simpa using H 0
        rcases j with _ | _ | k; · simp; omega
        · simp [psiList]; omega
        · have hk := H (k + 1); simp [psiList] at hk ⊢; omega
    | U =>
      refine ⟨fun H j ↦ ?_, fun H j ↦ ?_⟩
      · rcases j with _ | k; · simpa using H 0
        have hk := (ih (h + 1)).mp (fun m ↦ by have hm := H (m + 1); simp [psiList] at hm; omega) k
        simp only [prefixHeight_cons_succ, stepDelta_U]; omega
      · rcases j with _ | k; · simpa using H 0
        have hk := (ih (h + 1)).mpr (fun m ↦ by have hm := H (m + 1); simp at hm; omega) k
        simp only [psiList, prefixHeight_cons_succ, stepDelta_U]; omega
    | u =>
      refine ⟨fun H j ↦ ?_, fun H j ↦ ?_⟩
      · rcases j with _ | k; · simpa using H 0
        simpa using (ih h).mp (fun m ↦ by simpa [psiList] using H (m + 1)) k
      · rcases j with _ | k; · simpa using H 0
        simpa [psiList] using (ih h).mpr (fun m ↦ by simpa using H (m + 1)) k
private lemma noDenimBeforeFirstDown_psiList (v : List BicoloredStep) :
    NoDenimBeforeFirstDown (psiList v) := by
  rw [noDenimBeforeFirstDown_iff]; induction v with
  | nil => rintro ⟨_ | _, hlt⟩ hj <;> simp [psiList] at hj hlt
  | cons s rest ih =>
    cases s with
    | d | D =>
      rintro ⟨_ | _ | k, _⟩ hj; · simp [psiList] at hj
      · simp [psiList] at hj
      · exact ⟨⟨1, by simp [psiList]⟩, by change 1 < k + 2; omega, rfl⟩
    | U | u =>
      rintro ⟨_ | k, hlt⟩ hj; · simp [psiList] at hj
      obtain ⟨i, hi, hiD⟩ := ih ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ (by simpa [psiList] using hj)
      exact ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, Nat.succ_lt_succ hi, by simpa [psiList] using hiD⟩
private lemma noUmberOpt_iff {w : List BicoloredStep} :
    NoUmberAtZero w ↔ ∀ j : ℕ, w[j]? = some .u → 0 < prefixHeight w j := by
  rw [noUmberAtZero_iff]; refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ h j.1 ?_⟩
  · rcases List.getElem?_eq_some_iff.mp hj with ⟨hjlt, hjeq⟩; exact h ⟨j, hjlt⟩ hjeq
  · rw [List.getElem?_eq_getElem j.2]; exact congrArg some hj
private lemma noUmberAtHeight_of_psiList :
    ∀ (v : List BicoloredStep) (h : ℤ),
      (∀ j : ℕ, (psiList v)[j]? = some .u → 0 < h + prefixHeight (psiList v) j) →
      (∀ j : ℕ, v[j]? = some .u → 0 < h + prefixHeight v j)
  | [], _, _, _, hj => by simp at hj
  | .d :: _, _, _, 0, hj | .D :: _, _, _, 0, hj | .U :: _, _, _, 0, hj => by simp at hj
  | .d :: _, _, H, k + 1, hj => by
    have hk := H (k + 2) (by simpa [psiList] using hj)
    simp only [psiList, prefixHeight_cons_succ, stepDelta_U, stepDelta_D, stepDelta_d] at hk ⊢
    omega
  | .D :: _, _, H, k + 1, hj => by
    have hk := H (k + 2) (by simpa [psiList] using hj)
    simp only [psiList, prefixHeight_cons_succ, stepDelta_u, stepDelta_D] at hk ⊢; omega
  | .U :: rest, h, H, k + 1, hj => by
    have hk := noUmberAtHeight_of_psiList rest (h + 1)
      (fun m hm ↦ by
        have hm' := H (m + 1) (by simpa [psiList] using hm); simp [psiList] at hm'; omega)
      k (by simpa using hj)
    simp only [prefixHeight_cons_succ, stepDelta_U]; omega
  | .u :: _, _, H, 0, _ => by simpa [psiList] using H 0 rfl
  | .u :: rest, h, H, k + 1, hj => by
    simpa using noUmberAtHeight_of_psiList rest h
      (fun m hm ↦ by simpa [psiList] using H (m + 1) (by simpa [psiList] using hm))
      k (by simpa using hj)
private lemma noUmberAtHeight_psiList {v : List BicoloredStep} {h : ℤ}
    (hh : 0 ≤ h) (hv : ∀ j, 0 ≤ h + prefixHeight v j)
    (hu : ∀ j : ℕ, v[j]? = some .u → 0 < h + prefixHeight v j)
    (hor : 0 < h ∨ .D ∈ v ∨ .d ∈ v) :
    ∀ j : ℕ, (psiList v)[j]? = some .u → 0 < h + prefixHeight (psiList v) j := by
  induction v generalizing h with
  | nil =>
    rcases hor with hpos | hD | hd
    · rintro (_ | _) hj; · simpa using hpos
      simp [psiList] at hj
    · simp at hD
    · simp at hd
  | cons s rest ih =>
    cases s with
    | d =>
      rintro (_ | _ | k) hju; · simp [psiList] at hju
      · simp [psiList] at hju
      · have hk := hu (k + 1) (by simpa [psiList] using hju)
        simp only [psiList, prefixHeight_cons_succ, stepDelta_U, stepDelta_D, stepDelta_d] at hk ⊢
        omega
    | D =>
      have hh1 : 1 ≤ h := by have h1 := hv 1; simp at h1; omega
      rintro (_ | _ | k) hju; · simp; omega
      · simp [psiList] at hju
      · have hk := hu (k + 1) (by simpa [psiList] using hju)
        simp only [psiList, prefixHeight_cons_succ, stepDelta_u, stepDelta_D] at hk ⊢; omega
    | U =>
      rintro (_ | k) hju; · simp [psiList] at hju
      simp only [psiList, List.getElem?_cons_succ, prefixHeight_cons_succ, stepDelta_U] at hju ⊢
      have hk := ih (h := h + 1) (by omega)
        (fun m ↦ by have hm := hv (m + 1); simp at hm; omega)
        (fun m hm ↦ by have hm' := hu (m + 1) (by simpa using hm); simp at hm'; omega)
        (Or.inl (by omega)) k hju
      omega
    | u =>
      have hh_pos : 0 < h := by simpa using hu 0 rfl
      rintro (_ | k) hju; · simpa using hh_pos
      simp only [psiList, List.getElem?_cons_succ, prefixHeight_cons_succ, stepDelta_u,
        zero_add] at hju ⊢
      exact ih hh (fun m ↦ by simpa using hv (m + 1))
        (fun m hm ↦ by simpa using hu (m + 1) (by simpa using hm)) (Or.inl hh_pos) k hju
private lemma psiList_phiList :
    ∀ {w : List BicoloredStep},
      w ≠ [] → w.head? ≠ some .D → NoDenimBeforeFirstDown w → (.D ∈ w ∨ ∀ x ∈ w, x = .u) →
      psiList (phiList w) = w
  | [], hne, _, _, _ => False.elim (hne rfl)
  | [s], _, hhead, _, hor => by
    have hsD : s ≠ .D := by simpa using hhead
    rcases hor with hD | hall; · simp at hD; exact False.elim (hsD hD.symm)
    rw [hall s (List.mem_singleton_self s)]; rfl
  | s :: t :: rest, _, hhead, hd, hor => by
    have hsD : s ≠ .D := by simpa using hhead
    have hsd : s ≠ .d := fun hsd ↦ by
      obtain ⟨i, hi, -⟩ := noDenimBeforeFirstDown_iff.mp hd ⟨0, by simp⟩ (by simpa using hsd)
      exact Nat.not_lt_zero i.1 hi
    have hsUu : s = .U ∨ s = .u := by cases s <;> tauto
    by_cases htD : t = .D
    · subst htD; rcases hsUu with rfl | rfl <;> rfl
    · have hd_tail : NoDenimBeforeFirstDown (t :: rest) := by
        rw [noDenimBeforeFirstDown_iff] at hd ⊢; intro j hj
        obtain ⟨i, hij, hiD⟩ := hd j.succ (by simpa using hj)
        rcases i with ⟨_ | k, hik⟩; · exact False.elim (hsD (by simpa using hiD))
        exact ⟨⟨k, Nat.lt_of_succ_lt_succ hik⟩, Nat.lt_of_succ_lt_succ hij, by simpa using hiD⟩
      have hor_tail : .D ∈ (t :: rest) ∨ ∀ x ∈ (t :: rest), x = .u := by
        rcases hor with hD | hall
        · rcases List.mem_cons.mp hD with hDs | hDt
          · exact False.elim (hsD hDs.symm)
          · exact Or.inl hDt
        · exact Or.inr fun x hx ↦ hall x (List.mem_cons_of_mem s hx)
      have hphi : phiList (s :: t :: rest) = s :: phiList (t :: rest) := by
        rcases hsUu with rfl | rfl <;> cases t <;> simp_all [phiList]
      have hpsi : psiList (s :: phiList (t :: rest)) = s :: psiList (phiList (t :: rest)) := by
        rcases hsUu with rfl | rfl <;> rfl
      rw [hphi, hpsi, psiList_phiList (by simp) (by simpa using htD) hd_tail hor_tail]
private lemma motz2_psiList_phiList {n : ℕ} (hn : 1 ≤ n) (P : Motz2Path n) :
    psiList (phiList P.toList) = P.toList := by
  have hne : P.toList ≠ [] := fun h0 ↦ by have hl := P.length_eq; simp [h0] at hl; omega
  have hhead : P.toList.head? ≠ some .D := by
    rcases hp : P.toList with _ | ⟨s, _⟩; · simp
    rintro ⟨⟩; have h1 := isNonnegPath_iff.mp P.nonneg 1 (by simp [hp]); simp [hp] at h1
  have hor : .D ∈ P.toList ∨ ∀ x ∈ P.toList, x = .u := by
    by_cases hD : .D ∈ P.toList; · exact Or.inl hD
    refine Or.inr fun x hx ↦ ?_
    have hdown0 : downCount P.toList = 0 := (downCount_def _).trans (List.count_eq_zero.mpr hD)
    have hup0 : upCount P.toList = 0 := by
      have h := P.toMotzPath.upCount_eq_downCount; simpa [hdown0] using h
    have hxU : x ≠ .U := fun h ↦ by
      subst h; have hp := List.count_pos_iff.mpr hx; rw [← upCount_def] at hp; omega
    have hxd : x ≠ .d := fun h ↦ by
      subst h; obtain ⟨j, hjlt, hjeq⟩ := List.getElem_of_mem hx
      obtain ⟨i, -, hiD⟩ := noDenimBeforeFirstDown_iff.mp P.no_denim_before_down ⟨j, hjlt⟩ hjeq
      exact hD (hiD ▸ List.getElem_mem _)
    have hxD : x ≠ .D := fun h ↦ hD (h ▸ hx)
    cases x <;> tauto
  exact psiList_phiList hne hhead P.no_denim_before_down hor
/-- Contraction bijection $\phi : \mathrm{Motz}^2(n) \simeq \mathrm{Motz}(n - 1)$ for $1 \le n$. -/
def phiMotz2 (n : ℕ) (hn : 1 ≤ n) : Motz2Path n ≃ MotzPath (n - 1) where
  toFun P :=
    have hpsi := motz2_psiList_phiList hn P
    have hlen' : (phiList P.toList).length = n - 1 := by
      have hl := congrArg List.length hpsi; rw [length_psiList, P.length_eq] at hl; omega
    { toList := phiList P.toList, length_eq := hlen'
      nonneg := isNonnegPath_iff.mpr fun j _ ↦ by
        have hnn : ∀ m, 0 ≤ (0 : ℤ) + prefixHeight (psiList (phiList P.toList)) m := fun m ↦ by
          rw [hpsi]; simpa using P.nonneg.prefixHeight_nonneg m
        simpa using (nonneg_psiList_iff (phiList P.toList) 0).mp hnn j
      end_zero := by
        rw [prefixHeight_of_length_le hlen'.le, ← prefixHeight_length,
          ← prefixHeight_psiList_end, hpsi, prefixHeight_length,
          ← prefixHeight_of_length_le P.length_eq.le]
        exact P.end_zero }
  invFun Q :=
    have hlen' : (psiList Q.toList).length = n := by rw [length_psiList, Q.length_eq]; omega
    { toList := psiList Q.toList, length_eq := hlen'
      nonneg := isNonnegPath_iff.mpr fun j _ ↦ by
        simpa using (nonneg_psiList_iff Q.toList 0).mpr
          (fun m ↦ by simpa using Q.nonneg.prefixHeight_nonneg m) j
      end_zero := by
        rw [prefixHeight_of_length_le hlen'.le, ← prefixHeight_length, prefixHeight_psiList_end,
          prefixHeight_length, ← prefixHeight_of_length_le Q.length_eq.le]
        exact Q.end_zero
      no_denim_before_down := noDenimBeforeFirstDown_psiList Q.toList }
  left_inv P := Motz2Path.ext (motz2_psiList_phiList hn P)
  right_inv Q := MotzPath.ext (phiList_psiList Q.toList)
@[simp] theorem toList_phiMotz2 (n : ℕ) (hn : 1 ≤ n) (P : Motz2Path n) :
    (phiMotz2 n hn P).toList = phiList P.toList := by rfl
@[simp] theorem toList_symm_phiMotz2 (n : ℕ) (hn : 1 ≤ n) (Q : MotzPath (n - 1)) :
    ((phiMotz2 n hn).symm Q).toList = psiList Q.toList := by rfl
/-- The contraction $\phi$ decreases the sum of up steps and umber horizontal steps by $1$. -/
theorem upCount_add_umberCount_phiMotz2 (n : ℕ) (hn : 1 ≤ n) (P : Motz2Path n) :
    upCount (phiMotz2 n hn P).toList + umberCount (phiMotz2 n hn P).toList + 1 =
      upCount P.toList + umberCount P.toList := by
  rw [toList_phiMotz2, ← upCount_add_umberCount_psiList, motz2_psiList_phiList hn P]
/-- Contraction bijection $\phi : \mathrm{Motz}^{1,2}(n) \simeq \mathrm{Motz}^1(n - 1)$ for
$2 \le n$. -/
def phiMotz12 (n : ℕ) (hn : 2 ≤ n) : Motz12Path n ≃ Motz1Path (n - 1) where
  toFun P :=
    have hpsi := motz2_psiList_phiList (by omega) P.toMotz2Path
    let R := phiMotz2 n (by omega) P.toMotz2Path
    ⟨R.toList, R.length_eq, R.nonneg, R.end_zero, noUmberOpt_iff.mpr fun j hju ↦ by
      rw [toList_phiMotz2, Motz12Path.toList_toMotz2Path] at hju ⊢
      have huP : ∀ i : ℕ, (psiList (phiList P.toList))[i]? = some .u →
          0 < (0 : ℤ) + prefixHeight (psiList (phiList P.toList)) i := fun i hi ↦ by
        rw [Motz12Path.toList_toMotz2Path] at hpsi; rw [hpsi] at hi ⊢
        simpa using noUmberOpt_iff.mp P.no_umber_zero i hi
      simpa using noUmberAtHeight_of_psiList (phiList P.toList) 0 huP j hju⟩
  invFun Q :=
    have hor : (0 : ℤ) < 0 ∨ .D ∈ Q.toList ∨ .d ∈ Q.toList := by
      have hQlen : 1 ≤ Q.toList.length := by rw [Q.length_eq]; omega
      rcases hQ : Q.toList with _ | ⟨s, _⟩; · simp [hQ] at hQlen
      cases s with
      | D => exact Or.inr (Or.inl (by simp))
      | d => exact Or.inr (Or.inr (by simp))
      | u =>
        have h0 := noUmberAtZero_iff.mp Q.no_umber_zero ⟨0, by simp [hQ]⟩ (by simp [hQ]); simp at h0
      | U =>
        have hdown : 1 ≤ Q.toList.count .D := by
          rw [← downCount_def, ← Q.upCount_eq_downCount, hQ]; simp [upCount_cons]
        exact Or.inr (Or.inl (hQ ▸ List.count_pos_iff.mp hdown))
    let R := (phiMotz2 n (by omega)).symm Q.toMotzPath
    ⟨R.toList, R.length_eq, R.nonneg, R.end_zero, noUmberOpt_iff.mpr fun j hju ↦ by
      rw [toList_symm_phiMotz2, Motz1Path.toList_toMotzPath] at hju ⊢
      simpa using noUmberAtHeight_psiList (h := 0) le_rfl
        (fun m ↦ by simpa using Q.nonneg.prefixHeight_nonneg m)
        (fun i hi ↦ by simpa using noUmberOpt_iff.mp Q.no_umber_zero i hi) hor j hju,
      R.no_denim_before_down⟩
  left_inv P := Motz12Path.ext (by
    simp only [toList_symm_phiMotz2, Motz1Path.toList_toMotzPath, toList_phiMotz2,
      Motz12Path.toList_toMotz2Path]
    simpa using motz2_psiList_phiList (by omega) P.toMotz2Path)
  right_inv Q := Motz1Path.ext (by
    simp only [toList_phiMotz2, Motz12Path.toList_toMotz2Path, toList_symm_phiMotz2,
      Motz1Path.toList_toMotzPath, phiList_psiList])
/-- Bicolored Motzkin paths of length $n$ with no denim steps before the first down step are
enumerated by $C_n$. -/
theorem card_motz2Path (n : ℕ) : Fintype.card (Motz2Path n) = catalan n := by
  rcases n with _ | m
  · have : Unique (Motz2Path 0) :=
      { default := ⟨[], rfl, isNonnegPath_nil, by simp, noDenimBeforeFirstDown_nil⟩
        uniq := fun P ↦ Motz2Path.ext (List.eq_nil_of_length_eq_zero P.length_eq) }
    rw [Fintype.card_unique, catalan_zero]
  · rw [Fintype.card_congr (phiMotz2 (m + 1) (Nat.succ_pos m)), Nat.add_sub_cancel, card_motzPath]
/-- At length $0$, there is a unique birestricted Motzkin path (the empty path). -/
@[simp] theorem card_motz12Path_zero : Fintype.card (Motz12Path 0) = 1 := by
  have : Unique (Motz12Path 0) :=
    { default := ⟨[], rfl, isNonnegPath_nil, by simp, noUmberAtZero_nil,
        noDenimBeforeFirstDown_nil⟩
      uniq := fun P ↦ Motz12Path.ext (List.eq_nil_of_length_eq_zero P.length_eq) }
  exact Fintype.card_unique
/-- At length $1$, there are no birestricted Motzkin paths. -/
theorem isEmpty_motz12Path_one : IsEmpty (Motz12Path 1) :=
  ⟨fun P ↦ by
    rcases hp : P.toList with _ | ⟨s, _ | _⟩; · have hl := P.length_eq; simp [hp] at hl
    · cases s with
      | U | D => have hz := P.end_zero; simp [hp] at hz
      | u =>
        have hu := noUmberAtZero_iff.mp P.no_umber_zero ⟨0, by simp [hp]⟩ (by simp [hp]); simp at hu
      | d =>
        obtain ⟨i, hi, -⟩ := noDenimBeforeFirstDown_iff.mp P.no_denim_before_down
          ⟨0, by simp [hp]⟩ (by simp [hp])
        exact Nat.not_lt_zero i.1 hi
    · have hl := P.length_eq; simp [hp] at hl⟩
@[simp] theorem card_motz12Path_one : Fintype.card (Motz12Path 1) = 0 := by
  have := isEmpty_motz12Path_one; exact Fintype.card_eq_zero
/-- Birestricted bicolored Motzkin paths of length $n \ge 2$ are enumerated by $C_{n-1}$. -/
theorem card_motz12Path (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (Motz12Path n) = catalan (n - 1) := by
  rw [Fintype.card_congr (phiMotz12 n hn), card_motz1Path]
/-- Cast a birestricted Motzkin path along an equality of lengths. -/
def Motz12Path.castLen {m n : ℕ} (h : m = n) (P : Motz12Path m) : Motz12Path n :=
  ⟨P.toList, h ▸ P.length_eq, P.nonneg, by subst h; exact P.end_zero, P.no_umber_zero,
    P.no_denim_before_down⟩
@[simp] theorem Motz12Path.toList_castLen {m n : ℕ} (h : m = n) (P : Motz12Path m) :
    (P.castLen h).toList = P.toList := by rfl
private lemma motz12_two_mul_up_add_horiz {n : ℕ} (P : Motz12Path n) :
    2 * upCount P.toList + horizCount P.toList = n := by
  have h1 := P.upCount_eq_downCount
  have h2 := upCount_add_downCount_add_horizCount P.toList
  rw [P.length_eq] at h2; omega
/-- Bijection assembling `betaEquiv` across all $(b, k)$ with $2b + k = n$ between the disjoint
union $\bigsqcup_{2b + k = n} \mathrm{SYT}^{+k}(2 \times b)$ and `Motz12Path n`. -/
noncomputable def twoRowRectSigmaEquivMotz12 (n : ℕ) :
    (Σ p : TwoRowRectUnrestrictedIndex n, SetValuedSYT (twoRowRect p.b) p.k) ≃
      Motz12Path n where
  toFun X := (betaEquiv X.1.b X.1.k X.2).1.castLen X.1.two_mul_add
  invFun P :=
    ⟨⟨upCount P.toList, horizCount P.toList, motz12_two_mul_up_add_horiz P⟩,
      (betaEquiv (upCount P.toList) (horizCount P.toList)).symm
        ⟨P.castLen (motz12_two_mul_up_add_horiz P).symm, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨b, k, hbk⟩, S⟩; let P : Motz12Path n := (betaEquiv b k S).1.castLen hbk
    have hgen : ∀ (b' k' : ℕ) (hbk' : 2 * b' + k' = n) (hb' : b' = b) (hk' : k' = k)
        (hkP : horizCount (P.castLen hbk'.symm).toList = k'),
        (⟨⟨b', k', hbk'⟩, (betaEquiv b' k').symm ⟨P.castLen hbk'.symm, hkP⟩⟩ :
          Σ p : TwoRowRectUnrestrictedIndex n, SetValuedSYT (twoRowRect p.b) p.k) =
        ⟨⟨b, k, hbk⟩, S⟩ := by
      intro b' k' hbk' hb' hk' hkP; subst b'; subst k'
      cases Subsingleton.elim hbk' hbk; congr 1
      have hQ : (⟨P.castLen hbk.symm, hkP⟩ : {Q : Motz12Path (2 * b + k) // horizCount Q.1 = k}) =
          betaEquiv b k S := Subtype.ext (Motz12Path.ext rfl)
      rw [hQ, Equiv.symm_apply_apply]
    exact hgen (upCount P.toList) (horizCount P.toList) _ (upCount_betaEquiv b k S)
      (horizCount_betaEquiv b k S) rfl
  right_inv P := Motz12Path.ext (by
    let b := upCount P.toList; let k := horizCount P.toList
    let Q : {Q : Motz12Path (2 * b + k) // horizCount Q.1 = k} :=
      ⟨P.castLen (motz12_two_mul_up_add_horiz P).symm, rfl⟩
    change ((betaEquiv b k ((betaEquiv b k).symm Q)).1.castLen _).toList = P.toList
    rw [Motz12Path.toList_castLen, (betaEquiv b k).apply_symm_apply]; rfl)
/-- For all $n \ge 2$, the total number of rectangular two-row set-valued standard Young tableaux
$\bigsqcup_{2b + k = n} \mathrm{SYT}^{+k}(2 \times b)$ equals $C_{n-1}$. -/
theorem card_sigma_twoRowRect_eq_catalan (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card
      (Σ p : TwoRowRectUnrestrictedIndex n, SetValuedSYT (twoRowRect p.b) p.k) =
      catalan (n - 1) := by
  rw [Fintype.card_congr (twoRowRectSigmaEquivMotz12 n), card_motz12Path n hn]

end Papers.arxiv_2410_04860
