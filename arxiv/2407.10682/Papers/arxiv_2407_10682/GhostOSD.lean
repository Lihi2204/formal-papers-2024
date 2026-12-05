module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohei Oshida, "Ghost-OSD Method on
   Numerical Max-Plus Algebra", arXiv:2407.10682, https://arxiv.org/abs/2407.10682. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2407_10682.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# The Ghost-OSD Method on Numerical Max-Plus Algebra

This module formalizes the main theorems and supporting lemmas of the Ghost-OSD algorithm for
computing max-plus matrix powers `X(k) = A ^ (k + 1)` of an honest matrix `A` of odd order
`2 * m + 1` (`m ≥ 2`), together with the tropical binomial decomposition for `(B + A) ^ n`.

## Main declarations

* `vecSupportCount_honestColVec`, `lemma_hwc`: column support of `honestColVec` and `matSupport A`
* `lemma_helpCal`, `lemma_helpCal_eq`: two-term matrix-multiplication recurrence for `ghostPower`
* `pow_diag_eq_zero_of_le`, `lemma_cpNo`: vanishing of diagonal powers and absence of short closed
  walks for lengths `1 ≤ q ≤ m`
* `pow_zero_row_ne_zero_iff`, `corollary_cpNoCoro_part1`, `corollary_cpNoCoro_part2`: zero-row
  support characterization and cardinality `k + 2` for `1 ≤ k ≤ m - 1`
* `proposition_nhrr_sSup`, `proposition_nhrr_entry`, `proposition_nhrr_no_shortcut`: maximum
  closed-walk weight `cycleWeight A` of length `2 * m + 1` and rigidity of `+1` steps
* `InGhostBand`, `inGhostBand_iff_cyclicArc`, `theorem_main_part1`, `theorem_main_part2`,
  `theorem_main_part3`, `theorem_main_part4`, `HasApexProperty`, `theorem_main_part5_apex`,
  `theorem_main_part5_nonApex`: the five regimes of the Ghost-OSD recurrence
* `lemma_kakan`, `theorem_main_binomial`: commutation with scalar-diagonal matrices and tropical
  binomial expansion

## Source correspondence

* Section 1:
  `InGhostBand`, `theorem_main_part1`–`theorem_main_part5_nonApex`, `theorem_main_binomial`.
* Section 2:
  `lemma_hwc`, `lemma_helpCal`, `lemma_cpNo`, `corollary_cpNoCoro_part1`,
  `corollary_cpNoCoro_part2`, `proposition_nhrr_sSup`, `proposition_nhrr_entry`,
  `proposition_nhrr_no_shortcut`, `lemma_kakan`.

## Formalization Notes

* In `\label{HelpCal}` and `\label{Main}`, the compiled source
  transposes `[X(k-1)]_{i,j+1}` as `[X(k-1)]_{i+1,i}` / `[X(k-1)]_{j+1,j}` and writes `[u_1]`
  in place of `[u_j]`. We formalize the true matrix-multiplication recurrence.
* In `\label{Main}` part 1, the compiled source wraps indices exceeding `2 * m + 1` via
  `2 * m + 1 - x` instead of `x - (2 * m + 1)`. We formalize the modular cyclic band condition
  `InGhostBand` and its wrapped cyclic-arc equivalence `inGhostBand_iff_cyclicArc`.
-/

@[expose] public section

open Finset TauCeti

namespace Papers.arxiv_2407_10682

private theorem vecSupportCount_eq {n : ℕ} (v : Fin n → MaxPlus) :
    vecSupportCount v = by classical exact (Finset.univ.filter fun j ↦ v j ≠ 0).card :=
  rfl

private theorem cycleWeight_eq {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) :
    cycleWeight A = ∑ j : Fin (2 * m + 1), maxPlusToReal (A (j + 1) j) :=
  rfl

private theorem cycleWeightMaxPlus_eq {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) :
    cycleWeightMaxPlus A = maxPlusOfReal (cycleWeight A) :=
  rfl

private theorem maxPlusOfReal_zero : maxPlusOfReal 0 = 1 :=
  rfl

private theorem seqEndpoint_eq {m k : ℕ} (s : Fin (2 * m + 1)) (f : Fin k → Bool) :
    seqEndpoint s f =
      s + ⟨(k + (Finset.univ.filter fun t ↦ f t = true).card) % (2 * m + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩ :=
  rfl

private theorem seqRealWeight_eq {m k : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    (s : Fin (2 * m + 1)) (f : Fin k → Bool) :
    seqRealWeight A s f =
      ∑ t : Fin k,
        let u := seqEndpoint s (prefixBoolSeq f t.val (Nat.le_of_lt t.isLt))
        if f t then maxPlusToReal (A (u + 2) u) else maxPlusToReal (A (u + 1) u) :=
  rfl

private theorem prefixBoolSeq_apply {k : ℕ} (f : Fin k → Bool) (n : ℕ) (hn : n ≤ k)
    (j : Fin n) :
    prefixBoolSeq f n hn j = f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩ :=
  rfl

/-! ### Column support and two-term multiplication recurrence -/

/-- When `m ≥ 2` and `a, b ≠ 0`, the two-entry column vector `honestColVec m i a b` has support
count `2`. -/
theorem vecSupportCount_honestColVec {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m + 1))
    {a b : MaxPlus} (ha : a ≠ 0) (hb : b ≠ 0) :
    vecSupportCount (honestColVec m i a b) = 2 := by
  classical
  rw [vecSupportCount_eq]
  have hset :
      (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ honestColVec m i a b j ≠ 0) =
        {i + 1, i + 2} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hj
      by_cases h1 : j = i + 1
      · exact Or.inl h1
      · by_cases h2 : j = i + 2
        · exact Or.inr h2
        · exact False.elim (hj (honestColVec_eq_zero a b h1 h2))
    · rintro (rfl | rfl)
      · rw [honestColVec_add_one]
        exact ha
      · rw [honestColVec_add_two hm]
        exact hb
  rw [hset, Finset.card_pair (fin_add_one_ne_add_two hm i)]

/-- Every honest matrix `A` of order `2 * m + 1` (`m ≥ 2`) has matrix support `matSupport A = 2`. -/
theorem lemma_hwc {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A) :
    matSupport A = 2 := by
  rw [matSupport_def]
  have hcol : ∀ j : Fin (2 * m + 1), vecSupportCount (fun i ↦ A i j) = 2 := by
    intro j
    have hfun : (fun i ↦ A i j) = honestColVec m j (A (j + 1) j) (A (j + 2) j) :=
      funext fun i ↦ col_eq_honestColVec hA j i
    obtain ⟨r₁, _, hr₁⟩ := hA.1 j
    obtain ⟨r₂, _, hr₂⟩ := hA.2.1 j
    rw [hfun]
    exact vecSupportCount_honestColVec hm j
      (hr₁ ▸ maxPlusOfReal_ne_zero r₁) (hr₂ ▸ maxPlusOfReal_ne_zero r₂)
  have hne : (Finset.univ : Finset (Fin (2 * m + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  simp_rw [hcol]
  exact Finset.sup_const hne 2

/-- Two-term max-plus matrix-multiplication recurrence for `ghostPower A k` (`k ≥ 1`) of an
honest matrix `A`. -/
theorem lemma_helpCal {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (k : ℕ) (hk : 1 ≤ k) (i j : Fin (2 * m + 1)) :
    ghostPower A k i j =
      ghostPower A (k - 1) i (j + 1) * A (j + 1) j +
        ghostPower A (k - 1) i (j + 2) * A (j + 2) j := by
  rw [ghostPower_def, ghostPower_def]
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hk', pow_succ, Matrix.mul_apply]
  have hsum :
      (∑ l : Fin (2 * m + 1), (A ^ k) i l * A l j) =
        ∑ l : Fin (2 * m + 1),
          ((if l = j + 1 then (A ^ k) i (j + 1) * A (j + 1) j else 0) +
           (if l = j + 2 then (A ^ k) i (j + 2) * A (j + 2) j else 0)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h1 : l = j + 1
    · subst h1
      have hne : j + 1 ≠ j + 2 := fin_add_one_ne_add_two hm j
      simp [hne]
    · by_cases h2 : l = j + 2
      · subst h2
        simp [h1]
      · simp [h1, h2, hA.2.2 l j h1 h2]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- Simplified two-term recurrence for `ghostPower A k` when the two subdiagonal entries in
column `j` coincide (`A (j + 1) j = A (j + 2) j`). -/
theorem lemma_helpCal_eq {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (k : ℕ) (hk : 1 ≤ k) (i j : Fin (2 * m + 1)) (heq : A (j + 1) j = A (j + 2) j) :
    ghostPower A k i j =
      (ghostPower A (k - 1) i (j + 1) + ghostPower A (k - 1) i (j + 2)) * A (j + 1) j := by
  rw [lemma_helpCal hm hA k hk i j, heq, ← add_mul]

/-! ### Vanishing of short diagonal powers and zero-row support -/

/-- For an honest matrix `A` of order `2 * m + 1` (`m ≥ 2`), all diagonal entries of `A ^ q`
equal `0` (`-∞`) for `1 ≤ q ≤ m`. -/
theorem pow_diag_eq_zero_of_le {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    {q : ℕ} (hq1 : 1 ≤ q) (hqm : q ≤ m) (i : Fin (2 * m + 1)) :
    (A ^ q) i i = 0 := by
  by_contra hne
  obtain ⟨c, hc, heq⟩ := (pow_entry_ne_zero_iff_exists_count hm hA q i i).mp hne
  have hzero : (⟨(q + c) % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (2 * m + 1)) = 0 :=
    add_left_cancel (heq.symm.trans (add_zero i).symm)
  have hval : (q + c) % (2 * m + 1) = 0 := congrArg Fin.val hzero
  have hlt : q + c < 2 * m + 1 := by omega
  rw [Nat.mod_eq_of_lt hlt] at hval
  omega

/-- The digraph `honestDigraph m` (`m ≥ 2`) has no closed directed walks of length `q` for
`1 ≤ q ≤ m`. -/
theorem lemma_cpNo {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m + 1))
    {q : ℕ} (hq1 : 1 ≤ q) (hqm : q ≤ m) :
    IsEmpty { p : ArrowWalk (honestDigraph m).AdjHom i i // ArrowWalk.length p = q } := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
  obtain ⟨A, hA⟩ := exists_isHonestMatrix m hm
  have hne : (A ^ q) i i ≠ 0 := (pow_entry_ne_zero_iff_exists_walk hm hA q i i).mpr ⟨p, hp⟩
  exact hne (pow_diag_eq_zero_of_le hm hA hq1 hqm i)

/-- The cardinality of closed directed walks of length `q` in `honestDigraph m` (`m ≥ 2`) is `0`
for `1 ≤ q ≤ m`. -/
theorem card_closedWalk_eq_zero {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m + 1))
    {q : ℕ} (hq1 : 1 ≤ q) (hqm : q ≤ m) :
    Nat.card { p : ArrowWalk (honestDigraph m).AdjHom i i // ArrowWalk.length p = q } = 0 := by
  have : IsEmpty { p : ArrowWalk (honestDigraph m).AdjHom i i // ArrowWalk.length p = q } :=
    lemma_cpNo hm i hq1 hqm
  exact Nat.card_of_isEmpty

/-- Characterization of finite entries in the first row (`0`-based row `0`) of `A ^ (k + 1)`
for `1 ≤ k ≤ m - 1`. -/
theorem pow_zero_row_ne_zero_iff {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) (j : Fin (2 * m + 1)) :
    (A ^ (k + 1)) 0 j ≠ 0 ↔
      bandLower m k ≤ (j.val : ℤ) ∧ (j.val : ℤ) ≤ bandUpper m k - 2 := by
  rw [pow_entry_ne_zero_iff_exists_count hm hA (k + 1) 0 j, bandLower_def, bandUpper_def]
  constructor
  · rintro ⟨c, hc, heq⟩
    have hval : (0 : ℕ) = (j.val + (k + 1 + c) % (2 * m + 1)) % (2 * m + 1) :=
      congrArg Fin.val heq
    have hlt_kc : k + 1 + c < 2 * m + 1 := by omega
    rw [Nat.mod_eq_of_lt hlt_kc] at hval
    have hj_lt : j.val < 2 * m + 1 := j.isLt
    have hsum_pos : 0 < j.val + (k + 1 + c) := by omega
    have hsum_lt : j.val + (k + 1 + c) < 2 * (2 * m + 1) := by omega
    have hdiv : 2 * m + 1 ∣ j.val + (k + 1 + c) := Nat.dvd_of_mod_eq_zero hval.symm
    have hsum_eq : j.val + (k + 1 + c) = 2 * m + 1 := by
      obtain ⟨q, hq⟩ := hdiv
      rcases q with _ | _ | q
      · omega
      · omega
      · have hge : 2 * (2 * m + 1) ≤ j.val + (k + 1 + c) := by
          rw [hq, Nat.mul_comm 2]
          exact Nat.mul_le_mul_left (2 * m + 1) (by omega)
        omega
    omega
  · rintro ⟨hlo, hhi⟩
    have hj_lt : j.val < 2 * m + 1 := j.isLt
    refine ⟨(2 * (m : ℤ) - k - j.val).toNat, by omega, ?_⟩
    have hlt_kc : k + 1 + (2 * (m : ℤ) - k - j.val).toNat < 2 * m + 1 := by omega
    ext
    simp only [Fin.val_zero, Fin.val_add]
    rw [Nat.mod_eq_of_lt hlt_kc]
    have hsum : j.val + (k + 1 + (2 * (m : ℤ) - k - j.val).toNat) = 2 * m + 1 := by omega
    rw [hsum, Nat.mod_self]

/-- One-based index formulation of `pow_zero_row_ne_zero_iff` matching `bandLower m k + 1` and
`bandUpper m k - 1`. -/
theorem pow_zero_row_ne_zero_iff_oneBased {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) (j : Fin (2 * m + 1)) :
    (A ^ (k + 1)) 0 j ≠ 0 ↔
      bandLower m k + 1 ≤ (j.val : ℤ) + 1 ∧ (j.val : ℤ) + 1 ≤ bandUpper m k - 1 := by
  rw [pow_zero_row_ne_zero_iff hm hA hk1 hkm j]
  omega

/-- The boundary entries `(bandLower m k - 1)` and `(bandUpper m k - 1)` in row `0` of
`A ^ (k + 1)` vanish for `1 ≤ k ≤ m - 1`. -/
theorem corollary_cpNoCoro_part1 {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    (A ^ (k + 1)) 0 ⟨(bandLower m k - 1).toNat, by rw [bandLower_def]; omega⟩ = 0 ∧
      (A ^ (k + 1)) 0 ⟨(bandUpper m k - 1).toNat, by rw [bandUpper_def]; omega⟩ = 0 := by
  constructor
  · by_contra hne
    have hband := ((pow_zero_row_ne_zero_iff hm hA hk1 hkm _).mp hne).1
    dsimp only at hband
    rw [bandLower_def] at hband
    omega
  · by_contra hne
    have hband := ((pow_zero_row_ne_zero_iff hm hA hk1 hkm _).mp hne).2
    dsimp only at hband
    rw [bandUpper_def] at hband
    omega

/-- For `1 ≤ k ≤ m - 1`, row `0` of `A ^ (k + 1)` contains exactly `k + 2` finite entries. -/
theorem corollary_cpNoCoro_part2 {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ (A ^ (k + 1)) 0 j ≠ 0).card = k + 2 := by
  have hfilt :
      (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ (A ^ (k + 1)) 0 j ≠ 0) =
        (Finset.Ico (2 * m - 2 * k - 1) (2 * m - k + 1)).attachFin
          (fun n hn ↦ by rw [Finset.mem_Ico] at hn; omega) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
      Finset.mem_Ico]
    rw [pow_zero_row_ne_zero_iff hm hA hk1 hkm j, bandLower_def, bandUpper_def]
    omega
  rw [hfilt, Finset.card_attachFin, Nat.card_Ico]
  omega

/-! ### Shortcut relation and maximum closed-walk weight -/

private theorem finset_sum_le_of_forall_le {ι : Type*} (s : Finset ι)
    (f : ι → MaxPlus) (b : MaxPlus) (hb : ∀ x ∈ s, f x ≤ b) :
    ∑ x ∈ s, f x ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact bot_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact max_le (hb a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hb x (Finset.mem_insert_of_mem hx))

/-- Executing `2 * m + 1` consecutive `+1` steps from vertex `i` returns to `i`. -/
@[simp]
theorem seqEndpoint_all_false {m : ℕ} (i : Fin (2 * m + 1)) :
    seqEndpoint i (fun _ : Fin (2 * m + 1) ↦ false) = i := by
  rw [seqEndpoint_eq]
  ext
  simp

private theorem seqEndpoint_prefix_all_false {m : ℕ} (i : Fin (2 * m + 1))
    (t : Fin (2 * m + 1)) :
    seqEndpoint i (prefixBoolSeq (fun _ : Fin (2 * m + 1) ↦ false) t.val
      (Nat.le_of_lt t.isLt)) = i + t := by
  rw [seqEndpoint_eq]
  have hcard :
      (Finset.univ.filter fun j : Fin t.val ↦
        prefixBoolSeq (fun _ : Fin (2 * m + 1) ↦ false) t.val (Nat.le_of_lt t.isLt) j =
          true).card = 0 := by
    simp [prefixBoolSeq_apply]
  ext
  simp [hcard, Nat.mod_eq_of_lt t.isLt]

private theorem seqRealWeight_all_false {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) (i : Fin (2 * m + 1)) :
    seqRealWeight A i (fun _ : Fin (2 * m + 1) ↦ false) = cycleWeight A := by
  rw [seqRealWeight_eq, cycleWeight_eq]
  have hcongr :
      (∑ t : Fin (2 * m + 1),
        let u := seqEndpoint i (prefixBoolSeq (fun _ : Fin (2 * m + 1) ↦ false) t.val
          (Nat.le_of_lt t.isLt))
        if (fun _ : Fin (2 * m + 1) ↦ false) t then
          maxPlusToReal (A (u + 2) u)
        else
          maxPlusToReal (A (u + 1) u)) =
        ∑ t : Fin (2 * m + 1), maxPlusToReal (A ((i + t) + 1) (i + t)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only
    rw [seqEndpoint_prefix_all_false]
    rfl
  rw [hcongr]
  exact Fintype.sum_equiv (Equiv.addLeft i)
    (fun t : Fin (2 * m + 1) ↦ maxPlusToReal (A ((i + t) + 1) (i + t)))
    (fun u : Fin (2 * m + 1) ↦ maxPlusToReal (A (u + 1) u))
    (fun _ ↦ rfl)

private theorem closed_seq_true_count_cases {m k : ℕ} (hk : k = 2 * m + 1)
    (i : Fin (2 * m + 1)) (f : Fin k → Bool) (hclosed : seqEndpoint i f = i) :
    (Finset.univ.filter fun t : Fin k ↦ f t = true).card = 0 ∨
      (Finset.univ.filter fun t : Fin k ↦ f t = true).card = k := by
  subst hk
  set c := (Finset.univ.filter fun t : Fin (2 * m + 1) ↦ f t = true).card
  have hc_le : c ≤ 2 * m + 1 :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  rw [seqEndpoint_eq] at hclosed
  have hzero :
      (⟨(2 * m + 1 + c) % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
        Fin (2 * m + 1)) = 0 :=
    add_left_cancel (hclosed.trans (add_zero i).symm)
  have hmod : (2 * m + 1 + c) % (2 * m + 1) = 0 := congrArg Fin.val hzero
  rw [Nat.add_mod_left] at hmod
  by_cases hlt : c < 2 * m + 1
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    exact Or.inl hmod
  · exact Or.inr (by omega)

private theorem seqRealWeight_closed_le_and_eq {m k : ℕ} (hk : k = 2 * m + 1)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (i : Fin (2 * m + 1)) (f : Fin k → Bool) (hclosed : seqEndpoint i f = i) :
    seqRealWeight A i f ≤ cycleWeight A ∧
      (seqRealWeight A i f = cycleWeight A → ∀ t : Fin k, f t = false) := by
  subst hk
  rcases closed_seq_true_count_cases rfl i f hclosed with h0 | hall
  · have hfalse : ∀ t : Fin (2 * m + 1), f t = false := by
      intro t
      by_contra ht
      have hmem : t ∈ Finset.univ.filter fun s : Fin (2 * m + 1) ↦ f s = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ t, Bool.eq_true_of_not_eq_false ht⟩
      have hpos : 0 < (Finset.univ.filter fun s : Fin (2 * m + 1) ↦ f s = true).card :=
        Finset.card_pos.mpr ⟨t, hmem⟩
      omega
    have hfun : f = fun _ : Fin (2 * m + 1) ↦ false := funext hfalse
    have hwt : seqRealWeight A i f = cycleWeight A := by
      rw [hfun, seqRealWeight_all_false]
    exact ⟨le_of_eq hwt, fun _ ↦ hfalse⟩
  · have htrue : ∀ t : Fin (2 * m + 1), f t = true := by
      intro t
      have hcard :
          (Finset.univ.filter fun s : Fin (2 * m + 1) ↦ f s = true).card =
            (Finset.univ : Finset (Fin (2 * m + 1))).card := by
        simpa using hall
      have heq :
          (Finset.univ.filter fun s : Fin (2 * m + 1) ↦ f s = true) = Finset.univ :=
        Finset.eq_univ_of_card _ hcard
      have hmem : t ∈ Finset.univ.filter fun s : Fin (2 * m + 1) ↦ f s = true := by
        rw [heq]
        exact Finset.mem_univ t
      exact (Finset.mem_filter.mp hmem).2
    have hneg : seqRealWeight A i f < 0 := by
      rw [seqRealWeight_eq]
      refine Finset.sum_neg (fun t _ ↦ ?_) Finset.univ_nonempty
      dsimp only
      rw [htrue t]
      simp only [↓reduceIte]
      set u := seqEndpoint i (prefixBoolSeq f t.val (Nat.le_of_lt t.isLt))
      obtain ⟨r, hr_neg, hr_eq⟩ := hA.2.1 u
      rw [hr_eq, maxPlusToReal_ofReal]
      exact hr_neg
    have hpos : 0 < cycleWeight A := cycleWeight_pos hA
    exact ⟨le_of_lt (lt_trans hneg hpos), fun heq ↦ False.elim (ne_of_lt (lt_trans hneg hpos) heq)⟩

/-- Every closed directed walk in `honestDigraph m` of length `2 * m + 1` has real weight at
most `cycleWeight A`. -/
theorem walkRealWeight_closed_le {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (i : Fin (2 * m + 1)) (p : ArrowWalk (honestDigraph m).AdjHom i i)
    (hlen : ArrowWalk.length p = 2 * m + 1) :
    walkRealWeight A p ≤ cycleWeight A := by
  rw [walkRealWeight_eq_seqRealWeight hm hA p]
  exact (seqRealWeight_closed_le_and_eq hlen hA i (walkToBoolSeq p)
    (seqEndpoint_walkToBoolSeq hm p)).1

/-- The canonical `+1`-step closed walk `boolSeqToWalk i (fun _ ↦ false)` of length `2 * m + 1`
attains `walkRealWeight A p = cycleWeight A`. -/
theorem walkRealWeight_boolSeqToWalk_all_false {m : ℕ}
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (i : Fin (2 * m + 1)) :
    walkRealWeight A
      (castWalkTarget (seqEndpoint_all_false i)
        (boolSeqToWalk i (fun _ : Fin (2 * m + 1) ↦ false))) = cycleWeight A := by
  let p₀ : ArrowWalk (honestDigraph m).AdjHom i i :=
    castWalkTarget (seqEndpoint_all_false i)
      (boolSeqToWalk i (fun _ : Fin (2 * m + 1) ↦ false))
  have hwt_trop : walkTropicalWeight A p₀ = maxPlusOfReal (cycleWeight A) := by
    simp only [p₀, walkTropicalWeight_castWalkTarget, walkTropicalWeight_boolSeqToWalk]
    rw [seqTropicalWeight_eq_ofReal hA, seqRealWeight_all_false]
  rw [walkTropicalWeight_eq_ofReal hA p₀] at hwt_trop
  exact maxPlusOfReal_inj.mp hwt_trop

/-- The supremum of real weights over all closed directed walks of length `2 * m + 1` from `i`
to `i` in `honestDigraph m` equals `cycleWeight A`. -/
theorem proposition_nhrr_sSup {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (i : Fin (2 * m + 1)) :
    sSup { walkRealWeight A p |
      (p : ArrowWalk (honestDigraph m).AdjHom i i) (_ : ArrowWalk.length p = 2 * m + 1) } =
      cycleWeight A := by
  let S : Set ℝ := { walkRealWeight A p |
    (p : ArrowWalk (honestDigraph m).AdjHom i i) (_ : ArrowWalk.length p = 2 * m + 1) }
  let p₀ : ArrowWalk (honestDigraph m).AdjHom i i :=
    castWalkTarget (seqEndpoint_all_false i)
      (boolSeqToWalk i (fun _ : Fin (2 * m + 1) ↦ false))
  have hp₀_len : ArrowWalk.length p₀ = 2 * m + 1 := by
    simp [p₀, boolSeqToWalk_length]
  have hp₀_wt : walkRealWeight A p₀ = cycleWeight A :=
    walkRealWeight_boolSeqToWalk_all_false hA i
  have hmem : cycleWeight A ∈ S := ⟨p₀, hp₀_len, hp₀_wt⟩
  have hnonempty : S.Nonempty := ⟨cycleWeight A, hmem⟩
  have hbdd : BddAbove S := by
    refine ⟨cycleWeight A, ?_⟩
    rintro x ⟨p, hp, hx⟩
    rw [← hx]
    exact walkRealWeight_closed_le hm hA i p hp
  exact le_antisymm
    (csSup_le hnonempty fun x ⟨p, hp, hx⟩ ↦ hx ▸ walkRealWeight_closed_le hm hA i p hp)
    (le_csSup hbdd hmem)

/-- Every diagonal entry `(A ^ (2 * m + 1)) i i` of an honest matrix `A` (`m ≥ 2`) equals
`cycleWeightMaxPlus A`. -/
theorem proposition_nhrr_entry {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (i : Fin (2 * m + 1)) :
    (A ^ (2 * m + 1)) i i = cycleWeightMaxPlus A := by
  rw [pow_entry_eq_sum_seq hm hA (2 * m + 1) i i, cycleWeightMaxPlus_eq]
  set S := (Finset.univ : Finset (Fin (2 * m + 1) → Bool)).filter (fun f ↦ seqEndpoint i f = i)
  have hle : ∑ f ∈ S, seqTropicalWeight A i f ≤ maxPlusOfReal (cycleWeight A) := by
    refine finset_sum_le_of_forall_le S (seqTropicalWeight A i) (maxPlusOfReal (cycleWeight A))
      fun f hf ↦ ?_
    rw [seqTropicalWeight_eq_ofReal hA i f, maxPlusOfReal_le_iff]
    exact (seqRealWeight_closed_le_and_eq rfl hA i f (Finset.mem_filter.mp hf).2).1
  have hge : maxPlusOfReal (cycleWeight A) ≤ ∑ f ∈ S, seqTropicalWeight A i f := by
    let f₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    have hf₀_mem : f₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ f₀, seqEndpoint_all_false i⟩
    have hf₀_wt : seqTropicalWeight A i f₀ = maxPlusOfReal (cycleWeight A) := by
      rw [seqTropicalWeight_eq_ofReal hA i f₀, seqRealWeight_all_false]
    rw [← hf₀_wt, ← Finset.add_sum_erase S (seqTropicalWeight A i) hf₀_mem]
    exact le_add_of_nonneg_right bot_le
  exact le_antisymm hle hge

private theorem arrows_add_one_of_walkToBoolSeq_false {m : ℕ} :
    ∀ {s t : Fin (2 * m + 1)} (p : ArrowWalk (honestDigraph m).AdjHom s t),
      (∀ idx : Fin (ArrowWalk.length p), walkToBoolSeq p idx = false) →
      ∀ a ∈ p.arrows, a.2.1 = a.1 + 1 := by
  intro s t p
  induction p using Quiver.Path.rec with
  | nil =>
    intro _ a ha
    simp at ha
  | @cons u v p₀ e ih =>
    intro hfalse a ha
    have hlast : walkToBoolSeq (ArrowWalk.cons p₀ e) (Fin.last (ArrowWalk.length p₀)) = false :=
      hfalse (Fin.last (ArrowWalk.length p₀))
    change Fin.snoc (α := fun _ ↦ Bool) (walkToBoolSeq p₀) (decide (v = u + 2))
      (Fin.last (ArrowWalk.length p₀)) = false at hlast
    rw [Fin.snoc_last (α := fun _ ↦ Bool)] at hlast
    have huv : v = u + 1 := by
      rcases e.down with h1 | h2
      · exact h1
      · simp [h2] at hlast
    have hfalse₀ : ∀ idx : Fin (ArrowWalk.length p₀), walkToBoolSeq p₀ idx = false := by
      intro idx
      have hidx := hfalse idx.castSucc
      change Fin.snoc (α := fun _ ↦ Bool) (walkToBoolSeq p₀) (decide (v = u + 2))
        idx.castSucc = false at hidx
      rw [Fin.snoc_castSucc (α := fun _ ↦ Bool)] at hidx
      exact hidx
    change a ∈ (ArrowWalk.cons p₀ e).arrows at ha
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha₀ | rfl
    · exact ih hfalse₀ a ha₀
    · exact huv

/-- Any closed directed walk `p` of length `2 * m + 1` attaining
`walkRealWeight A p = cycleWeight A` uses only `+1` steps (`walkToBoolSeq p t = false` for all
`t`, and `a.2.1 = a.1 + 1` for all arrows `a ∈ p.arrows`). -/
theorem proposition_nhrr_no_shortcut {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (i : Fin (2 * m + 1)) (p : ArrowWalk (honestDigraph m).AdjHom i i)
    (hlen : ArrowWalk.length p = 2 * m + 1) (hmax : walkRealWeight A p = cycleWeight A) :
    (∀ t : Fin (ArrowWalk.length p), walkToBoolSeq p t = false) ∧
      (∀ a ∈ p.arrows, a.2.1 = a.1 + 1) := by
  have hfalse : ∀ t : Fin (ArrowWalk.length p), walkToBoolSeq p t = false := by
    rw [walkRealWeight_eq_seqRealWeight hm hA p] at hmax
    exact (seqRealWeight_closed_le_and_eq hlen hA i (walkToBoolSeq p)
      (seqEndpoint_walkToBoolSeq hm p)).2 hmax
  exact ⟨hfalse, arrows_add_one_of_walkToBoolSeq_false p hfalse⟩

/-! ### Five regimes of the Ghost-OSD recurrence -/

/-- Modular cyclic band predicate characterizing the finite (`≠ 0`) entries of
`ghostPower A k = A ^ (k + 1)` in the initial growth regime `1 ≤ k ≤ m - 1`. -/
def InGhostBand (m k : ℕ) (i j : Fin (2 * m + 1)) : Prop :=
  ∃ d : ℤ, bandLower m k ≤ d ∧ d ≤ bandUpper m k - 2 ∧
    ((j.val : ℤ) - i.val) ≡ d [ZMOD (2 * m + 1)]

/-- Classical decidability instance for `InGhostBand`. -/
noncomputable instance instDecidableInGhostBand (m k : ℕ) (i j : Fin (2 * m + 1)) :
    Decidable (InGhostBand m k i j) :=
  Classical.propDecidable _

/-- Definitional unfolding of `InGhostBand`. -/
theorem inGhostBand_def (m k : ℕ) (i j : Fin (2 * m + 1)) :
    InGhostBand m k i j ↔
      ∃ d : ℤ, bandLower m k ≤ d ∧ d ≤ bandUpper m k - 2 ∧
        ((j.val : ℤ) - i.val) ≡ d [ZMOD (2 * m + 1)] :=
  Iff.rfl

private theorem int_modEq_range_iff {N j1 lo_raw hi_raw : ℤ} (hN : 0 < N)
    (hj1 : 1 ≤ j1 ∧ j1 ≤ N) (hlo : 1 ≤ lo_raw ∧ lo_raw < 2 * N)
    (hhi : 1 ≤ hi_raw ∧ hi_raw < 2 * N) (hlen : lo_raw ≤ hi_raw ∧ hi_raw - lo_raw < N) :
    (∃ x : ℤ, lo_raw ≤ x ∧ x ≤ hi_raw ∧ (j1 - x) ≡ 0 [ZMOD N]) ↔
      let lo := if lo_raw ≤ N then lo_raw else lo_raw - N
      let hi := if hi_raw ≤ N then hi_raw else hi_raw - N
      if lo ≤ hi then lo ≤ j1 ∧ j1 ≤ hi else lo ≤ j1 ∨ j1 ≤ hi := by
  constructor
  · rintro ⟨x, hxlo, hxhi, hmod⟩
    obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp hmod
    have hlo_diff : -(2 * N) < j1 - x := by omega
    have hhi_diff : j1 - x < N := by omega
    have hq_lo : -1 ≤ q := by
      by_contra hlt
      have hmul : N * q ≤ N * (-2) := Int.mul_le_mul_of_nonneg_left (by omega) (le_of_lt hN)
      have hmul2 : N * (-2) = -(2 * N) := by ring
      omega
    have hq_hi : q ≤ 0 := by
      by_contra hgt
      have hmul : N * 1 ≤ N * q := Int.mul_le_mul_of_nonneg_left (by omega) (le_of_lt hN)
      have hmul1 : N * 1 = N := by ring
      omega
    have hq_cases : q = 0 ∨ q = -1 := by omega
    rcases hq_cases with rfl | rfl
    · have hjx : j1 = x := by linarith
      subst hjx
      dsimp only
      split_ifs <;> omega
    · have hjx : x = j1 + N := by linarith
      subst hjx
      dsimp only
      split_ifs <;> omega
  · by_cases h1 : lo_raw ≤ N <;> by_cases h2 : hi_raw ≤ N
    · simp only [h1, h2, ↓reduceIte, hlen.1]
      rintro ⟨hlo_j, hhi_j⟩
      exact ⟨j1, hlo_j, hhi_j, by rw [sub_self]⟩
    · have hnotle : ¬ (lo_raw ≤ hi_raw - N) := by omega
      simp only [h1, h2, ↓reduceIte, hnotle]
      rintro (hlo_j | hhi_j)
      · exact ⟨j1, hlo_j, by omega, by rw [sub_self]⟩
      · refine ⟨j1 + N, by omega, by omega, ?_⟩
        rw [show j1 - (j1 + N) = N * (-1) by omega]
        exact Int.modEq_zero_iff_dvd.mpr ⟨-1, rfl⟩
    · exfalso
      omega
    · have hle : lo_raw - N ≤ hi_raw - N := by omega
      simp only [h1, h2, ↓reduceIte, hle]
      rintro ⟨hlo_j, hhi_j⟩
      refine ⟨j1 + N, by omega, by omega, ?_⟩
      rw [show j1 - (j1 + N) = N * (-1) by omega]
      exact Int.modEq_zero_iff_dvd.mpr ⟨-1, rfl⟩

/-- Equivalence between `InGhostBand m k i j` and membership in the wrapped `1`-based cyclic arc
`[lo, hi]` on `[1, 2 * m + 1]`. -/
theorem inGhostBand_iff_cyclicArc {m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1)
    (i j : Fin (2 * m + 1)) :
    let N : ℤ := 2 * (m : ℤ) + 1
    let i1 : ℤ := (i.val : ℤ) + 1
    let j1 : ℤ := (j.val : ℤ) + 1
    let lo : ℤ :=
      if bandLower m k + i1 ≤ N then bandLower m k + i1 else bandLower m k + i1 - N
    let hi : ℤ :=
      if bandUpper m k + i1 - 2 ≤ N then bandUpper m k + i1 - 2
      else bandUpper m k + i1 - 2 - N
    InGhostBand m k i j ↔ if lo ≤ hi then lo ≤ j1 ∧ j1 ≤ hi else lo ≤ j1 ∨ j1 ≤ hi := by
  dsimp only
  set N : ℤ := 2 * (m : ℤ) + 1
  set i1 : ℤ := (i.val : ℤ) + 1
  set j1 : ℤ := (j.val : ℤ) + 1
  have hi_lt : i.val < 2 * m + 1 := i.isLt
  have hj_lt : j.val < 2 * m + 1 := j.isLt
  have hN : 0 < N := by omega
  have hj1 : 1 ≤ j1 ∧ j1 ≤ N := by omega
  have hlo : 1 ≤ bandLower m k + i1 ∧ bandLower m k + i1 < 2 * N := by
    rw [bandLower_def]
    omega
  have hhi : 1 ≤ bandUpper m k + i1 - 2 ∧ bandUpper m k + i1 - 2 < 2 * N := by
    rw [bandUpper_def]
    omega
  have hlen : bandLower m k + i1 ≤ bandUpper m k + i1 - 2 ∧
      (bandUpper m k + i1 - 2) - (bandLower m k + i1) < N := by
    rw [bandLower_def, bandUpper_def]
    omega
  have hshift :
      InGhostBand m k i j ↔
        ∃ x : ℤ, bandLower m k + i1 ≤ x ∧ x ≤ bandUpper m k + i1 - 2 ∧
          (j1 - x) ≡ 0 [ZMOD N] := by
    rw [inGhostBand_def]
    constructor
    · rintro ⟨d, hd1, hd2, hmod⟩
      refine ⟨d + i1, by omega, by omega, ?_⟩
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
      dsimp only [N, i1, j1] at hq ⊢
      exact Int.modEq_iff_dvd.mpr ⟨q, by omega⟩
    · rintro ⟨x, hx1, hx2, hmod⟩
      refine ⟨x - i1, by omega, by omega, ?_⟩
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
      dsimp only [N, i1, j1] at hq ⊢
      exact Int.modEq_iff_dvd.mpr ⟨q, by omega⟩
  rw [hshift]
  exact int_modEq_range_iff hN hj1 hlo hhi hlen

/-- Characterization of finite entries of `ghostPower A k` for `1 ≤ k ≤ m - 1` via
`InGhostBand m k i j`. -/
theorem ghostPower_ne_zero_iff_inGhostBand {m k : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) (i j : Fin (2 * m + 1)) :
    ghostPower A k i j ≠ 0 ↔ InGhostBand m k i j := by
  rw [ghostPower_def, pow_entry_ne_zero_iff_exists_count hm hA (k + 1) i j, inGhostBand_def]
  have hi_lt : i.val < 2 * m + 1 := i.isLt
  have hj_lt : j.val < 2 * m + 1 := j.isLt
  constructor
  · rintro ⟨c, hc, heq⟩
    rw [Fin.ext_iff, Fin.val_add] at heq
    dsimp only at heq
    have hlt_kc : k + 1 + c < 2 * m + 1 := by omega
    rw [Nat.mod_eq_of_lt hlt_kc] at heq
    refine ⟨2 * (m : ℤ) - k - c, ?_, ?_, ?_⟩
    · rw [bandLower_def]
      omega
    · rw [bandUpper_def]
      omega
    · by_cases hsum : j.val + (k + 1 + c) < 2 * m + 1
      · rw [Nat.mod_eq_of_lt hsum] at heq
        exact Int.modEq_iff_dvd.mpr ⟨1, by rw [mul_one]; omega⟩
      · have hsum_ge : 2 * m + 1 ≤ j.val + (k + 1 + c) := by omega
        have hsum_lt : j.val + (k + 1 + c) - (2 * m + 1) < 2 * m + 1 := by omega
        rw [Nat.mod_eq_sub_mod hsum_ge, Nat.mod_eq_of_lt hsum_lt] at heq
        exact Int.modEq_iff_dvd.mpr ⟨0, by rw [mul_zero]; omega⟩
  · rintro ⟨d, hd1, hd2, hmod⟩
    rw [bandLower_def] at hd1
    rw [bandUpper_def] at hd2
    set c : ℕ := (2 * (m : ℤ) - k - d).toNat
    have hc_le : c ≤ k + 1 := by omega
    have hc_eq : (c : ℤ) = 2 * (m : ℤ) - k - d := by omega
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
    have hrel : (i.val : ℤ) - ((j.val : ℤ) + k + 1 + c) = (2 * (m : ℤ) + 1) * (q - 1) := by
      linarith
    have hN_pos : (0 : ℤ) < 2 * (m : ℤ) + 1 := by omega
    have hlo_diff : -(2 * (2 * (m : ℤ) + 1)) < (i.val : ℤ) - ((j.val : ℤ) + k + 1 + c) := by
      omega
    have hhi_diff : (i.val : ℤ) - ((j.val : ℤ) + k + 1 + c) < 2 * (m : ℤ) + 1 := by
      omega
    have hq1_lo : -1 ≤ q - 1 := by
      by_contra hlt
      have hmul : (2 * (m : ℤ) + 1) * (q - 1) ≤ (2 * (m : ℤ) + 1) * (-2) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (le_of_lt hN_pos)
      have hmul2 : (2 * (m : ℤ) + 1) * (-2) = -(2 * (2 * (m : ℤ) + 1)) := by ring
      omega
    have hq1_hi : q - 1 ≤ 0 := by
      by_contra hgt
      have hmul : (2 * (m : ℤ) + 1) * 1 ≤ (2 * (m : ℤ) + 1) * (q - 1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (le_of_lt hN_pos)
      have hmul1 : (2 * (m : ℤ) + 1) * 1 = 2 * (m : ℤ) + 1 := by ring
      omega
    have hlt_kc : k + 1 + c < 2 * m + 1 := by omega
    refine ⟨c, hc_le, ?_⟩
    ext
    simp only [Fin.val_add]
    rw [Nat.mod_eq_of_lt hlt_kc]
    have hq_cases : q - 1 = 0 ∨ q - 1 = -1 := by omega
    rcases hq_cases with h0 | hm1
    · rw [h0] at hrel
      have hisum : i.val = j.val + (k + 1 + c) := by omega
      rw [hisum, Nat.mod_eq_of_lt (by omega)]
    · rw [hm1] at hrel
      have hge : 2 * m + 1 ≤ j.val + (k + 1 + c) := by omega
      have hlt2 : j.val + (k + 1 + c) - (2 * m + 1) < 2 * m + 1 := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      omega

/-- Ghost-OSD recurrence in the initial regime `1 ≤ k ≤ m - 1`: entries outside
`InGhostBand m k i j` vanish, while entries inside satisfy the two-term recurrence. -/
theorem theorem_main_part1 {m k : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) (i j : Fin (2 * m + 1)) :
    ghostPower A k i j =
      if InGhostBand m k i j then
        ghostPower A (k - 1) i (j + 1) * A (j + 1) j +
          ghostPower A (k - 1) i (j + 2) * A (j + 2) j
      else 0 := by
  split_ifs with h
  · exact lemma_helpCal hm hA k hk1 i j
  · rw [← not_ne_iff, ghostPower_ne_zero_iff_inGhostBand hm hA hk1 hkm i j]
    exact h

/-- Ghost-OSD recurrence in the middle regime `m ≤ k ≤ 2 * m - 1`. -/
theorem theorem_main_part2 {m k : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (hmk : m ≤ k) (_hkm : k ≤ 2 * m - 1) (i j : Fin (2 * m + 1)) :
    ghostPower A k i j =
      ghostPower A (k - 1) i (j + 1) * A (j + 1) j +
        ghostPower A (k - 1) i (j + 2) * A (j + 2) j :=
  lemma_helpCal hm hA k (by omega) i j

/-- Ghost-OSD recurrence at `k = 2 * m`: diagonal entries equal `cycleWeightMaxPlus A`, while
off-diagonal entries follow the two-term recurrence. -/
theorem theorem_main_part3 {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (i j : Fin (2 * m + 1)) :
    ghostPower A (2 * m) i j =
      if i = j then cycleWeightMaxPlus A
      else
        ghostPower A (2 * m - 1) i (j + 1) * A (j + 1) j +
          ghostPower A (2 * m - 1) i (j + 2) * A (j + 2) j := by
  split_ifs with hij
  · subst hij
    rw [ghostPower_def]
    exact proposition_nhrr_entry hm hA i
  · exact lemma_helpCal hm hA (2 * m) (by omega) i j

/-- Ghost-OSD recurrence in the periodic blocks
`(α - 1) * (2 * m + 1) - 1 ≤ k ≤ α * (2 * m + 1) - 1` for `α > 1`. -/
theorem theorem_main_part4 {m α k : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (hα : 1 < α) (hk_lo : (α - 1) * (2 * m + 1) - 1 ≤ k)
    (_hk_hi : k ≤ α * (2 * m + 1) - 1) (i j : Fin (2 * m + 1)) :
    ghostPower A k i j =
      ghostPower A (k - 1) i (j + 1) * A (j + 1) j +
        ghostPower A (k - 1) i (j + 2) * A (j + 2) j := by
  have hge : 1 ≤ (α - 1) * (2 * m + 1) - 1 := by
    have hmul : 1 * 5 ≤ (α - 1) * (2 * m + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact lemma_helpCal hm hA k (le_trans hge hk_lo) i j

/-- The apex property for an honest matrix `A` of order `2 * m + 1`: every entry of
`ghostPower A (2 * m) = A ^ (2 * m + 1)` is bounded above by `cycleWeightMaxPlus A`. -/
def HasApexProperty {m : ℕ} (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) : Prop :=
  ∀ i j : Fin (2 * m + 1), ghostPower A (2 * m) i j ≤ cycleWeightMaxPlus A

/-- Definitional unfolding of `HasApexProperty`. -/
theorem hasApexProperty_def {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) :
    HasApexProperty A ↔
      ∀ i j : Fin (2 * m + 1), ghostPower A (2 * m) i j ≤ cycleWeightMaxPlus A :=
  Iff.rfl

/-- Powers of `cycleWeightMaxPlus A` correspond to real scalar multiples `(α : ℝ) * cycleWeight A`
embedded into `MaxPlus`. -/
theorem cycleWeightMaxPlus_pow {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) (α : ℕ) :
    cycleWeightMaxPlus A ^ α = maxPlusOfReal ((α : ℝ) * cycleWeight A) := by
  rw [cycleWeightMaxPlus_eq]
  induction α with
  | zero =>
    simp [maxPlusOfReal_zero]
  | succ α ih =>
    rw [pow_succ, ih, ← maxPlusOfReal_add]
    congr 1
    push_cast
    ring

private theorem apex_pow_diag_and_le {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (hApex : HasApexProperty A) :
    ∀ α : ℕ, 1 ≤ α →
      (∀ i : Fin (2 * m + 1), ((A ^ (2 * m + 1)) ^ α) i i = cycleWeightMaxPlus A ^ α) ∧
      (∀ i j : Fin (2 * m + 1), ((A ^ (2 * m + 1)) ^ α) i j ≤ cycleWeightMaxPlus A ^ α) := by
  intro α hα
  induction α, hα using Nat.le_induction with
  | base =>
    simp only [pow_one]
    refine ⟨proposition_nhrr_entry hm hA, fun i j ↦ ?_⟩
    rw [← ghostPower_def]
    exact (hasApexProperty_def A).mp hApex i j
  | succ α _ ih =>
    rcases ih with ⟨ih_diag, ih_le⟩
    have hupper : ∀ i j : Fin (2 * m + 1),
        ((A ^ (2 * m + 1)) ^ (α + 1)) i j ≤ cycleWeightMaxPlus A ^ (α + 1) := by
      intro i j
      rw [pow_succ, Matrix.mul_apply, pow_succ]
      refine finset_sum_le_of_forall_le Finset.univ _ _ fun l _ ↦ ?_
      have h1 : ((A ^ (2 * m + 1)) ^ α) i l ≤ cycleWeightMaxPlus A ^ α := ih_le i l
      have h2 : (A ^ (2 * m + 1)) l j ≤ cycleWeightMaxPlus A := by
        rw [← ghostPower_def]
        exact (hasApexProperty_def A).mp hApex l j
      exact mul_le_mul' h1 h2
    refine ⟨fun i ↦ ?_, hupper⟩
    refine le_antisymm (hupper i i) ?_
    rw [pow_succ (A ^ (2 * m + 1)) α, Matrix.mul_apply, pow_succ (cycleWeightMaxPlus A) α]
    have hterm : cycleWeightMaxPlus A ^ α * cycleWeightMaxPlus A =
        ((A ^ (2 * m + 1)) ^ α) i i * (A ^ (2 * m + 1)) i i := by
      rw [ih_diag i, proposition_nhrr_entry hm hA i]
    rw [hterm, ← Finset.add_sum_erase Finset.univ
      (fun l : Fin (2 * m + 1) ↦ ((A ^ (2 * m + 1)) ^ α) i l * (A ^ (2 * m + 1)) l i)
      (Finset.mem_univ i)]
    exact le_add_of_nonneg_right bot_le

/-- Ghost-OSD recurrence at period multiples `k = α * (2 * m + 1) - 1` (`α > 1`) when `A`
satisfies the apex property: diagonal entries equal `cycleWeightMaxPlus A ^ α`. -/
theorem theorem_main_part5_apex {m α k : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (hApex : HasApexProperty A) (hα : 1 < α) (hk : k = α * (2 * m + 1) - 1)
    (i j : Fin (2 * m + 1)) :
    ghostPower A k i j =
      if i = j then cycleWeightMaxPlus A ^ α
      else
        ghostPower A (k - 1) i (j + 1) * A (j + 1) j +
          ghostPower A (k - 1) i (j + 2) * A (j + 2) j := by
  have hk_ge : 1 ≤ k := by
    have hmul : 2 * 5 ≤ α * (2 * m + 1) := Nat.mul_le_mul hα (by omega)
    omega
  split_ifs with hij
  · subst hij
    rw [ghostPower_def]
    have hk1 : k + 1 = (2 * m + 1) * α := by
      rw [hk, Nat.sub_add_cancel (by omega), Nat.mul_comm]
    rw [hk1, pow_mul]
    exact (apex_pow_diag_and_le hm hA hApex α (by omega)).1 i
  · exact lemma_helpCal hm hA k hk_ge i j

/-- Ghost-OSD recurrence at period multiples `k = α * (2 * m + 1) - 1` (`α > 1`) when `A`
does not satisfy the apex property. -/
theorem theorem_main_part5_nonApex {m α k : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (_hNotApex : ¬ HasApexProperty A) (hα : 1 < α) (hk : k = α * (2 * m + 1) - 1)
    (i j : Fin (2 * m + 1)) :
    ghostPower A k i j =
      ghostPower A (k - 1) i (j + 1) * A (j + 1) j +
        ghostPower A (k - 1) i (j + 2) * A (j + 2) j := by
  have hk_ge : 1 ≤ k := by
    have hmul : 2 * 5 ≤ α * (2 * m + 1) := Nat.mul_le_mul hα (by omega)
    omega
  exact lemma_helpCal hm hA k hk_ge i j

/-- Non-vacuity of `HasApexProperty`: for every `m ≥ 2`, the uniform honest matrix with `+1`
weights equal to `1` and `+2` weights equal to `-1` is honest and satisfies `HasApexProperty`. -/
theorem exists_isHonestMatrix_hasApexProperty (m : ℕ) (hm : 2 ≤ m) :
    ∃ A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus,
      IsHonestMatrix A ∧ HasApexProperty A := by
  let A := honestMatrixOfWeights m (fun _ ↦ 1) (fun _ ↦ -1)
  have hA : IsHonestMatrix A :=
    isHonestMatrix_ofWeights hm (fun _ ↦ zero_lt_one) (fun _ ↦ neg_one_lt_zero)
  refine ⟨A, hA, ?_⟩
  rw [hasApexProperty_def]
  have hcycle : cycleWeight A = (2 * m + 1 : ℝ) := by
    rw [cycleWeight_eq]
    have hterm : ∀ j : Fin (2 * m + 1), maxPlusToReal (A (j + 1) j) = 1 := by
      intro j
      simp [A, honestMatrixOfWeights_apply]
    simp [hterm]
  intro i j
  rw [ghostPower_def, pow_entry_eq_sum_seq hm hA (2 * m + 1) i j, cycleWeightMaxPlus_eq, hcycle]
  refine finset_sum_le_of_forall_le _ _ _ fun f _ ↦ ?_
  rw [seqTropicalWeight_eq_ofReal hA j f, maxPlusOfReal_le_iff, seqRealWeight_eq]
  have hle :
      (∑ t : Fin (2 * m + 1),
        let u := seqEndpoint j (prefixBoolSeq f t.val (Nat.le_of_lt t.isLt))
        if f t then maxPlusToReal (A (u + 2) u) else maxPlusToReal (A (u + 1) u)) ≤
        ∑ _ : Fin (2 * m + 1), (1 : ℝ) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    dsimp only
    set u := seqEndpoint j (prefixBoolSeq f t.val (Nat.le_of_lt t.isLt))
    have hne : u + 2 ≠ u + 1 := (fin_add_one_ne_add_two hm u).symm
    cases hft : f t <;> simp [A, honestMatrixOfWeights_apply, hne]
  simpa using hle

private theorem seqEndpoint_prefix_eq {m k : ℕ} (s : Fin (2 * m + 1)) (f : Fin k → Bool)
    (n : ℕ) (hn : n ≤ k) :
    seqEndpoint s (prefixBoolSeq f n hn) =
      s + ⟨(n + (Finset.univ.filter fun j : Fin n ↦
        f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩ = true).card) % (2 * m + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩ :=
  rfl

/-- Non-vacuity of `¬ HasApexProperty`: for `m = 2`, there exists an explicit honest matrix of
order `5` failing `HasApexProperty`. -/
theorem exists_isHonestMatrix_not_hasApexProperty :
    ∃ A : Matrix (Fin (2 * 2 + 1)) (Fin (2 * 2 + 1)) MaxPlus,
      IsHonestMatrix A ∧ ¬ HasApexProperty A := by
  let w₁ : Fin 5 → ℝ := ![100, 1, 1, 1, 1]
  let w₂ : Fin 5 → ℝ := ![-1, -1, -1, -1, -1]
  let A := honestMatrixOfWeights 2 w₁ w₂
  have hw₁ : ∀ j : Fin 5, 0 < w₁ j := by
    intro j
    fin_cases j <;> norm_num [w₁]
  have hw₂ : ∀ j : Fin 5, w₂ j < 0 := by
    intro j
    fin_cases j <;> norm_num [w₂]
  have hA : IsHonestMatrix A := isHonestMatrix_ofWeights (by omega) hw₁ hw₂
  refine ⟨A, hA, fun hApex ↦ ?_⟩
  have hle : ghostPower A 4 1 0 ≤ cycleWeightMaxPlus A :=
    (hasApexProperty_def A).mp hApex 1 0
  have hcycle : cycleWeight A = 104 := by
    rw [cycleWeight_eq, Fin.sum_univ_five]
    have h0 : maxPlusToReal (A 1 0) = 100 := by
      change maxPlusToReal (A (0 + 1) 0) = 100
      simp [A, honestMatrixOfWeights_apply, w₁]
    have h1 : maxPlusToReal (A 2 1) = 1 := by
      change maxPlusToReal (A (1 + 1) 1) = 1
      simp [A, honestMatrixOfWeights_apply, w₁]
    have h2 : maxPlusToReal (A 3 2) = 1 := by
      change maxPlusToReal (A (2 + 1) 2) = 1
      simp [A, honestMatrixOfWeights_apply, w₁]
    have h3 : maxPlusToReal (A 4 3) = 1 := by
      change maxPlusToReal (A (3 + 1) 3) = 1
      simp [A, honestMatrixOfWeights_apply, w₁]
    have h4 : maxPlusToReal (A 0 4) = 1 := by
      change maxPlusToReal (A (4 + 1) 4) = 1
      simp [A, honestMatrixOfWeights_apply, w₁]
    change maxPlusToReal (A 1 0) + maxPlusToReal (A 2 1) + maxPlusToReal (A 3 2) +
      maxPlusToReal (A 4 3) + maxPlusToReal (A 0 4) = 104
    rw [h0, h1, h2, h3, h4]
    norm_num
  let f : Fin 5 → Bool := ![false, false, true, false, false]
  have hf_end : seqEndpoint (m := 2) 0 f = 1 := by
    rw [seqEndpoint_eq]
    exact Fin.ext (by decide)
  have hp0 : seqEndpoint (m := 2) 0 (prefixBoolSeq f 0 (by omega)) = 0 := by
    rw [seqEndpoint_prefix_eq]
    exact Fin.ext (by decide)
  have hp1 : seqEndpoint (m := 2) 0 (prefixBoolSeq f 1 (by omega)) = 1 := by
    rw [seqEndpoint_prefix_eq]
    exact Fin.ext (by decide)
  have hp2 : seqEndpoint (m := 2) 0 (prefixBoolSeq f 2 (by omega)) = 2 := by
    rw [seqEndpoint_prefix_eq]
    exact Fin.ext (by decide)
  have hp3 : seqEndpoint (m := 2) 0
      (prefixBoolSeq f (3 : Fin 5).val (Nat.le_of_lt (3 : Fin 5).isLt)) = 4 := by
    rw [seqEndpoint_prefix_eq]
    exact Fin.ext (by decide)
  have hp4 : seqEndpoint (m := 2) 0
      (prefixBoolSeq f (4 : Fin 5).val (Nat.le_of_lt (4 : Fin 5).isLt)) = 0 := by
    rw [seqEndpoint_prefix_eq]
    exact Fin.ext (by decide)
  have hf_wt : seqRealWeight A 0 f = 201 := by
    rw [seqRealWeight_eq, Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hp0, hp1, hp2, hp3, hp4]
    have ha0 : maxPlusToReal (A (0 + 1) 0) = 100 := by
      simp [A, honestMatrixOfWeights_apply, w₁]
    have ha1 : maxPlusToReal (A (1 + 1) 1) = 1 := by
      simp [A, honestMatrixOfWeights_apply, w₁]
    have ha2 : maxPlusToReal (A (2 + 2) 2) = -1 := by
      simp [A, honestMatrixOfWeights_apply, w₂]
    have ha3 : maxPlusToReal (A (4 + 1) 4) = 1 := by
      simp [A, honestMatrixOfWeights_apply, w₁]
    have hf0 : f 0 = false := rfl
    have hf1 : f 1 = false := rfl
    have hf2 : f 2 = true := rfl
    have hf3 : f 3 = false := rfl
    have hf4 : f 4 = false := rfl
    rw [hf0, hf1, hf2, hf3, hf4]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ha0, ha1, ha2, ha3]
    norm_num
  have hge : maxPlusOfReal 201 ≤ ghostPower A 4 1 0 := by
    rw [ghostPower_def, pow_entry_eq_sum_seq (by omega) hA 5 1 0]
    set S := (Finset.univ : Finset (Fin 5 → Bool)).filter (fun g ↦ seqEndpoint (m := 2) 0 g = 1)
    have hf_mem : f ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf_end⟩
    have hf_trop : seqTropicalWeight A 0 f = maxPlusOfReal 201 := by
      rw [seqTropicalWeight_eq_ofReal hA 0 f, hf_wt]
    rw [← hf_trop, ← Finset.add_sum_erase S (seqTropicalWeight A 0) hf_mem]
    exact le_add_of_nonneg_right bot_le
  rw [cycleWeightMaxPlus_eq, hcycle] at hle
  have hlt : (201 : ℝ) ≤ 104 := maxPlusOfReal_le_iff.mp (le_trans hge hle)
  norm_num at hlt

/-! ### Commutation with scalar-diagonal matrices and tropical binomial expansion -/

/-- Any max-plus matrix `A` commutes with a diagonal matrix `B` whose diagonal entries are all
equal. -/
theorem lemma_kakan {n : ℕ} (_hn : 0 < n) (A B : Matrix (Fin n) (Fin n) MaxPlus)
    (hdiag : ∀ i j : Fin n, i ≠ j → B i j = 0)
    (hconst : ∀ i j : Fin n, B i i = B j j) :
    A * B = B * A := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : (∑ l : Fin n, A i l * B l j) = A i j * B j j :=
    Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hdiag l j hlj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)
  have hR : (∑ l : Fin n, B i l * A l j) = B i i * A i j :=
    Finset.sum_eq_single i (fun l _ hli ↦ by simp [hdiag i l hli.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [hL, hR, hconst i j, mul_comm]

private theorem matrix_add_self {n : ℕ} (X : Matrix (Fin n) (Fin n) MaxPlus) :
    X + X = X := by
  ext i j
  exact MaxTropical.add_self (X i j)

private theorem commute_pow_right {n : ℕ} {A B : Matrix (Fin n) (Fin n) MaxPlus}
    (hAB : A * B = B * A) (p : ℕ) :
    A * B ^ p = B ^ p * A := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hAB, ← Matrix.mul_assoc]

/-- Tropical binomial expansion
`(B + A) ^ n = B ^ n + (∑ k ∈ Ico 1 n, B ^ (n - k) * A ^ k) + A ^ n` for `n ≥ 1`, an honest
matrix `A`, and a scalar-diagonal matrix `B`. -/
theorem theorem_main_binomial {m : ℕ} (_hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (_hA : IsHonestMatrix A)
    (B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    (hdiag : ∀ i j : Fin (2 * m + 1), i ≠ j → B i j = 0)
    (hconst : ∀ i j : Fin (2 * m + 1), B i i = B j j)
    {n : ℕ} (hn : 1 ≤ n) :
    (B + A) ^ n = B ^ n + (∑ k ∈ Finset.Ico 1 n, B ^ (n - k) * A ^ k) + A ^ n := by
  have hcomm : A * B = B * A := lemma_kakan (Nat.succ_pos _) A B hdiag hconst
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    set T : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus :=
      ∑ j ∈ Finset.Ico 1 (k + 1), B ^ (k + 1 - j) * A ^ j
    have hB :
        B * (B ^ k + (∑ j ∈ Finset.Ico 1 k, B ^ (k - j) * A ^ j) + A ^ k) =
          B ^ (k + 1) + T := by
      rw [mul_add, mul_add, ← pow_succ', Finset.mul_sum]
      have hsum :
          (∑ j ∈ Finset.Ico 1 k, B * (B ^ (k - j) * A ^ j)) =
            ∑ j ∈ Finset.Ico 1 k, B ^ (k + 1 - j) * A ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [← Matrix.mul_assoc, ← pow_succ', hsub]
      have hlast : B * A ^ k = B ^ (k + 1 - k) * A ^ k := by
        have hsub : k + 1 - k = 1 := by omega
        rw [hsub, pow_one]
      rw [hsum, hlast, add_assoc, ← Finset.sum_Ico_succ_top hk]
    have hA_mul :
        A * (B ^ k + (∑ j ∈ Finset.Ico 1 k, B ^ (k - j) * A ^ j) + A ^ k) =
          T + A ^ (k + 1) := by
      rw [mul_add, mul_add, Finset.mul_sum]
      have hfirst : A * B ^ k = B ^ (k + 1 - 1) * A ^ 1 := by
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub, pow_one, commute_pow_right hcomm k]
      have hsum :
          (∑ j ∈ Finset.Ico 1 k, A * (B ^ (k - j) * A ^ j)) =
            ∑ j ∈ Finset.Ico 2 (k + 1), B ^ (k + 1 - j) * A ^ j := by
        have hcongr :
            (∑ j ∈ Finset.Ico 1 k, A * (B ^ (k - j) * A ^ j)) =
              ∑ j ∈ Finset.Ico 1 k, B ^ (k + 1 - (1 + j)) * A ^ (1 + j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hsub : k + 1 - (j + 1) = k - j := by omega
          rw [← Matrix.mul_assoc, commute_pow_right hcomm (k - j), Matrix.mul_assoc,
            ← pow_succ', Nat.add_comm 1 j, hsub]
        rw [hcongr]
        exact Finset.sum_Ico_add (fun j ↦ B ^ (k + 1 - j) * A ^ j) 1 k 1
      have hcomb :
          B ^ (k + 1 - 1) * A ^ 1 + ∑ j ∈ Finset.Ico 2 (k + 1), B ^ (k + 1 - j) * A ^ j = T :=
        (Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_lt_succ hk)
          (fun j ↦ B ^ (k + 1 - j) * A ^ j)).symm
      rw [hfirst, hsum, hcomb, ← pow_succ']
    rw [pow_succ', ih, add_mul, hB, hA_mul, ← add_assoc, add_assoc (B ^ (k + 1)) T T,
      matrix_add_self T]

end Papers.arxiv_2407_10682
