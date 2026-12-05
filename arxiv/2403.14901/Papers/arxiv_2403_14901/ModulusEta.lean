module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Václav Kryštof, "Functions on a convex set which are both ω-semiconvex and ω-semiconcave II",
arXiv:2403.14901 (v1), https://arxiv.org/abs/2403.14901v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2403_14901.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Auxiliary Modulus `ω_η`

Construction and analytic properties of the auxiliary modulus `ω_η` associated with a function
`η : ℝ → ℝ` and a modulus `ω`:

1. **Partition sums and definition of `ω_η`**: `omegaEtaSum`, `omegaEta`,
   vanishing on `(-∞, 0]`, nonnegativity, upper bounds by partition sums, near-optimal partition
   extraction, and lower bounds from uniform partition lower bounds.
2. **Trivial upper bound**: `omegaEta_le_trivial` from the single-interval partition of
   `[0, h]`.
3. **Modulus and subadditivity properties**: when `η` is positive and concave on `(0, ∞)` and `ω`
   is a modulus, `ω_η` is itself a modulus (`isModulus_omegaEta`) and is subadditive on
   `(0, ∞)` and `[0, ∞)` (`omegaEta_add_le`, `isSubadditiveOnIci_omegaEta`).
4. **Lower bound for concave moduli**: when `η` is positive and nondecreasing on `(0, ∞)` and `ω`
   is a concave modulus on `[0, ∞)`, `h * ω (η h) / η h ≤ ω_η(h)` (`mul_div_le_omegaEta`).
5. **Increment estimates**: one-step and multi-step upper bounds on `ω_η(x + h) - ω_η(x)`
   (`omegaEta_add_le_add_max`, `omegaEta_add_le_add_max_of_nonneg`,
   `Papers.arxiv_2403_14901.omegaEta_add_le_add_two_mul`).

## Main declarations

* `omegaEtaSum`, `omegaEtaSum_def`, `omegaEtaSum_zero`,
  `Papers.arxiv_2403_14901.omegaEtaSum_one`, `Papers.arxiv_2403_14901.omegaEtaSum_nonneg`.
* `omegaEta`, `omegaEta_def`, `omegaEta_zero`, `omegaEta_of_nonpos`,
  `omegaEta_nonneg`, `omegaEta_le_sum`, `exists_partition_omegaEtaSum_lt`,
  `Papers.arxiv_2403_14901.le_omegaEta_of_forall_partition`.
* `Papers.arxiv_2403_14901.omegaEta_le_trivial`.
* `isModulus_omegaEta`, `omegaEta_add_le`, `isSubadditiveOnIci_omegaEta`.
* `Papers.arxiv_2403_14901.mul_div_le_omegaEta`.
* `omegaEta_add_le_add_max`, `omegaEta_add_le_add_max_of_nonneg`,
  `Papers.arxiv_2403_14901.omegaEta_add_le_add_two_mul`.

## Source correspondence

Read against `main.tex` (`arXiv:2403.14901v1`), Section 3:
* `\label{de_omegaeta}` / `\label{eq_modulus}`: `omegaEtaSum`, `omegaEta`.
* `\label{re_trivial}`: `Papers.arxiv_2403_14901.omegaEta_le_trivial`.
* `\label{le_modulus}` (i)–(ii): `isModulus_omegaEta`, `omegaEta_add_le`,
  `Papers.arxiv_2403_14901.isSubadditiveOnIci_omegaEta`.
* `\label{le_lowerestimate}` / `\label{eq_lowerestimate}`: `mul_div_le_omegaEta`.
* `\label{le_est}` / `\label{eq_est}`: `Papers.arxiv_2403_14901.omegaEta_add_le_add_max`.
* `\label{le_est2}` / `\label{eq_est2}`: `Papers.arxiv_2403_14901.omegaEta_add_le_add_two_mul`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2403_14901

/-! ### Partition Sums and Definition of `ω_η` -/

section Definition

/-- Partition sum appearing in the definition of the modulus `ω_η`: for a partition
`0 = x 0 < x 1 < ⋯ < x n = h`, this evaluates
`∑ j : Fin n, max 1 ((x j.succ - x j.castSucc) / η (x j.succ)) * ω (x j.succ - x j.castSucc)`. -/
noncomputable def omegaEtaSum (η ω : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j : Fin n, max 1 ((x j.succ - x j.castSucc) / η (x j.succ)) * ω (x j.succ - x j.castSucc)

/-- Definitional unfolding of `omegaEtaSum`. -/
theorem omegaEtaSum_def (η ω : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    omegaEtaSum η ω x =
      ∑ j : Fin n,
        max 1 ((x j.succ - x j.castSucc) / η (x j.succ)) * ω (x j.succ - x j.castSucc) := by
  rfl

@[simp, grind =]
theorem omegaEtaSum_zero (η ω : ℝ → ℝ) (x : Fin 1 → ℝ) : omegaEtaSum η ω x = 0 := by
  simp [omegaEtaSum_def]

@[simp, grind =]
theorem omegaEtaSum_one (η ω : ℝ → ℝ) (x : Fin 2 → ℝ) :
    omegaEtaSum η ω x = max 1 ((x 1 - x 0) / η (x 1)) * ω (x 1 - x 0) := by
  simp [omegaEtaSum_def]

/-- Every partition sum of a strictly increasing sequence against a modulus `ω` is nonnegative. -/
theorem omegaEtaSum_nonneg (η : ℝ → ℝ) {ω : ℝ → ℝ} (hω : IsModulus ω) {n : ℕ}
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) : 0 ≤ omegaEtaSum η ω x := by
  rw [omegaEtaSum_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hdiff : 0 ≤ x j.succ - x j.castSucc :=
    sub_nonneg.mpr (hx j.castSucc_lt_succ).le
  exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (hω.nonneg hdiff)

/-- The auxiliary modulus `ω_η(h)` associated with `η, ω : ℝ → ℝ`, defined for `h > 0` as the
infimum of `omegaEtaSum η ω x` over all partitions `0 = x 0 < x 1 < ⋯ < x n = h` of `[0, h]`,
and set to `0` for `h ≤ 0`. -/
noncomputable def omegaEta (η ω : ℝ → ℝ) (h : ℝ) : ℝ :=
  if 0 < h then
    sInf { s : ℝ | ∃ (n : ℕ) (x : Fin (n + 1) → ℝ),
      0 < n ∧ StrictMono x ∧ x 0 = 0 ∧ x (Fin.last n) = h ∧ s = omegaEtaSum η ω x }
  else 0

/-- Definitional unfolding of `omegaEta`. -/
theorem omegaEta_def (η ω : ℝ → ℝ) (h : ℝ) :
    omegaEta η ω h =
      if 0 < h then
        sInf { s : ℝ | ∃ (n : ℕ) (x : Fin (n + 1) → ℝ),
          0 < n ∧ StrictMono x ∧ x 0 = 0 ∧ x (Fin.last n) = h ∧ s = omegaEtaSum η ω x }
      else 0 := by
  rfl

@[simp, grind =]
theorem omegaEta_zero (η ω : ℝ → ℝ) : omegaEta η ω 0 = 0 := by
  simp [omegaEta_def]

/-- `omegaEta η ω h` vanishes whenever `h ≤ 0`. -/
theorem omegaEta_of_nonpos (η ω : ℝ → ℝ) {h : ℝ} (hh : h ≤ 0) : omegaEta η ω h = 0 := by
  rw [omegaEta_def, ite_eq_right_iff]
  intro hpos
  linarith

private def trivialPartition (h : ℝ) : Fin 2 → ℝ :=
  fun i ↦ (i.1 : ℝ) * h

private lemma trivialPartition_strictMono {h : ℝ} (hh : 0 < h) :
    StrictMono (trivialPartition h) := by
  intro i j hij
  dsimp only [trivialPartition]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh

private lemma trivialPartition_zero (h : ℝ) : trivialPartition h 0 = 0 := by
  simp [trivialPartition]

private lemma trivialPartition_last (h : ℝ) : trivialPartition h (Fin.last 1) = h := by
  simp [trivialPartition]

private lemma omegaEtaSum_trivialPartition (η ω : ℝ → ℝ) (h : ℝ) :
    omegaEtaSum η ω (trivialPartition h) = max 1 (h / η h) * ω h := by
  simp [trivialPartition]

private lemma partitionSet_nonempty (η ω : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    { s : ℝ | ∃ (n : ℕ) (x : Fin (n + 1) → ℝ),
      0 < n ∧ StrictMono x ∧ x 0 = 0 ∧ x (Fin.last n) = h ∧ s = omegaEtaSum η ω x }.Nonempty :=
  ⟨omegaEtaSum η ω (trivialPartition h), 1, trivialPartition h, zero_lt_one,
    trivialPartition_strictMono hh, trivialPartition_zero h, trivialPartition_last h, rfl⟩

private lemma partitionSet_bddBelow (η : ℝ → ℝ) {ω : ℝ → ℝ} (hω : IsModulus ω) (h : ℝ) :
    BddBelow { s : ℝ | ∃ (n : ℕ) (x : Fin (n + 1) → ℝ),
      0 < n ∧ StrictMono x ∧ x 0 = 0 ∧ x (Fin.last n) = h ∧ s = omegaEtaSum η ω x } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, x, _, hx, _, _, rfl⟩
  exact omegaEtaSum_nonneg η hω hx

/-- For any modulus `ω`, `omegaEta η ω h` is nonnegative for every `h : ℝ`. -/
theorem omegaEta_nonneg (η : ℝ → ℝ) {ω : ℝ → ℝ} (hω : IsModulus ω) (h : ℝ) :
    0 ≤ omegaEta η ω h := by
  rw [omegaEta_def]
  split_ifs with hh
  · refine Real.sInf_nonneg ?_
    rintro _ ⟨n, x, _, hx, _, _, rfl⟩
    exact omegaEtaSum_nonneg η hω hx
  · exact le_rfl

/-- `omegaEta η ω h` is bounded above by the partition sum of any valid partition of `[0, h]`. -/
theorem omegaEta_le_sum (η : ℝ → ℝ) {ω : ℝ → ℝ} (hω : IsModulus ω) {h : ℝ} {n : ℕ}
    {x : Fin (n + 1) → ℝ} (hn : 0 < n) (hx : StrictMono x) (hx0 : x 0 = 0)
    (hxn : x (Fin.last n) = h) :
    omegaEta η ω h ≤ omegaEtaSum η ω x := by
  have hh : 0 < h := by
    rw [← hxn, ← hx0]
    exact hx (Fin.mk_lt_mk.mpr hn)
  rw [omegaEta_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hh).elim]
  exact csInf_le (partitionSet_bddBelow η hω h) ⟨n, x, hn, hx, hx0, hxn, rfl⟩

/-- For `h > 0` and `ε > 0`, there exists a partition of `[0, h]` whose partition sum is strictly
less than `omegaEta η ω h + ε`. -/
theorem exists_partition_omegaEtaSum_lt (η ω : ℝ → ℝ) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∃ (n : ℕ) (x : Fin (n + 1) → ℝ),
      0 < n ∧ StrictMono x ∧ x 0 = 0 ∧ x (Fin.last n) = h ∧
        omegaEtaSum η ω x < omegaEta η ω h + ε := by
  rw [omegaEta_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hh).elim]
  obtain ⟨s, ⟨n, x, hn, hx, hx0, hxn, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (partitionSet_nonempty η ω hh) (lt_add_of_pos_right _ hε)
  exact ⟨n, x, hn, hx, hx0, hxn, hlt⟩

/-- If `c` is a lower bound for the partition sum of every valid partition of `[0, h]` (`h > 0`),
then `c ≤ omegaEta η ω h`. -/
theorem le_omegaEta_of_forall_partition (η ω : ℝ → ℝ) {h c : ℝ} (hh : 0 < h)
    (hc : ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
      0 < n → StrictMono x → x 0 = 0 → x (Fin.last n) = h → c ≤ omegaEtaSum η ω x) :
    c ≤ omegaEta η ω h := by
  rw [omegaEta_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hh).elim]
  refine le_csInf (partitionSet_nonempty η ω hh) ?_
  rintro _ ⟨n, x, hn, hx, hx0, hxn, rfl⟩
  exact hc n x hn hx hx0 hxn

end Definition

/-! ### Partition Concatenation Helper and Trivial Upper Bound -/

section HelpersAndTrivial

/-- Trivial upper bound for `ω_η(h)` obtained from the single-interval partition `0 < h`. -/
theorem omegaEta_le_trivial (η : ℝ → ℝ) {ω : ℝ → ℝ} (hω : IsModulus ω) {h : ℝ} (hh : 0 < h) :
    omegaEta η ω h ≤ max 1 (h / η h) * ω h := by
  rw [← omegaEtaSum_trivialPartition η ω h]
  exact omegaEta_le_sum η hω zero_lt_one (trivialPartition_strictMono hh)
    (trivialPartition_zero h) (trivialPartition_last h)

private def concatPartition {n m : ℕ} (p : Fin (n + 1) → ℝ) (q : Fin (m + 1) → ℝ)
    (i : Fin (n + m + 1)) : ℝ :=
  if h : i.1 ≤ n then p ⟨i.1, Nat.lt_succ_of_le h⟩
  else p (Fin.last n) + q ⟨i.1 - n, by omega⟩

private lemma concatPartition_zero {n m : ℕ} (p : Fin (n + 1) → ℝ) (q : Fin (m + 1) → ℝ) :
    concatPartition p q 0 = p 0 := by
  simp [concatPartition]

private lemma concatPartition_last {n m : ℕ} (p : Fin (n + 1) → ℝ) (q : Fin (m + 1) → ℝ)
    (hm : 0 < m) :
    concatPartition p q (Fin.last (n + m)) = p (Fin.last n) + q (Fin.last m) := by
  have hgt : ¬ n + m ≤ n := by omega
  simp only [concatPartition, Fin.val_last, hgt, ↓reduceDIte]
  congr 1
  apply congrArg q
  ext
  simp

private lemma concatPartition_strictMono {n m : ℕ} {p : Fin (n + 1) → ℝ} {q : Fin (m + 1) → ℝ}
    (hp : StrictMono p) (hq : StrictMono q) (hq0 : q 0 = 0) :
    StrictMono (concatPartition p q) := by
  intro i j hij
  dsimp only [concatPartition]
  split_ifs with hi hj hj
  · exact hp (Fin.mk_lt_mk.mpr hij)
  · have hple : p ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ p (Fin.last n) :=
      hp.monotone (Fin.le_last _)
    have hqpos : 0 < q ⟨j.1 - n, by omega⟩ := by
      rw [← hq0]
      exact hq (Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega))
    linarith
  · omega
  · have hqlt : q ⟨i.1 - n, by omega⟩ < q ⟨j.1 - n, by omega⟩ :=
      hq (Fin.mk_lt_mk.mpr (by omega))
    linarith

private lemma concatPartition_castAdd {n m : ℕ} (p : Fin (n + 1) → ℝ) (q : Fin (m + 1) → ℝ)
    (j : Fin (n + 1)) :
    concatPartition p q ⟨j.1, by omega⟩ = p j := by
  simp [concatPartition, Nat.le_of_lt_succ j.2]

private lemma concatPartition_natAdd {n m : ℕ} (p : Fin (n + 1) → ℝ) (q : Fin (m + 1) → ℝ)
    (hq0 : q 0 = 0) (i : Fin (m + 1)) :
    concatPartition p q ⟨n + i.1, by omega⟩ = p (Fin.last n) + q i := by
  dsimp only [concatPartition]
  split_ifs with hle
  · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst hi0
    rw [hq0, add_zero]
    rfl
  · congr 1
    apply congrArg q
    ext
    simp

private lemma omegaEtaSum_concatPartition (η ω : ℝ → ℝ) {n m : ℕ}
    (p : Fin (n + 1) → ℝ) (q : Fin (m + 1) → ℝ) (hq0 : q 0 = 0) :
    omegaEtaSum η ω (concatPartition p q) =
      omegaEtaSum η ω p +
        ∑ i : Fin m,
          max 1 ((q i.succ - q i.castSucc) / η (p (Fin.last n) + q i.succ)) *
            ω (q i.succ - q i.castSucc) := by
  rw [omegaEtaSum_def, Fin.sum_univ_add, omegaEtaSum_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (Fin.castAdd m j).castSucc = ⟨j.castSucc.1, by omega⟩ := by ext; simp
    have h2 : (Fin.castAdd m j).succ = ⟨j.succ.1, by omega⟩ := by ext; simp
    rw [h1, h2, concatPartition_castAdd, concatPartition_castAdd]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (Fin.natAdd n i).castSucc = ⟨n + i.castSucc.1, by omega⟩ := by ext; simp
    have h2 : (Fin.natAdd n i).succ = ⟨n + i.succ.1, by omega⟩ := by ext; simp; omega
    rw [h1, h2, concatPartition_natAdd p q hq0 i.castSucc, concatPartition_natAdd p q hq0 i.succ]
    simp only [add_sub_add_left_eq_sub]

end HelpersAndTrivial

/-! ### Modulus and Subadditivity Properties -/

section ModulusAndSubadditivity

private lemma omegaEta_mono_pos {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    omegaEta η ω x ≤ omegaEta η ω y := by
  have hy : 0 < y := lt_trans hx hxy
  have hη_nonneg : ∀ t > 0, 0 ≤ η t := fun t ht ↦ (hη t ht).le
  have hη_mono : MonotoneOn η (Set.Ioi 0) := concaveOn_Ioi_monotoneOn hconc hη_nonneg
  have hη_anti : AntitoneOn (fun t ↦ η t / t) (Set.Ioi 0) :=
    concaveOn_Ioi_div_antitoneOn hconc hη_nonneg
  refine le_omegaEta_of_forall_partition η ω hy fun n p hn hp hp0 hpn ↦ ?_
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ x ≤ p j.succ)
  have hS : S.Nonempty := by
    refine ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hlast : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).succ = Fin.last n := by
      ext
      simp
      omega
    rw [hlast, hpn]
    exact hxy.le
  let k : Fin n := S.min' hS
  have hk_le : x ≤ p k.succ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hk_lt : p k.castSucc < x := by
    by_cases hk0 : k.1 = 0
    · have h0 : k.castSucc = 0 := Fin.ext hk0
      rw [h0, hp0]
      exact hx
    · let k' : Fin n := ⟨k.1 - 1, by omega⟩
      have hk'_lt : k' < k := by
        change k.1 - 1 < k.1
        omega
      have hk'_not : k' ∉ S := fun hmem ↦ not_le_of_gt hk'_lt (Finset.min'_le S k' hmem)
      have hlt : p k'.succ < x :=
        lt_of_not_ge fun hle ↦ hk'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have heq : k'.succ = k.castSucc := by
        ext
        simp [k']
        omega
      rwa [heq] at hlt
  let q : Fin (k.1 + 1 + 1) → ℝ := fun i ↦
    if h : i.1 ≤ k.1 then p ⟨i.1, by omega⟩ else x
  have hq0 : q 0 = 0 := by simp [q, hp0]
  have hqlast : q (Fin.last (k.1 + 1)) = x := by simp [q]
  have hq_strict : StrictMono q := by
    intro i j hij
    dsimp only [q]
    split_ifs with hi hj hj
    · exact hp (Fin.mk_lt_mk.mpr hij)
    · have hple : p ⟨i.1, by omega⟩ ≤ p k.castSucc :=
        hp.monotone (Fin.mk_le_mk.mpr hi)
      exact lt_of_le_of_lt hple hk_lt
    · omega
    · omega
  have hle_q : omegaEta η ω x ≤ omegaEtaSum η ω q :=
    omegaEta_le_sum η hω (Nat.succ_pos k.1) hq_strict hq0 hqlast
  have hdiv_le : (x - p k.castSucc) / η x ≤ (p k.succ - p k.castSucc) / η (p k.succ) := by
    have hpk_pos : 0 < p k.succ := lt_of_lt_of_le hx hk_le
    have hηx_pos : 0 < η x := hη x hx
    have hηpk_pos : 0 < η (p k.succ) := hη (p k.succ) hpk_pos
    have h1 : x / η x ≤ p k.succ / η (p k.succ) := by
      have hratio := hη_anti hx hpk_pos hk_le
      have hcross : x * η (p k.succ) ≤ p k.succ * η x := by
        have hmul := mul_le_mul_of_nonneg_left hratio (mul_pos hx hpk_pos).le
        have hL : x * p k.succ * (η (p k.succ) / p k.succ) = x * η (p k.succ) := by
          field_simp [hpk_pos.ne']
        have hR : x * p k.succ * (η x / x) = p k.succ * η x := by
          field_simp [hx.ne']
        linarith
      rwa [div_le_div_iff₀ hηx_pos hηpk_pos]
    have h2 : p k.castSucc / η (p k.succ) ≤ p k.castSucc / η x := by
      have hpk0 : 0 ≤ p k.castSucc := by
        rw [← hp0]
        exact hp.monotone (Fin.zero_le _)
      exact div_le_div_of_nonneg_left hpk0 hηx_pos (hη_mono hx hpk_pos hk_le)
    rw [sub_div, sub_div]
    linarith
  have hlast_le :
      max 1 ((x - p k.castSucc) / η x) * ω (x - p k.castSucc) ≤
        max 1 ((p k.succ - p k.castSucc) / η (p k.succ)) * ω (p k.succ - p k.castSucc) := by
    have hmax_le :
        max 1 ((x - p k.castSucc) / η x) ≤ max 1 ((p k.succ - p k.castSucc) / η (p k.succ)) :=
      max_le_max_left 1 hdiv_le
    have hω_le : ω (x - p k.castSucc) ≤ ω (p k.succ - p k.castSucc) :=
      hω.mono (sub_nonneg.mpr hk_lt.le) (sub_nonneg.mpr (hk_lt.le.trans hk_le)) (by linarith)
    exact mul_le_mul hmax_le hω_le (hω.nonneg (sub_nonneg.mpr hk_lt.le))
      (le_trans zero_le_one (le_max_left _ _))
  let term : Fin n → ℝ := fun j ↦
    max 1 ((p j.succ - p j.castSucc) / η (p j.succ)) * ω (p j.succ - p j.castSucc)
  have hterm_nonneg : ∀ j : Fin n, 0 ≤ term j := fun j ↦
    mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (hω.nonneg (sub_nonneg.mpr (hp j.castSucc_lt_succ).le))
  have hq_le_pref :
      omegaEtaSum η ω q ≤ ∑ j : Fin (k.1 + 1), term (Fin.castLE (Nat.succ_le_of_lt k.2) j) := by
    rw [omegaEtaSum_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hinit :
        ∑ j : Fin k.1,
            max 1 ((q j.castSucc.succ - q j.castSucc.castSucc) / η (q j.castSucc.succ)) *
              ω (q j.castSucc.succ - q j.castSucc.castSucc) =
          ∑ j : Fin k.1, term (Fin.castLE (Nat.succ_le_of_lt k.2) j.castSucc) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 :
          q j.castSucc.castSucc = p (Fin.castLE (Nat.succ_le_of_lt k.2) j.castSucc).castSucc := by
        simp only [q, Fin.val_castSucc, Nat.le_of_lt j.2, ↓reduceDIte]
        congr 1
      have h2 :
          q j.castSucc.succ = p (Fin.castLE (Nat.succ_le_of_lt k.2) j.castSucc).succ := by
        simp only [q, Fin.val_succ, Fin.val_castSucc, Nat.succ_le_of_lt j.2, ↓reduceDIte]
        congr 1
      rw [h1, h2]
    have hq_last1 : q (Fin.last k.1).castSucc = p k.castSucc := by
      simp only [q, Fin.val_castSucc, Fin.val_last, le_refl, ↓reduceDIte]
      congr 1
    have hq_last2 : q (Fin.last k.1).succ = x := by simp [q]
    have hlast_idx : Fin.castLE (Nat.succ_le_of_lt k.2) (Fin.last k.1) = k := by ext; simp
    rw [hinit, hq_last1, hq_last2, hlast_idx]
    linarith
  have hpref_le :
      ∑ j : Fin (k.1 + 1), term (Fin.castLE (Nat.succ_le_of_lt k.2) j) ≤ omegaEtaSum η ω p := by
    rw [omegaEtaSum_def]
    calc
      ∑ j : Fin (k.1 + 1), term (Fin.castLE (Nat.succ_le_of_lt k.2) j)
          = ∑ j ∈ Finset.univ.map (Fin.castLEEmb (Nat.succ_le_of_lt k.2)), term j := by
            rw [Finset.sum_map]
            rfl
      _ ≤ ∑ j : Fin n, term j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ ↦ hterm_nonneg j)
  exact hle_q.trans (hq_le_pref.trans hpref_le)

/-- If `η` is positive and concave on `(0, ∞)` and `ω` is a modulus, then `ω_η` is a modulus. -/
theorem isModulus_omegaEta {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) :
    IsModulus (omegaEta η ω) := by
  rw [isModulus_iff]
  refine ⟨fun t _ ↦ omegaEta_nonneg η hω t, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxpos
    · rw [omegaEta_zero]
      exact omegaEta_nonneg η hω y
    · rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · exact omegaEta_mono_pos hη hconc hω hxpos hlt
  · have hη_anti : AntitoneOn (fun t ↦ η t / t) (Set.Ioi 0) :=
      concaveOn_Ioi_div_antitoneOn hconc (fun t ht ↦ (hη t ht).le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hω.tendsto_zero.const_mul (max 1 (1 / η 1))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h _
      exact omegaEta_nonneg η hω h
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
      have hratio : h / η h ≤ 1 / η 1 := by
        have h1 : η 1 / 1 ≤ η h / h := hη_anti hh.1 zero_lt_one hh.2.le
        have hηh : 0 < η h := hη h hh.1
        have hη1 : 0 < η 1 := hη 1 zero_lt_one
        have hmul := mul_le_mul_of_nonneg_left h1 hh.1.le
        have hL : h * (η 1 / 1) = h * η 1 := by ring
        have hR : h * (η h / h) = η h := by field_simp [hh.1.ne']
        rw [div_le_div_iff₀ hηh hη1]
        linarith
      exact (omegaEta_le_trivial η hω hh.1).trans
        (mul_le_mul_of_nonneg_right (max_le_max_left 1 hratio) (hω.nonneg hh.1.le))

/-- If `η` is positive and concave on `(0, ∞)` and `ω` is a modulus, then `ω_η` is subadditive
on `(0, ∞)`: `ω_η(x + h) ≤ ω_η(x) + ω_η(h)` for all `x, h > 0`. -/
theorem omegaEta_add_le {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    omegaEta η ω (x + h) ≤ omegaEta η ω x + omegaEta η ω h := by
  have hη_mono : MonotoneOn η (Set.Ioi 0) :=
    concaveOn_Ioi_monotoneOn hconc (fun t ht ↦ (hη t ht).le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, p, hn, hp, hp0, hpn, hp_lt⟩ :=
    exists_partition_omegaEtaSum_lt η ω hx (half_pos hε)
  obtain ⟨m, q, hm, hq, hq0, hqm, hq_lt⟩ :=
    exists_partition_omegaEtaSum_lt η ω hh (half_pos hε)
  have hcat_le : omegaEta η ω (x + h) ≤ omegaEtaSum η ω (concatPartition p q) := by
    refine omegaEta_le_sum η hω (Nat.add_pos_left hn m)
      (concatPartition_strictMono hp hq hq0) ?_ ?_
    · rw [concatPartition_zero, hp0]
    · rw [concatPartition_last p q hm, hpn, hqm]
  have hsecond_le :
      ∑ i : Fin m,
          max 1 ((q i.succ - q i.castSucc) / η (p (Fin.last n) + q i.succ)) *
            ω (q i.succ - q i.castSucc) ≤
        omegaEtaSum η ω q := by
    rw [omegaEtaSum_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hqi_pos : 0 < q i.succ := by
      rw [← hq0]
      exact hq (Fin.succ_pos i)
    have hdiff_nonneg : 0 ≤ q i.succ - q i.castSucc :=
      sub_nonneg.mpr (hq i.castSucc_lt_succ).le
    have hη_le : η (q i.succ) ≤ η (p (Fin.last n) + q i.succ) := by
      rw [hpn]
      exact hη_mono hqi_pos (add_pos hx hqi_pos) (by linarith)
    have hdiv_le :
        (q i.succ - q i.castSucc) / η (p (Fin.last n) + q i.succ) ≤
          (q i.succ - q i.castSucc) / η (q i.succ) :=
      div_le_div_of_nonneg_left hdiff_nonneg (hη (q i.succ) hqi_pos) hη_le
    exact mul_le_mul_of_nonneg_right (max_le_max_left 1 hdiv_le) (hω.nonneg hdiff_nonneg)
  rw [omegaEtaSum_concatPartition η ω p q hq0] at hcat_le
  linarith

/-- If `η` is positive and concave on `(0, ∞)` and `ω` is a modulus, then `ω_η` is subadditive
on `[0, ∞)`. -/
theorem isSubadditiveOnIci_omegaEta {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) :
    IsSubadditiveOnIci (omegaEta η ω) := by
  rw [isSubadditiveOnIci_iff]
  intro x hx h hh
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · simp
  exact omegaEta_add_le hη hconc hω hxpos hhpos

end ModulusAndSubadditivity

/-! ### Lower Estimate for Concave Moduli -/

section LowerEstimate

private lemma fin_sum_sub_eq {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (x j.succ - x j.castSucc) = x (Fin.last n) - x 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i ↦ x i.castSucc)
    have hinit :
        ∑ j : Fin k, (x j.castSucc.succ - x j.castSucc.castSucc) =
          x (Fin.last k).castSucc - x 0 := by
      simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using hih
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    rw [hinit, hlast]
    ring

/-- Lower bound for `ω_η(h)`: if `η` is positive and nondecreasing on `(0, ∞)` and `ω` is a
concave modulus on `[0, ∞)`, then `h * ω (η h) / η h ≤ ω_η(h)` for all `h > 0`. -/
theorem mul_div_le_omegaEta {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hmono : MonotoneOn η (Set.Ioi 0)) (hω : IsModulus ω) (hconc : ConcaveOn ℝ (Set.Ici 0) ω)
    {h : ℝ} (hh : 0 < h) :
    h * ω (η h) / η h ≤ omegaEta η ω h := by
  have hω_anti : AntitoneOn (fun t ↦ ω t / t) (Set.Ioi 0) :=
    concaveOn_Ici_div_antitoneOn hconc (fun t ht ↦ hω.nonneg ht)
  have hηh_pos : 0 < η h := hη h hh
  refine le_omegaEta_of_forall_partition η ω hh fun n x _ hx hx0 hxn ↦ ?_
  have htele : ∑ j : Fin n, (x j.succ - x j.castSucc) = h := by
    rw [fin_sum_sub_eq x, hxn, hx0, sub_zero]
  rw [show h * ω (η h) / η h = (∑ j : Fin n, (x j.succ - x j.castSucc)) * (ω (η h) / η h) by
      rw [htele]; ring, Finset.sum_mul, omegaEtaSum_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hd_pos : 0 < x j.succ - x j.castSucc := sub_pos.mpr (hx j.castSucc_lt_succ)
  have ht_pos : 0 < x j.succ := by
    rw [← hx0]
    exact hx (Fin.succ_pos j)
  have ht_le : x j.succ ≤ h := by
    rw [← hxn]
    exact hx.monotone (Fin.le_last _)
  have hηt_pos : 0 < η (x j.succ) := hη (x j.succ) ht_pos
  have hη_le : η (x j.succ) ≤ η h := hmono ht_pos hh ht_le
  rcases le_or_gt (η (x j.succ)) (x j.succ - x j.castSucc) with hJ1 | hJ2
  · have h1 : ω (η h) / η h ≤ ω (η (x j.succ)) / η (x j.succ) :=
      hω_anti hηt_pos hηh_pos hη_le
    have h2 : ω (η (x j.succ)) ≤ ω (x j.succ - x j.castSucc) :=
      hω.mono hηt_pos.le hd_pos.le hJ1
    have hstep1 :
        (x j.succ - x j.castSucc) * (ω (η h) / η h) ≤
          (x j.succ - x j.castSucc) / η (x j.succ) * ω (x j.succ - x j.castSucc) := by
      calc
        (x j.succ - x j.castSucc) * (ω (η h) / η h)
            ≤ (x j.succ - x j.castSucc) * (ω (η (x j.succ)) / η (x j.succ)) :=
              mul_le_mul_of_nonneg_left h1 hd_pos.le
        _ = (x j.succ - x j.castSucc) / η (x j.succ) * ω (η (x j.succ)) := by ring
        _ ≤ (x j.succ - x j.castSucc) / η (x j.succ) * ω (x j.succ - x j.castSucc) :=
              mul_le_mul_of_nonneg_left h2 (div_nonneg hd_pos.le hηt_pos.le)
    exact hstep1.trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (hω.nonneg hd_pos.le))
  · have h1 : ω (η h) / η h ≤ ω (x j.succ - x j.castSucc) / (x j.succ - x j.castSucc) :=
      hω_anti hd_pos hηh_pos (hJ2.le.trans hη_le)
    have hstep1 :
        (x j.succ - x j.castSucc) * (ω (η h) / η h) ≤ 1 * ω (x j.succ - x j.castSucc) := by
      calc
        (x j.succ - x j.castSucc) * (ω (η h) / η h)
            ≤ (x j.succ - x j.castSucc) *
                (ω (x j.succ - x j.castSucc) / (x j.succ - x j.castSucc)) :=
              mul_le_mul_of_nonneg_left h1 hd_pos.le
        _ = 1 * ω (x j.succ - x j.castSucc) := by field_simp [hd_pos.ne']
    exact hstep1.trans
      (mul_le_mul_of_nonneg_right (le_max_left 1 _) (hω.nonneg hd_pos.le))

end LowerEstimate

/-! ### Increment Estimates -/

section IncrementEstimates

/-- One-step increment upper bound for `ω_η`: for any modulus `ω` and `x, h > 0`,
`ω_η(x + h) ≤ ω_η(x) + max 1 (h / η (x + h)) * ω h`. -/
theorem omegaEta_add_le_add_max (η : ℝ → ℝ) {ω : ℝ → ℝ} (hω : IsModulus ω)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    omegaEta η ω (x + h) ≤ omegaEta η ω x + max 1 (h / η (x + h)) * ω h := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, p, hn, hp, hp0, hpn, hp_lt⟩ := exists_partition_omegaEtaSum_lt η ω hx hε
  have hcat_le :
      omegaEta η ω (x + h) ≤ omegaEtaSum η ω (concatPartition p (trivialPartition h)) := by
    refine omegaEta_le_sum η hω (Nat.add_pos_left hn 1)
      (concatPartition_strictMono hp (trivialPartition_strictMono hh) (trivialPartition_zero h))
      ?_ ?_
    · rw [concatPartition_zero, hp0]
    · rw [concatPartition_last p (trivialPartition h) zero_lt_one, hpn, trivialPartition_last]
  rw [omegaEtaSum_concatPartition η ω p (trivialPartition h) (trivialPartition_zero h),
    Fin.sum_univ_one] at hcat_le
  simp only [trivialPartition, hpn, Fin.val_succ, Fin.val_zero, Fin.val_castSucc, zero_add,
    Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, sub_zero] at hcat_le
  linarith

/-- One-step increment upper bound for `ω_η` extended to `x ≥ 0` and `h > 0`. -/
theorem omegaEta_add_le_add_max_of_nonneg (η : ℝ → ℝ) {ω : ℝ → ℝ} (hω : IsModulus ω)
    {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    omegaEta η ω (x + h) ≤ omegaEta η ω x + max 1 (h / η (x + h)) * ω h := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simpa only [zero_add, omegaEta_zero] using omegaEta_le_trivial η hω hh
  · exact omegaEta_add_le_add_max η hω hxpos hh

/-- Large-step increment upper bound for `ω_η`: if `η` is positive and nondecreasing on `(0, ∞)`
and `ω` is a modulus, then `ω_η(x + h) ≤ ω_η(x) + 2 * (h * ω (η x) / η x)` for all `x, h > 0`
with `η x / 2 ≤ h`. -/
theorem omegaEta_add_le_add_two_mul {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hmono : MonotoneOn η (Set.Ioi 0)) (hω : IsModulus ω)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (hge : η x / 2 ≤ h) :
    omegaEta η ω (x + h) ≤ omegaEta η ω x + 2 * (h * ω (η x) / η x) := by
  have hηx_pos : 0 < η x := hη x hx
  have hr_pos : 0 < h / η x := div_pos hh hηx_pos
  let m : ℕ := ⌈h / η x⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr hr_pos
  have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hr_le_m : h / η x ≤ (m : ℝ) := Nat.le_ceil (h / η x)
  have hstep_le : h / (m : ℝ) ≤ η x := by
    rw [div_le_iff₀ hm_cast_pos]
    have hmul := (div_le_iff₀ hηx_pos).mp hr_le_m
    linarith
  have hm_le_two : (m : ℝ) ≤ 2 * (h / η x) := by
    rcases Nat.eq_or_lt_of_le hm_pos with hm1 | hm2
    · rw [← hm1]
      have h1 : (1 : ℝ) ≤ 2 * (h / η x) := by
        have h2 : η x ≤ 2 * h := by linarith
        rw [show (2 : ℝ) * (h / η x) = (2 * h) / η x by ring, le_div_iff₀ hηx_pos]
        linarith
      simpa using h1
    · have hsub_lt : ((m - 1 : ℕ) : ℝ) < h / η x :=
        Nat.lt_ceil.mp (Nat.sub_lt hm_pos zero_lt_one)
      rw [Nat.cast_sub hm_pos, Nat.cast_one] at hsub_lt
      have hm2_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
  let q : Fin (m + 1) → ℝ := fun i ↦ (i.1 : ℝ) * (h / (m : ℝ))
  have hq0 : q 0 = 0 := by simp [q]
  have hqm : q (Fin.last m) = h := by
    dsimp only [q, Fin.val_last]
    exact mul_div_cancel₀ h hm_cast_pos.ne'
  have hq_strict : StrictMono q := by
    intro i j hij
    dsimp only [q]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (div_pos hh hm_cast_pos)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, p, hn, hp, hp0, hpn, hp_lt⟩ := exists_partition_omegaEtaSum_lt η ω hx hε
  have hcat_le : omegaEta η ω (x + h) ≤ omegaEtaSum η ω (concatPartition p q) := by
    refine omegaEta_le_sum η hω (Nat.add_pos_left hn m)
      (concatPartition_strictMono hp hq_strict hq0) ?_ ?_
    · rw [concatPartition_zero, hp0]
    · rw [concatPartition_last p q hm_pos, hpn, hqm]
  have hsecond_le :
      ∑ i : Fin m,
          max 1 ((q i.succ - q i.castSucc) / η (p (Fin.last n) + q i.succ)) *
            ω (q i.succ - q i.castSucc) ≤
        (m : ℝ) * ω (η x) := by
    calc
      ∑ i : Fin m,
          max 1 ((q i.succ - q i.castSucc) / η (p (Fin.last n) + q i.succ)) *
            ω (q i.succ - q i.castSucc)
          ≤ ∑ _i : Fin m, ω (η x) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hdiff : q i.succ - q i.castSucc = h / (m : ℝ) := by
              dsimp only [q, Fin.val_succ, Fin.val_castSucc]
              push_cast
              ring
            have hqi_pos : 0 < q i.succ := by
              rw [← hq0]
              exact hq_strict (Fin.succ_pos i)
            have hη_le : η x ≤ η (p (Fin.last n) + q i.succ) := by
              rw [hpn]
              exact hmono hx (add_pos hx hqi_pos) (by linarith)
            have hη_pos : 0 < η (p (Fin.last n) + q i.succ) := lt_of_lt_of_le hηx_pos hη_le
            have hdiv_le_one :
                (q i.succ - q i.castSucc) / η (p (Fin.last n) + q i.succ) ≤ 1 := by
              rw [hdiff, div_le_one hη_pos]
              exact hstep_le.trans hη_le
            rw [max_eq_left hdiv_le_one, one_mul, hdiff]
            exact hω.mono (div_nonneg hh.le hm_cast_pos.le) hηx_pos.le hstep_le
      _ = (m : ℝ) * ω (η x) := by simp
  have hmω_le : (m : ℝ) * ω (η x) ≤ 2 * (h * ω (η x) / η x) := by
    calc
      (m : ℝ) * ω (η x) ≤ (2 * (h / η x)) * ω (η x) :=
        mul_le_mul_of_nonneg_right hm_le_two (hω.nonneg hηx_pos.le)
      _ = 2 * (h * ω (η x) / η x) := by ring
  rw [omegaEtaSum_concatPartition η ω p q hq0] at hcat_le
  linarith

end IncrementEstimates

end Papers.arxiv_2403_14901
