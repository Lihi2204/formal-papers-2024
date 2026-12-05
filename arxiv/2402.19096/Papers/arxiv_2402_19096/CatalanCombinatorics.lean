module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v1), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Perturbation Term-Counting Combinatorics and Catalan Series Convergence

Combinatorial enumeration of perturbative symbol monomials and Catalan generating-function
convergence bounds for `arXiv:2402.19096v1` (*"Structural Stability Hypothesis of Dual Unitary
Quantum Chaos"*).

## Main declarations
- `posCompositions`: list of all compositions of `m : ℕ` into positive integers.
- `pertTermCount`: order-`n` perturbative term count `𝒩_n` (Eq. `eq:Nkalt`).
- `compTermCount`: composition multiplicity `#_{k₁,...,k_ℓ}` (Eqs. 1063–1067).
- `pertTermCount_recurrence_raw`, `pertTermCount_recurrence`, `pertTermCount_eq_catalan`,
  `mul_pertTermCount_eq_centralBinom`: recurrence relations and Catalan / central-binomial
  identities `𝒩_{n+1} = C_n = (2n choose n) / (n + 1)` (Eqs. 1071–1075).
- `catalan_le_four_pow`, `catalan_partial_sum_le`, `catalan_summable`, `catalan_tsum_le`,
  `catalan_tsum_eq`, `catalan_bound_of_exp_decay`: partial-sum monotonicity, exact Catalan
  generating function, and exponentially decaying eigenvalue-perturbation bound (Eqs. 1080–1091).

## Source correspondence
- `arxiv_draft_1.tex` (`arXiv:2402.19096v1`), Sec. 4
  (`sec:pertubationtheory`, Eqs. `eq:lambdanboundmod`–`eq:eigenvalueapprox`, lines 1046–1092).
- Source note (line 1069): the prose states `𝒩_3 = 3`, whereas Eqs. `eq:lambda1`, `eq:Nkalt`,
  and `1071–1075` give `𝒩_3 = 2 = C_2` (`pertTermCount_three`).
-/

public section

namespace Papers.arxiv_2402_19096

open Finset

/-! ## Compositions and Perturbation Term-Counting (`𝒩_n`) -/

/-- All compositions of `m : ℕ` into positive integers, i.e., lists `[k₁, ..., k_ℓ]` with
`1 ≤ k_j` for each entry and sum equal to `m`. -/
def posCompositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 =>
    (List.finRange (m + 1)).flatMap fun r ↦
      (posCompositions r.1).map fun ks ↦ ks ++ [m + 1 - r.1]
termination_by m => m
decreasing_by exact r.isLt

@[simp]
lemma posCompositions_zero : posCompositions 0 = [[]] := by
  rw [posCompositions]

lemma posCompositions_succ (m : ℕ) :
    posCompositions (m + 1) =
      (List.finRange (m + 1)).flatMap fun r ↦
        (posCompositions r.1).map fun ks ↦ ks ++ [m + 1 - r.1] := by
  rw [posCompositions]

lemma posCompositions_one : posCompositions 1 = [[1]] := by
  rw [posCompositions_succ 0, List.finRange_succ, List.finRange_zero]
  simp

lemma mem_posCompositions_iff (m : ℕ) (ks : List ℕ) :
    ks ∈ posCompositions m ↔ (∀ k ∈ ks, 1 ≤ k) ∧ ks.sum = m := by
  induction m using Nat.strongRecOn generalizing ks with
  | ind m ih =>
    cases m with
    | zero =>
      rw [posCompositions_zero, List.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨hpos, hsum⟩
        cases ks with
        | nil => rfl
        | cons a l =>
          have ha := hpos a (by simp)
          simp only [List.sum_cons] at hsum
          omega
    | succ d =>
      rw [posCompositions_succ, List.mem_flatMap]
      constructor
      · rintro ⟨r, _, hr⟩
        rw [List.mem_map] at hr
        rcases hr with ⟨ks₀, hks₀, rfl⟩
        have hih := (ih r.1 r.isLt ks₀).mp hks₀
        refine ⟨fun k hk ↦ ?_, ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hk
          rcases hk with hk | rfl
          · exact hih.1 k hk
          · omega
        · simp only [List.sum_append, List.sum_singleton, hih.2]
          omega
      · rintro ⟨hpos, hsum⟩
        have hne : ks ≠ [] := by
          intro hnil
          subst hnil
          simp at hsum
        have hsplit := (List.dropLast_append_getLast hne).symm
        set p := ks.getLast hne
        set ks₀ := ks.dropLast
        have hp_mem : p ∈ ks := List.getLast_mem hne
        have hp : 1 ≤ p := hpos p hp_mem
        have hsum_split : ks₀.sum + p = d + 1 := by
          have := congrArg List.sum hsplit
          simpa [List.sum_append, List.sum_singleton] using this.symm.trans hsum
        have hr_lt : ks₀.sum < d + 1 := by omega
        refine ⟨⟨ks₀.sum, hr_lt⟩, List.mem_finRange _, ?_⟩
        rw [List.mem_map]
        refine ⟨ks₀, (ih ks₀.sum hr_lt ks₀).mpr ⟨fun k hk ↦ ?_, rfl⟩, ?_⟩
        · exact hpos k (hsplit ▸ List.mem_append_left _ hk)
        · have hp_eq : d + 1 - ks₀.sum = p := by omega
          rw [hp_eq]
          exact hsplit.symm

lemma posCompositions_nodup (m : ℕ) : (posCompositions m).Nodup := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      rw [posCompositions_zero]
      exact List.nodup_singleton []
    | succ d =>
      rw [posCompositions_succ, List.nodup_flatMap]
      refine ⟨fun r _ ↦ (ih r.1 r.isLt).map (fun ks₁ ks₂ h ↦ ?_), ?_⟩
      · exact (List.append_left_inj [d + 1 - r.1]).mp h
      · rw [List.pairwise_iff_forall_sublist]
        refine fun {r₁ r₂} hsub ↦ ?_
        have hne : r₁ ≠ r₂ := by
          have hnd : (List.finRange (d + 1)).Nodup := List.nodup_finRange (d + 1)
          rw [List.nodup_iff_pairwise_ne] at hnd
          exact (List.pairwise_iff_forall_sublist.mp hnd) hsub
        intro ks hks₁ hks₂
        rw [List.mem_map] at hks₁ hks₂
        rcases hks₁ with ⟨ks₁, _, h₁⟩
        rcases hks₂ with ⟨ks₂, _, h₂⟩
        have hrev := congrArg List.reverse (h₁.trans h₂.symm)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons.injEq] at hrev
        have hlast := hrev.1
        have hr1 : r₁.1 ≤ d := Nat.lt_succ_iff.mp r₁.isLt
        have hr2 : r₂.1 ≤ d := Nat.lt_succ_iff.mp r₂.isLt
        apply hne
        ext
        omega

private def stepFactorWith (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 1 then f 1 + 1 else f k

private def compCountWith (f : ℕ → ℕ) (ks : List ℕ) : ℕ :=
  (ks.map (stepFactorWith f)).prod

/-- Order-`n` perturbative term count `𝒩_n` (Eq. `eq:Nkalt`, lines 1056–1072):
`𝒩_0 = 0`, `𝒩_1 = 1`, `𝒩_2 = 1`, and for `n ≥ 3`,
`𝒩_n = ∑_{k₁ + ... + k_ℓ = n - 2} #_{k₁,...,k_ℓ}`. -/
def pertTermCount : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 =>
    ((posCompositions (n + 1)).map
      (compCountWith (fun k ↦ if k < n + 3 then pertTermCount k else 0))).sum
termination_by n => n
decreasing_by omega

@[simp]
lemma pertTermCount_zero : pertTermCount 0 = 0 := by rw [pertTermCount]

@[simp]
lemma pertTermCount_one : pertTermCount 1 = 1 := by rw [pertTermCount]

@[simp]
lemma pertTermCount_two : pertTermCount 2 = 1 := by rw [pertTermCount]

/-- Composition multiplicity `#_{k₁,...,k_ℓ}` from Eqs. 1063–1067, counting terms in the
expansion of `⟨1 | \bar{T}_ε G K_{k₁} G ... K_{k_ℓ} G \bar{T}_ε | 1⟩`. -/
def compTermCount (ks : List ℕ) : ℕ :=
  (ks.map fun k ↦ if k = 1 then pertTermCount 1 + 1 else pertTermCount k).prod

lemma compTermCount_def (ks : List ℕ) :
    compTermCount ks =
      (ks.map fun k ↦ if k = 1 then pertTermCount 1 + 1 else pertTermCount k).prod := by
  rfl

@[simp]
lemma compTermCount_nil : compTermCount [] = 1 := by
  simp [compTermCount]

@[simp]
lemma compTermCount_singleton (k : ℕ) :
    compTermCount [k] = if k = 1 then pertTermCount 1 + 1 else pertTermCount k := by
  simp [compTermCount]

lemma compTermCount_cons (k : ℕ) (ks : List ℕ) :
    compTermCount (k :: ks) =
      (if k = 1 then pertTermCount 1 + 1 else pertTermCount k) * compTermCount ks := by
  simp [compTermCount]

lemma compTermCount_append (ks₁ ks₂ : List ℕ) :
    compTermCount (ks₁ ++ ks₂) = compTermCount ks₁ * compTermCount ks₂ := by
  simp [compTermCount]

lemma compTermCount_append_singleton (ks : List ℕ) (k : ℕ) :
    compTermCount (ks ++ [k]) =
      compTermCount ks * (if k = 1 then pertTermCount 1 + 1 else pertTermCount k) := by
  simp [compTermCount_append]

private lemma compCountWith_eq_compTermCount {n : ℕ} {ks : List ℕ}
    (hks : ks ∈ posCompositions (n + 1)) :
    compCountWith (fun k ↦ if k < n + 3 then pertTermCount k else 0) ks =
      compTermCount ks := by
  have hsum := ((mem_posCompositions_iff (n + 1) ks).mp hks).2
  unfold compCountWith compTermCount stepFactorWith
  congr 1
  refine List.map_congr_left fun k hk ↦ ?_
  have hk_le : k ≤ n + 1 := hsum ▸ List.le_sum_of_mem hk
  have h1 : 1 < n + 3 := by omega
  have hk3 : k < n + 3 := by omega
  simp [h1, hk3]

lemma pertTermCount_eq_sum (n : ℕ) (hn : 3 ≤ n) :
    pertTermCount n = ((posCompositions (n - 2)).map compTermCount).sum := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pertTermCount]
  have hsub : m + 3 - 2 = m + 1 := by omega
  rw [hsub]
  congr 1
  exact List.map_congr_left fun ks hks ↦ compCountWith_eq_compTermCount hks

/-- Note: line 1069 of `arxiv_draft_1.tex` misprints `𝒩_3 = 3`; Eqs. `eq:lambda1`, `eq:Nkalt`,
and `1071–1075` give `𝒩_3 = 2 = C_2`. -/
lemma pertTermCount_three : pertTermCount 3 = 2 := by
  rw [pertTermCount_eq_sum 3 (by decide), show 3 - 2 = 1 by rfl, posCompositions_one]
  simp

private lemma sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x ↦ ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma sum_map_mul_const {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x ↦ f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, add_mul]

/-- Raw recurrence relation for `𝒩_n` (Eq. 1071a, `n ≥ 4`). -/
theorem pertTermCount_recurrence_raw (n : ℕ) (hn : 4 ≤ n) :
    pertTermCount n = pertTermCount (n - 2) +
      ∑ p ∈ Finset.Icc 1 (n - 3),
        (pertTermCount p + if p = 1 then 1 else 0) * pertTermCount (n - p) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pertTermCount_eq_sum (d + 4) (by omega)]
  have hsub2 : d + 4 - 2 = (d + 1) + 1 := by omega
  rw [hsub2, posCompositions_succ (d + 1), sum_map_flatMap]
  have hstep : ∀ (r : Fin (d + 2)),
      (((posCompositions r.1).map fun ks ↦ ks ++ [d + 1 + 1 - r.1]).map compTermCount).sum =
        (pertTermCount (d + 2 - r.1) + if d + 2 - r.1 = 1 then 1 else 0) *
          ((posCompositions r.1).map compTermCount).sum := by
    intro r
    rw [List.map_map]
    simp only [Function.comp_def, compTermCount_append_singleton, sum_map_mul_const]
    have hfac : (if d + 1 + 1 - r.1 = 1 then pertTermCount 1 + 1
          else pertTermCount (d + 1 + 1 - r.1)) =
        pertTermCount (d + 2 - r.1) + if d + 2 - r.1 = 1 then 1 else 0 := by
      have h1 : d + 1 + 1 - r.1 = d + 2 - r.1 := by omega
      rw [h1]
      split_ifs with h
      · rw [h]
      · simp
    rw [hfac, mul_comm]
  have hmap : ((List.finRange (d + 2)).map fun r ↦
      (((posCompositions r.1).map fun ks ↦ ks ++ [d + 1 + 1 - r.1]).map compTermCount).sum) =
      (List.finRange (d + 2)).map fun r ↦
        (pertTermCount (d + 2 - r.1) + if d + 2 - r.1 = 1 then 1 else 0) *
          ((posCompositions r.1).map compTermCount).sum :=
    List.map_congr_left fun r _ ↦ hstep r
  rw [hmap, ← Fin.sum_univ_def, Fin.sum_univ_succ]
  have hzero : (pertTermCount (d + 2 - (0 : Fin (d + 2)).1) +
      if d + 2 - (0 : Fin (d + 2)).1 = 1 then 1 else 0) *
      ((posCompositions (0 : Fin (d + 2)).1).map compTermCount).sum =
      pertTermCount (d + 4 - 2) := by
    simp only [Fin.val_zero, Nat.sub_zero, posCompositions_zero, List.map_cons, List.map_nil,
      compTermCount_nil, List.sum_cons, List.sum_nil, add_zero, mul_one]
    have hne : d + 2 ≠ 1 := by omega
    simp [hne, show d + 4 - 2 = d + 2 by omega]
  rw [hzero]
  congr 1
  refine Finset.sum_bij (fun (k : Fin (d + 1)) _ ↦ d + 1 - k.1)
    (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun k₁ _ k₂ _ h ↦ ?_)
    (fun p hp ↦ ⟨⟨d + 1 - p, by rw [Finset.mem_Icc] at hp; omega⟩, Finset.mem_univ _, by
      dsimp only
      rw [Finset.mem_Icc] at hp
      omega⟩)
    (fun k _ ↦ ?_)
  · ext; omega
  · have hge3 : 3 ≤ k.1 + 3 := by omega
    have heq := pertTermCount_eq_sum (k.1 + 3) hge3
    have hksub : k.1 + 3 - 2 = k.1 + 1 := by omega
    rw [hksub] at heq
    have hd1 : d + 2 - (k.1 + 1) = d + 1 - k.1 := by omega
    have hd2 : d + 4 - (d + 1 - k.1) = k.1 + 3 := by omega
    rw [Fin.val_succ, hd1, hd2, ← heq]

/-- Catalan recurrence relation for `𝒩_n` (Eq. 1071b, `n ≥ 2`). -/
theorem pertTermCount_recurrence (n : ℕ) (hn : 2 ≤ n) :
    pertTermCount n =
      ∑ p ∈ Finset.Icc 1 (n - 1), pertTermCount p * pertTermCount (n - p) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
    · rw [pertTermCount_three]
      have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      simp
    · rw [pertTermCount_recurrence_raw n hn4]
      have hsplit : ∑ p ∈ Finset.Icc 1 (n - 3),
          (pertTermCount p + if p = 1 then 1 else 0) * pertTermCount (n - p) =
          (∑ p ∈ Finset.Icc 1 (n - 3), pertTermCount p * pertTermCount (n - p)) +
            pertTermCount (n - 1) := by
        have hadd : ∀ p ∈ Finset.Icc 1 (n - 3),
            (pertTermCount p + if p = 1 then 1 else 0) * pertTermCount (n - p) =
              pertTermCount p * pertTermCount (n - p) +
                if p = 1 then pertTermCount (n - 1) else 0 := by
          intro p _
          split_ifs with hp
          · subst hp; ring
          · simp
        rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq']
        have h1 : 1 ∈ Finset.Icc 1 (n - 3) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        simp [h1]
      rw [hsplit]
      have hset1 : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
        ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hset2 : Finset.Icc 1 (n - 2) = insert (n - 2) (Finset.Icc 1 (n - 3)) := by
        ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem1 : n - 1 ∉ Finset.Icc 1 (n - 2) := by simp; omega
      have hmem2 : n - 2 ∉ Finset.Icc 1 (n - 3) := by simp; omega
      rw [hset1, Finset.sum_insert hmem1, hset2, Finset.sum_insert hmem2]
      have ha : n - (n - 1) = 1 := by omega
      have hb : n - (n - 2) = 2 := by omega
      rw [ha, hb, pertTermCount_one, pertTermCount_two, mul_one, mul_one]
      ring

/-- Identification of the perturbation term count `𝒩_{n+1}` with the `n`-th Catalan number `C_n`
(Eq. 1075). -/
theorem pertTermCount_eq_catalan (n : ℕ) : pertTermCount (n + 1) = catalan n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hcat : (∑ i : Fin m.succ, catalan i * catalan (m - i)) =
          ∑ i ∈ Finset.range (m + 1), catalan i * catalan (m - i) :=
        Fin.sum_univ_eq_sum_range (fun i ↦ catalan i * catalan (m - i)) (m + 1)
      rw [pertTermCount_recurrence (m + 2) (by omega), catalan_succ m, hcat]
      refine Finset.sum_bij (fun p _ ↦ p - 1) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_Icc] at hp
        exact Finset.mem_range.mpr (by omega)
      · intro p₁ hp₁ p₂ hp₂ h
        rw [Finset.mem_Icc] at hp₁ hp₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro p hp
        rw [Finset.mem_Icc] at hp
        have h1 : p - 1 < m + 1 := by omega
        have h2 : m - (p - 1) < m + 1 := by omega
        have hp1 : pertTermCount p = pertTermCount (p - 1 + 1) := by congr 1; omega
        have hp2 : pertTermCount (m + 2 - p) = pertTermCount (m - (p - 1) + 1) := by
          congr 1; omega
        rw [hp1, hp2, ih (p - 1) h1, ih (m - (p - 1)) h2]

/-- Central-binomial formula `(n + 1) * 𝒩_{n+1} = (2n choose n)` (Eq. 1075). -/
theorem mul_pertTermCount_eq_centralBinom (n : ℕ) :
    (n + 1) * pertTermCount (n + 1) = (2 * n).choose n := by
  rw [pertTermCount_eq_catalan, succ_mul_catalan_eq_centralBinom,
    Nat.centralBinom_eq_two_mul_choose]

/-! ## Catalan Bounds, Power Series Convergence, and Exponential Decay Bound -/

theorem mul_catalan_le_four_pow (n : ℕ) : (n + 1) * catalan n ≤ 4 ^ n := by
  rw [succ_mul_catalan_eq_centralBinom]
  exact Nat.centralBinom_le_four_pow n

theorem catalan_le_four_pow_div (n : ℕ) : catalan n ≤ 4 ^ n / (n + 1) :=
  (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr
    (by rw [mul_comm]; exact mul_catalan_le_four_pow n)

theorem catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n :=
  le_trans (Nat.le_mul_of_pos_left (catalan n) (Nat.succ_pos n)) (mul_catalan_le_four_pow n)

private lemma catalanRoot_nonneg {z : ℝ} (hz0 : 0 ≤ z) :
    0 ≤ (1 - Real.sqrt (1 - 4 * z)) / 2 := by
  have hle : Real.sqrt (1 - 4 * z) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  linarith

private lemma catalanRoot_sq {z : ℝ} (hz1 : z ≤ 1 / 4) :
    z + ((1 - Real.sqrt (1 - 4 * z)) / 2) ^ 2 = (1 - Real.sqrt (1 - 4 * z)) / 2 := by
  have hsq : Real.sqrt (1 - 4 * z) ^ 2 = 1 - 4 * z := Real.sq_sqrt (by linarith)
  calc
    z + ((1 - Real.sqrt (1 - 4 * z)) / 2) ^ 2
        = z + (1 - 2 * Real.sqrt (1 - 4 * z) + Real.sqrt (1 - 4 * z) ^ 2) / 4 := by ring
    _ = z + (1 - 2 * Real.sqrt (1 - 4 * z) + (1 - 4 * z)) / 4 := by rw [hsq]
    _ = (1 - Real.sqrt (1 - 4 * z)) / 2 := by ring

/-- Partial sums of the Catalan generating series are uniformly bounded by `(1 - √(1 - 4z)) / 2`
for `0 ≤ z ≤ 1 / 4`. -/
theorem catalan_partial_sum_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 4) (N : ℕ) :
    ∑ n ∈ Finset.range N, (catalan n : ℝ) * z ^ (n + 1) ≤
      (1 - Real.sqrt (1 - 4 * z)) / 2 := by
  set a : ℕ → ℝ := fun n ↦ (catalan n : ℝ) * z ^ (n + 1)
  set r : ℝ := (1 - Real.sqrt (1 - 4 * z)) / 2
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦ by positivity
  have hr_nonneg : 0 ≤ r := catalanRoot_nonneg hz0
  have hr_quad : z + r ^ 2 = r := catalanRoot_sq hz1
  induction N with
  | zero => simpa using hr_nonneg
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have ha0 : a 0 = z := by simp [a]
    have htail : ∑ m ∈ Finset.range N, a (m + 1) ≤
        (∑ n ∈ Finset.range N, a n) * (∑ n ∈ Finset.range N, a n) := by
      have hm_eq : ∀ m : ℕ,
          a (m + 1) = ∑ ij ∈ Finset.antidiagonal m, a ij.1 * a ij.2 := by
        intro m
        simp only [a, catalan_succ' m, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        rw [Finset.mem_antidiagonal] at hij
        have hpow : z ^ (m + 2) = z ^ (ij.1 + 1) * z ^ (ij.2 + 1) := by
          rw [← pow_add, show ij.1 + 1 + (ij.2 + 1) = m + 2 by omega]
        rw [hpow]
        ring
      rw [Finset.sum_congr rfl fun m _ ↦ hm_eq m]
      have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
        intro m₁ _ m₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro ij h1 h2
        rw [Finset.mem_antidiagonal] at h1 h2
        exact hne (h1.symm.trans h2)
      rw [← Finset.sum_biUnion hdisj, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro ij hij
        rw [Finset.mem_biUnion] at hij
        rcases hij with ⟨m, hm, hijm⟩
        rw [Finset.mem_range] at hm
        rw [Finset.mem_antidiagonal] at hijm
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩
      · intro ij _ _
        exact mul_nonneg (ha_nonneg ij.1) (ha_nonneg ij.2)
    have hS_nonneg : 0 ≤ ∑ n ∈ Finset.range N, a n := Finset.sum_nonneg fun n _ ↦ ha_nonneg n
    have hsq : (∑ n ∈ Finset.range N, a n) * (∑ n ∈ Finset.range N, a n) ≤ r ^ 2 := by
      nlinarith
    linarith [ha0, htail, hsq, hr_quad]

/-- Summability of the Catalan generating series on `0 ≤ z ≤ 1 / 4`. -/
theorem catalan_summable {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 4) :
    Summable (fun n : ℕ ↦ (catalan n : ℝ) * z ^ (n + 1)) :=
  summable_of_sum_range_le (fun n ↦ by positivity) (catalan_partial_sum_le hz0 hz1)

/-- Summability of the Catalan generating series on the closed interval `|z| ≤ 1 / 4`. -/
theorem catalan_summable_of_abs_le {z : ℝ} (hz : |z| ≤ 1 / 4) :
    Summable (fun n : ℕ ↦ (catalan n : ℝ) * z ^ (n + 1)) := by
  have hnorm : Summable (fun n : ℕ ↦ ‖(catalan n : ℝ) * z ^ (n + 1)‖) := by
    have heq : (fun n : ℕ ↦ ‖(catalan n : ℝ) * z ^ (n + 1)‖) =
        fun n : ℕ ↦ (catalan n : ℝ) * |z| ^ (n + 1) := by
      ext n
      simp
    rw [heq]
    exact catalan_summable (abs_nonneg z) hz
  exact hnorm.of_norm

/-- Exact upper bound on the Catalan generating series for `0 ≤ z ≤ 1 / 4`. -/
theorem catalan_tsum_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 4) :
    ∑' n : ℕ, (catalan n : ℝ) * z ^ (n + 1) ≤ (1 - Real.sqrt (1 - 4 * z)) / 2 :=
  Real.tsum_le_of_sum_range_le (fun n ↦ by positivity) (catalan_partial_sum_le hz0 hz1)

/-- Uniform bound `∑' n, C_n z^{n+1} ≤ 1 / 2` for `0 ≤ z ≤ 1 / 4`. -/
theorem catalan_tsum_le_half {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 4) :
    ∑' n : ℕ, (catalan n : ℝ) * z ^ (n + 1) ≤ 1 / 2 := by
  have hsqrt : 0 ≤ Real.sqrt (1 - 4 * z) := Real.sqrt_nonneg _
  linarith [catalan_tsum_le hz0 hz1]

/-- Exact Catalan generating function `∑' n, C_n z^{n+1} = (1 - √(1 - 4z)) / 2` for
`|z| ≤ 1 / 4`. -/
theorem catalan_tsum_eq_of_abs_le {z : ℝ} (hz : |z| ≤ 1 / 4) :
    ∑' n : ℕ, (catalan n : ℝ) * z ^ (n + 1) = (1 - Real.sqrt (1 - 4 * z)) / 2 := by
  set a : ℕ → ℝ := fun n ↦ (catalan n : ℝ) * z ^ (n + 1)
  have hnorm : Summable (fun n : ℕ ↦ ‖a n‖) := by
    have heq : (fun n : ℕ ↦ ‖a n‖) = fun n : ℕ ↦ (catalan n : ℝ) * |z| ^ (n + 1) := by
      ext n
      simp [a]
    rw [heq]
    exact catalan_summable (abs_nonneg z) hz
  have ha : Summable a := hnorm.of_norm
  set f : ℝ := ∑' n : ℕ, a n
  have hprod : f * f = ∑' m : ℕ, ∑ k ∈ Finset.range (m + 1), a k * a (m - k) :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm hnorm
  have hconv : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), a k * a (m - k) = a (m + 1) := by
    intro m
    have hterm : ∀ k ∈ Finset.range (m + 1),
        a k * a (m - k) = ((catalan k * catalan (m - k) : ℕ) : ℝ) * z ^ (m + 2) := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [a, Nat.cast_mul]
      have hpow : z ^ (k + 1) * z ^ (m - k + 1) = z ^ (m + 2) := by
        rw [← pow_add, show k + 1 + (m - k + 1) = m + 2 by omega]
      calc
        (catalan k : ℝ) * z ^ (k + 1) * ((catalan (m - k) : ℝ) * z ^ (m - k + 1))
            = (catalan k : ℝ) * (catalan (m - k) : ℝ) * (z ^ (k + 1) * z ^ (m - k + 1)) := by
          ring
        _ = (catalan k : ℝ) * (catalan (m - k) : ℝ) * z ^ (m + 2) := by rw [hpow]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ catalan k * catalan (m - k)) (m + 1),
      ← catalan_succ m]
  have htail : f = a 0 + ∑' m : ℕ, a (m + 1) := by
    have hshift := ha.sum_add_tsum_nat_add 1
    simpa [f, Finset.sum_range_one] using hshift.symm
  have hquad : f = z + f * f := by
    have ha0 : a 0 = z := by simp [a]
    calc
      f = a 0 + ∑' m : ℕ, a (m + 1) := htail
      _ = z + ∑' m : ℕ, ∑ k ∈ Finset.range (m + 1), a k * a (m - k) := by
        rw [ha0]; congr 1; exact tsum_congr fun m ↦ (hconv m).symm
      _ = z + f * f := by rw [hprod]
  have hf_le : f ≤ 1 / 2 := by
    have hnorm_le : ‖f‖ ≤ ∑' n : ℕ, ‖a n‖ := norm_tsum_le_tsum_norm hnorm
    have htsum_eq : ∑' n : ℕ, ‖a n‖ = ∑' n : ℕ, (catalan n : ℝ) * |z| ^ (n + 1) := by
      refine tsum_congr fun n ↦ ?_
      simp [a]
    have hhalf : ∑' n : ℕ, (catalan n : ℝ) * |z| ^ (n + 1) ≤ 1 / 2 :=
      catalan_tsum_le_half (abs_nonneg z) hz
    have hf_abs : f ≤ ‖f‖ := le_abs_self f
    linarith
  have hz_bound : 0 ≤ 1 - 4 * z := by
    have := (abs_le.mp hz).2
    linarith
  have hsq : (1 - 2 * f) ^ 2 = (Real.sqrt (1 - 4 * z)) ^ 2 := by
    rw [Real.sq_sqrt hz_bound]
    nlinarith [hquad]
  have hbranch : 1 - 2 * f = Real.sqrt (1 - 4 * z) :=
    (sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg _)).mp hsq
  linarith

/-- Exact Catalan generating function `∑' n, C_n z^{n+1} = (1 - √(1 - 4z)) / 2` for
`0 ≤ z ≤ 1 / 4`. -/
theorem catalan_tsum_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 4) :
    ∑' n : ℕ, (catalan n : ℝ) * z ^ (n + 1) = (1 - Real.sqrt (1 - 4 * z)) / 2 :=
  catalan_tsum_eq_of_abs_le (abs_le.mpr ⟨by linarith, hz1⟩)

/-- Perturbation-series convergence and exponential decay bound (Eqs. 1080–1091):
if `0 ≤ x ≤ ε ≤ exp(-(α + γ)) / 4` and
`‖c_{n+1}‖ ≤ exp(-α - β(t - t₀)) exp((α + γ)(n + 1)) 𝒩_{n+1}`,
then `∑' n, x^{n+1} c_{n+1}` is absolutely summable and bounded in norm by
`(exp(-α + β t₀) / 2) * exp(-β t)`. -/
theorem catalan_bound_of_exp_decay
    {α β γ t₀ x ε t : ℝ} {c : ℕ → ℂ}
    (hx0 : 0 ≤ x) (hxε : x ≤ ε) (hε : ε ≤ Real.exp (-(α + γ)) / 4)
    (hc : ∀ n : ℕ, ‖c (n + 1)‖ ≤
      Real.exp (-α - β * (t - t₀)) * Real.exp ((α + γ) * (n + 1 : ℝ)) *
        (pertTermCount (n + 1) : ℝ)) :
    Summable (fun n : ℕ ↦ ‖(x ^ (n + 1) : ℝ) • c (n + 1)‖) ∧
      ‖∑' n : ℕ, (x ^ (n + 1) : ℝ) • c (n + 1)‖ ≤
        (Real.exp (-α + β * t₀) / 2) * Real.exp (-β * t) := by
  set z : ℝ := x * Real.exp (α + γ)
  have hz0 : 0 ≤ z := mul_nonneg hx0 (Real.exp_pos _).le
  have hz1 : z ≤ 1 / 4 := by
    have hx_bound : x ≤ Real.exp (-(α + γ)) / 4 := hxε.trans hε
    calc
      z = x * Real.exp (α + γ) := rfl
      _ ≤ (Real.exp (-(α + γ)) / 4) * Real.exp (α + γ) :=
        mul_le_mul_of_nonneg_right hx_bound (Real.exp_pos _).le
      _ = (Real.exp (-(α + γ)) * Real.exp (α + γ)) / 4 := by ring
      _ = 1 / 4 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hterm : ∀ n : ℕ, ‖(x ^ (n + 1) : ℝ) • c (n + 1)‖ ≤
      Real.exp (-α - β * (t - t₀)) * ((catalan n : ℝ) * z ^ (n + 1)) := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hx0 (n + 1))]
    have hcn := hc n
    rw [pertTermCount_eq_catalan n] at hcn
    have hexp_pow : Real.exp ((α + γ) * (n + 1 : ℝ)) = (Real.exp (α + γ)) ^ (n + 1) := by
      rw [← Nat.cast_add_one, mul_comm, Real.exp_nat_mul]
    calc
      x ^ (n + 1) * ‖c (n + 1)‖
          ≤ x ^ (n + 1) * (Real.exp (-α - β * (t - t₀)) *
              Real.exp ((α + γ) * (n + 1 : ℝ)) * (catalan n : ℝ)) :=
        mul_le_mul_of_nonneg_left hcn (pow_nonneg hx0 _)
      _ = Real.exp (-α - β * (t - t₀)) *
            ((catalan n : ℝ) * (x ^ (n + 1) * (Real.exp (α + γ)) ^ (n + 1))) := by
        rw [hexp_pow]; ring
      _ = Real.exp (-α - β * (t - t₀)) * ((catalan n : ℝ) * z ^ (n + 1)) := by
        rw [← mul_pow]
  have hmaj : Summable (fun n : ℕ ↦
      Real.exp (-α - β * (t - t₀)) * ((catalan n : ℝ) * z ^ (n + 1))) :=
    (catalan_summable hz0 hz1).mul_left _
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖(x ^ (n + 1) : ℝ) • c (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj
  refine ⟨hnorm_sum, ?_⟩
  have htsum_norm : ‖∑' n : ℕ, (x ^ (n + 1) : ℝ) • c (n + 1)‖ ≤
      ∑' n : ℕ, ‖(x ^ (n + 1) : ℝ) • c (n + 1)‖ :=
    norm_tsum_le_tsum_norm hnorm_sum
  have htsum_maj : ∑' n : ℕ, ‖(x ^ (n + 1) : ℝ) • c (n + 1)‖ ≤
      ∑' n : ℕ, Real.exp (-α - β * (t - t₀)) * ((catalan n : ℝ) * z ^ (n + 1)) :=
    hnorm_sum.tsum_le_tsum hterm hmaj
  have htsum_pull :
      ∑' n : ℕ, Real.exp (-α - β * (t - t₀)) * ((catalan n : ℝ) * z ^ (n + 1)) =
        Real.exp (-α - β * (t - t₀)) * ∑' n : ℕ, (catalan n : ℝ) * z ^ (n + 1) :=
    tsum_mul_left
  have htsum_half :
      Real.exp (-α - β * (t - t₀)) * ∑' n : ℕ, (catalan n : ℝ) * z ^ (n + 1) ≤
        Real.exp (-α - β * (t - t₀)) * (1 / 2) :=
    mul_le_mul_of_nonneg_left (catalan_tsum_le_half hz0 hz1) (Real.exp_pos _).le
  have hexp_split : Real.exp (-α - β * (t - t₀)) * (1 / 2) =
      (Real.exp (-α + β * t₀) / 2) * Real.exp (-β * t) := by
    have hexp_eq : Real.exp (-α - β * (t - t₀)) =
        Real.exp (-α + β * t₀) * Real.exp (-β * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_eq]
    ring
  linarith [htsum_norm, htsum_maj, htsum_pull, htsum_half, hexp_split]

end Papers.arxiv_2402_19096
