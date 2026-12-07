module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kapil Goswami, Gagan Anekonda Veereshi,
   Peter Schmelcher, Rick Mukherjee, "Solving The Travelling Salesman Problem Using A Single
   Qubit", arXiv:2407.17207v1, https://arxiv.org/abs/2407.17207, DOI:
   https://doi.org/10.1088/2058-9565/ae1e9a. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17207.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Permutation

/-!
# TSP Combinatorics and Discrete Brachistochrone Equivalence

Formalizes Sections 2.1 and 2.2 of *Solving The Travelling Salesman Problem Using A Single Qubit*
(`arXiv:2407.17207v1`, `main.tex:93–140`):

## Main results

* `card_tsp_tours`, `length_tsp_permutations`: there are exactly `n! = (N - 1)!` Hamiltonian cycles
  for an `N = n + 1`-city TSP (`main.tex:96`).
* `tourCost_eq_sum`: the `Cslib.Algorithms.Lean.TSP.walkCost` tour cost equals the cyclic edge sum
  `∑ k : Fin (n + 1), B (tourCity σ k) (tourCity σ (k + 1))` (`main.tex:98–103`).
* `tourCost_revTour`, `revTour_ne_self`: symmetric cost matrices satisfy two-fold tour-reversal
  degeneracy for `N ≥ 3` cities (`main.tex:365`).
* `isLeast_tourCost_tspOptCost`: `tspOptCost B` (= `Cslib.Algorithms.Lean.TSP.heldKarp B`) is the
  exact minimum of `tourCost B` over all `Equiv.Perm (Fin n)` (`main.tex:98–103`).
* `brachistochroneSegment_dist`, `div_cos_brachistochroneAngle`, `brachistochroneTourTime_eq_div`,
  `brachistochroneOptTime_eq_div`, `isMin_brachistochroneTourTime_iff`: exact equivalence between
  the TSP objective `D` and the discrete Brachistochrone time functional `Q = D / v`
  (`main.tex:129–140`, Eq. `time`).
-/

public section

namespace Papers.arxiv_2407_17207

open Cslib.Algorithms.Lean.TSP

/-! ### Combinatorics of TSP Routes and Held–Karp Bridge -/

/-- An `(n + 1)`-city TSP has exactly `n!` directed Hamiltonian cycles starting at city `0`
(`main.tex:96`). -/
theorem card_tsp_tours (n : ℕ) : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
  simp [Fintype.card_perm]

/-- The permutation list representation of `(n + 1)`-city TSP tours also has length `n!`
(`main.tex:96`). -/
theorem length_tsp_permutations (n : ℕ) :
    (List.finRange n).permutations.length = n.factorial := by
  simp [List.length_permutations]

/-- Every tour permutation `σ : Equiv.Perm (Fin n)` produces a permutation of `List.finRange n`. -/
theorem tourPermList_mem_permutations {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    tourPermList σ ∈ (List.finRange n).permutations := by
  rw [List.mem_permutations, tourPermList_eq]
  have hnd : ((List.finRange n).map σ).Nodup :=
    (List.nodup_finRange n).map σ.injective
  refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).2 fun i => ?_
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨σ.symm i, by simp⟩

/-- Every permutation `L` of `List.finRange n` is realized by a unique `σ : Equiv.Perm (Fin n)`. -/
theorem exists_tourPermList_eq {n : ℕ} {L : List (Fin n)}
    (hL : L ∈ (List.finRange n).permutations) :
    ∃ σ : Equiv.Perm (Fin n), tourPermList σ = L := by
  rw [List.mem_permutations] at hL
  have hlen : L.length = n := by simpa using hL.length_eq
  have hnd : L.Nodup := hL.nodup_iff.2 (List.nodup_finRange n)
  let f : Fin n → Fin n := fun i => L.get (i.cast hlen.symm)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hget : i.cast hlen.symm = j.cast hlen.symm :=
      (List.nodup_iff_injective_get.1 hnd) hij
    exact Fin.ext (by simpa using congrArg Fin.val hget)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
  refine ⟨σ, ?_⟩
  rw [tourPermList_eq]
  refine List.ext_get (by simp [hlen]) fun i hi1 hi2 => ?_
  simp [σ, f]

/-- The set of `walkCost` values over `Equiv.Perm (Fin n)` equals the set over
`(List.finRange n).permutations`. -/
theorem range_tourCost_eq_perm_set {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Set.range (tourCost B) =
      {c | ∃ L ∈ (List.finRange n).permutations, walkCost B 0 (L.map Fin.succ) 0 = c} := by
  ext c
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨tourPermList σ, tourPermList_mem_permutations σ, (tourCost_eq_walkCost B σ).symm⟩
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨σ, rfl⟩ := exists_tourPermList_eq hL
    exact ⟨σ, tourCost_eq_walkCost B σ⟩

/-- `tspOptCost B` (`heldKarp B`) is the exact global minimum of `tourCost B` over all
`σ : Equiv.Perm (Fin n)` (`main.tex:98–103`, Eq. `mainobj`). -/
theorem isLeast_tourCost_tspOptCost {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) :
    IsLeast (Set.range (tourCost B)) (tspOptCost B) := by
  rw [range_tourCost_eq_perm_set, tspOptCost_eq_heldKarp]
  exact isLeast_heldKarp_permutations B

/-- Every tour satisfies `tspOptCost B ≤ tourCost B σ`. -/
theorem tspOptCost_le_tourCost {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin n)) : tspOptCost B ≤ tourCost B σ :=
  (isLeast_tourCost_tspOptCost B).2 ⟨σ, rfl⟩

/-- There exists a tour attaining the optimal TSP cost `tspOptCost B`. -/
theorem exists_tourCost_eq_tspOptCost {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), tourCost B σ = tspOptCost B :=
  (isLeast_tourCost_tspOptCost B).1

/-! ### Cyclic Edge-Sum Formula for `tourCost` -/

private theorem walkCost_eq_zipWith_sum {α : Type*} (B : α → α → ℝ) (a b : α) :
    ∀ L : List α, walkCost B a L b = (List.zipWith B (a :: L) (L ++ [b])).sum
  | [] => by simp [walkCost]
  | x :: xs => by
    simp only [walkCost, List.cons_append, List.zipWith_cons_cons, List.sum_cons]
    rw [walkCost_eq_zipWith_sum B x b xs]

private theorem map_tourCity_finRange {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (List.finRange (n + 1)).map (tourCity σ) = 0 :: ((tourPermList σ).map Fin.succ) := by
  rw [tourPermList_eq]
  simp [List.finRange_succ, List.map_map, Function.comp_def]

private theorem fin_add_one_eq_succ {n i : ℕ} (h : i < n) :
    (⟨i, by omega⟩ : Fin (n + 1)) + 1 = Fin.succ ⟨i, h⟩ := by
  apply Fin.ext
  have h1 : (1 : Fin (n + 1)).val = 1 := by
    change 1 % (n + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  simp [Nat.mod_eq_of_lt (show i + 1 < n + 1 by omega)]

private theorem fin_last_add_one {n : ℕ} (hn : 1 ≤ n) :
    (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) + 1 = 0 := by
  apply Fin.ext
  have h1 : (1 : Fin (n + 1)).val = 1 := by
    change 1 % (n + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  simp

private theorem map_tourCity_succ_finRange {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (List.finRange (n + 1)).map (fun k : Fin (n + 1) => tourCity σ (k + 1)) =
      (tourPermList σ).map Fin.succ ++ [0] := by
  refine List.ext_get (by simp [tourPermList_eq]) fun i hi1 hi2 => ?_
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  by_cases h : i < n
  · have hi_succ : i < ((tourPermList σ).map Fin.succ).length := by
      simpa [tourPermList_eq] using h
    rw [List.getElem_append_left hi_succ, fin_add_one_eq_succ h, tourCity_succ]
    simp [tourPermList_eq]
  · have hi_eq : i = n := by
      simp at hi1
      omega
    subst i
    have hlen : ((tourPermList σ).map Fin.succ).length = n := by simp [tourPermList_eq]
    rw [List.getElem_append_right (by omega)]
    by_cases hn : n = 0
    · subst hn
      simp [tourCity_zero]
    · rw [fin_last_add_one (by omega), tourCity_zero]
      simp [hlen]

/-- `tourCost B σ` equals the cyclic edge sum over `Fin (n + 1)` (`main.tex:98–103`). -/
theorem tourCost_eq_sum {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin n)) :
    tourCost B σ = ∑ k : Fin (n + 1), B (tourCity σ k) (tourCity σ (k + 1)) := by
  rw [tourCost_eq_walkCost, walkCost_eq_zipWith_sum, ← map_tourCity_finRange,
    ← map_tourCity_succ_finRange]
  rw [List.zipWith_map_left, List.zipWith_map_right]
  have hzip : List.zipWith (fun x y => B (tourCity σ x) (tourCity σ (y + 1)))
      (List.finRange (n + 1)) (List.finRange (n + 1)) =
      (List.finRange (n + 1)).map (fun k => B (tourCity σ k) (tourCity σ (k + 1))) := by
    refine List.ext_get (by simp) fun i hi1 hi2 => ?_
    simp
  rw [hzip, ← Fin.sum_ofFn]
  congr 1
  exact List.ofFn_eq_map.symm

/-- Adjacent cities along a Hamiltonian cycle are distinct whenever there are at least 2 cities
(`n ≥ 1`). -/
theorem tourCity_ne_succ {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    tourCity σ k ≠ tourCity σ (k + 1) := by
  rcases k with ⟨kv, hkv⟩
  by_cases h0 : kv = 0
  · subst h0
    have h1 : (⟨0, hkv⟩ : Fin (n + 1)) + 1 = Fin.succ ⟨0, hn⟩ := fin_add_one_eq_succ hn
    rw [h1]
    change tourCity σ 0 ≠ tourCity σ (Fin.succ ⟨0, hn⟩)
    rw [tourCity_zero, tourCity_succ]
    exact (Fin.succ_ne_zero _).symm
  · by_cases hlast : kv = n
    · subst kv
      have hk_eq : (⟨n, hkv⟩ : Fin (n + 1)) = Fin.succ ⟨n - 1, by omega⟩ := by
        apply Fin.ext; simp; omega
      have hadd : (⟨n, hkv⟩ : Fin (n + 1)) + 1 = 0 := fin_last_add_one hn
      rw [hadd, hk_eq, tourCity_zero, tourCity_succ]
      exact Fin.succ_ne_zero _
    · have hk_eq : (⟨kv, hkv⟩ : Fin (n + 1)) = Fin.succ ⟨kv - 1, by omega⟩ := by
        apply Fin.ext; simp; omega
      have hadd : (⟨kv, hkv⟩ : Fin (n + 1)) + 1 = Fin.succ ⟨kv, by omega⟩ :=
        fin_add_one_eq_succ (by omega)
      rw [hadd, hk_eq, tourCity_succ, tourCity_succ]
      intro heq
      have harg := σ.injective (Fin.succ_injective _ heq)
      have hval := congrArg Fin.val harg
      simp at hval
      omega

/-! ### Symmetric Tour Reversal and Two-Fold Degeneracy -/

private theorem walkCost_reverse {α : Type*} {B : α → α → ℝ} (hB : IsSymmetricCost B) :
    ∀ (L : List α) (a b : α), walkCost B a L.reverse b = walkCost B b L a
  | [], a, b => by
    rw [isSymmetricCost_iff] at hB
    simp [walkCost, hB a b]
  | x :: xs, a, b => by
    have hsym := (isSymmetricCost_iff B).1 hB
    rw [List.reverse_cons, walkCost_append_singleton, walkCost_reverse hB xs a x]
    simp only [walkCost, hsym x b]
    ring

private theorem tourPermList_revTour {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    tourPermList (revTour σ) = (tourPermList σ).reverse := by
  rw [tourPermList_eq, tourPermList_eq]
  have hrev : (List.finRange n).reverse = (List.finRange n).map Fin.rev := by
    refine List.ext_get (by simp) fun i hi1 hi2 => ?_
    simp only [List.get_eq_getElem, List.getElem_reverse, List.getElem_finRange,
      List.length_finRange, List.getElem_map, Fin.rev]
    apply Fin.ext
    simp
    omega
  rw [← List.map_reverse, hrev, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  exact revTour_apply σ i

/-- For a symmetric cost matrix, reversing any Hamiltonian cycle preserves its total cost
(`main.tex:365`). -/
theorem tourCost_revTour {n : ℕ} {B : Fin (n + 1) → Fin (n + 1) → ℝ} (hB : IsSymmetricCost B)
    (σ : Equiv.Perm (Fin n)) :
    tourCost B (revTour σ) = tourCost B σ := by
  rw [tourCost_eq_walkCost, tourCost_eq_walkCost, tourPermList_revTour, List.map_reverse]
  exact walkCost_reverse hB _ 0 0

/-- Tour reversal is an involution. -/
theorem revTour_revTour {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    revTour (revTour σ) = σ := by
  ext i
  simp [revTour_apply]

/-- For `N = n + 1 ≥ 3` cities (`n ≥ 2`), tour reversal has no fixed points, establishing the
two-fold degeneracy of symmetric TSP (`main.tex:365`). -/
theorem revTour_ne_self {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    revTour σ ≠ σ := by
  intro heq
  have h0 := congrArg (fun τ : Equiv.Perm (Fin n) => τ ⟨0, by omega⟩) heq
  rw [revTour_apply] at h0
  have hval := congrArg Fin.val (σ.injective h0)
  simp [Fin.rev] at hval
  omega

/-! ### Off-Diagonal Agreement and Positive Scaling for `heldKarp` -/

/-- Two cost functions agreeing on all off-diagonal pairs produce identical `tourCost` whenever
`n ≥ 1`. -/
theorem tourCost_congr_offDiag {n : ℕ} (hn : 1 ≤ n)
    {B₁ B₂ : Fin (n + 1) → Fin (n + 1) → ℝ}
    (h : ∀ i j, i ≠ j → B₁ i j = B₂ i j) (σ : Equiv.Perm (Fin n)) :
    tourCost B₁ σ = tourCost B₂ σ := by
  rw [tourCost_eq_sum, tourCost_eq_sum]
  exact Finset.sum_congr rfl fun k _ => h _ _ (tourCity_ne_succ hn σ k)

/-- Two cost functions agreeing on all off-diagonal pairs have the same optimal TSP cost whenever
`n ≥ 1`. -/
theorem heldKarp_congr_offDiag {n : ℕ} (hn : 1 ≤ n)
    {B₁ B₂ : Fin (n + 1) → Fin (n + 1) → ℝ}
    (h : ∀ i j, i ≠ j → B₁ i j = B₂ i j) :
    heldKarp B₁ = heldKarp B₂ := by
  have h1 := isLeast_tourCost_tspOptCost B₁
  have h2 := isLeast_tourCost_tspOptCost B₂
  have hset : Set.range (tourCost B₁) = Set.range (tourCost B₂) := by
    ext c
    simp only [Set.mem_range]
    exact exists_congr fun σ => by rw [tourCost_congr_offDiag hn h σ]
  rw [hset] at h1
  have heq := h1.unique h2
  rwa [tspOptCost_eq_heldKarp, tspOptCost_eq_heldKarp] at heq

/-- `walkCost` scales linearly by a constant factor. -/
theorem walkCost_const_mul {α : Type*} (B : α → α → ℝ) (c : ℝ) (a b : α) :
    ∀ L : List α, walkCost (fun i j => c * B i j) a L b = c * walkCost B a L b
  | [] => rfl
  | x :: xs => by
    simp only [walkCost, walkCost_const_mul B c x b xs]
    ring

/-- `heldKarp` scales linearly by any nonnegative constant `c ≥ 0`. -/
theorem heldKarp_const_mul {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    heldKarp (fun i j => c * B i j) = c * heldKarp B := by
  have h1 := isLeast_tourCost_tspOptCost (fun i j => c * B i j)
  have h2 := isLeast_tourCost_tspOptCost B
  have heq : tspOptCost (fun i j => c * B i j) = c * tspOptCost B := by
    refine h1.unique ⟨?_, ?_⟩
    · rcases h2.1 with ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      rw [tourCost_eq_walkCost, walkCost_const_mul, ← tourCost_eq_walkCost, hσ]
    · rintro y ⟨σ, rfl⟩
      rw [tourCost_eq_walkCost, walkCost_const_mul, ← tourCost_eq_walkCost]
      exact mul_le_mul_of_nonneg_left (h2.2 ⟨σ, rfl⟩) hc
  rwa [tspOptCost_eq_heldKarp, tspOptCost_eq_heldKarp] at heq

/-! ### Section 2.2: Discrete Brachistochrone Equivalence -/

/-- Each discrete Brachistochrone segment `(Δx, √(s² - Δx²))` has Euclidean length `s`
(`main.tex:129`). -/
theorem brachistochroneSegment_dist {Δx s : ℝ} (hΔx : 0 ≤ Δx) (hs : Δx ≤ s) :
    Real.sqrt ((brachistochroneSegment Δx s).1 ^ 2 + (brachistochroneSegment Δx s).2 ^ 2) = s := by
  have hnonneg : 0 ≤ s ^ 2 - Δx ^ 2 := by nlinarith
  have hs0 : 0 ≤ s := le_trans hΔx hs
  rw [brachistochroneSegment_fst, brachistochroneSegment_snd, Real.sq_sqrt hnonneg,
    add_sub_cancel]
  exact Real.sqrt_sq hs0

/-- `cos (θ(Δx, s)) = Δx / s` for `0 ≤ Δx ≤ s` and `0 < s` (`main.tex:131`). -/
theorem cos_brachistochroneAngle {Δx s : ℝ} (hΔx : 0 ≤ Δx) (hs : Δx ≤ s) (hspos : 0 < s) :
    Real.cos (brachistochroneAngle Δx s) = Δx / s := by
  rw [brachistochroneAngle_eq, Real.cos_arccos]
  · have : 0 ≤ Δx / s := div_nonneg hΔx hspos.le
    linarith
  · exact (div_le_one hspos).2 hs

/-- `Δx / cos (θ(Δx, s)) = s` for `0 < Δx ≤ s` (`main.tex:131`). -/
theorem div_cos_brachistochroneAngle {Δx s : ℝ} (hΔx : 0 < Δx) (hs : Δx ≤ s) :
    Δx / Real.cos (brachistochroneAngle Δx s) = s := by
  have hspos : 0 < s := lt_of_lt_of_le hΔx hs
  rw [cos_brachistochroneAngle hΔx.le hs hspos]
  field_simp [hΔx.ne', hspos.ne']

/-- For any `(n + 1)`-city TSP with `n ≥ 1`, `0 < Δx ≤ B i j` (`i ≠ j`), and constant velocity
`v > 0`, the discrete Brachistochrone tour time equals `tourCost B σ / v`
(`main.tex:133–140`, Eq. `time`). -/
theorem brachistochroneTourTime_eq_div {n : ℕ} (hn : 1 ≤ n)
    {B : Fin (n + 1) → Fin (n + 1) → ℝ} {Δx v : ℝ}
    (hΔx : 0 < Δx) (hB : ∀ i j, i ≠ j → Δx ≤ B i j)
    (σ : Equiv.Perm (Fin n)) :
    brachistochroneTourTime B Δx v σ = tourCost B σ / v := by
  rw [brachistochroneTourTime_eq_sum, tourCost_eq_sum]
  have hsum :
      (Δx / v) * ∑ k : Fin (n + 1),
          (1 / Real.cos (brachistochroneAngle Δx (B (tourCity σ k) (tourCity σ (k + 1))))) =
        (1 / v) * ∑ k : Fin (n + 1),
          (Δx / Real.cos (brachistochroneAngle Δx (B (tourCity σ k) (tourCity σ (k + 1))))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum]
  have hterms :
      ∑ k : Fin (n + 1),
          (Δx / Real.cos (brachistochroneAngle Δx (B (tourCity σ k) (tourCity σ (k + 1))))) =
        ∑ k : Fin (n + 1), B (tourCity σ k) (tourCity σ (k + 1)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact div_cos_brachistochroneAngle hΔx (hB _ _ (tourCity_ne_succ hn σ k))
  rw [hterms]
  ring

/-- The minimum discrete Brachistochrone time functional `Q` equals `D / v`
(`main.tex:133–140`, Eq. `time`). -/
theorem brachistochroneOptTime_eq_div {n : ℕ} (hn : 1 ≤ n)
    {B : Fin (n + 1) → Fin (n + 1) → ℝ} {Δx v : ℝ}
    (hΔx : 0 < Δx) (hv : 0 < v) (hB : ∀ i j, i ≠ j → Δx ≤ B i j) :
    brachistochroneOptTime B Δx v = tspOptCost B / v := by
  rw [brachistochroneOptTime_eq_heldKarp, tspOptCost_eq_heldKarp]
  have hoff : ∀ i j : Fin (n + 1), i ≠ j →
      (Δx / v) * (1 / Real.cos (brachistochroneAngle Δx (B i j))) = (1 / v) * B i j := by
    intro i j hij
    have hcos := div_cos_brachistochroneAngle hΔx (hB i j hij)
    calc (Δx / v) * (1 / Real.cos (brachistochroneAngle Δx (B i j)))
        = (1 / v) * (Δx / Real.cos (brachistochroneAngle Δx (B i j))) := by ring
      _ = (1 / v) * B i j := by rw [hcos]
  rw [heldKarp_congr_offDiag hn hoff, heldKarp_const_mul B (by positivity)]
  ring

/-- A Hamiltonian cycle minimizes the discrete Brachistochrone time functional `Q` if and only if
it minimizes the classical TSP cost `D` (`main.tex:140`). -/
theorem isMin_brachistochroneTourTime_iff {n : ℕ} (hn : 1 ≤ n)
    {B : Fin (n + 1) → Fin (n + 1) → ℝ} {Δx v : ℝ}
    (hΔx : 0 < Δx) (hv : 0 < v) (hB : ∀ i j, i ≠ j → Δx ≤ B i j)
    (σ : Equiv.Perm (Fin n)) :
    (∀ τ, brachistochroneTourTime B Δx v σ ≤ brachistochroneTourTime B Δx v τ) ↔
      (∀ τ, tourCost B σ ≤ tourCost B τ) := by
  simp_rw [brachistochroneTourTime_eq_div hn hΔx hB]
  constructor
  · intro h τ
    exact (div_le_div_iff_of_pos_right hv).1 (h τ)
  · intro h τ
    exact (div_le_div_iff_of_pos_right hv).2 (h τ)

end Papers.arxiv_2407_17207
