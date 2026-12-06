module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joanna N. Chen, Sergey Kitaev, and Philip B.
Zhang, "Distributions of statistics on separable permutations", arXiv:2404.18517v1,
https://arxiv.org/abs/2404.18517v1.
Original paper copyright (c) 2024 Joanna N. Chen, Sergey Kitaev, and Philip B. Zhang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.PermutationPattern.SeparableRecord

/-!
# Record Distributions and Unimodality on Separable Permutations

Combinatorial recurrences, boundary evaluations, fast dynamic-programming verification of record
distribution tables up to length `8`, unconditional small-length and conditional unimodality
results for Section 3 of Chen, Kitaev, and Zhang (`arXiv:2404.18517v1`), and the concrete
block-decomposition example `2165743`, formalized under standard Lean axioms.

## Main declarations

- **Combinatorial recurrences and fast DP**: `redSepStatCount_rmax_eq_sum`,
  `irrSepStatCount_rmax_eq_sum`, `rmaxDpStep`, `rmaxDpTable`, `fastSepRmaxCount`,
  `fastIrrRmaxCount`, `fastRedRmaxCount`, `fastSepRmaxCount_apply`, `fastIrrRmaxCount_apply`,
  `fastRedRmaxCount_apply`, `fastSepRmaxCount_eq_sepStatCount`,
  `fastIrrRmaxCount_eq_irrSepStatCount`, `fastRedRmaxCount_eq_redSepStatCount`.
- **Boundary formulas**: `rmax_eq_size_iff_eq_decreasingPerm`, `sepStatCount_rmax_self`,
  `rmax_eq_one_iff_exists_appendTop`, `sepStatCount_rmax_one_eq_largeSchroder`.
- **Exact record distribution tables (`1 ≤ n ≤ 8`)**: `sepStatCount_rows_one_to_eight`,
  `irrSepStatCount_rmax_lmin_rows_one_to_eight`, `redSepStatCount_lmax_rmin_rows_two_to_eight`,
  `irrSepStatCount_lmax_rmin_rows_one_to_eight`, `redSepStatCount_rmax_lmin_rows_two_to_eight`.
- **Unimodality conjectures (`1 ≤ n ≤ 8`) and conditional reduction**:
  `isModeOfFin_sepStatCount_of_le_eight`, `isUnimodalFin_sepStatCount_of_le_eight`,
  `isModeOfFin_irrSepStatCount_four_plateau`, `isModeOfFin_irreducibleSeparableRmax_of_le_eight`,
  `isUnimodalFin_irrSepStatCount_rmax_lmin_of_le_eight`,
  `isUnimodalFin_redSepStatCount_lmax_rmin_of_le_eight`,
  `isModeOfFin_reducibleSeparableRmax_of_le_eight`,
  `isUnimodalFin_redSepStatCount_rmax_lmin_of_le_eight`,
  `isUnimodalFin_irrSepStatCount_lmax_rmin_of_le_eight`,
  `redSepStatCount_rmax_anti_of_unimodalConjecture`,
  `irrSepStatCount_lmax_anti_of_unimodalConjecture`,
  `reducibleSeparableRmaxConjecture_iff_step_of_unimodalConjecture`.
- **Block-decomposition witness `2165743`**: `perm2165743`, `perm2165743_eq_directSum`,
  `isSeparablePerm_perm2165743`, `isSumReducible_perm2165743`, `perm2165743_statistics`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.18517v1`, see `README.md` for formalization notes):
- Section 1.1 (lines 83–99, example `2165743`): `perm2165743`, `perm2165743_eq_directSum`,
  `isSeparablePerm_perm2165743`, `isSumReducible_perm2165743`, `perm2165743_statistics`.
- Table 3 (lines 501–527): `sepStatCount_rows_one_to_eight`, `sepStatCount_rmax_self`,
  `sepStatCount_rmax_one_eq_largeSchroder`.
- Table 4 (lines 592–618): `irrSepStatCount_rmax_lmin_rows_one_to_eight`,
  `redSepStatCount_lmax_rmin_rows_two_to_eight`, and `PatternPerm.redSepStatCount_one` at `n = 1`.
- Table 5 (lines 628–654): `irrSepStatCount_lmax_rmin_rows_one_to_eight`,
  `redSepStatCount_rmax_lmin_rows_two_to_eight`, and `PatternPerm.redSepStatCount_one` at `n = 1`.
- Section 3 (lines 620–627, Conjectures 1–3): unconditional verifications through `n = 8`, the
  `n = 4` plateau `[0, 5, 5, 1]`, and
  `reducibleSeparableRmaxConjecture_iff_step_of_unimodalConjecture`.
-/

@[expose] public section

open PatternPerm PaperLib.PatternPerm

namespace Papers.arxiv_2404_18517

/-! ### 1. Combinatorial recurrences and fast dynamic programming for `rmax` -/

section RecurrencesAndFastDP

private lemma sepStatCount_rmax_zero (m : ℕ) : sepStatCount rmax m 0 = 0 := by
  rw [sepStatCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _; have := π.one_le_rmax; omega

private lemma irrSepStatCount_rmax_zero (m : ℕ) : irrSepStatCount rmax m 0 = 0 := by
  have h1 := irrSepStatCount_add_redSepStatCount_eq_sepStatCount rmax m 0
  have h0 := sepStatCount_rmax_zero m; omega

private lemma redSepStatCount_rmax_zero (m : ℕ) : redSepStatCount rmax m 0 = 0 := by
  have h1 := irrSepStatCount_add_redSepStatCount_eq_sepStatCount rmax m 0
  have h0 := sepStatCount_rmax_zero m; omega

private lemma sepStatCount_rmax_eq_zero_of_lt {m k : ℕ} (h : m < k) :
    sepStatCount rmax m k = 0 := by
  rw [sepStatCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π hπ; have := (mem_separablePermsOfSize.mp hπ).1; have := π.rmax_le_size; omega

private lemma irrSepStatCount_eq_zero_of_lt_lmax {m k : ℕ} (h : m < k) :
    irrSepStatCount lmax m k = 0 := by
  rw [irrSepStatCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π hπ; have := (mem_irrSeparablePermsOfSize.mp hπ).1; have := π.lmax_le_size; omega

private lemma irrSepStatCount_rmax_eq_zero_of_lt {m k : ℕ} (h : m < k) :
    irrSepStatCount rmax m k = 0 := by
  have h1 := irrSepStatCount_add_redSepStatCount_eq_sepStatCount rmax m k
  have h0 := sepStatCount_rmax_eq_zero_of_lt h; omega

private lemma redSepStatCount_rmax_eq_zero_of_lt {m k : ℕ} (h : m < k) :
    redSepStatCount rmax m k = 0 := by
  have h1 := irrSepStatCount_add_redSepStatCount_eq_sepStatCount rmax m k
  have h0 := sepStatCount_rmax_eq_zero_of_lt h; omega

/-- Combinatorial recurrence for `rmax` on sum-reducible separable permutations via the canonical
first sum-irreducible component split `π = σ ⊕ τ`, using `(σ ⊕ τ).rmax = τ.rmax`. -/
theorem redSepStatCount_rmax_eq_sum (n k : ℕ) :
    redSepStatCount rmax n k =
      ∑ a ∈ Finset.Ico 1 n, (irrSeparablePermsOfSize a).card * sepStatCount rmax (n - a) k := by
  let T := (Finset.Ico 1 n).sigma fun a ↦
    irrSeparablePermsOfSize a ×ˢ ((separablePermsOfSize (n - a)).filter fun τ ↦ τ.rmax = k)
  have hT : T.card = ∑ a ∈ Finset.Ico 1 n,
      (irrSeparablePermsOfSize a).card * sepStatCount rmax (n - a) k := by
    simp only [T, Finset.card_sigma, Finset.card_product, ← sepStatCount_def]
  rw [redSepStatCount_def, ← hT]; symm
  refine Finset.card_bij (fun p _ ↦ p.2.1.directSum p.2.2) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun π hπ ↦ ?_)
  · simp only [T, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Finset.mem_filter,
      mem_irrSeparablePermsOfSize, mem_separablePermsOfSize] at hp
    rcases hp with ⟨⟨ha1, ha2⟩, ⟨hσsz, hσsep, _⟩, ⟨hτsz, hτsep⟩, hτk⟩
    exact Finset.mem_filter.mpr ⟨mem_redSeparablePermsOfSize.mpr
      ⟨by rw [size_directSum, hσsz, hτsz]; omega,
        (isSeparablePerm_directSum_iff _ _).mpr ⟨hσsep, hτsep⟩, isSumReducible_directSum _ _⟩,
      (rmax_directSum _ _).trans hτk⟩
  · simp only [T, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Finset.mem_filter,
      mem_irrSeparablePermsOfSize, mem_separablePermsOfSize] at hp₁ hp₂
    rcases p₁ with ⟨a₁, σ₁, τ₁⟩; rcases p₂ with ⟨a₂, σ₂, τ₂⟩
    have hsymm : sumFirstSplitEquiv.symm ⟨(σ₁, τ₁), hp₁.2.1.2.2⟩ =
        sumFirstSplitEquiv.symm ⟨(σ₂, τ₂), hp₂.2.1.2.2⟩ := by
      rw [sumFirstSplitEquiv_symm_apply, sumFirstSplitEquiv_symm_apply]; exact Subtype.ext heq
    obtain ⟨rfl, rfl⟩ :=
      Prod.mk.inj (congrArg Subtype.val (sumFirstSplitEquiv.symm.injective hsymm))
    have ha : a₁ = a₂ := hp₁.2.1.1.symm.trans hp₂.2.1.1; subst ha; rfl
  · obtain ⟨hπm, hπk⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hsz, hsep, hred⟩ := mem_redSeparablePermsOfSize.mp hπm
    let q := sumFirstSplitEquiv ⟨π, hred⟩
    have heq : q.1.1.directSum q.1.2 = π := directSum_sumFirstSplitEquiv ⟨π, hred⟩
    have htot : q.1.1.size + q.1.2.size = n := by rw [← size_directSum, heq, hsz]
    obtain ⟨hσsep, hτsep⟩ := (isSeparablePerm_directSum_iff q.1.1 q.1.2).mp (heq ▸ hsep)
    refine ⟨⟨q.1.1.size, q.1.1, q.1.2⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_Ico.mpr ⟨q.1.1.size_pos, by dsimp only; have := q.1.2.size_pos; omega⟩,
        Finset.mem_product.mpr ⟨mem_irrSeparablePermsOfSize.mpr ⟨rfl, hσsep, q.2⟩,
          Finset.mem_filter.mpr ⟨mem_separablePermsOfSize.mpr ⟨by dsimp only; omega, hτsep⟩,
            ?_⟩⟩⟩, heq⟩
    have hr := rmax_directSum q.1.1 q.1.2; rw [heq] at hr; exact hr.symm.trans hπk

private def skewIrrSepOfSize (a : ℕ) : Finset PatternPerm :=
  (separablePermsOfSize a).filter IsSkewIrreducible

private lemma skewIrrSepOfSize_one : skewIrrSepOfSize 1 = {perm1} := by
  ext σ; simp only [skewIrrSepOfSize, Finset.mem_filter, separablePermsOfSize_one,
    Finset.mem_singleton, and_iff_left_iff_imp]
  rintro rfl; exact isSkewIrreducible_perm1

private lemma skewIrrSepOfSize_of_two_le {a : ℕ} (ha : 2 ≤ a) :
    skewIrrSepOfSize a = redSeparablePermsOfSize a := by
  ext σ; simp only [skewIrrSepOfSize, Finset.mem_filter, mem_separablePermsOfSize,
    mem_redSeparablePermsOfSize]
  refine ⟨fun ⟨⟨hsz, hsep⟩, hskew⟩ ↦ ⟨hsz, hsep, ?_⟩, fun ⟨hsz, hsep, hred⟩ ↦ ⟨⟨hsz, hsep⟩, ?_⟩⟩
  · exact ((isSkewIrreducible_iff_eq_perm1_or_isSumReducible_of_isSeparablePerm hsep).mp
      hskew).resolve_left (by rintro rfl; simp only [size_perm1] at hsz; omega)
  · exact (isSkewIrreducible_iff_eq_perm1_or_isSumReducible_of_isSeparablePerm hsep).mpr
      (Or.inr hred)

private lemma irrSepStatCount_rmax_eq_sum_skewIrr {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    irrSepStatCount rmax n k =
      ∑ a ∈ Finset.Ico 1 n,
        ((skewIrrSepOfSize a ×ˢ separablePermsOfSize (n - a)).filter
          fun p ↦ p.1.rmax + p.2.rmax = k).card := by
  let T := (Finset.Ico 1 n).sigma fun a ↦
    (skewIrrSepOfSize a ×ˢ separablePermsOfSize (n - a)).filter fun p ↦ p.1.rmax + p.2.rmax = k
  have hT : T.card = ∑ a ∈ Finset.Ico 1 n,
      ((skewIrrSepOfSize a ×ˢ separablePermsOfSize (n - a)).filter
        fun p ↦ p.1.rmax + p.2.rmax = k).card := by simp only [T, Finset.card_sigma]
  rw [irrSepStatCount_def, ← hT]; symm
  refine Finset.card_bij (fun p _ ↦ p.2.1.skewSum p.2.2) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun π hπ ↦ ?_)
  · simp only [T, skewIrrSepOfSize, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter,
      Finset.mem_product, mem_separablePermsOfSize] at hp
    rcases hp with ⟨⟨ha1, ha2⟩, ⟨⟨⟨hσsz, hσsep⟩, _⟩, ⟨hτsz, hτsep⟩⟩, hsumk⟩
    have hsz : (p.2.1.skewSum p.2.2).size = n := by rw [size_skewSum, hσsz, hτsz]; omega
    have hsep : (p.2.1.skewSum p.2.2).IsSeparablePerm :=
      (isSeparablePerm_skewSum_iff _ _).mpr ⟨hσsep, hτsep⟩
    exact Finset.mem_filter.mpr ⟨mem_irrSeparablePermsOfSize.mpr ⟨hsz, hsep,
      (isSumIrreducible_iff_isSkewReducible_of_isSeparablePerm hsep (hsz ▸ hn)).mpr
        (isSkewReducible_skewSum _ _)⟩, (rmax_skewSum _ _).trans hsumk⟩
  · simp only [T, skewIrrSepOfSize, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter,
      Finset.mem_product, mem_separablePermsOfSize] at hp₁ hp₂
    rcases p₁ with ⟨a₁, σ₁, τ₁⟩; rcases p₂ with ⟨a₂, σ₂, τ₂⟩
    have hsymm : skewFirstSplitEquiv.symm ⟨(σ₁, τ₁), hp₁.2.1.1.2⟩ =
        skewFirstSplitEquiv.symm ⟨(σ₂, τ₂), hp₂.2.1.1.2⟩ := by
      rw [skewFirstSplitEquiv_symm_apply, skewFirstSplitEquiv_symm_apply]; exact Subtype.ext heq
    obtain ⟨rfl, rfl⟩ :=
      Prod.mk.inj (congrArg Subtype.val (skewFirstSplitEquiv.symm.injective hsymm))
    have ha : a₁ = a₂ := hp₁.2.1.1.1.1.symm.trans hp₂.2.1.1.1.1; subst ha; rfl
  · obtain ⟨hπm, hπk⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hsz, hsep, hirr⟩ := mem_irrSeparablePermsOfSize.mp hπm
    have hskew : π.IsSkewReducible :=
      (isSumIrreducible_iff_isSkewReducible_of_isSeparablePerm hsep (hsz ▸ hn)).mp hirr
    let q := skewFirstSplitEquiv ⟨π, hskew⟩
    have heq : q.1.1.skewSum q.1.2 = π := skewSum_skewFirstSplitEquiv ⟨π, hskew⟩
    have htot : q.1.1.size + q.1.2.size = n := by rw [← size_skewSum, heq, hsz]
    obtain ⟨hσsep, hτsep⟩ := (isSeparablePerm_skewSum_iff q.1.1 q.1.2).mp (heq ▸ hsep)
    refine ⟨⟨q.1.1.size, q.1.1, q.1.2⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_Ico.mpr ⟨q.1.1.size_pos, by dsimp only; have := q.1.2.size_pos; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨mem_separablePermsOfSize.mpr ⟨rfl, hσsep⟩, q.2⟩,
            mem_separablePermsOfSize.mpr ⟨by dsimp only; omega, hτsep⟩⟩, ?_⟩⟩, heq⟩
    have hr := rmax_skewSum q.1.1 q.1.2; rw [heq] at hr; exact hr.symm.trans hπk

/-- Combinatorial recurrence for `rmax` on sum-irreducible separable permutations of size `n ≥ 2`
via the canonical first skew-irreducible component split `π = σ ⊖ τ`, using
`(σ ⊖ τ).rmax = σ.rmax + τ.rmax`. -/
theorem irrSepStatCount_rmax_eq_sum {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    irrSepStatCount rmax n k =
      sepStatCount rmax (n - 1) (k - 1) +
        ∑ a ∈ Finset.Ico 2 n, ∑ j ∈ Finset.Ico 1 k,
          redSepStatCount rmax a j * sepStatCount rmax (n - a) (k - j) := by
  rw [irrSepStatCount_rmax_eq_sum_skewIrr hn k,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n)]
  congr 1
  · rw [skewIrrSepOfSize_one]
    by_cases hk0 : k = 0
    · subst hk0; simp only [Nat.zero_sub, sepStatCount_rmax_zero]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _; have := p.2.one_le_rmax; omega
    · rw [sepStatCount_def]
      refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
        (fun τ hτ ↦ ?_)
      · rcases p with ⟨σ, τ⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
        rcases hp with ⟨⟨rfl, hτ⟩, hsum⟩
        rw [rmax_perm1] at hsum; exact ⟨hτ, by omega⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
        exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) h
      · obtain ⟨hτm, hτk⟩ := Finset.mem_filter.mp hτ
        refine ⟨(perm1, τ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_singleton_self _, hτm⟩, ?_⟩, rfl⟩
        dsimp only; rw [rmax_perm1]; omega
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [skewIrrSepOfSize_of_two_le (Finset.mem_Ico.mp ha).1]
    let U := (Finset.Ico 1 k).sigma fun j ↦
      ((redSeparablePermsOfSize a).filter fun σ ↦ σ.rmax = j) ×ˢ
        ((separablePermsOfSize (n - a)).filter fun τ ↦ τ.rmax = k - j)
    have hU : U.card = ∑ j ∈ Finset.Ico 1 k,
        redSepStatCount rmax a j * sepStatCount rmax (n - a) (k - j) := by
      simp only [U, Finset.card_sigma, Finset.card_product, ← redSepStatCount_def,
        ← sepStatCount_def]
    rw [← hU]; symm
    refine Finset.card_bij (fun q _ ↦ q.2) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
      (fun p hp ↦ ?_)
    · simp only [U, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Finset.mem_filter] at hq ⊢
      rcases hq with ⟨⟨hj1, hjk⟩, ⟨hσ, hσj⟩, ⟨hτ, hτj⟩⟩; exact ⟨⟨hσ, hτ⟩, by omega⟩
    · simp only [U, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product,
        Finset.mem_filter] at hq₁ hq₂
      rcases q₁ with ⟨j₁, σ₁, τ₁⟩; rcases q₂ with ⟨j₂, σ₂, τ₂⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hj : j₁ = j₂ := hq₁.2.1.2.symm.trans hq₂.2.1.2; subst hj; rfl
    · rcases p with ⟨σ, τ⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨hσ, hτ⟩, hsum⟩
      have h1 := σ.one_le_rmax; have h2 := τ.one_le_rmax
      refine ⟨⟨σ.rmax, (σ, τ)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨h1, ?_⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hσ, rfl⟩,
          Finset.mem_filter.mpr ⟨hτ, ?_⟩⟩⟩, rfl⟩ <;> (dsimp only; omega)

/-- Single-step dynamic-programming transition computing `(sepRow, irrRow, redRow)` at size `n`
from previously computed rows `prev`. -/
def rmaxDpStep (prev : List (List ℕ × List ℕ × List ℕ)) (n : ℕ) :
    List ℕ × List ℕ × List ℕ :=
  let sepAt (a k : ℕ) : ℕ := ((prev[a]?.getD ([], [], [])).1)[k]?.getD 0
  let irrCard (a : ℕ) : ℕ := (prev[a]?.getD ([], [], [])).2.1.sum
  let redAt (a k : ℕ) : ℕ := ((prev[a]?.getD ([], [], [])).2.2)[k]?.getD 0
  let redRow := (List.range (n + 1)).map fun k ↦
    ((List.range (n - 1)).map fun i ↦ irrCard (1 + i) * sepAt (n - (1 + i)) k).sum
  let irrRow := (List.range (n + 1)).map fun k ↦
    sepAt (n - 1) (k - 1) + ((List.range (n - 2)).map fun i ↦
      ((List.range (k - 1)).map fun j ↦
        redAt (2 + i) (1 + j) * sepAt (n - (2 + i)) (k - (1 + j))).sum).sum
  let sepRow := (List.range (n + 1)).map fun k ↦ (irrRow[k]?.getD 0) + (redRow[k]?.getD 0)
  (sepRow, irrRow, redRow)

theorem rmaxDpStep_def (prev : List (List ℕ × List ℕ × List ℕ)) (n : ℕ) :
    rmaxDpStep prev n =
      let sepAt (a k : ℕ) : ℕ := ((prev[a]?.getD ([], [], [])).1)[k]?.getD 0
      let irrCard (a : ℕ) : ℕ := (prev[a]?.getD ([], [], [])).2.1.sum
      let redAt (a k : ℕ) : ℕ := ((prev[a]?.getD ([], [], [])).2.2)[k]?.getD 0
      let redRow := (List.range (n + 1)).map fun k ↦
        ((List.range (n - 1)).map fun i ↦ irrCard (1 + i) * sepAt (n - (1 + i)) k).sum
      let irrRow := (List.range (n + 1)).map fun k ↦
        sepAt (n - 1) (k - 1) + ((List.range (n - 2)).map fun i ↦
          ((List.range (k - 1)).map fun j ↦
            redAt (2 + i) (1 + j) * sepAt (n - (2 + i)) (k - (1 + j))).sum).sum
      let sepRow := (List.range (n + 1)).map fun k ↦ (irrRow[k]?.getD 0) + (redRow[k]?.getD 0)
      (sepRow, irrRow, redRow) := rfl

/-- Bottom-up dynamic programming table of `(sep, irr, red)` `rmax`-count rows up to size `n`. -/
def rmaxDpTable : ℕ → List (List ℕ × List ℕ × List ℕ)
  | 0 => [([0], [0], [0])]
  | 1 => [([0], [0], [0]), ([0, 1], [0, 1], [0, 0])]
  | m + 2 =>
    let prev := rmaxDpTable (m + 1)
    prev ++ [rmaxDpStep prev (m + 2)]

@[simp, grind =] theorem rmaxDpTable_zero : rmaxDpTable 0 = [([0], [0], [0])] := rfl
@[simp, grind =] theorem rmaxDpTable_one :
    rmaxDpTable 1 = [([0], [0], [0]), ([0, 1], [0, 1], [0, 0])] := rfl
theorem rmaxDpTable_succ_succ (m : ℕ) :
    rmaxDpTable (m + 2) =
      let prev := rmaxDpTable (m + 1)
      prev ++ [rmaxDpStep prev (m + 2)] := rfl

/-- Fast dynamic programming evaluator for `sepStatCount rmax n k`. -/
def fastSepRmaxCount (n k : ℕ) : ℕ := (((rmaxDpTable n)[n]?.getD ([], [], [])).1)[k]?.getD 0
/-- Fast dynamic programming evaluator for `irrSepStatCount rmax n k`. -/
def fastIrrRmaxCount (n k : ℕ) : ℕ := (((rmaxDpTable n)[n]?.getD ([], [], [])).2.1)[k]?.getD 0
/-- Fast dynamic programming evaluator for `redSepStatCount rmax n k`. -/
def fastRedRmaxCount (n k : ℕ) : ℕ := (((rmaxDpTable n)[n]?.getD ([], [], [])).2.2)[k]?.getD 0

theorem fastSepRmaxCount_def (n k : ℕ) :
    fastSepRmaxCount n k = (((rmaxDpTable n)[n]?.getD ([], [], [])).1)[k]?.getD 0 := rfl
theorem fastIrrRmaxCount_def (n k : ℕ) :
    fastIrrRmaxCount n k = (((rmaxDpTable n)[n]?.getD ([], [], [])).2.1)[k]?.getD 0 := rfl
theorem fastRedRmaxCount_def (n k : ℕ) :
    fastRedRmaxCount n k = (((rmaxDpTable n)[n]?.getD ([], [], [])).2.2)[k]?.getD 0 := rfl

private lemma length_rmaxDpTable (n : ℕ) : (rmaxDpTable n).length = n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rfl
    · rfl
    · simp only [rmaxDpTable, List.length_append, List.length_singleton, ih (m + 1) (by omega)]

private lemma getElem?_rmaxDpTable_of_le {a n : ℕ} (h : a ≤ n) :
    (rmaxDpTable n)[a]? = (rmaxDpTable a)[a]? := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · rcases n with _ | _ | m
      · omega
      · obtain rfl : a = 0 := by omega
        rfl
      · simp only [rmaxDpTable]
        rw [List.getElem?_append_left (by rw [length_rmaxDpTable]; omega)]
        exact ih (m + 1) (by omega) (by omega)

private lemma rmaxDpTable_get_succ_succ (m : ℕ) :
    (rmaxDpTable (m + 2))[m + 2]?.getD ([], [], []) = rmaxDpStep (rmaxDpTable (m + 1)) (m + 2) := by
  simp only [rmaxDpTable]
  rw [List.getElem?_append_right (by rw [length_rmaxDpTable]), length_rmaxDpTable, Nat.sub_self]
  rfl

private lemma getD_map_range (d k : ℕ) (f : ℕ → ℕ) :
    ((List.range d).map f)[k]?.getD 0 = if k < d then f k else 0 := by
  split_ifs with hk
  · rw [List.getElem?_eq_getElem (by simp [hk]), Option.getD_some, List.getElem_map,
      List.getElem_range]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]

private lemma sum_map_range (d : ℕ) (f : ℕ → ℕ) :
    ((List.range d).map f).sum = ∑ i ∈ Finset.range d, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

private lemma sum_map_range_eq_Ico (a b : ℕ) (f : ℕ → ℕ) :
    ((List.range (b - a)).map fun i ↦ f (a + i)).sum = ∑ x ∈ Finset.Ico a b, f x := by
  rw [sum_map_range]
  by_cases hab : a ≤ b
  · exact (Finset.sum_Ico_eq_sum_range f a b).symm
  · rw [Nat.sub_eq_zero_of_le (by omega), Finset.Ico_eq_empty (by omega)]; simp

private lemma sum_irrSepStatCount_rmax (a : ℕ) :
    ∑ k ∈ Finset.range (a + 1), irrSepStatCount rmax a k = (irrSeparablePermsOfSize a).card := by
  simp only [irrSepStatCount_def]; symm
  refine Finset.card_eq_sum_card_fiberwise fun π hπ ↦ Finset.mem_range.mpr ?_
  have := (mem_irrSeparablePermsOfSize.mp hπ).1; have := π.rmax_le_size; omega

private lemma rmaxDpTable_correct (n : ℕ) :
    (∀ k, fastIrrRmaxCount n k = irrSepStatCount rmax n k) ∧
      (∀ k, fastRedRmaxCount n k = redSepStatCount rmax n k) ∧
      (∀ k, fastSepRmaxCount n k = sepStatCount rmax n k) ∧
      ((rmaxDpTable n)[n]?.getD ([], [], [])).2.1.sum = (irrSeparablePermsOfSize n).card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
      · rcases k with _ | k
        · rw [irrSepStatCount_rmax_zero]; rfl
        · rw [irrSepStatCount_rmax_eq_zero_of_lt (Nat.succ_pos k)]; rfl
      · rcases k with _ | k
        · rw [redSepStatCount_rmax_zero]; rfl
        · rw [redSepStatCount_rmax_eq_zero_of_lt (Nat.succ_pos k)]; rfl
      · rcases k with _ | k
        · rw [sepStatCount_rmax_zero]; rfl
        · rw [sepStatCount_rmax_eq_zero_of_lt (Nat.succ_pos k)]; rfl
      · rw [irrSeparablePermsOfSize_def, separablePermsOfSize_zero]; rfl
    · have hirr1 : ∀ k, fastIrrRmaxCount 1 k = irrSepStatCount rmax 1 k := fun k ↦ by
        rcases k with _ | _ | k
        · rw [irrSepStatCount_rmax_zero]; rfl
        · rw [irrSepStatCount_rmax_one_one]; rfl
        · rw [irrSepStatCount_rmax_eq_zero_of_lt (by omega : 1 < k + 2)]; rfl
      have hred1 : ∀ k, fastRedRmaxCount 1 k = redSepStatCount rmax 1 k := fun k ↦ by
        rw [redSepStatCount_one]; rcases k with _ | _ | k <;> rfl
      refine ⟨hirr1, hred1, fun k ↦ ?_, ?_⟩
      · rw [← irrSepStatCount_add_redSepStatCount_eq_sepStatCount, ← hirr1, ← hred1]
        rcases k with _ | _ | k <;> rfl
      · rw [irrSeparablePermsOfSize_one]; rfl
    · have hred : ∀ k, fastRedRmaxCount (m + 2) k = redSepStatCount rmax (m + 2) k := fun k ↦ by
        unfold fastRedRmaxCount
        rw [rmaxDpTable_get_succ_succ, rmaxDpStep, getD_map_range]
        split_ifs with hk
        · rw [sum_map_range_eq_Ico 1 (m + 2) (fun a ↦
            ((rmaxDpTable (m + 1))[a]?.getD ([], [], [])).2.1.sum *
              (((rmaxDpTable (m + 1))[m + 2 - a]?.getD ([], [], [])).1)[k]?.getD 0),
            redSepStatCount_rmax_eq_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          obtain ⟨ha1, haN⟩ := Finset.mem_Ico.mp ha
          rw [getElem?_rmaxDpTable_of_le (by omega : a ≤ m + 1),
            getElem?_rmaxDpTable_of_le (by omega : m + 2 - a ≤ m + 1),
            (ih a (by omega)).2.2.2, ← (ih (m + 2 - a) (by omega)).2.2.1 k]; rfl
        · exact (redSepStatCount_rmax_eq_zero_of_lt (by omega : m + 2 < k)).symm
      have hirr : ∀ k, fastIrrRmaxCount (m + 2) k = irrSepStatCount rmax (m + 2) k := fun k ↦ by
        unfold fastIrrRmaxCount
        rw [rmaxDpTable_get_succ_succ, rmaxDpStep, getD_map_range]
        split_ifs with hk
        · dsimp only
          rw [show m + 2 - 1 = m + 1 by omega,
            show (((rmaxDpTable (m + 1))[m + 1]?.getD ([], [], [])).1)[k - 1]?.getD 0 =
              fastSepRmaxCount (m + 1) (k - 1) from rfl,
            (ih (m + 1) (by omega)).2.2.1 (k - 1),
            sum_map_range_eq_Ico 2 (m + 2) (fun a ↦ ((List.range (k - 1)).map fun j ↦
              (((rmaxDpTable (m + 1))[a]?.getD ([], [], [])).2.2)[1 + j]?.getD 0 *
                (((rmaxDpTable (m + 1))[m + 2 - a]?.getD ([], [], [])).1)[k -
                  (1 + j)]?.getD 0).sum),
            irrSepStatCount_rmax_eq_sum (by omega : 2 ≤ m + 2) k]
          congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
          obtain ⟨ha2, haN⟩ := Finset.mem_Ico.mp ha
          rw [sum_map_range_eq_Ico 1 k (fun j ↦
            (((rmaxDpTable (m + 1))[a]?.getD ([], [], [])).2.2)[j]?.getD 0 *
              (((rmaxDpTable (m + 1))[m + 2 - a]?.getD ([], [], [])).1)[k - j]?.getD 0)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [getElem?_rmaxDpTable_of_le (by omega : a ≤ m + 1),
            getElem?_rmaxDpTable_of_le (by omega : m + 2 - a ≤ m + 1),
            ← (ih a (by omega)).2.1 j, ← (ih (m + 2 - a) (by omega)).2.2.1 (k - j)]; rfl
        · exact (irrSepStatCount_rmax_eq_zero_of_lt (by omega : m + 2 < k)).symm
      have hsep : ∀ k, fastSepRmaxCount (m + 2) k = sepStatCount rmax (m + 2) k := fun k ↦ by
        rw [← irrSepStatCount_add_redSepStatCount_eq_sepStatCount, ← hirr k, ← hred k]
        unfold fastSepRmaxCount fastIrrRmaxCount fastRedRmaxCount
        rw [rmaxDpTable_get_succ_succ, rmaxDpStep, getD_map_range]
        split_ifs with hk
        · rfl
        · rw [getD_map_range, getD_map_range, ite_eq_right hk, ite_eq_right hk]
      refine ⟨hirr, hred, hsep, ?_⟩
      have hirrRow : (((rmaxDpTable (m + 2))[m + 2]?.getD ([], [], [])).2.1) =
          (List.range (m + 3)).map (irrSepStatCount rmax (m + 2)) := by
        apply List.ext_getElem
        · rw [rmaxDpTable_get_succ_succ, rmaxDpStep]; simp
        · intro k hk1 _
          have hfk := hirr k; unfold fastIrrRmaxCount at hfk
          rw [List.getElem?_eq_getElem hk1, Option.getD_some] at hfk
          rw [hfk, List.getElem_map, List.getElem_range]
      rw [hirrRow, sum_map_range, sum_irrSepStatCount_rmax]

/-- Pointwise agreement of `fastSepRmaxCount` with `sepStatCount rmax` for all `n, k : ℕ`. -/
@[simp, grind =] theorem fastSepRmaxCount_apply (n k : ℕ) :
    fastSepRmaxCount n k = sepStatCount rmax n k := (rmaxDpTable_correct n).2.2.1 k

/-- Pointwise agreement of `fastIrrRmaxCount` with `irrSepStatCount rmax` for all `n, k : ℕ`. -/
@[simp, grind =] theorem fastIrrRmaxCount_apply (n k : ℕ) :
    fastIrrRmaxCount n k = irrSepStatCount rmax n k := (rmaxDpTable_correct n).1 k

/-- Pointwise agreement of `fastRedRmaxCount` with `redSepStatCount rmax` for all `n, k : ℕ`. -/
@[simp, grind =] theorem fastRedRmaxCount_apply (n k : ℕ) :
    fastRedRmaxCount n k = redSepStatCount rmax n k := (rmaxDpTable_correct n).2.1 k

/-- Extensional equality `fastSepRmaxCount = sepStatCount rmax`. -/
theorem fastSepRmaxCount_eq_sepStatCount : fastSepRmaxCount = sepStatCount rmax := by
  ext n k; exact fastSepRmaxCount_apply n k

/-- Extensional equality `fastIrrRmaxCount = irrSepStatCount rmax`. -/
theorem fastIrrRmaxCount_eq_irrSepStatCount : fastIrrRmaxCount = irrSepStatCount rmax := by
  ext n k; exact fastIrrRmaxCount_apply n k

/-- Extensional equality `fastRedRmaxCount = redSepStatCount rmax`. -/
theorem fastRedRmaxCount_eq_redSepStatCount : fastRedRmaxCount = redSepStatCount rmax := by
  ext n k; exact fastRedRmaxCount_apply n k

end RecurrencesAndFastDP

/-! ### 2. Boundary evaluations (`k = n` and `k = 1`) -/

section BoundaryFormulas

private lemma isSeparablePerm_decreasingPerm (m : ℕ) (hm : 0 < m) :
    (decreasingPerm m hm).IsSeparablePerm := by
  rw [isSeparablePerm_iff, avoids_perm2413_iff, avoids_perm3142_iff]
  refine ⟨fun i j k l hij hjk hkl ⟨_, hil, _⟩ ↦ ?_, fun i j k l _ hjk hkl ⟨hjl, _, _⟩ ↦ ?_⟩
  · simp only [perm_decreasingPerm, Fin.revPerm_apply] at hil
    exact not_lt_of_gt (Fin.rev_lt_rev.mpr ((hij.trans hjk).trans hkl)) hil
  · simp only [perm_decreasingPerm, Fin.revPerm_apply] at hjl
    exact not_lt_of_gt (Fin.rev_lt_rev.mpr (hjk.trans hkl)) hjl

/-- A nonempty permutation `π` has `rmax(π) = |π|` if and only if `π` is the decreasing
permutation of its size. -/
theorem rmax_eq_size_iff_eq_decreasingPerm (π : PatternPerm) :
    π.rmax = π.size ↔ π = decreasingPerm π.size π.size_pos := by
  rw [rmax_eq_card_rmaxSet, rmaxSet_def]
  constructor
  · intro hcard
    have huniv : Finset.univ.filter π.perm.IsRightToLeftMaxAt = Finset.univ :=
      Finset.eq_univ_of_card _ (hcard.trans (Fintype.card_fin π.size).symm)
    have hall : ∀ i j : Fin π.size, i < j → π.perm j < π.perm i := fun i j hij ↦
      (Equiv.Perm.isRightToLeftMaxAt_iff π.perm i).mp
        ((Finset.mem_filter.mp (huniv.symm ▸ Finset.mem_univ i)).2) j hij
    have hsm : StrictMono (fun i : Fin π.size ↦ π.perm i.rev) := fun i j hij ↦
      hall j.rev i.rev (Fin.rev_lt_rev.mpr hij)
    refine eq_of_size_eq rfl fun k ↦ ?_
    have hk := congrFun hsm.eq_id k.rev
    dsimp only [id_eq] at hk; rw [Fin.rev_rev] at hk
    rw [perm_decreasingPerm, hk]; rfl
  · intro h
    conv_lhs => rw [h]
    simp only [size_decreasingPerm, perm_decreasingPerm]
    have huniv : (Fin.revPerm : Equiv.Perm (Fin π.size)).rmaxSet = Finset.univ := by
      rw [Equiv.Perm.rmaxSet_def]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Equiv.Perm.isRightToLeftMaxAt_iff, Fin.revPerm_apply]
      exact fun j hij ↦ Fin.rev_lt_rev.mpr hij
    rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- For every `n`, the unique separable permutation of size `n + 1` with `n + 1` right-to-left
maxima is `decreasingPerm (n + 1)`, so `sepStatCount rmax (n + 1) (n + 1) = 1`. -/
@[simp, grind =] theorem sepStatCount_rmax_self (n : ℕ) :
    sepStatCount rmax (n + 1) (n + 1) = 1 := by
  rw [sepStatCount_def]
  have heq : (separablePermsOfSize (n + 1)).filter (fun π ↦ π.rmax = n + 1) =
      {decreasingPerm (n + 1) (Nat.succ_pos n)} := by
    ext π
    simp only [Finset.mem_filter, mem_separablePermsOfSize, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hsz, _⟩, hrmax⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hd := (rmax_eq_size_iff_eq_decreasingPerm π).mp (hrmax.trans hsz.symm)
      have hpos := π.size_pos
      have hdec : decreasingPerm π.size hpos = decreasingPerm (n + 1) (Nat.succ_pos n) := by
        generalize π.size = m at hsz hpos; subst hsz; rfl
      exact hd.trans hdec
    · subst h
      exact ⟨⟨size_decreasingPerm _ _, isSeparablePerm_decreasingPerm _ _⟩,
        (rmax_eq_size_iff_eq_decreasingPerm _).mpr rfl⟩
  rw [heq, Finset.card_singleton]

/-- A permutation `π` of size at least `2` satisfies `rmax(π) = 1` if and only if `π = τ.appendTop`
for some permutation `τ`. -/
theorem rmax_eq_one_iff_exists_appendTop {π : PatternPerm} (hsz : 2 ≤ π.size) :
    π.rmax = 1 ↔ ∃ τ : PatternPerm, π = τ.appendTop := by
  refine ⟨fun h1 ↦ ?_, fun ⟨τ, h⟩ ↦ h ▸ rmax_appendTop τ⟩
  let last : Fin π.size := ⟨π.size - 1, by omega⟩
  have hmem1 : last ∈ π.perm.rmaxSet := π.perm.pred_mem_rmaxSet (by omega)
  have hmem2 : π.perm.symm last ∈ π.perm.rmaxSet := π.perm.symm_pred_mem_rmaxSet (by omega)
  have hle1 : π.perm.rmaxSet.card ≤ 1 := by rw [← rmaxSet_def, ← rmax_eq_card_rmaxSet]; omega
  have heq_idx : π.perm.symm last = last := Finset.card_le_one.mp hle1 _ hmem2 _ hmem1
  have hfix : π.perm last = last := by simpa using (congrArg π.perm heq_idx).symm
  exact ⟨π.dropTop (by omega) hfix, (appendTop_dropTop π (by omega) hfix).symm⟩

/-- For every `n`, the separable permutations of size `n + 2` with `rmax = 1` biject via
`appendTop` with `separablePermsOfSize (n + 1)`, giving `Nat.largeSchroder n`. -/
theorem sepStatCount_rmax_one_eq_largeSchroder (n : ℕ) :
    sepStatCount rmax (n + 2) 1 = Nat.largeSchroder n := by
  rw [sepStatCount_def, ← card_separablePermsOfSize n]; symm
  refine Finset.card_bij (fun τ _ ↦ τ.appendTop) (fun τ hτ ↦ ?_)
    (fun _ _ _ _ h ↦ appendTop_injective h) (fun π hπ ↦ ?_)
  · obtain ⟨hsz, hsep⟩ := mem_separablePermsOfSize.mp hτ
    refine Finset.mem_filter.mpr ⟨mem_separablePermsOfSize.mpr ⟨by rw [size_appendTop, hsz], ?_⟩,
      rmax_appendTop τ⟩
    rw [← directSum_perm1_eq_appendTop, isSeparablePerm_directSum_iff]; exact ⟨hsep, by decide⟩
  · obtain ⟨hπm, hπ1⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hsz, hsep⟩ := mem_separablePermsOfSize.mp hπm
    obtain ⟨τ, rfl⟩ := (rmax_eq_one_iff_exists_appendTop (by omega : 2 ≤ π.size)).mp hπ1
    rw [size_appendTop] at hsz
    rw [← directSum_perm1_eq_appendTop, isSeparablePerm_directSum_iff] at hsep
    exact ⟨τ, mem_separablePermsOfSize.mpr ⟨by omega, hsep.1⟩, rfl⟩

end BoundaryFormulas

/-! ### 3. Exact record distribution tables for `1 ≤ n ≤ 8` -/

section DistributionTables

private lemma sepStatCount_eq_fast_of_mem {stat : PatternPerm → ℕ}
    (hstat : stat ∈ ({lmax, rmax, lmin, rmin} : Set (PatternPerm → ℕ))) (n k : ℕ) :
    sepStatCount stat n k = fastSepRmaxCount n k := by
  rw [fastSepRmaxCount_apply]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstat
  rcases hstat with rfl | rfl | rfl | rfl
  · exact sepStatCount_lmax_eq_rmax n k
  · rfl
  · exact sepStatCount_lmin_eq_rmax n k
  · exact sepStatCount_rmin_eq_rmax n k

private lemma irrSepStatCount_rmax_lmin_eq_fast {stat : PatternPerm → ℕ}
    (hstat : stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ))) (n k : ℕ) :
    irrSepStatCount stat n k = fastIrrRmaxCount n k := by
  rw [fastIrrRmaxCount_apply]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstat
  rcases hstat with rfl | rfl
  · rfl
  · exact irrSepStatCount_lmin_eq_rmax n k

private lemma redSepStatCount_lmax_rmin_eq_fast {stat : PatternPerm → ℕ}
    (hstat : stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ))) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    redSepStatCount stat n k = fastIrrRmaxCount n k := by
  rw [fastIrrRmaxCount_apply, irrSepStatCount_rmax_eq_redSepStatCount_lmax hn]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstat
  rcases hstat with rfl | rfl
  · rfl
  · exact redSepStatCount_rmin_eq_lmax n k

private lemma irrSepStatCount_lmax_rmin_eq_fast {stat : PatternPerm → ℕ}
    (hstat : stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ))) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    irrSepStatCount stat n k = fastRedRmaxCount n k := by
  rw [fastRedRmaxCount_apply, ← irrSepStatCount_lmax_eq_redSepStatCount_rmax hn]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstat
  rcases hstat with rfl | rfl
  · rfl
  · exact irrSepStatCount_rmin_eq_lmax n k

private lemma redSepStatCount_rmax_lmin_eq_fast {stat : PatternPerm → ℕ}
    (hstat : stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ))) (n k : ℕ) :
    redSepStatCount stat n k = fastRedRmaxCount n k := by
  rw [fastRedRmaxCount_apply]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstat
  rcases hstat with rfl | rfl
  · rfl
  · exact redSepStatCount_lmin_eq_rmax n k

/-- Exact row distributions `[sepStatCount stat n 1, ..., sepStatCount stat n n]` for `1 ≤ n ≤ 8`
and every `stat ∈ {lmax, rmax, lmin, rmin}` on separable permutations. -/
theorem sepStatCount_rows_one_to_eight {stat : PatternPerm → ℕ}
    (hstat : stat ∈ ({lmax, rmax, lmin, rmin} : Set (PatternPerm → ℕ))) :
    List.ofFn (fun i : Fin 1 ↦ sepStatCount stat 1 (i.val + 1)) = [1] ∧
      List.ofFn (fun i : Fin 2 ↦ sepStatCount stat 2 (i.val + 1)) = [1, 1] ∧
      List.ofFn (fun i : Fin 3 ↦ sepStatCount stat 3 (i.val + 1)) = [2, 3, 1] ∧
      List.ofFn (fun i : Fin 4 ↦ sepStatCount stat 4 (i.val + 1)) = [6, 9, 6, 1] ∧
      List.ofFn (fun i : Fin 5 ↦ sepStatCount stat 5 (i.val + 1)) = [22, 31, 26, 10, 1] ∧
      List.ofFn (fun i : Fin 6 ↦ sepStatCount stat 6 (i.val + 1)) = [90, 120, 108, 60, 15, 1] ∧
      List.ofFn (fun i : Fin 7 ↦ sepStatCount stat 7 (i.val + 1)) =
        [394, 504, 461, 305, 120, 21, 1] ∧
      List.ofFn (fun i : Fin 8 ↦ sepStatCount stat 8 (i.val + 1)) =
        [1806, 2240, 2046, 1475, 745, 217, 28, 1] := by
  simp only [sepStatCount_eq_fast_of_mem hstat]; decide

/-- Exact row distributions `[irrSepStatCount stat n 1, ..., irrSepStatCount stat n n]` for
`1 ≤ n ≤ 8` and `stat ∈ {rmax, lmin}` on sum-irreducible separable permutations. -/
theorem irrSepStatCount_rmax_lmin_rows_one_to_eight {stat : PatternPerm → ℕ}
    (hstat : stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ))) :
    List.ofFn (fun i : Fin 1 ↦ irrSepStatCount stat 1 (i.val + 1)) = [1] ∧
      List.ofFn (fun i : Fin 2 ↦ irrSepStatCount stat 2 (i.val + 1)) = [0, 1] ∧
      List.ofFn (fun i : Fin 3 ↦ irrSepStatCount stat 3 (i.val + 1)) = [0, 2, 1] ∧
      List.ofFn (fun i : Fin 4 ↦ irrSepStatCount stat 4 (i.val + 1)) = [0, 5, 5, 1] ∧
      List.ofFn (fun i : Fin 5 ↦ irrSepStatCount stat 5 (i.val + 1)) = [0, 16, 19, 9, 1] ∧
      List.ofFn (fun i : Fin 6 ↦ irrSepStatCount stat 6 (i.val + 1)) = [0, 60, 73, 49, 14, 1] ∧
      List.ofFn (fun i : Fin 7 ↦ irrSepStatCount stat 7 (i.val + 1)) =
        [0, 248, 298, 232, 104, 20, 1] ∧
      List.ofFn (fun i : Fin 8 ↦ irrSepStatCount stat 8 (i.val + 1)) =
        [0, 1092, 1288, 1069, 607, 195, 27, 1] := by
  simp only [irrSepStatCount_rmax_lmin_eq_fast hstat]; decide

/-- Exact row distributions `[redSepStatCount stat n 1, ..., redSepStatCount stat n n]` for
`2 ≤ n ≤ 8` and `stat ∈ {lmax, rmin}` on sum-reducible separable permutations, alongside
`redSepStatCount stat 1 k = 0` at `n = 1`. -/
theorem redSepStatCount_lmax_rmin_rows_two_to_eight {stat : PatternPerm → ℕ}
    (hstat : stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ))) :
    (∀ k, redSepStatCount stat 1 k = 0) ∧
      List.ofFn (fun i : Fin 2 ↦ redSepStatCount stat 2 (i.val + 1)) = [0, 1] ∧
      List.ofFn (fun i : Fin 3 ↦ redSepStatCount stat 3 (i.val + 1)) = [0, 2, 1] ∧
      List.ofFn (fun i : Fin 4 ↦ redSepStatCount stat 4 (i.val + 1)) = [0, 5, 5, 1] ∧
      List.ofFn (fun i : Fin 5 ↦ redSepStatCount stat 5 (i.val + 1)) = [0, 16, 19, 9, 1] ∧
      List.ofFn (fun i : Fin 6 ↦ redSepStatCount stat 6 (i.val + 1)) = [0, 60, 73, 49, 14, 1] ∧
      List.ofFn (fun i : Fin 7 ↦ redSepStatCount stat 7 (i.val + 1)) =
        [0, 248, 298, 232, 104, 20, 1] ∧
      List.ofFn (fun i : Fin 8 ↦ redSepStatCount stat 8 (i.val + 1)) =
        [0, 1092, 1288, 1069, 607, 195, 27, 1] := by
  refine ⟨redSepStatCount_one stat, ?_⟩
  simp only [redSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 2),
    redSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 3),
    redSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 4),
    redSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 5),
    redSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 6),
    redSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 7),
    redSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 8)]; decide

/-- Exact row distributions `[irrSepStatCount stat n 1, ..., irrSepStatCount stat n n]` for
`1 ≤ n ≤ 8` and `stat ∈ {lmax, rmin}` on sum-irreducible separable permutations. -/
theorem irrSepStatCount_lmax_rmin_rows_one_to_eight {stat : PatternPerm → ℕ}
    (hstat : stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ))) :
    List.ofFn (fun i : Fin 1 ↦ irrSepStatCount stat 1 (i.val + 1)) = [1] ∧
      List.ofFn (fun i : Fin 2 ↦ irrSepStatCount stat 2 (i.val + 1)) = [1, 0] ∧
      List.ofFn (fun i : Fin 3 ↦ irrSepStatCount stat 3 (i.val + 1)) = [2, 1, 0] ∧
      List.ofFn (fun i : Fin 4 ↦ irrSepStatCount stat 4 (i.val + 1)) = [6, 4, 1, 0] ∧
      List.ofFn (fun i : Fin 5 ↦ irrSepStatCount stat 5 (i.val + 1)) = [22, 15, 7, 1, 0] ∧
      List.ofFn (fun i : Fin 6 ↦ irrSepStatCount stat 6 (i.val + 1)) = [90, 60, 35, 11, 1, 0] ∧
      List.ofFn (fun i : Fin 7 ↦ irrSepStatCount stat 7 (i.val + 1)) =
        [394, 256, 163, 73, 16, 1, 0] ∧
      List.ofFn (fun i : Fin 8 ↦ irrSepStatCount stat 8 (i.val + 1)) =
        [1806, 1148, 758, 406, 138, 22, 1, 0] := by
  refine ⟨?_, ?_⟩
  · have h1 : irrSepStatCount stat 1 1 = 1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstat
      rcases hstat with rfl | rfl
      · exact irrSepStatCount_lmax_one_one
      · rw [irrSepStatCount_rmin_eq_lmax]; exact irrSepStatCount_lmax_one_one
    simp [h1]
  · simp only [irrSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 2),
      irrSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 3),
      irrSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 4),
      irrSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 5),
      irrSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 6),
      irrSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 7),
      irrSepStatCount_lmax_rmin_eq_fast hstat (by decide : 2 ≤ 8)]; decide

/-- Exact row distributions `[redSepStatCount stat n 1, ..., redSepStatCount stat n n]` for
`2 ≤ n ≤ 8` and `stat ∈ {rmax, lmin}` on sum-reducible separable permutations, alongside
`redSepStatCount stat 1 k = 0` at `n = 1`. -/
theorem redSepStatCount_rmax_lmin_rows_two_to_eight {stat : PatternPerm → ℕ}
    (hstat : stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ))) :
    (∀ k, redSepStatCount stat 1 k = 0) ∧
      List.ofFn (fun i : Fin 2 ↦ redSepStatCount stat 2 (i.val + 1)) = [1, 0] ∧
      List.ofFn (fun i : Fin 3 ↦ redSepStatCount stat 3 (i.val + 1)) = [2, 1, 0] ∧
      List.ofFn (fun i : Fin 4 ↦ redSepStatCount stat 4 (i.val + 1)) = [6, 4, 1, 0] ∧
      List.ofFn (fun i : Fin 5 ↦ redSepStatCount stat 5 (i.val + 1)) = [22, 15, 7, 1, 0] ∧
      List.ofFn (fun i : Fin 6 ↦ redSepStatCount stat 6 (i.val + 1)) = [90, 60, 35, 11, 1, 0] ∧
      List.ofFn (fun i : Fin 7 ↦ redSepStatCount stat 7 (i.val + 1)) =
        [394, 256, 163, 73, 16, 1, 0] ∧
      List.ofFn (fun i : Fin 8 ↦ redSepStatCount stat 8 (i.val + 1)) =
        [1806, 1148, 758, 406, 138, 22, 1, 0] := by
  refine ⟨redSepStatCount_one stat, ?_⟩
  simp only [redSepStatCount_rmax_lmin_eq_fast hstat]; decide

end DistributionTables

/-! ### 4. Unimodality verifications (`n ≤ 8`) and conditional antitone reduction -/

section UnimodalityResults

/-- A finite sequence `f : Fin n → ℕ` has a mode at index `k : Fin n` if it is non-decreasing on
`[0, k]` and non-increasing on `[k, n - 1]`. -/
structure IsModeOfFin {n : ℕ} (f : Fin n → ℕ) (k : Fin n) : Prop where
  /-- Non-decreasing on indices `≤ k`. -/
  mono_left : ∀ ⦃i j : Fin n⦄, i ≤ j → j ≤ k → f i ≤ f j
  /-- Non-increasing on indices `≥ k`. -/
  anti_right : ∀ ⦃i j : Fin n⦄, k ≤ i → i ≤ j → f j ≤ f i

theorem isModeOfFin_iff {n : ℕ} {f : Fin n → ℕ} {k : Fin n} :
    IsModeOfFin f k ↔
      (∀ i j : Fin n, i ≤ j → j ≤ k → f i ≤ f j) ∧
        (∀ i j : Fin n, k ≤ i → i ≤ j → f j ≤ f i) :=
  ⟨fun h ↦ ⟨fun _ _ hij hjk ↦ h.mono_left hij hjk, fun _ _ hki hij ↦ h.anti_right hki hij⟩,
    fun ⟨hl, hr⟩ ↦ ⟨fun _ _ hij hjk ↦ hl _ _ hij hjk, fun _ _ hki hij ↦ hr _ _ hki hij⟩⟩

theorem IsModeOfFin.of_adjacent {n : ℕ} {f : Fin n → ℕ} {k : Fin n}
    (hleft : ∀ i : Fin n, ∀ (hi : i.val + 1 < n), i < k → f i ≤ f ⟨i.val + 1, hi⟩)
    (hright : ∀ j : Fin n, ∀ (hj : j.val + 1 < n), k ≤ j → f ⟨j.val + 1, hj⟩ ≤ f j) :
    IsModeOfFin f k := by
  refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
    induction d generalizing j with
    | zero => exact (Fin.ext (by omega) : i = j) ▸ le_rfl
    | succ d ih =>
      have hjlt : j.val < n := j.isLt
      have hmid_lt : i.val + d < n := by omega
      have hmid_le : (⟨i.val + d, hmid_lt⟩ : Fin n) ≤ j := Fin.mk_le_mk.mpr (by omega)
      have h1 : f i ≤ f ⟨i.val + d, hmid_lt⟩ :=
        ih ⟨i.val + d, hmid_lt⟩ (Fin.mk_le_mk.mpr (by omega)) (le_trans hmid_le hjk) rfl
      have h2 : f ⟨i.val + d, hmid_lt⟩ ≤ f ⟨i.val + d + 1, by omega⟩ :=
        hleft ⟨i.val + d, hmid_lt⟩ (by dsimp; omega)
          (Fin.lt_def.mpr (by dsimp; have := Fin.le_def.mp hjk; omega))
      have heq : (⟨i.val + d + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      exact h1.trans (heq ▸ h2)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
    induction d generalizing j with
    | zero => exact (Fin.ext (by omega) : i = j) ▸ le_rfl
    | succ d ih =>
      have hjlt : j.val < n := j.isLt
      have hmid_lt : i.val + d < n := by omega
      have hki' : k ≤ ⟨i.val + d, hmid_lt⟩ := le_trans hki (Fin.mk_le_mk.mpr (by omega))
      have h1 : f ⟨i.val + d, hmid_lt⟩ ≤ f i :=
        ih ⟨i.val + d, hmid_lt⟩ (Fin.mk_le_mk.mpr (by omega)) rfl
      have h2 : f ⟨i.val + d + 1, by omega⟩ ≤ f ⟨i.val + d, hmid_lt⟩ :=
        hright ⟨i.val + d, hmid_lt⟩ (by dsimp; omega) hki'
      have heq : (⟨i.val + d + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      exact (heq ▸ h2).trans h1

/-- A finite sequence `f : Fin n → ℕ` is unimodal if it admits a mode `k : Fin n`. -/
def IsUnimodalFin {n : ℕ} (f : Fin n → ℕ) : Prop :=
  ∃ k : Fin n, IsModeOfFin f k

/-- Conjecture 1 of Chen–Kitaev–Zhang (`arXiv:2404.18517v1`): for every `n ≥ 3` and every record
statistic `stat ∈ {lmax, rmax, lmin, rmin}`, the distribution of `stat` on `separablePermsOfSize n`
has a mode at `k = 2` (`Fin` index `1`). -/
def SeparableRecordUnimodalConjecture : Prop :=
  ∀ (n : ℕ) (_hn : 3 ≤ n), ∀ stat ∈ ({lmax, rmax, lmin, rmin} : Set (PatternPerm → ℕ)),
    IsModeOfFin (fun i : Fin n ↦ sepStatCount stat n (i.val + 1)) ⟨1, by omega⟩

/-- Conjecture 2 of Chen–Kitaev–Zhang (`arXiv:2404.18517v1`): for every `n ≥ 5`, the distributions
of `{rmax, lmin}` on `irrSeparablePermsOfSize n` and `{lmax, rmin}` on `redSeparablePermsOfSize n`
have a mode at `k = 3` (`Fin` index `2`). -/
def IrreducibleSeparableRmaxUnimodalConjecture : Prop :=
  ∀ (n : ℕ) (_hn : 5 ≤ n),
    (∀ stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ)),
      IsModeOfFin (fun i : Fin n ↦ irrSepStatCount stat n (i.val + 1)) ⟨2, by omega⟩) ∧
    (∀ stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ)),
      IsModeOfFin (fun i : Fin n ↦ redSepStatCount stat n (i.val + 1)) ⟨2, by omega⟩)

/-- Conjecture 3 of Chen–Kitaev–Zhang (`arXiv:2404.18517v1`): for every `n ≥ 1`, the distributions
of `{rmax, lmin}` on `redSeparablePermsOfSize n` and `{lmax, rmin}` on `irrSeparablePermsOfSize n`
have a mode at `k = 1` (`Fin` index `0`). -/
def ReducibleSeparableRmaxUnimodalConjecture : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n),
    (∀ stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ)),
      IsModeOfFin (fun i : Fin n ↦ redSepStatCount stat n (i.val + 1)) ⟨0, by omega⟩) ∧
    (∀ stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ)),
      IsModeOfFin (fun i : Fin n ↦ irrSepStatCount stat n (i.val + 1)) ⟨0, by omega⟩)

theorem separableRecordUnimodalConjecture_iff_rmax :
    SeparableRecordUnimodalConjecture ↔
      ∀ (n : ℕ) (_hn : 3 ≤ n),
        IsModeOfFin (fun i : Fin n ↦ sepStatCount rmax n (i.val + 1)) ⟨1, by omega⟩ := by
  refine ⟨fun h n hn ↦ h n hn rmax (by simp), fun h n hn stat hstat ↦ ?_⟩
  rcases hstat with rfl | rfl | rfl | rfl
  · simpa only [sepStatCount_lmax_eq_rmax] using h n hn
  · exact h n hn
  · simpa only [sepStatCount_lmin_eq_rmax] using h n hn
  · simpa only [sepStatCount_rmin_eq_rmax] using h n hn

theorem reducibleSeparableRmaxUnimodalConjecture_def :
    ReducibleSeparableRmaxUnimodalConjecture ↔
      ∀ (n : ℕ) (_hn : 1 ≤ n),
        (∀ stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ)),
          IsModeOfFin (fun i : Fin n ↦ redSepStatCount stat n (i.val + 1)) ⟨0, by omega⟩) ∧
        (∀ stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ)),
          IsModeOfFin (fun i : Fin n ↦ irrSepStatCount stat n (i.val + 1)) ⟨0, by omega⟩) :=
  Iff.rfl

theorem reducibleSeparableRmaxUnimodalConjecture_iff_irr_lmax :
    ReducibleSeparableRmaxUnimodalConjecture ↔
      ∀ (n : ℕ) (_hn : 1 ≤ n),
        IsModeOfFin (fun i : Fin n ↦ irrSepStatCount lmax n (i.val + 1)) ⟨0, by omega⟩ := by
  refine ⟨fun h n hn ↦ (h n hn).2 lmax (by simp), fun h n hn ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    exact ⟨fun _ _ ↦ ⟨fun i j _ _ ↦ by rw [Subsingleton.elim i j],
        fun i j _ _ ↦ by rw [Subsingleton.elim i j]⟩,
      fun _ _ ↦ ⟨fun i j _ _ ↦ by rw [Subsingleton.elim i j],
        fun i j _ _ ↦ by rw [Subsingleton.elim i j]⟩⟩
  · have hn2 : 2 ≤ n := by omega
    refine ⟨fun stat hstat ↦ ?_, fun stat hstat ↦ ?_⟩
    · rcases hstat with rfl | rfl
      · simpa only [← irrSepStatCount_lmax_eq_redSepStatCount_rmax hn2] using h n hn
      · simpa only [redSepStatCount_lmin_eq_rmax,
          ← irrSepStatCount_lmax_eq_redSepStatCount_rmax hn2] using h n hn
    · rcases hstat with rfl | rfl
      · exact h n hn
      · simpa only [irrSepStatCount_rmin_eq_lmax] using h n hn

/-- Unconditional verification of `SeparableRecordUnimodalConjecture` for all `3 ≤ n ≤ 8` and all
`stat ∈ {lmax, rmax, lmin, rmin}`: the distribution has a mode at `k = 2` (`Fin` index `1`). -/
theorem isModeOfFin_sepStatCount_of_le_eight {n : ℕ} (hn : 3 ≤ n) (hle : n ≤ 8)
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({lmax, rmax, lmin, rmin} : Set (PatternPerm → ℕ))) :
    IsModeOfFin (fun i : Fin n ↦ sepStatCount stat n (i.val + 1)) ⟨1, by omega⟩ := by
  simp only [sepStatCount_eq_fast_of_mem hstat]
  rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> (change IsModeOfFin _ 1; rw [isModeOfFin_iff]; decide)

/-- For all `3 ≤ n ≤ 8` and `stat ∈ {lmax, rmax, lmin, rmin}`, the distribution of `stat` on
`separablePermsOfSize n` is unimodal. -/
theorem isUnimodalFin_sepStatCount_of_le_eight {n : ℕ} (hn : 3 ≤ n) (hle : n ≤ 8)
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({lmax, rmax, lmin, rmin} : Set (PatternPerm → ℕ))) :
    IsUnimodalFin (fun i : Fin n ↦ sepStatCount stat n (i.val + 1)) :=
  ⟨⟨1, by omega⟩, isModeOfFin_sepStatCount_of_le_eight hn hle hstat⟩

/-- At `n = 4`, the `rmax` distribution `[0, 5, 5, 1]` on `irrSeparablePermsOfSize 4` has a
two-element plateau attaining modes at both `k = 2` (`Fin` index `1`) and `k = 3`
(`Fin` index `2`). -/
theorem isModeOfFin_irrSepStatCount_four_plateau :
    IsModeOfFin (fun i : Fin 4 ↦ irrSepStatCount rmax 4 (i.val + 1)) 1 ∧
      IsModeOfFin (fun i : Fin 4 ↦ irrSepStatCount rmax 4 (i.val + 1)) 2 ∧
      irrSepStatCount rmax 4 2 = 5 ∧ irrSepStatCount rmax 4 3 = 5 := by
  simp only [← fastIrrRmaxCount_apply, isModeOfFin_iff]; decide

/-- Unconditional verification of `IrreducibleSeparableRmaxUnimodalConjecture` for all `5 ≤ n ≤ 8`
across `{rmax, lmin}` on sum-irreducible and `{lmax, rmin}` on sum-reducible separable
permutations: the distribution has a mode at `k = 3` (`Fin` index `2`). -/
theorem isModeOfFin_irreducibleSeparableRmax_of_le_eight {n : ℕ} (hn : 5 ≤ n) (hle : n ≤ 8) :
    (∀ stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ)),
      IsModeOfFin (fun i : Fin n ↦ irrSepStatCount stat n (i.val + 1)) ⟨2, by omega⟩) ∧
    (∀ stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ)),
      IsModeOfFin (fun i : Fin n ↦ redSepStatCount stat n (i.val + 1)) ⟨2, by omega⟩) := by
  have hmode : IsModeOfFin (fun i : Fin n ↦ fastIrrRmaxCount n (i.val + 1)) ⟨2, by omega⟩ := by
    rcases (by omega : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with rfl | rfl | rfl | rfl <;>
      (change IsModeOfFin _ 2; rw [isModeOfFin_iff]; decide)
  exact ⟨fun _ hs ↦ by simpa only [irrSepStatCount_rmax_lmin_eq_fast hs] using hmode,
    fun _ hs ↦ by simpa only [redSepStatCount_lmax_rmin_eq_fast hs (by omega : 2 ≤ n)] using hmode⟩

/-- For all `5 ≤ n ≤ 8` and `stat ∈ {rmax, lmin}`, the distribution of `stat` on
`irrSeparablePermsOfSize n` is unimodal. -/
theorem isUnimodalFin_irrSepStatCount_rmax_lmin_of_le_eight {n : ℕ} (hn : 5 ≤ n) (hle : n ≤ 8)
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ))) :
    IsUnimodalFin (fun i : Fin n ↦ irrSepStatCount stat n (i.val + 1)) :=
  ⟨⟨2, by omega⟩, (isModeOfFin_irreducibleSeparableRmax_of_le_eight hn hle).1 stat hstat⟩

/-- For all `5 ≤ n ≤ 8` and `stat ∈ {lmax, rmin}`, the distribution of `stat` on
`redSeparablePermsOfSize n` is unimodal. -/
theorem isUnimodalFin_redSepStatCount_lmax_rmin_of_le_eight {n : ℕ} (hn : 5 ≤ n) (hle : n ≤ 8)
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ))) :
    IsUnimodalFin (fun i : Fin n ↦ redSepStatCount stat n (i.val + 1)) :=
  ⟨⟨2, by omega⟩, (isModeOfFin_irreducibleSeparableRmax_of_le_eight hn hle).2 stat hstat⟩

/-- Unconditional verification of `ReducibleSeparableRmaxUnimodalConjecture` for all `1 ≤ n ≤ 8`
across `{rmax, lmin}` on sum-reducible and `{lmax, rmin}` on sum-irreducible separable
permutations: the distribution has a mode at `k = 1` (`Fin` index `0`). -/
theorem isModeOfFin_reducibleSeparableRmax_of_le_eight {n : ℕ} (hn : 1 ≤ n) (hle : n ≤ 8) :
    (∀ stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ)),
      IsModeOfFin (fun i : Fin n ↦ redSepStatCount stat n (i.val + 1)) ⟨0, by omega⟩) ∧
    (∀ stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ)),
      IsModeOfFin (fun i : Fin n ↦ irrSepStatCount stat n (i.val + 1)) ⟨0, by omega⟩) := by
  by_cases hn1 : n = 1
  · subst hn1
    exact ⟨fun _ _ ↦ ⟨fun i j _ _ ↦ by rw [Subsingleton.elim i j],
        fun i j _ _ ↦ by rw [Subsingleton.elim i j]⟩,
      fun _ _ ↦ ⟨fun i j _ _ ↦ by rw [Subsingleton.elim i j],
        fun i j _ _ ↦ by rw [Subsingleton.elim i j]⟩⟩
  · have hn2 : 2 ≤ n := by omega
    have hmode : IsModeOfFin (fun i : Fin n ↦ fastRedRmaxCount n (i.val + 1)) ⟨0, by omega⟩ := by
      rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (change IsModeOfFin _ 0; rw [isModeOfFin_iff]; decide)
    exact ⟨fun _ hs ↦ by simpa only [redSepStatCount_rmax_lmin_eq_fast hs] using hmode,
      fun _ hs ↦ by simpa only [irrSepStatCount_lmax_rmin_eq_fast hs hn2] using hmode⟩

/-- For all `1 ≤ n ≤ 8` and `stat ∈ {rmax, lmin}`, the distribution of `stat` on
`redSeparablePermsOfSize n` is unimodal. -/
theorem isUnimodalFin_redSepStatCount_rmax_lmin_of_le_eight {n : ℕ} (hn : 1 ≤ n) (hle : n ≤ 8)
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({rmax, lmin} : Set (PatternPerm → ℕ))) :
    IsUnimodalFin (fun i : Fin n ↦ redSepStatCount stat n (i.val + 1)) :=
  ⟨⟨0, by omega⟩, (isModeOfFin_reducibleSeparableRmax_of_le_eight hn hle).1 stat hstat⟩

/-- For all `1 ≤ n ≤ 8` and `stat ∈ {lmax, rmin}`, the distribution of `stat` on
`irrSeparablePermsOfSize n` is unimodal. -/
theorem isUnimodalFin_irrSepStatCount_lmax_rmin_of_le_eight {n : ℕ} (hn : 1 ≤ n) (hle : n ≤ 8)
    {stat : PatternPerm → ℕ} (hstat : stat ∈ ({lmax, rmin} : Set (PatternPerm → ℕ))) :
    IsUnimodalFin (fun i : Fin n ↦ irrSepStatCount stat n (i.val + 1)) :=
  ⟨⟨0, by omega⟩, (isModeOfFin_reducibleSeparableRmax_of_le_eight hn hle).2 stat hstat⟩

private lemma sepStatCount_rmax_anti_of_unimodalConjecture
    (h : SeparableRecordUnimodalConjecture) {m k : ℕ} (hk : 2 ≤ k) :
    sepStatCount rmax m (k + 1) ≤ sepStatCount rmax m k := by
  by_cases hmk : m ≤ k
  · rw [sepStatCount_rmax_eq_zero_of_lt (by omega : m < k + 1)]; exact Nat.zero_le _
  · have hm3 : 3 ≤ m := by omega
    have hmode := (separableRecordUnimodalConjecture_iff_rmax.mp h) m hm3
    have hstep := hmode.anti_right (i := ⟨k - 1, by omega⟩) (j := ⟨k, by omega⟩)
      (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))
    simpa only [show k - 1 + 1 = k by omega] using hstep

/-- Assuming `SeparableRecordUnimodalConjecture`, the `rmax` counts on `redSeparablePermsOfSize n`
are non-increasing from `k = 2` onwards (`redSepStatCount rmax n (k + 1) ≤ redSepStatCount rmax n k`
for all `n : ℕ` and `k ≥ 2`). -/
theorem redSepStatCount_rmax_anti_of_unimodalConjecture
    (h : SeparableRecordUnimodalConjecture) (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    redSepStatCount rmax n (k + 1) ≤ redSepStatCount rmax n k := by
  rw [redSepStatCount_rmax_eq_sum, redSepStatCount_rmax_eq_sum]
  exact Finset.sum_le_sum fun a _ ↦
    Nat.mul_le_mul_left _ (sepStatCount_rmax_anti_of_unimodalConjecture h hk)

/-- Assuming `SeparableRecordUnimodalConjecture`, the `lmax` counts on `irrSeparablePermsOfSize n`
are non-increasing from `k = 2` onwards (`irrSepStatCount lmax n (k + 1) ≤ irrSepStatCount lmax n k`
for all `n : ℕ` and `k ≥ 2`). -/
theorem irrSepStatCount_lmax_anti_of_unimodalConjecture
    (h : SeparableRecordUnimodalConjecture) (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    irrSepStatCount lmax n (k + 1) ≤ irrSepStatCount lmax n k := by
  by_cases hn2 : 2 ≤ n
  · rw [irrSepStatCount_lmax_eq_redSepStatCount_rmax hn2,
      irrSepStatCount_lmax_eq_redSepStatCount_rmax hn2]
    exact redSepStatCount_rmax_anti_of_unimodalConjecture h n hk
  · rw [irrSepStatCount_eq_zero_of_lt_lmax (by omega : n < k + 1)]; exact Nat.zero_le _

/-- Under `SeparableRecordUnimodalConjecture`, `ReducibleSeparableRmaxUnimodalConjecture` reduces
to the single initial step `redSepStatCount rmax n 2 ≤ redSepStatCount rmax n 1` for every
`n ≥ 1`. -/
theorem reducibleSeparableRmaxConjecture_iff_step_of_unimodalConjecture
    (h : SeparableRecordUnimodalConjecture) :
    ReducibleSeparableRmaxUnimodalConjecture ↔
      ∀ n : ℕ, 1 ≤ n → redSepStatCount rmax n 2 ≤ redSepStatCount rmax n 1 := by
  refine ⟨fun hred n hn ↦ ?_, fun hstep ↦ ?_⟩
  · by_cases hn2 : 2 ≤ n
    · have hmode := ((reducibleSeparableRmaxUnimodalConjecture_def.mp hred) n hn).1 rmax (by simp)
      exact hmode.anti_right (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) le_rfl
        (Fin.mk_le_mk.mpr (by omega))
    · obtain rfl : n = 1 := by omega
      simp only [redSepStatCount_one, le_rfl]
  · rw [reducibleSeparableRmaxUnimodalConjecture_iff_irr_lmax]
    intro n hn
    refine IsModeOfFin.of_adjacent (fun i _ hik ↦ absurd (Fin.lt_def.mp hik) (Nat.not_lt_zero _))
      fun j hj _ ↦ ?_
    dsimp only
    rcases eq_or_ne j.val 0 with hj0 | hjpos
    · rw [hj0]
      have hn2 : 2 ≤ n := by omega
      rw [irrSepStatCount_lmax_eq_redSepStatCount_rmax hn2,
        irrSepStatCount_lmax_eq_redSepStatCount_rmax hn2]
      exact hstep n hn
    · exact irrSepStatCount_lmax_anti_of_unimodalConjecture h n (by omega : 2 ≤ j.val + 1)

end UnimodalityResults

/-! ### 5. Concrete block-decomposition witness `2165743` -/

section Perm2165743Witness

/-- The separable permutation `2165743` of length `7` illustrating the block decomposition
`L₁ L₂ n R₂ R₁` with `L₁ = 21`, `L₂ = 65`, `n = 7`, `R₂ = ε`, and `R₁ = 43`. -/
def perm2165743 : PatternPerm :=
  ofList [2, 1, 6, 5, 7, 4, 3] (by decide) (by decide) (by decide)

theorem perm2165743_def :
    perm2165743 = ofList [2, 1, 6, 5, 7, 4, 3] (by decide) (by decide) (by decide) := rfl

/-- Exact `⊕`/`⊖` decomposition `2165743 = 21 ⊕ ((21 ⊕ 1) ⊖ 21)` matching `L₁ = 21`, `L₂ = 65`,
`n = 7`, `R₂ = ε`, and `R₁ = 43`. -/
theorem perm2165743_eq_directSum :
    perm2165743 = perm21.directSum ((perm21.directSum perm1).skewSum perm21) := by decide

/-- `perm2165743` is a separable permutation. -/
theorem isSeparablePerm_perm2165743 : perm2165743.IsSeparablePerm := by
  rw [perm2165743_eq_directSum, isSeparablePerm_directSum_iff, isSeparablePerm_skewSum_iff,
    isSeparablePerm_directSum_iff]
  decide

/-- `perm2165743` is sum-reducible (`L₁ = 21 ≠ ε`). -/
theorem isSumReducible_perm2165743 : perm2165743.IsSumReducible := by
  rw [perm2165743_eq_directSum]; exact isSumReducible_directSum _ _

/-- Classical size, ascent, descent, and record statistic evaluations on `perm2165743`. -/
theorem perm2165743_statistics :
    perm2165743.size = 7 ∧ perm2165743.asc = 2 ∧ perm2165743.des = 4 ∧ perm2165743.lmax = 3 ∧
      perm2165743.rmax = 3 ∧ perm2165743.lmin = 2 ∧ perm2165743.rmin = 2 := by decide

end Perm2165743Witness

end Papers.arxiv_2404_18517
