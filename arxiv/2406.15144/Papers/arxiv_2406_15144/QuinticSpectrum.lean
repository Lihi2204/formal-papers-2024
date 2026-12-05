module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Sergej Parkhomenko,
   "Conformal bootstrap and Heterotic string Gepner models", arXiv:2406.15144 (v1),
   https://arxiv.org/abs/2406.15144. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15144.QuinticMassless

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quintic Gepner Model `(3)^5`: Exact Combinatorics and Sector Uniqueness

Formalizes the combinatorial enumeration and sector-uniqueness arguments of Section 8
(`version_14.tex:870–975`) of Alexander Belavin and Sergej Parkhomenko,
*"Conformal bootstrap and Heterotic string Gepner models"* (`arXiv:2406.15144v1`), under standard
Lean axioms:
* Exact DP enumeration of the `101` chiral primary states with `Q_L = 1` and `305` untwisted
  `G^-_{i,-1/2}` singlet descendants (`(7.305)`).
* Uniqueness and exact counts across all five twisted sectors `w = n γ₀` (`γ₀ = (1,1,1,1,1)`):
  `1` `27`-multiplet in `w = 2 γ₀` (`(7.27)`), `101` `\bar{27}`-multiplets in `w = 0`,
  `5` twisted descendant singlets in `w = γ₀` (`(7.5)`), and `20` twisted `N = 2` primary
  singlets in `w = γ₀` (`(7.20)`), totaling `330` singlets (`305 + 5 + 20`).

Vertex realization, physicality, `(Loc)`, and pairwise `MutuallyLocalFull` across the entire
quintic spectrum are established in `Papers.arxiv_2406_15144.QuinticLocality`.
-/

public section

namespace Papers.arxiv_2406_15144

open TauCeti.IntegralLattice Superconformal

/-! ### 1. Minimal Admissible Group and Exact Quintic Combinatorics (`101`, `305`, `20`) -/

section QuinticCombinatorics

/-- Canonical diagonal generator `γ₀ = (1, 1, 1, 1, 1)` of the minimal admissible group. -/
def quinticGen : Fin 5 → ℤ := fun _ ↦ 1

@[simp]
theorem quinticGen_apply (i : Fin 5) : quinticGen i = 1 := by rfl

/-- The diagonal generator `quinticGen` is an admissible twist for `quinticLevels`. -/
theorem quinticGen_isAdmissible : IsAdmissibleTwist quinticLevels quinticGen :=
  allOnes_isAdmissibleTwist_of_isCritical quinticLevels_isCriticalModel

/-- On `quinticLevels`, `minAdmissibleGroup` is admissible. -/
theorem minAdmissibleGroup_quintic_isAdmissible :
    IsAdmissibleGroup quinticLevels (minAdmissibleGroup quinticLevels) :=
  minAdmissibleGroup_isAdmissible quinticLevels_isCriticalModel

/-- Every integer multiple `m • quinticGen` projects into `orbifoldGroupOfGenerators quinticLevels
{quinticGen}`. -/
theorem zsmul_quinticGen_mem_orbifoldGroup (m : ℤ) :
    twistZModHom quinticLevels (m • quinticGen) ∈
      orbifoldGroupOfGenerators quinticLevels {quinticGen} := by
  have h1 : twistZModHom quinticLevels quinticGen ∈
      orbifoldGroupOfGenerators quinticLevels {quinticGen} := by
    rw [orbifoldGroupOfGenerators_def]
    exact AddSubgroup.subset_closure (Set.mem_image_of_mem _ (Finset.mem_singleton_self _))
  rw [map_zsmul]
  exact AddSubgroup.zsmul_mem _ h1 m

private def countFourSum : ℕ → ℕ → ℕ
  | 0, s => if s = 0 then 1 else 0
  | n + 1, s =>
      (countFourSum n s) +
      (if 1 ≤ s then countFourSum n (s - 1) else 0) +
      (if 2 ≤ s then countFourSum n (s - 2) else 0) +
      (if 3 ≤ s then countFourSum n (s - 3) else 0)

private def countPosSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, s =>
      countPosSum n s +
      (if 1 ≤ s then countFourSum n (s - 1) + countPosSum n (s - 1) else 0) +
      (if 2 ≤ s then countFourSum n (s - 2) + countPosSum n (s - 2) else 0) +
      (if 3 ≤ s then countFourSum n (s - 3) + countPosSum n (s - 3) else 0)

private theorem countFourSum_five_five : countFourSum 5 5 = 101 := by rfl
private theorem countPosSum_five_five : countPosSum 5 5 = 305 := by rfl

private def finConsEmb {n : ℕ} (d : Fin 4) : (Fin n → Fin 4) ↪ (Fin (n + 1) → Fin 4) where
  toFun l := Fin.cons d l
  inj' l₁ l₂ h := funext fun i ↦ by simpa using congrFun h i.succ

private theorem finConsEmb_apply {n : ℕ} (d : Fin 4) (l : Fin n → Fin 4) :
    finConsEmb d l = Fin.cons d l := rfl

private def fourSlice (n s : ℕ) (d : Fin 4) : Finset (Fin (n + 1) → Fin 4) :=
  (Finset.univ.filter fun l : Fin n → Fin 4 ↦ ∑ i, (l i).1 = s - d.1).map (finConsEmb d)

private theorem filter_succ_eq_biUnion (n s : ℕ) :
    (Finset.univ.filter fun l : Fin (n + 1) → Fin 4 ↦ ∑ i, (l i).1 = s) =
      (Finset.univ.filter fun d : Fin 4 ↦ d.1 ≤ s).biUnion (fourSlice n s) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fourSlice,
    Finset.mem_map, finConsEmb_apply]
  constructor
  · intro hl
    rw [Fin.sum_univ_succ] at hl
    refine ⟨l 0, by omega, Fin.tail l, ?_, ?_⟩
    · have htail : ∑ i : Fin n, (Fin.tail l i).1 = ∑ i : Fin n, (l i.succ).1 := rfl
      omega
    · exact funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  · rintro ⟨d, hd, r, hr, rfl⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

private theorem pairwiseDisjoint_fourSlice (n s : ℕ) :
    Set.PairwiseDisjoint (Finset.univ.filter fun d : Fin 4 ↦ d.1 ≤ s : Set (Fin 4))
      (fourSlice n s) := by
  intro d₁ _ d₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro l h1 h2
  simp only [fourSlice, Finset.mem_map, finConsEmb_apply] at h1 h2
  rcases h1 with ⟨r₁, _, rfl⟩
  rcases h2 with ⟨r₂, _, hcons⟩
  have h0 := congrFun hcons 0
  simp only [Fin.cons_zero] at h0
  exact hne h0.symm

private theorem card_fourSlice (n s : ℕ) (d : Fin 4) :
    (fourSlice n s d).card =
      (Finset.univ.filter fun l : Fin n → Fin 4 ↦ ∑ i, (l i).1 = s - d.1).card :=
  Finset.card_map _

private theorem card_filter_sum_eq_countFourSum :
    ∀ n s : ℕ,
      (Finset.univ.filter fun l : Fin n → Fin 4 ↦ ∑ i, (l i).1 = s).card = countFourSum n s
  | 0, s => by
      by_cases hs : s = 0
      · subst hs
        have huniv :
            (Finset.univ.filter fun l : Fin 0 → Fin 4 ↦ ∑ i, (l i).1 = 0) = Finset.univ := by
          ext l; simp
        rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        simp [countFourSum]
      · have hempty :
            (Finset.univ.filter fun l : Fin 0 → Fin 4 ↦ ∑ i, (l i).1 = s) = ∅ := by
          ext l; simp [Ne.symm hs]
        rw [hempty, Finset.card_empty]
        simp [countFourSum, hs]
  | n + 1, s => by
      rw [filter_succ_eq_biUnion, Finset.card_biUnion (pairwiseDisjoint_fourSlice n s)]
      simp_rw [card_fourSlice, card_filter_sum_eq_countFourSum n]
      rw [Finset.sum_filter, Fin.sum_univ_four]
      simp [countFourSum]

private theorem sum_posCount_eq_countPosSum :
    ∀ n s : ℕ,
      ∑ l ∈ Finset.univ.filter (fun l : Fin n → Fin 4 ↦ ∑ i, (l i).1 = s),
        (Finset.univ.filter fun i ↦ 0 < (l i).1).card = countPosSum n s
  | 0, s => by
      simp [countPosSum]
  | n + 1, s => by
      rw [filter_succ_eq_biUnion, Finset.sum_biUnion (pairwiseDisjoint_fourSlice n s)]
      have hslice : ∀ d : Fin 4,
          ∑ l ∈ fourSlice n s d, (Finset.univ.filter fun i ↦ 0 < (l i).1).card =
            (if 0 < d.1 then countFourSum n (s - d.1) else 0) + countPosSum n (s - d.1) := by
        intro d
        rw [fourSlice, Finset.sum_map]
        have hterm : ∀ r : Fin n → Fin 4,
            (Finset.univ.filter fun i : Fin (n + 1) ↦
              0 < (finConsEmb d r i).1).card =
              (if 0 < d.1 then 1 else 0) +
                (Finset.univ.filter fun i : Fin n ↦ 0 < (r i).1).card := fun r ↦ by
          simp only [Finset.card_filter]
          simp only [finConsEmb_apply]
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, card_filter_sum_eq_countFourSum, sum_posCount_eq_countPosSum]
        cases hd : decide (0 < d.1) <;> simp_all
      simp_rw [Finset.sum_filter, hslice]
      rw [Fin.sum_univ_four]
      simp [countPosSum]

/-- Finite set of all quintic chiral primary tuples `l : Fin 5 → Fin 4` with `∑ i, l_i = 5`. -/
def quinticChiralFinset : Finset (Fin 5 → Fin 4) :=
  Finset.univ.filter fun l : Fin 5 → Fin 4 ↦ ∑ i : Fin 5, (l i).1 = 5

/-- Membership characterization of `quinticChiralFinset`. -/
theorem mem_quinticChiralFinset_iff (l : Fin 5 → Fin 4) :
    l ∈ quinticChiralFinset ↔ ∑ i : Fin 5, (l i).1 = 5 := by
  simp [quinticChiralFinset]

/-- Membership in `quinticChiralFinset` is equivalent to `∑ i, l_i / 5 = 1`. -/
theorem mem_quinticChiralFinset_iff_rat (l : Fin 5 → Fin 4) :
    l ∈ quinticChiralFinset ↔ ∑ i : Fin 5, ((l i).1 : ℚ) / 5 = 1 := by
  rw [mem_quinticChiralFinset_iff, ← Finset.sum_div]
  constructor
  · intro h; norm_cast; rw [h]; norm_num
  · intro h
    have hq : ((∑ i : Fin 5, (l i).1 : ℕ) : ℚ) = 5 := by push_cast; linarith
    exact_mod_cast hq

/-- **Exact count of left chiral primaries and `\bar{27}` multiplets (`version_14.tex:872, 892`)**:
there are exactly `101` quintic chiral tuples with `Q = 1`. -/
theorem card_quinticChiralFinset : quinticChiralFinset.card = 101 := by
  rw [quinticChiralFinset, card_filter_sum_eq_countFourSum, countFourSum_five_five]

/-- **Exact count of untwisted `G^-_{i,-1/2}` singlet descendants (`(7.305)`,
`version_14.tex:920`)**: `∑_{l ∈ quinticChiralFinset} #{i | 0 < l_i} = 305`. -/
theorem sum_pos_quinticChiralFinset :
    ∑ l ∈ quinticChiralFinset, (Finset.univ.filter fun i : Fin 5 ↦ 0 < (l i).1).card = 305 := by
  rw [quinticChiralFinset, sum_posCount_eq_countPosSum, countPosSum_five_five]

/-- Finite set of all `305` untwisted singlet labels `(l, j)` with `∑ l_i = 5` and `0 < l_j`. -/
def quinticSinglet305Finset : Finset ((Fin 5 → Fin 4) × Fin 5) :=
  quinticChiralFinset.biUnion fun l ↦
    (Finset.univ.filter fun j : Fin 5 ↦ 0 < (l j).1).image (Prod.mk l)

/-- Exact cardinality `305` of `quinticSinglet305Finset` (`(7.305)`). -/
theorem card_quinticSinglet305Finset : quinticSinglet305Finset.card = 305 := by
  rw [quinticSinglet305Finset, Finset.card_biUnion]
  · simp_rw [Finset.card_image_of_injective _ (Prod.mk_right_injective _)]
    exact sum_pos_quinticChiralFinset
  · intro l₁ _ l₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨l, j⟩ h1 h2
    simp only [Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, h1eq⟩
    rcases h2 with ⟨_, _, h2eq⟩
    exact hne ((congrArg Prod.fst h1eq).trans (congrArg Prod.fst h2eq).symm)

/-- Permutation template `(0, 1, 1, 1, 2)` indexed by the unique position `i₀` of `0` and `i₂ ≠ i₀`
of `2`. -/
def mkTwentiesL (i₀ i₂ : Fin 5) : Fin 5 → Fin 4 :=
  fun i ↦ if i = i₀ then 0 else if i = i₂ then 2 else 1

/-- Definitional evaluation of `mkTwentiesL`. -/
theorem mkTwentiesL_apply (i₀ i₂ i : Fin 5) :
    mkTwentiesL i₀ i₂ i = if i = i₀ then 0 else if i = i₂ then 2 else 1 := by rfl

@[simp]
theorem mkTwentiesL_self_zero (i₀ i₂ : Fin 5) : mkTwentiesL i₀ i₂ i₀ = 0 := by
  simp [mkTwentiesL]

@[simp]
theorem mkTwentiesL_self_two {i₀ i₂ : Fin 5} (hne : i₀ ≠ i₂) : mkTwentiesL i₀ i₂ i₂ = 2 := by
  simp [mkTwentiesL, hne.symm]

theorem mkTwentiesL_other {i₀ i₂ i : Fin 5} (h0 : i ≠ i₀) (h2 : i ≠ i₂) :
    mkTwentiesL i₀ i₂ i = 1 := by
  simp [mkTwentiesL, h0, h2]

/-- Finite set of all `20` permutations of `(0, 1, 1, 1, 2)` representing the twisted primary
singlets `(7.20)`. -/
def quinticTwentiesFinset : Finset (Fin 5 → Fin 4) :=
  Finset.univ.filter fun l : Fin 5 → Fin 4 ↦
    (Finset.univ.filter fun i ↦ l i = 0).card = 1 ∧
    (Finset.univ.filter fun i ↦ l i = 1).card = 3 ∧
    (Finset.univ.filter fun i ↦ l i = 2).card = 1 ∧
    (Finset.univ.filter fun i ↦ l i = 3).card = 0

private theorem mkTwentiesL_mem_quinticTwentiesFinset {i₀ i₂ : Fin 5} (hne : i₀ ≠ i₂) :
    mkTwentiesL i₀ i₂ ∈ quinticTwentiesFinset := by
  rw [quinticTwentiesFinset, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
  · have heq : (Finset.univ.filter fun i ↦ mkTwentiesL i₀ i₂ i = 0) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [mkTwentiesL]
      constructor
      · intro h; by_contra hne0; split_ifs at h <;> exact absurd h (by decide)
      · rintro rfl; simp
    rw [heq, Finset.card_singleton]
  · have heq : (Finset.univ.filter fun i ↦ mkTwentiesL i₀ i₂ i = 1) =
        (Finset.univ.erase i₀).erase i₂ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      rw [mkTwentiesL]
      constructor
      · intro h; by_contra hbad
        rcases eq_or_ne i i₀ with rfl | h0
        · simp at h
        · have hi2 : i = i₂ := by tauto
          subst hi2; simp [hne.symm] at h
      · rintro ⟨h2, h0, -⟩; simp [h0, h2]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · have heq : (Finset.univ.filter fun i ↦ mkTwentiesL i₀ i₂ i = 2) = {i₂} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [mkTwentiesL]
      constructor
      · intro h; by_contra hne2; split_ifs at h <;> exact absurd h (by decide)
      · rintro rfl; simp [hne.symm]
    rw [heq, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mkTwentiesL] at hi
    split_ifs at hi <;> exact absurd hi (by decide)

private theorem eq_mkTwentiesL_of_mem_quinticTwentiesFinset {l : Fin 5 → Fin 4}
    (hl : l ∈ quinticTwentiesFinset) :
    ∃ i₀ i₂ : Fin 5, i₀ ≠ i₂ ∧ l = mkTwentiesL i₀ i₂ := by
  rw [quinticTwentiesFinset, Finset.mem_filter] at hl
  rcases hl with ⟨-, hc0, _, hc2, hc3⟩
  rw [Finset.card_eq_one] at hc0 hc2
  obtain ⟨i₀, hi₀⟩ := hc0
  obtain ⟨i₂, hi₂⟩ := hc2
  have hl0 : l i₀ = 0 := by
    have : i₀ ∈ Finset.univ.filter (fun i ↦ l i = 0) := by
      rw [hi₀]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp this).2
  have hl2 : l i₂ = 2 := by
    have : i₂ ∈ Finset.univ.filter (fun i ↦ l i = 2) := by
      rw [hi₂]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp this).2
  have hne : i₀ ≠ i₂ := by intro h; subst h; rw [hl0] at hl2; contradiction
  refine ⟨i₀, i₂, hne, funext fun i ↦ ?_⟩
  rw [mkTwentiesL]
  by_cases h0 : i = i₀
  · subst h0; simp [hl0]
  · by_cases h2 : i = i₂
    · subst h2; simp [h0, hl2]
    · simp only [h0, h2, ↓reduceIte]
      have hnot0 : l i ≠ 0 := fun hz ↦ h0 (Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hz⟩))
      have hnot2 : l i ≠ 2 := fun hz ↦ h2 (Finset.mem_singleton.mp (hi₂ ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hz⟩))
      have hnot3 : l i ≠ 3 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hc3
        exact fun hz ↦ hc3 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      have h0v : (l i).1 ≠ 0 := fun h ↦ hnot0 (Fin.ext h)
      have h2v : (l i).1 ≠ 2 := fun h ↦ hnot2 (Fin.ext h)
      have h3v : (l i).1 ≠ 3 := fun h ↦ hnot3 (Fin.ext h)
      have hlt := (l i).2
      exact Fin.ext (by omega)

/-- **Exact count `20` of twisted primary singlets `(7.20)` (`version_14.tex:952`)**:
`quinticTwentiesFinset.card = 20`. -/
theorem card_quinticTwentiesFinset : quinticTwentiesFinset.card = 20 := by
  let pairs : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ p.1 ≠ p.2
  have hpairs : pairs.card = 20 := by decide
  have himg : pairs.image (fun p ↦ mkTwentiesL p.1 p.2) = quinticTwentiesFinset := by
    ext l
    simp only [Finset.mem_image, pairs, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨i₀, i₂, hne, rfl⟩
      exact mkTwentiesL_mem_quinticTwentiesFinset hne
    · intro hl
      obtain ⟨i₀, i₂, hne, rfl⟩ := eq_mkTwentiesL_of_mem_quinticTwentiesFinset hl
      exact ⟨i₀, i₂, hne, rfl⟩
  rw [← himg, Finset.card_image_of_injOn]
  · exact hpairs
  · rintro ⟨i₀, i₂⟩ h₁ ⟨j₀, j₂⟩ h₂ heq
    simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hi₀ : i₀ = j₀ := by
      have h := congrFun heq i₀
      dsimp only at h
      rw [mkTwentiesL_self_zero, mkTwentiesL] at h
      split_ifs at h with h0 h2
      · exact h0
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    have hi₂ : i₂ = j₂ := by
      have h := congrFun heq i₂
      dsimp only at h
      rw [mkTwentiesL_self_two h₁, mkTwentiesL] at h
      split_ifs at h with h0 h2
      · exact absurd h (by decide)
      · exact h2
      · exact absurd h (by decide)
    exact Prod.ext hi₀ hi₂

end QuinticCombinatorics

/-! ### 2. Uniqueness of Twisted Quintic Sectors `(7.27)`, `\bar{27}`, `(7.5)`, `(7.20)` -/

section SectorUniqueness

/-- Coordinate-level orbifold spectral-flow / field-identification matching at twist `n : Fin 5`
(`q_L ≡ q_R + 2n` directly or `q_L ≡ q_R + 5 + 2n` under `(l, q) ↔ (3 - l, q + 5)` mod `10`). -/
def IsQuinticFactorMatched (n : Fin 5) (a : Fin 4) (qL : ℤ) (b : Fin 4) (qR : ℤ) : Prop :=
  (a = b ∧ (qL - (qR + 2 * (n : ℤ))) % 10 = 0) ∨
    (a.1 + b.1 = 3 ∧ (qL - (qR + 5 + 2 * (n : ℤ))) % 10 = 0)

theorem isQuinticFactorMatched_def (n : Fin 5) (a : Fin 4) (qL : ℤ) (b : Fin 4) (qR : ℤ) :
    IsQuinticFactorMatched n a qL b qR =
      ((a = b ∧ (qL - (qR + 2 * (n : ℤ))) % 10 = 0) ∨
        (a.1 + b.1 = 3 ∧ (qL - (qR + 5 + 2 * (n : ℤ))) % 10 = 0)) := by rfl

private theorem factor_chiral_chiral_cases (n : Fin 5) (a b : Fin 4)
    (hm : IsQuinticFactorMatched n a (a.1 : ℤ) b (b.1 : ℤ)) :
    (n = 0 ∧ b = a) ∨
      (n = 1 ∧ a = 0 ∧ b = 3) ∨
      (n = 2 ∧ a = 1 ∧ b = 2) ∨
      (n = 3 ∧ a = 2 ∧ b = 1) ∨
      (n = 4 ∧ a = 3 ∧ b = 0) := by
  rw [isQuinticFactorMatched_def] at hm
  fin_cases n <;> fin_cases a <;> fin_cases b <;> simp at hm ⊢

/-- **Uniqueness of the `1` `27`-multiplet (`(7.27)`) and `101` `\bar{27}`-multiplets
(`version_14.tex:870–904`)**: among left chiral primaries (`Q_L = 1`) and right chiral primaries
matched in twisted sector `n : Fin 5`,
1. `Q_R = 2` (`27`) occurs uniquely at `n = 2` with `l_L = (1,1,1,1,1)` and `l_R = (2,2,2,2,2)`;
2. `Q_R = 1` (`\bar{27}`) occurs uniquely at `n = 0` with `l_L = l_R ∈ quinticChiralFinset`
   (`101` states). -/
theorem quintic_chiral_chiral_uniqueness (n : Fin 5) (lL lR : Fin 5 → Fin 4)
    (hsumL : ∑ i : Fin 5, ((lL i).1 : ℚ) / 5 = 1)
    (hm : ∀ i : Fin 5, IsQuinticFactorMatched n (lL i) ((lL i).1 : ℤ) (lR i) ((lR i).1 : ℤ)) :
    ((∑ i : Fin 5, ((lR i).1 : ℚ) / 5 = 2) →
      n = 2 ∧ (∀ i, lL i = 1) ∧ (∀ i, lR i = 2)) ∧
    ((∑ i : Fin 5, ((lR i).1 : ℚ) / 5 = 1) →
      n = 0 ∧ lL ∈ quinticChiralFinset ∧ lR = lL) := by
  have hL : lL ∈ quinticChiralFinset := (mem_quinticChiralFinset_iff_rat lL).mpr hsumL
  have hL5 : ∑ i : Fin 5, (lL i).1 = 5 := (mem_quinticChiralFinset_iff lL).mp hL
  have hcase : ∀ i : Fin 5,
      (n = 0 ∧ lR i = lL i) ∨
        (n = 1 ∧ lL i = 0 ∧ lR i = 3) ∨
        (n = 2 ∧ lL i = 1 ∧ lR i = 2) ∨
        (n = 3 ∧ lL i = 2 ∧ lR i = 1) ∨
        (n = 4 ∧ lL i = 3 ∧ lR i = 0) :=
    fun i ↦ factor_chiral_chiral_cases n (lL i) (lR i) (hm i)
  refine ⟨fun hR2 ↦ ?_, fun hR1 ↦ ?_⟩
  · have hR10 : ∑ i : Fin 5, (lR i).1 = 10 := by
      rw [← Finset.sum_div] at hR2
      have hq : ((∑ i : Fin 5, (lR i).1 : ℕ) : ℚ) = 10 := by push_cast; linarith
      exact_mod_cast hq
    fin_cases n
    · have hEq : ∀ i, lR i = lL i := fun i ↦ by
        rcases hcase i with ⟨-, h⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact h
        all_goals exact absurd hbad (by decide)
      have : ∑ i : Fin 5, (lR i).1 = ∑ i : Fin 5, (lL i).1 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hEq i]
      omega
    · have h0 : ∀ i, (lL i).1 = 0 := fun i ↦ by
        rcases hcase i with ⟨hbad, _⟩ | ⟨-, h, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact absurd hbad (by decide)
        · simp [h]
        all_goals exact absurd hbad (by decide)
      have : ∑ i : Fin 5, (lL i).1 = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
      omega
    · refine ⟨rfl, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · rcases hcase i with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, ha, hb⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · first | exact ha | exact hb
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
    · have h2 : ∀ i, (lL i).1 = 2 := fun i ↦ by
        rcases hcase i with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h, _⟩ | ⟨hbad, _⟩
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · simp [h]
        · exact absurd hbad (by decide)
      have : ∑ i : Fin 5, (lL i).1 = 10 := by simp [h2]
      omega
    · have h3 : ∀ i, (lL i).1 = 3 := fun i ↦ by
        rcases hcase i with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h, _⟩
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · simp [h]
      have : ∑ i : Fin 5, (lL i).1 = 15 := by simp [h3]
      omega
  · have hR5 : ∑ i : Fin 5, (lR i).1 = 5 := (mem_quinticChiralFinset_iff lR).mp
      ((mem_quinticChiralFinset_iff_rat lR).mpr hR1)
    fin_cases n
    · refine ⟨rfl, hL, funext fun i ↦ ?_⟩
      rcases hcase i with ⟨-, h⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
      · exact h
      all_goals exact absurd hbad (by decide)
    · have h0 : ∀ i, (lL i).1 = 0 := fun i ↦ by
        rcases hcase i with ⟨hbad, _⟩ | ⟨-, h, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact absurd hbad (by decide)
        · simp [h]
        all_goals exact absurd hbad (by decide)
      have : ∑ i : Fin 5, (lL i).1 = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
      omega
    · have h2 : ∀ i, (lR i).1 = 2 := fun i ↦ by
        rcases hcase i with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, _, h⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · simp [h]
        all_goals exact absurd hbad (by decide)
      have : ∑ i : Fin 5, (lR i).1 = 10 := by simp [h2]
      omega
    · have h2 : ∀ i, (lL i).1 = 2 := fun i ↦ by
        rcases hcase i with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h, _⟩ | ⟨hbad, _⟩
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · simp [h]
        · exact absurd hbad (by decide)
      have : ∑ i : Fin 5, (lL i).1 = 10 := by simp [h2]
      omega
    · have h3 : ∀ i, (lL i).1 = 3 := fun i ↦ by
        rcases hcase i with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h, _⟩
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · simp [h]
      have : ∑ i : Fin 5, (lL i).1 = 15 := by simp [h3]
      omega

/-- **Unitarity and non-vanishing characterization of untwisted `G^-_{j,-1/2}` singlet
descendants (`(7.305)`)**: for any unitary `N = 2` representation vector `v ≠ 0` of chiral
primary weight/charge `Δ_j = Q_j / 2`, `rep.gMinus 0 v ≠ 0` iff `0 < Q_j`, matching the
fundamental-range condition `(3, l_j, l_j, 2).InFundamentalRange ↔ 0 < l_j` and giving
`305` states. -/
theorem quintic_descendant_singlet_iff {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (rep : LieSuperalgebra.N2Superconformal.NSUnitaryRepresentation 𝕜 V)
    (l : Fin 4) {v : V} (hv : v ≠ 0)
    (hch : rep.IsChiralPrimary v (((l.1 : ℝ) / 5) / 2) ((l.1 : ℝ) / 5)) :
    let x : N2MinimalModelLabel 3 :=
      ⟨l.1, l.1, 2, by omega, by simp⟩
    (rep.gMinus 0 v ≠ 0 ↔ 0 < l.1) ∧ (x.InFundamentalRange ↔ 0 < l.1) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [rep.chiralPrimary_gMinus_neg_half_ne_zero_iff hv hch]
    exact ⟨fun h ↦ by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h,
      fun h ↦ by positivity⟩
  · rw [N2MinimalModelLabel.inFundamentalRange_iff]
    change |((l.1 : ℤ)) - 2| ≤ (l.1 : ℤ) ↔ 0 < l.1
    fin_cases l <;> simp

/-- **Uniqueness of the `5` twisted descendant singlets (`(7.5)`, `version_14.tex:934–949`)**:
among anti-chiral left primaries (`Q_L = -1`) paired with chiral right primaries (`Q_R = +1`,
acted on by `G^-_{j,-1/2}`), matched states exist ONLY at `n = 4` (`-γ₀`) with `l_L = l_R =
(1, 1, 1, 1, 1)`. Dually, for chiral left primaries (`Q_L = 1`) paired with anti-chiral right
primaries (`Q_R = -1`, `G^+_{j,-1/2}`), matched states exist ONLY at `n = 1` (`γ₀`) with
`l_L = l_R = (1, 1, 1, 1, 1)`. -/
theorem quintic_twisted_descendant_singlet_uniqueness (n : Fin 5) (lL lR : Fin 5 → Fin 4)
    (hsumL : ∑ i : Fin 5, ((lL i).1 : ℚ) / 5 = 1)
    (hsumR : ∑ i : Fin 5, ((lR i).1 : ℚ) / 5 = 1) :
    ((∀ i, IsQuinticFactorMatched n (lL i) (-(lL i).1 : ℤ) (lR i) (lR i).1) →
      n = 4 ∧ (∀ i, lL i = 1) ∧ (∀ i, lR i = 1)) ∧
    ((∀ i, IsQuinticFactorMatched n (lL i) (lL i).1 (lR i) (-(lR i).1 : ℤ)) →
      n = 1 ∧ (∀ i, lL i = 1) ∧ (∀ i, lR i = 1)) := by
  have hL5 : ∑ i : Fin 5, (lL i).1 = 5 := (mem_quinticChiralFinset_iff lL).mp
    ((mem_quinticChiralFinset_iff_rat lL).mpr hsumL)
  have hR5 : ∑ i : Fin 5, (lR i).1 = 5 := (mem_quinticChiralFinset_iff lR).mp
    ((mem_quinticChiralFinset_iff_rat lR).mpr hsumR)
  have hopp1 : ∀ i, IsQuinticFactorMatched n (lL i) (-(lL i).1 : ℤ) (lR i) (lR i).1 →
      (n = 0 ∧ lL i = 0 ∧ lR i = 0) ∨ (n = 1 ∧ (lL i).1 + (lR i).1 = 3) ∨
      (n = 2 ∧ lL i = 3 ∧ lR i = 3) ∨ (n = 3 ∧ lL i = 2 ∧ lR i = 2) ∨
      (n = 4 ∧ lL i = 1 ∧ lR i = 1) := by
    intro i hm
    rw [isQuinticFactorMatched_def] at hm
    fin_cases n <;>
      · generalize ha : lL i = a at hm ⊢
        generalize hb : lR i = b at hm ⊢
        fin_cases a <;> fin_cases b <;> simp at hm ⊢
  have hopp2 : ∀ i, IsQuinticFactorMatched n (lL i) (lL i).1 (lR i) (-(lR i).1 : ℤ) →
      (n = 0 ∧ lL i = 0 ∧ lR i = 0) ∨ (n = 1 ∧ lL i = 1 ∧ lR i = 1) ∨
      (n = 2 ∧ lL i = 2 ∧ lR i = 2) ∨ (n = 3 ∧ lL i = 3 ∧ lR i = 3) ∨
      (n = 4 ∧ (lL i).1 + (lR i).1 = 3) := by
    intro i hm
    rw [isQuinticFactorMatched_def] at hm
    fin_cases n <;>
      · generalize ha : lL i = a at hm ⊢
        generalize hb : lR i = b at hm ⊢
        fin_cases a <;> fin_cases b <;> simp at hm ⊢
  refine ⟨fun hall ↦ ?_, fun hall ↦ ?_⟩
  · fin_cases n
    · have h0 : ∀ i, (lL i).1 = 0 := fun i ↦ by
        rcases hopp1 i (hall i) with ⟨-, h, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · simp [h]
        all_goals exact absurd hbad (by decide)
      have : ∑ i : Fin 5, (lL i).1 = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
      omega
    · have h3 : ∀ i, (lL i).1 + (lR i).1 = 3 := fun i ↦ by
        rcases hopp1 i (hall i) with ⟨hbad, _⟩ | ⟨-, h⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact absurd hbad (by decide)
        · exact h
        all_goals exact absurd hbad (by decide)
      have : ∑ i : Fin 5, ((lL i).1 + (lR i).1) = 15 := by simp [h3]
      rw [Finset.sum_add_distrib] at this
      omega
    · have h3 : ∀ i, (lL i).1 = 3 := fun i ↦ by
        rcases hopp1 i (hall i) with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · simp [h]
        all_goals exact absurd hbad (by decide)
      have : ∑ i : Fin 5, (lL i).1 = 15 := by simp [h3]
      omega
    · have h2 : ∀ i, (lL i).1 = 2 := fun i ↦ by
        rcases hopp1 i (hall i) with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h, _⟩ | ⟨hbad, _⟩
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · simp [h]
        · exact absurd hbad (by decide)
      have : ∑ i : Fin 5, (lL i).1 = 10 := by simp [h2]
      omega
    · refine ⟨rfl, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · rcases hopp1 i (hall i) with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, ha, hb⟩
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · first | exact ha | exact hb
  · fin_cases n
    · have h0 : ∀ i, (lL i).1 = 0 := fun i ↦ by
        rcases hopp2 i (hall i) with ⟨-, h, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · simp [h]
        all_goals exact absurd hbad (by decide)
      have : ∑ i : Fin 5, (lL i).1 = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
      omega
    · refine ⟨rfl, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · rcases hopp2 i (hall i) with ⟨hbad, _⟩ | ⟨-, ha, hb⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact absurd hbad (by decide)
        · first | exact ha | exact hb
        all_goals exact absurd hbad (by decide)
    · have h2 : ∀ i, (lL i).1 = 2 := fun i ↦ by
        rcases hopp2 i (hall i) with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · simp [h]
        all_goals exact absurd hbad (by decide)
      have : ∑ i : Fin 5, (lL i).1 = 10 := by simp [h2]
      omega
    · have h3 : ∀ i, (lL i).1 = 3 := fun i ↦ by
        rcases hopp2 i (hall i) with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h, _⟩ | ⟨hbad, _⟩
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · simp [h]
        · exact absurd hbad (by decide)
      have : ∑ i : Fin 5, (lL i).1 = 15 := by simp [h3]
      omega
    · have h3 : ∀ i, (lL i).1 + (lR i).1 = 3 := fun i ↦ by
        rcases hopp2 i (hall i) with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h⟩
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · exact absurd hbad (by decide)
        · exact h
      have : ∑ i : Fin 5, ((lL i).1 + (lR i).1) = 15 := by simp [h3]
      rw [Finset.sum_add_distrib] at this
      omega

private theorem primary_factor_classify (n : Fin 5) (a : Fin 4)
    (x : N2MinimalModelLabel 3) (hs : x.s = 0) (hr : x.InFundamentalRange)
    (hm : IsQuinticFactorMatched n a (a.1 : ℤ) ⟨x.l, Nat.lt_succ_of_le x.l_le⟩ x.q) :
    (n = 0 ∧ x.l = a.1 ∧ x.q = a.1) ∨
    (n = 1 ∧ ((a = 0 ∧ x.l = 3 ∧ x.q = 3) ∨ (a = 1 ∧ x.l = 1 ∧ x.q = -1) ∨
              (a = 2 ∧ x.l = 2 ∧ x.q = 0) ∨ (a = 3 ∧ x.l = 3 ∧ x.q = 1))) ∨
    (n = 2 ∧ ((a = 0 ∧ x.l = 3 ∧ x.q = 1) ∨ (a = 1 ∧ x.l = 2 ∧ x.q = 2) ∨
              (a = 2 ∧ x.l = 2 ∧ x.q = -2) ∨ (a = 3 ∧ x.l = 3 ∧ x.q = -1))) ∨
    (n = 3 ∧ ((a = 0 ∧ x.l = 3 ∧ x.q = -1) ∨ (a = 1 ∧ x.l = 2 ∧ x.q = 0) ∨
              (a = 2 ∧ x.l = 1 ∧ x.q = 1) ∨ (a = 3 ∧ x.l = 3 ∧ x.q = -3))) ∨
    (n = 4 ∧ ((a = 0 ∧ x.l = 3 ∧ x.q = -3) ∨ (a = 1 ∧ x.l = 2 ∧ x.q = -2) ∨
              (a = 2 ∧ x.l = 1 ∧ x.q = -1) ∨ (a = 3 ∧ x.l = 0 ∧ x.q = 0))) := by
  have hrange := (N2MinimalModelLabel.inFundamentalRange_of_s_eq_zero hs).mp hr
  have hpar := x.parity
  rw [hs] at hpar
  have hl_le : x.l ≤ 3 := x.l_le
  have hq_lo : -(x.l : ℤ) ≤ x.q := (abs_le.mp hrange).1
  have hq_hi : x.q ≤ (x.l : ℤ) := (abs_le.mp hrange).2
  rw [isQuinticFactorMatched_def] at hm
  have hq_cases : x.q = -3 ∨ x.q = -2 ∨ x.q = -1 ∨ x.q = 0 ∨ x.q = 1 ∨ x.q = 2 ∨ x.q = 3 := by
    omega
  have hl_cases : x.l = 0 ∨ x.l = 1 ∨ x.l = 2 ∨ x.l = 3 := by omega
  fin_cases n <;> fin_cases a <;>
    rcases hl_cases with hl | hl | hl | hl <;>
    rcases hq_cases with hq | hq | hq | hq | hq | hq | hq <;>
    simp [hl, hq] at hm hpar hq_lo hq_hi ⊢

private theorem sum_four_countVal (l : Fin 5 → Fin 4) (f : Fin 4 → ℤ) :
    ∑ i : Fin 5, f (l i) =
      ∑ v : Fin 4, ((Finset.univ.filter fun i ↦ l i = v).card : ℤ) * f v := by
  have hpart : (Finset.univ : Finset (Fin 5)) =
      Finset.univ.biUnion (fun v : Fin 4 ↦ Finset.univ.filter fun i ↦ l i = v) := by
    ext i; simp
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))
      (fun v : Fin 4 ↦ Finset.univ.filter fun i ↦ l i = v) := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hconst : ∑ i ∈ Finset.univ.filter (fun i ↦ l i = v), f (l i) =
      ∑ _ ∈ Finset.univ.filter (fun i ↦ l i = v), f v :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      rw [hi.2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

private def fin4Lookup (a0 a1 a2 a3 : ℤ) : Fin 4 → ℤ
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3

/-- **Uniqueness and exact enumeration (`20` states) of twisted `N = 2` primary singlets
(`(7.20)`, `version_14.tex:952–974`)**: any matched quintic NS primary (`s_R = 0`,
`InFundamentalRange`) with `Q_L = 1`, `Q_R = 0`, `Δ_{R,int} = 1` occurs ONLY in `n = 1` (`γ₀`),
forces `l_L ∈ quinticTwentiesFinset` (permutation of `(0, 1, 1, 1, 2)`), and determines
`(l_R, q_R)` as the corresponding permutation of `((3, 1, 1, 1, 2), (3, -1, -1, -1, 0))`. -/
theorem quintic_twisted_primary_singlet_uniqueness (n : Fin 5) (lL : Fin 5 → Fin 4)
    (xR : Fin 5 → N2MinimalModelLabel 3)
    (hs : ∀ i, (xR i).s = 0) (hr : ∀ i, (xR i).InFundamentalRange)
    (hsumL : ∑ i : Fin 5, ((lL i).1 : ℚ) / 5 = 1)
    (hQR : ∑ i : Fin 5, (xR i).charge = 0)
    (hΔR : ∑ i : Fin 5, (xR i).weight = 1)
    (hm : ∀ i : Fin 5,
      IsQuinticFactorMatched n (lL i) ((lL i).1 : ℤ) ⟨(xR i).l, Nat.lt_succ_of_le (xR i).l_le⟩
        (xR i).q) :
    n = 1 ∧ lL ∈ quinticTwentiesFinset ∧
      ∀ i : Fin 5,
        (lL i = 0 → (xR i).l = 3 ∧ (xR i).q = 3) ∧
        (lL i = 1 → (xR i).l = 1 ∧ (xR i).q = -1) ∧
        (lL i = 2 → (xR i).l = 2 ∧ (xR i).q = 0) := by
  have hL5 : (∑ i : Fin 5, ((lL i).1 : ℤ)) = 5 := by
    have hn := (mem_quinticChiralFinset_iff lL).mp ((mem_quinticChiralFinset_iff_rat lL).mpr hsumL)
    exact_mod_cast hn
  have hQR0 : ∑ i : Fin 5, (xR i).q = 0 := by
    have hq : ∑ i : Fin 5, ((xR i).q : ℚ) / 5 = 0 := by
      simpa [N2MinimalModelLabel.charge_def, hs, show (3 : ℚ) + 2 = 5 by norm_num] using hQR
    rw [← Finset.sum_div] at hq
    have hz : ((∑ i : Fin 5, (xR i).q : ℤ) : ℚ) = 0 := by push_cast; linarith
    exact_mod_cast hz
  have hΔ20 : ∑ i : Fin 5, (((xR i).l : ℤ) * ((xR i).l + 2) - (xR i).q ^ 2) = 20 := by
    have hz : ((∑ i : Fin 5, (((xR i).l : ℤ) * ((xR i).l + 2) - (xR i).q ^ 2) : ℤ) : ℚ) = 20 := by
      have hmul := congrArg (fun t : ℚ ↦ 20 * t) hΔR
      rw [Finset.mul_sum] at hmul
      have hterm : ∑ i : Fin 5, (20 : ℚ) * (xR i).weight =
          ((∑ i : Fin 5, (((xR i).l : ℤ) * ((xR i).l + 2) - (xR i).q ^ 2) : ℤ) : ℚ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [N2MinimalModelLabel.weight_def, hs i]
        push_cast; norm_num; ring
      rw [← hterm, hmul]
      norm_num
    exact_mod_cast hz
  let c0 : ℤ := (Finset.univ.filter fun i ↦ lL i = 0).card
  let c1 : ℤ := (Finset.univ.filter fun i ↦ lL i = 1).card
  let c2 : ℤ := (Finset.univ.filter fun i ↦ lL i = 2).card
  let c3 : ℤ := (Finset.univ.filter fun i ↦ lL i = 3).card
  have hc0_nn : 0 ≤ c0 := Int.natCast_nonneg _
  have hc1_nn : 0 ≤ c1 := Int.natCast_nonneg _
  have hc2_nn : 0 ≤ c2 := Int.natCast_nonneg _
  have hc3_nn : 0 ≤ c3 := Int.natCast_nonneg _
  have hc_sum : c0 + c1 + c2 + c3 = 5 := by
    have h1 := sum_four_countVal lL (fun _ ↦ 1)
    rw [Fin.sum_univ_four] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    change (5 : ℤ) = c0 + c1 + c2 + c3 at h1
    linarith
  have hL_c : c1 + 2 * c2 + 3 * c3 = 5 := by
    have h1 := sum_four_countVal lL (fun v ↦ (v.1 : ℤ))
    rw [Fin.sum_univ_four, hL5] at h1
    change (5 : ℤ) = c0 * (0 : ℤ) + c1 * (1 : ℤ) + c2 * (2 : ℤ) + c3 * (3 : ℤ) at h1
    linarith
  have hpc : ∀ i, _ := fun i ↦ primary_factor_classify n (lL i) (xR i) (hs i) (hr i) (hm i)
  fin_cases n
  · exfalso
    have hq_eq : ∀ i, (xR i).q = ((lL i).1 : ℤ) := fun i ↦ by
      rcases hpc i with ⟨-, _, hq⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
      · exact hq
      all_goals exact absurd hbad (by decide)
    have : ∑ i : Fin 5, (xR i).q = ∑ i : Fin 5, ((lL i).1 : ℤ) :=
      Finset.sum_congr rfl fun i _ ↦ hq_eq i
    omega
  · have hq_fun : ∀ i, (xR i).q = fin4Lookup 3 (-1) 0 1 (lL i) := fun i ↦ by
      rcases hpc i with ⟨hbad, _⟩ | ⟨-, h⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
      · exact absurd hbad (by decide)
      · rcases h with ⟨hlL, _, hq⟩ | ⟨hlL, _, hq⟩ | ⟨hlL, _, hq⟩ | ⟨hlL, _, hq⟩ <;>
          simp [hlL, hq, fin4Lookup]
      all_goals exact absurd hbad (by decide)
    have hd_fun : ∀ i, (((xR i).l : ℤ) * ((xR i).l + 2) - (xR i).q ^ 2) =
        fin4Lookup 6 2 8 14 (lL i) := fun i ↦ by
      rcases hpc i with ⟨hbad, _⟩ | ⟨-, h⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
      · exact absurd hbad (by decide)
      · rcases h with ⟨hlL, hl, hq⟩ | ⟨hlL, hl, hq⟩ | ⟨hlL, hl, hq⟩ | ⟨hlL, hl, hq⟩ <;>
          simp [hlL, hl, hq, fin4Lookup]
      all_goals exact absurd hbad (by decide)
    have hQ_c : 3 * c0 - c1 + c3 = 0 := by
      have h1 := sum_four_countVal lL (fin4Lookup 3 (-1) 0 1)
      rw [Fin.sum_univ_four] at h1
      have heq : ∑ i : Fin 5, (xR i).q = ∑ i : Fin 5, fin4Lookup 3 (-1) 0 1 (lL i) :=
        Finset.sum_congr rfl fun i _ ↦ hq_fun i
      rw [← heq, hQR0] at h1
      change (0 : ℤ) = c0 * 3 + c1 * (-1) + c2 * 0 + c3 * 1 at h1
      linarith
    have hD_c : 6 * c0 + 2 * c1 + 8 * c2 + 14 * c3 = 20 := by
      have h1 := sum_four_countVal lL (fin4Lookup 6 2 8 14)
      rw [Fin.sum_univ_four] at h1
      have heq : ∑ i : Fin 5, (((xR i).l : ℤ) * ((xR i).l + 2) - (xR i).q ^ 2) =
          ∑ i : Fin 5, fin4Lookup 6 2 8 14 (lL i) :=
        Finset.sum_congr rfl fun i _ ↦ hd_fun i
      rw [← heq, hΔ20] at h1
      change (20 : ℤ) = c0 * 6 + c1 * 2 + c2 * 8 + c3 * 14 at h1
      linarith
    have hc01 : c0 = 1 ∧ c1 = 3 ∧ c2 = 1 ∧ c3 = 0 := by omega
    refine ⟨rfl, ?_, fun i ↦ ?_⟩
    · rw [quinticTwentiesFinset, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, by omega, by omega, by omega, by omega⟩
    · refine ⟨?_, ?_, ?_⟩ <;> intro hl <;>
      · rcases hpc i with ⟨hbad, _⟩ | ⟨-, h⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact absurd hbad (by decide)
        · rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp_all
        all_goals exact absurd hbad (by decide)
  · exfalso
    have hq_fun : ∀ i, (xR i).q = fin4Lookup 1 2 (-2) (-1) (lL i) := fun i ↦ by
      rcases hpc i with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
      · exact absurd hbad (by decide)
      · exact absurd hbad (by decide)
      · rcases h with ⟨hlL, _, hq⟩ | ⟨hlL, _, hq⟩ | ⟨hlL, _, hq⟩ | ⟨hlL, _, hq⟩ <;>
          simp [hlL, hq, fin4Lookup]
      all_goals exact absurd hbad (by decide)
    have hd_fun : ∀ i, (((xR i).l : ℤ) * ((xR i).l + 2) - (xR i).q ^ 2) =
        fin4Lookup 14 4 4 14 (lL i) := fun i ↦ by
      rcases hpc i with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
      · exact absurd hbad (by decide)
      · exact absurd hbad (by decide)
      · rcases h with ⟨hlL, hl, hq⟩ | ⟨hlL, hl, hq⟩ | ⟨hlL, hl, hq⟩ | ⟨hlL, hl, hq⟩ <;>
          simp [hlL, hl, hq, fin4Lookup]
      all_goals exact absurd hbad (by decide)
    have hQ_c : c0 + 2 * c1 - 2 * c2 - c3 = 0 := by
      have h1 := sum_four_countVal lL (fin4Lookup 1 2 (-2) (-1))
      rw [Fin.sum_univ_four] at h1
      have heq : ∑ i : Fin 5, (xR i).q = ∑ i : Fin 5, fin4Lookup 1 2 (-2) (-1) (lL i) :=
        Finset.sum_congr rfl fun i _ ↦ hq_fun i
      rw [← heq, hQR0] at h1
      change (0 : ℤ) = c0 * 1 + c1 * 2 + c2 * (-2) + c3 * (-1) at h1
      linarith
    have hD_c : 14 * c0 + 4 * c1 + 4 * c2 + 14 * c3 = 20 := by
      have h1 := sum_four_countVal lL (fin4Lookup 14 4 4 14)
      rw [Fin.sum_univ_four] at h1
      have heq : ∑ i : Fin 5, (((xR i).l : ℤ) * ((xR i).l + 2) - (xR i).q ^ 2) =
          ∑ i : Fin 5, fin4Lookup 14 4 4 14 (lL i) :=
        Finset.sum_congr rfl fun i _ ↦ hd_fun i
      rw [← heq, hΔ20] at h1
      change (20 : ℤ) = c0 * 14 + c1 * 4 + c2 * 4 + c3 * 14 at h1
      linarith
    omega
  · exfalso
    have hq_fun : ∀ i, (xR i).q = fin4Lookup (-1) 0 1 (-3) (lL i) := fun i ↦ by
      rcases hpc i with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h⟩ | ⟨hbad, _⟩
      · exact absurd hbad (by decide)
      · exact absurd hbad (by decide)
      · exact absurd hbad (by decide)
      · rcases h with ⟨hlL, _, hq⟩ | ⟨hlL, _, hq⟩ | ⟨hlL, _, hq⟩ | ⟨hlL, _, hq⟩ <;>
          simp [hlL, hq, fin4Lookup]
      · exact absurd hbad (by decide)
    have hd_fun : ∀ i, (((xR i).l : ℤ) * ((xR i).l + 2) - (xR i).q ^ 2) =
        fin4Lookup 14 8 2 6 (lL i) := fun i ↦ by
      rcases hpc i with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h⟩ | ⟨hbad, _⟩
      · exact absurd hbad (by decide)
      · exact absurd hbad (by decide)
      · exact absurd hbad (by decide)
      · rcases h with ⟨hlL, hl, hq⟩ | ⟨hlL, hl, hq⟩ | ⟨hlL, hl, hq⟩ | ⟨hlL, hl, hq⟩ <;>
          simp [hlL, hl, hq, fin4Lookup]
      · exact absurd hbad (by decide)
    have hQ_c : -c0 + c2 - 3 * c3 = 0 := by
      have h1 := sum_four_countVal lL (fin4Lookup (-1) 0 1 (-3))
      rw [Fin.sum_univ_four] at h1
      have heq : ∑ i : Fin 5, (xR i).q = ∑ i : Fin 5, fin4Lookup (-1) 0 1 (-3) (lL i) :=
        Finset.sum_congr rfl fun i _ ↦ hq_fun i
      rw [← heq, hQR0] at h1
      change (0 : ℤ) = c0 * (-1) + c1 * 0 + c2 * 1 + c3 * (-3) at h1
      linarith
    have hD_c : 14 * c0 + 8 * c1 + 2 * c2 + 6 * c3 = 20 := by
      have h1 := sum_four_countVal lL (fin4Lookup 14 8 2 6)
      rw [Fin.sum_univ_four] at h1
      have heq : ∑ i : Fin 5, (((xR i).l : ℤ) * ((xR i).l + 2) - (xR i).q ^ 2) =
          ∑ i : Fin 5, fin4Lookup 14 8 2 6 (lL i) :=
        Finset.sum_congr rfl fun i _ ↦ hd_fun i
      rw [← heq, hΔ20] at h1
      change (20 : ℤ) = c0 * 14 + c1 * 8 + c2 * 2 + c3 * 6 at h1
      linarith
    omega
  · exfalso
    have hq_fun : ∀ i, (xR i).q = fin4Lookup (-3) (-2) (-1) 0 (lL i) := fun i ↦ by
      rcases hpc i with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h⟩
      · exact absurd hbad (by decide)
      · exact absurd hbad (by decide)
      · exact absurd hbad (by decide)
      · exact absurd hbad (by decide)
      · rcases h with ⟨hlL, _, hq⟩ | ⟨hlL, _, hq⟩ | ⟨hlL, _, hq⟩ | ⟨hlL, _, hq⟩ <;>
          simp [hlL, hq, fin4Lookup]
    have hd_fun : ∀ i, (((xR i).l : ℤ) * ((xR i).l + 2) - (xR i).q ^ 2) =
        fin4Lookup 6 4 2 0 (lL i) := fun i ↦ by
      rcases hpc i with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨-, h⟩
      · exact absurd hbad (by decide)
      · exact absurd hbad (by decide)
      · exact absurd hbad (by decide)
      · exact absurd hbad (by decide)
      · rcases h with ⟨hlL, hl, hq⟩ | ⟨hlL, hl, hq⟩ | ⟨hlL, hl, hq⟩ | ⟨hlL, hl, hq⟩ <;>
          simp [hlL, hl, hq, fin4Lookup]
    have hQ_c : -3 * c0 - 2 * c1 - c2 = 0 := by
      have h1 := sum_four_countVal lL (fin4Lookup (-3) (-2) (-1) 0)
      rw [Fin.sum_univ_four] at h1
      have heq : ∑ i : Fin 5, (xR i).q = ∑ i : Fin 5, fin4Lookup (-3) (-2) (-1) 0 (lL i) :=
        Finset.sum_congr rfl fun i _ ↦ hq_fun i
      rw [← heq, hQR0] at h1
      change (0 : ℤ) = c0 * (-3) + c1 * (-2) + c2 * (-1) + c3 * 0 at h1
      linarith
    have hD_c : 6 * c0 + 4 * c1 + 2 * c2 = 20 := by
      have h1 := sum_four_countVal lL (fin4Lookup 6 4 2 0)
      rw [Fin.sum_univ_four] at h1
      have heq : ∑ i : Fin 5, (((xR i).l : ℤ) * ((xR i).l + 2) - (xR i).q ^ 2) =
          ∑ i : Fin 5, fin4Lookup 6 4 2 0 (lL i) :=
        Finset.sum_congr rfl fun i _ ↦ hd_fun i
      rw [← heq, hΔ20] at h1
      change (20 : ℤ) = c0 * 6 + c1 * 4 + c2 * 2 + c3 * 0 at h1
      linarith
    omega

/-- **Total quintic singlet count (`version_14.tex:974`)**: `305 + 5 + 20 = 330`. -/
theorem quintic_total_singlets_eq_330 :
    quinticSinglet305Finset.card + Fintype.card (Fin 5) + quinticTwentiesFinset.card = 330 := by
  rw [card_quinticSinglet305Finset, Fintype.card_fin, card_quinticTwentiesFinset]

end SectorUniqueness

end Papers.arxiv_2406_15144
