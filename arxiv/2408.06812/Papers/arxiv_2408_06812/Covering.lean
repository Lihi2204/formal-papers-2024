module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Three Applications of
   Coverings to Difference Patterns", arXiv:2408.06812, https://arxiv.org/abs/2408.06812, DOI:
   https://doi.org/10.1137/24m1720111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2408_06812.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering Arguments, Variance Bounds, and Window Embeddings

Formalizes Section 2 and Section 3.1 of Thomas Karam's
*Three Applications of Coverings to Difference Patterns* (`arXiv:2408.06812`):
the abstract double-counting covering identity, the cyclic interval-difference example, the
non-transitivity remarks for power differences, a generic disjoint-window variance and
double-counting engine, Proposition 3.1 (`variance_bound`), Theorem 3.2 (`first_two_results` and
`first_two_results_two_elements`), and the hypergraph and simple-graph covering corollaries.

## Main declarations

* `Papers.arxiv_2408_06812.covering_avg_density_eq`
* `Papers.arxiv_2408_06812.cyclicIntervalFinset`,
  `Papers.arxiv_2408_06812.exists_cyclic_interval_symmDiff`
* `Papers.arxiv_2408_06812.not_exists_power_symmDiff_of_pair`,
  `Papers.arxiv_2408_06812.not_exists_power_sdiff_of_chain`
* `Papers.arxiv_2408_06812.windowRestrictGen`, `Papers.arxiv_2408_06812.windowCountGen`,
  `Papers.arxiv_2408_06812.uniformAvg_windowCountGen`,
  `Papers.arxiv_2408_06812.uniformVar_windowCountGen`,
  `Papers.arxiv_2408_06812.variance_bound_disjoint_windows`,
  `Papers.arxiv_2408_06812.covering_disjoint_windows`
* `Papers.arxiv_2408_06812.variance_bound_emb`, `Papers.arxiv_2408_06812.variance_bound`
* `Papers.arxiv_2408_06812.first_two_results`,
  `Papers.arxiv_2408_06812.first_two_results_two_elements`
* `Papers.arxiv_2408_06812.multiHypergraphExtend`,
  `Papers.arxiv_2408_06812.covering_multiHypergraph`,
  `Papers.arxiv_2408_06812.simpleGraphExtend`,
  `Papers.arxiv_2408_06812.covering_simpleGraph`
-/

public section

namespace Papers.arxiv_2408_06812

open Combinatorics

/-! ### Section 2: Abstract covering identity, cyclic intervals, and non-transitivity -/

section AbstractCovering

/-- Abstract double-counting covering identity (Section 2, eq. (2)): if every collection `𝒞 i` has
constant size `K > 0` and every element `A : Ω` lies in exactly `L > 0` collections `𝒞 i`, then the
average density of `𝒜` inside `𝒞 i` equals the global density `|𝒜| / |Ω|`. -/
theorem covering_avg_density_eq {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [Fintype ι] [Nonempty ι] (𝒜 : Finset Ω) (𝒞 : ι → Finset Ω) {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hcard : ∀ i, (𝒞 i).card = K)
    (hdeg : ∀ A : Ω, (Finset.univ.filter fun i ↦ A ∈ 𝒞 i).card = L) :
    uniformAvg (fun i : ι ↦ ((𝒜 ∩ 𝒞 i).card : ℝ) / ((𝒞 i).card : ℝ)) =
      (𝒜.card : ℝ) / (Fintype.card Ω : ℝ) := by
  have hdc : ∀ S : Finset Ω, ∑ i : ι, (S ∩ 𝒞 i).card = S.card * L := fun S ↦ by
    calc ∑ i : ι, (S ∩ 𝒞 i).card
        = ∑ i : ι, ∑ A ∈ S, (if A ∈ 𝒞 i then 1 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
      _ = ∑ A ∈ S, ∑ i : ι, (if A ∈ 𝒞 i then 1 else 0) := Finset.sum_comm
      _ = ∑ A ∈ S, (Finset.univ.filter fun i : ι ↦ A ∈ 𝒞 i).card :=
          Finset.sum_congr rfl fun A _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
      _ = S.card * L := by simp [hdeg]
  have hcount_all : Fintype.card ι * K = Fintype.card Ω * L := by
    have h1 := hdc Finset.univ
    simp only [Finset.univ_inter, hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    exact h1
  have hcount_all_R : (Fintype.card ι : ℝ) * (K : ℝ) = (Fintype.card Ω : ℝ) * (L : ℝ) := by
    exact_mod_cast hcount_all
  have hcount_A_R : ∑ i : ι, ((𝒜 ∩ 𝒞 i).card : ℝ) = (𝒜.card : ℝ) * (L : ℝ) := by
    exact_mod_cast hdc 𝒜
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hι0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hΩ0 : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [uniformAvg_def]
  have hsum : ∑ i : ι, ((𝒜 ∩ 𝒞 i).card : ℝ) / ((𝒞 i).card : ℝ) =
      ((𝒜.card : ℝ) * (L : ℝ)) / (K : ℝ) := by
    simp only [hcard, ← Finset.sum_div, hcount_A_R]
  rw [hsum, div_div, mul_comm (K : ℝ), hcount_all_R]
  field_simp [hK0, hL0, hι0, hΩ0]

/-- Cyclic interval `{y, y + 1, …, y + len - 1} ⊆ ZMod n`. -/
def cyclicIntervalFinset {n : ℕ} (y : ZMod n) (len : ℕ) : Finset (ZMod n) :=
  (Finset.range len).image fun j : ℕ ↦ y + (j : ZMod n)

/-- Unfolding equality for `cyclicIntervalFinset`. -/
lemma cyclicIntervalFinset_def {n : ℕ} (y : ZMod n) (len : ℕ) :
    cyclicIntervalFinset y len = (Finset.range len).image fun j : ℕ ↦ y + (j : ZMod n) := by rfl

private lemma card_cyclicIntervalFinset {n : ℕ} (y : ZMod n) {len : ℕ} (hlen : len ≤ n) :
    (cyclicIntervalFinset y len).card = len := by
  rw [cyclicIntervalFinset_def, Finset.card_image_of_injOn]
  · exact Finset.card_range len
  · intro j₁ hj₁ j₂ hj₂ hEq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hval := congrArg ZMod.val (add_left_cancel hEq)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hj₁ hlen),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hj₂ hlen)] at hval
    exact hval

private lemma symmDiff_cyclicIntervalFinset {n : ℕ} (y : ZMod n) {k₁ k₂ : ℕ}
    (hk : k₁ < k₂) (hk₂ : k₂ ≤ n) :
    symmDiff (cyclicIntervalFinset y k₁) (cyclicIntervalFinset y k₂) =
      cyclicIntervalFinset (y + (k₁ : ZMod n)) (k₂ - k₁) := by
  ext x
  simp only [Finset.mem_symmDiff, cyclicIntervalFinset_def, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨⟨j, hj1, rfl⟩, h2⟩ | ⟨⟨j, hj2, rfl⟩, hnot1⟩)
    · exact absurd ⟨j, lt_trans hj1 hk, rfl⟩ h2
    · have hk1j : k₁ ≤ j := by
        by_contra hlt; push Not at hlt; exact hnot1 ⟨j, hlt, rfl⟩
      refine ⟨j - k₁, by omega, ?_⟩
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hk1j]
  · rintro ⟨r, hr, rfl⟩
    right
    refine ⟨⟨k₁ + r, by omega, by rw [Nat.cast_add, add_assoc]⟩, ?_⟩
    rintro ⟨j, hj1, hEq⟩
    have hcast : (j : ZMod n) = ((k₁ + r : ℕ) : ZMod n) := by
      apply add_left_cancel (a := y)
      rw [Nat.cast_add, ← add_assoc]
      exact hEq
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    omega

/-- Section 2 cyclic interval-difference example: any subset `𝒜 ⊆ 𝒫(ZMod n)` of density at least
`δ > 0` with `n > δ⁻¹` contains distinct `A, B ∈ 𝒜` whose symmetric difference is a non-empty
cyclic interval modulo `n`. -/
theorem exists_cyclic_interval_symmDiff {n : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ)
    (hn : δ⁻¹ < (n : ℝ)) (𝒜 : Finset (Finset (ZMod n)))
    (h𝒜 : δ * (Fintype.card (Finset (ZMod n)) : ℝ) ≤ (𝒜.card : ℝ)) :
    ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧
      ∃ y : ZMod n, ∃ len : ℕ, 1 ≤ len ∧ len ≤ n ∧ symmDiff A B = cyclicIntervalFinset y len := by
  let 𝒞 : Finset (ZMod n) × ZMod n → Finset (Finset (ZMod n)) :=
    fun p ↦ (Finset.range n).image fun k ↦ symmDiff p.1 (cyclicIntervalFinset p.2 k)
  have hsymm_cancel : ∀ C X Y : Finset (ZMod n), symmDiff C X = symmDiff C Y → X = Y := by
    intro C X Y hEq; ext z
    have hz := Finset.ext_iff.mp hEq z; simp only [Finset.mem_symmDiff] at hz; tauto
  have hcard : ∀ p, (𝒞 p).card = n := fun ⟨C, y⟩ ↦ by
    dsimp [𝒞]
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range n
    · intro k₁ hk₁ k₂ hk₂ hEq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      have hc := congrArg Finset.card (hsymm_cancel C _ _ hEq)
      rwa [card_cyclicIntervalFinset y (le_of_lt hk₁),
        card_cyclicIntervalFinset y (le_of_lt hk₂)] at hc
  have hdeg : ∀ A : Finset (ZMod n),
      (Finset.univ.filter fun p : Finset (ZMod n) × ZMod n ↦ A ∈ 𝒞 p).card = n * n := fun A ↦ by
    let φ : ZMod n × Fin n → Finset (ZMod n) × ZMod n :=
      fun q ↦ (symmDiff A (cyclicIntervalFinset q.1 q.2.1), q.1)
    have hφ_inj : Function.Injective φ := fun ⟨y₁, k₁⟩ ⟨y₂, k₂⟩ hEq ↦ by
      have hy : y₁ = y₂ := congrArg Prod.snd hEq; subst hy
      have hc := congrArg Finset.card (hsymm_cancel A _ _ (congrArg Prod.fst hEq))
      rw [card_cyclicIntervalFinset y₁ (le_of_lt k₁.2),
        card_cyclicIntervalFinset y₁ (le_of_lt k₂.2)] at hc
      exact Prod.ext rfl (Fin.ext hc)
    have himg : Finset.univ.image φ =
        Finset.univ.filter fun p : Finset (ZMod n) × ZMod n ↦ A ∈ 𝒞 p := by
      ext ⟨C, y⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, 𝒞,
        Finset.mem_range]
      constructor
      · rintro ⟨⟨y', k⟩, hEq⟩
        have hy : y' = y := congrArg Prod.snd hEq; subst hy
        have hC : symmDiff A (cyclicIntervalFinset y' k.1) = C := congrArg Prod.fst hEq
        refine ⟨k.1, k.2, ?_⟩
        rw [← hC]; ext z; simp only [Finset.mem_symmDiff]; tauto
      · rintro ⟨k, hk, hEq⟩
        refine ⟨⟨y, ⟨k, hk⟩⟩, Prod.ext ?_ rfl⟩
        dsimp [φ]; rw [← hEq]; ext z; simp only [Finset.mem_symmDiff]; tauto
    rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_prod,
      ZMod.card, Fintype.card_fin]
  have hn_pos : 0 < n := NeZero.pos n
  have havg := covering_avg_density_eq 𝒜 𝒞 hn_pos (Nat.mul_pos hn_pos hn_pos) hcard hdeg
  have hδ_le_avg : δ ≤ uniformAvg (fun p ↦ ((𝒜 ∩ 𝒞 p).card : ℝ) / ((𝒞 p).card : ℝ)) := by
    rw [havg, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]; exact h𝒜
  have hex : ∃ p : Finset (ZMod n) × ZMod n,
      δ ≤ ((𝒜 ∩ 𝒞 p).card : ℝ) / ((𝒞 p).card : ℝ) := by
    by_contra hall; push Not at hall
    have hlt : uniformAvg (fun p ↦ ((𝒜 ∩ 𝒞 p).card : ℝ) / ((𝒞 p).card : ℝ)) < δ := by
      rw [uniformAvg_def, div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
      calc ∑ p : Finset (ZMod n) × ZMod n, ((𝒜 ∩ 𝒞 p).card : ℝ) / ((𝒞 p).card : ℝ)
          < ∑ _p : Finset (ZMod n) × ZMod n, δ :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ ↦ hall p
        _ = δ * (Fintype.card (Finset (ZMod n) × ZMod n) : ℝ) := by simp [mul_comm]
    linarith
  rcases hex with ⟨⟨C, y⟩, hp⟩
  rw [hcard, le_div_iff₀ (Nat.cast_pos.mpr hn_pos)] at hp
  have h1lt : (1 : ℝ) < ((𝒜 ∩ 𝒞 (C, y)).card : ℝ) := by
    have := mul_lt_mul_of_pos_left hn hδ
    rw [mul_inv_cancel₀ (ne_of_gt hδ)] at this; linarith
  rcases Finset.one_lt_card.mp (show 1 < (𝒜 ∩ 𝒞 (C, y)).card by exact_mod_cast h1lt) with
    ⟨A, hA, B, hB, hAB⟩
  rw [Finset.mem_inter] at hA hB
  rcases Finset.mem_image.mp hA.2 with ⟨k₁, hk₁, rfl⟩
  rcases Finset.mem_image.mp hB.2 with ⟨k₂, hk₂, rfl⟩
  rw [Finset.mem_range] at hk₁ hk₂
  have hsymm_pair : ∀ X Y : Finset (ZMod n),
      symmDiff (symmDiff C X) (symmDiff C Y) = symmDiff X Y := fun X Y ↦ by
    ext z; simp only [Finset.mem_symmDiff]; tauto
  rcases lt_or_gt_of_ne (show k₁ ≠ k₂ from fun h ↦ hAB (by rw [h])) with hlt | hgt
  · exact ⟨_, hA.1, _, hB.1, hAB, y + (k₁ : ZMod n), k₂ - k₁, by omega, by omega, by
      rw [hsymm_pair, symmDiff_cyclicIntervalFinset y hlt (le_of_lt hk₂)]⟩
  · exact ⟨_, hB.1, _, hA.1, hAB.symm, y + (k₂ : ZMod n), k₁ - k₂, by omega, by omega, by
      rw [hsymm_pair, symmDiff_cyclicIntervalFinset y hgt (le_of_lt hk₁)]⟩

/-- Section 2 non-transitivity remark (symmetric difference version): for `d ≥ 2`, if
`A Δ B = X^d` and `A Δ C = Y^d` with `X, Y` nonempty and distinct, then `B Δ C` is never `Z^d`
for any nonempty `Z`. -/
theorem not_exists_power_symmDiff_of_pair {d n : ℕ} (hd : 2 ≤ d)
    {A B C : Finset (Fin d → Fin n)} {X Y : Finset (Fin n)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (_hXY : X ≠ Y)
    (hAB : symmDiff A B = Fintype.piFinset (fun _ : Fin d ↦ X))
    (hAC : symmDiff A C = Fintype.piFinset (fun _ : Fin d ↦ Y)) :
    ¬ ∃ Z : Finset (Fin n), Z.Nonempty ∧ symmDiff B C = Fintype.piFinset (fun _ : Fin d ↦ Z) := by
  rintro ⟨Z, hZ, hBC⟩
  have hsymm : symmDiff (Fintype.piFinset (fun _ : Fin d ↦ X))
      (Fintype.piFinset (fun _ : Fin d ↦ Y)) = Fintype.piFinset (fun _ : Fin d ↦ Z) := by
    rw [← hAB, ← hAC, ← hBC]; ext u; simp only [Finset.mem_symmDiff]; tauto
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have hZ_eq : ∀ x : Fin n, x ∈ Z ↔ (x ∈ X ∧ x ∉ Y) ∨ (x ∈ Y ∧ x ∉ X) := fun x ↦ by
    have hmem := Finset.ext_iff.mp hsymm (fun _ ↦ x)
    simp only [Finset.mem_symmDiff, Fintype.mem_piFinset] at hmem
    have hdiag : ∀ S : Finset (Fin n), (∀ _ : Fin d, x ∈ S) ↔ x ∈ S :=
      fun _ ↦ ⟨fun h ↦ h i0, fun h _ ↦ h⟩
    rw [hdiag X, hdiag Y, hdiag Z] at hmem; exact hmem.symm
  by_cases hInter : (X ∩ Y).Nonempty
  · rcases hInter with ⟨w, hw⟩; rw [Finset.mem_inter] at hw
    rcases hw with ⟨hwX, hwY⟩
    rcases hZ with ⟨z, hz⟩
    let u : Fin d → Fin n := fun i ↦ if i = i0 then w else z
    have huZ : u ∈ Fintype.piFinset (fun _ : Fin d ↦ Z) := by
      rw [← hsymm, Finset.mem_symmDiff]
      rcases (hZ_eq z).mp hz with ⟨hzX, hzY⟩ | ⟨hzY, hzX⟩
      · left; refine ⟨Fintype.mem_piFinset.mpr fun i ↦ by dsimp [u]; split_ifs <;> assumption,
          fun h ↦ hzY (by simpa [u, hi01.symm] using Fintype.mem_piFinset.mp h i1)⟩
      · right; refine ⟨Fintype.mem_piFinset.mpr fun i ↦ by dsimp [u]; split_ifs <;> assumption,
          fun h ↦ hzX (by simpa [u, hi01.symm] using Fintype.mem_piFinset.mp h i1)⟩
    have hwZ : w ∈ Z := by simpa [u] using Fintype.mem_piFinset.mp huZ i0
    have := (hZ_eq w).mp hwZ; tauto
  · rw [Finset.not_nonempty_iff_eq_empty] at hInter
    rcases hX with ⟨x, hx⟩; rcases hY with ⟨y, hy⟩
    have hxY : x ∉ Y := fun h ↦ by
      have : x ∈ X ∩ Y := Finset.mem_inter.mpr ⟨hx, h⟩
      simp [hInter] at this
    have hyX : y ∉ X := fun h ↦ by
      have : y ∈ X ∩ Y := Finset.mem_inter.mpr ⟨h, hy⟩
      simp [hInter] at this
    let u : Fin d → Fin n := fun i ↦ if i = i0 then x else y
    have huZ : u ∈ Fintype.piFinset (fun _ : Fin d ↦ Z) :=
      Fintype.mem_piFinset.mpr fun i ↦ by
        dsimp [u]; split_ifs
        · exact (hZ_eq x).mpr (Or.inl ⟨hx, hxY⟩)
        · exact (hZ_eq y).mpr (Or.inr ⟨hy, hyX⟩)
    rw [← hsymm, Finset.mem_symmDiff] at huZ
    rcases huZ with ⟨huX, _⟩ | ⟨huY, _⟩
    · exact hyX (by simpa [u, hi01.symm] using Fintype.mem_piFinset.mp huX i1)
    · exact hxY (by simpa [u] using Fintype.mem_piFinset.mp huY i0)

/-- Section 2 non-transitivity remark (chain set-difference version): for `d ≥ 2`, if
`A ⊆ B ⊆ C` with `B \ A = Y^d` and `C \ B = X^d` for nonempty `X, Y`, then `C \ A` is never
of the form `Z^d`. -/
theorem not_exists_power_sdiff_of_chain {d n : ℕ} (hd : 2 ≤ d)
    {A B C : Finset (Fin d → Fin n)} {X Y : Finset (Fin n)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hBA : B \ A = Fintype.piFinset (fun _ : Fin d ↦ Y))
    (hCB : C \ B = Fintype.piFinset (fun _ : Fin d ↦ X)) :
    ¬ ∃ Z : Finset (Fin n), C \ A = Fintype.piFinset (fun _ : Fin d ↦ Z) := by
  rintro ⟨Z, hCA⟩
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have hdisj : Disjoint (Fintype.piFinset (fun _ : Fin d ↦ Y))
      (Fintype.piFinset (fun _ : Fin d ↦ X)) := by
    rw [← hBA, ← hCB, Finset.disjoint_left]
    intro u hu1 hu2; exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_sdiff.mp hu1).1
  have hunion : Fintype.piFinset (fun _ : Fin d ↦ Y) ∪ Fintype.piFinset (fun _ : Fin d ↦ X) =
      Fintype.piFinset (fun _ : Fin d ↦ Z) := by
    rw [← hBA, ← hCB, ← hCA]; ext u; simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨hB, hA⟩ ↦ ⟨hBC hB, hA⟩) (fun ⟨hC, hB⟩ ↦ ⟨hC, fun hA ↦ hB (hAB hA)⟩),
      fun ⟨hC, hA⟩ ↦ if hB : u ∈ B then Or.inl ⟨hB, hA⟩ else Or.inr ⟨hC, hB⟩⟩
  rcases hX with ⟨x, hx⟩; rcases hY with ⟨y, hy⟩
  have hxY : x ∉ Y := fun h ↦ Finset.disjoint_left.mp hdisj
    (Fintype.mem_piFinset.mpr fun _ ↦ h) (Fintype.mem_piFinset.mpr fun _ ↦ hx)
  have hyX : y ∉ X := fun h ↦ Finset.disjoint_left.mp hdisj
    (Fintype.mem_piFinset.mpr fun _ ↦ hy) (Fintype.mem_piFinset.mpr fun _ ↦ h)
  have hxZ : x ∈ Z := Fintype.mem_piFinset.mp
    (hunion ▸ Finset.mem_union_right _ (Fintype.mem_piFinset.mpr fun _ ↦ hx)) i0
  have hyZ : y ∈ Z := Fintype.mem_piFinset.mp
    (hunion ▸ Finset.mem_union_left _ (Fintype.mem_piFinset.mpr fun _ ↦ hy)) i0
  let u : Fin d → Fin n := fun i ↦ if i = i0 then x else y
  have huZ : u ∈ Fintype.piFinset (fun _ : Fin d ↦ Z) :=
    Fintype.mem_piFinset.mpr fun i ↦ by dsimp [u]; split_ifs <;> assumption
  rw [← hunion, Finset.mem_union] at huZ
  rcases huZ with huY | huX
  · exact hxY (by simpa [u] using Fintype.mem_piFinset.mp huY i0)
  · exact hyX (by simpa [u, hi01.symm] using Fintype.mem_piFinset.mp huX i1)

end AbstractCovering

/-! ### Generic disjoint-window variance and double-counting engine -/

section GenericWindows

/-- Generic restriction of a subset `A : Finset α` along an embedding `e : β ↪ α`. -/
def windowRestrictGen {α β : Type*} [DecidableEq α] [Fintype β] (e : β ↪ α)
    (A : Finset α) : Finset β :=
  Finset.univ.filter fun b ↦ e b ∈ A

/-- Unfolding equality for `windowRestrictGen`. -/
lemma windowRestrictGen_def {α β : Type*} [DecidableEq α] [Fintype β] (e : β ↪ α)
    (A : Finset α) :
    windowRestrictGen e A = Finset.univ.filter fun b ↦ e b ∈ A := by rfl

/-- Membership characterization for `windowRestrictGen`. -/
@[simp]
lemma mem_windowRestrictGen {α β : Type*} [DecidableEq α] [Fintype β] (e : β ↪ α)
    (A : Finset α) (b : β) :
    b ∈ windowRestrictGen e A ↔ e b ∈ A := by
  simp [windowRestrictGen]

/-- Number of windows `r : Fin t` on which `windowRestrictGen (e r) A` satisfies `P`. -/
def windowCountGen {α β : Type*} [DecidableEq α] [Fintype β] {t : ℕ}
    (e : Fin t → (β ↪ α)) (P : Finset β → Prop) [DecidablePred P] (A : Finset α) : ℝ :=
  ∑ r : Fin t, if P (windowRestrictGen (e r) A) then (1 : ℝ) else 0

/-- Unfolding equality for `windowCountGen`. -/
lemma windowCountGen_def {α β : Type*} [DecidableEq α] [Fintype β] {t : ℕ}
    (e : Fin t → (β ↪ α)) (P : Finset β → Prop) [DecidablePred P] (A : Finset α) :
    windowCountGen e P A =
      ∑ r : Fin t, if P (windowRestrictGen (e r) A) then (1 : ℝ) else 0 := by rfl

private def singleWindowEquiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (e : β ↪ α) :
    Finset α ≃ Finset β × Finset {a : α // a ∉ Finset.univ.map e} where
  toFun A := (windowRestrictGen e A, Finset.univ.filter fun x ↦ x.1 ∈ A)
  invFun p := p.1.map e ∪ p.2.map (Function.Embedding.subtype _)
  left_inv A := by
    ext a
    simp only [Finset.mem_union, Finset.mem_map, mem_windowRestrictGen, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro (⟨b, hb, rfl⟩ | ⟨x, hx, rfl⟩) <;> assumption
    · intro ha
      by_cases hW : a ∈ Finset.univ.map e
      · rcases Finset.mem_map.mp hW with ⟨b, _, rfl⟩; exact Or.inl ⟨b, ha, rfl⟩
      · exact Or.inr ⟨⟨a, hW⟩, ha, rfl⟩
  right_inv := fun ⟨F, G⟩ ↦ Prod.ext
    (by
      ext b
      simp only [mem_windowRestrictGen, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype]
      refine ⟨?_, fun hb ↦ Or.inl ⟨b, hb, rfl⟩⟩
      rintro (⟨b', hb', hEq⟩ | ⟨x, _, hEq⟩)
      · exact e.injective hEq ▸ hb'
      · exact absurd (hEq ▸ Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩) x.2)
    (by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype]
      refine ⟨?_, fun hx ↦ Or.inr ⟨x, hx, rfl⟩⟩
      rintro (⟨b, _, hEq⟩ | ⟨y, hy, hEq⟩)
      · exact absurd (hEq ▸ Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩) x.2
      · exact Subtype.ext hEq ▸ hy)

private def twoWindowEquiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (e₁ e₂ : β ↪ α) (hdisj : Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂)) :
    Finset α ≃
      Finset β × Finset β ×
        Finset {a : α // a ∉ Finset.univ.map e₁ ∧ a ∉ Finset.univ.map e₂} where
  toFun A :=
    (windowRestrictGen e₁ A, windowRestrictGen e₂ A, Finset.univ.filter fun x ↦ x.1 ∈ A)
  invFun p := p.1.map e₁ ∪ p.2.1.map e₂ ∪ p.2.2.map (Function.Embedding.subtype _)
  left_inv A := by
    ext a
    simp only [Finset.mem_union, Finset.mem_map, mem_windowRestrictGen, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ((⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨x, hx, rfl⟩) <;> assumption
    · intro ha
      by_cases h1 : a ∈ Finset.univ.map e₁
      · rcases Finset.mem_map.mp h1 with ⟨b, _, rfl⟩; exact Or.inl (Or.inl ⟨b, ha, rfl⟩)
      · by_cases h2 : a ∈ Finset.univ.map e₂
        · rcases Finset.mem_map.mp h2 with ⟨b, _, rfl⟩; exact Or.inl (Or.inr ⟨b, ha, rfl⟩)
        · exact Or.inr ⟨⟨a, h1, h2⟩, ha, rfl⟩
  right_inv := fun ⟨F₁, F₂, G⟩ ↦ Prod.ext
    (by
      ext b; simp only [mem_windowRestrictGen, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype]
      refine ⟨?_, fun hb ↦ Or.inl (Or.inl ⟨b, hb, rfl⟩)⟩
      rintro ((⟨b', hb', hEq⟩ | ⟨b', _, hEq⟩) | ⟨x, _, hEq⟩)
      · exact e₁.injective hEq ▸ hb'
      · exact absurd (hEq ▸ Finset.mem_map.mpr ⟨b', Finset.mem_univ b', rfl⟩)
          (Finset.disjoint_left.mp hdisj (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩))
      · exact absurd (hEq ▸ Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩) x.2.1)
    (Prod.ext
      (by
        ext b; simp only [mem_windowRestrictGen, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coe_subtype]
        refine ⟨?_, fun hb ↦ Or.inl (Or.inr ⟨b, hb, rfl⟩)⟩
        rintro ((⟨b', _, hEq⟩ | ⟨b', hb', hEq⟩) | ⟨x, _, hEq⟩)
        · exact absurd (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩)
            (Finset.disjoint_left.mp hdisj (hEq ▸ Finset.mem_map.mpr ⟨b', Finset.mem_univ b', rfl⟩))
        · exact e₂.injective hEq ▸ hb'
        · exact absurd (hEq ▸ Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩) x.2.2)
      (by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Function.Embedding.coe_subtype]
        refine ⟨?_, fun hx ↦ Or.inr ⟨x, hx, rfl⟩⟩
        rintro ((⟨b, _, hEq⟩ | ⟨b, _, hEq⟩) | ⟨y, hy, hEq⟩)
        · exact absurd (hEq ▸ Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩) x.2.1
        · exact absurd (hEq ▸ Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩) x.2.2
        · exact Subtype.ext hEq ▸ hy))

private lemma uniformAvg_comp_windowRestrictGen {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (e : β ↪ α) (f : Finset β → ℝ) :
    uniformAvg (fun A : Finset α ↦ f (windowRestrictGen e A)) = uniformAvg f := by
  let eqv := singleWindowEquiv e
  let R := Finset {a : α // a ∉ Finset.univ.map e}
  have hsum : ∑ A : Finset α, f (windowRestrictGen e A) =
      (∑ F : Finset β, f F) * (Fintype.card R : ℝ) := by
    rw [Fintype.sum_equiv eqv (fun A ↦ f (windowRestrictGen e A)) (fun p ↦ f p.1) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, mul_comm]
    rfl
  have hcard : (Fintype.card (Finset α) : ℝ) =
      (Fintype.card (Finset β) : ℝ) * (Fintype.card R : ℝ) := by
    exact_mod_cast (Fintype.card_congr eqv).trans (Fintype.card_prod _ _)
  rw [uniformAvg_def, uniformAvg_def, hsum, hcard]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma uniformAvg_mul_comp_windowRestrictGen {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (e₁ e₂ : β ↪ α) (hdisj : Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂))
    (f₁ f₂ : Finset β → ℝ) :
    uniformAvg (fun A : Finset α ↦
      f₁ (windowRestrictGen e₁ A) * f₂ (windowRestrictGen e₂ A)) =
      uniformAvg f₁ * uniformAvg f₂ := by
  let eqv := twoWindowEquiv e₁ e₂ hdisj
  let R := Finset {a : α // a ∉ Finset.univ.map e₁ ∧ a ∉ Finset.univ.map e₂}
  have hsum : ∑ A : Finset α, f₁ (windowRestrictGen e₁ A) * f₂ (windowRestrictGen e₂ A) =
      (∑ F₁ : Finset β, f₁ F₁) * (∑ F₂ : Finset β, f₂ F₂) * (Fintype.card R : ℝ) := by
    rw [Fintype.sum_equiv eqv
      (fun A ↦ f₁ (windowRestrictGen e₁ A) * f₂ (windowRestrictGen e₂ A))
      (fun p ↦ f₁ p.1 * f₂ p.2.1) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  have hcard : (Fintype.card (Finset α) : ℝ) =
      (Fintype.card (Finset β) : ℝ) * (Fintype.card (Finset β) : ℝ) * (Fintype.card R : ℝ) := by
    have hc : Fintype.card (Finset α) =
        Fintype.card (Finset β) * (Fintype.card (Finset β) * Fintype.card R) :=
      (Fintype.card_congr eqv).trans (by rw [Fintype.card_prod, Fintype.card_prod])
    have hcR : (Fintype.card (Finset α) : ℝ) =
        (Fintype.card (Finset β) : ℝ) * ((Fintype.card (Finset β) : ℝ) * (Fintype.card R : ℝ)) := by
      exact_mod_cast hc
    linarith
  rw [uniformAvg_def, uniformAvg_def, uniformAvg_def, hsum, hcard,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_div_mul_comm]

/-- Uniform expectation of `windowCountGen e P` equals `t * uniformProb P`. -/
theorem uniformAvg_windowCountGen {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {t : ℕ}
    (e : Fin t → (β ↪ α)) (P : Finset β → Prop) [DecidablePred P] :
    uniformAvg (windowCountGen e P) = (t : ℝ) * uniformProb P := by
  have hfun : windowCountGen e P =
      fun A ↦ ∑ r : Fin t, if P (windowRestrictGen (e r) A) then (1 : ℝ) else 0 :=
    funext (windowCountGen_def e P)
  rw [hfun, uniformAvg_sum]
  have hterm : ∀ r : Fin t,
      uniformAvg (fun A : Finset α ↦ if P (windowRestrictGen (e r) A) then (1 : ℝ) else 0) =
        uniformProb P := fun r ↦ by
    rw [uniformProb_def]
    exact uniformAvg_comp_windowRestrictGen (e r) (fun F ↦ if P F then (1 : ℝ) else 0)
  simp [hterm]

/-- Uniform variance of `windowCountGen e P` over pairwise disjoint windows equals
`t * p * (1 - p)` where `p = uniformProb P`. -/
theorem uniformVar_windowCountGen {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {t : ℕ}
    (e : Fin t → (β ↪ α))
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (Finset.univ.map (e r₁)) (Finset.univ.map (e r₂)))
    (P : Finset β → Prop) [DecidablePred P] :
    uniformVar (windowCountGen e P) = (t : ℝ) * uniformProb P * (1 - uniformProb P) := by
  rw [uniformVar_eq_avg_sq_sub_sq_avg, uniformAvg_windowCountGen]
  let I : Fin t → Finset α → ℝ :=
    fun r A ↦ if P (windowRestrictGen (e r) A) then (1 : ℝ) else 0
  have hsq : (fun A : Finset α ↦ (windowCountGen e P A) ^ 2) =
      fun A ↦ ∑ r₁ : Fin t, ∑ r₂ : Fin t, I r₁ A * I r₂ A := by
    ext A; rw [windowCountGen_def, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.mul_sum _ _ _
  rw [hsq, uniformAvg_sum]
  have hpair : ∀ r₁ r₂ : Fin t,
      uniformAvg (fun A : Finset α ↦ I r₁ A * I r₂ A) =
        (uniformProb P) ^ 2 +
          if r₁ = r₂ then uniformProb P - (uniformProb P) ^ 2 else 0 := fun r₁ r₂ ↦ by
    by_cases hEq : r₁ = r₂
    · subst hEq
      have hII : (fun A : Finset α ↦ I r₁ A * I r₁ A) = I r₁ := by
        ext A; dsimp [I]; split_ifs <;> norm_num
      rw [hII]; simp only [↓reduceIte]
      have h1 : uniformAvg (I r₁) = uniformProb P := by
        rw [uniformProb_def]
        exact uniformAvg_comp_windowRestrictGen (e r₁) (fun F ↦ if P F then (1 : ℝ) else 0)
      linarith
    · simp only [hEq, ↓reduceIte, add_zero, sq]
      simpa [I, uniformProb_def] using
        uniformAvg_mul_comp_windowRestrictGen (e r₁) (e r₂) (hdisj hEq)
          (fun F ↦ if P F then (1 : ℝ) else 0) (fun F ↦ if P F then (1 : ℝ) else 0)
  have hsum2 : ∑ r₁ : Fin t, uniformAvg (fun A ↦ ∑ r₂ : Fin t, I r₁ A * I r₂ A) =
      ((t : ℝ) * uniformProb P) ^ 2 + (t : ℝ) * (uniformProb P - (uniformProb P) ^ 2) := by
    simp only [uniformAvg_sum, hpair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hsum2]; ring

/-- Abstract variance bound over `t` pairwise disjoint windows: if `t ≥ ε⁻¹ * p⁻¹`, then
`Var(N) ≤ ε * (E[N])²`. -/
theorem variance_bound_disjoint_windows {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {t : ℕ} (e : Fin t → (β ↪ α))
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (Finset.univ.map (e r₁)) (Finset.univ.map (e r₂)))
    (P : Finset β → Prop) [DecidablePred P] {ε : ℝ}
    (hp : 0 < uniformProb P) (hε : 0 < ε)
    (ht : ε⁻¹ * (uniformProb P)⁻¹ ≤ (t : ℝ)) :
    uniformVar (windowCountGen e P) ≤ ε * (uniformAvg (windowCountGen e P)) ^ 2 := by
  rw [uniformVar_windowCountGen e hdisj P, uniformAvg_windowCountGen e P]
  have h1 : 1 ≤ ε * (t : ℝ) * uniformProb P := by
    have hmul := mul_le_mul_of_nonneg_left ht (le_of_lt (mul_pos hε hp))
    have hsimp : ε * uniformProb P * (ε⁻¹ * (uniformProb P)⁻¹) = 1 := by
      field_simp [ne_of_gt hε, ne_of_gt hp]
    linarith
  have htp : 0 ≤ (t : ℝ) * uniformProb P := by positivity
  calc (t : ℝ) * uniformProb P * (1 - uniformProb P)
      ≤ (t : ℝ) * uniformProb P * 1 := mul_le_mul_of_nonneg_left (by linarith) htp
    _ = 1 * ((t : ℝ) * uniformProb P) := by ring
    _ ≤ (ε * (t : ℝ) * uniformProb P) * ((t : ℝ) * uniformProb P) :=
        mul_le_mul_of_nonneg_right h1 htp
    _ = ε * ((t : ℝ) * uniformProb P) ^ 2 := by ring

private lemma windowRestrictGen_union_map {α β : Type*} [DecidableEq α] [Fintype β]
    (e : β ↪ α) {U : Finset α} (hU : Disjoint U (Finset.univ.map e)) (F : Finset β) :
    windowRestrictGen e (U ∪ F.map e) = F := by
  ext b; simp only [mem_windowRestrictGen, Finset.mem_union, Finset.mem_map]
  refine ⟨?_, fun hb ↦ Or.inr ⟨b, hb, rfl⟩⟩
  rintro (hbU | ⟨b', hb', hEq⟩)
  · exact absurd (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩) (Finset.disjoint_left.mp hU hbU)
  · exact e.injective hEq ▸ hb'

private lemma sdiff_union_map_windowRestrictGen {α β : Type*} [DecidableEq α] [Fintype β]
    (e : β ↪ α) (A : Finset α) :
    (A \ Finset.univ.map e) ∪ (windowRestrictGen e A).map e = A := by
  ext a
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_map, mem_windowRestrictGen,
    Finset.mem_univ, true_and]
  refine ⟨fun h ↦ h.elim And.left (fun ⟨_, hb, hEq⟩ ↦ hEq ▸ hb), fun hA ↦ ?_⟩
  by_cases hW : ∃ b : β, e b = a
  · rcases hW with ⟨b, rfl⟩; exact Or.inr ⟨b, hA, rfl⟩
  · exact Or.inl ⟨hA, hW⟩

/-- Generic disjoint-window covering theorem via second-moment concentration and double counting. -/
theorem covering_disjoint_windows {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {t : ℕ} (e : Fin t → (β ↪ α))
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (Finset.univ.map (e r₁)) (Finset.univ.map (e r₂)))
    (𝒜m : Finset (Finset β)) (h𝒜m : 𝒜m.Nonempty) (𝒜 : Finset (Finset α))
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ)
    (hδ : δ * (Fintype.card (Finset α) : ℝ) ≤ (𝒜.card : ℝ))
    (ht : ε⁻¹ ^ 3 * ((𝒜m.card : ℝ) / (Fintype.card (Finset β) : ℝ))⁻¹ ≤ (t : ℝ)) :
    ∃ (r : Fin t) (U : Finset α),
      Disjoint U (Finset.univ.map (e r)) ∧
      (δ - ε) * (1 - ε) * ((𝒜m.image fun F ↦ U ∪ F.map (e r)).card : ℝ) ≤
        ((𝒜 ∩ 𝒜m.image fun F ↦ U ∪ F.map (e r)).card : ℝ) := by
  classical
  let P : Finset β → Prop := fun F ↦ F ∈ 𝒜m
  have hp_eq : uniformProb P = (𝒜m.card : ℝ) / (Fintype.card (Finset β) : ℝ) := by
    rw [uniformProb_eq_card_div]
    have hfilt : Finset.univ.filter P = 𝒜m := by ext F; simp [P]
    rw [hfilt]
  have hp_pos : 0 < uniformProb P := hp_eq ▸
    div_pos (Nat.cast_pos.mpr h𝒜m.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have ht_pos_R : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) (hp_eq ▸ ht)
  have ht_pos : 0 < t := by exact_mod_cast ht_pos_R
  by_cases hε1 : 1 ≤ ε
  · refine ⟨⟨0, ht_pos⟩, ∅, Finset.disjoint_empty_left _, ?_⟩
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  push Not at hε1
  have hvar : uniformVar (windowCountGen e P) ≤
      ε ^ 3 * (uniformAvg (windowCountGen e P)) ^ 2 := by
    refine variance_bound_disjoint_windows e hdisj P hp_pos (pow_pos hε 3) ?_
    rwa [inv_pow, ← hp_eq] at ht
  let N := windowCountGen e P
  let μ := uniformAvg N
  have hμ_pos : 0 < μ := by
    rw [show μ = (t : ℝ) * uniformProb P from uniformAvg_windowCountGen e P]
    exact mul_pos ht_pos_R hp_pos
  have hcheb : uniformProb (fun A : Finset α ↦ ε * μ ≤ |N A - μ|) ≤ ε := by
    calc uniformProb (fun A : Finset α ↦ ε * μ ≤ |N A - μ|)
        ≤ uniformVar N / (ε * μ) ^ 2 := chebyshev_uniformProb_le N (mul_pos hε hμ_pos)
      _ ≤ (ε ^ 3 * μ ^ 2) / (ε * μ) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = ε := by field_simp [ne_of_gt hε, ne_of_gt hμ_pos]
  let Good : Finset α → Prop := fun A ↦ (1 - ε) * μ ≤ N A
  have hbad : uniformProb (fun A : Finset α ↦ ¬ Good A) ≤ ε := by
    refine le_trans ?_ hcheb
    rw [uniformProb_def, uniformProb_def]
    refine uniformAvg_mono fun A ↦ ?_
    by_cases hG : Good A
    · simp only [hG, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
    · have hlt : N A < (1 - ε) * μ := lt_of_not_ge hG
      have hεμ : 0 < ε * μ := mul_pos hε hμ_pos
      have habs : ε * μ ≤ |N A - μ| := by rw [abs_of_neg (by linarith)]; linarith
      simp [hG, habs]
  have hΩ_pos : (0 : ℝ) < (Fintype.card (Finset α) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hgood_card : (δ - ε) * (Fintype.card (Finset α) : ℝ) ≤ ((𝒜.filter Good).card : ℝ) := by
    have hcard_eq : (𝒜.filter Good).card + (𝒜.filter fun A ↦ ¬ Good A).card = 𝒜.card := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp)]
      congr 1; ext A; by_cases hA : Good A <;> simp [hA]
    have hsplit : 𝒜.card ≤ (𝒜.filter Good).card +
        (Finset.univ.filter fun A : Finset α ↦ ¬ Good A).card := by
      rw [← hcard_eq]
      exact Nat.add_le_add_left (Finset.card_le_card fun A hA ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ A, (Finset.mem_filter.mp hA).2⟩) _
    have hsplit_R : (𝒜.card : ℝ) ≤ ((𝒜.filter Good).card : ℝ) +
        ((Finset.univ.filter fun A : Finset α ↦ ¬ Good A).card : ℝ) := by exact_mod_cast hsplit
    have hbad_card : ((Finset.univ.filter fun A : Finset α ↦ ¬ Good A).card : ℝ) ≤
        ε * (Fintype.card (Finset α) : ℝ) := by
      rwa [uniformProb_eq_card_div, div_le_iff₀ hΩ_pos] at hbad
    linarith
  have hsum_ineq : (δ - ε) * (1 - ε) * (∑ A : Finset α, N A) ≤ ∑ A ∈ 𝒜, N A := by
    have hμ_sum : (Fintype.card (Finset α) : ℝ) * μ = ∑ A : Finset α, N A := by
      rw [show μ = uniformAvg N from rfl, uniformAvg_def]; field_simp [ne_of_gt hΩ_pos]
    calc (δ - ε) * (1 - ε) * (∑ A : Finset α, N A)
        = (δ - ε) * (Fintype.card (Finset α) : ℝ) * ((1 - ε) * μ) := by rw [← hμ_sum]; ring
      _ ≤ ((𝒜.filter Good).card : ℝ) * ((1 - ε) * μ) :=
          mul_le_mul_of_nonneg_right hgood_card (mul_nonneg (by linarith) (le_of_lt hμ_pos))
      _ = ∑ _A ∈ 𝒜.filter Good, ((1 - ε) * μ) := by simp
      _ ≤ ∑ A ∈ 𝒜.filter Good, N A :=
          Finset.sum_le_sum fun A hA ↦ (Finset.mem_filter.mp hA).2
      _ ≤ ∑ A ∈ 𝒜, N A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ ↦
            Finset.sum_nonneg fun r _ ↦ by split_ifs <;> norm_num
  let Ext : Fin t → Finset (Finset α) := fun r ↦ (Finset.univ \ Finset.univ.map (e r)).powerset
  let C : (r : Fin t) → Finset α → Finset (Finset α) :=
    fun r U ↦ 𝒜m.image fun F ↦ U ∪ F.map (e r)
  have hExt_disj : ∀ r U, U ∈ Ext r ↔ Disjoint U (Finset.univ.map (e r)) := fun r U ↦ by
    simp only [Ext, Finset.mem_powerset, Finset.subset_sdiff, Finset.subset_univ, true_and]
  have hmem_C : ∀ r U, U ∈ Ext r → ∀ A : Finset α,
      A ∈ C r U ↔ windowRestrictGen (e r) A ∈ 𝒜m ∧ A \ Finset.univ.map (e r) = U := by
    intro r U hU A
    have hUd : Disjoint U (Finset.univ.map (e r)) := (hExt_disj r U).mp hU
    simp only [C, Finset.mem_image]
    constructor
    · rintro ⟨F, hF, rfl⟩
      refine ⟨by rwa [windowRestrictGen_union_map (e r) hUd F], ?_⟩
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hUd,
        Finset.sdiff_eq_empty_iff_subset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ F)),
        Finset.union_empty]
    · rintro ⟨hres, hsdiff⟩
      exact ⟨windowRestrictGen (e r) A, hres, by rw [← hsdiff, sdiff_union_map_windowRestrictGen]⟩
  have hpointwise : ∀ r : Fin t, ∀ A : Finset α,
      (if P (windowRestrictGen (e r) A) then (1 : ℝ) else 0) =
        ∑ U ∈ Ext r, if A ∈ C r U then (1 : ℝ) else 0 := fun r A ↦ by
    have hU0 : A \ Finset.univ.map (e r) ∈ Ext r := (hExt_disj r _).mpr Finset.sdiff_disjoint
    by_cases hP : P (windowRestrictGen (e r) A)
    · simp only [hP, ↓reduceIte]
      have hite : ∀ U ∈ Ext r,
          (if A ∈ C r U then (1 : ℝ) else 0) =
            if U = A \ Finset.univ.map (e r) then 1 else 0 := fun U hU ↦ by
        simp only [hmem_C r U hU A, show windowRestrictGen (e r) A ∈ 𝒜m from hP, true_and, eq_comm]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (Ext r) (A \ Finset.univ.map (e r))]
      simp [hU0]
    · simp only [hP, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun U hU ↦ ?_
      simp [hmem_C r U hU A, show windowRestrictGen (e r) A ∉ 𝒜m from hP]
  have hdc : ∀ S : Finset (Finset α),
      ∑ A ∈ S, N A = ∑ r : Fin t, ∑ U ∈ Ext r, ((S ∩ C r U).card : ℝ) := fun S ↦ by
    calc ∑ A ∈ S, N A
        = ∑ A ∈ S, ∑ r : Fin t, ∑ U ∈ Ext r, (if A ∈ C r U then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun A _ ↦ by
            rw [show N A = windowCountGen e P A from rfl, windowCountGen_def]
            exact Finset.sum_congr rfl fun r _ ↦ hpointwise r A
      _ = ∑ r : Fin t, ∑ A ∈ S, ∑ U ∈ Ext r, (if A ∈ C r U then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ r : Fin t, ∑ U ∈ Ext r, ∑ A ∈ S, (if A ∈ C r U then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      _ = ∑ r : Fin t, ∑ U ∈ Ext r, ((S ∩ C r U).card : ℝ) :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun U _ ↦ by
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  have hdc_all : ∑ A : Finset α, N A = ∑ r : Fin t, ∑ U ∈ Ext r, ((C r U).card : ℝ) := by
    simpa [Finset.univ_inter] using hdc Finset.univ
  rw [hdc_all, hdc 𝒜, Finset.mul_sum] at hsum_ineq
  simp_rw [Finset.mul_sum] at hsum_ineq
  by_contra hnone; push Not at hnone
  have : Nonempty (Fin t) := ⟨⟨0, ht_pos⟩⟩
  have hlt : ∑ r : Fin t, ∑ U ∈ Ext r, ((𝒜 ∩ C r U).card : ℝ) <
      ∑ r : Fin t, ∑ U ∈ Ext r, (δ - ε) * (1 - ε) * ((C r U).card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦
      Finset.sum_lt_sum_of_nonempty
        ⟨∅, (hExt_disj r ∅).mpr (Finset.disjoint_empty_left _)⟩
        fun U hU ↦ hnone r U ((hExt_disj r U).mp hU)
  linarith

end GenericWindows

/-! ### Section 3.1: Proposition 3.1 (`variance_bound`) and Theorem 3.2 (`first_two_results`) -/

section CoveringMain

private lemma disjoint_map_reindTuple {s : ℕ} {d : Fin s → ℕ} {m n : ℕ}
    (hd : ∀ i, 1 ≤ d i) {e₁ e₂ : Fin m ↪ Fin n}
    (hdisj : Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂)) :
    Disjoint (Finset.univ.map (reindTuple (d := d) e₁))
      (Finset.univ.map (reindTuple (d := d) e₂)) := by
  rw [Finset.disjoint_left]
  intro q hq₁ hq₂
  rcases Finset.mem_map.mp hq₁ with ⟨⟨i, u⟩, _, rfl⟩
  rcases Finset.mem_map.mp hq₂ with ⟨⟨j, v⟩, _, hEq⟩
  simp only [reindTuple_apply, Sigma.mk.inj_iff] at hEq
  rcases hEq with ⟨rfl, huv⟩
  let k0 : Fin (d j) := ⟨0, hd j⟩
  exact Finset.disjoint_left.mp hdisj
    (Finset.mem_map.mpr ⟨u k0, Finset.mem_univ _, rfl⟩)
    (Finset.mem_map.mpr ⟨v k0, Finset.mem_univ _, congrFun (eq_of_heq huv) k0⟩)

private lemma map_univ_reindTuple_eq_multiDegPower {s : ℕ} {d : Fin s → ℕ} {m n : ℕ}
    (e : Fin m ↪ Fin n) :
    Finset.univ.map (reindTuple (d := d) e) = multiDegPower (Finset.univ.map e) := by
  have h1 : (Finset.univ : Finset (MultiDegTuple s d m)) =
      multiDegPower (d := d) (Finset.univ : Finset (Fin m)) := by
    ext x; simp [mem_multiDegPower]
  rw [← windowImage_def, h1, windowImage_multiDegPower]

/-- Embedding form of Proposition 3.1: variance bound for the number of pairwise disjoint coordinate
windows `e r : Fin m ↪ Fin n` whose restriction satisfies `P`. -/
theorem variance_bound_emb {s : ℕ} {d : Fin s → ℕ} {m n t : ℕ}
    (_hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) (_hm : 1 ≤ m) (_ht1 : 1 ≤ t)
    (P : Finset (MultiDegTuple s d m) → Prop) [DecidablePred P]
    (e : Fin t → (Fin m ↪ Fin n))
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (Finset.univ.map (e r₁)) (Finset.univ.map (e r₂)))
    {ε : ℝ} (hP : 0 < uniformProb P) (hε : 0 < ε)
    (ht : ε⁻¹ * (uniformProb P)⁻¹ ≤ (t : ℝ)) :
    uniformVar (fun A : Finset (MultiDegTuple s d n) ↦
      ∑ r : Fin t, if P (windowRestrict (e r) A) then (1 : ℝ) else 0) ≤
      ε * (uniformAvg (fun A : Finset (MultiDegTuple s d n) ↦
        ∑ r : Fin t, if P (windowRestrict (e r) A) then (1 : ℝ) else 0)) ^ 2 := by
  have hdisj' : Pairwise fun r₁ r₂ ↦
      Disjoint (Finset.univ.map (reindTuple (d := d) (e r₁)))
        (Finset.univ.map (reindTuple (d := d) (e r₂))) :=
    fun _ _ hne ↦ disjoint_map_reindTuple hd (hdisj hne)
  have hfun : (fun A : Finset (MultiDegTuple s d n) ↦
      ∑ r : Fin t, if P (windowRestrict (e r) A) then (1 : ℝ) else 0) =
      windowCountGen (fun r ↦ reindTuple (d := d) (e r)) P := by
    ext A; rw [windowCountGen_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hres : windowRestrict (e r) A = windowRestrictGen (reindTuple (d := d) (e r)) A := by
      ext p; simp [mem_windowRestrict, mem_windowRestrictGen]
    rw [hres]
  rw [hfun]
  exact variance_bound_disjoint_windows (fun r ↦ reindTuple (d := d) (e r)) hdisj' P hP hε ht

/-- Proposition 3.1 (`variance_bound`): given `t` pairwise disjoint `m`-element subsets
`X r ⊆ Fin n` equipped with arbitrary total orderings `lo r`, if `t ≥ ε⁻¹ * p(P)⁻¹` then the
number of windows on which `h_{(X_r, <_r)}(A ∩ (X_r^{d_1} ⊔ ⋯ ⊔ X_r^{d_s}))` satisfies `P` has
variance at most `ε * (E[N])²`. -/
theorem variance_bound {s : ℕ} {d : Fin s → ℕ} {m n t : ℕ}
    (hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) (hm : 1 ≤ m) (ht1 : 1 ≤ t)
    (P : Finset (MultiDegTuple s d m) → Prop) [DecidablePred P]
    (X : Fin t → Finset (Fin n)) (lo : ∀ r, LinearOrder (X r))
    (hcard : ∀ r, (X r).card = m)
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (X r₁) (X r₂))
    {ε : ℝ} (hP : 0 < uniformProb P) (hε : 0 < ε)
    (ht : ε⁻¹ * (uniformProb P)⁻¹ ≤ (t : ℝ)) :
    uniformVar (fun A : Finset (MultiDegTuple s d n) ↦
      ∑ r : Fin t,
        if P (windowRestrict (orderedSubsetEmb (X r) (lo r) (hcard r)) A) then (1 : ℝ) else 0) ≤
      ε * (uniformAvg (fun A : Finset (MultiDegTuple s d n) ↦
        ∑ r : Fin t,
          if P (windowRestrict (orderedSubsetEmb (X r) (lo r) (hcard r)) A)
            then (1 : ℝ) else 0)) ^ 2 :=
  variance_bound_emb hs hd hm ht1 P (fun r ↦ orderedSubsetEmb (X r) (lo r) (hcard r))
    (fun _ _ hne ↦ by simpa [map_univ_orderedSubsetEmb] using hdisj hne) hP hε ht

private lemma disjoint_intervalFinset_mul {m n t : ℕ} (htn : t * m ≤ n) :
    Pairwise fun r₁ r₂ : Fin t ↦
      Disjoint (Finset.univ.map (intervalEmb (n := n) (m := m) (r₁.1 * m) (by
        have : (r₁.1 + 1) * m ≤ t * m := Nat.mul_le_mul_right m r₁.2
        linarith)))
        (Finset.univ.map (intervalEmb (n := n) (m := m) (r₂.1 * m) (by
          have : (r₂.1 + 1) * m ≤ t * m := Nat.mul_le_mul_right m r₂.2
          linarith))) := by
  intro r₁ r₂ hne
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [← intervalFinset_def, mem_intervalFinset_iff] at hx₁ hx₂
  rcases lt_or_gt_of_ne (show r₁.1 ≠ r₂.1 from fun h ↦ hne (Fin.ext h)) with hlt | hgt
  · have : (r₁.1 + 1) * m ≤ r₂.1 * m := Nat.mul_le_mul_right m hlt; linarith
  · have : (r₂.1 + 1) * m ≤ r₁.1 * m := Nat.mul_le_mul_right m hgt; linarith

/-- Theorem 3.2 (`first_two_results`): for `s, d_i, m ≥ 1` and `0 < ε < δ`, for sufficiently large
`n`, every dense `𝒜 ⊆ 𝒫([n]^{d_1} ⊔ ⋯ ⊔ [n]^{d_s})` of density at least `δ` has density at least
`δ - ε` inside some covering collection `𝒞(I, U)` over a length-`m` interval `I ⊆ [n]` and exterior
set `U` disjoint from `I^{d_1} ⊔ ⋯ ⊔ I^{d_s}`. -/
theorem first_two_results {s : ℕ} {d : Fin s → ℕ} {m : ℕ} {ε δ : ℝ}
    (_hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) (_hm : 1 ≤ m) (hε : 0 < ε) (hεδ : ε < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ 𝒜m : Finset (Finset (MultiDegTuple s d m)), 𝒜m.Nonempty →
        ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
          δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ (l : ℕ) (hl : l + m ≤ n) (U : Finset (MultiDegTuple s d n)),
            Disjoint U (multiDegPower (intervalFinset l hl)) ∧
            (δ - ε) * ((coveringCollection (intervalEmb l hl) 𝒜m U).card : ℝ) ≤
              ((𝒜 ∩ coveringCollection (intervalEmb l hl) 𝒜m U).card : ℝ) := by
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  have hε'δ : ε' < δ := by dsimp [ε']; linarith
  obtain ⟨t, ht⟩ := exists_nat_ge
    (ε'⁻¹ ^ 3 * (Fintype.card (Finset (MultiDegTuple s d m)) : ℝ))
  refine ⟨t * m, fun n hn 𝒜m h𝒜m 𝒜 h𝒜 ↦ ?_⟩
  have hδ_le_one : δ ≤ 1 := by
    have hle : (𝒜.card : ℝ) ≤ (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_univ 𝒜)
    have hpos : (0 : ℝ) < (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  have hhl : ∀ r : Fin t, r.1 * m + m ≤ n := fun r ↦ by
    have : (r.1 + 1) * m ≤ t * m := Nat.mul_le_mul_right m r.2; linarith
  let e : Fin t → (MultiDegTuple s d m ↪ MultiDegTuple s d n) :=
    fun r ↦ reindTuple (d := d) (intervalEmb (r.1 * m) (hhl r))
  have hdisj : Pairwise fun r₁ r₂ ↦
      Disjoint (Finset.univ.map (e r₁)) (Finset.univ.map (e r₂)) :=
    fun _ _ hne ↦ disjoint_map_reindTuple hd (disjoint_intervalFinset_mul hn hne)
  have ht' : ε'⁻¹ ^ 3 *
      ((𝒜m.card : ℝ) / (Fintype.card (Finset (MultiDegTuple s d m)) : ℝ))⁻¹ ≤ (t : ℝ) := by
    have h1le : (1 : ℝ) ≤ (𝒜m.card : ℝ) := by exact_mod_cast h𝒜m.card_pos
    have hinv : ((𝒜m.card : ℝ) / (Fintype.card (Finset (MultiDegTuple s d m)) : ℝ))⁻¹ ≤
        (Fintype.card (Finset (MultiDegTuple s d m)) : ℝ) := by
      rw [inv_div, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Finset (MultiDegTuple s d m)))]
    exact le_trans (mul_le_mul_of_nonneg_left hinv (by positivity)) ht
  rcases covering_disjoint_windows e hdisj 𝒜m h𝒜m 𝒜 hε' hε'δ h𝒜 ht' with ⟨r, U, hU, hdens⟩
  have hU' : Disjoint U (multiDegPower (intervalFinset (r.1 * m) (hhl r))) := by
    simpa [e, map_univ_reindTuple_eq_multiDegPower, intervalFinset_def] using hU
  have hC_eq : 𝒜m.image (fun F ↦ U ∪ F.map (e r)) =
      coveringCollection (intervalEmb (r.1 * m) (hhl r)) 𝒜m U := by
    rw [coveringCollection_eq_image (intervalEmb (r.1 * m) (hhl r)) 𝒜m
      (by simpa [intervalFinset_def] using hU')]
    simp only [e, ← windowImage_def]
  rw [hC_eq] at hdens
  exact ⟨r.1 * m, hhl r, U, hU',
    le_trans (mul_le_mul_of_nonneg_right (by dsimp [ε']; nlinarith) (Nat.cast_nonneg _)) hdens⟩

/-- Second part of Theorem 3.2: if `|𝒜_m| ≥ 4 * δ⁻¹` and `n` is sufficiently large, then some
covering collection `𝒞(I, U)` contains at least two elements of `𝒜`. -/
theorem first_two_results_two_elements {s : ℕ} {d : Fin s → ℕ} {m : ℕ} {δ : ℝ}
    (hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) (hm : 1 ≤ m) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ 𝒜m : Finset (Finset (MultiDegTuple s d m)), 4 * δ⁻¹ ≤ (𝒜m.card : ℝ) →
        ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
          δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ (l : ℕ) (hl : l + m ≤ n) (U : Finset (MultiDegTuple s d n)),
            Disjoint U (multiDegPower (intervalFinset l hl)) ∧
            2 ≤ (𝒜 ∩ coveringCollection (intervalEmb l hl) 𝒜m U).card := by
  obtain ⟨N, hN⟩ := first_two_results (s := s) (d := d) (m := m)
    hs hd hm (half_pos hδ) (half_lt_self hδ)
  refine ⟨N, fun n hn 𝒜m h𝒜m_card 𝒜 h𝒜 ↦ ?_⟩
  have h𝒜m_pos : (0 : ℝ) < (𝒜m.card : ℝ) := lt_of_lt_of_le (by positivity) h𝒜m_card
  have h𝒜m_ne : 𝒜m.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp h𝒜m_pos)
  rcases hN n hn 𝒜m h𝒜m_ne 𝒜 h𝒜 with ⟨l, hl, U, hU, hdens⟩
  refine ⟨l, hl, U, hU, ?_⟩
  rw [card_coveringCollection (intervalEmb l hl) 𝒜m (by simpa [intervalFinset_def] using hU)]
    at hdens
  have h2le : (2 : ℝ) ≤ ((𝒜 ∩ coveringCollection (intervalEmb l hl) 𝒜m U).card : ℝ) := by
    have h1 : (δ - δ / 2) * (4 * δ⁻¹) = 2 := by field_simp [ne_of_gt hδ]; ring
    have h2 := mul_le_mul_of_nonneg_left h𝒜m_card (show 0 ≤ δ - δ / 2 by linarith)
    linarith
  exact_mod_cast h2le

end CoveringMain

/-! ### Hypergraph and simple-graph covering corollaries -/

section GraphHypergraphCovering

/-- Extends a multi-degree uniform hypergraph `U` on `Fin n` by placing the edges of `H` on `Fin m`
inside the window `e : Fin m ↪ Fin n`. -/
def multiHypergraphExtend {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (U : MultiUniformHypergraph s d n) (H : MultiUniformHypergraph s d m) :
    MultiUniformHypergraph s d n :=
  fun i ↦
    { edges := (U i).edges ∪ (H i).edges.image (Finset.map e)
      edge_card := fun f hf ↦ by
        rcases Finset.mem_union.mp hf with hfU | hfH
        · exact (U i).edge_card f hfU
        · rcases Finset.mem_image.mp hfH with ⟨g, hg, rfl⟩
          rw [Finset.card_map]; exact (H i).edge_card g hg }

/-- Edge set of `multiHypergraphExtend`. -/
@[simp]
lemma multiHypergraphExtend_edges {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (U : MultiUniformHypergraph s d n) (H : MultiUniformHypergraph s d m) (i : Fin s) :
    (multiHypergraphExtend e U H i).edges = (U i).edges ∪ (H i).edges.image (Finset.map e) := by
  rfl

private abbrev HyperEdge (s : ℕ) (d : Fin s → ℕ) (n : ℕ) : Type :=
  Σ i : Fin s, {f : Finset (Fin n) // f.card = d i}

private noncomputable def multiHypergraphEquiv (s : ℕ) (d : Fin s → ℕ) (n : ℕ) :
    MultiUniformHypergraph s d n ≃ Finset (HyperEdge s d n) := by
  classical
  exact
    { toFun := fun H ↦ Finset.univ.filter fun x : HyperEdge s d n ↦ x.2.1 ∈ (H x.1).edges
      invFun := fun A i ↦
        { edges := (Finset.univ.filter fun f : {f : Finset (Fin n) // f.card = d i} ↦
            (⟨i, f⟩ : HyperEdge s d n) ∈ A).image Subtype.val
          edge_card := fun f hf ↦ by rcases Finset.mem_image.mp hf with ⟨g, _, rfl⟩; exact g.2 }
      left_inv := fun H ↦ funext fun i ↦ TauCeti.UniformHypergraph.ext <| by
        ext f; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hg, hEq⟩ ↦ hEq ▸ hg, fun hf ↦ ⟨⟨f, (H i).edge_card f hf⟩, hf, rfl⟩⟩
      right_inv := fun A ↦ by
        ext ⟨i, f⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨_, hg, hEq⟩ ↦ Subtype.ext hEq ▸ hg, fun hA ↦ ⟨f, hA, rfl⟩⟩ }

private def reindHyperEdge {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n) :
    HyperEdge s d m ↪ HyperEdge s d n where
  toFun x := ⟨x.1, ⟨x.2.1.map e, by rw [Finset.card_map, x.2.2]⟩⟩
  inj' := fun ⟨i, ⟨f₁, hf₁⟩⟩ ⟨j, ⟨f₂, hf₂⟩⟩ hEq ↦ by
    simp only [Sigma.mk.inj_iff] at hEq
    rcases hEq with ⟨rfl, hsub⟩
    have hf : f₁ = f₂ := Finset.map_injective e (congrArg Subtype.val (eq_of_heq hsub))
    subst hf; rfl

private lemma reindHyperEdge_apply {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (x : HyperEdge s d m) :
    reindHyperEdge e x = ⟨x.1, ⟨x.2.1.map e, by rw [Finset.card_map, x.2.2]⟩⟩ := rfl

private lemma mem_map_univ_reindHyperEdge_iff {s : ℕ} {d : Fin s → ℕ} {m n : ℕ}
    (e : Fin m ↪ Fin n) (x : HyperEdge s d n) :
    x ∈ Finset.univ.map (reindHyperEdge (s := s) (d := d) e) ↔ x.2.1 ⊆ Finset.univ.map e := by
  rcases x with ⟨i, ⟨f, hf⟩⟩
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, ⟨g, hg⟩⟩, hEq⟩
    rw [reindHyperEdge_apply] at hEq
    dsimp only at hEq
    rw [Sigma.mk.inj_iff] at hEq
    rcases hEq with ⟨rfl, hsub⟩
    have hmap : g.map e = f := congrArg Subtype.val (eq_of_heq hsub)
    rw [← hmap]
    exact Finset.map_subset_map.mpr (Finset.subset_univ g)
  · intro hsub
    let g : Finset (Fin m) := Finset.univ.filter fun a ↦ e a ∈ f
    have hgmap : g.map e = f := by
      ext v; simp only [g, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ha, hEq⟩ ↦ hEq ▸ ha, fun hv ↦ by
        rcases Finset.mem_map.mp (hsub hv) with ⟨a, _, rfl⟩; exact ⟨a, hv, rfl⟩⟩
    have hgcard : g.card = d i := by rw [← Finset.card_map e, hgmap, hf]
    refine ⟨⟨i, ⟨g, hgcard⟩⟩, ?_⟩
    rw [reindHyperEdge_apply]
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hgmap))

private lemma disjoint_map_reindHyperEdge {s : ℕ} {d : Fin s → ℕ} {m n : ℕ}
    (hd : ∀ i, 1 ≤ d i) {e₁ e₂ : Fin m ↪ Fin n}
    (hdisj : Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂)) :
    Disjoint (Finset.univ.map (reindHyperEdge (s := s) (d := d) e₁))
      (Finset.univ.map (reindHyperEdge (s := s) (d := d) e₂)) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_map_univ_reindHyperEdge_iff] at hx₁ hx₂
  rcases Finset.card_pos.mp (show 0 < x.2.1.card by rw [x.2.2]; exact hd x.1) with ⟨v, hv⟩
  exact Finset.disjoint_left.mp hdisj (hx₁ hv) (hx₂ hv)

private lemma card_finset_hyperEdge {s : ℕ} {d : Fin s → ℕ} {n : ℕ} :
    (Fintype.card (Finset (HyperEdge s d n)) : ℝ) =
      ∏ i : Fin s, (2 : ℝ) ^ (n.choose (d i)) := by
  have hsub : ∀ i : Fin s,
      Fintype.card {f : Finset (Fin n) // f.card = d i} = n.choose (d i) := fun i ↦ by
    have hcard := Finset.card_powersetCard (d i) (Finset.univ : Finset (Fin n))
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    rw [← hcard, ← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun x : {f : Finset (Fin n) // f.card = d i} ↦
      (⟨x.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩⟩ :
        (Finset.univ.powersetCard (d i))))
      ⟨fun x y hEq ↦ by cases x; cases y; exact Subtype.ext (by simpa using hEq),
       fun ⟨f, hf⟩ ↦ ⟨⟨f, (Finset.mem_powersetCard.mp hf).2⟩, rfl⟩⟩
  rw [Fintype.card_finset, Fintype.card_sigma]
  simp_rw [hsub]
  rw [Nat.cast_pow, Nat.cast_ofNat, Finset.prod_pow_eq_pow_sum]

private lemma multiHypergraphEquiv_extend {s : ℕ} {d : Fin s → ℕ} {m n : ℕ}
    (e : Fin m ↪ Fin n) (U : Finset (HyperEdge s d n)) (H : MultiUniformHypergraph s d m) :
    multiHypergraphEquiv s d n (multiHypergraphExtend e ((multiHypergraphEquiv s d n).symm U) H) =
      U ∪ (multiHypergraphEquiv s d m H).map (reindHyperEdge e) := by
  classical
  ext ⟨i, f⟩
  have hL : (⟨i, f⟩ : HyperEdge s d n) ∈
      multiHypergraphEquiv s d n
        (multiHypergraphExtend e ((multiHypergraphEquiv s d n).symm U) H) ↔
      f.1 ∈ ((multiHypergraphEquiv s d n).symm U i).edges ∨
        f.1 ∈ (H i).edges.image (Finset.map e) := by
    simp [multiHypergraphEquiv, multiHypergraphExtend_edges]
  have hU : f.1 ∈ ((multiHypergraphEquiv s d n).symm U i).edges ↔
      (⟨i, f⟩ : HyperEdge s d n) ∈ U := by
    simp only [multiHypergraphEquiv, Equiv.coe_fn_symm_mk, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hg, hEq⟩ ↦ Subtype.ext hEq ▸ hg, fun h ↦ ⟨f, h, rfl⟩⟩
  have hH : f.1 ∈ (H i).edges.image (Finset.map e) ↔
      (⟨i, f⟩ : HyperEdge s d n) ∈ (multiHypergraphEquiv s d m H).map (reindHyperEdge e) := by
    simp only [Finset.mem_image, Finset.mem_map, multiHypergraphEquiv, Equiv.coe_fn_mk,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, hg, hmap⟩
      refine ⟨⟨i, ⟨g, (H i).edge_card g hg⟩⟩, hg, ?_⟩
      rw [reindHyperEdge_apply]
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hmap))
    · rintro ⟨⟨j, ⟨g, hgcard⟩⟩, hg, hEq⟩
      rw [reindHyperEdge_apply, Sigma.mk.inj_iff] at hEq
      rcases hEq with ⟨rfl, hsub⟩
      exact ⟨g, hg, congrArg Subtype.val (eq_of_heq hsub)⟩
  rw [hL, hU, hH, Finset.mem_union]

/-- Multi-degree uniform hypergraph covering corollary: for sufficiently large `n`, any dense
collection `𝒢` of multi-degree uniform hypergraphs on `Fin n` admits a length-`m` interval window
and exterior hypergraph `U` such that at least a `(δ - ε)`-fraction of `𝒢m` extends into `𝒢`. -/
theorem covering_multiHypergraph {s : ℕ} {d : Fin s → ℕ} {m : ℕ} {ε δ : ℝ}
    (_hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) (_hm : 1 ≤ m) (hε : 0 < ε) (hεδ : ε < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ 𝒢m : Finset (MultiUniformHypergraph s d m), 𝒢m.Nonempty →
        ∀ 𝒢 : Finset (MultiUniformHypergraph s d n),
          δ * (∏ i : Fin s, (2 : ℝ) ^ (n.choose (d i))) ≤ (𝒢.card : ℝ) →
          ∃ (l : ℕ) (hl : l + m ≤ n) (U : MultiUniformHypergraph s d n)
            (𝒢' : Finset (MultiUniformHypergraph s d m)),
            (∀ i f, f ∈ (U i).edges → ¬ f ⊆ intervalFinset l hl) ∧
            𝒢' ⊆ 𝒢m ∧
            (δ - ε) * (𝒢m.card : ℝ) ≤ (𝒢'.card : ℝ) ∧
            ∀ H ∈ 𝒢', multiHypergraphExtend (intervalEmb l hl) U H ∈ 𝒢 := by
  classical
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  have hε'δ : ε' < δ := by dsimp [ε']; linarith
  obtain ⟨t, ht⟩ := exists_nat_ge
    (ε'⁻¹ ^ 3 * (Fintype.card (Finset (HyperEdge s d m)) : ℝ))
  refine ⟨t * m, fun n hn 𝒢m h𝒢m 𝒢 h𝒢 ↦ ?_⟩
  let eqvm := multiHypergraphEquiv s d m
  let eqvn := multiHypergraphEquiv s d n
  let 𝒜m : Finset (Finset (HyperEdge s d m)) := 𝒢m.image eqvm
  let 𝒜 : Finset (Finset (HyperEdge s d n)) := 𝒢.image eqvn
  have h𝒜m_ne : 𝒜m.Nonempty := h𝒢m.image eqvm
  have h𝒜_dens : δ * (Fintype.card (Finset (HyperEdge s d n)) : ℝ) ≤ (𝒜.card : ℝ) := by
    rw [card_finset_hyperEdge, Finset.card_image_of_injective 𝒢 eqvn.injective]; exact h𝒢
  have hδ_le_one : δ ≤ 1 := by
    have hle : (𝒜.card : ℝ) ≤ (Fintype.card (Finset (HyperEdge s d n)) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_univ 𝒜)
    have hpos : (0 : ℝ) < (Fintype.card (Finset (HyperEdge s d n)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  have hhl : ∀ r : Fin t, r.1 * m + m ≤ n := fun r ↦ by
    have : (r.1 + 1) * m ≤ t * m := Nat.mul_le_mul_right m r.2; linarith
  let e : Fin t → (HyperEdge s d m ↪ HyperEdge s d n) :=
    fun r ↦ reindHyperEdge (s := s) (d := d) (intervalEmb (r.1 * m) (hhl r))
  have hdisj : Pairwise fun r₁ r₂ ↦
      Disjoint (Finset.univ.map (e r₁)) (Finset.univ.map (e r₂)) :=
    fun _ _ hne ↦ disjoint_map_reindHyperEdge hd (disjoint_intervalFinset_mul hn hne)
  have ht' : ε'⁻¹ ^ 3 *
      ((𝒜m.card : ℝ) / (Fintype.card (Finset (HyperEdge s d m)) : ℝ))⁻¹ ≤ (t : ℝ) := by
    have h1le : (1 : ℝ) ≤ (𝒜m.card : ℝ) := by exact_mod_cast h𝒜m_ne.card_pos
    have hinv : ((𝒜m.card : ℝ) / (Fintype.card (Finset (HyperEdge s d m)) : ℝ))⁻¹ ≤
        (Fintype.card (Finset (HyperEdge s d m)) : ℝ) := by
      rw [inv_div, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Finset (HyperEdge s d m)))]
    exact le_trans (mul_le_mul_of_nonneg_left hinv (by positivity)) ht
  rcases covering_disjoint_windows e hdisj 𝒜m h𝒜m_ne 𝒜 hε' hε'δ h𝒜_dens ht' with
    ⟨r, Uset, hUdisj, hdens⟩
  let l := r.1 * m
  have hl : l + m ≤ n := hhl r
  let U : MultiUniformHypergraph s d n := eqvn.symm Uset
  let 𝒢' : Finset (MultiUniformHypergraph s d m) :=
    𝒢m.filter fun H ↦ multiHypergraphExtend (intervalEmb l hl) U H ∈ 𝒢
  refine ⟨l, hl, U, 𝒢', ?_, Finset.filter_subset _ _, ?_, fun H hH ↦ (Finset.mem_filter.mp hH).2⟩
  · intro i f hf hsub
    have hmemU : (⟨i, ⟨f, (U i).edge_card f hf⟩⟩ : HyperEdge s d n) ∈ Uset := by
      have : (⟨i, ⟨f, (U i).edge_card f hf⟩⟩ : HyperEdge s d n) ∈ eqvn U := by
        simp [eqvn, multiHypergraphEquiv, hf]
      rwa [show eqvn U = Uset from eqvn.apply_symm_apply Uset] at this
    exact Finset.disjoint_left.mp hUdisj hmemU
      ((mem_map_univ_reindHyperEdge_iff (intervalEmb l hl) _).mpr
        (by simpa [intervalFinset_def] using hsub))
  · let φ : MultiUniformHypergraph s d m → Finset (HyperEdge s d n) :=
      fun H ↦ Uset ∪ (eqvm H).map (e r)
    have hφ_inj : Function.Injective φ := fun H₁ H₂ hEq ↦ by
      have hres := congrArg (windowRestrictGen (e r)) hEq
      rw [windowRestrictGen_union_map (e r) hUdisj,
        windowRestrictGen_union_map (e r) hUdisj] at hres
      exact eqvm.injective hres
    have hφ_eq : ∀ H, φ H = eqvn (multiHypergraphExtend (intervalEmb l hl) U H) := fun H ↦
      (multiHypergraphEquiv_extend (intervalEmb l hl) Uset H).symm
    have hC_card : (𝒜m.image fun F ↦ Uset ∪ F.map (e r)).card = 𝒢m.card := by
      have himg : (𝒜m.image fun F ↦ Uset ∪ F.map (e r)) = 𝒢m.image φ := by ext A; simp [𝒜m, φ]
      rw [himg, Finset.card_image_of_injective 𝒢m hφ_inj]
    have hInt_card : (𝒜 ∩ 𝒜m.image fun F ↦ Uset ∪ F.map (e r)).card = 𝒢'.card := by
      have himg : 𝒜 ∩ (𝒜m.image fun F ↦ Uset ∪ F.map (e r)) = 𝒢'.image φ := by
        ext A; simp only [Finset.mem_inter, 𝒜, 𝒜m, Finset.mem_image, 𝒢', Finset.mem_filter]
        constructor
        · rintro ⟨⟨G, hG, rfl⟩, ⟨F, ⟨H, hH, rfl⟩, hEq⟩⟩
          exact ⟨H, ⟨hH, (eqvn.injective ((hφ_eq H).symm.trans hEq)).symm ▸ hG⟩, hEq⟩
        · rintro ⟨H, ⟨hH, hExt⟩, rfl⟩
          exact ⟨⟨multiHypergraphExtend (intervalEmb l hl) U H, hExt, (hφ_eq H).symm⟩,
            ⟨eqvm H, ⟨H, hH, rfl⟩, rfl⟩⟩
      rw [himg, Finset.card_image_of_injective 𝒢' hφ_inj]
    rw [hC_card, hInt_card] at hdens
    exact le_trans (mul_le_mul_of_nonneg_right (by dsimp [ε']; nlinarith) (Nat.cast_nonneg _)) hdens

/-- Extends a simple graph `U` on `Fin n` by placing the edges of `H` on `Fin m` inside the window
`e : Fin m ↪ Fin n`. -/
def simpleGraphExtend {m n : ℕ} (e : Fin m ↪ Fin n)
    (U : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) : SimpleGraph (Fin n) where
  Adj x y := U.Adj x y ∨ ∃ a b : Fin m, e a = x ∧ e b = y ∧ H.Adj a b
  symm := ⟨fun _ _ h ↦ h.elim (fun hU ↦ Or.inl (U.symm.1 _ _ hU))
    (fun ⟨a, b, ha, hb, hH⟩ ↦ Or.inr ⟨b, a, hb, ha, H.symm.1 _ _ hH⟩)⟩
  loopless := ⟨fun x h ↦ h.elim (U.loopless.1 x)
    (fun ⟨_, _, ha, hb, hH⟩ ↦ H.ne_of_adj hH (e.injective (ha.trans hb.symm)))⟩

/-- Adjacency characterization for `simpleGraphExtend`. -/
@[simp]
lemma simpleGraphExtend_adj {m n : ℕ} (e : Fin m ↪ Fin n)
    (U : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) (x y : Fin n) :
    (simpleGraphExtend e U H).Adj x y ↔
      U.Adj x y ∨ ∃ a b : Fin m, e a = x ∧ e b = y ∧ H.Adj a b := by rfl

private noncomputable def simpleGraphEquivMulti (n : ℕ) :
    SimpleGraph (Fin n) ≃ MultiUniformHypergraph 1 (fun _ ↦ 2) n := by
  classical
  exact
    { toFun := fun G _ ↦ G.toUniformHypergraph
      invFun := fun H ↦
        { Adj := fun x y ↦ x ≠ y ∧ ({x, y} : Finset (Fin n)) ∈ (H 0).edges
          symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [Finset.pair_comm]⟩⟩
          loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
      left_inv := fun G ↦ by
        ext x y; simp only [SimpleGraph.insert_mem_toUniformHypergraph_edges]
        exact ⟨And.right, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩
      right_inv := fun H ↦ funext fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i
        apply TauCeti.UniformHypergraph.ext
        ext f
        have hmem : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            f ∈ G.toUniformHypergraph.edges ↔ G.IsNClique 2 f :=
          fun _ _ ↦ SimpleGraph.mem_toUniformHypergraph_edges
        rw [hmem, SimpleGraph.isNClique_iff]
        constructor
        · rintro ⟨hcliq, hcard⟩
          rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
          exact (hcliq (Finset.mem_insert_self x {y})
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) hxy).2
        · intro hf
          have hcard : f.card = 2 := (H 0).edge_card f hf
          rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
          refine ⟨fun a ha b hb hab ↦ ⟨hab, ?_⟩, hcard⟩
          rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hf
          · rwa [Finset.pair_comm]
          · exact absurd rfl hab }

private lemma simpleGraphEquivMulti_extend {m n : ℕ} (e : Fin m ↪ Fin n)
    (U : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    simpleGraphEquivMulti n (simpleGraphExtend e U H) =
      multiHypergraphExtend e (simpleGraphEquivMulti n U) (simpleGraphEquivMulti m H) := by
  classical
  funext i; obtain rfl : i = 0 := Fin.eq_zero i
  apply TauCeti.UniformHypergraph.ext
  ext f
  simp only [simpleGraphEquivMulti, Equiv.coe_fn_mk, multiHypergraphExtend_edges,
    Finset.mem_union, Finset.mem_image, SimpleGraph.mem_toUniformHypergraph_edges]
  constructor
  · intro hf
    rw [SimpleGraph.isNClique_iff] at hf
    rcases Finset.card_eq_two.mp hf.2 with ⟨x, y, hxy, rfl⟩
    have hadj := hf.1 (Finset.mem_insert_self x {y})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) hxy
    rcases (simpleGraphExtend_adj e U H x y).mp hadj with hU | ⟨a, b, rfl, rfl, hH⟩
    · left; rwa [← SimpleGraph.mem_toUniformHypergraph_edges,
        SimpleGraph.insert_mem_toUniformHypergraph_edges]
    · right; refine ⟨{a, b}, ?_, by simp⟩
      rwa [← SimpleGraph.mem_toUniformHypergraph_edges,
        SimpleGraph.insert_mem_toUniformHypergraph_edges]
  · rintro (hfU | ⟨g, hgH, rfl⟩)
    · rw [SimpleGraph.isNClique_iff] at hfU ⊢
      exact ⟨fun a ha b hb hab ↦ Or.inl (hfU.1 ha hb hab), hfU.2⟩
    · rw [SimpleGraph.isNClique_iff] at hgH
      rcases Finset.card_eq_two.mp hgH.2 with ⟨a, b, hab, rfl⟩
      have hHad : H.Adj a b := hgH.1 (Finset.mem_insert_self a {b})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hab
      rw [Finset.map_insert, Finset.map_singleton,
        ← SimpleGraph.mem_toUniformHypergraph_edges,
        SimpleGraph.insert_mem_toUniformHypergraph_edges]
      exact Or.inr ⟨a, b, rfl, rfl, hHad⟩

/-- Simple-graph covering corollary: for sufficiently large `n`, any dense collection `𝒢` of
simple graphs on `Fin n` admits a length-`m` interval window and exterior graph `U` (having no
edges inside the window) such that at least a `(δ - ε)`-fraction of `𝒢m` extends into `𝒢`. -/
theorem covering_simpleGraph {m : ℕ} {ε δ : ℝ}
    (hm : 1 ≤ m) (hε : 0 < ε) (hεδ : ε < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ 𝒢m : Finset (SimpleGraph (Fin m)), 𝒢m.Nonempty →
        ∀ 𝒢 : Finset (SimpleGraph (Fin n)),
          δ * ((2 : ℝ) ^ (n.choose 2)) ≤ (𝒢.card : ℝ) →
          ∃ (l : ℕ) (hl : l + m ≤ n) (U : SimpleGraph (Fin n))
            (𝒢' : Finset (SimpleGraph (Fin m))),
            (∀ x y, U.Adj x y → ¬ (x ∈ intervalFinset l hl ∧ y ∈ intervalFinset l hl)) ∧
            𝒢' ⊆ 𝒢m ∧
            (δ - ε) * (𝒢m.card : ℝ) ≤ (𝒢'.card : ℝ) ∧
            ∀ H ∈ 𝒢', simpleGraphExtend (intervalEmb l hl) U H ∈ 𝒢 := by
  classical
  obtain ⟨N, hN⟩ := covering_multiHypergraph (s := 1) (d := fun _ ↦ 2) (m := m)
    (le_refl 1) (fun _ ↦ by omega) hm hε hεδ
  refine ⟨N, fun n hn 𝒢m h𝒢m 𝒢 h𝒢 ↦ ?_⟩
  let eqvm := simpleGraphEquivMulti m
  let eqvn := simpleGraphEquivMulti n
  let ℋm := 𝒢m.image eqvm
  let ℋ := 𝒢.image eqvn
  have hℋ_dens : δ * (∏ _i : Fin 1, (2 : ℝ) ^ (n.choose 2)) ≤ (ℋ.card : ℝ) := by
    simpa [ℋ, Finset.card_image_of_injective 𝒢 eqvn.injective] using h𝒢
  rcases hN n hn ℋm (h𝒢m.image eqvm) ℋ hℋ_dens with
    ⟨l, hl, U_hyp, ℋ', hU_hyp, hℋ'_sub, hℋ'_dens, hExt⟩
  let U : SimpleGraph (Fin n) := eqvn.symm U_hyp
  let 𝒢' : Finset (SimpleGraph (Fin m)) := ℋ'.image eqvm.symm
  refine ⟨l, hl, U, 𝒢', ?_, ?_, ?_, ?_⟩
  · intro x y hAdj ⟨hx, hy⟩
    have hmem : ({x, y} : Finset (Fin n)) ∈ (U_hyp 0).edges := by
      have : ({x, y} : Finset (Fin n)) ∈ (eqvn U 0).edges := by
        simpa [eqvn, simpleGraphEquivMulti, SimpleGraph.insert_mem_toUniformHypergraph_edges]
          using hAdj
      rwa [show eqvn U = U_hyp from eqvn.apply_symm_apply U_hyp] at this
    refine hU_hyp 0 {x, y} hmem fun z hz ↦ ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨H_hyp, hH_hyp, rfl⟩
    rcases Finset.mem_image.mp (hℋ'_sub hH_hyp) with ⟨G, hG, hEq⟩
    rwa [← hEq, eqvm.symm_apply_apply]
  · rw [Finset.card_image_of_injective ℋ' eqvm.symm.injective,
      ← Finset.card_image_of_injective 𝒢m eqvm.injective]
    exact hℋ'_dens
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨H_hyp, hH_hyp, rfl⟩
    have hExt' := hExt H_hyp hH_hyp
    rw [show U_hyp = eqvn U from (eqvn.apply_symm_apply U_hyp).symm,
      show H_hyp = eqvm (eqvm.symm H_hyp) from (eqvm.apply_symm_apply H_hyp).symm,
      ← simpleGraphEquivMulti_extend] at hExt'
    rcases Finset.mem_image.mp hExt' with ⟨G, hG, hEq⟩
    rwa [← eqvn.injective hEq]

end GraphHypergraphCovering

end Papers.arxiv_2408_06812
