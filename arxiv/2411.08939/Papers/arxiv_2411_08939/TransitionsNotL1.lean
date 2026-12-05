module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliette Favereau, Mathieu Hoyrup, "Local
   generation of tilings: the even bicolor Wang tilesets", arXiv:2411.08939,
   https://arxiv.org/abs/2411.08939. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08939.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# The `\overline{ℤ}` Obstruction to Membership in `L^1`

This module formalizes the one-dimensional monotone-transition subshift `\overline{ℤ}`, the
Erdős–Rado sunflower lemma, and the theorem that no weakly mixing `ℤ^d`-subshift having
`\overline{ℤ}` as a weak factor belongs to the narrow-generation class `L^1` (in Lean with standard
axioms).

## Main declarations

* `Papers.arxiv_2411_08939.zBarSubshift`, `zBarStep`, `zBarSubshift_isOfFiniteType`,
  `mem_zBarSubshift_cases`: the one-dimensional subshift of finite type `\overline{ℤ}` on `Bool`
  with forbidden word `10` and its complete configuration classification.
* `Papers.arxiv_2411_08939.not_inL1_of_isWeaklyMixing_of_weakFactor_zBar`: any weakly mixing
  `ℤ^d`-subshift having `zBarSubshift` as a weak factor does not belong to `L^1`.

## Source correspondence

* `arXiv:2411.08939` (`content2.tex`, Section 4, Theorem 4.1):
  complete formalization of the `\overline{ℤ}` obstruction to `L^1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_08939

open Set SymbolicDynamics.FullShift

/-! ### The one-dimensional monotone-transition SFT `\overline{ℤ}` -/

/-- The one-dimensional subshift `\overline{ℤ}` on `Bool` consisting of monotone configurations
where `true` (`1`, black) is never followed immediately to the right by `false` (`0`, white). -/
def zBarSubshift : Subshift Bool (Zd 1) where
  carrier := {y : Zd 1 → Bool | ∀ i : ℤ, y (vec1 i) = true → y (vec1 (i + 1)) = true}
  isClosed := by
    have heq : {y : Zd 1 → Bool | ∀ i : ℤ, y (vec1 i) = true → y (vec1 (i + 1)) = true} =
        ⋂ i : ℤ, {y : Zd 1 → Bool | y (vec1 i) = false} ∪
          {y : Zd 1 → Bool | y (vec1 (i + 1)) = true} := by
      ext y; simp only [Set.mem_ofPred_eq, mem_iInter, mem_union]
      exact forall_congr' fun i ↦ by cases y (vec1 i) <;> simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      (isClosed_eq (continuous_apply (vec1 i)) continuous_const).union
        (isClosed_eq (continuous_apply (vec1 (i + 1))) continuous_const)
  mapsTo := by
    intro g y hy i hi
    have hshift : ∀ z : ℤ, shift g y (vec1 z) = y (vec1 (g 0 + z)) := fun z ↦ by
      have hgz : g + vec1 z = vec1 (g 0 + z) := by ext idx; rw [Subsingleton.elim idx 0]; rfl
      rw [shift_apply, hgz]
    rw [hshift] at hi ⊢
    have hstep := hy (g 0 + i) hi
    rwa [show g 0 + i + 1 = g 0 + (i + 1) by omega] at hstep

/-- Membership characterization for `zBarSubshift`. -/
@[simp, grind =] theorem mem_zBarSubshift_iff {y : Zd 1 → Bool} :
    y ∈ zBarSubshift ↔ ∀ i : ℤ, y (vec1 i) = true → y (vec1 (i + 1)) = true := Iff.rfl

/-- Monotonicity of configurations in `zBarSubshift`: once `true` at `i`, `y` stays `true` for all
`j ≥ i`. -/
theorem mem_zBarSubshift_mono {y : Zd 1 → Bool} (hy : y ∈ zBarSubshift) {i j : ℤ}
    (hij : i ≤ j) (hi : y (vec1 i) = true) : y (vec1 j) = true := by
  rw [mem_zBarSubshift_iff] at hy
  suffices ∀ n : ℕ, y (vec1 (i + (n : ℤ))) = true by
    have h := this (j - i).toNat
    rwa [show i + ((j - i).toNat : ℤ) = j by omega] at h
  intro n
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    rw [show i + ((n + 1 : ℕ) : ℤ) = (i + (n : ℤ)) + 1 by omega]
    exact hy (i + (n : ℤ)) ih

/-- Contrapositive monotonicity in `zBarSubshift`: if `false` at `j`, then `false` for all `i ≤ j`.
-/
theorem mem_zBarSubshift_false_mono {y : Zd 1 → Bool} (hy : y ∈ zBarSubshift) {i j : ℤ}
    (hij : i ≤ j) (hj : y (vec1 j) = false) : y (vec1 i) = false := by
  cases h : y (vec1 i)
  · rfl
  · have := mem_zBarSubshift_mono hy hij h; rw [hj] at this; cases this

/-- `zBarSubshift` is a subshift of finite type with window `{0, vec1 1}`. -/
theorem zBarSubshift_isOfFiniteType : zBarSubshift.IsOfFiniteType := by
  let W : Finset (Zd 1) := {0, vec1 1}
  let localOK : (Zd 1 → Bool) → Prop := fun cfg ↦ cfg 0 = true → cfg (vec1 1) = true
  let F : Set (Pattern Bool (Zd 1)) := {q | q.support = W ∧ ¬ localOK q.config}
  refine Subshift.HasWindow.isOfFiniteType (W := W) ⟨F, fun q hq ↦ hq.1.le, ?_⟩
  ext y
  simp only [mem_zBarSubshift_iff, Subshift.mem_ofForbidden_iff, F, Set.mem_ofPred_eq]
  refine ⟨fun hy q ⟨hsup, hnot⟩ p hoc ↦ hnot fun h0 ↦ ?_, fun h i hi ↦ ?_⟩
  · rw [Pattern.occursInAt_iff, hsup] at hoc
    have hy0 : y p = q.config 0 := by simpa using hoc 0 (by simp [W])
    have hy1 : y (p + vec1 1) = q.config (vec1 1) := hoc (vec1 1) (by simp [W])
    rw [← hy1, ← eta_vec1 p, ← vec1_add]
    exact hy (p 0) (by rwa [eta_vec1 p, hy0])
  · by_contra hnot1
    have h0W : (0 : Zd 1) ∈ W := by simp [W]
    have h1W : vec1 1 ∈ W := by simp [W]
    refine h (Pattern.fromConfig (shift (vec1 i) y) W) ⟨Pattern.fromConfig_support _ _, ?_⟩
      (vec1 i) (Pattern.fromConfig_shift_eq_iff_occursInAt.mp rfl)
    intro hok
    apply hnot1
    have hval := hok (by rwa [Pattern.fromConfig_config_of_mem _ _ h0W, shift_apply, add_zero])
    rwa [Pattern.fromConfig_config_of_mem _ _ h1W, shift_apply, ← vec1_add] at hval

/-- Step configuration in `\overline{ℤ}` transitioning from `false` (`< m`) to `true` (`≥ m`). -/
def zBarStep (m : ℤ) : Zd 1 → Bool := fun p ↦ decide (m ≤ p 0)

/-- Evaluation of `zBarStep m` at `p`. -/
@[simp, grind =] theorem zBarStep_apply (m : ℤ) (p : Zd 1) :
    zBarStep m p = decide (m ≤ p 0) := rfl

/-- Every step configuration `zBarStep m` belongs to `zBarSubshift`. -/
theorem zBarStep_mem (m : ℤ) : zBarStep m ∈ zBarSubshift := by
  rw [mem_zBarSubshift_iff]
  intro i hi
  change decide (m ≤ i) = true at hi
  change decide (m ≤ i + 1) = true
  rw [decide_eq_true_eq] at hi ⊢; omega

/-- The all-white (`false`) configuration belongs to `zBarSubshift`. -/
theorem zBarConstFalse_mem : (fun _ : Zd 1 ↦ false) ∈ zBarSubshift := by
  rw [mem_zBarSubshift_iff]; intro _ h; cases h

/-- The all-black (`true`) configuration belongs to `zBarSubshift`. -/
theorem zBarConstTrue_mem : (fun _ : Zd 1 ↦ true) ∈ zBarSubshift := by
  rw [mem_zBarSubshift_iff]; intro _ _; rfl

/-- Every configuration in `zBarSubshift` is all-`false`, all-`true`, or `zBarStep m` for a unique
transition point `m : ℤ`. -/
theorem mem_zBarSubshift_cases {y : Zd 1 → Bool} (hy : y ∈ zBarSubshift) :
    y = (fun _ ↦ false) ∨ y = (fun _ ↦ true) ∨ ∃ m : ℤ, y = zBarStep m := by
  by_cases hallF : ∀ i : ℤ, y (vec1 i) = false
  · exact Or.inl (funext fun p ↦ by rw [← eta_vec1 p, hallF (p 0)])
  · push Not at hallF
    obtain ⟨i₁, hi₁⟩ := hallF
    have hi₁_true : y (vec1 i₁) = true := by cases h : y (vec1 i₁) <;> simp_all
    by_cases hallT : ∀ i : ℤ, y (vec1 i) = true
    · exact Or.inr (Or.inl (funext fun p ↦ by rw [← eta_vec1 p, hallT (p 0)]))
    · push Not at hallT
      obtain ⟨i₀, hi₀⟩ := hallT
      have hi₀_false : y (vec1 i₀) = false := by cases h : y (vec1 i₀) <;> simp_all
      have hilt : i₀ < i₁ := by
        by_contra hle
        have := mem_zBarSubshift_mono hy (by omega : i₁ ≤ i₀) hi₁_true
        rw [hi₀_false] at this; cases this
      classical
      have hex : ∃ n : ℕ, y (vec1 (i₀ + (n : ℤ))) = true :=
        ⟨(i₁ - i₀).toNat, by rwa [show i₀ + ((i₁ - i₀).toNat : ℤ) = i₁ by omega]⟩
      let n := Nat.find hex
      have hn_spec : y (vec1 (i₀ + (n : ℤ))) = true := Nat.find_spec hex
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        rw [hn0, Int.ofNat_zero, add_zero, hi₀_false] at hn_spec; cases hn_spec
      let m : ℤ := i₀ + (n : ℤ)
      have hm_prev : y (vec1 (m - 1)) = false := by
        have hlt : n - 1 < n := by omega
        have hmin := Nat.find_min hex hlt
        have heq : i₀ + ((n - 1 : ℕ) : ℤ) = m - 1 := by omega
        rw [heq] at hmin
        cases h : y (vec1 (m - 1)) <;> simp_all
      refine Or.inr (Or.inr ⟨m, funext fun p ↦ ?_⟩)
      rw [← eta_vec1 p, zBarStep_apply, vec1_apply]
      by_cases hmp : m ≤ p 0
      · rw [decide_eq_true hmp]; exact mem_zBarSubshift_mono hy hmp hn_spec
      · rw [decide_eq_false hmp]
        exact mem_zBarSubshift_false_mono hy (by omega : p 0 ≤ m - 1) hm_prev

/-! ### Erdős–Rado Sunflower Lemma and the `\overline{ℤ}` Obstruction to `L^1` -/

/-- The Erdős–Rado sunflower lemma on finite sets of natural numbers: for any set size bound `k`
and target petal count `p`, sufficiently large families of sets of cardinality `≤ k` contain a
sunflower of size `≥ p`. -/
private theorem sunflower_lemma (k p : ℕ) :
    ∃ B : ℕ, ∀ (ℱ : Finset (Finset ℕ)),
      (∀ S ∈ ℱ, S.card ≤ k) → B ≤ ℱ.card →
        ∃ (𝒮 : Finset (Finset ℕ)) (C : Finset ℕ),
          𝒮 ⊆ ℱ ∧ p ≤ 𝒮.card ∧ ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ≠ S₂ → S₁ ∩ S₂ = C := by
  classical
  rcases eq_zero_or_pos p with rfl | hp_pos
  · exact ⟨0, fun _ _ _ ↦ ⟨∅, ∅, Finset.empty_subset _, Nat.zero_le _,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩⟩
  induction k with
  | zero =>
    refine ⟨2, fun ℱ hcard hB ↦ ?_⟩
    have hsub : ℱ ⊆ {∅} := fun S hS ↦
      Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard S hS)))
    have hle : ℱ.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  | succ k ih =>
    obtain ⟨B₀, hB₀⟩ := ih
    let B' : ℕ := max B₀ 1
    refine ⟨(p - 1) * (k + 1) * B' + 2, fun ℱ hcard hB ↦ ?_⟩
    let ℱ' : Finset (Finset ℕ) := ℱ.erase ∅
    have hℱ'_sub : ℱ' ⊆ ℱ := Finset.erase_subset ∅ ℱ
    have hℱ'_card : (p - 1) * (k + 1) * B' + 1 ≤ ℱ'.card := by
      dsimp only [ℱ']
      by_cases hemp : (∅ : Finset ℕ) ∈ ℱ
      · have := Finset.card_erase_of_mem hemp; omega
      · rw [Finset.erase_eq_of_notMem hemp]; omega
    have hℱ'_ne_emp : ∀ S ∈ ℱ', S.Nonempty := fun S hS ↦
      Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
    let Pcal : Finset (Finset (Finset ℕ)) :=
      ℱ'.powerset.filter fun 𝒟 ↦ (𝒟 : Set (Finset ℕ)).PairwiseDisjoint id
    have hPcal_ne : Pcal.Nonempty := ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, fun _ h ↦ (Finset.notMem_empty _ (Finset.mem_coe.mp h)).elim⟩⟩
    obtain ⟨𝒟, h𝒟_mem, h𝒟_max⟩ := Finset.exists_max_image Pcal Finset.card hPcal_ne
    have h𝒟_sub : 𝒟 ⊆ ℱ' := Finset.mem_powerset.mp (Finset.mem_filter.mp h𝒟_mem).1
    have h𝒟_disj : (𝒟 : Set (Finset ℕ)).PairwiseDisjoint id := (Finset.mem_filter.mp h𝒟_mem).2
    by_cases hp𝒟 : p ≤ 𝒟.card
    · refine ⟨𝒟, ∅, h𝒟_sub.trans hℱ'_sub, hp𝒟, fun S₁ hS₁ S₂ hS₂ hne ↦ ?_⟩
      exact Finset.disjoint_iff_inter_eq_empty.mp (h𝒟_disj hS₁ hS₂ hne)
    · let U : Finset ℕ := 𝒟.biUnion id
      have hU_card : U.card ≤ (p - 1) * (k + 1) := by
        have h1 : U.card ≤ ∑ D ∈ 𝒟, D.card := Finset.card_biUnion_le
        have h2 : ∑ D ∈ 𝒟, D.card ≤ ∑ _ ∈ 𝒟, (k + 1) :=
          Finset.sum_le_sum fun D hD ↦ hcard D (hℱ'_sub (h𝒟_sub hD))
        have h3 : ∑ _ ∈ 𝒟, (k + 1) = 𝒟.card * (k + 1) := by simp
        have h4 : 𝒟.card * (k + 1) ≤ (p - 1) * (k + 1) :=
          Nat.mul_le_mul_right (k + 1) (by omega)
        omega
      have hinter : ∀ S ∈ ℱ', ∃ x ∈ U, x ∈ S := fun S hS ↦ by
        by_contra hno
        push Not at hno
        have hS_not_𝒟 : S ∉ 𝒟 := fun hS𝒟 ↦ by
          obtain ⟨x, hxS⟩ := hℱ'_ne_emp S hS
          exact hno x (Finset.mem_biUnion.mpr ⟨S, hS𝒟, hxS⟩) hxS
        have hins_disj :
            ((insert S 𝒟 : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint id := by
          rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
          refine ⟨h𝒟_disj, fun D hD _ ↦ Finset.disjoint_left.mpr fun x hxS hxD ↦ ?_⟩
          exact hno x (Finset.mem_biUnion.mpr ⟨D, hD, hxD⟩) hxS
        have hins_mem : insert S 𝒟 ∈ Pcal := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hS, h𝒟_sub⟩), hins_disj⟩
        have hle := h𝒟_max (insert S 𝒟) hins_mem
        rw [Finset.card_insert_of_notMem hS_not_𝒟] at hle; omega
      have hex_x : ∃ x ∈ U, B' ≤ (ℱ'.filter (x ∈ ·)).card := by
        by_contra hlt
        push Not at hlt
        have hcov : ℱ' ⊆ U.biUnion fun x ↦ ℱ'.filter (x ∈ ·) := fun S hS ↦ by
          obtain ⟨x, hxU, hxS⟩ := hinter S hS
          exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hS, hxS⟩⟩
        have hc1 : ℱ'.card ≤ ∑ x ∈ U, (ℱ'.filter (x ∈ ·)).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        have hc2 : ∑ x ∈ U, (ℱ'.filter (x ∈ ·)).card ≤ ∑ _ ∈ U, (B' - 1) :=
          Finset.sum_le_sum fun x hxU ↦ by have := hlt x hxU; omega
        have hc3 : ∑ _ ∈ U, (B' - 1) = U.card * (B' - 1) := by simp
        have hc4 : U.card * (B' - 1) ≤ (p - 1) * (k + 1) * B' :=
          (Nat.mul_le_mul_right (B' - 1) hU_card).trans
            (Nat.mul_le_mul_left _ (Nat.sub_le B' 1))
        omega
      obtain ⟨x, _, hx_card⟩ := hex_x
      let ℱx : Finset (Finset ℕ) := ℱ'.filter (x ∈ ·)
      let 𝒢 : Finset (Finset ℕ) := ℱx.image (·.erase x)
      have hinj_erase : Set.InjOn (fun S : Finset ℕ ↦ S.erase x) (ℱx : Set (Finset ℕ)) :=
        fun S₁ hS₁ S₂ hS₂ heq ↦ by
          change S₁.erase x = S₂.erase x at heq
          have hx₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).2
          have hx₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).2
          rw [← Finset.insert_erase hx₁, heq, Finset.insert_erase hx₂]
      have h𝒢_card : B₀ ≤ 𝒢.card := by
        rw [Finset.card_image_of_injOn hinj_erase]; exact (le_max_left B₀ 1).trans hx_card
      have h𝒢_sz : ∀ T ∈ 𝒢, T.card ≤ k := by
        intro T hT
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
        have hSℱ := hℱ'_sub (Finset.mem_filter.mp hS).1
        have hxS := (Finset.mem_filter.mp hS).2
        have h1 := hcard S hSℱ
        have h2 := Finset.card_erase_of_mem hxS; omega
      obtain ⟨𝒮₀, C₀, h𝒮₀_sub, h𝒮₀_card, h𝒮₀_sf⟩ := hB₀ 𝒢 h𝒢_sz h𝒢_card
      have hx_notMem : ∀ T ∈ 𝒮₀, x ∉ T := fun T hT ↦ by
        obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp (h𝒮₀_sub hT)
        exact Finset.notMem_erase x S
      have hinj_ins : Set.InjOn (insert x) (𝒮₀ : Set (Finset ℕ)) :=
        fun T₁ hT₁ T₂ hT₂ heq ↦ by
          have h1 := Finset.erase_insert (hx_notMem T₁ (Finset.mem_coe.mp hT₁))
          have h2 := Finset.erase_insert (hx_notMem T₂ (Finset.mem_coe.mp hT₂))
          rw [← h1, heq, h2]
      refine ⟨𝒮₀.image (insert x), insert x C₀, fun S hS ↦ ?_, ?_, fun S₁ hS₁ S₂ hS₂ hne ↦ ?_⟩
      · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨S', hS', rfl⟩ := Finset.mem_image.mp (h𝒮₀_sub hT)
        rw [Finset.insert_erase (Finset.mem_filter.mp hS').2]
        exact hℱ'_sub (Finset.mem_filter.mp hS').1
      · rwa [Finset.card_image_of_injOn hinj_ins]
      · obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hS₁
        obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hS₂
        have hTne : T₁ ≠ T₂ := fun h ↦ hne (h ▸ rfl)
        rw [← Finset.insert_inter_distrib, h𝒮₀_sf T₁ hT₁ T₂ hT₂ hTne]

/-- Compactness helper: any continuous map from a compact subset of `E → A` to a discrete space `B`
depends only on a finite set of coordinates `U : Finset E`. -/
private theorem exists_finset_window_on_compact {E A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B]
    {K : Set (E → A)} (hK : IsCompact K) {ψ : K → B} (hψ : Continuous ψ) :
    ∃ U : Finset E, ∀ x₁ x₂ : K, (∀ e ∈ U, x₁.1 e = x₂.1 e) → ψ x₁ = ψ x₂ := by
  classical
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hloc : ∀ x : K, ∃ (Ux : Finset E) (ux : E → Set A),
      (∀ i ∈ Ux, IsOpen (ux i) ∧ x.1 i ∈ ux i) ∧
      ∀ y : K, y.1 ∈ (Ux : Set E).pi ux → ψ y = ψ x := fun x ↦ by
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp ((isOpen_discrete {ψ x}).preimage hψ)
    have hxV : x.1 ∈ V := by
      have : x ∈ Subtype.val ⁻¹' V := by rw [hV_eq]; exact mem_singleton (ψ x)
      exact this
    obtain ⟨Ux, ux, hux, hpi⟩ := isOpen_pi_iff.mp hV_open x.1 hxV
    refine ⟨Ux, ux, fun i hi ↦ hux i (Finset.mem_coe.mp hi), fun y hy ↦ mem_singleton_iff.mp ?_⟩
    have hyV : y ∈ Subtype.val ⁻¹' V := hpi hy
    rw [hV_eq] at hyV; exact hyV
  choose Ux ux hux_open hux_eq using hloc
  let O : K → Set K := fun x ↦ Subtype.val ⁻¹' ((Ux x : Set E).pi (ux x))
  have hO_open : ∀ x : K, IsOpen (O x) := fun x ↦
    (isOpen_set_pi (Ux x).finite_toSet fun i hi ↦ (hux_open x i hi).1).preimage
      continuous_subtype_val
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO_open fun x _ ↦
    mem_iUnion.mpr ⟨x, fun i hi ↦ (hux_open x i (Finset.mem_coe.mp hi)).2⟩
  refine ⟨t.biUnion Ux, fun x₁ x₂ heq ↦ ?_⟩
  obtain ⟨z, hzt, hx₁O⟩ := mem_iUnion₂.mp (ht (mem_univ x₁))
  refine (hux_eq z x₁ hx₁O).trans (hux_eq z x₂ fun i hi ↦ ?_).symm
  rw [← heq i (Finset.subset_biUnion_of_mem Ux hzt (Finset.mem_coe.mp hi))]; exact hx₁O i hi

/-- Any weakly mixing `ℤ^d`-subshift over a finite discrete alphabet having `zBarSubshift` as a
weak factor does not belong to `L^1`. -/
theorem not_inL1_of_isWeaklyMixing_of_weakFactor_zBar {d : ℕ} {α : Type}
    [TopologicalSpace α] [DiscreteTopology α] [Finite α] {X : Subshift α (Zd d)}
    (hwm : IsWeaklyMixing X) (hfac : IsSubshiftWeakFactor X zBarSubshift) :
    ¬ InL1 (X : Set (Zd d → α)) := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  rcases hfac with ⟨g, φ, hg_cont, hg_surj, hg_eq⟩
  have hzBar_inf : Infinite zBarSubshift := by
    refine Infinite.of_injective
      (fun m : ℕ ↦ (⟨zBarStep (m : ℤ), zBarStep_mem (m : ℤ)⟩ : zBarSubshift)) fun m₁ m₂ heq ↦ ?_
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := congrArg (fun z : zBarSubshift ↦ z.1 (vec1 (m₁ : ℤ))) heq
      change zBarStep (m₁ : ℤ) (vec1 (m₁ : ℤ)) = zBarStep (m₂ : ℤ) (vec1 (m₁ : ℤ)) at h1
      rw [zBarStep_apply, zBarStep_apply, vec1_apply, decide_eq_true (le_refl _),
        decide_eq_false (by omega)] at h1
      cases h1
    · have h1 := congrArg (fun z : zBarSubshift ↦ z.1 (vec1 (m₂ : ℤ))) heq
      change zBarStep (m₁ : ℤ) (vec1 (m₂ : ℤ)) = zBarStep (m₂ : ℤ) (vec1 (m₂ : ℤ)) at h1
      rw [zBarStep_apply, zBarStep_apply, vec1_apply, decide_eq_false (by omega),
        decide_eq_true (le_refl _)] at h1
      cases h1
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hX_inf : Infinite X := Infinite.of_surjective g hg_surj
      exact False.elim (_root_.not_finite ↥X)
    · exact hd_pos
  intro hL1
  rcases hL1 with ⟨hX_comp, Afam, hAt, hAd, hAf, hAne, rfam, ffam, hf_nar, hX_eq⟩
  have _ : CompactSpace X := isCompact_iff_compactSpace.mp hX_comp
  have _ : Nonempty X := by
    obtain ⟨x, _⟩ := hg_surj ⟨zBarStep 0, zBarStep_mem 0⟩; exact ⟨x⟩
  let Kfam : ℕ → Set X := fun n ↦ Subtype.val ⁻¹' Set.range (ffam n)
  have hK_closed : ∀ n : ℕ, IsClosed (Kfam n) := fun n ↦ by
    let _ := hAt n; let _ := hAd n; let _ := hAf n
    exact (isCompact_range (hf_nar n).1).isClosed.preimage continuous_subtype_val
  have hK_univ : (⋃ n : ℕ, Kfam n) = univ := by
    ext x; simp only [Kfam, mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp (hX_eq ▸ x.2 : x.1 ∈ ⋃ n : ℕ, Set.range (ffam n))
  obtain ⟨n₀, x₀, hx₀_int⟩ := nonempty_interior_of_iUnion_of_closed hK_closed hK_univ
  obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := Kfam n₀))
  have hx₀U₀ : x₀.1 ∈ U₀ := by
    have : x₀ ∈ Subtype.val ⁻¹' U₀ := by rw [hU₀_eq]; exact hx₀_int
    exact this
  obtain ⟨F₀, u₀, hu₀, hF₀_pi⟩ := isOpen_pi_iff.mp hU₀_open x₀.1 hx₀U₀
  let N₀ : ℕ := F₀.sup fun q ↦ zdDist q 0
  have hN₀_range : ∀ y : Zd d → α, y ∈ X →
      (∀ q ∈ cubeQ d N₀, y q = x₀.1 q) → y ∈ Set.range (ffam n₀) := by
    intro y hy hy_eq
    have hyF₀ : y ∈ (F₀ : Set (Zd d)).pi u₀ := fun q hq ↦ by
      have hqQ : q ∈ cubeQ d N₀ := mem_cubeQ_iff_zdDist_zero_le.mpr
        (Finset.le_sup (f := fun r ↦ zdDist r 0) (Finset.mem_coe.mp hq))
      rw [hy_eq q hqQ]; exact (hu₀ q (Finset.mem_coe.mp hq)).2
    have hy_int : (⟨y, hy⟩ : X) ∈ interior (Kfam n₀) := by
      rw [← hU₀_eq]; exact hF₀_pi hyF₀
    have hyK : (⟨y, hy⟩ : X) ∈ Kfam n₀ := interior_subset hy_int
    exact hyK
  obtain ⟨Ug, hUg⟩ := exists_finset_window_on_compact hX_comp
    (ψ := fun x : X ↦ (g x).1 0) ((continuous_apply 0).comp (continuous_subtype_val.comp hg_cont))
  let R : ℕ := Ug.sup fun u ↦ zdDist u 0
  have hg_loc : ∀ (k : ℤ) (x₁ x₂ : X),
      (∀ u ∈ cubeQ d R, x₁.1 (φ (vec1 k) + u) = x₂.1 (φ (vec1 k) + u)) →
        (g x₁).1 (vec1 k) = (g x₂).1 (vec1 k) := by
    intro k x₁ x₂ heq
    have hk₁ : (g x₁).1 (vec1 k) = (g (X.restrictShift (φ (vec1 k)) x₁)).1 0 := by
      simpa [Subshift.coe_restrictShift, shift_apply] using
        congrArg (fun z : zBarSubshift ↦ z.1 0) (hg_eq (vec1 k) x₁)
    have hk₂ : (g x₂).1 (vec1 k) = (g (X.restrictShift (φ (vec1 k)) x₂)).1 0 := by
      simpa [Subshift.coe_restrictShift, shift_apply] using
        congrArg (fun z : zBarSubshift ↦ z.1 0) (hg_eq (vec1 k) x₂)
    refine hk₁.trans ((hUg _ _ fun u hu ↦ heq u ?_).trans hk₂.symm)
    exact mem_cubeQ_iff_zdDist_zero_le.mpr (Finset.le_sup (f := fun v ↦ zdDist v 0) hu)
  let A : Type := Afam n₀
  let _ : TopologicalSpace A := hAt n₀
  let _ : DiscreteTopology A := hAd n₀
  let _ : Fintype A := hAf n₀
  have _ : Nonempty A := hAne n₀
  let r : ℕ := rfam n₀
  let f₀ : (ℕ → A) → (Zd d → α) := ffam n₀
  have hf₀ : IsRNarrow r f₀ := hf_nar n₀
  have hf₀_memX : ∀ w : ℕ → A, f₀ w ∈ X := fun w ↦ by
    change f₀ w ∈ (X : Set (Zd d → α)); rw [hX_eq]; exact mem_iUnion.mpr ⟨n₀, mem_range_self w⟩
  let K : ℕ := (cubeQ d R).card * r
  let cA : ℕ := Fintype.card A
  have hcA_pos : 1 ≤ cA := Fintype.card_pos
  have hcAK_pos : 1 ≤ cA ^ K := Nat.one_le_pow K cA hcA_pos
  let P : ℕ := 2 * (cA ^ K + 1)
  obtain ⟨B_sf, hB_sf⟩ := sunflower_lemma K P
  let B : ℕ := max B_sf 1
  let M : ℕ := cA ^ K * B
  let Rφ : ℕ := (Finset.Icc (0 : ℤ) (M : ℤ)).sup fun k ↦ zdDist (φ (vec1 k)) 0
  let N : ℕ := max N₀ (Rφ + R)
  have hQN_sub : ∀ (k : ℤ), 0 ≤ k → k ≤ (M : ℤ) → ∀ u ∈ cubeQ d R,
      φ (vec1 k) + u ∈ cubeQ d N := by
    intro k hk0 hkM u hu
    rw [mem_cubeQ_iff_zdDist_zero_le]
    have huR : zdDist u 0 ≤ R := mem_cubeQ_iff_zdDist_zero_le.mp hu
    have hkR : zdDist (φ (vec1 k)) 0 ≤ Rφ :=
      Finset.le_sup (f := fun j ↦ zdDist (φ (vec1 j)) 0) (Finset.mem_Icc.mpr ⟨hk0, hkM⟩)
    have hd1 : zdDist (φ (vec1 k) + u) (φ (vec1 k)) = zdDist u 0 := by
      simpa using zdDist_add_left (φ (vec1 k)) u 0
    have htr := zdDist_triangle (φ (vec1 k) + u) (φ (vec1 k)) 0
    have : Rφ + R ≤ N := le_max_right N₀ (Rφ + R)
    omega
  obtain ⟨p, hind⟩ := (isWeaklyMixing_iff_forall_cubeQ_independent hd).mp hwm N
  let h : (ℕ → A) → (Zd 1 → Bool) := fun w ↦ (g ⟨shift p (f₀ w), X.mapsTo p (hf₀_memX w)⟩).1
  have hh_mem : ∀ w : ℕ → A, h w ∈ zBarSubshift := fun w ↦
    (g ⟨shift p (f₀ w), X.mapsTo p (hf₀_memX w)⟩).2
  let S : ℕ → Finset ℕ := fun k ↦
    (cubeQ d R).biUnion fun u ↦ ((hf₀.2 (p + (φ (vec1 (k : ℤ)) + u))).1).toFinset
  have hS_card : ∀ k : ℕ, (S k).card ≤ K := fun k ↦ by
    have h1 : (S k).card ≤
        ∑ u ∈ cubeQ d R, (((hf₀.2 (p + (φ (vec1 (k : ℤ)) + u))).1).toFinset).card :=
      Finset.card_biUnion_le
    have h2 : ∑ u ∈ cubeQ d R, (((hf₀.2 (p + (φ (vec1 (k : ℤ)) + u))).1).toFinset).card ≤
        ∑ _ ∈ cubeQ d R, r := Finset.sum_le_sum fun u _ ↦ by
      have hnc : ((((hf₀.2 (p + (φ (vec1 (k : ℤ)) + u))).1).toFinset : Finset ℕ) : Set ℕ).ncard =
          (minRegion f₀ (p + (φ (vec1 (k : ℤ)) + u))).ncard :=
        congrArg Set.ncard (Set.Finite.coe_toFinset _)
      rw [ncard_coe_finset] at hnc
      have hr_le := (hf₀.2 (p + (φ (vec1 (k : ℤ)) + u))).2
      omega
    exact h1.trans (h2.trans (by simp [K]))
  have hS_det : ∀ (k : ℕ) (w₁ w₂ : ℕ → A),
      (∀ i ∈ S k, w₁ i = w₂ i) → h w₁ (vec1 (k : ℤ)) = h w₂ (vec1 (k : ℤ)) := by
    intro k w₁ w₂ hw
    refine hg_loc (k : ℤ) ⟨shift p (f₀ w₁), X.mapsTo p (hf₀_memX w₁)⟩
      ⟨shift p (f₀ w₂), X.mapsTo p (hf₀_memX w₂)⟩ fun u hu ↦ ?_
    change f₀ w₁ (p + (φ (vec1 (k : ℤ)) + u)) = f₀ w₂ (p + (φ (vec1 (k : ℤ)) + u))
    refine determinesAt_minRegion hf₀.1 (p + (φ (vec1 (k : ℤ)) + u)) w₁ w₂ fun i hi ↦ hw i ?_
    exact Finset.mem_biUnion.mpr ⟨u, hu, ((hf₀.2 _).1).mem_toFinset.mpr hi⟩
  have hex_wm : ∀ m : ℕ, m ≤ M →
      ∃ wm : ℕ → A, ∀ k : ℕ, k ≤ M → h wm (vec1 (k : ℤ)) = decide ((m : ℤ) ≤ (k : ℤ)) := by
    intro m hm
    obtain ⟨xm, hxm⟩ := hg_surj ⟨zBarStep (m : ℤ), zBarStep_mem (m : ℤ)⟩
    obtain ⟨ym, hymX, hym₁, hym₂⟩ := hind.2
      (fun q ↦ x₀.1 q.1) (fun q ↦ shift (-p) xm.1 q.1)
      ⟨x₀.1, x₀.2, fun _ ↦ rfl⟩ ⟨shift (-p) xm.1, X.mapsTo (-p) xm.2, fun _ ↦ rfl⟩
    have hym_range : ym ∈ Set.range f₀ := hN₀_range ym hymX fun q hq ↦ by
      have hqN : q ∈ cubeQ d N := mem_cubeQ_iff_zdDist_zero_le.mpr
        ((mem_cubeQ_iff_zdDist_zero_le.mp hq).trans (le_max_left N₀ (Rφ + R)))
      exact hym₁ ⟨q, hqN⟩
    obtain ⟨wm, hwm_eq⟩ := hym_range
    refine ⟨wm, fun k hk ↦ ?_⟩
    have hg_eq_xm : h wm (vec1 (k : ℤ)) = (g xm).1 (vec1 (k : ℤ)) := by
      refine hg_loc (k : ℤ) ⟨shift p (f₀ wm), X.mapsTo p (hf₀_memX wm)⟩ xm fun u hu ↦ ?_
      change f₀ wm (p + (φ (vec1 (k : ℤ)) + u)) = xm.1 (φ (vec1 (k : ℤ)) + u)
      rw [hwm_eq]
      have hmem : p + (φ (vec1 (k : ℤ)) + u) ∈ shiftSet p (cubeQ d N : Set (Zd d)) := by
        rw [mem_shiftSet_iff, add_sub_cancel_left]
        exact Finset.mem_coe.mpr (hQN_sub (k : ℤ) (by omega) (by omega) u hu)
      have hv := hym₂ ⟨p + (φ (vec1 (k : ℤ)) + u), hmem⟩
      simpa [shift_apply] using hv
    rw [hg_eq_xm, hxm]; rfl
  let wm : ℕ → (ℕ → A) := fun m ↦
    if hm : m ≤ M then Classical.choose (hex_wm m hm) else fun _ ↦ Classical.arbitrary A
  have hwm_spec : ∀ m k : ℕ, m ≤ M → k ≤ M →
      h (wm m) (vec1 (k : ℤ)) = decide ((m : ℤ) ≤ (k : ℤ)) := by
    intro m k hm hk
    dsimp only [wm]; split_ifs
    exact Classical.choose_spec (hex_wm m hm) k hk
  let ℱ : Finset (Finset ℕ) := (Finset.range M).image S
  have hfiber_le : ∀ T ∈ ℱ, ((Finset.range M).filter fun k ↦ S k = T).card ≤ cA ^ K := by
    intro T hT
    obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hT
    let FT : Finset ℕ := (Finset.range M).filter fun k ↦ S k = S k₀
    have hpow_le : cA ^ (S k₀).card ≤ cA ^ K := Nat.pow_le_pow_right hcA_pos (hS_card k₀)
    by_contra hgt
    have hcard_lt : Fintype.card (↥(S k₀) → A) < Fintype.card FT := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe]
      dsimp only [cA, FT] at hgt hpow_le ⊢; omega
    obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun (x : FT) (i : S k₀) ↦ wm x.1 i.1) hcard_lt
    have ha_mem := Finset.mem_filter.mp a.2
    have hb_mem := Finset.mem_filter.mp b.2
    have haM : a.1 ≤ M := by have := Finset.mem_range.mp ha_mem.1; omega
    have hbM : b.1 ≤ M := by have := Finset.mem_range.mp hb_mem.1; omega
    have hab_val_ne : a.1 ≠ b.1 := fun heq ↦ hab_ne (Subtype.ext heq)
    rcases Nat.lt_or_gt_of_ne hab_val_ne with hlt | hlt
    · have hdet_ab : h (wm a.1) (vec1 (a.1 : ℤ)) = h (wm b.1) (vec1 (a.1 : ℤ)) := by
        refine hS_det a.1 (wm a.1) (wm b.1) fun i hi ↦ ?_
        rw [ha_mem.2] at hi
        exact congrFun hab_eq ⟨i, hi⟩
      rw [hwm_spec a.1 a.1 haM haM, hwm_spec b.1 a.1 hbM haM,
        decide_eq_true (le_refl _), decide_eq_false (by omega)] at hdet_ab
      cases hdet_ab
    · have hdet_ba : h (wm b.1) (vec1 (b.1 : ℤ)) = h (wm a.1) (vec1 (b.1 : ℤ)) := by
        refine hS_det b.1 (wm b.1) (wm a.1) fun i hi ↦ ?_
        rw [hb_mem.2] at hi
        exact (congrFun hab_eq ⟨i, hi⟩).symm
      rw [hwm_spec b.1 b.1 hbM hbM, hwm_spec a.1 b.1 haM hbM,
        decide_eq_true (le_refl _), decide_eq_false (by omega)] at hdet_ba
      cases hdet_ba
  have hB_le : B_sf ≤ ℱ.card := by
    have hcov : Finset.range M = ℱ.biUnion fun T ↦ (Finset.range M).filter fun k ↦ S k = T := by
      ext k; simp only [Finset.mem_biUnion, Finset.mem_filter, ℱ, Finset.mem_image]
      exact ⟨fun hk ↦ ⟨S k, ⟨k, hk, rfl⟩, hk, rfl⟩, fun ⟨_, _, hk, _⟩ ↦ hk⟩
    have hc1 : M ≤ ∑ T ∈ ℱ, ((Finset.range M).filter fun k ↦ S k = T).card := by
      have := Finset.card_biUnion_le (s := ℱ) (t := fun T ↦ (Finset.range M).filter fun k ↦ S k = T)
      rwa [← hcov, Finset.card_range] at this
    have hc2 : ∑ T ∈ ℱ, ((Finset.range M).filter fun k ↦ S k = T).card ≤ ℱ.card * cA ^ K :=
      (Finset.sum_le_sum hfiber_le).trans (by simp)
    have hmul : cA ^ K * B ≤ cA ^ K * ℱ.card := by
      have hMle : M ≤ ℱ.card * cA ^ K := hc1.trans hc2
      dsimp only [M] at hMle
      exact Nat.mul_comm ℱ.card (cA ^ K) ▸ hMle
    exact (le_max_left B_sf 1).trans (Nat.le_of_mul_le_mul_left hmul hcAK_pos)
  have hℱ_sz : ∀ T ∈ ℱ, T.card ≤ K := by
    intro T hT; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hT; exact hS_card k
  obtain ⟨𝒮, C, h𝒮_sub, h𝒮_card, h𝒮_sf⟩ := hB_sf ℱ hℱ_sz hB_le
  have hC_card : C.card ≤ K := by
    have h2 : 1 < 𝒮.card := by dsimp only [P] at h𝒮_card; omega
    obtain ⟨T₁, hT₁, T₂, hT₂, hne⟩ := Finset.one_lt_card.mp h2
    rw [← h𝒮_sf T₁ hT₁ T₂ hT₂ hne]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (hℱ_sz T₁ (h𝒮_sub hT₁))
  have hex_idx : ∀ T : 𝒮, ∃ k ∈ Finset.range M, S k = T.1 := fun T ↦
    Finset.mem_image.mp (h𝒮_sub T.2)
  choose idx hidx_mem hidx_eq using hex_idx
  let J : Finset ℕ := Finset.univ.image idx
  have hidx_inj : Function.Injective idx := fun T₁ T₂ heq ↦ Subtype.ext <| by
    rw [← hidx_eq T₁, heq, hidx_eq T₂]
  have hJ_card : P ≤ J.card := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_coe]
    exact h𝒮_card
  have hJ_sub : J ⊆ Finset.range M := fun k hk ↦ by
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hk; exact hidx_mem T
  have hJ_sf : ∀ k₁ ∈ J, ∀ k₂ ∈ J, k₁ ≠ k₂ → S k₁ ∩ S k₂ = C := by
    intro k₁ hk₁ k₂ hk₂ hne
    obtain ⟨T₁, _, rfl⟩ := Finset.mem_image.mp hk₁
    obtain ⟨T₂, _, rfl⟩ := Finset.mem_image.mp hk₂
    rw [hidx_eq T₁, hidx_eq T₂]
    exact h𝒮_sf T₁.1 T₁.2 T₂.1 T₂.2 fun h ↦ hne (congrArg idx (Subtype.ext h))
  let kSeq : Fin P ↪o ℕ := J.orderEmbOfCardLe hJ_card
  have hkSeq_mem : ∀ t : Fin P, kSeq t ∈ J := fun t ↦ Finset.orderEmbOfCardLe_mem J hJ_card t
  have hC_pigeon : Fintype.card (↥C → A) < Fintype.card (Fin (cA ^ K + 1)) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hpow : cA ^ C.card ≤ cA ^ K := Nat.pow_le_pow_right hcA_pos hC_card
    dsimp only [cA] at hpow ⊢; omega
  let evenIdx : Fin (cA ^ K + 1) → Fin P := fun j ↦ ⟨2 * j.1, by dsimp only [P]; omega⟩
  obtain ⟨ja, jb, hjab_ne, hjab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (j : Fin (cA ^ K + 1)) (c : C) ↦ wm (kSeq (evenIdx j)) c.1) hC_pigeon
  obtain ⟨u, v, huv_lt, huv_eq⟩ :
      ∃ u v : Fin (cA ^ K + 1), u < v ∧
        ∀ i ∈ C, wm (kSeq (evenIdx u)) i = wm (kSeq (evenIdx v)) i := by
    rcases lt_or_gt_of_ne hjab_ne with hlt | hlt
    · exact ⟨ja, jb, hlt, fun i hi ↦ congrFun hjab_eq ⟨i, hi⟩⟩
    · exact ⟨jb, ja, hlt, fun i hi ↦ (congrFun hjab_eq ⟨i, hi⟩).symm⟩
  let t₀ : Fin P := evenIdx u
  let t₁ : Fin P := ⟨2 * u.1 + 1, by dsimp only [P]; omega⟩
  let t₂ : Fin P := evenIdx v
  have ht₀₁ : t₀ < t₁ := by change 2 * u.1 < 2 * u.1 + 1; omega
  have ht₁₂ : t₁ < t₂ := by
    have : u.1 < v.1 := huv_lt
    change 2 * u.1 + 1 < 2 * v.1; omega
  let k₀ : ℕ := kSeq t₀
  let k₁ : ℕ := kSeq t₁
  let k₂ : ℕ := kSeq t₂
  have hk₀₁ : k₀ < k₁ := kSeq.strictMono ht₀₁
  have hk₁₂ : k₁ < k₂ := kSeq.strictMono ht₁₂
  have hk₀M : k₀ ≤ M := by have := Finset.mem_range.mp (hJ_sub (hkSeq_mem t₀)); omega
  have hk₁M : k₁ ≤ M := by have := Finset.mem_range.mp (hJ_sub (hkSeq_mem t₁)); omega
  have hk₂M : k₂ ≤ M := by have := Finset.mem_range.mp (hJ_sub (hkSeq_mem t₂)); omega
  let wStar : ℕ → A := fun i ↦ if i ∈ S k₀ then wm k₀ i else wm k₂ i
  have hwStar_k₀ : h wStar (vec1 (k₀ : ℤ)) = true := by
    have heq : h wStar (vec1 (k₀ : ℤ)) = h (wm k₀) (vec1 (k₀ : ℤ)) :=
      hS_det k₀ wStar (wm k₀) fun i hi ↦ by simp [wStar, hi]
    rw [heq, hwm_spec k₀ k₀ hk₀M hk₀M, decide_eq_true (le_refl _)]
  have hwStar_k₁ : h wStar (vec1 (k₁ : ℤ)) = false := by
    have heq : h wStar (vec1 (k₁ : ℤ)) = h (wm k₂) (vec1 (k₁ : ℤ)) := by
      refine hS_det k₁ wStar (wm k₂) fun i hi ↦ ?_
      dsimp only [wStar]
      by_cases hi₀ : i ∈ S k₀
      · rw [ite_eq_left hi₀]
        have hiC : i ∈ C := by
          rw [← hJ_sf k₀ (hkSeq_mem t₀) k₁ (hkSeq_mem t₁) (by omega)]
          exact Finset.mem_inter.mpr ⟨hi₀, hi⟩
        exact huv_eq i hiC
      · rw [ite_eq_right hi₀]
    rw [heq, hwm_spec k₂ k₁ hk₂M hk₁M, decide_eq_false (by omega)]
  have hmono := mem_zBarSubshift_mono (hh_mem wStar) (by omega : (k₀ : ℤ) ≤ (k₁ : ℤ)) hwStar_k₀
  rw [hwStar_k₁] at hmono; cases hmono

end Papers.arxiv_2411_08939
