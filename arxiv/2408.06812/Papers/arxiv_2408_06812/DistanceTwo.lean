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

public import Mathlib.Data.Finset.SymmDiff
public import Papers.arxiv_2408_06812.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2408_06812.Covering

/-!
# Distance-2 Difference Pattern Theorems

Formalization of the distance-2 difference pattern theorems and their consequences from Thomas
Karam's *Three Applications of Coverings to Difference Patterns* (`arXiv:2408.06812`), proved
under standard Lean axioms from the covering theorem in `Covering.lean`:

* Theorem 1.9 (`distance_two_theorem`, `distance_two_theorem_disjoint`,
  `distance_two_theorem_nested`): common-interval, disjoint-interval (diagonal-block), and nested
  distance-2 difference patterns for dense families of subsets of `[n]^{d₁} ⊔ ⋯ ⊔ [n]^{dₛ}`.
* Theorem 1.10 (`corollary_distance_two_general`, `corollary_distance_two_disjoint`,
  `corollary_distance_two_nested`): polynomial-power specializations of the distance-2 theorem,
  with block size chosen depending on `(m, δ)` so `|ℱ| ≥ 4 δ⁻¹`.
* Simultaneous Sperner remark (`polynomialDifferenceConjectureAt_const_one`): the degree-1 case
  `d₁ = ⋯ = dₛ = 1` of the polynomial difference conjecture.
-/

public section

namespace Papers.arxiv_2408_06812

open Combinatorics

/-! ### Private auxiliary lemmas -/

private lemma multiDegPower_disjoint {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (hd : ∀ i, 1 ≤ d i) {S T : Finset (Fin n)} (hST : Disjoint S T) :
    Disjoint (multiDegPower (d := d) S) (multiDegPower (d := d) T) := by
  refine Finset.disjoint_left.mpr fun ⟨i, u⟩ huS huT ↦ ?_
  have k₀ : Fin (d i) := ⟨0, hd i⟩
  exact Finset.disjoint_left.mp hST ((mem_multiDegPower.mp huS) k₀) ((mem_multiDegPower.mp huT) k₀)

private lemma multiDegPower_subset_iff {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) {S T : Finset (Fin n)} :
    multiDegPower (d := d) S ⊆ multiDegPower (d := d) T ↔ S ⊆ T := by
  constructor
  · intro hSub x hxS
    let i₀ : Fin s := ⟨0, hs⟩
    let p : MultiDegTuple s d n := ⟨i₀, fun _ ↦ x⟩
    have hpS : p ∈ multiDegPower (d := d) S := mem_multiDegPower.mpr fun _ ↦ hxS
    exact (mem_multiDegPower.mp (hSub hpS)) ⟨0, hd i₀⟩
  · exact multiDegPower_mono

private lemma multiDegPower_injective {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) :
    Function.Injective (multiDegPower (s := s) (d := d) (n := n)) := by
  intro S T hEq
  exact Finset.Subset.antisymm
    ((multiDegPower_subset_iff hs hd).mp hEq.subset)
    ((multiDegPower_subset_iff hs hd).mp hEq.symm.subset)

private lemma reindTuple_trans {s : ℕ} {d : Fin s → ℕ} {m k n : ℕ}
    (e₁ : Fin m ↪ Fin k) (e₂ : Fin k ↪ Fin n) :
    reindTuple (d := d) (e₁.trans e₂) =
      (reindTuple (d := d) e₁).trans (reindTuple (d := d) e₂) := by
  refine Function.Embedding.ext fun p ↦ ?_
  simp only [Function.Embedding.trans_apply, reindTuple_apply]

private lemma windowImage_trans {s : ℕ} {d : Fin s → ℕ} {m k n : ℕ}
    (e₁ : Fin m ↪ Fin k) (e₂ : Fin k ↪ Fin n) (F : Finset (MultiDegTuple s d m)) :
    windowImage e₂ (windowImage e₁ F) = windowImage (e₁.trans e₂) F := by
  rw [windowImage_def, windowImage_def, windowImage_def, Finset.map_map, reindTuple_trans]

private lemma intervalEmb_trans {m k n a l : ℕ}
    (ha : a + m ≤ k) (hl : l + k ≤ n) :
    (intervalEmb a ha).trans (intervalEmb l hl) = intervalEmb (l + a) (by omega) := by
  ext j
  simp only [Function.Embedding.trans_apply, intervalEmb_apply]
  omega

private lemma disjoint_intervalFinset_mul {m n l t₁ t₂ : ℕ}
    (h₁ : l + t₁ * m + m ≤ n) (h₂ : l + t₂ * m + m ≤ n) (hne : t₁ ≠ t₂) :
    Disjoint (intervalFinset (l + t₁ * m) h₁) (intervalFinset (l + t₂ * m) h₂) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [mem_intervalFinset_iff] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (t₁ + 1) * m ≤ t₂ * m := Nat.mul_le_mul_right m hlt
    nlinarith
  · have hle : (t₂ + 1) * m ≤ t₁ * m := Nat.mul_le_mul_right m hgt
    nlinarith

private lemma symmDiff_of_sdiff_disjoint {α : Type*} [DecidableEq α]
    {A B U F₁ F₂ : Finset α}
    (hUA : U ⊆ A) (hUB : U ⊆ B) (hAU : A \ U = F₁) (hBU : B \ U = F₂)
    (hdisj : Disjoint F₁ F₂) :
    symmDiff A B = F₁ ∪ F₂ := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_union]
  by_cases hxU : x ∈ U
  · have hxA : x ∈ A := hUA hxU
    have hxB : x ∈ B := hUB hxU
    have hxF₁ : x ∉ F₁ := by rw [← hAU, Finset.mem_sdiff]; exact fun h ↦ h.2 hxU
    have hxF₂ : x ∉ F₂ := by rw [← hBU, Finset.mem_sdiff]; exact fun h ↦ h.2 hxU
    simp [hxA, hxB, hxF₁, hxF₂]
  · have hA : x ∈ F₁ ↔ x ∈ A := by rw [← hAU, Finset.mem_sdiff]; simp [hxU]
    have hB : x ∈ F₂ ↔ x ∈ B := by rw [← hBU, Finset.mem_sdiff]; simp [hxU]
    constructor
    · rintro (⟨hxA, _⟩ | ⟨hxB, _⟩)
      · exact Or.inl (hA.mpr hxA)
      · exact Or.inr (hB.mpr hxB)
    · rintro (hxF₁ | hxF₂)
      · exact Or.inl ⟨hA.mp hxF₁, fun hxB ↦ Finset.disjoint_left.mp hdisj hxF₁ (hB.mpr hxB)⟩
      · exact Or.inr ⟨hB.mp hxF₂, fun hxA ↦ Finset.disjoint_right.mp hdisj hxF₂ (hA.mpr hxA)⟩

private lemma symmDiff_of_sdiff_subset {α : Type*} [DecidableEq α]
    {A B U F₁ F₂ : Finset α}
    (hUA : U ⊆ A) (hUB : U ⊆ B) (hAU : A \ U = F₁) (hBU : B \ U = F₂)
    (hsub : F₂ ⊆ F₁) :
    symmDiff A B = F₁ \ F₂ := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
  by_cases hxU : x ∈ U
  · have hxA : x ∈ A := hUA hxU
    have hxB : x ∈ B := hUB hxU
    have hxF₁ : x ∉ F₁ := by rw [← hAU, Finset.mem_sdiff]; exact fun h ↦ h.2 hxU
    simp [hxA, hxB, hxF₁]
  · have hA : x ∈ F₁ ↔ x ∈ A := by rw [← hAU, Finset.mem_sdiff]; simp [hxU]
    have hB : x ∈ F₂ ↔ x ∈ B := by rw [← hBU, Finset.mem_sdiff]; simp [hxU]
    constructor
    · rintro (⟨hxA, hxB⟩ | ⟨hxB, hxA⟩)
      · exact ⟨hA.mpr hxA, fun hxF₂ ↦ hxB (hB.mp hxF₂)⟩
      · exact absurd (hA.mp (hsub (hB.mpr hxB))) hxA
    · rintro ⟨hxF₁, hxF₂⟩
      exact Or.inl ⟨hA.mp hxF₁, fun hxB ↦ hxF₂ (hB.mpr hxB)⟩

private lemma le_choose_add_pred {m K : ℕ} (hm : 1 ≤ m) :
    K ≤ (m - 1 + K).choose m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  induction K with
  | zero => exact Nat.zero_le _
  | succ K ih =>
    have hstep : (m' + (K + 1)).choose (m' + 1) =
        (m' + K).choose m' + (m' + K).choose (m' + 1) := by
      rw [← Nat.add_assoc, Nat.choose_succ_succ]
    have hpos : 1 ≤ (m' + K).choose m' := Nat.choose_pos (Nat.le_add_right m' K)
    omega

/-! ### Distance-2 theorem -/

/-- Distance-2 theorem (common-interval part): for any sufficiently large `n` depending only on
`s`, `d`, `m`, and `δ > 0`, any family `ℱ` of subsets of `[m]^{d₁} ⊔ ⋯ ⊔ [m]^{dₛ}` with
`|ℱ| ≥ 4 δ⁻¹`, and any `δ`-dense family `𝒜`, there exist distinct `A, B ∈ 𝒜`, a common subset
`U ⊆ A ∩ B`, and a length-`m` interval `I` such that `A \ U, B \ U ∈ ℱ_I`. -/
theorem distance_two_theorem {s : ℕ} {d : Fin s → ℕ} {m : ℕ} {δ : ℝ}
    (hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) (hm : 1 ≤ m) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ ℱ : Finset (Finset (MultiDegTuple s d m)), 4 * δ⁻¹ ≤ (ℱ.card : ℝ) →
        ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
          δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧
            ∃ (U : Finset (MultiDegTuple s d n)) (l : ℕ) (hl : l + m ≤ n),
              U ⊆ A ∧ U ⊆ B ∧
              A \ U ∈ windowFamily (intervalEmb l hl) ℱ ∧
              B \ U ∈ windowFamily (intervalEmb l hl) ℱ := by
  obtain ⟨N, hN⟩ := first_two_results_two_elements (s := s) (d := d) (m := m) hs hd hm hδ
  refine ⟨N, fun n hn ℱ hℱ 𝒜 h𝒜 ↦ ?_⟩
  rcases hN n hn ℱ hℱ 𝒜 h𝒜 with ⟨l, hl, U, hU, hcard⟩
  have h1lt : 1 < (𝒜 ∩ coveringCollection (intervalEmb l hl) ℱ U).card := by omega
  rcases Finset.one_lt_card.mp h1lt with ⟨A, hA, B, hB, hAB⟩
  rw [Finset.mem_inter] at hA hB
  have hU' : Disjoint U (multiDegPower (Finset.univ.map (intervalEmb l hl))) := by
    simpa [intervalFinset_def] using hU
  have hImg := coveringCollection_eq_image (intervalEmb l hl) ℱ hU'
  rw [hImg, Finset.mem_image] at hA hB
  rcases hA.2 with ⟨F₁, hF₁, rfl⟩
  rcases hB.2 with ⟨F₂, hF₂, rfl⟩
  have hdisj₁ : Disjoint U (windowImage (intervalEmb l hl) F₁) :=
    hU'.mono_right (windowImage_subset_multiDegPower _ F₁)
  have hdisj₂ : Disjoint U (windowImage (intervalEmb l hl) F₂) :=
    hU'.mono_right (windowImage_subset_multiDegPower _ F₂)
  refine ⟨U ∪ windowImage (intervalEmb l hl) F₁, hA.1,
    U ∪ windowImage (intervalEmb l hl) F₂, hB.1, hAB, U, l, hl,
    Finset.subset_union_left, Finset.subset_union_left, ?_, ?_⟩
  · rw [Finset.union_sdiff_cancel_left hdisj₁, mem_windowFamily]
    exact ⟨F₁, hF₁, rfl⟩
  · rw [Finset.union_sdiff_cancel_left hdisj₂, mem_windowFamily]
    exact ⟨F₂, hF₂, rfl⟩

/-- Distance-2 theorem (disjoint-interval part): under the same hypotheses, one may require
`A \ U = F₁ ∈ ℱ_{I₁}` and `B \ U = F₂ ∈ ℱ_{I₂}` for disjoint length-`m` intervals `I₁, I₂`,
giving `A Δ B = F₁ ∪ F₂`. -/
theorem distance_two_theorem_disjoint {s : ℕ} {d : Fin s → ℕ} {m : ℕ} {δ : ℝ}
    (hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) (hm : 1 ≤ m) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ ℱ : Finset (Finset (MultiDegTuple s d m)), 4 * δ⁻¹ ≤ (ℱ.card : ℝ) →
        ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
          δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧
            ∃ (U : Finset (MultiDegTuple s d n))
              (l₁ : ℕ) (hl₁ : l₁ + m ≤ n) (l₂ : ℕ) (hl₂ : l₂ + m ≤ n)
              (F₁ F₂ : Finset (MultiDegTuple s d n)),
              Disjoint (intervalFinset l₁ hl₁) (intervalFinset l₂ hl₂) ∧
              F₁ ∈ windowFamily (intervalEmb l₁ hl₁) ℱ ∧
              F₂ ∈ windowFamily (intervalEmb l₂ hl₂) ℱ ∧
              U ⊆ A ∧ U ⊆ B ∧ A \ U = F₁ ∧ B \ U = F₂ ∧
              symmDiff A B = F₁ ∪ F₂ := by
  classical
  let Kmax : ℕ := Fintype.card (Finset (MultiDegTuple s d m))
  let N₁ : ℕ → ℕ := fun k ↦
    if hk : 1 ≤ k then
      Classical.choose
        (distance_two_theorem (s := s) (d := d) (m := m * k) hs hd (Nat.mul_pos hm hk) hδ)
    else 0
  refine ⟨(Finset.Icc 1 Kmax).sup N₁, fun n hn ℱ hℱ 𝒜 h𝒜 ↦ ?_⟩
  let k : ℕ := ℱ.card
  have hk_pos : 1 ≤ k := by
    have hpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hℱ
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  have hk_le : k ≤ Kmax := by
    simpa [k, Kmax, Finset.card_univ] using Finset.card_le_univ ℱ
  have hn_k : N₁ k ≤ n := le_trans (Finset.le_sup (Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩)) hn
  have hspec := Classical.choose_spec
    (distance_two_theorem (s := s) (d := d) (m := m * k) hs hd (Nat.mul_pos hm hk_pos) hδ)
  have hn_k' : Classical.choose
      (distance_two_theorem (s := s) (d := d) (m := m * k) hs hd (Nat.mul_pos hm hk_pos) hδ) ≤
      n := by
    simpa [N₁, hk_pos] using hn_k
  let eF : Fin k ≃ ℱ := ℱ.equivFin.symm
  have hblk : ∀ t : Fin k, t.1 * m + m ≤ m * k := fun t ↦ by
    have hle : (t.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m t.2
    nlinarith
  let blkEmb : Fin k → (Fin m ↪ Fin (m * k)) := fun t ↦ intervalEmb (t.1 * m) (hblk t)
  let diagMap : Fin k → Finset (MultiDegTuple s d (m * k)) :=
    fun t ↦ windowImage (blkEmb t) (eF t).1
  have hdiag_inj : Function.Injective diagMap := by
    intro t₁ t₂ hEq
    by_contra hne
    have hval_ne : t₁.1 ≠ t₂.1 := fun hv ↦ hne (Fin.ext hv)
    have hdisjI : Disjoint (intervalFinset (t₁.1 * m) (hblk t₁))
        (intervalFinset (t₂.1 * m) (hblk t₂)) := by
      simpa using disjoint_intervalFinset_mul (l := 0) (by simpa using hblk t₁)
        (by simpa using hblk t₂) hval_ne
    have hdisjP := multiDegPower_disjoint (d := d) hd hdisjI
    have hsub₁ : diagMap t₁ ⊆ multiDegPower (intervalFinset (t₁.1 * m) (hblk t₁)) := by
      simpa [intervalFinset_def, blkEmb] using
        windowImage_subset_multiDegPower (blkEmb t₁) (eF t₁).1
    have hsub₂ : diagMap t₂ ⊆ multiDegPower (intervalFinset (t₂.1 * m) (hblk t₂)) := by
      simpa [intervalFinset_def, blkEmb] using
        windowImage_subset_multiDegPower (blkEmb t₂) (eF t₂).1
    have hdisjD : Disjoint (diagMap t₁) (diagMap t₂) := hdisjP.mono hsub₁ hsub₂
    rw [hEq] at hdisjD
    have hemp₂ : diagMap t₂ = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ Finset.disjoint_left.mp hdisjD hx hx
    have hemp₁ : diagMap t₁ = ∅ := hEq.trans hemp₂
    have hF₁_emp : (eF t₁).1 = ∅ := by
      simpa [diagMap, windowImage_def, Finset.map_eq_empty] using hemp₁
    have hF₂_emp : (eF t₂).1 = ∅ := by
      simpa [diagMap, windowImage_def, Finset.map_eq_empty] using hemp₂
    exact hne (eF.injective (Subtype.ext (hF₁_emp.trans hF₂_emp.symm)))
  let ℱ' : Finset (Finset (MultiDegTuple s d (m * k))) := Finset.univ.image diagMap
  have hℱ'_card : 4 * δ⁻¹ ≤ (ℱ'.card : ℝ) := by
    have hcard : ℱ'.card = ℱ.card := by
      rw [Finset.card_image_of_injective _ hdiag_inj, Finset.card_univ, Fintype.card_fin]
    simpa [hcard] using hℱ
  rcases hspec n hn_k' ℱ' hℱ'_card 𝒜 h𝒜 with ⟨A, hA, B, hB, hAB, U, l, hl, hUA, hUB, hAU, hBU⟩
  rw [mem_windowFamily] at hAU hBU
  rcases hAU with ⟨G₁, hG₁, hG₁_eq⟩
  rcases hBU with ⟨G₂, hG₂, hG₂_eq⟩
  rcases Finset.mem_image.mp hG₁ with ⟨t₁, _, rfl⟩
  rcases Finset.mem_image.mp hG₂ with ⟨t₂, _, rfl⟩
  have ht_ne : t₁ ≠ t₂ := by
    intro hEq
    subst hEq
    have hsdiff : A \ U = B \ U := hG₁_eq.symm.trans hG₂_eq
    have hAB_eq : A = B := by
      rw [← Finset.union_sdiff_of_subset hUA, hsdiff, Finset.union_sdiff_of_subset hUB]
    exact hAB hAB_eq
  have hl₁ : l + t₁.1 * m + m ≤ n := by have := hblk t₁; omega
  have hl₂ : l + t₂.1 * m + m ≤ n := by have := hblk t₂; omega
  have hF₁_eq : A \ U = windowImage (intervalEmb (l + t₁.1 * m) hl₁) (eF t₁).1 := by
    rw [← hG₁_eq]
    dsimp only [diagMap, blkEmb]
    rw [windowImage_trans, intervalEmb_trans]
  have hF₂_eq : B \ U = windowImage (intervalEmb (l + t₂.1 * m) hl₂) (eF t₂).1 := by
    rw [← hG₂_eq]
    dsimp only [diagMap, blkEmb]
    rw [windowImage_trans, intervalEmb_trans]
  have hdisjI : Disjoint (intervalFinset (l + t₁.1 * m) hl₁)
      (intervalFinset (l + t₂.1 * m) hl₂) :=
    disjoint_intervalFinset_mul hl₁ hl₂ (fun hv ↦ ht_ne (Fin.ext hv))
  have hdisjF : Disjoint (A \ U) (B \ U) := by
    rw [hF₁_eq, hF₂_eq]
    refine (multiDegPower_disjoint (d := d) hd hdisjI).mono ?_ ?_
    · simpa [intervalFinset_def] using
        windowImage_subset_multiDegPower (intervalEmb (l + t₁.1 * m) hl₁) (eF t₁).1
    · simpa [intervalFinset_def] using
        windowImage_subset_multiDegPower (intervalEmb (l + t₂.1 * m) hl₂) (eF t₂).1
  refine ⟨A, hA, B, hB, hAB, U, l + t₁.1 * m, hl₁, l + t₂.1 * m, hl₂, A \ U, B \ U,
    hdisjI, ?_, ?_, hUA, hUB, rfl, rfl, symmDiff_of_sdiff_disjoint hUA hUB rfl rfl hdisjF⟩
  · rw [mem_windowFamily]
    exact ⟨(eF t₁).1, (eF t₁).2, hF₁_eq.symm⟩
  · rw [mem_windowFamily]
    exact ⟨(eF t₂).1, (eF t₂).2, hF₂_eq.symm⟩

/-- Distance-2 theorem (nested part): if `ℱ` is totally ordered by inclusion, then one may
additionally require `F₂ ⊆ F₁`, giving `A Δ B = F₁ \ F₂`. -/
theorem distance_two_theorem_nested {s : ℕ} {d : Fin s → ℕ} {m : ℕ} {δ : ℝ}
    (hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) (hm : 1 ≤ m) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ ℱ : Finset (Finset (MultiDegTuple s d m)),
        4 * δ⁻¹ ≤ (ℱ.card : ℝ) →
        (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ⊆ F₂ ∨ F₂ ⊆ F₁) →
        ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
          δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧
            ∃ (U : Finset (MultiDegTuple s d n)) (l : ℕ) (hl : l + m ≤ n)
              (F₁ F₂ : Finset (MultiDegTuple s d n)),
              F₁ ∈ windowFamily (intervalEmb l hl) ℱ ∧
              F₂ ∈ windowFamily (intervalEmb l hl) ℱ ∧
              F₂ ⊆ F₁ ∧ U ⊆ A ∧ U ⊆ B ∧ A \ U = F₁ ∧ B \ U = F₂ ∧
              symmDiff A B = F₁ \ F₂ := by
  obtain ⟨N, hN⟩ := distance_two_theorem (s := s) (d := d) (m := m) hs hd hm hδ
  refine ⟨N, fun n hn ℱ hℱ hnest 𝒜 h𝒜 ↦ ?_⟩
  rcases hN n hn ℱ hℱ 𝒜 h𝒜 with ⟨A, hA, B, hB, hAB, U, l, hl, hUA, hUB, hAU, hBU⟩
  rcases (mem_windowFamily _ _ _).mp hAU with ⟨G₁, hG₁, hG₁_eq⟩
  rcases (mem_windowFamily _ _ _).mp hBU with ⟨G₂, hG₂, hG₂_eq⟩
  rcases hnest G₁ hG₁ G₂ hG₂ with hsub | hsub
  · have hFsub : A \ U ⊆ B \ U := by
      rw [← hG₁_eq, ← hG₂_eq, windowImage_def, windowImage_def]
      exact Finset.map_subset_map.mpr hsub
    exact ⟨B, hB, A, hA, hAB.symm, U, l, hl, B \ U, A \ U, hBU, hAU, hFsub, hUB, hUA, rfl, rfl,
      symmDiff_of_sdiff_subset hUB hUA rfl rfl hFsub⟩
  · have hFsub : B \ U ⊆ A \ U := by
      rw [← hG₁_eq, ← hG₂_eq, windowImage_def, windowImage_def]
      exact Finset.map_subset_map.mpr hsub
    exact ⟨A, hA, B, hB, hAB, U, l, hl, A \ U, B \ U, hAU, hBU, hFsub, hUA, hUB, rfl, rfl,
      symmDiff_of_sdiff_subset hUA hUB rfl rfl hFsub⟩

/-! ### Polynomial-power distance-2 corollaries -/

/-- Distance-2 polynomial-power corollary (general part): every dense family `𝒜` contains distinct
`A, B` and a common subset `U ⊆ A ∩ B` such that `A \ U = multiDegPower S₁` and
`B \ U = multiDegPower S₂` for some `S₁, S₂ ⊆ Fin n`. -/
theorem corollary_distance_two_general {s : ℕ} {d : Fin s → ℕ} {m : ℕ} {δ : ℝ}
    (hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) (_hm : 1 ≤ m) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
        δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧
          ∃ (U : Finset (MultiDegTuple s d n)) (S₁ S₂ : Finset (Fin n)),
            U ⊆ A ∧ U ⊆ B ∧
            A \ U = multiDegPower S₁ ∧ B \ U = multiDegPower S₂ := by
  let M : ℕ := max m (Nat.ceil (4 * δ⁻¹) + 1)
  have hM1 : 1 ≤ M := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _)
  obtain ⟨N, hN⟩ := distance_two_theorem (s := s) (d := d) (m := M) hs hd hM1 hδ
  refine ⟨N, fun n hn 𝒜 h𝒜 ↦ ?_⟩
  let ℱ : Finset (Finset (MultiDegTuple s d M)) :=
    Finset.univ.image (multiDegPower (s := s) (d := d) (n := M))
  have hℱ_card : 4 * δ⁻¹ ≤ (ℱ.card : ℝ) := by
    have hcard : ℱ.card = 2 ^ M := by
      rw [Finset.card_image_of_injective _ (multiDegPower_injective hs hd),
        Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have hM_lt : M < 2 ^ M := Nat.lt_two_pow_self
    have hceil : 4 * δ⁻¹ ≤ (Nat.ceil (4 * δ⁻¹) : ℝ) := Nat.le_ceil _
    have hleM : (Nat.ceil (4 * δ⁻¹) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_right m _)
    have hMle2 : (M : ℝ) ≤ (2 ^ M : ℝ) := by exact_mod_cast le_of_lt hM_lt
    rw [hcard]
    push_cast
    linarith
  rcases hN n hn ℱ hℱ_card 𝒜 h𝒜 with ⟨A, hA, B, hB, hAB, U, l, hl, hUA, hUB, hAU, hBU⟩
  rcases (mem_windowFamily _ _ _).mp hAU with ⟨F₁, hF₁, hF₁_eq⟩
  rcases (mem_windowFamily _ _ _).mp hBU with ⟨F₂, hF₂, hF₂_eq⟩
  rcases Finset.mem_image.mp hF₁ with ⟨S₁', _, rfl⟩
  rcases Finset.mem_image.mp hF₂ with ⟨S₂', _, rfl⟩
  refine ⟨A, hA, B, hB, hAB, U, S₁'.map (intervalEmb l hl), S₂'.map (intervalEmb l hl),
    hUA, hUB, ?_, ?_⟩
  · rw [← hF₁_eq, windowImage_multiDegPower]
  · rw [← hF₂_eq, windowImage_multiDegPower]

/-- Distance-2 polynomial-power corollary (disjoint size-`m` part): one may require `S₁` and `S₂`
to be disjoint sets of size `m`, giving `A Δ B = multiDegPower S₁ ∪ multiDegPower S₂`. -/
theorem corollary_distance_two_disjoint {s : ℕ} {d : Fin s → ℕ} {m : ℕ} {δ : ℝ}
    (hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) (hm : 1 ≤ m) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
        δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧
          ∃ (U : Finset (MultiDegTuple s d n)) (S₁ S₂ : Finset (Fin n)),
            S₁.card = m ∧ S₂.card = m ∧ Disjoint S₁ S₂ ∧
            U ⊆ A ∧ U ⊆ B ∧
            A \ U = multiDegPower S₁ ∧ B \ U = multiDegPower S₂ ∧
            symmDiff A B = multiDegPower S₁ ∪ multiDegPower S₂ := by
  let K : ℕ := Nat.ceil (4 * δ⁻¹) + 1
  let M : ℕ := (m - 1) + K
  have hM1 : 1 ≤ M := by omega
  obtain ⟨N, hN⟩ := distance_two_theorem_disjoint (s := s) (d := d) (m := M) hs hd hM1 hδ
  refine ⟨N, fun n hn 𝒜 h𝒜 ↦ ?_⟩
  let 𝒫m : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard m
  let ℱ : Finset (Finset (MultiDegTuple s d M)) :=
    𝒫m.image (multiDegPower (s := s) (d := d) (n := M))
  have hℱ_card : 4 * δ⁻¹ ≤ (ℱ.card : ℝ) := by
    have hcard : ℱ.card = M.choose m := by
      rw [Finset.card_image_of_injective _ (multiDegPower_injective hs hd),
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hK_le : K ≤ M.choose m := le_choose_add_pred hm
    have hceil : 4 * δ⁻¹ ≤ (Nat.ceil (4 * δ⁻¹) : ℝ) := Nat.le_ceil _
    have hleK : (Nat.ceil (4 * δ⁻¹) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_succ _
    have hK_le' : (K : ℝ) ≤ (M.choose m : ℝ) := by exact_mod_cast hK_le
    rw [hcard]
    linarith
  rcases hN n hn ℱ hℱ_card 𝒜 h𝒜 with
    ⟨A, hA, B, hB, hAB, U, l₁, hl₁, l₂, hl₂, F₁, F₂, hdisjI, hF₁, hF₂, hUA, hUB, hAU, hBU, hsymm⟩
  rcases (mem_windowFamily _ _ _).mp hF₁ with ⟨G₁, hG₁, hG₁_eq⟩
  rcases (mem_windowFamily _ _ _).mp hF₂ with ⟨G₂, hG₂, hG₂_eq⟩
  rcases Finset.mem_image.mp hG₁ with ⟨S₁', hS₁', rfl⟩
  rcases Finset.mem_image.mp hG₂ with ⟨S₂', hS₂', rfl⟩
  have hS₁'_card : S₁'.card = m := (Finset.mem_powersetCard.mp hS₁').2
  have hS₂'_card : S₂'.card = m := (Finset.mem_powersetCard.mp hS₂').2
  let S₁ : Finset (Fin n) := S₁'.map (intervalEmb l₁ hl₁)
  let S₂ : Finset (Fin n) := S₂'.map (intervalEmb l₂ hl₂)
  have hF₁_pow : F₁ = multiDegPower (d := d) S₁ := by
    rw [← hG₁_eq, windowImage_multiDegPower]
  have hF₂_pow : F₂ = multiDegPower (d := d) S₂ := by
    rw [← hG₂_eq, windowImage_multiDegPower]
  have hdisjS : Disjoint S₁ S₂ := by
    refine hdisjI.mono ?_ ?_
    · rw [intervalFinset_def]
      exact Finset.map_subset_map.mpr (Finset.subset_univ S₁')
    · rw [intervalFinset_def]
      exact Finset.map_subset_map.mpr (Finset.subset_univ S₂')
  refine ⟨A, hA, B, hB, hAB, U, S₁, S₂, ?_, ?_, hdisjS, hUA, hUB, ?_, ?_, ?_⟩
  · simpa [S₁] using hS₁'_card
  · simpa [S₂] using hS₂'_card
  · rw [hAU, hF₁_pow]
  · rw [hBU, hF₂_pow]
  · rw [hsymm, hF₁_pow, hF₂_pow]

/-- Distance-2 polynomial-power corollary (strictly nested part): one may require `S₂ ⊂ S₁`,
giving `A Δ B = multiDegPower S₁ \ multiDegPower S₂`. -/
theorem corollary_distance_two_nested {s : ℕ} {d : Fin s → ℕ} {m : ℕ} {δ : ℝ}
    (hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) (_hm : 1 ≤ m) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
        δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧
          ∃ (U : Finset (MultiDegTuple s d n)) (S₁ S₂ : Finset (Fin n)),
            S₂ ⊂ S₁ ∧ U ⊆ A ∧ U ⊆ B ∧
            A \ U = multiDegPower S₁ ∧ B \ U = multiDegPower S₂ ∧
            symmDiff A B = multiDegPower S₁ \ multiDegPower S₂ := by
  let M : ℕ := max m (Nat.ceil (4 * δ⁻¹) + 1)
  have hM1 : 1 ≤ M := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _)
  obtain ⟨N, hN⟩ := distance_two_theorem_nested (s := s) (d := d) (m := M) hs hd hM1 hδ
  refine ⟨N, fun n hn 𝒜 h𝒜 ↦ ?_⟩
  let initSeg : ℕ → Finset (Fin M) := fun t ↦ Finset.univ.filter fun x : Fin M ↦ x.1 < t
  let ℱ : Finset (Finset (MultiDegTuple s d M)) :=
    (Finset.Icc 1 M).image fun t ↦ multiDegPower (s := s) (d := d) (n := M) (initSeg t)
  have hinit_inj : Set.InjOn (fun t ↦ multiDegPower (d := d) (initSeg t))
      (Finset.Icc 1 M : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have hS : initSeg t₁ = initSeg t₂ := multiDegPower_injective hs hd hEq
    rw [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (⟨t₁, by omega⟩ : Fin M) ∈ initSeg t₂ := by
        simp [initSeg, hlt]
      rw [← hS] at hmem
      simp [initSeg] at hmem
    · have hmem : (⟨t₂, by omega⟩ : Fin M) ∈ initSeg t₁ := by
        simp [initSeg, hgt]
      rw [hS] at hmem
      simp [initSeg] at hmem
  have hℱ_card : 4 * δ⁻¹ ≤ (ℱ.card : ℝ) := by
    have hcard : ℱ.card = M := by
      rw [Finset.card_image_of_injOn hinit_inj, Nat.card_Icc]
      omega
    have hceil : 4 * δ⁻¹ ≤ (Nat.ceil (4 * δ⁻¹) : ℝ) := Nat.le_ceil _
    have hleM : (Nat.ceil (4 * δ⁻¹) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_right m _)
    rw [hcard]
    linarith
  have hℱ_nest : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ⊆ F₂ ∨ F₂ ⊆ F₁ := by
    intro F₁ hF₁ F₂ hF₂
    rcases Finset.mem_image.mp hF₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hF₂ with ⟨t₂, _, rfl⟩
    rcases le_total t₁ t₂ with hle | hle
    · left
      refine multiDegPower_mono fun x hx ↦ ?_
      simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    · right
      refine multiDegPower_mono fun x hx ↦ ?_
      simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
  rcases hN n hn ℱ hℱ_card hℱ_nest 𝒜 h𝒜 with
    ⟨A, hA, B, hB, hAB, U, l, hl, F₁, F₂, hF₁, hF₂, hFsub, hUA, hUB, hAU, hBU, hsymm⟩
  rcases (mem_windowFamily _ _ _).mp hF₁ with ⟨G₁, hG₁, hG₁_eq⟩
  rcases (mem_windowFamily _ _ _).mp hF₂ with ⟨G₂, hG₂, hG₂_eq⟩
  rcases Finset.mem_image.mp hG₁ with ⟨t₁, _, rfl⟩
  rcases Finset.mem_image.mp hG₂ with ⟨t₂, _, rfl⟩
  let S₁ : Finset (Fin n) := (initSeg t₁).map (intervalEmb l hl)
  let S₂ : Finset (Fin n) := (initSeg t₂).map (intervalEmb l hl)
  have hF₁_pow : F₁ = multiDegPower (d := d) S₁ := by
    rw [← hG₁_eq, windowImage_multiDegPower]
  have hF₂_pow : F₂ = multiDegPower (d := d) S₂ := by
    rw [← hG₂_eq, windowImage_multiDegPower]
  have hSsub : S₂ ⊆ S₁ := by
    rw [hF₁_pow, hF₂_pow] at hFsub
    exact (multiDegPower_subset_iff hs hd).mp hFsub
  have hSne : S₂ ≠ S₁ := by
    intro hEq
    have hsdiff : A \ U = B \ U := by rw [hAU, hBU, hF₁_pow, hF₂_pow, hEq]
    have hAB_eq : A = B := by
      rw [← Finset.union_sdiff_of_subset hUA, hsdiff, Finset.union_sdiff_of_subset hUB]
    exact hAB hAB_eq
  refine ⟨A, hA, B, hB, hAB, U, S₁, S₂, Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, hSne⟩,
    hUA, hUB, ?_, ?_, ?_⟩
  · rw [hAU, hF₁_pow]
  · rw [hBU, hF₂_pow]
  · rw [hsymm, hF₁_pow, hF₂_pow]

/-! ### Simultaneous Sperner remark (`d₁ = ⋯ = dₛ = 1`) -/

/-- Simultaneous Sperner theorem: the polynomial difference conjecture holds when all degrees equal
`1`. -/
theorem polynomialDifferenceConjectureAt_const_one {s : ℕ} (hs : 1 ≤ s) :
    PolynomialDifferenceConjectureAt s (fun _ ↦ 1) := by
  rw [polynomialDifferenceConjectureAt_iff]
  intro δ hδ
  obtain ⟨N, hN⟩ := corollary_distance_two_nested (s := s) (d := fun _ ↦ 1) (m := 1)
    hs (fun _ ↦ le_refl 1) (le_refl 1) hδ
  refine ⟨N, fun n hn 𝒜 h𝒜 ↦ ?_⟩
  rcases hN n hn 𝒜 h𝒜 with ⟨A, hA, B, hB, hAB, U, S₁, S₂, hS₂S₁, hUA, hUB, hAU, hBU, _⟩
  have hBA : B ⊆ A := by
    intro x hxB
    by_cases hxU : x ∈ U
    · exact hUA hxU
    · have hxBU : x ∈ B \ U := Finset.mem_sdiff.mpr ⟨hxB, hxU⟩
      rw [hBU] at hxBU
      have hxAU : x ∈ A \ U := by
        rw [hAU]
        exact multiDegPower_mono hS₂S₁.subset hxBU
      exact (Finset.mem_sdiff.mp hxAU).1
  refine ⟨B, hB, A, hA, hAB.symm, hBA, S₁ \ S₂, ?_⟩
  ext ⟨i, u⟩
  simp only [Finset.mem_sdiff, mem_multiDegPower]
  constructor
  · rintro ⟨hxA, hxB⟩
    have hxU : (⟨i, u⟩ : MultiDegTuple s (fun _ ↦ 1) n) ∉ U := fun h ↦ hxB (hUB h)
    have hmem₁ : (⟨i, u⟩ : MultiDegTuple s (fun _ ↦ 1) n) ∈ multiDegPower (d := fun _ ↦ 1) S₁ := by
      rw [← hAU]
      exact Finset.mem_sdiff.mpr ⟨hxA, hxU⟩
    have hmem₂ : (⟨i, u⟩ : MultiDegTuple s (fun _ ↦ 1) n) ∉ multiDegPower (d := fun _ ↦ 1) S₂ := by
      rw [← hBU, Finset.mem_sdiff]
      exact fun h ↦ hxB h.1
    rw [mem_multiDegPower] at hmem₁ hmem₂
    intro k
    refine ⟨hmem₁ k, fun hkS₂ ↦ hmem₂ fun j ↦ ?_⟩
    have hjk : j = k := Subsingleton.elim j k
    rwa [hjk]
  · intro hu
    have hmem₁ : (⟨i, u⟩ : MultiDegTuple s (fun _ ↦ 1) n) ∈ A \ U := by
      rw [hAU, mem_multiDegPower]
      exact fun k ↦ (hu k).1
    have hmem₂ : (⟨i, u⟩ : MultiDegTuple s (fun _ ↦ 1) n) ∉ B \ U := by
      rw [hBU, mem_multiDegPower]
      intro h2
      exact (hu ⟨0, Nat.zero_lt_one⟩).2 (h2 ⟨0, Nat.zero_lt_one⟩)
    rcases Finset.mem_sdiff.mp hmem₁ with ⟨hxA, hxU⟩
    exact ⟨hxA, fun hxB ↦ hmem₂ (Finset.mem_sdiff.mpr ⟨hxB, hxU⟩)⟩

end Papers.arxiv_2408_06812
