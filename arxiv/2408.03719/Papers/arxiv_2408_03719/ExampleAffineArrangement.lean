module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, Baoren Peng, Suijie Wang,
   Jinxing Yang, "Two Bijections on NBC Subsets", arXiv:2408.03719,
   https://arxiv.org/abs/2408.03719. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03719.AffineArrangementNBC

/-!
# Worked Example of the Region–Affine NBC Bijection on $\mathbb{R}^2$

Formalizes the worked example (`\autoref{figure1}`, Section 3.3) of Fu–Peng–Wang–Yang
(`arXiv:2408.03719`) on `Fin 2 → ℝ` with `E = Fin 4` (`0 < 1 < 2 < 3`), under standard Lean
axioms:
- Defines `exampleAffArr` (`H₁: y = 0`, `H₂: x - y = 0`, `H₃: x = 0`, `H₄: x + y = 1`),
  `exampleAffArr_ne_zero`, and `exampleAffArrFinset`.
- Characterizes the unique affine circuit `{0, 1, 2}`, broken circuit `{0, 1}`, and all 10
  affine NBC subsets (`affineNBCSubsets_example`, `card_affineNBC_example`).
- Enumerates all 10 regions of `exampleAffArrFinset` (`card_region_exampleAffArr`), proves the
  4-step `affPhiStep` trace on the yellow region `exampleRegionYellow`, and evaluates
  `affRegionEquivNBC` on all 10 regions matching `\autoref{figure1}`.
-/

public section

namespace Papers.arxiv_2408_03719

open Set HyperplaneArrangement

/-! ### 1. The Four-Line Arrangement on `Fin 2 → ℝ` -/

/-- Dual functional–offset pairs defining the four lines in `ℝ²`:
`y = 0`, `x - y = 0`, `x = 0`, and `x + y = 1`. -/
def exampleAffArr : Fin 4 → Module.Dual ℝ (Fin 2 → ℝ) × ℝ
  | 0 => ((LinearMap.proj 1 : Module.Dual ℝ (Fin 2 → ℝ)), 0)
  | 1 => ((LinearMap.proj 0 : Module.Dual ℝ (Fin 2 → ℝ)) -
      (LinearMap.proj 1 : Module.Dual ℝ (Fin 2 → ℝ)), 0)
  | 2 => ((LinearMap.proj 0 : Module.Dual ℝ (Fin 2 → ℝ)), 0)
  | 3 => ((LinearMap.proj 0 : Module.Dual ℝ (Fin 2 → ℝ)) +
      (LinearMap.proj 1 : Module.Dual ℝ (Fin 2 → ℝ)), 1)

lemma exampleAffArr_def (e : Fin 4) :
    exampleAffArr e = match e with
      | 0 => ((LinearMap.proj 1 : Module.Dual ℝ (Fin 2 → ℝ)), 0)
      | 1 => ((LinearMap.proj 0 : Module.Dual ℝ (Fin 2 → ℝ)) -
          (LinearMap.proj 1 : Module.Dual ℝ (Fin 2 → ℝ)), 0)
      | 2 => ((LinearMap.proj 0 : Module.Dual ℝ (Fin 2 → ℝ)), 0)
      | 3 => ((LinearMap.proj 0 : Module.Dual ℝ (Fin 2 → ℝ)) +
          (LinearMap.proj 1 : Module.Dual ℝ (Fin 2 → ℝ)), 1) := by
  fin_cases e <;> rfl

@[simp] theorem exampleAffArr_zero :
    exampleAffArr 0 = ((LinearMap.proj 1 : Module.Dual ℝ (Fin 2 → ℝ)), 0) := by rfl

@[simp] theorem exampleAffArr_one :
    exampleAffArr 1 = ((LinearMap.proj 0 : Module.Dual ℝ (Fin 2 → ℝ)) -
      (LinearMap.proj 1 : Module.Dual ℝ (Fin 2 → ℝ)), 0) := by rfl

@[simp] theorem exampleAffArr_two :
    exampleAffArr 2 = ((LinearMap.proj 0 : Module.Dual ℝ (Fin 2 → ℝ)), 0) := by rfl

@[simp] theorem exampleAffArr_three :
    exampleAffArr 3 = ((LinearMap.proj 0 : Module.Dual ℝ (Fin 2 → ℝ)) +
      (LinearMap.proj 1 : Module.Dual ℝ (Fin 2 → ℝ)), 1) := by rfl

/-- Each hyperplane of `exampleAffArr` has a nonzero linear functional. -/
theorem exampleAffArr_ne_zero :
    ∀ e ∈ (Finset.univ : Finset (Fin 4)), (exampleAffArr e).1 ≠ 0 := by
  intro e _
  fin_cases e
  · intro h; have := DFunLike.congr_fun h ![0, 1]; simp at this
  · intro h; have := DFunLike.congr_fun h ![1, 0]; simp at this
  · intro h; have := DFunLike.congr_fun h ![1, 0]; simp at this
  · intro h; have := DFunLike.congr_fun h ![1, 0]; simp at this

/-- The finite affine hyperplane arrangement in `Fin 2 → ℝ` induced by `exampleAffArr`. -/
@[expose] noncomputable def exampleAffArrFinset : Finset (AffineHyperplane ℝ (Fin 2 → ℝ)) :=
  affineArrFinset exampleAffArr Finset.univ exampleAffArr_ne_zero

lemma exampleAffArrFinset_def :
    exampleAffArrFinset = affineArrFinset exampleAffArr Finset.univ exampleAffArr_ne_zero := by
  rfl

/-! ### 2. Circuits, Broken Circuits, and Affine NBC Subsets -/

private lemma fin4_ne_iff :
    ((0 : Fin 4) = 1 ↔ False) ∧ ((0 : Fin 4) = 2 ↔ False) ∧ ((0 : Fin 4) = 3 ↔ False) ∧
    ((1 : Fin 4) = 0 ↔ False) ∧ ((1 : Fin 4) = 2 ↔ False) ∧ ((1 : Fin 4) = 3 ↔ False) ∧
    ((2 : Fin 4) = 0 ↔ False) ∧ ((2 : Fin 4) = 1 ↔ False) ∧ ((2 : Fin 4) = 3 ↔ False) ∧
    ((3 : Fin 4) = 0 ↔ False) ∧ ((3 : Fin 4) = 1 ↔ False) ∧ ((3 : Fin 4) = 2 ↔ False) := by
  decide

private lemma fin4_set_eq_iff (A B : Set (Fin 4)) :
    A = B ↔ (((0 : Fin 4) ∈ A ↔ 0 ∈ B) ∧ ((1 : Fin 4) ∈ A ↔ 1 ∈ B) ∧
      ((2 : Fin 4) ∈ A ↔ 2 ∈ B) ∧ ((3 : Fin 4) ∈ A ↔ 3 ∈ B)) :=
  ⟨fun h ↦ h ▸ ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩,
    fun ⟨_, _, _, _⟩ ↦ by ext x; fin_cases x <;> assumption⟩

private lemma affInter_pair_subspace_bot {a b : Fin 4} (hab : a ≠ b) {B : Set (Fin 4)}
    (ha : a ∈ B) (hb : b ∈ B) :
    subspaceOf (fun e ↦ (exampleAffArr e).1) B = ⊥ := by
  rw [eq_bot_iff]; intro v hv
  have hva := mem_subspaceOf_iff.mp hv a ha
  have hvb := mem_subspaceOf_iff.mp hv b hb
  ext i
  fin_cases a <;> fin_cases b <;> rw [exampleAffArr_def] at hva hvb
  all_goals first | exact absurd rfl hab |
    (fin_cases i <;> simp at hva hvb ⊢ <;> linarith)

private lemma finrank_subspaceOf_le_one {B : Set (Fin 4)} (hBne : B.Nonempty) :
    Module.finrank ℝ ↥(subspaceOf (fun e ↦ (exampleAffArr e).1) B) ≤ 1 := by
  obtain ⟨e, heB⟩ := hBne
  have hlt : subspaceOf (fun e ↦ (exampleAffArr e).1) B < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    apply exampleAffArr_ne_zero e (Finset.mem_coe.mpr (Finset.mem_univ e))
    refine LinearMap.ext fun v ↦ ?_
    have hv : v ∈ subspaceOf (fun e ↦ (exampleAffArr e).1) B := htop.symm ▸ Submodule.mem_top
    exact mem_subspaceOf_iff.mp hv e heB
  have hlt_fr := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_top, Module.finrank_fin_fun] at hlt_fr
  omega

private lemma finrank_vectorSpan_add_ncard_ne_three {B : Set (Fin 4)} (hBne : B.Nonempty)
    (hne : (affInter exampleAffArr B).Nonempty) (hle : B.ncard ≤ 2) :
    Module.finrank ℝ (vectorSpan ℝ (affInter exampleAffArr B)) + B.ncard ≠ 3 := by
  have hdim := vectorSpan_affInter_of_nonempty hne
  rcases Nat.lt_or_eq_of_le hle with h1 | h2
  · have := finrank_subspaceOf_le_one hBne; rw [hdim]; omega
  · obtain ⟨a, ha⟩ := hBne
    have hdiff : (B \ {a}).Nonempty := Set.nonempty_of_ncard_ne_zero (by
      rw [Set.ncard_sdiff_singleton_of_mem ha, h2]; decide)
    obtain ⟨b, hb, hba⟩ := hdiff
    rw [hdim, affInter_pair_subspace_bot (Ne.symm hba) ha hb, finrank_bot, h2]; omega

private lemma affInter_not_nonempty_of_sub_013 {B : Set (Fin 4)}
    (h : {0, 1, 3} ⊆ B) : ¬ (affInter exampleAffArr B).Nonempty := by
  rintro ⟨x, hx⟩
  have h0 := mem_affInter_iff.mp hx 0 (h (by simp))
  have h1 := mem_affInter_iff.mp hx 1 (h (by simp))
  have h3 := mem_affInter_iff.mp hx 3 (h (by simp))
  simp at h0 h1 h3; linarith

private lemma affInter_not_nonempty_of_sub_023 {B : Set (Fin 4)}
    (h : {0, 2, 3} ⊆ B) : ¬ (affInter exampleAffArr B).Nonempty := by
  rintro ⟨x, hx⟩
  have h0 := mem_affInter_iff.mp hx 0 (h (by simp))
  have h2 := mem_affInter_iff.mp hx 2 (h (by simp))
  have h3 := mem_affInter_iff.mp hx 3 (h (by simp))
  simp at h0 h2 h3; linarith

private lemma affInter_not_nonempty_of_sub_123 {B : Set (Fin 4)}
    (h : {1, 2, 3} ⊆ B) : ¬ (affInter exampleAffArr B).Nonempty := by
  rintro ⟨x, hx⟩
  have h1 := mem_affInter_iff.mp hx 1 (h (by simp))
  have h2 := mem_affInter_iff.mp hx 2 (h (by simp))
  have h3 := mem_affInter_iff.mp hx 3 (h (by simp))
  simp at h1 h2 h3; linarith

/-- Exact characterization of the unique affine circuit `{0, 1, 2}` of `exampleAffArr`. -/
theorem isAffineCircuit_example_iff (B : Set (Fin 4)) :
    IsAffineCircuit exampleAffArr Finset.univ B ↔ B = {0, 1, 2} := by
  rw [isAffineCircuit_def, Module.finrank_fin_fun]
  constructor
  · rintro ⟨_, hBne, hne, hdim, _⟩
    by_cases h3 : (3 : Fin 4) ∈ B
    · have hlt : B.ncard ≤ 2 := by
        by_cases h0 : (0 : Fin 4) ∈ B
        · have hn1 : (1 : Fin 4) ∉ B := fun h1 ↦ affInter_not_nonempty_of_sub_013
            (by intro y hy; rcases hy with rfl | rfl | rfl <;> assumption) hne
          have hn2 : (2 : Fin 4) ∉ B := fun h2 ↦ affInter_not_nonempty_of_sub_023
            (by intro y hy; rcases hy with rfl | rfl | rfl <;> assumption) hne
          have hsub : B ⊆ {0, 3} := fun y hy ↦ by fin_cases y <;> simp_all
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            (Set.ncard_pair (by decide : (0 : Fin 4) ≠ 3)).le
        · by_cases h1 : (1 : Fin 4) ∈ B
          · have hn2 : (2 : Fin 4) ∉ B := fun h2 ↦ affInter_not_nonempty_of_sub_123
              (by intro y hy; rcases hy with rfl | rfl | rfl <;> assumption) hne
            have hsub : B ⊆ {1, 3} := fun y hy ↦ by fin_cases y <;> simp_all
            exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
              (Set.ncard_pair (by decide : (1 : Fin 4) ≠ 3)).le
          · have hsub : B ⊆ {2, 3} := fun y hy ↦ by fin_cases y <;> simp_all
            exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
              (Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)).le
      exact (finrank_vectorSpan_add_ncard_ne_three hBne hne hlt hdim).elim
    · have hsub : B ⊆ {0, 1, 2} := fun y hy ↦ by fin_cases y <;> simp_all
      by_contra hne_set
      have hssub : B ⊂ {0, 1, 2} := ssubset_iff_subset_ne.mpr ⟨hsub, hne_set⟩
      have hlt : B.ncard < ({0, 1, 2} : Set (Fin 4)).ncard :=
        Set.ncard_lt_ncard hssub (Set.toFinite _)
      have hcard3 : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [fin4_ne_iff]),
          Set.ncard_pair (by decide)]
      exact finrank_vectorSpan_add_ncard_ne_three hBne hne (by omega) hdim
  · rintro rfl
    have hne : (affInter exampleAffArr {0, 1, 2}).Nonempty :=
      ⟨![0, 0], mem_affInter_iff.mpr fun e he ↦ by rcases he with rfl | rfl | rfl <;> simp⟩
    have hcard : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [fin4_ne_iff]), Set.ncard_pair (by decide)]
    have hdim : Module.finrank ℝ (vectorSpan ℝ (affInter exampleAffArr {0, 1, 2})) = 0 := by
      rw [vectorSpan_affInter_of_nonempty hne,
        affInter_pair_subspace_bot (a := 0) (b := 1) (by decide) (by simp) (by simp), finrank_bot]
    refine ⟨by simp, ⟨0, by simp⟩, hne, by omega, fun B' hB' hB'ne ⟨hne', hdim'⟩ ↦ ?_⟩
    have hlt := Set.ncard_lt_ncard hB' (Set.toFinite _)
    exact finrank_vectorSpan_add_ncard_ne_three hB'ne hne' (by omega) hdim'

/-- Exact characterization of the unique affine broken circuit `{0, 1}` of `exampleAffArr`. -/
theorem isAffineBrokenCircuit_example_iff (B : Set (Fin 4)) :
    IsAffineBrokenCircuit exampleAffArr Finset.univ B ↔ B = {0, 1} := by
  rw [isAffineBrokenCircuit_def]
  constructor
  · rintro ⟨C, e, hC, hmax, rfl⟩
    rw [isAffineCircuit_example_iff] at hC
    subst hC
    have he : e = 2 := le_antisymm (by rcases hmax.1 with rfl | rfl | rfl <;> decide)
      (hmax.2 (by simp))
    subst he
    simp [fin4_set_eq_iff, fin4_ne_iff]
  · rintro rfl
    refine ⟨{0, 1, 2}, 2, (isAffineCircuit_example_iff _).mpr rfl,
      ⟨by simp, by rintro x (rfl | rfl | rfl) <;> decide⟩, ?_⟩
    simp [fin4_set_eq_iff, fin4_ne_iff]

/-- Exact characterization of the `10` affine NBC subsets of `exampleAffArr`. -/
theorem isAffineNBC_example_iff (I : Set (Fin 4)) :
    IsAffineNBC exampleAffArr Finset.univ I ↔
      I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {2} ∨ I = {3} ∨
      I = {0, 2} ∨ I = {0, 3} ∨ I = {1, 2} ∨ I = {1, 3} ∨ I = {2, 3} := by
  rw [isAffineNBC_def]
  have huniv : I ⊆ ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := fun _ _ ↦ by simp
  rw [and_iff_right huniv]
  have hbc : (∀ ⦃B : Set (Fin 4)⦄, IsAffineBrokenCircuit exampleAffArr Finset.univ B → ¬ B ⊆ I) ↔
      ¬ ({0, 1} ⊆ I) :=
    ⟨fun h ↦ h ((isAffineBrokenCircuit_example_iff _).mpr rfl),
      fun h B hB ↦ ((isAffineBrokenCircuit_example_iff B).mp hB).symm ▸ h⟩
  rw [hbc]
  constructor
  · rintro ⟨hne, hno⟩
    have hn013 : ¬ ({0, 1, 3} ⊆ I) := fun h ↦ affInter_not_nonempty_of_sub_013 h hne
    have hn023 : ¬ ({0, 2, 3} ⊆ I) := fun h ↦ affInter_not_nonempty_of_sub_023 h hne
    have hn123 : ¬ ({1, 2, 3} ⊆ I) := fun h ↦ affInter_not_nonempty_of_sub_123 h hne
    by_cases h0 : (0 : Fin 4) ∈ I <;> by_cases h1 : (1 : Fin 4) ∈ I <;>
      by_cases h2 : (2 : Fin 4) ∈ I <;> by_cases h3 : (3 : Fin 4) ∈ I <;>
      simp_all [fin4_set_eq_iff, fin4_ne_iff, Set.insert_subset_iff]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals
      refine ⟨?_, fun h ↦ by
        have h0 := h (Set.mem_insert 0 {1})
        have h1 := h (Set.mem_insert_of_mem 0 rfl)
        simp [fin4_ne_iff] at h0 h1⟩
    · exact ⟨![0, 0], by simp⟩
    · exact ⟨![0, 0], mem_affInter_iff.mpr fun e he ↦ by rcases he with rfl; simp⟩
    · exact ⟨![0, 0], mem_affInter_iff.mpr fun e he ↦ by rcases he with rfl; simp⟩
    · exact ⟨![0, 0], mem_affInter_iff.mpr fun e he ↦ by rcases he with rfl; simp⟩
    · exact ⟨![1, 0], mem_affInter_iff.mpr fun e he ↦ by rcases he with rfl; simp⟩
    · exact ⟨![0, 0], mem_affInter_iff.mpr fun e he ↦ by rcases he with rfl | rfl <;> simp⟩
    · exact ⟨![1, 0], mem_affInter_iff.mpr fun e he ↦ by rcases he with rfl | rfl <;> simp⟩
    · exact ⟨![0, 0], mem_affInter_iff.mpr fun e he ↦ by rcases he with rfl | rfl <;> simp⟩
    · exact ⟨![1 / 2, 1 / 2], mem_affInter_iff.mpr fun e he ↦ by
        (rcases he with rfl | rfl <;> simp); norm_num⟩
    · exact ⟨![0, 1], mem_affInter_iff.mpr fun e he ↦ by rcases he with rfl | rfl <;> simp⟩

/-- Exact enumeration of the `10` affine NBC subsets of `exampleAffArr`. -/
theorem affineNBCSubsets_example :
    affineNBCSubsets exampleAffArr Finset.univ =
      {∅, {0}, {1}, {2}, {3}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
  ext I; simp only [mem_affineNBCSubsets_iff, mem_insert_iff, mem_singleton_iff]
  exact isAffineNBC_example_iff I

private lemma nat_card_ten {α : Type*} {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : α}
    (h1 : a₁ ∉ ({a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀} : Set α))
    (h2 : a₂ ∉ ({a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀} : Set α))
    (h3 : a₃ ∉ ({a₄, a₅, a₆, a₇, a₈, a₉, a₁₀} : Set α))
    (h4 : a₄ ∉ ({a₅, a₆, a₇, a₈, a₉, a₁₀} : Set α))
    (h5 : a₅ ∉ ({a₆, a₇, a₈, a₉, a₁₀} : Set α))
    (h6 : a₆ ∉ ({a₇, a₈, a₉, a₁₀} : Set α))
    (h7 : a₇ ∉ ({a₈, a₉, a₁₀} : Set α))
    (h8 : a₈ ∉ ({a₉, a₁₀} : Set α))
    (h9 : a₉ ∉ ({a₁₀} : Set α)) :
    Nat.card ({a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀} : Set α) = 10 := by
  rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem h1 (by simp),
    Set.ncard_insert_of_notMem h2 (by simp), Set.ncard_insert_of_notMem h3 (by simp),
    Set.ncard_insert_of_notMem h4 (by simp), Set.ncard_insert_of_notMem h5 (by simp),
    Set.ncard_insert_of_notMem h6 (by simp), Set.ncard_insert_of_notMem h7 (by simp),
    Set.ncard_insert_of_notMem h8 (by simp), Set.ncard_insert_of_notMem h9 (by simp),
    Set.ncard_singleton]

/-- There are exactly `10` affine NBC subsets of `exampleAffArr`. -/
theorem card_affineNBC_example :
    Nat.card {B : Set (Fin 4) // IsAffineNBC exampleAffArr Finset.univ B} = 10 := by
  have heq : {B : Set (Fin 4) // IsAffineNBC exampleAffArr Finset.univ B} ≃
      ↥(affineNBCSubsets exampleAffArr Finset.univ) :=
    Equiv.subtypeEquivRight fun _ ↦ mem_affineNBCSubsets_iff.symm
  rw [Nat.card_congr heq, affineNBCSubsets_example]
  refine nat_card_ten ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [mem_insert_iff, mem_singleton_iff, fin4_set_eq_iff, fin4_ne_iff]

/-! ### 3. Exact Enumeration of the Ten Regions -/

private lemma convex_affHalfspacePos_ex (e : Fin 4) :
    Convex ℝ (affHalfspacePos exampleAffArr e) := by
  intro x hx y hy a b ha hb hab
  rw [mem_affHalfspacePos_iff] at hx hy ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, zero_add, one_mul]; exact hy
  · have hsum : a * (exampleAffArr e).2 + b * (exampleAffArr e).2 = (exampleAffArr e).2 := by
      linear_combination (exampleAffArr e).2 * hab
    nlinarith

private lemma convex_affHalfspaceNeg_ex (e : Fin 4) :
    Convex ℝ (affHalfspaceNeg exampleAffArr e) := by
  intro x hx y hy a b ha hb hab
  rw [mem_affHalfspaceNeg_iff] at hx hy ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, zero_add, one_mul]; exact hy
  · have hsum : a * (exampleAffArr e).2 + b * (exampleAffArr e).2 = (exampleAffArr e).2 := by
      linear_combination (exampleAffArr e).2 * hab
    nlinarith

private lemma connectedComponentIn_affContractComplement_eq (T B : Set (Fin 4))
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ affContractComplement exampleAffArr Finset.univ T B) :
    connectedComponentIn (affContractComplement exampleAffArr Finset.univ T B) x₀ =
      {x ∈ affInter exampleAffArr B |
        ∀ e : Fin 4, e ∈ T → ¬ affInter exampleAffArr B ⊆ affHyperplane exampleAffArr e →
          ((exampleAffArr e).2 < (exampleAffArr e).1 x₀ →
            (exampleAffArr e).2 < (exampleAffArr e).1 x) ∧
          ((exampleAffArr e).1 x₀ < (exampleAffArr e).2 →
            (exampleAffArr e).1 x < (exampleAffArr e).2)} := by
  let M := affContractComplement exampleAffArr Finset.univ T B
  let U : Set (Fin 2 → ℝ) := {x ∈ affInter exampleAffArr B |
    ∀ e : Fin 4, e ∈ T → ¬ affInter exampleAffArr B ⊆ affHyperplane exampleAffArr e →
      ((exampleAffArr e).2 < (exampleAffArr e).1 x₀ →
        (exampleAffArr e).2 < (exampleAffArr e).1 x) ∧
      ((exampleAffArr e).1 x₀ < (exampleAffArr e).2 →
        (exampleAffArr e).1 x < (exampleAffArr e).2)}
  have hUM : U ⊆ M := fun x hx ↦ mem_affContractComplement_iff.mpr ⟨hx.1, fun e _ heT hns hxH ↦ by
    have hx₀_ne : (exampleAffArr e).1 x₀ ≠ (exampleAffArr e).2 :=
      mem_affHyperplane_iff.not.mp ((mem_affContractComplement_iff.mp hx₀).2 e
        (Finset.mem_univ e) heT hns)
    rcases lt_or_gt_of_ne hx₀_ne with hlt | hgt
    · exact ((hx.2 e heT hns).2 hlt).ne (mem_affHyperplane_iff.mp hxH)
    · exact ((hx.2 e heT hns).1 hgt).ne' (mem_affHyperplane_iff.mp hxH)⟩
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦
    ⟨convex_affInter exampleAffArr B hx.1 hy.1 ha hb hab, fun e heT hns ↦
      ⟨fun hpos ↦ mem_affHalfspacePos_iff.mp
        (convex_affHalfspacePos_ex e (mem_affHalfspacePos_iff.mpr ((hx.2 e heT hns).1 hpos))
          (mem_affHalfspacePos_iff.mpr ((hy.2 e heT hns).1 hpos)) ha hb hab),
       fun hneg ↦ mem_affHalfspaceNeg_iff.mp
        (convex_affHalfspaceNeg_ex e (mem_affHalfspaceNeg_iff.mpr ((hx.2 e heT hns).2 hneg))
          (mem_affHalfspaceNeg_iff.mpr ((hy.2 e heT hns).2 hneg)) ha hb hab)⟩⟩
  have hx₀U : x₀ ∈ U := ⟨(mem_affContractComplement_iff.mp hx₀).1, fun _ _ _ ↦ ⟨id, id⟩⟩
  refine Subset.antisymm (fun y hy ↦ ⟨(mem_affContractComplement_iff.mp
      (connectedComponentIn_subset M x₀ hy)).1, fun e heT hns ↦ ?_⟩)
    (hU_conv.isPreconnected.subset_connectedComponentIn hx₀U hUM)
  let Hp : Set (Fin 2 → ℝ) := {z | (exampleAffArr e).2 < (exampleAffArr e).1 z}
  let Hn : Set (Fin 2 → ℝ) := {z | (exampleAffArr e).1 z < (exampleAffArr e).2}
  have hHp : IsOpen Hp :=
    isOpen_lt continuous_const (exampleAffArr e).1.continuous_of_finiteDimensional
  have hHn : IsOpen Hn :=
    isOpen_lt (exampleAffArr e).1.continuous_of_finiteDimensional continuous_const
  have hdisj : Disjoint Hp Hn := Set.disjoint_left.mpr fun z h1 h2 ↦
    lt_asymm (show (exampleAffArr e).2 < (exampleAffArr e).1 z from h1) h2
  have hcov : connectedComponentIn M x₀ ⊆ Hp ∪ Hn := fun z hz ↦ by
    have hne : (exampleAffArr e).1 z ≠ (exampleAffArr e).2 :=
      mem_affHyperplane_iff.not.mp ((mem_affContractComplement_iff.mp
        (connectedComponentIn_subset M x₀ hz)).2 e (Finset.mem_univ e) heT hns)
    exact (lt_or_gt_of_ne hne).symm
  exact ⟨fun hpos ↦ isPreconnected_connectedComponentIn.subset_left_of_subset_union hHp hHn hdisj
      hcov ⟨x₀, mem_connectedComponentIn hx₀, hpos⟩ hy,
    fun hneg ↦ isPreconnected_connectedComponentIn.subset_right_of_subset_union hHp hHn hdisj
      hcov ⟨x₀, mem_connectedComponentIn hx₀, hneg⟩ hy⟩

private lemma not_univ_subset_affHyperplane_ex (e : Fin 4) :
    ¬ Set.univ ⊆ affHyperplane exampleAffArr e := by
  intro h
  fin_cases e
  · have := mem_affHyperplane_iff.mp (h (Set.mem_univ ![0, 1])); simp at this
  · have := mem_affHyperplane_iff.mp (h (Set.mem_univ ![1, 0])); simp at this
  · have := mem_affHyperplane_iff.mp (h (Set.mem_univ ![1, 0])); simp at this
  · have := mem_affHyperplane_iff.mp (h (Set.mem_univ ![0, 0])); simp at this

private lemma mem_setAffineComplement_example_iff {x : Fin 2 → ℝ} :
    x ∈ setAffineComplement exampleAffArrFinset ↔
      x 1 ≠ 0 ∧ x 0 - x 1 ≠ 0 ∧ x 0 ≠ 0 ∧ x 0 + x 1 ≠ 1 := by
  rw [exampleAffArrFinset_def, mem_setAffineComplement_affineArrFinset_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h 0 (Finset.mem_univ 0)
    · simpa using h 1 (Finset.mem_univ 1)
    · simpa using h 2 (Finset.mem_univ 2)
    · simpa using h 3 (Finset.mem_univ 3)
  · rintro ⟨h0, h1, h2, h3⟩ e _
    fin_cases e
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3

private lemma regionOfPoint_example_mem_iff {x₀ x : Fin 2 → ℝ}
    (hx₀ : x₀ ∈ setAffineComplement exampleAffArrFinset) :
    x ∈ regionOfPoint hx₀ ↔
      ((0 < x₀ 1 → 0 < x 1) ∧ (x₀ 1 < 0 → x 1 < 0)) ∧
      ((0 < x₀ 0 - x₀ 1 → 0 < x 0 - x 1) ∧ (x₀ 0 - x₀ 1 < 0 → x 0 - x 1 < 0)) ∧
      ((0 < x₀ 0 → 0 < x 0) ∧ (x₀ 0 < 0 → x 0 < 0)) ∧
      ((1 < x₀ 0 + x₀ 1 → 1 < x 0 + x 1) ∧ (x₀ 0 + x₀ 1 < 1 → x 0 + x 1 < 1)) := by
  have hx₀' : x₀ ∈ affContractComplement exampleAffArr Finset.univ
      ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) ∅ := by
    rwa [affContractComplement_zero exampleAffArr Finset.univ exampleAffArr_ne_zero,
      ← exampleAffArrFinset_def]
  rw [← SetLike.mem_coe, coe_regionOfPoint, exampleAffArrFinset_def,
    ← affContractComplement_zero exampleAffArr Finset.univ exampleAffArr_ne_zero,
    connectedComponentIn_affContractComplement_eq _ _ hx₀']
  simp only [affInter_empty, mem_ofPred_eq, mem_univ, true_and, Finset.coe_univ]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h 0 (Set.mem_univ 0) (not_univ_subset_affHyperplane_ex 0)
    · simpa using h 1 (Set.mem_univ 1) (not_univ_subset_affHyperplane_ex 1)
    · simpa using h 2 (Set.mem_univ 2) (not_univ_subset_affHyperplane_ex 2)
    · simpa using h 3 (Set.mem_univ 3) (not_univ_subset_affHyperplane_ex 3)
  · rintro ⟨h0, h1, h2, h3⟩ e _ _
    fin_cases e
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3

/-- Witness point `![2, 1]` in region `(+,+,+,+)`. -/
def examplePtPPPP : Fin 2 → ℝ := ![2, 1]
/-- Witness point `![0.6, 0.2]` in region `(+,+,+,-)`. -/
def examplePtPPPM : Fin 2 → ℝ := ![0.6, 0.2]
/-- Witness point `![1, 2]` in region `(+,-,+,+)`. -/
def examplePtPMPP : Fin 2 → ℝ := ![1, 2]
/-- Witness point `![0.2, 0.6]` in region `(+,-,+,-)`. -/
def examplePtPMPM : Fin 2 → ℝ := ![0.2, 0.6]
/-- Witness point `![-1, 3]` in region `(+,-,-,+)`. -/
def examplePtPMMP : Fin 2 → ℝ := ![-1, 3]
/-- Witness point `![-1, 0.5]` in region `(+,-,-,-)`. -/
def examplePtPMMM : Fin 2 → ℝ := ![-1, 0.5]
/-- Witness point `![-1, -0.5]` in region `(-,-,-,-)`. -/
def examplePtMMMM : Fin 2 → ℝ := ![-1, -0.5]
/-- Witness point `![-0.5, -1]` in region `(-,+,-,-)`. -/
def examplePtMPMM : Fin 2 → ℝ := ![-0.5, -1]
/-- Witness point `![1, -0.5]` in region `(-,+,+,-)`. -/
def examplePtMPPM : Fin 2 → ℝ := ![1, -0.5]
/-- Witness point `![3, -1]` in the yellow region `(-,+,+,+)`. -/
def examplePtMPPP : Fin 2 → ℝ := ![3, -1]

private lemma examplePtPPPP_mem : examplePtPPPP ∈ setAffineComplement exampleAffArrFinset := by
  rw [mem_setAffineComplement_example_iff]; dsimp [examplePtPPPP]; norm_num
private lemma examplePtPPPM_mem : examplePtPPPM ∈ setAffineComplement exampleAffArrFinset := by
  rw [mem_setAffineComplement_example_iff]; dsimp [examplePtPPPM]; norm_num
private lemma examplePtPMPP_mem : examplePtPMPP ∈ setAffineComplement exampleAffArrFinset := by
  rw [mem_setAffineComplement_example_iff]; dsimp [examplePtPMPP]; norm_num
private lemma examplePtPMPM_mem : examplePtPMPM ∈ setAffineComplement exampleAffArrFinset := by
  rw [mem_setAffineComplement_example_iff]; dsimp [examplePtPMPM]; norm_num
private lemma examplePtPMMP_mem : examplePtPMMP ∈ setAffineComplement exampleAffArrFinset := by
  rw [mem_setAffineComplement_example_iff]; dsimp [examplePtPMMP]; norm_num
private lemma examplePtPMMM_mem : examplePtPMMM ∈ setAffineComplement exampleAffArrFinset := by
  rw [mem_setAffineComplement_example_iff]; dsimp [examplePtPMMM]; norm_num
private lemma examplePtMMMM_mem : examplePtMMMM ∈ setAffineComplement exampleAffArrFinset := by
  rw [mem_setAffineComplement_example_iff]; dsimp [examplePtMMMM]; norm_num
private lemma examplePtMPMM_mem : examplePtMPMM ∈ setAffineComplement exampleAffArrFinset := by
  rw [mem_setAffineComplement_example_iff]; dsimp [examplePtMPMM]; norm_num
private lemma examplePtMPPM_mem : examplePtMPPM ∈ setAffineComplement exampleAffArrFinset := by
  rw [mem_setAffineComplement_example_iff]; dsimp [examplePtMPPM]; norm_num
private lemma examplePtMPPP_mem : examplePtMPPP ∈ setAffineComplement exampleAffArrFinset := by
  rw [mem_setAffineComplement_example_iff]; dsimp [examplePtMPPP]; norm_num

/-- Region `(+,+,+,+)` containing `![2, 1]`. -/
noncomputable def exampleRegionPPPP : Region exampleAffArrFinset := regionOfPoint examplePtPPPP_mem
/-- Region `(+,+,+,-)` containing `![0.6, 0.2]`. -/
noncomputable def exampleRegionPPPM : Region exampleAffArrFinset := regionOfPoint examplePtPPPM_mem
/-- Region `(+,-,+,+)` containing `![1, 2]`. -/
noncomputable def exampleRegionPMPP : Region exampleAffArrFinset := regionOfPoint examplePtPMPP_mem
/-- Region `(+,-,+,-)` containing `![0.2, 0.6]`. -/
noncomputable def exampleRegionPMPM : Region exampleAffArrFinset := regionOfPoint examplePtPMPM_mem
/-- Region `(+,-,-,+)` containing `![-1, 3]`. -/
noncomputable def exampleRegionPMMP : Region exampleAffArrFinset := regionOfPoint examplePtPMMP_mem
/-- Region `(+,-,-,-)` containing `![-1, 0.5]`. -/
noncomputable def exampleRegionPMMM : Region exampleAffArrFinset := regionOfPoint examplePtPMMM_mem
/-- Region `(-,-,-,-)` containing `![-1, -0.5]`. -/
noncomputable def exampleRegionMMMM : Region exampleAffArrFinset := regionOfPoint examplePtMMMM_mem
/-- Region `(-,+,-,-)` containing `![-0.5, -1]`. -/
noncomputable def exampleRegionMPMM : Region exampleAffArrFinset := regionOfPoint examplePtMPMM_mem
/-- Region `(-,+,+,-)` containing `![1, -0.5]`. -/
noncomputable def exampleRegionMPPM : Region exampleAffArrFinset := regionOfPoint examplePtMPPM_mem
/-- The yellow region `Δ₀ = H₁⁻ ∩ H₂⁺ ∩ H₃⁺ ∩ H₄⁺` containing `![3, -1]`. -/
noncomputable def exampleRegionYellow : Region exampleAffArrFinset :=
  regionOfPoint examplePtMPPP_mem

/-- The witness point `![3, -1]` lies in `exampleRegionYellow`. -/
theorem mem_exampleRegionYellow_pt : ![3, -1] ∈ exampleRegionYellow :=
  mem_regionOfPoint_self examplePtMPPP_mem

private lemma mem_exampleRegionPPPP_iff {x : Fin 2 → ℝ} :
    x ∈ exampleRegionPPPP ↔ 0 < x 1 ∧ 0 < x 0 - x 1 ∧ 0 < x 0 ∧ 1 < x 0 + x 1 := by
  rw [exampleRegionPPPP, regionOfPoint_example_mem_iff]; dsimp [examplePtPPPP]; norm_num
private lemma mem_exampleRegionPPPM_iff {x : Fin 2 → ℝ} :
    x ∈ exampleRegionPPPM ↔ 0 < x 1 ∧ 0 < x 0 - x 1 ∧ 0 < x 0 ∧ x 0 + x 1 < 1 := by
  rw [exampleRegionPPPM, regionOfPoint_example_mem_iff]; dsimp [examplePtPPPM]; norm_num
private lemma mem_exampleRegionPMPP_iff {x : Fin 2 → ℝ} :
    x ∈ exampleRegionPMPP ↔ 0 < x 1 ∧ x 0 - x 1 < 0 ∧ 0 < x 0 ∧ 1 < x 0 + x 1 := by
  rw [exampleRegionPMPP, regionOfPoint_example_mem_iff]; dsimp [examplePtPMPP]; norm_num
private lemma mem_exampleRegionPMPM_iff {x : Fin 2 → ℝ} :
    x ∈ exampleRegionPMPM ↔ 0 < x 1 ∧ x 0 - x 1 < 0 ∧ 0 < x 0 ∧ x 0 + x 1 < 1 := by
  rw [exampleRegionPMPM, regionOfPoint_example_mem_iff]; dsimp [examplePtPMPM]; norm_num
private lemma mem_exampleRegionPMMP_iff {x : Fin 2 → ℝ} :
    x ∈ exampleRegionPMMP ↔ 0 < x 1 ∧ x 0 - x 1 < 0 ∧ x 0 < 0 ∧ 1 < x 0 + x 1 := by
  rw [exampleRegionPMMP, regionOfPoint_example_mem_iff]; dsimp [examplePtPMMP]; norm_num
private lemma mem_exampleRegionPMMM_iff {x : Fin 2 → ℝ} :
    x ∈ exampleRegionPMMM ↔ 0 < x 1 ∧ x 0 - x 1 < 0 ∧ x 0 < 0 ∧ x 0 + x 1 < 1 := by
  rw [exampleRegionPMMM, regionOfPoint_example_mem_iff]; dsimp [examplePtPMMM]; norm_num
private lemma mem_exampleRegionMMMM_iff {x : Fin 2 → ℝ} :
    x ∈ exampleRegionMMMM ↔ x 1 < 0 ∧ x 0 - x 1 < 0 ∧ x 0 < 0 ∧ x 0 + x 1 < 1 := by
  rw [exampleRegionMMMM, regionOfPoint_example_mem_iff]; dsimp [examplePtMMMM]; norm_num
private lemma mem_exampleRegionMPMM_iff {x : Fin 2 → ℝ} :
    x ∈ exampleRegionMPMM ↔ x 1 < 0 ∧ 0 < x 0 - x 1 ∧ x 0 < 0 ∧ x 0 + x 1 < 1 := by
  rw [exampleRegionMPMM, regionOfPoint_example_mem_iff]; dsimp [examplePtMPMM]; norm_num
private lemma mem_exampleRegionMPPM_iff {x : Fin 2 → ℝ} :
    x ∈ exampleRegionMPPM ↔ x 1 < 0 ∧ 0 < x 0 - x 1 ∧ 0 < x 0 ∧ x 0 + x 1 < 1 := by
  rw [exampleRegionMPPM, regionOfPoint_example_mem_iff]; dsimp [examplePtMPPM]; norm_num
private lemma mem_exampleRegionYellow_iff {x : Fin 2 → ℝ} :
    x ∈ exampleRegionYellow ↔ x 1 < 0 ∧ 0 < x 0 - x 1 ∧ 0 < x 0 ∧ 1 < x 0 + x 1 := by
  rw [exampleRegionYellow, regionOfPoint_example_mem_iff]; dsimp [examplePtMPPP]; norm_num

/-- Explicit halfspace-intersection description of `exampleRegionYellow`. -/
theorem coe_exampleRegionYellow :
    (exampleRegionYellow : Set (Fin 2 → ℝ)) =
      affHalfspaceNeg exampleAffArr 0 ∩ affHalfspacePos exampleAffArr 1 ∩
        affHalfspacePos exampleAffArr 2 ∩ affHalfspacePos exampleAffArr 3 := by
  ext x; simp [mem_exampleRegionYellow_iff, and_assoc]

/-- Inclusion `exampleRegionYellow ⊆ H₁⁻ ∩ H₂⁺ ∩ H₃⁺ ∩ H₄⁺`. -/
theorem exampleRegionYellow_subset :
    (exampleRegionYellow : Set (Fin 2 → ℝ)) ⊆
      affHalfspaceNeg exampleAffArr 0 ∩ affHalfspacePos exampleAffArr 1 ∩
        affHalfspacePos exampleAffArr 2 ∩ affHalfspacePos exampleAffArr 3 :=
  coe_exampleRegionYellow.subset

private noncomputable def exampleRegionList : Fin 10 → Region exampleAffArrFinset
  | 0 => exampleRegionPPPP
  | 1 => exampleRegionPPPM
  | 2 => exampleRegionPMPP
  | 3 => exampleRegionPMPM
  | 4 => exampleRegionPMMP
  | 5 => exampleRegionPMMM
  | 6 => exampleRegionMMMM
  | 7 => exampleRegionMPMM
  | 8 => exampleRegionMPPM
  | 9 => exampleRegionYellow

private def examplePtList : Fin 10 → Fin 2 → ℝ
  | 0 => examplePtPPPP
  | 1 => examplePtPPPM
  | 2 => examplePtPMPP
  | 3 => examplePtPMPM
  | 4 => examplePtPMMP
  | 5 => examplePtPMMM
  | 6 => examplePtMMMM
  | 7 => examplePtMPMM
  | 8 => examplePtMPPM
  | 9 => examplePtMPPP

private lemma examplePtList_mem (i : Fin 10) : examplePtList i ∈ exampleRegionList i := by
  fin_cases i
  · exact mem_regionOfPoint_self examplePtPPPP_mem
  · exact mem_regionOfPoint_self examplePtPPPM_mem
  · exact mem_regionOfPoint_self examplePtPMPP_mem
  · exact mem_regionOfPoint_self examplePtPMPM_mem
  · exact mem_regionOfPoint_self examplePtPMMP_mem
  · exact mem_regionOfPoint_self examplePtPMMM_mem
  · exact mem_regionOfPoint_self examplePtMMMM_mem
  · exact mem_regionOfPoint_self examplePtMPMM_mem
  · exact mem_regionOfPoint_self examplePtMPPM_mem
  · exact mem_regionOfPoint_self examplePtMPPP_mem

/-- Exact enumeration: `exampleAffArrFinset` has `10` regions. -/
theorem card_region_exampleAffArr : Nat.card (Region exampleAffArrFinset) = 10 := by
  have hinj : Function.Injective exampleRegionList := by
    intro i j hij
    have hmem : examplePtList i ∈ exampleRegionList j := hij ▸ examplePtList_mem i
    fin_cases i <;> fin_cases j <;> first | rfl | (
      dsimp only [exampleRegionList, examplePtList] at hmem
      simp only [mem_exampleRegionPPPP_iff, mem_exampleRegionPPPM_iff, mem_exampleRegionPMPP_iff,
        mem_exampleRegionPMPM_iff, mem_exampleRegionPMMP_iff, mem_exampleRegionPMMM_iff,
        mem_exampleRegionMMMM_iff, mem_exampleRegionMPMM_iff, mem_exampleRegionMPPM_iff,
        mem_exampleRegionYellow_iff, examplePtPPPP, examplePtPPPM, examplePtPMPP, examplePtPMPM,
        examplePtPMMP, examplePtPMMM, examplePtMMMM, examplePtMPMM, examplePtMPPM,
        examplePtMPPP] at hmem
      norm_num at hmem)
  have hsurj : Function.Surjective exampleRegionList := by
    intro R
    obtain ⟨x, hx⟩ := R.nonempty
    have hcomp := mem_setAffineComplement_example_iff.mp (R.subset_setAffineComplement hx)
    have hR : ∀ i : Fin 10, x ∈ exampleRegionList i → exampleRegionList i = R := fun i hxi ↦
      (eq_regionOfPoint_of_mem hxi).trans (eq_regionOfPoint_of_mem hx).symm
    rcases lt_or_gt_of_ne hcomp.1 with hx0 | hx0 <;>
      rcases lt_or_gt_of_ne hcomp.2.1 with hx1 | hx1 <;>
      rcases lt_or_gt_of_ne hcomp.2.2.1 with hx2 | hx2 <;>
      rcases lt_or_gt_of_ne hcomp.2.2.2 with hx3 | hx3
    · exact ⟨6, hR 6 (mem_exampleRegionMMMM_iff.mpr ⟨hx0, hx1, hx2, hx3⟩)⟩
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact ⟨7, hR 7 (mem_exampleRegionMPMM_iff.mpr ⟨hx0, hx1, hx2, hx3⟩)⟩
    · exfalso; linarith
    · exact ⟨8, hR 8 (mem_exampleRegionMPPM_iff.mpr ⟨hx0, hx1, hx2, hx3⟩)⟩
    · exact ⟨9, hR 9 (mem_exampleRegionYellow_iff.mpr ⟨hx0, hx1, hx2, hx3⟩)⟩
    · exact ⟨5, hR 5 (mem_exampleRegionPMMM_iff.mpr ⟨hx0, hx1, hx2, hx3⟩)⟩
    · exact ⟨4, hR 4 (mem_exampleRegionPMMP_iff.mpr ⟨hx0, hx1, hx2, hx3⟩)⟩
    · exact ⟨3, hR 3 (mem_exampleRegionPMPM_iff.mpr ⟨hx0, hx1, hx2, hx3⟩)⟩
    · exact ⟨2, hR 2 (mem_exampleRegionPMPP_iff.mpr ⟨hx0, hx1, hx2, hx3⟩)⟩
    · exfalso; linarith
    · exfalso; linarith
    · exact ⟨1, hR 1 (mem_exampleRegionPPPM_iff.mpr ⟨hx0, hx1, hx2, hx3⟩)⟩
    · exact ⟨0, hR 0 (mem_exampleRegionPPPP_iff.mpr ⟨hx0, hx1, hx2, hx3⟩)⟩
  rw [← Nat.card_congr (Equiv.ofBijective exampleRegionList ⟨hinj, hsurj⟩), Nat.card_fin]

/-! ### 4. Step-by-Step `affPhiStep` Trace and All Ten `affRegionEquivNBC` Evaluations -/

private lemma isLoopless_cone_example {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (hg : ∀ e ∈ s, (g e).1 ≠ 0) :
    (linearArrSM (coneFun g) (coneIdx s)).toMatroid.Loopless := by
  rw [linearArrSM_toMatroid_eq, Matroid.loopless_iff_forall_not_isLoop]
  intro u hu hloop
  rw [Matroid.vectorMatroid_ground] at hu
  rw [← Matroid.singleton_isCircuit] at hloop
  refine hloop.not_indep ((Matroid.vectorMatroid_indep_iff_linearIndepOn).mpr
    ⟨singleton_subset_iff.mpr hu, linearIndepOn_iff'.mpr fun t c hts hsum x hxt ↦ ?_⟩)
  have hxu : x = u := hts hxt; subst hxu; by_contra hcx
  apply coneFun_ne_zero g s hg x hu
  rw [Finset.sum_eq_single x (fun y hyt hyx ↦ absurd (hts hyt) hyx)
    fun hx ↦ absurd hxt hx] at hsum
  exact (smul_eq_zero.mp hsum).resolve_left hcx

private lemma linearPhiPrefixEquiv_congr_idx_ex {W α : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [LinearOrder α] (f : α → Module.Dual ℝ W)
    (s : Finset α) {a b : ℕ} (hab : a = b) (ha : a ≤ s.card) (hb : b ≤ s.card)
    (p : LinearPairingDomain f s 0) :
    (linearPhiPrefixEquiv f s a ha p).1 = (linearPhiPrefixEquiv f s b hb p).1 := by
  subst hab; rfl

private lemma affRegionEquivNBC_fst_eq {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [LinearOrder ι] (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) (R : Region (affineArrFinset g s hg)) :
    (affRegionEquivNBC g s hg R : Set ι) =
      (affPhiPrefixEquiv g s s.card le_rfl ((affPairingZeroEquivRegion g s hg).symm R)).1.1 := by
  classical
  let f_c := coneFun g
  let s_c := coneIdx s
  let hf_c := coneFun_ne_zero g s hg
  let R_c := (affineRegionEquivConeRegion g s hg R).1
  let p₀ := (affPairingZeroEquivRegion g s hg).symm R
  let q₀ := (linearPairingZeroEquivRegion f_c s_c hf_c).symm R_c
  have : (linearArrSM f_c s_c).toMatroid.Loopless := isLoopless_cone_example g s hg
  have hpq₀ : ⟨affToConePairing p₀.1, affToConePairing_mem (Nat.zero_le s.card) p₀.2⟩ = q₀ :=
    Subtype.ext (by
      change affToConePairing p₀.1 = q₀.1
      rw [affPairingZeroEquivRegion_symm_apply, affToConePairing_apply, Set.image_empty,
        linearPairingZeroEquivRegion_symm_apply, coe_affineRegionEquivConeRegion])
  have hcomm := affToConePairing_affPhiPrefixEquiv g s s.card le_rfl p₀
  rw [hpq₀] at hcomm
  let sM := (linearArrSM f_c s_c).toMatroid.ground_finite.toFinset
  have hsM_eq : sM = s_c :=
    Finset.coe_injective (by rw [Set.Finite.coe_toFinset, linearArrOM_ground])
  have htau0 : tauEquiv f_c s_c 0 q₀ =
      acyclicEquivPairingZero (linearArrOM f_c s_c) (linearArrOM_ground f_c s_c).symm
        (regionEquivAcyclic f_c s_c hf_c R_c) :=
    Subtype.ext (by
      rw [tauEquiv_apply, linearPairingZeroEquivRegion_symm_apply, tauMap_apply, orderPrefix_zero,
        Set.sdiff_empty, acyclicEquivPairingZero_apply, regionEquivAcyclic_apply,
        regionSignSubset_def])
  have hsM_subst : ∀ (t : Finset (WithTop ι))
      (ht : (t : Set (WithTop ι)) = (linearArrSM f_c s_c).toMatroid.E) (_ : t = s_c),
      (psiPrefixEquiv (linearArrOM f_c s_c) ht t.card le_rfl
        (acyclicEquivPairingZero (linearArrOM f_c s_c) ht
          (regionEquivAcyclic f_c s_c hf_c R_c))).1.1 =
      (psiPrefixEquiv (linearArrOM f_c s_c) (linearArrOM_ground f_c s_c).symm s_c.card le_rfl
        (acyclicEquivPairingZero (linearArrOM f_c s_c) (linearArrOM_ground f_c s_c).symm
          (regionEquivAcyclic f_c s_c hf_c R_c))).1.1 := by
    rintro t ht rfl; rfl
  have hlin : (linearRegionEquivNBC f_c s_c hf_c R_c : Set (WithTop ι)) =
      (linearPhiPrefixEquiv f_c s_c s_c.card le_rfl q₀).1.1 := by
    rw [linearRegionEquivNBC_eq_trans, acyclicReorientationsEquivNBC_apply_of_loopless,
      pairingCardEquivNBC_apply,
      hsM_subst sM (linearArrSM f_c s_c).toMatroid.ground_finite.coe_toFinset hsM_eq,
      ← htau0, ← tauEquiv_linearPhiPrefixEquiv f_c s_c s_c.card le_rfl q₀, tauEquiv_apply,
      tauMap_fst]
  have hk_lt : s.card < s_c.card := (card_coneIdx s).ge
  have hcongr : (linearPhiPrefixEquiv f_c s_c s_c.card le_rfl q₀).1 =
      linearPhiStep f_c s_c hk_lt
        (linearPhiPrefixEquiv f_c s_c s.card (Nat.le_of_lt hk_lt) q₀).1 := by
    rw [linearPhiPrefixEquiv_congr_idx_ex f_c s_c (card_coneIdx s) le_rfl hk_lt q₀,
      linearPhiPrefixEquiv_succ, linearPhiStepEquiv_apply]
  have hstep_pre : ((↑) : ι → WithTop ι) ⁻¹'
      (linearPhiPrefixEquiv f_c s_c s_c.card le_rfl q₀).1.1 =
      ((↑) : ι → WithTop ι) ⁻¹'
        (linearPhiPrefixEquiv f_c s_c s.card (Nat.le_of_lt hk_lt) q₀).1.1 := by
    rw [hcongr, linearPhiStep_def]
    let pm := linearPhiPrefixEquiv f_c s_c s.card (Nat.le_of_lt hk_lt) q₀
    change ((↑) : ι → WithTop ι) ⁻¹' (if pm.1.2 ⊆ _ then if pm.1.2 = _ then pm.1 else
      (insert (orderElem s_c hk_lt) pm.1.1, _) else (pm.1.1, _)).1 =
      ((↑) : ι → WithTop ι) ⁻¹' pm.1.1
    split_ifs
    · rfl
    · rw [orderElem_coneIdx_card s]; ext e; simp [WithTop.coe_ne_top]
    · rfl
  rw [affRegionEquivNBC_eq_byConing, affineRegionEquivNBCByConing_apply]
  change ((↑) : ι → WithTop ι) ⁻¹'
      (linearRegionEquivNBC f_c s_c hf_c R_c : Set (WithTop ι)) = _
  rw [hlin, hstep_pre, ← hcomm, affToConePairing_fst]
  dsimp only [p₀]; ext e; simp

private lemma orderEmbOfFin_univ_val (i : Fin (Finset.univ : Finset (Fin 4)).card) :
    ((Finset.univ : Finset (Fin 4)).orderEmbOfFin rfl i).1 = i.1 := by
  let f := (Finset.univ : Finset (Fin 4)).orderEmbOfFin rfl
  have hc : (Finset.univ : Finset (Fin 4)).card = 4 := Finset.card_fin 4
  let g (k : Fin 4) : ℕ := (f (k.cast hc.symm)).1
  have h01 : g 0 < g 1 := f.strictMono (Fin.lt_def.mpr (by simp only [Fin.val_cast]; decide))
  have h12 : g 1 < g 2 := f.strictMono (Fin.lt_def.mpr (by simp only [Fin.val_cast]; decide))
  have h23 : g 2 < g 3 := f.strictMono (Fin.lt_def.mpr (by simp only [Fin.val_cast]; decide))
  have h3 : g 3 < 4 := (f ((3 : Fin 4).cast hc.symm)).isLt
  rcases i with ⟨i, hi⟩; have hi4 : i < 4 := by omega
  interval_cases i <;> [change g 0 = 0; change g 1 = 1; change g 2 = 2; change g 3 = 3] <;> omega

private lemma orderElem_univ_eq {k : ℕ} (hk : k < (Finset.univ : Finset (Fin 4)).card)
    {e : Fin 4} (he : k = e.1) : orderElem (Finset.univ : Finset (Fin 4)) hk = e := by
  rw [orderElem_def]; exact Fin.ext ((orderEmbOfFin_univ_val _).trans he)

private lemma mem_orderPrefix_univ_iff {k : ℕ} {x : Fin 4} :
    x ∈ orderPrefix (Finset.univ : Finset (Fin 4)) k ↔ x.1 < k := by
  rw [orderPrefix_def]; have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := Finset.card_fin 4
  exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ (orderEmbOfFin_univ_val i).symm ▸ hi,
    fun hx ↦ ⟨⟨x.1, by omega⟩, hx, Fin.ext (orderEmbOfFin_univ_val ⟨x.1, by omega⟩)⟩⟩

private lemma affPairingDomain_zero_mem (R : Region exampleAffArrFinset) :
    (∅, (R : Set (Fin 2 → ℝ))) ∈ AffPairingDomain exampleAffArr Finset.univ 0 := by
  let R' : Region (affineArrFinset exampleAffArr Finset.univ exampleAffArr_ne_zero) := R
  have hp := ((affPairingZeroEquivRegion exampleAffArr Finset.univ
    exampleAffArr_ne_zero).symm R').2
  rwa [affPairingZeroEquivRegion_symm_apply] at hp

private def affChamber (B : Set (Fin 4)) (m : ℕ) (x₀ : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x ∈ affInter exampleAffArr B |
    ∀ i : Fin 4, m ≤ i.1 →
      ((exampleAffArr i).2 < (exampleAffArr i).1 x₀ →
        (exampleAffArr i).2 < (exampleAffArr i).1 x) ∧
      ((exampleAffArr i).1 x₀ < (exampleAffArr i).2 →
        (exampleAffArr i).1 x < (exampleAffArr i).2)}

private lemma mem_affChamber_self {B : Set (Fin 4)} {m : ℕ} {x₀ : Fin 2 → ℝ}
    (hx₀ : x₀ ∈ affInter exampleAffArr B) : x₀ ∈ affChamber B m x₀ :=
  ⟨hx₀, fun _ _ ↦ ⟨id, id⟩⟩

private lemma region_eq_affChamber_zero {x₀ : Fin 2 → ℝ}
    (hx₀ : x₀ ∈ setAffineComplement exampleAffArrFinset) :
    (regionOfPoint hx₀ : Set (Fin 2 → ℝ)) = affChamber ∅ 0 x₀ := by
  have hx₀' : x₀ ∈ affContractComplement exampleAffArr Finset.univ
      ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) ∅ := by
    rwa [affContractComplement_zero exampleAffArr Finset.univ exampleAffArr_ne_zero,
      ← exampleAffArrFinset_def]
  rw [coe_regionOfPoint, exampleAffArrFinset_def,
    ← affContractComplement_zero exampleAffArr Finset.univ exampleAffArr_ne_zero,
    connectedComponentIn_affContractComplement_eq _ _ hx₀']
  ext x
  simp only [affChamber, affInter_empty, mem_ofPred_eq, mem_univ, true_and, Finset.mem_coe,
    Finset.mem_univ, not_univ_subset_affHyperplane_ex, not_false_eq_true, true_implies,
    Nat.zero_le]

private lemma affUniqueNextRegion_eq_affChamber {k : ℕ}
    (hk : k < (Finset.univ : Finset (Fin 4)).card) {B : Set (Fin 4)} {Δ : Set (Fin 2 → ℝ)}
    (hp : (B, Δ) ∈ AffPairingDomain exampleAffArr Finset.univ k)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ Δ) :
    affUniqueNextRegion exampleAffArr Finset.univ hk B Δ = affChamber B (k + 1) x₀ := by
  obtain ⟨hBk, hNBC, _, _⟩ := mem_affPairingDomain_iff.mp hp
  have hBk1 : B ⊆ orderPrefix (Finset.univ : Finset (Fin 4)) (k + 1) :=
    hBk.trans (orderPrefix_mono (Nat.le_succ k))
  obtain ⟨⟨R', hR'_sub, _⟩, hnext_eq⟩ := existsUnique_affNextRegion hk hp
  have hx₀_R' : x₀ ∈ R' := hR'_sub hx₀
  have hx₀_comp := R'.subset_affContractComplement hx₀_R'
  rw [hnext_eq R' hR'_sub, eq_affContractRegionOfPoint_of_mem hx₀_R',
    coe_affContractRegionOfPoint, connectedComponentIn_affContractComplement_eq _ _ hx₀_comp]
  ext x
  simp only [affChamber, mem_ofPred_eq, mem_sdiff, Finset.mem_coe, Finset.mem_univ,
    true_and, mem_orderPrefix_univ_iff, not_lt]
  refine and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ ?_
  have hnot : ¬ affInter exampleAffArr B ⊆ affHyperplane exampleAffArr i :=
    not_affInter_subset_affHyperplane_of_isAffineNBC hBk1 hNBC
      ⟨Finset.mem_univ i, by rw [mem_orderPrefix_univ_iff]; omega⟩
  exact ⟨fun h ↦ h hnot, fun h _ ↦ h⟩

private lemma affChamber_inter_hyperplane {B : Set (Fin 4)} {k : ℕ} {e : Fin 4}
    {x₀ x₁ : Fin 2 → ℝ}
    (hx₀_ne : ∀ i : Fin 4, k + 1 ≤ i.1 → (exampleAffArr i).1 x₀ ≠ (exampleAffArr i).2)
    (hx₁ : x₁ ∈ affChamber B (k + 1) x₀) :
    affChamber B (k + 1) x₀ ∩ affHyperplane exampleAffArr e =
      affChamber (insert e B) (k + 1) x₁ := by
  ext x
  simp only [affChamber, mem_inter_iff, mem_ofPred_eq, affInter_insert]
  constructor
  · rintro ⟨⟨hxB, hxs⟩, hxH⟩
    refine ⟨⟨hxH, hxB⟩, fun i hi ↦ ?_⟩
    have h01 := hxs i hi
    have h10 := hx₁.2 i hi
    constructor
    · intro hlt1
      rcases lt_or_gt_of_ne (hx₀_ne i hi) with hlt0 | hgt0
      · exact absurd hlt1 (lt_asymm (h10.2 hlt0))
      · exact h01.1 hgt0
    · intro hgt1
      rcases lt_or_gt_of_ne (hx₀_ne i hi) with hlt0 | hgt0
      · exact h01.2 hlt0
      · exact absurd hgt1 (lt_asymm (h10.1 hgt0))
  · rintro ⟨⟨hxH, hxB⟩, hxs⟩
    refine ⟨⟨hxB, fun i hi ↦ ?_⟩, hxH⟩
    have h01 := hxs i hi
    have h10 := hx₁.2 i hi
    exact ⟨fun hgt0 ↦ h01.1 (h10.1 hgt0), fun hlt0 ↦ h01.2 (h10.2 hlt0)⟩

private lemma phiStep_chamber_neg (k : ℕ) (e : Fin 4)
    (hk : k < (Finset.univ : Finset (Fin 4)).card) (he : k = e.1)
    {B : Set (Fin 4)} {x₀ : Fin 2 → ℝ}
    (hp : (B, affChamber B k x₀) ∈ AffPairingDomain exampleAffArr Finset.univ k)
    (hx₀ : x₀ ∈ affInter exampleAffArr B)
    (hneg : (exampleAffArr e).1 x₀ < (exampleAffArr e).2) :
    affPhiStep exampleAffArr Finset.univ hk (B, affChamber B k x₀) =
      (B, affChamber B (k + 1) x₀) := by
  have hoe := orderElem_univ_eq hk he
  have hx₀_mem : x₀ ∈ affChamber B k x₀ := mem_affChamber_self hx₀
  have hsub : affChamber B k x₀ ⊆ affHalfspaceNeg exampleAffArr (orderElem Finset.univ hk) := by
    rw [hoe]; intro x hx; exact mem_affHalfspaceNeg_iff.mpr ((hx.2 e (by omega)).2 hneg)
  rw [affPhiStep_of_neg exampleAffArr Finset.univ hk B (affChamber B k x₀) ⟨x₀, hx₀_mem⟩ hsub,
    affUniqueNextRegion_eq_affChamber hk hp hx₀_mem]

private lemma phiStep_chamber_pos_eq (k : ℕ) (e : Fin 4)
    (hk : k < (Finset.univ : Finset (Fin 4)).card) (he : k = e.1)
    {B : Set (Fin 4)} {x₀ : Fin 2 → ℝ}
    (hp : (B, affChamber B k x₀) ∈ AffPairingDomain exampleAffArr Finset.univ k)
    (hx₀ : x₀ ∈ affInter exampleAffArr B)
    (hpos : (exampleAffArr e).2 < (exampleAffArr e).1 x₀)
    (heq : ∀ x ∈ affChamber B (k + 1) x₀, (exampleAffArr e).2 < (exampleAffArr e).1 x) :
    affPhiStep exampleAffArr Finset.univ hk (B, affChamber B k x₀) =
      (B, affChamber B (k + 1) x₀) := by
  have hoe := orderElem_univ_eq hk he
  have hx₀_mem : x₀ ∈ affChamber B k x₀ := mem_affChamber_self hx₀
  have hsub : affChamber B k x₀ ⊆ affHalfspacePos exampleAffArr (orderElem Finset.univ hk) := by
    rw [hoe]; intro x hx; exact mem_affHalfspacePos_iff.mpr ((hx.2 e (by omega)).1 hpos)
  have hchamber_eq : affChamber B k x₀ = affChamber B (k + 1) x₀ := by
    refine Subset.antisymm (fun x hx ↦ ⟨hx.1, fun i hi ↦ hx.2 i (by omega)⟩) (fun x hx ↦ ?_)
    refine ⟨hx.1, fun i hi ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hi_gt | hi_eq
    · exact hx.2 i (by omega)
    · have hie : i = e := Fin.ext (by omega)
      subst hie
      exact ⟨fun _ ↦ heq x hx, fun hlt ↦ absurd hlt (lt_asymm hpos)⟩
  have hnext : affChamber B k x₀ =
      affUniqueNextRegion exampleAffArr Finset.univ hk B (affChamber B k x₀) :=
    hchamber_eq.trans (affUniqueNextRegion_eq_affChamber hk hp hx₀_mem).symm
  rw [affPhiStep_of_pos_of_eq exampleAffArr Finset.univ hk B (affChamber B k x₀) hsub hnext,
    hchamber_eq]

private lemma phiStep_chamber_pos_ne (k : ℕ) (e : Fin 4)
    (hk : k < (Finset.univ : Finset (Fin 4)).card) (he : k = e.1)
    {B : Set (Fin 4)} {x₀ x₁ : Fin 2 → ℝ}
    (hp : (B, affChamber B k x₀) ∈ AffPairingDomain exampleAffArr Finset.univ k)
    (hx₀ : x₀ ∈ affInter exampleAffArr B)
    (hpos : (exampleAffArr e).2 < (exampleAffArr e).1 x₀)
    (hx₁ : x₁ ∈ affChamber B (k + 1) x₀)
    (hx₁H : x₁ ∈ affHyperplane exampleAffArr e) :
    affPhiStep exampleAffArr Finset.univ hk (B, affChamber B k x₀) =
      (insert e B, affChamber (insert e B) (k + 1) x₁) := by
  have hoe := orderElem_univ_eq hk he
  have hx₀_mem : x₀ ∈ affChamber B k x₀ := mem_affChamber_self hx₀
  have hsub : affChamber B k x₀ ⊆ affHalfspacePos exampleAffArr (orderElem Finset.univ hk) := by
    rw [hoe]; intro x hx; exact mem_affHalfspacePos_iff.mpr ((hx.2 e (by omega)).1 hpos)
  have hnext := affUniqueNextRegion_eq_affChamber hk hp hx₀_mem
  have hne : affChamber B k x₀ ≠
      affUniqueNextRegion exampleAffArr Finset.univ hk B (affChamber B k x₀) := by
    intro heq
    have hx₁_k : x₁ ∈ affChamber B k x₀ := heq ▸ hnext ▸ hx₁
    have hlt := mem_affHalfspacePos_iff.mp (hsub hx₁_k)
    rw [hoe] at hlt
    exact hlt.ne' (mem_affHyperplane_iff.mp hx₁H)
  have hp' := mem_affPairingDomain_iff.mp hp
  change B ⊆ orderPrefix Finset.univ k ∧ IsAffineNBC exampleAffArr Finset.univ B ∧
    ∃ R : AffContractRegion exampleAffArr Finset.univ
      (((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) \ orderPrefix Finset.univ k) B,
      affChamber B k x₀ = (R : Set (Fin 2 → ℝ)) at hp'
  obtain ⟨hBk, hNBC, R, hR⟩ := hp'
  have hx₀_ne : ∀ i : Fin 4, k + 1 ≤ i.1 → (exampleAffArr i).1 x₀ ≠ (exampleAffArr i).2 := by
    intro i hi
    have hx₀R : x₀ ∈ R := SetLike.mem_coe.mp (hR ▸ hx₀_mem)
    have hnot : ¬ affInter exampleAffArr B ⊆ affHyperplane exampleAffArr i :=
      not_affInter_subset_affHyperplane_of_isAffineNBC hBk hNBC
        ⟨Finset.mem_univ i, by rw [mem_orderPrefix_univ_iff]; omega⟩
    exact mem_affHyperplane_iff.not.mp ((mem_affContractComplement_iff.mp
      (R.subset_affContractComplement hx₀R)).2 i (Finset.mem_univ i)
      ⟨Finset.mem_univ i, by rw [mem_orderPrefix_univ_iff]; omega⟩ hnot)
  rw [affPhiStep_of_pos_of_ne exampleAffArr Finset.univ hk B (affChamber B k x₀) hsub hne,
    hoe, hnext, affChamber_inter_hyperplane hx₀_ne hx₁]

private lemma affRegionEquivNBC_of_trace (R : Region exampleAffArrFinset)
    {p₁ p₂ p₃ p₄ : Set (Fin 4) × Set (Fin 2 → ℝ)}
    (h0 : affPhiStep exampleAffArr Finset.univ (k := 0) (by decide) (∅, (R : Set _)) = p₁)
    (h1 : affPhiStep exampleAffArr Finset.univ (k := 1) (by decide) p₁ = p₂)
    (h2 : affPhiStep exampleAffArr Finset.univ (k := 2) (by decide) p₂ = p₃)
    (h3 : affPhiStep exampleAffArr Finset.univ (k := 3) (by decide) p₃ = p₄) :
    (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero R).1 = p₄.1 := by
  let R' : Region (affineArrFinset exampleAffArr Finset.univ exampleAffArr_ne_zero) := R
  have h0' : affPhiStep exampleAffArr Finset.univ (k := 0) (by decide) (∅, (R' : Set _)) = p₁ :=
    h0
  change (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero R').1 = p₄.1
  rw [affRegionEquivNBC_fst_eq]
  have hp : ∀ (n : ℕ) (hn : n ≤ (Finset.univ : Finset (Fin 4)).card), n = 4 →
      (affPhiPrefixEquiv exampleAffArr Finset.univ n hn
        ((affPairingZeroEquivRegion exampleAffArr Finset.univ
          exampleAffArr_ne_zero).symm R')).1 = p₄ := by
    rintro n hn rfl
    rw [affPhiPrefixEquiv_succ, affPhiStepEquiv_apply,
      affPhiPrefixEquiv_succ, affPhiStepEquiv_apply,
      affPhiPrefixEquiv_succ, affPhiStepEquiv_apply,
      affPhiPrefixEquiv_succ, affPhiStepEquiv_apply,
      affPhiPrefixEquiv_zero, affPairingZeroEquivRegion_symm_apply, h0', h1, h2, h3]
  exact congrArg Prod.fst (hp 4 le_rfl rfl)

private lemma affRegionEquivNBC_of_chamber_trace {x₀ : Fin 2 → ℝ}
    (hx₀ : x₀ ∈ setAffineComplement exampleAffArrFinset)
    (B₁ B₂ B₃ : Set (Fin 4)) (x₁ x₂ x₃ x₄ : Fin 2 → ℝ) {B₄ : Set (Fin 4)}
    (h0 : (∅, affChamber ∅ 0 x₀) ∈ AffPairingDomain exampleAffArr Finset.univ 0 →
      affPhiStep exampleAffArr Finset.univ (k := 0) (by decide) (∅, affChamber ∅ 0 x₀) =
        (B₁, affChamber B₁ 1 x₁))
    (h1 : (B₁, affChamber B₁ 1 x₁) ∈ AffPairingDomain exampleAffArr Finset.univ 1 →
      affPhiStep exampleAffArr Finset.univ (k := 1) (by decide) (B₁, affChamber B₁ 1 x₁) =
        (B₂, affChamber B₂ 2 x₂))
    (h2 : (B₂, affChamber B₂ 2 x₂) ∈ AffPairingDomain exampleAffArr Finset.univ 2 →
      affPhiStep exampleAffArr Finset.univ (k := 2) (by decide) (B₂, affChamber B₂ 2 x₂) =
        (B₃, affChamber B₃ 3 x₃))
    (h3 : (B₃, affChamber B₃ 3 x₃) ∈ AffPairingDomain exampleAffArr Finset.univ 3 →
      affPhiStep exampleAffArr Finset.univ (k := 3) (by decide) (B₃, affChamber B₃ 3 x₃) =
        (B₄, affChamber B₄ 4 x₄)) :
    (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero (regionOfPoint hx₀)).1 =
      B₄ := by
  have hp₀ := affPairingDomain_zero_mem (regionOfPoint hx₀)
  rw [region_eq_affChamber_zero hx₀] at hp₀
  have h0' : affPhiStep exampleAffArr Finset.univ (k := 0) (by decide)
      (∅, (regionOfPoint hx₀ : Set _)) = (B₁, affChamber B₁ 1 x₁) := by
    rw [region_eq_affChamber_zero hx₀]; exact h0 hp₀
  have hp₁ : (B₁, affChamber B₁ 1 x₁) ∈ AffPairingDomain exampleAffArr Finset.univ 1 :=
    h0 hp₀ ▸ affPhiStep_mem exampleAffArr Finset.univ (k := 0) (by decide) hp₀
  have h1' := h1 hp₁
  have hp₂ : (B₂, affChamber B₂ 2 x₂) ∈ AffPairingDomain exampleAffArr Finset.univ 2 :=
    h1' ▸ affPhiStep_mem exampleAffArr Finset.univ (k := 1) (by decide) hp₁
  have h2' := h2 hp₂
  have hp₃ : (B₃, affChamber B₃ 3 x₃) ∈ AffPairingDomain exampleAffArr Finset.univ 3 :=
    h2' ▸ affPhiStep_mem exampleAffArr Finset.univ (k := 2) (by decide) hp₂
  exact affRegionEquivNBC_of_trace (regionOfPoint hx₀) h0' h1' h2' (h3 hp₃)

/-- The intermediate open region `Δ₁' = H₂⁺ ∩ H₃⁺ ∩ H₄⁺` after processing `H₁` on
`exampleRegionYellow`. -/
def exampleDelta1' : Set (Fin 2 → ℝ) :=
  affHalfspacePos exampleAffArr 1 ∩ affHalfspacePos exampleAffArr 2 ∩
    affHalfspacePos exampleAffArr 3

lemma exampleDelta1'_def :
    exampleDelta1' = affHalfspacePos exampleAffArr 1 ∩ affHalfspacePos exampleAffArr 2 ∩
      affHalfspacePos exampleAffArr 3 := by rfl

/-- The intermediate open region `Δ₂' = H₃⁺ ∩ H₄⁺` after processing `H₂` on
`exampleRegionYellow`. -/
def exampleDelta2' : Set (Fin 2 → ℝ) :=
  affHalfspacePos exampleAffArr 2 ∩ affHalfspacePos exampleAffArr 3

lemma exampleDelta2'_def :
    exampleDelta2' = affHalfspacePos exampleAffArr 2 ∩ affHalfspacePos exampleAffArr 3 := by rfl

private lemma yellow_delta1'_eq : affChamber ∅ 1 ![3, -1] = exampleDelta1' := by
  ext x
  simp only [affChamber, affInter_empty, mem_ofPred_eq, mem_univ, true_and, exampleDelta1'_def,
    mem_inter_iff, mem_affHalfspacePos_iff]
  refine ⟨fun h ↦ ⟨⟨(h 1 (by decide)).1 (by simp; norm_num),
    (h 2 (by decide)).1 (by simp)⟩,
    (h 3 (by decide)).1 (by simp; norm_num)⟩, fun ⟨⟨h1, h2⟩, h3⟩ i hi ↦ ?_⟩
  fin_cases i
  · simp at hi
  · exact ⟨fun _ ↦ h1, fun hlt ↦ by simp at hlt; norm_num at hlt⟩
  · exact ⟨fun _ ↦ h2, fun hlt ↦ by simp at hlt; norm_num at hlt⟩
  · exact ⟨fun _ ↦ h3, fun hlt ↦ by simp at hlt; norm_num at hlt⟩

private lemma yellow_delta2'_eq :
    affChamber {1} 2 ![1, 1] = exampleDelta2' ∩ affHyperplane exampleAffArr 1 := by
  ext x
  simp only [affChamber, mem_ofPred_eq, mem_affInter_iff, mem_singleton_iff, forall_eq,
    exampleDelta2'_def, mem_inter_iff, mem_affHalfspacePos_iff, mem_affHyperplane_iff]
  refine ⟨fun ⟨h1, h⟩ ↦ ⟨⟨(h 2 (by decide)).1 (by simp),
    (h 3 (by decide)).1 (by simp)⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ ↦ ⟨h1, fun i hi ↦ ?_⟩⟩
  fin_cases i
  · simp at hi
  · simp at hi
  · exact ⟨fun _ ↦ h2, fun hlt ↦ by simp at hlt; norm_num at hlt⟩
  · exact ⟨fun _ ↦ h3, fun hlt ↦ by simp at hlt; norm_num at hlt⟩

private lemma yellow_delta3'_eq :
    affChamber {1} 3 ![1, 1] = exampleDelta2' ∩ affHyperplane exampleAffArr 1 := by
  ext x
  simp only [affChamber, mem_ofPred_eq, mem_affInter_iff, mem_singleton_iff, forall_eq,
    exampleDelta2'_def, mem_inter_iff, mem_affHalfspacePos_iff, mem_affHyperplane_iff]
  constructor
  · rintro ⟨h1, h3⟩
    have h3' := (h3 3 (by decide)).1 (by simp)
    simp only [exampleAffArr_one, exampleAffArr_three, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.proj_apply] at h1 h3'
    exact ⟨⟨by simp; linarith, h3'⟩, h1⟩
  · rintro ⟨⟨_, h3⟩, h1⟩
    refine ⟨h1, fun i hi ↦ ?_⟩
    fin_cases i
    · simp at hi
    · simp at hi
    · simp at hi
    · exact ⟨fun _ ↦ h3, fun hlt ↦ by simp at hlt; norm_num at hlt⟩

private lemma yellow_step1 :
    affPhiStep exampleAffArr Finset.univ (k := 0) (by decide)
        (∅, (exampleRegionYellow : Set (Fin 2 → ℝ))) =
      (∅, exampleDelta1') := by
  have hp₀ := affPairingDomain_zero_mem exampleRegionYellow
  rw [exampleRegionYellow, region_eq_affChamber_zero examplePtMPPP_mem] at hp₀ ⊢
  dsimp only [examplePtMPPP] at hp₀ ⊢
  rw [← yellow_delta1'_eq]
  exact phiStep_chamber_neg 0 0 (by decide) rfl hp₀ (by simp) (by simp)

private lemma yellow_step2 :
    affPhiStep exampleAffArr Finset.univ (k := 1) (by decide) (∅, exampleDelta1') =
      ({1}, exampleDelta2' ∩ affHyperplane exampleAffArr 1) := by
  have hp₁ : (∅, affChamber ∅ 1 ![3, -1]) ∈ AffPairingDomain exampleAffArr Finset.univ 1 := by
    rw [yellow_delta1'_eq, ← yellow_step1]
    exact affPhiStep_mem exampleAffArr Finset.univ (k := 0) (by decide)
      (affPairingDomain_zero_mem exampleRegionYellow)
  rw [← yellow_delta1'_eq, ← yellow_delta2'_eq]
  simpa using phiStep_chamber_pos_ne 1 1 (by decide) rfl hp₁ (by simp) (by simp; norm_num)
    ⟨by simp, fun i hi ↦ by (fin_cases i <;> simp at hi ⊢); norm_num⟩ (by simp)

private lemma yellow_step3 :
    affPhiStep exampleAffArr Finset.univ (k := 2) (by decide)
        ({1}, exampleDelta2' ∩ affHyperplane exampleAffArr 1) =
      ({1}, exampleDelta2' ∩ affHyperplane exampleAffArr 1) := by
  have hp₁ : (∅, exampleDelta1') ∈ AffPairingDomain exampleAffArr Finset.univ 1 := by
    rw [← yellow_step1]
    exact affPhiStep_mem exampleAffArr Finset.univ (k := 0) (by decide)
      (affPairingDomain_zero_mem exampleRegionYellow)
  have hp₂ : ({1}, affChamber {1} 2 ![1, 1]) ∈ AffPairingDomain exampleAffArr Finset.univ 2 := by
    rw [yellow_delta2'_eq, ← yellow_step2]
    exact affPhiStep_mem exampleAffArr Finset.univ (k := 1) (by decide) hp₁
  have h3 : affPhiStep exampleAffArr Finset.univ (k := 2) (by decide)
      ({1}, affChamber {1} 2 ![1, 1]) = ({1}, affChamber {1} 3 ![1, 1]) := by
    refine phiStep_chamber_pos_eq 2 2 (by decide) rfl hp₂ (by simp) (by simp) fun x hx ↦ ?_
    have h1 : x 0 - x 1 = 0 := by simpa using mem_affInter_iff.mp hx.1 1 (by simp)
    have h3' := (hx.2 3 (by decide)).1 (by simp)
    simp at h3' ⊢; linarith
  rwa [yellow_delta2'_eq, yellow_delta3'_eq] at h3

private lemma yellow_step4 :
    affPhiStep exampleAffArr Finset.univ (k := 3) (by decide)
        ({1}, exampleDelta2' ∩ affHyperplane exampleAffArr 1) =
      ({1, 3}, {![1 / 2, 1 / 2]}) := by
  have hp₁ : (∅, exampleDelta1') ∈ AffPairingDomain exampleAffArr Finset.univ 1 := by
    rw [← yellow_step1]
    exact affPhiStep_mem exampleAffArr Finset.univ (k := 0) (by decide)
      (affPairingDomain_zero_mem exampleRegionYellow)
  have hp₂ : ({1}, exampleDelta2' ∩ affHyperplane exampleAffArr 1) ∈
      AffPairingDomain exampleAffArr Finset.univ 2 := by
    rw [← yellow_step2]; exact affPhiStep_mem exampleAffArr Finset.univ (k := 1) (by decide) hp₁
  have hp₃ : ({1}, affChamber {1} 3 ![1, 1]) ∈ AffPairingDomain exampleAffArr Finset.univ 3 := by
    rw [yellow_delta3'_eq, ← yellow_step3]
    exact affPhiStep_mem exampleAffArr Finset.univ (k := 2) (by decide) hp₂
  rw [← yellow_delta3'_eq]
  have h4 := phiStep_chamber_pos_ne (x₁ := ![1 / 2, 1 / 2]) 3 3 (by decide) rfl hp₃
    (by simp) (by simp) ⟨by simp, fun i hi ↦ by have := i.isLt; omega⟩ (by simp; norm_num)
  rw [h4, Set.pair_comm]
  congr 1
  ext x
  simp only [affChamber, mem_ofPred_eq, mem_affInter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, _⟩
    have h1 : x 0 - x 1 = 0 := by simpa using hx 1 (Or.inl rfl)
    have h3 : x 0 + x 1 = 1 := by simpa using hx 3 (Or.inr rfl)
    ext i; fin_cases i <;> simp <;> linarith
  · rintro rfl
    exact ⟨fun e he ↦ by (rcases he with rfl | rfl <;> simp); norm_num,
      fun i hi ↦ by have := i.isLt; omega⟩

/-- Complete four-step `affPhiStep` trace on the yellow region `exampleRegionYellow`. -/
theorem affPhiStep_trace_yellow :
    affPhiStep exampleAffArr Finset.univ (k := 0) (by decide)
        (∅, (exampleRegionYellow : Set (Fin 2 → ℝ))) =
      (∅, exampleDelta1') ∧
    affPhiStep exampleAffArr Finset.univ (k := 1) (by decide) (∅, exampleDelta1') =
      ({1}, exampleDelta2' ∩ affHyperplane exampleAffArr 1) ∧
    affPhiStep exampleAffArr Finset.univ (k := 2) (by decide)
        ({1}, exampleDelta2' ∩ affHyperplane exampleAffArr 1) =
      ({1}, exampleDelta2' ∩ affHyperplane exampleAffArr 1) ∧
    affPhiStep exampleAffArr Finset.univ (k := 3) (by decide)
        ({1}, exampleDelta2' ∩ affHyperplane exampleAffArr 1) =
      ({1, 3}, {![1 / 2, 1 / 2]}) :=
  ⟨yellow_step1, yellow_step2, yellow_step3, yellow_step4⟩

/-- Evaluation of `affRegionEquivNBC` on `exampleRegionYellow` (`(-,+,+,+) ↦ {1, 3}`). -/
theorem affRegionEquivNBC_example_yellow :
    (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero exampleRegionYellow).1 =
      {1, 3} :=
  affRegionEquivNBC_of_trace exampleRegionYellow
    yellow_step1 yellow_step2 yellow_step3 yellow_step4

/-- Evaluation of `affRegionEquivNBC` on `exampleRegionPPPP` (`(+,+,+,+) ↦ {0, 3}`). -/
theorem affRegionEquivNBC_example_PPPP :
    (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero exampleRegionPPPP).1 =
      {0, 3} := by
  change (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero
    (regionOfPoint (x := ![2, 1]) examplePtPPPP_mem)).1 = {0, 3}
  refine affRegionEquivNBC_of_chamber_trace (x₀ := ![2, 1]) examplePtPPPP_mem
    {0} {0} {0} ![2, 0] ![2, 0] ![2, 0] ![1, 0] ?_ ?_ ?_ ?_
  · intro hp₀
    simpa using phiStep_chamber_pos_ne 0 0 (by decide) rfl hp₀ (by simp) (by simp)
      ⟨by simp, fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩ (by simp)
  · intro hp₁
    refine phiStep_chamber_pos_eq 1 1 (by decide) rfl hp₁ (by simp) (by simp) fun x hx ↦ ?_
    have h0 : x 1 = 0 := by simpa using mem_affInter_iff.mp hx.1 0 (by simp)
    have h2 := (hx.2 2 (by decide)).1 (by simp)
    simp at h2 ⊢; linarith
  · intro hp₂
    refine phiStep_chamber_pos_eq 2 2 (by decide) rfl hp₂ (by simp) (by simp) fun x hx ↦ ?_
    have h0 : x 1 = 0 := by simpa using mem_affInter_iff.mp hx.1 0 (by simp)
    have h3 := (hx.2 3 (by decide)).1 (by simp)
    simp at h3 ⊢; linarith
  · intro hp₃
    rw [Set.pair_comm]
    exact phiStep_chamber_pos_ne 3 3 (by decide) rfl hp₃ (by simp) (by simp)
      ⟨by simp, fun i hi ↦ by have := i.isLt; omega⟩ (by simp)

/-- Evaluation of `affRegionEquivNBC` on `exampleRegionPPPM` (`(+,+,+,-) ↦ {0, 2}`). -/
theorem affRegionEquivNBC_example_PPPM :
    (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero exampleRegionPPPM).1 =
      {0, 2} := by
  change (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero
    (regionOfPoint (x := ![0.6, 0.2]) examplePtPPPM_mem)).1 = {0, 2}
  refine affRegionEquivNBC_of_chamber_trace (x₀ := ![0.6, 0.2]) examplePtPPPM_mem
    {0} {0} {0, 2} ![0.5, 0] ![0.5, 0] ![0, 0] ![0, 0] ?_ ?_ ?_ ?_
  · intro hp₀
    simpa using phiStep_chamber_pos_ne 0 0 (by decide) rfl hp₀ (by simp) (by simp; norm_num)
      ⟨by simp, fun i hi ↦ by fin_cases i <;> simp at hi ⊢; all_goals norm_num⟩ (by simp)
  · intro hp₁
    refine phiStep_chamber_pos_eq 1 1 (by decide) rfl hp₁ (by simp) (by simp; norm_num)
      fun x hx ↦ ?_
    have h0 : x 1 = 0 := by simpa using mem_affInter_iff.mp hx.1 0 (by simp)
    have h2 := (hx.2 2 (by decide)).1 (by simp; norm_num)
    simp at h2 ⊢; linarith
  · intro hp₂
    rw [Set.pair_comm]
    exact phiStep_chamber_pos_ne 2 2 (by decide) rfl hp₂ (by simp) (by simp; norm_num)
      ⟨by simp, fun i hi ↦ by (fin_cases i <;> simp at hi ⊢); norm_num⟩ (by simp)
  · intro hp₃
    exact phiStep_chamber_neg 3 3 (by decide) rfl hp₃ (by simp) (by simp)

/-- Evaluation of `affRegionEquivNBC` on `exampleRegionPMPP` (`(+,-,+,+) ↦ {2, 3}`). -/
theorem affRegionEquivNBC_example_PMPP :
    (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero exampleRegionPMPP).1 =
      {2, 3} := by
  change (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero
    (regionOfPoint (x := ![1, 2]) examplePtPMPP_mem)).1 = {2, 3}
  refine affRegionEquivNBC_of_chamber_trace (x₀ := ![1, 2]) examplePtPMPP_mem
    ∅ ∅ {2} ![1, 2] ![1, 2] ![0, 2] ![0, 1] ?_ ?_ ?_ ?_
  · intro hp₀
    refine phiStep_chamber_pos_eq 0 0 (by decide) rfl hp₀ (by simp) (by simp) fun x hx ↦ ?_
    have h1 := (hx.2 1 (by decide)).2 (by simp)
    have h2 := (hx.2 2 (by decide)).1 (by simp)
    simp at h1 h2 ⊢; linarith
  · intro hp₁
    exact phiStep_chamber_neg 1 1 (by decide) rfl hp₁ (by simp) (by simp)
  · intro hp₂
    simpa using phiStep_chamber_pos_ne 2 2 (by decide) rfl hp₂ (by simp) (by simp)
      ⟨by simp, fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩ (by simp)
  · intro hp₃
    rw [Set.pair_comm]
    exact phiStep_chamber_pos_ne 3 3 (by decide) rfl hp₃ (by simp) (by simp)
      ⟨by simp, fun i hi ↦ by have := i.isLt; omega⟩ (by simp)

/-- Evaluation of `affRegionEquivNBC` on `exampleRegionPMPM` (`(+,-,+,-) ↦ {2}`). -/
theorem affRegionEquivNBC_example_PMPM :
    (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero exampleRegionPMPM).1 =
      {2} := by
  change (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero
    (regionOfPoint (x := ![0.2, 0.6]) examplePtPMPM_mem)).1 = {2}
  refine affRegionEquivNBC_of_chamber_trace (x₀ := ![0.2, 0.6]) examplePtPMPM_mem
    ∅ ∅ {2} ![0.2, 0.6] ![0.2, 0.6] ![0, 0.5] ![0, 0.5] ?_ ?_ ?_ ?_
  · intro hp₀
    refine phiStep_chamber_pos_eq 0 0 (by decide) rfl hp₀ (by simp) (by simp; norm_num)
      fun x hx ↦ ?_
    have h1 := (hx.2 1 (by decide)).2 (by simp; norm_num)
    have h2 := (hx.2 2 (by decide)).1 (by simp; norm_num)
    simp at h1 h2 ⊢; linarith
  · intro hp₁
    exact phiStep_chamber_neg 1 1 (by decide) rfl hp₁ (by simp) (by simp; norm_num)
  · intro hp₂
    simpa using phiStep_chamber_pos_ne 2 2 (by decide) rfl hp₂ (by simp) (by simp; norm_num)
      ⟨by simp, fun i hi ↦ by (fin_cases i <;> simp at hi ⊢); norm_num⟩ (by simp)
  · intro hp₃
    exact phiStep_chamber_neg 3 3 (by decide) rfl hp₃ (by simp) (by simp; norm_num)

/-- Evaluation of `affRegionEquivNBC` on `exampleRegionPMMP` (`(+,-,-,+) ↦ {3}`). -/
theorem affRegionEquivNBC_example_PMMP :
    (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero exampleRegionPMMP).1 =
      {3} := by
  change (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero
    (regionOfPoint (x := ![-1, 3]) examplePtPMMP_mem)).1 = {3}
  refine affRegionEquivNBC_of_chamber_trace (x₀ := ![-1, 3]) examplePtPMMP_mem
    ∅ ∅ ∅ ![-1, 3] ![-1, 3] ![-1, 3] ![0, 1] ?_ ?_ ?_ ?_
  · intro hp₀
    refine phiStep_chamber_pos_eq 0 0 (by decide) rfl hp₀ (by simp) (by simp) fun x hx ↦ ?_
    have h1 := (hx.2 1 (by decide)).2 (by simp; norm_num)
    have h3 := (hx.2 3 (by decide)).1 (by simp; norm_num)
    simp at h1 h3 ⊢; linarith
  · intro hp₁
    exact phiStep_chamber_neg 1 1 (by decide) rfl hp₁ (by simp) (by simp; norm_num)
  · intro hp₂
    exact phiStep_chamber_neg 2 2 (by decide) rfl hp₂ (by simp) (by simp)
  · intro hp₃
    simpa using phiStep_chamber_pos_ne 3 3 (by decide) rfl hp₃ (by simp) (by simp; norm_num)
      ⟨by simp, fun i hi ↦ by have := i.isLt; omega⟩ (by simp)

/-- Evaluation of `affRegionEquivNBC` on `exampleRegionPMMM` (`(+,-,-,-) ↦ {0}`). -/
theorem affRegionEquivNBC_example_PMMM :
    (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero exampleRegionPMMM).1 =
      {0} := by
  change (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero
    (regionOfPoint (x := ![-1, 0.5]) examplePtPMMM_mem)).1 = {0}
  refine affRegionEquivNBC_of_chamber_trace (x₀ := ![-1, 0.5]) examplePtPMMM_mem
    {0} {0} {0} ![-1, 0] ![-1, 0] ![-1, 0] ![-1, 0] ?_ ?_ ?_ ?_
  · intro hp₀
    simpa using phiStep_chamber_pos_ne 0 0 (by decide) rfl hp₀ (by simp) (by simp; norm_num)
      ⟨by simp, fun i hi ↦ by fin_cases i <;> simp at hi ⊢; all_goals norm_num⟩ (by simp)
  · intro hp₁
    exact phiStep_chamber_neg 1 1 (by decide) rfl hp₁ (by simp) (by simp)
  · intro hp₂
    exact phiStep_chamber_neg 2 2 (by decide) rfl hp₂ (by simp) (by simp)
  · intro hp₃
    exact phiStep_chamber_neg 3 3 (by decide) rfl hp₃ (by simp) (by simp)

/-- Evaluation of `affRegionEquivNBC` on `exampleRegionMMMM` (`(-,-,-,-) ↦ ∅`). -/
theorem affRegionEquivNBC_example_MMMM :
    (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero exampleRegionMMMM).1 =
      ∅ := by
  change (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero
    (regionOfPoint (x := ![-1, -0.5]) examplePtMMMM_mem)).1 = ∅
  refine affRegionEquivNBC_of_chamber_trace (x₀ := ![-1, -0.5]) examplePtMMMM_mem
    ∅ ∅ ∅ ![-1, -0.5] ![-1, -0.5] ![-1, -0.5] ![-1, -0.5] ?_ ?_ ?_ ?_
  · intro hp₀
    exact phiStep_chamber_neg 0 0 (by decide) rfl hp₀ (by simp) (by simp; norm_num)
  · intro hp₁
    exact phiStep_chamber_neg 1 1 (by decide) rfl hp₁ (by simp) (by simp; norm_num)
  · intro hp₂
    exact phiStep_chamber_neg 2 2 (by decide) rfl hp₂ (by simp) (by simp)
  · intro hp₃
    exact phiStep_chamber_neg 3 3 (by decide) rfl hp₃ (by simp) (by simp; norm_num)

/-- Evaluation of `affRegionEquivNBC` on `exampleRegionMPMM` (`(-,+,-,-) ↦ {1}`). -/
theorem affRegionEquivNBC_example_MPMM :
    (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero exampleRegionMPMM).1 =
      {1} := by
  change (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero
    (regionOfPoint (x := ![-0.5, -1]) examplePtMPMM_mem)).1 = {1}
  refine affRegionEquivNBC_of_chamber_trace (x₀ := ![-0.5, -1]) examplePtMPMM_mem
    ∅ {1} {1} ![-0.5, -1] ![-0.5, -0.5] ![-0.5, -0.5] ![-0.5, -0.5] ?_ ?_ ?_ ?_
  · intro hp₀
    exact phiStep_chamber_neg 0 0 (by decide) rfl hp₀ (by simp) (by simp)
  · intro hp₁
    simpa using phiStep_chamber_pos_ne 1 1 (by decide) rfl hp₁ (by simp) (by simp; norm_num)
      ⟨by simp, fun i hi ↦ by (fin_cases i <;> simp at hi ⊢); norm_num⟩ (by simp)
  · intro hp₂
    exact phiStep_chamber_neg 2 2 (by decide) rfl hp₂ (by simp) (by simp; norm_num)
  · intro hp₃
    exact phiStep_chamber_neg 3 3 (by decide) rfl hp₃ (by simp) (by simp; norm_num)

/-- Evaluation of `affRegionEquivNBC` on `exampleRegionMPPM` (`(-,+,+,-) ↦ {1, 2}`). -/
theorem affRegionEquivNBC_example_MPPM :
    (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero exampleRegionMPPM).1 =
      {1, 2} := by
  change (affRegionEquivNBC exampleAffArr Finset.univ exampleAffArr_ne_zero
    (regionOfPoint (x := ![1, -0.5]) examplePtMPPM_mem)).1 = {1, 2}
  refine affRegionEquivNBC_of_chamber_trace (x₀ := ![1, -0.5]) examplePtMPPM_mem
    ∅ {1} {1, 2} ![1, -0.5] ![0.2, 0.2] ![0, 0] ![0, 0] ?_ ?_ ?_ ?_
  · intro hp₀
    exact phiStep_chamber_neg 0 0 (by decide) rfl hp₀ (by simp) (by simp; norm_num)
  · intro hp₁
    simpa using phiStep_chamber_pos_ne 1 1 (by decide) rfl hp₁ (by simp) (by simp; norm_num)
      ⟨by simp, fun i hi ↦ by fin_cases i <;> simp at hi ⊢; all_goals norm_num⟩ (by simp)
  · intro hp₂
    rw [Set.pair_comm]
    exact phiStep_chamber_pos_ne 2 2 (by decide) rfl hp₂ (by simp) (by simp; norm_num)
      ⟨by simp, fun i hi ↦ by (fin_cases i <;> simp at hi ⊢); norm_num⟩ (by simp)
  · intro hp₃
    exact phiStep_chamber_neg 3 3 (by decide) rfl hp₃ (by simp) (by simp)

end Papers.arxiv_2408_03719
