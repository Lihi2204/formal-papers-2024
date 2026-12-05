module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11787.DivergentAverages
public import Papers.arxiv_2410_11787.LinearNonRecurrence
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics

import Mathlib.Data.Fintype.Card

/-!
# Conjugating Floor-Permutation Automorphism and Disjoint/Aligned Images

Constructs the stage-wise floor permutations $\mathbf{P}_j$ (`stageFloorPerm`), their infinite
shell product $\mathbf{P} = \prod_j \mathbf{P}_j$ (`conjPermEquiv`), and the conjugate base
automorphism $\mathbf{T} = \mathbf{P} \mathbf{S} \mathbf{P}^{-1}$ (`conjBaseEquiv`) on
`(PhaseSpace, phaseVol)` for Section 3 of `arXiv:2410.11787`:

1. Proves measure preservation of $\mathbf{P}$ and $\mathbf{T}$.
2. Proves $\mathbf{T}$ lies in the full group $[\mathbf{S}]$ (`conjBaseEquiv_mem_fullGroup`).
3. Proves the exact image identities (1) and (2) on $A = X_0$ (`conjBaseEquiv_image_odd`,
   `conjBaseEquiv_image_even`) for stages `j % 4 = 1` and `j % 4 = 2`.

## Main declarations

- `Papers.«arxiv-2410.11787».stagePermNat`, `Papers.«arxiv-2410.11787».stageFloorPerm`:
  stage-`j` floor permutation $\mathbf{P}_j$ supported inside `towerSet (j + 1) \ towerSet j`.
- `Papers.«arxiv-2410.11787».conjPermEquiv`,
  `Papers.«arxiv-2410.11787».measurePreserving_conjPermEquiv`: the conjugating automorphism
  $\mathbf{P}$.
- `Papers.«arxiv-2410.11787».conjBaseEquiv`,
  `Papers.«arxiv-2410.11787».measurePreserving_conjBaseEquiv`,
  `Papers.«arxiv-2410.11787».conjBaseEquiv_mem_fullGroup`:
  $\mathbf{T} = \mathbf{P}\mathbf{S}\mathbf{P}^{-1}$ in $[\mathbf{S}]$.
- `Papers.«arxiv-2410.11787».conjBaseEquiv_image_odd`,
  `Papers.«arxiv-2410.11787».conjBaseEquiv_image_even`: image identities `(1)` and `(2)` on
  $A = X_0$.

## Source correspondence

Corresponds to Section 3 (`\bf Definition of \T \rm`, `\bf For odd j \rm`, `\bf For even j \rm`,
lines 120–162) and the full-group claim in the Abstract (line 43) of `arXiv:2410.11787v1`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2410_11787

/-! ### 1. Stage-`j` Finite Floor-Index Permutations -/

section StagePermNat

private abbrev permStageIdx (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) : Type :=
  Finset.Ioc (blockStartIdx p_seq q_seq hp hq j) (blockEndIdx p_seq q_seq hp hq j) ×
    Fin (2 * (divergentParams p_seq q_seq hp hq).height j)

private def permStageSrc (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) (x : permStageIdx p_seq q_seq hp hq j) : ℕ :=
  q_seq x.1.1 + x.2.1

private def permStageTgt (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) (x : permStageIdx p_seq q_seq hp hq j) : ℕ :=
  let h := (divergentParams p_seq q_seq hp hq).height j
  if j % 4 = 1 then p_seq x.1.1 + 2 * h + x.2.1 else p_seq x.1.1 + x.2.1

private lemma permStageSrc_inj (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) :
    Function.Injective (permStageSrc p_seq q_seq hp hq j) := by
  rintro ⟨⟨n₁, hn₁⟩, k₁⟩ ⟨⟨n₂, hn₂⟩, k₂⟩ heq
  dsimp only [permStageSrc] at heq
  rw [Finset.mem_Ioc, blockStartIdx_eq] at hn₁ hn₂
  let h := (divergentParams p_seq q_seq hp hq).height j
  obtain ⟨_, hsep⟩ := gap_sep_of_gapStartIdx p_seq q_seq hp hq h
  have hn_eq : n₁ = n₂ := by
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · have hle := hsep (le_of_lt hn₁.1) hlt
      have hk₁ : k₁.1 < 2 * h := k₁.2
      omega
    · rfl
    · have hle := hsep (le_of_lt hn₂.1) hgt
      have hk₂ : k₂.1 < 2 * h := k₂.2
      omega
  subst hn_eq
  have hk_eq : k₁ = k₂ := Fin.ext (by omega)
  subst hk_eq
  rfl

private lemma permStageTgt_inj (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) :
    Function.Injective (permStageTgt p_seq q_seq hp hq j) := by
  rintro ⟨⟨n₁, hn₁⟩, k₁⟩ ⟨⟨n₂, hn₂⟩, k₂⟩ heq
  dsimp only [permStageTgt] at heq
  rw [Finset.mem_Ioc, blockStartIdx_eq] at hn₁ hn₂
  let h := (divergentParams p_seq q_seq hp hq).height j
  obtain ⟨hsep, _⟩ := gap_sep_of_gapStartIdx p_seq q_seq hp hq h
  have hn_eq : n₁ = n₂ := by
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · have hle := hsep (le_of_lt hn₁.1) hlt
      have hk₁ : k₁.1 < 2 * h := k₁.2
      split_ifs at heq <;> omega
    · rfl
    · have hle := hsep (le_of_lt hn₂.1) hgt
      have hk₂ : k₂.1 < 2 * h := k₂.2
      split_ifs at heq <;> omega
  subst hn_eq
  have hk_eq : k₁ = k₂ := Fin.ext (by split_ifs at heq <;> omega)
  subst hk_eq
  rfl

private lemma permStageSrc_mem_Ico (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 1 ∨ j % 4 = 2)
    (x : permStageIdx p_seq q_seq hp hq j) :
    permStageSrc p_seq q_seq hp hq j x ∈
      Finset.Ico (2 * (divergentParams p_seq q_seq hp hq).height j)
        ((divergentParams p_seq q_seq hp hq).height (j + 1)) := by
  have hx1 := Finset.mem_Ioc.mp x.1.2
  have hb := permStage_pq_bounds p_seq q_seq hp hq hj hx1.1 hx1.2
  have hk := x.2.2
  rw [Finset.mem_Ico]
  dsimp only [permStageSrc]
  omega

private lemma permStageTgt_mem_Ico (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 1 ∨ j % 4 = 2)
    (x : permStageIdx p_seq q_seq hp hq j) :
    permStageTgt p_seq q_seq hp hq j x ∈
      Finset.Ico (2 * (divergentParams p_seq q_seq hp hq).height j)
        ((divergentParams p_seq q_seq hp hq).height (j + 1)) := by
  have hx1 := Finset.mem_Ioc.mp x.1.2
  have hb := permStage_pq_bounds p_seq q_seq hp hq hj hx1.1 hx1.2
  have hk := x.2.2
  rw [Finset.mem_Ico]
  dsimp only [permStageTgt]
  split_ifs <;> omega

private def permStageU (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) : Finset ℕ :=
  Finset.Ico (2 * (divergentParams p_seq q_seq hp hq).height j)
    ((divergentParams p_seq q_seq hp hq).height (j + 1))

private def permStageA (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (permStageIdx p_seq q_seq hp hq j)).image
    (permStageSrc p_seq q_seq hp hq j)

private def permStageB (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (permStageIdx p_seq q_seq hp hq j)).image
    (permStageTgt p_seq q_seq hp hq j)

private lemma permStageA_subset_U (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 1 ∨ j % 4 = 2) :
    permStageA p_seq q_seq hp hq j ⊆ permStageU p_seq q_seq hp hq j := by
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
  exact permStageSrc_mem_Ico p_seq q_seq hp hq hj x

private lemma permStageB_subset_U (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 1 ∨ j % 4 = 2) :
    permStageB p_seq q_seq hp hq j ⊆ permStageU p_seq q_seq hp hq j := by
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
  exact permStageTgt_mem_Ico p_seq q_seq hp hq hj x

private def permStageEquivA (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) :
    permStageIdx p_seq q_seq hp hq j ≃ permStageA p_seq q_seq hp hq j :=
  Equiv.ofBijective
    (fun x ↦ ⟨permStageSrc p_seq q_seq hp hq j x,
      Finset.mem_image_of_mem (permStageSrc p_seq q_seq hp hq j) (Finset.mem_univ x)⟩)
    ⟨fun _ _ h ↦ permStageSrc_inj p_seq q_seq hp hq j (congrArg Subtype.val h),
     fun ⟨_, hm⟩ ↦ by
       rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
       exact ⟨x, rfl⟩⟩

private def permStageEquivB (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) :
    permStageIdx p_seq q_seq hp hq j ≃ permStageB p_seq q_seq hp hq j :=
  Equiv.ofBijective
    (fun x ↦ ⟨permStageTgt p_seq q_seq hp hq j x,
      Finset.mem_image_of_mem (permStageTgt p_seq q_seq hp hq j) (Finset.mem_univ x)⟩)
    ⟨fun _ _ h ↦ permStageTgt_inj p_seq q_seq hp hq j (congrArg Subtype.val h),
     fun ⟨_, hm⟩ ↦ by
       rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
       exact ⟨x, rfl⟩⟩

private lemma permStage_compl_card (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 1 ∨ j % 4 = 2) :
    Fintype.card ↥(permStageU p_seq q_seq hp hq j \ permStageA p_seq q_seq hp hq j) =
      Fintype.card ↥(permStageU p_seq q_seq hp hq j \ permStageB p_seq q_seq hp hq j) := by
  rw [Fintype.card_coe, Fintype.card_coe,
    Finset.card_sdiff_of_subset (permStageA_subset_U p_seq q_seq hp hq hj),
    Finset.card_sdiff_of_subset (permStageB_subset_U p_seq q_seq hp hq hj)]
  have hcA : (permStageA p_seq q_seq hp hq j).card =
      Fintype.card (permStageIdx p_seq q_seq hp hq j) := by
    rw [permStageA, Finset.card_image_of_injective _ (permStageSrc_inj p_seq q_seq hp hq j),
      Finset.card_univ]
  have hcB : (permStageB p_seq q_seq hp hq j).card =
      Fintype.card (permStageIdx p_seq q_seq hp hq j) := by
    rw [permStageB, Finset.card_image_of_injective _ (permStageTgt_inj p_seq q_seq hp hq j),
      Finset.card_univ]
  rw [hcA, hcB]

private def stagePermNatRaw (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 1 ∨ j % 4 = 2) : Equiv.Perm ℕ :=
  let U := permStageU p_seq q_seq hp hq j
  let A := permStageA p_seq q_seq hp hq j
  let B := permStageB p_seq q_seq hp hq j
  let eAB : A ≃ B := (permStageEquivA p_seq q_seq hp hq j).symm.trans
    (permStageEquivB p_seq q_seq hp hq j)
  let eComp : ↥(U \ A) ≃ ↥(U \ B) :=
    Fintype.equivOfCardEq (permStage_compl_card p_seq q_seq hp hq hj)
  { toFun := fun m ↦
      if hm : m ∈ U then
        if hA : m ∈ A then (eAB ⟨m, hA⟩).1
        else (eComp ⟨m, Finset.mem_sdiff.mpr ⟨hm, hA⟩⟩).1
      else m
    invFun := fun m ↦
      if hm : m ∈ U then
        if hB : m ∈ B then (eAB.symm ⟨m, hB⟩).1
        else (eComp.symm ⟨m, Finset.mem_sdiff.mpr ⟨hm, hB⟩⟩).1
      else m
    left_inv := fun m ↦ by
      dsimp only
      by_cases hm : m ∈ U
      · rw [dite_eq_left hm]
        by_cases hA : m ∈ A
        · rw [dite_eq_left hA]
          have hmemB : (eAB ⟨m, hA⟩).1 ∈ B := (eAB ⟨m, hA⟩).2
          have hmemU : (eAB ⟨m, hA⟩).1 ∈ U := permStageB_subset_U p_seq q_seq hp hq hj hmemB
          rw [dite_eq_left hmemU, dite_eq_left hmemB]
          exact congrArg Subtype.val (eAB.symm_apply_apply ⟨m, hA⟩)
        · rw [dite_eq_right hA]
          have hmemC : (eComp ⟨m, Finset.mem_sdiff.mpr ⟨hm, hA⟩⟩).1 ∈ U \ B :=
            (eComp ⟨m, Finset.mem_sdiff.mpr ⟨hm, hA⟩⟩).2
          rw [Finset.mem_sdiff] at hmemC
          rw [dite_eq_left hmemC.1, dite_eq_right hmemC.2]
          exact congrArg Subtype.val
            (eComp.symm_apply_apply ⟨m, Finset.mem_sdiff.mpr ⟨hm, hA⟩⟩)
      · rw [dite_eq_right hm, dite_eq_right hm]
    right_inv := fun m ↦ by
      dsimp only
      by_cases hm : m ∈ U
      · rw [dite_eq_left hm]
        by_cases hB : m ∈ B
        · rw [dite_eq_left hB]
          have hmemA : (eAB.symm ⟨m, hB⟩).1 ∈ A := (eAB.symm ⟨m, hB⟩).2
          have hmemU : (eAB.symm ⟨m, hB⟩).1 ∈ U := permStageA_subset_U p_seq q_seq hp hq hj hmemA
          rw [dite_eq_left hmemU, dite_eq_left hmemA]
          exact congrArg Subtype.val (eAB.apply_symm_apply ⟨m, hB⟩)
        · rw [dite_eq_right hB]
          have hmemC : (eComp.symm ⟨m, Finset.mem_sdiff.mpr ⟨hm, hB⟩⟩).1 ∈ U \ A :=
            (eComp.symm ⟨m, Finset.mem_sdiff.mpr ⟨hm, hB⟩⟩).2
          rw [Finset.mem_sdiff] at hmemC
          rw [dite_eq_left hmemC.1, dite_eq_right hmemC.2]
          exact congrArg Subtype.val
            (eComp.apply_symm_apply ⟨m, Finset.mem_sdiff.mpr ⟨hm, hB⟩⟩)
      · rw [dite_eq_right hm, dite_eq_right hm] }

/-- Stage-`j` permutation of floor indices on `(divergentParams p_seq q_seq hp hq)` for Section 3.
Supported on `[2 * height j, height (j + 1))` when `j % 4 ∈ {1, 2}`, and identity otherwise. -/
def stagePermNat (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) : Equiv.Perm ℕ :=
  if hj : j % 4 = 1 ∨ j % 4 = 2 then stagePermNatRaw p_seq q_seq hp hq hj else Equiv.refl ℕ

lemma stagePermNat_apply_of_not_Ico (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j k : ℕ)
    (hk : k < 2 * (divergentParams p_seq q_seq hp hq).height j ∨
      (divergentParams p_seq q_seq hp hq).height (j + 1) ≤ k) :
    stagePermNat p_seq q_seq hp hq j k = k := by
  dsimp only [stagePermNat]
  split_ifs with hj
  · change (if _ : k ∈ permStageU p_seq q_seq hp hq j then _ else k) = k
    rw [dite_eq_right (by rw [permStageU, Finset.mem_Ico]; omega)]
  · rfl

lemma stagePermNat_apply_src (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 1 ∨ j % 4 = 2) {n k : ℕ}
    (hn1 : blockStartIdx p_seq q_seq hp hq j < n)
    (hn2 : n ≤ blockEndIdx p_seq q_seq hp hq j)
    (hk : k < 2 * (divergentParams p_seq q_seq hp hq).height j) :
    stagePermNat p_seq q_seq hp hq j (q_seq n + k) =
      if j % 4 = 1 then p_seq n + 2 * (divergentParams p_seq q_seq hp hq).height j + k
      else p_seq n + k := by
  dsimp only [stagePermNat]
  rw [dite_eq_left hj]
  let x : permStageIdx p_seq q_seq hp hq j := ⟨⟨n, Finset.mem_Ioc.mpr ⟨hn1, hn2⟩⟩, ⟨k, hk⟩⟩
  have hx_memU : permStageSrc p_seq q_seq hp hq j x ∈ permStageU p_seq q_seq hp hq j :=
    permStageSrc_mem_Ico p_seq q_seq hp hq hj x
  have hx_memA : permStageSrc p_seq q_seq hp hq j x ∈ permStageA p_seq q_seq hp hq j :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  change (if hm : permStageSrc p_seq q_seq hp hq j x ∈ permStageU p_seq q_seq hp hq j then
      if hA : permStageSrc p_seq q_seq hp hq j x ∈ permStageA p_seq q_seq hp hq j then
        ((permStageEquivB p_seq q_seq hp hq j
          ((permStageEquivA p_seq q_seq hp hq j).symm
            ⟨permStageSrc p_seq q_seq hp hq j x, hA⟩)).1)
      else _ else _) = _
  rw [dite_eq_left hx_memU, dite_eq_left hx_memA]
  have hsymm : (permStageEquivA p_seq q_seq hp hq j).symm
      ⟨permStageSrc p_seq q_seq hp hq j x, hx_memA⟩ = x :=
    (permStageEquivA p_seq q_seq hp hq j).symm_apply_apply x
  rw [hsymm]
  rfl

lemma stagePermNat_fixes_ge (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j k : ℕ)
    (hk : (divergentParams p_seq q_seq hp hq).height (j + 1) ≤ k) :
    stagePermNat p_seq q_seq hp hq j k = k :=
  stagePermNat_apply_of_not_Ico p_seq q_seq hp hq j k (Or.inr hk)

end StagePermNat

/-! ### 2. Stage Floor Automorphisms $\mathbf{P}_j$ and Shell Decomposition -/

section StageShells

private lemma towerSet_eq_biUnion_two_mul_height (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) {j : ℕ}
    (hj : j % 4 = 1 ∨ j % 4 = 2) :
    let p := divergentParams p_seq q_seq hp hq
    p.towerSet j = ⋃ k ∈ Finset.range (2 * p.height j), p.floorSetIoi (j + 1) k := by
  intro p
  obtain ⟨hr2, hs0, _⟩ := permStage_cut_and_spacers p_seq q_seq hp hq hj
  have hcol0 : p.colStart j 0 = 0 := p.colStart_zero j
  have hcol1 : p.colStart j 1 = p.height j := by
    rw [p.colStart_succ j 0, hcol0, zero_add]
    have hr_pos : 0 < p.r j := by
      dsimp only [p]
      omega
    rw [dite_eq_left hr_pos, hs0 hr_pos, add_zero]
  have hr2' : p.r j = 2 := hr2
  rw [← p.biUnion_floorSetIoi j]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨i, hi, hxi⟩
    rw [p.floorSetIoi_eq_biUnion_cols j hi, Set.mem_iUnion₂] at hxi
    rcases hxi with ⟨c, hc, hxc⟩
    rw [Finset.mem_range, hr2'] at hc
    rcases Nat.lt_or_ge c 1 with hc0 | hc1
    · have hc_eq : c = 0 := by omega
      subst hc_eq
      rw [hcol0, zero_add] at hxc
      exact ⟨i, by omega, hxc⟩
    · have hc_eq : c = 1 := by omega
      subst hc_eq
      rw [hcol1] at hxc
      exact ⟨p.height j + i, by omega, hxc⟩
  · rintro ⟨k, hk, hxk⟩
    rcases lt_or_ge k (p.height j) with hk1 | hk2
    · refine ⟨k, hk1, ?_⟩
      rw [p.floorSetIoi_eq_biUnion_cols j hk1, Set.mem_iUnion₂]
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      rwa [hcol0, zero_add]
    · refine ⟨k - p.height j, by omega, ?_⟩
      rw [p.floorSetIoi_eq_biUnion_cols j (by omega), Set.mem_iUnion₂]
      refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [hcol1]
      rwa [show p.height j + (k - p.height j) = k by omega]

/-- Stage-`j` floor-permuting automorphism $\mathbf{P}_j$ of `(PhaseSpace, phaseVol)`. -/
def stageFloorPerm (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) : PhaseSpace ≃ᵐ PhaseSpace :=
  piecewiseFloorPerm (divergentParams p_seq q_seq hp hq) (j + 1)
    (stagePermNat p_seq q_seq hp hq j)
    (stagePermNat_fixes_ge p_seq q_seq hp hq j)

lemma measurePreserving_stageFloorPerm (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) :
    MeasurePreserving (stageFloorPerm p_seq q_seq hp hq j) phaseVol phaseVol :=
  measurePreserving_piecewiseFloorPerm _ _ _ _

/-- Stage-`j` incremental shell `p.towerSet (j + 1) \ p.towerSet j`. -/
def stageShell (p : RankOneParams) (j : ℕ) : Set PhaseSpace :=
  p.towerSet (j + 1) \ p.towerSet j

lemma measurableSet_stageShell (p : RankOneParams) (j : ℕ) : MeasurableSet (stageShell p j) :=
  (p.measurableSet_towerSet (j + 1)).diff (p.measurableSet_towerSet j)

private lemma towerSet_mono (p : RankOneParams) : Monotone p.towerSet :=
  monotone_nat_of_le_succ fun j x hx ↦ by
    simp only [RankOneParams.mem_towerSet_iff] at hx ⊢
    have hle : p.totalLen j ≤ p.totalLen (j + 1) := by
      rw [p.totalLen_succ j]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (p.floorLen_pos _).le)
    exact ⟨hx.1, hx.2.trans hle⟩

private lemma disjoint_towerSet_zero_stageShell (p : RankOneParams) (j : ℕ) :
    Disjoint (p.towerSet 0) (stageShell p j) :=
  Set.disjoint_left.mpr fun _ hx0 hxs ↦ hxs.2 (towerSet_mono p (Nat.zero_le j) hx0)

private lemma pairwiseDisjoint_stageShell (p : RankOneParams) :
    Pairwise fun i j ↦ Disjoint (stageShell p i) (stageShell p j) := by
  intro i j hne
  wlog hij : i < j generalizing i j
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)).symm
  exact Set.disjoint_left.mpr fun _ hxi hxj ↦
    hxj.2 (towerSet_mono p (Nat.succ_le_of_lt hij) hxi.1)

private lemma towerSet_zero_union_iUnion_stageShell (p : RankOneParams) :
    p.towerSet 0 ∪ ⋃ j : ℕ, stageShell p j = Set.univ := by
  classical
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx0 : x ∈ p.towerSet 0
  · exact Or.inl hx0
  · right
    have hex : ∃ m : ℕ, x ∈ p.towerSet m :=
      Set.mem_iUnion.mp (p.iUnion_towerSet_eq_univ ▸ Set.mem_univ x)
    let m := Nat.find hex
    have hm_mem : x ∈ p.towerSet m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun h ↦ hx0 (h ▸ hm_mem)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hjm : j < m := by omega
    have hnotj : x ∉ p.towerSet j := Nat.find_min hex hjm
    have hmemj1 : x ∈ p.towerSet (j + 1) := by
      rw [← Nat.succ_eq_add_one, ← hj]
      exact hm_mem
    exact ⟨j, hmemj1, hnotj⟩

private lemma stageFloorPerm_apply_of_notMem_stageShell (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) (j : ℕ) {x : PhaseSpace}
    (hx : x ∉ stageShell (divergentParams p_seq q_seq hp hq) j) :
    stageFloorPerm p_seq q_seq hp hq j x = x := by
  refine piecewiseFloorPerm_apply_of_fixed (divergentParams p_seq q_seq hp hq) (j + 1)
    (stagePermNat p_seq q_seq hp hq j) (stagePermNat_fixes_ge p_seq q_seq hp hq j)
    fun k hk hxk ↦ ?_
  by_cases hj : j % 4 = 1 ∨ j % 4 = 2
  · have hxt1 : x ∈ (divergentParams p_seq q_seq hp hq).towerSet (j + 1) :=
      (divergentParams p_seq q_seq hp hq).floorSetIoi_subset_tower (j + 1) hk hxk
    have hxt0 : x ∈ (divergentParams p_seq q_seq hp hq).towerSet j := by
      by_contra hnot
      exact hx ⟨hxt1, hnot⟩
    rw [towerSet_eq_biUnion_two_mul_height p_seq q_seq hp hq hj, Set.mem_iUnion₂] at hxt0
    rcases hxt0 with ⟨m, hm, hxm⟩
    rw [Finset.mem_range] at hm
    have hm_lt : m < (divergentParams p_seq q_seq hp hq).height (j + 1) := by
      have hhh := (permStage_cut_and_spacers p_seq q_seq hp hq hj).2.2
      omega
    have hmk : k = m := by
      by_contra hne
      exact Set.disjoint_left.mp
        ((divergentParams p_seq q_seq hp hq).pairwiseDisjoint_floorSetIoi (j + 1)
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hk))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hm_lt)) hne) hxk hxm
    subst hmk
    exact stagePermNat_apply_of_not_Ico p_seq q_seq hp hq j k (Or.inl hm)
  · dsimp only [stagePermNat]
    rw [dite_eq_right hj]
    rfl

private lemma stageFloorPerm_mem_stageShell_iff (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) (j : ℕ) (x : PhaseSpace) :
    stageFloorPerm p_seq q_seq hp hq j x ∈
        stageShell (divergentParams p_seq q_seq hp hq) j ↔
      x ∈ stageShell (divergentParams p_seq q_seq hp hq) j := by
  let Pj := stageFloorPerm p_seq q_seq hp hq j
  by_cases hx : x ∈ stageShell (divergentParams p_seq q_seq hp hq) j
  · refine iff_of_true ?_ hx
    by_cases hj : j % 4 = 1 ∨ j % 4 = 2
    · have hxt1 : x ∈ (divergentParams p_seq q_seq hp hq).towerSet (j + 1) := hx.1
      rw [← (divergentParams p_seq q_seq hp hq).biUnion_floorSetIoi (j + 1),
        Set.mem_iUnion₂] at hxt1
      rcases hxt1 with ⟨k, hk, hxk⟩
      rw [Finset.mem_range] at hk
      obtain ⟨_, hmem⟩ := piecewiseFloorPerm_apply_floorSetIoi
        (divergentParams p_seq q_seq hp hq) (j + 1)
        (stagePermNat p_seq q_seq hp hq j) (stagePermNat_fixes_ge p_seq q_seq hp hq j) hk hxk
      have hπ_lt : stagePermNat p_seq q_seq hp hq j k <
          (divergentParams p_seq q_seq hp hq).height (j + 1) := by
        by_contra hge
        have hfix := stagePermNat_fixes_ge p_seq q_seq hp hq j
          (stagePermNat p_seq q_seq hp hq j k) (Nat.not_lt.mp hge)
        have heq := (stagePermNat p_seq q_seq hp hq j).injective hfix
        omega
      have hk_ge : 2 * (divergentParams p_seq q_seq hp hq).height j ≤ k := by
        by_contra hlt
        have hxt0 : x ∈ (divergentParams p_seq q_seq hp hq).towerSet j := by
          rw [towerSet_eq_biUnion_two_mul_height p_seq q_seq hp hq hj, Set.mem_iUnion₂]
          exact ⟨k, Finset.mem_range.mpr (Nat.not_le.mp hlt), hxk⟩
        exact hx.2 hxt0
      have hπ_ge : 2 * (divergentParams p_seq q_seq hp hq).height j ≤
          stagePermNat p_seq q_seq hp hq j k := by
        by_contra hlt
        have hfix := stagePermNat_apply_of_not_Ico p_seq q_seq hp hq j
          (stagePermNat p_seq q_seq hp hq j k) (Or.inl (Nat.not_le.mp hlt))
        have heq := (stagePermNat p_seq q_seq hp hq j).injective hfix
        omega
      refine ⟨(divergentParams p_seq q_seq hp hq).floorSetIoi_subset_tower (j + 1) hπ_lt hmem,
        fun hmem0 ↦ ?_⟩
      rw [towerSet_eq_biUnion_two_mul_height p_seq q_seq hp hq hj, Set.mem_iUnion₂] at hmem0
      rcases hmem0 with ⟨m, hm, hmm⟩
      rw [Finset.mem_range] at hm
      have hm_lt : m < (divergentParams p_seq q_seq hp hq).height (j + 1) := by
        have hhh := (permStage_cut_and_spacers p_seq q_seq hp hq hj).2.2
        omega
      exact Set.disjoint_left.mp
        ((divergentParams p_seq q_seq hp hq).pairwiseDisjoint_floorSetIoi (j + 1)
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hπ_lt))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hm_lt)) (by omega))
        hmem hmm
    · have hnot : ∀ k < (divergentParams p_seq q_seq hp hq).height (j + 1),
          x ∈ (divergentParams p_seq q_seq hp hq).floorSetIoi (j + 1) k →
            stagePermNat p_seq q_seq hp hq j k = k := by
        intro k _ _
        dsimp only [stagePermNat]
        rw [dite_eq_right hj]
        rfl
      have hfix : Pj x = x := piecewiseFloorPerm_apply_of_fixed
        (divergentParams p_seq q_seq hp hq) (j + 1) _ _ hnot
      rwa [hfix]
  · have hfix := stageFloorPerm_apply_of_notMem_stageShell p_seq q_seq hp hq j hx
    exact iff_of_false (fun h ↦ hx (hfix ▸ h)) hx

end StageShells

/-! ### 3. Infinite Product $\mathbf{P}$, Conjugate $\mathbf{T}$, and Full-Group Membership -/

section ConjBase

private def conjPermFun (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (x : PhaseSpace) : PhaseSpace := by
  classical
  let p := divergentParams p_seq q_seq hp hq
  exact if hx : ∃ j : ℕ, x ∈ stageShell p j then
    stageFloorPerm p_seq q_seq hp hq (Nat.find hx) x
  else x

private def conjPermInvFun (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (y : PhaseSpace) : PhaseSpace := by
  classical
  let p := divergentParams p_seq q_seq hp hq
  exact if hy : ∃ j : ℕ, y ∈ stageShell p j then
    (stageFloorPerm p_seq q_seq hp hq (Nat.find hy)).symm y
  else y

private lemma conjPermFun_apply_stageShell (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} {x : PhaseSpace}
    (hx : x ∈ stageShell (divergentParams p_seq q_seq hp hq) j) :
    conjPermFun p_seq q_seq hp hq x = stageFloorPerm p_seq q_seq hp hq j x := by
  classical
  let p := divergentParams p_seq q_seq hp hq
  have hex : ∃ m : ℕ, x ∈ stageShell p m := ⟨j, hx⟩
  have hfind : Nat.find hex = j := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwiseDisjoint_stageShell p hne) (Nat.find_spec hex) hx
  dsimp only [conjPermFun]
  rw [dite_eq_left hex, hfind]

private lemma conjPermInvFun_apply_stageShell (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} {y : PhaseSpace}
    (hy : y ∈ stageShell (divergentParams p_seq q_seq hp hq) j) :
    conjPermInvFun p_seq q_seq hp hq y = (stageFloorPerm p_seq q_seq hp hq j).symm y := by
  classical
  let p := divergentParams p_seq q_seq hp hq
  have hex : ∃ m : ℕ, y ∈ stageShell p m := ⟨j, hy⟩
  have hfind : Nat.find hex = j := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwiseDisjoint_stageShell p hne) (Nat.find_spec hex) hy
  dsimp only [conjPermInvFun]
  rw [dite_eq_left hex, hfind]

private lemma conjPermFun_apply_towerSet_zero (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) {x : PhaseSpace}
    (hx : x ∈ (divergentParams p_seq q_seq hp hq).towerSet 0) :
    conjPermFun p_seq q_seq hp hq x = x := by
  classical
  let p := divergentParams p_seq q_seq hp hq
  have hnot : ¬∃ j : ℕ, x ∈ stageShell p j := fun ⟨j, hj⟩ ↦
    Set.disjoint_left.mp (disjoint_towerSet_zero_stageShell p j) hx hj
  dsimp only [conjPermFun]
  exact dite_eq_right hnot

private lemma conjPermInvFun_apply_towerSet_zero (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) {y : PhaseSpace}
    (hy : y ∈ (divergentParams p_seq q_seq hp hq).towerSet 0) :
    conjPermInvFun p_seq q_seq hp hq y = y := by
  classical
  let p := divergentParams p_seq q_seq hp hq
  have hnot : ¬∃ j : ℕ, y ∈ stageShell p j := fun ⟨j, hj⟩ ↦
    Set.disjoint_left.mp (disjoint_towerSet_zero_stageShell p j) hy hj
  dsimp only [conjPermInvFun]
  exact dite_eq_right hnot

private lemma conjPermInvFun_comp_conjPermFun (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) (x : PhaseSpace) :
    conjPermInvFun p_seq q_seq hp hq (conjPermFun p_seq q_seq hp hq x) = x := by
  let p := divergentParams p_seq q_seq hp hq
  have hx_mem : x ∈ p.towerSet 0 ∪ ⋃ j : ℕ, stageShell p j := by
    rw [towerSet_zero_union_iUnion_stageShell]
    exact Set.mem_univ x
  rcases hx_mem with hx0 | hxs
  · rw [conjPermFun_apply_towerSet_zero p_seq q_seq hp hq hx0,
      conjPermInvFun_apply_towerSet_zero p_seq q_seq hp hq hx0]
  · rw [Set.mem_iUnion] at hxs
    rcases hxs with ⟨j, hxj⟩
    have hy : stageFloorPerm p_seq q_seq hp hq j x ∈ stageShell p j :=
      (stageFloorPerm_mem_stageShell_iff p_seq q_seq hp hq j x).mpr hxj
    rw [conjPermFun_apply_stageShell p_seq q_seq hp hq hxj,
      conjPermInvFun_apply_stageShell p_seq q_seq hp hq hy,
      MeasurableEquiv.symm_apply_apply]

private lemma conjPermFun_comp_conjPermInvFun (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) (y : PhaseSpace) :
    conjPermFun p_seq q_seq hp hq (conjPermInvFun p_seq q_seq hp hq y) = y := by
  let p := divergentParams p_seq q_seq hp hq
  have hy_mem : y ∈ p.towerSet 0 ∪ ⋃ j : ℕ, stageShell p j := by
    rw [towerSet_zero_union_iUnion_stageShell]
    exact Set.mem_univ y
  rcases hy_mem with hy0 | hys
  · rw [conjPermInvFun_apply_towerSet_zero p_seq q_seq hp hq hy0,
      conjPermFun_apply_towerSet_zero p_seq q_seq hp hq hy0]
  · rw [Set.mem_iUnion] at hys
    rcases hys with ⟨j, hyj⟩
    have hx : (stageFloorPerm p_seq q_seq hp hq j).symm y ∈ stageShell p j := by
      rw [← stageFloorPerm_mem_stageShell_iff p_seq q_seq hp hq j,
        MeasurableEquiv.apply_symm_apply]
      exact hyj
    rw [conjPermInvFun_apply_stageShell p_seq q_seq hp hq hyj,
      conjPermFun_apply_stageShell p_seq q_seq hp hq hx,
      MeasurableEquiv.apply_symm_apply]

private lemma measurable_conjPermFun (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) : Measurable (conjPermFun p_seq q_seq hp hq) := by
  let p := divergentParams p_seq q_seq hp hq
  intro E hE
  have hpre : conjPermFun p_seq q_seq hp hq ⁻¹' E =
      (p.towerSet 0 ∩ E) ∪
        ⋃ j : ℕ, (stageShell p j ∩ (stageFloorPerm p_seq q_seq hp hq j) ⁻¹' E) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
    have hx_mem : x ∈ p.towerSet 0 ∪ ⋃ j : ℕ, stageShell p j := by
      rw [towerSet_zero_union_iUnion_stageShell]
      exact Set.mem_univ x
    rcases hx_mem with hx0 | hxs
    · rw [conjPermFun_apply_towerSet_zero p_seq q_seq hp hq hx0]
      constructor
      · intro hxE
        exact Or.inl ⟨hx0, hxE⟩
      · rintro (⟨_, hxE⟩ | ⟨j, hxj, _⟩)
        · exact hxE
        · exact absurd hxj (Set.disjoint_left.mp (disjoint_towerSet_zero_stageShell p j) hx0)
    · rw [Set.mem_iUnion] at hxs
      rcases hxs with ⟨j, hxj⟩
      rw [conjPermFun_apply_stageShell p_seq q_seq hp hq hxj]
      constructor
      · intro hxE
        exact Or.inr ⟨j, hxj, hxE⟩
      · rintro (⟨hx0, _⟩ | ⟨j', hxj', hxE'⟩)
        · exact absurd hxj (Set.disjoint_left.mp (disjoint_towerSet_zero_stageShell p j) hx0)
        · have hjj' : j' = j := by
            by_contra hne
            exact Set.disjoint_left.mp (pairwiseDisjoint_stageShell p hne) hxj' hxj
          subst hjj'
          exact hxE'
  rw [hpre]
  refine ((p.measurableSet_towerSet 0).inter hE).union (MeasurableSet.iUnion fun j ↦ ?_)
  exact (measurableSet_stageShell p j).inter ((stageFloorPerm p_seq q_seq hp hq j).measurable hE)

private lemma measurable_conjPermInvFun (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) : Measurable (conjPermInvFun p_seq q_seq hp hq) := by
  let p := divergentParams p_seq q_seq hp hq
  intro E hE
  have hpre : conjPermInvFun p_seq q_seq hp hq ⁻¹' E =
      (p.towerSet 0 ∩ E) ∪
        ⋃ j : ℕ, (stageShell p j ∩ (stageFloorPerm p_seq q_seq hp hq j).symm ⁻¹' E) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
    have hy_mem : y ∈ p.towerSet 0 ∪ ⋃ j : ℕ, stageShell p j := by
      rw [towerSet_zero_union_iUnion_stageShell]
      exact Set.mem_univ y
    rcases hy_mem with hy0 | hys
    · rw [conjPermInvFun_apply_towerSet_zero p_seq q_seq hp hq hy0]
      constructor
      · intro hyE
        exact Or.inl ⟨hy0, hyE⟩
      · rintro (⟨_, hyE⟩ | ⟨j, hyj, _⟩)
        · exact hyE
        · exact absurd hyj (Set.disjoint_left.mp (disjoint_towerSet_zero_stageShell p j) hy0)
    · rw [Set.mem_iUnion] at hys
      rcases hys with ⟨j, hyj⟩
      rw [conjPermInvFun_apply_stageShell p_seq q_seq hp hq hyj]
      constructor
      · intro hyE
        exact Or.inr ⟨j, hyj, hyE⟩
      · rintro (⟨hy0, _⟩ | ⟨j', hyj', hyE'⟩)
        · exact absurd hyj (Set.disjoint_left.mp (disjoint_towerSet_zero_stageShell p j) hy0)
        · have hjj' : j' = j := by
            by_contra hne
            exact Set.disjoint_left.mp (pairwiseDisjoint_stageShell p hne) hyj' hyj
          subst hjj'
          exact hyE'
  rw [hpre]
  refine ((p.measurableSet_towerSet 0).inter hE).union (MeasurableSet.iUnion fun j ↦ ?_)
  exact (measurableSet_stageShell p j).inter
    ((stageFloorPerm p_seq q_seq hp hq j).symm.measurable hE)

/-- The infinite product conjugating automorphism $\mathbf{P} = \prod_j \mathbf{P}_j$ on
`(PhaseSpace, phaseVol)`. -/
def conjPermEquiv (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) : PhaseSpace ≃ᵐ PhaseSpace where
  toFun := conjPermFun p_seq q_seq hp hq
  invFun := conjPermInvFun p_seq q_seq hp hq
  left_inv := conjPermInvFun_comp_conjPermFun p_seq q_seq hp hq
  right_inv := conjPermFun_comp_conjPermInvFun p_seq q_seq hp hq
  measurable_toFun := measurable_conjPermFun p_seq q_seq hp hq
  measurable_invFun := measurable_conjPermInvFun p_seq q_seq hp hq

lemma conjPermEquiv_apply_towerSet_zero (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {x : PhaseSpace}
    (hx : x ∈ (divergentParams p_seq q_seq hp hq).towerSet 0) :
    conjPermEquiv p_seq q_seq hp hq x = x :=
  conjPermFun_apply_towerSet_zero p_seq q_seq hp hq hx

lemma conjPermEquiv_symm_apply_towerSet_zero (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) {y : PhaseSpace}
    (hy : y ∈ (divergentParams p_seq q_seq hp hq).towerSet 0) :
    (conjPermEquiv p_seq q_seq hp hq).symm y = y :=
  conjPermInvFun_apply_towerSet_zero p_seq q_seq hp hq hy

lemma conjPermEquiv_apply_stageShell (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} {x : PhaseSpace}
    (hx : x ∈ stageShell (divergentParams p_seq q_seq hp hq) j) :
    conjPermEquiv p_seq q_seq hp hq x = stageFloorPerm p_seq q_seq hp hq j x :=
  conjPermFun_apply_stageShell p_seq q_seq hp hq hx

lemma conjPermEquiv_symm_apply_stageShell (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} {y : PhaseSpace}
    (hy : y ∈ stageShell (divergentParams p_seq q_seq hp hq) j) :
    (conjPermEquiv p_seq q_seq hp hq).symm y = (stageFloorPerm p_seq q_seq hp hq j).symm y :=
  conjPermInvFun_apply_stageShell p_seq q_seq hp hq hy

/-- `conjPermEquiv` preserves `phaseVol`. -/
theorem measurePreserving_conjPermEquiv (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) :
    MeasurePreserving (conjPermEquiv p_seq q_seq hp hq) phaseVol phaseVol := by
  let p := divergentParams p_seq q_seq hp hq
  let P := conjPermEquiv p_seq q_seq hp hq
  refine ⟨P.measurable, ?_⟩
  ext E hE
  rw [Measure.map_apply P.measurable hE]
  have hdisj_shells : Pairwise fun i j ↦ Disjoint (stageShell p i ∩ E) (stageShell p j ∩ E) :=
    fun i j hne ↦
      (pairwiseDisjoint_stageShell p hne).mono Set.inter_subset_left Set.inter_subset_left
  have hdisj_pre :
      Pairwise fun i j ↦ Disjoint (stageShell p i ∩ P ⁻¹' E) (stageShell p j ∩ P ⁻¹' E) :=
    fun i j hne ↦
      (pairwiseDisjoint_stageShell p hne).mono Set.inter_subset_left Set.inter_subset_left
  have hdisj0_E : Disjoint (p.towerSet 0 ∩ E) (⋃ j : ℕ, (stageShell p j ∩ E)) := by
    rw [Set.disjoint_iUnion_right]
    intro j
    exact (disjoint_towerSet_zero_stageShell p j).mono Set.inter_subset_left
      Set.inter_subset_left
  have hdisj0_pre : Disjoint (p.towerSet 0 ∩ P ⁻¹' E) (⋃ j : ℕ, (stageShell p j ∩ P ⁻¹' E)) := by
    rw [Set.disjoint_iUnion_right]
    intro j
    exact (disjoint_towerSet_zero_stageShell p j).mono Set.inter_subset_left
      Set.inter_subset_left
  have hE_split : E = (p.towerSet 0 ∩ E) ∪ ⋃ j : ℕ, (stageShell p j ∩ E) := by
    rw [← Set.iUnion_inter, ← Set.union_inter_distrib_right,
      towerSet_zero_union_iUnion_stageShell, Set.univ_inter]
  have hpre_split : P ⁻¹' E = (p.towerSet 0 ∩ P ⁻¹' E) ∪ ⋃ j : ℕ, (stageShell p j ∩ P ⁻¹' E) := by
    rw [← Set.iUnion_inter, ← Set.union_inter_distrib_right,
      towerSet_zero_union_iUnion_stageShell, Set.univ_inter]
  have h0_eq : p.towerSet 0 ∩ P ⁻¹' E = p.towerSet 0 ∩ E := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    refine and_congr_right fun hx0 ↦ ?_
    change conjPermEquiv p_seq q_seq hp hq x ∈ E ↔ x ∈ E
    rw [conjPermEquiv_apply_towerSet_zero p_seq q_seq hp hq hx0]
  have hj_meas : ∀ j : ℕ,
      phaseVol (stageShell p j ∩ P ⁻¹' E) = phaseVol (stageShell p j ∩ E) := fun j ↦ by
    let Pj := stageFloorPerm p_seq q_seq hp hq j
    have hPj_mp := measurePreserving_stageFloorPerm p_seq q_seq hp hq j
    have hset1 : stageShell p j ∩ P ⁻¹' E = Pj ⁻¹' (stageShell p j ∩ E) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hxj, hxE⟩
        change P x ∈ E at hxE
        rw [conjPermEquiv_apply_stageShell p_seq q_seq hp hq hxj] at hxE
        exact ⟨(stageFloorPerm_mem_stageShell_iff p_seq q_seq hp hq j x).mpr hxj, hxE⟩
      · rintro ⟨hxPj, hxE⟩
        have hxj : x ∈ stageShell p j :=
          (stageFloorPerm_mem_stageShell_iff p_seq q_seq hp hq j x).mp hxPj
        refine ⟨hxj, ?_⟩
        rw [conjPermEquiv_apply_stageShell p_seq q_seq hp hq hxj]
        exact hxE
    rw [hset1, hPj_mp.measure_preimage ((measurableSet_stageShell p j).inter hE).nullMeasurableSet]
  rw [hpre_split, measure_union hdisj0_pre
      (MeasurableSet.iUnion fun j ↦ (measurableSet_stageShell p j).inter (P.measurable hE)),
    measure_iUnion hdisj_pre
      (fun j ↦ (measurableSet_stageShell p j).inter (P.measurable hE)),
    h0_eq]
  simp_rw [hj_meas]
  conv_rhs => rw [hE_split]
  rw [measure_union hdisj0_E
      (MeasurableSet.iUnion fun j ↦ (measurableSet_stageShell p j).inter hE),
    measure_iUnion hdisj_shells (fun j ↦ (measurableSet_stageShell p j).inter hE)]

/-- The conjugate base automorphism $\mathbf{T} = \mathbf{P} \mathbf{S} \mathbf{P}^{-1}$ on
`(PhaseSpace, phaseVol)`. -/
def conjBaseEquiv (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) : PhaseSpace ≃ᵐ PhaseSpace :=
  (conjPermEquiv p_seq q_seq hp hq).symm.trans
    ((divergentParams p_seq q_seq hp hq).equiv.trans (conjPermEquiv p_seq q_seq hp hq))

lemma conjBaseEquiv_apply (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (x : PhaseSpace) :
    conjBaseEquiv p_seq q_seq hp hq x =
      conjPermEquiv p_seq q_seq hp hq
        ((divergentParams p_seq q_seq hp hq).equiv
          ((conjPermEquiv p_seq q_seq hp hq).symm x)) := by
  rfl

lemma conjBaseEquiv_iterate_apply (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (m : ℕ) (x : PhaseSpace) :
    (conjBaseEquiv p_seq q_seq hp hq : PhaseSpace → PhaseSpace)^[m] x =
      conjPermEquiv p_seq q_seq hp hq
        (((divergentParams p_seq q_seq hp hq).equiv : PhaseSpace → PhaseSpace)^[m]
          ((conjPermEquiv p_seq q_seq hp hq).symm x)) := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, MeasurableEquiv.apply_symm_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, conjBaseEquiv_apply,
      MeasurableEquiv.symm_apply_apply, Function.iterate_succ_apply']

/-- `conjBaseEquiv` preserves `phaseVol`. -/
theorem measurePreserving_conjBaseEquiv (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) :
    MeasurePreserving (conjBaseEquiv p_seq q_seq hp hq) phaseVol phaseVol :=
  let p := divergentParams p_seq q_seq hp hq
  let hP := measurePreserving_conjPermEquiv p_seq q_seq hp hq
  hP.comp (p.measurePreserving.comp (hP.symm (conjPermEquiv p_seq q_seq hp hq)))

private lemma perm_zpow_ofNat_apply (e : PhaseSpace ≃ᵐ PhaseSpace) (n : ℕ) (x : PhaseSpace) :
    ((e.toEquiv ^ (n : ℤ) : Equiv.Perm PhaseSpace) x) = (e : PhaseSpace → PhaseSpace)^[n] x := by
  rw [zpow_natCast]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]
    rfl

private lemma perm_zpow_neg_ofNat_apply (e : PhaseSpace ≃ᵐ PhaseSpace) (n : ℕ) (x : PhaseSpace) :
    ((e.toEquiv ^ (-(n : ℤ)) : Equiv.Perm PhaseSpace) x) =
      (e.symm : PhaseSpace → PhaseSpace)^[n] x := by
  rw [zpow_neg, zpow_natCast]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_inv_rev, Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]
    rfl

private lemma floorShift_mem_zpow (p : RankOneParams) (J k₁ k₂ : ℕ)
    (hk₁ : k₁ < p.height J) (hk₂ : k₂ < p.height J) {x : PhaseSpace}
    (hx : x ∈ p.floorSetIoi J k₁) :
    ∃ m : ℤ,
      ((p.equiv.toEquiv ^ m : Equiv.Perm PhaseSpace) x : ℝ) =
        (x : ℝ) - p.floorStart J k₁ + p.floorStart J k₂ := by
  rcases le_or_gt k₁ k₂ with hle | hlt
  · refine ⟨((k₂ - k₁ : ℕ) : ℤ), ?_⟩
    rw [perm_zpow_ofNat_apply]
    have hik : k₁ + (k₂ - k₁) < p.height J := by omega
    have h1 := (p.iterate_apply_floorSetIoi J hik hx).1
    rwa [show k₁ + (k₂ - k₁) = k₂ by omega] at h1
  · refine ⟨-(((k₁ - k₂ : ℕ) : ℤ)), ?_⟩
    rw [perm_zpow_neg_ofNat_apply]
    let y : PhaseSpace := ⟨(x : ℝ) - p.floorStart J k₁ + p.floorStart J k₂, by
      have hm := p.mem_floorSetIoi_iff.mp hx
      have h0 := p.floorStart_nonneg J hk₂
      rw [Set.mem_Ioi]
      linarith [hm.1]⟩
    have hy : y ∈ p.floorSetIoi J k₂ := by
      rw [p.mem_floorSetIoi_iff] at hx ⊢
      exact ⟨by dsimp [y]; linarith [hx.1], by dsimp [y]; linarith [hx.2]⟩
    have hik : k₂ + (k₁ - k₂) < p.height J := by omega
    obtain ⟨hval, _⟩ := p.iterate_apply_floorSetIoi J hik hy
    have heq_x : (p.equiv : PhaseSpace → PhaseSpace)^[k₁ - k₂] y = x := by
      ext1
      rw [hval, show k₂ + (k₁ - k₂) = k₁ by omega]
      dsimp [y]
      ring
    have hsymm_eq : (p.equiv.symm : PhaseSpace → PhaseSpace)^[k₁ - k₂] x = y := by
      rw [← heq_x]
      exact iterate_left_inv p.equiv.symm_apply_apply (k₁ - k₂) y
    rw [hsymm_eq]

private lemma stageFloorPerm_mem_fullGroup (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) (x : PhaseSpace) :
    ∃ k : ℤ, stageFloorPerm p_seq q_seq hp hq j x =
      ((divergentParams p_seq q_seq hp hq).equiv.toEquiv ^ k : Equiv.Perm PhaseSpace) x := by
  let p := divergentParams p_seq q_seq hp hq
  by_cases hex : ∃ m < p.height (j + 1), x ∈ p.floorSetIoi (j + 1) m
  · rcases hex with ⟨m, hm, hxm⟩
    have hπm : stagePermNat p_seq q_seq hp hq j m < p.height (j + 1) := by
      by_contra hge
      have hfix := stagePermNat_fixes_ge p_seq q_seq hp hq j _ (Nat.not_lt.mp hge)
      have heq := (stagePermNat p_seq q_seq hp hq j).injective hfix
      omega
    obtain ⟨hval, _⟩ := piecewiseFloorPerm_apply_floorSetIoi p (j + 1)
      (stagePermNat p_seq q_seq hp hq j) (stagePermNat_fixes_ge p_seq q_seq hp hq j) hm hxm
    obtain ⟨k, hk_val⟩ := floorShift_mem_zpow p (j + 1) m
      (stagePermNat p_seq q_seq hp hq j m) hm hπm hxm
    refine ⟨k, ?_⟩
    ext1
    exact hval.trans hk_val.symm
  · refine ⟨0, ?_⟩
    rw [zpow_zero, Equiv.Perm.one_apply]
    exact piecewiseFloorPerm_apply_of_fixed p (j + 1) _ _ fun m hm hxm ↦
      False.elim (hex ⟨m, hm, hxm⟩)

private lemma stageFloorPerm_symm_mem_fullGroup (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) (x : PhaseSpace) :
    ∃ k : ℤ, (stageFloorPerm p_seq q_seq hp hq j).symm x =
      ((divergentParams p_seq q_seq hp hq).equiv.toEquiv ^ k : Equiv.Perm PhaseSpace) x := by
  let Pj := stageFloorPerm p_seq q_seq hp hq j
  obtain ⟨k, hk⟩ := stageFloorPerm_mem_fullGroup p_seq q_seq hp hq j (Pj.symm x)
  refine ⟨-k, ?_⟩
  have heq : Pj (Pj.symm x) =
      ((divergentParams p_seq q_seq hp hq).equiv.toEquiv ^ k : Equiv.Perm PhaseSpace)
        (Pj.symm x) := hk
  rw [Pj.apply_symm_apply] at heq
  have hmul := congrArg
    (fun z ↦ (((divergentParams p_seq q_seq hp hq).equiv.toEquiv ^ (-k) :
      Equiv.Perm PhaseSpace)) z) heq
  rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply] at hmul
  exact hmul.symm

/-- **Full-group membership (`main.tex` line 43)**: `conjBaseEquiv` acts pointwise as an integer
power of `divergentParams.equiv`, so $\mathbf{T} \in [\mathbf{S}]$. -/
theorem conjBaseEquiv_mem_fullGroup (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (x : PhaseSpace) :
    ∃ k : ℤ, conjBaseEquiv p_seq q_seq hp hq x =
      ((divergentParams p_seq q_seq hp hq).equiv.toEquiv ^ k : Equiv.Perm PhaseSpace) x := by
  let p := divergentParams p_seq q_seq hp hq
  let P := conjPermEquiv p_seq q_seq hp hq
  have hP_full : ∀ z : PhaseSpace, ∃ a : ℤ,
      P z = ((p.equiv.toEquiv ^ a : Equiv.Perm PhaseSpace) z) := by
    intro z
    have hz : z ∈ p.towerSet 0 ∪ ⋃ j : ℕ, stageShell p j := by
      rw [towerSet_zero_union_iUnion_stageShell]
      exact Set.mem_univ z
    rcases hz with hz0 | hzs
    · refine ⟨0, ?_⟩
      rw [zpow_zero, Equiv.Perm.one_apply]
      exact conjPermEquiv_apply_towerSet_zero p_seq q_seq hp hq hz0
    · rw [Set.mem_iUnion] at hzs
      rcases hzs with ⟨j, hzj⟩
      rw [conjPermEquiv_apply_stageShell p_seq q_seq hp hq hzj]
      exact stageFloorPerm_mem_fullGroup p_seq q_seq hp hq j z
  have hP_symm_full : ∀ z : PhaseSpace, ∃ b : ℤ,
      P.symm z = ((p.equiv.toEquiv ^ b : Equiv.Perm PhaseSpace) z) := by
    intro z
    have hz : z ∈ p.towerSet 0 ∪ ⋃ j : ℕ, stageShell p j := by
      rw [towerSet_zero_union_iUnion_stageShell]
      exact Set.mem_univ z
    rcases hz with hz0 | hzs
    · refine ⟨0, ?_⟩
      rw [zpow_zero, Equiv.Perm.one_apply]
      exact conjPermEquiv_symm_apply_towerSet_zero p_seq q_seq hp hq hz0
    · rw [Set.mem_iUnion] at hzs
      rcases hzs with ⟨j, hzj⟩
      rw [conjPermEquiv_symm_apply_stageShell p_seq q_seq hp hq hzj]
      exact stageFloorPerm_symm_mem_fullGroup p_seq q_seq hp hq j z
  obtain ⟨b, hb⟩ := hP_symm_full x
  obtain ⟨a, ha⟩ := hP_full (p.equiv (P.symm x))
  refine ⟨a + 1 + b, ?_⟩
  rw [conjBaseEquiv_apply]
  change P (p.equiv (P.symm x)) = _
  rw [ha, hb]
  change ((p.equiv.toEquiv ^ a : Equiv.Perm PhaseSpace)
    ((p.equiv.toEquiv ^ (1 : ℤ) : Equiv.Perm PhaseSpace)
      ((p.equiv.toEquiv ^ b : Equiv.Perm PhaseSpace) x))) = _
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add, add_assoc]

end ConjBase

/-! ### 4. Exact Image Identities (1) and (2) on $A = X_0$ -/

section ImageIdentities

private lemma floorSetIoi_zero_eq_towerSet_zero (p : RankOneParams) :
    p.floorSetIoi 0 0 = p.towerSet 0 := by
  have h := p.biUnion_floorSetIoi 0
  rw [p.height_zero] at h
  simpa using h

private lemma conjBaseEquiv_apply_floor0_stage (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) {j : ℕ}
    (hj : j % 4 = 1 ∨ j % 4 = 2) {n : ℕ}
    (hn1 : blockStartIdx p_seq q_seq hp hq j < n)
    (hn2 : n ≤ blockEndIdx p_seq q_seq hp hq j)
    {x : PhaseSpace} (hx : x ∈ (divergentParams p_seq q_seq hp hq).floorSetIoi 0 0) :
    (conjBaseEquiv p_seq q_seq hp hq : PhaseSpace → PhaseSpace)^[q_seq n] x =
      (divergentParams p_seq q_seq hp hq).equiv^[
        if j % 4 = 1 then p_seq n + 2 * (divergentParams p_seq q_seq hp hq).height j
        else p_seq n] x := by
  let p := divergentParams p_seq q_seq hp hq
  have hx' : x ∈ p.floorSetIoi 0 0 := hx
  have hx0 : x ∈ p.towerSet 0 := floorSetIoi_zero_eq_towerSet_zero p ▸ hx'
  have hxtj : x ∈ p.towerSet j := towerSet_mono p (Nat.zero_le j) hx0
  have hx_bi := hxtj
  rw [towerSet_eq_biUnion_two_mul_height p_seq q_seq hp hq hj, Set.mem_iUnion₂] at hx_bi
  rcases hx_bi with ⟨k, hk, hxk⟩
  rw [Finset.mem_range] at hk
  change k < 2 * p.height j at hk
  change x ∈ p.floorSetIoi (j + 1) k at hxk
  have hb := permStage_pq_bounds p_seq q_seq hp hq hj hn1 hn2
  change 2 * p.height j ≤ p_seq n ∧ p_seq n + 4 * p.height j < p.height (j + 1) ∧
    2 * p.height j ≤ q_seq n ∧ q_seq n + 4 * p.height j < p.height (j + 1) at hb
  let m : ℕ := if j % 4 = 1 then p_seq n + 2 * p.height j else p_seq n
  have hq_lt : k + q_seq n < p.height (j + 1) := by omega
  have hm_lt : k + m < p.height (j + 1) := by
    dsimp only [m]
    split_ifs <;> omega
  obtain ⟨hq_val, hq_mem⟩ := p.iterate_apply_floorSetIoi (j + 1) hq_lt hxk
  obtain ⟨hm_val, _⟩ := p.iterate_apply_floorSetIoi (j + 1) hm_lt hxk
  have hq_ge : 2 * p.height j ≤ k + q_seq n := by omega
  have hshell : (p.equiv : PhaseSpace → PhaseSpace)^[q_seq n] x ∈ stageShell p j := by
    refine ⟨p.floorSetIoi_subset_tower (j + 1) hq_lt hq_mem, fun hmem0 ↦ ?_⟩
    rw [towerSet_eq_biUnion_two_mul_height p_seq q_seq hp hq hj, Set.mem_iUnion₂] at hmem0
    rcases hmem0 with ⟨k', hk', hxk'⟩
    rw [Finset.mem_range] at hk'
    have hhh := (permStage_cut_and_spacers p_seq q_seq hp hq hj).2.2
    change k' < 2 * p.height j at hk'
    change p.height (j + 1) = 2 * p.height j + permStageSpacer p_seq q_seq hp hq j (p.height j)
      at hhh
    have hk'_lt : k' < p.height (j + 1) := by omega
    exact Set.disjoint_left.mp
      (p.pairwiseDisjoint_floorSetIoi (j + 1)
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hq_lt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hk'_lt)) (by omega))
      hq_mem hxk'
  rw [conjBaseEquiv_iterate_apply, conjPermEquiv_symm_apply_towerSet_zero p_seq q_seq hp hq hx0,
    conjPermEquiv_apply_stageShell p_seq q_seq hp hq hshell]
  obtain ⟨hperm_val, _⟩ := piecewiseFloorPerm_apply_floorSetIoi p (j + 1)
    (stagePermNat p_seq q_seq hp hq j) (stagePermNat_fixes_ge p_seq q_seq hp hq j) hq_lt hq_mem
  have hπ_eq : stagePermNat p_seq q_seq hp hq j (k + q_seq n) = k + m := by
    have h_src := stagePermNat_apply_src p_seq q_seq hp hq hj hn1 hn2 hk
    change stagePermNat p_seq q_seq hp hq j (q_seq n + k) =
      (if j % 4 = 1 then p_seq n + 2 * p.height j + k else p_seq n + k) at h_src
    rw [Nat.add_comm k (q_seq n), h_src]
    dsimp only [m]
    split_ifs <;> omega
  change (stageFloorPerm p_seq q_seq hp hq j
      ((p.equiv : PhaseSpace → PhaseSpace)^[q_seq n] x)) =
    (p.equiv : PhaseSpace → PhaseSpace)^[m] x
  dsimp only [stageFloorPerm]
  ext1
  rw [hperm_val, hq_val, hπ_eq, hm_val]
  ring

/-- **Image identity `(1)` (`main.tex` lines 148–149)** for odd-type permutation stages
`j % 4 = 1`: on $n \in (n_j, N_j]$, $\mathbf{T}^{q(n)} A = \mathbf{S}^{p(n) + 2h_j} A$ and
$\mathbf{T}^{q(n)} A \cap \mathbf{S}^{p(n)} A = \emptyset$. -/
theorem conjBaseEquiv_image_odd (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 1) {n : ℕ}
    (hn1 : blockStartIdx p_seq q_seq hp hq j < n)
    (hn2 : n ≤ blockEndIdx p_seq q_seq hp hq j) :
    let p := divergentParams p_seq q_seq hp hq
    let A := p.floorSetIoi 0 0
    let T_base := conjBaseEquiv p_seq q_seq hp hq
    (T_base : PhaseSpace → PhaseSpace)^[q_seq n] '' A =
      (p.equiv : PhaseSpace → PhaseSpace)^[p_seq n + 2 * p.height j] '' A ∧
    Disjoint ((T_base : PhaseSpace → PhaseSpace)^[q_seq n] '' A)
      ((p.equiv : PhaseSpace → PhaseSpace)^[p_seq n] '' A) := by
  intro p A T_base
  have hj12 : j % 4 = 1 ∨ j % 4 = 2 := Or.inl hj
  have himg_eq : (T_base : PhaseSpace → PhaseSpace)^[q_seq n] '' A =
      (p.equiv : PhaseSpace → PhaseSpace)^[p_seq n + 2 * p.height j] '' A := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      have h := conjBaseEquiv_apply_floor0_stage p_seq q_seq hp hq hj12 hn1 hn2 hxA
      rw [ite_eq_left hj] at h
      exact ⟨x, hxA, h.symm⟩
    · rintro ⟨x, hxA, rfl⟩
      have h := conjBaseEquiv_apply_floor0_stage p_seq q_seq hp hq hj12 hn1 hn2 hxA
      rw [ite_eq_left hj] at h
      exact ⟨x, hxA, h⟩
  refine ⟨himg_eq, ?_⟩
  rw [himg_eq, Set.disjoint_left]
  rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx_eq⟩
  have hx₁' : x₁ ∈ p.floorSetIoi 0 0 := hx₁
  have hx₂' : x₂ ∈ p.floorSetIoi 0 0 := hx₂
  have h1 := floorSetIoi_zero_eq_towerSet_zero p ▸ hx₁'
  have h2 := floorSetIoi_zero_eq_towerSet_zero p ▸ hx₂'
  have h1t : x₁ ∈ p.towerSet j := towerSet_mono p (Nat.zero_le j) h1
  have h2t : x₂ ∈ p.towerSet j := towerSet_mono p (Nat.zero_le j) h2
  rw [towerSet_eq_biUnion_two_mul_height p_seq q_seq hp hq hj12, Set.mem_iUnion₂] at h1t h2t
  rcases h1t with ⟨k₁, hk₁, hxk₁⟩
  rcases h2t with ⟨k₂, hk₂, hxk₂⟩
  rw [Finset.mem_range] at hk₁ hk₂
  change k₁ < 2 * p.height j at hk₁
  change k₂ < 2 * p.height j at hk₂
  change x₁ ∈ p.floorSetIoi (j + 1) k₁ at hxk₁
  change x₂ ∈ p.floorSetIoi (j + 1) k₂ at hxk₂
  have hb := permStage_pq_bounds p_seq q_seq hp hq hj12 hn1 hn2
  change 2 * p.height j ≤ p_seq n ∧ p_seq n + 4 * p.height j < p.height (j + 1) ∧
    2 * p.height j ≤ q_seq n ∧ q_seq n + 4 * p.height j < p.height (j + 1) at hb
  have hl₁ : k₁ + (p_seq n + 2 * p.height j) < p.height (j + 1) := by omega
  have hl₂ : k₂ + p_seq n < p.height (j + 1) := by omega
  have hm₁ := (p.iterate_apply_floorSetIoi (j + 1) hl₁ hxk₁).2
  have hm₂ := (p.iterate_apply_floorSetIoi (j + 1) hl₂ hxk₂).2
  rw [hx_eq] at hm₂
  exact Set.disjoint_left.mp
    (p.pairwiseDisjoint_floorSetIoi (j + 1)
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hl₁))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hl₂)) (by omega))
    hm₁ hm₂

/-- **Image identity `(2)` (`main.tex` line 159)** for even-type permutation stages
`j % 4 = 2`: on $n \in (n_j, N_j]$, $\mathbf{T}^{q(n)} A = \mathbf{S}^{p(n)} A$. -/
theorem conjBaseEquiv_image_even (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 2) {n : ℕ}
    (hn1 : blockStartIdx p_seq q_seq hp hq j < n)
    (hn2 : n ≤ blockEndIdx p_seq q_seq hp hq j) :
    let p := divergentParams p_seq q_seq hp hq
    let A := p.floorSetIoi 0 0
    let T_base := conjBaseEquiv p_seq q_seq hp hq
    (T_base : PhaseSpace → PhaseSpace)^[q_seq n] '' A =
      (p.equiv : PhaseSpace → PhaseSpace)^[p_seq n] '' A := by
  intro p A T_base
  have hj12 : j % 4 = 1 ∨ j % 4 = 2 := Or.inr hj
  have hne1 : j % 4 ≠ 1 := by omega
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hxA, rfl⟩
    have h := conjBaseEquiv_apply_floor0_stage p_seq q_seq hp hq hj12 hn1 hn2 hxA
    rw [ite_eq_right hne1] at h
    exact ⟨x, hxA, h.symm⟩
  · rintro ⟨x, hxA, rfl⟩
    have h := conjBaseEquiv_apply_floor0_stage p_seq q_seq hp hq hj12 hn1 hn2 hxA
    rw [ite_eq_right hne1] at h
    exact ⟨x, hxA, h⟩

end ImageIdentities

end Papers.arxiv_2410_11787
