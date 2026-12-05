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

public import PaperLib.Dynamics.KoopmanOperator.Basic
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics
public import Papers.arxiv_2410_11787.SpectralProperties
public import Papers.arxiv_2410_11787.UnitarySpectrum

/-!
# Weak Operator Limits Along Multi-Block Katok-Spacer Stages

Formalizes Katok-spacer multi-block configurations `HasKatokStageAt` and `HasAllKatokStages` for
cutting-and-stacking rank-one automorphisms, together with weak operator convergence of powers
`U ^ (height (jseq q₀) + D)` to arbitrary sub-Markovian polynomials `∑ i, (a i / 2^M) U^{n i}`.

## Main declarations

- `Papers.«arxiv-2410.11787».RankOneParams.HasKatokStageAt`: Katok-spacer multi-block geometry at
  a single stage `j`.
- `Papers.«arxiv-2410.11787».RankOneParams.HasAllKatokStages`,
  `Papers.«arxiv-2410.11787».RankOneParams.hasAllKatokStages_def`,
  `Papers.«arxiv-2410.11787».RankOneParams.hasAllKatokStages_iff`: existence of Katok-spacer
  stages for every finite exponent tuple and dyadic sub-Markovian weight tuple.
- `Papers.«arxiv-2410.11787».RankOneParams.tendsto_inner_koopmanOp_katok`: weak operator
  convergence to `∑ i, (a i / 2^M) U^{n i}` along Katok-spacer stages.

## Source correspondence

Corresponds to the Katok-spacer modification in Section 3 (`\bf Modification. \rm`) of
`arXiv:2410.11787`.

## Formalization notes

The two-block Katok-spacer formula analysis is treated in `PoissonSimpleSpectrum.lean` and
`KatokTwoBlock.lean`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2410_11787

namespace RankOneParams

variable (p : RankOneParams)

/-! ### Weak Operator Convergence Along Multi-Block Katok-Spacer Stages -/

private lemma katok_sum_prefix_add_le {K : ℕ} (a : Fin K → ℕ) (i : Fin K) :
    (∑ i' ∈ Finset.univ.filter (· < i), a i') + a i ≤ ∑ i' : Fin K, a i' := by
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_le := Finset.sum_le_sum_of_subset hsub (f := a)
  rw [Finset.sum_insert (by simp)] at hsum_le
  omega

lemma katok_block_start_add_lt {K : ℕ} (a : Fin K → ℕ) (q M r_j : ℕ)
    (hr : r_j = 2 ^ M * 2 ^ q) (hsum : ∑ i : Fin K, a i < 2 ^ M) (i : Fin K) {u : ℕ}
    (hu : u < a i * 2 ^ q) :
    (∑ i' ∈ Finset.univ.filter (· < i), a i' * 2 ^ q) + u < r_j := by
  have hle : (∑ i' ∈ Finset.univ.filter (· < i), a i' * 2 ^ q) + a i * 2 ^ q ≤
      (∑ i' : Fin K, a i') * 2 ^ q := by
    rw [← Finset.sum_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (katok_sum_prefix_add_le a i)
  calc
    (∑ i' ∈ Finset.univ.filter (· < i), a i' * 2 ^ q) + u
        < (∑ i' ∈ Finset.univ.filter (· < i), a i' * 2 ^ q) + a i * 2 ^ q :=
      Nat.add_lt_add_left hu _
    _ ≤ (∑ i' : Fin K, a i') * 2 ^ q := hle
    _ ≤ 2 ^ M * 2 ^ q := Nat.mul_le_mul_right _ hsum.le
    _ = r_j := hr.symm

/-- Katok-spacer stage block configuration at stage `j` approximating `∑ i, (a i / 2^M) U^{n i}`
with block factor `2^q`. -/
structure HasKatokStageAt (j : ℕ) (K : ℕ) (n a : Fin K → ℕ) (M q : ℕ) : Prop where
  /-- Number of columns equals `2 ^ M * 2 ^ q`. -/
  hr_eq : p.r j = 2 ^ M * 2 ^ q
  /-- At least one block term. -/
  hK : 1 ≤ K
  /-- Each dyadic numerator is positive. -/
  ha_pos : ∀ i, 1 ≤ a i
  /-- Dyadic weights strictly sum to less than `1`. -/
  hsum_lt : ∑ i : Fin K, a i < 2 ^ M
  /-- Refinement factor `q ≥ 1`. -/
  hq_pos : 1 ≤ q
  /-- On block `i` of length `a i * 2 ^ q`, the first `a i * 2 ^ q - 1` columns have spacer
  `D - n i` where `D = 2 * Finset.univ.sup n + 1`, and the last column has spacer `height j + D`.
  -/
  hs_block : ∀ (i : Fin K) (u : ℕ) (hu : u < a i * 2 ^ q),
    let start : ℕ := (∑ i' ∈ Finset.univ.filter (· < i), a i' * 2 ^ q)
    let D : ℕ := 2 * Finset.univ.sup n + 1
    p.s j ⟨start + u, katok_block_start_add_lt a q M (p.r j) hr_eq hsum_lt i hu⟩ =
      if u + 1 < a i * 2 ^ q then D - n i else p.height j + D
  /-- Trailing columns beyond all blocks have spacer `height j + D`. -/
  hs_tail : ∀ (c : Fin (p.r j)),
    (∑ i : Fin K, a i) * 2 ^ q ≤ (c : ℕ) →
    p.s j c = p.height j + (2 * Finset.univ.sup n + 1)

private lemma katok_block_disjoint_of_ne {K : ℕ} (a : Fin K → ℕ) (q : ℕ)
    {i₁ i₂ : Fin K} (hne : i₁ ≠ i₂) {u₁ u₂ : ℕ}
    (hu₁ : u₁ < a i₁ * 2 ^ q) (hu₂ : u₂ < a i₂ * 2 ^ q) :
    (∑ i' ∈ Finset.univ.filter (· < i₁), a i' * 2 ^ q) + u₁ ≠
      (∑ i' ∈ Finset.univ.filter (· < i₂), a i' * 2 ^ q) + u₂ := by
  wlog hlt : i₁ < i₂ generalizing i₁ i₂ u₁ u₂
  · exact (this hne.symm hu₂ hu₁ (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  have hsub : insert i₁ (Finset.univ.filter (· < i₁)) ⊆ Finset.univ.filter (· < i₂) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with rfl | hx
    · exact hlt
    · exact hx.trans hlt
  have hle : (∑ i' ∈ Finset.univ.filter (· < i₁), a i' * 2 ^ q) + a i₁ * 2 ^ q ≤
      ∑ i' ∈ Finset.univ.filter (· < i₂), a i' * 2 ^ q := by
    have hs := Finset.sum_le_sum_of_subset hsub (f := fun i' ↦ a i' * 2 ^ q)
    rw [Finset.sum_insert (by simp)] at hs
    omega
  omega

lemma phaseVol_katok_col_shift_eq {j₀ j : ℕ} (hj₀ : j₀ ≤ j)
    {i₀ k₀ : ℕ} (_hi₀ : i₀ < p.height j₀) (hk₀ : k₀ < p.height j₀)
    {c : ℕ} (hc : c + 1 < p.r j) {D m : ℕ} (hm : m ≤ D)
    (hs : p.s j ⟨c, by omega⟩ = D - m) {b : ℕ} (hb : b < p.height j) :
    let A : Set PhaseSpace := p.floorSetIoi j₀ i₀
    let B : Set PhaseSpace := p.floorSetIoi j₀ k₀
    phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D]) ⁻¹' A ∩
        (B ∩ p.floorSetIoi (j + 1) (p.colStart j c + b))) =
      phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
        (B ∩ p.floorSetIoi (j + 1) (p.colStart j (c + 1) + b))) := by
  intro A B
  let S : ℕ := p.height j + p.s j ⟨c, by omega⟩
  have hS_add : p.height j + D = m + S := by omega
  have hcol_succ : p.colStart j (c + 1) =
      p.colStart j c + p.height j + p.s j ⟨c, by omega⟩ := by
    rw [p.colStart_succ j c, dite_eq_left (by omega)]
  have hc1_lt : p.colStart j (c + 1) + b < p.height (j + 1) :=
    Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c + 1, hc⟩ hb)
  have hS_eq : (p.colStart j c + b) + S = p.colStart j (c + 1) + b := by
    dsimp only [S]
    omega
  have himg_col : ((p.equiv : PhaseSpace → PhaseSpace)^[S]) ''
      p.floorSetIoi (j + 1) (p.colStart j c + b) =
      p.floorSetIoi (j + 1) (p.colStart j (c + 1) + b) := by
    rw [← hS_eq]
    exact p.image_iterate_floorSetIoi (j + 1) (by omega)
  have hpre_col : ((p.equiv : PhaseSpace → PhaseSpace)^[S]) ⁻¹'
      p.floorSetIoi (j + 1) (p.colStart j (c + 1) + b) =
      p.floorSetIoi (j + 1) (p.colStart j c + b) := by
    rw [← hS_eq]
    exact p.preimage_iterate_floorSetIoi (j + 1) (by omega)
  obtain ⟨SB, hSB, hEB⟩ := p.floorSetIoi_sub_floorSetIoi j₀ hj₀ hk₀
  have hB_same : ∀ x : PhaseSpace, x ∈ p.floorSetIoi (j + 1) (p.colStart j c + b) →
      (x ∈ B ↔ (p.equiv : PhaseSpace → PhaseSpace)^[S] x ∈ B) := by
    intro x hx
    have hx' : (p.equiv : PhaseSpace → PhaseSpace)^[S] x ∈
        p.floorSetIoi (j + 1) (p.colStart j (c + 1) + b) := himg_col ▸ ⟨x, hx, rfl⟩
    have hxb : x ∈ p.floorSetIoi j b := by
      rw [p.floorSetIoi_eq_biUnion_cols j hb]
      exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_range.mpr (by omega), hx⟩
    have hx'b : (p.equiv : PhaseSpace → PhaseSpace)^[S] x ∈ p.floorSetIoi j b := by
      rw [p.floorSetIoi_eq_biUnion_cols j hb]
      exact Set.mem_iUnion₂.mpr ⟨c + 1, Finset.mem_range.mpr hc, hx'⟩
    by_cases hbS : b ∈ SB
    · have hsub : p.floorSetIoi j b ⊆ B := by
        dsimp only [B]; rw [hEB]; exact Set.subset_biUnion_of_mem hbS
      exact ⟨fun _ ↦ hsub hx'b, fun _ ↦ hsub hxb⟩
    · have hdisj : Disjoint B (p.floorSetIoi j b) := by
        dsimp only [B]; rw [hEB, Set.disjoint_iUnion₂_left]
        intro b' hb'S
        exact p.pairwiseDisjoint_floorSetIoi j
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSB b' hb'S)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hb))
          (fun heq ↦ hbS (heq ▸ hb'S))
      exact ⟨fun h1 ↦ absurd hxb (Set.disjoint_left.mp hdisj h1),
        fun h2 ↦ absurd hx'b (Set.disjoint_left.mp hdisj h2)⟩
  have hpre_eq : ((p.equiv : PhaseSpace → PhaseSpace)^[S]) ⁻¹'
      (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
        (B ∩ p.floorSetIoi (j + 1) (p.colStart j (c + 1) + b))) =
      ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D]) ⁻¹' A ∩
        (B ∩ p.floorSetIoi (j + 1) (p.colStart j c + b)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    rw [← Function.iterate_add_apply, ← hS_add]
    change ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D] x ∈ A ∧
        (p.equiv : PhaseSpace → PhaseSpace)^[S] x ∈ B ∧
        x ∈ (p.equiv : PhaseSpace → PhaseSpace)^[S] ⁻¹'
          p.floorSetIoi (j + 1) (p.colStart j (c + 1) + b)) ↔ _
    rw [hpre_col]
    refine ⟨fun ⟨hxA, hx'B, hxcol⟩ ↦ ⟨hxA, (hB_same x hxcol).mpr hx'B, hxcol⟩,
      fun ⟨hxA, hxB, hxcol⟩ ↦ ⟨hxA, (hB_same x hxcol).mp hxB, hxcol⟩⟩
  have hSmp := p.measurePreserving.iterate S
  have hBm : MeasurableSet B := p.measurableSet_floorSetIoi j₀ k₀
  have hAm : MeasurableSet A := p.measurableSet_floorSetIoi j₀ i₀
  have hmeas : MeasurableSet (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
      (B ∩ p.floorSetIoi (j + 1) (p.colStart j (c + 1) + b))) :=
    ((p.measurePreserving.iterate m).measurable hAm).inter
      (hBm.inter (p.measurableSet_floorSetIoi (j + 1) _))
  rw [← hpre_eq, hSmp.measure_preimage hmeas.nullMeasurableSet]

lemma phaseVol_katok_col_diff_bound {j₀ j : ℕ} (hj₀ : j₀ ≤ j)
    {i₀ k₀ : ℕ} (hi₀ : i₀ < p.height j₀) (hk₀ : k₀ < p.height j₀)
    (c₁ c₂ : Fin (p.r j)) (m : ℕ) (hm : m ≤ p.height j) :
    let A : Set PhaseSpace := p.floorSetIoi j₀ i₀
    let B : Set PhaseSpace := p.floorSetIoi j₀ k₀
    ‖((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
        (B ∩ ⋃ b ∈ Finset.range (p.height j),
          p.floorSetIoi (j + 1) (p.colStart j c₁ + b)))).toReal : ℂ) -
      ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
        (B ∩ ⋃ b ∈ Finset.range (p.height j),
          p.floorSetIoi (j + 1) (p.colStart j c₂ + b)))).toReal : ℂ)‖ ≤
      (m : ℝ) * p.floorLen (j + 1) := by
  intro A B
  have hAm : MeasurableSet A := p.measurableSet_floorSetIoi j₀ i₀
  have hBm : MeasurableSet B := p.measurableSet_floorSetIoi j₀ k₀
  obtain ⟨SA, hSA, hEA⟩ := p.floorSetIoi_sub_floorSetIoi j₀ hj₀ hi₀
  obtain ⟨SB, hSB, hEB⟩ := p.floorSetIoi_sub_floorSetIoi j₀ hj₀ hk₀
  let col : Fin (p.r j) → ℕ → Set PhaseSpace := fun c b ↦
    p.floorSetIoi (j + 1) (p.colStart j c + b)
  let expr : Fin (p.r j) → ℝ := fun c ↦
    (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
      (B ∩ ⋃ b ∈ Finset.range (p.height j), col c b))).toReal
  have hsplit : ∀ c : Fin (p.r j),
      expr c = ∑ b ∈ Finset.range (p.height j),
        (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ (B ∩ col c b))).toReal := by
    intro c
    dsimp only [expr]
    have hdisj : (Finset.range (p.height j) : Set ℕ).PairwiseDisjoint fun b ↦
        ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ (B ∩ col c b) := by
      intro b₁ hb₁ b₂ hb₂ hne
      rw [Finset.mem_coe, Finset.mem_range] at hb₁ hb₂
      have h1 := Nat.lt_of_succ_lt (p.colStart_add_lt_top j c hb₁)
      have h2 := Nat.lt_of_succ_lt (p.colStart_add_lt_top j c hb₂)
      exact (p.pairwiseDisjoint_floorSetIoi (j + 1)
        (Finset.mem_coe.mpr (Finset.mem_range.mpr h1))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr h2))
        (by omega : p.colStart j c + b₁ ≠ p.colStart j c + b₂)).mono
        Set.inter_subset_right Set.inter_subset_right |>.mono
        Set.inter_subset_right Set.inter_subset_right
    rw [Set.inter_iUnion₂, Set.inter_iUnion₂, measure_biUnion_finset hdisj fun b _ ↦
        ((p.measurePreserving.iterate m).measurable hAm).inter
          (hBm.inter (p.measurableSet_floorSetIoi (j + 1) _)),
      ENNReal.toReal_sum fun b _ ↦ ne_top_of_le_ne_top (p.volume_floorSetIoi_ne_top (j + 1) _)
        (measure_mono (Set.inter_subset_right.trans Set.inter_subset_right))]
  have hinterior : ∀ (c : Fin (p.r j)) {b : ℕ}, b + m < p.height j →
      phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ (B ∩ col c b)) =
        if b + m ∈ SA ∧ b ∈ SB then ENNReal.ofReal (p.floorLen (j + 1)) else 0 := by
    intro c b hbm
    have hb : b < p.height j := by omega
    have hcbm : p.colStart j c + b + m < p.height (j + 1) := by
      have hbm1 := Nat.lt_of_succ_lt (p.colStart_add_lt_top j c hbm)
      omega
    have himg : ((p.equiv : PhaseSpace → PhaseSpace)^[m]) '' col c b = col c (b + m) := by
      dsimp only [col]
      rw [← add_assoc]
      exact p.image_iterate_floorSetIoi (j + 1) hcbm
    have hsub_col : ∀ {b' : ℕ} (hb' : b' < p.height j), col c b' ⊆ p.floorSetIoi j b' := by
      intro b' hb'
      rw [p.floorSetIoi_eq_biUnion_cols j hb']
      exact Set.subset_biUnion_of_mem (u := fun c' ↦ p.floorSetIoi (j + 1) (p.colStart j c' + b'))
        (Finset.mem_range.mpr c.2)
    by_cases hmem : b + m ∈ SA ∧ b ∈ SB
    · have hBsub : col c b ⊆ B := by
        refine (hsub_col hb).trans ?_
        dsimp only [B]; rw [hEB]
        exact Set.subset_biUnion_of_mem hmem.2
      have hAsub : col c b ⊆ ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A := by
        intro x hx
        have hx' : (p.equiv : PhaseSpace → PhaseSpace)^[m] x ∈ col c (b + m) :=
          himg ▸ ⟨x, hx, rfl⟩
        have hsubA : p.floorSetIoi j (b + m) ⊆ A := by
          dsimp only [A]; rw [hEA]; exact Set.subset_biUnion_of_mem hmem.1
        exact hsubA (hsub_col hbm hx')
      simp only [hmem, and_self, ↓reduceIte, Set.inter_eq_right.mpr hBsub,
        Set.inter_eq_right.mpr hAsub]
      exact p.volume_floorSetIoi (j + 1) _
    · simp only [hmem, ↓reduceIte]
      by_cases hbS : b ∈ SB
      · have hdisjA : Disjoint A (p.floorSetIoi j (b + m)) := by
          dsimp only [A]; rw [hEA, Set.disjoint_iUnion₂_left]
          intro a haS
          exact p.pairwiseDisjoint_floorSetIoi j
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSA a haS)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr hbm))
            (fun heq ↦ hmem ⟨heq ▸ haS, hbS⟩)
        have hinter_empty : ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
            (B ∩ col c b) = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
            not_and]
          intro hxA _ hxcol
          have hx' : (p.equiv : PhaseSpace → PhaseSpace)^[m] x ∈ col c (b + m) :=
            himg ▸ ⟨x, hxcol, rfl⟩
          exact Set.disjoint_left.mp hdisjA hxA (hsub_col hbm hx')
        rw [hinter_empty, measure_empty]
      · have hdisjB : Disjoint B (p.floorSetIoi j b) := by
          dsimp only [B]; rw [hEB, Set.disjoint_iUnion₂_left]
          intro b' hb'S
          exact p.pairwiseDisjoint_floorSetIoi j
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSB b' hb'S)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr hb))
            (fun heq ↦ hbS (heq ▸ hb'S))
        have hinter_empty : ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
            (B ∩ col c b) = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
            not_and]
          intro _ hxB hxcol
          exact Set.disjoint_left.mp hdisjB hxB (hsub_col hb hxcol)
        rw [hinter_empty, measure_empty]
  have hreal_norm : ‖(expr c₁ : ℂ) - (expr c₂ : ℂ)‖ = |expr c₁ - expr c₂| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal_norm, hsplit c₁, hsplit c₂, ← Finset.sum_sub_distrib]
  let good : Finset ℕ := (Finset.range (p.height j)).filter fun b ↦ b + m < p.height j
  let top : Finset ℕ := (Finset.range (p.height j)).filter fun b ↦ ¬ b + m < p.height j
  have htop_card : top.card ≤ m := by
    have hsub : top ⊆ (Finset.range m).image fun k ↦ p.height j - m + k := by
      intro b hb
      rw [Finset.mem_filter, Finset.mem_range, not_lt] at hb
      rw [Finset.mem_image]
      refine ⟨b - (p.height j - m), Finset.mem_range.mpr ?_, ?_⟩ <;> omega
    exact (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans_eq (Finset.card_range m)
  have hpart_sum : ∑ b ∈ Finset.range (p.height j),
      ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ (B ∩ col c₁ b))).toReal -
        (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ (B ∩ col c₂ b))).toReal) =
      ∑ b ∈ top,
      ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ (B ∩ col c₁ b))).toReal -
        (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ (B ∩ col c₂ b))).toReal) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p.height j))
      (fun b ↦ b + m < p.height j)]
    have hgood0 : ∑ b ∈ good,
        ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ (B ∩ col c₁ b))).toReal -
          (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ (B ∩ col c₂ b))).toReal) =
        0 := Finset.sum_eq_zero fun b hb ↦ by
      have hbm := (Finset.mem_filter.mp hb).2
      rw [hinterior c₁ hbm, hinterior c₂ hbm, sub_self]
    change (∑ b ∈ good, _) + (∑ b ∈ top, _) = _
    rw [hgood0, zero_add]
  rw [hpart_sum]
  calc
    |∑ b ∈ top,
        ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ (B ∩ col c₁ b))).toReal -
          (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
            (B ∩ col c₂ b))).toReal)|
        ≤ ∑ b ∈ top,
          |(phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ (B ∩ col c₁ b))).toReal -
            (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
              (B ∩ col c₂ b))).toReal| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ top, p.floorLen (j + 1) := Finset.sum_le_sum fun b _ ↦ by
      have hbd : ∀ c : Fin (p.r j),
          0 ≤ (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
            (B ∩ col c b))).toReal ∧
          (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
            (B ∩ col c b))).toReal ≤ p.floorLen (j + 1) := by
        intro c
        refine ⟨ENNReal.toReal_nonneg, ?_⟩
        have hle : phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ (B ∩ col c b)) ≤
            phaseVol (p.floorSetIoi (j + 1) (p.colStart j ↑c + b)) :=
          measure_mono (Set.inter_subset_right.trans Set.inter_subset_right)
        calc
          (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ (B ∩ col c b))).toReal
              ≤ (phaseVol (p.floorSetIoi (j + 1) (p.colStart j ↑c + b))).toReal :=
                ENNReal.toReal_mono (p.volume_floorSetIoi_ne_top (j + 1) (p.colStart j ↑c + b)) hle
          _ = p.floorLen (j + 1) := by
                rw [p.volume_floorSetIoi (j + 1), ENNReal.toReal_ofReal (p.floorLen_pos (j + 1)).le]
      rcases hbd c₁ with ⟨h1a, h1b⟩
      rcases hbd c₂ with ⟨h2a, h2b⟩
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    _ = (top.card : ℝ) * p.floorLen (j + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * p.floorLen (j + 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast htop_card) (p.floorLen_pos (j + 1)).le

private lemma phaseVol_katok_stage_bound {j K : ℕ} {n a : Fin K → ℕ} {M q : ℕ}
    (hk : p.HasKatokStageAt j K n a M q)
    {j₀ i₀ k₀ : ℕ} (hj₀ : j₀ ≤ j) (hi₀ : i₀ < p.height j₀) (hk₀ : k₀ < p.height j₀)
    (hD_le : 2 * Finset.univ.sup n + 1 ≤ p.height j) :
    let D : ℕ := 2 * Finset.univ.sup n + 1
    let A : Set PhaseSpace := p.floorSetIoi j₀ i₀
    let B : Set PhaseSpace := p.floorSetIoi j₀ k₀
    ‖((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D]) ⁻¹' A ∩ B)).toReal : ℂ) -
        ∑ i : Fin K, ((a i : ℂ) / (2 ^ M : ℂ)) *
          ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n i]) ⁻¹' A ∩ B)).toReal : ℂ)‖ ≤
      (p.floorLen j₀ / (2 ^ q : ℝ) + (D : ℝ) * p.floorLen j) +
        (K : ℝ) * (p.floorLen j₀ / (2 ^ q : ℝ)) := by
  intro D A B
  have hAm : MeasurableSet A := p.measurableSet_floorSetIoi j₀ i₀
  have hBm : MeasurableSet B := p.measurableSet_floorSetIoi j₀ k₀
  have hD_bound : ∀ i : Fin K, n i ≤ Finset.univ.sup n := fun i ↦
    Finset.le_sup (Finset.mem_univ i)
  have hB_cols : B = ⋃ c ∈ Finset.range (p.r j),
      (B ∩ ⋃ b ∈ Finset.range (p.height j), p.floorSetIoi (j + 1) (p.colStart j c + b)) := by
    obtain ⟨SB, hSB, hEB⟩ := p.floorSetIoi_sub_floorSetIoi j₀ hj₀ hk₀
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, exists_prop]
    constructor
    · intro hxB
      have hxb : x ∈ ⋃ b ∈ SB, p.floorSetIoi j b := by dsimp only [B] at hxB; rwa [← hEB]
      rw [Set.mem_iUnion₂] at hxb
      obtain ⟨b, hbS, hxb'⟩ := hxb
      have hb : b < p.height j := hSB b hbS
      rw [p.floorSetIoi_eq_biUnion_cols j hb, Set.mem_iUnion₂] at hxb'
      obtain ⟨c, hc, hxc⟩ := hxb'
      rw [Finset.mem_range] at hc
      exact ⟨c, hc, hxB, b, hb, hxc⟩
    · rintro ⟨_, _, hxB, _⟩
      exact hxB
  have hB_cols_disj : (Finset.range (p.r j) : Set ℕ).PairwiseDisjoint fun c ↦
      B ∩ ⋃ b ∈ Finset.range (p.height j), p.floorSetIoi (j + 1) (p.colStart j c + b) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hc₁ hc₂
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨_, hx₁⟩ ⟨_, hx₂⟩
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx₁ hx₂
    obtain ⟨b₁, hb₁, hxb₁⟩ := hx₁
    obtain ⟨b₂, hb₂, hxb₂⟩ := hx₂
    have hlt₁ := Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c₁, hc₁⟩ hb₁)
    have hlt₂ := Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c₂, hc₂⟩ hb₂)
    have hcol_ne : p.colStart j c₁ + b₁ ≠ p.colStart j c₂ + b₂ := by
      have aux : ∀ a₁ a₂ : ℕ, a₁ < p.r j → a₂ < p.r j → a₁ < a₂ →
          ∀ y₁ y₂ : ℕ, y₁ < p.height j → y₂ < p.height j →
          p.colStart j a₁ + y₁ ≠ p.colStart j a₂ + y₂ := by
        intro a₁ a₂ ha₁ _ hlt y₁ y₂ hy₁ _ heq
        have hcol_le : p.colStart j (a₁ + 1) ≤ p.colStart j a₂ :=
          (colStartNat_mono_of_pos (p.height_pos j) (p.r j) (p.s j)).monotone hlt
        have hstep : p.colStart j (a₁ + 1) =
            p.colStart j a₁ + p.height j + p.s j ⟨a₁, ha₁⟩ := by
          rw [p.colStart_succ j a₁, dite_eq_left ha₁]
        omega
      rcases lt_trichotomy c₁ c₂ with hlt | heq | hgt
      · exact aux c₁ c₂ hc₁ hc₂ hlt b₁ b₂ hb₁ hb₂
      · exact absurd heq hne
      · exact (aux c₂ c₁ hc₂ hc₁ hgt b₂ b₁ hb₂ hb₁).symm
    exact Set.disjoint_left.mp (p.pairwiseDisjoint_floorSetIoi (j + 1)
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt₁))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt₂)) hcol_ne) hxb₁ hxb₂
  let colU : ℕ → Set PhaseSpace := fun c ↦
    B ∩ ⋃ b ∈ Finset.range (p.height j), p.floorSetIoi (j + 1) (p.colStart j c + b)
  have hcolU_meas : ∀ c, MeasurableSet (colU c) := fun c ↦
    hBm.inter (Finset.measurableSet_biUnion _ fun b _ ↦ p.measurableSet_floorSetIoi (j + 1) _)
  let lhs_col : ℕ → ℂ := fun c ↦
    ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D]) ⁻¹' A ∩
      colU c)).toReal : ℂ)
  let rhs_col : ℕ → ℕ → ℂ := fun m c ↦
    ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ colU c)).toReal : ℂ)
  have hterm_lhs : ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D]) ⁻¹' A ∩
      B)).toReal : ℂ) = ∑ c ∈ Finset.range (p.r j), lhs_col c := by
    have heq_set : ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D]) ⁻¹' A ∩ B =
        ⋃ c ∈ Finset.range (p.r j),
          ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D]) ⁻¹' A ∩ colU c := by
      conv_lhs => rw [hB_cols]
      rw [Set.inter_iUnion₂]
    have hdisj : (Finset.range (p.r j) : Set ℕ).PairwiseDisjoint fun c ↦
        ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D]) ⁻¹' A ∩ colU c := by
      intro c₁ hc₁ c₂ hc₂ hne
      exact (hB_cols_disj hc₁ hc₂ hne).mono Set.inter_subset_right Set.inter_subset_right
    rw [heq_set, measure_biUnion_finset hdisj fun c _ ↦
        ((p.measurePreserving.iterate _).measurable hAm).inter (hcolU_meas c),
      ENNReal.toReal_sum fun c _ ↦ ne_top_of_le_ne_top (p.volume_floorSetIoi_ne_top j₀ k₀)
        (measure_mono (Set.inter_subset_right.trans Set.inter_subset_left)),
      Complex.ofReal_sum]
  have hterm_rhs : ∀ m : ℕ, ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
      B)).toReal : ℂ) = ∑ c ∈ Finset.range (p.r j), rhs_col m c := by
    intro m
    have heq_set : ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ B =
        ⋃ c ∈ Finset.range (p.r j),
          ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ colU c := by
      conv_lhs => rw [hB_cols]
      rw [Set.inter_iUnion₂]
    have hdisj : (Finset.range (p.r j) : Set ℕ).PairwiseDisjoint fun c ↦
        ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ colU c := by
      intro c₁ hc₁ c₂ hc₂ hne
      exact (hB_cols_disj hc₁ hc₂ hne).mono Set.inter_subset_right Set.inter_subset_right
    rw [heq_set, measure_biUnion_finset hdisj fun c _ ↦
        ((p.measurePreserving.iterate m).measurable hAm).inter (hcolU_meas c),
      ENNReal.toReal_sum fun c _ ↦ ne_top_of_le_ne_top (p.volume_floorSetIoi_ne_top j₀ k₀)
        (measure_mono (Set.inter_subset_right.trans Set.inter_subset_left)),
      Complex.ofReal_sum]
  have hcol_bound : ∀ (m c : ℕ), c < p.r j →
      ‖rhs_col m c‖ ≤ p.floorLen j₀ / (p.r j : ℝ) := by
    intro m c hc
    obtain ⟨SB, hSB, hEB⟩ := p.floorSetIoi_sub_floorSetIoi j₀ hj₀ hk₀
    have hsub' : ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ colU c ⊆
        ⋃ b ∈ SB, p.floorSetIoi (j + 1) (p.colStart j c + b) := by
      intro x ⟨_, hxB, hxu⟩
      rw [Set.mem_iUnion₂] at hxu ⊢
      obtain ⟨b, hb, hxb⟩ := hxu
      rw [Finset.mem_range] at hb
      have hxb_j : x ∈ p.floorSetIoi j b := by
        rw [p.floorSetIoi_eq_biUnion_cols j hb]
        exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_range.mpr hc, hxb⟩
      have hxSB : x ∈ ⋃ b' ∈ SB, p.floorSetIoi j b' := by dsimp only [B] at hxB; rwa [← hEB]
      rw [Set.mem_iUnion₂] at hxSB
      obtain ⟨b', hb'S, hxb'⟩ := hxSB
      have hbb' : b = b' := by
        by_contra hne
        exact Set.disjoint_left.mp (p.pairwiseDisjoint_floorSetIoi j
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hb))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSB b' hb'S))) hne) hxb_j hxb'
      exact ⟨b, hbb' ▸ hb'S, hxb⟩
    have hmeas_le : phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ colU c) ≤
        ENNReal.ofReal ((SB.card : ℝ) * p.floorLen (j + 1)) := by
      refine (measure_mono hsub').trans ((measure_biUnion_finset_le _ _).trans ?_)
      simp_rw [p.volume_floorSetIoi (j + 1), Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact le_rfl
    have hSB_vol : (SB.card : ℝ) * p.floorLen j = p.floorLen j₀ := by
      have hdisj : (SB : Set ℕ).PairwiseDisjoint (p.floorSetIoi j) := fun b₁ h₁ b₂ h₂ hne ↦
        p.pairwiseDisjoint_floorSetIoi j
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSB b₁ h₁)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSB b₂ h₂))) hne
      have hvol : phaseVol B = ∑ b ∈ SB, phaseVol (p.floorSetIoi j b) := by
        dsimp only [B]; rw [hEB]
        exact measure_biUnion_finset hdisj fun b _ ↦ p.measurableSet_floorSetIoi j b
      simp only [B, p.volume_floorSetIoi, Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol
      exact (ENNReal.ofReal_eq_ofReal_iff (p.floorLen_pos j₀).le
        (mul_nonneg (Nat.cast_nonneg _) (p.floorLen_pos j).le)).mp hvol |>.symm
    have hdiv : (SB.card : ℝ) * p.floorLen (j + 1) = p.floorLen j₀ / (p.r j : ℝ) := by
      rw [p.floorLen_succ j, ← mul_div_assoc, hSB_vol]
    rw [hdiv] at hmeas_le
    dsimp only [rhs_col]
    rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hr_pos : 0 < (p.r j : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (p.hr j)
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (p.floorLen_pos j₀).le hr_pos.le) hmeas_le
  have hlhs_match : ∀ (i : Fin K) (u : ℕ) (hu : u + 1 < a i * 2 ^ q),
      let c := (∑ i' ∈ Finset.univ.filter (· < i), a i' * 2 ^ q) + u
      lhs_col c = rhs_col (n i) (c + 1) := by
    intro i u hu c
    have hu_lt : u < a i * 2 ^ q := Nat.lt_of_succ_lt hu
    have hc_lt : c < p.r j :=
      katok_block_start_add_lt a q M (p.r j) hk.hr_eq hk.hsum_lt i hu_lt
    have hc1_lt : c + 1 < p.r j :=
      katok_block_start_add_lt a q M (p.r j) hk.hr_eq hk.hsum_lt i hu
    have hsc := hk.hs_block i u hu_lt
    dsimp only at hsc
    simp only [hu, ↓reduceIte] at hsc
    dsimp only [lhs_col, rhs_col, colU]
    have hdisj1 : (Finset.range (p.height j) : Set ℕ).PairwiseDisjoint fun b ↦
        ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D]) ⁻¹' A ∩
          (B ∩ p.floorSetIoi (j + 1) (p.colStart j c + b)) := by
      intro b₁ hb₁ b₂ hb₂ hne
      rw [Finset.mem_coe, Finset.mem_range] at hb₁ hb₂
      exact (p.pairwiseDisjoint_floorSetIoi (j + 1)
        (Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c, hc_lt⟩ hb₁))))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c, hc_lt⟩ hb₂))))
        (by omega)).mono Set.inter_subset_right Set.inter_subset_right |>.mono
        Set.inter_subset_right Set.inter_subset_right
    have hdisj2 : (Finset.range (p.height j) : Set ℕ).PairwiseDisjoint fun b ↦
        ((p.equiv : PhaseSpace → PhaseSpace)^[n i]) ⁻¹' A ∩
          (B ∩ p.floorSetIoi (j + 1) (p.colStart j (c + 1) + b)) := by
      intro b₁ hb₁ b₂ hb₂ hne
      rw [Finset.mem_coe, Finset.mem_range] at hb₁ hb₂
      exact (p.pairwiseDisjoint_floorSetIoi (j + 1)
        (Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c + 1, hc1_lt⟩ hb₁))))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c + 1, hc1_lt⟩ hb₂))))
        (by omega)).mono Set.inter_subset_right Set.inter_subset_right |>.mono
        Set.inter_subset_right Set.inter_subset_right
    rw [Set.inter_iUnion₂, Set.inter_iUnion₂, Set.inter_iUnion₂, Set.inter_iUnion₂,
      measure_biUnion_finset hdisj1 (fun b _ ↦
        ((p.measurePreserving.iterate _).measurable hAm).inter
          (hBm.inter (p.measurableSet_floorSetIoi (j + 1) _))),
      measure_biUnion_finset hdisj2 (fun b _ ↦
        ((p.measurePreserving.iterate _).measurable hAm).inter
          (hBm.inter (p.measurableSet_floorSetIoi (j + 1) _)))]
    have hni_le_D : n i ≤ D := (hD_bound i).trans (by dsimp only [D]; omega)
    have hsum_eq : ∑ b ∈ Finset.range (p.height j),
          phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D]) ⁻¹' A ∩
            (B ∩ p.floorSetIoi (j + 1) (p.colStart j c + b))) =
        ∑ b ∈ Finset.range (p.height j),
          phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n i]) ⁻¹' A ∩
            (B ∩ p.floorSetIoi (j + 1) (p.colStart j (c + 1) + b))) :=
      Finset.sum_congr rfl fun b hb ↦ p.phaseVol_katok_col_shift_eq hj₀ hi₀ hk₀ hc1_lt
        hni_le_D hsc (Finset.mem_range.mp hb)
    rw [hsum_eq]
  have hlhs_sp_zero : ∀ c : Fin (p.r j), p.height j + D ≤ p.s j c → lhs_col c = 0 := by
    intro c hsc
    have hsp_disj : ∀ {u : ℕ}, u < p.s j c →
        Disjoint (p.floorSetIoi (j + 1) (p.colStart j c + p.height j + u)) (p.towerSet j) := by
      intro u hu
      rw [Set.disjoint_left]
      intro x hx hxt
      rw [p.mem_floorSetIoi_iff] at hx
      rw [p.mem_towerSet_iff] at hxt
      have hsp := p.floorStart_spacer j c hu
      change p.floorStart (j + 1) (p.colStart j c + p.height j + u) = _ at hsp
      have hnn : 0 ≤ ((p.spacerOffset j c + u : ℕ) : ℝ) * p.floorLen (j + 1) :=
        mul_nonneg (Nat.cast_nonneg _) (p.floorLen_pos (j + 1)).le
      linarith [hx.1, hxt.2]
    have hempty : ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D]) ⁻¹' A ∩ colU c = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hxA ⟨_, hxcol⟩
      rw [Set.mem_iUnion₂] at hxcol
      obtain ⟨b, hb, hxb⟩ := hxcol
      rw [Finset.mem_range] at hb
      have hlt_top : p.colStart j c + b + (p.height j + D) < p.height (j + 1) := by
        have hcol_succ : p.colStart j (c + 1) =
            p.colStart j c + p.height j + p.s j c := by
          rw [p.colStart_succ j c, dite_eq_left c.2]
        have hmono : Monotone (p.colStart j) :=
          (colStartNat_mono_of_pos (p.height_pos j) (p.r j) (p.s j)).monotone
        have h1 : p.colStart j (c + 1) ≤ p.colStart j (p.r j) := hmono c.2
        have htop : p.colStart j (p.r j) = p.height (j + 1) := p.colStart_top j
        omega
      have himg : ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D]) ''
          p.floorSetIoi (j + 1) (p.colStart j c + b) =
          p.floorSetIoi (j + 1) (p.colStart j c + b + (p.height j + D)) :=
        p.image_iterate_floorSetIoi (j + 1) hlt_top
      have hx' : (p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D] x ∈
          p.floorSetIoi (j + 1) (p.colStart j c + p.height j + (b + D)) := by
        have hx1 : (p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D] x ∈
            p.floorSetIoi (j + 1) (p.colStart j c + b + (p.height j + D)) :=
          himg ▸ ⟨x, hxb, rfl⟩
        simpa [add_assoc, add_left_comm, add_comm] using hx1
      have hdisj := hsp_disj (u := b + D) (by omega)
      obtain ⟨SA, hSA, hEA⟩ := p.floorSetIoi_sub_floorSetIoi j₀ hj₀ hi₀
      have hxA_j : (p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D] x ∈ p.towerSet j := by
        have hx'A : (p.equiv : PhaseSpace → PhaseSpace)^[p.height j + D] x ∈
            ⋃ a ∈ SA, p.floorSetIoi j a := hEA ▸ hxA
        rw [Set.mem_iUnion₂] at hx'A
        obtain ⟨a, ha, hxa⟩ := hx'A
        exact p.floorSetIoi_subset_tower j (hSA a ha) hxa
      exact Set.disjoint_left.mp hdisj hx' hxA_j
    dsimp only [lhs_col]
    rw [hempty, measure_empty, ENNReal.toReal_zero, Complex.ofReal_zero]
  let startFn : Fin K → ℕ := fun i ↦ ∑ i' ∈ Finset.univ.filter (· < i), a i' * 2 ^ q
  let block : Fin K → Finset ℕ := fun i ↦
    (Finset.range (a i * 2 ^ q)).image fun u ↦ startFn i + u
  let allBlocks : Finset ℕ := Finset.univ.biUnion block
  have hblocks_sub : allBlocks ⊆ Finset.range (p.r j) := by
    intro c hc
    rw [Finset.mem_biUnion] at hc
    obtain ⟨i, _, hci⟩ := hc
    rw [Finset.mem_image] at hci
    obtain ⟨u, hu, rfl⟩ := hci
    rw [Finset.mem_range] at hu ⊢
    exact katok_block_start_add_lt a q M (p.r j) hk.hr_eq hk.hsum_lt i hu
  have hblocks_disj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint block := by
    intro i₁ _ i₂ _ hne
    change Disjoint (block i₁) (block i₂)
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rw [Finset.mem_image] at hc₁ hc₂
    obtain ⟨u₁, hu₁, rfl⟩ := hc₁
    obtain ⟨u₂, hu₂, heq⟩ := hc₂
    rw [Finset.mem_range] at hu₁ hu₂
    exact katok_block_disjoint_of_ne a q hne hu₁ hu₂ heq.symm
  let interior : Fin K → Finset ℕ := fun i ↦
    (Finset.range (a i * 2 ^ q - 1)).image fun u ↦ startFn i + u
  let blockLast : Fin K → ℕ := fun i ↦ startFn i + (a i * 2 ^ q - 1)
  have hq_ge : ∀ i : Fin K, 1 ≤ a i * 2 ^ q := fun i ↦
    Nat.mul_pos (hk.ha_pos i) (pow_pos (by norm_num) _)
  have hlhs_tail_zero : ∀ c ∈ Finset.range (p.r j) \ allBlocks, lhs_col c = 0 := by
    intro c hc
    rw [Finset.mem_sdiff, Finset.mem_range] at hc
    refine hlhs_sp_zero ⟨c, hc.1⟩ ?_
    have hnot : (∑ i : Fin K, a i) * 2 ^ q ≤ c := by
      by_contra hlt
      rw [not_le] at hlt
      have hex_i : ∃ i : Fin K, startFn i ≤ c ∧ c < startFn i + a i * 2 ^ q := by
        have hex_pref : ∃ k ≤ K, c < ∑ i : Fin K, if (i : ℕ) < k then a i * 2 ^ q else 0 :=
          ⟨K, le_rfl, by
            have hfilt : ∀ i : Fin K, (i : ℕ) < K := fun i ↦ i.2
            simpa [hfilt, ← Finset.sum_mul] using hlt⟩
        let k := Nat.find hex_pref
        have hk_spec := Nat.find_spec hex_pref
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          have h0 : c < ∑ i : Fin K, if (i : ℕ) < k then a i * 2 ^ q else 0 := hk_spec.2
          rw [hk0'] at h0
          simp at h0
        have hk1_lt : k - 1 < K := by omega
        have hk1_not : ¬ (c < ∑ i : Fin K,
            if (i : ℕ) < k - 1 then a i * 2 ^ q else 0) :=
          fun h ↦ Nat.find_min hex_pref (by omega) ⟨by omega, h⟩
        let i₀ : Fin K := ⟨k - 1, hk1_lt⟩
        have hstart_eq : startFn i₀ = ∑ i : Fin K,
            if (i : ℕ) < k - 1 then a i * 2 ^ q else 0 := by
          dsimp only [startFn]
          rw [← Finset.sum_filter]
          rfl
        have hnext_eq : startFn i₀ + a i₀ * 2 ^ q = ∑ i : Fin K,
            if (i : ℕ) < k then a i * 2 ^ q else 0 := by
          rw [hstart_eq, ← Finset.sum_filter, ← Finset.sum_filter]
          have hset : Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < k) =
              insert i₀ (Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < k - 1)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, i₀]
            omega
          rw [hset, Finset.sum_insert (by simp [i₀])]
          ring
        refine ⟨i₀, ?_, ?_⟩
        · linarith [not_lt.mp hk1_not]
        · rw [hnext_eq]; exact hk_spec.2
      obtain ⟨i, hle, hlt'⟩ := hex_i
      refine hc.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
        ⟨c - startFn i, Finset.mem_range.mpr (by omega), by omega⟩⟩)
    rw [hk.hs_tail ⟨c, hc.1⟩ hnot]
  have hlhs_last_zero : ∀ i : Fin K, lhs_col (blockLast i) = 0 := by
    intro i
    have hu : a i * 2 ^ q - 1 < a i * 2 ^ q := Nat.sub_lt (hq_ge i) Nat.zero_lt_one
    have hc_lt := katok_block_start_add_lt a q M (p.r j) hk.hr_eq hk.hsum_lt i hu
    have hsp := hk.hs_block i (a i * 2 ^ q - 1) hu
    dsimp only at hsp
    have hcond : ¬ (a i * 2 ^ q - 1 + 1 < a i * 2 ^ q) := by omega
    simp only [hcond, ↓reduceIte] at hsp
    exact hlhs_sp_zero ⟨blockLast i, hc_lt⟩ (by rw [hsp])
  have hlhs_sum : ∑ c ∈ Finset.range (p.r j), lhs_col c =
      ∑ i : Fin K, ∑ u ∈ Finset.range (a i * 2 ^ q - 1), rhs_col (n i) (startFn i + u + 1) := by
    rw [← Finset.sum_sdiff hblocks_sub, Finset.sum_eq_zero hlhs_tail_zero, zero_add,
      Finset.sum_biUnion hblocks_disj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit_i : block i = insert (blockLast i) (interior i) := by
      ext c
      simp only [block, interior, blockLast, Finset.mem_insert, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rcases eq_or_lt_of_le (Nat.le_pred_of_lt hu) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨u, hlt, rfl⟩
      · rintro (rfl | ⟨u, hu, rfl⟩)
        · exact ⟨a i * 2 ^ q - 1, Nat.sub_lt (hq_ge i) Nat.zero_lt_one, rfl⟩
        · exact ⟨u, hu.trans_le (Nat.sub_le _ _), rfl⟩
    have hnot_mem : blockLast i ∉ interior i := by
      simp only [interior, blockLast, Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro u hu
      omega
    have hinj : ∀ u ∈ Finset.range (a i * 2 ^ q - 1), ∀ v ∈ Finset.range (a i * 2 ^ q - 1),
        startFn i + u = startFn i + v → u = v := fun _ _ _ _ h ↦ add_left_cancel h
    rw [hsplit_i, Finset.sum_insert hnot_mem, hlhs_last_zero i, zero_add,
      Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    have hu1 : u + 1 < a i * 2 ^ q := Nat.add_lt_of_lt_sub hu
    exact hlhs_match i u hu1
  have hrhs_diff : ∀ (i : Fin K) (u : ℕ) (hu : u < a i * 2 ^ q - 1),
      let D_err : ℝ := (n i : ℝ) * p.floorLen (j + 1)
      ‖rhs_col (n i) (startFn i + u + 1) -
          (((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n i]) ⁻¹' A ∩ B)).toReal : ℂ) /
            (p.r j : ℂ))‖ ≤
        D_err := by
    intro i u hu D_err
    have havg : ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n i]) ⁻¹' A ∩ B)).toReal : ℂ) =
        ∑ c ∈ Finset.range (p.r j), rhs_col (n i) c := hterm_rhs (n i)
    have hhr : 0 < (p.r j : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (p.hr j)
    have hr_ne : (p.r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhr.ne'
    have hc0_lt : startFn i + u + 1 < p.r j := by
      have hu1 : u + 1 < a i * 2 ^ q := Nat.add_lt_of_lt_sub hu
      rw [add_assoc]
      exact katok_block_start_add_lt a q M (p.r j) hk.hr_eq hk.hsum_lt i hu1
    have hdiff_eq : rhs_col (n i) (startFn i + u + 1) -
        (∑ c ∈ Finset.range (p.r j), rhs_col (n i) c) / (p.r j : ℂ) =
        (∑ c ∈ Finset.range (p.r j),
          (rhs_col (n i) (startFn i + u + 1) - rhs_col (n i) c)) / (p.r j : ℂ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sub_div, mul_div_cancel_left₀ _ hr_ne]
    rw [havg, hdiff_eq, norm_div, Complex.norm_natCast]
    refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
    have hterm_le : ∀ c ∈ Finset.range (p.r j),
        ‖rhs_col (n i) (startFn i + u + 1) - rhs_col (n i) c‖ ≤
          (n i : ℝ) * p.floorLen (j + 1) := fun c hc ↦ by
      rw [Finset.mem_range] at hc
      have hni_le : n i ≤ p.height j := (hD_bound i).trans (by omega)
      exact p.phaseVol_katok_col_diff_bound hj₀ hi₀ hk₀
        ⟨startFn i + u + 1, hc0_lt⟩ ⟨c, hc⟩ (n i) hni_le
    calc
      (∑ c ∈ Finset.range (p.r j),
          ‖rhs_col (n i) (startFn i + u + 1) - rhs_col (n i) c‖) / (p.r j : ℝ)
          ≤ (∑ _c ∈ Finset.range (p.r j), D_err) / (p.r j : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hterm_le) (Nat.cast_nonneg _)
      _ = ((p.r j : ℝ) * D_err) / (p.r j : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = D_err := mul_div_cancel_left₀ _ hhr.ne'
  rw [hterm_lhs, hlhs_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm_i : ∀ i : Fin K,
      ‖(∑ u ∈ Finset.range (a i * 2 ^ q - 1), rhs_col (n i) (startFn i + u + 1)) -
        ((a i : ℂ) / (2 ^ M : ℂ)) *
          ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n i]) ⁻¹' A ∩ B)).toReal : ℂ)‖ ≤
      p.floorLen j₀ / (2 ^ q : ℝ) +
        (a i : ℝ) * ((2 ^ q : ℝ) * (n i : ℝ) * p.floorLen (j + 1)) := by
    intro i
    let val : ℂ := ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n i]) ⁻¹' A ∩ B)).toReal : ℂ)
    have hval_bound : ‖val‖ ≤ p.floorLen j₀ := by
      dsimp only [val]
      rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have hle : phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n i]) ⁻¹' A ∩ B) ≤
          phaseVol B := measure_mono Set.inter_subset_right
      have hreal := ENNReal.toReal_mono (p.volume_floorSetIoi_ne_top j₀ k₀) hle
      rwa [p.volume_floorSetIoi j₀, ENNReal.toReal_ofReal (p.floorLen_pos j₀).le] at hreal
    have hr_pos : (0 : ℝ) < (p.r j : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (p.hr j)
    have hr_ne : (p.r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hr_cast : (p.r j : ℂ) = (2 ^ M : ℂ) * (2 ^ q : ℂ) := by
      have := hk.hr_eq
      exact_mod_cast this
    have hterm_split :
        (∑ u ∈ Finset.range (a i * 2 ^ q - 1), rhs_col (n i) (startFn i + u + 1)) -
          ((a i : ℂ) / (2 ^ M : ℂ)) * val =
        (∑ u ∈ Finset.range (a i * 2 ^ q - 1),
          (rhs_col (n i) (startFn i + u + 1) - val / (p.r j : ℂ))) -
          val / (p.r j : ℂ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcard_eq : ((a i * 2 ^ q - 1 : ℕ) : ℂ) = (a i : ℂ) * (2 ^ q : ℂ) - 1 := by
        have h1 := hq_ge i
        rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [hcard_eq, sub_mul, one_mul, hr_cast]
      have h2M : (2 ^ M : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2q : (2 ^ q : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h2M, h2q]
      ring
    rw [hterm_split]
    have hnorm1 : ‖∑ u ∈ Finset.range (a i * 2 ^ q - 1),
          (rhs_col (n i) (startFn i + u + 1) - val / (p.r j : ℂ))‖ ≤
        (a i : ℝ) * ((2 ^ q : ℝ) * (n i : ℝ) * p.floorLen (j + 1)) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun u hu ↦ hrhs_diff i u (Finset.mem_range.mp hu)).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hle_cast : ((a i * 2 ^ q - 1 : ℕ) : ℝ) ≤ (a i : ℝ) * (2 ^ q : ℝ) := by
        exact_mod_cast Nat.sub_le (a i * 2 ^ q) 1
      calc
        ((a i * 2 ^ q - 1 : ℕ) : ℝ) * ((n i : ℝ) * p.floorLen (j + 1))
            ≤ ((a i : ℝ) * (2 ^ q : ℝ)) * ((n i : ℝ) * p.floorLen (j + 1)) :=
              mul_le_mul_of_nonneg_right hle_cast
                (mul_nonneg (Nat.cast_nonneg _) (p.floorLen_pos (j + 1)).le)
        _ = (a i : ℝ) * ((2 ^ q : ℝ) * (n i : ℝ) * p.floorLen (j + 1)) := by ring
    have hnorm2 : ‖val / (p.r j : ℂ)‖ ≤ p.floorLen j₀ / (2 ^ q : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      have h2M : (1 : ℝ) ≤ (2 ^ M : ℝ) := one_le_pow₀ (by norm_num)
      have hr_ge : (2 ^ q : ℝ) ≤ (p.r j : ℝ) := by
        rw [hk.hr_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        exact le_mul_of_one_le_left (by positivity) h2M
      calc
        ‖val‖ / (p.r j : ℝ) ≤ p.floorLen j₀ / (p.r j : ℝ) :=
          div_le_div_of_nonneg_right hval_bound (by positivity)
        _ ≤ p.floorLen j₀ / (2 ^ q : ℝ) :=
          div_le_div_of_nonneg_left (p.floorLen_pos j₀).le (by positivity) hr_ge
    linarith [norm_sub_le
      (∑ u ∈ Finset.range (a i * 2 ^ q - 1),
        (rhs_col (n i) (startFn i + u + 1) - val / (p.r j : ℂ)))
      (val / (p.r j : ℂ))]
  refine (Finset.sum_le_sum fun i _ ↦ hterm_i i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_err : ∑ i : Fin K, (a i : ℝ) * ((2 ^ q : ℝ) * (n i : ℝ) * p.floorLen (j + 1)) ≤
      (D : ℝ) * p.floorLen j := by
    have hni_D : ∀ i : Fin K,
        (a i : ℝ) * ((2 ^ q : ℝ) * (n i : ℝ) * p.floorLen (j + 1)) ≤
          (a i : ℝ) * ((2 ^ q : ℝ) * (D : ℝ) * p.floorLen (j + 1)) := by
      intro i
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ (p.floorLen_pos (j + 1)).le
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast (hD_bound i).trans (by dsimp only [D]; omega)
    refine (Finset.sum_le_sum fun i _ ↦ hni_D i).trans ?_
    rw [← Finset.sum_mul]
    have hsum_a : (∑ i : Fin K, (a i : ℝ)) ≤ (2 ^ M : ℝ) := by
      exact_mod_cast hk.hsum_lt.le
    calc
      (∑ i : Fin K, (a i : ℝ)) * ((2 ^ q : ℝ) * (D : ℝ) * p.floorLen (j + 1))
          ≤ (2 ^ M : ℝ) * ((2 ^ q : ℝ) * (D : ℝ) * p.floorLen (j + 1)) :=
            mul_le_mul_of_nonneg_right hsum_a
              (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (p.floorLen_pos _).le)
      _ = (D : ℝ) * ((p.r j : ℝ) * p.floorLen (j + 1)) := by
            rw [hk.hr_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
            ring
      _ = (D : ℝ) * p.floorLen j := by
            have hhr : (p.r j : ℝ) ≠ 0 := by
              exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two (p.hr j)).ne'
            rw [p.floorLen_succ j, mul_div_cancel₀ _ hhr]
  linarith [div_nonneg (p.floorLen_pos j₀).le (by positivity : (0 : ℝ) ≤ (2 ^ q : ℝ))]

/-- Predicate stating that `p` realizes Katok-spacer blocks for every finite sequence of
nonnegative integer exponents `n` and dyadic weights `a / 2^M` (`∑ a_i < 2^M`), at stages
arbitrarily high in both stage index and refinement exponent `q`. -/
def HasAllKatokStages : Prop :=
  ∀ (K : ℕ) (n a : Fin K → ℕ) (M : ℕ),
    1 ≤ K → (∀ i, 1 ≤ a i) → ∑ i : Fin K, a i < 2 ^ M →
      ∀ q₀ : ℕ, ∃ j q : ℕ, q₀ ≤ j ∧ q₀ ≤ q ∧
        2 * Finset.univ.sup n + 1 ≤ p.height j ∧
        p.HasKatokStageAt j K n a M q

/-- Unfolding lemma for `HasAllKatokStages`. -/
theorem hasAllKatokStages_def :
    p.HasAllKatokStages =
      (∀ (K : ℕ) (n a : Fin K → ℕ) (M : ℕ),
        1 ≤ K → (∀ i, 1 ≤ a i) → ∑ i : Fin K, a i < 2 ^ M →
          ∀ q₀ : ℕ, ∃ j q : ℕ, q₀ ≤ j ∧ q₀ ≤ q ∧
            2 * Finset.univ.sup n + 1 ≤ p.height j ∧
            p.HasKatokStageAt j K n a M q) :=
  rfl

/-- Logical characterization of `HasAllKatokStages`. -/
@[simp, grind =]
theorem hasAllKatokStages_iff :
    p.HasAllKatokStages ↔
      (∀ (K : ℕ) (n a : Fin K → ℕ) (M : ℕ),
        1 ≤ K → (∀ i, 1 ≤ a i) → ∑ i : Fin K, a i < 2 ^ M →
          ∀ q₀ : ℕ, ∃ j q : ℕ, q₀ ≤ j ∧ q₀ ≤ q ∧
            2 * Finset.univ.sup n + 1 ≤ p.height j ∧
            p.HasKatokStageAt j K n a M q) :=
  Iff.rfl

/-- Weak operator convergence to `∑ i, (a i / 2^M) U^{n i}` along Katok-spacer stages. -/
theorem tendsto_inner_koopmanOp_katok (hk : p.HasAllKatokStages)
    {K : ℕ} (n a : Fin K → ℕ) (M : ℕ)
    (hK : 1 ≤ K) (ha_pos : ∀ i, 1 ≤ a i) (hsum_lt : ∑ i : Fin K, a i < 2 ^ M) :
    let D : ℕ := 2 * Finset.univ.sup n + 1
    let jseq : ℕ → ℕ := fun q₀ ↦ (hk K n a M hK ha_pos hsum_lt q₀).choose
    ∀ f g : Lp ℂ 2 phaseVol,
      Tendsto (fun q₀ ↦
          ⟪(koopmanL2CLM p.equiv p.measurePreserving ^ (p.height (jseq q₀) + D)) f, g⟫_ℂ)
        atTop (𝓝 (∑ i : Fin K, ((a i : ℂ) / (2 ^ M : ℂ)) *
          ⟪(koopmanL2CLM p.equiv p.measurePreserving ^ n i) f, g⟫_ℂ)) := by
  intro D jseq f g
  let U := koopmanL2CLM p.equiv p.measurePreserving
  let Tseq : ℕ → Lp ℂ 2 phaseVol →L[ℂ] Lp ℂ 2 phaseVol := fun q₀ ↦ U ^ (p.height (jseq q₀) + D)
  let T : Lp ℂ 2 phaseVol →L[ℂ] Lp ℂ 2 phaseVol :=
    ∑ i : Fin K, ((a i : ℂ) / (2 ^ M : ℂ)) • U ^ n i
  have hT_inner : ⟪T f, g⟫_ℂ =
      ∑ i : Fin K, ((a i : ℂ) / (2 ^ M : ℂ)) * ⟪(U ^ n i) f, g⟫_ℂ := by
    simp only [T, sum_apply, smul_apply, sum_inner, inner_smul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [map_div₀, Complex.conj_natCast, map_pow, map_ofNat]
  rw [← hT_inner]
  let S : Submodule ℂ (Lp ℂ 2 phaseVol) := Submodule.span ℂ
    {u : Lp ℂ 2 phaseVol | ∃ (j₀ i₀ : ℕ), i₀ < p.height j₀ ∧
      u = indicatorConstLp 2 (p.measurableSet_floorSetIoi j₀ i₀)
        (p.volume_floorSetIoi_ne_top j₀ i₀) (1 : ℂ)}
  refine tendsto_inner_of_dense_bounded Tseq 1 (fun q₀ ↦ ?_) T S
    (Submodule.dense_iff_topologicalClosure_eq_top.mp p.dense_span_floorSetIoi_indicator) ?_ f g
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, norm_koopmanL2CLM_pow_apply]
  · intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨j₁, i₁, hi₁, rfl⟩
      induction hv using Submodule.span_induction with
      | mem _ hmem₂ =>
        rcases hmem₂ with ⟨j₂, i₂, hi₂, rfl⟩
        let u₀ := indicatorConstLp 2 (p.measurableSet_floorSetIoi j₁ i₁)
          (p.volume_floorSetIoi_ne_top j₁ i₁) (1 : ℂ)
        let v₀ := indicatorConstLp 2 (p.measurableSet_floorSetIoi j₂ i₂)
          (p.volume_floorSetIoi_ne_top j₂ i₂) (1 : ℂ)
        let j₀ := max j₁ j₂
        obtain ⟨S₁, hS₁, hE₁⟩ := p.floorSetIoi_sub_floorSetIoi j₁ (le_max_left j₁ j₂) hi₁
        obtain ⟨S₂, hS₂, hE₂⟩ := p.floorSetIoi_sub_floorSetIoi j₂ (le_max_right j₁ j₂) hi₂
        have heval : ∀ (m : ℕ),
            ⟪(U ^ m) u₀, v₀⟫_ℂ =
              ∑ a₀ ∈ S₁, ∑ b₀ ∈ S₂,
                ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹'
                  p.floorSetIoi j₀ a₀ ∩ p.floorSetIoi j₀ b₀)).toReal : ℂ) := by
          intro m
          dsimp only [u₀, v₀, U]
          rw [p.inner_koopman_pow_indicator m (p.measurableSet_floorSetIoi j₁ i₁)
            (p.volume_floorSetIoi_ne_top j₁ i₁) (p.measurableSet_floorSetIoi j₂ i₂)
            (p.volume_floorSetIoi_ne_top j₂ i₂), hE₁, hE₂]
          change ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹'
                (⋃ a₀ ∈ S₁, p.floorSetIoi j₀ a₀) ∩
              (⋃ b₀ ∈ S₂, p.floorSetIoi j₀ b₀))).toReal : ℂ) = _
          have hsw : (⋃ a₀ ∈ S₁, ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹'
                p.floorSetIoi j₀ a₀) ∩ (⋃ b₀ ∈ S₂, p.floorSetIoi j₀ b₀) =
              ⋃ b₀ ∈ S₂, (⋃ a₀ ∈ S₁, ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹'
                p.floorSetIoi j₀ a₀) ∩ p.floorSetIoi j₀ b₀ := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, exists_prop]
            exact ⟨fun ⟨⟨a₀, ha₀, hxa⟩, b₀, hb₀, hxb⟩ ↦ ⟨b₀, hb₀, ⟨a₀, ha₀, hxa⟩, hxb⟩,
              fun ⟨b₀, hb₀, ⟨a₀, ha₀, hxa⟩, hxb⟩ ↦ ⟨⟨a₀, ha₀, hxa⟩, b₀, hb₀, hxb⟩⟩
          rw [Set.preimage_iUnion₂, hsw]
          have hdisj₂ : (S₂ : Set ℕ).PairwiseDisjoint fun b₀ ↦
              (⋃ a₀ ∈ S₁, ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹'
                p.floorSetIoi j₀ a₀) ∩ p.floorSetIoi j₀ b₀ := by
            intro b₁ hb₁ b₂ hb₂ hne
            exact (p.pairwiseDisjoint_floorSetIoi j₀
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS₂ b₁ hb₁)))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS₂ b₂ hb₂))) hne).mono
              Set.inter_subset_right Set.inter_subset_right
          rw [measure_biUnion_finset hdisj₂ fun b₀ _ ↦
              (Finset.measurableSet_biUnion _ fun a₀ _ ↦
                (p.measurePreserving.iterate m).measurable
                  (p.measurableSet_floorSetIoi j₀ a₀)).inter
                (p.measurableSet_floorSetIoi j₀ b₀),
            ENNReal.toReal_sum fun b₀ _ ↦ ne_top_of_le_ne_top
              (p.volume_floorSetIoi_ne_top j₀ b₀) (measure_mono Set.inter_subset_right),
            Complex.ofReal_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
          have hsw1 : (⋃ a₀ ∈ S₁, ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹'
                p.floorSetIoi j₀ a₀) ∩ p.floorSetIoi j₀ b₀ =
              ⋃ a₀ ∈ S₁, ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹'
                p.floorSetIoi j₀ a₀ ∩ p.floorSetIoi j₀ b₀ := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, exists_prop]
            exact ⟨fun ⟨⟨a₀, ha₀, hxa⟩, hxb⟩ ↦ ⟨a₀, ha₀, hxa, hxb⟩,
              fun ⟨a₀, ha₀, hxa, hxb⟩ ↦ ⟨⟨a₀, ha₀, hxa⟩, hxb⟩⟩
          rw [hsw1]
          have hdisj₁ : (S₁ : Set ℕ).PairwiseDisjoint fun a₀ ↦
              ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' p.floorSetIoi j₀ a₀ ∩
                p.floorSetIoi j₀ b₀ := by
            intro a₁ ha₁ a₂ ha₂ hne
            exact ((p.pairwiseDisjoint_floorSetIoi j₀
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS₁ a₁ ha₁)))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS₁ a₂ ha₂))) hne).preimage _).mono
              Set.inter_subset_left Set.inter_subset_left
          rw [measure_biUnion_finset hdisj₁ fun a₀ _ ↦
              ((p.measurePreserving.iterate m).measurable
                (p.measurableSet_floorSetIoi j₀ a₀)).inter
                (p.measurableSet_floorSetIoi j₀ b₀),
            ENNReal.toReal_sum fun a₀ _ ↦ ne_top_of_le_ne_top
              (p.volume_floorSetIoi_ne_top j₀ b₀) (measure_mono Set.inter_subset_right),
            Complex.ofReal_sum]
        have hT_eval : ⟪T u₀, v₀⟫_ℂ =
            ∑ a₀ ∈ S₁, ∑ b₀ ∈ S₂, ∑ i : Fin K, ((a i : ℂ) / (2 ^ M : ℂ)) *
              ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n i]) ⁻¹'
                p.floorSetIoi j₀ a₀ ∩ p.floorSetIoi j₀ b₀)).toReal : ℂ) := by
          simp only [T, sum_apply, smul_apply, sum_inner, inner_smul_left]
          have hcongr : ∀ i : Fin K,
              ((starRingEnd ℂ ((a i : ℂ) / (2 ^ M : ℂ))) * ⟪(U ^ n i) u₀, v₀⟫_ℂ) =
                ((a i : ℂ) / (2 ^ M : ℂ)) *
                  ∑ a₀ ∈ S₁, ∑ b₀ ∈ S₂,
                    ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n i]) ⁻¹'
                      p.floorSetIoi j₀ a₀ ∩ p.floorSetIoi j₀ b₀)).toReal : ℂ) := by
            intro i
            rw [map_div₀, Complex.conj_natCast, map_pow, map_ofNat, heval (n i)]
          rw [Finset.sum_congr rfl fun i _ ↦ hcongr i]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
          rw [Finset.sum_comm]
        have herr : ∀ q₀ : ℕ, j₀ ≤ q₀ →
            ‖⟪Tseq q₀ u₀, v₀⟫_ℂ - ⟪T u₀, v₀⟫_ℂ‖ ≤
              ((S₁.card : ℝ) * (S₂.card : ℝ) * (1 + (K : ℝ)) * p.floorLen j₀) *
                (1 / 2 : ℝ) ^ q₀ +
                ((S₁.card : ℝ) * (S₂.card : ℝ) * (D : ℝ)) * (1 / 2 : ℝ) ^ q₀ := by
          intro q₀ hq₀
          have hspec := (hk K n a M hK ha_pos hsum_lt q₀).choose_spec
          let q := hspec.choose
          have hq_spec := hspec.choose_spec
          have hj_le : j₀ ≤ jseq q₀ := hq₀.trans hq_spec.1
          have hq_ge : q₀ ≤ q := hq_spec.2.1
          have hD_le : D ≤ p.height (jseq q₀) := hq_spec.2.2.1
          have hk_at : p.HasKatokStageAt (jseq q₀) K n a M q := hq_spec.2.2.2
          dsimp only [Tseq]
          rw [heval (p.height (jseq q₀) + D), hT_eval, ← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          have hterm_ab : ∀ a₀ ∈ S₁, ∀ b₀ ∈ S₂,
              ‖((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[p.height (jseq q₀) + D]) ⁻¹'
                  p.floorSetIoi j₀ a₀ ∩ p.floorSetIoi j₀ b₀)).toReal : ℂ) -
                ∑ i : Fin K, ((a i : ℂ) / (2 ^ M : ℂ)) *
                  ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n i]) ⁻¹'
                    p.floorSetIoi j₀ a₀ ∩ p.floorSetIoi j₀ b₀)).toReal : ℂ)‖ ≤
              (1 + (K : ℝ)) * p.floorLen j₀ * (1 / 2 : ℝ) ^ q₀ +
                (D : ℝ) * (1 / 2 : ℝ) ^ q₀ := by
            intro a₀ ha₀ b₀ hb₀
            have hraw := p.phaseVol_katok_stage_bound hk_at hj_le (hS₁ a₀ ha₀) (hS₂ b₀ hb₀) hD_le
            have hq_pow : (1 / (2 ^ q : ℝ)) ≤ (1 / 2 : ℝ) ^ q₀ := by
              rw [one_div, one_div, ← inv_pow]
              exact pow_le_pow_of_le_one (by positivity) (by norm_num) hq_ge
            have hj_pow : p.floorLen (jseq q₀) ≤ (1 / 2 : ℝ) ^ q₀ :=
              (p.floorLen_le_two_pow _).trans
                (pow_le_pow_of_le_one (by positivity) (by norm_num) hq_spec.1)
            have h1 : p.floorLen j₀ / (2 ^ q : ℝ) ≤ p.floorLen j₀ * (1 / 2 : ℝ) ^ q₀ := by
              rw [div_eq_mul_inv, ← one_div]
              exact mul_le_mul_of_nonneg_left hq_pow (p.floorLen_pos j₀).le
            have h2 : (D : ℝ) * p.floorLen (jseq q₀) ≤ (D : ℝ) * (1 / 2 : ℝ) ^ q₀ :=
              mul_le_mul_of_nonneg_left hj_pow (Nat.cast_nonneg _)
            have h3 : (K : ℝ) * (p.floorLen j₀ / (2 ^ q : ℝ)) ≤
                (K : ℝ) * (p.floorLen j₀ * (1 / 2 : ℝ) ^ q₀) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
            linarith
          have hsum_ab : ∀ a₀ ∈ S₁,
              ‖∑ b₀ ∈ S₂,
                  ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[p.height (jseq q₀) + D]) ⁻¹'
                      p.floorSetIoi j₀ a₀ ∩ p.floorSetIoi j₀ b₀)).toReal : ℂ) -
                ∑ b₀ ∈ S₂,
                  ∑ i : Fin K, ((a i : ℂ) / (2 ^ M : ℂ)) *
                    ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n i]) ⁻¹'
                      p.floorSetIoi j₀ a₀ ∩ p.floorSetIoi j₀ b₀)).toReal : ℂ)‖ ≤
              (S₂.card : ℝ) * ((1 + (K : ℝ)) * p.floorLen j₀ * (1 / 2 : ℝ) ^ q₀ +
                (D : ℝ) * (1 / 2 : ℝ) ^ q₀) := by
            intro a₀ ha₀
            rw [← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans ?_
            refine (Finset.sum_le_sum fun b₀ hb₀ ↦ hterm_ab a₀ ha₀ b₀ hb₀).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
          refine (Finset.sum_le_sum fun a₀ ha₀ ↦ hsum_ab a₀ ha₀).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact le_of_eq (by ring)
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hrhs_tend : Tendsto (fun q₀ : ℕ ↦
            ((S₁.card : ℝ) * (S₂.card : ℝ) * (1 + (K : ℝ)) * p.floorLen j₀) * (1 / 2 : ℝ) ^ q₀ +
              ((S₁.card : ℝ) * (S₂.card : ℝ) * (D : ℝ)) * (1 / 2 : ℝ) ^ q₀) atTop (𝓝 0) := by
          have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
            (by norm_num) (by norm_num)
          simpa using (tendsto_const_nhds.mul hpow).add (tendsto_const_nhds.mul hpow)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((eventually_ge_atTop j₀).mono herr)
      | zero => simp
      | add x y _ _ ihx ihy =>
        simp only [inner_add_right]
        exact ihx.add ihy
      | smul c x _ ihx =>
        simp only [inner_smul_right]
        exact tendsto_const_nhds.mul ihx
    | zero => simp
    | add x y _ _ ihx ihy =>
      simp only [map_add, inner_add_left]
      exact ihx.add ihy
    | smul c x _ ihx =>
      simp only [map_smul, inner_smul_left]
      exact tendsto_const_nhds.mul ihx

end RankOneParams

end Papers.arxiv_2410_11787
