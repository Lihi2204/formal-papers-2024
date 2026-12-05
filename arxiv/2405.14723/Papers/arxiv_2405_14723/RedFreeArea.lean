module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14723.BlockingGaps

/-!
# Red-Free Region Area and Lattice Count Bounds (`lem:red-free area`)

Formalizes Lemma `lem:red-free area` (`main.tex`, lines 955-976)
in both its continuous Lebesgue `volume` formulation (`ρ = 1`) and its discrete lattice-count
formulation (`1 ≤ ρ`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Definitions and measurability (`RedFreeDefinitionsAndMeasurability`)**:
   - `redFreeRegion`, `redFreeLatticeFinset`, `mem_redFreeLatticeFinset_of_mem`,
     `measurable_volume_redFreeRegion`, and `measurable_card_redFreeLatticeFinset`.
2. **Deterministic rectangle-cover bounds (`DeterministicRectangleCover`)**:
   - `volume_redFreeRegion_le_ennreal` and `card_redFreeLatticeFinset_le_ennreal`.
3. **Probabilistic `lem:red-free area` (`ProbabilisticRedFreeArea`)**:
   - `red_free_area_rho_one` and `red_free_lattice_count_rho`.
4. **Erratum disproof (`ErratumDisproof`)**:
   - `erratum_redFree_area_formula_false`: disproves the `main.tex` line 973 `2 D ∑ Z_k` typo
     (where `Z_k = 0` yields sum `0` while `redFreeRegion` has positive finite area).

## Source correspondence

Corresponds to `main.tex` (Section 3.2, lines 955-976, and
Section 4, lines 1052-1077).

## Formalization Notes

In `main.tex` line 973, the deterministic area bound is printed as
`\mathrm{Area}(F) \le 2D \sum_{|k| \le 3C/(r\sqrt{p})} Z_k`, which fails whenever all gaps
`Z_k = 0` (see `erratum_redFree_area_formula_false`). The sharp repair replaces `Z_k` with
`Z_k + 1` as proved in `volume_redFreeRegion_le_ennreal`.
-/

public section

namespace Papers.arxiv_2405_14723

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section RedFreeDefinitionsAndMeasurability

/-- Red-free region below the `x`-axis in `[-R_strip, R_strip]` outside all downward cones
anchored at `(k, -σCone)` with `|k| ≤ R_strip` and `I k ω` (`main.tex` line 958). -/
def redFreeRegion {Ω : Type*} (I : ℤ → Ω → Prop) (R_strip σCone : ℝ) (ω : Ω) : Set (ℝ × ℝ) :=
  (Set.Icc (-R_strip) R_strip ×ˢ Set.Iic (0 : ℝ)) \
    ⋃ k ∈ {k : ℤ | |(k : ℝ)| ≤ R_strip ∧ I k ω}, affineConeDown (k : ℝ) (-σCone)

lemma redFreeRegion_def {Ω : Type*} (I : ℤ → Ω → Prop) (R_strip σCone : ℝ) (ω : Ω) :
    redFreeRegion I R_strip σCone ω =
      (Set.Icc (-R_strip) R_strip ×ˢ Set.Iic (0 : ℝ)) \
        ⋃ k ∈ {k : ℤ | |(k : ℝ)| ≤ R_strip ∧ I k ω}, affineConeDown (k : ℝ) (-σCone) := by rfl

@[simp, grind =] lemma mem_redFreeRegion_iff {Ω : Type*} {I : ℤ → Ω → Prop}
    {R_strip σCone : ℝ} {ω : Ω} {z : ℝ × ℝ} :
    z ∈ redFreeRegion I R_strip σCone ω ↔
      -R_strip ≤ z.1 ∧ z.1 ≤ R_strip ∧ z.2 ≤ 0 ∧
      ∀ k : ℤ, |(k : ℝ)| ≤ R_strip → I k ω → -σCone - |z.1 - (k : ℝ)| < z.2 := by
  simp only [redFreeRegion_def, Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_Iic,
    Set.mem_iUnion, Set.mem_ofPred_eq, mem_affineConeDown_iff, not_exists, not_le, and_imp,
    and_assoc]

/-- Finite lattice-point box filter capturing all scaled sites `z / L` in `redFreeRegion`. -/
noncomputable def redFreeLatticeFinset {Ω : Type*} (I : ℤ → Ω → Prop)
    (L R_strip σCone : ℝ) (ω : Ω) : Finset (ℤ × ℤ) :=
  @Finset.filter (ℤ × ℤ)
    (fun z ↦ ((z.1 : ℝ) / L, (z.2 : ℝ) / L) ∈ redFreeRegion I R_strip σCone ω)
    (Classical.decPred _)
    (rectBox (-⌈L * R_strip⌉) ⌈L * R_strip⌉ (-⌈L * (σCone + 2 * R_strip)⌉) 0)

lemma redFreeLatticeFinset_def {Ω : Type*} (I : ℤ → Ω → Prop)
    (L R_strip σCone : ℝ) (ω : Ω) :
    redFreeLatticeFinset I L R_strip σCone ω =
      @Finset.filter (ℤ × ℤ)
        (fun z ↦ ((z.1 : ℝ) / L, (z.2 : ℝ) / L) ∈ redFreeRegion I R_strip σCone ω)
        (Classical.decPred _)
        (rectBox (-⌈L * R_strip⌉) ⌈L * R_strip⌉ (-⌈L * (σCone + 2 * R_strip)⌉) 0) := by rfl

@[simp, grind =] lemma mem_redFreeLatticeFinset_iff {Ω : Type*} {I : ℤ → Ω → Prop}
    {L R_strip σCone : ℝ} {ω : Ω} {z : ℤ × ℤ} :
    z ∈ redFreeLatticeFinset I L R_strip σCone ω ↔
      -⌈L * R_strip⌉ ≤ z.1 ∧ z.1 ≤ ⌈L * R_strip⌉ ∧
      -⌈L * (σCone + 2 * R_strip)⌉ ≤ z.2 ∧ z.2 ≤ 0 ∧
      -R_strip ≤ (z.1 : ℝ) / L ∧ (z.1 : ℝ) / L ≤ R_strip ∧ (z.2 : ℝ) / L ≤ 0 ∧
      ∀ k : ℤ, |(k : ℝ)| ≤ R_strip → I k ω →
        -σCone - |(z.1 : ℝ) / L - (k : ℝ)| < (z.2 : ℝ) / L := by
  classical
  simp only [redFreeLatticeFinset_def, Finset.mem_filter, mem_rectBox_iff,
    mem_redFreeRegion_iff, and_assoc]

lemma mem_redFreeLatticeFinset_iff_mem_region {Ω : Type*} {I : ℤ → Ω → Prop}
    {L R_strip σCone : ℝ} {ω : Ω} {z : ℤ × ℤ} :
    z ∈ redFreeLatticeFinset I L R_strip σCone ω ↔
      z ∈ rectBox (-⌈L * R_strip⌉) ⌈L * R_strip⌉ (-⌈L * (σCone + 2 * R_strip)⌉) 0 ∧
      ((z.1 : ℝ) / L, (z.2 : ℝ) / L) ∈ redFreeRegion I R_strip σCone ω := by
  classical
  rw [redFreeLatticeFinset_def, Finset.mem_filter]

/-- Whenever `0 < L` and an active site lies in `[-R_strip, R_strip]`, every lattice point
whose `L⁻¹`-rescaled image lies in `redFreeRegion` belongs to `redFreeLatticeFinset`. -/
lemma mem_redFreeLatticeFinset_of_mem {Ω : Type*} {I : ℤ → Ω → Prop}
    {L R_strip σCone : ℝ} (hL : 0 < L) {ω : Ω}
    (hk : ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k ω) {z : ℤ × ℤ}
    (hz : ((z.1 : ℝ) / L, (z.2 : ℝ) / L) ∈ redFreeRegion I R_strip σCone ω) :
    z ∈ redFreeLatticeFinset I L R_strip σCone ω := by
  rw [mem_redFreeLatticeFinset_iff_mem_region, mem_rectBox_iff]
  obtain ⟨hz1_lo, hz1_hi, hz2_hi, hcone⟩ := mem_redFreeRegion_iff.mp hz
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hz⟩
  · have h2 : -(L * R_strip) ≤ (z.1 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hz1_lo hL.le
      rwa [mul_div_cancel₀ _ hL.ne', mul_neg] at this
    have h3 : ((-z.1 : ℤ) : ℝ) ≤ (⌈L * R_strip⌉ : ℝ) := by
      push_cast; exact le_trans (by linarith) (Int.le_ceil _)
    have h4 : -z.1 ≤ ⌈L * R_strip⌉ := Int.cast_le.mp h3
    omega
  · have h2 : (z.1 : ℝ) ≤ L * R_strip := by
      have := mul_le_mul_of_nonneg_left hz1_hi hL.le
      rwa [mul_div_cancel₀ _ hL.ne'] at this
    exact Int.cast_le.mp (h2.trans (Int.le_ceil _))
  · rcases hk with ⟨k, hkR, hkI⟩
    have hlt := hcone k hkR hkI
    have habs_z : |(z.1 : ℝ) / L| ≤ R_strip := abs_le.mpr ⟨hz1_lo, hz1_hi⟩
    have hdiff : |(z.1 : ℝ) / L - (k : ℝ)| ≤ 2 * R_strip := by
      have := abs_sub ((z.1 : ℝ) / L) (k : ℝ); linarith
    have hy2 : -(L * (σCone + 2 * R_strip)) < (z.2 : ℝ) := by
      have := mul_lt_mul_of_pos_left (by linarith : -(σCone + 2 * R_strip) < (z.2 : ℝ) / L) hL
      rwa [mul_div_cancel₀ _ hL.ne', mul_neg] at this
    have hy3 : ((-z.2 : ℤ) : ℝ) < (⌈L * (σCone + 2 * R_strip)⌉ : ℝ) := by
      push_cast; exact lt_of_lt_of_le (by linarith) (Int.le_ceil _)
    have hy4 : -z.2 < ⌈L * (σCone + 2 * R_strip)⌉ := Int.cast_lt.mp hy3
    omega
  · have h2 : (z.2 : ℝ) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hz2_hi hL.le
      rwa [mul_div_cancel₀ _ hL.ne', mul_zero] at this
    exact_mod_cast h2

private noncomputable def stripCandidates (R_strip : ℝ) : Finset ℤ :=
  @Finset.filter ℤ (fun k ↦ |(k : ℝ)| ≤ R_strip) (Classical.decPred _)
    (Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋)

private lemma mem_stripCandidates_iff {R_strip : ℝ} {k : ℤ} :
    k ∈ stripCandidates R_strip ↔ |(k : ℝ)| ≤ R_strip := by
  classical
  rw [stripCandidates, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hk
  obtain ⟨hk1, hk2⟩ := abs_le.mp hk
  have h1 : -k ≤ ⌊R_strip⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have h2 : k ≤ ⌊R_strip⌋ := Int.le_floor.mpr hk2
  omega

private noncomputable def activeFilter {Ω : Type*} (I : ℤ → Ω → Prop)
    (R_strip : ℝ) (ω : Ω) : Finset ℤ :=
  @Finset.filter ℤ (fun k ↦ I k ω) (Classical.decPred _) (stripCandidates R_strip)

private noncomputable def regionOfSubset (R_strip σCone : ℝ) (T : Finset ℤ) : Set (ℝ × ℝ) :=
  (Set.Icc (-R_strip) R_strip ×ˢ Set.Iic (0 : ℝ)) \
    ⋃ k ∈ (T : Set ℤ), affineConeDown (k : ℝ) (-σCone)

private lemma redFreeRegion_eq_regionOfSubset {Ω : Type*} (I : ℤ → Ω → Prop)
    (R_strip σCone : ℝ) (ω : Ω) :
    redFreeRegion I R_strip σCone ω = regionOfSubset R_strip σCone (activeFilter I R_strip ω) := by
  classical
  rw [redFreeRegion_def, regionOfSubset]
  congr 1; ext z
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, activeFilter, Finset.mem_filter,
    mem_stripCandidates_iff, exists_prop]

private lemma measurableSet_activeFilter_eq {Ω : Type*} [MeasurableSpace Ω] (I : ℤ → Ω → Prop)
    (hI : ∀ k : ℤ, MeasurableSet {ω | I k ω}) (R_strip : ℝ) (T : Finset ℤ) :
    MeasurableSet {ω : Ω | activeFilter I R_strip ω = T} := by
  classical
  let S₀ := stripCandidates R_strip
  by_cases hsub : T ⊆ S₀
  · have heq : {ω : Ω | activeFilter I R_strip ω = T} =
        (⋂ k ∈ T, {ω | I k ω}) ∩ (⋂ k ∈ S₀ \ T, {ω | I k ω}ᶜ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Finset.mem_sdiff, Finset.ext_iff, activeFilter, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨fun k hk ↦ ((h k).mpr hk).2,
          fun k ⟨hkS, hkT⟩ hIk ↦ hkT ((h k).mp ⟨hkS, hIk⟩)⟩,
        fun ⟨h1, h2⟩ k ↦ ⟨fun ⟨hkS, hIk⟩ ↦ by_contra fun hkT ↦ h2 k ⟨hkS, hkT⟩ hIk,
          fun hkT ↦ ⟨hsub hkT, h1 k hkT⟩⟩⟩
    rw [heq]
    exact (MeasurableSet.biInter T.countable_toSet fun k _ ↦ hI k).inter
      (MeasurableSet.biInter (S₀ \ T).countable_toSet fun k _ ↦ (hI k).compl)
  · have hempty : {ω : Ω | activeFilter I R_strip ω = T} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun heq ↦ hsub (heq ▸ Finset.filter_subset _ S₀)
    rw [hempty]; exact MeasurableSet.empty

lemma measurable_volume_redFreeRegion {Ω : Type*} [MeasurableSpace Ω] (I : ℤ → Ω → Prop)
    (hI : ∀ k : ℤ, MeasurableSet {ω | I k ω}) (R_strip σCone : ℝ) :
    Measurable (fun ω ↦ volume (redFreeRegion I R_strip σCone ω)) := by
  classical
  let S₀ := stripCandidates R_strip
  let A : Finset ℤ → Set Ω := fun T ↦ {ω : Ω | activeFilter I R_strip ω = T}
  have hsum : (fun ω ↦ volume (redFreeRegion I R_strip σCone ω)) =
      fun ω ↦ ∑ T ∈ S₀.powerset, (A T).indicator (fun _ ↦ volume (regionOfSubset R_strip σCone T))
        ω := by
    ext ω
    let Tω := activeFilter I R_strip ω
    have hmem : Tω ∈ S₀.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ S₀)
    rw [Finset.sum_eq_single Tω (fun T _ hne ↦ Set.indicator_of_notMem
      (fun h ↦ hne (show Tω = T from h).symm) _) (fun hnot ↦ absurd hmem hnot),
      Set.indicator_of_mem rfl, redFreeRegion_eq_regionOfSubset]
  rw [hsum]
  exact Finset.measurable_sum S₀.powerset fun T _ ↦
    measurable_const.indicator (measurableSet_activeFilter_eq I hI R_strip T)

lemma measurable_card_redFreeLatticeFinset {Ω : Type*} [MeasurableSpace Ω] (I : ℤ → Ω → Prop)
    (hI : ∀ k : ℤ, MeasurableSet {ω | I k ω}) (L R_strip σCone : ℝ) :
    Measurable (fun ω ↦ (redFreeLatticeFinset I L R_strip σCone ω).card) := by
  classical
  let S₀ := stripCandidates R_strip
  let A : Finset ℤ → Set Ω := fun T ↦ {ω : Ω | activeFilter I R_strip ω = T}
  let c : Finset ℤ → ℕ := fun T ↦
    (@Finset.filter (ℤ × ℤ)
      (fun z ↦ ((z.1 : ℝ) / L, (z.2 : ℝ) / L) ∈ regionOfSubset R_strip σCone T)
      (Classical.decPred _)
      (rectBox (-⌈L * R_strip⌉) ⌈L * R_strip⌉ (-⌈L * (σCone + 2 * R_strip)⌉) 0)).card
  have hsum : (fun ω ↦ (redFreeLatticeFinset I L R_strip σCone ω).card) =
      fun ω ↦ ∑ T ∈ S₀.powerset, if ω ∈ A T then c T else 0 := by
    ext ω
    let Tω := activeFilter I R_strip ω
    have hmem : Tω ∈ S₀.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ S₀)
    rw [show (∑ T ∈ S₀.powerset, if ω ∈ A T then c T else 0) = c Tω by
      dsimp only [A]
      simp only [Set.mem_ofPred_eq]
      rw [Finset.sum_eq_single Tω (fun T _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm)
        (fun hnot ↦ absurd hmem hnot), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]]
    dsimp only [c]; congr 1; rw [redFreeLatticeFinset_def]; congr 1; ext z
    simp [Tω, redFreeRegion_eq_regionOfSubset I R_strip σCone ω]
  rw [hsum]
  exact Finset.measurable_sum S₀.powerset fun T _ ↦
    Measurable.ite (measurableSet_activeFilter_eq I hI R_strip T) measurable_const measurable_const

end RedFreeDefinitionsAndMeasurability

section DeterministicRectangleCover

private def consecPairs : List ℤ → List (ℤ × ℤ)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: consecPairs (b :: rest)

private lemma consecPairs_mem_lt :
    ∀ {l : List ℤ}, l.IsChain (· < ·) → ∀ p ∈ consecPairs l, p.1 < p.2
  | [], _, _, hp => by simp [consecPairs] at hp
  | [_], _, _, hp => by simp [consecPairs] at hp
  | a :: b :: rest, hch, p, hp => by
    rw [List.isChain_cons_cons] at hch; simp only [consecPairs, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact hch.1
    · exact consecPairs_mem_lt hch.2 p hp'

private lemma consecPairs_mem_left_right :
    ∀ {l : List ℤ} {p : ℤ × ℤ}, p ∈ consecPairs l → p.1 ∈ l ∧ p.2 ∈ l
  | [], _, hp => by simp [consecPairs] at hp
  | [_], _, hp => by simp [consecPairs] at hp
  | a :: b :: rest, p, hp => by
    simp only [consecPairs, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨by simp, by simp⟩
    · have h := consecPairs_mem_left_right hp'
      exact ⟨List.mem_cons_of_mem a h.1, List.mem_cons_of_mem a h.2⟩

private lemma isChain_lt_head_le_mem :
    ∀ {l : List ℤ} (hne : l ≠ []), l.IsChain (· < ·) → ∀ k ∈ l, l.head hne ≤ k
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, _, k, hk => by simp only [List.mem_singleton] at hk; subst hk; exact le_rfl
  | a :: b :: rest, _, hch, k, hk => by
    rw [List.isChain_cons_cons] at hch; simp only [List.head_cons]
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact le_rfl
    · exact hch.1.le.trans (isChain_lt_head_le_mem (List.cons_ne_nil b rest) hch.2 k hk')

private lemma isChain_lt_mem_le_getLast :
    ∀ {l : List ℤ} (hne : l ≠ []), l.IsChain (· < ·) → ∀ k ∈ l, k ≤ l.getLast hne
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, _, k, hk => by simp only [List.mem_singleton] at hk; subst hk; exact le_rfl
  | a :: b :: rest, _, hch, k, hk => by
    rw [List.isChain_cons_cons] at hch; rw [List.getLast_cons (List.cons_ne_nil b rest)]
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact hch.1.le.trans (isChain_lt_mem_le_getLast (List.cons_ne_nil b rest) hch.2 b (by simp))
    · exact isChain_lt_mem_le_getLast (List.cons_ne_nil b rest) hch.2 k hk'

private lemma consecPairs_no_between :
    ∀ {l : List ℤ}, l.IsChain (· < ·) → ∀ p ∈ consecPairs l, ∀ k ∈ l, ¬ (p.1 < k ∧ k < p.2)
  | [], _, _, hp, _, _, _ => by simp [consecPairs] at hp
  | [_], _, _, hp, _, _, _ => by simp [consecPairs] at hp
  | a :: b :: rest, hch, p, hp, k, hk, hbt => by
    rw [List.isChain_cons_cons] at hch; simp only [consecPairs, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · rcases List.mem_cons.mp hk with rfl | hk'
      · omega
      · have hle := isChain_lt_head_le_mem (List.cons_ne_nil b rest) hch.2 k hk'
        simp only [List.head_cons] at hle; omega
    · rcases List.mem_cons.mp hk with rfl | hk'
      · have hle := isChain_lt_head_le_mem (List.cons_ne_nil b rest) hch.2 p.1
          (consecPairs_mem_left_right hp').1
        simp only [List.head_cons] at hle; omega
      · exact consecPairs_no_between hch.2 p hp' k hk' hbt

private lemma exists_mem_consecPairs_of_between :
    ∀ {l : List ℤ} (hne : l ≠ []) {x : ℝ},
      (l.head hne : ℝ) < x → x < (l.getLast hne : ℝ) →
      ∃ p ∈ consecPairs l, (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ)
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, x, h1, h2 => by simp at h1 h2; linarith
  | a :: b :: rest, _, x, h1, h2 => by
    simp only [List.head_cons] at h1; rw [List.getLast_cons (List.cons_ne_nil b rest)] at h2
    by_cases hxb : x ≤ (b : ℝ)
    · exact ⟨(a, b), by simp [consecPairs], h1.le, hxb⟩
    · have hbx : ((b :: rest).head (List.cons_ne_nil b rest) : ℝ) < x := by
        simpa using lt_of_not_ge hxb
      obtain ⟨p, hp, hp1, hp2⟩ :=
        exists_mem_consecPairs_of_between (List.cons_ne_nil b rest) hbx h2
      exact ⟨p, by simp [consecPairs, hp], hp1, hp2⟩

private lemma sum_consecPairs_Ico (f : ℤ → ℝ≥0∞) :
    ∀ {l : List ℤ} (hne : l ≠ []), l.IsChain (· < ·) →
      ((consecPairs l).map fun p ↦ ∑ j ∈ Finset.Ico p.1 p.2, f j).sum =
        ∑ j ∈ Finset.Ico (l.head hne) (l.getLast hne), f j
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => by simp [consecPairs]
  | a :: b :: rest, _, hch => by
    rw [List.isChain_cons_cons] at hch
    have ih := sum_consecPairs_Ico f (List.cons_ne_nil b rest) hch.2
    have hlast : b ≤ (b :: rest).getLast (List.cons_ne_nil b rest) :=
      isChain_lt_mem_le_getLast (List.cons_ne_nil b rest) hch.2 b (by simp)
    simp only [consecPairs, List.map_cons, List.sum_cons, List.head_cons,
      List.getLast_cons (List.cons_ne_nil b rest), ih]
    rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b _),
      Finset.Ico_union_Ico_eq_Ico hch.1.le hlast]

private noncomputable def activeInIcc {Ω : Type*} (I : ℤ → Ω → Prop)
    (N : ℤ) (ω : Ω) : Finset ℤ :=
  @Finset.filter ℤ (fun k ↦ I k ω) (Classical.decPred _) (Finset.Icc (-N) N)

private lemma mem_activeInIcc_iff_mem_Icc {Ω : Type*} {I : ℤ → Ω → Prop} {N : ℤ} {ω : Ω}
    {k : ℤ} : k ∈ activeInIcc I N ω ↔ k ∈ Finset.Icc (-N) N ∧ I k ω := by
  classical
  rw [activeInIcc, Finset.mem_filter]

private lemma mem_activeInIcc_iff {Ω : Type*} {I : ℤ → Ω → Prop} {R_strip : ℝ} {ω : Ω} {k : ℤ} :
    k ∈ activeInIcc I ⌊R_strip⌋ ω ↔ |(k : ℝ)| ≤ R_strip ∧ I k ω := by
  rw [mem_activeInIcc_iff_mem_Icc, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hk1, hk2⟩, hkI⟩ ↦ ⟨abs_le.mpr ⟨?_, ?_⟩, hkI⟩, fun ⟨hkR, hkI⟩ ↦ ⟨?_, hkI⟩⟩
  · have h1 : (-⌊R_strip⌋ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith [Int.floor_le R_strip]
  · exact le_trans (by exact_mod_cast hk2) (Int.floor_le R_strip)
  · obtain ⟨hk1, hk2⟩ := abs_le.mp hkR
    have h1 : -k ≤ ⌊R_strip⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega, Int.le_floor.mpr hk2⟩

private lemma activeInIcc_sort_ne_nil {Ω : Type*} {I : ℤ → Ω → Prop} {R_strip : ℝ} {ω : Ω}
    (hne : ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k ω) :
    (activeInIcc I ⌊R_strip⌋ ω).sort (· ≤ ·) ≠ [] := by
  obtain ⟨k, hk⟩ := hne
  exact List.ne_nil_of_mem ((Finset.mem_sort (· ≤ ·)).mpr (mem_activeInIcc_iff.mpr hk))

private def rectCover (x₁ x₂ : ℤ) (σCone : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (x₁ : ℝ) (x₂ : ℝ) ×ˢ Set.Icc (-(σCone + ((x₂ : ℝ) - (x₁ : ℝ)))) 0

private lemma mem_cover_rect_of_mem_redFreeRegion {Ω : Type*} {I : ℤ → Ω → Prop}
    {R_strip σCone : ℝ} {ω : Ω} (hne : ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k ω)
    {z : ℝ × ℝ} (hz : z ∈ redFreeRegion I R_strip σCone ω) :
    let N := ⌊R_strip⌋
    let l := (activeInIcc I N ω).sort (· ≤ ·)
    let hne_l := activeInIcc_sort_ne_nil hne
    z ∈ rectCover (-(N + 1)) (l.head hne_l) σCone ∨
      (∃ p ∈ consecPairs l, z ∈ rectCover p.1 p.2 σCone) ∨
      z ∈ rectCover (l.getLast hne_l) (N + 1) σCone := by
  intro N l hne_l
  obtain ⟨hx_lo, hx_hi, hy_hi, hcone⟩ := mem_redFreeRegion_iff.mp hz
  have hN_lt : R_strip < (N : ℝ) + 1 := Int.lt_floor_add_one R_strip
  have hx_lo' : ((-(N + 1) : ℤ) : ℝ) ≤ z.1 := by push_cast; linarith
  have hx_hi' : z.1 ≤ ((N + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hy_cone : ∀ k ∈ l, -σCone - |z.1 - (k : ℝ)| < z.2 := fun k hk ↦ by
    have hkc := mem_activeInIcc_iff.mp ((Finset.mem_sort (· ≤ ·)).mp hk)
    exact hcone k hkc.1 hkc.2
  by_cases hleft : z.1 ≤ (l.head hne_l : ℝ)
  · left
    have hhead := hy_cone (l.head hne_l) (List.head_mem hne_l)
    have habs : |z.1 - (l.head hne_l : ℝ)| ≤ (l.head hne_l : ℝ) - ((-(N + 1) : ℤ) : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hleft)]; push_cast at hx_lo' ⊢; linarith
    exact ⟨⟨hx_lo', hleft⟩, by push_cast at habs ⊢; linarith, hy_hi⟩
  · by_cases hright : (l.getLast hne_l : ℝ) ≤ z.1
    · right; right
      have hlast := hy_cone (l.getLast hne_l) (List.getLast_mem hne_l)
      have habs : |z.1 - (l.getLast hne_l : ℝ)| ≤ ((N + 1 : ℤ) : ℝ) - (l.getLast hne_l : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hright)]; linarith
      exact ⟨⟨hright, hx_hi'⟩, by push_cast at habs ⊢; linarith, hy_hi⟩
    · right; left
      obtain ⟨p, hp, hp1, hp2⟩ := exists_mem_consecPairs_of_between hne_l
        (lt_of_not_ge hleft) (lt_of_not_ge hright)
      have hp_mem := hy_cone p.1 (consecPairs_mem_left_right hp).1
      have habs : |z.1 - (p.1 : ℝ)| ≤ (p.2 : ℝ) - (p.1 : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hp1)]; linarith
      exact ⟨p, hp, ⟨hp1, hp2⟩, by linarith, hy_hi⟩

private lemma two_mul_sum_range_add_two (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, (k + 2) = n * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma gap_sum_left_tail_ge {Ω : Type*} (I : ℤ → Ω → Prop) (ω : Ω) {a b : ℤ}
    (hab : a ≤ b) (hno : ∀ j : ℤ, a ≤ j → j < b → ¬ I j ω) :
    (((b - a).toNat * ((b - a).toNat + 3) : ℕ) : ℝ≥0∞) ≤
      2 * ∑ j ∈ Finset.Ico a b, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1) := by
  let n : ℕ := (b - a).toNat
  have hn_eq : (n : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  have hsum_eq : ∑ j ∈ Finset.Ico a b, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1) =
      ∑ i ∈ Finset.range n, (((rightGap I (a + (i : ℤ)) ω : ℕ∞) : ℝ≥0∞) + 1) := by
    refine Finset.sum_bij (fun j _ ↦ (j - a).toNat)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; dsimp only [n]; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun i hi ↦ by rw [Finset.mem_range] at hi; exact ⟨a + i, Finset.mem_Ico.mpr
        ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [show a + ((j - a).toNat : ℤ) = j from by omega])
  rw [hsum_eq]
  have hge : (∑ i ∈ Finset.range n, ((n - i + 1 : ℕ) : ℝ≥0∞)) ≤
      ∑ i ∈ Finset.range n, (((rightGap I (a + (i : ℤ)) ω : ℕ∞) : ℝ≥0∞) + 1) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hgap : ((n - i : ℕ) : ℕ∞) ≤ rightGap I (a + (i : ℤ)) ω :=
      (le_rightGap_iff I _ ω _).mpr fun m hm ↦ hno _ (by omega) (by omega)
    have hcast : ((n - i : ℕ) : ℝ≥0∞) ≤ ((rightGap I (a + (i : ℤ)) ω : ℕ∞) : ℝ≥0∞) := by
      simpa [ENat.toENNReal_coe] using (ENat.toENNReal_le.mpr hgap)
    simpa [Nat.cast_add] using add_le_add_left hcast 1
  have hrefl : ∑ i ∈ Finset.range n, (n - i + 1) = ∑ k ∈ Finset.range n, (k + 2) := by
    rw [← Finset.sum_range_reflect (fun k ↦ k + 2) n]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi; omega
  calc (((n * (n + 3) : ℕ) : ℝ≥0∞))
    _ = 2 * ((∑ k ∈ Finset.range n, (k + 2) : ℕ) : ℝ≥0∞) := by
        norm_cast; exact (two_mul_sum_range_add_two n).symm
    _ = 2 * ∑ i ∈ Finset.range n, ((n - i + 1 : ℕ) : ℝ≥0∞) := by rw [← hrefl, Nat.cast_sum]
    _ ≤ 2 * ∑ i ∈ Finset.range n, (((rightGap I (a + (i : ℤ)) ω : ℕ∞) : ℝ≥0∞) + 1) :=
        mul_le_mul_of_nonneg_left hge (by positivity)

private lemma gap_sum_Ico_ge {Ω : Type*} (I : ℤ → Ω → Prop) (ω : Ω) {a b : ℤ}
    (hab : a < b) (hno : ∀ j : ℤ, a < j → j < b → ¬ I j ω) :
    (((b - a).toNat * ((b - a).toNat + 1) : ℕ) : ℝ≥0∞) ≤
      2 * ∑ j ∈ Finset.Ico a b, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1) := by
  let g : ℤ → ℝ≥0∞ := fun j ↦ (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1)
  have hsplit : ∑ j ∈ Finset.Ico a b, g j = g a + ∑ j ∈ Finset.Ico (a + 1) b, g j := by
    rw [← Finset.Ico_union_Ico_eq_Ico (by omega : a ≤ a + 1) (by omega : a + 1 ≤ b),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a (a + 1) b),
      show a + 1 = Order.succ a from rfl, Finset.Ico_succ_right_eq_Icc, Finset.Icc_self,
      Finset.sum_singleton]
  have htail := gap_sum_left_tail_ge I ω (by omega : a + 1 ≤ b) fun j hj1 hj2 ↦ hno j (by omega) hj2
  let d : ℕ := (b - a).toNat
  have hd_pos : 1 ≤ d := by dsimp only [d]; omega
  have hnat : d * (d + 1) = 2 + (b - (a + 1)).toNat * ((b - (a + 1)).toNat + 3) := by
    have hsub : (b - (a + 1)).toNat = d - 1 := by dsimp only [d]; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd_pos
    have hsub2 : d - 1 = k := by omega
    rw [hsub, hsub2, hk]; ring
  calc (((d * (d + 1) : ℕ) : ℝ≥0∞))
    _ = (2 : ℝ≥0∞) + (((b - (a + 1)).toNat * ((b - (a + 1)).toNat + 3) : ℕ) : ℝ≥0∞) := by
        rw [hnat]; norm_cast
    _ ≤ 2 * g a + 2 * ∑ j ∈ Finset.Ico (a + 1) b, g j :=
        add_le_add
          (by simpa using mul_le_mul_of_nonneg_left (le_add_self : (1 : ℝ≥0∞) ≤ g a) bot_le)
          htail
    _ = 2 * ∑ j ∈ Finset.Ico a b, g j := by rw [← mul_add, ← hsplit]

private lemma sum_squares_cover_le {Ω : Type*} (I : ℤ → Ω → Prop) {R_strip : ℝ}
    {ω : Ω} (hne : ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k ω) :
    let N := ⌊R_strip⌋
    let l := (activeInIcc I N ω).sort (· ≤ ·)
    let hne_l := activeInIcc_sort_ne_nil hne
    (((l.head hne_l - -(N + 1)).toNat ^ 2 : ℕ) : ℝ≥0∞) +
      ((consecPairs l).map fun p ↦ (((p.2 - p.1).toNat ^ 2 : ℕ) : ℝ≥0∞)).sum +
      (((N + 1 - l.getLast hne_l).toNat ^ 2 : ℕ) : ℝ≥0∞) ≤
      2 * ∑ j ∈ Finset.Icc (-N) N, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1) := by
  intro N l hne_l
  have hch : l.IsChain (· < ·) := (Finset.sortedLT_sort (activeInIcc I N ω)).isChain
  have hhead_Icc : -N ≤ l.head hne_l ∧ l.head hne_l ≤ N :=
    Finset.mem_Icc.mp (mem_activeInIcc_iff_mem_Icc.mp
      ((Finset.mem_sort (· ≤ ·)).mp (List.head_mem hne_l))).1
  have hlast_Icc : -N ≤ l.getLast hne_l ∧ l.getLast hne_l ≤ N :=
    Finset.mem_Icc.mp (mem_activeInIcc_iff_mem_Icc.mp
      ((Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hne_l))).1
  have hhead_le_last : l.head hne_l ≤ l.getLast hne_l :=
    isChain_lt_head_le_mem hne_l hch (l.getLast hne_l) (List.getLast_mem hne_l)
  let g : ℤ → ℝ≥0∞ := fun j ↦ (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1)
  have hno_left : ∀ j : ℤ, -N ≤ j → j < l.head hne_l → ¬ I j ω := fun j hj1 hj2 hIj ↦ by
    have hj_mem : j ∈ l := (Finset.mem_sort (· ≤ ·)).mpr
      (mem_activeInIcc_iff_mem_Icc.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hIj⟩)
    have hle : l.head hne_l ≤ j := isChain_lt_head_le_mem hne_l hch j hj_mem
    omega
  have hno_right : ∀ j : ℤ, l.getLast hne_l < j → j < N + 1 → ¬ I j ω := fun j hj1 hj2 hIj ↦ by
    have hj_mem : j ∈ l := (Finset.mem_sort (· ≤ ·)).mpr
      (mem_activeInIcc_iff_mem_Icc.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hIj⟩)
    have hle : j ≤ l.getLast hne_l := isChain_lt_mem_le_getLast hne_l hch j hj_mem
    omega
  have hmid :
      ((consecPairs l).map fun p ↦ (((p.2 - p.1).toNat ^ 2 : ℕ) : ℝ≥0∞)).sum ≤
        2 * ∑ j ∈ Finset.Ico (l.head hne_l) (l.getLast hne_l), g j := by
    rw [← sum_consecPairs_Ico g hne_l hch]
    have hmap_sum : ∀ ps : List (ℤ × ℤ),
        (∀ p ∈ ps, p.1 < p.2 ∧ ∀ j : ℤ, p.1 < j → j < p.2 → ¬ I j ω) →
        (ps.map fun p ↦ (((p.2 - p.1).toNat ^ 2 : ℕ) : ℝ≥0∞)).sum ≤
          2 * (ps.map fun p ↦ ∑ j ∈ Finset.Ico p.1 p.2, g j).sum := by
      intro ps hps
      induction ps with
      | nil => simp
      | cons p ps ih =>
        obtain ⟨hp_lt, hp_no⟩ := hps p (by simp)
        have hsq : (p.2 - p.1).toNat ^ 2 ≤ (p.2 - p.1).toNat * ((p.2 - p.1).toNat + 1) := by
          nlinarith
        simp only [List.map_cons, List.sum_cons, mul_add]
        exact add_le_add ((by exact_mod_cast hsq : (((p.2 - p.1).toNat ^ 2 : ℕ) : ℝ≥0∞) ≤
            _).trans (gap_sum_Ico_ge I ω hp_lt hp_no))
          (ih fun q hq ↦ hps q (List.mem_cons_of_mem p hq))
    refine hmap_sum (consecPairs l) fun p hp ↦ ⟨consecPairs_mem_lt hch p hp, fun j hj1 hj2 hIj ↦ ?_⟩
    have h1 := (Finset.mem_Icc.mp (mem_activeInIcc_iff_mem_Icc.mp
      ((Finset.mem_sort (· ≤ ·)).mp (consecPairs_mem_left_right hp).1)).1).1
    have h2 := (Finset.mem_Icc.mp (mem_activeInIcc_iff_mem_Icc.mp
      ((Finset.mem_sort (· ≤ ·)).mp (consecPairs_mem_left_right hp).2)).1).2
    exact consecPairs_no_between hch p hp j
      ((Finset.mem_sort (· ≤ ·)).mpr (mem_activeInIcc_iff_mem_Icc.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hIj⟩)) ⟨hj1, hj2⟩
  have hleft_gap := gap_sum_left_tail_ge I ω hhead_Icc.1 hno_left
  have hright_gap := gap_sum_Ico_ge I ω (by omega : l.getLast hne_l < N + 1) hno_right
  let n := (l.head hne_l - (-N)).toNat
  let dR := (N + 1 - l.getLast hne_l).toNat
  have hdR_pos : 1 ≤ dR := by dsimp only [dR]; omega
  have hlr : (((n + 1) ^ 2 : ℕ) : ℝ≥0∞) + ((dR ^ 2 : ℕ) : ℝ≥0∞) ≤
      2 * ∑ j ∈ Finset.Ico (-N) (l.head hne_l), g j +
        2 * ∑ j ∈ Finset.Ico (l.getLast hne_l) (N + 1), g j := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have h1 : (((0 + 1) ^ 2 : ℕ) : ℝ≥0∞) + ((dR ^ 2 : ℕ) : ℝ≥0∞) ≤
          ((dR * (dR + 1) : ℕ) : ℝ≥0∞) := by norm_cast; nlinarith
      rw [hn0]; exact h1.trans (le_add_of_nonneg_of_le bot_le hright_gap)
    · have h1 : (((n + 1) ^ 2 : ℕ) : ℝ≥0∞) ≤ ((n * (n + 3) : ℕ) : ℝ≥0∞) := by
        norm_cast; nlinarith
      have h2 : ((dR ^ 2 : ℕ) : ℝ≥0∞) ≤ ((dR * (dR + 1) : ℕ) : ℝ≥0∞) := by
        norm_cast; nlinarith
      exact add_le_add (h1.trans hleft_gap) (h2.trans hright_gap)
  rw [show (l.head hne_l - -(N + 1)).toNat = n + 1 from by dsimp only [n]; omega]
  have hpart : ∑ j ∈ Finset.Ico (-N) (l.head hne_l), g j +
      ∑ j ∈ Finset.Ico (l.head hne_l) (l.getLast hne_l), g j +
      ∑ j ∈ Finset.Ico (l.getLast hne_l) (N + 1), g j = ∑ j ∈ Finset.Icc (-N) N, g j := by
    rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
      Finset.Ico_union_Ico_eq_Ico hhead_Icc.1 hhead_le_last,
      ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
      Finset.Ico_union_Ico_eq_Ico (le_trans hhead_Icc.1 hhead_le_last) (by omega),
      show N + 1 = Order.succ N from rfl, Finset.Ico_succ_right_eq_Icc]
  have hcomb : (((n + 1) ^ 2 : ℕ) : ℝ≥0∞) +
      ((consecPairs l).map fun p ↦ (((p.2 - p.1).toNat ^ 2 : ℕ) : ℝ≥0∞)).sum +
      ((dR ^ 2 : ℕ) : ℝ≥0∞) ≤
      2 * ∑ j ∈ Finset.Ico (-N) (l.head hne_l), g j +
      2 * ∑ j ∈ Finset.Ico (l.head hne_l) (l.getLast hne_l), g j +
      2 * ∑ j ∈ Finset.Ico (l.getLast hne_l) (N + 1), g j := by
    rw [add_assoc, add_comm (((consecPairs l).map _).sum) _, ← add_assoc,
      add_assoc (2 * _), add_comm (2 * ∑ j ∈ Finset.Ico (l.head hne_l) _, g j) _, ← add_assoc]
    exact add_le_add hlr hmid
  exact hcomb.trans_eq (by rw [← mul_add, ← mul_add, hpart])

private lemma sum_measureRect_le_ennreal {Ω : Type*} (I : ℤ → Ω → Prop) {R_strip C : ℝ}
    (hC : 0 ≤ C) {ω : Ω} (hne : ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k ω)
    (F : ℤ → ℤ → ℝ≥0∞)
    (hF : ∀ {x₁ x₂ : ℤ}, x₁ < x₂ →
      F x₁ x₂ ≤ ENNReal.ofReal C * (((x₂ - x₁).toNat ^ 2 : ℕ) : ℝ≥0∞)) :
    let N := ⌊R_strip⌋
    let l := (activeInIcc I N ω).sort (· ≤ ·)
    let hne_l := activeInIcc_sort_ne_nil hne
    F (-(N + 1)) (l.head hne_l) + ((consecPairs l).map fun p ↦ F p.1 p.2).sum +
        F (l.getLast hne_l) (N + 1) ≤
      ENNReal.ofReal (2 * C) *
        ∑ j ∈ Finset.Icc (-N) N, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1) := by
  intro N l hne_l
  have hhead_Icc : -N ≤ l.head hne_l ∧ l.head hne_l ≤ N :=
    Finset.mem_Icc.mp (mem_activeInIcc_iff_mem_Icc.mp
      ((Finset.mem_sort (· ≤ ·)).mp (List.head_mem hne_l))).1
  have hlast_Icc : -N ≤ l.getLast hne_l ∧ l.getLast hne_l ≤ N :=
    Finset.mem_Icc.mp (mem_activeInIcc_iff_mem_Icc.mp
      ((Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hne_l))).1
  have hch : l.IsChain (· < ·) := (Finset.sortedLT_sort (activeInIcc I N ω)).isChain
  have hmid : ((consecPairs l).map fun p ↦ F p.1 p.2).sum ≤
      ENNReal.ofReal C *
        ((consecPairs l).map fun p ↦ (((p.2 - p.1).toNat ^ 2 : ℕ) : ℝ≥0∞)).sum := by
    have aux : ∀ ps : List (ℤ × ℤ), (∀ p ∈ ps, p.1 < p.2) →
        (ps.map fun p ↦ F p.1 p.2).sum ≤
          ENNReal.ofReal C * (ps.map fun p ↦ (((p.2 - p.1).toNat ^ 2 : ℕ) : ℝ≥0∞)).sum := by
      intro ps hps; induction ps with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        exact add_le_add (hF (hps p (by simp))) (ih fun q hq ↦ hps q (List.mem_cons_of_mem p hq))
    exact aux (consecPairs l) fun p hp ↦ consecPairs_mem_lt hch p hp
  calc F (-(N + 1)) (l.head hne_l) + ((consecPairs l).map fun p ↦ F p.1 p.2).sum +
          F (l.getLast hne_l) (N + 1)
    _ ≤ ENNReal.ofReal C *
          ((((l.head hne_l - -(N + 1)).toNat ^ 2 : ℕ) : ℝ≥0∞) +
            ((consecPairs l).map fun p ↦ (((p.2 - p.1).toNat ^ 2 : ℕ) : ℝ≥0∞)).sum +
            (((N + 1 - l.getLast hne_l).toNat ^ 2 : ℕ) : ℝ≥0∞)) := by
        rw [mul_add, mul_add]
        exact add_le_add (add_le_add (hF (by omega)) hmid) (hF (by omega))
    _ ≤ ENNReal.ofReal C *
          (2 * ∑ j ∈ Finset.Icc (-N) N, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1)) :=
        mul_le_mul_of_nonneg_left (sum_squares_cover_le I hne) bot_le
    _ = ENNReal.ofReal (2 * C) *
          ∑ j ∈ Finset.Icc (-N) N, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1) := by
        rw [← mul_assoc, show ENNReal.ofReal C * 2 = ENNReal.ofReal (2 * C) by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
            ← ENNReal.ofReal_mul hC, mul_comm]]

private lemma volume_rectCover_le {x₁ x₂ : ℤ} (hx : x₁ < x₂) {σCone : ℝ} (hσ : 0 ≤ σCone) :
    volume (rectCover x₁ x₂ σCone) ≤
      ENNReal.ofReal (σCone + 1) * (((x₂ - x₁).toNat ^ 2 : ℕ) : ℝ≥0∞) := by
  let d : ℕ := (x₂ - x₁).toNat
  have hd_eq : (d : ℤ) = x₂ - x₁ := Int.toNat_of_nonneg (by omega)
  have hd_real : (x₂ : ℝ) - (x₁ : ℝ) = (d : ℝ) := by exact_mod_cast hd_eq.symm
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  rw [rectCover, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    zero_sub, neg_neg, hd_real, ← ENNReal.ofReal_mul (by positivity)]
  have hmul : (d : ℝ) * (σCone + (d : ℝ)) ≤ (σCone + 1) * (d : ℝ) ^ 2 := by
    have h1 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  refine (ENNReal.ofReal_le_ofReal hmul).trans_eq ?_
  rw [ENNReal.ofReal_mul (by linarith), show (d : ℝ) ^ 2 = ((d ^ 2 : ℕ) : ℝ) by push_cast; ring,
    ENNReal.ofReal_natCast]

private lemma measure_biUnion_list_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {β : Type*} (l : List β) (S : β → Set α) :
    μ (⋃ b ∈ l, S b) ≤ (l.map fun b ↦ μ (S b)).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, List.map_cons, List.sum_cons]
    exact (measure_union_le _ _).trans (add_le_add le_rfl (by simpa [Set.iUnion_or] using ih))

/-- Sharp deterministic `volume` bound for `redFreeRegion` (`main.tex` line 973 repaired by
replacing `Z_j` with `Z_j + 1`):
`volume (redFreeRegion I R_strip σCone ω) ≤ ENNReal.ofReal (2 * (σCone + 1)) * ∑ (Z_j + 1)`. -/
theorem volume_redFreeRegion_le_ennreal {Ω : Type*} (I : ℤ → Ω → Prop) {R_strip σCone : ℝ}
    (_hR : 0 ≤ R_strip) (hσ : 0 ≤ σCone) {ω : Ω}
    (hne : ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k ω) :
    volume (redFreeRegion I R_strip σCone ω) ≤
      ENNReal.ofReal (2 * (σCone + 1)) *
        ∑ j ∈ Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1) := by
  let N := ⌊R_strip⌋
  let l := (activeInIcc I N ω).sort (· ≤ ·)
  let hne_l := activeInIcc_sort_ne_nil hne
  have hsub : redFreeRegion I R_strip σCone ω ⊆
      rectCover (-(N + 1)) (l.head hne_l) σCone ∪
      (⋃ p ∈ consecPairs l, rectCover p.1 p.2 σCone) ∪
      rectCover (l.getLast hne_l) (N + 1) σCone := fun z hz ↦ by
    rcases mem_cover_rect_of_mem_redFreeRegion hne hz with h1 | ⟨p, hp, h2⟩ | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨p, hp, h2⟩))
    · exact Or.inr h3
  calc volume (redFreeRegion I R_strip σCone ω)
    _ ≤ volume (rectCover (-(N + 1)) (l.head hne_l) σCone) +
          ((consecPairs l).map fun p ↦ volume (rectCover p.1 p.2 σCone)).sum +
          volume (rectCover (l.getLast hne_l) (N + 1) σCone) := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
        exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_list_le _ _ _))
    _ ≤ ENNReal.ofReal (2 * (σCone + 1)) *
          ∑ j ∈ Finset.Icc (-N) N, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1) :=
        sum_measureRect_le_ennreal I (by linarith) hne (fun x₁ x₂ ↦ volume (rectCover x₁ x₂ σCone))
          fun hx ↦ volume_rectCover_le hx hσ

private noncomputable def latticeRectBox (L : ℝ) (x₁ x₂ : ℤ) (σCone : ℝ) : Finset (ℤ × ℤ) :=
  rectBox ⌈L * (x₁ : ℝ)⌉ ⌊L * (x₂ : ℝ)⌋ ⌈-L * (σCone + ((x₂ : ℝ) - (x₁ : ℝ)))⌉ 0

private lemma mem_latticeRectBox_of_mem_rectCover {L : ℝ} (hL : 0 < L) {x₁ x₂ : ℤ}
    {σCone : ℝ} {z : ℤ × ℤ} (hz : ((z.1 : ℝ) / L, (z.2 : ℝ) / L) ∈ rectCover x₁ x₂ σCone) :
    z ∈ latticeRectBox L x₁ x₂ σCone := by
  rcases hz with ⟨⟨hx1, hx2⟩, hy1, hy2⟩
  dsimp only at hx1 hx2 hy1 hy2
  rw [latticeRectBox, mem_rectBox_iff]
  have hx1' : L * (x₁ : ℝ) ≤ (z.1 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hx1 hL.le; rwa [mul_div_cancel₀ _ hL.ne'] at this
  have hx2' : (z.1 : ℝ) ≤ L * (x₂ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hx2 hL.le; rwa [mul_div_cancel₀ _ hL.ne'] at this
  have hy1' : -L * (σCone + ((x₂ : ℝ) - (x₁ : ℝ))) ≤ (z.2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hy1 hL.le
    rwa [mul_div_cancel₀ _ hL.ne', mul_neg, ← neg_mul] at this
  have hy2' : (z.2 : ℝ) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hy2 hL.le; rwa [mul_div_cancel₀ _ hL.ne', mul_zero] at this
  exact ⟨Int.ceil_le.mpr hx1', Int.le_floor.mpr hx2', Int.ceil_le.mpr hy1', by exact_mod_cast hy2'⟩

private lemma card_latticeRectBox_le {L : ℝ} (hL : 1 ≤ L) {x₁ x₂ : ℤ} (hx : x₁ < x₂)
    {σCone : ℝ} (hσ : 0 ≤ σCone) :
    ((latticeRectBox L x₁ x₂ σCone).card : ℝ≥0∞) ≤
      ENNReal.ofReal (4 * L ^ 2 * (σCone + 1)) * (((x₂ - x₁).toNat ^ 2 : ℕ) : ℝ≥0∞) := by
  let d : ℕ := (x₂ - x₁).toNat
  have hd_eq : (d : ℤ) = x₂ - x₁ := Int.toNat_of_nonneg (by omega)
  have hd_real : (x₂ : ℝ) - (x₁ : ℝ) = (d : ℝ) := by exact_mod_cast hd_eq.symm
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hcard : (latticeRectBox L x₁ x₂ σCone).card =
      (⌊L * (x₂ : ℝ)⌋ + 1 - ⌈L * (x₁ : ℝ)⌉).toNat *
        (0 + 1 - ⌈-L * (σCone + ((x₂ : ℝ) - (x₁ : ℝ)))⌉).toNat := by
    rw [latticeRectBox, rectBox_def, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have hx_bound : ((⌊L * (x₂ : ℝ)⌋ + 1 - ⌈L * (x₁ : ℝ)⌉).toNat : ℝ) ≤ 2 * L * (d : ℝ) := by
    have h1 : ((⌊L * (x₂ : ℝ)⌋ + 1 - ⌈L * (x₁ : ℝ)⌉ : ℤ) : ℝ) ≤ L * (d : ℝ) + 1 := by
      push_cast; rw [← hd_real]; linarith [Int.floor_le (L * (x₂ : ℝ)), Int.le_ceil (L * (x₁ : ℝ))]
    have h2 : (1 : ℝ) ≤ L * (d : ℝ) := one_le_mul_of_one_le_of_one_le hL hd1
    rcases le_or_gt (0 : ℤ) (⌊L * (x₂ : ℝ)⌋ + 1 - ⌈L * (x₁ : ℝ)⌉) with hnn | hneg
    · have hcast : ((⌊L * (x₂ : ℝ)⌋ + 1 - ⌈L * (x₁ : ℝ)⌉).toNat : ℝ) =
          ((⌊L * (x₂ : ℝ)⌋ + 1 - ⌈L * (x₁ : ℝ)⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      linarith
    · rw [Int.toNat_of_nonpos hneg.le, Nat.cast_zero]; positivity
  have hy_bound : ((0 + 1 - ⌈-L * (σCone + ((x₂ : ℝ) - (x₁ : ℝ)))⌉).toNat : ℝ) ≤
      2 * L * (σCone + (d : ℝ)) := by
    have h1 : ((0 + 1 - ⌈-L * (σCone + ((x₂ : ℝ) - (x₁ : ℝ)))⌉ : ℤ) : ℝ) ≤
        L * (σCone + (d : ℝ)) + 1 := by
      push_cast; rw [← hd_real]; linarith [Int.le_ceil (-L * (σCone + ((x₂ : ℝ) - (x₁ : ℝ))))]
    have h2 : (1 : ℝ) ≤ L * (σCone + (d : ℝ)) := one_le_mul_of_one_le_of_one_le hL (by linarith)
    rcases le_or_gt (0 : ℤ) (0 + 1 - ⌈-L * (σCone + ((x₂ : ℝ) - (x₁ : ℝ)))⌉) with hnn | hneg
    · have hcast : ((0 + 1 - ⌈-L * (σCone + ((x₂ : ℝ) - (x₁ : ℝ)))⌉).toNat : ℝ) =
          ((0 + 1 - ⌈-L * (σCone + ((x₂ : ℝ) - (x₁ : ℝ)))⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      linarith
    · rw [Int.toNat_of_nonpos hneg.le, Nat.cast_zero]; positivity
  have hreal : ((latticeRectBox L x₁ x₂ σCone).card : ℝ) ≤
      4 * L ^ 2 * (σCone + 1) * ((d ^ 2 : ℕ) : ℝ) := by
    rw [hcard]; push_cast
    have hmul := mul_le_mul hx_bound hy_bound (Nat.cast_nonneg _) (by positivity)
    have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hσd : σCone * (d : ℝ) ≤ σCone * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hdd hσ
    have hquad : (2 * L * (d : ℝ)) * (2 * L * (σCone + (d : ℝ))) ≤
        4 * L ^ 2 * (σCone + 1) * (d : ℝ) ^ 2 := by
      have hdiff : 4 * L ^ 2 * (σCone + 1) * (d : ℝ) ^ 2 -
          (2 * L * (d : ℝ)) * (2 * L * (σCone + (d : ℝ))) =
          4 * L ^ 2 * (σCone * (d : ℝ) ^ 2 - σCone * (d : ℝ)) := by ring
      have hpos : 0 ≤ 4 * L ^ 2 * (σCone * (d : ℝ) ^ 2 - σCone * (d : ℝ)) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L)) (sub_nonneg.mpr hσd)
      linarith
    exact hmul.trans (hquad.trans_eq (by ring))
  calc ((latticeRectBox L x₁ x₂ σCone).card : ℝ≥0∞)
    _ = ENNReal.ofReal ((latticeRectBox L x₁ x₂ σCone).card : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal (4 * L ^ 2 * (σCone + 1) * ((d ^ 2 : ℕ) : ℝ)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (4 * L ^ 2 * (σCone + 1)) * (((d ^ 2 : ℕ) : ℝ≥0∞)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

private lemma mem_foldr_union {α β : Type*} [DecidableEq α] (F : β → Finset α) :
    ∀ {ps : List β} {p : β}, p ∈ ps → ∀ {z : α}, z ∈ F p →
      z ∈ ps.foldr (fun b acc ↦ F b ∪ acc) ∅
  | [], _, hp, _, _ => by simp at hp
  | _ :: _, _, hp, _, hz => by
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hp with rfl | hq
    · exact Or.inl hz
    · exact Or.inr (mem_foldr_union F hq hz)

private lemma card_biUnion_list_le {α β : Type*} [DecidableEq α] (l : List β)
    (F : β → Finset α) :
    ((l.foldr (fun b acc ↦ F b ∪ acc) ∅).card : ℝ≥0∞) ≤
      (l.map fun b ↦ ((F b).card : ℝ≥0∞)).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have hcard : ((F b ∪ l.foldr (fun b acc ↦ F b ∪ acc) ∅).card : ℝ≥0∞) ≤
        ((F b).card : ℝ≥0∞) + ((l.foldr (fun b acc ↦ F b ∪ acc) ∅).card : ℝ≥0∞) := by
      exact_mod_cast Finset.card_union_le (F b) (l.foldr (fun b acc ↦ F b ∪ acc) ∅)
    exact hcard.trans (add_le_add le_rfl ih)

/-- Deterministic lattice-count bound for `redFreeLatticeFinset` when `1 ≤ L`. -/
theorem card_redFreeLatticeFinset_le_ennreal {Ω : Type*} (I : ℤ → Ω → Prop)
    {L R_strip σCone : ℝ} (hL : 1 ≤ L) (_hR : 0 ≤ R_strip) (hσ : 0 ≤ σCone) {ω : Ω}
    (hne : ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k ω) :
    ((redFreeLatticeFinset I L R_strip σCone ω).card : ℝ≥0∞) ≤
      ENNReal.ofReal (48 * L ^ 2 * (σCone + 1)) *
        ∑ j ∈ Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let N := ⌊R_strip⌋
  let l := (activeInIcc I N ω).sort (· ≤ ·)
  let hne_l := activeInIcc_sort_ne_nil hne
  let midFinset : Finset (ℤ × ℤ) :=
    (consecPairs l).foldr (fun p acc ↦ latticeRectBox L p.1 p.2 σCone ∪ acc) ∅
  have hsub : redFreeLatticeFinset I L R_strip σCone ω ⊆
      latticeRectBox L (-(N + 1)) (l.head hne_l) σCone ∪ midFinset ∪
        latticeRectBox L (l.getLast hne_l) (N + 1) σCone := fun z hz ↦ by
    have hz_reg := (mem_redFreeLatticeFinset_iff_mem_region.mp hz).2
    rcases mem_cover_rect_of_mem_redFreeRegion hne hz_reg with h1 | ⟨p, hp, h2⟩ | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (mem_latticeRectBox_of_mem_rectCover hL_pos h1))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_foldr_union (fun q : ℤ × ℤ ↦ latticeRectBox L q.1 q.2 σCone) hp
          (mem_latticeRectBox_of_mem_rectCover hL_pos h2)))
    · exact Finset.mem_union_right _ (mem_latticeRectBox_of_mem_rectCover hL_pos h3)
  have hcard_union : ((redFreeLatticeFinset I L R_strip σCone ω).card : ℝ≥0∞) ≤
      ((latticeRectBox L (-(N + 1)) (l.head hne_l) σCone).card : ℝ≥0∞) +
        ((consecPairs l).map fun p ↦ ((latticeRectBox L p.1 p.2 σCone).card : ℝ≥0∞)).sum +
        ((latticeRectBox L (l.getLast hne_l) (N + 1) σCone).card : ℝ≥0∞) := by
    have h1 : (redFreeLatticeFinset I L R_strip σCone ω).card ≤
        (latticeRectBox L (-(N + 1)) (l.head hne_l) σCone).card + midFinset.card +
          (latticeRectBox L (l.getLast hne_l) (N + 1) σCone).card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact (by exact_mod_cast h1 : ((redFreeLatticeFinset I L R_strip σCone ω).card : ℝ≥0∞) ≤
      _).trans (add_le_add (add_le_add le_rfl (card_biUnion_list_le (consecPairs l) _)) le_rfl)
  have h8 : ENNReal.ofReal (2 * (4 * L ^ 2 * (σCone + 1))) ≤
      ENNReal.ofReal (48 * L ^ 2 * (σCone + 1)) :=
    ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg L])
  exact (hcard_union.trans (sum_measureRect_le_ennreal I (by positivity) hne
    (fun x₁ x₂ ↦ ((latticeRectBox L x₁ x₂ σCone).card : ℝ≥0∞))
    fun hx ↦ card_latticeRectBox_le hL hx hσ)).trans (mul_le_mul_of_nonneg_right h8 bot_le)

end DeterministicRectangleCover

section ProbabilisticRedFreeArea

private lemma lintegral_finset_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_rightGap_le_M_gap_of_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {I : ℤ → Ω → Prop} (hI : ∀ j : ℤ, MeasurableSet {ω | I j ω})
    (k : ℤ) (htail : ∀ z : ℕ, μ.real {ω | ∀ m : ℕ, m < z → ¬ I (k + (m : ℤ)) ω} ≤
      (2 : ℝ) ^ (-Real.sqrt (z : ℝ))) :
    ∫⁻ ω, ((rightGap I k ω : ℕ∞) : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal M_gap := by
  rw [lintegral_rightGap_eq_tsum μ hI k, ← tsum_ofReal_two_pow_neg_sqrt_eq]
  refine tsum_le_tsum fun z ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using htail (z + 1))

private lemma two_pow_neg_sqrt_lt {ε R : ℝ} (hε : 0 < ε)
    (hR : (max 1 (-Real.log (ε / 2) / Real.log 2 + 1)) ^ 2 ≤ R) :
    (2 : ℝ) ^ (-Real.sqrt ((⌊R⌋₊ + 1 : ℕ) : ℝ)) < ε / 2 := by
  let T := max 1 (-Real.log (ε / 2) / Real.log 2 + 1)
  have hT_nonneg : 0 ≤ T := le_trans zero_le_one (le_max_left _ _)
  have hfl : R < ((⌊R⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one R
  have hsqrt : T < Real.sqrt ((⌊R⌋₊ + 1 : ℕ) : ℝ) := by
    simpa [Real.sqrt_sq hT_nonneg] using Real.sqrt_lt_sqrt (sq_nonneg T) (lt_of_le_of_lt hR hfl)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT_log : -Real.log (ε / 2) / Real.log 2 + 1 ≤ T := le_max_right _ _
  have hexp_lt : Real.log 2 * (-Real.sqrt ((⌊R⌋₊ + 1 : ℕ) : ℝ)) < Real.log (ε / 2) := by
    have h2 := mul_lt_mul_of_pos_left (by linarith : -Real.log (ε / 2) / Real.log 2 <
      Real.sqrt ((⌊R⌋₊ + 1 : ℕ) : ℝ)) hlog2
    rw [mul_div_cancel₀ _ hlog2.ne'] at h2; linarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (Real.exp_lt_exp.mpr hexp_lt).trans_eq (Real.exp_log (half_pos hε))

private lemma prob_not_exist_or_ge_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {I : ℤ → Ω → Prop} (hI : ∀ k : ℤ, MeasurableSet {ω | I k ω})
    {X : Ω → ℝ≥0∞} {R_strip W A ε : ℝ} (hR1 : 1 ≤ R_strip) (hW : 0 < W) (hA : 0 < A)
    (hX_le : ∀ ω, (∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k ω) →
      X ω ≤ ENNReal.ofReal A *
        ∑ j ∈ Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1))
    (hgap_exp : ∀ j : ℤ, ∫⁻ ω, ((rightGap I j ω : ℕ∞) : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal M_gap)
    (hgap_tail : μ.real {ω | ∀ j : ℕ, j < ⌊R_strip⌋₊ + 1 → ¬ I (0 + (j : ℤ)) ω} ≤
      (2 : ℝ) ^ (-Real.sqrt ((⌊R_strip⌋₊ + 1 : ℕ) : ℝ)))
    (htail_lt : (2 : ℝ) ^ (-Real.sqrt ((⌊R_strip⌋₊ + 1 : ℕ) : ℝ)) < ε / 2)
    (hmarkov_lt : A * (3 * R_strip * (M_gap + 1)) / W < ε / 2) :
    μ.real {ω | (¬ ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k ω) ∨ ENNReal.ofReal W ≤ X ω} < ε := by
  let E₁ : Set Ω := {ω | ¬ ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k ω}
  let E₂ : Set Ω := {ω | (∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k ω) ∧ ENNReal.ofReal W ≤ X ω}
  have hsub_union : {ω | (¬ ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k ω) ∨ ENNReal.ofReal W ≤ X ω} ⊆
      E₁ ∪ E₂ := fun ω hω ↦ by
    by_cases hex : ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k ω
    · exact Or.inr ⟨hex, hω.resolve_left (not_not.mpr hex)⟩
    · exact Or.inl hex
  have hE₁_sub : E₁ ⊆ {ω | ∀ j : ℕ, j < ⌊R_strip⌋₊ + 1 → ¬ I (0 + (j : ℤ)) ω} :=
    fun ω hω j hj hIj ↦ hω ⟨0 + j, by
      have hj_le : (j : ℝ) ≤ (⌊R_strip⌋₊ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hj
      rw [zero_add, abs_of_nonneg (Nat.cast_nonneg j)]
      exact hj_le.trans (Nat.floor_le (by linarith)), hIj⟩
  have hE₁_lt : μ.real E₁ < ε / 2 :=
    ((measureReal_mono hE₁_sub (measure_ne_top μ _)).trans hgap_tail).trans_lt htail_lt
  let S : Ω → ℝ≥0∞ := fun ω ↦
    ∑ j ∈ Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1)
  have hS_meas : Measurable S := Finset.measurable_sum _ fun j _ ↦
    (measurable_from_top.comp (measurable_rightGap hI j)).add measurable_const
  have hE₂_sub : E₂ ⊆ {ω | ENNReal.ofReal (W / A) ≤ S ω} := fun ω ⟨hex, hWX⟩ ↦ by
    rw [ENNReal.ofReal_div_of_pos hA]
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top).mpr
      ((hWX.trans (hX_le ω hex)).trans_eq (mul_comm _ _))
  have hint_S : ∫⁻ ω, S ω ∂μ ≤ ENNReal.ofReal (3 * R_strip * (M_gap + 1)) := by
    have hterm : ∀ j ∈ Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋,
        ∫⁻ ω, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1) ∂μ ≤ ENNReal.ofReal (M_gap + 1) := by
      intro j _
      rw [MeasureTheory.lintegral_add_right _ measurable_const, lintegral_const,
        measure_univ, mul_one, ← ENNReal.ofReal_one]
      refine (add_le_add (hgap_exp j) le_rfl).trans_eq ?_
      rw [← ENNReal.ofReal_add M_gap_pos.le zero_le_one]
    rw [show ∫⁻ ω, S ω ∂μ = ∑ j ∈ Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋,
        ∫⁻ ω, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1) ∂μ from
      lintegral_finset_sum_eq μ _ _ fun j _ ↦
        (measurable_from_top.comp (measurable_rightGap hI j)).add measurable_const]
    have hcard_le : ((Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋).card : ℝ) ≤ 3 * R_strip := by
      have h0 : 0 ≤ ⌊R_strip⌋ := Int.floor_nonneg.mpr (by linarith)
      rw [Int.card_Icc]
      have htoNat : ((⌊R_strip⌋ + 1 - -⌊R_strip⌋).toNat : ℝ) =
          ((⌊R_strip⌋ + 1 - -⌊R_strip⌋ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [htoNat]; push_cast; linarith [Int.floor_le R_strip]
    calc ∑ j ∈ Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋,
            ∫⁻ ω, (((rightGap I j ω : ℕ∞) : ℝ≥0∞) + 1) ∂μ
      _ ≤ ((Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋).card : ℝ≥0∞) * ENNReal.ofReal (M_gap + 1) := by
          simpa using Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (((Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋).card : ℝ) * (M_gap + 1)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (3 * R_strip * (M_gap + 1)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard_le (by linarith [M_gap_pos]))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hS_meas.aemeasurable (ENNReal.ofReal (W / A))
  have hc_pos : ENNReal.ofReal (W / A) ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hW hA)).ne'
  have hμ_ge : μ {ω | ENNReal.ofReal (W / A) ≤ S ω} ≤
      ENNReal.ofReal (A * (3 * R_strip * (M_gap + 1)) / W) := by
    have hdiv : μ {ω | ENNReal.ofReal (W / A) ≤ S ω} ≤
        ENNReal.ofReal (3 * R_strip * (M_gap + 1)) / ENNReal.ofReal (W / A) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hc_pos) (Or.inl ENNReal.ofReal_ne_top)).mpr
        (by rw [mul_comm]; exact hmarkov.trans hint_S)
    refine hdiv.trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (div_pos hW hA)]; congr 1; field_simp [hA.ne', hW.ne']
  have hE₂_lt : μ.real E₂ < ε / 2 := by
    have h1 := measureReal_mono hE₂_sub (measure_ne_top μ _)
    have h2 : μ.real {ω | ENNReal.ofReal (W / A) ≤ S ω} ≤
        A * (3 * R_strip * (M_gap + 1)) / W := by
      have hM : 0 ≤ M_gap := M_gap_pos.le
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hμ_ge
    exact (h1.trans h2).trans_lt hmarkov_lt
  exact ((measureReal_mono hsub_union (measure_ne_top μ _)).trans
    (measureReal_union_le E₁ E₂)).trans_lt (by linarith)

private lemma red_free_area_rho_one_branch {α αBar r B C w ε : ℝ} {m : ℕ}
    (hα : 0 < α) (hm : 2 / α < (m : ℝ)) (hr : 0 < r) (hB : 0 < B)
    (hC : 0 < C) (hw : 0 < w) (hε : 0 < ε)
    (htail : ∀ p, 0 < p → B * p ≤ 1 → ∀ (BpU : unitInterval), (BpU : ℝ) = B * p →
      ∀ (k₀ : ℤ) (z : ℕ), (bernoulliHomMeasure (ℤ × ℤ) BpU).real
        {β | ∀ j : ℕ, j < z → ¬ blockingBoolInd (p ^ (-1 / 2 : ℝ)) α αBar m 1 (k₀ + j) β} ≤
        (2 : ℝ) ^ (-Real.sqrt (z : ℝ)))
    (hCw : 18 * (sigmaConst α m + blockingG α m 1 / α + 1) * (M_gap + 1) * C / (r * w) < ε / 2) :
    ∃ p₀ > 0, ∀ p, 0 < p → p ≤ p₀ →
      B * p ≤ 1 ∧ ∀ (BpU : unitInterval), (BpU : ℝ) = B * p →
        (bernoulliHomMeasure (ℤ × ℤ) BpU).real
          {ω | ENNReal.ofReal (w / Real.sqrt p) ≤
            volume (redFreeRegion (blockingBoolInd (p ^ (-1 / 2 : ℝ)) α αBar m 1)
              (3 * C / (r * Real.sqrt p)) (sigmaConst α m + blockingG α m 1 / α) ω)} < ε := by
  let T_req := (max 1 (-Real.log (ε / 2) / Real.log 2 + 1)) ^ 2
  have hT_req : 0 < T_req := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let p₁ := (3 * C / (r * T_req)) ^ 2
  have hp₁ : 0 < p₁ := sq_pos_of_pos (div_pos (by linarith) (mul_pos hr hT_req))
  refine ⟨min (1 / B) p₁, lt_min (one_div_pos.mpr hB) hp₁, fun p hp hp_le ↦ ?_⟩
  have hBp1 : B * p ≤ 1 := (le_div_iff₀' hB).mp (le_trans hp_le (min_le_left _ _))
  refine ⟨hBp1, fun BpU hBpU ↦ ?_⟩
  have hsq : Real.sqrt p ≤ 3 * C / (r * T_req) := by
    simpa [p₁, Real.sqrt_sq (div_pos (by linarith : 0 < 3 * C) (mul_pos hr hT_req)).le] using
      Real.sqrt_le_sqrt (le_trans hp_le (min_le_right _ _))
  have hp_R : T_req ≤ 3 * C / (r * Real.sqrt p) :=
    (le_div_iff₀ (mul_pos hr (Real.sqrt_pos.mpr hp))).mpr
      (by linarith [(le_div_iff₀ (mul_pos hr hT_req)).mp hsq])
  let L := p ^ (-1 / 2 : ℝ)
  let R_strip := 3 * C / (r * Real.sqrt p)
  let σCone := sigmaConst α m + blockingG α m 1 / α
  let I := blockingBoolInd L α αBar m 1
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  have hσ_pos : 0 < σCone := add_pos (sigmaConst_pos hm2 hα) (div_pos (blockingG_pos hm2 1) hα)
  have hI_meas : ∀ k : ℤ, MeasurableSet {ω | I k ω} := fun k ↦ by
    simpa [I, blockingBoolInd_def] using measurableSet_isSuccessfulBlockingBool L α αBar m 1 _
  have hR1 : 1 ≤ R_strip := le_trans (one_le_pow₀ (le_max_left 1 _)) hp_R
  have hprob := prob_not_exist_or_ge_lt (bernoulliHomMeasure (ℤ × ℤ) BpU) hI_meas
    (R_strip := R_strip) (W := w / Real.sqrt p) (A := 2 * (σCone + 1)) (ε := ε)
    hR1 (div_pos hw (Real.sqrt_pos.mpr hp)) (by linarith)
    (fun _ hex ↦ volume_redFreeRegion_le_ennreal I (by linarith) hσ_pos.le hex)
    (fun j ↦ lintegral_rightGap_le_M_gap_of_tail _ hI_meas j (htail p hp hBp1 BpU hBpU j))
    (htail p hp hBp1 BpU hBpU 0 _)
    (two_pow_neg_sqrt_lt hε hp_R)
    (by
      have hsq_p : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
      have heq : 2 * (σCone + 1) * (3 * R_strip * (M_gap + 1)) / (w / Real.sqrt p) =
          18 * (σCone + 1) * (M_gap + 1) * C / (r * w) := by
        dsimp only [R_strip]; field_simp [hr.ne', hsq_p.ne', hw.ne']; ring
      rwa [heq])
  exact (measureReal_mono (fun _ hω ↦ Or.inr hω) (measure_ne_top _ _)).trans_lt hprob

/-- Probabilistic red-free area bound (`main.tex` `\label{lem:red-free area}`, lines 955-965)
for `ρ = 1`, proving both `(∀ C > 0, ∃ w > 0, ...)` and `(∀ w > 0, ∃ C > 0, ...)` branches. -/
theorem red_free_area_rho_one {α αBar r : ℝ} {m : ℕ} (hα : 0 < α) (hαBar : α < αBar)
    (hm : 2 / α < (m : ℝ)) (hr : 0 < r) :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∀ ε > 0,
      (∀ C > 0, ∃ w > 0, ∃ p₀ > 0, ∀ p, 0 < p → p ≤ p₀ →
        B * p ≤ 1 ∧ ∀ (BpU : unitInterval), (BpU : ℝ) = B * p →
          (bernoulliHomMeasure (ℤ × ℤ) BpU).real
            {ω | ENNReal.ofReal (w / Real.sqrt p) ≤
              volume (redFreeRegion (blockingBoolInd (p ^ (-1 / 2 : ℝ)) α αBar m 1)
                (3 * C / (r * Real.sqrt p))
                (sigmaConst α m + blockingG α m 1 / α) ω)} < ε) ∧
      (∀ w > 0, ∃ C > 0, ∃ p₀ > 0, ∀ p, 0 < p → p ≤ p₀ →
        B * p ≤ 1 ∧ ∀ (BpU : unitInterval), (BpU : ℝ) = B * p →
          (bernoulliHomMeasure (ℤ × ℤ) BpU).real
            {ω | ENNReal.ofReal (w / Real.sqrt p) ≤
              volume (redFreeRegion (blockingBoolInd (p ^ (-1 / 2 : ℝ)) α αBar m 1)
                (3 * C / (r * Real.sqrt p))
                (sigmaConst α m + blockingG α m 1 / α) ω)} < ε) := by
  obtain ⟨B₀, hB₀, htail⟩ := finite_gaps_rho_one_tail hα hαBar hm
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  let σCone := sigmaConst α m + blockingG α m 1 / α
  have hσ_pos : 0 < σCone := add_pos (sigmaConst_pos hm2 hα) (div_pos (blockingG_pos hm2 1) hα)
  let D₁ := 18 * (σCone + 1) * (M_gap + 1) / r
  have hD₁ : 0 < D₁ := div_pos (mul_pos (mul_pos (by norm_num) (by linarith))
    (by linarith [M_gap_pos])) hr
  refine ⟨B₀, hB₀, fun B hB ε hε ↦ ⟨fun C hC ↦ ?_, fun w hw ↦ ?_⟩⟩
  · let w := 4 * D₁ * C / ε
    have hw : 0 < w := div_pos (mul_pos (mul_pos (by norm_num) hD₁) hC) hε
    have hCw : 18 * (σCone + 1) * (M_gap + 1) * C / (r * w) < ε / 2 := by
      have heq : 18 * (σCone + 1) * (M_gap + 1) * C / (r * w) = ε / 4 := by
        dsimp only [w, D₁]
        field_simp [hr.ne', hε.ne', hC.ne', (by linarith : σCone + 1 ≠ 0),
          (by linarith [M_gap_pos] : M_gap + 1 ≠ 0)]
      linarith
    exact ⟨w, hw, red_free_area_rho_one_branch hα hm hr (lt_of_lt_of_le hB₀ hB) hC hw hε
      (fun p hp _ BpU hBpU ↦ htail B hB p hp BpU hBpU) hCw⟩
  · let C := ε * w / (4 * D₁)
    have hC : 0 < C := div_pos (mul_pos hε hw) (mul_pos (by norm_num) hD₁)
    have hCw : 18 * (σCone + 1) * (M_gap + 1) * C / (r * w) < ε / 2 := by
      have heq : 18 * (σCone + 1) * (M_gap + 1) * C / (r * w) = ε / 4 := by
        dsimp only [C, D₁]
        field_simp [hr.ne', hε.ne', hw.ne', (by linarith : σCone + 1 ≠ 0),
          (by linarith [M_gap_pos] : M_gap + 1 ≠ 0)]
      linarith
    exact ⟨C, hC, red_free_area_rho_one_branch hα hm hr (lt_of_lt_of_le hB₀ hB) hC hw hε
      (fun p hp _ BpU hBpU ↦ htail B hB p hp BpU hBpU) hCw⟩

private lemma red_free_lattice_count_rho_branch {ρ m : ℕ} (hρ : 1 ≤ ρ)
    {α αBar r B σCone C w ε : ℝ}
    (hr : 0 < r) (hσ : 0 ≤ σCone) (hC : 0 < C) (hw : 0 < w) (hε : 0 < ε)
    {p₀_tail : ℝ} (hp₀_tail : 0 < p₀_tail)
    (htail : ∀ p, 0 < p → p ≤ p₀_tail → B * p ≤ 1 ∧ ∀ (BpU : unitInterval), (BpU : ℝ) = B * p →
      ∀ ℓ_max : ℕ,
        p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m ℓ_max ≤ compLambda α m * (C / p) →
        ∀ (k₀ : ℤ) (z : ℕ), (bernoulliHomMeasure (ℤ × ℤ) BpU).real
          {β | ∀ j : ℕ, j < z → ¬ blockingUpToBoolInd (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)))
            α αBar m ρ ℓ_max (k₀ + j) β} ≤ (2 : ℝ) ^ (-Real.sqrt (z : ℝ)))
    (hCw : 432 * (σCone + 1) * (M_gap + 1) * (ρ : ℝ) * C / (r * w) < ε / 2) :
    ∃ p₀ > 0, ∀ p, 0 < p → p ≤ p₀ →
      B * p ≤ 1 ∧ ∀ (BpU : unitInterval), (BpU : ℝ) = B * p →
        ∀ ℓ_max : ℕ,
          p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m ℓ_max ≤ compLambda α m * (C / p) →
          let L := p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))
          let R_strip := 3 * C * (ρ : ℝ) / (r * p ^ (1 / ((ρ : ℝ) + 1)))
          (bernoulliHomMeasure (ℤ × ℤ) BpU).real
            {ω | (¬ ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧
                blockingUpToBoolInd L α αBar m ρ ℓ_max k ω) ∨
              w / p ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)) ≤
                ((redFreeLatticeFinset (blockingUpToBoolInd L α αBar m ρ ℓ_max)
                  L R_strip σCone ω).card : ℝ)} < ε := by
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  have hρp1 : (0 : ℝ) < (ρ : ℝ) + 1 := by linarith
  let T_req := (max 1 (-Real.log (ε / 2) / Real.log 2 + 1)) ^ 2
  have hT_req : 0 < T_req := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let p₁ := (3 * C * (ρ : ℝ) / (r * T_req)) ^ ((ρ : ℝ) + 1)
  have hp₁ : 0 < p₁ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min p₀_tail (min 1 p₁), lt_min hp₀_tail (lt_min one_pos hp₁), fun p hp hp_le ↦ ?_⟩
  obtain ⟨hBp1, htail_p⟩ := htail p hp (le_trans hp_le (min_le_left _ _))
  have hp1 : p ≤ 1 := le_trans hp_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hp_p₁ : p ≤ p₁ := le_trans hp_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hp_R : T_req ≤ 3 * C * (ρ : ℝ) / (r * p ^ (1 / ((ρ : ℝ) + 1))) := by
    have hr1 := Real.rpow_le_rpow hp.le hp_p₁ (one_div_pos.mpr hρp1).le
    dsimp only [p₁] at hr1
    rw [← Real.rpow_mul (by positivity : 0 ≤ 3 * C * (ρ : ℝ) / (r * T_req)),
      mul_one_div_cancel hρp1.ne', Real.rpow_one] at hr1
    exact (le_div_iff₀ (mul_pos hr (Real.rpow_pos_of_pos hp _))).mpr
      (by linarith [(le_div_iff₀ (mul_pos hr hT_req)).mp hr1])
  refine ⟨hBp1, fun BpU hBpU ℓ_max hℓmax ↦ ?_⟩
  intro L R_strip
  let I := blockingUpToBoolInd L α αBar m ρ ℓ_max
  have hI_meas : ∀ k : ℤ, MeasurableSet {ω | I k ω} := fun k ↦ by
    simpa [I, blockingUpToBoolInd_def] using
      measurableSet_isSuccessfulBlockingUpToBool L α αBar m ρ ℓ_max _
  have hL_ge : 1 ≤ L := by
    simpa [L] using Real.rpow_le_rpow_of_nonpos hp hp1
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ_pos.le) (by linarith))
  have hR1 : 1 ≤ R_strip := le_trans (one_le_pow₀ (le_max_left 1 _)) hp_R
  let W := w / p ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1))
  have hW : 0 < W := div_pos hw (Real.rpow_pos_of_pos hp _)
  have hpow_id : L ^ 2 / p ^ (1 / ((ρ : ℝ) + 1)) * p ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)) = 1 := by
    have hL2 : L ^ 2 = p ^ (2 * (-(ρ : ℝ) / ((ρ : ℝ) + 1))) := by
      dsimp only [L]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, Nat.cast_ofNat, mul_comm _ 2]
    rw [hL2, div_eq_mul_inv, ← Real.rpow_neg hp.le, mul_assoc, ← Real.rpow_add hp,
      ← Real.rpow_add hp, show 2 * (-(ρ : ℝ) / ((ρ : ℝ) + 1)) +
        (-(1 / ((ρ : ℝ) + 1)) + (1 + (ρ : ℝ) / ((ρ : ℝ) + 1))) = 0 from by
          field_simp [hρp1.ne']; ring, Real.rpow_zero]
  have hmarkov : 48 * L ^ 2 * (σCone + 1) * (3 * R_strip * (M_gap + 1)) / W < ε / 2 := by
    have heq : 48 * L ^ 2 * (σCone + 1) * (3 * R_strip * (M_gap + 1)) / W =
        432 * (σCone + 1) * (M_gap + 1) * (ρ : ℝ) * C / (r * w) := by
      dsimp only [R_strip, W]
      calc 48 * L ^ 2 * (σCone + 1) *
            (3 * (3 * C * (ρ : ℝ) / (r * p ^ (1 / ((ρ : ℝ) + 1)))) * (M_gap + 1)) /
            (w / p ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)))
        _ = (432 * (σCone + 1) * (M_gap + 1) * (ρ : ℝ) * C / (r * w)) *
              (L ^ 2 / p ^ (1 / ((ρ : ℝ) + 1)) * p ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1))) := by
            field_simp [hr.ne', hw.ne', (Real.rpow_pos_of_pos hp _).ne']; ring
        _ = _ := by rw [hpow_id, mul_one]
    rwa [heq]
  have hprob := prob_not_exist_or_ge_lt (bernoulliHomMeasure (ℤ × ℤ) BpU) hI_meas
    (R_strip := R_strip) (W := W) (A := 48 * L ^ 2 * (σCone + 1)) (ε := ε)
    hR1 hW (by positivity)
    (fun _ hex ↦ card_redFreeLatticeFinset_le_ennreal I hL_ge (by linarith) hσ hex)
    (fun j ↦ lintegral_rightGap_le_M_gap_of_tail _ hI_meas j (htail_p BpU hBpU ℓ_max hℓmax j))
    (htail_p BpU hBpU ℓ_max hℓmax 0 _)
    (two_pow_neg_sqrt_lt hε hp_R) hmarkov
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans_lt hprob
  rcases hω with hnot | hle
  · exact Or.inl hnot
  · refine Or.inr ?_
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hle

/-- Probabilistic red-free lattice-count bound for general `1 ≤ ρ` (`main.tex` lines 1052-1077),
proving both `(∀ C > 0, ∃ w > 0, ...)` and `(∀ w > 0, ∃ C > 0, ...)` branches uniformly across
all `ℓ_max` satisfying `L * blockingG α m ℓ_max ≤ compLambda α m * (C / p)`. -/
theorem red_free_lattice_count_rho {ρ m : ℕ} (hρ : 1 ≤ ρ) {α αBar r σCone : ℝ}
    (hα : 0 < α) (hαBar : α < αBar) (hm : 2 / α < (m : ℝ)) (hr : 0 < r) (hσ : 0 ≤ σCone) :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∀ ε > 0,
      (∀ C > 0, ∃ w > 0, ∃ p₀ > 0, ∀ p, 0 < p → p ≤ p₀ →
        B * p ≤ 1 ∧ ∀ (BpU : unitInterval), (BpU : ℝ) = B * p →
          ∀ ℓ_max : ℕ,
            p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m ℓ_max ≤ compLambda α m * (C / p) →
              let L := p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))
              let R_strip := 3 * C * (ρ : ℝ) / (r * p ^ (1 / ((ρ : ℝ) + 1)))
              (bernoulliHomMeasure (ℤ × ℤ) BpU).real
                {ω | (¬ ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧
                    blockingUpToBoolInd L α αBar m ρ ℓ_max k ω) ∨
                  w / p ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)) ≤
                    ((redFreeLatticeFinset (blockingUpToBoolInd L α αBar m ρ ℓ_max)
                      L R_strip σCone ω).card : ℝ)} < ε) ∧
      (∀ w > 0, ∃ C > 0, ∃ p₀ > 0, ∀ p, 0 < p → p ≤ p₀ →
        B * p ≤ 1 ∧ ∀ (BpU : unitInterval), (BpU : ℝ) = B * p →
          ∀ ℓ_max : ℕ,
            p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m ℓ_max ≤ compLambda α m * (C / p) →
              let L := p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))
              let R_strip := 3 * C * (ρ : ℝ) / (r * p ^ (1 / ((ρ : ℝ) + 1)))
              (bernoulliHomMeasure (ℤ × ℤ) BpU).real
                {ω | (¬ ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧
                    blockingUpToBoolInd L α αBar m ρ ℓ_max k ω) ∨
                  w / p ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)) ≤
                    ((redFreeLatticeFinset (blockingUpToBoolInd L α αBar m ρ ℓ_max)
                      L R_strip σCone ω).card : ℝ)} < ε) := by
  obtain ⟨B₀, hB₀, htail⟩ := finite_gaps_truncated_tail hρ hα hαBar hm
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  let D_ρ := 432 * (σCone + 1) * (M_gap + 1) * (ρ : ℝ) / r
  have hD_ρ : 0 < D_ρ := by have := M_gap_pos; positivity
  refine ⟨B₀, hB₀, fun B hB ε hε ↦ ⟨fun C hC ↦ ?_, fun w hw ↦ ?_⟩⟩
  · let w := 4 * D_ρ * C / ε
    have hw : 0 < w := div_pos (mul_pos (mul_pos (by norm_num) hD_ρ) hC) hε
    obtain ⟨p₀_tail, hp₀_tail, hp_tail⟩ := htail B hB C hC
    have hCw : 432 * (σCone + 1) * (M_gap + 1) * (ρ : ℝ) * C / (r * w) < ε / 2 := by
      have heq : 432 * (σCone + 1) * (M_gap + 1) * (ρ : ℝ) * C / (r * w) = ε / 4 := by
        dsimp only [w, D_ρ]
        field_simp [hr.ne', hε.ne', hC.ne', hρ_pos.ne', (by linarith : σCone + 1 ≠ 0),
          (by linarith [M_gap_pos] : M_gap + 1 ≠ 0)]
      linarith
    exact ⟨w, hw, red_free_lattice_count_rho_branch hρ hr hσ hC hw hε hp₀_tail hp_tail hCw⟩
  · let C := ε * w / (4 * D_ρ)
    have hC : 0 < C := div_pos (mul_pos hε hw) (mul_pos (by norm_num) hD_ρ)
    obtain ⟨p₀_tail, hp₀_tail, hp_tail⟩ := htail B hB C hC
    have hCw : 432 * (σCone + 1) * (M_gap + 1) * (ρ : ℝ) * C / (r * w) < ε / 2 := by
      have heq : 432 * (σCone + 1) * (M_gap + 1) * (ρ : ℝ) * C / (r * w) = ε / 4 := by
        dsimp only [C, D_ρ]
        field_simp [hr.ne', hε.ne', hw.ne', hρ_pos.ne', (by linarith : σCone + 1 ≠ 0),
          (by linarith [M_gap_pos] : M_gap + 1 ≠ 0)]
      linarith
    exact ⟨C, hC, red_free_lattice_count_rho_branch hρ hr hσ hC hw hε hp₀_tail hp_tail hCw⟩

end ProbabilisticRedFreeArea

section ErratumDisproof

/-- Disproof of the `main.tex` line 973 typo
`\mathrm{Area}(F) \le 2D \sum_{|k| \le 3C/(r\sqrt{p})} Z_k`:
on the all-`true` configuration `ω`, every site is blocking so every `rightGap I k ω = 0` and
the sum vanishes, whereas `redFreeRegion` has positive finite volume (`≥ 2 * R_strip * σCone`). -/
theorem erratum_redFree_area_formula_false {R_strip σCone D : ℝ}
    (hR : 0 < R_strip) (hσ : 0 < σCone) (_hD : 0 < D) :
    let I := blockingBoolInd 1 1 2 3 1
    let ω : ℤ × ℤ → Bool := fun _ ↦ true
    volume (redFreeRegion I R_strip σCone ω) ≠ ⊤ ∧
      ENNReal.ofReal (2 * D *
        ∑ k ∈ Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋, (rightGap I k ω).toNat) <
        volume (redFreeRegion I R_strip σCone ω) := by
  intro I ω
  have hm2 : (2 : ℝ) < 1 * 3 := by norm_num
  have hlam := zero_lt_one.trans (one_lt_compLambda zero_lt_one (by norm_num : 2 / 1 < (3 : ℝ)))
  have hI_all : ∀ k : ℤ, I k ω := by
    intro k
    dsimp only [I]
    rw [blockingBoolInd_iff, isSuccessfulBlockingBool_def]
    intro ℓ
    rw [isSuccessfulLayerBool_def]
    intro i _
    rw [isSuccessfulBoxBool_one_iff]
    exact ⟨(rescale 1 k + actXLo 1 1 3 ℓ i, -rescale 1 (sigmaConst 1 3) + boxYLo 1 1 3 ℓ i),
      mem_activationBox_iff.mpr ⟨le_rfl,
        Int.add_le_add_left (actXLo_le_actXHi zero_lt_one one_lt_two hm2 ℓ i) _, le_rfl,
        Int.add_le_add_left (boxYLo_le_boxYHi zero_lt_one hlam ℓ i) _⟩, rfl⟩
  have hsub_upper : redFreeRegion I R_strip σCone ω ⊆
      Set.Icc (-R_strip) R_strip ×ˢ Set.Icc (-(σCone + R_strip)) 0 := by
    intro z hz
    obtain ⟨hx1, hx2, hy2, hcone⟩ := mem_redFreeRegion_iff.mp hz
    have h0 := hcone 0 (by simpa using hR.le) (hI_all 0)
    have habs : |z.1 - (0 : ℤ)| ≤ R_strip := by
      rw [Int.cast_zero, sub_zero]; exact abs_le.mpr ⟨hx1, hx2⟩
    exact ⟨⟨hx1, hx2⟩, ⟨by linarith, hy2⟩⟩
  have hne_top : volume (redFreeRegion I R_strip σCone ω) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub_upper)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hsub_lower : Set.Icc (-R_strip) R_strip ×ˢ Set.Ioo (-σCone) 0 ⊆
      redFreeRegion I R_strip σCone ω := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy1, hy2⟩
    exact mem_redFreeRegion_iff.mpr ⟨hx1, hx2, hy2.le, fun k _ _ ↦ by linarith [abs_nonneg (x - k)]⟩
  have hvol_pos : ENNReal.ofReal (2 * R_strip * σCone) ≤
      volume (redFreeRegion I R_strip σCone ω) := by
    refine le_trans ?_ (measure_mono hsub_lower)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith)]
    ring_nf; rfl
  have hsum_zero : ∑ k ∈ Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋, (rightGap I k ω).toNat = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [(rightGap_eq_zero_iff I k ω).mpr (hI_all k)]; rfl
  refine ⟨hne_top, ?_⟩
  rw [hsum_zero, Nat.cast_zero, mul_zero, ENNReal.ofReal_zero]
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos zero_lt_two hR) hσ)) hvol_pos

end ErratumDisproof

end Papers.arxiv_2405_14723
