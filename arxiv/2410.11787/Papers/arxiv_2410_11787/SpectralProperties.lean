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
public import Papers.arxiv_2410_11787.UnitarySpectrum

/-!
# Simple Unitary Spectrum and Binary Half-Identity Weak Limits

Proves that every cutting-and-stacking rank-one automorphism `p.equiv` has simple unitary
Koopman spectrum on `Lp ℂ 2 phaseVol`, and establishes weak operator convergence of
`koopmanL2CLM p.equiv p.measurePreserving ^ p.height (j k)` to `(1 / 2 : ℂ) • id` whenever `p`
admits binary half-identity stages (`HasBinaryHalfStages`).

## Main declarations

- `Papers.«arxiv-2410.11787».RankOneParams.hasSimpleUnitarySpectrum_koopmanOp`: every
  cutting-and-stacking rank-one automorphism has simple unitary Koopman spectrum on
  `Lp ℂ 2 phaseVol`.
- `Papers.«arxiv-2410.11787».RankOneParams.HasBinaryHalfStages`,
  `Papers.«arxiv-2410.11787».RankOneParams.hasBinaryHalfStages_def`,
  `Papers.«arxiv-2410.11787».RankOneParams.hasBinaryHalfStages_iff`,
  `Papers.«arxiv-2410.11787».RankOneParams.tendsto_inner_koopmanOp_half`: binary half-identity
  stages and weak operator convergence to `(1 / 2) • I`.

## Source correspondence

Corresponds to Section 2 (`\bf Rank-one constructions. \rm` and `\bf Parameters of \s. \rm`) of
`arXiv:2410.11787`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2410_11787

/-! ### 1. Simple Unitary Spectrum of Rank-One Automorphisms -/

namespace RankOneParams

variable (p : RankOneParams)

private lemma indicatorConstLp_comp_equiv (j : ℕ) {k : ℕ} (hk : k + 1 < p.height j) :
    koopmanL2CLM p.equiv p.measurePreserving
        (indicatorConstLp 2 (p.measurableSet_floorSetIoi j (k + 1))
          (p.volume_floorSetIoi_ne_top j (k + 1)) (1 : ℂ)) =
      indicatorConstLp 2 (p.measurableSet_floorSetIoi j k)
        (p.volume_floorSetIoi_ne_top j k) (1 : ℂ) := by
  ext1
  have hpre : (p.equiv : PhaseSpace → PhaseSpace) ⁻¹' p.floorSetIoi j (k + 1) =
      p.floorSetIoi j k := by
    simpa using p.preimage_iterate_floorSetIoi j (i := k) (k := 1) hk
  filter_upwards [coeFn_koopmanL2 p.equiv p.measurePreserving
      (indicatorConstLp 2 (p.measurableSet_floorSetIoi j (k + 1))
        (p.volume_floorSetIoi_ne_top j (k + 1)) (1 : ℂ)),
    p.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := p.measurableSet_floorSetIoi j (k + 1))
        (hμs := p.volume_floorSetIoi_ne_top j (k + 1)) (c := (1 : ℂ))),
    indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := p.measurableSet_floorSetIoi j k)
      (hμs := p.volume_floorSetIoi_ne_top j k) (c := (1 : ℂ))] with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx2
  rw [koopmanL2CLM_apply, hx1, Function.comp_apply, hx2, hx3]
  have hmem : p.equiv x ∈ p.floorSetIoi j (k + 1) ↔ x ∈ p.floorSetIoi j k := by
    rw [← Set.mem_preimage, hpre]
  by_cases hx : x ∈ p.floorSetIoi j k
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h ↦ hx (hmem.mp h)]

private lemma pow_indicator_floorSetIoi (j i : ℕ) (hi : i < p.height j) :
    (koopmanL2CLM p.equiv p.measurePreserving ^ i)
        (indicatorConstLp 2 (p.measurableSet_floorSetIoi j i)
          (p.volume_floorSetIoi_ne_top j i) (1 : ℂ)) =
      indicatorConstLp 2 (p.measurableSet_floorSetIoi j 0)
        (p.volume_floorSetIoi_ne_top j 0) (1 : ℂ) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp]
    change (koopmanL2CLM p.equiv p.measurePreserving ^ k)
      (koopmanL2CLM p.equiv p.measurePreserving
        (indicatorConstLp 2 (p.measurableSet_floorSetIoi j (k + 1))
          (p.volume_floorSetIoi_ne_top j (k + 1)) (1 : ℂ))) = _
    rw [p.indicatorConstLp_comp_equiv j hi]
    exact ih (Nat.lt_of_succ_lt hi)

private lemma floorSetIoi_zero_eq_sum_colStarts (j : ℕ) :
    indicatorConstLp 2 (p.measurableSet_floorSetIoi j 0)
        (p.volume_floorSetIoi_ne_top j 0) (1 : ℂ) =
      ∑ c ∈ Finset.range (p.r j),
        indicatorConstLp 2 (p.measurableSet_floorSetIoi (j + 1) (p.colStart j c + 0))
          (p.volume_floorSetIoi_ne_top (j + 1) (p.colStart j c + 0)) (1 : ℂ) := by
  have heq : p.floorSetIoi j 0 =
      ⋃ c ∈ Finset.range (p.r j), p.floorSetIoi (j + 1) (p.colStart j c + 0) :=
    p.floorSetIoi_eq_biUnion_cols j (p.height_pos j)
  have hdisj : (Finset.range (p.r j) : Set ℕ).PairwiseDisjoint
      fun c ↦ p.floorSetIoi (j + 1) (p.colStart j c + 0) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hc₁ hc₂
    have hlt₁ := Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c₁, hc₁⟩ (p.height_pos j))
    have hlt₂ := Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c₂, hc₂⟩ (p.height_pos j))
    refine p.pairwiseDisjoint_floorSetIoi (j + 1)
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt₁))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt₂)) fun hcol ↦ hne ?_
    have hstrict := colStartNat_mono_of_pos (p.height_pos j) (p.r j) (p.s j)
    rw [p.colStart_def, p.colStart_def] at hcol
    exact hstrict.injective (by omega)
  ext1
  have h1 := indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := p.measurableSet_floorSetIoi j 0)
    (hμs := p.volume_floorSetIoi_ne_top j 0) (c := (1 : ℂ))
  have h2 := Lp.coeFn_finsetSum (Finset.range (p.r j))
    (fun c ↦ indicatorConstLp 2 (p.measurableSet_floorSetIoi (j + 1) (p.colStart j c + 0))
      (p.volume_floorSetIoi_ne_top (j + 1) (p.colStart j c + 0)) (1 : ℂ))
  have h3 : ∀ᵐ x ∂phaseVol, ∀ c ∈ Finset.range (p.r j),
      (indicatorConstLp 2 (p.measurableSet_floorSetIoi (j + 1) (p.colStart j c + 0))
        (p.volume_floorSetIoi_ne_top (j + 1) (p.colStart j c + 0)) (1 : ℂ) :
        PhaseSpace → ℂ) x =
        (p.floorSetIoi (j + 1) (p.colStart j c + 0)).indicator (fun _ ↦ (1 : ℂ)) x := by
    refine (ae_ball_iff (Finset.countable_toSet _)).mpr fun c _ ↦ ?_
    exact indicatorConstLp_coeFn (E := ℂ) (p := 2)
      (hs := p.measurableSet_floorSetIoi (j + 1) (p.colStart j c + 0))
      (hμs := p.volume_floorSetIoi_ne_top (j + 1) (p.colStart j c + 0)) (c := (1 : ℂ))
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, Finset.sum_apply]
  have hfin : ∑ c ∈ Finset.range (p.r j),
      (indicatorConstLp 2 (p.measurableSet_floorSetIoi (j + 1) (p.colStart j c + 0))
        (p.volume_floorSetIoi_ne_top (j + 1) (p.colStart j c + 0)) (1 : ℂ) :
        PhaseSpace → ℂ) x =
      ∑ c ∈ Finset.range (p.r j),
        (p.floorSetIoi (j + 1) (p.colStart j c + 0)).indicator (fun _ ↦ (1 : ℂ)) x :=
    Finset.sum_congr rfl fun c hc ↦ hx3 c hc
  rw [hfin]
  by_cases hx0 : x ∈ p.floorSetIoi j 0
  · rw [Set.indicator_of_mem hx0]
    have hxU : x ∈ ⋃ c ∈ Finset.range (p.r j), p.floorSetIoi (j + 1) (p.colStart j c + 0) := by
      rwa [← heq]
    rw [Set.mem_iUnion₂] at hxU
    obtain ⟨c₀, hc₀, hxc₀⟩ := hxU
    symm
    rw [Finset.sum_eq_single c₀]
    · rw [Set.indicator_of_mem hxc₀]
    · intro c hc hne
      have hdisj_c := hdisj hc hc₀ hne
      exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj_c hxc₀) _
    · exact fun h ↦ absurd hc₀ h
  · rw [Set.indicator_of_notMem hx0]
    symm
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hnot : x ∉ p.floorSetIoi (j + 1) (p.colStart j c + 0) := fun hx' ↦
      hx0 (heq ▸ Set.mem_iUnion₂.mpr ⟨c, hc, hx'⟩)
    exact Set.indicator_of_notMem hnot _

/-- Every cutting-and-stacking rank-one automorphism has simple unitary Koopman spectrum on
`Lp ℂ 2 phaseVol`. -/
theorem hasSimpleUnitarySpectrum_koopmanOp :
    HasSimpleUnitarySpectrum (koopmanL2CLM p.equiv p.measurePreserving)
      (koopmanL2CLM_mem_unitary p.measurePreserving p.measurePreserving_symm
        (Eventually.of_forall p.equiv.apply_symm_apply)) := by
  let U := koopmanL2CLM p.equiv p.measurePreserving
  let hU := koopmanL2CLM_mem_unitary p.measurePreserving p.measurePreserving_symm
    (Eventually.of_forall p.equiv.apply_symm_apply)
  let e : ℕ → Lp ℂ 2 phaseVol := fun j ↦
    indicatorConstLp 2 (p.measurableSet_floorSetIoi j 0)
      (p.volume_floorSetIoi_ne_top j 0) (1 : ℂ)
  let Hseq : ℕ → Submodule ℂ (Lp ℂ 2 phaseVol) := fun j ↦ cyclicUnitarySubspace U hU (e j)
  have hfloor_mem : ∀ (j i : ℕ), i < p.height j →
      indicatorConstLp 2 (p.measurableSet_floorSetIoi j i)
        (p.volume_floorSetIoi_ne_top j i) (1 : ℂ) ∈ Hseq j := by
    intro j i hi
    have hpow := p.pow_indicator_floorSetIoi j i hi
    have hinv_eq : indicatorConstLp 2 (p.measurableSet_floorSetIoi j i)
        (p.volume_floorSetIoi_ne_top j i) (1 : ℂ) = unitaryZPow U hU (-(i : ℤ)) (e j) := by
      calc
        indicatorConstLp 2 (p.measurableSet_floorSetIoi j i)
            (p.volume_floorSetIoi_ne_top j i) (1 : ℂ)
            = unitaryZPow U hU (-(i : ℤ) + (i : ℤ)) _ := by
              rw [neg_add_cancel, unitaryZPow_zero, ContinuousLinearMap.id_apply]
        _ = (unitaryZPow U hU (-(i : ℤ)) * unitaryZPow U hU (i : ℤ)) _ := by
              rw [unitaryZPow_add]
        _ = unitaryZPow U hU (-(i : ℤ)) ((U ^ i) _) := by
              rw [mul_apply_eq_comp, unitaryZPow_ofNat]
        _ = unitaryZPow U hU (-(i : ℤ)) (e j) := by rw [hpow]
    rw [hinv_eq]
    exact unitaryZPow_mem_cyclicUnitarySubspace U hU (e j) (-(i : ℤ))
  have hmono : ∀ j : ℕ, Hseq j ≤ Hseq (j + 1) := by
    intro j
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_cyclicUnitarySubspace U hU (e (j + 1)))
    have hej_mem : e j ∈ Hseq (j + 1) := by
      dsimp only [e]
      rw [p.floorSetIoi_zero_eq_sum_colStarts j]
      refine (Hseq (j + 1)).sum_mem fun c hc ↦ ?_
      rw [Finset.mem_range] at hc
      exact hfloor_mem (j + 1) (p.colStart j c + 0)
        (Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c, hc⟩ (p.height_pos j)))
    rintro _ ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => simpa using hej_mem
    | succ n ih =>
      have hsucc : (n : ℤ) + 1 = 1 + (n : ℤ) := by omega
      rw [hsucc, unitaryZPow_add, mul_apply_eq_comp, unitaryZPow_one]
      exact (map_mem_cyclicUnitarySubspace U hU (e (j + 1))).1 _ ih
    | pred n ih =>
      have hpred : -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) := by omega
      rw [hpred, unitaryZPow_add, mul_apply_eq_comp, unitaryZPow_neg_one]
      exact (map_mem_cyclicUnitarySubspace U hU (e (j + 1))).2 _ ih
  have hspan : (⨆ j : ℕ, Hseq j).topologicalClosure = ⊤ := by
    rw [← top_le_iff, ← Submodule.dense_iff_topologicalClosure_eq_top.mp
      p.dense_span_floorSetIoi_indicator]
    change (Submodule.span ℂ {f : Lp ℂ 2 phaseVol | ∃ (j i : ℕ), i < p.height j ∧
      f = indicatorConstLp 2 (p.measurableSet_floorSetIoi j i)
        (p.volume_floorSetIoi_ne_top j i) (1 : ℂ)}).topologicalClosure ≤
      (⨆ j : ℕ, Hseq j).topologicalClosure
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, i, hi, rfl⟩
    exact Submodule.mem_iSup_of_mem j (hfloor_mem j i hi)
  exact hasSimpleUnitarySpectrum_of_nested_cyclicSubspaces U hU Hseq hmono hspan fun j ↦ ⟨e j, rfl⟩

/-! ### 2. Weak Operator Limit Along Binary Half-Identity Stages -/

/-- Predicate stating that `p` admits a strictly increasing sequence of binary stages `j k`
with `r (j k) = 2`, `s (j k) 0 = 0`, and `height (j k) ≤ s (j k) 1`. -/
def HasBinaryHalfStages : Prop :=
  ∃ j : ℕ → ℕ, StrictMono j ∧
    ∀ k : ℕ, ∃ h2 : p.r (j k) = 2,
      p.s (j k) ⟨0, by simp [h2]⟩ = 0 ∧
      p.height (j k) ≤ p.s (j k) ⟨1, by simp [h2]⟩

/-- Unfolding lemma for `HasBinaryHalfStages`. -/
theorem hasBinaryHalfStages_def :
    p.HasBinaryHalfStages =
      (∃ j : ℕ → ℕ, StrictMono j ∧
        ∀ k : ℕ, ∃ h2 : p.r (j k) = 2,
          p.s (j k) ⟨0, by simp [h2]⟩ = 0 ∧
          p.height (j k) ≤ p.s (j k) ⟨1, by simp [h2]⟩) :=
  rfl

/-- Logical characterization of `HasBinaryHalfStages`. -/
@[simp, grind =]
theorem hasBinaryHalfStages_iff :
    p.HasBinaryHalfStages ↔
      (∃ j : ℕ → ℕ, StrictMono j ∧
        ∀ k : ℕ, ∃ h2 : p.r (j k) = 2,
          p.s (j k) ⟨0, by simp [h2]⟩ = 0 ∧
          p.height (j k) ≤ p.s (j k) ⟨1, by simp [h2]⟩) :=
  Iff.rfl

/-- Inner product of `U^m 1_A` against `1_B` in `Lp ℂ 2 phaseVol`. -/
lemma inner_koopman_pow_indicator (m : ℕ) {A B : Set PhaseSpace}
    (hA : MeasurableSet A) (hAfin : phaseVol A ≠ ⊤)
    (hB : MeasurableSet B) (hBfin : phaseVol B ≠ ⊤) :
    ⟪(koopmanL2CLM p.equiv p.measurePreserving ^ m)
        (indicatorConstLp 2 hA hAfin (1 : ℂ)),
      indicatorConstLp 2 hB hBfin (1 : ℂ)⟫_ℂ =
      ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ B)).toReal : ℂ) := by
  rw [inner_koopmanL2CLM_pow_left p.equiv p.measurePreserving m]
  have hae : (fun x : PhaseSpace ↦
      star ((indicatorConstLp 2 hA hAfin (1 : ℂ) : PhaseSpace → ℂ)
        ((p.equiv : PhaseSpace → PhaseSpace)^[m] x)) *
        ((indicatorConstLp 2 hB hBfin (1 : ℂ) : PhaseSpace → ℂ) x)) =ᵐ[phaseVol]
      fun x : PhaseSpace ↦ (((((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ B).indicator
        (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) := by
    filter_upwards [(p.measurePreserving.iterate m).quasiMeasurePreserving.ae_eq_comp
        (indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hA) (hμs := hAfin) (c := (1 : ℂ))),
      indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hB) (hμs := hBfin) (c := (1 : ℂ))] with
      x hx1 hx2
    simp only [Function.comp_apply] at hx1
    rw [hx1, hx2]
    by_cases hxa : (p.equiv : PhaseSpace → PhaseSpace)^[m] x ∈ A <;>
      by_cases hxb : x ∈ B <;> simp [hxa, hxb]
  have hint1 : ∫ x : PhaseSpace,
      ((((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ B).indicator (fun _ ↦ (1 : ℝ)) x)
        ∂phaseVol =
      (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ B)).toReal := by
    rw [integral_indicator (((p.measurePreserving.iterate m).measurable hA).inter hB),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  rw [integral_congr_ae hae, integral_complex_ofReal, hint1]

private lemma phaseVol_preimage_height_binary_stage (j : ℕ) (hr2 : p.r j = 2)
    (hs0 : p.s j ⟨0, by simp [hr2]⟩ = 0) (hs1 : p.height j ≤ p.s j ⟨1, by simp [hr2]⟩)
    {a b : ℕ} (ha : a < p.height j) (hb : b < p.height j) :
    phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[p.height j]) ⁻¹' p.floorSetIoi j a ∩
        p.floorSetIoi j b) =
      if a = b then ENNReal.ofReal (p.floorLen (j + 1)) else 0 := by
  let c1 : Fin (p.r j) := ⟨1, by simp [hr2]⟩
  have hcol_decomp : ∀ k < p.height j,
      p.floorSetIoi j k =
        p.floorSetIoi (j + 1) (p.colStart j 0 + k) ∪
          p.floorSetIoi (j + 1) (p.colStart j 1 + k) := fun k hk ↦ by
    rw [p.floorSetIoi_eq_biUnion_cols j hk, hr2, Finset.range_add_one, Finset.range_one]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop,
      Set.mem_union]
    exact ⟨fun ⟨c, hc, hx⟩ ↦ hc.elim (fun h ↦ Or.inr (h ▸ hx)) (fun h ↦ Or.inl (h ▸ hx)),
      fun h ↦ h.elim (fun hx ↦ ⟨0, Or.inr rfl, hx⟩) (fun hx ↦ ⟨1, Or.inl rfl, hx⟩)⟩
  have hc0_eq : p.colStart j 0 = 0 := p.colStart_zero j
  have hc1_eq : p.colStart j 1 = p.height j := by
    rw [p.colStart_succ j 0, hc0_eq, zero_add, dite_eq_left (by simp [hr2])]
    rw [hs0, add_zero]
  have hlt1 : p.colStart j 1 + b < p.height (j + 1) :=
    Nat.lt_of_succ_lt (p.colStart_add_lt_top j c1 hb)
  have hpre0 : ∀ k < p.height j,
      ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j]) ⁻¹'
        p.floorSetIoi (j + 1) (p.colStart j 1 + k) =
        p.floorSetIoi (j + 1) (p.colStart j 0 + k) := fun k hk ↦ by
    have hlt_k : p.colStart j 1 + k < p.height (j + 1) :=
      Nat.lt_of_succ_lt (p.colStart_add_lt_top j c1 hk)
    have hsum : (p.colStart j 0 + k) + p.height j = p.colStart j 1 + k := by omega
    rw [← hsum]
    exact p.preimage_iterate_floorSetIoi (j + 1) (by omega)
  have himg1 : ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j]) ''
      p.floorSetIoi (j + 1) (p.colStart j 1 + b) =
      p.floorSetIoi (j + 1) (p.colStart j 1 + p.height j + b) := by
    have hlt_sp : p.colStart j 1 + p.height j + b < p.height (j + 1) := by
      have htop : p.colStart j (p.r j) = p.height (j + 1) := p.colStart_top j
      have hcol2 : p.colStart j 2 = p.colStart j 1 + p.height j + p.s j c1 := by
        rw [p.colStart_succ j 1, dite_eq_left (by simp [hr2])]
      rw [← htop, hr2, hcol2]
      have h1 : b < p.s j c1 := hb.trans_le hs1
      omega
    rw [show p.colStart j 1 + p.height j + b = (p.colStart j 1 + b) + p.height j by omega]
    exact p.image_iterate_floorSetIoi (j + 1) (by omega)
  have hsp_disj : Disjoint (p.floorSetIoi (j + 1) (p.colStart j 1 + p.height j + b))
      (p.towerSet j) := by
    rw [Set.disjoint_left]
    intro x hx hxt
    rw [p.mem_floorSetIoi_iff] at hx
    rw [p.mem_towerSet_iff] at hxt
    have hsp := p.floorStart_spacer j c1 (u := b) (by simpa [c1] using hb.trans_le hs1)
    change p.floorStart (j + 1) (p.colStart j 1 + p.height j + b) = _ at hsp
    have hnonneg : 0 ≤ ((p.spacerOffset j c1 + b : ℕ) : ℝ) * p.floorLen (j + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (p.floorLen_pos (j + 1)).le
    linarith [hx.1, hxt.2]
  have hinter1 : ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j]) ⁻¹' p.floorSetIoi j a ∩
      p.floorSetIoi (j + 1) (p.colStart j 1 + b) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxa hxb
    have himg : (p.equiv : PhaseSpace → PhaseSpace)^[p.height j] x ∈
        p.floorSetIoi (j + 1) (p.colStart j 1 + p.height j + b) :=
      himg1 ▸ ⟨x, hxb, rfl⟩
    exact (Set.disjoint_left.mp hsp_disj himg) (p.floorSetIoi_subset_tower j ha hxa)
  rw [hcol_decomp b hb, Set.inter_union_distrib_left, hinter1, Set.union_empty]
  have hpre_a : ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j]) ⁻¹' p.floorSetIoi j a ∩
      p.floorSetIoi (j + 1) (p.colStart j 0 + b) =
      if a = b then p.floorSetIoi (j + 1) (p.colStart j 0 + b) else ∅ := by
    split_ifs with hab_eq
    · subst hab_eq
      rw [Set.inter_eq_right]
      intro x hx
      rw [Set.mem_preimage, hcol_decomp a ha]
      have hxb' : x ∈ ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j]) ⁻¹'
          p.floorSetIoi (j + 1) (p.colStart j 1 + a) := (hpre0 a ha).symm ▸ hx
      exact Or.inr hxb'
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxa hxb
      have hx1 : x ∈ ((p.equiv : PhaseSpace → PhaseSpace)^[p.height j]) ⁻¹'
          p.floorSetIoi (j + 1) (p.colStart j 1 + b) := (hpre0 b hb).symm ▸ hxb
      rw [Set.mem_preimage] at hx1
      have hdisj_ba : Disjoint (p.floorSetIoi j a)
          (p.floorSetIoi (j + 1) (p.colStart j 1 + b)) := by
        have hsub : p.floorSetIoi (j + 1) (p.colStart j 1 + b) ⊆ p.floorSetIoi j b := by
          rw [hcol_decomp b hb]
          exact Set.subset_union_right
        exact (p.pairwiseDisjoint_floorSetIoi j
          (Finset.mem_coe.mpr (Finset.mem_range.mpr ha))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hb)) hab_eq).mono_right hsub
      exact Set.disjoint_left.mp hdisj_ba hxa hx1
  rw [hpre_a]
  split_ifs
  · exact p.volume_floorSetIoi (j + 1) _
  · exact measure_empty

/-- For a rank-one automorphism with binary half-identity stages `(j k)`,
`koopmanL2CLM p.equiv p.measurePreserving ^ p.height (j k)` converges weakly to `(1 / 2) • I`. -/
theorem tendsto_inner_koopmanOp_half (hp : p.HasBinaryHalfStages) (f g : Lp ℂ 2 phaseVol) :
    Tendsto
      (fun k ↦ ⟪(koopmanL2CLM p.equiv p.measurePreserving ^ p.height (hp.choose k)) f, g⟫_ℂ)
      atTop (𝓝 ((1 / 2 : ℂ) * ⟪f, g⟫_ℂ)) := by
  let j := hp.choose
  have hj_strict : StrictMono j := hp.choose_spec.1
  have hj_spec := hp.choose_spec.2
  let U := koopmanL2CLM p.equiv p.measurePreserving
  let Tseq : ℕ → Lp ℂ 2 phaseVol →L[ℂ] Lp ℂ 2 phaseVol := fun k ↦ U ^ p.height (j k)
  let T : Lp ℂ 2 phaseVol →L[ℂ] Lp ℂ 2 phaseVol := (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _
  have hlim_eq : ⟪T f, g⟫_ℂ = (1 / 2 : ℂ) * ⟪f, g⟫_ℂ := by
    simp only [T, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, map_div₀, map_one,
      map_ofNat]
  rw [← hlim_eq]
  let S : Submodule ℂ (Lp ℂ 2 phaseVol) := Submodule.span ℂ
    {u : Lp ℂ 2 phaseVol | ∃ (j₀ i₀ : ℕ), i₀ < p.height j₀ ∧
      u = indicatorConstLp 2 (p.measurableSet_floorSetIoi j₀ i₀)
        (p.volume_floorSetIoi_ne_top j₀ i₀) (1 : ℂ)}
  refine tendsto_inner_of_dense_bounded Tseq 1 (fun k ↦ ?_) T S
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
        let j₀ := max j₁ j₂
        have hev : ∀ᶠ k in atTop,
            ⟪Tseq k (indicatorConstLp 2 (p.measurableSet_floorSetIoi j₁ i₁)
                (p.volume_floorSetIoi_ne_top j₁ i₁) (1 : ℂ)),
              indicatorConstLp 2 (p.measurableSet_floorSetIoi j₂ i₂)
                (p.volume_floorSetIoi_ne_top j₂ i₂) (1 : ℂ)⟫_ℂ =
            ⟪T (indicatorConstLp 2 (p.measurableSet_floorSetIoi j₁ i₁)
                (p.volume_floorSetIoi_ne_top j₁ i₁) (1 : ℂ)),
              indicatorConstLp 2 (p.measurableSet_floorSetIoi j₂ i₂)
                (p.volume_floorSetIoi_ne_top j₂ i₂) (1 : ℂ)⟫_ℂ := by
          filter_upwards [eventually_ge_atTop j₀] with k hk
          have hj₀k : j₀ ≤ j k := hk.trans (hj_strict.id_le k)
          obtain ⟨SA, hSA, hEA⟩ := p.floorSetIoi_sub_floorSetIoi j₁
            ((le_max_left j₁ j₂).trans hj₀k) hi₁
          obtain ⟨SB, hSB, hEB⟩ := p.floorSetIoi_sub_floorSetIoi j₂
            ((le_max_right j₁ j₂).trans hj₀k) hi₂
          obtain ⟨hr2, hs0, hs1⟩ := hj_spec k
          dsimp only [Tseq, T, U]
          rw [p.inner_koopman_pow_indicator (p.height (j k))
              (p.measurableSet_floorSetIoi j₁ i₁) (p.volume_floorSetIoi_ne_top j₁ i₁)
              (p.measurableSet_floorSetIoi j₂ i₂) (p.volume_floorSetIoi_ne_top j₂ i₂),
            smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
            map_div₀, map_one, map_ofNat]
          have hid_inner : ⟪indicatorConstLp 2 (p.measurableSet_floorSetIoi j₁ i₁)
                (p.volume_floorSetIoi_ne_top j₁ i₁) (1 : ℂ),
              indicatorConstLp 2 (p.measurableSet_floorSetIoi j₂ i₂)
                (p.volume_floorSetIoi_ne_top j₂ i₂) (1 : ℂ)⟫_ℂ =
              ((phaseVol (p.floorSetIoi j₁ i₁ ∩ p.floorSetIoi j₂ i₂)).toReal : ℂ) := by
            simpa using p.inner_koopman_pow_indicator 0
              (p.measurableSet_floorSetIoi j₁ i₁) (p.volume_floorSetIoi_ne_top j₁ i₁)
              (p.measurableSet_floorSetIoi j₂ i₂) (p.volume_floorSetIoi_ne_top j₂ i₂)
          rw [hid_inner]
          have hvol_half : phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[p.height (j k)]) ⁻¹'
                p.floorSetIoi j₁ i₁ ∩ p.floorSetIoi j₂ i₂) =
              ENNReal.ofReal (1 / 2) *
                phaseVol (p.floorSetIoi j₁ i₁ ∩ p.floorSetIoi j₂ i₂) := by
            rw [hEA, hEB, Set.preimage_iUnion₂]
            rw [Set.iUnion₂_inter (s := fun a _ ↦
                ((p.equiv : PhaseSpace → PhaseSpace)^[p.height (j k)]) ⁻¹'
                  p.floorSetIoi (j k) a)
              (t := ⋃ b ∈ SB, p.floorSetIoi (j k) b)]
            have hsw1 : (⋃ a ∈ SA,
                ((p.equiv : PhaseSpace → PhaseSpace)^[p.height (j k)]) ⁻¹'
                  p.floorSetIoi (j k) a ∩ ⋃ b ∈ SB, p.floorSetIoi (j k) b) =
                ⋃ b ∈ SB,
                  (((p.equiv : PhaseSpace → PhaseSpace)^[p.height (j k)]) ⁻¹'
                    (⋃ a ∈ SA, p.floorSetIoi (j k) a)) ∩ p.floorSetIoi (j k) b := by
              ext x
              simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, exists_prop]
              constructor
              · rintro ⟨a, ha, hxa, b, hb, hxb⟩
                exact ⟨b, hb, ⟨a, ha, hxa⟩, hxb⟩
              · rintro ⟨b, hb, ⟨a, ha, hxa⟩, hxb⟩
                exact ⟨a, ha, hxa, b, hb, hxb⟩
            have hsw2 : (⋃ a ∈ SA, p.floorSetIoi (j k) a) ∩
                  (⋃ b ∈ SB, p.floorSetIoi (j k) b) =
                ⋃ b ∈ SB,
                  (⋃ a ∈ SA, p.floorSetIoi (j k) a) ∩ p.floorSetIoi (j k) b := by
              ext x
              simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
              constructor
              · rintro ⟨⟨a, ha, hxa⟩, b, hb, hxb⟩
                exact ⟨b, hb, ⟨a, ha, hxa⟩, hxb⟩
              · rintro ⟨b, hb, ⟨a, ha, hxa⟩, hxb⟩
                exact ⟨⟨a, ha, hxa⟩, b, hb, hxb⟩
            have hdisj_B : (SB : Set ℕ).PairwiseDisjoint fun b ↦
                ((p.equiv : PhaseSpace → PhaseSpace)^[p.height (j k)]) ⁻¹'
                  (⋃ a ∈ SA, p.floorSetIoi (j k) a) ∩ p.floorSetIoi (j k) b := by
              intro b₁ hb₁ b₂ hb₂ hne
              exact (p.pairwiseDisjoint_floorSetIoi (j k)
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSB b₁ hb₁)))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSB b₂ hb₂))) hne).mono
                Set.inter_subset_right Set.inter_subset_right
            have hdisj_AB : (SB : Set ℕ).PairwiseDisjoint fun b ↦
                (⋃ a ∈ SA, p.floorSetIoi (j k) a) ∩ p.floorSetIoi (j k) b := by
              intro b₁ hb₁ b₂ hb₂ hne
              exact (p.pairwiseDisjoint_floorSetIoi (j k)
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSB b₁ hb₁)))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSB b₂ hb₂))) hne).mono
                Set.inter_subset_right Set.inter_subset_right
            rw [hsw1, hsw2,
              measure_biUnion_finset hdisj_B fun b _ ↦
                ((p.measurePreserving.iterate _).measurable
                  (Finset.measurableSet_biUnion _ fun a _ ↦
                    p.measurableSet_floorSetIoi (j k) a)).inter
                  (p.measurableSet_floorSetIoi (j k) b),
              measure_biUnion_finset hdisj_AB fun b _ ↦
                (Finset.measurableSet_biUnion _ fun a _ ↦
                  p.measurableSet_floorSetIoi (j k) a).inter
                  (p.measurableSet_floorSetIoi (j k) b),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            rw [Set.preimage_iUnion₂, Set.iUnion₂_inter, Set.iUnion₂_inter]
            have hdisj_A : (SA : Set ℕ).PairwiseDisjoint fun a ↦
                ((p.equiv : PhaseSpace → PhaseSpace)^[p.height (j k)]) ⁻¹'
                  p.floorSetIoi (j k) a ∩ p.floorSetIoi (j k) b := by
              intro a₁ ha₁ a₂ ha₂ hne
              exact ((p.pairwiseDisjoint_floorSetIoi (j k)
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSA a₁ ha₁)))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSA a₂ ha₂))) hne).preimage _).mono
                Set.inter_subset_left Set.inter_subset_left
            have hdisj_A' : (SA : Set ℕ).PairwiseDisjoint fun a ↦
                p.floorSetIoi (j k) a ∩ p.floorSetIoi (j k) b := by
              intro a₁ ha₁ a₂ ha₂ hne
              exact (p.pairwiseDisjoint_floorSetIoi (j k)
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSA a₁ ha₁)))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSA a₂ ha₂))) hne).mono
                Set.inter_subset_left Set.inter_subset_left
            rw [measure_biUnion_finset hdisj_A fun a _ ↦
                ((p.measurePreserving.iterate _).measurable
                  (p.measurableSet_floorSetIoi (j k) a)).inter
                  (p.measurableSet_floorSetIoi (j k) b),
              measure_biUnion_finset hdisj_A' fun a _ ↦
                (p.measurableSet_floorSetIoi (j k) a).inter
                  (p.measurableSet_floorSetIoi (j k) b),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [p.phaseVol_preimage_height_binary_stage (j k) hr2 hs0 hs1
              (hSA a ha) (hSB b hb)]
            by_cases hab : a = b
            · subst hab
              simp only [↓reduceIte]
              rw [Set.inter_self, p.volume_floorSetIoi (j k) a, p.floorLen_succ (j k), hr2,
                Nat.cast_two, div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), one_div, mul_comm]
            · simp only [hab, ↓reduceIte, (p.pairwiseDisjoint_floorSetIoi (j k)
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSA a ha)))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSB b hb))) hab).inter_eq,
                measure_empty, mul_zero]
          rw [hvol_half, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
          push_cast
          ring
        exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ hk.symm)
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
