module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Cialenco, Gabriela Kováčová,
   "Vector-valued robust stochastic control", arXiv:2407.00266 (v1),
   https://arxiv.org/abs/2407.00266, DOI: https://doi.org/10.1137/24m1673930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.NumberTheory.Real.Irrational

/-!
# Erratum 1b: Non-Borel Ordering Cone Counterexample for `arXiv:2407.00266v1`

Formal, `sorry`-free Lean 4 counterexample under standard Lean axioms for Erratum 1b in Igor
Cialenco and Gabriela Kováčová, *Vector-valued robust stochastic control* (`arXiv:2407.00266v1`,
`GK_IC-2024-06-28_arxiv_v1.tex`).

From a `ℚ`-linear functional `steinhausLinearMap : ℝ →ₗ[ℚ] ℝ` sending `1 ↦ 1` and `√2 ↦ 1 / 2`,
we construct the `ℤ`-periodic non-Borel set `steinhausSet`, the enlarged `σ`-algebra
`steinhausMeasurableSpace` with probability measure `steinhausProbMeasure` extending Lebesgue
measure on `[0, 1]`, and a non-Borel salient pointed convex cone `nonBorelCone` in
`EuclideanSpace ℝ (Fin 3)`. Even with `Q = P = steinhausProbMeasure`, `erratum1bZ` takes values
in `nonBorelCone` everywhere while its conditional expectation given `borel ℝ` equals
`circleCurve` a.e. and exits `nonBorelCone` on a set of measure `1 / 2`.

## Main declarations

- `Papers.arxiv_2407_00266.exists_qLinearMap_one_sqrt_two`, `steinhausLinearMap`
- `Papers.arxiv_2407_00266.steinhausSet`, `not_measurableSet_steinhausSet`
- `Papers.arxiv_2407_00266.steinhausMeasurableSpace`, `steinhausMeasureFn`,
  `steinhausProbMeasure`, `steinhausProbMeasure_steinhausSet`
- `Papers.arxiv_2407_00266.circleCurve`, `nonBorelCone`, `nonBorelCone_salient`,
  `not_measurableSet_nonBorelCone`
- `Papers.arxiv_2407_00266.erratum1bZ`, `erratum1b_nonBorel_cone_counterexample`

## Source correspondence

- `\label{lemma:order_exp}` (l. 501): `erratum1b_nonBorel_cone_counterexample`.

## Formalization Notes

- **Erratum 1b (`\label{lemma:order_exp}`, l. 501, `Q = P`)**: Lemma `lemma:order_exp` states
  conditional-expectation monotonicity for a pointed convex cone `C` (including `Q = P`) without
  assuming Borel measurability of `C`. With `Q = P = steinhausProbMeasure` and the non-Borel
  pointed salient cone `nonBorelCone`, `erratum1bZ ∈ nonBorelCone` everywhere while
  `steinhausProbMeasure[erratum1bZ | borel ℝ]` exits `nonBorelCone` on a set of measure `1 / 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00266

open MeasureTheory Filter Topology Function
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Steinhaus Non-Borel Set -/

/-- Existence of a `ℚ`-linear functional `ℝ →ₗ[ℚ] ℝ` sending `1 ↦ 1` and `√2 ↦ 1 / 2`. -/
lemma exists_qLinearMap_one_sqrt_two :
    ∃ φ : ℝ →ₗ[ℚ] ℝ, φ 1 = 1 ∧ φ (Real.sqrt 2) = 1 / 2 := by
  obtain ⟨f₁, -, hf₁⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule ℚ ℝ) →ₗ[ℚ] ℝ) (by simp : (1 : ℝ) ∉ (⊥ : Submodule ℚ ℝ)) (1 : ℝ)
  let p : Submodule ℚ ℝ := Submodule.span ℚ {(1 : ℝ)}
  have hsqrt : Real.sqrt 2 ∉ p := fun hmem ↦ by
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem
    rw [Rat.smul_def, mul_one] at hq; exact irrational_sqrt_two.ne_rat q hq.symm
  obtain ⟨φ, hφp, hφsqrt⟩ :=
    LinearMap.exists_extend_of_notMem (f₁.domRestrict p) hsqrt (1 / 2 : ℝ)
  refine ⟨φ, ?_, hφsqrt⟩
  have heq := congrArg (fun g : p →ₗ[ℚ] ℝ ↦ g ⟨1, Submodule.subset_span (by simp)⟩) hφp
  simpa using heq.trans hf₁

/-- `ℚ`-linear functional `ℝ →ₗ[ℚ] ℝ` sending `1 ↦ 1` and `√2 ↦ 1 / 2`. -/
@[expose] def steinhausLinearMap : ℝ →ₗ[ℚ] ℝ := Classical.choose exists_qLinearMap_one_sqrt_two

/-- Definitional equality for `steinhausLinearMap`. -/
lemma steinhausLinearMap_def :
    steinhausLinearMap = Classical.choose exists_qLinearMap_one_sqrt_two := rfl

private lemma steinhausLinearMap_one : steinhausLinearMap 1 = 1 :=
  (Classical.choose_spec exists_qLinearMap_one_sqrt_two).1

private lemma steinhausLinearMap_sqrt_two : steinhausLinearMap (Real.sqrt 2) = 1 / 2 :=
  (Classical.choose_spec exists_qLinearMap_one_sqrt_two).2

/-- `ℤ`-periodic non-Borel set `W := {x : ℝ | Int.fract (steinhausLinearMap x) < 1 / 2}`. -/
@[expose] def steinhausSet : Set ℝ :=
  {x : ℝ | Int.fract (steinhausLinearMap x) < (1 / 2 : ℝ)}

/-- Definitional equality for `steinhausSet`. -/
lemma steinhausSet_def :
    steinhausSet = {x : ℝ | Int.fract (steinhausLinearMap x) < (1 / 2 : ℝ)} := rfl

/-- Membership characterization for `steinhausSet`. -/
@[simp, grind =]
lemma mem_steinhausSet_iff {x : ℝ} :
    x ∈ steinhausSet ↔ Int.fract (steinhausLinearMap x) < (1 / 2 : ℝ) := Iff.rfl

/-- `steinhausSet` is invariant under unit translations `x ↦ x + 1`. -/
theorem steinhausSet_add_one (x : ℝ) : x + 1 ∈ steinhausSet ↔ x ∈ steinhausSet := by
  simp only [mem_steinhausSet_iff, map_add, steinhausLinearMap_one, Int.fract_add_one]

/-- `steinhausSet` is invariant under arbitrary integer translations `x ↦ x + k`. -/
theorem steinhausSet_add_int (x : ℝ) (k : ℤ) :
    x + (k : ℝ) ∈ steinhausSet ↔ x ∈ steinhausSet := by
  have hk : (k : ℝ) = k • (1 : ℝ) := by simp
  rw [mem_steinhausSet_iff, mem_steinhausSet_iff, map_add, hk, map_zsmul,
    steinhausLinearMap_one, zsmul_eq_mul, mul_one, Int.fract_add_intCast]

private def pellPair : ℕ → ℤ × ℤ
  | 0 => (-1, 1)
  | k + 1 =>
    (3 * (pellPair k).1 - 4 * (pellPair k).2, 3 * (pellPair k).2 - 2 * (pellPair k).1)

private lemma pellPair_snd_odd (k : ℕ) : Odd (pellPair k).2 := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨3 * m + 1 - (pellPair k).1, by simp only [pellPair]; omega⟩

private lemma pellPair_val (k : ℕ) :
    ((pellPair k).1 : ℝ) + ((pellPair k).2 : ℝ) * Real.sqrt 2 =
      (Real.sqrt 2 - 1) * (3 - 2 * Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp only [pellPair, Int.cast_neg, Int.cast_one]; ring
  | succ k ih =>
    simp only [pellPair, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    let a : ℝ := (pellPair k).1; let b : ℝ := (pellPair k).2
    calc (3 * a - 4 * b) + (3 * b - 2 * a) * Real.sqrt 2
        = (a + b * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) +
            2 * b * (Real.sqrt 2 * Real.sqrt 2 - 2) := by ring
      _ = (a + b * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) := by rw [hsq]; ring
      _ = (Real.sqrt 2 - 1) * (3 - 2 * Real.sqrt 2) ^ (k + 1) := by rw [ih, pow_succ]; ring

private lemma pellPair_fract_eq_half (k : ℕ) :
    Int.fract
      (steinhausLinearMap (((pellPair k).1 : ℝ) + ((pellPair k).2 : ℝ) * Real.sqrt 2)) =
      (1 / 2 : ℝ) := by
  have heq : ((pellPair k).1 : ℝ) + ((pellPair k).2 : ℝ) * Real.sqrt 2 =
      (pellPair k).1 • (1 : ℝ) + (pellPair k).2 • Real.sqrt 2 := by simp [zsmul_eq_mul]
  rw [heq, map_add, map_zsmul, map_zsmul, steinhausLinearMap_one, steinhausLinearMap_sqrt_two,
    zsmul_eq_mul, zsmul_eq_mul, mul_one]
  obtain ⟨m, hm⟩ := pellPair_snd_odd k
  rw [hm, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  have hrew : ((pellPair k).1 : ℝ) + (2 * (m : ℝ) + 1) * (1 / 2 : ℝ) =
      (((pellPair k).1 + m : ℤ) : ℝ) + (1 / 2 : ℝ) := by push_cast; ring
  rw [hrew, Int.fract_intCast_add, Int.fract_eq_self.mpr (by constructor <;> norm_num)]

private lemma fract_sub_ne_half_of_same_side {u v : ℝ}
    (huv : (u ∈ steinhausSet ∧ v ∈ steinhausSet) ∨
      (u ∉ steinhausSet ∧ v ∉ steinhausSet)) :
    Int.fract (steinhausLinearMap (u - v)) ≠ (1 / 2 : ℝ) := by
  intro hfrac
  obtain ⟨-, -, z, hz⟩ := Int.fract_eq_iff.mp hfrac
  let fx := Int.fract (steinhausLinearMap u)
  let fy := Int.fract (steinhausLinearMap v)
  let d : ℤ := ⌊steinhausLinearMap u⌋ - ⌊steinhausLinearMap v⌋
  have hu := Int.fract_add_floor (steinhausLinearMap u)
  have hv := Int.fract_add_floor (steinhausLinearMap v)
  have hdiff : steinhausLinearMap (u - v) = (fx - fy) + (d : ℝ) := by
    dsimp [fx, fy, d]; rw [map_sub]; push_cast; linarith
  have hbounds : -(1 / 2 : ℝ) < fx - fy ∧ fx - fy < (1 / 2 : ℝ) := by
    have h0u := Int.fract_nonneg (steinhausLinearMap u)
    have h1u := Int.fract_lt_one (steinhausLinearMap u)
    have h0v := Int.fract_nonneg (steinhausLinearMap v)
    have h1v := Int.fract_lt_one (steinhausLinearMap v)
    rcases huv with ⟨huS, hvS⟩ | ⟨huS, hvS⟩ <;>
      [rw [mem_steinhausSet_iff] at huS hvS; rw [mem_steinhausSet_iff, not_lt] at huS hvS] <;>
      constructor <;> linarith
  have hm : fx - fy - (1 / 2 : ℝ) = ((z - d : ℤ) : ℝ) := by
    push_cast at hdiff ⊢; linarith [hz, hdiff]
  have hzlt : z - d < 0 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [hm, hbounds.2])
  have hzgt : (-1 : ℤ) < z - d :=
    (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [hm, hbounds.1])
  omega

private lemma volume_eq_zero_of_subset_steinhaus_side {A : Set ℝ} (hA : MeasurableSet A)
    (hside : A ⊆ steinhausSet ∨ A ⊆ steinhausSetᶜ) : volume A = 0 := by
  by_contra hne
  have hex : ∃ n : ℕ, 0 < volume (A ∩ Set.Icc (-(n : ℝ)) n) := by
    by_contra hall; push Not at hall
    have hsub : A = ⋃ n : ℕ, A ∩ Set.Icc (-(n : ℝ)) n := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge |x|;
        ⟨n, hx, neg_le_of_abs_le hn, le_of_abs_le hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    exact hne (hsub ▸ measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n))
  obtain ⟨n, hn⟩ := hex
  let B := A ∩ Set.Icc (-(n : ℝ)) n
  have hBfin : volume B ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp)).ne
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top
      volume B (hA.inter measurableSet_Icc) hn hBfin)
  have hr_nonneg : 0 ≤ 3 - 2 * Real.sqrt 2 := by
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)]
  have hr_lt : 3 - 2 * Real.sqrt 2 < 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have htend_abs : Tendsto (fun k : ℕ ↦ |(Real.sqrt 2 - 1) * (3 - 2 * Real.sqrt 2) ^ k|)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt)).abs
  obtain ⟨k, hk⟩ := (htend_abs.eventually (gt_mem_nhds hδ)).exists
  let d : ℝ := ((pellPair k).1 : ℝ) + ((pellPair k).2 : ℝ) * Real.sqrt 2
  have hd_diff : d ∈ B - B := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; simpa [d, pellPair_val] using hk)
  obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_sub.mp hd_diff
  have huv_side : (u ∈ steinhausSet ∧ v ∈ steinhausSet) ∨
      (u ∉ steinhausSet ∧ v ∉ steinhausSet) :=
    hside.elim (fun hW ↦ .inl ⟨hW hu.1, hW hv.1⟩) (fun hWc ↦ .inr ⟨hWc hu.1, hWc hv.1⟩)
  have hfrac : Int.fract (steinhausLinearMap d) = (1 / 2 : ℝ) := pellPair_fract_eq_half k
  rw [← huv] at hfrac
  exact fract_sub_ne_half_of_same_side huv_side hfrac

/-- Every Borel subset of `steinhausSet` has Lebesgue measure `0`. -/
theorem volume_eq_zero_of_subset_steinhausSet {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ steinhausSet) : volume A = 0 :=
  volume_eq_zero_of_subset_steinhaus_side hA (.inl hsub)

/-- Every Borel subset of `steinhausSetᶜ` has Lebesgue measure `0`. -/
theorem volume_eq_zero_of_subset_steinhausSet_compl {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ steinhausSetᶜ) : volume A = 0 :=
  volume_eq_zero_of_subset_steinhaus_side hA (.inr hsub)

/-- `steinhausSet` is not Borel measurable. -/
theorem not_measurableSet_steinhausSet : ¬ MeasurableSet steinhausSet := by
  intro hW
  have h1 : volume (steinhausSet ∩ Set.Icc (0 : ℝ) 1) = 0 :=
    volume_eq_zero_of_subset_steinhausSet (hW.inter measurableSet_Icc) Set.inter_subset_left
  have h2 : volume (steinhausSetᶜ ∩ Set.Icc (0 : ℝ) 1) = 0 :=
    volume_eq_zero_of_subset_steinhausSet_compl
      (hW.compl.inter measurableSet_Icc) Set.inter_subset_left
  have hunion : Set.Icc (0 : ℝ) 1 =
      (steinhausSet ∩ Set.Icc (0 : ℝ) 1) ∪ (steinhausSetᶜ ∩ Set.Icc (0 : ℝ) 1) := by
    ext x; by_cases hx : x ∈ steinhausSet <;> simp [hx]
  have hle : volume (Set.Icc (0 : ℝ) 1) ≤ 0 := by
    rw [hunion]; exact (measure_union_le _ _).trans (by rw [h1, h2, add_zero])
  rw [Real.volume_Icc] at hle; simp at hle

/-! ### Enlarged `σ`-Algebra and Steinhaus Probability Measure -/

/-- Enlarged `σ`-algebra on `ℝ` generated by Borel sets together with `steinhausSet`. -/
@[expose, instance_reducible] def steinhausMeasurableSpace : MeasurableSpace ℝ :=
  MeasurableSpace.generateFrom ({s : Set ℝ | MeasurableSet s} ∪ {steinhausSet})

/-- Definitional equality for `steinhausMeasurableSpace`. -/
lemma steinhausMeasurableSpace_def :
    steinhausMeasurableSpace =
      MeasurableSpace.generateFrom ({s : Set ℝ | MeasurableSet s} ∪ {steinhausSet}) := rfl

/-- The Borel `σ`-algebra on `ℝ` is contained in `steinhausMeasurableSpace`. -/
theorem borel_le_steinhausMeasurableSpace :
    (inferInstance : MeasurableSpace ℝ) ≤ steinhausMeasurableSpace := fun _ hs ↦
  MeasurableSpace.measurableSet_generateFrom (Or.inl hs)

/-- `steinhausSet` is `steinhausMeasurableSpace`-measurable. -/
theorem measurableSet_steinhausSet :
    MeasurableSet[steinhausMeasurableSpace] steinhausSet :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr rfl)

private lemma iUnion_steinhaus_components (A B : ℕ → Set ℝ) :
    (⋃ n, (A n ∩ steinhausSet) ∪ (B n ∩ steinhausSetᶜ)) =
      ((⋃ n, A n) ∩ steinhausSet) ∪ ((⋃ n, B n) ∩ steinhausSetᶜ) := by
  ext x; by_cases hx : x ∈ steinhausSet <;> simp [hx]

@[instance_reducible]
private def steinhausExplicitMS : MeasurableSpace ℝ where
  MeasurableSet' s := ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧
    s = (A ∩ steinhausSet) ∪ (B ∩ steinhausSetᶜ)
  measurableSet_empty := ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty, by simp⟩
  measurableSet_compl := by
    rintro s ⟨A, B, hA, hB, rfl⟩
    refine ⟨Aᶜ, Bᶜ, hA.compl, hB.compl, ?_⟩
    ext x; by_cases hx : x ∈ steinhausSet <;> simp [hx]
  measurableSet_iUnion := by
    intro f hf
    choose A B hA hB heq using hf
    refine ⟨⋃ n, A n, ⋃ n, B n, MeasurableSet.iUnion hA, MeasurableSet.iUnion hB, ?_⟩
    simpa [heq] using iUnion_steinhaus_components A B

/-- Decomposition of `steinhausMeasurableSpace`-measurable sets into Borel pieces on
`steinhausSet` and `steinhausSetᶜ`. -/
lemma measurableSet_steinhausMS_iff {s : Set ℝ} :
    MeasurableSet[steinhausMeasurableSpace] s ↔
      ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧
        s = (A ∩ steinhausSet) ∪ (B ∩ steinhausSetᶜ) := by
  constructor
  · intro hs
    refine (MeasurableSpace.generateFrom_le ?_ : steinhausMeasurableSpace ≤ steinhausExplicitMS)
      s hs
    rintro t (ht | rfl)
    · exact ⟨t, t, ht, ht, by ext x; by_cases hx : x ∈ steinhausSet <;> simp⟩
    · exact ⟨Set.univ, ∅, MeasurableSet.univ, MeasurableSet.empty, by simp⟩
  · rintro ⟨A, B, hA, hB, rfl⟩
    exact ((borel_le_steinhausMeasurableSpace _ hA).inter measurableSet_steinhausSet).union
      ((borel_le_steinhausMeasurableSpace _ hB).inter measurableSet_steinhausSet.compl)

private def unitIccProb : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma unitIccProb_symmDiff_eq_zero {A₁ A₂ : Set ℝ} (hA₁ : MeasurableSet A₁)
    (hA₂ : MeasurableSet A₂) (hsub : symmDiff A₁ A₂ ⊆ steinhausSet ∨
      symmDiff A₁ A₂ ⊆ steinhausSetᶜ) :
    unitIccProb A₁ = unitIccProb A₂ := by
  have h0' : unitIccProb (symmDiff A₁ A₂) = 0 := by
    rw [unitIccProb, Measure.restrict_apply (hA₁.symmDiff hA₂)]
    exact measure_mono_null Set.inter_subset_left
      (volume_eq_zero_of_subset_steinhaus_side (hA₁.symmDiff hA₂) hsub)
  exact measure_congr (ae_eq_set.mpr ⟨measure_mono_null Set.subset_union_left h0',
    measure_mono_null Set.subset_union_right h0'⟩)

private lemma steinhaus_components_unique {A₁ B₁ A₂ B₂ : Set ℝ}
    (hA₁ : MeasurableSet A₁) (hB₁ : MeasurableSet B₁)
    (hA₂ : MeasurableSet A₂) (hB₂ : MeasurableSet B₂)
    (heq : (A₁ ∩ steinhausSet) ∪ (B₁ ∩ steinhausSetᶜ) =
      (A₂ ∩ steinhausSet) ∪ (B₂ ∩ steinhausSetᶜ)) :
    unitIccProb A₁ = unitIccProb A₂ ∧ unitIccProb B₁ = unitIccProb B₂ := by
  have hmem : ∀ x, x ∈ (A₁ ∩ steinhausSet) ∪ (B₁ ∩ steinhausSetᶜ) ↔
      x ∈ (A₂ ∩ steinhausSet) ∪ (B₂ ∩ steinhausSetᶜ) := fun x ↦ by rw [heq]
  refine ⟨unitIccProb_symmDiff_eq_zero hA₁ hA₂ (.inr fun x hx hxW ↦ ?_),
    unitIccProb_symmDiff_eq_zero hB₁ hB₂ (.inl fun x hx ↦ ?_)⟩
  · have hxe := hmem x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hxW, and_true,
      not_true_eq_false, and_false, or_false] at hxe
    rcases hx with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> [exact h2 (hxe.mp h1); exact h1 (hxe.mpr h2)]
  · by_contra hxW; have hxe := hmem x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hxW, and_false, false_or,
      not_false_eq_true, and_true] at hxe
    rcases hx with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> [exact h2 (hxe.mp h1); exact h1 (hxe.mpr h2)]

/-- Pre-measure `s ↦ (1/2) * volume (A ∩ [0, 1]) + (1/2) * volume (B ∩ [0, 1])` on
`steinhausMeasurableSpace` via component decomposition. -/
@[expose] def steinhausMeasureFn (s : Set ℝ)
    (hs : MeasurableSet[steinhausMeasurableSpace] s) : ℝ≥0∞ :=
  let h := measurableSet_steinhausMS_iff.mp hs
  (1 / 2 : ℝ≥0∞) * volume (h.choose ∩ Set.Icc (0 : ℝ) 1) +
    (1 / 2 : ℝ≥0∞) * volume (h.choose_spec.choose ∩ Set.Icc (0 : ℝ) 1)

/-- Definitional equality for `steinhausMeasureFn`. -/
lemma steinhausMeasureFn_def (s : Set ℝ) (hs : MeasurableSet[steinhausMeasurableSpace] s) :
    steinhausMeasureFn s hs =
      let h := measurableSet_steinhausMS_iff.mp hs
      (1 / 2 : ℝ≥0∞) * volume (h.choose ∩ Set.Icc (0 : ℝ) 1) +
        (1 / 2 : ℝ≥0∞) * volume (h.choose_spec.choose ∩ Set.Icc (0 : ℝ) 1) := rfl

private lemma steinhausMeasureFn_eq {s : Set ℝ}
    (hs : MeasurableSet[steinhausMeasurableSpace] s) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (heq : s = (A ∩ steinhausSet) ∪ (B ∩ steinhausSetᶜ)) :
    steinhausMeasureFn s hs =
      (1 / 2 : ℝ≥0∞) * unitIccProb A + (1 / 2 : ℝ≥0∞) * unitIccProb B := by
  let h := measurableSet_steinhausMS_iff.mp hs
  have hu := steinhaus_components_unique h.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.2.1 hA hB (h.choose_spec.choose_spec.2.2.symm.trans heq)
  simp only [steinhausMeasureFn]
  rw [← Measure.restrict_apply h.choose_spec.choose_spec.1,
    ← Measure.restrict_apply h.choose_spec.choose_spec.2.1]
  exact congrArg₂ (fun x y ↦ (1 / 2 : ℝ≥0∞) * x + (1 / 2 : ℝ≥0∞) * y) hu.1 hu.2

/-- Empty-set axiom for `steinhausMeasureFn`. -/
lemma steinhausMeasureFn_empty :
    steinhausMeasureFn ∅ (@MeasurableSet.empty ℝ steinhausMeasurableSpace) = 0 := by
  rw [steinhausMeasureFn_eq _ MeasurableSet.empty MeasurableSet.empty (by simp)]; simp

/-- Countable additivity of `steinhausMeasureFn` on pairwise disjoint measurable sets. -/
lemma steinhausMeasureFn_iUnion :
    ∀ ⦃f : ℕ → Set ℝ⦄ (hf : ∀ i, MeasurableSet[steinhausMeasurableSpace] (f i)),
      Pairwise (Disjoint on f) →
      steinhausMeasureFn (⋃ i, f i)
        (@MeasurableSet.iUnion ℝ ℕ steinhausMeasurableSpace _ f hf) =
        ∑' i, steinhausMeasureFn (f i) (hf i) := by
  intro f hf hdisj
  have hrep : ∀ n, ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧
      f n = (A ∩ steinhausSet) ∪ (B ∩ steinhausSetᶜ) :=
    fun n ↦ measurableSet_steinhausMS_iff.mp (hf n)
  choose A B hA hB heqf using hrep
  have hdisjA : Pairwise (AEDisjoint unitIccProb on A) := fun i j hij ↦ by
    rw [Function.onFun, AEDisjoint, unitIccProb, Measure.restrict_apply ((hA i).inter (hA j))]
    refine measure_mono_null Set.inter_subset_left
      (volume_eq_zero_of_subset_steinhausSet_compl ((hA i).inter (hA j)) fun x ⟨hi, hj⟩ hxW ↦ ?_)
    exact Set.disjoint_left.mp (hdisj hij)
      (by rw [heqf i]; exact Or.inl ⟨hi, hxW⟩) (by rw [heqf j]; exact Or.inl ⟨hj, hxW⟩)
  have hdisjB : Pairwise (AEDisjoint unitIccProb on B) := fun i j hij ↦ by
    rw [Function.onFun, AEDisjoint, unitIccProb, Measure.restrict_apply ((hB i).inter (hB j))]
    refine measure_mono_null Set.inter_subset_left
      (volume_eq_zero_of_subset_steinhausSet ((hB i).inter (hB j)) fun x ⟨hi, hj⟩ ↦ by
        by_contra hxW
        exact Set.disjoint_left.mp (hdisj hij)
          (by rw [heqf i]; exact Or.inr ⟨hi, hxW⟩) (by rw [heqf j]; exact Or.inr ⟨hj, hxW⟩))
  have heq_U :
      (⋃ n, f n) = ((⋃ n, A n) ∩ steinhausSet) ∪ ((⋃ n, B n) ∩ steinhausSetᶜ) := by
    simpa [heqf] using iUnion_steinhaus_components A B
  rw [steinhausMeasureFn_eq _ (MeasurableSet.iUnion hA) (MeasurableSet.iUnion hB) heq_U,
    measure_iUnion₀ hdisjA (fun n ↦ (hA n).nullMeasurableSet),
    measure_iUnion₀ hdisjB (fun n ↦ (hB n).nullMeasurableSet),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  exact tsum_congr fun n ↦ (steinhausMeasureFn_eq (hf n) (hA n) (hB n) (heqf n)).symm

/-- Probability measure `μ₀` on `(ℝ, steinhausMeasurableSpace)` satisfying
`μ₀ ((A ∩ W) ∪ (B ∩ Wᶜ)) = (1 / 2) * volume (A ∩ [0, 1]) + (1 / 2) * volume (B ∩ [0, 1])`. -/
@[expose] def steinhausProbMeasure : @Measure ℝ steinhausMeasurableSpace :=
  @Measure.ofMeasurable ℝ steinhausMeasurableSpace steinhausMeasureFn
    steinhausMeasureFn_empty steinhausMeasureFn_iUnion

/-- Definitional equality for `steinhausProbMeasure`. -/
lemma steinhausProbMeasure_def :
    steinhausProbMeasure =
      @Measure.ofMeasurable ℝ steinhausMeasurableSpace steinhausMeasureFn
        steinhausMeasureFn_empty steinhausMeasureFn_iUnion := rfl

private lemma steinhausProbMeasure_apply_components {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    steinhausProbMeasure ((A ∩ steinhausSet) ∪ (B ∩ steinhausSetᶜ)) =
      (1 / 2 : ℝ≥0∞) * unitIccProb A + (1 / 2 : ℝ≥0∞) * unitIccProb B := by
  have hs : MeasurableSet[steinhausMeasurableSpace]
      ((A ∩ steinhausSet) ∪ (B ∩ steinhausSetᶜ)) :=
    measurableSet_steinhausMS_iff.mpr ⟨A, B, hA, hB, rfl⟩
  rw [steinhausProbMeasure_def,
    @Measure.ofMeasurable_apply _ steinhausMeasurableSpace _ _ _ _ hs]
  exact steinhausMeasureFn_eq hs hA hB rfl

/-- Exact probability formula `steinhausProbMeasure ((A ∩ W) ∪ (B ∩ Wᶜ))`. -/
theorem steinhausProbMeasure_union_eq {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    steinhausProbMeasure ((A ∩ steinhausSet) ∪ (B ∩ steinhausSetᶜ)) =
      (1 / 2 : ℝ≥0∞) * volume (A ∩ Set.Icc (0 : ℝ) 1) +
        (1 / 2 : ℝ≥0∞) * volume (B ∩ Set.Icc (0 : ℝ) 1) := by
  rw [steinhausProbMeasure_apply_components hA hB, unitIccProb, Measure.restrict_apply hA,
    Measure.restrict_apply hB]

/-- `steinhausProbMeasure` is a probability measure. -/
instance instIsProbabilityMeasureSteinhausProbMeasure :
    @IsProbabilityMeasure ℝ steinhausMeasurableSpace steinhausProbMeasure :=
  ⟨by
    have huniv : (Set.univ : Set ℝ) =
        (Set.univ ∩ steinhausSet) ∪ (Set.univ ∩ steinhausSetᶜ) := by
      ext x; by_cases hx : x ∈ steinhausSet <;> simp
    rw [huniv, steinhausProbMeasure_union_eq MeasurableSet.univ MeasurableSet.univ,
      Set.univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
      ENNReal.add_halves]⟩

/-- `steinhausSet` has measure `1 / 2` under `steinhausProbMeasure`. -/
theorem steinhausProbMeasure_steinhausSet : steinhausProbMeasure steinhausSet = 1 / 2 := by
  have heq : steinhausSet = (Set.univ ∩ steinhausSet) ∪ (∅ ∩ steinhausSetᶜ) := by simp
  rw [heq, steinhausProbMeasure_union_eq MeasurableSet.univ MeasurableSet.empty,
    Set.univ_inter, Set.empty_inter, measure_empty, mul_zero, add_zero, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one, mul_one]

/-! ### Non-Borel Salient Cone and Conditional Expectation Counterexample -/

/-- Unit horizontal circle lifted to height `1` in `ℝ³`:
`γ t = !₂[cos (2π t), sin (2π t), 1]`. -/
@[expose] def circleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 1]

/-- Definitional equality for `circleCurve`. -/
lemma circleCurve_def (t : ℝ) :
    circleCurve t = !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 1] := rfl

private lemma circleCurve_two (t : ℝ) : (circleCurve t).ofLp 2 = 1 := rfl

private def proj2 (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v.ofLp 0, v.ofLp 1]

private lemma proj2_add (u v : EuclideanSpace ℝ (Fin 3)) : proj2 (u + v) = proj2 u + proj2 v := by
  ext i; fin_cases i <;> simp [proj2]

private lemma proj2_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    proj2 (c • v) = c • proj2 v := by
  ext i; fin_cases i <;> simp [proj2]

private lemma norm_proj2 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖proj2 v‖ = Real.sqrt ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) := by
  have hsq : ‖proj2 v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [proj2, Real.norm_eq_abs, sq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_proj2_circleCurve (t : ℝ) : ‖proj2 (circleCurve t)‖ = 1 := by
  rw [norm_proj2, circleCurve_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma circleCurve_eq_iff (t₁ t₂ : ℝ) :
    circleCurve t₁ = circleCurve t₂ ↔ ∃ k : ℤ, t₁ = t₂ + k := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) h
    simp only [circleCurve_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hexp : Complex.exp ((2 * Real.pi * t₁ : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * t₂ : ℝ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, h0, h1]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, Complex.intCast_re,
      Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at him
    exact ⟨k, by nlinarith [Real.pi_pos]⟩
  · rintro ⟨k, rfl⟩
    ext i; fin_cases i
    · change Real.cos (2 * Real.pi * (t₂ + k)) = Real.cos (2 * Real.pi * t₂)
      rw [mul_add, mul_comm (2 * Real.pi) (k : ℝ), Real.cos_add_int_mul_two_pi]
    · change Real.sin (2 * Real.pi * (t₂ + k)) = Real.sin (2 * Real.pi * t₂)
      rw [mul_add, mul_comm (2 * Real.pi) (k : ℝ), Real.sin_add_int_mul_two_pi]
    · rfl

private lemma nonBorelConePred_norm_proj2_le {v : EuclideanSpace ℝ (Fin 3)}
    (hv : (0 < v.ofLp 2 ∧ Real.sqrt ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) < v.ofLp 2) ∨
      v = 0 ∨ ∃ t ∈ steinhausSetᶜ, ∃ c : ℝ, 0 < c ∧ v = c • circleCurve t) :
    0 ≤ v.ofLp 2 ∧ ‖proj2 v‖ ≤ v.ofLp 2 := by
  rcases hv with ⟨hz, hr⟩ | rfl | ⟨t, -, c, hc, rfl⟩
  · exact ⟨hz.le, (norm_proj2 v ▸ hr).le⟩
  · simp [proj2]
  · rw [proj2_smul, norm_smul, Real.norm_of_nonneg hc.le, norm_proj2_circleCurve, mul_one,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, circleCurve_two, mul_one]
    exact ⟨hc.le, le_rfl⟩

private lemma nonBorelConePred_add_strict_left {u v : EuclideanSpace ℝ (Fin 3)}
    (huz : 0 < u.ofLp 2) (hur : Real.sqrt ((u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2) < u.ofLp 2)
    (hv_le : 0 ≤ v.ofLp 2 ∧ ‖proj2 v‖ ≤ v.ofLp 2) :
    0 < (u + v).ofLp 2 ∧
      Real.sqrt (((u + v).ofLp 0) ^ 2 + ((u + v).ofLp 1) ^ 2) < (u + v).ofLp 2 := by
  refine ⟨add_pos_of_pos_of_nonneg huz hv_le.1, ?_⟩
  rw [← norm_proj2, proj2_add]
  calc ‖proj2 u + proj2 v‖
      ≤ ‖proj2 u‖ + ‖proj2 v‖ := norm_add_le _ _
    _ < u.ofLp 2 + v.ofLp 2 := by rw [norm_proj2]; exact add_lt_add_of_lt_of_le hur hv_le.2
    _ = (u + v).ofLp 2 := rfl

private lemma nonBorelConePred_add_rays {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ steinhausSetᶜ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (0 < (c₁ • circleCurve t₁ + c₂ • circleCurve t₂).ofLp 2 ∧
      Real.sqrt (((c₁ • circleCurve t₁ + c₂ • circleCurve t₂).ofLp 0) ^ 2 +
        ((c₁ • circleCurve t₁ + c₂ • circleCurve t₂).ofLp 1) ^ 2) <
        (c₁ • circleCurve t₁ + c₂ • circleCurve t₂).ofLp 2) ∨
      ∃ t ∈ steinhausSetᶜ, ∃ c : ℝ,
        0 < c ∧ c₁ • circleCurve t₁ + c₂ • circleCurve t₂ = c • circleCurve t := by
  have hnorm (t : ℝ) {c : ℝ} (hc : 0 < c) : ‖proj2 (c • circleCurve t)‖ = c := by
    rw [proj2_smul, norm_smul, Real.norm_of_nonneg hc.le, norm_proj2_circleCurve, mul_one]
  have hz_eq : (c₁ • circleCurve t₁ + c₂ • circleCurve t₂).ofLp 2 = c₁ + c₂ := by
    simp [circleCurve_two]
  have htri : ‖proj2 (c₁ • circleCurve t₁ + c₂ • circleCurve t₂)‖ ≤ c₁ + c₂ := by
    rw [proj2_add]; exact (norm_add_le _ _).trans (by rw [hnorm t₁ hc₁, hnorm t₂ hc₂])
  rcases lt_or_eq_of_le htri with hlt | heq
  · left; rw [hz_eq, ← norm_proj2]; exact ⟨add_pos hc₁ hc₂, hlt⟩
  · right
    have hnsq :=
      norm_add_sq_real (proj2 (c₁ • circleCurve t₁)) (proj2 (c₂ • circleCurve t₂))
    rw [← proj2_add, heq, hnorm t₁ hc₁, hnorm t₂ hc₂] at hnsq
    have hinner1 : ⟪proj2 (circleCurve t₁), proj2 (circleCurve t₂)⟫ = 1 := by
      have hsc : ⟪proj2 (c₁ • circleCurve t₁), proj2 (c₂ • circleCurve t₂)⟫ = c₁ * c₂ := by
        linarith
      rw [proj2_smul, proj2_smul, real_inner_smul_left, real_inner_smul_right] at hsc
      exact mul_left_cancel₀ (mul_pos hc₁ hc₂).ne' (by linarith)
    have hp2_eq : proj2 (circleCurve t₁) = proj2 (circleCurve t₂) := by
      have hdiff0 : ‖proj2 (circleCurve t₁) - proj2 (circleCurve t₂)‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_proj2_circleCurve, norm_proj2_circleCurve, hinner1]; ring
      rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hdiff0
    have hcurve_eq : circleCurve t₁ = circleCurve t₂ := by
      ext i; fin_cases i
      · exact congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) hp2_eq
      · exact congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1) hp2_eq
      · exact (circleCurve_two t₁).trans (circleCurve_two t₂).symm
    rw [← hcurve_eq]
    exact ⟨t₁, ht₁, c₁ + c₂, add_pos hc₁ hc₂, (add_smul c₁ c₂ (circleCurve t₁)).symm⟩

/-- Non-Borel pointed convex cone in `ℝ³`: the open circular ice-cream cone together with `{0}`
and the boundary rays through `circleCurve t` for `t ∉ steinhausSet`. -/
@[expose] def nonBorelCone : PointedCone ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {v | (0 < v.ofLp 2 ∧ Real.sqrt ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) < v.ofLp 2) ∨
    v = 0 ∨ ∃ t ∈ steinhausSetᶜ, ∃ c : ℝ, 0 < c ∧ v = c • circleCurve t}
  zero_mem' := Or.inr (Or.inl rfl)
  smul_mem' c {v} hv := by
    rcases eq_or_lt_of_le c.2 with hc0 | hcpos
    · change ((c : ℝ) • v) ∈ {w | _}; rw [← hc0, zero_smul]; exact Or.inr (Or.inl rfl)
    · rcases hv with ⟨hz, hr⟩ | rfl | ⟨t, ht, d, hd, rfl⟩
      · left; refine ⟨mul_pos hcpos hz, ?_⟩
        change Real.sqrt ((((c : ℝ) • v).ofLp 0) ^ 2 + (((c : ℝ) • v).ofLp 1) ^ 2) <
          ((c : ℝ) • v).ofLp 2
        rw [← norm_proj2, proj2_smul, norm_smul, Real.norm_of_nonneg hcpos.le, norm_proj2,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_lt_mul_of_pos_left hr hcpos
      · change ((c : ℝ) • (0 : EuclideanSpace ℝ (Fin 3))) ∈ {w | _}
        rw [smul_zero]; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨t, ht, (c : ℝ) * d, mul_pos hcpos hd,
          smul_smul (c : ℝ) d (circleCurve t)⟩)
  add_mem' {u v} hu hv := by
    rcases hu with ⟨huz, hur⟩ | rfl | ⟨t₁, ht₁, c₁, hc₁, rfl⟩
    · exact Or.inl
        (nonBorelConePred_add_strict_left huz hur (nonBorelConePred_norm_proj2_le hv))
    · simpa using hv
    · rcases hv with ⟨hvz, hvr⟩ | rfl | ⟨t₂, _, c₂, hc₂, rfl⟩
      · rw [add_comm]
        exact Or.inl (nonBorelConePred_add_strict_left hvz hvr
          (nonBorelConePred_norm_proj2_le (Or.inr (Or.inr ⟨t₁, ht₁, c₁, hc₁, rfl⟩))))
      · exact (add_zero (c₁ • circleCurve t₁)).symm ▸ Or.inr (Or.inr ⟨t₁, ht₁, c₁, hc₁, rfl⟩)
      · exact (nonBorelConePred_add_rays ht₁ hc₁ hc₂).elim Or.inl (Or.inr ∘ Or.inr)

/-- Definitional characterization of `nonBorelCone`. -/
lemma nonBorelCone_def :
    (nonBorelCone : Set (EuclideanSpace ℝ (Fin 3))) =
      {v | (0 < v.ofLp 2 ∧ Real.sqrt ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) < v.ofLp 2) ∨
        v = 0 ∨ ∃ t ∈ steinhausSetᶜ, ∃ c : ℝ, 0 < c ∧ v = c • circleCurve t} := rfl

private lemma circleCurve_mem_nonBorelCone_iff (t : ℝ) :
    circleCurve t ∈ nonBorelCone ↔ t ∈ steinhausSetᶜ := by
  refine ⟨fun hv ↦ ?_, fun ht ↦ Or.inr (Or.inr ⟨t, ht, 1, one_pos, (one_smul _ _).symm⟩)⟩
  rcases hv with ⟨_, hr⟩ | h0 | ⟨t', ht', c, hc, hce⟩
  · rw [← norm_proj2, norm_proj2_circleCurve, circleCurve_two] at hr; norm_num at hr
  · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h0
    rw [circleCurve_two, WithLp.ofLp_zero, Pi.zero_apply] at h2; norm_num at h2
  · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hce
    rw [circleCurve_two, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, circleCurve_two,
      mul_one] at h2
    subst h2; rw [one_smul, circleCurve_eq_iff] at hce; obtain ⟨k, rfl⟩ := hce
    rwa [Set.mem_compl_iff, steinhausSet_add_int]

/-- `nonBorelCone` is salient (`C ∩ (-C) = {0}`): no nonzero `v` has both `v ∈ nonBorelCone`
and `-v ∈ nonBorelCone`. -/
theorem nonBorelCone_salient :
    (nonBorelCone : ConvexCone ℝ (EuclideanSpace ℝ (Fin 3))).Salient := by
  intro v hv hne hnv
  have hvpos : 0 < v.ofLp 2 := by
    rcases (hv : v ∈ nonBorelCone) with ⟨hz, _⟩ | rfl | ⟨_, _, c, hc, rfl⟩
    · exact hz
    · exact False.elim (hne rfl)
    · rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, circleCurve_two, mul_one]; exact hc
  have hnv_le := (nonBorelConePred_norm_proj2_le (hnv : -v ∈ nonBorelCone)).1
  simp only [WithLp.ofLp_neg, Pi.neg_apply, Left.nonneg_neg_iff] at hnv_le; linarith

private lemma continuous_circleCurve : Continuous circleCurve :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)

/-- `nonBorelCone` is not Borel measurable in `EuclideanSpace ℝ (Fin 3)`. -/
theorem not_measurableSet_nonBorelCone :
    ¬ MeasurableSet (nonBorelCone : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hC
  have hpre :
      circleCurve ⁻¹' (nonBorelCone : Set (EuclideanSpace ℝ (Fin 3))) = steinhausSetᶜ := by
    ext t; exact circleCurve_mem_nonBorelCone_iff t
  exact not_measurableSet_steinhausSet
    (by simpa [hpre] using (hC.preimage continuous_circleCurve.measurable).compl)

/-- Bounded `steinhausMeasurableSpace`-measurable map `Z t = 0` on `W` and `2 • γ t` on
`Wᶜ`. -/
@[expose] def erratum1bZ : ℝ → EuclideanSpace ℝ (Fin 3) :=
  steinhausSetᶜ.indicator (fun t ↦ (2 : ℝ) • circleCurve t)

/-- Definitional equality for `erratum1bZ`. -/
lemma erratum1bZ_def :
    erratum1bZ = steinhausSetᶜ.indicator (fun t ↦ (2 : ℝ) • circleCurve t) := rfl

private lemma norm_circleCurve (t : ℝ) : ‖circleCurve t‖ ≤ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  change √(|Real.cos (2 * Real.pi * t)| ^ 2 +
    |Real.sin (2 * Real.pi * t)| ^ 2 + |(1 : ℝ)| ^ 2) ≤ 2
  rw [sq_abs, sq_abs, sq_abs, one_pow,
    show Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2 + 1 = 2 by
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma steinhausProbMeasure_trim_eq :
    steinhausProbMeasure.trim borel_le_steinhausMeasurableSpace = unitIccProb := by
  ext A hA
  rw [trim_measurableSet_eq borel_le_steinhausMeasurableSpace hA]
  have hsplit : A = (A ∩ steinhausSet) ∪ (A ∩ steinhausSetᶜ) := by
    ext x; by_cases hx : x ∈ steinhausSet <;> simp
  conv_lhs => rw [hsplit]
  rw [steinhausProbMeasure_apply_components hA hA, ← mul_add, ← two_mul, ← mul_assoc, one_div,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private lemma steinhausProbMeasure_restrict_compl_trim_eq :
    (steinhausProbMeasure.restrict steinhausSetᶜ).trim borel_le_steinhausMeasurableSpace =
      (1 / 2 : ℝ≥0∞) • unitIccProb := by
  ext A hA
  rw [trim_measurableSet_eq borel_le_steinhausMeasurableSpace hA,
    Measure.restrict_apply (borel_le_steinhausMeasurableSpace A hA)]
  have hcomp : A ∩ steinhausSetᶜ = (∅ ∩ steinhausSet) ∪ (A ∩ steinhausSetᶜ) := by simp
  rw [hcomp, steinhausProbMeasure_apply_components MeasurableSet.empty hA, measure_empty,
    mul_zero, zero_add, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- **Erratum 1b (`lemma:order_exp`, l. 501, `Q = P`)**:
Even on the same probability space `(ℝ, steinhausMeasurableSpace, steinhausProbMeasure)`
(`Q = P`), taking the non-Borel salient pointed cone `nonBorelCone` and
`borel ℝ ≤ steinhausMeasurableSpace`, the bounded integrable `erratum1bZ` takes values in
`nonBorelCone` everywhere, yet its conditional expectation
`steinhausProbMeasure[erratum1bZ | borel ℝ]` equals `circleCurve` a.e. and exits
`nonBorelCone` on a set of measure `1 / 2`. -/
theorem erratum1b_nonBorel_cone_counterexample :
    StronglyMeasurable[steinhausMeasurableSpace] erratum1bZ ∧
      Integrable erratum1bZ steinhausProbMeasure ∧
      (∀ t, erratum1bZ t ∈ nonBorelCone) ∧
      steinhausProbMeasure[erratum1bZ | (inferInstance : MeasurableSpace ℝ)]
          =ᵐ[steinhausProbMeasure] circleCurve ∧
      steinhausProbMeasure
        {t | steinhausProbMeasure[erratum1bZ | (inferInstance : MeasurableSpace ℝ)] t ∉
          nonBorelCone} = 1 / 2 ∧
      ¬ (∀ᵐ t ∂steinhausProbMeasure,
        steinhausProbMeasure[erratum1bZ | (inferInstance : MeasurableSpace ℝ)] t ∈
          nonBorelCone) := by
  let mB : MeasurableSpace ℝ := inferInstance
  let hm := borel_le_steinhausMeasurableSpace
  have hγ_smB : StronglyMeasurable[mB] circleCurve := continuous_circleCurve.stronglyMeasurable
  have hγ_smΩ : StronglyMeasurable[steinhausMeasurableSpace] circleCurve := hγ_smB.mono hm
  have hZ_smΩ : StronglyMeasurable[steinhausMeasurableSpace] erratum1bZ :=
    erratum1bZ_def ▸ (hγ_smΩ.const_smul (2 : ℝ)).indicator measurableSet_steinhausSet.compl
  have hZ_int : Integrable erratum1bZ steinhausProbMeasure :=
    Integrable.of_bound hZ_smΩ.aestronglyMeasurable 4 (Eventually.of_forall fun t ↦ by
      rw [erratum1bZ_def]; refine (norm_indicator_le_norm_self _ t).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_circleCurve t])
  have hZ_cone : ∀ t, erratum1bZ t ∈ nonBorelCone := fun t ↦ by
    by_cases ht : t ∈ steinhausSet
    · rw [erratum1bZ_def, Set.indicator_of_notMem (by simp [ht])]; exact nonBorelCone.zero_mem
    · rw [erratum1bZ_def, Set.indicator_of_mem ht]
      exact nonBorelCone.smul_mem (by norm_num) ((circleCurve_mem_nonBorelCone_iff t).mpr ht)
  have hγ_int : Integrable circleCurve steinhausProbMeasure :=
    Integrable.of_bound hγ_smΩ.aestronglyMeasurable 2 (Eventually.of_forall norm_circleCurve)
  have hce : circleCurve =ᵐ[steinhausProbMeasure] steinhausProbMeasure[erratum1bZ | mB] := by
    have : SigmaFinite (steinhausProbMeasure.trim hm) := by
      rw [steinhausProbMeasure_trim_eq]
      have : IsFiniteMeasure unitIccProb := ⟨by
        rw [unitIccProb, Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
      infer_instance
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hZ_int
      (fun A _ _ ↦ hγ_int.integrableOn) (fun A hA _ ↦ ?_) hγ_smB.aestronglyMeasurable
    have hAΩ : MeasurableSet[steinhausMeasurableSpace] A := hm A hA
    have heq_ind : A.indicator (steinhausSetᶜ.indicator fun t ↦ (2 : ℝ) • circleCurve t) =
        steinhausSetᶜ.indicator (A.indicator ((2 : ℝ) • circleCurve)) := by
      ext t; by_cases h1 : t ∈ A <;> by_cases h2 : t ∈ steinhausSetᶜ <;> simp [h1, h2]
    calc ∫ t in A, circleCurve t ∂steinhausProbMeasure
        = ∫ t in A, circleCurve t ∂unitIccProb := by
            rw [← integral_indicator hAΩ, integral_trim hm (hγ_smB.indicator hA),
              steinhausProbMeasure_trim_eq, integral_indicator hA]
      _ = ∫ t in A, erratum1bZ t ∂steinhausProbMeasure := by
            symm
            rw [erratum1bZ_def, ← integral_indicator hAΩ, heq_ind,
              integral_indicator measurableSet_steinhausSet.compl,
              integral_trim hm ((hγ_smB.const_smul (2 : ℝ)).indicator hA),
              steinhausProbMeasure_restrict_compl_trim_eq, integral_smul_measure,
              ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, integral_indicator hA]
            simp_rw [Pi.smul_apply]; rw [integral_smul, smul_smul]; norm_num
  let ce := steinhausProbMeasure[erratum1bZ | mB]
  let S : Set ℝ := {t | ce t = circleCurve t}
  have hS_null : steinhausProbMeasure Sᶜ = 0 := by
    simpa [S, Set.compl_ofPred] using ae_iff.mp hce.symm
  have hsub1 : steinhausSet \ Sᶜ ⊆ {t | ce t ∉ nonBorelCone} := fun t ⟨htW, htS⟩ hmem ↦ by
    rw [not_not.mp htS, circleCurve_mem_nonBorelCone_iff] at hmem; exact hmem htW
  have hsub2 : {t | ce t ∉ nonBorelCone} ⊆ steinhausSet ∪ Sᶜ := fun t ht ↦ by
    by_cases htW : t ∈ steinhausSet
    · exact Or.inl htW
    · exact Or.inr fun htc ↦ ht (by rw [htc, circleCurve_mem_nonBorelCone_iff]; exact htW)
  have hmeas_eq : steinhausProbMeasure {t | ce t ∉ nonBorelCone} = 1 / 2 := by
    refine le_antisymm
      (((measure_mono hsub2).trans (measure_union_le _ _)).trans
        (by rw [steinhausProbMeasure_steinhausSet, hS_null, add_zero])) ?_
    rw [← steinhausProbMeasure_steinhausSet]
    have hcov : steinhausSet ⊆ (steinhausSet \ Sᶜ) ∪ Sᶜ := fun t ht ↦ by
      by_cases h : t ∈ Sᶜ <;> [exact Or.inr h; exact Or.inl ⟨ht, h⟩]
    exact (measure_mono hcov).trans
      ((measure_union_le _ _).trans (by rw [hS_null, add_zero]; exact measure_mono hsub1))
  have hnot_ae : ¬ (∀ᵐ t ∂steinhausProbMeasure, ce t ∈ nonBorelCone) := fun h ↦ by
    rw [ae_iff] at h; rw [h, one_div, eq_comm, ENNReal.inv_eq_zero] at hmeas_eq
    exact ENNReal.ofNat_ne_top hmeas_eq
  exact ⟨hZ_smΩ, hZ_int, hZ_cone, hce.symm, hmeas_eq, hnot_ae⟩

end Papers.arxiv_2407_00266
