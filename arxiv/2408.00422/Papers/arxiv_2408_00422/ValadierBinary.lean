module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v2),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_00422.Valadier

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Closedness and Deterministic Step-Graph Recovery for Binary Young Measures

This module establishes two core properties of binary Young measures `IsBinaryYoungMeasure ν`
(Young measures supported almost everywhere on `{-1, 1}`):

1. **Weak-$*$ / narrow closedness**: `IsBinaryYoungMeasure` is closed in both
   `YoungMeasureSpace ℝ unitMeasure` and `BoundedYoungMeasure ℝ unitMeasure R`.
2. **Deterministic binary recovery**: every binary Young measure is the narrow limit of Dirac
   Young measures of binary step graph functions `stepGraphFunction (m n) (u n)`
   (`IsBinaryGraphFn (u n)`) along any sequence `m n → ∞`, as used in Sections 5.2 and 6.1.2 of
   Zhang--Scott--Du--Porter (`arXiv:2408.00422v2`).

## Main declarations

- `Papers.arxiv_2408_00422.binaryTestBCF`: bounded continuous test function
  `t ↦ min 1 |t ^ 2 - 1|` vanishing precisely on `{-1, 1}`.
- `Papers.arxiv_2408_00422.isBinaryYoungMeasure_iff_integral_eq_zero`: integral characterization
  of binary Young measures.
- `Papers.arxiv_2408_00422.isClosed_isBinaryYoungMeasure`,
  `Papers.arxiv_2408_00422.isClosed_isBinaryYoungMeasure_bounded`: closedness of the binary
  locus in `YoungMeasureSpace ℝ unitMeasure` and `BoundedYoungMeasure ℝ unitMeasure R`.
- `Papers.arxiv_2408_00422.exists_binary_stepGraphFunction_tendstoNarrowly`: deterministic
  binary step-graph recovery sequence for `IsBinaryYoungMeasure ν`.
- `Papers.arxiv_2408_00422.exists_binary_stepGraphFunction_tendsto_boundedYoungMeasure`:
  topological convergence version in `BoundedYoungMeasure ℝ unitMeasure R` (`1 ≤ R`).

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v2`), Sections 5.2, 6.1.2, and
6.3 (closedness of `\mathcal{Y}^b`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2408_00422

section BinaryClosedness

/-- Nonnegative bounded continuous test function `t ↦ min 1 |t ^ 2 - 1|`, taking values in `[0, 1]`
and vanishing if and only if `t = 1 ∨ t = -1`. -/
noncomputable def binaryTestBCF : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ ↦ min (1 : ℝ) |t ^ 2 - 1|)
    (continuous_const.min ((continuous_id.pow 2).sub continuous_const).abs)
    1 fun t ↦ by
      have h0 : 0 ≤ min (1 : ℝ) |t ^ 2 - 1| := le_min zero_le_one (abs_nonneg _)
      have h1 : min (1 : ℝ) |t ^ 2 - 1| ≤ 1 := min_le_left _ _
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1

/-- Pointwise evaluation of `binaryTestBCF`. -/
@[simp]
theorem binaryTestBCF_apply (t : ℝ) : binaryTestBCF t = min (1 : ℝ) |t ^ 2 - 1| := rfl

/-- `binaryTestBCF` is everywhere nonnegative. -/
theorem binaryTestBCF_nonneg (t : ℝ) : 0 ≤ binaryTestBCF t :=
  le_min zero_le_one (abs_nonneg _)

/-- `binaryTestBCF t = 0` if and only if `t = 1` or `t = -1`. -/
theorem binaryTestBCF_eq_zero_iff {t : ℝ} : binaryTestBCF t = 0 ↔ t = 1 ∨ t = -1 := by
  rw [binaryTestBCF_apply]
  rcases le_total (1 : ℝ) |t ^ 2 - 1| with h1 | h1
  · rw [min_eq_left h1]
    constructor
    · intro h
      norm_num at h
    · rintro (rfl | rfl) <;> norm_num at h1
  · rw [min_eq_right h1]
    exact ⟨fun h ↦ sq_eq_one_iff.mp (sub_eq_zero.mp (abs_eq_zero.mp h)),
      fun ht ↦ by rcases ht with rfl | rfl <;> norm_num⟩

private lemma integrable_youngPairing_binaryTestBCF {ν : ℝ → Measure ℝ}
    (hν : IsYoungMeasure ν) :
    Integrable (fun x ↦ youngPairing (ν x) binaryTestBCF) unitMeasure := by
  refine Integrable.of_bound
    (hν.stronglyMeasurable_youngPairing binaryTestBCF.continuous.stronglyMeasurable
      |>.aestronglyMeasurable) ‖binaryTestBCF‖ (.of_forall fun x ↦ ?_)
  have := hν.isProbabilityMeasure x
  rw [Real.norm_eq_abs]
  exact abs_youngPairing_boundedContinuousFunction_le (ν x) binaryTestBCF

/-- A Young measure `ν` is binary if and only if its spatial integral against `binaryTestBCF`
vanishes. -/
theorem isBinaryYoungMeasure_iff_integral_eq_zero {ν : ℝ → Measure ℝ} (hν : IsYoungMeasure ν) :
    IsBinaryYoungMeasure ν ↔ ∫ x, youngPairing (ν x) binaryTestBCF * 1 ∂unitMeasure = 0 := by
  have hint := integrable_youngPairing_binaryTestBCF hν
  have hnn : ∀ x, 0 ≤ youngPairing (ν x) binaryTestBCF := fun x ↦ by
    rw [youngPairing_apply]
    exact integral_nonneg binaryTestBCF_nonneg
  constructor
  · intro hbin
    have hae : (fun x ↦ youngPairing (ν x) binaryTestBCF * 1) =ᵐ[unitMeasure] 0 := by
      filter_upwards [hbin.2] with x hx
      have hsupp : ∀ᵐ t ∂(ν x), t = 1 ∨ t = -1 := by
        rw [ae_iff]
        convert hx using 2
        ext t
        simp [or_comm]
      have hzero : (fun t ↦ binaryTestBCF t) =ᵐ[ν x] 0 :=
        hsupp.mono fun t ht ↦ binaryTestBCF_eq_zero_iff.mpr ht
      simp only [Pi.zero_apply, mul_one, youngPairing_apply]
      rw [integral_congr_ae hzero]
      simp
    rw [integral_congr_ae hae]
    simp
  · intro h0
    refine ⟨hν, ?_⟩
    simp only [mul_one] at h0
    have hae : (fun x ↦ youngPairing (ν x) binaryTestBCF) =ᵐ[unitMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn hint).mp h0
    refine hae.mono fun x hx ↦ ?_
    have := hν.isProbabilityMeasure x
    have hbin_ae : (fun t ↦ binaryTestBCF t) =ᵐ[ν x] 0 :=
      (integral_eq_zero_iff_of_nonneg binaryTestBCF_nonneg
        (binaryTestBCF.integrable (ν x))).mp hx
    change ∀ᵐ t ∂(ν x), binaryTestBCF t = 0 at hbin_ae
    rw [ae_iff] at hbin_ae
    convert hbin_ae using 2
    ext t
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
      Set.mem_ofPred_eq, binaryTestBCF_eq_zero_iff]
    tauto

/-- The set of binary Young measures is closed in `YoungMeasureSpace ℝ unitMeasure`. -/
theorem isClosed_isBinaryYoungMeasure :
    IsClosed {ν : YoungMeasureSpace ℝ unitMeasure | IsBinaryYoungMeasure ν.toFun} := by
  have hset : {ν : YoungMeasureSpace ℝ unitMeasure | IsBinaryYoungMeasure ν.toFun} =
      (fun ν : YoungMeasureSpace ℝ unitMeasure ↦
        youngMeasurePairingMap unitMeasure ν (binaryTestBCF, ⟨fun _ ↦ 1, integrable_const 1⟩)) ⁻¹'
        ({0} : Set ℝ) := by
    ext ν
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact isBinaryYoungMeasure_iff_integral_eq_zero ν.isYoung
  rw [hset]
  exact isClosed_singleton.preimage
    ((continuous_apply (binaryTestBCF, ⟨fun _ ↦ 1, integrable_const 1⟩)).comp
      (continuous_induced_dom (f := youngMeasurePairingMap unitMeasure)))

/-- The set of binary Young measures is closed in `BoundedYoungMeasure ℝ unitMeasure R`. -/
theorem isClosed_isBinaryYoungMeasure_bounded (R : ℝ) :
    IsClosed {ν : BoundedYoungMeasure ℝ unitMeasure R | IsBinaryYoungMeasure ν.toFun} := by
  have hset : {ν : BoundedYoungMeasure ℝ unitMeasure R | IsBinaryYoungMeasure ν.toFun} =
      BoundedYoungMeasure.toYoungMeasureSpace ⁻¹'
        {η : YoungMeasureSpace ℝ unitMeasure | IsBinaryYoungMeasure η.toFun} := rfl
  rw [hset]
  exact isClosed_isBinaryYoungMeasure.preimage BoundedYoungMeasure.continuous_toYoungMeasureSpace

end BinaryClosedness

section BinaryMacroBlocks

private def binMacroStart (M n p : ℕ) : ℕ := (p * n) / M

private def binMacroLen (M n : ℕ) (p : Fin M) : ℕ :=
  binMacroStart M n (p.val + 1) - binMacroStart M n p.val

private def binMacroBlock (M n : ℕ) (p : Fin M) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    binMacroStart M n p.val ≤ i.val ∧ i.val < binMacroStart M n (p.val + 1)

private lemma binMacroStart_mono {M n a b : ℕ} (hab : a ≤ b) :
    binMacroStart M n a ≤ binMacroStart M n b :=
  Nat.div_le_div_right (Nat.mul_le_mul_right n hab)

private lemma exists_unique_binMacroBlock {M n : ℕ} (hM : 0 < M) (i : Fin n) :
    ∃! p : Fin M, i ∈ binMacroBlock M n p := by
  have hrec : ∀ m : ℕ, m ≤ M → i.val < binMacroStart M n m →
      ∃ p : ℕ, p < m ∧ binMacroStart M n p ≤ i.val ∧ i.val < binMacroStart M n (p + 1) := by
    intro m
    induction m with
    | zero =>
      intro _ hi
      simp [binMacroStart] at hi
    | succ m ih =>
      intro hm hi
      by_cases hlt : i.val < binMacroStart M n m
      · obtain ⟨p, hpm, h1, h2⟩ := ih (Nat.le_of_succ_le hm) hlt
        exact ⟨p, Nat.lt_succ_of_lt hpm, h1, h2⟩
      · exact ⟨m, Nat.lt_succ_self m, not_lt.mp hlt, hi⟩
  have htop : i.val < binMacroStart M n M := by
    simp [binMacroStart, Nat.mul_div_right _ hM]
  obtain ⟨p, hpM, hp1, hp2⟩ := hrec M le_rfl htop
  refine ⟨⟨p, hpM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hp2⟩, ?_⟩
  intro q hq
  obtain ⟨hq1, hq2⟩ := (Finset.mem_filter.mp hq).2
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := binMacroStart_mono (M := M) (n := n) (Nat.succ_le_of_lt h)
    linarith
  · have := binMacroStart_mono (M := M) (n := n) (Nat.succ_le_of_lt h)
    linarith

private noncomputable def binMacroBlockOf {M n : ℕ} (hM : 0 < M) (i : Fin n) : Fin M :=
  Classical.choose (exists_unique_binMacroBlock hM i).exists

private lemma mem_binMacroBlockOf {M n : ℕ} (hM : 0 < M) (i : Fin n) :
    i ∈ binMacroBlock M n (binMacroBlockOf hM i) :=
  Classical.choose_spec (exists_unique_binMacroBlock hM i).exists

private lemma binMacroBlockOf_eq_iff {M n : ℕ} (hM : 0 < M) {i : Fin n} {p : Fin M} :
    binMacroBlockOf hM i = p ↔ i ∈ binMacroBlock M n p :=
  ⟨fun h ↦ h ▸ mem_binMacroBlockOf hM i,
    fun h ↦ (exists_unique_binMacroBlock hM i).unique (mem_binMacroBlockOf hM i) h⟩

private lemma binMacroLen_sub_div_abs_le {M n : ℕ} (hM : 0 < M) (p : Fin M) :
    |(binMacroLen M n p : ℝ) - (n : ℝ) / (M : ℝ)| ≤ 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hle : binMacroStart M n p.val ≤ binMacroStart M n (p.val + 1) :=
    binMacroStart_mono (Nat.le_succ p.val)
  have hcast : (binMacroLen M n p : ℝ) =
      (binMacroStart M n (p.val + 1) : ℝ) - (binMacroStart M n p.val : ℝ) := by
    rw [binMacroLen, Nat.cast_sub hle]
  have hb : ∀ q : ℕ, (q * n : ℝ) / (M : ℝ) - 1 < (binMacroStart M n q : ℝ) ∧
      (binMacroStart M n q : ℝ) ≤ (q * n : ℝ) / (M : ℝ) := fun q ↦ by
    have h1 : binMacroStart M n q * M ≤ q * n := Nat.div_mul_le_self (q * n) M
    have h2 : q * n < (binMacroStart M n q + 1) * M := by
      have hdm := Nat.div_add_mod (q * n) M
      have hm := Nat.mod_lt (q * n) hM
      have hmq : binMacroStart M n q = q * n / M := rfl
      rw [hmq]
      nlinarith
    have h1r : (binMacroStart M n q : ℝ) * (M : ℝ) ≤ (q : ℝ) * (n : ℝ) := by exact_mod_cast h1
    have h2r : (q : ℝ) * (n : ℝ) < ((binMacroStart M n q : ℝ) + 1) * (M : ℝ) := by
      exact_mod_cast h2
    exact ⟨by rw [div_sub_one hM_pos.ne', div_lt_iff₀ hM_pos]; linarith,
      (le_div_iff₀ hM_pos).mpr h1r⟩
  obtain ⟨ha1, ha2⟩ := hb p.val
  obtain ⟨hb1, hb2⟩ := hb (p.val + 1)
  push_cast at hb1 hb2
  have heq : ((p.val : ℝ) + 1) * (n : ℝ) / (M : ℝ) - (p.val : ℝ) * (n : ℝ) / (M : ℝ) =
      (n : ℝ) / (M : ℝ) := by ring
  rw [hcast, abs_le]
  constructor <;> linarith

private lemma stepInterval_bounds {m : ℕ} (k : Fin m) {x : ℝ} (hx : x ∈ stepInterval m k) :
    (k.val : ℝ) / (m : ℝ) ≤ x ∧ x < ((k.val : ℝ) + 1) / (m : ℝ) := by
  rw [stepInterval_def] at hx
  split_ifs at hx with hk0
  · rw [hk0, Nat.cast_zero, zero_div, zero_add, one_div]
    rw [one_div] at hx
    exact ⟨hx.1.le, hx.2⟩
  · exact hx

private lemma unitMeasure_symmDiff_binMacroUnion_le {M n : ℕ} (hM : 0 < M) (hn : 0 < n)
    (p : Fin M) :
    unitMeasure (symmDiff (stepInterval M p) (⋃ i ∈ binMacroBlock M n p, stepInterval n i)) ≤
      ENNReal.ofReal (2 / (n : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let U : Set ℝ := ⋃ i ∈ binMacroBlock M n p, stepInterval n i
  have hstart_le : ∀ q : ℕ, (q : ℝ) / (M : ℝ) - 1 / (n : ℝ) <
      (binMacroStart M n q : ℝ) / (n : ℝ) ∧
      (binMacroStart M n q : ℝ) / (n : ℝ) ≤ (q : ℝ) / (M : ℝ) := fun q ↦ by
    have h1 : binMacroStart M n q * M ≤ q * n := Nat.div_mul_le_self (q * n) M
    have h2 : q * n < (binMacroStart M n q + 1) * M := by
      have hdm := Nat.div_add_mod (q * n) M
      have hm := Nat.mod_lt (q * n) hM
      have hmq : binMacroStart M n q = q * n / M := rfl
      rw [hmq]
      nlinarith
    have h1r : (binMacroStart M n q : ℝ) * (M : ℝ) ≤ (q : ℝ) * (n : ℝ) := by exact_mod_cast h1
    have h2r : (q : ℝ) * (n : ℝ) < ((binMacroStart M n q : ℝ) + 1) * (M : ℝ) := by
      exact_mod_cast h2
    exact ⟨by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hM_pos]
      have hlt : (q : ℝ) < (binMacroStart M n q : ℝ) * (M : ℝ) / (n : ℝ) + (M : ℝ) / (n : ℝ) := by
        rw [← add_div, lt_div_iff₀ hn_pos]; linarith
      linarith [show ((binMacroStart M n q : ℝ) / (n : ℝ) + 1 / (n : ℝ)) * (M : ℝ) =
        (binMacroStart M n q : ℝ) * (M : ℝ) / (n : ℝ) + (M : ℝ) / (n : ℝ) by ring],
      (div_le_div_iff₀ hn_pos hM_pos).mpr h1r⟩
  obtain ⟨hs0_lo, hs0_hi⟩ := hstart_le p.val
  obtain ⟨hs1_lo, hs1_hi⟩ := hstart_le (p.val + 1)
  push_cast at hs1_lo hs1_hi
  have hsub : symmDiff (stepInterval M p) U ∩ unitOpenInterval ⊆
      Set.Icc ((p.val : ℝ) / (M : ℝ) - 1 / (n : ℝ)) ((p.val : ℝ) / (M : ℝ)) ∪
        Set.Icc (((p.val : ℝ) + 1) / (M : ℝ) - 1 / (n : ℝ))
          (((p.val : ℝ) + 1) / (M : ℝ)) := by
    intro x ⟨hsd, hx01⟩
    have hx_mem := hx01
    rw [← iUnion_stepInterval_eq_unitOpenInterval hn, Set.mem_iUnion] at hx_mem
    obtain ⟨i, hxi⟩ := hx_mem
    obtain ⟨hi_lo, hi_hi⟩ := stepInterval_bounds i hxi
    rcases hsd with ⟨hxM, hxU⟩ | ⟨hxU, hxM⟩
    · obtain ⟨hp_lo, hp_hi⟩ := stepInterval_bounds p hxM
      have hi_not : ¬(binMacroStart M n p.val ≤ i.val ∧ i.val < binMacroStart M n (p.val + 1)) :=
        fun hmem ↦ hxU (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩) hxi)
      rcases lt_or_ge i.val (binMacroStart M n p.val) with hilt | hige
      · have hilt1 : (i.val : ℝ) + 1 ≤ (binMacroStart M n p.val : ℝ) := by exact_mod_cast hilt
        have hxlt : x < (p.val : ℝ) / (M : ℝ) :=
          hi_hi.trans_le ((div_le_div_of_nonneg_right hilt1 hn_pos.le).trans hs0_hi)
        exact False.elim (hxlt.not_ge hp_lo)
      · have hge' : binMacroStart M n (p.val + 1) ≤ i.val := by omega
        have hger : (binMacroStart M n (p.val + 1) : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hge'
        have hxge : ((p.val : ℝ) + 1) / (M : ℝ) - 1 / (n : ℝ) < x :=
          hs1_lo.trans_le ((div_le_div_of_nonneg_right hger hn_pos.le).trans hi_lo)
        exact Or.inr ⟨hxge.le, hp_hi.le⟩
    · rcases Set.mem_iUnion₂.mp hxU with ⟨j, hj, hxj⟩
      obtain ⟨hj_lo, hj_hi⟩ := stepInterval_bounds j hxj
      obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
      have hj1r : (binMacroStart M n p.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj1
      have hj2r : ((j.val : ℝ) + 1) ≤ (binMacroStart M n (p.val + 1) : ℝ) := by
        exact_mod_cast hj2
      have hx_lo : (p.val : ℝ) / (M : ℝ) - 1 / (n : ℝ) < x :=
        hs0_lo.trans_le ((div_le_div_of_nonneg_right hj1r hn_pos.le).trans hj_lo)
      have hx_hi : x < ((p.val : ℝ) + 1) / (M : ℝ) :=
        hj_hi.trans_le ((div_le_div_of_nonneg_right hj2r hn_pos.le).trans hs1_hi)
      have hx_lt_p : x < (p.val : ℝ) / (M : ℝ) := by
        by_contra! hp_lo
        apply hxM
        rw [stepInterval_def]
        split_ifs with hp0
        · exact ⟨hx01.1, by simpa [hp0] using hx_hi⟩
        · exact ⟨hp_lo, hx_hi⟩
      exact Or.inl ⟨hx_lo.le, hx_lt_p.le⟩
  have h1 : unitMeasure (symmDiff (stepInterval M p) U) =
      volume (symmDiff (stepInterval M p) U ∩ unitOpenInterval) := by
    rw [unitMeasure_def, unitOpenInterval_def, Measure.restrict_apply' measurableSet_Ioo]
  rw [h1]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc]
  have heq1 : (p.val : ℝ) / (M : ℝ) - ((p.val : ℝ) / (M : ℝ) - 1 / (n : ℝ)) = 1 / (n : ℝ) := by
    ring
  have heq2 : ((p.val : ℝ) + 1) / (M : ℝ) - (((p.val : ℝ) + 1) / (M : ℝ) - 1 / (n : ℝ)) =
      1 / (n : ℝ) := by
    ring
  rw [heq1, heq2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

end BinaryMacroBlocks

section BinaryRecovery

private lemma log8_tendsto_atTop_bin {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ Nat.log 8 (m n)) atTop atTop := by
  rw [tendsto_atTop_atTop] at hm_top ⊢
  intro K
  obtain ⟨N, hN⟩ := hm_top (8 ^ K)
  exact ⟨N, fun n hn ↦ Nat.le_log_of_pow_le (by decide) (hN n hn)⟩

private lemma youngPairing_binary_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ ({-1, 1} : Set ℝ)ᶜ = 0) (f : ℝ →ᵇ ℝ) :
    youngPairing μ f = (μ ({1} : Set ℝ)).toReal * f 1 + (μ ({-1} : Set ℝ)).toReal * f (-1) ∧
      (μ ({1} : Set ℝ)).toReal + (μ ({-1} : Set ℝ)).toReal = 1 := by
  have hpair : ({1} : Set ℝ) ∪ ({-1} : Set ℝ) = ({-1, 1} : Set ℝ) := by
    ext t; simp [or_comm]
  have hdisj : Disjoint ({1} : Set ℝ) ({-1} : Set ℝ) :=
    Set.disjoint_singleton.mpr (by norm_num)
  have hcompl_null : ∀ᵐ t ∂μ, t ∈ ({-1, 1} : Set ℝ) := by rwa [ae_iff]
  have hp_meas : μ ({-1, 1} : Set ℝ) = 1 := by
    have hadd := measure_add_measure_compl (μ := μ)
      (by measurability : MeasurableSet ({-1, 1} : Set ℝ))
    rwa [hμ, add_zero, measure_univ] at hadd
  have hunion : μ ({-1, 1} : Set ℝ) = μ ({1} : Set ℝ) + μ ({-1} : Set ℝ) := by
    rw [← hpair]
    exact measure_union hdisj (measurableSet_singleton _)
  have hsum : (μ ({1} : Set ℝ)).toReal + (μ ({-1} : Set ℝ)).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← hunion, hp_meas,
      ENNReal.toReal_one]
  refine ⟨?_, hsum⟩
  rw [youngPairing_apply]
  have h1 : ∫ t, f t ∂μ = ∫ t in ({-1, 1} : Set ℝ), f t ∂μ := by
    rw [← integral_indicator (by measurability)]
    exact integral_congr_ae (hcompl_null.mono fun t ht ↦ by simp [ht])
  rw [h1, ← hpair, setIntegral_union hdisj (measurableSet_singleton _)
    (f.integrable μ).integrableOn (f.integrable μ).integrableOn]
  have hsing : ∀ c : ℝ, ∫ t in ({c} : Set ℝ), f t ∂μ = (μ ({c} : Set ℝ)).toReal * f c := fun c ↦ by
    have hconst : ∫ t in ({c} : Set ℝ), f t ∂μ = ∫ _t in ({c} : Set ℝ), f c ∂μ :=
      setIntegral_congr_fun (measurableSet_singleton c) fun t ht ↦ by
        rw [Set.mem_singleton_iff.mp ht]
    rw [hconst, setIntegral_const, smul_eq_mul, measureReal_def]
  rw [hsing 1, hsing (-1)]

private lemma integral_unitMeasure_eq_sum_stepInterval_bin {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ}
    (hg : ∀ i : Fin n, IntegrableOn g (stepInterval n i) unitMeasure) :
    ∫ x, g x ∂unitMeasure = ∑ i : Fin n, ∫ x in stepInterval n i, g x ∂unitMeasure := by
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin n)), stepInterval n i) = unitOpenInterval := by
    simpa using iUnion_stepInterval_eq_unitOpenInterval hn
  have h1 : ∫ x, g x ∂unitMeasure = ∫ x in unitOpenInterval, g x ∂unitMeasure := by
    rw [unitMeasure_def, unitOpenInterval_def, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_self]
  rw [h1, ← hunion]
  exact integral_biUnion_finset Finset.univ (fun i _ ↦ measurableSet_stepInterval n i)
    (fun i _ j _ hij ↦ pairwise_disjoint_stepInterval n hij) (fun i _ ↦ hg i)

private lemma setIntegral_macroUnion_binary {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (cOne : Fin M → ℕ) (hc_le : ∀ p, cOne p ≤ binMacroLen M m p) (f : ℝ →ᵇ ℝ) (p : Fin M) :
    let u : Fin m → ℝ := fun i ↦
      let p' := binMacroBlockOf hM i
      if i.val - binMacroStart M m p'.val < cOne p' then 1 else -1
    ∫ x in ⋃ i ∈ binMacroBlock M m p, stepInterval m i,
        f (stepGraphFunction m u x) ∂unitMeasure =
      (1 / (m : ℝ)) * ((cOne p : ℝ) * f 1 +
        ((binMacroLen M m p - cOne p : ℕ) : ℝ) * f (-1)) := by
  intro u
  have hint_m : ∀ i ∈ binMacroBlock M m p,
      IntegrableOn (fun x ↦ f (stepGraphFunction m u x)) (stepInterval m i) unitMeasure :=
    fun i _ ↦ Integrable.integrableOn <|
      Integrable.of_bound (f.continuous.measurable.comp (measurable_stepGraphFunction m u)
        |>.aestronglyMeasurable) ‖f‖ (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact f.norm_coe_le_norm _)
  rw [integral_biUnion_finset (binMacroBlock M m p) (fun i _ ↦ measurableSet_stepInterval m i)
    (fun i _ j _ hij ↦ pairwise_disjoint_stepInterval m hij) hint_m]
  have hterm : ∀ i ∈ binMacroBlock M m p,
      ∫ x in stepInterval m i, f (stepGraphFunction m u x) ∂unitMeasure =
        (1 / (m : ℝ)) * f (u i) := fun i _ ↦ by
    have hconst : (fun x ↦ f (stepGraphFunction m u x)) =ᵐ[unitMeasure.restrict (stepInterval m i)]
        fun _ ↦ f (u i) :=
      (ae_restrict_mem (measurableSet_stepInterval m i)).mono fun x hx ↦ by
        simp [stepGraphFunction_apply_of_mem u hx]
    rw [integral_congr_ae hconst, setIntegral_const, smul_eq_mul,
      unitMeasure_real_stepInterval hm i]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  let P₁ := (binMacroBlock M m p).filter fun i : Fin m ↦
    i.val - binMacroStart M m p.val < cOne p
  let P₂ := (binMacroBlock M m p).filter fun i : Fin m ↦
    ¬(i.val - binMacroStart M m p.val < cOne p)
  have hsum_part : ∑ i ∈ binMacroBlock M m p, f (u i) =
      (∑ i ∈ P₁, f (u i)) + (∑ i ∈ P₂, f (u i)) :=
    (Finset.sum_filter_add_sum_filter_not (binMacroBlock M m p) _ _).symm
  have htop : binMacroStart M m (p.val + 1) ≤ m :=
    (binMacroStart_mono p.isLt).trans_eq (by simp [binMacroStart, Nat.mul_div_right _ hM])
  have hc_top : binMacroStart M m p.val + cOne p ≤ binMacroStart M m (p.val + 1) := by
    have hle := hc_le p
    have hmono := binMacroStart_mono (M := M) (n := m) (Nat.le_add_right p.val 1)
    dsimp only [binMacroLen] at hle
    omega
  have hcard1 : P₁.card = cOne p := by
    have hbij : P₁.card = (Finset.Ico (binMacroStart M m p.val)
        (binMacroStart M m p.val + cOne p)).card := by
      refine Finset.card_nbij (fun i ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ?_)
      · obtain ⟨hiB, hilt⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi1, _⟩ := (Finset.mem_filter.mp hiB).2
        dsimp only at hilt ⊢
        exact Finset.mem_Ico.mpr ⟨hi1, by omega⟩
      · obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
        have hjm : j < m := hj2.trans_le (hc_top.trans htop)
        refine ⟨⟨j, hjm⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hj1, hj2.trans_le hc_top⟩, by dsimp only; omega⟩, rfl⟩
    rw [hbij, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hcard2 : P₂.card = binMacroLen M m p - cOne p := by
    have hbij : P₂.card = (Finset.Ico (binMacroStart M m p.val + cOne p)
        (binMacroStart M m (p.val + 1))).card := by
      refine Finset.card_nbij (fun i ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ?_)
      · obtain ⟨hiB, hnge⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hiB).2
        dsimp only at hnge ⊢
        exact Finset.mem_Ico.mpr ⟨by omega, hi2⟩
      · obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
        have hjm : j < m := hj2.trans_le htop
        refine ⟨⟨j, hjm⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_trans (Nat.le_add_right _ _) hj1, hj2⟩,
          by dsimp only; omega⟩, rfl⟩
    rw [hbij, Nat.card_Ico, binMacroLen]
    omega
  have hu_one : ∀ i ∈ P₁, f (u i) = f 1 := fun i hi ↦ by
    obtain ⟨hiB, hilt⟩ := Finset.mem_filter.mp hi
    have hp_eq : binMacroBlockOf hM i = p := (binMacroBlockOf_eq_iff hM).mpr hiB
    dsimp only [u] at ⊢
    rw [hp_eq, ite_eq_left_iff.mpr fun h ↦ absurd hilt h]
  have hu_neg : ∀ i ∈ P₂, f (u i) = f (-1) := fun i hi ↦ by
    obtain ⟨hiB, hnge⟩ := Finset.mem_filter.mp hi
    have hp_eq : binMacroBlockOf hM i = p := (binMacroBlockOf_eq_iff hM).mpr hiB
    dsimp only [u] at ⊢
    rw [hp_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hnge]
  rw [hsum_part, Finset.sum_congr rfl hu_one, Finset.sum_congr rfl hu_neg,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard1, hcard2]

/-- Deterministic binary Valadier recovery theorem: given any binary Young measure
`IsBinaryYoungMeasure ν` and any diverging sequence of graph sizes `m : ℕ → ℕ`
(`∀ n, 0 < m n`, `m n → ∞`), there exist binary step graph functions `u : ∀ n, Fin (m n) → ℝ`
(`IsBinaryGraphFn (u n)`) whose Dirac Young measures converge narrowly to `ν`. -/
theorem exists_binary_stepGraphFunction_tendstoNarrowly {ν : ℝ → Measure ℝ}
    (hν : IsBinaryYoungMeasure ν) {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) :
    ∃ u : ∀ n, Fin (m n) → ℝ,
      (∀ n, IsBinaryGraphFn (u n)) ∧
      TendstoNarrowly unitMeasure (fun n x ↦ Measure.dirac (stepGraphFunction (m n) (u n) x))
        ν := by
  classical
  let kFn : ℕ → ℕ := fun n ↦ Nat.log 8 (m n)
  let MFn : ℕ → ℕ := fun n ↦ 2 ^ kFn n
  have hM_pos : ∀ n, 0 < MFn n := fun n ↦ Nat.pow_pos (by decide)
  let wOne : ∀ n, Fin (MFn n) → ℝ := fun n p ↦
    ∫ x in stepInterval (MFn n) p, (ν x ({1} : Set ℝ)).toReal ∂unitMeasure
  let pOne : ∀ n, Fin (MFn n) → ℝ := fun n p ↦ (MFn n : ℝ) * wOne n p
  have hwOne_bounds : ∀ n p, 0 ≤ wOne n p ∧ wOne n p ≤ 1 / (MFn n : ℝ) := fun n p ↦ by
    have h0 : 0 ≤ wOne n p :=
      setIntegral_nonneg (measurableSet_stepInterval _ _) fun _ _ ↦ ENNReal.toReal_nonneg
    have hint : IntegrableOn (fun x ↦ (ν x ({1} : Set ℝ)).toReal)
        (stepInterval (MFn n) p) unitMeasure := by
      refine Integrable.integrableOn (Integrable.of_bound
        ((hν.1.measurable_apply (measurableSet_singleton 1)).ennreal_toReal.aestronglyMeasurable)
        1 (.of_forall fun x ↦ ?_))
      have := hν.1.isProbabilityMeasure x
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)).trans_eq ENNReal.toReal_one
    have h1 : wOne n p ≤ ∫ _x in stepInterval (MFn n) p, (1 : ℝ) ∂unitMeasure := by
      refine setIntegral_mono_on hint (integrableOn_const (hs := measure_ne_top unitMeasure _))
        (measurableSet_stepInterval _ _) fun x _ ↦ ?_
      have := hν.1.isProbabilityMeasure x
      exact (ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)).trans_eq ENNReal.toReal_one
    rw [setIntegral_const, smul_eq_mul, mul_one, unitMeasure_real_stepInterval (hM_pos n) p] at h1
    exact ⟨h0, h1⟩
  have hpOne_bounds : ∀ n p, 0 ≤ pOne n p ∧ pOne n p ≤ 1 := fun n p ↦ by
    have hMp : (0 : ℝ) < (MFn n : ℝ) := Nat.cast_pos.mpr (hM_pos n)
    obtain ⟨h0, h1⟩ := hwOne_bounds n p
    refine ⟨mul_nonneg hMp.le h0, ?_⟩
    calc (MFn n : ℝ) * wOne n p ≤ (MFn n : ℝ) * (1 / (MFn n : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hMp.le
      _ = 1 := mul_one_div_cancel hMp.ne'
  let cOne : ∀ n, Fin (MFn n) → ℕ := fun n p ↦
    ⌊pOne n p * (binMacroLen (MFn n) (m n) p : ℝ)⌋₊
  have hcOne_le : ∀ n p, cOne n p ≤ binMacroLen (MFn n) (m n) p := fun n p ↦ by
    have hle : pOne n p * (binMacroLen (MFn n) (m n) p : ℝ) ≤
        (binMacroLen (MFn n) (m n) p : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (hpOne_bounds n p).2
    exact (Nat.floor_mono hle).trans_eq (Nat.floor_natCast _)
  let u : ∀ n, Fin (m n) → ℝ := fun n i ↦
    let p := binMacroBlockOf (hM_pos n) i
    if i.val - binMacroStart (MFn n) (m n) p.val < cOne n p then 1 else -1
  refine ⟨u, fun n i ↦ by dsimp only [u]; split_ifs <;> simp, fun f g hg ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Ff : ℝ := ‖f‖ + 1
  have hFf : 0 < Ff := by dsimp only [Ff]; positivity
  obtain ⟨k₀, v₀, hv₀⟩ :=
    dyadic_step_density_L1 hg (ε := ε / (3 * Ff)) (div_pos hε (mul_pos (by norm_num) hFf))
  let h₀ : ℝ → ℝ := stepGraphFunction (2 ^ k₀) v₀
  let C₀ : ℝ := (∑ i : Fin (2 ^ k₀), |v₀ i|) + 1
  have hC₀ : 0 < C₀ := by
    have hnn : 0 ≤ ∑ i : Fin (2 ^ k₀), |v₀ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [C₀]
    linarith
  have hh₀_le : ∀ x, |h₀ x| ≤ C₀ := fun x ↦
    (abs_stepGraphFunction_le_sum v₀ x).trans (by linarith)
  have hh₀_int : Integrable h₀ unitMeasure :=
    Integrable.of_bound (measurable_stepGraphFunction _ _).aestronglyMeasurable C₀
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hh₀_le x)
  have herr_g_un : ∀ n, |∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f *
        g x ∂unitMeasure -
      ∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f *
        h₀ x ∂unitMeasure| < ε / 3 := fun n ↦ by
    refine (integral_abs_mul_sub_mul_le (μ := unitMeasure)
      ((isYoungMeasure_dirac
        (measurable_stepGraphFunction (m n) (u n))).stronglyMeasurable_youngPairing
        f.continuous.stronglyMeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [youngPairing_dirac]
        exact f.norm_coe_le_norm _) hg hh₀_int).trans_lt ?_
    calc ‖f‖ * ∫ x, |g x - h₀ x| ∂unitMeasure
        ≤ ‖f‖ * (ε / (3 * Ff)) := mul_le_mul_of_nonneg_left hv₀.le (norm_nonneg f)
      _ < ε / 3 := by
          simp only [Ff]
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
          nlinarith [norm_nonneg f]
  have herr_g_ν : |∫ x, youngPairing (ν x) f * g x ∂unitMeasure -
      ∫ x, youngPairing (ν x) f * h₀ x ∂unitMeasure| < ε / 3 := by
    refine (integral_abs_mul_sub_mul_le (μ := unitMeasure)
      (hν.1.stronglyMeasurable_youngPairing f.continuous.stronglyMeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ by
        have := hν.1.isProbabilityMeasure x
        exact abs_youngPairing_boundedContinuousFunction_le _ f) hg hh₀_int).trans_lt ?_
    calc ‖f‖ * ∫ x, |g x - h₀ x| ∂unitMeasure
        ≤ ‖f‖ * (ε / (3 * Ff)) := mul_le_mul_of_nonneg_left hv₀.le (norm_nonneg f)
      _ < ε / 3 := by
          simp only [Ff]
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
          nlinarith [norm_nonneg f]
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (24 * C₀ * Ff))
    (by norm_num : (1 / 2 : ℝ) < 1)
  let Kmin : ℕ := max k₀ k₁
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (log8_tendsto_atTop_bin hm_top)) Kmin
  refine ⟨N, fun n hn ↦ ?_⟩
  have hk_ge : Kmin ≤ kFn n := hN n hn
  have hk₀_le : k₀ ≤ kFn n := (le_max_left _ _).trans hk_ge
  have hk₁_le : k₁ ≤ kFn n := (le_max_right _ _).trans hk_ge
  let k := kFn n
  let M := MFn n
  have hM_pos_n : 0 < M := hM_pos n
  have hM_inv_lt : (1 / (M : ℝ)) < ε / (24 * C₀ * Ff) := by
    have hpow : (1 / (M : ℝ)) ≤ (1 / 2 : ℝ) ^ k₁ := by
      have h2le : ((2 ^ k₁ : ℕ) : ℝ) ≤ (M : ℝ) := by
        change ((2 ^ k₁ : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)
        exact_mod_cast Nat.pow_le_pow_right (by decide) hk₁_le
      calc 1 / (M : ℝ) ≤ 1 / ((2 ^ k₁ : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (by positivity) h2le
        _ = (1 / 2 : ℝ) ^ k₁ := by simp [one_div, inv_pow]
    exact hpow.trans_lt hk₁
  have hM_sq_div : (M : ℝ) ^ 2 / (m n : ℝ) ≤ 1 / (M : ℝ) := by
    have hm_pos_r : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (hm n)
    have h8k : 8 ^ k ≤ m n := Nat.pow_log_le_self 8 (hm n).ne'
    have h8r : (M : ℝ) ^ 3 ≤ (m n : ℝ) := by
      have h8eq : (2 ^ k) ^ 3 = 8 ^ k := by rw [← pow_mul, mul_comm k 3, pow_mul]; norm_num
      exact_mod_cast (h8eq ▸ h8k)
    rw [div_le_div_iff₀ hm_pos_r (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
  have hM_div_le : (M : ℝ) / (m n : ℝ) ≤ (M : ℝ) ^ 2 / (m n : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos_n
    gcongr
    nlinarith
  have hmid_err : |∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f *
        h₀ x ∂unitMeasure -
      ∫ x, youngPairing (ν x) f * h₀ x ∂unitMeasure| < ε / 3 := by
    have hlift_const : ∀ p : Fin M, ∃ cp : ℝ, |cp| ≤ C₀ ∧
        ∀ x ∈ stepInterval M p, h₀ x = cp := fun p ↦ by
      have hpow : 2 ^ k = 2 ^ k₀ * 2 ^ (k - k₀) := by rw [← pow_add, Nat.add_sub_of_le hk₀_le]
      have hp0_lt : p.val / 2 ^ (k - k₀) < 2 ^ k₀ := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← hpow]
        exact p.isLt
      let p₀ : Fin (2 ^ k₀) := ⟨p.val / 2 ^ (k - k₀), hp0_lt⟩
      refine ⟨v₀ p₀, (Finset.single_le_sum (f := fun j ↦ |v₀ j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p₀)).trans (by dsimp only [C₀]; linarith),
        fun x hx ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (2 ^ k₀ : ℕ) := by positivity
      have hM_pos_r : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
      have hq_lo : p₀.val * 2 ^ (k - k₀) ≤ p.val := Nat.div_mul_le_self p.val _
      have hq_hi : p.val + 1 ≤ (p₀.val + 1) * 2 ^ (k - k₀) := by
        have hdm := Nat.div_add_mod p.val (2 ^ (k - k₀))
        have hmlt := Nat.mod_lt p.val (Nat.pow_pos (a := 2) (n := k - k₀) (by decide))
        have hp₀_eq : p₀.val = p.val / 2 ^ (k - k₀) := rfl
        rw [hp₀_eq]
        nlinarith
      have hlo_nat : p₀.val * 2 ^ k ≤ p.val * 2 ^ k₀ := by
        calc p₀.val * 2 ^ k = (p₀.val * 2 ^ (k - k₀)) * 2 ^ k₀ := by rw [hpow]; ring
          _ ≤ p.val * 2 ^ k₀ := Nat.mul_le_mul_right _ hq_lo
      have hhi_nat : (p.val + 1) * 2 ^ k₀ ≤ (p₀.val + 1) * 2 ^ k := by
        calc (p.val + 1) * 2 ^ k₀ ≤ ((p₀.val + 1) * 2 ^ (k - k₀)) * 2 ^ k₀ :=
              Nat.mul_le_mul_right _ hq_hi
          _ = (p₀.val + 1) * 2 ^ k := by rw [hpow]; ring
      have hlo_r : (p₀.val : ℝ) / ((2 ^ k₀ : ℕ) : ℝ) ≤ (p.val : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hk_pos hM_pos_r]; exact_mod_cast hlo_nat
      have hhi_r : ((p.val : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) ≤
          ((p₀.val : ℝ) + 1) / ((2 ^ k₀ : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hM_pos_r hk_pos]; exact_mod_cast hhi_nat
      have hM_eq : (M : ℝ) = ((2 ^ k : ℕ) : ℝ) := rfl
      have hxp₀ : x ∈ stepInterval (2 ^ k₀) p₀ := by
        by_cases hp0 : p₀.val = 0
        · rw [stepInterval_zero p₀ hp0]
          have hhi0 : ((p.val : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) ≤ 1 / ((2 ^ k₀ : ℕ) : ℝ) := by
            simpa [hp0] using hhi_r
          by_cases hq0 : p.val = 0
          · rw [stepInterval_zero p hq0, hM_eq] at hx
            have hle_inv : 1 / ((2 ^ k : ℕ) : ℝ) ≤ 1 / ((2 ^ k₀ : ℕ) : ℝ) := by
              simpa [hq0] using hhi0
            exact ⟨hx.1, hx.2.trans_le hle_inv⟩
          · rw [stepInterval_of_ne_zero p hq0, hM_eq] at hx
            have hqpos : (0 : ℝ) < (p.val : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
              div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)) hM_pos_r
            exact ⟨lt_of_lt_of_le hqpos hx.1, hx.2.trans_le hhi0⟩
        · rw [stepInterval_of_ne_zero p₀ hp0]
          have hq0 : p.val ≠ 0 := by
            intro hz; apply hp0; simp [p₀, hz]
          rw [stepInterval_of_ne_zero p hq0, hM_eq] at hx
          exact ⟨hlo_r.trans hx.1, hx.2.trans_le hhi_r⟩
      exact stepGraphFunction_apply_of_mem v₀ hxp₀
    choose cp hcp_bd hcp_eq using hlift_const
    have hf_un_int : Integrable (fun x ↦ f (stepGraphFunction (m n) (u n) x)) unitMeasure :=
      Integrable.of_bound
        ((f.continuous.measurable.comp
          (measurable_stepGraphFunction (m n) (u n))).aestronglyMeasurable)
        ‖f‖ (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact f.norm_coe_le_norm _)
    have hf_ν_int : Integrable (fun x ↦ youngPairing (ν x) f) unitMeasure :=
      Integrable.of_bound
        (hν.1.stronglyMeasurable_youngPairing f.continuous.stronglyMeasurable).aestronglyMeasurable
        ‖f‖ (.of_forall fun x ↦ by
          have := hν.1.isProbabilityMeasure x
          rw [Real.norm_eq_abs]; exact abs_youngPairing_boundedContinuousFunction_le _ f)
    have hsplit_n : ∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f *
          h₀ x ∂unitMeasure =
        ∑ p : Fin M, cp p * ∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x)
          ∂unitMeasure := by
      have heq : (fun x ↦ youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f *
          h₀ x) = fun x ↦ f (stepGraphFunction (m n) (u n) x) * h₀ x := funext fun x ↦ by
        rw [youngPairing_dirac]
      rw [heq, integral_unitMeasure_eq_sum_stepInterval_bin hM_pos_n fun p ↦
        ((hf_un_int.bdd_mul (measurable_stepGraphFunction _ _).aestronglyMeasurable
          (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hh₀_le x)).congr
          (.of_forall fun x ↦ mul_comm _ _)).integrableOn]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hcongr : ∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) * h₀ x
          ∂unitMeasure =
          ∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) * cp p ∂unitMeasure :=
        setIntegral_congr_fun (measurableSet_stepInterval M p) fun x hx ↦ by rw [hcp_eq p x hx]
      rw [hcongr, integral_mul_const, mul_comm]
    have hsplit_ν : ∫ x, youngPairing (ν x) f * h₀ x ∂unitMeasure =
        ∑ p : Fin M, cp p * ∫ x in stepInterval M p, youngPairing (ν x) f ∂unitMeasure := by
      rw [integral_unitMeasure_eq_sum_stepInterval_bin hM_pos_n fun p ↦
        ((hf_ν_int.bdd_mul (measurable_stepGraphFunction _ _).aestronglyMeasurable
          (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hh₀_le x)).congr
          (.of_forall fun x ↦ mul_comm _ _)).integrableOn]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hcongr : ∫ x in stepInterval M p, youngPairing (ν x) f * h₀ x ∂unitMeasure =
          ∫ x in stepInterval M p, youngPairing (ν x) f * cp p ∂unitMeasure :=
        setIntegral_congr_fun (measurableSet_stepInterval M p) fun x hx ↦ by rw [hcp_eq p x hx]
      rw [hcongr, integral_mul_const, mul_comm]
    have hstep_err : ∀ p : Fin M,
        |∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure -
          ∫ x in stepInterval M p, youngPairing (ν x) f ∂unitMeasure| ≤
          ‖f‖ * (6 / (m n : ℝ)) := fun p ↦ by
      let Up : Set ℝ := ⋃ i ∈ binMacroBlock M (m n) p, stepInterval (m n) i
      have hUp_meas : MeasurableSet Up :=
        Finset.measurableSet_biUnion (binMacroBlock M (m n) p) fun i _ ↦
          measurableSet_stepInterval (m n) i
      have h1_err :
          |∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure -
            ∫ x in Up, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure| ≤
            ‖f‖ * (2 / (m n : ℝ)) := by
        have hfA : Integrable ((stepInterval M p).indicator
            fun x ↦ f (stepGraphFunction (m n) (u n) x)) unitMeasure :=
          (integrable_indicator_iff (measurableSet_stepInterval M p)).mpr hf_un_int.integrableOn
        have hfB : Integrable (Up.indicator
            fun x ↦ f (stepGraphFunction (m n) (u n) x)) unitMeasure :=
          (integrable_indicator_iff hUp_meas).mpr hf_un_int.integrableOn
        rw [← integral_indicator (measurableSet_stepInterval M p), ← integral_indicator hUp_meas,
          ← integral_sub hfA hfB]
        refine abs_integral_le_integral_abs.trans ?_
        have hsd_int : Integrable
            ((symmDiff (stepInterval M p) Up).indicator fun _ ↦ ‖f‖) unitMeasure :=
          (integrable_indicator_iff ((measurableSet_stepInterval M p).symmDiff hUp_meas)).mpr
            (integrableOn_const (hs := measure_ne_top unitMeasure _))
        have hmono : ∫ x, |(stepInterval M p).indicator
              (fun x ↦ f (stepGraphFunction (m n) (u n) x)) x -
              Up.indicator (fun x ↦ f (stepGraphFunction (m n) (u n) x)) x| ∂unitMeasure ≤
            ∫ x, (symmDiff (stepInterval M p) Up).indicator (fun _ ↦ ‖f‖) x ∂unitMeasure := by
          refine integral_mono (hfA.sub hfB).abs hsd_int fun x ↦ ?_
          by_cases hxA : x ∈ stepInterval M p <;> by_cases hxB : x ∈ Up
          · simp [hxA, hxB, Set.mem_symmDiff]
          · simpa [hxA, hxB, Set.mem_symmDiff] using f.norm_coe_le_norm _
          · simpa [hxA, hxB, Set.mem_symmDiff] using f.norm_coe_le_norm _
          · simp [hxA, hxB, Set.mem_symmDiff]
        have hmeas_le : unitMeasure.real (symmDiff (stepInterval M p) Up) ≤ 2 / (m n : ℝ) := by
          rw [measureReal_def]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (unitMeasure_symmDiff_binMacroUnion_le hM_pos_n (hm n) p)).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        calc _ ≤ ∫ x, (symmDiff (stepInterval M p) Up).indicator (fun _ ↦ ‖f‖) x ∂unitMeasure :=
              hmono
          _ = ‖f‖ * unitMeasure.real (symmDiff (stepInterval M p) Up) := by
              rw [integral_indicator ((measurableSet_stepInterval M p).symmDiff hUp_meas),
                setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ‖f‖ * (2 / (m n : ℝ)) := mul_le_mul_of_nonneg_left hmeas_le (norm_nonneg f)
      have hUp_eq := setIntegral_macroUnion_binary hM_pos_n (hm n) (cOne n) (hcOne_le n) f p
      have hν_block : ∫ x in stepInterval M p, youngPairing (ν x) f ∂unitMeasure =
          wOne n p * f 1 + (1 / (M : ℝ) - wOne n p) * f (-1) := by
        have hint1 : IntegrableOn (fun x ↦ (ν x ({1} : Set ℝ)).toReal)
            (stepInterval M p) unitMeasure := by
          refine Integrable.integrableOn (Integrable.of_bound
            ((hν.1.measurable_apply
              (measurableSet_singleton 1)).ennreal_toReal.aestronglyMeasurable)
            1 (.of_forall fun x ↦ ?_))
          have := hν.1.isProbabilityMeasure x
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact (ENNReal.toReal_mono ENNReal.one_ne_top
            ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)).trans_eq
            ENNReal.toReal_one
        have hae : (fun x ↦ youngPairing (ν x) f) =ᵐ[unitMeasure.restrict (stepInterval M p)]
            fun x ↦ (ν x ({1} : Set ℝ)).toReal * f 1 +
              (1 - (ν x ({1} : Set ℝ)).toReal) * f (-1) := by
          filter_upwards [ae_restrict_of_ae hν.2] with x hx
          have := hν.1.isProbabilityMeasure x
          obtain ⟨hpair, hsum⟩ := youngPairing_binary_eq hx f
          rw [hpair]
          have hneg : (ν x ({-1} : Set ℝ)).toReal = 1 - (ν x ({1} : Set ℝ)).toReal := by linarith
          rw [hneg]
        have hint2 : IntegrableOn (fun x ↦ (1 - (ν x ({1} : Set ℝ)).toReal) * f (-1))
            (stepInterval M p) unitMeasure :=
          ((integrableOn_const (hs := measure_ne_top unitMeasure _)).sub hint1).mul_const _
        rw [integral_congr_ae hae,
          show (∫ x in stepInterval M p,
                (ν x ({1} : Set ℝ)).toReal * f 1 +
                  (1 - (ν x ({1} : Set ℝ)).toReal) * f (-1) ∂unitMeasure) =
              (∫ x in stepInterval M p, (ν x ({1} : Set ℝ)).toReal * f 1 ∂unitMeasure) +
                ∫ x in stepInterval M p, (1 - (ν x ({1} : Set ℝ)).toReal) * f (-1) ∂unitMeasure
            from integral_add (hint1.mul_const (f 1)) hint2,
          integral_mul_const, integral_mul_const,
          show (∫ x in stepInterval M p, 1 - (ν x ({1} : Set ℝ)).toReal ∂unitMeasure) =
              (∫ _x in stepInterval M p, (1 : ℝ) ∂unitMeasure) -
                ∫ x in stepInterval M p, (ν x ({1} : Set ℝ)).toReal ∂unitMeasure from
            integral_sub (integrableOn_const (hs := measure_ne_top unitMeasure _)) hint1,
          setIntegral_const, smul_eq_mul, mul_one, unitMeasure_real_stepInterval hM_pos_n p]
      have h2_err :
          |∫ x in Up, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure -
            ∫ x in stepInterval M p, youngPairing (ν x) f ∂unitMeasure| ≤
            ‖f‖ * (4 / (m n : ℝ)) := by
        rw [hUp_eq, hν_block]
        have hm_pos_r : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (hm n)
        have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_n
        have hw_eq : wOne n p = pOne n p / (M : ℝ) := by
          change wOne n p = ((M : ℝ) * wOne n p) / (M : ℝ)
          field_simp [hM_pos_r.ne']
        have hc_err : |(cOne n p : ℝ) - pOne n p * (binMacroLen M (m n) p : ℝ)| ≤ 1 := by
          have hnn : 0 ≤ pOne n p * (binMacroLen M (m n) p : ℝ) :=
            mul_nonneg (hpOne_bounds n p).1 (Nat.cast_nonneg _)
          have h1 : (cOne n p : ℝ) ≤ pOne n p * (binMacroLen M (m n) p : ℝ) :=
            Nat.floor_le hnn
          have h2 : pOne n p * (binMacroLen M (m n) p : ℝ) < (cOne n p : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          rw [abs_le]
          constructor <;> linarith
        have hlen_err := binMacroLen_sub_div_abs_le (n := m n) hM_pos_n p
        have hc1_div : |(1 / (m n : ℝ)) * (cOne n p : ℝ) - wOne n p| ≤ 2 / (m n : ℝ) := by
          have hdiff : (1 / (m n : ℝ)) * (cOne n p : ℝ) - wOne n p =
              (((cOne n p : ℝ) - pOne n p * (binMacroLen M (m n) p : ℝ)) +
                pOne n p * ((binMacroLen M (m n) p : ℝ) - (m n : ℝ) / (M : ℝ))) / (m n : ℝ) := by
            rw [hw_eq]
            field_simp [hm_pos_r.ne', hM_pos_r.ne']
            ring
          rw [hdiff, abs_div, abs_of_pos hm_pos_r]
          refine div_le_div_of_nonneg_right ?_ hm_pos_r.le
          have h3 : |pOne n p * ((binMacroLen M (m n) p : ℝ) - (m n : ℝ) / (M : ℝ))| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg (hpOne_bounds n p).1]
            calc pOne n p * |(binMacroLen M (m n) p : ℝ) - (m n : ℝ) / (M : ℝ)| ≤ 1 * 1 :=
                  mul_le_mul (hpOne_bounds n p).2 hlen_err (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          exact (abs_add_le _ _).trans (by linarith)
        have hc2_div : |(1 / (m n : ℝ)) * ((binMacroLen M (m n) p - cOne n p : ℕ) : ℝ) -
            (1 / (M : ℝ) - wOne n p)| ≤ 2 / (m n : ℝ) := by
          have hcast : ((binMacroLen M (m n) p - cOne n p : ℕ) : ℝ) =
              (binMacroLen M (m n) p : ℝ) - (cOne n p : ℝ) :=
            Nat.cast_sub (hcOne_le n p)
          have hdiff2 : (1 / (m n : ℝ)) * ((binMacroLen M (m n) p - cOne n p : ℕ) : ℝ) -
              (1 / (M : ℝ) - wOne n p) =
              (((binMacroLen M (m n) p : ℝ) - (m n : ℝ) / (M : ℝ)) -
                ((cOne n p : ℝ) - pOne n p * (binMacroLen M (m n) p : ℝ)) -
                pOne n p * ((binMacroLen M (m n) p : ℝ) - (m n : ℝ) / (M : ℝ))) / (m n : ℝ) := by
            rw [hcast, hw_eq]
            field_simp [hm_pos_r.ne', hM_pos_r.ne']
            ring
          rw [hdiff2, abs_div, abs_of_pos hm_pos_r]
          refine div_le_div_of_nonneg_right ?_ hm_pos_r.le
          have hrem :
              |(1 - pOne n p) * ((binMacroLen M (m n) p : ℝ) - (m n : ℝ) / (M : ℝ))| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hpOne_bounds n p).2)]
            calc (1 - pOne n p) * |(binMacroLen M (m n) p : ℝ) - (m n : ℝ) / (M : ℝ)|
                ≤ 1 * 1 :=
                  mul_le_mul (by linarith [(hpOne_bounds n p).1]) hlen_err (abs_nonneg _)
                    zero_le_one
              _ = 1 := one_mul 1
          have halg : ((binMacroLen M (m n) p : ℝ) - (m n : ℝ) / (M : ℝ)) -
              ((cOne n p : ℝ) - pOne n p * (binMacroLen M (m n) p : ℝ)) -
              pOne n p * ((binMacroLen M (m n) p : ℝ) - (m n : ℝ) / (M : ℝ)) =
              (1 - pOne n p) * ((binMacroLen M (m n) p : ℝ) - (m n : ℝ) / (M : ℝ)) -
                ((cOne n p : ℝ) - pOne n p * (binMacroLen M (m n) p : ℝ)) := by ring
          rw [halg]
          exact (abs_sub _ _).trans (by linarith)
        have hcomb : (1 / (m n : ℝ)) * ((cOne n p : ℝ) * f 1 +
              ((binMacroLen M (m n) p - cOne n p : ℕ) : ℝ) * f (-1)) -
            (wOne n p * f 1 + (1 / (M : ℝ) - wOne n p) * f (-1)) =
            ((1 / (m n : ℝ)) * (cOne n p : ℝ) - wOne n p) * f 1 +
              ((1 / (m n : ℝ)) * ((binMacroLen M (m n) p - cOne n p : ℕ) : ℝ) -
                (1 / (M : ℝ) - wOne n p)) * f (-1) := by ring
        rw [hcomb]
        calc |((1 / (m n : ℝ)) * (cOne n p : ℝ) - wOne n p) * f 1 +
              ((1 / (m n : ℝ)) * ((binMacroLen M (m n) p - cOne n p : ℕ) : ℝ) -
                (1 / (M : ℝ) - wOne n p)) * f (-1)|
            ≤ |((1 / (m n : ℝ)) * (cOne n p : ℝ) - wOne n p) * f 1| +
              |((1 / (m n : ℝ)) * ((binMacroLen M (m n) p - cOne n p : ℕ) : ℝ) -
                (1 / (M : ℝ) - wOne n p)) * f (-1)| := abs_add_le _ _
            _ ≤ (2 / (m n : ℝ)) * ‖f‖ + (2 / (m n : ℝ)) * ‖f‖ := by
                rw [abs_mul, abs_mul]
                exact add_le_add
                  (mul_le_mul hc1_div (f.norm_coe_le_norm 1) (abs_nonneg _) (by positivity))
                  (mul_le_mul hc2_div (f.norm_coe_le_norm (-1)) (abs_nonneg _) (by positivity))
            _ = ‖f‖ * (4 / (m n : ℝ)) := by ring
      have h6 : ‖f‖ * (2 / (m n : ℝ)) + ‖f‖ * (4 / (m n : ℝ)) = ‖f‖ * (6 / (m n : ℝ)) := by ring
      rw [← h6]
      exact (abs_sub_le _ _ _).trans (add_le_add h1_err h2_err)
    rw [hsplit_n, hsplit_ν, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    have hsum_bd : ∑ p : Fin M,
        |cp p * (∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure) -
          cp p * (∫ x in stepInterval M p, youngPairing (ν x) f ∂unitMeasure)| ≤
        (M : ℝ) * (C₀ * (‖f‖ * (6 / (m n : ℝ)))) := by
      have hterm : ∀ p : Fin M,
          |cp p * (∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure) -
            cp p * (∫ x in stepInterval M p, youngPairing (ν x) f ∂unitMeasure)| ≤
            C₀ * (‖f‖ * (6 / (m n : ℝ))) := fun p ↦ by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (hcp_bd p) (hstep_err p) (abs_nonneg _) hC₀.le
      exact (Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq (by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    calc ∑ p : Fin M,
          |cp p * (∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure) -
            cp p * (∫ x in stepInterval M p, youngPairing (ν x) f ∂unitMeasure)|
        ≤ (M : ℝ) * (C₀ * (‖f‖ * (6 / (m n : ℝ)))) := hsum_bd
      _ = 6 * C₀ * ‖f‖ * ((M : ℝ) / (m n : ℝ)) := by ring
      _ ≤ 6 * C₀ * Ff * (1 / (M : ℝ)) := by
          have hle1 : 6 * C₀ * ‖f‖ ≤ 6 * C₀ * Ff := by
            gcongr; exact (by simp [Ff] : ‖f‖ ≤ Ff)
          have hle2 : (M : ℝ) / (m n : ℝ) ≤ 1 / (M : ℝ) := hM_div_le.trans hM_sq_div
          exact mul_le_mul hle1 hle2 (by positivity) (by positivity)
      _ < 6 * C₀ * Ff * (ε / (24 * C₀ * Ff)) := by gcongr
      _ = ε / 4 := by field_simp [hC₀.ne', hFf.ne']; ring
      _ < ε / 3 := by linarith
  change dist (∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f * g x
      ∂unitMeasure) (∫ x, youngPairing (ν x) f * g x ∂unitMeasure) < ε
  rw [Real.dist_eq]
  rw [abs_sub_comm] at herr_g_ν
  linarith [herr_g_un n,
    abs_sub_le
      (∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f * g x ∂unitMeasure)
      (∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f * h₀ x ∂unitMeasure)
      (∫ x, youngPairing (ν x) f * g x ∂unitMeasure),
    abs_sub_le
      (∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f * h₀ x ∂unitMeasure)
      (∫ x, youngPairing (ν x) f * h₀ x ∂unitMeasure)
      (∫ x, youngPairing (ν x) f * g x ∂unitMeasure)]

/-- Topological convergence version of `exists_binary_stepGraphFunction_tendstoNarrowly` in
`BoundedYoungMeasure ℝ unitMeasure R` for any radius `1 ≤ R`. -/
theorem exists_binary_stepGraphFunction_tendsto_boundedYoungMeasure {R : ℝ} (hR : 1 ≤ R)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) (hbin : IsBinaryYoungMeasure ν.toFun)
    {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) (hm_top : Tendsto m atTop atTop) :
    ∃ u : ∀ n, Fin (m n) → ℝ,
      (∀ n, IsBinaryGraphFn (u n)) ∧
      ∃ hu_bdd : ∀ n, IsBoundedYoungMeasure unitMeasure
          (fun x ↦ Measure.dirac (stepGraphFunction (m n) (u n) x)) R,
        Tendsto (fun n ↦ (⟨fun x ↦ Measure.dirac (stepGraphFunction (m n) (u n) x), hu_bdd n⟩ :
            BoundedYoungMeasure ℝ unitMeasure R))
          atTop (𝓝 ν) := by
  obtain ⟨u, hu_bin, hlim⟩ := exists_binary_stepGraphFunction_tendstoNarrowly hbin hm hm_top
  have hu_bd : ∀ n i, |u n i| ≤ R := fun n i ↦ by
    rcases hu_bin n i with h1 | hm1
    · rw [h1, abs_one]; exact hR
    · rw [hm1, abs_neg, abs_one]; exact hR
  refine ⟨u, hu_bin, fun n ↦ isBoundedYoungMeasure_dirac_stepGraphFunction (by linarith) (hu_bd n),
    ?_⟩
  exact BoundedYoungMeasure.tendsto_iff_tendstoNarrowly.mpr hlim

end BinaryRecovery

end Papers.arxiv_2408_00422
