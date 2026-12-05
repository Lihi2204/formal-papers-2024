module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Stability via resampling: statistical problems beyond the real line",
   arXiv:2405.09511v2, https://arxiv.org/abs/2405.09511v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09511.BanachStability
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Total-Variation Linear Approximation Examples (Section 5.2)

This module formalizes the concrete total-variation distribution examples of Section 5.2 of
Soloff, Barber, and Willett (`arXiv:2405.09511`):

1. `stdSimplex_hasFiniteLinearApprox`: the probability simplex `Δ_{K-1}` equipped with the total
   variation norm `(1 / 2) * ∑ j, |x_j|` satisfies `HasFiniteLinearApprox` with `K`, `R = 1`,
   and `ρ = 0`.
2. `lipschitzDensity_hasFiniteLinearApprox`: the set of `L`-Lipschitz probability densities on
   `[0, 1]` equipped with the total variation norm `(1 / 2) * ‖f‖_{L¹([0, 1])}` satisfies
   `HasFiniteLinearApprox` with `K` bins (`1 ≤ K`), `R = 1`, and `ρ = L / (2 * K)`.

## Main declarations

- `Papers.«arxiv-2405.09511».TVVec`, `Papers.«arxiv-2405.09511».stdSimplexTV`,
  `Papers.«arxiv-2405.09511».stdSimplex_hasFiniteLinearApprox`
- `Papers.«arxiv-2405.09511».TVL1`, `Papers.«arxiv-2405.09511».lipschitzDensitySet`,
  `Papers.«arxiv-2405.09511».lipschitzDensity_hasFiniteLinearApprox`

## Source correspondence

- `src/body.tex`:
  - Section 5.2, Problem Setting 2(a) (`src/body.tex:317-325`):
    `TVVec`, `stdSimplexTV`, `stdSimplex_hasFiniteLinearApprox`.
  - Section 5.2, Problem Setting 2(b) (`src/body.tex:329-342`):
    `TVL1`, `lipschitzDensitySet`, `lipschitzDensity_hasFiniteLinearApprox`.
-/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_09511

private lemma integrable_finset_sum_tv {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Probability Simplex `Δ_{K-1}` in Total Variation (Problem Setting 2(a)) -/

section SimplexTV

/-- Finite signed measures on `Fin K` equipped with the total variation norm
`‖x‖ = (1 / 2) * ∑ j, |x.toFun j|`. -/
@[ext]
structure TVVec (K : ℕ) where
  /-- Coordinate vector in `ℝ^K`. -/
  toFun : Fin K → ℝ

instance instZeroTVVec (K : ℕ) : Zero (TVVec K) := ⟨⟨0⟩⟩
instance instAddTVVec (K : ℕ) : Add (TVVec K) := ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩
instance instNegTVVec (K : ℕ) : Neg (TVVec K) := ⟨fun x ↦ ⟨-x.toFun⟩⟩
instance instSubTVVec (K : ℕ) : Sub (TVVec K) := ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩
instance instSMulTVVec (K : ℕ) : SMul ℝ (TVVec K) := ⟨fun c x ↦ ⟨c • x.toFun⟩⟩

@[simp] lemma tvVec_zero_toFun (K : ℕ) (j : Fin K) : (0 : TVVec K).toFun j = 0 := rfl
@[simp] lemma tvVec_add_toFun {K : ℕ} (x y : TVVec K) (j : Fin K) :
    (x + y).toFun j = x.toFun j + y.toFun j := rfl
@[simp] lemma tvVec_neg_toFun {K : ℕ} (x : TVVec K) (j : Fin K) :
    (-x).toFun j = -x.toFun j := rfl
@[simp] lemma tvVec_sub_toFun {K : ℕ} (x y : TVVec K) (j : Fin K) :
    (x - y).toFun j = x.toFun j - y.toFun j := rfl
@[simp] lemma tvVec_smul_toFun {K : ℕ} (c : ℝ) (x : TVVec K) (j : Fin K) :
    (c • x).toFun j = c * x.toFun j := rfl

instance instAddCommGroupTVVec (K : ℕ) : AddCommGroup (TVVec K) where
  add_assoc _ _ _ := by ext j; exact add_assoc _ _ _
  zero_add _ := by ext j; exact zero_add _
  add_zero _ := by ext j; exact add_zero _
  nsmul n x := ⟨n • x.toFun⟩
  nsmul_zero _ := by ext j; exact zero_nsmul _
  nsmul_succ _ _ := by ext j; exact succ_nsmul _ _
  zsmul z x := ⟨z • x.toFun⟩
  zsmul_zero' _ := by ext j; exact zero_zsmul _
  zsmul_succ' n x := by
    ext j; change ((n : ℤ) + 1) • x.toFun j = (n : ℤ) • x.toFun j + x.toFun j
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    ext j; change Int.negSucc n • x.toFun j = -(((n + 1 : ℕ) : ℤ) • x.toFun j)
    rw [Int.negSucc_eq, neg_zsmul]; norm_cast
  neg_add_cancel _ := by ext j; exact neg_add_cancel _
  add_comm _ _ := by ext j; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext j; exact sub_eq_add_neg _ _

noncomputable instance instNormTVVec (K : ℕ) : Norm (TVVec K) :=
  ⟨fun x ↦ (1 / 2 : ℝ) * ∑ j : Fin K, |x.toFun j|⟩

lemma tvVec_norm_def {K : ℕ} (x : TVVec K) :
    ‖x‖ = (1 / 2 : ℝ) * ∑ j : Fin K, |x.toFun j| := rfl

noncomputable instance instNormedAddCommGroupTVVec (K : ℕ) : NormedAddCommGroup (TVVec K) where
  dist_self x := by simp [tvVec_norm_def]
  dist_comm x y := by
    simp only [tvVec_norm_def, tvVec_add_toFun, tvVec_neg_toFun]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← abs_neg]; congr 1; ring
  dist_triangle x y z := by
    simp only [tvVec_norm_def, tvVec_add_toFun, tvVec_neg_toFun, ← mul_add,
      ← Finset.sum_add_distrib]
    gcongr with j _
    calc |-x.toFun j + z.toFun j|
        = |(-x.toFun j + y.toFun j) + (-y.toFun j + z.toFun j)| := by congr 1; ring
      _ ≤ |-x.toFun j + y.toFun j| + |-y.toFun j + z.toFun j| := abs_add_le _ _
  eq_of_dist_eq_zero {x y} h := by
    simp only [tvVec_norm_def, tvVec_add_toFun, tvVec_neg_toFun] at h
    have hsum0 : ∑ j : Fin K, |-x.toFun j + y.toFun j| = 0 := by linarith
    ext j
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0 j
      (Finset.mem_univ j)
    linarith [abs_eq_zero.mp hj0]

noncomputable instance instNormedSpaceTVVec (K : ℕ) : NormedSpace ℝ (TVVec K) where
  one_smul x := by ext j; simp
  mul_smul c d x := by ext j; simp [mul_assoc]
  smul_zero c := by ext j; simp
  smul_add c x y := by ext j; simp [mul_add]
  add_smul c d x := by ext j; simp [add_mul]
  zero_smul x := by ext j; simp
  norm_smul_le c x := by
    simp only [tvVec_norm_def, tvVec_smul_toFun, abs_mul, ← Finset.mul_sum, Real.norm_eq_abs]
    linarith

/-- Probability simplex `Δ_{K-1}` inside `(TVVec K, d_TV)`. -/
def stdSimplexTV (K : ℕ) : Set (TVVec K) :=
  {x : TVVec K | (∀ j : Fin K, 0 ≤ x.toFun j) ∧ ∑ j : Fin K, x.toFun j = 1}

/-- Section 5.2, Problem Setting 2(a): the probability simplex `Δ_{K-1}` equipped with total
variation norm satisfies `HasFiniteLinearApprox` with `K`, `R = 1`, and `ρ = 0`. -/
theorem stdSimplex_hasFiniteLinearApprox {K : ℕ} (_hK : 1 ≤ K) :
    HasFiniteLinearApprox (stdSimplexTV K) K 1 0 := by
  have hl1_le2 : ∀ w ∈ stdSimplexTV K, ∀ w' ∈ stdSimplexTV K,
      ∑ j : Fin K, |w.toFun j - w'.toFun j| ≤ 2 := fun w hw w' hw' ↦ by
    calc ∑ j : Fin K, |w.toFun j - w'.toFun j|
        ≤ ∑ j : Fin K, (w.toFun j + w'.toFun j) := Finset.sum_le_sum fun j _ ↦
          (abs_sub _ _).trans (by rw [abs_of_nonneg (hw.1 j), abs_of_nonneg (hw'.1 j)])
      _ = 2 := by rw [Finset.sum_add_distrib, hw.2, hw'.2]; norm_num
  refine ⟨zero_lt_one, le_rfl, fun w hw w' hw' ↦ ?_, ?_⟩
  · rw [tvVec_norm_def]; simp_rw [tvVec_sub_toFun]; linarith [hl1_le2 w hw w' hw']
  · let v : Fin K → TVVec K := fun j ↦ ⟨fun i ↦ if i = j then 2 else 0⟩
    refine ⟨v, fun j ↦ ?_, fun w hw w' hw' ↦ ?_⟩
    · rw [tvVec_norm_def]; dsimp [v]
      have hite : ∀ i : Fin K, |(if i = j then (2 : ℝ) else 0)| = if i = j then 2 else 0 :=
        fun i ↦ by split_ifs <;> norm_num
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ]; simp
    · refine ⟨fun j ↦ (1 / 2 : ℝ) * (w.toFun j - w'.toFun j), ?_, ?_⟩
      · simp_rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Finset.mul_sum]
        linarith [hl1_le2 w hw w' hw']
      · have heq : (w - w') - ∑ j : Fin K, ((1 / 2 : ℝ) * (w.toFun j - w'.toFun j)) • v j = 0 := by
          ext i
          have hcoord : ∀ s : Finset (Fin K),
              (∑ j ∈ s, ((1 / 2 : ℝ) * (w.toFun j - w'.toFun j)) • v j).toFun i =
                ∑ j ∈ s, ((1 / 2 : ℝ) * (w.toFun j - w'.toFun j)) * (if i = j then 2 else 0) :=
            fun s ↦ by induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, tvVec_add_toFun,
                  tvVec_smul_toFun, ih]
          rw [tvVec_sub_toFun, tvVec_sub_toFun, tvVec_zero_toFun, hcoord Finset.univ]
          have hterm : ∀ j : Fin K,
              ((1 / 2 : ℝ) * (w.toFun j - w'.toFun j)) * (if i = j then (2 : ℝ) else 0) =
                if j = i then w.toFun i - w'.toFun i else 0 := fun j ↦ by
            by_cases hji : j = i
            · subst hji; simp; ring
            · have hij : i ≠ j := Ne.symm hji; simp [hij, hji]
          simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; simp
        rw [heq, norm_zero]

end SimplexTV

/-! ### 2. `L`-Lipschitz Densities on `[0, 1]` in Total Variation (Problem Setting 2(b)) -/

section LipschitzDensityTV

/-- Lebesgue measure restricted to `[0, 1]`. -/
noncomputable abbrev unitIntervalMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

/-- `L¹([0, 1])` equipped with the total variation norm `‖f‖ = (1 / 2) * ‖f.toLp‖`. -/
@[ext]
structure TVL1 where
  /-- Underlying element of `MeasureTheory.Lp ℝ 1 unitIntervalMeasure`. -/
  toLp : MeasureTheory.Lp ℝ 1 unitIntervalMeasure

noncomputable instance instZeroTVL1 : Zero TVL1 := ⟨⟨0⟩⟩
noncomputable instance instAddTVL1 : Add TVL1 := ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩
noncomputable instance instNegTVL1 : Neg TVL1 := ⟨fun f ↦ ⟨-f.toLp⟩⟩
noncomputable instance instSubTVL1 : Sub TVL1 := ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩
noncomputable instance instSMulTVL1 : SMul ℝ TVL1 := ⟨fun c f ↦ ⟨c • f.toLp⟩⟩

@[simp] lemma tvL1_zero_toLp : (0 : TVL1).toLp = 0 := rfl
@[simp] lemma tvL1_add_toLp (f g : TVL1) : (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] lemma tvL1_neg_toLp (f : TVL1) : (-f).toLp = -f.toLp := rfl
@[simp] lemma tvL1_sub_toLp (f g : TVL1) : (f - g).toLp = f.toLp - g.toLp := rfl
@[simp] lemma tvL1_smul_toLp (c : ℝ) (f : TVL1) : (c • f).toLp = c • f.toLp := rfl

noncomputable instance instAddCommGroupTVL1 : AddCommGroup TVL1 where
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  nsmul n x := ⟨n • x.toLp⟩
  nsmul_zero _ := by ext1; exact zero_nsmul _
  nsmul_succ _ _ := by ext1; exact succ_nsmul _ _
  zsmul z x := ⟨z • x.toLp⟩
  zsmul_zero' _ := by ext1; exact zero_zsmul _
  zsmul_succ' n x := by
    ext1; change ((n : ℤ) + 1) • x.toLp = (n : ℤ) • x.toLp + x.toLp
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    ext1; change Int.negSucc n • x.toLp = -(((n + 1 : ℕ) : ℤ) • x.toLp)
    rw [Int.negSucc_eq, neg_zsmul]; norm_cast
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  add_comm _ _ := by ext1; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _

noncomputable instance instNormTVL1 : Norm TVL1 := ⟨fun f ↦ (1 / 2 : ℝ) * ‖f.toLp‖⟩

lemma tvL1_norm_def (f : TVL1) : ‖f‖ = (1 / 2 : ℝ) * ‖f.toLp‖ := rfl

noncomputable instance instNormedAddCommGroupTVL1 : NormedAddCommGroup TVL1 where
  dist_self x := by simp [tvL1_norm_def]
  dist_comm x y := by
    simp only [tvL1_norm_def, tvL1_add_toLp, tvL1_neg_toLp]
    congr 1
    rw [← norm_neg (-x.toLp + y.toLp)]
    congr 1; abel
  dist_triangle x y z := by
    simp only [tvL1_norm_def, tvL1_add_toLp, tvL1_neg_toLp, ← mul_add]
    gcongr
    calc ‖-x.toLp + z.toLp‖ = ‖(-x.toLp + y.toLp) + (-y.toLp + z.toLp)‖ := by congr 1; abel
      _ ≤ ‖-x.toLp + y.toLp‖ + ‖-y.toLp + z.toLp‖ := norm_add_le _ _
  eq_of_dist_eq_zero {x y} h := by
    simp only [tvL1_norm_def, tvL1_add_toLp, tvL1_neg_toLp] at h
    have h0 : ‖-x.toLp + y.toLp‖ = 0 := by linarith
    ext1; exact neg_add_eq_zero.mp (norm_eq_zero.mp h0)

noncomputable instance instNormedSpaceTVL1 : NormedSpace ℝ TVL1 where
  one_smul x := by ext1; simp
  mul_smul c d x := by ext1; simp [mul_smul]
  smul_zero c := by ext1; simp
  smul_add c x y := by ext1; simp [smul_add]
  add_smul c d x := by ext1; simp [add_smul]
  zero_smul x := by ext1; simp
  norm_smul_le c x := by
    simp only [tvL1_norm_def, tvL1_smul_toLp, norm_smul]; linarith

private lemma lp1_norm_eq_integral_abs (u : MeasureTheory.Lp ℝ 1 unitIntervalMeasure) :
    ‖u‖ = ∫ t in Set.Icc (0 : ℝ) 1, |u t| := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
    ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
  simp only [Real.norm_eq_abs]

/-- Set of `L`-Lipschitz probability densities on `[0, 1]` inside `(TVL1, d_TV)`. -/
def lipschitzDensitySet (L : ℝ) : Set TVL1 :=
  {f : TVL1 | ∃ g : ℝ → ℝ, (∀ᵐ t ∂unitIntervalMeasure, f.toLp t = g t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) ∧ (∫ t in Set.Icc (0 : ℝ) 1, g t = 1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g s - g t| ≤ L * |s - t|)}

/-- Half-open bin `((j / K), ((j + 1) / K)]` partitioning `(0, 1]`. -/
noncomputable def binInterval (K : ℕ) (j : Fin K) : Set ℝ :=
  Set.Ioc ((j.val : ℝ) / (K : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (K : ℝ))

lemma binInterval_subset_Icc {K : ℕ} (_hK : 1 ≤ K) (j : Fin K) :
    binInterval K j ⊆ Set.Icc (0 : ℝ) 1 := fun _ ht ↦ by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hK_pos.le) ht.1.le, ht.2.trans ?_⟩
  rw [div_le_one hK_pos]; exact_mod_cast Nat.succ_le_of_lt j.isLt

lemma binInterval_pairwiseDisjoint (K : ℕ) :
    ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint (binInterval K) := by
  intro j₁ _ j₂ _ hj
  rw [Function.onFun, Set.disjoint_left]
  intro t ht₁ ht₂
  rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
  · have hK_pos : (0 : ℝ) < (K : ℝ) := by have : 0 < K := Nat.zero_lt_of_lt j₁.isLt; positivity
    have hstep : (((j₁.val + 1 : ℕ) : ℝ) / (K : ℝ)) ≤ (j₂.val : ℝ) / (K : ℝ) := by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [ht₁.2, ht₂.1]
  · exact hj (Fin.ext heq)
  · have hK_pos : (0 : ℝ) < (K : ℝ) := by have : 0 < K := Nat.zero_lt_of_lt j₁.isLt; positivity
    have hstep : (((j₂.val + 1 : ℕ) : ℝ) / (K : ℝ)) ≤ (j₁.val : ℝ) / (K : ℝ) := by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [ht₂.2, ht₁.1]

lemma iUnion_binInterval {K : ℕ} (hK : 1 ≤ K) :
    (⋃ j : Fin K, binInterval K j) = Set.Ioc (0 : ℝ) 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  ext t; simp only [Set.mem_iUnion, binInterval, Set.mem_Ioc]
  constructor
  · rintro ⟨j, hj1, hj2⟩
    refine ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hK_pos.le) hj1, hj2.trans ?_⟩
    rw [div_le_one hK_pos]; exact_mod_cast Nat.succ_le_of_lt j.isLt
  · rintro ⟨ht0, ht1⟩
    let k : ℕ := ⌈t * (K : ℝ)⌉₊ - 1
    have hceil_pos : 1 ≤ ⌈t * (K : ℝ)⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos ht0 hK_pos)).ne'
    have hceil_le : ⌈t * (K : ℝ)⌉₊ ≤ K := by rw [Nat.ceil_le]; nlinarith
    refine ⟨⟨k, by dsimp [k]; omega⟩, ?_, ?_⟩
    · rw [div_lt_iff₀ hK_pos]; exact Nat.lt_ceil.mp (by dsimp [k]; omega)
    · rw [le_div_iff₀ hK_pos]
      have hk1 : ((k + 1 : ℕ) : ℝ) = (⌈t * (K : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast (by dsimp [k]; omega : k + 1 = ⌈t * (K : ℝ)⌉₊)
      rw [hk1]; exact Nat.le_ceil _

lemma volume_binInterval {K : ℕ} (hK : 1 ≤ K) (j : Fin K) :
    MeasureTheory.volume (binInterval K j) = ENNReal.ofReal ((K : ℝ)⁻¹) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  rw [binInterval, Real.volume_Ioc]; congr 1; rw [Nat.cast_succ]; field_simp [hK_pos.ne']; ring

/-- Unit-TV bin basis function `v_j(t) = 2K · 𝟏{t ∈ binInterval K j}`. -/
noncomputable def binBasisFun (K : ℕ) (j : Fin K) : ℝ → ℝ :=
  (binInterval K j).indicator (fun _ ↦ 2 * (K : ℝ))

lemma memLp_binBasisFun (K : ℕ) (j : Fin K) :
    MemLp (binBasisFun K j) 1 unitIntervalMeasure := by
  refine MemLp.indicator measurableSet_Ioc.nullMeasurableSet ?_
  have : IsFiniteMeasure (unitIntervalMeasure.restrict (binInterval K j)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _))
      (by simp [unitIntervalMeasure, Real.volume_Icc])
  exact memLp_const _

private lemma intervalIntegral_abs_sub_le {a b s : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    ∫ u in a..b, |s - u| ≤ (b - a) ^ 2 / 2 := by
  have hid_int : ∀ x y : ℝ, IntervalIntegrable (fun u : ℝ ↦ s - u) MeasureTheory.volume x y :=
    fun x y ↦ intervalIntegrable_const.sub (Continuous.intervalIntegrable continuous_id x y)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hid_int a s).abs (hid_int s b).abs (b := s)]
  have hleft : ∫ u in a..s, |s - u| = (s - a) ^ 2 / 2 := by
    have hcon : Set.EqOn (fun u ↦ |s - u|) (fun u ↦ s - u) (Set.uIcc a s) := fun u hu ↦ by
      rw [Set.uIcc_of_le has] at hu; exact abs_of_nonneg (sub_nonneg.mpr hu.2)
    calc ∫ u in a..s, |s - u| = ∫ u in a..s, (s - u) := intervalIntegral.integral_congr hcon
      _ = (∫ u in a..s, s) - (∫ u in a..s, u) :=
          intervalIntegral.integral_sub intervalIntegrable_const
            (Continuous.intervalIntegrable continuous_id a s)
      _ = (s - a) ^ 2 / 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, integral_id]
          ring
  have hright : ∫ u in s..b, |s - u| = (b - s) ^ 2 / 2 := by
    have hcon : Set.EqOn (fun u ↦ |s - u|) (fun u ↦ u - s) (Set.uIcc s b) := fun u hu ↦ by
      rw [Set.uIcc_of_le hsb] at hu
      exact (abs_sub_comm s u).trans (abs_of_nonneg (sub_nonneg.mpr hu.1))
    calc ∫ u in s..b, |s - u| = ∫ u in s..b, (u - s) := intervalIntegral.integral_congr hcon
      _ = (∫ u in s..b, u) - (∫ u in s..b, s) :=
          intervalIntegral.integral_sub (Continuous.intervalIntegrable continuous_id s b)
            intervalIntegrable_const
      _ = (b - s) ^ 2 / 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, integral_id]
          ring
  rw [hleft, hright]; nlinarith [mul_nonneg (sub_nonneg.mpr has) (sub_nonneg.mpr hsb)]

/-- Section 5.2, Problem Setting 2(b): the set of `L`-Lipschitz probability densities on `[0, 1]`
equipped with total variation norm satisfies `HasFiniteLinearApprox` with `K` bins (`1 ≤ K`),
`R = 1`, and `ρ = L / (2 * K)`. -/
theorem lipschitzDensity_hasFiniteLinearApprox {L : ℝ} (hL : 0 ≤ L) {K : ℕ} (hK : 1 ≤ K) :
    HasFiniteLinearApprox (lipschitzDensitySet L) K 1 (L / (2 * (K : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hlip_cont : ∀ g : ℝ → ℝ,
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g s - g t| ≤ L * |s - t|) →
      ContinuousOn g (Set.Icc (0 : ℝ) 1) := fun g hg x hx ↦
    Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨ε / (L + 1), by positivity, fun y hy hxy ↦ by
      rw [Real.dist_eq] at hxy ⊢
      calc |g y - g x| ≤ L * |y - x| := hg y hy x hx
        _ ≤ (L + 1) * |y - x| := by gcongr; linarith
        _ < (L + 1) * (ε / (L + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ _ (by positivity)⟩
  refine ⟨zero_lt_one, by positivity, fun w hw w' hw' ↦ ?_, ?_⟩
  · rcases hw with ⟨g, hfg, hg_nonneg, hg_int, hg_lip⟩
    rcases hw' with ⟨g', hfg', hg'_nonneg, hg'_int, hg'_lip⟩
    have hg_intbl : IntegrableOn g (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
      (hlip_cont g hg_lip).integrableOn_Icc
    have hg'_intbl : IntegrableOn g' (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
      (hlip_cont g' hg'_lip).integrableOn_Icc
    have hnorm_eq : ‖w - w'‖ = (1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, |g t - g' t| := by
      rw [tvL1_norm_def, tvL1_sub_toLp, lp1_norm_eq_integral_abs]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub w.toLp w'.toLp, hfg, hfg'] with t ht h1 h2
      rw [ht, Pi.sub_apply, h1, h2]
    have habs_int :
        ∫ t in Set.Icc (0 : ℝ) 1, |g t - g' t| ≤ ∫ t in Set.Icc (0 : ℝ) 1, (g t + g' t) := by
      refine integral_mono_ae (hg_intbl.sub hg'_intbl).abs (hg_intbl.add hg'_intbl) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (abs_sub _ _).trans
        (by rw [abs_of_nonneg (hg_nonneg t ht), abs_of_nonneg (hg'_nonneg t ht)])
    rw [integral_add hg_intbl hg'_intbl, hg_int, hg'_int] at habs_int; linarith
  · let v : Fin K → TVL1 := fun j ↦ ⟨(memLp_binBasisFun K j).toLp (binBasisFun K j)⟩
    refine ⟨v, fun j ↦ ?_, fun w hw w' hw' ↦ ?_⟩
    · dsimp [v]; rw [tvL1_norm_def, lp1_norm_eq_integral_abs]
      have hcon : ∫ t in Set.Icc (0 : ℝ) 1, |((memLp_binBasisFun K j).toLp (binBasisFun K j)) t| =
          ∫ t in Set.Icc (0 : ℝ) 1, binBasisFun K j t := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_binBasisFun K j).coeFn_toLp] with t ht
        rw [ht]
        by_cases hmem : t ∈ binInterval K j <;> simp [binBasisFun, hmem, abs_of_nonneg hK_pos.le]
      rw [hcon]; dsimp [binBasisFun]
      have hmeas_bin : MeasurableSet (binInterval K j) := measurableSet_Ioc
      rw [integral_indicator hmeas_bin, Measure.restrict_restrict hmeas_bin,
        Set.inter_eq_left.mpr (binInterval_subset_Icc hK j), setIntegral_const, smul_eq_mul,
        measureReal_def, volume_binInterval hK j, ENNReal.toReal_ofReal (by positivity)]
      field_simp [hK_ne]
    · rcases hw with ⟨g, hfg, hg_nonneg, hg_int, hg_lip⟩
      rcases hw' with ⟨g', hfg', hg'_nonneg, hg'_int, hg'_lip⟩
      have hg_intbl : IntegrableOn g (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
        (hlip_cont g hg_lip).integrableOn_Icc
      have hg'_intbl : IntegrableOn g' (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
        (hlip_cont g' hg'_lip).integrableOn_Icc
      let h : ℝ → ℝ := fun s ↦ g s - g' s
      have hh_intbl : Integrable h unitIntervalMeasure := hg_intbl.sub hg'_intbl
      let t : Fin K → ℝ := fun j ↦ (1 / 2 : ℝ) * ∫ s in binInterval K j, h s
      have hpart : (Set.Ioc (0 : ℝ) 1) = ⋃ j ∈ (Finset.univ : Finset (Fin K)), binInterval K j := by
        rw [← iUnion_binInterval hK]; simp
      have hdisj := binInterval_pairwiseDisjoint K
      refine ⟨t, ?_, ?_⟩
      · have hstep1 :
            ∑ j : Fin K, |t j| ≤ (1 / 2 : ℝ) * ∑ j : Fin K, ∫ s in binInterval K j, |h s| := by
          simp_rw [t, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Finset.mul_sum]
          gcongr with j _; exact abs_integral_le_integral_abs
        have hstep2 :
            ∑ j : Fin K, ∫ s in binInterval K j, |h s| = ∫ s in Set.Icc (0 : ℝ) 1, |h s| := by
          rw [← setIntegral_congr_set Ioc_ae_eq_Icc, hpart,
            integral_biUnion_finset Finset.univ (s := binInterval K) (fun _ _ ↦ measurableSet_Ioc)
              hdisj (fun j _ ↦ hh_intbl.abs.mono_measure
                (Measure.restrict_mono (binInterval_subset_Icc hK j) le_rfl))]
        have habs_int :
            ∫ s in Set.Icc (0 : ℝ) 1, |h s| ≤ ∫ s in Set.Icc (0 : ℝ) 1, (g s + g' s) := by
          refine integral_mono_ae hh_intbl.abs (hg_intbl.add hg'_intbl) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact (abs_sub _ _).trans
            (by rw [abs_of_nonneg (hg_nonneg s hs), abs_of_nonneg (hg'_nonneg s hs)])
        rw [integral_add hg_intbl hg'_intbl, hg_int, hg'_int] at habs_int; linarith
      · have hsum_ae : ∀ s : Finset (Fin K), ∀ᵐ x ∂unitIntervalMeasure,
            ((∑ j ∈ s, t j • v j).toLp) x = ∑ j ∈ s, t j * binBasisFun K j x := fun s ↦ by
          induction s using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero ℝ 1 unitIntervalMeasure] with x hx
            simp only [Finset.sum_empty, tvL1_zero_toLp]
            exact hx
          | insert a s ha ih =>
            have h1 := Finset.sum_insert (f := fun j ↦ t j • v j) ha
            rw [h1, tvL1_add_toLp, tvL1_smul_toLp]
            filter_upwards [Lp.coeFn_add (t a • (v a).toLp) (s.sum fun j ↦ t j • v j).toLp,
              Lp.coeFn_smul (t a) (v a).toLp, (memLp_binBasisFun K a).coeFn_toLp, ih] with
              x ha1 ha2 ha3 ha4
            rw [ha1, Pi.add_apply, ha2, Pi.smul_apply, smul_eq_mul, ha3, ha4, Finset.sum_insert ha]
        have hnorm_diff : ‖(w - w') - ∑ j : Fin K, t j • v j‖ =
            (1 / 2 : ℝ) * ∫ s in Set.Icc (0 : ℝ) 1, |h s - ∑ j : Fin K, t j * binBasisFun K j s| :=
          by
          rw [tvL1_norm_def, tvL1_sub_toLp, tvL1_sub_toLp, lp1_norm_eq_integral_abs]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (w.toLp - w'.toLp) (∑ j : Fin K, t j • v j).toLp,
            Lp.coeFn_sub w.toLp w'.toLp, hfg, hfg', hsum_ae Finset.univ] with s h1 h2 h3 h4 h5
          rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5]
        rw [hnorm_diff]
        have herr_intbl :
            Integrable (fun s ↦ |h s - ∑ j : Fin K, t j * binBasisFun K j s|) unitIntervalMeasure :=
          (hh_intbl.sub (integrable_finset_sum_tv _ _ fun j _ ↦
            (memLp_one_iff_integrable.mp (memLp_binBasisFun K j)).const_mul (t j))).abs
        rw [← setIntegral_congr_set Ioc_ae_eq_Icc, hpart,
          integral_biUnion_finset Finset.univ (s := binInterval K) (fun _ _ ↦ measurableSet_Ioc)
            hdisj (fun j _ ↦ herr_intbl.mono_measure
              (Measure.restrict_mono (binInterval_subset_Icc hK j) le_rfl))]
        have hbin_err : ∀ j : Fin K,
            ∫ s in binInterval K j, |h s - ∑ k : Fin K, t k * binBasisFun K k s| ≤
              L / ((K : ℝ) ^ 2) := by
          intro j
          set aj : ℝ := (j.val : ℝ) / (K : ℝ)
          set bj : ℝ := ((j.val + 1 : ℕ) : ℝ) / (K : ℝ)
          have haj_le_bj : aj ≤ bj := by dsimp [aj, bj]; gcongr; exact_mod_cast Nat.le_succ j.val
          have hlen : bj - aj = (K : ℝ)⁻¹ := by
            dsimp [aj, bj]; rw [Nat.cast_succ]; field_simp [hK_ne]; ring
          have hsub_j := binInterval_subset_Icc hK j
          have hfin_j : MeasureTheory.volume (binInterval K j) ≠ ⊤ := by
            rw [volume_binInterval hK j]; exact ENNReal.ofReal_ne_top
          have hpt_j : ∀ s ∈ binInterval K j,
              |h s - ∑ k : Fin K, t k * binBasisFun K k s| ≤ L / (K : ℝ) := fun s hs ↦ by
            have hsum_k :
                ∑ k : Fin K, t k * binBasisFun K k s = (K : ℝ) * ∫ u in binInterval K j, h u := by
              have hterm : ∀ k : Fin K,
                  t k * binBasisFun K k s = if k = j then t j * (2 * (K : ℝ)) else 0 := fun k ↦ by
                by_cases hkj : k = j
                · subst hkj; simp [binBasisFun, hs]
                · have hnot : s ∉ binInterval K k :=
                    Set.disjoint_left.mp
                      (hdisj (Finset.mem_univ j) (Finset.mem_univ k) (Ne.symm hkj)) hs
                  simp [binBasisFun, hnot, hkj]
              simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; simp [t]; ring
            rw [hsum_k]
            have hconst_int : ∫ u in binInterval K j, h s = (K : ℝ)⁻¹ * h s := by
              rw [integral_const, measureReal_def, Measure.restrict_apply_univ,
                volume_binInterval hK j, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
            have h1 : IntegrableOn (fun _ ↦ h s) (binInterval K j) :=
              integrableOn_const (hs := hfin_j)
            have h2 : IntegrableOn h (binInterval K j) :=
              hh_intbl.mono_measure (Measure.restrict_mono hsub_j le_rfl)
            have hdiff_int : h s - (K : ℝ) * ∫ u in binInterval K j, h u =
                (K : ℝ) * ∫ u in binInterval K j, (h s - h u) := by
              rw [integral_sub h1 h2, hconst_int, mul_sub, ← mul_assoc,
                mul_inv_cancel₀ hK_ne, one_mul]
            rw [hdiff_int, abs_mul, abs_of_pos hK_pos]
            have h3 : IntegrableOn (fun u ↦ (2 * L) * |s - u|) (binInterval K j) :=
              ((integrableOn_const (hs := hfin_j)).sub
                (Continuous.integrableOn_Ioc continuous_id)).abs.const_mul _
            have hint_sub_le : |∫ u in binInterval K j, (h s - h u)| ≤
                (2 * L) * ∫ u in binInterval K j, |s - u| := by
              rw [← integral_const_mul]
              refine abs_integral_le_integral_abs.trans (integral_mono_ae (h1.sub h2).abs h3 ?_)
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              have hsI := hsub_j hs; have huI := hsub_j hu
              calc |h s - h u| = |(g s - g u) - (g' s - g' u)| := by dsimp [h]; ring_nf
                _ ≤ |g s - g u| + |g' s - g' u| := abs_sub _ _
                _ ≤ L * |s - u| + L * |s - u| :=
                  add_le_add (hg_lip s hsI u huI) (hg'_lip s hsI u huI)
                _ = (2 * L) * |s - u| := by ring
            have hint_abs_u : ∫ u in binInterval K j, |s - u| ≤ ((K : ℝ)⁻¹) ^ 2 / 2 := by
              change ∫ u in Set.Ioc aj bj, |s - u| ≤ _
              rw [← intervalIntegral.integral_of_le haj_le_bj, ← hlen]
              exact intervalIntegral_abs_sub_le hs.1.le hs.2
            calc (K : ℝ) * |∫ u in binInterval K j, (h s - h u)|
                ≤ (K : ℝ) * ((2 * L) * (((K : ℝ)⁻¹) ^ 2 / 2)) :=
                  mul_le_mul_of_nonneg_left (hint_sub_le.trans
                    (mul_le_mul_of_nonneg_left hint_abs_u (by positivity))) hK_pos.le
              _ = L / (K : ℝ) := by field_simp [hK_ne]
          have hconst_bin : ∫ _ in binInterval K j, (L / (K : ℝ)) = L / ((K : ℝ) ^ 2) := by
            rw [integral_const, measureReal_def, Measure.restrict_apply_univ,
              volume_binInterval hK j, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
            field_simp [hK_ne]
          rw [← hconst_bin]
          refine integral_mono_ae (herr_intbl.mono_measure (Measure.restrict_mono hsub_j le_rfl))
            (integrableOn_const (hs := hfin_j)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hpt_j s hs
        calc (1 / 2 : ℝ) * ∑ j : Fin K,
              ∫ s in binInterval K j, |h s - ∑ k : Fin K, t k * binBasisFun K k s|
            ≤ (1 / 2 : ℝ) * ∑ _ : Fin K, L / ((K : ℝ) ^ 2) := by gcongr with j _; exact hbin_err j
          _ = L / (2 * (K : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hK_ne]

end LipschitzDensityTV

end Papers.arxiv_2405_09511
