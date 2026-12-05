module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Butzek, Peter Eichelsbacher,
   "Non-uniform Berry–Esseen bounds for Gaussian, Poisson and Rademacher processes",
   arXiv:2409.09439, https://arxiv.org/abs/2409.09439, DOI: https://doi.org/10.1214/26-ejp1607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Malliavin.Rademacher.Basic

import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Logic.Equiv.Nat

/-!
# Infinite Weighted 2-Run Series Construction and Moment Identities (Section 5.3)

Doubly-infinite symmetric `{1, -1}` Rademacher coordinates `(X_i)_{i ∈ ℤ}`, Bernoulli coordinates
`ξ_i = (X_i + 1) / 2`, `ℓ²(ℤ) ↪ ℓ⁴(ℤ)` norm identities, finite-support variance and uniform
sixth-moment bounds, and `L²(symRademacherLaw)` convergence of the standardized infinite weighted
2-run functional `twoRunsNormalized` (`main.tex:945-1006` of `arXiv:2409.09439`).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2409_09439

/-! ### 1. Doubly-Infinite Symmetric Rademacher Sequence and `ℓ²(ℤ) ↪ ℓ⁴(ℤ)` -/

/-- Constant parameter `p_k = 1 / 2` for symmetric `{1, -1}` Rademacher sequences. -/
def symRademacherParam : ℕ → ℝ := fun _ ↦ 1 / 2

/-- Definitional expansion of `symRademacherParam`. -/
theorem symRademacherParam_def : symRademacherParam = fun _ : ℕ ↦ (1 / 2 : ℝ) := by rfl

@[simp]
theorem symRademacherParam_apply (k : ℕ) : symRademacherParam k = 1 / 2 := by rfl

/-- Infinite product law on `ℕ → ℝ` of i.i.d. symmetric `{1, -1}` Rademacher coordinates. -/
def symRademacherLaw : Measure (ℕ → ℝ) := rademacherSeqLaw symRademacherParam

/-- Definitional expansion of `symRademacherLaw`. -/
theorem symRademacherLaw_def : symRademacherLaw = rademacherSeqLaw symRademacherParam := by rfl

/-- Every coordinate parameter of `symRademacherParam` lies in `(0, 1)`. -/
theorem symRademacherParam_mem_Ioo : ∀ k, symRademacherParam k ∈ Set.Ioo 0 1 :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- Every coordinate parameter of `symRademacherParam` lies in `[0, 1]`. -/
theorem symRademacherParam_mem_Icc : ∀ k, symRademacherParam k ∈ Set.Icc 0 1 :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- `symRademacherLaw` is a probability measure on `ℕ → ℝ`. -/
instance isProbabilityMeasure_symRademacherLaw : IsProbabilityMeasure symRademacherLaw := by
  rw [symRademacherLaw_def]
  exact isProbabilityMeasure_rademacherSeqMeasure symRademacherParam_mem_Icc

/-- Doubly-infinite `{1, -1}` Rademacher coordinate `X_i(x) = x (Equiv.intEquivNat i)` (`i ∈ ℤ`). -/
def twoRunsRademacher (i : ℤ) (x : ℕ → ℝ) : ℝ := x (Equiv.intEquivNat i)

/-- Definitional expansion of `twoRunsRademacher`. -/
theorem twoRunsRademacher_def (i : ℤ) :
    twoRunsRademacher i = fun x : ℕ → ℝ ↦ x (Equiv.intEquivNat i) := by rfl

@[simp]
theorem twoRunsRademacher_apply (i : ℤ) (x : ℕ → ℝ) :
    twoRunsRademacher i x = x (Equiv.intEquivNat i) := by rfl

/-- Associated `{0, 1}` Bernoulli coordinate `ξ_i = (X_i + 1) / 2` (`i ∈ ℤ`, `main.tex:952`). -/
def twoRunsBernoulli (i : ℤ) (x : ℕ → ℝ) : ℝ := (twoRunsRademacher i x + 1) / 2

/-- Definitional expansion of `twoRunsBernoulli`. -/
theorem twoRunsBernoulli_def (i : ℤ) :
    twoRunsBernoulli i = fun x : ℕ → ℝ ↦ (twoRunsRademacher i x + 1) / 2 := by rfl

@[simp]
theorem twoRunsBernoulli_apply (i : ℤ) (x : ℕ → ℝ) :
    twoRunsBernoulli i x = (twoRunsRademacher i x + 1) / 2 := by rfl

/-- Exact centering rewrite `ξ_i ξ_{i+1} - 1 / 4 = (1 / 4) (X_i + X_i X_{i+1} + X_{i+1})`
(`main.tex:954`). -/
theorem twoRunsBernoulli_mul_sub_quarter (i : ℤ) (x : ℕ → ℝ) :
    twoRunsBernoulli i x * twoRunsBernoulli (i + 1) x - 1 / 4 =
      (1 / 4) * (twoRunsRademacher i x + twoRunsRademacher i x * twoRunsRademacher (i + 1) x +
        twoRunsRademacher (i + 1) x) := by
  simp only [twoRunsBernoulli_apply]
  ring

/-- Square-summability of `(a_i)_{i ∈ ℤ}` for `a ∈ ℓ²(ℤ)`. -/
theorem summable_sq_of_lp_two (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    Summable (fun i : ℤ ↦ ((a : ℤ → ℝ) i) ^ 2) := by
  have hs := (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine hs.congr fun i ↦ ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Squared `ℓ²(ℤ)` norm as an infinite series `∑' i : ℤ, a_i^2`. -/
theorem norm_sq_lp_two_eq_tsum (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖a‖ ^ 2 = ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) a, h2]
  have hcongr : (∑' i : ℤ, ‖(a : ℤ → ℝ) i‖ ^ (2 : ℝ)) = ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2 :=
    tsum_congr fun i ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hcongr, ← Real.sqrt_eq_rpow, Real.sq_sqrt (tsum_nonneg fun i ↦ sq_nonneg _)]

/-- Fourth-power summability of `(a_i)_{i ∈ ℤ}` for `a ∈ ℓ²(ℤ)`. -/
theorem summable_pow_four_of_lp_two (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    Summable (fun i : ℤ ↦ ((a : ℤ → ℝ) i) ^ 4) := by
  have hs := summable_sq_of_lp_two a
  let S : ℝ := ∑' j : ℤ, ((a : ℤ → ℝ) j) ^ 2
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) (hs.mul_left S)
  have hle : ((a : ℤ → ℝ) i) ^ 2 ≤ S := hs.le_tsum i fun j _ ↦ sq_nonneg _
  calc ((a : ℤ → ℝ) i) ^ 4 = ((a : ℤ → ℝ) i) ^ 2 * ((a : ℤ → ℝ) i) ^ 2 := by ring
    _ ≤ S * ((a : ℤ → ℝ) i) ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Canonical `ℓ²(ℤ) ↪ ℓ⁴(ℤ)` inclusion `a ↦ a` (`main.tex:956`). -/
def twoRunsCoeffFourth (a : lp (fun _ : ℤ ↦ ℝ) 2) : lp (fun _ : ℤ ↦ ℝ) 4 :=
  ⟨(a : ℤ → ℝ), memℓp_gen (by
    have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    refine (summable_pow_four_of_lp_two a).congr fun i ↦ ?_
    rw [h4, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      ← abs_pow, abs_of_nonneg (by positivity)])⟩

/-- Exact identity `‖a‖_{ℓ⁴(ℤ)}^2 / ‖a‖_{ℓ²(ℤ)}^2 = √(∑_{i ∈ ℤ} a_i^4) / (∑_{i ∈ ℤ} a_i^2)`. -/
theorem twoRunsCoeffFourth_norm_sq_div_norm_sq (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖twoRunsCoeffFourth a‖ ^ 2 / ‖a‖ ^ 2 =
      Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) / (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2) := by
  rw [norm_sq_lp_two_eq_tsum a]
  congr 1
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (4 : ℝ≥0∞).toReal) (twoRunsCoeffFourth a), h4]
  have hcongr : (∑' i : ℤ, ‖(twoRunsCoeffFourth a : ℤ → ℝ) i‖ ^ (4 : ℝ)) =
      ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4 :=
    tsum_congr fun i ↦ by
      change ‖(a : ℤ → ℝ) i‖ ^ (4 : ℝ) = ((a : ℤ → ℝ) i) ^ 4
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
        ← abs_pow, abs_of_nonneg (by positivity)]
  have hnn : 0 ≤ ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4 := tsum_nonneg fun _ ↦ by positivity
  rw [hcongr, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn,
    show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by push_cast; ring, ← Real.sqrt_eq_rpow]

/-! ### 2. Finite-Support 2-Runs: Orthogonality, Variance, and Universal 6th-Moment Bound -/

/-- Centered finite-support weighted 2-run sum over `I : Finset ℤ`. -/
def twoRunsFinSum (I : Finset ℤ) (c : ℤ → ℝ) (x : ℕ → ℝ) : ℝ :=
  (1 / 4) * ∑ i ∈ I, c i *
    (twoRunsRademacher i x + twoRunsRademacher i x * twoRunsRademacher (i + 1) x +
      twoRunsRademacher (i + 1) x)

@[simp]
theorem twoRunsFinSum_apply (I : Finset ℤ) (c : ℤ → ℝ) (x : ℕ → ℝ) :
    twoRunsFinSum I c x = (1 / 4) * ∑ i ∈ I, c i *
      (twoRunsRademacher i x + twoRunsRademacher i x * twoRunsRademacher (i + 1) x +
        twoRunsRademacher (i + 1) x) := by rfl

/-- Measurability of `twoRunsRademacher i`. -/
theorem measurable_twoRunsRademacher (i : ℤ) : Measurable (twoRunsRademacher i) :=
  measurable_pi_apply (Equiv.intEquivNat i)

/-- Measurability of `twoRunsFinSum I c`. -/
theorem measurable_twoRunsFinSum (I : Finset ℤ) (c : ℤ → ℝ) :
    Measurable (twoRunsFinSum I c) := by
  refine measurable_const.mul (Finset.measurable_sum I fun i _ ↦ measurable_const.mul ?_)
  exact ((measurable_twoRunsRademacher i).add
    ((measurable_twoRunsRademacher i).mul (measurable_twoRunsRademacher (i + 1)))).add
    (measurable_twoRunsRademacher (i + 1))

/-- Almost-everywhere unit square and unit modulus of coordinate `k` under `symRademacherLaw`. -/
theorem ae_sq_coord_eq_one (k : ℕ) :
    ∀ᵐ x ∂symRademacherLaw, (x k) ^ 2 = 1 ∧ |x k| = 1 := by
  rw [symRademacherLaw_def]
  filter_upwards [ae_coord_eq_one_or_neg_one_rademacherSeqMeasure symRademacherParam_mem_Icc k]
    with x hx
  rcases hx with h | h <;> simp [h]

private lemma integral_coord_mul_eq_zero_of_indep (k : ℕ) {g : (ℕ → ℝ) → ℝ}
    (hint : Integrable (fun x ↦ x k * g x) symRademacherLaw)
    (hind : ∀ (x : ℕ → ℝ) (b : ℝ), g (Function.update x k b) = g x) :
    ∫ x, x k * g x ∂symRademacherLaw = 0 := by
  rw [symRademacherLaw_def] at hint ⊢
  rw [integral_rademacherSeqMeasure_eq_add_update symRademacherParam_mem_Icc k hint]
  simp only [symRademacherParam_apply, Function.update_self, hind, one_mul, neg_one_mul,
    integral_neg]
  ring

/-- Bounded measurable observables belong to `L^q(symRademacherLaw)`. -/
theorem bdd_ae_memLp {F : (ℕ → ℝ) → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ᵐ x ∂symRademacherLaw, |F x| ≤ B) (q : ℝ≥0∞) :
    MemLp F q symRademacherLaw :=
  MemLp.of_bound hF.aestronglyMeasurable B (hB.mono fun x hx ↦ by rwa [Real.norm_eq_abs])

/-- Almost-everywhere `ℓ¹` bound on `twoRunsFinSum I c`. -/
theorem ae_abs_twoRunsFinSum_le (I : Finset ℤ) (c : ℤ → ℝ) :
    ∀ᵐ x ∂symRademacherLaw, |twoRunsFinSum I c x| ≤ ∑ i ∈ I, |c i| := by
  let S : Finset ℕ := (I ∪ I.image (· + 1)).map Equiv.intEquivNat.toEmbedding
  have hall : ∀ᵐ x ∂symRademacherLaw, ∀ k ∈ S, (x k) ^ 2 = 1 ∧ |x k| = 1 := by
    rw [eventually_all_finset]
    exact fun k _ ↦ ae_sq_coord_eq_one k
  filter_upwards [hall] with x hx
  have hi_mem {i : ℤ} (hi : i ∈ I) : |twoRunsRademacher i x| = 1 ∧
      |twoRunsRademacher (i + 1) x| = 1 := by
    have h1 : Equiv.intEquivNat i ∈ S :=
      Finset.mem_map.mpr ⟨i, Finset.mem_union_left _ hi, rfl⟩
    have h2 : Equiv.intEquivNat (i + 1) ∈ S :=
      Finset.mem_map.mpr ⟨i + 1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi), rfl⟩
    exact ⟨(hx _ h1).2, (hx _ h2).2⟩
  dsimp only [twoRunsFinSum]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  calc (1 / 4 : ℝ) * |∑ i ∈ I, c i *
          (twoRunsRademacher i x + twoRunsRademacher i x * twoRunsRademacher (i + 1) x +
            twoRunsRademacher (i + 1) x)|
      ≤ (1 / 4) * ∑ i ∈ I, |c i *
          (twoRunsRademacher i x + twoRunsRademacher i x * twoRunsRademacher (i + 1) x +
            twoRunsRademacher (i + 1) x)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 4) * ∑ i ∈ I, 4 * |c i| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by norm_num)
        obtain ⟨hxi, hxi1⟩ := hi_mem hi
        rw [abs_mul]
        have htri : |twoRunsRademacher i x +
            twoRunsRademacher i x * twoRunsRademacher (i + 1) x +
            twoRunsRademacher (i + 1) x| ≤ 4 := by
          have h12 : |twoRunsRademacher i x +
              twoRunsRademacher i x * twoRunsRademacher (i + 1) x| ≤ 2 :=
            (abs_add_le _ _).trans (by rw [abs_mul, hxi, hxi1]; norm_num)
          exact (abs_add_le _ _).trans (by linarith)
        nlinarith [abs_nonneg (c i)]
    _ = ∑ i ∈ I, |c i| := by rw [← Finset.mul_sum]; ring

private lemma twoRunsFinSum_regroup {I : Finset ℤ} {c : ℤ → ℝ} (hc : ∀ i ∉ I, c i = 0)
    (x : ℕ → ℝ) :
    let J : Finset ℤ := I ∪ I.image (· + 1)
    twoRunsFinSum I c x = (1 / 4) *
      ((∑ j ∈ J, (c j + c (j - 1)) * twoRunsRademacher j x) +
        ∑ i ∈ I, c i * (twoRunsRademacher i x * twoRunsRademacher (i + 1) x)) := by
  classical
  let J : Finset ℤ := I ∪ I.image (· + 1)
  have hsub1 : I ⊆ J := Finset.subset_union_left
  have hsum1 : ∑ i ∈ I, c i * twoRunsRademacher i x = ∑ j ∈ J, c j * twoRunsRademacher j x :=
    Finset.sum_subset hsub1 fun j _ hjI ↦ by rw [hc j hjI, zero_mul]
  let sh : ℤ ↪ ℤ := ⟨fun i ↦ i + 1, add_left_injective 1⟩
  have hsub2 : I.map sh ⊆ J := by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  have hsum2 : ∑ i ∈ I, c i * twoRunsRademacher (i + 1) x =
      ∑ j ∈ J, c (j - 1) * twoRunsRademacher j x := by
    calc ∑ i ∈ I, c i * twoRunsRademacher (i + 1) x
        = ∑ j ∈ I.map sh, c (j - 1) * twoRunsRademacher j x := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [sh, Function.Embedding.coeFn_mk]
          rw [add_sub_cancel_right]
      _ = ∑ j ∈ J, c (j - 1) * twoRunsRademacher j x := by
          refine Finset.sum_subset hsub2 fun j _ hj ↦ ?_
          have hjm : j - 1 ∉ I := fun hm ↦ hj (Finset.mem_map.mpr ⟨j - 1, hm, sub_add_cancel j 1⟩)
          rw [hc (j - 1) hjm, zero_mul]
  dsimp only [twoRunsFinSum]
  have hsplit : ∑ i ∈ I, c i *
        (twoRunsRademacher i x + twoRunsRademacher i x * twoRunsRademacher (i + 1) x +
          twoRunsRademacher (i + 1) x) =
      (∑ i ∈ I, c i * twoRunsRademacher i x +
        ∑ i ∈ I, c i * twoRunsRademacher (i + 1) x) +
        ∑ i ∈ I, c i * (twoRunsRademacher i x * twoRunsRademacher (i + 1) x) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, hsum1, hsum2, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Zero mean and exact `L²` second moment of `twoRunsFinSum I c`. -/
theorem twoRunsFinSum_mean_and_sq {I : Finset ℤ} {c : ℤ → ℝ} (hc : ∀ i ∉ I, c i = 0) :
    let J : Finset ℤ := I ∪ I.image (· + 1)
    ∫ x, twoRunsFinSum I c x ∂symRademacherLaw = 0 ∧
      ∫ x, (twoRunsFinSum I c x) ^ 2 ∂symRademacherLaw =
        (1 / 16) * ((∑ j ∈ J, (c j + c (j - 1)) ^ 2) + ∑ i ∈ I, (c i) ^ 2) := by
  classical
  let J : Finset ℤ := I ∪ I.image (· + 1)
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  have hX_m (j : ℤ) : MemLp (twoRunsRademacher j) 4 symRademacherLaw :=
    bdd_ae_memLp (measurable_twoRunsRademacher j) (B := 1)
      ((ae_sq_coord_eq_one (e j)).mono fun _ h ↦ h.2.le) 4
  have hP_m (i : ℤ) : MemLp (fun x ↦ twoRunsRademacher i x * twoRunsRademacher (i + 1) x) 4
      symRademacherLaw :=
    bdd_ae_memLp ((measurable_twoRunsRademacher i).mul (measurable_twoRunsRademacher (i + 1)))
      (B := 1) (((ae_sq_coord_eq_one (e i)).and (ae_sq_coord_eq_one (e (i + 1)))).mono
        fun x ⟨h1, h2⟩ ↦ by
          rw [Pi.mul_apply, abs_mul, twoRunsRademacher_apply, twoRunsRademacher_apply, h1.2,
            h2.2, mul_one]) 4
  have hX_zero (j : ℤ) : ∫ x, twoRunsRademacher j x ∂symRademacherLaw = 0 := by
    have hint : Integrable (fun x : ℕ → ℝ ↦ x (Equiv.intEquivNat j) * 1) symRademacherLaw := by
      have h1 := (hX_m j).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 4)
      rw [twoRunsRademacher_def] at h1
      exact h1.congr (Filter.Eventually.of_forall fun x ↦ (mul_one _).symm)
    have hz := integral_coord_mul_eq_zero_of_indep (Equiv.intEquivNat j)
      (g := fun _ ↦ (1 : ℝ)) hint (fun _ _ ↦ rfl)
    simpa only [mul_one, twoRunsRademacher_apply] using hz
  have hP_zero (i : ℤ) :
      ∫ x, twoRunsRademacher i x * twoRunsRademacher (i + 1) x ∂symRademacherLaw = 0 := by
    have hint : Integrable (fun x ↦ x (e i) * twoRunsRademacher (i + 1) x) symRademacherLaw := by
      simpa only [twoRunsRademacher_apply] using
        (hP_m i).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 4)
    simpa only [twoRunsRademacher_apply] using
      integral_coord_mul_eq_zero_of_indep (e i) (g := twoRunsRademacher (i + 1)) hint
        fun x b ↦ by
          rw [twoRunsRademacher_apply, twoRunsRademacher_apply]
          exact Function.update_of_ne (e.injective.ne (by omega)) _ _
  have hX_orth (j₁ j₂ : ℤ) :
      ∫ x, twoRunsRademacher j₁ x * twoRunsRademacher j₂ x ∂symRademacherLaw =
        if j₁ = j₂ then 1 else 0 := by
    by_cases h : j₁ = j₂
    · subst h; simp only [↓reduceIte]
      calc ∫ x, twoRunsRademacher j₁ x * twoRunsRademacher j₁ x ∂symRademacherLaw
          = ∫ _x, (1 : ℝ) ∂symRademacherLaw :=
            integral_congr_ae ((ae_sq_coord_eq_one (e j₁)).mono fun x hx ↦ by
              simpa [sq] using hx.1)
        _ = 1 := by simp
    · simp only [h, ↓reduceIte]
      have hint : Integrable (fun x ↦ x (e j₁) * twoRunsRademacher j₂ x) symRademacherLaw := by
        simpa only [twoRunsRademacher_apply] using
          (((hX_m j₁).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 4)).bdd_mul
            (measurable_twoRunsRademacher j₂).aestronglyMeasurable
            ((ae_sq_coord_eq_one (e j₂)).mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hx.2.le)
            |>.congr (Filter.Eventually.of_forall fun x ↦ mul_comm _ _))
      simpa only [twoRunsRademacher_apply] using
        integral_coord_mul_eq_zero_of_indep (e j₁) (g := twoRunsRademacher j₂) hint
          fun x b ↦ by
            rw [twoRunsRademacher_apply, twoRunsRademacher_apply]
            exact Function.update_of_ne (e.injective.ne (Ne.symm h)) _ _
  have hXP_orth (j i : ℤ) :
      ∫ x, twoRunsRademacher j x *
        (twoRunsRademacher i x * twoRunsRademacher (i + 1) x) ∂symRademacherLaw = 0 := by
    have hint : Integrable (fun x ↦ twoRunsRademacher j x *
        (twoRunsRademacher i x * twoRunsRademacher (i + 1) x)) symRademacherLaw :=
      ((hX_m j).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 4)).bdd_mul
        ((measurable_twoRunsRademacher i).mul
          (measurable_twoRunsRademacher (i + 1))).aestronglyMeasurable
        (((ae_sq_coord_eq_one (e i)).and (ae_sq_coord_eq_one (e (i + 1)))).mono fun x ⟨h1, h2⟩ ↦ by
          rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, twoRunsRademacher_apply,
            twoRunsRademacher_apply, h1.2, h2.2, mul_one])
        |>.congr (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    by_cases hji : j = i
    · subst hji
      have heq : (fun x ↦ twoRunsRademacher j x *
          (twoRunsRademacher j x * twoRunsRademacher (j + 1) x)) =
          fun x ↦ x (e (j + 1)) * (twoRunsRademacher j x * twoRunsRademacher j x) := by
        ext x; simp only [twoRunsRademacher_apply]; ring
      rw [heq]
      exact integral_coord_mul_eq_zero_of_indep (e (j + 1))
        (heq ▸ hint) fun x b ↦ by
          simp only [twoRunsRademacher_apply]
          rw [Function.update_of_ne (e.injective.ne (by omega))]
    · have heq : (fun x ↦ twoRunsRademacher j x *
          (twoRunsRademacher i x * twoRunsRademacher (i + 1) x)) =
          fun x ↦ x (e i) * (twoRunsRademacher j x * twoRunsRademacher (i + 1) x) := by
        ext x; simp only [twoRunsRademacher_apply]; ring
      rw [heq]
      exact integral_coord_mul_eq_zero_of_indep (e i) (heq ▸ hint) fun x b ↦ by
        simp only [twoRunsRademacher_apply]
        rw [Function.update_of_ne (e.injective.ne hji),
          Function.update_of_ne (e.injective.ne (by omega))]
  have hP_orth (i₁ i₂ : ℤ) :
      ∫ x, (twoRunsRademacher i₁ x * twoRunsRademacher (i₁ + 1) x) *
        (twoRunsRademacher i₂ x * twoRunsRademacher (i₂ + 1) x) ∂symRademacherLaw =
        if i₁ = i₂ then 1 else 0 := by
    have hint_pair (a b : ℤ) : Integrable (fun x ↦
        (twoRunsRademacher a x * twoRunsRademacher (a + 1) x) *
          (twoRunsRademacher b x * twoRunsRademacher (b + 1) x)) symRademacherLaw :=
      ((hP_m a).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 4)).bdd_mul
        ((measurable_twoRunsRademacher b).mul
          (measurable_twoRunsRademacher (b + 1))).aestronglyMeasurable
        (((ae_sq_coord_eq_one (e b)).and (ae_sq_coord_eq_one (e (b + 1)))).mono fun x ⟨h1, h2⟩ ↦ by
          rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, twoRunsRademacher_apply,
            twoRunsRademacher_apply, h1.2, h2.2, mul_one])
        |>.congr (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    have hlt_zero {a b : ℤ} (hab : a < b) :
        ∫ x, (twoRunsRademacher a x * twoRunsRademacher (a + 1) x) *
          (twoRunsRademacher b x * twoRunsRademacher (b + 1) x) ∂symRademacherLaw = 0 := by
      have heq : (fun x ↦ (twoRunsRademacher a x * twoRunsRademacher (a + 1) x) *
          (twoRunsRademacher b x * twoRunsRademacher (b + 1) x)) =
          fun x ↦ x (e a) * (twoRunsRademacher (a + 1) x *
            (twoRunsRademacher b x * twoRunsRademacher (b + 1) x)) := by
        ext x; simp only [twoRunsRademacher_apply]; ring
      rw [heq]
      exact integral_coord_mul_eq_zero_of_indep (e a) (heq ▸ hint_pair a b) fun x v ↦ by
        simp only [twoRunsRademacher_apply]
        rw [Function.update_of_ne (e.injective.ne (by omega)),
          Function.update_of_ne (e.injective.ne (by omega)),
          Function.update_of_ne (e.injective.ne (by omega))]
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · simp only [hlt.ne, ↓reduceIte]; exact hlt_zero hlt
    · simp only [↓reduceIte]
      calc ∫ x, (twoRunsRademacher i₁ x * twoRunsRademacher (i₁ + 1) x) *
              (twoRunsRademacher i₁ x * twoRunsRademacher (i₁ + 1) x) ∂symRademacherLaw
          = ∫ _x, (1 : ℝ) ∂symRademacherLaw :=
            integral_congr_ae (((ae_sq_coord_eq_one (e i₁)).and
              (ae_sq_coord_eq_one (e (i₁ + 1)))).mono fun x ⟨h1, h2⟩ ↦ by
                have hs1 := h1.1; have hs2 := h2.1
                simp only [twoRunsRademacher_apply]
                calc (x (e i₁) * x (e (i₁ + 1))) * (x (e i₁) * x (e (i₁ + 1)))
                    = (x (e i₁)) ^ 2 * (x (e (i₁ + 1))) ^ 2 := by ring
                  _ = 1 := by rw [hs1, hs2, mul_one])
        _ = 1 := by simp
    · simp only [hgt.ne', ↓reduceIte]
      calc ∫ x, (twoRunsRademacher i₁ x * twoRunsRademacher (i₁ + 1) x) *
              (twoRunsRademacher i₂ x * twoRunsRademacher (i₂ + 1) x) ∂symRademacherLaw
          = ∫ x, (twoRunsRademacher i₂ x * twoRunsRademacher (i₂ + 1) x) *
              (twoRunsRademacher i₁ x * twoRunsRademacher (i₁ + 1) x) ∂symRademacherLaw :=
            integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
        _ = 0 := hlt_zero hgt
  let L_fn : (ℕ → ℝ) → ℝ := fun x ↦ ∑ j ∈ J, (c j + c (j - 1)) * twoRunsRademacher j x
  let Q_fn : (ℕ → ℝ) → ℝ :=
    fun x ↦ ∑ i ∈ I, c i * (twoRunsRademacher i x * twoRunsRademacher (i + 1) x)
  have hL_m : MemLp L_fn 2 symRademacherLaw :=
    memLp_finsetSum J fun j _ ↦ ((hX_m j).mono_exponent (by norm_num)).const_mul _
  have hQ_m : MemLp Q_fn 2 symRademacherLaw :=
    memLp_finsetSum I fun i _ ↦ ((hP_m i).mono_exponent (by norm_num)).const_mul _
  have hreg : twoRunsFinSum I c = fun x ↦ (1 / 4) * (L_fn x + Q_fn x) :=
    funext (twoRunsFinSum_regroup hc)
  refine ⟨?_, ?_⟩
  · rw [hreg, integral_const_mul,
      integral_add (hL_m.integrable one_le_two) (hQ_m.integrable one_le_two)]
    have hL0 : ∫ x, L_fn x ∂symRademacherLaw = 0 := by
      dsimp only [L_fn]
      rw [integral_finsetSum J fun j _ ↦
        (((hX_m j).mono_exponent (by norm_num)).integrable one_le_two).const_mul _]
      simp_rw [integral_const_mul, hX_zero, mul_zero, Finset.sum_const_zero]
    have hQ0 : ∫ x, Q_fn x ∂symRademacherLaw = 0 := by
      dsimp only [Q_fn]
      rw [integral_finsetSum I fun i _ ↦
        (((hP_m i).mono_exponent (by norm_num)).integrable one_le_two).const_mul _]
      simp_rw [integral_const_mul, hP_zero, mul_zero, Finset.sum_const_zero]
    rw [hL0, hQ0]; ring
  · have hLQ0 : ∫ x, L_fn x * Q_fn x ∂symRademacherLaw = 0 := by
      have hexp : (fun x ↦ L_fn x * Q_fn x) = fun x ↦ ∑ j ∈ J, ∑ i ∈ I,
          ((c j + c (j - 1)) * c i) *
            (twoRunsRademacher j x *
              (twoRunsRademacher i x * twoRunsRademacher (i + 1) x)) := by
        ext x; dsimp only [L_fn, Q_fn]; rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have hint_ji (j i : ℤ) : Integrable (fun x ↦ ((c j + c (j - 1)) * c i) *
          (twoRunsRademacher j x *
            (twoRunsRademacher i x * twoRunsRademacher (i + 1) x))) symRademacherLaw :=
        (((hX_m j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
          ((hP_m i).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))).const_mul _
      rw [hexp, integral_finsetSum J fun j _ ↦ integrable_finsetSum I fun i _ ↦ hint_ji j i]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_finsetSum I fun i _ ↦ hint_ji j i]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hXP_orth, mul_zero]
    have hL2 : ∫ x, (L_fn x) ^ 2 ∂symRademacherLaw = ∑ j ∈ J, (c j + c (j - 1)) ^ 2 := by
      have hexp : (fun x ↦ (L_fn x) ^ 2) = fun x ↦ ∑ j₁ ∈ J, ∑ j₂ ∈ J,
          ((c j₁ + c (j₁ - 1)) * (c j₂ + c (j₂ - 1))) *
            (twoRunsRademacher j₁ x * twoRunsRademacher j₂ x) := by
        ext x; dsimp only [L_fn]; rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
      have hint_jj (j₁ j₂ : ℤ) : Integrable (fun x ↦
          ((c j₁ + c (j₁ - 1)) * (c j₂ + c (j₂ - 1))) *
            (twoRunsRademacher j₁ x * twoRunsRademacher j₂ x)) symRademacherLaw :=
        (((hX_m j₁).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
          ((hX_m j₂).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))).const_mul _
      rw [hexp, integral_finsetSum J fun j₁ _ ↦ integrable_finsetSum J fun j₂ _ ↦ hint_jj j₁ j₂]
      refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
      rw [integral_finsetSum J fun j₂ _ ↦ hint_jj j₁ j₂]
      simp_rw [integral_const_mul, hX_orth]
      rw [Finset.sum_eq_single j₁ (fun j₂ _ hj₂ ↦ by simp [hj₂.symm])
        (fun hnot ↦ (hnot hj₁).elim)]
      simp [sq]
    have hQ2 : ∫ x, (Q_fn x) ^ 2 ∂symRademacherLaw = ∑ i ∈ I, (c i) ^ 2 := by
      have hexp : (fun x ↦ (Q_fn x) ^ 2) = fun x ↦ ∑ i₁ ∈ I, ∑ i₂ ∈ I,
          (c i₁ * c i₂) *
            ((twoRunsRademacher i₁ x * twoRunsRademacher (i₁ + 1) x) *
              (twoRunsRademacher i₂ x * twoRunsRademacher (i₂ + 1) x)) := by
        ext x; dsimp only [Q_fn]; rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring
      have hint_ii (i₁ i₂ : ℤ) : Integrable (fun x ↦ (c i₁ * c i₂) *
          ((twoRunsRademacher i₁ x * twoRunsRademacher (i₁ + 1) x) *
            (twoRunsRademacher i₂ x * twoRunsRademacher (i₂ + 1) x))) symRademacherLaw :=
        (((hP_m i₁).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
          ((hP_m i₂).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))).const_mul _
      rw [hexp, integral_finsetSum I fun i₁ _ ↦ integrable_finsetSum I fun i₂ _ ↦ hint_ii i₁ i₂]
      refine Finset.sum_congr rfl fun i₁ hi₁ ↦ ?_
      rw [integral_finsetSum I fun i₂ _ ↦ hint_ii i₁ i₂]
      simp_rw [integral_const_mul, hP_orth]
      rw [Finset.sum_eq_single i₁ (fun i₂ _ hi₂ ↦ by simp [hi₂.symm])
        (fun hnot ↦ (hnot hi₁).elim)]
      simp [sq]
    have hsq : (fun x ↦ (twoRunsFinSum I c x) ^ 2) =
        fun x ↦ (1 / 16) * (((L_fn x) ^ 2 + 2 * (L_fn x * Q_fn x)) + (Q_fn x) ^ 2) := by
      ext x; rw [hreg]; ring
    have hi_lq : Integrable (fun x ↦ L_fn x * Q_fn x) symRademacherLaw :=
      hL_m.integrable_mul hQ_m
    have hi_1 : Integrable (fun x ↦ (L_fn x) ^ 2 + 2 * (L_fn x * Q_fn x)) symRademacherLaw :=
      hL_m.integrable_sq.add (hi_lq.const_mul 2)
    rw [hsq, integral_const_mul, integral_add hi_1 hQ_m.integrable_sq,
      integral_add hL_m.integrable_sq (hi_lq.const_mul 2), integral_const_mul,
      hL2, hLQ0, hQ2, mul_zero, add_zero]

/-- Shifted-sum inequality and two-sided variance sandwich for `twoRunsFinSum I c`. -/
theorem sum_shifted_sq_bounds {I : Finset ℤ} {c : ℤ → ℝ} (hc : ∀ i ∉ I, c i = 0) :
    let J : Finset ℤ := I ∪ I.image (· + 1)
    ∑ j ∈ J, (c j + c (j - 1)) ^ 2 ≤ 4 * ∑ i ∈ I, (c i) ^ 2 ∧
      (1 / 16) * ∑ i ∈ I, (c i) ^ 2 ≤
        ∫ x, (twoRunsFinSum I c x) ^ 2 ∂symRademacherLaw ∧
      ∫ x, (twoRunsFinSum I c x) ^ 2 ∂symRademacherLaw ≤
        (5 / 16) * ∑ i ∈ I, (c i) ^ 2 := by
  classical
  let J : Finset ℤ := I ∪ I.image (· + 1)
  have hsub1 : I ⊆ J := Finset.subset_union_left
  let sh : ℤ ↪ ℤ := ⟨fun i ↦ i + 1, add_left_injective 1⟩
  have hsub2 : I.map sh ⊆ J := by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  have hJ1 : ∑ j ∈ J, (c j) ^ 2 = ∑ i ∈ I, (c i) ^ 2 :=
    (Finset.sum_subset hsub1 fun j _ hjI ↦ by simp [hc j hjI]).symm
  have hJ2 : ∑ j ∈ J, (c (j - 1)) ^ 2 = ∑ i ∈ I, (c i) ^ 2 := by
    calc ∑ j ∈ J, (c (j - 1)) ^ 2
        = ∑ j ∈ I.map sh, (c (j - 1)) ^ 2 := by
          refine (Finset.sum_subset hsub2 fun j _ hj ↦ ?_).symm
          have hjm : j - 1 ∉ I := fun hm ↦ hj (Finset.mem_map.mpr ⟨j - 1, hm, sub_add_cancel j 1⟩)
          simp [hc (j - 1) hjm]
      _ = ∑ i ∈ I, (c i) ^ 2 := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [sh, Function.Embedding.coeFn_mk]
            rw [add_sub_cancel_right]
  have hle4 : ∑ j ∈ J, (c j + c (j - 1)) ^ 2 ≤ 4 * ∑ i ∈ I, (c i) ^ 2 := by
    calc ∑ j ∈ J, (c j + c (j - 1)) ^ 2
        ≤ ∑ j ∈ J, (2 * (c j) ^ 2 + 2 * (c (j - 1)) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (c j - c (j - 1))]
      _ = 2 * (∑ j ∈ J, (c j) ^ 2) + 2 * (∑ j ∈ J, (c (j - 1)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 * ∑ i ∈ I, (c i) ^ 2 := by rw [hJ1, hJ2]; ring
  have hnn : 0 ≤ ∑ j ∈ J, (c j + c (j - 1)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq := (twoRunsFinSum_mean_and_sq hc).2
  dsimp only at hsq ⊢
  refine ⟨hle4, ?_, ?_⟩ <;> rw [hsq] <;> linarith

private lemma sign_flip_even_moments {U Y : (ℕ → ℝ) → ℝ} (hUm : Measurable U) (hYm : Measurable Y)
    {BU BY : ℝ} (hBU : ∀ x, |U x| ≤ BU) (hBY : ∀ x, |Y x| ≤ BY)
    (k : ℕ) {w V : ℝ} (hV : 0 ≤ V)
    (hY_ind : ∀ x b, Y (Function.update x k b) = Y x)
    (hU_flip : ∀ x, U (Function.update x k (-1)) = -U (Function.update x k 1))
    (hU_sq : ∀ᵐ x ∂symRademacherLaw, (U (Function.update x k 1)) ^ 2 = w ^ 2)
    (hY2 : ∫ x, (Y x) ^ 2 ∂symRademacherLaw ≤ V)
    (hY4 : ∫ x, (Y x) ^ 4 ∂symRademacherLaw ≤ 3 * V ^ 2)
    (hY6 : ∫ x, (Y x) ^ 6 ∂symRademacherLaw ≤ 15 * V ^ 3) :
    ∫ x, (U x + Y x) ^ 2 ∂symRademacherLaw ≤ w ^ 2 + V ∧
      ∫ x, (U x + Y x) ^ 4 ∂symRademacherLaw ≤ 3 * (w ^ 2 + V) ^ 2 ∧
      ∫ x, (U x + Y x) ^ 6 ∂symRademacherLaw ≤ 15 * (w ^ 2 + V) ^ 3 := by
  have hbnd_int {g : (ℕ → ℝ) → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
      Integrable g symRademacherLaw :=
    (MemLp.of_bound hg.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)).integrable
      le_rfl
  let B : ℝ := |BU| + |BY|
  have hUY_bdd (x : ℕ → ℝ) : |U x + Y x| ≤ B :=
    (abs_add_le _ _).trans (add_le_add ((hBU x).trans (le_abs_self _))
      ((hBY x).trans (le_abs_self _)))
  have hint_pow (m : ℕ) : Integrable (fun x ↦ (U x + Y x) ^ m) symRademacherLaw :=
    hbnd_int ((hUm.add hYm).pow_const m) (C := B ^ m) fun x ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hUY_bdd x) m
  have hintY (m : ℕ) : Integrable (fun x ↦ (Y x) ^ m) symRademacherLaw :=
    hbnd_int (hYm.pow_const m) (C := |BY| ^ m) fun x ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hBY x).trans (le_abs_self _)) m
  let Up : (ℕ → ℝ) → ℝ := fun x ↦ U (Function.update x k 1)
  have hdis (m : ℕ) : ∫ x, (U x + Y x) ^ m ∂symRademacherLaw =
      ∫ x, (1 / 2 : ℝ) * ((Up x + Y x) ^ m + (-Up x + Y x) ^ m) ∂symRademacherLaw := by
    have hi0 := hint_pow m
    rw [symRademacherLaw_def] at hi0 ⊢
    rw [integral_rademacherSeqMeasure_eq_add_update symRademacherParam_mem_Icc k hi0]
    simp only [symRademacherParam_apply, hY_ind, hU_flip]
    have hUp_m : Measurable Up :=
      hUm.comp (measurable_pi_iff.mpr fun j ↦ by
        by_cases h : j = k
        · subst h; simp only [Function.update_self]; exact measurable_const
        · simp only [Function.update_of_ne h]; exact measurable_pi_apply j)
    have hi_pos : Integrable (fun x ↦ (Up x + Y x) ^ m) (rademacherSeqLaw symRademacherParam) :=
      symRademacherLaw_def ▸ hbnd_int ((hUp_m.add hYm).pow_const m) (C := B ^ m) fun x ↦ by
        rw [abs_pow]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
        exact (abs_add_le _ _).trans (add_le_add ((hBU _).trans (le_abs_self _))
          ((hBY x).trans (le_abs_self _)))
    have hi_neg : Integrable (fun x ↦ (-Up x + Y x) ^ m) (rademacherSeqLaw symRademacherParam) :=
      symRademacherLaw_def ▸ hbnd_int (((hUp_m.neg).add hYm).pow_const m) (C := B ^ m) fun x ↦ by
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
        have hneg_b : |-Up x| ≤ |BU| := by
          rw [abs_neg]
          exact (hBU _).trans (le_abs_self _)
        exact (abs_add_le _ _).trans (add_le_add hneg_b ((hBY x).trans (le_abs_self _)))
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← mul_add, ← integral_add hi_pos hi_neg,
      ← integral_const_mul]
  have hUp4 : ∀ᵐ x ∂symRademacherLaw, (Up x) ^ 4 = w ^ 4 ∧ (Up x) ^ 6 = w ^ 6 :=
    hU_sq.mono fun x hx ↦ ⟨by calc (Up x) ^ 4 = ((Up x) ^ 2) ^ 2 := by ring
      _ = w ^ 4 := by rw [hx]; ring,
      by calc (Up x) ^ 6 = ((Up x) ^ 2) ^ 3 := by ring
      _ = w ^ 6 := by rw [hx]; ring⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hdis 2]
    have hae : (fun x ↦ (1 / 2 : ℝ) * ((Up x + Y x) ^ 2 + (-Up x + Y x) ^ 2)) =ᵐ[symRademacherLaw]
        fun x ↦ w ^ 2 + (Y x) ^ 2 :=
      hU_sq.mono fun x hx ↦ by dsimp only; linear_combination hx
    rw [integral_congr_ae hae, integral_add (integrable_const _) (hintY 2), integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    linarith
  · rw [hdis 4]
    have hae : (fun x ↦ (1 / 2 : ℝ) * ((Up x + Y x) ^ 4 + (-Up x + Y x) ^ 4)) =ᵐ[symRademacherLaw]
        fun x ↦ (w ^ 4 + 6 * w ^ 2 * (Y x) ^ 2) + (Y x) ^ 4 :=
      (hU_sq.and hUp4).mono fun x ⟨hx2, hx4, _⟩ ↦ by
        dsimp only; linear_combination hx4 + 6 * (Y x) ^ 2 * hx2
    have hi1 : Integrable (fun x ↦ w ^ 4 + 6 * w ^ 2 * (Y x) ^ 2) symRademacherLaw :=
      (integrable_const _).add ((hintY 2).const_mul _)
    rw [integral_congr_ae hae, integral_add hi1 (hintY 4),
      integral_add (integrable_const _) ((hintY 2).const_mul _), integral_const,
      integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg w]
  · rw [hdis 6]
    have hae : (fun x ↦ (1 / 2 : ℝ) * ((Up x + Y x) ^ 6 + (-Up x + Y x) ^ 6)) =ᵐ[symRademacherLaw]
        fun x ↦ ((w ^ 6 + 15 * w ^ 4 * (Y x) ^ 2) + 15 * w ^ 2 * (Y x) ^ 4) + (Y x) ^ 6 :=
      (hU_sq.and hUp4).mono fun x ⟨hx2, hx4, hx6⟩ ↦ by
        dsimp only; linear_combination hx6 + 15 * (Y x) ^ 2 * hx4 + 15 * (Y x) ^ 4 * hx2
    have hi1 : Integrable (fun x ↦ w ^ 6 + 15 * w ^ 4 * (Y x) ^ 2) symRademacherLaw :=
      (integrable_const _).add ((hintY 2).const_mul _)
    have hi2 : Integrable (fun x ↦ (w ^ 6 + 15 * w ^ 4 * (Y x) ^ 2) + 15 * w ^ 2 * (Y x) ^ 4)
        symRademacherLaw := hi1.add ((hintY 4).const_mul _)
    rw [integral_congr_ae hae, integral_add hi2 (hintY 6),
      integral_add hi1 ((hintY 4).const_mul _),
      integral_add (integrable_const _) ((hintY 2).const_mul _), integral_const,
      integral_const_mul, integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have h15w4 : 15 * w ^ 4 * ∫ x, (Y x) ^ 2 ∂symRademacherLaw ≤ 15 * w ^ 4 * V :=
      mul_le_mul_of_nonneg_left hY2 (by positivity)
    have h15w2 : 15 * w ^ 2 * ∫ x, (Y x) ^ 4 ∂symRademacherLaw ≤ 15 * w ^ 2 * (3 * V ^ 2) :=
      mul_le_mul_of_nonneg_left hY4 (by positivity)
    have hw6 : 0 ≤ w ^ 6 := by positivity
    have hw4V : 0 ≤ w ^ 4 * V := mul_nonneg (by positivity) hV
    linarith [show 3 * (w ^ 2 + V) ^ 3 = 3 * w ^ 6 + 9 * (w ^ 4 * V) + 9 * w ^ 2 * V ^ 2 +
      3 * V ^ 3 by ring]

private lemma linear_rademacher_sixth_moment_le (b : ℤ → ℝ) (S : Finset ℤ) :
    ∫ x, (∑ j ∈ S, b j * twoRunsRademacher j x) ^ 6 ∂symRademacherLaw ≤
      15 * (∑ j ∈ S, (b j) ^ 2) ^ 3 := by
  classical
  let clamp : (ℕ → ℝ) → (ℕ → ℝ) := fun x k ↦ max (-1) (min 1 (x k))
  have hclamp_m : Measurable clamp :=
    measurable_pi_iff.mpr fun k ↦
      measurable_const.max (measurable_const.min (measurable_pi_apply k))
  have hclamp_abs (x : ℕ → ℝ) (k : ℕ) : |clamp x k| ≤ 1 := by
    dsimp only [clamp]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_ae (U : Finset ℤ) :
      ∀ᵐ x ∂symRademacherLaw, ∀ j ∈ U, twoRunsRademacher j (clamp x) = twoRunsRademacher j x := by
    rw [eventually_all_finset]
    intro j _
    filter_upwards [ae_sq_coord_eq_one (Equiv.intEquivNat j)] with x hx
    rw [twoRunsRademacher_apply, twoRunsRademacher_apply]
    dsimp only [clamp]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hx.2 with h1 | h1 <;> rw [h1] <;> norm_num
  have hstep : ∀ U : Finset ℤ,
      let F : (ℕ → ℝ) → ℝ := fun x ↦ ∑ j ∈ U, b j * twoRunsRademacher j (clamp x)
      ∫ x, (F x) ^ 2 ∂symRademacherLaw ≤ ∑ j ∈ U, (b j) ^ 2 ∧
      ∫ x, (F x) ^ 4 ∂symRademacherLaw ≤ 3 * (∑ j ∈ U, (b j) ^ 2) ^ 2 ∧
      ∫ x, (F x) ^ 6 ∂symRademacherLaw ≤ 15 * (∑ j ∈ U, (b j) ^ 2) ^ 3 := by
    intro U
    induction U using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      obtain ⟨ih2, ih4, ih6⟩ := ih
      let Ua : (ℕ → ℝ) → ℝ := fun x ↦ b a * twoRunsRademacher a (clamp x)
      let Yt : (ℕ → ℝ) → ℝ := fun x ↦ ∑ j ∈ t, b j * twoRunsRademacher j (clamp x)
      have hUa_m : Measurable Ua :=
        measurable_const.mul ((measurable_twoRunsRademacher a).comp hclamp_m)
      have hYt_m : Measurable Yt := Finset.measurable_sum t fun j _ ↦
        measurable_const.mul ((measurable_twoRunsRademacher j).comp hclamp_m)
      have hUa_b (x : ℕ → ℝ) : |Ua x| ≤ |b a| := by
        dsimp only [Ua]
        rw [abs_mul, twoRunsRademacher_apply]
        exact (mul_le_mul_of_nonneg_left (hclamp_abs x _) (abs_nonneg _)).trans_eq (mul_one _)
      have hYt_b (x : ℕ → ℝ) : |Yt x| ≤ ∑ j ∈ t, |b j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, twoRunsRademacher_apply]
          exact (mul_le_mul_of_nonneg_left (hclamp_abs x _) (abs_nonneg _)).trans_eq (mul_one _)
      have hYt_ind (x : ℕ → ℝ) (v : ℝ) :
          Yt (Function.update x (Equiv.intEquivNat a) v) = Yt x :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hne : Equiv.intEquivNat j ≠ Equiv.intEquivNat a :=
            Equiv.intEquivNat.injective.ne (fun hja ↦ ha (hja ▸ hj))
          dsimp only [clamp]
          rw [twoRunsRademacher_apply, twoRunsRademacher_apply, Function.update_of_ne hne]
      have hUa_flip (x : ℕ → ℝ) : Ua (Function.update x (Equiv.intEquivNat a) (-1)) =
          -Ua (Function.update x (Equiv.intEquivNat a) 1) := by
        dsimp only [Ua, clamp]
        rw [twoRunsRademacher_apply, twoRunsRademacher_apply,
          Function.update_self, Function.update_self]
        norm_num
      have hUa_sq : ∀ᵐ x ∂symRademacherLaw,
          (Ua (Function.update x (Equiv.intEquivNat a) 1)) ^ 2 = (b a) ^ 2 :=
        Filter.Eventually.of_forall fun x ↦ by
          dsimp only [Ua, clamp]
          rw [twoRunsRademacher_apply, Function.update_self]
          norm_num
      have hV : 0 ≤ ∑ j ∈ t, (b j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hmoms := sign_flip_even_moments hUa_m hYt_m hUa_b hYt_b (Equiv.intEquivNat a) hV
        hYt_ind hUa_flip hUa_sq ih2 ih4 ih6
      dsimp only
      simp_rw [Finset.sum_cons]
      exact hmoms
  obtain ⟨_, _, hc6⟩ := hstep S
  have hae6 : (fun x ↦ (∑ j ∈ S, b j * twoRunsRademacher j x) ^ 6) =ᵐ[symRademacherLaw]
      fun x ↦ (∑ j ∈ S, b j * twoRunsRademacher j (clamp x)) ^ 6 :=
    (hclamp_ae S).mono fun x hx ↦ by
      have hsum : ∑ j ∈ S, b j * twoRunsRademacher j x =
          ∑ j ∈ S, b j * twoRunsRademacher j (clamp x) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hx j hj]
      change (∑ j ∈ S, b j * twoRunsRademacher j x) ^ 6 =
        (∑ j ∈ S, b j * twoRunsRademacher j (clamp x)) ^ 6
      rw [hsum]
  rw [integral_congr_ae hae6]
  exact hc6

private lemma same_parity_pair_sixth_moment_le (c : ℤ → ℝ) (T : Finset ℤ)
    (hpar : ∀ i ∈ T, ∀ j ∈ T, i % 2 = j % 2) :
    ∫ x, (∑ i ∈ T, c i * (twoRunsRademacher i x * twoRunsRademacher (i + 1) x)) ^ 6
        ∂symRademacherLaw ≤
      15 * (∑ i ∈ T, (c i) ^ 2) ^ 3 := by
  classical
  let clamp : (ℕ → ℝ) → (ℕ → ℝ) := fun x k ↦ max (-1) (min 1 (x k))
  have hclamp_m : Measurable clamp :=
    measurable_pi_iff.mpr fun k ↦
      measurable_const.max (measurable_const.min (measurable_pi_apply k))
  have hclamp_abs (x : ℕ → ℝ) (k : ℕ) : |clamp x k| ≤ 1 := by
    dsimp only [clamp]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hstep : ∀ U : Finset ℤ, U ⊆ T →
      let F : (ℕ → ℝ) → ℝ := fun x ↦
        ∑ i ∈ U, c i * (twoRunsRademacher i (clamp x) * twoRunsRademacher (i + 1) (clamp x))
      ∫ x, (F x) ^ 2 ∂symRademacherLaw ≤ ∑ i ∈ U, (c i) ^ 2 ∧
      ∫ x, (F x) ^ 4 ∂symRademacherLaw ≤ 3 * (∑ i ∈ U, (c i) ^ 2) ^ 2 ∧
      ∫ x, (F x) ^ 6 ∂symRademacherLaw ≤ 15 * (∑ i ∈ U, (c i) ^ 2) ^ 3 := by
    intro U
    induction U using Finset.cons_induction with
    | empty => intro _; simp
    | cons a t ha ih =>
      intro hsub
      have haT : a ∈ T := hsub (Finset.mem_cons_self a t)
      have htT : t ⊆ T := fun i hi ↦ hsub (Finset.mem_cons_of_mem hi)
      obtain ⟨ih2, ih4, ih6⟩ := ih htT
      let Ua : (ℕ → ℝ) → ℝ :=
        fun x ↦ c a * (twoRunsRademacher a (clamp x) * twoRunsRademacher (a + 1) (clamp x))
      let Yt : (ℕ → ℝ) → ℝ :=
        fun x ↦ ∑ i ∈ t, c i *
          (twoRunsRademacher i (clamp x) * twoRunsRademacher (i + 1) (clamp x))
      have hUa_m : Measurable Ua := measurable_const.mul
        (((measurable_twoRunsRademacher a).comp hclamp_m).mul
          ((measurable_twoRunsRademacher (a + 1)).comp hclamp_m))
      have hYt_m : Measurable Yt := Finset.measurable_sum t fun i _ ↦
        measurable_const.mul (((measurable_twoRunsRademacher i).comp hclamp_m).mul
          ((measurable_twoRunsRademacher (i + 1)).comp hclamp_m))
      have hUa_b (x : ℕ → ℝ) : |Ua x| ≤ |c a| := by
        dsimp only [Ua]
        rw [abs_mul, abs_mul, twoRunsRademacher_apply, twoRunsRademacher_apply]
        have h12 : |clamp x (Equiv.intEquivNat a)| * |clamp x (Equiv.intEquivNat (a + 1))| ≤ 1 := by
          simpa using mul_le_mul (hclamp_abs x _) (hclamp_abs x _) (abs_nonneg _) zero_le_one
        exact (mul_le_mul_of_nonneg_left h12 (abs_nonneg _)).trans_eq (mul_one _)
      have hYt_b (x : ℕ → ℝ) : |Yt x| ≤ ∑ i ∈ t, |c i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_mul, twoRunsRademacher_apply, twoRunsRademacher_apply]
          have h12 : |clamp x (Equiv.intEquivNat i)| *
              |clamp x (Equiv.intEquivNat (i + 1))| ≤ 1 := by
            simpa using mul_le_mul (hclamp_abs x _) (hclamp_abs x _) (abs_nonneg _) zero_le_one
          exact (mul_le_mul_of_nonneg_left h12 (abs_nonneg _)).trans_eq (mul_one _)
      have hYt_ind (x : ℕ → ℝ) (v : ℝ) :
          Yt (Function.update x (Equiv.intEquivNat a) v) = Yt x :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
          have hmod := hpar i (htT hi) a haT
          have hi1a : i + 1 ≠ a := by omega
          have hne1 : Equiv.intEquivNat i ≠ Equiv.intEquivNat a :=
            Equiv.intEquivNat.injective.ne hia
          have hne2 : Equiv.intEquivNat (i + 1) ≠ Equiv.intEquivNat a :=
            Equiv.intEquivNat.injective.ne hi1a
          dsimp only [clamp]
          rw [twoRunsRademacher_apply, twoRunsRademacher_apply, twoRunsRademacher_apply,
            twoRunsRademacher_apply, Function.update_of_ne hne1, Function.update_of_ne hne2]
      have ha1_ne : Equiv.intEquivNat (a + 1) ≠ Equiv.intEquivNat a :=
        Equiv.intEquivNat.injective.ne (by omega)
      have hUa_flip (x : ℕ → ℝ) : Ua (Function.update x (Equiv.intEquivNat a) (-1)) =
          -Ua (Function.update x (Equiv.intEquivNat a) 1) := by
        dsimp only [Ua, clamp]
        rw [twoRunsRademacher_apply, twoRunsRademacher_apply, twoRunsRademacher_apply,
          twoRunsRademacher_apply, Function.update_self, Function.update_self,
          Function.update_of_ne ha1_ne, Function.update_of_ne ha1_ne]
        have hm1 : max (-1 : ℝ) (min 1 (-1)) = -1 := by norm_num
        have hp1 : max (-1 : ℝ) (min 1 1) = 1 := by norm_num
        rw [hm1, hp1]
        ring
      have hUa_sq : ∀ᵐ x ∂symRademacherLaw,
          (Ua (Function.update x (Equiv.intEquivNat a) 1)) ^ 2 = (c a) ^ 2 := by
        filter_upwards [ae_sq_coord_eq_one (Equiv.intEquivNat (a + 1))] with x hx
        dsimp only [Ua, clamp]
        rw [twoRunsRademacher_apply, twoRunsRademacher_apply, Function.update_self,
          Function.update_of_ne ha1_ne]
        have hp1 : max (-1 : ℝ) (min 1 1) = 1 := by norm_num
        have hcl : max (-1 : ℝ) (min 1 (x (Equiv.intEquivNat (a + 1)))) =
            x (Equiv.intEquivNat (a + 1)) := by
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hx.2 with h1 | h1 <;> rw [h1] <;> norm_num
        rw [hp1, hcl, one_mul, mul_pow, hx.1, mul_one]
      have hV : 0 ≤ ∑ i ∈ t, (c i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hmoms := sign_flip_even_moments hUa_m hYt_m hUa_b hYt_b (Equiv.intEquivNat a) hV
        hYt_ind hUa_flip hUa_sq ih2 ih4 ih6
      dsimp only
      simp_rw [Finset.sum_cons]
      exact hmoms
  obtain ⟨_, _, hc6⟩ := hstep T Finset.Subset.rfl
  have hae6 : (fun x ↦ (∑ i ∈ T, c i *
        (twoRunsRademacher i x * twoRunsRademacher (i + 1) x)) ^ 6) =ᵐ[symRademacherLaw]
      fun x ↦ (∑ i ∈ T, c i *
        (twoRunsRademacher i (clamp x) * twoRunsRademacher (i + 1) (clamp x))) ^ 6 := by
    let U2 : Finset ℤ := T ∪ T.image (· + 1)
    have hall : ∀ᵐ x ∂symRademacherLaw, ∀ j ∈ U2, twoRunsRademacher j (clamp x) =
        twoRunsRademacher j x := by
      rw [eventually_all_finset]
      intro j _
      filter_upwards [ae_sq_coord_eq_one (Equiv.intEquivNat j)] with x hx
      rw [twoRunsRademacher_apply, twoRunsRademacher_apply]
      dsimp only [clamp]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hx.2 with h1 | h1 <;> rw [h1] <;> norm_num
    filter_upwards [hall] with x hx
    have hsum : ∑ i ∈ T, c i * (twoRunsRademacher i x * twoRunsRademacher (i + 1) x) =
        ∑ i ∈ T, c i *
          (twoRunsRademacher i (clamp x) * twoRunsRademacher (i + 1) (clamp x)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hx i (Finset.mem_union_left _ hi),
          hx (i + 1) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))]
    change (∑ i ∈ T, c i * (twoRunsRademacher i x * twoRunsRademacher (i + 1) x)) ^ 6 =
      (∑ i ∈ T, c i *
        (twoRunsRademacher i (clamp x) * twoRunsRademacher (i + 1) (clamp x))) ^ 6
    rw [hsum]
  rw [integral_congr_ae hae6]
  exact hc6

private lemma add_three_pow_six_le (u v w : ℝ) :
    (u + v + w) ^ 6 ≤ 1024 * (u ^ 6 + v ^ 6 + w ^ 6) := by
  have h2 (a b : ℝ) : (a + b) ^ 6 ≤ 32 * (a ^ 6 + b ^ 6) := by
    have hsq : 0 ≤ (a + b) ^ 2 := sq_nonneg _
    have hle2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have hpow3 : ((a + b) ^ 2) ^ 3 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 3 := pow_le_pow_left₀ hsq hle2 3
    have hcube (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
      have hid : 4 * (x ^ 3 + y ^ 3) - (x + y) ^ 3 = 3 * (x - y) ^ 2 * (x + y) := by ring
      have hnn : 0 ≤ 3 * (x - y) ^ 2 * (x + y) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (add_nonneg hx hy)
      linarith
    have hc := hcube (a ^ 2) (b ^ 2) (sq_nonneg a) (sq_nonneg b)
    calc (a + b) ^ 6 = ((a + b) ^ 2) ^ 3 := by ring
      _ ≤ 8 * (a ^ 2 + b ^ 2) ^ 3 := by
        have h8 : (2 * (a ^ 2 + b ^ 2)) ^ 3 = 8 * (a ^ 2 + b ^ 2) ^ 3 := by ring
        linarith
      _ ≤ 8 * (4 * ((a ^ 2) ^ 3 + (b ^ 2) ^ 3)) := mul_le_mul_of_nonneg_left hc (by norm_num)
      _ = 32 * (a ^ 6 + b ^ 6) := by ring
  have h1 := h2 u (v + w)
  have h2vw := h2 v w
  have hu6 : 0 ≤ u ^ 6 := by positivity
  linarith [show u + v + w = u + (v + w) by ring]

/-- Uniform sixth-moment bound `E[(twoRunsFinSum I c)^6] ≤ 250 * (∑_{i ∈ I} c_i^2)^3`. -/
theorem twoRunsFinSum_sixth_moment_le {I : Finset ℤ} {c : ℤ → ℝ} (hc : ∀ i ∉ I, c i = 0) :
    ∫ x, (twoRunsFinSum I c x) ^ 6 ∂symRademacherLaw ≤ 250 * (∑ i ∈ I, (c i) ^ 2) ^ 3 := by
  classical
  let J : Finset ℤ := I ∪ I.image (· + 1)
  let Ie : Finset ℤ := I.filter (fun i ↦ i % 2 = 0)
  let Io : Finset ℤ := I.filter (fun i ↦ ¬ i % 2 = 0)
  let L_fn : (ℕ → ℝ) → ℝ := fun x ↦ ∑ j ∈ J, (c j + c (j - 1)) * twoRunsRademacher j x
  let Qe_fn : (ℕ → ℝ) → ℝ :=
    fun x ↦ ∑ i ∈ Ie, c i * (twoRunsRademacher i x * twoRunsRademacher (i + 1) x)
  let Qo_fn : (ℕ → ℝ) → ℝ :=
    fun x ↦ ∑ i ∈ Io, c i * (twoRunsRademacher i x * twoRunsRademacher (i + 1) x)
  have hsplit_x (x : ℕ → ℝ) :
      twoRunsFinSum I c x = (1 / 4) * (L_fn x + Qe_fn x + Qo_fn x) := by
    rw [twoRunsFinSum_regroup hc x]
    have hfilt := (Finset.sum_filter_add_sum_filter_not I (fun i : ℤ ↦ i % 2 = 0)
      (fun i ↦ c i * (twoRunsRademacher i x * twoRunsRademacher (i + 1) x))).symm
    dsimp only [J, Ie, Io, L_fn, Qe_fn, Qo_fn] at hfilt ⊢
    rw [hfilt, add_assoc]
  have h6_int {g : (ℕ → ℝ) → ℝ} (hg : Measurable g) {B : ℝ}
      (hB : ∀ᵐ x ∂symRademacherLaw, |g x| ≤ B) :
      Integrable (fun x ↦ (g x) ^ 6) symRademacherLaw :=
    (bdd_ae_memLp (hg.pow_const 6) (B := |B| ^ 6) (hB.mono fun x hx ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx.trans (le_abs_self _)) 6) 1).integrable le_rfl
  have hintF6 : Integrable (fun x ↦ (twoRunsFinSum I c x) ^ 6) symRademacherLaw :=
    h6_int (measurable_twoRunsFinSum I c) (ae_abs_twoRunsFinSum_le I c)
  have hL_ae : ∀ᵐ x ∂symRademacherLaw, |L_fn x| ≤ ∑ j ∈ J, |c j + c (j - 1)| := by
    have hall : ∀ᵐ x ∂symRademacherLaw, ∀ j ∈ J, |twoRunsRademacher j x| = 1 := by
      rw [eventually_all_finset]
      exact fun j _ ↦ (ae_sq_coord_eq_one (Equiv.intEquivNat j)).mono fun _ h ↦ h.2
    filter_upwards [hall] with x hx
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ by
      rw [abs_mul, hx j hj, mul_one])
  have hQ_ae (T : Finset ℤ) : ∀ᵐ x ∂symRademacherLaw,
      |∑ i ∈ T, c i * (twoRunsRademacher i x * twoRunsRademacher (i + 1) x)| ≤
        ∑ i ∈ T, |c i| := by
    let U : Finset ℤ := T ∪ T.image (· + 1)
    have hall : ∀ᵐ x ∂symRademacherLaw, ∀ j ∈ U, |twoRunsRademacher j x| = 1 := by
      rw [eventually_all_finset]
      exact fun j _ ↦ (ae_sq_coord_eq_one (Equiv.intEquivNat j)).mono fun _ h ↦ h.2
    filter_upwards [hall] with x hx
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ by
      rw [abs_mul, abs_mul, hx i (Finset.mem_union_left _ hi),
        hx (i + 1) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)), mul_one, mul_one])
  have hintL6 : Integrable (fun x ↦ (L_fn x) ^ 6) symRademacherLaw :=
    h6_int (Finset.measurable_sum J fun j _ ↦
      measurable_const.mul (measurable_twoRunsRademacher j)) hL_ae
  have hintQe6 : Integrable (fun x ↦ (Qe_fn x) ^ 6) symRademacherLaw :=
    h6_int (Finset.measurable_sum Ie fun i _ ↦ measurable_const.mul
      ((measurable_twoRunsRademacher i).mul (measurable_twoRunsRademacher (i + 1)))) (hQ_ae Ie)
  have hintQo6 : Integrable (fun x ↦ (Qo_fn x) ^ 6) symRademacherLaw :=
    h6_int (Finset.measurable_sum Io fun i _ ↦ measurable_const.mul
      ((measurable_twoRunsRademacher i).mul (measurable_twoRunsRademacher (i + 1)))) (hQ_ae Io)
  have hpt (x : ℕ → ℝ) : (twoRunsFinSum I c x) ^ 6 ≤
      (1 / 4 : ℝ) * (((L_fn x) ^ 6 + (Qe_fn x) ^ 6) + (Qo_fn x) ^ 6) := by
    rw [hsplit_x, mul_pow]
    have h3 := add_three_pow_six_le (L_fn x) (Qe_fn x) (Qo_fn x)
    linarith [show (1 / 4 : ℝ) ^ 6 * 1024 = 1 / 4 by norm_num]
  have hi_sum := ((hintL6.add hintQe6).add hintQo6).const_mul (1 / 4 : ℝ)
  have hmono : ∫ x, (twoRunsFinSum I c x) ^ 6 ∂symRademacherLaw ≤
      (1 / 4 : ℝ) * ((∫ x, (L_fn x) ^ 6 ∂symRademacherLaw +
        ∫ x, (Qe_fn x) ^ 6 ∂symRademacherLaw) +
        ∫ x, (Qo_fn x) ^ 6 ∂symRademacherLaw) := by
    refine (integral_mono hintF6 hi_sum hpt).trans_eq ?_
    have ha1 : Integrable (fun x ↦ (L_fn x) ^ 6 + (Qe_fn x) ^ 6) symRademacherLaw :=
      hintL6.add hintQe6
    have heq : (((fun x ↦ (L_fn x) ^ 6) + fun x ↦ (Qe_fn x) ^ 6) + fun x ↦ (Qo_fn x) ^ 6) =
        fun x ↦ ((L_fn x) ^ 6 + (Qe_fn x) ^ 6) + (Qo_fn x) ^ 6 := rfl
    change ∫ x, (1 / 4 : ℝ) * (((L_fn x) ^ 6 + (Qe_fn x) ^ 6) + (Qo_fn x) ^ 6)
        ∂symRademacherLaw = _
    rw [integral_const_mul, integral_add ha1 hintQo6, integral_add hintL6 hintQe6]
  let S2 : ℝ := ∑ i ∈ I, (c i) ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hL6 : ∫ x, (L_fn x) ^ 6 ∂symRademacherLaw ≤ 960 * S2 ^ 3 := by
    have hb1 := linear_rademacher_sixth_moment_le (fun j ↦ c j + c (j - 1)) J
    have hb2 := (sum_shifted_sq_bounds hc).1
    have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hb2 3
    linarith [show 15 * (4 * S2) ^ 3 = 960 * S2 ^ 3 by ring]
  have hQe6 : ∫ x, (Qe_fn x) ^ 6 ∂symRademacherLaw ≤ 15 * S2 ^ 3 := by
    have hb1 := same_parity_pair_sixth_moment_le c Ie fun i hi j hj ↦ by
      rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
    have hb2 : ∑ i ∈ Ie, (c i) ^ 2 ≤ S2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hb2 3
    linarith
  have hQo6 : ∫ x, (Qo_fn x) ^ 6 ∂symRademacherLaw ≤ 15 * S2 ^ 3 := by
    have hb1 := same_parity_pair_sixth_moment_le c Io fun i hi j hj ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      omega
    have hb2 : ∑ i ∈ Io, (c i) ^ 2 ≤ S2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hb2 3
    linarith
  have hS2_3_nn : 0 ≤ S2 ^ 3 := pow_nonneg hS2_nn 3
  linarith


/-! ### 4. `L²` Limit Construction of Infinite Weighted 2-Runs -/

/-- `N`-th finite-support centered truncation of infinite weighted 2-runs (`main.tex:954`). -/
def twoRunsTrunc (a : ℤ → ℝ) (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  (1 / 4) * ∑ i ∈ (Finset.range N).map Equiv.intEquivNat.symm.toEmbedding, a i *
    (twoRunsRademacher i x + twoRunsRademacher i x * twoRunsRademacher (i + 1) x +
      twoRunsRademacher (i + 1) x)

/-- Definitional expansion of `twoRunsTrunc`. -/
theorem twoRunsTrunc_def (a : ℤ → ℝ) (N : ℕ) :
    twoRunsTrunc a N = fun x : ℕ → ℝ ↦
      (1 / 4) * ∑ i ∈ (Finset.range N).map Equiv.intEquivNat.symm.toEmbedding, a i *
        (twoRunsRademacher i x + twoRunsRademacher i x * twoRunsRademacher (i + 1) x +
          twoRunsRademacher (i + 1) x) := by rfl

@[simp]
theorem twoRunsTrunc_apply (a : ℤ → ℝ) (N : ℕ) (x : ℕ → ℝ) :
    twoRunsTrunc a N x =
      (1 / 4) * ∑ i ∈ (Finset.range N).map Equiv.intEquivNat.symm.toEmbedding, a i *
        (twoRunsRademacher i x + twoRunsRademacher i x * twoRunsRademacher (i + 1) x +
          twoRunsRademacher (i + 1) x) := by rfl

/-- Exact variance of the centered infinite weighted 2-run series (`main.tex:950, 956`). -/
def twoRunsVar (a : lp (fun _ : ℤ ↦ ℝ) 2) : ℝ :=
  (1 / 16) * ((∑' j : ℤ, ((a : ℤ → ℝ) j + (a : ℤ → ℝ) (j - 1)) ^ 2) +
    ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2)

/-- Definitional expansion of `twoRunsVar`. -/
theorem twoRunsVar_def (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    twoRunsVar a = (1 / 16) * ((∑' j : ℤ, ((a : ℤ → ℝ) j + (a : ℤ → ℝ) (j - 1)) ^ 2) +
      ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2) := by rfl

private lemma summable_shifted_sq_of_lp_two (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    Summable (fun j : ℤ ↦ ((a : ℤ → ℝ) j + (a : ℤ → ℝ) (j - 1)) ^ 2) := by
  have hs := summable_sq_of_lp_two a
  have hs_shift : Summable (fun j : ℤ ↦ ((a : ℤ → ℝ) (j - 1)) ^ 2) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hs
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) ((hs.add hs_shift).mul_left 2)
  nlinarith [sq_nonneg ((a : ℤ → ℝ) j - (a : ℤ → ℝ) (j - 1))]

/-- Two-sided `ℓ²(ℤ)` sandwich `(1 / 16) ‖a‖_2^2 ≤ twoRunsVar a ≤ (5 / 16) ‖a‖_2^2`
(`main.tex:956`). -/
theorem twoRunsVar_bounds (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    (1 / 16) * (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2) ≤ twoRunsVar a ∧
      twoRunsVar a ≤ (5 / 16) * (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2) := by
  rw [twoRunsVar_def]
  have hs := summable_sq_of_lp_two a
  have hs_shift : Summable (fun j : ℤ ↦ ((a : ℤ → ℝ) (j - 1)) ^ 2) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hs
  have htsum_shift : (∑' j : ℤ, ((a : ℤ → ℝ) (j - 1)) ^ 2) = ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2 :=
    Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) (fun i : ℤ ↦ ((a : ℤ → ℝ) i) ^ 2)
  have hnn : 0 ≤ ∑' j : ℤ, ((a : ℤ → ℝ) j + (a : ℤ → ℝ) (j - 1)) ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  have hle : (∑' j : ℤ, ((a : ℤ → ℝ) j + (a : ℤ → ℝ) (j - 1)) ^ 2) ≤
      4 * ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2 := by
    calc (∑' j : ℤ, ((a : ℤ → ℝ) j + (a : ℤ → ℝ) (j - 1)) ^ 2)
        ≤ ∑' j : ℤ, (2 * ((a : ℤ → ℝ) j) ^ 2 + 2 * ((a : ℤ → ℝ) (j - 1)) ^ 2) :=
          (summable_shifted_sq_of_lp_two a).tsum_le_tsum
            (fun j ↦ by nlinarith [sq_nonneg ((a : ℤ → ℝ) j - (a : ℤ → ℝ) (j - 1))])
            ((hs.mul_left 2).add (hs_shift.mul_left 2))
      _ = 2 * (∑' j : ℤ, ((a : ℤ → ℝ) j) ^ 2) + 2 * (∑' j : ℤ, ((a : ℤ → ℝ) (j - 1)) ^ 2) := by
          rw [(hs.mul_left 2).tsum_add (hs_shift.mul_left 2), tsum_mul_left, tsum_mul_left]
      _ = 4 * ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2 := by rw [htsum_shift]; ring
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity `0 < twoRunsVar a` for every nonzero `a ∈ ℓ²(ℤ)`. -/
theorem twoRunsVar_pos {a : lp (fun _ : ℤ ↦ ℝ) 2} (ha : a ≠ 0) : 0 < twoRunsVar a := by
  have hpos_norm : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha) 2
  rw [norm_sq_lp_two_eq_tsum] at hpos_norm
  linarith [(twoRunsVar_bounds a).1]

/-- `twoRunsTrunc a N` belongs to `L²(symRademacherLaw)`. -/
theorem memLp_twoRunsTrunc (a : ℤ → ℝ) (N : ℕ) :
    MemLp (twoRunsTrunc a N) 2 symRademacherLaw := by
  let I : Finset ℤ := (Finset.range N).map Equiv.intEquivNat.symm.toEmbedding
  let c : ℤ → ℝ := fun i ↦ if i ∈ I then a i else 0
  have heq : twoRunsTrunc a N = twoRunsFinSum I c := by
    ext x; dsimp only [twoRunsTrunc, twoRunsFinSum]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
      dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
  rw [heq]
  exact bdd_ae_memLp (measurable_twoRunsFinSum I c) (ae_abs_twoRunsFinSum_le I c) 2

private lemma cauchySeq_twoRunsTrunc_toLp (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    CauchySeq (fun N : ℕ ↦ (memLp_twoRunsTrunc a N).toLp (twoRunsTrunc a N)) := by
  classical
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  let u : ℕ → Lp ℝ 2 symRademacherLaw :=
    fun N ↦ (memLp_twoRunsTrunc a N).toLp (twoRunsTrunc a N)
  have hs_nat : Summable (fun k : ℕ ↦ ((a : ℤ → ℝ) (e.symm k)) ^ 2) :=
    e.symm.summable_iff.mpr (summable_sq_of_lp_two a)
  have hc_sum := hs_nat.hasSum.tendsto_sum_nat.cauchySeq
  rw [Metric.cauchySeq_iff] at hc_sum ⊢
  intro ε hε
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  rcases hc_sum (ε ^ 2) hε2 with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun M hM N hN ↦ ?_⟩
  have hle_dist {p q : ℕ} (hpq : p ≤ q) (hp : N₀ ≤ p) (hq : N₀ ≤ q) : dist (u q) (u p) < ε := by
    let Ip : Finset ℤ := (Finset.range p).map e.symm.toEmbedding
    let Iq : Finset ℤ := (Finset.range q).map e.symm.toEmbedding
    let Idiff : Finset ℤ := Iq \ Ip
    let c : ℤ → ℝ := fun i ↦ if i ∈ Idiff then (a : ℤ → ℝ) i else 0
    have hc_supp : ∀ i ∉ Idiff, c i = 0 := fun i hi ↦ by simp [c, hi]
    have hsub : Ip ⊆ Iq := Finset.map_subset_map.mpr (Finset.range_mono hpq)
    have hdiff_pt (x : ℕ → ℝ) : twoRunsTrunc a q x - twoRunsTrunc a p x =
        twoRunsFinSum Idiff c x := by
      dsimp only [twoRunsTrunc, twoRunsFinSum, Ip, Iq, Idiff, c]
      rw [← mul_sub, ← Finset.sum_sdiff hsub]
      have h1 : (∑ i ∈ Iq \ Ip, (if i ∈ Iq \ Ip then (a : ℤ → ℝ) i else 0) *
            (twoRunsRademacher i x + twoRunsRademacher i x * twoRunsRademacher (i + 1) x +
              twoRunsRademacher (i + 1) x)) =
          ∑ i ∈ Iq \ Ip, (a : ℤ → ℝ) i *
            (twoRunsRademacher i x + twoRunsRademacher i x * twoRunsRademacher (i + 1) x +
              twoRunsRademacher (i + 1) x) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      rw [h1]; ring
    have hnorm_sq : ‖u q - u p‖ ^ 2 = ∫ x, (twoRunsFinSum Idiff c x) ^ 2 ∂symRademacherLaw := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u q) (u p), (memLp_twoRunsTrunc a q).coeFn_toLp,
        (memLp_twoRunsTrunc a p).coeFn_toLp] with x hsub_ae hq_ae hp_ae
      rw [RCLike.inner_apply, conj_trivial, hsub_ae, Pi.sub_apply, hq_ae, hp_ae, hdiff_pt x, sq]
    have hbd := (sum_shifted_sq_bounds hc_supp).2.2
    have hsum_eq : ∑ i ∈ Idiff, (c i) ^ 2 =
        (∑ k ∈ Finset.range q, ((a : ℤ → ℝ) (e.symm k)) ^ 2) -
          ∑ k ∈ Finset.range p, ((a : ℤ → ℝ) (e.symm k)) ^ 2 := by
      have hc_eq : ∑ i ∈ Idiff, (c i) ^ 2 = ∑ i ∈ Iq \ Ip, ((a : ℤ → ℝ) i) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [c]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
      rw [hc_eq]
      have hadd := Finset.sum_sdiff hsub (f := fun i : ℤ ↦ ((a : ℤ → ℝ) i) ^ 2)
      have hmap_q : ∑ i ∈ Iq, ((a : ℤ → ℝ) i) ^ 2 =
          ∑ k ∈ Finset.range q, ((a : ℤ → ℝ) (e.symm k)) ^ 2 := by
        simp only [Iq, Finset.sum_map, Equiv.coe_toEmbedding]
      have hmap_p : ∑ i ∈ Ip, ((a : ℤ → ℝ) i) ^ 2 =
          ∑ k ∈ Finset.range p, ((a : ℤ → ℝ) (e.symm k)) ^ 2 := by
        simp only [Ip, Finset.sum_map, Equiv.coe_toEmbedding]
      linarith
    have htail_lt : (∑ k ∈ Finset.range q, ((a : ℤ → ℝ) (e.symm k)) ^ 2) -
        (∑ k ∈ Finset.range p, ((a : ℤ → ℝ) (e.symm k)) ^ 2) < ε ^ 2 := by
      have hd := hN₀ q hq p hp
      rw [Real.dist_eq] at hd
      exact (le_abs_self _).trans_lt hd
    have hsq_lt : (dist (u q) (u p)) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm, hnorm_sq]
      have hnn : 0 ≤ ∑ i ∈ Idiff, (c i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    nlinarith [dist_nonneg (x := u q) (y := u p)]
  rcases le_total M N with hMN | hNM
  · rw [dist_comm]; exact hle_dist hMN hM hN
  · exact hle_dist hNM hN hM

/-- `L²(symRademacherLaw)` limit of the centered finite-support 2-run truncations
`twoRunsTrunc a N`. -/
def twoRunsCenteredLp (a : lp (fun _ : ℤ ↦ ℝ) 2) : Lp ℝ 2 symRademacherLaw :=
  (cauchySeq_tendsto_of_complete (cauchySeq_twoRunsTrunc_toLp a)).choose

/-- Convergence in `L²(symRademacherLaw)` of `twoRunsTrunc a N` to `twoRunsCenteredLp a`. -/
theorem tendsto_twoRunsTrunc_toLp (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    Tendsto (fun N : ℕ ↦ (memLp_twoRunsTrunc a N).toLp (twoRunsTrunc a N)) atTop
      (𝓝 (twoRunsCenteredLp a)) :=
  (cauchySeq_tendsto_of_complete (cauchySeq_twoRunsTrunc_toLp a)).choose_spec

/-- `twoRunsCenteredLp a` has mean zero under `symRademacherLaw`. -/
theorem integral_twoRunsCenteredLp_eq_zero (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    ∫ x, twoRunsCenteredLp a x ∂symRademacherLaw = 0 := by
  let u : ℕ → Lp ℝ 2 symRademacherLaw :=
    fun N ↦ (memLp_twoRunsTrunc a N).toLp (twoRunsTrunc a N)
  have hinner (f : Lp ℝ 2 symRademacherLaw) :
      inner ℝ (Lp.const 2 symRademacherLaw (1 : ℝ)) f = ∫ x, f x ∂symRademacherLaw := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 symRademacherLaw (1 : ℝ)] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, Function.const_apply, mul_one]
  have htend : Tendsto (fun N ↦ ∫ x, u N x ∂symRademacherLaw) atTop
      (𝓝 (∫ x, twoRunsCenteredLp a x ∂symRademacherLaw)) := by
    simp_rw [← hinner]
    exact ((continuous_const.inner continuous_id).tendsto _).comp (tendsto_twoRunsTrunc_toLp a)
  have hu0 (N : ℕ) : ∫ x, u N x ∂symRademacherLaw = 0 := by
    classical
    let I : Finset ℤ := (Finset.range N).map Equiv.intEquivNat.symm.toEmbedding
    let c : ℤ → ℝ := fun i ↦ if i ∈ I then (a : ℤ → ℝ) i else 0
    have heq : twoRunsTrunc a N = twoRunsFinSum I c := by
      ext x; dsimp only [twoRunsTrunc, twoRunsFinSum]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
        dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
    calc ∫ x, u N x ∂symRademacherLaw
        = ∫ x, twoRunsTrunc a N x ∂symRademacherLaw :=
          integral_congr_ae (memLp_twoRunsTrunc a N).coeFn_toLp
      _ = ∫ x, twoRunsFinSum I c x ∂symRademacherLaw := by rw [heq]
      _ = 0 := (twoRunsFinSum_mean_and_sq fun i hi ↦ by
          dsimp only [c]; exact ite_eq_right_iff.mpr fun h ↦ (hi h).elim).1
  exact tendsto_nhds_unique htend (by simp [hu0])

/-- Exact variance identity `Var[twoRunsCenteredLp a; symRademacherLaw] = twoRunsVar a`. -/
theorem variance_twoRunsCenteredLp_eq (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    Var[twoRunsCenteredLp a; symRademacherLaw] = twoRunsVar a := by
  classical
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  let u : ℕ → Lp ℝ 2 symRademacherLaw :=
    fun N ↦ (memLp_twoRunsTrunc a N).toLp (twoRunsTrunc a N)
  have hnorm_sq (f : Lp ℝ 2 symRademacherLaw) :
      ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂symRademacherLaw := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  have htend_norm : Tendsto (fun N ↦ ‖u N‖ ^ 2) atTop (𝓝 (‖twoRunsCenteredLp a‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp (tendsto_twoRunsTrunc_toLp a)
  let cN : ℕ → ℤ → ℝ := fun N i ↦ if e i < N then (a : ℤ → ℝ) i else 0
  have hu_norm (N : ℕ) : ‖u N‖ ^ 2 =
      (1 / 16) * ((∑' j : ℤ, (cN N j + cN N (j - 1)) ^ 2) +
        ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2) := by
    let I : Finset ℤ := (Finset.range N).map e.symm.toEmbedding
    let J : Finset ℤ := I ∪ I.image (· + 1)
    have hcN_iff (i : ℤ) : i ∈ I ↔ e i < N := by
      simp only [I, Finset.mem_map, Finset.mem_range, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨k, hk, heq⟩ ↦ by rw [← heq, e.apply_symm_apply]; exact hk,
        fun hk ↦ ⟨e i, hk, e.symm_apply_apply i⟩⟩
    have hcN_eq : (fun i ↦ if i ∈ I then (a : ℤ → ℝ) i else 0) = cN N := by
      ext i; simp [cN, hcN_iff]
    have hcN_supp : ∀ i ∉ I, cN N i = 0 := fun i hi ↦ by
      rw [← hcN_eq]; exact ite_eq_right_iff.mpr fun h ↦ (hi h).elim
    have htrunc_eq : twoRunsTrunc a N = twoRunsFinSum I (cN N) := by
      ext x; dsimp only [twoRunsTrunc, twoRunsFinSum]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
        have hc_i : cN N i = (a : ℤ → ℝ) i := by
          rw [← hcN_eq]; exact ite_eq_left_iff.mpr fun h ↦ (h hi).elim
        rw [hc_i]
    rw [hnorm_sq]
    have hint_eq : ∫ x, (u N x) ^ 2 ∂symRademacherLaw =
        ∫ x, (twoRunsFinSum I (cN N) x) ^ 2 ∂symRademacherLaw := by
      rw [← htrunc_eq]
      exact integral_congr_ae ((memLp_twoRunsTrunc a N).coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx])
    rw [hint_eq, (twoRunsFinSum_mean_and_sq hcN_supp).2]
    have htsum_J : (∑ j ∈ J, (cN N j + cN N (j - 1)) ^ 2) =
        ∑' j : ℤ, (cN N j + cN N (j - 1)) ^ 2 := by
      refine (tsum_eq_sum (s := J) fun j hj ↦ ?_).symm
      have hjI : j ∉ I := fun h ↦ hj (Finset.mem_union_left _ h)
      have hjmI : j - 1 ∉ I := fun h ↦
        hj (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j - 1, h, sub_add_cancel j 1⟩))
      simp [hcN_supp j hjI, hcN_supp (j - 1) hjmI]
    have hsum_I : ∑ i ∈ I, (cN N i) ^ 2 = ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2 := by
      calc ∑ i ∈ I, (cN N i) ^ 2 = ∑ i ∈ I, ((a : ℤ → ℝ) i) ^ 2 :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hc_i : cN N i = (a : ℤ → ℝ) i := by
                rw [← hcN_eq]; exact ite_eq_left_iff.mpr fun h ↦ (h hi).elim
              rw [hc_i]
        _ = ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2 := by
            simp only [I, Finset.sum_map, Equiv.coe_toEmbedding]
    rw [htsum_J, hsum_I]
  have htend_rhs1 : Tendsto (fun N ↦ ∑' j : ℤ, (cN N j + cN N (j - 1)) ^ 2) atTop
      (𝓝 (∑' j : ℤ, ((a : ℤ → ℝ) j + (a : ℤ → ℝ) (j - 1)) ^ 2)) := by
    have hs := summable_sq_of_lp_two a
    have hs_sh : Summable (fun j : ℤ ↦ ((a : ℤ → ℝ) (j - 1)) ^ 2) :=
      (Equiv.subRight (1 : ℤ)).summable_iff.mpr hs
    refine tendsto_tsum_of_dominated_convergence (((hs.mul_left 2).add (hs_sh.mul_left 2)))
      (fun j ↦ ?_) (Filter.Eventually.of_forall fun N j ↦ ?_)
    · refine tendsto_atTop_of_eventually_const (i₀ := max (e j + 1) (e (j - 1) + 1)) fun N hN ↦ ?_
      have h1 : e j < N := by omega
      have h2 : e (j - 1) < N := by omega
      simp [cN, h1, h2]
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hc1 : (cN N j) ^ 2 ≤ ((a : ℤ → ℝ) j) ^ 2 := by
        dsimp only [cN]; split_ifs
        · exact le_rfl
        · rw [zero_pow two_ne_zero]; exact sq_nonneg _
      have hc2 : (cN N (j - 1)) ^ 2 ≤ ((a : ℤ → ℝ) (j - 1)) ^ 2 := by
        dsimp only [cN]; split_ifs
        · exact le_rfl
        · rw [zero_pow two_ne_zero]; exact sq_nonneg _
      nlinarith [sq_nonneg (cN N j - cN N (j - 1))]
  have htend_rhs2 : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2) atTop
      (𝓝 (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2)) := by
    have hs_nat : Summable (fun k : ℕ ↦ ((a : ℤ → ℝ) (e.symm k)) ^ 2) :=
      e.symm.summable_iff.mpr (summable_sq_of_lp_two a)
    have hts := Equiv.tsum_eq e.symm (fun i : ℤ ↦ ((a : ℤ → ℝ) i) ^ 2)
    rw [← hts]
    exact hs_nat.hasSum.tendsto_sum_nat
  have htend_rhs : Tendsto (fun N ↦ ‖u N‖ ^ 2) atTop (𝓝 (twoRunsVar a)) := by
    simp_rw [hu_norm]
    rw [twoRunsVar_def]
    exact (htend_rhs1.add htend_rhs2).const_mul (1 / 16)
  have hnorm_eq : ‖twoRunsCenteredLp a‖ ^ 2 = twoRunsVar a :=
    tendsto_nhds_unique htend_norm htend_rhs
  rw [variance_eq_sub (Lp.memLp (twoRunsCenteredLp a)), integral_twoRunsCenteredLp_eq_zero a,
    zero_pow two_ne_zero, sub_zero, ← hnorm_eq, hnorm_sq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq])

/-- Standardized infinite weighted 2-run functional `F = (G - E[G]) / √Var(G)`
(`main.tex:950, 954`). -/
def twoRunsNormalized (a : lp (fun _ : ℤ ↦ ℝ) 2) (x : ℕ → ℝ) : ℝ :=
  twoRunsCenteredLp a x / Real.sqrt (twoRunsVar a)

/-- Definitional expansion of `twoRunsNormalized`. -/
theorem twoRunsNormalized_def (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    twoRunsNormalized a =
      fun x : ℕ → ℝ ↦ twoRunsCenteredLp a x / Real.sqrt (twoRunsVar a) := by rfl

@[simp]
theorem twoRunsNormalized_apply (a : lp (fun _ : ℤ ↦ ℝ) 2) (x : ℕ → ℝ) :
    twoRunsNormalized a x = twoRunsCenteredLp a x / Real.sqrt (twoRunsVar a) := by rfl

/-- `twoRunsNormalized a` belongs to `L²(symRademacherLaw)`. -/
theorem memLp_twoRunsNormalized (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    MemLp (twoRunsNormalized a) 2 symRademacherLaw := by
  rw [twoRunsNormalized_def]
  simp_rw [div_eq_mul_inv]
  exact (Lp.memLp (twoRunsCenteredLp a)).mul_const _

/-- `twoRunsNormalized a` has zero mean under `symRademacherLaw`. -/
theorem integral_twoRunsNormalized_eq_zero (a : lp (fun _ : ℤ ↦ ℝ) 2) :
    ∫ x, twoRunsNormalized a x ∂symRademacherLaw = 0 := by
  rw [twoRunsNormalized_def, integral_div, integral_twoRunsCenteredLp_eq_zero a, zero_div]

/-- For every nonzero `a ∈ ℓ²(ℤ)`, `twoRunsNormalized a` has unit variance. -/
theorem variance_twoRunsNormalized_eq_one {a : lp (fun _ : ℤ ↦ ℝ) 2} (ha : a ≠ 0) :
    Var[twoRunsNormalized a; symRademacherLaw] = 1 := by
  have hv := twoRunsVar_pos ha
  have hfun : twoRunsNormalized a =
      fun x ↦ (Real.sqrt (twoRunsVar a))⁻¹ * twoRunsCenteredLp a x := by
    ext x; rw [twoRunsNormalized_apply, div_eq_inv_mul]
  rw [hfun, variance_const_mul, inv_pow, Real.sq_sqrt hv.le, variance_twoRunsCenteredLp_eq a,
    inv_mul_cancel₀ hv.ne']


end Papers.arxiv_2409_09439

end
