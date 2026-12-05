module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinian Jin and Yanjun Liu,
"Convergence analysis of a stochastic heavy-ball method for linear ill-posed problems",
arXiv:2406.16814 (v1), https://arxiv.org/abs/2406.16814. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2406_16814.BanachExtension

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence Rates for the Stochastic Heavy-Ball Method in Banach Spaces

Explicit expected squared primal error bounds and *a priori* $O(\delta)$ convergence rates for
Algorithm 2 under the benchmark source condition
$\xi^\dagger = A^* \lambda^\dagger \in \partial \mathcal{R}(x^\dagger)$, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2406_16814.banach_shb_explicit_bound`
- `Papers.arxiv_2406_16814.banach_shb_rate`
- `Papers.arxiv_2406_16814.banach_shb_apriori_rate`

## Source correspondence

Formalizes the convergence rate theorem of Section 3 (`\label{sect3}`, lines 1041–1205) of
Qinian Jin and Yanjun Liu, "Convergence analysis of a stochastic heavy-ball method for linear
ill-posed problems", `arXiv:2406.16814v1` (`main-2024.tex`):
- Theorem 3.2 (lines 1041–1205): `banach_shb_explicit_bound`, `banach_shb_rate`,
  `banach_shb_apriori_rate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16814

open Filter MeasureTheory Metric PaperLib.Optimization ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 3 Convergence Rate Analysis for Algorithm 2 -/

section BanachConvergenceRate

private lemma two_mul_sum_range_nat_le_sq (n : ℕ) :
    2 * ∑ j ∈ Finset.range n, (j : ℝ) ≤ (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x + y) ≤ √x + √y := by
  refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
  rw [Real.mul_self_sqrt (by positivity), add_mul_self_eq,
    Real.mul_self_sqrt hx, Real.mul_self_sqrt hy]
  linarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

private lemma sum_sqrt_range_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), √(k : ℝ) ≤ (2 / 3 : ℝ) * ((n : ℝ) + 1) * √((n : ℝ) + 1) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
      Real.sqrt_zero, mul_one, Real.sqrt_one]
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    set u : ℝ := √((n : ℝ) + 1)
    set v : ℝ := √((n : ℝ) + 1 + 1)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hv : 0 ≤ v := Real.sqrt_nonneg _
    have hu_sq : u ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hv_sq : v ^ 2 = (n : ℝ) + 1 + 1 := Real.sq_sqrt (by positivity)
    have hv_pos : 0 < v + u := by
      linarith [Real.sqrt_pos.mpr (show 0 < (n : ℝ) + 1 + 1 by positivity)]
    have hdiff : 0 ≤ (v - u) * (2 * v + u) :=
      mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))) (by linarith)
    have hstep : (2 / 3 : ℝ) * ((n : ℝ) + 1) * u + u ≤
        (2 / 3 : ℝ) * ((n : ℝ) + 1 + 1) * v := by
      refine le_of_mul_le_mul_right ?_ hv_pos
      calc
        ((2 / 3 : ℝ) * ((n : ℝ) + 1) * u + u) * (v + u)
          = (2 / 3 : ℝ) * u ^ 2 * u * (v + u) + u * (v + u) := by rw [hu_sq]; ring
        _ ≤ (2 / 3 : ℝ) * v ^ 2 * v * (v + u) := by
          have hv_sub_u : v ^ 2 - u ^ 2 = 1 := by linear_combination hv_sq - hu_sq
          have hid : (2 / 3 : ℝ) * v ^ 2 * v * (v + u) -
              ((2 / 3 : ℝ) * u ^ 2 * u * (v + u) + u * (v + u)) =
              (1 / 3 : ℝ) * ((v - u) ^ 2 * (2 * v + u) + 3 * u * (v ^ 2 - u ^ 2 - 1)) *
                (v + u) := by ring
          have hpos : 0 ≤ (1 / 3 : ℝ) *
              ((v - u) ^ 2 * (2 * v + u) + 3 * u * (v ^ 2 - u ^ 2 - 1)) * (v + u) := by
            rw [hv_sub_u, sub_self, mul_zero, add_zero]
            exact mul_nonneg
              (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (by linarith))) hv_pos.le
          linarith
        _ = (2 / 3 : ℝ) * ((n : ℝ) + 1 + 1) * v * (v + u) := by rw [hv_sq]
    linarith

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μMeas : Measure Ω}
    [IsProbabilityMeasure μMeas] {f : Ω → ℝ} (hf1 : Integrable f μMeas)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μMeas) :
    (∫ ω, f ω ∂μMeas) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μMeas := by
  let c : ℝ := ∫ ω, f ω ∂μMeas
  have hnonneg : 0 ≤ ∫ ω, ((f ω) ^ 2 - 2 * c * f ω + c ^ 2) ∂μMeas :=
    integral_nonneg fun ω ↦ by
      have : (f ω) ^ 2 - 2 * c * f ω + c ^ 2 = (f ω - c) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
  have heval : ∫ ω, ((f ω) ^ 2 - 2 * c * f ω + c ^ 2) ∂μMeas =
      (∫ ω, (f ω) ^ 2 ∂μMeas) - c ^ 2 := by
    have h1 : (∫ ω, ((f ω) ^ 2 - 2 * c * f ω + c ^ 2) ∂μMeas) =
        (∫ ω, ((f ω) ^ 2 - 2 * c * f ω) ∂μMeas) + ∫ _ : Ω, c ^ 2 ∂μMeas :=
      integral_add (hf2.sub (hf1.const_mul (2 * c))) (integrable_const (c ^ 2))
    have h2 : (∫ ω, ((f ω) ^ 2 - 2 * c * f ω) ∂μMeas) =
        (∫ ω, (f ω) ^ 2 ∂μMeas) - ∫ ω, 2 * c * f ω ∂μMeas :=
      integral_sub hf2 (hf1.const_mul (2 * c))
    rw [h1, h2, integral_const_mul, integral_const]
    simp [c]; ring
  linarith

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω]
    {μMeas : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μMeas) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μMeas := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω]
    {μMeas : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μMeas) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μMeas) = ∑ i ∈ s, ∫ ω, f i ω ∂μMeas := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma banachShbDualEnergy_step_pointwise {p : ℕ} {Ω X : Type*} {Y : Fin p → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    {y yδ : ∀ i : Fin p, Y i} {δ η : Fin p → ℝ}
    (hη_pos : ∀ i, 0 < η i) (hnoise : ∀ i, ‖yδ i - y i‖ ≤ δ i)
    (idx : ℕ → Ω → Fin p) {xDag : X} (hxDag_sol : ∀ i, A i xDag = y i)
    (lamDag : PiLp 2 Y) (n : ℕ) (ω : Ω) :
    banachShbDualEnergy R A yδ η idx lamDag (n + 1) ω ≤
      banachShbDualEnergy R A yδ η idx lamDag n ω +
        η (idx n ω) *
          ‖A (idx n ω) (banachShbPrimalX R A yδ η idx n ω) - yδ (idx n ω)‖ ^ 2 -
        2 * banachAdjoint (A (idx n ω))
          (banachShbDualU R A yδ η idx n ω (idx n ω) - lamDag (idx n ω))
          (banachShbPrimalX R A yδ η idx n ω - xDag) +
        2 * ‖banachShbDualU R A yδ η idx n ω (idx n ω) - lamDag (idx n ω)‖ * δ (idx n ω) := by
  let i₀ := idx n ω
  let u := banachShbDualU R A yδ η idx n ω
  let xn := banachShbPrimalX R A yδ η idx n ω
  have hsplit1 := Finset.add_sum_erase Finset.univ
    (fun i : Fin p ↦ (1 / η i) * ‖banachShbDualU R A yδ η idx (n + 1) ω i - lamDag i‖ ^ 2)
    (Finset.mem_univ i₀)
  have hsplit0 := Finset.add_sum_erase Finset.univ
    (fun i : Fin p ↦ (1 / η i) * ‖u i - lamDag i‖ ^ 2) (Finset.mem_univ i₀)
  have herase :
      ∑ i ∈ Finset.univ.erase i₀,
        (1 / η i) * ‖banachShbDualU R A yδ η idx (n + 1) ω i - lamDag i‖ ^ 2 =
      ∑ i ∈ Finset.univ.erase i₀, (1 / η i) * ‖u i - lamDag i‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [banachShbDualU_succ_apply_of_ne R A yδ η idx n ω (Finset.ne_of_mem_erase hi)]
  have hcoord :
      (1 / η i₀) * ‖banachShbDualU R A yδ η idx (n + 1) ω i₀ - lamDag i₀‖ ^ 2 ≤
        (1 / η i₀) * ‖u i₀ - lamDag i₀‖ ^ 2 + η i₀ * ‖A i₀ xn - yδ i₀‖ ^ 2 -
          2 * banachAdjoint (A i₀) (u i₀ - lamDag i₀) (xn - xDag) +
          2 * ‖u i₀ - lamDag i₀‖ * δ i₀ := by
    rw [banachShbDualU_succ_apply_same, sub_right_comm, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (hη_pos i₀).le, inner_smul_right, mul_pow]
    have hη_ne : η i₀ ≠ 0 := (hη_pos i₀).ne'
    have hres_decomp : A i₀ xn - yδ i₀ = A i₀ (xn - xDag) + (y i₀ - yδ i₀) := by
      rw [map_sub, hxDag_sol i₀]; abel
    have hcs : -⟪u i₀ - lamDag i₀, y i₀ - yδ i₀⟫_ℝ ≤ ‖u i₀ - lamDag i₀‖ * δ i₀ := by
      have h1 : -⟪u i₀ - lamDag i₀, y i₀ - yδ i₀⟫_ℝ ≤ ‖u i₀ - lamDag i₀‖ * ‖y i₀ - yδ i₀‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      rw [norm_sub_rev (y i₀) (yδ i₀)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hnoise i₀) (norm_nonneg _))
    have hcancel1 : (1 / η i₀) * (2 * (η i₀ * ⟪u i₀ - lamDag i₀, A i₀ xn - yδ i₀⟫_ℝ)) =
        2 * ⟪u i₀ - lamDag i₀, A i₀ xn - yδ i₀⟫_ℝ := by field_simp [hη_ne]
    have hcancel2 : (1 / η i₀) * (η i₀ ^ 2 * ‖A i₀ xn - yδ i₀‖ ^ 2) =
        η i₀ * ‖A i₀ xn - yδ i₀‖ ^ 2 := by field_simp [hη_ne]
    rw [mul_add, mul_sub, hcancel1, hcancel2, hres_decomp, inner_add_right,
      banachAdjoint_apply_apply]
    linarith
  rw [banachShbDualEnergy_def, ← hsplit1, herase, banachShbDualEnergy_def, ← hsplit0]
  dsimp only [i₀, u, xn] at hcoord ⊢
  linarith

private theorem banachShb_expected_energy_step {p : ℕ} [NeZero p] {Ω X : Type*}
    {Y : Fin p → Type*} [MeasurableSpace Ω] {μMeas : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    {μ : ℝ} (hμ : 0 < μ) {R : X → EReal} (hR : IsERealStronglyConvex μ R)
    (hdom : ∃ x, R x ≠ ⊤) (hlsc : LowerSemicontinuous R)
    {A : ∀ i : Fin p, X →L[ℝ] Y i} {y yδ : ∀ i : Fin p, Y i} {δ η : Fin p → ℝ}
    {idx : ℕ → Ω → Fin p} (hidx : IsUniformIIDSeq μMeas idx)
    (hη_pos : ∀ i, 0 < η i) (hnoise : ∀ i, ‖yδ i - y i‖ ≤ δ i)
    {xDag : X} (hxDag_sol : ∀ i, A i xDag = y i)
    {lamDag : PiLp 2 Y} (hsc : HasBanachSourceCondition R A xDag lamDag) (n : ℕ) :
    (∫ ω, banachShbDualEnergy R A yδ η idx lamDag (n + 1) ω ∂μMeas) +
        (2 * ((n : ℝ) + 1) / (p : ℝ)) *
          (∫ ω, banachShbBregmanGap R A yδ η idx xDag n ω ∂μMeas) ≤
      (∫ ω, banachShbDualEnergy R A yδ η idx lamDag n ω ∂μMeas) +
        (2 * (n : ℝ) / (p : ℝ)) *
          (∫ ω, banachShbBregmanGap R A yδ η idx xDag (n - 1) ω ∂μMeas) +
        (1 / (p : ℝ)) *
          (∫ ω, ∑ i : Fin p, η i * ‖A i (banachShbPrimalX R A yδ η idx n ω) - yδ i‖ ^ 2 ∂μMeas) -
        (2 * μ / (p : ℝ)) *
          (∫ ω, ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2 ∂μMeas) +
        (2 * √(maxStep η) * totalNoise δ / (p : ℝ)) *
          √(∫ ω, banachShbDualEnergy R A yδ η idx lamDag n ω ∂μMeas) := by
  have hprob := hidx.isProbabilityMeasure
  let g : (Fin n → Fin p) → Fin p → ℝ := fun σ i ↦
    η i * ‖A i (banachShbPrimalXFromPrefix R A yδ η n σ) - yδ i‖ ^ 2 -
      2 * banachAdjoint (A i) (banachShbDualUFromPrefix R A yδ η n σ i - lamDag i)
        (banachShbPrimalXFromPrefix R A yδ η n σ - xDag) +
      2 * ‖banachShbDualUFromPrefix R A yδ η n σ i - lamDag i‖ * δ i
  have hint_r1 :=
    integrable_banachShbDualEnergy R A yδ η hidx.measurable lamDag (n + 1) (μMeas := μMeas)
  have hint_r0 := integrable_banachShbDualEnergy R A yδ η hidx.measurable lamDag n (μMeas := μMeas)
  have hE1 := integral_le_of_le_comp_shbPrefix_idx hidx (hint_r1.sub hint_r0) g fun ω ↦ by
    have hstep := banachShbDualEnergy_step_pointwise R A hη_pos hnoise idx hxDag_sol lamDag n ω
    simp only [g, banachShbPrimalX_eq_comp_shbPrefix, banachShbDualU_eq_comp_shbPrefix] at hstep ⊢
    change banachShbDualEnergy R A yδ η idx lamDag (n + 1) ω -
      banachShbDualEnergy R A yδ η idx lamDag n ω ≤ _
    linarith
  change (∫ ω, (banachShbDualEnergy R A yδ η idx lamDag (n + 1) ω -
    banachShbDualEnergy R A yδ η idx lamDag n ω) ∂μMeas) ≤ _ at hE1
  rw [integral_sub hint_r1 hint_r0] at hE1
  have hint_res : ∀ i : Fin p,
      Integrable (fun ω ↦ η i * ‖A i (banachShbPrimalX R A yδ η idx n ω) - yδ i‖ ^ 2) μMeas :=
    fun i ↦ by
      have h := integrable_comp_shbPrefix (μ := μMeas) hidx.measurable n
        (fun σ ↦ η i * ‖A i (banachShbPrimalXFromPrefix R A yδ η n σ) - yδ i‖ ^ 2)
      simpa only [banachShbPrimalX_eq_comp_shbPrefix] using h
  have hint_adj : ∀ i : Fin p,
      Integrable (fun ω ↦ 2 * banachAdjoint (A i)
        (banachShbDualU R A yδ η idx n ω i - lamDag i)
        (banachShbPrimalX R A yδ η idx n ω - xDag)) μMeas :=
    fun i ↦ by
      have h := integrable_comp_shbPrefix (μ := μMeas) hidx.measurable n
        (fun σ ↦ 2 * banachAdjoint (A i) (banachShbDualUFromPrefix R A yδ η n σ i - lamDag i)
          (banachShbPrimalXFromPrefix R A yδ η n σ - xDag))
      simpa only [banachShbDualU_eq_comp_shbPrefix, banachShbPrimalX_eq_comp_shbPrefix] using h
  have hint_err : ∀ i : Fin p,
      Integrable (fun ω ↦ 2 * ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ * δ i) μMeas :=
    fun i ↦ ((integrable_norm_banachShbDualU_sub R A yδ η hidx.measurable lamDag n i).const_mul
      2).mul_const (δ i)
  have hsum_g :
      (∑ i : Fin p, ∫ ω, g (shbPrefix idx n ω) i ∂μMeas) =
        (∫ ω, ∑ i : Fin p, η i * ‖A i (banachShbPrimalX R A yδ η idx n ω) - yδ i‖ ^ 2 ∂μMeas) -
        2 * (∫ ω, ∑ i : Fin p, banachAdjoint (A i)
          (banachShbDualU R A yδ η idx n ω i - lamDag i)
          (banachShbPrimalX R A yδ η idx n ω - xDag) ∂μMeas) +
        2 * ∑ i : Fin p, δ i * ∫ ω, ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ∂μMeas := by
    have hrew : ∀ i : Fin p,
        (∫ ω, g (shbPrefix idx n ω) i ∂μMeas) =
          (∫ ω, η i * ‖A i (banachShbPrimalX R A yδ η idx n ω) - yδ i‖ ^ 2 ∂μMeas) -
          (∫ ω, 2 * banachAdjoint (A i)
            (banachShbDualU R A yδ η idx n ω i - lamDag i)
            (banachShbPrimalX R A yδ η idx n ω - xDag) ∂μMeas) +
          (2 * δ i) * ∫ ω, ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ∂μMeas := fun i ↦ by
      dsimp only [g]
      simp_rw [← banachShbPrimalX_eq_comp_shbPrefix, ← banachShbDualU_eq_comp_shbPrefix]
      have h1 :
          (∫ ω, (η i * ‖A i (banachShbPrimalX R A yδ η idx n ω) - yδ i‖ ^ 2 -
            2 * banachAdjoint (A i)
              (banachShbDualU R A yδ η idx n ω i - lamDag i)
              (banachShbPrimalX R A yδ η idx n ω - xDag) +
            2 * ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ * δ i) ∂μMeas) =
          (∫ ω, (η i * ‖A i (banachShbPrimalX R A yδ η idx n ω) - yδ i‖ ^ 2 -
            2 * banachAdjoint (A i)
              (banachShbDualU R A yδ η idx n ω i - lamDag i)
              (banachShbPrimalX R A yδ η idx n ω - xDag)) ∂μMeas) +
          ∫ ω, 2 * ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ * δ i ∂μMeas :=
        integral_add ((hint_res i).sub (hint_adj i)) (hint_err i)
      have h2 := integral_sub (hint_res i) (hint_adj i)
      rw [h1, h2,
        show (fun ω ↦ 2 * ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ * δ i) =
          fun ω ↦ (2 * δ i) * ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ by ext ω; ring]
      congr 1
      exact integral_const_mul (2 * δ i) _
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← integral_finset_sum_real Finset.univ _ (fun i _ ↦ hint_res i),
      ← integral_finset_sum_real Finset.univ _ (fun i _ ↦ hint_adj i)]
    have hadj_mul :
        (∫ ω, ∑ i : Fin p, 2 * banachAdjoint (A i)
          (banachShbDualU R A yδ η idx n ω i - lamDag i)
          (banachShbPrimalX R A yδ η idx n ω - xDag) ∂μMeas) =
        2 * ∫ ω, ∑ i : Fin p, banachAdjoint (A i)
          (banachShbDualU R A yδ η idx n ω i - lamDag i)
          (banachShbPrimalX R A yδ η idx n ω - xDag) ∂μMeas := by
      rw [← integral_const_mul]
      congr 1; ext ω; rw [Finset.mul_sum]
    rw [hadj_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h_breg_pt : ∀ ω,
      banachShbBregmanGap R A yδ η idx xDag n ω +
        μ * ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2 +
        (n : ℝ) * (banachShbBregmanGap R A yδ η idx xDag n ω -
          banachShbBregmanGap R A yδ η idx xDag (n - 1) ω) ≤
      ∑ i : Fin p, banachAdjoint (A i)
        (banachShbDualU R A yδ η idx n ω i - lamDag i)
        (banachShbPrimalX R A yδ η idx n ω - xDag) := by
    intro ω
    let ξn := banachShbDualXi R A yδ η idx n ω
    let ξnm1 := banachShbDualXi R A yδ η idx (n - 1) ω
    let xn := banachShbPrimalX R A yδ η idx n ω
    let xnm1 := banachShbPrimalX R A yδ η idx (n - 1) ω
    let ξDag := bundledBanachAdjoint A lamDag
    have hsum_adj :
        (∑ i : Fin p, banachAdjoint (A i)
          (banachShbDualU R A yδ η idx n ω i - lamDag i) (xn - xDag)) =
          (ξn - ξDag) (xn - xDag) + (n : ℝ) * ((ξn - ξnm1) (xn - xDag)) := by
      have h1 : (∑ i : Fin p, banachAdjoint (A i)
          (banachShbDualU R A yδ η idx n ω i - lamDag i)) =
          (ξn - ξDag) + (n : ℝ) • (ξn - ξnm1) := by
        have hsub : ∀ i : Fin p, banachShbDualU R A yδ η idx n ω i - lamDag i =
            (banachShbDualU R A yδ η idx n ω - lamDag) i := fun _ ↦ rfl
        simp_rw [hsub]
        rw [← bundledBanachAdjoint_apply, map_sub, bundledBanachAdjoint_banachShbDualU]
        dsimp only [ξn, ξnm1, ξDag]; abel
      rw [← sum_apply, h1]
      simp [smul_eq_mul]
    have hsym : (ξn - ξDag) (xn - xDag) =
        banachShbBregmanGap R A yδ η idx xDag n ω +
          banachSubgradBregmanDiv R ξDag xn xDag := by
      simpa [banachShbBregmanGap_def, ξn, xn] using
        (banachSubgradBregmanDiv_symm_add R ξn ξDag xn xDag).symm
    have hquad : μ * ‖xn - xDag‖ ^ 2 ≤ banachSubgradBregmanDiv R ξDag xn xDag :=
      mul_norm_sq_le_banachSubgradBregmanDiv hR hsc (banachConjGrad_ne_top hμ hR hdom hlsc ξn)
    have hthree : banachShbBregmanGap R A yδ η idx xDag n ω -
        banachShbBregmanGap R A yδ η idx xDag (n - 1) ω ≤ (ξn - ξnm1) (xn - xDag) := by
      have htp := banachSubgradBregmanDiv_three_point R ξn ξnm1 xn xnm1 xDag
      have hnn : 0 ≤ banachSubgradBregmanDiv R ξnm1 xn xnm1 :=
        banachSubgradBregmanDiv_nonneg
          (banachConjGrad_mem_subdifferential hμ hR hdom hlsc ξnm1)
          (banachConjGrad_ne_top hμ hR hdom hlsc ξn)
      dsimp only [banachShbBregmanGap_def, ξn, ξnm1, xn, xnm1] at htp ⊢
      linarith
    rw [hsum_adj, hsym]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hint_Δn := integrable_banachShbBregmanGap R A yδ η hidx.measurable xDag n (μMeas := μMeas)
  have hint_Δnm1 :=
    integrable_banachShbBregmanGap R A yδ η hidx.measurable xDag (n - 1) (μMeas := μMeas)
  have hint_xsq :=
    integrable_norm_banachShbPrimalX_sub_sq R A yδ η hidx.measurable xDag n (μMeas := μMeas)
  have hE_breg :
      ((n : ℝ) + 1) * (∫ ω, banachShbBregmanGap R A yδ η idx xDag n ω ∂μMeas) -
        (n : ℝ) * (∫ ω, banachShbBregmanGap R A yδ η idx xDag (n - 1) ω ∂μMeas) +
        μ * (∫ ω, ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2 ∂μMeas) ≤
      ∫ ω, ∑ i : Fin p, banachAdjoint (A i)
        (banachShbDualU R A yδ η idx n ω i - lamDag i)
        (banachShbPrimalX R A yδ η idx n ω - xDag) ∂μMeas := by
    let lhs1 : Ω → ℝ := fun ω ↦ banachShbBregmanGap R A yδ η idx xDag n ω +
      μ * ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2
    let lhs2 : Ω → ℝ := fun ω ↦ (n : ℝ) *
      (banachShbBregmanGap R A yδ η idx xDag n ω - banachShbBregmanGap R A yδ η idx xDag (n - 1) ω)
    have hlhs1 : Integrable lhs1 μMeas := hint_Δn.add (hint_xsq.const_mul μ)
    have hlhs2 : Integrable lhs2 μMeas := (hint_Δn.sub hint_Δnm1).const_mul (n : ℝ)
    have hm := integral_mono (hlhs1.add hlhs2)
      (integrable_finset_sum_real Finset.univ _ fun i _ ↦ by
        simpa using (hint_adj i).div_const 2)
      h_breg_pt
    have h1 : (∫ x, (lhs1 + lhs2) x ∂μMeas) = (∫ ω, lhs1 ω ∂μMeas) + ∫ ω, lhs2 ω ∂μMeas :=
      integral_add hlhs1 hlhs2
    have h2 : (∫ ω, lhs1 ω ∂μMeas) =
        (∫ ω, banachShbBregmanGap R A yδ η idx xDag n ω ∂μMeas) +
          ∫ ω, μ * ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2 ∂μMeas :=
      integral_add hint_Δn (hint_xsq.const_mul μ)
    have h3 : (∫ ω, lhs2 ω ∂μMeas) =
        (n : ℝ) * ((∫ ω, banachShbBregmanGap R A yδ η idx xDag n ω ∂μMeas) -
          ∫ ω, banachShbBregmanGap R A yδ η idx xDag (n - 1) ω ∂μMeas) := by
      dsimp only [lhs2]
      rw [integral_const_mul, integral_sub hint_Δn hint_Δnm1]
    rw [h1, h2, h3, integral_const_mul] at hm
    linarith
  have h_noise_cs :
      ∑ i : Fin p, δ i * ∫ ω, ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ∂μMeas ≤
        √(maxStep η) * totalNoise δ *
          √(∫ ω, banachShbDualEnergy R A yδ η idx lamDag n ω ∂μMeas) := by
    have hδ_nonneg : ∀ i, 0 ≤ δ i := fun i ↦ (norm_nonneg _).trans (hnoise i)
    have hcs_disc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin p ↦ √(η i) * δ i)
      (fun i : Fin p ↦ (1 / √(η i)) * ∫ ω, ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ∂μMeas)
    have hprod :
        ∑ i : Fin p,
          (√(η i) * δ i) *
            ((1 / √(η i)) * ∫ ω, ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ∂μMeas) =
        ∑ i : Fin p, δ i * ∫ ω, ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ∂μMeas :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hsq_ne : √(η i) ≠ 0 := (Real.sqrt_pos.mpr (hη_pos i)).ne'
        field_simp [hsq_ne]
    have hleft : ∑ i : Fin p, (√(η i) * δ i) ^ 2 ≤ maxStep η * totalNoise δ ^ 2 := by
      rw [sq_totalNoise, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hη_pos i).le]
      exact mul_le_mul_of_nonneg_right (le_maxStep η i) (sq_nonneg _)
    have hright :
        ∑ i : Fin p,
          ((1 / √(η i)) * ∫ ω, ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ∂μMeas) ^ 2 ≤
        ∫ ω, banachShbDualEnergy R A yδ η idx lamDag n ω ∂μMeas := by
      simp only [banachShbDualEnergy_def]
      rw [integral_finset_sum_real Finset.univ _ fun i _ ↦
        (integrable_norm_banachShbDualU_sub_sq R A yδ η hidx.measurable lamDag n i).const_mul _]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [integral_const_mul, mul_pow, one_div_pow, Real.sq_sqrt (hη_pos i).le]
      exact mul_le_mul_of_nonneg_left
        (sq_integral_le_integral_sq
          (integrable_norm_banachShbDualU_sub R A yδ η hidx.measurable lamDag n i)
          (integrable_norm_banachShbDualU_sub_sq R A yδ η hidx.measurable lamDag n i))
        (one_div_nonneg.mpr (hη_pos i).le)
    rw [hprod] at hcs_disc
    have hηbar_nn : 0 ≤ maxStep η := maxStep_nonneg fun i ↦ (hη_pos i).le
    have hEr_nn : 0 ≤ ∫ ω, banachShbDualEnergy R A yδ η idx lamDag n ω ∂μMeas :=
      integral_nonneg (banachShbDualEnergy_nonneg R A yδ idx (fun i ↦ (hη_pos i).le) lamDag n)
    have hsq_bound :
        (∑ i : Fin p, δ i * ∫ ω, ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ∂μMeas) ^ 2 ≤
          (√(maxStep η) * totalNoise δ *
            √(∫ ω, banachShbDualEnergy R A yδ η idx lamDag n ω ∂μMeas)) ^ 2 := by
      calc
        (∑ i : Fin p, δ i * ∫ ω, ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ∂μMeas) ^ 2
          ≤ (∑ i : Fin p, (√(η i) * δ i) ^ 2) *
              (∑ i : Fin p, ((1 / √(η i)) *
                ∫ ω, ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ∂μMeas) ^ 2) := hcs_disc
        _ ≤ (maxStep η * totalNoise δ ^ 2) *
              (∫ ω, banachShbDualEnergy R A yδ η idx lamDag n ω ∂μMeas) :=
            mul_le_mul hleft hright (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
              (mul_nonneg hηbar_nn (sq_nonneg _))
        _ = (√(maxStep η) * totalNoise δ *
              √(∫ ω, banachShbDualEnergy R A yδ η idx lamDag n ω ∂μMeas)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hηbar_nn, Real.sq_sqrt hEr_nn]
    exact nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (totalNoise_nonneg δ)) (Real.sqrt_nonneg _))
      (by simpa [sq] using hsq_bound)
  rw [hsum_g] at hE1
  have hcomb0 :
      (∫ ω, ∑ i : Fin p, η i * ‖A i (banachShbPrimalX R A yδ η idx n ω) - yδ i‖ ^ 2 ∂μMeas) -
        2 * (∫ ω, ∑ i : Fin p, banachAdjoint (A i)
          (banachShbDualU R A yδ η idx n ω i - lamDag i)
          (banachShbPrimalX R A yδ η idx n ω - xDag) ∂μMeas) +
        2 * ∑ i : Fin p, δ i * ∫ ω, ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ∂μMeas ≤
      (∫ ω, ∑ i : Fin p, η i * ‖A i (banachShbPrimalX R A yδ η idx n ω) - yδ i‖ ^ 2 ∂μMeas) -
        2 * (((n : ℝ) + 1) * (∫ ω, banachShbBregmanGap R A yδ η idx xDag n ω ∂μMeas) -
          (n : ℝ) * (∫ ω, banachShbBregmanGap R A yδ η idx xDag (n - 1) ω ∂μMeas) +
          μ * (∫ ω, ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2 ∂μMeas)) +
        2 * (√(maxStep η) * totalNoise δ *
          √(∫ ω, banachShbDualEnergy R A yδ η idx lamDag n ω ∂μMeas)) := by
    linarith [hE_breg, h_noise_cs]
  have hcomb1 := mul_le_mul_of_nonneg_left hcomb0 (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
  have hdist :
      (1 / (p : ℝ)) *
        ((∫ ω, ∑ i : Fin p, η i * ‖A i (banachShbPrimalX R A yδ η idx n ω) - yδ i‖ ^ 2 ∂μMeas) -
          2 * (((n : ℝ) + 1) * (∫ ω, banachShbBregmanGap R A yδ η idx xDag n ω ∂μMeas) -
            (n : ℝ) * (∫ ω, banachShbBregmanGap R A yδ η idx xDag (n - 1) ω ∂μMeas) +
            μ * (∫ ω, ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2 ∂μMeas)) +
          2 * (√(maxStep η) * totalNoise δ *
            √(∫ ω, banachShbDualEnergy R A yδ η idx lamDag n ω ∂μMeas))) =
      -(2 * ((n : ℝ) + 1) / (p : ℝ)) * (∫ ω, banachShbBregmanGap R A yδ η idx xDag n ω ∂μMeas) +
        (2 * (n : ℝ) / (p : ℝ)) * (∫ ω, banachShbBregmanGap R A yδ η idx xDag (n - 1) ω ∂μMeas) +
        (1 / (p : ℝ)) *
          (∫ ω, ∑ i : Fin p, η i * ‖A i (banachShbPrimalX R A yδ η idx n ω) - yδ i‖ ^ 2 ∂μMeas) -
        (2 * μ / (p : ℝ)) * (∫ ω, ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2 ∂μMeas) +
        (2 * √(maxStep η) * totalNoise δ / (p : ℝ)) *
          √(∫ ω, banachShbDualEnergy R A yδ η idx lamDag n ω ∂μMeas) := by ring
  rw [hdist] at hcomb1
  linarith [hE1, hcomb1]

private lemma banachShb_solve_recurrence {Er EΔ : ℕ → ℝ} {M₀ C₀ ηBar d p : ℝ}
    (hM₀ : 0 ≤ M₀) (hC₀ : 0 < C₀) (hηBar : 0 < ηBar) (hd : 0 ≤ d) (hp : 0 < p)
    (hEr0 : Er 0 = M₀) (hEr_nn : ∀ k, 0 ≤ Er k) (hEΔ_nn : ∀ k, 0 ≤ EΔ k)
    (hstep : ∀ k : ℕ,
      Er (k + 1) + (2 * ((k : ℝ) + 1) / p) * EΔ k ≤
        Er k + (2 * (k : ℝ) / p) * EΔ (k - 1) +
          (C₀ * d ^ 2) / p + (2 * √ηBar * d / p) * √(Er k)) (n : ℕ) :
    EΔ n ≤ (p * M₀) / ((n : ℝ) + 1) +
      (5 * ηBar / (2 * p)) * ((n : ℝ) + 1) * d ^ 2 + (11 / 18 : ℝ) * C₀ * d ^ 2 := by
  have htelescope : ∀ m : ℕ,
      Er (m + 1) + (2 * ((m : ℝ) + 1) / p) * EΔ m ≤
        M₀ + (((m : ℝ) + 1) * C₀ * d ^ 2) / p +
          (2 * √ηBar * d / p) * ∑ k ∈ Finset.range (m + 1), √(Er k) := by
    intro m
    induction m with
    | zero =>
      have h0 := hstep 0
      simp only [Nat.cast_zero, zero_add, mul_zero, zero_div, zero_mul, add_zero, one_mul,
        Finset.range_one, Finset.sum_singleton, hEr0] at h0 ⊢
      exact h0
    | succ m ih =>
      have hsm := hstep (m + 1)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hsm
      rw [Finset.sum_range_succ, mul_add, Nat.cast_add, Nat.cast_one]
      have hadd : (((m : ℝ) + 1) * C₀ * d ^ 2) / p + (C₀ * d ^ 2) / p =
          (((m : ℝ) + 1 + 1) * C₀ * d ^ 2) / p := by ring
      have h2m : (2 * ((m : ℝ) + 1) + 2 * 1) / p = (2 * ((m : ℝ) + 1 + 1) / p) := by ring
      rw [h2m]
      linarith
  have hgronwall := nonlinear_gronwall_sq_le
    (a := fun k ↦ √(Er k)) (b := fun k ↦ √(M₀ + ((k : ℝ) * C₀ * d ^ 2) / p))
    (c := 2 * √ηBar * d / p)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    (fun j k hjk ↦ Real.sqrt_le_sqrt (by have : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk; gcongr))
    (by positivity)
    (fun m ↦ by
      rw [Real.sq_sqrt (hEr_nn m), Real.sq_sqrt (by positivity)]
      cases m with
      | zero => simp [hEr0]
      | succ m =>
        have ht := htelescope m
        have hΔ_nn : 0 ≤ (2 * ((m : ℝ) + 1) / p) * EΔ m := mul_nonneg (by positivity) (hEΔ_nn m)
        rw [Nat.cast_add, Nat.cast_one]; linarith)
  have hsum_Er_le :
      ∑ k ∈ Finset.range (n + 1), √(Er k) ≤
        √M₀ * ((n : ℝ) + 1) +
          ((2 * √C₀ * ((n : ℝ) + 1) * √((n : ℝ) + 1)) / (3 * √p) +
            (√ηBar * ((n : ℝ) + 1) ^ 2) / p) * d := by
    have hpt : ∀ k : ℕ, √(Er k) ≤ √M₀ + √(C₀ / p) * d * √(k : ℝ) +
        (2 * √ηBar * d / p) * (k : ℝ) := fun k ↦ by
      have hg := hgronwall k
      have hadd := sqrt_add_le_sqrt_add_sqrt hM₀
        (show 0 ≤ ((k : ℝ) * C₀ * d ^ 2) / p by positivity)
      have hterm2 : √(((k : ℝ) * C₀ * d ^ 2) / p) = √(C₀ / p) * d * √(k : ℝ) := by
        rw [show ((k : ℝ) * C₀ * d ^ 2) / p = (C₀ / p) * d ^ 2 * (k : ℝ) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hd]
      linarith
    calc
      ∑ k ∈ Finset.range (n + 1), √(Er k)
        ≤ ∑ k ∈ Finset.range (n + 1),
            (√M₀ + √(C₀ / p) * d * √(k : ℝ) + (2 * √ηBar * d / p) * (k : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hpt k
      _ = √M₀ * ((n : ℝ) + 1) + √(C₀ / p) * d * (∑ k ∈ Finset.range (n + 1), √(k : ℝ)) +
            (2 * √ηBar * d / p) * (∑ k ∈ Finset.range (n + 1), (k : ℝ)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.mul_sum, Nat.cast_add, Nat.cast_one]; ring
      _ ≤ √M₀ * ((n : ℝ) + 1) +
            √(C₀ / p) * d * ((2 / 3 : ℝ) * ((n : ℝ) + 1) * √((n : ℝ) + 1)) +
            (2 * √ηBar * d / p) * (((n : ℝ) + 1) ^ 2 / 2) := by
          have h1 := sum_sqrt_range_le n
          have h2 : ∑ k ∈ Finset.range (n + 1), (k : ℝ) ≤ ((n : ℝ) + 1) ^ 2 / 2 := by
            have h2' := two_mul_sum_range_nat_le_sq (n + 1)
            rw [Nat.cast_add, Nat.cast_one] at h2'; linarith
          gcongr
      _ = √M₀ * ((n : ℝ) + 1) +
            ((2 * √C₀ * ((n : ℝ) + 1) * √((n : ℝ) + 1)) / (3 * √p) +
              (√ηBar * ((n : ℝ) + 1) ^ 2) / p) * d := by
          rw [Real.sqrt_div hC₀.le]; ring
  have hEΔ_main :
      (2 * ((n : ℝ) + 1) / p) * EΔ n ≤
        2 * M₀ + (((n : ℝ) + 1) * C₀ * d ^ 2) / p +
          (ηBar / p ^ 2) * ((n : ℝ) + 1) ^ 2 * d ^ 2 +
          2 * ((2 * √C₀ * ((n : ℝ) + 1) * √((n : ℝ) + 1)) / (3 * √ηBar * p * √p) +
            ((n : ℝ) + 1) ^ 2 / p ^ 2) * ηBar * d ^ 2 := by
    have ht := htelescope n
    have hEr_n1 := hEr_nn (n + 1)
    have hprod_sum := mul_le_mul_of_nonneg_left hsum_Er_le (by positivity : 0 ≤ 2 * √ηBar * d / p)
    have hM₀_amgm :
        (2 * √ηBar * d / p) * (√M₀ * ((n : ℝ) + 1)) ≤
          M₀ + (ηBar / p ^ 2) * ((n : ℝ) + 1) ^ 2 * d ^ 2 := by
      have hid : ((√ηBar * ((n : ℝ) + 1) * d) / p) ^ 2 =
          (ηBar / p ^ 2) * ((n : ℝ) + 1) ^ 2 * d ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hηBar.le]; ring
      have hexp : (√M₀ - (√ηBar * ((n : ℝ) + 1) * d) / p) ^ 2 =
          M₀ - (2 * √ηBar * d / p) * (√M₀ * ((n : ℝ) + 1)) +
            (ηBar / p ^ 2) * ((n : ℝ) + 1) ^ 2 * d ^ 2 := by
        rw [sub_sq, Real.sq_sqrt hM₀, hid]; ring
      linarith [sq_nonneg (√M₀ - (√ηBar * ((n : ℝ) + 1) * d) / p)]
    have hrew_tail :
        (2 * √ηBar * d / p) *
          (((2 * √C₀ * ((n : ℝ) + 1) * √((n : ℝ) + 1)) / (3 * √p) +
            (√ηBar * ((n : ℝ) + 1) ^ 2) / p) * d) =
        2 * ((2 * √C₀ * ((n : ℝ) + 1) * √((n : ℝ) + 1)) / (3 * √ηBar * p * √p) +
          ((n : ℝ) + 1) ^ 2 / p ^ 2) * ηBar * d ^ 2 := by
      have hη_sq : √ηBar ^ 2 = ηBar := Real.sq_sqrt hηBar.le
      have hη_ne : √ηBar ≠ 0 := (Real.sqrt_pos.mpr hηBar).ne'
      field_simp [hη_ne]; nlinarith [hη_sq]
    linarith
  have hscale :
      EΔ n ≤ (p * M₀) / ((n : ℝ) + 1) + (1 / 2 : ℝ) * C₀ * d ^ 2 +
        (ηBar / (2 * p)) * ((n : ℝ) + 1) * d ^ 2 +
        ((2 * √C₀ * √((n : ℝ) + 1)) / (3 * √ηBar * √p) + ((n : ℝ) + 1) / p) * ηBar * d ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hEΔ_main (by positivity : 0 ≤ p / (2 * ((n : ℝ) + 1)))
    have hp_ne : p ≠ 0 := hp.ne'
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hlhs : (p / (2 * ((n : ℝ) + 1))) * ((2 * ((n : ℝ) + 1) / p) * EΔ n) = EΔ n := by
      field_simp [hp_ne, hn_ne]
    have hrhs :
        (p / (2 * ((n : ℝ) + 1))) *
          (2 * M₀ + (((n : ℝ) + 1) * C₀ * d ^ 2) / p +
            (ηBar / p ^ 2) * ((n : ℝ) + 1) ^ 2 * d ^ 2 +
            2 * ((2 * √C₀ * ((n : ℝ) + 1) * √((n : ℝ) + 1)) / (3 * √ηBar * p * √p) +
              ((n : ℝ) + 1) ^ 2 / p ^ 2) * ηBar * d ^ 2) =
        (p * M₀) / ((n : ℝ) + 1) + (1 / 2 : ℝ) * C₀ * d ^ 2 +
          (ηBar / (2 * p)) * ((n : ℝ) + 1) * d ^ 2 +
          ((2 * √C₀ * √((n : ℝ) + 1)) / (3 * √ηBar * √p) + ((n : ℝ) + 1) / p) * ηBar * d ^ 2 := by
      field_simp [hp_ne, hn_ne]
    linarith
  have hamgm_final :
      (2 * √C₀ * √((n : ℝ) + 1)) / (3 * √ηBar * √p) ≤ C₀ / (9 * ηBar) + ((n : ℝ) + 1) / p := by
    have h1 : (√C₀ / (3 * √ηBar)) ^ 2 = C₀ / (9 * ηBar) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hC₀.le, Real.sq_sqrt hηBar.le]; ring
    have h2 : (√((n : ℝ) + 1) / √p) ^ 2 = ((n : ℝ) + 1) / p := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hp.le]
    have h3 : 2 * (√C₀ / (3 * √ηBar)) * (√((n : ℝ) + 1) / √p) =
        (2 * √C₀ * √((n : ℝ) + 1)) / (3 * √ηBar * √p) := by ring
    have hexp : (√C₀ / (3 * √ηBar) - √((n : ℝ) + 1) / √p) ^ 2 =
        C₀ / (9 * ηBar) - (2 * √C₀ * √((n : ℝ) + 1)) / (3 * √ηBar * √p) + ((n : ℝ) + 1) / p := by
      rw [sub_sq, h1, h2, h3]
    linarith [sq_nonneg (√C₀ / (3 * √ηBar) - √((n : ℝ) + 1) / √p)]
  have hfinal_mul := mul_le_mul_of_nonneg_right
    (show (2 * √C₀ * √((n : ℝ) + 1)) / (3 * √ηBar * √p) + ((n : ℝ) + 1) / p ≤
      C₀ / (9 * ηBar) + 2 * (((n : ℝ) + 1) / p) by linarith)
    (mul_nonneg hηBar.le (sq_nonneg d))
  have hcombine :
      (1 / 2 : ℝ) * C₀ * d ^ 2 + (ηBar / (2 * p)) * ((n : ℝ) + 1) * d ^ 2 +
        (C₀ / (9 * ηBar) + 2 * (((n : ℝ) + 1) / p)) * ηBar * d ^ 2 =
      (5 * ηBar / (2 * p)) * ((n : ℝ) + 1) * d ^ 2 + (11 / 18 : ℝ) * C₀ * d ^ 2 := by
    field_simp [hηBar.ne', hp.ne']; ring
  nlinarith [hscale, hfinal_mul, hcombine]

/-- **Explicit Banach-space convergence rate bound (Section 3, lines 1041–1205).** Under
$0 < \eta_i < 2\mu / \|A\|^2$ and the benchmark source condition
$\xi^\dagger = A^* \lambda^\dagger \in \partial \mathcal{R}(x^\dagger)$, setting
$\bar{\eta} := \max_i \eta_i$, $\varepsilon_0 := 2\mu / (\bar{\eta} \|A\|^2) - 1$,
$C_0 := (1 + \varepsilon_0^{-1}) \bar{\eta}$, and $M_0 := \sum_{i=1}^p \eta_i^{-1}
\|\lambda_i^\dagger\|^2$, the expected squared primal error satisfies
$$\mu \, \mathbb{E}[\|x_n^\delta - x^\dagger\|^2] \le \frac{p M_0}{n+1} +
\frac{5 \bar{\eta}}{2 p} (n+1) \delta^2 + \frac{11}{18} C_0 \delta^2$$
for every $n \ge 0$. -/
theorem banach_shb_explicit_bound {p : ℕ} {Ω X : Type*} {Y : Fin p → Type*}
    [MeasurableSpace Ω] {μMeas : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    {μ : ℝ} (hμ : 0 < μ) {R : X → EReal} (hR : IsERealStronglyConvex μ R)
    (hdom : ∃ x, R x ≠ ⊤) (hlsc : LowerSemicontinuous R)
    {A : ∀ i : Fin p, X →L[ℝ] Y i} {y yδ : ∀ i : Fin p, Y i} {δ η : Fin p → ℝ}
    {idx : ℕ → Ω → Fin p} (hidx : IsUniformIIDSeq μMeas idx)
    (hη_pos : ∀ i, 0 < η i) (hη_lt : ∀ i, η i * ‖bundledOp A‖ ^ 2 < 2 * μ)
    (hnoise : ∀ i, ‖yδ i - y i‖ ≤ δ i)
    {xDag : X} (hxDag_sol : ∀ i, A i xDag = y i)
    {lamDag : PiLp 2 Y} (hsc : HasBanachSourceCondition R A xDag lamDag) (n : ℕ) :
    have := hidx.neZero
    let ηBar := maxStep η
    let ε₀ := 2 * μ / (ηBar * ‖bundledOp A‖ ^ 2) - 1
    let C₀ := (1 + ε₀⁻¹) * ηBar
    let M₀ := ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2
    μ * ∫ ω, ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2 ∂μMeas ≤
      ((p : ℝ) * M₀) / ((n : ℝ) + 1) +
        (5 * ηBar / (2 * (p : ℝ))) * ((n : ℝ) + 1) * totalNoise δ ^ 2 +
        (11 / 18 : ℝ) * C₀ * totalNoise δ ^ 2 := by
  have hprob := hidx.isProbabilityMeasure
  have hp_ne : NeZero p := hidx.neZero
  let ηBar := maxStep η
  let ε₀ := 2 * μ / (ηBar * ‖bundledOp A‖ ^ 2) - 1
  let C₀ := (1 + ε₀⁻¹) * ηBar
  let M₀ := ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_ne.pos
  have hηBar_pos : 0 < ηBar := maxStep_pos hη_pos
  have hM₀_nn : 0 ≤ M₀ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (one_div_nonneg.mpr (hη_pos i).le) (sq_nonneg _)
  by_cases hAnorm : ‖bundledOp A‖ = 0
  · have hA0 : bundledOp A = 0 := norm_eq_zero.mp hAnorm
    have hAdj0 : bundledBanachAdjoint A = 0 := by ext v x; simp [bundledBanachAdjoint_def, hA0]
    have hxDag_eq : banachConjGrad R 0 = xDag :=
      banachConjGrad_eq_of_mem_subdifferential hμ hR (by simpa [hAdj0] using hsc)
    have hxn_eq : ∀ ω, banachShbPrimalX R A yδ η idx n ω = xDag := fun ω ↦ by
      rw [banachShbPrimalX_def, banachShbDualXi_eq_bundledBanachAdjoint_banachShbDualLambda,
        hAdj0, zero_apply, hxDag_eq]
    have hint0 : (∫ ω, ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2 ∂μMeas) = 0 := by
      simp [hxn_eq]
    dsimp only
    rw [hint0, mul_zero,
      show (1 + (2 * μ / (maxStep η * ‖bundledOp A‖ ^ 2) - 1)⁻¹) * maxStep η = 0 by
        rw [hAnorm]; norm_num]
    norm_num
    exact add_nonneg
      (div_nonneg
        (mul_nonneg (Nat.cast_nonneg p)
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hη_pos i).le) (sq_nonneg _)))
        (by positivity))
      (mul_nonneg
        (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hηBar_pos.le) (by positivity))
          (by positivity))
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg (δ i)))
  · have hAnorm_pos : 0 < ‖bundledOp A‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAnorm)
    have hηBar_lt : ηBar * ‖bundledOp A‖ ^ 2 < 2 * μ :=
      (lt_div_iff₀ (sq_pos_of_pos hAnorm_pos)).mp
        (maxStep_lt_iff.mpr fun i ↦ (lt_div_iff₀ (sq_pos_of_pos hAnorm_pos)).mpr (hη_lt i))
    have hε₀_pos : 0 < ε₀ := by
      dsimp only [ε₀]; rw [sub_pos, lt_div_iff₀ (mul_pos hηBar_pos (sq_pos_of_pos hAnorm_pos))]
      linarith
    have h1_add_ε₀ : (1 + ε₀) * ηBar * ‖bundledOp A‖ ^ 2 = 2 * μ := by
      dsimp only [ε₀]
      have hne : ηBar * ‖bundledOp A‖ ^ 2 ≠ 0 :=
        (mul_pos hηBar_pos (sq_pos_of_pos hAnorm_pos)).ne'
      field_simp [hne]; ring
    have hC₀_pos : 0 < C₀ := mul_pos (by positivity) hηBar_pos
    have hres_bound : ∀ k ω,
        (1 / (p : ℝ)) *
          ∑ i : Fin p, η i * ‖A i (banachShbPrimalX R A yδ η idx k ω) - yδ i‖ ^ 2 ≤
        (2 * μ / (p : ℝ)) * ‖banachShbPrimalX R A yδ η idx k ω - xDag‖ ^ 2 +
          (C₀ * totalNoise δ ^ 2) / (p : ℝ) := by
      intro k ω
      let xk := banachShbPrimalX R A yδ η idx k ω
      have hsum_le :
          ∑ i : Fin p, η i * ‖A i xk - yδ i‖ ^ 2 ≤
            2 * μ * ‖xk - xDag‖ ^ 2 + C₀ * totalNoise δ ^ 2 := by
        have h1 : ∑ i : Fin p, η i * ‖A i xk - yδ i‖ ^ 2 ≤
            ηBar * ∑ i : Fin p, ((1 + ε₀) * ‖A i (xk - xDag)‖ ^ 2 + (1 + ε₀⁻¹) * (δ i) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have htri : ‖A i xk - yδ i‖ ≤ ‖A i (xk - xDag)‖ + δ i := by
            have hsub : A i xk - yδ i = A i (xk - xDag) - (yδ i - y i) := by
              rw [map_sub, hxDag_sol i]; abel
            rw [hsub]; exact (norm_sub_le _ _).trans (add_le_add le_rfl (hnoise i))
          have hyoung : (‖A i (xk - xDag)‖ + δ i) ^ 2 ≤
              (1 + ε₀) * ‖A i (xk - xDag)‖ ^ 2 + (1 + ε₀⁻¹) * (δ i) ^ 2 := by
            set a := ‖A i (xk - xDag)‖
            set b := δ i
            have hid : (1 + ε₀) * a ^ 2 + (1 + ε₀⁻¹) * b ^ 2 - (a + b) ^ 2 =
                ε₀⁻¹ * (ε₀ * a - b) ^ 2 := by field_simp [hε₀_pos.ne']; ring
            linarith [mul_nonneg (inv_nonneg.mpr hε₀_pos.le) (sq_nonneg (ε₀ * a - b))]
          exact (mul_le_mul_of_nonneg_right (le_maxStep η i) (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hyoung)
              hηBar_pos.le)
        have h2 :
            ηBar * ∑ i : Fin p, ((1 + ε₀) * ‖A i (xk - xDag)‖ ^ 2 + (1 + ε₀⁻¹) * (δ i) ^ 2) =
              (1 + ε₀) * ηBar * ‖bundledOp A (xk - xDag)‖ ^ 2 + C₀ * totalNoise δ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← norm_bundledOp_apply_sq, ← sq_totalNoise]
          dsimp only [C₀]; ring
        have hnorm_sq : ‖bundledOp A (xk - xDag)‖ ^ 2 ≤ ‖bundledOp A‖ ^ 2 * ‖xk - xDag‖ ^ 2 := by
          calc ‖bundledOp A (xk - xDag)‖ ^ 2 ≤ (‖bundledOp A‖ * ‖xk - xDag‖) ^ 2 := by
                gcongr; exact (bundledOp A).le_opNorm (xk - xDag)
            _ = ‖bundledOp A‖ ^ 2 * ‖xk - xDag‖ ^ 2 := by ring
        have h3 : (1 + ε₀) * ηBar * ‖bundledOp A (xk - xDag)‖ ^ 2 ≤ 2 * μ * ‖xk - xDag‖ ^ 2 := by
          calc (1 + ε₀) * ηBar * ‖bundledOp A (xk - xDag)‖ ^ 2
              ≤ (1 + ε₀) * ηBar * (‖bundledOp A‖ ^ 2 * ‖xk - xDag‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
            _ = 2 * μ * ‖xk - xDag‖ ^ 2 := by linear_combination ‖xk - xDag‖ ^ 2 * h1_add_ε₀
        linarith
      calc
        (1 / (p : ℝ)) * ∑ i : Fin p, η i * ‖A i xk - yδ i‖ ^ 2
          ≤ (1 / (p : ℝ)) * (2 * μ * ‖xk - xDag‖ ^ 2 + C₀ * totalNoise δ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (2 * μ / (p : ℝ)) * ‖xk - xDag‖ ^ 2 + (C₀ * totalNoise δ ^ 2) / (p : ℝ) := by ring
    let Er : ℕ → ℝ := fun k ↦ ∫ ω, banachShbDualEnergy R A yδ η idx lamDag k ω ∂μMeas
    let EΔ : ℕ → ℝ := fun k ↦ ∫ ω, banachShbBregmanGap R A yδ η idx xDag k ω ∂μMeas
    have hEΔ_bound := banachShb_solve_recurrence (Er := Er) (EΔ := EΔ) hM₀_nn hC₀_pos hηBar_pos
      (totalNoise_nonneg δ) hp_pos (by simp [Er, M₀])
      (fun k ↦ integral_nonneg
        (banachShbDualEnergy_nonneg R A yδ idx (fun i ↦ (hη_pos i).le) lamDag k))
      (fun k ↦ integral_nonneg fun ω ↦ banachSubgradBregmanDiv_nonneg
        (banachConjGrad_mem_subdifferential hμ hR hdom hlsc _)
        (TauCeti.ne_top_of_mem_subdifferential TauCeti.strongDualPairing hsc))
      (fun k ↦ by
        have hs := banachShb_expected_energy_step hμ hR hdom hlsc hidx hη_pos hnoise
          hxDag_sol hsc k
        have hint_xsq :=
          integrable_norm_banachShbPrimalX_sub_sq R A yδ η hidx.measurable xDag k (μMeas := μMeas)
        have hm := integral_mono
          ((integrable_sum_step_norm_residual_sq R A yδ η hidx.measurable k
            (μMeas := μMeas)).const_mul (1 / (p : ℝ)))
          ((hint_xsq.const_mul (2 * μ / (p : ℝ))).add
            (integrable_const ((C₀ * totalNoise δ ^ 2) / (p : ℝ))))
          (hres_bound k)
        dsimp only [Pi.add_apply] at hm
        rw [integral_const_mul,
          integral_add (hint_xsq.const_mul _) (integrable_const _),
          integral_const_mul, integral_const] at hm
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hm
        dsimp only [Er, EΔ, ηBar] at hs hm ⊢
        linarith) n
    have hμ_le_Δ : μ * (∫ ω, ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2 ∂μMeas) ≤ EΔ n := by
      have hm := integral_mono
        ((integrable_norm_banachShbPrimalX_sub_sq R A yδ η hidx.measurable xDag n
          (μMeas := μMeas)).const_mul μ)
        (integrable_banachShbBregmanGap R A yδ η hidx.measurable xDag n (μMeas := μMeas))
        (fun ω ↦ by
          have hsub := mul_norm_sq_le_banachSubgradBregmanDiv hR
            (banachConjGrad_mem_subdifferential hμ hR hdom hlsc
              (banachShbDualXi R A yδ η idx n ω))
            (TauCeti.ne_top_of_mem_subdifferential TauCeti.strongDualPairing hsc)
          rw [norm_sub_rev] at hsub
          exact hsub)
      rwa [integral_const_mul] at hm
    dsimp only [ηBar, ε₀, C₀, M₀] at hEΔ_bound ⊢
    exact hμ_le_Δ.trans hEΔ_bound

/-- **Section 3 Convergence Rate Theorem (lines 1041–1047).** Under $0 < \eta_i < 2\mu / \|A\|^2$
and the source condition $A^* \lambda^\dagger \in \partial \mathcal{R}(x^\dagger)$, there exists
$C > 0$ independent of $n$ and $\delta$ such that
$$\mathbb{E}[\|x_n^\delta - x^\dagger\|^2] \le C \left(\frac{p M_0}{n+1} +
\frac{1}{p}(n+1)\delta^2 + \delta^2\right)$$
for all $n \ge 0$. -/
theorem banach_shb_rate {p : ℕ} {Ω X : Type*} {Y : Fin p → Type*}
    [MeasurableSpace Ω] {μMeas : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    {μ : ℝ} (hμ : 0 < μ) {R : X → EReal} (hR : IsERealStronglyConvex μ R)
    (hdom : ∃ x, R x ≠ ⊤) (hlsc : LowerSemicontinuous R)
    {A : ∀ i : Fin p, X →L[ℝ] Y i} {y : ∀ i : Fin p, Y i} {η : Fin p → ℝ}
    {idx : ℕ → Ω → Fin p} (hidx : IsUniformIIDSeq μMeas idx)
    (hη_pos : ∀ i, 0 < η i) (hη_lt : ∀ i, η i * ‖bundledOp A‖ ^ 2 < 2 * μ)
    {xDag : X} (hxDag_sol : ∀ i, A i xDag = y i)
    {lamDag : PiLp 2 Y} (hsc : HasBanachSourceCondition R A xDag lamDag) :
    let M₀ := ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2
    ∃ C > 0, ∀ {yδ : ∀ i : Fin p, Y i} {δ : Fin p → ℝ},
      (∀ i, ‖yδ i - y i‖ ≤ δ i) → ∀ n : ℕ,
        ∫ ω, ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2 ∂μMeas ≤
          C * (((p : ℝ) * M₀) / ((n : ℝ) + 1) +
            (1 / (p : ℝ)) * ((n : ℝ) + 1) * totalNoise δ ^ 2 + totalNoise δ ^ 2) := by
  have hp_ne : NeZero p := hidx.neZero
  let ηBar := maxStep η
  let ε₀ := 2 * μ / (ηBar * ‖bundledOp A‖ ^ 2) - 1
  let C₀ := (1 + ε₀⁻¹) * ηBar
  let M₀ := ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2
  let C : ℝ := max 1 (max (5 * ηBar / 2) ((11 / 18 : ℝ) * C₀)) / μ
  refine ⟨C, div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hμ, fun {yδ δ} hnoise n ↦ ?_⟩
  have hexp := banach_shb_explicit_bound hμ hR hdom hlsc hidx hη_pos hη_lt hnoise hxDag_sol hsc n
  have hM₀_nn : 0 ≤ M₀ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (one_div_nonneg.mpr (hη_pos i).le) (sq_nonneg _)
  have hμC : (1 : ℝ) ≤ μ * C := by
    dsimp only [C]; rw [mul_div_cancel₀ _ hμ.ne']; exact le_max_left _ _
  have hc2 : 5 * ηBar / 2 ≤ μ * C := by
    dsimp only [C]; rw [mul_div_cancel₀ _ hμ.ne']; exact (le_max_left _ _).trans (le_max_right _ _)
  have hc3 : (11 / 18 : ℝ) * C₀ ≤ μ * C := by
    dsimp only [C]; rw [mul_div_cancel₀ _ hμ.ne']; exact (le_max_right _ _).trans (le_max_right _ _)
  have hterm1 :
      ((p : ℝ) * M₀) / ((n : ℝ) + 1) ≤ (μ * C) * (((p : ℝ) * M₀) / ((n : ℝ) + 1)) := by
    simpa using mul_le_mul_of_nonneg_right hμC (by positivity : 0 ≤ ((p : ℝ) * M₀) / ((n : ℝ) + 1))
  have hterm2 :
      (5 * ηBar / (2 * (p : ℝ))) * ((n : ℝ) + 1) * totalNoise δ ^ 2 ≤
        (μ * C) * ((1 / (p : ℝ)) * ((n : ℝ) + 1) * totalNoise δ ^ 2) := by
    calc (5 * ηBar / (2 * (p : ℝ))) * ((n : ℝ) + 1) * totalNoise δ ^ 2
        = (5 * ηBar / 2) * ((1 / (p : ℝ)) * ((n : ℝ) + 1) * totalNoise δ ^ 2) := by ring
      _ ≤ (μ * C) * ((1 / (p : ℝ)) * ((n : ℝ) + 1) * totalNoise δ ^ 2) :=
          mul_le_mul_of_nonneg_right hc2 (by positivity)
  have hterm3 : (11 / 18 : ℝ) * C₀ * totalNoise δ ^ 2 ≤ (μ * C) * totalNoise δ ^ 2 :=
    mul_le_mul_of_nonneg_right hc3 (sq_nonneg (totalNoise δ))
  have hμ_int :
      μ * ∫ ω, ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2 ∂μMeas ≤
        μ * (C * (((p : ℝ) * M₀) / ((n : ℝ) + 1) +
          (1 / (p : ℝ)) * ((n : ℝ) + 1) * totalNoise δ ^ 2 + totalNoise δ ^ 2)) := by
    dsimp only [ηBar, ε₀, C₀, M₀] at hexp hterm1 hterm2 hterm3 ⊢; linarith
  exact le_of_mul_le_mul_left hμ_int hμ

/-- ***A priori* $O(\delta)$ stopping-rule convergence rate (lines 1048–1052).** When the
stopping index $n_\delta$ satisfies $c_1 \delta^{-1} \le (n_\delta + 1) / p \le c_2 \delta^{-1}$
for $0 < \delta \le \delta_0$, the expected squared primal error satisfies
$\mathbb{E}[\|x_{n_\delta}^\delta - x^\dagger\|^2] = O(\delta)$. -/
theorem banach_shb_apriori_rate {p : ℕ} {Ω X : Type*} {Y : Fin p → Type*}
    [MeasurableSpace Ω] {μMeas : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    {μ : ℝ} (hμ : 0 < μ) {R : X → EReal} (hR : IsERealStronglyConvex μ R)
    (hdom : ∃ x, R x ≠ ⊤) (hlsc : LowerSemicontinuous R)
    {A : ∀ i : Fin p, X →L[ℝ] Y i} {y : ∀ i : Fin p, Y i} {η : Fin p → ℝ}
    {idx : ℕ → Ω → Fin p} (hidx : IsUniformIIDSeq μMeas idx)
    (hη_pos : ∀ i, 0 < η i) (hη_lt : ∀ i, η i * ‖bundledOp A‖ ^ 2 < 2 * μ)
    {xDag : X} (hxDag_sol : ∀ i, A i xDag = y i)
    {lamDag : PiLp 2 Y} (hsc : HasBanachSourceCondition R A xDag lamDag)
    {c₁ c₂ δ₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₀ : 0 < δ₀) :
    ∃ C > 0, ∀ {yδ : ∀ i : Fin p, Y i} {δ : Fin p → ℝ} {nδ : ℕ},
      (∀ i, ‖yδ i - y i‖ ≤ δ i) →
      0 < totalNoise δ →
      totalNoise δ ≤ δ₀ →
      c₁ * (totalNoise δ)⁻¹ ≤ ((nδ : ℝ) + 1) / (p : ℝ) →
      ((nδ : ℝ) + 1) / (p : ℝ) ≤ c₂ * (totalNoise δ)⁻¹ →
      ∫ ω, ‖banachShbPrimalX R A yδ η idx nδ ω - xDag‖ ^ 2 ∂μMeas ≤ C * totalNoise δ := by
  have hp_ne : NeZero p := hidx.neZero
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_ne.pos
  obtain ⟨C₀, hC₀_pos, hrate⟩ :=
    banach_shb_rate hμ hR hdom hlsc hidx hη_pos hη_lt hxDag_sol hsc
  let M₀ := ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2
  have hM₀_nn : 0 ≤ M₀ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (one_div_nonneg.mpr (hη_pos i).le) (sq_nonneg _)
  let C : ℝ := C₀ * (c₁⁻¹ * M₀ + c₂ + δ₀)
  refine ⟨C, mul_pos hC₀_pos (by positivity), fun {yδ δ nδ} hnoise hδ_pos hδ_le hlow hhigh ↦ ?_⟩
  have hinv_ratio : (p : ℝ) / ((nδ : ℝ) + 1) ≤ c₁⁻¹ * totalNoise δ := by
    have h1 := (inv_le_inv₀ (div_pos (by positivity) hp_pos)
      (mul_pos hc₁ (inv_pos.mpr hδ_pos))).mpr hlow
    rwa [inv_div, mul_inv, inv_inv] at h1
  have hterm1 : ((p : ℝ) * M₀) / ((nδ : ℝ) + 1) ≤ (c₁⁻¹ * M₀) * totalNoise δ := by
    rw [mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right hinv_ratio hM₀_nn).trans_eq (by ring)
  have hterm2 : (1 / (p : ℝ)) * ((nδ : ℝ) + 1) * totalNoise δ ^ 2 ≤ c₂ * totalNoise δ := by
    calc (1 / (p : ℝ)) * ((nδ : ℝ) + 1) * totalNoise δ ^ 2
        = (((nδ : ℝ) + 1) / (p : ℝ)) * totalNoise δ ^ 2 := by ring
      _ ≤ (c₂ * (totalNoise δ)⁻¹) * totalNoise δ ^ 2 :=
          mul_le_mul_of_nonneg_right hhigh (sq_nonneg _)
      _ = c₂ * totalNoise δ := by field_simp [hδ_pos.ne']
  have hterm3 : totalNoise δ ^ 2 ≤ δ₀ * totalNoise δ :=
    (sq _).trans_le (mul_le_mul_of_nonneg_right hδ_le hδ_pos.le)
  calc ∫ ω, ‖banachShbPrimalX R A yδ η idx nδ ω - xDag‖ ^ 2 ∂μMeas
      ≤ C₀ * (((p : ℝ) * M₀) / ((nδ : ℝ) + 1) +
          (1 / (p : ℝ)) * ((nδ : ℝ) + 1) * totalNoise δ ^ 2 + totalNoise δ ^ 2) :=
        hrate hnoise nδ
    _ ≤ C₀ * ((c₁⁻¹ * M₀) * totalNoise δ + c₂ * totalNoise δ + δ₀ * totalNoise δ) := by gcongr
    _ = C * totalNoise δ := by dsimp only [C]; ring

end BanachConvergenceRate


end Papers.arxiv_2406_16814
