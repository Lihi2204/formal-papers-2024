module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bryan E. Cain,
"Characteristics of Distance Matrices, A Second Look",
arXiv:2411.12082 (v1, 2024-11-18), https://arxiv.org/abs/2411.12082.
Original paper copyright (c) 2024 Bryan E. Cain, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated
and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2411_12082.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Concordance, Uniform Nearest-Neighbor Expectation, Correlation, and Appendix Volume Integrals

This module formalizes the mathematical properties of nearest-neighbor concordance, the expected
nearest-neighbor distance to `0` under the uniform cube distribution on `[-L, L]^n`, the
expectation, covariance, variance, and Pearson correlation coefficient of distance matrices, and
the Appendix volume-scaling and Gamma-integral identities from Bryan E. Cain, *Characteristics of
Distance Matrices, A Second Look* (`arXiv:2411.12082v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2411.12082».cord_comm`, `Papers.«arxiv-2411.12082».cord_nonneg`,
  `Papers.«arxiv-2411.12082».cord_le_one`, `Papers.«arxiv-2411.12082».cord_mem_grid`: symmetry,
  unit-interval bounds, and rational denominator-$n$ grid membership of concordance.
* `Papers.«arxiv-2411.12082».cord_tendsto_mem_grid`,
  `Papers.«arxiv-2411.12082».cord_eventually_const_of_tendsto`,
  `Papers.«arxiv-2411.12082».cord_ne_of_irrational`,
  `Papers.«arxiv-2411.12082».not_tendsto_cord_of_irrational`: grid-closedness, eventual constancy
  of converging concordance sequences, and irrationality obstruction for fixed row count $n$.
* `Papers.«arxiv-2411.12082».uniformCubeNnExp`, `Papers.«arxiv-2411.12082».uniformCubeNnExp_eq`,
  `Papers.«arxiv-2411.12082».tendsto_uniformCubeNnExp_atTop`: expected distance from $0$ to the
  closest of $n$ points uniformly distributed on $[-L, L]$, its closed form $L / (n + 1)$,
  divergence as $L \to \infty$, and specializations for $n = 1, 2, 3$.
* `Papers.«arxiv-2411.12082».distMatrixExp_eq_upper_sum`,
  `Papers.«arxiv-2411.12082».nat_mul_distMatrixExp_eq_pred_mul_upperExp`,
  `Papers.«arxiv-2411.12082».distMatrixCov_eq_exp_hadamard_sub`,
  `Papers.«arxiv-2411.12082».distMatrixVar_eq_exp_hadamard_sub`,
  `Papers.«arxiv-2411.12082».distMatrixCorr_comm`,
  `Papers.«arxiv-2411.12082».abs_distMatrixCorr_le_one`,
  `Papers.«arxiv-2411.12082».distMatrixCorr_appendCols_constColMatrix`,
  `Papers.«arxiv-2411.12082».distMatrixCorr_eq_one_of_smul`: expectation, covariance, variance,
  symmetry, Cauchy–Schwarz bound, constant-column invariance, and positive scalar-multiple unit
  correlation of distance matrices.
* `Papers.«arxiv-2411.12082».volume_smul_fin_eq`, `Papers.«arxiv-2411.12082».appendixPdf`,
  `Papers.«arxiv-2411.12082».integral_appendix_expected_radius`,
  `Papers.«arxiv-2411.12082».expected_scaled_volume_eq`: Lebesgue volume scaling in $\mathbb{R}^k$,
  nearest-neighbor radial density, Gamma-function expected radius, and $V_0$-independent expected
  scaled volume.

## Source correspondence

Corresponds to `arXiv:2411.12082v1` (`main.tex`):
* Concordance (lines 333–340, 367–371): `cord_comm`, `cord_nonneg`, `cord_le_one`, `cord_mem_grid`,
  `cord_tendsto_mem_grid`, `cord_eventually_const_of_tendsto`, `cord_ne_of_irrational`,
  `not_tendsto_cord_of_irrational`.
* Concerns about (T23)'s Treatment of Concordance (lines 385–395): `uniformCubeNnExp`,
  `uniformCubeNnExp_eq`, `tendsto_uniformCubeNnExp_atTop`, `uniformCubeNnExp_one`,
  `uniformCubeNnExp_two`, `uniformCubeNnExp_three`, `uniformCubeNnExp_three_firstOctant`,
  `uniformCubeNnExp_three_octant_sum`.
* The Correlation Coefficient of Two Distance Matrices (lines 403–422, 496–502, 538–540):
  `distMatrixExp_eq_upper_sum`, `nat_mul_distMatrixExp_eq_pred_mul_upperExp`,
  `distMatrixCov_eq_exp_hadamard_sub`, `distMatrixVar_eq_exp_hadamard_sub`,
  `distMatrixVar_nonneg`, `distMatrixVar_pos_iff`, `distMatrixCorr_comm`,
  `abs_distMatrixCorr_le_one`, `distMatrixCorr_appendCols_constColMatrix`,
  `distMatrixCorr_eq_one_of_smul`.
* Appendix (lines 551–566): `volume_smul_fin_eq`, `appendixPdf`,
  `hasDerivAt_one_sub_exp_neg_mul_rpow`, `hasDerivAt_exp_neg_mul_rpow`,
  `integral_appendix_expected_radius`, `integral_appendix_pdf_eq_one`, `expected_scaled_volume_eq`.
-/

public section

open scoped ENNReal Matrix Pointwise

namespace Papers.arxiv_2411_12082

/-! ### Concordance properties and rationality obstruction -/

/-- Concordance is symmetric in the two row functionals:
$\mathrm{CORD}(F_1, F_2, X) = \mathrm{CORD}(F_2, F_1, X)$. -/
theorem cord_comm (F₁ F₂ : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    cord F₁ F₂ X = cord F₂ F₁ X := by
  rw [cord_def, cord_def]
  refine congrArg (fun c : ℕ ↦ (c : ℝ) / (n : ℝ)) (congrArg Finset.card ?_)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]

/-- Concordance is always nonnegative. -/
theorem cord_nonneg (F₁ F₂ : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    0 ≤ cord F₁ F₂ X := by
  rw [cord_def]
  positivity

/-- For `1 ≤ n`, concordance is bounded above by `1`. -/
theorem cord_le_one (F₁ F₂ : RowFunctional) {n k : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    cord F₁ F₂ X ≤ 1 := by
  rw [cord_def]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine (div_le_one hn0).mpr ?_
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ nearSet F₁ X i = nearSet F₂ X i).card ≤ n := by
    simpa using Finset.card_filter_le Finset.univ
      (fun i : Fin n ↦ nearSet F₁ X i = nearSet F₂ X i)
  exact_mod_cast hcard

/-- For `1 ≤ n`, concordance takes values in the rational grid $\{0/n, 1/n, \dots, n/n\}$. -/
theorem cord_mem_grid (F₁ F₂ : RowFunctional) {n k : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    cord F₁ F₂ X ∈ {q : ℝ | ∃ m ≤ n, q = (m : ℝ) / (n : ℝ)} := by
  have _ := hn
  refine ⟨(Finset.univ.filter fun i : Fin n ↦ nearSet F₁ X i = nearSet F₂ X i).card, ?_,
    cord_def F₁ F₂ X⟩
  simpa using Finset.card_filter_le Finset.univ
    (fun i : Fin n ↦ nearSet F₁ X i = nearSet F₂ X i)

private lemma cordGrid_eq_image (n : ℕ) :
    {q : ℝ | ∃ m ≤ n, q = (m : ℝ) / (n : ℝ)} =
      ((Finset.Iic n).image (fun m : ℕ ↦ (m : ℝ) / (n : ℝ)) : Set ℝ) := by
  ext q
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_Iic, Set.mem_image, Set.mem_Iic]
  tauto

/-- For fixed `1 ≤ n`, any limit of `cord F₁ F₂ (X r)` along a sequence of matrices with
possibly varying column counts `k r` belongs to the discrete grid $\{0/n, \dots, n/n\}$. -/
theorem cord_tendsto_mem_grid (F₁ F₂ : RowFunctional) {n : ℕ} (hn : 1 ≤ n) {k : ℕ → ℕ}
    {X : ∀ r : ℕ, Matrix (Fin n) (Fin (k r)) ℝ} {L : ℝ}
    (hL : Filter.Tendsto (fun r ↦ cord F₁ F₂ (X r)) Filter.atTop (nhds L)) :
    L ∈ {q : ℝ | ∃ m ≤ n, q = (m : ℝ) / (n : ℝ)} := by
  rw [cordGrid_eq_image n]
  exact ((Finset.Iic n).image (fun m : ℕ ↦ (m : ℝ) / (n : ℝ))).finite_toSet.isClosed.mem_of_tendsto
    hL (Filter.Eventually.of_forall fun r ↦ by
      have h := cord_mem_grid F₁ F₂ hn (X r)
      rwa [cordGrid_eq_image n] at h)

/-- For fixed `1 ≤ n`, any converging sequence `r ↦ cord F₁ F₂ (X r)` is eventually constant. -/
theorem cord_eventually_const_of_tendsto (F₁ F₂ : RowFunctional) {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ → ℕ} {X : ∀ r : ℕ, Matrix (Fin n) (Fin (k r)) ℝ} {L : ℝ}
    (hL : Filter.Tendsto (fun r ↦ cord F₁ F₂ (X r)) Filter.atTop (nhds L)) :
    ∀ᶠ r in Filter.atTop, cord F₁ F₂ (X r) = L := by
  let S : Finset ℝ := (Finset.Iic n).image (fun m : ℕ ↦ (m : ℝ) / (n : ℝ))
  have hmem : ∀ r, cord F₁ F₂ (X r) ∈ S := by
    intro r
    have h := cord_mem_grid F₁ F₂ hn (X r)
    rw [cordGrid_eq_image n] at h
    exact h
  have hne : ∀ y ∈ S.filter (fun y ↦ y ≠ L), ∀ᶠ r in Filter.atTop, cord F₁ F₂ (X r) ≠ y := by
    intro y hy
    rw [Finset.mem_filter] at hy
    exact hL.eventually_ne hy.2.symm
  have hall := Filter.eventually_all_finset (S.filter (fun y ↦ y ≠ L)) |>.mpr hne
  filter_upwards [hall] with r hr
  by_contra hneL
  exact hr (cord F₁ F₂ (X r)) (Finset.mem_filter.mpr ⟨hmem r, hneL⟩) rfl

/-- For fixed `1 ≤ n` and any irrational number `δ`, `cord F₁ F₂ X` can never equal `δ`. -/
theorem cord_ne_of_irrational (F₁ F₂ : RowFunctional) {n k : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin k) ℝ) {δ : ℝ} (hδ : Irrational δ) :
    cord F₁ F₂ X ≠ δ := by
  obtain ⟨m, _, hm⟩ := cord_mem_grid F₁ F₂ hn X
  rw [hm]
  have hrat : ((m : ℝ) / (n : ℝ)) = (((m : ℚ) / (n : ℚ) : ℚ) : ℝ) := by push_cast; rfl
  rw [hrat]
  exact (hδ.ne_rat _).symm

/-- For fixed `1 ≤ n` and any irrational number `δ`, no sequence `r ↦ cord F₁ F₂ (X r)` can
converge to `δ`. -/
theorem not_tendsto_cord_of_irrational (F₁ F₂ : RowFunctional) {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ → ℕ} (X : ∀ r : ℕ, Matrix (Fin n) (Fin (k r)) ℝ) {δ : ℝ} (hδ : Irrational δ) :
    ¬ Filter.Tendsto (fun r ↦ cord F₁ F₂ (X r)) Filter.atTop (nhds δ) := by
  intro hL
  obtain ⟨m, _, hm⟩ := cord_tendsto_mem_grid F₁ F₂ hn hL
  have hrat : δ = (((m : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
    rw [hm]
    push_cast
    rfl
  exact hδ.ne_rat _ hrat

/-! ### Expected nearest-neighbor distance to `0` on `[-L, L]^n` -/

/-- Expected distance from `0` to the nearest of `n` points drawn independently and uniformly
from `[-L, L]`, defined for `1 ≤ n` as
`(2 * L)⁻¹ ^ n * ∫ x in [-L, L]^n, min_{i} |x_i|`. -/
noncomputable def uniformCubeNnExp (n : ℕ) (L : ℝ) : ℝ :=
  if hn : 1 ≤ n then
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    (2 * L)⁻¹ ^ n *
      ∫ x in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-L) L),
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ |x i|)
  else 0

/-- Unfolding lemma for `uniformCubeNnExp` when `1 ≤ n`. -/
theorem uniformCubeNnExp_def {n : ℕ} (hn : 1 ≤ n) (L : ℝ) :
    uniformCubeNnExp n L =
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      (2 * L)⁻¹ ^ n *
        ∫ x in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-L) L),
          Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ |x i|) := by
  rw [uniformCubeNnExp]
  split_ifs
  rfl

private lemma continuous_finset_inf'_abs {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) :
    Continuous fun x : Fin n → ℝ ↦ s.inf' hs (fun i : Fin n ↦ |x i|) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    by_cases hs' : s.Nonempty
    · have heq : (fun x : Fin n → ℝ ↦ (Finset.cons a s ha).inf' hs (fun i ↦ |x i|)) =
          fun x ↦ min |x a| (s.inf' hs' (fun i ↦ |x i|)) := by
        ext x
        exact Finset.inf'_cons (f := fun i : Fin n ↦ |x i|) hs'
      rw [heq]
      exact (continuous_abs.comp (continuous_apply a)).min (ih hs')
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs'
      exact continuous_abs.comp (continuous_apply a)

private lemma volume_Icc_union_Icc_abs {L t : ℝ} (ht0 : 0 < t) (htL : t ≤ L) :
    MeasureTheory.volume (Set.Icc (-L) (-t) ∪ Set.Icc t L) =
      ENNReal.ofReal (2 * (L - t)) := by
  have hdisj : Disjoint (Set.Icc (-L) (-t)) (Set.Icc t L) := by
    rw [Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    linarith [hx1.2, hx2.1]
  rw [MeasureTheory.measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

/-- For `1 ≤ n` and `0 < L`, the expected distance from `0` to the closest of `n` uniform
points in `[-L, L]` equals `L / (n + 1)`. -/
theorem uniformCubeNnExp_eq {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 < L) :
    uniformCubeNnExp n L = L / (n + 1 : ℝ) := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [uniformCubeNnExp_def hn L]
  let C : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-L) L)
  let f : (Fin n → ℝ) → ℝ := fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ |x i|)
  have hf_cont : Continuous f := continuous_finset_inf'_abs Finset.univ Finset.univ_nonempty
  have hC_comp : IsCompact C := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hC_meas : MeasurableSet C := hC_comp.measurableSet
  have hf_int : MeasureTheory.IntegrableOn f C MeasureTheory.volume :=
    hf_cont.continuousOn.integrableOn_compact hC_comp
  have hf_nn : 0 ≤ᵐ[MeasureTheory.volume.restrict C] f := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only [f]
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin n ↦ |x i|)
    rw [hi]
    exact abs_nonneg _
  have hf_bdd : f ≤ᵐ[MeasureTheory.volume.restrict C] (fun _ ↦ L) := by
    refine (MeasureTheory.ae_restrict_mem hC_meas).mono fun x hx ↦ ?_
    let i₀ : Fin n := ⟨0, hn⟩
    have hi₀ : x i₀ ∈ Set.Icc (-L) L := hx i₀ (Set.mem_univ i₀)
    exact (Finset.inf'_le (fun i : Fin n ↦ |x i|) (Finset.mem_univ i₀)).trans
      (abs_le.mpr ⟨hi₀.1, hi₀.2⟩)
  have hlayer := hf_int.integral_eq_integral_Ioc_meas_le hf_nn hf_bdd
  have hslice : ∀ t ∈ Set.Ioc (0 : ℝ) L,
      (MeasureTheory.volume.restrict C).real {x : Fin n → ℝ | t ≤ f x} =
        (2 * (L - t)) ^ n := by
    intro t ht
    have hset : C ∩ {x : Fin n → ℝ | t ≤ f x} =
        Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-L) (-t) ∪ Set.Icc t L) := by
      ext x
      simp only [C, f, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_ofPred_eq, Finset.le_inf'_iff, Set.mem_union, Set.mem_Icc]
      constructor
      · intro ⟨hxC, hxt⟩ i
        have hxti := hxt i (Finset.mem_univ i)
        rcases le_or_gt 0 (x i) with hxi | hxi
        · right
          rw [abs_of_nonneg hxi] at hxti
          exact ⟨hxti, (hxC i).2⟩
        · left
          rw [abs_of_neg hxi] at hxti
          exact ⟨(hxC i).1, by linarith⟩
      · intro hxi
        refine ⟨fun i ↦ ?_, fun i _ ↦ ?_⟩
        · rcases hxi i with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, by linarith [ht.1]⟩
          · exact ⟨by linarith [ht.1], h2⟩
        · rcases hxi i with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact le_abs.mpr (Or.inr (by linarith))
          · exact le_abs.mpr (Or.inl h1)
    have hmeas_sub : MeasurableSet {x : Fin n → ℝ | t ≤ f x} :=
      (isClosed_le continuous_const hf_cont).measurableSet
    rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply hmeas_sub,
      Set.inter_comm, hset, MeasureTheory.volume_pi_pi]
    simp only [volume_Icc_union_Icc_abs ht.1 ht.2, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by linarith [ht.2] : 0 ≤ 2 * (L - t)),
      ENNReal.toReal_ofReal (pow_nonneg (by linarith [ht.2] : 0 ≤ 2 * (L - t)) n)]
  have hint_eq : ∫ x in C, f x = ∫ t in Set.Ioc (0 : ℝ) L, (2 * (L - t)) ^ n := by
    rw [hlayer]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hslice
  have hval : ∫ t in Set.Ioc (0 : ℝ) L, (2 * (L - t)) ^ n =
      (2 : ℝ) ^ n * (L ^ (n + 1) / (n + 1 : ℝ)) := by
    rw [← intervalIntegral.integral_of_le hL.le]
    have hmul : (fun t : ℝ ↦ (2 * (L - t)) ^ n) = fun t : ℝ ↦ (2 : ℝ) ^ n * (L - t) ^ n := by
      ext t
      rw [mul_pow]
    rw [hmul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ n) L, sub_self, sub_zero,
      integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  change (2 * L)⁻¹ ^ n * ∫ x in C, f x = L / (n + 1 : ℝ)
  rw [hint_eq, hval]
  have hinv : (2 * L)⁻¹ ^ n * ((2 : ℝ) ^ n * (L ^ (n + 1) / (n + 1 : ℝ))) =
      ((2 * L)⁻¹ ^ n * (2 * L) ^ n) * (L / (n + 1 : ℝ)) := by
    rw [mul_pow, pow_succ]
    ring
  rw [hinv, ← mul_pow, inv_mul_cancel₀ (by linarith : 2 * L ≠ 0), one_pow, one_mul]

/-- For fixed `1 ≤ n`, the expected nearest-neighbor distance `uniformCubeNnExp n L` diverges to
`+∞` as `L → +∞`. -/
theorem tendsto_uniformCubeNnExp_atTop {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (uniformCubeNnExp n) Filter.atTop Filter.atTop := by
  have hev : uniformCubeNnExp n =ᶠ[Filter.atTop] fun L : ℝ ↦ L / (n + 1 : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
    exact uniformCubeNnExp_eq hn hL
  refine Filter.Tendsto.congr' hev.symm ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact Filter.tendsto_id.atTop_div_const hpos

/-- Specialization to `n = 1`: expected distance from `0` to a uniform point on `[-L, L]` is
`L / 2`. -/
theorem uniformCubeNnExp_one {L : ℝ} (hL : 0 < L) :
    uniformCubeNnExp 1 L = L / 2 := by
  rw [uniformCubeNnExp_eq le_rfl hL]
  norm_num

/-- Specialization to `n = 2`: expected distance from `0` to the closer of two uniform points on
`[-L, L]` is `L / 3`. -/
theorem uniformCubeNnExp_two {L : ℝ} (hL : 0 < L) :
    uniformCubeNnExp 2 L = L / 3 := by
  rw [uniformCubeNnExp_eq (by decide) hL]
  norm_num

/-- Specialization to `n = 3`: expected distance from `0` to the closest of three uniform points
on `[-L, L]` is `L / 4`. -/
theorem uniformCubeNnExp_three {L : ℝ} (hL : 0 < L) :
    uniformCubeNnExp 3 L = L / 4 := by
  rw [uniformCubeNnExp_eq (by decide) hL]
  norm_num

/-- Explicit first-octant iterated interval integral `(2L)⁻³ ∫₀ᴸ ∫ₓᴸ ∫ₓᴸ x dz dy dx = L / 96`
for three uniform points on `[-L, L]`. -/
theorem uniformCubeNnExp_three_firstOctant {L : ℝ} (hL : 0 < L) :
    (2 * L)⁻¹ ^ 3 * ∫ x in (0 : ℝ)..L, ∫ _y in x..L, ∫ _z in x..L, x = L / 96 := by
  have hinner : ∀ x : ℝ, (∫ _y in x..L, ∫ _z in x..L, x) =
      L ^ 2 * x - 2 * L * x ^ 2 + x ^ 3 := by
    intro x
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp_rw [hinner]
  have hint1 :
      IntervalIntegrable (fun x : ℝ ↦ L ^ 2 * x - 2 * L * x ^ 2) MeasureTheory.volume 0 L :=
    ((intervalIntegral.intervalIntegrable_pow 1).const_mul (L ^ 2) |>.congr
      (fun _ _ ↦ by simp)).sub ((intervalIntegral.intervalIntegrable_pow 2).const_mul (2 * L))
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ x ^ 3) MeasureTheory.volume 0 L :=
    intervalIntegral.intervalIntegrable_pow 3
  rw [intervalIntegral.integral_add hint1 hint2]
  have hint1a : IntervalIntegrable (fun x : ℝ ↦ L ^ 2 * x) MeasureTheory.volume 0 L :=
    (intervalIntegral.intervalIntegrable_pow 1).const_mul (L ^ 2) |>.congr (fun _ _ ↦ by simp)
  have hint1b : IntervalIntegrable (fun x : ℝ ↦ 2 * L * x ^ 2) MeasureTheory.volume 0 L :=
    (intervalIntegral.intervalIntegrable_pow 2).const_mul (2 * L)
  rw [intervalIntegral.integral_sub hint1a hint1b]
  have hx1 : (∫ x in (0 : ℝ)..L, L ^ 2 * x) = L ^ 2 * (L ^ 2 / 2) := by
    have hpow1 : (fun x : ℝ ↦ L ^ 2 * x) = fun x : ℝ ↦ L ^ 2 * x ^ 1 := by ext x; simp
    rw [hpow1, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hx2 : (∫ x in (0 : ℝ)..L, 2 * L * x ^ 2) = 2 * L * (L ^ 3 / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hx3 : (∫ x in (0 : ℝ)..L, x ^ 3) = L ^ 4 / 4 := by
    rw [integral_pow]
    norm_num
  rw [hx1, hx2, hx3]
  have hLne : L ≠ 0 := hL.ne'
  field_simp
  ring

/-- Multiplying the single-coordinate first-octant contribution `L / 96` by the `24` symmetry
regions (`3` coordinates times `8` octants) yields `L / 4`. -/
theorem uniformCubeNnExp_three_octant_sum (L : ℝ) :
    24 * (L / 96) = L / 4 := by
  ring

/-! ### Distance matrix expectation, covariance, variance, and correlation -/

/-- For a symmetric hollow matrix `D`, the uniform expectation over `Fin n × Fin n` equals
`2 * S / n ^ 2`, where `S` is the sum of strict upper-triangular entries `i < j`. -/
theorem distMatrixExp_eq_upper_sum {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : D.IsSymm) (hDiag : ∀ i, D i i = 0) :
    distMatrixExp D =
      2 * (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), D p.1 p.2) /
        ((n : ℝ) ^ 2) := by
  rw [distMatrixExp_def]
  congr 1
  rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ D p.1 p.2)]
  let U : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let L : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  let M : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  have hpart : (Finset.univ : Finset (Fin n × Fin n)) = U ∪ (M ∪ L) := by
    ext ⟨i, j⟩
    simp only [U, M, L, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr hgt)
  have hdisj1 : Disjoint U (M ∪ L) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hU hML
    simp only [U, M, L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hU hML
    omega
  have hdisj2 : Disjoint M L := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hM hL
    simp only [M, L, Finset.mem_filter, Finset.mem_univ, true_and] at hM hL
    omega
  have hM0 : ∑ p ∈ M, D p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun ⟨i, j⟩ hp ↦ ?_
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    subst hp
    exact hDiag i
  have hLU : ∑ p ∈ L, D p.1 p.2 = ∑ p ∈ U, D p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h
      rfl
    · intro ⟨i, j⟩ hp
      refine ⟨(j, i), ?_, rfl⟩
      simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro ⟨i, j⟩ _
      exact hSymm.apply j i
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, hM0, hLU, zero_add, two_mul]

/-- Comparison between the full-grid expectation `distMatrixExp D = (1/n)(2S/n)` and the
strict upper-triangular expectation `distMatrixUpperExp D = (1/(n - 1))(2S/n)` for `1 < n`. -/
theorem nat_mul_distMatrixExp_eq_pred_mul_upperExp {n : ℕ} (hn : 1 < n)
    {D : Matrix (Fin n) (Fin n) ℝ} (hSymm : D.IsSymm) (hDiag : ∀ i, D i i = 0) :
    (n : ℝ) * distMatrixExp D = ((n : ℝ) - 1) * distMatrixUpperExp D := by
  rw [distMatrixExp_eq_upper_sum hSymm hDiag, distMatrixUpperExp_def]
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact this.ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  field_simp

/-- Covariance `distMatrixCov A B` is symmetric in `A` and `B`. -/
theorem distMatrixCov_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    distMatrixCov A B = distMatrixCov B A := by
  rw [distMatrixCov_def, distMatrixCov_def]
  congr 1
  ext i j
  simp only [Matrix.hadamard_apply]
  exact mul_comm _ _

/-- Standard covariance expansion
$\mathrm{cov}(A, B) = \mathbb{E}(A \odot B) - \mathbb{E}(A)\mathbb{E}(B)$. -/
theorem distMatrixCov_eq_exp_hadamard_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    distMatrixCov A B = distMatrixExp (A ⊙ B) - distMatrixExp A * distMatrixExp B := by
  by_cases hn : n = 0
  · subst hn
    simp [distMatrixCov_def, distMatrixExp_def]
  · have hn0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn)
    let μA := distMatrixExp A
    let μB := distMatrixExp B
    have hsumA : ∑ p : Fin n × Fin n, A p.1 p.2 = (n : ℝ) ^ 2 * μA := by
      dsimp [μA]
      rw [distMatrixExp_def, ← Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ A p.1 p.2)]
      field_simp
    have hsumB : ∑ p : Fin n × Fin n, B p.1 p.2 = (n : ℝ) ^ 2 * μB := by
      dsimp [μB]
      rw [distMatrixExp_def, ← Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ B p.1 p.2)]
      field_simp
    have hpt : ∀ p : Fin n × Fin n,
        (A p.1 p.2 - μA) * (B p.1 p.2 - μB) =
          A p.1 p.2 * B p.1 p.2 - μA * B p.1 p.2 - A p.1 p.2 * μB + μA * μB :=
      fun _ ↦ by ring
    have hterm :
        (∑ p : Fin n × Fin n, (A p.1 p.2 - μA) * (B p.1 p.2 - μB)) =
          (∑ p : Fin n × Fin n, A p.1 p.2 * B p.1 p.2) -
            μA * (∑ p : Fin n × Fin n, B p.1 p.2) -
            (∑ p : Fin n × Fin n, A p.1 p.2) * μB +
            (n : ℝ) ^ 2 * (μA * μB) := by
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      ring
    have hLHS :
        (∑ i : Fin n, ∑ j : Fin n,
          ((A - Matrix.of fun _ _ ↦ μA) ⊙ (B - Matrix.of fun _ _ ↦ μB)) i j) =
          ∑ p : Fin n × Fin n, (A p.1 p.2 - μA) * (B p.1 p.2 - μB) := by
      rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n ↦
        ((A - Matrix.of fun _ _ ↦ μA) ⊙ (B - Matrix.of fun _ _ ↦ μB)) p.1 p.2)]
      rfl
    have hRHS :
        (∑ i : Fin n, ∑ j : Fin n, (A ⊙ B) i j) =
          ∑ p : Fin n × Fin n, A p.1 p.2 * B p.1 p.2 := by
      rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ (A ⊙ B) p.1 p.2)]
      rfl
    rw [distMatrixCov_def, distMatrixExp_def (A ⊙ B), distMatrixExp_def, hLHS, hRHS, hterm, hsumA,
      hsumB]
    field_simp
    ring

/-- Variance expansion $\mathrm{var}(A) = \mathbb{E}(A \odot A) - (\mathbb{E}(A))^2$. -/
theorem distMatrixVar_eq_exp_hadamard_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    distMatrixVar A = distMatrixExp (A ⊙ A) - (distMatrixExp A) ^ 2 := by
  rw [distMatrixVar_def, distMatrixCov_eq_exp_hadamard_sub, sq]

/-- Variance `distMatrixVar A` is always nonnegative. -/
theorem distMatrixVar_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ distMatrixVar A := by
  rw [distMatrixVar_def, distMatrixCov_def, distMatrixExp_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) (sq_nonneg _)
  simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.of_apply]
  exact mul_self_nonneg _

/-- For `1 ≤ n`, `distMatrixVar A` is strictly positive if and only if `A` has at least one entry
differing from its mean `distMatrixExp A`. -/
theorem distMatrixVar_pos_iff {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 < distMatrixVar A ↔ ∃ i j, A i j ≠ distMatrixExp A := by
  rw [lt_iff_le_and_ne, and_iff_right (distMatrixVar_nonneg A), ne_comm, distMatrixVar_def,
    distMatrixCov_def, distMatrixExp_def]
  have hn0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  have hdiv0 :
      ((∑ i : Fin n, ∑ j : Fin n,
          ((A - Matrix.of fun _ _ ↦ distMatrixExp A) ⊙
            (A - Matrix.of fun _ _ ↦ distMatrixExp A)) i j) / ((n : ℝ) ^ 2) = 0) ↔
        (∑ i : Fin n, ∑ j : Fin n,
          ((A - Matrix.of fun _ _ ↦ distMatrixExp A) ⊙
            (A - Matrix.of fun _ _ ↦ distMatrixExp A)) i j) = 0 :=
    div_eq_zero_iff.trans (or_iff_left hn0)
  refine not_iff_not.mp ?_
  rw [not_not, not_exists, hdiv0, Finset.sum_eq_zero_iff_of_nonneg]
  · refine forall_congr' fun i ↦ ?_
    rw [not_exists, Finset.sum_eq_zero_iff_of_nonneg]
    · simp only [Finset.mem_univ, forall_true_left, Matrix.hadamard_apply, Matrix.sub_apply,
        Matrix.of_apply, mul_self_eq_zero, sub_eq_zero, not_not]
    · intro j _
      simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.of_apply]
      exact mul_self_nonneg _
  · intro i _
    refine Finset.sum_nonneg fun j _ ↦ ?_
    simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.of_apply]
    exact mul_self_nonneg _

/-- Pearson correlation of distance matrices is symmetric:
$\rho(F_1, F_2, X) = \rho(F_2, F_1, X)$. -/
theorem distMatrixCorr_comm (F₁ F₂ : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    distMatrixCorr F₁ F₂ X = distMatrixCorr F₂ F₁ X := by
  rw [distMatrixCorr_def, distMatrixCorr_def, distMatrixCov_comm, mul_comm]

/-- Cauchy–Schwarz bound: whenever $\rho(F_1, F_2, X)$ is well-defined (`IsCorrDefined F₁ F₂ X`),
$|\rho(F_1, F_2, X)| \le 1$. -/
theorem abs_distMatrixCorr_le_one {F₁ F₂ : RowFunctional} {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (h : IsCorrDefined F₁ F₂ X) :
    |distMatrixCorr F₁ F₂ X| ≤ 1 := by
  rw [isCorrDefined_iff] at h
  rw [distMatrixCorr_def]
  let A := distanceMatrix F₁ X
  let B := distanceMatrix F₂ X
  let a : Fin n × Fin n → ℝ := fun p ↦ A p.1 p.2 - distMatrixExp A
  let b : Fin n × Fin n → ℝ := fun p ↦ B p.1 p.2 - distMatrixExp B
  have hcs : (∑ p : Fin n × Fin n, a p * b p) ^ 2 ≤
      (∑ p : Fin n × Fin n, a p ^ 2) * (∑ p : Fin n × Fin n, b p ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hcov : distMatrixCov A B = (∑ p : Fin n × Fin n, a p * b p) / ((n : ℝ) ^ 2) := by
    rw [distMatrixCov_def, distMatrixExp_def]
    congr 1
    rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n ↦
      ((A - Matrix.of fun _ _ ↦ distMatrixExp A) ⊙
        (B - Matrix.of fun _ _ ↦ distMatrixExp B)) p.1 p.2)]
    rfl
  have hvarA : distMatrixVar A = (∑ p : Fin n × Fin n, a p ^ 2) / ((n : ℝ) ^ 2) := by
    rw [distMatrixVar_def, distMatrixCov_def, distMatrixExp_def]
    congr 1
    rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n ↦
      ((A - Matrix.of fun _ _ ↦ distMatrixExp A) ⊙
        (A - Matrix.of fun _ _ ↦ distMatrixExp A)) p.1 p.2)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [a, Matrix.hadamard_apply, Matrix.sub_apply, Matrix.of_apply, sq]
  have hvarB : distMatrixVar B = (∑ p : Fin n × Fin n, b p ^ 2) / ((n : ℝ) ^ 2) := by
    rw [distMatrixVar_def, distMatrixCov_def, distMatrixExp_def]
    congr 1
    rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n ↦
      ((B - Matrix.of fun _ _ ↦ distMatrixExp B) ⊙
        (B - Matrix.of fun _ _ ↦ distMatrixExp B)) p.1 p.2)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [b, Matrix.hadamard_apply, Matrix.sub_apply, Matrix.of_apply, sq]
  have hcov_sq : (distMatrixCov A B) ^ 2 ≤ distMatrixVar A * distMatrixVar B := by
    rw [hcov, hvarA, hvarB, div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
  have hden_pos : 0 < Real.sqrt (distMatrixVar A * distMatrixVar B) :=
    Real.sqrt_pos.mpr (mul_pos h.1 h.2)
  change |distMatrixCov A B / Real.sqrt (distMatrixVar A * distMatrixVar B)| ≤ 1
  rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
  have hsq_den : (Real.sqrt (distMatrixVar A * distMatrixVar B)) ^ 2 =
      distMatrixVar A * distMatrixVar B :=
    Real.sq_sqrt (mul_nonneg h.1.le h.2.le)
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hcov_sq.trans hsq_den.ge) hden_pos.le)

/-- Adjoining any number of constant columns preserves the distance matrix correlation
$\rho(F_1, F_2, X)$ whenever $F_1, F_2$ are zero-drop-invariant row norms. -/
theorem distMatrixCorr_appendCols_constColMatrix (F₁ F₂ : RowFunctional) [IsRowNorm F₁]
    [IsZeroDropInvariant F₁] [IsRowNorm F₂] [IsZeroDropInvariant F₂] {n k m : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (d : Fin m → ℝ) :
    distMatrixCorr F₁ F₂ (appendCols X (constColMatrix d)) = distMatrixCorr F₁ F₂ X :=
  distMatrixCorr_congr_distanceMatrix
    (IsRowNorm.distanceMatrix_appendCols_constColMatrix F₁ X d)
    (IsRowNorm.distanceMatrix_appendCols_constColMatrix F₂ X d)

private lemma distMatrixExp_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    distMatrixExp (c • A) = c * distMatrixExp A := by
  rw [distMatrixExp_def, distMatrixExp_def]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

private lemma distMatrixCov_smul_right {n : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    distMatrixCov A (c • B) = c * distMatrixCov A B := by
  rw [distMatrixCov_eq_exp_hadamard_sub, distMatrixCov_eq_exp_hadamard_sub, distMatrixExp_smul]
  have hhad : A ⊙ (c • B) = c • (A ⊙ B) := by
    ext i j
    simp only [Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hhad, distMatrixExp_smul]
  ring

private lemma distMatrixVar_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    distMatrixVar (c • A) = c ^ 2 * distMatrixVar A := by
  rw [distMatrixVar_def, distMatrixCov_smul_right, distMatrixCov_comm, distMatrixCov_smul_right,
    distMatrixVar_def]
  ring

/-- If `distanceMatrix F₂ X = c • distanceMatrix F₁ X` for `0 < c` and
`0 < distMatrixVar (distanceMatrix F₁ X)`, then `IsCorrDefined F₁ F₂ X` holds and
$\rho(F_1, F_2, X) = 1$. -/
theorem distMatrixCorr_eq_one_of_smul {F₁ F₂ : RowFunctional} {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} {c : ℝ} (hc : 0 < c)
    (hsmul : distanceMatrix F₂ X = c • distanceMatrix F₁ X)
    (hvar : 0 < distMatrixVar (distanceMatrix F₁ X)) :
    IsCorrDefined F₁ F₂ X ∧ distMatrixCorr F₁ F₂ X = 1 := by
  have hvar2 : distMatrixVar (distanceMatrix F₂ X) =
      c ^ 2 * distMatrixVar (distanceMatrix F₁ X) := by
    rw [hsmul, distMatrixVar_smul]
  have hvar2_pos : 0 < distMatrixVar (distanceMatrix F₂ X) := by
    rw [hvar2]
    exact mul_pos (sq_pos_of_pos hc) hvar
  refine ⟨isCorrDefined_iff.mpr ⟨hvar, hvar2_pos⟩, ?_⟩
  rw [distMatrixCorr_def, hsmul, distMatrixCov_smul_right, distMatrixVar_smul, ← distMatrixVar_def]
  have hsq : distMatrixVar (distanceMatrix F₁ X) * (c ^ 2 * distMatrixVar (distanceMatrix F₁ X)) =
      (c * distMatrixVar (distanceMatrix F₁ X)) ^ 2 := by
    ring
  rw [hsq, Real.sqrt_sq (mul_nonneg hc.le hvar.le)]
  exact div_self (mul_pos hc hvar).ne'

/-! ### Appendix volume scaling and Gamma-integral formulas -/

/-- Scaling a subset `B ⊆ (Fin k → ℝ)` by `r ≥ 0` multiplies its Lebesgue volume by `r ^ k`. -/
theorem volume_smul_fin_eq {k : ℕ} {r : ℝ} (hr : 0 ≤ r) (B : Set (Fin k → ℝ)) :
    MeasureTheory.volume (r • B) = ENNReal.ofReal (r ^ k) * MeasureTheory.volume B := by
  rw [MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume hr B,
    Module.finrank_fin_fun]

/-- Radial probability density function $f(r) = k \lambda V_0 r^{k - 1} \exp(-\lambda V_0 r^k)$
appearing in the Appendix. -/
noncomputable def appendixPdf (k : ℕ) (lam V₀ r : ℝ) : ℝ :=
  (k : ℝ) * lam * V₀ * r ^ (k - 1) * Real.exp (-(lam * V₀ * r ^ k))

/-- Unfolding lemma for `appendixPdf`. -/
theorem appendixPdf_def (k : ℕ) (lam V₀ r : ℝ) :
    appendixPdf k lam V₀ r =
      (k : ℝ) * lam * V₀ * r ^ (k - 1) * Real.exp (-(lam * V₀ * r ^ k)) := by
  rfl

/-- Evaluation lemma for `appendixPdf`. -/
@[simp, grind =]
theorem appendixPdf_apply (k : ℕ) (lam V₀ r : ℝ) :
    appendixPdf k lam V₀ r =
      (k : ℝ) * lam * V₀ * r ^ (k - 1) * Real.exp (-(lam * V₀ * r ^ k)) := by
  rfl

/-- For `1 ≤ k`, the derivative of `t ↦ 1 - Real.exp (-(lam * V₀ * t ^ k))` at `r` is
`appendixPdf k lam V₀ r`. -/
theorem hasDerivAt_one_sub_exp_neg_mul_rpow {k : ℕ} (hk : 1 ≤ k) (lam V₀ r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(lam * V₀ * t ^ k)))
      (appendixPdf k lam V₀ r) r := by
  have _ := hk
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * r ^ (k - 1)) r :=
    hasDerivAt_pow k r
  have hmul : HasDerivAt (fun t : ℝ ↦ -(lam * V₀ * t ^ k))
      (-(lam * V₀ * ((k : ℝ) * r ^ (k - 1)))) r :=
    (hpow.const_mul (lam * V₀)).neg
  have hexp := (Real.hasDerivAt_exp (-(lam * V₀ * r ^ k))).comp r hmul
  have hsub := (hasDerivAt_const r (1 : ℝ)).sub hexp
  refine hsub.congr_deriv ?_
  rw [appendixPdf_apply]
  ring

/-- For `1 ≤ k`, the derivative of `t ↦ Real.exp (-(lam * V₀ * t ^ k))` at `r` is
`-appendixPdf k lam V₀ r`. -/
theorem hasDerivAt_exp_neg_mul_rpow {k : ℕ} (hk : 1 ≤ k) (lam V₀ r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(lam * V₀ * t ^ k)))
      (-appendixPdf k lam V₀ r) r := by
  have _ := hk
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * r ^ (k - 1)) r :=
    hasDerivAt_pow k r
  have hmul : HasDerivAt (fun t : ℝ ↦ -(lam * V₀ * t ^ k))
      (-(lam * V₀ * ((k : ℝ) * r ^ (k - 1)))) r :=
    (hpow.const_mul (lam * V₀)).neg
  have hexp := (Real.hasDerivAt_exp (-(lam * V₀ * r ^ k))).comp r hmul
  refine hexp.congr_deriv ?_
  rw [appendixPdf_apply]
  ring

/-- Expected radius formula from the Appendix: for `1 ≤ k`, `0 < lam`, and `0 < V₀`,
$\int_0^\infty r f(r)\,dr = \Gamma(1 + 1/k) / (\lambda V_0)^{1/k}$. -/
theorem integral_appendix_expected_radius {k : ℕ} (hk : 1 ≤ k) {lam V₀ : ℝ}
    (hlam : 0 < lam) (hV₀ : 0 < V₀) :
    ∫ r in Set.Ioi (0 : ℝ), r * appendixPdf k lam V₀ r =
      Real.Gamma (1 + 1 / (k : ℝ)) / (lam * V₀) ^ (1 / (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hb : 0 < lam * V₀ := mul_pos hlam hV₀
  have hcongr : Set.EqOn (fun r : ℝ ↦ r * appendixPdf k lam V₀ r)
      (fun r : ℝ ↦ ((k : ℝ) * lam * V₀) * (r ^ (k : ℝ) * Real.exp (-(lam * V₀) * r ^ (k : ℝ))))
      (Set.Ioi (0 : ℝ)) := by
    intro r _
    dsimp only
    rw [appendixPdf_apply, Real.rpow_natCast]
    have hpow : r * r ^ (k - 1) = r ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    calc
      r * ((k : ℝ) * lam * V₀ * r ^ (k - 1) * Real.exp (-(lam * V₀ * r ^ k))) =
          ((k : ℝ) * lam * V₀) * (r * r ^ (k - 1)) * Real.exp (-(lam * V₀) * r ^ k) := by
        ring_nf
      _ = ((k : ℝ) * lam * V₀) * (r ^ k * Real.exp (-(lam * V₀) * r ^ k)) := by
        rw [hpow]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow hk0 (by linarith : (-1 : ℝ) < (k : ℝ)) hb]
  have hexp_eq : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
    field_simp
  have hneg_eq : (-((k : ℝ) + 1) / (k : ℝ)) = -1 + (-(1 / (k : ℝ))) := by
    field_simp
    ring
  rw [hexp_eq, hneg_eq, Real.rpow_add hb, Real.rpow_neg_one, Real.rpow_neg hb.le]
  field_simp

/-- Normalization of the Appendix radial density: for `1 ≤ k`, `0 < lam`, and `0 < V₀`,
$\int_0^\infty f(r)\,dr = 1$. -/
theorem integral_appendix_pdf_eq_one {k : ℕ} (hk : 1 ≤ k) {lam V₀ : ℝ}
    (hlam : 0 < lam) (hV₀ : 0 < V₀) :
    ∫ r in Set.Ioi (0 : ℝ), appendixPdf k lam V₀ r = 1 := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hb : 0 < lam * V₀ := mul_pos hlam hV₀
  have hcongr : Set.EqOn (fun r : ℝ ↦ appendixPdf k lam V₀ r)
      (fun r : ℝ ↦ ((k : ℝ) * lam * V₀) *
        (r ^ ((k - 1 : ℕ) : ℝ) * Real.exp (-(lam * V₀) * r ^ (k : ℝ))))
      (Set.Ioi (0 : ℝ)) := by
    intro r _
    dsimp only
    rw [appendixPdf_apply, Real.rpow_natCast, Real.rpow_natCast]
    ring_nf
  have hq : (-1 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow hk0 hq hb]
  have hnum : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    exact_mod_cast this
  have hneg1 : -(k : ℝ) / (k : ℝ) = -1 := by
    rw [neg_div, div_self hk0.ne']
  rw [hnum, div_self hk0.ne', Real.Gamma_one, hneg1, Real.rpow_neg_one]
  field_simp

/-- Independence of the expected scaled volume from the base volume `V₀`:
$V_0 (\Gamma(1 + 1/k) / (\lambda V_0)^{1/k})^k = (\Gamma(1 + 1/k))^k / \lambda$. -/
theorem expected_scaled_volume_eq {k : ℕ} (hk : 1 ≤ k) {lam V₀ : ℝ}
    (hlam : 0 < lam) (hV₀ : 0 < V₀) :
    V₀ * (Real.Gamma (1 + 1 / (k : ℝ)) / (lam * V₀) ^ (1 / (k : ℝ))) ^ k =
      (Real.Gamma (1 + 1 / (k : ℝ))) ^ k / lam := by
  have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hb : 0 ≤ lam * V₀ := (mul_pos hlam hV₀).le
  rw [div_pow, ← Real.rpow_natCast ((lam * V₀) ^ (1 / (k : ℝ))) k, ← Real.rpow_mul hb,
    one_div_mul_cancel hk0, Real.rpow_one]
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hV₀0 : V₀ ≠ 0 := hV₀.ne'
  field_simp

end Papers.arxiv_2411_12082
