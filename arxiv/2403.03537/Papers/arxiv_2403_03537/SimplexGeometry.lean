module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Harsha, Jithin Ravi, Tobias Koch, "On
   the Second-Order Asymptotics of the Hoeffding Test and Other Divergence Tests",
   arXiv:2403.03537, https://arxiv.org/abs/2403.03537, DOI:
   https://doi.org/10.1109/tit.2025.3588194. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.InformationTheory.KullbackLeibler.Finite
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Positive Probability Simplex Geometry, Coordinate Charts, Fisher Metric, and KL Functionals

Carrier types, coordinate charts on the open and closed probability simplices, Fisher information
and multinomial covariance matrices, finite Kullback--Leibler divergence and variance, chi-square
divergence, and log-ratio coordinates on `Fin k`.

## Main declarations

* `Papers.«arxiv-2403.03537».PosPMF`, `PosPMF.mk`, `PosPMF.toPMF`, `PosPMF.real`,
  `PosPMF.mkOfReal`, `PosPMF.uniform`, `PosPMF.minProb`.
* `Papers.«arxiv-2403.03537».simplexChartDomain`, `pmfCoord`, `posPMFCoord`, `posPMFOfCoord`,
  `posPMFCoordEquiv`, `pmfOfClosedCoord`, `pmfClosedCoordEquiv`.
* `Papers.«arxiv-2403.03537».simplexFisherMatrix`, `simplexCovMatrix`,
  `simplexFisherMatrix_mul_simplexCovMatrix`, `posDef_simplexFisherMatrix`.
* `Papers.«arxiv-2403.03537».klSimplex`, `klVariance`, `chiSqSimplex`, `logRatioCoord`,
  `klLinearApprox`, `chiSqSimplex_eq_quadForm`, `klVariance_eq_quadForm`,
  `klLinearApprox_eq_inner`.

## Source correspondence

* `model.tex`: `\eqref{eq:domaindef}`, `\eqref{eq:covsigmain1}`, `\eqref{eq:chisddef}`.
* `intro.tex`: `\eqref{eq:kl}`, `\eqref{eq:divergence_var}`; `results.tex`: `\eqref{eq:cidef}`.
* `part1proof.tex`: `\eqref{eq:hfun1}`; `apdxA_divcon.tex`: `\eqref{eq:covsigma}`.
-/

@[expose] public section

noncomputable section

open Filter InformationTheory MeasureTheory Set Topology WithLp
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_03537

/-! ### 1. Positive probability distributions and the open coordinate simplex -/

/-- Strictly positive probability mass functions on `Fin k` (interior simplex $\mathcal{P}$). -/
def PosPMF (k : ℕ) : Type := { P : PMF (Fin k) // ∀ i : Fin k, P i ≠ 0 }
lemma PosPMF_def (k : ℕ) : PosPMF k = { P : PMF (Fin k) // ∀ i : Fin k, P i ≠ 0 } := rfl
variable {k : ℕ}

/-- Constructs `P : PosPMF k` from `P : PMF (Fin k)` and a proof that every atom is nonzero. -/
def PosPMF.mk (P : PMF (Fin k)) (h : ∀ i : Fin k, P i ≠ 0) : PosPMF k := ⟨P, h⟩

/-- Underlying `PMF (Fin k)` of `P : PosPMF k`. -/
def PosPMF.toPMF (P : PosPMF k) : PMF (Fin k) := P.1
lemma PosPMF.toPMF_def (P : PosPMF k) : P.toPMF = P.1 := rfl
@[simp, grind =] lemma PosPMF.toPMF_mk (P : PMF (Fin k)) (h : ∀ i : Fin k, P i ≠ 0) :
    (PosPMF.mk P h).toPMF = P := rfl
instance : CoeOut (PosPMF k) (PMF (Fin k)) := ⟨PosPMF.toPMF⟩
@[ext] lemma PosPMF.ext {P Q : PosPMF k} (h : ∀ i : Fin k, P.toPMF i = Q.toPMF i) : P = Q :=
  Subtype.ext (PMF.ext h)
lemma PosPMF.toPMF_injective : Function.Injective (PosPMF.toPMF (k := k)) := fun _ _ h ↦
  Subtype.ext h
@[simp, grind =] lemma PosPMF.toPMF_inj {P Q : PosPMF k} : P.toPMF = Q.toPMF ↔ P = Q :=
  PosPMF.toPMF_injective.eq_iff
lemma PosPMF.apply_ne_zero (P : PosPMF k) (i : Fin k) : P.toPMF i ≠ 0 := P.2 i

/-- Real-valued probability mass assigned to `i : Fin k` by `P : PosPMF k`. -/
def PosPMF.real (P : PosPMF k) (i : Fin k) : ℝ := (P.toPMF i).toReal
lemma PosPMF.real_def (P : PosPMF k) (i : Fin k) : P.real i = (P.toPMF i).toReal := rfl
theorem PosPMF.real_pos (P : PosPMF k) (i : Fin k) : 0 < P.real i :=
  ENNReal.toReal_pos (P.apply_ne_zero i) (P.toPMF.apply_ne_top i)
lemma PosPMF.real_ne_zero (P : PosPMF k) (i : Fin k) : P.real i ≠ 0 := (P.real_pos i).ne'
lemma PosPMF.real_nonneg (P : PosPMF k) (i : Fin k) : 0 ≤ P.real i := (P.real_pos i).le
@[simp, grind =] theorem PosPMF.sum_real_eq_one (P : PosPMF k) : ∑ i : Fin k, P.real i = 1 :=
  PMF.sum_toReal_eq_one P.toPMF

/-- For `2 ≤ k`, every real atom probability of `P : PosPMF k` is strictly less than `1`. -/
theorem PosPMF.real_lt_one (hk : 2 ≤ k) (P : PosPMF k) (i : Fin k) : P.real i < 1 := by
  let j : Fin k := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h; by_cases hi0 : i.val = 0 <;> simp [j, hi0] at hv
  linarith [P.sum_real_eq_one, P.real_pos j, show P.real i + P.real j ≤ ∑ m : Fin k, P.real m by
    rw [← Finset.sum_pair hij]; exact Finset.sum_le_univ_sum_of_nonneg fun m ↦ P.real_nonneg m]
lemma PosPMF.ext_real {P Q : PosPMF k} (h : ∀ i : Fin k, P.real i = Q.real i) : P = Q := by
  ext i; exact (ENNReal.toReal_eq_toReal_iff' (P.toPMF.apply_ne_top i)
    (Q.toPMF.apply_ne_top i)).mp (h i)

/-- Constructs a `PosPMF k` from a strictly positive real probability vector summing to `1`. -/
def PosPMF.mkOfReal (p : Fin k → ℝ) (hp_pos : ∀ i : Fin k, 0 < p i)
    (hp_sum : ∑ i : Fin k, p i = 1) : PosPMF k :=
  ⟨PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hp_pos i).le), hp_sum, ENNReal.ofReal_one]),
    fun i ↦ by rw [PMF.ofFintype_apply]; exact (ENNReal.ofReal_pos.mpr (hp_pos i)).ne'⟩
lemma PosPMF.mkOfReal_def (p : Fin k → ℝ) (hp_pos : ∀ i : Fin k, 0 < p i)
    (hp_sum : ∑ i : Fin k, p i = 1) :
    (PosPMF.mkOfReal p hp_pos hp_sum).toPMF = PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hp_pos i).le), hp_sum,
        ENNReal.ofReal_one]) := rfl
@[simp, grind =] lemma PosPMF.toPMF_mkOfReal_apply (p : Fin k → ℝ) (hp_pos : ∀ i : Fin k, 0 < p i)
    (hp_sum : ∑ i : Fin k, p i = 1) (i : Fin k) :
    (PosPMF.mkOfReal p hp_pos hp_sum).toPMF i = ENNReal.ofReal (p i) := by
  rw [PosPMF.mkOfReal_def, PMF.ofFintype_apply]
@[simp, grind =] lemma PosPMF.real_mkOfReal (p : Fin k → ℝ) (hp_pos : ∀ i : Fin k, 0 < p i)
    (hp_sum : ∑ i : Fin k, p i = 1) (i : Fin k) :
    (PosPMF.mkOfReal p hp_pos hp_sum).real i = p i := by
  rw [PosPMF.real_def, PosPMF.toPMF_mkOfReal_apply, ENNReal.toReal_ofReal (hp_pos i).le]

/-- Uniform strictly positive probability distribution on `Fin k` (`1 ≤ k`). -/
def PosPMF.uniform (hk : 1 ≤ k) : PosPMF k :=
  PosPMF.mkOfReal (fun _ ↦ 1 / (k : ℝ)) (fun _ ↦ div_pos one_pos (Nat.cast_pos.mpr (by omega)))
    (by simp [Finset.sum_const, Nat.cast_ne_zero.mpr (by omega : k ≠ 0)])
@[simp, grind =] lemma PosPMF.real_uniform (hk : 1 ≤ k) (i : Fin k) :
    (PosPMF.uniform hk).real i = 1 / (k : ℝ) := PosPMF.real_mkOfReal _ _ _ i

/-- Minimum atom probability $\psi = \min_{1 \le i \le k} P_i$ of `P : PosPMF k` (`1 ≤ k`). -/
def PosPMF.minProb (hk : 1 ≤ k) (P : PosPMF k) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) P.real
lemma PosPMF.minProb_def (hk : 1 ≤ k) (P : PosPMF k) :
    P.minProb hk = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) P.real := rfl
theorem PosPMF.minProb_pos (hk : 1 ≤ k) (P : PosPMF k) : 0 < P.minProb hk :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ P.real_pos i
theorem PosPMF.minProb_le_real (hk : 1 ≤ k) (P : PosPMF k) (i : Fin k) :
    P.minProb hk ≤ P.real i := Finset.inf'_le P.real (Finset.mem_univ i)
@[simp, grind =] lemma PosPMF.le_minProb_iff (hk : 1 ≤ k) (P : PosPMF k) {c : ℝ} :
    c ≤ P.minProb hk ↔ ∀ i : Fin k, c ≤ P.real i := by simp [PosPMF.minProb_def]

private lemma sum_fin_split (hk : 1 ≤ k) (f : Fin k → ℝ) :
    ∑ i : Fin k, f i = (∑ j : Fin (k - 1), f ⟨j.val, by omega⟩) + f ⟨k - 1, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr (show (k - 1) + 1 = k by omega)) f, Fin.sum_univ_castSucc]; congr 1
lemma continuous_sum_coord (d : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, x i) :=
  ({ toFun := fun x ↦ ∑ i : Fin d, x i, map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib],
     map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] } :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).continuous_of_finiteDimensional

/-- Open coordinate simplex
$\Xi = \{ x \in \mathbb{R}^{k-1} : (\forall i,\, x_i > 0) \land \sum_i x_i < 1 \}$. -/
def simplexChartDomain (k : ℕ) : Set (EuclideanSpace ℝ (Fin (k - 1))) :=
  { x | (∀ i : Fin (k - 1), 0 < x i) ∧ ∑ i : Fin (k - 1), x i < 1 }
lemma simplexChartDomain_def (k : ℕ) : simplexChartDomain k =
    { x : EuclideanSpace ℝ (Fin (k - 1)) | (∀ i, 0 < x i) ∧ ∑ i, x i < 1 } := rfl
@[simp, grind =] lemma mem_simplexChartDomain {x : EuclideanSpace ℝ (Fin (k - 1))} :
    x ∈ simplexChartDomain k ↔ (∀ i : Fin (k - 1), 0 < x i) ∧ ∑ i : Fin (k - 1), x i < 1 :=
  Iff.rfl

/-- `simplexChartDomain k` is open in `EuclideanSpace ℝ (Fin (k - 1))`. -/
theorem isOpen_simplexChartDomain (k : ℕ) : IsOpen (simplexChartDomain k) := by
  have h1 : IsOpen { x : EuclideanSpace ℝ (Fin (k - 1)) | ∀ i : Fin (k - 1), 0 < x i } := by
    rw [show { x : EuclideanSpace ℝ (Fin (k - 1)) | ∀ i, 0 < x i } =
      ⋂ i : Fin (k - 1), { x : EuclideanSpace ℝ (Fin (k - 1)) | 0 < x i } by ext x; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  exact h1.inter (isOpen_lt (continuous_sum_coord (k - 1)) continuous_const)

/-- `simplexChartDomain k` is convex over `ℝ`. -/
theorem convex_simplexChartDomain (k : ℕ) : Convex ℝ (simplexChartDomain k) := by
  intro x hx y hy a b ha hb hab; refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hy.1 i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx.1 i)) (mul_nonneg hb (hy.1 i).le)
  · rw [show (∑ i : Fin (k - 1), (a • x + b • y) i) =
      a * (∑ i : Fin (k - 1), x i) + b * (∑ i : Fin (k - 1), y i) by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hy.2
    · linarith [mul_lt_mul_of_pos_left hx.2 ha_pos, mul_le_mul_of_nonneg_left hy.2.le hb]

/-- `simplexChartDomain k` is bounded in `EuclideanSpace ℝ (Fin (k - 1))`. -/
theorem isBounded_simplexChartDomain (k : ℕ) : Bornology.IsBounded (simplexChartDomain k) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨(k : ℝ) + 1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ k := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin (k - 1), ‖x i‖ ^ 2 ≤ ∑ _i : Fin (k - 1), (1 : ℝ) ^ 2 := Finset.sum_le_sum
          fun i _ ↦ sq_le_sq' (by linarith [norm_nonneg (x i)]) (by
            have hle := Finset.single_le_sum (fun j _ ↦ (hx.1 j).le) (Finset.mem_univ i)
            rw [Real.norm_eq_abs, abs_of_pos (hx.1 i)]; linarith [hx.2])
      _ = ((k - 1 : ℕ) : ℝ) := by simp
      _ ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  nlinarith [norm_nonneg x, Nat.cast_nonneg (α := ℝ) k]

/-- Coordinate projection of `P : PMF (Fin k)` onto its first `k - 1` real probabilities. -/
def pmfCoord (P : PMF (Fin k)) : EuclideanSpace ℝ (Fin (k - 1)) :=
  (WithLp.equiv 2 (Fin (k - 1) → ℝ)).symm fun i ↦ (P ⟨i.val, by omega⟩).toReal
lemma pmfCoord_def (P : PMF (Fin k)) : pmfCoord P =
    (WithLp.equiv 2 (Fin (k - 1) → ℝ)).symm fun i ↦ (P ⟨i.val, by omega⟩).toReal := rfl
@[simp, grind =] lemma pmfCoord_apply (P : PMF (Fin k)) (i : Fin (k - 1)) :
    pmfCoord P i = (P ⟨i.val, by omega⟩).toReal := rfl

/-- Coordinate projection of `P : PosPMF k` onto its first `k - 1` real probabilities. -/
def posPMFCoord (P : PosPMF k) : EuclideanSpace ℝ (Fin (k - 1)) := pmfCoord P.toPMF
lemma posPMFCoord_def (P : PosPMF k) : posPMFCoord P = pmfCoord P.toPMF := rfl
@[simp, grind =] lemma posPMFCoord_apply (P : PosPMF k) (i : Fin (k - 1)) :
    posPMFCoord P i = P.real ⟨i.val, by omega⟩ := rfl
lemma sum_pmfCoord_add_last (hk : 1 ≤ k) (P : PMF (Fin k)) :
    (∑ i : Fin (k - 1), pmfCoord P i) + (P ⟨k - 1, by omega⟩).toReal = 1 := by
  have h := sum_fin_split hk (fun i ↦ (P i).toReal); rw [PMF.sum_toReal_eq_one P] at h; exact h.symm
lemma sum_posPMFCoord_add_last (hk : 1 ≤ k) (P : PosPMF k) :
    (∑ i : Fin (k - 1), posPMFCoord P i) + P.real ⟨k - 1, by omega⟩ = 1 :=
  sum_pmfCoord_add_last hk P.toPMF
lemma posPMF_last_sub_eq (hk : 1 ≤ k) (T P : PosPMF k) :
    T.real ⟨k - 1, by omega⟩ - P.real ⟨k - 1, by omega⟩ =
      -∑ j : Fin (k - 1), (posPMFCoord T j - posPMFCoord P j) := by
  have hT := sum_posPMFCoord_add_last hk T; have hP := sum_posPMFCoord_add_last hk P
  simp only [Finset.sum_sub_distrib]; linarith

/-- For `2 ≤ k`, `posPMFCoord P` lies in `simplexChartDomain k`. -/
theorem posPMFCoord_mem_simplexChartDomain (hk : 2 ≤ k) (P : PosPMF k) :
    posPMFCoord P ∈ simplexChartDomain k := by
  refine ⟨fun i ↦ P.real_pos ⟨i.val, by omega⟩, ?_⟩
  linarith [sum_posPMFCoord_add_last (Nat.le_of_succ_le hk) P, P.real_pos ⟨k - 1, by omega⟩]

/-- For `2 ≤ k`, `closure (simplexChartDomain k)` equals the closed coordinate simplex
$\overline{\Xi} = \{ x \in \mathbb{R}^{k-1} : (\forall i,\, 0 \le x_i) \land \sum_i x_i \le 1 \}$.
-/
theorem closure_simplexChartDomain_eq (hk : 2 ≤ k) :
    closure (simplexChartDomain k) =
      { x : EuclideanSpace ℝ (Fin (k - 1)) |
        (∀ i : Fin (k - 1), 0 ≤ x i) ∧ ∑ i : Fin (k - 1), x i ≤ 1 } := by
  have h1 : IsClosed { x : EuclideanSpace ℝ (Fin (k - 1)) | ∀ i : Fin (k - 1), 0 ≤ x i } := by
    rw [show { x : EuclideanSpace ℝ (Fin (k - 1)) | ∀ i, 0 ≤ x i } =
      ⋂ i : Fin (k - 1), { x : EuclideanSpace ℝ (Fin (k - 1)) | 0 ≤ x i } by ext x; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  refine Subset.antisymm (closure_minimal (fun _ hx ↦ ⟨fun i ↦ (hx.1 i).le, hx.2.le⟩)
    (h1.inter (isClosed_le (continuous_sum_coord (k - 1)) continuous_const))) ?_
  intro x hx; let x₀ := posPMFCoord (PosPMF.uniform (Nat.le_of_succ_le hk))
  have hx₀ := posPMFCoord_mem_simplexChartDomain hk (PosPMF.uniform (Nat.le_of_succ_le hk))
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) • x₀ + (1 - 1 / ((n : ℝ) + 2)) • x, fun n ↦ ?_, ?_⟩
  · have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h1t_pos : 0 < 1 - (1 : ℝ) / ((n : ℝ) + 2) :=
      sub_pos.mpr (by rw [div_lt_one (by positivity)]; linarith)
    refine ⟨fun i ↦ add_pos_of_pos_of_nonneg (mul_pos ht_pos (hx₀.1 i))
      (mul_nonneg h1t_pos.le (hx.1 i)), ?_⟩
    rw [show (∑ i : Fin (k - 1), ((1 / ((n : ℝ) + 2)) • x₀ + (1 - 1 / ((n : ℝ) + 2)) • x) i) =
      (1 / ((n : ℝ) + 2)) * (∑ i : Fin (k - 1), x₀ i) +
        (1 - 1 / ((n : ℝ) + 2)) * (∑ i : Fin (k - 1), x i) by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]]
    linarith [mul_lt_mul_of_pos_left hx₀.2 ht_pos, mul_le_mul_of_nonneg_left hx.2 h1t_pos.le]
  · have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa using (ht0.smul_const x₀).add (((tendsto_const_nhds (x := (1 : ℝ))).sub ht0).smul_const x)

/-- `closure (simplexChartDomain k)` is compact. -/
theorem isCompact_closure_simplexChartDomain (k : ℕ) :
    IsCompact (closure (simplexChartDomain k)) := (isBounded_simplexChartDomain k).isCompact_closure

/-- For `2 ≤ k`, `pmfCoord P` lies in `closure (simplexChartDomain k)`. -/
theorem pmfCoord_mem_closure_simplexChartDomain (hk : 2 ≤ k) (P : PMF (Fin k)) :
    pmfCoord P ∈ closure (simplexChartDomain k) := by
  rw [closure_simplexChartDomain_eq hk]; refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  linarith [sum_pmfCoord_add_last (Nat.le_of_succ_le hk) P,
    ENNReal.toReal_nonneg (a := P ⟨k - 1, by omega⟩)]

/-- For `1 ≤ k`, `pmfCoord` is injective on `PMF (Fin k)`. -/
theorem pmfCoord_injective (hk : 1 ≤ k) : Function.Injective (pmfCoord (k := k)) := by
  intro P Q hPQ; ext i
  refine (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top i) (Q.apply_ne_top i)).mp ?_
  by_cases hi : i.val < k - 1
  · exact congrFun (congrArg WithLp.ofLp hPQ) ⟨i.val, hi⟩
  · rw [show i = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ by ext; simp; omega]
    have hP := sum_pmfCoord_add_last hk P; have hQ := sum_pmfCoord_add_last hk Q
    rw [hPQ] at hP; linarith

/-- For `1 ≤ k`, `posPMFCoord` is injective on `PosPMF k`. -/
theorem posPMFCoord_injective (hk : 1 ≤ k) : Function.Injective (posPMFCoord (k := k)) :=
  (pmfCoord_injective hk).comp PosPMF.toPMF_injective

/-- Reconstructs `PosPMF k` (`1 ≤ k`) from `x ∈ simplexChartDomain k`. -/
def posPMFOfCoord (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin (k - 1)))
    (hx : x ∈ simplexChartDomain k) : PosPMF k :=
  PosPMF.mkOfReal
    (fun i : Fin k ↦ if h : i.val < k - 1 then x ⟨i.val, h⟩ else 1 - ∑ j : Fin (k - 1), x j)
    (fun i ↦ by split_ifs with h; exacts [hx.1 ⟨i.val, h⟩, sub_pos.mpr hx.2]) (by
      rw [sum_fin_split hk, Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦
        show (if h : (⟨j.val, by omega⟩ : Fin k).val < k - 1 then x ⟨j.val, h⟩
          else 1 - ∑ m : Fin (k - 1), x m) = x j by simp [j.isLt]]; simp)
lemma posPMFOfCoord_def (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin (k - 1)))
    (hx : x ∈ simplexChartDomain k) (i : Fin k) : (posPMFOfCoord hk x hx).real i =
      if h : i.val < k - 1 then x ⟨i.val, h⟩ else 1 - ∑ j : Fin (k - 1), x j :=
  PosPMF.real_mkOfReal _ _ _ i
@[simp, grind =] lemma posPMFOfCoord_real_of_lt (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin (k - 1)))
    (hx : x ∈ simplexChartDomain k) {i : Fin k} (hi : i.val < k - 1) :
    (posPMFOfCoord hk x hx).real i = x ⟨i.val, hi⟩ := by rw [posPMFOfCoord_def]; simp [hi]
@[simp, grind =] lemma posPMFOfCoord_real_last (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin (k - 1)))
    (hx : x ∈ simplexChartDomain k) :
    (posPMFOfCoord hk x hx).real ⟨k - 1, by omega⟩ = 1 - ∑ j : Fin (k - 1), x j := by
  rw [posPMFOfCoord_def]; simp
@[simp, grind =] theorem posPMFCoord_posPMFOfCoord (hk : 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin (k - 1))) (hx : x ∈ simplexChartDomain k) :
    posPMFCoord (posPMFOfCoord hk x hx) = x := by ext i; simp [posPMFCoord_apply, i.isLt]
@[simp, grind =] theorem posPMFOfCoord_posPMFCoord (hk : 2 ≤ k) (P : PosPMF k) :
    posPMFOfCoord (Nat.le_of_succ_le hk) (posPMFCoord P)
      (posPMFCoord_mem_simplexChartDomain hk P) = P :=
  posPMFCoord_injective (Nat.le_of_succ_le hk)
    (posPMFCoord_posPMFOfCoord (Nat.le_of_succ_le hk) _ _)

/-- Equivalence between `PosPMF k` and `simplexChartDomain k` for `2 ≤ k`. -/
def posPMFCoordEquiv (hk : 2 ≤ k) : PosPMF k ≃ simplexChartDomain k where
  toFun P := ⟨posPMFCoord P, posPMFCoord_mem_simplexChartDomain hk P⟩
  invFun x := posPMFOfCoord (Nat.le_of_succ_le hk) x.1 x.2
  left_inv P := posPMFOfCoord_posPMFCoord hk P
  right_inv x := Subtype.ext (posPMFCoord_posPMFOfCoord (Nat.le_of_succ_le hk) x.1 x.2)
@[simp, grind =] lemma posPMFCoordEquiv_apply (hk : 2 ≤ k) (P : PosPMF k) :
    (posPMFCoordEquiv hk P : EuclideanSpace ℝ (Fin (k - 1))) = posPMFCoord P := rfl
@[simp, grind =] lemma posPMFCoordEquiv_symm_apply (hk : 2 ≤ k) (x : simplexChartDomain k) :
    (posPMFCoordEquiv hk).symm x = posPMFOfCoord (Nat.le_of_succ_le hk) x.1 x.2 := rfl

/-- Reconstructs `PMF (Fin k)` (`1 ≤ k`) from a vector in the closed coordinate simplex. -/
def pmfOfClosedCoord (hk : 1 ≤ k)
    (x : { y : EuclideanSpace ℝ (Fin (k - 1)) | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 }) : PMF (Fin k) :=
  PMF.ofFintype (fun i : Fin k ↦ ENNReal.ofReal
      (if h : i.val < k - 1 then x.1 ⟨i.val, h⟩ else 1 - ∑ j : Fin (k - 1), x.1 j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
        split_ifs with h; exacts [x.2.1 ⟨i.val, h⟩, sub_nonneg.mpr x.2.2],
      sum_fin_split hk, Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦
        show (if h : (⟨j.val, by omega⟩ : Fin k).val < k - 1 then x.1 ⟨j.val, h⟩
          else 1 - ∑ m : Fin (k - 1), x.1 m) = x.1 j by simp [j.isLt]]; simp)
lemma pmfOfClosedCoord_def (hk : 1 ≤ k)
    (x : { y : EuclideanSpace ℝ (Fin (k - 1)) | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 }) (i : Fin k) :
    pmfOfClosedCoord hk x i = ENNReal.ofReal
      (if h : i.val < k - 1 then x.1 ⟨i.val, h⟩ else 1 - ∑ j : Fin (k - 1), x.1 j) := by
  rw [pmfOfClosedCoord, PMF.ofFintype_apply]
@[simp, grind =] lemma pmfOfClosedCoord_toReal (hk : 1 ≤ k)
    (x : { y : EuclideanSpace ℝ (Fin (k - 1)) | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 }) (i : Fin k) :
    (pmfOfClosedCoord hk x i).toReal =
      if h : i.val < k - 1 then x.1 ⟨i.val, h⟩ else 1 - ∑ j : Fin (k - 1), x.1 j := by
  rw [pmfOfClosedCoord_def, ENNReal.toReal_ofReal]
  split_ifs with h; exacts [x.2.1 ⟨i.val, h⟩, sub_nonneg.mpr x.2.2]
@[simp, grind =] theorem pmfCoord_pmfOfClosedCoord (hk : 1 ≤ k)
    (x : { y : EuclideanSpace ℝ (Fin (k - 1)) | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 }) :
    pmfCoord (pmfOfClosedCoord hk x) = x.1 := by ext i; simp [pmfCoord_apply, i.isLt]

/-- Equivalence between the closed coordinate simplex and `PMF (Fin k)` for `1 ≤ k`. -/
def pmfClosedCoordEquiv (hk : 1 ≤ k) :
    { y : EuclideanSpace ℝ (Fin (k - 1)) | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 } ≃ PMF (Fin k) where
  toFun := pmfOfClosedCoord hk
  invFun P := ⟨pmfCoord P, fun _ ↦ ENNReal.toReal_nonneg, by
    linarith [sum_pmfCoord_add_last hk P, ENNReal.toReal_nonneg (a := P ⟨k - 1, by omega⟩)]⟩
  left_inv x := Subtype.ext (pmfCoord_pmfOfClosedCoord hk x)
  right_inv P := pmfCoord_injective hk (pmfCoord_pmfOfClosedCoord hk _)
@[simp, grind =] lemma pmfClosedCoordEquiv_apply (hk : 1 ≤ k)
    (x : { y : EuclideanSpace ℝ (Fin (k - 1)) | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 }) :
    pmfClosedCoordEquiv hk x = pmfOfClosedCoord hk x := rfl
@[simp, grind =] lemma pmfClosedCoordEquiv_symm_coe (hk : 1 ≤ k) (P : PMF (Fin k)) :
    ((pmfClosedCoordEquiv hk).symm P : EuclideanSpace ℝ (Fin (k - 1))) = pmfCoord P := rfl
theorem pmfOfClosedCoord_bijective (hk : 1 ≤ k) :
    Function.Bijective (pmfOfClosedCoord hk) := (pmfClosedCoordEquiv hk).bijective
lemma exists_apply_eq_zero_iff_pmfCoord_notMem (hk : 1 ≤ k) (T : PMF (Fin k)) :
    (∃ i : Fin k, T i = 0) ↔ pmfCoord T ∉ simplexChartDomain k := by
  have hsum := sum_pmfCoord_add_last hk T; constructor
  · rintro ⟨i, hi⟩ hmem; by_cases hlt : i.val < k - 1
    · have hpos := hmem.1 ⟨i.val, hlt⟩; simp [pmfCoord_apply, hi] at hpos
    · rw [show i = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ by ext; simp; omega] at hi
      have hlast0 : (T ⟨k - 1, by omega⟩).toReal = 0 := by simp [hi]
      linarith [hmem.2]
  · intro hnot; rw [mem_simplexChartDomain, not_and_or] at hnot; push Not at hnot
    rcases hnot with ⟨j, hj⟩ | hsum_ge
    · exact ⟨⟨j.val, by omega⟩, (ENNReal.toReal_eq_zero_iff _).mp
        (le_antisymm hj ENNReal.toReal_nonneg) |>.resolve_right (T.apply_ne_top _)⟩
    · exact ⟨⟨k - 1, Nat.sub_lt hk zero_lt_one⟩, (ENNReal.toReal_eq_zero_iff _).mp
        (le_antisymm (by linarith) ENNReal.toReal_nonneg) |>.resolve_right (T.apply_ne_top _)⟩

/-! ### 2. Fisher metric matrix and multinomial covariance matrix -/

/-- Fisher information metric matrix $\bm{\Sigma}_R$ in simplex coordinates for `R : PosPMF k`. -/
def simplexFisherMatrix (hk : 2 ≤ k) (R : PosPMF k) :
    Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then 1 / R.real ⟨i.val, by omega⟩ else 0) + 1 / R.real ⟨k - 1, by omega⟩
lemma simplexFisherMatrix_def (hk : 2 ≤ k) (R : PosPMF k) :
    simplexFisherMatrix hk R = Matrix.of fun i j ↦
      (if i = j then 1 / R.real ⟨i.val, by omega⟩ else 0) + 1 / R.real ⟨k - 1, by omega⟩ := rfl
@[simp, grind =] lemma simplexFisherMatrix_apply (hk : 2 ≤ k) (R : PosPMF k)
    (i j : Fin (k - 1)) : simplexFisherMatrix hk R i j =
      (if i = j then 1 / R.real ⟨i.val, by omega⟩ else 0) + 1 / R.real ⟨k - 1, by omega⟩ := rfl

/-- Multinomial covariance matrix $\bm{\Sigma}_R^{-1}$ in simplex coordinates. -/
def simplexCovMatrix (hk : 2 ≤ k) (R : PosPMF k) :
    Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then R.real ⟨i.val, by omega⟩ * (1 - R.real ⟨i.val, by omega⟩)
    else -R.real ⟨i.val, by omega⟩ * R.real ⟨j.val, by omega⟩
lemma simplexCovMatrix_def (hk : 2 ≤ k) (R : PosPMF k) :
    simplexCovMatrix hk R = Matrix.of fun i j ↦
      if i = j then R.real ⟨i.val, by omega⟩ * (1 - R.real ⟨i.val, by omega⟩)
      else -R.real ⟨i.val, by omega⟩ * R.real ⟨j.val, by omega⟩ := rfl
@[simp, grind =] lemma simplexCovMatrix_apply (hk : 2 ≤ k) (R : PosPMF k) (i j : Fin (k - 1)) :
    simplexCovMatrix hk R i j =
      if i = j then R.real ⟨i.val, by omega⟩ * (1 - R.real ⟨i.val, by omega⟩)
      else -R.real ⟨i.val, by omega⟩ * R.real ⟨j.val, by omega⟩ := rfl
lemma simplexCovMatrix_apply_eq_sub (hk : 2 ≤ k) (R : PosPMF k) (i j : Fin (k - 1)) :
    simplexCovMatrix hk R i j = (if i = j then R.real ⟨j.val, by omega⟩ else 0) -
        R.real ⟨i.val, by omega⟩ * R.real ⟨j.val, by omega⟩ := by
  by_cases hij : i = j <;> simp [hij, mul_sub, mul_one]

/-- Symmetry (`IsHermitian`) of `simplexFisherMatrix hk R`. -/
theorem isHermitian_simplexFisherMatrix (hk : 2 ≤ k) (R : PosPMF k) :
    (simplexFisherMatrix hk R).IsHermitian := by
  ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Symmetry (`IsHermitian`) of `simplexCovMatrix hk R`. -/
theorem isHermitian_simplexCovMatrix (hk : 2 ≤ k) (R : PosPMF k) :
    (simplexCovMatrix hk R).IsHermitian := by
  ext i j; by_cases hij : i = j; · simp [hij]
  · simp [hij, Ne.symm hij, mul_comm]

/-- Exact right-inverse identity $\bm{\Sigma}_R \bm{\Sigma}_R^{-1} = I_{k-1}$. -/
@[simp, grind =] theorem simplexFisherMatrix_mul_simplexCovMatrix (hk : 2 ≤ k) (R : PosPMF k) :
    simplexFisherMatrix hk R * simplexCovMatrix hk R = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [simplexFisherMatrix_apply, simplexCovMatrix_apply_eq_sub, add_mul,
    Finset.sum_add_distrib]
  have hsum_R := sum_posPMFCoord_add_last (Nat.le_of_succ_le hk) R
  simp only [posPMFCoord_apply] at hsum_R
  have hRi := R.real_ne_zero ⟨i.val, by omega⟩; have hRk := R.real_ne_zero ⟨k - 1, by omega⟩
  have h1 : (∑ m : Fin (k - 1), (if i = m then 1 / R.real ⟨i.val, by omega⟩ else 0) *
      ((if m = j then R.real ⟨j.val, by omega⟩ else 0) -
        R.real ⟨m.val, by omega⟩ * R.real ⟨j.val, by omega⟩)) =
      (if i = j then (1 : ℝ) else 0) - R.real ⟨j.val, by omega⟩ := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp [field]
    · simp [hij, field]
  have h2 : (∑ m : Fin (k - 1), (1 / R.real ⟨k - 1, by omega⟩) *
      ((if m = j then R.real ⟨j.val, by omega⟩ else 0) -
        R.real ⟨m.val, by omega⟩ * R.real ⟨j.val, by omega⟩)) = R.real ⟨j.val, by omega⟩ := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul,
      show ∑ x : Fin (k - 1), R.real ⟨x.val, by omega⟩ = 1 - R.real ⟨k - 1, by omega⟩ by linarith]
    field_simp [hRk]; ring
  rw [h1, h2, sub_add_cancel]

/-- Exact left-inverse identity $\bm{\Sigma}_R^{-1} \bm{\Sigma}_R = I_{k-1}$. -/
@[simp, grind =] theorem simplexCovMatrix_mul_simplexFisherMatrix (hk : 2 ≤ k) (R : PosPMF k) :
    simplexCovMatrix hk R * simplexFisherMatrix hk R = 1 := by
  have h := congrArg Matrix.conjTranspose (simplexFisherMatrix_mul_simplexCovMatrix hk R)
  rwa [Matrix.conjTranspose_mul, (isHermitian_simplexCovMatrix hk R).eq,
    (isHermitian_simplexFisherMatrix hk R).eq, Matrix.conjTranspose_one] at h
@[simp, grind =] theorem inv_simplexFisherMatrix (hk : 2 ≤ k) (R : PosPMF k) :
    (simplexFisherMatrix hk R)⁻¹ = simplexCovMatrix hk R :=
  Matrix.inv_eq_right_inv (simplexFisherMatrix_mul_simplexCovMatrix hk R)
@[simp, grind =] theorem inv_simplexCovMatrix (hk : 2 ≤ k) (R : PosPMF k) :
    (simplexCovMatrix hk R)⁻¹ = simplexFisherMatrix hk R :=
  Matrix.inv_eq_right_inv (simplexCovMatrix_mul_simplexFisherMatrix hk R)

/-- Positive definiteness of `simplexFisherMatrix hk R`. -/
theorem posDef_simplexFisherMatrix (hk : 2 ≤ k) (R : PosPMF k) :
    (simplexFisherMatrix hk R).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_simplexFisherMatrix hk R)
    fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (simplexFisherMatrix hk R *ᵥ x) =
      (∑ i : Fin (k - 1), (x i) ^ 2 / R.real ⟨i.val, by omega⟩) +
        (∑ i : Fin (k - 1), x i) ^ 2 / R.real ⟨k - 1, by omega⟩ := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, simplexFisherMatrix_apply,
      Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]; ring
    · rw [sq, Finset.sum_mul, Finset.sum_div]; simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hpos₀ := div_pos (sq_pos_of_ne_zero hi₀) (R.real_pos ⟨i₀.val, by omega⟩)
  have hle_sum := Finset.single_le_sum
    (f := fun i : Fin (k - 1) ↦ (x i) ^ 2 / R.real ⟨i.val, by omega⟩)
    (fun i _ ↦ div_nonneg (sq_nonneg (x i)) (R.real_nonneg _)) (Finset.mem_univ i₀)
  linarith [div_nonneg (sq_nonneg (∑ i : Fin (k - 1), x i)) (R.real_nonneg ⟨k - 1, by omega⟩)]

/-- Positive definiteness of `simplexCovMatrix hk R`. -/
theorem posDef_simplexCovMatrix (hk : 2 ≤ k) (R : PosPMF k) :
    (simplexCovMatrix hk R).PosDef := by
  rw [← inv_simplexFisherMatrix hk R]; exact (posDef_simplexFisherMatrix hk R).inv

/-! ### 3. Finite KL divergence, KL variance, chi-square, and log-ratio coordinates -/

/-- Finite Kullback--Leibler divergence $D_{\mathrm{KL}}(P \Vert Q) =
\sum_{i=1}^k P_i \ln(P_i / Q_i)$ on `PosPMF k`. -/
def klSimplex (P Q : PosPMF k) : ℝ := ∑ i : Fin k, P.real i * Real.log (P.real i / Q.real i)
lemma klSimplex_def (P Q : PosPMF k) :
    klSimplex P Q = ∑ i : Fin k, P.real i * Real.log (P.real i / Q.real i) := rfl
@[simp, grind =] lemma klSimplex_self (P : PosPMF k) : klSimplex P P = 0 := by
  simp [klSimplex_def, div_self (P.real_ne_zero _)]

/-- Bridge to Mathlib/TauCeti `InformationTheory.klDiv` on measures of `PMF (Fin k)`. -/
theorem klDiv_toMeasure_eq_ofReal_klSimplex (P Q : PosPMF k) :
    klDiv P.toPMF.toMeasure Q.toPMF.toMeasure = ENNReal.ofReal (klSimplex P Q) := by
  have hQ : ∀ x : Fin k, Q.toPMF.toMeasure {x} ≠ 0 := fun x ↦ by
    simpa [PMF.toMeasure_apply_singleton] using Q.apply_ne_zero x
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ]
  simp_rw [show ∀ (R : PosPMF k) (x : Fin k), R.toPMF.toMeasure.real {x} = R.real x from
      fun R x ↦ by simp [Measure.real, PosPMF.real_def],
    show ∀ R : PosPMF k, R.toPMF.toMeasure.real Set.univ = 1 from fun _ ↦ by simp [Measure.real],
    klSimplex_def]; ring_nf
lemma klSimplex_nonneg (P Q : PosPMF k) : 0 ≤ klSimplex P Q := by
  have hsum : ∑ i : Fin k, P.real i * Real.log (Q.real i / P.real i) ≤
      ∑ i : Fin k, P.real i * (Q.real i / P.real i - 1) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (Q.real_pos i) (P.real_pos i))) (P.real_nonneg i)
  have hzero : ∑ i : Fin k, P.real i * (Q.real i / P.real i - 1) = 0 := by
    rw [Finset.sum_congr rfl fun i _ ↦ show P.real i * (Q.real i / P.real i - 1) =
        Q.real i - P.real i by have hPi := P.real_ne_zero i; field_simp,
      Finset.sum_sub_distrib, Q.sum_real_eq_one, P.sum_real_eq_one, sub_self]
  have hneg : ∑ i : Fin k, P.real i * Real.log (Q.real i / P.real i) = -klSimplex P Q := by
    rw [klSimplex_def, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inv_div (P.real i) (Q.real i), Real.log_inv]; ring
  linarith

/-- KL divergence variance $V_{\mathrm{KL}}(P \Vert Q) =
\sum_{i=1}^k P_i (\ln(P_i / Q_i) - D_{\mathrm{KL}}(P \Vert Q))^2$ (`\eqref{eq:divergence_var}`). -/
def klVariance (P Q : PosPMF k) : ℝ :=
  ∑ i : Fin k, P.real i * (Real.log (P.real i / Q.real i) - klSimplex P Q) ^ 2
lemma klVariance_def (P Q : PosPMF k) : klVariance P Q =
    ∑ i : Fin k, P.real i * (Real.log (P.real i / Q.real i) - klSimplex P Q) ^ 2 := rfl
lemma klVariance_nonneg (P Q : PosPMF k) : 0 ≤ klVariance P Q :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.real_nonneg i) (sq_nonneg _)
@[simp, grind =] lemma klVariance_self (P : PosPMF k) : klVariance P P = 0 := by
  simp [klVariance_def, klSimplex_self, div_self (P.real_ne_zero _)]

/-- Chi-square divergence $d_{\chi^2}(T, R) = \sum_{i=1}^k (T_i - R_i)^2 / R_i$ on `PosPMF k`. -/
def chiSqSimplex (T R : PosPMF k) : ℝ := ∑ i : Fin k, (T.real i - R.real i) ^ 2 / R.real i
lemma chiSqSimplex_def (T R : PosPMF k) :
    chiSqSimplex T R = ∑ i : Fin k, (T.real i - R.real i) ^ 2 / R.real i := rfl
lemma chiSqSimplex_nonneg (T R : PosPMF k) : 0 ≤ chiSqSimplex T R :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (R.real_nonneg i)
@[simp, grind =] lemma chiSqSimplex_self (R : PosPMF k) : chiSqSimplex R R = 0 := by
  simp [chiSqSimplex_def]

/-- Exact Fisher quadratic form identity `\eqref{eq:chisddef}`:
$d_{\chi^2}(T, R) = (\mathbf{T} - \mathbf{R})^{\mathsf{T}} \bm{\Sigma}_R
(\mathbf{T} - \mathbf{R})$. -/
theorem chiSqSimplex_eq_quadForm (hk : 2 ≤ k) (T R : PosPMF k) :
    chiSqSimplex T R =
      ⟪posPMFCoord T - posPMFCoord R,
        (simplexFisherMatrix hk R).toEuclideanLin (posPMFCoord T - posPMFCoord R)⟫ := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk; rw [chiSqSimplex_def, sum_fin_split hk1]
  have hquad : ⟪posPMFCoord T - posPMFCoord R,
        (simplexFisherMatrix hk R).toEuclideanLin (posPMFCoord T - posPMFCoord R)⟫ =
      (∑ i : Fin (k - 1), (posPMFCoord T i - posPMFCoord R i) ^ 2 / R.real ⟨i.val, by omega⟩) +
        (∑ i : Fin (k - 1), (posPMFCoord T i - posPMFCoord R i)) ^ 2 /
          R.real ⟨k - 1, by omega⟩ := by
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, simplexFisherMatrix_apply,
      add_mul, Finset.sum_add_distrib]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    · rw [sq, Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (∑ j : Fin (k - 1), 1 / R.real ⟨k - 1, by omega⟩ *
          (posPMFCoord T j - posPMFCoord R j)) * (posPMFCoord T i - posPMFCoord R i) = _
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad, posPMF_last_sub_eq hk1 T R, neg_sq]; rfl

/-- Log-ratio coordinate vector $\mathbf{c}(P, Q) \in \mathbb{R}^{k-1}$ (`\eqref{eq:cidef}`). -/
def logRatioCoord (hk : 2 ≤ k) (P Q : PosPMF k) : EuclideanSpace ℝ (Fin (k - 1)) :=
  (WithLp.equiv 2 (Fin (k - 1) → ℝ)).symm fun i ↦
    Real.log (P.real ⟨i.val, by omega⟩ / Q.real ⟨i.val, by omega⟩) -
      Real.log (P.real ⟨k - 1, by omega⟩ / Q.real ⟨k - 1, by omega⟩)
lemma logRatioCoord_def (hk : 2 ≤ k) (P Q : PosPMF k) :
    logRatioCoord hk P Q = (WithLp.equiv 2 (Fin (k - 1) → ℝ)).symm fun i ↦
      Real.log (P.real ⟨i.val, by omega⟩ / Q.real ⟨i.val, by omega⟩) -
        Real.log (P.real ⟨k - 1, by omega⟩ / Q.real ⟨k - 1, by omega⟩) := rfl
@[simp, grind =] lemma logRatioCoord_apply (hk : 2 ≤ k) (P Q : PosPMF k) (i : Fin (k - 1)) :
    logRatioCoord hk P Q i = Real.log (P.real ⟨i.val, by omega⟩ / Q.real ⟨i.val, by omega⟩) -
      Real.log (P.real ⟨k - 1, by omega⟩ / Q.real ⟨k - 1, by omega⟩) := rfl
@[simp, grind =] lemma logRatioCoord_self (hk : 2 ≤ k) (P : PosPMF k) :
    logRatioCoord hk P P = 0 := by ext i; simp [div_self (P.real_ne_zero _)]

/-- Vanishing characterization of the log-ratio vector: `logRatioCoord hk P Q = 0 ↔ P = Q`. -/
@[simp, grind =] theorem logRatioCoord_eq_zero_iff (hk : 2 ≤ k) (P Q : PosPMF k) :
    logRatioCoord hk P Q = 0 ↔ P = Q := by
  constructor
  · intro hc; let α := P.real ⟨k - 1, by omega⟩ / Q.real ⟨k - 1, by omega⟩
    have hα_pos : 0 < α := div_pos (P.real_pos _) (Q.real_pos _)
    have hratio : ∀ i : Fin k, P.real i = α * Q.real i := fun i ↦ by
      by_cases hi : i.val < k - 1
      · have hci := congrFun (congrArg WithLp.ofLp hc) ⟨i.val, hi⟩
        simp only [PiLp.zero_apply] at hci
        change Real.log (P.real ⟨i.val, by omega⟩ / Q.real ⟨i.val, by omega⟩) - Real.log α = 0
          at hci
        have hdiv : P.real i / Q.real i = α := Real.log_injOn_pos
          (div_pos (P.real_pos i) (Q.real_pos i)) hα_pos (by simpa using sub_eq_zero.mp hci)
        rw [← hdiv, div_mul_cancel₀ _ (Q.real_ne_zero i)]
      · rw [show i = ⟨k - 1, by omega⟩ by ext; simp; omega]
        exact (div_mul_cancel₀ (P.real ⟨k - 1, by omega⟩) (Q.real_ne_zero _)).symm
    have hα1 : α = 1 := by
      have h1 : ∑ i : Fin k, P.real i = ∑ i : Fin k, α * Q.real i :=
        Finset.sum_congr rfl fun i _ ↦ hratio i
      rw [P.sum_real_eq_one, ← Finset.mul_sum, Q.sum_real_eq_one, mul_one] at h1; exact h1.symm
    exact PosPMF.ext_real fun i ↦ by rw [hratio i, hα1, one_mul]
  · rintro rfl; exact logRatioCoord_self hk P

/-- Exact covariance quadratic-form identity (`results.tex:81`):
$V_{\mathrm{KL}}(P \Vert Q) = \mathbf{c}^{\mathsf{T}} \bm{\Sigma}_P^{-1} \mathbf{c}$. -/
theorem klVariance_eq_quadForm (hk : 2 ≤ k) (P Q : PosPMF k) :
    klVariance P Q =
      ⟪logRatioCoord hk P Q, (simplexCovMatrix hk P).toEuclideanLin (logRatioCoord hk P Q)⟫ := by
  let L : Fin k → ℝ := fun i ↦ Real.log (P.real i / Q.real i); let lk := L ⟨k - 1, by omega⟩
  have hmean : ∑ i : Fin k, P.real i * (L i - lk) = klSimplex P Q - lk := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_real_eq_one, one_mul]; rfl
  have hvar_shift : klVariance P Q =
      (∑ i : Fin k, P.real i * (L i - lk) ^ 2) - (∑ i : Fin k, P.real i * (L i - lk)) ^ 2 := by
    rw [klVariance_def, hmean, Finset.sum_congr rfl fun i _ ↦ show
      P.real i * (L i - klSimplex P Q) ^ 2 = P.real i * (L i - lk) ^ 2 -
        2 * (klSimplex P Q - lk) * (P.real i * (L i - lk)) + P.real i * (klSimplex P Q - lk) ^ 2
        by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hmean, P.sum_real_eq_one, one_mul]; ring
  rw [hvar_shift, sum_fin_split (Nat.le_of_succ_le hk), sum_fin_split (Nat.le_of_succ_le hk)]
  simp only [lk, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, logRatioCoord_apply]
  let c : Fin (k - 1) → ℝ := fun i ↦ L ⟨i.val, by omega⟩ - L ⟨k - 1, by omega⟩
  have hdiag : (∑ i : Fin (k - 1), c i * ∑ j : Fin (k - 1),
        (if i = j then P.real ⟨j.val, by omega⟩ else 0) * c j) =
      ∑ i : Fin (k - 1), P.real ⟨i.val, by omega⟩ * c i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  have hoff : (∑ i : Fin (k - 1), c i * ∑ j : Fin (k - 1),
        P.real ⟨i.val, by omega⟩ * P.real ⟨j.val, by omega⟩ * c j) =
      (∑ i : Fin (k - 1), P.real ⟨i.val, by omega⟩ * c i) ^ 2 := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs : (∑ i : Fin (k - 1), (∑ j : Fin (k - 1), simplexCovMatrix hk P i j * c j) * c i) =
      (∑ i : Fin (k - 1), c i * ∑ j : Fin (k - 1),
        (if i = j then P.real ⟨j.val, by omega⟩ else 0) * c j) -
      (∑ i : Fin (k - 1), c i * ∑ j : Fin (k - 1),
        P.real ⟨i.val, by omega⟩ * P.real ⟨j.val, by omega⟩ * c j) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm _ (c i), ← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [simplexCovMatrix_apply_eq_sub, sub_mul]
  change (∑ i : Fin (k - 1), P.real ⟨i.val, by omega⟩ * c i ^ 2) -
      (∑ i : Fin (k - 1), P.real ⟨i.val, by omega⟩ * c i) ^ 2 =
    ∑ i : Fin (k - 1), (∑ j : Fin (k - 1), simplexCovMatrix hk P i j * c j) * c i
  rw [hrhs, hdiag, hoff]

/-- Strict positivity of `klVariance P Q` characterizes distinctness `P ≠ Q` (`2 ≤ k`). -/
theorem klVariance_pos_iff (hk : 2 ≤ k) (P Q : PosPMF k) : 0 < klVariance P Q ↔ P ≠ Q := by
  rw [klVariance_eq_quadForm hk P Q]; have hpd := posDef_simplexCovMatrix hk P; constructor
  · rintro hpos rfl; simp at hpos
  · intro hne
    have hofLp_ne : (logRatioCoord hk P Q).ofLp ≠ 0 := fun h ↦
      hne ((logRatioCoord_eq_zero_iff hk P Q).mp (WithLp.ofLp_injective 2 h))
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct, star_trivial, mul_comm] using hpd.dotProduct_mulVec_pos hofLp_ne

/-- Softmax surjectivity: for `P : PosPMF k` (`2 ≤ k`) and `c`, there exists `Q` with
`logRatioCoord hk P Q = c`. -/
theorem exists_logRatioCoord_eq (hk : 2 ≤ k) (P : PosPMF k)
    (c : EuclideanSpace ℝ (Fin (k - 1))) : ∃ Q : PosPMF k, logRatioCoord hk P Q = c := by
  let w : Fin k → ℝ := fun i ↦
    if h : i.val < k - 1 then P.real i * Real.exp (-c ⟨i.val, h⟩) else P.real i
  have hw_pos : ∀ i : Fin k, 0 < w i := fun i ↦ by
    dsimp [w]; split_ifs with h; exacts [mul_pos (P.real_pos i) (Real.exp_pos _), P.real_pos i]
  let Z : ℝ := ∑ i : Fin k, w i
  have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ ↦ hw_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨PosPMF.mkOfReal (fun i ↦ w i / Z) (fun i ↦ div_pos (hw_pos i) hZ_pos)
    (by simp_rw [← Finset.sum_div]; exact div_self hZ_pos.ne'), ?_⟩
  ext i; simp only [logRatioCoord_apply, PosPMF.real_mkOfReal]
  have hw_i : w ⟨i.val, by omega⟩ = P.real ⟨i.val, by omega⟩ * Real.exp (-c i) := by
    dsimp [w]; simp [i.isLt]
  have hw_last : w ⟨k - 1, by omega⟩ = P.real ⟨k - 1, by omega⟩ := by dsimp [w]; simp
  rw [show P.real ⟨i.val, by omega⟩ / (w ⟨i.val, by omega⟩ / Z) = Z * Real.exp (c i) by
      rw [hw_i, Real.exp_neg]; field_simp [P.real_ne_zero _, (Real.exp_pos (c i)).ne'],
    show P.real ⟨k - 1, by omega⟩ / (w ⟨k - 1, by omega⟩ / Z) = Z by
      rw [hw_last]; field_simp [P.real_ne_zero _],
    Real.log_mul hZ_pos.ne' (Real.exp_pos (c i)).ne', Real.log_exp]; ring

/-- Linear Taylor term $\ell(\Gamma) = \sum_{i=1}^k (\Gamma_i - P_i) \ln(P_i / Q_i)$ of
$D_{\mathrm{KL}}(\cdot \Vert Q)$ around $P$ (`\eqref{eq:hfun1}`). -/
def klLinearApprox (P Q Γ : PosPMF k) : ℝ :=
  ∑ i : Fin k, (Γ.real i - P.real i) * Real.log (P.real i / Q.real i)
lemma klLinearApprox_def (P Q Γ : PosPMF k) : klLinearApprox P Q Γ =
    ∑ i : Fin k, (Γ.real i - P.real i) * Real.log (P.real i / Q.real i) := rfl
@[simp, grind =] lemma klLinearApprox_self (P Q : PosPMF k) : klLinearApprox P Q P = 0 := by
  simp [klLinearApprox_def]

/-- Exact inner-product identity `\eqref{eq:hfun1}`:
$\ell(\Gamma) = \langle \mathbf{c}(P, Q),\, \mathbf{\Gamma} - \mathbf{P} \rangle$. -/
theorem klLinearApprox_eq_inner (hk : 2 ≤ k) (P Q Γ : PosPMF k) :
    klLinearApprox P Q Γ = ⟪logRatioCoord hk P Q, posPMFCoord Γ - posPMFCoord P⟫ := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk; rw [klLinearApprox_def, sum_fin_split hk1]
  rw [posPMF_last_sub_eq hk1 Γ P, neg_mul, PiLp.inner_apply, show -((∑ i : Fin (k - 1),
    (posPMFCoord Γ i - posPMFCoord P i)) * Real.log (P.real ⟨k - 1, by omega⟩ /
      Q.real ⟨k - 1, by omega⟩)) = ∑ i : Fin (k - 1), -((posPMFCoord Γ i - posPMFCoord P i) *
      Real.log (P.real ⟨k - 1, by omega⟩ / Q.real ⟨k - 1, by omega⟩)) by
    rw [Finset.sum_mul, Finset.sum_neg_distrib], ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, posPMFCoord_apply,
    logRatioCoord_apply]; ring

end Papers.arxiv_2403_03537
