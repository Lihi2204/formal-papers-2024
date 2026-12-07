module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "On a planar random motion with asymptotically correlated components", arXiv:2408.01825,
   https://arxiv.org/abs/2408.01825. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Probability.Independence.InfinitePi

/-!
# Orthogonal Planar Random Motion with Direction-Dependent Switching

Model definitions and pathwise structure for Section 1 of Marchione and Orsingher,
*On a planar random motion with asymptotically correlated components* (`arXiv:2408.01825`):

* The four orthogonal directions `d_j = (cos(π j / 2), sin(π j / 2))` (`j = 0, 1, 2, 3`) and their
  `4`-periodic integer indexing;
* The symmetric `4 × 4` continuous-time Markov generator matrix `G` with Poisson rate `λ` and
  direction-dependent turn probability `p ∈ (0, 1)`;
* The time-dependent support square `S_{ct} = {(x, y) : |x + y| ≤ ct ∧ |x - y| ≤ ct}`, its open
  interior diamond `|x| + |y| < ct`, and its boundary `∂S_{ct}`;
* A concrete probability space `(MotionSampleSpace, motionMeasure lam p t)` carrying the
  homogeneous Poisson switch process `N(t)`, direction-dependent turn coins, continuous-time
  direction chain `D(s)`, planar position `(X(t), Y(t)) = c ∫_0^t d_{D(s)} ds`, vertical
  occupation time `T(t) = ∫_0^t 1_{D(s) ∈ {d_1, d_3}} ds`, and the exact pathwise decomposition
  `X(t) = U(t) + V(t)`, `Y(t) = U(t) - V(t)` into diagonal telegraph processes.

## Main declarations

* `Papers.arxiv_2408_01825.direction`, `Papers.arxiv_2408_01825.direction_eq_cos_sin`,
  `Papers.arxiv_2408_01825.directionInt`, `Papers.arxiv_2408_01825.directionInt_add_four_mul`:
  orthogonal unit directions `d_j` and periodic integer extension.
* `Papers.arxiv_2408_01825.directionGenerator`,
  `Papers.arxiv_2408_01825.directionGenerator_transpose`,
  `Papers.arxiv_2408_01825.directionGenerator_row_sum`,
  `Papers.arxiv_2408_01825.directionGenerator_offDiag_nonneg`:
  symmetric Q-matrix generator `G` of the direction process `D(t)`.
* `Papers.arxiv_2408_01825.supportSquare`, `Papers.arxiv_2408_01825.interiorDiamond`,
  `Papers.arxiv_2408_01825.boundarySquare`,
  `Papers.arxiv_2408_01825.mem_supportSquare_iff_abs_add_abs_le`,
  `Papers.arxiv_2408_01825.mem_interiorDiamond_iff`,
  `Papers.arxiv_2408_01825.mem_boundarySquare_iff`: support square `S_{ct}` and its interior
  and boundary characterizations.
* `Papers.arxiv_2408_01825.dirToSigns`, `Papers.arxiv_2408_01825.MotionSampleSpace`,
  `Papers.arxiv_2408_01825.motionMeasure`, `Papers.arxiv_2408_01825.directionAt`,
  `Papers.arxiv_2408_01825.telegraphU`, `Papers.arxiv_2408_01825.telegraphV`,
  `Papers.arxiv_2408_01825.posX`, `Papers.arxiv_2408_01825.posY`,
  `Papers.arxiv_2408_01825.verticalTime`: concrete probability space and processes.
* `Papers.arxiv_2408_01825.posX_eq_telegraphU_add_telegraphV`,
  `Papers.arxiv_2408_01825.posY_eq_telegraphU_sub_telegraphV`,
  `Papers.arxiv_2408_01825.pos_mem_supportSquare`,
  `Papers.arxiv_2408_01825.verticalTime_eq_half_add_telegraph`,
  `Papers.arxiv_2408_01825.verticalTime_mem_Icc`: pathwise decomposition and support bounds.

## Source correspondence

* `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`, Section 1):
  - Directions `d_j = (cos(π j / 2), sin(π j / 2))` and `d_j = d_{j + 4n}` (Section 1, p. 2):
    `direction`, `direction_eq_cos_sin`, `directionInt`, `directionInt_add_four_mul`.
  - Symmetric generator matrix `G` (Section 1, p. 2):
    `directionGenerator`, `directionGenerator_transpose`, `directionGenerator_row_sum`,
    `directionGenerator_offDiag_nonneg`.
  - Support square `S_{ct}` and boundary `∂S_{ct}` (Section 1, p. 3):
    `supportSquare`, `interiorDiamond`, `boundarySquare`,
    `mem_supportSquare_iff_abs_add_abs_le`, `mem_boundarySquare_iff`.
  - Decomposition `X(t) = U(t) + V(t)`, `Y(t) = U(t) - V(t)` (Eq. (1)) and
    vertical occupation time `T(t)` (Section 1, p. 4):
    `posX_eq_telegraphU_add_telegraphV`, `posY_eq_telegraphU_sub_telegraphV`,
    `verticalTime_eq_half_add_telegraph`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal unitInterval

namespace Papers.arxiv_2408_01825

/-! ### 1. Orthogonal directions and Markov generator matrix `G` -/

/-- The four orthogonal planar directions `d_0 = (1, 0)`, `d_1 = (0, 1)`, `d_2 = (-1, 0)`,
`d_3 = (0, -1)`. -/
def direction : Fin 4 → ℝ × ℝ
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (-1, 0)
  | ⟨3, _⟩ => (0, -1)

/-- Trigonometric formula `d_j = (cos(π j / 2), sin(π j / 2))` for `j ∈ Fin 4`. -/
theorem direction_eq_cos_sin (j : Fin 4) :
    direction j = (Real.cos (Real.pi * (j : ℝ) / 2), Real.sin (Real.pi * (j : ℝ) / 2)) := by
  fin_cases j
  · simp [direction]
  · simp [direction]
  · simp [direction]
  · simp only [direction, Nat.cast_ofNat]
    rw [show Real.pi * (3 : ℝ) / 2 = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi]
    simp

/-- `4`-periodic integer indexing of the orthogonal directions `d_n` (`n : ℤ`). -/
def directionInt (n : ℤ) : ℝ × ℝ :=
  direction ⟨(n % 4).toNat, by
    have h1 : 0 ≤ n % 4 := Int.emod_nonneg n (by norm_num)
    have h2 : n % 4 < 4 := Int.emod_lt_of_pos n (by norm_num)
    omega⟩

/-- Exact periodicity `d_{j + 4n} = d_j` for all integers `j, n : ℤ`. -/
theorem directionInt_add_four_mul (j n : ℤ) :
    directionInt (j + 4 * n) = directionInt j := by
  simp [directionInt, Int.add_mul_emod_self_left]

/-- Compatibility of `directionInt` with `direction` on `Fin 4`. -/
@[simp]
theorem directionInt_ofFin (j : Fin 4) : directionInt (j : ℤ) = direction j := by
  fin_cases j <;> simp [directionInt, direction]

/-- Symmetric `4 × 4` generator matrix `G` of the continuous-time direction process `D(t)` with
Poisson switching intensity `lam` and direction-dependent turn probability `p`. -/
def directionGenerator (lam p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => -lam
    | 0, 1 | 1, 0 | 2, 3 | 3, 2 => lam * p
    | 0, 3 | 3, 0 | 1, 2 | 2, 1 => lam * (1 - p)
    | _, _ => 0

/-- Definitional unfolding of `directionGenerator`. -/
theorem directionGenerator_def (lam p : ℝ) :
    directionGenerator lam p =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => -lam
        | 0, 1 | 1, 0 | 2, 3 | 3, 2 => lam * p
        | 0, 3 | 3, 0 | 1, 2 | 2, 1 => lam * (1 - p)
        | _, _ => 0 := by rfl

/-- The generator matrix `G` is symmetric (`Gᵀ = G`). -/
theorem directionGenerator_transpose (lam p : ℝ) :
    (directionGenerator lam p)ᵀ = directionGenerator lam p := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Each row of the generator matrix `G` sums to zero (`G 1 = 0`). -/
theorem directionGenerator_row_sum (lam p : ℝ) (i : Fin 4) :
    ∑ j : Fin 4, directionGenerator lam p i j = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_four, directionGenerator] <;> ring

/-- Off-diagonal entries of `G` are nonnegative whenever `0 ≤ lam` and `0 ≤ p ≤ 1`. -/
theorem directionGenerator_offDiag_nonneg {lam p : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {i j : Fin 4} (hij : i ≠ j) :
    0 ≤ directionGenerator lam p i j := by
  have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  fin_cases i <;> fin_cases j <;>
    simp only [ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, not_true_eq_false,
      directionGenerator, Matrix.of_apply] at hij ⊢ <;>
    first | done | exact mul_nonneg hlam hp0 | exact mul_nonneg hlam h1mp | exact le_rfl

/-! ### 2. Support square `S_{ct}`, interior diamond, and boundary `∂S_{ct}` -/

/-- The support square `S_r = {(x, y) ∈ ℝ² : |x + y| ≤ r ∧ |x - y| ≤ r}` (with `r = c t`). -/
def supportSquare (r : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | |q.1 + q.2| ≤ r ∧ |q.1 - q.2| ≤ r}

theorem supportSquare_def (r : ℝ) :
    supportSquare r = {q : ℝ × ℝ | |q.1 + q.2| ≤ r ∧ |q.1 - q.2| ≤ r} := by rfl

/-- The open interior diamond `{(x, y) ∈ ℝ² : |x| + |y| < r}` of `S_r`. -/
def interiorDiamond (r : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | |q.1| + |q.2| < r}

theorem interiorDiamond_def (r : ℝ) :
    interiorDiamond r = {q : ℝ × ℝ | |q.1| + |q.2| < r} := by rfl

/-- The boundary `∂S_r = frontier (supportSquare r)` of the support square. -/
def boundarySquare (r : ℝ) : Set (ℝ × ℝ) :=
  frontier (supportSquare r)

theorem boundarySquare_def (r : ℝ) :
    boundarySquare r = frontier (supportSquare r) := by rfl

/-- Equivalence `|x + y| ≤ r ∧ |x - y| ≤ r ↔ |x| + |y| ≤ r`. -/
theorem mem_supportSquare_iff_abs_add_abs_le {r : ℝ} {q : ℝ × ℝ} :
    q ∈ supportSquare r ↔ |q.1| + |q.2| ≤ r := by
  simp only [supportSquare, mem_ofPred_eq, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rcases le_total 0 q.1 with hx | hx <;> rcases le_total 0 q.2 with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]; linarith
    · rw [abs_of_nonneg hx, abs_of_nonpos hy]; linarith
    · rw [abs_of_nonpos hx, abs_of_nonneg hy]; linarith
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]; linarith
  · intro h
    have hx := abs_nonneg q.1
    have hy := abs_nonneg q.2
    have hx_le := abs_le.mp (show |q.1| ≤ |q.1| from le_rfl)
    have hy_le := abs_le.mp (show |q.2| ≤ |q.2| from le_rfl)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Strict interior characterization `|x| + |y| < r ↔ |x + y| < r ∧ |x - y| < r`. -/
theorem mem_interiorDiamond_iff {r : ℝ} {q : ℝ × ℝ} :
    q ∈ interiorDiamond r ↔ |q.1 + q.2| < r ∧ |q.1 - q.2| < r := by
  simp only [interiorDiamond, mem_ofPred_eq, abs_lt]
  constructor
  · intro h
    have hx := abs_nonneg q.1
    have hy := abs_nonneg q.2
    have hx_le := abs_le.mp (show |q.1| ≤ |q.1| from le_rfl)
    have hy_le := abs_le.mp (show |q.2| ≤ |q.2| from le_rfl)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rcases le_total 0 q.1 with hx | hx <;> rcases le_total 0 q.2 with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]; linarith
    · rw [abs_of_nonneg hx, abs_of_nonpos hy]; linarith
    · rw [abs_of_nonpos hx, abs_of_nonneg hy]; linarith
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]; linarith

/-- Boundary characterization for `0 < r`: `(x, y) ∈ ∂S_r ↔ |x| + |y| = r`. -/
theorem mem_boundarySquare_iff {r : ℝ} (hr : 0 < r) {q : ℝ × ℝ} :
    q ∈ boundarySquare r ↔ |q.1| + |q.2| = r := by
  have hS_eq : supportSquare r = {p : ℝ × ℝ | |p.1| + |p.2| ≤ r} :=
    Set.ext fun _ ↦ mem_supportSquare_iff_abs_add_abs_le
  have hclosed : IsClosed (supportSquare r) := by
    rw [hS_eq]
    exact isClosed_le ((continuous_abs.comp continuous_fst).add
      (continuous_abs.comp continuous_snd)) continuous_const
  have hint_open : IsOpen (interiorDiamond r) :=
    isOpen_lt ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd))
      continuous_const
  have hint_sub : interiorDiamond r ⊆ supportSquare r := fun p hp ↦
    mem_supportSquare_iff_abs_add_abs_le.mpr (le_of_lt hp)
  have hint_eq : interior (supportSquare r) = interiorDiamond r := by
    refine subset_antisymm ?_ (interior_maximal hint_sub hint_open)
    intro p hp
    rcases (mem_supportSquare_iff_abs_add_abs_le.mp (interior_subset hp)).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp) with ⟨ε, hε, hball⟩
      let δ : ℝ := min (ε / 2) (r / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hr)
      let p' : ℝ × ℝ := (p.1 + (if 0 ≤ p.1 then δ else -δ), p.2)
      have hp'_dist : dist p' p < ε := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simp [p', hε]⟩
        simp only [p', Real.dist_eq, add_sub_cancel_left]
        split_ifs <;> simp only [abs_neg, abs_of_pos hδ_pos] <;>
          linarith [min_le_left (ε / 2) (r / 2)]
      have hp'_mem := mem_supportSquare_iff_abs_add_abs_le.mp (hball hp'_dist)
      have h1_gt : |p.1| < |p'.1| := by
        dsimp only [p']
        split_ifs with h1
        · rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]; linarith
        · push Not at h1
          rw [abs_of_neg h1, abs_of_neg (by linarith)]; linarith
      linarith
  rw [boundarySquare, frontier, hclosed.closure_eq, hint_eq, Set.sdiff_eq, mem_inter_iff,
    mem_supportSquare_iff_abs_add_abs_le, interiorDiamond, mem_compl_iff, mem_ofPred_eq, not_lt]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-! ### 3. Diagonal sign isomorphism and concrete probability space -/

/-- Sign encoding `true ↦ 1`, `false ↦ -1`. -/
def signVal (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
theorem signVal_true : signVal true = 1 := by rfl

@[simp]
theorem signVal_false : signVal false = -1 := by rfl

@[simp]
theorem abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> simp [signVal]

/-- Bijection between the four orthogonal directions `Fin 4` and pairs of diagonal signs
`(σ_+, σ_-) ∈ Bool × Bool` corresponding to `(x + y, x - y)`. -/
def dirToSigns : Fin 4 ≃ Bool × Bool where
  toFun
    | ⟨0, _⟩ => (true, true)
    | ⟨1, _⟩ => (true, false)
    | ⟨2, _⟩ => (false, false)
    | ⟨3, _⟩ => (false, true)
  invFun
    | (true, true) => 0
    | (true, false) => 1
    | (false, false) => 2
    | (false, true) => 3
  left_inv j := by fin_cases j <;> rfl
  right_inv s := by rcases s with ⟨_ | _, _ | _⟩ <;> rfl

@[simp] theorem dirToSigns_zero : dirToSigns 0 = (true, true) := by rfl
@[simp] theorem dirToSigns_one : dirToSigns 1 = (true, false) := by rfl
@[simp] theorem dirToSigns_two : dirToSigns 2 = (false, false) := by rfl
@[simp] theorem dirToSigns_three : dirToSigns 3 = (false, true) := by rfl

@[simp] theorem dirToSigns_symm_tt : dirToSigns.symm (true, true) = 0 := by rfl
@[simp] theorem dirToSigns_symm_tf : dirToSigns.symm (true, false) = 1 := by rfl
@[simp] theorem dirToSigns_symm_ff : dirToSigns.symm (false, false) = 2 := by rfl
@[simp] theorem dirToSigns_symm_ft : dirToSigns.symm (false, true) = 3 := by rfl

/-- Sum of coordinates `(d_j)_1 + (d_j)_2` equals `signVal (dirToSigns j).1`. -/
theorem direction_fst_add_snd (j : Fin 4) :
    (direction j).1 + (direction j).2 = signVal (dirToSigns j).1 := by
  fin_cases j <;> simp [direction, dirToSigns, signVal]

/-- Difference of coordinates `(d_j)_1 - (d_j)_2` equals `signVal (dirToSigns j).2`. -/
theorem direction_fst_sub_snd (j : Fin 4) :
    (direction j).1 - (direction j).2 = signVal (dirToSigns j).2 := by
  fin_cases j <;> simp [direction, dirToSigns, signVal]

/-- Vertical direction indicator `j ∈ {1, 3}` in diagonal sign coordinates. -/
theorem vertical_indicator_eq (j : Fin 4) :
    (if j = 1 ∨ j = 3 then (1 : ℝ) else 0) =
      (1 - signVal (dirToSigns j).1 * signVal (dirToSigns j).2) / 2 := by
  fin_cases j <;> simp [dirToSigns, signVal]

/-- Concrete sample space `Fin 4 × ℕ × (ℕ → ℝ × Bool)` carrying the initial direction `D(0)`,
the total Poisson jump count `N(t)`, the arrival times `U_k ∈ (0, t)`, and the turn coins `B_k`. -/
abbrev MotionSampleSpace : Type :=
  Fin 4 × ℕ × (ℕ → ℝ × Bool)

/-- Uniform initial direction law on `Fin 4` (`ℙ(D(0) = j) = 1/4`). -/
def initDirMeasure : Measure (Fin 4) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional unfolding of `initDirMeasure`. -/
theorem initDirMeasure_def : initDirMeasure = (4 : ℝ≥0∞)⁻¹ • Measure.count := by rfl

instance : IsProbabilityMeasure initDirMeasure where
  measure_univ := by
    rw [initDirMeasure, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Bernoulli(`p`) coin law on `Bool` (`true` with probability `p`, `false` with `1 - p`). -/
def coinMeasure (p : ℝ) : Measure Bool :=
  bernoulliMeasure true false
    ⟨min (max p 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩

/-- Definitional unfolding of `coinMeasure`. -/
theorem coinMeasure_def (p : ℝ) :
    coinMeasure p =
      bernoulliMeasure true false
        ⟨min (max p 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ := by rfl

instance (p : ℝ) : IsProbabilityMeasure (coinMeasure p) := by
  unfold coinMeasure
  infer_instance

/-- Joint probability law `ℙ_{λ, p, t}` on `MotionSampleSpace` for Poisson rate `lam`,
turn probability `p`, and time horizon `t`. -/
def motionMeasure (lam p t : ℝ) : Measure MotionSampleSpace :=
  initDirMeasure.prod
    ((poissonMeasure (lam * t).toNNReal).prod
      (Measure.infinitePi fun _ : ℕ ↦
        (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p)))

theorem motionMeasure_def (lam p t : ℝ) :
    motionMeasure lam p t =
      initDirMeasure.prod
        ((poissonMeasure (lam * t).toNNReal).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p))) := by rfl

/-- `motionMeasure lam p t` is a probability measure whenever `0 < t`. -/
theorem isProbabilityMeasure_motionMeasure (lam p : ℝ) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (motionMeasure lam p t) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 t) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht
  unfold motionMeasure
  infer_instance

/-! ### 4. Continuous-time direction, planar position, vertical time, and diagonal decomposition -/

/-- Number of `+`-channel switches (`B_k = false`, rate `λ(1 - p)`) up to time `s`. -/
def plusCountAt (s : ℝ) (ω : MotionSampleSpace) : ℕ :=
  ((Finset.range ω.2.1).filter fun k ↦ !(ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s).card

theorem plusCountAt_def (s : ℝ) (ω : MotionSampleSpace) :
    plusCountAt s ω =
      ((Finset.range ω.2.1).filter fun k ↦ !(ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s).card := by rfl

/-- Number of `-`-channel switches (`B_k = true`, rate `λ p`) up to time `s`. -/
def minusCountAt (s : ℝ) (ω : MotionSampleSpace) : ℕ :=
  ((Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s).card

theorem minusCountAt_def (s : ℝ) (ω : MotionSampleSpace) :
    minusCountAt s ω =
      ((Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s).card := by rfl

/-- Diagonal `+`-velocity sign `σ_+(s) ∈ {-1, +1}` at time `s`. -/
def plusSign (s : ℝ) (ω : MotionSampleSpace) : ℝ :=
  signVal (dirToSigns ω.1).1 * (-1 : ℝ) ^ plusCountAt s ω

theorem plusSign_def (s : ℝ) (ω : MotionSampleSpace) :
    plusSign s ω = signVal (dirToSigns ω.1).1 * (-1 : ℝ) ^ plusCountAt s ω := by rfl

/-- Diagonal `-`-velocity sign `σ_-(s) ∈ {-1, +1}` at time `s`. -/
def minusSign (s : ℝ) (ω : MotionSampleSpace) : ℝ :=
  signVal (dirToSigns ω.1).2 * (-1 : ℝ) ^ minusCountAt s ω

theorem minusSign_def (s : ℝ) (ω : MotionSampleSpace) :
    minusSign s ω = signVal (dirToSigns ω.1).2 * (-1 : ℝ) ^ minusCountAt s ω := by rfl

/-- Boolean state of the `+`-channel at time `s`. -/
def plusBool (s : ℝ) (ω : MotionSampleSpace) : Bool :=
  xor (dirToSigns ω.1).1 (decide (Odd (plusCountAt s ω)))

/-- Definitional unfolding of `plusBool`. -/
theorem plusBool_def (s : ℝ) (ω : MotionSampleSpace) :
    plusBool s ω = xor (dirToSigns ω.1).1 (decide (Odd (plusCountAt s ω))) := by rfl

/-- Boolean state of the `-`-channel at time `s`. -/
def minusBool (s : ℝ) (ω : MotionSampleSpace) : Bool :=
  xor (dirToSigns ω.1).2 (decide (Odd (minusCountAt s ω)))

/-- Definitional unfolding of `minusBool`. -/
theorem minusBool_def (s : ℝ) (ω : MotionSampleSpace) :
    minusBool s ω = xor (dirToSigns ω.1).2 (decide (Odd (minusCountAt s ω))) := by rfl

private lemma signVal_xor_odd (b : Bool) (n : ℕ) :
    signVal (xor b (decide (Odd n))) = signVal b * (-1 : ℝ) ^ n := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, rfl⟩ := he
    cases b <;> simp [signVal, ← two_mul, pow_mul]
  · obtain ⟨k, rfl⟩ := ho
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    cases b <;> simp [signVal, hodd, pow_succ, pow_mul]

/-- Continuous-time direction process `D(s) ∈ Fin 4` at time `s`. -/
def directionAt (s : ℝ) (ω : MotionSampleSpace) : Fin 4 :=
  dirToSigns.symm (plusBool s ω, minusBool s ω)

theorem directionAt_def (s : ℝ) (ω : MotionSampleSpace) :
    directionAt s ω = dirToSigns.symm (plusBool s ω, minusBool s ω) := by rfl

@[simp]
theorem dirToSigns_directionAt (s : ℝ) (ω : MotionSampleSpace) :
    dirToSigns (directionAt s ω) = (plusBool s ω, minusBool s ω) := by
  exact dirToSigns.apply_symm_apply _

/-- When no direction switches occur (`N(t) = 0`), `D(s) = D(0)` for all `s`. -/
theorem directionAt_eq_of_no_switches {ω : MotionSampleSpace} (h0 : ω.2.1 = 0) (s : ℝ) :
    directionAt s ω = ω.1 := by
  simp [directionAt, plusBool, minusBool, plusCountAt, minusCountAt, h0]

/-- First coupled 1D telegraph process `U(t) = (c / 2) ∫_0^t σ_+(s) ds` (intensity `λ(1 - p)`,
speed `c / 2`). -/
def telegraphU (c t : ℝ) (ω : MotionSampleSpace) : ℝ :=
  (c / 2) * ∫ s in (0 : ℝ)..t, plusSign s ω

theorem telegraphU_def (c t : ℝ) (ω : MotionSampleSpace) :
    telegraphU c t ω = (c / 2) * ∫ s in (0 : ℝ)..t, plusSign s ω := by rfl

/-- Second coupled 1D telegraph process `V(t) = (c / 2) ∫_0^t σ_-(s) ds` (intensity `λ p`,
speed `c / 2`). -/
def telegraphV (c t : ℝ) (ω : MotionSampleSpace) : ℝ :=
  (c / 2) * ∫ s in (0 : ℝ)..t, minusSign s ω

theorem telegraphV_def (c t : ℝ) (ω : MotionSampleSpace) :
    telegraphV c t ω = (c / 2) * ∫ s in (0 : ℝ)..t, minusSign s ω := by rfl

/-- Horizontal coordinate `X(t) = c ∫_0^t (d_{D(s)})_1 ds` of the planar random motion. -/
def posX (c t : ℝ) (ω : MotionSampleSpace) : ℝ :=
  c * ∫ s in (0 : ℝ)..t, (direction (directionAt s ω)).1

theorem posX_def (c t : ℝ) (ω : MotionSampleSpace) :
    posX c t ω = c * ∫ s in (0 : ℝ)..t, (direction (directionAt s ω)).1 := by rfl

/-- Vertical coordinate `Y(t) = c ∫_0^t (d_{D(s)})_2 ds` of the planar random motion. -/
def posY (c t : ℝ) (ω : MotionSampleSpace) : ℝ :=
  c * ∫ s in (0 : ℝ)..t, (direction (directionAt s ω)).2

theorem posY_def (c t : ℝ) (ω : MotionSampleSpace) :
    posY c t ω = c * ∫ s in (0 : ℝ)..t, (direction (directionAt s ω)).2 := by rfl

/-- Time `T(t) = ∫_0^t 1_{D(s) ∈ {d_1, d_3}} ds` spent moving vertically during `[0, t]`. -/
def verticalTime (t : ℝ) (ω : MotionSampleSpace) : ℝ :=
  ∫ s in (0 : ℝ)..t, if directionAt s ω = 1 ∨ directionAt s ω = 3 then (1 : ℝ) else 0

theorem verticalTime_def (t : ℝ) (ω : MotionSampleSpace) :
    verticalTime t ω =
      ∫ s in (0 : ℝ)..t, if directionAt s ω = 1 ∨ directionAt s ω = 3 then (1 : ℝ) else 0 := by rfl

private lemma norm_plusSign (s : ℝ) (ω : MotionSampleSpace) : ‖plusSign s ω‖ = 1 := by
  simp [plusSign]

private lemma norm_minusSign (s : ℝ) (ω : MotionSampleSpace) : ‖minusSign s ω‖ = 1 := by
  simp [minusSign]

private lemma measurable_plusSign (ω : MotionSampleSpace) :
    Measurable fun s : ℝ ↦ plusSign s ω := by
  unfold plusSign plusCountAt
  have hcard : Measurable fun s : ℝ ↦
      ((Finset.range ω.2.1).filter fun k ↦ !(ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s).card := by
    have heq : (fun s : ℝ ↦
        ((Finset.range ω.2.1).filter fun k ↦ !(ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s).card) =
        fun s : ℝ ↦ ∑ k ∈ Finset.range ω.2.1,
          if !(ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s then 1 else 0 := by
      ext s; rw [Finset.card_filter]
    rw [heq]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    by_cases hb : !(ω.2.2 k).2
    · simp only [hb, true_and]
      exact Measurable.ite measurableSet_Ici measurable_const measurable_const
    · simp [hb]
  exact measurable_const.mul ((Measurable.of_discrete (f := fun n : ℕ ↦ (-1 : ℝ) ^ n)).comp hcard)

private lemma measurable_minusSign (ω : MotionSampleSpace) :
    Measurable fun s : ℝ ↦ minusSign s ω := by
  unfold minusSign minusCountAt
  have hcard : Measurable fun s : ℝ ↦
      ((Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s).card := by
    have heq : (fun s : ℝ ↦
        ((Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s).card) =
        fun s : ℝ ↦ ∑ k ∈ Finset.range ω.2.1,
          if (ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s then 1 else 0 := by
      ext s; rw [Finset.card_filter]
    rw [heq]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    by_cases hb : (ω.2.2 k).2
    · simp only [hb, true_and]
      exact Measurable.ite measurableSet_Ici measurable_const measurable_const
    · simp [hb]
  exact measurable_const.mul ((Measurable.of_discrete (f := fun n : ℕ ↦ (-1 : ℝ) ^ n)).comp hcard)

private lemma intervalIntegrable_plusSign (t : ℝ) (ω : MotionSampleSpace) :
    IntervalIntegrable (fun s ↦ plusSign s ω) volume 0 t :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (measurable_plusSign ω).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ (norm_plusSign s ω).le)

private lemma intervalIntegrable_minusSign (t : ℝ) (ω : MotionSampleSpace) :
    IntervalIntegrable (fun s ↦ minusSign s ω) volume 0 t :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (measurable_minusSign ω).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ (norm_minusSign s ω).le)

private lemma direction_fst_eq_half_signs (s : ℝ) (ω : MotionSampleSpace) :
    (direction (directionAt s ω)).1 = (plusSign s ω + minusSign s ω) / 2 := by
  have h1 := direction_fst_add_snd (directionAt s ω)
  have h2 := direction_fst_sub_snd (directionAt s ω)
  rw [dirToSigns_directionAt] at h1 h2
  dsimp only at h1 h2
  rw [plusBool, signVal_xor_odd, ← plusSign] at h1
  rw [minusBool, signVal_xor_odd, ← minusSign] at h2
  linarith

private lemma direction_snd_eq_half_signs (s : ℝ) (ω : MotionSampleSpace) :
    (direction (directionAt s ω)).2 = (plusSign s ω - minusSign s ω) / 2 := by
  have h1 := direction_fst_add_snd (directionAt s ω)
  have h2 := direction_fst_sub_snd (directionAt s ω)
  rw [dirToSigns_directionAt] at h1 h2
  dsimp only at h1 h2
  rw [plusBool, signVal_xor_odd, ← plusSign] at h1
  rw [minusBool, signVal_xor_odd, ← minusSign] at h2
  linarith

/-- **Pathwise decomposition (`X(t) = U(t) + V(t)`)**: on `MotionSampleSpace`, the horizontal
displacement decomposes identically as the sum of the two diagonal telegraph processes. -/
theorem posX_eq_telegraphU_add_telegraphV (c t : ℝ) (ω : MotionSampleSpace) :
    posX c t ω = telegraphU c t ω + telegraphV c t ω := by
  unfold posX telegraphU telegraphV
  have hcongr : ∫ s in (0 : ℝ)..t, (direction (directionAt s ω)).1 =
      ∫ s in (0 : ℝ)..t, (plusSign s ω + minusSign s ω) / 2 :=
    intervalIntegral.integral_congr fun s _ ↦ direction_fst_eq_half_signs s ω
  rw [hcongr, intervalIntegral.integral_div,
    intervalIntegral.integral_add (intervalIntegrable_plusSign t ω)
      (intervalIntegrable_minusSign t ω)]
  ring

/-- **Pathwise decomposition (`Y(t) = U(t) - V(t)`)**: on `MotionSampleSpace`, the vertical
displacement decomposes identically as the difference of the two diagonal telegraph processes. -/
theorem posY_eq_telegraphU_sub_telegraphV (c t : ℝ) (ω : MotionSampleSpace) :
    posY c t ω = telegraphU c t ω - telegraphV c t ω := by
  unfold posY telegraphU telegraphV
  have hcongr : ∫ s in (0 : ℝ)..t, (direction (directionAt s ω)).2 =
      ∫ s in (0 : ℝ)..t, (plusSign s ω - minusSign s ω) / 2 :=
    intervalIntegral.integral_congr fun s _ ↦ direction_snd_eq_half_signs s ω
  rw [hcongr, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (intervalIntegrable_plusSign t ω)
      (intervalIntegrable_minusSign t ω)]
  ring

/-- Support containment `(X(t), Y(t)) ∈ S_{ct}` for all `0 ≤ c` and `0 ≤ t`. -/
theorem pos_mem_supportSquare {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (ω : MotionSampleSpace) :
    (posX c t ω, posY c t ω) ∈ supportSquare (c * t) := by
  have hU : |telegraphU c t ω| ≤ c * t / 2 := by
    rw [telegraphU, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2)]
    have hint : |∫ s in (0 : ℝ)..t, plusSign s ω| ≤ t := by
      calc |∫ s in (0 : ℝ)..t, plusSign s ω|
          ≤ ∫ s in (0 : ℝ)..t, ‖plusSign s ω‖ :=
            intervalIntegral.abs_integral_le_integral_abs ht
        _ = t := by
          simp only [norm_plusSign, intervalIntegral.integral_const, smul_eq_mul, mul_one,
            sub_zero]
    nlinarith
  have hV : |telegraphV c t ω| ≤ c * t / 2 := by
    rw [telegraphV, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2)]
    have hint : |∫ s in (0 : ℝ)..t, minusSign s ω| ≤ t := by
      calc |∫ s in (0 : ℝ)..t, minusSign s ω|
          ≤ ∫ s in (0 : ℝ)..t, ‖minusSign s ω‖ :=
            intervalIntegral.abs_integral_le_integral_abs ht
        _ = t := by
          simp only [norm_minusSign, intervalIntegral.integral_const, smul_eq_mul, mul_one,
            sub_zero]
    nlinarith
  rw [supportSquare, mem_ofPred_eq, posX_eq_telegraphU_add_telegraphV,
    posY_eq_telegraphU_sub_telegraphV]
  refine ⟨?_, ?_⟩
  · rw [show telegraphU c t ω + telegraphV c t ω + (telegraphU c t ω - telegraphV c t ω) =
      2 * telegraphU c t ω by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [show telegraphU c t ω + telegraphV c t ω - (telegraphU c t ω - telegraphV c t ω) =
      2 * telegraphV c t ω by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- Pathwise representation of the vertical occupation time `T(t)` in terms of the symmetric
`±1`-valued telegraph velocity `-(σ_+(s) σ_-(s))`: `T(t) = (t + ∫_0^t -(σ_+(s) σ_-(s)) ds) / 2`. -/
theorem verticalTime_eq_half_add_telegraph (t : ℝ) (ω : MotionSampleSpace) :
    verticalTime t ω =
      (t + ∫ s in (0 : ℝ)..t, (-(plusSign s ω * minusSign s ω))) / 2 := by
  unfold verticalTime
  have hcongr :
      (∫ s in (0 : ℝ)..t, if directionAt s ω = 1 ∨ directionAt s ω = 3 then (1 : ℝ) else 0) =
        ∫ s in (0 : ℝ)..t, (1 + -(plusSign s ω * minusSign s ω)) / 2 := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [vertical_indicator_eq, dirToSigns_directionAt]
    dsimp only
    rw [plusBool, minusBool, signVal_xor_odd, signVal_xor_odd, ← plusSign, ← minusSign]
    ring
  have hint_prod : IntervalIntegrable (fun s ↦ -(plusSign s ω * minusSign s ω)) volume 0 t :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      ((measurable_plusSign ω).mul (measurable_minusSign ω)).neg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ by
        simp only [norm_neg, norm_mul, norm_plusSign, norm_minusSign, mul_one, le_refl])
  rw [hcongr, intervalIntegral.integral_div,
    intervalIntegral.integral_add (intervalIntegrable_const (c := (1 : ℝ))) hint_prod]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

/-- Support containment `T(t) ∈ [0, t]` for all `0 ≤ t`. -/
theorem verticalTime_mem_Icc {t : ℝ} (ht : 0 ≤ t) (ω : MotionSampleSpace) :
    verticalTime t ω ∈ Icc 0 t := by
  rw [verticalTime_eq_half_add_telegraph]
  have hint : |∫ s in (0 : ℝ)..t, (-(plusSign s ω * minusSign s ω))| ≤ t := by
    calc |∫ s in (0 : ℝ)..t, (-(plusSign s ω * minusSign s ω))|
        ≤ ∫ s in (0 : ℝ)..t, ‖-(plusSign s ω * minusSign s ω)‖ :=
          intervalIntegral.abs_integral_le_integral_abs ht
      _ = t := by
        simp only [norm_neg, norm_mul, norm_plusSign, norm_minusSign, mul_one,
          intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  rcases abs_le.mp hint with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

/-- When `N(t) = 0`, the particle moves along its initial direction `ω.1` for the entire interval
`[0, t]`, landing at the vertex `(c * t) • d_{D(0)}`. -/
theorem pos_eq_of_no_switches {c t : ℝ} {ω : MotionSampleSpace} (h0 : ω.2.1 = 0) :
    (posX c t ω, posY c t ω) =
      (c * t * (direction ω.1).1, c * t * (direction ω.1).2) := by
  ext <;> simp [posX, posY, directionAt_eq_of_no_switches h0] <;> ring

end Papers.arxiv_2408_01825

end
