module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Fernandez, Francesco Manzo, Matteo
   Quattropani, Elisabetta Scoppola, "Quasi-stationary distributions of non-absorbing Markov
   chains", arXiv:2409.19246, https://arxiv.org/abs/2409.19246. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19246.YaglomLimit
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Low-Temperature One-Dimensional Random Walk in the Freidlin–Wentzell Regime

Exact spectral and Yaglom limit analysis for the three-state birth–death random walk in Section 4.3
and the comparison projection in Section 6 of Roberto Fernandez, Francesco Manzo, Matteo
Quattropani, and Elisabetta Scoppola, *Quasi-stationary distributions of non-absorbing Markov
chains* (`arXiv:2409.19246v1`, <https://arxiv.org/abs/2409.19246>):

1. **Symmetric-barrier three-state walk (`\label{sec:1drw}`)**: transition matrix `fwSymWalkMatrix`,
   stationary distribution `fwSymPi`, partition function $Z = (a + b + c)/c$, non-principal
   eigenpairs $(\lambda_2, \nu_2) = (1 - a, (1, 0, -1))$ and
   $(\lambda_3, \nu_3) = (1 - a - b - c, (-b/(b+c), 1, -c/(b+c)))$, four basins of attraction
   (`fw_yaglom_case1`–`fw_yaglom_case4`), comparison with the restricted $2 \times 2$ absorbing
   quasi-stationary distribution (`fwAbsorbingQSD`, `fwAbsorbingLambda`), and low-temperature
   ($\beta \to \infty$) asymptotic equivalence (`tendsto_fw_absorbing_vs_nonabsorbing`).
2. **Projected comparison trajectory (`\label{eq:beta-1}`)**: exact geometric evolution of the
   projected initial distribution $\bar{\alpha} = \langle \alpha, f_2 \rangle \phi^* +
   (1 - \langle \alpha, f_2 \rangle)\pi$ (`muTime_projectedInit_eq`).

## Main declarations

* `Papers.arxiv_2409_19246.fwWalkMatrix`, `Papers.arxiv_2409_19246.fwSymWalkMatrix`,
  `Papers.arxiv_2409_19246.fwSymPi`, `Papers.arxiv_2409_19246.fw_alpha_decomp`.
* `Papers.arxiv_2409_19246.fw_yaglom_case1`, `Papers.arxiv_2409_19246.fw_yaglom_case2`,
  `Papers.arxiv_2409_19246.fw_yaglom_case3`, `Papers.arxiv_2409_19246.fw_yaglom_case4`.
* `Papers.arxiv_2409_19246.fwRestrictedMatrix`, `Papers.arxiv_2409_19246.fwAbsorbingQSD`,
  `Papers.arxiv_2409_19246.fwAbsorbingLambda`, `Papers.arxiv_2409_19246.fwAbsorbingQSD_vecMul`,
  `Papers.arxiv_2409_19246.tendsto_fw_absorbing_vs_nonabsorbing`.
* `Papers.arxiv_2409_19246.projectedInit`, `Papers.arxiv_2409_19246.muTime_projectedInit_eq`.

## Source correspondence

`yaglom_arXiv_sep2024.tex` (`arXiv:2409.19246v1`):
* Section 4.3 (`\label{sec:1drw}`, `\label{eq:P-FW}`, `\label{eq:ch}`, `\label{case1}`–
  `\label{case4}`, `\label{absorbing}`): `fwWalkMatrix`, `fwSymWalkMatrix`, `fwSymPi`, `fwNu2`,
  `fwNu3`, `fw_alpha_decomp`, `fw_yaglom_case1`–`fw_yaglom_case4`, `fwRestrictedMatrix`,
  `fwAbsorbingQSD`, `fwAbsorbingLambda`, `fwAbsorbingQSD_vecMul`,
  `tendsto_fw_absorbing_vs_nonabsorbing` (see `README.md#formalization-notes` for the
  $\ell^\alpha$ formulas in Cases 2–4).
* Section 6 (`\label{eq:beta-1}`): `projectedInit`, `muTime_projectedInit_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2409_19246

open ProbabilityTheory MeasureTheory Matrix Filter Finset Real
open scoped BigOperators Matrix ENNReal Topology

/-! ### 1. Three-state Freidlin–Wentzell birth–death random walk -/

section FreidlinWentzellWalk

/-- General three-state birth–death transition matrix `\eqref{eq:P-FW}` on `Fin 3`:
$\bigl(\begin{smallmatrix} 1-a & a & 0 \\ b & 1-b-c & c \\ 0 & d & 1-d \end{smallmatrix}\bigr)$.
-/
noncomputable def fwWalkMatrix (a b c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => 1 - a
    | 0, 1 => a
    | 0, 2 => 0
    | 1, 0 => b
    | 1, 1 => 1 - b - c
    | 1, 2 => c
    | 2, 0 => 0
    | 2, 1 => d
    | 2, 2 => 1 - d

/-- Symmetric-barrier three-state walk ($d = a$). -/
noncomputable def fwSymWalkMatrix (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fwWalkMatrix a b c a

@[simp, grind =]
lemma fwSymWalkMatrix_apply (a b c : ℝ) (i j : Fin 3) :
    fwSymWalkMatrix a b c i j = match i, j with
      | 0, 0 => 1 - a
      | 0, 1 => a
      | 0, 2 => 0
      | 1, 0 => b
      | 1, 1 => 1 - b - c
      | 1, 2 => c
      | 2, 0 => 0
      | 2, 1 => a
      | 2, 2 => 1 - a := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Partition function $Z = (a + b + c) / c$ for `fwSymWalkMatrix a b c`. -/
noncomputable def fwSymZ (a b c : ℝ) : ℝ :=
  (a + b + c) / c

/-- Stationary distribution $\pi = \frac{1}{Z}(b/c, a/c, 1)$ on `Fin 3`. -/
noncomputable def fwSymPi (a b c : ℝ) (i : Fin 3) : ℝ :=
  match i with
  | 0 => b / (c * fwSymZ a b c)
  | 1 => a / (c * fwSymZ a b c)
  | 2 => 1 / fwSymZ a b c

lemma fwSymPi_eq_div_sum {a b c : ℝ} (hc : c ≠ 0) :
    fwSymPi a b c = fun i : Fin 3 ↦ match i with
      | 0 => b / (a + b + c)
      | 1 => a / (a + b + c)
      | 2 => c / (a + b + c) := by
  ext i
  fin_cases i <;> simp only [fwSymPi, fwSymZ] <;> field_simp [hc]

/-- `fwSymPi a b c` is a probability distribution when $a, b, c > 0$. -/
lemma isProbDist_fwSymPi {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsProbDist (fwSymPi a b c) := by
  have habc : 0 < a + b + c := by linarith
  rw [fwSymPi_eq_div_sum hc.ne']
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> dsimp <;> positivity
  · simp only [Fin.sum_univ_three]
    field_simp [habc.ne']
    ring

/-- `fwSymWalkMatrix a b c` is row-stochastic when $0 \le a \le 1$, $0 \le b$, $0 \le c$, and
$b + c \le 1$. -/
lemma isStochasticMatrix_fwSymWalkMatrix {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hbc : b + c ≤ 1) :
    IsStochasticMatrix (fwSymWalkMatrix a b c) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [fwSymWalkMatrix_apply] <;> linarith
  · fin_cases i <;> simp only [Fin.sum_univ_three, fwSymWalkMatrix_apply] <;> ring

/-- `fwSymWalkMatrix a b c` is reversible with respect to `fwSymPi a b c` when $c \ne 0$. -/
lemma isReversibleMeasure_fwSymWalkMatrix {a b c : ℝ} (hc : c ≠ 0) :
    IsReversibleMeasure (fwSymWalkMatrix a b c) (fwSymPi a b c) := by
  rw [fwSymPi_eq_div_sum hc]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [fwSymWalkMatrix_apply] <;> ring

/-- `fwSymWalkMatrix a b c` is irreducible when $a, b, c > 0$ and $a < 1$, $b + c < 1$. -/
lemma isIrreducible_fwSymWalkMatrix {a b c : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hc0 : 0 < c) (hbc : b + c < 1) :
    (fwSymWalkMatrix a b c).IsIrreducible := by
  rw [isIrreducible_iff_exists_pow_pos
    (isStochasticMatrix_fwSymWalkMatrix ha0.le ha1.le hb0.le hc0.le hbc.le).nonneg]
  intro i j
  refine ⟨2, by omega, ?_⟩
  rw [sq]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, fwSymWalkMatrix_apply] <;>
    nlinarith

/-- Characteristic polynomial of `fwSymWalkMatrix a b c`:
$(X - 1)(X - (1 - a))(X - (1 - a - b - c))$. -/
lemma charpoly_fwSymWalkMatrix (a b c : ℝ) :
    (fwSymWalkMatrix a b c).charpoly =
      (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C (1 - a)) *
        (Polynomial.X - Polynomial.C (1 - a - b - c)) := by
  open Polynomial in
  rw [charpoly, det_fin_three]
  simp only [charmatrix_apply, fwSymWalkMatrix_apply, diagonal_apply_eq,
    diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
    diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
    diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
    diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
    diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
    diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1),
    zero_sub, map_zero, map_one, sub_zero, mul_zero, zero_mul, add_zero,
    neg_mul, mul_neg, neg_neg, map_sub]
  ring

/-- The real spectrum of `fwSymWalkMatrix a b c` is $\{1, 1 - a, 1 - a - b - c\}$, hence strictly
positive whenever $a + b + c < 1$. -/
theorem pos_of_mem_spectrum_fwSymWalkMatrix {a b c : ℝ} (ha0 : 0 < a) (hb0 : 0 < b)
    (hc0 : 0 < c) (habc : a + b + c < 1) :
    ∀ r ∈ spectrum ℝ (fwSymWalkMatrix a b c), 0 < r := by
  intro r hr
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_fwSymWalkMatrix] at hr
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
  rcases hr with (rfl | rfl) | rfl <;> linarith

/-- Second left eigenvector $\nu_2 = (1, 0, -1)$ for $\lambda_2 = 1 - a$. -/
def fwNu2 (i : Fin 3) : ℝ :=
  match i with
  | 0 => 1
  | 1 => 0
  | 2 => -1

/-- Third left eigenvector $\nu_3 = (-b/(b+c), 1, -c/(b+c))$ for $\lambda_3 = 1 - a - b - c$. -/
noncomputable def fwNu3 (b c : ℝ) (i : Fin 3) : ℝ :=
  match i with
  | 0 => -b / (b + c)
  | 1 => 1
  | 2 => -c / (b + c)

lemma fwNu2_vecMul (a b c : ℝ) :
    fwNu2 ᵥ* fwSymWalkMatrix a b c = (1 - a) • fwNu2 := by
  ext j
  fin_cases j <;>
    simp only [vecMul, dotProduct, Fin.sum_univ_three, fwSymWalkMatrix_apply, fwNu2,
      Pi.smul_apply, smul_eq_mul] <;> ring

lemma fwNu3_vecMul (a b c : ℝ) {hbc : b + c ≠ 0} :
    fwNu3 b c ᵥ* fwSymWalkMatrix a b c = (1 - a - b - c) • fwNu3 b c := by
  ext j
  fin_cases j <;>
    simp only [vecMul, dotProduct, Fin.sum_univ_three, fwSymWalkMatrix_apply, fwNu3,
      Pi.smul_apply, smul_eq_mul] <;>
    field_simp [hbc] <;> ring

/-- Coordinate $a_2$ along `fwNu2` in $\alpha = \pi + a_2 \nu_2 + a_3 \nu_3$. -/
noncomputable def fwCoeff2 (a b c : ℝ) (α : Fin 3 → ℝ) : ℝ :=
  α 0 - b / (c * fwSymZ a b c) + (b / (b + c)) * (α 1 - a / (c * fwSymZ a b c))

/-- Coordinate $a_3$ along `fwNu3` in $\alpha = \pi + a_2 \nu_2 + a_3 \nu_3$. -/
noncomputable def fwCoeff3 (a b c : ℝ) (α : Fin 3 → ℝ) : ℝ :=
  α 1 - a / (c * fwSymZ a b c)

/-- Exact eigenvector decomposition $\alpha = \pi + a_2 \nu_2 + a_3 \nu_3$ for any probability
distribution $\alpha$ on `Fin 3`. -/
theorem fw_alpha_decomp {a b c : ℝ} (hc : c ≠ 0) (habc : a + b + c ≠ 0) (hbc : b + c ≠ 0)
    {α : Fin 3 → ℝ} (hα : IsProbDist α) :
    α = fwSymPi a b c + fwCoeff2 a b c α • fwNu2 + fwCoeff3 a b c α • fwNu3 b c := by
  have hsum : α 0 + α 1 + α 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hα.sum_eq_one
  ext i
  fin_cases i
  · change α 0 = _
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwSymPi, fwSymZ, fwCoeff2, fwCoeff3,
      fwNu2, fwNu3]
    field_simp [hc, habc, hbc]; ring
  · change α 1 = _
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwSymPi, fwSymZ, fwCoeff2, fwCoeff3,
      fwNu2, fwNu3]
    field_simp [hc, habc, hbc]; ring
  · change α 2 = _
    have hα2 : α 2 = 1 - α 0 - α 1 := by linarith
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwSymPi, fwSymZ, fwCoeff2, fwCoeff3,
      fwNu2, fwNu3]
    field_simp [hc, habc, hbc]; rw [hα2]; ring

private lemma fw_muTime_sub_pi {a b c : ℝ} (hc : c ≠ 0) (habc : a + b + c ≠ 0) (hbc : b + c ≠ 0)
    {α : Fin 3 → ℝ} (hα : IsProbDist α) (t : ℕ) :
    muTime (fwSymWalkMatrix a b c) α t - fwSymPi a b c =
      (1 - a) ^ t • (fwCoeff2 a b c α • fwNu2) +
        (1 - a - b - c) ^ t • (fwCoeff3 a b c α • fwNu3 b c) := by
  have hstat : fwSymPi a b c ᵥ* fwSymWalkMatrix a b c = fwSymPi a b c := by
    rw [fwSymPi_eq_div_sum hc]
    ext j
    fin_cases j <;>
      simp only [vecMul, dotProduct, Fin.sum_univ_three, fwSymWalkMatrix_apply] <;>
      ring
  induction t with
  | zero =>
    rw [muTime_zero, pow_zero, pow_zero, one_smul, one_smul, sub_eq_iff_eq_add]
    conv_lhs => rw [fw_alpha_decomp hc habc hbc hα]
    abel
  | succ k ih =>
    rw [muTime_succ,
      show muTime (fwSymWalkMatrix a b c) α k =
        (muTime (fwSymWalkMatrix a b c) α k - fwSymPi a b c) + fwSymPi a b c by abel,
      Matrix.add_vecMul, hstat, add_sub_cancel_right, ih, Matrix.add_vecMul,
      Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
      fwNu2_vecMul, fwNu3_vecMul a b c (hbc := hbc)]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Stochasticity witness for `fwSymWalkMatrix a b c` in the subcritical regime $a + b + c < 1$. -/
lemma fwSymWalk_isStochasticMatrix {a b c : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (habc1 : a + b + c < 1) : IsStochasticMatrix (fwSymWalkMatrix a b c) :=
  isStochasticMatrix_fwSymWalkMatrix ha0.le (by linarith) hb0.le hc0.le (by linarith)

/-- Strict positivity witness for `fwSymPi a b c` when $a, b, c > 0$ and $a + b + c < 1$. -/
lemma fwSymWalk_pos_pi {a b c : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (habc1 : a + b + c < 1) (x : Fin 3) : 0 < fwSymPi a b c x :=
  (isProbDist_fwSymPi ha0 hb0 hc0).pos_of_isIrreducible_of_isStationaryMeasure
    (isIrreducible_fwSymWalkMatrix ha0 (by linarith) hb0 hc0 (by linarith))
    ((isReversibleMeasure_fwSymWalkMatrix hc0.ne').isStationaryMeasure
      (fwSymWalk_isStochasticMatrix ha0 hb0 hc0 habc1)) x

private lemma fw_yaglom_of_asymptotic {a b c : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (habc1 : a + b + c < 1) {α : Fin 3 → ℝ} (hα : IsProbDist α) (hne : α ≠ fwSymPi a b c)
    {lam : ℝ} (hlam_pos : 0 < lam) {w : Fin 3 → ℝ} (hw_ne : w ≠ 0)
    (htend : Tendsto (fun t : ℕ ↦ (1 / lam ^ t) • (muTime (fwSymWalkMatrix a b c) α t -
      fwSymPi a b c)) atTop (nhds w)) :
    let hP := fwSymWalk_isStochasticMatrix ha0 hb0 hc0 habc1
    let hrev := isReversibleMeasure_fwSymWalkMatrix hc0.ne'
    let hπ := fwSymWalk_pos_pi ha0 hb0 hc0 habc1
    dominantLambda hP hrev hπ α = lam ∧
      ellAlpha hP hrev hπ α =
        Finset.univ.sup' Finset.univ_nonempty (fun y ↦ -(w y / fwSymPi a b c y)) ∧
      yaglomLimitVec hP hrev hπ α =
        (1 / Finset.univ.sup' Finset.univ_nonempty (fun y ↦ -(w y / fwSymPi a b c y))) • w +
          fwSymPi a b c := by
  intro hP hrev hπ
  have hIrr := isIrreducible_fwSymWalkMatrix ha0 (by linarith) hb0 hc0 (by linarith)
  have hπ_prob := isProbDist_fwSymPi ha0 hb0 hc0
  have hspec := pos_of_mem_spectrum_fwSymWalkMatrix ha0 hb0 hc0 habc1
  obtain ⟨hlam, _, hell, hyag⟩ := yaglomLimitVec_eq_of_asymptotic
    hP hIrr hrev hπ_prob hspec hα hne hlam_pos hw_ne htend
  exact ⟨hlam, hell, hyag⟩

private lemma fw_tendsto_mode2 {a b c : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (habc1 : a + b + c < 1) {α : Fin 3 → ℝ} (hα : IsProbDist α) :
    Tendsto
      (fun t : ℕ ↦ (1 / (1 - a) ^ t) • (muTime (fwSymWalkMatrix a b c) α t - fwSymPi a b c))
      atTop (nhds (fwCoeff2 a b c α • fwNu2)) := by
  have habc_pos : 0 < a + b + c := by linarith
  have hbc_pos : 0 < b + c := by linarith
  have hlam2_pos : 0 < 1 - a := by linarith
  have hlam3_pos : 0 < 1 - a - b - c := by linarith
  have hlam3_lt : 1 - a - b - c < 1 - a := by linarith
  have hr : Tendsto (fun t : ℕ ↦ ((1 - a - b - c) / (1 - a)) ^ t) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hlam3_pos.le hlam2_pos.le)
      ((div_lt_one hlam2_pos).mpr hlam3_lt)
  have h0 : Tendsto (fun t : ℕ ↦ ((1 - a - b - c) / (1 - a)) ^ t •
      (fwCoeff3 a b c α • fwNu3 b c)) atTop (nhds 0) := by
    simpa using hr.smul_const (fwCoeff3 a b c α • fwNu3 b c)
  have hadd := (tendsto_const_nhds (x := fwCoeff2 a b c α • fwNu2)).add h0
  rw [add_zero] at hadd
  refine hadd.congr fun t ↦ ?_
  rw [fw_muTime_sub_pi hc0.ne' habc_pos.ne' hbc_pos.ne' hα t]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_pow]
  field_simp [pow_ne_zero t hlam2_pos.ne']

private lemma fw_tendsto_mode3 {a b c : ℝ} (hc0 : 0 < c) (habc1 : a + b + c < 1)
    (ha0 : 0 < a) (hb0 : 0 < b) {α : Fin 3 → ℝ} (hα : IsProbDist α) (ha2 : fwCoeff2 a b c α = 0) :
    Tendsto
      (fun t : ℕ ↦
        (1 / (1 - a - b - c) ^ t) • (muTime (fwSymWalkMatrix a b c) α t - fwSymPi a b c))
      atTop (nhds (fwCoeff3 a b c α • fwNu3 b c)) := by
  have habc_pos : 0 < a + b + c := by linarith
  have hbc_pos : 0 < b + c := by linarith
  have hlam3_pos : 0 < 1 - a - b - c := by linarith
  have hconst :
      (fun t : ℕ ↦
        (1 / (1 - a - b - c) ^ t) • (muTime (fwSymWalkMatrix a b c) α t - fwSymPi a b c)) =
        fun _ ↦ fwCoeff3 a b c α • fwNu3 b c := by
    ext t
    rw [fw_muTime_sub_pi hc0.ne' habc_pos.ne' hbc_pos.ne' hα t, ha2, zero_smul, smul_zero,
      zero_add, smul_smul, one_div, inv_mul_cancel₀ (pow_ne_zero t hlam3_pos.ne'), one_smul]
  rw [hconst]
  exact tendsto_const_nhds

/-- **Section 4.3, Case 1 (`\label{case1}`)**: when $a_2 > 0$, $\lambda^\alpha = 1 - a$,
$\ell^\alpha = a_2 Z$, and $\varphi_\star^\alpha = \bigl(\frac{b+c}{a+b+c}, \frac{a}{a+b+c},
0\bigr)$. -/
theorem fw_yaglom_case1 {a b c : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (habc1 : a + b + c < 1) {α : Fin 3 → ℝ} (hα : IsProbDist α) (hne : α ≠ fwSymPi a b c)
    (ha2 : 0 < fwCoeff2 a b c α) :
    let hP := fwSymWalk_isStochasticMatrix ha0 hb0 hc0 habc1
    let hrev := isReversibleMeasure_fwSymWalkMatrix hc0.ne'
    let hπ := fwSymWalk_pos_pi ha0 hb0 hc0 habc1
    dominantLambda hP hrev hπ α = 1 - a ∧
      ellAlpha hP hrev hπ α = fwCoeff2 a b c α * fwSymZ a b c ∧
      yaglomLimitVec hP hrev hπ α =
        ![(b + c) / (a + b + c), a / (a + b + c), 0] := by
  have habc_pos : 0 < a + b + c := by linarith
  set w : Fin 3 → ℝ := fwCoeff2 a b c α • fwNu2
  have hw_ne : w ≠ 0 := fun h0 ↦ ha2.ne' (by
    simpa [w, fwNu2] using congrFun h0 0)
  obtain ⟨hlam, hell, hyag⟩ := fw_yaglom_of_asymptotic ha0 hb0 hc0 habc1 hα hne
    (by linarith : 0 < 1 - a) hw_ne (fw_tendsto_mode2 ha0 hb0 hc0 habc1 hα)
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun y : Fin 3 ↦ -(w y / fwSymPi a b c y)) =
      fwCoeff2 a b c α * fwSymZ a b c := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun y _ ↦ ?_
      fin_cases y
      · simp only [w, Pi.smul_apply, smul_eq_mul, fwNu2, fwSymPi, fwSymZ, mul_one]
        have hneg : -(fwCoeff2 a b c α / (b / (c * ((a + b + c) / c)))) ≤ 0 := by
          rw [neg_nonpos]; positivity
        exact hneg.trans (by positivity)
      · simp only [w, Pi.smul_apply, smul_eq_mul, fwNu2, mul_zero, zero_div, neg_zero]
        unfold fwSymZ; positivity
      · simp only [w, Pi.smul_apply, smul_eq_mul, fwNu2, fwSymPi, fwSymZ, mul_neg, mul_one]
        field_simp [hc0.ne', habc_pos.ne']; exact le_rfl
    · have hval : fwCoeff2 a b c α * fwSymZ a b c = -(w 2 / fwSymPi a b c 2) := by
        simp only [w, Pi.smul_apply, smul_eq_mul, fwNu2, fwSymPi, fwSymZ, mul_neg, mul_one]
        field_simp [hc0.ne', habc_pos.ne']
      rw [hval]
      exact Finset.le_sup' (fun y : Fin 3 ↦ -(w y / fwSymPi a b c y)) (Finset.mem_univ 2)
  refine ⟨hlam, hell.trans hsup, ?_⟩
  rw [hyag, hsup]
  ext i
  fin_cases i
  · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwNu2, fwSymPi, fwSymZ]
    change _ = (b + c) / (a + b + c)
    field_simp [ha2.ne', hc0.ne', habc_pos.ne']; ring
  · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwNu2, fwSymPi, fwSymZ]
    change _ = a / (a + b + c)
    field_simp [ha2.ne', hc0.ne', habc_pos.ne']; ring
  · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwNu2, fwSymPi, fwSymZ]
    change _ = 0
    field_simp [ha2.ne', hc0.ne', habc_pos.ne']; ring

/-- **Section 4.3, Case 2 (`\label{case2}`)**: when $a_2 < 0$, $\lambda^\alpha = 1 - a$,
$\ell^\alpha = -a_2 \frac{c Z}{b}$, and $\varphi_\star^\alpha = \bigl(0, \frac{a}{a+b+c},
\frac{b+c}{a+b+c}\bigr)$. -/
theorem fw_yaglom_case2 {a b c : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (habc1 : a + b + c < 1) {α : Fin 3 → ℝ} (hα : IsProbDist α) (hne : α ≠ fwSymPi a b c)
    (ha2 : fwCoeff2 a b c α < 0) :
    let hP := fwSymWalk_isStochasticMatrix ha0 hb0 hc0 habc1
    let hrev := isReversibleMeasure_fwSymWalkMatrix hc0.ne'
    let hπ := fwSymWalk_pos_pi ha0 hb0 hc0 habc1
    dominantLambda hP hrev hπ α = 1 - a ∧
      ellAlpha hP hrev hπ α = -fwCoeff2 a b c α * (c * fwSymZ a b c / b) ∧
      yaglomLimitVec hP hrev hπ α =
        ![0, a / (a + b + c), (b + c) / (a + b + c)] := by
  have habc_pos : 0 < a + b + c := by linarith
  set w : Fin 3 → ℝ := fwCoeff2 a b c α • fwNu2
  have hw_ne : w ≠ 0 := fun h0 ↦ ha2.ne (by
    simpa [w, fwNu2] using congrFun h0 0)
  obtain ⟨hlam, hell, hyag⟩ := fw_yaglom_of_asymptotic ha0 hb0 hc0 habc1 hα hne
    (by linarith : 0 < 1 - a) hw_ne (fw_tendsto_mode2 ha0 hb0 hc0 habc1 hα)
  have hna2_pos : 0 < -fwCoeff2 a b c α := neg_pos.mpr ha2
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun y : Fin 3 ↦ -(w y / fwSymPi a b c y)) =
      -fwCoeff2 a b c α * (c * fwSymZ a b c / b) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun y _ ↦ ?_
      fin_cases y
      · simp only [w, Pi.smul_apply, smul_eq_mul, fwNu2, fwSymPi, fwSymZ, mul_one]
        field_simp [hb0.ne', hc0.ne', habc_pos.ne']; exact le_rfl
      · simp only [w, Pi.smul_apply, smul_eq_mul, fwNu2, mul_zero, zero_div, neg_zero]
        unfold fwSymZ; positivity
      · simp only [w, Pi.smul_apply, smul_eq_mul, fwNu2, fwSymPi, fwSymZ, mul_neg, mul_one,
          neg_div, neg_neg]
        have hneg : fwCoeff2 a b c α / (1 / ((a + b + c) / c)) ≤ 0 := by
          rw [div_nonpos_iff]; right; exact ⟨ha2.le, by positivity⟩
        exact hneg.trans (by positivity)
    · have hval : -fwCoeff2 a b c α * (c * fwSymZ a b c / b) = -(w 0 / fwSymPi a b c 0) := by
        simp only [w, Pi.smul_apply, smul_eq_mul, fwNu2, fwSymPi, fwSymZ, mul_one]
        field_simp [hb0.ne', hc0.ne', habc_pos.ne']
      rw [hval]
      exact Finset.le_sup' (fun y : Fin 3 ↦ -(w y / fwSymPi a b c y)) (Finset.mem_univ 0)
  refine ⟨hlam, hell.trans hsup, ?_⟩
  rw [hyag, hsup]
  ext i
  fin_cases i
  · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwNu2, fwSymPi, fwSymZ]
    change _ = 0
    field_simp [ha2.ne, hb0.ne', hc0.ne', habc_pos.ne']; ring
  · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwNu2, fwSymPi, fwSymZ]
    change _ = a / (a + b + c)
    field_simp [ha2.ne, hb0.ne', hc0.ne', habc_pos.ne']; ring
  · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwNu2, fwSymPi, fwSymZ]
    change _ = (b + c) / (a + b + c)
    field_simp [ha2.ne, hb0.ne', hc0.ne', habc_pos.ne']

/-- **Section 4.3, Case 3 (`\label{case3}`)**: when $a_2 = 0$ and $a_3 > 0$,
$\lambda^\alpha = 1 - a - b - c$, $\ell^\alpha = a_3 \frac{c Z}{b + c}$, and
$\varphi_\star^\alpha = (0, 1, 0)$. -/
theorem fw_yaglom_case3 {a b c : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (habc1 : a + b + c < 1) {α : Fin 3 → ℝ} (hα : IsProbDist α) (hne : α ≠ fwSymPi a b c)
    (ha2 : fwCoeff2 a b c α = 0) (ha3 : 0 < fwCoeff3 a b c α) :
    let hP := fwSymWalk_isStochasticMatrix ha0 hb0 hc0 habc1
    let hrev := isReversibleMeasure_fwSymWalkMatrix hc0.ne'
    let hπ := fwSymWalk_pos_pi ha0 hb0 hc0 habc1
    dominantLambda hP hrev hπ α = 1 - a - b - c ∧
      ellAlpha hP hrev hπ α = fwCoeff3 a b c α * (c * fwSymZ a b c / (b + c)) ∧
      yaglomLimitVec hP hrev hπ α = ![0, 1, 0] := by
  have habc_pos : 0 < a + b + c := by linarith
  have hbc_pos : 0 < b + c := by linarith
  set w : Fin 3 → ℝ := fwCoeff3 a b c α • fwNu3 b c
  have hw_ne : w ≠ 0 := fun h0 ↦ ha3.ne' (by
    simpa [w, fwNu3] using congrFun h0 1)
  obtain ⟨hlam, hell, hyag⟩ := fw_yaglom_of_asymptotic ha0 hb0 hc0 habc1 hα hne
    (by linarith : 0 < 1 - a - b - c) hw_ne (fw_tendsto_mode3 hc0 habc1 ha0 hb0 hα ha2)
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun y : Fin 3 ↦ -(w y / fwSymPi a b c y)) =
      fwCoeff3 a b c α * (c * fwSymZ a b c / (b + c)) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun y _ ↦ ?_
      fin_cases y
      · simp only [w, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ]
        field_simp [hb0.ne', hc0.ne', habc_pos.ne', hbc_pos.ne']; exact le_rfl
      · simp only [w, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ, mul_one]
        have hneg : -(fwCoeff3 a b c α / (a / (c * ((a + b + c) / c)))) ≤ 0 := by
          rw [neg_nonpos]; positivity
        exact hneg.trans (by positivity)
      · simp only [w, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ]
        field_simp [hc0.ne', habc_pos.ne', hbc_pos.ne']; exact le_rfl
    · have hval : fwCoeff3 a b c α * (c * fwSymZ a b c / (b + c)) = -(w 0 / fwSymPi a b c 0) := by
        simp only [w, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ]
        field_simp [hb0.ne', hc0.ne', habc_pos.ne', hbc_pos.ne']
      rw [hval]
      exact Finset.le_sup' (fun y : Fin 3 ↦ -(w y / fwSymPi a b c y)) (Finset.mem_univ 0)
  refine ⟨hlam, hell.trans hsup, ?_⟩
  rw [hyag, hsup]
  ext i
  fin_cases i
  · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ]
    change _ = 0
    field_simp [ha3.ne', hc0.ne', habc_pos.ne', hbc_pos.ne']; ring
  · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ]
    change _ = 1
    field_simp [ha3.ne', hc0.ne', habc_pos.ne', hbc_pos.ne']; ring
  · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ]
    change _ = 0
    field_simp [ha3.ne', hc0.ne', habc_pos.ne', hbc_pos.ne']; ring

/-- **Section 4.3, Case 4 (`\label{case4}`)**: when $a_2 = 0$ and $a_3 < 0$,
$\lambda^\alpha = 1 - a - b - c$, $\ell^\alpha = -a_3 \frac{c Z}{a}$, and
$\varphi_\star^\alpha = \bigl(\frac{b}{b + c}, 0, \frac{c}{b + c}\bigr)$. -/
theorem fw_yaglom_case4 {a b c : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (habc1 : a + b + c < 1) {α : Fin 3 → ℝ} (hα : IsProbDist α) (hne : α ≠ fwSymPi a b c)
    (ha2 : fwCoeff2 a b c α = 0) (ha3 : fwCoeff3 a b c α < 0) :
    let hP := fwSymWalk_isStochasticMatrix ha0 hb0 hc0 habc1
    let hrev := isReversibleMeasure_fwSymWalkMatrix hc0.ne'
    let hπ := fwSymWalk_pos_pi ha0 hb0 hc0 habc1
    dominantLambda hP hrev hπ α = 1 - a - b - c ∧
      ellAlpha hP hrev hπ α = -fwCoeff3 a b c α * (c * fwSymZ a b c / a) ∧
      yaglomLimitVec hP hrev hπ α = ![b / (b + c), 0, c / (b + c)] := by
  have habc_pos : 0 < a + b + c := by linarith
  have hbc_pos : 0 < b + c := by linarith
  set w : Fin 3 → ℝ := fwCoeff3 a b c α • fwNu3 b c
  have hw_ne : w ≠ 0 := fun h0 ↦ ha3.ne (by
    simpa [w, fwNu3] using congrFun h0 1)
  obtain ⟨hlam, hell, hyag⟩ := fw_yaglom_of_asymptotic ha0 hb0 hc0 habc1 hα hne
    (by linarith : 0 < 1 - a - b - c) hw_ne (fw_tendsto_mode3 hc0 habc1 ha0 hb0 hα ha2)
  have hna3_pos : 0 < -fwCoeff3 a b c α := neg_pos.mpr ha3
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun y : Fin 3 ↦ -(w y / fwSymPi a b c y)) =
      -fwCoeff3 a b c α * (c * fwSymZ a b c / a) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun y _ ↦ ?_
      fin_cases y
      · simp only [w, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ]
        have hneg : -(fwCoeff3 a b c α * (-b / (b + c)) /
            (b / (c * ((a + b + c) / c)))) ≤ 0 := by
          have hnum : fwCoeff3 a b c α * (-b / (b + c)) ≥ 0 :=
            mul_nonneg_of_nonpos_of_nonpos ha3.le (by rw [neg_div, neg_nonpos]; positivity)
          rw [neg_nonpos]; exact div_nonneg hnum (by positivity)
        exact hneg.trans (by positivity)
      · simp only [w, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ, mul_one]
        field_simp [ha0.ne', hc0.ne', habc_pos.ne']; exact le_rfl
      · simp only [w, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ]
        have hneg : -(fwCoeff3 a b c α * (-c / (b + c)) /
            (1 / ((a + b + c) / c))) ≤ 0 := by
          have hnum : fwCoeff3 a b c α * (-c / (b + c)) ≥ 0 :=
            mul_nonneg_of_nonpos_of_nonpos ha3.le (by rw [neg_div, neg_nonpos]; positivity)
          rw [neg_nonpos]; exact div_nonneg hnum (by positivity)
        exact hneg.trans (by positivity)
    · have hval : -fwCoeff3 a b c α * (c * fwSymZ a b c / a) = -(w 1 / fwSymPi a b c 1) := by
        simp only [w, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ, mul_one]
        field_simp [ha0.ne', hc0.ne', habc_pos.ne']
      rw [hval]
      exact Finset.le_sup' (fun y : Fin 3 ↦ -(w y / fwSymPi a b c y)) (Finset.mem_univ 1)
  refine ⟨hlam, hell.trans hsup, ?_⟩
  rw [hyag, hsup]
  ext i
  fin_cases i
  · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ]
    change _ = b / (b + c)
    field_simp [ha0.ne', ha3.ne, hc0.ne', habc_pos.ne', hbc_pos.ne']; ring
  · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ]
    change _ = 0
    field_simp [ha0.ne', ha3.ne, hc0.ne', habc_pos.ne', hbc_pos.ne']; ring
  · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwNu3, fwSymPi, fwSymZ]
    change _ = c / (b + c)
    field_simp [ha0.ne', ha3.ne, hc0.ne', habc_pos.ne', hbc_pos.ne']; ring

/-! ### 2. Absorbing restricted matrix and low-temperature equivalence -/

/-- Restricted $2 \times 2$ substochastic matrix $[P]$ on $\{0, 1\}$ obtained when state $2$ is
made absorbing. -/
noncomputable def fwRestrictedMatrix (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 - a
    | 0, 1 => a
    | 1, 0 => b
    | 1, 1 => 1 - b - c

/-- Characteristic discriminant $\Delta = 2c(b - a) + (a + b)^2 + c^2$ of `fwRestrictedMatrix`. -/
noncomputable def fwAbsorbingDisc (a b c : ℝ) : ℝ :=
  2 * c * (b - a) + (a + b) ^ 2 + c ^ 2

lemma fwAbsorbingDisc_pos {a b c : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) :
    0 < fwAbsorbingDisc a b c := by
  have hid : fwAbsorbingDisc a b c = (c - a) ^ 2 + 2 * b * (a + c) + b ^ 2 := by
    unfold fwAbsorbingDisc; ring
  rw [hid]
  nlinarith [sq_nonneg (c - a), sq_nonneg b]

/-- Classical absorbing quasi-stationary distribution `\eqref{absorbing}` on `Fin 2`. -/
noncomputable def fwAbsorbingQSD (a b c : ℝ) (i : Fin 2) : ℝ :=
  match i with
  | 0 => (√(fwAbsorbingDisc a b c) - a - b + c) / (2 * c)
  | 1 => 2 * a / (√(fwAbsorbingDisc a b c) + a + b + c)

/-- Principal eigenvalue $\lambda^* = \frac{1}{2}(\sqrt{\Delta} - a - b - c + 2)$ of
`fwRestrictedMatrix a b c`. -/
noncomputable def fwAbsorbingLambda (a b c : ℝ) : ℝ :=
  (√(fwAbsorbingDisc a b c) - a - b - c + 2) / 2

/-- `fwAbsorbingQSD a b c` is a probability distribution on `Fin 2` whenever $a, b, c > 0$. -/
theorem isProbDist_fwAbsorbingQSD {a b c : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) :
    IsProbDist (fwAbsorbingQSD a b c) := by
  have hdisc := fwAbsorbingDisc_pos ha0 hb0 hc0
  have hsq : √(fwAbsorbingDisc a b c) ^ 2 = fwAbsorbingDisc a b c := Real.sq_sqrt hdisc.le
  have hsq' : √(fwAbsorbingDisc a b c) ^ 2 = 2 * c * (b - a) + (a + b) ^ 2 + c ^ 2 := hsq
  have hsqrt_pos : 0 < √(fwAbsorbingDisc a b c) := Real.sqrt_pos.mpr hdisc
  have hden1 : √(fwAbsorbingDisc a b c) + a + b + c ≠ 0 := by positivity
  have hnum0 : 0 < √(fwAbsorbingDisc a b c) - a - b + c := by
    have hlt : (a + b - c) ^ 2 < √(fwAbsorbingDisc a b c) ^ 2 := by
      rw [hsq]; unfold fwAbsorbingDisc; nlinarith
    have habs : |a + b - c| < √(fwAbsorbingDisc a b c) := by
      rw [← abs_of_pos hsqrt_pos, ← sq_lt_sq]; exact hlt
    linarith [(abs_lt.mp habs).2]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp only [fwAbsorbingQSD] <;> positivity
  · simp only [Fin.sum_univ_two, fwAbsorbingQSD]
    rw [div_add_div _ _ (by positivity) hden1,
      div_eq_one_iff_eq (mul_ne_zero (by positivity) hden1)]
    linear_combination hsq'

/-- Left eigenvector equation $\phi^* [P] = \lambda^* \phi^*$ for the absorbing QSD. -/
theorem fwAbsorbingQSD_vecMul {a b c : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) :
    fwAbsorbingQSD a b c ᵥ* fwRestrictedMatrix a b c =
      fwAbsorbingLambda a b c • fwAbsorbingQSD a b c := by
  have hdisc := fwAbsorbingDisc_pos ha0 hb0 hc0
  have hsq : √(fwAbsorbingDisc a b c) ^ 2 = fwAbsorbingDisc a b c := Real.sq_sqrt hdisc.le
  have hsq' : √(fwAbsorbingDisc a b c) ^ 2 = 2 * c * (b - a) + (a + b) ^ 2 + c ^ 2 := hsq
  have hsqrt_pos : 0 < √(fwAbsorbingDisc a b c) := Real.sqrt_pos.mpr hdisc
  have hden1 : √(fwAbsorbingDisc a b c) + a + b + c ≠ 0 := by positivity
  ext j
  fin_cases j
  · simp only [vecMul, dotProduct, Fin.sum_univ_two, fwRestrictedMatrix, Matrix.of_apply,
      fwAbsorbingQSD, fwAbsorbingLambda, Pi.smul_apply, smul_eq_mul]
    field_simp [hc0.ne', hden1]
    linear_combination (-√(fwAbsorbingDisc a b c) - a + b - c) * hsq'
  · simp only [vecMul, dotProduct, Fin.sum_univ_two, fwRestrictedMatrix, Matrix.of_apply,
      fwAbsorbingQSD, fwAbsorbingLambda, Pi.smul_apply, smul_eq_mul]
    field_simp [hc0.ne', hden1]
    linear_combination hsq'

private lemma tendsto_exp_neg_mul_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun β : ℝ ↦ Real.exp (-β * δ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun β : ℝ ↦ β * (-δ)) atTop atBot :=
    Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hδ) tendsto_id
  exact (Real.tendsto_exp_atBot.comp h1).congr fun β ↦ by dsimp; ring_nf

/-- **Low-temperature ($\beta \to \infty$) asymptotic equivalence (`\label{sec:1drw}`)**: with
$a(\beta) = e^{-\beta \Delta_1}$, $b(\beta) = e^{-\beta \Delta_2}$, $c(\beta) = e^{-\beta \Delta_3}$
and $0 < \Delta_3 < \Delta_1 < \Delta_2$, as $\beta \to \infty$ the absorbing and non-absorbing
quasi-stationary distributions and spectral gaps are multiplicatively equivalent:
$\lambda^*(\beta) \to 1$, $(1 - \lambda^*(\beta)) / (1 - \lambda_2(\beta)) \to 1$,
$\phi^*_0(\beta) / \varphi_{\star, 0}(\beta) \to 1$, and
$\phi^*_1(\beta) / \varphi_{\star, 1}(\beta) \to 1$. -/
theorem tendsto_fw_absorbing_vs_nonabsorbing {Δ₁ Δ₂ Δ₃ : ℝ}
    (hΔ3 : 0 < Δ₃) (hΔ31 : Δ₃ < Δ₁) (hΔ12 : Δ₁ < Δ₂) :
    let a : ℝ → ℝ := fun β ↦ Real.exp (-β * Δ₁)
    let b : ℝ → ℝ := fun β ↦ Real.exp (-β * Δ₂)
    let c : ℝ → ℝ := fun β ↦ Real.exp (-β * Δ₃)
    let φ₁ : ℝ → ℝ := fun β ↦ (b β + c β) / (a β + b β + c β)
    let φ₂ : ℝ → ℝ := fun β ↦ a β / (a β + b β + c β)
    Tendsto (fun β ↦ fwAbsorbingLambda (a β) (b β) (c β)) atTop (nhds 1) ∧
      Tendsto (fun β ↦ (1 - fwAbsorbingLambda (a β) (b β) (c β)) / (1 - (1 - a β)))
        atTop (nhds 1) ∧
      Tendsto (fun β ↦ fwAbsorbingQSD (a β) (b β) (c β) 0 / φ₁ β) atTop (nhds 1) ∧
      Tendsto (fun β ↦ fwAbsorbingQSD (a β) (b β) (c β) 1 / φ₂ β) atTop (nhds 1) := by
  intro a b c φ₁ φ₂
  have ha_tend : Tendsto a atTop (nhds 0) := tendsto_exp_neg_mul_atTop (by linarith)
  have hb_tend : Tendsto b atTop (nhds 0) := tendsto_exp_neg_mul_atTop (by linarith)
  have hc_tend : Tendsto c atTop (nhds 0) := tendsto_exp_neg_mul_atTop hΔ3
  have hac_eq : (fun β ↦ a β / c β) = fun β ↦ Real.exp (-β * (Δ₁ - Δ₃)) := by
    ext β; dsimp [a, c]; rw [← Real.exp_sub]; ring_nf
  have hbc_eq : (fun β ↦ b β / c β) = fun β ↦ Real.exp (-β * (Δ₂ - Δ₃)) := by
    ext β; dsimp [b, c]; rw [← Real.exp_sub]; ring_nf
  have hac_tend : Tendsto (fun β ↦ a β / c β) atTop (nhds 0) := by
    rw [hac_eq]; exact tendsto_exp_neg_mul_atTop (sub_pos.mpr hΔ31)
  have hbc_tend : Tendsto (fun β ↦ b β / c β) atTop (nhds 0) := by
    rw [hbc_eq]; exact tendsto_exp_neg_mul_atTop (sub_pos.mpr (hΔ31.trans hΔ12))
  have hdisc_div_eq (β : ℝ) :
      fwAbsorbingDisc (a β) (b β) (c β) / c β ^ 2 =
        2 * (b β / c β - a β / c β) + (a β / c β + b β / c β) ^ 2 + 1 := by
    have hc_ne : c β ≠ 0 := (Real.exp_pos _).ne'
    unfold fwAbsorbingDisc
    field_simp [hc_ne]
  have hdisc_div_tend : Tendsto (fun β ↦ fwAbsorbingDisc (a β) (b β) (c β) / c β ^ 2)
      atTop (nhds 1) := by
    simp_rw [hdisc_div_eq]
    have h1 := ((hbc_tend.sub hac_tend).const_mul 2).add ((hac_tend.add hbc_tend).pow 2)
    simpa using h1.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hsqrt_div_eq (β : ℝ) :
      √(fwAbsorbingDisc (a β) (b β) (c β)) / c β =
        √(fwAbsorbingDisc (a β) (b β) (c β) / c β ^ 2) := by
    have hc_pos : 0 < c β := Real.exp_pos _
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hc_pos.le]
  have hsqrt_div_tend : Tendsto (fun β ↦ √(fwAbsorbingDisc (a β) (b β) (c β)) / c β)
      atTop (nhds 1) := by
    simp_rw [hsqrt_div_eq]
    rw [← Real.sqrt_one]
    exact (Real.continuous_sqrt.tendsto 1).comp hdisc_div_tend
  have hsqrt_tend : Tendsto (fun β ↦ √(fwAbsorbingDisc (a β) (b β) (c β))) atTop (nhds 0) := by
    have hmul := hsqrt_div_tend.mul hc_tend
    rw [one_mul] at hmul
    refine hmul.congr fun β ↦ ?_
    exact div_mul_cancel₀ _ (Real.exp_pos _).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := (((hsqrt_tend.sub ha_tend).sub hb_tend).sub hc_tend).add
      (tendsto_const_nhds (x := (2 : ℝ)))
    simpa [fwAbsorbingLambda] using h1.div_const 2
  · have hgap_eq (β : ℝ) :
        (1 - fwAbsorbingLambda (a β) (b β) (c β)) / (1 - (1 - a β)) =
          2 / (√(fwAbsorbingDisc (a β) (b β) (c β)) / c β + a β / c β + b β / c β + 1) := by
      have ha_pos : 0 < a β := Real.exp_pos _
      have hb_pos : 0 < b β := Real.exp_pos _
      have hc_pos : 0 < c β := Real.exp_pos _
      have hdisc := fwAbsorbingDisc_pos ha_pos hb_pos hc_pos
      have hsq : √(fwAbsorbingDisc (a β) (b β) (c β)) ^ 2 = fwAbsorbingDisc (a β) (b β) (c β) :=
        Real.sq_sqrt hdisc.le
      have hsq' : √(fwAbsorbingDisc (a β) (b β) (c β)) ^ 2 =
          2 * c β * (b β - a β) + (a β + b β) ^ 2 + c β ^ 2 := hsq
      have hden : √(fwAbsorbingDisc (a β) (b β) (c β)) / c β +
          a β / c β + b β / c β + 1 ≠ 0 := by positivity
      simp only [fwAbsorbingLambda]
      field_simp [ha_pos.ne', hc_pos.ne', hden]
      linear_combination -hsq'
    simp_rw [hgap_eq]
    have hnum2 : Tendsto (fun _ : ℝ ↦ (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
    have hden_tend : Tendsto (fun β ↦ √(fwAbsorbingDisc (a β) (b β) (c β)) / c β +
        a β / c β + b β / c β + 1) atTop (nhds 2) := by
      have h1 := ((hsqrt_div_tend.add hac_tend).add hbc_tend).add
        (tendsto_const_nhds (x := (1 : ℝ)))
      norm_num at h1; exact h1
    have hdiv := hnum2.div hden_tend two_ne_zero
    rwa [div_self two_ne_zero] at hdiv
  · have h0_eq (β : ℝ) :
        fwAbsorbingQSD (a β) (b β) (c β) 0 / φ₁ β =
          ((√(fwAbsorbingDisc (a β) (b β) (c β)) / c β - a β / c β - b β / c β + 1) / 2) *
            ((a β / c β + b β / c β + 1) / (b β / c β + 1)) := by
      have ha_pos : 0 < a β := Real.exp_pos _
      have hb_pos : 0 < b β := Real.exp_pos _
      have hc_pos : 0 < c β := Real.exp_pos _
      simp only [fwAbsorbingQSD, φ₁]
      field_simp [hc_pos.ne', (by positivity : a β + b β + c β ≠ 0),
        (by positivity : b β + c β ≠ 0)]
    simp_rw [h0_eq]
    have hnum_tend : Tendsto (fun β ↦
        (√(fwAbsorbingDisc (a β) (b β) (c β)) / c β - a β / c β - b β / c β + 1) / 2)
        atTop (nhds 1) := by
      have h1 := (((hsqrt_div_tend.sub hac_tend).sub hbc_tend).add
        (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2
      norm_num at h1; exact h1
    have hrat_tend : Tendsto (fun β ↦ (a β / c β + b β / c β + 1) / (b β / c β + 1))
        atTop (nhds 1) := by
      have htop : Tendsto (fun β ↦ a β / c β + b β / c β + 1) atTop (nhds 1) := by
        have h1 := (hac_tend.add hbc_tend).add (tendsto_const_nhds (x := (1 : ℝ)))
        norm_num at h1; exact h1
      have hbot : Tendsto (fun β ↦ b β / c β + 1) atTop (nhds 1) := by
        have h1 := hbc_tend.add (tendsto_const_nhds (x := (1 : ℝ)))
        norm_num at h1; exact h1
      have hdiv := htop.div hbot one_ne_zero
      rwa [div_one] at hdiv
    have hmul := hnum_tend.mul hrat_tend
    rwa [mul_one] at hmul
  · have h1_eq (β : ℝ) :
        fwAbsorbingQSD (a β) (b β) (c β) 1 / φ₂ β =
          2 * (a β / c β + b β / c β + 1) /
            (√(fwAbsorbingDisc (a β) (b β) (c β)) / c β + a β / c β + b β / c β + 1) := by
      have ha_pos : 0 < a β := Real.exp_pos _
      have hb_pos : 0 < b β := Real.exp_pos _
      have hc_pos : 0 < c β := Real.exp_pos _
      have hden : √(fwAbsorbingDisc (a β) (b β) (c β)) / c β +
          a β / c β + b β / c β + 1 ≠ 0 := by positivity
      have hden' : √(fwAbsorbingDisc (a β) (b β) (c β)) + a β + b β + c β ≠ 0 := by positivity
      simp only [fwAbsorbingQSD, φ₂]
      field_simp [ha_pos.ne', hc_pos.ne', (by positivity : a β + b β + c β ≠ 0), hden, hden']
    simp_rw [h1_eq]
    have htop : Tendsto (fun β ↦ 2 * (a β / c β + b β / c β + 1)) atTop (nhds 2) := by
      have h1 := ((hac_tend.add hbc_tend).add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 2
      norm_num at h1; exact h1
    have hbot : Tendsto (fun β ↦ √(fwAbsorbingDisc (a β) (b β) (c β)) / c β +
        a β / c β + b β / c β + 1) atTop (nhds 2) := by
      have h1 := ((hsqrt_div_tend.add hac_tend).add hbc_tend).add
        (tendsto_const_nhds (x := (1 : ℝ)))
      norm_num at h1; exact h1
    have hdiv := htop.div hbot two_ne_zero
    rwa [div_self two_ne_zero] at hdiv

/-- Genuine-carrier counterexample for unoriented Corollary 2.4 (`\label{coro:simplified}`): on
`fwSymWalkMatrix (1 / 4) (1 / 8) (1 / 2)` with $\alpha = (0, 0, 1)$, the left eigenvector
$\nu_2 = (1, 0, -1)$ has $a_2 = -1/5 < 0$, so the unoriented expression
$\pi + \frac{4}{7}\nu_2 = (5/7, 2/7, 0)$ differs from $\varphi_\star^\alpha = (0, 2/7, 5/7)$. -/
theorem coro_simplified_oriented_counterexample :
    let a : ℝ := 1 / 4
    let b : ℝ := 1 / 8
    let c : ℝ := 1 / 2
    let α : Fin 3 → ℝ := ![0, 0, 1]
    let hP := fwSymWalk_isStochasticMatrix (by norm_num : (0 : ℝ) < a)
      (by norm_num : (0 : ℝ) < b) (by norm_num : (0 : ℝ) < c) (by norm_num : a + b + c < 1)
    let hrev := isReversibleMeasure_fwSymWalkMatrix (by norm_num : c ≠ 0)
    let hπ := fwSymWalk_pos_pi (by norm_num : (0 : ℝ) < a)
      (by norm_num : (0 : ℝ) < b) (by norm_num : (0 : ℝ) < c) (by norm_num : a + b + c < 1)
    fwCoeff2 a b c α = -1 / 5 ∧
      yaglomLimitVec hP hrev hπ α = ![0, 2 / 7, 5 / 7] ∧
      yaglomLimitVec hP hrev hπ α ≠ fwSymPi a b c + (4 / 7 : ℝ) • fwNu2 := by
  intro a b c α hP hrev hπ
  have hα : IsProbDist α := ⟨fun i ↦ by fin_cases i <;> simp [α],
    by simp [α, Fin.sum_univ_three]⟩
  have hne : α ≠ fwSymPi a b c := fun h ↦ by
    have h0 := congrFun h 0
    rw [fwSymPi_eq_div_sum (by norm_num : c ≠ 0)] at h0
    simp [α, a, b, c] at h0; norm_num at h0
  have ha2 : fwCoeff2 a b c α = -1 / 5 := by
    simp [fwCoeff2, fwSymZ, α, a, b, c]; norm_num
  have hyag := (fw_yaglom_case2 (by norm_num : (0 : ℝ) < a) (by norm_num : (0 : ℝ) < b)
    (by norm_num : (0 : ℝ) < c) (by norm_num : a + b + c < 1) hα hne
    (by linarith : fwCoeff2 a b c α < 0)).2.2
  have hyag' : yaglomLimitVec hP hrev hπ α = ![0, 2 / 7, 5 / 7] := by
    convert hyag using 1; ext i; fin_cases i <;> norm_num [a, b, c]
  refine ⟨ha2, hyag', fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  rw [hyag', fwSymPi_eq_div_sum (by norm_num : c ≠ 0)] at h0
  simp [fwNu2, a, b, c] at h0; norm_num at h0

/-- Genuine-carrier counterexample for the $\ell^\alpha$ formulas in Section 4.3 Cases 2, 3, and 4
(`yaglom_arXiv_sep2024.tex` lines 820, 827, and 833): on `fwSymWalkMatrix (1 / 4) (1 / 8) (1 / 2)`,
$\ell^{(0,0,1)} = 7 / 5 \ne 28 / 5$, $\ell^{(1/10, 1/2, 2/5)} = 3 / 10 \ne 1$, and
$\ell^{(1/5, 0, 4/5)} = 1 \ne 4$. -/
theorem fw_case2_case3_ellAlpha_counterexample :
    let a : ℝ := 1 / 4
    let b : ℝ := 1 / 8
    let c : ℝ := 1 / 2
    let α₂ : Fin 3 → ℝ := ![0, 0, 1]
    let α₃ : Fin 3 → ℝ := ![1 / 10, 1 / 2, 2 / 5]
    let α₄ : Fin 3 → ℝ := ![1 / 5, 0, 4 / 5]
    let hP := fwSymWalk_isStochasticMatrix (by norm_num : (0 : ℝ) < a)
      (by norm_num : (0 : ℝ) < b) (by norm_num : (0 : ℝ) < c) (by norm_num : a + b + c < 1)
    let hrev := isReversibleMeasure_fwSymWalkMatrix (by norm_num : c ≠ 0)
    let hπ := fwSymWalk_pos_pi (by norm_num : (0 : ℝ) < a)
      (by norm_num : (0 : ℝ) < b) (by norm_num : (0 : ℝ) < c) (by norm_num : a + b + c < 1)
    ellAlpha hP hrev hπ α₂ = 7 / 5 ∧
      ellAlpha hP hrev hπ α₂ ≠ -fwCoeff2 a b c α₂ * (fwSymZ a b c / (b * c)) ∧
      ellAlpha hP hrev hπ α₃ = 3 / 10 ∧
      ellAlpha hP hrev hπ α₃ ≠ (1 - a / (c * fwSymZ a b c)) * (c * fwSymZ a b c / (b + c)) ∧
      ellAlpha hP hrev hπ α₄ = 1 ∧
      ellAlpha hP hrev hπ α₄ ≠ -fwCoeff3 a b c α₄ * (fwSymZ a b c / (a * c)) := by
  intro a b c α₂ α₃ α₄ hP hrev hπ
  have hα₂ : IsProbDist α₂ := ⟨fun i ↦ by fin_cases i <;> norm_num [α₂],
    by norm_num [α₂, Fin.sum_univ_three]⟩
  have hα₃ : IsProbDist α₃ := ⟨fun i ↦ by fin_cases i <;> norm_num [α₃],
    by norm_num [α₃, Fin.sum_univ_three]⟩
  have hα₄ : IsProbDist α₄ := ⟨fun i ↦ by fin_cases i <;> norm_num [α₄],
    by norm_num [α₄, Fin.sum_univ_three]⟩
  have hne₂ : α₂ ≠ fwSymPi a b c := fun h ↦ by
    have h0 := congrFun h 0
    rw [fwSymPi_eq_div_sum (by norm_num : c ≠ 0)] at h0
    simp [α₂, a, b, c] at h0; norm_num at h0
  have hne₃ : α₃ ≠ fwSymPi a b c := fun h ↦ by
    have h0 := congrFun h 0
    rw [fwSymPi_eq_div_sum (by norm_num : c ≠ 0)] at h0
    simp [α₃, a, b, c] at h0; norm_num at h0
  have hne₄ : α₄ ≠ fwSymPi a b c := fun h ↦ by
    have h0 := congrFun h 0
    rw [fwSymPi_eq_div_sum (by norm_num : c ≠ 0)] at h0
    simp [α₄, a, b, c] at h0; norm_num at h0
  have ha2_₂ : fwCoeff2 a b c α₂ = -1 / 5 := by simp [fwCoeff2, fwSymZ, α₂, a, b, c]; norm_num
  have ha2_₃ : fwCoeff2 a b c α₃ = 0 := by simp [fwCoeff2, fwSymZ, α₃, a, b, c]; norm_num
  have ha3_₃ : fwCoeff3 a b c α₃ = 3 / 14 := by simp [fwCoeff3, fwSymZ, α₃, a, b, c]; norm_num
  have ha2_₄ : fwCoeff2 a b c α₄ = 0 := by simp [fwCoeff2, fwSymZ, α₄, a, b, c]; norm_num
  have ha3_₄ : fwCoeff3 a b c α₄ = -2 / 7 := by simp [fwCoeff3, fwSymZ, α₄, a, b, c]; norm_num
  have hell₂ := (fw_yaglom_case2 (by norm_num : (0 : ℝ) < a) (by norm_num : (0 : ℝ) < b)
    (by norm_num : (0 : ℝ) < c) (by norm_num : a + b + c < 1) hα₂ hne₂
    (by linarith : fwCoeff2 a b c α₂ < 0)).2.1
  have hell₃ := (fw_yaglom_case3 (by norm_num : (0 : ℝ) < a) (by norm_num : (0 : ℝ) < b)
    (by norm_num : (0 : ℝ) < c) (by norm_num : a + b + c < 1) hα₃ hne₃
    ha2_₃ (by linarith : 0 < fwCoeff3 a b c α₃)).2.1
  have hell₄ := (fw_yaglom_case4 (by norm_num : (0 : ℝ) < a) (by norm_num : (0 : ℝ) < b)
    (by norm_num : (0 : ℝ) < c) (by norm_num : a + b + c < 1) hα₄ hne₄
    ha2_₄ (by linarith : fwCoeff3 a b c α₄ < 0)).2.1
  have hell₂' : ellAlpha hP hrev hπ α₂ = 7 / 5 := by
    convert hell₂ using 1; rw [ha2_₂, fwSymZ]; norm_num [a, b, c]
  have hell₃' : ellAlpha hP hrev hπ α₃ = 3 / 10 := by
    convert hell₃ using 1; rw [ha3_₃, fwSymZ]; norm_num [a, b, c]
  have hell₄' : ellAlpha hP hrev hπ α₄ = 1 := by
    convert hell₄ using 1; rw [ha3_₄, fwSymZ]; norm_num [a, b, c]
  refine ⟨hell₂', ?_, hell₃', ?_, hell₄', ?_⟩
  · rw [hell₂', ha2_₂, fwSymZ]; norm_num [a, b, c]
  · rw [hell₃', fwSymZ]; norm_num [a, b, c]
  · rw [hell₄', ha3_₄, fwSymZ]; norm_num [a, b, c]

end FreidlinWentzellWalk

/-! ### 3. Section 6: Projected comparison evolution -/

section ProjectedComparison

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Projection $\bar{\alpha} = \langle \alpha, f_2 \rangle \phi^* +
(1 - \langle \alpha, f_2 \rangle)\pi$ onto the line joining $\pi$ and $\phi^*$
(`\label{eq:beta-1}`). -/
noncomputable def projectedInit (α phiStar pi f2 : S → ℝ) : S → ℝ :=
  (α ⬝ᵥ f2) • phiStar + (1 - α ⬝ᵥ f2) • pi

/-- Exact $t$-step evolution `\eqref{eq:beta-1}` along the line joining $\pi$ and $\phi^*$ when
$\phi^* P = \lambda_2 \phi^* + (1 - \lambda_2)\pi$ and $\pi P = \pi$:
$\mu_t^{\bar{\alpha}} = \lambda_2^t \langle \alpha, f_2 \rangle \phi^* +
(1 - \lambda_2^t \langle \alpha, f_2 \rangle)\pi$. -/
theorem muTime_projectedInit_eq {P : Matrix S S ℝ} {α phiStar pi f2 : S → ℝ} {lam2 : ℝ}
    (hstat : IsStationaryMeasure P pi)
    (hphi : phiStar ᵥ* P = lam2 • phiStar + (1 - lam2) • pi) (t : ℕ) :
    muTime P (projectedInit α phiStar pi f2) t =
      (lam2 ^ t * (α ⬝ᵥ f2)) • phiStar + (1 - lam2 ^ t * (α ⬝ᵥ f2)) • pi := by
  have hphi_pow : phiStar ᵥ* P ^ t = lam2 ^ t • phiStar + (1 - lam2 ^ t) • pi := by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.add_vecMul, Matrix.smul_vecMul,
        Matrix.smul_vecMul, hphi, hstat, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
      congr 2
      ring
  rw [muTime_def, projectedInit, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
    hphi_pow, hstat.pow t, smul_add, smul_smul, add_assoc]
  congr 1
  · congr 1; ring
  · rw [smul_smul, ← add_smul]
    congr 1
    ring

end ProjectedComparison

end Papers.arxiv_2409_19246
