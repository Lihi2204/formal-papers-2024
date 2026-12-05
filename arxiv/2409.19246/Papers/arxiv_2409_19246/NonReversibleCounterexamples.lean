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

/-!
# Non-Reversible Counterexamples: Periodic Asymptotics of Conditional Survival Distributions

Explicit analysis of the two non-reversible ergodic Markov chain counterexamples in Section 5 of
Roberto Fernandez, Francesco Manzo, Matteo Quattropani, and Elisabetta Scoppola,
*Quasi-stationary distributions of non-absorbing Markov chains* (`arXiv:2409.19246v1`,
<https://arxiv.org/abs/2409.19246>):

1. **Three-state circulant non-reversible chain (`\label{suse:cex1}`)**: for $p \in (0, 1]$, the
   doubly stochastic matrix $P = \mathbf{1}\pi^\top + \frac{p}{\sqrt{3}} A$ on `Fin 3` is
   irreducible and non-reversible with uniform stationary distribution $\pi \equiv 1/3$. Starting
   from $\alpha = \delta_0$, the separation distance $s_t^\alpha$ oscillates with period $4$ modulo
   $(p / \sqrt{3})^t$ (`cex1_sepDistAt_mod_four`) and the conditional survival distribution
   $\varphi_t^\alpha$ cycles through four distinct boundary distributions
   $(1/3, 2/3, 0)$, $(0, 1/2, 1/2)$, $(1/3, 0, 2/3)$, and $(1, 0, 0)$ (`cex1_condPhi_mod_four`),
   so the Yaglom limit fails to exist (`cex1_not_tendsto_condPhi`).
2. **Four-state metastable cycle with reset (`\label{suse:cex2}`)**: for $\varepsilon \in (0, 1)$,
   the four-state matrix $P$ cycling $0 \to 1 \to 2 \to 0$ with probability $1 - \varepsilon$ and
   jumping to state $3$ (which resets uniformly on $\{0, 1, 2\}$ with probability $1 - \varepsilon$
   and stays at $3$ with probability $\varepsilon$) is irreducible and non-reversible with
   stationary distribution $\pi = (\frac{1-\varepsilon}{3}, \frac{1-\varepsilon}{3},
   \frac{1-\varepsilon}{3}, \varepsilon)$. Starting from $\alpha = \delta_0$,
   $s_t^\alpha = (1 - \varepsilon)^{t-1}$ for all $t \ge 1$ (`cex2_sepDistAt_eq`),
   $\varphi_t^\alpha$ follows the exact $3$-cycle $(0, 1-\varepsilon, 0, \varepsilon)$,
   $(0, 0, 1-\varepsilon, \varepsilon)$, $(1-\varepsilon, 0, 0, \varepsilon)$ for $t \ge 1$
   (`cex2_condPhi_mod_three`), and the Yaglom limit fails to exist (`cex2_not_tendsto_condPhi`).

## Main declarations

* `Papers.arxiv_2409_19246.cex1Matrix`, `Papers.arxiv_2409_19246.cex1A`,
  `Papers.arxiv_2409_19246.cex1B`, `Papers.arxiv_2409_19246.cex1Pi`,
  `Papers.arxiv_2409_19246.cex1_sepDistAt_mod_four`,
  `Papers.arxiv_2409_19246.cex1_condPhi_mod_four`,
  `Papers.arxiv_2409_19246.cex1_not_tendsto_condPhi`.
* `Papers.arxiv_2409_19246.cex2Matrix`, `Papers.arxiv_2409_19246.cex2Pi`,
  `Papers.arxiv_2409_19246.cex2_sepDistAt_eq`,
  `Papers.arxiv_2409_19246.cex2_condPhi_mod_three`,
  `Papers.arxiv_2409_19246.cex2_condPhi_vecMul`,
  `Papers.arxiv_2409_19246.cex2_not_tendsto_condPhi`.

## Source correspondence

`yaglom_arXiv_sep2024.tex` (`arXiv:2409.19246v1`):
* Section 5.1 (`\label{suse:cex1}`): `cex1Matrix`, `cex1A`, `cex1B`, `cex1Pi`,
  `isStochasticMatrix_cex1Matrix`, `isStationaryMeasure_cex1Matrix`, `isIrreducible_cex1Matrix`,
  `not_isReversibleMeasure_cex1Matrix`, `cex1A_pow_mod_four`, `cex1Matrix_pow`,
  `cex1_sepDistAt_mod_four`, `cex1_phiAffine_mod_four`, `cex1_condPhi_mod_four`,
  `cex1_not_tendsto_condPhi`.
* Section 5.2 (`\label{suse:cex2}`, `\label{eq:ratio-sepa}`): `cex2Matrix`, `cex2Pi`,
  `isStochasticMatrix_cex2Matrix`, `isStationaryMeasure_cex2Matrix`, `isIrreducible_cex2Matrix`,
  `not_isReversibleMeasure_cex2Matrix`, `cex2_muTime_sub_pi`, `cex2_sepDistAt_zero`,
  `cex2_sepDistAt_eq`, `cex2_sepDistAt_ratio`, `cex2_phiAffine_mod_three`,
  `cex2_condPhi_mod_three`, `cex2_condPhi_vecMul`, `cex2_not_tendsto_condPhi`.
-/

@[expose] public section

namespace Papers.arxiv_2409_19246

open ProbabilityTheory MeasureTheory Matrix Filter Finset Real
open scoped BigOperators Matrix ENNReal Topology

/-! ### 1. Section 5.1: Three-state circulant non-reversible chain -/

section ThreeStateNonReversible

/-- Three-state circulant transition matrix
$P = \frac{1}{3}\bigl(\begin{smallmatrix} 1 & 1+p & 1-p \\ 1-p & 1 & 1+p \\ 1+p & 1-p & 1
\end{smallmatrix}\bigr)$ (`\label{suse:cex1}`). -/
noncomputable def cex1Matrix (p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => 1 / 3
    | 0, 1 => (1 + p) / 3
    | 0, 2 => (1 - p) / 3
    | 1, 0 => (1 - p) / 3
    | 1, 1 => 1 / 3
    | 1, 2 => (1 + p) / 3
    | 2, 0 => (1 + p) / 3
    | 2, 1 => (1 - p) / 3
    | 2, 2 => 1 / 3

/-- Skew-symmetric generator matrix
$A = \frac{1}{\sqrt{3}}\bigl(\begin{smallmatrix} 0 & 1 & -1 \\ -1 & 0 & 1 \\ 1 & -1 & 0
\end{smallmatrix}\bigr)$. -/
noncomputable def cex1A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1 / √3
    | 0, 2 => -(1 / √3)
    | 1, 0 => -(1 / √3)
    | 1, 1 => 0
    | 1, 2 => 1 / √3
    | 2, 0 => 1 / √3
    | 2, 1 => -(1 / √3)
    | 2, 2 => 0

/-- Square matrix $B = A^2 = \frac{1}{3}\bigl(\begin{smallmatrix} -2 & 1 & 1 \\ 1 & -2 & 1 \\
1 & 1 & -2 \end{smallmatrix}\bigr)$. -/
noncomputable def cex1B : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if i = j then -(2 / 3 : ℝ) else (1 / 3 : ℝ)

/-- Uniform stationary distribution $\pi \equiv 1/3$ on `Fin 3`. -/
noncomputable def cex1Pi (_ : Fin 3) : ℝ := 1 / 3

/-- Rank-one uniform projection matrix $\mathbf{1}\pi^\top$ on `Fin 3`. -/
noncomputable def cex1UniformMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun _ _ : Fin 3 ↦ (1 / 3 : ℝ)

/-- Dirac distribution $\delta_0$ on `Fin 3`. -/
def diracFinThreeZero : Fin 3 → ℝ := ![1, 0, 0]

lemma isProbDist_cex1Pi : IsProbDist cex1Pi :=
  ⟨fun _ ↦ by norm_num [cex1Pi], by norm_num [Fin.sum_univ_three, cex1Pi]⟩

lemma isProbDist_diracFinThreeZero : IsProbDist diracFinThreeZero :=
  ⟨fun i ↦ by fin_cases i <;> norm_num [diracFinThreeZero],
    by norm_num [Fin.sum_univ_three, diracFinThreeZero]⟩

lemma isStochasticMatrix_cex1Matrix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsStochasticMatrix (cex1Matrix p) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [cex1Matrix, Matrix.of_apply] <;> linarith
  · fin_cases i <;> simp only [Fin.sum_univ_three, cex1Matrix, Matrix.of_apply] <;> ring

lemma isStationaryMeasure_cex1Matrix (p : ℝ) :
    IsStationaryMeasure (cex1Matrix p) cex1Pi := by
  rw [isStationaryMeasure_iff]
  ext j
  fin_cases j <;>
    simp only [vecMul, dotProduct, Fin.sum_univ_three, cex1Matrix, Matrix.of_apply, cex1Pi] <;>
    ring

lemma isIrreducible_cex1Matrix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (cex1Matrix p).IsIrreducible := by
  rw [isIrreducible_iff_exists_pow_pos (isStochasticMatrix_cex1Matrix hp0 hp1).nonneg]
  intro i j
  refine ⟨2, by omega, ?_⟩
  rw [sq]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, cex1Matrix, Matrix.of_apply] <;>
    nlinarith [sq_nonneg p]

/-- For every $p \ne 0$, `cex1Matrix p` is not reversible with respect to `cex1Pi`. -/
theorem not_isReversibleMeasure_cex1Matrix {p : ℝ} (hp : p ≠ 0) :
    ¬ IsReversibleMeasure (cex1Matrix p) cex1Pi := by
  intro hrev
  have h01 := hrev 0 1
  simp only [cex1Pi, cex1Matrix, Matrix.of_apply] at h01
  apply hp
  linarith

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma vec3_apply_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec3_apply_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec3_apply_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

lemma cex1Matrix_eq_add (p : ℝ) :
    cex1Matrix p = cex1UniformMat + (p / √3) • cex1A := by
  have hs3 : (√3 : ℝ) ≠ 0 := by positivity
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  revert i j
  refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    (simp only [cex1Matrix, cex1UniformMat, cex1A, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul];
     field_simp [hs3];
     try rw [hsq];
     ring)

private lemma cex1A_sq : cex1A ^ 2 = cex1B := by
  have hs3 : (√3 : ℝ) ≠ 0 := by positivity
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_three, cex1A, cex1B]) <;>
    field_simp [hs3] <;> rw [hsq] <;> ring

private lemma cex1A_mul_cex1B : cex1A * cex1B = -cex1A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_three, cex1A, cex1B]) <;>
    ring

private lemma cex1B_mul_cex1B : cex1B * cex1B = -cex1B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_three, cex1B]; ring)

/-- Four-periodic power formula for `cex1A` for all $t \ge 1$. -/
theorem cex1A_pow_mod_four : ∀ t : ℕ, 0 < t →
    cex1A ^ t =
      if t % 4 = 1 then cex1A
      else if t % 4 = 2 then cex1B
      else if t % 4 = 3 then -cex1A
      else -cex1B
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simp
  | 2, _ => by simpa using cex1A_sq
  | 3, _ => by
    have h3 : cex1A ^ 3 = cex1A * cex1A ^ 2 := by rw [pow_succ']
    rw [h3, cex1A_sq]
    simpa using cex1A_mul_cex1B
  | 4, _ => by
    have h4 : cex1A ^ 4 = cex1A ^ 2 * cex1A ^ 2 := by rw [← pow_add]
    rw [h4, cex1A_sq]
    simpa using cex1B_mul_cex1B
  | k + 5, _ => by
    have hk : 0 < k + 1 := by omega
    have h4 : cex1A ^ 4 = -cex1B := by
      have h4' : cex1A ^ 4 = cex1A ^ 2 * cex1A ^ 2 := by rw [← pow_add]
      rw [h4', cex1A_sq]
      exact cex1B_mul_cex1B
    rw [show k + 5 = (k + 1) + 4 by omega, pow_add, h4]
    have ih := cex1A_pow_mod_four (k + 1) hk
    have hmod : (k + 5) % 4 = (k + 1) % 4 := by omega
    rw [ih, hmod]
    split_ifs
    · rw [mul_neg, cex1A_mul_cex1B, neg_neg]
    · rw [mul_neg, cex1B_mul_cex1B, neg_neg]
    · rw [neg_mul, mul_neg, neg_neg, cex1A_mul_cex1B]
    · rw [neg_mul, mul_neg, neg_neg, cex1B_mul_cex1B]

private lemma cex1UniformMat_sq : cex1UniformMat * cex1UniformMat = cex1UniformMat := by
  ext i j
  revert i j
  refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_three, cex1UniformMat, Matrix.of_apply]; ring)

private lemma cex1UniformMat_mul_cex1A : cex1UniformMat * cex1A = 0 := by
  ext i j
  revert i j
  refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_three, cex1UniformMat, cex1A, Matrix.of_apply,
      Matrix.zero_apply]; ring)

private lemma cex1A_mul_cex1UniformMat : cex1A * cex1UniformMat = 0 := by
  ext i j
  revert i j
  refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_three, cex1UniformMat, cex1A, Matrix.of_apply,
      Matrix.zero_apply]; ring)

/-- Exact $t$-step transition matrix formula $P^t = \mathbf{1}\pi^\top + (p / \sqrt{3})^t A^t$
for all $t \ge 1$. -/
theorem cex1Matrix_pow (p : ℝ) : ∀ t : ℕ, 0 < t →
    cex1Matrix p ^ t = cex1UniformMat + (p / √3) ^ t • cex1A ^ t
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simpa using cex1Matrix_eq_add p
  | k + 2, _ => by
    have hk : 0 < k + 1 := by omega
    have hpow0 : cex1A ^ (k + 1) * cex1UniformMat = 0 := by
      rw [pow_succ, Matrix.mul_assoc, cex1A_mul_cex1UniformMat, mul_zero]
    rw [pow_succ, cex1Matrix_pow p (k + 1) hk, cex1Matrix_eq_add p, add_mul, mul_add, mul_add,
      cex1UniformMat_sq, Matrix.mul_smul, cex1UniformMat_mul_cex1A, smul_zero, add_zero,
      Matrix.smul_mul, hpow0, smul_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ, ← pow_succ]

/-- Exact separation distance $s_t^{\delta_0}$ modulo $4$ for `cex1Matrix p` (`\label{suse:cex1}`).
-/
theorem cex1_sepDistAt_mod_four {p : ℝ} (hp : 0 < p) {t : ℕ} (ht : 0 < t) :
    sepDistAt (cex1Matrix p) cex1Pi diracFinThreeZero t =
      if t % 4 = 1 then √3 * (p / √3) ^ t
      else if t % 4 = 2 then 2 * (p / √3) ^ t
      else if t % 4 = 3 then √3 * (p / √3) ^ t
      else (p / √3) ^ t := by
  have hs3 : (√3 : ℝ) ≠ 0 := by positivity
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow_pos : 0 < (p / √3) ^ t := by positivity
  have hs3_pow_pos : 0 < √3 * (p / √3) ^ t := by positivity
  have hinv3 : (1 / √3 : ℝ) / (1 / 3) = √3 := by
    field_simp [hs3]; linarith [hsq]
  have hpos_term :
      1 - (1 / 3 + (p / √3) ^ t * (1 / √3)) / (1 / 3) = -(√3 * (p / √3) ^ t) := by
    have h1' : (1 / 3 + (p / √3) ^ t * (1 / √3)) / (1 / 3) =
        1 + (p / √3) ^ t * ((1 / √3) / (1 / 3)) := by ring
    rw [h1', hinv3]; ring
  have hneg_term :
      1 - (1 / 3 + (p / √3) ^ t * -(1 / √3)) / (1 / 3) = √3 * (p / √3) ^ t := by
    have h1' : (1 / 3 + (p / √3) ^ t * -(1 / √3)) / (1 / 3) =
        1 - (p / √3) ^ t * ((1 / √3) / (1 / 3)) := by ring
    rw [h1', hinv3]; ring
  have hmu (y : Fin 3) :
      muTime (cex1Matrix p) diracFinThreeZero t y =
        1 / 3 + (p / √3) ^ t * (cex1A ^ t) 0 y := by
    rw [muTime_apply, cex1Matrix_pow p t ht]
    simp only [vecMul, dotProduct, Fin.sum_univ_three, diracFinThreeZero,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two, one_mul, zero_mul, add_zero,
      Matrix.add_apply, Matrix.smul_apply, cex1UniformMat, Matrix.of_apply, smul_eq_mul]
  rw [sepDistAt_apply]
  simp_rw [← muTime_apply, hmu, cex1Pi, cex1A_pow_mod_four t ht]
  split_ifs with h1 h2 h3
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun y _ ↦ ?_
      fin_cases y
      · simp only [cex1A, Matrix.of_apply, mul_zero, add_zero,
          div_self (by norm_num : (1 / 3 : ℝ) ≠ 0), sub_self]
        positivity
      · simp only [cex1A, Matrix.of_apply]
        rw [hpos_term]; linarith
      · simp only [cex1A, Matrix.of_apply]
        rw [hneg_term]
    · have hval : √3 * (p / √3) ^ t =
          1 - (1 / 3 + (p / √3) ^ t * cex1A 0 2) / (1 / 3) := by
        simp only [cex1A, Matrix.of_apply]; exact hneg_term.symm
      conv_lhs => rw [hval]
      exact Finset.le_sup' (fun x : Fin 3 ↦ 1 - (1 / 3 + (p / √3) ^ t * cex1A 0 x) / (1 / 3))
        (Finset.mem_univ 2)
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun y _ ↦ ?_
      fin_cases y <;> (simp [cex1B]; linarith)
    · have hval : 2 * (p / √3) ^ t =
          1 - (1 / 3 + (p / √3) ^ t * cex1B 0 0) / (1 / 3) := by
        simp [cex1B]; ring
      conv_lhs => rw [hval]
      exact Finset.le_sup' (fun x : Fin 3 ↦ 1 - (1 / 3 + (p / √3) ^ t * cex1B 0 x) / (1 / 3))
        (Finset.mem_univ 0)
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun y _ ↦ ?_
      fin_cases y
      · simp only [Matrix.neg_apply, cex1A, Matrix.of_apply, neg_zero, mul_zero, add_zero,
          div_self (by norm_num : (1 / 3 : ℝ) ≠ 0), sub_self]
        positivity
      · simp only [Matrix.neg_apply, cex1A, Matrix.of_apply]
        rw [hneg_term]
      · simp only [Matrix.neg_apply, cex1A, Matrix.of_apply, neg_neg]
        rw [hpos_term]; linarith
    · have hval : √3 * (p / √3) ^ t =
          1 - (1 / 3 + (p / √3) ^ t * (-cex1A) 0 1) / (1 / 3) := by
        simp only [Matrix.neg_apply, cex1A, Matrix.of_apply]; exact hneg_term.symm
      conv_lhs => rw [hval]
      exact Finset.le_sup' (fun x : Fin 3 ↦ 1 - (1 / 3 + (p / √3) ^ t * (-cex1A) 0 x) / (1 / 3))
        (Finset.mem_univ 1)
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun y _ ↦ ?_
      fin_cases y <;> (simp [cex1B]; linarith)
    · have hval : (p / √3) ^ t =
          1 - (1 / 3 + (p / √3) ^ t * (-cex1B) 0 1) / (1 / 3) := by
        simp [cex1B]; ring
      conv_lhs => rw [hval]
      exact Finset.le_sup' (fun x : Fin 3 ↦ 1 - (1 / 3 + (p / √3) ^ t * (-cex1B) 0 x) / (1 / 3))
        (Finset.mem_univ 1)

/-- Exact $4$-periodic orbit of `phiAffine` for `cex1Matrix p` started at $\delta_0$ ($t \ge 1$).
-/
theorem cex1_phiAffine_mod_four {p : ℝ} (hp : 0 < p) {t : ℕ} (ht : 0 < t) :
    phiAffine (cex1Matrix p) cex1Pi diracFinThreeZero t =
      if t % 4 = 1 then ![1 / 3, 2 / 3, 0]
      else if t % 4 = 2 then ![0, 1 / 2, 1 / 2]
      else if t % 4 = 3 then ![1 / 3, 0, 2 / 3]
      else ![1, 0, 0] := by
  have hs3 : (√3 : ℝ) ≠ 0 := by positivity
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow_pos : 0 < (p / √3) ^ t := by positivity
  have hs_eq := cex1_sepDistAt_mod_four hp ht
  have hs_pos : 0 < sepDistAt (cex1Matrix p) cex1Pi diracFinThreeZero t := by
    rw [hs_eq]; split_ifs <;> positivity
  have hmu (y : Fin 3) :
      muTime (cex1Matrix p) diracFinThreeZero t y =
        1 / 3 + (p / √3) ^ t * (cex1A ^ t) 0 y := by
    rw [muTime_apply, cex1Matrix_pow p t ht]
    simp only [vecMul, dotProduct, Fin.sum_univ_three, diracFinThreeZero,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two, one_mul, zero_mul, add_zero,
      Matrix.add_apply, Matrix.smul_apply, cex1UniformMat, Matrix.of_apply, smul_eq_mul]
  rw [phiAffine_eq_of_pos hs_pos, hs_eq]
  ext y
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hmu, cex1Pi,
    cex1A_pow_mod_four t ht]
  split_ifs with h1 h2 h3
  · fin_cases y
    · simp [cex1A]
    · simp [cex1A]; field_simp [hs3, hpow_pos.ne']; rw [hsq]; ring
    · simp [cex1A]; field_simp [hs3, hpow_pos.ne']; rw [hsq]; ring
  · fin_cases y <;> (simp [cex1B]; field_simp [hpow_pos.ne']; ring)
  · fin_cases y
    · simp [cex1A]
    · simp [cex1A]; field_simp [hs3, hpow_pos.ne']; rw [hsq]; ring
    · simp [cex1A]; field_simp [hs3, hpow_pos.ne']; rw [hsq]; ring
  · fin_cases y <;> (simp [cex1B]; field_simp [hpow_pos.ne']; ring)

/-- Exact $4$-periodic orbit of the conditional survival law $\varphi_t^{\delta_0}$ for any
inclusive sharp strong stationary time $\tau$ on `cex1Matrix p` (`\label{suse:cex1}`). -/
theorem cex1_condPhi_mod_four {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {X : ℕ → Ω → Fin 3} {τ : Ω → WithTop ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hτ : IsSharpStrongStationaryTime Q X isProbDist_cex1Pi.toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) =
      (((isStochasticMatrix_cex1Matrix hp0.le hp1).pow t).vecMul_isProbDist
        isProbDist_diracFinThreeZero).toPMF.toMeasure)
    {t : ℕ} (ht : 0 < t) :
    condPhi Q X τ t =
      if t % 4 = 1 then ![1 / 3, 2 / 3, 0]
      else if t % 4 = 2 then ![0, 1 / 2, 1 / 2]
      else if t % 4 = 3 then ![1 / 3, 0, 2 / 3]
      else ![1, 0, 0] := by
  have hs_pos : 0 < sepDistAt (cex1Matrix p) cex1Pi diracFinThreeZero t := by
    rw [cex1_sepDistAt_mod_four hp0 ht]; split_ifs <;> positivity
  rw [condPhi_eq_phiAffine Q (isStochasticMatrix_cex1Matrix hp0.le hp1)
    isProbDist_diracFinThreeZero isProbDist_cex1Pi (fun _ ↦ by norm_num [cex1Pi])
    hτ hX_law hs_pos, cex1_phiAffine_mod_four hp0 ht]

/-- **Non-existence of the Yaglom limit (`\label{suse:cex1}`)**: for any $p \in (0, 1]$ and any
inclusive sharp strong stationary time $\tau$, $\lim_{t \to \infty} \varphi_t^{\delta_0}$ does not
exist. -/
theorem cex1_not_tendsto_condPhi {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {X : ℕ → Ω → Fin 3} {τ : Ω → WithTop ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hτ : IsSharpStrongStationaryTime Q X isProbDist_cex1Pi.toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) =
      (((isStochasticMatrix_cex1Matrix hp0.le hp1).pow t).vecMul_isProbDist
        isProbDist_diracFinThreeZero).toPMF.toMeasure) :
    ¬ ∃ φ_star : Fin 3 → ℝ, Tendsto (condPhi Q X τ) atTop (nhds φ_star) := by
  rintro ⟨φ_star, hlim⟩
  have hlim0 := (continuous_apply (0 : Fin 3)).continuousAt.tendsto.comp hlim
  have hsub1 : Tendsto (fun k : ℕ ↦ condPhi Q X τ (4 * k + 1) 0) atTop (nhds (φ_star 0)) :=
    hlim0.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hsub2 : Tendsto (fun k : ℕ ↦ condPhi Q X τ (4 * k + 2) 0) atTop (nhds (φ_star 0)) :=
    hlim0.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hc1 : (fun k : ℕ ↦ condPhi Q X τ (4 * k + 1) 0) = fun _ ↦ (1 / 3 : ℝ) := by
    ext k
    rw [cex1_condPhi_mod_four Q hp0 hp1 hτ hX_law (by omega)]
    have hm : (4 * k + 1) % 4 = 1 := by omega
    simp [hm]
  have hc2 : (fun k : ℕ ↦ condPhi Q X τ (4 * k + 2) 0) = fun _ ↦ (0 : ℝ) := by
    ext k
    rw [cex1_condPhi_mod_four Q hp0 hp1 hτ hX_law (by omega)]
    have hm : (4 * k + 2) % 4 = 2 := by omega
    simp [hm]
  rw [hc1] at hsub1
  rw [hc2] at hsub2
  have h1 : φ_star 0 = 1 / 3 := tendsto_nhds_unique hsub1 tendsto_const_nhds
  have h2 : φ_star 0 = 0 := tendsto_nhds_unique hsub2 tendsto_const_nhds
  linarith

end ThreeStateNonReversible

/-! ### 2. Section 5.2: Four-state non-reversible metastable system -/

section FourStateNonReversible

/-- Four-state non-reversible metastable transition matrix (`\label{suse:cex2}`):
$0 \to 1 \to 2 \to 0$ with probability $1 - \varepsilon$, jump to state $3$ with probability
$\varepsilon$, and from state $3$ jump uniformly to $\{0, 1, 2\}$ with probability
$(1 - \varepsilon)/3$ or remain at $3$ with probability $\varepsilon$. -/
noncomputable def cex2Matrix (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1 - ε
    | 0, 2 => 0
    | 0, 3 => ε
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => 1 - ε
    | 1, 3 => ε
    | 2, 0 => 1 - ε
    | 2, 1 => 0
    | 2, 2 => 0
    | 2, 3 => ε
    | 3, 0 => (1 - ε) / 3
    | 3, 1 => (1 - ε) / 3
    | 3, 2 => (1 - ε) / 3
    | 3, 3 => ε

/-- Stationary distribution $\pi = \bigl(\frac{1-\varepsilon}{3}, \frac{1-\varepsilon}{3},
\frac{1-\varepsilon}{3}, \varepsilon\bigr)$ on `Fin 4`. -/
noncomputable def cex2Pi (ε : ℝ) (i : Fin 4) : ℝ :=
  match i with
  | 0 => (1 - ε) / 3
  | 1 => (1 - ε) / 3
  | 2 => (1 - ε) / 3
  | 3 => ε

/-- Dirac distribution $\delta_0$ on `Fin 4`. -/
def diracFinFourZero : Fin 4 → ℝ := ![1, 0, 0, 0]

lemma isProbDist_cex2Pi {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : IsProbDist (cex2Pi ε) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp only [cex2Pi] <;> linarith
  · simp only [Fin.sum_univ_four, cex2Pi]; ring

lemma isProbDist_diracFinFourZero : IsProbDist diracFinFourZero :=
  ⟨fun i ↦ by fin_cases i <;> norm_num [diracFinFourZero],
    by norm_num [Fin.sum_univ_four, diracFinFourZero]⟩

lemma isStochasticMatrix_cex2Matrix {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsStochasticMatrix (cex2Matrix ε) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [cex2Matrix, Matrix.of_apply] <;> linarith
  · fin_cases i <;> simp only [Fin.sum_univ_four, cex2Matrix, Matrix.of_apply] <;> ring

lemma isStationaryMeasure_cex2Matrix (ε : ℝ) :
    IsStationaryMeasure (cex2Matrix ε) (cex2Pi ε) := by
  rw [isStationaryMeasure_iff]
  ext j
  fin_cases j <;>
    simp only [vecMul, dotProduct, Fin.sum_univ_four, cex2Matrix, Matrix.of_apply, cex2Pi] <;>
    ring

lemma isIrreducible_cex2Matrix {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (cex2Matrix ε).IsIrreducible := by
  rw [isIrreducible_iff_exists_pow_pos (isStochasticMatrix_cex2Matrix hε0.le hε1.le).nonneg]
  intro i j
  refine ⟨2, by omega, ?_⟩
  rw [sq]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, cex2Matrix, Matrix.of_apply] <;>
    nlinarith [mul_pos hε0 (sub_pos.mpr hε1), sq_nonneg (1 - ε)]

/-- For every $\varepsilon \in (0, 1)$, `cex2Matrix ε` is not reversible with respect to
`cex2Pi ε`. -/
theorem not_isReversibleMeasure_cex2Matrix {ε : ℝ} (hε1 : ε < 1) :
    ¬ IsReversibleMeasure (cex2Matrix ε) (cex2Pi ε) := by
  intro hrev
  have h01 := hrev 0 1
  simp only [cex2Pi, cex2Matrix, Matrix.of_apply, mul_zero] at h01
  have hpos : 0 < (1 - ε) / 3 * (1 - ε) := by nlinarith
  linarith

/-- Three-periodic deviation mode $u_{r \bmod 3}$ on `Fin 4`. -/
noncomputable def cex2Mode (r : ℕ) : Fin 4 → ℝ :=
  if r % 3 = 1 then ![-1 / 3, 2 / 3, -1 / 3, 0]
  else if r % 3 = 2 then ![-1 / 3, -1 / 3, 2 / 3, 0]
  else ![2 / 3, -1 / 3, -1 / 3, 0]

private lemma cex2Mode_vecMul (ε : ℝ) (r : ℕ) :
    cex2Mode r ᵥ* cex2Matrix ε = (1 - ε) • cex2Mode (r + 1) := by
  have hmod : (r % 3 = 1 ∧ (r + 1) % 3 = 2) ∨
      (r % 3 = 2 ∧ (r + 1) % 3 = 0) ∨
      (r % 3 = 0 ∧ (r + 1) % 3 = 1) := by omega
  rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    (ext j; fin_cases j <;>
      (simp [cex2Mode, h1, h2, vecMul, dotProduct, Fin.sum_univ_four, cex2Matrix]; ring))

/-- Exact $t$-step deviation $\mu_t^{\delta_0} - \pi = (1 - \varepsilon)^t u_{t \bmod 3}$ for all
$t \ge 1$ on `cex2Matrix ε`. -/
theorem cex2_muTime_sub_pi (ε : ℝ) : ∀ t : ℕ, 0 < t →
    muTime (cex2Matrix ε) diracFinFourZero t - cex2Pi ε =
      (1 - ε) ^ t • cex2Mode t
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by
    ext j
    fin_cases j <;>
      (simp [muTime_apply, vecMul, dotProduct, Fin.sum_univ_four,
        diracFinFourZero, cex2Matrix, cex2Pi, cex2Mode]) <;>
      ring
  | k + 2, _ => by
    have hk : 0 < k + 1 := by omega
    rw [muTime_succ,
      show muTime (cex2Matrix ε) diracFinFourZero (k + 1) =
        (muTime (cex2Matrix ε) diracFinFourZero (k + 1) - cex2Pi ε) + cex2Pi ε by abel,
      Matrix.add_vecMul, isStationaryMeasure_cex2Matrix ε, add_sub_cancel_right,
      cex2_muTime_sub_pi ε (k + 1) hk, Matrix.smul_vecMul, cex2Mode_vecMul ε (k + 1),
      smul_smul, ← pow_succ]

/-- At $t = 0$, $s_0^{\delta_0} = 1$ on `cex2Matrix ε`. -/
theorem cex2_sepDistAt_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    sepDistAt (cex2Matrix ε) (cex2Pi ε) diracFinFourZero 0 = 1 := by
  have _ := hε0
  rw [sepDistAt_zero, discreteSepDist_apply]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun y _ ↦ ?_
    fin_cases y
    · simp [diracFinFourZero, cex2Pi]
      have hpos : 0 < (1 - ε) / 3 := by linarith
      have hdiv : 0 ≤ 1 / ((1 - ε) / 3) := by positivity
      linarith
    · simp [diracFinFourZero]
    · simp [diracFinFourZero]
    · simp [diracFinFourZero]
  · have hval : (1 : ℝ) = 1 - diracFinFourZero 1 / cex2Pi ε 1 := by
      simp [diracFinFourZero]
    conv_lhs => rw [hval]
    exact Finset.le_sup' (fun y : Fin 4 ↦ 1 - diracFinFourZero y / cex2Pi ε y) (Finset.mem_univ 1)

/-- Exact separation distance $s_t^{\delta_0} = (1 - \varepsilon)^{t - 1}$ for all $t \ge 1$ on
`cex2Matrix ε` (`\label{suse:cex2}`). -/
theorem cex2_sepDistAt_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {t : ℕ} (ht : 0 < t) :
    sepDistAt (cex2Matrix ε) (cex2Pi ε) diracFinFourZero t = (1 - ε) ^ (t - 1) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hpow_pos : 0 < (1 - ε) ^ (t - 1) := pow_pos h1ε (t - 1)
  have hmu (y : Fin 4) :
      muTime (cex2Matrix ε) diracFinFourZero t y =
        cex2Pi ε y + (1 - ε) ^ t * cex2Mode t y := by
    have h := congrFun (cex2_muTime_sub_pi ε t ht) y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    linarith
  have ht_split : (1 - ε) ^ t = (1 - ε) ^ (t - 1) * (1 - ε) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
  have hdiv_abc (m : ℝ) :
      1 - ((1 - ε) / 3 + (1 - ε) ^ t * m) / ((1 - ε) / 3) = -3 * m * (1 - ε) ^ (t - 1) := by
    rw [ht_split]; field_simp [h1ε.ne']; ring
  have hdiv_d : 1 - (ε + (1 - ε) ^ t * 0) / ε = 0 := by
    simp [div_self hε0.ne']
  rw [sepDistAt_apply]
  simp_rw [← muTime_apply, hmu]
  by_cases h1 : t % 3 = 1
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun y _ ↦ ?_
      fin_cases y
      · simp only [cex2Pi, cex2Mode, h1, ↓reduceIte]
        rw [hdiv_abc]; simp; linarith
      · simp only [cex2Pi, cex2Mode, h1, ↓reduceIte]
        rw [hdiv_abc]; simp; linarith
      · simp only [cex2Pi, cex2Mode, h1, ↓reduceIte]
        rw [hdiv_abc]; simp; linarith
      · have hm3 : (![-1 / 3, 2 / 3, -1 / 3, 0] : Fin 4 → ℝ) ⟨3, by omega⟩ = 0 := rfl
        simp only [cex2Pi, cex2Mode, h1, ↓reduceIte, hm3]
        rw [hdiv_d]; linarith
    · have hval : (1 - ε) ^ (t - 1) =
          1 - (cex2Pi ε 0 + (1 - ε) ^ t * cex2Mode t 0) / cex2Pi ε 0 := by
        simp only [cex2Pi, cex2Mode, h1, ↓reduceIte, Matrix.cons_val_zero]
        rw [hdiv_abc]; ring
      conv_lhs => rw [hval]
      exact Finset.le_sup'
        (fun x : Fin 4 ↦ 1 - (cex2Pi ε x + (1 - ε) ^ t * cex2Mode t x) / cex2Pi ε x)
        (Finset.mem_univ 0)
  · by_cases h2 : t % 3 = 2
    · refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun y _ ↦ ?_
        fin_cases y
        · simp only [cex2Pi, cex2Mode, h2, ↓reduceIte]
          rw [hdiv_abc]; simp; linarith
        · simp only [cex2Pi, cex2Mode, h2, ↓reduceIte]
          rw [hdiv_abc]; simp; linarith
        · simp only [cex2Pi, cex2Mode, h2, ↓reduceIte]
          rw [hdiv_abc]; simp; linarith
        · have hm3 : (![-1 / 3, -1 / 3, 2 / 3, 0] : Fin 4 → ℝ) ⟨3, by omega⟩ = 0 := rfl
          simp only [cex2Pi, cex2Mode, h2, Nat.reduceEqDiff, ↓reduceIte, hm3]
          rw [hdiv_d]; linarith
      · have hval : (1 - ε) ^ (t - 1) =
            1 - (cex2Pi ε 0 + (1 - ε) ^ t * cex2Mode t 0) / cex2Pi ε 0 := by
          simp only [cex2Pi, cex2Mode, h2, Nat.reduceEqDiff, ↓reduceIte, Matrix.cons_val_zero]
          rw [hdiv_abc]; ring
        conv_lhs => rw [hval]
        exact Finset.le_sup'
          (fun x : Fin 4 ↦ 1 - (cex2Pi ε x + (1 - ε) ^ t * cex2Mode t x) / cex2Pi ε x)
          (Finset.mem_univ 0)
    · refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun y _ ↦ ?_
        fin_cases y
        · simp only [cex2Pi, cex2Mode, h1, h2, ↓reduceIte]
          rw [hdiv_abc]; simp; linarith
        · simp only [cex2Pi, cex2Mode, h1, h2, ↓reduceIte]
          rw [hdiv_abc]; simp; linarith
        · simp only [cex2Pi, cex2Mode, h1, h2, ↓reduceIte]
          rw [hdiv_abc]; simp; linarith
        · have hm3 : (![2 / 3, -1 / 3, -1 / 3, 0] : Fin 4 → ℝ) ⟨3, by omega⟩ = 0 := rfl
          simp only [cex2Pi, cex2Mode, h1, h2, ↓reduceIte, hm3]
          rw [hdiv_d]; linarith
      · have hval : (1 - ε) ^ (t - 1) =
            1 - (cex2Pi ε 1 + (1 - ε) ^ t * cex2Mode t 1) / cex2Pi ε 1 := by
          simp only [cex2Pi, cex2Mode, h1, h2, ↓reduceIte, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          rw [hdiv_abc]; ring
        conv_lhs => rw [hval]
        exact Finset.le_sup'
          (fun x : Fin 4 ↦ 1 - (cex2Pi ε x + (1 - ε) ^ t * cex2Mode t x) / cex2Pi ε x)
          (Finset.mem_univ 1)

/-- Constant survival ratio `\eqref{eq:ratio-sepa}`: $s_{t+1}^{\delta_0} / s_t^{\delta_0} =
1 - \varepsilon$ for all $t \ge 1$. -/
theorem cex2_sepDistAt_ratio {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {t : ℕ} (ht : 0 < t) :
    sepDistAt (cex2Matrix ε) (cex2Pi ε) diracFinFourZero (t + 1) /
      sepDistAt (cex2Matrix ε) (cex2Pi ε) diracFinFourZero t = 1 - ε := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  rw [cex2_sepDistAt_eq hε0 hε1 (by omega), cex2_sepDistAt_eq hε0 hε1 ht,
    show t + 1 - 1 = (t - 1) + 1 by omega, pow_succ]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ h1ε.ne')

/-- Exact $3$-periodic orbit of `phiAffine` for `cex2Matrix ε` started at $\delta_0$ ($t \ge 1$).
-/
theorem cex2_phiAffine_mod_three {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {t : ℕ} (ht : 0 < t) :
    phiAffine (cex2Matrix ε) (cex2Pi ε) diracFinFourZero t =
      if t % 3 = 1 then ![0, 1 - ε, 0, ε]
      else if t % 3 = 2 then ![0, 0, 1 - ε, ε]
      else ![1 - ε, 0, 0, ε] := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hpow_pos : 0 < (1 - ε) ^ (t - 1) := pow_pos h1ε (t - 1)
  have hs_eq := cex2_sepDistAt_eq hε0 hε1 ht
  have hs_pos : 0 < sepDistAt (cex2Matrix ε) (cex2Pi ε) diracFinFourZero t := by
    rw [hs_eq]; exact hpow_pos
  have ht_split : (1 - ε) ^ t = (1 - ε) ^ (t - 1) * (1 - ε) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
  rw [phiAffine_eq_of_pos hs_pos, hs_eq, cex2_muTime_sub_pi ε t ht, smul_smul, one_div,
    ht_split, inv_mul_cancel_left₀ hpow_pos.ne']
  ext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cex2Pi, cex2Mode]
  split_ifs with h1 h2
  · fin_cases y <;> simp <;> ring
  · fin_cases y <;> simp <;> ring
  · fin_cases y <;> simp <;> ring

/-- Exact $3$-periodic orbit of the conditional survival law $\varphi_t^{\delta_0}$ for any
inclusive sharp strong stationary time $\tau$ on `cex2Matrix ε` (`\label{suse:cex2}`). -/
theorem cex2_condPhi_mod_three {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {X : ℕ → Ω → Fin 4} {τ : Ω → WithTop ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hτ : IsSharpStrongStationaryTime Q X (isProbDist_cex2Pi hε0 hε1).toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) =
      (((isStochasticMatrix_cex2Matrix hε0.le hε1.le).pow t).vecMul_isProbDist
        isProbDist_diracFinFourZero).toPMF.toMeasure)
    {t : ℕ} (ht : 0 < t) :
    condPhi Q X τ t =
      if t % 3 = 1 then ![0, 1 - ε, 0, ε]
      else if t % 3 = 2 then ![0, 0, 1 - ε, ε]
      else ![1 - ε, 0, 0, ε] := by
  have hs_pos : 0 < sepDistAt (cex2Matrix ε) (cex2Pi ε) diracFinFourZero t := by
    rw [cex2_sepDistAt_eq hε0 hε1 ht]; exact pow_pos (sub_pos.mpr hε1) (t - 1)
  have hπ_pos : ∀ y : Fin 4, 0 < cex2Pi ε y := fun y ↦ by
    fin_cases y <;> simp only [cex2Pi] <;> linarith
  rw [condPhi_eq_phiAffine Q (isStochasticMatrix_cex2Matrix hε0.le hε1.le)
    isProbDist_diracFinFourZero (isProbDist_cex2Pi hε0 hε1) hπ_pos hτ hX_law hs_pos,
    cex2_phiAffine_mod_three hε0 hε1 ht]

/-- One-step pushforward identity
$\varphi_t^{\delta_0} P = (1 - \varepsilon)\varphi_{t+1}^{\delta_0} + \varepsilon \pi$ for all
$t \ge 1$ on `cex2Matrix ε` (`\label{suse:cex2}`). -/
theorem cex2_condPhi_vecMul {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {X : ℕ → Ω → Fin 4} {τ : Ω → WithTop ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hτ : IsSharpStrongStationaryTime Q X (isProbDist_cex2Pi hε0 hε1).toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) =
      (((isStochasticMatrix_cex2Matrix hε0.le hε1.le).pow t).vecMul_isProbDist
        isProbDist_diracFinFourZero).toPMF.toMeasure)
    {t : ℕ} (ht : 0 < t) :
    condPhi Q X τ t ᵥ* cex2Matrix ε =
      (1 - ε) • condPhi Q X τ (t + 1) + ε • cex2Pi ε := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hπ_pos : ∀ y : Fin 4, 0 < cex2Pi ε y := fun y ↦ by
    fin_cases y <;> simp only [cex2Pi] <;> linarith
  have hs_succ : 0 < sepDistAt (cex2Matrix ε) (cex2Pi ε) diracFinFourZero (t + 1) := by
    rw [cex2_sepDistAt_eq hε0 hε1 (by omega)]; exact pow_pos h1ε t
  have hrec := condPhi_succ_eq Q (isStochasticMatrix_cex2Matrix hε0.le hε1.le)
    (isStationaryMeasure_cex2Matrix ε) isProbDist_diracFinFourZero
    (isProbDist_cex2Pi hε0 hε1) hπ_pos hτ hX_law hs_succ
  have hratio_inv :
      sepDistAt (cex2Matrix ε) (cex2Pi ε) diracFinFourZero t /
        sepDistAt (cex2Matrix ε) (cex2Pi ε) diracFinFourZero (t + 1) = 1 / (1 - ε) := by
    rw [← inv_div, cex2_sepDistAt_ratio hε0 hε1 ht, one_div]
  rw [hratio_inv] at hrec
  ext y
  have hy := congrFun hrec y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
  calc (condPhi Q X τ t ᵥ* cex2Matrix ε) y
      = (1 - ε) * ((1 / (1 - ε)) * (condPhi Q X τ t ᵥ* cex2Matrix ε) y +
          (1 - 1 / (1 - ε)) * cex2Pi ε y) + ε * cex2Pi ε y := by
        field_simp [h1ε.ne']; ring
    _ = (1 - ε) * condPhi Q X τ (t + 1) y + ε * cex2Pi ε y := by rw [← hy]

/-- **Non-existence of the Yaglom limit (`\label{suse:cex2}`)**: for any $\varepsilon \in (0, 1)$
and any inclusive sharp strong stationary time $\tau$, $\lim_{t \to \infty} \varphi_t^{\delta_0}$
does not exist. -/
theorem cex2_not_tendsto_condPhi {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {X : ℕ → Ω → Fin 4} {τ : Ω → WithTop ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hτ : IsSharpStrongStationaryTime Q X (isProbDist_cex2Pi hε0 hε1).toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) =
      (((isStochasticMatrix_cex2Matrix hε0.le hε1.le).pow t).vecMul_isProbDist
        isProbDist_diracFinFourZero).toPMF.toMeasure) :
    ¬ ∃ φ_star : Fin 4 → ℝ, Tendsto (condPhi Q X τ) atTop (nhds φ_star) := by
  rintro ⟨φ_star, hlim⟩
  have hlim0 := (continuous_apply (0 : Fin 4)).continuousAt.tendsto.comp hlim
  have hsub1 : Tendsto (fun k : ℕ ↦ condPhi Q X τ (3 * k + 1) 0) atTop (nhds (φ_star 0)) :=
    hlim0.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hsub3 : Tendsto (fun k : ℕ ↦ condPhi Q X τ (3 * k + 3) 0) atTop (nhds (φ_star 0)) :=
    hlim0.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hc1 : (fun k : ℕ ↦ condPhi Q X τ (3 * k + 1) 0) = fun _ ↦ (0 : ℝ) := by
    ext k
    rw [cex2_condPhi_mod_three Q hε0 hε1 hτ hX_law (by omega)]
    have hm : (3 * k + 1) % 3 = 1 := by omega
    simp [hm]
  have hc3 : (fun k : ℕ ↦ condPhi Q X τ (3 * k + 3) 0) = fun _ ↦ (1 - ε : ℝ) := by
    ext k
    rw [cex2_condPhi_mod_three Q hε0 hε1 hτ hX_law (by omega)]
    have hm : (3 * k + 3) % 3 = 0 := by omega
    simp [hm]
  rw [hc1] at hsub1
  rw [hc3] at hsub3
  have h1 : φ_star 0 = 0 := tendsto_nhds_unique hsub1 tendsto_const_nhds
  have h3 : φ_star 0 = 1 - ε := tendsto_nhds_unique hsub3 tendsto_const_nhds
  linarith

end FourStateNonReversible

end Papers.arxiv_2409_19246
