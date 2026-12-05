module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Adaptive Optimization
   for Stochastic Renewal Systems", arXiv:2401.07170 (v1), https://arxiv.org/abs/2401.07170.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07170.Algorithm

/-!
# Deterministic Queue, Lyapunov Drift, and Pushback Analysis (`arXiv:2401.07170v1`)

This module establishes the deterministic sample-path bounds on the virtual queues $Q[k]$ and
$J[k]$, one-step Lyapunov drift $\Delta[k]$, strongly convex pushback inequality for $\gamma[k]$,
sample-path drift-plus-penalty bound, and uniform deterministic upper bound
$0 \le J[k] \le v(\beta_1 + \beta_2)$ of Sections III-C, III-D, III-G, and IV-A of
`arXiv:2401.07170v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_07170.vecPen_sub_queueIndicator_le_virtualQueueQ_succ_sub`,
  `Papers.arxiv_2401_07170.windowAvg_vecPen_sub_queueIndicator_le`,
  `Papers.arxiv_2401_07170.windowAvg_vecDur_sub_inv_gamma_le`: deterministic virtual queue
  sample-path window-average bounds (`\label{lem:vq-bounds}`, `\eqref{eq:vq1}`–`\eqref{eq:vq2}`).
* `Papers.arxiv_2401_07170.norm_virtualQueueQ_succ_sq_le`,
  `Papers.arxiv_2401_07170.virtualQueueJ_succ_sq_le`,
  `Papers.arxiv_2401_07170.lyapunovDrift_le`,
  `Papers.arxiv_2401_07170.lyapunovDrift_sub_mul_vecRew_le`: one-step quadratic queue bounds,
  Lyapunov drift inequality (`\eqref{eq:Delta}`), and drift-plus-penalty bound
  (`\eqref{eq:DPP-explain}`).
* `Papers.arxiv_2401_07170.algGamma_pushback_div_le`,
  `Papers.arxiv_2401_07170.alg_drift_plus_penalty_le`: normalized strongly convex pushback
  inequality (`\eqref{eq:major}`) and sample-path drift-plus-penalty bound
  (`\eqref{eq:goalRHS3}`).
* `Papers.arxiv_2401_07170.constBeta1_nonneg`, `Papers.arxiv_2401_07170.constBeta2_nonneg`,
  `Papers.arxiv_2401_07170.algJ_le_of_algJ_le_beta1`,
  `Papers.arxiv_2401_07170.algGamma_le_of_beta1_le_algJ`,
  `Papers.arxiv_2401_07170.algJ_le_mul_beta`, `Papers.arxiv_2401_07170.algJ_mem_Icc`,
  `Papers.arxiv_2401_07170.lyapunovL_alg_le`: uniform deterministic bound on $J[k]$
  (`\eqref{eq:J-bound}`) and resulting uniform bound on $L[k]$.

## Source correspondence

* Section III-C Lemma 2 (`\label{lem:vq-bounds}`, `\eqref{eq:vq1}`–`\eqref{eq:vq2}`,
  `\eqref{eq:first-claim}`, `\eqref{eq:jt-bound}`), lines 398–432 of `adaptive-renewals-v11.tex`.
* Section III-D–III-E Lemma 3 (`\label{eq:Delta}`, `\eqref{eq:LDa}`–`\eqref{eq:LDb}`,
  `\eqref{eq:DPP-explain}`) and `\eqref{eq:q-implies}`, lines 444–483 and 954–956.
* Section III-G (`\eqref{eq:analysis1}`, `\eqref{eq:major}`) and Lemma 4,
  lines 515–584.
* Section IV-A Lemma 6 (`\label{eq:J-bound}`, `\eqref{eq:theta1}`–`\eqref{eq:m}`), lines 641–700.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2401_07170

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

/-! ### Internal arithmetic and boundedness helpers -/

private theorem sum_Ico_succ_sub (f : ℕ → ℝ) (k₀ m : ℕ) :
    (∑ k ∈ Finset.Ico k₀ (k₀ + m), (f (k + 1) - f k)) = f (k₀ + m) - f k₀ := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]; ring

private theorem inv_mem_Icc_of_gamma_mem_Icc {tMin tMax γ : ℝ}
    (htMin : 0 < tMin) (ht : tMin ≤ tMax)
    (hγ : γ ∈ Set.Icc (gammaMin tMax) (gammaMax tMin)) :
    1 / γ ∈ Set.Icc tMin tMax := by
  have hγMin_pos : 0 < gammaMin tMax := gammaMin_pos (lt_of_lt_of_le htMin ht)
  have hγ_pos : 0 < γ := lt_of_lt_of_le hγMin_pos hγ.1
  refine ⟨?_, ?_⟩
  · have hle := one_div_le_one_div_of_le hγ_pos hγ.2
    rwa [gammaMax_def, one_div_one_div] at hle
  · have hle := one_div_le_one_div_of_le hγMin_pos hγ.1
    rwa [gammaMin_def, one_div_one_div] at hle

private theorem abs_sub_inv_gamma_le {tMin tMax t γ : ℝ}
    (htMin : 0 < tMin) (ht : tMin ≤ tMax) (ht_mem : t ∈ Set.Icc tMin tMax)
    (hγ : γ ∈ Set.Icc (gammaMin tMax) (gammaMax tMin)) :
    |t - 1 / γ| ≤ tMax - tMin := by
  have hinv := inv_mem_Icc_of_gamma_mem_Icc htMin ht hγ
  exact abs_le.mpr ⟨by linarith [ht_mem.1, hinv.2], by linarith [ht_mem.2, hinv.1]⟩

private theorem cast_intCeil_eq_cast_natCeil {x : ℝ} (hx : 0 ≤ x) :
    (⌈x⌉ : ℝ) = (⌈x⌉₊ : ℝ) := by
  have h0 : 0 ≤ ⌈x⌉ := Int.ceil_nonneg hx
  have h1 : ⌈x⌉ ≤ (⌈x⌉₊ : ℤ) := Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil x)
  have h2 : ⌈x⌉₊ ≤ ⌈x⌉.toNat := Nat.ceil_le.mpr <| by
    have hcast : (⌈x⌉.toNat : ℝ) = (⌈x⌉ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
    exact hcast ▸ Int.le_ceil x
  have h2' : (⌈x⌉₊ : ℤ) ≤ ⌈x⌉ := (Int.ofNat_le.mpr h2).trans_eq (Int.toNat_of_nonneg h0)
  exact_mod_cast le_antisymm h1 h2'

/-- Any row vector in `rowSet (a k)` of a bounded task sequence satisfies the row boundedness
conditions at task `k ≥ 1`. -/
theorem isBoundedTaskRow_of_mem_rowSet {n : ℕ} {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ}
    {a : ℕ → TaskMatrix n} (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    {k : ℕ} (hk : 1 ≤ k) {w : EuclideanSpace ℝ (Fin (n + 2))} (hw : w ∈ rowSet (a k)) :
    IsBoundedTaskRow tMin tMax rMax c yMin yMax w := by
  obtain ⟨r, rfl⟩ := (mem_rowSet_iff _ _).mp hw
  exact (isBoundedTaskMatrix_iff.mp ((isBoundedTaskSeq_iff.mp ha).2 k hk)) r

/-- The decision vector selected by the adaptive algorithm at task `k ≥ 1` satisfies the row
boundedness conditions along any bounded task sequence. -/
theorem isBoundedTaskRow_algDecision {n : ℕ} {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ}
    (v α : ℝ) (q : EuclideanSpace ℝ (Fin n)) {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a) {k : ℕ} (hk : 1 ≤ k) :
    IsBoundedTaskRow tMin tMax rMax c yMin yMax (algDecision tMin tMax v α q a k) :=
  isBoundedTaskRow_of_mem_rowSet ha hk (algDecision_mem_rowSet tMin tMax v α q a k)

/-- Coordinate interval membership $Q_i[k] \in [0, q_i v]$ for the adaptive algorithm's virtual
queue process. -/
theorem algQ_mem_Icc {n : ℕ} (tMin tMax : ℝ) {v : ℝ} (α : ℝ) {q : EuclideanSpace ℝ (Fin n)}
    (a : ℕ → TaskMatrix n) {i : Fin n} (hqi : 0 ≤ q i * v) (k : ℕ) :
    algQ tMin tMax v α q a k i ∈ Set.Icc 0 (q i * v) :=
  algQ_eq_virtualQueueQ tMin tMax v α q a k ▸ virtualQueueQ_mem_Icc _ hqi k

/-- Euclidean norm bound $\|Q[k]\| \le v \|q\|$ for the adaptive algorithm's virtual queue. -/
theorem norm_algQ_le {n : ℕ} (tMin tMax : ℝ) {v : ℝ} (α : ℝ) {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 ≤ v) (hq : ∀ i : Fin n, 0 ≤ q i) (a : ℕ → TaskMatrix n) (k : ℕ) :
    ‖algQ tMin tMax v α q a k‖ ≤ v * ‖q‖ :=
  algQ_eq_virtualQueueQ tMin tMax v α q a k ▸ norm_virtualQueueQ_le hv hq _ k

/-- Nonnegativity $0 \le J[k]$ of the adaptive algorithm's virtual queue $J[k]$. -/
theorem algJ_nonneg {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) :
    0 ≤ algJ tMin tMax v α q a k :=
  algJ_eq_virtualQueueJ tMin tMax v α q a k ▸ virtualQueueJ_nonneg _ _ k

/-- One-step increment lower bound $T[k] - 1 / \gamma[k] \le J[k+1] - J[k]$ for the adaptive
algorithm at task $k \ge 1$. -/
theorem sub_le_algJ_succ_sub {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) {k : ℕ} (hk : 1 ≤ k) :
    vecDur (algDecision tMin tMax v α q a k) - 1 / algGamma tMin tMax v α q a k ≤
      algJ tMin tMax v α q a (k + 1) - algJ tMin tMax v α q a k := by
  rw [algJ_eq_virtualQueueJ tMin tMax v α q a (k + 1),
    algJ_eq_virtualQueueJ tMin tMax v α q a k]
  exact sub_le_virtualQueueJ_succ_sub _ _ hk

/-! ### Virtual queue sample-path bounds (Section III-C) -/

/-- One-step virtual queue bound $Y_i[k] - 1_i[k] y_{i,\max} \le Q_i[k+1] - Q_i[k]$ for any
decision sequence with $Y_i[k] \le y_{i,\max}$ and $k \ge 1$. -/
theorem vecPen_sub_queueIndicator_le_virtualQueueQ_succ_sub {n : ℕ} {v : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {yMax : Fin n → ℝ}
    {dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))} {i : Fin n} {k : ℕ}
    (hv : 0 ≤ v) (hqi : 0 ≤ q i) (hyMax : 0 ≤ yMax i) (hk : 1 ≤ k)
    (hY : vecPen (dec k) i ≤ yMax i) :
    vecPen (dec k) i - queueIndicator v q yMax (virtualQueueQ v q dec) i k * yMax i ≤
      virtualQueueQ v q dec (k + 1) i - virtualQueueQ v q dec k i := by
  have hqiv : 0 ≤ q i * v := mul_nonneg hqi hv
  have hQmem := virtualQueueQ_mem_Icc dec hqiv k
  rw [virtualQueueQ_succ_apply v q dec hk i, projInterval_def, queueIndicator_def]
  rcases lt_or_ge (q i * v) (virtualQueueQ v q dec k i + vecPen (dec k) i) with hcase1 | hcase2
  · rw [min_eq_left hcase1.le, max_eq_right hqiv]
    split_ifs with hgt
    · linarith [hQmem.2]
    · linarith
  · rw [min_eq_right hcase2]
    have hmax := le_max_right 0 (virtualQueueQ v q dec k i + vecPen (dec k) i)
    split_ifs <;> linarith

/-- Window-average bound $\frac{1}{m} \sum_{k=k_0}^{k_0+m-1} (Y_i[k] - 1_i[k] y_{i,\max}) \le
\frac{q_i v}{m}$ over $m \ge 1$ consecutive tasks starting at $k_0 \ge 1$. -/
theorem windowAvg_vecPen_sub_queueIndicator_le {n : ℕ} {v : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {yMax : Fin n → ℝ}
    {dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))} {i : Fin n} {k₀ m : ℕ}
    (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m) (hv : 0 ≤ v) (hqi : 0 ≤ q i) (hyMax : 0 ≤ yMax i)
    (hY : ∀ k ∈ Finset.Ico k₀ (k₀ + m), vecPen (dec k) i ≤ yMax i) :
    windowAvg (fun k ↦ vecPen (dec k) i -
      queueIndicator v q yMax (virtualQueueQ v q dec) i k * yMax i) k₀ m ≤
      q i * v / m := by
  have hqiv : 0 ≤ q i * v := mul_nonneg hqi hv
  have hsum : (∑ k ∈ Finset.Ico k₀ (k₀ + m),
      (vecPen (dec k) i - queueIndicator v q yMax (virtualQueueQ v q dec) i k * yMax i)) ≤
      q i * v := by
    calc
      _ ≤ ∑ k ∈ Finset.Ico k₀ (k₀ + m),
            (virtualQueueQ v q dec (k + 1) i - virtualQueueQ v q dec k i) :=
        Finset.sum_le_sum fun k hk ↦ vecPen_sub_queueIndicator_le_virtualQueueQ_succ_sub
          hv hqi hyMax (le_trans hk₀ (Finset.mem_Ico.mp hk).1) (hY k hk)
      _ = virtualQueueQ v q dec (k₀ + m) i - virtualQueueQ v q dec k₀ i :=
        sum_Ico_succ_sub (fun k ↦ virtualQueueQ v q dec k i) k₀ m
      _ ≤ q i * v := by
        linarith [(virtualQueueQ_mem_Icc dec hqiv (k₀ + m)).2,
          (virtualQueueQ_mem_Icc dec hqiv k₀).1]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [windowAvg_def, smul_eq_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)

/-- Algorithm specialization of the virtual queue $Q_i[k]$ window-average bound over $m \ge 1$
consecutive tasks starting at $k_0 \ge 1$. -/
theorem windowAvg_alg_vecPen_sub_queueIndicator_le {n : ℕ}
    {tMin tMax rMax c v : ℝ} (α : ℝ) {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {a : ℕ → TaskMatrix n} (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    {k₀ m : ℕ} {i : Fin n} (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m) (hv : 0 ≤ v) (hqi : 0 ≤ q i) :
    windowAvg (fun k ↦ vecPen (algDecision tMin tMax v α q a k) i -
      queueIndicator v q yMax (algQ tMin tMax v α q a) i k * yMax i) k₀ m ≤
      q i * v / m := by
  rw [funext (algQ_eq_virtualQueueQ tMin tMax v α q a)]
  rcases isBoundConstants_iff.mp (isBoundedTaskSeq_iff.mp ha).1 with ⟨_, _, _, _, _, hyMax⟩
  refine windowAvg_vecPen_sub_queueIndicator_le hk₀ hm hv hqi (hyMax i) fun k hk ↦ ?_
  have hk1 : 1 ≤ k := le_trans hk₀ (Finset.mem_Ico.mp hk).1
  exact ((isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision v α q ha hk1)).2.2.2.2.2 i).2

/-- Window-average bound $\frac{1}{m} \sum_{k=k_0}^{k_0+m-1} (T[k] - 1 / \gamma[k]) \le
\frac{J[k_0+m]}{m}$ over $m \ge 1$ consecutive tasks starting at $k_0 \ge 1$. -/
theorem windowAvg_vecDur_sub_inv_gamma_le {n : ℕ}
    (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ) {k₀ m : ℕ}
    (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m) :
    windowAvg (fun k ↦ vecDur (dec k) - 1 / γ k) k₀ m ≤ virtualQueueJ dec γ (k₀ + m) / m := by
  have hsum : (∑ k ∈ Finset.Ico k₀ (k₀ + m), (vecDur (dec k) - 1 / γ k)) ≤
      virtualQueueJ dec γ (k₀ + m) := by
    calc
      _ ≤ ∑ k ∈ Finset.Ico k₀ (k₀ + m), (virtualQueueJ dec γ (k + 1) - virtualQueueJ dec γ k) :=
        Finset.sum_le_sum fun k hk ↦
          sub_le_virtualQueueJ_succ_sub dec γ (le_trans hk₀ (Finset.mem_Ico.mp hk).1)
      _ = virtualQueueJ dec γ (k₀ + m) - virtualQueueJ dec γ k₀ :=
        sum_Ico_succ_sub (virtualQueueJ dec γ) k₀ m
      _ ≤ virtualQueueJ dec γ (k₀ + m) := by linarith [virtualQueueJ_nonneg dec γ k₀]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [windowAvg_def, smul_eq_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)

/-- Algorithm specialization of the virtual queue $J[k]$ window-average bound over $m \ge 1$
consecutive tasks starting at $k_0 \ge 1$. -/
theorem windowAvg_alg_vecDur_sub_inv_algGamma_le {n : ℕ}
    (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n)) (a : ℕ → TaskMatrix n)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m) :
    windowAvg (fun k ↦ vecDur (algDecision tMin tMax v α q a k) -
      1 / algGamma tMin tMax v α q a k) k₀ m ≤
      algJ tMin tMax v α q a (k₀ + m) / m := by
  rw [algJ_eq_virtualQueueJ]
  exact windowAvg_vecDur_sub_inv_gamma_le _ _ hk₀ hm

/-! ### One-step quadratic bounds and Lyapunov drift (Section III-D–III-E) -/

/-- One-step squared Euclidean norm bound $\|Q[k+1]\|^2 \le \|Q[k]\|^2 + c^2 + 2 \langle Q[k],
Y[k] \rangle$ under $\|Y[k]\| \le c$ and $k \ge 1$. -/
theorem norm_virtualQueueQ_succ_sq_le {n : ℕ} {v c : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    {dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))} {k : ℕ}
    (hv : 0 ≤ v) (hq : ∀ i : Fin n, 0 ≤ q i) (hY : ‖vecPen (dec k)‖ ≤ c) (hk : 1 ≤ k) :
    ‖virtualQueueQ v q dec (k + 1)‖ ^ 2 ≤
      ‖virtualQueueQ v q dec k‖ ^ 2 + c ^ 2 +
        2 * ⟪virtualQueueQ v q dec k, vecPen (dec k)⟫ := by
  have hproj_sq :
      ‖virtualQueueQ v q dec (k + 1)‖ ^ 2 ≤
        ‖virtualQueueQ v q dec k + vecPen (dec k)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    rw [virtualQueueQ_succ_apply v q dec hk i]
    exact sq_projInterval_zero_le (mul_nonneg (hq i) hv)
      (virtualQueueQ v q dec k i + vecPen (dec k) i)
  have hY_sq : ‖vecPen (dec k)‖ ^ 2 ≤ c ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (vecPen (dec k))]) hY
  rw [norm_add_sq_real] at hproj_sq
  linarith

/-- Algorithm specialization of the one-step squared Euclidean norm bound for `algQ`. -/
theorem norm_algQ_succ_sq_le {n : ℕ} {tMin tMax rMax c v : ℝ} (α : ℝ)
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ} {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    (hv : 0 ≤ v) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k) :
    ‖algQ tMin tMax v α q a (k + 1)‖ ^ 2 ≤
      ‖algQ tMin tMax v α q a k‖ ^ 2 + c ^ 2 +
        2 * ⟪algQ tMin tMax v α q a k, vecPen (algDecision tMin tMax v α q a k)⟫ := by
  rw [algQ_eq_virtualQueueQ tMin tMax v α q a (k + 1),
    algQ_eq_virtualQueueQ tMin tMax v α q a k]
  exact norm_virtualQueueQ_succ_sq_le hv hq
    (isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision v α q ha hk)).2.2.2.2.1 hk

/-- One-step quadratic bound $\frac{1}{2} J[k+1]^2 \le \frac{1}{2} J[k]^2 +
\frac{1}{2}(T[k] - 1 / \gamma[k])^2 + J[k](T[k] - 1 / \gamma[k])$ for $k \ge 1$. -/
theorem virtualQueueJ_succ_sq_le {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2)))
    (γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2) * (virtualQueueJ dec γ (k + 1)) ^ 2 ≤
      (1 / 2) * (virtualQueueJ dec γ k) ^ 2 +
        (1 / 2) * (vecDur (dec k) - 1 / γ k) ^ 2 +
        virtualQueueJ dec γ k * (vecDur (dec k) - 1 / γ k) := by
  rw [virtualQueueJ_succ dec γ hk]
  set z : ℝ := virtualQueueJ dec γ k + vecDur (dec k) - 1 / γ k
  have hz_sq : (max z 0) ^ 2 ≤ z ^ 2 := by
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz]; nlinarith
    · rw [max_eq_left hz]
  have hid : (1 / 2) * z ^ 2 = (1 / 2) * (virtualQueueJ dec γ k) ^ 2 +
      (1 / 2) * (vecDur (dec k) - 1 / γ k) ^ 2 +
      virtualQueueJ dec γ k * (vecDur (dec k) - 1 / γ k) := by simp only [z]; ring
  linarith

/-- One-step Lyapunov drift upper bound $\Delta[k] \le b + J[k](T[k] - 1 / \gamma[k]) +
\langle Q[k], Y[k] \rangle$ for bounded decisions and $\gamma[k] \in [\gamma_{\min},
\gamma_{\max}]$ at task $k \ge 1$. -/
theorem lyapunovDrift_le {n : ℕ} {tMin tMax rMax c v : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))} {γ : ℕ → ℝ} {k : ℕ}
    (hc : IsBoundConstants tMin tMax rMax c yMin yMax)
    (hv : 0 ≤ v) (hq : ∀ i : Fin n, 0 ≤ q i) (hk : 1 ≤ k)
    (hrow : IsBoundedTaskRow tMin tMax rMax c yMin yMax (dec k))
    (hγ : γ k ∈ Set.Icc (gammaMin tMax) (gammaMax tMin)) :
    lyapunovDrift (virtualQueueQ v q dec) (virtualQueueJ dec γ) k ≤
      driftConstB tMin tMax c +
        virtualQueueJ dec γ k * (vecDur (dec k) - 1 / γ k) +
        ⟪virtualQueueQ v q dec k, vecPen (dec k)⟫ := by
  rcases isBoundConstants_iff.mp hc with ⟨htMin, ht, _, _, _, _⟩
  rcases isBoundedTaskRow_iff.mp hrow with ⟨hd1, hd2, _, _, hY, _⟩
  have hQ := norm_virtualQueueQ_succ_sq_le hv hq hY hk
  have hJ := virtualQueueJ_succ_sq_le dec γ hk
  have habs := abs_sub_inv_gamma_le htMin ht ⟨hd1, hd2⟩ hγ
  have hdur_sq : (vecDur (dec k) - 1 / γ k) ^ 2 ≤ (tMax - tMin) ^ 2 := by
    rw [← sq_abs (vecDur (dec k) - 1 / γ k)]
    exact sq_le_sq' (by linarith [abs_nonneg (vecDur (dec k) - 1 / γ k)]) habs
  rw [lyapunovDrift_def, lyapunovL_def, lyapunovL_def, driftConstB_def]
  linarith

/-- Algorithm specialization of the one-step Lyapunov drift upper bound at task $k \ge 1$. -/
theorem lyapunovDrift_alg_le {n : ℕ} {tMin tMax rMax c v : ℝ} (α : ℝ)
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ} {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    (hv : 0 ≤ v) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k) :
    lyapunovDrift (algQ tMin tMax v α q a) (algJ tMin tMax v α q a) k ≤
      driftConstB tMin tMax c +
        algJ tMin tMax v α q a k *
          (vecDur (algDecision tMin tMax v α q a k) - 1 / algGamma tMin tMax v α q a k) +
        ⟪algQ tMin tMax v α q a k, vecPen (algDecision tMin tMax v α q a k)⟫ := by
  rw [funext (algQ_eq_virtualQueueQ tMin tMax v α q a),
    funext (algJ_eq_virtualQueueJ tMin tMax v α q a)]
  have hc := (isBoundedTaskSeq_iff.mp ha).1
  rcases isBoundConstants_iff.mp hc with ⟨htMin, ht, _, _, _, _⟩
  exact lyapunovDrift_le hc hv hq hk (isBoundedTaskRow_algDecision v α q ha hk)
    (algGamma_mem_Icc htMin ht v α q a k)

/-- Drift-plus-penalty upper bound $\Delta[k] - v R[k] \le b - v R[k] + J[k](T[k] - 1 / \gamma[k])
+ \langle Q[k], Y[k] \rangle$ for bounded decisions at task $k \ge 1$. -/
theorem lyapunovDrift_sub_mul_vecRew_le {n : ℕ} {tMin tMax rMax c v : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))} {γ : ℕ → ℝ} {k : ℕ}
    (hc : IsBoundConstants tMin tMax rMax c yMin yMax)
    (hv : 0 ≤ v) (hq : ∀ i : Fin n, 0 ≤ q i) (hk : 1 ≤ k)
    (hrow : IsBoundedTaskRow tMin tMax rMax c yMin yMax (dec k))
    (hγ : γ k ∈ Set.Icc (gammaMin tMax) (gammaMax tMin)) :
    lyapunovDrift (virtualQueueQ v q dec) (virtualQueueJ dec γ) k - v * vecRew (dec k) ≤
      driftConstB tMin tMax c - v * vecRew (dec k) +
        virtualQueueJ dec γ k * (vecDur (dec k) - 1 / γ k) +
        ⟪virtualQueueQ v q dec k, vecPen (dec k)⟫ := by
  linarith [lyapunovDrift_le hc hv hq hk hrow hγ]

/-! ### Strongly convex pushback and sample-path drift-plus-penalty bound (Section III-G) -/

private theorem pushback_div_lhs (γk γPrev α v s : ℝ) (hne : γPrev ≠ 0) :
    (γk * s + (γPrev * α * v ^ 2 / 2) * (γk - γPrev) ^ 2) / γPrev =
      (γk / γPrev) * s + (α * v ^ 2 / 2) * (γk - γPrev) ^ 2 := by
  field_simp [hne]

private theorem pushback_div_rhs (γStar γPrev γk α v s : ℝ) (hne : γPrev ≠ 0) :
    (γStar * s + (γPrev * α * v ^ 2 / 2) * (γStar - γPrev) ^ 2 -
        (γPrev * α * v ^ 2 / 2) * (γStar - γk) ^ 2) / γPrev =
      (γStar / γPrev) * s + (α * v ^ 2 / 2) * (γStar - γPrev) ^ 2 -
        (α * v ^ 2 / 2) * (γStar - γk) ^ 2 := by
  field_simp [hne]

/-- Normalized strongly convex pushback inequality comparing the algorithm's choices of row
$(T[k], R[k], Y[k])$ and $\gamma[k]$ against any alternative row $w^* \in \mathrm{Row}(a[k])$ and
any $\gamma^* \in [\gamma_{\min}, \gamma_{\max}]$ at task $k \ge 1$. -/
theorem algGamma_pushback_div_le {n : ℕ} {tMin tMax rMax c v α : ℝ}
    (q : EuclideanSpace ℝ (Fin n)) {yMin yMax : Fin n → ℝ} {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    (hv : 0 < v) (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hwStar : wStar ∈ rowSet (a k))
    {γStar : ℝ} (hγStar : γStar ∈ Set.Icc (gammaMin tMax) (gammaMax tMin)) :
    (algGamma tMin tMax v α q a k / algGamma tMin tMax v α q a (k - 1)) *
        rowScore v (algQ tMin tMax v α q a k) (algJ tMin tMax v α q a k)
          (algDecision tMin tMax v α q a k) +
      (α * v ^ 2 / 2) *
        (algGamma tMin tMax v α q a k - algGamma tMin tMax v α q a (k - 1)) ^ 2 ≤
      (γStar / algGamma tMin tMax v α q a (k - 1)) *
          rowScore v (algQ tMin tMax v α q a k) (algJ tMin tMax v α q a k) wStar +
        (α * v ^ 2 / 2) * (γStar - algGamma tMin tMax v α q a (k - 1)) ^ 2 -
        (α * v ^ 2 / 2) * (γStar - algGamma tMin tMax v α q a k) ^ 2 := by
  rcases isBoundConstants_iff.mp (isBoundedTaskSeq_iff.mp ha).1 with ⟨htMin, ht, _, _, _, _⟩
  have hγMin_pos : 0 < gammaMin tMax := gammaMin_pos (lt_of_lt_of_le htMin ht)
  set Qk := algQ tMin tMax v α q a k
  set Jk := algJ tMin tMax v α q a k
  set γPrev := algGamma tMin tMax v α q a (k - 1)
  set γk := algGamma tMin tMax v α q a k
  set wk := algDecision tMin tMax v α q a k
  have hγPrev_pos : 0 < γPrev :=
    lt_of_lt_of_le hγMin_pos (algGamma_mem_Icc htMin ht v α q a (k - 1)).1
  have hγStar_pos : 0 < γStar := lt_of_lt_of_le hγMin_pos hγStar.1
  have hpush := gammaQuadObj_pushback (Q := Qk) (J := Jk) (γPrev := γPrev) (w := wk)
    htMin ht hv hα hγPrev_pos hγStar
  rw [← algGamma_step tMin tMax v α q a hk, gammaQuadObj_def, gammaQuadObj_def] at hpush
  have hrow : γStar * rowScore v Qk Jk wk ≤ γStar * rowScore v Qk Jk wStar :=
    mul_le_mul_of_nonneg_left (rowScore_algDecision_le tMin tMax v α q a k hwStar) hγStar_pos.le
  have hcomb : γk * rowScore v Qk Jk wk + (γPrev * α * v ^ 2 / 2) * (γk - γPrev) ^ 2 ≤
      γStar * rowScore v Qk Jk wStar + (γPrev * α * v ^ 2 / 2) * (γStar - γPrev) ^ 2 -
        (γPrev * α * v ^ 2 / 2) * (γStar - γk) ^ 2 := by linarith
  have hdiv := div_le_div_of_nonneg_right hcomb hγPrev_pos.le
  rwa [pushback_div_lhs γk γPrev α v (rowScore v Qk Jk wk) hγPrev_pos.ne',
    pushback_div_rhs γStar γPrev γk α v (rowScore v Qk Jk wStar) hγPrev_pos.ne'] at hdiv

private theorem ratio_rowScore_sub_div (γ γPrev v R J T IP : ℝ)
    (h1 : γPrev ≠ 0) (h2 : γ ≠ 0) :
    (γ / γPrev) * (-v * R + J * T + IP) - J / γPrev =
      (γ / γPrev) * (-v * R + J * (T - 1 / γ) + IP) := by
  field_simp [h1, h2]; ring

private theorem complete_sq_gamma_bound (γk γPrev α v D : ℝ)
    (h1 : γPrev ≠ 0) (hα : 0 < α) (hv : 0 < v) :
    D - D ^ 2 / (2 * γPrev ^ 2 * α * v ^ 2) ≤
      (γk / γPrev) * D + (α * v ^ 2 / 2) * (γk - γPrev) ^ 2 := by
  have hpos : 0 ≤ (α * v ^ 2 * (γk - γPrev) + D / γPrev) ^ 2 / (2 * α * v ^ 2) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hid : (γk / γPrev) * D + (α * v ^ 2 / 2) * (γk - γPrev) ^ 2 -
      (D - D ^ 2 / (2 * γPrev ^ 2 * α * v ^ 2)) =
      (α * v ^ 2 * (γk - γPrev) + D / γPrev) ^ 2 / (2 * α * v ^ 2) := by
    have h2 : α ≠ 0 := hα.ne'
    have h3 : v ≠ 0 := hv.ne'
    field_simp [h1, h2, h3]; ring
  linarith

/-- Deterministic sample-path drift-plus-penalty bound comparing $\Delta[k] - v R[k]$ under the
adaptive algorithm against any alternative row $w^* \in \mathrm{Row}(a[k])$ and any
$\gamma^* \in [\gamma_{\min}, \gamma_{\max}]$ at task $k \ge 1$. -/
theorem alg_drift_plus_penalty_le {n : ℕ} {tMin tMax rMax c v α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ} {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hwStar : wStar ∈ rowSet (a k))
    {γStar : ℝ} (hγStar : γStar ∈ Set.Icc (gammaMin tMax) (gammaMax tMin)) :
    lyapunovDrift (algQ tMin tMax v α q a) (algJ tMin tMax v α q a) k -
        v * vecRew (algDecision tMin tMax v α q a k) ≤
      driftConstB tMin tMax c +
        (γStar / algGamma tMin tMax v α q a (k - 1)) *
          (-v * vecRew wStar +
            algJ tMin tMax v α q a k * (vecDur wStar - 1 / γStar) +
            ⟪algQ tMin tMax v α q a k, vecPen wStar⟫) +
        (α * v ^ 2 / 2) * (γStar - algGamma tMin tMax v α q a (k - 1)) ^ 2 -
        (α * v ^ 2 / 2) * (γStar - algGamma tMin tMax v α q a k) ^ 2 +
        (v * rMax + c * v * ‖q‖ + (tMax - tMin) * |algJ tMin tMax v α q a k|) ^ 2 /
          (2 * (gammaMin tMax) ^ 2 * α * v ^ 2) := by
  have hc := (isBoundedTaskSeq_iff.mp ha).1
  rcases isBoundConstants_iff.mp hc with ⟨htMin, ht, _, _, _, _⟩
  have hγMin_pos : 0 < gammaMin tMax := gammaMin_pos (lt_of_lt_of_le htMin ht)
  set Qk := algQ tMin tMax v α q a k
  set Jk := algJ tMin tMax v α q a k
  set γPrev := algGamma tMin tMax v α q a (k - 1)
  set γk := algGamma tMin tMax v α q a k
  set wk := algDecision tMin tMax v α q a k
  have hγPrev_mem := algGamma_mem_Icc htMin ht v α q a (k - 1)
  have hγk_mem := algGamma_mem_Icc htMin ht v α q a k
  have hγPrev_pos : 0 < γPrev := lt_of_lt_of_le hγMin_pos hγPrev_mem.1
  have hγk_pos : 0 < γk := lt_of_lt_of_le hγMin_pos hγk_mem.1
  have hγStar_pos : 0 < γStar := lt_of_lt_of_le hγMin_pos hγStar.1
  have hmajor := algGamma_pushback_div_le q ha hv hα hk hwStar hγStar
  set D : ℝ := -v * vecRew wk + Jk * (vecDur wk - 1 / γk) + ⟪Qk, vecPen wk⟫
  set DStar : ℝ := -v * vecRew wStar + Jk * (vecDur wStar - 1 / γStar) + ⟪Qk, vecPen wStar⟫
  have hid_k : (γk / γPrev) * rowScore v Qk Jk wk - Jk / γPrev = (γk / γPrev) * D := by
    rw [rowScore_def]
    exact ratio_rowScore_sub_div γk γPrev v (vecRew wk) Jk (vecDur wk) ⟪Qk, vecPen wk⟫
      hγPrev_pos.ne' hγk_pos.ne'
  have hid_star :
      (γStar / γPrev) * rowScore v Qk Jk wStar - Jk / γPrev = (γStar / γPrev) * DStar := by
    rw [rowScore_def]
    exact ratio_rowScore_sub_div γStar γPrev v (vecRew wStar) Jk (vecDur wStar) ⟪Qk, vecPen wStar⟫
      hγPrev_pos.ne' hγStar_pos.ne'
  set lhsK : ℝ := (γk / γPrev) * D + (α * v ^ 2 / 2) * (γk - γPrev) ^ 2
  have hparta : lhsK ≤ (γStar / γPrev) * DStar + (α * v ^ 2 / 2) * (γStar - γPrev) ^ 2 -
      (α * v ^ 2 / 2) * (γStar - γk) ^ 2 := by
    simp only [lhsK]; linarith [hmajor, hid_k, hid_star]
  have hbazx : lyapunovDrift (algQ tMin tMax v α q a) (algJ tMin tMax v α q a) k -
      v * vecRew wk - driftConstB tMin tMax c - D ^ 2 / (2 * γPrev ^ 2 * α * v ^ 2) ≤ lhsK := by
    have hdrift' : lyapunovDrift (algQ tMin tMax v α q a) (algJ tMin tMax v α q a) k -
        v * vecRew wk - driftConstB tMin tMax c ≤ D := by
      simp only [D]; linarith [lyapunovDrift_alg_le α ha hv.le hq hk]
    have hcsq := complete_sq_gamma_bound γk γPrev α v D hγPrev_pos.ne' hα hv
    simp only [lhsK]; linarith [hdrift', hcsq]
  rcases isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision v α q ha hk) with
    ⟨hd1, hd2, hr1, hr2, hY, _⟩
  have habs1 : |-v * vecRew wk| ≤ v * rMax := by
    rw [abs_mul, abs_neg, abs_of_pos hv, abs_of_nonneg hr1]
    exact mul_le_mul_of_nonneg_left hr2 hv.le
  have habs2 : |Jk * (vecDur wk - 1 / γk)| ≤ (tMax - tMin) * |Jk| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_sub_inv_gamma_le htMin ht ⟨hd1, hd2⟩ hγk_mem)
      (abs_nonneg Jk)
  have habs3 : |⟪Qk, vecPen wk⟫| ≤ c * v * ‖q‖ := by
    have hcs := abs_real_inner_le_norm Qk (vecPen wk)
    have hQn := norm_algQ_le tMin tMax α hv.le hq a k
    have hprod : ‖Qk‖ * ‖vecPen wk‖ ≤ (v * ‖q‖) * c :=
      mul_le_mul hQn hY (norm_nonneg _) (mul_nonneg hv.le (norm_nonneg q))
    linarith
  set M : ℝ := v * rMax + c * v * ‖q‖ + (tMax - tMin) * |Jk|
  have habsD : |D| ≤ M := by
    have htri1 := abs_add_le (-v * vecRew wk + Jk * (vecDur wk - 1 / γk)) ⟪Qk, vecPen wk⟫
    have htri2 := abs_add_le (-v * vecRew wk) (Jk * (vecDur wk - 1 / γk))
    simp only [D, M]; linarith
  have hD_sq : D ^ 2 ≤ M ^ 2 :=
    (sq_abs D) ▸ sq_le_sq' (by linarith [abs_nonneg D]) habsD
  have hden_le : 2 * (gammaMin tMax) ^ 2 * α * v ^ 2 ≤ 2 * γPrev ^ 2 * α * v ^ 2 := by
    have hsq_gamma : (gammaMin tMax) ^ 2 ≤ γPrev ^ 2 :=
      sq_le_sq' (by linarith [hγMin_pos, hγPrev_mem.1]) hγPrev_mem.1
    have hpos_av : 0 ≤ α * v ^ 2 := by positivity
    nlinarith
  have hfrac_le : D ^ 2 / (2 * γPrev ^ 2 * α * v ^ 2) ≤
      M ^ 2 / (2 * (gammaMin tMax) ^ 2 * α * v ^ 2) :=
    (div_le_div_of_nonneg_right hD_sq (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg M) (by positivity) hden_le)
  linarith [hparta, hbazx, hfrac_le]

/-! ### Deterministic upper bound on $J[k]$ and $L[k]$ (Section IV-A) -/

/-- Nonnegativity of $\beta_1 = \frac{1 + r_{\max} + \sum_{i=1}^n q_i y_{i,\min}}{t_{\min}}$ under
the standing boundedness assumptions and $q_i \ge 0$. -/
theorem constBeta1_nonneg {n : ℕ} {tMin tMax rMax c : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    {yMin yMax : Fin n → ℝ} (hc : IsBoundConstants tMin tMax rMax c yMin yMax)
    (hq : ∀ i : Fin n, 0 ≤ q i) :
    0 ≤ constBeta1 tMin rMax q yMin := by
  rcases isBoundConstants_iff.mp hc with ⟨htMin, _, hrMax, _, hyMin, _⟩
  rw [constBeta1_def]
  have hsum : 0 ≤ ∑ i : Fin n, q i * yMin i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq i) (hyMin i)
  exact div_nonneg (by linarith) htMin.le

/-- Nonnegativity of $\beta_2 = \frac{1}{v} \lceil \alpha v \gamma_{\max}(\gamma_{\max} -
\gamma_{\min}) \rceil (t_{\max} - t_{\min})$ under the standing boundedness assumptions and
$v > 0$, $\alpha > 0$. -/
theorem constBeta2_nonneg {n : ℕ} {tMin tMax rMax c v α : ℝ} {yMin yMax : Fin n → ℝ}
    (hc : IsBoundConstants tMin tMax rMax c yMin yMax) (hv : 0 < v) (hα : 0 < α) :
    0 ≤ constBeta2 tMin tMax v α := by
  rcases isBoundConstants_iff.mp hc with ⟨htMin, ht, _, _, _, _⟩
  rw [constBeta2_def]
  have hγMax_pos : 0 < gammaMax tMin := gammaMax_pos htMin
  have hγ_sub : 0 ≤ gammaMax tMin - gammaMin tMax :=
    sub_nonneg.mpr (gammaMin_le_gammaMax htMin ht)
  have hx : 0 ≤ α * v * gammaMax tMin * (gammaMax tMin - gammaMin tMax) := by positivity
  have hceil : 0 ≤ (⌈α * v * gammaMax tMin * (gammaMax tMin - gammaMin tMax)⌉ : ℝ) :=
    hx.trans (Int.le_ceil _)
  have ht_sub : 0 ≤ tMax - tMin := sub_nonneg.mpr ht
  positivity

private theorem algJ_succ_le_add_sub {n : ℕ} {tMin tMax rMax c v α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ} {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a) {j : ℕ} (hj : 1 ≤ j) :
    algJ tMin tMax v α q a (j + 1) ≤ algJ tMin tMax v α q a j + (tMax - tMin) := by
  rcases isBoundConstants_iff.mp (isBoundedTaskSeq_iff.mp ha).1 with ⟨htMin, ht, _, _, _, _⟩
  rcases isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision v α q ha hj) with ⟨_, hd2, _, _⟩
  have hinv := inv_mem_Icc_of_gamma_mem_Icc htMin ht (algGamma_mem_Icc htMin ht v α q a j)
  have hJ0 := algJ_nonneg tMin tMax v α q a j
  rw [algJ_succ tMin tMax v α q a hj]
  exact max_le (by linarith [hinv.1]) (by linarith)

/-- Bounded-horizon propagation for $J[k]$: if $J[k_0] \le v \beta_1$ at task $k_0 \ge 1$, then
$J[k] \le v(\beta_1 + \beta_2)$ for all $k \in \{k_0, \ldots, k_0 + m\}$ with
$m = \lceil \alpha v \gamma_{\max}(\gamma_{\max} - \gamma_{\min}) \rceil$. -/
theorem algJ_le_of_algJ_le_beta1 {n : ℕ} {tMin tMax rMax c v α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ} {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    (hv : 0 < v) (hα : 0 < α) {k₀ k : ℕ} (hk₀ : 1 ≤ k₀)
    (hJ₀ : algJ tMin tMax v α q a k₀ ≤ v * constBeta1 tMin rMax q yMin)
    (hk_lo : k₀ ≤ k)
    (hk_hi : k ≤ k₀ + ⌈α * v * gammaMax tMin * (gammaMax tMin - gammaMin tMax)⌉₊) :
    algJ tMin tMax v α q a k ≤
      v * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α) := by
  rcases isBoundConstants_iff.mp (isBoundedTaskSeq_iff.mp ha).1 with ⟨htMin, ht, _, _, _, _⟩
  have hstep_d : ∀ d : ℕ,
      algJ tMin tMax v α q a (k₀ + d) ≤ algJ tMin tMax v α q a k₀ + (d : ℝ) * (tMax - tMin) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hsucc := algJ_succ_le_add_sub (v := v) (α := α) (q := q) ha (j := k₀ + d) (by omega)
      rw [← Nat.add_assoc]; push_cast; linarith
  set m : ℕ := ⌈α * v * gammaMax tMin * (gammaMax tMin - gammaMin tMax)⌉₊
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk_lo
  have hd_le_m : (d : ℝ) * (tMax - tMin) ≤ (m : ℝ) * (tMax - tMin) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show d ≤ m by omega)) (sub_nonneg.mpr ht)
  have hγMax_pos : 0 < gammaMax tMin := gammaMax_pos htMin
  have hγ_sub : 0 ≤ gammaMax tMin - gammaMin tMax :=
    sub_nonneg.mpr (gammaMin_le_gammaMax htMin ht)
  have hx_nonneg : 0 ≤ α * v * gammaMax tMin * (gammaMax tMin - gammaMin tMax) := by positivity
  have hm_eq : (m : ℝ) * (tMax - tMin) = v * constBeta2 tMin tMax v α := by
    rw [constBeta2_def, cast_intCeil_eq_cast_natCeil hx_nonneg]
    change (m : ℝ) * (tMax - tMin) = v * (1 / v * (m : ℝ) * (tMax - tMin))
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hv.ne', one_mul]
  linarith [hstep_d d, hd_le_m, hm_eq, hJ₀]

/-- Auxiliary parameter decrement when $J[k] \ge v \beta_1$ at task $k \ge 1$:
$\gamma[k] \le \max\{\gamma_{\min}, \gamma[k-1] - \frac{1}{\gamma_{\max} \alpha v}\}$ and in
particular $\gamma[k] \le \gamma[k-1]$. -/
theorem algGamma_le_of_beta1_le_algJ {n : ℕ} {tMin tMax rMax c v α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ} {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k)
    (hJ : v * constBeta1 tMin rMax q yMin ≤ algJ tMin tMax v α q a k) :
    algGamma tMin tMax v α q a k ≤
        max (gammaMin tMax)
          (algGamma tMin tMax v α q a (k - 1) - 1 / (gammaMax tMin * α * v)) ∧
      algGamma tMin tMax v α q a k ≤ algGamma tMin tMax v α q a (k - 1) := by
  have hc := (isBoundedTaskSeq_iff.mp ha).1
  rcases isBoundConstants_iff.mp hc with ⟨htMin, ht, _, _, hyMin, _⟩
  set Qk := algQ tMin tMax v α q a k
  set Jk := algJ tMin tMax v α q a k
  set γPrev := algGamma tMin tMax v α q a (k - 1)
  set wk := algDecision tMin tMax v α q a k
  have hγPrev_mem := algGamma_mem_Icc htMin ht v α q a (k - 1)
  have hγPrev_pos : 0 < γPrev :=
    lt_of_lt_of_le (gammaMin_pos (lt_of_lt_of_le htMin ht)) hγPrev_mem.1
  have hγMax_pos : 0 < gammaMax tMin := gammaMax_pos htMin
  rcases isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision v α q ha hk) with
    ⟨hd1, _, _, hr2, _, hYcoord⟩
  have hinner_neg : -⟪Qk, vecPen wk⟫ ≤ v * ∑ i : Fin n, q i * yMin i := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hQi := algQ_mem_Icc tMin tMax α a (mul_nonneg (hq i) hv.le) k
    simp only [RCLike.inner_apply, conj_trivial]
    have h1 : -(vecPen wk i * Qk i) ≤ Qk i * yMin i := by nlinarith [hQi.1, (hYcoord i).1]
    have h2 : Qk i * yMin i ≤ v * (q i * yMin i) := by nlinarith [hQi.2, hyMin i]
    linarith
  have hJT : v * constBeta1 tMin rMax q yMin * tMin ≤ Jk * vecDur wk := by
    have hβ1_nonneg : 0 ≤ v * constBeta1 tMin rMax q yMin :=
      mul_nonneg hv.le (constBeta1_nonneg hc hq)
    exact mul_le_mul hJ hd1 htMin.le (hβ1_nonneg.trans hJ)
  have hβ1_eq : constBeta1 tMin rMax q yMin * tMin = 1 + rMax + ∑ i : Fin n, q i * yMin i := by
    rw [constBeta1_def, div_mul_cancel₀ _ htMin.ne']
  have hnum : v * vecRew wk - Jk * vecDur wk - ⟪Qk, vecPen wk⟫ ≤ -v := by
    have hrew : v * vecRew wk ≤ v * rMax := mul_le_mul_of_nonneg_left hr2 hv.le
    have hJT' : v * (1 + rMax + ∑ i : Fin n, q i * yMin i) ≤ Jk * vecDur wk := by
      rw [← hβ1_eq, ← mul_assoc]; exact hJT
    linarith
  have hquot : (v * vecRew wk - Jk * vecDur wk - ⟪Qk, vecPen wk⟫) / (γPrev * α * v ^ 2) ≤
      -(1 / (gammaMax tMin * α * v)) := by
    have hle_den : γPrev * α * v ≤ gammaMax tMin * α * v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγPrev_mem.2 hα.le) hv.le
    calc
      _ ≤ (-v) / (γPrev * α * v ^ 2) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = -(1 / (γPrev * α * v)) := by
        have h1 : γPrev ≠ 0 := hγPrev_pos.ne'
        field_simp [h1, hα.ne', hv.ne']
      _ ≤ -(1 / (gammaMax tMin * α * v)) :=
        neg_le_neg (one_div_le_one_div_of_le (by positivity) hle_den)
  have hmain : algGamma tMin tMax v α q a k ≤
      max (gammaMin tMax) (γPrev - 1 / (gammaMax tMin * α * v)) := by
    rw [algGamma_step tMin tMax v α q a hk, gammaStep_def]
    refine (projInterval_mono (z₂ := γPrev - 1 / (gammaMax tMin * α * v)) ?_).trans ?_
    · exact (add_le_add_right hquot γPrev).trans_eq (by ring)
    · rw [projInterval_def]; exact max_le_max_left _ (min_le_right _ _)
  refine ⟨hmain, hmain.trans (max_le hγPrev_mem.1 ?_)⟩
  have hstep_pos : 0 ≤ 1 / (gammaMax tMin * α * v) := by positivity
  linarith

/-- Uniform deterministic upper bound $J[k] \le v(\beta_1 + \beta_2)$ for all $k \in \mathbb{N}$
along any bounded task sequence. -/
theorem algJ_le_mul_beta {n : ℕ} {tMin tMax rMax c v α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ} {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) (k : ℕ) :
    algJ tMin tMax v α q a k ≤
      v * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α) := by
  have hc := (isBoundedTaskSeq_iff.mp ha).1
  rcases isBoundConstants_iff.mp hc with ⟨htMin, ht, _, _, _, _⟩
  have hβ1_nonneg := constBeta1_nonneg hc hq
  have hβ2_nonneg := constBeta2_nonneg hc hv hα
  set m : ℕ := ⌈α * v * gammaMax tMin * (gammaMax tMin - gammaMin tMax)⌉₊
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk_ne0
    · rw [algJ_eq_virtualQueueJ, virtualQueueJ_zero]
      exact mul_nonneg hv.le (add_nonneg hβ1_nonneg hβ2_nonneg)
    · rcases le_or_gt k (1 + m) with hkm | hkm
      · refine algJ_le_of_algJ_le_beta1 ha hv hα (k₀ := 1) le_rfl ?_ (by omega) hkm
        rw [algJ_one]; exact mul_nonneg hv.le hβ1_nonneg
      · obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
        have hk₀_ge : 1 + m ≤ k₀ := by omega
        by_cases hex : ∃ j ∈ Finset.Icc (k₀ + 1 - m) k₀,
            algJ tMin tMax v α q a j ≤ v * constBeta1 tMin rMax q yMin
        · rcases hex with ⟨j, hj_mem, hj_le⟩
          rcases Finset.mem_Icc.mp hj_mem with ⟨hj_lo, hj_hi⟩
          exact algJ_le_of_algJ_le_beta1 ha hv hα (k₀ := j) (by omega) hj_le (by omega) (by omega)
        · push Not at hex
          by_cases hγ_eq : algGamma tMin tMax v α q a k₀ = gammaMin tMax
          · have hk₀_1 : 1 ≤ k₀ := by omega
            have hd2 : vecDur (algDecision tMin tMax v α q a k₀) ≤ tMax :=
              (isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision v α q ha hk₀_1)).2.1
            rw [algJ_succ tMin tMax v α q a hk₀_1, hγ_eq, gammaMin_def, one_div_one_div]
            exact max_le (by linarith [ih k₀ (by omega)])
              ((algJ_nonneg tMin tMax v α q a k₀).trans (ih k₀ (by omega)))
          · exfalso
            have hγk₀_gt : gammaMin tMax < algGamma tMin tMax v α q a k₀ :=
              lt_of_le_of_ne (algGamma_mem_Icc htMin ht v α q a k₀).1 (Ne.symm hγ_eq)
            have hmono_back : ∀ d : ℕ, d ≤ m →
                algGamma tMin tMax v α q a k₀ ≤ algGamma tMin tMax v α q a (k₀ - d) := by
              intro d hd
              induction d with
              | zero => simp
              | succ d ihd =>
                have hj_mem : k₀ - d ∈ Finset.Icc (k₀ + 1 - m) k₀ :=
                  Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                have hc2 := (algGamma_le_of_beta1_le_algJ ha hv hα hq (k := k₀ - d)
                  (by omega) (hex (k₀ - d) hj_mem).le).2
                exact (ihd (by omega)).trans ((show k₀ - d - 1 = k₀ - (d + 1) by omega) ▸ hc2)
            have hdec : ∀ t ∈ Finset.Ico (k₀ - m) (k₀ - m + m),
                algGamma tMin tMax v α q a (t + 1) - algGamma tMin tMax v α q a t ≤
                  -(1 / (gammaMax tMin * α * v)) := fun t ht_mem ↦ by
              rcases Finset.mem_Ico.mp ht_mem with ⟨ht_lo, ht_hi⟩
              have hj_mem : t + 1 ∈ Finset.Icc (k₀ + 1 - m) k₀ :=
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hc2 := (algGamma_le_of_beta1_le_algJ ha hv hα hq (k := t + 1)
                (by omega) (hex (t + 1) hj_mem).le).1
              have hgt_min : gammaMin tMax < algGamma tMin tMax v α q a (t + 1) := by
                have := hmono_back (k₀ - (t + 1)) (by omega)
                rw [show k₀ - (k₀ - (t + 1)) = t + 1 by omega] at this
                exact lt_of_lt_of_le hγk₀_gt this
              simp only [Nat.add_sub_cancel] at hc2
              rcases le_total (algGamma tMin tMax v α q a t - 1 / (gammaMax tMin * α * v))
                (gammaMin tMax) with hle_m | hge_m
              · rw [max_eq_left hle_m] at hc2; linarith
              · rw [max_eq_right hge_m] at hc2; linarith
            have htel : algGamma tMin tMax v α q a k₀ - algGamma tMin tMax v α q a (k₀ - m) ≤
                -((m : ℝ) / (gammaMax tMin * α * v)) := by
              have hsum := Finset.sum_le_sum hdec
              rw [sum_Ico_succ_sub (algGamma tMin tMax v α q a) (k₀ - m) m, Finset.sum_const,
                Nat.card_Ico, Nat.add_sub_cancel_left, show k₀ - m + m = k₀ by omega] at hsum
              simpa [div_eq_mul_inv] using hsum
            have hγMax_pos : 0 < gammaMax tMin := gammaMax_pos htMin
            have hdrop : gammaMax tMin - gammaMin tMax ≤ (m : ℝ) / (gammaMax tMin * α * v) := by
              rw [le_div_iff₀ (by positivity)]; linarith [Nat.le_ceil
                (α * v * gammaMax tMin * (gammaMax tMin - gammaMin tMax))]
            linarith [(algGamma_mem_Icc htMin ht v α q a (k₀ - m)).2]

/-- Uniform deterministic interval bound $J[k] \in [0, v(\beta_1 + \beta_2)]$ for all
$k \in \mathbb{N}$ along any bounded task sequence. -/
theorem algJ_mem_Icc {n : ℕ} {tMin tMax rMax c v α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ} {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) (k : ℕ) :
    algJ tMin tMax v α q a k ∈
      Set.Icc 0 (v * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α)) :=
  ⟨algJ_nonneg tMin tMax v α q a k, algJ_le_mul_beta ha hv hα hq k⟩

/-- Uniform deterministic upper bound $L[k] \le \frac{1}{2}(v \|q\|)^2 +
\frac{1}{2}(v(\beta_1 + \beta_2))^2$ on the Lyapunov function along any bounded task sequence. -/
theorem lyapunovL_alg_le {n : ℕ} {tMin tMax rMax c v α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ} {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) (k : ℕ) :
    lyapunovL (algQ tMin tMax v α q a) (algJ tMin tMax v α q a) k ≤
      (1 / 2) * (v * ‖q‖) ^ 2 +
        (1 / 2) * (v * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α)) ^ 2 := by
  rw [lyapunovL_def]
  have hJ := algJ_mem_Icc ha hv hα hq k
  have hQ := norm_algQ_le tMin tMax α hv.le hq a k
  have hJ_sq : (algJ tMin tMax v α q a k) ^ 2 ≤
      (v * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α)) ^ 2 :=
    sq_le_sq' (by linarith [hJ.1, hJ.2]) hJ.2
  have hQ_sq : ‖algQ tMin tMax v α q a k‖ ^ 2 ≤ (v * ‖q‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (algQ tMin tMax v α q a k), hQ]) hQ
  linarith

end

end Papers.arxiv_2401_07170
