module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cudby, Sergii Strelchuk, "Learning
   Gaussian Operations and the Matchgate Hierarchy", arXiv:2407.12649,
   https://arxiv.org/abs/2407.12649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12649.Distance
public import Papers.arxiv_2407_12649.GaussianLearning
public import Papers.arxiv_2407_12649.Hierarchy
public import Papers.arxiv_2407_12649.QueryModel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Learning the Matchgate Hierarchy (Section 4 & Theorem 2)

This module formalizes Section 4 of Cudby and Strelchuk, *Learning Gaussian Operations and the
Matchgate Hierarchy* (`arXiv:2407.12649`, `main.tex:428-530`), including:

* Compactness of `U(2^n)` (`isCompact_unitaryGroup`) and the least-squares unitary reconstruction
  minimizer `reconstructUnitary`, achieving `D(M', M'') ≤ 2√2 √n · ε` via our sharp
  Majorana–Fourier bound (`two_mul_distPhaseInsens_sq_le_sum_distPlus_sq`).
* Recursive adaptive quantum query learner `hierarchyLearner n k η δ` for any level `k ≥ 2` of
  the Matchgate Hierarchy `ℳ_k`, using oracle conjugation (`conjugateOracle`), trace-squared phase
  fixing (`phaseFix`), `reconstructUnitary`, and majority-amplified Step 3 sign fixing.
* **Theorem 2** (`thm_mk_learn`, `main.tex:459-462`): learns any `M ∈ ℳ_k` (`k ≥ 2`) up to
  `D(M, M') ≤ 72 n η` (and `≤ 72 n³ η`) with probability `≥ 1 - δ` using at most
  `1024 · 4^{3(k-2)} · n^{2(k-2)} · (n/η)² · ((k-1) log(4n) + log(1/δ) + 1)` queries, matching
  `Õ(4^{3(k-2)} n^{2(k-2)} (n/η)²)`.
* Unconditional non-degenerate joint-hypothesis witnesses for Theorems 1 and 2 on `n = 2` qubits.

## Main definitions

* `Papers.arxiv_2407_12649.reconstructUnitary`: compactness minimizer in `U(2^n)` reconstructing
  a unitary from approximate Majorana conjugates.
* `Papers.arxiv_2407_12649.hierarchyLearner`: recursive adaptive quantum learner for `ℳ_k`.

## Main results

* `isCompact_unitaryGroup` and `distPhaseInsens_reconstructUnitary_le`: deterministic `2√2 √n`
  reconstruction guarantee.
* `thm_mk_learn`: **Theorem 2** (`main.tex:459-462`) for all `k ≥ 2` and `M ∈ ℳ_k`.
* `thm_gaussian_learn_nondegenerate_witness` and `thm_mk_learn_nondegenerate_witness`: unconditional
  non-degenerate joint-hypothesis witnesses on `n = 2` qubits.
-/

public section

namespace Papers.arxiv_2407_12649

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF
open scoped Kronecker ENNReal

/-! ### 1. Compactness of `U(2^n)` and Unitary Reconstruction -/

/-- The unitary group `U(ι)` is compact in the matrix topology. -/
theorem isCompact_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsCompact (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
  have hbox : IsCompact
      (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hsub : (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) ⊆
      Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι => Metric.closedBall (0 : ℂ) 1 := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hUU : U * Uᴴ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp hU; rwa [Matrix.star_eq_conjTranspose] at h
    have hdiag := congr_arg Complex.re (congr_fun (congr_fun hUU i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
      Complex.re_sum, Complex.one_re] at hdiag
    have hsum : ∑ k : ι, ‖U i k‖ ^ 2 = 1 := by
      rw [← hdiag]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hle : ‖U i j‖ ^ 2 ≤ 1 := by
      have h1 : ‖U i j‖ ^ 2 ≤ ∑ k : ι, ‖U i k‖ ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg ‖U i k‖) (Finset.mem_univ j)
      linarith
    nlinarith [norm_nonneg (U i j)]
  have hclosed : IsClosed (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
    have heq : (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) =
        {U : Matrix ι ι ℂ | U * Uᴴ = 1} := by
      ext U
      change U ∈ Matrix.unitaryGroup ι ℂ ↔ U ∈ {U : Matrix ι ι ℂ | U * Uᴴ = 1}
      rw [Set.mem_ofPred_eq, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    rw [heq]
    have hcont_adj : Continuous (fun U : Matrix ι ι ℂ => Uᴴ) :=
      continuous_matrix fun i j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    exact isClosed_eq (continuous_id.mul hcont_adj) continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_distPlus_sq_conj_majorana {n : ℕ}
    (Mtilde : Fin (2 * n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Continuous (fun U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ =>
      ∑ μ : Fin (2 * n), distPlus (U * majorana μ * Uᴴ) (Mtilde μ) ^ 2) := by
  have hcont_adj : Continuous (fun U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ => Uᴴ) :=
    continuous_matrix fun x y =>
      continuous_star.comp ((continuous_apply x).comp (continuous_apply y))
  have hterm : ∀ μ : Fin (2 * n),
      Continuous (fun U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ =>
        distPlus (U * majorana μ * Uᴴ) (Mtilde μ) ^ 2) := by
    intro μ
    have hrew :
        (fun U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ =>
          distPlus (U * majorana μ * Uᴴ) (Mtilde μ) ^ 2) =
        fun U => (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          ‖(U * majorana μ * Uᴴ - Mtilde μ) x y‖ ^ 2) / (2 * (2 ^ n : ℝ)) := by
      funext U
      exact distPlus_sq_eq_sum_div (U * majorana μ * Uᴴ) (Mtilde μ)
    rw [hrew]
    refine Continuous.div_const ?_ _
    refine continuous_finset_sum_real _ fun x _ => continuous_finset_sum_real _ fun y _ => ?_
    have hconj : Continuous (fun U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ =>
        U * majorana μ * Uᴴ - Mtilde μ) :=
      ((continuous_id.mul continuous_const).mul hcont_adj).sub continuous_const
    have hnorm : Continuous (fun U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ =>
        ‖(U * majorana μ * Uᴴ - Mtilde μ) x y‖) :=
      ((continuous_apply y).comp ((continuous_apply x).comp hconj)).norm
    have hsq : Continuous ((fun U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ =>
        ‖(U * majorana μ * Uᴴ - Mtilde μ) x y‖) *
        (fun U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ =>
          ‖(U * majorana μ * Uᴴ - Mtilde μ) x y‖)) := hnorm.mul hnorm
    have heq : ((fun U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ =>
        ‖(U * majorana μ * Uᴴ - Mtilde μ) x y‖) *
        (fun U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ =>
          ‖(U * majorana μ * Uᴴ - Mtilde μ) x y‖)) =
        fun U => ‖(U * majorana μ * Uᴴ - Mtilde μ) x y‖ ^ 2 := by
      funext U; simp [Pi.mul_apply, sq]
    rwa [heq] at hsq
  exact continuous_finset_sum_real _ fun μ _ => hterm μ

/-- Least-squares compactness minimizer in `U(2^n)` reconstructing `M''` from approximate
Majorana conjugates `Mtilde : Fin (2 * n) → Matrix _ _ ℂ` (repaired `main.tex:498-504`). -/
noncomputable def reconstructUnitary {n : ℕ}
    (Mtilde : Fin (2 * n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (isCompact_unitaryGroup.exists_isMinOn ⟨1, one_mem _⟩
    (continuous_distPlus_sq_conj_majorana Mtilde).continuousOn).choose

theorem reconstructUnitary_mem_unitaryGroup {n : ℕ}
    (Mtilde : Fin (2 * n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    reconstructUnitary Mtilde ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (isCompact_unitaryGroup.exists_isMinOn ⟨1, one_mem _⟩
    (continuous_distPlus_sq_conj_majorana Mtilde).continuousOn).choose_spec.1

/-- Deterministic reconstruction guarantee: if `M' ∈ U(2^n)` satisfies
`D⁺(M' γ_μ M'†, Mtilde μ) ≤ √2 ε` for all `μ`, then `M'' = reconstructUnitary Mtilde` satisfies
`D(M', M'') ≤ 2√2 √n · ε`. -/
theorem distPhaseInsens_reconstructUnitary_le {n : ℕ}
    {M' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM' : M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (Mtilde : Fin (2 * n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ μ : Fin (2 * n),
      distPlus (M' * majorana μ * M'ᴴ) (Mtilde μ) ≤ Real.sqrt 2 * ε) :
    distPhaseInsens M' (reconstructUnitary Mtilde) ≤ 2 * Real.sqrt 2 * Real.sqrt n * ε := by
  have hM'' := reconstructUnitary_mem_unitaryGroup Mtilde
  have hmin := (isCompact_unitaryGroup.exists_isMinOn ⟨1, one_mem _⟩
    (continuous_distPlus_sq_conj_majorana Mtilde).continuousOn).choose_spec.2 hM'
  change ∑ μ : Fin (2 * n),
      distPlus (reconstructUnitary Mtilde * majorana μ * (reconstructUnitary Mtilde)ᴴ)
        (Mtilde μ) ^ 2 ≤
    ∑ μ : Fin (2 * n), distPlus (M' * majorana μ * M'ᴴ) (Mtilde μ) ^ 2 at hmin
  have hsum_M' :
      ∑ μ : Fin (2 * n), distPlus (M' * majorana μ * M'ᴴ) (Mtilde μ) ^ 2 ≤
        4 * (n : ℝ) * ε ^ 2 := by
    have hterm : ∀ μ : Fin (2 * n),
        distPlus (M' * majorana μ * M'ᴴ) (Mtilde μ) ^ 2 ≤ 2 * ε ^ 2 := by
      intro μ
      have hsq := pow_le_pow_left₀ (distPlus_nonneg _ _) (happrox μ) 2
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
      exact hsq
    calc
      ∑ μ : Fin (2 * n), distPlus (M' * majorana μ * M'ᴴ) (Mtilde μ) ^ 2
          ≤ ∑ _μ : Fin (2 * n), 2 * ε ^ 2 := Finset.sum_le_sum fun μ _ => hterm μ
      _ = 4 * (n : ℝ) * ε ^ 2 := by
            simp [Finset.sum_const, Fintype.card_fin]; ring
  have htri_sum :
      ∑ μ : Fin (2 * n),
        distPlus (M' * majorana μ * M'ᴴ)
          (reconstructUnitary Mtilde * majorana μ * (reconstructUnitary Mtilde)ᴴ) ^ 2 ≤
        16 * (n : ℝ) * ε ^ 2 := by
    have hpt : ∀ μ : Fin (2 * n),
        distPlus (M' * majorana μ * M'ᴴ)
          (reconstructUnitary Mtilde * majorana μ * (reconstructUnitary Mtilde)ᴴ) ^ 2 ≤
        2 * distPlus (M' * majorana μ * M'ᴴ) (Mtilde μ) ^ 2 +
        2 * distPlus (reconstructUnitary Mtilde * majorana μ * (reconstructUnitary Mtilde)ᴴ)
          (Mtilde μ) ^ 2 := by
      intro μ
      have htri := distPlus_triangle (M' * majorana μ * M'ᴴ) (Mtilde μ)
        (reconstructUnitary Mtilde * majorana μ * (reconstructUnitary Mtilde)ᴴ)
      rw [distPlus_symm (Mtilde μ)] at htri
      have hsq := pow_le_pow_left₀ (distPlus_nonneg _ _) htri 2
      nlinarith [sq_nonneg (distPlus (M' * majorana μ * M'ᴴ) (Mtilde μ) -
        distPlus (reconstructUnitary Mtilde * majorana μ * (reconstructUnitary Mtilde)ᴴ)
          (Mtilde μ))]
    calc
      ∑ μ : Fin (2 * n),
          distPlus (M' * majorana μ * M'ᴴ)
            (reconstructUnitary Mtilde * majorana μ * (reconstructUnitary Mtilde)ᴴ) ^ 2
          ≤ ∑ μ : Fin (2 * n),
              (2 * distPlus (M' * majorana μ * M'ᴴ) (Mtilde μ) ^ 2 +
               2 * distPlus (reconstructUnitary Mtilde * majorana μ * (reconstructUnitary Mtilde)ᴴ)
                (Mtilde μ) ^ 2) := Finset.sum_le_sum fun μ _ => hpt μ
      _ = 2 * (∑ μ, distPlus (M' * majorana μ * M'ᴴ) (Mtilde μ) ^ 2) +
          2 * (∑ μ, distPlus (reconstructUnitary Mtilde * majorana μ *
            (reconstructUnitary Mtilde)ᴴ) (Mtilde μ) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 16 * (n : ℝ) * ε ^ 2 := by linarith
  have h2 := two_mul_distPhaseInsens_sq_le_sum_distPlus_sq hM' hM''
  have hsq : distPhaseInsens M' (reconstructUnitary Mtilde) ^ 2 ≤ 8 * (n : ℝ) * ε ^ 2 := by
    linarith
  have hrhs_nn : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt n * ε := by positivity
  have hrhs_sq : (2 * Real.sqrt 2 * Real.sqrt n * ε) ^ 2 = 8 * (n : ℝ) * ε ^ 2 := by
    have h2s : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hns : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    calc
      (2 * Real.sqrt 2 * Real.sqrt n * ε) ^ 2
          = 4 * Real.sqrt 2 ^ 2 * Real.sqrt n ^ 2 * ε ^ 2 := by ring
      _ = 8 * (n : ℝ) * ε ^ 2 := by rw [h2s, hns]; ring
  nlinarith [distPhaseInsens_nonneg M' (reconstructUnitary Mtilde)]

/-! ### 2. Recursive Matchgate Hierarchy Learner (`main.tex:459-530`) -/

/-- Recursive adaptive quantum learner `hierarchyLearnerCore n d η δ` for level `k = d + 2`
of the Matchgate Hierarchy (`main.tex:459-530`).
- `d = 0` (`ℳ₂`): invokes `gaussianLearner n η δ`.
- `d + 1` (`ℳ_{d+3}`): if `72 n η ≥ 1`, returns `I` in 0 queries; otherwise recursively learns
  each conjugate `M γ_μ M† ∈ ℳ_{d+2}` via `conjugateOracle μ` at precision `η / (4 √n)` and
  failure budget `δ / (4 n)`, fixes global phases via `phaseFix`, reconstructs `M'' ∈ U(2^n)` via
  `reconstructUnitary`, and recovers the Pauli sign string `P` via majority-amplified Step 3. -/
noncomputable def hierarchyLearnerCore (n : ℕ) :
    ℕ → ℝ → ℝ → QuantumQueryProtocol n (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  | 0, η, δ => gaussianLearner n η δ
  | d + 1, η, δ =>
      if 1 ≤ n ∧ 72 * (n : ℝ) * η < 1 then
        (QuantumQueryProtocol.seqFin fun μ : Fin (2 * n) =>
          (hierarchyLearnerCore n d (η / (4 * Real.sqrt n)) (δ / (4 * (n : ℝ)))).conjugateOracle μ
        ).bind fun MhatVec =>
          let Mtilde : Fin (2 * n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
            fun μ => phaseFix (MhatVec μ) • MhatVec μ
          let M'' := reconstructUnitary Mtilde
          let hM'' := reconstructUnitary_mem_unitaryGroup Mtilde
          (QuantumQueryProtocol.repeatMeasureBell (step3Circuit M'' hM'') (step3Shots (δ / 2))).map
            fun ω =>
              let P := empiricalMode ω
              M'' * (majoranaMonomial P)ᴴ
      else
        QuantumQueryProtocol.pure 1

/-- Adaptive quantum query learner for level `k ≥ 2` of the Matchgate Hierarchy `ℳ_k`
(`main.tex:459-462`). -/
noncomputable def hierarchyLearner (n k : ℕ) (η δ : ℝ) :
    QuantumQueryProtocol n (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  hierarchyLearnerCore n (k - 2) η δ

/-- Query complexity upper bound for `hierarchyLearnerCore n d η δ`:
`≤ 512 (2 - 2^{-d}) · 4^{3d} · n^{2d} · (n / η)² · ((d + 1) log(4n) + log(1/δ) + 1)`. -/
theorem hierarchyLearnerCore_maxQueries_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ (d : ℕ) {η δ : ℝ}, 0 < η → 0 < δ → δ < 1 →
      ((hierarchyLearnerCore n d η δ).maxQueries : ℝ) ≤
        512 * (2 - ((2 : ℝ)⁻¹) ^ d) * (4 : ℝ) ^ (3 * d) * (n : ℝ) ^ (2 * d) *
          ((n : ℝ) / η) ^ 2 *
          (((d + 1 : ℕ) : ℝ) * Real.log (4 * (n : ℝ)) + Real.log (1 / δ) + 1)
  | 0, η, δ, hη, hδ0, hδ1 => by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hbase := gaussianLearner_maxQueries_le hn hη hδ0 hδ1
    simp only [hierarchyLearnerCore, pow_zero, Nat.mul_zero, mul_one, Nat.zero_add, Nat.cast_one,
      one_mul]
    have hlog : Real.log ((n : ℝ) / δ) ≤ Real.log (4 * (n : ℝ)) + Real.log (1 / δ) := by
      have hdiv : (n : ℝ) / δ = (n : ℝ) * (1 / δ) := by ring
      rw [hdiv, Real.log_mul (by positivity) (by positivity)]
      have hle : Real.log (n : ℝ) ≤ Real.log (4 * (n : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith
    have hcoeff : (512 * (2 - 1) : ℝ) = 512 := by norm_num
    rw [hcoeff]
    have hmul := mul_le_mul_of_nonneg_left (show Real.log ((n : ℝ) / δ) + 1 ≤
        Real.log (4 * (n : ℝ)) + Real.log (1 / δ) + 1 by linarith)
      (by positivity : (0 : ℝ) ≤ 512 * ((n : ℝ) / η) ^ 2)
    linarith
  | d + 1, η, δ, hη, hδ0, hδ1 => by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h4n_ge : (1 : ℝ) ≤ 4 * (n : ℝ) := by linarith
    have hlog4n_nn : 0 ≤ Real.log (4 * (n : ℝ)) := Real.log_nonneg h4n_ge
    have hlogδ_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    rw [hierarchyLearnerCore]
    split_ifs with hcond
    · rcases hcond with ⟨_, hsmall⟩
      set η' : ℝ := η / (4 * Real.sqrt n)
      set δ' : ℝ := δ / (4 * (n : ℝ))
      have hη'_pos : 0 < η' := by positivity
      have hδ'_pos : 0 < δ' := by positivity
      have hδ'_lt1 : δ' < 1 := by
        dsimp only [δ']; rw [div_lt_one (by positivity)]; linarith
      set prot :=
        (QuantumQueryProtocol.seqFin fun μ : Fin (2 * n) =>
          (hierarchyLearnerCore n d η' δ').conjugateOracle μ).bind fun MhatVec =>
            let Mtilde : Fin (2 * n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
              fun μ => phaseFix (MhatVec μ) • MhatVec μ
            let M'' := reconstructUnitary Mtilde
            let hM'' := reconstructUnitary_mem_unitaryGroup Mtilde
            (QuantumQueryProtocol.repeatMeasureBell (step3Circuit M'' hM'')
              (step3Shots (δ / 2))).map fun ω => M'' * (majoranaMonomial (empiricalMode ω))ᴴ
      set q : ℕ := prot.maxQueries
      change (q : ℝ) ≤ _
      have hq_nat :
          q ≤ 4 * n * (hierarchyLearnerCore n d η' δ').maxQueries + step3Shots (δ / 2) := by
        refine le_trans (QuantumQueryProtocol.maxQueries_bind_le _ _ (step3Shots (δ / 2)) ?_) ?_
        · intro MhatVec
          rw [QuantumQueryProtocol.maxQueries_map,
              QuantumQueryProtocol.maxQueries_repeatMeasureBell,
              step3Circuit_queryCount, mul_one]
        · refine Nat.add_le_add_right ?_ _
          refine le_trans (QuantumQueryProtocol.maxQueries_seqFin_le _) ?_
          simp only [QuantumQueryProtocol.maxQueries_conjugateOracle, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring_nf
          exact le_refl _
      have hq_r :
          (q : ℝ) ≤
            4 * (n : ℝ) * ((hierarchyLearnerCore n d η' δ').maxQueries : ℝ) +
              (step3Shots (δ / 2) : ℝ) := by
        exact_mod_cast hq_nat
      have hih := hierarchyLearnerCore_maxQueries_le hn d hη'_pos hδ'_pos hδ'_lt1
      have hratio : ((n : ℝ) / η') ^ 2 = 16 * (n : ℝ) * ((n : ℝ) / η) ^ 2 := by
        dsimp only [η']
        rw [div_div_eq_mul_div, mul_div_right_comm, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg n)]
        ring
      have hlogδ' : Real.log (1 / δ') = Real.log (4 * (n : ℝ)) + Real.log (1 / δ) := by
        dsimp only [δ']
        have h1 : 1 / (δ / (4 * (n : ℝ))) = (4 * (n : ℝ)) * (1 / δ) := by
          field_simp [ne_of_gt hδ0]
        rw [h1, Real.log_mul (by positivity) (by positivity)]
      have hL_eq :
          (((d + 1 : ℕ) : ℝ) * Real.log (4 * (n : ℝ)) + Real.log (1 / δ') + 1) =
          (((d + 1 + 1 : ℕ) : ℝ) * Real.log (4 * (n : ℝ)) + Real.log (1 / δ) + 1) := by
        rw [hlogδ']; push_cast; ring
      set L : ℝ := (((d + 1 + 1 : ℕ) : ℝ) * Real.log (4 * (n : ℝ)) + Real.log (1 / δ) + 1)
      have hlog_4n_nn : 0 ≤ Real.log (4 * (n : ℝ)) := Real.log_nonneg (by linarith)
      have hlog_inv_nn : 0 ≤ Real.log (1 / δ) :=
        Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
      have hL_ge1 : 1 ≤ L := by
        dsimp only [L]
        have hmul : 0 ≤ ((d + 1 + 1 : ℕ) : ℝ) * Real.log (4 * (n : ℝ)) := by positivity
        linarith
      have hrec_bound :
          4 * (n : ℝ) * ((hierarchyLearnerCore n d η' δ').maxQueries : ℝ) ≤
          512 * (2 - ((2 : ℝ)⁻¹) ^ d) * (4 : ℝ) ^ (3 * (d + 1)) * (n : ℝ) ^ (2 * (d + 1)) *
            ((n : ℝ) / η) ^ 2 * L := by
        have hmul := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
        rw [hratio, hL_eq] at hmul
        have hpow4 : (4 : ℝ) ^ (3 * (d + 1)) = 64 * (4 : ℝ) ^ (3 * d) := by
          rw [show 3 * (d + 1) = 3 * d + 3 by omega, pow_add]; norm_num; ring
        have hpown : (n : ℝ) ^ (2 * (d + 1)) = (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * d) := by
          rw [show 2 * (d + 1) = 2 * d + 2 by omega, pow_add]; ring
        rw [hpow4, hpown]
        linarith
      have hK3_bound : (step3Shots (δ / 2) : ℝ) ≤ 98 * L := by
        have hK3 : (step3Shots (δ / 2) : ℝ) ≤ 32 * Real.log (6 / (δ / 2)) + 2 :=
          step3Shots_le (by positivity) (by linarith)
        have hlog12 : Real.log (6 / (δ / 2)) ≤ Real.log (1 / δ) + 3 := by
          have h12 : 6 / (δ / 2) = 12 * (1 / δ) := by field_simp [ne_of_gt hδ0]; ring
          rw [h12, Real.log_mul (by norm_num) (by positivity)]
          have h12_le : (12 : ℝ) ≤ Real.exp 3 := by
            have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
              at hs
            norm_num at hs; linarith
          have hl12 : Real.log 12 ≤ 3 := by
            rw [← Real.log_exp 3]; exact Real.log_le_log (by norm_num) h12_le
          linarith
        have hL_ge : Real.log (1 / δ) + 1 ≤ L := by
          dsimp only [L]
          have hnn : 0 ≤ (((d + 1 + 1 : ℕ) : ℝ) * Real.log (4 * (n : ℝ))) := by positivity
          linarith
        linarith
      have hslack :
          98 * L ≤
            512 * (((2 : ℝ)⁻¹) ^ (d + 1)) * (4 : ℝ) ^ (3 * (d + 1)) * (n : ℝ) ^ (2 * (d + 1)) *
              ((n : ℝ) / η) ^ 2 * L := by
        have hdiv_ge : 72 ≤ (n : ℝ) / η := by rw [le_div_iff₀ hη]; nlinarith
        have hnd2_ge : 1 ≤ ((n : ℝ) / η) ^ 2 := by nlinarith
        have hpow_ge : (1 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (d + 1) * (4 : ℝ) ^ (3 * (d + 1)) := by
          have h4 : (4 : ℝ) ^ (3 * (d + 1)) = (64 : ℝ) ^ (d + 1) := by
            rw [pow_mul]; norm_num
          rw [h4, ← mul_pow]
          have h32 : (1 : ℝ) ≤ (2 : ℝ)⁻¹ * 64 := by norm_num
          exact one_le_pow₀ h32
        have hpown_ge : (1 : ℝ) ≤ (n : ℝ) ^ (2 * (d + 1)) := one_le_pow₀ hn_r
        have h1 : (1 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (d + 1) * (4 : ℝ) ^ (3 * (d + 1)) *
            (n : ℝ) ^ (2 * (d + 1)) := by
          simpa using mul_le_mul hpow_ge hpown_ge (by positivity) (by positivity)
        have hprod_ge : (1 : ℝ) ≤
            ((2 : ℝ)⁻¹) ^ (d + 1) * (4 : ℝ) ^ (3 * (d + 1)) * (n : ℝ) ^ (2 * (d + 1)) *
              ((n : ℝ) / η) ^ 2 := by
          simpa using mul_le_mul h1 hnd2_ge (by positivity) (by positivity)
        have hcoeff_ge : (98 : ℝ) ≤
            512 * (((2 : ℝ)⁻¹) ^ (d + 1)) * (4 : ℝ) ^ (3 * (d + 1)) * (n : ℝ) ^ (2 * (d + 1)) *
              ((n : ℝ) / η) ^ 2 := by
          have h512 : (512 : ℝ) ≤ 512 * (((2 : ℝ)⁻¹) ^ (d + 1) * (4 : ℝ) ^ (3 * (d + 1)) *
              (n : ℝ) ^ (2 * (d + 1)) * ((n : ℝ) / η) ^ 2) := by
            simpa using mul_le_mul_of_nonneg_left hprod_ge (by norm_num : (0 : ℝ) ≤ 512)
          simp only [mul_assoc] at h512 ⊢
          linarith
        exact mul_le_mul_of_nonneg_right hcoeff_ge (by linarith)
      have hcoeff_eq :
          (2 - ((2 : ℝ)⁻¹) ^ d) + ((2 : ℝ)⁻¹) ^ (d + 1) = 2 - ((2 : ℝ)⁻¹) ^ (d + 1) := by
        rw [pow_succ]; ring
      have hdiff :
          512 * (2 - ((2 : ℝ)⁻¹) ^ d) * (4 : ℝ) ^ (3 * (d + 1)) * (n : ℝ) ^ (2 * (d + 1)) *
            ((n : ℝ) / η) ^ 2 * L +
          512 * (((2 : ℝ)⁻¹) ^ (d + 1)) * (4 : ℝ) ^ (3 * (d + 1)) * (n : ℝ) ^ (2 * (d + 1)) *
            ((n : ℝ) / η) ^ 2 * L =
          512 * (2 - ((2 : ℝ)⁻¹) ^ (d + 1)) * (4 : ℝ) ^ (3 * (d + 1)) * (n : ℝ) ^ (2 * (d + 1)) *
            ((n : ℝ) / η) ^ 2 * L := by
        set C : ℝ := (4 : ℝ) ^ (3 * (d + 1)) * (n : ℝ) ^ (2 * (d + 1)) * ((n : ℝ) / η) ^ 2 * L
        have hlin :
            512 * (2 - ((2 : ℝ)⁻¹) ^ d) * C + 512 * (((2 : ℝ)⁻¹) ^ (d + 1)) * C =
            512 * ((2 - ((2 : ℝ)⁻¹) ^ d) + ((2 : ℝ)⁻¹) ^ (d + 1)) * C := by ring
        have hgoal :
            512 * (2 - ((2 : ℝ)⁻¹) ^ d) * C + 512 * (((2 : ℝ)⁻¹) ^ (d + 1)) * C =
            512 * (2 - ((2 : ℝ)⁻¹) ^ (d + 1)) * C := by
          rw [hlin, hcoeff_eq]
        simpa only [C, mul_assoc] using hgoal
      linarith [hq_r, hrec_bound, hK3_bound, hslack, hdiff]
    · simp only [QuantumQueryProtocol.maxQueries_pure, Nat.cast_zero]
      have h2_ge : 0 ≤ 2 - ((2 : ℝ)⁻¹) ^ (d + 1) := by
        have hle : ((2 : ℝ)⁻¹) ^ (d + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith
      positivity

/-- Core correctness induction for `hierarchyLearnerCore n d η δ`:
when `72 n η < 1`, achieves `D(M, M') ≤ 36 n η` with failure probability `≤ δ`;
otherwise returns `I` with `D(M, I) ≤ 1 ≤ 72 n η` deterministically. -/
theorem hierarchyLearnerCore_failure_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ (d : ℕ) {η δ : ℝ}, 0 < η → 0 < δ → δ < 1 →
      ∀ {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
        (hMk : M ∈ matchgateHierarchy n (d + 2)),
        let hM := mem_unitaryGroup_of_mem_matchgateHierarchy hMk
        ((hierarchyLearnerCore n d η δ).run M hM).toOuterMeasure
          {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
            distPhaseInsens M M' ≤ if 72 * (n : ℝ) * η < 1 then 36 * (n : ℝ) * η
              else 72 * (n : ℝ) * η}ᶜ ≤
          ENNReal.ofReal δ
  | 0, η, δ, hη, hδ0, hδ1, M, hM2 => by
    intro hM
    rcases thm_m2_learn hn hη hδ0 hδ1 hM2 with ⟨hprob, _⟩
    have hsub :
        {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
          distPhaseInsens M M' ≤ 36 * (n : ℝ) * η} ⊆
        {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
          distPhaseInsens M M' ≤ if 72 * (n : ℝ) * η < 1 then 36 * (n : ℝ) * η
            else 72 * (n : ℝ) * η} := by
      rintro M' ⟨hU, hd⟩
      refine ⟨hU, ?_⟩
      split_ifs <;> linarith [mul_nonneg (Nat.cast_nonneg n) (le_of_lt hη)]
    have hgood :
        1 - δ ≤ (((gaussianLearner n η δ).run M hM).toOuterMeasure
          {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
            distPhaseInsens M M' ≤ if 72 * (n : ℝ) * η < 1 then 36 * (n : ℝ) * η
              else 72 * (n : ℝ) * η}).toReal := by
      have hmono := ((gaussianLearner n η δ).run M hM).toOuterMeasure.mono hsub
      have htoReal := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hmono
      exact le_trans hprob htoReal
    have hcompl := toOuterMeasure_toReal_add_compl ((gaussianLearner n η δ).run M hM)
      {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
        distPhaseInsens M M' ≤ if 72 * (n : ℝ) * η < 1 then 36 * (n : ℝ) * η
          else 72 * (n : ℝ) * η}
    have hfail_r :
        (((gaussianLearner n η δ).run M hM).toOuterMeasure
          {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
            distPhaseInsens M M' ≤ if 72 * (n : ℝ) * η < 1 then 36 * (n : ℝ) * η
              else 72 * (n : ℝ) * η}ᶜ).toReal ≤ δ := by linarith
    rw [hierarchyLearnerCore, ← ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hfail_r
  | d + 1, η, δ, hη, hδ0, hδ1, M, hMk => by
    intro hM
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    by_cases hsmall : 72 * (n : ℝ) * η < 1
    · rw [ite_eq_left hsmall, hierarchyLearnerCore, ite_eq_left ⟨hn, hsmall⟩]
      set η' : ℝ := η / (4 * Real.sqrt n)
      set δ' : ℝ := δ / (4 * (n : ℝ))
      have hη'_pos : 0 < η' := by positivity
      have hδ'_pos : 0 < δ' := by positivity
      have hδ'_lt1 : δ' < 1 := by
        dsimp only [δ']; rw [div_lt_one (by positivity)]; linarith
      have hsmall' : 72 * (n : ℝ) * η' < 1 := by
        dsimp only [η']
        have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
          have h1 : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
          have hge1 : 1 ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_r
          nlinarith
        have heq : 72 * (n : ℝ) * (η / (4 * Real.sqrt n)) = 18 * Real.sqrt n * η := by
          have hne : Real.sqrt n ≠ 0 := by positivity
          have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
          field_simp [hne]
          nlinarith
        rw [heq]
        nlinarith
      let goodVec : Set (Fin (2 * n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
        {MhatVec | ∀ μ : Fin (2 * n),
          MhatVec μ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
          distPhaseInsens (M * majorana μ * Mᴴ) (MhatVec μ) ≤ 36 * (n : ℝ) * η'}
      have hfail_vec :
          ((QuantumQueryProtocol.seqFin fun μ : Fin (2 * n) =>
            (hierarchyLearnerCore n d η' δ').conjugateOracle μ).run M hM).toOuterMeasure
            goodVecᶜ ≤ ENNReal.ofReal (δ / 2) := by
        have hsingle : ∀ μ : Fin (2 * n),
            (((hierarchyLearnerCore n d η' δ').conjugateOracle μ).run M hM).toOuterMeasure
              {A | A ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
                distPhaseInsens (M * majorana μ * Mᴴ) A ≤ 36 * (n : ℝ) * η'}ᶜ ≤
              ENNReal.ofReal δ' := by
          intro μ
          have hMμ_k : M * majorana μ * Mᴴ ∈ matchgateHierarchy n (d + 2) :=
            conj_majorana_mem_matchgateHierarchy hMk μ
          have hMμ := mem_unitaryGroup_of_mem_matchgateHierarchy hMμ_k
          rw [QuantumQueryProtocol.run_conjugateOracle μ hM hMμ]
          have hih := hierarchyLearnerCore_failure_le hn d hη'_pos hδ'_pos hδ'_lt1 hMμ_k
          rwa [ite_eq_left hsmall'] at hih
        have hseq := QuantumQueryProtocol.toOuterMeasure_run_seqFin_compl_le hM
          (fun μ : Fin (2 * n) => (hierarchyLearnerCore n d η' δ').conjugateOracle μ)
          (fun μ => {A | A ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
            distPhaseInsens (M * majorana μ * Mᴴ) A ≤ 36 * (n : ℝ) * η'})
          (fun _ => ENNReal.ofReal δ')
          hsingle
        refine le_trans hseq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [δ']
        push_cast
        have hne : (n : ℝ) ≠ 0 := by positivity
        field_simp [hne]
        ring_nf
        exact le_refl _
      let goodOut : Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
        {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
          distPhaseInsens M M' ≤ 36 * (n : ℝ) * η}
      rw [QuantumQueryProtocol.run_bind]
      refine le_trans (toOuterMeasure_bind_failure_le
        ((QuantumQueryProtocol.seqFin fun μ : Fin (2 * n) =>
          (hierarchyLearnerCore n d η' δ').conjugateOracle μ).run M hM) _
        goodVec goodOutᶜ (ENNReal.ofReal (δ / 2)) ?_) ?_
      · intro MhatVec _ hvec
        let Mtilde : Fin (2 * n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
          fun μ => phaseFix (MhatVec μ) • MhatVec μ
        let M'' := reconstructUnitary Mtilde
        have hM'' := reconstructUnitary_mem_unitaryGroup Mtilde
        have hε_sub_le : 36 * (n : ℝ) * η' ≤ 1 / 2 := by linarith
        have hphase : ∀ μ : Fin (2 * n),
            ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
              distPlus ((s : ℂ) • (M * majorana μ * Mᴴ)) (Mtilde μ) ≤
                Real.sqrt 2 * (36 * (n : ℝ) * η') := by
          intro μ
          have hMμ_u := mem_unitaryGroup_of_mem_matchgateHierarchy
            (conj_majorana_mem_matchgateHierarchy hMk μ)
          have hMμ_h : Matrix.IsHermitian (M * majorana μ * Mᴴ) := by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose, majorana_conjTranspose, Matrix.mul_assoc]
          rcases phase_recovery_of_isHermitian_unitary hMμ_u hMμ_h (hvec μ).1
            (by positivity) hε_sub_le (hvec μ).2 with ⟨α, hα, hd⟩
          rcases hα with rfl | rfl
          · exact ⟨1, Or.inl rfl, by simpa [Mtilde] using hd⟩
          · exact ⟨-1, Or.inr rfl, by simpa [Mtilde] using hd⟩
        choose t ht ht_dist using hphase
        let P : Finset (Fin (2 * n)) := rowSignSet t
        have hMP_u : M * majoranaMonomial P ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
          mul_mem hM (majoranaMonomial_mem_unitaryGroup P)
        have hMP_approx : ∀ μ : Fin (2 * n),
            distPlus ((M * majoranaMonomial P) * majorana μ * (M * majoranaMonomial P)ᴴ)
              (Mtilde μ) ≤ Real.sqrt 2 * (36 * (n : ℝ) * η') := by
          intro μ
          have hconj :
              (M * majoranaMonomial P) * majorana μ * (M * majoranaMonomial P)ᴴ =
              (t μ : ℂ) • (M * majorana μ * Mᴴ) := by
            rw [Matrix.conjTranspose_mul]
            calc
              M * majoranaMonomial P * majorana μ * ((majoranaMonomial P)ᴴ * Mᴴ)
                  = M * (majoranaMonomial P * majorana μ * (majoranaMonomial P)ᴴ) * Mᴴ := by
                    simp only [Matrix.mul_assoc]
              _ = M * ((t μ : ℂ) • majorana μ) * Mᴴ := by rw [majoranaMonomial_rowSignSet_conj ht μ]
              _ = (t μ : ℂ) • (M * majorana μ * Mᴴ) := by rw [Matrix.mul_smul, Matrix.smul_mul]
          rw [hconj]
          exact ht_dist μ
        have hdist_M'' : distPhaseInsens (M * majoranaMonomial P) M'' ≤ 36 * (n : ℝ) * η := by
          have hrec := distPhaseInsens_reconstructUnitary_le hMP_u Mtilde (by positivity) hMP_approx
          have heq : 2 * Real.sqrt 2 * Real.sqrt n * (36 * (n : ℝ) * η') =
              18 * Real.sqrt 2 * (n : ℝ) * η := by
            dsimp only [η']
            have hne : Real.sqrt n ≠ 0 := by positivity
            field_simp [hne]
            ring
          have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
            have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            nlinarith [Real.sqrt_nonneg 2]
          rw [heq] at hrec
          have hnη : 0 ≤ (n : ℝ) * η := by positivity
          nlinarith
        have hprob_P : (3 / 4 : ℝ) ≤ ((step3Circuit M'' hM'').bellPMF M hM P).toReal := by
          rw [step3Circuit_bellPMF_apply hM hM'' P]
          have hhalf : distPhaseInsens (M * majoranaMonomial P) M'' ≤ 1 / 2 := by linarith
          have hsq : distPhaseInsens (M * majoranaMonomial P) M'' ^ 2 ≤ 1 / 4 := by
            nlinarith [distPhaseInsens_nonneg (M * majoranaMonomial P) M'']
          linarith
        rw [QuantumQueryProtocol.run_map, QuantumQueryProtocol.run_repeatMeasureBell,
            PMF.toOuterMeasure_map_apply]
        have hsub :
            ((fun ω : Fin (step3Shots (δ / 2)) → Finset (Fin (2 * n)) =>
                M'' * (majoranaMonomial (empiricalMode ω))ᴴ) ⁻¹' goodOutᶜ) ⊆
            {ω : Fin (step3Shots (δ / 2)) → Finset (Fin (2 * n)) | empiricalMode ω ≠ P} := by
          intro ω hω heq
          apply hω
          change M'' * (majoranaMonomial (empiricalMode ω))ᴴ ∈ Matrix.unitaryGroup _ ℂ ∧
            distPhaseInsens M (M'' * (majoranaMonomial (empiricalMode ω))ᴴ) ≤ 36 * (n : ℝ) * η
          rw [heq]
          have hP_u : (majoranaMonomial P)ᴴ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
                Matrix.conjTranspose_conjTranspose]
            have h := Matrix.mem_unitaryGroup_iff'.mp (majoranaMonomial_mem_unitaryGroup P)
            rwa [Matrix.star_eq_conjTranspose] at h
          refine ⟨mul_mem hM'' hP_u, ?_⟩
          have hinv : distPhaseInsens M (M'' * (majoranaMonomial P)ᴴ) =
              distPhaseInsens (M * majoranaMonomial P) M'' := by
            have h1 := distPhaseInsens_mul_right_unitary (majoranaMonomial_mem_unitaryGroup P)
              hM (mul_mem hM'' hP_u)
            have hP_mul : (majoranaMonomial P)ᴴ * majoranaMonomial P = 1 := by
              have h := Matrix.mem_unitaryGroup_iff'.mp (majoranaMonomial_mem_unitaryGroup P)
              rwa [Matrix.star_eq_conjTranspose] at h
            rw [Matrix.mul_assoc, hP_mul, mul_one] at h1
            exact h1.symm
          rw [hinv]
          exact hdist_M''
        refine le_trans ((Cslib.Probability.PMF.pi _).toOuterMeasure.mono hsub) ?_
        have hmaj := majority_mode_amplification (m := step3Shots (δ / 2))
          (step3Shots_pos (δ / 2)) ((step3Circuit M'' hM'').bellPMF M hM) hprob_P
        refine le_trans hmaj (ENNReal.ofReal_le_ofReal ?_)
        have hK3_ge : 32 * Real.log (6 / (δ / 2)) ≤ (step3Shots (δ / 2) : ℝ) :=
          le_step3Shots (δ / 2)
        have hexp_le : -(step3Shots (δ / 2) : ℝ) / 32 ≤ -Real.log (6 / (δ / 2)) := by linarith
        have h12_pos : 0 < 6 / (δ / 2) := by positivity
        have hexp_b : Real.exp (-(step3Shots (δ / 2) : ℝ) / 32) ≤ δ / 12 := by
          calc
            Real.exp (-(step3Shots (δ / 2) : ℝ) / 32)
                ≤ Real.exp (-Real.log (6 / (δ / 2))) := Real.exp_le_exp.mpr hexp_le
            _ = (6 / (δ / 2))⁻¹ := by rw [Real.exp_neg, Real.exp_log h12_pos]
            _ = δ / 12 := by field_simp [ne_of_gt hδ0]; ring
        linarith
      · refine le_trans (add_le_add hfail_vec (le_refl _)) ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal (by linarith)
    · have hnot : ¬(1 ≤ n ∧ 72 * (n : ℝ) * η < 1) := fun h => hsmall h.2
      rw [ite_eq_right hsmall, hierarchyLearnerCore, ite_eq_right hnot,
          QuantumQueryProtocol.run_pure, PMF.toOuterMeasure_pure_apply]
      push Not at hsmall
      have h1good : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∈
          {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
            distPhaseInsens M M' ≤ 72 * (n : ℝ) * η} := by
        refine ⟨one_mem _, ?_⟩
        have hd1 : distPhaseInsens M 1 ≤ 1 := by
          have hsq := distPhaseInsens_sq_eq_one_sub_norm_sq_trace hM (one_mem _)
          have hle : distPhaseInsens M 1 ^ 2 ≤ 1 := by
            linarith [sq_nonneg ‖(2 ^ n : ℂ)⁻¹ * (Mᴴ * 1).trace‖]
          nlinarith [distPhaseInsens_nonneg M 1]
        linarith
      simp [h1good]

/-- **Theorem 2** (`main.tex:459-462`): Learning any level `k ≥ 2` of the Matchgate Hierarchy.
For every `k ≥ 2`, `n ≥ 1`, `0 < η`, `0 < δ < 1`, and every `M ∈ ℳ_k`, the adaptive quantum
query learner `hierarchyLearner n k η δ` outputs a unitary `M' ∈ U(2^n)` satisfying
`D(M, M') ≤ 72 n η` (and hence `≤ 72 n³ η`) with probability `≥ 1 - δ`, using at most
`1024 · 4^{3(k-2)} · n^{2(k-2)} · (n/η)² · ((k-1) log(4n) + log(1/δ) + 1)` queries
(`Õ(4^{3(k-2)} n^{2(k-2)} (n/η)²)`). -/
theorem thm_mk_learn {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) {η δ : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hMk : M ∈ matchgateHierarchy n k) :
    let hM := mem_unitaryGroup_of_mem_matchgateHierarchy hMk
    1 - δ ≤
      (((hierarchyLearner n k η δ).run M hM).toOuterMeasure
        {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
          distPhaseInsens M M' ≤ 72 * (n : ℝ) ^ 3 * η}).toReal ∧
    ((hierarchyLearner n k η δ).maxQueries : ℝ) ≤
      1024 * (4 : ℝ) ^ (3 * (k - 2)) * (n : ℝ) ^ (2 * (k - 2)) * ((n : ℝ) / η) ^ 2 *
        (((k - 1 : ℕ) : ℝ) * Real.log (4 * (n : ℝ)) + Real.log (1 / δ) + 1) := by
  intro hM
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hk_sub2 : 2 + d - 2 = d := by omega
  have hk_sub1 : 2 + d - 1 = d + 1 := by omega
  have hMk' : M ∈ matchgateHierarchy n (d + 2) := by rwa [add_comm]
  constructor
  · have hfail := hierarchyLearnerCore_failure_le hn d hη hδ0 hδ1 hMk'
    have hsub :
        {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
          distPhaseInsens M M' ≤ if 72 * (n : ℝ) * η < 1 then 36 * (n : ℝ) * η
            else 72 * (n : ℝ) * η} ⊆
        {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
          distPhaseInsens M M' ≤ 72 * (n : ℝ) ^ 3 * η} := by
      rintro M' ⟨hU, hd⟩
      refine ⟨hU, ?_⟩
      have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
      split_ifs at hd <;> nlinarith
    have hfail2 :
        ((hierarchyLearner n (2 + d) η δ).run M hM).toOuterMeasure
          {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
            distPhaseInsens M M' ≤ 72 * (n : ℝ) ^ 3 * η}ᶜ ≤ ENNReal.ofReal δ := by
      rw [hierarchyLearner, hk_sub2]
      exact le_trans (((hierarchyLearnerCore n d η δ).run M hM).toOuterMeasure.mono
        (Set.compl_subset_compl.mpr hsub)) hfail
    have hcompl := toOuterMeasure_toReal_add_compl ((hierarchyLearner n (2 + d) η δ).run M hM)
      {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
        distPhaseInsens M M' ≤ 72 * (n : ℝ) ^ 3 * η}
    have hle : (((hierarchyLearner n (2 + d) η δ).run M hM).toOuterMeasure
        {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
          distPhaseInsens M M' ≤ 72 * (n : ℝ) ^ 3 * η}ᶜ).toReal ≤ δ := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfail2
      rwa [ENNReal.toReal_ofReal (le_of_lt hδ0)] at h1
    linarith
  · rw [hierarchyLearner, hk_sub2, hk_sub1]
    have hq := hierarchyLearnerCore_maxQueries_le hn d hη hδ0 hδ1
    have hcoeff : 512 * (2 - ((2 : ℝ)⁻¹) ^ d) ≤ 1024 := by
      have hpos : 0 ≤ ((2 : ℝ)⁻¹) ^ d := by positivity
      linarith
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog4n_nn : 0 ≤ Real.log (4 * (n : ℝ)) := Real.log_nonneg (by linarith)
    have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    have hfac_nn :
        0 ≤ (4 : ℝ) ^ (3 * d) * (n : ℝ) ^ (2 * d) * ((n : ℝ) / η) ^ 2 *
          (((d + 1 : ℕ) : ℝ) * Real.log (4 * (n : ℝ)) + Real.log (1 / δ) + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcoeff hfac_nn
    linarith

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate witness for **Theorem 1** (`thm_gaussian_learn`): on `n = 2`
qubits, the non-identity fermionic Gaussian rotation `M = exp(i H(h))` generated by a nonzero
skew-symmetric `4 × 4` matrix `h` satisfies all hypotheses of `thm_gaussian_learn` with
`η = 1/1000`, `δ = 1/10`. -/
theorem thm_gaussian_learn_nondegenerate_witness :
    ∃ (M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (hMG : M ∈ gaussianGroup 2),
      M ≠ 1 ∧
      let hM := mem_unitaryGroup_of_mem_matchgateHierarchy
        (gaussianGroup_subset_matchgateHierarchy_two 2 hMG)
      1 - (1 / 10 : ℝ) ≤
        (((gaussianLearner 2 (1 / 1000) (1 / 10)).run M hM).toOuterMeasure
          {M' | M' ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ ∧
            distPhaseInsens M M' ≤ 36 * (2 : ℝ) ^ 3 * (1 / 1000)}).toReal := by
  rcases exists_ne_one_mem_gaussianGroup (n := 2) (by omega) with ⟨M, hne1, hMG⟩
  refine ⟨M, hMG, hne1, ?_⟩
  exact (thm_gaussian_learn (n := 2) (by omega) (by norm_num : (0 : ℝ) < 1 / 1000)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1) hMG).1

/-- Unconditional non-degenerate witness for **Theorem 2** (`thm_mk_learn`): on `n = 2` qubits at
level `k = 3`, `swapGate ∈ ℳ₃ \ ℳ₂` satisfies all hypotheses of `thm_mk_learn` with
`η = 1/1000`, `δ = 1/10`. -/
theorem thm_mk_learn_nondegenerate_witness :
    swapGate ∈ matchgateHierarchy 2 3 ∧ swapGate ∉ matchgateHierarchy 2 2 ∧
    let hM := mem_unitaryGroup_of_mem_matchgateHierarchy swapGate_mem_matchgateHierarchy_three
    1 - (1 / 10 : ℝ) ≤
      (((hierarchyLearner 2 3 (1 / 1000) (1 / 10)).run swapGate hM).toOuterMeasure
        {M' | M' ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ ∧
          distPhaseInsens swapGate M' ≤ 72 * (2 : ℝ) ^ 3 * (1 / 1000)}).toReal := by
  refine ⟨swapGate_mem_matchgateHierarchy_three, swapGate_not_mem_matchgateHierarchy_two, ?_⟩
  exact (thm_mk_learn (n := 2) (k := 3) (by omega) (by omega) (by norm_num : (0 : ℝ) < 1 / 1000)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)
    swapGate_mem_matchgateHierarchy_three).1

end Papers.arxiv_2407_12649
