module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dror Baron, Hrushikesh Pramod Patil,
   Huiyang Zhou, "Maximum Likelihood Quantum Error Mitigation for Algorithms with a Single
   Correct Output", arXiv:2402.11830 (v1), https://arxiv.org/abs/2402.11830, DOI:
   https://doi.org/10.1109/QCE60285.2024.00024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11830.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Likelihood Quantum Error Mitigation: Main Optimality Theorems

Formalization of the main maximum likelihood (ML) and maximum a posteriori (MAP) optimality
results in Baron, Patil, and Zhou, *Maximum Likelihood Quantum Error Mitigation for Algorithms
with a Single Correct Output* (`arXiv:2402.11830v1`), Sections III.A, III.C, III.E, and IV.A,
verified under standard Lean axioms.

## Main declarations

- `mlLikelihood_dmcExtend_eq_prod`, `mlLikelihood_dmcExtend_update`,
  `isMLEstimator_dmcExtend_of_pointwise`: product-channel likelihood factorization across qubits
  and coordinatewise maximization (Sections III.A and IV.A).
- `qmv_isMLEstimator`: ML optimality of qubit-wise majority vote (QMV) under symmetric
  independent bit-flip noise with flip probability `0 ≤ p < 1 / 2` (Theorem 1, Section III.A).
- `isMLEstimator_symQubitChannel_iff`, `qmv_unique_isMLEstimator_of_odd`,
  `qmv_isMAPEstimator_uniform`: exact characterization of symmetric ML estimators, uniqueness
  for odd shot count `S`, and uniform-prior MAP optimality (Section III.A).
- `not_qmv_isMLEstimator_of_half_lt`, `qmv_not_isMLEstimator_of_half_lt`: reversal and failure
  of QMV when the bit-flip probability exceeds `1 / 2` (Section III.A).
- `asymWeightedVote_isMLEstimator`, `log_singleQubitLikelihood_asym_ratio`,
  `asymWeightedVote_self_eq_qmv`: ML optimality of the weighted vote for asymmetric bit-flip
  noise and reduction to QMV in the symmetric regime (Section III.C).
- `antipodalPairPMF`, `antipodal_marginal_bit_prob`, `adjParity`,
  `antipodal_reconstruct_unique`, `adjParity_flip_prob`, `slidingWindowParityVote`,
  `slidingWindowParityVote_isMLEstimator`: two-antipodal-output marginal ambiguity and
  sliding-window adjacent parity majority vote (Section III.E).
-/

public section

namespace Papers.arxiv_2402_11830

open scoped ENNReal NNReal BigOperators
open InformationTheory

/-! ### Private Algebraic and Product-PMF Helpers -/

private lemma pow_mul_pow_le_swap {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) {a b : ℕ} (hab : a ≤ b) :
    p ^ b * q ^ a ≤ p ^ a * q ^ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h1 : p ^ (a + k) * q ^ a = (p ^ a * q ^ a) * p ^ k := by ring
  have h2 : p ^ a * q ^ (a + k) = (p ^ a * q ^ a) * q ^ k := by ring
  rw [h1, h2]
  have hq : 0 ≤ q := le_trans hp hpq
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpq k) (by positivity)

private lemma pow_mul_pow_lt_swap {p q : ℝ} (hp : 0 < p) (hpq : p < q) {a b : ℕ} (hab : a < b) :
    p ^ b * q ^ a < p ^ a * q ^ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  have h1 : p ^ (a + 1 + k) * q ^ a = (p ^ a * q ^ a) * p ^ (k + 1) := by ring
  have h2 : p ^ a * q ^ (a + 1 + k) = (p ^ a * q ^ a) * q ^ (k + 1) := by ring
  rw [h1, h2]
  have hq : 0 < q := lt_trans hp hpq
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hpq hp.le (Nat.succ_ne_zero k)) (by positivity)

private lemma filter_not_eq_false_eq_true {n S : ℕ} (Y : Fin S → Fin n → Bool) (i : Fin n) :
    (Finset.univ.filter fun s : Fin S ↦ ¬ Y s i = false) =
      Finset.univ.filter fun s : Fin S ↦ Y s i = true := by
  ext s
  cases Y s i <;> simp

private lemma filter_not_eq_true_eq_false {n S : ℕ} (Y : Fin S → Fin n → Bool) (i : Fin n) :
    (Finset.univ.filter fun s : Fin S ↦ ¬ Y s i = true) =
      Finset.univ.filter fun s : Fin S ↦ Y s i = false := by
  ext s
  cases Y s i <;> simp

private lemma pmf_sum_bool (μ : PMF Bool) : ∑ b : Bool, μ b = 1 := by
  have h := μ.tsum_coe
  rwa [tsum_fintype] at h

private lemma sum_pi_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → PMF Bool) :
    ∑ y : ι → Bool, ∏ j : ι, g j (y j) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ ↦ pmf_sum_bool (g j)

private lemma map_eval_pi {m : ℕ} (g : Fin m → PMF Bool) (i : Fin m) :
    (PMF.pi g).map (fun y ↦ y i) = g i := by
  ext b
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [PMF.pi_apply]
  let e : (Fin m → Bool) ≃ Bool × ({j : Fin m // j ≠ i} → Bool) :=
    Equiv.piSplitAt i (fun _ ↦ Bool)
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  have hval : ∀ (c : Bool) (y' : {j : Fin m // j ≠ i} → Bool),
      e.symm (c, y') i = c := fun c y' ↦ by
    simp [e]
  have hprod : ∀ (c : Bool) (y' : {j : Fin m // j ≠ i} → Bool),
      ∏ j : Fin m, g j (e.symm (c, y') j) =
        g i c * ∏ j : {j : Fin m // j ≠ i}, g j.1 (y' j) := fun c y' ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hval]
    congr 1
    refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using h)
      (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩) ?_
    intro j hj
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [e, hne]
  simp_rw [hval, hprod]
  rw [Fintype.sum_eq_single b (fun c hc ↦ by simp [hc.symm])]
  simp only [↓reduceIte, ← Finset.mul_sum]
  rw [sum_pi_eq_one (fun j : {j : Fin m // j ≠ i} ↦ g j.1), mul_one]

private lemma map_pair_pi {m : ℕ} (g : Fin m → PMF Bool) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂)
    (b₁ b₂ : Bool) :
    ((PMF.pi g).map fun y ↦ (y i₁, y i₂)) (b₁, b₂) = g i₁ b₁ * g i₂ b₂ := by
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [PMF.pi_apply]
  let e₁ : (Fin m → Bool) ≃ Bool × ({j : Fin m // j ≠ i₁} → Bool) :=
    Equiv.piSplitAt i₁ (fun _ ↦ Bool)
  let i₂' : {j : Fin m // j ≠ i₁} := ⟨i₂, hne.symm⟩
  let e₂ : ({j : Fin m // j ≠ i₁} → Bool) ≃
      Bool × ({k : {j : Fin m // j ≠ i₁} // k ≠ i₂'} → Bool) :=
    Equiv.piSplitAt i₂' (fun _ ↦ Bool)
  let e : (Fin m → Bool) ≃
      Bool × Bool × ({k : {j : Fin m // j ≠ i₁} // k ≠ i₂'} → Bool) :=
    e₁.trans (Equiv.prodCongr (Equiv.refl Bool) e₂)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have h1 : ∀ (c₁ c₂ : Bool) (y'' : {k : {j : Fin m // j ≠ i₁} // k ≠ i₂'} → Bool),
      e.symm (c₁, c₂, y'') i₁ = c₁ := fun c₁ c₂ y'' ↦ by
    simp [e, e₁]
  have h2 : ∀ (c₁ c₂ : Bool) (y'' : {k : {j : Fin m // j ≠ i₁} // k ≠ i₂'} → Bool),
      e.symm (c₁, c₂, y'') i₂ = c₂ := fun c₁ c₂ y'' ↦ by
    simp [e, e₁, e₂, i₂', hne.symm]
  have hprod : ∀ (c₁ c₂ : Bool) (y'' : {k : {j : Fin m // j ≠ i₁} // k ≠ i₂'} → Bool),
      ∏ j : Fin m, g j (e.symm (c₁, c₂, y'') j) =
        g i₁ c₁ * g i₂ c₂ *
          ∏ k : {k : {j : Fin m // j ≠ i₁} // k ≠ i₂'}, g k.1.1 (y'' k) := fun c₁ c₂ y'' ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁), h1]
    have hi₂ : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi₂, h2, ← mul_assoc]
    congr 1
    refine Finset.prod_bij
      (fun j hj ↦
        ⟨⟨j, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)⟩,
          fun h ↦ Finset.ne_of_mem_erase hj (congrArg Subtype.val h)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by simpa using congrArg (fun x ↦ x.1.1) h)
      (fun k _ ↦
        ⟨k.1.1,
          Finset.mem_erase.mpr
            ⟨fun h ↦ k.2 (Subtype.ext h), Finset.mem_erase.mpr ⟨k.1.2, Finset.mem_univ _⟩⟩,
          by ext; rfl⟩)
      ?_
    intro j hj
    have hj2 : j ≠ i₂ := Finset.ne_of_mem_erase hj
    have hj1 : j ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    have hsub : (⟨j, hj1⟩ : {j : Fin m // j ≠ i₁}) ≠ i₂' := fun h ↦ hj2 (congrArg Subtype.val h)
    simp [e, e₁, e₂, hj1, hsub]
  simp_rw [Fintype.sum_prod_type, h1, h2, hprod]
  rw [Fintype.sum_eq_single b₁ (fun c₁ hc₁ ↦ by
    refine Finset.sum_eq_zero fun c₂ _ ↦ Finset.sum_eq_zero fun y'' _ ↦ ?_
    simp [hc₁.symm])]
  rw [Fintype.sum_eq_single b₂ (fun c₂ hc₂ ↦ by
    refine Finset.sum_eq_zero fun y'' _ ↦ ?_
    simp [hc₂.symm])]
  simp only [↓reduceIte, ← Finset.mul_sum]
  rw [sum_pi_eq_one (fun k : {k : {j : Fin m // j ≠ i₁} // k ≠ i₂'} ↦ g k.1.1), mul_one]

/-! ### Section 1: Product-Channel Likelihood Factorization -/

/-- Factorization of the `S`-shot ML likelihood over independent qubit channels:
`f_{ML}(z) = ∏_{i=1}^n f_{ML}^{(i)}(z_i)` (Sections III.A and IV.A). -/
theorem mlLikelihood_dmcExtend_eq_prod {n S : ℕ} (W : DiscreteChannel Bool Bool)
    (Y : Fin S → Fin n → Bool) (z : Fin n → Bool) :
    mlLikelihood (dmcExtend n W) Y z =
      ∏ i : Fin n, singleQubitLikelihood W (fun s ↦ Y s i) (z i) := by
  rw [mlLikelihood_eq_prod]
  have hstep : ∀ s : Fin S,
      (dmcExtend n W z (Y s)).toReal = ∏ i : Fin n, (W (z i) (Y s i)).toReal := fun s ↦ by
    rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [hstep]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [singleQubitLikelihood_eq_prod]

/-- Coordinatewise likelihood splitting when fixing all entries except qubit `i` and varying
coordinate `i` to `b` (Section IV.A). -/
theorem mlLikelihood_dmcExtend_update {n S : ℕ} (W : DiscreteChannel Bool Bool)
    (Y : Fin S → Fin n → Bool) (z : Fin n → Bool) (i : Fin n) (b : Bool) :
    mlLikelihood (dmcExtend n W) Y (Function.update z i b) =
      singleQubitLikelihood W (fun s ↦ Y s i) b *
        ∏ j ∈ Finset.univ.erase i, singleQubitLikelihood W (fun s ↦ Y s j) (z j) := by
  rw [mlLikelihood_dmcExtend_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Pointwise maximization of single-qubit likelihoods implies global ML optimality for the
independent product channel `dmcExtend n W` (Section IV.A). -/
theorem isMLEstimator_dmcExtend_of_pointwise {n S : ℕ} (W : DiscreteChannel Bool Bool)
    (Y : Fin S → Fin n → Bool) (zHat : Fin n → Bool)
    (h : ∀ (i : Fin n) (b : Bool),
      singleQubitLikelihood W (fun s ↦ Y s i) b ≤
        singleQubitLikelihood W (fun s ↦ Y s i) (zHat i)) :
    IsMLEstimator (dmcExtend n W) Y zHat := by
  rw [isMLEstimator_iff]
  intro z
  rw [mlLikelihood_dmcExtend_eq_prod, mlLikelihood_dmcExtend_eq_prod]
  exact Finset.prod_le_prod₀ (fun i _ ↦ singleQubitLikelihood_nonneg W _ _) fun i _ ↦ h i (z i)

/-! ### Section 2: Symmetric Noise Likelihood and Theorem 1 (QMV Optimality) -/

/-- Closed-form symmetric single-qubit likelihood at `z_i = 0` (`false`):
`f_{ML}^{(i)}(0) = p^{N_{1i}} (1 - p)^{N_{0i}}` (Section IV.A). -/
theorem singleQubitLikelihood_sym_false {n S : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Y : Fin S → Fin n → Bool) (i : Fin n) :
    singleQubitLikelihood (binarySymmetricChannel p hp0 hp1) (fun s ↦ Y s i) false =
      p ^ oneCount Y i * (1 - p) ^ zeroCount Y i := by
  rw [singleQubitLikelihood_eq_prod]
  simp_rw [toReal_binarySymmetricChannel_apply]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, filter_not_eq_false_eq_true,
    zeroCount_def, oneCount_def, mul_comm]

/-- Closed-form symmetric single-qubit likelihood at `z_i = 1` (`true`):
`f_{ML}^{(i)}(1) = p^{N_{0i}} (1 - p)^{N_{1i}}` (Section IV.A). -/
theorem singleQubitLikelihood_sym_true {n S : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Y : Fin S → Fin n → Bool) (i : Fin n) :
    singleQubitLikelihood (binarySymmetricChannel p hp0 hp1) (fun s ↦ Y s i) true =
      p ^ zeroCount Y i * (1 - p) ^ oneCount Y i := by
  rw [singleQubitLikelihood_eq_prod]
  simp_rw [toReal_binarySymmetricChannel_apply]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, filter_not_eq_true_eq_false,
    zeroCount_def, oneCount_def, mul_comm]

/-- Symmetric single-qubit likelihood ratio `f_{ML}^{(i)}(1) / f_{ML}^{(i)}(0)` expressed in
terms of `N_{0i} - N_{1i}` and `N_{1i} - N_{0i}` (Section IV.A). -/
theorem singleQubitLikelihood_sym_ratio {n S : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (Y : Fin S → Fin n → Bool) (i : Fin n) :
    singleQubitLikelihood (binarySymmetricChannel p hp0.le hp1.le) (fun s ↦ Y s i) true /
        singleQubitLikelihood (binarySymmetricChannel p hp0.le hp1.le) (fun s ↦ Y s i) false =
      p ^ ((zeroCount Y i : ℤ) - (oneCount Y i : ℤ)) *
        (1 - p) ^ ((oneCount Y i : ℤ) - (zeroCount Y i : ℤ)) := by
  rw [singleQubitLikelihood_sym_true, singleQubitLikelihood_sym_false]
  have hpne : p ≠ 0 := hp0.ne'
  have h1pne : 1 - p ≠ 0 := by linarith
  rw [mul_div_mul_comm, ← zpow_natCast p (zeroCount Y i), ← zpow_natCast p (oneCount Y i),
    ← zpow_natCast (1 - p) (oneCount Y i), ← zpow_natCast (1 - p) (zeroCount Y i),
    ← zpow_sub₀ hpne, ← zpow_sub₀ h1pne]

/-- For `0 < p < 1 / 2`, the symmetric likelihood ratio exceeds `1` iff `N_{0i} < N_{1i}`
(Section IV.A). -/
theorem singleQubitLikelihood_sym_ratio_gt_one_iff {n S : ℕ} (p : ℝ) (hp0 : 0 < p)
    (hp : p < 1 / 2) (Y : Fin S → Fin n → Bool) (i : Fin n) :
    1 < singleQubitLikelihood (binarySymmetricChannel p hp0.le (by linarith))
          (fun s ↦ Y s i) true /
        singleQubitLikelihood (binarySymmetricChannel p hp0.le (by linarith))
          (fun s ↦ Y s i) false ↔
      zeroCount Y i < oneCount Y i := by
  rw [singleQubitLikelihood_sym_true, singleQubitLikelihood_sym_false]
  have h1p : 0 < 1 - p := by linarith
  have hpq : p < 1 - p := by linarith
  have hf0 : 0 < p ^ oneCount Y i * (1 - p) ^ zeroCount Y i := by positivity
  rw [one_lt_div hf0]
  constructor
  · intro hlt
    by_contra hle
    exact not_le_of_gt hlt (pow_mul_pow_le_swap hp0.le hpq.le (not_lt.mp hle))
  · exact pow_mul_pow_lt_swap hp0 hpq

/-- For `0 < p < 1 / 2`, the symmetric likelihood ratio is less than `1` iff `N_{1i} < N_{0i}`
(Section IV.A). -/
theorem singleQubitLikelihood_sym_ratio_lt_one_iff {n S : ℕ} (p : ℝ) (hp0 : 0 < p)
    (hp : p < 1 / 2) (Y : Fin S → Fin n → Bool) (i : Fin n) :
    singleQubitLikelihood (binarySymmetricChannel p hp0.le (by linarith))
          (fun s ↦ Y s i) true /
        singleQubitLikelihood (binarySymmetricChannel p hp0.le (by linarith))
          (fun s ↦ Y s i) false < 1 ↔
      oneCount Y i < zeroCount Y i := by
  rw [singleQubitLikelihood_sym_true, singleQubitLikelihood_sym_false]
  have h1p : 0 < 1 - p := by linarith
  have hpq : p < 1 - p := by linarith
  have hf0 : 0 < p ^ oneCount Y i * (1 - p) ^ zeroCount Y i := by positivity
  rw [div_lt_one hf0]
  constructor
  · intro hlt
    by_contra hle
    exact not_le_of_gt hlt (pow_mul_pow_le_swap hp0.le hpq.le (not_lt.mp hle))
  · exact pow_mul_pow_lt_swap hp0 hpq

/-- Under symmetric bit-flip noise with `0 ≤ p < 1 / 2`, the QMV bit maximizes the single-qubit
likelihood `f_{ML}^{(i)}` (Section IV.A). -/
theorem singleQubitLikelihood_sym_le_qmv {n S : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp : p < 1 / 2)
    (Y : Fin S → Fin n → Bool) (i : Fin n) (b : Bool) :
    singleQubitLikelihood (binarySymmetricChannel p hp0 (by linarith)) (fun s ↦ Y s i) b ≤
      singleQubitLikelihood (binarySymmetricChannel p hp0 (by linarith))
        (fun s ↦ Y s i) (qmv Y i) := by
  have hpq : p ≤ 1 - p := by linarith
  cases hq : qmv Y i
  · have hlt : oneCount Y i < zeroCount Y i := (qmv_eq_false_iff Y i).mp hq
    cases b
    · exact le_rfl
    · rw [singleQubitLikelihood_sym_true, singleQubitLikelihood_sym_false]
      exact pow_mul_pow_le_swap hp0 hpq hlt.le
  · have hle : zeroCount Y i ≤ oneCount Y i := (qmv_eq_true_iff Y i).mp hq
    cases b
    · rw [singleQubitLikelihood_sym_false, singleQubitLikelihood_sym_true]
      exact pow_mul_pow_le_swap hp0 hpq hle
    · exact le_rfl

/-- Main theorem (Theorem 1 of Baron–Patil–Zhou): under independent symmetric bit-flip noise
with flip probability `0 ≤ p < 1 / 2`, qubit-wise majority vote `qmv Y` is a maximum likelihood
estimator (Section III.A). -/
theorem qmv_isMLEstimator {n S : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp : p < 1 / 2)
    (Y : Fin S → Fin n → Bool) :
    IsMLEstimator (symQubitChannel n p hp0 (by linarith)) Y (qmv Y) := by
  rw [symQubitChannel_def]
  exact isMLEstimator_dmcExtend_of_pointwise _ _ _ fun i b ↦
    singleQubitLikelihood_sym_le_qmv p hp0 hp Y i b

private lemma singleQubitLikelihood_sym_pos {n S : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (Y : Fin S → Fin n → Bool) (i : Fin n) (b : Bool) :
    0 < singleQubitLikelihood (binarySymmetricChannel p hp0.le hp1.le) (fun s ↦ Y s i) b := by
  have h1p : 0 < 1 - p := by linarith
  cases b
  · rw [singleQubitLikelihood_sym_false]
    positivity
  · rw [singleQubitLikelihood_sym_true]
    positivity

/-- Exact characterization of all ML estimators under symmetric noise with `0 < p < 1 / 2`:
`z` is ML-optimal iff `z i` agrees with the strict majority bit on every non-tied qubit `i`
(Sections III.A and IV.A). -/
theorem isMLEstimator_symQubitChannel_iff {n S : ℕ} (p : ℝ) (hp0 : 0 < p) (hp : p < 1 / 2)
    (Y : Fin S → Fin n → Bool) (z : Fin n → Bool) :
    IsMLEstimator (symQubitChannel n p hp0.le (by linarith)) Y z ↔
      ∀ i : Fin n,
        (oneCount Y i < zeroCount Y i → z i = false) ∧
          (zeroCount Y i < oneCount Y i → z i = true) := by
  have hp1 : p < 1 := by linarith
  have hpq : p < 1 - p := by linarith
  constructor
  · intro hz i
    have hcomp : ∀ b : Bool,
        singleQubitLikelihood (binarySymmetricChannel p hp0.le hp1.le) (fun s ↦ Y s i) b ≤
          singleQubitLikelihood (binarySymmetricChannel p hp0.le hp1.le)
            (fun s ↦ Y s i) (z i) := fun b ↦ by
      have hle := (isMLEstimator_iff _ _ _).mp hz (Function.update z i b)
      rw [symQubitChannel_def, mlLikelihood_dmcExtend_update] at hle
      have hself : z = Function.update z i (z i) := (Function.update_eq_self i z).symm
      conv_rhs at hle => rw [hself]
      rw [mlLikelihood_dmcExtend_update] at hle
      have hprod_pos :
          0 < ∏ j ∈ Finset.univ.erase i,
            singleQubitLikelihood (binarySymmetricChannel p hp0.le hp1.le)
              (fun s ↦ Y s j) (z j) :=
        Finset.prod_pos fun j _ ↦ singleQubitLikelihood_sym_pos p hp0 hp1 Y j (z j)
      exact le_of_mul_le_mul_right hle hprod_pos
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · cases hzi : z i
      · rfl
      · exfalso
        have h1 := hcomp false
        rw [hzi, singleQubitLikelihood_sym_false, singleQubitLikelihood_sym_true] at h1
        exact not_lt_of_ge h1 (pow_mul_pow_lt_swap hp0 hpq hlt)
    · cases hzi : z i
      · exfalso
        have h1 := hcomp true
        rw [hzi, singleQubitLikelihood_sym_false, singleQubitLikelihood_sym_true] at h1
        exact not_lt_of_ge h1 (pow_mul_pow_lt_swap hp0 hpq hlt)
      · rfl
  · intro h
    rw [symQubitChannel_def]
    refine isMLEstimator_dmcExtend_of_pointwise _ _ _ fun i b ↦ ?_
    rcases lt_trichotomy (oneCount Y i) (zeroCount Y i) with hlt | heq | hgt
    · rw [(h i).1 hlt]
      cases b
      · exact le_rfl
      · rw [singleQubitLikelihood_sym_true, singleQubitLikelihood_sym_false]
        exact pow_mul_pow_le_swap hp0.le hpq.le hlt.le
    · cases hzi : z i <;> cases b <;>
        simp [singleQubitLikelihood_sym_false, singleQubitLikelihood_sym_true, heq]
    · rw [(h i).2 hgt]
      cases b
      · rw [singleQubitLikelihood_sym_false, singleQubitLikelihood_sym_true]
        exact pow_mul_pow_le_swap hp0.le hpq.le hgt.le
      · exact le_rfl

/-- For odd shot count `S` and `0 < p < 1 / 2`, QMV is the unique ML estimator
(Section III.A). -/
theorem qmv_unique_isMLEstimator_of_odd {n S : ℕ} (p : ℝ) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hS : Odd S) (Y : Fin S → Fin n → Bool) (z : Fin n → Bool)
    (hz : IsMLEstimator (symQubitChannel n p hp0.le (by linarith)) Y z) :
    z = qmv Y := by
  have hchar := (isMLEstimator_symQubitChannel_iff p hp0 hp Y z).mp hz
  funext i
  have hsum := zeroCount_add_oneCount Y i
  obtain ⟨k, hk⟩ := hS
  have hne : zeroCount Y i ≠ oneCount Y i := by omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [(hchar i).2 hlt, ((qmv_eq_true_iff Y i).mpr hlt.le)]
  · rw [(hchar i).1 hgt, ((qmv_eq_false_iff Y i).mpr hgt)]

/-- Corollary (Section III.A): under a uniform prior over `{0, 1}^n` and symmetric bit-flip
noise with `0 ≤ p < 1 / 2`, QMV is a maximum a posteriori (MAP) estimator. -/
theorem qmv_isMAPEstimator_uniform {n S : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp : p < 1 / 2)
    (Y : Fin S → Fin n → Bool) :
    IsMAPEstimator (PMF.uniformFintype (Fin n → Bool))
      (symQubitChannel n p hp0 (by linarith)) Y (qmv Y) :=
  (qmv_isMLEstimator p hp0 hp Y).isMAPEstimator_uniformFintype

/-- Regime reversal for `1 / 2 < p ≤ 1`: bitwise-negated QMV is an ML estimator when the
symmetric bit-flip probability exceeds `1 / 2` (Section III.A). -/
theorem not_qmv_isMLEstimator_of_half_lt {n S : ℕ} (p : ℝ) (hp : 1 / 2 < p) (hp1 : p ≤ 1)
    (Y : Fin S → Fin n → Bool) :
    IsMLEstimator (symQubitChannel n p (by linarith) hp1) Y (fun i ↦ !(qmv Y i)) := by
  rw [symQubitChannel_def]
  refine isMLEstimator_dmcExtend_of_pointwise _ _ _ fun i b ↦ ?_
  have h1p0 : 0 ≤ 1 - p := by linarith
  have hqp : 1 - p ≤ p := by linarith
  cases hq : qmv Y i
  · have hlt : oneCount Y i < zeroCount Y i := (qmv_eq_false_iff Y i).mp hq
    cases b
    · simp only [Bool.not_false]
      rw [singleQubitLikelihood_sym_false, singleQubitLikelihood_sym_true]
      simpa [mul_comm] using pow_mul_pow_le_swap h1p0 hqp hlt.le
    · simp
  · have hle : zeroCount Y i ≤ oneCount Y i := (qmv_eq_true_iff Y i).mp hq
    cases b
    · simp
    · simp only [Bool.not_true]
      rw [singleQubitLikelihood_sym_true, singleQubitLikelihood_sym_false]
      simpa [mul_comm] using pow_mul_pow_le_swap h1p0 hqp hle

/-- Failure of QMV for `1 / 2 < p < 1`: whenever at least one qubit has unequal zero and one
counts, `qmv Y` fails to be an ML estimator (Section III.A). -/
theorem qmv_not_isMLEstimator_of_half_lt {n S : ℕ} (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1)
    (Y : Fin S → Fin n → Bool) (hdiff : ∃ i : Fin n, zeroCount Y i ≠ oneCount Y i) :
    ¬ IsMLEstimator (symQubitChannel n p (by linarith) hp1.le) Y (qmv Y) := by
  intro hml
  obtain ⟨i, hi⟩ := hdiff
  have hp0 : 0 < p := by linarith
  have h1p0 : 0 < 1 - p := by linarith
  have hqp : 1 - p < p := by linarith
  have hle := (isMLEstimator_iff _ _ _).mp hml (Function.update (qmv Y) i (!(qmv Y i)))
  rw [symQubitChannel_def, mlLikelihood_dmcExtend_update] at hle
  have hself : qmv Y = Function.update (qmv Y) i (qmv Y i) :=
    (Function.update_eq_self i (qmv Y)).symm
  conv_rhs at hle => rw [hself]
  rw [mlLikelihood_dmcExtend_update] at hle
  have hprod_pos :
      0 < ∏ j ∈ Finset.univ.erase i,
        singleQubitLikelihood (binarySymmetricChannel p hp0.le hp1.le)
          (fun s ↦ Y s j) (qmv Y j) :=
    Finset.prod_pos fun j _ ↦ singleQubitLikelihood_sym_pos p hp0 hp1 Y j (qmv Y j)
  have hbit := le_of_mul_le_mul_right hle hprod_pos
  cases hq : qmv Y i
  · have hlt : oneCount Y i < zeroCount Y i := (qmv_eq_false_iff Y i).mp hq
    rw [hq, Bool.not_false, singleQubitLikelihood_sym_true, singleQubitLikelihood_sym_false] at hbit
    have hstrict := pow_mul_pow_lt_swap h1p0 hqp hlt
    linarith [show (1 - p) ^ zeroCount Y i * p ^ oneCount Y i =
      p ^ oneCount Y i * (1 - p) ^ zeroCount Y i by ring,
      show (1 - p) ^ oneCount Y i * p ^ zeroCount Y i =
        p ^ zeroCount Y i * (1 - p) ^ oneCount Y i by ring]
  · have hle' : zeroCount Y i ≤ oneCount Y i := (qmv_eq_true_iff Y i).mp hq
    have hlt : zeroCount Y i < oneCount Y i := lt_of_le_of_ne hle' hi
    rw [hq, Bool.not_true, singleQubitLikelihood_sym_false, singleQubitLikelihood_sym_true] at hbit
    have hstrict := pow_mul_pow_lt_swap h1p0 hqp hlt
    linarith [show (1 - p) ^ oneCount Y i * p ^ zeroCount Y i =
      p ^ zeroCount Y i * (1 - p) ^ oneCount Y i by ring,
      show (1 - p) ^ zeroCount Y i * p ^ oneCount Y i =
        p ^ oneCount Y i * (1 - p) ^ zeroCount Y i by ring]

/-! ### Section 3: Asymmetric Noise Likelihood and Weighted-Vote Optimality -/

/-- Closed-form asymmetric single-qubit likelihood at `z_i = 0` (`false`):
`f_{ML}^{(i)}(0) = p_{01}^{N_{1i}} (1 - p_{01})^{N_{0i}}` (Section III.C). -/
theorem singleQubitLikelihood_asym_false {n S : ℕ} (p01 p10 : ℝ)
    (hp01_0 : 0 ≤ p01) (hp01_1 : p01 ≤ 1) (hp10_0 : 0 ≤ p10) (hp10_1 : p10 ≤ 1)
    (Y : Fin S → Fin n → Bool) (i : Fin n) :
    singleQubitLikelihood (binaryAsymmetricChannel p01 p10 hp01_0 hp01_1 hp10_0 hp10_1)
        (fun s ↦ Y s i) false =
      p01 ^ oneCount Y i * (1 - p01) ^ zeroCount Y i := by
  rw [singleQubitLikelihood_eq_prod]
  simp_rw [toReal_binaryAsymmetricChannel_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun s : Fin S ↦ Y s i = true) =
      Finset.univ.filter fun s : Fin S ↦ (Y s i : Prop) := by
    ext s; simp
  have h0 : (Finset.univ.filter fun s : Fin S ↦ ¬ (Y s i : Prop)) =
      Finset.univ.filter fun s : Fin S ↦ Y s i = false := by
    ext s; simp
  rw [← h1, h0, zeroCount_def, oneCount_def]

/-- Closed-form asymmetric single-qubit likelihood at `z_i = 1` (`true`):
`f_{ML}^{(i)}(1) = p_{10}^{N_{0i}} (1 - p_{10})^{N_{1i}}` (Section III.C). -/
theorem singleQubitLikelihood_asym_true {n S : ℕ} (p01 p10 : ℝ)
    (hp01_0 : 0 ≤ p01) (hp01_1 : p01 ≤ 1) (hp10_0 : 0 ≤ p10) (hp10_1 : p10 ≤ 1)
    (Y : Fin S → Fin n → Bool) (i : Fin n) :
    singleQubitLikelihood (binaryAsymmetricChannel p01 p10 hp01_0 hp01_1 hp10_0 hp10_1)
        (fun s ↦ Y s i) true =
      p10 ^ zeroCount Y i * (1 - p10) ^ oneCount Y i := by
  rw [singleQubitLikelihood_eq_prod]
  simp_rw [toReal_binaryAsymmetricChannel_apply]
  simp only [↓reduceIte]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun s : Fin S ↦ Y s i = true) =
      Finset.univ.filter fun s : Fin S ↦ (Y s i : Prop) := by
    ext s; simp
  have h0 : (Finset.univ.filter fun s : Fin S ↦ ¬ (Y s i : Prop)) =
      Finset.univ.filter fun s : Fin S ↦ Y s i = false := by
    ext s; simp
  rw [← h1, h0, zeroCount_def, oneCount_def, mul_comm]

/-- Asymmetric single-qubit likelihood ratio `f_{ML}^{(i)}(1) / f_{ML}^{(i)}(0)` expressed as
`(p_{10} / (1 - p_{01}))^{N_{0i}} ((1 - p_{10}) / p_{01})^{N_{1i}}` (Section III.C). -/
theorem singleQubitLikelihood_asym_ratio {n S : ℕ} (p01 p10 : ℝ)
    (hp01_0 : 0 < p01) (hp01_1 : p01 < 1) (hp10_0 : 0 < p10) (hp10_1 : p10 < 1)
    (Y : Fin S → Fin n → Bool) (i : Fin n) :
    singleQubitLikelihood
        (binaryAsymmetricChannel p01 p10 hp01_0.le hp01_1.le hp10_0.le hp10_1.le)
        (fun s ↦ Y s i) true /
      singleQubitLikelihood
        (binaryAsymmetricChannel p01 p10 hp01_0.le hp01_1.le hp10_0.le hp10_1.le)
        (fun s ↦ Y s i) false =
      (p10 / (1 - p01)) ^ zeroCount Y i * ((1 - p10) / p01) ^ oneCount Y i := by
  rw [singleQubitLikelihood_asym_true, singleQubitLikelihood_asym_false, div_pow, div_pow,
    mul_comm (p01 ^ oneCount Y i) ((1 - p01) ^ zeroCount Y i), mul_div_mul_comm]

/-- Log-likelihood ratio identity for asymmetric bit-flip noise:
`ln (f_{ML}^{(i)}(1) / f_{ML}^{(i)}(0))` equals `asymLogLikelihoodRatio p01 p10 N_{0i} N_{1i}`
(Section III.C). -/
theorem log_singleQubitLikelihood_asym_ratio {n S : ℕ} (p01 p10 : ℝ)
    (hp01_0 : 0 < p01) (hp01_1 : p01 < 1) (hp10_0 : 0 < p10) (hp10_1 : p10 < 1)
    (Y : Fin S → Fin n → Bool) (i : Fin n) :
    Real.log (
      singleQubitLikelihood
        (binaryAsymmetricChannel p01 p10 hp01_0.le hp01_1.le hp10_0.le hp10_1.le)
        (fun s ↦ Y s i) true /
      singleQubitLikelihood
        (binaryAsymmetricChannel p01 p10 hp01_0.le hp01_1.le hp10_0.le hp10_1.le)
        (fun s ↦ Y s i) false) =
      asymLogLikelihoodRatio p01 p10 (zeroCount Y i) (oneCount Y i) := by
  rw [singleQubitLikelihood_asym_ratio p01 p10 hp01_0 hp01_1 hp10_0 hp10_1 Y i,
    asymLogLikelihoodRatio_def]
  have h1p01 : 0 < 1 - p01 := by linarith
  have h1p10 : 0 < 1 - p10 := by linarith
  have ha : (p10 / (1 - p01)) ^ zeroCount Y i ≠ 0 := by positivity
  have hb : ((1 - p10) / p01) ^ oneCount Y i ≠ 0 := by positivity
  rw [Real.log_mul ha hb, Real.log_pow, Real.log_pow]
  have hinv : Real.log ((1 - p10) / p01) = -Real.log (p01 / (1 - p10)) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv]
  ring

/-- For interior asymmetric flip probabilities, `asymWeightedVote` declares `1` iff the
asymmetric log-likelihood ratio is nonnegative (Section III.C). -/
theorem asymWeightedVote_eq_true_iff_logLikelihoodRatio_nonneg {n S : ℕ} (p01 p10 : ℝ)
    (hp01_0 : 0 < p01) (hp01_1 : p01 < 1) (hp10_0 : 0 < p10) (hp10_1 : p10 < 1)
    (Y : Fin S → Fin n → Bool) (i : Fin n) :
    asymWeightedVote p01 p10 Y i = true ↔
      0 ≤ asymLogLikelihoodRatio p01 p10 (zeroCount Y i) (oneCount Y i) := by
  rw [asymWeightedVote_eq_true_iff,
    ← log_singleQubitLikelihood_asym_ratio p01 p10 hp01_0 hp01_1 hp10_0 hp10_1 Y i,
    singleQubitLikelihood_asym_true, singleQubitLikelihood_asym_false]
  have h1p01 : 0 < 1 - p01 := by linarith
  have h1p10 : 0 < 1 - p10 := by linarith
  have hf0 : 0 < p01 ^ oneCount Y i * (1 - p01) ^ zeroCount Y i := by positivity
  have hf1 : 0 < p10 ^ zeroCount Y i * (1 - p10) ^ oneCount Y i := by positivity
  rw [Real.log_nonneg_iff (div_pos hf1 hf0), one_le_div hf0]

/-- For interior asymmetric flip probabilities, `asymWeightedVote` declares `0` iff the
asymmetric log-likelihood ratio is strictly negative (Section III.C). -/
theorem asymWeightedVote_eq_false_iff_logLikelihoodRatio_neg {n S : ℕ} (p01 p10 : ℝ)
    (hp01_0 : 0 < p01) (hp01_1 : p01 < 1) (hp10_0 : 0 < p10) (hp10_1 : p10 < 1)
    (Y : Fin S → Fin n → Bool) (i : Fin n) :
    asymWeightedVote p01 p10 Y i = false ↔
      asymLogLikelihoodRatio p01 p10 (zeroCount Y i) (oneCount Y i) < 0 := by
  rw [← Bool.not_eq_true, asymWeightedVote_eq_true_iff_logLikelihoodRatio_nonneg
    p01 p10 hp01_0 hp01_1 hp10_0 hp10_1 Y i, not_le]

/-- ML optimality of the asymmetric weighted vote for all flip probabilities
`p01, p10 ∈ [0, 1]` (Section III.C). -/
theorem asymWeightedVote_isMLEstimator {n S : ℕ} (p01 p10 : ℝ)
    (hp01_0 : 0 ≤ p01) (hp01_1 : p01 ≤ 1) (hp10_0 : 0 ≤ p10) (hp10_1 : p10 ≤ 1)
    (Y : Fin S → Fin n → Bool) :
    IsMLEstimator (asymQubitChannel n p01 p10 hp01_0 hp01_1 hp10_0 hp10_1) Y
      (asymWeightedVote p01 p10 Y) := by
  rw [asymQubitChannel_def]
  refine isMLEstimator_dmcExtend_of_pointwise _ _ _ fun i b ↦ ?_
  cases hv : asymWeightedVote p01 p10 Y i
  · have hlt := (asymWeightedVote_eq_false_iff p01 p10 Y i).mp hv
    cases b
    · exact le_rfl
    · rw [singleQubitLikelihood_asym_true, singleQubitLikelihood_asym_false]
      exact hlt.le
  · have hle := (asymWeightedVote_eq_true_iff p01 p10 Y i).mp hv
    cases b
    · rw [singleQubitLikelihood_asym_false, singleQubitLikelihood_asym_true]
      exact hle
    · exact le_rfl

/-- Reduction to unweighted QMV in the symmetric regime `0 < p < 1 / 2`:
`asymWeightedVote p p Y = qmv Y` (Section III.C). -/
theorem asymWeightedVote_self_eq_qmv {n S : ℕ} (p : ℝ) (hp0 : 0 < p) (hp : p < 1 / 2)
    (Y : Fin S → Fin n → Bool) :
    asymWeightedVote p p Y = qmv Y := by
  have hpq : p < 1 - p := by linarith
  funext i
  cases hq : qmv Y i
  · have hlt : oneCount Y i < zeroCount Y i := (qmv_eq_false_iff Y i).mp hq
    exact (asymWeightedVote_eq_false_iff p p Y i).mpr (pow_mul_pow_lt_swap hp0 hpq hlt)
  · have hle : zeroCount Y i ≤ oneCount Y i := (qmv_eq_true_iff Y i).mp hq
    exact (asymWeightedVote_eq_true_iff p p Y i).mpr (pow_mul_pow_le_swap hp0.le hpq.le hle)

/-! ### Section 4: Two Antipodal Outputs and Sliding-Window Parity QMV -/

/-- Uniform mixture over an antipodal pair `{x₀, ¬x₀}` of `n`-bit strings (Section III.E). -/
noncomputable def antipodalPairPMF {n : ℕ} (x₀ : Fin n → Bool) : PMF (Fin n → Bool) :=
  (PMF.pure x₀).mix (by norm_num : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1) (PMF.pure fun i ↦ !x₀ i)

/-- Unfolding lemma for `antipodalPairPMF`. -/
lemma antipodalPairPMF_def {n : ℕ} (x₀ : Fin n → Bool) :
    antipodalPairPMF x₀ =
      (PMF.pure x₀).mix (by norm_num : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1)
        (PMF.pure fun i ↦ !x₀ i) := by
  rfl

/-- Pointwise evaluation of `antipodalPairPMF`. -/
@[simp]
theorem antipodalPairPMF_apply {n : ℕ} (x₀ x : Fin n → Bool) :
    antipodalPairPMF x₀ x =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * PMF.pure x₀ x +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) * PMF.pure (fun i ↦ !x₀ i) x := by
  rw [antipodalPairPMF_def, PMF.mix_apply]

private lemma map_mix {α β : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α) (f : α → β) :
    (p.mix hab q).map f = (p.map f).mix hab (q.map f) := by
  classical
  ext y
  rw [PMF.map_apply, PMF.mix_apply, PMF.map_apply, PMF.map_apply]
  have h1 : ∀ x : α,
      (if y = f x then p.mix hab q x else 0) =
        (a : ℝ≥0∞) * (if y = f x then p x else 0) +
          (b : ℝ≥0∞) * (if y = f x then q x else 0) := fun x ↦ by
    split_ifs
    · rw [PMF.mix_apply]
    · simp
  simp_rw [h1]
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

/-- Under an equal mixture of two antipodal outputs `{x₀, ¬x₀}` passed through `symQubitChannel`,
the marginal probability that any qubit `i` is measured as `1` (`true`) is `1 / 2`
(Sections III.A and III.E). -/
theorem antipodal_marginal_bit_prob {n : ℕ} (x₀ : Fin n → Bool) (i : Fin n)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((channelOutputPMF (antipodalPairPMF x₀) (symQubitChannel n p hp0 hp1)).map
      (fun y ↦ y i) true).toReal = 1 / 2 := by
  rw [antipodalPairPMF_def, channelOutputPMF_mix_left, channelOutputPMF_pure,
    channelOutputPMF_pure, map_mix, symQubitChannel_def, dmcExtend_apply, dmcExtend_apply,
    map_eval_pi, map_eval_pi, PMF.mix_apply]
  have hfin1 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) * binarySymmetricChannel p hp0 hp1 (x₀ i) true ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)
  have hfin2 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) * binarySymmetricChannel p hp0 hp1 (!x₀ i) true ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply]
  cases x₀ i <;> norm_num <;> ring

/-- Adjacent two-qubit parity map `(x_i ⊕ x_{i+1})_{i=0}^{n-1}` for the sliding-window
estimator on `n + 1` qubits (Section III.E). -/
def adjParity {n : ℕ} (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i ↦ xor (x i.castSucc) (x i.succ)

/-- Unfolding lemma for `adjParity`. -/
lemma adjParity_def {n : ℕ} (x : Fin (n + 1) → Bool) :
    adjParity x = fun i ↦ xor (x i.castSucc) (x i.succ) := by
  rfl

/-- Coordinatewise evaluation of `adjParity`. -/
@[simp]
theorem adjParity_apply {n : ℕ} (x : Fin (n + 1) → Bool) (i : Fin n) :
    adjParity x i = xor (x i.castSucc) (x i.succ) := by
  rfl

/-- Adjacent parities are invariant under global bitwise complementation (Section III.E). -/
theorem adjParity_not_eq {n : ℕ} (x : Fin (n + 1) → Bool) :
    adjParity (fun j ↦ !x j) = adjParity x := by
  funext i
  simp only [adjParity_apply]
  cases x i.castSucc <;> cases x i.succ <;> rfl

/-- The `n` adjacent parities uniquely determine a `(n + 1)`-bit string up to global bitwise
complementation, i.e., up to the antipodal pair `{x, ¬x}` (Section III.E). -/
theorem antipodal_reconstruct_unique {n : ℕ} {x y : Fin (n + 1) → Bool}
    (h : adjParity x = adjParity y) :
    x = y ∨ x = fun j ↦ !y j := by
  have hxor : ∀ (k : ℕ) (hk : k < n + 1),
      xor (x ⟨k, hk⟩) (y ⟨k, hk⟩) = xor (x 0) (y 0) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rfl
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt_succ hk
      have hstep := congr_fun h ⟨k, hk'⟩
      simp only [adjParity_apply, Fin.castSucc_mk, Fin.succ_mk] at hstep
      have hprev := ih (Nat.lt_trans hk' (Nat.lt_succ_self n))
      revert hstep hprev
      cases x ⟨k, Nat.lt_trans hk' (Nat.lt_succ_self n)⟩ <;>
        cases y ⟨k, Nat.lt_trans hk' (Nat.lt_succ_self n)⟩ <;>
        cases x ⟨k + 1, hk⟩ <;> cases y ⟨k + 1, hk⟩ <;> cases x 0 <;> cases y 0 <;>
        simp
  cases h0 : xor (x 0) (y 0)
  · left
    funext ⟨k, hk⟩
    have hkx := hxor k hk
    rw [h0] at hkx
    revert hkx
    cases x ⟨k, hk⟩ <;> cases y ⟨k, hk⟩ <;> simp
  · right
    funext ⟨k, hk⟩
    have hkx := hxor k hk
    rw [h0] at hkx
    revert hkx
    cases x ⟨k, hk⟩ <;> cases y ⟨k, hk⟩ <;> simp

/-- Strict upper bound `2 p (1 - p) < 1 / 2` whenever `p ≠ 1 / 2` (Section III.E). -/
theorem adjParity_flipProb_lt_half {p : ℝ} (hp : p ≠ 1 / 2) :
    2 * p * (1 - p) < 1 / 2 := by
  have hsq : 0 < (p - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hp)
  nlinarith

/-- Under `symQubitChannel (n + 1) p`, the marginal distribution of the `i`-th adjacent parity
`adjParity y i` is a binary symmetric channel with flip probability `2 p (1 - p)`
(Section III.E). -/
theorem adjParity_marginal_symQubitChannel {n : ℕ} (x₀ : Fin (n + 1) → Bool) (i : Fin n)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (symQubitChannel (n + 1) p hp0 hp1 x₀).map (fun y ↦ adjParity y i) =
      binarySymmetricChannel (2 * p * (1 - p))
        (by nlinarith)
        (by nlinarith [sq_nonneg (p - 1 / 2)])
        (adjParity x₀ i) := by
  have hcomp :
      (fun y : Fin (n + 1) → Bool ↦ adjParity y i) =
        (fun ab : Bool × Bool ↦ xor ab.1 ab.2) ∘ fun y ↦ (y i.castSucc, y i.succ) := by
    funext y
    rfl
  rw [hcomp, ← PMF.map_comp]
  ext b
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have hne : i.castSucc ≠ i.succ := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  have hpair : ∀ c₁ c₂ : Bool,
      ((symQubitChannel (n + 1) p hp0 hp1 x₀).map fun y ↦ (y i.castSucc, y i.succ)) (c₁, c₂) =
        binarySymmetricChannel p hp0 hp1 (x₀ i.castSucc) c₁ *
          binarySymmetricChannel p hp0 hp1 (x₀ i.succ) c₂ := fun c₁ c₂ ↦ by
    rw [symQubitChannel_def, dmcExtend_apply]
    exact map_pair_pi (fun j ↦ binarySymmetricChannel p hp0 hp1 (x₀ j)) hne c₁ c₂
  simp_rw [hpair, Fintype.sum_bool, binarySymmetricChannel_apply, adjParity_apply]
  have h1p : 0 ≤ 1 - p := by linarith
  cases x₀ i.castSucc <;> cases x₀ i.succ <;> cases b <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add] <;>
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] <;>
    congr 1 <;> ring

/-- Exact adjacent-parity flip probability `2 p (1 - p)` under `symQubitChannel (n + 1) p`
from any fixed input `x₀` (Section III.E). -/
theorem adjParity_flip_prob {n : ℕ} (x₀ : Fin (n + 1) → Bool) (i : Fin n)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((symQubitChannel (n + 1) p hp0 hp1 x₀).map
      (fun y ↦ adjParity y i) (!(adjParity x₀ i))).toReal =
      2 * p * (1 - p) := by
  rw [adjParity_marginal_symQubitChannel, toReal_binarySymmetricChannel_apply]
  simp

/-- Exact adjacent-parity flip probability `2 p (1 - p)` under the uniform antipodal mixture
`antipodalPairPMF x₀` (Section III.E). -/
theorem adjParity_flip_prob_antipodal {n : ℕ} (x₀ : Fin (n + 1) → Bool) (i : Fin n)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((channelOutputPMF (antipodalPairPMF x₀) (symQubitChannel (n + 1) p hp0 hp1)).map
      (fun y ↦ adjParity y i) (!(adjParity x₀ i))).toReal =
      2 * p * (1 - p) := by
  rw [antipodalPairPMF_def, channelOutputPMF_mix_left, channelOutputPMF_pure,
    channelOutputPMF_pure, map_mix, adjParity_marginal_symQubitChannel,
    adjParity_marginal_symQubitChannel, adjParity_not_eq, PMF.mix_apply]
  have hfin : ((1 / 2 : ℝ≥0) : ℝ≥0∞) *
      binarySymmetricChannel (2 * p * (1 - p))
        (by nlinarith)
        (by nlinarith [sq_nonneg (p - 1 / 2)])
        (adjParity x₀ i) (!(adjParity x₀ i)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)
  rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_mul, ENNReal.coe_toReal,
    toReal_binarySymmetricChannel_apply]
  simp only [Bool.not_eq_self, ↓reduceIte]
  norm_num
  ring

/-- Sliding-window parity majority vote over the `n` overlapping adjacent two-qubit windows
`(i, i + 1)` across `S` shots (Section III.E). -/
def slidingWindowParityVote {n S : ℕ} (Y : Fin S → Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i ↦ qmvBit fun s ↦ adjParity (Y s) i

/-- Unfolding lemma for `slidingWindowParityVote`. -/
lemma slidingWindowParityVote_def {n S : ℕ} (Y : Fin S → Fin (n + 1) → Bool) :
    slidingWindowParityVote Y = fun i ↦ qmvBit fun s ↦ adjParity (Y s) i := by
  rfl

/-- Coordinatewise evaluation of `slidingWindowParityVote`. -/
@[simp]
theorem slidingWindowParityVote_apply {n S : ℕ} (Y : Fin S → Fin (n + 1) → Bool) (i : Fin n) :
    slidingWindowParityVote Y i = qmvBit fun s ↦ adjParity (Y s) i := by
  rfl

/-- `slidingWindowParityVote Y` coincides with `qmv` applied to the adjacent-parity bitstrings
(Section III.E). -/
theorem slidingWindowParityVote_eq_qmv {n S : ℕ} (Y : Fin S → Fin (n + 1) → Bool) :
    slidingWindowParityVote Y = qmv fun s ↦ adjParity (Y s) := by
  funext i
  rw [slidingWindowParityVote_apply, qmv_apply]

/-- Per-window ML optimality of `slidingWindowParityVote` under the exact marginal parity
channel `binarySymmetricChannel (2 p (1 - p))` whenever `p ≠ 1 / 2` (Section III.E). -/
theorem slidingWindowParityVote_window_isMLEstimator {n S : ℕ} (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) (Y : Fin S → Fin (n + 1) → Bool) (i : Fin n) :
    IsMLEstimator
      (binarySymmetricChannel (2 * p * (1 - p))
        (by nlinarith)
        (by nlinarith [sq_nonneg (p - 1 / 2)]))
      (fun s ↦ adjParity (Y s) i) (slidingWindowParityVote Y i) := by
  rw [isMLEstimator_iff]
  intro b
  simpa [singleQubitLikelihood_def, slidingWindowParityVote_apply, qmv_apply] using
    singleQubitLikelihood_sym_le_qmv (2 * p * (1 - p))
      (by nlinarith) (adjParity_flipProb_lt_half hp)
      (fun s ↦ adjParity (Y s)) i b

/-- Independent-window (composite-likelihood) ML optimality of `slidingWindowParityVote` under
the product parity channel `symQubitChannel n (2 p (1 - p))` whenever `p ≠ 1 / 2` (Section III.E).
While each individual window obeys the exact marginal `adjParity_marginal_symQubitChannel`
(`slidingWindowParityVote_window_isMLEstimator`), overlapping adjacent windows share a qubit and
are correlated under `symQubitChannel (n + 1) p`, so this theorem applies to the independent-window
composite likelihood rather than the correlated joint `(n + 1)`-qubit channel. -/
theorem slidingWindowParityVote_isMLEstimator {n S : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p ≠ 1 / 2) (Y : Fin S → Fin (n + 1) → Bool) :
    IsMLEstimator
      (symQubitChannel n (2 * p * (1 - p))
        (by nlinarith)
        (by nlinarith [sq_nonneg (p - 1 / 2)]))
      (fun s ↦ adjParity (Y s)) (slidingWindowParityVote Y) := by
  rw [slidingWindowParityVote_eq_qmv]
  exact qmv_isMLEstimator (2 * p * (1 - p))
    (by nlinarith) (adjParity_flipProb_lt_half hp)
    (fun s ↦ adjParity (Y s))

end Papers.arxiv_2402_11830
