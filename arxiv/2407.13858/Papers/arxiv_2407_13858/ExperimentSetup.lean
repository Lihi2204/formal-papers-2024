module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Aamir Sohail, Mohsen Heidari, S.
   Sandeep Pradhan, "Quantum Natural Stochastic Pairwise Coordinate Descent", arXiv:2407.13858
   (v1), https://arxiv.org/abs/2407.13858v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13858.Defs
public import Papers.arxiv_2407_13858.EnsembleMetric
public import Papers.arxiv_2407_13858.GradEstimator
public import Papers.arxiv_2407_13858.QFIMEstimator

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Experimental Setup, Synthetic Dataset Geometry, Circuits, and RQSGD Estimators

This module formalizes the mathematical objects and unbiasedness identities from the Methods
("Dataset Generation") and Supplementary Note 14 ("Details of Numerical Implementations") of
Sohail, Heidari, and Pradhan, *Quantum Natural Stochastic Pairwise Coordinate Descent*
(`arXiv:2407.13858v1`):

1. **Multi-qubit synthetic dataset generation (`ArticleFile_npj.tex:4607-4631`, `Figure_3.pdf`)**:
   - Canonical bijection `qubitBinEquiv : QubitIdx d ≃ Fin (2 ^ d)` and its inverse `qubitBinVal`
     mapping big-endian `d`-qubit bitstrings `(q_0, …, q_{d-1}) ∈ (Fin d → Fin 2)` to computational
     basis indices `0 ≤ j < 2 ^ d`.
   - Parameterized `d`-qubit dataset states `datasetPhi1 u`, `datasetPhi2 u`, `datasetPhi3 u` for
     nonzero `u : Fin (2 ^ (d - 1)) → ℝ` (normalized by Euclidean norm `‖u‖₂`), unit-norm proofs,
     exact `d = 3` and `d = 2` (`Figure_3`) coordinate formulas, and the `3`-class uniform sample
     label distribution `datasetLabelProb` (`P(y = -1) = 2 * P(y = +1) = 2 / 3`).
2. **Readout parity POVMs (`SupplementMaterial_npj.tex:833-842`)**:
   - Computational-basis even-outcome projectors `Λ_{+1}` and complementary projectors `I - Λ_{+1}`
     bundled as `QuantumInformation.QuantumObservable (QubitIdx d) Bool`:
     `suppNote14POVM3Q` (`d = 3`, even Hamming weight `{000, 011, 101, 110}`) and
     `suppNote14POVMEven` (`d = 4, 5, 6`, even decimal computational basis index).
3. **Concrete `3Q`–`6Q` parameterized quantum circuits (`SupplementMaterial_npj.tex:850-926`)**:
   - Generalized multi-qubit `cnotGate`, `pqc3Q` (`d = 3, L = 3`), `pqc4Q` (`d = 4, L = 4`),
     `pqc5Q1` (`d = 5, L = 6`), `pqc5Q2` (`d = 5, L = 6`), `pqc6Q1` (`d = 6, L = 6`), and
     `pqc6Q2` (`d = 6, L = 8`).
4. **`2-RQSGD` and `6-RQSGD` gradient estimators (`SupplementMaterial_npj.tex:939-944`)**:
   - 3-shot per-coordinate `rqsgd2CoordEst`, sparse pairwise `rqsgd2Estimator`, 6-coordinate
     `rqsgd6Estimator`, and exact unbiasedness theorems under `unbiased_coordGradEst` and
     `unbiased_pairwise_gradEstimator`.

## Source correspondence

- `ArticleFile_npj.tex` lines 4607–4631 (`Dataset Generation`, `Figure_3.pdf`)
- `SupplementMaterial_npj.tex` lines 831–926, 939–944 (Supplementary Note 14)

## Formalization Notes

None in the definitions formalized here; note that `SupplementMaterial_npj.tex:862` writes "two
layers" in prose while the adjacent `4`-qubit diagram (`SupplementMaterial_npj.tex:866-872`) has
`L = 4` `LayeredPQC` rotation layers (`R_Y`, `R_Z`, `R_Y`, `R_Z`) interleaved with two entangling
layers (`fixedGate 1` and `fixedGate 3`), which `pqc4Q : LayeredPQC 4 4` models verbatim.
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Matrix (unitaryGroup)

namespace Papers.arxiv_2407_13858

/-! ### 1. Multi-Qubit Binary Encoding and Synthetic Dataset Generation (`Figure_3`) -/

section DatasetGeneration

/-- Big-endian binary value `∑ p, (q p : ℕ) * 2^(d - 1 - p)` in `Fin (2 ^ d)` of a `d`-qubit
computational basis vector `q : QubitIdx d`. -/
def qubitBinVal {d : ℕ} (q : QubitIdx d) : Fin (2 ^ d) :=
  ⟨∑ p : Fin d, (q p).1 * 2 ^ (d - 1 - p.1), by
    induction d with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_succ]
      have htail : ∑ i : Fin n, (q i.succ).1 * 2 ^ (n + 1 - 1 - i.succ.1) < 2 ^ n := by
        have h := ih (fun i ↦ q i.succ)
        refine lt_of_eq_of_lt ?_ h
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2; rw [Fin.val_succ]; omega
      have hhead : (q 0).1 * 2 ^ (n + 1 - 1 - 0) ≤ 2 ^ n := by
        have hlt : (q 0).1 < 2 := (q 0).2
        have hle : (q 0).1 ≤ 1 := Nat.le_of_lt_succ hlt
        calc
          (q 0).1 * 2 ^ (n + 1 - 1 - 0) = (q 0).1 * 2 ^ n := by simp
          _ ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ hle
          _ = 2 ^ n := one_mul _
      have hexp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
      have h0eq : (q 0).1 * 2 ^ (n + 1 - 1 - (0 : Fin (n + 1)).1) =
          (q 0).1 * 2 ^ (n + 1 - 1 - 0) := rfl
      omega⟩

private lemma qubitBinVal_succ {n : ℕ} (q : QubitIdx (n + 1)) :
    (qubitBinVal q).1 = (q 0).1 * 2 ^ n + (qubitBinVal (fun i ↦ q i.succ)).1 := by
  simp only [qubitBinVal, Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero, Fin.val_succ,
    Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2; omega

/-- Computational basis bitstring `qubitOfBin j : QubitIdx d` corresponding to decimal index
`j : Fin (2 ^ d)`. -/
def qubitOfBin {d : ℕ} (j : Fin (2 ^ d)) : QubitIdx d :=
  fun p ↦ ⟨(j.1 / 2 ^ (d - 1 - p.1)) % 2, Nat.mod_lt _ (by decide)⟩

private lemma qubitOfBin_succ_zero {n : ℕ} (j : Fin (2 ^ (n + 1))) :
    (qubitOfBin j 0).1 = j.1 / 2 ^ n := by
  simp only [qubitOfBin, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
    simpa [pow_succ, mul_comm] using j.2))

private lemma qubitOfBin_succ_tail {n : ℕ} (j : Fin (2 ^ (n + 1))) (i : Fin n) :
    qubitOfBin j i.succ = qubitOfBin ⟨j.1 % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ i := by
  ext
  simp only [qubitOfBin, Fin.val_succ]
  have h1 : n + 1 - 1 - (i.1 + 1) = n - 1 - i.1 := by omega
  rw [h1]
  have hk : n - 1 - i.1 ≤ n := by omega
  have hdiv : (j.1 % 2 ^ n) / 2 ^ (n - 1 - i.1) =
      (j.1 / 2 ^ (n - 1 - i.1)) % 2 ^ (n - (n - 1 - i.1)) := by
    have hm : 2 ^ n = 2 ^ (n - (n - 1 - i.1)) * 2 ^ (n - 1 - i.1) := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    conv_lhs => rw [hm, Nat.mod_mul_left_div_self]
  have heq : 1 ≤ n - (n - 1 - i.1) := by omega
  have hpow : 2 ∣ 2 ^ (n - (n - 1 - i.1)) := by
    rw [← Nat.pow_one 2]
    exact Nat.pow_dvd_pow 2 heq
  rw [hdiv, Nat.mod_mod_of_dvd _ hpow]

/-- Equivalence between `QubitIdx d = (Fin d → Fin 2)` and `Fin (2 ^ d)` via binary expansion. -/
def qubitBinEquiv (d : ℕ) : QubitIdx d ≃ Fin (2 ^ d) where
  toFun := qubitBinVal
  invFun := qubitOfBin
  left_inv q := by
    induction d with
    | zero => ext p; exact p.elim0
    | succ n ih =>
      ext p
      refine Fin.cases ?_ (fun i ↦ ?_) p
      · rw [qubitOfBin_succ_zero, qubitBinVal_succ]
        have hlt : (qubitBinVal (fun i ↦ q i.succ)).1 < 2 ^ n := (qubitBinVal _).2
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt,
          zero_add]
      · rw [qubitOfBin_succ_tail, qubitBinVal_succ]
        have hmod : ((q 0).1 * 2 ^ n + (qubitBinVal (fun i ↦ q i.succ)).1) % 2 ^ n =
            (qubitBinVal (fun i ↦ q i.succ)).1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right]
          exact Nat.mod_eq_of_lt (qubitBinVal _).2
        have hfin : (⟨((q 0).1 * 2 ^ n + (qubitBinVal (fun i ↦ q i.succ)).1) % 2 ^ n,
            Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ n)) =
            qubitBinVal (fun i ↦ q i.succ) := Fin.ext hmod
        rw [hfin]
        exact congrArg Fin.val (congrFun (ih (fun i ↦ q i.succ)) i)
  right_inv j := by
    induction d with
    | zero => ext; omega
    | succ n ih =>
      ext
      rw [qubitBinVal_succ, qubitOfBin_succ_zero]
      have htail : (qubitBinVal (fun i ↦ qubitOfBin j i.succ)).1 = j.1 % 2 ^ n := by
        have hfun : (fun i ↦ qubitOfBin j i.succ) =
            qubitOfBin ⟨j.1 % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ :=
          funext (qubitOfBin_succ_tail j)
        rw [hfun]
        exact congrArg Fin.val (ih ⟨j.1 % 2 ^ n, Nat.mod_lt _ (by positivity)⟩)
      rw [htail, mul_comm, Nat.div_add_mod]

lemma qubitBinEquiv_apply {d : ℕ} (q : QubitIdx d) :
    qubitBinEquiv d q = qubitBinVal q := by
  change qubitBinVal q = qubitBinVal q; rfl

lemma qubitBinEquiv_symm_apply {d : ℕ} (j : Fin (2 ^ d)) :
    (qubitBinEquiv d).symm j = qubitOfBin j := by
  change qubitOfBin j = qubitOfBin j; rfl

private lemma qubitBinVal_injective {d : ℕ} : Function.Injective (qubitBinVal (d := d)) :=
  (qubitBinEquiv d).injective

/-- Euclidean norm `‖u‖ = √(∑ j, (u j)^2)` of parameter vector `u : Fin (2 ^ (d - 1)) → ℝ`. -/
def datasetVecNorm {d : ℕ} (u : Fin (2 ^ (d - 1)) → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin (2 ^ (d - 1)), (u j) ^ 2)

lemma datasetVecNorm_pos {d : ℕ} {u : Fin (2 ^ (d - 1)) → ℝ} (hu : u ≠ 0) :
    0 < datasetVecNorm u := by
  have hsum : 0 < ∑ j : Fin (2 ^ (d - 1)), (u j) ^ 2 := by
    have ⟨j₀, hj₀⟩ : ∃ j₀, u j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    have h0 : 0 < (u j₀) ^ 2 := sq_pos_of_ne_zero hj₀
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ j₀))
  exact Real.sqrt_pos.mpr hsum

lemma sum_sq_div_datasetVecNorm {d : ℕ} {u : Fin (2 ^ (d - 1)) → ℝ} (hu : u ≠ 0) :
    ∑ j : Fin (2 ^ (d - 1)), (u j / datasetVecNorm u) ^ 2 = 1 := by
  have hnorm_pos := datasetVecNorm_pos hu
  have hsq : datasetVecNorm u ^ 2 = ∑ j : Fin (2 ^ (d - 1)), (u j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp_rw [div_pow, ← Finset.sum_div, ← hsq]
  exact div_self (pow_ne_zero 2 hnorm_pos.ne')

/-- First synthetic dataset state (`ArticleFile_npj.tex:4608-4609`):
`|φ₁(u)⟩ = ∑_{j=0}^{2^{d-1}-1} (u_j / ‖u‖) |bin(2j)⟩` (label `+1`). -/
def datasetPhi1 {d : ℕ} (u : Fin (2 ^ (d - 1)) → ℝ) : QubitIdx d → ℂ :=
  fun q ↦
    let idx := (qubitBinVal q).1
    if h : idx % 2 = 0 ∧ idx / 2 < 2 ^ (d - 1) then
      ((u ⟨idx / 2, h.2⟩ / datasetVecNorm u : ℝ) : ℂ)
    else 0

/-- Second synthetic dataset state (`ArticleFile_npj.tex:4610-4612`):
`|φ₂(u)⟩ = ∑_{j=0}^{2^{d-1}-1} (-1)^{(j mod 2) + 1} (u_j / ‖u‖) |bin(2j + 1_{j mod 2 = 0})⟩`
(label `-1`). -/
def datasetPhi2 {d : ℕ} (u : Fin (2 ^ (d - 1)) → ℝ) : QubitIdx d → ℂ :=
  fun q ↦
    let idx := (qubitBinVal q).1
    let j := idx / 2
    if hj : j < 2 ^ (d - 1) ∧ idx = 2 * j + (if j % 2 = 0 then 1 else 0) then
      ((((-1 : ℝ) ^ (j % 2 + 1)) * (u ⟨j, hj.1⟩ / datasetVecNorm u) : ℝ) : ℂ)
    else 0

/-- Third synthetic dataset state (`ArticleFile_npj.tex:4613-4614`):
`|φ₃(u)⟩ = ∑_{j=0}^{2^{d-1}-1} (u_j / ‖u‖) |bin(2j + 1_{j mod 2 = 0})⟩` (label `-1`). -/
def datasetPhi3 {d : ℕ} (u : Fin (2 ^ (d - 1)) → ℝ) : QubitIdx d → ℂ :=
  fun q ↦
    let idx := (qubitBinVal q).1
    let j := idx / 2
    if hj : j < 2 ^ (d - 1) ∧ idx = 2 * j + (if j % 2 = 0 then 1 else 0) then
      ((u ⟨j, hj.1⟩ / datasetVecNorm u : ℝ) : ℂ)
    else 0

private lemma two_mul_add_parity_lt {d : ℕ} (hd : 1 ≤ d) {j : ℕ} (hj : j < 2 ^ (d - 1)) :
    2 * j + (if j % 2 = 0 then 1 else 0) < 2 ^ d := by
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  split_ifs <;> omega

private lemma parity_target_div_two (j : ℕ) :
    (2 * j + (if j % 2 = 0 then 1 else 0)) / 2 = j := by
  split_ifs <;> omega

/-- Normalization `‖|φ₁(u)⟩‖² = 1` for every nonzero `u : Fin (2 ^ (d - 1)) → ℝ` (`1 ≤ d`). -/
theorem datasetPhi1_norm {d : ℕ} (hd : 1 ≤ d) {u : Fin (2 ^ (d - 1)) → ℝ} (hu : u ≠ 0) :
    ∑ q : QubitIdx d, ‖datasetPhi1 u q‖ ^ 2 = 1 := by
  have hsum : ∑ q : QubitIdx d, ‖datasetPhi1 u q‖ ^ 2 =
      ∑ k : Fin (2 ^ d),
        if h : k.1 % 2 = 0 ∧ k.1 / 2 < 2 ^ (d - 1) then
          (u ⟨k.1 / 2, h.2⟩ / datasetVecNorm u) ^ 2
        else 0 := by
    refine Fintype.sum_equiv (qubitBinEquiv d) _ _ fun q ↦ ?_
    simp only [qubitBinEquiv_apply, datasetPhi1]
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp
  rw [hsum]
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  have hbij : ∑ k : Fin (2 ^ d),
        (if h : k.1 % 2 = 0 ∧ k.1 / 2 < 2 ^ (d - 1) then
          (u ⟨k.1 / 2, h.2⟩ / datasetVecNorm u) ^ 2
        else 0) =
      ∑ j : Fin (2 ^ (d - 1)), (u j / datasetVecNorm u) ^ 2 := by
    rw [← Finset.sum_filter_of_ne (p := fun k : Fin (2 ^ d) ↦
      k.1 % 2 = 0 ∧ k.1 / 2 < 2 ^ (d - 1))]
    · refine Finset.sum_bij (fun k hk ↦ ⟨k.1 / 2, (Finset.mem_filter.mp hk).2.2⟩) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_filter.mp hk₁).2.1
        have h2 := (Finset.mem_filter.mp hk₂).2.1
        have hv : k₁.1 / 2 = k₂.1 / 2 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j _
        have hlt : 2 * j.1 < 2 ^ d := by omega
        have hm : (⟨2 * j.1, hlt⟩ : Fin (2 ^ d)) ∈
            Finset.univ.filter (fun k : Fin (2 ^ d) ↦ k.1 % 2 = 0 ∧ k.1 / 2 < 2 ^ (d - 1)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mul_mod_right 2 j.1, ?_⟩
          simp [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        refine ⟨⟨2 * j.1, hlt⟩, hm, ?_⟩
        ext; simp
      · intro k hk
        rw [dite_eq_left (Finset.mem_filter.mp hk).2]
    · intro k _ hne
      by_contra h
      exact hne (dite_eq_right h)
  rw [hbij]
  exact sum_sq_div_datasetVecNorm hu

/-- Normalization `‖|φ₂(u)⟩‖² = 1` for every nonzero `u : Fin (2 ^ (d - 1)) → ℝ` (`1 ≤ d`). -/
theorem datasetPhi2_norm {d : ℕ} (hd : 1 ≤ d) {u : Fin (2 ^ (d - 1)) → ℝ} (hu : u ≠ 0) :
    ∑ q : QubitIdx d, ‖datasetPhi2 u q‖ ^ 2 = 1 := by
  have hsum : ∑ q : QubitIdx d, ‖datasetPhi2 u q‖ ^ 2 =
      ∑ k : Fin (2 ^ d),
        if hj : k.1 / 2 < 2 ^ (d - 1) ∧
            k.1 = 2 * (k.1 / 2) + (if (k.1 / 2) % 2 = 0 then 1 else 0) then
          (u ⟨k.1 / 2, hj.1⟩ / datasetVecNorm u) ^ 2
        else 0 := by
    refine Fintype.sum_equiv (qubitBinEquiv d) _ _ fun q ↦ ?_
    simp only [qubitBinEquiv_apply, datasetPhi2]
    by_cases h : (qubitBinVal q).1 / 2 < 2 ^ (d - 1) ∧
        (qubitBinVal q).1 = 2 * ((qubitBinVal q).1 / 2) +
          (if (qubitBinVal q).1 / 2 % 2 = 0 then 1 else 0)
    · rw [dite_eq_left h, dite_eq_left h, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      have hsign : ((-1 : ℝ) ^ ((qubitBinVal q).1 / 2 % 2 + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hsign, one_mul]
    · rw [dite_eq_right h, dite_eq_right h]; simp
  rw [hsum]
  have hbij : ∑ k : Fin (2 ^ d),
        (if hj : k.1 / 2 < 2 ^ (d - 1) ∧
            k.1 = 2 * (k.1 / 2) + (if (k.1 / 2) % 2 = 0 then 1 else 0) then
          (u ⟨k.1 / 2, hj.1⟩ / datasetVecNorm u) ^ 2
        else 0) =
      ∑ j : Fin (2 ^ (d - 1)), (u j / datasetVecNorm u) ^ 2 := by
    rw [← Finset.sum_filter_of_ne (p := fun k : Fin (2 ^ d) ↦
      k.1 / 2 < 2 ^ (d - 1) ∧ k.1 = 2 * (k.1 / 2) + (if (k.1 / 2) % 2 = 0 then 1 else 0))]
    · refine Finset.sum_bij (fun k hk ↦ ⟨k.1 / 2, (Finset.mem_filter.mp hk).2.1⟩) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_filter.mp hk₁).2.2
        have h2 := (Finset.mem_filter.mp hk₂).2.2
        have hv : k₁.1 / 2 = k₂.1 / 2 := congrArg Fin.val heq
        exact Fin.ext (by rw [h1, h2, hv])
      · intro j _
        let k₀ : ℕ := 2 * j.1 + (if j.1 % 2 = 0 then 1 else 0)
        have hk₀_lt : k₀ < 2 ^ d := two_mul_add_parity_lt hd j.2
        have hk₀_div : k₀ / 2 = j.1 := parity_target_div_two j.1
        have hm : (⟨k₀, hk₀_lt⟩ : Fin (2 ^ d)) ∈ Finset.univ.filter
            (fun k : Fin (2 ^ d) ↦ k.1 / 2 < 2 ^ (d - 1) ∧
              k.1 = 2 * (k.1 / 2) + (if (k.1 / 2) % 2 = 0 then 1 else 0)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk₀_div]; exact j.2,
            by simp only [hk₀_div]; rfl⟩
        refine ⟨⟨k₀, hk₀_lt⟩, hm, ?_⟩
        ext; exact hk₀_div
      · intro k hk
        rw [dite_eq_left (Finset.mem_filter.mp hk).2]
    · intro k _ hne
      by_contra h
      exact hne (dite_eq_right h)
  rw [hbij]
  exact sum_sq_div_datasetVecNorm hu

/-- Normalization `‖|φ₃(u)⟩‖² = 1` for every nonzero `u : Fin (2 ^ (d - 1)) → ℝ` (`1 ≤ d`). -/
theorem datasetPhi3_norm {d : ℕ} (hd : 1 ≤ d) {u : Fin (2 ^ (d - 1)) → ℝ} (hu : u ≠ 0) :
    ∑ q : QubitIdx d, ‖datasetPhi3 u q‖ ^ 2 = 1 := by
  have hnorm_eq : ∀ q : QubitIdx d, ‖datasetPhi3 u q‖ ^ 2 = ‖datasetPhi2 u q‖ ^ 2 := fun q ↦ by
    simp only [datasetPhi3, datasetPhi2]
    by_cases h : (qubitBinVal q).1 / 2 < 2 ^ (d - 1) ∧
        (qubitBinVal q).1 = 2 * ((qubitBinVal q).1 / 2) +
          (if (qubitBinVal q).1 / 2 % 2 = 0 then 1 else 0)
    · rw [dite_eq_left h, dite_eq_left h, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
      have hsign : ((-1 : ℝ) ^ ((qubitBinVal q).1 / 2 % 2 + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hsign, one_mul]
    · rw [dite_eq_right h, dite_eq_right h]
  simp_rw [hnorm_eq]
  exact datasetPhi2_norm hd hu

/-- Explicit `2`-qubit (`Figure_3`) coordinate formulas for `|φ₁(u)⟩`, `|φ₂(u)⟩`, and `|φ₃(u)⟩`
(`ArticleFile_npj.tex:4627-4629`). -/
theorem dataset_two_qubit_figure3 (u : Fin (2 ^ (2 - 1)) → ℝ) :
    (∀ q : QubitIdx 2, datasetPhi1 u q =
      if q = ![0, 0] then ((u 0 / datasetVecNorm u : ℝ) : ℂ)
      else if q = ![1, 0] then ((u 1 / datasetVecNorm u : ℝ) : ℂ)
      else 0) ∧
    (∀ q : QubitIdx 2, datasetPhi2 u q =
      if q = ![0, 1] then ((-(u 0 / datasetVecNorm u) : ℝ) : ℂ)
      else if q = ![1, 0] then ((u 1 / datasetVecNorm u : ℝ) : ℂ)
      else 0) ∧
    (∀ q : QubitIdx 2, datasetPhi3 u q =
      if q = ![0, 1] then ((u 0 / datasetVecNorm u : ℝ) : ℂ)
      else if q = ![1, 0] then ((u 1 / datasetVecNorm u : ℝ) : ℂ)
      else 0) := by
  have hcases : ∀ q : QubitIdx 2,
      q = ![0, 0] ∨ q = ![0, 1] ∨ q = ![1, 0] ∨ q = ![1, 1] := by
    intro q
    have h0 : q 0 = 0 ∨ q 0 = 1 := by rcases q 0 with ⟨v, hv⟩; interval_cases v <;> simp
    have h1 : q 1 = 0 ∨ q 1 = 1 := by rcases q 1 with ⟨v, hv⟩; interval_cases v <;> simp
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  have hval00 : (qubitBinVal (![0, 0] : QubitIdx 2)).1 = 0 := by decide
  have hval01 : (qubitBinVal (![0, 1] : QubitIdx 2)).1 = 1 := by decide
  have hval10 : (qubitBinVal (![1, 0] : QubitIdx 2)).1 = 2 := by decide
  have hval11 : (qubitBinVal (![1, 1] : QubitIdx 2)).1 = 3 := by decide
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · rcases hcases q with rfl | rfl | rfl | rfl <;>
      simp [datasetPhi1, hval00, hval01, hval10, hval11]
  · rcases hcases q with rfl | rfl | rfl | rfl <;>
      simp [datasetPhi2, hval00, hval01, hval10, hval11]
  · rcases hcases q with rfl | rfl | rfl | rfl <;>
      simp [datasetPhi3, hval00, hval01, hval10, hval11]

/-- Explicit `3`-qubit coordinate formulas for `|φ₁(u)⟩`, `|φ₂(u)⟩`, and `|φ₃(u)⟩`
(`ArticleFile_npj.tex:4618-4620`). -/
theorem dataset_three_qubit_eval (u : Fin (2 ^ (3 - 1)) → ℝ) :
    (∀ q : QubitIdx 3, datasetPhi1 u q =
      if q = ![0, 0, 0] then ((u 0 / datasetVecNorm u : ℝ) : ℂ)
      else if q = ![0, 1, 0] then ((u 1 / datasetVecNorm u : ℝ) : ℂ)
      else if q = ![1, 0, 0] then ((u 2 / datasetVecNorm u : ℝ) : ℂ)
      else if q = ![1, 1, 0] then ((u 3 / datasetVecNorm u : ℝ) : ℂ)
      else 0) ∧
    (∀ q : QubitIdx 3, datasetPhi2 u q =
      if q = ![0, 0, 1] then ((-(u 0 / datasetVecNorm u) : ℝ) : ℂ)
      else if q = ![0, 1, 0] then ((u 1 / datasetVecNorm u : ℝ) : ℂ)
      else if q = ![1, 0, 1] then ((-(u 2 / datasetVecNorm u) : ℝ) : ℂ)
      else if q = ![1, 1, 0] then ((u 3 / datasetVecNorm u : ℝ) : ℂ)
      else 0) ∧
    (∀ q : QubitIdx 3, datasetPhi3 u q =
      if q = ![0, 0, 1] then ((u 0 / datasetVecNorm u : ℝ) : ℂ)
      else if q = ![0, 1, 0] then ((u 1 / datasetVecNorm u : ℝ) : ℂ)
      else if q = ![1, 0, 1] then ((u 2 / datasetVecNorm u : ℝ) : ℂ)
      else if q = ![1, 1, 0] then ((u 3 / datasetVecNorm u : ℝ) : ℂ)
      else 0) := by
  have hcases : ∀ q : QubitIdx 3,
      q = ![0, 0, 0] ∨ q = ![0, 0, 1] ∨ q = ![0, 1, 0] ∨ q = ![0, 1, 1] ∨
      q = ![1, 0, 0] ∨ q = ![1, 0, 1] ∨ q = ![1, 1, 0] ∨ q = ![1, 1, 1] := by
    intro q
    have h0 : q 0 = 0 ∨ q 0 = 1 := by rcases q 0 with ⟨v, hv⟩; interval_cases v <;> simp
    have h1 : q 1 = 0 ∨ q 1 = 1 := by rcases q 1 with ⟨v, hv⟩; interval_cases v <;> simp
    have h2 : q 2 = 0 ∨ q 2 = 1 := by rcases q 2 with ⟨v, hv⟩; interval_cases v <;> simp
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2])
    · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]))
    · exact Or.inr (Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2])))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2])))))))
  have hv0 : (qubitBinVal (![0, 0, 0] : QubitIdx 3)).1 = 0 := by decide
  have hv1 : (qubitBinVal (![0, 0, 1] : QubitIdx 3)).1 = 1 := by decide
  have hv2 : (qubitBinVal (![0, 1, 0] : QubitIdx 3)).1 = 2 := by decide
  have hv3 : (qubitBinVal (![0, 1, 1] : QubitIdx 3)).1 = 3 := by decide
  have hv4 : (qubitBinVal (![1, 0, 0] : QubitIdx 3)).1 = 4 := by decide
  have hv5 : (qubitBinVal (![1, 0, 1] : QubitIdx 3)).1 = 5 := by decide
  have hv6 : (qubitBinVal (![1, 1, 0] : QubitIdx 3)).1 = 6 := by decide
  have hv7 : (qubitBinVal (![1, 1, 1] : QubitIdx 3)).1 = 7 := by decide
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · rcases hcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [datasetPhi1, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
  · rcases hcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [datasetPhi2, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
  · rcases hcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [datasetPhi3, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]

/-- Uniform `3`-class dataset class distribution (`ArticleFile_npj.tex:4621-4622`):
`|φ₁(u)⟩` (`Fin 3` index `0`) gets label `true` (`+1`) with probability `1/3`, while
`|φ₂(u)⟩, |φ₃(u)⟩` (indices `1, 2`) get label `false` (`-1`) with probability `1/3` each. -/
def datasetSampleLabelProb : Fin 3 × Bool → ℝ
  | (0, true) => 1 / 3
  | (1, false) => 1 / 3
  | (2, false) => 1 / 3
  | _ => 0

/-- Label marginals `P(y = -1) = 2 * P(y = +1) = 2 / 3` (`ArticleFile_npj.tex:4622`). -/
theorem dataset_label_marginals :
    (∑ x : Fin 3, datasetSampleLabelProb (x, true) = 1 / 3) ∧
      (∑ x : Fin 3, datasetSampleLabelProb (x, false) = 2 / 3) ∧
      (∑ xy : Fin 3 × Bool, datasetSampleLabelProb xy = 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three, Fintype.sum_prod_type,
    datasetSampleLabelProb] <;> norm_num

end DatasetGeneration

/-! ### 2. Readout Parity POVMs (Supplementary Note 14) -/

section SuppNote14POVMs

private def basisProj {d : ℕ} (P : QubitIdx d → Bool) :
    Matrix (QubitIdx d) (QubitIdx d) ℂ :=
  Matrix.diagonal fun q ↦ if P q then 1 else 0

open scoped ComplexOrder in
private lemma basisProj_posSemidef {d : ℕ} (P : QubitIdx d → Bool) :
    (basisProj P).PosSemidef := by
  have hsq : (basisProj P)ᴴ * basisProj P = basisProj P := by
    ext q₁ q₂
    simp only [basisProj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hq : q₁ = q₂
    · subst hq
      rw [Finset.sum_eq_single q₁]
      · by_cases hP : P q₁ <;> simp [hP]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ q₁) h
    · simp only [hq, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk1 : k = q₁
      · subst hk1; simp [hq]
      · simp [hk1]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self (basisProj P)

private def parityBinaryObservable {d : ℕ} (P : QubitIdx d → Bool) :
    QuantumInformation.QuantumObservable (QubitIdx d) Bool :=
  QuantumInformation.QuantumObservable.mk
    (fun b ↦ CStarMatrix.ofMatrix (if b then basisProj P else basisProj (fun q ↦ !P q)))
    (fun b ↦ by
      cases b
      · exact CStarMatrix.nonneg_iff_posSemidef.mpr (basisProj_posSemidef _)
      · exact CStarMatrix.nonneg_iff_posSemidef.mpr (basisProj_posSemidef _))
    (by
      rw [Fintype.sum_bool]
      ext q₁ q₂
      have hsum : (CStarMatrix.ofMatrix (basisProj P) +
          CStarMatrix.ofMatrix (basisProj (fun q ↦ !P q))) q₁ q₂ =
          (basisProj P + basisProj (fun q ↦ !P q)) q₁ q₂ := rfl
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [hsum]
      by_cases hq : q₁ = q₂
      · subst hq
        simp only [basisProj, Matrix.add_apply, Matrix.diagonal_apply_eq,
          CStarMatrix.one_apply_eq]
        by_cases hP : P q₁ = true
        · simp [hP]
        · simp [hP]
      · simp [basisProj, hq])

/-- `3`-qubit readout parity POVM (`SupplementMaterial_npj.tex:835`):
`Λ_{+1} = |000⟩⟨000| + |011⟩⟨011| + |101⟩⟨101| + |110⟩⟨110|` (`true`) and
`Λ_{-1} = I - Λ_{+1}` (`false`). -/
def suppNote14POVM3Q : QuantumInformation.QuantumObservable (QubitIdx 3) Bool :=
  parityBinaryObservable fun q ↦ decide (((q 0).1 + (q 1).1 + (q 2).1) % 2 = 0)

/-- Evaluation of `suppNote14POVM3Q true` as the sum of the 4 even-Hamming-weight projectors. -/
theorem suppNote14POVM3Q_true_eq :
    CStarMatrix.ofMatrix.symm (suppNote14POVM3Q true) =
      pureDensity (fun q : QubitIdx 3 ↦ if q = ![0, 0, 0] then (1 : ℂ) else 0) +
        pureDensity (fun q : QubitIdx 3 ↦ if q = ![0, 1, 1] then (1 : ℂ) else 0) +
        pureDensity (fun q : QubitIdx 3 ↦ if q = ![1, 0, 1] then (1 : ℂ) else 0) +
        pureDensity (fun q : QubitIdx 3 ↦ if q = ![1, 1, 0] then (1 : ℂ) else 0) := by
  have heq : CStarMatrix.ofMatrix.symm (suppNote14POVM3Q true) =
      basisProj (fun q : QubitIdx 3 ↦ decide (((q 0).1 + (q 1).1 + (q 2).1) % 2 = 0)) := rfl
  rw [heq]
  ext x y
  rcases hx0 : x 0 with ⟨x0, hx0lt⟩
  rcases hx1 : x 1 with ⟨x1, hx1lt⟩
  rcases hx2 : x 2 with ⟨x2, hx2lt⟩
  rcases hy0 : y 0 with ⟨y0, hy0lt⟩
  rcases hy1 : y 1 with ⟨y1, hy1lt⟩
  rcases hy2 : y 2 with ⟨y2, hy2lt⟩
  rw [show x = ![⟨x0, hx0lt⟩, ⟨x1, hx1lt⟩, ⟨x2, hx2lt⟩] from
      funext fun r ↦ by fin_cases r <;> simp [hx0, hx1, hx2],
    show y = ![⟨y0, hy0lt⟩, ⟨y1, hy1lt⟩, ⟨y2, hy2lt⟩] from
      funext fun r ↦ by fin_cases r <;> simp [hy0, hy1, hy2]]
  interval_cases x0 <;> interval_cases x1 <;> interval_cases x2 <;>
    interval_cases y0 <;> interval_cases y1 <;> interval_cases y2 <;>
    simp [basisProj, pureDensity_apply]

/-- General `d`-qubit even-decimal readout POVM (`SupplementMaterial_npj.tex:838`):
`Λ_{+1} = ∑_{j even} |bin(j)⟩⟨bin(j)|` (`true`) and `Λ_{-1} = I - Λ_{+1}` (`false`),
used for `d = 4, 5, 6`. -/
def suppNote14POVMEven (d : ℕ) : QuantumInformation.QuantumObservable (QubitIdx d) Bool :=
  parityBinaryObservable fun q ↦ decide ((qubitBinVal q).1 % 2 = 0)

theorem suppNote14POVMEven_true_eq (d : ℕ) :
    CStarMatrix.ofMatrix.symm (suppNote14POVMEven d true) =
      ∑ j : Fin (2 ^ d),
        if j.1 % 2 = 0 then pureDensity (fun q ↦ if q = qubitOfBin j then 1 else 0) else 0 := by
  have heq : CStarMatrix.ofMatrix.symm (suppNote14POVMEven d true) =
      basisProj (fun q : QubitIdx d ↦ decide ((qubitBinVal q).1 % 2 = 0)) := rfl
  rw [heq]
  ext x y
  simp only [basisProj, Matrix.diagonal_apply, Matrix.sum_apply]
  have hterm : ∀ j : Fin (2 ^ d),
      (if j.1 % 2 = 0 then
          pureDensity (fun q : QubitIdx d ↦ if q = qubitOfBin j then (1 : ℂ) else 0)
        else 0) x y =
      if j = qubitBinVal x then
        (if x = y ∧ (qubitBinVal x).1 % 2 = 0 then (1 : ℂ) else 0)
      else 0 := by
    intro j
    by_cases hj : j = qubitBinVal x
    · subst hj
      have hxbin : qubitOfBin (qubitBinVal x) = x := (qubitBinEquiv d).left_inv x
      by_cases hmod : (qubitBinVal x).1 % 2 = 0
      · by_cases hxy : x = y
        · subst hxy; simp [hmod, hxbin]
        · simp [hmod, hxy, hxbin, Ne.symm hxy]
      · simp [hmod]
    · have hne : x ≠ qubitOfBin j := fun h ↦ hj ((qubitBinEquiv d).symm_apply_eq.mp h.symm)
      by_cases hmod : j.1 % 2 = 0 <;> simp [hmod, hne, hj]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (qubitBinVal x)
    (fun _ ↦ if x = y ∧ (qubitBinVal x).1 % 2 = 0 then (1 : ℂ) else 0)]
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

end SuppNote14POVMs

/-! ### 3. Concrete `3Q`–`6Q` Parameterized Quantum Circuits (Supplementary Note 14) -/

section SuppNote14PQCs

/-- Controlled-NOT permutation on `d` qubits with control qubit `ctrl` and target qubit `targ`
(when `ctrl = targ`, acts as the identity so `cnotGate` is always unitary). -/
def cnotQubitPerm {d : ℕ} (ctrl targ : Fin d) (x : QubitIdx d) : QubitIdx d :=
  if ctrl = targ then x else Function.update x targ (x ctrl + x targ)

lemma cnotQubitPerm_involutive {d : ℕ} (ctrl targ : Fin d) (x : QubitIdx d) :
    cnotQubitPerm ctrl targ (cnotQubitPerm ctrl targ x) = x := by
  by_cases hct : ctrl = targ
  · simp [cnotQubitPerm, hct]
  · simp only [cnotQubitPerm, hct, ↓reduceIte]
    ext q
    by_cases hqt : q = targ
    · subst hqt
      simp only [Function.update_self, Function.update_of_ne hct]
      rcases x ctrl with ⟨vc, hvc⟩; rcases x q with ⟨vt, hvt⟩
      simp [Fin.add_def]; omega
    · simp [Function.update_of_ne hqt]

/-- Generalized `d`-qubit CNOT gate matrix `|x⟩ ↦ |cnotQubitPerm ctrl targ x⟩`. -/
def cnotGateMatrix {d : ℕ} (ctrl targ : Fin d) :
    Matrix (QubitIdx d) (QubitIdx d) ℂ :=
  Matrix.of fun x y ↦ if x = cnotQubitPerm ctrl targ y then 1 else 0

lemma cnotGateMatrix_mem_unitaryGroup {d : ℕ} (ctrl targ : Fin d) :
    cnotGateMatrix ctrl targ ∈ unitaryGroup (QubitIdx d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cnotGateMatrix, Matrix.of_apply,
    Matrix.one_apply]
  have hterm : ∀ z : QubitIdx d,
      star (if z = cnotQubitPerm ctrl targ x then (1 : ℂ) else 0) *
        (if z = cnotQubitPerm ctrl targ y then 1 else 0) =
      if z = cnotQubitPerm ctrl targ x then
        (if z = cnotQubitPerm ctrl targ y then 1 else 0)
      else 0 := fun z ↦ by split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heq : cnotQubitPerm ctrl targ x = cnotQubitPerm ctrl targ y ↔ x = y :=
    ⟨fun h ↦ by simpa [cnotQubitPerm_involutive] using congrArg (cnotQubitPerm ctrl targ) h,
      fun h ↦ by rw [h]⟩
  simp [heq]

/-- `d`-qubit CNOT unitary element in `Matrix.unitaryGroup (QubitIdx d) ℂ`. -/
def cnotGate {d : ℕ} (ctrl targ : Fin d) : unitaryGroup (QubitIdx d) ℂ :=
  ⟨cnotGateMatrix ctrl targ, cnotGateMatrix_mem_unitaryGroup ctrl targ⟩

/-- `3`-qubit, `L = 3` PQC (`SupplementMaterial_npj.tex:855-860`):
three `R_Y` rotation layers, each followed by `CNOT(1, 2) * CNOT(0, 1)`. -/
def pqc3Q : LayeredPQC 3 3 where
  pauli _ _ := .Y
  fixedGate _ := cnotGate 1 2 * cnotGate 0 1

/-- `4`-qubit, `L = 4` PQC (`SupplementMaterial_npj.tex:866-872`):
layers `(Y, Z, Y, Z)` with entangling layers after layers `1` and `3`:
- `layer 1`: `CNOT(3, 0) * CNOT(1, 2) * (CNOT(0, 1) * CNOT(2, 3))`
- `layer 3`: `CNOT(3, 1) * CNOT(0, 2)`
(Note: prose at `SupplementMaterial_npj.tex:862` writes "two layers" referring to the two
`(R_Z ∘ R_Y) + entangler` macro-blocks, which expand into `L = 4` `LayeredPQC` layers.) -/
def pqc4Q : LayeredPQC 4 4 where
  pauli a _ := if a.1 % 2 = 0 then .Y else .Z
  fixedGate a := match a.1 with
    | 1 => cnotGate 3 0 * cnotGate 1 2 * (cnotGate 0 1 * cnotGate 2 3)
    | 3 => cnotGate 3 1 * cnotGate 0 2
    | _ => 1

/-- `5`-qubit, `L = 6` PQC-1 (`SupplementMaterial_npj.tex:876-886`):
alternating `R_Y, R_Z` layers with cyclic CNOT entanglers after layers `1, 3, 5`:
- `layer 1`: `CNOT(1, 2) * CNOT(3, 4)`
- `layer 3`: `CNOT(4, 0) * CNOT(0, 1) * CNOT(2, 3)`
- `layer 5`: `CNOT(1, 2) * CNOT(3, 4)`. -/
def pqc5Q1 : LayeredPQC 5 6 where
  pauli a _ := if a.1 % 2 = 0 then .Y else .Z
  fixedGate a := match a.1 with
    | 1 => cnotGate 1 2 * cnotGate 3 4
    | 3 => cnotGate 4 0 * cnotGate 0 1 * cnotGate 2 3
    | 5 => cnotGate 1 2 * cnotGate 3 4
    | _ => 1

/-- `5`-qubit, `L = 6` PQC-2 (`SupplementMaterial_npj.tex:889-898`):
axis sequence `(Y, Z, Y, Z, Y, Z)` with a single cyclic CNOT block after layer `2`:
`CNOT(4, 0) * (CNOT(0, 1) * CNOT(2, 3)) * (CNOT(1, 2) * CNOT(3, 4))`. -/
def pqc5Q2 : LayeredPQC 5 6 where
  pauli a _ := if a.1 % 2 = 0 then .Y else .Z
  fixedGate a := if a.1 = 2 then
    cnotGate 4 0 * (cnotGate 0 1 * cnotGate 2 3) * (cnotGate 1 2 * cnotGate 3 4)
  else 1

/-- `6`-qubit, `L = 6` PQC-1 (`SupplementMaterial_npj.tex:902-912`):
alternating `R_Y, R_Z` layers with CNOT entanglers after layers `1, 3, 5`:
- `layer 1`: `CNOT(0, 1) * CNOT(2, 3) * CNOT(4, 5)`
- `layer 3`: `CNOT(5, 0) * CNOT(1, 2) * CNOT(3, 4)`
- `layer 5`: `CNOT(0, 1) * CNOT(2, 3) * CNOT(4, 5)`. -/
def pqc6Q1 : LayeredPQC 6 6 where
  pauli a _ := if a.1 % 2 = 0 then .Y else .Z
  fixedGate a := match a.1 with
    | 1 => cnotGate 0 1 * cnotGate 2 3 * cnotGate 4 5
    | 3 => cnotGate 5 0 * cnotGate 1 2 * cnotGate 3 4
    | 5 => cnotGate 0 1 * cnotGate 2 3 * cnotGate 4 5
    | _ => 1

/-- `6`-qubit, `L = 8` PQC-2 (`SupplementMaterial_npj.tex:915-925`):
8 alternating `(Y, Z)` layers with an entangling block after layer `3`:
`CNOT(5, 0) * (CNOT(1, 2) * CNOT(3, 4)) * (CNOT(0, 1) * CNOT(2, 3) * CNOT(4, 5))`. -/
def pqc6Q2 : LayeredPQC 6 8 where
  pauli a _ := if a.1 % 2 = 0 then .Y else .Z
  fixedGate a := if a.1 = 3 then
    cnotGate 5 0 * (cnotGate 1 2 * cnotGate 3 4) * (cnotGate 0 1 * cnotGate 2 3 * cnotGate 4 5)
  else 1

/-- Exact parameter dimensions `(3Q: 9, 4Q: 16, 5Q-1/2: 30, 6Q-1: 36, 6Q-2: 48)` matching the
regularization threshold table in `SupplementMaterial_npj.tex:928`. -/
theorem suppNote14_pqc_param_counts :
    Fintype.card (Coord 3 3) = 9 ∧ Fintype.card (Coord 4 4) = 16 ∧
      Fintype.card (Coord 5 6) = 30 ∧ Fintype.card (Coord 6 6) = 36 ∧
      Fintype.card (Coord 6 8) = 48 := by
  decide

end SuppNote14PQCs

/-! ### 4. `2-RQSGD` and `6-RQSGD` Gradient Estimators (Supplementary Note 14) -/

section RQSGD

/-- `2-RQSGD` 3-shot per-coordinate gradient estimator (`SupplementMaterial_npj.tex:939-942`):
averages 3 independent Algorithm 3 single-coordinate estimators `(-1)^{1+b_r} ℓ(y_r, ŷ_r)`. -/
def rqsgd2CoordEst {γ : Type*} (ℓ : γ → γ → ℝ)
    (samples : Fin 3 → γ × (γ × Fin 2)) : ℝ :=
  (1 / 3 : ℝ) * ∑ r : Fin 3, coordGradEst ℓ (samples r).1 (samples r).2

/-- Sparse pairwise `2-RQSGD` gradient vector (`SupplementMaterial_npj.tex:942`), combining two
3-shot coordinate estimators via `gradEstimator c i j g_i g_j`. -/
def rqsgd2Estimator {κ γ : Type*} [DecidableEq κ] (c : ℕ) (ℓ : γ → γ → ℝ) (i j : κ)
    (s₁ s₂ : Fin 3 → γ × (γ × Fin 2)) : κ → ℝ :=
  gradEstimator c i j (rqsgd2CoordEst ℓ s₁) (rqsgd2CoordEst ℓ s₂)

/-- Conditional unbiasedness of the 3-shot `rqsgd2CoordEst` on a single coordinate `(a, p)`:
averaging over 3 i.i.d. data + ancilla measurement outcomes recovers `∂_{(a,p)} L(θ)`. -/
theorem unbiased_rqsgd2CoordEst {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (Q : χ × γ → ℝ) (hQ_sum : ∑ xy : χ × γ, Q xy = 1)
    (φ : χ → (QubitIdx d → ℂ)) (hφ : ∀ x, ∑ i, ‖φ x i‖ ^ 2 = 1)
    (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    (k : Coord d L) :
    let P : (χ × γ) × (γ × Fin 2) → ℝ :=
      fun s ↦ Q s.1 * gradOutcomeProb C θ Λ k.1 k.2 (φ s.1.1) s.2
    ∑ s : Fin 3 → (χ × γ) × (γ × Fin 2),
        (∏ r : Fin 3, P (s r)) * rqsgd2CoordEst ℓ (fun r ↦ ((s r).1.2, (s r).2)) =
      deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k) := by
  intro P
  let S := (χ × γ) × (γ × Fin 2)
  have hP_sum : ∑ s : S, P s = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ xy : χ × γ, ∑ o : γ × Fin 2, P (xy, o) = Q xy := fun xy ↦ by
      simp only [P, ← Finset.mul_sum, Fintype.sum_prod_type]
      rw [sum_gradOutcomeProb_eq_one C θ Λ k.1 k.2 (hφ xy.1), mul_one]
    simp_rw [hinner, hQ_sum]
  have hG_unbiased : ∑ s : S, P s * coordGradEst ℓ s.1.2 s.2 =
      deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k) := by
    rw [Fintype.sum_prod_type, expectedLoss_partialDeriv Q φ C θ k Λ ℓ]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    simp only [P, mul_assoc, ← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1
    exact unbiased_coordGradEst C θ Λ ℓ k.1 k.2 (φ xy.1) xy.2
  have hprod_sum : ∀ f : S → ℝ,
      ∑ s : Fin 3 → S, (∏ r : Fin 3, P (s r)) * f (s 0) =
        ∑ s₀ : S, P s₀ * f s₀ := fun f ↦ by
    let e : S × (Fin 2 → S) ≃ (Fin 3 → S) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ S) p.1 p.2
        invFun := fun s ↦ (s 0, Fin.tail s)
        left_inv := fun ⟨a, g⟩ ↦ by ext <;> simp [Fin.tail]
        right_inv := fun s ↦ Fin.cons_self_tail s }
    rw [← Fintype.sum_equiv e _ (fun s ↦ (∏ r : Fin 3, P (s r)) * f (s 0)) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have h0 : ∀ s₀ : S,
        ∑ rest : Fin 2 → S, (∏ r : Fin 3, P (e (s₀, rest) r)) * f (e (s₀, rest) 0) =
          P s₀ * f s₀ := fun s₀ ↦ by
      have hsplit : ∀ rest : Fin 2 → S,
          (∏ r : Fin 3, P (e (s₀, rest) r)) * f (e (s₀, rest) 0) =
            (P s₀ * f s₀) * ∏ i : Fin 2, P (rest i) := fun rest ↦ by
        rw [Fin.prod_univ_succ]
        simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
        ring
      simp_rw [hsplit, ← Finset.mul_sum]
      have hprod1 : ∑ rest : Fin 2 → S, ∏ i : Fin 2, P (rest i) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin 2) (x : S) ↦ P x)]
        simp_rw [hP_sum]
        exact Finset.prod_const_one
      rw [hprod1, mul_one]
    simp_rw [h0]
  have hterm : ∀ r₀ : Fin 3,
      ∑ s : Fin 3 → S, (∏ r : Fin 3, P (s r)) * coordGradEst ℓ (s r₀).1.2 (s r₀).2 =
        deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k) := by
    intro r₀
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 r₀
    let ePerm : (Fin 3 → S) ≃ (Fin 3 → S) := Equiv.piCongrLeft' (fun _ ↦ S) τ
    have heq : ∑ s : Fin 3 → S, (∏ r : Fin 3, P (s r)) * coordGradEst ℓ (s r₀).1.2 (s r₀).2 =
        ∑ s : Fin 3 → S, (∏ r : Fin 3, P (s r)) * coordGradEst ℓ (s 0).1.2 (s 0).2 := by
      refine Fintype.sum_equiv ePerm _ _ fun s ↦ ?_
      have hprod : ∏ r : Fin 3, P (ePerm s r) = ∏ r : Fin 3, P (s r) := by
        simp only [ePerm, Equiv.piCongrLeft'_apply]
        exact τ.symm.prod_comp (fun r ↦ P (s r))
      have h0 : ePerm s 0 = s r₀ := by simp [ePerm, Equiv.piCongrLeft'_apply, τ]
      rw [hprod, h0]
    rw [heq, hprod_sum (fun x ↦ coordGradEst ℓ x.1.2 x.2), hG_unbiased]
  simp only [rqsgd2CoordEst, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm_mul : ∀ r₀ : Fin 3,
      ∑ s : Fin 3 → S, (∏ r : Fin 3, P (s r)) *
          ((1 / 3 : ℝ) * coordGradEst ℓ (s r₀).1.2 (s r₀).2) =
        (1 / 3 : ℝ) *
          deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k) := by
    intro r₀
    simp_rw [← mul_assoc, mul_comm _ (1 / 3 : ℝ), mul_assoc, ← Finset.mul_sum]
    rw [hterm r₀]
  have hsum3 : (∑ _r₀ : Fin 3, (1 / 3 : ℝ) *
      deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k)) =
      deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  calc
    ∑ r₀ : Fin 3, ∑ s : Fin 3 → S,
        (∏ r : Fin 3, P (s r)) * ((1 / 3 : ℝ) * coordGradEst ℓ (s r₀).1.2 (s r₀).2) =
      ∑ _r₀ : Fin 3, (1 / 3 : ℝ) *
        deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k) :=
      Finset.sum_congr rfl fun r₀ _ ↦ hterm_mul r₀
    _ = deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k) :=
      hsum3

/-- **Unbiasedness of `2-RQSGD` (`SupplementMaterial_npj.tex:939-942`)**: for `2 ≤ L * d`, averaging
`rqsgd2Estimator` over uniformly random distinct pairs `(i, j)` and two independent 3-shot batches
recovers the exact loss gradient `∇L(θ)`. -/
theorem unbiased_rqsgd2Estimator {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (hc : 2 ≤ Fintype.card (Coord d L))
    (Q : χ × γ → ℝ) (hQ_sum : ∑ xy : χ × γ, Q xy = 1)
    (φ : χ → (QubitIdx d → ℂ)) (hφ : ∀ x, ∑ i, ‖φ x i‖ ^ 2 = 1)
    (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ) :
    let c := Fintype.card (Coord d L)
    let P : Coord d L → (Fin 3 → (χ × γ) × (γ × Fin 2)) → ℝ :=
      fun k s ↦ ∏ r : Fin 3, Q (s r).1 * gradOutcomeProb C θ Λ k.1 k.2 (φ (s r).1.1) (s r).2
    ((c * (c - 1) : ℝ))⁻¹ •
      ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        ∑ s₁ : Fin 3 → (χ × γ) × (γ × Fin 2), ∑ s₂ : Fin 3 → (χ × γ) × (γ × Fin 2),
          (P p.1 s₁ * P p.2 s₂) •
            rqsgd2Estimator c ℓ p.1 p.2 (fun r ↦ ((s₁ r).1.2, (s₁ r).2))
              (fun r ↦ ((s₂ r).1.2, (s₂ r).2)) =
      fun k ↦ deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t)))
        (θ k) := by
  intro c P
  let S := (χ × γ) × (γ × Fin 2)
  let G : Coord d L → (Fin 3 → S) → ℝ :=
    fun _ s ↦ rqsgd2CoordEst ℓ (fun r ↦ ((s r).1.2, (s r).2))
  have hP_sum : ∀ k : Coord d L, ∑ s : Fin 3 → S, P k s = 1 := by
    intro k
    let p1 : S → ℝ := fun x ↦ Q x.1 * gradOutcomeProb C θ Λ k.1 k.2 (φ x.1.1) x.2
    have h1 : ∑ x : S, p1 x = 1 := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ xy : χ × γ, ∑ o : γ × Fin 2, p1 (xy, o) = Q xy := fun xy ↦ by
        simp only [p1, ← Finset.mul_sum, Fintype.sum_prod_type]
        rw [sum_gradOutcomeProb_eq_one C θ Λ k.1 k.2 (hφ xy.1), mul_one]
      simp_rw [hinner, hQ_sum]
    have hsum_pi : ∑ s : Fin 3 → S, (∏ r : Fin 3, p1 (s r)) =
        ∏ _r : Fin 3, ∑ x : S, p1 x :=
      (Fintype.prod_sum (fun (_ : Fin 3) (x : S) ↦ p1 x)).symm
    change ∑ s : Fin 3 → S, (∏ r : Fin 3, p1 (s r)) = 1
    rw [hsum_pi, h1, Finset.prod_const_one]
  have hG_unbiased : ∀ k : Coord d L, ∑ s : Fin 3 → S, P k s * G k s =
      deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k) :=
    fun k ↦ unbiased_rqsgd2CoordEst Q hQ_sum φ hφ C θ Λ ℓ k
  exact unbiased_pairwise_gradEstimator hc P G _ hP_sum hG_unbiased

/-- `6-RQSGD` 6-coordinate sparse gradient estimator (`SupplementMaterial_npj.tex:942-944`):
given 6 selected coordinates `j : Fin 6 → κ` and 6 single-shot estimates `g : Fin 6 → ℝ`, forms
`g = (c / 6) (g 0 e_{j_0} + ⋯ + g 5 e_{j_5})`. -/
def rqsgd6Estimator {κ : Type*} [DecidableEq κ] (c : ℕ) (j : Fin 6 → κ) (g : Fin 6 → ℝ) :
    κ → ℝ :=
  ((c : ℝ) / 6) • ∑ r : Fin 6, (g r) • Pi.single (j r) 1

lemma rqsgd6Estimator_apply {κ : Type*} [DecidableEq κ] (c : ℕ) (j : Fin 6 → κ) (g : Fin 6 → ℝ)
    (k : κ) :
    rqsgd6Estimator c j g k = ((c : ℝ) / 6) * ∑ r : Fin 6, if k = j r then g r else 0 := by
  simp [rqsgd6Estimator, Finset.sum_apply, Pi.single_apply]

/-- **Unbiasedness of `6-RQSGD` (`SupplementMaterial_npj.tex:942-944`)**: averaging
`rqsgd6Estimator` over 6 i.i.d. uniformly chosen coordinates `j : Fin 6 → Coord d L` and 6
independent single-coordinate Algorithm 3 samples recovers `∇L(θ)`. -/
theorem unbiased_rqsgd6Estimator {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (hc : 1 ≤ Fintype.card (Coord d L))
    (Q : χ × γ → ℝ) (hQ_sum : ∑ xy : χ × γ, Q xy = 1)
    (φ : χ → (QubitIdx d → ℂ)) (hφ : ∀ x, ∑ i, ‖φ x i‖ ^ 2 = 1)
    (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ) :
    let c := Fintype.card (Coord d L)
    let S := (χ × γ) × (γ × Fin 2)
    let P : Coord d L → S → ℝ :=
      fun k s ↦ Q s.1 * gradOutcomeProb C θ Λ k.1 k.2 (φ s.1.1) s.2
    ((c : ℝ) ^ 6)⁻¹ •
      ∑ j : Fin 6 → Coord d L, ∑ s : Fin 6 → S,
        (∏ r : Fin 6, P (j r) (s r)) •
          rqsgd6Estimator c j (fun r ↦ coordGradEst ℓ (s r).1.2 (s r).2) =
      fun k ↦ deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t)))
        (θ k) := by
  intro c S P
  let v : Coord d L → ℝ :=
    fun k ↦ deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k)
  have hP_sum : ∀ k : Coord d L, ∑ s : S, P k s = 1 := fun k ↦ by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ xy : χ × γ, ∑ o : γ × Fin 2, P k (xy, o) = Q xy := fun xy ↦ by
      simp only [P, ← Finset.mul_sum, Fintype.sum_prod_type]
      rw [sum_gradOutcomeProb_eq_one C θ Λ k.1 k.2 (hφ xy.1), mul_one]
    simp_rw [hinner, hQ_sum]
  have hG_unbiased : ∀ k : Coord d L, ∑ s : S, P k s * coordGradEst ℓ s.1.2 s.2 = v k := by
    intro k
    dsimp only [v]
    rw [Fintype.sum_prod_type, expectedLoss_partialDeriv Q φ C θ k Λ ℓ]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    simp only [P, mul_assoc, ← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1
    exact unbiased_coordGradEst C θ Λ ℓ k.1 k.2 (φ xy.1) xy.2
  have hsum_r : ∀ (j : Fin 6 → Coord d L) (r₀ : Fin 6),
      ∑ s : Fin 6 → S, (∏ r : Fin 6, P (j r) (s r)) * coordGradEst ℓ (s r₀).1.2 (s r₀).2 =
        v (j r₀) := by
    intro j r₀
    let τ : Equiv.Perm (Fin 6) := Equiv.swap 0 r₀
    let ePerm : (Fin 6 → S) ≃ (Fin 6 → S) := Equiv.piCongrLeft' (fun _ ↦ S) τ
    have heq : ∑ s : Fin 6 → S, (∏ r : Fin 6, P (j r) (s r)) *
          coordGradEst ℓ (s r₀).1.2 (s r₀).2 =
        ∑ s : Fin 6 → S, (∏ r : Fin 6, P (j (τ.symm r)) (s r)) *
          coordGradEst ℓ (s 0).1.2 (s 0).2 := by
      refine Fintype.sum_equiv ePerm _ _ fun s ↦ ?_
      have hprod : ∏ r : Fin 6, P (j (τ.symm r)) (ePerm s r) = ∏ r : Fin 6, P (j r) (s r) := by
        simp only [ePerm, Equiv.piCongrLeft'_apply]
        exact τ.symm.prod_comp (fun r ↦ P (j r) (s r))
      have h0 : ePerm s 0 = s r₀ := by simp [ePerm, Equiv.piCongrLeft'_apply, τ]
      rw [hprod, h0]
    rw [heq]
    let e0 : S × (Fin 5 → S) ≃ (Fin 6 → S) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ S) p.1 p.2
        invFun := fun s ↦ (s 0, Fin.tail s)
        left_inv := fun ⟨a, f⟩ ↦ by ext <;> simp [Fin.tail]
        right_inv := fun s ↦ Fin.cons_self_tail s }
    rw [← Fintype.sum_equiv e0 _ (fun s ↦ (∏ r : Fin 6, P (j (τ.symm r)) (s r)) *
      coordGradEst ℓ (s 0).1.2 (s 0).2) (fun _ ↦ rfl), Fintype.sum_prod_type]
    have htail : ∀ s₀ : S,
        ∑ rest : Fin 5 → S,
          (∏ r : Fin 6, P (j (τ.symm r)) (e0 (s₀, rest) r)) *
            coordGradEst ℓ (e0 (s₀, rest) 0).1.2 (e0 (s₀, rest) 0).2 =
          P (j r₀) s₀ * coordGradEst ℓ s₀.1.2 s₀.2 := fun s₀ ↦ by
      have hsplit : ∀ rest : Fin 5 → S,
          (∏ r : Fin 6, P (j (τ.symm r)) (e0 (s₀, rest) r)) *
            coordGradEst ℓ (e0 (s₀, rest) 0).1.2 (e0 (s₀, rest) 0).2 =
          (P (j r₀) s₀ * coordGradEst ℓ s₀.1.2 s₀.2) *
            ∏ i : Fin 5, P (j (τ.symm i.succ)) (rest i) := fun rest ↦ by
        rw [Fin.prod_univ_succ]
        have h0 : τ.symm 0 = r₀ := by simp [τ]
        simp only [e0, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, h0]
        ring
      simp_rw [hsplit, ← Finset.mul_sum]
      have hprod1 : ∑ rest : Fin 5 → S, ∏ i : Fin 5, P (j (τ.symm i.succ)) (rest i) = 1 := by
        rw [← Fintype.prod_sum (fun (i : Fin 5) (x : S) ↦ P (j (τ.symm i.succ)) x)]
        simp_rw [hP_sum]
        exact Finset.prod_const_one
      rw [hprod1, mul_one]
    simp_rw [htail, hG_unbiased]
  have hinner_j : ∀ (j : Fin 6 → Coord d L) (k : Coord d L),
      (∑ s : Fin 6 → S, (∏ r : Fin 6, P (j r) (s r)) •
          rqsgd6Estimator c j (fun r ↦ coordGradEst ℓ (s r).1.2 (s r).2)) k =
        ((c : ℝ) / 6) * ∑ r : Fin 6, if k = j r then v (j r) else 0 := fun j k ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rqsgd6Estimator_apply]
    simp_rw [show ∀ s : Fin 6 → S, (∏ r : Fin 6, P (j r) (s r)) *
        (((c : ℝ) / 6) * ∑ r : Fin 6, if k = j r then coordGradEst ℓ (s r).1.2 (s r).2 else 0) =
      ((c : ℝ) / 6) * ∑ r : Fin 6, if k = j r then
        (∏ r' : Fin 6, P (j r') (s r')) * coordGradEst ℓ (s r).1.2 (s r).2 else 0 from fun s ↦ by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hkr : k = j r
    · simp only [hkr, ↓reduceIte]; exact hsum_r j r
    · simp [hkr]
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hinner_j, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ r₀ : Fin 6,
      (∑ j : Fin 6 → Coord d L, if k = j r₀ then v (j r₀) else 0) = (c : ℝ) ^ 5 * v k := by
    intro r₀
    let τ : Equiv.Perm (Fin 6) := Equiv.swap 0 r₀
    have heq : (∑ j : Fin 6 → Coord d L, if k = j r₀ then v (j r₀) else 0) =
        ∑ j : Fin 6 → Coord d L, if k = j 0 then v (j 0) else 0 := by
      refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Coord d L) τ) _ _ fun j ↦ ?_
      simp [Equiv.piCongrLeft'_apply, τ]
    rw [heq]
    let e0 : Coord d L × (Fin 5 → Coord d L) ≃ (Fin 6 → Coord d L) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ Coord d L) p.1 p.2
        invFun := fun j ↦ (j 0, Fin.tail j)
        left_inv := fun ⟨a, f⟩ ↦ by ext <;> simp [Fin.tail]
        right_inv := fun j ↦ Fin.cons_self_tail j }
    rw [← Fintype.sum_equiv e0 _ (fun j ↦ if k = j 0 then v (j 0) else 0) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp only [e0, Equiv.coe_fn_mk, Fin.cons_zero]
    rw [Finset.sum_comm]
    have hx : ∑ x : Coord d L, (if k = x then v x else 0) = v k := by
      simp [Finset.sum_ite_eq]
    simp_rw [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    rfl
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  field_simp [hc_pos.ne']
  ring

end RQSGD

end Papers.arxiv_2407_13858
