module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gough, Nina H. Amini, "An Exact
   Formula for Quantum Entropy Production along Quantum Trajectories", arXiv:2407.06378 (v1),
   https://arxiv.org/abs/2407.06378. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.DataProcessing2
public import Papers.arxiv_2407_06378.DiscreteEvolution

import Mathlib.Data.EReal.Operations
import TauCeti.Data.EReal.Operations
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Holevo Information, Information Gain and Loss, and Entropy Production Inequalities

Formalization of Section 3 (`main.tex`, ll. 393–552) of John E. Gough and Nina H. Amini, *An Exact
Formula for Quantum Entropy Production along Quantum Trajectories* (`arXiv:2407.06378v1`):
- **Entropies & Holevo information** (`main.tex`, ll. 403–452): `uncondEntropy`, `avgCondEntropy`,
  `holevoInfoPred`, `holevoInfo`, support containment, relative-entropy identities, Klein
  nonnegativity, and vanishing characterization.
- **Gain and loss** (`main.tex`, ll. 456–506): `holevoIncrement`, `holevoGain`, `holevoLoss`,
  $\Delta H_n = G_n - L_n$, concavity and quantum data-processing nonnegativity, plus a two-qubit
  counterexample to strict positivity of $L_n$ (`main.tex`, l. 479) and strict-positivity witness.
- **Section 3.1 entropy bounds** (`main.tex`, ll. 515–551): `ancillaMarginalMap`,
  `ancillaMarginalStep`, `uncondEntropyIncrement`, step mutual information, and $\Delta S_n$ bounds.
-/

public section
noncomputable section
open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2407_06378

section Entropies
variable {s a Y : Type*} [Fintype s] [DecidableEq s] [Fintype a]

/-- Unconditional system von Neumann entropy $S_n = \mathsf{S}(\rho_n)$ after $n$ steps. -/
def uncondEntropy (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (n : ℕ) (ρ₀ : Matrix s s ℂ) :
    ℝ := (uncondState V σ n ρ₀).vonNeumannEntropy
theorem uncondEntropy_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (n : ℕ)
    (ρ₀ : Matrix s s ℂ) : uncondEntropy V σ n ρ₀ = (uncondState V σ n ρ₀).vonNeumannEntropy := by
  rfl
@[simp, grind =] theorem uncondEntropy_zero (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (ρ₀ : Matrix s s ℂ) : uncondEntropy V σ 0 ρ₀ = ρ₀.vonNeumannEntropy := by
  rw [uncondEntropy_def, uncondState_zero]

/-- Average conditional entropy $\overline{S}_{n|m} = \sum_w \mathsf{S}(\widehat{\rho}_{n|m}(w))\,
p(w)$. -/
def avgCondEntropy [Fintype Y] (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n m : ℕ) (ρ₀ : Matrix s s ℂ) : ℝ :=
  ∑ w : Fin m → Y, (predState V σ M n m w ρ₀).vonNeumannEntropy * trajProb V σ M w ρ₀
theorem avgCondEntropy_def [Fintype Y] (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n m : ℕ) (ρ₀ : Matrix s s ℂ) : avgCondEntropy V σ M n m ρ₀ =
      ∑ w : Fin m → Y, (predState V σ M n m w ρ₀).vonNeumannEntropy * trajProb V σ M w ρ₀ := by rfl

/-- With $m = 0$ measurements and initial density matrix $\rho_0$, $\overline{S}_{n|0} = S_n$. -/
theorem avgCondEntropy_zero_right [Fintype Y] (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n : ℕ) {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix) :
    avgCondEntropy V σ M n 0 ρ₀ = uncondEntropy V σ n ρ₀ := by
  simp [avgCondEntropy_def, Finset.univ_unique, predState_def, hρ₀.re_trace, uncondState_def,
    uncondEntropy_def]

/-- Pointwise agreement between infinite-record and finite-prefix conditional entropy weights. -/
@[grind =] theorem recordPredState_vonNeumannEntropy_mul_recordProb
    (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ) (n m : ℕ)
    (y : ℕ → Y) (ρ₀ : Matrix s s ℂ) :
    (recordPredState V σ M n m y ρ₀).vonNeumannEntropy * recordProb V σ M m y ρ₀ =
      (predState V σ M n m (prefixRecord m y) ρ₀).vonNeumannEntropy *
        trajProb V σ M (prefixRecord m y) ρ₀ := by
  rw [recordPredState_eq_predState, recordProb_eq_trajProb]

/-- Summing infinite-record conditional entropy weights along a section of `prefixRecord m`. -/
theorem avgCondEntropy_eq_sum_record [Fintype Y] (V : Matrix (s × a) (s × a) ℂ)
    (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ) (n m : ℕ) (ρ₀ : Matrix s s ℂ)
    {ext : (Fin m → Y) → (ℕ → Y)} (hext : ∀ w : Fin m → Y, prefixRecord m (ext w) = w) :
    avgCondEntropy V σ M n m ρ₀ = ∑ w : Fin m → Y,
      (recordPredState V σ M n m (ext w) ρ₀).vonNeumannEntropy * recordProb V σ M m (ext w) ρ₀ := by
  rw [avgCondEntropy_def]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [recordPredState_eq_predState, recordProb_eq_trajProb, hext w]

end Entropies

section HolevoInformation
variable {s a Y : Type*} [Fintype s] [DecidableEq s] [Fintype a]

private lemma relativeEntropy_predState_mul_trajProb_nonneg [DecidableEq a]
    {V : Matrix (s × a) (s × a) ℂ} (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {σ : Matrix a a ℂ}
    (hσ : σ.IsDensityMatrix) (M : Y → Matrix a a ℂ) (n : ℕ) {m : ℕ} (w : Fin m → Y)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix) :
    0 ≤ ((predState V σ M n m w ρ₀).relativeEntropy (uncondState V σ n ρ₀)).toReal *
      trajProb V σ M w ρ₀ := by
  rcases (trajProb_nonneg (V := V) hσ.posSemidef M w hρ₀.posSemidef).eq_or_lt with hp0 | hp_pos
  · simp [← hp0]
  · exact mul_nonneg (EReal.toReal_nonneg
      ((isDensityMatrix_predState hV hσ M n hρ₀.posSemidef hp_pos).relativeEntropy_nonneg
        (isDensityMatrix_uncondState hV hσ n hρ₀))) hp_pos.le

variable [Fintype Y]

/-- Holevo information $H_{n|m} = S_n - \overline{S}_{n|m}$ at step $n$ given $m$ measurements. -/
def holevoInfoPred (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (n m : ℕ) (ρ₀ : Matrix s s ℂ) : ℝ := uncondEntropy V σ n ρ₀ - avgCondEntropy V σ M n m ρ₀
theorem holevoInfoPred_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n m : ℕ) (ρ₀ : Matrix s s ℂ) :
    holevoInfoPred V σ M n m ρ₀ = uncondEntropy V σ n ρ₀ - avgCondEntropy V σ M n m ρ₀ := by rfl

/-- With $m = 0$ measurements and initial density matrix $\rho_0$, $H_{n|0} = 0$. -/
theorem holevoInfoPred_zero_right (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n : ℕ) {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix) :
    holevoInfoPred V σ M n 0 ρ₀ = 0 := by
  rw [holevoInfoPred_def, avgCondEntropy_zero_right V σ M n hρ₀, sub_self]

/-- Holevo information $H_n = H_{n|n}$ at step $n$ given the full $n$-step measurement record. -/
def holevoInfo (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ) (n : ℕ)
    (ρ₀ : Matrix s s ℂ) : ℝ := holevoInfoPred V σ M n n ρ₀
theorem holevoInfo_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (n : ℕ) (ρ₀ : Matrix s s ℂ) : holevoInfo V σ M n ρ₀ = holevoInfoPred V σ M n n ρ₀ := by rfl

/-- At step $n = 0$ for an initial density matrix $\rho_0$, $H_0 = 0$. -/
theorem holevoInfo_zero (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix) : holevoInfo V σ M 0 ρ₀ = 0 :=
  holevoInfoPred_zero_right V σ M 0 hρ₀

variable [DecidableEq a]

/-- Support containment without faithfulness: for $m \le n$,
$\ker \rho_n \le \ker \widehat{\rho}_{n|m}(w)$. -/
theorem ker_uncondState_le_ker_predState {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M) {n m : ℕ} (hm : m ≤ n)
    (w : Fin m → Y) {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) :
    LinearMap.ker (uncondState V σ n ρ₀).mulVecLin ≤
      LinearMap.ker (predState V σ M n m w ρ₀).mulVecLin := by
  rcases eq_or_ne (trajProb V σ M w ρ₀) 0 with hp0 | hp_ne
  · intro x _; simp [predState_eq_zero_of_trajProb_eq_zero n hp0]
  · intro x hx; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    have hcoe : trajProb V σ M w ρ₀ • predState V σ M n m w ρ₀ =
        ((trajProb V σ M w ρ₀ : ℂ)) • predState V σ M n m w ρ₀ := by ext; simp [Complex.real_smul]
    have hpsd : (trajProb V σ M w ρ₀ • predState V σ M n m w ρ₀).PosSemidef := hcoe ▸
      (posSemidef_predState hσ M n m w hρ₀).smul (by simpa using trajProb_nonneg hσ M w hρ₀)
    have hzero := Matrix.PosSemidef.mulVec_eq_zero_of_posSemidef_sub hpsd
      (posSemidef_sub_trajProb_smul_predState hσ hM hm w hρ₀) hx
    rw [Matrix.smul_mulVec] at hzero; exact (smul_eq_zero.mp hzero).resolve_left hp_ne

/-- For $m \le n$, $\mathsf{D}(\widehat{\rho}_{n|m}(w) \| \rho_n) \neq \top$. -/
theorem relativeEntropy_predState_uncondState_ne_top {V : Matrix (s × a) (s × a) ℂ}
    {σ : Matrix a a ℂ} (hσ : σ.PosSemidef) {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M)
    {n m : ℕ} (hm : m ≤ n) (w : Fin m → Y) {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) :
    (predState V σ M n m w ρ₀).relativeEntropy (uncondState V σ n ρ₀) ≠ ⊤ :=
  Matrix.relativeEntropy_eq_top_iff.not.mpr
    (not_not.mpr (ker_uncondState_le_ker_predState hσ hM hm w hρ₀))

private lemma relativeEntropy_predState_uncondState_eq_coe {V : Matrix (s × a) (s × a) ℂ}
    {σ : Matrix a a ℂ} (hσ : σ.PosSemidef) {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M)
    {n m : ℕ} (hm : m ≤ n) (w : Fin m → Y) {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) :
    (predState V σ M n m w ρ₀).relativeEntropy (uncondState V σ n ρ₀) =
      ((-(predState V σ M n m w ρ₀).vonNeumannEntropy - RCLike.re (predState V σ M n m w ρ₀ *
        cfc Real.log (uncondState V σ n ρ₀)).trace : ℝ) : EReal) :=
  (posSemidef_predState hσ M n m w hρ₀).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
    (ker_uncondState_le_ker_predState hσ hM hm w hρ₀)

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]

/-- **Umegaki relative-entropy representation of Holevo information (`ℝ`-valued)** for $m \le n$. -/
theorem holevoInfoPred_eq_sum_relativeEntropy {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M) {n m : ℕ} (hm : m ≤ n)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) :
    holevoInfoPred V σ M n m ρ₀ = ∑ w : Fin m → Y,
      ((predState V σ M n m w ρ₀).relativeEntropy (uncondState V σ n ρ₀)).toReal *
        trajProb V σ M w ρ₀ := by
  set L : Matrix s s ℂ := cfc Real.log (uncondState V σ n ρ₀)
  have hterm (w : Fin m → Y) :
      ((predState V σ M n m w ρ₀).relativeEntropy (uncondState V σ n ρ₀)).toReal *
        trajProb V σ M w ρ₀ = -((predState V σ M n m w ρ₀).vonNeumannEntropy *
          trajProb V σ M w ρ₀) - RCLike.re ((trajProb V σ M w ρ₀ •
            predState V σ M n m w ρ₀) * L).trace := by
    rw [relativeEntropy_predState_uncondState_eq_coe hσ hM hm w hρ₀, EReal.toReal_coe,
      smul_mul_assoc, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    dsimp only [L]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← avgCondEntropy_def, ← map_sum,
    ← Matrix.trace_sum, ← Finset.sum_mul, sum_trajProb_smul_predState hσ hM hm hρ₀]
  have hSn := (posSemidef_uncondState (V := V) hσ n
    hρ₀).isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  rw [holevoInfoPred_def, uncondEntropy_def, hSn]; dsimp only [L]; ring

/-- **Umegaki relative-entropy representation of Holevo information (`EReal`-valued)** for
$m \le n$. -/
theorem coe_holevoInfoPred_eq_sum_relativeEntropy {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M) {n m : ℕ} (hm : m ≤ n)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) :
    ((holevoInfoPred V σ M n m ρ₀ : ℝ) : EReal) = ∑ w : Fin m → Y,
      (predState V σ M n m w ρ₀).relativeEntropy (uncondState V σ n ρ₀) *
        ((trajProb V σ M w ρ₀ : ℝ) : EReal) := by
  rw [holevoInfoPred_eq_sum_relativeEntropy hσ hM hm hρ₀, ← coe_finset_sum_ereal]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [relativeEntropy_predState_uncondState_eq_coe hσ hM hm w hρ₀, EReal.toReal_coe, EReal.coe_mul]

/-- **Nonnegativity of Holevo information** via Klein's inequality: for $m \le n$, $0 \le H_{n|m}$.
-/
theorem holevoInfoPred_nonneg {V : Matrix (s × a) (s × a) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix)
    {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M) {n m : ℕ} (hm : m ≤ n)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix) : 0 ≤ holevoInfoPred V σ M n m ρ₀ := by
  rw [holevoInfoPred_eq_sum_relativeEntropy hσ.posSemidef hM hm hρ₀.posSemidef]
  exact Finset.sum_nonneg fun w _ ↦ relativeEntropy_predState_mul_trajProb_nonneg hV hσ M n w hρ₀

/-- **Vanishing characterization of Holevo information**: for $m \le n$, $H_{n|m} = 0$ iff
$\widehat{\rho}_{n|m}(w) = \rho_n$ for every trajectory $w$ of positive Born probability. -/
theorem holevoInfoPred_eq_zero_iff {V : Matrix (s × a) (s × a) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix)
    {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M) {n m : ℕ} (hm : m ≤ n)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix) :
    holevoInfoPred V σ M n m ρ₀ = 0 ↔ ∀ w : Fin m → Y, 0 < trajProb V σ M w ρ₀ →
      predState V σ M n m w ρ₀ = uncondState V σ n ρ₀ := by
  rw [holevoInfoPred_eq_sum_relativeEntropy hσ.posSemidef hM hm hρ₀.posSemidef,
    Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      relativeEntropy_predState_mul_trajProb_nonneg hV hσ M n w hρ₀]
  refine ⟨fun hall w hp_pos ↦ ?_, fun hall w _ ↦ ?_⟩
  · have h0 := (mul_eq_zero.mp (hall w (Finset.mem_univ w))).resolve_right hp_pos.ne'
    have hrel : (predState V σ M n m w ρ₀).relativeEntropy (uncondState V σ n ρ₀) = 0 := by
      rw [relativeEntropy_predState_uncondState_eq_coe hσ.posSemidef hM hm w hρ₀.posSemidef] at h0 ⊢
      rw [EReal.toReal_coe] at h0; exact EReal.coe_eq_zero.mpr h0
    exact ((isDensityMatrix_predState hV hσ M n hρ₀.posSemidef hp_pos).relativeEntropy_eq_zero_iff
      (isDensityMatrix_uncondState hV hσ n hρ₀)).mp hrel
  · rcases (trajProb_nonneg (V := V) hσ.posSemidef M w hρ₀.posSemidef).eq_or_lt with hp0 | hp_pos
    · simp [← hp0]
    · simp [hall w hp_pos]

/-- Equal-time relative-entropy representation of $H_n = H_{n|n}$ in terms of `filteredState`. -/
theorem holevoInfo_eq_sum_relativeEntropy {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M) (n : ℕ)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) : holevoInfo V σ M n ρ₀ = ∑ w : Fin n → Y,
      ((filteredState V σ M n w ρ₀).relativeEntropy (uncondState V σ n ρ₀)).toReal *
        trajProb V σ M w ρ₀ := by
  rw [holevoInfo_def, holevoInfoPred_eq_sum_relativeEntropy hσ hM le_rfl hρ₀]
  simp_rw [← filteredState_def]

/-- Equal-time nonnegativity $0 \le H_n$. -/
theorem holevoInfo_nonneg {V : Matrix (s × a) (s × a) ℂ} (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix) {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M)
    (n : ℕ) {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix) : 0 ≤ holevoInfo V σ M n ρ₀ :=
  holevoInfoPred_nonneg hV hσ hM le_rfl hρ₀

/-- Equal-time vanishing characterization: $H_n = 0$ iff $\widehat{\rho}_n(w) = \rho_n$ on all
positive-probability trajectories. -/
theorem holevoInfo_eq_zero_iff {V : Matrix (s × a) (s × a) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix)
    {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M) (n : ℕ) {ρ₀ : Matrix s s ℂ}
    (hρ₀ : ρ₀.IsDensityMatrix) : holevoInfo V σ M n ρ₀ = 0 ↔ ∀ w : Fin n → Y,
      0 < trajProb V σ M w ρ₀ → filteredState V σ M n w ρ₀ = uncondState V σ n ρ₀ := by
  rw [holevoInfo_def, holevoInfoPred_eq_zero_iff hV hσ hM le_rfl hρ₀]; simp_rw [← filteredState_def]

end HolevoInformation

section GainAndLoss
variable {s a Y : Type*} [Fintype s] [DecidableEq s] [Fintype a]

/-- **Quantum data-processing contraction along prediction steps** for $m \le n$. -/
theorem relativeEntropy_predState_succ_left_le [DecidableEq a] {V : Matrix (s × a) (s × a) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix)
    (M : Y → Matrix a a ℂ) {n m : ℕ} (hm : m ≤ n) (w : Fin m → Y) {ρ₀ : Matrix s s ℂ}
    (hρ₀ : ρ₀.PosSemidef) :
    (predState V σ M (n + 1) m w ρ₀).relativeEntropy (uncondState V σ (n + 1) ρ₀) ≤
      (predState V σ M n m w ρ₀).relativeEntropy (uncondState V σ n ρ₀) := by
  rw [predState_succ_left V σ M hm w ρ₀, uncondState_succ]
  exact (isCPTP_uncondStep hV hσ).relativeEntropy_le
    (posSemidef_predState hσ.posSemidef M n m w hρ₀) (posSemidef_uncondState hσ.posSemidef n hρ₀)

variable [Fintype Y]

/-- Incremental Holevo information $\Delta H_n = H_n - H_{n-1}$. -/
def holevoIncrement (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (n : ℕ) (ρ₀ : Matrix s s ℂ) : ℝ := holevoInfo V σ M n ρ₀ - holevoInfo V σ M (n - 1) ρ₀
theorem holevoIncrement_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n : ℕ) (ρ₀ : Matrix s s ℂ) :
    holevoIncrement V σ M n ρ₀ = holevoInfo V σ M n ρ₀ - holevoInfo V σ M (n - 1) ρ₀ := by rfl
@[simp, grind =] theorem holevoIncrement_zero (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (ρ₀ : Matrix s s ℂ) : holevoIncrement V σ M 0 ρ₀ = 0 := by
  simp [holevoIncrement_def]
@[simp, grind =] theorem holevoIncrement_succ (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n : ℕ) (ρ₀ : Matrix s s ℂ) :
    holevoIncrement V σ M (n + 1) ρ₀ = holevoInfo V σ M (n + 1) ρ₀ - holevoInfo V σ M n ρ₀ := by rfl

/-- Holevo information gain $G_n = H_{n|n} - H_{n|n-1}$ from the $n$-th measurement. -/
def holevoGain (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ) (n : ℕ)
    (ρ₀ : Matrix s s ℂ) : ℝ := holevoInfoPred V σ M n n ρ₀ - holevoInfoPred V σ M n (n - 1) ρ₀
theorem holevoGain_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (n : ℕ) (ρ₀ : Matrix s s ℂ) :
    holevoGain V σ M n ρ₀ = holevoInfoPred V σ M n n ρ₀ - holevoInfoPred V σ M n (n - 1) ρ₀ := by
  rfl
@[simp, grind =] theorem holevoGain_zero (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (ρ₀ : Matrix s s ℂ) : holevoGain V σ M 0 ρ₀ = 0 := by
  simp [holevoGain_def]
@[simp, grind =] theorem holevoGain_succ (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n : ℕ) (ρ₀ : Matrix s s ℂ) : holevoGain V σ M (n + 1) ρ₀ =
      holevoInfoPred V σ M (n + 1) (n + 1) ρ₀ - holevoInfoPred V σ M (n + 1) n ρ₀ := by rfl

/-- Holevo information loss $L_n = H_{n-1|n-1} - H_{n|n-1}$ under the $n$-th unconditional step. -/
def holevoLoss (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ) (n : ℕ)
    (ρ₀ : Matrix s s ℂ) : ℝ :=
  holevoInfoPred V σ M (n - 1) (n - 1) ρ₀ - holevoInfoPred V σ M n (n - 1) ρ₀
theorem holevoLoss_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (n : ℕ) (ρ₀ : Matrix s s ℂ) : holevoLoss V σ M n ρ₀ =
      holevoInfoPred V σ M (n - 1) (n - 1) ρ₀ - holevoInfoPred V σ M n (n - 1) ρ₀ := by rfl
@[simp, grind =] theorem holevoLoss_zero (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (ρ₀ : Matrix s s ℂ) : holevoLoss V σ M 0 ρ₀ = 0 := by
  simp [holevoLoss_def]
@[simp, grind =] theorem holevoLoss_succ (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n : ℕ) (ρ₀ : Matrix s s ℂ) : holevoLoss V σ M (n + 1) ρ₀ =
      holevoInfoPred V σ M n n ρ₀ - holevoInfoPred V σ M (n + 1) n ρ₀ := by rfl

/-- **Landi–Paternostro–Belenchia decomposition**: $\Delta H_n = G_n - L_n$. -/
theorem holevoIncrement_eq_gain_sub_loss (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n : ℕ) (ρ₀ : Matrix s s ℂ) :
    holevoIncrement V σ M n ρ₀ = holevoGain V σ M n ρ₀ - holevoLoss V σ M n ρ₀ := by
  simp only [holevoIncrement_def, holevoInfo_def, holevoGain_def, holevoLoss_def]; ring

/-- Average conditional entropy identity $G_n = \overline{S}_{n|n-1} - \overline{S}_{n|n}$. -/
theorem holevoGain_eq_avgCondEntropy_sub (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n : ℕ) (ρ₀ : Matrix s s ℂ) :
    holevoGain V σ M n ρ₀ = avgCondEntropy V σ M n (n - 1) ρ₀ - avgCondEntropy V σ M n n ρ₀ := by
  simp only [holevoGain_def, holevoInfoPred_def]; ring

variable [DecidableEq a]

/-- **Nonnegativity of Holevo information gain**: $0 \le G_n$, via concavity of von Neumann
entropy along the conditional Born update. -/
theorem holevoGain_nonneg {V : Matrix (s × a) (s × a) ℂ} (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix) {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M)
    (n : ℕ) {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) : 0 ≤ holevoGain V σ M n ρ₀ := by
  cases n with
  | zero => simp
  | succ k =>
    rw [holevoGain_eq_avgCondEntropy_sub, Nat.add_sub_cancel, sub_nonneg, avgCondEntropy_def,
      avgCondEntropy_def, ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Y)),
      Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rcases (trajProb_nonneg (V := V) hσ.posSemidef M w hρ₀).eq_or_lt with hpw0 | hpw_pos
    · have hsum0 : ∑ y : Y, trajProb V σ M (Fin.snoc w y) ρ₀ = 0 := by
        rw [sum_last_trajProb hV hσ hM w ρ₀, ← hpw0]
      have hy0 (y : Y) : trajProb V σ M (Fin.snoc w y) ρ₀ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦
          trajProb_nonneg (V := V) hσ.posSemidef M (Fin.snoc w y') hρ₀).mp hsum0 y
          (Finset.mem_univ y)
      simp [← hpw0, hy0]
    · let q : Y → ℝ := fun y ↦ trajProb V σ M (Fin.snoc w y) ρ₀ / trajProb V σ M w ρ₀
      have hq_nn (y : Y) : 0 ≤ q y :=
        div_nonneg (trajProb_nonneg (V := V) hσ.posSemidef M (Fin.snoc w y) hρ₀) hpw_pos.le
      have hq_sum : ∑ y : Y, q y = 1 := by
        simp only [q, ← Finset.sum_div, sum_last_trajProb hV hσ hM w ρ₀, div_self hpw_pos.ne']
      have hmix : ∑ y : Y, q y • predState V σ M (k + 1) (k + 1) (Fin.snoc w y) ρ₀ =
          predState V σ M (k + 1) k w ρ₀ := by
        have hterm (y : Y) : q y • predState V σ M (k + 1) (k + 1) (Fin.snoc w y) ρ₀ =
            (trajProb V σ M w ρ₀)⁻¹ • trajMap V σ M (k + 1) (Fin.snoc w y) ρ₀ := by
          dsimp only [q]; rw [div_eq_inv_mul, ← smul_smul,
            trajProb_smul_predState hσ.posSemidef M (k + 1) (k + 1) (Fin.snoc w y) hρ₀,
            Nat.sub_self, Function.iterate_zero_apply]
        simp_rw [hterm]; rw [← Finset.smul_sum, sum_last_trajMap V σ hM k w ρ₀, predState_def,
          show k + 1 - k = 1 by omega, Function.iterate_one]
      have hconc := Matrix.sum_mul_vonNeumannEntropy_le (n := s) (𝕜 := ℂ) Finset.univ (p := q)
        (ρ := fun y ↦ predState V σ M (k + 1) (k + 1) (Fin.snoc w y) ρ₀) (fun y _ ↦ hq_nn y) hq_sum
        (fun y _ ↦ posSemidef_predState (V := V) hσ.posSemidef M (k + 1) (k + 1) (Fin.snoc w y) hρ₀)
      rw [hmix] at hconc
      have hmul := mul_le_mul_of_nonneg_right hconc hpw_pos.le; rw [Finset.sum_mul] at hmul
      exact (Finset.sum_congr rfl fun y _ ↦ by dsimp only [q]; field_simp [hpw_pos.ne']).trans_le
        hmul

/-- Relative-entropy difference formula for Holevo information loss $L_n$. -/
theorem holevoLoss_eq_sum_relativeEntropy_sub {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M) (n : ℕ)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) : holevoLoss V σ M n ρ₀ = ∑ w : Fin (n - 1) → Y,
      (((predState V σ M (n - 1) (n - 1) w ρ₀).relativeEntropy
          (uncondState V σ (n - 1) ρ₀)).toReal -
        ((predState V σ M n (n - 1) w ρ₀).relativeEntropy
          (uncondState V σ n ρ₀)).toReal) * trajProb V σ M w ρ₀ := by
  rw [holevoLoss_def, holevoInfoPred_eq_sum_relativeEntropy hσ hM le_rfl hρ₀,
    holevoInfoPred_eq_sum_relativeEntropy hσ hM (Nat.sub_le n 1) hρ₀, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ (sub_mul _ _ _).symm

/-- **Nonnegativity of Holevo information loss** (sharp repair of `main.tex`, l. 479): $0 \le L_n$,
proved via quantum data processing under $\mathcal{V}_s$. -/
theorem holevoLoss_nonneg {V : Matrix (s × a) (s × a) ℂ} (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix) {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M)
    (n : ℕ) {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) : 0 ≤ holevoLoss V σ M n ρ₀ := by
  cases n with
  | zero => simp
  | succ k =>
    rw [holevoLoss_eq_sum_relativeEntropy_sub hσ.posSemidef hM (k + 1) hρ₀, Nat.add_sub_cancel]
    refine Finset.sum_nonneg fun w _ ↦ mul_nonneg (sub_nonneg.mpr ?_)
      (trajProb_nonneg (V := V) hσ.posSemidef M w hρ₀)
    have hdp := relativeEntropy_predState_succ_left_le hV hσ M le_rfl w hρ₀
    rw [relativeEntropy_predState_uncondState_eq_coe hσ.posSemidef hM (Nat.le_succ k) w hρ₀,
      relativeEntropy_predState_uncondState_eq_coe hσ.posSemidef hM le_rfl w hρ₀] at hdp ⊢
    simpa only [EReal.toReal_coe] using EReal.coe_le_coe_iff.mp hdp

end GainAndLoss

section HolevoLossWitnesses

private def permUnitary (e : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of fun p q ↦ if q = e.symm p then 1 else 0
private lemma permUnitary_mem_unitaryGroup (e : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2)) :
    permUnitary e ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']; ext p q
  simp only [Matrix.mul_apply, permUnitary, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_single (e p)]; · by_cases hpq : p = q <;> simp [hpq, eq_comm]
  · intro r hr
    simp [show p ≠ e.symm r from fun h ↦ hr ((e.apply_symm_apply r).symm.trans (congrArg e h.symm))]

private def projMeas (y : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single y y 1
private lemma isMeasurementFamily_projMeas : IsMeasurementFamily projMeas := by
  rw [isMeasurementFamily_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [projMeas, Fin.sum_univ_two]

private lemma condStepMap_permUnitary_projMeas_apply (e : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2))
    (σ ρ : Matrix (Fin 2) (Fin 2) ℂ) (y i j : Fin 2) :
    condStepMap (permUnitary e) σ projMeas y ρ i j =
      ρ (e.symm (i, y)).1 (e.symm (j, y)).1 * σ (e.symm (i, y)).2 (e.symm (j, y)).2 := by
  set Z := permUnitary e * (ρ ⊗ₖ σ) * (permUnitary e)ᴴ
  have hassoc : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ projMeas y) * permUnitary e * (ρ ⊗ₖ σ) *
      (permUnitary e)ᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ projMeas y)ᴴ =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ projMeas y) * Z *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ projMeas y)ᴴ := by simp only [Z, Matrix.mul_assoc]
  have hZ : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ projMeas y) * Z *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ projMeas y)ᴴ).partialTraceRight i j = Z (i, y) (j, y) := by
    fin_cases y <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, projMeas]
  rw [condStepMap_apply, hassoc, hZ]; dsimp only [Z]
  have hL (r : Fin 2 × Fin 2) : (permUnitary e * (ρ ⊗ₖ σ)) (i, y) r =
      (ρ ⊗ₖ σ) (e.symm (i, y)) r := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (e.symm (i, y))]; · simp [permUnitary]
    · intro u hu; simp [permUnitary, hu]
  rw [Matrix.mul_apply, Fintype.sum_eq_single (e.symm (j, y)), hL]; · simp [permUnitary]
  · intro u hu; simp [permUnitary, hu]

private lemma trace_condStepMap_permUnitary_projMeas (e : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2))
    (σ ρ : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin 2) :
    (condStepMap (permUnitary e) σ projMeas y ρ).trace =
      ρ (e.symm (0, y)).1 (e.symm (0, y)).1 * σ (e.symm (0, y)).2 (e.symm (0, y)).2 +
        ρ (e.symm (1, y)).1 (e.symm (1, y)).1 * σ (e.symm (1, y)).2 (e.symm (1, y)).2 := by
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
    condStepMap_permUnitary_projMeas_apply, condStepMap_permUnitary_projMeas_apply]

private def qubitDiag (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i ↦ if i = 0 then (p : ℂ) else ((1 - p : ℝ) : ℂ)
private lemma posDef_qubitDiag {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : (qubitDiag p).PosDef := by
  rw [qubitDiag, Matrix.posDef_diagonal_iff]; intro i; fin_cases i
  · exact (RCLike.ofReal_pos (K := ℂ)).mpr hp0
  · simpa using (RCLike.ofReal_pos (K := ℂ)).mpr (sub_pos.mpr hp1)
private lemma isDensityMatrix_qubitDiag {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (qubitDiag p).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨(posDef_qubitDiag hp0 hp1).posSemidef, by
    simp only [qubitDiag, Matrix.trace_diagonal, Fin.sum_univ_two]; push_cast; ring⟩
private lemma half_smul_one_eq_qubitDiag :
    (2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) = qubitDiag (1 / 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qubitDiag]; norm_num

private lemma predState_one_offDiag_eq_zero {e : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2)}
    (he : ∀ y : Fin 2, (e.symm (0, y)).1 ≠ (e.symm (1, y)).1) (σ : Matrix (Fin 2) (Fin 2) ℂ)
    (p : ℝ) (w : Fin 1 → Fin 2) : predState (permUnitary e) σ projMeas 1 1 w (qubitDiag p) 0 1 = 0 ∧
      predState (permUnitary e) σ projMeas 1 1 w (qubitDiag p) 1 0 = 0 := by
  have hcs (y : Fin 2) : condStepMap (permUnitary e) σ projMeas y (qubitDiag p) 0 1 = 0 ∧
      condStepMap (permUnitary e) σ projMeas y (qubitDiag p) 1 0 = 0 := by
    rw [condStepMap_permUnitary_projMeas_apply, condStepMap_permUnitary_projMeas_apply]
    simp [qubitDiag, he y, (he y).symm]
  rw [← filteredState_def, filteredState_eq_inv_smul_trajMap, trajMap_succ_apply, trajMap_zero,
    LinearMap.id_apply, Matrix.smul_apply, Matrix.smul_apply, (hcs (w (Fin.last 0))).1,
    (hcs (w (Fin.last 0))).2, smul_zero]; exact ⟨rfl, rfl⟩

private lemma holevoInfo_one_pos_of_condStepMap_ne {s a Y : Type*} [Fintype s] [DecidableEq s]
    [Fintype a] [DecidableEq a] [Fintype Y] {V : Matrix (s × a) (s × a) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix)
    {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M) {ρ₀ : Matrix s s ℂ}
    (hρ₀ : ρ₀.IsDensityMatrix) (y : Y) (hp : 0 < RCLike.re (condStepMap V σ M y ρ₀).trace)
    (hne : condStepMap V σ M y ρ₀ ≠
      RCLike.re (condStepMap V σ M y ρ₀).trace • uncondState V σ 1 ρ₀) :
    0 < holevoInfo V σ M 1 ρ₀ := by
  refine lt_of_le_of_ne (holevoInfo_nonneg hV hσ hM 1 hρ₀) (Ne.symm fun hz ↦ hne ?_)
  let w₀ : Fin 1 → Y := fun _ ↦ y
  have hmap : trajMap V σ M 1 w₀ ρ₀ = condStepMap V σ M y ρ₀ := by
    rw [trajMap_succ_apply, trajMap_zero, LinearMap.id_apply]
  have hp₀ : trajProb V σ M w₀ ρ₀ = RCLike.re (condStepMap V σ M y ρ₀).trace := by
    rw [trajProb_def, hmap]
  have heq := (holevoInfo_eq_zero_iff hV hσ hM 1 hρ₀).mp hz w₀ (hp₀ ▸ hp)
  have hsmul := trajProb_smul_predState (V := V) hσ.posSemidef M 1 1 w₀ hρ₀.posSemidef
  rw [Nat.sub_self, Function.iterate_zero_apply, hmap, hp₀, ← filteredState_def, heq] at hsmul
  exact hsmul.symm

private def cnotEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) :=
  ⟨fun p ↦ (p.1, p.1 + p.2), fun p ↦ (p.1, p.1 + p.2),
    fun ⟨i, b⟩ ↦ by fin_cases i <;> fin_cases b <;> rfl,
    fun ⟨i, b⟩ ↦ by fin_cases i <;> fin_cases b <;> rfl⟩
private def bellEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) :=
  ⟨fun p ↦ (p.2, p.1 + p.2), fun p ↦ (p.2 + p.1, p.1),
    fun ⟨i, b⟩ ↦ by fin_cases i <;> fin_cases b <;> rfl,
    fun ⟨i, b⟩ ↦ by fin_cases i <;> fin_cases b <;> rfl⟩

/-- **Counterexample to strict positivity of $L_n$ (`main.tex`, l. 479)**: on two qubits with
entangling $\mathrm{CNOT}$ unitary $V \neq I$, positive-definite states $\rho_0, \sigma$, and
projective ancilla measurements, $0 < H_1$ yet $L_2 = 0$. -/
theorem exists_holevoLoss_eq_zero_of_pos_holevoInfo :
    ∃ (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (σ : Matrix (Fin 2) (Fin 2) ℂ)
      (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ),
      V ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧ V ≠ 1 ∧ σ.IsDensityMatrix ∧ σ.PosDef ∧
        IsMeasurementFamily M ∧ ρ₀.IsDensityMatrix ∧ ρ₀.PosDef ∧
        0 < holevoInfo V σ M 1 ρ₀ ∧ holevoLoss V σ M 2 ρ₀ = 0 := by
  let V := permUnitary cnotEquiv; let σ := qubitDiag (3 / 4); let ρ₀ := qubitDiag (2 / 3)
  have hV := permUnitary_mem_unitaryGroup cnotEquiv
  have hV_ne : V ≠ 1 := fun h ↦ by
    have h11 := congrArg (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦ A (1, 0) (1, 1)) h
    simp [V, permUnitary, cnotEquiv] at h11
  have hσ_pd : σ.PosDef := posDef_qubitDiag (by norm_num) (by norm_num)
  have hσ_dm : σ.IsDensityMatrix := isDensityMatrix_qubitDiag (by norm_num) (by norm_num)
  have hρ₀_pd : ρ₀.PosDef := posDef_qubitDiag (by norm_num) (by norm_num)
  have hρ₀_dm : ρ₀.IsDensityMatrix := isDensityMatrix_qubitDiag (by norm_num) (by norm_num)
  have hdiag_fix (D : Matrix (Fin 2) (Fin 2) ℂ) (h01 : D 0 1 = 0) (h10 : D 1 0 = 0) :
      uncondStep V σ D = D := by
    rw [← sum_condStepMap_eq_uncondStep V σ isMeasurementFamily_projMeas D]; ext i j
    simp only [Matrix.sum_apply, Fin.sum_univ_two, V, condStepMap_permUnitary_projMeas_apply]
    fin_cases i <;> fin_cases j <;> simp [cnotEquiv, σ, qubitDiag, h01, h10] <;> ring
  have huncond1 : uncondState V σ 1 ρ₀ = ρ₀ := by
    rw [uncondState_succ, uncondState_zero]; exact hdiag_fix ρ₀ rfl rfl
  have huncond2 : uncondState V σ 2 ρ₀ = ρ₀ := by
    rw [uncondState_succ, huncond1]; exact hdiag_fix ρ₀ rfl rfl
  have hH1_pos : 0 < holevoInfo V σ projMeas 1 ρ₀ := by
    refine holevoInfo_one_pos_of_condStepMap_ne hV hσ_dm isMeasurementFamily_projMeas hρ₀_dm 0 ?_ ?_
    · rw [trace_condStepMap_permUnitary_projMeas]; simp [cnotEquiv, ρ₀, σ, qubitDiag]; norm_num
    · intro h; have h00 := congrFun (congrFun h 0) 0; rw [huncond1] at h00
      simp only [Matrix.smul_apply, condStepMap_permUnitary_projMeas_apply,
        trace_condStepMap_permUnitary_projMeas] at h00
      simp [cnotEquiv, ρ₀, σ, qubitDiag, Complex.real_smul] at h00; norm_num at h00
  have hpred2 (w : Fin 1 → Fin 2) :
      predState V σ projMeas 2 1 w ρ₀ = predState V σ projMeas 1 1 w ρ₀ := by
    obtain ⟨h01, h10⟩ := predState_one_offDiag_eq_zero (e := cnotEquiv)
      (fun y ↦ by fin_cases y <;> decide) σ (2 / 3) w
    rw [predState_succ_left V σ projMeas le_rfl w ρ₀]; exact hdiag_fix _ h01 h10
  have hL2 : holevoLoss V σ projMeas 2 ρ₀ = 0 := by
    rw [holevoLoss_succ, holevoInfoPred_def, holevoInfoPred_def, uncondEntropy_def,
      uncondEntropy_def, huncond1, huncond2, avgCondEntropy_def, avgCondEntropy_def]
    simp_rw [hpred2]; ring
  exact ⟨V, σ, projMeas, ρ₀, hV, hV_ne, hσ_dm, hσ_pd, isMeasurementFamily_projMeas, hρ₀_dm,
    hρ₀_pd, hH1_pos, hL2⟩

/-- **Strict-positivity witness for $L_n$**: on two qubits with Bell-basis entangling coupling,
faithful $\rho_0 = \mathrm{diag}(3/4, 1/4)$, $\sigma = |+\rangle\langle +|$, and projective ancilla
measurements, $0 < L_2$. -/
theorem exists_holevoLoss_pos :
    ∃ (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (σ : Matrix (Fin 2) (Fin 2) ℂ)
      (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ),
      V ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧ σ.IsDensityMatrix ∧ IsMeasurementFamily M ∧
        ρ₀.IsDensityMatrix ∧ ρ₀.PosDef ∧ 0 < holevoLoss V σ M 2 ρ₀ := by
  let V := permUnitary bellEquiv
  let σ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℂ)
  let ρ₀ := qubitDiag (3 / 4)
  have hV := permUnitary_mem_unitaryGroup bellEquiv
  have hσ_dm : σ.IsDensityMatrix := by
    have h1 : (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)).PosSemidef := TauCeti.posSemidef_const_one
    have hsmul : σ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) • Matrix.of fun _ _ ↦ (1 : ℂ) := by
      ext; simp [σ, Complex.real_smul]
    refine Matrix.isDensityMatrix_iff.mpr
      ⟨hsmul ▸ h1.smul ((RCLike.ofReal_nonneg (K := ℂ)).mpr (inv_nonneg.mpr zero_le_two)), ?_⟩
    simp [σ, Matrix.trace, Complex.real_smul]
  have hρ₀_pd : ρ₀.PosDef := posDef_qubitDiag (by norm_num) (by norm_num)
  have hρ₀_dm : ρ₀.IsDensityMatrix := isDensityMatrix_qubitDiag (by norm_num) (by norm_num)
  have hdepol (D : Matrix (Fin 2) (Fin 2) ℂ) (h01 : D 0 1 = 0) (h10 : D 1 0 = 0) :
      uncondStep V σ D = (2 : ℂ)⁻¹ • D.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← sum_condStepMap_eq_uncondStep V σ isMeasurementFamily_projMeas D]; ext i j
    simp only [Matrix.sum_apply, Fin.sum_univ_two, V, condStepMap_permUnitary_projMeas_apply,
      Matrix.trace, Matrix.diag_apply]
    fin_cases i <;> fin_cases j <;> simp [bellEquiv, σ, h01, h10, Complex.real_smul] <;> ring
  have huncond1 : uncondState V σ 1 ρ₀ = qubitDiag (1 / 2) := by
    rw [uncondState_succ, uncondState_zero, hdepol ρ₀ rfl rfl, hρ₀_dm.trace, one_smul,
      half_smul_one_eq_qubitDiag]
  have huncond2 : uncondState V σ 2 ρ₀ = qubitDiag (1 / 2) := by
    rw [uncondState_succ, huncond1, hdepol _ rfl rfl,
      (isDensityMatrix_qubitDiag (p := 1 / 2) (by norm_num) (by norm_num)).trace, one_smul,
      half_smul_one_eq_qubitDiag]
  have hH1_pos : 0 < holevoInfo V σ projMeas 1 ρ₀ := by
    refine holevoInfo_one_pos_of_condStepMap_ne hV hσ_dm isMeasurementFamily_projMeas hρ₀_dm 0 ?_ ?_
    · rw [trace_condStepMap_permUnitary_projMeas]
      simp [bellEquiv, ρ₀, σ, qubitDiag, Complex.real_smul]; norm_num
    · intro h; have h00 := congrFun (congrFun h 0) 0; rw [huncond1] at h00
      simp only [Matrix.smul_apply, condStepMap_permUnitary_projMeas_apply,
        trace_condStepMap_permUnitary_projMeas] at h00
      simp [bellEquiv, ρ₀, σ, qubitDiag, Complex.real_smul] at h00; norm_num at h00
  have hH21_zero : holevoInfoPred V σ projMeas 2 1 ρ₀ = 0 := by
    refine (holevoInfoPred_eq_zero_iff hV hσ_dm isMeasurementFamily_projMeas (by decide)
      hρ₀_dm).mpr fun w hp ↦ ?_
    obtain ⟨h01, h10⟩ := predState_one_offDiag_eq_zero (e := bellEquiv)
      (fun y ↦ by fin_cases y <;> decide) σ (3 / 4) w
    rw [predState_succ_left V σ projMeas le_rfl w ρ₀, huncond2, hdepol _ h01 h10,
      (isDensityMatrix_predState hV hσ_dm projMeas 1 hρ₀_dm.posSemidef hp).trace, one_smul,
      half_smul_one_eq_qubitDiag]
  have hL2 : holevoLoss V σ projMeas 2 ρ₀ = holevoInfo V σ projMeas 1 ρ₀ := by
    rw [holevoLoss_succ, ← holevoInfo_def, hH21_zero, sub_zero]
  exact ⟨V, σ, projMeas, ρ₀, hV, hσ_dm, isMeasurementFamily_projMeas, hρ₀_dm, hρ₀_pd,
    hL2.symm ▸ hH1_pos⟩

end HolevoLossWitnesses

section EntropyInequalities
variable {s a : Type*} [Fintype s] [Fintype a]

/-- Outgoing ancilla marginal map $\mathcal{F}(\rho, \sigma) =
\mathrm{tr}_s(V(\rho \otimes \sigma)V^\ast)$. -/
def ancillaMarginalMap (V : Matrix (s × a) (s × a) ℂ) (ρ : Matrix s s ℂ) (σ : Matrix a a ℂ) :
    Matrix a a ℂ := (V * (ρ ⊗ₖ σ) * Vᴴ).partialTraceLeft
theorem ancillaMarginalMap_def (V : Matrix (s × a) (s × a) ℂ) (ρ : Matrix s s ℂ)
    (σ : Matrix a a ℂ) : ancillaMarginalMap V ρ σ = (V * (ρ ⊗ₖ σ) * Vᴴ).partialTraceLeft := by rfl

/-- Step-$n$ outgoing ancilla state $\mathcal{F}_n(\sigma) =
\mathrm{tr}_s(V(\rho_{n-1} \otimes \sigma)V^\ast)$. -/
def ancillaMarginalStep (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (n : ℕ)
    (ρ₀ : Matrix s s ℂ) : Matrix a a ℂ := ancillaMarginalMap V (uncondState V σ (n - 1) ρ₀) σ
theorem ancillaMarginalStep_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (n : ℕ)
    (ρ₀ : Matrix s s ℂ) :
    ancillaMarginalStep V σ n ρ₀ = ancillaMarginalMap V (uncondState V σ (n - 1) ρ₀) σ := by rfl
@[simp, grind =] theorem ancillaMarginalStep_succ (V : Matrix (s × a) (s × a) ℂ)
    (σ : Matrix a a ℂ) (n : ℕ) (ρ₀ : Matrix s s ℂ) :
    ancillaMarginalStep V σ (n + 1) ρ₀ = ancillaMarginalMap V (uncondState V σ n ρ₀) σ := by rfl

variable [DecidableEq s]

/-- Unconditional system entropy increment $\Delta S_n = S_n - S_{n-1}$. -/
def uncondEntropyIncrement (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (n : ℕ)
    (ρ₀ : Matrix s s ℂ) : ℝ := uncondEntropy V σ n ρ₀ - uncondEntropy V σ (n - 1) ρ₀
theorem uncondEntropyIncrement_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (n : ℕ)
    (ρ₀ : Matrix s s ℂ) :
    uncondEntropyIncrement V σ n ρ₀ = uncondEntropy V σ n ρ₀ - uncondEntropy V σ (n - 1) ρ₀ := by
  rfl
@[simp, grind =] theorem uncondEntropyIncrement_zero (V : Matrix (s × a) (s × a) ℂ)
    (σ : Matrix a a ℂ) (ρ₀ : Matrix s s ℂ) : uncondEntropyIncrement V σ 0 ρ₀ = 0 := by
  simp [uncondEntropyIncrement_def]
@[simp, grind =] theorem uncondEntropyIncrement_succ (V : Matrix (s × a) (s × a) ℂ)
    (σ : Matrix a a ℂ) (n : ℕ) (ρ₀ : Matrix s s ℂ) : uncondEntropyIncrement V σ (n + 1) ρ₀ =
      uncondEntropy V σ (n + 1) ρ₀ - uncondEntropy V σ n ρ₀ := by rfl

variable [DecidableEq a]

private lemma isDensityMatrix_conj_kronecker {V : Matrix (s × a) (s × a) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.IsDensityMatrix)
    {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix) : (V * (ρ ⊗ₖ σ) * Vᴴ).IsDensityMatrix := by
  have hprod : (ρ ⊗ₖ σ).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨hρ.posSemidef.kronecker hσ.posSemidef,
      by rw [Matrix.trace_kronecker, hρ.trace, hσ.trace, one_mul]⟩
  exact hprod.conj_of_conjTranspose_mul_self (Matrix.mem_unitaryGroup_iff'.mp hV)

/-- For unitary $V$ and density matrices $\rho_0, \sigma$, `ancillaMarginalStep V σ n ρ₀` is a
density matrix. -/
theorem isDensityMatrix_ancillaMarginalStep {V : Matrix (s × a) (s × a) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix) (n : ℕ)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix) :
    (ancillaMarginalStep V σ n ρ₀).IsDensityMatrix := by
  have hjoint := isDensityMatrix_conj_kronecker hV (isDensityMatrix_uncondState hV hσ (n - 1) hρ₀)
    hσ
  rw [ancillaMarginalStep_def, ancillaMarginalMap_def]
  exact Matrix.isDensityMatrix_iff.mpr ⟨hjoint.posSemidef.partialTraceLeft,
    (Matrix.trace_partialTraceLeft _).trans hjoint.trace⟩

/-- **Bipartite mutual-information identity across interaction step $n + 1$**:
$\mathsf{S}(\mathcal{V}_s\rho_n) + \mathsf{S}(\mathcal{F}_{n+1}\sigma)
- \mathsf{S}(V(\rho_n \otimes \sigma)V^\ast) = S_{n+1} + \mathsf{S}(\mathcal{F}_{n+1}\sigma)
- S_n - \mathsf{S}(\sigma)$. -/
theorem quantumMutualInfo_step_conj {V : Matrix (s × a) (s × a) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix) (n : ℕ)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix) :
    (V * (uncondState V σ n ρ₀ ⊗ₖ σ) * Vᴴ).partialTraceRight.vonNeumannEntropy +
      (V * (uncondState V σ n ρ₀ ⊗ₖ σ) * Vᴴ).partialTraceLeft.vonNeumannEntropy -
      (V * (uncondState V σ n ρ₀ ⊗ₖ σ) * Vᴴ).vonNeumannEntropy =
      uncondEntropy V σ (n + 1) ρ₀ +
        (ancillaMarginalMap V (uncondState V σ n ρ₀) σ).vonNeumannEntropy -
        uncondEntropy V σ n ρ₀ - σ.vonNeumannEntropy := by
  have huncond := isDensityMatrix_uncondState hV hσ n hρ₀
  rw [Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self (Matrix.mem_unitaryGroup_iff'.mp hV),
    huncond.vonNeumannEntropy_kronecker hσ, ← uncondStep_apply, ← ancillaMarginalMap_def,
    ← uncondState_succ, ← uncondEntropy_def, ← uncondEntropy_def]; ring

/-- **First unconditional entropy production inequality**: for $1 \le n$,
$0 \le \Delta S_n + \mathsf{S}(\mathcal{F}_n\sigma) - \mathsf{S}(\sigma)$. -/
theorem uncondEntropyIncrement_add_ancilla_entropy_nonneg {V : Matrix (s × a) (s × a) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix)
    {n : ℕ} (hn : 1 ≤ n) {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix) :
    0 ≤ uncondEntropyIncrement V σ n ρ₀ +
      (ancillaMarginalStep V σ n ρ₀).vonNeumannEntropy - σ.vonNeumannEntropy := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hjoint := isDensityMatrix_conj_kronecker hV (isDensityMatrix_uncondState hV hσ k hρ₀) hσ
  have hsub := hjoint.posSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft
    hjoint.trace
  have hmi : 0 ≤ (V * (uncondState V σ k ρ₀ ⊗ₖ σ) * Vᴴ).partialTraceRight.vonNeumannEntropy +
      (V * (uncondState V σ k ρ₀ ⊗ₖ σ) * Vᴴ).partialTraceLeft.vonNeumannEntropy -
      (V * (uncondState V σ k ρ₀ ⊗ₖ σ) * Vᴴ).vonNeumannEntropy := sub_nonneg.mpr hsub
  rw [quantumMutualInfo_step_conj hV hσ k hρ₀] at hmi
  rw [uncondEntropyIncrement_succ, ancillaMarginalStep_succ]; linarith

/-- **Second unconditional entropy production inequality (support-guarded)**: for $1 \le n$ and
$\ker \sigma \le \ker \mathcal{F}_n(\sigma)$,
$0 \le \Delta S_n + \mathrm{Re}\,\mathrm{tr}((\sigma - \mathcal{F}_n\sigma)\ln \sigma)$. -/
theorem uncondEntropyIncrement_add_re_trace_sub_mul_log_nonneg {V : Matrix (s × a) (s × a) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix)
    {n : ℕ} (hn : 1 ≤ n) {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    (hsupp : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (ancillaMarginalStep V σ n ρ₀).mulVecLin) :
    0 ≤ uncondEntropyIncrement V σ n ρ₀ +
      RCLike.re ((σ - ancillaMarginalStep V σ n ρ₀) * cfc Real.log σ).trace := by
  have h1 := uncondEntropyIncrement_add_ancilla_entropy_nonneg hV hσ hn hρ₀
  have hF := isDensityMatrix_ancillaMarginalStep hV hσ n hρ₀
  have hrel := hF.relativeEntropy_nonneg hσ
  rw [hF.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hsupp] at hrel
  have hkl := EReal.coe_nonneg.mp hrel
  have hσS := hσ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  rw [sub_mul, Matrix.trace_sub, map_sub]; linarith

/-- **Second unconditional entropy production inequality for faithful ancilla states**
($\sigma = e^{-\Phi} > 0$): for $1 \le n$ and positive-definite density matrix $\sigma$,
$0 \le \Delta S_n + \mathrm{Re}\,\mathrm{tr}((\sigma - \mathcal{F}_n\sigma)\ln \sigma)$. -/
theorem uncondEntropyIncrement_add_re_trace_sub_mul_log_nonneg_of_posDef
    {V : Matrix (s × a) (s × a) ℂ} (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix) (hσ_pd : σ.PosDef) {n : ℕ} (hn : 1 ≤ n)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix) :
    0 ≤ uncondEntropyIncrement V σ n ρ₀ +
      RCLike.re ((σ - ancillaMarginalStep V σ n ρ₀) * cfc Real.log σ).trace := by
  refine uncondEntropyIncrement_add_re_trace_sub_mul_log_nonneg hV hσ hn hρ₀ ?_
  rw [LinearMap.ker_eq_bot.mpr hσ_pd.mulVec_injective]; exact bot_le

end EntropyInequalities

end Papers.arxiv_2407_06378
