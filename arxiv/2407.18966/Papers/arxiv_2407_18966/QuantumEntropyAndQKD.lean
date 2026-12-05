module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuru Kikuchi, "Towards A Post-Quantum
   Cryptography in Blockchain I: Basic Review on Theoretical Cryptography and Quantum
   Information Theory", arXiv:2407.18966, https://arxiv.org/abs/2407.18966. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Papers.arxiv_2407_18966.QuantumGatesAndTeleportation
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Von Neumann Entropy, Holevo's Theorem, and BB84 Quantum Key Distribution

Formalizes the second half of Section 3.2 (von Neumann entropy, relative entropy, and
Theorem 3.1 — Holevo's theorem) and Section 3.3 (BB84 QKD and eavesdropper detection) of
`arXiv:2407.18966` (`main.tex`, lines 718–823):

- **Von Neumann entropy (`main.tex:718-734`)**: natural-log entropy
  `vonNeumannEntropyNat ρ = -Tr(ρ ln ρ)` linked to `Cslib.Quantum.vonNeumannEntropy` (base 2),
  nonnegativity (`vonNeumannEntropyNat_nonneg`), pure-state characterization
  (`vonNeumannEntropyNat_eq_zero_iff_pure`), sharp dimension bound `S(ρ) ≤ ln N` with equality iff
  `ρ = (1 / N) • I` (`vonNeumannEntropyNat_le_log_dim`, `vonNeumannEntropyNat_eq_log_dim_iff`),
  strict inequality `S(ρ) < N` showing literal equality `S(ρ) = N` is unattainable for `N ≥ 1`
  (`vonNeumannEntropyNat_lt_dim`, `not_exists_vonNeumannEntropyNat_eq_dim`), and maximal reduced
  entropy of Bell states (`bell_reducedState_maximizes_entropy`).
- **Quantum relative entropy & Theorem 3.1 (Holevo's theorem, `main.tex:735-751`)**:
  `quantumRelativeEntropy`, `holevoInformationNat`, Holevo's bound in bits
  (`theorem_3_1_holevo_bits`), Holevo's bound in exact natural-log relative-entropy form
  `S(ρ_{XY} ‖ ρ_X ⊗ ρ_Y) ≤ χ` (`theorem_3_1_holevo_nat`), and the Bell-measurement specialization
  (`bellPOVM`, `theorem_3_1_holevo_bellMeasurement`).
- **BB84 Quantum Key Distribution (`main.tex:755-823`)**: Born-rule state preparation and
  measurement in the `Z` and `X` bases (`bb84State`, `bb84MeasureDist`), exact Step-5 outcome
  probabilities (`1` for matching bases, `1/2` for mismatched bases), Eve's intercept-resend
  single-bit non-detection probability `P = 3/4` (`bb84_eve_undetected_single_bit`), `k`-bit
  non-detection probability `P_k = (3/4)^k`, detection probability `P̂_k = 1 - (3/4)^k`, strict
  monotonicity, and asymptotic detection `lim_{k → ∞} P̂_k = 1`.

## Formalization notes

1. At `main.tex:731-734`, the third property of von Neumann entropy is stated as `S(ρ) ≤ N`
   (`N = dim H`) with equality iff maximally entangled. The sharp upper bound is `S(ρ) ≤ ln N`
   (or `log₂ N` in bits), attained iff `ρ = (1/N) I_N` (the reduced state of a maximally entangled
   pure state); the weaker inequality `S(ρ) ≤ N` holds strictly (`S(ρ) < N`), so `S(ρ) = N` is
   never attained (`not_exists_vonNeumannEntropyNat_eq_dim`).
2. In Theorem 3.1 (`main.tex:741-751`), all ensemble states `ρ_i` must act on a common Hilbert
   space `H` for `ρ = ∑ p_i ρ_i` to be well-typed; the bound holds for any density-matrix ensemble
   and any POVM `M` (including the 2-qubit Bell measurement `bellPOVM`).
3. At `main.tex:818`, the text repeats "probability not to find her" immediately before the
   detection probability formula `P̂_k = 1 - (3/4)^k` (`main.tex:820`).
-/

public section

namespace Papers.arxiv_2407_18966

open Cslib.Quantum Cslib.Quantum.Gate Cslib.Probability.PMF Filter Matrix
open scoped ComplexOrder ENNReal Kronecker Topology

/-! ### Von Neumann entropy and its three properties (`main.tex:718-734`) -/

/-- **Von Neumann entropy in nats** (`main.tex:720`): `S(ρ) = -Tr(ρ ln ρ)`. -/
noncomputable def vonNeumannEntropyNat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : ℝ :=
  -(ρ * cfc Real.log ρ).trace.re

/-- Relation between natural-log von Neumann entropy (`main.tex:720`) and base-2
`Cslib.Quantum.vonNeumannEntropy`: `S_nat(ρ) = ln 2 * S_bits(ρ)`. -/
theorem vonNeumannEntropyNat_eq_log_two_mul_bits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) :
    vonNeumannEntropyNat ρ = Real.log 2 * vonNeumannEntropy ρ := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold vonNeumannEntropyNat vonNeumannEntropy
  field_simp [hlog2]

/-- Spectral formula for natural-log von Neumann entropy: `S(ρ) = ∑_i (-λ_i ln λ_i)`. -/
theorem vonNeumannEntropyNat_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    vonNeumannEntropyNat ρ = ∑ i : ι, Real.negMulLog (hρ.eigenvalues i) := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [vonNeumannEntropyNat_eq_log_two_mul_bits, vonNeumannEntropy_eq_sum_eigenvalues hρ]
  field_simp [hlog2]

/-- **Von Neumann entropy property 1** (`main.tex:725`): `S(ρ) ≥ 0` for every density matrix. -/
theorem vonNeumannEntropyNat_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ vonNeumannEntropyNat ρ := by
  rw [vonNeumannEntropyNat_eq_log_two_mul_bits]
  exact mul_nonneg (Real.log_pos (by norm_num)).le (vonNeumannEntropy_nonneg hρ)

private theorem sum_eigenvalues_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ i : ι, hρ.posSemidef.isHermitian.eigenvalues i = 1 := by
  have ht := hρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
  rw [hρ.trace_eq_one] at ht
  change (1 : ℂ) = ∑ i : ι, (hρ.posSemidef.isHermitian.eigenvalues i : ℂ) at ht
  exact_mod_cast ht.symm

private theorem eigenvalue_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (i : ι) :
    hρ.posSemidef.isHermitian.eigenvalues i ≤ 1 := by
  rw [← sum_eigenvalues_eq_one hρ]
  exact Finset.single_le_sum (fun j _ => hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- **Von Neumann entropy property 2** (`main.tex:728`): a density matrix `ρ` satisfies `S(ρ) = 0`
if and only if `ρ` is a pure state (`ρ * ρ = ρ`, equivalently `ρ = |ψ⟩⟨ψ|` for unit `ψ`). -/
theorem vonNeumannEntropyNat_eq_zero_iff_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropyNat ρ = 0 ↔ ρ * ρ = ρ := by
  constructor
  · intro hzero
    let hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
    rw [vonNeumannEntropyNat_eq_sum_eigenvalues hH] at hzero
    have hnonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ Real.negMulLog (hH.eigenvalues i) :=
      fun i _ => Real.negMulLog_nonneg (hρ.posSemidef.eigenvalues_nonneg i) (eigenvalue_le_one hρ i)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
    have heig_sq : ∀ i : ι, hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by
      intro i
      rcases (hρ.posSemidef.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hi := hall i (Finset.mem_univ i)
        unfold Real.negMulLog at hi
        have hmul0 : hH.eigenvalues i * Real.log (hH.eigenvalues i) = 0 := by linarith
        have hlog : Real.log (hH.eigenvalues i) = 0 :=
          (mul_eq_zero.mp hmul0).resolve_left hpos.ne'
        have h1 : hH.eigenvalues i = 1 :=
          ((Real.log_eq_zero.mp hlog).resolve_left hpos.ne').resolve_right (by linarith)
        simp [h1]
    let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
    have hUU' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hspec : ρ = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := hH.spectral_theorem
    calc
      ρ * ρ = (U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) *
          (U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) :=
          congrArg (fun M => M * M) hspec
      _ = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
          diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i => (hH.eigenvalues i : ℂ)) *
          diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
          rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
          rw [diagonal_mul_diagonal]
          congr 2; congr 1; funext i
          rw [← Complex.ofReal_mul, heig_sq i]
      _ = ρ := hspec.symm
  · intro hsq
    obtain ⟨ψ, hψ, rfl⟩ := (isDensityMatrix_pure_iff_sq_eq_self hρ).mp hsq
    rw [vonNeumannEntropyNat_eq_log_two_mul_bits, vonNeumannEntropy_pureState hψ, mul_zero]

/-- **Von Neumann entropy property 3 (sharp upper bound)** (`main.tex:731`):
`S(ρ) ≤ ln (dim H)` for every density matrix on `ℂ^ι`. -/
theorem vonNeumannEntropyNat_le_log_dim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropyNat ρ ≤ Real.log (Fintype.card ι) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [vonNeumannEntropyNat_eq_log_two_mul_bits]
  have hbits := vonNeumannEntropy_le_logb_card hρ
  calc
    Real.log 2 * vonNeumannEntropy ρ ≤ Real.log 2 * Real.logb 2 (Fintype.card ι) :=
      mul_le_mul_of_nonneg_left hbits hlog2.le
    _ = Real.log (Fintype.card ι) := by rw [Real.logb, mul_div_cancel₀ _ hlog2.ne']

/-- **Von Neumann entropy property 3 (sharp equality characterization)** (`main.tex:731-734`):
on a nonempty finite Hilbert space of dimension `N = |ι|`, `S(ρ) = ln N` if and only if
`ρ = (1 / N) • I` (the maximally mixed state). -/
theorem vonNeumannEntropyNat_eq_log_dim_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropyNat ρ = Real.log (Fintype.card ι) ↔
      ρ = (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro heq
    let hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
    let d : ι → ℝ := hH.eigenvalues
    have hd_nonneg : ∀ i, 0 ≤ d i := hρ.posSemidef.eigenvalues_nonneg
    have hsum_d : ∑ i : ι, d i = 1 := sum_eigenvalues_eq_one hρ
    have hent : ∑ i : ι, Real.negMulLog (d i) = Real.log (Fintype.card ι) := by
      rw [← vonNeumannEntropyNat_eq_sum_eigenvalues hH, heq]
    -- Compare `f i := -d i * log (N * d i)` with `g i := 1 / N - d i`.
    let f : ι → ℝ := fun i => -d i * Real.log ((Fintype.card ι : ℝ) * d i)
    let g : ι → ℝ := fun i => (Fintype.card ι : ℝ)⁻¹ - d i
    have hle : ∀ i : ι, f i ≤ g i := by
      intro i
      dsimp only [f, g]
      rcases (hd_nonneg i).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hNd : 0 < (Fintype.card ι : ℝ) * d i := mul_pos hN_pos hpos
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hNd)
        rw [Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        calc
          -d i * Real.log ((Fintype.card ι : ℝ) * d i) =
              d i * (-Real.log ((Fintype.card ι : ℝ) * d i)) := by ring
          _ ≤ d i * (((Fintype.card ι : ℝ) * d i)⁻¹ - 1) := hmul
          _ = (Fintype.card ι : ℝ)⁻¹ - d i := by field_simp [hN_pos.ne', hpos.ne']
    have hsum_f : ∑ i : ι, f i = 0 := by
      have hterm : ∀ i : ι, f i = Real.negMulLog (d i) - d i * Real.log (Fintype.card ι) := by
        intro i
        dsimp only [f]
        rcases (hd_nonneg i).eq_or_lt with h0 | hpos
        · rw [← h0]; simp [Real.negMulLog]
        · rw [Real.log_mul hN_pos.ne' hpos.ne', Real.negMulLog]
          ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_d, one_mul, hent, sub_self]
    have hsum_g : ∑ i : ι, g i = 0 := by
      dsimp only [g]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hN_pos.ne', hsum_d, sub_self]
    have hall_eq : ∀ i : ι, f i = g i := by
      intro i
      exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp (hsum_f.trans hsum_g.symm)
        i (Finset.mem_univ i)
    have hd_eq : ∀ i : ι, d i = (Fintype.card ι : ℝ)⁻¹ := by
      intro i
      have hi := hall_eq i
      dsimp only [f, g] at hi
      rcases (hd_nonneg i).eq_or_lt with h0 | hpos
      · rw [← h0] at hi
        simp only [neg_zero, zero_mul, sub_zero] at hi
        exact absurd hi.symm (inv_pos.mpr hN_pos).ne'
      · have hNd : 0 < (Fintype.card ι : ℝ) * d i := mul_pos hN_pos hpos
        have hlog_eq : Real.log (((Fintype.card ι : ℝ) * d i)⁻¹) =
            ((Fintype.card ι : ℝ) * d i)⁻¹ - 1 := by
          rw [Real.log_inv]
          have h1 : d i * (-Real.log ((Fintype.card ι : ℝ) * d i)) =
              d i * (((Fintype.card ι : ℝ) * d i)⁻¹ - 1) := by
            calc
              d i * (-Real.log ((Fintype.card ι : ℝ) * d i)) =
                  -d i * Real.log ((Fintype.card ι : ℝ) * d i) := by ring
              _ = (Fintype.card ι : ℝ)⁻¹ - d i := hi
              _ = d i * (((Fintype.card ι : ℝ) * d i)⁻¹ - 1) := by
                  field_simp [hN_pos.ne', hpos.ne']
          exact mul_left_cancel₀ hpos.ne' h1
        have hinv1 : ((Fintype.card ι : ℝ) * d i)⁻¹ = 1 := by
          by_contra hne
          have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
          rw [← hlog_eq, Real.exp_log (inv_pos.mpr hNd)] at hlt
          linarith
        have hprod1 : (Fintype.card ι : ℝ) * d i = 1 := inv_eq_one.mp hinv1
        field_simp [hN_pos.ne'] at hprod1 ⊢
        linarith
    let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
    have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    calc
      ρ = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := hH.spectral_theorem
      _ = U * ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) * Uᴴ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [hd_eq i]
          · simp [hij]
      _ = (Fintype.card ι : ℂ)⁻¹ • (U * Uᴴ) := by simp
      _ = (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by rw [hUU]
  · intro hmax
    rw [hmax, vonNeumannEntropyNat_eq_log_two_mul_bits, vonNeumannEntropy_maximallyMixed]
    have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [Real.logb, mul_div_cancel₀ _ hlog2]

/-- **Von Neumann entropy strict upper bound `S(ρ) < N`** (`main.tex:731`): on every nonempty
finite Hilbert space of dimension `N = |ι|`, `S(ρ) ≤ ln N < N`. -/
theorem vonNeumannEntropyNat_lt_dim {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropyNat ρ < (Fintype.card ι : ℝ) := by
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_lt : Real.log (Fintype.card ι) < (Fintype.card ι : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hN_pos]
  exact (vonNeumannEntropyNat_le_log_dim hρ).trans_lt hlog_lt

/-- Formalization-note witness for `main.tex:731-734`: equality `S(ρ) = N` (with `N = dim H ≥ 1`)
is never achieved by any density matrix on `ℂ^ι`. -/
theorem not_exists_vonNeumannEntropyNat_eq_dim {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    ¬ ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧ vonNeumannEntropyNat ρ = (Fintype.card ι : ℝ) := by
  rintro ⟨ρ, hρ, heq⟩
  exact absurd heq (vonNeumannEntropyNat_lt_dim hρ).ne

/-- Every Bell state has maximally mixed reduced state `(1/2) • I₂`, attaining the sharp maximum
single-qubit von Neumann entropy `ln 2` (`main.tex:734`). -/
theorem bell_reducedState_maximizes_entropy (idx : Bool × Bool) :
    partialTraceRight (pureState (bellBasis idx)) = (2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) ∧
      vonNeumannEntropyNat (partialTraceRight (pureState (bellBasis idx))) = Real.log 2 := by
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [pow_two, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hred : partialTraceRight (pureState (bellBasis idx)) =
      (2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) := by
    rcases idx with ⟨a, b⟩
    ext i j
    cases a <;> cases b <;> cases i <;> cases j <;>
      simp only [partialTraceRight_apply, pureState_apply, bellBasis_false_false_ofLp,
        bellBasis_false_true_ofLp, bellBasis_true_false_ofLp, bellBasis_true_true_ofLp,
        Fintype.sum_bool, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq,
        Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, or_false,
        false_or, ↓reduceIte, smul_eq_mul, Complex.star_def, map_zero, map_neg,
        Complex.conj_ofReal] <;>
      first | (ring_nf; done) | (ring_nf; rw [hs]; norm_num)
  have hdens : IsDensityMatrix (partialTraceRight (pureState (bellBasis idx))) :=
    (isDensityMatrix_pureState (orthonormal_bellBasis.1 idx)).partialTraceRight
  have hent :
      vonNeumannEntropyNat (partialTraceRight (pureState (bellBasis idx))) = Real.log 2 := by
    have h := (vonNeumannEntropyNat_eq_log_dim_iff hdens).mpr
      (by simpa [Fintype.card_bool] using hred)
    simpa [Fintype.card_bool] using h
  exact ⟨hred, hent⟩

/-! ### Quantum relative entropy and Theorem 3.1 (Holevo's theorem, `main.tex:735-751`) -/

/-- **Quantum relative entropy** (`main.tex:735-739`): `S(ρ₁ ‖ ρ₂) = Tr[ρ₁ (ln ρ₁ - ln ρ₂)]`
(equal to `⊤` when `SupportLE ρ₁ ρ₂` fails). -/
noncomputable abbrev quantumRelativeEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ₁ ρ₂ : Matrix ι ι ℂ) : WithTop ℝ :=
  relativeEntropy ρ₁ ρ₂

/-- **Holevo information in nats** (`main.tex:750`):
`χ(p, ρ) = S(∑_i p_i ρ_i) - ∑_i p_i S(ρ_i)`. -/
noncomputable def holevoInformationNat {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) : ℝ :=
  vonNeumannEntropyNat (∑ x : X, (p x).toReal • ρ x) -
    ∑ x : X, (p x).toReal * vonNeumannEntropyNat (ρ x)

/-- Natural-log Holevo information equals `ln 2` times base-2 `Cslib.Quantum.holevoInformation`. -/
theorem holevoInformationNat_eq_log_two_mul_bits {X ι : Type*} [Fintype X] [Fintype ι]
    [DecidableEq ι] (p : PMF X) (ρ : X → Matrix ι ι ℂ) :
    holevoInformationNat p ρ = Real.log 2 * holevoInformation p ρ := by
  unfold holevoInformationNat holevoInformation
  simp_rw [vonNeumannEntropyNat_eq_log_two_mul_bits]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => by ring

/-- **Theorem 3.1 (Holevo's theorem — bits form)** (`main.tex:741-751`): for every finite
density-matrix ensemble `(p, ρ)` on `ℂ^ι` and any POVM `M : POVM Y ι`, the classical mutual
information between `X` and the measurement outcome `Y` satisfies `I(X : Y) ≤ χ(p, ρ)`. -/
theorem theorem_3_1_holevo_bits {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι]
    [DecidableEq ι] (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    (M : POVM Y ι) :
    mutualInfo (p.bind fun x => (M.measureDensity (ρ x) (hρ x)).map (x, ·)) ≤
      holevoInformation p ρ :=
  mutualInfo_measureDensity_le_holevoInformation p hρ M

/-- Classical diagonal density matrix associated to a finite `PMF`. -/
noncomputable def classicalDensityMatrix {α : Type*} [DecidableEq α] (q : PMF α) :
    Matrix α α ℂ :=
  diagonal fun a => ((q a).toReal : ℂ)

/-- **Theorem 3.1 (Holevo's theorem — exact relative-entropy form `S(ρ_{XY} ‖ ρ_X ⊗ ρ_Y) ≤ χ`)**
(`main.tex:741-751`): for every finite ensemble `(p, ρ)` of density matrices on `ℂ^ι` and any POVM
`M : POVM Y ι`, letting `ρ_{XY}` be the diagonal joint density matrix of `(X, Y)` and `ρ_X`, `ρ_Y`
its marginals,
`S(ρ_{XY} ‖ ρ_X ⊗ ρ_Y) ≤ χ(p, ρ)`. -/
theorem theorem_3_1_holevo_nat {X Y ι : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype ι] [DecidableEq ι]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : POVM Y ι) :
    let joint : PMF (X × Y) := p.bind fun x => (M.measureDensity (ρ x) (hρ x)).map (x, ·)
    quantumRelativeEntropy (classicalDensityMatrix joint)
        (classicalDensityMatrix (joint.map Prod.fst) ⊗ₖ
          classicalDensityMatrix (joint.map Prod.snd)) ≤
      (holevoInformationNat p ρ : WithTop ℝ) := by
  intro joint
  let q : X → PMF Y := fun x => M.measureDensity (ρ x) (hρ x)
  let σ : X → Matrix Y Y ℂ := fun x => classicalDensityMatrix (q x)
  have hσ_dens : ∀ x : X, IsDensityMatrix (σ x) := by
    intro x
    refine ⟨?_, ?_⟩
    · dsimp only [σ, classicalDensityMatrix]
      rw [Matrix.posSemidef_diagonal_iff]
      intro y
      simp [Complex.le_def]
    · dsimp only [σ, classicalDensityMatrix]
      rw [trace_diagonal]
      have htsum : ∑ y : Y, q x y = 1 := by simpa [tsum_fintype] using (q x).tsum_coe
      have hsum : ∑ y : Y, (q x y).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun y _ => (q x).apply_ne_top y), htsum, ENNReal.toReal_one]
      exact_mod_cast hsum
  let cq : Matrix (Y × X) (Y × X) ℂ := classicalQuantumState p σ
  have hcq_dens : IsDensityMatrix cq := isDensityMatrix_classicalQuantumState p hσ_dens
  -- Step 1: Identify `reindex (Equiv.prodComm Y X) cq` with `classicalDensityMatrix joint`.
  have hjoint_apply (x : X) (y : Y) : (joint (x, y)).toReal = (p x).toReal * (q x y).toReal := by
    have hpmf : joint (x, y) = p x * q x y := by
      simp only [joint, q, PMF.bind_apply, PMF.map_apply]
      rw [tsum_eq_single x]
      · rw [tsum_eq_single y]
        · simp
        · intro y' hy'; simp [hy'.symm]
      · intro x' hx'
        simp [hx'.symm]
    rw [hpmf, ENNReal.toReal_mul]
  have hreidx_joint :
      Matrix.reindex (Equiv.prodComm Y X) (Equiv.prodComm Y X) cq =
        classicalDensityMatrix joint := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk, cq, classicalQuantumState, σ,
      classicalDensityMatrix]
    by_cases hx : x₁ = x₂
    · subst hx
      by_cases hy : y₁ = y₂
      · subst hy
        simp [hjoint_apply, Complex.real_smul]
      · simp [hy]
    · simp [Matrix.blockDiagonal_apply, hx]
  -- Step 2: Identify the reindexed marginal tensor product with `ρ_X ⊗ₖ ρ_Y`.
  have hfst : joint.map Prod.fst = p := by
    ext x
    simp only [joint, PMF.map_bind, PMF.map_comp]
    have hconst : (fun x' : X => (q x').map (Prod.fst ∘ (x', ·))) = fun x' => PMF.pure x' := by
      funext x'
      change (q x').map (fun _ => x') = PMF.pure x'
      exact PMF.map_const (q x') x'
    rw [hconst, PMF.bind_pure]
  have hsnd : joint.map Prod.snd = p.bind q := by
    simp only [joint, q, PMF.map_bind, PMF.map_comp]
    exact congrArg p.bind (funext fun x => PMF.map_id (q x))
  have hptr_left : partialTraceLeft cq = classicalDensityMatrix (joint.map Prod.fst) := by
    rw [partialTraceLeft_classicalQuantumState p hσ_dens, hfst]
    rfl
  have hptr_right : partialTraceRight cq = classicalDensityMatrix (joint.map Prod.snd) := by
    rw [partialTraceRight_classicalQuantumState p σ, hsnd]
    ext y₁ y₂
    by_cases hy : y₁ = y₂
    · subst hy
      rw [Matrix.sum_apply, classicalDensityMatrix, diagonal_apply_eq, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum
          (fun x _ => ENNReal.mul_ne_top (p.apply_ne_top x) ((q x).apply_ne_top _))]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [σ, classicalDensityMatrix, Complex.real_smul, ENNReal.toReal_mul]
    · simp [σ, classicalDensityMatrix, hy]
  have hreidx_prod :
      Matrix.reindex (Equiv.prodComm Y X) (Equiv.prodComm Y X)
          (partialTraceRight cq ⊗ₖ partialTraceLeft cq) =
        classicalDensityMatrix (joint.map Prod.fst) ⊗ₖ
          classicalDensityMatrix (joint.map Prod.snd) := by
    rw [hptr_right, hptr_left]
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply]
    ring
  -- Step 3: Connect via `relativeEntropy_reindex`, classical-quantum mutual information,
  -- and `mutualInfo_measureDensity_le_holevoInformation`.
  have hrel_eq :
      quantumRelativeEntropy (classicalDensityMatrix joint)
          (classicalDensityMatrix (joint.map Prod.fst) ⊗ₖ
            classicalDensityMatrix (joint.map Prod.snd)) =
        mutualInformation cq := by
    rw [← hreidx_joint, ← hreidx_prod, quantumRelativeEntropy,
      relativeEntropy_reindex (Equiv.prodComm Y X) hcq_dens.posSemidef.isHermitian
        (hcq_dens.partialTraceRight.posSemidef.kronecker hcq_dens.partialTraceLeft.posSemidef)]
    let : MeasurableSpace X := ⊤
    let : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
    have hprod : partialTraceRight cq ⊗ₖ partialTraceLeft cq =
        classicalQuantumState p (fun _ => partialTraceRight cq) := by
      rw [partialTraceLeft_classicalQuantumState p hσ_dens, kronecker_diagonal]
      unfold classicalQuantumState
      congr 1; funext x; ext i j
      exact mul_comm _ _
    rw [hprod,
      relativeEntropy_classicalQuantumState p p hσ_dens (fun _ => hcq_dens.partialTraceRight),
      InformationTheory.klDiv_self, mutualInformation_classicalQuantumState p hσ_dens]
    simp [cq]
  have hholevo_cq : holevoInformation p σ = mutualInfo joint := by
    have hmut : mutualInfo joint =
        entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
      have hid : joint.map (fun ab : X × Y => (ab.1, ab.2)) = joint := PMF.map_id joint
      simpa only [hid] using mutualInfo_map joint Prod.fst Prod.snd
    have hsum_ent : (∑ x : X, (p x).toReal * vonNeumannEntropy (σ x)) =
        ∑ x : X, (p x).toReal * entropy (q x) :=
      Finset.sum_congr rfl fun x _ => by
        rw [show σ x = diagonal fun y : Y => ((q x y).toReal : ℂ) from rfl,
          vonNeumannEntropy_diagonal, entropy_eq_sum]
    have havg : (∑ x : X, (p x).toReal • σ x) =
        diagonal fun y : Y => (((p.bind q) y).toReal : ℂ) := by
      rw [← partialTraceRight_classicalQuantumState p σ]
      simpa [hsnd, classicalDensityMatrix] using hptr_right
    rw [holevoInformation, havg, vonNeumannEntropy_diagonal, ← entropy_eq_sum, hsum_ent,
      hmut, hfst, hsnd, entropy_bind_pair]
    ring
  rw [hrel_eq, mutualInformation_classicalQuantumState_eq_holevoInformation p hσ_dens,
    hholevo_cq, holevoInformationNat_eq_log_two_mul_bits, WithTop.coe_le_coe]
  exact mul_le_mul_of_nonneg_left (mutualInfo_measureDensity_le_holevoInformation p hρ M)
    (Real.log_pos (by norm_num)).le

/-- **Bell measurement POVM** (`main.tex:746`): the 4-outcome projective POVM on `ℂ² ⊗ ℂ²`
formed by the four rank-1 projectors `|Ψ⟩⟨Ψ|` onto the Bell basis. -/
noncomputable def bellPOVM : POVM (Bool × Bool) (Bool × Bool) where
  effect idx := pureState (bellBasis idx)
  posSemidef idx := posSemidef_pureState (bellBasis idx)
  sum_effect := by
    have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [pow_two, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool, pureState_apply,
      bellBasis_false_false_ofLp, bellBasis_false_true_ofLp, bellBasis_true_false_ofLp,
      bellBasis_true_true_ofLp, Matrix.one_apply, Prod.mk.injEq]
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
        or_self, or_false, or_true, ↓reduceIte, Complex.star_def, map_zero, map_neg,
        Complex.conj_ofReal] <;>
      first | (ring_nf; done) | (ring_nf; rw [hs]; norm_num)

/-- **Theorem 3.1 (Bell-measurement specialization)** (`main.tex:741-751`): Holevo's bound
instantiated on a 2-qubit ensemble measured by the Bell measurement `bellPOVM`. -/
theorem theorem_3_1_holevo_bellMeasurement {X : Type*} [Fintype X] [DecidableEq X]
    (p : PMF X) {ρ : X → Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    let joint : PMF (X × (Bool × Bool)) :=
      p.bind fun x => (bellPOVM.measureDensity (ρ x) (hρ x)).map (x, ·)
    quantumRelativeEntropy (classicalDensityMatrix joint)
        (classicalDensityMatrix (joint.map Prod.fst) ⊗ₖ
          classicalDensityMatrix (joint.map Prod.snd)) ≤
      (holevoInformationNat p ρ : WithTop ℝ) :=
  theorem_3_1_holevo_nat p hρ bellPOVM

/-! ### Section 3.3: BB84 Quantum Key Distribution (`main.tex:755-823`) -/

/-- BB84 qubit state prepared for `basis` (`false = Z`, `true = X`) and `bit` (`false = 0`,
`true = 1`) (`main.tex:758-762`): `|0⟩, |1⟩` in the `Z` basis and `|+⟩, |-⟩` in the `X` basis. -/
noncomputable def bb84State (basis bit : Bool) : EuclideanSpace ℂ Bool :=
  if basis then toEuclideanCLM (n := Bool) (𝕜 := ℂ) hadamardMatrix (ket bit) else ket bit

/-- Every BB84 state has unit norm. -/
theorem norm_bb84State (basis bit : Bool) : ‖bb84State basis bit‖ = 1 := by
  cases basis
  · simp [bb84State, norm_ket]
  · simp only [bb84State, ↓reduceIte]
    let hU := unitaryEquiv ⟨hadamardMatrix, hadamardMatrix_mem_unitaryGroup⟩
    have heq : toEuclideanCLM (n := Bool) (𝕜 := ℂ) hadamardMatrix (ket bit) = hU (ket bit) := by
      ext b
      dsimp only [hU]
      rw [unitaryEquiv_apply]
      rfl
    rw [heq, hU.norm_map, norm_ket]

/-- Born-rule measurement distribution of a unit qubit `ψ` in BB84 basis `measBasis`
(`false = Z`, `true = X`) (`main.tex:763-766`). -/
noncomputable def bb84MeasureDist (measBasis : Bool) (ψ : EuclideanSpace ℂ Bool)
    (hψ : ‖ψ‖ = 1) : PMF Bool :=
  if measBasis then
    let hU := unitaryEquiv ⟨hadamardMatrix, hadamardMatrix_mem_unitaryGroup⟩
    Cslib.Quantum.measure (hU ψ) (by rw [hU.norm_map, hψ])
  else
    Cslib.Quantum.measure ψ hψ

/-- **BB84 Step 5 (matching bases)** (`main.tex:767`): when Alice and Bob use the same basis,
Bob decodes Alice's bit with probability `1`. -/
theorem bb84_same_basis_prob (basis bit : Bool) :
    bb84MeasureDist basis (bb84State basis bit) (norm_bb84State basis bit) bit = 1 := by
  cases basis
  · simp [bb84MeasureDist, bb84State, measure_apply, ket_apply]
  · simp only [bb84MeasureDist, bb84State, ↓reduceIte, measure_apply]
    have hcancel :
        unitaryEquiv ⟨hadamardMatrix, hadamardMatrix_mem_unitaryGroup⟩
          (toEuclideanCLM (n := Bool) (𝕜 := ℂ) hadamardMatrix (ket bit)) = ket bit := by
      ext b
      rw [unitaryEquiv_apply]
      change (hadamardMatrix *ᵥ (hadamardMatrix *ᵥ (ket bit).ofLp)) b = (ket bit).ofLp b
      rw [Matrix.mulVec_mulVec, hadamardMatrix_mul_self_eq_one, Matrix.one_mulVec]
    rw [hcancel, ket_apply]
    simp

/-- **BB84 Step 5 (mismatched bases)** (`main.tex:767`): when Alice and Bob use opposite bases,
Bob obtains each bit outcome (`0` or `1`) with probability `1 / 2`. -/
theorem bb84_diff_basis_prob (basisA bit out : Bool) :
    bb84MeasureDist (!basisA) (bb84State basisA bit) (norm_bb84State basisA bit) out = 2⁻¹ := by
  cases basisA
  · simp only [Bool.not_false, bb84MeasureDist, bb84State, Bool.false_eq_true, ↓reduceIte,
      measure_apply]
    have hamp :
        ‖(unitaryEquiv ⟨hadamardMatrix, hadamardMatrix_mem_unitaryGroup⟩ (ket bit)).ofLp out‖ ^ 2 =
          (2 : ℝ)⁻¹ := by
      rw [unitaryEquiv_apply, hadamardMatrix_mulVec]
      cases bit <;> cases out <;> simp [ket_apply]
    rw [hamp, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · simp only [Bool.not_true, bb84MeasureDist, bb84State, Bool.false_eq_true, ↓reduceIte,
      measure_apply]
    have hamp :
        ‖(toEuclideanCLM (n := Bool) (𝕜 := ℂ) hadamardMatrix (ket bit)).ofLp out‖ ^ 2 =
          (2 : ℝ)⁻¹ := by
      rw [toEuclideanCLM_ket]
      cases bit <;> cases out <;> simp [hadamardMatrix]
    rw [hamp, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num

/-- Eve's intercept-resend channel on a sifted BB84 round (`B_A = B_B = basisA`,
`main.tex:797-813`): Eve chooses a uniformly random basis `bE`, measures Alice's qubit, resends
the post-measurement BB84 state, Bob measures in `basisA`, and the indicator is `true` iff Bob
agrees with Alice (Eve goes undetected). -/
noncomputable def bb84EveUndetectedDist (basisA bit : Bool) : PMF Bool :=
  (uniformOfFintype Bool).bind fun bE =>
    (bb84MeasureDist bE (bb84State basisA bit) (norm_bb84State basisA bit)).bind fun eBit =>
      (bb84MeasureDist basisA (bb84State bE eBit) (norm_bb84State bE eBit)).map
        fun bBit => decide (bBit = bit)

/-- **BB84 single-bit non-detection probability** (`main.tex:807-813`): under intercept-resend
eavesdropping, the probability of not detecting Eve on a single sifted check bit is
`P = 1/2 + (1/2) * (1/2) = 3/4`. -/
theorem bb84_eve_undetected_single_bit (basisA bit : Bool) :
    bb84EveUndetectedDist basisA bit true = 3 / 4 := by
  have hsame :
      ((bb84MeasureDist basisA (bb84State basisA bit) (norm_bb84State basisA bit)).bind fun eBit =>
        (bb84MeasureDist basisA (bb84State basisA eBit) (norm_bb84State basisA eBit)).map
          fun bBit => decide (bBit = bit)) true = 1 := by
    have hpure : bb84MeasureDist basisA (bb84State basisA bit) (norm_bb84State basisA bit) =
        PMF.pure bit := by
      ext b
      by_cases hb : b = bit
      · subst hb; simp [bb84_same_basis_prob]
      · have h1 := bb84_same_basis_prob basisA bit
        have hsum :
            bb84MeasureDist basisA (bb84State basisA bit) (norm_bb84State basisA bit) true +
            bb84MeasureDist basisA (bb84State basisA bit) (norm_bb84State basisA bit) false =
              1 := by
          have := (bb84MeasureDist basisA (bb84State basisA bit)
            (norm_bb84State basisA bit)).tsum_coe
          simpa [tsum_fintype, Fintype.sum_bool] using this
        cases bit <;> cases b <;> simp_all
    rw [hpure, PMF.pure_bind, PMF.map_apply]
    rw [tsum_eq_single bit]
    · simp [bb84_same_basis_prob]
    · intro b' hb'; simp [hb']
  have hdiff :
      ((bb84MeasureDist (!basisA) (bb84State basisA bit) (norm_bb84State basisA bit)).bind
        fun eBit =>
          (bb84MeasureDist basisA (bb84State (!basisA) eBit) (norm_bb84State (!basisA) eBit)).map
            fun bBit => decide (bBit = bit)) true = 2⁻¹ := by
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have hinner (eBit : Bool) :
        ((bb84MeasureDist basisA (bb84State (!basisA) eBit) (norm_bb84State (!basisA) eBit)).map
          fun bBit => decide (bBit = bit)) true = 2⁻¹ := by
      rw [PMF.map_apply, tsum_eq_single bit]
      · simp only [decide_true, ↓reduceIte]
        have h := bb84_diff_basis_prob (!basisA) eBit bit
        simpa [Bool.not_not] using h
      · intro b' hb'; simp [hb']
    rw [hinner true, hinner false, bb84_diff_basis_prob, bb84_diff_basis_prob]
    have hcalc : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = 2⁻¹ := by
      rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    exact hcalc
  rw [bb84EveUndetectedDist, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have hunif (b : Bool) : uniformOfFintype Bool b = 2⁻¹ := by
    rw [uniformOfFintype_apply, Fintype.card_bool]; norm_num
  rw [hunif true, hunif false]
  cases basisA
  · have h1 := hsame
    have h2 := hdiff
    simp only [Bool.not_false] at h2
    rw [h1, h2, mul_one]
    have hhalf : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = 4⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    rw [hhalf]
    have hsum34 : (4 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 3 / 4 := by
      rw [show (2 : ℝ≥0∞)⁻¹ = 2 / 4 from by
            rw [ENNReal.div_eq_inv_mul,
              show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one],
          show (4 : ℝ≥0∞)⁻¹ = 1 / 4 from by rw [one_div],
          ← ENNReal.add_div]
      norm_num
    exact hsum34
  · have h1 := hsame
    have h2 := hdiff
    simp only [Bool.not_true] at h2
    rw [h1, h2, mul_one]
    have hhalf : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = 4⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    rw [hhalf]
    have hsum34 : (2 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = 3 / 4 := by
      rw [show (2 : ℝ≥0∞)⁻¹ = 2 / 4 from by
            rw [ENNReal.div_eq_inv_mul,
              show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one],
          show (4 : ℝ≥0∞)⁻¹ = 1 / 4 from by rw [one_div],
          ← ENNReal.add_div]
      norm_num
    exact hsum34

/-- Independent `k`-bit BB84 eavesdropper non-detection probability `P_k = (3 / 4) ^ k`
(`main.tex:816`), defined as the product probability over `k` independent sifted check bits. -/
noncomputable def bb84UndetectedProb (k : ℕ) : ℝ :=
  ∏ _i : Fin k, (bb84EveUndetectedDist false false true).toReal

/-- Independent `k`-bit BB84 eavesdropper detection probability `P̂_k = 1 - P_k`
(`main.tex:820`). -/
noncomputable def bb84DetectionProb (k : ℕ) : ℝ :=
  1 - bb84UndetectedProb k

/-- **BB84 `k`-bit non-detection and detection formulas** (`main.tex:816-822`):
`P_k = (3/4)^k`, `P̂_k = 1 - (3/4)^k`, `P̂_k` is strictly increasing in `k`, and
`lim_{k → ∞} P̂_k = 1`. -/
theorem bb84_k_bit_detection_properties :
    (∀ k : ℕ, bb84UndetectedProb k = (3 / 4 : ℝ) ^ k) ∧
      (∀ k : ℕ, bb84DetectionProb k = 1 - (3 / 4 : ℝ) ^ k) ∧
      StrictMono bb84DetectionProb ∧
      Tendsto bb84DetectionProb atTop (𝓝 1) := by
  have hsingle : (bb84EveUndetectedDist false false true).toReal = 3 / 4 := by
    rw [bb84_eve_undetected_single_bit]
    norm_num
  have hP : ∀ k : ℕ, bb84UndetectedProb k = (3 / 4 : ℝ) ^ k := by
    intro k
    rw [bb84UndetectedProb, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsingle]
  have hPhat : ∀ k : ℕ, bb84DetectionProb k = 1 - (3 / 4 : ℝ) ^ k := by
    intro k
    rw [bb84DetectionProb, hP k]
  refine ⟨hP, hPhat, ?_, ?_⟩
  · intro a b hab
    rw [hPhat a, hPhat b]
    have hpow : (3 / 4 : ℝ) ^ b < (3 / 4 : ℝ) ^ a :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab
    linarith
  · have hlim : Tendsto (fun k : ℕ => (3 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsub : Tendsto (fun k : ℕ => (1 : ℝ) - (3 / 4 : ℝ) ^ k) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hlim
    simpa [funext hPhat, sub_zero] using hsub

end Papers.arxiv_2407_18966

end
