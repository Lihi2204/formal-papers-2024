module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenghong Bian, Kaitao Meng, Huihui Wu,
   Yumeng Zhang, Deniz Gunduz, "CRC-Assisted Channel Codes for Integrated Passive Sensing and
   Communications", arXiv:2411.05531 (v1), https://arxiv.org/abs/2411.05531v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_05531/README.md.
-/

public import Papers.arxiv_2411_05531.SystemModel

import Mathlib.Analysis.Complex.Norm

/-!
# Delay-Doppler Matched Filter Model and Algebraic Decompositions

Defines the single-antenna single-target OFDM sensing channel, CRC-substituted reference signal,
delay-Doppler matched filter output $r_{n_g, v}$, peak-to-sidelobe ratio (PSR), and proves the
exact algebraic decompositions and target-shift reduction used in Appendix A (`sec:APPA`) of Bian,
Meng, Wu, Zhang, and Gündüz, *CRC-Assisted Channel Codes for Integrated Passive Sensing and
Communications* (`arXiv:2411.05531v1`).

## Main declarations

* `Papers.arxiv_2411_05531.delayGridPhase`, `dopplerGridPhase`, `delayDiffPhase`,
  `dopplerDiffPhase`: matched-filter Fourier phase factors and difference phases.
* `Papers.arxiv_2411_05531.singleTargetReceived`, `substitutedRef`, `matchedFilterOutput`,
  `knownSignalSum`, `knownSignalPower`, `peakToSidelobeRatioAt`, `peakToSidelobeRatio`:
  single-target OFDM channel, CRC-substituted reference signal, matched filter output $r_{n_g, v}$,
  known-signal contribution $O_{n_g, v}$, and delay-Doppler PSR.
* `Papers.arxiv_2411_05531.matchedFilterOutput_shift`: exact reduction from a general target
  $(n_0, v_0)$ to $(0, 0)$ via unitary phase rotation of the AWGN matrix (`main.tex:1049`).
* `Papers.arxiv_2411_05531.knownSignalPower_eq_double_sum`, `matchedFilter_norm_sq_decomp`,
  `signal_norm_sq_decomp`: exact algebraic decompositions corresponding to Eqs. `equ:r_nv_square`
  and `equ:term1`.

## Source correspondence

* Appendix A (`sec:APPA`, `main.tex:1041-1115`): Eqs. `equ:uni_tgt_channel`, `equ:PSR`,
  `equ:r_nv`, `equ:def_Skm`, `equ:r_nv_square`, and `equ:term1`.
-/

public section

namespace Papers.arxiv_2411_05531

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-! ### Matched-filter definitions and phase factors -/

/-- Delay matched-filter phase factor $e^{j 2\pi n_g n / N}$. -/
noncomputable def delayGridPhase (N : ℕ) (n_g : ℤ) (n : Fin N) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * (n_g : ℝ) * (n.val : ℝ) / (N : ℝ)))

theorem delayGridPhase_def (N : ℕ) (n_g : ℤ) (n : Fin N) :
    delayGridPhase N n_g n =
      Complex.exp (Complex.I * (2 * Real.pi * (n_g : ℝ) * (n.val : ℝ) / (N : ℝ))) := by rfl

/-- Doppler matched-filter phase factor $e^{-j 2\pi v m / M}$. -/
noncomputable def dopplerGridPhase (M : ℕ) (v : ℤ) (m : Fin M) : ℂ :=
  Complex.exp (-Complex.I * (2 * Real.pi * (v : ℝ) * (m.val : ℝ) / (M : ℝ)))

theorem dopplerGridPhase_def (M : ℕ) (v : ℤ) (m : Fin M) :
    dopplerGridPhase M v m =
      Complex.exp (-Complex.I * (2 * Real.pi * (v : ℝ) * (m.val : ℝ) / (M : ℝ))) := by rfl

@[simp]
theorem norm_delayGridPhase (N : ℕ) (n_g : ℤ) (n : Fin N) : ‖delayGridPhase N n_g n‖ = 1 := by
  rw [delayGridPhase_def]
  have harg : Complex.I * (2 * Real.pi * (n_g : ℝ) * (n.val : ℝ) / (N : ℝ)) =
      ((2 * Real.pi * (n_g : ℝ) * (n.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem norm_dopplerGridPhase (M : ℕ) (v : ℤ) (m : Fin M) : ‖dopplerGridPhase M v m‖ = 1 := by
  rw [dopplerGridPhase_def]
  have harg : -Complex.I * (2 * Real.pi * (v : ℝ) * (m.val : ℝ) / (M : ℝ)) =
      ((-(2 * Real.pi * (v : ℝ) * (m.val : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem delayGridPhase_add (N : ℕ) (n₁ n₂ : ℤ) (n : Fin N) :
    delayGridPhase N (n₁ + n₂) n = delayGridPhase N n₁ n * delayGridPhase N n₂ n := by
  rw [delayGridPhase_def, delayGridPhase_def, delayGridPhase_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem dopplerGridPhase_add (M : ℕ) (v₁ v₂ : ℤ) (m : Fin M) :
    dopplerGridPhase M (v₁ + v₂) m = dopplerGridPhase M v₁ m * dopplerGridPhase M v₂ m := by
  rw [dopplerGridPhase_def, dopplerGridPhase_def, dopplerGridPhase_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Delay difference phase $t_{n_g}(n, n') = e^{j 2\pi n_g (n - n') / N}$. -/
noncomputable def delayDiffPhase (N : ℕ) (n_g : ℤ) (n n' : Fin N) : ℂ :=
  delayGridPhase N n_g n * conj (delayGridPhase N n_g n')

theorem delayDiffPhase_def (N : ℕ) (n_g : ℤ) (n n' : Fin N) :
    delayDiffPhase N n_g n n' = delayGridPhase N n_g n * conj (delayGridPhase N n_g n') := by rfl

@[simp]
theorem delayDiffPhase_self (N : ℕ) (n_g : ℤ) (n : Fin N) :
    delayDiffPhase N n_g n n = 1 := by
  rw [delayDiffPhase_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_delayGridPhase]
  simp

/-- Doppler difference phase $t_v^*(m, m') = e^{-j 2\pi v (m - m') / M}$. -/
noncomputable def dopplerDiffPhase (M : ℕ) (v : ℤ) (m m' : Fin M) : ℂ :=
  dopplerGridPhase M v m * conj (dopplerGridPhase M v m')

theorem dopplerDiffPhase_def (M : ℕ) (v : ℤ) (m m' : Fin M) :
    dopplerDiffPhase M v m m' = dopplerGridPhase M v m * conj (dopplerGridPhase M v m') := by rfl

@[simp]
theorem dopplerDiffPhase_self (M : ℕ) (v : ℤ) (m : Fin M) :
    dopplerDiffPhase M v m m = 1 := by
  rw [dopplerDiffPhase_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_dopplerGridPhase]
  simp

/-- Single-antenna, single-target received OFDM signal
$Y_{n, m} = a X_{n, m} e^{j 2\pi n_0 n / N} e^{-j 2\pi v_0 m / M} + W_{n, m}$. -/
noncomputable def singleTargetReceived {N M : ℕ} (n₀ v₀ : ℤ)
    (a : ℂ) (X W : Fin N → Fin M → ℂ) (n : Fin N) (m : Fin M) : ℂ :=
  a * X n m * delayGridPhase N n₀ n * dopplerGridPhase M v₀ m + W n m

theorem singleTargetReceived_def {N M : ℕ} (n₀ v₀ : ℤ)
    (a : ℂ) (X W : Fin N → Fin M → ℂ) (n : Fin N) (m : Fin M) :
    singleTargetReceived n₀ v₀ a X W n m =
      a * X n m * delayGridPhase N n₀ n * dopplerGridPhase M v₀ m + W n m := by rfl

/-- At $(n_0, v_0) = (0, 0)$, the single-target received signal simplifies to
$Y_{n, m} = a X_{n, m} + W_{n, m}$. -/
theorem singleTargetReceived_zero {N M : ℕ}
    (a : ℂ) (X W : Fin N → Fin M → ℂ) (n : Fin N) (m : Fin M) :
    singleTargetReceived 0 0 a X W n m = a * X n m + W n m := by
  simp [singleTargetReceived_def, delayGridPhase_def, dopplerGridPhase_def]

/-- Reference signal $\bm{S} \in \mathbb{C}^{N \times M}$ with failed packet $m^*$ replaced by
$\bm{u} \in \mathbb{C}^N$ (`equ:def_Skm`). -/
def substitutedRef {N M : ℕ} (X : Fin N → Fin M → ℂ) (u : Fin N → ℂ) (m_star : Fin M)
    (n : Fin N) (m : Fin M) : ℂ :=
  if m = m_star then u n else X n m

theorem substitutedRef_def {N M : ℕ} (X : Fin N → Fin M → ℂ) (u : Fin N → ℂ) (m_star : Fin M)
    (n : Fin N) (m : Fin M) :
    substitutedRef X u m_star n m = if m = m_star then u n else X n m := by rfl

@[simp]
theorem substitutedRef_eq {N M : ℕ} (X : Fin N → Fin M → ℂ) (u : Fin N → ℂ) (m_star : Fin M)
    (n : Fin N) : substitutedRef X u m_star n m_star = u n := by
  simp [substitutedRef_def]

theorem substitutedRef_ne {N M : ℕ} (X : Fin N → Fin M → ℂ) (u : Fin N → ℂ) {m_star m : Fin M}
    (hm : m ≠ m_star) (n : Fin N) : substitutedRef X u m_star n m = X n m := by
  simp [substitutedRef_def, hm]

/-- Delay-Doppler matched filter output
$r_{n_g, v} = \sum_{m, n} Y_{n, m} S^*_{n, m} e^{j 2\pi n_g n / N} e^{-j 2\pi v m / M}$
(`equ:r_nv`). -/
noncomputable def matchedFilterOutput {N M : ℕ} (Y S : Fin N → Fin M → ℂ) (n_g v : ℤ) : ℂ :=
  ∑ m : Fin M, ∑ n : Fin N,
    Y n m * conj (S n m) * delayGridPhase N n_g n * dopplerGridPhase M v m

theorem matchedFilterOutput_def {N M : ℕ} (Y S : Fin N → Fin M → ℂ) (n_g v : ℤ) :
    matchedFilterOutput Y S n_g v =
      ∑ m : Fin M, ∑ n : Fin N,
        Y n m * conj (S n m) * delayGridPhase N n_g n * dopplerGridPhase M v m := by rfl

/-- Exact phase-shift reduction (`main.tex:1049`): for any single target at $(n_0, v_0)$, the
matched-filter output at $(n_g, v)$ coincides with the origin-target $(0, 0)$ matched-filter
output at $(n_g + n_0, v + v_0)$ for the unitarily phase-rotated noise matrix
$W'_{n, m} = W_{n, m} \overline{e^{j 2\pi n_0 n / N} e^{-j 2\pi v_0 m / M}}$. -/
theorem matchedFilterOutput_shift {N M : ℕ} (n₀ v₀ : ℤ)
    (a : ℂ) (X W S : Fin N → Fin M → ℂ) (n_g v : ℤ) :
    matchedFilterOutput (singleTargetReceived n₀ v₀ a X W) S n_g v =
      matchedFilterOutput
        (singleTargetReceived 0 0 a X
          (fun n m ↦ W n m * conj (delayGridPhase N n₀ n * dopplerGridPhase M v₀ m)))
        S (n_g + n₀) (v + v₀) := by
  rw [matchedFilterOutput_def, matchedFilterOutput_def]
  simp_rw [singleTargetReceived_zero]
  simp only [singleTargetReceived_def, delayGridPhase_add, dopplerGridPhase_add]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hd : delayGridPhase N n₀ n * conj (delayGridPhase N n₀ n) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_delayGridPhase]; simp
  have hv : dopplerGridPhase M v₀ m * conj (dopplerGridPhase M v₀ m) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_dopplerGridPhase]; simp
  rw [map_mul]
  calc (a * X n m * delayGridPhase N n₀ n * dopplerGridPhase M v₀ m + W n m) * conj (S n m) *
          delayGridPhase N n_g n * dopplerGridPhase M v m
      = a * X n m * conj (S n m) * (delayGridPhase N n_g n * delayGridPhase N n₀ n) *
          (dopplerGridPhase M v m * dopplerGridPhase M v₀ m) +
        W n m * (delayGridPhase N n₀ n * conj (delayGridPhase N n₀ n)) *
          (dopplerGridPhase M v₀ m * conj (dopplerGridPhase M v₀ m)) *
          conj (S n m) * delayGridPhase N n_g n * dopplerGridPhase M v m := by
          rw [hd, hv]; ring
    _ = (a * X n m + W n m * (conj (delayGridPhase N n₀ n) * conj (dopplerGridPhase M v₀ m))) *
          conj (S n m) * (delayGridPhase N n_g n * delayGridPhase N n₀ n) *
          (dopplerGridPhase M v m * dopplerGridPhase M v₀ m) := by ring

/-- Known-packet signal contribution to $r_{n_g, v}$ summing over $m \neq m^*$. -/
noncomputable def knownSignalSum {N M : ℕ} (a : ℂ) (X : Fin N → Fin M → ℂ) (m_star : Fin M)
    (n_g v : ℤ) : ℂ :=
  ∑ m ∈ Finset.univ.erase m_star, ∑ n : Fin N,
    a * ((‖X n m‖ ^ 2 : ℝ) : ℂ) * delayGridPhase N n_g n * dopplerGridPhase M v m

theorem knownSignalSum_def {N M : ℕ} (a : ℂ) (X : Fin N → Fin M → ℂ) (m_star : Fin M)
    (n_g v : ℤ) :
    knownSignalSum a X m_star n_g v =
      ∑ m ∈ Finset.univ.erase m_star, ∑ n : Fin N,
        a * ((‖X n m‖ ^ 2 : ℝ) : ℂ) * delayGridPhase N n_g n * dopplerGridPhase M v m := by rfl

/-- Known-packet signal power $O_{n_g, v} = |A_{n_g, v}|^2$ (independent of $\bm{u}$). -/
noncomputable def knownSignalPower {N M : ℕ} (a : ℂ) (X : Fin N → Fin M → ℂ) (m_star : Fin M)
    (n_g v : ℤ) : ℝ :=
  ‖knownSignalSum a X m_star n_g v‖ ^ 2

theorem knownSignalPower_def {N M : ℕ} (a : ℂ) (X : Fin N → Fin M → ℂ) (m_star : Fin M)
    (n_g v : ℤ) :
    knownSignalPower a X m_star n_g v = ‖knownSignalSum a X m_star n_g v‖ ^ 2 := by rfl

/-- Peak-to-sidelobe ratio (PSR) on the delay-Doppler grid centered at `peak`:
$\mathrm{PSR} = \mathbb{E}[|r_{\mathrm{peak}}|^2 - \sum_{p \neq \mathrm{peak}} |r_p|^2]$
(`equ:PSR`). -/
noncomputable def peakToSidelobeRatioAt {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (N_G : ℕ) (peak : ℤ × ℤ) (μ : Measure Ω) (Y S : Fin N → Fin M → Ω → ℂ) : ℝ :=
  ∫ ω, (‖matchedFilterOutput (fun n m ↦ Y n m ω) (fun n m ↦ S n m ω) peak.1 peak.2‖ ^ 2 -
    ∑ p ∈ (delayDopplerGrid N_G M).erase peak,
      ‖matchedFilterOutput (fun n m ↦ Y n m ω) (fun n m ↦ S n m ω) p.1 p.2‖ ^ 2) ∂μ

theorem peakToSidelobeRatioAt_def {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (N_G : ℕ) (peak : ℤ × ℤ) (μ : Measure Ω) (Y S : Fin N → Fin M → Ω → ℂ) :
    peakToSidelobeRatioAt N_G peak μ Y S =
      ∫ ω, (‖matchedFilterOutput (fun n m ↦ Y n m ω) (fun n m ↦ S n m ω) peak.1 peak.2‖ ^ 2 -
        ∑ p ∈ (delayDopplerGrid N_G M).erase peak,
          ‖matchedFilterOutput (fun n m ↦ Y n m ω) (fun n m ↦ S n m ω) p.1 p.2‖ ^ 2) ∂μ := by rfl

/-- Peak-to-sidelobe ratio (PSR) centered at $(0, 0)$ (`equ:PSR`). -/
noncomputable def peakToSidelobeRatio {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (N_G : ℕ) (μ : Measure Ω) (Y S : Fin N → Fin M → Ω → ℂ) : ℝ :=
  peakToSidelobeRatioAt N_G (0, 0) μ Y S

theorem peakToSidelobeRatio_def {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (N_G : ℕ) (μ : Measure Ω) (Y S : Fin N → Fin M → Ω → ℂ) :
    peakToSidelobeRatio N_G μ Y S = peakToSidelobeRatioAt N_G (0, 0) μ Y S := by rfl

/-! ### Exact algebraic decompositions (Appendix A Eqs. `equ:r_nv_square` and `equ:term1`) -/

private lemma complex_norm_sq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact (Complex.ofReal_re _).symm

private lemma norm_add_sq_complex (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + 2 * (z * conj w).re + ‖w‖ ^ 2 := by
  rw [complex_norm_sq_eq_re, map_add]
  have hexp : (z + w) * (conj z + conj w) =
      z * conj z + (z * conj w + conj (z * conj w)) + w * conj w := by
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, Complex.conj_re,
    ← complex_norm_sq_eq_re, ← complex_norm_sq_eq_re]
  ring

private lemma double_sum_mul_double_sum {α β γ δ : Type*}
    (s₁ : Finset α) (s₂ : Finset β) (t₁ : Finset γ) (t₂ : Finset δ)
    (f : α → β → ℂ) (g : γ → δ → ℂ) :
    (∑ a ∈ s₁, ∑ b ∈ s₂, f a b) * (∑ c ∈ t₁, ∑ d ∈ t₂, g c d) =
      ∑ a ∈ s₁, ∑ c ∈ t₁, ∑ b ∈ s₂, ∑ d ∈ t₂, f a b * g c d := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]

/-- Double-sum expansion of $O_{n_g, v}$ matching Eq. `equ:term1` (`main.tex:1107-1108`). -/
theorem knownSignalPower_eq_double_sum {N M : ℕ} (a : ℂ) (X : Fin N → Fin M → ℂ)
    (m_star : Fin M) (n_g v : ℤ) :
    knownSignalPower a X m_star n_g v =
      (∑ m ∈ Finset.univ.erase m_star, ∑ m' ∈ Finset.univ.erase m_star,
        ∑ n : Fin N, ∑ n' : Fin N,
          ((‖a‖ ^ 2 : ℝ) : ℂ) * ((‖X n m‖ ^ 2 : ℝ) : ℂ) * ((‖X n' m'‖ ^ 2 : ℝ) : ℂ) *
            delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m').re := by
  rw [knownSignalPower_def, complex_norm_sq_eq_re, knownSignalSum_def]
  simp_rw [map_sum]
  rw [double_sum_mul_double_sum]
  simp_rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦
    Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
  congr 1
  simp only [delayDiffPhase_def, dopplerDiffPhase_def, map_mul, Complex.conj_ofReal]
  have ha : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc (a * ((‖X n m‖ ^ 2 : ℝ) : ℂ) * delayGridPhase N n_g n * dopplerGridPhase M v m) *
        (conj a * ((‖X n' m'‖ ^ 2 : ℝ) : ℂ) * conj (delayGridPhase N n_g n') *
          conj (dopplerGridPhase M v m'))
      = (a * conj a) * ((‖X n m‖ ^ 2 : ℝ) : ℂ) * ((‖X n' m'‖ ^ 2 : ℝ) : ℂ) *
          (delayGridPhase N n_g n * conj (delayGridPhase N n_g n')) *
          (dopplerGridPhase M v m * conj (dopplerGridPhase M v m')) := by ring
    _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * ((‖X n m‖ ^ 2 : ℝ) : ℂ) * ((‖X n' m'‖ ^ 2 : ℝ) : ℂ) *
          (delayGridPhase N n_g n * conj (delayGridPhase N n_g n')) *
          (dopplerGridPhase M v m * conj (dopplerGridPhase M v m')) := by rw [ha]

/-- Exact signal-plus-noise decomposition of $|r_{n_g, v}|^2$ at $(n_0, v_0) = (0, 0)$
(Eq. `equ:r_nv_square`, with the corrected factor $a$ in the signal-noise cross term). -/
theorem matchedFilter_norm_sq_decomp {N M : ℕ}
    (a : ℂ) (X W S : Fin N → Fin M → ℂ) (n_g v : ℤ) :
    let Y := singleTargetReceived 0 0 a X W
    let sig := ∑ m : Fin M, ∑ n : Fin N,
      a * X n m * conj (S n m) * delayGridPhase N n_g n * dopplerGridPhase M v m
    ‖matchedFilterOutput Y S n_g v‖ ^ 2 =
      ‖sig‖ ^ 2 +
      2 * (∑ m : Fin M, ∑ m' : Fin M, ∑ n : Fin N, ∑ n' : Fin N,
        a * X n m * conj (S n m) * conj (W n' m') * S n' m' *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m').re +
      (∑ m : Fin M, ∑ m' : Fin M, ∑ n : Fin N, ∑ n' : Fin N,
        W n m * conj (S n m) * conj (W n' m') * S n' m' *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m').re := by
  intro Y sig
  let noise := ∑ m : Fin M, ∑ n : Fin N,
    W n m * conj (S n m) * delayGridPhase N n_g n * dopplerGridPhase M v m
  have hsplit : matchedFilterOutput Y S n_g v = sig + noise := by
    simp only [matchedFilterOutput_def, Y, singleTargetReceived_zero, sig, noise]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hsplit, norm_add_sq_complex]
  have hcross : sig * conj noise =
      ∑ m : Fin M, ∑ m' : Fin M, ∑ n : Fin N, ∑ n' : Fin N,
        a * X n m * conj (S n m) * conj (W n' m') * S n' m' *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m' := by
    simp only [sig, noise, map_sum]
    rw [double_sum_mul_double_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦
      Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
    simp only [delayDiffPhase_def, dopplerDiffPhase_def, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hnoise_sq : ‖noise‖ ^ 2 =
      (∑ m : Fin M, ∑ m' : Fin M, ∑ n : Fin N, ∑ n' : Fin N,
        W n m * conj (S n m) * conj (W n' m') * S n' m' *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m').re := by
    rw [complex_norm_sq_eq_re]
    congr 1
    simp only [noise, map_sum]
    rw [double_sum_mul_double_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦
      Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
    simp only [delayDiffPhase_def, dopplerDiffPhase_def, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [hcross, hnoise_sq]

/-- Exact decomposition of the signal-only squared magnitude into the known-packet power
$O_{n_g, v}$, the cross term with $m^*$, and the failed-packet term (Eq. `equ:term1`,
with the conjugate $\overline{u_n}$ from $S^*_{n, m^*}$). -/
theorem signal_norm_sq_decomp {N M : ℕ}
    (a : ℂ) (X : Fin N → Fin M → ℂ) (u : Fin N → ℂ) (m_star : Fin M) (n_g v : ℤ) :
    let S := substitutedRef X u m_star
    let sig := ∑ m : Fin M, ∑ n : Fin N,
      a * X n m * conj (S n m) * delayGridPhase N n_g n * dopplerGridPhase M v m
    ‖sig‖ ^ 2 =
      knownSignalPower a X m_star n_g v +
      2 * (∑ m ∈ Finset.univ.erase m_star, ∑ n : Fin N, ∑ n' : Fin N,
        ((‖a‖ ^ 2 : ℝ) : ℂ) * ((‖X n m‖ ^ 2 : ℝ) : ℂ) * conj (X n' m_star) * u n' *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m_star).re +
      ‖a‖ ^ 2 * ‖∑ n : Fin N, X n m_star * conj (u n) * delayGridPhase N n_g n‖ ^ 2 := by
  intro S sig
  let A := knownSignalSum a X m_star n_g v
  let B := ∑ n : Fin N,
    a * X n m_star * conj (u n) * delayGridPhase N n_g n * dopplerGridPhase M v m_star
  have hsig : sig = A + B := by
    have herase := Finset.sum_erase_add (Finset.univ : Finset (Fin M))
      (fun m ↦ ∑ n : Fin N,
        a * X n m * conj (S n m) * delayGridPhase N n_g n * dopplerGridPhase M v m)
      (Finset.mem_univ m_star)
    rw [show sig = _ from herase.symm]
    congr 1
    · simp only [A, knownSignalSum_def]
      refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      have hne : m ≠ m_star := (Finset.mem_erase.mp hm).1
      rw [show S n m = X n m from substitutedRef_ne X u hne n]
      have hXsq : X n m * conj (X n m) = ((‖X n m‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc a * X n m * conj (X n m) * delayGridPhase N n_g n * dopplerGridPhase M v m
          = a * (X n m * conj (X n m)) * delayGridPhase N n_g n * dopplerGridPhase M v m := by ring
        _ = a * ((‖X n m‖ ^ 2 : ℝ) : ℂ) * delayGridPhase N n_g n * dopplerGridPhase M v m := by
              rw [hXsq]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show S n m_star = u n from substitutedRef_eq X u m_star n]
  rw [hsig, norm_add_sq_complex, ← knownSignalPower_def]
  have hcross : A * conj B =
      ∑ m ∈ Finset.univ.erase m_star, ∑ n : Fin N, ∑ n' : Fin N,
        ((‖a‖ ^ 2 : ℝ) : ℂ) * ((‖X n m‖ ^ 2 : ℝ) : ℂ) * conj (X n' m_star) * u n' *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m_star := by
    simp only [A, B, knownSignalSum_def, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    simp only [delayDiffPhase_def, dopplerDiffPhase_def, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    have ha : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (a * ((‖X n m‖ ^ 2 : ℝ) : ℂ) * delayGridPhase N n_g n * dopplerGridPhase M v m) *
          (conj a * conj (X n' m_star) * u n' * conj (delayGridPhase N n_g n') *
            conj (dopplerGridPhase M v m_star))
        = (a * conj a) * ((‖X n m‖ ^ 2 : ℝ) : ℂ) * conj (X n' m_star) * u n' *
            (delayGridPhase N n_g n * conj (delayGridPhase N n_g n')) *
            (dopplerGridPhase M v m * conj (dopplerGridPhase M v m_star)) := by ring
      _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * ((‖X n m‖ ^ 2 : ℝ) : ℂ) * conj (X n' m_star) * u n' *
            (delayGridPhase N n_g n * conj (delayGridPhase N n_g n')) *
            (dopplerGridPhase M v m * conj (dopplerGridPhase M v m_star)) := by rw [ha]
  have hB : ‖B‖ ^ 2 =
      ‖a‖ ^ 2 * ‖∑ n : Fin N, X n m_star * conj (u n) * delayGridPhase N n_g n‖ ^ 2 := by
    have hBfac : B = (a * dopplerGridPhase M v m_star) *
        ∑ n : Fin N, X n m_star * conj (u n) * delayGridPhase N n_g n := by
      simp only [B, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hBfac, norm_mul, norm_mul, norm_dopplerGridPhase, mul_one, mul_pow]
  rw [hcross, hB]

end Papers.arxiv_2411_05531

end
