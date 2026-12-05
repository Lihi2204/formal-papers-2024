module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ticao Zhang, Dennis Hui, Mehrnaz Afshang,
   Mohammad Mozaffari, "Towards Green Communication: Soft Decoding Scheme for OOK Signals in
   Zero-Energy Devices", arXiv:2405.01785 (v1), https://arxiv.org/abs/2405.01785v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# System Model for Manchester-Coded Phase-Modulated OOK Transmission

This module formalizes Section II-A (`\subsection{System Model}`, Figure 1 `\label{fig:model}`) and
the phase-modulation envelope-invariance and interleaver/de-interleaver model from Section III of
Ticao Zhang, Dennis Hui, Mehrnaz Afshang, and Mohammad Mozaffari,
*Towards Green Communication: Soft Decoding Scheme for OOK Signals in Zero-Energy Devices*,
`arXiv:2405.01785v1`.

## Mathematical overview

1. **Half-period sample indexing**:
   - Each Manchester bit period of length $2T$ splits into its first $T$ samples (`firstHalfIdx`)
     and second $T$ samples (`secondHalfIdx`) via the canonical equivalence
     `halfPeriodEquiv T : Fin T ⊕ Fin T ≃ Fin (2 * T)`, yielding the product and sum decompositions
     `prod_bitPeriod` and `sum_bitPeriod`.
2. **Manchester encoding and $T$-sample time-domain oversampling**:
   - Each coded bit $b_i \in \mathrm{Bool}$ is Manchester encoded into a pair of half-period chips
     $(\bar{x}_{2i-1}, \bar{x}_{2i}) \in \{0, 1\}^2$ (`manchesterFirstChip`,
     `manchesterSecondChip`, `manchesterChipSeq`), where bit `true` (``1'') maps to the $1 \to 0$
     transition $(1, 0)$ and bit `false` (``0'') maps to the $0 \to 1$ transition $(0, 1)$,
     satisfying DC balance $\bar{x}_{2i-1} + \bar{x}_{2i} = 1$.
   - Filling each half-period chip with $T$ repeated samples gives the $2T$-sample per-bit waveform
     `manchesterBitWaveform` and the full $M \times 2T$ array `manchesterWaveform`.
3. **Phase-modulated OOK transmission, block-fading channel, and interleaving**:
   - Modulating with a phase sequence $\theta_i(t) \in \mathbb{R}$ gives the transmitted complex
     baseband signal $x_i(t) e^{j \theta_i(t)}$ (`phaseModulatedSignal`), which preserves the real
     OOK amplitude $\|x_i(t) e^{j \theta_i(t)}\| = x_i(t)$ (`norm_phaseModulatedSignal`,
     Section III-C).
   - Passing through a block fading channel $h_i \in \mathbb{C}$ with additive noise
     $n_i(t) \in \mathbb{C}$ produces $r_i(t) = h_i x_i(t) e^{j \theta_i(t)} + n_i(t)$
     (`receivedSignal`), while transmitter interleaving and receiver de-interleaving permute bit
     periods via `interleave` and `deinterleave`.

## Main declarations

* `Papers.arxiv_2405_01785.firstHalfIdx`, `Papers.arxiv_2405_01785.secondHalfIdx`,
  `Papers.arxiv_2405_01785.halfPeriodEquiv`, `Papers.arxiv_2405_01785.prod_bitPeriod`,
  `Papers.arxiv_2405_01785.sum_bitPeriod`: half-period indexing and $2T$-sample product/sum
  splittings.
* `Papers.arxiv_2405_01785.manchesterFirstChip`,
  `Papers.arxiv_2405_01785.manchesterSecondChip`,
  `Papers.arxiv_2405_01785.manchesterFirstChip_add_manchesterSecondChip`,
  `Papers.arxiv_2405_01785.manchesterChipSeq`,
  `Papers.arxiv_2405_01785.manchesterBitWaveform`,
  `Papers.arxiv_2405_01785.manchesterWaveform`: Manchester chip and $T$-oversampled time-domain
  encodings.
* `Papers.arxiv_2405_01785.phaseModulatedSignal`,
  `Papers.arxiv_2405_01785.norm_phaseModulatedSignal`,
  `Papers.arxiv_2405_01785.receivedSignal`,
  `Papers.arxiv_2405_01785.interleave`, `Papers.arxiv_2405_01785.deinterleave`:
  phase-modulated OOK baseband signal, envelope invariance, received block-fading channel signal,
  and interleaver/de-interleaver operations.

## Source correspondence

* `main.tex` (`arXiv:2405.01785v1`):
  - Section II-A, lines 157–179, Figure 1: all declarations in this module.
  - Section III-B, lines 444–448 and Section III-C, line 471: `interleave`, `deinterleave`,
    `norm_phaseModulatedSignal`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01785

open Complex

noncomputable section

/-! ### Half-Period Sample Indexing -/

/-- Embedding of the first-half sample index `t : Fin T` (corresponding to 1-indexed
$t \in \{1, \dots, T\}$) into the full Manchester bit period `Fin (2 * T)`. -/
def firstHalfIdx {T : ℕ} (t : Fin T) : Fin (2 * T) :=
  ⟨t.1, by omega⟩

/-- Embedding of the second-half sample index `t : Fin T` (corresponding to 1-indexed
$t \in \{T + 1, \dots, 2T\}$) into the full Manchester bit period `Fin (2 * T)`. -/
def secondHalfIdx {T : ℕ} (t : Fin T) : Fin (2 * T) :=
  ⟨T + t.1, by omega⟩

@[simp]
theorem coe_firstHalfIdx {T : ℕ} (t : Fin T) : (firstHalfIdx t : ℕ) = t.1 := rfl

@[simp]
theorem coe_secondHalfIdx {T : ℕ} (t : Fin T) : (secondHalfIdx t : ℕ) = T + t.1 := rfl

theorem firstHalfIdx_val_lt {T : ℕ} (t : Fin T) : (firstHalfIdx t).1 < T := t.2

theorem le_secondHalfIdx_val {T : ℕ} (t : Fin T) : T ≤ (secondHalfIdx t).1 :=
  Nat.le_add_right T t.1

/-- Canonical decomposition of a $2T$-sample Manchester bit period into its first $T$ samples and
second $T$ samples. -/
def halfPeriodEquiv (T : ℕ) : Fin T ⊕ Fin T ≃ Fin (2 * T) where
  toFun := Sum.elim firstHalfIdx secondHalfIdx
  invFun s :=
    if h : s.1 < T then
      Sum.inl ⟨s.1, h⟩
    else
      Sum.inr ⟨s.1 - T, by omega⟩
  left_inv x := by
    rcases x with t | t
    · simp [firstHalfIdx, t.2]
    · have h : ¬ T + t.1 < T := by omega
      simp [secondHalfIdx, h]
  right_inv s := by
    dsimp only
    split_ifs with h
    · ext; rfl
    · ext; dsimp [secondHalfIdx]; omega

@[simp]
theorem halfPeriodEquiv_inl {T : ℕ} (t : Fin T) :
    halfPeriodEquiv T (Sum.inl t) = firstHalfIdx t := rfl

@[simp]
theorem halfPeriodEquiv_inr {T : ℕ} (t : Fin T) :
    halfPeriodEquiv T (Sum.inr t) = secondHalfIdx t := rfl

/-- Product over a $2T$-sample Manchester bit period splits into the product over the first $T$
samples and the product over the second $T$ samples. -/
theorem prod_bitPeriod {T : ℕ} {M : Type*} [CommMonoid M] (f : Fin (2 * T) → M) :
    ∏ s : Fin (2 * T), f s =
      (∏ t : Fin T, f (firstHalfIdx t)) * (∏ t : Fin T, f (secondHalfIdx t)) := by
  rw [← (halfPeriodEquiv T).prod_comp, Fintype.prod_sum_type]
  rfl

/-- Sum over a $2T$-sample Manchester bit period splits into the sum over the first $T$ samples and
the sum over the second $T$ samples. -/
theorem sum_bitPeriod {T : ℕ} {A : Type*} [AddCommMonoid A] (f : Fin (2 * T) → A) :
    ∑ s : Fin (2 * T), f s =
      (∑ t : Fin T, f (firstHalfIdx t)) + (∑ t : Fin T, f (secondHalfIdx t)) := by
  rw [← (halfPeriodEquiv T).sum_comp, Fintype.sum_sum_type]
  rfl

/-! ### Manchester Encoding, Oversampling, and Phase-Modulated OOK Channel Model -/

/-- First half-period Manchester chip $\bar{x}_{2i-1} \in \{0, 1\}$ for a coded bit `b : Bool`:
bit `true` (``1'') is represented by the $1 \to 0$ transition, so its first chip is `1`. -/
def manchesterFirstChip (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Second half-period Manchester chip $\bar{x}_{2i} \in \{0, 1\}$ for a coded bit `b : Bool`:
bit `true` (``1'') is represented by the $1 \to 0$ transition, so its second chip is `0`, whereas
bit `false` (``0'') has second chip `1`. -/
def manchesterSecondChip (b : Bool) : ℝ :=
  if b then 0 else 1

@[simp]
theorem manchesterFirstChip_true : manchesterFirstChip true = 1 := rfl

@[simp]
theorem manchesterFirstChip_false : manchesterFirstChip false = 0 := rfl

@[simp]
theorem manchesterSecondChip_true : manchesterSecondChip true = 0 := rfl

@[simp]
theorem manchesterSecondChip_false : manchesterSecondChip false = 1 := rfl

/-- Manchester DC-balance identity: for every bit `b : Bool`, the two half-period Manchester chips
sum to `1`. -/
theorem manchesterFirstChip_add_manchesterSecondChip (b : Bool) :
    manchesterFirstChip b + manchesterSecondChip b = 1 := by
  cases b <;> norm_num

theorem manchesterFirstChip_nonneg (b : Bool) : 0 ≤ manchesterFirstChip b := by
  cases b <;> norm_num

theorem manchesterSecondChip_nonneg (b : Bool) : 0 ≤ manchesterSecondChip b := by
  cases b <;> norm_num

/-- Length-$2M$ Manchester-encoded chip sequence $\bar{\mathbf{x}} \in \mathbb{R}^{2M}$ associated
to a length-$M$ coded bit sequence $\mathbf{b} : \mathrm{Fin}\; M \to \mathrm{Bool}$. -/
def manchesterChipSeq {M : ℕ} (b : Fin M → Bool) (k : Fin (2 * M)) : ℝ :=
  if k.1 % 2 = 0 then
    manchesterFirstChip (b ⟨k.1 / 2, by omega⟩)
  else
    manchesterSecondChip (b ⟨k.1 / 2, by omega⟩)

@[simp]
theorem manchesterChipSeq_even {M : ℕ} (b : Fin M → Bool) (i : Fin M) :
    manchesterChipSeq b ⟨2 * i.1, by omega⟩ = manchesterFirstChip (b i) := by
  have hdiv : 2 * i.1 / 2 = i.1 := Nat.mul_div_right i.1 two_pos
  have hmod : 2 * i.1 % 2 = 0 := Nat.mul_mod_right 2 i.1
  simp [manchesterChipSeq, hdiv, hmod]

@[simp]
theorem manchesterChipSeq_odd {M : ℕ} (b : Fin M → Bool) (i : Fin M) :
    manchesterChipSeq b ⟨2 * i.1 + 1, by omega⟩ = manchesterSecondChip (b i) := by
  have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
  have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
  simp [manchesterChipSeq, hdiv, hmod]

/-- Single-bit $2T$-oversampled Manchester waveform $x_i(t) \in \{0, 1\}$ for
$t \in \mathrm{Fin}\; (2T)$: the first $T$ samples repeat `manchesterFirstChip b` and the second
$T$ samples repeat `manchesterSecondChip b`. -/
def manchesterBitWaveform {T : ℕ} (b : Bool) (s : Fin (2 * T)) : ℝ :=
  if s.1 < T then manchesterFirstChip b else manchesterSecondChip b

@[simp]
theorem manchesterBitWaveform_firstHalfIdx {T : ℕ} (b : Bool) (t : Fin T) :
    manchesterBitWaveform b (firstHalfIdx t) = manchesterFirstChip b := by
  simp [manchesterBitWaveform, t.2]

@[simp]
theorem manchesterBitWaveform_secondHalfIdx {T : ℕ} (b : Bool) (t : Fin T) :
    manchesterBitWaveform b (secondHalfIdx t) = manchesterSecondChip b := by
  have h : ¬ T + t.1 < T := by omega
  simp [manchesterBitWaveform, h]

theorem manchesterBitWaveform_nonneg {T : ℕ} (b : Bool) (s : Fin (2 * T)) :
    0 ≤ manchesterBitWaveform b s := by
  unfold manchesterBitWaveform
  split_ifs
  · exact manchesterFirstChip_nonneg b
  · exact manchesterSecondChip_nonneg b

/-- Full $M \times 2T$ time-domain Manchester-encoded OOK sample array $x_i(t)$ for a coded bit
sequence `b : Fin M → Bool`. -/
def manchesterWaveform {M T : ℕ} (b : Fin M → Bool) (i : Fin M) (s : Fin (2 * T)) : ℝ :=
  manchesterBitWaveform (b i) s

@[simp]
theorem manchesterWaveform_apply {M T : ℕ} (b : Fin M → Bool) (i : Fin M) (s : Fin (2 * T)) :
    manchesterWaveform b i s = manchesterBitWaveform (b i) s := rfl

/-- Phase-modulated transmitted complex baseband OOK sample
$x_i(t) e^{j \theta_i(t)} \in \mathbb{C}$ (Section II-A, line 170). -/
def phaseModulatedSignal {M T : ℕ} (b : Fin M → Bool) (θ : Fin M → Fin (2 * T) → ℝ)
    (i : Fin M) (s : Fin (2 * T)) : ℂ :=
  (manchesterWaveform b i s : ℂ) * Complex.exp ((θ i s : ℂ) * Complex.I)

theorem phaseModulatedSignal_apply {M T : ℕ} (b : Fin M → Bool) (θ : Fin M → Fin (2 * T) → ℝ)
    (i : Fin M) (s : Fin (2 * T)) :
    phaseModulatedSignal b θ i s =
      (manchesterWaveform b i s : ℂ) * Complex.exp ((θ i s : ℂ) * Complex.I) := rfl

/-- Modulating the OOK waveform with an arbitrary phase sequence $\theta_i(t)$ preserves the signal
envelope $\|x_i(t) e^{j \theta_i(t)}\| = x_i(t)$ (Section II-A, line 169 and Section III-C,
line 471). -/
@[simp]
theorem norm_phaseModulatedSignal {M T : ℕ} (b : Fin M → Bool) (θ : Fin M → Fin (2 * T) → ℝ)
    (i : Fin M) (s : Fin (2 * T)) :
    ‖phaseModulatedSignal b θ i s‖ = manchesterWaveform b i s := by
  rw [phaseModulatedSignal, manchesterWaveform, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (manchesterBitWaveform_nonneg (b i) s)]

/-- Received complex baseband sample $r_i(t) = h_i x_i(t) e^{j \theta_i(t)} + n_i(t)$ over a block
fading channel $h_i \in \mathbb{C}$ with additive complex noise $n_i(t) \in \mathbb{C}$
(Section II-A, line 171). -/
def receivedSignal {M T : ℕ} (h : Fin M → ℂ) (b : Fin M → Bool)
    (θ : Fin M → Fin (2 * T) → ℝ) (n : Fin M → Fin (2 * T) → ℂ)
    (i : Fin M) (s : Fin (2 * T)) : ℂ :=
  h i * phaseModulatedSignal b θ i s + n i s

@[simp]
theorem receivedSignal_apply {M T : ℕ} (h : Fin M → ℂ) (b : Fin M → Bool)
    (θ : Fin M → Fin (2 * T) → ℝ) (n : Fin M → Fin (2 * T) → ℂ)
    (i : Fin M) (s : Fin (2 * T)) :
    receivedSignal h b θ n i s = h i * phaseModulatedSignal b θ i s + n i s := rfl

/-- Transmitter interleaver action permuting an $M$-element sequence by
$\mathrm{perm} \in \mathrm{Equiv.Perm}\; (\mathrm{Fin}\; M)$ (Figure 1 `\label{fig:model}` and
Section III-B). -/
def interleave {M : ℕ} {α : Type*} (perm : Equiv.Perm (Fin M)) (v : Fin M → α) : Fin M → α :=
  v ∘ perm

@[simp]
theorem interleave_apply {M : ℕ} {α : Type*} (perm : Equiv.Perm (Fin M)) (v : Fin M → α)
    (i : Fin M) :
    interleave perm v i = v (perm i) := rfl

/-- Receiver de-interleaver action inverting the interleaver permutation
$\mathrm{perm} \in \mathrm{Equiv.Perm}\; (\mathrm{Fin}\; M)$ (Figure 1 `\label{fig:model}` and
Section III-B). -/
def deinterleave {M : ℕ} {α : Type*} (perm : Equiv.Perm (Fin M)) (v : Fin M → α) : Fin M → α :=
  v ∘ perm.symm

@[simp]
theorem deinterleave_apply {M : ℕ} {α : Type*} (perm : Equiv.Perm (Fin M)) (v : Fin M → α)
    (i : Fin M) :
    deinterleave perm v i = v (perm.symm i) := rfl

@[simp]
theorem deinterleave_interleave {M : ℕ} {α : Type*} (perm : Equiv.Perm (Fin M)) (v : Fin M → α) :
    deinterleave perm (interleave perm v) = v := by
  ext i
  simp

@[simp]
theorem interleave_deinterleave {M : ℕ} {α : Type*} (perm : Equiv.Perm (Fin M)) (v : Fin M → α) :
    interleave perm (deinterleave perm v) = v := by
  ext i
  simp

end

end Papers.arxiv_2405_01785
