module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Mach, Zdenek Becvar, Mohammadsaleh
   Nikooroo, "Multi-hop Relaying with Mixed Half and Full Duplex Relays for Offloading to MEC",
   arXiv:2401.06908 (v1), https://arxiv.org/abs/2401.06908v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# System Model and General Resource Allocation Formulation

This module formalizes Section II (communication, relaying, and computing models) and
Section III (general multi-hop resource allocation problem) of Pavel Mach, Zdenek Becvar, and
Mohammadsaleh Nikooroo, *"Multi-hop Relaying with Mixed Half and Full Duplex Relays for Offloading
to MEC"* (`arXiv:2401.06908v1`).

## Main declarations

* `Papers.arxiv_2401_06908.shannonCapacity`: Shannon capacity $C_n^{hd}$ and $C_n^{fd_o}$ on a
  single hop with noise spectral density $\sigma$ and background interference $I_b$.
* `Papers.arxiv_2401_06908.shannonCapacity_eq_div_iff` and
  `Papers.arxiv_2401_06908.div_le_shannonCapacity_iff`: exact inversion of Shannon capacity for
  transmission power $p_n$ in terms of hop delay $t_n$.
* `Papers.arxiv_2401_06908.hdHopDelay`, `Papers.arxiv_2401_06908.hdTotalDelay`,
  `Papers.arxiv_2401_06908.hopEnergy`, and `Papers.arxiv_2401_06908.totalEnergy`: half-duplex
  per-hop and total communication delay and energy consumption.
* `Papers.arxiv_2401_06908.fdOrthoDelay`: full-duplex orthogonal-bandwidth communication delay.
* `Papers.arxiv_2401_06908.fdSharedCapacity₁`, `Papers.arxiv_2401_06908.fdSharedCapacity₂`,
  and `Papers.arxiv_2401_06908.fdSharedDelay`: full-duplex shared-bandwidth capacities with
  self-interference and cross-hop interference, and communication delay.
* `Papers.arxiv_2401_06908.mecComputeDelay`: multi-access edge computing (MEC) processing delay.
* `Papers.arxiv_2401_06908.IsGeneralFeasible` and
  `Papers.arxiv_2401_06908.convex_isGeneralFeasible`: general $N$-hop resource allocation
  constraint set and its convexity.

## Source correspondence

Read against `Offloading_relaying_CR2.tex` (`arXiv:2401.06908v1`):
* `\label{II}` (`\label{IIa}`, lines 151–236):
  - Eq. (1) `\label{C1_HD}` (lines 171–174): `shannonCapacity`
  - Eq. (2) `\label{t_HD}` (lines 178–181): `hdHopDelay`, `hdTotalDelay`
  - Eq. (3) `\label{E_HD}` (lines 185–188): `hopEnergy`, `totalEnergy`
  - Eq. (4) `\label{t_FD1}` (lines 196–199): `fdOrthoDelay`
  - Eq. (5) `\label{E_FD1}` (lines 203–206): `totalEnergy`
  - Eqs. (6)–(7) `\label{C1_FD2}`, `\label{C2_FD2}` (lines 210–217):
    `fdSharedCapacity₁`, `fdSharedCapacity₂`
  - Eqs. (8)–(9) `\label{t_FD2}`, `\label{E_FD2}` (lines 221–229): `fdSharedDelay`, `totalEnergy`
  - Eq. (10) `\label{Eq9}` (lines 232–235): `mecComputeDelay`
* `\label{III}` (lines 237–254):
  - Eq. (11) `\label{P0}` (lines 239–253): `IsGeneralFeasible`, `convex_isGeneralFeasible`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2401_06908

/-! ### Half-duplex communication, delay, and energy -/

/-- Shannon link capacity $C_n^{hd} = b_n \log_2\bigl(1 + \frac{p_n g_n}{b_n(\sigma + I_b)}\bigr)$
at a hop with bandwidth $b_n$, transmit power $p_n$, channel gain $g_n$, noise spectral density
$\sigma$, and background interference $I_b$. -/
def shannonCapacity (σ I_b b p g : ℝ) : ℝ :=
  b * Real.logb 2 (1 + p * g / (b * (σ + I_b)))

/-- Definitional unfolding of `shannonCapacity`. -/
theorem shannonCapacity_def (σ I_b b p g : ℝ) :
    shannonCapacity σ I_b b p g = b * Real.logb 2 (1 + p * g / (b * (σ + I_b))) := rfl

/-- At zero transmit power, the Shannon capacity vanishes. -/
@[simp] theorem shannonCapacity_zero_power (σ I_b b g : ℝ) :
    shannonCapacity σ I_b b 0 g = 0 := by
  simp [shannonCapacity_def]

/-- Positivity of `shannonCapacity` for positive bandwidth, power, channel gain, and total
noise-plus-interference density. -/
theorem shannonCapacity_pos {σ I_b b p g : ℝ}
    (hN : 0 < σ + I_b) (hb : 0 < b) (hp : 0 < p) (hg : 0 < g) :
    0 < shannonCapacity σ I_b b p g := by
  rw [shannonCapacity_def]
  have hsnr : 0 < p * g / (b * (σ + I_b)) := div_pos (mul_pos hp hg) (mul_pos hb hN)
  exact mul_pos hb (Real.logb_pos (by norm_num) (by linarith))

/-- Exact power inversion for Shannon capacity: for positive parameters and $p_n \ge 0$,
$C_n^{hd} = D / t_n$ if and only if
$p_n = \frac{b_n(\sigma + I_b)}{g_n}\bigl(2^{D/(t_n b_n)} - 1\bigr)$. -/
theorem shannonCapacity_eq_div_iff {σ I_b D b p g t : ℝ}
    (hN : 0 < σ + I_b) (hb : 0 < b) (hg : 0 < g) (ht : 0 < t) (hp0 : 0 ≤ p) :
    shannonCapacity σ I_b b p g = D / t ↔
      p = (b * (σ + I_b) / g) * ((2 : ℝ) ^ (D / (t * b)) - 1) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hg0 : g ≠ 0 := hg.ne'
  have hN0 : σ + I_b ≠ 0 := hN.ne'
  have hpos : 0 < 1 + p * g / (b * (σ + I_b)) := by
    have : 0 ≤ p * g / (b * (σ + I_b)) := by positivity
    linarith
  rw [shannonCapacity_def]
  have hmul : b * Real.logb 2 (1 + p * g / (b * (σ + I_b))) = D / t ↔
      Real.logb 2 (1 + p * g / (b * (σ + I_b))) = D / (t * b) := by
    have ht0 : t ≠ 0 := ht.ne'
    constructor <;> intro h <;> field_simp [hb0, ht0] at h ⊢ <;> linarith
  rw [hmul]
  constructor
  · intro h
    have hrpow : (2 : ℝ) ^ (D / (t * b)) = 1 + p * g / (b * (σ + I_b)) := by
      rw [← h, Real.rpow_logb (by norm_num) (by norm_num) hpos]
    have h1 : (2 : ℝ) ^ (D / (t * b)) - 1 = p * g / (b * (σ + I_b)) := by linarith
    field_simp [hb0, hg0, hN0] at h1 ⊢
    linarith
  · intro hp
    have h1 : 1 + p * g / (b * (σ + I_b)) = (2 : ℝ) ^ (D / (t * b)) := by
      rw [hp]
      field_simp [hb0, hg0, hN0]
      ring
    rw [h1, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Rate-feasibility inequality for Shannon capacity: for positive parameters and $p_n \ge 0$,
$D / t_n \le C_n^{hd}$ if and only if
$p_n \ge \frac{b_n(\sigma + I_b)}{g_n}\bigl(2^{D/(t_n b_n)} - 1\bigr)$. -/
theorem div_le_shannonCapacity_iff {σ I_b D b p g t : ℝ}
    (hN : 0 < σ + I_b) (hb : 0 < b) (hg : 0 < g) (ht : 0 < t) (hp0 : 0 ≤ p) :
    D / t ≤ shannonCapacity σ I_b b p g ↔
      (b * (σ + I_b) / g) * ((2 : ℝ) ^ (D / (t * b)) - 1) ≤ p := by
  have hbN : 0 < b * (σ + I_b) := mul_pos hb hN
  have hpos : 0 < 1 + p * g / (b * (σ + I_b)) := by
    have : 0 ≤ p * g / (b * (σ + I_b)) := by positivity
    linarith
  rw [shannonCapacity_def, div_le_iff₀ ht, mul_comm b, mul_assoc,
    ← div_le_iff₀ (mul_pos hb ht), mul_comm b t]
  constructor
  · intro h
    have hrpow : (2 : ℝ) ^ (D / (t * b)) ≤ 1 + p * g / (b * (σ + I_b)) := by
      calc (2 : ℝ) ^ (D / (t * b))
          ≤ (2 : ℝ) ^ Real.logb 2 (1 + p * g / (b * (σ + I_b))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h
        _ = 1 + p * g / (b * (σ + I_b)) :=
            Real.rpow_logb (by norm_num) (by norm_num) hpos
    have hsub : (2 : ℝ) ^ (D / (t * b)) - 1 ≤ p * g / (b * (σ + I_b)) := by linarith
    rw [le_div_iff₀ hbN] at hsub
    rw [div_mul_eq_mul_div, div_le_iff₀ hg]
    linarith
  · intro hp
    have hsub : (2 : ℝ) ^ (D / (t * b)) - 1 ≤ p * g / (b * (σ + I_b)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hg] at hp
      rw [le_div_iff₀ hbN]
      linarith
    have hrpow : (2 : ℝ) ^ (D / (t * b)) ≤ 1 + p * g / (b * (σ + I_b)) := by linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hrpow
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog

/-- Single-hop transmission delay $t_n^{hd} = D / C_n^{hd}$ for task size $D$ and capacity $C_n$. -/
def hdHopDelay (D C : ℝ) : ℝ := D / C

/-- Definitional unfolding of `hdHopDelay`. -/
theorem hdHopDelay_def (D C : ℝ) : hdHopDelay D C = D / C := rfl

/-- Total half-duplex communication delay $t^{hd} = D \sum_n \frac{1}{C_n^{hd}}$ over $N$ hops. -/
def hdTotalDelay {n : ℕ} (D : ℝ) (C : Fin n → ℝ) : ℝ :=
  D * ∑ i : Fin n, (1 / C i)

/-- Decomposition of `hdTotalDelay` into the sum of individual hop delays $D / C_n$. -/
theorem hdTotalDelay_eq_sum {n : ℕ} (D : ℝ) (C : Fin n → ℝ) :
    hdTotalDelay D C = ∑ i : Fin n, hdHopDelay D (C i) := by
  simp [hdTotalDelay, hdHopDelay, Finset.mul_sum, div_eq_mul_inv]

/-- Transmission energy $E_n = t_n p_n$ consumed on a hop with duration $t_n$ and power $p_n$. -/
def hopEnergy (t p : ℝ) : ℝ := t * p

/-- Definitional unfolding of `hopEnergy`. -/
theorem hopEnergy_def (t p : ℝ) : hopEnergy t p = t * p := rfl

/-- Sum transmission energy $E = \sum_n t_n p_n$ over $N$ hops. -/
def totalEnergy {n : ℕ} (t p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, hopEnergy (t i) (p i)

/-- Definitional unfolding of `totalEnergy`. -/
theorem totalEnergy_def {n : ℕ} (t p : Fin n → ℝ) :
    totalEnergy t p = ∑ i : Fin n, t i * p i := rfl

/-! ### Full-duplex orthogonal-bandwidth and shared-bandwidth models -/

/-- Communication delay $t^{fd_o} = \max(D / C_1^{fd_o}, D / C_2^{fd_o})$ in full-duplex
orthogonal-bandwidth relaying (neglecting relay processing delay $\epsilon$). -/
def fdOrthoDelay (D C₁ C₂ : ℝ) : ℝ :=
  max (D / C₁) (D / C₂)

/-- Definitional unfolding of `fdOrthoDelay`. -/
theorem fdOrthoDelay_def (D C₁ C₂ : ℝ) :
    fdOrthoDelay D C₁ C₂ = max (D / C₁) (D / C₂) := rfl

/-- First-hop Shannon capacity in full-duplex shared-bandwidth relaying with self-interference
$p_2 g_{1,1}$:
$C_1^{fd_s} = b_1 \log_2\bigl(1 + \frac{p_1 g_1}{b_1(\sigma + I_b) + p_2 g_{1,1}}\bigr)$. -/
def fdSharedCapacity₁ (σ I_b b₁ p₁ g₁ p₂ g₁₁ : ℝ) : ℝ :=
  b₁ * Real.logb 2 (1 + p₁ * g₁ / (b₁ * (σ + I_b) + p₂ * g₁₁))

/-- Second-hop Shannon capacity in full-duplex shared-bandwidth relaying with cross-hop
interference $p_1 g_{1,2}$:
$C_2^{fd_s} = b_2 \log_2\bigl(1 + \frac{p_2 g_2}{b_2(\sigma + I_b) + p_1 g_{1,2}}\bigr)$. -/
def fdSharedCapacity₂ (σ I_b b₂ p₂ g₂ p₁ g₁₂ : ℝ) : ℝ :=
  b₂ * Real.logb 2 (1 + p₂ * g₂ / (b₂ * (σ + I_b) + p₁ * g₁₂))

/-- When self-interference vanishes ($g_{1,1} = 0$), `fdSharedCapacity₁` reduces to
`shannonCapacity`. -/
@[simp] theorem fdSharedCapacity₁_zero_si (σ I_b b₁ p₁ g₁ p₂ : ℝ) :
    fdSharedCapacity₁ σ I_b b₁ p₁ g₁ p₂ 0 = shannonCapacity σ I_b b₁ p₁ g₁ := by
  simp [fdSharedCapacity₁, shannonCapacity]

/-- When cross-hop interference vanishes ($g_{1,2} = 0$), `fdSharedCapacity₂` reduces to
`shannonCapacity`. -/
@[simp] theorem fdSharedCapacity₂_zero_ci (σ I_b b₂ p₂ g₂ p₁ : ℝ) :
    fdSharedCapacity₂ σ I_b b₂ p₂ g₂ p₁ 0 = shannonCapacity σ I_b b₂ p₂ g₂ := by
  simp [fdSharedCapacity₂, shannonCapacity]

/-- Communication delay $t^{fd_s} = \max(D / C_1^{fd_s}, D / C_2^{fd_s})$ in full-duplex
shared-bandwidth relaying. -/
def fdSharedDelay (D C₁ C₂ : ℝ) : ℝ :=
  max (D / C₁) (D / C₂)

/-- Definitional unfolding of `fdSharedDelay`. -/
theorem fdSharedDelay_def (D C₁ C₂ : ℝ) :
    fdSharedDelay D C₁ C₂ = max (D / C₁) (D / C₂) := rfl

/-! ### MEC computing delay and general problem constraints -/

/-- MEC server computing delay $t^{cp} = c D / F_M$ for task size $D$, computation intensity $c$
(CPU cycles per bit), and MEC CPU frequency $F_M$ (cycles per second). -/
def mecComputeDelay (c D F_M : ℝ) : ℝ := c * D / F_M

/-- Definitional unfolding of `mecComputeDelay`. -/
theorem mecComputeDelay_def (c D F_M : ℝ) :
    mecComputeDelay c D F_M = c * D / F_M := rfl

/-- Positivity of `mecComputeDelay` for positive $c, D, F_M$. -/
theorem mecComputeDelay_pos {c D F_M : ℝ} (hc : 0 < c) (hD : 0 < D) (hF : 0 < F_M) :
    0 < mecComputeDelay c D F_M :=
  div_pos (mul_pos hc hD) hF

/-- General $N$-hop resource allocation constraint predicate for problem `(P0)`:
(a) $\sum_{i} t_i \le T_{\max} - t^{cp}$,
(b) $t_i > 0$ for all $i$,
(c) $0 \le p_i \le P_{\max}$ for all $i$, and
(d) $0 < b_i \le B_{\max}$ for all $i$. -/
def IsGeneralFeasible {n : ℕ} (T_max t_cp P_max B_max : ℝ) (t p b : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, t i ≤ T_max - t_cp) ∧
  (∀ i : Fin n, 0 < t i) ∧
  (∀ i : Fin n, 0 ≤ p i ∧ p i ≤ P_max) ∧
  (∀ i : Fin n, 0 < b i ∧ b i ≤ B_max)

/-- Convexity of the general $N$-hop constraint set `(P0)` in the decision triple
$(\boldsymbol{\mathcal{T}}, \boldsymbol{\mathcal{P}}, \boldsymbol{\mathcal{B}})$. -/
theorem convex_isGeneralFeasible {n : ℕ} (T_max t_cp P_max B_max : ℝ) :
    Convex ℝ {x : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) |
      IsGeneralFeasible T_max t_cp P_max B_max x.1 x.2.1 x.2.2} := by
  rintro ⟨t₁, p₁, b₁⟩ ⟨ht1_sum, ht1_pos, hp1, hb1⟩
    ⟨t₂, p₂, b₂⟩ ⟨ht2_sum, ht2_pos, hp2, hb2⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ i, t₁ i + b * ∑ i, t₂ i
        ≤ a * (T_max - t_cp) + b * (T_max - t_cp) :=
          add_le_add (mul_le_mul_of_nonneg_left ht1_sum ha) (mul_le_mul_of_nonneg_left ht2_sum hb)
      _ = (a + b) * (T_max - t_cp) := by ring
      _ = T_max - t_cp := by rw [hab, one_mul]
  · intro i
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      simp [hab, ht2_pos i]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (ht1_pos i)) (mul_nonneg hb (ht2_pos i).le)
  · intro i
    refine ⟨add_nonneg (mul_nonneg ha (hp1 i).1) (mul_nonneg hb (hp2 i).1), ?_⟩
    calc a * p₁ i + b * p₂ i
        ≤ a * P_max + b * P_max :=
          add_le_add (mul_le_mul_of_nonneg_left (hp1 i).2 ha)
            (mul_le_mul_of_nonneg_left (hp2 i).2 hb)
      _ = (a + b) * P_max := by ring
      _ = P_max := by rw [hab, one_mul]
  · intro i
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab
        simp [hab, (hb2 i).1]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hb1 i).1) (mul_nonneg hb (hb2 i).1.le)
    · calc a * b₁ i + b * b₂ i
          ≤ a * B_max + b * B_max :=
            add_le_add (mul_le_mul_of_nonneg_left (hb1 i).2 ha)
              (mul_le_mul_of_nonneg_left (hb2 i).2 hb)
        _ = (a + b) * B_max := by ring
        _ = B_max := by rw [hab, one_mul]

end Papers.arxiv_2401_06908
