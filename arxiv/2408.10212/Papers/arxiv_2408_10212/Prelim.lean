module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Narendra Kumar, Lok Nath Kannaujiya, and Amit K. Verma, "Uniform Haar Wavelet Solutions for
Fractional Regular beta-Singular BVPs Modeling Human Head Heat Conduction under Febrifuge Effects",
arXiv:2408.10212 (v1), https://arxiv.org/abs/2408.10212. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.FractionalIntegral
public import PaperLib.Analysis.FractionalCalculus.CaputoInversion
public import Mathlib.Data.Matrix.Basic

/-!
# Preliminaries: Uniform Haar Wavelets, Fractional Calculus, and Integration Matrices

Formalizes Section 2 of Kumar, Kannaujiya, and Verma (`arXiv:2408.10212v1`):

- Uniform Haar wavelets $h_\varrho(t)$ on $[0, 1)$, breakpoint functions
  $\Upsilon_1(\varrho), \Upsilon_2(\varrho), \Upsilon_3(\varrho)$, integer-order integrals
  $\mathcal{P}_{v, \varrho}(t)$, collocation grid points $\tilde{\eta}_{cl}$, and collocation
  points $\eta_{cl}$ (`\label{P3_2.1_uniform}`, `\eqref{collocation}`), together with exact
  bridging to `MeasureTheory.haar1D` and `MeasureTheory.haar1DFinset`.
- Fractional calculus preliminaries: Riemann–Liouville power rule,
  Caputo derivative of a constant, and Caputo–Volterra inversion.
- Closed-form fractional integrals $p_{\upsilon, \varrho}(t) = I_{0^+}^\upsilon h_\varrho(t)$
  (`\eqref{P3_2_2}`, `\eqref{P3_2_3}`), the Haar collocation matrix $H$, and the fractional
  integration matrix $P_\upsilon$.

## Main declarations

- `Papers.arxiv_2408_10212.haarM`, `Papers.arxiv_2408_10212.haarStep`,
  `Papers.arxiv_2408_10212.haarLevel`, `Papers.arxiv_2408_10212.haarShift`,
  `Papers.arxiv_2408_10212.upsilon1`, `Papers.arxiv_2408_10212.upsilon2`,
  `Papers.arxiv_2408_10212.upsilon3`, `Papers.arxiv_2408_10212.uniformHaar`,
  `Papers.arxiv_2408_10212.uniformHaar_eq_haar1D`
- `Papers.arxiv_2408_10212.haarPolyIntegral`,
  `Papers.arxiv_2408_10212.haarPolyIntegral_eq_riemannLiouvilleIntegral`
- `Papers.arxiv_2408_10212.gridPoint`, `Papers.arxiv_2408_10212.collocationPoint`,
  `Papers.arxiv_2408_10212.collocationPoint_mem_Ioo`,
  `Papers.arxiv_2408_10212.collocationPoint_notMem_haar1DJumps`
- `Papers.arxiv_2408_10212.rlIntegral_rpow`,
  `Papers.arxiv_2408_10212.caputoDeriv_const_eq_zero`,
  `Papers.arxiv_2408_10212.rlIntegral_caputoDeriv_within`,
  `Papers.arxiv_2408_10212.rlIntegral_caputoDeriv_of_taylor_remainder`
- `Papers.arxiv_2408_10212.fracIntHaar`,
  `Papers.arxiv_2408_10212.fracIntHaar_eq_riemannLiouvilleIntegral`,
  `Papers.arxiv_2408_10212.haarMatrix`, `Papers.arxiv_2408_10212.fracIntMatrix`

## Source correspondence

- `LN3.tex`:
  - Section 2.1 (`\label{P3_2.1_uniform}`, `\eqref{collocation}`)
  - Section 2.2
  - Section 2.3 (`\eqref{P3_2_2}`, `\eqref{P3_2_3}`)

## Formalization Notes

None for Section 2 (we make the standard implicit domain $t \in [0, 1]$ for `\eqref{P3_2_2}` and
$\nu > -1$, $\gamma + \nu > 0$, $\tau \ge 0$ in `\label{P3_lemma2_1}` explicit).
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2408_10212

/-! ### Section 2.1: Uniform Haar Wavelets and Collocation Points -/

/-- The dyadic resolution parameter $M = 2^J$. -/
@[expose] def haarM (J : ℕ) : ℕ := 2 ^ J

theorem haarM_def (J : ℕ) : haarM J = 2 ^ J := rfl

@[simp] theorem haarM_pos (J : ℕ) : 0 < haarM J := pow_pos (by decide) J

/-- The uniform grid step $\Delta t = \frac{1}{2 M}$ on $[0, 1]$. -/
noncomputable def haarStep (J : ℕ) : ℝ := 1 / (2 * (haarM J : ℝ))

theorem haarStep_def (J : ℕ) : haarStep J = 1 / (2 * (haarM J : ℝ)) := by rw [haarStep]

theorem haarStep_pos (J : ℕ) : 0 < haarStep J := by
  have hM : (0 : ℝ) < haarM J := by exact_mod_cast haarM_pos J
  rw [haarStep_def]; positivity

/-- For wavelet index $\varrho > 1$, the resolution level $j = \lfloor \log_2(\varrho - 1) \rfloor$.
-/
def haarLevel (ϱ : ℕ) : ℕ := Nat.log 2 (ϱ - 1)

theorem haarLevel_def (ϱ : ℕ) : haarLevel ϱ = Nat.log 2 (ϱ - 1) := by rw [haarLevel]

/-- For wavelet index $\varrho > 1$, the dilation parameter $m = 2^j$. -/
def haarDil (ϱ : ℕ) : ℕ := 2 ^ haarLevel ϱ

theorem haarDil_def (ϱ : ℕ) : haarDil ϱ = 2 ^ haarLevel ϱ := by rw [haarDil]

/-- For wavelet index $\varrho > 1$, the translation parameter $k = \varrho - 1 - 2^j$. -/
def haarShift (ϱ : ℕ) : ℕ := ϱ - 1 - haarDil ϱ

theorem haarShift_def (ϱ : ℕ) : haarShift ϱ = ϱ - 1 - haarDil ϱ := by rw [haarShift]

theorem haarDil_pos (ϱ : ℕ) : 0 < haarDil ϱ := pow_pos (by decide) _

/-- Decomposition of wavelet index $\varrho > 1$ into dilation $m = 2^j$ and shift $k < m$
satisfying $\varrho = m + k + 1$. -/
theorem haarIndex_decomp {ϱ : ℕ} (hϱ : 1 < ϱ) :
    ϱ = haarDil ϱ + haarShift ϱ + 1 ∧ haarShift ϱ < haarDil ϱ := by
  have hsub : 1 ≤ ϱ - 1 := by omega
  have hne : ϱ - 1 ≠ 0 := by omega
  have hlog_le : 2 ^ Nat.log 2 (ϱ - 1) ≤ ϱ - 1 := Nat.pow_log_le_self 2 hne
  have hlog_lt : ϱ - 1 < 2 ^ (Nat.log 2 (ϱ - 1) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ'] at hlog_lt
  rw [← haarLevel_def] at hlog_le hlog_lt
  rw [← haarDil_def] at hlog_le hlog_lt
  rw [haarShift_def]
  omega

/-- For $1 < \varrho \le 2 M$ with $M = 2^J$, the wavelet level satisfies `haarLevel ϱ ≤ J`. -/
theorem haarLevel_le_of_le {J ϱ : ℕ} (hϱ1 : 1 < ϱ) (hϱ2 : ϱ ≤ 2 * haarM J) :
    haarLevel ϱ ≤ J := by
  have hsub : ϱ - 1 < 2 ^ (J + 1) := by
    rw [haarM_def] at hϱ2; rw [pow_succ']; omega
  have hle : 2 ^ haarLevel ϱ ≤ ϱ - 1 := by
    rw [haarLevel_def]; exact Nat.pow_log_le_self 2 (by omega)
  have hpow : 2 ^ haarLevel ϱ < 2 ^ (J + 1) := lt_of_le_of_lt hle hsub
  have hlt : haarLevel ϱ < J + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

@[simp] theorem haarLevel_of_pair {j k : ℕ} (hk : k < 2 ^ j) :
    haarLevel (2 ^ j + k + 1) = j := by
  rw [haarLevel_def, show 2 ^ j + k + 1 - 1 = 2 ^ j + k by omega]
  exact Nat.log_eq_iff (Or.inr (by omega)) |>.mpr ⟨by omega, by rw [pow_succ']; omega⟩

@[simp] theorem haarShift_of_pair {j k : ℕ} (hk : k < 2 ^ j) :
    haarShift (2 ^ j + k + 1) = k := by
  rw [haarShift_def, haarDil_def, haarLevel_of_pair hk]; omega

/-- Left breakpoint $\Upsilon_1(\varrho) = 2 k (M / m) \Delta t$ (with $\Upsilon_1(1) = 0$). -/
noncomputable def upsilon1 (J ϱ : ℕ) : ℝ :=
  if ϱ ≤ 1 then 0 else (2 * (haarShift ϱ : ℝ)) * ((haarM J : ℝ) / (haarDil ϱ : ℝ)) * haarStep J

theorem upsilon1_def (J ϱ : ℕ) :
    upsilon1 J ϱ = if ϱ ≤ 1 then 0
      else (2 * (haarShift ϱ : ℝ)) * ((haarM J : ℝ) / (haarDil ϱ : ℝ)) * haarStep J := by
  rw [upsilon1]

/-- Midpoint breakpoint $\Upsilon_2(\varrho) = (2 k + 1) (M / m) \Delta t$
(with $\Upsilon_2(1) = 1$). -/
noncomputable def upsilon2 (J ϱ : ℕ) : ℝ :=
  if ϱ ≤ 1 then 1
  else (2 * (haarShift ϱ : ℝ) + 1) * ((haarM J : ℝ) / (haarDil ϱ : ℝ)) * haarStep J

theorem upsilon2_def (J ϱ : ℕ) :
    upsilon2 J ϱ = if ϱ ≤ 1 then 1
      else (2 * (haarShift ϱ : ℝ) + 1) * ((haarM J : ℝ) / (haarDil ϱ : ℝ)) * haarStep J := by
  rw [upsilon2]

/-- Right breakpoint $\Upsilon_3(\varrho) = 2 (k + 1) (M / m) \Delta t$
(with $\Upsilon_3(1) = 1$). -/
noncomputable def upsilon3 (J ϱ : ℕ) : ℝ :=
  if ϱ ≤ 1 then 1
  else (2 * ((haarShift ϱ : ℝ) + 1)) * ((haarM J : ℝ) / (haarDil ϱ : ℝ)) * haarStep J

theorem upsilon3_def (J ϱ : ℕ) :
    upsilon3 J ϱ = if ϱ ≤ 1 then 1
      else (2 * ((haarShift ϱ : ℝ) + 1)) * ((haarM J : ℝ) / (haarDil ϱ : ℝ)) * haarStep J := by
  rw [upsilon3]

@[simp] theorem upsilon1_one (J : ℕ) : upsilon1 J 1 = 0 := by rw [upsilon1_def]; simp

@[simp] theorem upsilon2_one (J : ℕ) : upsilon2 J 1 = 1 := by rw [upsilon2_def]; simp

@[simp] theorem upsilon3_one (J : ℕ) : upsilon3 J 1 = 1 := by rw [upsilon3_def]; simp

theorem upsilon1_eq {J ϱ : ℕ} (hϱ : 1 < ϱ) :
    upsilon1 J ϱ = (2 * (haarShift ϱ : ℝ)) * (2 : ℝ) ^ (-((haarLevel ϱ : ℤ) + 1)) := by
  have hnot : ¬ ϱ ≤ 1 := by omega
  have hM : (haarM J : ℝ) ≠ 0 := by exact_mod_cast (haarM_pos J).ne'
  have hm : (haarDil ϱ : ℝ) ≠ 0 := by exact_mod_cast (haarDil_pos ϱ).ne'
  rw [upsilon1_def, ite_eq_right (fun h ↦ (hnot h).elim), haarStep_def, haarDil_def]
  push_cast
  rw [zpow_neg, zpow_add₀ two_ne_zero, zpow_natCast, zpow_one, mul_inv]
  field_simp [hM, hm]

theorem upsilon2_eq {J ϱ : ℕ} (hϱ : 1 < ϱ) :
    upsilon2 J ϱ = (2 * (haarShift ϱ : ℝ) + 1) * (2 : ℝ) ^ (-((haarLevel ϱ : ℤ) + 1)) := by
  have hnot : ¬ ϱ ≤ 1 := by omega
  have hM : (haarM J : ℝ) ≠ 0 := by exact_mod_cast (haarM_pos J).ne'
  have hm : (haarDil ϱ : ℝ) ≠ 0 := by exact_mod_cast (haarDil_pos ϱ).ne'
  rw [upsilon2_def, ite_eq_right (fun h ↦ (hnot h).elim), haarStep_def, haarDil_def]
  push_cast
  rw [zpow_neg, zpow_add₀ two_ne_zero, zpow_natCast, zpow_one, mul_inv]
  field_simp [hM, hm]

theorem upsilon3_eq {J ϱ : ℕ} (hϱ : 1 < ϱ) :
    upsilon3 J ϱ = (2 * (haarShift ϱ : ℝ) + 2) * (2 : ℝ) ^ (-((haarLevel ϱ : ℤ) + 1)) := by
  have hnot : ¬ ϱ ≤ 1 := by omega
  have hM : (haarM J : ℝ) ≠ 0 := by exact_mod_cast (haarM_pos J).ne'
  have hm : (haarDil ϱ : ℝ) ≠ 0 := by exact_mod_cast (haarDil_pos ϱ).ne'
  rw [upsilon3_def]; simp only [hnot, ↓reduceIte, haarStep_def, haarDil_def]
  push_cast
  rw [zpow_neg, zpow_add₀ two_ne_zero, zpow_natCast, zpow_one, mul_inv]
  field_simp [hM, hm]

/-- Ordering of breakpoints for $\varrho > 1$:
$0 \le \Upsilon_1(\varrho) < \Upsilon_2(\varrho) < \Upsilon_3(\varrho) \le 1$. -/
theorem upsilon_ordered {J ϱ : ℕ} (hϱ : 1 < ϱ) :
    0 ≤ upsilon1 J ϱ ∧ upsilon1 J ϱ < upsilon2 J ϱ ∧
      upsilon2 J ϱ < upsilon3 J ϱ ∧ upsilon3 J ϱ ≤ 1 := by
  have hstep : (0 : ℝ) < (2 : ℝ) ^ (-((haarLevel ϱ : ℤ) + 1)) := zpow_pos two_pos _
  have hlt := (haarIndex_decomp hϱ).2
  have hk_le : 2 * (haarShift ϱ : ℝ) + 2 ≤ 2 * (haarDil ϱ : ℝ) := by
    exact_mod_cast (show 2 * haarShift ϱ + 2 ≤ 2 * haarDil ϱ by omega)
  have hpow : (2 * (haarDil ϱ : ℝ)) * (2 : ℝ) ^ (-((haarLevel ϱ : ℤ) + 1)) = 1 := by
    rw [haarDil_def, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_add₀ two_ne_zero, zpow_natCast,
      zpow_one, mul_inv]
    field_simp
  rw [upsilon1_eq hϱ, upsilon2_eq hϱ, upsilon3_eq hϱ]
  refine ⟨mul_nonneg (by positivity) hstep.le, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · calc (2 * (haarShift ϱ : ℝ) + 2) * (2 : ℝ) ^ (-((haarLevel ϱ : ℤ) + 1))
        ≤ (2 * (haarDil ϱ : ℝ)) * (2 : ℝ) ^ (-((haarLevel ϱ : ℤ) + 1)) := by gcongr
      _ = 1 := hpow

/-- The uniform Haar wavelet function $h_\varrho(t)$ on $[0, 1)$, returning the constant wavelet
$\mathbf{1}_{[0, 1)}$ for $\varrho \le 1$ (with the primary indexing $\varrho \ge 1$) and the signed
step wavelet supported on $[\Upsilon_1(\varrho), \Upsilon_3(\varrho))$ for $\varrho > 1$. -/
noncomputable def uniformHaar (J ϱ : ℕ) (t : ℝ) : ℝ :=
  if ϱ ≤ 1 then
    if 0 ≤ t ∧ t < 1 then 1 else 0
  else
    if upsilon1 J ϱ ≤ t ∧ t < upsilon2 J ϱ then 1
    else if upsilon2 J ϱ ≤ t ∧ t < upsilon3 J ϱ then -1
    else 0

theorem uniformHaar_def (J ϱ : ℕ) (t : ℝ) :
    uniformHaar J ϱ t =
      if ϱ ≤ 1 then
        if 0 ≤ t ∧ t < 1 then 1 else 0
      else
        if upsilon1 J ϱ ≤ t ∧ t < upsilon2 J ϱ then 1
        else if upsilon2 J ϱ ≤ t ∧ t < upsilon3 J ϱ then -1
        else 0 := by
  rw [uniformHaar]

theorem uniformHaar_one (J : ℕ) (t : ℝ) :
    uniformHaar J 1 t = (Set.Ico (0 : ℝ) 1).indicator 1 t := by
  rw [uniformHaar_def]; simp only [le_rfl, ↓reduceIte]
  by_cases ht : t ∈ Set.Ico (0 : ℝ) 1
  · simp [Set.mem_Ico.mp ht, ht]
  · have ht' : ¬ (0 ≤ t ∧ t < 1) := ht
    simp [ht', ht]

theorem uniformHaar_one_eq_haar1D (J : ℕ) (t : ℝ) :
    uniformHaar J 1 t = haar1D 0 0 t := by
  rw [uniformHaar_one, haar1D_zero]

/-- For $\varrho > 1$, `uniformHaar J ϱ` coincides with `haar1D (haarLevel ϱ + 1) (haarShift ϱ)`.
-/
theorem uniformHaar_eq_haar1D {J ϱ : ℕ} (hϱ : 1 < ϱ) (t : ℝ) :
    uniformHaar J ϱ t = haar1D (haarLevel ϱ + 1) (haarShift ϱ) t := by
  have hnot : ¬ ϱ ≤ 1 := by omega
  have hI1 : dyadicInterval1D ((haarLevel ϱ : ℤ) + 1) (2 * (haarShift ϱ : ℤ)) =
      Set.Ico (upsilon1 J ϱ) (upsilon2 J ϱ) := by
    rw [dyadicInterval1D_def, upsilon1_eq hϱ, upsilon2_eq hϱ]; push_cast; rfl
  have hI2 : dyadicInterval1D ((haarLevel ϱ : ℤ) + 1) (2 * (haarShift ϱ : ℤ) + 1) =
      Set.Ico (upsilon2 J ϱ) (upsilon3 J ϱ) := by
    rw [dyadicInterval1D_def, upsilon2_eq hϱ, upsilon3_eq hϱ]; push_cast; congr 1; ring
  rw [uniformHaar_def]; simp only [hnot, ↓reduceIte]
  rw [haar1D_succ, hI1, hI2]
  by_cases h1 : t ∈ Set.Ico (upsilon1 J ϱ) (upsilon2 J ϱ)
  · have h2 : t ∉ Set.Ico (upsilon2 J ϱ) (upsilon3 J ϱ) := fun h ↦ by linarith [h1.2, h.1]
    simp [Set.mem_Ico.mp h1, h1, h2]
  · by_cases h2 : t ∈ Set.Ico (upsilon2 J ϱ) (upsilon3 J ϱ)
    · have h1' : ¬ (upsilon1 J ϱ ≤ t ∧ t < upsilon2 J ϱ) := h1
      simp [Set.mem_Ico.mp h2, h1', h1, h2]
    · have h1' : ¬ (upsilon1 J ϱ ≤ t ∧ t < upsilon2 J ϱ) := h1
      have h2' : ¬ (upsilon2 J ϱ ≤ t ∧ t < upsilon3 J ϱ) := h2
      simp [h1', h2', h1, h2]

/-- Map from paper index $\varrho \in \{1, \dots, 2 M\}$ to 1D Haar pair $(s, p)$. -/
def toHaar1DPair (ϱ : ℕ) : ℕ × ℕ :=
  if ϱ ≤ 1 then (0, 0) else (haarLevel ϱ + 1, haarShift ϱ)

theorem toHaar1DPair_def (ϱ : ℕ) :
    toHaar1DPair ϱ = if ϱ ≤ 1 then (0, 0) else (haarLevel ϱ + 1, haarShift ϱ) := by
  rw [toHaar1DPair]

@[simp] theorem haarLevel_two : haarLevel 2 = 0 := by
  rw [haarLevel_def]; decide

@[simp] theorem haarShift_two : haarShift 2 = 0 := by
  rw [haarShift_def, haarDil_def, haarLevel_two]; decide

@[simp] theorem toHaar1DPair_one : toHaar1DPair 1 = (0, 0) := by
  rw [toHaar1DPair_def]; decide

@[simp] theorem toHaar1DPair_two : toHaar1DPair 2 = (1, 0) := by
  rw [toHaar1DPair_def]; simp

/-- Inverse map from 1D Haar pair $(s, p)$ to paper index $\varrho \ge 1$. -/
def ofHaar1DPair : ℕ × ℕ → ℕ
  | (0, _) => 1
  | (s + 1, p) => 2 ^ s + p + 1

@[simp] theorem ofHaar1DPair_zero (p : ℕ) : ofHaar1DPair (0, p) = 1 := by
  rw [ofHaar1DPair]

@[simp] theorem ofHaar1DPair_succ (s p : ℕ) : ofHaar1DPair (s + 1, p) = 2 ^ s + p + 1 := by
  rw [ofHaar1DPair]

/-- Left-inverse property `toHaar1DPair (ofHaar1DPair q) = q` for pairs `q ∈ haar1DFinset (J + 1)`.
-/
theorem toHaar1DPair_ofHaar1DPair {J : ℕ} {q : ℕ × ℕ} (hq : q ∈ haar1DFinset (J + 1)) :
    toHaar1DPair (ofHaar1DPair q) = q := by
  rw [mem_haar1DFinset_iff] at hq
  rcases q with ⟨s, p⟩
  cases s with
  | zero =>
    rw [haarPosBound_zero] at hq
    have hp : p = 0 := by omega
    subst hp; simp [ofHaar1DPair_zero, toHaar1DPair_one]
  | succ s =>
    rw [haarPosBound_succ] at hq
    have hgt : ¬ 2 ^ s + p + 1 ≤ 1 := by
      have : 1 ≤ 2 ^ s := Nat.one_le_two_pow; omega
    rw [ofHaar1DPair_succ, toHaar1DPair_def]; simp only [hgt, ↓reduceIte]
    rw [haarLevel_of_pair hq.2, haarShift_of_pair hq.2]

/-- Right-inverse property `ofHaar1DPair (toHaar1DPair ϱ) = ϱ` for $\varrho \ge 1$. -/
theorem ofHaar1DPair_toHaar1DPair {ϱ : ℕ} (hϱ : 1 ≤ ϱ) :
    ofHaar1DPair (toHaar1DPair ϱ) = ϱ := by
  by_cases h1 : ϱ ≤ 1
  · have : ϱ = 1 := by omega
    subst this; simp [toHaar1DPair_one, ofHaar1DPair_zero]
  · have hlt : 1 < ϱ := by omega
    rw [toHaar1DPair_def]; simp only [h1, ↓reduceIte, ofHaar1DPair_succ]
    exact (haarIndex_decomp hlt).1.symm

/-- For every $\varrho \le 2 M$, `toHaar1DPair ϱ` lies in `haar1DFinset (J + 1)`. -/
theorem toHaar1DPair_mem_haar1DFinset {J ϱ : ℕ} (hϱ2 : ϱ ≤ 2 * haarM J) :
    toHaar1DPair ϱ ∈ haar1DFinset (J + 1) := by
  rw [mem_haar1DFinset_iff]
  by_cases h1 : ϱ ≤ 1
  · rw [toHaar1DPair_def]; simp [h1, haarPosBound_zero]
  · have hlt : 1 < ϱ := by omega
    rw [toHaar1DPair_def]; simp only [h1, ↓reduceIte, haarPosBound_succ]
    exact ⟨Nat.succ_le_succ (haarLevel_le_of_le hlt hϱ2), (haarIndex_decomp hlt).2⟩

/-- Any pair `q ∈ haar1DFinset (J + 1)` maps under `ofHaar1DPair` into `{1, ..., 2 * haarM J}`. -/
theorem ofHaar1DPair_mem_Icc {J : ℕ} {q : ℕ × ℕ} (hq : q ∈ haar1DFinset (J + 1)) :
    1 ≤ ofHaar1DPair q ∧ ofHaar1DPair q ≤ 2 * haarM J := by
  rw [mem_haar1DFinset_iff] at hq
  rcases q with ⟨s, p⟩
  cases s with
  | zero =>
    rw [ofHaar1DPair_zero]
    exact ⟨le_rfl, by have := haarM_pos J; omega⟩
  | succ s =>
    rw [haarPosBound_succ] at hq
    rw [ofHaar1DPair_succ, haarM_def]
    have hs : s ≤ J := by omega
    have h2 : 2 ^ s ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) hs
    omega

/-- Equivalence between `Fin (2 * haarM J)` (indexing $\varrho = i + 1 \in \{1, \dots, 2 M\}$)
and `haar1DFinset (J + 1)`. -/
def haarIdxEquivFinset (J : ℕ) : Fin (2 * haarM J) ≃ haar1DFinset (J + 1) where
  toFun i := ⟨toHaar1DPair (i.1 + 1), toHaar1DPair_mem_haar1DFinset (by omega)⟩
  invFun q := ⟨ofHaar1DPair q.1 - 1, by
    have hmem := ofHaar1DPair_mem_Icc q.2
    omega⟩
  left_inv i := by
    ext; dsimp only
    rw [ofHaar1DPair_toHaar1DPair (by omega)]
    omega
  right_inv q := by
    ext1; dsimp only
    have hmem := ofHaar1DPair_mem_Icc q.2
    rw [Nat.sub_add_cancel hmem.1, toHaar1DPair_ofHaar1DPair q.2]

@[simp] theorem haarIdxEquivFinset_apply (J : ℕ) (i : Fin (2 * haarM J)) :
    (haarIdxEquivFinset J i).1 = toHaar1DPair (i.1 + 1) := by
  dsimp [haarIdxEquivFinset]

@[simp] theorem haarIdxEquivFinset_symm_apply (J : ℕ) (q : haar1DFinset (J + 1)) :
    ((haarIdxEquivFinset J).symm q).1 = ofHaar1DPair q.1 - 1 := by
  dsimp [haarIdxEquivFinset]

/-- Unified identification of `uniformHaar J ϱ` with `haar1D` at `toHaar1DPair ϱ` for all
$\varrho \ge 1$. -/
theorem uniformHaar_eq_haar1D_toPair {J ϱ : ℕ} (hϱ : 1 ≤ ϱ) (t : ℝ) :
    uniformHaar J ϱ t = haar1D (toHaar1DPair ϱ).1 (toHaar1DPair ϱ).2 t := by
  by_cases h1 : ϱ ≤ 1
  · have hϱ1 : ϱ = 1 := by omega
    subst hϱ1; simpa [toHaar1DPair_one] using uniformHaar_one_eq_haar1D J t
  · have hlt : 1 < ϱ := by omega
    rw [toHaar1DPair_def]; simp only [h1, ↓reduceIte]
    exact uniformHaar_eq_haar1D hlt t

/-- Reindexing a sum over `Fin (2 * haarM J)` to a sum over `haar1DFinset (J + 1)`. -/
theorem sum_toHaar1DPair_eq_sum_haar1DFinset (J : ℕ) (F : ℕ × ℕ → ℝ) :
    ∑ i : Fin (2 * haarM J), F (toHaar1DPair (i.1 + 1)) =
      ∑ q ∈ haar1DFinset (J + 1), F q := by
  calc ∑ i : Fin (2 * haarM J), F (toHaar1DPair (i.1 + 1))
      = ∑ q : haar1DFinset (J + 1), F q.1 :=
        Fintype.sum_equiv (haarIdxEquivFinset J)
          (fun i ↦ F (toHaar1DPair (i.1 + 1))) (fun q ↦ F q.1)
          (fun i ↦ by rw [haarIdxEquivFinset_apply])
    _ = ∑ q ∈ haar1DFinset (J + 1), F q := Finset.sum_coe_sort (haar1DFinset (J + 1)) F

/-- Integer-order integral $\mathcal{P}_{v, \varrho}(t)$ of the uniform Haar wavelet
taking $t^v / v!$ for $\varrho \le 1$ and the four-region piecewise polynomial for $\varrho > 1$.
-/
noncomputable def haarPolyIntegral (J v ϱ : ℕ) (t : ℝ) : ℝ :=
  if ϱ ≤ 1 then
    t ^ v / (v.factorial : ℝ)
  else
    if t < upsilon1 J ϱ then 0
    else if t ≤ upsilon2 J ϱ then (t - upsilon1 J ϱ) ^ v / (v.factorial : ℝ)
    else if t ≤ upsilon3 J ϱ then
      ((t - upsilon1 J ϱ) ^ v - 2 * (t - upsilon2 J ϱ) ^ v) / (v.factorial : ℝ)
    else
      ((t - upsilon1 J ϱ) ^ v - 2 * (t - upsilon2 J ϱ) ^ v +
        (t - upsilon3 J ϱ) ^ v) / (v.factorial : ℝ)

theorem haarPolyIntegral_def (J v ϱ : ℕ) (t : ℝ) :
    haarPolyIntegral J v ϱ t =
      if ϱ ≤ 1 then
        t ^ v / (v.factorial : ℝ)
      else
        if t < upsilon1 J ϱ then 0
        else if t ≤ upsilon2 J ϱ then (t - upsilon1 J ϱ) ^ v / (v.factorial : ℝ)
        else if t ≤ upsilon3 J ϱ then
          ((t - upsilon1 J ϱ) ^ v - 2 * (t - upsilon2 J ϱ) ^ v) / (v.factorial : ℝ)
        else
          ((t - upsilon1 J ϱ) ^ v - 2 * (t - upsilon2 J ϱ) ^ v +
            (t - upsilon3 J ϱ) ^ v) / (v.factorial : ℝ) := by
  rw [haarPolyIntegral]

/-- Equivalence of $\mathcal{P}_{v, \varrho}(t)$ with the Riemann–Liouville integral
$I_{0^+}^v h_\varrho(t)$ on $[0, 1]$ for $v \ge 1$ and $\varrho \ge 1$. -/
theorem haarPolyIntegral_eq_riemannLiouvilleIntegral {J v ϱ : ℕ} (hv : 1 ≤ v) (hϱ : 1 ≤ ϱ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    haarPolyIntegral J v ϱ t = riemannLiouvilleIntegral (v : ℝ) 0 (uniformHaar J ϱ) t := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hG : Real.Gamma ((v : ℝ) + 1) = (v.factorial : ℝ) := by
    rw [Real.Gamma_nat_eq_factorial]
  by_cases h1 : ϱ ≤ 1
  · have hϱ1 : ϱ = 1 := by omega
    subst hϱ1
    have hcongr : uniformHaar J 1 = haar1D 0 0 := funext (uniformHaar_one_eq_haar1D J)
    rw [haarPolyIntegral_def]; simp only [le_rfl, ↓reduceIte]
    rw [hcongr, riemannLiouvilleIntegral_haar1D_zero_of_mem_Icc hvpos 0 ht, Real.rpow_natCast, hG]
  · have hlt : 1 < ϱ := by omega
    have hcongr : uniformHaar J ϱ = haar1D (haarLevel ϱ + 1) (haarShift ϱ) :=
      funext (uniformHaar_eq_haar1D hlt)
    rw [hcongr, haarPolyIntegral_def]; simp only [h1, ↓reduceIte]
    rw [upsilon1_eq hlt, upsilon2_eq hlt, upsilon3_eq hlt]
    by_cases ht1 : t < (2 * (haarShift ϱ : ℝ)) * (2 : ℝ) ^ (-((haarLevel ϱ : ℤ) + 1))
    · simp only [ht1, ↓reduceIte]
      rw [riemannLiouvilleIntegral_haar1D_succ_of_le_left hvpos _ _ ht1.le]
    · push Not at ht1
      simp only [not_lt.mpr ht1, ↓reduceIte]
      by_cases ht2 : t ≤ (2 * (haarShift ϱ : ℝ) + 1) * (2 : ℝ) ^ (-((haarLevel ϱ : ℤ) + 1))
      · simp only [ht2, ↓reduceIte]
        rw [riemannLiouvilleIntegral_haar1D_succ_of_mem_left hvpos _ _ ht1 ht2,
          Real.rpow_natCast, hG]
      · push Not at ht2
        simp only [not_le.mpr ht2, ↓reduceIte]
        by_cases ht3 : t ≤ (2 * (haarShift ϱ : ℝ) + 2) * (2 : ℝ) ^ (-((haarLevel ϱ : ℤ) + 1))
        · simp only [ht3, ↓reduceIte]
          rw [riemannLiouvilleIntegral_haar1D_succ_of_mem_right hvpos _ _ ht2.le ht3,
            Real.rpow_natCast, Real.rpow_natCast, hG]
        · push Not at ht3
          simp only [not_le.mpr ht3, ↓reduceIte]
          rw [riemannLiouvilleIntegral_haar1D_succ_of_ge_right hvpos _ _ ht3.le,
            Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, hG]

/-- Uniform grid points $\tilde{\eta}_{cl} = cl \cdot \Delta t$ for $cl = 0, \dots, 2 M$. -/
noncomputable def gridPoint (J cl : ℕ) : ℝ := (cl : ℝ) * haarStep J

theorem gridPoint_def (J cl : ℕ) : gridPoint J cl = (cl : ℝ) * haarStep J := by rw [gridPoint]

/-- Collocation points $\eta_{cl} = \frac{\tilde{\eta}_{cl - 1} + \tilde{\eta}_{cl}}{2}$
for $cl = 1, \dots, 2 M$. -/
noncomputable def collocationPoint (J cl : ℕ) : ℝ :=
  (gridPoint J (cl - 1) + gridPoint J cl) / 2

theorem collocationPoint_def (J cl : ℕ) :
    collocationPoint J cl = (gridPoint J (cl - 1) + gridPoint J cl) / 2 := by
  rw [collocationPoint]

/-- Closed-form midpoint formula $\eta_{cl} = \frac{2 \cdot cl - 1}{4 M}$ for $cl \ge 1$. -/
theorem collocationPoint_eq {J cl : ℕ} (hcl : 1 ≤ cl) :
    collocationPoint J cl = (2 * (cl : ℝ) - 1) / (4 * (haarM J : ℝ)) := by
  rw [collocationPoint_def, gridPoint_def, gridPoint_def, haarStep_def, Nat.cast_sub hcl,
    Nat.cast_one]
  have hM : (haarM J : ℝ) ≠ 0 := by exact_mod_cast (haarM_pos J).ne'
  field_simp [hM]
  ring

/-- Every collocation point $\eta_{cl}$ with $1 \le cl \le 2 M$ lies in the open unit interval
$(0, 1)$. -/
theorem collocationPoint_mem_Ioo {J cl : ℕ} (hcl1 : 1 ≤ cl) (hcl2 : cl ≤ 2 * haarM J) :
    collocationPoint J cl ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [collocationPoint_eq hcl1]
  have hM : (0 : ℝ) < haarM J := by exact_mod_cast haarM_pos J
  have h1 : (1 : ℝ) ≤ (cl : ℝ) := by exact_mod_cast hcl1
  have h2 : (cl : ℝ) ≤ 2 * (haarM J : ℝ) := by exact_mod_cast hcl2
  exact ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Every collocation point $\eta_{cl}$ avoids all dyadic jump points of $h_{s, p}$ for
$s \le J + 1$. -/
theorem collocationPoint_notMem_haar1DJumps {J cl : ℕ} (hcl1 : 1 ≤ cl) (hcl2 : cl ≤ 2 * haarM J)
    {s p : ℕ} (hs : s ≤ J + 1) :
    collocationPoint J cl ∉ haar1DJumps s p := by
  rw [collocationPoint_eq hcl1]
  have hM : (haarM J : ℝ) ≠ 0 := by exact_mod_cast (haarM_pos J).ne'
  have hnot_eq (m j : ℕ) (hj : j ≤ J) :
      (2 * (cl : ℝ) - 1) / (4 * (haarM J : ℝ)) ≠ (m : ℝ) * (2 : ℝ) ^ (-((j : ℤ) + 1)) := by
    intro heq
    rw [zpow_neg, zpow_add₀ two_ne_zero, zpow_natCast, zpow_one, ← pow_succ,
      ← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity)] at heq
    have hint : (2 * cl - 1 : ℤ) * (2 : ℤ) ^ (j + 1) = (m : ℤ) * 2 * (2 : ℤ) ^ (J + 1) := by
      have hcast2 : (((2 * (cl : ℤ) - 1) * (2 : ℤ) ^ (j + 1) : ℤ) : ℝ) =
          (((m : ℤ) * 2 * (2 : ℤ) ^ (J + 1) : ℤ) : ℝ) := by
        push_cast
        have hM2 : (haarM J : ℝ) = (2 : ℝ) ^ J := by rw [haarM_def]; push_cast; rfl
        have hp2 : (2 : ℝ) ^ (J + 1) = (2 : ℝ) ^ J * 2 := by rw [pow_succ]
        rw [hM2] at heq
        nlinarith
      exact Int.cast_injective hcast2
    have hpow_dvd : (2 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ (J + 1) :=
      pow_dvd_pow 2 (by omega : j + 1 ≤ J + 1)
    rcases hpow_dvd with ⟨q, hq⟩
    have hmul_eq :
        (2 * cl - 1 : ℤ) * (2 : ℤ) ^ (j + 1) = ((m : ℤ) * 2 * q) * (2 : ℤ) ^ (j + 1) := by
      calc (2 * cl - 1 : ℤ) * (2 : ℤ) ^ (j + 1) = (m : ℤ) * 2 * (2 : ℤ) ^ (J + 1) := hint
        _ = (m : ℤ) * 2 * ((2 : ℤ) ^ (j + 1) * q) := by rw [hq]
        _ = ((m : ℤ) * 2 * q) * (2 : ℤ) ^ (j + 1) := by ring
    have hodd : (2 * (cl : ℤ) - 1) = (m : ℤ) * 2 * q :=
      mul_right_cancel₀ (by positivity : (2 : ℤ) ^ (j + 1) ≠ 0) hmul_eq
    have heven : 2 * (cl : ℤ) - 1 = 2 * ((m : ℤ) * q) := by linarith
    omega
  cases s with
  | zero =>
    rw [haar1DJumps_zero, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    have hmem := collocationPoint_mem_Ioo hcl1 hcl2
    rw [collocationPoint_eq hcl1] at hmem
    exact ⟨ne_of_gt hmem.1, ne_of_lt hmem.2⟩
  | succ j =>
    have hj : j ≤ J := by omega
    rw [haar1DJumps_succ, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    push Not
    refine ⟨?_, ?_, ?_⟩
    · simpa [Nat.cast_mul] using hnot_eq (2 * p) j hj
    · simpa [Nat.cast_add, Nat.cast_mul] using hnot_eq (2 * p + 1) j hj
    · simpa [Nat.cast_add, Nat.cast_mul] using hnot_eq (2 * p + 2) j hj

/-! ### Section 2.2: Fractional Calculus Lemmas -/

/-- Riemann–Liouville fractional integral of a power function $\tau^\nu$: for $\gamma > 0$,
$\nu > -1$ with $\gamma + \nu > 0$, and $x \ge 0$,
$I_{0^+}^\gamma (\tau \mapsto \tau^\nu)(x) =
\frac{\Gamma(\nu + 1)}{\Gamma(\nu + \gamma + 1)} x^{\gamma + \nu}$. -/
theorem rlIntegral_rpow {γ ν x : ℝ} (hγ : 0 < γ) (hν : -1 < ν) (hγν : 0 < γ + ν) (hx : 0 ≤ x) :
    riemannLiouvilleIntegral γ 0 (fun τ : ℝ ↦ τ ^ ν) x =
      (Real.Gamma (ν + 1) / Real.Gamma (ν + γ + 1)) * x ^ (γ + ν) := by
  simpa only [add_comm ν γ] using riemannLiouvilleIntegral_rpow_zero hγ hν hx hγν

/-- The Caputo fractional derivative of order $\gamma > 0$ of a constant function vanishes
identically. -/
theorem caputoDeriv_const_eq_zero {γ : ℝ} (hγ : 0 < γ) (c x : ℝ) :
    caputoDerivCeil γ 0 (fun _ : ℝ ↦ c) x = 0 :=
  caputoDerivCeil_const hγ 0 c x

/-- Caputo–Volterra right-inversion ($C^{\lceil \gamma \rceil}$ form on $[0, b]$): for
$\gamma > 0$, $b > 0$, $\phi \in C^{\lceil \gamma \rceil_+}([0, b])$, and $x \in [0, b]$,
$I_{0^+}^\gamma (D_{0^+}^\gamma \phi)(x) =
\phi(x) - \sum_{k = 0}^{\lceil \gamma \rceil_+ - 1} \frac{x^k}{k!} \phi_{[0, b]}^{(k)}(0)$. -/
theorem rlIntegral_caputoDeriv_within {γ b x : ℝ} {φ : ℝ → ℝ} (hγ : 0 < γ) (hb : 0 < b)
    (hφ : ContDiffOn ℝ (Nat.ceil γ) φ (Set.Icc 0 b)) (hx : x ∈ Set.Icc (0 : ℝ) b) :
    riemannLiouvilleIntegral γ 0 (caputoDerivCeil γ 0 φ) x =
      φ x - ∑ k ∈ Finset.range (Nat.ceil γ),
        (x ^ k / (k.factorial : ℝ)) * iteratedDerivWithin k φ (Set.Icc 0 b) 0 := by
  simpa only [sub_zero, smul_eq_mul] using
    riemannLiouvilleIntegral_caputoDerivCeil_within hγ hb hφ hx

/-- Caputo–Volterra right-inversion ($AC^n$-type Taylor-remainder form): for $\gamma > 0$,
$x \ge 0$, $g \in L^1(0, x)$ agreeing a.e. on $(0, x)$ with $\phi^{(\lceil \gamma \rceil_+)}$,
and $\phi(x) = \sum_{k=0}^{\lceil \gamma \rceil_+ - 1} \frac{x^k}{k!} c_k +
(I_{0^+}^{\lceil \gamma \rceil_+} g)(x)$, we have
$I_{0^+}^\gamma (D_{0^+}^\gamma \phi)(x) =
\phi(x) - \sum_{k = 0}^{\lceil \gamma \rceil_+ - 1} \frac{x^k}{k!} c_k$. -/
theorem rlIntegral_caputoDeriv_of_taylor_remainder {γ x : ℝ} {φ g : ℝ → ℝ} {c : ℕ → ℝ}
    (hγ : 0 < γ) (hx : 0 ≤ x) (hg : IntegrableOn g (Set.Ioo 0 x))
    (hφg : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 x)), iteratedDeriv (Nat.ceil γ) φ t = g t)
    (htaylor : φ x = (∑ k ∈ Finset.range (Nat.ceil γ), (x ^ k / (k.factorial : ℝ)) * c k) +
      riemannLiouvilleIntegral (Nat.ceil γ : ℝ) 0 g x) :
    riemannLiouvilleIntegral γ 0 (caputoDerivCeil γ 0 φ) x =
      φ x - ∑ k ∈ Finset.range (Nat.ceil γ), (x ^ k / (k.factorial : ℝ)) * c k := by
  have htay' : φ x = (∑ k ∈ Finset.range (Nat.ceil γ), ((x - 0) ^ k / (k.factorial : ℝ)) • c k) +
      riemannLiouvilleIntegral (Nat.ceil γ : ℝ) 0 g x := by
    simpa only [sub_zero, smul_eq_mul] using htaylor
  simpa only [sub_zero, smul_eq_mul] using
    riemannLiouvilleIntegral_caputoDerivCeil_of_taylor_remainder hγ hx hg hφg htay'

/-! ### Section 2.3: Fractional Integration of Uniform Haar Wavelets & Matrices -/

/-- Closed-form Riemann–Liouville fractional integral $p_{\upsilon, \varrho}(t)$ of the uniform
Haar wavelet $h_\varrho$ for $\upsilon > 0$. -/
noncomputable def fracIntHaar (J : ℕ) (υ : ℝ) (ϱ : ℕ) (t : ℝ) : ℝ :=
  if ϱ ≤ 1 then
    t ^ υ / Real.Gamma (υ + 1)
  else
    if t < upsilon1 J ϱ then 0
    else if t < upsilon2 J ϱ then (t - upsilon1 J ϱ) ^ υ / Real.Gamma (υ + 1)
    else if t < upsilon3 J ϱ then
      ((t - upsilon1 J ϱ) ^ υ - 2 * (t - upsilon2 J ϱ) ^ υ) / Real.Gamma (υ + 1)
    else
      ((t - upsilon1 J ϱ) ^ υ - 2 * (t - upsilon2 J ϱ) ^ υ +
        (t - upsilon3 J ϱ) ^ υ) / Real.Gamma (υ + 1)

theorem fracIntHaar_def (J : ℕ) (υ : ℝ) (ϱ : ℕ) (t : ℝ) :
    fracIntHaar J υ ϱ t =
      if ϱ ≤ 1 then
        t ^ υ / Real.Gamma (υ + 1)
      else
        if t < upsilon1 J ϱ then 0
        else if t < upsilon2 J ϱ then (t - upsilon1 J ϱ) ^ υ / Real.Gamma (υ + 1)
        else if t < upsilon3 J ϱ then
          ((t - upsilon1 J ϱ) ^ υ - 2 * (t - upsilon2 J ϱ) ^ υ) / Real.Gamma (υ + 1)
        else
          ((t - upsilon1 J ϱ) ^ υ - 2 * (t - upsilon2 J ϱ) ^ υ +
            (t - upsilon3 J ϱ) ^ υ) / Real.Gamma (υ + 1) := by
  rw [fracIntHaar]

@[simp] theorem fracIntHaar_one (J : ℕ) (υ t : ℝ) :
    fracIntHaar J υ 1 t = t ^ υ / Real.Gamma (υ + 1) := by
  rw [fracIntHaar_def]; simp

/-- Equality between the closed-form formula `fracIntHaar J υ ϱ t` and
`riemannLiouvilleIntegral υ 0 (uniformHaar J ϱ) t` for $\upsilon > 0$, $\varrho \ge 1$, and
$t \in [0, 1]$. -/
theorem fracIntHaar_eq_riemannLiouvilleIntegral {J ϱ : ℕ} {υ t : ℝ} (hυ : 0 < υ) (hϱ : 1 ≤ ϱ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    fracIntHaar J υ ϱ t = riemannLiouvilleIntegral υ 0 (uniformHaar J ϱ) t := by
  by_cases h1 : ϱ ≤ 1
  · have hϱ1 : ϱ = 1 := by omega
    subst hϱ1
    have hcongr : uniformHaar J 1 = haar1D 0 0 := funext (uniformHaar_one_eq_haar1D J)
    rw [fracIntHaar_one, hcongr, riemannLiouvilleIntegral_haar1D_zero_of_mem_Icc hυ 0 ht]
  · have hlt : 1 < ϱ := by omega
    have hcongr : uniformHaar J ϱ = haar1D (haarLevel ϱ + 1) (haarShift ϱ) :=
      funext (uniformHaar_eq_haar1D hlt)
    rw [hcongr, fracIntHaar_def]; simp only [h1, ↓reduceIte]
    rw [upsilon1_eq hlt, upsilon2_eq hlt, upsilon3_eq hlt]
    by_cases ht1 : t < (2 * (haarShift ϱ : ℝ)) * (2 : ℝ) ^ (-((haarLevel ϱ : ℤ) + 1))
    · simp only [ht1, ↓reduceIte]
      rw [riemannLiouvilleIntegral_haar1D_succ_of_le_left hυ _ _ ht1.le]
    · push Not at ht1
      simp only [not_lt.mpr ht1, ↓reduceIte]
      by_cases ht2 : t < (2 * (haarShift ϱ : ℝ) + 1) * (2 : ℝ) ^ (-((haarLevel ϱ : ℤ) + 1))
      · simp only [ht2, ↓reduceIte]
        rw [riemannLiouvilleIntegral_haar1D_succ_of_mem_left hυ _ _ ht1 ht2.le]
      · push Not at ht2
        simp only [not_lt.mpr ht2, ↓reduceIte]
        by_cases ht3 : t < (2 * (haarShift ϱ : ℝ) + 2) * (2 : ℝ) ^ (-((haarLevel ϱ : ℤ) + 1))
        · simp only [ht3, ↓reduceIte]
          rw [riemannLiouvilleIntegral_haar1D_succ_of_mem_right hυ _ _ ht2 ht3.le]
        · push Not at ht3
          simp only [not_lt.mpr ht3, ↓reduceIte]
          rw [riemannLiouvilleIntegral_haar1D_succ_of_ge_right hυ _ _ ht3]

/-- The $2 M \times 2 M$ uniform Haar collocation matrix $H(\varrho, cl) = h_\varrho(\eta_{cl})$. -/
noncomputable def haarMatrix (J : ℕ) : Matrix (Fin (2 * haarM J)) (Fin (2 * haarM J)) ℝ :=
  Matrix.of fun i j ↦ uniformHaar J (i.1 + 1) (collocationPoint J (j.1 + 1))

theorem haarMatrix_apply (J : ℕ) (i j : Fin (2 * haarM J)) :
    haarMatrix J i j = uniformHaar J (i.1 + 1) (collocationPoint J (j.1 + 1)) := by
  rw [haarMatrix, Matrix.of_apply]

/-- The $2 M \times 2 M$ fractional Haar integration matrix
$P_\upsilon(\varrho, cl) = p_{\upsilon, \varrho}(\eta_{cl})$. -/
noncomputable def fracIntMatrix (J : ℕ) (υ : ℝ) :
    Matrix (Fin (2 * haarM J)) (Fin (2 * haarM J)) ℝ :=
  Matrix.of fun i j ↦ fracIntHaar J υ (i.1 + 1) (collocationPoint J (j.1 + 1))

theorem fracIntMatrix_apply (J : ℕ) (υ : ℝ) (i j : Fin (2 * haarM J)) :
    fracIntMatrix J υ i j = fracIntHaar J υ (i.1 + 1) (collocationPoint J (j.1 + 1)) := by
  rw [fracIntMatrix, Matrix.of_apply]

/-- Entrywise identification of `fracIntMatrix J υ` with Riemann–Liouville fractional integrals
of `uniformHaar J (i + 1)` at collocation points `collocationPoint J (j + 1)` for $\upsilon > 0$. -/
theorem fracIntMatrix_eq_riemannLiouvilleIntegral {J : ℕ} {υ : ℝ} (hυ : 0 < υ)
    (i j : Fin (2 * haarM J)) :
    fracIntMatrix J υ i j =
      riemannLiouvilleIntegral υ 0 (uniformHaar J (i.1 + 1)) (collocationPoint J (j.1 + 1)) := by
  have hmem := Set.Ioo_subset_Icc_self (collocationPoint_mem_Ioo (J := J) (cl := j.1 + 1)
    (by omega) (by omega))
  rw [fracIntMatrix_apply]
  exact fracIntHaar_eq_riemannLiouvilleIntegral hυ (by omega) hmem

end Papers.arxiv_2408_10212
