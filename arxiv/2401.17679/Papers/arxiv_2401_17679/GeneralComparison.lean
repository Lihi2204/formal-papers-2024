module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Papers.arxiv_2401_17679.AlphaConvergents
public import Papers.arxiv_2401_17679.ContinuedFractionBridge
public import Papers.arxiv_2401_17679.MMYComparison
public import Papers.arxiv_2401_17679.AlphaTailRepresentation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# General Comparison $|B_\alpha(x) - \tilde{B}(x)| \le H(\alpha)$ for $\alpha \in (0, 1]$

Formalization of Section 3, Remark 3.7 item 1 (`BCM.tex:632, 639`) of Bakhtawar--Carminati--Marmi
(`arXiv:2401.17679v2`), extending the uniform boundedness of $|B_\alpha - \tilde{B}|$ and the
finiteness equivalences $B_\alpha(x) < \infty \iff \tilde{B}(x) < \infty \iff B_1(x) < \infty$ to
all parameters $\alpha \in (0, 1]$.

## Main declarations

- `exists_bound_abs_brjunoFun_sub_classicalBrjunoSeries`: uniform bound
  $|B_\alpha(x) - \tilde{B}(x)| \le H(\alpha)$ for all $\alpha \in (0, 1]$ and $x \in \mathbb{R}$.
- `brjunoFun_ne_top_iff_classicalBrjunoSeries_ne_top_of_pos`:
  $B_\alpha(x) < \infty \iff \tilde{B}(x) < \infty$ for all $\alpha \in (0, 1]$.
- `brjunoFun_ne_top_iff_brjunoFun_one_ne_top_of_pos`:
  $B_\alpha(x) < \infty \iff B_1(x) < \infty$ for all $\alpha \in (0, 1]$.

## Source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`):
- Section 3, Remark 3.7 item 1 (`BCM.tex:632, 639`):
  `exists_bound_abs_brjunoFun_sub_classicalBrjunoSeries`,
  `brjunoFun_ne_top_iff_classicalBrjunoSeries_ne_top_of_pos`,
  `brjunoFun_ne_top_iff_brjunoFun_one_ne_top_of_pos`.
-/

public section

open Finset Set
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Uniform Comparison Between $B_\alpha$ and $\tilde{B}$ for $\alpha \in (0, 1]$ -/

section GeneralComparison

private lemma alphaSign_eq_one_or_neg_one (α x : ℝ) (n : ℕ) :
    alphaSign α x n = 1 ∨ alphaSign α x n = -1 := by
  cases n <;> simp only [alphaSign_zero, alphaSign_succ] <;> split_ifs <;> simp

private lemma alphaDenSeq_add_prev_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) : 0 < (alphaDenSeq α x n : ℝ) +
      (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n := by
  cases n with
  | zero => simp
  | succ k =>
    have : (0 : ℝ) < alphaDenSeq α x k := by exact_mod_cast one_le_alphaDenSeq_of_pos hα0 hα1 hx k
    have : (alphaDenSeq α x k : ℝ) ≤ alphaDenSeq α x (k + 1) := by
      exact_mod_cast alphaDenSeq_le_succ_of_pos hα0 hα1 hx k
    have horb_lt : alphaOrbit α x (k + 1) < 1 :=
      (eq_or_lt_of_le hα1).elim (fun h ↦ h ▸ alphaOrbit_one_lt_one x (k + 1)) fun h ↦
        (alphaOrbit_le_alphaBar α x (k + 1)).trans_lt (alphaBar_lt_one hα0 h)
    have := alphaOrbit_pos_of_irrational (α := α) hx (k + 1); rw [alphaDenPrev_succ]
    rcases alphaSign_eq_one_or_neg_one α x (k +
      1) with hs | hs <;> rw [hs] <;> push_cast <;> nlinarith

private lemma alphaDenSeq_strictMono_of_le_half {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hx : Irrational x) : StrictMono (alphaDenSeq α x) :=
  strictMono_nat_of_lt_succ fun n ↦ match n with
    | 0 => by
      have := two_le_alphaDigit_succ_of_alpha_le_half hα1 (alphaOrbit_pos_of_irrational (α :=
        α) hx 0)
      rw [alphaDenSeq_zero, alphaDenSeq_succ, alphaDenSeq_zero, alphaDenPrev_zero]; omega
    | k + 1 => (alphaDenSeq_strictMono_of_pos hα0 (hα1.trans (by norm_num)) hx (by omega)).2

private lemma term_comparison_of_cfState {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hx : Irrational x) {k m : ℕ} (hm : (cfState α x k).2.2 = m + 3)
    (hbig : cfBound α < (cfState α x k).1) (ha_ge9 : 9 ≤ cfA x (m + 1)) :
    alphaBeta α x k * Real.log (1 / alphaOrbit α x k) ≤ Real.log (cfA x (m + 1) : ℝ) /
      (GenContFract.cfDenSeq (cfA x) m : ℝ) + 4 / (GenContFract.cfDenSeq (cfA x) m : ℝ) ∧
    Real.log (cfA x (m + 1) : ℝ) / (GenContFract.cfDenSeq (cfA x) m : ℝ) ≤
      alphaBeta α x k * Real.log (1 / alphaOrbit α x k) +
        4 / (GenContFract.cfDenSeq (cfA x) m : ℝ) := by
  have hα_le1 : α ≤ 1 := hα1.trans (by norm_num)
  have hinv := cfState_inv hα0 hα_le1 hx k
  have hconv := cfState_convergents_of_large hα0 hα_le1 hx hbig
  rw [hm, show m + 3 - 3 = m by omega] at hconv
  rcases hconv with ⟨_, hb_cases, hp_eq, hq_eq⟩
  set b := (cfState α x k).1; set b' := (cfState α x k).2.1
  have hxk_eq : alphaOrbit α x k = cfTailEval x b b' (m + 3) := by rw [← hm]; exact hinv.2.2.2.1
  have hxk_pos := alphaOrbit_pos_of_irrational (α := α) hx k
  have hb_bd := cfTailEval_bounds hx b b' (m + 3) hinv.1 hinv.2.1 (by omega)
  have hinv_lo : (b : ℝ) < 1 / alphaOrbit α x k := by
    rw [one_div, lt_inv_comm₀ (by exact_mod_cast hinv.1 : (0 : ℝ) < b) hxk_pos, hxk_eq]
    exact hb_bd.2.2.2
  have hinv_hi : 1 / alphaOrbit α x k < (b : ℝ) + 1 := by
    rw [one_div, inv_lt_comm₀ hxk_pos (by positivity), hxk_eq]; exact hb_bd.2.2.1
  set A : ℝ := (cfA x (m + 1) : ℝ); have hA9 : (9 : ℝ) ≤ A := by dsimp [A]; exact_mod_cast ha_ge9
  have hinv_A_lo : A < 1 / alphaOrbit α x k := by
    rcases hb_cases with h | h <;> rw [h] at hinv_lo <;> push_cast at hinv_lo <;> linarith
  have hinv_A_hi : 1 / alphaOrbit α x k < A + 2 := by
    rcases hb_cases with h | h <;> rw [h] at hinv_hi <;> push_cast at hinv_hi <;> linarith
  have hlogA_le : Real.log A ≤ Real.log (1 / alphaOrbit α x k) :=
    Real.log_le_log (by linarith) hinv_A_lo.le
  have hlog_hi : Real.log (1 / alphaOrbit α x k) ≤ Real.log A + 1 := by
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hle := Real.log_le_log (one_div_pos.mpr hxk_pos)
      (hinv_A_hi.le.trans (by linarith : A + 2 ≤ 2 * A))
    rw [Real.log_mul (by norm_num) (by linarith)] at hle; linarith
  set q : ℝ := (GenContFract.cfDenSeq (cfA x) m : ℝ)
  have hq_pos : 0 < q := by
    dsimp [q]; exact_mod_cast GenContFract.cfDenSeq_pos fun j hj _ ↦
      by rw [cfA_apply]; exact one_le_cfDigit_fract hx hj
  set D : ℝ := (GenContFract.cfDenSeq (cfA x) (m + 1) : ℝ) + q * alphaOrbit 1 x (m + 1)
  have hbeta_eq1 : alphaBeta α x k * alphaOrbit α x k = 1 / D := by
    rw [← alphaBeta_succ, alphaBeta_succ_eq_abs_sub (alphaDenSeq_add_prev_pos hα0 hα_le1 hx k)
        (fun i _ ↦ (irrational_alphaOrbit hx i).ne_zero),
      hp_eq, hq_eq, cfA_def, ← alphaNumSeq_one_eq_cfNumSeqInt, ← alphaDenSeq_one_eq_cfDenSeq,
      abs_alphaDenSeq_mul_sub_alphaNumSeq (by norm_num) le_rfl hx m,
      alphaDenSeq_one_eq_cfDenSeq, alphaDenSeq_one_eq_cfDenSeq, alphaSign_one]
    simp [q, D, cfA_def]
  have hy_pos := alphaOrbit_pos_of_irrational (α := 1) hx (m + 1)
  have hy_lt := alphaOrbit_one_lt_one x (m + 1)
  have hD_bounds : A * q ≤ D ∧ D ≤ (A + 2) * q := by
    cases m with
    | zero => dsimp [D]; rw [show q = 1 by simp [q],
        show (GenContFract.cfDenSeq (cfA x) 1 : ℝ) = A by simp [A]]; constructor <;> nlinarith
    | succ s =>
      have hqs_pos : (0 : ℝ) ≤ GenContFract.cfDenSeq (cfA x) s := Nat.cast_nonneg _
      have hqs_le : (GenContFract.cfDenSeq (cfA x) s : ℝ) ≤ q := by
        dsimp [q]; exact_mod_cast GenContFract.cfDenSeq_mono
          (fun j hj _ ↦ by rw [cfA_apply]; exact one_le_cfDigit_fract hx hj) (Nat.le_succ s)
      have hqm1 : (GenContFract.cfDenSeq (cfA x) (s + 2) : ℝ) =
          A * q + GenContFract.cfDenSeq (cfA x) s := by
        dsimp [A, q]; exact_mod_cast GenContFract.cfDenSeq_add_two (cfA x) s
      dsimp [D]; rw [hqm1]; constructor <;> nlinarith
  have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos (by linarith) hq_pos) hD_bounds.1
  have hbeta_eq : alphaBeta α x k = (1 / alphaOrbit α x k) / D := by
    field_simp [hxk_pos.ne', hD_pos.ne']
    linarith [show alphaBeta α x k * alphaOrbit α x k * D = 1 by
      rw [hbeta_eq1, one_div_mul_cancel hD_pos.ne']]
  have hbeta_hi : alphaBeta α x k ≤ (A + 2) / (A * q) :=
    hbeta_eq ▸ div_le_div₀ (by linarith) hinv_A_hi.le (by positivity) hD_bounds.1
  have hbeta_lo : A / ((A + 2) * q) ≤ alphaBeta α x k :=
    hbeta_eq ▸ div_le_div₀ (by linarith) hinv_A_lo.le (by positivity) hD_bounds.2
  have hbeta_2q : alphaBeta α x k ≤ 2 / q :=
    hbeta_hi.trans (by rw [div_le_div_iff₀ (by positivity) hq_pos]; nlinarith)
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have hlogA_le_A : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hEqA : 2 / (A * q) * A = 2 / q := by field_simp [show A ≠ 0 by linarith, hq_pos.ne']
  have hlog_err1 : ((A + 2) / (A * q) - 1 / q) * Real.log A ≤ 2 / q := by
    rw [show (A + 2) / (A * q) - 1 / q = 2 / (A * q) by
      field_simp [show A ≠ 0 by linarith, hq_pos.ne']; ring]
    have := mul_le_mul_of_nonneg_left hlogA_le_A (show 0 ≤ 2 / (A * q) by positivity); linarith
  have hlog_err2 : (1 / q - A / ((A + 2) * q)) * Real.log A ≤ 2 / q := by
    rw [show 1 / q - A / ((A + 2) * q) = 2 / ((A + 2) * q) by
      field_simp [show A + 2 ≠ 0 by linarith, hq_pos.ne']; ring]
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
      (by nlinarith : A * q ≤ (A + 2) * q)
    have h2 := mul_le_mul_of_nonneg_right h1 hlogA_nn
    have h3 := mul_le_mul_of_nonneg_left hlogA_le_A (show 0 ≤ 2 / (A * q) by positivity); linarith
  have hbeta_nn := alphaBeta_nonneg α x k; have h224 : 2 / q + 2 / q = 4 / q := by ring
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hlog_hi hbeta_nn
    have := mul_le_mul_of_nonneg_right hbeta_hi hlogA_nn
    have : (A + 2) / (A * q) * Real.log A =
        Real.log A / q + ((A + 2) / (A * q) - 1 / q) * Real.log A := by ring
    linarith
  · have := mul_le_mul_of_nonneg_left hlogA_le hbeta_nn
    have := mul_le_mul_of_nonneg_right hbeta_lo hlogA_nn
    have : Real.log A / q =
        A / ((A + 2) * q) * Real.log A + (1 / q - A / ((A + 2) * q)) * Real.log A := by ring
    linarith

private lemma tsum_le_tsum_split {S : Set ℕ} (f s g : ℕ → ℝ≥0∞)
    (φ : S → ℕ) (hφ : Function.Injective φ)
    (hsmall : ∀ k, k ∉ S → f k ≤ s k) (hlarge : ∀ p : S, f p.1 ≤ s p.1 + g (φ p)) :
    ∑' k : ℕ, f k ≤ (∑' k : ℕ, s k) + ∑' m : ℕ, g m := by
  classical
  let g' : ℕ → ℝ≥0∞ := fun k ↦ if hk : k ∈ S then g (φ ⟨k, hk⟩) else 0
  have hterm : ∀ k : ℕ, f k ≤ s k + g' k := fun k ↦ by
    by_cases hk : k ∈ S
    · simp only [g', hk, ↓reduceDIte]; exact hlarge ⟨k, hk⟩
    · simp only [g', hk, ↓reduceDIte, add_zero]; exact hsmall k hk
  have hg' : ∑' k : ℕ, g' k ≤ ∑' m : ℕ, g m := by
    have hsupp : Function.support g' ⊆ S := fun k hk ↦ by by_contra hns; simp [g', hns] at hk
    rw [← tsum_subtype_eq_of_support_subset hsupp,
      show (fun p : S ↦ g' p.1) = fun p ↦ g (φ p) from funext fun p ↦ by simp [g', p.2]]
    exact tsum_comp_le_tsum_of_injective hφ g
  exact ((tsum_le_tsum hterm).trans_eq tsum_add).trans (add_le_add le_rfl hg')

private lemma tsum_alphaBeta_le_of_le_half {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hx : Irrational x) :
    ∑' k : ℕ, ENNReal.ofReal (alphaBeta α x k) ≤ ENNReal.ofReal (1 + (1 - alphaDecayEta α)⁻¹) := by
  have hη0 := (alphaDecayEta_pos α).le; have hη1 := alphaDecayEta_lt_one hα0 (by linarith)
  rw [tsum_eq_zero_add' CompleteLattice.summable, alphaBeta_zero, ENNReal.ofReal_one]
  have htail : ∑' r : ℕ, ENNReal.ofReal (alphaBeta α x (r + 1)) ≤
      ∑' r : ℕ, (ENNReal.ofReal (alphaDecayEta α)) ^ r := tsum_le_tsum fun r ↦ by
    rw [← ENNReal.ofReal_pow hη0]
    exact ENNReal.ofReal_le_ofReal ((alphaBeta_le_alphaBar_mul_eta_pow hα0
      (hα1.trans one_half_lt_goldenInv.le) hx r).trans
      (mul_le_of_le_one_left (pow_nonneg hη0 r) (alphaBar_le_one hα0.le (by linarith))))
  rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hη0,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hη1)] at htail
  have h1 : (1 : ℝ≥0∞) + ENNReal.ofReal (1 - alphaDecayEta α)⁻¹ =
      ENNReal.ofReal (1 + (1 - alphaDecayEta α)⁻¹) := by
    rw [← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr (sub_pos.mpr hη1).le)]
  exact (add_le_add le_rfl htail).trans_eq h1

private lemma tsum_div_cfDenSeq_le {x : ℝ} (hx : Irrational x) {c : ℝ} (hc : 0 ≤ c) :
    ∑' m : ℕ, ENNReal.ofReal (c / (GenContFract.cfDenSeq (cfA x) m : ℝ)) ≤
      ENNReal.ofReal (4 * c) := by
  have ha : ∀ j, 1 ≤ j → 1 ≤ cfA x j := fun j hj ↦
    by rw [cfA_apply]; exact one_le_cfDigit_fract hx hj
  have hinv4 : ∑' m : ℕ, ENNReal.ofReal (1 / (GenContFract.cfDenSeq (cfA x) m : ℝ)) ≤ 4 := by
    rw [tsum_eq_zero_add' CompleteLattice.summable, GenContFract.cfDenSeq_zero, Nat.cast_one,
      div_one, ENNReal.ofReal_one]
    exact (add_le_add le_rfl (tsum_inv_cfDenSeq_succ_le_three ha)).trans (by norm_num)
  simp_rw [show ∀ m, ENNReal.ofReal (c / (GenContFract.cfDenSeq (cfA x) m : ℝ)) =
    ENNReal.ofReal c * ENNReal.ofReal (1 / (GenContFract.cfDenSeq (cfA x) m : ℝ)) from fun m ↦ by
    rw [← ENNReal.ofReal_mul hc, mul_one_div], ENNReal.tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hinv4 (by simp)).trans_eq ?_
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul hc, mul_comm]

private lemma brjunoFun_bounds_of_le_half {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    {x : ℝ} (hx : Irrational x) :
    let M : ℕ := cfBound α + 9; let S : ℝ := 1 + (1 - alphaDecayEta α)⁻¹
    brjunoFun α x ≤ classicalBrjunoSeries x + ENNReal.ofReal (S * Real.log (M : ℝ) + 16) ∧
    classicalBrjunoSeries x ≤ brjunoFun α x + ENNReal.ofReal (4 * Real.log (M : ℝ) + 16) := by
  classical
  dsimp only; set M : ℕ := cfBound α + 9; set S : ℝ := 1 + (1 - alphaDecayEta α)⁻¹
  have hM10 : 10 ≤ M := by dsimp [M]; rw [cfBound_def]; omega
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hα_le1 : α ≤ 1 := hα1.trans (by norm_num)
  have ha : ∀ j, 1 ≤ j → 1 ≤ cfA x j := fun j hj ↦
    by rw [cfA_apply]; exact one_le_cfDigit_fract hx hj
  rw [brjunoFun_of_irrational hx, classicalBrjunoSeries_of_irrational hx, ← cfA_def]
  refine ⟨?_, ?_⟩
  · let Sset : Set ℕ := {k : ℕ | M ≤ (cfState α x k).1}
    let φ : Sset → ℕ := fun p ↦ (cfState α x p.1).2.2 - 3
    have hφ_inj : Function.Injective φ := fun p₁ p₂ hEq ↦ by
      have hp1 : M ≤ (cfState α x p₁.1).1 := p₁.2; have hp2 : M ≤ (cfState α x p₂.1).1 := p₂.2
      have hq₁ := (cfState_convergents_of_large hα0 hα_le1 hx (N := p₁.1)
        (by dsimp [M] at hp1; omega)).2.2.2
      have hq₂ := (cfState_convergents_of_large hα0 hα_le1 hx (N := p₂.1)
        (by dsimp [M] at hp2; omega)).2.2.2
      exact Subtype.ext ((alphaDenSeq_strictMono_of_le_half hα0 hα1 hx).injective
        (by rw [hq₁, hq₂]; exact congrArg _ (congrArg _ hEq)))
    let s : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (alphaBeta α x k * Real.log (M : ℝ))
    let g : ℕ → ℝ≥0∞ := fun m ↦
      ENNReal.ofReal (Real.log (cfA x (m + 1) : ℝ) / (GenContFract.cfDenSeq (cfA x) m : ℝ)) +
        ENNReal.ofReal (4 / (GenContFract.cfDenSeq (cfA x) m : ℝ))
    have hsplit := tsum_le_tsum_split (S := Sset)
      (fun k ↦ ENNReal.ofReal (alphaBeta α x k * Real.log (1 / alphaOrbit α x k))) s g φ hφ_inj
      (fun k hk ↦ by
        have hb_lt : (cfState α x k).1 < M := Nat.lt_of_not_le hk
        have hinv := cfState_inv hα0 hα_le1 hx k
        have hxk_pos := alphaOrbit_pos_of_irrational (α := α) hx k
        have hinv_hi : 1 / alphaOrbit α x k < ((cfState α x k).1 : ℝ) + 1 := by
          rw [one_div, inv_lt_comm₀ hxk_pos (by positivity), hinv.2.2.2.1]
          exact (cfTailEval_bounds hx _ _ _ hinv.1 hinv.2.1 (by omega)).2.2.1
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.log_le_log (one_div_pos.mpr hxk_pos) (hinv_hi.le.trans (by exact_mod_cast hb_lt)))
          (alphaBeta_nonneg α x k)))
      (fun p ↦ by
        have hp : M ≤ (cfState α x p.1).1 := p.2
        have hbig : cfBound α < (cfState α x p.1).1 := by dsimp [M] at hp; omega
        have hconv := cfState_convergents_of_large hα0 hα_le1 hx hbig
        rw [show (cfState α x p.1).2.2 - 3 = φ p from rfl] at hconv
        have ha9 : 9 ≤ cfA x (φ p + 1) := by
          rcases hconv.2.1 with h | h <;> dsimp [M] at hp <;> omega
        have hcmp := (term_comparison_of_cfState hα0 hα1 hx (k := p.1) (m := φ p)
          (by have := (cfState_inv hα0 hα_le1 hx p.1).2.2.1; dsimp [φ]; omega) hbig ha9).1
        have hQpos : (0 : ℝ) < GenContFract.cfDenSeq (cfA x) (φ p) := by
          exact_mod_cast GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj
        have hlog_nn := Real.log_nonneg
          (by exact_mod_cast ha (φ p + 1) (by omega) : (1 : ℝ) ≤ cfA x (φ p + 1))
        exact le_trans ((ENNReal.ofReal_le_ofReal hcmp).trans_eq
          (ENNReal.ofReal_add (div_nonneg hlog_nn hQpos.le) (div_nonneg (by norm_num) hQpos.le)))
          le_add_self)
    have hS_nn : 0 ≤ S := by
      have := inv_nonneg.mpr (sub_pos.mpr (alphaDecayEta_lt_one hα0 (by linarith))).le; linarith
    have hs_sum : ∑' k : ℕ, s k ≤ ENNReal.ofReal (S * Real.log (M : ℝ)) := by
      simp_rw [show ∀ k, s k = ENNReal.ofReal (alphaBeta α x k) * ENNReal.ofReal (Real.log (M : ℝ))
        from fun k ↦ ENNReal.ofReal_mul (alphaBeta_nonneg α x k), ENNReal.tsum_mul_right]
      exact (mul_le_mul_of_nonneg_right (tsum_alphaBeta_le_of_le_half hα0 hα1 hx)
        (by simp)).trans_eq (ENNReal.ofReal_mul hS_nn).symm
    have hg_sum : ∑' m : ℕ, g m ≤ ∑' m : ℕ, ENNReal.ofReal
        (Real.log (cfA x (m + 1) : ℝ) / (GenContFract.cfDenSeq (cfA x) m : ℝ)) +
          ENNReal.ofReal 16 := by
      rw [tsum_add]; exact add_le_add le_rfl
        ((tsum_div_cfDenSeq_le hx (by norm_num)).trans_eq (by norm_num))
    calc _ ≤ ∑' k : ℕ, s k + ∑' m : ℕ, g m := hsplit
      _ ≤ ENNReal.ofReal (S * Real.log (M : ℝ)) + (∑' m : ℕ, ENNReal.ofReal
            (Real.log (cfA x (m + 1) : ℝ) / (GenContFract.cfDenSeq (cfA x) m : ℝ)) +
            ENNReal.ofReal 16) := add_le_add hs_sum hg_sum
      _ = _ := by rw [ENNReal.ofReal_add (mul_nonneg hS_nn hlogM_pos.le) (by norm_num)]; ac_rfl
  · let Qset : Set ℕ := {m : ℕ | M < cfA x (m + 1)}
    let ψ : Qset → ℕ := fun p ↦ Classical.choose (cfState_hits_large hα0 hα_le1 hx (m := p.1)
      (by have hp : M < cfA x (p.1 + 1) := p.2; dsimp [M] at hp; omega))
    have hψ_spec : ∀ p : Qset, (cfState α x (ψ p)).2.2 = p.1 + 3 ∧
        ((cfState α x (ψ p)).1 = cfA x (p.1 + 1) ∨
          (cfState α x (ψ p)).1 = cfA x (p.1 + 1) + 1) := fun p ↦ Classical.choose_spec
      (cfState_hits_large hα0 hα_le1 hx (m := p.1)
        (by have hp : M < cfA x (p.1 + 1) := p.2; dsimp [M] at hp; omega))
    have hψ_inj : Function.Injective ψ := fun p₁ p₂ hEq ↦ by
      have h1 := (hψ_spec p₁).1; have h2 := (hψ_spec p₂).1
      rw [hEq] at h1; exact Subtype.ext (by omega)
    let s : ℕ → ℝ≥0∞ := fun m ↦
      ENNReal.ofReal ((Real.log (M : ℝ) + 4) / (GenContFract.cfDenSeq (cfA x) m : ℝ))
    let g : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (alphaBeta α x k * Real.log (1 / alphaOrbit α x k))
    have hsplit := tsum_le_tsum_split (S := Qset)
      (fun m ↦ ENNReal.ofReal (Real.log (cfA x (m + 1) : ℝ) /
        (GenContFract.cfDenSeq (cfA x) m : ℝ))) s g ψ hψ_inj
      (fun m hm ↦ by
        have ha_le : (cfA x (m + 1) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_not_lt hm
        have hQpos : (0 : ℝ) < GenContFract.cfDenSeq (cfA x) m := by
          exact_mod_cast GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj
        have ha1 : (1 : ℝ) ≤ cfA x (m + 1) := by exact_mod_cast ha (m + 1) (by omega)
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          ((Real.log_le_log (by linarith) ha_le).trans (by linarith)) hQpos.le))
      (fun p ↦ by
        obtain ⟨hK_eq, hb_cases⟩ := hψ_spec p
        have hp : M < cfA x (p.1 + 1) := p.2; dsimp [M] at hp
        have hbig : cfBound α < (cfState α x (ψ p)).1 := by
          rcases hb_cases with h | h <;> rw [h] <;> omega
        have hcmp := (term_comparison_of_cfState hα0 hα1 hx hK_eq hbig (by omega)).2
        have hQpos : (0 : ℝ) < GenContFract.cfDenSeq (cfA x) p.1 := by
          exact_mod_cast GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj
        have hxk_pos := alphaOrbit_pos_of_irrational (α := α) hx (ψ p)
        have hxk_lt1 :=
          (alphaOrbit_le_alphaBar α x (ψ p)).trans_lt (alphaBar_lt_one hα0 (by linarith))
        have hlog_orb_nn : 0 ≤ Real.log (1 / alphaOrbit α x (ψ p)) :=
          Real.log_nonneg ((one_le_div hxk_pos).mpr hxk_lt1.le)
        have h4le : 4 / (GenContFract.cfDenSeq (cfA x) p.1 : ℝ) ≤
            (Real.log (M : ℝ) + 4) / (GenContFract.cfDenSeq (cfA x) p.1 : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hQpos.le
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq
          (ENNReal.ofReal_add (div_nonneg (by linarith) hQpos.le)
            (mul_nonneg (alphaBeta_nonneg α x (ψ p)) hlog_orb_nn)))
    have hs_sum : ∑' m : ℕ, s m ≤ ENNReal.ofReal (4 * Real.log (M : ℝ) + 16) :=
      (tsum_div_cfDenSeq_le hx (by linarith : 0 ≤ Real.log (M : ℝ) + 4)).trans_eq
        (congrArg ENNReal.ofReal (by ring))
    exact hsplit.trans ((add_le_add hs_sum le_rfl).trans_eq (add_comm _ _))

/-- Uniform two-sided bound $|B_\alpha(x) - \tilde{B}(x)| \le H(\alpha)$ across all
$\alpha \in (0, 1]$ and $x \in \mathbb{R}$. -/
theorem exists_bound_abs_brjunoFun_sub_classicalBrjunoSeries {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ H : ℝ, 0 < H ∧ ∀ x : ℝ,
      brjunoFun α x ≤ classicalBrjunoSeries x + ENNReal.ofReal H ∧
      classicalBrjunoSeries x ≤ brjunoFun α x + ENNReal.ofReal H := by
  rcases le_or_gt α (1 / 2) with hα_le | hα_gt
  · set M : ℕ := cfBound α + 9; set S : ℝ := 1 + (1 - alphaDecayEta α)⁻¹
    set H : ℝ := (S + 4) * Real.log (M : ℝ) + 16
    have hM10 : 10 ≤ M := by dsimp [M]; rw [cfBound_def]; omega
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hS_pos : 0 < S := by
      have := inv_pos.mpr (sub_pos.mpr (alphaDecayEta_lt_one hα0 (by linarith)))
      dsimp [S]; linarith
    refine ⟨H, by positivity, fun x ↦ ?_⟩
    by_cases hx : Irrational x
    · obtain ⟨h1, h2⟩ := brjunoFun_bounds_of_le_half hα0 hα_le hx
      exact ⟨h1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by dsimp [H]; nlinarith))),
        h2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by dsimp [H]; nlinarith)))⟩
    · simp [hx]
  · refine ⟨8, by norm_num, fun x ↦ ?_⟩
    rw [show ENNReal.ofReal 8 = 8 by norm_num]
    exact ⟨brjunoFun_le_classicalBrjunoSeries_add hα_gt.le hα1 x,
      classicalBrjunoSeries_le_brjunoFun_add hα_gt.le hα1 x⟩

/-- Finiteness equivalence $B_\alpha(x) < \infty \iff \tilde{B}(x) < \infty$ for all
$\alpha \in (0, 1]$ and $x \in \mathbb{R}$. -/
theorem brjunoFun_ne_top_iff_classicalBrjunoSeries_ne_top_of_pos {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    brjunoFun α x ≠ ⊤ ↔ classicalBrjunoSeries x ≠ ⊤ := by
  obtain ⟨H, _, hH⟩ := exists_bound_abs_brjunoFun_sub_classicalBrjunoSeries hα0 hα1
  obtain ⟨h1, h2⟩ := hH x
  constructor <;> intro h htop
  · exact (h2.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr h, by simp⟩)).ne htop
  · exact (h1.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr h, by simp⟩)).ne htop

/-- Finiteness equivalence $B_\alpha(x) < \infty \iff B_1(x) < \infty$ for all
$\alpha \in (0, 1]$ and $x \in \mathbb{R}$. -/
theorem brjunoFun_ne_top_iff_brjunoFun_one_ne_top_of_pos {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    brjunoFun α x ≠ ⊤ ↔ brjunoFun 1 x ≠ ⊤ :=
  (brjunoFun_ne_top_iff_classicalBrjunoSeries_ne_top_of_pos hα0 hα1 x).trans
    (brjunoFun_one_ne_top_iff_classicalBrjunoSeries_ne_top x).symm

end GeneralComparison

end Papers.arxiv_2401_17679
