module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Aditya Raut, "The maximum
   degree of the $r$th power of a sparse random graph", arXiv:2404.06410,
   https://arxiv.org/abs/2404.06410. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IteratedLog
public import Mathlib.Data.EReal.BigOperators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Iterated Logarithm Perturbation Estimates and Layer-Profile Entropy Bounds

This module develops the real-analytic and combinatorial optimization estimates underlying the
asymptotic analysis of the maximum degree of the $r$th power of a sparse Erdős–Rényi random graph
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.06410».targetDegree`, `Papers.«arxiv-2404.06410».targetDegree_pos`,
  `Papers.«arxiv-2404.06410».tendsto_targetDegree_atTop`: the asymptotic target degree scale
  $d_* = \frac{\log n}{\log_{(r+1)} n}$, its positivity, and its divergence for $r \ge 1$.
* `Papers.«arxiv-2404.06410».prod_range_iteratedLog_eq`,
  `Papers.«arxiv-2404.06410».iteratedLog_sub_ge`,
  `Papers.«arxiv-2404.06410».iteratedLog_div_ge`: quantitative additive and multiplicative
  perturbation lower bounds for iterated logarithms $\log_{(s)}(a - b)$ and $\log_{(s)}(a / b)$.
* `Papers.«arxiv-2404.06410».IsValidLayerProfile`,
  `Papers.«arxiv-2404.06410».IsPosLayerProfile`,
  `Papers.«arxiv-2404.06410».layerEntropy`,
  `Papers.«arxiv-2404.06410».layerEntropyEReal`,
  `Papers.«arxiv-2404.06410».layerTerm`,
  `Papers.«arxiv-2404.06410».abs_log_layerTerm_sub_le`: valid and strictly positive BFS sphere
  layer profiles $(\ell_1, \dots, \ell_r)$, their relative-entropy functional
  $\sum_{i=1}^r \ell_i \log(\ell_i / \ell_{i-1})$, and the Stirling approximation bound for
  $\log u_{\ell_1, \dots, \ell_r}$.
* `Papers.«arxiv-2404.06410».layerEntropy_ge_mul_iteratedLog_sub`,
  `Papers.«arxiv-2404.06410».layerEntropyEReal_ge_mul_iteratedLog_sub`: sharp universal lower
  bound $\sum_{i=1}^r \ell_i \log(\ell_i / \ell_{i-1}) \ge d \log_{(r)} d - 2 d$ via Fenchel–Young
  telescoping, both on valid integer profiles and unrestricted over `EReal`.
* `Papers.«arxiv-2404.06410».witnessProfile`,
  `Papers.«arxiv-2404.06410».witnessProfile_isPosLayerProfile`,
  `Papers.«arxiv-2404.06410».witnessProfile_sum_init_le`,
  `Papers.«arxiv-2404.06410».witnessProfile_sum_init_le_half`,
  `Papers.«arxiv-2404.06410».layerEntropy_witnessProfile_le`: explicit constructive layer profile
  achieving $\sum_{i=1}^r \ell_i \log(\ell_i / \ell_{i-1}) \le d \log_{(r)} d + 4 r d$.
* `Papers.«arxiv-2404.06410».iteratedLog_le_iteratedLog_succ_of_le_log`,
  `Papers.«arxiv-2404.06410».eventually_iteratedLog_half_targetDegree_ge`,
  `Papers.«arxiv-2404.06410».eventually_iteratedLog_targetDegree_ge`,
  `Papers.«arxiv-2404.06410».eventually_abs_mul_iteratedLog_sub_le_of_mem_Icc`,
  `Papers.«arxiv-2404.06410».eventually_abs_targetDegree_mul_iteratedLog_sub_le`: asymptotic
  evaluation $d_* \log_{(r)} d_* = (1 + o(1)) \log n$ and uniform shifted bounds for $r \ge 2$.

## Source correspondence

* `main.tex`:
  - Equation `\eqref{ul}` (line 277) and Equation `\eqref{bound}` (line 282):
    `layerTerm`, `layerEntropy`, `abs_log_layerTerm_sub_le`.
  - Lemma `\ref{lem2}` (`\label{lem2}`, lines 285–321):
    `layerEntropy_ge_mul_iteratedLog_sub`, `layerEntropyEReal_ge_mul_iteratedLog_sub`,
    `witnessProfile`, `layerEntropy_witnessProfile_le`.
  - Equation (line 325): `targetDegree`.
  - Lemma `\ref{log()}` (`\label{log()}`, lines 329–346): `iteratedLog_sub_ge`.
  - Corollary `\ref{cor1}` (`\label{cor1}`, lines 347–353): `iteratedLog_div_ge`.
  - Asymptotic identity $d_* \log_{(r)} d_* \sim \log n$ (lines 360–362, 375–376):
    `eventually_iteratedLog_targetDegree_ge`,
    `eventually_abs_targetDegree_mul_iteratedLog_sub_le`.
-/

public section

noncomputable section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2404_06410

/-! ### Asymptotic target degree scale -/

/-- The asymptotic target degree scale `d_* = log n / log_{(r + 1)} n` for the `r`th power of a
sparse random graph on `n` vertices. -/
def targetDegree (r n : ℕ) : ℝ :=
  Real.log (n : ℝ) / Real.iteratedLog (r + 1) (n : ℝ)

/-- Definitional expansion of `targetDegree`. -/
theorem targetDegree_def (r n : ℕ) :
    targetDegree r n = Real.log (n : ℝ) / Real.iteratedLog (r + 1) (n : ℝ) := by rfl

/-- At `r = 0`, `targetDegree 0 n = 1` for every `n ≥ 2`. -/
theorem targetDegree_zero_eq_one {n : ℕ} (hn : 2 ≤ n) : targetDegree 0 n = 1 := by
  have hn_pos : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn_pos).ne'
  rw [targetDegree_def, zero_add, Real.iteratedLog_one]
  exact div_self hlog_ne

/-- Strict positivity of `targetDegree r n` once `(n : ℝ) ≥ Real.iteratedExp (r + 1) 1`. -/
theorem targetDegree_pos {r n : ℕ} (hn : Real.iteratedExp (r + 1) 1 ≤ (n : ℝ)) :
    0 < targetDegree r n := by
  rw [targetDegree_def, ← Real.iteratedLog_one]
  exact div_pos (Real.iteratedLog_pos (by omega) hn) (Real.iteratedLog_pos le_rfl hn)

/-- Pointwise bound `Real.log x ≤ 2 * Real.sqrt x` for all `0 ≤ x`. -/
private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have h := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith

/-- Pointwise bound `Real.log x ≤ x` for all `0 < x`. -/
private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x :=
  (Real.log_le_sub_one_of_pos hx).trans (by linarith)

/-- Decreasing property of iterated logarithms in the iteration index: if `i ≤ j` and
`Real.iteratedExp j 0 < x`, then `Real.iteratedLog j x ≤ Real.iteratedLog i x`. -/
private lemma iteratedLog_le_of_le {i j : ℕ} (hij : i ≤ j) {x : ℝ}
    (hx : Real.iteratedExp j 0 < x) :
    Real.iteratedLog j x ≤ Real.iteratedLog i x := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hxm : Real.iteratedExp m 0 < x :=
      (Real.iteratedExp_lt_iteratedExp_succ m 0).trans hx
    have hpos : 0 < Real.iteratedLog m x := Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hxm
    rw [Real.iteratedLog_succ]
    exact (log_le_self_of_pos hpos).trans (ih hxm)

/-- Divergence of `targetDegree r n` to `+∞` as `n → +∞` for every `r ≥ 1`. -/
theorem tendsto_targetDegree_atTop {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (targetDegree r) atTop atTop := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hsqrt : Tendsto (fun n : ℕ ↦ √(Real.log (n : ℝ)) / 2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hlog).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' _ ?_ hsqrt
  have hev : ∀ᶠ n : ℕ in atTop, Real.iteratedExp (r + 1) 1 ≤ (n : ℝ) :=
    hcast.eventually (eventually_ge_atTop _)
  filter_upwards [hev] with n hn
  have h0 : Real.iteratedExp (r + 1) 0 < (n : ℝ) :=
    (Real.iteratedExp_zero_lt_one (r + 1)).trans_le hn
  have hr0 : Real.iteratedExp r 0 < (n : ℝ) :=
    (Real.iteratedExp_lt_iteratedExp_succ r 0).trans h0
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    rw [← Real.iteratedLog_one]
    exact Real.iteratedLog_pos (by omega) hn
  have hden_pos : 0 < Real.iteratedLog (r + 1) (n : ℝ) := Real.iteratedLog_pos le_rfl hn
  have hr_pos : 0 < Real.iteratedLog r (n : ℝ) := Real.iteratedLog_pos (by omega) hn
  have hle_log : Real.iteratedLog r (n : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← Real.iteratedLog_one]
    exact iteratedLog_le_of_le hr hr0
  have hden_le : Real.iteratedLog (r + 1) (n : ℝ) ≤ 2 * √(Real.log (n : ℝ)) := by
    rw [Real.iteratedLog_succ]
    calc
      Real.log (Real.iteratedLog r (n : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
        Real.log_le_log hr_pos hle_log
      _ ≤ 2 * √(Real.log (n : ℝ)) := log_le_two_mul_sqrt hlog_pos.le
  rw [targetDegree_def, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
  calc
    √(Real.log (n : ℝ)) * Real.iteratedLog (r + 1) (n : ℝ)
      ≤ √(Real.log (n : ℝ)) * (2 * √(Real.log (n : ℝ))) := by gcongr
    _ = (√(Real.log (n : ℝ)) * √(Real.log (n : ℝ))) * 2 := by ring
    _ = Real.log (n : ℝ) * 2 := by rw [Real.mul_self_sqrt hlog_pos.le]

/-! ### Iterated-logarithm perturbation bounds -/

/-- Factorization of `∏ j ∈ Finset.range s, Real.iteratedLog j a` as
`a * Real.iteratedLogProduct (s - 1) a` for `s ≥ 1`. -/
theorem prod_range_iteratedLog_eq {s : ℕ} (hs : 1 ≤ s) (a : ℝ) :
    (∏ j ∈ Finset.range s, Real.iteratedLog j a) = a * Real.iteratedLogProduct (s - 1) a := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (by omega), Real.iteratedLogProduct_succ, mul_assoc]

/-- Lower bound `Real.log (3 / 4) ≥ -1` from `Real.exp 1 ≥ 2`. -/
private lemma neg_one_le_log_three_fourths : (-1 : ℝ) ≤ Real.log (3 / 4) := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_neg : Real.exp (-1) ≤ 3 / 4 := by
    rw [Real.exp_neg]
    calc
      (Real.exp 1)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hexp1
      _ ≤ 3 / 4 := by norm_num
  calc
    (-1 : ℝ) = Real.log (Real.exp (-1)) := (Real.log_exp (-1)).symm
    _ ≤ Real.log (3 / 4) := Real.log_le_log (Real.exp_pos _) hexp_neg

/-- Stepwise retention bound for `Real.iteratedLog j x` when `x ≥ (3 / 4) * a` and
`a ≥ Real.iteratedExp (s - 1) (4 * s)`. -/
private lemma iteratedLog_ge_factor_of_ge {s j : ℕ} (hs : 1 ≤ s) (hjs : j ≤ s - 1)
    {a x : ℝ} (ha : Real.iteratedExp (s - 1) (4 * (s : ℝ)) ≤ a) (hx : (3 / 4) * a ≤ x) :
    (if j = 0 then (3 / 4 : ℝ) else 1 - 1 / (4 * (s : ℝ))) * Real.iteratedLog j a ≤
      Real.iteratedLog j x := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have h4s_pos : (4 : ℝ) ≤ 4 * (s : ℝ) := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have ha_ge : ∀ m ≤ s - 1, 4 * (s : ℝ) ≤ Real.iteratedLog m a := by
    intro m hm
    have h0 : Real.iteratedExp (s - 1) 0 < Real.iteratedExp (s - 1) (4 * (s : ℝ)) :=
      Real.strictMono_iteratedExp (s - 1) (by linarith)
    have hmono : Real.iteratedLog m (Real.iteratedExp (s - 1) (4 * (s : ℝ))) ≤
        Real.iteratedLog m a :=
      Real.monotoneOn_iteratedLog m
        ((Real.iteratedExp_le_of_le hm 0).trans_lt h0)
        (((Real.iteratedExp_le_of_le hm 0).trans_lt h0).trans_le ha) ha
    rw [Real.iteratedLog_iteratedExp_of_le hm] at hmono
    exact (Real.iteratedExp_le_of_le (Nat.zero_le _) (4 * (s : ℝ))).trans hmono
  induction j with
  | zero => simpa using hx
  | succ m ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hm : m ≤ s - 1 := by omega
    have ihm := ih hm
    let c : ℝ := if m = 0 then (3 / 4 : ℝ) else 1 - 1 / (4 * (s : ℝ))
    have hc_ge : (3 / 4 : ℝ) ≤ c := by
      dsimp [c]
      split_ifs with hm0
      · exact le_rfl
      · have hinv : 1 / (4 * (s : ℝ)) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) h4s_pos
        linarith
    have hc_pos : 0 < c := by linarith
    have ham_pos : 0 < Real.iteratedLog m a := by linarith [ha_ge m hm]
    have hlog_c : (-1 : ℝ) ≤ Real.log c :=
      neg_one_le_log_three_fourths.trans (Real.log_le_log (by norm_num) hc_ge)
    have ham1 : 4 * (s : ℝ) ≤ Real.iteratedLog (m + 1) a := ha_ge (m + 1) hjs
    have hdiv : 1 ≤ Real.iteratedLog (m + 1) a / (4 * (s : ℝ)) :=
      (le_div_iff₀ (by linarith)).mpr (by linarith)
    rw [Real.iteratedLog_succ]
    calc
      (1 - 1 / (4 * (s : ℝ))) * Real.iteratedLog (m + 1) a
        = Real.iteratedLog (m + 1) a - Real.iteratedLog (m + 1) a / (4 * (s : ℝ)) := by ring
      _ ≤ Real.iteratedLog (m + 1) a - 1 := by linarith
      _ ≤ Real.iteratedLog (m + 1) a + Real.log c := by linarith
      _ = Real.log (c * Real.iteratedLog m a) := by
          rw [Real.iteratedLog_succ, Real.log_mul hc_pos.ne' ham_pos.ne', add_comm]
      _ ≤ Real.log (Real.iteratedLog m x) :=
          Real.log_le_log (mul_pos hc_pos ham_pos) ihm

/-- Quantitative additive perturbation lower bound for iterated logarithms: for `s ≥ 1`,
`a ≥ Real.iteratedExp (s - 1) (4 * s)`, and `0 ≤ b ≤ a / 4`,
`Real.iteratedLog s (a - b) ≥ Real.iteratedLog s a - 2 * s * b / ∏_{j < s} Real.iteratedLog j a`. -/
theorem iteratedLog_sub_ge {s : ℕ} (hs : 1 ≤ s) {a b : ℝ}
    (ha : Real.iteratedExp (s - 1) (4 * (s : ℝ)) ≤ a) (hb0 : 0 ≤ b) (hb : b ≤ a / 4) :
    Real.iteratedLog s a - 2 * (s : ℝ) * b / (∏ j ∈ Finset.range s, Real.iteratedLog j a) ≤
      Real.iteratedLog s (a - b) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  simp only [Nat.add_sub_cancel] at ha
  set S : ℝ := ((k + 1 : ℕ) : ℝ)
  have hS1 : 1 ≤ S := by
    dsimp [S]
    exact_mod_cast hs
  have h4S : (4 : ℝ) ≤ 4 * S := by linarith
  have ha_pos : 0 < a := by
    have h := (Real.iteratedExp_le_of_le (Nat.zero_le k) (4 * S)).trans ha
    rw [Real.iteratedExp_zero] at h
    linarith
  have hprod_a_pos : 0 < ∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp1 : Real.iteratedExp k 1 ≤ a :=
      (Real.strictMono_iteratedExp k (by linarith : (1 : ℝ) < 4 * S)).le.trans ha
    exact Real.iteratedLog_pos hjk hexp1
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · simp
  have hab_lt : a - b < a := by linarith
  have hx_exp : ∀ x ∈ Set.Icc (a - b) a, Real.iteratedExp k 0 < x := by
    intro x hx
    have hx_ge : (3 / 4) * a ≤ x := by linarith [hx.1]
    rcases k with _ | m
    · simp only [Real.iteratedExp_zero]
      linarith
    · have hexp_step : Real.iteratedExp m 0 + 1 ≤ Real.iteratedExp m (4 * S) :=
        (Real.iteratedExp_zero_add_one_le_one m).trans
          (Real.strictMono_iteratedExp m (by linarith : (1 : ℝ) < 4 * S)).le
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hmul2 : Real.iteratedExp (m + 1) 0 * 2 ≤ a := by
        calc
          Real.iteratedExp (m + 1) 0 * 2
            ≤ Real.exp (Real.iteratedExp m 0) * Real.exp 1 := by
                rw [Real.iteratedExp_succ]
                gcongr
          _ = Real.exp (Real.iteratedExp m 0 + 1) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (Real.iteratedExp m (4 * S)) := Real.exp_le_exp.mpr hexp_step
          _ = Real.iteratedExp (m + 1) (4 * S) := (Real.iteratedExp_succ _ _).symm
          _ ≤ a := ha
      linarith
  have hcont : ContinuousOn (Real.iteratedLog (k + 1)) (Set.Icc (a - b) a) :=
    (Real.contDiffOn_iteratedLog_succ (n := 0) k).continuousOn.mono hx_exp
  have hderiv : ∀ x ∈ Set.Ioo (a - b) a,
      HasDerivAt (Real.iteratedLog (k + 1))
        (∏ j ∈ Finset.range (k + 1), (Real.iteratedLog j x)⁻¹) x := fun x hx ↦
    Real.hasDerivAt_iteratedLog k (hx_exp x ⟨hx.1.le, hx.2.le⟩)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (Real.iteratedLog (k + 1))
    (fun x ↦ ∏ j ∈ Finset.range (k + 1), (Real.iteratedLog j x)⁻¹) hab_lt hcont hderiv
  have hc_ge : (3 / 4) * a ≤ c := by linarith [hc_mem.1]
  have hprod_c_ge : (1 / 2) * (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a) ≤
      ∏ j ∈ Finset.range (k + 1), Real.iteratedLog j c := by
    let u : ℝ := 1 / (4 * S)
    have hu0 : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4S
    have hfactor : ∀ j ∈ Finset.range (k + 1),
        (if j = 0 then (3 / 4 : ℝ) else 1 - u) * Real.iteratedLog j a ≤ Real.iteratedLog j c := by
      intro j hj
      have hj_lt : j < k + 1 := Finset.mem_range.mp hj
      have hjk : j ≤ (k + 1) - 1 := by omega
      exact iteratedLog_ge_factor_of_ge hs hjk ha hc_ge
    have hnonneg : ∀ j ∈ Finset.range (k + 1),
        0 ≤ (if j = 0 then (3 / 4 : ℝ) else 1 - u) * Real.iteratedLog j a := by
      intro j hj
      refine mul_nonneg (by split_ifs <;> linarith) ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp1 : Real.iteratedExp k 1 ≤ a :=
        (Real.strictMono_iteratedExp k (by linarith : (1 : ℝ) < 4 * S)).le.trans ha
      exact (Real.iteratedLog_pos hjk hexp1).le
    have hprod_split :
        (∏ j ∈ Finset.range (k + 1),
          (if j = 0 then (3 / 4 : ℝ) else 1 - u) * Real.iteratedLog j a) =
          ((3 / 4 : ℝ) * (1 - u) ^ k) * ∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a := by
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_range_succ']
      simp
      ring
    have hbern : 3 / 4 ≤ (1 - u) ^ k := by
      have h1 : 1 + (k : ℝ) * (-u) ≤ (1 + (-u)) ^ k :=
        one_add_mul_le_pow (by linarith) k
      have hku : (k : ℝ) * u ≤ 1 / 4 := by
        have hkS : (k : ℝ) ≤ S := by dsimp [S]; exact_mod_cast Nat.le_succ k
        calc
          (k : ℝ) * (1 / (4 * S)) ≤ S * (1 / (4 * S)) := by gcongr
          _ = 1 / 4 := by field_simp
      rw [sub_eq_add_neg]
      linarith
    calc
      (1 / 2) * (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a)
        ≤ ((3 / 4 : ℝ) * (3 / 4)) * (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a) := by
            gcongr; norm_num
      _ ≤ ((3 / 4 : ℝ) * (1 - u) ^ k) * (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a) := by
            gcongr
      _ = ∏ j ∈ Finset.range (k + 1),
            ((if j = 0 then (3 / 4 : ℝ) else 1 - u) * Real.iteratedLog j a) := hprod_split.symm
      _ ≤ ∏ j ∈ Finset.range (k + 1), Real.iteratedLog j c := Finset.prod_le_prod₀ hnonneg hfactor
  have hslope_le : (Real.iteratedLog (k + 1) a - Real.iteratedLog (k + 1) (a - b)) / b ≤
      2 / (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a) := by
    have hsub_eq : a - (a - b) = b := by ring
    rw [hsub_eq] at hc_eq
    have hinv : (∏ j ∈ Finset.range (k + 1), (Real.iteratedLog j c)⁻¹) =
        (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j c)⁻¹ :=
      Finset.prod_inv_distrib (s := Finset.range (k + 1)) (f := fun j ↦ Real.iteratedLog j c)
    rw [← hc_eq, hinv]
    have hpos_half : 0 < (1 / 2 : ℝ) * ∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a :=
      mul_pos (by norm_num) hprod_a_pos
    calc
      (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j c)⁻¹
        ≤ ((1 / 2 : ℝ) * ∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a)⁻¹ :=
            inv_anti₀ hpos_half hprod_c_ge
      _ = 2 / (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a) := by field_simp
  have hdiff_le : Real.iteratedLog (k + 1) a - Real.iteratedLog (k + 1) (a - b) ≤
      2 * b / (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a) := by
    have := (div_le_iff₀ hb_pos).mp hslope_le
    calc
      Real.iteratedLog (k + 1) a - Real.iteratedLog (k + 1) (a - b)
        ≤ 2 / (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a) * b := this
      _ = 2 * b / (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a) := by ring
  have hmul_S : 2 * b / (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a) ≤
      2 * S * b / (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j a) := by
    have h2 : 2 * b ≤ 2 * S * b := by nlinarith
    exact div_le_div_of_nonneg_right h2 hprod_a_pos.le
  linarith

/-- Quantitative multiplicative perturbation lower bound for iterated logarithms: for `s ≥ 2`,
`a ≥ Real.iteratedExp (s - 1) (4 * (s - 1))`, `1 ≤ b`, and `Real.log b ≤ Real.log a / 4`,
`Real.iteratedLog s (a / b) ≥ Real.iteratedLog s a -
  2 * (s - 1) * Real.log b / Real.iteratedLogProduct (s - 1) a`. -/
theorem iteratedLog_div_ge {s : ℕ} (hs : 2 ≤ s) {a b : ℝ}
    (ha : Real.iteratedExp (s - 1) (4 * ((s - 1 : ℕ) : ℝ)) ≤ a)
    (hb1 : 1 ≤ b) (hlog : Real.log b ≤ Real.log a / 4) :
    Real.iteratedLog s a -
        2 * ((s - 1 : ℕ) : ℝ) * Real.log b / Real.iteratedLogProduct (s - 1) a ≤
      Real.iteratedLog s (a / b) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  have hs1 : 1 ≤ k + 1 := by omega
  have hsub_idx : k + 2 - 1 = k + 1 := by omega
  rw [hsub_idx] at ha ⊢
  have ha_pos : 0 < a :=
    (Real.iteratedExp_pos hs1 (4 * ((k + 1 : ℕ) : ℝ))).trans_le ha
  have hb_pos : 0 < b := zero_lt_one.trans_le hb1
  have halog : Real.iteratedExp ((k + 1) - 1) (4 * ((k + 1 : ℕ) : ℝ)) ≤ Real.log a := by
    simp only [Nat.add_sub_cancel]
    rw [Real.iteratedExp_succ] at ha
    calc
      Real.iteratedExp k (4 * ((k + 1 : ℕ) : ℝ))
        = Real.log (Real.exp (Real.iteratedExp k (4 * ((k + 1 : ℕ) : ℝ)))) :=
            (Real.log_exp _).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos _) ha
  have hsub := iteratedLog_sub_ge hs1 halog (Real.log_nonneg hb1) hlog
  have hprod_eq : (∏ j ∈ Finset.range (k + 1), Real.iteratedLog j (Real.log a)) =
      Real.iteratedLogProduct (k + 1) a := by
    have hp := prod_range_iteratedLog_eq (by omega : 1 ≤ k + 2) a
    rw [hsub_idx] at hp
    conv_lhs at hp => rw [Finset.prod_range_succ']
    simp only [Real.iteratedLog_zero] at hp
    have hshift : (∏ j ∈ Finset.range (k + 1), Real.iteratedLog (j + 1) a) =
        ∏ j ∈ Finset.range (k + 1), Real.iteratedLog j (Real.log a) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.iteratedLog_one, ← Real.iteratedLog_add, add_comm]
    rw [hshift, mul_comm] at hp
    exact mul_left_cancel₀ ha_pos.ne' hp
  have hiter_eq : ∀ x : ℝ, Real.iteratedLog (k + 1) (Real.log x) = Real.iteratedLog (k + 2) x := by
    intro x
    rw [← Real.iteratedLog_one, ← Real.iteratedLog_add (k + 1) 1 x]
  rw [hprod_eq, hiter_eq a, ← Real.log_div ha_pos.ne' hb_pos.ne', hiter_eq (a / b)] at hsub
  exact hsub

/-! ### Layer profiles, Stirling approximation, and Fenchel–Young entropy lower bound -/

/-- A valid BFS sphere layer profile `(ℓ_0, ℓ_1, ..., ℓ_r)` of total degree `d` satisfies
`ℓ 0 = 1`, `∑_{i = 1}^r ℓ i = d`, and sphere-emptiness propagation `ℓ i = 0 → ℓ (i + 1) = 0`
for `1 ≤ i ≤ r - 1`. -/
def IsValidLayerProfile (r d : ℕ) (ℓ : ℕ → ℕ) : Prop :=
  ℓ 0 = 1 ∧ (∑ i ∈ Finset.Icc 1 r, ℓ i = d) ∧ ∀ i ∈ Finset.Icc 1 (r - 1), ℓ i = 0 → ℓ (i + 1) = 0

/-- Definitional expansion of `IsValidLayerProfile`. -/
theorem isValidLayerProfile_def (r d : ℕ) (ℓ : ℕ → ℕ) :
    IsValidLayerProfile r d ℓ =
      (ℓ 0 = 1 ∧ (∑ i ∈ Finset.Icc 1 r, ℓ i = d) ∧
        ∀ i ∈ Finset.Icc 1 (r - 1), ℓ i = 0 → ℓ (i + 1) = 0) := by rfl

/-- Characterization of `IsValidLayerProfile`. -/
@[simp, grind =]
theorem isValidLayerProfile_iff {r d : ℕ} {ℓ : ℕ → ℕ} :
    IsValidLayerProfile r d ℓ ↔
      ℓ 0 = 1 ∧ (∑ i ∈ Finset.Icc 1 r, ℓ i = d) ∧
        ∀ i ∈ Finset.Icc 1 (r - 1), ℓ i = 0 → ℓ (i + 1) = 0 := Iff.rfl

/-- A strictly positive BFS sphere layer profile of total degree `d` satisfies `ℓ 0 = 1`,
`∑_{i = 1}^r ℓ i = d`, and `1 ≤ ℓ i` for every `1 ≤ i ≤ r`. -/
def IsPosLayerProfile (r d : ℕ) (ℓ : ℕ → ℕ) : Prop :=
  ℓ 0 = 1 ∧ (∑ i ∈ Finset.Icc 1 r, ℓ i = d) ∧ ∀ i ∈ Finset.Icc 1 r, 1 ≤ ℓ i

/-- Definitional expansion of `IsPosLayerProfile`. -/
theorem isPosLayerProfile_def (r d : ℕ) (ℓ : ℕ → ℕ) :
    IsPosLayerProfile r d ℓ =
      (ℓ 0 = 1 ∧ (∑ i ∈ Finset.Icc 1 r, ℓ i = d) ∧ ∀ i ∈ Finset.Icc 1 r, 1 ≤ ℓ i) := by rfl

/-- Characterization of `IsPosLayerProfile`. -/
@[simp, grind =]
theorem isPosLayerProfile_iff {r d : ℕ} {ℓ : ℕ → ℕ} :
    IsPosLayerProfile r d ℓ ↔
      ℓ 0 = 1 ∧ (∑ i ∈ Finset.Icc 1 r, ℓ i = d) ∧ ∀ i ∈ Finset.Icc 1 r, 1 ≤ ℓ i := Iff.rfl

/-- Every strictly positive layer profile is a valid layer profile. -/
theorem IsPosLayerProfile.isValidLayerProfile {r d : ℕ} {ℓ : ℕ → ℕ}
    (h : IsPosLayerProfile r d ℓ) : IsValidLayerProfile r d ℓ := by
  rcases isPosLayerProfile_iff.mp h with ⟨h0, hsum, hpos⟩
  refine isValidLayerProfile_iff.mpr ⟨h0, hsum, fun i hi hzero ↦ ?_⟩
  rw [Finset.mem_Icc] at hi
  have h1 : 1 ≤ ℓ i := hpos i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
  omega

/-- The real-valued layer relative-entropy functional
`∑_{i = 1}^r ℓ_i * log (ℓ_i / ℓ_{i - 1})`. -/
def layerEntropy (r : ℕ) (ℓ : ℕ → ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 r, (ℓ i : ℝ) * Real.log ((ℓ i : ℝ) / (ℓ (i - 1) : ℝ))

/-- Definitional expansion of `layerEntropy`. -/
theorem layerEntropy_def (r : ℕ) (ℓ : ℕ → ℕ) :
    layerEntropy r ℓ =
      ∑ i ∈ Finset.Icc 1 r, (ℓ i : ℝ) * Real.log ((ℓ i : ℝ) / (ℓ (i - 1) : ℝ)) := by rfl

/-- At `r = 0`, `layerEntropy 0 ℓ = 0`. -/
@[simp]
theorem layerEntropy_zero (ℓ : ℕ → ℕ) : layerEntropy 0 ℓ = 0 := by
  simp [layerEntropy_def]

/-- The extended-real layer relative-entropy functional, assigning `0` when `ℓ_i = 0` and `⊤`
when `ℓ_i > 0` with `ℓ_{i - 1} = 0`. -/
def layerEntropyEReal (r : ℕ) (ℓ : ℕ → ℕ) : EReal :=
  ∑ i ∈ Finset.Icc 1 r,
    if ℓ i = 0 then 0
    else if ℓ (i - 1) = 0 then ⊤
    else (((ℓ i : ℝ) * Real.log ((ℓ i : ℝ) / (ℓ (i - 1) : ℝ)) : ℝ) : EReal)

/-- Definitional expansion of `layerEntropyEReal`. -/
theorem layerEntropyEReal_def (r : ℕ) (ℓ : ℕ → ℕ) :
    layerEntropyEReal r ℓ =
      ∑ i ∈ Finset.Icc 1 r,
        if ℓ i = 0 then 0
        else if ℓ (i - 1) = 0 then ⊤
        else (((ℓ i : ℝ) * Real.log ((ℓ i : ℝ) / (ℓ (i - 1) : ℝ)) : ℝ) : EReal) := by rfl

/-- On any valid layer profile, `layerEntropyEReal r ℓ` coincides with
`(layerEntropy r ℓ : EReal)`. -/
theorem layerEntropyEReal_eq_coe_of_isValidLayerProfile {r d : ℕ} {ℓ : ℕ → ℕ}
    (hℓ : IsValidLayerProfile r d ℓ) :
    layerEntropyEReal r ℓ = (layerEntropy r ℓ : EReal) := by
  rcases isValidLayerProfile_iff.mp hℓ with ⟨h0, _, hprop⟩
  rw [layerEntropyEReal_def, layerEntropy_def, EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  split_ifs with hi0 hiprev
  · simp [hi0]
  · exfalso
    rcases eq_or_lt_of_le hi.1 with rfl | hi2
    · simp [h0] at hiprev
    · exact hi0 (by
        have hstep := hprop (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hiprev
        rwa [Nat.sub_add_cancel (by omega)] at hstep)
  · rfl

/-- The idealized Poisson–multinomial BFS layer profile term
`u_{ℓ_1, ..., ℓ_r} = c^d e^{-c (1 + d - ℓ_r)} / (∏_{i=1}^r ℓ_i!) * ∏_{i=1}^{r-1} ℓ_i^{ℓ_{i+1}}`. -/
def layerTerm (c : ℝ) (r : ℕ) (ℓ : ℕ → ℕ) : ℝ :=
  let d := ∑ i ∈ Finset.Icc 1 r, ℓ i
  c ^ d * Real.exp (-c * (1 + (d : ℝ) - (ℓ r : ℝ))) /
    (∏ i ∈ Finset.Icc 1 r, ((ℓ i).factorial : ℝ)) *
    (∏ i ∈ Finset.Icc 1 (r - 1), ((ℓ i : ℝ) ^ (ℓ (i + 1))))

/-- Definitional expansion of `layerTerm`. -/
theorem layerTerm_def (c : ℝ) (r : ℕ) (ℓ : ℕ → ℕ) :
    layerTerm c r ℓ =
      let d := ∑ i ∈ Finset.Icc 1 r, ℓ i
      c ^ d * Real.exp (-c * (1 + (d : ℝ) - (ℓ r : ℝ))) /
        (∏ i ∈ Finset.Icc 1 r, ((ℓ i).factorial : ℝ)) *
        (∏ i ∈ Finset.Icc 1 (r - 1), ((ℓ i : ℝ) ^ (ℓ (i + 1)))) := by rfl

/-- Strict positivity of `layerTerm c r ℓ` for `c > 0` and any strictly positive layer profile. -/
theorem layerTerm_pos {c : ℝ} (hc : 0 < c) {r d : ℕ} {ℓ : ℕ → ℕ}
    (hℓ : IsPosLayerProfile r d ℓ) : 0 < layerTerm c r ℓ := by
  rcases isPosLayerProfile_iff.mp hℓ with ⟨_, _, hpos⟩
  rw [layerTerm_def]
  dsimp only
  have hfac : 0 < ∏ i ∈ Finset.Icc 1 r, ((ℓ i).factorial : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow : 0 < ∏ i ∈ Finset.Icc 1 (r - 1), ((ℓ i : ℝ) ^ (ℓ (i + 1))) := by
    refine Finset.prod_pos fun i hi ↦ pow_pos (Nat.cast_pos.mpr ?_) _
    rw [Finset.mem_Icc] at hi
    exact hpos i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
  exact mul_pos (div_pos (mul_pos (pow_pos hc _) (Real.exp_pos _)) hfac) hpow

/-- Elementary two-sided Stirling bound `0 ≤ n * log n - log (n!) ≤ n` for every `n ≥ 1`. -/
private lemma sub_log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (n : ℝ) * Real.log (n : ℝ) - Real.log (n.factorial : ℝ) ∧
      (n : ℝ) * Real.log (n : ℝ) - Real.log (n.factorial : ℝ) ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  constructor
  · have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have hlog := Real.log_le_log hfac_pos hle
    rw [Real.log_pow] at hlog
    linarith
  · have hexp := Real.pow_div_factorial_le_exp (n : ℝ) hn_pos.le n
    have hmul : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hexp
    have hlog := Real.log_le_log (pow_pos hn_pos n) hmul
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp] at hlog
    linarith

/-- Quantitative Stirling approximation for `Real.log (layerTerm c r ℓ)` on strictly positive
profiles: `|log u_{ℓ_1, ..., ℓ_r} - (d log c - c(1 + d - ℓ_r) - layerEntropy r ℓ)| ≤ d`. -/
theorem abs_log_layerTerm_sub_le {c : ℝ} (hc : 0 < c) {r d : ℕ} (hr : 1 ≤ r) {ℓ : ℕ → ℕ}
    (hℓ : IsPosLayerProfile r d ℓ) :
    |Real.log (layerTerm c r ℓ) -
        ((d : ℝ) * Real.log c - c * (1 + (d : ℝ) - (ℓ r : ℝ)) - layerEntropy r ℓ)| ≤ (d : ℝ) := by
  rcases isPosLayerProfile_iff.mp hℓ with ⟨h0, hsum, hpos⟩
  rw [layerTerm_def]
  dsimp only
  rw [hsum]
  have hfac_pos : ∀ i ∈ Finset.Icc 1 r, (0 : ℝ) < ((ℓ i).factorial : ℝ) :=
    fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow_pos : ∀ i ∈ Finset.Icc 1 (r - 1), (0 : ℝ) < (ℓ i : ℝ) ^ (ℓ (i + 1)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact pow_pos (Nat.cast_pos.mpr (hpos i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩))) _
  have hnum_pos : 0 < c ^ d * Real.exp (-c * (1 + (d : ℝ) - (ℓ r : ℝ))) :=
    mul_pos (pow_pos hc d) (Real.exp_pos _)
  have hden_pos : 0 < ∏ i ∈ Finset.Icc 1 r, ((ℓ i).factorial : ℝ) := Finset.prod_pos hfac_pos
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 (r - 1), ((ℓ i : ℝ) ^ (ℓ (i + 1))) :=
    Finset.prod_pos hpow_pos
  rw [Real.log_mul (div_pos hnum_pos hden_pos).ne' hprod_pos.ne',
    Real.log_div hnum_pos.ne' hden_pos.ne',
    Real.log_mul (pow_pos hc d).ne' (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp,
    Real.log_prod (fun i hi ↦ (hfac_pos i hi).ne'),
    Real.log_prod (fun i hi ↦ (hpow_pos i hi).ne')]
  have hpow_sum : (∑ i ∈ Finset.Icc 1 (r - 1), Real.log ((ℓ i : ℝ) ^ (ℓ (i + 1)))) =
      ∑ i ∈ Finset.Icc 1 r, (ℓ i : ℝ) * Real.log (ℓ (i - 1) : ℝ) := by
    have hlog_pow : (∑ i ∈ Finset.Icc 1 (r - 1), Real.log ((ℓ i : ℝ) ^ (ℓ (i + 1)))) =
        ∑ i ∈ Finset.Icc 1 (r - 1), (ℓ (i + 1) : ℝ) * Real.log (ℓ i : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ Real.log_pow _ _
    rw [hlog_pow]
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simp only [Nat.add_sub_cancel]
    have hbij : (∑ i ∈ Finset.Icc 1 m, (ℓ (i + 1) : ℝ) * Real.log (ℓ i : ℝ)) =
        ∑ j ∈ Finset.Icc 2 (m + 1), (ℓ j : ℝ) * Real.log (ℓ (j - 1) : ℝ) := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun j hj ↦ ⟨j - 1, ?_, by rw [Finset.mem_Icc] at hj; omega⟩) (fun i _ ↦ by simp)
      · rw [Finset.mem_Icc] at hi ⊢; omega
      · rw [Finset.mem_Icc] at hj ⊢; omega
    rw [hbij]
    have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, h0, Nat.cast_one, Real.log_one,
      mul_zero, zero_add]
  have hent_eq : layerEntropy r ℓ =
      (∑ i ∈ Finset.Icc 1 r, (ℓ i : ℝ) * Real.log (ℓ i : ℝ)) -
        ∑ i ∈ Finset.Icc 1 r, (ℓ i : ℝ) * Real.log (ℓ (i - 1) : ℝ) := by
    rw [layerEntropy_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_pos : (0 : ℝ) < (ℓ i : ℝ) := Nat.cast_pos.mpr (hpos i hi)
    have hiprev_pos : (0 : ℝ) < (ℓ (i - 1) : ℝ) := by
      rw [Finset.mem_Icc] at hi
      rcases eq_or_lt_of_le hi.1 with rfl | hi2
      · simp [h0]
      · exact Nat.cast_pos.mpr (hpos (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    rw [Real.log_div hi_pos.ne' hiprev_pos.ne', mul_sub]
  rw [hpow_sum, hent_eq]
  have hdiff : (d : ℝ) * Real.log c + -c * (1 + (d : ℝ) - (ℓ r : ℝ)) -
        (∑ i ∈ Finset.Icc 1 r, Real.log ((ℓ i).factorial : ℝ)) +
        (∑ i ∈ Finset.Icc 1 r, (ℓ i : ℝ) * Real.log (ℓ (i - 1) : ℝ)) -
        ((d : ℝ) * Real.log c - c * (1 + (d : ℝ) - (ℓ r : ℝ)) -
          ((∑ i ∈ Finset.Icc 1 r, (ℓ i : ℝ) * Real.log (ℓ i : ℝ)) -
            ∑ i ∈ Finset.Icc 1 r, (ℓ i : ℝ) * Real.log (ℓ (i - 1) : ℝ))) =
      ∑ i ∈ Finset.Icc 1 r,
        ((ℓ i : ℝ) * Real.log (ℓ i : ℝ) - Real.log ((ℓ i).factorial : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  have h0_le : 0 ≤ ∑ i ∈ Finset.Icc 1 r,
      ((ℓ i : ℝ) * Real.log (ℓ i : ℝ) - Real.log ((ℓ i).factorial : ℝ)) :=
    Finset.sum_nonneg fun i hi ↦ (sub_log_factorial_bounds (hpos i hi)).1
  have hle_d : (∑ i ∈ Finset.Icc 1 r,
      ((ℓ i : ℝ) * Real.log (ℓ i : ℝ) - Real.log ((ℓ i).factorial : ℝ))) ≤ (d : ℝ) := by
    calc
      (∑ i ∈ Finset.Icc 1 r,
          ((ℓ i : ℝ) * Real.log (ℓ i : ℝ) - Real.log ((ℓ i).factorial : ℝ)))
        ≤ ∑ i ∈ Finset.Icc 1 r, (ℓ i : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ (sub_log_factorial_bounds (hpos i hi)).2
      _ = ((∑ i ∈ Finset.Icc 1 r, ℓ i : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
      _ = (d : ℝ) := by rw [hsum]
  rw [abs_of_nonneg h0_le]
  exact hle_d

/-- Pointwise Fenchel–Young inequality `(A + 1) * x - exp A * y ≤ x * log (x / y)` for natural
numbers `x, y` satisfying `y = 0 → x = 0` and any `A : ℝ`. -/
private lemma fenchel_young_step {x y : ℕ} (hxy : y = 0 → x = 0) (A : ℝ) :
    (A + 1) * (x : ℝ) - Real.exp A * (y : ℝ) ≤
      (x : ℝ) * Real.log ((x : ℝ) / (y : ℝ)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [Nat.cast_zero, mul_zero, zero_div, Real.log_zero, zero_sub, Left.neg_nonpos_iff]
    positivity
  · have hy0 : y ≠ 0 := fun hy ↦ hx0 (hxy hy)
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx0)
    have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy0)
    have hu_pos : 0 < (y : ℝ) * Real.exp A / (x : ℝ) :=
      div_pos (mul_pos hy_pos (Real.exp_pos A)) hx_pos
    have hlog := Real.log_le_sub_one_of_pos hu_pos
    rw [Real.log_div (mul_pos hy_pos (Real.exp_pos A)).ne' hx_pos.ne',
      Real.log_mul hy_pos.ne' (Real.exp_pos A).ne', Real.log_exp] at hlog
    have hmul : (x : ℝ) * (Real.log (y : ℝ) + A - Real.log (x : ℝ)) ≤
        (x : ℝ) * ((y : ℝ) * Real.exp A / (x : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hlog hx_pos.le
    have hrhs : (x : ℝ) * ((y : ℝ) * Real.exp A / (x : ℝ) - 1) =
        Real.exp A * (y : ℝ) - (x : ℝ) := by
      field_simp
    have hlhs : (x : ℝ) * Real.log ((x : ℝ) / (y : ℝ)) =
        (x : ℝ) * (Real.log (x : ℝ) - Real.log (y : ℝ)) := by
      rw [Real.log_div hx_pos.ne' hy_pos.ne']
    linarith

/-- Sharp universal relative-entropy lower bound on valid integer layer profiles: for `r ≥ 1` and
`d ≥ Real.iteratedExp r 2`, `layerEntropy r ℓ ≥ d * Real.iteratedLog r d - 2 * d`. -/
theorem layerEntropy_ge_mul_iteratedLog_sub {r d : ℕ} (hr : 1 ≤ r)
    (hd : Real.iteratedExp r 2 ≤ (d : ℝ)) {ℓ : ℕ → ℕ}
    (hℓ : IsValidLayerProfile r d ℓ) :
    (d : ℝ) * Real.iteratedLog r (d : ℝ) - 2 * (d : ℝ) ≤ layerEntropy r ℓ := by
  rcases isValidLayerProfile_iff.mp hℓ with ⟨h0, hsum, hprop⟩
  have hd_gt_zero_exp : Real.iteratedExp r 0 < (d : ℝ) :=
    (Real.strictMono_iteratedExp r (by norm_num : (0 : ℝ) < 2)).trans_le hd
  have hd_pos : 0 < (d : ℝ) :=
    (Real.iteratedExp_pos hr 2).trans_le hd
  set M : ℝ := Real.iteratedLog r (d : ℝ) - 2
  let B : ℕ → ℝ := fun k ↦ Nat.rec M (fun _ bk ↦ Real.exp bk + M) k
  have hB_zero : B 0 = M := rfl
  have hB_succ : ∀ k, B (k + 1) = Real.exp (B k) + M := fun _ ↦ rfl
  let g : ℕ → ℝ := fun i ↦ if i ≤ r then Real.exp (B (r - i)) * (ℓ (i - 1) : ℝ) else 0
  have htel_step : ∀ i ∈ Finset.Icc 1 r,
      (M + 1) * (ℓ i : ℝ) + (g (i + 1) - g i) ≤
        (ℓ i : ℝ) * Real.log ((ℓ i : ℝ) / (ℓ (i - 1) : ℝ)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hxy : ℓ (i - 1) = 0 → ℓ i = 0 := by
      rcases eq_or_lt_of_le hi.1 with rfl | hi2
      · simp [h0]
      · intro hiprev
        have hstep := hprop (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hiprev
        rwa [Nat.sub_add_cancel (by omega)] at hstep
    have hfy := fenchel_young_step hxy (B (r - i))
    have hgi : g i = Real.exp (B (r - i)) * (ℓ (i - 1) : ℝ) := by
      dsimp [g]; rw [ite_eq_left_iff]; intro h; omega
    rcases lt_or_eq_of_le hi.2 with hi_lt | hi_eq
    · have hgi1 : g (i + 1) = Real.exp (B (r - (i + 1))) * (ℓ i : ℝ) := by
        dsimp [g]; rw [ite_eq_left_iff]; intro h; omega
      have hr_sub : r - i = (r - (i + 1)) + 1 := by omega
      rw [hr_sub, hB_succ] at hfy hgi
      rw [hgi, hgi1]
      linarith
    · rw [hi_eq] at hfy hgi ⊢
      have hgr1 : g (r + 1) = 0 := by
        dsimp [g]; rw [ite_eq_right_iff]; intro h; omega
      rw [Nat.sub_self, hB_zero] at hfy hgi
      rw [hgi, hgr1]
      linarith
  have hsum_tel : (M + 1) * (d : ℝ) - Real.exp (B (r - 1)) ≤ layerEntropy r ℓ := by
    have hsum_le := Finset.sum_le_sum htel_step
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hsum] at hsum_le
    have hIco : Finset.Icc 1 r = Finset.Ico 1 (r + 1) := rfl
    rw [hIco, Finset.sum_Ico_sub g (by omega : 1 ≤ r + 1)] at hsum_le
    have hg1 : g 1 = Real.exp (B (r - 1)) := by
      dsimp [g]
      simp [hr, h0]
    have hgr1 : g (r + 1) = 0 := by
      dsimp [g]
      rw [ite_eq_right_iff]
      intro h
      omega
    rw [hgr1, hg1] at hsum_le
    rw [layerEntropy_def, hIco]
    linarith
  have hB_bound : ∀ k ≤ r - 1, B k ≤ Real.iteratedLog (r - k) (d : ℝ) - 2 := by
    intro k hk
    induction k with
    | zero => simp [hB_zero, M]
    | succ k ih =>
      have hk_le : k ≤ r - 1 := by omega
      have ihk := ih hk_le
      set j := r - (k + 1)
      have hj1 : 1 ≤ j := by omega
      have hrk : r - k = j + 1 := by omega
      rw [hrk] at ihk
      have hdj_pos : 0 < Real.iteratedLog j (d : ℝ) :=
        Real.iteratedLog_pos_of_iteratedExp_lt (by omega : j ≤ r) hd_gt_zero_exp
      have hexp_Bk : Real.exp (B k) ≤ Real.exp (-2) * Real.iteratedLog j (d : ℝ) := by
        calc
          Real.exp (B k) ≤ Real.exp (Real.iteratedLog (j + 1) (d : ℝ) - 2) :=
            Real.exp_le_exp.mpr ihk
          _ = Real.exp (-2) * Real.exp (Real.log (Real.iteratedLog j (d : ℝ))) := by
            rw [Real.iteratedLog_succ, sub_eq_neg_add, Real.exp_add]
          _ = Real.exp (-2) * Real.iteratedLog j (d : ℝ) := by
            rw [Real.exp_log hdj_pos]
      have hM_le : M ≤ Real.exp (-1) * Real.iteratedLog j (d : ℝ) - 2 := by
        have hiter_le : Real.iteratedLog r (d : ℝ) ≤ Real.iteratedLog (j + 1) (d : ℝ) :=
          iteratedLog_le_of_le (by omega : j + 1 ≤ r) hd_gt_zero_exp
        have hlog_u : Real.log (Real.iteratedLog j (d : ℝ)) ≤
            Real.exp (-1) * Real.iteratedLog j (d : ℝ) := by
          have hu := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos (-1)) hdj_pos)
          rw [Real.log_mul (Real.exp_pos (-1)).ne' hdj_pos.ne', Real.log_exp] at hu
          linarith
        rw [Real.iteratedLog_succ] at hiter_le
        dsimp [M]
        linarith
      have hexp_sum : Real.exp (-2) + Real.exp (-1) ≤ 1 := by
        have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hi1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg]
          calc (Real.exp 1)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hexp1
            _ = 1 / 2 := by norm_num
        have hi2 : Real.exp (-2) ≤ 1 / 4 := by
          have h2 : (-2 : ℝ) = -1 + -1 := by norm_num
          rw [h2, Real.exp_add]
          have hp := Real.exp_pos (-1)
          nlinarith
        linarith
      rw [hB_succ]
      calc
        Real.exp (B k) + M
          ≤ (Real.exp (-2) + Real.exp (-1)) * Real.iteratedLog j (d : ℝ) - 2 := by linarith
        _ ≤ 1 * Real.iteratedLog j (d : ℝ) - 2 := by gcongr
        _ = Real.iteratedLog (r - (k + 1)) (d : ℝ) - 2 := by ring
  have hBr1 : Real.exp (B (r - 1)) ≤ (d : ℝ) := by
    have hb := hB_bound (r - 1) le_rfl
    have hr_sub : r - (r - 1) = 1 := by omega
    rw [hr_sub, Real.iteratedLog_one] at hb
    calc
      Real.exp (B (r - 1)) ≤ Real.exp (Real.log (d : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (d : ℝ) := Real.exp_log hd_pos
  dsimp [M] at hsum_tel
  linarith

/-- Unrestricted extended-real relative-entropy lower bound over all integer profiles
`(ℓ_1, ..., ℓ_r)` with `ℓ_0 = 1` and `∑_{i = 1}^r ℓ_i = d`. -/
theorem layerEntropyEReal_ge_mul_iteratedLog_sub {r d : ℕ} (hr : 1 ≤ r)
    (hd : Real.iteratedExp r 2 ≤ (d : ℝ)) {ℓ : ℕ → ℕ}
    (hℓ0 : ℓ 0 = 1) (hsum : ∑ i ∈ Finset.Icc 1 r, ℓ i = d) :
    (((d : ℝ) * Real.iteratedLog r (d : ℝ) - 2 * (d : ℝ) : ℝ) : EReal) ≤
      layerEntropyEReal r ℓ := by
  by_cases hval : IsValidLayerProfile r d ℓ
  · rw [layerEntropyEReal_eq_coe_of_isValidLayerProfile hval]
    exact EReal.coe_le_coe_iff.mpr (layerEntropy_ge_mul_iteratedLog_sub hr hd hval)
  · rw [isValidLayerProfile_iff] at hval
    push Not at hval
    obtain ⟨i, hi_mem, hi0, hip1_ne⟩ := hval hℓ0 hsum
    rw [Finset.mem_Icc] at hi_mem
    let f : ℕ → EReal := fun j ↦
      if ℓ j = 0 then 0
      else if ℓ (j - 1) = 0 then ⊤
      else (((ℓ j : ℝ) * Real.log ((ℓ j : ℝ) / (ℓ (j - 1) : ℝ)) : ℝ) : EReal)
    have htop : f (i + 1) = ⊤ := by
      simp [f, hip1_ne, hi0]
    let low : ℕ → ℝ := fun j ↦ min 0 ((ℓ j : ℝ) * Real.log ((ℓ j : ℝ) / (ℓ (j - 1) : ℝ)))
    have hlow : ∀ j, ((low j : ℝ) : EReal) ≤ f j := by
      intro j
      dsimp [f, low]
      split_ifs
      · exact EReal.coe_le_coe_iff.mpr (min_le_left _ _)
      · exact le_top
      · exact EReal.coe_le_coe_iff.mpr (min_le_right _ _)
    have hip1_mem : i + 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have herase_ne_bot : (∑ j ∈ (Finset.Icc 1 r).erase (i + 1), f j) ≠ ⊥ := by
      have hge : (((∑ j ∈ (Finset.Icc 1 r).erase (i + 1), low j) : ℝ) : EReal) ≤
          ∑ j ∈ (Finset.Icc 1 r).erase (i + 1), f j := by
        rw [EReal.coe_finsetSum]
        exact Finset.sum_le_sum fun j _ ↦ hlow j
      intro hbot
      rw [hbot] at hge
      exact not_le_of_gt (EReal.bot_lt_coe _) hge
    have hsum_top : layerEntropyEReal r ℓ = ⊤ := by
      rw [layerEntropyEReal_def]
      change (∑ j ∈ Finset.Icc 1 r, f j) = ⊤
      rw [← Finset.add_sum_erase _ _ hip1_mem, htop, EReal.add_eq_top_iff]
      exact Or.inl ⟨rfl, herase_ne_bot⟩
    rw [hsum_top]
    exact le_top

/-! ### Constructive optimal witness profile and entropy upper bound -/

/-- Explicit constructive BFS sphere layer profile of total degree `d` achieving the asymptotic
entropy minimum `d * log_{(r)} d + O_r(d)`. -/
def witnessProfile (r d : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 1
  else if r = 1 then (if i = 1 then d else 0)
  else if i < r then ⌈(d : ℝ) / Real.iteratedLog i (d : ℝ)⌉₊
  else if i = r then d - ∑ j ∈ Finset.Icc 1 (r - 1), ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊
  else 0

/-- Definitional expansion of `witnessProfile`. -/
theorem witnessProfile_def (r d i : ℕ) :
    witnessProfile r d i =
      if i = 0 then 1
      else if r = 1 then (if i = 1 then d else 0)
      else if i < r then ⌈(d : ℝ) / Real.iteratedLog i (d : ℝ)⌉₊
      else if i = r then d - ∑ j ∈ Finset.Icc 1 (r - 1), ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊
      else 0 := by rfl

/-- At layer `0`, `witnessProfile r d 0 = 1`. -/
@[simp]
theorem witnessProfile_zero (r d : ℕ) : witnessProfile r d 0 = 1 := by
  simp [witnessProfile_def]

/-- For `2 ≤ r` and `1 ≤ i < r`, `witnessProfile r d i = ⌈d / Real.iteratedLog i d⌉₊`. -/
private lemma witnessProfile_of_lt {r d i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i < r) :
    witnessProfile r d i = ⌈(d : ℝ) / Real.iteratedLog i (d : ℝ)⌉₊ := by
  rw [witnessProfile_def]; split_ifs <;> first | rfl | omega

/-- For `2 ≤ r`, `witnessProfile r d r` equals `d` minus the sum of the first `r - 1` layers. -/
private lemma witnessProfile_self {r d : ℕ} (hr : 2 ≤ r) :
    witnessProfile r d r =
      d - ∑ j ∈ Finset.Icc 1 (r - 1), ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊ := by
  rw [witnessProfile_def]; split_ifs <;> first | rfl | omega

/-- Initial-layers sum bounds for `witnessProfile` when `2 ≤ r` and
`Real.iteratedExp r (4 * r) ≤ d`. -/
private lemma witnessProfile_init_sum_real_le {r d : ℕ} (hr : 2 ≤ r)
    (hd : Real.iteratedExp r (4 * (r : ℝ)) ≤ (d : ℝ)) :
    ((∑ j ∈ Finset.Icc 1 (r - 1), ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊ : ℕ) : ℝ) ≤
      2 * (r : ℝ) * (d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ) ∧
    ((∑ j ∈ Finset.Icc 1 (r - 1), ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊ : ℕ) : ℝ) ≤
      (d : ℝ) / 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hd_gt_zero_exp : Real.iteratedExp r 0 < (d : ℝ) :=
    (Real.strictMono_iteratedExp r (by positivity : (0 : ℝ) < 4 * (r : ℝ))).trans_le hd
  have hd_pos : 0 < (d : ℝ) := (Real.iteratedExp_pos (by omega) _).trans_le hd
  have hlog_rm1_ge : 4 * (r : ℝ) + 1 ≤ Real.iteratedLog (r - 1) (d : ℝ) := by
    have h0 : Real.iteratedExp (r - 1) 0 < Real.iteratedExp r (4 * (r : ℝ)) :=
      (Real.iteratedExp_lt_of_lt (by omega : r - 1 < r) 0).trans
        (Real.strictMono_iteratedExp r (by positivity : (0 : ℝ) < 4 * (r : ℝ)))
    have hmono := Real.monotoneOn_iteratedLog (r - 1) h0 (h0.trans_le hd) hd
    rw [Real.iteratedLog_iteratedExp_of_le (by omega : r - 1 ≤ r)] at hmono
    have hsub : r - (r - 1) = 1 := by omega
    rw [hsub, Real.iteratedExp_one] at hmono
    linarith [Real.add_one_le_exp (4 * (r : ℝ))]
  have hrm1_pos : 0 < Real.iteratedLog (r - 1) (d : ℝ) := by linarith
  have hterm_le : ∀ j ∈ Finset.Icc 1 (r - 1),
      (⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊ : ℝ) ≤
        2 * (d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_ge : Real.iteratedLog (r - 1) (d : ℝ) ≤ Real.iteratedLog j (d : ℝ) :=
      iteratedLog_le_of_le hj.2
        ((Real.iteratedExp_lt_of_lt (by omega : r - 1 < r) 0).trans hd_gt_zero_exp)
    have hj_le_d : Real.iteratedLog j (d : ℝ) ≤ (d : ℝ) := by
      simpa using iteratedLog_le_of_le (Nat.zero_le j)
        ((Real.iteratedExp_le_of_le (by omega : j ≤ r) 0).trans_lt hd_gt_zero_exp)
    have hj_pos : 0 < Real.iteratedLog j (d : ℝ) := by linarith
    have h1_le : 1 ≤ (d : ℝ) / Real.iteratedLog j (d : ℝ) := (one_le_div hj_pos).mpr hj_le_d
    have hceil :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ (d : ℝ) / Real.iteratedLog j (d : ℝ))).le
    have hdiv_le : (d : ℝ) / Real.iteratedLog j (d : ℝ) ≤
        (d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ) :=
      div_le_div_of_nonneg_left hd_pos.le hrm1_pos hj_ge
    have hmul_div : 2 * (d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ) =
        2 * ((d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ)) := by ring
    linarith
  have hsum1 : ((∑ j ∈ Finset.Icc 1 (r - 1),
      ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊ : ℕ) : ℝ) ≤
        2 * (r : ℝ) * (d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ) := by
    rw [Nat.cast_sum]
    calc
      (∑ j ∈ Finset.Icc 1 (r - 1), (⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊ : ℝ))
        ≤ ∑ _j ∈ Finset.Icc 1 (r - 1), (2 * (d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = ((Finset.Icc 1 (r - 1)).card : ℝ) *
            (2 * (d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (2 * (d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ)) := by
          have hcard : (Finset.Icc 1 (r - 1)).card ≤ r := by rw [Nat.card_Icc]; omega
          have hcast : ((Finset.Icc 1 (r - 1)).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = 2 * (r : ℝ) * (d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ) := by ring
  refine ⟨hsum1, ?_⟩
  calc
    ((∑ j ∈ Finset.Icc 1 (r - 1), ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊ : ℕ) : ℝ)
      ≤ 2 * (r : ℝ) * (d : ℝ) / (4 * (r : ℝ)) :=
        hsum1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    _ = (d : ℝ) / 2 := by
        have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
        field_simp
        ring

/-- Strict positivity and sum identity of `witnessProfile r d` whenever `r ≥ 1` and
`d ≥ Real.iteratedExp r (4 * r)`. -/
theorem witnessProfile_isPosLayerProfile {r d : ℕ} (hr : 1 ≤ r)
    (hd : Real.iteratedExp r (4 * (r : ℝ)) ≤ (d : ℝ)) :
    IsPosLayerProfile r d (witnessProfile r d) := by
  have hd_pos : 0 < (d : ℝ) := (Real.iteratedExp_pos hr (4 * (r : ℝ))).trans_le hd
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.cast_pos.mp hd_pos)
  rcases eq_or_lt_of_le hr with rfl | hr2
  · refine isPosLayerProfile_iff.mpr ⟨witnessProfile_zero 1 d, by simp [witnessProfile_def], ?_⟩
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hi1 : i = 1 := by omega
    subst hi1
    simpa [witnessProfile_def] using hd1
  · have hr_ge2 : 2 ≤ r := by omega
    obtain ⟨_, hinit_le_half⟩ := witnessProfile_init_sum_real_le hr_ge2 hd
    have hinit_lt_d :
        (∑ j ∈ Finset.Icc 1 (r - 1), ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊) < d := by
      have hlt : ((∑ j ∈ Finset.Icc 1 (r - 1),
          ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊ : ℕ) : ℝ) < (d : ℝ) := by linarith
      exact_mod_cast hlt
    refine isPosLayerProfile_iff.mpr ⟨witnessProfile_zero r d, ?_, ?_⟩
    · have hr_eq : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ (r - 1) + 1)]
      rw [← hr_eq]
      have hinit_eq : (∑ i ∈ Finset.Icc 1 (r - 1), witnessProfile r d i) =
          ∑ i ∈ Finset.Icc 1 (r - 1), ⌈(d : ℝ) / Real.iteratedLog i (d : ℝ)⌉₊ :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          exact witnessProfile_of_lt hr_ge2 hi.1 (by omega)
      rw [hinit_eq, witnessProfile_self hr_ge2]
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rcases lt_or_eq_of_le hi.2 with hi_lt | hi_eq
      · rw [witnessProfile_of_lt hr_ge2 hi.1 hi_lt]
        have hexp1 : Real.iteratedExp r 1 ≤ (d : ℝ) :=
          (Real.strictMono_iteratedExp r (by
            have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
            linarith : (1 : ℝ) < 4 * (r : ℝ))).le.trans hd
        exact Nat.ceil_pos.mpr (div_pos hd_pos (Real.iteratedLog_pos (by omega : i ≤ r) hexp1))
      · rw [hi_eq, witnessProfile_self hr_ge2]
        omega

/-- Upper bound on the total size `d - witnessProfile r d r` of layers `1, ..., r - 1`:
for `2 ≤ r` and `d ≥ Real.iteratedExp r (4 * r)`,
`((d - witnessProfile r d r : ℕ) : ℝ) ≤ 2 * r * d / Real.iteratedLog (r - 1) d`. -/
theorem witnessProfile_sum_init_le {r d : ℕ} (hr : 2 ≤ r)
    (hd : Real.iteratedExp r (4 * (r : ℝ)) ≤ (d : ℝ)) :
    ((d - witnessProfile r d r : ℕ) : ℝ) ≤
      2 * (r : ℝ) * (d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ) := by
  obtain ⟨hsum_init, hinit_le_half⟩ := witnessProfile_init_sum_real_le hr hd
  have hd_pos : 0 < (d : ℝ) := (Real.iteratedExp_pos (by omega) _).trans_le hd
  have hinit_le_d :
      (∑ j ∈ Finset.Icc 1 (r - 1), ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊) ≤ d := by
    have hle : ((∑ j ∈ Finset.Icc 1 (r - 1),
        ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊ : ℕ) : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast hle
  have hsub_sub : d - witnessProfile r d r =
      ∑ j ∈ Finset.Icc 1 (r - 1), ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊ := by
    rw [witnessProfile_self hr]; omega
  rwa [hsub_sub]

/-- Linear upper bound `((d - witnessProfile r d r : ℕ) : ℝ) ≤ d / 2` for `r ≥ 1` and
`d ≥ Real.iteratedExp r (4 * r)`. -/
theorem witnessProfile_sum_init_le_half {r d : ℕ} (hr : 1 ≤ r)
    (hd : Real.iteratedExp r (4 * (r : ℝ)) ≤ (d : ℝ)) :
    ((d - witnessProfile r d r : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
  have hd_pos : 0 < (d : ℝ) := (Real.iteratedExp_pos hr _).trans_le hd
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp [witnessProfile_def]
    linarith
  · have hr_ge2 : 2 ≤ r := by omega
    obtain ⟨_, hinit_le_half⟩ := witnessProfile_init_sum_real_le hr_ge2 hd
    have hinit_le_d :
        (∑ j ∈ Finset.Icc 1 (r - 1), ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊) ≤ d := by
      have hle : ((∑ j ∈ Finset.Icc 1 (r - 1),
          ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊ : ℕ) : ℝ) ≤ (d : ℝ) := by linarith
      exact_mod_cast hle
    have hsub_sub : d - witnessProfile r d r =
        ∑ j ∈ Finset.Icc 1 (r - 1), ⌈(d : ℝ) / Real.iteratedLog j (d : ℝ)⌉₊ := by
      rw [witnessProfile_self hr_ge2]; omega
    rwa [hsub_sub]

/-- Entropy upper bound for `witnessProfile`: for `r ≥ 1` and `d ≥ Real.iteratedExp r (4 * r)`,
`layerEntropy r (witnessProfile r d) ≤ d * Real.iteratedLog r d + 4 * r * d`. -/
theorem layerEntropy_witnessProfile_le {r d : ℕ} (hr : 1 ≤ r)
    (hd : Real.iteratedExp r (4 * (r : ℝ)) ≤ (d : ℝ)) :
    layerEntropy r (witnessProfile r d) ≤
      (d : ℝ) * Real.iteratedLog r (d : ℝ) + 4 * (r : ℝ) * (d : ℝ) := by
  have hd_pos : 0 < (d : ℝ) := (Real.iteratedExp_pos hr _).trans_le hd
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rw [layerEntropy_def]; simp [witnessProfile_def]
  · have hr_ge2 : 2 ≤ r := by omega
    rcases isPosLayerProfile_iff.mp (witnessProfile_isPosLayerProfile hr hd) with
      ⟨_, hsum_prof, hpos_each⟩
    have hd_gt_zero_exp : Real.iteratedExp r 0 < (d : ℝ) :=
      (Real.strictMono_iteratedExp r (by
        have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        positivity : (0 : ℝ) < 4 * (r : ℝ))).trans_le hd
    have hexp1 : Real.iteratedExp r 1 ≤ (d : ℝ) :=
      (Real.strictMono_iteratedExp r (by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
        linarith : (1 : ℝ) < 4 * (r : ℝ))).le.trans hd
    rw [layerEntropy_def]
    have hr_eq_top : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq_top, Finset.sum_Icc_succ_top (by omega : 1 ≤ (r - 1) + 1)]
    rw [← hr_eq_top]
    have hinit_term : ∀ i ∈ Finset.Icc 1 (r - 1),
        (witnessProfile r d i : ℝ) *
          Real.log ((witnessProfile r d i : ℝ) / (witnessProfile r d (i - 1) : ℝ)) ≤
            4 * (d : ℝ) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hwi := witnessProfile_of_lt (d := d) hr_ge2 hi.1 (by omega)
      have hi_pos : 0 < Real.iteratedLog i (d : ℝ) :=
        Real.iteratedLog_pos (by omega : i ≤ r) hexp1
      have hi_ge1 : 1 ≤ Real.iteratedLog i (d : ℝ) :=
        Real.one_le_iteratedLog (by omega : i ≤ r) hexp1
      have hi_le_d : Real.iteratedLog i (d : ℝ) ≤ (d : ℝ) := by
        simpa using iteratedLog_le_of_le (Nat.zero_le i)
          ((Real.iteratedExp_le_of_le (by omega : i ≤ r) 0).trans_lt hd_gt_zero_exp)
      have hwi_upper :
          (witnessProfile r d i : ℝ) ≤ 2 * (d : ℝ) / Real.iteratedLog i (d : ℝ) := by
        rw [hwi]
        have h1 : 1 ≤ (d : ℝ) / Real.iteratedLog i (d : ℝ) := (one_le_div hi_pos).mpr hi_le_d
        have hceil :=
          (Nat.ceil_lt_add_one (by positivity : 0 ≤ (d : ℝ) / Real.iteratedLog i (d : ℝ))).le
        have hmul_div : 2 * (d : ℝ) / Real.iteratedLog i (d : ℝ) =
            2 * ((d : ℝ) / Real.iteratedLog i (d : ℝ)) := by ring
        linarith
      by_cases hlog_nonpos :
          Real.log ((witnessProfile r d i : ℝ) / (witnessProfile r d (i - 1) : ℝ)) ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlog_nonpos).trans (by positivity)
      · push Not at hlog_nonpos
        have hlog_upper :
            Real.log ((witnessProfile r d i : ℝ) / (witnessProfile r d (i - 1) : ℝ)) ≤
              2 * Real.iteratedLog i (d : ℝ) := by
          rcases eq_or_lt_of_le hi.1 with rfl | hi2
          · simp only [Nat.sub_self, witnessProfile_zero, Nat.cast_one, div_one,
              Real.iteratedLog_one]
            have hle_d : (witnessProfile r d 1 : ℝ) ≤ (d : ℝ) := by
              have hnat : witnessProfile r d 1 ≤ d := by
                conv_rhs => rw [← hsum_prof]
                exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)
              exact_mod_cast hnat
            have hw1_pos : (0 : ℝ) < (witnessProfile r d 1 : ℝ) :=
              Nat.cast_pos.mpr (hpos_each 1 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩))
            have hlog_le := Real.log_le_log hw1_pos hle_d
            rw [Real.iteratedLog_one] at hi_pos
            linarith
          · have hiprev_pos : 0 < Real.iteratedLog (i - 1) (d : ℝ) :=
              Real.iteratedLog_pos (by omega : i - 1 ≤ r) hexp1
            have hwprev_ge : (d : ℝ) / Real.iteratedLog (i - 1) (d : ℝ) ≤
                (witnessProfile r d (i - 1) : ℝ) := by
              rw [witnessProfile_of_lt hr_ge2 (by omega) (by omega)]
              exact Nat.le_ceil _
            have hdiv_pos :
                0 < (witnessProfile r d i : ℝ) / (witnessProfile r d (i - 1) : ℝ) :=
              div_pos (Nat.cast_pos.mpr (hpos_each i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)))
                (Nat.cast_pos.mpr (hpos_each (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
            have hratio_le : (witnessProfile r d i : ℝ) / (witnessProfile r d (i - 1) : ℝ) ≤
                2 * Real.iteratedLog (i - 1) (d : ℝ) := by
              calc
                (witnessProfile r d i : ℝ) / (witnessProfile r d (i - 1) : ℝ)
                  ≤ (2 * (d : ℝ) / Real.iteratedLog i (d : ℝ)) /
                      ((d : ℝ) / Real.iteratedLog (i - 1) (d : ℝ)) :=
                    div_le_div₀ (by positivity) hwi_upper (div_pos hd_pos hiprev_pos) hwprev_ge
                _ = 2 * Real.iteratedLog (i - 1) (d : ℝ) / Real.iteratedLog i (d : ℝ) := by
                    field_simp
                _ ≤ 2 * Real.iteratedLog (i - 1) (d : ℝ) / 1 :=
                    div_le_div_of_nonneg_left (by positivity) zero_lt_one hi_ge1
                _ = 2 * Real.iteratedLog (i - 1) (d : ℝ) := div_one _
            have hlog_rat := Real.log_le_log hdiv_pos hratio_le
            rw [Real.log_mul two_ne_zero hiprev_pos.ne'] at hlog_rat
            have hi_succ : i = (i - 1) + 1 := by omega
            have hlog_eq : Real.log (Real.iteratedLog (i - 1) (d : ℝ)) =
                Real.iteratedLog i (d : ℝ) := by
              conv_rhs => rw [hi_succ, Real.iteratedLog_succ]
            have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
        calc
          (witnessProfile r d i : ℝ) *
              Real.log ((witnessProfile r d i : ℝ) / (witnessProfile r d (i - 1) : ℝ))
            ≤ (2 * (d : ℝ) / Real.iteratedLog i (d : ℝ)) * (2 * Real.iteratedLog i (d : ℝ)) :=
              mul_le_mul hwi_upper hlog_upper hlog_nonpos.le (by positivity)
          _ = 4 * (d : ℝ) := by field_simp; ring
    have hlast_term : (witnessProfile r d r : ℝ) *
        Real.log ((witnessProfile r d r : ℝ) / (witnessProfile r d (r - 1) : ℝ)) ≤
          (d : ℝ) * Real.iteratedLog r (d : ℝ) := by
      have hr_pos_log : 0 < Real.iteratedLog r (d : ℝ) := Real.iteratedLog_pos le_rfl hexp1
      by_cases hlog_nonpos :
          Real.log ((witnessProfile r d r : ℝ) / (witnessProfile r d (r - 1) : ℝ)) ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlog_nonpos).trans (by positivity)
      · push Not at hlog_nonpos
        have hw_le_d : (witnessProfile r d r : ℝ) ≤ (d : ℝ) := by
          have hnat : witnessProfile r d r ≤ d := by
            conv_rhs => rw [← hsum_prof]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
          exact_mod_cast hnat
        have hrm1_pos : 0 < Real.iteratedLog (r - 1) (d : ℝ) :=
          Real.iteratedLog_pos (by omega : r - 1 ≤ r) hexp1
        have hwprev_ge : (d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ) ≤
            (witnessProfile r d (r - 1) : ℝ) := by
          rw [witnessProfile_of_lt hr_ge2 (by omega) (by omega)]; exact Nat.le_ceil _
        have hdiv_pos : 0 < (witnessProfile r d r : ℝ) / (witnessProfile r d (r - 1) : ℝ) :=
          div_pos (Nat.cast_pos.mpr (hpos_each r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)))
            (Nat.cast_pos.mpr (hpos_each (r - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
        have hratio_le : (witnessProfile r d r : ℝ) / (witnessProfile r d (r - 1) : ℝ) ≤
            Real.iteratedLog (r - 1) (d : ℝ) := by
          calc
            (witnessProfile r d r : ℝ) / (witnessProfile r d (r - 1) : ℝ)
              ≤ (d : ℝ) / ((d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ)) :=
                div_le_div₀ hd_pos.le hw_le_d (div_pos hd_pos hrm1_pos) hwprev_ge
            _ = Real.iteratedLog (r - 1) (d : ℝ) := by field_simp
        have hlog_le :
            Real.log ((witnessProfile r d r : ℝ) / (witnessProfile r d (r - 1) : ℝ)) ≤
              Real.iteratedLog r (d : ℝ) := by
          have hl := Real.log_le_log hdiv_pos hratio_le
          have hr_eq : r = (r - 1) + 1 := by omega
          conv_rhs => rw [hr_eq, Real.iteratedLog_succ]
          exact hl
        exact mul_le_mul hw_le_d hlog_le hlog_nonpos.le hd_pos.le
    have hsum_init : (∑ i ∈ Finset.Icc 1 (r - 1),
        (witnessProfile r d i : ℝ) *
          Real.log ((witnessProfile r d i : ℝ) / (witnessProfile r d (i - 1) : ℝ))) ≤
          4 * (r : ℝ) * (d : ℝ) := by
      calc
        (∑ i ∈ Finset.Icc 1 (r - 1),
            (witnessProfile r d i : ℝ) *
              Real.log ((witnessProfile r d i : ℝ) / (witnessProfile r d (i - 1) : ℝ)))
          ≤ ∑ _i ∈ Finset.Icc 1 (r - 1), (4 * (d : ℝ)) := Finset.sum_le_sum hinit_term
        _ = ((Finset.Icc 1 (r - 1)).card : ℝ) * (4 * (d : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (r : ℝ) * (4 * (d : ℝ)) := by
            have hcard : (Finset.Icc 1 (r - 1)).card ≤ r := by rw [Nat.card_Icc]; omega
            have hcast : ((Finset.Icc 1 (r - 1)).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = 4 * (r : ℝ) * (d : ℝ) := by ring
    linarith

/-! ### Asymptotic evaluation of `targetDegree * iteratedLog r targetDegree` -/

/-- Monotonicity bridge from `x ≤ Real.log y` to `Real.iteratedLog r x ≤ Real.iteratedLog (r + 1) y`
whenever `x > Real.iteratedExp r 0`. -/
theorem iteratedLog_le_iteratedLog_succ_of_le_log (r : ℕ) {x y : ℝ}
    (hx : Real.iteratedExp r 0 < x) (hxy : x ≤ Real.log y) :
    Real.iteratedLog r x ≤ Real.iteratedLog (r + 1) y := by
  have hy : Real.iteratedExp r 0 < Real.log y := hx.trans_le hxy
  have hmono := Real.monotoneOn_iteratedLog r hx hy hxy
  rwa [← Real.iteratedLog_one y, ← Real.iteratedLog_add r 1 y] at hmono

/-- Eventual lower bound
`Real.iteratedLog (r + 1) n - δ ≤ Real.iteratedLog r (targetDegree r n / 2)`
for every fixed `r ≥ 2` and `δ > 0`. -/
theorem eventually_iteratedLog_half_targetDegree_ge {r : ℕ} (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      Real.iteratedLog (r + 1) (n : ℝ) - δ ≤ Real.iteratedLog r (targetDegree r n / 2) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hlog2 : Tendsto (fun n : ℕ ↦ Real.iteratedLog 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_iteratedLog_atTop 2).comp hcast
  have hlog_rp1 : Tendsto (fun n : ℕ ↦ Real.iteratedLog (r + 1) (n : ℝ)) atTop atTop :=
    (Real.tendsto_iteratedLog_atTop (r + 1)).comp hcast
  have hsqrt_log2 : Tendsto (fun n : ℕ ↦ √(Real.iteratedLog 2 (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog2
  let C : ℝ := max 12 (6 * ((r - 1 : ℕ) : ℝ) / δ)
  filter_upwards [
    hcast.eventually (eventually_ge_atTop (Real.iteratedExp (r + 2) 1)),
    hlog1.eventually (eventually_ge_atTop (Real.iteratedExp (r - 1) (4 * ((r - 1 : ℕ) : ℝ)))),
    hlog_rp1.eventually (eventually_ge_atTop (1 : ℝ)),
    hsqrt_log2.eventually (eventually_ge_atTop C)
  ] with n hn_exp hn_log1 hn_rp1 hn_sqrt
  have h0_rp2 : Real.iteratedExp (r + 2) 0 < (n : ℝ) :=
    (Real.iteratedExp_zero_lt_one (r + 2)).trans_le hn_exp
  have hlog2_pos : 0 < Real.iteratedLog 2 (n : ℝ) :=
    Real.iteratedLog_pos (by omega : 2 ≤ r + 2) hn_exp
  have hsqrt_ge12 : 12 ≤ √(Real.iteratedLog 2 (n : ℝ)) := (le_max_left _ _).trans hn_sqrt
  have hlog_b_le : Real.log (2 * Real.iteratedLog (r + 1) (n : ℝ)) ≤
      3 * √(Real.iteratedLog 2 (n : ℝ)) := by
    have hrp1_pos : 0 < Real.iteratedLog (r + 1) (n : ℝ) := by linarith
    rw [Real.log_mul two_ne_zero hrp1_pos.ne', ← Real.iteratedLog_succ]
    have hlog2_1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hrp2_le : Real.iteratedLog (r + 2) (n : ℝ) ≤ 2 * √(Real.iteratedLog 2 (n : ℝ)) :=
      (iteratedLog_le_of_le (by omega : 3 ≤ r + 2) h0_rp2).trans
        (by rw [Real.iteratedLog_succ]; exact log_le_two_mul_sqrt hlog2_pos.le)
    linarith
  have hlog_quarter : Real.log (2 * Real.iteratedLog (r + 1) (n : ℝ)) ≤
      Real.log (Real.log (n : ℝ)) / 4 := by
    have hlog2_eq : Real.log (Real.log (n : ℝ)) = Real.iteratedLog 2 (n : ℝ) := by
      rw [Real.iteratedLog_succ, Real.iteratedLog_one]
    rw [hlog2_eq]
    have hsq := (Real.mul_self_sqrt hlog2_pos.le).symm
    nlinarith
  have h2rp1 : 1 ≤ 2 * Real.iteratedLog (r + 1) (n : ℝ) := by linarith
  have hdiv := iteratedLog_div_ge hr hn_log1 h2rp1 hlog_quarter
  have hiter_log : Real.iteratedLog r (Real.log (n : ℝ)) = Real.iteratedLog (r + 1) (n : ℝ) := by
    rw [← Real.iteratedLog_one (n : ℝ), ← Real.iteratedLog_add r 1 (n : ℝ)]
  have htd_half : Real.log (n : ℝ) / (2 * Real.iteratedLog (r + 1) (n : ℝ)) =
      targetDegree r n / 2 := by
    rw [targetDegree_def, div_div, mul_comm]
  rw [hiter_log, htd_half] at hdiv
  have hprod_ge : Real.iteratedLog 2 (n : ℝ) ≤
      Real.iteratedLogProduct (r - 1) (Real.log (n : ℝ)) := by
    rw [Real.iteratedLogProduct_def]
    have hmem1 : 1 ∈ Finset.Icc 1 (r - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.mul_prod_erase (Finset.Icc 1 (r - 1))
      (fun j ↦ Real.iteratedLog j (Real.log (n : ℝ))) hmem1]
    have h1_eq : Real.iteratedLog 1 (Real.log (n : ℝ)) = Real.iteratedLog 2 (n : ℝ) := by
      simp [Real.iteratedLog_zero, Real.iteratedLog_succ]
    rw [h1_eq]
    refine le_mul_of_one_le_right hlog2_pos.le (Finset.one_le_prod₀ fun j hj ↦ ?_)
    have hj_le : j ≤ r - 1 := (Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2).2
    have hlog_ge_exp : Real.iteratedExp (r - 1) 1 ≤ Real.log (n : ℝ) := by
      have : (1 : ℝ) ≤ 4 * ((r - 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
        linarith
      exact ((Real.strictMono_iteratedExp (r - 1)).monotone this).trans hn_log1
    exact Real.one_le_iteratedLog hj_le hlog_ge_exp
  have herr_le : 2 * ((r - 1 : ℕ) : ℝ) * Real.log (2 * Real.iteratedLog (r + 1) (n : ℝ)) /
      Real.iteratedLogProduct (r - 1) (Real.log (n : ℝ)) ≤ δ := by
    have hsqrt_pos : 0 < √(Real.iteratedLog 2 (n : ℝ)) := Real.sqrt_pos.mpr hlog2_pos
    have hsqrt_ge_ratio : 6 * ((r - 1 : ℕ) : ℝ) / δ ≤ √(Real.iteratedLog 2 (n : ℝ)) :=
      (le_max_right _ _).trans hn_sqrt
    calc
      2 * ((r - 1 : ℕ) : ℝ) * Real.log (2 * Real.iteratedLog (r + 1) (n : ℝ)) /
          Real.iteratedLogProduct (r - 1) (Real.log (n : ℝ))
        ≤ 2 * ((r - 1 : ℕ) : ℝ) * (3 * √(Real.iteratedLog 2 (n : ℝ))) /
            Real.iteratedLog 2 (n : ℝ) := by
          have hnum := mul_le_mul_of_nonneg_left hlog_b_le
            (by positivity : 0 ≤ 2 * ((r - 1 : ℕ) : ℝ))
          exact div_le_div₀ (by positivity) hnum hlog2_pos hprod_ge
      _ = 6 * ((r - 1 : ℕ) : ℝ) / √(Real.iteratedLog 2 (n : ℝ)) := by
          rw [div_eq_div_iff hlog2_pos.ne' hsqrt_pos.ne']
          have hsq := Real.mul_self_sqrt hlog2_pos.le
          linear_combination 6 * ((r - 1 : ℕ) : ℝ) * hsq
      _ ≤ δ := by
          rw [div_le_iff₀ hsqrt_pos]
          have := (div_le_iff₀ hδ).mp hsqrt_ge_ratio
          linarith
  linarith

/-- Eventual lower bound `Real.iteratedLog (r + 1) n - δ ≤ Real.iteratedLog r (targetDegree r n)`
for every fixed `r ≥ 2` and `δ > 0`. -/
theorem eventually_iteratedLog_targetDegree_ge {r : ℕ} (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      Real.iteratedLog (r + 1) (n : ℝ) - δ ≤ Real.iteratedLog r (targetDegree r n) := by
  have htd_half : Tendsto (fun n : ℕ ↦ targetDegree r n / 2) atTop atTop :=
    (tendsto_targetDegree_atTop (by omega : 1 ≤ r)).atTop_div_const (by norm_num)
  filter_upwards [
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1)),
    htd_half.eventually (eventually_gt_atTop (Real.iteratedExp r 0)),
    eventually_iteratedLog_half_targetDegree_ge hr hδ
  ] with n hn_exp hn_gt hn_ge
  have htd_pos : 0 < targetDegree r n := targetDegree_pos hn_exp
  have hle : targetDegree r n / 2 ≤ targetDegree r n := by linarith
  exact hn_ge.trans (Real.monotoneOn_iteratedLog r hn_gt (hn_gt.trans_le hle) hle)

/-- Uniform asymptotic evaluation on `[targetDegree r n / 2, Real.log n]`: for fixed `r ≥ 2` and
`δ > 0`, eventually every `x` in that interval satisfies
`|x * Real.iteratedLog r x - (x / targetDegree r n) * Real.log n| ≤ δ * x`. -/
theorem eventually_abs_mul_iteratedLog_sub_le_of_mem_Icc {r : ℕ} (hr : 2 ≤ r) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc (targetDegree r n / 2) (Real.log (n : ℝ)),
      |x * Real.iteratedLog r x - (x / targetDegree r n) * Real.log (n : ℝ)| ≤ δ * x := by
  have htd_half : Tendsto (fun n : ℕ ↦ targetDegree r n / 2) atTop atTop :=
    (tendsto_targetDegree_atTop (by omega : 1 ≤ r)).atTop_div_const (by norm_num)
  filter_upwards [
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1)),
    htd_half.eventually (eventually_gt_atTop (Real.iteratedExp r 0)),
    eventually_iteratedLog_half_targetDegree_ge hr hδ
  ] with n hn_exp hn_gt hn_ge x hx
  have htd_pos : 0 < targetDegree r n := targetDegree_pos hn_exp
  have hx_pos : 0 < x := (half_pos htd_pos).trans_le hx.1
  have hrp1_pos : 0 < Real.iteratedLog (r + 1) (n : ℝ) := Real.iteratedLog_pos le_rfl hn_exp
  have hx_exp : Real.iteratedExp r 0 < x := hn_gt.trans_le hx.1
  have hle_rp1 : Real.iteratedLog r x ≤ Real.iteratedLog (r + 1) (n : ℝ) :=
    iteratedLog_le_iteratedLog_succ_of_le_log r hx_exp hx.2
  have hge_rp1 : Real.iteratedLog (r + 1) (n : ℝ) - δ ≤ Real.iteratedLog r x :=
    hn_ge.trans (Real.monotoneOn_iteratedLog r hn_gt hx_exp hx.1)
  have hscale : (x / targetDegree r n) * Real.log (n : ℝ) =
      x * Real.iteratedLog (r + 1) (n : ℝ) := by
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := by
      rw [← Real.iteratedLog_one]
      exact (Real.iteratedLog_pos (by omega : 1 ≤ r + 1) hn_exp).ne'
    rw [targetDegree_def]
    field_simp [hlog_ne, hrp1_pos.ne']
  rw [hscale]
  have hup : x * Real.iteratedLog r x - x * Real.iteratedLog (r + 1) (n : ℝ) ≤ δ * x := by
    have := mul_le_mul_of_nonneg_left hle_rp1 hx_pos.le
    have := mul_nonneg hδ.le hx_pos.le
    linarith
  have hlo : -(δ * x) ≤ x * Real.iteratedLog r x - x * Real.iteratedLog (r + 1) (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hge_rp1 hx_pos.le
    nlinarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Asymptotic evaluation `targetDegree r n * Real.iteratedLog r (targetDegree r n) =
(1 + o(1)) * Real.log n` for fixed `r ≥ 2`. -/
theorem eventually_abs_targetDegree_mul_iteratedLog_sub_le {r : ℕ} (hr : 2 ≤ r) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      |targetDegree r n * Real.iteratedLog r (targetDegree r n) - Real.log (n : ℝ)| ≤
        δ * targetDegree r n := by
  filter_upwards [
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1)),
    eventually_abs_mul_iteratedLog_sub_le_of_mem_Icc hr hδ
  ] with n hn_exp hunif
  have htd_pos : 0 < targetDegree r n := targetDegree_pos hn_exp
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    rw [← Real.iteratedLog_one]
    exact Real.iteratedLog_pos (by omega : 1 ≤ r + 1) hn_exp
  have htd_le_log : targetDegree r n ≤ Real.log (n : ℝ) := by
    rw [targetDegree_def]
    exact div_le_self hlog_pos.le (Real.one_le_iteratedLog le_rfl hn_exp)
  have hmem : targetDegree r n ∈ Set.Icc (targetDegree r n / 2) (Real.log (n : ℝ)) :=
    ⟨by linarith, htd_le_log⟩
  simpa [div_self htd_pos.ne'] using hunif (targetDegree r n) hmem

end Papers.arxiv_2404_06410
