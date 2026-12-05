module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Bakrani, Narcicegi Kiran, Deniz
   Eroglu, Tiago Pereira, "Cycle-Star Motifs: Network Response to Link Modifications",
   arXiv:2409.01244 (v1), https://arxiv.org/abs/2409.01244, DOI:
   https://doi.org/10.1007/s00332-024-10034-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01244.SecularEquation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cycle-Star Multiple-Coupling Modifications (Model III: Lemma 21, Theorem C, and Thresholds)
Formalization of Model III spectral-gap modification analysis from `arXiv:2409.01244v1`
(`main.tex`, §§1.1.2, 3, 5.4), under standard Lean axioms.

Main declarations: `lemma21_deriv_pTheta_two_eq_mul_secularSlopeS`,
`lemma21_deriv_pTheta_two_pos_iff`, `lemma21_deriv_pTheta_two_neg_iff`,
`lemma21_pTheta_pi_div_neg`, `lemma21_pTheta_three_pi_div_neg`,
`spectralGapRe_modifiedLaplacian_le_alpha_two`, `theoremC_modelIII`,
`betaMinus_lt_alpha_one_iff`, `alpha_one_lt_betaMinus_iff`, `betaMinus_lt_alpha_two_iff`,
`alpha_two_lt_betaMinus_iff`, `tendsto_modelIII_critical_threshold`,
`witness_modelIII_case_a`–`witness_modelIII_case_e`.

Source correspondence: §1.1.2 (Thm C1, 282–294), §§3 & 5.4 (Thm C `\label{Thm274i7tigfdyf}`,
490–508 & 1285–1350; Lemma 21 `\label{Lem50hugiughbaujgrgadf}`, 1291–1304). Source notes: None.
-/
@[expose] public section
namespace Papers.arxiv_2409_01244
open Finset Matrix Polynomial Real
open scoped Real Topology

/-! ### 1. Auxiliary Angle, `starQuad`, and Spectrum Helpers -/
private lemma four_le_betaPlus_of_nonneg {m : ℕ} {w : ℝ} (hm : 4 ≤ m) (hw : 0 ≤ w) :
    4 ≤ betaPlus m w := by
  have hq : starQuad m w 4 ≤ 0 := by have : (4 : ℝ) ≤ m := mod_cast hm; rw [starQuad_def]; nlinarith
  rw [starQuad_eq_mul_sub hm hw] at hq; by_contra hlt; push Not at hlt
  nlinarith [mul_pos (sub_pos.mpr ((betaMinus_lt_one hm hw).trans (by norm_num : (1 : ℝ) < 4)))
    (sub_pos.mpr hlt)]
private lemma alpha_notMem_beta_of_nonneg {n m l : ℕ} (hn : 0 < n) (hm : 4 ≤ m) {w : ℝ}
    (hw : 0 ≤ w) (hl : l < n) (hbm : alpha n l ≠ betaMinus m w) :
    alpha n l ∉ ({betaMinus m w, betaPlus m w} : Set ℝ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨hbm, by linarith [four_le_betaPlus_of_nonneg hm hw, alpha_lt_four hn hl]⟩
private lemma notMem_beta_of_lt {m : ℕ} (hm : 4 ≤ m) {w lam : ℝ} (hw : 0 < w)
    (hlt : lam < betaMinus m w) : lam ∉ ({betaMinus m w, betaPlus m w} : Set ℝ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨hlt.ne, (hlt.trans (betaMinus_lt_betaPlus hm hw.le)).ne⟩
private lemma modSum_pos_of_ne_zero {m : ℕ} {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) (hne : d ≠ 0) :
    0 < modSum d := lt_of_le_of_ne (modSum_def d ▸ sum_nonneg fun j _ ↦ hd j)
  fun h ↦ hne ((modSum_eq_zero_iff hd).mp h.symm)
private lemma sin_mul_pi_div_pos {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    0 < sin ((k : ℝ) * π / (n : ℝ)) :=
  sin_pos_of_pos_of_lt_pi (div_pos (mul_pos (Nat.cast_pos.mpr hk0) pi_pos)
    (Nat.cast_pos.mpr (hk0.trans hkn))) ((div_lt_iff₀ (Nat.cast_pos.mpr (hk0.trans hkn))).mpr
      (by nlinarith [pi_pos, (Nat.cast_lt (α := ℝ)).mpr hkn]))
private lemma thetaTrig_lt_thetaTrig_iff {a b : ℝ} (ha0 : 0 ≤ a) (ha4 : a ≤ 4) (hb0 : 0 ≤ b)
    (hb4 : b ≤ 4) : thetaTrig a < thetaTrig b ↔ a < b := by
  rw [← strictAntiOn_cos.lt_iff_gt ⟨thetaTrig_nonneg b, thetaTrig_le_pi b⟩
    ⟨thetaTrig_nonneg a, thetaTrig_le_pi a⟩, cos_thetaTrig ha0 ha4, cos_thetaTrig hb0 hb4]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma ofReal_mem_spectrum_of_evenCyclePoly_root {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw_pos : 0 < cutsetSum wVec) (dV : Fin m → ℝ)
    (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠ alpha n l) {k : ℕ} (hk : k ≤ (n - 1) / 2) :
    (alpha n (2 * k) : ℂ) ∈ spectrumComplex (modifiedLaplacian n m wVec dV) := by
  rw [ofReal_mem_spectrumComplex_iff, IsRoot.def, charpoly_modifiedLaplacian_eq_mul_reducedCharpoly
    hn hm hw_pos dV hbeta, eval_mul, eval_mul]
  simp [IsRoot.def.mp ((isRoot_evenCyclePoly_iff n _).mpr ⟨k, hk, rfl⟩)]
private lemma ofReal_mem_spectrum_of_reducedCharpoly_root {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw_pos : 0 < cutsetSum wVec) (dV : Fin m → ℝ)
    (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠ alpha n l) {x : ℝ}
    (hx : (reducedCharpoly n m wVec dV).IsRoot x) :
    (x : ℂ) ∈ spectrumComplex (modifiedLaplacian n m wVec dV) := by
  rw [ofReal_mem_spectrumComplex_iff, IsRoot.def, charpoly_modifiedLaplacian_eq_mul_reducedCharpoly
    hn hm hw_pos dV hbeta, eval_mul, IsRoot.def.mp hx, mul_zero]
private lemma gap_eq_sInf_of_ordered {n m : ℕ} (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wVec i) (hw_pos : 0 < cutsetSum wVec) {dV : Fin m → ℝ} (hd : ∀ j, 0 ≤ dV j)
    {g : ℝ} (hg_mem : (g : ℂ) ∈ spectrumComplex (modifiedLaplacian n m wVec dV)) (hg_ne : g ≠ 0)
    (hle : ∀ z ∈ spectrumComplex (modifiedLaplacian n m wVec dV), z ≠ 0 → g ≤ z.re) :
    spectralGapRe (modifiedLaplacian n m wVec dV) = g := by
  obtain ⟨hmult, hre, -⟩ := modifiedLaplacian_simple_zero_and_pos_gap (by omega) hw hw_pos hd
  have hc := spectralGapRe_characterizations (by simp [Fintype.card_sum]; omega) hmult hre
  obtain ⟨z₀, ⟨hm0, hne0⟩, hre0⟩ := hc.2.2.1
  exact le_antisymm (by simpa using hc.2.2.2.1 (g : ℂ) hg_mem (Complex.ofReal_ne_zero.mpr hg_ne))
    (hre0 ▸ hle z₀ hm0 hne0)
private lemma gap_le_of_mem_spectrum {n m : ℕ} (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wVec i) (hw_pos : 0 < cutsetSum wVec) {dV : Fin m → ℝ} (hd : ∀ j, 0 ≤ dV j)
    {r : ℝ} (hr_mem : (r : ℂ) ∈ spectrumComplex (modifiedLaplacian n m wVec dV)) (hr_ne : r ≠ 0) :
    spectralGapRe (modifiedLaplacian n m wVec dV) ≤ r := by
  obtain ⟨hmult, hre, -⟩ := modifiedLaplacian_simple_zero_and_pos_gap (by omega) hw hw_pos hd
  simpa using (spectralGapRe_characterizations (by simp [Fintype.card_sum]; omega) hmult
    hre).2.2.2.1 (r : ℂ) hr_mem (Complex.ofReal_ne_zero.mpr hr_ne)
private lemma isRoot_reducedCharpoly_of_spectrum {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw_pos : 0 < cutsetSum wVec) (dV : Fin m → ℝ)
    (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠ alpha n l) {z : ℂ}
    (hz : z ∈ spectrumComplex (modifiedLaplacian n m wVec dV)) (hzim : z.im = 0) (hz1 : z.re ≠ 1)
    (hzev : ∀ k ≤ (n - 1) / 2, z.re ≠ alpha n (2 * k)) :
    (reducedCharpoly n m wVec dV).IsRoot z.re := by
  have h := ofReal_mem_spectrumComplex_iff.mp ((Complex.ext rfl hzim.symm : (z.re : ℂ) = z) ▸ hz)
  rw [IsRoot.def, charpoly_modifiedLaplacian_eq_mul_reducedCharpoly hn hm hw_pos dV hbeta,
    eval_mul, eval_mul, eval_pow, eval_sub, eval_X, eval_one] at h
  exact (mul_eq_zero.mp h).elim (fun h1 ↦ (mul_eq_zero.mp h1).elim
    (fun h1p ↦ absurd (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1p)) hz1) fun hev ↦ by
      obtain ⟨k, hk, hzk⟩ := (isRoot_evenCyclePoly_iff n z.re).mp hev; exact absurd hzk (hzev k hk))
    id
private lemma lt_sub_of_pairwiseDisjoint_Icc {S : Set ℝ} {r s η : ℝ}
    (hdisj : S.PairwiseDisjoint (fun t ↦ Set.Icc (t - η) (t + η))) (hr : r ∈ S) (hs : s ∈ S)
    (hrs : r < s) : r + η < s - η := by
  by_contra hle; push Not at hle
  exact Set.disjoint_left.mp (hdisj hr hs hrs.ne) ⟨by linarith, hle⟩ ⟨le_rfl, by linarith⟩
private lemma unmod_endpoints_mul_neg {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw_pos : 0 < cutsetSum wVec) (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠ alpha n l)
    {η : ℝ} (hη : 0 < η)
    (hdisj : (unmodRoots n m wVec : Set ℝ).PairwiseDisjoint fun r ↦ Set.Icc (r - η) (r + η))
    {r : ℝ} (hr : r ∈ unmodRoots n m wVec) :
    (reducedCharpoly n m wVec 0).eval (r - η) * (reducedCharpoly n m wVec 0).eval (r + η) < 0 := by
  set U := (unmodRoots n m wVec).erase r
  have hev (x : ℝ) : (reducedCharpoly n m wVec 0).eval x = (x - r) * ∏ s ∈ U, (x - s) := by
    rw [(card_unmodRoots hn hm hw_pos hbeta).2, ← mul_prod_erase _ _ hr, eval_mul, eval_prod]
    simp [U]
  have hpos : 0 < ∏ s ∈ U, ((r - η - s) * (r + η - s)) := prod_pos fun s hs ↦ by
    obtain ⟨hsr, hsU⟩ := mem_erase.mp hs; have hnot : s ∉ Set.Icc (r - η) (r + η) := fun hm ↦
      Set.disjoint_left.mp (hdisj hr hsU hsr.symm) hm ⟨by linarith, by linarith⟩
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot; rcases hnot with h | h <;> nlinarith
  rw [hev (r - η), hev (r + η), sub_sub_cancel_left, add_sub_cancel_left, show
    (-η * ∏ s ∈ U, (r - η - s)) * (η * ∏ s ∈ U, (r + η - s)) =
      -(η ^ 2 * ∏ s ∈ U, ((r - η - s) * (r + η - s))) by rw [prod_mul_distrib]; ring]
  exact neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hη) hpos)
private lemma eval_mul_pos_to_negR {P P₀ : ℝ[X]} {r η : ℝ}
    (hP0 : P₀.eval (r - η) * P₀.eval (r + η) < 0) (hpos : 0 < P.eval r * P₀.eval (r - η)) :
    P.eval r * P₀.eval (r + η) < 0 := by
  by_contra h; push Not at h
  nlinarith [sq_pos_of_ne_zero (left_ne_zero_of_mul hP0.ne), mul_neg_of_pos_of_neg hpos hP0]
private lemma neg_one_pow_mul_ite_pos {n : ℕ} {u x : ℝ} (hu : u < 0) (hx : x < 4) :
    0 < (-1 : ℝ) ^ n * (u * (if Even n then x - 4 else 1)) := by
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, one_mul, ite_eq_left_iff.mpr fun h ↦ (h he).elim]; nlinarith
  · rw [ho.neg_one_pow, ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr ho h).elim]; linarith
private lemma prod_Icc_sub_mul_sub_pos {n a : ℕ} {r η : ℝ} (hη : 0 < η)
    (hr : ∀ k ∈ Icc a ((n - 1) / 2), r < alpha n (2 * k)) :
    0 < ∏ k ∈ Icc a ((n - 1) / 2), ((r - alpha n (2 * k)) * (r - η - alpha n (2 * k))) :=
  prod_pos fun k hk ↦ mul_pos_of_neg_of_neg (sub_neg.mpr (hr k hk)) (by linarith [hr k hk])
private lemma eval_reducedCharpoly_zero {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (x : ℝ) : (reducedCharpoly n m wVec 0).eval x =
      (x - betaMinus m (cutsetSum wVec)) * (x - betaPlus m (cutsetSum wVec)) *
      (∏ k ∈ Icc 1 ((n - 1) / 2), (x - alpha n (2 * k))) * (if Even n then x - 4 else 1) := by
  rw [reducedCharpoly_zero hn hm hw, eval_mul, eval_mul, eval_mul, eval_sub, eval_sub, eval_X,
    eval_C, eval_C, eval_prod]; simp only [eval_sub, eval_X, eval_C]; split_ifs <;> simp

/-! ### 2. Angular Secular Derivatives and Node Sign Checks -/
/-- Derivative of `pTheta` at `2π/n` equals `(n / sin(2π/n)) * secularSlopeS`. -/
theorem lemma21_deriv_pTheta_two_eq_mul_secularSlopeS {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw : 0 ≤ cutsetSum wVec) (delta0 delta : ℝ)
    (halpha2 : alpha n 2 ≠ betaMinus m (cutsetSum wVec)) :
    deriv (pTheta n m wVec delta0 delta) (2 * Real.pi / (n : ℝ)) =
      ((n : ℝ) / Real.sin (2 * Real.pi / (n : ℝ))) * secularSlopeS m n wVec delta0 delta := by
  have hd := deriv_pTheta_even hn hm hw delta0 delta (l := 2) (by omega) (by omega) even_two
    (alpha_notMem_beta_of_nonneg (by omega : 0 < n) hm hw (by omega : 2 < n) halpha2)
  simp only [Nat.cast_ofNat] at hd; rw [hd, secularSlopeS_def, yFn_def]
  congr 3; exact sum_congr rfl fun i _ ↦ by ring_nf
/-- Sign equivalence `0 < deriv pTheta (2π/n) ↔ 0 < secularSlopeS`. -/
theorem lemma21_deriv_pTheta_two_pos_iff {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (delta0 delta : ℝ)
    (halpha2 : alpha n 2 ≠ betaMinus m (cutsetSum wVec)) :
    0 < deriv (pTheta n m wVec delta0 delta) (2 * Real.pi / (n : ℝ)) ↔
      0 < secularSlopeS m n wVec delta0 delta := by
  rw [lemma21_deriv_pTheta_two_eq_mul_secularSlopeS hn hm hw delta0 delta halpha2]
  exact mul_pos_iff_of_pos_left (div_pos (by positivity)
    (by simpa using sin_mul_pi_div_pos (n := n) (k := 2) (by omega) (by omega)))
/-- Sign equivalence `deriv pTheta (2π/n) < 0 ↔ secularSlopeS < 0`. -/
theorem lemma21_deriv_pTheta_two_neg_iff {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (delta0 delta : ℝ)
    (halpha2 : alpha n 2 ≠ betaMinus m (cutsetSum wVec)) :
    deriv (pTheta n m wVec delta0 delta) (2 * Real.pi / (n : ℝ)) < 0 ↔
      secularSlopeS m n wVec delta0 delta < 0 := by
  rw [lemma21_deriv_pTheta_two_eq_mul_secularSlopeS hn hm hw delta0 delta halpha2]
  have hp : 0 < (n : ℝ) / sin (2 * π / n) := div_pos (by positivity)
    (by simpa using sin_mul_pi_div_pos (n := n) (k := 2) (by omega) (by omega))
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hp h⟩
/-- Negativity of `pTheta` at `π/n` for arbitrary nonnegative modification. -/
theorem lemma21_pTheta_pi_div_neg {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wVec i) (hw_pos : 0 < cutsetSum wVec)
    (halpha2 : alpha n 2 < betaMinus m (cutsetSum wVec)) (deltaVec : Fin m → ℝ)
    (hdelta : ∀ j, 0 ≤ deltaVec j) :
    pTheta n m wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec) (Real.pi / (n : ℝ)) < 0 := by
  set w := cutsetSum wVec; set δ₀ := deltaVec ⟨0, by omega⟩; set δ := modSum deltaVec
  have ha1_b : alpha n 1 < betaMinus m w := (alpha_strictMonoOn (n := n) (by omega)
    (by simp; omega) (by simp; omega) (by omega)).trans halpha2
  have hodd := pTheta_odd hn hm hw_pos.le δ₀ δ (l := 1) (by omega) (by omega) odd_one
    (alpha_notMem_beta_of_nonneg (by omega : 0 < n) hm hw_pos.le (by omega : 1 < n) ha1_b.ne)
  simp only [Nat.cast_one, one_mul, mul_one] at hodd
  have hq : 0 < starQuad m w (alpha n 1) := (starQuad_eq_mul_sub hm hw_pos.le (alpha n 1)).symm ▸
    mul_pos_of_neg_of_neg (by linarith) (by linarith [betaMinus_lt_betaPlus hm hw_pos.le])
  have hd0 : δ₀ ≤ δ := show deltaVec ⟨0, by omega⟩ ≤ modSum deltaVec from
    modSum_def deltaVec ▸ single_le_sum (fun j _ ↦ hdelta j) (mem_univ _)
  have hy : 0 ≤ yFn m w δ₀ δ (alpha n 1) := yFn_def _ _ _ _ _ ▸ div_nonneg (by
    nlinarith [hdelta ⟨0, by omega⟩, alpha_nonneg n 1, ha1_b.trans (betaMinus_lt_one hm hw_pos.le)])
    hq.le
  have hsin : 0 < sin (π / n) := by simpa using sin_mul_pi_div_pos (n := n) one_pos (by omega)
  have hsum : 0 ≤ ∑ i : Fin n, wVec i * sin ((i.1 : ℝ) * π / n) := sum_nonneg fun i _ ↦
    mul_nonneg (hw i) (sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr
        (by nlinarith [pi_pos, (Nat.cast_le (α := ℝ)).mpr i.isLt.le])))
  dsimp only [w] at hy; linarith [mul_nonneg (div_nonneg (mul_nonneg zero_le_two hy) hsin.le) hsum]
/-- Negativity of `pTheta` at `3π/n` for sufficiently small modifications. -/
theorem lemma21_pTheta_three_pi_div_neg {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wVec i) (hw_pos : 0 < cutsetSum wVec)
    (halpha3 : alpha n 3 ≠ betaMinus m (cutsetSum wVec)) :
    ∃ ε > 0, ∀ deltaVec : Fin m → ℝ, (∀ j, 0 ≤ deltaVec j) → modSum deltaVec < ε →
      pTheta n m wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec) (3 * Real.pi / (n : ℝ)) < 0 := by
  set w := cutsetSum wVec
  have hnot := alpha_notMem_beta_of_nonneg (by omega : 0 < n) hm hw_pos.le (by omega) halpha3
  have hq := abs_pos.mpr ((starQuad_ne_zero_iff hm hw_pos.le).mpr hnot)
  have hs3 : 0 < sin (3 * π / n) := by simpa using sin_mul_pi_div_pos (by omega : 0 < 3) (by omega)
  set den := |starQuad m w (alpha n 3)| * sin (3 * π / n)
  refine ⟨den / (3 * w + 1), div_pos (mul_pos hq hs3) (by positivity), fun dV hd hsum ↦ ?_⟩
  set δ₀ := dV ⟨0, by omega⟩; set δ := modSum dV
  have hodd := pTheta_odd (by omega : 3 ≤ n) hm hw_pos.le δ₀ δ (l := 3) (by omega) (by omega)
    ⟨1, by omega⟩ hnot; simp only [Nat.cast_ofNat] at hodd
  have hd0 : δ₀ ≤ δ := show dV ⟨0, by omega⟩ ≤ modSum dV from
    modSum_def dV ▸ single_le_sum (fun j _ ↦ hd j) (mem_univ _)
  have hδ : 0 ≤ δ := show 0 ≤ modSum dV from modSum_def dV ▸ sum_nonneg fun j _ ↦ hd j
  have hy : |yFn m w δ₀ δ (alpha n 3)| ≤ 5 * δ / |starQuad m w (alpha n 3)| := by
    rw [yFn_def, abs_div]; refine div_le_div_of_nonneg_right (abs_le.mpr
      ⟨by nlinarith only [hd ⟨0, by omega⟩, hd0, hδ, alpha_nonneg n 3, alpha_le_four n 3],
       by nlinarith only [hd ⟨0, by omega⟩, hd0, hδ, alpha_nonneg n 3, alpha_le_four n 3]⟩) hq.le
  have hsa : |∑ i : Fin n, wVec i * sin ((i.1 : ℝ) * 3 * π / n)| ≤ w :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg (hw i)]; exact mul_le_of_le_one_right (hw i) (abs_sin_le_one _))
      |>.trans_eq (cutsetSum_def wVec).symm)
  have herr : |(2 * yFn m w δ₀ δ (alpha n 3) / sin (3 * π / n)) *
      ∑ i : Fin n, wVec i * sin ((i.1 : ℝ) * 3 * π / n)| < 4 := by
    rw [abs_mul, abs_div, abs_mul, abs_two, abs_of_pos hs3]
    have h1 := mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy zero_le_two)
      hs3.le) hsa (abs_nonneg _) (by positivity)
    rw [show (2 * (5 * δ / |starQuad m w (alpha n 3)|) / sin (3 * π / n)) * w =
      (10 * w / den) * δ by dsimp [den]; ring] at h1
    have h2 : (10 * w / den) * δ < 10 * w / (3 * w + 1) :=
      (mul_lt_mul_of_pos_left hsum (by positivity)).trans_eq
        (by dsimp [den]; field_simp [hq.ne', hs3.ne'])
    exact (h1.trans_lt h2).trans ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  linarith [(abs_lt.mp herr).1, hodd]

/-! ### 3. Sign Bridges for Local Perturbation -/
private lemma sign_bridge_alpha_two_lt_betaMinus {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw_pos : 0 < cutsetSum wVec)
    (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠ alpha n l)
    (h_a2_lt_b : alpha n 2 < betaMinus m (cutsetSum wVec)) {η : ℝ} (hη : 0 < η) (dV : Fin m → ℝ) :
    ∃ C > 0, ((reducedCharpoly n m wVec dV).eval (alpha n 2) *
        (reducedCharpoly n m wVec 0).eval (alpha n 2 - η)) * C =
      secularSlopeS m n wVec (dV ⟨0, by omega⟩) (modSum dV) := by
  set w := cutsetSum wVec; set a2 := alpha n 2; set K := (n - 1) / 2
  set δ₀ := dV ⟨0, by omega⟩; set δ := modSum dV
  have h7 : 7 ≤ n := (alpha_two_lt_one_iff hn).mp (h_a2_lt_b.trans (betaMinus_lt_one hm hw_pos.le))
  let Q₁ : ℝ[X] := ∏ k ∈ (range (K + 1)).erase 1, (X - C (alpha n (2 * k)))
  have hev_fac : evenCyclePoly n = (X - C a2) * Q₁ := by
    rw [evenCyclePoly_def, ← mul_prod_erase (range (K + 1)) _ (mem_range.mpr (by omega) : 1 ∈ _)]
  let f₁ : ℝ → ℝ := fun x ↦ (x - a2) * (Q₁.eval x * (reducedCharpoly n m wVec dV).eval x)
  let f₂ : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ n * starQuad m w x * secularP2 n m wVec δ₀ δ x
  have hnot := notMem_beta_of_lt hm hw_pos h_a2_lt_b
  have hev_eq : f₁ =ᶠ[𝓝 a2] f₂ := by
    filter_upwards [((Set.finite_singleton _).insert _).isClosed.isOpen_compl.mem_nhds hnot]
      with x hx
    have hmul := eval_reducedCharpoly_mul_evenCyclePoly hn hm hw_pos dV hbeta hx
    dsimp only [f₁, f₂]; rw [hev_fac, eval_mul, eval_sub, eval_X, eval_C] at hmul; linarith
  have hd1 : HasDerivAt f₁ (Q₁.eval a2 * (reducedCharpoly n m wVec dV).eval a2) a2 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - a2) 1 a2 := by simpa using (hasDerivAt_id a2).sub_const a2
    convert h1.mul
      (Q₁.differentiableAt.mul (reducedCharpoly n m wVec dV).differentiableAt).hasDerivAt using 1
    simp
  have hd2 : HasDerivAt f₂ ((-1 : ℝ) ^ n * starQuad m w a2 * deriv (secularP2 n m wVec δ₀ δ) a2)
      a2 := by
    have hq_d : HasDerivAt (fun x ↦ (-1 : ℝ) ^ n * starQuad m w x)
        (deriv (fun x ↦ (-1 : ℝ) ^ n * starQuad m w x) a2) a2 := by
      rw [show (fun x ↦ (-1 : ℝ) ^ n * starQuad m w x) = fun x ↦ (-1 : ℝ) ^ n *
        (x ^ 2 - ((m : ℝ) + w) * x + w) from funext fun x ↦ congrArg _ (starQuad_def m w x)]
      exact (by fun_prop : DifferentiableAt ℝ _ a2).hasDerivAt
    convert hq_d.mul ((contDiffAt_secularP2 hm hw_pos.le δ₀ δ hnot).differentiableAt
      (by simp)).hasDerivAt using 1
    have hsp0 : secularP2 n m wVec δ₀ δ a2 = 0 := by
      dsimp only [a2]; rw [alpha_def]
      simpa [pTheta_def] using pTheta_even hn hm hw_pos.le δ₀ δ (l := 2) (by omega) even_two hnot
    rw [hsp0, mul_zero, zero_add]
  have hderiv_eq := (hd1.congr_of_eventuallyEq hev_eq.symm).unique hd2
  have hQ1_ev : Q₁.eval a2 = a2 * ∏ k ∈ Icc 2 K, (a2 - alpha n (2 * k)) := by
    rw [show Q₁ = ∏ k ∈ (range (K + 1)).erase 1, (X - C (alpha n (2 * k))) from rfl, eval_prod,
      show (range (K + 1)).erase 1 = insert 0 (Icc 2 K) by
        ext k; simp only [mem_erase, mem_range, mem_insert, mem_Icc]; omega,
      prod_insert (by simp), eval_sub, eval_X, eval_C, mul_zero, alpha_zero, sub_zero]
    exact congrArg (a2 * ·) (prod_congr rfl fun k _ ↦ by simp)
  have hP0_ev : (reducedCharpoly n m wVec 0).eval (a2 - η) = (a2 - η - betaMinus m w) *
      (a2 - η - betaPlus m w) * (-η) * (∏ k ∈ Icc 2 K, (a2 - η - alpha n (2 * k))) *
      (if Even n then a2 - η - 4 else 1) := by
    rw [eval_reducedCharpoly_zero hn hm hw_pos.le, show Icc 1 ((n - 1) / 2) = insert 1 (Icc 2 K) by
      ext k; simp only [mem_insert, mem_Icc]; omega, prod_insert (by simp), mul_one,
      show a2 - η - alpha n 2 = -η by dsimp [a2]; ring]; dsimp only [w]; ring
  have ha2_pos : 0 < a2 := alpha_pos (by omega) (by omega)
  have hmono : ∀ k ∈ Icc 2 K, a2 < alpha n (2 * k) := fun k hk ↦ by
    rw [mem_Icc] at hk
    exact alpha_strictMonoOn (by omega) (by simp; omega) (by simp; omega) (by omega)
  have hQ1_ne : Q₁.eval a2 ≠ 0 := hQ1_ev ▸ mul_ne_zero ha2_pos.ne'
    (prod_ne_zero_iff.mpr fun k hk ↦ (sub_neg.mpr (hmono k hk)).ne)
  have hsign : 0 < (-1 : ℝ) ^ n * (Q₁.eval a2 * (reducedCharpoly n m wVec 0).eval (a2 - η)) := by
    rw [hQ1_ev, hP0_ev]; convert mul_pos (mul_pos ha2_pos (neg_one_pow_mul_ite_pos
      (u := (a2 - η - betaMinus m w) * (a2 - η - betaPlus m w) * (-η)) (x := a2 - η)
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith)
        (by linarith [betaMinus_lt_betaPlus hm hw_pos.le])) (by linarith))
      (by linarith [alpha_lt_four (by omega : 0 < n) (by omega : 2 < n)])))
      (prod_Icc_sub_mul_sub_pos (n := n) (a := 2) (r := a2) hη hmono) using 1
    · rw [prod_mul_distrib]; ring
  have hstar : 0 < starQuad m w a2 := (starQuad_eq_mul_sub hm hw_pos.le a2).symm ▸
    mul_pos_of_neg_of_neg (by linarith) (by linarith [betaMinus_lt_betaPlus hm hw_pos.le])
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsin : 0 < sin (2 * π / n) := by simpa using sin_mul_pi_div_pos (by omega : 0 < 2) (by omega)
  have hsec : deriv (secularP2 n m wVec δ₀ δ) a2 =
      ((n : ℝ) / (2 * sin (2 * π / n) ^ 2)) * secularSlopeS m n wVec δ₀ δ := by
    have hc := (deriv_pTheta_eq_mul_deriv_secularP2 hm hw_pos.le δ₀ δ 2 hnot).symm.trans
      (lemma21_deriv_pTheta_two_eq_mul_secularSlopeS hn hm hw_pos.le δ₀ δ h_a2_lt_b.ne)
    simp only [Nat.cast_ofNat] at hc; field_simp [hsin.ne'] at hc ⊢; linarith
  let Cn : ℝ := Q₁.eval a2 ^ 2 * (2 * sin (2 * π / n) ^ 2)
  let Cd : ℝ := (-1 : ℝ) ^ n * (Q₁.eval a2 * (reducedCharpoly n m wVec 0).eval (a2 - η)) *
    starQuad m w a2 * (n : ℝ)
  refine ⟨Cn / Cd, div_pos (mul_pos (sq_pos_of_ne_zero hQ1_ne) (by positivity))
    (mul_pos (mul_pos hsign hstar) hn_pos), ?_⟩
  rw [show ((reducedCharpoly n m wVec dV).eval a2 * (reducedCharpoly n m wVec 0).eval (a2 - η)) *
      (Cn / Cd) = (Q₁.eval a2 * (reducedCharpoly n m wVec dV).eval a2) * (Q₁.eval a2 *
      (reducedCharpoly n m wVec 0).eval (a2 - η)) * (2 * sin (2 * π / n) ^ 2) / Cd by
        dsimp [Cn]; ring, hderiv_eq, hsec]
  dsimp only [Cd]; field_simp [hQ1_ne, right_ne_zero_of_mul (right_ne_zero_of_mul hsign.ne'),
    hstar.ne', hn_pos.ne', hsin.ne', pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)]
private lemma sign_bridge_betaMinus_lt_alpha_two {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw_pos : 0 < cutsetSum wVec)
    (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠ alpha n l)
    (hb_lt_a2 : betaMinus m (cutsetSum wVec) < alpha n 2) {η : ℝ} (hη : 0 < η) {dV : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ dV j) (hd_ne : dV ≠ 0) :
    ∃ C > 0, ((reducedCharpoly n m wVec dV).eval (betaMinus m (cutsetSum wVec)) *
        (reducedCharpoly n m wVec 0).eval (betaMinus m (cutsetSum wVec) - η)) * C =
      ∑ i : Fin n, wVec i *
        cos (((n : ℝ) / 2 - (i.1 : ℝ)) * thetaTrig (betaMinus m (cutsetSum wVec))) := by
  set w := cutsetSum wVec; set b := betaMinus m w; set K := (n - 1) / 2
  set δ₀ := dV ⟨0, by omega⟩; set δ := modSum dV
  have hb_pos : 0 < b := betaMinus_pos hm hw_pos; have hθ0 := thetaTrig_pos hb_pos
  have hb_lt4 : b < 4 := hb_lt_a2.trans (alpha_lt_four (by omega) (by omega))
  have hQ : ∀ l, 1 ≤ l → l ≤ n - 1 → b ≠ alpha n l := fun l _ hl ↦ hbeta l (by omega)
  have heval_b := eval_reducedCharpoly_at_beta hn hm hw_pos dV hbeta (Set.mem_insert b _) hQ
  have hθ_a2 : thetaTrig b < 2 * π / n := by
    have h := (thetaTrig_lt_thetaTrig_iff hb_pos.le hb_lt4.le (alpha_nonneg n 2)
      (alpha_le_four n 2)).mpr hb_lt_a2
    rwa [thetaTrig_alpha (by omega) (by omega), Nat.cast_ofNat] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsin_θ : 0 < sin (thetaTrig b) := sin_pos_of_pos_of_lt_pi hθ0 (hθ_a2.trans
    ((div_lt_iff₀ hn_pos).mpr (by nlinarith [pi_pos, Nat.ofNat_le_cast (α := ℝ).mpr hn])))
  have hsin_half : 0 < sin ((n : ℝ) * thetaTrig b / 2) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [(lt_div_iff₀' hn_pos).mp hθ_a2])
  have hdet_psi : (tridiagQ (n - 1) b).det * psiFn wVec b =
      (-1 : ℝ) ^ (n - 1) * (2 * sin ((n : ℝ) * thetaTrig b / 2) / sin (thetaTrig b)) *
        ∑ i : Fin n, wVec i * cos (((n : ℝ) / 2 - (i.1 : ℝ)) * thetaTrig b) := by
    rw [det_tridiagQ_of_lt_four (n - 1) hb_pos hb_lt4, psiFn_of_lt_four hn wVec hb_pos hb_lt4 hQ,
      show ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) from mod_cast Nat.sub_add_cancel (by omega),
      show sin ((n : ℝ) * thetaTrig b) = 2 * sin ((n : ℝ) * thetaTrig b / 2) *
        cos ((n : ℝ) * thetaTrig b / 2) by rw [← sin_two_mul]; congr 1; ring]
    field_simp [hsin_θ.ne',
      cos_mul_thetaTrig_div_two_ne_zero hb_pos hb_lt4 fun l hl1 hl2 _ ↦ hQ l hl1 hl2]
  have heven_ev : (evenCyclePoly n).eval b = b * ∏ k ∈ Icc 1 K, (b - alpha n (2 * k)) := by
    rw [evenCyclePoly_def, eval_prod, show range (K + 1) = insert 0 (Icc 1 K) by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega, prod_insert (by simp), eval_sub,
      eval_X, eval_C, mul_zero, alpha_zero, sub_zero]
    exact congrArg (b * ·) (prod_congr rfl fun k _ ↦ by simp)
  have hev_ne : (evenCyclePoly n).eval b ≠ 0 := fun h ↦ by
    obtain ⟨k, hk, heq⟩ := (isRoot_evenCyclePoly_iff n b).mp h; exact hbeta (2 * k) (by omega) heq
  have hP0_ev : (reducedCharpoly n m wVec 0).eval (b - η) = (-η) * (b - η - betaPlus m w) *
      (∏ k ∈ Icc 1 K, (b - η - alpha n (2 * k))) * (if Even n then b - η - 4 else 1) := by
    rw [eval_reducedCharpoly_zero hn hm hw_pos.le, show Icc 1 ((n - 1) / 2) = Icc 1 K from rfl,
      show b - η - betaMinus m (cutsetSum wVec) = -η by dsimp [b, w]; ring]
  have hfront : 0 < (-1 : ℝ) ^ (n - 1) *
      ((-η) * (b - η - betaPlus m w) * (if Even n then b - η - 4 else 1)) := by
    have hbp := four_lt_betaPlus hm hw_pos
    have hp := neg_one_pow_mul_ite_pos (n := n) (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (by linarith : -η < 0) (by linarith : b - η - betaPlus m w < 0)) (by norm_num : (-1 : ℝ) < 0))
      (by linarith : b - η < 4)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [show (-1 : ℝ) ^ (n - 1) = -((-1 : ℝ) ^ n) by rw [hk, add_tsub_cancel_right, pow_succ]; ring]
    linarith
  have hsign : 0 < (-1 : ℝ) ^ (n - 1) *
      ((evenCyclePoly n).eval b * (reducedCharpoly n m wVec 0).eval (b - η)) := by
    rw [heven_ev, hP0_ev]; convert mul_pos (mul_pos hb_pos hfront) (prod_Icc_sub_mul_sub_pos
      (n := n) (a := 1) (r := b) hη fun k hk ↦ by
        rw [mem_Icc] at hk; linarith [(alpha_strictMonoOn (n := n) (by omega)).monotoneOn
          (by simp; omega) (by simp; omega) (show 2 ≤ 2 * k by omega)]) using 1
    rw [prod_mul_distrib]; ring
  have hdel : 0 < δ - δ₀ * b := by
    have hd0 : δ₀ ≤ δ := show dV ⟨0, by omega⟩ ≤ modSum dV from
      modSum_def dV ▸ single_le_sum (fun j _ ↦ hd j) (mem_univ _)
    nlinarith [hb_pos, modSum_pos_of_ne_zero hd hd_ne, betaMinus_lt_one hm hw_pos.le]
  let Cn : ℝ := (evenCyclePoly n).eval b ^ 2 * sin (thetaTrig b)
  let Cd : ℝ := (-1 : ℝ) ^ (n - 1) * ((evenCyclePoly n).eval b *
    (reducedCharpoly n m wVec 0).eval (b - η)) * (2 * sin ((n : ℝ) * thetaTrig b / 2)) *
    (δ - δ₀ * b)
  refine ⟨Cn / Cd, div_pos (mul_pos (sq_pos_of_ne_zero hev_ne) hsin_θ)
    (mul_pos (mul_pos hsign (mul_pos two_pos hsin_half)) hdel), ?_⟩
  rw [show ((reducedCharpoly n m wVec dV).eval b * (reducedCharpoly n m wVec 0).eval (b - η)) *
      (Cn / Cd) = ((evenCyclePoly n).eval b * (reducedCharpoly n m wVec dV).eval b) *
      ((evenCyclePoly n).eval b * (reducedCharpoly n m wVec 0).eval (b - η)) * sin (thetaTrig b) /
      Cd by dsimp [Cn]; ring, heval_b, show (tridiagQ (n - 1) b).det * (δ - δ₀ * b) *
      psiFn wVec b = ((tridiagQ (n - 1) b).det * psiFn wVec b) * (δ - δ₀ * b) by ring, hdet_psi]
  dsimp only [Cd]; field_simp [hev_ne, right_ne_zero_of_mul (right_ne_zero_of_mul hsign.ne'),
    hsin_θ.ne', hsin_half.ne', hdel.ne', pow_ne_zero (n - 1) (by norm_num : (-1 : ℝ) ≠ 0)]

/-! ### 4. Spectral-Gap Response under Multiple Coupling (Theorem C) -/
private lemma local_gap_eq_min_alpha_two {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wVec i) (hw_pos : 0 < cutsetSum wVec)
    (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠ alpha n l) {r₀ η : ℝ} (hη : 0 < η)
    (hη1 : η < r₀ / 2) (hη2 : η < 1 - r₀) (hr₀_le : r₀ ≤ alpha n 2)
    (hr₀_mem : r₀ ∈ unmodRoots n m wVec) (hr₀_least : ∀ s ∈ unmodRoots n m wVec, s ≠ r₀ → r₀ < s)
    (hdisj : (unmodRoots n m wVec : Set ℝ).PairwiseDisjoint (fun r ↦ Set.Icc (r - η) (r + η)))
    {dV : Fin m → ℝ} (hd : ∀ j, 0 ≤ dV j)
    (hu : ∀ r ∈ unmodRoots n m wVec,
      ∃! x, x ∈ Set.Ioo (r - η) (r + η) ∧ (reducedCharpoly n m wVec dV).IsRoot x)
    (hs : ∀ z ∈ spectrumComplex (modifiedLaplacian n m wVec dV), z.im = 0 ∧ (z.re = 1 ∨
      (∃ k ≤ (n - 1) / 2, z.re = alpha n (2 * k)) ∨
      ∃ r ∈ unmodRoots n m wVec, z.re ∈ Set.Ioo (r - η) (r + η)))
    {x : ℝ} (hxI : x ∈ Set.Ioo (r₀ - η) (r₀ + η)) (hxr : (reducedCharpoly n m wVec dV).IsRoot x) :
    spectralGapRe (modifiedLaplacian n m wVec dV) = min (alpha n 2) x := by
  have hdiv2 : 2 * ((n - 1) / 2) ≤ n - 1 := Nat.mul_div_le _ 2
  have ha2_pos : 0 < alpha n 2 := alpha_pos (by omega) (by omega)
  refine gap_eq_sInf_of_ordered hm hw hw_pos hd ((le_total (alpha n 2) x).elim
    (fun h ↦ by simpa [min_eq_left h] using
      ofReal_mem_spectrum_of_evenCyclePoly_root hn hm hw_pos dV hbeta (k := 1) (by omega))
    (fun h ↦ by simpa [min_eq_right h] using
      ofReal_mem_spectrum_of_reducedCharpoly_root hn hm hw_pos dV hbeta hxr))
    (lt_min ha2_pos (by linarith [hxI.1])).ne' fun z hz hzne ↦ ?_
  obtain ⟨hzim, h1 | ⟨k, hk, hzk⟩ | ⟨r, hr, hzr⟩⟩ := hs z hz
  · exact (min_le_right _ _).trans (by linarith [hxI.2])
  · rcases eq_or_ne k 0 with rfl | hk0
    · exact absurd (Complex.ext (by simpa using hzk) hzim) hzne
    · exact (min_le_left _ _).trans (hzk ▸ (alpha_strictMonoOn (n := n) (by omega)).monotoneOn
        (by simp; omega) (by simp; omega) (show 2 ≤ 2 * k by omega))
  · rcases eq_or_ne r r₀ with rfl | hrr₀
    · by_cases hza2 : z.re = alpha n 2; · exact hza2 ▸ min_le_left _ _
      refine (min_le_right _ _).trans ((hu r hr₀_mem).unique ⟨hxI, hxr⟩ ⟨hzr,
        isRoot_reducedCharpoly_of_spectrum hn hm hw_pos dV hbeta hz hzim (by linarith [hzr.2])
          fun k hk hzk ↦ ?_⟩).le
      rcases eq_or_ne k 0 with rfl | hk0; · simp at hzk; linarith [hzr.1]
      rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2; · simpa using hza2 hzk
      linarith [lt_sub_of_pairwiseDisjoint_Icc hdisj hr₀_mem ((mem_unmodRoots_iff hn hm
        hw_pos.le _).mpr (.inr (.inr (.inl ⟨k, mem_Icc.mpr ⟨by omega, hk⟩, rfl⟩))))
        (hr₀_le.trans_lt (alpha_strictMonoOn (n := n) (by omega) (by simp; omega) (by simp; omega)
          (by omega : 2 < 2 * k))), hzr.2]
    · linarith [min_le_right (alpha n 2) x,
        lt_sub_of_pairwiseDisjoint_Icc hdisj hr₀_mem hr (hr₀_least r hr hrr₀), hxI.2, hzr.1]
/-- Whenever `3 ≤ n`, `alpha n 2` persists in `modifiedLaplacian`, bounding the spectral gap. -/
theorem spectralGapRe_modifiedLaplacian_le_alpha_two {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw : ∀ i, 0 ≤ wVec i) (hw_pos : 0 < cutsetSum wVec)
    (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠ alpha n l)
    (deltaVec : Fin m → ℝ) (hdelta : ∀ j, 0 ≤ deltaVec j) :
    spectralGapRe (modifiedLaplacian n m wVec deltaVec) ≤ alpha n 2 :=
  gap_le_of_mem_spectrum hm hw hw_pos hdelta
    (ofReal_mem_spectrum_of_evenCyclePoly_root hn hm hw_pos deltaVec hbeta (k := 1) (by omega))
    (alpha_pos (by omega) (by omega)).ne'
/-- Model III spectral-gap theorem: local realness/five-branch response and global bounds. -/
theorem theoremC_modelIII {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw : ∀ i, 0 ≤ wVec i) (hw_pos : 0 < cutsetSum wVec)
    (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠ alpha n l) :
    (∃ ε > 0, ∀ deltaVec : Fin m → ℝ, (∀ j, 0 ≤ deltaVec j) → deltaVec ≠ 0 →
      modSum deltaVec < ε → hasRealSpectrum (modifiedLaplacian n m wVec deltaVec) ∧
        (alpha n 2 < betaMinus m (cutsetSum wVec) →
          secularSlopeS m n wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec) < 0 →
          spectralGapRe (modifiedLaplacian n m wVec deltaVec) <
            spectralGapRe (unmodifiedLaplacian n m wVec)) ∧
        (alpha n 2 < betaMinus m (cutsetSum wVec) →
          0 < secularSlopeS m n wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec) →
          spectralGapRe (modifiedLaplacian n m wVec deltaVec) =
            spectralGapRe (unmodifiedLaplacian n m wVec)) ∧
        (betaMinus m (cutsetSum wVec) < alpha n 1 →
          spectralGapRe (unmodifiedLaplacian n m wVec) <
            spectralGapRe (modifiedLaplacian n m wVec deltaVec)) ∧
        (alpha n 1 < betaMinus m (cutsetSum wVec) → betaMinus m (cutsetSum wVec) < alpha n 2 →
          0 < ∑ i : Fin n, wVec i *
            Real.cos (((n : ℝ) / 2 - (i.1 : ℝ)) * thetaTrig (betaMinus m (cutsetSum wVec))) →
          spectralGapRe (unmodifiedLaplacian n m wVec) <
            spectralGapRe (modifiedLaplacian n m wVec deltaVec)) ∧
        (alpha n 1 < betaMinus m (cutsetSum wVec) → betaMinus m (cutsetSum wVec) < alpha n 2 →
          ∑ i : Fin n, wVec i *
            Real.cos (((n : ℝ) / 2 - (i.1 : ℝ)) * thetaTrig (betaMinus m (cutsetSum wVec))) < 0 →
          spectralGapRe (modifiedLaplacian n m wVec deltaVec) <
            spectralGapRe (unmodifiedLaplacian n m wVec))) ∧
    (alpha n 2 < betaMinus m (cutsetSum wVec) →
      ∀ deltaVec : Fin m → ℝ, (∀ j, 0 ≤ deltaVec j) → deltaVec ≠ 0 →
      (secularSlopeS m n wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec) < 0 →
        spectralGapRe (modifiedLaplacian n m wVec deltaVec) <
          spectralGapRe (unmodifiedLaplacian n m wVec)) ∧
      (0 < secularSlopeS m n wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec) →
        spectralGapRe (modifiedLaplacian n m wVec deltaVec) ≤
          spectralGapRe (unmodifiedLaplacian n m wVec))) := by
  set w := cutsetSum wVec; have hgunmod := spectralGapRe_unmodifiedLaplacian hn hm hw_pos
  have hdiv2 : 2 * ((n - 1) / 2) ≤ n - 1 := Nat.mul_div_le _ 2
  refine ⟨?_, fun h_a2_lt_b deltaVec hdelta _ ↦ ?_⟩
  · rcases lt_or_gt_of_ne (hbeta 2 (by omega)).symm with ha2_lt_b | hb_lt_a2
    · have ha2_pos : 0 < alpha n 2 := alpha_pos (by omega) (by omega)
      have ha2_lt1 : alpha n 2 < 1 := ha2_lt_b.trans (betaMinus_lt_one hm hw_pos.le)
      have h7 : 7 ≤ n := (alpha_two_lt_one_iff hn).mp ha2_lt1
      have ha12 : alpha n 1 < alpha n 2 :=
        alpha_strictMonoOn (n := n) (by omega) (by simp; omega) (by simp; omega) (by omega)
      obtain ⟨η, hη, hη_lt, hdisj⟩ := exists_pos_pairwiseDisjoint_unmodRoots n m wVec
        (lt_min (by linarith : 0 < alpha n 2 / 2) (by linarith : 0 < 1 - alpha n 2))
      obtain ⟨ε, hε, hloc⟩ := exists_pos_forall_local_reducedCharpoly hn hm hw_pos hbeta hη hdisj
      refine ⟨ε, hε, fun dV hd _ hsum ↦ ?_⟩; obtain ⟨hreal, hu, hs, hsigns⟩ := hloc dV hd hsum
      have ha2_U : alpha n 2 ∈ unmodRoots n m wVec := (mem_unmodRoots_iff hn hm hw_pos.le _).mpr
        (.inr (.inr (.inl ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩)))
      obtain ⟨x, ⟨hxI, hxr⟩, -⟩ := hu (alpha n 2) ha2_U
      obtain ⟨hL, hR⟩ := hsigns (alpha n 2) ha2_U
      have ha2_least : ∀ s ∈ unmodRoots n m wVec, s ≠ alpha n 2 → alpha n 2 < s := fun s h hn' ↦ by
        rcases (mem_unmodRoots_iff hn hm hw_pos.le _).mp h with rfl | rfl | ⟨k, hk, rfl⟩ | ⟨_, rfl⟩
        · exact ha2_lt_b
        · exact (alpha_lt_four (by omega) (by omega : 2 < n)).trans (four_lt_betaPlus hm hw_pos)
        · rw [mem_Icc] at hk; rcases eq_or_lt_of_le hk.1 with rfl | _; · simp at hn'
          exact alpha_strictMonoOn (n := n) (by omega) (by simp; omega) (by simp; omega) (by omega)
        · exact alpha_lt_four (by omega) (by omega : 2 < n)
      have hgap := local_gap_eq_min_alpha_two hn hm hw hw_pos hbeta hη
        (hη_lt.trans_le (min_le_left _ _)) (hη_lt.trans_le (min_le_right _ _)) le_rfl ha2_U
        ha2_least hdisj hd hu hs hxI hxr
      obtain ⟨C, hC, hbr⟩ := sign_bridge_alpha_two_lt_betaMinus hn hm hw_pos hbeta ha2_lt_b hη dV
      have hrt := unique_root_lt_or_gt_of_eval_mul hη (hu (alpha n 2) ha2_U) ⟨hxI, hxr⟩ hL hR
      refine ⟨hreal, fun _ hS ↦ ?_, fun _ hS ↦ ?_, fun h ↦ by linarith,
        fun _ h _ ↦ by linarith, fun _ h _ ↦ by linarith⟩
      · have hlt := hrt.1 (by nlinarith only [hC, hbr, hS])
        rw [hgap, hgunmod, min_eq_left ha2_lt_b.le, min_eq_right hlt.le]; exact hlt
      · have hP0 := unmod_endpoints_mul_neg hn hm hw_pos hbeta hη hdisj ha2_U
        have hgt := hrt.2.2 (eval_mul_pos_to_negR hP0 (by nlinarith only [hC, hbr, hS]))
        rw [hgap, hgunmod, min_eq_left ha2_lt_b.le, min_eq_left hgt.le]
    · set b := betaMinus m w; have hb_pos := betaMinus_pos hm hw_pos
      have hb_lt1 := betaMinus_lt_one hm hw_pos.le
      obtain ⟨η, hη, hη_lt, hdisj⟩ := exists_pos_pairwiseDisjoint_unmodRoots n m wVec
        (lt_min (by linarith : 0 < b / 2)
          (lt_min (by linarith : 0 < 1 - b) (by linarith : 0 < alpha n 2 - b)))
      obtain ⟨ε, hε, hloc⟩ := exists_pos_forall_local_reducedCharpoly hn hm hw_pos hbeta hη hdisj
      refine ⟨ε, hε, fun dV hd hd_ne hsum ↦ ?_⟩; obtain ⟨hreal, hu, hs, hsigns⟩ := hloc dV hd hsum
      have hb_U : b ∈ unmodRoots n m wVec := (mem_unmodRoots_iff hn hm hw_pos.le _).mpr (.inl rfl)
      obtain ⟨x, ⟨hxI, hxr⟩, -⟩ := hu b hb_U; obtain ⟨hL, hR⟩ := hsigns b hb_U
      have hb_least : ∀ s ∈ unmodRoots n m wVec, s ≠ b → b < s := fun s h hne ↦ by
        rcases (mem_unmodRoots_iff hn hm hw_pos.le _).mp h with rfl | rfl | ⟨k, hk, rfl⟩ | ⟨_, rfl⟩
        · exact absurd rfl hne
        · exact betaMinus_lt_betaPlus hm hw_pos.le
        · rw [mem_Icc] at hk; linarith [(alpha_strictMonoOn (n := n) (by omega)).monotoneOn
            (by simp; omega) (by simp; omega) (show 2 ≤ 2 * k by omega)]
        · exact hb_lt1.trans (by norm_num)
      have hgap : spectralGapRe (modifiedLaplacian n m wVec dV) = x := by
        rw [local_gap_eq_min_alpha_two hn hm hw hw_pos hbeta hη (hη_lt.trans_le (min_le_left _ _))
          ((hη_lt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)) hb_lt_a2.le hb_U
          hb_least hdisj hd hu hs hxI hxr, min_eq_right
          (by linarith [hxI.2, (hη_lt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)])]
      obtain ⟨C, hC, hbr⟩ :=
        sign_bridge_betaMinus_lt_alpha_two hn hm hw_pos hbeta hb_lt_a2 hη hd hd_ne
      have hrt := unique_root_lt_or_gt_of_eval_mul hη (hu b hb_U) ⟨hxI, hxr⟩ hL hR
      have hb_gt : 0 < ∑ i : Fin n, wVec i * cos (((n : ℝ) / 2 - (i.1 : ℝ)) * thetaTrig b) →
          spectralGapRe (unmodifiedLaplacian n m wVec) <
            spectralGapRe (modifiedLaplacian n m wVec dV) := fun hcp ↦ by
        have hP0 := unmod_endpoints_mul_neg hn hm hw_pos hbeta hη hdisj hb_U
        rw [hgap, hgunmod, min_eq_right hb_lt_a2.le]
        exact hrt.2.2 (eval_mul_pos_to_negR hP0 (by nlinarith only [hC, hbr, hcp]))
      refine ⟨hreal, fun h _ ↦ by linarith, fun h _ ↦ by linarith, fun hb_lt_a1 ↦ ?_,
        fun _ _ hcp ↦ hb_gt hcp, fun _ _ hcn ↦ ?_⟩
      · have hθ_lt : thetaTrig b < π / n := by
          have hlt := (thetaTrig_lt_thetaTrig_iff hb_pos.le (hb_lt1.le.trans (by norm_num))
            (alpha_nonneg n 1) (alpha_le_four n 1)).mpr hb_lt_a1
          rwa [thetaTrig_alpha (by omega) (by omega), Nat.cast_one, one_mul] at hlt
        have hθ0 := thetaTrig_pos hb_pos; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hct : ∀ i : Fin n, 0 < cos (((n : ℝ) / 2 - (i.1 : ℝ)) * thetaTrig b) := fun i ↦
          cos_pos_of_mem_Ioo (abs_lt.mp <| by
            have hi : |(n : ℝ) / 2 - (i.1 : ℝ)| ≤ (n : ℝ) / 2 := abs_le.mpr
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.1, (Nat.cast_le (α := ℝ)).mpr i.isLt.le],
               by linarith [Nat.cast_nonneg (α := ℝ) i.1, (Nat.cast_le (α := ℝ)).mpr i.isLt.le]⟩
            rw [abs_mul, abs_of_pos hθ0]
            exact (mul_le_mul_of_nonneg_right hi hθ0.le).trans_lt ((mul_lt_mul_of_pos_left hθ_lt
              (by positivity)).trans_eq (by field_simp [hn_pos.ne'])))
        obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, 0 < wVec i := by
          by_contra h; push Not at h
          exact hw_pos.not_ge
            (show cutsetSum wVec ≤ 0 from cutsetSum_def wVec ▸ sum_nonpos fun i _ ↦ h i)
        exact hb_gt (sum_pos' (fun i _ ↦ mul_nonneg (hw i) (hct i).le)
          ⟨i₀, mem_univ i₀, mul_pos hi₀ (hct i₀)⟩)
      · rw [hgap, hgunmod, min_eq_right hb_lt_a2.le]; exact hrt.1 (by nlinarith only [hC, hbr, hcn])
  · set δ₀ := deltaVec ⟨0, by omega⟩; set δ := modSum deltaVec
    have hga2 := hgunmod.trans (min_eq_left h_a2_lt_b.le)
    refine ⟨fun hS ↦ ?_, fun _ ↦ hga2 ▸
      spectralGapRe_modifiedLaplacian_le_alpha_two hn hm hw hw_pos hbeta deltaVec hdelta⟩
    set f : ℝ → ℝ := pTheta n m wVec δ₀ δ; set θ₁ : ℝ := π / n; set θ₂ : ℝ := 2 * π / n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hθ₂_pi : θ₂ < π := (div_lt_iff₀ hn_pos).mpr
      (by nlinarith [pi_pos, Nat.ofNat_le_cast (α := ℝ).mpr hn])
    have hnot := notMem_beta_of_lt hm hw_pos h_a2_lt_b
    have hf2 : f θ₂ = 0 := by
      simpa [f, θ₂] using pTheta_even hn hm hw_pos.le δ₀ δ (l := 2) (by omega) even_two hnot
    have hdiff_f : DifferentiableAt ℝ f θ₂ :=
      ((show 2 * (1 - cos θ₂) = alpha n 2 by dsimp [θ₂]; rw [alpha_def, Nat.cast_ofNat]).symm ▸
        (contDiffAt_secularP2 hm hw_pos.le δ₀ δ hnot).differentiableAt (by simp) :
        DifferentiableAt ℝ (secularP2 n m wVec δ₀ δ) (2 * (1 - cos θ₂))).comp θ₂ (by fun_prop)
    obtain ⟨θ_mid, hθI, hsl⟩ := (Filter.Eventually.and
      (Ioo_mem_nhdsLT (div_lt_div_of_pos_right (by linarith [pi_pos]) hn_pos : θ₁ < θ₂))
      (((hasDerivAt_iff_tendsto_slope.mp hdiff_f.hasDerivAt).mono_left
        (nhdsLT_le_nhdsNE _)).eventually
        (gt_mem_nhds ((lemma21_deriv_pTheta_two_neg_iff hn hm hw_pos.le δ₀ δ h_a2_lt_b.ne).mpr
          hS)))).exists
    have hf_mid : 0 < f θ_mid := by
      rw [slope_def_field, hf2, sub_zero, div_neg_iff] at hsl
      exact hsl.elim And.left fun _ ↦ by linarith [hθI.2]
    have hcont : ContinuousOn f (Set.Icc θ₁ θ_mid) := fun θ hθ ↦ by
      have hθ0 : 0 < θ := lt_of_lt_of_le (by dsimp [θ₁]; positivity) hθ.1
      have hθ2 : θ < θ₂ := lt_of_le_of_lt hθ.2 hθI.2
      have hlam : 2 * (1 - cos θ) < alpha n 2 := by
        rw [alpha_def, Nat.cast_ofNat]
        linarith [strictAntiOn_cos ⟨hθ0.le, (hθ2.trans hθ₂_pi).le⟩ ⟨by positivity, hθ₂_pi.le⟩ hθ2]
      exact (ContinuousAt.comp (g := secularP2 n m wVec δ₀ δ) (f := fun t ↦ 2 * (1 - cos t))
        (contDiffAt_secularP2 hm hw_pos.le δ₀ δ
          (notMem_beta_of_lt hm hw_pos (hlam.trans h_a2_lt_b))).continuousAt
        (by fun_prop)).continuousWithinAt
    obtain ⟨θs, hθsI, hθs0⟩ := intermediate_value_Ioo hθI.1.le hcont
      ⟨lemma21_pTheta_pi_div_neg hn hm hw hw_pos h_a2_lt_b deltaVec hdelta, hf_mid⟩
    have hθs0' : 0 < θs := (by dsimp [θ₁]; positivity : 0 < θ₁).trans hθsI.1
    have hθs2 : θs < θ₂ := hθsI.2.trans hθI.2; have hθspi : θs < π := hθs2.trans hθ₂_pi
    set lam := 2 * (1 - cos θs)
    have hlam_pos : 0 < lam := by
      have := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hθs0'.le, hθspi.le⟩ hθs0'
      rw [cos_zero] at this; dsimp [lam]; linarith
    have hlam_lt : lam < alpha n 2 := by
      dsimp [lam, θ₂]; rw [alpha_def, Nat.cast_ofNat]
      linarith [strictAntiOn_cos ⟨hθs0'.le, hθspi.le⟩ ⟨by positivity, hθ₂_pi.le⟩ hθs2]
    have hmem : (lam : ℂ) ∈ spectrumComplex (modifiedLaplacian n m wVec deltaVec) := by
      by_contra hnm; refine isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
        (ofReal_notMem_spectrumComplex_iff_isUnit.mp hnm)) ?_
      rw [det_modifiedLaplacian_sub_eq_mul_secularP2 hm hw_pos.le deltaVec
        (notMem_beta_of_lt hm hw_pos (hlam_lt.trans h_a2_lt_b))]
      change _ * f θs = 0; rw [hθs0, mul_zero]
    exact (gap_le_of_mem_spectrum hm hw hw_pos hdelta hmem hlam_pos.ne').trans_lt (hga2 ▸ hlam_lt)

/-! ### 5. Critical Thresholds `n_c(m, w)` and `n_c^*(m, w)` and Large-Star Asymptotic -/
private lemma betaMinus_lt_alpha_iff {n m l : ℕ} (hl : l ≤ n) (hn : 0 < n) (hm : 4 ≤ m)
    {w : ℝ} (hw : 0 < w) : betaMinus m w < alpha n l ↔
      (n : ℝ) < (l : ℝ) * (π / arccos (1 - betaMinus m w / 2)) := by
  have hb := betaMinus_pos hm hw
  rw [← thetaTrig_lt_thetaTrig_iff hb.le ((betaMinus_lt_one hm hw.le).trans (by norm_num)).le
      (alpha_nonneg n l) (alpha_le_four n l), thetaTrig_alpha hn.ne' hl, thetaTrig_eq_arccos,
    ← mul_div_assoc, lt_div_iff₀ (Nat.cast_pos.mpr hn),
    lt_div_iff₀ (thetaTrig_eq_arccos (betaMinus m w) ▸ thetaTrig_pos hb), mul_comm (arccos _)]
private lemma alpha_lt_betaMinus_iff {n m l : ℕ} (hl : l ≤ n) (hn : 0 < n) (hm : 4 ≤ m)
    {w : ℝ} (hw : 0 < w) : alpha n l < betaMinus m w ↔
      (l : ℝ) * (π / arccos (1 - betaMinus m w / 2)) < (n : ℝ) := by
  have hb := betaMinus_pos hm hw
  rw [← thetaTrig_lt_thetaTrig_iff (alpha_nonneg n l) (alpha_le_four n l) hb.le
      ((betaMinus_lt_one hm hw.le).trans (by norm_num)).le, thetaTrig_alpha hn.ne' hl,
    thetaTrig_eq_arccos, ← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr hn),
    div_lt_iff₀ (thetaTrig_eq_arccos (betaMinus m w) ▸ thetaTrig_pos hb), mul_comm (arccos _)]
/-- Exact lower threshold equivalence `β⁻_{m, w} < α_1 ↔ n < π / arccos(1 - β⁻_{m, w} / 2)`. -/
theorem betaMinus_lt_alpha_one_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 4 ≤ m) {w : ℝ} (hw : 0 < w) :
    betaMinus m w < alpha n 1 ↔ (n : ℝ) < Real.pi / Real.arccos (1 - betaMinus m w / 2) := by
  simpa using betaMinus_lt_alpha_iff (l := 1) hn (by omega) hm hw
/-- Exact lower threshold equivalence `α_1 < β⁻_{m, w} ↔ π / arccos(1 - β⁻_{m, w} / 2) < n`. -/
theorem alpha_one_lt_betaMinus_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 4 ≤ m) {w : ℝ} (hw : 0 < w) :
    alpha n 1 < betaMinus m w ↔ Real.pi / Real.arccos (1 - betaMinus m w / 2) < (n : ℝ) := by
  simpa using alpha_lt_betaMinus_iff (l := 1) hn (by omega) hm hw
/-- Exact upper threshold equivalence `β⁻_{m, w} < α_2 ↔ n < 2 π / arccos(1 - β⁻_{m, w} / 2)`. -/
theorem betaMinus_lt_alpha_two_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 4 ≤ m) {w : ℝ} (hw : 0 < w) :
    betaMinus m w < alpha n 2 ↔ (n : ℝ) < 2 * (Real.pi / Real.arccos (1 - betaMinus m w / 2)) := by
  simpa using betaMinus_lt_alpha_iff (l := 2) hn (by omega) hm hw
/-- Exact upper threshold equivalence `α_2 < β⁻_{m, w} ↔ 2 π / arccos(1 - β⁻_{m, w} / 2) < n`. -/
theorem alpha_two_lt_betaMinus_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 4 ≤ m) {w : ℝ} (hw : 0 < w) :
    alpha n 2 < betaMinus m w ↔ 2 * (Real.pi / Real.arccos (1 - betaMinus m w / 2)) < (n : ℝ) := by
  simpa using alpha_lt_betaMinus_iff (l := 2) hn (by omega) hm hw
/-- Asymptotic scaling `n_c(m, w) / (π √(m / w + 1)) → 1` as `m / w → ∞`. -/
theorem tendsto_modelIII_critical_threshold :
    ∀ ε > 0, ∃ M : ℝ, ∀ m : ℕ, ∀ w : ℝ, 4 ≤ m → 0 < w → M ≤ (m : ℝ) / w →
      |Real.pi / Real.arccos (1 - betaMinus m w / 2) /
        (Real.pi * Real.sqrt ((m : ℝ) / w + 1)) - 1| < ε := by
  intro ε hε; refine ⟨max 2 (2 / min ε 1), fun m w hm hw hr_ge ↦ ?_⟩
  set r : ℝ := (m : ℝ) / w; set b : ℝ := betaMinus m w; set θ : ℝ := arccos (1 - b / 2)
  have hr2 : 2 ≤ r := (le_max_left _ _).trans hr_ge; have hr_pos := zero_lt_two.trans_le hr2
  have hb_pos : 0 < b := betaMinus_pos hm hw; have hb_lt1 : b < 1 := betaMinus_lt_one hm hw.le
  have hθ_pos : 0 < θ := by simpa [θ, ← thetaTrig_eq_arccos] using thetaTrig_pos hb_pos
  have hθ_pi : θ < π := by
    simpa [θ, ← thetaTrig_eq_arccos] using thetaTrig_lt_pi (hb_lt1.trans (by norm_num))
  have hsqrt_b : sqrt b = 2 * sin (θ / 2) := by
    have hs : sin (θ / 2) ^ 2 = b / 4 := by
      rw [sin_sq_eq_half_sub, show 2 * (θ / 2) = θ by ring,
        cos_arccos (by linarith only [hb_lt1]) (by linarith only [hb_pos])]; ring
    rw [show b = (2 * sin (θ / 2)) ^ 2 by linarith only [hs]]
    exact sqrt_sq (mul_nonneg zero_le_two
      (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)))
  have hθ_le : θ ≤ (π / 2) * sqrt b := by
    rw [hsqrt_b, show (π / 2) * (2 * sin (θ / 2)) = π * sin (θ / 2) by ring]
    refine (div_le_iff₀' pi_pos).mp ?_; linarith only [mul_le_sin (by positivity : 0 ≤ θ / 2)
      (by linarith only [hθ_pi, pi_pos]), show (2 / π) * (θ / 2) = θ / π by field_simp [pi_pos.ne']]
  have hm4 : (4 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hb_mul : b * ((m : ℝ) + w - b) = w := by
    have hq0 := (starQuad_eq_zero_iff hm hw.le).mpr (.inl rfl); rw [starQuad_def] at hq0; linarith
  have hb_lt_div : b < 4 / (3 * r) := by
    have h1 := (mul_lt_mul_of_pos_left (by linarith only [hm4, hb_lt1, hw] :
      (3 / 4 : ℝ) * m < (m : ℝ) + w - b) hb_pos).trans_eq hb_mul
    rw [lt_div_iff₀ (by positivity)]; dsimp [r]
    rw [show b * (3 * ((m : ℝ) / w)) = b * (3 * m) / w by ring, div_lt_iff₀ hw]; linarith
  have hrb_eq : (r + 1) * b = 1 + b ^ 2 / w := by dsimp [r]; field_simp [hw.ne']; linarith [hb_mul]
  have hr_b_lt : (r + 1) * b < 1 + 4 / (9 * r) := by
    have h1 : b / ((m : ℝ) + w - b) = b ^ 2 / w := by
      rw [div_eq_div_iff (by linarith) hw.ne']; linear_combination -b * hb_mul
    have hb2_lt : b ^ 2 / w < 4 / (9 * r) := by
      rw [← h1, div_lt_div_iff₀ (by linarith) (by positivity)]
      nlinarith only [hb_lt_div, show (4 / (3 * r)) * (9 * r) = 12 by field_simp [hr_pos.ne']; ring,
        show (3 : ℝ) < (m : ℝ) + w - b by linarith only [hm4, hb_lt1, hw], hr_pos]
    linarith only [hrb_eq, hb2_lt]
  set s : ℝ := sqrt (r + 1); have hs_pos : 0 < s := sqrt_pos.mpr (by positivity)
  have hs_b_gt : 1 < s * sqrt b := lt_of_pow_lt_pow_left₀ 2 (by positivity) <| by
    rw [one_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hb_pos.le]
    linarith [hrb_eq, div_pos (sq_pos_of_pos hb_pos) hw]
  have hs_b_lt : s * sqrt b < 1 + 4 / (9 * r) := lt_of_pow_lt_pow_left₀ 2 (by positivity) <| by
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt hb_pos.le]
    nlinarith only [show (0 : ℝ) < 4 / (9 * r) by positivity, hr_b_lt]
  have hθ2_lt : θ ^ 2 < 6 / r := by
    have h1 : θ ^ 2 ≤ (π ^ 2 / 4) * b :=
      (pow_le_pow_left₀ hθ_pos.le hθ_le 2).trans_eq (by rw [mul_pow, sq_sqrt hb_pos.le]; ring)
    have h2 : (π ^ 2 / 4) * b < (16 / 3 : ℝ) / r := (mul_lt_mul' (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2) (by norm_num)) hb_lt_div hb_pos.le
      (by positivity)).trans_eq (by ring)
    exact (h1.trans_lt h2).trans (div_lt_div_of_pos_right (by norm_num) hr_pos)
  set δ : ℝ := 1 / r; have hδ_pos : 0 < δ := by positivity
  have hδ_lt_eps : 2 * δ ≤ ε := by
    have hm2 := (div_le_iff₀ (lt_min hε zero_lt_one)).mp ((le_max_right _ _).trans hr_ge)
    linarith only [((div_le_div_iff₀ hr_pos zero_lt_two).mpr (by linarith) : δ ≤ min ε 1 / 2),
      min_le_left ε 1]
  have hθs_lt : θ * s * (1 - δ) < 1 + δ := by
    have hθ24 : θ ^ 2 / 24 < δ := by
      linarith only [div_lt_div_of_pos_right hθ2_lt (by norm_num : (0 : ℝ) < 24),
        show (6 / r) / 24 = δ / 4 by dsimp [δ]; ring, hδ_pos]
    have ha := (mul_lt_mul_of_pos_left (sub_lt_sub_left hθ24 1) hθ_pos).trans
      (by linarith [sin_gt_sub_cube (half_pos hθ_pos), hsqrt_b] : θ * (1 - θ ^ 2 / 24) < sqrt b)
    linarith only [mul_lt_mul_of_pos_left ha hs_pos, hs_b_lt,
      show 4 / (9 * r) < δ by dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) hr_pos]; linarith]
  set u : ℝ := π / θ / (π * s)
  have hu_eq : u = 1 / (θ * s) := by dsimp [u]; field_simp [pi_pos.ne', hθ_pos.ne', hs_pos.ne']
  have hu_lt_one : u < 1 := by
    rw [hu_eq, div_lt_one (mul_pos hθ_pos hs_pos)]
    linarith [hs_b_gt, mul_lt_mul_of_pos_left (by linarith [sin_lt (half_pos hθ_pos), hsqrt_b] :
      sqrt b < θ) hs_pos]
  have hu_gt : 1 - 2 * δ < u := by
    rw [hu_eq, lt_div_iff₀ (mul_pos hθ_pos hs_pos)]
    have h1d : 0 < 1 - δ := by
      linarith only [(div_le_div_of_nonneg_left zero_le_one zero_lt_two hr2 : δ ≤ 1 / 2)]
    refine lt_of_mul_lt_mul_right (?_ : (1 - 2 * δ) * (θ * s) * (1 - δ) < 1 * (1 - δ)) h1d.le
    rcases le_or_gt (1 - 2 * δ) 0 with hle0 | hgt0
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle0
        (mul_pos hθ_pos hs_pos).le) h1d.le).trans_lt (mul_pos zero_lt_one h1d)
    · nlinarith only [mul_lt_mul_of_pos_left hθs_lt hgt0, sq_pos_of_pos hδ_pos]
  change |u - 1| < ε; rw [abs_of_neg (sub_neg.mpr hu_lt_one)]; linarith only [hu_gt, hδ_lt_eps]

/-! ### 6. Multi-Branch Non-Vacuity Witnesses (`(a)–(e)`) -/
private lemma betaMinus_four_two_bounds :
    2 - sqrt 3 < betaMinus 4 2 ∧ betaMinus 4 2 < 2 - sqrt 2 ∧ betaMinus 4 2 < 1 := by
  have h1 : 0 < starQuad 4 2 (2 - sqrt 3) := by
    rw [starQuad_def]; push_cast; nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg 3]
  refine ⟨?_, ((starQuad_lt_zero_iff (by omega) (by norm_num)).mp (by
    rw [starQuad_def]; push_cast
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2])).1,
    betaMinus_lt_one (by omega) (by norm_num)⟩
  rw [starQuad_eq_mul_sub (by omega) (by norm_num)] at h1; by_contra hle; push Not at hle
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle)
    (show 2 - sqrt 3 - betaPlus 4 2 ≤ 0 by
      linarith [four_lt_betaPlus (by omega : 4 ≤ 4) (by norm_num : (0 : ℝ) < 2), sqrt_nonneg 3])]
private lemma alpha_twelve_two : alpha 12 2 = 2 - sqrt 3 := by
  rw [alpha_def]; push_cast; rw [show (2 : ℝ) * π / 12 = π / 6 by ring, cos_pi_div_six]; ring
private lemma ne_alpha_of_between {n k : ℕ} (hk : k + 1 ≤ n) {b : ℝ} (hlo : alpha n k < b)
    (hhi : b < alpha n (k + 1)) : ∀ l ≤ n, b ≠ alpha n l := fun l hl hEq ↦ by
  have hm := (alpha_strictMonoOn (n := n) (by omega)).monotoneOn; rcases le_or_gt l k with h | h
  exacts [absurd (hm hl (Nat.le_of_succ_le hk) h) (by linarith), absurd (hm hk hl h) (by linarith)]
private lemma hbeta_twelve : ∀ l ≤ 12, betaMinus 4 2 ≠ alpha 12 l := ne_alpha_of_between (n := 12)
  (k := 2) (by omega) (alpha_twelve_two.symm ▸ betaMinus_four_two_bounds.1)
  ((show alpha 12 3 = 2 - sqrt 2 by
    rw [alpha_def]; push_cast; rw [show (3 : ℝ) * π / 12 = π / 4 by ring, cos_pi_div_four]; ring
  ).symm ▸ betaMinus_four_two_bounds.2.1)
private lemma sum_ite_pair {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) (f : Fin n → ℝ) :
    ∑ i : Fin n, (if i.1 = 0 ∨ i.1 = k then (1 : ℝ) else 0) * f i =
      f ⟨0, Nat.zero_lt_of_lt hkn⟩ + f ⟨k, hkn⟩ := by
  let i0 : Fin n := ⟨0, Nat.zero_lt_of_lt hkn⟩; let ik : Fin n := ⟨k, hkn⟩
  rw [sum_eq_add i0 ik (fun h ↦ hk0.ne (congrArg Fin.val h))]
  exacts [by simp [i0, ik, hk0.ne'], fun j _ hj ↦ by simp
    [show j.1 ≠ 0 from fun h ↦ hj.1 (Fin.ext h), show j.1 ≠ k from fun h ↦ hj.2 (Fin.ext h)],
    by simp, by simp]
private lemma witness_six_four_two_angles : alpha 6 1 < betaMinus 4 2 ∧ betaMinus 4 2 < alpha 6 2 ∧
    -1 < cos (3 * thetaTrig (betaMinus 4 2)) ∧ cos (3 * thetaTrig (betaMinus 4 2)) < 0 := by
  have ha1 : alpha 6 1 < betaMinus 4 2 := (show alpha 6 1 = 2 - sqrt 3 by
    rw [alpha_def]; push_cast; rw [one_mul, cos_pi_div_six]; ring
  ).symm ▸ betaMinus_four_two_bounds.1
  have ha2 : betaMinus 4 2 < alpha 6 2 := (show alpha 6 2 = 1 by
    rw [alpha_def]; push_cast; rw [show (2 : ℝ) * π / 6 = π / 3 by ring, cos_pi_div_three]; ring
  ).symm ▸ betaMinus_four_two_bounds.2.2
  have hb0 := (betaMinus_pos (by omega : 4 ≤ 4) (by norm_num : (0 : ℝ) < 2)).le
  have h1 := (thetaTrig_lt_thetaTrig_iff (alpha_nonneg 6 1) (alpha_le_four 6 1) hb0
    (ha2.le.trans (alpha_le_four 6 2))).mpr ha1
  have h2 := (thetaTrig_lt_thetaTrig_iff hb0 (ha2.le.trans (alpha_le_four 6 2))
    (alpha_nonneg 6 2) (alpha_le_four 6 2)).mpr ha2
  rw [thetaTrig_alpha (by norm_num) (by omega), Nat.cast_one, one_mul, Nat.cast_ofNat] at h1
  rw [thetaTrig_alpha (by norm_num) (by omega), Nat.cast_ofNat, Nat.cast_ofNat] at h2
  have ht : 3 * thetaTrig (betaMinus 4 2) ∈ Set.Icc 0 π :=
    ⟨mul_nonneg (by norm_num) (thetaTrig_nonneg _), by linarith⟩
  exact ⟨ha1, ha2, by simpa [cos_pi] using strictAntiOn_cos ht ⟨pi_pos.le, le_rfl⟩ (by linarith),
    by
      simpa [cos_pi_div_two] using
        strictAntiOn_cos ⟨by positivity, show π / 2 ≤ π by linarith [pi_pos]⟩ ht (by linarith)⟩
private lemma hbeta_six : ∀ l ≤ 6, betaMinus 4 2 ≠ alpha 6 l := ne_alpha_of_between (n := 6)
  (k := 1) (by omega) witness_six_four_two_angles.1 witness_six_four_two_angles.2.1
private lemma exists_hubMod_small {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ dV : Fin m → ℝ, (∀ j, 0 ≤ dV j) ∧ dV ≠ 0 ∧ modSum dV < ε := by
  let dV := hubMod m (min 1 (ε / 2)); have ht := lt_min zero_lt_one (half_pos hε)
  exact ⟨dV, hubMod_nonneg ht.le, fun h ↦ ht.ne' (by simpa [dV] using congrFun h ⟨0, hm⟩),
    by rw [modSum_hubMod hm]; exact (min_le_right 1 _).trans_lt (half_lt_self hε)⟩
/-- Non-vacuity witness for case `(a)`: `n = 12, m = 4`, `α_2 < β⁻`, `S < 0`, gap decreases. -/
theorem witness_modelIII_case_a :
    let wVec : Fin 12 → ℝ := fun i ↦ if i.1 = 0 then 2 else 0
    (∀ i, 0 ≤ wVec i) ∧ 0 < wVec ⟨0, by omega⟩ ∧ 0 < cutsetSum wVec ∧
      alpha 12 2 < betaMinus 4 (cutsetSum wVec) ∧
      ∃ deltaVec : Fin 4 → ℝ, (∀ j, 0 ≤ deltaVec j) ∧ deltaVec ≠ 0 ∧
        secularSlopeS 4 12 wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec) < 0 ∧
        spectralGapRe (modifiedLaplacian 12 4 wVec deltaVec) <
          spectralGapRe (unmodifiedLaplacian 12 4 wVec) := by
  intro wVec; have hw : ∀ i, 0 ≤ wVec i := fun i ↦ by dsimp [wVec]; split_ifs <;> norm_num
  have hsum_w : cutsetSum wVec = 2 := by simp [cutsetSum_def, wVec]
  have h_a2_lt_b : alpha 12 2 < betaMinus 4 (cutsetSum wVec) :=
    hsum_w.symm ▸ alpha_twelve_two.symm ▸ betaMinus_four_two_bounds.1
  obtain ⟨ε, hε, hloc⟩ := (theoremC_modelIII (n := 12) (m := 4) (by omega) (by omega) hw
    (by rw [hsum_w]; norm_num) (hsum_w ▸ hbeta_twelve)).1
  set t : ℝ := min 1 (ε / 8); have ht := lt_min zero_lt_one (by linarith : 0 < ε / 8)
  let dV : Fin 4 → ℝ := fun _ ↦ t; have hmod : modSum dV = 4 * t := by simp [modSum_def, dV]
  have hS : secularSlopeS 4 12 wVec (dV ⟨0, by omega⟩) (modSum dV) < 0 := by
    have hs3 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [secularSlopeS_def, hsum_w, Nat.cast_ofNat, hmod, alpha_twelve_two,
      show starQuad 4 2 (2 - sqrt 3) = 2 * sqrt 3 - 3 by rw [starQuad_def]; push_cast; nlinarith,
      show ∑ i : Fin 12, wVec i * cos (2 * (i.1 : ℝ) * π / (12 : ℝ)) = 2 by simp [wVec]]
    change 4 * t - (4 * t - t * (2 - sqrt 3)) / (2 * sqrt 3 - 3) * 2 < 0
    rw [sub_neg, div_mul_eq_mul_div, lt_div_iff₀ (by nlinarith [hs3, sqrt_nonneg 3])]
    nlinarith [ht, hs3, sqrt_nonneg 3]
  exact ⟨hw, by simp [wVec], by rw [hsum_w]; norm_num, h_a2_lt_b, dV, fun _ ↦ ht.le,
    fun h ↦ ht.ne' (congrFun h 0), hS, (hloc dV (fun _ ↦ ht.le) (fun h ↦ ht.ne' (congrFun h 0))
      (by rw [hmod]; linarith [min_le_right 1 (ε / 8)])).2.1 h_a2_lt_b hS⟩
/-- Non-vacuity witness for case `(b)`: `n = 12, m = 4`, `α_2 < β⁻`, `S > 0`, gap unchanged. -/
theorem witness_modelIII_case_b :
    let wVec : Fin 12 → ℝ := fun i ↦ if i.1 = 0 ∨ i.1 = 6 then 1 else 0
    (∀ i, 0 ≤ wVec i) ∧ 0 < wVec ⟨0, by omega⟩ ∧ 0 < cutsetSum wVec ∧
      alpha 12 2 < betaMinus 4 (cutsetSum wVec) ∧
      ∃ deltaVec : Fin 4 → ℝ, (∀ j, 0 ≤ deltaVec j) ∧ deltaVec ≠ 0 ∧
        0 < secularSlopeS 4 12 wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec) ∧
        spectralGapRe (modifiedLaplacian 12 4 wVec deltaVec) =
          spectralGapRe (unmodifiedLaplacian 12 4 wVec) := by
  intro wVec; have hw : ∀ i, 0 ≤ wVec i := fun i ↦ by dsimp [wVec]; split_ifs <;> norm_num
  have hsum_w : cutsetSum wVec = 2 := by simp [cutsetSum_def, wVec]; norm_cast
  have h_a2_lt_b : alpha 12 2 < betaMinus 4 (cutsetSum wVec) :=
    hsum_w.symm ▸ alpha_twelve_two.symm ▸ betaMinus_four_two_bounds.1
  obtain ⟨ε, hε, hloc⟩ := (theoremC_modelIII (n := 12) (m := 4) (by omega) (by omega) hw
    (by rw [hsum_w]; norm_num) (hsum_w ▸ hbeta_twelve)).1
  obtain ⟨dV, hd, hne, hlt⟩ := exists_hubMod_small (m := 4) (by omega) hε
  have hS : 0 < secularSlopeS 4 12 wVec (dV ⟨0, by omega⟩) (modSum dV) := by
    rw [secularSlopeS_def, Nat.cast_ofNat,
      show ∑ i : Fin 12, wVec i * cos (2 * (i.1 : ℝ) * π / (12 : ℝ)) = 0 by
        rw [show (∑ i : Fin 12, wVec i * cos _) = cos 0 + cos ((2 : ℝ) * 6 * π / 12) from by
            simpa [wVec] using sum_ite_pair (n := 12) (k := 6) (by omega) (by omega)
              (fun i : Fin 12 ↦ cos (2 * (i.1 : ℝ) * π / 12)),
          show (2 : ℝ) * 6 * π / 12 = π by ring, cos_zero, cos_pi]; norm_num,
      mul_zero, sub_zero]
    exact modSum_pos_of_ne_zero hd hne
  exact ⟨hw, by simp [wVec], by rw [hsum_w]; norm_num, h_a2_lt_b, dV, hd, hne, hS,
    (hloc dV hd hne hlt).2.2.1 h_a2_lt_b hS⟩
/-- Non-vacuity witness for case `(c)`: `n = 4, m = 4`, `β⁻ < α_1`, gap increases. -/
theorem witness_modelIII_case_c :
    let wVec : Fin 4 → ℝ := unitCutset 4
    (∀ i, 0 ≤ wVec i) ∧ 0 < wVec ⟨0, by omega⟩ ∧ 0 < cutsetSum wVec ∧
      betaMinus 4 (cutsetSum wVec) < alpha 4 1 ∧
      ∃ deltaVec : Fin 4 → ℝ, (∀ j, 0 ≤ deltaVec j) ∧ deltaVec ≠ 0 ∧
        spectralGapRe (unmodifiedLaplacian 4 4 wVec) <
          spectralGapRe (modifiedLaplacian 4 4 wVec deltaVec) := by
  intro wVec; have hsum_w : cutsetSum wVec = 1 := cutsetSum_unitCutset (by omega)
  have hb_lt_a1 : betaMinus 4 (cutsetSum wVec) < alpha 4 1 := by
    rw [hsum_w, show alpha 4 1 = 2 - sqrt 2 by
      rw [alpha_def]; push_cast; rw [one_mul, cos_pi_div_four]; ring]
    exact ((starQuad_lt_zero_iff (by omega) (by norm_num)).mp (by
      rw [starQuad_def]; push_cast
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2])).1
  obtain ⟨ε, hε, hloc⟩ := (theoremC_modelIII (n := 4) (m := 4) (by omega) (by omega)
    (unitCutset_nonneg 4) (by rw [hsum_w]; norm_num) (ne_alpha_of_between (n := 4) (k := 0)
      (by omega) (alpha_zero 4 ▸ betaMinus_pos (m := 4) (by omega)
        (by rw [hsum_w]; norm_num : 0 < cutsetSum wVec)) hb_lt_a1)).1
  obtain ⟨dV, hd, hne, hlt⟩ := exists_hubMod_small (m := 4) (by omega) hε
  exact ⟨unitCutset_nonneg 4, by simp [wVec], by rw [hsum_w]; norm_num, hb_lt_a1, dV, hd, hne,
    (hloc dV hd hne hlt).2.2.2.1 hb_lt_a1⟩
/-- Witness for `(d)`: `n = 6, m = 4`, `α_1 < β⁻ < α_2`, positive cosine sum, gap increases. -/
theorem witness_modelIII_case_d :
    let wVec : Fin 6 → ℝ := fun i ↦ if i.1 = 0 ∨ i.1 = 3 then 1 else 0
    (∀ i, 0 ≤ wVec i) ∧ 0 < wVec ⟨0, by omega⟩ ∧ 0 < cutsetSum wVec ∧
      alpha 6 1 < betaMinus 4 (cutsetSum wVec) ∧
      betaMinus 4 (cutsetSum wVec) < alpha 6 2 ∧
      0 < ∑ i : Fin 6, wVec i *
        Real.cos (((6 : ℝ) / 2 - (i.1 : ℝ)) * thetaTrig (betaMinus 4 (cutsetSum wVec))) ∧
      ∃ deltaVec : Fin 4 → ℝ, (∀ j, 0 ≤ deltaVec j) ∧ deltaVec ≠ 0 ∧
        spectralGapRe (unmodifiedLaplacian 6 4 wVec) <
          spectralGapRe (modifiedLaplacian 6 4 wVec deltaVec) := by
  intro wVec; have hw : ∀ i, 0 ≤ wVec i := fun i ↦ by dsimp [wVec]; split_ifs <;> norm_num
  have hsum_w : cutsetSum wVec = 2 := by simp [cutsetSum_def, wVec]; norm_cast
  obtain ⟨ha1_lt_b, hb_lt_a2, hcos_gt, -⟩ := witness_six_four_two_angles
  rw [← hsum_w] at ha1_lt_b hb_lt_a2 hcos_gt
  have hcos_sum : 0 < ∑ i : Fin 6, wVec i *
      cos (((6 : ℝ) / 2 - (i.1 : ℝ)) * thetaTrig (betaMinus 4 (cutsetSum wVec))) := by
    have h := sum_ite_pair (n := 6) (k := 3) (by omega) (by omega)
      (fun i : Fin 6 ↦ cos (((6 : ℝ) / 2 - (i.1 : ℝ)) * thetaTrig (betaMinus 4 (cutsetSum wVec))))
    simp only [show (6 : ℝ) / 2 = 3 by norm_num, Nat.cast_zero, sub_zero, Nat.cast_ofNat, sub_self,
      zero_mul, cos_zero] at h
    change 0 < ∑ i : Fin 6, (if i.1 = 0 ∨ i.1 = 3 then (1 : ℝ) else 0) * _; linarith
  obtain ⟨ε, hε, hloc⟩ := (theoremC_modelIII (n := 6) (m := 4) (by omega) (by omega) hw
    (by rw [hsum_w]; norm_num) (hsum_w ▸ hbeta_six)).1
  obtain ⟨dV, hd, hne, hlt⟩ := exists_hubMod_small (m := 4) (by omega) hε
  exact ⟨hw, by simp [wVec], by rw [hsum_w]; norm_num, ha1_lt_b, hb_lt_a2, hcos_sum, dV, hd, hne,
    (hloc dV hd hne hlt).2.2.2.2.1 ha1_lt_b hb_lt_a2 hcos_sum⟩
/-- Witness for `(e)`: `n = 6, m = 4`, `α_1 < β⁻ < α_2`, negative cosine sum, gap decreases. -/
theorem witness_modelIII_case_e :
    let wVec : Fin 6 → ℝ := fun i ↦ if i.1 = 0 then 2 else 0
    (∀ i, 0 ≤ wVec i) ∧ 0 < wVec ⟨0, by omega⟩ ∧ 0 < cutsetSum wVec ∧
      alpha 6 1 < betaMinus 4 (cutsetSum wVec) ∧
      betaMinus 4 (cutsetSum wVec) < alpha 6 2 ∧
      ∑ i : Fin 6, wVec i *
        Real.cos (((6 : ℝ) / 2 - (i.1 : ℝ)) * thetaTrig (betaMinus 4 (cutsetSum wVec))) < 0 ∧
      ∃ deltaVec : Fin 4 → ℝ, (∀ j, 0 ≤ deltaVec j) ∧ deltaVec ≠ 0 ∧
        spectralGapRe (modifiedLaplacian 6 4 wVec deltaVec) <
          spectralGapRe (unmodifiedLaplacian 6 4 wVec) := by
  intro wVec; have hw : ∀ i, 0 ≤ wVec i := fun i ↦ by dsimp [wVec]; split_ifs <;> norm_num
  have hsum_w : cutsetSum wVec = 2 := by simp [cutsetSum_def, wVec]
  obtain ⟨ha1_lt_b, hb_lt_a2, -, hcos_neg⟩ := witness_six_four_two_angles
  rw [← hsum_w] at ha1_lt_b hb_lt_a2 hcos_neg
  have hcos_sum : ∑ i : Fin 6, wVec i *
      cos (((6 : ℝ) / 2 - (i.1 : ℝ)) * thetaTrig (betaMinus 4 (cutsetSum wVec))) < 0 := by
    rw [hsum_w] at hcos_neg ⊢; simp [wVec, show (6 : ℝ) / 2 = 3 by norm_num]; linarith
  obtain ⟨ε, hε, hloc⟩ := (theoremC_modelIII (n := 6) (m := 4) (by omega) (by omega) hw
    (by rw [hsum_w]; norm_num) (hsum_w ▸ hbeta_six)).1
  obtain ⟨dV, hd, hne, hlt⟩ := exists_hubMod_small (m := 4) (by omega) hε
  exact ⟨hw, by simp [wVec], by rw [hsum_w]; norm_num, ha1_lt_b, hb_lt_a2, hcos_sum, dV, hd, hne,
    (hloc dV hd hne hlt).2.2.2.2.2 ha1_lt_b hb_lt_a2 hcos_sum⟩
end Papers.arxiv_2409_01244
