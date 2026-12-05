module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov and Feng Shao,
"Fekete's lemma in Banach spaces", arXiv:2411.17380 (v1), https://arxiv.org/abs/2411.17380v1.
Original paper copyright (c) 2024 Aleksei Kulikov and Feng Shao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Subadditive.DeBruijnErdos
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Extension of the de Bruijn–Erdős Subadditive Lemma

Formalization of Section 3 of Aleksei Kulikov and Feng Shao, *Fekete's lemma in Banach spaces*
(`arXiv:2411.17380v1`, <https://arxiv.org/abs/2411.17380v1>):

1. **One-dimensional positive extension**: if $a : \mathbb{N} \to \mathbb{R}$ satisfies
   $|a(n + m)| \le |a(n) + a(m)|$ on the de Bruijn–Erdős cone $n/2 \le m \le 2n$ ($n, m \ge 1$),
   then $a(n) / n$ converges in $\mathbb{R}$, and the same holds for any sequence in a
   1-dimensional real normed space (`Module.finrank ℝ X = 1`).
2. **Planar Euclidean counterexample**: the explicit spiral sequence
   `planarCounterexampleSeq` in `EuclideanSpace ℝ (Fin 2)` with radius
   $r_n = n + n / \sqrt{\ln(n + 1)}$ and angle $\theta_n = (\ln n)^{1/4} / 100$ satisfies
   $\|v_{n+m}\| \le \|v_n + v_m\|$ on the cone $n/2 \le m \le 2n$ ($n, m \ge 1$) and
   $\|v_n / n\| \to 1$, yet $v_n / n$ fails to converge in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `exists_tendsto_div_of_abs_add_le`,
  `exists_tendsto_inv_smul_of_norm_add_le_of_finrank_eq_one`,
  `exists_tendsto_inv_smul_of_le_two_mul_of_finrank_eq_one`.
* `planarCounterexampleRadius`, `planarCounterexampleAngle`,
  `planarCounterexampleSeq`, `norm_add_planarCounterexampleSeq_sq`.
* `tendsto_planarCounterexampleRadius_div`,
  `planarCounterexampleRadius_add_sq_le`,
  `planarCounterexampleAngle_mono`,
  `planarCounterexampleAngle_two_mul_sub_le`.
* `norm_planarCounterexampleSeq_add_le`,
  `tendsto_norm_inv_smul_planarCounterexampleSeq`,
  `not_exists_tendsto_inv_smul_planarCounterexampleSeq`,
  `planarCounterexampleSeq_spec`,
  `exists_euclidean_fin_two_deBruijnErdos_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.17380v1`, Section 3):

* **Section 3, `\label{Prop.1-D}` and 1-dimensional spaces (lines 221, 294–316, 354)**:
  `exists_tendsto_div_of_abs_add_le`,
  `exists_tendsto_inv_smul_of_norm_add_le_of_finrank_eq_one`,
  `exists_tendsto_inv_smul_of_le_two_mul_of_finrank_eq_one`.
* **Section 3, planar radius estimate `\eqref{Eq.r_n}` (lines 318–331)**:
  `planarCounterexampleRadius`,
  `tendsto_planarCounterexampleRadius_div`,
  `planarCounterexampleRadius_add_sq_le`.
* **Section 3, planar angle estimate `\eqref{Eq.theta_2n-n}` (lines 332–339)**:
  `planarCounterexampleAngle`,
  `planarCounterexampleAngle_mono`,
  `planarCounterexampleAngle_two_mul_sub_le`.
* **Section 3, planar counterexample and divergence (lines 340–349)**:
  `planarCounterexampleSeq`,
  `norm_planarCounterexampleSeq_add_le`,
  `tendsto_norm_inv_smul_planarCounterexampleSeq`,
  `not_exists_tendsto_inv_smul_planarCounterexampleSeq`,
  `planarCounterexampleSeq_spec`,
  `exists_euclidean_fin_two_deBruijnErdos_counterexample`.

## Formalization Notes

Minor typographical discrepancies in intermediate expressions of the Section 3 proof in
`arXiv:2411.17380v1` do not affect the statements:
* On lines 334 and 338, with $\theta_n = (\ln n)^{1/4}/100$, the difference
  $\theta_{2n} - \theta_n$ has denominator $100$ rather than $50$ (giving the tighter bound
  $2^{3/4}/400$ in place of $2^{3/4}/200$); the inequality `\eqref{Eq.theta_2n-n}` still holds.
* On lines 345 and 347, the proof writes $(\ln n + 1)^{-3/2}$ and $(\ln n + 1)^{3/2}$ in place of
  $\ln(n + 1)^{3/2}$ from `\eqref{Eq.r_n}`; using `\eqref{Eq.theta_2n-n}` directly yields
  $\frac{1}{2}(\theta_{2n} - \theta_n)^2 \le \frac{1}{5000}\ln(n + 1)^{-3/2} \le
  \frac{1}{100}\ln(n + 1)^{-3/2}$, matching `\eqref{Eq.r_n}` verbatim.
-/

@[expose] public section

open Filter NormedSpace Set
open scoped Topology

namespace Papers.arxiv_2411_17380

/-! ### 1. One-dimensional cone-restricted de Bruijn–Erdős extension -/

private lemma abs_add_eq_abs_sub_of_mul_nonpos {x y : ℝ} (hxy : x * y ≤ 0) :
    |x + y| = |(|x| - |y|)| := by
  rcases mul_nonpos_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, sub_neg_eq_add]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_sub_comm]; ring_nf

private lemma norm_add_cone_of_le_two_mul {X : Type*} [SeminormedAddCommGroup X] {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → n ≤ m → m ≤ 2 * n → ‖v (n + m)‖ ≤ ‖v n + v m‖) :
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) → ‖v (n + m)‖ ≤ ‖v n + v m‖ := by
  intro n m hn hm hnm hmn
  rcases le_or_gt n m with hle | hlt
  · exact hv n m hn hle (by exact_mod_cast hmn)
  · rw [add_comm n m, add_comm (v n) (v m)]
    exact hv m n hm hlt.le (by exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * (m : ℝ)))

/-- One-dimensional de Bruijn–Erdős extension: if a real sequence `a : ℕ → ℝ` satisfies
`|a (n + m)| ≤ |a n + a m|` whenever `1 ≤ n`, `1 ≤ m`, and `(n : ℝ) / 2 ≤ m ≤ 2 * n`, then
`a n / n` converges in `ℝ`. -/
theorem exists_tendsto_div_of_abs_add_le {a : ℕ → ℝ}
    (ha : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) → |a (n + m)| ≤ |a n + a m|) :
    ∃ l : ℝ, Filter.Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) Filter.atTop (𝓝 l) := by
  have hsub : Subadditive.IsDeBruijnErdosSubadditive (fun n : ℕ ↦ |a n|) :=
    Subadditive.isDeBruijnErdosSubadditive_iff_real.mpr fun n m hn hm hnm hmn ↦
      (ha n m hn hm hnm hmn).trans (abs_add_le (a n) (a m))
  set L : ℝ := Subadditive.deBruijnErdosLim (fun n : ℕ ↦ |a n|)
  have hres := hsub.tendsto_div_of_nonneg (fun n _ ↦ abs_nonneg (a n))
  have hL_nonneg : 0 ≤ L := hres.1
  have hL_lim : Tendsto (fun n : ℕ ↦ |a n| / (n : ℝ)) atTop (𝓝 L) := hres.2
  rcases eq_or_lt_of_le hL_nonneg with hL0 | hLpos
  · refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    have hnorm_eq : (fun n : ℕ ↦ ‖a n / (n : ℝ)‖) = fun n : ℕ ↦ |a n| / (n : ℝ) := by
      ext n; rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    rw [hnorm_eq, hL0]; exact hL_lim
  · set ε : ℝ := L / 8
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hL_lim.eventually (Ioo_mem_nhds (sub_lt_self L hε) (lt_add_of_pos_right L hε)))
    set N : ℕ := max N₀ 3
    have hbounds : ∀ n : ℕ, N ≤ n →
        (n : ℝ) * (L - ε) < |a n| ∧ |a n| < (n : ℝ) * (L + ε) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      obtain ⟨hlo, hhi⟩ := hN₀ n ((le_max_left N₀ 3).trans hn)
      exact ⟨(mul_comm (n : ℝ) _).trans_lt ((lt_div_iff₀ hn_pos).mp hlo),
        ((div_lt_iff₀ hn_pos).mp hhi).trans_eq (mul_comm _ _)⟩
    have hne0 : ∀ n : ℕ, N ≤ n → a n ≠ 0 := fun n hn ha0 ↦ by
      have hlo := (hbounds n hn).1; rw [ha0, abs_zero] at hlo
      have hpos : 0 < (n : ℝ) * (L - ε) :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (by dsimp only [ε]; linarith)
      linarith
    have hsame_sign : ∀ n : ℕ, N ≤ n → 0 < a n * a (n + 1) := fun n hn ↦ by
      by_contra! hnp
      obtain ⟨_, hhi_n⟩ := hbounds n hn
      obtain ⟨hlo_n1, hhi_n1⟩ := hbounds (n + 1) (by omega)
      obtain ⟨hlo_2n1, _⟩ := hbounds (2 * n + 1) (by omega)
      have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast (le_max_right N₀ 3).trans hn
      have hcone := ha n (n + 1) (by omega) (by omega)
        (by push_cast; linarith) (by push_cast; linarith)
      rw [show n + (n + 1) = 2 * n + 1 by omega] at hcone
      have habs_diff : |a n + a (n + 1)| < L + (2 * (n : ℝ) + 1) * ε := by
        rw [abs_add_eq_abs_sub_of_mul_nonpos hnp]; push_cast at hlo_n1 hhi_n1
        exact abs_lt.mpr ⟨by linarith [(hbounds n hn).1], by linarith [(hbounds n hn).1]⟩
      rw [show ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 by push_cast; ring] at hlo_2n1
      have hcontra : (2 * (n : ℝ) + 1) * (L - 2 * ε) < L := by linarith
      have h7_le : 7 * (3 * L / 4) ≤ (2 * (n : ℝ) + 1) * (L - 2 * ε) := by
        rw [show L - 2 * ε = 3 * L / 4 by dsimp only [ε]; ring]; nlinarith
      linarith
    rcases lt_or_gt_of_ne (hne0 N le_rfl) with hN_neg | hN_pos
    · have hneg_all : ∀ k : ℕ, a (N + k) < 0 := fun k ↦ by
        induction k with
        | zero => simpa using hN_neg
        | succ k ih => rw [← add_assoc]; nlinarith [hsame_sign (N + k) (Nat.le_add_right N k)]
      refine ⟨-L, hL_lim.neg.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      dsimp only; rw [abs_of_neg (hneg_all k)]; ring
    · have hpos_all : ∀ k : ℕ, 0 < a (N + k) := fun k ↦ by
        induction k with
        | zero => simpa using hN_pos
        | succ k ih =>
          rw [← add_assoc]
          exact pos_of_mul_pos_right (hsame_sign (N + k) (Nat.le_add_right N k)) ih.le
      refine ⟨L, hL_lim.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      dsimp only; rw [abs_of_pos (hpos_all k)]

/-- One-dimensional normed-space de Bruijn–Erdős extension: if `X` is a 1-dimensional real
normed space (`Module.finrank ℝ X = 1`) and `v : ℕ → X` satisfies `‖v (n + m)‖ ≤ ‖v n + v m‖`
whenever `1 ≤ n`, `1 ≤ m`, and `(n : ℝ) / 2 ≤ m ≤ 2 * n`, then `(n : ℝ)⁻¹ • v n` converges in
`X`. -/
theorem exists_tendsto_inv_smul_of_norm_add_le_of_finrank_eq_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : Module.finrank ℝ X = 1) {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) → ‖v (n + m)‖ ≤ ‖v n + v m‖) :
    ∃ l : X, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 l) := by
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hdim
  set u : X := e 1
  have hu0 : u ≠ 0 := fun h0 ↦ by have : e 1 = 0 := h0; simp at this
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hrep : ∀ x : X, x = (e.symm x) • u := fun x ↦ by
    calc
      x = e (e.symm x) := (e.apply_symm_apply x).symm
      _ = e ((e.symm x) • (1 : ℝ)) := by simp
      _ = (e.symm x) • u := e.map_smul _ _
  have hnorm_rep : ∀ x : X, ‖x‖ = |e.symm x| * ‖u‖ := fun x ↦ by
    conv_lhs => rw [hrep x]
    rw [norm_smul, Real.norm_eq_abs]
  set a : ℕ → ℝ := fun n ↦ e.symm (v n)
  have ha : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) → |a (n + m)| ≤ |a n + a m| := by
    intro n m hn hm hnm hmn
    have hmul : |a (n + m)| * ‖u‖ ≤ |a n + a m| * ‖u‖ := by
      dsimp only [a]; rw [← hnorm_rep (v (n + m)), ← map_add e.symm, ← hnorm_rep (v n + v m)]
      exact hv n m hn hm hnm hmn
    exact le_of_mul_le_mul_right hmul hu_pos
  obtain ⟨l, hl⟩ := exists_tendsto_div_of_abs_add_le ha
  refine ⟨l • u, (hl.smul_const u).congr fun n ↦ ?_⟩
  conv_rhs => rw [hrep (v n)]
  rw [smul_smul, inv_mul_eq_div]

/-- Symmetric-cone form of the 1-dimensional normed-space de Bruijn–Erdős extension: assuming
`‖v (n + m)‖ ≤ ‖v n + v m‖` for `1 ≤ n ≤ m ≤ 2 * n` already implies convergence of
`(n : ℝ)⁻¹ • v n` when `Module.finrank ℝ X = 1`. -/
theorem exists_tendsto_inv_smul_of_le_two_mul_of_finrank_eq_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : Module.finrank ℝ X = 1) {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → n ≤ m → m ≤ 2 * n → ‖v (n + m)‖ ≤ ‖v n + v m‖) :
    ∃ l : X, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 l) :=
  exists_tendsto_inv_smul_of_norm_add_le_of_finrank_eq_one hdim (norm_add_cone_of_le_two_mul hv)

/-! ### 2. Planar Euclidean counterexample sequence and API -/

/-- Radial coordinate $r_n = n + n / \sqrt{\ln(n + 1)}$ of the planar counterexample sequence in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCounterexampleRadius (n : ℕ) : ℝ :=
  (n : ℝ) + (n : ℝ) / Real.sqrt (Real.log ((n : ℝ) + 1))

/-- Definitional equality expanding `planarCounterexampleRadius`. -/
theorem planarCounterexampleRadius_def (n : ℕ) :
    planarCounterexampleRadius n = (n : ℝ) + (n : ℝ) / Real.sqrt (Real.log ((n : ℝ) + 1)) := rfl

/-- Value of `planarCounterexampleRadius` at `0`. -/
@[simp, grind =] theorem planarCounterexampleRadius_zero :
    planarCounterexampleRadius 0 = 0 := by simp [planarCounterexampleRadius]

/-- `planarCounterexampleRadius n` is nonnegative for all `n : ℕ`. -/
theorem planarCounterexampleRadius_nonneg (n : ℕ) : 0 ≤ planarCounterexampleRadius n := by
  rw [planarCounterexampleRadius_def]; positivity

/-- `planarCounterexampleRadius n` dominates `n` for all `n : ℕ`. -/
theorem natCast_le_planarCounterexampleRadius (n : ℕ) :
    (n : ℝ) ≤ planarCounterexampleRadius n := by
  rw [planarCounterexampleRadius_def]
  exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _))

/-- Angular coordinate $\theta_n = (\ln n)^{1/4} / 100$ of the planar counterexample sequence in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCounterexampleAngle (n : ℕ) : ℝ :=
  Real.log (n : ℝ) ^ (1 / 4 : ℝ) / 100

/-- Definitional equality expanding `planarCounterexampleAngle`. -/
theorem planarCounterexampleAngle_def (n : ℕ) :
    planarCounterexampleAngle n = Real.log (n : ℝ) ^ (1 / 4 : ℝ) / 100 := rfl

/-- Value of `planarCounterexampleAngle` at `0`. -/
@[simp, grind =] theorem planarCounterexampleAngle_zero :
    planarCounterexampleAngle 0 = 0 := by simp [planarCounterexampleAngle]

/-- Value of `planarCounterexampleAngle` at `1`. -/
@[simp, grind =] theorem planarCounterexampleAngle_one :
    planarCounterexampleAngle 1 = 0 := by simp [planarCounterexampleAngle]

/-- `planarCounterexampleAngle n` is nonnegative for all `n : ℕ`. -/
theorem planarCounterexampleAngle_nonneg (n : ℕ) : 0 ≤ planarCounterexampleAngle n := by
  rw [planarCounterexampleAngle_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hn)) _) (by norm_num)

/-- Planar counterexample sequence $v_n = (r_n \cos \theta_n, r_n \sin \theta_n)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCounterexampleSeq (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![planarCounterexampleRadius n * Real.cos (planarCounterexampleAngle n),
      planarCounterexampleRadius n * Real.sin (planarCounterexampleAngle n)]

/-- Definitional equality expanding `planarCounterexampleSeq`. -/
theorem planarCounterexampleSeq_def (n : ℕ) :
    planarCounterexampleSeq n =
      WithLp.toLp 2
        ![planarCounterexampleRadius n * Real.cos (planarCounterexampleAngle n),
          planarCounterexampleRadius n * Real.sin (planarCounterexampleAngle n)] := rfl

/-- Value of `planarCounterexampleSeq` at `0`. -/
@[simp] theorem planarCounterexampleSeq_zero : planarCounterexampleSeq 0 = 0 := by
  ext i; fin_cases i <;> simp [planarCounterexampleSeq]

/-- First coordinate of `planarCounterexampleSeq n`. -/
@[simp] theorem planarCounterexampleSeq_apply_zero (n : ℕ) :
    planarCounterexampleSeq n 0 =
      planarCounterexampleRadius n * Real.cos (planarCounterexampleAngle n) := rfl

/-- Second coordinate of `planarCounterexampleSeq n`. -/
@[simp] theorem planarCounterexampleSeq_apply_one (n : ℕ) :
    planarCounterexampleSeq n 1 =
      planarCounterexampleRadius n * Real.sin (planarCounterexampleAngle n) := rfl

/-- Euclidean norm of `planarCounterexampleSeq n`. -/
@[simp] theorem norm_planarCounterexampleSeq (n : ℕ) :
    ‖planarCounterexampleSeq n‖ = planarCounterexampleRadius n := by
  have hsq : ‖planarCounterexampleSeq n‖ ^ 2 = planarCounterexampleRadius n ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [planarCounterexampleSeq_apply_zero, planarCounterexampleSeq_apply_one]
    calc
      (planarCounterexampleRadius n * Real.cos (planarCounterexampleAngle n)) ^ 2 +
          (planarCounterexampleRadius n * Real.sin (planarCounterexampleAngle n)) ^ 2
        = planarCounterexampleRadius n ^ 2 *
            (Real.cos (planarCounterexampleAngle n) ^ 2 +
              Real.sin (planarCounterexampleAngle n) ^ 2) := by ring
      _ = planarCounterexampleRadius n ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (planarCounterexampleRadius_nonneg n)).mp hsq

/-- Polar law-of-cosines identity for
`‖planarCounterexampleSeq n + planarCounterexampleSeq m‖ ^ 2`. -/
theorem norm_add_planarCounterexampleSeq_sq (n m : ℕ) :
    ‖planarCounterexampleSeq n + planarCounterexampleSeq m‖ ^ 2 =
      planarCounterexampleRadius n ^ 2 + planarCounterexampleRadius m ^ 2 +
        2 * planarCounterexampleRadius n * planarCounterexampleRadius m *
          Real.cos (planarCounterexampleAngle m - planarCounterexampleAngle n) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, planarCounterexampleSeq_apply_zero, planarCounterexampleSeq_apply_one]
  rw [Real.cos_sub]
  linear_combination
    planarCounterexampleRadius n ^ 2 * Real.cos_sq_add_sin_sq (planarCounterexampleAngle n) +
    planarCounterexampleRadius m ^ 2 * Real.cos_sq_add_sin_sq (planarCounterexampleAngle m)

/-! ### 3. Radius asymptotics and quadratic estimate -/

/-- The ratio `planarCounterexampleRadius n / n` converges to `1` as `n → ∞`. -/
theorem tendsto_planarCounterexampleRadius_div :
    Filter.Tendsto (fun n : ℕ ↦ planarCounterexampleRadius n / (n : ℝ)) Filter.atTop (𝓝 1) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log ((n : ℝ) + 1))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / Real.sqrt (Real.log ((n : ℝ) + 1))) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hsqrt)
  refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  dsimp only; rw [planarCounterexampleRadius_def]; field_simp [hn_ne]

private lemma log_add_one_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Real.log ((n : ℝ) + 1) :=
  lt_of_lt_of_le (Real.log_pos one_lt_two)
    (Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n + 1)))

private lemma planarCounterexampleRadius_le_nine_fourths_mul {n : ℕ} (hn : 1 ≤ n) :
    planarCounterexampleRadius n ≤ (9 / 4 : ℝ) * (n : ℝ) := by
  have hlog : (16 / 25 : ℝ) < Real.log ((n : ℝ) + 1) :=
    (by linarith [Real.log_two_gt_d9] : (16 / 25 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n + 1)))
  have hsqrt : (4 / 5 : ℝ) < Real.sqrt (Real.log ((n : ℝ) + 1)) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hrecip : 1 / Real.sqrt (Real.log ((n : ℝ) + 1)) ≤ 5 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  rw [planarCounterexampleRadius_def]
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc
    (n : ℝ) + (n : ℝ) / Real.sqrt (Real.log ((n : ℝ) + 1))
      = (n : ℝ) * (1 + 1 / Real.sqrt (Real.log ((n : ℝ) + 1))) := by ring
    _ ≤ (n : ℝ) * (1 + 5 / 4) := by gcongr
    _ = (9 / 4 : ℝ) * (n : ℝ) := by ring

private lemma inv_sqrt_log_sub_inv_sqrt_log_two_mul {n : ℕ} (hn : 1 ≤ n) :
    1 / (17 * Real.log ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) ≤
      1 / Real.sqrt (Real.log ((n : ℝ) + 1)) - 1 / Real.sqrt (Real.log (2 * (n : ℝ) + 1)) := by
  set A : ℝ := Real.log ((n : ℝ) + 1)
  set B : ℝ := Real.log (2 * (n : ℝ) + 1)
  have hA_pos : 0 < A := log_add_one_pos hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB_pos : 0 < B := hA_pos.trans (Real.log_lt_log hn1_pos (by linarith))
  have hsA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  have hsB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hB_sub_A : (1 / 3 : ℝ) ≤ B - A := by
    dsimp only [A, B]; rw [← Real.log_div h2n1_pos.ne' hn1_pos.ne']
    have hratio : (3 / 2 : ℝ) ≤ (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ hn1_pos]; linarith
    exact (by linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] :
      (1 / 3 : ℝ) ≤ Real.log (3 / 2)).trans (Real.log_le_log (by norm_num) hratio)
  have hB_le_2A : B ≤ 2 * A :=
    (Real.log_le_log h2n1_pos (show 2 * (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 by nlinarith)).trans_eq
      (by rw [Real.log_pow]; push_cast; rfl)
  have hA_rpow : A ^ (3 / 2 : ℝ) = A * Real.sqrt A := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hA_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hdiff_id : 1 / Real.sqrt A - 1 / Real.sqrt B =
      (B - A) / (Real.sqrt A * Real.sqrt B * (Real.sqrt A + Real.sqrt B)) := by
    have hsq_diff : Real.sqrt B ^ 2 - Real.sqrt A ^ 2 = B - A := by
      rw [Real.sq_sqrt hB_pos.le, Real.sq_sqrt hA_pos.le]
    field_simp [hsA_pos.ne', hsB_pos.ne', (add_pos hsA_pos hsB_pos).ne']; nlinarith [hsq_diff]
  have hdenom_le :
      Real.sqrt A * Real.sqrt B * (Real.sqrt A + Real.sqrt B) ≤
        4 * Real.sqrt 2 * (A * Real.sqrt A) := by
    have hsA_le : Real.sqrt A ≤ Real.sqrt (2 * A) := Real.sqrt_le_sqrt (by linarith)
    have hsB_le : Real.sqrt B ≤ Real.sqrt (2 * A) := Real.sqrt_le_sqrt hB_le_2A
    calc
      Real.sqrt A * Real.sqrt B * (Real.sqrt A + Real.sqrt B)
        ≤ Real.sqrt (2 * A) * Real.sqrt (2 * A) * (Real.sqrt (2 * A) + Real.sqrt (2 * A)) := by
          gcongr
      _ = 2 * (Real.sqrt (2 * A) * Real.sqrt (2 * A)) * Real.sqrt (2 * A) := by ring
      _ = 4 * Real.sqrt 2 * (A * Real.sqrt A) := by
          rw [Real.mul_self_sqrt (by linarith), Real.sqrt_mul (by norm_num) A]; ring
  have hconst : 12 * Real.sqrt 2 ≤ (17 : ℝ) := le_of_sq_le_sq
    (by calc (12 * Real.sqrt 2) ^ 2 = 144 * Real.sqrt 2 ^ 2 := by ring
      _ ≤ (17 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  rw [hdiff_id, hA_rpow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    1 * (Real.sqrt A * Real.sqrt B * (Real.sqrt A + Real.sqrt B))
      ≤ 4 * Real.sqrt 2 * (A * Real.sqrt A) := by linarith [hdenom_le]
    _ = (12 * Real.sqrt 2) * (1 / 3) * (A * Real.sqrt A) := by ring
    _ ≤ 17 * (B - A) * (A * Real.sqrt A) := by gcongr
    _ = (B - A) * (17 * (A * Real.sqrt A)) := by ring

/-- Quadratic cone inequality for `planarCounterexampleRadius`: for all `1 ≤ n ≤ m`
with `m ≤ 2 * n`,
`r (n + m) ^ 2 ≤ r n ^ 2 + r m ^ 2 + 2 * (1 - 1 / (100 * log (n + 1) ^ (3 / 2))) * r n * r m`. -/
theorem planarCounterexampleRadius_add_sq_le {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hmn : m ≤ 2 * n) :
    planarCounterexampleRadius (n + m) ^ 2 ≤
      planarCounterexampleRadius n ^ 2 + planarCounterexampleRadius m ^ 2 +
        2 * (1 - 1 / (100 * Real.log ((n : ℝ) + 1) ^ (3 / 2 : ℝ))) *
          planarCounterexampleRadius n * planarCounterexampleRadius m := by
  have hm : 1 ≤ m := hn.trans hnm
  set A : ℝ := Real.log ((n : ℝ) + 1)
  have hA_pos : 0 < A := log_add_one_pos hn
  have hArpow_pos : 0 < A ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hA_pos _
  have hdiff : (n : ℝ) / (17 * A ^ (3 / 2 : ℝ)) ≤
      planarCounterexampleRadius n + planarCounterexampleRadius m -
        planarCounterexampleRadius (n + m) := by
    have hm_inv : 1 / Real.sqrt (Real.log ((n : ℝ) + (m : ℝ) + 1)) ≤
        1 / Real.sqrt (Real.log ((m : ℝ) + 1)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (log_add_one_pos hm))
        (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith)))
    have h2n_pos : 0 < Real.log (2 * (n : ℝ) + 1) :=
      lt_of_lt_of_le (Real.log_pos one_lt_two)
        (Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ 2 * n + 1)))
    have hn_inv : 1 / Real.sqrt (Real.log ((n : ℝ) + (m : ℝ) + 1)) ≤
        1 / Real.sqrt (Real.log (2 * (n : ℝ) + 1)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr h2n_pos)
        (Real.sqrt_le_sqrt (Real.log_le_log (by positivity)
          (by exact_mod_cast (by omega : 2 * n + 1 ≤ n + m + 1))))
    have hid : planarCounterexampleRadius n + planarCounterexampleRadius m -
        planarCounterexampleRadius (n + m) =
        (n : ℝ) * (1 / Real.sqrt A - 1 / Real.sqrt (Real.log ((n : ℝ) + (m : ℝ) + 1))) +
          (m : ℝ) * (1 / Real.sqrt (Real.log ((m : ℝ) + 1)) -
            1 / Real.sqrt (Real.log ((n : ℝ) + (m : ℝ) + 1))) := by
      simp only [planarCounterexampleRadius_def, Nat.cast_add]; dsimp only [A]; ring
    have hm_term : 0 ≤ (m : ℝ) * (1 / Real.sqrt (Real.log ((m : ℝ) + 1)) -
        1 / Real.sqrt (Real.log ((n : ℝ) + (m : ℝ) + 1))) :=
      mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hm_inv)
    calc
      (n : ℝ) / (17 * A ^ (3 / 2 : ℝ))
        = (n : ℝ) * (1 / (17 * A ^ (3 / 2 : ℝ))) := by ring
      _ ≤ (n : ℝ) * (1 / Real.sqrt A - 1 / Real.sqrt (Real.log (2 * (n : ℝ) + 1))) := by
          gcongr; exact inv_sqrt_log_sub_inv_sqrt_log_two_mul hn
      _ ≤ (n : ℝ) * (1 / Real.sqrt A - 1 / Real.sqrt (Real.log ((n : ℝ) + (m : ℝ) + 1))) := by
          gcongr
      _ ≤ planarCounterexampleRadius n + planarCounterexampleRadius m -
            planarCounterexampleRadius (n + m) := by rw [hid]; linarith
  have hsum : 4 * (n : ℝ) ≤
      planarCounterexampleRadius n + planarCounterexampleRadius m +
        planarCounterexampleRadius (n + m) := by
    have hrn := natCast_le_planarCounterexampleRadius n
    have hrm := natCast_le_planarCounterexampleRadius m
    have hrnm := natCast_le_planarCounterexampleRadius (n + m)
    have hnm_r : (n : ℝ) ≤ m := by exact_mod_cast hnm
    push_cast at hrnm; linarith
  have hprod : (4 * (n : ℝ) ^ 2) / (17 * A ^ (3 / 2 : ℝ)) ≤
      (planarCounterexampleRadius n + planarCounterexampleRadius m -
        planarCounterexampleRadius (n + m)) *
      (planarCounterexampleRadius n + planarCounterexampleRadius m +
        planarCounterexampleRadius (n + m)) := by
    rw [show (4 * (n : ℝ) ^ 2) / (17 * A ^ (3 / 2 : ℝ)) =
      ((n : ℝ) / (17 * A ^ (3 / 2 : ℝ))) * (4 * (n : ℝ)) by ring]
    exact mul_le_mul hdiff hsum (by positivity)
      ((div_nonneg (Nat.cast_nonneg (α := ℝ) n) (by positivity)).trans hdiff)
  have hrm_le : planarCounterexampleRadius m ≤ (9 / 2 : ℝ) * (n : ℝ) := by
    have hmn_r : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hmn
    linarith [planarCounterexampleRadius_le_nine_fourths_mul hm]
  have hrn_le := planarCounterexampleRadius_le_nine_fourths_mul hn
  have hrn_nn := planarCounterexampleRadius_nonneg n
  have hrm_nn := planarCounterexampleRadius_nonneg m
  have hupper : 2 * (1 / (100 * A ^ (3 / 2 : ℝ))) *
      planarCounterexampleRadius n * planarCounterexampleRadius m ≤
      (4 * (n : ℝ) ^ 2) / (17 * A ^ (3 / 2 : ℝ)) := by
    calc
      2 * (1 / (100 * A ^ (3 / 2 : ℝ))) *
          planarCounterexampleRadius n * planarCounterexampleRadius m
        ≤ 2 * (1 / (100 * A ^ (3 / 2 : ℝ))) *
            ((9 / 4 : ℝ) * (n : ℝ)) * ((9 / 2 : ℝ) * (n : ℝ)) := by gcongr
      _ = (81 / 400 : ℝ) * ((n : ℝ) ^ 2 / A ^ (3 / 2 : ℝ)) := by ring
      _ ≤ (4 / 17 : ℝ) * ((n : ℝ) ^ 2 / A ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (4 * (n : ℝ) ^ 2) / (17 * A ^ (3 / 2 : ℝ)) := by ring
  have hgoal := hupper.trans hprod
  dsimp only [A] at hgoal; linarith

/-! ### 4. Angle monotonicity and step bound -/

/-- The angle sequence `planarCounterexampleAngle` is monotone nondecreasing on `ℕ`. -/
theorem planarCounterexampleAngle_mono : Monotone planarCounterexampleAngle := by
  intro n m hnm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [planarCounterexampleAngle_zero] using planarCounterexampleAngle_nonneg m
  · have hlog := Real.log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast hnm : (n : ℝ) ≤ m)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    rw [planarCounterexampleAngle_def, planarCounterexampleAngle_def]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hlog_nn hlog (by norm_num)) (by norm_num)

private lemma rpow_one_fourth_add_one_le {x : ℝ} (hx : 0 < x) :
    (x + 1) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) + 1 / (4 * x ^ (3 / 4 : ℝ)) := by
  set a : ℝ := x ^ (1 / 4 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hx _
  set b : ℝ := 1 / (4 * a ^ 3)
  have ha3 : a ^ 3 = x ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast a 3, show a = x ^ (1 / 4 : ℝ) from rfl, ← Real.rpow_mul hx.le]; norm_num
  have ha4 : a ^ 4 = x := by
    rw [← Real.rpow_natCast a 4, show a = x ^ (1 / 4 : ℝ) from rfl, ← Real.rpow_mul hx.le]; norm_num
  have h4a3b : 4 * a ^ 3 * b = 1 := by dsimp only [b]; field_simp [ha_pos.ne']
  have hrhs_pow : x + 1 ≤ (a + b) ^ 4 := by
    have hexp : (a + b) ^ 4 =
        a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 + b ^ 4 := by ring
    have hrem : 0 ≤ 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 + b ^ 4 := by positivity
    linarith
  have hlhs_pow : ((x + 1) ^ (1 / 4 : ℝ)) ^ 4 = x + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hle : (x + 1) ^ (1 / 4 : ℝ) ≤ a + b :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity)
      (by simpa only [hlhs_pow] using hrhs_pow)
  simpa only [a, b, ha3] using hle

/-- Step bound for `planarCounterexampleAngle`: for every `1 ≤ n`,
`0 ≤ θ (2 * n) - θ n ≤ log (n + 1) ^ (-(3 / 4)) / 50`. -/
theorem planarCounterexampleAngle_two_mul_sub_le {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ planarCounterexampleAngle (2 * n) - planarCounterexampleAngle n ∧
      planarCounterexampleAngle (2 * n) - planarCounterexampleAngle n ≤
        Real.log ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) / 50 := by
  refine ⟨sub_nonneg.mpr (planarCounterexampleAngle_mono (by omega)), ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hpow_pos : 0 < Real.log 2 ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hlog2_pos _
    rw [show 2 * 1 = 2 from rfl, planarCounterexampleAngle_one, sub_zero,
      planarCounterexampleAngle_def]
    push_cast; rw [show (1 : ℝ) + 1 = 2 by norm_num]
    refine le_of_mul_le_mul_right ?_ hpow_pos
    have hlhs : (Real.log 2 ^ (1 / 4 : ℝ) / 100) * Real.log 2 ^ (3 / 4 : ℝ) = Real.log 2 / 100 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hlog2_pos]; norm_num
    have hrhs : (Real.log 2 ^ (-(3 / 4 : ℝ)) / 50) * Real.log 2 ^ (3 / 4 : ℝ) = 1 / 50 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hlog2_pos]; norm_num
    rw [hlhs, hrhs]; linarith
  · have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    set x : ℝ := Real.log (n : ℝ)
    have hx_pos : 0 < x :=
      (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two hn_ge2)
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have h2n_log : Real.log ((2 * n : ℕ) : ℝ) ≤ x + 1 := by
      push_cast; rw [Real.log_mul (by norm_num) (by positivity)]; dsimp only [x]; linarith
    have hdiff_rpow : Real.log ((2 * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) - x ^ (1 / 4 : ℝ) ≤
        1 / (4 * x ^ (3 / 4 : ℝ)) := by
      have h1 : Real.log ((2 * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (x + 1) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n)))
          h2n_log (by norm_num)
      linarith [rpow_one_fourth_add_one_le hx_pos]
    set y : ℝ := Real.log ((n : ℝ) + 1)
    have hy_pos : 0 < y := log_add_one_pos hn
    have hy_le_2x : y ≤ 2 * x :=
      (Real.log_le_log (by positivity) (show (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 by nlinarith)).trans_eq
        (by rw [Real.log_pow]; push_cast; rfl)
    have hy34_le : y ^ (3 / 4 : ℝ) ≤ 2 * x ^ (3 / 4 : ℝ) := by
      have h234 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (3 / 4 : ℝ) ≤ 1)
      calc
        y ^ (3 / 4 : ℝ) ≤ (2 * x) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow hy_pos.le hy_le_2x (by norm_num)
        _ = (2 : ℝ) ^ (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) hx_pos.le
        _ ≤ 2 * x ^ (3 / 4 : ℝ) := by gcongr
    have hx_neg34 : x ^ (-(3 / 4 : ℝ)) ≤ 2 * y ^ (-(3 / 4 : ℝ)) := by
      have hx34_pos : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
      have hy34_pos : 0 < y ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hy_pos _
      rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hy_pos.le, ← one_div, ← one_div,
        mul_one_div, div_le_div_iff₀ hx34_pos hy34_pos]
      simpa [mul_comm] using hy34_le
    have hy_neg34_nn : 0 ≤ y ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hy_pos.le _
    rw [planarCounterexampleAngle_def, planarCounterexampleAngle_def]
    calc
      Real.log ((2 * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) / 100 - Real.log (n : ℝ) ^ (1 / 4 : ℝ) / 100
        = (Real.log ((2 * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) - x ^ (1 / 4 : ℝ)) / 100 := by
          dsimp only [x]; ring
      _ ≤ (1 / (4 * x ^ (3 / 4 : ℝ))) / 100 := by gcongr
      _ = x ^ (-(3 / 4 : ℝ)) / 400 := by rw [Real.rpow_neg hx_pos.le, ← one_div]; ring
      _ ≤ (2 * y ^ (-(3 / 4 : ℝ))) / 400 := by gcongr
      _ ≤ y ^ (-(3 / 4 : ℝ)) / 50 := by linarith

private lemma tendsto_planarCounterexampleAngle_atTop :
    Filter.Tendsto planarCounterexampleAngle Filter.atTop Filter.atTop := by
  have hrpow : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact (hrpow.atTop_div_const (by norm_num : (0 : ℝ) < 100)).congr (fun _ ↦ rfl)

/-! ### 5. Cone subadditivity, divergence, and main counterexample -/

/-- Cone-restricted norm subadditivity of `planarCounterexampleSeq`: for all
`1 ≤ n, m` with `(n : ℝ) / 2 ≤ m ≤ 2 * n`,
`‖planarCounterexampleSeq (n + m)‖ ≤ ‖planarCounterexampleSeq n + planarCounterexampleSeq m‖`. -/
theorem norm_planarCounterexampleSeq_add_le (n m : ℕ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : (n : ℝ) / 2 ≤ (m : ℝ)) (hmn : (m : ℝ) ≤ 2 * (n : ℝ)) :
    ‖planarCounterexampleSeq (n + m)‖ ≤
      ‖planarCounterexampleSeq n + planarCounterexampleSeq m‖ := by
  refine norm_add_cone_of_le_two_mul ?_ n m hn hm hnm hmn
  clear n m hn hm hnm hmn
  intro n m hn hnm hmn
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  set A : ℝ := Real.log ((n : ℝ) + 1)
  have hA_pos : 0 < A := log_add_one_pos hn
  have hA32_pos : 0 < A ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hA_pos _
  have hArpow_nn : 0 ≤ A ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hA_pos.le _
  have hθ_nn : 0 ≤ planarCounterexampleAngle m - planarCounterexampleAngle n :=
    sub_nonneg.mpr (planarCounterexampleAngle_mono hnm)
  have hθ_le : planarCounterexampleAngle m - planarCounterexampleAngle n ≤
      A ^ (-(3 / 4 : ℝ)) / 50 :=
    (sub_le_sub_right (planarCounterexampleAngle_mono hmn) _).trans
      (planarCounterexampleAngle_two_mul_sub_le hn).2
  have hθ_sq : (planarCounterexampleAngle m - planarCounterexampleAngle n) ^ 2 ≤
      (A ^ (-(3 / 4 : ℝ)) / 50) ^ 2 := sq_le_sq' (by linarith) hθ_le
  have hArpow_sq : (A ^ (-(3 / 4 : ℝ))) ^ 2 = 1 / A ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le,
      show (-(3 / 4 : ℝ)) * (2 : ℕ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hA_pos.le, one_div]
  have hcos_lb : 1 - 1 / (100 * A ^ (3 / 2 : ℝ)) ≤
      Real.cos (planarCounterexampleAngle m - planarCounterexampleAngle n) := by
    have h1 : (planarCounterexampleAngle m - planarCounterexampleAngle n) ^ 2 / 2 ≤
        1 / (5000 * A ^ (3 / 2 : ℝ)) := by
      calc
        (planarCounterexampleAngle m - planarCounterexampleAngle n) ^ 2 / 2
          ≤ (A ^ (-(3 / 4 : ℝ)) / 50) ^ 2 / 2 := by gcongr
        _ = 1 / (5000 * A ^ (3 / 2 : ℝ)) := by rw [div_pow, hArpow_sq]; ring
    have h2 : 1 / (5000 * A ^ (3 / 2 : ℝ)) ≤ 1 / (100 * A ^ (3 / 2 : ℝ)) := by gcongr; norm_num
    linarith [Real.one_sub_sq_div_two_le_cos
      (x := planarCounterexampleAngle m - planarCounterexampleAngle n)]
  rw [norm_planarCounterexampleSeq, norm_add_planarCounterexampleSeq_sq]
  have hrn_nn := planarCounterexampleRadius_nonneg n
  have hrm_nn := planarCounterexampleRadius_nonneg m
  have hmul_le :
      2 * (1 - 1 / (100 * A ^ (3 / 2 : ℝ))) *
        planarCounterexampleRadius n * planarCounterexampleRadius m ≤
        2 * planarCounterexampleRadius n * planarCounterexampleRadius m *
          Real.cos (planarCounterexampleAngle m - planarCounterexampleAngle n) := by
    rw [show 2 * (1 - 1 / (100 * A ^ (3 / 2 : ℝ))) *
        planarCounterexampleRadius n * planarCounterexampleRadius m =
        (2 * planarCounterexampleRadius n * planarCounterexampleRadius m) *
          (1 - 1 / (100 * A ^ (3 / 2 : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left hcos_lb (by positivity)
  exact (planarCounterexampleRadius_add_sq_le hn hnm hmn).trans (by linarith)

/-- The normalized norms `‖(n : ℝ)⁻¹ • planarCounterexampleSeq n‖` converge to `1`. -/
theorem tendsto_norm_inv_smul_planarCounterexampleSeq :
    Filter.Tendsto (fun n : ℕ ↦ ‖(n : ℝ)⁻¹ • planarCounterexampleSeq n‖) Filter.atTop (𝓝 1) := by
  refine tendsto_planarCounterexampleRadius_div.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
    norm_planarCounterexampleSeq, inv_mul_eq_div]

private lemma exists_mem_Ico_of_tendsto_atTop_of_step_lt
    {f : ℕ → ℝ} (hf_mono : Monotone f) (hf_top : Tendsto f atTop atTop)
    {δ : ℝ} (hstep : ∀ n : ℕ, 1 ≤ n → f (n + 1) - f n < δ)
    (M : ℕ) (hM : 1 ≤ M) {T : ℝ} (hT : f M < T) :
    ∃ n : ℕ, M ≤ n ∧ T ≤ f n ∧ f n < T + δ := by
  classical
  have hex : ∃ k : ℕ, T ≤ f k :=
    let ⟨K, hK⟩ := eventually_atTop.mp (hf_top.eventually_ge_atTop T); ⟨K, hK K le_rfl⟩
  set n : ℕ := Nat.find hex
  have hfn_ge : T ≤ f n := Nat.find_spec hex
  have hMn : M < n := by by_contra! hnM; linarith [(hf_mono hnM).trans_lt hT]
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hfm_lt : f m < T := by by_contra! hle; exact Nat.find_min hex (by omega : m < n) hle
  have hdiff : f n - f m < δ := by rw [hm_eq]; exact hstep m (by omega)
  exact ⟨n, by omega, hfn_ge, by linarith⟩

/-- The normalized sequence `(n : ℝ)⁻¹ • planarCounterexampleSeq n` has no limit in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_exists_tendsto_inv_smul_planarCounterexampleSeq :
    ¬ ∃ l : EuclideanSpace ℝ (Fin 2),
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • planarCounterexampleSeq n) Filter.atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hl0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ • planarCounterexampleSeq n) 0) atTop (𝓝 (l 0)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto).comp hl
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (tendsto_planarCounterexampleRadius_div.eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hl0.eventually (Metric.ball_mem_nhds (l 0) (by norm_num : (0 : ℝ) < 1 / 4)))
  set M : ℕ := max (max N₁ N₂) 1
  have hstep : ∀ n : ℕ, 1 ≤ n →
      planarCounterexampleAngle (n + 1) - planarCounterexampleAngle n < Real.pi / 3 := by
    intro n hn
    have hmono1 := planarCounterexampleAngle_mono (show n + 1 ≤ 2 * n by omega)
    have hle := (planarCounterexampleAngle_two_mul_sub_le hn).2
    have hlog2 : (1 / 2 : ℝ) < Real.log ((n : ℝ) + 1) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
        (Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n + 1)))
    have hrpow_lt : Real.log ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) < (1 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num), ← one_div, ← one_div]
      exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_lt_rpow (by norm_num) hlog2 (by norm_num))
    have hhalf_lt : (1 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (3 / 4 : ℝ) ≤ 1)
    linarith [Real.two_le_pi]
  obtain ⟨k, hk⟩ := exists_nat_gt (planarCounterexampleAngle M / (2 * Real.pi))
  have hT1 : planarCounterexampleAngle M < (k : ℝ) * (2 * Real.pi) :=
    (div_lt_iff₀ (by positivity)).mp hk
  have hT2 : planarCounterexampleAngle M < (k : ℝ) * (2 * Real.pi) + Real.pi := by
    linarith [Real.pi_pos]
  obtain ⟨n₁, hn₁_ge, hn₁_lo, hn₁_hi⟩ :=
    exists_mem_Ico_of_tendsto_atTop_of_step_lt planarCounterexampleAngle_mono
      tendsto_planarCounterexampleAngle_atTop hstep M (le_max_right _ _) hT1
  obtain ⟨n₂, hn₂_ge, hn₂_lo, hn₂_hi⟩ :=
    exists_mem_Ico_of_tendsto_atTop_of_step_lt planarCounterexampleAngle_mono
      tendsto_planarCounterexampleAngle_atTop hstep M (le_max_right _ _) hT2
  have hcos1 : (1 / 2 : ℝ) < Real.cos (planarCounterexampleAngle n₁) := by
    rw [← Real.cos_sub_nat_mul_two_pi (planarCounterexampleAngle n₁) k, ← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have hcos2 : Real.cos (planarCounterexampleAngle n₂) < -(1 / 2 : ℝ) := by
    have hper : Real.cos (planarCounterexampleAngle n₂) =
        -Real.cos (planarCounterexampleAngle n₂ - (k : ℝ) * (2 * Real.pi) - Real.pi) := by
      have heq : planarCounterexampleAngle n₂ =
          ((planarCounterexampleAngle n₂ - (k : ℝ) * (2 * Real.pi) - Real.pi) + Real.pi) +
            (k : ℝ) * (2 * Real.pi) := by ring
      conv_lhs => rw [heq]
      rw [Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
    rw [hper]
    have hlt : (1 / 2 : ℝ) <
        Real.cos (planarCounterexampleAngle n₂ - (k : ℝ) * (2 * Real.pi) - Real.pi) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith)
    linarith
  have hcoord1 : (1 / 4 : ℝ) < ((n₁ : ℝ)⁻¹ • planarCounterexampleSeq n₁) 0 := by
    have hr1 := hN₁ n₁ ((le_max_left _ _).trans ((le_max_left _ _).trans hn₁_ge))
    simp only [PiLp.smul_apply, smul_eq_mul, planarCounterexampleSeq_apply_zero]
    rw [← mul_assoc, inv_mul_eq_div]; nlinarith
  have hcoord2 : ((n₂ : ℝ)⁻¹ • planarCounterexampleSeq n₂) 0 < -(1 / 4 : ℝ) := by
    have hr2 := hN₁ n₂ ((le_max_left _ _).trans ((le_max_left _ _).trans hn₂_ge))
    simp only [PiLp.smul_apply, smul_eq_mul, planarCounterexampleSeq_apply_zero]
    rw [← mul_assoc, inv_mul_eq_div]; nlinarith
  have hball1 := hN₂ n₁ ((le_max_right _ _).trans ((le_max_left _ _).trans hn₁_ge))
  have hball2 := hN₂ n₂ ((le_max_right _ _).trans ((le_max_left _ _).trans hn₂_ge))
  rw [Real.dist_eq] at hball1 hball2
  linarith [abs_lt.mp hball1, abs_lt.mp hball2]

/-- Summary specification of `planarCounterexampleSeq`: it is cone-subadditive on
`n / 2 ≤ m ≤ 2 * n` (`1 ≤ n, m`), its normalized norms converge to `1`, and `(n : ℝ)⁻¹ • v n`
diverges in `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarCounterexampleSeq_spec :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) →
      ‖planarCounterexampleSeq (n + m)‖ ≤
        ‖planarCounterexampleSeq n + planarCounterexampleSeq m‖) ∧
    Filter.Tendsto (fun n : ℕ ↦ ‖(n : ℝ)⁻¹ • planarCounterexampleSeq n‖)
      Filter.atTop (𝓝 1) ∧
    ¬ ∃ l : EuclideanSpace ℝ (Fin 2),
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • planarCounterexampleSeq n)
        Filter.atTop (𝓝 l) :=
  ⟨norm_planarCounterexampleSeq_add_le,
    tendsto_norm_inv_smul_planarCounterexampleSeq,
    not_exists_tendsto_inv_smul_planarCounterexampleSeq⟩

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` showing that the cone-restricted de Bruijn–Erdős
subadditive lemma fails in 2-dimensional Hilbert spaces. -/
theorem exists_euclidean_fin_two_deBruijnErdos_counterexample :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) →
        ‖v (n + m)‖ ≤ ‖v n + v m‖) ∧
      Filter.Tendsto (fun n : ℕ ↦ ‖(n : ℝ)⁻¹ • v n‖) Filter.atTop (𝓝 1) ∧
      ¬ ∃ l : EuclideanSpace ℝ (Fin 2),
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 l) :=
  ⟨planarCounterexampleSeq, planarCounterexampleSeq_spec⟩

end Papers.arxiv_2411_17380
