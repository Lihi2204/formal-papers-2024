module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bernert, Tim Browning, Jared
   Duker Lichtman, Joni Teräväinen, "Bounds on the exceptional set in the $abc$ conjecture",
   arXiv:2410.12234, https://arxiv.org/abs/2410.12234. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12234.FourierBound
public import Papers.arxiv_2410_12234.GeometryBound
public import Papers.arxiv_2410_12234.LinearProgram

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Bounds on the Exceptional Set in the $abc$ Conjecture

This module formalizes Section 5 (`\section{The simplest non-trivial bound}`) and Section 6
(`\section{A stronger result for $\lambda<1$}`) of Bernert, Browning, Lichtman, and Teräväinen
(`arXiv:2410.12234`), proving the headline power-saving bounds on $N_\lambda(X)$:

- **Theorem 1.2**:
  - `Papers.arxiv_2410_12234.abcCount_main_general`: for every $\lambda \in (0, 2]$ and
    $\varepsilon > 0$,
    $N_\lambda(X) \ll_{\lambda, \varepsilon} X^{(23\lambda + 3)/40 + \varepsilon}$
    (uniformly in $X \ge 1$).
  - `Papers.arxiv_2410_12234.abcCount_main_general_sub_one`: in particular, for every
    $\lambda \in (0, 1)$, $N_\lambda(X) \ll_\lambda X^{13/20}$ (`0.65`).
- **Theorem 1.3**:
  - `Papers.arxiv_2410_12234.abcCount_main_optimal`: for every $\lambda \in (0, 1)$ and
    $\varepsilon > 0$, $N_\lambda(X) \ll_{\lambda, \varepsilon} X^{3/5 + \varepsilon}$ (`0.6 + ε`),
    established by feeding the divisor bound (`monomialCount_le_min_prod`), thirteen subsets of the
    geometry-of-numbers bound (`monomialCount_geometry_bound`), and twenty-seven index triples of
    the Fourier-analytic bound (`monomialCount_fourier_bound`) into the linear program certificate
    (`linear_program_bound`).
-/

@[expose] public section

namespace Papers.arxiv_2410_12234

/-! ### Section 5: Proof of Theorem 1.2 -/

private lemma prod_pow_five_le_four_three_two_one {d : ℕ} (hd6 : 6 ≤ d)
    {P : Fin d → ℝ} (hP1 : ∀ i, 1 ≤ P i) :
    (∏ i : Fin d, P i) ^ (5 : ℕ) ≤
      (P ⟨0, by omega⟩ ^ (4 : ℕ) * P ⟨1, by omega⟩ ^ (3 : ℕ) *
        P ⟨2, by omega⟩ ^ (2 : ℕ) * P ⟨3, by omega⟩) *
        ∏ i : Fin d, P i ^ (i.1 + 1) := by
  classical
  let f : Fin d → ℝ := fun i ↦
    if i.1 = 0 then P i ^ (4 : ℕ)
    else if i.1 = 1 then P i ^ (3 : ℕ)
    else if i.1 = 2 then P i ^ (2 : ℕ)
    else if i.1 = 3 then P i
    else 1
  have hf_coord : ∀ i : Fin d, P i ^ (5 : ℕ) ≤ f i * P i ^ (i.1 + 1) := by
    intro i
    have hi1 : 1 ≤ P i := hP1 i
    dsimp [f]
    split_ifs with h0 h1 h2 h3
    · rw [h0]; exact (by ring : P i ^ 5 = P i ^ 4 * P i ^ 1).le
    · rw [h1]; exact (by ring : P i ^ 5 = P i ^ 3 * P i ^ 2).le
    · rw [h2]; exact (by ring : P i ^ 5 = P i ^ 2 * P i ^ 3).le
    · rw [h3]; exact (by ring : P i ^ 5 = P i * P i ^ 4).le
    · rw [one_mul]
      exact pow_le_pow_right₀ hi1 (by omega)
  let S₄ : Finset (Fin d) :=
    {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
  have hf_out : ∀ i : Fin d, i ∉ S₄ → f i = 1 := by
    intro i hi
    have hne0 : i.1 ≠ 0 := fun h ↦ hi (by
      have : i = ⟨0, by omega⟩ := Fin.ext h
      simp [this, S₄])
    have hne1 : i.1 ≠ 1 := fun h ↦ hi (by
      have : i = ⟨1, by omega⟩ := Fin.ext h
      simp [this, S₄])
    have hne2 : i.1 ≠ 2 := fun h ↦ hi (by
      have : i = ⟨2, by omega⟩ := Fin.ext h
      simp [this, S₄])
    have hne3 : i.1 ≠ 3 := fun h ↦ hi (by
      have : i = ⟨3, by omega⟩ := Fin.ext h
      simp [this, S₄])
    dsimp [f]
    simp [hne0, hne1, hne2, hne3]
  have hprod_f : ∏ i : Fin d, f i =
      P ⟨0, by omega⟩ ^ (4 : ℕ) * P ⟨1, by omega⟩ ^ (3 : ℕ) *
        P ⟨2, by omega⟩ ^ (2 : ℕ) * P ⟨3, by omega⟩ := by
    rw [← Finset.prod_subset (Finset.subset_univ S₄) (fun i _ hi ↦ hf_out i hi)]
    have h0123 : (⟨0, by omega⟩ : Fin d) ∉
        ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin d)) := by
      simp [Fin.ext_iff]
    have h123 : (⟨1, by omega⟩ : Fin d) ∉
        ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin d)) := by
      simp [Fin.ext_iff]
    have h23 : (⟨2, by omega⟩ : Fin d) ∉ ({⟨3, by omega⟩} : Finset (Fin d)) := by
      simp [Fin.ext_iff]
    dsimp [S₄]
    rw [Finset.prod_insert h0123, Finset.prod_insert h123, Finset.prod_insert h23,
      Finset.prod_singleton]
    dsimp [f]
    ring
  calc (∏ i : Fin d, P i) ^ (5 : ℕ)
      = ∏ i : Fin d, P i ^ (5 : ℕ) := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ i : Fin d, (f i * P i ^ (i.1 + 1)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (zero_le_one.trans (hP1 i)) _)
          (fun i _ ↦ hf_coord i)
    _ = (∏ i : Fin d, f i) * ∏ i : Fin d, P i ^ (i.1 + 1) := Finset.prod_mul_distrib
    _ = (P ⟨0, by omega⟩ ^ (4 : ℕ) * P ⟨1, by omega⟩ ^ (3 : ℕ) *
          P ⟨2, by omega⟩ ^ (2 : ℕ) * P ⟨3, by omega⟩) *
          ∏ i : Fin d, P i ^ (i.1 + 1) := by rw [hprod_f]

private lemma fourier_bound_diagonal_pow_six {ε₀ : ℝ} {C_four : ℝ}
    (d : ℕ) {lam X : ℝ} {a₀ b₀ c₀ : ℕ} {A B C : Fin d → ℕ}
    (hX_pos : 0 < X)
    (hadm : IsAdmissibleReductionParams d lam ε₀ X a₀ b₀ c₀ A B C)
    (m : ℕ) (hm2 : 2 ≤ m) (hmd : m ≤ d)
    (hfourier : (monomialCount d a₀ b₀ c₀ A B C : ℝ) ≤
      C_four * (X ^ (2 * lam / 3 + 3 * ε₀) /
        (((∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ m ∣ (i.1 + 1)), (A i : ℝ)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ m ∣ (i.1 + 1)), (B i : ℝ)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ m ∣ (i.1 + 1)), (C i : ℝ))) ^
            ((1 : ℝ) / 6)))) :
    let idx : Fin d := ⟨m - 1, by omega⟩
    (monomialCount d a₀ b₀ c₀ A B C : ℝ) ^ (6 : ℕ) *
      ((A idx : ℝ) * B idx * C idx) ≤
      C_four ^ (6 : ℕ) * X ^ (4 * lam + 18 * ε₀) := by
  classical
  intro idx
  let Sm : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ m ∣ (i.1 + 1))
  have hmem : idx ∈ Sm := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨1, by dsimp [idx]; omega⟩⟩
  have hsub_ge : ∀ V : Fin d → ℕ, (∀ i, 1 ≤ V i) →
      (V idx : ℝ) ≤ ∏ i ∈ Sm, (V i : ℝ) := fun V hV1 ↦ by
    have hsingle : ({idx} : Finset (Fin d)) ⊆ Sm := Finset.singleton_subset_iff.mpr hmem
    have hnat : V idx ≤ ∏ i ∈ Sm, V i := by
      simpa using Finset.prod_le_prod_of_subset_of_one_le hsingle (fun i _ _ ↦ hV1 i)
    exact_mod_cast hnat
  set Qm : ℝ := (∏ i ∈ Sm, (A i : ℝ)) * (∏ i ∈ Sm, (B i : ℝ)) * (∏ i ∈ Sm, (C i : ℝ))
  have hA1 : (1 : ℝ) ≤ A idx := by exact_mod_cast (hadm.A_bounds idx).1
  have hB1 : (1 : ℝ) ≤ B idx := by exact_mod_cast (hadm.B_bounds idx).1
  have hC1 : (1 : ℝ) ≤ C idx := by exact_mod_cast (hadm.C_bounds idx).1
  have hP_le_Q : (A idx : ℝ) * B idx * C idx ≤ Qm :=
    mul_le_mul
      (mul_le_mul (hsub_ge A fun i ↦ (hadm.A_bounds i).1)
        (hsub_ge B fun i ↦ (hadm.B_bounds i).1) (by positivity)
        (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _))
      (hsub_ge C fun i ↦ (hadm.C_bounds i).1) (by positivity)
      (mul_nonneg (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _))
  have hQ_pos : 0 < Qm := lt_of_lt_of_le (by positivity) hP_le_Q
  have hpow6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfourier 6
  have hrhs6 : (C_four * (X ^ (2 * lam / 3 + 3 * ε₀) / (Qm ^ ((1 : ℝ) / 6)))) ^ (6 : ℕ) =
      C_four ^ (6 : ℕ) * X ^ (4 * lam + 18 * ε₀) / Qm := by
    have hQ6 : (Qm ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = Qm := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; norm_num
    have hX6 : (X ^ (2 * lam / 3 + 3 * ε₀)) ^ (6 : ℕ) = X ^ (4 * lam + 18 * ε₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      congr 1; ring
    rw [mul_pow, div_pow, hQ6, hX6, mul_div_assoc]
  rw [hrhs6] at hpow6
  have hmul_Q : (monomialCount d a₀ b₀ c₀ A B C : ℝ) ^ (6 : ℕ) * Qm ≤
      C_four ^ (6 : ℕ) * X ^ (4 * lam + 18 * ε₀) :=
    (le_div_iff₀ hQ_pos).mp hpow6
  exact (mul_le_mul_of_nonneg_left hP_le_Q (pow_nonneg (Nat.cast_nonneg _) _)).trans hmul_Q

/-- **Theorem 1.2 (general exponent)**: For every $\lambda \in (0, 2]$
and every $\varepsilon > 0$, there exists $C > 0$ such that
$$N_\lambda(X) \le C X^{(23\lambda + 3)/40 + \varepsilon}$$
for all $X \ge 1$. -/
theorem abcCount_main_general {lam ε : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ X : ℝ, 1 ≤ X →
      (abcCount lam X : ℝ) ≤ C * X ^ ((23 * lam + 3) / 40 + ε) := by
  classical
  let ε₀ : ℝ := ε / 20
  have hε₀ : 0 < ε₀ := by positivity
  set d := anatomicDegree (ε₀ / 4)
  have hd6 : 6 ≤ d := six_le_anatomicDegree (ε₀ / 4)
  obtain ⟨Y₀, hY₀_ge2, C_red, hC_red_pos, hred⟩ := exists_abcStarCount_le_monomialCount hε₀
  obtain ⟨C_geom, hC_geom_pos, hgeom⟩ := monomialCount_geometry_bound hε₀
  obtain ⟨C_four, hC_four_pos, hfour⟩ := monomialCount_fourier_bound hε₀
  let c_low : ℝ := (2 : ℝ) ^ (-(3 * (d : ℝ) + 1 + lam))
  have hc_low_pos : 0 < c_low := by positivity
  let K_main : ℝ :=
    ((2 * C_geom) ^ (4 : ℕ) * C_four ^ (36 : ℕ) / c_low ^ (5 : ℕ)) ^ ((1 : ℝ) / 40)
  have hK_main_pos : 0 < K_main := by positivity
  let C_mon : ℝ := max (2 * C_geom) K_main
  have hC_mon_pos : 0 < C_mon := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_star : ℝ := max (Y₀ ^ (3 : ℕ)) (C_red * C_mon)
  have hC_star_pos : 0 < C_star := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hstar_bd : ∀ (μ Y : ℝ), 0 ≤ μ → μ ≤ lam → 2 ≤ Y →
      (abcStarCount μ Y : ℝ) ≤ C_star * Y ^ ((23 / 40 : ℝ) * μ + (3 / 40 + 7 * ε₀)) := by
    intro μ Y hμ0 hμ_lam hY2
    have hY1 : 1 ≤ Y := by linarith
    have hY_pos : 0 < Y := by positivity
    have hμ2 : μ ≤ 2 := hμ_lam.trans hlam2
    have hexp_star_nn : 0 ≤ (23 / 40 : ℝ) * μ + (3 / 40 + 7 * ε₀) := by positivity
    by_cases hYY₀ : Y < Y₀
    · calc (abcStarCount μ Y : ℝ)
          ≤ Y₀ ^ (3 : ℕ) := (abcStarCount_le_cube hY1).trans
            (pow_le_pow_left₀ (by positivity) hYY₀.le 3)
        _ ≤ C_star * 1 := by linarith [le_max_left (Y₀ ^ (3 : ℕ)) (C_red * C_mon)]
        _ ≤ C_star * Y ^ ((23 / 40 : ℝ) * μ + (3 / 40 + 7 * ε₀)) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hY1 hexp_star_nn) hC_star_pos.le
    · push Not at hYY₀
      rcases hred μ Y hμ0 hYY₀ with hzero | ⟨a₀, b₀, c₀, A, B, C, hadm, hle_mon⟩
      · rw [hzero, Nat.cast_zero]; positivity
      · -- Bound `monomialCount d a₀ b₀ c₀ A B C`:
        let idx0 : Fin d := ⟨0, by omega⟩
        let P : Fin d → ℝ := fun i ↦ (A i : ℝ) * B i * C i
        have hP_ge1 : ∀ i, 1 ≤ P i := fun i ↦ by
          have hA : (1 : ℝ) ≤ A i := by exact_mod_cast (hadm.A_bounds i).1
          have hB : (1 : ℝ) ≤ B i := by exact_mod_cast (hadm.B_bounds i).1
          have hC : (1 : ℝ) ≤ C i := by exact_mod_cast (hadm.C_bounds i).1
          dsimp [P]
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hB) hC
        have hP0_pos : 0 < P idx0 := lt_of_lt_of_le zero_lt_one (hP_ge1 idx0)
        have hg0 := hgeom μ Y a₀ b₀ c₀ A B C {idx0} {idx0} {idx0} hμ0 hY1 hadm
        simp only [Finset.prod_singleton, idx0, pow_zero, mul_one] at hg0
        set Bd : ℝ := (monomialCount d a₀ b₀ c₀ A B C : ℝ)
        have hBd_nn : 0 ≤ Bd := Nat.cast_nonneg _
        have hBd_bound : Bd ≤ C_mon * Y ^ ((23 / 40 : ℝ) * μ + 3 / 40 + 6 * ε₀) := by
          by_cases hdom : Y ^ (μ + 4 * ε₀) / P idx0 ≤ Y ^ (μ - 1 + 6 * ε₀)
          · have hBd_2 : Bd ≤ 2 * C_geom * Y ^ (μ - 1 + 6 * ε₀) := by
              have : Y ^ (μ + 4 * ε₀) / P idx0 + Y ^ (μ - 1 + 6 * ε₀) ≤
                  2 * Y ^ (μ - 1 + 6 * ε₀) := by linarith
              exact hg0.trans ((mul_le_mul_of_nonneg_left this hC_geom_pos.le).trans_eq (by ring))
            have hexp_le : μ - 1 + 6 * ε₀ ≤ (23 / 40 : ℝ) * μ + 3 / 40 + 6 * ε₀ := by linarith
            calc Bd ≤ 2 * C_geom * Y ^ (μ - 1 + 6 * ε₀) := hBd_2
              _ ≤ C_mon * Y ^ ((23 / 40 : ℝ) * μ + 3 / 40 + 6 * ε₀) :=
                  mul_le_mul (le_max_left _ _)
                    (Real.rpow_le_rpow_of_exponent_le hY1 hexp_le) (by positivity) hC_mon_pos.le
          · push Not at hdom
            have hBd_P0 : Bd * P idx0 ≤ 2 * C_geom * Y ^ (μ + 4 * ε₀) := by
              have h1 : Bd ≤ (2 * C_geom * Y ^ (μ + 4 * ε₀)) / P idx0 := by
                have : Y ^ (μ + 4 * ε₀) / P idx0 + Y ^ (μ - 1 + 6 * ε₀) ≤
                    2 * (Y ^ (μ + 4 * ε₀) / P idx0) := by linarith
                exact (hg0.trans (mul_le_mul_of_nonneg_left this hC_geom_pos.le)).trans_eq (by ring)
              exact (le_div_iff₀ hP0_pos).mp h1
            have hBd4_P0 : Bd ^ (4 : ℕ) * P idx0 ^ (4 : ℕ) ≤
                (2 * C_geom) ^ (4 : ℕ) * Y ^ (4 * μ + 16 * ε₀) := by
              have hp := pow_le_pow_left₀ (mul_nonneg hBd_nn hP0_pos.le) hBd_P0 4
              have hrhs4 : (2 * C_geom * Y ^ (μ + 4 * ε₀)) ^ (4 : ℕ) =
                  (2 * C_geom) ^ (4 : ℕ) * Y ^ (4 * μ + 16 * ε₀) := by
                rw [mul_pow, ← Real.rpow_natCast (Y ^ _), ← Real.rpow_mul hY_pos.le]
                congr 1; congr 1; ring
              simpa [mul_pow, hrhs4] using hp
            have hf2 := fourier_bound_diagonal_pow_six d hY_pos hadm 2
              (by omega) (by omega) (hfour μ Y a₀ b₀ c₀ A B C 2 2 2 hμ0 hY1 hadm
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            have hf3 := fourier_bound_diagonal_pow_six d hY_pos hadm 3
              (by omega) (by omega) (hfour μ Y a₀ b₀ c₀ A B C 3 3 3 hμ0 hY1 hadm
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            have hf4 := fourier_bound_diagonal_pow_six d hY_pos hadm 4
              (by omega) (by omega) (hfour μ Y a₀ b₀ c₀ A B C 4 4 4 hμ0 hY1 hadm
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            let idx1 : Fin d := ⟨1, by omega⟩
            let idx2 : Fin d := ⟨2, by omega⟩
            let idx3 : Fin d := ⟨3, by omega⟩
            have hf2_3 : Bd ^ (18 : ℕ) * P idx1 ^ (3 : ℕ) ≤
                C_four ^ (18 : ℕ) * Y ^ (12 * μ + 54 * ε₀) := by
              have hp := pow_le_pow_left₀ (by positivity) hf2 3
              have hlhs3 : (Bd ^ (6 : ℕ) * P idx1) ^ (3 : ℕ) =
                  Bd ^ (18 : ℕ) * P idx1 ^ (3 : ℕ) := by ring
              have hrhs3 : (C_four ^ (6 : ℕ) * Y ^ (4 * μ + 18 * ε₀)) ^ (3 : ℕ) =
                  C_four ^ (18 : ℕ) * Y ^ (12 * μ + 54 * ε₀) := by
                rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (Y ^ _), ← Real.rpow_mul hY_pos.le]
                congr 2; ring
              exact (hlhs3.symm.trans_le hp).trans_eq hrhs3
            have hf3_2 : Bd ^ (12 : ℕ) * P idx2 ^ (2 : ℕ) ≤
                C_four ^ (12 : ℕ) * Y ^ (8 * μ + 36 * ε₀) := by
              have hp := pow_le_pow_left₀ (by positivity) hf3 2
              have hlhs2 : (Bd ^ (6 : ℕ) * P idx2) ^ (2 : ℕ) =
                  Bd ^ (12 : ℕ) * P idx2 ^ (2 : ℕ) := by ring
              have hrhs2 : (C_four ^ (6 : ℕ) * Y ^ (4 * μ + 18 * ε₀)) ^ (2 : ℕ) =
                  C_four ^ (12 : ℕ) * Y ^ (8 * μ + 36 * ε₀) := by
                rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (Y ^ _), ← Real.rpow_mul hY_pos.le]
                congr 2; ring
              exact (hlhs2.symm.trans_le hp).trans_eq hrhs2
            -- Multiply the four inequalities (`4 + 18 + 12 + 6 = 40`):
            have h40_prod : Bd ^ (40 : ℕ) *
                (P idx0 ^ (4 : ℕ) * P idx1 ^ (3 : ℕ) * P idx2 ^ (2 : ℕ) * P idx3) ≤
                (2 * C_geom) ^ (4 : ℕ) * C_four ^ (36 : ℕ) * Y ^ (28 * μ + 124 * ε₀) := by
              have hm12 := mul_le_mul hBd4_P0 hf2_3 (by positivity) (by positivity)
              have hm123 := mul_le_mul hm12 hf3_2 (by positivity) (by positivity)
              have hm1234 := mul_le_mul hm123 hf4 (by positivity) (by positivity)
              have hlhs : (Bd ^ 4 * P idx0 ^ 4) * (Bd ^ 18 * P idx1 ^ 3) *
                  (Bd ^ 12 * P idx2 ^ 2) * (Bd ^ 6 * P idx3) =
                  Bd ^ 40 * (P idx0 ^ 4 * P idx1 ^ 3 * P idx2 ^ 2 * P idx3) := by ring
              have hrhs : ((2 * C_geom) ^ 4 * Y ^ (4 * μ + 16 * ε₀)) *
                  (C_four ^ 18 * Y ^ (12 * μ + 54 * ε₀)) *
                  (C_four ^ 12 * Y ^ (8 * μ + 36 * ε₀)) *
                  (C_four ^ 6 * Y ^ (4 * μ + 18 * ε₀)) =
                  (2 * C_geom) ^ 4 * C_four ^ 36 * Y ^ (28 * μ + 124 * ε₀) := by
                have hy : Y ^ (4 * μ + 16 * ε₀) * Y ^ (12 * μ + 54 * ε₀) *
                    Y ^ (8 * μ + 36 * ε₀) * Y ^ (4 * μ + 18 * ε₀) =
                    Y ^ (28 * μ + 124 * ε₀) := by
                  rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
                  congr 1; ring
                calc ((2 * C_geom) ^ 4 * Y ^ (4 * μ + 16 * ε₀)) *
                      (C_four ^ 18 * Y ^ (12 * μ + 54 * ε₀)) *
                      (C_four ^ 12 * Y ^ (8 * μ + 36 * ε₀)) *
                      (C_four ^ 6 * Y ^ (4 * μ + 18 * ε₀))
                    = (2 * C_geom) ^ 4 * C_four ^ 36 *
                        (Y ^ (4 * μ + 16 * ε₀) * Y ^ (12 * μ + 54 * ε₀) *
                          Y ^ (8 * μ + 36 * ε₀) * Y ^ (4 * μ + 18 * ε₀)) := by ring
                  _ = (2 * C_geom) ^ 4 * C_four ^ 36 * Y ^ (28 * μ + 124 * ε₀) := by rw [hy]
              rwa [hlhs, hrhs] at hm1234
            -- Lower bound `P idx0^4 * P idx1^3 * P idx2^2 * P idx3` via `(∏ P i)^5`:
            have hprod_pow_Y3 : ∏ i : Fin d, P i ^ (i.1 + 1) ≤ Y ^ (3 : ℕ) := by
              have heq_p : (∏ i : Fin d, P i ^ (i.1 + 1)) =
                  (∏ i : Fin d, (A i : ℝ) ^ (i.1 + 1)) *
                    (∏ i : Fin d, (B i : ℝ) ^ (i.1 + 1)) *
                    (∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1)) := by
                rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                dsimp [P]; rw [mul_pow, mul_pow]
              rw [heq_p]
              calc (∏ i : Fin d, (A i : ℝ) ^ (i.1 + 1)) *
                    (∏ i : Fin d, (B i : ℝ) ^ (i.1 + 1)) *
                    (∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1))
                  ≤ Y * Y * Y :=
                    mul_le_mul
                      (mul_le_mul hadm.prod_A_pow hadm.prod_B_pow (by positivity) hY_pos.le)
                      hadm.prod_C_pow_high (by positivity) (by positivity)
                _ = Y ^ (3 : ℕ) := by ring
            have hc_low_le : c_low * Y ^ μ ≤ ∏ i : Fin d, P i := by
              have h2_le : c_low ≤ (2 : ℝ) ^ (-(3 * (d : ℝ) + 1 + μ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              exact (mul_le_mul_of_nonneg_right h2_le (by positivity)).trans hadm.prod_ABC_low
            have hp5_low : c_low ^ (5 : ℕ) * Y ^ (5 * μ) ≤
                (P idx0 ^ (4 : ℕ) * P idx1 ^ (3 : ℕ) * P idx2 ^ (2 : ℕ) * P idx3) *
                  Y ^ (3 : ℕ) := by
              have h1 : c_low ^ (5 : ℕ) * Y ^ (5 * μ) ≤ (∏ i : Fin d, P i) ^ (5 : ℕ) := by
                have hp := pow_le_pow_left₀ (by positivity) hc_low_le 5
                have hl5 : (c_low * Y ^ μ) ^ (5 : ℕ) = c_low ^ (5 : ℕ) * Y ^ (5 * μ) := by
                  rw [mul_pow, ← Real.rpow_natCast (Y ^ μ), ← Real.rpow_mul hY_pos.le]
                  congr 2; ring
                exact hl5 ▸ hp
              have h2 := prod_pow_five_le_four_three_two_one hd6 hP_ge1
              exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hprod_pow_Y3 (by positivity)))
            have hBd40_low : Bd ^ (40 : ℕ) * (c_low ^ (5 : ℕ) * Y ^ (5 * μ)) ≤
                ((2 * C_geom) ^ (4 : ℕ) * C_four ^ (36 : ℕ)) * Y ^ (28 * μ + 3 + 124 * ε₀) := by
              have h1 := mul_le_mul_of_nonneg_left hp5_low (pow_nonneg hBd_nn 40)
              have h2 : Bd ^ (40 : ℕ) *
                  ((P idx0 ^ (4 : ℕ) * P idx1 ^ (3 : ℕ) * P idx2 ^ (2 : ℕ) * P idx3) *
                    Y ^ (3 : ℕ)) ≤
                  ((2 * C_geom) ^ (4 : ℕ) * C_four ^ (36 : ℕ) * Y ^ (28 * μ + 124 * ε₀)) *
                    Y ^ (3 : ℕ) := by
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right h40_prod (by positivity)
              refine h1.trans (h2.trans_eq ?_)
              rw [mul_assoc, ← Real.rpow_natCast Y 3, ← Real.rpow_add hY_pos]
              congr 2; ring
            have hBd40 : Bd ^ (40 : ℕ) ≤
                ((2 * C_geom) ^ (4 : ℕ) * C_four ^ (36 : ℕ) / c_low ^ (5 : ℕ)) *
                  Y ^ (23 * μ + 3 + 124 * ε₀) := by
              have hpos_den : 0 < c_low ^ (5 : ℕ) * Y ^ (5 * μ) := by positivity
              have hdiv40 := (le_div_iff₀ hpos_den).mpr hBd40_low
              refine hdiv40.trans_eq ?_
              have hy_div : Y ^ (28 * μ + 3 + 124 * ε₀) / Y ^ (5 * μ) =
                  Y ^ (23 * μ + 3 + 124 * ε₀) := by
                rw [← Real.rpow_sub hY_pos]
                congr 1; ring
              calc (2 * C_geom) ^ 4 * C_four ^ 36 * Y ^ (28 * μ + 3 + 124 * ε₀) /
                    (c_low ^ 5 * Y ^ (5 * μ))
                  = ((2 * C_geom) ^ 4 * C_four ^ 36 / c_low ^ 5) *
                      (Y ^ (28 * μ + 3 + 124 * ε₀) / Y ^ (5 * μ)) := by ring
                _ = ((2 * C_geom) ^ 4 * C_four ^ 36 / c_low ^ 5) *
                      Y ^ (23 * μ + 3 + 124 * ε₀) := by rw [hy_div]
            have hBd_root : Bd ≤ K_main * Y ^ ((23 / 40 : ℝ) * μ + 3 / 40 + 31 / 10 * ε₀) := by
              calc Bd = (Bd ^ (40 : ℕ)) ^ ((1 : ℝ) / 40) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hBd_nn]; norm_num
                _ ≤ (((2 * C_geom) ^ (4 : ℕ) * C_four ^ (36 : ℕ) / c_low ^ (5 : ℕ)) *
                      Y ^ (23 * μ + 3 + 124 * ε₀)) ^ ((1 : ℝ) / 40) :=
                    Real.rpow_le_rpow (by positivity) hBd40 (by norm_num)
                _ = K_main * Y ^ ((23 / 40 : ℝ) * μ + 3 / 40 + 31 / 10 * ε₀) := by
                    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hY_pos.le]
                    dsimp [K_main]; congr 2; ring
            have hexp_31 : (23 / 40 : ℝ) * μ + 3 / 40 + 31 / 10 * ε₀ ≤
                (23 / 40 : ℝ) * μ + 3 / 40 + 6 * ε₀ := by linarith
            exact hBd_root.trans (mul_le_mul (le_max_right _ _)
              (Real.rpow_le_rpow_of_exponent_le hY1 hexp_31) (by positivity) hC_mon_pos.le)
        calc (abcStarCount μ Y : ℝ)
            ≤ C_red * Y ^ ε₀ * (C_mon * Y ^ ((23 / 40 : ℝ) * μ + 3 / 40 + 6 * ε₀)) :=
              hle_mon.trans (mul_le_mul_of_nonneg_left hBd_bound (by positivity))
          _ = (C_red * C_mon) * (Y ^ ε₀ * Y ^ ((23 / 40 : ℝ) * μ + 3 / 40 + 6 * ε₀)) := by ring
          _ = (C_red * C_mon) * Y ^ ((23 / 40 : ℝ) * μ + (3 / 40 + 7 * ε₀)) := by
              rw [← Real.rpow_add hY_pos]; congr 2; ring
          _ ≤ C_star * Y ^ ((23 / 40 : ℝ) * μ + (3 / 40 + 7 * ε₀)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hδ_pos : 0 < ε - 7 * ε₀ := by dsimp [ε₀]; linarith
  obtain ⟨C, hC_pos, hC⟩ := abcCount_le_of_abcStarCount_bound hlam0 (by norm_num)
    (fun μ hμ0 _ ↦ by positivity) hδ_pos hC_star_pos hstar_bd
  refine ⟨C, hC_pos, fun X hX1 ↦ ?_⟩
  exact (hC X hX1).trans_eq (by congr 2; ring)

/-- **Theorem 1.2 (consequence for $\lambda \in (0, 1)$)**: For every
$\lambda \in (0, 1)$, there exists $C > 0$ such that
$$N_\lambda(X) \le C X^{13/20}$$
for all $X \ge 1$. -/
theorem abcCount_main_general_sub_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ C > (0 : ℝ), ∀ X : ℝ, 1 ≤ X → (abcCount lam X : ℝ) ≤ C * X ^ ((13 : ℝ) / 20) := by
  let ε : ℝ := 23 * (1 - lam) / 40
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, hC_pos, hC⟩ := abcCount_main_general hlam0 (by linarith) hε
  refine ⟨C, hC_pos, fun X hX1 ↦ ?_⟩
  exact (hC X hX1).trans_eq (by congr 2; dsimp [ε]; ring)

/-! ### Section 6: Proof of Theorem 1.3 -/

private lemma log_div_log_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i)
    (Y : ℝ) :
    Real.log (∏ i ∈ s, f i) / Real.log Y = ∑ i ∈ s, Real.log (f i) / Real.log Y := by
  classical
  rw [Real.log_prod fun i hi ↦ (hf i hi).ne', Finset.sum_div]

private lemma sum_six_le_full_log {d : ℕ} (hd6 : 6 ≤ d) {Y : ℝ} (hlogY : 0 < Real.log Y)
    {V : Fin d → ℕ} (hV1 : ∀ i, 1 ≤ V i) :
    let v : Fin d → ℝ := fun i ↦ Real.log (V i : ℝ) / Real.log Y
    v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ +
      v ⟨3, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩ ≤
      Real.log (∏ i : Fin d, (V i : ℝ)) / Real.log Y := by
  classical
  intro v
  have hv_nn : ∀ i : Fin d, 0 ≤ v i := fun i ↦
    div_nonneg (Real.log_nonneg (by exact_mod_cast hV1 i)) hlogY.le
  let emb6 : Fin 6 ↪ Fin d := ⟨fun k ↦ ⟨k.1, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (by
    simpa [Fin.ext_iff] using h)⟩
  have hsum6 : ∑ k : Fin 6, v (emb6 k) =
      v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ +
        v ⟨3, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩ := by
    rw [Fin.sum_univ_six]; rfl
  rw [log_div_log_prod Finset.univ (fun i _ ↦ Nat.cast_pos.mpr (hV1 i)) Y, ← hsum6,
    ← Finset.sum_map Finset.univ emb6 v]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ hv_nn i)

private lemma weighted_sum_log_constraint {d : ℕ} (hd6 : 6 ≤ d) {Y : ℝ} (hY1 : 1 < Y)
    {V : Fin d → ℕ} (hV1 : ∀ i, 1 ≤ V i)
    (hpow : (∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1)) ≤ Y) :
    let v : Fin d → ℝ := fun i ↦ Real.log (V i : ℝ) / Real.log Y
    let v_tot : ℝ := Real.log (∏ i : Fin d, (V i : ℝ)) / Real.log Y
    7 * v_tot - 1 ≤
      6 * v ⟨0, by omega⟩ + 5 * v ⟨1, by omega⟩ + 4 * v ⟨2, by omega⟩ +
        3 * v ⟨3, by omega⟩ + 2 * v ⟨4, by omega⟩ + v ⟨5, by omega⟩ := by
  classical
  intro v v_tot
  have hlogY : 0 < Real.log Y := Real.log_pos hY1
  have hv_nn : ∀ i : Fin d, 0 ≤ v i := fun i ↦
    div_nonneg (Real.log_nonneg (by exact_mod_cast hV1 i)) hlogY.le
  have hv_tot_eq : v_tot = ∑ i : Fin d, v i :=
    log_div_log_prod Finset.univ (fun i _ ↦ Nat.cast_pos.mpr (hV1 i)) Y
  have hsum_weighted : ∑ i : Fin d, ((i.1 : ℝ) + 1) * v i ≤ 1 := by
    have hprod_pos : 0 < ∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1) :=
      Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hV1 i)) _
    have hlog_le : Real.log (∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1)) ≤ Real.log Y :=
      Real.log_le_log hprod_pos hpow
    have hdiv_le : Real.log (∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1)) / Real.log Y ≤ 1 :=
      (div_le_one hlogY).mpr hlog_le
    have hrew : Real.log (∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1)) / Real.log Y =
        ∑ i : Fin d, ((i.1 : ℝ) + 1) * v i := by
      rw [log_div_log_prod Finset.univ
        (fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hV1 i)) _) Y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one, mul_div_assoc]
    rwa [hrew] at hdiv_le
  let g : Fin d → ℝ := fun i ↦
    if i.1 < 6 then (6 - (i.1 : ℝ)) * v i else 0
  have hpoint : ∀ i : Fin d, (6 - (i.1 : ℝ)) * v i ≤ g i := by
    intro i; dsimp [g]
    split_ifs with hi6
    · exact le_rfl
    · have hi_ge : (6 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.le_of_not_lt hi6
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hv_nn i)
  let emb6 : Fin 6 ↪ Fin d := ⟨fun k ↦ ⟨k.1, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (by
    simpa [Fin.ext_iff] using h)⟩
  have hg_out : ∀ i : Fin d, i ∉ Finset.univ.map emb6 → g i = 0 := by
    intro i hi
    have hnot6 : ¬ i.1 < 6 := fun hlt ↦ hi (Finset.mem_map.mpr
      ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    dsimp [g]; simp [hnot6]
  have hsum_g : ∑ i : Fin d, g i =
      6 * v ⟨0, by omega⟩ + 5 * v ⟨1, by omega⟩ + 4 * v ⟨2, by omega⟩ +
        3 * v ⟨3, by omega⟩ + 2 * v ⟨4, by omega⟩ + v ⟨5, by omega⟩ := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb6))
      (fun i _ hi ↦ hg_out i hi), Finset.sum_map, Fin.sum_univ_six]
    change g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ +
      g ⟨3, by omega⟩ + g ⟨4, by omega⟩ + g ⟨5, by omega⟩ = _
    dsimp [g]
    norm_num
  have hid : 7 * v_tot - ∑ i : Fin d, ((i.1 : ℝ) + 1) * v i =
      ∑ i : Fin d, (6 - (i.1 : ℝ)) * v i := by
    rw [hv_tot_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  calc 7 * v_tot - 1
      ≤ 7 * v_tot - ∑ i : Fin d, ((i.1 : ℝ) + 1) * v i := by linarith
    _ = ∑ i : Fin d, (6 - (i.1 : ℝ)) * v i := hid
    _ ≤ ∑ i : Fin d, g i := Finset.sum_le_sum fun i _ ↦ hpoint i
    _ = 6 * v ⟨0, by omega⟩ + 5 * v ⟨1, by omega⟩ + 4 * v ⟨2, by omega⟩ +
          3 * v ⟨3, by omega⟩ + 2 * v ⟨4, by omega⟩ + v ⟨5, by omega⟩ := hsum_g

private lemma geom_lp_ineq_of_subsets {ε₀ : ℝ} (hε₀ : 0 < ε₀) {C_geom : ℝ} (hC_geom : 0 < C_geom)
    (d : ℕ) {μ Y : ℝ} {a₀ b₀ c₀ : ℕ} {A B C : Fin d → ℕ}
    (hY1 : 1 < Y) (h2_le : 2 ≤ Y ^ ε₀) (hCg_le : C_geom ≤ Y ^ ε₀)
    (hBd_pos : 1 ≤ monomialCount d a₀ b₀ c₀ A B C)
    (hadm : IsAdmissibleReductionParams d μ ε₀ Y a₀ b₀ c₀ A B C)
    (hμ_le_L : μ ≤ Real.log (∏ i : Fin d, ((A i : ℝ) * B i * C i)) / Real.log Y + ε₀)
    (I I' I'' : Finset (Fin d))
    (hgeom : (monomialCount d a₀ b₀ c₀ A B C : ℝ) ≤
      C_geom * (Y ^ (μ + 4 * ε₀) /
          ((∏ i ∈ I, (A i : ℝ)) * (∏ i ∈ I', (B i : ℝ)) * (∏ i ∈ I'', (C i : ℝ))) +
        Y ^ (μ - 1 + 6 * ε₀) *
          ((∏ i ∈ I, (A i : ℝ) ^ i.1) * (∏ i ∈ I', (B i : ℝ) ^ i.1) *
            (∏ i ∈ I'', (C i : ℝ) ^ i.1)))) :
    let α : Fin d → ℝ := fun i ↦ Real.log (A i : ℝ) / Real.log Y
    let β : Fin d → ℝ := fun i ↦ Real.log (B i : ℝ) / Real.log Y
    let γ : Fin d → ℝ := fun i ↦ Real.log (C i : ℝ) / Real.log Y
    let L : ℝ := Real.log (∏ i : Fin d, ((A i : ℝ) * B i * C i)) / Real.log Y
    let D_raw : ℝ := Real.log (monomialCount d a₀ b₀ c₀ A B C : ℝ) / Real.log Y
    let D : ℝ := max 0 (D_raw - 9 * ε₀)
    let P_sub : ℝ := (∑ i ∈ I, α i) + (∑ i ∈ I', β i) + (∑ i ∈ I'', γ i)
    let Q_sub : ℝ := (∑ i ∈ I, (i.1 : ℝ) * α i) + (∑ i ∈ I', (i.1 : ℝ) * β i) +
      (∑ i ∈ I'', (i.1 : ℝ) * γ i)
    min P_sub (1 - Q_sub) ≤ L - D := by
  classical
  intro α β γ L D_raw D P_sub Q_sub
  have hY_pos : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY1
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hadm.A_bounds i).1)) hlogY.le
  have hβ_nn : ∀ i, 0 ≤ β i := fun i ↦
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hadm.B_bounds i).1)) hlogY.le
  have hγ_nn : ∀ i, 0 ≤ γ i := fun i ↦
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hadm.C_bounds i).1)) hlogY.le
  have hL_eq : L = (∑ i : Fin d, α i) + (∑ i : Fin d, β i) + (∑ i : Fin d, γ i) := by
    have hPA_pos : 0 < ∏ i : Fin d, (A i : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.A_bounds i).1
    have hPB_pos : 0 < ∏ i : Fin d, (B i : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.B_bounds i).1
    have hPC_pos : 0 < ∏ i : Fin d, (C i : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.C_bounds i).1
    dsimp [L]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Real.log_mul (mul_pos hPA_pos hPB_pos).ne' hPC_pos.ne',
      Real.log_mul hPA_pos.ne' hPB_pos.ne',
      add_div, add_div,
      log_div_log_prod Finset.univ (fun i _ ↦ Nat.cast_pos.mpr (hadm.A_bounds i).1) Y,
      log_div_log_prod Finset.univ (fun i _ ↦ Nat.cast_pos.mpr (hadm.B_bounds i).1) Y,
      log_div_log_prod Finset.univ (fun i _ ↦ Nat.cast_pos.mpr (hadm.C_bounds i).1) Y]
  have hP_le_L : P_sub ≤ L := by
    rw [hL_eq]
    exact add_le_add
      (add_le_add
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ ↦ hα_nn i)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I') fun i _ _ ↦ hβ_nn i))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I'') fun i _ _ ↦ hγ_nn i)
  by_cases hD0 : D_raw - 9 * ε₀ ≤ 0
  · have hD_eq0 : D = 0 := max_eq_left hD0
    rw [hD_eq0, sub_zero]
    exact (min_le_left _ _).trans hP_le_L
  · push Not at hD0
    have hD_eq : D = D_raw - 9 * ε₀ := max_eq_right hD0.le
    -- Express the two geometric terms in powers of `Y`:
    have hrpow_V : ∀ (S : Finset (Fin d)) (V : Fin d → ℕ), (∀ i, 1 ≤ V i) →
        (∏ i ∈ S, (V i : ℝ)) = Y ^ (∑ i ∈ S, Real.log (V i : ℝ) / Real.log Y) := by
      intro S V hV1
      have hpos : 0 < ∏ i ∈ S, (V i : ℝ) := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hV1 i)
      rw [← log_div_log_prod S (fun i _ ↦ Nat.cast_pos.mpr (hV1 i)) Y,
        Real.rpow_def_of_pos hY_pos, mul_div_cancel₀ _ hlogY.ne', Real.exp_log hpos]
    have hrpow_Vpow : ∀ (S : Finset (Fin d)) (V : Fin d → ℕ), (∀ i, 1 ≤ V i) →
        (∏ i ∈ S, (V i : ℝ) ^ i.1) =
          Y ^ (∑ i ∈ S, (i.1 : ℝ) * (Real.log (V i : ℝ) / Real.log Y)) := by
      intro S V hV1
      have hpos : 0 < ∏ i ∈ S, (V i : ℝ) ^ i.1 :=
        Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hV1 i)) _
      have hsum_eq : Real.log (∏ i ∈ S, (V i : ℝ) ^ i.1) / Real.log Y =
          ∑ i ∈ S, (i.1 : ℝ) * (Real.log (V i : ℝ) / Real.log Y) := by
        rw [log_div_log_prod S (fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hV1 i)) _) Y]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.log_pow, mul_div_assoc]
      rw [← hsum_eq, Real.rpow_def_of_pos hY_pos, mul_div_cancel₀ _ hlogY.ne', Real.exp_log hpos]
    have hden_eq : (∏ i ∈ I, (A i : ℝ)) * (∏ i ∈ I', (B i : ℝ)) * (∏ i ∈ I'', (C i : ℝ)) =
        Y ^ P_sub := by
      rw [hrpow_V I A (fun i ↦ (hadm.A_bounds i).1),
        hrpow_V I' B (fun i ↦ (hadm.B_bounds i).1),
        hrpow_V I'' C (fun i ↦ (hadm.C_bounds i).1),
        ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
    have hnum_eq : (∏ i ∈ I, (A i : ℝ) ^ i.1) * (∏ i ∈ I', (B i : ℝ) ^ i.1) *
        (∏ i ∈ I'', (C i : ℝ) ^ i.1) = Y ^ Q_sub := by
      rw [hrpow_Vpow I A (fun i ↦ (hadm.A_bounds i).1),
        hrpow_Vpow I' B (fun i ↦ (hadm.B_bounds i).1),
        hrpow_Vpow I'' C (fun i ↦ (hadm.C_bounds i).1),
        ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
    rw [hden_eq, hnum_eq, ← Real.rpow_sub hY_pos, ← Real.rpow_add hY_pos] at hgeom
    let E₁ : ℝ := μ + 4 * ε₀ - P_sub
    let E₂ : ℝ := μ - 1 + 6 * ε₀ + Q_sub
    have hBd_max : (monomialCount d a₀ b₀ c₀ A B C : ℝ) ≤
        Y ^ (2 * ε₀ + max E₁ E₂) := by
      have hsum_le : Y ^ E₁ + Y ^ E₂ ≤ 2 * Y ^ (max E₁ E₂) := by
        have h1 : Y ^ E₁ ≤ Y ^ (max E₁ E₂) :=
          Real.rpow_le_rpow_of_exponent_le hY1.le (le_max_left _ _)
        have h2 : Y ^ E₂ ≤ Y ^ (max E₁ E₂) :=
          Real.rpow_le_rpow_of_exponent_le hY1.le (le_max_right _ _)
        linarith
      calc (monomialCount d a₀ b₀ c₀ A B C : ℝ)
          ≤ C_geom * (2 * Y ^ (max E₁ E₂)) :=
            hgeom.trans (mul_le_mul_of_nonneg_left hsum_le hC_geom.le)
        _ ≤ Y ^ ε₀ * (Y ^ ε₀ * Y ^ (max E₁ E₂)) :=
            mul_le_mul hCg_le
              (mul_le_mul_of_nonneg_right h2_le (by positivity)) (by positivity) (by positivity)
        _ = Y ^ (2 * ε₀ + max E₁ E₂) := by
            rw [← mul_assoc, ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
            congr 1; ring
    have hD_raw_le : D_raw ≤ 2 * ε₀ + max E₁ E₂ := by
      have hpos_Bd : (0 : ℝ) < monomialCount d a₀ b₀ c₀ A B C := by exact_mod_cast hBd_pos
      have hlog_le := Real.log_le_log hpos_Bd hBd_max
      rw [Real.log_rpow hY_pos] at hlog_le
      exact (div_le_iff₀ hlogY).mpr (by linarith)
    have hμL : μ ≤ L + ε₀ := hμ_le_L
    rcases max_cases E₁ E₂ with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax] at hD_raw_le
      have : P_sub ≤ L - D := by rw [hD_eq]; dsimp [E₁] at hD_raw_le; linarith [hε₀]
      exact (min_le_left _ _).trans this
    · rw [hmax] at hD_raw_le
      have : 1 - Q_sub ≤ L - D := by rw [hD_eq]; dsimp [E₂] at hD_raw_le; linarith [hε₀]
      exact (min_le_right _ _).trans this

private lemma fourier_sub_sum_le {d : ℕ} (hd6 : 6 ≤ d) {Y : ℝ} (hlogY : 0 < Real.log Y)
    (V : Fin d → ℕ) (hV1 : ∀ i, 1 ≤ V i) :
    let v : Fin d → ℝ := fun i ↦ Real.log (V i : ℝ) / Real.log Y
    let f_div (m : ℕ) : ℝ :=
      Real.log (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ m ∣ (i.1 + 1)), (V i : ℝ)) / Real.log Y
    v ⟨1, by omega⟩ + v ⟨3, by omega⟩ + v ⟨5, by omega⟩ ≤ f_div 2 ∧
      v ⟨2, by omega⟩ + v ⟨5, by omega⟩ ≤ f_div 3 ∧
      v ⟨4, by omega⟩ ≤ f_div 5 := by
  classical
  intro v f_div
  have hv_nn : ∀ i : Fin d, 0 ≤ v i := fun i ↦
    div_nonneg (Real.log_nonneg (by exact_mod_cast hV1 i)) hlogY.le
  have hf_eq : ∀ m : ℕ, f_div m =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ m ∣ (i.1 + 1)), v i := fun m ↦
    log_div_log_prod _ (fun i _ ↦ Nat.cast_pos.mpr (hV1 i)) Y
  refine ⟨?_, ?_, ?_⟩
  · rw [hf_eq 2]
    let S₂ : Finset (Fin d) := {⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩}
    have hsub2 : S₂ ⊆ Finset.univ.filter (fun i : Fin d ↦ 2 ∣ (i.1 + 1)) := by
      intro i hi
      simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hi with rfl | rfl | rfl <;> norm_num
    have h135 : (⟨1, by omega⟩ : Fin d) ∉ ({⟨3, by omega⟩, ⟨5, by omega⟩} : Finset (Fin d)) := by
      simp [Fin.ext_iff]
    have h35 : (⟨3, by omega⟩ : Fin d) ∉ ({⟨5, by omega⟩} : Finset (Fin d)) := by
      simp [Fin.ext_iff]
    have hsum2 : ∑ i ∈ S₂, v i = v ⟨1, by omega⟩ + v ⟨3, by omega⟩ + v ⟨5, by omega⟩ := by
      dsimp [S₂]
      rw [Finset.sum_insert h135, Finset.sum_insert h35, Finset.sum_singleton]
      ring
    rw [← hsum2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun i _ _ ↦ hv_nn i
  · rw [hf_eq 3]
    let S₃ : Finset (Fin d) := {⟨2, by omega⟩, ⟨5, by omega⟩}
    have hsub3 : S₃ ⊆ Finset.univ.filter (fun i : Fin d ↦ 3 ∣ (i.1 + 1)) := by
      intro i hi
      simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hi with rfl | rfl <;> norm_num
    have h25 : (⟨2, by omega⟩ : Fin d) ∉ ({⟨5, by omega⟩} : Finset (Fin d)) := by
      simp [Fin.ext_iff]
    have hsum3 : ∑ i ∈ S₃, v i = v ⟨2, by omega⟩ + v ⟨5, by omega⟩ := by
      dsimp [S₃]
      rw [Finset.sum_insert h25, Finset.sum_singleton]
    rw [← hsum3]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun i _ _ ↦ hv_nn i
  · rw [hf_eq 5]
    have hmem5 : (⟨4, by omega⟩ : Fin d) ∈ Finset.univ.filter (fun i : Fin d ↦ 5 ∣ (i.1 + 1)) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by norm_num⟩
    exact Finset.single_le_sum (fun i _ ↦ hv_nn i) hmem5

/-- **Theorem 1.3**: For every $\lambda \in (0, 1)$ and every
$\varepsilon > 0$, there exists $C > 0$ such that
$$N_\lambda(X) \le C X^{3/5 + \varepsilon}$$
for all $X \ge 1$. -/
theorem abcCount_main_optimal {lam ε : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ X : ℝ, 1 ≤ X →
      (abcCount lam X : ℝ) ≤ C * X ^ ((3 : ℝ) / 5 + ε) := by
  classical
  let ε₀ : ℝ := min ((1 - lam) / 4) (ε / 24)
  have hε₀ : 0 < ε₀ := lt_min (by linarith) (by positivity)
  have hε₀_le1 : ε₀ ≤ 1 := (min_le_left _ _).trans (by linarith)
  set d := anatomicDegree (ε₀ / 4)
  have hd6 : 6 ≤ d := six_le_anatomicDegree (ε₀ / 4)
  obtain ⟨Y₀, hY₀_ge2, C_red, hC_red_pos, hred⟩ := exists_abcStarCount_le_monomialCount hε₀
  obtain ⟨C_triv, hC_triv_pos, htriv⟩ := monomialCount_le_min_prod d hε₀
  obtain ⟨C_geom, hC_geom_pos, hgeom⟩ := monomialCount_geometry_bound hε₀
  obtain ⟨C_four, hC_four_pos, hfour⟩ := monomialCount_fourier_bound hε₀
  let K_two : ℝ := (2 : ℝ) ^ (3 * (d : ℝ) + 1 + lam)
  let Y₁ : ℝ := max Y₀
    (max ((max 2 C_triv) ^ (1 / ε₀))
      (max ((max C_geom C_four) ^ (1 / ε₀)) (K_two ^ (1 / ε₀))))
  have hY₁_ge_Y₀ : Y₀ ≤ Y₁ := le_max_left _ _
  have hY₁_ge2 : 2 ≤ Y₁ := hY₀_ge2.trans hY₁_ge_Y₀
  let C_star : ℝ := max (Y₁ ^ (3 : ℕ)) C_red
  have hC_star_pos : 0 < C_star := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hstar_bd : ∀ (μ Y : ℝ), 0 ≤ μ → μ ≤ lam → 2 ≤ Y →
      (abcStarCount μ Y : ℝ) ≤ C_star * Y ^ ((0 : ℝ) * μ + (3 / 5 + 10 * ε₀)) := by
    intro μ Y hμ0 hμ_lam hY2
    simp only [zero_mul, zero_add]
    have hY1_le : 1 ≤ Y := by linarith
    have hY_pos : 0 < Y := by positivity
    by_cases hYY₁ : Y < Y₁
    · calc (abcStarCount μ Y : ℝ)
          ≤ Y₁ ^ (3 : ℕ) := (abcStarCount_le_cube hY1_le).trans
            (pow_le_pow_left₀ (by positivity) hYY₁.le 3)
        _ ≤ C_star * 1 := by linarith [le_max_left (Y₁ ^ (3 : ℕ)) C_red]
        _ ≤ C_star * Y ^ ((3 : ℝ) / 5 + 10 * ε₀) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hY1_le (by positivity)) hC_star_pos.le
    · push Not at hYY₁
      have hYY₀ : Y₀ ≤ Y := hY₁_ge_Y₀.trans hYY₁
      have hY_gt1 : 1 < Y := by linarith
      have hlogY : 0 < Real.log Y := Real.log_pos hY_gt1
      -- Extract asymptotic constant bounds `≤ Y ^ ε₀` from `Y₁ ≤ Y`:
      have hrpow_of_le_Y₁ : ∀ {K : ℝ}, 0 < K → K ^ (1 / ε₀) ≤ Y → K ≤ Y ^ ε₀ := by
        intro K hK hKY
        calc K = (K ^ (1 / ε₀)) ^ ε₀ := by
              rw [← Real.rpow_mul hK.le, one_div_mul_cancel hε₀.ne', Real.rpow_one]
          _ ≤ Y ^ ε₀ := Real.rpow_le_rpow (by positivity) hKY hε₀.le
      have hmax2_triv : max 2 C_triv ≤ Y ^ ε₀ :=
        hrpow_of_le_Y₁ (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
          (((le_max_left _ _).trans (le_max_right _ _)).trans hYY₁)
      have h2_le_Yε : 2 ≤ Y ^ ε₀ := (le_max_left _ _).trans hmax2_triv
      have hCtriv_le_Yε : C_triv ≤ Y ^ ε₀ := (le_max_right _ _).trans hmax2_triv
      have hmax_gf : max C_geom C_four ≤ Y ^ ε₀ :=
        hrpow_of_le_Y₁ (lt_of_lt_of_le hC_geom_pos (le_max_left _ _))
          (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hYY₁)
      have hCg_le_Yε : C_geom ≤ Y ^ ε₀ := (le_max_left _ _).trans hmax_gf
      have hCf_le_Yε : C_four ≤ Y ^ ε₀ := (le_max_right _ _).trans hmax_gf
      have hKtwo_le_Yε : K_two ≤ Y ^ ε₀ :=
        hrpow_of_le_Y₁ (by positivity)
          (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hYY₁)
      rcases hred μ Y hμ0 hYY₀ with hzero | ⟨a₀, b₀, c₀, A, B, C, hadm, hle_mon⟩
      · rw [hzero, Nat.cast_zero]; positivity
      · by_cases hBd0 : monomialCount d a₀ b₀ c₀ A B C = 0
        · rw [hBd0, Nat.cast_zero, mul_zero] at hle_mon
          exact hle_mon.trans (by positivity)
        · have hBd_pos : 1 ≤ monomialCount d a₀ b₀ c₀ A B C := Nat.pos_of_ne_zero hBd0
          -- Set up the 22 normalized LP variables:
          let α : Fin d → ℝ := fun i ↦ Real.log (A i : ℝ) / Real.log Y
          let β : Fin d → ℝ := fun i ↦ Real.log (B i : ℝ) / Real.log Y
          let γ : Fin d → ℝ := fun i ↦ Real.log (C i : ℝ) / Real.log Y
          let a : ℝ := Real.log (∏ i : Fin d, (A i : ℝ)) / Real.log Y
          let b : ℝ := Real.log (∏ i : Fin d, (B i : ℝ)) / Real.log Y
          let c : ℝ := Real.log (∏ i : Fin d, (C i : ℝ)) / Real.log Y
          let i0 : Fin d := ⟨0, by omega⟩
          let i1 : Fin d := ⟨1, by omega⟩
          let i2 : Fin d := ⟨2, by omega⟩
          let i3 : Fin d := ⟨3, by omega⟩
          let i4 : Fin d := ⟨4, by omega⟩
          let i5 : Fin d := ⟨5, by omega⟩
          let D_raw : ℝ := Real.log (monomialCount d a₀ b₀ c₀ A B C : ℝ) / Real.log Y
          let D : ℝ := max 0 (D_raw - 9 * ε₀)
          have hα_nn : ∀ i, 0 ≤ α i := fun i ↦
            div_nonneg (Real.log_nonneg (by exact_mod_cast (hadm.A_bounds i).1)) hlogY.le
          have hβ_nn : ∀ i, 0 ≤ β i := fun i ↦
            div_nonneg (Real.log_nonneg (by exact_mod_cast (hadm.B_bounds i).1)) hlogY.le
          have hγ_nn : ∀ i, 0 ≤ γ i := fun i ↦
            div_nonneg (Real.log_nonneg (by exact_mod_cast (hadm.C_bounds i).1)) hlogY.le
          have ha_nn : 0 ≤ a := div_nonneg (Real.log_nonneg
            (by exact_mod_cast Finset.one_le_prod fun i _ ↦ (hadm.A_bounds i).1)) hlogY.le
          have hb_nn : 0 ≤ b := div_nonneg (Real.log_nonneg
            (by exact_mod_cast Finset.one_le_prod fun i _ ↦ (hadm.B_bounds i).1)) hlogY.le
          have hc_nn : 0 ≤ c := div_nonneg (Real.log_nonneg
            (by exact_mod_cast Finset.one_le_prod fun i _ ↦ (hadm.C_bounds i).1)) hlogY.le
          have hLP_nn : LinearProgramNonneg
              a (α i0) (α i1) (α i2) (α i3) (α i4) (α i5)
              b (β i0) (β i1) (β i2) (β i3) (β i4) (β i5)
              c (γ i0) (γ i1) (γ i2) (γ i3) (γ i4) (γ i5) D :=
            ⟨ha_nn, hα_nn i0, hα_nn i1, hα_nn i2, hα_nn i3, hα_nn i4, hα_nn i5,
             hb_nn, hβ_nn i0, hβ_nn i1, hβ_nn i2, hβ_nn i3, hβ_nn i4, hβ_nn i5,
             hc_nn, hγ_nn i0, hγ_nn i1, hγ_nn i2, hγ_nn i3, hγ_nn i4, hγ_nn i5,
             le_max_left 0 _⟩
          have hL_prod : a + b + c =
              Real.log (∏ i : Fin d, ((A i : ℝ) * B i * C i)) / Real.log Y := by
            have hPA_pos : 0 < ∏ i : Fin d, (A i : ℝ) :=
              Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.A_bounds i).1
            have hPB_pos : 0 < ∏ i : Fin d, (B i : ℝ) :=
              Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.B_bounds i).1
            have hPC_pos : 0 < ∏ i : Fin d, (C i : ℝ) :=
              Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.C_bounds i).1
            dsimp [a, b, c]
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              Real.log_mul (mul_pos hPA_pos hPB_pos).ne' hPC_pos.ne',
              Real.log_mul hPA_pos.ne' hPB_pos.ne', add_div, add_div]
          -- `(6.1)`: `a + b + c ≤ 1`
          have h6_1 : a + b + c ≤ 1 := by
            rw [hL_prod, div_le_one hlogY]
            have hpos_ABC : 0 < ∏ i : Fin d, ((A i : ℝ) * B i * C i) :=
              Finset.prod_pos fun i _ ↦ mul_pos
                (mul_pos (Nat.cast_pos.mpr (hadm.A_bounds i).1)
                  (Nat.cast_pos.mpr (hadm.B_bounds i).1))
                (Nat.cast_pos.mpr (hadm.C_bounds i).1)
            have hexp_le1 : μ + 3 * ε₀ / 4 ≤ 1 := by
              have : ε₀ ≤ (1 - lam) / 4 := min_le_left _ _
              linarith
            have hle_Y : (∏ i : Fin d, ((A i : ℝ) * B i * C i)) ≤ Y :=
              hadm.prod_ABC_high.trans
                ((Real.rpow_le_rpow_of_exponent_le hY1_le hexp_le1).trans_eq (Real.rpow_one Y))
            exact Real.log_le_log hpos_ABC hle_Y
          -- Lower bound `μ ≤ L + ε₀`:
          have hμ_le_L : μ ≤
              Real.log (∏ i : Fin d, ((A i : ℝ) * B i * C i)) / Real.log Y + ε₀ := by
            have h2_pow_le : (2 : ℝ) ^ (3 * (d : ℝ) + 1 + μ) ≤ Y ^ ε₀ :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans hKtwo_le_Yε
            have hY_μ : Y ^ μ ≤ Y ^ ε₀ * ∏ i : Fin d, ((A i : ℝ) * B i * C i) := by
              have hinv_eq : (2 : ℝ) ^ (3 * (d : ℝ) + 1 + μ) *
                  ((2 : ℝ) ^ (-(3 * (d : ℝ) + 1 + μ)) * Y ^ μ) = Y ^ μ := by
                rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel,
                  Real.rpow_zero, one_mul]
              calc Y ^ μ
                  = (2 : ℝ) ^ (3 * (d : ℝ) + 1 + μ) *
                      ((2 : ℝ) ^ (-(3 * (d : ℝ) + 1 + μ)) * Y ^ μ) := hinv_eq.symm
                _ ≤ Y ^ ε₀ * ∏ i : Fin d, ((A i : ℝ) * B i * C i) :=
                    mul_le_mul h2_pow_le hadm.prod_ABC_low (by positivity) (by positivity)
            have hpos_ABC : 0 < ∏ i : Fin d, ((A i : ℝ) * B i * C i) :=
              Finset.prod_pos fun i _ ↦ mul_pos
                (mul_pos (Nat.cast_pos.mpr (hadm.A_bounds i).1)
                  (Nat.cast_pos.mpr (hadm.B_bounds i).1))
                (Nat.cast_pos.mpr (hadm.C_bounds i).1)
            have hlog := Real.log_le_log (by positivity) hY_μ
            rw [Real.log_rpow hY_pos, Real.log_mul (by positivity) hpos_ABC.ne',
              Real.log_rpow hY_pos] at hlog
            have hdiv := (div_le_div_iff_of_pos_right hlogY).mpr hlog
            rw [mul_div_cancel_right₀ _ hlogY.ne', add_div,
              mul_div_cancel_right₀ _ hlogY.ne'] at hdiv
            linarith
          -- `(6.2)` and `(6.3)`:
          have h6_2a := sum_six_le_full_log hd6 hlogY (fun i ↦ (hadm.A_bounds i).1)
          have h6_2b := sum_six_le_full_log hd6 hlogY (fun i ↦ (hadm.B_bounds i).1)
          have h6_2c := sum_six_le_full_log hd6 hlogY (fun i ↦ (hadm.C_bounds i).1)
          have h6_3a := weighted_sum_log_constraint hd6 hY_gt1
            (fun i ↦ (hadm.A_bounds i).1) hadm.prod_A_pow
          have h6_3b := weighted_sum_log_constraint hd6 hY_gt1
            (fun i ↦ (hadm.B_bounds i).1) hadm.prod_B_pow
          have h6_3c := weighted_sum_log_constraint hd6 hY_gt1
            (fun i ↦ (hadm.C_bounds i).1) hadm.prod_C_pow_high
          -- `(6.4)`: `D ≤ min (min (a + b) (a + c)) (b + c)`
          have h6_4 : D ≤ min (min (a + b) (a + c)) (b + c) := by
            by_cases hD0 : D_raw - 9 * ε₀ ≤ 0
            · rw [show D = 0 from max_eq_left hD0]
              exact le_min (le_min (add_nonneg ha_nn hb_nn) (add_nonneg ha_nn hc_nn))
                (add_nonneg hb_nn hc_nn)
            · push Not at hD0
              have hD_eq : D = D_raw - 9 * ε₀ := max_eq_right hD0.le
              have hc₀_le_Y : (c₀ : ℝ) ≤ Y :=
                hadm.c₀_le.trans ((Real.rpow_le_rpow_of_exponent_le hY1_le hε₀_le1).trans_eq
                  (Real.rpow_one Y))
              have htriv_bd := htriv Y a₀ b₀ c₀ A B C hY1_le hadm.a₀_pos hadm.b₀_pos
                hadm.c₀_pos hc₀_le_Y hadm.prod_C_pow_high
              have hpair_log : ∀ (V₁ V₂ : Fin d → ℕ), (∀ i, 1 ≤ V₁ i) → (∀ i, 1 ≤ V₂ i) →
                  (monomialCount d a₀ b₀ c₀ A B C : ℝ) ≤
                    C_triv * Y ^ ε₀ *
                      ((∏ i : Fin d, (V₁ i : ℝ)) * ∏ i : Fin d, (V₂ i : ℝ)) →
                  D ≤ Real.log (∏ i : Fin d, (V₁ i : ℝ)) / Real.log Y +
                        Real.log (∏ i : Fin d, (V₂ i : ℝ)) / Real.log Y := by
                intro V₁ V₂ hV₁ hV₂ hbd
                have hP₁ : 0 < ∏ i : Fin d, (V₁ i : ℝ) :=
                  Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hV₁ i)
                have hP₂ : 0 < ∏ i : Fin d, (V₂ i : ℝ) :=
                  Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hV₂ i)
                have hbd2 : (monomialCount d a₀ b₀ c₀ A B C : ℝ) ≤
                    Y ^ (2 * ε₀) * ((∏ i : Fin d, (V₁ i : ℝ)) * ∏ i : Fin d, (V₂ i : ℝ)) := by
                  calc (monomialCount d a₀ b₀ c₀ A B C : ℝ)
                      ≤ Y ^ ε₀ * Y ^ ε₀ *
                          ((∏ i : Fin d, (V₁ i : ℝ)) * ∏ i : Fin d, (V₂ i : ℝ)) :=
                        hbd.trans (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right hCtriv_le_Yε (by positivity))
                          (by positivity))
                    _ = Y ^ (2 * ε₀) *
                          ((∏ i : Fin d, (V₁ i : ℝ)) * ∏ i : Fin d, (V₂ i : ℝ)) := by
                        rw [← Real.rpow_add hY_pos]; ring_nf
                have hlog := Real.log_le_log (by exact_mod_cast hBd_pos) hbd2
                rw [Real.log_mul (by positivity) (mul_pos hP₁ hP₂).ne',
                  Real.log_rpow hY_pos, Real.log_mul hP₁.ne' hP₂.ne'] at hlog
                have hdiv := (div_le_div_iff_of_pos_right hlogY).mpr hlog
                rw [add_div, mul_div_cancel_right₀ _ hlogY.ne', add_div] at hdiv
                change D ≤ _
                rw [hD_eq]; dsimp [D_raw] at *; linarith
              have hab : D ≤ a + b := hpair_log A B (fun i ↦ (hadm.A_bounds i).1)
                (fun i ↦ (hadm.B_bounds i).1)
                (htriv_bd.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))
              have hac : D ≤ a + c := hpair_log A C (fun i ↦ (hadm.A_bounds i).1)
                (fun i ↦ (hadm.C_bounds i).1)
                (htriv_bd.trans (mul_le_mul_of_nonneg_left
                  ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)))
              have hbc : D ≤ b + c := hpair_log B C (fun i ↦ (hadm.B_bounds i).1)
                (fun i ↦ (hadm.C_bounds i).1)
                (htriv_bd.trans (mul_le_mul_of_nonneg_left
                  ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)))
              exact le_min (le_min hab hac) hbc
          -- Helper to instantiate `(6.5)`–`(6.9)` and simplify sums on `{i0, i1, i2, i3}`:
          have h012 : i0 ∉ ({i1, i2} : Finset (Fin d)) := by simp [i0, i1, i2, Fin.ext_iff]
          have h013 : i0 ∉ ({i1, i3} : Finset (Fin d)) := by simp [i0, i1, i3, Fin.ext_iff]
          have h01 : i0 ∉ ({i1} : Finset (Fin d)) := by simp [i0, i1, Fin.ext_iff]
          have h02 : i0 ∉ ({i2} : Finset (Fin d)) := by simp [i0, i2, Fin.ext_iff]
          have h12 : i1 ∉ ({i2} : Finset (Fin d)) := by simp [i1, i2, Fin.ext_iff]
          have h13 : i1 ∉ ({i3} : Finset (Fin d)) := by simp [i1, i3, Fin.ext_iff]
          let S12 : Finset (Fin d) := {i0, i1}
          let S13 : Finset (Fin d) := {i0, i2}
          let S123 : Finset (Fin d) := {i0, i1, i2}
          let S124 : Finset (Fin d) := {i0, i1, i3}
          have hsum_S12 : ∀ f : Fin d → ℝ, ∑ i ∈ S12, f i = f i0 + f i1 := fun f ↦ by
            dsimp [S12]; rw [Finset.sum_insert h01, Finset.sum_singleton]
          have hsum_S13 : ∀ f : Fin d → ℝ, ∑ i ∈ S13, f i = f i0 + f i2 := fun f ↦ by
            dsimp [S13]; rw [Finset.sum_insert h02, Finset.sum_singleton]
          have hsum_S123 : ∀ f : Fin d → ℝ, ∑ i ∈ S123, f i = f i0 + f i1 + f i2 := fun f ↦ by
            dsimp [S123]; rw [Finset.sum_insert h012, Finset.sum_insert h12, Finset.sum_singleton]
            ring
          have hsum_S124 : ∀ f : Fin d → ℝ, ∑ i ∈ S124, f i = f i0 + f i1 + f i3 := fun f ↦ by
            dsimp [S124]; rw [Finset.sum_insert h013, Finset.sum_insert h13, Finset.sum_singleton]
            ring
          have hgeom_inst : ∀ I I' I'' : Finset (Fin d),
              min ((∑ i ∈ I, α i) + (∑ i ∈ I', β i) + (∑ i ∈ I'', γ i))
                (1 - ((∑ i ∈ I, (i.1 : ℝ) * α i) + (∑ i ∈ I', (i.1 : ℝ) * β i) +
                  (∑ i ∈ I'', (i.1 : ℝ) * γ i))) ≤ (a + b + c) - D := by
            intro I I' I''
            rw [hL_prod]
            exact geom_lp_ineq_of_subsets hε₀ hC_geom_pos d hY_gt1 h2_le_Yε hCg_le_Yε
              hBd_pos hadm hμ_le_L I I' I'' (hgeom μ Y a₀ b₀ c₀ A B C I I' I'' hμ0 hY1_le hadm)
          -- Evaluate the 13 geometric constraints `(6.5)`–`(6.9)`:
          have hi0_v : (i0.1 : ℝ) = 0 := Nat.cast_zero
          have hi1_v : (i1.1 : ℝ) = 1 := Nat.cast_one
          have hi2_v : (i2.1 : ℝ) = 2 := Nat.cast_ofNat
          have hi3_v : (i3.1 : ℝ) = 3 := Nat.cast_ofNat
          have h6_5 : min ((α i0 + β i0 + γ i0) + (α i1 + β i1 + γ i1) + (α i3 + β i3 + γ i3))
              (1 - (α i1 + β i1 + γ i1) - 3 * (α i3 + β i3 + γ i3)) ≤ (a + b + c) - D := by
            have hg := hgeom_inst S124 S124 S124
            simp only [hsum_S124, hi0_v, hi1_v, hi3_v] at hg
            exact (by congr 1 <;> ring : _ = _).trans_le hg
          have h6_6a : min ((α i0 + β i0 + γ i0) + (α i1 + β i1 + γ i1) + α i2)
              (1 - (α i1 + β i1 + γ i1) - 2 * α i2) ≤ (a + b + c) - D := by
            have hg := hgeom_inst S123 S12 S12
            simp only [hsum_S123, hsum_S12, hi0_v, hi1_v, hi2_v] at hg
            exact (by congr 1 <;> ring : _ = _).trans_le hg
          have h6_6b : min ((α i0 + β i0 + γ i0) + (α i1 + β i1 + γ i1) + β i2)
              (1 - (α i1 + β i1 + γ i1) - 2 * β i2) ≤ (a + b + c) - D := by
            have hg := hgeom_inst S12 S123 S12
            simp only [hsum_S123, hsum_S12, hi0_v, hi1_v, hi2_v] at hg
            exact (by congr 1 <;> ring : _ = _).trans_le hg
          have h6_6c : min ((α i0 + β i0 + γ i0) + (α i1 + β i1 + γ i1) + γ i2)
              (1 - (α i1 + β i1 + γ i1) - 2 * γ i2) ≤ (a + b + c) - D := by
            have hg := hgeom_inst S12 S12 S123
            simp only [hsum_S123, hsum_S12, hi0_v, hi1_v, hi2_v] at hg
            exact (by congr 1 <;> ring : _ = _).trans_le hg
          have h6_7ab : min ((α i0 + β i0 + γ i0) + (α i1 + β i1 + γ i1) + α i2 + β i2)
              (1 - (α i1 + β i1 + γ i1) - 2 * α i2 - 2 * β i2) ≤ (a + b + c) - D := by
            have hg := hgeom_inst S123 S123 S12
            simp only [hsum_S123, hsum_S12, hi0_v, hi1_v, hi2_v] at hg
            exact (by congr 1 <;> ring : _ = _).trans_le hg
          have h6_7bc : min ((α i0 + β i0 + γ i0) + (α i1 + β i1 + γ i1) + β i2 + γ i2)
              (1 - (α i1 + β i1 + γ i1) - 2 * β i2 - 2 * γ i2) ≤ (a + b + c) - D := by
            have hg := hgeom_inst S12 S123 S123
            simp only [hsum_S123, hsum_S12, hi0_v, hi1_v, hi2_v] at hg
            exact (by congr 1 <;> ring : _ = _).trans_le hg
          have h6_7ca : min ((α i0 + β i0 + γ i0) + (α i1 + β i1 + γ i1) + γ i2 + α i2)
              (1 - (α i1 + β i1 + γ i1) - 2 * γ i2 - 2 * α i2) ≤ (a + b + c) - D := by
            have hg := hgeom_inst S123 S12 S123
            simp only [hsum_S123, hsum_S12, hi0_v, hi1_v, hi2_v] at hg
            exact (by congr 1 <;> ring : _ = _).trans_le hg
          have h6_8a : min ((α i0 + β i0 + γ i0) + α i2 + β i1 + γ i1)
              (1 - 2 * α i2 - β i1 - γ i1) ≤ (a + b + c) - D := by
            have hg := hgeom_inst S13 S12 S12
            simp only [hsum_S13, hsum_S12, hi0_v, hi1_v, hi2_v] at hg
            exact (by congr 1 <;> ring : _ = _).trans_le hg
          have h6_8b : min ((α i0 + β i0 + γ i0) + α i1 + β i2 + γ i1)
              (1 - α i1 - 2 * β i2 - γ i1) ≤ (a + b + c) - D := by
            have hg := hgeom_inst S12 S13 S12
            simp only [hsum_S13, hsum_S12, hi0_v, hi1_v, hi2_v] at hg
            exact (by congr 1 <;> ring : _ = _).trans_le hg
          have h6_8c : min ((α i0 + β i0 + γ i0) + α i1 + β i1 + γ i2)
              (1 - α i1 - β i1 - 2 * γ i2) ≤ (a + b + c) - D := by
            have hg := hgeom_inst S12 S12 S13
            simp only [hsum_S13, hsum_S12, hi0_v, hi1_v, hi2_v] at hg
            exact (by congr 1 <;> ring : _ = _).trans_le hg
          have h6_9a : min ((α i0 + β i0 + γ i0) + α i1 + β i2 + γ i2)
              (1 - α i1 - 2 * β i2 - 2 * γ i2) ≤ (a + b + c) - D := by
            have hg := hgeom_inst S12 S13 S13
            simp only [hsum_S13, hsum_S12, hi0_v, hi1_v, hi2_v] at hg
            exact (by congr 1 <;> ring : _ = _).trans_le hg
          have h6_9b : min ((α i0 + β i0 + γ i0) + α i2 + β i1 + γ i2)
              (1 - 2 * α i2 - β i1 - 2 * γ i2) ≤ (a + b + c) - D := by
            have hg := hgeom_inst S13 S12 S13
            simp only [hsum_S13, hsum_S12, hi0_v, hi1_v, hi2_v] at hg
            exact (by congr 1 <;> ring : _ = _).trans_le hg
          have h6_9c : min ((α i0 + β i0 + γ i0) + α i2 + β i2 + γ i1)
              (1 - 2 * α i2 - 2 * β i2 - γ i1) ≤ (a + b + c) - D := by
            have hg := hgeom_inst S13 S13 S12
            simp only [hsum_S13, hsum_S12, hi0_v, hi1_v, hi2_v] at hg
            exact (by congr 1 <;> ring : _ = _).trans_le hg
          -- `(6.10)`: Fourier bound over `(j, k, ℓ) ∈ {2, 3, 5}^3`:
          have h6_10 : max (max (α i1 + α i3 + α i5) (α i2 + α i5)) (α i4) +
              max (max (β i1 + β i3 + β i5) (β i2 + β i5)) (β i4) +
              max (max (γ i1 + γ i3 + γ i5) (γ i2 + γ i5)) (γ i4) ≤
              4 * (a + b + c) - 6 * D := by
            by_cases hD0 : D_raw - 9 * ε₀ ≤ 0
            · rw [show D = 0 from max_eq_left hD0, mul_zero, sub_zero]
              have hma : max (max (α i1 + α i3 + α i5) (α i2 + α i5)) (α i4) ≤ a := by
                have h1 : α i1 + α i3 + α i5 ≤ a := by
                  linarith [h6_2a, hα_nn i0, hα_nn i2, hα_nn i4]
                have h2 : α i2 + α i5 ≤ a := by
                  linarith [h6_2a, hα_nn i0, hα_nn i1, hα_nn i3, hα_nn i4]
                have h3 : α i4 ≤ a := by
                  linarith [h6_2a, hα_nn i0, hα_nn i1, hα_nn i2, hα_nn i3, hα_nn i5]
                exact max_le (max_le h1 h2) h3
              have hmb : max (max (β i1 + β i3 + β i5) (β i2 + β i5)) (β i4) ≤ b := by
                have h1 : β i1 + β i3 + β i5 ≤ b := by
                  linarith [h6_2b, hβ_nn i0, hβ_nn i2, hβ_nn i4]
                have h2 : β i2 + β i5 ≤ b := by
                  linarith [h6_2b, hβ_nn i0, hβ_nn i1, hβ_nn i3, hβ_nn i4]
                have h3 : β i4 ≤ b := by
                  linarith [h6_2b, hβ_nn i0, hβ_nn i1, hβ_nn i2, hβ_nn i3, hβ_nn i5]
                exact max_le (max_le h1 h2) h3
              have hmc : max (max (γ i1 + γ i3 + γ i5) (γ i2 + γ i5)) (γ i4) ≤ c := by
                have h1 : γ i1 + γ i3 + γ i5 ≤ c := by
                  linarith [h6_2c, hγ_nn i0, hγ_nn i2, hγ_nn i4]
                have h2 : γ i2 + γ i5 ≤ c := by
                  linarith [h6_2c, hγ_nn i0, hγ_nn i1, hγ_nn i3, hγ_nn i4]
                have h3 : γ i4 ≤ c := by
                  linarith [h6_2c, hγ_nn i0, hγ_nn i1, hγ_nn i2, hγ_nn i3, hγ_nn i5]
                exact max_le (max_le h1 h2) h3
              linarith
            · push Not at hD0
              have hD_eq : D = D_raw - 9 * ε₀ := max_eq_right hD0.le
              let f_div (V : Fin d → ℕ) (m : ℕ) : ℝ :=
                Real.log (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ m ∣ (i.1 + 1)), (V i : ℝ)) /
                  Real.log Y
              have hfour_log : ∀ {j k ℓ : ℕ},
                  2 ≤ j → j ≤ d → 2 ≤ k → k ≤ d → 2 ≤ ℓ → ℓ ≤ d →
                  f_div A j + f_div B k + f_div C ℓ ≤ 4 * (a + b + c) - 6 * D := by
                intro j k ℓ hj2 hjd hk2 hkd hℓ2 hℓd
                have hfb := hfour μ Y a₀ b₀ c₀ A B C j k ℓ hμ0 hY1_le hadm
                  hj2 hjd hk2 hkd hℓ2 hℓd
                set Qj : ℝ := ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ j ∣ (i.1 + 1)), (A i : ℝ)
                set Qk : ℝ := ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ k ∣ (i.1 + 1)), (B i : ℝ)
                set Qℓ : ℝ := ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ℓ ∣ (i.1 + 1)), (C i : ℝ)
                have hQj_pos : 0 < Qj :=
                  Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.A_bounds i).1
                have hQk_pos : 0 < Qk :=
                  Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.B_bounds i).1
                have hQℓ_pos : 0 < Qℓ :=
                  Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.C_bounds i).1
                have hQ_pos : 0 < Qj * Qk * Qℓ := by positivity
                have hp6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfb 6
                have hrhs6 : (C_four * (Y ^ (2 * μ / 3 + 3 * ε₀) /
                    ((Qj * Qk * Qℓ) ^ ((1 : ℝ) / 6)))) ^ (6 : ℕ) =
                    C_four ^ (6 : ℕ) * Y ^ (4 * μ + 18 * ε₀) / (Qj * Qk * Qℓ) := by
                  have hQ6 : ((Qj * Qk * Qℓ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = Qj * Qk * Qℓ := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; norm_num
                  have hY6 : (Y ^ (2 * μ / 3 + 3 * ε₀)) ^ (6 : ℕ) = Y ^ (4 * μ + 18 * ε₀) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]; congr 1; ring
                  rw [mul_pow, div_pow, hQ6, hY6, mul_div_assoc]
                rw [hrhs6] at hp6
                have hmul_Q : (monomialCount d a₀ b₀ c₀ A B C : ℝ) ^ (6 : ℕ) * (Qj * Qk * Qℓ) ≤
                    Y ^ (4 * μ + 24 * ε₀) := by
                  have h1 := (le_div_iff₀ hQ_pos).mp hp6
                  have hCf6 : C_four ^ (6 : ℕ) ≤ Y ^ (6 * ε₀) := by
                    calc C_four ^ (6 : ℕ) ≤ (Y ^ ε₀) ^ (6 : ℕ) :=
                          pow_le_pow_left₀ hC_four_pos.le hCf_le_Yε 6
                      _ = Y ^ (6 * ε₀) := by
                          rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]; ring_nf
                  exact h1.trans ((mul_le_mul_of_nonneg_right hCf6 (by positivity)).trans_eq
                    (by rw [← Real.rpow_add hY_pos]; congr 1; ring))
                have hpos_lhs : 0 < (monomialCount d a₀ b₀ c₀ A B C : ℝ) ^ (6 : ℕ) *
                    (Qj * Qk * Qℓ) := by
                  have : (0 : ℝ) < monomialCount d a₀ b₀ c₀ A B C := by exact_mod_cast hBd_pos
                  positivity
                have hlog := Real.log_le_log hpos_lhs hmul_Q
                rw [Real.log_mul (by
                      have : (0 : ℝ) < monomialCount d a₀ b₀ c₀ A B C := by exact_mod_cast hBd_pos
                      positivity) hQ_pos.ne',
                  Real.log_pow, Real.log_mul (mul_pos hQj_pos hQk_pos).ne' hQℓ_pos.ne',
                  Real.log_mul hQj_pos.ne' hQk_pos.ne', Real.log_rpow hY_pos] at hlog
                have hdiv := (div_le_div_iff_of_pos_right hlogY).mpr hlog
                rw [add_div, mul_div_assoc, add_div, add_div,
                  mul_div_cancel_right₀ _ hlogY.ne'] at hdiv
                have hμ_abc : μ ≤ a + b + c + ε₀ := by rwa [← hL_prod] at hμ_le_L
                change f_div A j + f_div B k + f_div C ℓ ≤ 4 * (a + b + c) - 6 * D
                rw [hD_eq]
                dsimp [f_div, D_raw, Qj, Qk, Qℓ] at hdiv ⊢
                linarith
              -- Choose maximizing `j_opt, k_opt, ℓ_opt ∈ {2, 3, 5}`:
              have hex_opt : ∀ (V : Fin d → ℕ), (∀ i, 1 ≤ V i) →
                  let v : Fin d → ℝ := fun i ↦ Real.log (V i : ℝ) / Real.log Y
                  ∃ m : ℕ, 2 ≤ m ∧ m ≤ d ∧
                    max (max (v i1 + v i3 + v i5) (v i2 + v i5)) (v i4) ≤ f_div V m := by
                intro V hV1 v
                rcases fourier_sub_sum_le hd6 hlogY V hV1 with ⟨hm2, hm3, hm5⟩
                rcases max_cases (max (v i1 + v i3 + v i5) (v i2 + v i5)) (v i4) with
                  ⟨hmax1, _⟩ | ⟨hmax2, _⟩
                · rcases max_cases (v i1 + v i3 + v i5) (v i2 + v i5) with
                    ⟨hmax11, _⟩ | ⟨hmax12, _⟩
                  · exact ⟨2, by omega, by omega, by rw [hmax1, hmax11]; exact hm2⟩
                  · exact ⟨3, by omega, by omega, by rw [hmax1, hmax12]; exact hm3⟩
                · exact ⟨5, by omega, by omega, by rw [hmax2]; exact hm5⟩
              obtain ⟨j_opt, hj2, hjd, hj_le⟩ := hex_opt A (fun i ↦ (hadm.A_bounds i).1)
              obtain ⟨k_opt, hk2, hkd, hk_le⟩ := hex_opt B (fun i ↦ (hadm.B_bounds i).1)
              obtain ⟨ℓ_opt, hℓ2, hℓd, hℓ_le⟩ := hex_opt C (fun i ↦ (hadm.C_bounds i).1)
              have hfl := hfour_log hj2 hjd hk2 hkd hℓ2 hℓd
              linarith
          -- Apply `linear_program_bound`:
          have hLP : LinearProgramConstraints
              a (α i0) (α i1) (α i2) (α i3) (α i4) (α i5)
              b (β i0) (β i1) (β i2) (β i3) (β i4) (β i5)
              c (γ i0) (γ i1) (γ i2) (γ i3) (γ i4) (γ i5) D :=
            ⟨h6_1, h6_2a, h6_2b, h6_2c, h6_3a, h6_3b, h6_3c, h6_4,
             h6_5, h6_6a, h6_6b, h6_6c, h6_7ab, h6_7bc, h6_7ca,
             h6_8a, h6_8b, h6_8c, h6_9a, h6_9b, h6_9c, h6_10⟩
          have hD_le : D ≤ 3 / 5 := linear_program_bound hLP_nn hLP
          have hD_raw_le : D_raw ≤ 3 / 5 + 9 * ε₀ := by
            have : D_raw - 9 * ε₀ ≤ D := le_max_right 0 _
            linarith
          have hBd_rpow : (monomialCount d a₀ b₀ c₀ A B C : ℝ) ≤ Y ^ ((3 : ℝ) / 5 + 9 * ε₀) := by
            have hpos_Bd : (0 : ℝ) < monomialCount d a₀ b₀ c₀ A B C := by exact_mod_cast hBd_pos
            have hlog_le : Real.log (monomialCount d a₀ b₀ c₀ A B C : ℝ) ≤
                ((3 : ℝ) / 5 + 9 * ε₀) * Real.log Y :=
              (div_le_iff₀ hlogY).mp hD_raw_le
            calc (monomialCount d a₀ b₀ c₀ A B C : ℝ)
                = Real.exp (Real.log (monomialCount d a₀ b₀ c₀ A B C : ℝ)) :=
                  (Real.exp_log hpos_Bd).symm
              _ ≤ Real.exp (((3 : ℝ) / 5 + 9 * ε₀) * Real.log Y) :=
                  Real.exp_le_exp.mpr hlog_le
              _ = Y ^ ((3 : ℝ) / 5 + 9 * ε₀) := by
                  rw [Real.rpow_def_of_pos hY_pos, mul_comm]
          calc (abcStarCount μ Y : ℝ)
              ≤ C_red * Y ^ ε₀ * Y ^ ((3 : ℝ) / 5 + 9 * ε₀) :=
                hle_mon.trans (mul_le_mul_of_nonneg_left hBd_rpow (by positivity))
            _ = C_red * Y ^ ((3 : ℝ) / 5 + 10 * ε₀) := by
                rw [mul_assoc, ← Real.rpow_add hY_pos]; congr 2; ring
            _ ≤ C_star * Y ^ ((3 : ℝ) / 5 + 10 * ε₀) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hδ_pos : 0 < ε - 10 * ε₀ := by
    have : ε₀ ≤ ε / 24 := min_le_right _ _
    linarith
  obtain ⟨C, hC_pos, hC⟩ := abcCount_le_of_abcStarCount_bound hlam0 (by norm_num)
    (fun μ _ _ ↦ by positivity) hδ_pos hC_star_pos hstar_bd
  refine ⟨C, hC_pos, fun X hX1 ↦ ?_⟩
  exact (hC X hX1).trans_eq (by congr 2; ring)

end Papers.arxiv_2410_12234
