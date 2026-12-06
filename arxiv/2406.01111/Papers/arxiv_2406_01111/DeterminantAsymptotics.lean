module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, "On split families of Thue
   equations with linear recurrence sequences as factors", arXiv:2406.01111,
   https://arxiv.org/abs/2406.01111. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01111.CramerBounds

/-!
# Logarithmic Unit Entry Differences and Determinant Asymptotics

This module establishes the entry-wise logarithmic difference estimates (`eq:ld_ld-1approx`,
`eq:li-l1approx`) of Section 3.1 of Tobias Hilgart, *"On split families of Thue equations with
linear recurrence sequences as factors"* (`arXiv:2406.01111v1`):

1. **Last vs. penultimate row (`log_abs_eta_last_sub_penult_isLittleO`)**: for $c < d - 2$,
   $\log|\eta_c^{(d-1)}(n)| - \log|\eta_c^{(d-2)}(n)| =
   \frac{h_{d-1}}{g} (\delta_{d-1}/\gamma)^n + o(|\delta_{d-1}/\gamma|^n)$.
2. **Row $i$ vs. row $0$ (`log_abs_eta_penult_row_sub_zero_isBigO`)**: for $0 < i < d - 2$,
   $\log|\eta_{d-2}^{(i)}(n)| - \log|\eta_{d-2}^{(0)}(n)| = O((\gamma_{d-3}/\gamma)^n)$.
3. **Column $d - 2$ and column $d - 1$ differences (`log_abs_eta_penult_col_sub_zero_isBigTheta`,
   `log_abs_eta_last_sub_penult_col_isBigO`, `log_abs_eta_last_sub_penult_col_high_isBigTheta`)**:
   sharp $\Theta((\gamma_{d-3}/\gamma)^n)$ and $O((\gamma_{d-3}/\gamma)^n)$ asymptotics across
   rows $0 < i < d - 2$ and $i \in \{d - 2, d - 1\}$.
-/

@[expose] public section

open Filter Module NumberField NumberField.InfinitePlace NumberField.Units
open Polynomial TauCeti.GlobalNumberFields TauCeti.NumberField TauCeti.NumberField.Units
open scoped BigOperators NumberField

namespace Papers.arxiv_2406_01111

namespace SplitRecurrenceFamily

variable {d : ℕ} (F : SplitRecurrenceFamily d)

private lemma anteRoot_div_topRoot_lt_one : F.anteRoot / F.topRoot < 1 := by
  have hd := F.hd
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  rw [div_lt_one hγ_pos]
  exact F.γ_lt_of_lt_of_lt_sub_two (i := ⟨d - 3, by omega⟩) (j := ⟨d - 1, by omega⟩)
    (by simp; omega) (by simp; omega)

/-- **Equation (`eq:ld_ld-1approx`)**: for every $c < d - 2$,
$\log|\eta_c^{(d-1)}(n)| - \log|\eta_c^{(d-2)}(n)| =
\frac{h_{d-1}}{g} (\delta_{d-1} / \gamma)^n + o(|\delta_{d-1} / \gamma|^n)$. -/
theorem log_abs_eta_last_sub_penult_isLittleO (c : Fin d) (hc : c.1 < d - 2) :
    IsLittleOSeq
      (fun n ↦ (Real.log |F.eta n ⟨d - 1, by have := F.hd; omega⟩ c| -
          Real.log |F.eta n ⟨d - 2, by have := F.hd; omega⟩ c|) -
        (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n)
      (fun n ↦ (|F.δLast| / F.topRoot) ^ n) := by
  have hd := F.hd
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hg_ne : F.topCoeff ≠ 0 := F.topCoeff_ne_zero
  have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
  obtain ⟨eps1, heps1, happ1⟩ := F.approxRoot_last_twoTerm
  obtain ⟨eps2, heps2, happ2⟩ := F.approxRoot_penult_twoTerm
  have hGc_abs_O : IsBigOSeq (fun n ↦ (F.G c n : ℝ)) (fun n ↦ (F.γ c) ^ n) := by
    obtain ⟨_, ⟨hγ0, _, n₀, hn₀⟩ | ⟨hγc, _, _⟩⟩ := F.dominant c
    · refine ⟨1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
      dsimp only; rw [hn₀ n hn, Int.cast_zero, abs_zero]
      exact mul_nonneg zero_le_one (pow_nonneg (F.γ_nonneg c) n)
    · exact ((F.dominant c).abs_isBigTheta_and_one_le hγc).1.1
  obtain ⟨cG, hcG, nG, hnG⟩ := hGc_abs_O
  let rBase : ℝ := F.anteRoot / F.topRoot
  have hrBase_nonneg : 0 ≤ rBase :=
    div_nonneg (zero_le_one.trans F.one_le_anteRoot_and_one_lt_topRoot.1) hγ_pos.le
  have hrBase_sq_lt : rBase ^ 2 < |F.δLast| / F.topRoot := by
    dsimp [rBase]
    rw [div_pow, div_lt_div_iff₀ (pow_pos hγ_pos 2) hγ_pos]
    have hsq := F.sq_γAnte_lt_γ_mul_abs_δLast
    calc F.anteRoot ^ 2 * F.topRoot
        < (F.topRoot * |F.δLast|) * F.topRoot := mul_lt_mul_of_pos_right hsq hγ_pos
      _ = |F.δLast| * F.topRoot ^ 2 := by ring
  have hGc_O : IsBigOSeq (fun n ↦ (F.G c n : ℝ) / (F.topCoeff * F.topRoot ^ n))
      (fun n ↦ rBase ^ n) := by
    refine ⟨cG / |F.topCoeff|, by positivity, nG, fun n hn ↦ ?_⟩
    dsimp only
    have h1 := hnG n hn; dsimp only at h1
    have hγc_le : F.γ c ≤ F.anteRoot := by
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hc) with hlt | heq
      · exact (F.γ_lt_of_lt_of_lt_sub_two hlt (by omega)).le
      · have hceq : c = ⟨d - 3, by omega⟩ := Fin.ext heq
        rw [hceq]; rfl
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos, div_le_iff₀ (by positivity)]
    calc |(F.G c n : ℝ)| ≤ cG * (F.γ c) ^ n := h1
      _ ≤ cG * F.anteRoot ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.γ_nonneg c) hγc_le n) hcG.le
      _ = (cG / |F.topCoeff|) * rBase ^ n * (|F.topCoeff| * F.topRoot ^ n) := by
          dsimp [rBase]; rw [div_pow]; field_simp [(abs_pos.mpr hg_ne).ne']
  obtain ⟨cG', hcG', nG', hnG'⟩ := hGc_O
  -- Now prove the `IsLittleOSeq` bound for any `ε > 0`
  intro ε hε
  let M : ℝ := |F.hLast / F.topCoeff| + 1 + cG'
  have hM_pos : 0 < M := by positivity
  have hrBase_lt1 : rBase < 1 := F.anteRoot_div_topRoot_lt_one
  have hδ_div_lt1 : |F.δLast| / F.topRoot < 1 := by
    rw [div_lt_one hγ_pos]
    exact F.abs_δLast_lt_γAnte.trans
      (F.γ_lt_of_lt_of_lt_sub_two (i := ⟨d - 3, by omega⟩) (j := ⟨d - 1, by omega⟩)
        (by simp; omega) (by simp; omega))
  obtain ⟨n₁, hn₁⟩ := heps1 (min 1 (ε / 4)) (by positivity)
  obtain ⟨n₂, hn₂⟩ := heps2 (min 1 (ε / 4)) (by positivity)
  obtain ⟨n₃, hn₃⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * M) by positivity) hrBase_lt1
  obtain ⟨n₄, hn₄⟩ := isLittleOSeq_pow_of_lt (sq_nonneg rBase) hrBase_sq_lt
    (ε / (8 * M ^ 2)) (by positivity)
  refine ⟨max (max (max F.rootThreshold nG') (max n₁ n₂)) (max n₃ n₄), fun n hn ↦ ?_⟩
  dsimp only
  have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_nG : nG' ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_n2 : n₂ ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_n3 : n₃ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn_n4 : n₄ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  let gTerm : ℝ := (F.G c n : ℝ) / (F.topCoeff * F.topRoot ^ n)
  let x : ℝ := (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n + eps1 n - gTerm
  let y : ℝ := eps2 n - gTerm
  have hgTerm_le : |gTerm| ≤ cG' * rBase ^ n := hnG' n hn_nG
  have hδ_le_rBase : (|F.δLast| / F.topRoot) ^ n ≤ rBase ^ n := by
    refine pow_le_pow_left₀ (div_nonneg hδ_pos.le hγ_pos.le) ?_ n
    dsimp [rBase]
    exact div_le_div_of_nonneg_right F.abs_δLast_lt_γAnte.le hγ_pos.le
  have he1_le : |eps1 n| ≤ min 1 (ε / 4) * (|F.δLast| / F.topRoot) ^ n := by
    have h1 := hn₁ n hn_n1; dsimp only at h1
    rwa [abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n)] at h1
  have he2_le : |eps2 n| ≤ min 1 (ε / 4) * (|F.δLast| / F.topRoot) ^ n := by
    have h1 := hn₂ n hn_n2; dsimp only at h1
    rwa [abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n)] at h1
  have hx_rBase : |x| ≤ M * rBase ^ n := by
    have h1 := abs_add_le ((F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n + eps1 n) (-gTerm)
    have h2 := abs_add_le ((F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n) (eps1 n)
    rw [abs_neg] at h1
    rw [abs_mul, abs_pow, abs_div F.δLast F.topRoot, abs_of_pos hγ_pos] at h2
    have he1_1 : |eps1 n| ≤ 1 * rBase ^ n :=
      he1_le.trans (mul_le_mul (min_le_left _ _) hδ_le_rBase (by positivity) zero_le_one)
    have hterm1 : |F.hLast / F.topCoeff| * (|F.δLast| / F.topRoot) ^ n ≤
        |F.hLast / F.topCoeff| * rBase ^ n :=
      mul_le_mul_of_nonneg_left hδ_le_rBase (abs_nonneg _)
    dsimp [M]
    calc |x| ≤ |F.hLast / F.topCoeff| * (|F.δLast| / F.topRoot) ^ n + |eps1 n| + |gTerm| :=
          h1.trans (add_le_add_left h2 |gTerm|)
      _ ≤ |F.hLast / F.topCoeff| * rBase ^ n + 1 * rBase ^ n + cG' * rBase ^ n :=
          add_le_add (add_le_add hterm1 he1_1) hgTerm_le
      _ = (|F.hLast / F.topCoeff| + 1 + cG') * rBase ^ n := by ring
  have hy_rBase : |y| ≤ M * rBase ^ n := by
    have h1 := abs_add_le (eps2 n) (-gTerm)
    rw [abs_neg] at h1
    have he2_1 : |eps2 n| ≤ 1 * rBase ^ n :=
      he2_le.trans (mul_le_mul (min_le_left _ _) hδ_le_rBase (by positivity) zero_le_one)
    have hpow_nn : 0 ≤ rBase ^ n := pow_nonneg hrBase_nonneg n
    have hfirst_nn : 0 ≤ |F.hLast / F.topCoeff| * rBase ^ n :=
      mul_nonneg (abs_nonneg _) hpow_nn
    dsimp [M]
    calc |y| ≤ |eps2 n| + |gTerm| := h1
      _ ≤ 1 * rBase ^ n + cG' * rBase ^ n := add_le_add he2_1 hgTerm_le
      _ ≤ |F.hLast / F.topCoeff| * rBase ^ n + 1 * rBase ^ n + cG' * rBase ^ n := by
          linarith
      _ = (|F.hLast / F.topCoeff| + 1 + cG') * rBase ^ n := by ring
  have hrBase_pow_le : rBase ^ n ≤ 1 / (2 * M) :=
    (pow_le_pow_of_le_one hrBase_nonneg hrBase_lt1.le hn_n3).trans hn₃.le
  have hx_half : |x| ≤ 1 / 2 := by
    calc |x| ≤ M * rBase ^ n := hx_rBase
      _ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hrBase_pow_le hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hy_half : |y| ≤ 1 / 2 := by
    calc |y| ≤ M * rBase ^ n := hy_rBase
      _ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hrBase_pow_le hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have heta1 : F.eta n ⟨d - 1, by omega⟩ c = F.topCoeff * F.topRoot ^ n * (1 + x) := by
    rw [eta_def]; dsimp [x, gTerm]
    rw [happ1 n hn_rt]
    have hden : F.topCoeff * F.topRoot ^ n ≠ 0 := mul_ne_zero hg_ne (pow_pos hγ_pos n).ne'
    field_simp [hden]
    ring
  have heta2 : F.eta n ⟨d - 2, by omega⟩ c = F.topCoeff * F.topRoot ^ n * (1 + y) := by
    rw [eta_def]; dsimp [y, gTerm]
    rw [happ2 n hn_rt]
    have hden : F.topCoeff * F.topRoot ^ n ≠ 0 := mul_ne_zero hg_ne (pow_pos hγ_pos n).ne'
    field_simp [hden]
    ring
  have h1x_ne : |1 + x| ≠ 0 := by
    obtain ⟨hlo, _⟩ := abs_le.mp hx_half
    exact ne_of_gt (abs_pos.mpr (by linarith))
  have h1y_ne : |1 + y| ≠ 0 := by
    obtain ⟨hlo, _⟩ := abs_le.mp hy_half
    exact ne_of_gt (abs_pos.mpr (by linarith))
  have hgγ_ne : |F.topCoeff * F.topRoot ^ n| ≠ 0 :=
    abs_ne_zero.mpr (mul_ne_zero hg_ne (pow_pos hγ_pos n).ne')
  have hlog_diff : Real.log |F.eta n ⟨d - 1, by omega⟩ c| -
      Real.log |F.eta n ⟨d - 2, by omega⟩ c| = Real.log |1 + x| - Real.log |1 + y| := by
    rw [heta1, heta2,
      abs_mul (F.topCoeff * F.topRoot ^ n) (1 + x),
      abs_mul (F.topCoeff * F.topRoot ^ n) (1 + y),
      Real.log_mul hgγ_ne h1x_ne, Real.log_mul hgγ_ne h1y_ne]
    ring
  rw [hlog_diff]
  have htaylor := log_one_add_sub_log_one_add_le hx_half hy_half
  have hxy_diff : (x - y) - (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n =
      eps1 n - eps2 n := by
    dsimp [x, y]; ring
  have hsq_bound : 2 * (x ^ 2 + y ^ 2) ≤ (ε / 2) * (|F.δLast| / F.topRoot) ^ n := by
    have hxsq : x ^ 2 ≤ M ^ 2 * (rBase ^ 2) ^ n := by
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ (M * rBase ^ n) ^ 2 := by gcongr
        _ = M ^ 2 * (rBase ^ 2) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
    have hysq : y ^ 2 ≤ M ^ 2 * (rBase ^ 2) ^ n := by
      calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        _ ≤ (M * rBase ^ n) ^ 2 := by gcongr
        _ = M ^ 2 * (rBase ^ 2) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
    have hpow4 := hn₄ n hn_n4; dsimp only at hpow4
    rw [abs_of_nonneg (pow_nonneg (sq_nonneg rBase) n),
      abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n)] at hpow4
    calc 2 * (x ^ 2 + y ^ 2)
        ≤ 4 * M ^ 2 * (rBase ^ 2) ^ n := by linarith
      _ ≤ 4 * M ^ 2 * ((ε / (8 * M ^ 2)) * (|F.δLast| / F.topRoot) ^ n) := by gcongr
      _ = (ε / 2) * (|F.δLast| / F.topRoot) ^ n := by field_simp [hM_pos.ne']; ring
  have heps_diff : |eps1 n - eps2 n| ≤ (ε / 2) * (|F.δLast| / F.topRoot) ^ n := by
    have h1 := abs_sub (eps1 n) (eps2 n)
    have hm1 : min 1 (ε / 4) ≤ ε / 4 := min_le_right _ _
    have hpow_nn : 0 ≤ (|F.δLast| / F.topRoot) ^ n :=
      pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n
    nlinarith
  have htri : |(Real.log |1 + x| - Real.log |1 + y|) -
      (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n| ≤
      |(Real.log |1 + x| - Real.log |1 + y|) - (x - y)| + |eps1 n - eps2 n| := by
    have heq : (Real.log |1 + x| - Real.log |1 + y|) -
        (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n =
        ((Real.log |1 + x| - Real.log |1 + y|) - (x - y)) + (eps1 n - eps2 n) := by
      linarith [hxy_diff]
    rw [heq]
    exact abs_add_le _ _
  rw [abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n)]
  linarith

/-- **Equation (`eq:li-l1approx`), Case $j \le d - 3$**: for every $c < d - 2$,
$|\log|\eta_c^{(d-2)}(n)| - \log|\eta_0^{(d-2)}(n)|| = O((\gamma_{d-3}/\gamma)^n)$. -/
theorem log_abs_eta_penult_row_sub_zero_isBigO (c : Fin d) (hc : c.1 < d - 2) :
    IsBigOSeq
      (fun n ↦ Real.log |F.eta n ⟨d - 2, by have := F.hd; omega⟩ c| -
        Real.log |F.eta n ⟨d - 2, by have := F.hd; omega⟩ ⟨0, by have := F.hd; omega⟩|)
      (fun n ↦ (F.anteRoot / F.topRoot) ^ n) := by
  have hd := F.hd
  let iPen : Fin d := ⟨d - 2, by omega⟩
  let iZero : Fin d := ⟨0, by omega⟩
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hg_ne : F.topCoeff ≠ 0 := F.topCoeff_ne_zero
  obtain ⟨eps2, heps2, happ2⟩ := F.approxRoot_penult_twoTerm
  have hGc_abs_O : IsBigOSeq (fun n ↦ (F.G c n : ℝ)) (fun n ↦ (F.γ c) ^ n) := by
    obtain ⟨_, ⟨_, _, n₀, hn₀⟩ | ⟨hγc, _, _⟩⟩ := F.dominant c
    · refine ⟨1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
      dsimp only; rw [hn₀ n hn, Int.cast_zero, abs_zero]
      exact mul_nonneg zero_le_one (pow_nonneg (F.γ_nonneg c) n)
    · exact ((F.dominant c).abs_isBigTheta_and_one_le hγc).1.1
  have hG0_abs_O : IsBigOSeq (fun n ↦ (F.G iZero n : ℝ)) (fun n ↦ (F.γ iZero) ^ n) := by
    obtain ⟨_, ⟨_, _, n₀, hn₀⟩ | ⟨hγ0, _, _⟩⟩ := F.dominant iZero
    · refine ⟨1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
      dsimp only; rw [hn₀ n hn, Int.cast_zero, abs_zero]
      exact mul_nonneg zero_le_one (pow_nonneg (F.γ_nonneg iZero) n)
    · exact ((F.dominant iZero).abs_isBigTheta_and_one_le hγ0).1.1
  obtain ⟨cG, hcG, nG, hnG⟩ := hGc_abs_O
  obtain ⟨cG0, hcG0, nG0, hnG0⟩ := hG0_abs_O
  let rBase : ℝ := F.anteRoot / F.topRoot
  have hrBase_nonneg : 0 ≤ rBase :=
    div_nonneg (zero_le_one.trans F.one_le_anteRoot_and_one_lt_topRoot.1) hγ_pos.le
  have hrBase_lt1 : rBase < 1 := F.anteRoot_div_topRoot_lt_one
  have hδ_le_rBase : (|F.δLast| / F.topRoot) ≤ rBase :=
    div_le_div_of_nonneg_right F.abs_δLast_lt_γAnte.le hγ_pos.le
  let M : ℝ := 1 + (cG + cG0) / |F.topCoeff|
  have hM_pos : 0 < M := by positivity
  obtain ⟨n₁, hn₁⟩ := heps2 1 zero_lt_one
  obtain ⟨n₂, hn₂⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * M) by positivity) hrBase_lt1
  refine ⟨6 * M, by positivity, max (max (max F.rootThreshold nG) (max nG0 n₁)) n₂, fun n hn ↦ ?_⟩
  dsimp only
  have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_nG : nG ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_nG0 : nG0 ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_n1 : n₁ ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_n2 : n₂ ≤ n := le_of_max_le_right hn
  have hγc_le : F.γ c ≤ F.anteRoot := by
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hc) with hlt | heq
    · exact (F.γ_lt_of_lt_of_lt_sub_two hlt (by omega)).le
    · have hceq : c = ⟨d - 3, by omega⟩ := Fin.ext heq
      rw [hceq]; rfl
  have hγ0_le : F.γ iZero ≤ F.anteRoot :=
    (F.γ_lt_of_lt_of_lt_sub_two (i := iZero) (j := ⟨d - 3, by omega⟩)
      (by simp [iZero]; omega) (by simp [iZero]; omega)).le
  let xc : ℝ := eps2 n - (F.G c n : ℝ) / (F.topCoeff * F.topRoot ^ n)
  let x0 : ℝ := eps2 n - (F.G iZero n : ℝ) / (F.topCoeff * F.topRoot ^ n)
  have hxc_le : |xc| ≤ M * rBase ^ n := by
    have h1 := hn₁ n hn_n1; dsimp only at h1
    have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
    rw [abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n), one_mul] at h1
    have h2 := hnG n hn_nG; dsimp only at h2
    have h3 := abs_sub (eps2 n) ((F.G c n : ℝ) / (F.topCoeff * F.topRoot ^ n))
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos] at h3
    have hGc_div : |(F.G c n : ℝ)| / (|F.topCoeff| * F.topRoot ^ n) ≤
        (cG / |F.topCoeff|) * rBase ^ n := by
      rw [div_le_iff₀ (by positivity)]
      calc |(F.G c n : ℝ)| ≤ cG * (F.γ c) ^ n := h2
        _ ≤ cG * F.anteRoot ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.γ_nonneg c) hγc_le n) hcG.le
        _ = (cG / |F.topCoeff|) * rBase ^ n * (|F.topCoeff| * F.topRoot ^ n) := by
            dsimp [rBase]; rw [div_pow]; field_simp [(abs_pos.mpr hg_ne).ne']
    have heps_rBase : (|F.δLast| / F.topRoot) ^ n ≤ rBase ^ n :=
      pow_le_pow_left₀ (div_nonneg hδ_pos.le hγ_pos.le) hδ_le_rBase n
    dsimp [M]
    have hpow_nn : 0 ≤ rBase ^ n := pow_nonneg hrBase_nonneg n
    have hc0_nn : 0 ≤ (cG0 / |F.topCoeff|) * rBase ^ n := by positivity
    calc |xc| ≤ |eps2 n| + |(F.G c n : ℝ)| / (|F.topCoeff| * F.topRoot ^ n) := h3
      _ ≤ (|F.δLast| / F.topRoot) ^ n + (cG / |F.topCoeff|) * rBase ^ n := add_le_add h1 hGc_div
      _ ≤ rBase ^ n + (cG / |F.topCoeff|) * rBase ^ n := add_le_add heps_rBase le_rfl
      _ ≤ (1 + (cG + cG0) / |F.topCoeff|) * rBase ^ n := by
          linarith [show (1 + (cG + cG0) / |F.topCoeff|) * rBase ^ n =
            rBase ^ n + (cG / |F.topCoeff|) * rBase ^ n +
            (cG0 / |F.topCoeff|) * rBase ^ n by ring]
  have hx0_le : |x0| ≤ M * rBase ^ n := by
    have h1 := hn₁ n hn_n1; dsimp only at h1
    have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
    rw [abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n), one_mul] at h1
    have h2 := hnG0 n hn_nG0; dsimp only at h2
    have h3 := abs_sub (eps2 n) ((F.G iZero n : ℝ) / (F.topCoeff * F.topRoot ^ n))
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos] at h3
    have hG0_div : |(F.G iZero n : ℝ)| / (|F.topCoeff| * F.topRoot ^ n) ≤
        (cG0 / |F.topCoeff|) * rBase ^ n := by
      rw [div_le_iff₀ (by positivity)]
      calc |(F.G iZero n : ℝ)| ≤ cG0 * (F.γ iZero) ^ n := h2
        _ ≤ cG0 * F.anteRoot ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.γ_nonneg iZero) hγ0_le n) hcG0.le
        _ = (cG0 / |F.topCoeff|) * rBase ^ n * (|F.topCoeff| * F.topRoot ^ n) := by
            dsimp [rBase]; rw [div_pow]; field_simp [(abs_pos.mpr hg_ne).ne']
    have heps_rBase : (|F.δLast| / F.topRoot) ^ n ≤ rBase ^ n :=
      pow_le_pow_left₀ (div_nonneg hδ_pos.le hγ_pos.le) hδ_le_rBase n
    dsimp [M]
    have hpow_nn : 0 ≤ rBase ^ n := pow_nonneg hrBase_nonneg n
    have hc_nn : 0 ≤ (cG / |F.topCoeff|) * rBase ^ n := by positivity
    calc |x0| ≤ |eps2 n| + |(F.G iZero n : ℝ)| / (|F.topCoeff| * F.topRoot ^ n) := h3
      _ ≤ (|F.δLast| / F.topRoot) ^ n + (cG0 / |F.topCoeff|) * rBase ^ n := add_le_add h1 hG0_div
      _ ≤ rBase ^ n + (cG0 / |F.topCoeff|) * rBase ^ n := add_le_add heps_rBase le_rfl
      _ ≤ (1 + (cG + cG0) / |F.topCoeff|) * rBase ^ n := by
          linarith [show (1 + (cG + cG0) / |F.topCoeff|) * rBase ^ n =
            rBase ^ n + (cG0 / |F.topCoeff|) * rBase ^ n +
            (cG / |F.topCoeff|) * rBase ^ n by ring]
  have hrBase_pow_le : rBase ^ n ≤ 1 / (2 * M) :=
    (pow_le_pow_of_le_one hrBase_nonneg hrBase_lt1.le hn_n2).trans hn₂.le
  have hxc_half : |xc| ≤ 1 / 2 := by
    calc |xc| ≤ M * rBase ^ n := hxc_le
      _ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hrBase_pow_le hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hx0_half : |x0| ≤ 1 / 2 := by
    calc |x0| ≤ M * rBase ^ n := hx0_le
      _ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hrBase_pow_le hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hetac : F.eta n iPen c = F.topCoeff * F.topRoot ^ n * (1 + xc) := by
    rw [eta_def]; dsimp [xc]; rw [happ2 n hn_rt]
    have hden : F.topCoeff * F.topRoot ^ n ≠ 0 := mul_ne_zero hg_ne (pow_pos hγ_pos n).ne'
    field_simp [hden]; ring
  have heta0_eq : F.eta n iPen iZero = F.topCoeff * F.topRoot ^ n * (1 + x0) := by
    rw [eta_def]; dsimp [x0]; rw [happ2 n hn_rt]
    have hden : F.topCoeff * F.topRoot ^ n ≠ 0 := mul_ne_zero hg_ne (pow_pos hγ_pos n).ne'
    field_simp [hden]; ring
  have h1xc_ne : |1 + xc| ≠ 0 := by
    obtain ⟨hlo, _⟩ := abs_le.mp hxc_half
    exact ne_of_gt (abs_pos.mpr (by linarith))
  have h1x0_ne : |1 + x0| ≠ 0 := by
    obtain ⟨hlo, _⟩ := abs_le.mp hx0_half
    exact ne_of_gt (abs_pos.mpr (by linarith))
  have hgγ_ne : |F.topCoeff * F.topRoot ^ n| ≠ 0 :=
    abs_ne_zero.mpr (mul_ne_zero hg_ne (pow_pos hγ_pos n).ne')
  have hlog_eq : Real.log |F.eta n iPen c| - Real.log |F.eta n iPen iZero| =
      Real.log |1 + xc| - Real.log |1 + x0| := by
    rw [hetac, heta0_eq,
      abs_mul (F.topCoeff * F.topRoot ^ n) (1 + xc),
      abs_mul (F.topCoeff * F.topRoot ^ n) (1 + x0),
      Real.log_mul hgγ_ne h1xc_ne, Real.log_mul hgγ_ne h1x0_ne]
    ring
  rw [hlog_eq]
  have htaylor := log_one_add_sub_log_one_add_le hxc_half hx0_half
  have hxc_sq : xc ^ 2 ≤ 1 * |xc| := by
    calc xc ^ 2 = |xc| * |xc| := by rw [← sq, sq_abs]
      _ ≤ 1 * |xc| := mul_le_mul_of_nonneg_right (hxc_half.trans (by norm_num)) (abs_nonneg _)
  have hx0_sq : x0 ^ 2 ≤ 1 * |x0| := by
    calc x0 ^ 2 = |x0| * |x0| := by rw [← sq, sq_abs]
      _ ≤ 1 * |x0| := mul_le_mul_of_nonneg_right (hx0_half.trans (by norm_num)) (abs_nonneg _)
  have hdiff : |(Real.log |1 + xc| - Real.log |1 + x0|) - (xc - x0)| ≤
      2 * (xc ^ 2 + x0 ^ 2) := htaylor
  have hsub : |xc - x0| ≤ |xc| + |x0| := abs_sub _ _
  dsimp [rBase] at hxc_le hx0_le
  have htri : |Real.log (|1 + xc|) - Real.log (|1 + x0|)| ≤
      |(Real.log (|1 + xc|) - Real.log (|1 + x0|)) - (xc - x0)| + |xc - x0| := by
    simpa using abs_add_le ((Real.log (|1 + xc|) - Real.log (|1 + x0|)) - (xc - x0)) (xc - x0)
  calc |Real.log (|1 + xc|) - Real.log (|1 + x0|)|
      ≤ 2 * (xc ^ 2 + x0 ^ 2) + (|xc| + |x0|) := (add_le_add hdiff hsub).trans' htri
    _ ≤ 2 * (1 * |xc| + 1 * |x0|) + (|xc| + |x0|) := by linarith
    _ = 3 * |xc| + 3 * |x0| := by ring
    _ ≤ 3 * (M * (F.anteRoot / F.topRoot) ^ n) + 3 * (M * (F.anteRoot / F.topRoot) ^ n) := by
        linarith
    _ = 6 * M * (F.anteRoot / F.topRoot) ^ n := by ring

/-- **Equation (`eq:li-l1approx`), Case $j \in \{d - 2, d - 1\}$**: for $1 \le i \le d - 3$,
$|\log|\eta_{d-2}^{(i)}(n)| - \log|\eta_{d-2}^{(0)}(n)|| = \Theta((\gamma_i / \gamma)^n)$. -/
theorem log_abs_eta_penult_col_sub_zero_isBigTheta {i : Fin d} (hi0 : 0 < i.1) (hid : i.1 ≤ d - 3) :
    IsBigThetaSeq
      (fun n ↦ Real.log |F.eta n i ⟨d - 2, by have := F.hd; omega⟩| -
        Real.log |F.eta n ⟨0, by have := F.hd; omega⟩ ⟨d - 2, by have := F.hd; omega⟩|)
      (fun n ↦ (F.γ i / F.topRoot) ^ n) := by
  have hd := F.hd
  let iPen : Fin d := ⟨d - 2, by omega⟩
  let iZero : Fin d := ⟨0, by omega⟩
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hg_ne : F.topCoeff ≠ 0 := F.topCoeff_ne_zero
  have hγi_pos : 0 < F.γ i :=
    lt_of_le_of_lt (F.γ_nonneg iZero)
      (F.γ_lt_of_lt_of_lt_sub_two (i := iZero) (j := i) hi0 (by dsimp [iZero]; omega))
  have hγi_ge1 : 1 ≤ F.γ i :=
    (IsSimpleDominantRecurrence.abs_isBigTheta_and_one_le (F.dominant i) hγi_pos).2
  have hgi_ne : F.g i ≠ 0 := by
    obtain ⟨_, ⟨hγ0, _⟩ | ⟨_, hgi, _⟩⟩ := F.dominant i
    · rw [hγ0] at hγi_pos; exact absurd hγi_pos (lt_irrefl 0)
    · exact hgi
  have hγi_lt_γ : F.γ i < F.topRoot :=
    F.γ_lt_of_lt_of_lt_sub_two (i := i) (j := ⟨d - 1, by omega⟩)
      (by change i.1 < d - 1; omega) (by omega)
  let rBase : ℝ := F.γ i / F.topRoot
  have hrBase_pos : 0 < rBase := div_pos hγi_pos hγ_pos
  have hrBase_lt1 : rBase < 1 := (div_lt_one hγ_pos).mpr hγi_lt_γ
  -- Show `α^{(i)}(n) / (g γ^n) = (g_i / g) (γ_i / γ)^n + o((γ_i / γ)^n)`
  -- and `α^{(0)}(n) / (g γ^n) = o((γ_i / γ)^n)` and `G_{d-2}(n) / (g γ^n) = 1 + o((γ_i / γ)^n)`
  obtain ⟨rαi, ⟨cri, hcri, nri, hnri⟩, happroxi⟩ := F.lem_rootapprox i
  obtain ⟨cDi, hcDi, nDi, hnDi⟩ := F.abs_diffProd_isBigOmega i
  obtain ⟨rα0, ⟨cr0, hcr0, nr0, hnr0⟩, happrox0⟩ := F.lem_rootapprox iZero
  obtain ⟨cD0, hcD0, nD0, hnD0⟩ := F.abs_diffProd_isBigOmega iZero
  obtain ⟨_, ⟨hγ0', _⟩ | ⟨_, _, ρG, hρG0, hρGγ, hremG⟩⟩ := F.dominant i
  · rw [hγ0'] at hγi_pos; exact absurd hγi_pos (lt_irrefl 0)
  obtain ⟨_, _, _, _, hpen_cases⟩ := F.twoTermPenult
  have ⟨ρPen, hρPen0, hρPenδ, hremPen⟩ : ∃ ρPen, 0 ≤ ρPen ∧ ρPen < F.topRoot ∧
      IsBigOSeq (fun n ↦ (F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n) (fun n ↦ ρPen ^ n) := by
    rcases hpen_cases with ⟨_, _, n₀, hn₀⟩ | ⟨_, hhp0, ρ₂, hρ₂0, hρ₂δ, hrem₂⟩
    · refine ⟨0, le_rfl, hγ_pos, 1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
      dsimp only
      have heq : (F.G iPen n : ℝ) = F.topCoeff * F.topRoot ^ n := by
        simpa [iPen, topCoeff_def, topRoot_def, F.g_penult_eq_last, F.γ_penult_eq_last]
          using hn₀ n hn
      rw [heq, sub_self, abs_zero]
      exact mul_nonneg zero_le_one (pow_nonneg le_rfl n)
    · refine ⟨|F.δPenult|, abs_nonneg _, F.abs_δPenult_lt_abs_δLast.trans
        (F.abs_δLast_lt_γAnte.trans (F.γ_lt_of_lt_of_lt_sub_two
          (i := ⟨d - 3, by omega⟩) (j := ⟨d - 1, by omega⟩) (by simp; omega) (by simp; omega))), ?_⟩
      have hsplit : (fun n ↦ (F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n) =
          fun n ↦ ((F.G iPen n : ℝ) - F.g iPen * F.γ iPen ^ n - F.hPenult * F.δPenult ^ n) +
            F.hPenult * F.δPenult ^ n := by
        ext n
        simp only [iPen, topCoeff_def, topRoot_def, F.g_penult_eq_last, F.γ_penult_eq_last]
        ring
      rw [hsplit]
      refine IsBigOSeq.add ?_ ?_
      · obtain ⟨c, hc, n₁, hn₁⟩ := hrem₂
        exact ⟨c, hc, n₁, fun n hn ↦ (hn₁ n hn).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₂0 hρ₂δ.le n) hc.le)⟩
      · refine ⟨|F.hPenult|, abs_pos.mpr hhp0, 0, fun n _ ↦ ?_⟩
        dsimp only; rw [abs_mul, abs_pow]
  -- Construct `IsLittleOSeq` on the error `(diff - (-g_i / g) * rBase^n)`
  let mainCoeff : ℝ := -F.g i / F.topCoeff
  have hmain_pos : 0 < |mainCoeff| := abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr hgi_ne) hg_ne)
  have hmain_isBigTheta : IsBigThetaSeq (fun n ↦ mainCoeff * rBase ^ n) (fun n ↦ rBase ^ n) := by
    refine ⟨⟨|mainCoeff|, hmain_pos, 0, fun n _ ↦ ?_⟩, ⟨|mainCoeff|, hmain_pos, 0, fun n _ ↦ ?_⟩⟩
    · dsimp only; rw [abs_mul, abs_of_nonneg (pow_nonneg hrBase_pos.le n)]
    · dsimp only; rw [abs_mul, abs_of_nonneg (pow_nonneg hrBase_pos.le n)]
  have herr_littleO : IsLittleOSeq
      (fun n ↦ (Real.log |F.eta n i iPen| - Real.log |F.eta n iZero iPen|) -
        mainCoeff * rBase ^ n)
      (fun n ↦ rBase ^ n) := by
    intro ε hε
    let ε₁ := min (|mainCoeff| / 2) (ε / 2)
    have hε₁_pos : 0 < ε₁ := by positivity
    -- Bound each term by `o(rBase^n)`
    obtain ⟨cGi, hcGi, nGi, hnGi⟩ := hremG
    obtain ⟨cPen, hcPen, nPen, hnPen⟩ := hremPen
    obtain ⟨n_ρG, hn_ρG⟩ := isLittleOSeq_pow_of_lt (div_nonneg hρG0 hγ_pos.le)
      (div_lt_div_of_pos_right hρGγ hγ_pos) (ε₁ * |F.topCoeff| / (6 * cGi)) (by positivity)
    have hγe_i_gt : F.topRoot < F.gammaEps i := F.topRoot_lt_gammaEps i
    have hγe_i_pos : 0 < F.gammaEps i := F.gammaEps_pos i
    have hinv_γei_lt : (F.topRoot * F.gammaEps i)⁻¹ < rBase := by
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      calc (1 : ℝ) ≤ F.γ i := hγi_ge1
        _ = (F.γ i / F.topRoot) * F.topRoot := (div_mul_cancel₀ _ hγ_pos.ne').symm
        _ < rBase * F.gammaEps i := mul_lt_mul_of_pos_left hγe_i_gt hrBase_pos
        _ ≤ rBase * (F.topRoot * F.gammaEps i) := by
            have hγ1 : 1 ≤ F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2.le
            have hmul1 : F.gammaEps i ≤ F.topRoot * F.gammaEps i :=
              le_mul_of_one_le_left hγe_i_pos.le hγ1
            exact mul_le_mul_of_nonneg_left hmul1 hrBase_pos.le
    obtain ⟨n_ai, hn_ai⟩ := isLittleOSeq_pow_of_lt (by positivity) hinv_γei_lt
      (ε₁ * cDi * |F.topCoeff| / 12) (by positivity)
    obtain ⟨n_ri, hn_ri⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / cri by positivity)
      ((inv_lt_one₀ hγe_i_pos).mpr (F.one_lt_gammaEps i))
    have hγe_0_gt : F.topRoot < F.gammaEps iZero := F.topRoot_lt_gammaEps iZero
    have hγe_0_pos : 0 < F.gammaEps iZero := F.gammaEps_pos iZero
    have hinv_γe0_lt : (F.topRoot * F.gammaEps iZero)⁻¹ < rBase := by
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      calc (1 : ℝ) ≤ F.γ i := hγi_ge1
        _ = (F.γ i / F.topRoot) * F.topRoot := (div_mul_cancel₀ _ hγ_pos.ne').symm
        _ < rBase * F.gammaEps iZero := mul_lt_mul_of_pos_left hγe_0_gt hrBase_pos
        _ ≤ rBase * (F.topRoot * F.gammaEps iZero) := by
            have hγ1 : 1 ≤ F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2.le
            have hmul1 : F.gammaEps iZero ≤ F.topRoot * F.gammaEps iZero :=
              le_mul_of_one_le_left hγe_0_pos.le hγ1
            exact mul_le_mul_of_nonneg_left hmul1 hrBase_pos.le
    obtain ⟨n_a0, hn_a0⟩ := isLittleOSeq_pow_of_lt (by positivity) hinv_γe0_lt
      (ε₁ * cD0 * |F.topCoeff| / 12) (by positivity)
    obtain ⟨n_r0, hn_r0⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / cr0 by positivity)
      ((inv_lt_one₀ hγe_0_pos).mpr (F.one_lt_gammaEps iZero))
    -- Also bound `G_0(n) / (g γ^n)` and `G_{d-2}(n) - g γ^n`
    have hG0_littleO : IsLittleOSeq (fun n ↦ (F.G iZero n : ℝ) / (F.topCoeff * F.topRoot ^ n))
        (fun n ↦ rBase ^ n) := by
      obtain ⟨_, ⟨_, _, n0_zero, hn0_zero⟩ | ⟨hγ0_pos, _, _, _, _, _⟩⟩ := F.dominant iZero
      · refine fun δ _ ↦ ⟨n0_zero, fun n hn ↦ ?_⟩
        dsimp only
        rw [hn0_zero n hn]
        simp only [Int.cast_zero, zero_div, abs_zero]
        positivity
      · obtain ⟨c0, hc0, n0_O, hn0_O⟩ :=
          (IsSimpleDominantRecurrence.abs_isBigTheta_and_one_le (F.dominant iZero) hγ0_pos).1.1
        have hγ0_lt : F.γ iZero / F.topRoot < rBase :=
          div_lt_div_of_pos_right
            (F.γ_lt_of_lt_of_lt_sub_two (i := iZero) (j := i) hi0 (by dsimp [iZero]; omega)) hγ_pos
        intro δ hδ
        obtain ⟨n_0, hn_0⟩ := isLittleOSeq_pow_of_lt
          (div_nonneg (F.γ_nonneg iZero) hγ_pos.le) hγ0_lt (δ * |F.topCoeff| / c0) (by positivity)
        refine ⟨max n0_O n_0, fun n hn ↦ ?_⟩
        dsimp only
        have h1 := hn0_O n (le_of_max_le_left hn); dsimp only at h1
        have h2 := hn_0 n (le_of_max_le_right hn); dsimp only at h2
        rw [abs_of_nonneg (pow_nonneg (div_nonneg (F.γ_nonneg iZero) hγ_pos.le) n),
          abs_of_nonneg (pow_nonneg hrBase_pos.le n)] at h2
        rw [abs_of_nonneg (pow_nonneg hrBase_pos.le n)]
        rw [abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos, div_le_iff₀ (by positivity)]
        calc |(F.G iZero n : ℝ)| ≤ c0 * (F.γ iZero) ^ n := h1
          _ = c0 * F.topRoot ^ n * (F.γ iZero / F.topRoot) ^ n := by
              rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hγ_pos n).ne']
          _ ≤ c0 * F.topRoot ^ n * ((δ * |F.topCoeff| / c0) * rBase ^ n) := by gcongr
          _ = δ * rBase ^ n * (|F.topCoeff| * F.topRoot ^ n) := by field_simp [hc0.ne']
    obtain ⟨n_G0, hn_G0⟩ := hG0_littleO (ε₁ / 6) (by positivity)
    -- Bound `(G_{d-2}(n) - g γ^n) / (g γ^n) = o(1)`
    have hPen_err_littleO : IsLittleOSeq
        (fun n ↦ ((F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n) / (F.topCoeff * F.topRoot ^ n))
        (fun _ ↦ 1) := by
      have hρPen_lt1 : ρPen / F.topRoot < 1 := (div_lt_one hγ_pos).mpr hρPenδ
      intro δ hδ
      obtain ⟨n_p, hn_p⟩ := exists_pow_lt_of_lt_one
        (show (0 : ℝ) < δ * |F.topCoeff| / cPen by positivity) hρPen_lt1
      refine ⟨max nPen n_p, fun n hn ↦ ?_⟩
      dsimp only
      have h1 := hnPen n (le_of_max_le_left hn); dsimp only at h1
      have hpow_le : (ρPen / F.topRoot) ^ n ≤ δ * |F.topCoeff| / cPen :=
        (pow_le_pow_of_le_one (div_nonneg hρPen0 hγ_pos.le) hρPen_lt1.le
          (le_of_max_le_right hn)).trans hn_p.le
      rw [abs_one, mul_one, abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos,
        div_le_iff₀ (by positivity)]
      calc |(F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n| ≤ cPen * ρPen ^ n := h1
        _ = cPen * F.topRoot ^ n * (ρPen / F.topRoot) ^ n := by
            rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hγ_pos n).ne']
        _ ≤ cPen * F.topRoot ^ n * (δ * |F.topCoeff| / cPen) := by gcongr
        _ = δ * (|F.topCoeff| * F.topRoot ^ n) := by field_simp [hcPen.ne']
    obtain ⟨n_Pen, hn_Pen⟩ := hPen_err_littleO (min (1 / 4) (ε₁ / (32 * (|mainCoeff| + 1))))
      (by positivity)
    let M₁ : ℝ := 2 * (|mainCoeff| + 1)
    have hM₁_pos : 0 < M₁ := by positivity
    obtain ⟨n_small, hn_small⟩ :=
      exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * M₁) by positivity) hrBase_lt1
    have hrBase_sq_lt : rBase ^ 2 < rBase := by
      calc rBase ^ 2 = rBase * rBase := sq rBase
        _ < rBase * 1 := mul_lt_mul_of_pos_left hrBase_lt1 hrBase_pos
        _ = rBase := mul_one rBase
    obtain ⟨n_sq, hn_sq⟩ := isLittleOSeq_pow_of_lt (sq_nonneg rBase)
      hrBase_sq_lt (ε₁ / (64 * M₁ ^ 2)) (by positivity)
    refine ⟨max (max (max F.rootThreshold nGi) (max (max nDi (max nri n_ri)) (max n_ρG n_ai)))
        (max (max (max nD0 nr0) (max n_a0 n_r0)) (max (max n_G0 n_Pen) (max n_small n_sq))),
      fun n hn ↦ ?_⟩
    dsimp only
    have hL := le_of_max_le_left hn
    have hR := le_of_max_le_right hn
    have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
    have hn_nGi : nGi ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
    have hn_nDi : nDi ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL))
    have hn_nri : nri ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)))
    have hn_nri' : n_ri ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)))
    have hn_nρG : n_ρG ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
    have hn_nai : n_ai ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
    have hn_nD0 : nD0 ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR))
    have hn_nr0 : nr0 ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR))
    have hn_na0 : n_a0 ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR))
    have hn_nr0' : n_r0 ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR))
    have hn_nG0 : n_G0 ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR))
    have hn_nPen : n_Pen ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR))
    have hn_nsm : n_small ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
    have hn_nsq : n_sq ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
    -- Write `η_{d-2}^{(i)}(n) = -g γ^n (1 + δPen) (1 + ui)` and
    -- `η_{d-2}^{(0)}(n) = -g γ^n (1 + δPen) (1 + u0)`
    let δPen : ℝ := ((F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n) / (F.topCoeff * F.topRoot ^ n)
    let aiTerm : ℝ := F.approxRoot n i / (F.topCoeff * F.topRoot ^ n)
    let a0Term : ℝ := F.approxRoot n iZero / (F.topCoeff * F.topRoot ^ n)
    let ui : ℝ := -aiTerm / (1 + δPen)
    let u0 : ℝ := -a0Term / (1 + δPen)
    have hδPen_le : |δPen| ≤ min (1 / 4) (ε₁ / (32 * (|mainCoeff| + 1))) := by
      have h1 := hn_Pen n hn_nPen; dsimp only at h1
      rwa [abs_one, mul_one] at h1
    have hδPen_quarter : |δPen| ≤ 1 / 4 := hδPen_le.trans (min_le_left _ _)
    have h1δ_ge : 3 / 4 ≤ |1 + δPen| := by
      obtain ⟨hlo, _⟩ := abs_le.mp hδPen_quarter
      have hpos : 0 < 1 + δPen := by linarith
      rw [abs_of_pos hpos]; linarith
    have h1δ_ne : 1 + δPen ≠ 0 := by
      intro h; rw [h, abs_zero] at h1δ_ge; linarith
    have hai_err : |aiTerm + mainCoeff * rBase ^ n| ≤ (ε₁ / 3) * rBase ^ n := by
      have hG1 := hnGi n hn_nGi; dsimp only at hG1
      have hp1 := hn_ρG n hn_nρG; dsimp only at hp1
      rw [abs_of_nonneg (pow_nonneg (div_nonneg hρG0 hγ_pos.le) n),
        abs_of_nonneg (pow_nonneg hrBase_pos.le n)] at hp1
      have hG_part : |((F.G i n : ℝ) - F.g i * (F.γ i) ^ n) / (F.topCoeff * F.topRoot ^ n)| ≤
          (ε₁ / 6) * rBase ^ n := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos, div_le_iff₀ (by positivity)]
        calc |(F.G i n : ℝ) - F.g i * (F.γ i) ^ n| ≤ cGi * ρG ^ n := hG1
          _ = cGi * F.topRoot ^ n * (ρG / F.topRoot) ^ n := by
              rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hγ_pos n).ne']
          _ ≤ cGi * F.topRoot ^ n * ((ε₁ * |F.topCoeff| / (6 * cGi)) * rBase ^ n) := by gcongr
          _ = (ε₁ / 6) * rBase ^ n * (|F.topCoeff| * F.topRoot ^ n) := by
              field_simp [hcGi.ne']
      have hri_1 : |rαi n| ≤ 1 := by
        have h1 := hnri n hn_nri; dsimp only at h1
        have h2 : ((F.gammaEps i)⁻¹) ^ n ≤ 1 / cri :=
          (pow_le_pow_of_le_one (inv_nonneg.mpr hγe_i_pos.le)
            ((inv_lt_one₀ hγe_i_pos).mpr (F.one_lt_gammaEps i)).le hn_nri').trans hn_ri.le
        calc |rαi n| ≤ cri * ((F.gammaEps i)⁻¹) ^ n := h1
          _ ≤ cri * (1 / cri) := mul_le_mul_of_nonneg_left h2 hcri.le
          _ = 1 := mul_one_div_cancel hcri.ne'
      have hDi_ge : cDi * (F.gammaEps i) ^ n ≤ |(F.diffProd i n : ℝ)| := by
        have := hnDi n hn_nDi; simpa using this
      have hDi_pos : 0 < |(F.diffProd i n : ℝ)| :=
        lt_of_lt_of_le (mul_pos hcDi (pow_pos hγe_i_pos n)) hDi_ge
      have hp2 := hn_ai n hn_nai; dsimp only at hp2
      rw [abs_of_nonneg (pow_nonneg (by positivity) n),
        abs_of_nonneg (pow_nonneg hrBase_pos.le n)] at hp2
      have ha_part : |(F.approxRoot n i - (F.G i n : ℝ)) / (F.topCoeff * F.topRoot ^ n)| ≤
          (ε₁ / 6) * rBase ^ n := by
        have heq : F.approxRoot n i - (F.G i n : ℝ) = (1 + rαi n) / (F.diffProd i n : ℝ) := by
          rw [happroxi n hn_rt]; ring
        have hnum : |1 + rαi n| ≤ 2 := by
          have := abs_add_le (1 : ℝ) (rαi n); rw [abs_one] at this; linarith
        rw [heq, abs_div, abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos]
        calc |1 + rαi n| / |(F.diffProd i n : ℝ)| / (|F.topCoeff| * F.topRoot ^ n)
            ≤ 2 / (cDi * (F.gammaEps i) ^ n) / (|F.topCoeff| * F.topRoot ^ n) := by gcongr
          _ = (2 / (cDi * |F.topCoeff|)) * ((F.topRoot * F.gammaEps i)⁻¹) ^ n := by
              rw [inv_pow, mul_pow]; field_simp [hcDi.ne', (abs_pos.mpr hg_ne).ne']
          _ ≤ (2 / (cDi * |F.topCoeff|)) * ((ε₁ * cDi * |F.topCoeff| / 12) * rBase ^ n) := by
              gcongr
          _ = (ε₁ / 6) * rBase ^ n := by
              field_simp [hcDi.ne', (abs_pos.mpr hg_ne).ne']; ring
      have hid : aiTerm + mainCoeff * rBase ^ n =
          ((F.G i n : ℝ) - F.g i * (F.γ i) ^ n) / (F.topCoeff * F.topRoot ^ n) +
          (F.approxRoot n i - (F.G i n : ℝ)) / (F.topCoeff * F.topRoot ^ n) := by
        dsimp [aiTerm, mainCoeff, rBase]
        rw [div_pow]
        field_simp [hg_ne, (pow_pos hγ_pos n).ne']
        ring
      rw [hid]
      have htri := abs_add_le
        (((F.G i n : ℝ) - F.g i * (F.γ i) ^ n) / (F.topCoeff * F.topRoot ^ n))
        ((F.approxRoot n i - (F.G i n : ℝ)) / (F.topCoeff * F.topRoot ^ n))
      linarith
    have ha0_err : |a0Term| ≤ (ε₁ / 3) * rBase ^ n := by
      have hG0 := hn_G0 n hn_nG0; dsimp only at hG0
      rw [abs_of_nonneg (pow_nonneg hrBase_pos.le n)] at hG0
      have hr0_1 : |rα0 n| ≤ 1 := by
        have h1 := hnr0 n hn_nr0; dsimp only at h1
        have h2 : ((F.gammaEps iZero)⁻¹) ^ n ≤ 1 / cr0 :=
          (pow_le_pow_of_le_one (inv_nonneg.mpr hγe_0_pos.le)
            ((inv_lt_one₀ hγe_0_pos).mpr (F.one_lt_gammaEps iZero)).le hn_nr0').trans hn_r0.le
        calc |rα0 n| ≤ cr0 * ((F.gammaEps iZero)⁻¹) ^ n := h1
          _ ≤ cr0 * (1 / cr0) := mul_le_mul_of_nonneg_left h2 hcr0.le
          _ = 1 := mul_one_div_cancel hcr0.ne'
      have hD0_ge : cD0 * (F.gammaEps iZero) ^ n ≤ |(F.diffProd iZero n : ℝ)| := by
        have := hnD0 n hn_nD0; simpa using this
      have hD0_pos : 0 < |(F.diffProd iZero n : ℝ)| :=
        lt_of_lt_of_le (mul_pos hcD0 (pow_pos hγe_0_pos n)) hD0_ge
      have hp2 := hn_a0 n hn_na0; dsimp only at hp2
      rw [abs_of_nonneg (pow_nonneg (by positivity) n),
        abs_of_nonneg (pow_nonneg hrBase_pos.le n)] at hp2
      have ha_part : |(F.approxRoot n iZero - (F.G iZero n : ℝ)) / (F.topCoeff * F.topRoot ^ n)| ≤
          (ε₁ / 6) * rBase ^ n := by
        have heq : F.approxRoot n iZero - (F.G iZero n : ℝ) =
            (1 + rα0 n) / (F.diffProd iZero n : ℝ) := by
          rw [happrox0 n hn_rt]; ring
        have hnum : |1 + rα0 n| ≤ 2 := by
          have := abs_add_le (1 : ℝ) (rα0 n); rw [abs_one] at this; linarith
        rw [heq, abs_div, abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos]
        calc |1 + rα0 n| / |(F.diffProd iZero n : ℝ)| / (|F.topCoeff| * F.topRoot ^ n)
            ≤ 2 / (cD0 * (F.gammaEps iZero) ^ n) / (|F.topCoeff| * F.topRoot ^ n) := by gcongr
          _ = (2 / (cD0 * |F.topCoeff|)) * ((F.topRoot * F.gammaEps iZero)⁻¹) ^ n := by
              rw [inv_pow, mul_pow]; field_simp [hcD0.ne', (abs_pos.mpr hg_ne).ne']
          _ ≤ (2 / (cD0 * |F.topCoeff|)) * ((ε₁ * cD0 * |F.topCoeff| / 12) * rBase ^ n) := by
              gcongr
          _ = (ε₁ / 6) * rBase ^ n := by
              field_simp [hcD0.ne', (abs_pos.mpr hg_ne).ne']; ring
      have hid : a0Term =
          (F.G iZero n : ℝ) / (F.topCoeff * F.topRoot ^ n) +
          (F.approxRoot n iZero - (F.G iZero n : ℝ)) / (F.topCoeff * F.topRoot ^ n) := by
        dsimp [a0Term]; ring
      rw [hid]
      have htri := abs_add_le ((F.G iZero n : ℝ) / (F.topCoeff * F.topRoot ^ n))
        ((F.approxRoot n iZero - (F.G iZero n : ℝ)) / (F.topCoeff * F.topRoot ^ n))
      linarith
    have hpow_nn : 0 ≤ rBase ^ n := pow_nonneg hrBase_pos.le n
    have hε_le : ε₁ / 3 ≤ |mainCoeff| / 6 := by
      have := min_le_left (|mainCoeff| / 2) (ε / 2); linarith
    have hai_le : |aiTerm| ≤ (7 * |mainCoeff| / 6) * rBase ^ n := by
      have h1 := abs_sub_abs_le_abs_sub aiTerm (-mainCoeff * rBase ^ n)
      simp only [neg_mul, sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg hpow_nn] at h1
      have hε_mul : (ε₁ / 3) * rBase ^ n ≤ (|mainCoeff| / 6) * rBase ^ n :=
        mul_le_mul_of_nonneg_right hε_le hpow_nn
      linarith
    have hui_M1 : |ui| ≤ M₁ * rBase ^ n := by
      dsimp [ui]
      rw [abs_div, abs_neg, div_le_iff₀ (by linarith)]
      calc |aiTerm| ≤ (7 * |mainCoeff| / 6) * rBase ^ n := hai_le
        _ ≤ 2 * (|mainCoeff| + 1) * (3 / 4) * rBase ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ hpow_nn
            linarith [abs_nonneg mainCoeff]
        _ ≤ M₁ * rBase ^ n * |1 + δPen| := by
            have hM1r : 0 ≤ M₁ * rBase ^ n := mul_nonneg hM₁_pos.le hpow_nn
            calc 2 * (|mainCoeff| + 1) * (3 / 4) * rBase ^ n
                = M₁ * rBase ^ n * (3 / 4) := by dsimp [M₁]; ring
              _ ≤ M₁ * rBase ^ n * |1 + δPen| := mul_le_mul_of_nonneg_left h1δ_ge hM1r
    have hu0_M1 : |u0| ≤ M₁ * rBase ^ n := by
      dsimp [u0]
      rw [abs_div, abs_neg, div_le_iff₀ (by linarith)]
      calc |a0Term| ≤ (ε₁ / 3) * rBase ^ n := ha0_err
        _ ≤ (|mainCoeff| / 6) * rBase ^ n := mul_le_mul_of_nonneg_right hε_le hpow_nn
        _ ≤ 2 * (|mainCoeff| + 1) * (3 / 4) * rBase ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ hpow_nn
            linarith [abs_nonneg mainCoeff]
        _ ≤ M₁ * rBase ^ n * |1 + δPen| := by
            have hM1r : 0 ≤ M₁ * rBase ^ n := mul_nonneg hM₁_pos.le hpow_nn
            calc 2 * (|mainCoeff| + 1) * (3 / 4) * rBase ^ n
                = M₁ * rBase ^ n * (3 / 4) := by dsimp [M₁]; ring
              _ ≤ M₁ * rBase ^ n * |1 + δPen| := mul_le_mul_of_nonneg_left h1δ_ge hM1r
    have hpow_sm : rBase ^ n ≤ 1 / (2 * M₁) :=
      (pow_le_pow_of_le_one hrBase_pos.le hrBase_lt1.le hn_nsm).trans hn_small.le
    have hui_half : |ui| ≤ 1 / 2 := by
      calc |ui| ≤ M₁ * rBase ^ n := hui_M1
        _ ≤ M₁ * (1 / (2 * M₁)) := mul_le_mul_of_nonneg_left hpow_sm hM₁_pos.le
        _ = 1 / 2 := by field_simp [hM₁_pos.ne']
    have hu0_half : |u0| ≤ 1 / 2 := by
      calc |u0| ≤ M₁ * rBase ^ n := hu0_M1
        _ ≤ M₁ * (1 / (2 * M₁)) := mul_le_mul_of_nonneg_left hpow_sm hM₁_pos.le
        _ = 1 / 2 := by field_simp [hM₁_pos.ne']
    have hden : F.topCoeff * F.topRoot ^ n ≠ 0 := mul_ne_zero hg_ne (pow_pos hγ_pos n).ne'
    have hGPen_eq : (F.G iPen n : ℝ) = (F.topCoeff * F.topRoot ^ n) * (1 + δPen) := by
      dsimp [δPen]; field_simp [hden]; ring
    have hetai : F.eta n i iPen = -(F.topCoeff * F.topRoot ^ n) * (1 + δPen) * (1 + ui) := by
      rw [eta_def, hGPen_eq]
      dsimp [ui, aiTerm]
      field_simp [hden, h1δ_ne]; ring
    have heta0 : F.eta n iZero iPen = -(F.topCoeff * F.topRoot ^ n) * (1 + δPen) * (1 + u0) := by
      rw [eta_def, hGPen_eq]
      dsimp [u0, a0Term]
      field_simp [hden, h1δ_ne]; ring
    have h1ui_ne : |1 + ui| ≠ 0 := by
      obtain ⟨hlo, _⟩ := abs_le.mp hui_half; exact ne_of_gt (abs_pos.mpr (by linarith))
    have h1u0_ne : |1 + u0| ≠ 0 := by
      obtain ⟨hlo, _⟩ := abs_le.mp hu0_half; exact ne_of_gt (abs_pos.mpr (by linarith))
    have hgγδ_ne : |-(F.topCoeff * F.topRoot ^ n) * (1 + δPen)| ≠ 0 :=
      abs_ne_zero.mpr (mul_ne_zero
        (neg_ne_zero.mpr (mul_ne_zero hg_ne (pow_pos hγ_pos n).ne')) h1δ_ne)
    have hlog_eq : Real.log |F.eta n i iPen| - Real.log |F.eta n iZero iPen| =
        Real.log |1 + ui| - Real.log |1 + u0| := by
      rw [hetai, heta0,
        abs_mul (-(F.topCoeff * F.topRoot ^ n) * (1 + δPen)) (1 + ui),
        abs_mul (-(F.topCoeff * F.topRoot ^ n) * (1 + δPen)) (1 + u0),
        Real.log_mul hgγδ_ne h1ui_ne, Real.log_mul hgγδ_ne h1u0_ne]
      ring
    rw [hlog_eq]
    have htaylor := log_one_add_sub_log_one_add_le hui_half hu0_half
    have hsq_bound : 2 * (ui ^ 2 + u0 ^ 2) ≤ (ε₁ / 16) * rBase ^ n := by
      have huisq : ui ^ 2 ≤ M₁ ^ 2 * (rBase ^ 2) ^ n := by
        calc ui ^ 2 = |ui| ^ 2 := (sq_abs ui).symm
          _ ≤ (M₁ * rBase ^ n) ^ 2 := by gcongr
          _ = M₁ ^ 2 * (rBase ^ 2) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
      have hu0sq : u0 ^ 2 ≤ M₁ ^ 2 * (rBase ^ 2) ^ n := by
        calc u0 ^ 2 = |u0| ^ 2 := (sq_abs u0).symm
          _ ≤ (M₁ * rBase ^ n) ^ 2 := by gcongr
          _ = M₁ ^ 2 * (rBase ^ 2) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
      have hpow4 := hn_sq n hn_nsq; dsimp only at hpow4
      rw [abs_of_nonneg (pow_nonneg (sq_nonneg rBase) n),
        abs_of_nonneg hpow_nn] at hpow4
      calc 2 * (ui ^ 2 + u0 ^ 2)
          ≤ 4 * M₁ ^ 2 * (rBase ^ 2) ^ n := by linarith
        _ ≤ 4 * M₁ ^ 2 * ((ε₁ / (64 * M₁ ^ 2)) * rBase ^ n) := by gcongr
        _ = (ε₁ / 16) * rBase ^ n := by field_simp [hM₁_pos.ne']; ring
    have hlin_err : |(ui - u0) - mainCoeff * rBase ^ n| ≤ (15 * ε₁ / 16) * rBase ^ n := by
      have heq : (ui - u0) - mainCoeff * rBase ^ n =
          (-(aiTerm + mainCoeff * rBase ^ n) + a0Term -
            δPen * (mainCoeff * rBase ^ n)) / (1 + δPen) := by
        dsimp [ui, u0]
        field_simp [h1δ_ne]
        ring
      rw [heq, abs_div, div_le_iff₀ (by linarith)]
      have hδ_eps : |δPen| ≤ ε₁ / (32 * (|mainCoeff| + 1)) :=
        hδPen_le.trans (min_le_right _ _)
      have hδm : |δPen * (mainCoeff * rBase ^ n)| ≤ (ε₁ / 32) * rBase ^ n := by
        rw [abs_mul, abs_mul, abs_of_nonneg hpow_nn]
        calc |δPen| * (|mainCoeff| * rBase ^ n)
            ≤ (ε₁ / (32 * (|mainCoeff| + 1))) * ((|mainCoeff| + 1) * rBase ^ n) := by
              gcongr; linarith
          _ = (ε₁ / 32) * rBase ^ n := by
              have hpos1 : (|mainCoeff| + 1) ≠ 0 := by linarith [abs_nonneg mainCoeff]
              field_simp [hpos1]
      have hnum_le : |-(aiTerm + mainCoeff * rBase ^ n) + a0Term -
          δPen * (mainCoeff * rBase ^ n)| ≤ (15 * ε₁ / 16) * rBase ^ n * |1 + δPen| := by
        have t1 := abs_sub (-(aiTerm + mainCoeff * rBase ^ n) + a0Term)
          (δPen * (mainCoeff * rBase ^ n))
        have t2 := abs_add_le (-(aiTerm + mainCoeff * rBase ^ n)) a0Term
        rw [abs_neg] at t2
        have hε_nn : 0 ≤ (15 * ε₁ / 16) * rBase ^ n := by positivity
        have h34 : (15 * ε₁ / 16) * rBase ^ n * (3 / 4) ≤
            (15 * ε₁ / 16) * rBase ^ n * |1 + δPen| :=
          mul_le_mul_of_nonneg_left h1δ_ge hε_nn
        have hcoeff : (ε₁ / 3 + ε₁ / 3 + ε₁ / 32) * rBase ^ n ≤
            (15 * ε₁ / 16) * rBase ^ n * (3 / 4) := by
          calc (ε₁ / 3 + ε₁ / 3 + ε₁ / 32) * rBase ^ n
              ≤ (45 * ε₁ / 64) * rBase ^ n := mul_le_mul_of_nonneg_right (by linarith) hpow_nn
            _ = (15 * ε₁ / 16) * rBase ^ n * (3 / 4) := by ring
        linarith
      exact hnum_le
    have htot : |(Real.log |1 + ui| - Real.log |1 + u0|) - mainCoeff * rBase ^ n| ≤
        ε₁ * rBase ^ n := by
      have heq : (Real.log |1 + ui| - Real.log |1 + u0|) - mainCoeff * rBase ^ n =
          ((Real.log |1 + ui| - Real.log |1 + u0|) - (ui - u0)) +
          ((ui - u0) - mainCoeff * rBase ^ n) := by ring
      rw [heq]
      have htri := abs_add_le ((Real.log |1 + ui| - Real.log |1 + u0|) - (ui - u0))
        ((ui - u0) - mainCoeff * rBase ^ n)
      linarith
    rw [abs_of_nonneg hpow_nn]
    have hε₁_le : ε₁ ≤ ε := (min_le_right _ _).trans (by linarith)
    exact htot.trans (mul_le_mul_of_nonneg_right hε₁_le hpow_nn)
  refine ⟨?_, ?_⟩
  · have hmain_fun : (fun n ↦ Real.log |F.eta n i iPen| - Real.log |F.eta n iZero iPen|) =
        fun n ↦ mainCoeff * rBase ^ n +
          ((Real.log |F.eta n i iPen| - Real.log |F.eta n iZero iPen|) -
            mainCoeff * rBase ^ n) := by
      ext n; ring
    rw [hmain_fun]
    have herr_O : IsBigOSeq
        (fun n ↦ (Real.log |F.eta n i iPen| - Real.log |F.eta n iZero iPen|) -
          mainCoeff * rBase ^ n)
        (fun n ↦ rBase ^ n) := by
      obtain ⟨n₀, hn₀⟩ := herr_littleO 1 zero_lt_one
      refine ⟨1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
      have := hn₀ n hn; dsimp only at this ⊢
      rwa [abs_of_nonneg (pow_nonneg hrBase_pos.le n)] at this
    exact hmain_isBigTheta.1.add herr_O
  · obtain ⟨n₀, hn₀⟩ := herr_littleO (|mainCoeff| / 2) (half_pos hmain_pos)
    refine ⟨|mainCoeff| / 2, half_pos hmain_pos, n₀, fun n hn ↦ ?_⟩
    dsimp only
    have h1 := hn₀ n hn; dsimp only at h1
    have hpow_nn : 0 ≤ rBase ^ n := pow_nonneg hrBase_pos.le n
    rw [abs_of_nonneg hpow_nn] at h1
    have htri := abs_sub_abs_le_abs_sub (mainCoeff * rBase ^ n)
      ((mainCoeff * rBase ^ n) -
        (Real.log |F.eta n i iPen| - Real.log |F.eta n iZero iPen|))
    have hsub : mainCoeff * rBase ^ n -
        (mainCoeff * rBase ^ n - (Real.log |F.eta n i iPen| - Real.log |F.eta n iZero iPen|)) =
        Real.log |F.eta n i iPen| - Real.log |F.eta n iZero iPen| := by ring
    rw [hsub, abs_mul, abs_of_nonneg hpow_nn] at htri
    have hsym : |mainCoeff * rBase ^ n -
        (Real.log |F.eta n i iPen| - Real.log |F.eta n iZero iPen|)| ≤
        (|mainCoeff| / 2) * rBase ^ n := by
      rwa [abs_sub_comm] at h1
    linarith

/-- **Equation (13), low rows $i \le d - 3$**:
$|\log|\eta_{d-1}^{(i)}(n)| - \log|\eta_{d-2}^{(i)}(n)|| = O((|\delta_{d-1}| / \gamma)^n)$. -/
theorem log_abs_eta_last_sub_penult_col_isBigO (i : Fin d) (hi : i.1 ≤ d - 3) :
    IsBigOSeq
      (fun n ↦ Real.log |F.eta n i ⟨d - 1, by have := F.hd; omega⟩| -
        Real.log |F.eta n i ⟨d - 2, by have := F.hd; omega⟩|)
      (fun n ↦ (|F.δLast| / F.topRoot) ^ n) := by
  have hd := F.hd
  let iLast : Fin d := ⟨d - 1, by omega⟩
  let iPen : Fin d := ⟨d - 2, by omega⟩
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hg_ne : F.topCoeff ≠ 0 := F.topCoeff_ne_zero
  have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
  obtain ⟨_, _, _, _, hcases⟩ := F.twoTermLast
  rcases hcases with ⟨hδ0, _, _⟩ | ⟨_, _, ρLast, hρLast0, hρLastδ, hremLast⟩
  · exact absurd hδ0 (abs_pos.mp hδ_pos)
  obtain ⟨_, _, _, _, hpen_cases⟩ := F.twoTermPenult
  have ⟨ρPen, hρPen0, hρPenδ, hremPen⟩ : ∃ ρPen, 0 ≤ ρPen ∧ ρPen ≤ |F.δPenult| ∧
      IsBigOSeq (fun n ↦ (F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n) (fun n ↦ ρPen ^ n) := by
    rcases hpen_cases with ⟨_, _, n₀, hn₀⟩ | ⟨_, hhp0, ρ₂, hρ₂0, hρ₂δ, hrem₂⟩
    · refine ⟨0, le_rfl, abs_nonneg _, 1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
      dsimp only
      have heq : (F.G iPen n : ℝ) = F.topCoeff * F.topRoot ^ n := by
        simpa [iPen, topCoeff_def, topRoot_def, F.g_penult_eq_last, F.γ_penult_eq_last]
          using hn₀ n hn
      rw [heq, sub_self, abs_zero]
      exact mul_nonneg zero_le_one (pow_nonneg le_rfl n)
    · refine ⟨|F.δPenult|, abs_nonneg _, le_rfl, ?_⟩
      have hsplit : (fun n ↦ (F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n) =
          fun n ↦ ((F.G iPen n : ℝ) - F.g iPen * F.γ iPen ^ n - F.hPenult * F.δPenult ^ n) +
            F.hPenult * F.δPenult ^ n := by
        ext n
        simp only [iPen, topCoeff_def, topRoot_def, F.g_penult_eq_last, F.γ_penult_eq_last]
        ring
      rw [hsplit]
      refine IsBigOSeq.add ?_ ?_
      · obtain ⟨c, hc, n₁, hn₁⟩ := hrem₂
        exact ⟨c, hc, n₁, fun n hn ↦ (hn₁ n hn).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₂0 hρ₂δ.le n) hc.le)⟩
      · refine ⟨|F.hPenult|, abs_pos.mpr hhp0, 0, fun n _ ↦ ?_⟩
        dsimp only; rw [abs_mul, abs_pow]
  have hGi_abs_O : IsBigOSeq (fun n ↦ (F.G i n : ℝ)) (fun n ↦ (F.γ i) ^ n) := by
    obtain ⟨_, ⟨_, _, n₀, hn₀⟩ | ⟨hγi, _, _⟩⟩ := F.dominant i
    · refine ⟨1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
      dsimp only; rw [hn₀ n hn, Int.cast_zero, abs_zero]
      exact mul_nonneg zero_le_one (pow_nonneg (F.γ_nonneg i) n)
    · exact ((F.dominant i).abs_isBigTheta_and_one_le hγi).1.1
  obtain ⟨cGi, hcGi, nGi, hnGi⟩ := hGi_abs_O
  let rBase : ℝ := F.anteRoot / F.topRoot
  have hrBase_nonneg : 0 ≤ rBase :=
    div_nonneg (zero_le_one.trans F.one_le_anteRoot_and_one_lt_topRoot.1) hγ_pos.le
  have hrBase_sq_lt : rBase ^ 2 < |F.δLast| / F.topRoot := by
    dsimp [rBase]
    rw [div_pow, div_lt_div_iff₀ (pow_pos hγ_pos 2) hγ_pos]
    have hsq := F.sq_γAnte_lt_γ_mul_abs_δLast
    calc F.anteRoot ^ 2 * F.topRoot
        < (F.topRoot * |F.δLast|) * F.topRoot := mul_lt_mul_of_pos_right hsq hγ_pos
      _ = |F.δLast| * F.topRoot ^ 2 := by ring
  obtain ⟨cLast, hcLast, nLast, hnLast⟩ := hremLast
  obtain ⟨cPen, hcPen, nPen, hnPen⟩ := hremPen
  let M : ℝ := |F.hLast / F.topCoeff| + (cLast + cPen) / |F.topCoeff| +
    (cGi + 1) / |F.topCoeff|
  have hM_pos : 0 < M := by positivity
  have hrBase_lt1 : rBase < 1 := F.anteRoot_div_topRoot_lt_one
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * M) by positivity) hrBase_lt1
  obtain ⟨n₂, hn₂⟩ := isLittleOSeq_pow_of_lt (sq_nonneg rBase) hrBase_sq_lt 1 zero_lt_one
  refine ⟨2 * M + 4 * M ^ 2, by positivity,
    max (max (max F.rootThreshold nGi) (max nLast nPen)) (max n₁ n₂), fun n hn ↦ ?_⟩
  dsimp only
  have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_nGi : nGi ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_nLast : nLast ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_nPen : nPen ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn_n2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hγi_le : F.γ i ≤ F.anteRoot := by
    rcases lt_or_eq_of_le hi with hlt | heq
    · exact (F.γ_lt_of_lt_of_lt_sub_two hlt (by omega)).le
    · have hieq : i = ⟨d - 3, by omega⟩ := Fin.ext heq; rw [hieq]; rfl
  have hδ_le_rBase : |F.δLast| / F.topRoot ≤ rBase :=
    div_le_div_of_nonneg_right F.abs_δLast_lt_γAnte.le hγ_pos.le
  have hδ_pow_rBase : (|F.δLast| / F.topRoot) ^ n ≤ rBase ^ n :=
    pow_le_pow_left₀ (div_nonneg hδ_pos.le hγ_pos.le) hδ_le_rBase n
  -- Bound `α^{(i)}(n)` by `(cGi + 1) * anteRoot^n`
  have hαi_le : |F.approxRoot n i| ≤ (cGi + 1) * F.anteRoot ^ n := by
    have h1 := hnGi n hn_nGi; dsimp only at h1
    have h2 : |F.approxRoot n i - (F.G i n : ℝ)| ≤ 1 :=
      (F.abs_approxRoot_sub_G_le hn_rt i).trans (by norm_num)
    have hante1 : (1 : ℝ) ≤ F.anteRoot ^ n :=
      one_le_pow₀ F.one_le_anteRoot_and_one_lt_topRoot.1
    have htri : |F.approxRoot n i| ≤ |F.approxRoot n i - (F.G i n : ℝ)| + |(F.G i n : ℝ)| := by
      simpa using abs_add_le (F.approxRoot n i - (F.G i n : ℝ)) (F.G i n : ℝ)
    have hγpow : (F.γ i) ^ n ≤ F.anteRoot ^ n := pow_le_pow_left₀ (F.γ_nonneg i) hγi_le n
    have hcg : cGi * (F.γ i) ^ n ≤ cGi * F.anteRoot ^ n :=
      mul_le_mul_of_nonneg_left hγpow hcGi.le
    calc |F.approxRoot n i| ≤ |F.approxRoot n i - (F.G i n : ℝ)| + |(F.G i n : ℝ)| := htri
      _ ≤ 1 + cGi * (F.γ i) ^ n := add_le_add h2 h1
      _ ≤ F.anteRoot ^ n + cGi * F.anteRoot ^ n := add_le_add hante1 hcg
      _ = (cGi + 1) * F.anteRoot ^ n := by ring
  let x : ℝ := ((F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.approxRoot n i) /
    (F.topCoeff * F.topRoot ^ n)
  let y : ℝ := ((F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n - F.approxRoot n i) /
    (F.topCoeff * F.topRoot ^ n)
  have hx_rBase : |x| ≤ M * rBase ^ n := by
    have h1 := hnLast n hn_nLast; dsimp only at h1
    have hρ_le : ρLast ^ n ≤ |F.δLast| ^ n :=
      pow_le_pow_left₀ hρLast0 hρLastδ.le n
    have hnum : |(F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.approxRoot n i| ≤
        (|F.hLast| + cLast) * |F.δLast| ^ n + (cGi + 1) * F.anteRoot ^ n := by
      have heq : (F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.approxRoot n i =
          ((F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.hLast * F.δLast ^ n) +
          (F.hLast * F.δLast ^ n - F.approxRoot n i) := by ring
      rw [heq]
      have t1 := abs_add_le ((F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.hLast * F.δLast ^ n)
        (F.hLast * F.δLast ^ n - F.approxRoot n i)
      have t2 := abs_sub (F.hLast * F.δLast ^ n) (F.approxRoot n i)
      rw [abs_mul, abs_pow] at t2
      have hcl : cLast * ρLast ^ n ≤ cLast * |F.δLast| ^ n :=
        mul_le_mul_of_nonneg_left hρ_le hcLast.le
      calc |((F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.hLast * F.δLast ^ n) +
              (F.hLast * F.δLast ^ n - F.approxRoot n i)|
          ≤ |(F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.hLast * F.δLast ^ n| +
              |F.hLast * F.δLast ^ n - F.approxRoot n i| := t1
        _ ≤ cLast * ρLast ^ n + (|F.hLast| * |F.δLast| ^ n + |F.approxRoot n i|) :=
              add_le_add h1 t2
        _ ≤ cLast * |F.δLast| ^ n + (|F.hLast| * |F.δLast| ^ n + (cGi + 1) * F.anteRoot ^ n) :=
              add_le_add hcl (add_le_add le_rfl hαi_le)
        _ = (|F.hLast| + cLast) * |F.δLast| ^ n + (cGi + 1) * F.anteRoot ^ n := by ring
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos, div_le_iff₀ (by positivity)]
    calc |(F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.approxRoot n i|
        ≤ (|F.hLast| + cLast) * |F.δLast| ^ n + (cGi + 1) * F.anteRoot ^ n := hnum
      _ = ((|F.hLast / F.topCoeff| + cLast / |F.topCoeff|) * (|F.δLast| / F.topRoot) ^ n +
            ((cGi + 1) / |F.topCoeff|) * rBase ^ n) * (|F.topCoeff| * F.topRoot ^ n) := by
          dsimp [rBase]; rw [abs_div, div_pow, div_pow]
          field_simp [(abs_pos.mpr hg_ne).ne']
      _ ≤ M * rBase ^ n * (|F.topCoeff| * F.topRoot ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1' : (|F.hLast / F.topCoeff| + cLast / |F.topCoeff|) * (|F.δLast| / F.topRoot) ^ n ≤
              (|F.hLast / F.topCoeff| + cLast / |F.topCoeff|) * rBase ^ n :=
            mul_le_mul_of_nonneg_left hδ_pow_rBase (by positivity)
          have h2' : (|F.hLast / F.topCoeff| + cLast / |F.topCoeff|) * rBase ^ n +
              ((cGi + 1) / |F.topCoeff|) * rBase ^ n ≤ M * rBase ^ n := by
            dsimp [M]
            have hpow_nn : 0 ≤ (F.anteRoot / F.topRoot) ^ n := pow_nonneg hrBase_nonneg n
            have hpen_nn : 0 ≤ (cPen / |F.topCoeff|) * (F.anteRoot / F.topRoot) ^ n :=
              mul_nonneg (div_nonneg hcPen.le (abs_nonneg F.topCoeff)) hpow_nn
            linarith [show (|F.hLast / F.topCoeff| + (cLast + cPen) / |F.topCoeff| +
              (cGi + 1) / |F.topCoeff|) * rBase ^ n =
              (|F.hLast / F.topCoeff| + cLast / |F.topCoeff|) * rBase ^ n +
              ((cGi + 1) / |F.topCoeff|) * rBase ^ n +
              (cPen / |F.topCoeff|) * rBase ^ n by ring]
          linarith
  have hy_rBase : |y| ≤ M * rBase ^ n := by
    have h1 := hnPen n hn_nPen; dsimp only at h1
    have hρ_le : ρPen ^ n ≤ |F.δLast| ^ n :=
      pow_le_pow_left₀ hρPen0 (hρPenδ.trans F.abs_δPenult_lt_abs_δLast.le) n
    have hnum : |(F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n - F.approxRoot n i| ≤
        cPen * |F.δLast| ^ n + (cGi + 1) * F.anteRoot ^ n := by
      have t1 := abs_sub ((F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n) (F.approxRoot n i)
      have h1' : cPen * ρPen ^ n ≤ cPen * |F.δLast| ^ n :=
        mul_le_mul_of_nonneg_left hρ_le hcPen.le
      linarith
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos, div_le_iff₀ (by positivity)]
    calc |(F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n - F.approxRoot n i|
        ≤ cPen * |F.δLast| ^ n + (cGi + 1) * F.anteRoot ^ n := hnum
      _ = ((cPen / |F.topCoeff|) * (|F.δLast| / F.topRoot) ^ n +
            ((cGi + 1) / |F.topCoeff|) * rBase ^ n) * (|F.topCoeff| * F.topRoot ^ n) := by
          dsimp [rBase]; rw [div_pow, div_pow]
          field_simp [(abs_pos.mpr hg_ne).ne']
      _ ≤ M * rBase ^ n * (|F.topCoeff| * F.topRoot ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1' : (cPen / |F.topCoeff|) * (|F.δLast| / F.topRoot) ^ n ≤
              (cPen / |F.topCoeff|) * rBase ^ n :=
            mul_le_mul_of_nonneg_left hδ_pow_rBase (by positivity)
          have hpow_nn : 0 ≤ (F.anteRoot / F.topRoot) ^ n := pow_nonneg hrBase_nonneg n
          have hextra_nn : 0 ≤ (|F.hLast / F.topCoeff| + cLast / |F.topCoeff|) * rBase ^ n :=
            mul_nonneg (by positivity) hpow_nn
          dsimp [M]
          linarith [show (|F.hLast / F.topCoeff| + (cLast + cPen) / |F.topCoeff| +
            (cGi + 1) / |F.topCoeff|) * rBase ^ n =
            (cPen / |F.topCoeff|) * rBase ^ n + ((cGi + 1) / |F.topCoeff|) * rBase ^ n +
            (|F.hLast / F.topCoeff| + cLast / |F.topCoeff|) * rBase ^ n by ring]
  have hxy_δ : |x - y| ≤ M * (|F.δLast| / F.topRoot) ^ n := by
    have hsub : x - y = ((F.G iLast n : ℝ) - (F.G iPen n : ℝ)) / (F.topCoeff * F.topRoot ^ n) := by
      dsimp [x, y]; ring
    rw [hsub]
    have h1 := hnLast n hn_nLast; dsimp only at h1
    have h2 := hnPen n hn_nPen; dsimp only at h2
    have hρ1 : ρLast ^ n ≤ |F.δLast| ^ n := pow_le_pow_left₀ hρLast0 hρLastδ.le n
    have hρ2 : ρPen ^ n ≤ |F.δLast| ^ n :=
      pow_le_pow_left₀ hρPen0 (hρPenδ.trans F.abs_δPenult_lt_abs_δLast.le) n
    have hdiff_G : |(F.G iLast n : ℝ) - (F.G iPen n : ℝ)| ≤
        (|F.hLast| + cLast + cPen) * |F.δLast| ^ n := by
      have heq : (F.G iLast n : ℝ) - (F.G iPen n : ℝ) =
          ((F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.hLast * F.δLast ^ n) +
          F.hLast * F.δLast ^ n - ((F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n) := by ring
      rw [heq]
      have h1' : cLast * ρLast ^ n ≤ cLast * |F.δLast| ^ n :=
        mul_le_mul_of_nonneg_left hρ1 hcLast.le
      have h2' : cPen * ρPen ^ n ≤ cPen * |F.δLast| ^ n :=
        mul_le_mul_of_nonneg_left hρ2 hcPen.le
      calc |((F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.hLast * F.δLast ^ n) +
              F.hLast * F.δLast ^ n - ((F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n)|
          ≤ |((F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.hLast * F.δLast ^ n) +
              F.hLast * F.δLast ^ n| +
            |(F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n| := abs_sub _ _
        _ ≤ (|(F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.hLast * F.δLast ^ n| +
              |F.hLast * F.δLast ^ n|) +
            |(F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (cLast * ρLast ^ n + |F.hLast| * |F.δLast| ^ n) + cPen * ρPen ^ n := by
            rw [abs_mul, abs_pow]; exact add_le_add (add_le_add h1 le_rfl) h2
        _ ≤ (cLast * |F.δLast| ^ n + |F.hLast| * |F.δLast| ^ n) + cPen * |F.δLast| ^ n := by
            linarith
        _ = (|F.hLast| + cLast + cPen) * |F.δLast| ^ n := by ring
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos, div_le_iff₀ (by positivity)]
    calc |(F.G iLast n : ℝ) - (F.G iPen n : ℝ)|
        ≤ (|F.hLast| + cLast + cPen) * |F.δLast| ^ n := hdiff_G
      _ = (|F.hLast / F.topCoeff| + (cLast + cPen) / |F.topCoeff|) *
            (|F.δLast| / F.topRoot) ^ n * (|F.topCoeff| * F.topRoot ^ n) := by
          rw [abs_div, div_pow]; field_simp [(abs_pos.mpr hg_ne).ne']; ring
      _ ≤ M * (|F.δLast| / F.topRoot) ^ n * (|F.topCoeff| * F.topRoot ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [M]
          have hpow_nn : 0 ≤ (|F.δLast| / F.topRoot) ^ n :=
            pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n
          have hextra_nn : 0 ≤ ((cGi + 1) / |F.topCoeff|) * (|F.δLast| / F.topRoot) ^ n :=
            mul_nonneg (div_nonneg (show 0 ≤ cGi + 1 by linarith) (abs_nonneg F.topCoeff)) hpow_nn
          linarith [show (|F.hLast / F.topCoeff| + (cLast + cPen) / |F.topCoeff| +
            (cGi + 1) / |F.topCoeff|) * (|F.δLast| / F.topRoot) ^ n =
            (|F.hLast / F.topCoeff| + (cLast + cPen) / |F.topCoeff|) * (|F.δLast| / F.topRoot) ^ n +
            ((cGi + 1) / |F.topCoeff|) * (|F.δLast| / F.topRoot) ^ n by ring]
  have hrBase_pow_le : rBase ^ n ≤ 1 / (2 * M) :=
    (pow_le_pow_of_le_one hrBase_nonneg hrBase_lt1.le hn_n1).trans hn₁.le
  have hx_half : |x| ≤ 1 / 2 := by
    calc |x| ≤ M * rBase ^ n := hx_rBase
      _ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hrBase_pow_le hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hy_half : |y| ≤ 1 / 2 := by
    calc |y| ≤ M * rBase ^ n := hy_rBase
      _ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hrBase_pow_le hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hetal : F.eta n i iLast = -(F.topCoeff * F.topRoot ^ n) * (1 + x) := by
    rw [eta_def]; dsimp [x]
    have hden : F.topCoeff * F.topRoot ^ n ≠ 0 := mul_ne_zero hg_ne (pow_pos hγ_pos n).ne'
    field_simp [hden]; ring
  have hetap : F.eta n i iPen = -(F.topCoeff * F.topRoot ^ n) * (1 + y) := by
    rw [eta_def]; dsimp [y]
    have hden : F.topCoeff * F.topRoot ^ n ≠ 0 := mul_ne_zero hg_ne (pow_pos hγ_pos n).ne'
    field_simp [hden]; ring
  have h1x_ne : |1 + x| ≠ 0 := by
    obtain ⟨hlo, _⟩ := abs_le.mp hx_half; exact ne_of_gt (abs_pos.mpr (by linarith))
  have h1y_ne : |1 + y| ≠ 0 := by
    obtain ⟨hlo, _⟩ := abs_le.mp hy_half; exact ne_of_gt (abs_pos.mpr (by linarith))
  have hgγ_ne : |-(F.topCoeff * F.topRoot ^ n)| ≠ 0 :=
    abs_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero hg_ne (pow_pos hγ_pos n).ne'))
  have hlog_eq : Real.log |F.eta n i iLast| - Real.log |F.eta n i iPen| =
      Real.log |1 + x| - Real.log |1 + y| := by
    rw [hetal, hetap, abs_mul, abs_mul, Real.log_mul hgγ_ne h1x_ne, Real.log_mul hgγ_ne h1y_ne]
    ring
  rw [hlog_eq]
  have htaylor := log_one_add_sub_log_one_add_le hx_half hy_half
  have hpow2 := hn₂ n hn_n2; dsimp only at hpow2
  rw [abs_of_nonneg (pow_nonneg (sq_nonneg rBase) n),
    abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n), one_mul] at hpow2
  have hxsq : x ^ 2 ≤ M ^ 2 * (|F.δLast| / F.topRoot) ^ n := by
    calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ (M * rBase ^ n) ^ 2 := by gcongr
      _ = M ^ 2 * (rBase ^ 2) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
      _ ≤ M ^ 2 * (|F.δLast| / F.topRoot) ^ n := by gcongr
  have hysq : y ^ 2 ≤ M ^ 2 * (|F.δLast| / F.topRoot) ^ n := by
    calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      _ ≤ (M * rBase ^ n) ^ 2 := by gcongr
      _ = M ^ 2 * (rBase ^ 2) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
      _ ≤ M ^ 2 * (|F.δLast| / F.topRoot) ^ n := by gcongr
  have htri : |Real.log (|1 + x|) - Real.log (|1 + y|)| ≤
      |(Real.log (|1 + x|) - Real.log (|1 + y|)) - (x - y)| + |x - y| := by
    calc |Real.log (|1 + x|) - Real.log (|1 + y|)|
        = |((Real.log (|1 + x|) - Real.log (|1 + y|)) - (x - y)) + (x - y)| := by ring_nf
      _ ≤ |(Real.log (|1 + x|) - Real.log (|1 + y|)) - (x - y)| + |x - y| := abs_add_le _ _
  have hpow_nn : 0 ≤ (|F.δLast| / F.topRoot) ^ n :=
    pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n
  calc |Real.log (|1 + x|) - Real.log (|1 + y|)|
      ≤ 2 * (x ^ 2 + y ^ 2) + |x - y| := (add_le_add htaylor le_rfl).trans' htri
    _ ≤ 2 * (M ^ 2 * (|F.δLast| / F.topRoot) ^ n + M ^ 2 * (|F.δLast| / F.topRoot) ^ n) +
          M * (|F.δLast| / F.topRoot) ^ n := by linarith
    _ = (M + 4 * M ^ 2) * (|F.δLast| / F.topRoot) ^ n := by ring
    _ ≤ (2 * M + 4 * M ^ 2) * (|F.δLast| / F.topRoot) ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ hpow_nn
        linarith

/-- **Equation (12), high rows $i \in \{d - 2, d - 1\}$**:
$|\log|\eta_{d-1}^{(i)}(n)| - \log|\eta_{d-2}^{(i)}(n)|| = \Theta(n)$. -/
theorem log_abs_eta_last_sub_penult_col_high_isBigTheta {i : Fin d} (hi : d - 2 ≤ i.1) :
    IsBigThetaSeq
      (fun n ↦ Real.log |F.eta n i ⟨d - 1, by have := F.hd; omega⟩| -
        Real.log |F.eta n i ⟨d - 2, by have := F.hd; omega⟩|)
      (fun n ↦ (n : ℝ)) := by
  have hd := F.hd
  let iLast : Fin d := ⟨d - 1, by omega⟩
  let iPen : Fin d := ⟨d - 2, by omega⟩
  have hne : iLast ≠ iPen := by
    intro h; have := congrArg Fin.val h; dsimp [iLast, iPen] at this; omega
  have hset : ({iLast.1, iPen.1} : Set ℕ) = {d - 2, d - 1} := by
    ext x; simp [iLast, iPen]; omega
  have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
  have htop_gt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
  have htop_pos : 0 < F.topRoot := zero_lt_one.trans htop_gt1
  have hlog_top_pos : 0 < Real.log F.topRoot := Real.log_pos htop_gt1
  have hlog_prod_pos : 0 < Real.log F.topRoot + Real.log |F.δLast| := by
    rw [← Real.log_mul htop_pos.ne' hδ_pos.ne']
    exact Real.log_pos F.one_lt_topRoot_mul_abs_δLast
  -- Note: for `k ∈ {d-2, d-1}` and `k'` the other index, `eta k k' ~ c |δLast|^n` while
  -- `eta k c ~ c' γ^n` for `c < d - 2`, so by `sum_log_abs_eta_eq_zero`,
  -- `-log|eta k k| = ∑_{c < d-2} log|eta k c| + log|eta k k'|`, giving
  -- `±(log|eta k iLast| - log|eta k iPen|) = 2 log|eta k k'| + ∑_{c < d-2} log|eta k c|`,
  -- whose growth rate is `2 log|δLast| + (d - 2) log γ ≥ 2(log|δLast| + log γ) > 0`!
  have hdiff_lower : ∀ (k k' : Fin d) (hk_ge : d - 2 ≤ k.1) (hk'_ge : d - 2 ≤ k'.1)
      (hne_kk' : k ≠ k'),
      ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        c * (n : ℝ) ≤ Real.log |F.eta n k k'| - Real.log |F.eta n k k| := by
    intro k k' hk_ge hk'_ge hne_kk'
    have hpair_kk' : ({k.1, k'.1} : Set ℕ) = {d - 2, d - 1} := by
      ext x
      have hk2 : k.1 = d - 2 ∨ k.1 = d - 1 := by omega
      have hk'2 : k'.1 = d - 2 ∨ k'.1 = d - 1 := by omega
      have hval_ne : k.1 ≠ k'.1 := Fin.val_ne_of_ne hne_kk'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hk2 with h | h <;> rcases hk'2 with h' | h' <;> omega
    obtain ⟨_, ⟨cΩL, hcΩL, nΩL, hnΩL⟩⟩ := F.eta_offDiag_isBigTheta hne_kk'
    rw [ite_eq_left hpair_kk'] at hnΩL
    have hcol_lo : ∀ c : Fin (d - 2), ∃ cc > 0, ∃ nc : ℕ, ∀ n ≥ nc,
        Real.log cc + (n : ℝ) * Real.log F.topRoot ≤ Real.log |F.eta n k ⟨c.1, by omega⟩| := by
      intro c
      let ci : Fin d := ⟨c.1, by omega⟩
      have hne_kc : k ≠ ci := by
        intro h; have := congrArg Fin.val h; dsimp [ci] at this; omega
      have hnot_kc : ({k.1, ci.1} : Set ℕ) ≠ {d - 2, d - 1} := by
        intro h; have hm : ci.1 ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert_of_mem _ rfl
        simp [ci] at hm; omega
      obtain ⟨_, ⟨cc, hcc, nc, hnc⟩⟩ := F.eta_offDiag_isBigTheta hne_kc
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_kc] at hnc
      have hγk : F.γ k = F.topRoot := by
        have hk2 : k.1 = d - 2 ∨ k.1 = d - 1 := by omega
        rcases hk2 with hk2 | hk2
        · have : k = iPen := Fin.ext hk2
          rw [this]; exact F.γ_penult_eq_last
        · exact congrArg F.γ (Fin.ext hk2)
      have hmax : max (F.γ k) (F.γ ci) = F.topRoot := by
        rw [hγk]
        exact max_eq_left (hγk ▸ F.γ_monotone (Fin.mk_le_mk.mpr (by omega)))
      rw [hmax] at hnc
      refine ⟨cc, hcc, nc, fun n hn ↦ ?_⟩
      have h1 := hnc n hn; dsimp only at h1
      calc Real.log cc + (n : ℝ) * Real.log F.topRoot
          = Real.log (cc * F.topRoot ^ n) := by
            rw [Real.log_mul hcc.ne' (pow_pos htop_pos n).ne', Real.log_pow]
        _ ≤ Real.log |F.eta n k ci| := Real.log_le_log (mul_pos hcc (pow_pos htop_pos n)) h1
    choose cc hcc nc hnc using hcol_lo
    let Ncol : ℕ := Finset.univ.sup nc
    let Cconst : ℝ := 2 * |Real.log cΩL| + ∑ c : Fin (d - 2), |Real.log (cc c)|
    let rate : ℝ := ((d - 2 : ℕ) : ℝ) * Real.log F.topRoot + 2 * Real.log |F.δLast|
    have hrate_pos : 0 < rate := by
      have hd2_ge2 : (2 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 2)
      dsimp [rate]
      nlinarith
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Cconst / rate + 1)
    refine ⟨rate / 2, half_pos hrate_pos, max (max F.rootThreshold (max nΩL Ncol)) (max N₀ 1),
      fun n hn ↦ ?_⟩
    have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
    have hn_L : nΩL ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_of_max_le_left hn))
    have hn_col : Ncol ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_of_max_le_left hn))
    have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
    have hL_ge := hnΩL n hn_L; dsimp only at hL_ge
    have hlogL : Real.log cΩL + (n : ℝ) * Real.log |F.δLast| ≤ Real.log |F.eta n k k'| := by
      calc Real.log cΩL + (n : ℝ) * Real.log |F.δLast|
          = Real.log (cΩL * |F.δLast| ^ n) := by
            rw [Real.log_mul hcΩL.ne' (pow_pos hδ_pos n).ne', Real.log_pow]
        _ ≤ Real.log |F.eta n k k'| := Real.log_le_log (mul_pos hcΩL (pow_pos hδ_pos n)) hL_ge
    have hsum_ge : (∑ c : Fin (d - 2), Real.log (cc c)) +
        ((d - 2 : ℕ) : ℝ) * (n : ℝ) * Real.log F.topRoot ≤
        ∑ c : Fin (d - 2), Real.log |F.eta n k ⟨c.1, by omega⟩| := by
      calc (∑ c : Fin (d - 2), Real.log (cc c)) +
            ((d - 2 : ℕ) : ℝ) * (n : ℝ) * Real.log F.topRoot
          = ∑ c : Fin (d - 2), (Real.log (cc c) + (n : ℝ) * Real.log F.topRoot) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            ring
        _ ≤ ∑ c : Fin (d - 2), Real.log |F.eta n k ⟨c.1, by omega⟩| :=
            Finset.sum_le_sum fun c _ ↦ hnc c n ((Finset.le_sup (Finset.mem_univ c)).trans hn_col)
    have hsum_0 := F.sum_log_abs_eta_eq_zero hn_rt k
    have hsum_split : (∑ c : Fin d, Real.log |F.eta n k c|) =
        Real.log |F.eta n k k| + Real.log |F.eta n k k'| +
          ∑ c : Fin (d - 2), Real.log |F.eta n k ⟨c.1, by omega⟩| := by
      have hd_s : ((d - 2) + 1) + 1 = d := by omega
      have heq_s := Fintype.sum_equiv (finCongr hd_s)
        (fun c : Fin (((d - 2) + 1) + 1) ↦ Real.log |F.eta n k ⟨c.1, by omega⟩|)
        (fun c : Fin d ↦ Real.log |F.eta n k c|) (fun _ ↦ rfl)
      rw [← heq_s, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hk2 : k.1 = d - 2 ∨ k.1 = d - 1 := by omega
      have hk'2 : k'.1 = d - 2 ∨ k'.1 = d - 1 := by omega
      have hval_ne : k.1 ≠ k'.1 := Fin.val_ne_of_ne hne_kk'
      simp only [Fin.val_castSucc, Fin.val_last]
      rcases hk2 with hk2 | hk2 <;> rcases hk'2 with hk'2 | hk'2
      · omega
      · have h1 : (⟨d - 2, by omega⟩ : Fin d) = k := Fin.ext hk2.symm
        have h2 : (⟨d - 2 + 1, by omega⟩ : Fin d) = k' := Fin.ext (by dsimp; omega)
        rw [h1, h2]; ring
      · have h1 : (⟨d - 2, by omega⟩ : Fin d) = k' := Fin.ext hk'2.symm
        have h2 : (⟨d - 2 + 1, by omega⟩ : Fin d) = k := Fin.ext (by dsimp; omega)
        rw [h1, h2]; ring
      · omega
    have hdiff_eq : Real.log |F.eta n k k'| - Real.log |F.eta n k k| =
        2 * Real.log |F.eta n k k'| +
          ∑ c : Fin (d - 2), Real.log |F.eta n k ⟨c.1, by omega⟩| := by
      linarith
    have hC_ge : -Cconst ≤ 2 * Real.log cΩL + ∑ c : Fin (d - 2), Real.log (cc c) := by
      have h1 : -|Real.log cΩL| ≤ Real.log cΩL := neg_abs_le _
      have h2 : -(∑ c : Fin (d - 2), |Real.log (cc c)|) ≤ ∑ c : Fin (d - 2), Real.log (cc c) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun c _ ↦ neg_abs_le _
      dsimp [Cconst]; linarith
    have hN₀_real : 2 * Cconst / rate < (n : ℝ) := by
      have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_N₀
      linarith
    have hmul : 2 * Cconst < (n : ℝ) * rate := by
      have h1 := (div_lt_iff₀ hrate_pos).mp hN₀_real
      linarith [mul_comm (n : ℝ) rate]
    rw [hdiff_eq]
    dsimp [rate] at *
    linarith
  have hO_sub : IsBigOSeq
      (fun n ↦ Real.log |F.eta n i ⟨d - 1, by have := F.hd; omega⟩| -
        Real.log |F.eta n i ⟨d - 2, by have := F.hd; omega⟩|)
      (fun n ↦ (n : ℝ)) := by
    obtain ⟨c1, hc1, n1, hn1⟩ := F.log_abs_eta_isBigO i iLast
    obtain ⟨c2, hc2, n2, hn2⟩ := F.log_abs_eta_isBigO i iPen
    refine ⟨c1 + c2, by positivity, max n1 n2, fun n hn ↦ ?_⟩
    dsimp only
    have h1 := hn1 n (le_of_max_le_left hn); dsimp only at h1
    have h2 := hn2 n (le_of_max_le_right hn); dsimp only at h2
    have t := abs_sub (Real.log |F.eta n i iLast|) (Real.log |F.eta n i iPen|)
    dsimp [iLast, iPen] at t h1 h2
    linarith
  refine ⟨hO_sub, ?_⟩
  have hpen_omega : IsBigOmegaSeq
      (fun n ↦ Real.log |F.eta n iPen iLast| - Real.log |F.eta n iPen iPen|)
      (fun n ↦ (n : ℝ)) := by
    obtain ⟨c, hc, n₀, hn₀⟩ := hdiff_lower iPen iLast (by dsimp [iPen]; omega)
      (by dsimp [iLast]; omega) hne.symm
    refine ⟨c, hc, max n₀ 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
    have hge := hn₀ n (le_of_max_le_left hn)
    have hpos : 0 < Real.log |F.eta n iPen iLast| - Real.log |F.eta n iPen iPen| :=
      lt_of_lt_of_le (mul_pos hc hn_pos) hge
    rwa [abs_of_pos hpos]
  have hlast_omega : IsBigOmegaSeq
      (fun n ↦ Real.log |F.eta n iLast iLast| - Real.log |F.eta n iLast iPen|)
      (fun n ↦ (n : ℝ)) := by
    obtain ⟨c, hc, n₀, hn₀⟩ := hdiff_lower iLast iPen (by dsimp [iLast]; omega)
      (by dsimp [iPen]; omega) hne
    refine ⟨c, hc, max n₀ 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
    have hge := hn₀ n (le_of_max_le_left hn)
    have hneg : Real.log |F.eta n iLast iLast| - Real.log |F.eta n iLast iPen| < 0 := by
      have hpos : 0 < c * (n : ℝ) := mul_pos hc hn_pos
      linarith
    rw [abs_of_neg hneg]
    linarith
  rcases Nat.eq_or_lt_of_le hi with hpen_eq | hlt
  · have hi_eq : i = iPen := Fin.ext hpen_eq.symm
    convert hpen_omega
  · have hi_eq : i = iLast := Fin.ext (by dsimp [iLast]; omega)
    convert hlast_omega

end SplitRecurrenceFamily

end Papers.arxiv_2406_01111
