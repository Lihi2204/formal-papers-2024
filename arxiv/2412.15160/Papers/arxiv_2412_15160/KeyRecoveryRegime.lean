module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Couvreur, Rakhi Pratihar, Nihan
   Tanısalı, Ilaria Zappatore, "On the structure of the Schur squares of Twisted Generalized
   Reed-Solomon codes and application to cryptanalysis", arXiv:2412.15160 (v2),
   https://arxiv.org/abs/2412.15160v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15160.KeyRecoverySteps
public import Mathlib.Analysis.Real.Sqrt

/-!
# Key-Recovery Parameter Regimes (Table 1) and Small-Twist Dual Structure

Formalization of Table 1 (`[LR] ⊆ [CPTZ]` for `78 ≤ n`) and Section 5.4 small-`t` Schur-square
dual codimension-`≤ 1` GRS subcode structure from `arXiv:2412.15160v2` (`One_file.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open TauCeti CodingTheory Polynomial

/-! ### Section 5.2.4 Table 1 (`[LR] ⊆ [CPTZ]`) and Section 5.4 small `t` -/

section ParameterRegimes

/-- Lavauzelle–Renner (`[LR]`) single-twist parameter regime
(`One_file.tex:L576-583, L1298-1307`): `k < n`, `2 * √n + 6 < k ≤ n / 2 - 2`,
`(n + 1) / (k - √n) < 3`, `3 < 2n / k`, and `3 < √n - 2`. -/
def IsLavauzelleRennerRegime (n k : ℕ) : Prop :=
  k < n ∧
  2 * Real.sqrt n + 6 < (k : ℝ) ∧
  (k : ℝ) ≤ (n : ℝ) / 2 - 2 ∧
  ((n : ℝ) + 1) / ((k : ℝ) - Real.sqrt n) < 3 ∧
  (3 : ℝ) < 2 * (n : ℝ) / k ∧
  (3 : ℝ) < Real.sqrt n - 2

/-- Defining equivalence for `IsLavauzelleRennerRegime`. -/
theorem isLavauzelleRennerRegime_def (n k : ℕ) :
    IsLavauzelleRennerRegime n k ↔
      k < n ∧
      2 * Real.sqrt n + 6 < (k : ℝ) ∧
      (k : ℝ) ≤ (n : ℝ) / 2 - 2 ∧
      ((n : ℝ) + 1) / ((k : ℝ) - Real.sqrt n) < 3 ∧
      (3 : ℝ) < 2 * (n : ℝ) / k ∧
      (3 : ℝ) < Real.sqrt n - 2 :=
  Iff.rfl

/-- Lavauzelle–Renner hook parameter `r = ⌈(n + 1) / 3⌉ + 2`. -/
def lrHook (n : ℕ) : ℕ :=
  Nat.ceil ((n + 1 : ℚ) / 3) + 2

/-- Defining formula for `lrHook`. -/
theorem lrHook_def (n : ℕ) :
    lrHook n = Nat.ceil ((n + 1 : ℚ) / 3) + 2 := (rfl)

/-- Lavauzelle–Renner twist parameter `t = 2 * r - k - 2 = 2 * ⌈(n + 1) / 3⌉ - k + 2`. -/
def lrTwist (n k : ℕ) : ℕ :=
  2 * lrHook n - k - 2

/-- Defining formula for `lrTwist`. -/
theorem lrTwist_def (n k : ℕ) :
    lrTwist n k = 2 * lrHook n - k - 2 := (rfl)

private theorem three_mul_ceil_bounds (n : ℕ) :
    n + 1 ≤ 3 * Nat.ceil ((n + 1 : ℚ) / 3) ∧
      3 * Nat.ceil ((n + 1 : ℚ) / 3) ≤ n + 3 := by
  let c := Nat.ceil ((n + 1 : ℚ) / 3)
  have h1q : ((n + 1 : ℚ) / 3) ≤ (c : ℚ) := Nat.le_ceil _
  have h2q : (c : ℚ) < (n + 1 : ℚ) / 3 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h1 : n + 1 ≤ 3 * c := by
    have : ((n + 1 : ℕ) : ℚ) ≤ ((3 * c : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have h2 : 3 * c < n + 4 := by
    have : ((3 * c : ℕ) : ℚ) < ((n + 4 : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  exact ⟨h1, by omega⟩

/-- **Table 1 `[LR]` lower bound on `k` (`One_file.tex:L1301`)**:
`(n : ℝ) / 3 + Real.sqrt n + 1 / 3 < k`. -/
theorem lr_k_lower_bound {n k : ℕ} (hLR : IsLavauzelleRennerRegime n k) :
    (n : ℝ) / 3 + Real.sqrt n + 1 / 3 < (k : ℝ) := by
  rw [isLavauzelleRennerRegime_def] at hLR
  have hk_gt : 0 < (k : ℝ) - Real.sqrt n := by
    have hnn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    linarith [hLR.2.1]
  have hmul : (n : ℝ) + 1 < 3 * ((k : ℝ) - Real.sqrt n) := (div_lt_iff₀ hk_gt).mp hLR.2.2.2.1
  linarith

private theorem lr_n_ge_34 {n k : ℕ} (hLR : IsLavauzelleRennerRegime n k) : 34 ≤ n := by
  have hk_lb := lr_k_lower_bound hLR
  rw [isLavauzelleRennerRegime_def] at hLR
  have hn26 : 26 ≤ n := by
    have hsq : (5 : ℝ) ^ 2 < (Real.sqrt n) ^ 2 := by
      have : (5 : ℝ) < Real.sqrt n := by linarith [hLR.2.2.2.2.2]
      nlinarith
    rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    have : (25 : ℕ) < n := by exact_mod_cast hsq
    omega
  have hgap : 6 * Real.sqrt n + 14 < (n : ℝ) := by linarith [hLR.2.2.1]
  have hsq : 36 * (n : ℝ) < ((n : ℝ) - 14) ^ 2 := by
    have hsq' : (6 * Real.sqrt n) ^ 2 < ((n : ℝ) - 14) ^ 2 := by
      have h0 : 0 ≤ 6 * Real.sqrt n := mul_nonneg (by norm_num) (Real.sqrt_nonneg n)
      nlinarith
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq'
    linarith
  have hnat : 36 * n < (n - 14) ^ 2 := by
    have hnat_R : ((36 * n : ℕ) : ℝ) < (((n - 14) ^ 2 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 14 ≤ n)]
      exact hsq
    exact_mod_cast hnat_R
  by_contra hlt
  have hsub : n - 14 ≤ 19 := by omega
  nlinarith

/-- **Table 1 `[LR]` lower bound on `t` (`One_file.tex:L1304`)**:
`(n : ℝ) / 6 + 4 ≤ lrTwist n k`. -/
theorem lr_t_lower_bound {n k : ℕ} (hLR : IsLavauzelleRennerRegime n k) :
    (n : ℝ) / 6 + 4 ≤ (lrTwist n k : ℝ) := by
  have h3 := (three_mul_ceil_bounds n).1
  rw [isLavauzelleRennerRegime_def] at hLR
  have hk_nat : 2 * k + 4 ≤ n := by
    have : ((2 * k + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith [hLR.2.2.1]
    exact_mod_cast this
  have hno_trunc : k + 2 ≤ 2 * lrHook n := by
    rw [lrHook_def]; omega
  have htw_eq : (lrTwist n k : ℝ) = 2 * (lrHook n : ℝ) - (k : ℝ) - 2 := by
    rw [lrTwist_def]
    have h1 : k ≤ 2 * lrHook n := by omega
    have h2 : 2 ≤ 2 * lrHook n - k := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
  have hceil_R : ((n + 1 : ℕ) : ℝ) ≤ 3 * (Nat.ceil ((n + 1 : ℚ) / 3) : ℝ) := by
    exact_mod_cast h3
  have hhook_R : (lrHook n : ℝ) = (Nat.ceil ((n + 1 : ℚ) / 3) : ℝ) + 2 := by
    rw [lrHook_def]; push_cast; rfl
  rw [htw_eq, hhook_R]
  push_cast at hceil_R
  linarith [hLR.2.2.1]

/-- **Table 1 `[LR]` threshold (`One_file.tex:L1332`)**: if `lrTwist n k < 17` in the `[LR]`
regime, then `n < 78`. -/
theorem lr_t_lt_17_imp_n_lt_78 {n k : ℕ} (hLR : IsLavauzelleRennerRegime n k)
    (ht : lrTwist n k < 17) : n < 78 := by
  have hlb := lr_t_lower_bound hLR
  have htR : (lrTwist n k : ℝ) < 17 := by exact_mod_cast ht
  have hnR : (n : ℝ) < 78 := by linarith
  exact_mod_cast hnR

/-- **Table 1 `[LR]` non-pathological hook condition (`One_file.tex:L1306`)**: every `[LR]`
parameter pair satisfies `2 ≤ lrHook n ∧ lrHook n + 3 ≤ k`. -/
theorem lr_h_good {n k : ℕ} (hLR : IsLavauzelleRennerRegime n k) :
    2 ≤ lrHook n ∧ lrHook n + 3 ≤ k := by
  have hn34 := lr_n_ge_34 hLR
  have hk_lb := lr_k_lower_bound hLR
  have h3 := (three_mul_ceil_bounds n).2
  have hceil_R : 3 * (Nat.ceil ((n + 1 : ℚ) / 3) : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast h3
  have hhook_R : (lrHook n : ℝ) = (Nat.ceil ((n + 1 : ℚ) / 3) : ℝ) + 2 := by
    rw [lrHook_def]; push_cast; rfl
  have hsq : (17 / 3 : ℝ) ^ 2 < (Real.sqrt n) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    have hnR : (34 : ℝ) ≤ n := by exact_mod_cast hn34
    nlinarith
  have hsqrt : (17 / 3 : ℝ) < Real.sqrt n := by
    nlinarith [Real.sqrt_nonneg n]
  have hlt_R : ((lrHook n + 3 : ℕ) : ℝ) < (k : ℝ) := by
    push_cast; rw [hhook_R]; linarith
  have hlt : lrHook n + 3 < k := by exact_mod_cast hlt_R
  exact ⟨by rw [lrHook_def]; omega, by omega⟩

/-- **Table 1 `[LR] ⊆ [CPTZ]` (`One_file.tex:L1288-1332`)**: for all `[LR]` parameters `(n, k)`
with `78 ≤ n`, `(n, k, lrHook n, lrTwist n k)` satisfies every `[CPTZ]` condition:
`17 ≤ lrTwist n k`, `lrTwist n k ≤ n - k - 16`, `Real.sqrt (2 * n) ≤ k`, `k ≤ n - 14`,
`2 ≤ lrHook n`, `lrHook n + 3 ≤ k`, and `k < n`. -/
theorem lr_in_cptz_range {n k : ℕ} (hLR : IsLavauzelleRennerRegime n k) (hn : 78 ≤ n) :
    17 ≤ lrTwist n k ∧ lrTwist n k ≤ n - k - 16 ∧
      Real.sqrt (2 * (n : ℝ)) ≤ (k : ℝ) ∧ k ≤ n - 14 ∧
      2 ≤ lrHook n ∧ lrHook n + 3 ≤ k ∧ k < n := by
  have ht_lb := lr_t_lower_bound hLR
  have hk_lb := lr_k_lower_bound hLR
  have hh := lr_h_good hLR
  have h3 := (three_mul_ceil_bounds n).2
  rw [isLavauzelleRennerRegime_def] at hLR
  have hnR : (78 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h17 : 17 ≤ lrTwist n k := by
    have : (17 : ℝ) ≤ (lrTwist n k : ℝ) := by linarith
    exact_mod_cast this
  have htw_ub : lrTwist n k ≤ n - k - 16 := by
    have hk_nat : 2 * k + 4 ≤ n := by
      have : ((2 * k + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith [hLR.2.2.1]
      exact_mod_cast this
    rw [lrTwist_def, lrHook_def]
    omega
  have hsqrt2n : Real.sqrt (2 * (n : ℝ)) ≤ (k : ℝ) := by
    have hsq : (Real.sqrt (2 * (n : ℝ))) ^ 2 ≤ ((n : ℝ) / 3) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    have hle : Real.sqrt (2 * (n : ℝ)) ≤ (n : ℝ) / 3 := by
      nlinarith [Real.sqrt_nonneg (2 * (n : ℝ))]
    linarith [Real.sqrt_nonneg n]
  have hk_ub : k ≤ n - 14 := by
    have : (k : ℝ) ≤ ((n - 14 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith [hLR.2.2.1]
    exact_mod_cast this
  exact ⟨h17, htw_ub, hsqrt2n, hk_ub, hh.1, hh.2, hLR.1⟩

/-- Non-vacuity witness for `lr_t_lt_17_imp_n_lt_78`: `(n, k) = (62, 29)` satisfies
`IsLavauzelleRennerRegime 62 29` with `lrHook 62 = 23` and `lrTwist 62 29 = 15 < 17`. -/
theorem lr_witness_62_29 :
    IsLavauzelleRennerRegime 62 29 ∧ lrHook 62 = 23 ∧ lrTwist 62 29 = 15 := by
  have hceil : Nat.ceil ((((62 : ℕ) : ℚ) + 1) / 3) = 21 := by norm_num
  have hhook : lrHook 62 = 23 := by rw [lrHook_def, hceil]
  have htw : lrTwist 62 29 = 15 := by rw [lrTwist_def, hhook]
  have hsq : (Real.sqrt (62 : ℝ)) ^ 2 = 62 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt (62 : ℝ) := Real.sqrt_nonneg 62
  have hs5 : (5 : ℝ) < Real.sqrt (62 : ℝ) := by nlinarith
  have hs8 : Real.sqrt (62 : ℝ) < 8 := by nlinarith
  refine ⟨⟨by decide, by push_cast; linarith, by push_cast; norm_num, ?_,
    by push_cast; norm_num, by push_cast; linarith⟩, hhook, htw⟩
  push_cast; rw [div_lt_iff₀ (by linarith)]; linarith

/-- Non-vacuity witness for `lr_in_cptz_range`: `(n, k) = (78, 36)` satisfies
`IsLavauzelleRennerRegime 78 36` with `lrHook 78 = 29` and `lrTwist 78 36 = 20 ∈ [17, 26]`. -/
theorem lr_witness_78_36 :
    IsLavauzelleRennerRegime 78 36 ∧ lrHook 78 = 29 ∧ lrTwist 78 36 = 20 := by
  have hceil : Nat.ceil ((((78 : ℕ) : ℚ) + 1) / 3) = 27 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hhook : lrHook 78 = 29 := by rw [lrHook_def, hceil]
  have htw : lrTwist 78 36 = 20 := by rw [lrTwist_def, hhook]
  have hsq : (Real.sqrt (78 : ℝ)) ^ 2 = 78 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt (78 : ℝ) := Real.sqrt_nonneg 78
  have hs5 : (5 : ℝ) < Real.sqrt (78 : ℝ) := by nlinarith
  have hs9 : Real.sqrt (78 : ℝ) < 29 / 3 := by nlinarith
  refine ⟨⟨by decide, by push_cast; linarith, by push_cast; norm_num, ?_,
    by push_cast; norm_num, by push_cast; linarith⟩, hhook, htw⟩
  push_cast; rw [div_lt_iff₀ (by linarith)]; linarith

private theorem mulSubspace_span_singleton_le_degreeLT {F : Type*} [Field F] {k t : ℕ}
    (hk : 1 ≤ k) {M : Submodule F F[X]} (hM : M ≤ Polynomial.degreeLT F k)
    {c : F[X]} (hc0 : c ≠ 0) (hcdeg : c.natDegree = k - 1 + t) :
    Polynomial.mulSubspace M (Submodule.span F {c}) ≤
      Polynomial.degreeLT F (2 * k + t - 1) := by
  rw [Polynomial.mulSubspace_def, Submodule.span_le]
  rintro _ ⟨m, hm, s, hs, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hs
  by_cases hm0 : m = 0
  · simp [hm0]
  · by_cases hr0 : r = 0
    · simp [hr0]
    · have hrc0 : r • c ≠ 0 := smul_ne_zero hr0 hc0
      have hmdeg : m.natDegree < k :=
        (Polynomial.natDegree_lt_iff_degree_lt hm0).mpr (Polynomial.mem_degreeLT.mp (hM hm))
      have hrcdeg : (r • c).natDegree = k - 1 + t := by
        rw [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.natDegree_C_mul hr0, hcdeg]
      rw [SetLike.mem_coe, Polynomial.mem_degreeLT,
        ← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hm0 hrc0),
        Polynomial.natDegree_mul hm0 hrc0, hrcdeg]
      omega

private theorem squareSubspace_sup_span_eq {F : Type*} [Field F] (M : Submodule F F[X])
    (c : F[X]) :
    Polynomial.squareSubspace (M ⊔ Submodule.span F {c}) =
      Polynomial.squareSubspace M ⊔
        Polynomial.mulSubspace M (Submodule.span F {c}) ⊔
        Submodule.span F {c * c} := by
  have hsq : Polynomial.squareSubspace (Submodule.span F {c}) = Submodule.span F {c * c} := by
    refine le_antisymm ?_ ?_
    · rw [Polynomial.squareSubspace_def, Polynomial.mulSubspace_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hb
      rw [smul_mul_smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Polynomial.mul_mem_squareSubspace (Submodule.subset_span rfl)
        (Submodule.subset_span rfl)
  rw [Polynomial.squareSubspace_def, Polynomial.mulSubspace_sup_left,
    Polynomial.mulSubspace_sup_right, Polynomial.mulSubspace_sup_right,
    Polynomial.mulSubspace_comm (Submodule.span F {c}) M,
    ← Polynomial.squareSubspace_def M, ← Polynomial.squareSubspace_def (Submodule.span F {c}),
    hsq]
  simp only [sup_assoc, sup_left_idem]

/-- **Section 5.4 small-`t` Schur-square containment (`One_file.tex:L1363-1370`)**: for `1 ≤ k`,
`M ≤ degreeLT F k`, and `c ≠ 0` of degree `k - 1 + t`, the Schur square of
`C = (M ⊔ span {c}).map (grsFullEvalLinearMap α v)` is contained in
`grsCode α (v * v) (2 * k + t - 1) ⊔ Submodule.span F {grsFullEvalLinearMap α (v * v) (c * c)}`
(and hence in `grsCode α (v * v) (2 * k + t) ⊔ ...`). -/
theorem small_t_schurSquare_le {F ι : Type*} [Field F] (α : ι → F) (v : ι → Fˣ)
    {k t : ℕ} (hk : 1 ≤ k) {M : Submodule F F[X]}
    (hM : M ≤ Polynomial.degreeLT F k) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) :
    let ev2 := grsFullEvalLinearMap α (v * v)
    let C := (M ⊔ Submodule.span F {c}).map (grsFullEvalLinearMap α v)
    schurSquare C ≤ grsCode α (v * v) (2 * k + t - 1) ⊔ Submodule.span F {ev2 (c * c)} ∧
    schurSquare C ≤ grsCode α (v * v) (2 * k + t) ⊔ Submodule.span F {ev2 (c * c)} := by
  intro ev2 C
  have hM2 : Polynomial.squareSubspace M ≤ Polynomial.degreeLT F (2 * k + t - 1) := by
    refine (Polynomial.squareSubspace_mono hM).trans ?_
    rw [Polynomial.squareSubspace_degreeLT hk]
    exact Polynomial.degreeLT_mono (by omega)
  have hcM : Polynomial.mulSubspace M (Submodule.span F {c}) ≤
      Polynomial.degreeLT F (2 * k + t - 1) :=
    mulSubspace_span_singleton_le_degreeLT hk hM hc0 hcdeg
  have hpoly : Polynomial.squareSubspace (M ⊔ Submodule.span F {c}) ≤
      Polynomial.degreeLT F (2 * k + t - 1) ⊔ Submodule.span F {c * c} := by
    rw [squareSubspace_sup_span_eq]
    exact sup_le (sup_le (hM2.trans le_sup_left) (hcM.trans le_sup_left)) le_sup_right
  have hmap : schurSquare C ≤
      grsCode α (v * v) (2 * k + t - 1) ⊔ Submodule.span F {ev2 (c * c)} := by
    dsimp only [C]
    have hmap_sp : (Submodule.span F {c * c}).map ev2 = Submodule.span F {ev2 (c * c)} := by
      rw [Submodule.map_span, Set.image_singleton]
    rw [schurSquare_map_grsFullEvalLinearMap, grsCode_eq_map_degreeLT, ← hmap_sp,
      ← Submodule.map_sup]
    exact Submodule.map_mono hpoly
  exact ⟨hmap, hmap.trans (sup_le_sup_right (grsCode_mono α (v * v) (by omega)) _)⟩

/-- **Section 5.4 small-`t` codimension-one dual structure (`One_file.tex:L1354-1371`)**: for
`1 ≤ t < k`, `M ≤ degreeLT F k`, `c ≠ 0` of degree `k - 1 + t`, injective `α : ι → F`, and
`2 * k + t - 1 ≤ Fintype.card ι`:
1. `schurSquare C ≤ G ⊔ span {ev2 (c * c)}` where `G := grsCode α (v * v) (2 * k + t - 1)`.
2. Whenever `M^2 ⊔ mulSubspace M (span {c}) = degreeLT F (2 * k + t - 1)`, we have
   `schurSquare C = G ⊔ span {ev2 (c * c)}`, and `Submodule.euclideanDual (schurSquare C)` is a
   subcode of codimension at most `1` inside the dual GRS code
   `Gdual := grsCode α (grsDualMultiplier hα (v * v)) (Fintype.card ι - (2 * k + t - 1))`
   (of dimension `Fintype.card ι - (2 * k + t - 1)`), with exact codimension `1` and direct-sum
   splitting `G ⊓ span {ev2 (c * c)} = ⊥` whenever `2 * k + 2 * t - 1 ≤ Fintype.card ι`. -/
theorem small_t_schurSquare_codim_le_one {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k t : ℕ}
    (ht : 1 ≤ t) (htk : t < k) (hkn : 2 * k + t - 1 ≤ Fintype.card ι)
    {M : Submodule F F[X]} (hM : M ≤ Polynomial.degreeLT F k) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) :
    let ev2 := grsFullEvalLinearMap α (v * v)
    let C := (M ⊔ Submodule.span F {c}).map (grsFullEvalLinearMap α v)
    let G := grsCode α (v * v) (2 * k + t - 1)
    let Gdual := grsCode α (grsDualMultiplier hα (v * v)) (Fintype.card ι - (2 * k + t - 1))
    schurSquare C ≤ G ⊔ Submodule.span F {ev2 (c * c)} ∧
    (Polynomial.squareSubspace M ⊔ Polynomial.mulSubspace M (Submodule.span F {c}) =
        Polynomial.degreeLT F (2 * k + t - 1) →
      schurSquare C = G ⊔ Submodule.span F {ev2 (c * c)} ∧
      Submodule.euclideanDual (schurSquare C) ≤ Gdual ∧
      Module.finrank F Gdual = Fintype.card ι - (2 * k + t - 1) ∧
      Module.finrank F (Submodule.euclideanDual (schurSquare C)) ≤ Module.finrank F Gdual ∧
      Module.finrank F Gdual ≤ Module.finrank F (Submodule.euclideanDual (schurSquare C)) + 1 ∧
      (2 * k + 2 * t - 1 ≤ Fintype.card ι →
        G ⊓ Submodule.span F {ev2 (c * c)} = ⊥ ∧
        Module.finrank F (Submodule.euclideanDual (schurSquare C)) + 1 =
          Module.finrank F Gdual)) := by
  intro ev2 C G Gdual
  have hk1 : 1 ≤ k := by omega
  have hle := (small_t_schurSquare_le α v hk1 hM hc0 hcdeg).1
  refine ⟨hle, fun hfull ↦ ?_⟩
  have hsq_poly : Polynomial.squareSubspace (M ⊔ Submodule.span F {c}) =
      Polynomial.degreeLT F (2 * k + t - 1) ⊔ Submodule.span F {c * c} := by
    rw [squareSubspace_sup_span_eq, hfull]
  have hsq_code : schurSquare C = G ⊔ Submodule.span F {ev2 (c * c)} := by
    dsimp only [C, G]
    rw [schurSquare_map_grsFullEvalLinearMap, hsq_poly, Submodule.map_sup,
      grsCode_eq_map_degreeLT, Submodule.map_span, Set.image_singleton]
  have hGdual_eq : Submodule.euclideanDual G = Gdual :=
    euclideanDual_grsCode hα (v * v) hkn
  have hdual_le : Submodule.euclideanDual (schurSquare C) ≤ Gdual := by
    rw [← hGdual_eq]
    exact Submodule.euclideanDual_antitone (hsq_code ▸ le_sup_left)
  have hGdual_dim : Module.finrank F Gdual = Fintype.card ι - (2 * k + t - 1) :=
    finrank_grsCode hα _ (Nat.sub_le _ _)
  have hG_dim : Module.finrank F G = 2 * k + t - 1 := finrank_grsCode hα (v * v) hkn
  have hsq_dim_le : Module.finrank F (schurSquare C) ≤ Module.finrank F G + 1 := by
    rw [hsq_code]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq G (Submodule.span F {ev2 (c * c)})
    have hsp : Module.finrank F (Submodule.span F ({ev2 (c * c)} : Set (ι → F))) ≤ 1 := by
      classical
      exact (finrank_span_le_card ({ev2 (c * c)} : Set (ι → F))).trans (by simp)
    omega
  have hd_C2 := Submodule.finrank_add_finrank_euclideanDual (schurSquare C)
  have hd_G := Submodule.finrank_add_finrank_euclideanDual G
  rw [hGdual_eq] at hd_G
  have hcod_ub : Module.finrank F Gdual ≤
      Module.finrank F (Submodule.euclideanDual (schurSquare C)) + 1 := by omega
  have hcod_lb : Module.finrank F (Submodule.euclideanDual (schurSquare C)) ≤
      Module.finrank F Gdual := Submodule.finrank_mono hdual_le
  refine ⟨hsq_code, hdual_le, hGdual_dim, hcod_lb, hcod_ub, fun h2n ↦ ?_⟩
  have hc2_ne : c * c ≠ 0 := mul_ne_zero hc0 hc0
  have hc2_nat : (c * c).natDegree = 2 * k + 2 * t - 2 := by
    rw [Polynomial.natDegree_mul hc0 hc0, hcdeg]; omega
  have hc2_card : c * c ∈ Polynomial.degreeLT F (Fintype.card ι) := by
    rw [Polynomial.mem_degreeLT, ← Polynomial.natDegree_lt_iff_degree_lt hc2_ne, hc2_nat]
    omega
  have hc2_not_G : ev2 (c * c) ∉ G := by
    intro hmem
    dsimp only [G] at hmem
    rw [grsCode_eq_map_degreeLT, Submodule.mem_map] at hmem
    obtain ⟨q, hq_deg, hq_eq⟩ := hmem
    have hq_card : q ∈ Polynomial.degreeLT F (Fintype.card ι) :=
      (Polynomial.degreeLT_mono hkn) hq_deg
    have hqc : q = c * c :=
      injectiveOn_degreeLT_grsFullEvalLinearMap hα (v * v) hq_card hc2_card hq_eq
    rw [hqc, Polynomial.mem_degreeLT, ← Polynomial.natDegree_lt_iff_degree_lt hc2_ne, hc2_nat]
      at hq_deg
    omega
  have hev_ne : ev2 (c * c) ≠ 0 := fun h0 ↦ hc2_not_G (h0 ▸ Submodule.zero_mem G)
  have hdisj : G ⊓ Submodule.span F {ev2 (c * c)} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxG, hxsp⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxsp
    by_cases hr0 : r = 0
    · simp [hr0]
    · exfalso
      have hmemG : ev2 (c * c) ∈ G := by
        have h1 : r⁻¹ • (r • ev2 (c * c)) ∈ G := Submodule.smul_mem G r⁻¹ hxG
        rwa [smul_smul, inv_mul_cancel₀ hr0, one_smul] at h1
      exact hc2_not_G hmemG
  have hsq_dim_eq : Module.finrank F (schurSquare C) = Module.finrank F G + 1 := by
    rw [hsq_code]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq G (Submodule.span F {ev2 (c * c)})
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hev_ne] at hsum
    exact hsum
  exact ⟨hdisj, by omega⟩

end ParameterRegimes

end Papers.arxiv_2412_15160
