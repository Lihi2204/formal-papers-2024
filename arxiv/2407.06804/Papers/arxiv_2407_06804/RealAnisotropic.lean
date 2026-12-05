module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Caro-Montoya,
   Daniel Núñez-Alarcón, Diana Serrano-Rodríguez, "The sharp constants in the real
   anisotropic Littlewood’s 4/3 inequality and applications", arXiv:2407.06804,
   https://arxiv.org/abs/2407.06804, DOI: https://doi.org/10.1090/proc/17367.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06804.BilinearTestForms
public import PaperLib.Analysis.BanachLocalTheory.RademacherKahaneExt
public import Mathlib.Basic.Real.Sign

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sharp Constants in the Real Anisotropic Littlewood's `4/3` Inequality

This module formalizes the real-case proof skeleton and general scalar upper bounds of Section 1
and Section 2 of Caro-Montoya, Núñez-Alarcón, and Serrano-Rodríguez (`arXiv:2407.06804`):

1. **Rademacher sine functions and Pełczyński--Szarek `2^(1/a)` inequality**:
   `rademacherSin n t = Real.sign (Real.sin (2^n * π * t))`, its almost-everywhere coincidence with
   `MeasureTheory.rademacherFun n` for `n ≥ 1`, and Proposition `\ref{radem-cota-2^1/a}` (including
   optimality of `2^(1/a)`).
2. **Boundary and diagonal estimates over `𝕜 ∈ {ℝ, ℂ}`**:
   Lemma `\ref{La1^K<=2^1/a}` (`‖A‖_{a, 1} ≤ 2^(1/a) ‖A‖` for `2 ≤ a ≤ ∞`),
   Remark `\ref{L1infty=Linfty1=1}` (`L_{∞, 1}^𝕜 = L_{1, ∞}^𝕜 = 1`),
   Remark `\ref{Lab^K=1;ab>=2}` (`‖A‖_{2, 2} ≤ ‖A‖` via Rademacher orthogonality and
   `L_{a, b}^𝕜 = 1` for `2 ≤ a, b ≤ ∞`), and Lemma `\ref{Laa^*^K=1}` (`‖A‖_{a, a*} ≤ ‖A‖` for
   `2 ≤ a ≤ ∞`).
3. **Complete sharp evaluation in the real case**:
   Equation `\eqref{Lab^R-incomplete}` (`a, b ∈ [1, 2]` with `1/a + 1/b ≤ 3/2` via interpolation of
   `(2, 2)`, `(2, 1)`, `(1, 2)` and the Hadamard form `A₀`) and the four-region proof (`RI`--`RIV`)
   of Theorem `\ref{main-Lab^R}` giving `‖A‖_{a, b} ≤ 2^{max(0, 1/a + 1/b - 1)} ‖A‖` for all
   `[RCLike 𝕜]` and the exact optimal constant
   `anisoLittlewoodConst ℝ a b = 2 ^ max 0 (a⁻¹.toReal + b⁻¹.toReal - 1)`.

## Main declarations

- `Papers.arxiv_2407_06804.rademacherSin`, `rademacherSin_ae_eq_rademacherFun`,
  `rademacherMoment_eq_intervalIntegral_rademacherSin`,
  `norm_toLp_le_two_rpow_mul_integral_rademacherSin`,
  `norm_toLp_fin_two_ones_eq_two_rpow_mul_integral_rademacherSin`,
  `not_forall_norm_toLp_le_integral_rademacherSin_of_lt`:
  Equation `\eqref{rademacher}` and Proposition `\ref{radem-cota-2^1/a}`.
- `bilinAnisoENorm_le_two_rpow_mul_enorm_of_two_le`, `anisoLittlewoodConst_one_right_le`:
  Lemma `\ref{La1^K<=2^1/a}`.
- `bilinAnisoENorm_one_top_le`, `anisoLittlewoodConst_top_one`, `anisoLittlewoodConst_one_top`:
  Remark `\ref{L1infty=Linfty1=1}`.
- `bilinAnisoENorm_two_two_le`, `anisoLittlewoodConst_eq_one_of_two_le`:
  Remark `\ref{Lab^K=1;ab>=2}`.
- `holderConjENNReal`, `bilinAnisoENorm_holderConj_le`, `anisoLittlewoodConst_holderConj_eq_one`:
  Lemma `\ref{Laa^*^K=1}`.
- `anisoLittlewoodConst_real_eq_of_le_two`: Equation `\eqref{Lab^R-incomplete}`.
- `bilinAnisoENorm_le_two_rpow_max_mul_enorm`, `anisoLittlewoodConst_le_two_rpow_max`,
  `anisoLittlewoodConst_real_eq_two_rpow_max`: Theorem `\ref{main-Lab^R}`.

## Source correspondence

Corresponds to `arXivDDN2025.tex`:
- `\label{rademacher}`, `\label{eq-radem-cota-2^1/a}`:
  `rademacherSin`, `norm_toLp_le_two_rpow_mul_integral_rademacherSin`,
  `norm_toLp_fin_two_ones_eq_two_rpow_mul_integral_rademacherSin`,
  `not_forall_norm_toLp_le_integral_rademacherSin_of_lt`.
- `\label{La1^K<=2^1/a}`: `bilinAnisoENorm_le_two_rpow_mul_enorm_of_two_le`.
- `\label{L1infty=Linfty1=1}`: `anisoLittlewoodConst_top_one`, `anisoLittlewoodConst_one_top`.
- `\label{Lab^K=1;ab>=2}`: `bilinAnisoENorm_two_two_le`, `anisoLittlewoodConst_eq_one_of_two_le`.
- `\label{Laa^*^K=1}`: `holderConjENNReal`, `bilinAnisoENorm_holderConj_le`,
  `anisoLittlewoodConst_holderConj_eq_one`.
- `\label{Lab^R-incomplete}`: `anisoLittlewoodConst_real_eq_of_le_two`.
- `\label{main-Lab^R}`: `bilinAnisoENorm_le_two_rpow_max_mul_enorm`,
  `anisoLittlewoodConst_real_eq_two_rpow_max`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Real ZeroAtInfty

namespace Papers.arxiv_2407_06804

/-! ### 1. Rademacher Sine Functions and Proposition `\ref{radem-cota-2^1/a}` -/

section RademacherSinAndProp21

/-- The `n`-th Rademacher sine function `r_n(t) = Real.sign (Real.sin (2^n * π * t))`
(Equation `\eqref{rademacher}`). -/
noncomputable def rademacherSin (n : ℕ) (t : ℝ) : ℝ :=
  Real.sign (Real.sin ((2 : ℝ) ^ n * Real.pi * t))

/-- Defining formula for `rademacherSin`. -/
theorem rademacherSin_def (n : ℕ) (t : ℝ) :
    rademacherSin n t = Real.sign (Real.sin ((2 : ℝ) ^ n * Real.pi * t)) := by
  rw [rademacherSin]

/-- Pointwise bound `|rademacherSin n t| ≤ 1`. -/
theorem abs_rademacherSin_le_one (n : ℕ) (t : ℝ) : |rademacherSin n t| ≤ 1 := by
  rw [rademacherSin_def]
  rcases Real.sign_apply_eq (Real.sin ((2 : ℝ) ^ n * Real.pi * t)) with h | h | h <;>
    simp [h]

private lemma rademacherSin_eq_rademacherFun_of_not_dyadic {n : ℕ} {t : ℝ}
    (ht : ∀ m : ℤ, (2 : ℝ) ^ n * t ≠ m) :
    rademacherSin n t = MeasureTheory.rademacherFun n t := by
  set x : ℝ := (2 : ℝ) ^ n * t
  set k : ℤ := ⌊x⌋
  have hlt_k : (k : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) fun h ↦ ht k h.symm
  have hlt_succ : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  set u : ℝ := x - k
  have hu_pos : 0 < u * Real.pi := mul_pos (sub_pos.2 hlt_k) Real.pi_pos
  have hu_lt_pi : u * Real.pi < Real.pi := by
    have hu1 : u < 1 := by dsimp [u]; linarith
    nlinarith [Real.pi_pos]
  have hsin_u : 0 < Real.sin (u * Real.pi) := Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt_pi
  have harg : (2 : ℝ) ^ n * Real.pi * t = u * Real.pi + (k : ℝ) * Real.pi := by
    dsimp [u, x]; ring
  rw [rademacherSin_def, MeasureTheory.rademacherFun_def]
  change Real.sign (Real.sin ((2 : ℝ) ^ n * Real.pi * t)) = (-1 : ℝ) ^ k
  rw [harg]
  obtain ⟨q, r, hqr⟩ : ∃ q r : ℤ, k = 2 * q + r ∧ (r = 0 ∨ r = 1) := by
    refine ⟨k / 2, k % 2, ?_, ?_⟩ <;> omega
  rcases hqr with ⟨hk_eq, rfl | rfl⟩
  · have hsin : Real.sin (u * Real.pi + (k : ℝ) * Real.pi) = Real.sin (u * Real.pi) := by
      have hmul : u * Real.pi + (k : ℝ) * Real.pi = u * Real.pi + (q : ℝ) * (2 * Real.pi) := by
        rw [hk_eq]; push_cast; ring
      rw [hmul]
      exact Real.sin_add_int_mul_two_pi (u * Real.pi) q
    have hpow : (-1 : ℝ) ^ k = 1 := by
      rw [hk_eq, add_zero, zpow_mul]
      norm_num
    rw [hsin, Real.sign_of_pos hsin_u, hpow]
  · have hsin : Real.sin (u * Real.pi + (k : ℝ) * Real.pi) = -Real.sin (u * Real.pi) := by
      have hmul : u * Real.pi + (k : ℝ) * Real.pi =
          (u * Real.pi + Real.pi) + (q : ℝ) * (2 * Real.pi) := by
        rw [hk_eq]; push_cast; ring
      rw [hmul, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
    have hpow : (-1 : ℝ) ^ k = -1 := by
      rw [hk_eq, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    rw [hsin, Real.sign_of_neg (neg_lt_zero.2 hsin_u), hpow]

/-- For every `n ≥ 1`, `rademacherSin n` agrees almost everywhere (with respect to Lebesgue
measure on `ℝ`) with `MeasureTheory.rademacherFun n`. -/
theorem rademacherSin_ae_eq_rademacherFun {n : ℕ} (_hn : 1 ≤ n) :
    rademacherSin n =ᵐ[volume] MeasureTheory.rademacherFun n := by
  let S : Set ℝ := Set.range fun m : ℤ ↦ (m : ℝ) / (2 : ℝ) ^ n
  have hcnt : S.Countable := Set.countable_range _
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ S := by
    rw [ae_iff]
    simpa [Set.compl_def] using hcnt.measure_zero volume
  filter_upwards [hae] with t ht
  refine rademacherSin_eq_rademacherFun_of_not_dyadic fun m hm ↦ ht ?_
  refine ⟨m, ?_⟩
  dsimp only
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [← hm, mul_div_cancel_left₀ t h2]

/-- Interval-integral bridge between `TauCeti.rademacherMomentKhintchine` and `[0, 1]` integration
of `rademacherSin`. -/
theorem rademacherMoment_eq_intervalIntegral_rademacherSin {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (s : ℝ) (y : Fin N → E) :
    TauCeti.rademacherMomentKhintchine s y =
      (∫ t in (0 : ℝ)..1, ‖∑ j : Fin N, rademacherSin (j + 1) t • y j‖ ^ s) ^ s⁻¹ := by
  rw [BanachLocalTheory.rademacherMoment_eq_intervalIntegral_rademacherFun]
  congr 1
  have hae_all : ∀ᵐ t ∂volume, ∀ j : Fin N,
      rademacherSin (j + 1) t = MeasureTheory.rademacherFun (j + 1) t :=
    eventually_all.2 fun j ↦ rademacherSin_ae_eq_rademacherFun (Nat.succ_le_succ (Nat.zero_le _))
  refine intervalIntegral.integral_congr_ae (hae_all.mono fun t ht _ ↦ ?_)
  have hsum : (∑ j : Fin N, MeasureTheory.rademacherFun (j + 1) t • y j) =
      ∑ j : Fin N, rademacherSin (j + 1) t • y j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ht j]
  rw [hsum]

/-- Special case `s = 1` of `rademacherMoment_eq_intervalIntegral_rademacherSin`. -/
theorem rademacherMoment_one_eq_intervalIntegral_rademacherSin {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} (y : Fin N → E) :
    TauCeti.rademacherMomentKhintchine 1 y =
      ∫ t in (0 : ℝ)..1, ‖∑ j : Fin N, rademacherSin (j + 1) t • y j‖ := by
  simpa using rademacherMoment_eq_intervalIntegral_rademacherSin 1 y

/-- **Proposition `\ref{radem-cota-2^1/a}` (`\eqref{eq-radem-cota-2^1/a}`)** over `ℝ` or `ℂ`:
for `2 ≤ a ≤ ∞`, `N : ℕ`, and `c : Fin N → 𝕜`,
`‖WithLp.toLp a c‖ ≤ 2 ^ (a⁻¹.toReal) * ∫ t in 0..1, ‖∑ j : Fin N, rademacherSin (j + 1) t * c j‖`.
-/
theorem norm_toLp_le_two_rpow_mul_integral_rademacherSin {𝕜 : Type*} [RCLike 𝕜] {a : ℝ≥0∞}
    (ha : 2 ≤ a) {N : ℕ} (c : Fin N → 𝕜) :
    ‖WithLp.toLp a c‖ ≤
      (2 : ℝ) ^ a⁻¹.toReal *
        ∫ t in (0 : ℝ)..1, ‖∑ j : Fin N, (rademacherSin (j + 1) t : 𝕜) * c j‖ := by
  let _ : NormedSpace ℝ 𝕜 := RestrictScalars.normedSpace ℝ 𝕜 𝕜
  have hr : TauCeti.rademacherMomentKhintchine 1 c =
      ∫ t in (0 : ℝ)..1, ‖∑ j : Fin N, (rademacherSin (j + 1) t : 𝕜) * c j‖ :=
    rademacherMoment_one_eq_intervalIntegral_rademacherSin c
  rw [← hr]
  exact BanachLocalTheory.norm_toLp_le_two_rpow_mul_rademacherMoment_one ha c

/-- Attainment of the constant `2 ^ (a⁻¹.toReal)` in Proposition `\ref{radem-cota-2^1/a}` on
`(![1, 1] : Fin 2 → 𝕜)` for every `2 ≤ a ≤ ∞`. -/
theorem norm_toLp_fin_two_ones_eq_two_rpow_mul_integral_rademacherSin (𝕜 : Type*) [RCLike 𝕜]
    {a : ℝ≥0∞} (ha : 2 ≤ a) :
    ‖WithLp.toLp a (![1, 1] : Fin 2 → 𝕜)‖ =
      (2 : ℝ) ^ a⁻¹.toReal *
        ∫ t in (0 : ℝ)..1,
          ‖∑ j : Fin 2, (rademacherSin (j + 1) t : 𝕜) * (![1, 1] : Fin 2 → 𝕜) j‖ := by
  let _ : NormedSpace ℝ 𝕜 := RestrictScalars.normedSpace ℝ 𝕜 𝕜
  have hr : TauCeti.rademacherMomentKhintchine 1 (![1, 1] : Fin 2 → 𝕜) =
      ∫ t in (0 : ℝ)..1,
        ‖∑ j : Fin 2, (rademacherSin (j + 1) t : 𝕜) * (![1, 1] : Fin 2 → 𝕜) j‖ :=
    rademacherMoment_one_eq_intervalIntegral_rademacherSin (![1, 1] : Fin 2 → 𝕜)
  rw [← hr]
  exact BanachLocalTheory.norm_toLp_fin_two_ones_eq_two_rpow_mul_rademacherMoment_one 𝕜 ha

/-- **Optimality of `2 ^ (a⁻¹.toReal)` in Proposition `\ref{radem-cota-2^1/a}`**:
no constant `C < 2 ^ (a⁻¹.toReal)` can satisfy `\eqref{eq-radem-cota-2^1/a}` for all `N ≥ 1` and
`c : Fin N → 𝕜` (`2 ≤ a ≤ ∞`). -/
theorem not_forall_norm_toLp_le_integral_rademacherSin_of_lt (𝕜 : Type*) [RCLike 𝕜] {a : ℝ≥0∞}
    (ha : 2 ≤ a) {C : ℝ} (hC : C < (2 : ℝ) ^ a⁻¹.toReal) :
    ¬ ∀ (N : ℕ), 1 ≤ N → ∀ (c : Fin N → 𝕜),
        ‖WithLp.toLp a c‖ ≤
          C * ∫ t in (0 : ℝ)..1, ‖∑ j : Fin N, (rademacherSin (j + 1) t : 𝕜) * c j‖ := by
  intro hforall
  have htest := hforall 2 (by omega) (![1, 1] : Fin 2 → 𝕜)
  have heq := norm_toLp_fin_two_ones_eq_two_rpow_mul_integral_rademacherSin 𝕜 ha
  have : Fact (1 ≤ a) := ⟨one_le_two.trans ha⟩
  have hpos_norm : 0 < ‖WithLp.toLp a (![1, 1] : Fin 2 → 𝕜)‖ := by
    rw [norm_pos_iff]
    intro h0
    have := congrFun (congrArg WithLp.ofLp h0) 0
    exact (one_ne_zero : (1 : 𝕜) ≠ 0) (by simp at this)
  rw [heq] at htest hpos_norm
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1,
      ‖∑ j : Fin 2, (rademacherSin (j + 1) t : 𝕜) * (![1, 1] : Fin 2 → 𝕜) j‖ :=
    pos_of_mul_pos_right hpos_norm (Real.rpow_nonneg zero_le_two _)
  have hlt := mul_lt_mul_of_pos_right hC hint_pos
  linarith

end RademacherSinAndProp21

/-! ### 2. Boundary and Diagonal Lemmas -/

section BoundaryAndDiagonal

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma seqFinsetENorm_range_eq_ofReal_norm_toLp {a : ℝ≥0∞} (ha : 0 < a) {N : ℕ}
    (f : ℕ → 𝕜) :
    seqFinsetENorm a (Finset.range N) (fun j ↦ ‖f j‖ₑ) =
      ENNReal.ofReal ‖WithLp.toLp a (fun j : Fin N ↦ f j)‖ := by
  rcases eq_or_ne a ∞ with rfl | ha_top
  · rw [seqFinsetENorm_top, PiLp.norm_eq_ciSup]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      have htop : (Finset.range N).sup (fun i ↦ ‖f i‖ₑ) ≠ ⊤ := by
        rw [ne_eq, Finset.sup_eq_top_iff]
        push Not
        exact fun _ _ ↦ eNorm_ne_top
      refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) ?_
      · let j' : Fin N := ⟨j, Finset.mem_range.1 hj⟩
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          (le_ciSup (f := fun i : Fin N ↦ ‖f i‖) (Finite.bddAbove_range _) j')
      · rw [ENNReal.ofReal_le_iff_le_toReal htop]
        refine ciSup_le fun j ↦ ?_
        have hsup : ‖f j‖ₑ ≤ (Finset.range N).sup (fun i ↦ ‖f i‖ₑ) :=
          Finset.le_sup (f := fun i ↦ ‖f i‖ₑ) (Finset.mem_range.2 j.2)
        have hto := ENNReal.toReal_mono htop hsup
        simpa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using hto
  · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_top
    rw [seqFinsetENorm_of_ne_top ha_top, PiLp.norm_eq_sum ha_pos,
      ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (one_div_nonneg.2 ha_pos.le),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha_pos.le, ofReal_norm]

private lemma norm_sum_rademacher_basisVec_le_one (N : ℕ) (ε : Fin N → ℤˣ) :
    ‖∑ j : Fin N, ((ε j : ℤ) : 𝕜) • basisVec 𝕜 j‖ ≤ 1 := by
  refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun m ↦ ?_
  rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
  by_cases hm : m < N
  · let j₀ : Fin N := ⟨m, hm⟩
    have hsum : (∑ j : Fin N, (((ε j : ℤ) : 𝕜) • basisVec 𝕜 j) m) = ((ε j₀ : ℤ) : 𝕜) := by
      rw [Fintype.sum_eq_single j₀]
      · simp [j₀]
      · intro j hj
        have hne : m ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [basisVec_apply, hne]
    rw [hsum]
    rcases Int.units_eq_one_or (ε j₀) with h1 | h1 <;> simp [h1]
  · have hsum : (∑ j : Fin N, (((ε j : ℤ) : 𝕜) • basisVec 𝕜 j) m) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : m ≠ (j : ℕ) := by omega
      simp [basisVec_apply, hne]
    rw [hsum, norm_zero]
    exact zero_le_one

private lemma sum_rademacherMoment_one_bilin_le (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜))
    (N : ℕ) :
    ∑ k ∈ Finset.range N,
        TauCeti.rademacherMomentKhintchine 1
          (fun j : Fin N ↦ A (basisVec 𝕜 k) (basisVec 𝕜 j)) ≤ ‖A‖ := by
  have hr1 (k : ℕ) :
      TauCeti.rademacherMomentKhintchine 1 (fun j : Fin N ↦ A (basisVec 𝕜 k) (basisVec 𝕜 j)) =
        𝔼 ε : Fin N → ℤˣ,
          ‖A (basisVec 𝕜 k) (∑ j : Fin N, ((ε j : ℤ) : 𝕜) • basisVec 𝕜 j)‖ := by
    rw [TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
    refine Finset.expect_congr rfl fun ε _ ↦ ?_
    rw [Real.rpow_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Int.cast_smul_eq_zsmul 𝕜, Units.smul_def]
  simp_rw [hr1, Finset.expect_eq_sum_div_card, ← Finset.sum_div]
  rw [Finset.sum_comm, ← Finset.expect_eq_sum_div_card]
  have hpt (ε : Fin N → ℤˣ) :
      ∑ k ∈ Finset.range N,
        ‖A (basisVec 𝕜 k) (∑ j : Fin N, ((ε j : ℤ) : 𝕜) • basisVec 𝕜 j)‖ ≤ ‖A‖ := by
    let y : C₀(ℕ, 𝕜) := ∑ j : Fin N, ((ε j : ℤ) : 𝕜) • basisVec 𝕜 j
    let Λ : StrongDual 𝕜 C₀(ℕ, 𝕜) := (ContinuousLinearMap.apply 𝕜 𝕜 y).comp A
    have hsum_le : ∑ k ∈ Finset.range N, ‖Λ (ZeroAtInftyContinuousMap.single k 1)‖ ≤ ‖Λ‖ :=
      ZeroAtInftyContinuousMap.sum_norm_apply_single_one_le Λ (Finset.range N)
    have hΛ_norm : ‖Λ‖ ≤ ‖A‖ := by
      refine ContinuousLinearMap.opNorm_le_bound Λ (norm_nonneg A) fun x ↦ ?_
      simpa [Λ, mul_comm ‖A‖ ‖x‖] using
        (A.le_opNorm₂ x y).trans
          (mul_le_of_le_one_right (mul_nonneg (norm_nonneg A) (norm_nonneg x))
            (norm_sum_rademacher_basisVec_le_one N ε))
    refine (le_trans ?_ hsum_le).trans hΛ_norm
    exact le_of_eq (Finset.sum_congr rfl fun k _ ↦ by simp [Λ, y, basisVec_eq_single_one])
  calc (𝔼 ε : Fin N → ℤˣ,
        ∑ k ∈ Finset.range N,
          ‖A (basisVec 𝕜 k) (∑ j : Fin N, ((ε j : ℤ) : 𝕜) • basisVec 𝕜 j)‖)
      ≤ 𝔼 _ε : Fin N → ℤˣ, ‖A‖ := Finset.expect_le_expect fun ε _ ↦ hpt ε
    _ = ‖A‖ := Finset.expect_const (Finset.univ_nonempty (α := Fin N → ℤˣ)) ‖A‖

/-- **Lemma `\ref{La1^K<=2^1/a}`**: for all `a ∈ [2, ∞]` and every continuous bilinear form
`A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)`, `bilinAnisoENorm a 1 A ≤ 2 ^ (a⁻¹.toReal) * ‖A‖ₑ`. -/
theorem bilinAnisoENorm_le_two_rpow_mul_enorm_of_two_le {a : ℝ≥0∞} (ha : 2 ≤ a)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a 1 A ≤ (2 : ℝ≥0∞) ^ a⁻¹.toReal * ‖A‖ₑ := by
  have ha0 : 0 < a := zero_lt_two.trans_le ha
  have : Fact (1 ≤ a) := ⟨one_le_two.trans ha⟩
  rw [bilinAnisoENorm_eq_iSup_range ha0 zero_lt_one A]
  refine iSup_le fun N ↦ ?_
  rw [seqFinsetENorm_of_ne_top ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, div_self one_ne_zero, ENNReal.rpow_one]
  simp_rw [seqFinsetENorm_range_eq_ofReal_norm_toLp ha0]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
    norm_nonneg (WithLp.toLp a fun j : Fin N ↦ A (basisVec 𝕜 k) (basisVec 𝕜 j))]
  have hsum_le :
      ∑ k ∈ Finset.range N, ‖WithLp.toLp a (fun j : Fin N ↦ A (basisVec 𝕜 k) (basisVec 𝕜 j))‖ ≤
        (2 : ℝ) ^ a⁻¹.toReal * ‖A‖ := by
    calc ∑ k ∈ Finset.range N,
          ‖WithLp.toLp a (fun j : Fin N ↦ A (basisVec 𝕜 k) (basisVec 𝕜 j))‖
        ≤ ∑ k ∈ Finset.range N, (2 : ℝ) ^ a⁻¹.toReal *
            TauCeti.rademacherMomentKhintchine 1
              (fun j : Fin N ↦ A (basisVec 𝕜 k) (basisVec 𝕜 j)) :=
          Finset.sum_le_sum fun k _ ↦
            BanachLocalTheory.norm_toLp_le_two_rpow_mul_rademacherMoment_one ha _
      _ = (2 : ℝ) ^ a⁻¹.toReal * ∑ k ∈ Finset.range N,
            TauCeti.rademacherMomentKhintchine 1
              (fun j : Fin N ↦ A (basisVec 𝕜 k) (basisVec 𝕜 j)) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ a⁻¹.toReal * ‖A‖ :=
          mul_le_mul_of_nonneg_left (sum_rademacherMoment_one_bilin_le A N) (by positivity)
  calc ENNReal.ofReal
        (∑ k ∈ Finset.range N, ‖WithLp.toLp a (fun j : Fin N ↦ A (basisVec 𝕜 k) (basisVec 𝕜 j))‖)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ a⁻¹.toReal * ‖A‖) := ENNReal.ofReal_le_ofReal hsum_le
    _ = (2 : ℝ≥0∞) ^ a⁻¹.toReal * ‖A‖ₑ := by
        rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat, ofReal_norm]

end BoundaryAndDiagonal

section BoundaryAndDiagonalConsts

/-- Optimal-constant corollary of Lemma `\ref{La1^K<=2^1/a}` (`2 ≤ a ≤ ∞`). -/
theorem anisoLittlewoodConst_one_right_le (𝕜 : Type*) [RCLike 𝕜] {a : ℝ≥0∞} (ha : 2 ≤ a) :
    anisoLittlewoodConst 𝕜 a 1 ≤ (2 : ℝ≥0∞) ^ a⁻¹.toReal := by
  let L : ℝ≥0 := ⟨(2 : ℝ) ^ a⁻¹.toReal, by positivity⟩
  have hL : (L : ℝ≥0∞) = (2 : ℝ≥0∞) ^ a⁻¹.toReal := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ((2 : ℝ) ^ a⁻¹.toReal) = _
    rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [← hL]
  refine anisoLittlewoodConst_le_of_isAdmissible
    ((isAdmissibleAniso_iff (𝕜 := 𝕜) a 1 L).2 fun A ↦ ?_)
  rw [hL]
  exact bilinAnisoENorm_le_two_rpow_mul_enorm_of_two_le ha A

end BoundaryAndDiagonalConsts

section BoundaryAndDiagonalForms

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Direct bound `bilinAnisoENorm 1 ∞ A ≤ ‖A‖ₑ` (second half of Remark `\ref{L1infty=Linfty1=1}`).
-/
theorem bilinAnisoENorm_one_top_le (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm 1 ∞ A ≤ ‖A‖ₑ := by
  rw [bilinAnisoENorm_eq_iSup_range zero_lt_one ENNReal.zero_lt_top A]
  refine iSup_le fun N ↦ ?_
  rw [seqFinsetENorm_top]
  refine Finset.sup_le fun k _ ↦ ?_
  rw [seqFinsetENorm_of_ne_top ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, div_self one_ne_zero, ENNReal.rpow_one, ← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [basisVec_eq_single_one] using
    (ZeroAtInftyContinuousMap.sum_norm_apply_single_one_le (A (basisVec 𝕜 k))
      (Finset.range N)).trans (by simpa using A.le_opNorm (basisVec 𝕜 k))

/-- Direct proof of `bilinAnisoENorm 2 2 A ≤ ‖A‖ₑ` for `[RCLike 𝕜]` via Rademacher orthogonality
on `𝕜` and `c₀^* = ℓ₁` (non-circular foundation for Remark `\ref{Lab^K=1;ab>=2}`). -/
theorem bilinAnisoENorm_two_two_le (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm 2 2 A ≤ ‖A‖ₑ := by
  rw [bilinAnisoENorm_eq_iSup_range_of_ne_top zero_lt_two ENNReal.ofNat_ne_top
    zero_lt_two ENNReal.ofNat_ne_top A]
  refine iSup_le fun N ↦ ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, div_self two_ne_zero]
  simp_rw [ENNReal.rpow_one]
  have hsum_sq :
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ ^ (2 : ℝ) ≤
        ‖A‖ ^ 2 := by
    have hrow (k : ℕ) :
        ∑ j ∈ Finset.range N, ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ ^ (2 : ℝ) =
          𝔼 ε : Fin N → ℤˣ,
            ‖A (basisVec 𝕜 k) (∑ j : Fin N, ((ε j : ℤ) : 𝕜) • basisVec 𝕜 j)‖ ^ 2 := by
      let v : Fin N → 𝕜 := fun j ↦ A (basisVec 𝕜 k) (basisVec 𝕜 j)
      have hv_norm : ‖WithLp.toLp 2 v‖ ^ 2 =
          ∑ j ∈ Finset.range N, ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ ^ (2 : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range]
        simpa [v, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ 𝕜) (WithLp.toLp 2 v)
      rw [← hv_norm, ← TauCeti.rademacherSecondMoment_eq_norm_toLp_two 𝕜 v,
        ← TauCeti.rademacherMoment_two_eq_rademacherSecondMoment,
        ← Real.rpow_two (TauCeti.rademacherMomentKhintchine 2 v),
        TauCeti.rademacherMoment_rpow_khintchine two_ne_zero]
      refine Finset.expect_congr rfl fun ε _ ↦ ?_
      rw [Real.rpow_two, map_sum]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [v, Int.cast_smul_eq_zsmul 𝕜, Units.smul_def]
    simp_rw [hrow, Finset.expect_eq_sum_div_card, ← Finset.sum_div]
    rw [Finset.sum_comm, ← Finset.expect_eq_sum_div_card]
    have hpt (ε : Fin N → ℤˣ) :
        ∑ k ∈ Finset.range N,
          ‖A (basisVec 𝕜 k) (∑ j : Fin N, ((ε j : ℤ) : 𝕜) • basisVec 𝕜 j)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
      let y : C₀(ℕ, 𝕜) := ∑ j : Fin N, ((ε j : ℤ) : 𝕜) • basisVec 𝕜 j
      let Λ : StrongDual 𝕜 C₀(ℕ, 𝕜) := (ContinuousLinearMap.apply 𝕜 𝕜 y).comp A
      have hsq_le :
          ∑ k ∈ Finset.range N, ‖A (basisVec 𝕜 k) y‖ ^ 2 ≤
            (∑ k ∈ Finset.range N, ‖A (basisVec 𝕜 k) y‖) ^ 2 :=
        sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
      have hl1 : ∑ k ∈ Finset.range N, ‖A (basisVec 𝕜 k) y‖ ≤ ‖A‖ := by
        have h1 : ∑ k ∈ Finset.range N, ‖A (basisVec 𝕜 k) y‖ =
            ∑ k ∈ Finset.range N, ‖Λ (ZeroAtInftyContinuousMap.single k 1)‖ :=
          Finset.sum_congr rfl fun k _ ↦ by simp [Λ, basisVec_eq_single_one]
        have hΛ : ‖Λ‖ ≤ ‖A‖ := by
          refine ContinuousLinearMap.opNorm_le_bound Λ (norm_nonneg A) fun x ↦ ?_
          simpa [Λ, mul_comm ‖A‖ ‖x‖] using
            (A.le_opNorm₂ x y).trans
              (mul_le_of_le_one_right (mul_nonneg (norm_nonneg A) (norm_nonneg x))
                (norm_sum_rademacher_basisVec_le_one N ε))
        exact (h1.trans_le (ZeroAtInftyContinuousMap.sum_norm_apply_single_one_le Λ _)).trans hΛ
      exact hsq_le.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hl1 2)
    calc (𝔼 ε : Fin N → ℤˣ,
          ∑ k ∈ Finset.range N,
            ‖A (basisVec 𝕜 k) (∑ j : Fin N, ((ε j : ℤ) : 𝕜) • basisVec 𝕜 j)‖ ^ 2)
        ≤ 𝔼 _ε : Fin N → ℤˣ, ‖A‖ ^ 2 := Finset.expect_le_expect fun ε _ ↦ hpt ε
      _ = ‖A‖ ^ 2 := Finset.expect_const (Finset.univ_nonempty (α := Fin N → ℤˣ)) _
  have hof :
      (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
          ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal
          (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
            ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ ^ (2 : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm]
  rw [hof]
  calc ENNReal.ofReal
        (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
          ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ ENNReal.ofReal (‖A‖ ^ 2) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hsum_sq) (by norm_num)
    _ = ‖A‖ₑ := by
        rw [← Real.rpow_natCast ‖A‖ 2,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg A) (by norm_num),
          ← ENNReal.rpow_mul, ofReal_norm]
        norm_num

end BoundaryAndDiagonalForms

section BoundaryAndDiagonalConj

/-- **Remark `\ref{L1infty=Linfty1=1}` (first identity)**: `anisoLittlewoodConst 𝕜 ∞ 1 = 1`. -/
theorem anisoLittlewoodConst_top_one (𝕜 : Type*) [RCLike 𝕜] :
    anisoLittlewoodConst 𝕜 ∞ 1 = 1 :=
  le_antisymm (by simpa using anisoLittlewoodConst_one_right_le 𝕜 (le_top : (2 : ℝ≥0∞) ≤ ∞))
    (one_le_anisoLittlewoodConst ENNReal.zero_lt_top zero_lt_one)

/-- **Remark `\ref{L1infty=Linfty1=1}` (second identity)**: `anisoLittlewoodConst 𝕜 1 ∞ = 1`. -/
theorem anisoLittlewoodConst_one_top (𝕜 : Type*) [RCLike 𝕜] :
    anisoLittlewoodConst 𝕜 1 ∞ = 1 := by
  refine le_antisymm ?_ (one_le_anisoLittlewoodConst zero_lt_one ENNReal.zero_lt_top)
  simpa using anisoLittlewoodConst_le_of_isAdmissible
    ((isAdmissibleAniso_iff (𝕜 := 𝕜) 1 ∞ 1).2 fun A ↦ by simpa using bilinAnisoENorm_one_top_le A)

/-- **Remark `\ref{Lab^K=1;ab>=2}`**: for all `2 ≤ a ≤ ∞` and `2 ≤ b ≤ ∞`,
`anisoLittlewoodConst 𝕜 a b = 1`. -/
theorem anisoLittlewoodConst_eq_one_of_two_le (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ≥0∞}
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    anisoLittlewoodConst 𝕜 a b = 1 := by
  refine le_antisymm ?_
    (one_le_anisoLittlewoodConst (zero_lt_two.trans_le ha) (zero_lt_two.trans_le hb))
  have h22 : anisoLittlewoodConst 𝕜 2 2 ≤ 1 := by
    simpa using anisoLittlewoodConst_le_of_isAdmissible
      ((isAdmissibleAniso_iff (𝕜 := 𝕜) 2 2 1).2 fun A ↦ by simpa using bilinAnisoENorm_two_two_le A)
  exact (anisoLittlewoodConst_mono zero_lt_two ha zero_lt_two hb).trans h22

/-- Extended-real Hölder conjugate exponent `a* = (1 - a⁻¹)⁻¹` on `[1, ∞]`, sending `1 ↦ ∞`,
`∞ ↦ 1`, and finite `a > 1` to `a / (a - 1)`. -/
noncomputable def holderConjENNReal (a : ℝ≥0∞) : ℝ≥0∞ :=
  (1 - a⁻¹)⁻¹

/-- Defining formula for `holderConjENNReal`. -/
theorem holderConjENNReal_def (a : ℝ≥0∞) : holderConjENNReal a = (1 - a⁻¹)⁻¹ := by
  rw [holderConjENNReal]

/-- `holderConjENNReal 1 = ∞`. -/
@[simp]
theorem holderConjENNReal_one : holderConjENNReal 1 = ∞ := by
  simp [holderConjENNReal_def]

/-- `holderConjENNReal ∞ = 1`. -/
@[simp]
theorem holderConjENNReal_top : holderConjENNReal ∞ = 1 := by
  simp [holderConjENNReal_def]

/-- `holderConjENNReal 2 = 2`. -/
@[simp]
theorem holderConjENNReal_two : holderConjENNReal 2 = 2 := by
  rw [holderConjENNReal_def]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 two_ne_zero)
      (by simpa [one_div] using (ENNReal.add_halves 1).symm)
  rw [hsub, inv_inv]

/-- For `1 ≤ a`, `1 ≤ holderConjENNReal a`. -/
theorem one_le_holderConjENNReal {a : ℝ≥0∞} (_ha : 1 ≤ a) : 1 ≤ holderConjENNReal a := by
  rw [holderConjENNReal_def]
  exact ENNReal.one_le_inv.2 tsub_le_self

/-- Reciprocal sum identity `a⁻¹.toReal + (holderConjENNReal a)⁻¹.toReal = 1` for `1 ≤ a ≤ ∞`. -/
theorem inv_toReal_add_inv_holderConjENNReal_toReal {a : ℝ≥0∞} (ha : 1 ≤ a) :
    a⁻¹.toReal + (holderConjENNReal a)⁻¹.toReal = 1 := by
  have hainv_le : a⁻¹ ≤ 1 := ENNReal.inv_le_one.2 ha
  have hainv_top : a⁻¹ ≠ ∞ := (hainv_le.trans_lt ENNReal.one_lt_top).ne
  rw [holderConjENNReal_def, inv_inv, ENNReal.toReal_sub_of_le hainv_le ENNReal.one_ne_top,
    ENNReal.toReal_one]
  ring

/-- Involution property `holderConjENNReal (holderConjENNReal a) = a` for `1 ≤ a ≤ ∞`. -/
theorem holderConjENNReal_involutive {a : ℝ≥0∞} (ha : 1 ≤ a) :
    holderConjENNReal (holderConjENNReal a) = a := by
  have hainv_le : a⁻¹ ≤ 1 := ENNReal.inv_le_one.2 ha
  rw [holderConjENNReal_def, holderConjENNReal_def, inv_inv]
  have hsub : (1 : ℝ≥0∞) - (1 - a⁻¹) = a⁻¹ := by
    refine ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) ?_
    rw [add_comm, tsub_add_cancel_of_le hainv_le]
  rw [hsub, inv_inv]

/-- **Lemma `\ref{Laa^*^K=1}`**: for all `2 ≤ a ≤ ∞` and every continuous bilinear form
`A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)`,
`bilinAnisoENorm a (holderConjENNReal a) A ≤ ‖A‖ₑ`. -/
theorem bilinAnisoENorm_holderConj_le {𝕜 : Type*} [RCLike 𝕜] {a : ℝ≥0∞} (ha : 2 ≤ a)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a (holderConjENNReal a) A ≤ ‖A‖ₑ := by
  rcases eq_or_ne a ∞ with rfl | ha_top
  · simpa using bilinAnisoENorm_le_two_rpow_mul_enorm_of_two_le (le_top : (2 : ℝ≥0∞) ≤ ∞) A
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · simpa using bilinAnisoENorm_two_two_le A
  have ha1 : 1 ≤ a := one_le_two.trans ha
  have ha_real_gt : 2 < a.toReal := by
    simpa using ENNReal.toReal_strict_mono ha_top ha_gt
  have ha_pos : 0 < a.toReal := by linarith
  set θ₀ : ℝ := 1 - 2 / a.toReal
  have hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨sub_pos.2 ((div_lt_one ha_pos).2 ha_real_gt), ?_⟩
    have hdiv : 0 < 2 / a.toReal := div_pos zero_lt_two ha_pos
    dsimp [θ₀]; linarith
  have h2inv_toReal : (2 : ℝ≥0∞)⁻¹.toReal = 1 / 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring
  have ha_eq : a⁻¹.toReal = θ₀ * (∞ : ℝ≥0∞)⁻¹.toReal + (1 - θ₀) * (2 : ℝ≥0∞)⁻¹.toReal := by
    rw [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, zero_add, ENNReal.toReal_inv, h2inv_toReal]
    dsimp [θ₀]; field_simp [ha_pos.ne']; ring
  have hb_eq : (holderConjENNReal a)⁻¹.toReal =
      θ₀ * (1 : ℝ≥0∞)⁻¹.toReal + (1 - θ₀) * (2 : ℝ≥0∞)⁻¹.toReal := by
    have hconj := inv_toReal_add_inv_holderConjENNReal_toReal ha1
    rw [inv_one, ENNReal.toReal_one, mul_one, h2inv_toReal]
    have hainv : a⁻¹.toReal = a.toReal⁻¹ := ENNReal.toReal_inv a
    dsimp [θ₀]
    linarith [hconj, hainv, show (1 - (1 - 2 / a.toReal)) * (1 / 2 : ℝ) = a.toReal⁻¹ by
      field_simp [ha_pos.ne']; ring]
  have hinterp := bilinAnisoENorm_le_rpow_mul_rpow_of_one_le le_top one_le_two le_rfl one_le_two
    ha1 (one_le_holderConjENNReal ha1) hθ₀ ha_eq hb_eq A
  have htop1 : bilinAnisoENorm ∞ 1 A ≤ ‖A‖ₑ := by
    simpa using bilinAnisoENorm_le_two_rpow_mul_enorm_of_two_le (le_top : (2 : ℝ≥0∞) ≤ ∞) A
  have h22 : bilinAnisoENorm 2 2 A ≤ ‖A‖ₑ := bilinAnisoENorm_two_two_le A
  calc bilinAnisoENorm a (holderConjENNReal a) A
      ≤ bilinAnisoENorm ∞ 1 A ^ θ₀ * bilinAnisoENorm 2 2 A ^ (1 - θ₀) := hinterp
    _ ≤ ‖A‖ₑ ^ θ₀ * ‖A‖ₑ ^ (1 - θ₀) :=
        mul_le_mul (ENNReal.rpow_le_rpow htop1 hθ₀.1.le)
          (ENNReal.rpow_le_rpow h22 (sub_nonneg.2 hθ₀.2.le)) bot_le bot_le
    _ = ‖A‖ₑ := by
        rcases eq_or_ne ‖A‖ₑ 0 with h0 | hne0
        · rw [h0, ENNReal.zero_rpow_of_pos hθ₀.1, zero_mul]
        · rw [← ENNReal.rpow_add _ _ hne0 eNorm_ne_top, add_sub_cancel, ENNReal.rpow_one]

/-- Optimal-constant form of Lemma `\ref{Laa^*^K=1}` (`2 ≤ a ≤ ∞`). -/
theorem anisoLittlewoodConst_holderConj_eq_one (𝕜 : Type*) [RCLike 𝕜] {a : ℝ≥0∞} (ha : 2 ≤ a) :
    anisoLittlewoodConst 𝕜 a (holderConjENNReal a) = 1 := by
  refine le_antisymm ?_
    (one_le_anisoLittlewoodConst (zero_lt_two.trans_le ha)
      (zero_lt_one.trans_le (one_le_holderConjENNReal (one_le_two.trans ha))))
  simpa using anisoLittlewoodConst_le_of_isAdmissible
    ((isAdmissibleAniso_iff (𝕜 := 𝕜) a (holderConjENNReal a) 1).2 fun A ↦ by
      simpa using bilinAnisoENorm_holderConj_le ha A)

end BoundaryAndDiagonalConj

/-! ### 3. Equation `\eqref{Lab^R-incomplete}` and Theorem `\ref{main-Lab^R}` -/

section MainRealTheorem

private lemma ennreal_ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private lemma two_inv_toReal : (2 : ℝ≥0∞)⁻¹.toReal = 1 / 2 := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring

/-- Upper bound in Region `RII` (`1 ≤ a ≤ 2`, `1 ≤ b ≤ 2`, `1/a + 1/b ≤ 3/2`) over any
`[RCLike 𝕜]`, proved by convex-hull interpolation of `(2, 2)`, `(2, 1)`, and `(1, 2)`. -/
theorem bilinAnisoENorm_le_two_rpow_of_le_two {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ≥0∞}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (hab : a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A ≤ (2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
  have h21 : bilinAnisoENorm 2 1 A ≤ (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖A‖ₑ := by
    simpa [two_inv_toReal] using
      bilinAnisoENorm_le_two_rpow_mul_enorm_of_two_le (le_rfl : (2 : ℝ≥0∞) ≤ 2) A
  have h12 : bilinAnisoENorm 1 2 A ≤ (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖A‖ₑ := by
    calc bilinAnisoENorm 1 2 A
        ≤ bilinAnisoENorm 2 1 (bilinFlip A) :=
          bilinAnisoENorm_le_bilinFlip zero_lt_one one_le_two (by norm_num) A
      _ ≤ (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖bilinFlip A‖ₑ := by
          simpa [two_inv_toReal] using
            bilinAnisoENorm_le_two_rpow_mul_enorm_of_two_le (le_rfl : (2 : ℝ≥0∞) ≤ 2) (bilinFlip A)
      _ = (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖A‖ₑ := by rw [enorm_bilinFlip]
  -- Edge Bound along `1/a₀ + 1/b₀ = 3/2` (`a₀, b₀ ∈ [1, 2]`)
  have hedge : ∀ {a₀ b₀ : ℝ≥0∞}, 1 ≤ a₀ → a₀ ≤ 2 → 1 ≤ b₀ → b₀ ≤ 2 →
      a₀⁻¹.toReal + b₀⁻¹.toReal = 3 / 2 →
      bilinAnisoENorm a₀ b₀ A ≤ (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖A‖ₑ := by
    intro a₀ b₀ ha₀1 ha₀2 hb₀1 hb₀2 hsum
    have ha₀_inv_top : a₀⁻¹ ≠ ∞ := ((ENNReal.inv_le_one.2 ha₀1).trans_lt ENNReal.one_lt_top).ne
    have hb₀_inv_top : b₀⁻¹ ≠ ∞ := ((ENNReal.inv_le_one.2 hb₀1).trans_lt ENNReal.one_lt_top).ne
    have ha₀_inv_ge : (1 / 2 : ℝ) ≤ a₀⁻¹.toReal := by
      have hle := ENNReal.toReal_mono ha₀_inv_top (ENNReal.inv_le_inv.2 ha₀2)
      rwa [two_inv_toReal] at hle
    have ha₀_inv_le : a₀⁻¹.toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.2 ha₀1)
    rcases eq_or_lt_of_le ha₀_inv_ge with heq_half | hgt_half
    · have ha₀_eq : a₀ = 2 := by
        have h1 : a₀⁻¹ = 2⁻¹ := by
          rw [← ENNReal.ofReal_toReal ha₀_inv_top, ← heq_half, ennreal_ofReal_half]
        exact inv_injective h1
      have hb₀_eq : b₀ = 1 := by
        have hb_inv : b₀⁻¹.toReal = 1 := by linarith
        have h1 : b₀⁻¹ = 1⁻¹ := by
          rw [← ENNReal.ofReal_toReal hb₀_inv_top, hb_inv, ENNReal.ofReal_one, inv_one]
        exact inv_injective h1
      subst ha₀_eq hb₀_eq; exact h21
    rcases eq_or_lt_of_le ha₀_inv_le with heq_one | hlt_one
    · have ha₀_eq : a₀ = 1 := by
        have h1 : a₀⁻¹ = 1⁻¹ := by
          rw [← ENNReal.ofReal_toReal ha₀_inv_top, heq_one, ENNReal.ofReal_one, inv_one]
        exact inv_injective h1
      have hb₀_eq : b₀ = 2 := by
        have hb_inv : b₀⁻¹.toReal = 1 / 2 := by linarith
        have h1 : b₀⁻¹ = 2⁻¹ := by
          rw [← ENNReal.ofReal_toReal hb₀_inv_top, hb_inv, ennreal_ofReal_half]
        exact inv_injective h1
      subst ha₀_eq hb₀_eq; exact h12
    set t : ℝ := 2 - 2 * a₀⁻¹.toReal
    have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have ha₀_eq : a₀⁻¹.toReal = t * (2 : ℝ≥0∞)⁻¹.toReal + (1 - t) * (1 : ℝ≥0∞)⁻¹.toReal := by
      rw [two_inv_toReal, inv_one, ENNReal.toReal_one]
      dsimp [t]; ring
    have hb₀_eq : b₀⁻¹.toReal = t * (1 : ℝ≥0∞)⁻¹.toReal + (1 - t) * (2 : ℝ≥0∞)⁻¹.toReal := by
      rw [two_inv_toReal, inv_one, ENNReal.toReal_one]
      dsimp [t]; linarith
    have hinterp := bilinAnisoENorm_le_rpow_mul_rpow_of_one_le one_le_two le_rfl le_rfl one_le_two
      ha₀1 hb₀1 ht ha₀_eq hb₀_eq A
    set C : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖A‖ₑ
    have hC_top : C ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofNat_ne_top)
        eNorm_ne_top
    calc bilinAnisoENorm a₀ b₀ A
        ≤ bilinAnisoENorm 2 1 A ^ t * bilinAnisoENorm 1 2 A ^ (1 - t) := hinterp
      _ ≤ C ^ t * C ^ (1 - t) :=
          mul_le_mul (ENNReal.rpow_le_rpow h21 ht.1.le)
            (ENNReal.rpow_le_rpow h12 (sub_nonneg.2 ht.2.le)) bot_le bot_le
      _ = C := by
          rcases eq_or_ne C 0 with h0 | hne0
          · rw [h0, ENNReal.zero_rpow_of_pos ht.1, zero_mul]
          · rw [← ENNReal.rpow_add _ _ hne0 hC_top, add_sub_cancel, ENNReal.rpow_one]
  -- Now interpolate between `(2, 2)` and the boundary segment `1/a₀ + 1/b₀ = 3/2`
  have ha_inv_top : a⁻¹ ≠ ∞ := ((ENNReal.inv_le_one.2 ha1).trans_lt ENNReal.one_lt_top).ne
  have hb_inv_top : b⁻¹ ≠ ∞ := ((ENNReal.inv_le_one.2 hb1).trans_lt ENNReal.one_lt_top).ne
  have ha_inv_ge : (1 / 2 : ℝ) ≤ a⁻¹.toReal := by
    have hle := ENNReal.toReal_mono ha_inv_top (ENNReal.inv_le_inv.2 ha2)
    rwa [two_inv_toReal] at hle
  have hb_inv_ge : (1 / 2 : ℝ) ≤ b⁻¹.toReal := by
    have hle := ENNReal.toReal_mono hb_inv_top (ENNReal.inv_le_inv.2 hb2)
    rwa [two_inv_toReal] at hle
  set s : ℝ := a⁻¹.toReal + b⁻¹.toReal - 1
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs_half : s ≤ 1 / 2 := by dsimp [s]; linarith
  rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
  · have ha_eq2 : a = 2 := by
      have h : a⁻¹.toReal = 1 / 2 := by dsimp [s] at hs_zero; linarith
      have h1 : a⁻¹ = 2⁻¹ := by
        rw [← ENNReal.ofReal_toReal ha_inv_top, h, ennreal_ofReal_half]
      exact inv_injective h1
    have hb_eq2 : b = 2 := by
      have h : b⁻¹.toReal = 1 / 2 := by dsimp [s] at hs_zero; linarith
      have h1 : b⁻¹ = 2⁻¹ := by
        rw [← ENNReal.ofReal_toReal hb_inv_top, h, ennreal_ofReal_half]
      exact inv_injective h1
    subst ha_eq2 hb_eq2
    simpa [← hs_zero] using bilinAnisoENorm_two_two_le A
  rcases eq_or_lt_of_le hs_half with hs_eq_half | hs_lt_half
  · have hsum32 : a⁻¹.toReal + b⁻¹.toReal = 3 / 2 := by dsimp [s] at hs_eq_half; linarith
    simpa [hs_eq_half] using hedge ha1 ha2 hb1 hb2 hsum32
  set θ : ℝ := 2 * s
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  set u₀ : ℝ := 1 / 2 + (a⁻¹.toReal - 1 / 2) / θ
  set v₀ : ℝ := 1 / 2 + (b⁻¹.toReal - 1 / 2) / θ
  have hu₀_ge : 1 / 2 ≤ u₀ := by
    dsimp [u₀]; linarith [div_nonneg (sub_nonneg.2 ha_inv_ge) hθ.1.le]
  have hv₀_ge : 1 / 2 ≤ v₀ := by
    dsimp [v₀]; linarith [div_nonneg (sub_nonneg.2 hb_inv_ge) hθ.1.le]
  have huv_sum : u₀ + v₀ = 3 / 2 := by
    dsimp [u₀, v₀, θ, s]
    have hs_ne : a⁻¹.toReal + b⁻¹.toReal - 1 ≠ 0 := hs_pos.ne'
    field_simp [hs_ne]; ring
  have hu₀_le : u₀ ≤ 1 := by linarith
  have hv₀_le : v₀ ≤ 1 := by linarith
  set a₀ : ℝ≥0∞ := (ENNReal.ofReal u₀)⁻¹
  set b₀ : ℝ≥0∞ := (ENNReal.ofReal v₀)⁻¹
  have ha₀_inv : a₀⁻¹ = ENNReal.ofReal u₀ := inv_inv _
  have hb₀_inv : b₀⁻¹ = ENNReal.ofReal v₀ := inv_inv _
  have ha₀1 : 1 ≤ a₀ := by
    rw [← ENNReal.inv_le_one, ha₀_inv]
    exact ENNReal.ofReal_le_one.2 hu₀_le
  have ha₀2 : a₀ ≤ 2 := by
    rw [← ENNReal.inv_le_inv, ha₀_inv, ← ennreal_ofReal_half]
    exact ENNReal.ofReal_le_ofReal hu₀_ge
  have hb₀1 : 1 ≤ b₀ := by
    rw [← ENNReal.inv_le_one, hb₀_inv]
    exact ENNReal.ofReal_le_one.2 hv₀_le
  have hb₀2 : b₀ ≤ 2 := by
    rw [← ENNReal.inv_le_inv, hb₀_inv, ← ennreal_ofReal_half]
    exact ENNReal.ofReal_le_ofReal hv₀_ge
  have ha₀_toReal : a₀⁻¹.toReal = u₀ := by
    rw [ha₀_inv, ENNReal.toReal_ofReal (by linarith)]
  have hb₀_toReal : b₀⁻¹.toReal = v₀ := by
    rw [hb₀_inv, ENNReal.toReal_ofReal (by linarith)]
  have ha_eq : a⁻¹.toReal = θ * a₀⁻¹.toReal + (1 - θ) * (2 : ℝ≥0∞)⁻¹.toReal := by
    rw [ha₀_toReal, two_inv_toReal]
    dsimp [u₀]; field_simp [hθ.1.ne']; ring
  have hb_eq : b⁻¹.toReal = θ * b₀⁻¹.toReal + (1 - θ) * (2 : ℝ≥0∞)⁻¹.toReal := by
    rw [hb₀_toReal, two_inv_toReal]
    dsimp [v₀]; field_simp [hθ.1.ne']; ring
  have hinterp := bilinAnisoENorm_le_rpow_mul_rpow_of_one_le ha₀1 one_le_two hb₀1 one_le_two
    ha1 hb1 hθ ha_eq hb_eq A
  have hbnd0 : bilinAnisoENorm a₀ b₀ A ≤ (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖A‖ₑ :=
    hedge ha₀1 ha₀2 hb₀1 hb₀2 (by rw [ha₀_toReal, hb₀_toReal, huv_sum])
  have hbnd22 : bilinAnisoENorm 2 2 A ≤ ‖A‖ₑ := bilinAnisoENorm_two_two_le A
  calc bilinAnisoENorm a b A
      ≤ bilinAnisoENorm a₀ b₀ A ^ θ * bilinAnisoENorm 2 2 A ^ (1 - θ) := hinterp
    _ ≤ ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖A‖ₑ) ^ θ * ‖A‖ₑ ^ (1 - θ) :=
        mul_le_mul (ENNReal.rpow_le_rpow hbnd0 hθ.1.le)
          (ENNReal.rpow_le_rpow hbnd22 (sub_nonneg.2 hθ.2.le)) bot_le bot_le
    _ = ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ θ * (‖A‖ₑ ^ θ * ‖A‖ₑ ^ (1 - θ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.1.le, mul_assoc]
    _ = (2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
        rw [← ENNReal.rpow_mul]
        have hexp : (1 / 2 : ℝ) * θ = a⁻¹.toReal + b⁻¹.toReal - 1 := by
          dsimp [θ, s]; ring
        rw [hexp]
        rcases eq_or_ne ‖A‖ₑ 0 with h0 | hne0
        · rw [h0, ENNReal.zero_rpow_of_pos hθ.1, zero_mul, mul_zero]
        · rw [← ENNReal.rpow_add _ _ hne0 eNorm_ne_top, add_sub_cancel, ENNReal.rpow_one]

/-- **Equation `\eqref{Lab^R-incomplete}`**: for `a, b ∈ [1, 2]` with `1/a + 1/b ≤ 3/2`,
`anisoLittlewoodConst ℝ a b = 2 ^ (a⁻¹.toReal + b⁻¹.toReal - 1)`. -/
theorem anisoLittlewoodConst_real_eq_of_le_two {a b : ℝ≥0∞} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2) (hab : a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2) :
    anisoLittlewoodConst ℝ a b = (2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) := by
  refine le_antisymm ?_
    (two_rpow_inv_add_inv_sub_one_le_anisoLittlewoodConst_real
      (zero_lt_one.trans_le ha1) (zero_lt_one.trans_le hb1))
  let L : ℝ≥0 := ⟨(2 : ℝ) ^ (a⁻¹.toReal + b⁻¹.toReal - 1), by positivity⟩
  have hL : (L : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ((2 : ℝ) ^ (a⁻¹.toReal + b⁻¹.toReal - 1)) = _
    rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [← hL]
  refine anisoLittlewoodConst_le_of_isAdmissible
    ((isAdmissibleAniso_iff (𝕜 := ℝ) a b L).2 fun A ↦ ?_)
  rw [hL]
  exact bilinAnisoENorm_le_two_rpow_of_le_two ha1 ha2 hb1 hb2 hab A

/-- Region `RIII` upper bound (`2 ≤ a ≤ ∞`, `1 ≤ b ≤ a*`):
`bilinAnisoENorm a b A ≤ 2 ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ` for all `[RCLike 𝕜]`. -/
private lemma bilinAnisoENorm_le_region_RIII {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ≥0∞}
    (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hba : b ≤ holderConjENNReal a)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A ≤ (2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
  have ha1 : 1 ≤ a := one_le_two.trans ha2
  rcases eq_or_lt_of_le hb1 with rfl | hb_gt1
  · simpa [inv_one, ENNReal.toReal_one] using
      bilinAnisoENorm_le_two_rpow_mul_enorm_of_two_le ha2 A
  rcases eq_or_lt_of_le hba with rfl | hb_lt_conj
  · rw [inv_toReal_add_inv_holderConjENNReal_toReal ha1, sub_self, ENNReal.rpow_zero, one_mul]
    exact bilinAnisoENorm_holderConj_le ha2 A
  have ha_ne_top : a ≠ ∞ := by
    intro htop
    subst htop
    simp only [holderConjENNReal_top] at hb_lt_conj
    exact (hb_gt1.trans hb_lt_conj).false
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos (zero_lt_two.trans_le ha2).ne' ha_ne_top
  have hbinv_lt1 : b⁻¹.toReal < 1 := by
    have hlt : b⁻¹ < 1 := ENNReal.inv_lt_one.2 hb_gt1
    have htop : b⁻¹ ≠ ∞ := (hlt.trans ENNReal.one_lt_top).ne
    simpa using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).2 hlt
  have hconj_lt_binv : (holderConjENNReal a)⁻¹.toReal < b⁻¹.toReal := by
    have hconj_ne0 : holderConjENNReal a ≠ 0 :=
      (zero_lt_one.trans_le (one_le_holderConjENNReal ha1)).ne'
    have hlt : (holderConjENNReal a)⁻¹ < b⁻¹ :=
      ENNReal.inv_lt_inv.2 hb_lt_conj
    have htop1 : (holderConjENNReal a)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hconj_ne0
    have htop2 : b⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hb1).ne'
    exact (ENNReal.toReal_lt_toReal htop1 htop2).2 hlt
  have hsum_gt1 : 1 < a⁻¹.toReal + b⁻¹.toReal := by
    linarith [inv_toReal_add_inv_holderConjENNReal_toReal ha1, hconj_lt_binv]
  have hainv_pos : 0 < a⁻¹.toReal := by
    rw [ENNReal.toReal_inv]; exact inv_pos.2 ha_pos
  set θ₁ : ℝ := (a⁻¹.toReal + b⁻¹.toReal - 1) / a⁻¹.toReal
  have hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith) hainv_pos, (div_lt_one hainv_pos).2 (by linarith)⟩
  have ha_eq : a⁻¹.toReal = θ₁ * a⁻¹.toReal + (1 - θ₁) * a⁻¹.toReal := by ring
  have hb_eq : b⁻¹.toReal =
      θ₁ * (1 : ℝ≥0∞)⁻¹.toReal + (1 - θ₁) * (holderConjENNReal a)⁻¹.toReal := by
    have hconj := inv_toReal_add_inv_holderConjENNReal_toReal ha1
    rw [inv_one, ENNReal.toReal_one, mul_one]
    have hconj_eq : (holderConjENNReal a)⁻¹.toReal = 1 - a⁻¹.toReal := by linarith
    rw [hconj_eq]
    dsimp [θ₁]
    field_simp [hainv_pos.ne']
    ring
  have hinterp := bilinAnisoENorm_le_rpow_mul_rpow_of_one_le ha1 ha1 le_rfl
    (one_le_holderConjENNReal ha1) ha1 hb1 hθ₁ ha_eq hb_eq A
  have ha1_bnd := bilinAnisoENorm_le_two_rpow_mul_enorm_of_two_le ha2 A
  have hconj_bnd := bilinAnisoENorm_holderConj_le ha2 A
  calc bilinAnisoENorm a b A
      ≤ bilinAnisoENorm a 1 A ^ θ₁ * bilinAnisoENorm a (holderConjENNReal a) A ^ (1 - θ₁) :=
        hinterp
    _ ≤ ((2 : ℝ≥0∞) ^ a⁻¹.toReal * ‖A‖ₑ) ^ θ₁ * ‖A‖ₑ ^ (1 - θ₁) :=
        mul_le_mul (ENNReal.rpow_le_rpow ha1_bnd hθ₁.1.le)
          (ENNReal.rpow_le_rpow hconj_bnd (sub_nonneg.2 hθ₁.2.le)) bot_le bot_le
    _ = ((2 : ℝ≥0∞) ^ a⁻¹.toReal) ^ θ₁ * (‖A‖ₑ ^ θ₁ * ‖A‖ₑ ^ (1 - θ₁)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ₁.1.le, mul_assoc]
    _ = (2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
        rw [← ENNReal.rpow_mul]
        have hexp : a⁻¹.toReal * θ₁ = a⁻¹.toReal + b⁻¹.toReal - 1 := by
          dsimp [θ₁]; exact mul_div_cancel₀ _ hainv_pos.ne'
        rw [hexp]
        rcases eq_or_ne ‖A‖ₑ 0 with h0 | hne0
        · rw [h0, ENNReal.zero_rpow_of_pos hθ₁.1, zero_mul, mul_zero]
        · rw [← ENNReal.rpow_add _ _ hne0 eNorm_ne_top, add_sub_cancel, ENNReal.rpow_one]

/-- Region `RIV` upper bound (`1 ≤ a ≤ 2`, `2 ≤ b ≤ a*`):
`bilinAnisoENorm a b A ≤ 2 ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ` for all `[RCLike 𝕜]`. -/
private lemma bilinAnisoENorm_le_region_RIV {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ≥0∞}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb2 : 2 ≤ b) (hba : b ≤ holderConjENNReal a)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A ≤ (2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
  rcases eq_or_lt_of_le (le_top : b ≤ ∞) with rfl | hb_lt_top
  · have ha_eq1 : a = 1 := by
      refine le_antisymm ?_ ha1
      by_contra hgt1
      push Not at hgt1
      have hainv_lt1 : a⁻¹ < 1 := ENNReal.inv_lt_one.2 hgt1
      have hsub_pos : 0 < (1 : ℝ≥0∞) - a⁻¹ := tsub_pos_iff_lt.2 hainv_lt1
      have hconj_lt_top : holderConjENNReal a < ∞ := by
        rw [holderConjENNReal_def]
        exact ENNReal.inv_lt_top.2 hsub_pos
      exact (hba.trans_lt hconj_lt_top).false
    subst ha_eq1
    simpa using bilinAnisoENorm_one_top_le A
  · have hab_conj : a ≤ holderConjENNReal b := by
      rw [← holderConjENNReal_involutive ha1]
      rw [holderConjENNReal_def, holderConjENNReal_def]
      exact ENNReal.inv_le_inv.2 (tsub_le_tsub_left (ENNReal.inv_le_inv.2 hba) 1)
    calc bilinAnisoENorm a b A
        ≤ bilinAnisoENorm b a (bilinFlip A) :=
          bilinAnisoENorm_le_bilinFlip (zero_lt_one.trans_le ha1) (ha2.trans hb2) hb_lt_top A
      _ ≤ (2 : ℝ≥0∞) ^ (b⁻¹.toReal + a⁻¹.toReal - 1) * ‖bilinFlip A‖ₑ :=
          bilinAnisoENorm_le_region_RIII hb2 ha1 hab_conj (bilinFlip A)
      _ = (2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
          rw [add_comm b⁻¹.toReal, enorm_bilinFlip]

/-- **Upper bound of Theorem `\ref{main-Lab^R}` over `𝕜 ∈ {ℝ, ℂ}`**:
for all `a, b ∈ [1, ∞]` with `1/a + 1/b ≤ 3/2` and every continuous bilinear form
`A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)`,
`bilinAnisoENorm a b A ≤ 2 ^ max 0 (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ`. -/
theorem bilinAnisoENorm_le_two_rpow_max_mul_enorm {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ≥0∞}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A ≤
      (2 : ℝ≥0∞) ^ max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
  rcases le_total (holderConjENNReal a) b with hRI | hnotRI
  · -- Region `RI`: `b ≥ a*`, i.e., `1/a + 1/b ≤ 1`
    have hbinv_le : b⁻¹.toReal ≤ (holderConjENNReal a)⁻¹.toReal := by
      have htop : (holderConjENNReal a)⁻¹ ≠ ∞ :=
        ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (one_le_holderConjENNReal ha1)).ne'
      exact ENNReal.toReal_mono htop (ENNReal.inv_le_inv.2 hRI)
    have hsum_le1 : a⁻¹.toReal + b⁻¹.toReal ≤ 1 := by
      linarith [inv_toReal_add_inv_holderConjENNReal_toReal ha1, hbinv_le]
    have hmax : max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1) = 0 :=
      max_eq_left (by linarith)
    rw [hmax, ENNReal.rpow_zero, one_mul]
    have hmono : bilinAnisoENorm a b A ≤ bilinAnisoENorm a (holderConjENNReal a) A :=
      bilinAnisoENorm_mono (zero_lt_one.trans_le ha1) le_rfl
        (zero_lt_one.trans_le (one_le_holderConjENNReal ha1)) hRI A
    refine hmono.trans ?_
    rcases le_total 2 a with ha2 | ha2
    · exact bilinAnisoENorm_holderConj_le ha2 A
    · have hconj2 : 2 ≤ holderConjENNReal a := by
        rw [← holderConjENNReal_two, holderConjENNReal_def, holderConjENNReal_def]
        exact ENNReal.inv_le_inv.2 (tsub_le_tsub_left (ENNReal.inv_le_inv.2 ha2) 1)
      have h := bilinAnisoENorm_le_region_RIV ha1 ha2 hconj2 le_rfl A
      rwa [inv_toReal_add_inv_holderConjENNReal_toReal ha1, sub_self, ENNReal.rpow_zero,
        one_mul] at h
  · -- Regions `RII`, `RIII`, `RIV`: `b ≤ a*`, i.e., `1/a + 1/b ≥ 1`
    have hconj_le : (holderConjENNReal a)⁻¹.toReal ≤ b⁻¹.toReal := by
      have htop : b⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hb1).ne'
      exact ENNReal.toReal_mono htop (ENNReal.inv_le_inv.2 hnotRI)
    have hsum_ge1 : 1 ≤ a⁻¹.toReal + b⁻¹.toReal := by
      linarith [inv_toReal_add_inv_holderConjENNReal_toReal ha1, hconj_le]
    have hmax : max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1) = a⁻¹.toReal + b⁻¹.toReal - 1 :=
      max_eq_right (by linarith)
    rw [hmax]
    rcases le_total a 2 with ha2 | ha2
    · rcases le_total b 2 with hb2 | hb2
      · -- Region `RII`
        exact bilinAnisoENorm_le_two_rpow_of_le_two ha1 ha2 hb1 hb2 hab A
      · -- Region `RIV`
        exact bilinAnisoENorm_le_region_RIV ha1 ha2 hb2 hnotRI A
    · -- Region `RIII`
      exact bilinAnisoENorm_le_region_RIII ha2 hb1 hnotRI A

/-- Optimal-constant upper bound `anisoLittlewoodConst 𝕜 a b ≤ 2 ^ max 0 (1/a + 1/b - 1)`
for all `a, b ∈ [1, ∞]` with `1/a + 1/b ≤ 3/2` and `[RCLike 𝕜]`. -/
theorem anisoLittlewoodConst_le_two_rpow_max (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ≥0∞}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2) :
    anisoLittlewoodConst 𝕜 a b ≤
      (2 : ℝ≥0∞) ^ max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1) := by
  let L : ℝ≥0 := ⟨(2 : ℝ) ^ max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1), by positivity⟩
  have hL : (L : ℝ≥0∞) = (2 : ℝ≥0∞) ^ max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ((2 : ℝ) ^ max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1)) = _
    rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [← hL]
  refine anisoLittlewoodConst_le_of_isAdmissible
    ((isAdmissibleAniso_iff (𝕜 := 𝕜) a b L).2 fun A ↦ ?_)
  rw [hL]
  exact bilinAnisoENorm_le_two_rpow_max_mul_enorm ha1 hb1 hab A

/-- **Theorem `\ref{main-Lab^R}` (complete sharp real anisotropic Littlewood's `4/3` constants)**:
for all `a, b ∈ [1, ∞]` with `1/a + 1/b ≤ 3/2`,
`anisoLittlewoodConst ℝ a b = (2 : ℝ≥0∞) ^ max 0 (a⁻¹.toReal + b⁻¹.toReal - 1)`. -/
theorem anisoLittlewoodConst_real_eq_two_rpow_max {a b : ℝ≥0∞}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2) :
    anisoLittlewoodConst ℝ a b =
      (2 : ℝ≥0∞) ^ max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1) := by
  refine le_antisymm (anisoLittlewoodConst_le_two_rpow_max ℝ ha1 hb1 hab) ?_
  rcases le_total 0 (a⁻¹.toReal + b⁻¹.toReal - 1) with hge0 | hle0
  · rw [max_eq_right hge0]
    exact two_rpow_inv_add_inv_sub_one_le_anisoLittlewoodConst_real
      (zero_lt_one.trans_le ha1) (zero_lt_one.trans_le hb1)
  · rw [max_eq_left hle0, ENNReal.rpow_zero]
    exact one_le_anisoLittlewoodConst (zero_lt_one.trans_le ha1) (zero_lt_one.trans_le hb1)

end MainRealTheorem

end Papers.arxiv_2407_06804

end
