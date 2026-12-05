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

public import Papers.arxiv_2407_06804.ComplexAnisotropic
public import PaperLib.Analysis.BanachLocalTheory.SteinhausKhintchine
public import PaperLib.Analysis.CompactAbelianProjection.Weissler

/-!
# Variants of Khinchin's Inequality for Steinhaus Variables (`S_r = L_{1,r}^ℂ = L_{r,1}^ℂ`)

This module formalizes Section 3 of Caro-Montoya, Núñez-Alarcón, and Serrano-Rodríguez
(`arXiv:2407.06804`):

1. **Rademacher sign-expectation and iterated `[0, 2π]` Steinhaus integral identities**:
   Equation `\eqref{eq-E_2(a)}` (`norm_toLp_le_two_rpow_mul_expect_signs`) and Equation
   `\eqref{int-E_2(a)}` (`steinhausMoment_one_eq_iteratedTwoPiIntegral`).
2. **Optimal Steinhaus Khintchine constants `S_r` (`\eqref{def-Sr}`)**:
   `IsSteinhausKhintchineConst`, `steinhausKhintchineConst`, `1 ≤ S_r ≤ 2 / √π`, and Sawa's
   exact evaluation `S_2 = 2 / √π` (`steinhausKhintchineConst_two_eq_sawaConst`).
3. **Discretized roots-of-unity bilinear norm `‖A‖_M` and phase invariance**:
   Proposition `\ref{cota-||A||_M}` (`‖A‖_M ≤ ‖A‖ ≤ sec(π/M) ‖A‖_M` for `M ≥ 3`),
   discrete Steinhaus averages `E_M(a)` (`\eqref{def-E_M(a)}`), the continuous limit
   `\eqref{E_M-tends-to-E}` (`lim_{M → ∞} E_M(a) = E |∑ a_j ε_j|`), and Lemma
   `\ref{E_M(a)=E_M(aw)}` (`E_M(a) = E_M(a w)` for `w ∈ T_M^N`, `M ≥ 2`).
4. **Blei--Khinchin inequality and identification `S_r = L_{1,r}^ℂ = L_{r,1}^ℂ`**:
   Theorem `\ref{blei-khinchin}` (`‖a‖_r ≤ L_{1,r}^ℂ sec(π/M) E_M(a)` for `r ∈ [2, ∞]`, `M ≥ 3`),
   Remark `\ref{EM(a),M=2}` (`‖a‖_r ≤ L_{1,r}^ℝ E_2(a)`), Corollary `\ref{S_r<=L1r}`
   (`S_r ≤ L_{1,r}^ℂ`), Lemma `\ref{L_r1<=S_r}` (`L_{r,1}^ℂ ≤ S_r`), Theorem
   `\ref{Sr=L1r^C=Lr1^C}` (`S_r = L_{1,r}^ℂ = L_{r,1}^ℂ` for all `r ∈ [2, ∞]`), and Equation
   `\eqref{L_12^C;L_21^C}` (`L_{1,2}^ℂ = L_{2,1}^ℂ = 2 / √π`).

## Main declarations

- `Papers.arxiv_2407_06804.norm_toLp_le_two_rpow_mul_expect_signs`,
  `steinhausMoment_one_eq_iteratedTwoPiIntegral`: Equations `\eqref{eq-E_2(a)}` and
  `\eqref{int-E_2(a)}`.
- `IsSteinhausKhintchineConst`, `steinhausKhintchineConst`,
  `one_le_steinhausKhintchineConst`, `steinhausKhintchineConst_le_sawaConst`,
  `steinhausKhintchineConst_two_eq_sawaConst`: Equation `\eqref{def-Sr}` and Sawa's value `S_2`.
- `finBilinPolydiscNorm`, `rootsOfUnityBilinNorm`,
  `rootsOfUnityBilinNorm_le_finBilinPolydiscNorm_and_le_sec`: Proposition `\ref{cota-||A||_M}`.
- `discreteRootsAvg`, `tendsto_discreteRootsAvg_steinhausMoment_one`,
  `discreteRootsAvg_mul_rootOfUnity`: Equations `\eqref{def-E_M(a)}`, `\eqref{E_M-tends-to-E}`,
  and Lemma `\ref{E_M(a)=E_M(aw)}`.
- `blei_khintchine_inequality`, `norm_toLp_le_anisoLittlewoodConst_real_mul_discreteRootsAvg_two`,
  `ennreal_norm_toLp_le_anisoLittlewoodConst_complex_mul_steinhausMoment_one`,
  `steinhausKhintchineConst_le_anisoLittlewoodConst_one_left`,
  `bilinAnisoENorm_le_steinhausKhintchineConst_mul`,
  `anisoLittlewoodConst_one_right_le_steinhausKhintchineConst`,
  `steinhausKhintchineConst_eq_anisoLittlewoodConst_complex`,
  `anisoLittlewoodConst_complex_one_two_eq`, `anisoLittlewoodConst_complex_two_one_eq`:
  Theorem `\ref{blei-khinchin}`, Remark `\ref{EM(a),M=2}`, Corollary `\ref{S_r<=L1r}`, Lemma
  `\ref{L_r1<=S_r}`, Theorem `\ref{Sr=L1r^C=Lr1^C}`, and Equation `\eqref{L_12^C;L_21^C}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory PaperLib.Analysis Set Topology
open scoped BigOperators ENNReal NNReal Real ZeroAtInfty

namespace Papers.arxiv_2407_06804

/-! ### 1. Sign-Expectation and Iterated `[0, 2π]` Integral Formulations -/

section MomentFormulations

/-- **Equation `\eqref{eq-E_2(a)}`**: Rademacher sign-expectation restatement of Proposition
`\ref{radem-cota-2^1/a}` for `2 ≤ r ≤ ∞` and `a : Fin N → ℂ`. -/
theorem norm_toLp_le_two_rpow_mul_expect_signs {N : ℕ} {r : ℝ≥0∞} (hr : 2 ≤ r)
    (a : Fin N → ℂ) :
    ‖WithLp.toLp r a‖ ≤
      (2 : ℝ) ^ r⁻¹.toReal *
        (𝔼 t : Fin N → ℤˣ, ‖∑ j : Fin N, a j * ((t j : ℤ) : ℂ)‖) := by
  have h := BanachLocalTheory.norm_toLp_le_two_rpow_mul_rademacherMoment_one hr a
  have hr1 : TauCeti.rademacherMomentKhintchine 1 a =
      𝔼 t : Fin N → ℤˣ, ‖∑ j : Fin N, a j * ((t j : ℤ) : ℂ)‖ := by
    rw [TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
    refine Finset.expect_congr rfl fun t _ ↦ ?_
    rw [Real.rpow_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, mul_comm]
  rwa [hr1] at h

/-- **Equation `\eqref{int-E_2(a)}`**: the first Steinhaus moment `steinhausMoment 1 a` equals
the normalized iterated `[0, 2π]`-integral `(2π)^{-N} ∫_{[0, 2π]^N} ‖∑ a_j e^{i t_j}‖ dt`. -/
theorem steinhausMoment_one_eq_iteratedTwoPiIntegral {N : ℕ} (a : Fin N → ℂ) :
    BanachLocalTheory.steinhausMoment 1 a =
      BanachLocalTheory.iteratedTwoPiIntegral
        (fun θ ↦ ‖∑ j : Fin N, a j * (Circle.exp (θ j) : ℂ)‖) := by
  rw [BanachLocalTheory.steinhausMoment_one_fin_eq_iteratedTwoPiIntegral]
  congr 1
  ext θ
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

end MomentFormulations

/-! ### 2. Optimal Steinhaus Khintchine Constants `S_r` (`\eqref{def-Sr}`) -/

section SteinhausKhintchineConstant

/-- `S : ℝ≥0` is an admissible Steinhaus Khintchine constant for exponent `r : ℝ≥0∞` if every
finite complex sequence `a : Fin N → ℂ` satisfies
`‖WithLp.toLp r a‖ ≤ (S : ℝ) * BanachLocalTheory.steinhausMoment 1 a`. -/
def IsSteinhausKhintchineConst (r : ℝ≥0∞) (S : ℝ≥0) : Prop :=
  ∀ (N : ℕ) (a : Fin N → ℂ),
    ‖WithLp.toLp r a‖ ≤ (S : ℝ) * BanachLocalTheory.steinhausMoment 1 a

/-- The optimal Steinhaus Khintchine constant `S_r ∈ [0, ∞]` (`\eqref{def-Sr}`). -/
noncomputable def steinhausKhintchineConst (r : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (S : ℝ≥0) (_ : IsSteinhausKhintchineConst r S), (S : ℝ≥0∞)

/-- Defining formula for `IsSteinhausKhintchineConst`. -/
theorem isSteinhausKhintchineConst_def (r : ℝ≥0∞) (S : ℝ≥0) :
    IsSteinhausKhintchineConst r S ↔
      ∀ (N : ℕ) (a : Fin N → ℂ),
        ‖WithLp.toLp r a‖ ≤ (S : ℝ) * BanachLocalTheory.steinhausMoment 1 a :=
  Iff.rfl

/-- Equivalent `Iff` characterization of `IsSteinhausKhintchineConst`. -/
theorem isSteinhausKhintchineConst_iff (r : ℝ≥0∞) (S : ℝ≥0) :
    IsSteinhausKhintchineConst r S ↔
      ∀ (N : ℕ) (a : Fin N → ℂ),
        ‖WithLp.toLp r a‖ ≤ (S : ℝ) * BanachLocalTheory.steinhausMoment 1 a :=
  Iff.rfl

/-- Defining formula for `steinhausKhintchineConst`. -/
theorem steinhausKhintchineConst_def (r : ℝ≥0∞) :
    steinhausKhintchineConst r =
      ⨅ (S : ℝ≥0) (_ : IsSteinhausKhintchineConst r S), (S : ℝ≥0∞) := by
  rw [steinhausKhintchineConst]

/-- Applying an admissibility witness `IsSteinhausKhintchineConst r S`. -/
theorem IsSteinhausKhintchineConst.le_mul {r : ℝ≥0∞} {S : ℝ≥0}
    (hS : IsSteinhausKhintchineConst r S) {N : ℕ} (a : Fin N → ℂ) :
    ‖WithLp.toLp r a‖ ≤ (S : ℝ) * BanachLocalTheory.steinhausMoment 1 a :=
  hS N a

/-- Enlarging an admissible Steinhaus Khintchine constant preserves admissibility. -/
theorem IsSteinhausKhintchineConst.mono_const {r : ℝ≥0∞} {S S' : ℝ≥0}
    (hS : IsSteinhausKhintchineConst r S) (hSS' : S ≤ S') :
    IsSteinhausKhintchineConst r S' := fun N a ↦
  (hS N a).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hSS')
      (BanachLocalTheory.steinhausMoment_nonneg 1 a))

private lemma piLp_norm_complex_le_of_exponent_le {N : ℕ} {r r' : ℝ≥0∞}
    (hr : 0 < r) (hrr' : r ≤ r') (a : Fin N → ℂ) :
    ‖WithLp.toLp r' a‖ ≤ ‖WithLp.toLp r a‖ := by
  rcases eq_or_ne r' ∞ with rfl | hr'_top
  · rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty (Fin N) with _ | _
    · simp [PiLp.norm_nonneg']
    refine ciSup_le fun j ↦ ?_
    rcases eq_or_ne r ∞ with rfl | hr_top
    · rw [PiLp.norm_eq_ciSup]; exact le_ciSup (f := fun i ↦ ‖a i‖) (Finite.bddAbove_range _) j
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr_top
      refine (Real.rpow_le_rpow_iff (norm_nonneg _) (PiLp.norm_nonneg' _) hr_pos).1 ?_
      rw [PiLp.norm_eq_sum hr_pos,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hr_pos.ne', Real.rpow_one]
      exact Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j)
  · have hr_top : r ≠ ∞ := ne_top_of_le_ne_top hr'_top hrr'
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr_top
    have hr'_pos : 0 < r'.toReal := ENNReal.toReal_pos (hr.trans_le hrr').ne' hr'_top
    have hrr'_real : r.toReal ≤ r'.toReal := ENNReal.toReal_mono hr'_top hrr'
    set M := ‖WithLp.toLp r a‖
    have hM_nn : 0 ≤ M := PiLp.norm_nonneg' _
    have hM_pow : ∑ j : Fin N, ‖a j‖ ^ r.toReal = M ^ r.toReal := by
      dsimp [M]
      rw [PiLp.norm_eq_sum hr_pos,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hr_pos.ne', Real.rpow_one]
    have hcoord (j : Fin N) : ‖a j‖ ≤ M :=
      (Real.rpow_le_rpow_iff (norm_nonneg _) hM_nn hr_pos).1
        (hM_pow ▸ Finset.single_le_sum
          (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j))
    have hsplit (t : ℝ) (ht : 0 ≤ t) :
        t ^ r'.toReal = t ^ (r'.toReal - r.toReal) * t ^ r.toReal := by
      rw [← Real.rpow_add' ht (by rw [sub_add_cancel]; exact hr'_pos.ne'), sub_add_cancel]
    refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _) hM_nn hr'_pos).1 ?_
    rw [PiLp.norm_eq_sum hr'_pos,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hr'_pos.ne', Real.rpow_one]
    calc ∑ j : Fin N, ‖(WithLp.toLp r' a).ofLp j‖ ^ r'.toReal
        ≤ ∑ j : Fin N, M ^ (r'.toReal - r.toReal) * ‖a j‖ ^ r.toReal := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          change ‖a j‖ ^ r'.toReal ≤ _
          rw [hsplit _ (norm_nonneg _)]
          gcongr; exact hcoord j
      _ = M ^ r'.toReal := by rw [← Finset.mul_sum, hM_pow, ← hsplit _ hM_nn]

/-- Enlarging `r` preserves `IsSteinhausKhintchineConst r S` (`0 < r`). -/
theorem IsSteinhausKhintchineConst.mono_exponent {r r' : ℝ≥0∞} {S : ℝ≥0}
    (hS : IsSteinhausKhintchineConst r S) (hr : 0 < r) (hrr' : r ≤ r') :
    IsSteinhausKhintchineConst r' S := fun N a ↦
  (piLp_norm_complex_le_of_exponent_le hr hrr' a).trans (hS N a)

/-- Upper bound `steinhausKhintchineConst r ≤ S` from an admissibility witness `S`. -/
theorem steinhausKhintchineConst_le_of_isSteinhausKhintchineConst {r : ℝ≥0∞} {S : ℝ≥0}
    (h : IsSteinhausKhintchineConst r S) : steinhausKhintchineConst r ≤ S :=
  iInf₂_le S h

/-- Any `S : ℝ≥0` strictly larger than `steinhausKhintchineConst r` is admissible. -/
theorem isSteinhausKhintchineConst_of_steinhausKhintchineConst_lt {r : ℝ≥0∞} {S : ℝ≥0}
    (h : steinhausKhintchineConst r < S) : IsSteinhausKhintchineConst r S := by
  rw [steinhausKhintchineConst_def, iInf_lt_iff] at h
  obtain ⟨S₀, hS₀⟩ := h
  rw [iInf_lt_iff] at hS₀
  obtain ⟨hS₀_adm, hS₀_lt⟩ := hS₀
  exact hS₀_adm.mono_const (ENNReal.coe_lt_coe.1 hS₀_lt).le

/-- Whenever `steinhausKhintchineConst r ≠ ∞`, `(steinhausKhintchineConst r).toNNReal` is
itself an admissible Steinhaus Khintchine constant. -/
theorem isSteinhausKhintchineConst_toNNReal_of_ne_top {r : ℝ≥0∞}
    (hfin : steinhausKhintchineConst r ≠ ∞) :
    IsSteinhausKhintchineConst r (steinhausKhintchineConst r).toNNReal := by
  intro N a
  set S₀ : ℝ≥0 := (steinhausKhintchineConst r).toNNReal
  have hS₀ : (S₀ : ℝ≥0∞) = steinhausKhintchineConst r := ENNReal.coe_toNNReal hfin
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hm_nn := BanachLocalTheory.steinhausMoment_nonneg 1 a
  let δ : ℝ≥0 := ⟨ε / (BanachLocalTheory.steinhausMoment 1 a + 1),
    div_nonneg hε.le (by linarith)⟩
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hlt : steinhausKhintchineConst r < ((S₀ + δ : ℝ≥0) : ℝ≥0∞) := by
    rw [← hS₀, ENNReal.coe_lt_coe]
    exact lt_add_of_pos_right S₀ hδ_pos
  have hadm := isSteinhausKhintchineConst_of_steinhausKhintchineConst_lt hlt N a
  have hδ_val : (δ : ℝ) = ε / (BanachLocalTheory.steinhausMoment 1 a + 1) := rfl
  have hδ_mul : (δ : ℝ) * BanachLocalTheory.steinhausMoment 1 a ≤ ε := by
    rw [hδ_val, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  calc ‖WithLp.toLp r a‖
      ≤ ((S₀ + δ : ℝ≥0) : ℝ) * BanachLocalTheory.steinhausMoment 1 a := hadm
    _ = (S₀ : ℝ) * BanachLocalTheory.steinhausMoment 1 a +
          (δ : ℝ) * BanachLocalTheory.steinhausMoment 1 a := by push_cast; ring
    _ ≤ (S₀ : ℝ) * BanachLocalTheory.steinhausMoment 1 a + ε :=
        add_le_add_right hδ_mul _

/-- Monotonicity of `steinhausKhintchineConst`: `0 < r ≤ r'` implies
`steinhausKhintchineConst r' ≤ steinhausKhintchineConst r`. -/
theorem steinhausKhintchineConst_mono {r r' : ℝ≥0∞} (hr : 0 < r) (hrr' : r ≤ r') :
    steinhausKhintchineConst r' ≤ steinhausKhintchineConst r :=
  le_iInf₂ fun _ hS ↦ steinhausKhintchineConst_le_of_isSteinhausKhintchineConst
    (hS.mono_exponent hr hrr')

/-- Lower bound `1 ≤ steinhausKhintchineConst r` for all `0 < r ≤ ∞` (tested on `N = 1`). -/
theorem one_le_steinhausKhintchineConst {r : ℝ≥0∞} (hr : 0 < r) :
    1 ≤ steinhausKhintchineConst r := by
  refine le_iInf₂ fun S hS ↦ ?_
  have h1 := hS 1 (![1] : Fin 1 → ℂ)
  have hnorm1 : ‖WithLp.toLp r (![1] : Fin 1 → ℂ)‖ = 1 := by
    rcases eq_or_ne r ∞ with rfl | hr_top
    · rw [PiLp.norm_eq_ciSup]; simp
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr_top
      rw [PiLp.norm_eq_sum hr_pos]
      simp
  have hmom1 : BanachLocalTheory.steinhausMoment 1 (![1] : Fin 1 → ℂ) = 1 := by
    rw [BanachLocalTheory.steinhausMoment_one_eq_integral]
    have hpt (z : Fin 1 → Circle) : ‖∑ j : Fin 1, (z j : ℂ) • (![1] : Fin 1 → ℂ) j‖ = 1 := by
      have hsum : (∑ j : Fin 1, (z j : ℂ) • (![1] : Fin 1 → ℂ) j) = (z 0 : ℂ) := by
        rw [Fin.sum_univ_one]
        exact (smul_eq_mul (z 0 : ℂ) (![1] 0)).trans (mul_one (z 0 : ℂ))
      rw [hsum]
      exact Circle.norm_coe (z 0)
    simp_rw [hpt]
    rw [integral_const, probReal_univ, one_smul]
  rw [hnorm1, hmom1, mul_one] at h1
  exact_mod_cast h1

/-- Upper bound `steinhausKhintchineConst r ≤ ENNReal.ofReal BanachLocalTheory.sawaConst` for all
`2 ≤ r ≤ ∞`. -/
theorem steinhausKhintchineConst_le_sawaConst {r : ℝ≥0∞} (hr : 2 ≤ r) :
    steinhausKhintchineConst r ≤ ENNReal.ofReal BanachLocalTheory.sawaConst := by
  have hsawa_nn : 0 ≤ BanachLocalTheory.sawaConst := by
    rw [BanachLocalTheory.sawaConst_def]; positivity
  let S : ℝ≥0 := ⟨BanachLocalTheory.sawaConst, hsawa_nn⟩
  have hS_adm : IsSteinhausKhintchineConst 2 S := fun N a ↦
    BanachLocalTheory.norm_toLp_two_le_sawaConst_mul_steinhausMoment_one a
  calc steinhausKhintchineConst r
      ≤ steinhausKhintchineConst 2 := steinhausKhintchineConst_mono zero_lt_two hr
    _ ≤ S := steinhausKhintchineConst_le_of_isSteinhausKhintchineConst hS_adm
    _ = ENNReal.ofReal BanachLocalTheory.sawaConst := by
        rw [← ENNReal.ofReal_coe_nnreal]; rfl

/-- **Sawa's exact evaluation**: `steinhausKhintchineConst 2 = ENNReal.ofReal (2 / √π)`. -/
theorem steinhausKhintchineConst_two_eq_sawaConst :
    steinhausKhintchineConst 2 = ENNReal.ofReal BanachLocalTheory.sawaConst := by
  refine le_antisymm (steinhausKhintchineConst_le_sawaConst le_rfl) ?_
  refine le_iInf₂ fun S hS ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  push Not at hlt
  exact BanachLocalTheory.not_forall_sawa_steinhaus_const_lt hlt fun N a ↦ hS N a

end SteinhausKhintchineConstant

/-! ### 3. Roots-of-Unity Bilinear Norm `‖A‖_M` & Proposition `\ref{cota-||A||_M}` -/

section RootsOfUnityBilinearNorm

/-- The supremum norm of a finite complex bilinear form
`A : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ) →ₗ[ℂ] ℂ` on the unit polydiscs `‖z‖_∞ ≤ 1`, `‖w‖_∞ ≤ 1`. -/
noncomputable def finBilinPolydiscNorm {n₁ n₂ : ℕ}
    (A : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ) →ₗ[ℂ] ℂ) : ℝ :=
  sSup {x : ℝ | ∃ (z : Fin n₁ → ℂ) (w : Fin n₂ → ℂ),
    (∀ k, ‖z k‖ ≤ 1) ∧ (∀ j, ‖w j‖ ≤ 1) ∧ x = ‖A z w‖}

/-- The discretized `M`-th roots-of-unity bilinear norm `‖A‖_M` defined in Section 3 of
`arXiv:2407.06804`. -/
noncomputable def rootsOfUnityBilinNorm (M : ℕ) {n₁ n₂ : ℕ}
    (A : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ) →ₗ[ℂ] ℂ) : ℝ :=
  sSup {x : ℝ | ∃ (z : Fin n₁ → ℂ) (t : Fin n₂ → Fin M),
    (∀ k, ‖z k‖ ≤ 1) ∧ x = ‖A z (fun j ↦ (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ))‖}

private lemma bddAbove_finBilinPolydiscSet {n₁ n₂ : ℕ}
    (A : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ) →ₗ[ℂ] ℂ) :
    BddAbove {x : ℝ | ∃ (z : Fin n₁ → ℂ) (w : Fin n₂ → ℂ),
      (∀ k, ‖z k‖ ≤ 1) ∧ (∀ j, ‖w j‖ ≤ 1) ∧ x = ‖A z w‖} := by
  refine ⟨∑ k : Fin n₁, ∑ j : Fin n₂, ‖A (Pi.single k 1) (Pi.single j 1)‖, ?_⟩
  rintro x ⟨z, w, hz, hw, rfl⟩
  have hz_eq : z = ∑ k : Fin n₁, z k • Pi.single k (1 : ℂ) := by
    ext k; simp [Pi.single_apply]
  have hw_eq : w = ∑ j : Fin n₂, w j • Pi.single j (1 : ℂ) := by
    ext j; simp [Pi.single_apply]
  have hexp : A z w =
      ∑ k : Fin n₁, ∑ j : Fin n₂, z k * w j * A (Pi.single k 1) (Pi.single j 1) := by
    calc A z w
        = A (∑ k : Fin n₁, z k • Pi.single k (1 : ℂ)) w := by rw [← hz_eq]
      _ = ∑ k : Fin n₁, A (z k • Pi.single k (1 : ℂ)) w := by
          rw [map_sum, LinearMap.sum_apply]
      _ = ∑ k : Fin n₁, ∑ j : Fin n₂, z k * w j * A (Pi.single k 1) (Pi.single j 1) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          conv_lhs => rw [hw_eq]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
          ring
  rw [hexp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  calc ‖z k * w j * A (Pi.single k 1) (Pi.single j 1)‖
      = ‖z k‖ * (‖w j‖ * ‖A (Pi.single k 1) (Pi.single j 1)‖) := by
        rw [norm_mul, norm_mul, mul_assoc]
    _ ≤ 1 * (1 * ‖A (Pi.single k 1) (Pi.single j 1)‖) :=
        mul_le_mul (hz k) (mul_le_mul (hw j) le_rfl (norm_nonneg _) zero_le_one)
          (by positivity) zero_le_one
    _ = ‖A (Pi.single k 1) (Pi.single j 1)‖ := by ring

private lemma bddAbove_rootsOfUnityBilinSet (M : ℕ) {n₁ n₂ : ℕ}
    (A : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ) →ₗ[ℂ] ℂ) :
    BddAbove {x : ℝ | ∃ (z : Fin n₁ → ℂ) (t : Fin n₂ → Fin M),
      (∀ k, ‖z k‖ ≤ 1) ∧
        x = ‖A z (fun j ↦ (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ))‖} := by
  obtain ⟨B, hB⟩ := bddAbove_finBilinPolydiscSet A
  refine ⟨B, ?_⟩
  rintro x ⟨z, t, hz, rfl⟩
  exact hB ⟨z, fun j ↦ (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ), hz,
    fun j ↦ (Circle.norm_coe _).le, rfl⟩

/-- Upper bound `finBilinPolydiscNorm A ≤ B` from a uniform bound on the unit polydiscs. -/
theorem finBilinPolydiscNorm_le {n₁ n₂ : ℕ}
    (A : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ) →ₗ[ℂ] ℂ) {B : ℝ}
    (h : ∀ (z : Fin n₁ → ℂ) (w : Fin n₂ → ℂ),
      (∀ k, ‖z k‖ ≤ 1) → (∀ j, ‖w j‖ ≤ 1) → ‖A z w‖ ≤ B) :
    finBilinPolydiscNorm A ≤ B := by
  refine csSup_le ⟨0, ⟨0, 0, fun _ ↦ by simp, fun _ ↦ by simp, by simp⟩⟩ ?_
  rintro x ⟨z, w, hz, hw, rfl⟩
  exact h z w hz hw

/-- Pointwise inequality `‖A z w‖ ≤ finBilinPolydiscNorm A` on the unit polydiscs. -/
theorem norm_le_finBilinPolydiscNorm {n₁ n₂ : ℕ}
    (A : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ) →ₗ[ℂ] ℂ)
    {z : Fin n₁ → ℂ} {w : Fin n₂ → ℂ} (hz : ∀ k, ‖z k‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ 1) :
    ‖A z w‖ ≤ finBilinPolydiscNorm A :=
  le_csSup (bddAbove_finBilinPolydiscSet A) ⟨z, w, hz, hw, rfl⟩

/-- Upper bound `rootsOfUnityBilinNorm M A ≤ B` (`1 ≤ M`) from a uniform bound on `T_M^{n₂}`. -/
theorem rootsOfUnityBilinNorm_le {M n₁ n₂ : ℕ} (hM : 1 ≤ M)
    (A : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ) →ₗ[ℂ] ℂ) {B : ℝ}
    (h : ∀ (z : Fin n₁ → ℂ) (t : Fin n₂ → Fin M),
      (∀ k, ‖z k‖ ≤ 1) →
        ‖A z (fun j ↦ (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ))‖ ≤ B) :
    rootsOfUnityBilinNorm M A ≤ B := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.1 (Nat.succ_le_iff.1 hM)
  refine csSup_le ⟨0, ⟨0, Classical.arbitrary _, fun _ ↦ by simp, by simp⟩⟩ ?_
  rintro x ⟨z, t, hz, rfl⟩
  exact h z t hz

/-- Pointwise inequality `‖A z ζ_t‖ ≤ rootsOfUnityBilinNorm M A` (`1 ≤ M`). -/
theorem norm_le_rootsOfUnityBilinNorm {M n₁ n₂ : ℕ}
    (A : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ) →ₗ[ℂ] ℂ)
    {z : Fin n₁ → ℂ} (hz : ∀ k, ‖z k‖ ≤ 1) (t : Fin n₂ → Fin M) :
    ‖A z (fun j ↦ (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ))‖ ≤
      rootsOfUnityBilinNorm M A :=
  le_csSup (bddAbove_rootsOfUnityBilinSet M A) ⟨z, t, hz, rfl⟩

/-- Nonnegativity of `rootsOfUnityBilinNorm M A` (`1 ≤ M`). -/
theorem rootsOfUnityBilinNorm_nonneg {M n₁ n₂ : ℕ} (hM : 1 ≤ M)
    (A : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ) →ₗ[ℂ] ℂ) :
    0 ≤ rootsOfUnityBilinNorm M A := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.1 (Nat.succ_le_iff.1 hM)
  exact le_csSup (bddAbove_rootsOfUnityBilinSet M A)
    ⟨0, Classical.arbitrary _, fun _ ↦ by simp, by simp⟩

/-- **Proposition `\ref{cota-||A||_M}` (`\cite{cnpr}*{Theorem 2.3}`)**: for every `M ≥ 3` and every
complex bilinear form `A : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ) →ₗ[ℂ] ℂ`,
`‖A‖_M ≤ ‖A‖ ≤ sec(π / M) * ‖A‖_M`. -/
theorem rootsOfUnityBilinNorm_le_finBilinPolydiscNorm_and_le_sec {M n₁ n₂ : ℕ} (hM : 3 ≤ M)
    (A : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ) →ₗ[ℂ] ℂ) :
    rootsOfUnityBilinNorm M A ≤ finBilinPolydiscNorm A ∧
      finBilinPolydiscNorm A ≤ (Real.cos (Real.pi / M))⁻¹ * rootsOfUnityBilinNorm M A := by
  have hM1 : 1 ≤ M := by omega
  refine ⟨?_, ?_⟩
  · exact rootsOfUnityBilinNorm_le hM1 A fun z t hz ↦
      norm_le_finBilinPolydiscNorm A hz fun j ↦ (Circle.norm_coe _).le
  · have hB_nn : 0 ≤ rootsOfUnityBilinNorm M A := rootsOfUnityBilinNorm_nonneg hM1 A
    refine finBilinPolydiscNorm_le A fun z w hz hw ↦ ?_
    exact BanachLocalTheory.abs_bilin_le_sec_pi_div_mul_rootsOfUnity hM A hB_nn
      (fun z' t hz' ↦ norm_le_rootsOfUnityBilinNorm A hz' t) z w hz hw

end RootsOfUnityBilinearNorm

/-! ### 4. Discrete Steinhaus Averages `E_M(a)`, Limit `\eqref{E_M-tends-to-E}`, and Lemma
`\ref{E_M(a)=E_M(aw)}` -/

section DiscreteSteinhausAverages

/-- The discrete Steinhaus average `E_M(a) = M^{-N} ∑_{t ∈ T_M^N} ‖∑_{j=1}^N a_j t_j‖`
(`\eqref{def-E_M(a)}`). -/
noncomputable def discreteRootsAvg (M : ℕ) {N : ℕ} (a : Fin N → ℂ) : ℝ :=
  BanachLocalTheory.steinhausDiscreteAvg M a

/-- Unfolding formula for `discreteRootsAvg`. -/
theorem discreteRootsAvg_def (M : ℕ) {N : ℕ} (a : Fin N → ℂ) :
    discreteRootsAvg M a = BanachLocalTheory.steinhausDiscreteAvg M a := by
  rw [discreteRootsAvg]

/-- Nonnegativity of `discreteRootsAvg M a`. -/
theorem discreteRootsAvg_nonneg (M : ℕ) {N : ℕ} (a : Fin N → ℂ) :
    0 ≤ discreteRootsAvg M a :=
  BanachLocalTheory.steinhausDiscreteAvg_nonneg M a

/-- **Equation `\eqref{E_M-tends-to-E}`**: `lim_{M → ∞} E_M(a) = E |∑_{j=1}^N a_j ε_j|`. -/
theorem tendsto_discreteRootsAvg_steinhausMoment_one {N : ℕ} (a : Fin N → ℂ) :
    Tendsto (fun M : ℕ ↦ discreteRootsAvg M a) atTop
      (𝓝 (BanachLocalTheory.steinhausMoment 1 a)) := by
  have hlim := BanachLocalTheory.tendsto_steinhausDiscreteAvg_scalar a
  have hmom :
      (∫ z : Fin N → Circle, ‖∑ j : Fin N, a j * (z j : ℂ)‖ ∂TauCeti.haarProb (Fin N → Circle)) =
        BanachLocalTheory.steinhausMoment 1 a := by
    rw [Circle.haarProb_pi_eq N, BanachLocalTheory.steinhausMoment_one_eq_integral a]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [← hmom]
  exact hlim

/-- **Lemma `\ref{E_M(a)=E_M(aw)}` (`\cite{cnpr}*{Lemma 2.4}`)**: for `M ≥ 2` and `w ∈ T_M^N`,
`E_M(a) = E_M((a_j w_j)_{j=1}^N)`. -/
theorem discreteRootsAvg_mul_rootOfUnity {M N : ℕ} (hM : 2 ≤ M)
    (a : Fin N → ℂ) (w : Fin N → Fin M) :
    discreteRootsAvg M (fun j ↦ a j * (Circle.exp (2 * Real.pi * (w j : ℝ) / M) : ℂ)) =
      discreteRootsAvg M a := by
  have hfun : (fun j ↦ a j * (Circle.exp (2 * Real.pi * (w j : ℝ) / M) : ℂ)) =
      fun j ↦ (Circle.exp (2 * Real.pi * (w j : ℝ) / M) : ℂ) * a j := by
    ext j; ring
  rw [discreteRootsAvg_def, discreteRootsAvg_def, hfun]
  exact BanachLocalTheory.steinhausDiscreteAvg_mul_circleExp (by omega) a w

end DiscreteSteinhausAverages

/-! ### 5. Blei--Khinchin Inequality (`\ref{blei-khinchin}`), Corollary `\ref{S_r<=L1r}`, Lemma
`\ref{L_r1<=S_r}`, and Theorem `\ref{Sr=L1r^C=Lr1^C}` -/

section BleiKhintchineAndMainTheorem

/-- **Theorem `\ref{blei-khinchin}` (Blei--Khinchin inequality)**: for all `r ∈ [2, ∞]`,
`M ≥ 3`, `N`, and `a : Fin N → ℂ`,
`(∑_{j=1}^N |a_j|^r)^{1/r} ≤ L_{1,r}^ℂ * sec(π / M) * E_M(a)`. -/
theorem blei_khintchine_inequality {N M : ℕ} (hM : 3 ≤ M) {r : ℝ≥0∞} (hr : 2 ≤ r)
    (a : Fin N → ℂ) :
    ENNReal.ofReal ‖WithLp.toLp r a‖ ≤
      anisoLittlewoodConst ℂ 1 r *
        ENNReal.ofReal ((Real.cos (Real.pi / M))⁻¹ * discreteRootsAvg M a) := by
  have hr0 : 0 < r := zero_lt_two.trans_le hr
  have hM_pos : 0 < M := by omega
  have hMN_pos : 0 < M ^ N := pow_pos hM_pos N
  have hMN_real_pos : (0 : ℝ) < (M ^ N : ℕ) := Nat.cast_pos.2 hMN_pos
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hpiM_lt : Real.pi / M < Real.pi / 2 :=
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hM3).trans_lt
      (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (Real.pi / M) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hM_real, Real.pi_pos], hpiM_lt⟩
  let e : Fin (M ^ N) ≃ (Fin N → Fin M) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let mat : ℕ → ℕ → ℂ := fun k j ↦
    if hk : k < M ^ N then
      if hj : j < N then
        a ⟨j, hj⟩ * (Circle.exp (2 * Real.pi * (e ⟨k, hk⟩ ⟨j, hj⟩ : ℝ) / M) : ℂ) /
          ((M ^ N : ℕ) : ℂ)
      else 0
    else 0
  let A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ) := mkBilinFinset ℂ (M ^ N) N mat
  let Afin : (Fin (M ^ N) → ℂ) →ₗ[ℂ] (Fin N → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun z ↦
        { toFun := fun w ↦ ∑ k : Fin (M ^ N), ∑ j : Fin N, mat k.1 j.1 * z k * w j
          map_add' := fun w₁ w₂ ↦ by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c w ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
      map_add' := fun z₁ z₂ ↦ LinearMap.ext fun w ↦ by
        change (∑ k : Fin (M ^ N), ∑ j : Fin N, mat k.1 j.1 * (z₁ k + z₂ k) * w j) =
          (∑ k : Fin (M ^ N), ∑ j : Fin N, mat k.1 j.1 * z₁ k * w j) +
            (∑ k : Fin (M ^ N), ∑ j : Fin N, mat k.1 j.1 * z₂ k * w j)
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ LinearMap.ext fun w ↦ by
        change (∑ k : Fin (M ^ N), ∑ j : Fin N, mat k.1 j.1 * (c * z k) * w j) =
          c * (∑ k : Fin (M ^ N), ∑ j : Fin N, mat k.1 j.1 * z k * w j)
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
  have hnorm_mat (k : Fin (M ^ N)) (j : Fin N) :
      ‖mat k.1 j.1‖ = ‖a j‖ / ((M ^ N : ℕ) : ℝ) := by
    simp only [mat, k.2, j.2, ↓reduceDIte, norm_div, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_natCast]
  have hN_le_MN : N ≤ M ^ N := (Nat.lt_pow_self (by omega : 1 < M)).le
  have ha_le_aniso : ENNReal.ofReal ‖WithLp.toLp r a‖ ≤ bilinAnisoENorm 1 r (bilinFlip A) := by
    rw [bilinAnisoENorm_eq_iSup_range zero_lt_one hr0 (bilinFlip A)]
    refine le_iSup_of_le (M ^ N) ?_
    have hrow_eq (j : ℕ) (hj : j ∈ Finset.range N) :
        seqFinsetENorm 1 (Finset.range (M ^ N))
            (fun k ↦ ‖bilinFlip A (basisVec ℂ j) (basisVec ℂ k)‖ₑ) =
          ‖a ⟨j, Finset.mem_range.1 hj⟩‖ₑ := by
      have hj' : j < N := Finset.mem_range.1 hj
      rw [seqFinsetENorm_of_ne_top ENNReal.one_ne_top]
      simp only [ENNReal.toReal_one, div_self one_ne_zero, ENNReal.rpow_one, ← ofReal_norm]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      congr 1
      have hterm (k : ℕ) (hk : k ∈ Finset.range (M ^ N)) :
          ‖bilinFlip A (basisVec ℂ j) (basisVec ℂ k)‖ =
            ‖a ⟨j, hj'⟩‖ / ((M ^ N : ℕ) : ℝ) := by
        have hk' : k < M ^ N := Finset.mem_range.1 hk
        rw [bilinFlip_apply]
        dsimp [A]
        rw [mkBilinFinset_basisVec]
        simp only [hk', hj', and_self, ↓reduceIte]
        exact hnorm_mat ⟨k, hk'⟩ ⟨j, hj'⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel₀ _ hMN_real_pos.ne']
    rcases eq_or_ne r ∞ with rfl | hr_top
    · rw [seqFinsetENorm_top, PiLp.norm_eq_ciSup]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
      have hsup_ne_top :
          ((Finset.range (M ^ N)).sup fun j : ℕ ↦
            seqFinsetENorm 1 (Finset.range (M ^ N))
              (fun k ↦ ‖bilinFlip A (basisVec ℂ j) (basisVec ℂ k)‖ₑ)) ≠ ∞ := by
        refine (((Finset.range (M ^ N)).sup_lt_iff ENNReal.zero_lt_top).2 fun j _ ↦ ?_).ne
        rw [seqFinsetENorm_of_ne_top ENNReal.one_ne_top]
        simp only [ENNReal.toReal_one, div_self one_ne_zero, ENNReal.rpow_one]
        exact (ENNReal.sum_lt_top (s := Finset.range (M ^ N))).2 fun _ _ ↦
          lt_top_iff_ne_top.2 eNorm_ne_top
      rw [ENNReal.ofReal_le_iff_le_toReal hsup_ne_top]
      refine ciSup_le fun j ↦ ?_
      rw [← ENNReal.ofReal_le_iff_le_toReal hsup_ne_top, ofReal_norm,
        ← hrow_eq j.1 (Finset.mem_range.2 j.2)]
      exact Finset.le_sup
        (f := fun m : ℕ ↦ seqFinsetENorm 1 (Finset.range (M ^ N))
          (fun k ↦ ‖bilinFlip A (basisVec ℂ m) (basisVec ℂ k)‖ₑ))
        (Finset.mem_range.2 (j.2.trans_le hN_le_MN))
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0.ne' hr_top
      rw [seqFinsetENorm_of_ne_top hr_top, PiLp.norm_eq_sum hr_pos,
        ← ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have hsum_N :
          (∑ i : Fin N, ENNReal.ofReal (‖(WithLp.toLp r a).ofLp i‖ ^ r.toReal)) =
            ∑ j ∈ Finset.range N,
              (seqFinsetENorm 1 (Finset.range (M ^ N))
                (fun k ↦ ‖bilinFlip A (basisVec ℂ j) (basisVec ℂ k)‖ₑ)) ^ r.toReal := by
        refine Finset.sum_bij (fun (i : Fin N) _ ↦ (i : ℕ))
          (fun i _ ↦ Finset.mem_range.2 i.2)
          (fun i₁ _ i₂ _ h ↦ Fin.ext h)
          (fun j hj ↦ ⟨⟨j, Finset.mem_range.1 hj⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ ?_)
        rw [hrow_eq i.1 (Finset.mem_range.2 i.2),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le, ofReal_norm]
      rw [hsum_N]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hN_le_MN)
  have hA_le_poly : ‖A‖ ≤ finBilinPolydiscNorm Afin := by
    refine mkBilinFinset_of_norm_bound (M ^ N) N mat
      (le_trans (rootsOfUnityBilinNorm_nonneg (by omega : 1 ≤ M) Afin)
        (rootsOfUnityBilinNorm_le_finBilinPolydiscNorm_and_le_sec hM Afin).1)
      fun x y hx hy ↦ ?_
    let z : Fin (M ^ N) → ℂ := fun k ↦ x k.1
    let w : Fin N → ℂ := fun j ↦ y j.1
    have hz : ∀ k, ‖z k‖ ≤ 1 := fun k ↦ (x.norm_coe_le_norm k.1).trans hx
    have hw : ∀ j, ‖w j‖ ≤ 1 := fun j ↦ (y.norm_coe_le_norm j.1).trans hy
    have heq : ∑ k ∈ Finset.range (M ^ N), ∑ j ∈ Finset.range N, mat k j * x k * y j =
        Afin z w := by
      dsimp [Afin, z, w]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range]
    rw [heq]
    exact norm_le_finBilinPolydiscNorm Afin hz hw
  have hroots_le_avg : rootsOfUnityBilinNorm M Afin ≤ discreteRootsAvg M a := by
    refine rootsOfUnityBilinNorm_le (by omega : 1 ≤ M) Afin fun z t hz ↦ ?_
    change ‖∑ k : Fin (M ^ N), ∑ j : Fin N,
      mat k.1 j.1 * z k * (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ)‖ ≤ discreteRootsAvg M a
    have hrew :
        (∑ k : Fin (M ^ N), ∑ j : Fin N,
          mat k.1 j.1 * z k * (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ)) =
        ((M ^ N : ℕ) : ℂ)⁻¹ *
          ∑ k : Fin (M ^ N), z k *
            ∑ j : Fin N,
              (Circle.exp (2 * Real.pi * (e k j : ℝ) / M) : ℂ) •
                (a j * (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmat : mat k.1 j.1 =
          a j * (Circle.exp (2 * Real.pi * (e k j : ℝ) / M) : ℂ) * ((M ^ N : ℕ) : ℂ)⁻¹ := by
        simp only [mat, k.2, j.2, ↓reduceDIte, div_eq_mul_inv]
      rw [hmat, smul_eq_mul]
      ring
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le :
        ‖∑ k : Fin (M ^ N), z k *
            ∑ j : Fin N,
              (Circle.exp (2 * Real.pi * (e k j : ℝ) / M) : ℂ) •
                (a j * (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ))‖ ≤
          ∑ k : Fin (M ^ N),
            ‖∑ j : Fin N,
              (Circle.exp (2 * Real.pi * (e k j : ℝ) / M) : ℂ) •
                (a j * (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ))‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hz k)
    have hcard : (Fintype.card (Fin N → Fin M) : ℝ) = ((M ^ N : ℕ) : ℝ) := by simp
    calc (((M ^ N : ℕ) : ℝ))⁻¹ *
          ‖∑ k : Fin (M ^ N), z k *
              ∑ j : Fin N,
                (Circle.exp (2 * Real.pi * (e k j : ℝ) / M) : ℂ) •
                  (a j * (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ))‖
        ≤ (((M ^ N : ℕ) : ℝ))⁻¹ *
            ∑ k : Fin (M ^ N),
              ‖∑ j : Fin N,
                (Circle.exp (2 * Real.pi * (e k j : ℝ) / M) : ℂ) •
                  (a j * (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ))‖ :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = discreteRootsAvg M (fun j ↦ a j * (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ)) := by
          rw [discreteRootsAvg_def, BanachLocalTheory.steinhausDiscreteAvg_def,
            ite_eq_right_iff.2 (fun h ↦ absurd h hM_pos.ne'), Fintype.expect_eq_sum_div_card,
            hcard, div_eq_inv_mul]
          congr 1
          exact e.sum_comp fun u : Fin N → Fin M ↦
            ‖∑ j : Fin N, (Circle.exp (2 * Real.pi * (u j : ℝ) / M) : ℂ) •
              (a j * (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ))‖
      _ = discreteRootsAvg M a := discreteRootsAvg_mul_rootOfUnity (by omega) a t
  have hnormA : ‖A‖ ≤ (Real.cos (Real.pi / M))⁻¹ * discreteRootsAvg M a :=
    hA_le_poly.trans
      ((rootsOfUnityBilinNorm_le_finBilinPolydiscNorm_and_le_sec hM Afin).2.trans
        (mul_le_mul_of_nonneg_left hroots_le_avg (inv_nonneg.2 hcos_pos.le)))
  calc ENNReal.ofReal ‖WithLp.toLp r a‖
      ≤ bilinAnisoENorm 1 r (bilinFlip A) := ha_le_aniso
    _ ≤ anisoLittlewoodConst ℂ 1 r * ‖bilinFlip A‖ₑ :=
        bilinAnisoENorm_le_anisoLittlewoodConst_mul zero_lt_one hr0 (bilinFlip A)
    _ = anisoLittlewoodConst ℂ 1 r * ‖A‖ₑ := by rw [enorm_bilinFlip]
    _ ≤ anisoLittlewoodConst ℂ 1 r *
          ENNReal.ofReal ((Real.cos (Real.pi / M))⁻¹ * discreteRootsAvg M a) := by
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hnormA

/-- **Remark `\ref{EM(a),M=2}`**: for all `r ∈ [2, ∞]`, `N`, and `a : Fin N → ℂ`,
`‖WithLp.toLp r a‖ ≤ L_{1,r}^ℝ * E_2(a)`. -/
theorem norm_toLp_le_anisoLittlewoodConst_real_mul_discreteRootsAvg_two {N : ℕ} {r : ℝ≥0∞}
    (hr : 2 ≤ r) (a : Fin N → ℂ) :
    ENNReal.ofReal ‖WithLp.toLp r a‖ ≤
      anisoLittlewoodConst ℝ 1 r * ENNReal.ofReal (discreteRootsAvg 2 a) := by
  have hr_eq : anisoLittlewoodConst ℝ 1 r = (2 : ℝ≥0∞) ^ r⁻¹.toReal := by
    have h := anisoLittlewoodConst_real_eq_two_rpow_max (le_rfl : (1 : ℝ≥0∞) ≤ 1)
      (one_le_two.trans hr)
      (by
        rw [inv_one, ENNReal.toReal_one]
        have hr_inv : r⁻¹.toReal ≤ 1 / 2 := by
          have h1 : r⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 hr
          have h2 := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 two_ne_zero) h1
          simp [ENNReal.toReal_inv] at h2
          rw [ENNReal.toReal_inv]
          linarith
        linarith)
    have hmax : max (0 : ℝ) ((1 : ℝ≥0∞)⁻¹.toReal + r⁻¹.toReal - 1) = r⁻¹.toReal := by
      rw [inv_one, ENNReal.toReal_one, add_comm, add_sub_cancel_right]
      exact max_eq_right ENNReal.toReal_nonneg
    rwa [hmax] at h
  have hE2 : discreteRootsAvg 2 a =
      𝔼 t : Fin N → ℤˣ, ‖∑ j : Fin N, a j * ((t j : ℤ) : ℂ)‖ := by
    rw [discreteRootsAvg_def, BanachLocalTheory.steinhausDiscreteAvg_two,
      TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
    refine Finset.expect_congr rfl fun t _ ↦ ?_
    rw [Real.rpow_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, mul_comm]
  rw [hr_eq, hE2, ← ENNReal.ofReal_ofNat,
    ENNReal.ofReal_rpow_of_pos zero_lt_two,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (norm_toLp_le_two_rpow_mul_expect_signs hr a)

/-- **Corollary `\ref{S_r<=L1r}` (sequence inequality)**: for all `r ∈ [2, ∞]`, `N`, and
`a : Fin N → ℂ`, `ENNReal.ofReal ‖WithLp.toLp r a‖ ≤ anisoLittlewoodConst ℂ 1 r *
ENNReal.ofReal (BanachLocalTheory.steinhausMoment 1 a)`. -/
theorem ennreal_norm_toLp_le_anisoLittlewoodConst_complex_mul_steinhausMoment_one
    {N : ℕ} {r : ℝ≥0∞} (hr : 2 ≤ r) (a : Fin N → ℂ) :
    ENNReal.ofReal ‖WithLp.toLp r a‖ ≤
      anisoLittlewoodConst ℂ 1 r * ENNReal.ofReal (BanachLocalTheory.steinhausMoment 1 a) := by
  have hpi_lim : Tendsto (fun M : ℕ ↦ Real.pi / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcos_lim : Tendsto (fun M : ℕ ↦ Real.cos (Real.pi / (M : ℝ))) atTop (𝓝 1) := by
    have h0 := Real.continuous_cos.continuousAt.tendsto.comp hpi_lim
    rw [Real.cos_zero] at h0
    exact h0
  have hsec_lim : Tendsto (fun M : ℕ ↦ (Real.cos (Real.pi / (M : ℝ)))⁻¹) atTop (𝓝 1) := by
    simpa using hcos_lim.inv₀ one_ne_zero
  have hprod_lim :
      Tendsto (fun M : ℕ ↦ (Real.cos (Real.pi / (M : ℝ)))⁻¹ * discreteRootsAvg M a)
        atTop (𝓝 (BanachLocalTheory.steinhausMoment 1 a)) := by
    simpa using hsec_lim.mul (tendsto_discreteRootsAvg_steinhausMoment_one a)
  have hrhs_lim :
      Tendsto
        (fun M : ℕ ↦
          anisoLittlewoodConst ℂ 1 r *
            ENNReal.ofReal ((Real.cos (Real.pi / (M : ℝ)))⁻¹ * discreteRootsAvg M a))
        atTop
        (𝓝 (anisoLittlewoodConst ℂ 1 r *
          ENNReal.ofReal (BanachLocalTheory.steinhausMoment 1 a))) := by
    have hconst_ne_top : anisoLittlewoodConst ℂ 1 r ≠ ∞ := by
      have hle := anisoLittlewoodConst_le_two_rpow_max ℂ (le_rfl : (1 : ℝ≥0∞) ≤ 1)
        (one_le_two.trans hr)
        (by
          rw [inv_one, ENNReal.toReal_one]
          have hr_inv : r⁻¹.toReal ≤ 1 / 2 := by
            have h1 : r⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 hr
            have h2 := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 two_ne_zero) h1
            simp [ENNReal.toReal_inv] at h2
            rw [ENNReal.toReal_inv]
            linarith
          linarith)
      have h2ne : ((2 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top 2
      exact ne_top_of_le_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (le_max_left (0 : ℝ) _) h2ne) hle
    exact ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hprod_lim)
      (Or.inr hconst_ne_top)
  exact ge_of_tendsto hrhs_lim
    (eventually_atTop.2 ⟨3, fun M hM ↦ blei_khintchine_inequality hM hr a⟩)

/-- **Corollary `\ref{S_r<=L1r}` (optimal constant bound)**: `S_r ≤ L_{1,r}^ℂ` for all
`r ∈ [2, ∞]`. -/
theorem steinhausKhintchineConst_le_anisoLittlewoodConst_one_left {r : ℝ≥0∞} (hr : 2 ≤ r) :
    steinhausKhintchineConst r ≤ anisoLittlewoodConst ℂ 1 r := by
  rw [anisoLittlewoodConst_def]
  refine le_iInf₂ fun L hL ↦ ?_
  have hS_adm : IsSteinhausKhintchineConst r L := by
    intro N a
    have h1 :=
      (ennreal_norm_toLp_le_anisoLittlewoodConst_complex_mul_steinhausMoment_one hr a).trans
        (mul_le_mul_of_nonneg_right (anisoLittlewoodConst_le_of_isAdmissible hL) bot_le)
    rw [← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg L)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (NNReal.coe_nonneg L) (BanachLocalTheory.steinhausMoment_nonneg 1 a))).1 h1
  exact steinhausKhintchineConst_le_of_isSteinhausKhintchineConst hS_adm

private lemma seqFinsetENorm_range_complex_eq_ofReal_norm_toLp {r : ℝ≥0∞} (hr : 0 < r)
    (N : ℕ) (f : ℕ → ℂ) :
    seqFinsetENorm r (Finset.range N) (fun j ↦ ‖f j‖ₑ) =
      ENNReal.ofReal ‖WithLp.toLp r (fun j : Fin N ↦ f j)‖ := by
  rcases eq_or_ne r ∞ with rfl | hr_top
  · rw [seqFinsetENorm_top, PiLp.norm_eq_ciSup]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Finset.range_zero, Finset.sup_empty, bot_eq_zero,
        Real.iSup_of_isEmpty, ENNReal.ofReal_zero]
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
    have hsup_ne_top : ((Finset.range N).sup fun i : ℕ ↦ ‖f i‖ₑ) ≠ ∞ :=
      (((Finset.range N).sup_lt_iff ENNReal.zero_lt_top).2
        (fun i _ ↦ lt_top_iff_ne_top.2 eNorm_ne_top)).ne
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun j hj ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (le_ciSup (f := fun i : Fin N ↦ ‖f i‖) (Finite.bddAbove_range _)
          ⟨j, Finset.mem_range.1 hj⟩)
    · rw [ENNReal.ofReal_le_iff_le_toReal hsup_ne_top]
      refine ciSup_le fun j ↦ ?_
      rw [← ENNReal.ofReal_le_iff_le_toReal hsup_ne_top, ofReal_norm]
      exact Finset.le_sup (f := fun i : ℕ ↦ ‖f i‖ₑ) (Finset.mem_range.2 j.2)
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr_top
    rw [seqFinsetENorm_of_ne_top hr_top, PiLp.norm_eq_sum hr_pos,
      ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le, ofReal_norm]

private lemma norm_sum_circle_basisVec_complex_le_one (N : ℕ) (z : Fin N → Circle) :
    ‖∑ j : Fin N, (z j : ℂ) • basisVec ℂ j‖ ≤ 1 := by
  refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun m ↦ ?_
  rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
  by_cases hm : m < N
  · let j₀ : Fin N := ⟨m, hm⟩
    have hsum : (∑ j : Fin N, ((z j : ℂ) • basisVec ℂ j) m) = (z j₀ : ℂ) := by
      rw [Fintype.sum_eq_single j₀]
      · simp [j₀]
      · intro j hj
        have hne : m ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [basisVec_apply, hne]
    rw [hsum, Circle.norm_coe]
  · have hsum : (∑ j : Fin N, ((z j : ℂ) • basisVec ℂ j) m) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : m ≠ (j : ℕ) := by omega
      simp [basisVec_apply, hne]
    rw [hsum, norm_zero]
    exact zero_le_one

private lemma sum_steinhausMoment_one_bilin_complex_le
    (A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        BanachLocalTheory.steinhausMoment 1 (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j)) ≤
      ‖A‖ := by
  let μ : Measure (Fin N → Circle) := Measure.pi fun _ : Fin N ↦ TauCeti.haarProb Circle
  have hs1 (k : ℕ) :
      BanachLocalTheory.steinhausMoment 1 (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j)) =
        ∫ z : Fin N → Circle,
          ‖A (basisVec ℂ k) (∑ j : Fin N, (z j : ℂ) • basisVec ℂ j)‖ ∂μ := by
    rw [BanachLocalTheory.steinhausMoment_one_eq_integral
      (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j))]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hint (k : ℕ) :
      Integrable (fun z : Fin N → Circle ↦
        ‖A (basisVec ℂ k) (∑ j : Fin N, (z j : ℂ) • basisVec ℂ j)‖) μ := by
    have hcont : Continuous fun z : Fin N → Circle ↦
        ‖A (basisVec ℂ k) (∑ j : Fin N, (z j : ℂ) • basisVec ℂ j)‖ := by
      refine (A (basisVec ℂ k)).continuous.norm.comp ?_
      exact continuous_finsetSum Finset.univ fun j _ ↦ by fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hs1]
  rw [← MeasureTheory.integral_finsetSum (Finset.range N) fun k _ ↦ hint k]
  have hpt (z : Fin N → Circle) :
      ∑ k ∈ Finset.range N,
        ‖A (basisVec ℂ k) (∑ j : Fin N, (z j : ℂ) • basisVec ℂ j)‖ ≤ ‖A‖ := by
    let y : C₀(ℕ, ℂ) := ∑ j : Fin N, (z j : ℂ) • basisVec ℂ j
    let Λ : StrongDual ℂ C₀(ℕ, ℂ) := (ContinuousLinearMap.apply ℂ ℂ y).comp A
    have hsum_le : ∑ k ∈ Finset.range N, ‖Λ (ZeroAtInftyContinuousMap.single k 1)‖ ≤ ‖Λ‖ :=
      ZeroAtInftyContinuousMap.sum_norm_apply_single_one_le Λ (Finset.range N)
    have hΛ_norm : ‖Λ‖ ≤ ‖A‖ := by
      refine ContinuousLinearMap.opNorm_le_bound Λ (norm_nonneg A) fun x ↦ ?_
      simpa [Λ, mul_comm ‖A‖ ‖x‖] using
        (A.le_opNorm₂ x y).trans
          (mul_le_of_le_one_right (mul_nonneg (norm_nonneg A) (norm_nonneg x))
            (norm_sum_circle_basisVec_complex_le_one N z))
    refine (le_trans ?_ hsum_le).trans hΛ_norm
    exact le_of_eq (Finset.sum_congr rfl fun k _ ↦ by simp [Λ, y, basisVec_eq_single_one])
  calc ∫ z : Fin N → Circle,
        ∑ k ∈ Finset.range N,
          ‖A (basisVec ℂ k) (∑ j : Fin N, (z j : ℂ) • basisVec ℂ j)‖ ∂μ
      ≤ ∫ _z : Fin N → Circle, ‖A‖ ∂μ :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (integrable_const ‖A‖) (Eventually.of_forall hpt)
    _ = ‖A‖ := by simp [μ]

/-- **Lemma `\ref{L_r1<=S_r}` (bilinear mixed-norm bound)**: for all `r ∈ [2, ∞]` and every
continuous complex bilinear form `A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)`,
`bilinAnisoENorm r 1 A ≤ steinhausKhintchineConst r * ‖A‖ₑ`. -/
theorem bilinAnisoENorm_le_steinhausKhintchineConst_mul {r : ℝ≥0∞} (hr : 2 ≤ r)
    (A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)) :
    bilinAnisoENorm r 1 A ≤ steinhausKhintchineConst r * ‖A‖ₑ := by
  have hr0 : 0 < r := zero_lt_two.trans_le hr
  have : Fact (1 ≤ r) := ⟨one_le_two.trans hr⟩
  have hS_ne_top : steinhausKhintchineConst r ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (steinhausKhintchineConst_le_sawaConst hr)
  let S : ℝ≥0 := (steinhausKhintchineConst r).toNNReal
  have hS_eq : (S : ℝ≥0∞) = steinhausKhintchineConst r := ENNReal.coe_toNNReal hS_ne_top
  have hS_adm : IsSteinhausKhintchineConst r S :=
    isSteinhausKhintchineConst_toNNReal_of_ne_top hS_ne_top
  rw [bilinAnisoENorm_eq_iSup_range hr0 zero_lt_one A, ← hS_eq]
  refine iSup_le fun N ↦ ?_
  rw [seqFinsetENorm_of_ne_top ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, div_self one_ne_zero, ENNReal.rpow_one]
  simp_rw [seqFinsetENorm_range_complex_eq_ofReal_norm_toLp hr0]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  have hsum_le :
      ∑ k ∈ Finset.range N, ‖WithLp.toLp r (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j))‖ ≤
        (S : ℝ) * ‖A‖ := by
    calc ∑ k ∈ Finset.range N,
          ‖WithLp.toLp r (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j))‖
        ≤ ∑ k ∈ Finset.range N, (S : ℝ) *
            BanachLocalTheory.steinhausMoment 1
              (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j)) :=
          Finset.sum_le_sum fun k _ ↦ hS_adm N _
      _ = (S : ℝ) * ∑ k ∈ Finset.range N,
            BanachLocalTheory.steinhausMoment 1
              (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j)) := by
          rw [← Finset.mul_sum]
      _ ≤ (S : ℝ) * ‖A‖ :=
          mul_le_mul_of_nonneg_left
            (sum_steinhausMoment_one_bilin_complex_le A N) (NNReal.coe_nonneg S)
  calc ENNReal.ofReal
        (∑ k ∈ Finset.range N, ‖WithLp.toLp r (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j))‖)
      ≤ ENNReal.ofReal ((S : ℝ) * ‖A‖) := ENNReal.ofReal_le_ofReal hsum_le
    _ = (S : ℝ≥0∞) * ‖A‖ₑ := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg S), ENNReal.ofReal_coe_nnreal, ofReal_norm]

/-- **Lemma `\ref{L_r1<=S_r}` (optimal constant bound)**: `L_{r,1}^ℂ ≤ S_r` for all
`r ∈ [2, ∞]`. -/
theorem anisoLittlewoodConst_one_right_le_steinhausKhintchineConst {r : ℝ≥0∞} (hr : 2 ≤ r) :
    anisoLittlewoodConst ℂ r 1 ≤ steinhausKhintchineConst r := by
  have hS_ne_top : steinhausKhintchineConst r ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (steinhausKhintchineConst_le_sawaConst hr)
  let S : ℝ≥0 := (steinhausKhintchineConst r).toNNReal
  have hS_eq : (S : ℝ≥0∞) = steinhausKhintchineConst r := ENNReal.coe_toNNReal hS_ne_top
  rw [← hS_eq]
  refine anisoLittlewoodConst_le_of_isAdmissible
    ((isAdmissibleAniso_iff (𝕜 := ℂ) r 1 S).2 fun A ↦ ?_)
  rw [hS_eq]
  exact bilinAnisoENorm_le_steinhausKhintchineConst_mul hr A

/-- **Theorem `\ref{Sr=L1r^C=Lr1^C}`**: for all `r ∈ [2, ∞]`,
`S_r = L_{1,r}^ℂ = L_{r,1}^ℂ`. -/
theorem steinhausKhintchineConst_eq_anisoLittlewoodConst_complex {r : ℝ≥0∞} (hr : 2 ≤ r) :
    steinhausKhintchineConst r = anisoLittlewoodConst ℂ 1 r ∧
      anisoLittlewoodConst ℂ 1 r = anisoLittlewoodConst ℂ r 1 := by
  have h1 := steinhausKhintchineConst_le_anisoLittlewoodConst_one_left hr
  have h2 := anisoLittlewoodConst_one_right_le_steinhausKhintchineConst hr
  have h3 : anisoLittlewoodConst ℂ 1 r ≤ anisoLittlewoodConst ℂ r 1 :=
    anisoLittlewoodConst_le_flip_of_le (𝕜 := ℂ) zero_lt_one (one_le_two.trans hr)
  exact ⟨le_antisymm h1 (h3.trans h2), le_antisymm h3 (h2.trans h1)⟩

/-- **Equation `\eqref{L_12^C;L_21^C}` (first identity)**:
`L_{1,2}^ℂ = 2 / √π`. -/
theorem anisoLittlewoodConst_complex_one_two_eq :
    anisoLittlewoodConst ℂ 1 2 = ENNReal.ofReal (2 / √Real.pi) := by
  rw [← (steinhausKhintchineConst_eq_anisoLittlewoodConst_complex le_rfl).1,
    steinhausKhintchineConst_two_eq_sawaConst, BanachLocalTheory.sawaConst_def]

/-- **Equation `\eqref{L_12^C;L_21^C}` (second identity)**:
`L_{2,1}^ℂ = 2 / √π`. -/
theorem anisoLittlewoodConst_complex_two_one_eq :
    anisoLittlewoodConst ℂ 2 1 = ENNReal.ofReal (2 / √Real.pi) := by
  rw [← (steinhausKhintchineConst_eq_anisoLittlewoodConst_complex le_rfl).2,
    anisoLittlewoodConst_complex_one_two_eq]

end BleiKhintchineAndMainTheorem

end Papers.arxiv_2407_06804

end
