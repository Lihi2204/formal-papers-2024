module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renata Kallosh, Andrei Linde, "Landscape of
   Modular Cosmology", arXiv:2411.07552 (v1), https://arxiv.org/abs/2411.07552. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07552.KillingProperties
public import Papers.arxiv_2411_07552.KillingSaddle

import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho

/-!
# Explicit Killing Coordinate Examples, Symmetry Breaking, and Plateau Separation

Formalization of Section 7.2 (`MM01111.tex`, lines 890–953) of *Landscape of Modular Cosmology*
(`arXiv:2411.07552v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Symmetric `n = 1` case vs. non-symmetric `n = 2` counterexample**:
  `alphaAttractorPotential_killingFamilyPos_pair_one_symm`,
  `alphaAttractorPotential_killingFamilyPos_pair_two_not_neg_snd`, and
  `alphaAttractorPotential_killingFamilyPos_pair_two_not_neg_fst` (`MM01111.tex:903`, Fig. 17).
* **Explicit `n`-family (`wordSL2Z [0, ∓n]`)**: `killingFamilyPos_pair_zero_neg`,
  `killingFamilyPos_pair_zero_pos`, `killingFamilyPos_zero_eq_original`, and
  `killingFamilyPos_pair_examples` (`n = 0, 1, 2, 3`, `MM01111.tex:894–900`).
* **Explicit `k`-family (`wordSL2Z [0, ∓k, ±1]`)**: `killingFamilyPos_triple_neg_pos`,
  `killingFamilyPos_triple_pos_neg`, and `killingFamilyPos_triple_examples` (`k = 0, 1, 2, 3, 4`,
  `MM01111.tex:917–923`, recording that `k = 0` yields the `T^{±1}`-shifted charts `i e^Φ ± 1`).
* **Plateau separation growth (`MM01111.tex:937`)**: `plateau_threshold_separation`,
  `plateau_separation_strictMono`, `plateau_separation_pair_strictMono`, and
  `plateau_separation_triple_strictMono`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07552

open Bundle Complex Filter Manifold ModularForm Real Set Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups

section SeparateReflectionExamples

/-- For `n = 1` (`wordSL2Z [0, -1]`, saddle at `1/2 + i/2`), both separate reflections `φ̃ ↦ -φ̃`
and `ϑ ↦ -ϑ` preserve `alphaAttractorPotential V₀`. -/
theorem alphaAttractorPotential_killingFamilyPos_pair_one_symm (V₀ α : ℝ) (hα : 0 < α)
    (p : ↥(killingStrip α)) :
    alphaAttractorPotential V₀
        (killingFamilyPos (wordSL2Z [0, -1]) α hα
          ⟨(p.1.1, -p.1.2), neg_snd_mem_killingStrip p.2⟩) =
      alphaAttractorPotential V₀ (killingFamilyPos (wordSL2Z [0, -1]) α hα p) ∧
    alphaAttractorPotential V₀
        (killingFamilyPos (wordSL2Z [0, -1]) α hα
          ⟨(-p.1.1, p.1.2), neg_fst_mem_killingStrip p.2⟩) =
      alphaAttractorPotential V₀ (killingFamilyPos (wordSL2Z [0, -1]) α hα p) := by
  have hcoe := wordSL2Z_pair_zero_coe (-1)
  have ha : wordSL2Z [0, -1] 0 0 = 0 := congrFun (congrFun hcoe 0) 0
  have hb : wordSL2Z [0, -1] 0 1 = -1 := congrFun (congrFun hcoe 0) 1
  have hc : wordSL2Z [0, -1] 1 0 = 1 := congrFun (congrFun hcoe 1) 0
  have hd : wordSL2Z [0, -1] 1 1 = -1 := congrFun (congrFun hcoe 1) 1
  have hm : 2 * (wordSL2Z [0, -1] 0 1 * wordSL2Z [0, -1] 1 1 +
        wordSL2Z [0, -1] 0 0 * wordSL2Z [0, -1] 1 0) =
      (1 : ℤ) * (wordSL2Z [0, -1] 1 0 ^ 2 + wordSL2Z [0, -1] 1 1 ^ 2) := by
    rw [ha, hb, hc, hd]; norm_num
  exact ⟨potential_killingFamilyPos_neg_snd_of_half_int _ hm α hα _
      (alphaAttractorPotential_smul_SL2Z V₀) (alphaAttractorPotential_J_smul V₀) p,
    potential_killingFamilyPos_neg_fst_of_half_int _ hm α hα _
      (alphaAttractorPotential_smul_SL2Z V₀) (alphaAttractorPotential_J_smul V₀) p⟩

private theorem wordSL2Z_pair_zero_neg_two_params :
    bottomSqSum (wordSL2Z [0, -2]) = 5 ∧ crossDot (wordSL2Z [0, -2]) = 2 := by
  have hcoe := wordSL2Z_pair_zero_coe (-2)
  have ha : wordSL2Z [0, -2] 0 0 = 0 := congrFun (congrFun hcoe 0) 0
  have hb : wordSL2Z [0, -2] 0 1 = -1 := congrFun (congrFun hcoe 0) 1
  have hc : wordSL2Z [0, -2] 1 0 = 1 := congrFun (congrFun hcoe 1) 0
  have hd : wordSL2Z [0, -2] 1 1 = -2 := congrFun (congrFun hcoe 1) 1
  refine ⟨?_, ?_⟩
  · rw [bottomSqSum_apply, hc, hd]; norm_num
  · rw [crossDot_apply, ha, hb, hc, hd]; norm_num

/-- **Separate-reflection counterexample for `n = 2` (`MM01111.tex:903`, right panel of
Fig. 17)**: while `Φ ↦ -Φ` holds everywhere, the separate angular reflection `ϑ ↦ -ϑ` does
NOT preserve `alphaAttractorPotential V₀` in `killingFamilyPos (wordSL2Z [0, -2])`. -/
theorem alphaAttractorPotential_killingFamilyPos_pair_two_not_neg_snd (V₀ α : ℝ)
    (hV₀ : 0 < V₀) (hα : 0 < α) :
    ∃ p : ↥(killingStrip α),
      alphaAttractorPotential V₀
          (killingFamilyPos (wordSL2Z [0, -2]) α hα
            ⟨(p.1.1, -p.1.2), neg_snd_mem_killingStrip p.2⟩) ≠
        alphaAttractorPotential V₀ (killingFamilyPos (wordSL2Z [0, -2]) α hα p) := by
  let g := wordSL2Z [0, -2]
  obtain ⟨hbs5, hcd2⟩ := wordSL2Z_pair_zero_neg_two_params
  let τp : ℍ := ⟨1 / 2 + Complex.I * (Real.sqrt 3 / 6), by simp [Real.sqrt_pos]⟩
  let τm : ℍ := ⟨3 / 10 + Complex.I * (Real.sqrt 3 / 6), by simp [Real.sqrt_pos]⟩
  let p := (killingFamilyPos g α hα).symm τp
  refine ⟨p, ?_⟩
  have hp_val : killingFamilyPos g α hα p = τp :=
    (killingFamilyPos g α hα).apply_symm_apply τp
  have hp_neg_val : killingFamilyPos g α hα
      ⟨(p.1.1, -p.1.2), neg_snd_mem_killingStrip p.2⟩ = τm := by
    apply UpperHalfPlane.ext
    have hre_p : (killingFamilyPos g α hα p).re = 1 / 2 := by rw [hp_val]; simp [τp]
    have him_p : (killingFamilyPos g α hα p).im = Real.sqrt 3 / 6 := by rw [hp_val]; simp [τp]
    have hre_neg : (killingFamilyPos g α hα
        ⟨(p.1.1, -p.1.2), neg_snd_mem_killingStrip p.2⟩).re = 3 / 10 := by
      rw [killingFamilyPos_re, hbs5, hcd2]
      rw [killingFamilyPos_re, hbs5, hcd2] at hre_p
      simp only [mul_neg, Real.sin_neg]
      linarith
    have him_neg : (killingFamilyPos g α hα
        ⟨(p.1.1, -p.1.2), neg_snd_mem_killingStrip p.2⟩).im = Real.sqrt 3 / 6 := by
      rw [killingFamilyPos_im, hbs5]
      rw [killingFamilyPos_im, hbs5] at him_p
      simpa [mul_neg, Real.cos_neg] using him_p
    apply Complex.ext
    · rw [UpperHalfPlane.coe_re, hre_neg]; simp [τm]
    · rw [UpperHalfPlane.coe_im, him_neg]; simp [τm]
  have hτp_zero : alphaAttractorPotential V₀ τp = 0 := by
    have hST : (ModularGroup.S * ModularGroup.T ^ (-1 : ℤ)) • UpperHalfPlane.ρ = τp := by
      apply UpperHalfPlane.ext
      rw [mul_smul, ModularGroup.coe_S_smul, ModularGroup.coe_T_zpow_smul_eq,
        ← UpperHalfPlane.re_add_im UpperHalfPlane.ρ, UpperHalfPlane.re_ρ, rho_im]
      push_cast
      have hden : -(1 / 2 : ℂ) + Real.sqrt 3 / 2 * Complex.I + -1 ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp at him
      have hprod : (-(1 / 2 : ℂ) + Real.sqrt 3 / 2 * Complex.I + -1) * τp = -1 := by
        simp only [τp]
        have hsq : Complex.I ^ 2 = -1 := Complex.I_sq
        have hr3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        calc
          (-(1 / 2 : ℂ) + Real.sqrt 3 / 2 * Complex.I + -1) *
              (1 / 2 + Complex.I * (Real.sqrt 3 / 6))
            = -(3 / 4) + Complex.I ^ 2 * ((Real.sqrt 3 : ℂ) ^ 2 / 12) := by ring
          _ = -1 := by rw [hsq, hr3]; norm_num
      rw [div_eq_iff hden, eq_comm, mul_comm]
      exact hprod
    rw [← hST, alphaAttractorPotential_smul_SL2Z,
      (alphaAttractorPotential_eq_zero_iff hV₀ _).mpr TauCeti.ModularForm.j_ρ]
  have hτm_ne : alphaAttractorPotential V₀ τm ≠ 0 := by
    rw [ne_eq, alphaAttractorPotential_eq_zero_iff hV₀]
    intro hj0
    let γ₀ : SL(2, ℤ) := ModularGroup.T ^ (2 : ℤ) * ModularGroup.S
    let z : ℍ := γ₀ • τm
    have hz_coe : (z : ℂ) = 7 / 26 + Complex.I * (25 * Real.sqrt 3 / 26) := by
      rw [show z = γ₀ • τm from rfl, mul_smul, ModularGroup.coe_T_zpow_smul_eq,
        ModularGroup.coe_S_smul]
      have hτm_ne0 : (τm : ℂ) ≠ 0 := τm.ne_zero
      have hinv : -1 / (τm : ℂ) = -45 / 26 + Complex.I * (25 * Real.sqrt 3 / 26) := by
        have hprod : (-45 / 26 + Complex.I * (25 * Real.sqrt 3 / 26)) * (τm : ℂ) = -1 := by
          simp only [τm]
          have hsq : Complex.I ^ 2 = -1 := Complex.I_sq
          have hr3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
            rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
          calc
            (-45 / 26 + Complex.I * (25 * Real.sqrt 3 / 26)) *
                (3 / 10 + Complex.I * (Real.sqrt 3 / 6))
              = -27 / 52 + Complex.I ^ 2 * ((Real.sqrt 3 : ℂ) ^ 2 * 25 / 156) +
                  Complex.I * 0 := by ring
            _ = -1 := by rw [hsq, hr3]; norm_num
        exact (div_eq_iff hτm_ne0).mpr hprod.symm
      rw [hinv]; push_cast; ring
    have hz_fdo : z ∈ ModularGroup.fdo := by
      have hre_z : z.re = 7 / 26 := by
        rw [← UpperHalfPlane.coe_re, hz_coe]
        simp
      have him_z : z.im = 25 * Real.sqrt 3 / 26 := by
        rw [← UpperHalfPlane.coe_im, hz_coe]
        simp
      refine ⟨?_, ?_⟩
      · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre_z, him_z]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      · rw [hre_z, abs_of_pos (by norm_num)]; norm_num
    have hjeq : TauCeti.ModularForm.j z = TauCeti.ModularForm.j UpperHalfPlane.ρ := by
      rw [show z = γ₀ • τm from rfl, TauCeti.ModularForm.j_smul_SL2Z, hj0,
        TauCeti.ModularForm.j_ρ]
    obtain ⟨δ, hδ⟩ := TauCeti.ModularGroup.j_eq_j_iff.mp hjeq
    rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hz_fdo
        (hδ ▸ ModularGroup.ρ_mem_fd) with rfl | rfl
    · rw [one_smul] at hδ
      have hre_eq := congrArg UpperHalfPlane.re hδ
      rw [← UpperHalfPlane.coe_re, hz_coe, UpperHalfPlane.re_ρ] at hre_eq
      simp at hre_eq; norm_num at hre_eq
    · rw [ModularGroup.SL_neg_smul, one_smul] at hδ
      have hre_eq := congrArg UpperHalfPlane.re hδ
      rw [← UpperHalfPlane.coe_re, hz_coe, UpperHalfPlane.re_ρ] at hre_eq
      simp at hre_eq; norm_num at hre_eq
  rw [hp_val, hp_neg_val, hτp_zero]
  exact hτm_ne

/-- The separate inflaton reflection `φ̃ ↦ -φ̃` also fails to preserve
`alphaAttractorPotential V₀` for `n = 2` (`wordSL2Z [0, -2]`). -/
theorem alphaAttractorPotential_killingFamilyPos_pair_two_not_neg_fst (V₀ α : ℝ)
    (hV₀ : 0 < V₀) (hα : 0 < α) :
    ∃ p : ↥(killingStrip α),
      alphaAttractorPotential V₀
          (killingFamilyPos (wordSL2Z [0, -2]) α hα
            ⟨(-p.1.1, p.1.2), neg_fst_mem_killingStrip p.2⟩) ≠
        alphaAttractorPotential V₀ (killingFamilyPos (wordSL2Z [0, -2]) α hα p) := by
  obtain ⟨p, hp⟩ := alphaAttractorPotential_killingFamilyPos_pair_two_not_neg_snd V₀ α hV₀ hα
  refine ⟨p, ?_⟩
  let q : ↥(killingStrip α) := ⟨(p.1.1, -p.1.2), neg_snd_mem_killingStrip p.2⟩
  have h1 : (⟨(-p.1.1, p.1.2), neg_fst_mem_killingStrip p.2⟩ : ↥(killingStrip α)) =
      ⟨(-q.1.1, -q.1.2), neg_mem_killingStrip q.2⟩ := by
    apply Subtype.ext; ext <;> simp [q]
  rw [h1, alphaAttractorPotential_killingFamilyPos_neg]
  exact hp

end SeparateReflectionExamples

section ExplicitExamples

/-- Section 7.2 `n`-family (`wordSL2Z [0, -n]`):
`τ⁺ = i e^Φ / (n² + 1) + n / (n² + 1)`. -/
theorem killingFamilyPos_pair_zero_neg (n : ℤ) (α : ℝ) (hα : 0 < α)
    (p : ↥(killingStrip α)) :
    ((killingFamilyPos (wordSL2Z [0, -n]) α hα p : ℍ) : ℂ) =
      Complex.I * Complex.exp (kappa α * (p.1.1 - Complex.I * p.1.2)) / ((n : ℂ) ^ 2 + 1) +
        (n : ℂ) / ((n : ℂ) ^ 2 + 1) := by
  have hcoe := wordSL2Z_pair_zero_coe (-n)
  have ha : wordSL2Z [0, -n] 0 0 = 0 := congrFun (congrFun hcoe 0) 0
  have hb : wordSL2Z [0, -n] 0 1 = -1 := congrFun (congrFun hcoe 0) 1
  have hc : wordSL2Z [0, -n] 1 0 = 1 := congrFun (congrFun hcoe 1) 0
  have hd : wordSL2Z [0, -n] 1 1 = -n := congrFun (congrFun hcoe 1) 1
  rw [killingFamilyPos_coe, bottomSqSum_apply, crossDot_apply, ha, hb, hc, hd]
  push_cast
  ring

/-- Section 7.2 `n`-family (`wordSL2Z [0, n]`):
`τ⁺ = i e^Φ / (n² + 1) - n / (n² + 1)`. -/
theorem killingFamilyPos_pair_zero_pos (n : ℤ) (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    ((killingFamilyPos (wordSL2Z [0, n]) α hα p : ℍ) : ℂ) =
      Complex.I * Complex.exp (kappa α * (p.1.1 - Complex.I * p.1.2)) / ((n : ℂ) ^ 2 + 1) -
        (n : ℂ) / ((n : ℂ) ^ 2 + 1) := by
  have h := killingFamilyPos_pair_zero_neg (-n) α hα p
  simp only [neg_neg, Int.cast_neg, neg_sq] at h
  rw [h]; ring

/-- At `n = 0` (`1` or `wordSL2Z [0, 0]`), `killingFamilyPos` recovers the original Killing
coordinate system `killingDiffeo α hα`. -/
theorem killingFamilyPos_zero_eq_original (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    killingFamilyPos (1 : SL(2, ℤ)) α hα p = killingDiffeo α hα p ∧
      killingFamilyPos (wordSL2Z [0, 0]) α hα p = killingDiffeo α hα p := by
  constructor
  · apply UpperHalfPlane.ext
    rw [killingFamilyPos_coe, killingDiffeo_coe, killingComplex_apply]
    simp [bottomSqSum_apply, crossDot_apply]
  · apply UpperHalfPlane.ext
    have h := killingFamilyPos_pair_zero_pos 0 α hα p
    rw [killingDiffeo_coe, killingComplex_apply]
    simpa using h

/-- Explicit Section 7.2 `n`-family examples (`MM01111.tex:899–900`) for `n = 0, 1, 2, 3`. -/
theorem killingFamilyPos_pair_examples (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    let eΦ := Complex.I * Complex.exp (kappa α * (p.1.1 - Complex.I * p.1.2))
    ((killingFamilyPos (wordSL2Z [0, 0]) α hα p : ℍ) : ℂ) = eΦ ∧
    (((killingFamilyPos (wordSL2Z [0, -1]) α hα p : ℍ) : ℂ) = eΦ / 2 + 1 / 2 ∧
      ((killingFamilyPos (wordSL2Z [0, 1]) α hα p : ℍ) : ℂ) = eΦ / 2 - 1 / 2) ∧
    (((killingFamilyPos (wordSL2Z [0, -2]) α hα p : ℍ) : ℂ) = eΦ / 5 + 2 / 5 ∧
      ((killingFamilyPos (wordSL2Z [0, 2]) α hα p : ℍ) : ℂ) = eΦ / 5 - 2 / 5) ∧
    (((killingFamilyPos (wordSL2Z [0, -3]) α hα p : ℍ) : ℂ) = eΦ / 10 + 3 / 10 ∧
      ((killingFamilyPos (wordSL2Z [0, 3]) α hα p : ℍ) : ℂ) = eΦ / 10 - 3 / 10) := by
  simp only [killingFamilyPos_pair_zero_pos]
  norm_num

/-- Section 7.2 `k`-family positive branch (`wordSL2Z [0, -k, 1]`):
`τ⁺ = i e^Φ / (2k² + 2k + 1) + (2k + 1) / (2k² + 2k + 1)`. -/
theorem killingFamilyPos_triple_neg_pos (k : ℤ) (α : ℝ) (hα : 0 < α)
    (p : ↥(killingStrip α)) :
    ((killingFamilyPos (wordSL2Z [0, -k, 1]) α hα p : ℍ) : ℂ) =
      Complex.I * Complex.exp (kappa α * (p.1.1 - Complex.I * p.1.2)) /
          (2 * (k : ℂ) ^ 2 + 2 * (k : ℂ) + 1) +
        (2 * (k : ℂ) + 1) / (2 * (k : ℂ) ^ 2 + 2 * (k : ℂ) + 1) := by
  have hcoe := wordSL2Z_triple_neg_pos_coe k
  have ha : wordSL2Z [0, -k, 1] 0 0 = -1 := congrFun (congrFun hcoe 0) 0
  have hb : wordSL2Z [0, -k, 1] 0 1 = -1 := congrFun (congrFun hcoe 0) 1
  have hc : wordSL2Z [0, -k, 1] 1 0 = -k := congrFun (congrFun hcoe 1) 0
  have hd : wordSL2Z [0, -k, 1] 1 1 = -(k + 1) := congrFun (congrFun hcoe 1) 1
  rw [killingFamilyPos_coe, bottomSqSum_apply, crossDot_apply, ha, hb, hc, hd]
  push_cast
  ring

/-- Section 7.2 `k`-family negative branch (`wordSL2Z [0, k, -1]`):
`τ⁺ = i e^Φ / (2k² + 2k + 1) - (2k + 1) / (2k² + 2k + 1)`. -/
theorem killingFamilyPos_triple_pos_neg (k : ℤ) (α : ℝ) (hα : 0 < α)
    (p : ↥(killingStrip α)) :
    ((killingFamilyPos (wordSL2Z [0, k, -1]) α hα p : ℍ) : ℂ) =
      Complex.I * Complex.exp (kappa α * (p.1.1 - Complex.I * p.1.2)) /
          (2 * (k : ℂ) ^ 2 + 2 * (k : ℂ) + 1) -
        (2 * (k : ℂ) + 1) / (2 * (k : ℂ) ^ 2 + 2 * (k : ℂ) + 1) := by
  have hcoe := wordSL2Z_triple_pos_neg_coe k
  have ha : wordSL2Z [0, k, -1] 0 0 = -1 := congrFun (congrFun hcoe 0) 0
  have hb : wordSL2Z [0, k, -1] 0 1 = 1 := congrFun (congrFun hcoe 0) 1
  have hc : wordSL2Z [0, k, -1] 1 0 = k := congrFun (congrFun hcoe 1) 0
  have hd : wordSL2Z [0, k, -1] 1 1 = -(k + 1) := congrFun (congrFun hcoe 1) 1
  rw [killingFamilyPos_coe, bottomSqSum_apply, crossDot_apply, ha, hb, hc, hd]
  push_cast
  ring

/-- Explicit Section 7.2 `k`-family examples (`MM01111.tex:917–923`) for `k = 0, 1, 2, 3, 4`
(note at `k = 0`, `wordSL2Z [0, 0, ±1]` produces `i e^Φ ± 1 = T^{±1} • (i e^Φ)`, which gives
the same potential as the original Killing coordinate system by `T`-invariance). -/
theorem killingFamilyPos_triple_examples (V₀ α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    let eΦ := Complex.I * Complex.exp (kappa α * (p.1.1 - Complex.I * p.1.2))
    (((killingFamilyPos (wordSL2Z [0, 0, 1]) α hα p : ℍ) : ℂ) = eΦ + 1 ∧
      ((killingFamilyPos (wordSL2Z [0, 0, -1]) α hα p : ℍ) : ℂ) = eΦ - 1 ∧
      alphaAttractorPotential V₀ (killingFamilyPos (wordSL2Z [0, 0, 1]) α hα p) =
        alphaAttractorPotential V₀ (killingDiffeo α hα p) ∧
      alphaAttractorPotential V₀ (killingFamilyPos (wordSL2Z [0, 0, -1]) α hα p) =
        alphaAttractorPotential V₀ (killingDiffeo α hα p)) ∧
    (((killingFamilyPos (wordSL2Z [0, -1, 1]) α hα p : ℍ) : ℂ) = eΦ / 5 + 3 / 5 ∧
      ((killingFamilyPos (wordSL2Z [0, 1, -1]) α hα p : ℍ) : ℂ) = eΦ / 5 - 3 / 5) ∧
    (((killingFamilyPos (wordSL2Z [0, -2, 1]) α hα p : ℍ) : ℂ) = eΦ / 13 + 5 / 13 ∧
      ((killingFamilyPos (wordSL2Z [0, 2, -1]) α hα p : ℍ) : ℂ) = eΦ / 13 - 5 / 13) ∧
    (((killingFamilyPos (wordSL2Z [0, -3, 1]) α hα p : ℍ) : ℂ) = eΦ / 25 + 7 / 25 ∧
      ((killingFamilyPos (wordSL2Z [0, 3, -1]) α hα p : ℍ) : ℂ) = eΦ / 25 - 7 / 25) ∧
    (((killingFamilyPos (wordSL2Z [0, -4, 1]) α hα p : ℍ) : ℂ) = eΦ / 41 + 9 / 41 ∧
      ((killingFamilyPos (wordSL2Z [0, 4, -1]) α hα p : ℍ) : ℂ) = eΦ / 41 - 9 / 41) := by
  have hk0_p : ((killingFamilyPos (wordSL2Z [0, 0, 1]) α hα p : ℍ) : ℂ) =
      Complex.I * Complex.exp (kappa α * (p.1.1 - Complex.I * p.1.2)) + 1 := by
    have h := killingFamilyPos_triple_neg_pos 0 α hα p
    rw [neg_zero] at h
    rw [h]
    norm_num
  have hk0_m : ((killingFamilyPos (wordSL2Z [0, 0, -1]) α hα p : ℍ) : ℂ) =
      Complex.I * Complex.exp (kappa α * (p.1.1 - Complex.I * p.1.2)) - 1 := by
    rw [killingFamilyPos_triple_pos_neg 0 α hα p]
    norm_num
  have hk0_pos : killingFamilyPos (wordSL2Z [0, 0, 1]) α hα p =
      ModularGroup.T • killingDiffeo α hα p := by
    apply UpperHalfPlane.ext
    rw [hk0_p, ModularGroup.coe_T_smul, killingDiffeo_coe, killingComplex_apply]
  have hk0_neg : killingFamilyPos (wordSL2Z [0, 0, -1]) α hα p =
      ModularGroup.T⁻¹ • killingDiffeo α hα p := by
    apply UpperHalfPlane.ext
    have hTinv : ((ModularGroup.T⁻¹ • killingDiffeo α hα p : ℍ) : ℂ) =
        killingComplex α p.1 - 1 := by
      have h : ((ModularGroup.T ^ (-1 : ℤ) • killingDiffeo α hα p : ℍ) : ℂ) =
          killingDiffeo α hα p + (-1 : ℤ) := ModularGroup.coe_T_zpow_smul_eq _
      simp only [zpow_neg_one, Int.cast_neg, Int.cast_one] at h
      rw [h, killingDiffeo_coe]
      ring
    rw [hk0_m, hTinv, killingComplex_apply]
  refine ⟨⟨hk0_p, hk0_m, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hk0_pos, alphaAttractorPotential_smul_SL2Z]
  · rw [hk0_neg, alphaAttractorPotential_smul_SL2Z]
  all_goals
    simp only [killingFamilyPos_triple_neg_pos, killingFamilyPos_triple_pos_neg]
    norm_num

end ExplicitExamples

section PlateauSeparation

/-- For any positive height threshold `M > 0` (such as `M = 2`, the end-of-inflation plateau
boundary in `MM01111.tex:584, 937`), along the canonical axis `ϑ = 0` in `killingFamilyPos g`,
the upper-plateau threshold `Im τ⁺ = M` and its `conjOmega g` lower-plateau counterpart lie at
`φ̃ = ± (κ α)⁻¹ * log (M * (c² + d²))`, separated by `2 * (κ α)⁻¹ * log (M * (c² + d²))`. -/
theorem plateau_threshold_separation (g : SL(2, ℤ)) (V₀ α M : ℝ)
    (hα : 0 < α) (hM : 0 < M) :
    let φt : ℝ := (kappa α)⁻¹ * Real.log (M * bottomSqSum g)
    let pPos : ↥(killingStrip α) :=
      ⟨(φt, 0), (mem_killingStrip_iff α _).mpr (by simp [Real.pi_pos])⟩
    let pNeg : ↥(killingStrip α) :=
      ⟨(-φt, 0), (mem_killingStrip_iff α _).mpr (by simp [Real.pi_pos])⟩
    (killingFamilyPos g α hα pPos).im = M ∧
      killingFamilyPos g α hα pNeg = conjOmega g • killingFamilyPos g α hα pPos ∧
      alphaAttractorPotential V₀ (killingFamilyPos g α hα pNeg) =
        alphaAttractorPotential V₀ (killingFamilyPos g α hα pPos) ∧
      pPos.1.1 - pNeg.1.1 = 2 * (kappa α)⁻¹ * Real.log (M * bottomSqSum g) := by
  intro φt pPos pNeg
  have him : (killingFamilyPos g α hα pPos).im = M := by
    rw [killingFamilyPos_im]
    simp only [pPos, φt, mul_zero, Real.cos_zero, mul_one]
    rw [mul_inv_cancel_left₀ (kappa_ne_zero hα),
      Real.exp_log (mul_pos hM (bottomSqSum_pos g)),
      mul_div_cancel_right₀ _ (bottomSqSum_ne_zero g)]
  have hneg : killingFamilyPos g α hα pNeg = conjOmega g • killingFamilyPos g α hα pPos := by
    have hp : pNeg = ⟨(-pPos.1.1, -pPos.1.2), neg_mem_killingStrip pPos.2⟩ := by
      apply Subtype.ext; ext <;> simp [pNeg, pPos]
    rw [hp, killingFamilyPos_neg_eq_smul]
  have hpot : alphaAttractorPotential V₀ (killingFamilyPos g α hα pNeg) =
      alphaAttractorPotential V₀ (killingFamilyPos g α hα pPos) := by
    rw [hneg, alphaAttractorPotential_smul_SL2Z]
  refine ⟨him, hneg, hpot, ?_⟩
  simp only [pPos, pNeg, φt]
  ring

/-- The plateau-boundary coordinate separation `2 * (κ α)⁻¹ * log (M * (c² + d²))` grows
strictly with `c² + d²` (`MM01111.tex:937`). -/
theorem plateau_separation_strictMono {α M : ℝ} (hα : 0 < α) (hM : 0 < M)
    {g₁ g₂ : SL(2, ℤ)} (hlt : bottomSqSum g₁ < bottomSqSum g₂) :
    2 * (kappa α)⁻¹ * Real.log (M * bottomSqSum g₁) <
      2 * (kappa α)⁻¹ * Real.log (M * bottomSqSum g₂) := by
  have hk_pos : 0 < 2 * (kappa α)⁻¹ := mul_pos two_pos (inv_pos.mpr (kappa_pos hα))
  have hlog := Real.log_lt_log (mul_pos hM (bottomSqSum_pos g₁)) (mul_lt_mul_of_pos_left hlt hM)
  exact mul_lt_mul_of_pos_left hlog hk_pos

/-- Along the `n`-family `wordSL2Z [0, -n]`, `c² + d² = n² + 1`, so plateau separation strictly
increases for `0 ≤ n₁ < n₂`. -/
theorem plateau_separation_pair_strictMono {α M : ℝ} (hα : 0 < α) (hM : 0 < M)
    {n₁ n₂ : ℤ} (hn₁ : 0 ≤ n₁) (hlt : n₁ < n₂) :
    2 * (kappa α)⁻¹ * Real.log (M * bottomSqSum (wordSL2Z [0, -n₁])) <
      2 * (kappa α)⁻¹ * Real.log (M * bottomSqSum (wordSL2Z [0, -n₂])) := by
  apply plateau_separation_strictMono hα hM
  have hbs : ∀ n : ℤ, bottomSqSum (wordSL2Z [0, -n]) = (n : ℝ) ^ 2 + 1 := fun n ↦ by
    have hcoe := wordSL2Z_pair_zero_coe (-n)
    have hc : wordSL2Z [0, -n] 1 0 = 1 := congrFun (congrFun hcoe 1) 0
    have hd : wordSL2Z [0, -n] 1 1 = -n := congrFun (congrFun hcoe 1) 1
    rw [bottomSqSum_apply, hc, hd]
    push_cast; ring
  rw [hbs n₁, hbs n₂]
  have hr1 : (0 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hrlt : (n₁ : ℝ) < n₂ := by exact_mod_cast hlt
  nlinarith

/-- Along the `k`-family `wordSL2Z [0, -k, 1]`, `c² + d² = 2k² + 2k + 1`, so plateau separation
strictly increases for `0 ≤ k₁ < k₂` (`MM01111.tex:937`, illustrated up to `k = 4` in Fig. 19). -/
theorem plateau_separation_triple_strictMono {α M : ℝ} (hα : 0 < α) (hM : 0 < M)
    {k₁ k₂ : ℤ} (hk₁ : 0 ≤ k₁) (hlt : k₁ < k₂) :
    2 * (kappa α)⁻¹ * Real.log (M * bottomSqSum (wordSL2Z [0, -k₁, 1])) <
      2 * (kappa α)⁻¹ * Real.log (M * bottomSqSum (wordSL2Z [0, -k₂, 1])) := by
  apply plateau_separation_strictMono hα hM
  have hbs : ∀ k : ℤ, bottomSqSum (wordSL2Z [0, -k, 1]) = 2 * (k : ℝ) ^ 2 + 2 * k + 1 :=
    fun k ↦ by
      have hcoe := wordSL2Z_triple_neg_pos_coe k
      have hc : wordSL2Z [0, -k, 1] 1 0 = -k := congrFun (congrFun hcoe 1) 0
      have hd : wordSL2Z [0, -k, 1] 1 1 = -(k + 1) := congrFun (congrFun hcoe 1) 1
      rw [bottomSqSum_apply, hc, hd]
      push_cast; ring
  rw [hbs k₁, hbs k₂]
  have hr1 : (0 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
  have hrlt : (k₁ : ℝ) < k₂ := by exact_mod_cast hlt
  nlinarith

end PlateauSeparation

end Papers.arxiv_2411_07552
