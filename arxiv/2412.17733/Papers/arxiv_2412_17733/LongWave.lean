module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.QuantitativeDimerFput
public import Papers.arxiv_2412_17733.LyapunovSchmidt
public import Papers.arxiv_2412_17733.LyapunovCenter
public import Papers.arxiv_2412_17733.SymmetricBifurcation
public import Papers.arxiv_2412_17733.ConcreteSymmetries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Sqrt

/-!
# Long-Wave Periodic Solutions, Proof 4 of Theorem 1, and Concrete Lattice Instantiations

This module formalizes under standard Lean axioms Section 6.2 (`sec: app of abstract quant`),
Proof 4 of `thm: main` (`thm_main_via_quantitative`), and joint intended-domain non-vacuity
instantiations of `arXiv:2412.17733v1`.

## Main declarations

* `Papers.arxiv_2412_17733.c_eps`: long-wave speed parametrization
  `c_ε = √(c_⋆² + ε²)`.
* `Papers.arxiv_2412_17733.thm_long_wave_family` and `thm_long_wave_solutions`: long-wave
  scaled periodic traveling-wave family `p_ε^α(X) = α ε² φ_ε^α(ε Ω_ε^α X)` (`0 < ε < 1`,
  `|α| ≤ a_per`), uniform boundedness of `ε Ω_ε^α`, improved `O(ε)` frequency Lipschitz
  estimate `|Ω_ε^α - Ω_ε^{α'}| ≤ L_Ω ε |α - α'|`, and uniform `Cal_per^k` supremum and
  Lipschitz estimates for every `k : ℕ`.
* `Papers.arxiv_2412_17733.thm_main_via_quantitative`: Proof 4 of `thm: main` for every
  supersonic wave speed `|c| > c_⋆` via `thm_quant_dimer_fput` and `c²`-invariance.
* `Papers.arxiv_2412_17733.generalDimer_instantiates_all`, `massDimer_instantiates_symmetry`,
  `springDimer_instantiates_symmetry`: concrete non-degenerate polynomial dimer FPUT lattices
  simultaneously satisfying all hypotheses of Proofs 1–4, the §6.2 long-wave scaling, and
  concrete mass- and spring-dimer symmetries.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Sobolev Topology TauCeti
open scoped InnerProductSpace NNReal Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Speed parametrization `c_ε` and `c²`-invariance -/

section LongWaveHelpers

/-- Long-wave wave-speed parametrization `c_ε = √(c_⋆² + ε²)` (`arXiv:2412.17733v1`, §6.2). -/
def c_eps (κ m ε : ℝ) : ℝ :=
  √(speedOfSound κ (1 / m) ^ 2 + ε ^ 2)

theorem c_eps_def (κ m ε : ℝ) :
    c_eps κ m ε = √(speedOfSound κ (1 / m) ^ 2 + ε ^ 2) := by rfl

theorem speedOfSound_pos {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) : 0 < speedOfSound κ w := by
  rw [speedOfSound_def]
  exact Real.sqrt_pos.2 (div_pos (by positivity) (by positivity))

theorem c_eps_sq (κ m ε : ℝ) :
    c_eps κ m ε ^ 2 = speedOfSound κ (1 / m) ^ 2 + ε ^ 2 := by
  rw [c_eps_def]
  exact Real.sq_sqrt (by positivity)

theorem c_eps_pos {κ m ε : ℝ} (hκ : 0 < κ) (hm : 0 < m) : 0 < c_eps κ m ε := by
  rw [c_eps_def]
  have hs := speedOfSound_pos hκ (one_div_pos.2 hm)
  exact Real.sqrt_pos.2 (by positivity)

theorem speedOfSound_lt_c_eps {κ m ε : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hε : 0 < ε) :
    speedOfSound κ (1 / m) < |c_eps κ m ε| := by
  have hs := speedOfSound_pos hκ (one_div_pos.2 hm)
  have hc : 0 < c_eps κ m ε := c_eps_pos hκ hm
  rw [abs_of_pos hc]
  refine (sq_lt_sq₀ hs.le hc.le).1 ?_
  rw [c_eps_sq]
  linarith [sq_pos_of_pos hε]

theorem c_eps_le {κ m ε₀ ε : ℝ} (hε : |ε| ≤ ε₀) :
    |c_eps κ m ε| ≤ √(speedOfSound κ (1 / m) ^ 2 + ε₀ ^ 2) := by
  rw [c_eps_def, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [sq_abs ε, abs_nonneg ε, hε]

theorem muVec_neg_speed (κ c ω : ℝ) : muVec κ (-c) ω = muVec κ c ω := by
  rw [muVec_def, muVec_def, neg_sq]

theorem Nu_c_neg_speed (κ c ω : ℝ) : Nu_c κ (-c) ω = Nu_c κ c ω := by
  rw [Nu_c_def, Nu_c_def, neg_sq]

theorem nub1_neg_speed {s : ℝ} (κ m c : ℝ) : nub1 (s := s) κ m (-c) = nub1 (s := s) κ m c := by
  rw [nub1_def, nub1_def, criticalFreq_neg, muVec_neg_speed, Nu_c_neg_speed]

theorem nub2_neg_speed {s : ℝ} (κ m c : ℝ) : nub2 (s := s) κ m (-c) = nub2 (s := s) κ m c := by
  rw [← pairShift_neg_pi_div_two_nub1, nub1_neg_speed, pairShift_neg_pi_div_two_nub1]

theorem XcInfty_neg_speed (κ m c : ℝ) : XcInfty κ m (-c) = XcInfty κ m c :=
  Submodule.ext fun ψ ↦ by
    rw [mem_XcInfty_iff, mem_XcInfty_iff, nub1_neg_speed, nub2_neg_speed]

theorem Phib_neg_speed (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    Phib V₁ V₂ m (-c) φ ω = Phib V₁ V₂ m c φ ω := by
  rw [Phib_eq_sub_DeltaMinus, Phib_eq_sub_DeltaMinus, neg_sq]

theorem c_eps_eq_abs_of_gt {κ m c : ℝ} (hc : speedOfSound κ (1 / m) < |c|) :
    c_eps κ m √(c ^ 2 - speedOfSound κ (1 / m) ^ 2) = |c| := by
  have hs_nn : 0 ≤ speedOfSound κ (1 / m) := by rw [speedOfSound_def]; positivity
  have hsq : speedOfSound κ (1 / m) ^ 2 < c ^ 2 := by
    nlinarith [sq_abs c, hc, hs_nn]
  rw [c_eps_def, Real.sq_sqrt (by linarith), add_sub_cancel, Real.sqrt_sq_eq_abs]

private theorem nub1_eval_sub_eq_eval {s : ℝ} (hs : 2 ≤ s) (κ m c : ℝ) (ψ : SobolevPair s)
    (x : ℝ) :
    evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
        (nub1 (s := 2) κ m c + pairInclusion hs ψ) x =
      evalSobolevPair (by linarith : (1 / 2 : ℝ) < s) (nub1 (s := s) κ m c + ψ) x := by
  rw [← pairInclusion_nub1 hs κ m c, ← map_add, evalSobolevPair_pairInclusion]

end LongWaveHelpers

/-! ### Section 6.2: Long-wave periodic traveling-wave family -/

section LongWaveFamily

/-- General long-wave periodic traveling-wave family on any interval `0 < ε < ε₀` with
`|a| ≤ a_star` (`arXiv:2412.17733v1`, §6.2 generalized to arbitrary `ε₀ > 0`). Given
`V₁, V₂ ∈ C^∞`, `V₁'(0) = V₂'(0) = 0`, `V₁''(0) = 1`, `V₂''(0) = κ > 0`, `m > 0`, linear
heterogeneity `1 / m > 1 ∨ κ > 1`, and `ε₀ > 0`, `thm_quant_dimer_fput` yields `a_star > 0`
and families `φ_ε^a`, `ω_ε^a` solving `Phib V₁ V₂ m (c_ε) (a φ_ε^a) (ω_ε^a) = 0` with uniform
`H^r` bounds, `Cal_per^k` bounds, and Lipschitz estimates. -/
theorem thm_long_wave_family {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m ε₀ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) (hε₀ : 0 < ε₀) :
    ∃ a_star > 0,
      ∃ (φ_fam : ∀ (r : ℝ), 0 ≤ r → ℝ → ℝ → SobolevPair r) (ω_fam : ℝ → ℝ → ℝ),
        (∀ ε, 0 < ε → ε < ε₀ →
          (∀ (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s) (a : ℝ),
            pairInclusion hrs (φ_fam s hs ε a) = φ_fam r hr ε a) ∧
          (∀ a, |a| ≤ a_star →
            0 < ω_fam ε a ∧
            Phib V₁ V₂ m (c_eps κ m ε) (a • φ_fam 2 (by norm_num) ε a) (ω_fam ε a) = 0 ∧
            φ_fam 2 (by norm_num) ε a - nub1 κ m (c_eps κ m ε) ∈ XcInfty κ m (c_eps κ m ε) ∧
            ContDiff ℝ (⊤ : ℕ∞)
              (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_fam 2 (by norm_num) ε a)) ∧
            IsPositionTravelingWave V₁ V₂ m (c_eps κ m ε)
              (fun X ↦ a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
                (φ_fam 2 (by norm_num) ε a) (ω_fam ε a * X)) ∧
            IsDimerLatticeSolution V₁ V₂ m
              (travelingWaveAnsatz (c_eps κ m ε)
                (fun X ↦ a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
                  (φ_fam 2 (by norm_num) ε a) (ω_fam ε a * X))))) ∧
        (∃ M_ω > 0, ∃ L_ω > 0, ∀ ε, 0 < ε → ε < ε₀ →
          (∀ a, |a| ≤ a_star → |ω_fam ε a| ≤ M_ω ∧
            |ω_fam ε a - criticalFreq κ m (c_eps κ m ε)| ≤ L_ω * |a|) ∧
          (∀ a a', |a| ≤ a_star → |a'| ≤ a_star →
            |ω_fam ε a - ω_fam ε a'| ≤ L_ω * |a - a'|)) ∧
        (∀ (r : ℝ) (hr : 0 ≤ r), ∃ C_r > 0, ∃ L_r > 0, ∀ ε, 0 < ε → ε < ε₀ →
          (∀ a, |a| ≤ a_star → ‖φ_fam r hr ε a‖ ≤ C_r) ∧
          (∀ a a', |a| ≤ a_star → |a'| ≤ a_star →
            ‖φ_fam r hr ε a - φ_fam r hr ε a'‖ ≤ L_r * |a - a'|)) := by
  let c_min : ℝ := speedOfSound κ (1 / m)
  let c_max : ℝ := √(speedOfSound κ (1 / m) ^ 2 + ε₀ ^ 2)
  have hc_min : 0 < c_min := speedOfSound_pos hκ (one_div_pos.2 hm)
  have hcs : ∀ ε, 0 < ε → ε < ε₀ → speedOfSound κ (1 / m) < |c_eps κ m ε| :=
    fun ε hε _ ↦ speedOfSound_lt_c_eps hκ hm hε
  have hc_lo : ∀ ε, 0 < ε → ε < ε₀ → c_min ≤ |c_eps κ m ε| :=
    fun ε hε hε' ↦ (hcs ε hε hε').le
  have hc_hi : ∀ ε, 0 < ε → ε < ε₀ → |c_eps κ m ε| ≤ c_max :=
    fun ε hε hε' ↦ c_eps_le (by rw [abs_of_pos hε]; exact hε'.le)
  obtain ⟨a_star, ha_star, _, _, ψ_r, ξ, hbounds, hsol⟩ :=
    thm_quant_dimer_fput hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hε₀ hc_min (c_eps κ m)
      hcs hc_lo hc_hi
  let φ_fam : ∀ (r : ℝ), 0 ≤ r → ℝ → ℝ → SobolevPair r :=
    fun r hr ε a ↦ nub1 (s := r) κ m (c_eps κ m ε) + ψ_r r hr ε a
  let ω_fam : ℝ → ℝ → ℝ :=
    fun ε a ↦ criticalFreq κ m (c_eps κ m ε) + ξ ε a
  refine ⟨a_star, ha_star, φ_fam, ω_fam, ?_, ?_, ?_⟩
  · intro ε hε hε'
    obtain ⟨_, _, h_incl, h_a, _⟩ := hsol ε hε hε'
    refine ⟨?_, ?_⟩
    · intro r s hr hs hrs a
      dsimp only [φ_fam]
      rw [map_add, pairInclusion_nub1, h_incl r s hr hs hrs a]
    · intro a ha
      obtain ⟨hPhib, hω_pos, hXc, _, _, _⟩ := h_a a ha
      have hc_ne : c_eps κ m ε ≠ 0 := (c_eps_pos hκ hm).ne'
      have hsm := phib_solution_smooth_travelingWave hV₁ hV₂ hm.ne' hc_ne hω_pos.ne'
        (a • φ_fam 2 (by norm_num) ε a) hPhib
      have hp_eq : (fun X : ℝ ↦
          a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
            (φ_fam 2 (by norm_num) ε a) (ω_fam ε a * X)) =
          fun X : ℝ ↦ evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
            (a • φ_fam 2 (by norm_num) ε a) (ω_fam ε a * X) := by
        funext X; rw [evalSobolevPair_smul]
      have hφ_cd : ContDiff ℝ (⊤ : ℕ∞)
          (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_fam 2 (by norm_num) ε a)) := by
        refine contDiff_infty_evalSobolevPair _ fun n ↦ ?_
        refine ⟨φ_fam ((n : ℝ) + 2) (by positivity) ε a, ?_⟩
        dsimp only [φ_fam]
        rw [map_add, pairInclusion_nub1,
          h_incl 2 ((n : ℝ) + 2) (by norm_num) (by positivity) (by linarith) a]
      refine ⟨hω_pos, hPhib, ?_, hφ_cd, ?_, ?_⟩
      · dsimp only [φ_fam]
        rwa [add_sub_cancel_left]
      · rw [hp_eq]; exact hsm.2.1
      · rw [hp_eq]; exact hsm.2.2
  · obtain ⟨C_2, hC2, L_2, hL2, h2⟩ := hbounds 2 (by norm_num)
    let M_crit : ℝ := √((1 + κ) * (1 + 1 / m)) / c_min
    have hM_crit : 0 < M_crit := div_pos
      (Real.sqrt_pos.2 (mul_pos (by linarith) (by positivity))) hc_min
    let M_ω : ℝ := M_crit + C_2 * a_star
    let L_ω : ℝ := max C_2 L_2
    refine ⟨M_ω, by positivity, L_ω, lt_of_lt_of_le hC2 (le_max_left _ _), fun ε hε hε' ↦ ?_⟩
    obtain ⟨h_sz, h_lip⟩ := h2 ε hε hε'
    have hcs_ε := hcs ε hε hε'
    have hω_le : criticalFreq κ m (c_eps κ m ε) ≤ M_crit := by
      refine (criticalFreq_le hκ hm hhet hcs_ε).trans ?_
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hc_min (hc_lo ε hε hε')
    have hω_pos_ε : 0 < criticalFreq κ m (c_eps κ m ε) := criticalFreq_pos hκ hm hhet hcs_ε
    refine ⟨fun a ha ↦ ⟨?_, ?_⟩, fun a a' ha ha' ↦ ?_⟩
    · have hξ_le : |ξ ε a| ≤ C_2 * |a| :=
        le_trans (le_add_of_nonneg_left (norm_nonneg _)) (h_sz a ha)
      have hξ_bd : |ξ ε a| ≤ C_2 * a_star :=
        hξ_le.trans (mul_le_mul_of_nonneg_left ha hC2.le)
      dsimp only [ω_fam]
      calc |criticalFreq κ m (c_eps κ m ε) + ξ ε a|
          ≤ |criticalFreq κ m (c_eps κ m ε)| + |ξ ε a| := abs_add_le _ _
        _ = criticalFreq κ m (c_eps κ m ε) + |ξ ε a| := by rw [abs_of_pos hω_pos_ε]
        _ ≤ M_crit + C_2 * a_star := add_le_add hω_le hξ_bd
    · dsimp only [ω_fam]
      rw [add_sub_cancel_left]
      exact (le_trans (le_add_of_nonneg_left (norm_nonneg _)) (h_sz a ha)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · dsimp only [ω_fam]
      rw [add_sub_add_left_eq_sub]
      exact (le_trans (le_add_of_nonneg_left (norm_nonneg _)) (h_lip a a' ha ha')).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  · intro r hr
    obtain ⟨C_r, hCr, L_r, hLr, h_r⟩ := hbounds r hr
    refine ⟨(2 : ℝ) ^ r + C_r * a_star, by positivity, L_r, hLr, fun ε hε hε' ↦ ?_⟩
    obtain ⟨h_sz, h_lip⟩ := h_r ε hε hε'
    have hcs_ε := hcs ε hε hε'
    refine ⟨fun a ha ↦ ?_, fun a a' ha ha' ↦ ?_⟩
    · dsimp only [φ_fam]
      have h1 : ‖nub1 (s := r) κ m (c_eps κ m ε)‖ ≤ (2 : ℝ) ^ r :=
        norm_nub1_le r hκ hm hhet hcs_ε
      have h2 : ‖ψ_r r hr ε a‖ ≤ C_r * a_star :=
        (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (h_sz a ha)).trans
          (mul_le_mul_of_nonneg_left ha hCr.le)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    · dsimp only [φ_fam]
      rw [add_sub_add_left_eq_sub]
      exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (h_lip a a' ha ha')

/-- **Section 6.2 Long-Wave Periodic Solutions (`sec: app of abstract quant`)**:
for `ε₀ = 1`, `0 < ε < 1`, and `|α| ≤ a_per`, defining
`p_ε^α(X) = α ε² φ_ε^α(ε Ω_ε^α X)` and `Ω_ε^α = ω_{c_ε}^{α ε²} / ε` gives smooth
`2π`-periodic profiles solving `IsPositionTravelingWave` and `IsDimerLatticeSolution` at wave
speed `c_ε = √(c_⋆² + ε²)`, together with:
1. uniform boundedness `sup_{0 < ε < 1, |α| ≤ a_per} |ε Ω_ε^α| < ∞`,
2. improved `O(ε)` frequency Lipschitz bound `|Ω_ε^α - Ω_ε^{α'}| ≤ L_Ω ε |α - α'|`, and
3. uniform `Cal_per^k` supremum and `O(|α - α'|)` Lipschitz bounds for every `k : ℕ`. -/
theorem thm_long_wave_solutions {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) :
    ∃ a_per > 0,
      ∃ (φ_lw : ℝ → ℝ → SobolevPair 2) (Ω_lw : ℝ → ℝ → ℝ),
        let p_lw : ℝ → ℝ → ℝ → ℝ × ℝ := fun ε α X ↦
          (α * ε ^ 2) • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
            (φ_lw ε α) (ε * Ω_lw ε α * X)
        (∀ ε, 0 < ε → ε < 1 → ∀ α, |α| ≤ a_per →
          0 < Ω_lw ε α ∧
          ContDiff ℝ (⊤ : ℕ∞) (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α)) ∧
          (∀ x : ℝ, evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α) (x + 2 * π) =
            evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α) x) ∧
          ContDiff ℝ (⊤ : ℕ∞) (p_lw ε α) ∧
          IsPositionTravelingWave V₁ V₂ m (c_eps κ m ε) (p_lw ε α) ∧
          IsDimerLatticeSolution V₁ V₂ m (travelingWaveAnsatz (c_eps κ m ε) (p_lw ε α)) ∧
          φ_lw ε α - nub1 κ m (c_eps κ m ε) ∈ XcInfty κ m (c_eps κ m ε) ∧
          inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
            (φ_lw ε α - nub1 κ m (c_eps κ m ε))) (nub1 κ m (c_eps κ m ε)) = 0) ∧
        (∃ M_ω > 0, ∀ ε, 0 < ε → ε < 1 → ∀ α, |α| ≤ a_per → |ε * Ω_lw ε α| ≤ M_ω) ∧
        (∃ L_Ω > 0, ∀ ε, 0 < ε → ε < 1 → ∀ α α', |α| ≤ a_per → |α'| ≤ a_per →
          |Ω_lw ε α - Ω_lw ε α'| ≤ L_Ω * ε * |α - α'|) ∧
        (∀ k : ℕ, ∃ M_k > 0, ∃ L_k > 0, ∀ ε, 0 < ε → ε < 1 →
          (∀ α, |α| ≤ a_per → ∀ x : ℝ,
            ‖evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α) x‖ +
              ‖iteratedDeriv k (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α)) x‖ ≤
                M_k) ∧
          (∀ α α', |α| ≤ a_per → |α'| ≤ a_per → ∀ x : ℝ,
            ‖evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α) x -
                evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α') x‖ +
              ‖iteratedDeriv k (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α)) x -
                iteratedDeriv k (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α'))
                  x‖ ≤ L_k * |α - α'|)) := by
  obtain ⟨a_per, ha_per, φ_fam, ω_fam, h_sol, h_freq, h_reg⟩ :=
    thm_long_wave_family hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet zero_lt_one
  let φ_lw : ℝ → ℝ → SobolevPair 2 := fun ε α ↦ φ_fam 2 (by norm_num) ε (α * ε ^ 2)
  let Ω_lw : ℝ → ℝ → ℝ := fun ε α ↦ ω_fam ε (α * ε ^ 2) / ε
  have ha_mul : ∀ {ε α : ℝ}, 0 < ε → ε < 1 → |α| ≤ a_per → |α * ε ^ 2| ≤ a_per := by
    intro ε α hε hε1 hα
    have hsq1 : ε ^ 2 ≤ 1 := by nlinarith
    rw [abs_mul, abs_pow, abs_of_pos hε]
    exact (mul_le_of_le_one_right (abs_nonneg α) hsq1).trans hα
  have heps_mul : ∀ ε α, ε ≠ 0 → ε * Ω_lw ε α = ω_fam ε (α * ε ^ 2) := fun ε α hε ↦ by
    dsimp only [Ω_lw]; exact mul_div_cancel₀ _ hε
  refine ⟨a_per, ha_per, φ_lw, Ω_lw, ?_, ?_, ?_, ?_⟩
  · intro ε hε hε1 α hα
    obtain ⟨h_incl, h_a⟩ := h_sol ε hε hε1
    obtain ⟨hω_pos, _, hXc, hφ_cd, hTW, hLat⟩ := h_a (α * ε ^ 2) (ha_mul hε hε1 hα)
    have hmul := heps_mul ε α hε.ne'
    have hp_eq : (fun X ↦ (α * ε ^ 2) • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
        (φ_lw ε α) (ε * Ω_lw ε α * X)) =
        fun X ↦ (α * ε ^ 2) • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
          (φ_fam 2 (by norm_num) ε (α * ε ^ 2)) (ω_fam ε (α * ε ^ 2) * X) := by
      funext X; dsimp only [φ_lw]; rw [hmul]
    refine ⟨div_pos hω_pos hε, hφ_cd, fun x ↦ evalSobolevPair_periodic _ _ x, ?_, ?_, ?_, hXc, ?_⟩
    · exact ((hφ_cd.comp (contDiff_const.mul contDiff_id)).const_smul (α * ε ^ 2))
    · dsimp only; rw [hp_eq]; exact hTW
    · dsimp only; rw [hp_eq]; exact hLat
    · exact ((mem_XcInfty_iff κ m (c_eps κ m ε) _).1 hXc).2.1
  · obtain ⟨M_ω, hMω, _, _, hf_bd⟩ := h_freq
    refine ⟨M_ω, hMω, fun ε hε hε1 α hα ↦ ?_⟩
    rw [heps_mul ε α hε.ne']
    exact ((hf_bd ε hε hε1).1 (α * ε ^ 2) (ha_mul hε hε1 hα)).1
  · obtain ⟨_, _, L_ω, hLω, hf_bd⟩ := h_freq
    refine ⟨L_ω, hLω, fun ε hε hε1 α α' hα hα' ↦ ?_⟩
    dsimp only [Ω_lw]
    rw [← sub_div, abs_div, abs_of_pos hε]
    have hlip := (hf_bd ε hε hε1).2 (α * ε ^ 2) (α' * ε ^ 2)
      (ha_mul hε hε1 hα) (ha_mul hε hε1 hα')
    have hdiff : |α * ε ^ 2 - α' * ε ^ 2| = |α - α'| * ε ^ 2 := by
      rw [← sub_mul, abs_mul, abs_pow, abs_of_pos hε]
    rw [hdiff] at hlip
    calc |ω_fam ε (α * ε ^ 2) - ω_fam ε (α' * ε ^ 2)| / ε
        ≤ (L_ω * (|α - α'| * ε ^ 2)) / ε := div_le_div_of_nonneg_right hlip hε.le
      _ = L_ω * ε * |α - α'| := by field_simp [hε.ne']
  · intro k
    let s_k : ℝ := (k : ℝ) + 2
    have hs_k_ge : (2 : ℝ) ≤ s_k := by dsimp [s_k]; linarith
    have hs_k_nn : (0 : ℝ) ≤ s_k := by linarith
    obtain ⟨C_0, hC0, h_ev0⟩ :=
      norm_evalSobolevPair_deriv_le 0 (s := s_k) (by dsimp [s_k]; rw [Nat.cast_zero]; linarith)
    obtain ⟨C_k, hCk, h_evk⟩ :=
      norm_evalSobolevPair_deriv_le k (by dsimp [s_k]; linarith : 1 / 2 + (k : ℝ) < s_k)
    obtain ⟨B_k, hBk, L_k, hLk, h_rk⟩ := h_reg s_k hs_k_nn
    refine ⟨(C_0 + C_k) * B_k, by positivity, (C_0 + C_k) * L_k, by positivity, fun ε hε hε1 ↦ ?_⟩
    obtain ⟨h_incl, h_a⟩ := h_sol ε hε hε1
    obtain ⟨h_sz, h_lip⟩ := h_rk ε hε hε1
    have h_ev_eq : ∀ α : ℝ,
        evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α) =
          evalSobolevPair (by linarith : (1 / 2 : ℝ) < s_k)
            (φ_fam s_k hs_k_nn ε (α * ε ^ 2)) := fun α ↦ by
      funext x
      dsimp only [φ_lw]
      rw [← h_incl 2 s_k (by norm_num) hs_k_nn hs_k_ge (α * ε ^ 2), evalSobolevPair_pairInclusion]
    refine ⟨fun α hα x ↦ ?_, fun α α' hα hα' x ↦ ?_⟩
    · rw [h_ev_eq α]
      have h0 := h_ev0 (φ_fam s_k hs_k_nn ε (α * ε ^ 2)) x
      have hk := h_evk (φ_fam s_k hs_k_nn ε (α * ε ^ 2)) x
      rw [iteratedDeriv_zero] at h0
      have hnorm := h_sz (α * ε ^ 2) (ha_mul hε hε1 hα)
      calc ‖evalSobolevPair _ (φ_fam s_k hs_k_nn ε (α * ε ^ 2)) x‖ +
            ‖iteratedDeriv k (evalSobolevPair _ (φ_fam s_k hs_k_nn ε (α * ε ^ 2))) x‖
          ≤ C_0 * ‖φ_fam s_k hs_k_nn ε (α * ε ^ 2)‖ +
              C_k * ‖φ_fam s_k hs_k_nn ε (α * ε ^ 2)‖ := add_le_add h0 hk
        _ = (C_0 + C_k) * ‖φ_fam s_k hs_k_nn ε (α * ε ^ 2)‖ := by ring
        _ ≤ (C_0 + C_k) * B_k := mul_le_mul_of_nonneg_left hnorm (by positivity)
    · have hφ_cd1 : ContDiff ℝ (⊤ : ℕ∞)
          (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α)) :=
        (h_a (α * ε ^ 2) (ha_mul hε hε1 hα)).2.2.2.1
      have hφ_cd2 : ContDiff ℝ (⊤ : ℕ∞)
          (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α')) :=
        (h_a (α' * ε ^ 2) (ha_mul hε hε1 hα')).2.2.2.1
      have hsub_fn : evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α) -
            evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α') =
          evalSobolevPair (by linarith : (1 / 2 : ℝ) < s_k)
            (φ_fam s_k hs_k_nn ε (α * ε ^ 2) - φ_fam s_k hs_k_nn ε (α' * ε ^ 2)) := by
        funext y
        simp only [Pi.sub_apply]
        rw [h_ev_eq α, h_ev_eq α', evalSobolevPair_sub]
      have h0 : ‖evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α) x -
            evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α') x‖ ≤
          C_0 * ‖φ_fam s_k hs_k_nn ε (α * ε ^ 2) - φ_fam s_k hs_k_nn ε (α' * ε ^ 2)‖ := by
        have h' := h_ev0 (φ_fam s_k hs_k_nn ε (α * ε ^ 2) - φ_fam s_k hs_k_nn ε (α' * ε ^ 2)) x
        rw [iteratedDeriv_zero] at h'
        have heq := congrFun hsub_fn x
        simp only [Pi.sub_apply] at heq
        rwa [heq]
      have hk : ‖iteratedDeriv k (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α)) x -
            iteratedDeriv k (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (φ_lw ε α')) x‖ ≤
          C_k * ‖φ_fam s_k hs_k_nn ε (α * ε ^ 2) - φ_fam s_k hs_k_nn ε (α' * ε ^ 2)‖ := by
        have h' := h_evk (φ_fam s_k hs_k_nn ε (α * ε ^ 2) - φ_fam s_k hs_k_nn ε (α' * ε ^ 2)) x
        rw [← hsub_fn, iteratedDeriv_sub
          (hφ_cd1.contDiffAt.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
          (hφ_cd2.contDiffAt.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))] at h'
        exact h'
      have hlip_s := h_lip (α * ε ^ 2) (α' * ε ^ 2) (ha_mul hε hε1 hα) (ha_mul hε hε1 hα')
      have ha_diff : |α * ε ^ 2 - α' * ε ^ 2| ≤ |α - α'| := by
        rw [← sub_mul, abs_mul, abs_pow, abs_of_pos hε]
        exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith)
      calc ‖evalSobolevPair _ (φ_lw ε α) x - evalSobolevPair _ (φ_lw ε α') x‖ +
            ‖iteratedDeriv k (evalSobolevPair _ (φ_lw ε α)) x -
              iteratedDeriv k (evalSobolevPair _ (φ_lw ε α')) x‖
          ≤ (C_0 + C_k) *
              ‖φ_fam s_k hs_k_nn ε (α * ε ^ 2) - φ_fam s_k hs_k_nn ε (α' * ε ^ 2)‖ := by
              linarith
        _ ≤ (C_0 + C_k) * (L_k * |α * ε ^ 2 - α' * ε ^ 2|) :=
              mul_le_mul_of_nonneg_left hlip_s (by positivity)
        _ ≤ (C_0 + C_k) * (L_k * |α - α'|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_diff hLk.le) (by positivity)
        _ = (C_0 + C_k) * L_k * |α - α'| := by ring

end LongWaveFamily

/-! ### Proof 4 of Theorem 1 (`thm: main`) via `thm_quant_dimer_fput` -/

section ProofFour

/-- **Proof 4 of Theorem 1 (`thm: main`, Quantitative Bifurcation Specialization)**:
for any fixed supersonic wave speed `|c| > c_⋆`, specializing `thm_quant_dimer_fput` to
`c_ε` at `ε = √(c² - c_⋆²)` (so `c_ε = |c|`, using `c²`-invariance when `c < 0`) yields a
smooth periodic traveling-wave branch `p_c^a(X) = a ν₁^c(ω_c^a X) + a² ψ_c^a(ω_c^a X)` solving
the advance-delay ODE and Newton's equations of motion with uniform `H^r` bounds for all `r ≥ 0`
and uniform `|ξ_c^a|` bound. -/
theorem thm_main_via_quantitative {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    ∃ a_c > 0, ∃ (ψ : ℝ → SobolevPair 2) (ξ : ℝ → ℝ),
      let ω : ℝ → ℝ := fun a ↦ criticalFreq κ m c + a * ξ a
      let p : ℝ → ℝ → ℝ × ℝ := fun a X ↦
        a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (nub1 κ m c) (ω a * X) +
          a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a) (ω a * X)
      (∀ a : ℝ, |a| ≤ a_c →
        0 < ω a ∧
        ContDiff ℝ (⊤ : ℕ∞) (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (p a) ∧
        IsPositionTravelingWave V₁ V₂ m c (p a) ∧
        IsDimerLatticeSolution V₁ V₂ m (travelingWaveAnsatz c (p a)) ∧
        inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ψ a)) (nub1 κ m c) = 0 ∧
        ψ a ∈ XcInfty κ m c) ∧
      (∃ C₀ > 0, ∀ a : ℝ, |a| ≤ a_c → |ξ a| ≤ C₀) ∧
      (∀ r : ℝ, ∀ hr : 0 ≤ r, ∃ C_r > 0, ∀ a : ℝ, |a| ≤ a_c →
        ∃ ψ_r : SobolevPair r,
          pairInclusion hr ψ_r = pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ψ a) ∧
          (∀ hr2 : 2 ≤ r, pairInclusion hr2 ψ_r = ψ a) ∧
          ‖ψ_r‖ ≤ C_r) := by
  have hs_nn : 0 ≤ speedOfSound κ (1 / m) := by rw [speedOfSound_def]; positivity
  have hdiff_pos : 0 < c ^ 2 - speedOfSound κ (1 / m) ^ 2 := by
    nlinarith [sq_abs c, hc, hs_nn]
  let ε : ℝ := √(c ^ 2 - speedOfSound κ (1 / m) ^ 2)
  have hε_pos : 0 < ε := Real.sqrt_pos.2 hdiff_pos
  let ε₀ : ℝ := 2 * ε
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε_lt : ε < ε₀ := by dsimp [ε₀]; linarith
  have hc_eps_eq : c_eps κ m ε = |c| := c_eps_eq_abs_of_gt hc
  have hcs : ∀ e, 0 < e → e < ε₀ → speedOfSound κ (1 / m) < |c_eps κ m e| :=
    fun e he _ ↦ speedOfSound_lt_c_eps hκ hm he
  let c_min : ℝ := speedOfSound κ (1 / m)
  let c_max : ℝ := √(speedOfSound κ (1 / m) ^ 2 + ε₀ ^ 2)
  have hc_min : 0 < c_min := speedOfSound_pos hκ (one_div_pos.2 hm)
  obtain ⟨a_c, ha_c, _, _, ψ_q, ξ_q, hbounds, hsol⟩ :=
    thm_quant_dimer_fput hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hε₀_pos hc_min (c_eps κ m)
      hcs (fun e he he' ↦ (hcs e he he').le)
      (fun e he he' ↦ c_eps_le (by rw [abs_of_pos he]; exact he'.le))
  obtain ⟨hψ0, hξ0, h_incl, h_a, _⟩ := hsol ε hε_pos hε_lt
  have hcrit_eq : criticalFreq κ m (c_eps κ m ε) = criticalFreq κ m c := by
    rw [hc_eps_eq]
    rcases le_total 0 c with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, criticalFreq_neg]
  have hnub1_eq : ∀ {s : ℝ}, nub1 (s := s) κ m (c_eps κ m ε) = nub1 (s := s) κ m c := by
    intro s
    rw [hc_eps_eq]
    rcases le_total 0 c with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, nub1_neg_speed]
  have hXc_eq : XcInfty κ m (c_eps κ m ε) = XcInfty κ m c := by
    rw [hc_eps_eq]
    rcases le_total 0 c with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, XcInfty_neg_speed]
  have hPhib_eq : ∀ (φ : SobolevPair 2) (ω : ℝ),
      Phib V₁ V₂ m (c_eps κ m ε) φ ω = Phib V₁ V₂ m c φ ω := by
    intro φ ω
    rw [hc_eps_eq]
    rcases le_total 0 c with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, Phib_neg_speed]
  let ψ : ℝ → SobolevPair 2 := fun a ↦ if a = 0 then 0 else a⁻¹ • ψ_q 2 (by norm_num) ε a
  let ξ : ℝ → ℝ := fun a ↦ if a = 0 then 0 else a⁻¹ * ξ_q ε a
  have ha_mul : ∀ a : ℝ, a • (nub1 κ m c + a • ψ a) =
      a • (nub1 κ m (c_eps κ m ε) + ψ_q 2 (by norm_num) ε a) := fun a ↦ by
    rw [hnub1_eq]
    by_cases haz : a = 0
    · simp [haz]
    · simp only [ψ, haz, ↓reduceIte, smul_smul]
      rw [mul_inv_cancel₀ haz, one_smul]
  have hω_eq : ∀ a : ℝ, criticalFreq κ m c + a * ξ a =
      criticalFreq κ m (c_eps κ m ε) + ξ_q ε a := fun a ↦ by
    rw [hcrit_eq]
    by_cases haz : a = 0
    · simp [haz, hξ0]
    · simp only [ξ, haz, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ haz, one_mul]
  have hc_ne : c ≠ 0 := abs_pos.1 (hs_nn.trans_lt hc)
  refine ⟨a_c, ha_c, ψ, ξ, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨hPhib, hω_pos, hXc, _, _, _⟩ := h_a a ha
    rw [hPhib_eq, ← ha_mul a, ← hω_eq a] at hPhib
    rw [← hω_eq a] at hω_pos
    rw [hXc_eq] at hXc
    have hsm := phib_solution_smooth_travelingWave hV₁ hV₂ hm.ne' hc_ne hω_pos.ne'
      (a • (nub1 κ m c + a • ψ a)) hPhib
    have hp_eq : (fun X : ℝ ↦
        a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (nub1 κ m c)
          ((criticalFreq κ m c + a * ξ a) * X) +
        a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a)
          ((criticalFreq κ m c + a * ξ a) * X)) =
        fun X : ℝ ↦ evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
          (a • (nub1 κ m c + a • ψ a)) ((criticalFreq κ m c + a * ξ a) * X) := by
      funext X
      simp only [evalSobolevPair_smul, evalSobolevPair_add, smul_add, smul_smul, pow_two]
    have hψ_Xc : ψ a ∈ XcInfty κ m c := by
      by_cases haz : a = 0
      · simp [ψ, haz]
      · simp only [ψ, haz, ↓reduceIte]
        exact (XcInfty κ m c).smul_mem _ hXc
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞)
        (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a)) := by
      refine contDiff_infty_evalSobolevPair (ψ a) fun n ↦ ?_
      by_cases haz : a = 0
      · refine ⟨0, by simp [ψ, haz]⟩
      · refine ⟨a⁻¹ • ψ_q ((n : ℝ) + 2) (by positivity) ε a, ?_⟩
        simp only [ψ, haz, ↓reduceIte, map_smul]
        rw [h_incl 2 ((n : ℝ) + 2) (by norm_num) (by positivity) (by linarith) a]
    refine ⟨hω_pos, hψ_cd, ?_, ?_, ?_, ?_, hψ_Xc⟩
    · dsimp only; rw [hp_eq]; exact hsm.1.comp (contDiff_const.mul contDiff_id)
    · dsimp only; rw [hp_eq]; exact hsm.2.1
    · dsimp only; rw [hp_eq]; exact hsm.2.2
    · exact ((mem_XcInfty_iff κ m c _).1 hψ_Xc).2.1
  · obtain ⟨C_2, hC2, _, _, h2⟩ := hbounds 2 (by norm_num)
    refine ⟨C_2, hC2, fun a ha ↦ ?_⟩
    by_cases haz : a = 0
    · simp [ξ, haz, hC2.le]
    · have hsz := le_trans (le_add_of_nonneg_left (norm_nonneg _)) ((h2 ε hε_pos hε_lt).1 a ha)
      simp only [ξ, haz, ↓reduceIte, abs_mul, abs_inv]
      calc |a|⁻¹ * |ξ_q ε a| ≤ |a|⁻¹ * (C_2 * |a|) := mul_le_mul_of_nonneg_left hsz (by positivity)
        _ = C_2 := by rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.2 haz), mul_one]
  · intro r hr
    obtain ⟨C_r, hCr, _, _, hr_bd⟩ := hbounds r hr
    refine ⟨C_r, hCr, fun a ha ↦ ?_⟩
    by_cases haz : a = 0
    · refine ⟨0, by simp [ψ, haz], fun _ ↦ by simp [ψ, haz], by simp [hCr.le]⟩
    · refine ⟨a⁻¹ • ψ_q r hr ε a, ?_, fun hr2 ↦ ?_, ?_⟩
      · simp only [ψ, haz, ↓reduceIte, map_smul]
        rcases le_total r 2 with hr2 | hr2
        · rw [← h_incl r 2 hr (by norm_num) hr2 a, pairInclusion_pairInclusion]
        · rw [← h_incl 2 r (by norm_num) hr hr2 a, pairInclusion_pairInclusion]
      · simp only [ψ, haz, ↓reduceIte, map_smul]
        rw [h_incl 2 r (by norm_num) hr hr2 a]
      · have hsz := le_trans (le_add_of_nonneg_right (abs_nonneg _)) ((hr_bd ε hε_pos hε_lt).1 a ha)
        rw [norm_smul, Real.norm_eq_abs, abs_inv]
        calc |a|⁻¹ * ‖ψ_q r hr ε a‖ ≤ |a|⁻¹ * (C_r * |a|) :=
              mul_le_mul_of_nonneg_left hsz (by positivity)
          _ = C_r := by rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.2 haz), mul_one]

end ProofFour

/-! ### Joint intended-domain non-vacuity instantiations -/

section ConcreteInstantiations

/-- Concrete smooth FPUT spring potential `V₁(r) = r² / 2 + r³ / 3`
(`V₁'(0) = 0`, `V₁''(0) = 1`). -/
def fputPotentialOne (r : ℝ) : ℝ := r ^ 2 / 2 + r ^ 3 / 3

/-- Concrete heterogeneous FPUT spring potential `V₂(r) = r² + r³ / 3 + r⁴ / 4`
(`V₂'(0) = 0`, `V₂''(0) = 2`). -/
def fputPotentialTwo (r : ℝ) : ℝ := r ^ 2 + r ^ 3 / 3 + r ^ 4 / 4

/-- Concrete symmetric spring-dimer second potential `V₂(r) = r² + r⁴ / 4`
(`V₂'(0) = 0`, `V₂''(0) = 2`). -/
def fputSpringDimerPotentialTwo (r : ℝ) : ℝ := r ^ 2 + r ^ 4 / 4

private theorem fputPotentialOne_smooth : ContDiff ℝ (⊤ : ℕ∞) fputPotentialOne :=
  ((contDiff_id.pow 2).div_const 2).add ((contDiff_id.pow 3).div_const 3)

private theorem fputPotentialOne_deriv0 : deriv fputPotentialOne 0 = 0 := by
  have hd : ∀ r : ℝ, HasDerivAt fputPotentialOne (r + r ^ 2) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 * r ^ 1) / 2) r :=
      (hasDerivAt_pow 2 r).div_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) ((3 * r ^ 2) / 3) r :=
      (hasDerivAt_pow 3 r).div_const 3
    exact (h1.add h2).congr_deriv (by ring)
  rw [(hd 0).deriv]; ring

private theorem fputPotentialOne_deriv2 : deriv (deriv fputPotentialOne) 0 = 1 := by
  have hd : deriv fputPotentialOne = fun r : ℝ ↦ r + r ^ 2 := funext fun r ↦
    (((hasDerivAt_pow 2 r).div_const 2).add ((hasDerivAt_pow 3 r).div_const 3)
      |>.congr_deriv (by ring)).deriv
  rw [hd]
  have hd2 : HasDerivAt (fun r : ℝ ↦ r + r ^ 2) (1 + 2 * 0 ^ 1) 0 :=
    (hasDerivAt_id 0).add (hasDerivAt_pow 2 0)
  rw [hd2.deriv]; ring

private theorem fputPotentialTwo_smooth : ContDiff ℝ (⊤ : ℕ∞) fputPotentialTwo :=
  (((contDiff_id.pow 2).add ((contDiff_id.pow 3).div_const 3))).add
    ((contDiff_id.pow 4).div_const 4)

private theorem fputPotentialTwo_deriv0 : deriv fputPotentialTwo 0 = 0 := by
  have hd : HasDerivAt fputPotentialTwo (2 * 0 ^ 1 + (3 * 0 ^ 2) / 3 + (4 * 0 ^ 3) / 4) 0 :=
    ((hasDerivAt_pow 2 0).add ((hasDerivAt_pow 3 0).div_const 3)).add
      ((hasDerivAt_pow 4 0).div_const 4)
  rw [hd.deriv]; ring

private theorem fputPotentialTwo_deriv2 : deriv (deriv fputPotentialTwo) 0 = 2 := by
  have hd : deriv fputPotentialTwo = fun r : ℝ ↦ 2 * r + r ^ 2 + r ^ 3 := funext fun r ↦
    (((hasDerivAt_pow 2 r).add ((hasDerivAt_pow 3 r).div_const 3)).add
      ((hasDerivAt_pow 4 r).div_const 4) |>.congr_deriv (by ring)).deriv
  rw [hd]
  have hd2 : HasDerivAt (fun r : ℝ ↦ 2 * r + r ^ 2 + r ^ 3)
      (2 * 1 + 2 * 0 ^ 1 + 3 * 0 ^ 2) 0 :=
    (((hasDerivAt_id 0).const_mul 2).add (hasDerivAt_pow 2 0)).add (hasDerivAt_pow 3 0)
  rw [hd2.deriv]; ring

private theorem fputSpringDimerPotentialTwo_smooth :
    ContDiff ℝ (⊤ : ℕ∞) fputSpringDimerPotentialTwo :=
  (contDiff_id.pow 2).add ((contDiff_id.pow 4).div_const 4)

private theorem fputSpringDimerPotentialTwo_deriv0 :
    deriv fputSpringDimerPotentialTwo 0 = 0 := by
  have hd : HasDerivAt fputSpringDimerPotentialTwo (2 * 0 ^ 1 + (4 * 0 ^ 3) / 4) 0 :=
    (hasDerivAt_pow 2 0).add ((hasDerivAt_pow 4 0).div_const 4)
  rw [hd.deriv]; ring

private theorem fputSpringDimerPotentialTwo_deriv2 :
    deriv (deriv fputSpringDimerPotentialTwo) 0 = 2 := by
  have hd : deriv fputSpringDimerPotentialTwo = fun r : ℝ ↦ 2 * r + r ^ 3 := funext fun r ↦
    ((hasDerivAt_pow 2 r).add ((hasDerivAt_pow 4 r).div_const 4) |>.congr_deriv (by ring)).deriv
  rw [hd]
  have hd2 : HasDerivAt (fun r : ℝ ↦ 2 * r + r ^ 3) (2 * 1 + 3 * 0 ^ 2) 0 :=
    ((hasDerivAt_id 0).const_mul 2).add (hasDerivAt_pow 3 0)
  rw [hd2.deriv]; ring

/-- Joint non-vacuity instantiation of `thm_main_via_lyapunovSchmidt`,
`thm_main_via_lyapunovCenter`, `thm_main_via_quantitative`, and `thm_long_wave_solutions`
on the concrete heterogeneous FPUT dimer `V₁(r) = r²/2 + r³/3`, `V₂(r) = r² + r³/3 + r⁴/4`,
`κ = 2`, `m = 1/2`, `c = 2 > c_⋆ = 4/3`. -/
theorem generalDimer_instantiates_all :
    (∃ a_c > 0, ∃ (ψ : ℝ → SobolevPair 2) (ξ : ℝ → ℝ),
      ∀ a : ℝ, |a| ≤ a_c →
        IsDimerLatticeSolution fputPotentialOne fputPotentialTwo (1 / 2)
          (travelingWaveAnsatz 2 fun X ↦
            a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
                (nub1 2 (1 / 2) 2) ((criticalFreq 2 (1 / 2) 2 + a * ξ a) * X) +
              a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
                (ψ a) ((criticalFreq 2 (1 / 2) 2 + a * ξ a) * X))) ∧
    (∃ a_c > 0, ∃ (ω ξ : ℝ → ℝ) (ψ : ℝ → SobolevPair 2),
      ∀ a : ℝ, |a| ≤ a_c →
        IsDimerLatticeSolution fputPotentialOne fputPotentialTwo (1 / 2)
          (travelingWaveAnsatz 2 fun X ↦
            a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (nub1 2 (1 / 2) 2) (ω a * X) +
              a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a) (ω a * X))) ∧
    (∃ a_c > 0, ∃ (ψ : ℝ → SobolevPair 2) (ξ : ℝ → ℝ),
      ∀ a : ℝ, |a| ≤ a_c →
        IsDimerLatticeSolution fputPotentialOne fputPotentialTwo (1 / 2)
          (travelingWaveAnsatz 2 fun X ↦
            a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
                (nub1 2 (1 / 2) 2) ((criticalFreq 2 (1 / 2) 2 + a * ξ a) * X) +
              a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
                (ψ a) ((criticalFreq 2 (1 / 2) 2 + a * ξ a) * X))) ∧
    (∃ a_per > 0, ∃ (φ_lw : ℝ → ℝ → SobolevPair 2) (Ω_lw : ℝ → ℝ → ℝ),
      ∀ ε, 0 < ε → ε < 1 → ∀ α, |α| ≤ a_per →
        IsDimerLatticeSolution fputPotentialOne fputPotentialTwo (1 / 2)
          (travelingWaveAnsatz (c_eps 2 (1 / 2) ε) fun X ↦
            (α * ε ^ 2) • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
              (φ_lw ε α) (ε * Ω_lw ε α * X))) := by
  have hhet : 1 < 1 / (1 / 2 : ℝ) ∨ 1 < (2 : ℝ) := Or.inl (by norm_num)
  have hc : speedOfSound 2 (1 / (1 / 2 : ℝ)) < |(2 : ℝ)| := by
    rw [speedOfSound_def]
    norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  obtain ⟨a₁, ha₁, ψ₁, ξ₁, h₁, _, _⟩ := thm_main_via_lyapunovSchmidt (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) hhet hc fputPotentialOne_smooth fputPotentialTwo_smooth
    fputPotentialOne_deriv0 fputPotentialTwo_deriv0 fputPotentialOne_deriv2 fputPotentialTwo_deriv2
  obtain ⟨a₂, ha₂, ω₂, ξ₂, ψ₂, h₂, _, _⟩ := thm_main_via_lyapunovCenter fputPotentialOne_smooth
    fputPotentialTwo_smooth fputPotentialOne_deriv0 fputPotentialTwo_deriv0
    fputPotentialOne_deriv2 fputPotentialTwo_deriv2 (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) hhet hc
  obtain ⟨a₃, ha₃, ψ₃, ξ₃, h₃, _, _⟩ := thm_main_via_quantitative fputPotentialOne_smooth
    fputPotentialTwo_smooth fputPotentialOne_deriv0 fputPotentialTwo_deriv0
    fputPotentialOne_deriv2 fputPotentialTwo_deriv2 (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) hhet hc
  obtain ⟨a₄, ha₄, φ₄, Ω₄, h₄, _, _, _⟩ := thm_long_wave_solutions fputPotentialOne_smooth
    fputPotentialTwo_smooth fputPotentialOne_deriv0 fputPotentialTwo_deriv0
    fputPotentialOne_deriv2 fputPotentialTwo_deriv2 (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) hhet
  refine ⟨⟨a₁, ha₁, ψ₁, ξ₁, fun a ha ↦ (h₁ a ha).2.2.2.2.1⟩,
    ⟨a₂, ha₂, ω₂, ξ₂, ψ₂, fun a ha ↦ (h₂ a ha).2.2.2.1⟩,
    ⟨a₃, ha₃, ψ₃, ξ₃, fun a ha ↦ (h₃ a ha).2.2.2.2.1⟩,
    ⟨a₄, ha₄, φ₄, Ω₄, fun ε hε hε1 α hα ↦ (h₄ ε hε hε1 α hα).2.2.2.2.2.1⟩⟩

/-- Concrete mass-dimer instantiation (`κ = 1`, `m = 1/2`, `V₁ = V₂ = r²/2 + r³/3`,
`c = 2 > √(4/3)`) of `thm_main_via_symmetry` via `massDimerSym`. -/
theorem massDimer_instantiates_symmetry :
    ∃ a_c > 0, ∃ (ψ : ℝ → SobolevPair 2) (ξ : ℝ → ℝ),
      ∀ a : ℝ, |a| ≤ a_c →
        (massDimerSym fputPotentialOne (1 / 2)).op2 (ψ a) = ψ a ∧
        IsDimerLatticeSolution fputPotentialOne fputPotentialOne (1 / 2)
          (travelingWaveAnsatz 2 fun X ↦
            a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
                (nubPlus (massDimerSym fputPotentialOne (1 / 2)) 1 2)
                ((criticalFreq 1 (1 / 2) 2 + a * ξ a) * X) +
              a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
                (ψ a) ((criticalFreq 1 (1 / 2) 2 + a * ξ a) * X)) := by
  have hhet : 1 < 1 / (1 / 2 : ℝ) ∨ 1 < (1 : ℝ) := Or.inl (by norm_num)
  have hc : speedOfSound 1 (1 / (1 / 2 : ℝ)) < |(2 : ℝ)| := by
    rw [speedOfSound_def]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs3 : (1 : ℝ) < √3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact div_lt_self (by norm_num) hs3
  obtain ⟨a_c, ha_c, ψ, ξ, h_all, _, _⟩ := thm_main_via_symmetry fputPotentialOne_smooth
    fputPotentialOne_smooth fputPotentialOne_deriv0 fputPotentialOne_deriv0
    fputPotentialOne_deriv2 fputPotentialOne_deriv2 (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) hhet hc (massDimerSym fputPotentialOne (1 / 2))
  exact ⟨a_c, ha_c, ψ, ξ, fun a ha ↦ ⟨(h_all a ha).2.1, (h_all a ha).2.2.2.2.2.2.1⟩⟩

/-- Concrete spring-dimer instantiation (`κ = 2`, `m = 1`, `V₁ = r²/2 + r³/3`, `V₂ = r² + r⁴/4`,
`c = 2 > √(4/3)`) of `thm_main_via_symmetry` via `springDimerSym`. -/
theorem springDimer_instantiates_symmetry :
    ∃ a_c > 0, ∃ (ψ : ℝ → SobolevPair 2) (ξ : ℝ → ℝ),
      ∀ a : ℝ, |a| ≤ a_c →
        (springDimerSym fputPotentialOne fputSpringDimerPotentialTwo).op2 (ψ a) = ψ a ∧
        IsDimerLatticeSolution fputPotentialOne fputSpringDimerPotentialTwo 1
          (travelingWaveAnsatz 2 fun X ↦
            a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
                (nubPlus (springDimerSym fputPotentialOne fputSpringDimerPotentialTwo) 2 2)
                ((criticalFreq 2 1 2 + a * ξ a) * X) +
              a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
                (ψ a) ((criticalFreq 2 1 2 + a * ξ a) * X)) := by
  have hhet : 1 < 1 / (1 : ℝ) ∨ 1 < (2 : ℝ) := Or.inr (by norm_num)
  have hc : speedOfSound 2 (1 / 1) < |(2 : ℝ)| := by
    rw [speedOfSound_def]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs3 : (1 : ℝ) < √3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact div_lt_self (by norm_num) hs3
  obtain ⟨a_c, ha_c, ψ, ξ, h_all, _, _⟩ := thm_main_via_symmetry fputPotentialOne_smooth
    fputSpringDimerPotentialTwo_smooth fputPotentialOne_deriv0 fputSpringDimerPotentialTwo_deriv0
    fputPotentialOne_deriv2 fputSpringDimerPotentialTwo_deriv2 (by norm_num : (0 : ℝ) < 2)
    one_pos hhet hc (springDimerSym fputPotentialOne fputSpringDimerPotentialTwo)
  exact ⟨a_c, ha_c, ψ, ξ, fun a ha ↦ ⟨(h_all a ha).2.1, (h_all a ha).2.2.2.2.2.2.1⟩⟩

end ConcreteInstantiations

end Papers.arxiv_2412_17733
