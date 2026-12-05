module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Salzmann, "Quantitative Quantum Zeno
   and Strong Damping Limits in Strong Topology", arXiv:2409.06469 (v1),
   https://arxiv.org/abs/2409.06469v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06469.TraceClassDecomp

import Mathlib.Analysis.InnerProductSpace.l2Space
import Papers.arxiv_2409_06469.BinomialProduct
import Papers.arxiv_2409_06469.DuhamelSemigroup
import Papers.arxiv_2409_06469.QuantumZeno
import Papers.arxiv_2409_06469.StrongDamping

/-!
# Quantum Zeno and Strong Damping Limits for the Bosonic Attenuator

This module formalizes Proposition 5.6 (`prop:AttZenoDamp`) and Example 1.1 (`ex:Atten`) of Robert
Salzmann, *Quantitative Quantum Zeno and Strong Damping Limits in Strong Topology*
(`arXiv:2409.06469v1`), along with the standard-Lean-axioms disproof of the misprinted
parenthesization `‖(Φ_η(ρ))^n - P(ρ)‖₁` (`General_Bino_Formel_and_Application.tex:696`,
`Zeno_Intro_Mainresults.tex:124`).

## Main declarations

- `Papers.arxiv_2409_06469.powerSpeed_smul`, `Papers.arxiv_2409_06469.powerSpeed_add_le`,
  `Papers.arxiv_2409_06469.powerSpeed_sub_le`, `Papers.arxiv_2409_06469.mixingSpeed_smul`,
  `Papers.arxiv_2409_06469.mixingSpeed_add_le`, `Papers.arxiv_2409_06469.mixingSpeed_sub_le`:
  sublinearity of the convergence speeds `powerSpeed` and `mixingSpeed`.
- `Papers.arxiv_2409_06469.enorm_powerSpeed_attenuatorChannel_four_pos_le` and
  `Papers.arxiv_2409_06469.enorm_mixingSpeed_attenuatorSemigroup_four_pos_le`: `ℝ≥0∞` speed
  bounds via arbitrary four-positive decompositions `x = x₁ - x₂ + i (x₃ - x₄)`.
- `Papers.arxiv_2409_06469.effectiveZenoOp_vacuumProj`: closed form
  `exp(t Tr(L |0⟩⟨0|)) Tr(x) |0⟩⟨0|` of the effective Zeno operator for `vacuumProj b`.
- `Papers.arxiv_2409_06469.tendsto_zenoProd_attenuatorChannel`,
  `Papers.arxiv_2409_06469.tendsto_dampedEvolution_attenuatorSemigroup`,
  `Papers.arxiv_2409_06469.enorm_zenoProd_sub_effectiveZenoOp_attenuator_le`,
  `Papers.arxiv_2409_06469.norm_zenoProd_sub_effectiveZenoOp_attenuator_le`,
  `Papers.arxiv_2409_06469.enorm_dampedEvolution_sub_effectiveZenoOp_attenuator_le`,
  `Papers.arxiv_2409_06469.norm_dampedEvolution_sub_effectiveZenoOp_attenuator_le`:
  Zeno and strong damping limits with `O(log n / n)` and `O(log γ / γ)` quantitative rates
  (Proposition 5.6 and Example 1.1).
- `Papers.arxiv_2409_06469.particleNumber_coherentState` and
  `Papers.arxiv_2409_06469.attenuatorChannel_apply_pow_sub_vacuumProj_errata`: exact coherent
  particle number and counterexample to `‖(Φ_η(ρ))^n - P(ρ)‖₁ ≤ 4 |η|^n Tr((N + 1) ρ)`
  (`Zeno_Intro_Mainresults.tex:124`, `General_Bino_Formel_and_Application.tex:696`).

## Source correspondence

- `Zeno_Intro_Mainresults.tex:88-140`:
  `tendsto_zenoProd_attenuatorChannel`, `tendsto_dampedEvolution_attenuatorSemigroup`,
  `norm_zenoProd_sub_effectiveZenoOp_attenuator_le`,
  `norm_dampedEvolution_sub_effectiveZenoOp_attenuator_le`.
- `General_Bino_Formel_and_Application.tex:707-734,747-771` (,
  `\eqref{eq:AttStrongZenoLim}`, `\eqref{eq:AttStrongDampLim}`, `\eqref{eq:SpeedAttZeno}`,
  `\eqref{eq:SpeedAttDamping}`): Sections 1–2.

## Formalization Notes

1. **`General_Bino_Formel_and_Application.tex:696` and `Zeno_Intro_Mainresults.tex:124`**: The
   source writes `‖(Φ_η(ρ))^n - P(ρ)‖₁ ≤ 4 |η|^n Tr((N + 1) ρ)`, raising the operator `Φ_η(ρ)`
   to the `n`-th power instead of applying the `n`-fold channel power `(Φ_η)^n(ρ)`. For
   `ρ = |1⟩⟨1|` (coherent state at `α = 1`), `η = 1 / 2`, and `n = 10` on `ℓ²(ℕ, ℂ)`,
   `(Φ_{1/2}(ρ))^10 = |1/2⟩⟨1/2|`, whose trace distance to `|0⟩⟨0|` is
   `2 √(1 - e^{-1/4}) > 1 / 128` (`attenuatorChannel_apply_pow_sub_vacuumProj_errata`).
-/

public section
noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Set TauCeti.Semigroups Topology
open PaperLib.OperatorIdeal
open scoped ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2409_06469

universe u

/-! ### Section 1: Sublinearity of speeds and four-positive attenuator bounds -/

section SpeedSublinearity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma bddAbove_powerSpeed_range {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) (m : ℕ) (x : X) :
    BddAbove (Set.range fun n' : {k : ℕ // m ≤ k} ↦ ‖(M ^ n'.1 - P) x‖) := by
  have hP_contr : ‖P‖ ≤ 1 :=
    isContraction_iff.mp (isContraction_of_isStronglyPowerConvergentTo hM hP)
  refine ⟨2 * ‖x‖, ?_⟩; rintro _ ⟨⟨k, _⟩, rfl⟩
  have hk_le : ‖M ^ k‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [pow_zero]; exact norm_id_le
    · exact (norm_pow_le' M hk_pos).trans (pow_le_one₀ (norm_nonneg M) (isContraction_iff.mp hM))
  calc ‖(M ^ k - P) x‖ ≤ ‖(M ^ k) x‖ + ‖P x‖ := norm_sub_le _ _
    _ ≤ ‖M ^ k‖ * ‖x‖ + ‖P‖ * ‖x‖ := add_le_add ((M ^ k).le_opNorm x) (P.le_opNorm x)
    _ ≤ 1 * ‖x‖ + 1 * ‖x‖ := by gcongr
    _ = 2 * ‖x‖ := by ring

private lemma norm_pow_sub_le_powerSpeed_aux {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) {m k : ℕ} (hmk : m ≤ k) (x : X) :
    ‖(M ^ k - P) x‖ ≤ powerSpeed M P m x := by
  rw [powerSpeed_def]
  exact le_csSup (bddAbove_powerSpeed_range hM hP m x) ⟨⟨k, hmk⟩, rfl⟩

/-- Homogeneity `powerSpeed M P m (c • x) = ‖c‖ * powerSpeed M P m x`. -/
theorem powerSpeed_smul {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) (c : ℂ) (m : ℕ) (x : X) :
    powerSpeed M P m (c • x) = ‖c‖ * powerSpeed M P m x := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, norm_zero, zero_mul, powerSpeed_def]
    simp only [map_zero, norm_zero, Set.range_const]; exact csSup_singleton 0
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
    refine le_antisymm ?_ ?_
    · rw [powerSpeed_def]
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨k, hk⟩, rfl⟩
      dsimp only
      rw [map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_pow_sub_le_powerSpeed_aux hM hP hk x) hc_pos.le
    · rw [← le_div_iff₀' hc_pos, powerSpeed_def]
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨k, hk⟩, rfl⟩
      dsimp only
      rw [le_div_iff₀' hc_pos, ← norm_smul, ← map_smul]
      exact norm_pow_sub_le_powerSpeed_aux hM hP hk (c • x)

/-- Triangle inequality `powerSpeed M P m (x + y) ≤ powerSpeed M P m x + powerSpeed M P m y`. -/
theorem powerSpeed_add_le {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) (m : ℕ) (x y : X) :
    powerSpeed M P m (x + y) ≤ powerSpeed M P m x + powerSpeed M P m y := by
  rw [powerSpeed_def]
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨k, hk⟩, rfl⟩
  dsimp only
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_pow_sub_le_powerSpeed_aux hM hP hk x)
    (norm_pow_sub_le_powerSpeed_aux hM hP hk y))

/-- Subadditivity `powerSpeed M P m (x - y) ≤ powerSpeed M P m x + powerSpeed M P m y`. -/
theorem powerSpeed_sub_le {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) (m : ℕ) (x y : X) :
    powerSpeed M P m (x - y) ≤ powerSpeed M P m x + powerSpeed M P m y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y]
  refine (powerSpeed_add_le hM hP m x ((-1 : ℂ) • y)).trans_eq ?_
  rw [powerSpeed_smul hM hP (-1 : ℂ) m y, norm_neg, norm_one, one_mul]

/-- Homogeneity `mixingSpeed S P γ (c • x) = ‖c‖ * mixingSpeed S P γ x` for complex-linear `S`. -/
theorem mixingSpeed_smul {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    {P : X →L[ℂ] X} (c : ℂ) (γ : ℝ) (x : X) :
    mixingSpeed S P γ (c • x) = ‖c‖ * mixingSpeed S P γ x := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, norm_zero, zero_mul, mixingSpeed_def]
    simp only [map_zero, sub_self, norm_zero, Set.range_const]; exact csSup_singleton 0
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
    refine le_antisymm ?_ ?_
    · rw [mixingSpeed_def]
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨τ, hτ⟩, rfl⟩
      dsimp only
      rw [hS.realOperator_map_smul, P.map_smul, ← smul_sub, norm_smul]
      exact mul_le_mul_of_nonneg_left
        ((norm_realOperator_sub_le_mixingSpeed S P τ x).trans
          (mixingSpeed_antitone S P x hτ)) hc_pos.le
    · rw [← le_div_iff₀' hc_pos, mixingSpeed_def]
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨τ, hτ⟩, rfl⟩
      dsimp only
      rw [le_div_iff₀' hc_pos, ← norm_smul, smul_sub, ← hS.realOperator_map_smul, ← P.map_smul]
      exact (norm_realOperator_sub_le_mixingSpeed S P τ (c • x)).trans
        (mixingSpeed_antitone S P (c • x) hτ)

/-- Triangle inequality `mixingSpeed S P γ (x + y) ≤ mixingSpeed S P γ x + mixingSpeed S P γ y`. -/
theorem mixingSpeed_add_le (S : ContractionSemigroup X) (P : X →L[ℂ] X) (γ : ℝ) (x y : X) :
    mixingSpeed S P γ (x + y) ≤ mixingSpeed S P γ x + mixingSpeed S P γ y := by
  rw [mixingSpeed_def]
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨τ, hτ⟩, rfl⟩
  dsimp only
  have heq : S.realOperator τ (x + y) - P (x + y) =
      (S.realOperator τ x - P x) + (S.realOperator τ y - P y) := by
    rw [map_add, map_add]; abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_realOperator_sub_le_mixingSpeed S P τ x).trans (mixingSpeed_antitone S P x hτ))
    ((norm_realOperator_sub_le_mixingSpeed S P τ y).trans (mixingSpeed_antitone S P y hτ)))

/-- Subadditivity `mixingSpeed S P γ (x - y) ≤ mixingSpeed S P γ x + mixingSpeed S P γ y`. -/
theorem mixingSpeed_sub_le {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    (P : X →L[ℂ] X) (γ : ℝ) (x y : X) :
    mixingSpeed S P γ (x - y) ≤ mixingSpeed S P γ x + mixingSpeed S P γ y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y]
  refine (mixingSpeed_add_le S P γ x ((-1 : ℂ) • y)).trans_eq ?_
  rw [mixingSpeed_smul hS (-1 : ℂ) γ y, norm_neg, norm_one, one_mul]

end SpeedSublinearity

section AttenuatorSpeedFourPos

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma vacuumProj_pow_of_pos (b : HilbertBasis ℕ ℂ H) :
    ∀ {k : ℕ}, 1 ≤ k → (vacuumProj b) ^ k = vacuumProj b
  | 0, hk => by omega
  | 1, _ => pow_one _
  | k + 2, _ => by
      rw [pow_succ, ContinuousLinearMap.mul_def, vacuumProj_pow_of_pos b (by omega),
        vacuumProj_comp_vacuumProj]

private lemma norm_sum_four_pos_le {x x₁ x₂ x₃ x₄ : TraceClassEnd H}
    (hx : x = x₁ - x₂ + Complex.I • (x₃ - x₄)) :
    ‖x‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ := by
  rw [hx]
  have h1 : ‖x₁ - x₂‖ ≤ ‖x₁‖ + ‖x₂‖ := norm_sub_le x₁ x₂
  have h2 : ‖Complex.I • (x₃ - x₄)‖ ≤ ‖x₃‖ + ‖x₄‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]; exact norm_sub_le x₃ x₄
  linarith [norm_add_le (x₁ - x₂) (Complex.I • (x₃ - x₄))]

private lemma enorm_norm_le_four_pos (b : HilbertBasis ℕ ℂ H)
    {x x₁ x₂ x₃ x₄ : TraceClassEnd H}
    (h₁ : IsTraceClassPositive x₁) (h₂ : IsTraceClassPositive x₂)
    (h₃ : IsTraceClassPositive x₃) (h₄ : IsTraceClassPositive x₄)
    (hx : x = x₁ - x₂ + Complex.I • (x₃ - x₄)) :
    ENNReal.ofReal ‖x‖ ≤
      particleNumberPlusOne b x₁ + particleNumberPlusOne b x₂ +
        particleNumberPlusOne b x₃ + particleNumberPlusOne b x₄ := by
  have hle (y : TraceClassEnd H) (hy : IsTraceClassPositive y) :
      ENNReal.ofReal ‖y‖ ≤ particleNumberPlusOne b y := by
    rw [particleNumberPlusOne_eq_add_norm b hy]; exact le_add_self
  calc ENNReal.ofReal ‖x‖ ≤ ENNReal.ofReal (‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖) :=
        ENNReal.ofReal_le_ofReal (norm_sum_four_pos_le hx)
    _ = ENNReal.ofReal ‖x₁‖ + ENNReal.ofReal ‖x₂‖ + ENNReal.ofReal ‖x₃‖ + ENNReal.ofReal ‖x₄‖ := by
        rw [ENNReal.ofReal_add (by positivity) (norm_nonneg x₄),
          ENNReal.ofReal_add (by positivity) (norm_nonneg x₃),
          ENNReal.ofReal_add (norm_nonneg x₁) (norm_nonneg x₂)]
    _ ≤ particleNumberPlusOne b x₁ + particleNumberPlusOne b x₂ +
          particleNumberPlusOne b x₃ + particleNumberPlusOne b x₄ :=
        add_le_add (add_le_add (add_le_add (hle x₁ h₁) (hle x₂ h₂)) (hle x₃ h₃)) (hle x₄ h₄)

/-- Quantitative `ℝ≥0∞` attenuator power-convergence speed bound via any four-positive
decomposition `x = x₁ - x₂ + i (x₃ - x₄)`, valid for `1 ≤ m` and `‖η‖ < 1` even when
`particleNumber b xᵢ = ⊤`. -/
theorem enorm_powerSpeed_attenuatorChannel_four_pos_le (b : HilbertBasis ℕ ℂ H) {η : ℂ}
    (hη : ‖η‖ < 1) {m : ℕ} (hm : 1 ≤ m) {x x₁ x₂ x₃ x₄ : TraceClassEnd H}
    (h₁ : IsTraceClassPositive x₁) (h₂ : IsTraceClassPositive x₂)
    (h₃ : IsTraceClassPositive x₃) (h₄ : IsTraceClassPositive x₄)
    (hx : x = x₁ - x₂ + Complex.I • (x₃ - x₄)) :
    ENNReal.ofReal (powerSpeed (attenuatorChannel b η) (vacuumProj b) m x) ≤
      ENNReal.ofReal (4 * ‖η‖ ^ m) *
        (particleNumberPlusOne b x₁ + particleNumberPlusOne b x₂ +
          particleNumberPlusOne b x₃ + particleNumberPlusOne b x₄) := by
  by_cases hη0 : η = 0
  · subst hη0
    have h0 : powerSpeed (attenuatorChannel b 0) (vacuumProj b) m x = 0 := by
      rw [powerSpeed_def, attenuatorChannel_zero]
      have hr : (Set.range fun n' : {k : ℕ // m ≤ k} ↦
          ‖((vacuumProj b) ^ n'.1 - vacuumProj b) x‖) = {0} := by
        ext r; constructor
        · rintro ⟨⟨k, hk⟩, rfl⟩
          dsimp only
          rw [Set.mem_singleton_iff, vacuumProj_pow_of_pos b (le_trans hm hk), sub_self,
            _root_.zero_apply, norm_zero]
        · intro hr; rw [Set.mem_singleton_iff.1 hr]
          refine ⟨⟨m, le_rfl⟩, ?_⟩
          dsimp only
          rw [vacuumProj_pow_of_pos b hm, sub_self, _root_.zero_apply, norm_zero]
      rw [hr, csSup_singleton]
    rw [h0, ENNReal.ofReal_zero]; exact bot_le
  · have hpos_c : 0 < 4 * ‖η‖ ^ m := mul_pos (by norm_num) (pow_pos (norm_pos_iff.2 hη0) m)
    by_cases hfin : particleNumber b x₁ ≠ ⊤ ∧ particleNumber b x₂ ≠ ⊤ ∧
        particleNumber b x₃ ≠ ⊤ ∧ particleNumber b x₄ ≠ ⊤
    · rcases hfin with ⟨hf₁, hf₂, hf₃, hf₄⟩
      have hM : IsContraction (attenuatorChannel b η) :=
        isContraction_iff.2 (norm_attenuatorChannel_le_one b η)
      have hP := isStronglyPowerConvergentTo_attenuatorChannel b hη
      have hplus (y : TraceClassEnd H) (hy : IsTraceClassPositive y)
          (hfy : particleNumber b y ≠ ⊤) :
          ENNReal.ofReal (particleNumberPlusOne b y).toReal = particleNumberPlusOne b y := by
        refine ENNReal.ofReal_toReal ?_
        rw [particleNumberPlusOne_eq_add_norm b hy]
        exact ENNReal.add_ne_top.2 ⟨hfy, ENNReal.ofReal_ne_top⟩
      have hreal : powerSpeed (attenuatorChannel b η) (vacuumProj b) m x ≤
          4 * ‖η‖ ^ m * ((particleNumberPlusOne b x₁).toReal +
            (particleNumberPlusOne b x₂).toReal + (particleNumberPlusOne b x₃).toReal +
            (particleNumberPlusOne b x₄).toReal) := by
        have htri : powerSpeed (attenuatorChannel b η) (vacuumProj b) m x ≤
            powerSpeed (attenuatorChannel b η) (vacuumProj b) m x₁ +
              powerSpeed (attenuatorChannel b η) (vacuumProj b) m x₂ +
              powerSpeed (attenuatorChannel b η) (vacuumProj b) m x₃ +
              powerSpeed (attenuatorChannel b η) (vacuumProj b) m x₄ := by
          rw [hx]
          have h12 := powerSpeed_sub_le hM hP m x₁ x₂
          have h34 := powerSpeed_sub_le hM hP m x₃ x₄
          have hI : powerSpeed (attenuatorChannel b η) (vacuumProj b) m (Complex.I • (x₃ - x₄)) =
              powerSpeed (attenuatorChannel b η) (vacuumProj b) m (x₃ - x₄) := by
            rw [powerSpeed_smul hM hP Complex.I m (x₃ - x₄), Complex.norm_I, one_mul]
          linarith [powerSpeed_add_le hM hP m (x₁ - x₂) (Complex.I • (x₃ - x₄))]
        have hb₁ := powerSpeed_attenuatorChannel_le b hη.le m h₁ hf₁
        have hb₂ := powerSpeed_attenuatorChannel_le b hη.le m h₂ hf₂
        have hb₃ := powerSpeed_attenuatorChannel_le b hη.le m h₃ hf₃
        have hb₄ := powerSpeed_attenuatorChannel_le b hη.le m h₄ hf₄
        linarith
      calc ENNReal.ofReal (powerSpeed (attenuatorChannel b η) (vacuumProj b) m x)
          ≤ ENNReal.ofReal (4 * ‖η‖ ^ m * ((particleNumberPlusOne b x₁).toReal +
              (particleNumberPlusOne b x₂).toReal + (particleNumberPlusOne b x₃).toReal +
              (particleNumberPlusOne b x₄).toReal)) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (4 * ‖η‖ ^ m) *
              (ENNReal.ofReal (particleNumberPlusOne b x₁).toReal +
                ENNReal.ofReal (particleNumberPlusOne b x₂).toReal +
                ENNReal.ofReal (particleNumberPlusOne b x₃).toReal +
                ENNReal.ofReal (particleNumberPlusOne b x₄).toReal) := by
            rw [ENNReal.ofReal_mul hpos_c.le,
              ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
              ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
              ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
        _ = ENNReal.ofReal (4 * ‖η‖ ^ m) *
              (particleNumberPlusOne b x₁ + particleNumberPlusOne b x₂ +
                particleNumberPlusOne b x₃ + particleNumberPlusOne b x₄) := by
            rw [hplus x₁ h₁ hf₁, hplus x₂ h₂ hf₂, hplus x₃ h₃ hf₃, hplus x₄ h₄ hf₄]
    · have htop : particleNumberPlusOne b x₁ + particleNumberPlusOne b x₂ +
          particleNumberPlusOne b x₃ + particleNumberPlusOne b x₄ = ⊤ := by
        have hp (y : TraceClassEnd H) (hy : IsTraceClassPositive y)
            (ht : particleNumber b y = ⊤) : particleNumberPlusOne b y = ⊤ := by
          rw [particleNumberPlusOne_eq_add_norm b hy, ht, top_add]
        by_cases h1t : particleNumber b x₁ = ⊤
        · simp [hp x₁ h₁ h1t]
        · by_cases h2t : particleNumber b x₂ = ⊤
          · simp [hp x₂ h₂ h2t]
          · by_cases h3t : particleNumber b x₃ = ⊤
            · simp [hp x₃ h₃ h3t]
            · have h4t : particleNumber b x₄ = ⊤ := by tauto
              simp [hp x₄ h₄ h4t]
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.2 hpos_c)]
      exact le_top

/-- Quantitative `ℝ≥0∞` attenuator strong-mixing speed bound via any four-positive decomposition
`x = x₁ - x₂ + i (x₃ - x₄)`, valid for `0 ≤ γ` even when `particleNumber b xᵢ = ⊤`. -/
theorem enorm_mixingSpeed_attenuatorSemigroup_four_pos_le (b : HilbertBasis ℕ ℂ H) {γ : ℝ}
    (hγ : 0 ≤ γ) {x x₁ x₂ x₃ x₄ : TraceClassEnd H}
    (h₁ : IsTraceClassPositive x₁) (h₂ : IsTraceClassPositive x₂)
    (h₃ : IsTraceClassPositive x₃) (h₄ : IsTraceClassPositive x₄)
    (hx : x = x₁ - x₂ + Complex.I • (x₃ - x₄)) :
    ENNReal.ofReal (mixingSpeed (attenuatorSemigroup b) (vacuumProj b) γ x) ≤
      ENNReal.ofReal (4 * Real.exp (-γ)) *
        (particleNumberPlusOne b x₁ + particleNumberPlusOne b x₂ +
          particleNumberPlusOne b x₃ + particleNumberPlusOne b x₄) := by
  have hpos_c : 0 < 4 * Real.exp (-γ) := mul_pos (by norm_num) (Real.exp_pos _)
  by_cases hfin : particleNumber b x₁ ≠ ⊤ ∧ particleNumber b x₂ ≠ ⊤ ∧
      particleNumber b x₃ ≠ ⊤ ∧ particleNumber b x₄ ≠ ⊤
  · rcases hfin with ⟨hf₁, hf₂, hf₃, hf₄⟩
    have hS := isComplexLinear_attenuatorSemigroup b
    have hplus (y : TraceClassEnd H) (hy : IsTraceClassPositive y)
        (hfy : particleNumber b y ≠ ⊤) :
        ENNReal.ofReal (particleNumberPlusOne b y).toReal = particleNumberPlusOne b y := by
      refine ENNReal.ofReal_toReal ?_
      rw [particleNumberPlusOne_eq_add_norm b hy]
      exact ENNReal.add_ne_top.2 ⟨hfy, ENNReal.ofReal_ne_top⟩
    have hreal : mixingSpeed (attenuatorSemigroup b) (vacuumProj b) γ x ≤
        4 * Real.exp (-γ) * ((particleNumberPlusOne b x₁).toReal +
          (particleNumberPlusOne b x₂).toReal + (particleNumberPlusOne b x₃).toReal +
          (particleNumberPlusOne b x₄).toReal) := by
      have htri : mixingSpeed (attenuatorSemigroup b) (vacuumProj b) γ x ≤
          mixingSpeed (attenuatorSemigroup b) (vacuumProj b) γ x₁ +
            mixingSpeed (attenuatorSemigroup b) (vacuumProj b) γ x₂ +
            mixingSpeed (attenuatorSemigroup b) (vacuumProj b) γ x₃ +
            mixingSpeed (attenuatorSemigroup b) (vacuumProj b) γ x₄ := by
        rw [hx]
        have h12 := mixingSpeed_sub_le hS (vacuumProj b) γ x₁ x₂
        have h34 := mixingSpeed_sub_le hS (vacuumProj b) γ x₃ x₄
        have hI : mixingSpeed (attenuatorSemigroup b) (vacuumProj b) γ
            (Complex.I • (x₃ - x₄)) =
            mixingSpeed (attenuatorSemigroup b) (vacuumProj b) γ (x₃ - x₄) := by
          rw [mixingSpeed_smul hS Complex.I γ (x₃ - x₄), Complex.norm_I, one_mul]
        linarith [mixingSpeed_add_le (attenuatorSemigroup b) (vacuumProj b) γ (x₁ - x₂)
          (Complex.I • (x₃ - x₄))]
      have hb₁ := mixingSpeed_attenuatorSemigroup_le b hγ h₁ hf₁
      have hb₂ := mixingSpeed_attenuatorSemigroup_le b hγ h₂ hf₂
      have hb₃ := mixingSpeed_attenuatorSemigroup_le b hγ h₃ hf₃
      have hb₄ := mixingSpeed_attenuatorSemigroup_le b hγ h₄ hf₄
      linarith
    calc ENNReal.ofReal (mixingSpeed (attenuatorSemigroup b) (vacuumProj b) γ x)
        ≤ ENNReal.ofReal (4 * Real.exp (-γ) * ((particleNumberPlusOne b x₁).toReal +
            (particleNumberPlusOne b x₂).toReal + (particleNumberPlusOne b x₃).toReal +
            (particleNumberPlusOne b x₄).toReal)) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (4 * Real.exp (-γ)) *
            (ENNReal.ofReal (particleNumberPlusOne b x₁).toReal +
              ENNReal.ofReal (particleNumberPlusOne b x₂).toReal +
              ENNReal.ofReal (particleNumberPlusOne b x₃).toReal +
              ENNReal.ofReal (particleNumberPlusOne b x₄).toReal) := by
          rw [ENNReal.ofReal_mul hpos_c.le,
            ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
            ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
            ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      _ = ENNReal.ofReal (4 * Real.exp (-γ)) *
            (particleNumberPlusOne b x₁ + particleNumberPlusOne b x₂ +
              particleNumberPlusOne b x₃ + particleNumberPlusOne b x₄) := by
          rw [hplus x₁ h₁ hf₁, hplus x₂ h₂ hf₂, hplus x₃ h₃ hf₃, hplus x₄ h₄ hf₄]
  · have htop : particleNumberPlusOne b x₁ + particleNumberPlusOne b x₂ +
        particleNumberPlusOne b x₃ + particleNumberPlusOne b x₄ = ⊤ := by
      have hp (y : TraceClassEnd H) (hy : IsTraceClassPositive y)
          (ht : particleNumber b y = ⊤) : particleNumberPlusOne b y = ⊤ := by
        rw [particleNumberPlusOne_eq_add_norm b hy, ht, top_add]
      by_cases h1t : particleNumber b x₁ = ⊤
      · simp [hp x₁ h₁ h1t]
      · by_cases h2t : particleNumber b x₂ = ⊤
        · simp [hp x₂ h₂ h2t]
        · by_cases h3t : particleNumber b x₃ = ⊤
          · simp [hp x₃ h₃ h3t]
          · have h4t : particleNumber b x₄ = ⊤ := by tauto
            simp [hp x₄ h₄ h4t]
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.2 hpos_c)]
    exact le_top

end AttenuatorSpeedFourPos

/-! ### Section 2: Effective Zeno operator for `vacuumProj b` and Proposition 5.6 -/

section Proposition56

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma comp_vacuumProj_pow_apply (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) (t : ℝ) :
    ∀ (k : ℕ) (x : TraceClassEnd H),
      (((t • L) * vacuumProj b) ^ (k + 1)) x =
        ((t : ℂ) ^ (k + 1) * (TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) ^ k *
          TauCeti.traceClassTraceCLM ℂ H x) • L (vacuumState b)
  | 0, x => by
      rw [zero_add, pow_one, mul_def, comp_apply, _root_.smul_apply, vacuumProj_apply, map_smul,
        ← Complex.coe_smul, smul_smul, pow_one, pow_zero, mul_one]
  | k + 1, x => by
      rw [pow_succ', mul_def, comp_apply, comp_vacuumProj_pow_apply b L t k x, mul_def, comp_apply,
        _root_.smul_apply, map_smul, vacuumProj_apply, map_smul, map_smul, ← Complex.coe_smul,
        smul_smul, smul_smul]
      congr 1; rw [pow_succ', pow_succ']; ring

private lemma vacuumProj_comp_L_comp_vacuumProj_pow_apply (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) (t : ℝ) :
    ∀ (k : ℕ) (x : TraceClassEnd H),
      ((t • (vacuumProj b).comp (L.comp (vacuumProj b))) ^ k) (vacuumProj b x) =
        (((t : ℂ) * TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) ^ k /
          (1 : ℂ)) • (TauCeti.traceClassTraceCLM ℂ H x • vacuumState b)
  | 0, x => by
      rw [pow_zero, _root_.one_apply_eq_self, div_one, pow_zero, one_smul, vacuumProj_apply]
  | k + 1, x => by
      rw [pow_succ', mul_def, comp_apply, vacuumProj_comp_L_comp_vacuumProj_pow_apply b L t k x]
      simp only [div_one, _root_.smul_apply, comp_apply, vacuumProj_apply, map_smul,
        traceClassTraceCLM_vacuumState, ← Complex.coe_smul, smul_smul]
      congr 1; rw [pow_succ']; ring

/-- Closed form `exp(t Tr(L |0⟩⟨0|)) Tr(x) |0⟩⟨0|` of the effective Zeno evolution operator for
the vacuum projection `vacuumProj b`. -/
theorem effectiveZenoOp_vacuumProj (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) (t : ℝ)
    (x : TraceClassEnd H) :
    effectiveZenoOp (vacuumProj b) L t x =
      Complex.exp ((t : ℂ) * TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) •
        (TauCeti.traceClassTraceCLM ℂ H x • vacuumState b) := by
  let z : ℂ := (t : ℂ) * TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))
  let v : TraceClassEnd H := TauCeti.traceClassTraceCLM ℂ H x • vacuumState b
  let B := t • (vacuumProj b).comp (L.comp (vacuumProj b))
  rw [effectiveZenoOp_apply]
  have hexp_clm : NormedSpace.exp B (vacuumProj b x) =
      ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • (B ^ k) (vacuumProj b x)) := by
    have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • B ^ k)) (NormedSpace.exp B) := by
      rw [congrFun (NormedSpace.exp_eq_tsum ℂ) B]
      exact (NormedSpace.expSeries_summable' B).hasSum
    have hev := ((ContinuousLinearMap.apply ℂ (TraceClassEnd H) (vacuumProj b x)).hasSum
      hsum).tsum_eq
    simpa only [ContinuousLinearMap.apply_apply, _root_.smul_apply] using hev.symm
  have hterm (k : ℕ) : ((k.factorial : ℂ)⁻¹ • (B ^ k) (vacuumProj b x)) =
      (z ^ k / (k.factorial : ℂ)) • v := by
    rw [vacuumProj_comp_L_comp_vacuumProj_pow_apply b L t k x, div_one, smul_smul, div_eq_inv_mul]
  have hz_sum : HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable z).hasSum
  rw [hexp_clm]
  simp_rw [hterm]
  exact (hz_sum.smul_const v).tsum_eq

/-- Strong quantum Zeno limit for the attenuator channel (`\eqref{eq:AttStrongZenoLim}`):
`lim_{n → ∞} (Φ_η e^{t L / n})^n x = exp(t Tr(L |0⟩⟨0|)) Tr(x) |0⟩⟨0|` for `‖η‖ < 1` and
`0 ≤ t`. -/
theorem tendsto_zenoProd_attenuatorChannel (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) {η : ℂ} (hη : ‖η‖ < 1)
    {t : ℝ} (ht : 0 ≤ t) (x : TraceClassEnd H) :
    Tendsto (fun n : ℕ ↦ zenoProd (attenuatorChannel b η) L t n x) atTop
      (𝓝 (Complex.exp ((t : ℂ) * TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) •
        (TauCeti.traceClassTraceCLM ℂ H x • vacuumState b))) := by
  rw [← effectiveZenoOp_vacuumProj b L t x]
  exact tendsto_zenoProd (isContraction_iff.2 (norm_attenuatorChannel_le_one b η))
    (isStronglyPowerConvergentTo_attenuatorChannel b hη) L ht x

/-- Strong damping limit for the attenuator semigroup (`\eqref{eq:AttStrongDampLim}`):
`lim_{γ → ∞} exp(t (γ K_att + L)) x = exp(t Tr(L |0⟩⟨0|)) Tr(x) |0⟩⟨0|` for `0 < t`. -/
theorem tendsto_dampedEvolution_attenuatorSemigroup (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) {t : ℝ} (ht : 0 < t)
    (x : TraceClassEnd H) :
    Tendsto (fun γ : ℝ ↦
        dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b) L γ t x)
      atTop
      (𝓝 (Complex.exp ((t : ℂ) * TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) •
        (TauCeti.traceClassTraceCLM ℂ H x • vacuumState b))) := by
  rw [← effectiveZenoOp_vacuumProj b L t x]
  exact tendsto_dampedEvolution (isComplexLinear_attenuatorSemigroup b)
    (isStronglyMixingTo_attenuatorSemigroup b) L ht x

private lemma norm_traceClassTraceCLM_le_norm (x : TraceClassEnd H) :
    ‖TauCeti.traceClassTraceCLM ℂ H x‖ ≤ ‖x‖ :=
  TauCeti.norm_traceClassTraceCLM_apply_le x

private lemma norm_comp_vacuumProj_coeff_le (b : HilbertBasis ℕ ℂ H)
    {L : TraceClassEnd H →L[ℂ] TraceClassEnd H} (hL : L ≠ 0) {t : ℝ} (ht : 0 < t)
    (k : ℕ) (x : TraceClassEnd H) :
    ‖t • L‖ ^ (-((k + 1 : ℕ) : ℤ)) *
        ‖(t : ℂ) ^ (k + 1) * (TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) ^ k *
          TauCeti.traceClassTraceCLM ℂ H x‖ ≤ ‖x‖ / ‖L‖ := by
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.2 hL
  have htL_norm : ‖t • L‖ = t * ‖L‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have htL_pos : 0 < t * ‖L‖ := mul_pos ht hL_pos
  have htr_L : ‖TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))‖ ≤ ‖L‖ := by
    calc ‖TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))‖
        ≤ ‖L (vacuumState b)‖ := norm_traceClassTraceCLM_le_norm _
      _ ≤ ‖L‖ * ‖vacuumState b‖ := L.le_opNorm _
      _ = ‖L‖ := by rw [norm_vacuumState, mul_one]
  have htr_x : ‖TauCeti.traceClassTraceCLM ℂ H x‖ ≤ ‖x‖ := norm_traceClassTraceCLM_le_norm x
  have hcoeff : ‖(t : ℂ) ^ (k + 1) *
      (TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) ^ k *
      TauCeti.traceClassTraceCLM ℂ H x‖ ≤ t ^ (k + 1) * ‖L‖ ^ k * ‖x‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    gcongr
  have hzpow : ‖t • L‖ ^ (-((k + 1 : ℕ) : ℤ)) = (t ^ (k + 1) * ‖L‖ ^ (k + 1))⁻¹ := by
    rw [htL_norm, zpow_neg, zpow_natCast, mul_pow]
  calc ‖t • L‖ ^ (-((k + 1 : ℕ) : ℤ)) *
        ‖(t : ℂ) ^ (k + 1) * (TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) ^ k *
          TauCeti.traceClassTraceCLM ℂ H x‖
      ≤ (t ^ (k + 1) * ‖L‖ ^ (k + 1))⁻¹ * (t ^ (k + 1) * ‖L‖ ^ k * ‖x‖) := by
          rw [hzpow]; exact mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = ‖x‖ / ‖L‖ := by
          rw [pow_succ ‖L‖ k]; field_simp [ht.ne', hL_pos.ne']

/-- Quantitative `ℝ≥0∞` speed bound for the attenuator Zeno limit (`\eqref{eq:SpeedAttZeno}`),
valid for all `n ≥ 2` and any four-positive decompositions of `x` and `L(|0⟩⟨0|)` without requiring
finite particle number. -/
theorem enorm_zenoProd_sub_effectiveZenoOp_attenuator_le (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) (hL : L ≠ 0)
    {η : ℂ} (hη : ‖η‖ < 1) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ n : ℕ, 2 ≤ n →
        ∀ x x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : TraceClassEnd H,
          IsTraceClassPositive x₁ → IsTraceClassPositive x₂ →
          IsTraceClassPositive x₃ → IsTraceClassPositive x₄ →
          IsTraceClassPositive y₁ → IsTraceClassPositive y₂ →
          IsTraceClassPositive y₃ → IsTraceClassPositive y₄ →
          x = x₁ - x₂ + Complex.I • (x₃ - x₄) →
          L (vacuumState b) = y₁ - y₂ + Complex.I • (y₃ - y₄) →
          ENNReal.ofReal
            ‖zenoProd (attenuatorChannel b η) L t n x -
              Complex.exp ((t : ℂ) * TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) •
                (TauCeti.traceClassTraceCLM ℂ H x • vacuumState b)‖ ≤
            ENNReal.ofReal (C * Real.log (n : ℝ) / (n : ℝ)) *
              ((particleNumberPlusOne b x₁ + particleNumberPlusOne b x₂ +
                  particleNumberPlusOne b x₃ + particleNumberPlusOne b x₄) +
                ENNReal.ofReal (‖x‖ / ‖L‖) *
                  (particleNumberPlusOne b y₁ + particleNumberPlusOne b y₂ +
                    particleNumberPlusOne b y₃ + particleNumberPlusOne b y₄)) := by
  have hM : IsContraction (attenuatorChannel b η) :=
    isContraction_iff.2 (norm_attenuatorChannel_le_one b η)
  have hP := isStronglyPowerConvergentTo_attenuatorChannel b hη
  obtain ⟨C₀, hC₀1, hzeno⟩ := norm_zenoProd_sub_effectiveZenoOp_le_ennreal hM hP L ht.le
  have hC₀0 : 0 ≤ C₀ := le_trans zero_le_one hC₀1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₂ : ℝ := if η = 0 then 1 else Real.log (1 / ‖η‖)
  have hc₂_pos : 0 < c₂ := by
    by_cases hη0 : η = 0
    · simp [c₂, hη0]
    · simp only [c₂, hη0, ↓reduceIte]
      exact Real.log_pos (one_lt_one_div (norm_pos_iff.2 hη0) hη)
  let K : ℝ := C₀ * (4 / Real.log 2 + (1 / c₂ + 1 / Real.log 2))
  refine ⟨max 1 K, le_max_left 1 K, fun n hn x x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄
      hx₁ hx₂ hx₃ hx₄ hy₁ hy₂ hy₃ hy₄ hx hy ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge2
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlog_ge
  let m₀ : ℕ := if η = 0 then 1 else ⌊Real.log (n : ℝ) / c₂⌋₊ + 1
  have hm₀1 : 1 ≤ m₀ := by
    by_cases hη0 : η = 0
    · simp [m₀, hη0]
    · simp [m₀, hη0]
  have hη_m₀ : ‖η‖ ^ m₀ ≤ 1 / (n : ℝ) := by
    by_cases hη0 : η = 0
    · simp [m₀, hη0]
    · have hη_pos : 0 < ‖η‖ := norm_pos_iff.2 hη0
      have hc₂_eq : c₂ = Real.log (1 / ‖η‖) := by simp [c₂, hη0]
      have hm₀_eq : m₀ = ⌊Real.log (n : ℝ) / c₂⌋₊ + 1 := by simp [m₀, hη0]
      have hgt : Real.log (n : ℝ) < c₂ * (m₀ : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Real.log (n : ℝ) / c₂)
        rw [div_lt_iff₀ hc₂_pos] at hlt; rw [hm₀_eq]; push_cast; linarith
      have hexp_η : ‖η‖ = Real.exp (-c₂) := by
        rw [hc₂_eq, ← Real.log_inv, one_div, inv_inv, Real.exp_log hη_pos]
      calc ‖η‖ ^ m₀ = Real.exp (-(c₂ * (m₀ : ℝ))) := by
            rw [hexp_η, ← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
  have hm₀_le : (m₀ : ℝ) ≤ (1 / c₂ + 1 / Real.log 2) * Real.log (n : ℝ) := by
    have h1_le : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
    by_cases hη0 : η = 0
    · have hc₂_eq : c₂ = 1 := by simp [c₂, hη0]
      have hm₀_eq : m₀ = 1 := by simp [m₀, hη0]
      rw [hm₀_eq, Nat.cast_one, hc₂_eq, one_div_one, add_mul, one_mul]
      calc (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := h1_le
        _ ≤ Real.log (n : ℝ) + (1 / Real.log 2) * Real.log (n : ℝ) := by
            rw [div_eq_inv_mul, ← one_div]; linarith [hlog_pos]
    · have hm₀_eq : m₀ = ⌊Real.log (n : ℝ) / c₂⌋₊ + 1 := by simp [m₀, hη0]
      have hfl : (⌊Real.log (n : ℝ) / c₂⌋₊ : ℝ) ≤ Real.log (n : ℝ) / c₂ :=
        Nat.floor_le (by positivity)
      rw [hm₀_eq]; push_cast
      calc (⌊Real.log (n : ℝ) / c₂⌋₊ : ℝ) + 1
          ≤ Real.log (n : ℝ) / c₂ + Real.log (n : ℝ) / Real.log 2 := add_le_add hfl h1_le
        _ = (1 / c₂ + 1 / Real.log 2) * Real.log (n : ℝ) := by ring
  have h1_div_n : 1 / (n : ℝ) ≤ (1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) := by
    have h1 : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
    calc 1 / (n : ℝ) ≤ (Real.log (n : ℝ) / Real.log 2) / (n : ℝ) := by gcongr
      _ = (1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
  let Sx : ℝ≥0∞ := particleNumberPlusOne b x₁ + particleNumberPlusOne b x₂ +
    particleNumberPlusOne b x₃ + particleNumberPlusOne b x₄
  let Sy : ℝ≥0∞ := particleNumberPlusOne b y₁ + particleNumberPlusOne b y₂ +
    particleNumberPlusOne b y₃ + particleNumberPlusOne b y₄
  let Z : ℝ≥0∞ := Sx + ENNReal.ofReal (‖x‖ / ‖L‖) * Sy
  have hSx_norm : ENNReal.ofReal ‖x‖ ≤ Sx := enorm_norm_le_four_pos b hx₁ hx₂ hx₃ hx₄ hx
  have hterm_le (l : ℕ) :
      ENNReal.ofReal (zenoRateTerm (attenuatorChannel b η) (vacuumProj b) (t • L) n x m₀ l) ≤
        ENNReal.ofReal ((4 / Real.log 2 + (1 / c₂ + 1 / Real.log 2)) *
          (Real.log (n : ℝ) / (n : ℝ))) * Z := by
    rw [zenoRateTerm_def]
    have hpart1 :
        ENNReal.ofReal (‖t • L‖ ^ (-(l : ℤ)) *
          powerSpeed (attenuatorChannel b η) (vacuumProj b) m₀ ((((t • L) * vacuumProj b) ^ l) x)) ≤
          ENNReal.ofReal (4 / Real.log 2 * (Real.log (n : ℝ) / (n : ℝ))) * Z := by
      rcases l with _ | k
      · simp only [Int.ofNat_zero, neg_zero, zpow_zero, one_mul, pow_zero, _root_.one_apply_eq_self]
        have hsp := enorm_powerSpeed_attenuatorChannel_four_pos_le b hη hm₀1 hx₁ hx₂ hx₃ hx₄ hx
        have h4η : ENNReal.ofReal (4 * ‖η‖ ^ m₀) ≤
            ENNReal.ofReal (4 / Real.log 2 * (Real.log (n : ℝ) / (n : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc 4 * ‖η‖ ^ m₀ ≤ 4 * (1 / (n : ℝ)) := by gcongr
            _ ≤ 4 * ((1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ))) := by gcongr
            _ = 4 / Real.log 2 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
        calc ENNReal.ofReal (powerSpeed (attenuatorChannel b η) (vacuumProj b) m₀ x)
            ≤ ENNReal.ofReal (4 * ‖η‖ ^ m₀) * Sx := hsp
          _ ≤ ENNReal.ofReal (4 / Real.log 2 * (Real.log (n : ℝ) / (n : ℝ))) * Z :=
              mul_le_mul' h4η le_self_add
      · rw [comp_vacuumProj_pow_apply b L t k x, powerSpeed_smul hM hP, ← mul_assoc]
        set c := (t : ℂ) ^ (k + 1) * (TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) ^ k *
          TauCeti.traceClassTraceCLM ℂ H x
        have hcoeff_le : ‖t • L‖ ^ (-((k + 1 : ℕ) : ℤ)) * ‖c‖ ≤ ‖x‖ / ‖L‖ :=
          norm_comp_vacuumProj_coeff_le b hL ht k x
        have hsp_L := enorm_powerSpeed_attenuatorChannel_four_pos_le b hη hm₀1 hy₁ hy₂ hy₃ hy₄ hy
        have hspd_nn := powerSpeed_nonneg hM hP m₀ (L (vacuumState b))
        have h4η : ENNReal.ofReal (4 * ‖η‖ ^ m₀) ≤
            ENNReal.ofReal (4 / Real.log 2 * (Real.log (n : ℝ) / (n : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc 4 * ‖η‖ ^ m₀ ≤ 4 * (1 / (n : ℝ)) := by gcongr
            _ ≤ 4 * ((1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ))) := by gcongr
            _ = 4 / Real.log 2 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
        calc ENNReal.ofReal ((‖t • L‖ ^ (-((k + 1 : ℕ) : ℤ)) * ‖c‖) *
              powerSpeed (attenuatorChannel b η) (vacuumProj b) m₀ (L (vacuumState b)))
            ≤ ENNReal.ofReal ((‖x‖ / ‖L‖) *
                powerSpeed (attenuatorChannel b η) (vacuumProj b) m₀ (L (vacuumState b))) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoeff_le hspd_nn)
          _ = ENNReal.ofReal (‖x‖ / ‖L‖) *
                ENNReal.ofReal (powerSpeed (attenuatorChannel b η) (vacuumProj b) m₀
                  (L (vacuumState b))) :=
              ENNReal.ofReal_mul (by positivity)
          _ ≤ ENNReal.ofReal (‖x‖ / ‖L‖) * (ENNReal.ofReal (4 * ‖η‖ ^ m₀) * Sy) :=
              mul_le_mul_right hsp_L _
          _ = ENNReal.ofReal (4 * ‖η‖ ^ m₀) * (ENNReal.ofReal (‖x‖ / ‖L‖) * Sy) := by ring
          _ ≤ ENNReal.ofReal (4 / Real.log 2 * (Real.log (n : ℝ) / (n : ℝ))) * Z :=
              mul_le_mul' h4η le_add_self
    have hpart2 :
        ENNReal.ofReal ((m₀ : ℝ) / (n : ℝ) * ‖x‖) ≤
          ENNReal.ofReal ((1 / c₂ + 1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ))) * Z := by
      have hm₀n :
          (m₀ : ℝ) / (n : ℝ) ≤ (1 / c₂ + 1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) := by
        calc (m₀ : ℝ) / (n : ℝ) ≤ ((1 / c₂ + 1 / Real.log 2) * Real.log (n : ℝ)) / (n : ℝ) := by
              gcongr
          _ = (1 / c₂ + 1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      calc ENNReal.ofReal ((m₀ : ℝ) / (n : ℝ) * ‖x‖)
          = ENNReal.ofReal ((m₀ : ℝ) / (n : ℝ)) * ENNReal.ofReal ‖x‖ :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal ((1 / c₂ + 1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ))) * Sx :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hm₀n) hSx_norm
        _ ≤ ENNReal.ofReal ((1 / c₂ + 1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ))) * Z :=
            mul_le_mul_right le_self_add _
    calc ENNReal.ofReal (‖t • L‖ ^ (-(l : ℤ)) *
          powerSpeed (attenuatorChannel b η) (vacuumProj b) m₀ ((((t • L) * vacuumProj b) ^ l) x) +
          (m₀ : ℝ) / (n : ℝ) * ‖x‖)
        ≤ ENNReal.ofReal (‖t • L‖ ^ (-(l : ℤ)) *
            powerSpeed (attenuatorChannel b η) (vacuumProj b) m₀
              ((((t • L) * vacuumProj b) ^ l) x)) +
            ENNReal.ofReal ((m₀ : ℝ) / (n : ℝ) * ‖x‖) := by
          rw [ENNReal.ofReal_add
            (mul_nonneg (zpow_nonneg (norm_nonneg _) _) (powerSpeed_nonneg hM hP m₀ _))
            (by positivity)]
      _ ≤ ENNReal.ofReal (4 / Real.log 2 * (Real.log (n : ℝ) / (n : ℝ))) * Z +
            ENNReal.ofReal ((1 / c₂ + 1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ))) * Z :=
          add_le_add hpart1 hpart2
      _ = (ENNReal.ofReal (4 / Real.log 2 * (Real.log (n : ℝ) / (n : ℝ))) +
            ENNReal.ofReal ((1 / c₂ + 1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)))) * Z := by
          rw [← add_mul]
      _ = ENNReal.ofReal ((4 / Real.log 2 + (1 / c₂ + 1 / Real.log 2)) *
            (Real.log (n : ℝ) / (n : ℝ))) * Z := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
  have hsSup_le :
      sSupZenoENNReal (attenuatorChannel b η) (vacuumProj b) (t • L) n x (fun _ ↦ m₀) ≤
        ENNReal.ofReal ((4 / Real.log 2 + (1 / c₂ + 1 / Real.log 2)) *
          (Real.log (n : ℝ) / (n : ℝ))) * Z := by
    rw [sSupZenoENNReal_def]
    exact iSup_le hterm_le
  have hmain := hzeno n hn1 x (fun _ ↦ m₀) (fun _ ↦ hm₀1)
  rw [effectiveZenoOp_vacuumProj b L t x] at hmain
  calc
    ENNReal.ofReal
        ‖zenoProd (attenuatorChannel b η) L t n x -
          Complex.exp ((t : ℂ) * TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) •
            (TauCeti.traceClassTraceCLM ℂ H x • vacuumState b)‖
      ≤ ENNReal.ofReal C₀ *
          sSupZenoENNReal (attenuatorChannel b η) (vacuumProj b) (t • L) n x (fun _ ↦ m₀) := hmain
    _ ≤ ENNReal.ofReal C₀ *
          (ENNReal.ofReal ((4 / Real.log 2 + (1 / c₂ + 1 / Real.log 2)) *
            (Real.log (n : ℝ) / (n : ℝ))) * Z) := mul_le_mul_right hsSup_le _
    _ = ENNReal.ofReal (K * Real.log (n : ℝ) / (n : ℝ)) * Z := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀0]
          congr 2; dsimp [K]; ring
    _ ≤ ENNReal.ofReal (max 1 K * Real.log (n : ℝ) / (n : ℝ)) * Z := by
          gcongr; exact le_max_right 1 K

/-- Quantitative `ℝ` speed bound for the attenuator Zeno limit (`\eqref{eq:SpeedAttZeno}`), for
all `n ≥ 2` and four-positive decompositions with finite average particle numbers. -/
theorem norm_zenoProd_sub_effectiveZenoOp_attenuator_le (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) (hL : L ≠ 0)
    {η : ℂ} (hη : ‖η‖ < 1) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ n : ℕ, 2 ≤ n →
        ∀ x x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : TraceClassEnd H,
          IsTraceClassPositive x₁ → IsTraceClassPositive x₂ →
          IsTraceClassPositive x₃ → IsTraceClassPositive x₄ →
          IsTraceClassPositive y₁ → IsTraceClassPositive y₂ →
          IsTraceClassPositive y₃ → IsTraceClassPositive y₄ →
          particleNumber b x₁ ≠ ⊤ → particleNumber b x₂ ≠ ⊤ →
          particleNumber b x₃ ≠ ⊤ → particleNumber b x₄ ≠ ⊤ →
          particleNumber b y₁ ≠ ⊤ → particleNumber b y₂ ≠ ⊤ →
          particleNumber b y₃ ≠ ⊤ → particleNumber b y₄ ≠ ⊤ →
          x = x₁ - x₂ + Complex.I • (x₃ - x₄) →
          L (vacuumState b) = y₁ - y₂ + Complex.I • (y₃ - y₄) →
          ‖zenoProd (attenuatorChannel b η) L t n x -
            Complex.exp ((t : ℂ) * TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) •
              (TauCeti.traceClassTraceCLM ℂ H x • vacuumState b)‖ ≤
            (C * Real.log (n : ℝ) / (n : ℝ)) *
              (((particleNumberPlusOne b x₁).toReal + (particleNumberPlusOne b x₂).toReal +
                  (particleNumberPlusOne b x₃).toReal + (particleNumberPlusOne b x₄).toReal) +
                ((particleNumberPlusOne b y₁).toReal + (particleNumberPlusOne b y₂).toReal +
                  (particleNumberPlusOne b y₃).toReal + (particleNumberPlusOne b y₄).toReal) *
                  (‖x‖ / ‖L‖)) := by
  obtain ⟨C, hC1, hb⟩ := enorm_zenoProd_sub_effectiveZenoOp_attenuator_le b L hL hη ht
  refine ⟨C, hC1, fun n hn x x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄
      hx₁ hx₂ hx₃ hx₄ hy₁ hy₂ hy₃ hy₄ hfx₁ hfx₂ hfx₃ hfx₄ hfy₁ hfy₂ hfy₃ hfy₄ hx hy ↦ ?_⟩
  have hplus (z : TraceClassEnd H) (hz : IsTraceClassPositive z)
      (hfz : particleNumber b z ≠ ⊤) :
      ENNReal.ofReal (particleNumberPlusOne b z).toReal = particleNumberPlusOne b z := by
    refine ENNReal.ofReal_toReal ?_
    rw [particleNumberPlusOne_eq_add_norm b hz]
    exact ENNReal.add_ne_top.2 ⟨hfz, ENNReal.ofReal_ne_top⟩
  have hle := hb n hn x x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ hx₁ hx₂ hx₃ hx₄ hy₁ hy₂ hy₃ hy₄ hx hy
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hpref_nn : 0 ≤ C * Real.log (n : ℝ) / (n : ℝ) :=
    div_nonneg (mul_nonneg (le_trans zero_le_one hC1) hlog_nn) (Nat.cast_nonneg n)
  rw [← hplus x₁ hx₁ hfx₁, ← hplus x₂ hx₂ hfx₂, ← hplus x₃ hx₃ hfx₃, ← hplus x₄ hx₄ hfx₄,
    ← hplus y₁ hy₁ hfy₁, ← hplus y₂ hy₂ hfy₂, ← hplus y₃ hy₃ hfy₃, ← hplus y₄ hy₄ hfy₄] at hle
  have hsum_x :
      ENNReal.ofReal (particleNumberPlusOne b x₁).toReal +
        ENNReal.ofReal (particleNumberPlusOne b x₂).toReal +
        ENNReal.ofReal (particleNumberPlusOne b x₃).toReal +
        ENNReal.ofReal (particleNumberPlusOne b x₄).toReal =
      ENNReal.ofReal ((particleNumberPlusOne b x₁).toReal +
        (particleNumberPlusOne b x₂).toReal +
        (particleNumberPlusOne b x₃).toReal +
        (particleNumberPlusOne b x₄).toReal) := by
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
  have hrew : ENNReal.ofReal (‖x‖ / ‖L‖) *
      (ENNReal.ofReal (particleNumberPlusOne b y₁).toReal +
        ENNReal.ofReal (particleNumberPlusOne b y₂).toReal +
        ENNReal.ofReal (particleNumberPlusOne b y₃).toReal +
        ENNReal.ofReal (particleNumberPlusOne b y₄).toReal) =
      ENNReal.ofReal (((particleNumberPlusOne b y₁).toReal +
        (particleNumberPlusOne b y₂).toReal +
        (particleNumberPlusOne b y₃).toReal +
        (particleNumberPlusOne b y₄).toReal) * (‖x‖ / ‖L‖)) := by
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
      mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  rw [hsum_x, hrew,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hpref_nn,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hpref_nn (by positivity))] at hle
  exact hle

/-- Quantitative `ℝ≥0∞` speed bound for the attenuator strong damping limit
(`\eqref{eq:SpeedAttDamping}`), valid for all `γ ≥ 2` (`0 < t`) and arbitrary four-positive
decompositions of `x` and `L(|0⟩⟨0|)` without requiring finite particle number. -/
theorem enorm_dampedEvolution_sub_effectiveZenoOp_attenuator_le (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) (hL : L ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ γ : ℝ, 2 ≤ γ →
        ∀ x x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : TraceClassEnd H,
          IsTraceClassPositive x₁ → IsTraceClassPositive x₂ →
          IsTraceClassPositive x₃ → IsTraceClassPositive x₄ →
          IsTraceClassPositive y₁ → IsTraceClassPositive y₂ →
          IsTraceClassPositive y₃ → IsTraceClassPositive y₄ →
          x = x₁ - x₂ + Complex.I • (x₃ - x₄) →
          L (vacuumState b) = y₁ - y₂ + Complex.I • (y₃ - y₄) →
          ENNReal.ofReal
            ‖dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b)
                L γ t x -
              Complex.exp ((t : ℂ) * TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) •
                (TauCeti.traceClassTraceCLM ℂ H x • vacuumState b)‖ ≤
            ENNReal.ofReal (C * Real.log γ / γ) *
              ((particleNumberPlusOne b x₁ + particleNumberPlusOne b x₂ +
                  particleNumberPlusOne b x₃ + particleNumberPlusOne b x₄) +
                ENNReal.ofReal (‖x‖ / ‖L‖) *
                  (particleNumberPlusOne b y₁ + particleNumberPlusOne b y₂ +
                    particleNumberPlusOne b y₃ + particleNumberPlusOne b y₄)) := by
  have hS := isComplexLinear_attenuatorSemigroup b
  have hP := isStronglyMixingTo_attenuatorSemigroup b
  obtain ⟨C₀, hC₀1, hdamp⟩ := norm_dampedEvolution_sub_effectiveZenoOp_le_ennreal hS hP L ht
  have hC₀0 : 0 ≤ C₀ := le_trans zero_le_one hC₀1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := C₀ * (4 / Real.log 2 + 2 * (1 + 1 / Real.log 2))
  refine ⟨max 1 K, le_max_left 1 K, fun γ hγ x x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄
      hx₁ hx₂ hx₃ hx₄ hy₁ hy₂ hy₃ hy₄ hx hy ↦ ?_⟩
  have hγ1 : 1 ≤ γ := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hlog_ge : Real.log 2 ≤ Real.log γ := Real.log_le_log (by norm_num) hγ
  have hlog_pos : 0 < Real.log γ := lt_of_lt_of_le hlog2_pos hlog_ge
  let m₀ : ℕ := ⌊Real.log γ⌋₊ + 1
  have hm₀1 : 1 ≤ m₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hexp_m₀ : Real.exp (-(m₀ : ℝ)) ≤ 1 / γ := by
    have hgt : Real.log γ < (m₀ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.log γ)
      dsimp [m₀]; push_cast; linarith
    calc Real.exp (-(m₀ : ℝ)) ≤ Real.exp (-Real.log γ) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / γ := by rw [Real.exp_neg, Real.exp_log hγ_pos, one_div]
  have hm₀_div : (m₀ : ℝ) / (⌊γ⌋₊ : ℝ) ≤ 2 * (1 + 1 / Real.log 2) * (Real.log γ / γ) := by
    have hfl_m₀ : (⌊Real.log γ⌋₊ : ℝ) ≤ Real.log γ := Nat.floor_le hlog_pos.le
    have h1_le : 1 ≤ Real.log γ / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
    have hm₀_num : (m₀ : ℝ) ≤ (1 + 1 / Real.log 2) * Real.log γ := by
      dsimp [m₀]; push_cast
      calc (⌊Real.log γ⌋₊ : ℝ) + 1 ≤ Real.log γ + Real.log γ / Real.log 2 := add_le_add hfl_m₀ h1_le
        _ = (1 + 1 / Real.log 2) * Real.log γ := by ring
    have hfl_ge : γ / 2 ≤ (⌊γ⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one γ
      have hfl2 : (2 : ℝ) ≤ (⌊γ⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor hγ
      linarith
    calc (m₀ : ℝ) / (⌊γ⌋₊ : ℝ)
        ≤ ((1 + 1 / Real.log 2) * Real.log γ) / (γ / 2) :=
          div_le_div₀ (by positivity) hm₀_num (by positivity) hfl_ge
      _ = 2 * (1 + 1 / Real.log 2) * (Real.log γ / γ) := by ring
  have h1_div_γ : 1 / γ ≤ (1 / Real.log 2) * (Real.log γ / γ) := by
    have h1 : 1 ≤ Real.log γ / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
    calc 1 / γ ≤ (Real.log γ / Real.log 2) / γ := by gcongr
      _ = (1 / Real.log 2) * (Real.log γ / γ) := by ring
  let Sx : ℝ≥0∞ := particleNumberPlusOne b x₁ + particleNumberPlusOne b x₂ +
    particleNumberPlusOne b x₃ + particleNumberPlusOne b x₄
  let Sy : ℝ≥0∞ := particleNumberPlusOne b y₁ + particleNumberPlusOne b y₂ +
    particleNumberPlusOne b y₃ + particleNumberPlusOne b y₄
  let Z : ℝ≥0∞ := Sx + ENNReal.ofReal (‖x‖ / ‖L‖) * Sy
  have hSx_norm : ENNReal.ofReal ‖x‖ ≤ Sx := enorm_norm_le_four_pos b hx₁ hx₂ hx₃ hx₄ hx
  have h4exp : ENNReal.ofReal (4 * Real.exp (-(m₀ : ℝ))) ≤
      ENNReal.ofReal (4 / Real.log 2 * (Real.log γ / γ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    calc 4 * Real.exp (-(m₀ : ℝ)) ≤ 4 * (1 / γ) := by gcongr
      _ ≤ 4 * ((1 / Real.log 2) * (Real.log γ / γ)) := by gcongr
      _ = 4 / Real.log 2 * (Real.log γ / γ) := by ring
  have hterm_le (l : ℕ) :
      ENNReal.ofReal (dampRateTerm (attenuatorSemigroup b) (vacuumProj b) (t • L) γ x m₀ l) ≤
        ENNReal.ofReal ((4 / Real.log 2 + 2 * (1 + 1 / Real.log 2)) * (Real.log γ / γ)) * Z := by
    rw [dampRateTerm_def]
    have hpart1 :
        ENNReal.ofReal (‖t • L‖ ^ (-(l : ℤ)) *
          mixingSpeed (attenuatorSemigroup b) (vacuumProj b) (m₀ : ℝ)
            ((((t • L) * vacuumProj b) ^ l) x)) ≤
          ENNReal.ofReal (4 / Real.log 2 * (Real.log γ / γ)) * Z := by
      rcases l with _ | k
      · simp only [Int.ofNat_zero, neg_zero, zpow_zero, one_mul, pow_zero, _root_.one_apply_eq_self]
        have hsp := enorm_mixingSpeed_attenuatorSemigroup_four_pos_le b (Nat.cast_nonneg m₀)
          hx₁ hx₂ hx₃ hx₄ hx
        exact hsp.trans (mul_le_mul' h4exp le_self_add)
      · rw [comp_vacuumProj_pow_apply b L t k x, mixingSpeed_smul hS, ← mul_assoc]
        set c := (t : ℂ) ^ (k + 1) * (TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) ^ k *
          TauCeti.traceClassTraceCLM ℂ H x
        have hcoeff_le : ‖t • L‖ ^ (-((k + 1 : ℕ) : ℤ)) * ‖c‖ ≤ ‖x‖ / ‖L‖ :=
          norm_comp_vacuumProj_coeff_le b hL ht k x
        have hsp_L := enorm_mixingSpeed_attenuatorSemigroup_four_pos_le b (Nat.cast_nonneg m₀)
          hy₁ hy₂ hy₃ hy₄ hy
        have hspd_nn := mixingSpeed_nonneg (attenuatorSemigroup b) (vacuumProj b) (m₀ : ℝ)
          (L (vacuumState b))
        calc ENNReal.ofReal ((‖t • L‖ ^ (-((k + 1 : ℕ) : ℤ)) * ‖c‖) *
              mixingSpeed (attenuatorSemigroup b) (vacuumProj b) (m₀ : ℝ) (L (vacuumState b)))
            ≤ ENNReal.ofReal ((‖x‖ / ‖L‖) *
                mixingSpeed (attenuatorSemigroup b) (vacuumProj b) (m₀ : ℝ) (L (vacuumState b))) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoeff_le hspd_nn)
          _ = ENNReal.ofReal (‖x‖ / ‖L‖) *
                ENNReal.ofReal (mixingSpeed (attenuatorSemigroup b) (vacuumProj b) (m₀ : ℝ)
                  (L (vacuumState b))) :=
              ENNReal.ofReal_mul (by positivity)
          _ ≤ ENNReal.ofReal (‖x‖ / ‖L‖) * (ENNReal.ofReal (4 * Real.exp (-(m₀ : ℝ))) * Sy) :=
              mul_le_mul_right hsp_L _
          _ = ENNReal.ofReal (4 * Real.exp (-(m₀ : ℝ))) * (ENNReal.ofReal (‖x‖ / ‖L‖) * Sy) := by
              ring
          _ ≤ ENNReal.ofReal (4 / Real.log 2 * (Real.log γ / γ)) * Z :=
              mul_le_mul' h4exp le_add_self
    have hpart2 :
        ENNReal.ofReal ((m₀ : ℝ) / (⌊γ⌋₊ : ℝ) * ‖x‖) ≤
          ENNReal.ofReal (2 * (1 + 1 / Real.log 2) * (Real.log γ / γ)) * Z := by
      calc ENNReal.ofReal ((m₀ : ℝ) / (⌊γ⌋₊ : ℝ) * ‖x‖)
          = ENNReal.ofReal ((m₀ : ℝ) / (⌊γ⌋₊ : ℝ)) * ENNReal.ofReal ‖x‖ :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (2 * (1 + 1 / Real.log 2) * (Real.log γ / γ)) * Sx :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hm₀_div) hSx_norm
        _ ≤ ENNReal.ofReal (2 * (1 + 1 / Real.log 2) * (Real.log γ / γ)) * Z :=
            mul_le_mul_right le_self_add _
    calc ENNReal.ofReal (‖t • L‖ ^ (-(l : ℤ)) *
          mixingSpeed (attenuatorSemigroup b) (vacuumProj b) (m₀ : ℝ)
            ((((t • L) * vacuumProj b) ^ l) x) +
          (m₀ : ℝ) / (⌊γ⌋₊ : ℝ) * ‖x‖)
        ≤ ENNReal.ofReal (‖t • L‖ ^ (-(l : ℤ)) *
            mixingSpeed (attenuatorSemigroup b) (vacuumProj b) (m₀ : ℝ)
              ((((t • L) * vacuumProj b) ^ l) x)) +
            ENNReal.ofReal ((m₀ : ℝ) / (⌊γ⌋₊ : ℝ) * ‖x‖) := by
          rw [ENNReal.ofReal_add
            (mul_nonneg (zpow_nonneg (norm_nonneg _) _)
              (mixingSpeed_nonneg (attenuatorSemigroup b) (vacuumProj b) (m₀ : ℝ) _))
            (by positivity)]
      _ ≤ ENNReal.ofReal (4 / Real.log 2 * (Real.log γ / γ)) * Z +
            ENNReal.ofReal (2 * (1 + 1 / Real.log 2) * (Real.log γ / γ)) * Z :=
          add_le_add hpart1 hpart2
      _ = (ENNReal.ofReal (4 / Real.log 2 * (Real.log γ / γ)) +
            ENNReal.ofReal (2 * (1 + 1 / Real.log 2) * (Real.log γ / γ))) * Z := by rw [← add_mul]
      _ = ENNReal.ofReal ((4 / Real.log 2 + 2 * (1 + 1 / Real.log 2)) * (Real.log γ / γ)) * Z := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
  have hvSup_le :
      vSupDampENNReal (attenuatorSemigroup b) (vacuumProj b) (t • L) γ x (fun _ ↦ m₀) ≤
        ENNReal.ofReal ((4 / Real.log 2 + 2 * (1 + 1 / Real.log 2)) * (Real.log γ / γ)) * Z := by
    rw [vSupDampENNReal_def]
    exact iSup_le hterm_le
  have hmain := hdamp γ hγ1 x (fun _ ↦ m₀) (fun _ ↦ hm₀1)
  rw [effectiveZenoOp_vacuumProj b L t x] at hmain
  calc
    ENNReal.ofReal
        ‖dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b) L γ t x -
          Complex.exp ((t : ℂ) * TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) •
            (TauCeti.traceClassTraceCLM ℂ H x • vacuumState b)‖
      ≤ ENNReal.ofReal C₀ *
          vSupDampENNReal (attenuatorSemigroup b) (vacuumProj b) (t • L) γ x (fun _ ↦ m₀) := hmain
    _ ≤ ENNReal.ofReal C₀ *
          (ENNReal.ofReal ((4 / Real.log 2 + 2 * (1 + 1 / Real.log 2)) *
            (Real.log γ / γ)) * Z) := mul_le_mul_right hvSup_le _
    _ = ENNReal.ofReal (K * Real.log γ / γ) * Z := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀0]
          congr 2; dsimp [K]; ring
    _ ≤ ENNReal.ofReal (max 1 K * Real.log γ / γ) * Z := by
          gcongr; exact le_max_right 1 K

/-- Quantitative `ℝ` speed bound for the attenuator strong damping limit
(`\eqref{eq:SpeedAttDamping}`), for all `γ ≥ 2` (`0 < t`) and finite-particle four-positive
decompositions of `x` and `L(|0⟩⟨0|)`. -/
theorem norm_dampedEvolution_sub_effectiveZenoOp_attenuator_le (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) (hL : L ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ γ : ℝ, 2 ≤ γ →
        ∀ x x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : TraceClassEnd H,
          IsTraceClassPositive x₁ → IsTraceClassPositive x₂ →
          IsTraceClassPositive x₃ → IsTraceClassPositive x₄ →
          IsTraceClassPositive y₁ → IsTraceClassPositive y₂ →
          IsTraceClassPositive y₃ → IsTraceClassPositive y₄ →
          particleNumber b x₁ ≠ ⊤ → particleNumber b x₂ ≠ ⊤ →
          particleNumber b x₃ ≠ ⊤ → particleNumber b x₄ ≠ ⊤ →
          particleNumber b y₁ ≠ ⊤ → particleNumber b y₂ ≠ ⊤ →
          particleNumber b y₃ ≠ ⊤ → particleNumber b y₄ ≠ ⊤ →
          x = x₁ - x₂ + Complex.I • (x₃ - x₄) →
          L (vacuumState b) = y₁ - y₂ + Complex.I • (y₃ - y₄) →
          ‖dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b)
              L γ t x -
            Complex.exp ((t : ℂ) * TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b))) •
              (TauCeti.traceClassTraceCLM ℂ H x • vacuumState b)‖ ≤
            (C * Real.log γ / γ) *
              (((particleNumberPlusOne b x₁).toReal + (particleNumberPlusOne b x₂).toReal +
                  (particleNumberPlusOne b x₃).toReal + (particleNumberPlusOne b x₄).toReal) +
                ((particleNumberPlusOne b y₁).toReal + (particleNumberPlusOne b y₂).toReal +
                  (particleNumberPlusOne b y₃).toReal + (particleNumberPlusOne b y₄).toReal) *
                  (‖x‖ / ‖L‖)) := by
  obtain ⟨C, hC1, hb⟩ := enorm_dampedEvolution_sub_effectiveZenoOp_attenuator_le b L hL ht
  refine ⟨C, hC1, fun γ hγ x x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄
      hx₁ hx₂ hx₃ hx₄ hy₁ hy₂ hy₃ hy₄ hfx₁ hfx₂ hfx₃ hfx₄ hfy₁ hfy₂ hfy₃ hfy₄ hx hy ↦ ?_⟩
  have hplus (z : TraceClassEnd H) (hz : IsTraceClassPositive z)
      (hfz : particleNumber b z ≠ ⊤) :
      ENNReal.ofReal (particleNumberPlusOne b z).toReal = particleNumberPlusOne b z := by
    refine ENNReal.ofReal_toReal ?_
    rw [particleNumberPlusOne_eq_add_norm b hz]
    exact ENNReal.add_ne_top.2 ⟨hfz, ENNReal.ofReal_ne_top⟩
  have hle := hb γ hγ x x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ hx₁ hx₂ hx₃ hx₄ hy₁ hy₂ hy₃ hy₄ hx hy
  have hlog_nn : 0 ≤ Real.log γ := Real.log_nonneg (by linarith)
  have hpref_nn : 0 ≤ C * Real.log γ / γ :=
    div_nonneg (mul_nonneg (le_trans zero_le_one hC1) hlog_nn) (by linarith)
  rw [← hplus x₁ hx₁ hfx₁, ← hplus x₂ hx₂ hfx₂, ← hplus x₃ hx₃ hfx₃, ← hplus x₄ hx₄ hfx₄,
    ← hplus y₁ hy₁ hfy₁, ← hplus y₂ hy₂ hfy₂, ← hplus y₃ hy₃ hfy₃, ← hplus y₄ hy₄ hfy₄] at hle
  have hsum_x :
      ENNReal.ofReal (particleNumberPlusOne b x₁).toReal +
        ENNReal.ofReal (particleNumberPlusOne b x₂).toReal +
        ENNReal.ofReal (particleNumberPlusOne b x₃).toReal +
        ENNReal.ofReal (particleNumberPlusOne b x₄).toReal =
      ENNReal.ofReal ((particleNumberPlusOne b x₁).toReal +
        (particleNumberPlusOne b x₂).toReal +
        (particleNumberPlusOne b x₃).toReal +
        (particleNumberPlusOne b x₄).toReal) := by
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
  have hrew : ENNReal.ofReal (‖x‖ / ‖L‖) *
      (ENNReal.ofReal (particleNumberPlusOne b y₁).toReal +
        ENNReal.ofReal (particleNumberPlusOne b y₂).toReal +
        ENNReal.ofReal (particleNumberPlusOne b y₃).toReal +
        ENNReal.ofReal (particleNumberPlusOne b y₄).toReal) =
      ENNReal.ofReal (((particleNumberPlusOne b y₁).toReal +
        (particleNumberPlusOne b y₂).toReal +
        (particleNumberPlusOne b y₃).toReal +
        (particleNumberPlusOne b y₄).toReal) * (‖x‖ / ‖L‖)) := by
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
      mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  rw [hsum_x, hrew,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hpref_nn,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hpref_nn (by positivity))] at hle
  exact hle

end Proposition56

/-! ### Section 3: Erratum #4 disproof (`‖(Φ_η(ρ))^n - P(ρ)‖₁`) -/

section Erratum4

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact average particle number `Tr(N |α⟩⟨α|) = ‖α‖^2` of a coherent state. -/
theorem particleNumber_coherentState (b : HilbertBasis ℕ ℂ H) (α : ℂ) :
    particleNumber b (coherentState b α) = ENNReal.ofReal (‖α‖ ^ 2) := by
  rw [particleNumber_def]
  have hterm (m : ℕ) : (⟪b m, (coherentState b α).toContinuousLinearMap (b m)⟫_ℂ).re =
      Real.exp (-‖α‖ ^ 2) * ((‖α‖ ^ 2) ^ m / (m.factorial : ℝ)) := by
    rw [toContinuousLinearMap_coherentState, rankOne_apply, inner_smul_right,
      ← inner_conj_symm (coherentVec b α) (b m), Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re, inner_basis_coherentVec, norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, ← Real.exp_nat_mul,
      Nat.cast_ofNat, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm m 2, pow_mul]
    ring_nf
  have hsum : HasSum (fun m : ℕ ↦ (m : ℝ) *
      (⟪b m, (coherentState b α).toContinuousLinearMap (b m)⟫_ℂ).re) (‖α‖ ^ 2) := by
    have h1 : HasSum (fun k : ℕ ↦ (‖α‖ ^ 2 * Real.exp (-‖α‖ ^ 2)) *
        ((‖α‖ ^ 2) ^ k / (k.factorial : ℝ))) (‖α‖ ^ 2) := by
      have hexp := (Real.summable_pow_div_factorial (‖α‖ ^ 2)).hasSum
      rw [← congrFun NormedSpace.exp_eq_tsum_div (‖α‖ ^ 2), ← congrFun Real.exp_eq_exp_ℝ] at hexp
      have hmul := hexp.mul_left (‖α‖ ^ 2 * Real.exp (-‖α‖ ^ 2))
      convert hmul using 1
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hshift : HasSum (fun m : ℕ ↦ (m : ℝ) *
        (Real.exp (-‖α‖ ^ 2) * ((‖α‖ ^ 2) ^ m / (m.factorial : ℝ)))) (‖α‖ ^ 2) := by
      rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul,
        sub_zero]
      refine h1.congr_fun fun k ↦ ?_
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hk1]
      rw [pow_succ']
    exact hshift.congr_fun fun m ↦ by rw [hterm m]
  have hnonneg (m : ℕ) : 0 ≤ (m : ℝ) *
      (⟪b m, (coherentState b α).toContinuousLinearMap (b m)⟫_ℂ).re := by
    rw [hterm m]; positivity
  rw [tsum_congr fun m ↦ by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)],
    ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable, hsum.tsum_eq]

/-- Disproof of the misprinted bound `‖(Φ_η(ρ))^n - P(ρ)‖₁ ≤ 4 |η|^n Tr((N + 1) ρ)` at
`General_Bino_Formel_and_Application.tex:696` and `Zeno_Intro_Mainresults.tex:124`. On
`H₀ := lp (fun _ : ℕ ↦ ℂ) 2`, taking `ρ = |1⟩⟨1|`, `η = 1 / 2`, and `n = 10`, the `10`-th
operator power `(Φ_{1/2}(ρ))^10 = ((mulLeftCLM (Φ_{1/2} ρ).toCLM)^9)(Φ_{1/2} ρ)` equals
`|1/2⟩⟨1/2|`, whose trace distance to `P(ρ) = |0⟩⟨0|` strictly exceeds
`4 ‖η‖^10 Tr((N + 1) ρ) = 1 / 128`. -/
theorem attenuatorChannel_apply_pow_sub_vacuumProj_errata :
    let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
    let b : HilbertBasis ℕ ℂ H₀ := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H₀)
    let ρ : TraceClassEnd H₀ := coherentState b 1
    let η : ℂ := 1 / 2
    let n : ℕ := 10
    let y : TraceClassEnd H₀ := attenuatorChannel b η ρ
    let yPow : TraceClassEnd H₀ :=
      ((mulLeftCLM y.toContinuousLinearMap) ^ (n - 1)) y
    ‖η‖ < 1 ∧ IsDensityState ρ ∧ particleNumber b ρ ≠ ⊤ ∧
      yPow.toContinuousLinearMap = y.toContinuousLinearMap ^ n ∧
      4 * ‖η‖ ^ n * (particleNumberPlusOne b ρ).toReal < ‖yPow - vacuumProj b ρ‖ := by
  intro H₀ b ρ η n y yPow
  have hη : ‖η‖ < 1 := by norm_num [η]
  have hρ : IsDensityState ρ := isDensityState_coherentState b 1
  have hpart : particleNumber b ρ = 1 := by
    simpa [ρ] using particleNumber_coherentState b 1
  have hfin : particleNumber b ρ ≠ ⊤ := by rw [hpart]; exact ENNReal.one_ne_top
  have hplus_real : (particleNumberPlusOne b ρ).toReal = 2 := by
    rw [particleNumberPlusOne_eq_add_norm b (isDensityState_iff.1 hρ).1, hpart,
      hρ.norm_eq_one, ENNReal.ofReal_one, show (1 : ℝ≥0∞) + 1 = (2 : ℕ) by norm_num]
    simp
  have hy_eq : y = coherentState b η := by
    dsimp only [y, ρ]
    rw [attenuatorChannel_coherentState b hη.le, mul_one]
  have hidem_one : mulLeftCLM y.toContinuousLinearMap y = y := by
    apply TauCeti.OperatorGauge.Carrier.ext; apply ContinuousLinearMap.ext; intro v
    rw [toContinuousLinearMap_mulLeftCLM, comp_apply, hy_eq,
      toContinuousLinearMap_coherentState, rankOne_apply, rankOne_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_coherentVec]
    simp
  have hidem (k : ℕ) : ((mulLeftCLM y.toContinuousLinearMap) ^ k) y = y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hidem_one, ih]
  have hyPow_eq : yPow = coherentState b η := (hidem (n - 1)).trans hy_eq
  have hclm_pow : yPow.toContinuousLinearMap = y.toContinuousLinearMap ^ n := by
    have hclm_idem (k : ℕ) : y.toContinuousLinearMap ^ (k + 1) = y.toContinuousLinearMap := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ih]
        apply ContinuousLinearMap.ext; intro v
        rw [ContinuousLinearMap.mul_def, comp_apply, hy_eq, toContinuousLinearMap_coherentState,
          rankOne_apply, rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
          norm_coherentVec]
        simp
    rw [hyPow_eq, ← hy_eq, show n = 9 + 1 from rfl, hclm_idem 9]
  have hvac_eq : vacuumProj b ρ = vacuumState b := by
    rw [vacuumProj_apply, (isDensityState_iff.1 hρ).2, one_smul]
  have hdist_eq : ‖yPow - vacuumProj b ρ‖ = 2 * Real.sqrt (1 - Real.exp (-1 / 4)) := by
    rw [hyPow_eq, hvac_eq, coherentState_def, vacuumState_def, ← coherentVec_zero b,
      norm_traceClassRankOne_self_sub_self (norm_coherentVec b η) (norm_coherentVec b 0)]
    congr 2; congr 1
    rw [inner_coherentVec, Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat]
    congr 1
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      star_zero, mul_zero, zero_mul, sub_zero, Complex.div_ofNat_re, Complex.neg_re,
      Complex.ofReal_re]
    norm_num [η]
  have hexp_le : Real.exp (-1 / 4 : ℝ) ≤ 4 / 5 := by
    have h1 := Real.add_one_le_exp (1 / 4 : ℝ)
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (by positivity)).2 (by linarith)
  have hrhs_val : 4 * ‖η‖ ^ n * (particleNumberPlusOne b ρ).toReal = 1 / 128 := by
    rw [hplus_real]; norm_num [η, n]
  have hsqrt_gt : (1 / 128 : ℝ) < 2 * Real.sqrt (1 - Real.exp (-1 / 4)) := by
    have hsq : ((1 / 256 : ℝ)) ^ 2 < 1 - Real.exp (-1 / 4) := by linarith
    have hlt := Real.lt_sqrt_of_sq_lt hsq
    linarith
  refine ⟨hη, hρ, hfin, hclm_pow, ?_⟩
  rw [hrhs_val, hdist_eq]
  exact hsqrt_gt

end Erratum4
end Papers.arxiv_2409_06469

