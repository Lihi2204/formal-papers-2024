module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09941.RotatingResiduals

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Global $O(h^2)$ Convergence of Rotating-Frame Strang Splitting (`arXiv:2406.09941`)

Proves global second-order $O(h^2)$ multi-step convergence of `rotStrangIterate` to the exact
two-parameter rotating-frame Vlasov flow `rotVlasovFlow` on bounded time horizons `n * h ≤ T`,
together with an intended-domain non-vacuity witness on the non-constant sinusoidal electrostatic
wave field `rotWaveTestField`.

## Main declarations

- `rotStrangIterate`, `norm_rotStrangIterate_snd_le`, `norm_rotStrangIterate_sub_rotVlasovFlow_le`.
- `rotWaveTestField`, `exists_intended_domain_rotStrang_convergence_witness`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 3.3
  (`\label{num:equ:RotatingGridFlowMapsSplittings}`, lines 747–755 and 924–926).

-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_09941

/-- Multi-step rollout of `rotStrangFlow` starting from time `t₀` with step `h` after `n` steps. -/
noncomputable def rotStrangIterate (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ) :
    ℕ → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  | 0, z => z
  | n + 1, z => rotStrangFlow qm ω E (t₀ + n * h) h (rotStrangIterate qm ω E t₀ h n z)

theorem rotStrangIterate_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrangIterate qm ω E t₀ h n z = match n with
      | 0 => z
      | k + 1 => rotStrangFlow qm ω E (t₀ + k * h) h (rotStrangIterate qm ω E t₀ h k z) := by
  cases n <;> rfl

@[simp, grind =] theorem rotStrangIterate_zero (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrangIterate qm ω E t₀ h 0 z = z := rfl

@[simp, grind =] theorem rotStrangIterate_succ (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrangIterate qm ω E t₀ h (n + 1) z =
      rotStrangFlow qm ω E (t₀ + n * h) h (rotStrangIterate qm ω E t₀ h n z) := rfl

/-- Uniform velocity growth bound along `rotStrangIterate` under a globally bounded electric
field `∀ y, ‖E y‖ ≤ M₀`: `‖(rotStrangIterate ... n z₀).2‖ ≤ ‖z₀.2‖ + |qm| * M₀ * (n * |h|)`. -/
theorem norm_rotStrangIterate_snd_le (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {M₀ : ℝ} (hM₀ : ∀ y, ‖E y‖ ≤ M₀)
    (t₀ h : ℝ) (n : ℕ) (z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖(rotStrangIterate qm ω E t₀ h n z₀).2‖ ≤ ‖z₀.2‖ + |qm| * M₀ * (n * |h|) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [rotStrangIterate_succ, rotStrangFlow_snd, rotStrangMidVel_def]
    let zk := rotStrangIterate qm ω E t₀ h k z₀
    have hstep1 : ‖∫ s in (t₀ + k * h)..(t₀ + k * h + h / 2),
        cyclotronRotEquiv ω s (qm • E zk.1)‖ ≤ |qm| * M₀ * (|h| / 2) := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀ + k * h)
        (b := t₀ + k * h + h / 2) (C := |qm| * M₀)
        (f := fun s ↦ cyclotronRotEquiv ω s (qm • E zk.1)) fun _ _ ↦ by
          rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hM₀ zk.1) (abs_nonneg qm)
      simpa [abs_div] using hb
    have hstep2 : ‖∫ s in (t₀ + k * h + h / 2)..(t₀ + k * h + h),
        cyclotronRotEquiv ω s (qm • E (rotStrangMidPos qm ω E (t₀ + k * h) h zk))‖ ≤
        |qm| * M₀ * (|h| / 2) := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀ + k * h + h / 2)
        (b := t₀ + k * h + h) (C := |qm| * M₀)
        (f := fun s ↦ cyclotronRotEquiv ω s
          (qm • E (rotStrangMidPos qm ω E (t₀ + k * h) h zk))) fun _ _ ↦ by
          rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hM₀ _) (abs_nonneg qm)
      have hlen : |t₀ + k * h + h - (t₀ + k * h + h / 2)| = |h| / 2 := by
        have : t₀ + k * h + h - (t₀ + k * h + h / 2) = h / 2 := by ring
        rw [this, abs_div]; norm_num
      have hstep2' : ‖∫ s in (t₀ + k * h + h / 2)..(t₀ + k * h + h),
          cyclotronRotEquiv ω s (qm • E (rotStrangMidPos qm ω E (t₀ + k * h) h zk))‖ ≤
          |qm| * M₀ * (|h| / 2) := hb.trans_eq (by rw [hlen])
      exact hstep2'
    have hadd : ‖(zk.2 + ∫ s in (t₀ + k * h)..(t₀ + k * h + h / 2),
            cyclotronRotEquiv ω s (qm • E zk.1)) +
          ∫ s in (t₀ + k * h + h / 2)..(t₀ + k * h + h),
            cyclotronRotEquiv ω s (qm • E (rotStrangMidPos qm ω E (t₀ + k * h) h zk))‖ ≤
        ‖zk.2‖ + |qm| * M₀ * (|h| / 2) + |qm| * M₀ * (|h| / 2) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add_right hstep1 _))
        hstep2)
    have ih' : ‖zk.2‖ ≤ ‖z₀.2‖ + |qm| * M₀ * ((k : ℝ) * |h|) := ih
    calc ‖(zk.2 + ∫ s in (t₀ + k * h)..(t₀ + k * h + h / 2),
              cyclotronRotEquiv ω s (qm • E zk.1)) +
            ∫ s in (t₀ + k * h + h / 2)..(t₀ + k * h + h),
              cyclotronRotEquiv ω s (qm • E (rotStrangMidPos qm ω E (t₀ + k * h) h zk))‖
        ≤ ‖zk.2‖ + |qm| * M₀ * (|h| / 2) + |qm| * M₀ * (|h| / 2) := hadd
      _ ≤ (‖z₀.2‖ + |qm| * M₀ * ((k : ℝ) * |h|)) + |qm| * M₀ * (|h| / 2) +
            |qm| * M₀ * (|h| / 2) := by linarith
      _ = ‖z₀.2‖ + |qm| * M₀ * (((k + 1 : ℕ) : ℝ) * |h|) := by push_cast; ring

/-- **Global second-order $O(h^2)$ convergence theorem for the rotating-frame Strang splitting
propagator (lines 753–755 and 924–926)**: for any differentiable `E` with `LipschitzWith KE E`,
`LipschitzWith K₂ (fderiv ℝ E)`, and bounded field `∀ y, ‖E y‖ ≤ M₀`, there exists `C ≥ 0`
(depending only on `qm, ω, KE, K₂, M₀, ‖z₀.2‖, T`) such that for all `n : ℕ` and `h ≥ 0` with
`n * h ≤ T`,
`‖rotStrangIterate qm ω E t₀ h n z₀ - rotVlasovFlow qm ω E hE (t₀ + n * h) t₀ z₀‖ ≤ C * h^2`. -/
theorem norm_rotStrangIterate_sub_rotVlasovFlow_le (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE K₂ : ℝ≥0}
    (hEdiff : Differentiable ℝ E) (hE : LipschitzWith KE E)
    (hEf : LipschitzWith K₂ (fderiv ℝ E)) {M₀ : ℝ} (hM₀ : ∀ y, ‖E y‖ ≤ M₀)
    {T : ℝ} (hT : 0 ≤ T) (z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ∃ C ≥ 0, ∀ (t₀ : ℝ) (n : ℕ) (h : ℝ), 0 ≤ h → (n : ℝ) * h ≤ T →
      ‖rotStrangIterate qm ω E t₀ h n z₀ -
          rotVlasovFlow qm ω E hE (t₀ + n * h) t₀ z₀‖ ≤ C * h ^ 2 := by
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (E z₀.1)).trans (hM₀ z₀.1)
  let Vmax : ℝ := ‖z₀.2‖ + |qm| * M₀ * T
  let Bmax : ℝ := (Vmax + |qm| * M₀ * T) * Real.exp (max 1 (|qm| * (KE : ℝ)) * T)
  let C_Xmax : ℝ := |qm| * (M₀ + (KE : ℝ) * Bmax * T) / 2
  let C_Xbarmax : ℝ := |qm| * M₀ / 2
  let C₁₃max : ℝ := |qm| * ((K₂ : ℝ) * (Bmax ^ 2 + (Vmax + |qm| * M₀ * (T / 2)) ^ 2 / 2) +
    (KE : ℝ) * (C_Xmax + C_Xbarmax / 2) + (KE : ℝ) * Vmax * |ω| * (9 / 4))
  let C₂max : ℝ := |qm| * ((KE : ℝ) * Bmax / 2 + M₀ * |ω| * (9 / 8))
  let Cloc : ℝ := max C₁₃max C₂max
  have hVmax_nn : 0 ≤ Vmax := by positivity
  have hBmax_nn : 0 ≤ Bmax := by positivity
  have hCloc_nn : 0 ≤ Cloc := le_trans (by positivity) (le_max_right _ _)
  let L : ℝ := (physVlasovLipConst qm ω KE : ℝ)
  have hL_nn : 0 ≤ L := NNReal.coe_nonneg _
  refine ⟨T * Real.exp (L * T) * Cloc, by positivity, fun t₀ n h hh hnT ↦ ?_⟩
  have hstep_loc : ∀ k < n,
      ‖rotStrangFlow qm ω E (t₀ + k * h) h (rotStrangIterate qm ω E t₀ h k z₀) -
        rotVlasovFlow qm ω E hE (t₀ + (k + 1 : ℕ) * h) (t₀ + k * h)
          (rotStrangIterate qm ω E t₀ h k z₀)‖ ≤ Cloc * h ^ 3 := by
    intro k hk
    have hk_le : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    have hkh : (k : ℝ) * h ≤ T := (mul_le_mul_of_nonneg_right hk_le hh).trans hnT
    have hhT : h ≤ T := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_pos k |>.trans_le hk)
      nlinarith
    let zk := rotStrangIterate qm ω E t₀ h k z₀
    have hVzk : ‖zk.2‖ ≤ Vmax := by
      have h1 := norm_rotStrangIterate_snd_le qm ω E hM₀ t₀ h k z₀
      rw [abs_of_nonneg hh] at h1
      have hqmM : 0 ≤ |qm| * M₀ := mul_nonneg (abs_nonneg qm) hM₀_nn
      have hkhM : |qm| * M₀ * ((k : ℝ) * h) ≤ |qm| * M₀ * T :=
        mul_le_mul_of_nonneg_left hkh hqmM
      exact h1.trans (by dsimp only [Vmax]; linarith)
    have hBzk : rotTrajBound qm E KE zk h ≤ Bmax := by
      rw [rotTrajBound_def, abs_of_nonneg hh]
      refine mul_le_mul (add_le_add hVzk ?_) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (hM₀ zk.1) (abs_nonneg qm)) hhT hh
          (by positivity)
      · exact mul_le_mul_of_nonneg_left hhT (le_trans zero_le_one (le_max_left _ _))
    have hCzk : rotResidualConst qm ω E KE K₂ zk h ≤ Cloc := by
      rw [rotResidualConst_def]
      refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
      · rw [rotResidualR13Const_def, abs_of_nonneg hh]
        dsimp only [C₁₃max, C_Xmax, C_Xbarmax]
        have h1 : ‖E zk.1‖ ≤ M₀ := hM₀ zk.1
        have hB_nn : 0 ≤ rotTrajBound qm E KE zk h := rotTrajBound_nonneg _ _ _ _ _
        gcongr
      · rw [rotResidualR2Const_def]
        dsimp only [C₂max]
        have h1 : ‖E zk.1‖ ≤ M₀ := hM₀ zk.1
        gcongr
    have hloc := norm_rotStrangFlow_sub_rotVlasovFlow_le qm ω E hEdiff hE hEf (t₀ + k * h) h zk
    have ht_eq : t₀ + (k + 1 : ℕ) * h = (t₀ + k * h) + h := by push_cast; ring
    rw [ht_eq]
    refine hloc.trans ?_
    rw [abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_right hCzk (pow_nonneg hh 3)
  have htel : ∀ m ≤ n,
      ‖rotStrangIterate qm ω E t₀ h m z₀ - rotVlasovFlow qm ω E hE (t₀ + m * h) t₀ z₀‖ ≤
        (m : ℝ) * Real.exp (L * (m * h)) * (Cloc * h ^ 3) := by
    intro m hm
    induction m with
    | zero => simp [rotVlasovFlow_self]
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hm
      have ih' := ih (Nat.le_of_lt hk_lt)
      let t_k := t₀ + (k : ℝ) * h
      let t_k1 := t₀ + ((k + 1 : ℕ) : ℝ) * h
      let zk := rotStrangIterate qm ω E t₀ h k z₀
      have hcomp : rotVlasovFlow qm ω E hE t_k1 t₀ z₀ =
          rotVlasovFlow qm ω E hE t_k1 t_k (rotVlasovFlow qm ω E hE t_k t₀ z₀) :=
        (rotVlasovFlow_comp qm ω E hE t_k1 t_k t₀ z₀).symm
      have htri : rotStrangIterate qm ω E t₀ h (k + 1) z₀ -
            rotVlasovFlow qm ω E hE t_k1 t₀ z₀ =
          (rotStrangFlow qm ω E t_k h zk - rotVlasovFlow qm ω E hE t_k1 t_k zk) +
          (rotVlasovFlow qm ω E hE t_k1 t_k zk -
            rotVlasovFlow qm ω E hE t_k1 t_k (rotVlasovFlow qm ω E hE t_k t₀ z₀)) := by
        rw [rotStrangIterate_succ, hcomp]; abel
      rw [htri]
      have hstab := norm_rotVlasovFlow_sub_le qm ω E hE t_k1 t_k zk
        (rotVlasovFlow qm ω E hE t_k t₀ z₀)
      have hlen : |t_k1 - t_k| = h := by
        have : t_k1 - t_k = h := by dsimp [t_k1, t_k]; push_cast; ring
        rw [this, abs_of_nonneg hh]
      rw [hlen] at hstab
      have hloc_k := hstep_loc k hk_lt
      have hexp1 : 1 ≤ Real.exp (L * (((k + 1 : ℕ) : ℝ) * h)) :=
        Real.one_le_exp (mul_nonneg hL_nn (mul_nonneg (Nat.cast_nonneg _) hh))
      have h1 : ‖rotStrangFlow qm ω E t_k h zk - rotVlasovFlow qm ω E hE t_k1 t_k zk‖ ≤
          Real.exp (L * (((k + 1 : ℕ) : ℝ) * h)) * (Cloc * h ^ 3) :=
        hloc_k.trans (le_mul_of_one_le_left (mul_nonneg hCloc_nn (pow_nonneg hh 3)) hexp1)
      have h2 : ‖rotVlasovFlow qm ω E hE t_k1 t_k zk -
            rotVlasovFlow qm ω E hE t_k1 t_k (rotVlasovFlow qm ω E hE t_k t₀ z₀)‖ ≤
          (k : ℝ) * Real.exp (L * (((k + 1 : ℕ) : ℝ) * h)) * (Cloc * h ^ 3) := by
        have hmul := hstab.trans (mul_le_mul_of_nonneg_left ih' (Real.exp_pos _).le)
        have hexp_mul : Real.exp (L * h) * ((k : ℝ) * Real.exp (L * ((k : ℝ) * h)) *
              (Cloc * h ^ 3)) =
            (k : ℝ) * Real.exp (L * (((k + 1 : ℕ) : ℝ) * h)) * (Cloc * h ^ 3) := by
          have heq : L * h + L * ((k : ℝ) * h) = L * (((k + 1 : ℕ) : ℝ) * h) := by
            push_cast; ring
          rw [← heq, Real.exp_add]; ring
        exact hmul.trans_eq hexp_mul
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      push_cast; ring
  have hfin := htel n le_rfl
  calc ‖rotStrangIterate qm ω E t₀ h n z₀ - rotVlasovFlow qm ω E hE (t₀ + n * h) t₀ z₀‖
      ≤ (n : ℝ) * Real.exp (L * (n * h)) * (Cloc * h ^ 3) := hfin
    _ ≤ (n : ℝ) * Real.exp (L * T) * (Cloc * h ^ 3) := by
        gcongr
    _ = ((n : ℝ) * h) * Real.exp (L * T) * Cloc * h ^ 2 := by ring
    _ ≤ T * Real.exp (L * T) * Cloc * h ^ 2 := by
        have hexp_nn : 0 ≤ Real.exp (L * T) * Cloc * h ^ 2 := by positivity
        calc ((n : ℝ) * h) * Real.exp (L * T) * Cloc * h ^ 2
            = ((n : ℝ) * h) * (Real.exp (L * T) * Cloc * h ^ 2) := by ring
          _ ≤ T * (Real.exp (L * T) * Cloc * h ^ 2) :=
              mul_le_mul_of_nonneg_right hnT hexp_nn
          _ = T * Real.exp (L * T) * Cloc * h ^ 2 := by ring


/-! ### 4. Joint intended-domain non-vacuity witness -/

/-- Smooth non-constant bounded electrostatic wave field
`E(x) = (ε cos(k x₀), ε sin(k x₁), 0)` used for intended-domain non-vacuity verification. -/
noncomputable def rotWaveTestField (ε k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  euclidVec3 (ε * Real.cos (k * x 0)) (ε * Real.sin (k * x 1)) 0

/-- **Joint intended-domain non-vacuity witness**: for every nonzero `ε`, `k`, `ω`, `qm`, and
horizon `T ≥ 0`, the wave field `rotWaveTestField ε k` simultaneously satisfies differentiability,
global Lipschitz continuity of `E` and `fderiv ℝ E`, uniform field bound `M₀ = 2 * |ε|`, and the
global `O(h^2)` Strang convergence theorem with a strictly nonzero field gradient. -/
theorem exists_intended_domain_rotStrang_convergence_witness
    {ε k qm ω T : ℝ} (hε : ε ≠ 0) (hk : k ≠ 0) (hT : 0 ≤ T)
    (z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ∃ (KE K₂ : ℝ≥0) (M₀ C : ℝ), 0 ≤ C ∧
      Differentiable ℝ (rotWaveTestField ε k) ∧
      LipschitzWith KE (rotWaveTestField ε k) ∧
      LipschitzWith K₂ (fderiv ℝ (rotWaveTestField ε k)) ∧
      (∀ y, ‖rotWaveTestField ε k y‖ ≤ M₀) ∧
      fderiv ℝ (rotWaveTestField ε k) (euclidVec3 (Real.pi / (2 * k)) 0 0) ≠ 0 ∧
      ∀ (hE : LipschitzWith KE (rotWaveTestField ε k)) (t₀ : ℝ) (n : ℕ) (h : ℝ),
        0 ≤ h → (n : ℝ) * h ≤ T →
        ‖rotStrangIterate qm ω (rotWaveTestField ε k) t₀ h n z₀ -
            rotVlasovFlow qm ω (rotWaveTestField ε k) hE (t₀ + n * h) t₀ z₀‖ ≤ C * h ^ 2 := by
  let p (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  let df (x : EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (-ε * k * Real.sin (k * x 0)) • (p 0).smulRight (euclidVec3 1 0 0) +
    (ε * k * Real.cos (k * x 1)) • (p 1).smulRight (euclidVec3 0 1 0)
  have hhas : ∀ x, HasFDerivAt (rotWaveTestField ε k) (df x) x := fun x ↦ by
    have hx0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ k * y 0) (k • p 0) x := by
      have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) (p 0) x := (p 0).hasFDerivAt
      exact h0.const_mul k
    have hx1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ k * y 1) (k • p 1) x := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) (p 1) x := (p 1).hasFDerivAt
      exact h1.const_mul k
    have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ε * Real.cos (k * y 0))
        ((-ε * k * Real.sin (k * x 0)) • p 0) x := by
      have hd := (Real.hasDerivAt_cos (k * x 0)).comp_hasFDerivAt x hx0
      have hd2 := hd.const_mul ε
      refine hd2.congr_fderiv ?_
      ext u; simp [mul_assoc, mul_left_comm, mul_comm]
    have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ε * Real.sin (k * y 1))
        ((ε * k * Real.cos (k * x 1)) • p 1) x := by
      have hd := (Real.hasDerivAt_sin (k * x 1)).comp_hasFDerivAt x hx1
      have hd2 := hd.const_mul ε
      refine hd2.congr_fderiv ?_
      ext u; simp [mul_assoc, mul_left_comm]
    have hcomp : rotWaveTestField ε k = fun y ↦
        (ε * Real.cos (k * y 0)) • euclidVec3 1 0 0 +
        (ε * Real.sin (k * y 1)) • euclidVec3 0 1 0 := by
      funext y; ext i; fin_cases i <;> simp [rotWaveTestField]
    rw [hcomp]
    have hs0 := hc0.smul_const (euclidVec3 1 0 0)
    have hs1 := hc1.smul_const (euclidVec3 0 1 0)
    refine (hs0.add hs1).congr_fderiv ?_
    ext u i; fin_cases i <;> simp [df, ContinuousLinearMap.smulRight_apply]
  have hEdiff : Differentiable ℝ (rotWaveTestField ε k) := fun x ↦ (hhas x).differentiableAt
  have hfderiv_eq : fderiv ℝ (rotWaveTestField ε k) = df := funext fun x ↦ (hhas x).fderiv
  have hcoord_le (i : Fin 3) (u : EuclideanSpace ℝ (Fin 3)) : |u i| ≤ ‖u‖ := by
    have hsq : |u i| ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [sq_abs, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      have h0 : ‖u 0‖ ^ 2 = u 0 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have h1 : ‖u 1‖ ^ 2 = u 1 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have h2 : ‖u 2‖ ^ 2 = u 2 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [h0, h1, h2]
      fin_cases i
      · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (sq_nonneg _)) (sq_nonneg _)
      · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (sq_nonneg _) le_rfl) (sq_nonneg _)
      · exact le_add_of_nonneg_of_le (add_nonneg (sq_nonneg _) (sq_nonneg _)) le_rfl
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
  have hE : LipschitzWith (2 * ‖ε * k‖₊) (rotWaveTestField ε k) := by
    refine lipschitzWith_of_nnNorm_fderiv_le hEdiff fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm,
      hfderiv_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have hsq : ‖df x u‖ ^ 2 ≤ (2 * |ε * k| * ‖u‖) ^ 2 := by
      have hdf : df x u = euclidVec3 (-ε * k * Real.sin (k * x 0) * u 0)
          (ε * k * Real.cos (k * x 1) * u 1) 0 := by
        ext i; fin_cases i <;> simp [df, p]
      rw [hdf, norm_sq_euclidVec3]
      have hu0 : u 0 ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0), hcoord_le 0 u]
      have hu1 : u 1 ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← sq_abs (u 1)]; nlinarith [abs_nonneg (u 1), hcoord_le 1 u]
      have hsc : Real.sin (k * x 0) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hcc : Real.cos (k * x 1) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      calc (-ε * k * Real.sin (k * x 0) * u 0) ^ 2 + (ε * k * Real.cos (k * x 1) * u 1) ^ 2 + 0 ^ 2
          = (ε * k) ^ 2 * (Real.sin (k * x 0) ^ 2 * u 0 ^ 2 +
              Real.cos (k * x 1) ^ 2 * u 1 ^ 2) := by ring
        _ ≤ (ε * k) ^ 2 * (1 * ‖u‖ ^ 2 + 1 * ‖u‖ ^ 2) := by
            have h1 : Real.sin (k * x 0) ^ 2 * u 0 ^ 2 ≤ 1 * ‖u‖ ^ 2 :=
              mul_le_mul hsc hu0 (sq_nonneg _) zero_le_one
            have h2 : Real.cos (k * x 1) ^ 2 * u 1 ^ 2 ≤ 1 * ‖u‖ ^ 2 :=
              mul_le_mul hcc hu1 (sq_nonneg _) zero_le_one
            exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg _)
        _ = 2 * ((ε * k) ^ 2 * ‖u‖ ^ 2) := by ring
        _ ≤ 4 * ((ε * k) ^ 2 * ‖u‖ ^ 2) := by
            have h0 : 0 ≤ (ε * k) ^ 2 * ‖u‖ ^ 2 := by positivity
            linarith
        _ = (2 * |ε * k| * ‖u‖) ^ 2 := by
            have hek : |ε * k| ^ 2 = (ε * k) ^ 2 := sq_abs (ε * k)
            calc 4 * ((ε * k) ^ 2 * ‖u‖ ^ 2) = 4 * (|ε * k| ^ 2 * ‖u‖ ^ 2) := by rw [hek]
              _ = (2 * |ε * k| * ‖u‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by simpa [Real.norm_eq_abs] using hsq)
  have hEf : LipschitzWith (2 * ‖ε * k * k‖₊) (fderiv ℝ (rotWaveTestField ε k)) := by
    rw [hfderiv_eq]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have hdiff : (df x - df y) u = euclidVec3
        ((-ε * k) * (Real.sin (k * x 0) - Real.sin (k * y 0)) * u 0)
        ((ε * k) * (Real.cos (k * x 1) - Real.cos (k * y 1)) * u 1) 0 := by
      ext i; fin_cases i <;> simp [df, p] <;> ring
    have hs0 : |Real.sin (k * x 0) - Real.sin (k * y 0)| ≤ |k| * ‖x - y‖ := by
      calc |Real.sin (k * x 0) - Real.sin (k * y 0)|
          ≤ |k * x 0 - k * y 0| := Real.abs_sin_sub_sin_le _ _
        _ = |k| * |(x - y) 0| := by rw [← mul_sub, abs_mul]; rfl
        _ ≤ |k| * ‖x - y‖ := mul_le_mul_of_nonneg_left (hcoord_le 0 (x - y)) (abs_nonneg k)
    have hc1 : |Real.cos (k * x 1) - Real.cos (k * y 1)| ≤ |k| * ‖x - y‖ := by
      calc |Real.cos (k * x 1) - Real.cos (k * y 1)|
          ≤ |k * x 1 - k * y 1| := Real.abs_cos_sub_cos_le _ _
        _ = |k| * |(x - y) 1| := by rw [← mul_sub, abs_mul]; rfl
        _ ≤ |k| * ‖x - y‖ := mul_le_mul_of_nonneg_left (hcoord_le 1 (x - y)) (abs_nonneg k)
    have hsq : ‖(df x - df y) u‖ ^ 2 ≤ (2 * |ε * k * k| * ‖x - y‖ * ‖u‖) ^ 2 := by
      rw [hdiff, norm_sq_euclidVec3]
      have hs0sq : (Real.sin (k * x 0) - Real.sin (k * y 0)) ^ 2 ≤ (|k| * ‖x - y‖) ^ 2 := by
        rw [← sq_abs (Real.sin _ - Real.sin _)]
        nlinarith [abs_nonneg (Real.sin (k * x 0) - Real.sin (k * y 0)), hs0]
      have hc1sq : (Real.cos (k * x 1) - Real.cos (k * y 1)) ^ 2 ≤ (|k| * ‖x - y‖) ^ 2 := by
        rw [← sq_abs (Real.cos _ - Real.cos _)]
        nlinarith [abs_nonneg (Real.cos (k * x 1) - Real.cos (k * y 1)), hc1]
      have hu0 : u 0 ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0), hcoord_le 0 u]
      have hu1 : u 1 ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← sq_abs (u 1)]; nlinarith [abs_nonneg (u 1), hcoord_le 1 u]
      have h1 : ((-ε * k) * (Real.sin (k * x 0) - Real.sin (k * y 0)) * u 0) ^ 2 ≤
          (|ε * k * k| * ‖x - y‖ * ‖u‖) ^ 2 := by
        have hA : |k| ^ 2 = k ^ 2 := sq_abs k
        have hB : |ε * k * k| ^ 2 = (ε * k * k) ^ 2 := sq_abs (ε * k * k)
        calc ((-ε * k) * (Real.sin (k * x 0) - Real.sin (k * y 0)) * u 0) ^ 2
            = (ε * k) ^ 2 * (Real.sin (k * x 0) - Real.sin (k * y 0)) ^ 2 * u 0 ^ 2 := by ring
          _ ≤ (ε * k) ^ 2 * (|k| * ‖x - y‖) ^ 2 * ‖u‖ ^ 2 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hs0sq (sq_nonneg _)) hu0
                (sq_nonneg _) (by positivity)
          _ = (|ε * k * k| * ‖x - y‖ * ‖u‖) ^ 2 := by
              calc (ε * k) ^ 2 * (|k| * ‖x - y‖) ^ 2 * ‖u‖ ^ 2
                  = (ε * k) ^ 2 * (|k| ^ 2 * ‖x - y‖ ^ 2) * ‖u‖ ^ 2 := by ring
                _ = (ε * k) ^ 2 * (k ^ 2 * ‖x - y‖ ^ 2) * ‖u‖ ^ 2 := by rw [hA]
                _ = (ε * k * k) ^ 2 * ‖x - y‖ ^ 2 * ‖u‖ ^ 2 := by ring
                _ = |ε * k * k| ^ 2 * ‖x - y‖ ^ 2 * ‖u‖ ^ 2 := by rw [hB]
                _ = (|ε * k * k| * ‖x - y‖ * ‖u‖) ^ 2 := by ring
      have h2 : ((ε * k) * (Real.cos (k * x 1) - Real.cos (k * y 1)) * u 1) ^ 2 ≤
          (|ε * k * k| * ‖x - y‖ * ‖u‖) ^ 2 := by
        have hA : |k| ^ 2 = k ^ 2 := sq_abs k
        have hB : |ε * k * k| ^ 2 = (ε * k * k) ^ 2 := sq_abs (ε * k * k)
        calc ((ε * k) * (Real.cos (k * x 1) - Real.cos (k * y 1)) * u 1) ^ 2
            = (ε * k) ^ 2 * (Real.cos (k * x 1) - Real.cos (k * y 1)) ^ 2 * u 1 ^ 2 := by ring
          _ ≤ (ε * k) ^ 2 * (|k| * ‖x - y‖) ^ 2 * ‖u‖ ^ 2 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hc1sq (sq_nonneg _)) hu1
                (sq_nonneg _) (by positivity)
          _ = (|ε * k * k| * ‖x - y‖ * ‖u‖) ^ 2 := by
              calc (ε * k) ^ 2 * (|k| * ‖x - y‖) ^ 2 * ‖u‖ ^ 2
                  = (ε * k) ^ 2 * (|k| ^ 2 * ‖x - y‖ ^ 2) * ‖u‖ ^ 2 := by ring
                _ = (ε * k) ^ 2 * (k ^ 2 * ‖x - y‖ ^ 2) * ‖u‖ ^ 2 := by rw [hA]
                _ = (ε * k * k) ^ 2 * ‖x - y‖ ^ 2 * ‖u‖ ^ 2 := by ring
                _ = |ε * k * k| ^ 2 * ‖x - y‖ ^ 2 * ‖u‖ ^ 2 := by rw [hB]
                _ = (|ε * k * k| * ‖x - y‖ * ‖u‖) ^ 2 := by ring
      calc ((-ε * k) * (Real.sin (k * x 0) - Real.sin (k * y 0)) * u 0) ^ 2 +
            ((ε * k) * (Real.cos (k * x 1) - Real.cos (k * y 1)) * u 1) ^ 2 + 0 ^ 2
          ≤ (|ε * k * k| * ‖x - y‖ * ‖u‖) ^ 2 + (|ε * k * k| * ‖x - y‖ * ‖u‖) ^ 2 + 0 := by
            linarith
        _ ≤ (2 * |ε * k * k| * ‖x - y‖ * ‖u‖) ^ 2 := by
            have h0 : 0 ≤ (|ε * k * k| * ‖x - y‖ * ‖u‖) ^ 2 := by positivity
            linarith [show (2 * |ε * k * k| * ‖x - y‖ * ‖u‖) ^ 2 =
              4 * (|ε * k * k| * ‖x - y‖ * ‖u‖) ^ 2 by ring]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by simpa [mul_assoc] using hsq)
  have hM₀ : ∀ y, ‖rotWaveTestField ε k y‖ ≤ 2 * |ε| := fun y ↦ by
    have hsq : ‖rotWaveTestField ε k y‖ ^ 2 ≤ (2 * |ε|) ^ 2 := by
      rw [rotWaveTestField, norm_sq_euclidVec3]
      have h1 : (ε * Real.cos (k * y 0)) ^ 2 ≤ ε ^ 2 := by
        nlinarith [Real.cos_sq_le_one (k * y 0), sq_nonneg ε]
      have h2 : (ε * Real.sin (k * y 1)) ^ 2 ≤ ε ^ 2 := by
        nlinarith [Real.sin_sq_le_one (k * y 1), sq_nonneg ε]
      calc (ε * Real.cos (k * y 0)) ^ 2 + (ε * Real.sin (k * y 1)) ^ 2 + 0 ^ 2
          ≤ ε ^ 2 + ε ^ 2 + 0 := by linarith
        _ ≤ 4 * ε ^ 2 := by linarith [sq_nonneg ε]
        _ = (2 * |ε|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hgrad_ne : fderiv ℝ (rotWaveTestField ε k) (euclidVec3 (Real.pi / (2 * k)) 0 0) ≠ 0 := by
    intro h0
    have hev := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      L (euclidVec3 1 0 0) 0) h0
    rw [hfderiv_eq] at hev
    have hk_eq : k * (Real.pi / (2 * k)) = Real.pi / 2 := by field_simp
    simp only [df, p, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      euclidVec3_apply_zero, euclidVec3_apply_one, PiLp.add_apply, PiLp.smul_apply,
      hk_eq, Real.sin_pi_div_two, mul_one, smul_eq_mul] at hev
    have hev' : -ε * k = 0 := by
      have hproj0 : (EuclideanSpace.proj (0 : Fin 3)) (euclidVec3 1 0 0) = 1 := rfl
      have hproj1 : (EuclideanSpace.proj (1 : Fin 3)) (euclidVec3 1 0 0) = 0 := rfl
      rw [hproj0, hproj1] at hev
      simpa using hev
    exact mul_ne_zero (neg_ne_zero.mpr hε) hk hev'
  obtain ⟨C, hC_nn, hC⟩ := norm_rotStrangIterate_sub_rotVlasovFlow_le qm ω (rotWaveTestField ε k)
    hEdiff hE hEf hM₀ hT z₀
  refine ⟨2 * ‖ε * k‖₊, 2 * ‖ε * k * k‖₊, 2 * |ε|, C, hC_nn, hEdiff, hE, hEf, hM₀, hgrad_ne, ?_⟩
  intro hE' t₀ n h hh hnT
  rw [rotVlasovFlow_congr qm ω (rotWaveTestField ε k) hE' hE (t₀ + n * h) t₀ z₀]
  exact hC t₀ n h hh hnT

end Papers.arxiv_2406_09941
