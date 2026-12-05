module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Kontorovich, Xin Zhang, "On the
   Local–Global Conjecture for Combinatorial Period Lengths of Closed Billiards on the Regular
   Pentagon", arXiv:2409.10682, https://arxiv.org/abs/2409.10682, DOI:
   https://doi.org/10.1093/imrn/rnaf227. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10682.GoldenLExcursions
public import Papers.arxiv_2409_10682.PentagonBilliard

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Periods on the Regular Pentagon (`thm:0606`)

Unconditional formalization of Theorem `0606` (`thm:0606`) and Figure `fig1` realizations from
Kontorovich and Zhang, *On the Local–Global Conjecture for Combinatorial Period Lengths of Closed
Billiards on the Regular Pentagon* (`arXiv:2409.10682`, `Submit.tex:69, 172–202`): every element
`γ ∈ Γ⁺` of the Hecke-5 semigroup yields a genuine vertex-avoiding closed billiard trajectory on
`Polygon.regular 5 c r θ₀` (`r > 0`) of combinatorial period `combPeriod γ` (`2 ℓ(γ)` when
`5 ∣ combCong γ`, `10 ℓ(γ)` otherwise), asymmetric if and only if `IsAsymmetricElement γ`.

## Main declarations

* `exists_trajectory_of_mem_heckeSemigroup`, `combPeriod_mem_asymmetricPeriodSet`,
  `two_mul_combEll_mem_asymmetricPeriodSet`, `combPeriod_mem_symmetricPeriodSet`,
  `ten_mul_combEll_mem_symmetricPeriodSet`: Davis–Fuchs–Tabachnikov correspondence (`thm:0606`).
* `six_mem_asymmetricPeriodSet`, `twenty_mem_symmetricPeriodSet`,
  `eighty_mem_symmetricPeriodSet`: explicit period realizations (`fig1`).

## Source correspondence

Corresponds to `arXiv:2409.10682` (`Submit.tex`):
* Figure `fig1` (`Submit.tex:69`): `six_mem_asymmetricPeriodSet`, `twenty_mem_symmetricPeriodSet`,
  `eighty_mem_symmetricPeriodSet`.
* Theorem `0606` (`Submit.tex:193–202`): `exists_trajectory_of_mem_heckeSemigroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_10682

/-! ### Section 1: Unit directions, sheared edge parameters, and `D₅` non-alignment -/

private noncomputable def unitDir (u : E2) : E2 :=
  (‖u‖)⁻¹ • u

private lemma unitDir_smul_pos {t : ℝ} (ht : 0 < t) (u : E2) :
    unitDir (t • u) = unitDir u := by
  dsimp only [unitDir]
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]
  congr 1
  field_simp [ht.ne']

private lemma eq_of_unitDir_eq {u v : E2} (hu : u ≠ 0) (hn : ‖u‖ = ‖v‖)
    (hdir : unitDir u = unitDir v) : u = v := by
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h := congrArg (‖u‖ • ·) hdir
  dsimp only [unitDir] at h
  rw [smul_smul, ← hn, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, one_smul] at h
  exact h

private lemma unitDir_rotZ5 (k : ZMod 5) (u : E2) :
    unitDir (rotZ5 k u) = rotZ5 k (unitDir u) := by
  dsimp only [unitDir]
  rw [(rotZ5 k).norm_map, map_smul]

private lemma unitDir_wallReflectLin (e : Fin 5) (u : E2) :
    unitDir (wallReflectLin e u) = wallReflectLin e (unitDir u) := by
  dsimp only [unitDir]
  rw [(wallReflectLin e).norm_map, map_smul]

private lemma shearedEdgePoint_of_mem {e : Fin 5} {p : ℝ × ℝ}
    (hp : p ∈ ShearedPentagonEdge e) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ p = shearedEdgePoint e s := by
  have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφsub : 0 < Real.goldenRatio - 1 := by linarith
  rw [shearedPentagonEdge_def] at hp
  fin_cases e <;> rcases hp with ⟨h1, h2, h3⟩
  · refine ⟨(p.1 - 1) / (Real.goldenRatio - 1), div_pos (by linarith) hφsub,
      (div_lt_one hφsub).mpr (by linarith), ?_⟩
    rw [shearedEdgePoint_eq]; ext
    · dsimp only; rw [div_mul_cancel₀ _ hφsub.ne']; ring
    · exact h3
  · refine ⟨p.2, h1, h2, ?_⟩
    rw [shearedEdgePoint_eq]; ext
    · dsimp only; linarith
    · rfl
  · refine ⟨1 - p.1, by linarith, by linarith, ?_⟩
    rw [shearedEdgePoint_eq]; ext
    · dsimp only; ring
    · dsimp only; nlinarith
  · refine ⟨(Real.goldenRatio - p.2) / (Real.goldenRatio - 1), div_pos (by linarith) hφsub,
      (div_lt_one hφsub).mpr (by linarith), ?_⟩
    rw [shearedEdgePoint_eq]; ext
    · exact h1
    · dsimp only; rw [div_mul_cancel₀ _ hφsub.ne']; ring
  · refine ⟨p.1, h1, h2, ?_⟩
    rw [shearedEdgePoint_eq]; ext
    · rfl
    · dsimp only; linarith

private lemma rotZ5_ne_wallReflectLin {v : ℝ × ℝ} (hv1 : 0 < v.1) (hv2 : 0 < v.2) (k : ZMod 5) :
    rotZ5 k (shearedToEuclidean v) ≠ wallReflectLin 0 (shearedToEuclidean v) := by
  intro h
  set w := shearedToEuclidean v
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ : 0 < Real.goldenRatio := by linarith
  have hφ2 : Real.goldenRatio < 2 := by nlinarith [Real.goldenRatio_sq]
  have hcos1 := cos_pi_div_five_eq_goldenRatio
  have hcos2 := cos_two_pi_div_five_eq_goldenRatio
  have hsin1 := sin_pi_div_five_pos
  have hsin2 := sin_two_pi_div_five_eq
  have hw0 : w 0 = v.1 * Real.goldenRatio + v.2 * (Real.goldenRatio * (Real.goldenRatio / 2)) := by
    rw [shearedToEuclidean_apply_zero, hcos1]
  have hw1 : w 1 = v.2 * (Real.goldenRatio * Real.sin (Real.pi / 5)) :=
    shearedToEuclidean_apply_one v
  have hw0_pos : 0 < w 0 := by rw [hw0]; positivity
  have hw1_pos : 0 < w 1 := by rw [hw1]; positivity
  have h0 := congrArg (fun x : E2 ↦ x 0) h
  have h1 := congrArg (fun x : E2 ↦ x 1) h
  rw [rotZ5_apply, wallReflectLin_zero_apply] at h0 h1
  simp only [rot2D_apply_zero, rot2D_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  rcases ((by decide : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) k) with
    rfl | rfl | rfl | rfl | rfl
  · simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero,
      zero_mul, Real.cos_zero, one_mul, zero_add] at h1
    linarith
  · have hval1 : ((1 : ZMod 5).val : ℝ) = 1 := by norm_num [show (1 : ZMod 5).val = 1 by decide]
    rw [hval1, show 2 * Real.pi * 1 / 5 = 2 * Real.pi / 5 by ring, hsin2, hcos2] at h1
    have hs : 0 < Real.goldenRatio * Real.sin (Real.pi / 5) * w 0 := by positivity
    have hc : 0 < ((Real.goldenRatio - 1) / 2 + 1) * w 1 := by nlinarith
    linarith
  · have hval2 : ((2 : ZMod 5).val : ℝ) = 2 := by norm_num [show (2 : ZMod 5).val = 2 by decide]
    rw [hval2, show 2 * Real.pi * 2 / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub,
      Real.cos_pi_sub, hcos1] at h1
    have hs : 0 < Real.sin (Real.pi / 5) * w 0 := by positivity
    have hc : 0 < (1 - Real.goldenRatio / 2) * w 1 := by nlinarith
    linarith
  · have hval3 : ((3 : ZMod 5).val : ℝ) = 3 := by norm_num [show (3 : ZMod 5).val = 3 by decide]
    rw [hval3, show 2 * Real.pi * 3 / 5 = Real.pi / 5 + Real.pi by ring, Real.cos_add_pi,
      Real.sin_add_pi, hcos1] at h0
    have hphi_zero : Real.goldenRatio ^ 2 - Real.goldenRatio - 1 = 0 := by
      linarith [Real.goldenRatio_sq]
    have hsin_zero : 4 * Real.sin (Real.pi / 5) ^ 2 - 3 + Real.goldenRatio = 0 := by
      linarith [sin_pi_div_five_sq]
    have hexp : (1 + Real.goldenRatio / 2) * w 0 - Real.sin (Real.pi / 5) * w 1 =
        (1 + Real.goldenRatio / 2) * Real.goldenRatio * v.1 +
          Real.goldenRatio * (2 * Real.goldenRatio - 1) / 2 * v.2 := by
      rw [hw0, hw1]
      linear_combination (v.2 * Real.goldenRatio / 4) * hphi_zero -
        (v.2 * Real.goldenRatio / 4) * hsin_zero
    have hpos : 0 < (1 + Real.goldenRatio / 2) * Real.goldenRatio * v.1 +
        Real.goldenRatio * (2 * Real.goldenRatio - 1) / 2 * v.2 := by nlinarith
    linarith
  · have hval4 : ((4 : ZMod 5).val : ℝ) = 4 := by norm_num [show (4 : ZMod 5).val = 4 by decide]
    rw [hval4, show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub, hcos2, hsin2] at h0
    have hsin_zero : 4 * Real.sin (Real.pi / 5) ^ 2 - 3 + Real.goldenRatio = 0 := by
      linarith [sin_pi_div_five_sq]
    have hexp : (1 - (Real.goldenRatio - 1) / 2) * w 0 -
        Real.goldenRatio * Real.sin (Real.pi / 5) * w 1 =
        (1 - (Real.goldenRatio - 1) / 2) * Real.goldenRatio * v.1 := by
      rw [hw0, hw1]
      linear_combination -(v.2 * Real.goldenRatio ^ 2 / 4) * hsin_zero
    have h1sub : 0 < 1 - (Real.goldenRatio - 1) / 2 := by linarith
    have hpos : 0 < (1 - (Real.goldenRatio - 1) / 2) * Real.goldenRatio * v.1 := by positivity
    linarith

/-! ### Section 2: Vertical period-10 trajectory when `orbitVec γ 0 = 0` -/

private lemma orbitVec_one_of_zero {γ : GoldenSL} (hγ : γ ∈ heckeSemigroup)
    (h0 : orbitVec γ 0 = 0) : orbitVec γ 1 = 1 := by
  have hx := isNonnegGoldenInt_entry_of_mem_heckeSemigroup hγ 0 0
  have hy := isNonnegGoldenInt_entry_of_mem_heckeSemigroup hγ 1 1
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two, γ.2]
  rw [← orbitVec_zero, h0, zero_mul, sub_zero] at hdet
  have hre : (γ.1 0 0).re * (γ.1 1 1).re + (γ.1 0 0).im * (γ.1 1 1).im = 1 := by
    simpa [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one] using
      congrArg QuadraticAlgebra.re hdet
  have him : (γ.1 0 0).re * (γ.1 1 1).im + (γ.1 0 0).im * (γ.1 1 1).re +
      (γ.1 0 0).im * (γ.1 1 1).im = 0 := by
    simpa [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one] using
      congrArg QuadraticAlgebra.im hdet
  have hxim : (γ.1 0 0).im * (γ.1 1 1).im = 0 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hmul1 : (γ.1 0 0).re * (γ.1 1 1).re = 1 := by linarith
  have hre1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul1
  have hxre : (γ.1 0 0).re = 1 := by
    rcases hre1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · linarith [hx.1]
  have hyre : (γ.1 1 1).re = 1 := by
    rcases hre1 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · linarith [hx.1]
  have hyim : (γ.1 1 1).im = 0 := by
    rw [hxre, hyre, hxim] at him
    linarith [hx.2, hy.2]
  rw [orbitVec_one]
  exact QuadraticAlgebra.ext hyre hyim

private def vStepRot (k : ZMod 10) : ZMod 5 :=
  2 * ((k.val / 2 : ℕ) : ZMod 5)

private def vWall (k : ZMod 10) : Fin 5 :=
  if k.val % 2 = 0 then shiftEdge 0 (vStepRot k) else shiftEdge 1 (vStepRot k)

private noncomputable def vImpact (k : ZMod 10) : E2 :=
  if k.val % 2 = 0 then centRot (vStepRot k) (pentP.edgePath ℝ 0 (2 / 3))
  else centRot (vStepRot k) (pentP.edgePath ℝ 1 (1 / 3))

private lemma vStep_even :
    ∀ k : ZMod 10, k.val % 2 = 0 → (k + 1).val % 2 = 1 ∧ vStepRot (k + 1) = vStepRot k := by
  decide

private lemma vStep_odd :
    ∀ k : ZMod 10, k.val % 2 ≠ 0 →
      (k + 1).val % 2 = 0 ∧ vStepRot (k + 1) = vStepRot k + 2 := by
  decide

private lemma vWall_succ_ne : ∀ k : ZMod 10, vWall (k + 1) ≠ vWall k := by
  decide

private lemma vWall_eq_imp :
    ∀ k₁ k₂ : ZMod 10, (k₁.val % 2 = 0 ↔ k₂.val % 2 = 0) → vWall k₁ = vWall k₂ → k₁ = k₂ := by
  decide

private lemma vStep_shift_six :
    ∀ k : ZMod 10, ((k + 6).val % 2 = 0 ↔ k.val % 2 = 0) ∧ vStepRot (k + 6) = vStepRot k + 1 := by
  decide

private lemma vImpact_injective : Function.Injective vImpact := by
  intro k₁ k₂ h
  by_cases h1 : k₁.val % 2 = 0 <;> by_cases h2 : k₂.val % 2 = 0 <;>
    simp only [vImpact, h1, h2, ↓reduceIte, centRot_edgePath] at h
  · refine vWall_eq_imp k₁ k₂ (by simp [h1, h2]) ?_
    simp only [vWall, h1, h2, ↓reduceIte]
    exact (pentP_openEdge_inj (by norm_num) (by norm_num) (by norm_num) (by norm_num) h).1
  · have hs := (pentP_openEdge_inj (by norm_num) (by norm_num) (by norm_num) (by norm_num) h).2
    norm_num at hs
  · have hs := (pentP_openEdge_inj (by norm_num) (by norm_num) (by norm_num) (by norm_num) h).2
    norm_num at hs
  · refine vWall_eq_imp k₁ k₂ (by simp [h1, h2]) ?_
    simp only [vWall, h1, h2, ↓reduceIte]
    exact (pentP_openEdge_inj (by norm_num) (by norm_num) (by norm_num) (by norm_num) h).1

private lemma vImpact_diff (k : ZMod 10) :
    let w0 := shearedToEuclidean (0, 1)
    (k.val % 2 = 0 → vImpact (k + 1) - vImpact k = (1 / 3 : ℝ) • rotZ5 (vStepRot k) w0) ∧
    (k.val % 2 ≠ 0 → vImpact (k + 1) - vImpact k =
      (2 / 3 : ℝ) • wallReflectLin (shiftEdge 1 (vStepRot k)) (rotZ5 (vStepRot k) w0)) := by
  dsimp only
  constructor
  · intro hk
    obtain ⟨h1, hr⟩ := vStep_even k hk
    have hne : (k + 1).val % 2 ≠ 0 := by omega
    simp only [vImpact, hk, hne, ↓reduceIte, hr, ← shearedToEuclidean_shearedEdgePoint,
      centRot_sub, ← map_sub]
    have hseg : shearedEdgePoint 1 (1 / 3) - shearedEdgePoint 0 (2 / 3) =
        (1 / 3 : ℝ) • ((0, 1) : ℝ × ℝ) := by
      rw [shearedEdgePoint_eq, shearedEdgePoint_eq]
      ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    rw [hseg, map_smul, map_smul]
  · intro hk
    obtain ⟨h0, hr⟩ := vStep_odd k hk
    simp only [vImpact, hk, h0, ↓reduceIte, hr]
    have hline : shearedEdgePoint 0 (2 / 3) + (0, 1) =
        shearedEdgePoint 1 (1 / 3) + (2 / 3 : ℝ) • ((0, 1) : ℝ × ℝ) := by
      rw [shearedEdgePoint_eq, shearedEdgePoint_eq]
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    exact folding_segment_sub (wallReflect_folding_EG (2 / 3)) hline

private noncomputable def verticalSymTrajectory : ClosedBilliardTrajectory pentP where
  period := 10
  period_pos := by decide
  wall := vWall
  impact := vImpact
  impact_mem_openEdge k := by
    by_cases hk : k.val % 2 = 0
    · exact ⟨2 / 3, by norm_num, by norm_num, by simp [vImpact, vWall, hk, centRot_edgePath]⟩
    · exact ⟨1 / 3, by norm_num, by norm_num, by simp [vImpact, vWall, hk, centRot_edgePath]⟩
  wall_succ_ne := vWall_succ_ne
  impact_succ_ne k := fun heq ↦ by
    have hk1 : k + 1 = k := vImpact_injective heq
    have h1 : (1 : ZMod 10) = 0 := by linear_combination hk1
    exact (by decide : (1 : ZMod 10) ≠ 0) h1
  reflection_law k := by
    dsimp only
    change unitDir (vImpact (k + 2) - vImpact (k + 1)) =
      wallReflectLin (vWall (k + 1)) (unitDir (vImpact (k + 1) - vImpact k))
    have hk2 : k + 2 = (k + 1) + 1 := by ring
    rw [hk2]
    by_cases hk : k.val % 2 = 0
    · obtain ⟨h1, hr1⟩ := vStep_even k hk
      have hne : (k + 1).val % 2 ≠ 0 := by omega
      rw [(vImpact_diff k).1 hk, (vImpact_diff (k + 1)).2 hne]
      simp only [vWall, hne, ↓reduceIte, hr1, unitDir_smul_pos (by norm_num : (0 : ℝ) < 2 / 3),
        unitDir_smul_pos (by norm_num : (0 : ℝ) < 1 / 3), unitDir_wallReflectLin]
    · obtain ⟨h0, hr1⟩ := vStep_odd k hk
      rw [(vImpact_diff k).2 hk, (vImpact_diff (k + 1)).1 h0]
      simp only [vWall, h0, ↓reduceIte, hr1, unitDir_smul_pos (by norm_num : (0 : ℝ) < 1 / 3),
        unitDir_smul_pos (by norm_num : (0 : ℝ) < 2 / 3), unitDir_wallReflectLin,
        unitDir_rotZ5]
      exact (folding_next_reflection (e₁ := 1) (e₂ := 0) (k := 2) (r := vStepRot k) (by decide)
        _).symm
  minimal_period d hd0 hd10 := by
    refine ⟨0, Or.inl (fun heq ↦ ?_)⟩
    have hd : (d : ZMod 10) = 0 := by
      have := vImpact_injective heq
      rwa [zero_add] at this
    exact Nat.not_lt.mpr (Nat.le_of_dvd hd0 ((ZMod.natCast_eq_zero_iff d 10).mp hd)) hd10

private lemma verticalSymTrajectory_isSymmetric : verticalSymTrajectory.IsSymmetric := by
  change ∃ s : ZMod 10, ∀ k : ZMod 10,
    pentCenter + rot2D (2 * Real.pi / 5) (vImpact k - pentCenter) = vImpact (k + s)
  refine ⟨(6 : ZMod 10), fun k : ZMod 10 ↦ ?_⟩
  rw [← centRot_one]
  obtain ⟨hp, hr⟩ := vStep_shift_six k
  by_cases hk : k.val % 2 = 0
  · have hk6 : (k + 6).val % 2 = 0 := hp.mpr hk
    simp only [vImpact, hk, hk6, ↓reduceIte, hr, ← centRot_add]
    rw [add_comm (1 : ZMod 5) (vStepRot k)]
  · have hk6 : (k + 6).val % 2 ≠ 0 := fun h ↦ hk (hp.mp h)
    simp only [vImpact, hk, hk6, ↓reduceIte, hr, ← centRot_add]
    rw [add_comm (1 : ZMod 5) (vStepRot k)]

/-! ### Section 3: Excursion-induced billiard trajectories when `orbitVec γ 0 ≠ 0` -/

private def exStepRot {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ) (k : Fin ℓ) :
    ZMod 5 :=
  2 * (((ex.exitEdge k).val : ZMod 5) - ((ex.entryEdge (cycNext ex.len_pos k)).val : ZMod 5))

private def exTotalRot {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ) : ZMod 5 :=
  ∑ k : Fin ℓ, exStepRot ex k

private def exMult {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ) : ℕ :=
  if exTotalRot ex = 0 then 1 else 5

private lemma exMult_pos {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ) :
    0 < exMult ex := by
  dsimp only [exMult]; split_ifs <;> decide

private def exPeriod {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ) : ℕ :=
  2 * (exMult ex * ℓ)

private lemma exPeriod_pos {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ) :
    0 < exPeriod ex := by
  have h1 := exMult_pos ex
  have h2 := ex.len_pos
  dsimp only [exPeriod]; positivity

private lemma exTotalRot_eq_intCast {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    {c : ℤ} (hc : 2 * (∑ k : Fin ℓ, ((ex.exitEdge k : ℤ) - (ex.entryEdge k : ℤ))) ≡ c [ZMOD 5]) :
    exTotalRot ex = (c : ZMod 5) := by
  have hcz : (c : ZMod 5) =
      ((2 * ∑ k : Fin ℓ, ((ex.exitEdge k : ℤ) - (ex.entryEdge k : ℤ)) : ℤ) : ZMod 5) :=
    (ZMod.intCast_eq_intCast_iff _ _ 5).mpr hc.symm
  have hcyc : (∑ k : Fin ℓ, ((ex.entryEdge (cycNext ex.len_pos k) : ℕ) : ZMod 5)) =
      ∑ k : Fin ℓ, ((ex.entryEdge k : ℕ) : ZMod 5) :=
    Equiv.sum_comp (Equiv.ofBijective _ (cycNext_bijective ex.len_pos))
      (fun k ↦ ((ex.entryEdge k : ℕ) : ZMod 5))
  rw [hcz]
  dsimp only [exTotalRot, exStepRot]
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_sub, Int.cast_natCast,
    Finset.sum_sub_distrib, ← hcyc, ← Finset.mul_sum]

private def exPrefixStep {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ) : ℕ → ZMod 5
  | 0 => 0
  | t + 1 => exPrefixStep ex t + exStepRot ex ⟨t % ℓ, Nat.mod_lt _ ex.len_pos⟩

private lemma exPrefixStep_add {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ) (t n : ℕ) :
    exPrefixStep ex (t + n) =
      exPrefixStep ex t + ∑ j : Fin n, exStepRot ex ⟨(t + j.1) % ℓ, Nat.mod_lt _ ex.len_pos⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, exPrefixStep, ih, Fin.sum_univ_castSucc, add_assoc]
    rfl

private lemma exPrefixStep_add_len {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ) (t : ℕ) :
    exPrefixStep ex (t + ℓ) = exPrefixStep ex t + exTotalRot ex := by
  rw [exPrefixStep_add]
  congr 1
  let f : Fin ℓ → Fin ℓ := fun j ↦ ⟨(t + j.1) % ℓ, Nat.mod_lt _ ex.len_pos⟩
  have hinj : Function.Injective f := fun j₁ j₂ h ↦ by
    have hm : (t + j₁.1) % ℓ = (t + j₂.1) % ℓ := congrArg Fin.val h
    have hmod : j₁.1 ≡ j₂.1 [MOD ℓ] := Nat.ModEq.add_left_cancel' t hm
    rw [Nat.ModEq, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
    exact Fin.ext hmod
  exact Equiv.sum_comp (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)) (exStepRot ex)

private lemma exPrefixStep_add_mul_len {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (t b : ℕ) :
    exPrefixStep ex (t + b * ℓ) = exPrefixStep ex t + (b : ZMod 5) * exTotalRot ex := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, ← add_assoc, exPrefixStep_add_len, ih, Nat.cast_succ, add_mul, one_mul,
      add_assoc]

private lemma exPrefixStep_add_period {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (t : ℕ) : exPrefixStep ex (t + exMult ex * ℓ) = exPrefixStep ex t := by
  rw [exPrefixStep_add_mul_len]
  by_cases ht : exTotalRot ex = 0
  · simp [exMult, ht]
  · simp [exMult, ht, show (5 : ZMod 5) = 0 by decide]

private lemma exPrefixStep_mod_period {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (t : ℕ) : exPrefixStep ex (t % (exMult ex * ℓ)) = exPrefixStep ex t := by
  have hmul : ∀ c : ℕ, exPrefixStep ex (t % (exMult ex * ℓ) + c * (exMult ex * ℓ)) =
      exPrefixStep ex (t % (exMult ex * ℓ)) := fun c ↦ by
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.succ_mul, ← add_assoc, exPrefixStep_add_period, ih]
  conv_rhs => rw [← Nat.mod_add_div t (exMult ex * ℓ)]
  rw [Nat.mul_comm (exMult ex * ℓ) (t / (exMult ex * ℓ))]
  exact (hmul (t / (exMult ex * ℓ))).symm

private def exRot {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (n : ZMod (exPeriod ex)) : ZMod 5 :=
  exPrefixStep ex (n.val / 2)

private def exIdx {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (n : ZMod (exPeriod ex)) : Fin ℓ :=
  ⟨(n.val / 2) % ℓ, Nat.mod_lt _ ex.len_pos⟩

private def exWall {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (n : ZMod (exPeriod ex)) : Fin 5 :=
  if n.val % 2 = 0 then shiftEdge (ex.entryEdge (exIdx ex n)) (exRot ex n)
  else shiftEdge (ex.exitEdge (exIdx ex n)) (exRot ex n)

private noncomputable def exImpact {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (n : ZMod (exPeriod ex)) : E2 :=
  if n.val % 2 = 0 then centRot (exRot ex n) (shearedToEuclidean (ex.entryPt (exIdx ex n)))
  else centRot (exRot ex n) (shearedToEuclidean (ex.exitPt (exIdx ex n)))

private lemma ex_succ_even {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (n : ZMod (exPeriod ex)) (hn : n.val % 2 = 0) :
    (n + 1).val % 2 = 1 ∧ exRot ex (n + 1) = exRot ex n ∧ exIdx ex (n + 1) = exIdx ex n := by
  have : NeZero (exPeriod ex) := ⟨(exPeriod_pos ex).ne'⟩
  have hm : 0 < exMult ex * ℓ := Nat.mul_pos (exMult_pos ex) ex.len_pos
  have h1lt : 1 < exPeriod ex := by dsimp only [exPeriod]; omega
  have heqP : exPeriod ex = 2 * (exMult ex * ℓ) := rfl
  have hnlt : n.val < exPeriod ex := ZMod.val_lt n
  have hlt : n.val + 1 < exPeriod ex := by omega
  have hval : (n + 1).val = n.val + 1 := by
    have h1v : (1 : ZMod (exPeriod ex)).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt h1lt]
    rw [ZMod.val_add, h1v, Nat.mod_eq_of_lt hlt]
  refine ⟨by omega, ?_, ?_⟩
  · dsimp only [exRot]; rw [hval, show (n.val + 1) / 2 = n.val / 2 by omega]
  · exact Fin.ext (by dsimp only [exIdx]; rw [hval, show (n.val + 1) / 2 = n.val / 2 by omega])

private lemma ex_succ_odd {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (n : ZMod (exPeriod ex)) (hn : n.val % 2 ≠ 0) :
    (n + 1).val % 2 = 0 ∧ exRot ex (n + 1) = exRot ex n + exStepRot ex (exIdx ex n) ∧
      exIdx ex (n + 1) = cycNext ex.len_pos (exIdx ex n) := by
  have : NeZero (exPeriod ex) := ⟨(exPeriod_pos ex).ne'⟩
  have hm : 0 < exMult ex * ℓ := Nat.mul_pos (exMult_pos ex) ex.len_pos
  have h1lt : 1 < exPeriod ex := by dsimp only [exPeriod]; omega
  have h1v : (1 : ZMod (exPeriod ex)).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt h1lt]
  have hlt : n.val < 2 * (exMult ex * ℓ) := ZMod.val_lt n
  have hadd : (n + 1).val = (n.val + 1) % (2 * (exMult ex * ℓ)) := by
    rw [ZMod.val_add, h1v]; rfl
  rcases lt_or_eq_of_le (Nat.add_one_le_iff.mpr hlt) with hlt1 | heq1
  · have hval : (n + 1).val = n.val + 1 := by rw [hadd, Nat.mod_eq_of_lt hlt1]
    have hq : (n.val + 1) / 2 = n.val / 2 + 1 := by omega
    refine ⟨by omega, ?_, Fin.ext ?_⟩
    · dsimp only [exRot]; rw [hval, hq, exPrefixStep]; rfl
    · rw [cycNext_def]; dsimp only [exIdx]; rw [hval, hq, Nat.mod_add_mod]
  · have hval : (n + 1).val = 0 := by rw [hadd, heq1, Nat.mod_self]
    have hq : n.val / 2 + 1 = exMult ex * ℓ := by omega
    have h0 : exPrefixStep ex (n.val / 2) + exStepRot ex (exIdx ex n) = 0 := by
      have h0' : exPrefixStep ex (n.val / 2 + 1) = 0 := by
        rw [hq, show exMult ex * ℓ = 0 + exMult ex * ℓ by omega, exPrefixStep_add_period]; rfl
      simpa [exPrefixStep, exIdx] using h0'
    refine ⟨by omega, ?_, Fin.ext ?_⟩
    · dsimp only [exRot]; rw [hval, Nat.zero_div, h0]; rfl
    · rw [cycNext_def]; dsimp only [exIdx]; rw [hval, Nat.zero_div, Nat.zero_mod]
      have hdvd : ((n.val / 2) % ℓ + 1) % ℓ = (exMult ex * ℓ) % ℓ := by
        rw [Nat.mod_add_mod, hq]
      rw [hdvd, Nat.mul_mod_left]

private lemma ex_shift_even {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (n : ZMod (exPeriod ex)) (d : ℕ) :
    ((n + ((2 * d : ℕ) : ZMod (exPeriod ex))).val % 2 = 0 ↔ n.val % 2 = 0) ∧
    (n + ((2 * d : ℕ) : ZMod (exPeriod ex))).val / 2 = (n.val / 2 + d) % (exMult ex * ℓ) := by
  have : NeZero (exPeriod ex) := ⟨(exPeriod_pos ex).ne'⟩
  have hm_pos : 0 < exMult ex * ℓ := Nat.mul_pos (exMult_pos ex) ex.len_pos
  have hval : (n + ((2 * d : ℕ) : ZMod (exPeriod ex))).val =
      (n.val + 2 * d) % (2 * (exMult ex * ℓ)) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]; rfl
  have hmod2 : (n + ((2 * d : ℕ) : ZMod (exPeriod ex))).val % 2 = (n.val + 2 * d) % 2 := by
    rw [hval, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
  refine ⟨by rw [hmod2, Nat.add_mul_mod_self_left], ?_⟩
  rw [hval]
  set M := exMult ex * ℓ
  have hdecomp : n.val + 2 * d =
      (n.val % 2 + 2 * ((n.val / 2 + d) % M)) + (2 * M) * ((n.val / 2 + d) / M) := by
    have hm := Nat.mod_add_div (n.val / 2 + d) M
    have hn := Nat.mod_add_div n.val 2
    calc
      n.val + 2 * d = (n.val % 2 + 2 * (n.val / 2)) + 2 * d := by rw [hn]
      _ = n.val % 2 + 2 * (n.val / 2 + d) := by ring
      _ = n.val % 2 + 2 * ((n.val / 2 + d) % M + M * ((n.val / 2 + d) / M)) := by rw [hm]
      _ = (n.val % 2 + 2 * ((n.val / 2 + d) % M)) + (2 * M) * ((n.val / 2 + d) / M) := by ring
  have hlt : n.val % 2 + 2 * ((n.val / 2 + d) % M) < 2 * M := by
    have h1 : n.val % 2 < 2 := Nat.mod_lt _ (by decide)
    have h2 : (n.val / 2 + d) % M < M := Nat.mod_lt _ hm_pos
    omega
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  omega

private lemma ex_shift_even_rot_idx {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (n : ZMod (exPeriod ex)) (d : ℕ) :
    exRot ex (n + ((2 * d : ℕ) : ZMod (exPeriod ex))) = exPrefixStep ex (n.val / 2 + d) ∧
    exIdx ex (n + ((2 * d : ℕ) : ZMod (exPeriod ex))) =
      ⟨(n.val / 2 + d) % ℓ, Nat.mod_lt _ ex.len_pos⟩ := by
  have hdiv := (ex_shift_even ex n d).2
  refine ⟨?_, Fin.ext ?_⟩
  · dsimp only [exRot]; rw [hdiv, exPrefixStep_mod_period]
  · dsimp only [exIdx]; rw [hdiv, Nat.mod_mod_of_dvd _ (dvd_mul_left ℓ (exMult ex))]

private lemma exStep_wall_ne {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (hclass : ∀ k, (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 3) ∨
      (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4) ∨
      (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 0) ∨
      (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4))
    (k : Fin ℓ) (r : ZMod 5) :
    shiftEdge (ex.entryEdge (cycNext ex.len_pos k)) (r + exStepRot ex k) ≠
      shiftEdge (ex.exitEdge k) r := by
  dsimp only [exStepRot]
  rcases hclass k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
    fin_cases r <;> decide

private lemma exStep_folding_diff {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (hclass : ∀ k, (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 3) ∨
      (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4) ∨
      (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 0) ∨
      (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4))
    (k : Fin ℓ) (r : ZMod 5) :
    centRot (r + exStepRot ex k) (shearedToEuclidean (ex.entryPt (cycNext ex.len_pos k))) -
        centRot r (shearedToEuclidean (ex.exitPt k)) =
      ex.timeL k •
        wallReflectLin (shiftEdge (ex.exitEdge k) r) (rotZ5 r (shearedToEuclidean v)) := by
  obtain ⟨s₁, _, _, hs₁⟩ := shearedEdgePoint_of_mem (ex.exitPt_mem k)
  obtain ⟨s₂, _, _, hs₂⟩ := shearedEdgePoint_of_mem (ex.entryPt_mem (cycNext ex.len_pos k))
  have hstepL := ex.stepL k
  rw [hs₁, hs₂] at hstepL
  simp only [hs₁, hs₂, shearedToEuclidean_shearedEdgePoint]
  dsimp only [exStepRot]
  rcases hclass k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hstepL ⊢
    rw [show (2 * (((2 : Fin 5).val : ZMod 5) - ((3 : Fin 5).val : ZMod 5)) : ZMod 5) = -2 by
      decide]
    have hline : shearedEdgePoint 3 s₂ + (1, 0) = shearedEdgePoint 2 s₁ + ex.timeL k • v := by
      have hfst := congrArg Prod.fst hstepL; have hsnd := congrArg Prod.snd hstepL
      simp only [shearedPLShift_def] at hfst hsnd
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> linarith
    exact folding_segment_sub (wallReflect_folding_EF s₂) hline
  · rw [h1, h2] at hstepL ⊢
    rw [show (2 * (((1 : Fin 5).val : ZMod 5) - ((4 : Fin 5).val : ZMod 5)) : ZMod 5) = -1 by
      decide]
    have hline : shearedEdgePoint 4 s₂ + (Real.goldenRatio, 0) =
        shearedEdgePoint 1 s₁ + ex.timeL k • v := by
      have hfst := congrArg Prod.fst hstepL; have hsnd := congrArg Prod.snd hstepL
      simp only [shearedPLShift_def] at hfst hsnd
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> linarith
    exact folding_segment_sub (wallReflect_folding_DG s₂) hline
  · rw [h1, h2] at hstepL ⊢
    rw [show (2 * (((1 : Fin 5).val : ZMod 5) - ((0 : Fin 5).val : ZMod 5)) : ZMod 5) = 2 by
      decide]
    have hline : shearedEdgePoint 0 s₂ + (0, 1) = shearedEdgePoint 1 s₁ + ex.timeL k • v := by
      have hfst := congrArg Prod.fst hstepL; have hsnd := congrArg Prod.snd hstepL
      simp only [shearedPLShift_def] at hfst hsnd
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> linarith
    exact folding_segment_sub (wallReflect_folding_EG s₂) hline
  · rw [h1, h2] at hstepL ⊢
    rw [show (2 * (((2 : Fin 5).val : ZMod 5) - ((4 : Fin 5).val : ZMod 5)) : ZMod 5) = 1 by
      decide]
    have hline : shearedEdgePoint 4 s₂ + (0, Real.goldenRatio) =
        shearedEdgePoint 2 s₁ + ex.timeL k • v := by
      have hfst := congrArg Prod.fst hstepL; have hsnd := congrArg Prod.snd hstepL
      simp only [shearedPLShift_def] at hfst hsnd
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> linarith
    exact folding_segment_sub (wallReflect_folding_AF s₂) hline

private lemma exImpact_diff {v : ℝ × ℝ} {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (hclass : ∀ k, (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 3) ∨
      (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4) ∨
      (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 0) ∨
      (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4))
    (n : ZMod (exPeriod ex)) :
    (n.val % 2 = 0 → exImpact ex (n + 1) - exImpact ex n =
      ex.timeR (exIdx ex n) • rotZ5 (exRot ex n) (shearedToEuclidean v)) ∧
    (n.val % 2 ≠ 0 → exImpact ex (n + 1) - exImpact ex n =
      ex.timeL (exIdx ex n) •
        wallReflectLin (shiftEdge (ex.exitEdge (exIdx ex n)) (exRot ex n))
          (rotZ5 (exRot ex n) (shearedToEuclidean v))) := by
  constructor
  · intro hn
    obtain ⟨h1, hr, hi⟩ := ex_succ_even ex n hn
    have hne : (n + 1).val % 2 ≠ 0 := by omega
    simp only [exImpact, hn, hne, ↓reduceIte, hr, hi, centRot_sub, ← map_sub]
    have hseg : ex.exitPt (exIdx ex n) - ex.entryPt (exIdx ex n) = ex.timeR (exIdx ex n) • v := by
      have hR := ex.stepR (exIdx ex n)
      ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> linarith [congrArg Prod.fst hR, congrArg Prod.snd hR]
    rw [hseg, map_smul, map_smul]
  · intro hn
    obtain ⟨h0, hr, hi⟩ := ex_succ_odd ex n hn
    simp only [exImpact, hn, h0, ↓reduceIte, hr, hi]
    exact exStep_folding_diff ex hclass (exIdx ex n) (exRot ex n)

private lemma shearedToEuclidean_ne_zero {v : ℝ × ℝ} (hv2 : 0 < v.2) :
    shearedToEuclidean v ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x : E2 ↦ x 1) h0
  rw [shearedToEuclidean_apply_one] at h1
  have hφ : 0 < Real.goldenRatio := lt_trans zero_lt_one Real.one_lt_goldenRatio
  have hsin := sin_pi_div_five_pos
  have hpos : 0 < v.2 * (Real.goldenRatio * Real.sin (Real.pi / 5)) := by positivity
  simp only [PiLp.zero_apply] at h1
  linarith

private lemma cos_rotZ5_ne_one {δ : ZMod 5} (hδ0 : δ ≠ 0) :
    Real.cos (2 * Real.pi * (δ.val : ℝ) / 5) ≠ 1 := by
  have hlt2 : Real.goldenRatio < 2 := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  rcases ((by decide : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) δ) with
    rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hδ0
  · rw [show (1 : ZMod 5).val = 1 by decide, Nat.cast_one, mul_one,
      cos_two_pi_div_five_eq_goldenRatio]; linarith
  · rw [show (2 : ZMod 5).val = 2 by decide, Nat.cast_ofNat,
      show 2 * Real.pi * 2 / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
      cos_pi_div_five_eq_goldenRatio]; linarith [Real.one_lt_goldenRatio]
  · rw [show (3 : ZMod 5).val = 3 by decide, Nat.cast_ofNat,
      show 2 * Real.pi * 3 / 5 = Real.pi / 5 + Real.pi by ring, Real.cos_add_pi,
      cos_pi_div_five_eq_goldenRatio]; linarith [Real.one_lt_goldenRatio]
  · rw [show (4 : ZMod 5).val = 4 by decide, Nat.cast_ofNat,
      show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring,
      Real.cos_two_pi_sub, cos_two_pi_div_five_eq_goldenRatio]; linarith

private noncomputable def excursionTrajectory {v : ℝ × ℝ} (hv1 : 0 < v.1) (hv2 : 0 < v.2)
    {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (hclass : ∀ k, (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 3) ∨
      (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4) ∨
      (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 0) ∨
      (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4)) :
    ClosedBilliardTrajectory pentP where
  period := exPeriod ex
  period_pos := exPeriod_pos ex
  wall := exWall ex
  impact := exImpact ex
  impact_mem_openEdge n := by
    by_cases hn : n.val % 2 = 0
    · obtain ⟨s, hs0, hs1, hpt⟩ := shearedEdgePoint_of_mem (ex.entryPt_mem (exIdx ex n))
      refine ⟨s, hs0, hs1, ?_⟩
      simp only [exImpact, exWall, hn, ↓reduceIte, hpt, shearedToEuclidean_shearedEdgePoint,
        centRot_edgePath]
    · obtain ⟨s, hs0, hs1, hpt⟩ := shearedEdgePoint_of_mem (ex.exitPt_mem (exIdx ex n))
      refine ⟨s, hs0, hs1, ?_⟩
      simp only [exImpact, exWall, hn, ↓reduceIte, hpt, shearedToEuclidean_shearedEdgePoint,
        centRot_edgePath]
  wall_succ_ne n := by
    by_cases hn : n.val % 2 = 0
    · obtain ⟨h1, hr, hi⟩ := ex_succ_even ex n hn
      have hne : (n + 1).val % 2 ≠ 0 := by omega
      simp only [exWall, hn, hne, ↓reduceIte, hr, hi]
      intro heq
      have hmem1 := ex.exitEdge_mem (exIdx ex n)
      have hmem2 := ex.entryEdge_mem (exIdx ex n)
      have hEdge : ex.exitEdge (exIdx ex n) = ex.entryEdge (exIdx ex n) :=
        shiftEdge_injective (exRot ex n) heq
      rcases hmem1 with h | h <;> rcases hmem2 with h' | h' | h' <;> omega
    · obtain ⟨h0, hr, hi⟩ := ex_succ_odd ex n hn
      simp only [exWall, hn, h0, ↓reduceIte, hr, hi]
      exact exStep_wall_ne ex hclass (exIdx ex n) (exRot ex n)
  impact_succ_ne n := by
    have hw0 := shearedToEuclidean_ne_zero hv2
    intro heq
    have hsub : exImpact ex (n + 1) - exImpact ex n = 0 := sub_eq_zero.mpr heq
    by_cases hn : n.val % 2 = 0
    · rw [(exImpact_diff ex hclass n).1 hn, smul_eq_zero] at hsub
      rcases hsub with ht | hrot
      · exact (ex.timeR_pos (exIdx ex n)).ne' ht
      · exact hw0 ((rotZ5 (exRot ex n)).injective (hrot.trans (map_zero _).symm))
    · rw [(exImpact_diff ex hclass n).2 hn, smul_eq_zero] at hsub
      rcases hsub with ht | hrefl
      · exact (ex.timeL_pos (exIdx ex n)).ne' ht
      · have hrot := (wallReflectLin (shiftEdge (ex.exitEdge (exIdx ex n)) (exRot ex n))).injective
          (hrefl.trans (map_zero _).symm)
        exact hw0 ((rotZ5 (exRot ex n)).injective (hrot.trans (map_zero _).symm))
  reflection_law n := by
    dsimp only
    change unitDir (exImpact ex (n + 2) - exImpact ex (n + 1)) =
      wallReflectLin (exWall ex (n + 1)) (unitDir (exImpact ex (n + 1) - exImpact ex n))
    have hn2 : n + 2 = (n + 1) + 1 := by ring
    rw [hn2]
    by_cases hn : n.val % 2 = 0
    · obtain ⟨h1, hr, hi⟩ := ex_succ_even ex n hn
      have hne : (n + 1).val % 2 ≠ 0 := by omega
      rw [(exImpact_diff ex hclass n).1 hn, (exImpact_diff ex hclass (n + 1)).2 hne, hr, hi]
      simp only [exWall, hne, ↓reduceIte, hr, hi,
        unitDir_smul_pos (ex.timeR_pos (exIdx ex n)),
        unitDir_smul_pos (ex.timeL_pos (exIdx ex n)), unitDir_wallReflectLin]
    · obtain ⟨h0, hr, hi⟩ := ex_succ_odd ex n hn
      rw [(exImpact_diff ex hclass n).2 hn, (exImpact_diff ex hclass (n + 1)).1 h0, hr, hi]
      simp only [exWall, h0, ↓reduceIte, hr, hi,
        unitDir_smul_pos (ex.timeL_pos (exIdx ex n)),
        unitDir_smul_pos (ex.timeR_pos (cycNext ex.len_pos (exIdx ex n))),
        unitDir_wallReflectLin, unitDir_rotZ5]
      exact (folding_next_reflection (e₁ := ex.exitEdge (exIdx ex n))
        (e₂ := ex.entryEdge (cycNext ex.len_pos (exIdx ex n)))
        (k := exStepRot ex (exIdx ex n)) (r := exRot ex n) rfl _).symm
  minimal_period d hd0 hdN := by
    by_contra hall
    push Not at hall
    have : NeZero (exPeriod ex) := ⟨(exPeriod_pos ex).ne'⟩
    set w := shearedToEuclidean v
    have hw0 : w ≠ 0 := shearedToEuclidean_ne_zero hv2
    rcases Nat.even_or_odd d with ⟨d', rfl⟩ | ⟨d', rfl⟩
    · have hd'0 : 0 < d' := by omega
      have hd'lt : d' < exMult ex * ℓ := by dsimp only [exPeriod] at hdN; omega
      have hk_step : ∀ k : ℕ, exPrefixStep ex (k + d') = exPrefixStep ex k ∧
          (k + d') % ℓ = k % ℓ := fun k ↦ by
        let n : ZMod (exPeriod ex) := ((2 * k : ℕ) : ZMod (exPeriod ex))
        have hval : n.val = (2 * k) % (2 * (exMult ex * ℓ)) := by
          dsimp only [n]; rw [ZMod.val_natCast]; rfl
        have hneven : n.val % 2 = 0 := by
          rw [hval, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]; omega
        have hn2 : n + ((d' + d' : ℕ) : ZMod (exPeriod ex)) =
            n + ((2 * d' : ℕ) : ZMod (exPeriod ex)) := by
          congr 1; simp [two_mul]
        have hsh_even := (ex_shift_even ex n d').1.mpr hneven
        have hrot_sh := (ex_shift_even_rot_idx ex n d').1
        have hidx_sh := (ex_shift_even_rot_idx ex n d').2
        have hpt := (hall n).1
        have hdir := (hall n).2
        change unitDir (exImpact ex (n + ((d' + d' : ℕ) : ZMod (exPeriod ex)) + 1) -
            exImpact ex (n + ((d' + d' : ℕ) : ZMod (exPeriod ex)))) =
          unitDir (exImpact ex (n + 1) - exImpact ex n) at hdir
        rw [hn2, (exImpact_diff ex hclass (n + ((2 * d' : ℕ) : ZMod (exPeriod ex)))).1 hsh_even,
          (exImpact_diff ex hclass n).1 hneven,
          unitDir_smul_pos (ex.timeR_pos _), unitDir_smul_pos (ex.timeR_pos _),
          hrot_sh] at hdir
        have hrot_eq_vec : rotZ5 (exPrefixStep ex (n.val / 2 + d')) w = rotZ5 (exRot ex n) w :=
          eq_of_unitDir_eq (fun h ↦ hw0 ((rotZ5 _).injective (h.trans (map_zero _).symm)))
            (by rw [(rotZ5 _).norm_map, (rotZ5 _).norm_map]) hdir
        have hrot_diff : rotZ5 (exPrefixStep ex (n.val / 2 + d') - exRot ex n) w = w := by
          have h := congrArg (rotZ5 (-exRot ex n)) hrot_eq_vec
          rw [← rotZ5_add, ← rotZ5_add, neg_add_cancel, rotZ5_zero, add_comm, ← sub_eq_add_neg] at h
          exact h
        have hr_eq : exPrefixStep ex (n.val / 2 + d') = exRot ex n := by
          by_contra hne
          rw [rotZ5_apply] at hrot_diff
          exact hw0 (rot2D_fixed_eq_zero (cos_rotZ5_ne_one (sub_ne_zero.mpr hne)) hrot_diff)
        have hdiv : n.val / 2 = k % (exMult ex * ℓ) := by
          simpa [n] using (ex_shift_even ex 0 k).2
        have hr_k : exPrefixStep ex (k + d') = exPrefixStep ex k := by
          rw [hdiv] at hr_eq
          have h3 : (k % (exMult ex * ℓ) + d') % (exMult ex * ℓ) = (k + d') % (exMult ex * ℓ) :=
            Nat.mod_add_mod _ _ _
          rw [← exPrefixStep_mod_period ex (k % (exMult ex * ℓ) + d'), h3,
            exPrefixStep_mod_period] at hr_eq
          dsimp only [exRot] at hr_eq; rw [hdiv, exPrefixStep_mod_period] at hr_eq
          exact hr_eq
        rw [hn2] at hpt
        simp only [exImpact, hsh_even, hneven, ↓reduceIte, hrot_sh, hidx_sh] at hpt
        rw [hr_eq] at hpt
        have hpt1 := congrArg (centRot (-exRot ex n)) hpt
        rw [← centRot_add, ← centRot_add, neg_add_cancel, centRot_zero, centRot_zero] at hpt1
        have hpt2 := ex.entryPt_injective (shearedToEuclidean_injective hpt1)
        have hidx_eq : ((n.val / 2 + d') % ℓ) = ((n.val / 2) % ℓ) := congrArg Fin.val hpt2
        rw [hdiv, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_mul_left ℓ (exMult ex)),
          ← Nat.add_mod] at hidx_eq
        exact ⟨hr_k, hidx_eq⟩
      have hdvd : ℓ ∣ d' := by
        have h0 := (hk_step 0).2
        rw [zero_add, Nat.zero_mod] at h0
        exact Nat.dvd_of_mod_eq_zero h0
      rcases hdvd with ⟨b, rfl⟩
      have hb0 : 0 < b := Nat.pos_of_ne_zero fun h ↦ by subst h; omega
      have hm5 : exMult ex = 5 := by
        by_contra hm1
        have hmult : exMult ex = 1 := by
          dsimp only [exMult] at hm1 ⊢; split_ifs at hm1 ⊢ <;> [rfl; contradiction]
        rw [hmult, one_mul] at hd'lt
        nlinarith [ex.len_pos]
      have htot_ne : exTotalRot ex ≠ 0 := by
        intro h0; dsimp only [exMult] at hm5; simp [h0] at hm5
      have hb5 : b < 5 := by nlinarith [ex.len_pos]
      have h0b := (hk_step 0).1
      rw [mul_comm ℓ b, exPrefixStep_add_mul_len, show exPrefixStep ex 0 = 0 from rfl,
        zero_add] at h0b
      have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
      have hnz := ((by decide : ∀ x : ZMod 5, x ≠ 0 →
        (1 : ZMod 5) * x ≠ 0 ∧ (2 : ZMod 5) * x ≠ 0 ∧
        (3 : ZMod 5) * x ≠ 0 ∧ (4 : ZMod 5) * x ≠ 0) (exTotalRot ex) htot_ne)
      rcases hb_cases with rfl | rfl | rfl | rfl
      · exact hnz.1 (by simpa using h0b)
      · exact hnz.2.1 (by simpa using h0b)
      · exact hnz.2.2.1 (by simpa using h0b)
      · exact hnz.2.2.2 (by simpa using h0b)
    · have h0dir := (hall 0).2
      change unitDir (exImpact ex (0 + ((2 * d' + 1 : ℕ) : ZMod (exPeriod ex)) + 1) -
          exImpact ex (0 + ((2 * d' + 1 : ℕ) : ZMod (exPeriod ex)))) =
        unitDir (exImpact ex (0 + 1) - exImpact ex 0) at h0dir
      have h0even : (0 : ZMod (exPeriod ex)).val % 2 = 0 := by simp
      have hsh_odd : (0 + ((2 * d' + 1 : ℕ) : ZMod (exPeriod ex))).val % 2 ≠ 0 := by
        rw [zero_add, ZMod.val_natCast, show exPeriod ex = 2 * (exMult ex * ℓ) from rfl,
          Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
        omega
      rw [(exImpact_diff ex hclass _).2 hsh_odd, (exImpact_diff ex hclass 0).1 h0even,
        unitDir_smul_pos (ex.timeL_pos _), unitDir_smul_pos (ex.timeR_pos _)] at h0dir
      have hrot0 : exRot ex 0 = 0 := by simp [exRot, exPrefixStep]
      rw [hrot0, rotZ5_zero, wallReflectLin_rotZ5] at h0dir
      have hvec := eq_of_unitDir_eq
        (fun h ↦ hw0 ((wallReflectLin 0).injective
          (((rotZ5 _).injective (h.trans (map_zero _).symm)).trans (map_zero _).symm)))
        (by rw [(rotZ5 _).norm_map, (wallReflectLin 0).norm_map]) h0dir
      exact (fun r₀ (hr₀ : rotZ5 r₀ (wallReflectLin 0 w) = w) ↦
        rotZ5_ne_wallReflectLin hv1 hv2 (-r₀) (by
          have h := congrArg (rotZ5 (-r₀)) hr₀
          rw [← rotZ5_add, neg_add_cancel, rotZ5_zero] at h
          exact h.symm)) _ hvec

private lemma excursionTrajectory_isAsymmetric_iff {v : ℝ × ℝ} (hv1 : 0 < v.1) (hv2 : 0 < v.2)
    {ℓ : ℕ} (ex : DoublePentagonExcursion v ℓ)
    (hclass : ∀ k, (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 3) ∨
      (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4) ∨
      (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 0) ∨
      (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4)) :
    (excursionTrajectory hv1 hv2 ex hclass).IsAsymmetric ↔ exTotalRot ex = 0 := by
  change ¬ (∃ s : ZMod (exPeriod ex), ∀ k : ZMod (exPeriod ex),
      pentCenter + rot2D (2 * Real.pi / 5) (exImpact ex k - pentCenter) =
        exImpact ex (k + s)) ↔ exTotalRot ex = 0
  have : NeZero (exPeriod ex) := ⟨(exPeriod_pos ex).ne'⟩
  set w := shearedToEuclidean v
  have hw0 : w ≠ 0 := shearedToEuclidean_ne_zero hv2
  constructor
  · intro hasym
    by_contra hne
    have hb : ∃ b : ℕ, (b : ZMod 5) * exTotalRot ex = 1 := by
      rcases ((by decide : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4)
        (exTotalRot ex)) with h | h | h | h | h
      · exact absurd h hne
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨3, by rw [h]; decide⟩
      · exact ⟨2, by rw [h]; decide⟩
      · exact ⟨4, by rw [h]; decide⟩
    rcases hb with ⟨b, hb⟩
    refine hasym ⟨((2 * (b * ℓ) : ℕ) : ZMod (exPeriod ex)), fun n ↦ ?_⟩
    rw [← centRot_one]
    have heven := (ex_shift_even ex n (b * ℓ)).1
    obtain ⟨hrot, hidx⟩ := ex_shift_even_rot_idx ex n (b * ℓ)
    have hrot1 : exPrefixStep ex (n.val / 2 + b * ℓ) = 1 + exRot ex n := by
      rw [exPrefixStep_add_mul_len, hb, add_comm]; rfl
    have hidx1 : (⟨(n.val / 2 + b * ℓ) % ℓ, Nat.mod_lt _ ex.len_pos⟩ : Fin ℓ) = exIdx ex n :=
      Fin.ext (by dsimp only [exIdx]; rw [Nat.add_mul_mod_self_right])
    by_cases hn : n.val % 2 = 0
    · have hsn := heven.mpr hn
      simp only [exImpact, hn, hsn, ↓reduceIte, hrot, hidx, hrot1, hidx1, ← centRot_add]
    · have hsn : (n + ((2 * (b * ℓ) : ℕ) : ZMod (exPeriod ex))).val % 2 ≠ 0 :=
        fun h ↦ hn (heven.mp h)
      simp only [exImpact, hn, hsn, ↓reduceIte, hrot, hidx, hrot1, hidx1, ← centRot_add]
  · intro htot ⟨s, hs⟩
    have hmult1 : exMult ex = 1 := by dsimp only [exMult]; simp [htot]
    have h0 : centRot 1 (exImpact ex 0) = exImpact ex s := by
      have h := hs 0
      rwa [← centRot_one, zero_add] at h
    have h1 : centRot 1 (exImpact ex 1) = exImpact ex (1 + s) := by
      have h := hs 1
      rwa [← centRot_one] at h
    have hdiff : rotZ5 1 (exImpact ex (0 + 1) - exImpact ex 0) =
        exImpact ex (s + 1) - exImpact ex s := by
      rw [zero_add, ← centRot_sub 1, h1, h0, add_comm 1 s]
    have h0even : (0 : ZMod (exPeriod ex)).val % 2 = 0 := by simp
    rw [(exImpact_diff ex hclass 0).1 h0even,
      show exRot ex 0 = 0 from by simp [exRot, exPrefixStep],
      show exIdx ex 0 = ⟨0, ex.len_pos⟩ from Fin.ext (by simp [exIdx]), rotZ5_zero, map_smul]
      at hdiff
    have hdir := congrArg unitDir hdiff
    rw [unitDir_smul_pos (ex.timeR_pos _)] at hdir
    by_cases hsodd : s.val % 2 = 0
    · rw [(exImpact_diff ex hclass s).1 hsodd, unitDir_smul_pos (ex.timeR_pos _)] at hdir
      have hvec : rotZ5 1 w = rotZ5 (exRot ex s) w :=
        eq_of_unitDir_eq (fun h ↦ hw0 ((rotZ5 1).injective (h.trans (map_zero _).symm)))
          (by rw [(rotZ5 1).norm_map, (rotZ5 _).norm_map]) hdir
      have hrot_diff : rotZ5 (1 - exRot ex s) w = w := by
        have h := congrArg (rotZ5 (-exRot ex s)) hvec
        rw [← rotZ5_add, ← rotZ5_add, neg_add_cancel, rotZ5_zero, add_comm, ← sub_eq_add_neg] at h
        exact h
      have hr1 : exRot ex s = 1 := by
        by_contra hne
        rw [rotZ5_apply] at hrot_diff
        exact hw0 (rot2D_fixed_eq_zero (cos_rotZ5_ne_one (sub_ne_zero.mpr (Ne.symm hne))) hrot_diff)
      simp only [exImpact, h0even, hsodd, ↓reduceIte,
        show exRot ex 0 = 0 from by simp [exRot, exPrefixStep], centRot_zero, hr1,
        show exIdx ex 0 = ⟨0, ex.len_pos⟩ from Fin.ext (by simp [exIdx])] at h0
      have h0' := congrArg (centRot (-1)) h0
      rw [← centRot_add, ← centRot_add, neg_add_cancel, centRot_zero, centRot_zero] at h0'
      have hspt := ex.entryPt_injective (shearedToEuclidean_injective h0'.symm)
      have hs_div : (s.val / 2) % ℓ = 0 := by simpa [exIdx] using congrArg Fin.val hspt
      have hs_lt : s.val / 2 < ℓ := by
        have hslt : s.val < 2 * ℓ :=
          (ZMod.val_lt s).trans_eq (by dsimp only [exPeriod]; rw [hmult1, one_mul])
        omega
      have hs0 : s.val / 2 = 0 := by rw [Nat.mod_eq_of_lt hs_lt] at hs_div; exact hs_div
      have hr0 : exRot ex s = 0 := by dsimp only [exRot]; rw [hs0]; rfl
      rw [hr0] at hr1
      exact (by decide : (0 : ZMod 5) ≠ 1) hr1
    · rw [(exImpact_diff ex hclass s).2 hsodd, unitDir_smul_pos (ex.timeL_pos _),
        wallReflectLin_rotZ5] at hdir
      have hvec := eq_of_unitDir_eq (fun h ↦ hw0 ((rotZ5 1).injective (h.trans (map_zero _).symm)))
        (by rw [(rotZ5 1).norm_map, (rotZ5 _).norm_map, (wallReflectLin 0).norm_map]) hdir
      exact (fun r₀ (hr₀ : rotZ5 1 w = rotZ5 r₀ (wallReflectLin 0 w)) ↦
        rotZ5_ne_wallReflectLin hv1 hv2 (-r₀ + 1) (by
          have h := congrArg (rotZ5 (-r₀)) hr₀
          rwa [← rotZ5_add, ← rotZ5_add, neg_add_cancel, rotZ5_zero] at h)) _ hvec

/-- Davis–Fuchs–Tabachnikov correspondence (`thm:0606`): for every nondegenerate regular pentagon
`Polygon.regular 5 c r θ₀` (`0 < r`) and every `γ ∈ Γ⁺`, there exists a vertex-avoiding closed
billiard trajectory `τ` whose combinatorial period length equals `combPeriod γ` (`2 ℓ(γ)` when
`5 ∣ combCong γ`, and `10 ℓ(γ)` otherwise), and which is asymmetric if and only if
`IsAsymmetricElement γ`. -/
theorem exists_trajectory_of_mem_heckeSemigroup (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {γ : GoldenSL} (hγ : γ ∈ heckeSemigroup) :
    ∃ τ : ClosedBilliardTrajectory (Polygon.regular 5 c r θ₀),
      (τ.period : ℤ) = combPeriod γ ∧ (τ.IsAsymmetric ↔ IsAsymmetricElement γ) := by
  suffices ∃ τ : ClosedBilliardTrajectory pentP,
      (τ.period : ℤ) = combPeriod γ ∧ (τ.IsAsymmetric ↔ IsAsymmetricElement γ) by
    rcases this with ⟨τ, hper, hasym⟩
    refine ⟨τ.transportRegular pentRadius_pos hr (c₂ := c) (θ₂ := θ₀), hper, ?_⟩
    exact (ClosedBilliardTrajectory.transportRegular_isSymmetric_iff pentRadius_pos hr τ).not.trans
      hasym
  by_cases h0 : orbitVec γ 0 = 0
  · have h1 := orbitVec_one_of_zero hγ h0
    have hell : combEll γ = 1 := by
      simp [combEll_def, h0, h1, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    have hcong : combCong γ = 2 := by
      simp [combCong_def, h0, h1, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    have hnasym : ¬ IsAsymmetricElement γ := by rw [isAsymmetricElement_iff, hcong]; decide
    have hper : combPeriod γ = 10 := by rw [combPeriod_of_not_isAsymmetric hnasym, hell]; norm_num
    refine ⟨verticalSymTrajectory, by simp [verticalSymTrajectory, hper], ?_⟩
    exact iff_of_false (fun hasym ↦ hasym verticalSymTrajectory_isSymmetric) hnasym
  · have h0nn := isNonnegGoldenInt_entry_of_mem_heckeSemigroup hγ 0 1
    rw [← orbitVec_zero] at h0nn
    rcases h0nn with ⟨h0re, h0im⟩
    have hv1 : 0 < goldenToReal (orbitVec γ 0) := by
      have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
      have hsum : (1 : ℝ) ≤ ((orbitVec γ 0).re : ℝ) + ((orbitVec γ 0).im : ℝ) := by
        have hne : (orbitVec γ 0).re ≠ 0 ∨ (orbitVec γ 0).im ≠ 0 := by
          by_contra hc; push Not at hc
          exact h0 (QuadraticAlgebra.ext hc.1 hc.2)
        exact_mod_cast (by omega : 1 ≤ (orbitVec γ 0).re + (orbitVec γ 0).im)
      have hm : goldenToReal (orbitVec γ 0) =
          ((orbitVec γ 0).re : ℝ) + ((orbitVec γ 0).im : ℝ) * Real.goldenRatio :=
        goldenToReal_mk _ _
      rw [hm]
      nlinarith [show (0 : ℝ) ≤ (orbitVec γ 0).im from by exact_mod_cast h0im]
    have h11 := one_le_entry_one_one_sum_of_mem_heckeSemigroup hγ
    have h1nn := isNonnegGoldenInt_entry_of_mem_heckeSemigroup hγ 1 1
    rw [← orbitVec_one] at h11 h1nn
    rcases h1nn with ⟨h1re, h1im⟩
    have hv2 : 0 < goldenToReal (orbitVec γ 1) := by
      have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
      have hsum : (1 : ℝ) ≤ ((orbitVec γ 1).re : ℝ) + ((orbitVec γ 1).im : ℝ) := by
        exact_mod_cast h11
      have hm : goldenToReal (orbitVec γ 1) =
          ((orbitVec γ 1).re : ℝ) + ((orbitVec γ 1).im : ℝ) * Real.goldenRatio :=
        goldenToReal_mk _ _
      rw [hm]
      nlinarith [show (0 : ℝ) ≤ (orbitVec γ 1).im from by exact_mod_cast h1im]
    obtain ⟨ℓ, ex, hell, _, _, _, _, hclass, hmod⟩ := exists_excursion_of_mem_heckeSemigroup hγ
    have hrot_eq : exTotalRot ex = (combCong γ : ZMod 5) := exTotalRot_eq_intCast ex hmod
    have hasym_iff : exTotalRot ex = 0 ↔ IsAsymmetricElement γ := by
      rw [hrot_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, isAsymmetricElement_iff]; rfl
    refine ⟨excursionTrajectory hv1 hv2 ex hclass, ?_, ?_⟩
    · dsimp only [excursionTrajectory, exPeriod, exMult]
      by_cases hasym : IsAsymmetricElement γ
      · have htot : exTotalRot ex = 0 := hasym_iff.mpr hasym
        simp only [htot, ↓reduceIte]
        rw [combPeriod_of_isAsymmetric hasym, ← hell]
        push_cast; ring
      · have htot : exTotalRot ex ≠ 0 := fun h ↦ hasym (hasym_iff.mp h)
        simp only [htot, ↓reduceIte]
        rw [combPeriod_of_not_isAsymmetric hasym, ← hell]
        push_cast; ring
    · exact (excursionTrajectory_isAsymmetric_iff hv1 hv2 ex hclass).trans hasym_iff

/-- Every asymmetric element `γ ∈ Γ⁺` realizes `(combPeriod γ).toNat` in
`AsymmetricPeriodSet c r θ₀`. -/
theorem combPeriod_mem_asymmetricPeriodSet (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {γ : GoldenSL} (hγ : γ ∈ heckeSemigroup) (hasym : IsAsymmetricElement γ) :
    (combPeriod γ).toNat ∈ AsymmetricPeriodSet c r θ₀ := by
  obtain ⟨τ, hper, hasym_iff⟩ := exists_trajectory_of_mem_heckeSemigroup c hr θ₀ hγ
  rw [mem_asymmetricPeriodSet_iff]
  exact ⟨τ, hasym_iff.mpr hasym, by omega⟩

/-- Every asymmetric element `γ ∈ Γ⁺` realizes `2 * (combEll γ).toNat` in
`AsymmetricPeriodSet c r θ₀`. -/
theorem two_mul_combEll_mem_asymmetricPeriodSet (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {γ : GoldenSL} (hγ : γ ∈ heckeSemigroup) (hasym : IsAsymmetricElement γ) :
    2 * (combEll γ).toNat ∈ AsymmetricPeriodSet c r θ₀ := by
  have h := combPeriod_mem_asymmetricPeriodSet c hr θ₀ hγ hasym
  rwa [combPeriod_of_isAsymmetric hasym, show (2 : ℤ) * combEll γ = ((2 : ℕ) : ℤ) * combEll γ from
    rfl, Int.toNat_mul (by decide) (by linarith [one_le_combEll_of_mem_heckeSemigroup hγ]),
    Int.toNat_natCast] at h

/-- Every symmetric element `γ ∈ Γ⁺` realizes `(combPeriod γ).toNat` in
`SymmetricPeriodSet c r θ₀`. -/
theorem combPeriod_mem_symmetricPeriodSet (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {γ : GoldenSL} (hγ : γ ∈ heckeSemigroup) (hsym : ¬ IsAsymmetricElement γ) :
    (combPeriod γ).toNat ∈ SymmetricPeriodSet c r θ₀ := by
  obtain ⟨τ, hper, hasym_iff⟩ := exists_trajectory_of_mem_heckeSemigroup c hr θ₀ hγ
  rw [mem_symmetricPeriodSet_iff]
  refine ⟨τ, ?_, by omega⟩
  rw [ClosedBilliardTrajectory.isAsymmetric_iff] at hasym_iff
  by_contra hnsym
  exact hsym (hasym_iff.mp hnsym)

/-- Every symmetric element `γ ∈ Γ⁺` realizes `10 * (combEll γ).toNat` in
`SymmetricPeriodSet c r θ₀`. -/
theorem ten_mul_combEll_mem_symmetricPeriodSet (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {γ : GoldenSL} (hγ : γ ∈ heckeSemigroup) (hsym : ¬ IsAsymmetricElement γ) :
    10 * (combEll γ).toNat ∈ SymmetricPeriodSet c r θ₀ := by
  have h := combPeriod_mem_symmetricPeriodSet c hr θ₀ hγ hsym
  rwa [combPeriod_of_not_isAsymmetric hsym,
    show (10 : ℤ) * combEll γ = ((10 : ℕ) : ℤ) * combEll γ from rfl,
    Int.toNat_mul (by decide) (by linarith [one_le_combEll_of_mem_heckeSemigroup hγ]),
    Int.toNat_natCast] at h

/-- Explicit Figure `fig1` realization: `6 ∈ AsymmetricPeriodSet c r θ₀` (from `matB * matD`). -/
theorem six_mem_asymmetricPeriodSet (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    6 ∈ AsymmetricPeriodSet c r θ₀ := by
  have hmem : matB * matD ∈ heckeSemigroup :=
    mul_mem matB_mem_heckeSemigroup matD_mem_heckeSemigroup
  have hov0 : orbitVec (matB * matD) 0 = 1 := by
    rw [orbitVec_zero, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ext <;> simp
  have hov1 : orbitVec (matB * matD) 1 = ⟨0, 2⟩ := by
    rw [orbitVec_one, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ext <;> simp
  have hell : combEll (matB * matD) = 3 := by
    simp [combEll_def, hov0, hov1, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hcong : combCong (matB * matD) = 0 := by
    simp [combCong_def, hov0, hov1, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hasym : IsAsymmetricElement (matB * matD) := by rw [isAsymmetricElement_iff, hcong]; decide
  have h := two_mul_combEll_mem_asymmetricPeriodSet c hr θ₀ hmem hasym
  rwa [hell, show (3 : ℤ).toNat = 3 from rfl] at h

/-- Explicit Figure `fig1` realization: `20 ∈ SymmetricPeriodSet c r θ₀` (from `matA`). -/
theorem twenty_mem_symmetricPeriodSet (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    20 ∈ SymmetricPeriodSet c r θ₀ := by
  have hmem : matA ∈ heckeSemigroup := matA_mem_heckeSemigroup
  have hell : combEll matA = 2 := by
    simp [combEll_def, orbitVec_zero, orbitVec_one,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hcong : combCong matA = 1 := by
    simp [combCong_def, orbitVec_zero, orbitVec_one,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hsym : ¬ IsAsymmetricElement matA := by rw [isAsymmetricElement_iff, hcong]; decide
  have h := ten_mul_combEll_mem_symmetricPeriodSet c hr θ₀ hmem hsym
  rwa [hell, show (2 : ℤ).toNat = 2 from rfl] at h

/-- Explicit Figure `fig1` realization: `80 ∈ SymmetricPeriodSet c r θ₀` (from
`trilinearMat 1 1 1 = matA * matB * matA`). -/
theorem eighty_mem_symmetricPeriodSet (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    80 ∈ SymmetricPeriodSet c r θ₀ := by
  have hmem : trilinearMat 1 1 1 ∈ heckeSemigroup := trilinearMat_mem_heckeSemigroup 1 1 1
  have hell : combEll (trilinearMat 1 1 1) = 8 := by rw [combEll_trilinearMat]; norm_num
  have hsym : ¬ IsAsymmetricElement (trilinearMat 1 1 1) := by
    rw [isAsymmetricElement_iff, ← Int.modEq_zero_iff_dvd]
    intro hmod
    have h4 := (combCong_trilinearMat_modEq 1 1 1).symm.trans hmod
    revert h4; decide
  have h := ten_mul_combEll_mem_symmetricPeriodSet c hr θ₀ hmem hsym
  rwa [hell, show (8 : ℤ).toNat = 8 from rfl] at h

end Papers.arxiv_2409_10682
