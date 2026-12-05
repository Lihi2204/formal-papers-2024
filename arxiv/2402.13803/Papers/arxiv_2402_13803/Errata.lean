module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2402_13803.GeneralCollapse
public import Papers.arxiv_2402_13803.LimitingMatrixSpectrum

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2402_13803.ZKRecurrence

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2402.13803v1`

Constructs non-degenerate domain witnesses and proves counterexamples under the standing and
local hypotheses of Théophile Dolmaire and Juan J. L. Velázquez, *Collapse of inelastic hard
spheres in dimension $d \geq 2$* (`arXiv:2402.13803v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_13803.collinearTime`, `Papers.arxiv_2402_13803.collinearTime_def`,
  `Papers.arxiv_2402_13803.collinearTime_apply`, `Papers.arxiv_2402_13803.collinearPair`,
  `Papers.arxiv_2402_13803.collinearPair_def`, `Papers.arxiv_2402_13803.collinearPair_apply`,
  `Papers.arxiv_2402_13803.collinearCollapseTraj`,
  `Papers.arxiv_2402_13803.collinearCollapseTraj_eq_freeFlow`,
  `Papers.arxiv_2402_13803.counterexample_prop3_3_tangVel_not_bigO`.
- `Papers.arxiv_2402_13803.four_mul_sqrt_div_le_neg_inner_of_alternating_collapse`,
  `Papers.arxiv_2402_13803.counterexample_thm4_1_reversed_theta_bound`.
- `Papers.arxiv_2402_13803.equilateralUnit₁`, `Papers.arxiv_2402_13803.equilateralUnit₁_def`,
  `Papers.arxiv_2402_13803.equilateralUnit₂`, `Papers.arxiv_2402_13803.equilateralUnit₂_def`,
  `Papers.arxiv_2402_13803.equilateralUnit₃`, `Papers.arxiv_2402_13803.equilateralUnit₃_def`,
  `Papers.arxiv_2402_13803.posEquilateralPlaneBasis`,
  `Papers.arxiv_2402_13803.counterexample_thm3_5_pos_inner_basis`.
- `Papers.arxiv_2402_13803.counterexample_eq4_12_normSq_vel₁_coeff`.

## Source correspondence

Corresponds to the four compiled statement discrepancies in
`main.tex` (`arXiv:2402.13803v1`) documented in
`README.md#formalization-notes`:
- `main.tex:754–757` (`\label{PROPOSS3.3AsympCompa__I__}`, `\eqref{EQUATSS3.3PROPOComp1PerpG}`):
  unguarded exclusion of $|W_{2,n}^\perp| = o(-\eta_{2,n})$ and
  $|W_{2,n}^\perp| = \mathcal{O}(-\eta_{2,n})$, refuted by a rational self-similar collinear
  three-sphere collapse in $\mathbb{R}^2$ (`counterexample_prop3_3_tangVel_not_bigO`).
- `main.tex:1180–1187` (`\label{THEORSS4.1ExistenCollapse}`, `\eqref{EQUATSS4.1ThExiCondiTheta}`):
  reversed inequality $0 < -\cos\theta_0 < 2r^{1/3}(1+r^{1/3})/(1+r)$ on the target limiting
  angle, refuted for every $d \ge 2$ via the universal alternating-collapse lower bound
  $-\langle \overline{\omega}_1, \overline{\omega}_2 \rangle \ge 4\sqrt{r}/(1+r)$
  (`four_mul_sqrt_div_le_neg_inner_of_alternating_collapse`,
  `counterexample_thm4_1_reversed_theta_bound`).
- `main.tex:1936–1944, 1972` (`\label{THEORSS3.5SpectMatricVitLm}`,
  `\eqref{EQUATSS3.5MatrixAlim_ResF}`, `\eqref{EQUATSS3.5Alim_EspPp_L=1_}`): orientation sign
  convention $\omega_{2,\infty}^\perp \cdot \omega_{1,\infty} > 0$ on the fourth basis vector,
  refuted on an equilateral unit pair in $\mathbb{R}^2$ at $r = 1/2$
  (`counterexample_thm3_5_pos_inner_basis`).
- `main.tex:1317` (`\eqref{EQUATSS4.1EvoluNormeVitRl}`): coefficient $(1+r)^2/2$ instead of
  $(1+r)^2/4$ in the post-collisional squared-speed identity, refuted on `witnessState2D` at
  $r = 1/2$ (`counterexample_eq4_12_normSq_vel₁_coeff`).

## Formalization Notes

Collects machine-checked counterexamples for the four compiled statement discrepancies summarized
above; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace

/-! ### 1. Self-similar collinear collapse in 2D with vanishing tangential velocity -/

section CollinearCollapseCounterexample

/-- Geometric collision-time sequence `t_n = (16 / 11) * (1 - (5 / 16)^n)` for the rational
self-similar collinear collapse at `r = 1 / 20`. -/
noncomputable def collinearTime (n : ℕ) : ℝ :=
  (16 / 11 : ℝ) * (1 - (5 / 16 : ℝ) ^ n)

theorem collinearTime_def :
    collinearTime = fun n : ℕ ↦ (16 / 11 : ℝ) * (1 - (5 / 16 : ℝ) ^ n) := by rfl

@[simp, grind =]
theorem collinearTime_apply (n : ℕ) :
    collinearTime n = (16 / 11 : ℝ) * (1 - (5 / 16 : ℝ) ^ n) := by rfl

/-- Alternating collision-pair sequence `(0, 1), (0, 2), (0, 1), (0, 2), ...`. -/
def collinearPair (n : ℕ) : Pair :=
  if n % 2 = 0 then Pair.p01 else Pair.p02

theorem collinearPair_def :
    collinearPair = fun n : ℕ ↦ if n % 2 = 0 then Pair.p01 else Pair.p02 := by rfl

@[simp, grind =]
theorem collinearPair_apply (n : ℕ) :
    collinearPair n = if n % 2 = 0 then Pair.p01 else Pair.p02 := by rfl

private theorem collinearPair_of_even {n : ℕ} (hn : Even n) : collinearPair n = .p01 := by
  rcases hn with ⟨k, rfl⟩
  have hmod : (k + k) % 2 = 0 := by omega
  simp [collinearPair_apply, hmod]

private theorem collinearPair_of_not_even {n : ℕ} (hn : ¬ Even n) : collinearPair n = .p02 := by
  have hmod : n % 2 ≠ 0 := fun h0 ↦ hn ⟨n / 2, by omega⟩
  simp [collinearPair_apply, hmod]

private theorem collinearPair_two_mul (n : ℕ) : collinearPair (2 * n) = .p01 := by
  simp [collinearPair_apply]

private theorem collinearPair_two_mul_add_one (n : ℕ) : collinearPair (2 * n + 1) = .p02 := by
  simp [collinearPair_apply]

private theorem collinearTime_succ_sub (n : ℕ) :
    collinearTime (n + 1) - collinearTime n = (5 / 16 : ℝ) ^ n := by
  rw [collinearTime_apply, collinearTime_apply, pow_succ]; ring

private theorem strictMono_collinearTime : StrictMono collinearTime :=
  strictMono_nat_of_lt_succ fun n ↦ by
    linarith [collinearTime_succ_sub n, pow_pos (show (0 : ℝ) < 5 / 16 by norm_num) n]

private theorem collinearTime_lt (n : ℕ) : collinearTime n < 16 / 11 := by
  rw [collinearTime_apply]
  have hpos : 0 < (5 / 16 : ℝ) ^ n := pow_pos (by norm_num) n
  nlinarith

private theorem tendsto_collinearTime :
    Filter.Tendsto collinearTime Filter.atTop (nhds (16 / 11 : ℝ)) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (5 / 16 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa [collinearTime_def] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul (16 / 11 : ℝ)

private theorem hasFiniteMaxGap_collinearPair_p01 : HasFiniteMaxGap collinearPair .p01 := by
  have hinf : infCollides collinearPair .p01 := fun N ↦ ⟨2 * N, by omega, collinearPair_two_mul N⟩
  refine ⟨hinf, 2, fun n ↦ ?_⟩
  by_contra hgt
  have hne1 := forall_mem_Ioo_countingFun_ne hinf n (k := countingFun collinearPair .p01 n + 1)
    (by omega) (by omega)
  have hne2 := forall_mem_Ioo_countingFun_ne hinf n (k := countingFun collinearPair .p01 n + 2)
    (by omega) (by omega)
  rcases Nat.even_or_odd (countingFun collinearPair .p01 n + 1) with he | ⟨k, hk⟩
  · exact hne1 (collinearPair_of_even he)
  · exact hne2 (collinearPair_of_even ⟨k + 1, by omega⟩)

private theorem hasFiniteMaxGap_collinearPair_p02 : HasFiniteMaxGap collinearPair .p02 := by
  have hinf : infCollides collinearPair .p02 :=
    fun N ↦ ⟨2 * N + 1, by omega, collinearPair_two_mul_add_one N⟩
  refine ⟨hinf, 2, fun n ↦ ?_⟩
  by_contra hgt
  have hne1 := forall_mem_Ioo_countingFun_ne hinf n (k := countingFun collinearPair .p02 n + 1)
    (by omega) (by omega)
  have hne2 := forall_mem_Ioo_countingFun_ne hinf n (k := countingFun collinearPair .p02 n + 2)
    (by omega) (by omega)
  rcases Nat.even_or_odd (countingFun collinearPair .p02 n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact hne2 (collinearPair_of_not_even (by rintro ⟨m, hm⟩; omega))
  · exact hne1 (collinearPair_of_not_even (by rintro ⟨m, hm⟩; omega))

private noncomputable def e₀2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private theorem norm_e₀2 : ‖e₀2‖ = 1 := by simp [e₀2, PiLp.norm_single]

private theorem inner_e₀2_self : ⟪e₀2, e₀2⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e₀2, one_pow]

private theorem norm_smul_e₀2 (a : ℝ) : ‖a • e₀2‖ = |a| := by
  rw [norm_smul, norm_e₀2, Real.norm_eq_abs, mul_one]

private theorem contactDir_pos_smul_e₀2 {x : Fin 3 → EuclideanSpace ℝ (Fin 2)} {i j : Fin 3}
    {a : ℝ} (ha : 0 < a) (hsub : x j - x i = a • e₀2) : contactDir x i j = e₀2 := by
  rw [contactDir_def, hsub, norm_smul_e₀2, abs_of_pos ha, smul_smul, inv_mul_cancel₀ ha.ne',
    one_smul]

private theorem contactDir_neg_smul_e₀2 {x : Fin 3 → EuclideanSpace ℝ (Fin 2)} {i j : Fin 3}
    {a : ℝ} (ha : 0 < a) (hsub : x j - x i = (-a) • e₀2) : contactDir x i j = -e₀2 := by
  rw [contactDir_def, hsub, norm_smul_e₀2, abs_of_neg (neg_lt_zero.mpr ha), neg_neg, smul_smul,
    mul_neg, inv_mul_cancel₀ ha.ne', neg_one_smul]

private noncomputable def collinearInit : ThreeBodyState 2 where
  pos | 0 => 0 | 1 => -e₀2 | 2 => (2 : ℝ) • e₀2
  vel | 0 => 0 | 1 => -(1 / 8 : ℝ) • e₀2 | 2 => -e₀2

private noncomputable def collinearState : ℕ → ThreeBodyState 2
  | 0 => collinearInit
  | n + 1 =>
    binaryCollision (1 / 20) (collinearPair (n + 1)).fst (collinearPair (n + 1)).snd
      (freeFlow ((5 / 16 : ℝ) ^ n) (collinearState n))

private theorem collinear_step_mul (n : ℕ) :
    (5 / 16 : ℝ) ^ n * (2 / 5 : ℝ) ^ n = (1 / 8 : ℝ) ^ n := by
  rw [← mul_pow]; norm_num

private theorem collinearState_rel :
    ∀ n : ℕ,
      (Even n →
        (collinearState n).pos 1 - (collinearState n).pos 0 = (-1 : ℝ) • e₀2 ∧
        (collinearState n).pos 2 - (collinearState n).pos 0 = (1 + (1 / 8 : ℝ) ^ n) • e₀2 ∧
        (collinearState n).vel 1 - (collinearState n).vel 0 =
          (-(1 / 8 : ℝ) * (2 / 5 : ℝ) ^ n) • e₀2 ∧
        (collinearState n).vel 2 - (collinearState n).vel 0 = (-((2 / 5 : ℝ) ^ n)) • e₀2) ∧
      (¬ Even n →
        (collinearState n).pos 1 - (collinearState n).pos 0 = (-(1 + (1 / 8 : ℝ) ^ n)) • e₀2 ∧
        (collinearState n).pos 2 - (collinearState n).pos 0 = (1 : ℝ) • e₀2 ∧
        (collinearState n).vel 1 - (collinearState n).vel 0 = ((2 / 5 : ℝ) ^ n) • e₀2 ∧
        (collinearState n).vel 2 - (collinearState n).vel 0 =
          ((1 / 8 : ℝ) * (2 / 5 : ℝ) ^ n) • e₀2)
  | 0 => by
    refine ⟨fun _ ↦ ⟨?_, ?_, ?_, ?_⟩, fun h0 ↦ absurd Even.zero h0⟩ <;>
      (dsimp [collinearState, collinearInit]; norm_num)
  | n + 1 => by
    rcases collinearState_rel n with ⟨heven, hodd⟩
    let τ : ℝ := (5 / 16 : ℝ) ^ n
    let v : ℝ := (2 / 5 : ℝ) ^ n
    let zPre := freeFlow τ (collinearState n)
    have hτv : τ * v = (1 / 8 : ℝ) ^ n := collinear_step_mul n
    refine ⟨fun hn1 ↦ ?_, fun hn1 ↦ ?_⟩
    · have hn : ¬ Even n := by rcases hn1 with ⟨k, hk⟩; rintro ⟨m, hm⟩; omega
      rcases hodd hn with ⟨hp1, hp2, hv1, hv2⟩
      have hz1 : collinearState (n + 1) = binaryCollision (1 / 20) 0 1 zPre := by
        simp only [collinearState, collinearPair_of_even hn1, Pair.fst_p01, Pair.snd_p01, zPre, τ]
      have hpre1 : zPre.pos 1 - zPre.pos 0 = (-1 : ℝ) • e₀2 := by
        calc zPre.pos 1 - zPre.pos 0
            = ((collinearState n).pos 1 - (collinearState n).pos 0) +
                τ • ((collinearState n).vel 1 - (collinearState n).vel 0) := by
              simp only [zPre, freeFlow_pos]; module
          _ = (-1 : ℝ) • e₀2 := by
              rw [hp1, hv1, smul_smul, ← add_smul, hτv]; congr 1; ring
      have hpre2 : zPre.pos 2 - zPre.pos 0 = (1 + (1 / 8 : ℝ) ^ (n + 1)) • e₀2 := by
        calc zPre.pos 2 - zPre.pos 0
            = ((collinearState n).pos 2 - (collinearState n).pos 0) +
                τ • ((collinearState n).vel 2 - (collinearState n).vel 0) := by
              simp only [zPre, freeFlow_pos]; module
          _ = (1 + (1 / 8 : ℝ) ^ (n + 1)) • e₀2 := by
              rw [hp2, hv2, smul_smul, ← add_smul, pow_succ]
              congr 1; linear_combination (1 / 8 : ℝ) * hτv
      have hdir01 : contactDir zPre.pos 0 1 = -e₀2 := contactDir_neg_smul_e₀2 one_pos hpre1
      have hη01 : normalVel zPre 0 1 = -v := by
        rw [normalVel_def, freeFlow_vel, hv1, hdir01, inner_smul_left, inner_neg_right,
          starRingEnd_apply, star_trivial, inner_e₀2_self]; ring
      refine ⟨by rw [hz1, binaryCollision_pos]; exact hpre1,
        by rw [hz1, binaryCollision_pos]; exact hpre2, ?_, ?_⟩
      · rw [hz1, binaryCollision_vel_snd (1 / 20) (by decide), binaryCollision_vel_fst,
          hdir01, hη01]
        calc zPre.vel 1 - ((1 + 1 / 20 : ℝ) / 2 * -v) • -e₀2 -
              (zPre.vel 0 + ((1 + 1 / 20 : ℝ) / 2 * -v) • -e₀2)
            = (zPre.vel 1 - zPre.vel 0) - ((21 / 20 : ℝ) * v) • e₀2 := by module
          _ = (-(1 / 8 : ℝ) * (2 / 5 : ℝ) ^ (n + 1)) • e₀2 := by
              rw [freeFlow_vel, hv1, pow_succ]; dsimp only [v]; module
      · rw [hz1, binaryCollision_vel_of_ne (1 / 20) (by decide) (by decide),
          binaryCollision_vel_fst, hdir01, hη01]
        calc zPre.vel 2 - (zPre.vel 0 + ((1 + 1 / 20 : ℝ) / 2 * -v) • -e₀2)
            = (zPre.vel 2 - zPre.vel 0) - ((21 / 40 : ℝ) * v) • e₀2 := by module
          _ = (-((2 / 5 : ℝ) ^ (n + 1))) • e₀2 := by
              rw [freeFlow_vel, hv2, pow_succ]; dsimp only [v]; module
    · have hn : Even n := by
        rcases Nat.even_or_odd n with he | ⟨k, hk⟩
        · exact he
        · exact absurd ⟨k + 1, by omega⟩ hn1
      rcases heven hn with ⟨hp1, hp2, hv1, hv2⟩
      have hz1 : collinearState (n + 1) = binaryCollision (1 / 20) 0 2 zPre := by
        simp only [collinearState, collinearPair_of_not_even hn1, Pair.fst_p02, Pair.snd_p02,
          zPre, τ]
      have hpre1 : zPre.pos 1 - zPre.pos 0 = (-(1 + (1 / 8 : ℝ) ^ (n + 1))) • e₀2 := by
        calc zPre.pos 1 - zPre.pos 0
            = ((collinearState n).pos 1 - (collinearState n).pos 0) +
                τ • ((collinearState n).vel 1 - (collinearState n).vel 0) := by
              simp only [zPre, freeFlow_pos]; module
          _ = (-(1 + (1 / 8 : ℝ) ^ (n + 1))) • e₀2 := by
              rw [hp1, hv1, smul_smul, ← add_smul, pow_succ]
              congr 1; linear_combination -(1 / 8 : ℝ) * hτv
      have hpre2 : zPre.pos 2 - zPre.pos 0 = (1 : ℝ) • e₀2 := by
        calc zPre.pos 2 - zPre.pos 0
            = ((collinearState n).pos 2 - (collinearState n).pos 0) +
                τ • ((collinearState n).vel 2 - (collinearState n).vel 0) := by
              simp only [zPre, freeFlow_pos]; module
          _ = (1 : ℝ) • e₀2 := by
              rw [hp2, hv2, smul_smul, ← add_smul]; congr 1; linear_combination -hτv
      have hdir02 : contactDir zPre.pos 0 2 = e₀2 := contactDir_pos_smul_e₀2 one_pos hpre2
      have hη02 : normalVel zPre 0 2 = -v := by
        rw [normalVel_def, freeFlow_vel, hv2, hdir02, inner_smul_left, starRingEnd_apply,
          star_trivial, inner_e₀2_self]; ring
      refine ⟨by rw [hz1, binaryCollision_pos]; exact hpre1,
        by rw [hz1, binaryCollision_pos]; exact hpre2, ?_, ?_⟩
      · rw [hz1, binaryCollision_vel_of_ne (1 / 20) (by decide) (by decide),
          binaryCollision_vel_fst, hdir02, hη02]
        calc zPre.vel 1 - (zPre.vel 0 + ((1 + 1 / 20 : ℝ) / 2 * -v) • e₀2)
            = (zPre.vel 1 - zPre.vel 0) + ((21 / 40 : ℝ) * v) • e₀2 := by module
          _ = ((2 / 5 : ℝ) ^ (n + 1)) • e₀2 := by
              rw [freeFlow_vel, hv1, pow_succ]; dsimp only [v]; module
      · rw [hz1, binaryCollision_vel_snd (1 / 20) (by decide), binaryCollision_vel_fst,
          hdir02, hη02]
        calc zPre.vel 2 - ((1 + 1 / 20 : ℝ) / 2 * -v) • e₀2 -
              (zPre.vel 0 + ((1 + 1 / 20 : ℝ) / 2 * -v) • e₀2)
            = (zPre.vel 2 - zPre.vel 0) + ((21 / 20 : ℝ) * v) • e₀2 := by module
          _ = ((1 / 8 : ℝ) * (2 / 5 : ℝ) ^ (n + 1)) • e₀2 := by
              rw [freeFlow_vel, hv2, pow_succ]; dsimp only [v]; module

/-- Self-similar collinear collapsing three-sphere trajectory in `ThreeBodyState 2` at
restitution coefficient `r = 1 / 20` and collapsing time `16 / 11`. -/
noncomputable def collinearCollapseTraj (s : ℝ) : ThreeBodyState 2 :=
  @dite _ (∃ n : ℕ, s ∈ Set.Ico (collinearTime n) (collinearTime (n + 1)))
    (Classical.propDecidable _)
    (fun h ↦ freeFlow (s - collinearTime (Classical.choose h))
      (collinearState (Classical.choose h)))
    (fun _ ↦ collinearInit)

private theorem collinearCollapseTraj_of_mem_Ico {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ico (collinearTime n) (collinearTime (n + 1))) :
    collinearCollapseTraj s = freeFlow (s - collinearTime n) (collinearState n) := by
  dsimp only [collinearCollapseTraj]
  split_ifs with hex
  · have hk := Classical.choose_spec hex
    have h1 := strictMono_collinearTime.lt_iff_lt.mp (lt_of_le_of_lt hk.1 hs.2)
    have h2 := strictMono_collinearTime.lt_iff_lt.mp (lt_of_le_of_lt hs.1 hk.2)
    rw [show Classical.choose hex = n by omega]
  · exact absurd ⟨n, hs⟩ hex

private theorem collinearCollapseTraj_at_time (n : ℕ) :
    collinearCollapseTraj (collinearTime n) = collinearState n := by
  rw [collinearCollapseTraj_of_mem_Ico ⟨le_rfl, strictMono_collinearTime (Nat.lt_succ_self n)⟩,
    sub_self, freeFlow_zero]

/-- Between consecutive collision times, `collinearCollapseTraj` evolves by `freeFlow`. -/
theorem collinearCollapseTraj_eq_freeFlow {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ico (collinearTime n) (collinearTime (n + 1))) :
    collinearCollapseTraj s =
      freeFlow (s - collinearTime n) (collinearCollapseTraj (collinearTime n)) := by
  rw [collinearCollapseTraj_of_mem_Ico hs, collinearCollapseTraj_at_time]

private theorem freeFlow_collinearState_vecs (n : ℕ) (u : ℝ) :
    let w := freeFlow u (collinearState n)
    let τ : ℝ := (5 / 16 : ℝ) ^ n
    let v : ℝ := (2 / 5 : ℝ) ^ n
    (Even n →
      w.pos 1 - w.pos 0 = (-(1 + u * ((1 / 8 : ℝ) * v))) • e₀2 ∧
      w.pos 2 - w.pos 0 = (1 + (τ - u) * v) • e₀2 ∧
      w.pos 2 - w.pos 1 = (2 + (τ - u) * v + u * ((1 / 8 : ℝ) * v)) • e₀2) ∧
    (¬ Even n →
      w.pos 1 - w.pos 0 = (-(1 + (τ - u) * v)) • e₀2 ∧
      w.pos 2 - w.pos 0 = (1 + u * ((1 / 8 : ℝ) * v)) • e₀2 ∧
      w.pos 2 - w.pos 1 = (2 + (τ - u) * v + u * ((1 / 8 : ℝ) * v)) • e₀2) := by
  intro w τ v
  have hτv : τ * v = (1 / 8 : ℝ) ^ n := collinear_step_mul n
  rcases collinearState_rel n with ⟨heven, hodd⟩
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · rcases heven hn with ⟨hp1, hp2, hv1, hv2⟩
    have hw1 : w.pos 1 - w.pos 0 = (-(1 + u * ((1 / 8 : ℝ) * v))) • e₀2 := by
      calc w.pos 1 - w.pos 0
          = ((collinearState n).pos 1 - (collinearState n).pos 0) +
              u • ((collinearState n).vel 1 - (collinearState n).vel 0) := by
            simp only [w, freeFlow_pos]; module
        _ = (-(1 + u * ((1 / 8 : ℝ) * v))) • e₀2 := by
            rw [hp1, hv1, smul_smul, ← add_smul]; congr 1; ring
    have hw2 : w.pos 2 - w.pos 0 = (1 + (τ - u) * v) • e₀2 := by
      calc w.pos 2 - w.pos 0
          = ((collinearState n).pos 2 - (collinearState n).pos 0) +
              u • ((collinearState n).vel 2 - (collinearState n).vel 0) := by
            simp only [w, freeFlow_pos]; module
        _ = (1 + (τ - u) * v) • e₀2 := by
            rw [hp2, hv2, smul_smul, ← add_smul]; congr 1; linear_combination -hτv
    exact ⟨hw1, hw2, by
      calc w.pos 2 - w.pos 1 = (w.pos 2 - w.pos 0) - (w.pos 1 - w.pos 0) := by abel
        _ = (2 + (τ - u) * v + u * ((1 / 8 : ℝ) * v)) • e₀2 := by
            rw [hw2, hw1, ← sub_smul]; congr 1; ring⟩
  · rcases hodd hn with ⟨hp1, hp2, hv1, hv2⟩
    have hw1 : w.pos 1 - w.pos 0 = (-(1 + (τ - u) * v)) • e₀2 := by
      calc w.pos 1 - w.pos 0
          = ((collinearState n).pos 1 - (collinearState n).pos 0) +
              u • ((collinearState n).vel 1 - (collinearState n).vel 0) := by
            simp only [w, freeFlow_pos]; module
        _ = (-(1 + (τ - u) * v)) • e₀2 := by
            rw [hp1, hv1, smul_smul, ← add_smul]; congr 1; linear_combination hτv
    have hw2 : w.pos 2 - w.pos 0 = (1 + u * ((1 / 8 : ℝ) * v)) • e₀2 := by
      calc w.pos 2 - w.pos 0
          = ((collinearState n).pos 2 - (collinearState n).pos 0) +
              u • ((collinearState n).vel 2 - (collinearState n).vel 0) := by
            simp only [w, freeFlow_pos]; module
        _ = (1 + u * ((1 / 8 : ℝ) * v)) • e₀2 := by rw [hp2, hv2, smul_smul, ← add_smul]
    exact ⟨hw1, hw2, by
      calc w.pos 2 - w.pos 1 = (w.pos 2 - w.pos 0) - (w.pos 1 - w.pos 0) := by abel
        _ = (2 + (τ - u) * v + u * ((1 / 8 : ℝ) * v)) • e₀2 := by
            rw [hw2, hw1, ← sub_smul]; congr 1; ring⟩

private theorem mem_phaseInterior_of_smul_e₀2 {w : ThreeBodyState 2} {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (h1 : w.pos 1 - w.pos 0 = (-a) • e₀2) (h2 : w.pos 2 - w.pos 0 = b • e₀2)
    (h12 : w.pos 2 - w.pos 1 = c • e₀2) : w ∈ phaseInterior 2 := by
  rw [mem_phaseInterior_iff_pair]
  intro q; cases q with
  | p01 =>
    rw [Pair.snd_p01, Pair.fst_p01, h1, norm_smul_e₀2, abs_neg, abs_of_pos (by linarith)]
    exact ha
  | p02 =>
    rw [Pair.snd_p02, Pair.fst_p02, h2, norm_smul_e₀2, abs_of_pos (by linarith)]; exact hb
  | p12 =>
    rw [Pair.snd_p12, Pair.fst_p12, h12, norm_smul_e₀2, abs_of_pos (by linarith)]; exact hc

private theorem isHardSphereFlowOn_collinearCollapseTraj :
    IsHardSphereFlowOn (1 / 20) collinearCollapseTraj (16 / 11) collinearTime collinearPair := by
  have ht0 : collinearTime 0 = 0 := by simp [collinearTime_apply]
  have hz0 : collinearCollapseTraj 0 = collinearState 0 := by
    rw [← ht0, collinearCollapseTraj_at_time]
  have hp0 : collinearPair 0 = .p01 := collinearPair_of_even Even.zero
  rcases (freeFlow_collinearState_vecs 0 0).1 Even.zero with ⟨hv01, hv02, hv12⟩
  rw [freeFlow_zero] at hv01 hv02 hv12
  refine ⟨by norm_num, ht0, strictMono_collinearTime, collinearTime_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz0, hp0, inContact_def, Pair.snd_p01, Pair.fst_p01, hv01, norm_smul_e₀2]; norm_num
  · rw [hz0, hp0, otherPairsInterior_def]
    intro q hq; cases q with
    | p01 => exact absurd rfl hq
    | p02 => rw [Pair.snd_p02, Pair.fst_p02, hv02, norm_smul_e₀2]; norm_num
    | p12 => rw [Pair.snd_p12, Pair.fst_p12, hv12, norm_smul_e₀2]; norm_num
  · rw [hz0, hp0, Pair.fst_p01, Pair.snd_p01]
    rcases (collinearState_rel 0).1 Even.zero with ⟨hp1, _, hv1, _⟩
    rw [normalVel_def, hv1, contactDir_neg_smul_e₀2 one_pos hp1, inner_smul_left, inner_neg_right,
      starRingEnd_apply, star_trivial, inner_e₀2_self]; norm_num
  · exact fun _ _ hs ↦ collinearCollapseTraj_eq_freeFlow hs
  · intro n s hs
    rw [collinearCollapseTraj_of_mem_Ico ⟨hs.1.le, hs.2⟩]
    let u := s - collinearTime n
    have hu0 : 0 < u := sub_pos.mpr hs.1
    have hu1 : u < (5 / 16 : ℝ) ^ n := by linarith [collinearTime_succ_sub n, hs.2]
    have hv_pos : 0 < (2 / 5 : ℝ) ^ n := pow_pos (by norm_num) n
    have hpos1 : 0 < u * ((1 / 8 : ℝ) * (2 / 5 : ℝ) ^ n) := by positivity
    have hpos2 : 0 < ((5 / 16 : ℝ) ^ n - u) * (2 / 5 : ℝ) ^ n := mul_pos (sub_pos.mpr hu1) hv_pos
    rcases Classical.em (Even n) with hn | hn
    · rcases (freeFlow_collinearState_vecs n u).1 hn with ⟨hw1, hw2, hw12⟩
      exact mem_phaseInterior_of_smul_e₀2 (by linarith) (by linarith) (by linarith) hw1 hw2 hw12
    · rcases (freeFlow_collinearState_vecs n u).2 hn with ⟨hw1, hw2, hw12⟩
      exact mem_phaseInterior_of_smul_e₀2 (by linarith) (by linarith) (by linarith) hw1 hw2 hw12
  · intro n
    let τ : ℝ := (5 / 16 : ℝ) ^ n
    have hpre_eq : preCollisionState collinearCollapseTraj collinearTime n =
        freeFlow τ (collinearState n) := by
      rw [preCollisionState_def, collinearTime_succ_sub, collinearCollapseTraj_at_time]
    have hτ_pos : 0 < τ := pow_pos (by norm_num) n
    have hv_pos : 0 < (2 / 5 : ℝ) ^ n := pow_pos (by norm_num) n
    have hpos1 : 0 < τ * ((1 / 8 : ℝ) * (2 / 5 : ℝ) ^ n) := by positivity
    have hz_succ : collinearCollapseTraj (collinearTime (n + 1)) =
        binaryCollision (1 / 20) (collinearPair (n + 1)).fst (collinearPair (n + 1)).snd
          (preCollisionState collinearCollapseTraj collinearTime n) := by
      rw [collinearCollapseTraj_at_time, hpre_eq]; rfl
    rcases Classical.em (Even n) with hn | hn
    · have hn1 : ¬ Even (n + 1) := by rcases hn with ⟨k, hk⟩; rintro ⟨m, hm⟩; omega
      have hp_succ : collinearPair (n + 1) = .p02 := collinearPair_of_not_even hn1
      rcases (freeFlow_collinearState_vecs n τ).1 hn with ⟨hw1, hw2, hw12⟩
      rcases (collinearState_rel n).1 hn with ⟨_, _, _, hv2⟩
      have hw2' : (freeFlow τ (collinearState n)).pos 2 -
          (freeFlow τ (collinearState n)).pos 0 = (1 : ℝ) • e₀2 := by rw [hw2]; congr 1; ring
      refine ⟨by rw [hpre_eq, hp_succ, inContact_def, Pair.snd_p02, Pair.fst_p02, hw2',
        norm_smul_e₀2]; norm_num, ?_, ?_, hz_succ⟩
      · rw [hpre_eq, hp_succ, otherPairsInterior_def]
        intro q hq; cases q with
        | p01 =>
          rw [Pair.snd_p01, Pair.fst_p01, hw1, norm_smul_e₀2, abs_neg, abs_of_pos (by linarith)]
          linarith
        | p02 => exact absurd rfl hq
        | p12 =>
          rw [Pair.snd_p12, Pair.fst_p12, hw12, norm_smul_e₀2, abs_of_pos (by linarith)]; linarith
      · rw [hpre_eq, hp_succ, Pair.fst_p02, Pair.snd_p02, normalVel_def, freeFlow_vel, hv2,
          contactDir_pos_smul_e₀2 one_pos hw2', inner_smul_left, starRingEnd_apply, star_trivial,
          inner_e₀2_self]; linarith
    · have hn1 : Even (n + 1) := by
        rcases Nat.even_or_odd n with he | ⟨k, hk⟩
        · exact absurd he hn
        · exact ⟨k + 1, by omega⟩
      have hp_succ : collinearPair (n + 1) = .p01 := collinearPair_of_even hn1
      rcases (freeFlow_collinearState_vecs n τ).2 hn with ⟨hw1, hw2, hw12⟩
      rcases (collinearState_rel n).2 hn with ⟨_, _, hv1, _⟩
      have hw1' : (freeFlow τ (collinearState n)).pos 1 -
          (freeFlow τ (collinearState n)).pos 0 = (-1 : ℝ) • e₀2 := by rw [hw1]; congr 1; ring
      refine ⟨by rw [hpre_eq, hp_succ, inContact_def, Pair.snd_p01, Pair.fst_p01, hw1',
        norm_smul_e₀2]; norm_num, ?_, ?_, hz_succ⟩
      · rw [hpre_eq, hp_succ, otherPairsInterior_def]
        intro q hq; cases q with
        | p01 => exact absurd rfl hq
        | p02 =>
          rw [Pair.snd_p02, Pair.fst_p02, hw2, norm_smul_e₀2, abs_of_pos (by linarith)]; linarith
        | p12 =>
          rw [Pair.snd_p12, Pair.fst_p12, hw12, norm_smul_e₀2, abs_of_pos (by linarith)]; linarith
      · rw [hpre_eq, hp_succ, Pair.fst_p01, Pair.snd_p01, normalVel_def, freeFlow_vel, hv1,
          contactDir_neg_smul_e₀2 one_pos hw1', inner_smul_left, inner_neg_right,
          starRingEnd_apply, star_trivial, inner_e₀2_self]; linarith

/-- Genuine two-dimensional self-similar collinear collapse at `r = 1 / 20` and `τStar = 16 / 11`
with finite maximal gaps for `(0, 1)` and `(0, 2)` and alternating `(0, 1) → (0, 2)` transitions,
along which `tang₂ = 0`, so both `tang₂ =o[atTop] (-eta₂)` and `tang₂ =O[atTop] (-eta₂)` hold
unless collinearity (`tang₂ = 0` or `⟪ω₁Bar, ω₂Bar⟫ = -1`) is excluded. -/
theorem counterexample_prop3_3_tangVel_not_bigO :
    IsInelasticCollapse (1 / 20) collinearCollapseTraj (16 / 11) collinearTime collinearPair ∧
    HasFiniteMaxGap collinearPair .p01 ∧
    HasFiniteMaxGap collinearPair .p02 ∧
    (∀ n, collinearPair (2 * n) = .p01 ∧ collinearPair (2 * n + 1) = .p02) ∧
    (fun n ↦ (CollisionState.ofState (collinearCollapseTraj (collinearTime (2 * n)))).tang₂)
      =o[Filter.atTop]
      (fun n ↦ -(CollisionState.ofState (collinearCollapseTraj (collinearTime (2 * n)))).eta₂) ∧
    (fun n ↦ (CollisionState.ofState (collinearCollapseTraj (collinearTime (2 * n)))).tang₂)
      =O[Filter.atTop]
      (fun n ↦
        -(CollisionState.ofState (collinearCollapseTraj (collinearTime (2 * n)))).eta₂) := by
  have hcollapse :
      IsInelasticCollapse (1 / 20) collinearCollapseTraj (16 / 11) collinearTime collinearPair :=
    ⟨by norm_num, by norm_num, isHardSphereFlowOn_collinearCollapseTraj, tendsto_collinearTime⟩
  have htang_zero : ∀ n : ℕ,
      (CollisionState.ofState (collinearCollapseTraj (collinearTime (2 * n)))).tang₂ = 0 := by
    intro n
    rw [collinearCollapseTraj_at_time]
    rcases (collinearState_rel (2 * n)).1 ⟨n, by ring⟩ with ⟨_, hp2, _, hv2⟩
    have hpos : 0 < 1 + (1 / 8 : ℝ) ^ (2 * n) := by positivity
    rw [CollisionState.ofState_tang₂, tangVel_def, normalVel_def, hv2,
      contactDir_pos_smul_e₀2 hpos hp2, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_e₀2_self, mul_one, sub_self]
  have ho :
      (fun n ↦ (CollisionState.ofState (collinearCollapseTraj (collinearTime (2 * n)))).tang₂)
        =o[Filter.atTop]
        (fun n ↦
          -(CollisionState.ofState (collinearCollapseTraj (collinearTime (2 * n)))).eta₂) := by
    rw [funext htang_zero]
    exact Asymptotics.isLittleO_zero _ _
  exact ⟨hcollapse, hasFiniteMaxGap_collinearPair_p01, hasFiniteMaxGap_collinearPair_p02,
    fun n ↦ ⟨collinearPair_two_mul n, collinearPair_two_mul_add_one n⟩, ho, ho.isBigO⟩

end CollinearCollapseCounterexample

/-! ### 2. Lower bound on `-⟪ω₁Bar, ω₂Bar⟫` and reversed angle inequality counterexample -/

section ReversedThetaBoundCounterexample

private theorem tendsto_nat_add_left (N : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ N + m) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩

private theorem not_pos_of_sub_two_le {δ : ℝ} (hδ : 0 < δ) {y : ℕ → ℝ}
    (hy_pos : ∀ k, 0 < y k) (hy_rec : ∀ k, y (k + 2) ≤ (2 - δ) * y (k + 1) - y k) :
    False := by
  have hstep : ∀ k, y (k + 2) - y (k + 1) ≤ (y (k + 1) - y k) - δ * y (k + 1) := fun k ↦ by
    linarith [hy_rec k]
  have hstep_lt : ∀ k, y (k + 2) - y (k + 1) < y (k + 1) - y k := fun k ↦ by
    linarith [hstep k, mul_pos hδ (hy_pos (k + 1))]
  have hex_drop : ∃ k₀ : ℕ, y (k₀ + 1) < y k₀ := by
    by_contra hmono
    push Not at hmono
    have hy0_le : ∀ k, y 0 ≤ y k := fun k ↦ by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (hmono k)
    have hdec : ∀ k : ℕ, y (k + 1) - y k ≤ (y 1 - y 0) - k * (δ * y 0) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hm := mul_le_mul_of_nonneg_left (hy0_le (k + 1)) hδ.le
        push_cast; linarith [hstep k]
    have hδy0 : 0 < δ * y 0 := mul_pos hδ (hy_pos 0)
    rcases exists_nat_gt ((y 1 - y 0) / (δ * y 0)) with ⟨K, hK⟩
    linarith [hdec K, hmono K, (div_lt_iff₀ hδy0).mp hK]
  rcases hex_drop with ⟨k₀, hk₀⟩
  let c : ℝ := y k₀ - y (k₀ + 1)
  have hc : 0 < c := sub_pos.mpr hk₀
  have hdiff_le : ∀ j : ℕ, y (k₀ + j + 1) - y (k₀ + j) ≤ -c := fun j ↦ by
    induction j with
    | zero => simp only [Nat.add_zero]; dsimp only [c]; linarith
    | succ j ih =>
      rw [show k₀ + (j + 1) + 1 = k₀ + j + 2 by omega, show k₀ + (j + 1) = k₀ + j + 1 by omega]
      exact (hstep_lt (k₀ + j)).le.trans ih
  have hy_upper : ∀ j : ℕ, y (k₀ + j) ≤ y k₀ - j * c := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show k₀ + (j + 1) = k₀ + j + 1 by omega]; push_cast; linarith [hdiff_le j]
  rcases exists_nat_gt (y k₀ / c) with ⟨J, hJ⟩
  linarith [hy_upper J, hy_pos (k₀ + J), (div_lt_iff₀ hc).mp hJ]

private theorem alternating_collapse_reduced_orbit {d : ℕ} {r τStar : ℝ}
    {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair} {ω₁Bar ω₂Bar : EuclideanSpace ℝ (Fin d)}
    (h : IsInelasticCollapse r z τStar t p) {N : ℕ}
    (hp : ∀ k : ℕ, p (N + 2 * k) = .p01 ∧ p (N + 2 * k + 1) = .p02)
    (hω₁ : Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) Filter.atTop (nhds ω₁Bar))
    (hω₂ : Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) Filter.atTop (nhds ω₂Bar)) :
    ∃ c : ℕ → CollisionState d,
      (∀ m : ℕ, (c m).IsNextCollision02) ∧
      (∀ m : ℕ, c (m + 1) = (collisionMap r (c m)).swap) ∧
      Filter.Tendsto (fun m ↦ (c m).sep) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun m ↦ -⟪(c m).ω₁, (c m).ω₂⟫) Filter.atTop (nhds (-⟪ω₁Bar, ω₂Bar⟫)) := by
  classical
  have hp_even : ∀ m : ℕ, Even m → p (N + m) = .p01 ∧ p (N + m + 1) = .p02 := by
    rintro m ⟨k, rfl⟩; rw [show N + (k + k) = N + 2 * k by omega]; exact hp k
  have hp_odd : ∀ m : ℕ, ¬ Even m → p (N + m) = .p02 ∧ p (N + m + 1) = .p01 := by
    intro m hm; rcases Nat.even_or_odd m with he | ⟨k, rfl⟩
    · exact absurd he hm
    · refine ⟨(hp k).2, ?_⟩
      rw [show N + (2 * k + 1) + 1 = N + 2 * (k + 1) by omega]; exact (hp _).1
  let c : ℕ → CollisionState d := fun m ↦
    if Even m then CollisionState.ofState (z (t (N + m)))
    else CollisionState.ofState ((z (t (N + m))).perm (Equiv.swap 1 2))
  refine ⟨c, fun m ↦ ?_, fun m ↦ ?_, ?_, ?_⟩
  · by_cases hm : Even m
    · rcases hp_even m hm with ⟨hp0, hp1⟩
      simp only [c, hm, ↓reduceIte]
      have hadm := CollisionState.isAdmissible_ofState_of_otherPairsInterior
        (hp0 ▸ h.flow.inContact_at (N + m)) (hp0 ▸ h.flow.otherPairsInterior_at (N + m))
      have hη₁ : 0 < (CollisionState.ofState (z (t (N + m)))).eta₁ := by
        rw [CollisionState.ofState_eta₁]
        simpa [hp0] using h.flow.normalVel_at_pos h.r_pos (N + m)
      have hdt := flowStep_dt_eq_collisionTime h.flow hp0 hp1
      exact ⟨hadm, hη₁, hdt.2.1, hdt.2.2⟩
    · rcases hp_odd m hm with ⟨hp0, hp1⟩
      simp only [c, hm, ↓reduceIte]
      have hperm := h.flow.perm (Equiv.swap 1 2)
      have hp0' : (p (N + m)).mapPerm (Equiv.swap 1 2) = .p01 := by rw [hp0]; rfl
      have hp1' : (p (N + m + 1)).mapPerm (Equiv.swap 1 2) = .p02 := by rw [hp1]; rfl
      have hadm := CollisionState.isAdmissible_ofState_of_otherPairsInterior
        (hp0' ▸ hperm.inContact_at (N + m)) (hp0' ▸ hperm.otherPairsInterior_at (N + m))
      have hη₁ : 0 < (CollisionState.ofState ((z (t (N + m))).perm (Equiv.swap 1 2))).eta₁ := by
        rw [CollisionState.ofState_eta₁]
        simpa [hp0'] using hperm.normalVel_at_pos h.r_pos (N + m)
      have hdt := flowStep_dt_eq_collisionTime hperm hp0' hp1'
      exact ⟨hadm, hη₁, hdt.2.1, hdt.2.2⟩
  · by_cases hm : Even m
    · rcases hp_even m hm with ⟨hp0, hp1⟩
      have hm1 : ¬ Even (m + 1) := by rcases hm with ⟨k, rfl⟩; rintro ⟨j, hj⟩; omega
      simp only [c, hm, hm1, ↓reduceIte]
      exact flowStep_eq_collisionMap_swap h.flow hp0 hp1
    · rcases hp_odd m hm with ⟨hp0, hp1⟩
      have hm1 : Even (m + 1) := by
        rcases Nat.even_or_odd m with he | ⟨k, rfl⟩
        · exact absurd he hm
        · exact ⟨k + 1, by omega⟩
      simp only [c, hm, hm1, ↓reduceIte]
      exact flowStep_eq_collisionMap_swap_of_p02 h.flow hp0 hp1
  · have hp01_inf : infCollides p .p01 := fun M ↦ ⟨N + 2 * M, by omega, (hp M).1⟩
    have hp02_inf : infCollides p .p02 := fun M ↦ ⟨N + 2 * M + 1, by omega, (hp M).2⟩
    have hs1 := (h.tendsto_sep_sub_one_of_infCollides hp01_inf).comp (tendsto_nat_add_left N)
    have hs2 := (h.tendsto_sep_sub_one_of_infCollides hp02_inf).comp (tendsto_nat_add_left N)
    rw [Metric.tendsto_atTop] at hs1 hs2 ⊢
    intro ε hε
    rcases hs1 ε hε with ⟨M₁, hM₁⟩
    rcases hs2 ε hε with ⟨M₂, hM₂⟩
    refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
    have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hs2' : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    dsimp only [c]; split_ifs with he
    · simpa [Function.comp_def, Pair.snd_p02, Pair.fst_p02] using
        hM₂ m ((le_max_right _ _).trans hm)
    · simpa [Function.comp_def, ThreeBodyState.perm_pos, hs0, hs2', Pair.snd_p01, Pair.fst_p01]
        using hM₁ m ((le_max_left _ _).trans hm)
  · have hi1 : Filter.Tendsto
        (fun m ↦ -⟪contactDir (z (t (N + m))).pos 0 1, contactDir (z (t (N + m))).pos 0 2⟫)
        Filter.atTop (nhds (-⟪ω₁Bar, ω₂Bar⟫)) :=
      ((hω₁.comp (tendsto_nat_add_left N)).inner (hω₂.comp (tendsto_nat_add_left N))).neg
    refine hi1.congr fun m ↦ ?_
    have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hs1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
    have hs2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    dsimp only [c]; split_ifs with he
    · simp
    · have hc1 : contactDir ((z (t (N + m))).perm (Equiv.swap 1 2)).pos 0 1 =
          contactDir (z (t (N + m))).pos 0 2 := by
        simpa [hs0, hs2] using contactDir_perm (Equiv.swap 1 2) (z (t (N + m))) 0 2
      have hc2 : contactDir ((z (t (N + m))).perm (Equiv.swap 1 2)).pos 0 2 =
          contactDir (z (t (N + m))).pos 0 1 := by
        simpa [hs0, hs1] using contactDir_perm (Equiv.swap 1 2) (z (t (N + m))) 0 1
      simp only [CollisionState.ofState_ω₁, CollisionState.ofState_ω₂, hc1, hc2,
        real_inner_comm (contactDir (z (t (N + m))).pos 0 2)]

/-- Along any inelastic collapse that eventually alternates between `(0, 1)` and `(0, 2)`,
the limiting contact vectors `ω₁Bar` and `ω₂Bar` satisfy
`4 * Real.sqrt r / (1 + r) ≤ -⟪ω₁Bar, ω₂Bar⟫`. -/
theorem four_mul_sqrt_div_le_neg_inner_of_alternating_collapse {d : ℕ} {r τStar : ℝ}
    {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair} {ω₁Bar ω₂Bar : EuclideanSpace ℝ (Fin d)}
    (h : IsInelasticCollapse r z τStar t p)
    (halt : ∃ N : ℕ, ∀ k : ℕ, p (N + 2 * k) = .p01 ∧ p (N + 2 * k + 1) = .p02)
    (hω₁ : Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) Filter.atTop (nhds ω₁Bar))
    (hω₂ : Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) Filter.atTop (nhds ω₂Bar)) :
    4 * Real.sqrt r / (1 + r) ≤ -⟪ω₁Bar, ω₂Bar⟫ := by
  rcases halt with ⟨N, hp⟩
  rcases alternating_collapse_reduced_orbit h hp hω₁ hω₂ with
    ⟨c, hc_next, hc_step, hsep_tend, hinner_tend⟩
  let x : ℕ → ℝ := fun m ↦ (1 + (c m).sep) * Real.sqrt (1 - (c m).zkParam) * (-(c m).eta₂)
  have hx_pos : ∀ m : ℕ, 0 < x m := fun m ↦
    mul_pos (mul_pos (by linarith [(hc_next m).sep_pos])
      (Real.sqrt_pos.mpr (hc_next m).one_sub_zkParam_pos)) (neg_pos.mpr (hc_next m).eta₂_neg)
  let A : ℕ → ℝ := fun m ↦
    (1 + (c (m + 2)).sep) * ((1 + r) / 2 * (-⟪(c (m + 2)).ω₁, (c (m + 2)).ω₂⟫))
  have hx_rec : ∀ m : ℕ, x (m + 2) ≤ A m * x (m + 1) - r * x m := by
    intro m
    have hm0 := hc_next m; have hm1 := hc_next (m + 1); have hm2 := hc_next (m + 2)
    have heta1 : (c (m + 1)).eta₁ = r * x m := by
      rw [hc_step m, CollisionState.swap_eta₁, collisionMap_eta₂_collSpec r hm0]
      dsimp only [x]; ring
    have hsep2 : nextSep (c (m + 1)) = (c (m + 2)).sep := by
      rw [hc_step (m + 1), CollisionState.swap_sep, collisionMap_sep]
    have hω_inner : -⟪(collisionMap r (c (m + 1))).ω₂, (collisionMap r (c (m + 1))).ω₁⟫ =
        -⟪(c (m + 2)).ω₁, (c (m + 2)).ω₂⟫ := by
      rw [hc_step (m + 1), CollisionState.swap_ω₁, CollisionState.swap_ω₂]
    have heta2 : (c (m + 2)).eta₂ =
        (r * x m) / (1 + (c (m + 2)).sep) -
          (1 + r) / 2 * (-⟪(c (m + 2)).ω₁, (c (m + 2)).ω₂⟫) * x (m + 1) +
          collisionTime (c (m + 1)) * ‖(c (m + 1)).vel₁‖ ^ 2 / (1 + (c (m + 2)).sep) := by
      conv_lhs => rw [show m + 2 = m + 1 + 1 from rfl, hc_step (m + 1), CollisionState.swap_eta₂]
      rw [collisionMap_eta₁_collSpec r hm1, heta1, hsep2, hω_inner]; dsimp only [x]; ring
    have hpos_sep2 : 0 < 1 + (c (m + 2)).sep := by linarith [hm2.sep_pos]
    have hrem : 0 ≤ collisionTime (c (m + 1)) * ‖(c (m + 1)).vel₁‖ ^ 2 / (1 + (c (m + 2)).sep) :=
      div_nonneg (mul_nonneg (collisionTime_pos hm1).le (sq_nonneg _)) hpos_sep2.le
    have hneg_eta2 : -(c (m + 2)).eta₂ ≤
        (1 + r) / 2 * (-⟪(c (m + 2)).ω₁, (c (m + 2)).ω₂⟫) * x (m + 1) -
          (r * x m) / (1 + (c (m + 2)).sep) := by linarith [heta2]
    have hsqrt_le : Real.sqrt (1 - (c (m + 2)).zkParam) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [CollisionState.zkParam_nonneg hm2.sep_pos.le]
    have hx2_le : x (m + 2) ≤ (1 + (c (m + 2)).sep) * (-(c (m + 2)).eta₂) := by
      dsimp only [x]
      simpa using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt_le hpos_sep2.le) (neg_pos.mpr hm2.eta₂_neg).le
    calc x (m + 2)
        ≤ (1 + (c (m + 2)).sep) * (-(c (m + 2)).eta₂) := hx2_le
      _ ≤ (1 + (c (m + 2)).sep) *
            ((1 + r) / 2 * (-⟪(c (m + 2)).ω₁, (c (m + 2)).ω₂⟫) * x (m + 1) -
              (r * x m) / (1 + (c (m + 2)).sep)) :=
          mul_le_mul_of_nonneg_left hneg_eta2 hpos_sep2.le
      _ = A m * x (m + 1) - r * x m := by dsimp only [A]; field_simp [hpos_sep2.ne']
  have hA_tend : Filter.Tendsto A Filter.atTop (nhds ((1 + r) / 2 * (-⟪ω₁Bar, ω₂Bar⟫))) := by
    have hshift : Filter.Tendsto (fun m : ℕ ↦ m + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have hlim : (1 + r) / 2 * (-⟪ω₁Bar, ω₂Bar⟫) =
        (1 + 0) * ((1 + r) / 2 * (-⟪ω₁Bar, ω₂Bar⟫)) := by ring
    rw [hlim]
    exact (tendsto_const_nhds.add (hsep_tend.comp hshift)).mul
      ((hinner_tend.comp hshift).const_mul ((1 + r) / 2))
  by_contra hlt; push Not at hlt
  have hr0 : 0 < r := h.r_pos
  let s : ℝ := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr0
  have hs_sq : s ^ 2 = r := Real.sq_sqrt hr0.le
  have hα_lt : (1 + r) / 2 * (-⟪ω₁Bar, ω₂Bar⟫) < 2 * s := by
    have hmul := mul_lt_mul_of_pos_left hlt (show 0 < (1 + r) / 2 by linarith)
    have hid : (1 + r) / 2 * (4 * s / (1 + r)) = 2 * s := by
      field_simp [show 1 + r ≠ 0 by linarith]; ring
    dsimp only [s] at hid ⊢; linarith
  let ε : ℝ := (2 * s - (1 + r) / 2 * (-⟪ω₁Bar, ω₂Bar⟫)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  rcases (Metric.tendsto_atTop.mp hA_tend) ε hε with ⟨M, hM⟩
  have hA_le : ∀ k : ℕ, A (M + k) ≤ 2 * s - ε := fun k ↦ by
    have hdist := hM (M + k) (by omega)
    rw [Real.dist_eq] at hdist
    have hub := (abs_lt.mp hdist).2; dsimp only [ε] at hub ⊢; linarith
  let y : ℕ → ℝ := fun k ↦ x (M + k) / s ^ k
  have hy_pos : ∀ k : ℕ, 0 < y k := fun k ↦ div_pos (hx_pos (M + k)) (pow_pos hs_pos k)
  let δ : ℝ := ε / s
  have hδ : 0 < δ := div_pos hε hs_pos
  have hy_rec : ∀ k : ℕ, y (k + 2) ≤ (2 - δ) * y (k + 1) - y k := fun k ↦ by
    have h1 : x (M + k + 2) ≤ (2 * s - ε) * x (M + k + 1) - s ^ 2 * x (M + k) := by
      have hmul := mul_le_mul_of_nonneg_right (hA_le k) (hx_pos (M + k + 1)).le
      rw [hs_sq]; linarith [hx_rec (M + k)]
    have hdiv := div_le_div_of_nonneg_right h1 (pow_pos hs_pos (k + 2)).le
    have hε_eq : ε = δ * s := by dsimp only [δ]; exact (div_mul_cancel₀ ε hs_pos.ne').symm
    have hrhs : ((2 * s - ε) * x (M + k + 1) - s ^ 2 * x (M + k)) / s ^ (k + 2) =
        (2 - δ) * (x (M + k + 1) / s ^ (k + 1)) - x (M + k) / s ^ k := by
      rw [hε_eq, pow_add, pow_succ]; field_simp [hs_pos.ne']; ring
    dsimp only [y]
    rw [show M + (k + 2) = M + k + 2 by omega, show M + (k + 1) = M + k + 1 by omega]
    exact hdiv.trans_eq hrhs
  exact not_pos_of_sub_two_le hδ hy_pos hy_rec

/-- For every ambient dimension `d ≥ 2`, the parameters `r = 1 / 20`,
`θ₀ = Real.arccos (-(2 * Real.sqrt r / (1 + r)))`, and `δθ = Real.sqrt r / (1 + r)` satisfy
`0 < r < 9 - 4 * Real.sqrt 5`, `θ₀ ∈ (π / 2, π]`,
`0 < -Real.cos θ₀ < 2 * r ^ (1 / 3) * (1 + r ^ (1 / 3)) / (1 + r)`, `0 < δθ`, and geometric
realizability of `-Real.cos θ₀` by unit vectors in `EuclideanSpace ℝ (Fin d)`, yet no
inelastic collapse on `ThreeBodyState d` that eventually alternates between `(0, 1)` and `(0, 2)`
can achieve `|(-⟪ω₁Bar, ω₂Bar⟫) - (-Real.cos θ₀)| ≤ δθ`. -/
theorem counterexample_thm4_1_reversed_theta_bound {d : ℕ} (hd : 2 ≤ d) :
    let r : ℝ := 1 / 20
    let θ₀ : ℝ := Real.arccos (-(2 * Real.sqrt r / (1 + r)))
    let δθ : ℝ := Real.sqrt r / (1 + r)
    0 < r ∧ r < 9 - 4 * Real.sqrt 5 ∧
    θ₀ ∈ Set.Ioc (Real.pi / 2) Real.pi ∧
    0 < -Real.cos θ₀ ∧
    -Real.cos θ₀ < 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) ∧
    0 < δθ ∧
    (∃ u₁ u₂ : EuclideanSpace ℝ (Fin d),
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ -⟪u₁, u₂⟫ = -Real.cos θ₀) ∧
    ¬ ∃ (z : ℝ → ThreeBodyState d) (τStar : ℝ) (t : ℕ → ℝ) (p : ℕ → Pair)
        (ω₁Bar ω₂Bar : EuclideanSpace ℝ (Fin d)),
        IsInelasticCollapse r z τStar t p ∧
        (∃ N : ℕ, ∀ k : ℕ, p (N + 2 * k) = .p01 ∧ p (N + 2 * k + 1) = .p02) ∧
        Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) Filter.atTop (nhds ω₁Bar) ∧
        Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) Filter.atTop (nhds ω₂Bar) ∧
        |(-⟪ω₁Bar, ω₂Bar⟫) - (-Real.cos θ₀)| ≤ δθ := by
  intro r θ₀ δθ
  have hr0 : 0 < r := by norm_num [r]
  have hr1 : r < 9 - 4 * Real.sqrt 5 := by
    have hs5 : Real.sqrt 5 < 179 / 80 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    dsimp only [r]; linarith
  have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hden_pos : 0 < 1 + r := by linarith
  let c₀ : ℝ := 2 * Real.sqrt r / (1 + r)
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos two_pos hs_pos) hden_pos
  have hc₀_lt_four : c₀ < 4 * Real.sqrt r / (1 + r) := by
    dsimp only [c₀]; exact div_lt_div_of_pos_right (by linarith) hden_pos
  have hfour_lt_bound :
      4 * Real.sqrt r / (1 + r) < 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) :=
    four_mul_sqrt_div_lt hr0 hr1
  have hc₀_lt_one : c₀ < 1 :=
    (hc₀_lt_four.trans hfour_lt_bound).trans (two_mul_rpow_one_third_div_lt_one hr0 hr1)
  have hθ_eq : θ₀ = Real.arccos (-c₀) := rfl
  have hcos : Real.cos θ₀ = -c₀ := by
    rw [hθ_eq]; exact Real.cos_arccos (by linarith) (by linarith)
  have hneg_cos : -Real.cos θ₀ = c₀ := by rw [hcos, neg_neg]
  have hθ_gt : Real.pi / 2 < θ₀ := by
    rw [hθ_eq, ← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by linarith) (by linarith) (by norm_num)
  have hδ_pos : 0 < δθ := div_pos hs_pos hden_pos
  have hgeom : ∃ u₁ u₂ : EuclideanSpace ℝ (Fin d),
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ -⟪u₁, u₂⟫ = -Real.cos θ₀ := by
    let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
    have hi_ne : i₀ ≠ i₁ := by intro h; simp [i₀, i₁] at h
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
    let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
    have h01 : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, PiLp.inner_apply, hi_ne]
    let u₂ : EuclideanSpace ℝ (Fin d) := (-c₀) • e₀ + Real.sqrt (1 - c₀ ^ 2) • e₁
    have hu₂_sq : ‖u₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, he₀, he₁, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, h01, Real.sq_sqrt (by nlinarith)]; ring
    refine ⟨e₀, u₂, he₀, by nlinarith [norm_nonneg u₂], ?_⟩
    rw [hneg_cos]; dsimp only [u₂]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      he₀, h01]; ring
  refine ⟨hr0, hr1, ⟨hθ_gt, Real.arccos_le_pi _⟩, by rw [hneg_cos]; exact hc₀_pos,
    by rw [hneg_cos]; exact hc₀_lt_four.trans hfour_lt_bound, hδ_pos, hgeom, ?_⟩
  rintro ⟨z, τStar, t, p, ω₁Bar, ω₂Bar, hcoll, halt, hω₁, hω₂, habs⟩
  have hlb := four_mul_sqrt_div_le_neg_inner_of_alternating_collapse hcoll halt hω₁ hω₂
  have hub : -⟪ω₁Bar, ω₂Bar⟫ - (-Real.cos θ₀) ≤ δθ := (abs_le.mp habs).2
  rw [hneg_cos] at hub; dsimp only [c₀, δθ] at hub
  have h4 : 4 * Real.sqrt r / (1 + r) = 4 * (Real.sqrt r / (1 + r)) := by ring
  have h2 : 2 * Real.sqrt r / (1 + r) = 2 * (Real.sqrt r / (1 + r)) := by ring
  linarith

end ReversedThetaBoundCounterexample

/-! ### 3. Basis orientation sign convention in the equilateral limiting velocity matrix -/

section PositiveInnerBasisCounterexample

/-- First canonical equilateral unit vector `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def equilateralUnit₁ : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

theorem equilateralUnit₁_def :
    equilateralUnit₁ = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

/-- Second canonical equilateral unit vector `(1 / 2, √3 / 2)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def equilateralUnit₂ : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (Real.sqrt 3 / 2) • EuclideanSpace.single 1 1

theorem equilateralUnit₂_def :
    equilateralUnit₂ =
      (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (Real.sqrt 3 / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

/-- Third equilateral unit vector `ω₂ - ω₁ = (-1 / 2, √3 / 2)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def equilateralUnit₃ : EuclideanSpace ℝ (Fin 2) :=
  equilateralUnit₂ - equilateralUnit₁

theorem equilateralUnit₃_def :
    equilateralUnit₃ = equilateralUnit₂ - equilateralUnit₁ := by rfl

private theorem norm_equilateralUnit₁ : ‖equilateralUnit₁‖ = 1 := by
  simp [equilateralUnit₁_def, PiLp.norm_single]

private theorem norm_equilateralUnit₂ : ‖equilateralUnit₂‖ = 1 := by
  have hsq : ‖equilateralUnit₂‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [equilateralUnit₂_def, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [norm_nonneg equilateralUnit₂]

private theorem norm_equilateralUnit₂_sub : ‖equilateralUnit₂ - equilateralUnit₁‖ = 1 := by
  have hsq : ‖equilateralUnit₂ - equilateralUnit₁‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [equilateralUnit₁_def, equilateralUnit₂_def, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [norm_nonneg (equilateralUnit₂ - equilateralUnit₁)]

private noncomputable def posEquilateralPlaneVec :
    Fin 4 → planeSpanSubspace equilateralUnit₁ equilateralUnit₂
  | 0 => equilateralPlaneBasis norm_equilateralUnit₁ norm_equilateralUnit₂
      norm_equilateralUnit₂_sub 0
  | 1 => equilateralPlaneBasis norm_equilateralUnit₁ norm_equilateralUnit₂
      norm_equilateralUnit₂_sub 1
  | 2 => equilateralPlaneBasis norm_equilateralUnit₁ norm_equilateralUnit₂
      norm_equilateralUnit₂_sub 2
  | 3 => -equilateralPlaneBasis norm_equilateralUnit₁ norm_equilateralUnit₂
      norm_equilateralUnit₂_sub 3

private theorem linearIndependent_posEquilateralPlaneVec :
    LinearIndependent ℝ posEquilateralPlaneVec := by
  let b := equilateralPlaneBasis norm_equilateralUnit₁ norm_equilateralUnit₂
    norm_equilateralUnit₂_sub
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  rw [Fin.sum_univ_four] at hg
  let g' : Fin 4 → ℝ := ![g 0, g 1, g 2, -g 3]
  have hg' : ∑ i : Fin 4, g' i • b i = 0 := by
    rw [Fin.sum_univ_four]; simpa [g', posEquilateralPlaneVec, b] using hg
  have hzero := Fintype.linearIndependent_iff.mp b.linearIndependent g' hg'
  intro i; fin_cases i
  · simpa [g'] using hzero 0
  · simpa [g'] using hzero 1
  · simpa [g'] using hzero 2
  · have h3 : -g 3 = 0 := by simpa [g'] using hzero 3
    dsimp; linarith

private theorem top_le_span_posEquilateralPlaneVec :
    ⊤ ≤ Submodule.span ℝ (Set.range posEquilateralPlaneVec) := by
  let b := equilateralPlaneBasis norm_equilateralUnit₁ norm_equilateralUnit₂
    norm_equilateralUnit₂_sub
  refine b.span_eq.symm.le.trans (Submodule.span_le.mpr ?_)
  rintro x ⟨i, rfl⟩; fin_cases i
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩
  · simpa [posEquilateralPlaneVec, b] using
      Submodule.neg_mem _ (Submodule.subset_span (s := Set.range posEquilateralPlaneVec) ⟨3, rfl⟩)

/-- Four-element basis `((ω₁, 0), (ω₁⊥, 0), (0, ω₂), (0, ω₂⊥+))` of
`planeSpanSubspace equilateralUnit₁ equilateralUnit₂` using the positive-inner-product unit
vector `ω₂⊥+ = -equilateralPerp₂ equilateralUnit₁ equilateralUnit₂`. -/
noncomputable def posEquilateralPlaneBasis :
    Module.Basis (Fin 4) ℝ (planeSpanSubspace equilateralUnit₁ equilateralUnit₂) :=
  Module.Basis.mk linearIndependent_posEquilateralPlaneVec top_le_span_posEquilateralPlaneVec

@[simp]
theorem coe_posEquilateralPlaneBasis_zero :
    ((posEquilateralPlaneBasis 0 : planeSpanSubspace equilateralUnit₁ equilateralUnit₂) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = (equilateralUnit₁, 0) := by
  simp [posEquilateralPlaneBasis, posEquilateralPlaneVec]

@[simp]
theorem coe_posEquilateralPlaneBasis_one :
    ((posEquilateralPlaneBasis 1 : planeSpanSubspace equilateralUnit₁ equilateralUnit₂) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =
      (equilateralPerp₁ equilateralUnit₁ equilateralUnit₂, 0) := by
  simp [posEquilateralPlaneBasis, posEquilateralPlaneVec]

@[simp]
theorem coe_posEquilateralPlaneBasis_two :
    ((posEquilateralPlaneBasis 2 : planeSpanSubspace equilateralUnit₁ equilateralUnit₂) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = (0, equilateralUnit₂) := by
  simp [posEquilateralPlaneBasis, posEquilateralPlaneVec]

@[simp]
theorem coe_posEquilateralPlaneBasis_three :
    ((posEquilateralPlaneBasis 3 : planeSpanSubspace equilateralUnit₁ equilateralUnit₂) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =
      (0, -equilateralPerp₂ equilateralUnit₁ equilateralUnit₂) := by
  simp [posEquilateralPlaneBasis, posEquilateralPlaneVec]

/-- On the equilateral unit vectors `equilateralUnit₁, equilateralUnit₂, equilateralUnit₃` in
`EuclideanSpace ℝ (Fin 2)` at `r = 1 / 2`, the vector
`ω₂PerpPos = -equilateralPerp₂ equilateralUnit₁ equilateralUnit₂` is the unique unit vector in
`span {ω₁, ω₂}` orthogonal to `ω₂` satisfying `0 < ⟪ω₂PerpPos, ω₁⟫`, and in the corresponding
basis `posEquilateralPlaneBasis` both the matrix identity with `restrictedLimitingMat (1 / 2)`
and membership of `(0, 1, 0, 1)` in the `1`-eigenspace of `restrictedLimitingOp` fail. -/
theorem counterexample_thm3_5_pos_inner_basis :
    let r : ℝ := 1 / 2
    let ω₁ := equilateralUnit₁
    let ω₂ := equilateralUnit₂
    let ω₃ := equilateralUnit₃
    let ω₁Perp := equilateralPerp₁ ω₁ ω₂
    let ω₂PerpPos := -equilateralPerp₂ ω₁ ω₂
    0 < r ∧ r < 1 ∧
    ‖ω₁‖ = 1 ∧ ‖ω₂‖ = 1 ∧ ‖ω₂ - ω₁‖ = 1 ∧ ω₃ = ω₂ - ω₁ ∧
    ω₁Perp ∈ Submodule.span ℝ {ω₁, ω₂} ∧ ‖ω₁Perp‖ = 1 ∧
    ⟪ω₁Perp, ω₁⟫ = 0 ∧ 0 < ⟪ω₁Perp, ω₂⟫ ∧
    ω₂PerpPos ∈ Submodule.span ℝ {ω₁, ω₂} ∧ ‖ω₂PerpPos‖ = 1 ∧
    ⟪ω₂PerpPos, ω₂⟫ = 0 ∧ 0 < ⟪ω₂PerpPos, ω₁⟫ ∧
    (∀ v : EuclideanSpace ℝ (Fin 2),
      v ∈ Submodule.span ℝ {ω₁, ω₂} → ‖v‖ = 1 → ⟪v, ω₂⟫ = 0 → 0 < ⟪v, ω₁⟫ → v = ω₂PerpPos) ∧
    LinearMap.toMatrix posEquilateralPlaneBasis posEquilateralPlaneBasis
        (restrictedLimitingOp r ω₁ ω₂ ω₃ equilateralUnit₃_def) ≠ restrictedLimitingMat r ∧
    posEquilateralPlaneBasis 1 + posEquilateralPlaneBasis 3 ∉
      Module.End.eigenspace (restrictedLimitingOp r ω₁ ω₂ ω₃ equilateralUnit₃_def) 1 := by
  intro r ω₁ ω₂ ω₃ ω₁Perp ω₂PerpPos
  have h₁ : ‖ω₁‖ = 1 := norm_equilateralUnit₁
  have h₂ : ‖ω₂‖ = 1 := norm_equilateralUnit₂
  have h₃ : ‖ω₂ - ω₁‖ = 1 := norm_equilateralUnit₂_sub
  have hs3_pos : 0 < Real.sqrt 3 / 2 := by positivity
  have hp1_pos : 0 < ⟪ω₁Perp, ω₂⟫ := by rw [inner_equilateralPerp₁_right h₁ h₂ h₃]; exact hs3_pos
  have hp2_mem : ω₂PerpPos ∈ Submodule.span ℝ {ω₁, ω₂} :=
    Submodule.neg_mem _ (equilateralPerp₂_mem_span ω₁ ω₂)
  have hp2_norm : ‖ω₂PerpPos‖ = 1 := by
    dsimp only [ω₂PerpPos]; rw [norm_neg]; exact norm_equilateralPerp₂ h₁ h₂ h₃
  have hp2_orth : ⟪ω₂PerpPos, ω₂⟫ = 0 := by
    dsimp only [ω₂PerpPos]; rw [inner_neg_left, inner_equilateralPerp₂_right h₁ h₂ h₃, neg_zero]
  have hp2_inner : ⟪ω₂PerpPos, ω₁⟫ = Real.sqrt 3 / 2 := by
    dsimp only [ω₂PerpPos]; rw [inner_neg_left, inner_equilateralPerp₂_left h₁ h₂ h₃, neg_neg]
  have hunique : ∀ v : EuclideanSpace ℝ (Fin 2),
      v ∈ Submodule.span ℝ {ω₁, ω₂} → ‖v‖ = 1 → ⟪v, ω₂⟫ = 0 → 0 < ⟪v, ω₁⟫ → v = ω₂PerpPos := by
    intro v hv_span hv_norm hv_orth hv_pos
    rcases Submodule.mem_span_pair.mp hv_span with ⟨a, b, hv_eq⟩
    have hω₁_decomp : ω₁ = (1 / 2 : ℝ) • ω₂ + (Real.sqrt 3 / 2) • ω₂PerpPos := by
      dsimp only [ω₂PerpPos]; rw [smul_neg, ← sub_eq_add_neg]; exact equilateral_ω₁_eq ω₁ ω₂
    have hv_decomp : v = (a / 2 + b) • ω₂ + (a * (Real.sqrt 3 / 2)) • ω₂PerpPos := by
      rw [← hv_eq, hω₁_decomp]; module
    have h22 : ⟪ω₂, ω₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
    have ha_b : a / 2 + b = 0 := by
      have h0 := hv_orth
      rw [hv_decomp, inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply,
        star_trivial, starRingEnd_apply, star_trivial, h22, hp2_orth] at h0
      linarith
    let c : ℝ := a * (Real.sqrt 3 / 2)
    have hv_c : v = c • ω₂PerpPos := by rw [hv_decomp, ha_b, zero_smul, zero_add]
    have hc_abs : |c| = 1 := by
      have hn := hv_norm
      rw [hv_c, norm_smul, hp2_norm, Real.norm_eq_abs, mul_one] at hn
      exact hn
    have hc_pos : 0 < c := by
      have hi := hv_pos
      rw [hv_c, inner_smul_left, starRingEnd_apply, star_trivial, hp2_inner] at hi
      exact (mul_pos_iff_of_pos_right hs3_pos).mp hi
    rw [hv_c, (abs_of_pos hc_pos).symm.trans hc_abs, one_smul]
  let b := equilateralPlaneBasis h₁ h₂ h₃
  let B := posEquilateralPlaneBasis
  let T := restrictedLimitingOp r ω₁ ω₂ ω₃ equilateralUnit₃_def
  have hb1 : B 1 = b 1 := by simp [B, b, posEquilateralPlaneBasis, posEquilateralPlaneVec]
  have hb3 : B 3 = -b 3 := by simp [B, b, posEquilateralPlaneBasis, posEquilateralPlaneVec]
  have heig_not_mem : B 1 + B 3 ∉ Module.End.eigenspace T 1 := by
    intro hmem
    rw [eigenspace_restrictedLimitingOp_one (by norm_num : 0 < r) (by norm_num : r < 1)
      h₁ h₂ h₃ equilateralUnit₃_def, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    rw [hb1, hb3] at hc
    change c • (b 1 + b 3) = b 1 + -b 3 at hc
    have h1 := congrArg (fun x ↦ b.repr x 1) hc
    have h3 := congrArg (fun x ↦ b.repr x 3) hc
    simp at h1 h3; linarith
  have hmat_ne : LinearMap.toMatrix B B T ≠ restrictedLimitingMat r := by
    intro hmat_eq
    let u := B 1 + B 3
    have hu_repr : B.equivFun u = ![0, 1, 0, 1] := by
      ext i; simp only [u, map_add, Pi.add_apply, Module.Basis.equivFun_self]
      fin_cases i <;> simp
    have hmul := LinearMap.toMatrix_mulVec_repr B B T u
    change (LinearMap.toMatrix B B T).mulVec (B.equivFun u) = B.equivFun (T u) at hmul
    rw [hmat_eq, hu_repr, mulVec_restrictedLimitingMat_eigenvec_one r, ← hu_repr] at hmul
    have hTu : T u = (1 : ℝ) • u := by
      rw [one_smul]; exact B.equivFun.injective hmul.symm
    exact heig_not_mem (Module.End.mem_eigenspace_iff.mpr hTu)
  exact ⟨by norm_num [r], by norm_num [r], h₁, h₂, h₃, equilateralUnit₃_def,
    equilateralPerp₁_mem_span ω₁ ω₂, norm_equilateralPerp₁ h₁ h₂ h₃,
    inner_equilateralPerp₁_left h₁ h₂ h₃, hp1_pos, hp2_mem, hp2_norm, hp2_orth,
    by rw [hp2_inner]; exact hs3_pos, hunique, hmat_ne, heig_not_mem⟩

end PositiveInnerBasisCounterexample

/-! ### 4. Coefficient `(1 + r)^2 / 2` vs `(1 + r)^2 / 4` in post-collisional squared speed -/

section NormSqVel₁CoeffCounterexample

/-- On the genuine two-dimensional benchmark state `witnessState2D` at restitution coefficient
`r = 1 / 2`, where `witnessState2D.IsNextCollision02` holds and pair `(1, 2)` stays strictly
separated throughout `[0, collisionTime witnessState2D]`, the post-collisional squared speed
`‖(collisionMap (1 / 2) witnessState2D).vel₁‖ ^ 2` does not satisfy the formula with third-term
coefficient `(1 + r) ^ 2 / 2`. -/
theorem counterexample_eq4_12_normSq_vel₁_coeff :
    let r : ℝ := 1 / 2
    0 < r ∧ r < 1 ∧
    witnessState2D.IsNextCollision02 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (collisionTime witnessState2D),
      1 < ‖(1 + witnessState2D.sep) • witnessState2D.ω₂ - witnessState2D.ω₁ +
        t • (witnessState2D.vel₂ - witnessState2D.vel₁)‖) ∧
    ‖(collisionMap r witnessState2D).vel₁‖ ^ 2 ≠
      ‖witnessState2D.vel₁‖ ^ 2 -
        (1 + r) * ⟪witnessState2D.vel₂, (collisionMap r witnessState2D).ω₂⟫ *
          ⟪witnessState2D.vel₁, (collisionMap r witnessState2D).ω₂⟫ +
        (1 + r) ^ 2 / 2 * ⟪witnessState2D.vel₂, (collisionMap r witnessState2D).ω₂⟫ ^ 2 := by
  intro r
  rcases witness_2d_collisionMap_agreement r with ⟨hnext, _, _, _, hsep12, _⟩
  refine ⟨by norm_num [r], by norm_num [r], hnext, hsep12, ?_⟩
  intro heq
  have hexact := collisionMap_normSq_vel₁ r hnext
  have hneg : ⟪witnessState2D.vel₂, (collisionMap r witnessState2D).ω₂⟫ < 0 := by
    rw [collisionMap_ω₂]; exact inner_vel₂_nextDir_neg hnext
  have hsq_pos : 0 < ⟪witnessState2D.vel₂, (collisionMap r witnessState2D).ω₂⟫ ^ 2 :=
    sq_pos_of_neg hneg
  have hdiff : ((1 + r) ^ 2 / 2 - (1 + r) ^ 2 / 4) *
      ⟪witnessState2D.vel₂, (collisionMap r witnessState2D).ω₂⟫ ^ 2 = 0 := by
    linarith [heq, hexact]
  have hcoeff : (1 + r) ^ 2 / 2 - (1 + r) ^ 2 / 4 = 9 / 16 := by norm_num [r]
  rw [hcoeff] at hdiff
  linarith

end NormSqVel₁CoeffCounterexample

end Papers.arxiv_2402_13803
