/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. S. Savchuk, M. S. Alkousa, A. S.
   Shushko, A. A. Vyguzov, F. S. Stonyakin, D. A. Pasechnyuk, A. V. Gasnikov, "Accelerated
   Bregman gradient methods for relatively smooth and relatively Lipschitz continuous
   minimization problems", arXiv:2411.16743, https://arxiv.org/abs/2411.16743. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16743.AccBPGM
public import Papers.arxiv_2411_16743.AIBM

/-!
# Counterexamples for Source Statement Discrepancies

Compiling genuine-carrier counterexamples demonstrating that the unscaled inexactness terms in
printed Lemma 4.4 (Eq. (42)), Theorem 4.5 (Eq. (46)), Lemma 5.2, Corollary 5.3, and Theorem 5.4,
as well as the printed signs in Eq. (8), fail under the standing assumptions of
`arXiv:2411.16743`, motivating the repaired factor-of-`2` bounds in `AccBPGM.lean` and
`AIBM.lean` and the standard sign convention in `Defs.lean`. See `README.md#formalization-notes`
for the full summary.

## Main declarations

- `Papers.arxiv_2411_16743.erratum_accBPGM2_counterexample`: joint counterexample refuting
  printed Lemma 4.4 (Eq. (42)) and printed Theorem 4.5 (Eq. (46)) on `ℝ`.
- `Papers.arxiv_2411_16743.erratum_aibm_counterexample`: joint counterexample refuting printed
  Lemma 5.2, printed Corollary 5.3, and printed Theorem 5.4 on `ℝ`.
- `Papers.arxiv_2411_16743.printedGeneralizedKLDiv`,
  `Papers.arxiv_2411_16743.printedNegEntropicPotential`,
  `Papers.arxiv_2411_16743.erratum_printed_kl_counterexample`: counterexample showing that the
  printed formula in Eq. (8) (`main.tex:155-157`) violates `V(x, x) = 0`,
  `V(x, y) ≥ 0`, and convexity of the potential `d`.

## Source correspondence (`main.tex`)

- Lemma 4.4 Eq. (42) (`main.tex:657`) and Theorem 4.5 Eq. (46) (`main.tex:705`):
  `erratum_accBPGM2_counterexample`.
- Lemma 5.2 (`main.tex:920`), Corollary 5.3 (`main.tex:994`),
  and Theorem 5.4 (`main.tex:1028`): `erratum_aibm_counterexample`.
- Eq. (8) (`main.tex:155-157`): `erratum_printed_kl_counterexample`.
-/

public section

open Filter Set Finset BigOperators

namespace Papers.arxiv_2411_16743

section InexactnessCounterexamples

private noncomputable def ceObj (x : ℝ) : ℝ := (3 / 2 : ℝ) * x ^ 2

private noncomputable def ceProx (x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2

private noncomputable def ceOracleVal (y : ℝ) : ℝ :=
  if y = 0 then -(1 / 8 : ℝ) else ceObj y - 1

private noncomputable def ceOracleGrad (y : ℝ) : StrongDual ℝ ℝ :=
  if y = 0 then (-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ
  else (3 * y) • ContinuousLinearMap.id ℝ ℝ

private lemma ceOracleVal_zero : ceOracleVal 0 = -(1 / 8 : ℝ) := by simp [ceOracleVal]

private lemma ceOracleVal_of_ne {y : ℝ} (hy : y ≠ 0) : ceOracleVal y = ceObj y - 1 := by
  simp [ceOracleVal, hy]

private lemma ceOracleGrad_zero (v : ℝ) : ceOracleGrad 0 v = -(1 / 2 : ℝ) * v := by
  simp [ceOracleGrad]

private lemma ceOracleGrad_of_ne {y : ℝ} (hy : y ≠ 0) (v : ℝ) :
    ceOracleGrad y v = 3 * y * v := by
  simp [ceOracleGrad, hy]

private lemma ceProx_eq_half_norm_sq :
    ceProx = fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  ext x
  simp [ceProx, Real.norm_eq_abs, sq_abs]

private lemma bregmanDiv_ceProx (x y : ℝ) :
    bregmanDiv ceProx x y = (1 / 2 : ℝ) * (x - y) ^ 2 := by
  change bregmanDivergence ceProx x y = (1 / 2 : ℝ) * (x - y) ^ 2
  rw [ceProx_eq_half_norm_sq, bregmanDivergence_half_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma ceObj_convexOn : ConvexOn ℝ (Set.univ : Set ℝ) ceObj := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [ceObj, smul_eq_mul]
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc
      a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = a * (1 - a) * u ^ 2 + b * (1 - b) * v ^ 2 - 2 * a * b * u * v := by ring
      _ = a * b * u ^ 2 + b * a * v ^ 2 - 2 * a * b * u * v := by
          rw [show 1 - a = b by linarith, show 1 - b = a by linarith]
      _ = a * b * (u - v) ^ 2 := by ring
  linarith [show 0 ≤ a * b * (u - v) ^ 2 by positivity]

private lemma ceProx_strongConvexOn : StrongConvexOn (Set.univ : Set ℝ) 1 ceProx := by
  rw [ceProx_eq_half_norm_sq]
  exact Optimization.strongConvexOn_half_norm_sq convex_univ

private lemma ceProx_diff (z : ℝ) : DifferentiableAt ℝ ceProx z := by
  have hd : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * (w * w))
      ((1 / 2 : ℝ) * (1 * id z + id z * 1)) z :=
    ((hasDerivAt_id z).mul (hasDerivAt_id z)).const_mul (1 / 2 : ℝ)
  have heq : (fun w : ℝ ↦ (1 / 2 : ℝ) * (w * w)) = ceProx := by
    ext w
    simp [ceProx, pow_two]
  rw [heq] at hd
  exact hd.differentiableAt

private lemma ceProx_triangularScaling : HasTriangularScaling (Set.univ : Set ℝ) 2 ceProx := by
  change Optimization.HasTriangularScalingOn (Set.univ : Set ℝ) 2 ceProx
  rw [ceProx_eq_half_norm_sq]
  exact Optimization.hasTriangularScalingOn_half_norm_sq Set.univ

private lemma ceOracle_isInexact :
    IsInexactOracle (Set.univ : Set ℝ) 1 4 ceProx ceObj ceOracleVal ceOracleGrad := by
  refine Optimization.isInexactBregmanOracleOn_iff.mpr fun x _ y _ ↦ ?_
  change 0 ≤ ceObj x - (ceOracleVal y + ceOracleGrad y (x - y)) ∧
    ceObj x - (ceOracleVal y + ceOracleGrad y (x - y)) ≤ 4 * bregmanDiv ceProx x y + 1
  rw [bregmanDiv_ceProx]
  by_cases hy : y = 0
  · subst hy
    rw [ceOracleVal_zero, ceOracleGrad_zero]
    simp only [ceObj, sub_zero]
    constructor
    · nlinarith [sq_nonneg (x + 1 / 6)]
    · nlinarith [sq_nonneg (x - 1 / 2)]
  · rw [ceOracleVal_of_ne hy, ceOracleGrad_of_ne hy]
    simp only [ceObj]
    constructor
    · nlinarith [sq_nonneg (x - y)]
    · nlinarith [sq_nonneg (x - y)]

/-- **Counterexample to printed Lemma 4.4 (Eq. (42), `main.tex:657`) and printed
Theorem 4.5 (Eq. (46), `main.tex:705`)**: on `E = ℝ`, `Q = Set.univ`,
`d(x) = (1 / 2) x^2`, `f(x) = (3 / 2) x^2` (`4`-relatively smooth with minimizer `x_* = 0`),
there exist a `(1, 4)`-inexact oracle and a valid `AccBPGM-2` trajectory (`γ = 2`, `δ = 1`,
`L_1 = 1 / 2 < 2 L`, `x_0 = 0`, `x_1 = 1`) for which both unscaled printed inequalities fail
(`7 / 4 ≤ 1` and `3 / 2 ≤ 1`). -/
theorem erratum_accBPGM2_counterexample :
    ∃ (P : BregmanProblem (E := ℝ)) (fδ : ℝ → ℝ) (gδ : ℝ → StrongDual ℝ ℝ)
      (alg : AccBPGM2Iterates P.Q P.d fδ gδ),
      alg.θ = canonicalTheta alg.γ ∧ alg.γ ∈ Set.Ioc (1 : ℝ) 2 ∧
      (0 : ℝ) < 4 ∧ alg.LSeq 1 ≤ 2 * (4 : ℝ) ∧ 0 ≤ alg.δ ∧
      IsInexactOracle P.Q alg.δ 4 P.d P.f fδ gδ ∧
      HasTriangularScaling P.Q alg.γ P.d ∧
      (0 : ℝ) ∈ P.Q ∧ IsMinOn P.f P.Q 0 ∧
      ¬ ((1 / alg.θ 0 ^ alg.γ) * (P.f (alg.x 1) - P.f 0) +
          alg.LSeq 1 * bregmanDiv P.d 0 (alg.z 1) ≤
        ((1 - alg.θ 0) / alg.θ 0 ^ alg.γ) * (P.f (alg.x 0) - P.f 0) +
          alg.LSeq 1 * bregmanDiv P.d 0 (alg.z 0) + alg.δ / alg.θ 0 ^ alg.γ) ∧
      ¬ (P.f (alg.x 1) - P.f 0 ≤
        2 * (4 : ℝ) * (alg.γ / (alg.γ + ((1 : ℕ) : ℝ) - 1)) ^ alg.γ *
          bregmanDiv P.d 0 (alg.x 0) +
        (2 * (((1 : ℕ) : ℝ) - 1) * (4 : ℝ) + 1) * alg.δ) := by
  let P : BregmanProblem (E := ℝ) :=
    { Q := Set.univ
      f := ceObj
      d := ceProx
      hQ_closed := isClosed_univ
      hQ_conv := convex_univ
      hf_conv := ceObj_convexOn
      hd_sc := ceProx_strongConvexOn
      hd_diff := fun z _ ↦ ceProx_diff z }
  let θSeq : ℕ → ℝ := canonicalTheta 2
  let LSeq : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 / 2 else (2 : ℝ) ^ (2 * k + 1) / θSeq (k - 1)
  have hγ2 : (2 : ℝ) ∈ Set.Ioc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hθ0 : θSeq 0 = 1 := canonicalTheta_zero (by norm_num)
  have hθ_mem : ∀ k, θSeq k ∈ Set.Ioc (0 : ℝ) 1 := fun k ↦ (canonicalTheta_spec hγ2 k).1
  have hθ_rec : ∀ k, (1 - θSeq (k + 1)) / θSeq (k + 1) ^ (2 : ℝ) ≤ 1 / θSeq k ^ (2 : ℝ) :=
    fun k ↦ (canonicalTheta_spec hγ2 k).2.2
  let xzSeq : ℕ → ℝ × ℝ := fun k ↦
    Nat.rec (0, 0) (fun m p ↦
      if m = 0 then (1, 1)
      else
        let ym := (1 - θSeq m) * p.1 + θSeq m * p.2
        let zm1 := p.2 - 3 * ym / (2 : ℝ) ^ (2 * m + 3)
        let xm1 := (1 - θSeq m) * p.1 + θSeq m * zm1
        (xm1, zm1)) k
  let xSeq : ℕ → ℝ := fun k ↦ (xzSeq k).1
  let zSeq : ℕ → ℝ := fun k ↦ (xzSeq k).2
  let ySeq : ℕ → ℝ := fun k ↦ (1 - θSeq k) * xSeq k + θSeq k * zSeq k
  have hx0_eq : xSeq 0 = 0 := rfl
  have hz0_eq : zSeq 0 = 0 := rfl
  have hx1_eq : xSeq 1 = 1 := rfl
  have hz1_eq : zSeq 1 = 1 := rfl
  have hxz_bounds : ∀ k ≥ 1,
      1 / 2 + (1 / 2 : ℝ) ^ (2 * k + 1) ≤ xSeq k ∧ xSeq k ≤ 1 ∧
      1 / 2 + (1 / 2 : ℝ) ^ (2 * k + 1) ≤ zSeq k ∧ zSeq k ≤ 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [hx1_eq, hz1_eq]
      norm_num
    | succ m hm ihm =>
      have hm_ne : m ≠ 0 := by omega
      have hθm_pos : 0 < θSeq m := (hθ_mem m).1
      have hθm_le : θSeq m ≤ 1 := (hθ_mem m).2
      have h1m_nn : 0 ≤ 1 - θSeq m := sub_nonneg.mpr hθm_le
      have hy_lo : 1 / 2 + (1 / 2 : ℝ) ^ (2 * m + 1) ≤ ySeq m := by
        dsimp only [ySeq]
        nlinarith [ihm.1, ihm.2.2.1]
      have hy_hi : ySeq m ≤ 1 := by
        dsimp only [ySeq]
        nlinarith [ihm.2.1, ihm.2.2.2]
      have hy_nn : 0 ≤ ySeq m := by
        have : 0 ≤ (1 / 2 : ℝ) ^ (2 * m + 1) := by positivity
        linarith
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 3) := by positivity
      have hz_succ : zSeq (m + 1) = zSeq m - 3 * ySeq m / (2 : ℝ) ^ (2 * m + 3) := by
        simp [zSeq, xzSeq, hm_ne, ySeq, xSeq]
      have hx_succ : xSeq (m + 1) = (1 - θSeq m) * xSeq m + θSeq m * zSeq (m + 1) := by
        simp [xSeq, zSeq, xzSeq, hm_ne]
      have hz_lo : 1 / 2 + (1 / 2 : ℝ) ^ (2 * (m + 1) + 1) ≤ zSeq (m + 1) := by
        rw [hz_succ]
        have hdiv_le : 3 * ySeq m / (2 : ℝ) ^ (2 * m + 3) ≤ 3 / (2 : ℝ) ^ (2 * m + 3) :=
          div_le_div_of_nonneg_right (by linarith) hpow_pos.le
        have hpow_rel : (1 / 2 : ℝ) ^ (2 * m + 1) - 3 / (2 : ℝ) ^ (2 * m + 3) =
            (1 / 2 : ℝ) ^ (2 * (m + 1) + 1) := by
          rw [one_div_pow, one_div_pow]
          have h1 : (2 : ℝ) ^ (2 * (m + 1) + 1) = 4 * (2 : ℝ) ^ (2 * m + 1) := by ring
          have h2 : (2 : ℝ) ^ (2 * m + 3) = 4 * (2 : ℝ) ^ (2 * m + 1) := by ring
          rw [h1, h2]
          have hne : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
          field_simp [hne]
          ring
        linarith [ihm.2.2.1]
      have hz_hi : zSeq (m + 1) ≤ 1 := by
        rw [hz_succ]
        have hdiv_nn : 0 ≤ 3 * ySeq m / (2 : ℝ) ^ (2 * m + 3) := by positivity
        linarith [ihm.2.2.2]
      have hx_lo : 1 / 2 + (1 / 2 : ℝ) ^ (2 * (m + 1) + 1) ≤ xSeq (m + 1) := by
        rw [hx_succ]
        have hpow_le : (1 / 2 : ℝ) ^ (2 * (m + 1) + 1) ≤ (1 / 2 : ℝ) ^ (2 * m + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        nlinarith [ihm.1]
      have hx_hi : xSeq (m + 1) ≤ 1 := by
        rw [hx_succ]
        nlinarith [ihm.2.1]
      exact ⟨hx_lo, hx_hi, hz_lo, hz_hi⟩
  have hy_pos : ∀ k ≥ 1, 0 < ySeq k := fun k hk ↦ by
    have hθk_pos : 0 < θSeq k := (hθ_mem k).1
    have hθk_le : θSeq k ≤ 1 := (hθ_mem k).2
    have h1k_nn : 0 ≤ 1 - θSeq k := sub_nonneg.mpr hθk_le
    have hx_lo : 0 < xSeq k := by
      have : 0 < (1 / 2 : ℝ) ^ (2 * k + 1) := by positivity
      linarith [(hxz_bounds k hk).1]
    have hz_lo : 0 < zSeq k := by
      have : 0 < (1 / 2 : ℝ) ^ (2 * k + 1) := by positivity
      linarith [(hxz_bounds k hk).2.2.1]
    dsimp only [ySeq]
    nlinarith
  have hx_ne : ∀ k ≥ 1, xSeq k ≠ 0 := fun k hk ↦ by
    have : 0 < (1 / 2 : ℝ) ^ (2 * k + 1) := by positivity
    linarith [(hxz_bounds k hk).1]
  have hL_adapt : ∀ k, (θSeq (k + 1) / θSeq k) ^ (2 : ℝ) ≤ LSeq (k + 1) := by
    intro k
    cases k with
    | zero =>
      have h1 : θSeq 1 = 2 / 3 := by
        rw [show θSeq 1 = canonicalTheta 2 1 from rfl, canonicalTheta_def]
        norm_num
      rw [h1, hθ0]
      simp only [LSeq, Nat.reduceLeDiff, ↓reduceIte]
      norm_num
    | succ m =>
      have hθk : 0 < θSeq (m + 1) := (hθ_mem (m + 1)).1
      have hθk_le : θSeq (m + 1) ≤ 1 := (hθ_mem (m + 1)).2
      have hθk1 : 0 < θSeq (m + 2) := (hθ_mem (m + 2)).1
      have hdiv_le : θSeq (m + 2) / θSeq (m + 1) ≤ 1 :=
        (div_le_one hθk).mpr (canonicalTheta_spec hγ2 (m + 1)).2.1
      have hpow : (θSeq (m + 2) / θSeq (m + 1)) ^ (2 : ℝ) ≤ 1 :=
        Real.rpow_le_one (div_nonneg hθk1.le hθk.le) hdiv_le (by norm_num)
      have hL_ge1 : 1 ≤ LSeq (m + 2) := by
        have hsub1 : m + 2 - 1 = m + 1 := rfl
        have hsub2 : 2 * (m + 2) + 1 = 2 * (m + 1) + 3 := by omega
        simp only [LSeq, show ¬ (m + 2 ≤ 1) by omega, hsub1, hsub2, ↓reduceIte]
        have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (m + 1) + 3) := one_le_pow₀ (by norm_num)
        exact (one_le_div hθk).mpr (by linarith)
      linarith
  let alg : AccBPGM2Iterates P.Q P.d ceOracleVal ceOracleGrad :=
    { x := xSeq
      z := zSeq
      θ := θSeq
      LSeq := LSeq
      δ := 1
      γ := 2
      hx0 := trivial
      hz0 := rfl
      hθ0 := hθ0
      hθ_mem := hθ_mem
      hθ_rec := hθ_rec
      hL1 := by simp [LSeq]
      hL_pos := fun k ↦ by
        simp only [LSeq]
        split_ifs
        · norm_num
        · exact div_pos (by positivity) (hθ_mem _).1
      hL_adapt := hL_adapt
      hL_mono := fun k hk ↦ by
        rcases eq_or_lt_of_le hk with rfl | hgt
        · simp only [LSeq, Nat.le_refl, show ¬ (2 ≤ 1) by omega, ↓reduceIte]
          have hθ1_pos : 0 < θSeq 1 := (hθ_mem 1).1
          have hθ1_le : θSeq 1 ≤ 1 := (hθ_mem 1).2
          have : (1 / 2 : ℝ) ≤ 32 / θSeq 1 := by
            rw [le_div_iff₀ hθ1_pos]
            linarith
          norm_num at this ⊢
          exact this
        · have hk_not_le : ¬ (k ≤ 1) := by omega
          have hk1_not_le : ¬ (k + 1 ≤ 1) := by omega
          simp only [LSeq, hk_not_le, hk1_not_le, Nat.add_sub_cancel, ↓reduceIte]
          have hθ_pos : 0 < θSeq k := (hθ_mem k).1
          have hθ_anti : θSeq k ≤ θSeq (k - 1) := by
            have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
            rw [← hsub]
            exact (canonicalTheta_spec hγ2 (k - 1)).2.1
          have hpow_le : (2 : ℝ) ^ (2 * k + 1) ≤ (2 : ℝ) ^ (2 * (k + 1) + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact div_le_div₀ (by positivity) hpow_le hθ_pos hθ_anti
      hz_mem := fun _ ↦ trivial
      hz_min := fun k w _ ↦ by
        cases k with
        | zero =>
          change oracleLin ceOracleGrad ceOracleVal ((1 - θSeq 0) • xSeq 0 + θSeq 0 • zSeq 0)
              (zSeq 1) + θSeq 0 ^ ((2 : ℝ) - 1) * LSeq 1 * bregmanDiv ceProx (zSeq 1) (zSeq 0) ≤
            oracleLin ceOracleGrad ceOracleVal ((1 - θSeq 0) • xSeq 0 + θSeq 0 • zSeq 0) w +
              θSeq 0 ^ ((2 : ℝ) - 1) * LSeq 1 * bregmanDiv ceProx w (zSeq 0)
          rw [hx0_eq, hz0_eq, hz1_eq, hθ0]
          simp only [oracleLin_def, bregmanDiv_ceProx, LSeq, Nat.le_refl, ↓reduceIte,
            sub_self, zero_mul, one_mul, zero_add, sub_zero, smul_eq_mul]
          rw [ceOracleVal_zero, ceOracleGrad_zero, ceOracleGrad_zero]
          norm_num
          nlinarith [sq_nonneg (w - 1)]
        | succ m =>
          have hm2_le : ¬ (m + 2 ≤ 1) := by omega
          have hsub1 : m + 2 - 1 = m + 1 := rfl
          have hsub2 : 2 * (m + 2) + 1 = 2 * (m + 1) + 3 := by omega
          have hθ_pos : 0 < θSeq (m + 1) := (hθ_mem (m + 1)).1
          have hy_ne : ySeq (m + 1) ≠ 0 := (hy_pos (m + 1) (Nat.succ_pos m)).ne'
          change oracleLin ceOracleGrad ceOracleVal (ySeq (m + 1)) (zSeq (m + 2)) +
            θSeq (m + 1) ^ ((2 : ℝ) - 1) * LSeq (m + 2) *
              bregmanDiv ceProx (zSeq (m + 2)) (zSeq (m + 1)) ≤
            oracleLin ceOracleGrad ceOracleVal (ySeq (m + 1)) w +
            θSeq (m + 1) ^ ((2 : ℝ) - 1) * LSeq (m + 2) * bregmanDiv ceProx w (zSeq (m + 1))
          simp only [oracleLin_def, bregmanDiv_ceProx, LSeq, hm2_le, hsub1, hsub2, ↓reduceIte]
          rw [ceOracleGrad_of_ne hy_ne, ceOracleGrad_of_ne hy_ne]
          have hpow1 : θSeq (m + 1) ^ ((2 : ℝ) - 1) = θSeq (m + 1) := by
            norm_num
          rw [hpow1]
          have hθL : θSeq (m + 1) * ((2 : ℝ) ^ (2 * (m + 1) + 3) / θSeq (m + 1)) =
              (2 : ℝ) ^ (2 * (m + 1) + 3) :=
            mul_div_cancel₀ _ hθ_pos.ne'
          rw [hθL]
          have hz_succ : zSeq (m + 2) =
              zSeq (m + 1) - 3 * ySeq (m + 1) / (2 : ℝ) ^ (2 * (m + 1) + 3) := by
            simp [zSeq, xzSeq, ySeq, xSeq]
          have h3y : 3 * ySeq (m + 1) =
              (2 : ℝ) ^ (2 * (m + 1) + 3) * (zSeq (m + 1) - zSeq (m + 2)) := by
            have hpow_ne : (2 : ℝ) ^ (2 * (m + 1) + 3) ≠ 0 := by positivity
            rw [hz_succ]
            field_simp [hpow_ne]
            ring
          rw [h3y]
          have hdiff_id :
              ((2 : ℝ) ^ (2 * (m + 1) + 3) * (zSeq (m + 1) - zSeq (m + 2)) * (w - ySeq (m + 1)) +
                (2 : ℝ) ^ (2 * (m + 1) + 3) * ((1 / 2 : ℝ) * (w - zSeq (m + 1)) ^ 2)) -
              ((2 : ℝ) ^ (2 * (m + 1) + 3) * (zSeq (m + 1) - zSeq (m + 2)) *
                  (zSeq (m + 2) - ySeq (m + 1)) +
                (2 : ℝ) ^ (2 * (m + 1) + 3) * ((1 / 2 : ℝ) * (zSeq (m + 2) - zSeq (m + 1)) ^ 2)) =
              (2 : ℝ) ^ (2 * (m + 1) + 2) * (w - zSeq (m + 2)) ^ 2 := by
            have h24 : (2 : ℝ) ^ (2 * (m + 1) + 3) = 2 * (2 : ℝ) ^ (2 * (m + 1) + 2) := by ring
            rw [h24]
            ring
          have hsq : 0 ≤ (2 : ℝ) ^ (2 * (m + 1) + 2) * (w - zSeq (m + 2)) ^ 2 := by positivity
          linarith
      hx_upd := fun k ↦ by
        cases k with
        | zero =>
          change xSeq 1 = (1 - θSeq 0) • xSeq 0 + θSeq 0 • zSeq 1
          rw [hx0_eq, hx1_eq, hz1_eq, hθ0]
          norm_num
        | succ m =>
          simp [xSeq, zSeq, xzSeq, smul_eq_mul]
      hexit := fun k ↦ by
        cases k with
        | zero =>
          change ceOracleVal (xSeq 1) ≤
            oracleLin ceOracleGrad ceOracleVal ((1 - θSeq 0) • xSeq 0 + θSeq 0 • zSeq 0)
              (xSeq 1) +
            LSeq 1 * bregmanDiv ceProx (xSeq 1) ((1 - θSeq 0) • xSeq 0 + θSeq 0 • zSeq 0) + 1
          rw [hx0_eq, hz0_eq, hx1_eq, hθ0]
          simp only [oracleLin_def, bregmanDiv_ceProx, LSeq, Nat.le_refl, ↓reduceIte,
            sub_self, zero_mul, one_mul, zero_add, sub_zero, smul_eq_mul]
          rw [ceOracleVal_of_ne one_ne_zero, ceOracleVal_zero, ceOracleGrad_zero]
          norm_num [ceObj]
        | succ m =>
          have hm2_le : ¬ (m + 2 ≤ 1) := by omega
          have hsub1 : m + 2 - 1 = m + 1 := rfl
          have hsub2 : 2 * (m + 2) + 1 = 2 * (m + 1) + 3 := by omega
          have hx2_ne : xSeq (m + 2) ≠ 0 := hx_ne (m + 2) (by omega)
          have hy_ne : ySeq (m + 1) ≠ 0 := (hy_pos (m + 1) (Nat.succ_pos m)).ne'
          change ceOracleVal (xSeq (m + 2)) ≤
            oracleLin ceOracleGrad ceOracleVal (ySeq (m + 1)) (xSeq (m + 2)) +
            LSeq (m + 2) * bregmanDiv ceProx (xSeq (m + 2)) (ySeq (m + 1)) + 1
          simp only [oracleLin_def, bregmanDiv_ceProx, LSeq, hm2_le, hsub1, hsub2, ↓reduceIte]
          rw [ceOracleVal_of_ne hx2_ne, ceOracleVal_of_ne hy_ne, ceOracleGrad_of_ne hy_ne]
          simp only [ceObj]
          have hL_ge3 : (3 : ℝ) ≤ (2 : ℝ) ^ (2 * (m + 1) + 3) / θSeq (m + 1) := by
            have hθ_pos : 0 < θSeq (m + 1) := (hθ_mem (m + 1)).1
            have hθ_le : θSeq (m + 1) ≤ 1 := (hθ_mem (m + 1)).2
            rw [le_div_iff₀ hθ_pos]
            have h16 : (32 : ℝ) ≤ (2 : ℝ) ^ (2 * (m + 1) + 3) := by
              calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
                _ ≤ (2 : ℝ) ^ (2 * (m + 1) + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          have hsq : 0 ≤ (1 / 2 : ℝ) * (xSeq (m + 2) - ySeq (m + 1)) ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hL_ge3 hsq,
            sq_nonneg (xSeq (m + 2) - ySeq (m + 1))] }
  refine ⟨P, ceOracleVal, ceOracleGrad, alg, rfl, hγ2, by norm_num, ?_, ?_,
    ceOracle_isInexact, ceProx_triangularScaling, trivial, fun z _ ↦ ?_, ?_, ?_⟩
  · simp only [alg, LSeq, Nat.reduceLeDiff, ↓reduceIte]
    norm_num
  · simp only [alg]
    norm_num
  · change ceObj 0 ≤ ceObj z
    simp only [ceObj]
    nlinarith [sq_nonneg z]
  · simp only [alg, P, hx0_eq, hz0_eq, hx1_eq, hz1_eq, hθ0, bregmanDiv_ceProx, ceObj, LSeq,
      Nat.le_refl, ↓reduceIte]
    norm_num
  · simp only [alg, P, hx0_eq, hx1_eq, bregmanDiv_ceProx, ceObj]
    norm_num

/-- **Counterexample to printed Lemma 5.2 (`main.tex:920`),
printed Corollary 5.3 (`main.tex:994`), and printed Theorem 5.4
(`main.tex:1028`)**: on `E = ℝ`, `Q = Set.univ`, `d(x) = (1 / 2) x^2`,
`f(x) = (3 / 2) x^2` (`4`-relatively smooth with minimizer `x_* = 0`), there exist a
`(1, 4)`-inexact oracle and a valid `AIBMIterates` trajectory (`p = 1`, `γ = 2`, `δ_k = 1`,
`L_0 = 1 / 2`, `L_k = 8 ^ k` (`k ≥ 1`), `α_0 = B_0 = A_0 = 2`, `x_0 = 0`, `y_0 = z_0 = 1`) for
which all three unscaled printed inequalities fail at `k = 0` (`3 ≤ -3 / 4`, `3 / 2 ≤ 1`, and
`3 / 2 ≤ 1`). -/
theorem erratum_aibm_counterexample :
    ∃ (f d : ℝ → ℝ) (fδ : ℕ → ℝ → ℝ) (gδ : ℕ → ℝ → StrongDual ℝ ℝ)
      (it : AIBMIterates (Set.univ : Set ℝ) d fδ gδ),
      Convex ℝ (Set.univ : Set ℝ) ∧ ConvexOn ℝ (Set.univ : Set ℝ) f ∧
      ConvexOn ℝ (Set.univ : Set ℝ) d ∧ (∀ z ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ d z) ∧
      d (it.x 0) = 0 ∧ HasTriangularScaling (Set.univ : Set ℝ) it.γ d ∧
      (∀ i : ℕ, IsInexactOracle (Set.univ : Set ℝ) (it.δSeq i) 4 d f (fδ i) (gδ i)) ∧
      (0 : ℝ) ∈ (Set.univ : Set ℝ) ∧ IsMinOn f (Set.univ : Set ℝ) 0 ∧
      ¬ (it.A 0 * f (it.y 0) - ∑ i ∈ Finset.range 1, it.B i * it.δSeq i ≤
        psiEst d fδ gδ it.α it.x 0 (it.z 0)) ∧
      ¬ (f (it.y 0) - f 0 ≤
        d 0 / it.A 0 + (1 / it.A 0) * ∑ i ∈ Finset.range 1, it.B i * it.δSeq i) ∧
      ¬ (f (it.y 0) - f 0 ≤
        16 * (0 : ℝ) / ((0 : ℝ) + 2) ^ ((it.p - 1) * (it.γ - 1) + 1) * (1 / 2 : ℝ) +
          ((0 : ℝ) + 2 * it.p) ^ (it.p - 1) * 1) := by
  let αSeq : ℕ → ℝ := fun k ↦ if k = 0 then 2 else 1 / (8 : ℝ) ^ k
  let zSeq : ℕ → ℝ := fun k ↦
    Nat.rec 1 (fun m zm ↦ zm - 3 * αSeq (m + 1) * zm) k
  let xSeq : ℕ → ℝ := fun k ↦ if k = 0 then 0 else zSeq (k - 1)
  let ASeq : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1), αSeq i
  let ySeq : ℕ → ℝ := fun k ↦
    Nat.rec 1 (fun m ym ↦ (αSeq (m + 1) / ASeq (m + 1)) * zSeq (m + 1) +
      (1 - αSeq (m + 1) / ASeq (m + 1)) * ym) k
  have hz_bounds : ∀ k : ℕ, 1 / 2 ≤ zSeq k ∧ zSeq k ≤ 1 := by
    have hstep_bound : ∀ k : ℕ,
        1 / 2 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k ≤ zSeq k ∧ zSeq k ≤ 1 := by
      intro k
      induction k with
      | zero =>
        simp only [zSeq, pow_zero]
        norm_num
      | succ m ihm =>
        have hα_pos : 0 ≤ αSeq (m + 1) := by
          simp only [αSeq, Nat.succ_ne_zero, ↓reduceIte]
          positivity
        have hα_le : αSeq (m + 1) ≤ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m := by
          simp only [αSeq, Nat.succ_ne_zero, ↓reduceIte]
          have h8_pos : 0 < (8 : ℝ) ^ (m + 1) := by positivity
          have h4_pos : 0 < (4 : ℝ) ^ m := by positivity
          have h48 : (4 : ℝ) ^ m * 8 ≤ (8 : ℝ) ^ (m + 1) := by
            rw [pow_succ]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by norm_num)
          have hprod : (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m = 1 / ((4 : ℝ) ^ m * 8) := by
            rw [one_div_pow, one_div_mul_one_div, mul_comm]
          rw [hprod]
          exact one_div_le_one_div_of_le (by positivity) h48
        have hp4_nn : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
        have hzm_nn : 0 ≤ zSeq m := by linarith [ihm.1]
        have hmul_le : 3 * αSeq (m + 1) * zSeq m ≤ (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ m := by
          have h1 : 3 * αSeq (m + 1) ≤ (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ m := by linarith
          nlinarith [ihm.2]
        have hz_rec : zSeq (m + 1) = zSeq m - 3 * αSeq (m + 1) * zSeq m := rfl
        have hp4_succ : (1 / 4 : ℝ) ^ (m + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by
          rw [pow_succ, mul_comm]
        constructor <;> linarith [ihm.1, ihm.2, show 0 ≤ 3 * αSeq (m + 1) * zSeq m by positivity]
    intro k
    have hp4 : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
    exact ⟨by linarith [(hstep_bound k).1], (hstep_bound k).2⟩
  have hz_ne : ∀ k : ℕ, zSeq k ≠ 0 := fun k ↦ by linarith [(hz_bounds k).1]
  have hx_ne : ∀ k ≥ 1, xSeq k ≠ 0 := fun k hk ↦ by
    simp only [xSeq, show k ≠ 0 by omega, ↓reduceIte]
    exact hz_ne (k - 1)
  have hslope_sum : ∀ k : ℕ,
      ∑ i ∈ Finset.range (k + 1), αSeq i * ceOracleGrad (xSeq i) 1 = -zSeq k := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, αSeq, xSeq, zSeq, ↓reduceIte,
        ceOracleGrad_zero]
      norm_num
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm]
      have hm1 : xSeq (m + 1) ≠ 0 := hx_ne (m + 1) (Nat.succ_pos m)
      rw [ceOracleGrad_of_ne hm1]
      have hx_m1 : xSeq (m + 1) = zSeq m := by simp [xSeq]
      rw [hx_m1]
      change -zSeq m + αSeq (m + 1) * (3 * zSeq m * 1) = -(zSeq m - 3 * αSeq (m + 1) * zSeq m)
      ring
  have hpsi_val : ∀ (k : ℕ) (w : ℝ),
      psiEst ceProx (fun _ ↦ ceOracleVal) (fun _ ↦ ceOracleGrad) αSeq xSeq k w =
        (1 / 2 : ℝ) * (w - zSeq k) ^ 2 +
          psiEst ceProx (fun _ ↦ ceOracleVal) (fun _ ↦ ceOracleGrad) αSeq xSeq k (zSeq k) := by
    intro k w
    rw [psiEst_apply, psiEst_apply]
    have hlin_diff :
        (∑ i ∈ Finset.range (k + 1), αSeq i * oracleLin ceOracleGrad ceOracleVal (xSeq i) w) -
          (∑ i ∈ Finset.range (k + 1),
            αSeq i * oracleLin ceOracleGrad ceOracleVal (xSeq i) (zSeq k)) =
        (w - zSeq k) * ∑ i ∈ Finset.range (k + 1), αSeq i * ceOracleGrad (xSeq i) 1 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [oracleLin_def]
      have hvec : w - xSeq i = (w - zSeq k) • (1 : ℝ) + (zSeq k - xSeq i) := by
        simp only [smul_eq_mul, mul_one]
        ring
      have hmap : ceOracleGrad (xSeq i) (w - xSeq i) =
          (w - zSeq k) * ceOracleGrad (xSeq i) 1 + ceOracleGrad (xSeq i) (zSeq k - xSeq i) := by
        conv_lhs => rw [hvec]
        rw [map_add, map_smul, smul_eq_mul]
      rw [hmap]
      ring
    rw [hslope_sum k] at hlin_diff
    simp only [ceProx] at *
    linarith [show (1 / 2 : ℝ) * w ^ 2 - (1 / 2 : ℝ) * zSeq k ^ 2 +
      (w - zSeq k) * -zSeq k = (1 / 2 : ℝ) * (w - zSeq k) ^ 2 by ring]
  have hpsi_min : ∀ (k : ℕ) (w : ℝ),
      psiEst ceProx (fun _ ↦ ceOracleVal) (fun _ ↦ ceOracleGrad) αSeq xSeq k (zSeq k) ≤
        psiEst ceProx (fun _ ↦ ceOracleVal) (fun _ ↦ ceOracleGrad) αSeq xSeq k w := by
    intro k w
    rw [hpsi_val k w]
    linarith [show 0 ≤ (1 / 2 : ℝ) * (w - zSeq k) ^ 2 by positivity]
  have hy0_eq : ySeq 0 = 1 := rfl
  have hz0_eq_one : zSeq 0 = 1 := rfl
  let it : AIBMIterates (Set.univ : Set ℝ) ceProx (fun _ ↦ ceOracleVal) (fun _ ↦ ceOracleGrad) :=
    { x := xSeq
      y := ySeq
      z := zSeq
      w := zSeq
      α := αSeq
      A := ASeq
      B := αSeq
      LSeq := fun k ↦ if k = 0 then 1 / 2 else (8 : ℝ) ^ k
      δSeq := fun _ ↦ 1
      p := 1
      γ := 2
      hp_mem := ⟨le_rfl, by norm_num⟩
      hγ_mem := ⟨by norm_num, le_rfl⟩
      hx0_mem := Set.mem_univ _
      hx0_min := fun w _ ↦ by
        change ceProx (xSeq 0) ≤ ceProx w
        simp only [ceProx, xSeq, ↓reduceIte]
        nlinarith [sq_nonneg w]
      hL0_pos := by norm_num
      hα0 := by norm_num [αSeq]
      hB0 := rfl
      hA0 := by norm_num [ASeq, αSeq]
      hy0_mem := Set.mem_univ _
      hy0_min := fun w _ ↦ by
        rw [hy0_eq, ← hz0_eq_one]
        exact hpsi_min 0 w
      hz0_eq := rfl
      hexit0 := by
        rw [hy0_eq]
        simp only [oracleLin_def, xSeq, ↓reduceIte, sub_zero, bregmanDiv_ceProx]
        rw [ceOracleVal_of_ne one_ne_zero, ceOracleVal_zero, ceOracleGrad_zero]
        norm_num [ceObj]
      hLk_pos := fun k hk ↦ by
        simp only [show k ≠ 0 by omega, ↓reduceIte]
        positivity
      hαk := fun k hk ↦ by
        simp only [αSeq, show k ≠ 0 by omega, ↓reduceIte]
        norm_num
      hBk := fun k hk ↦ by
        simp only [αSeq, show k ≠ 0 by omega, ↓reduceIte]
        have hpos : 0 < (8 : ℝ) ^ k := by positivity
        have hne : (8 : ℝ) ^ k ≠ 0 := hpos.ne'
        norm_num
        field_simp [hne]
      horder := fun k hk ↦ by
        have hα_pos : 0 < αSeq k := by
          simp only [αSeq, show k ≠ 0 by omega, ↓reduceIte]
          positivity
        refine ⟨hα_pos, le_rfl, ?_⟩
        simp only [ASeq]
        exact Finset.single_le_sum (fun i _ ↦ by
          rcases Nat.eq_zero_or_pos i with rfl | hi
          · norm_num [αSeq]
          · simp only [αSeq, hi.ne', ↓reduceIte]
            positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self k))
      hxk := fun k hk ↦ by
        have hα_ne : αSeq k ≠ 0 := by
          simp only [αSeq, show k ≠ 0 by omega, ↓reduceIte]
          positivity
        simp only [xSeq, show k ≠ 0 by omega, ↓reduceIte, div_self hα_ne, one_smul, sub_self,
          zero_smul, add_zero]
      hzk_mem := fun _ _ ↦ Set.mem_univ _
      hzk_min := fun k _ w _ ↦ hpsi_min k w
      hwk := fun k hk ↦ by
        have hα_ne : αSeq k ≠ 0 := by
          simp only [αSeq, show k ≠ 0 by omega, ↓reduceIte]
          positivity
        simp only [div_self hα_ne, one_smul, sub_self, zero_smul, add_zero]
      hexitk := fun k hk ↦ by
        have hxk_ne : xSeq k ≠ 0 := hx_ne k hk
        have hzk_ne : zSeq k ≠ 0 := hz_ne k
        simp only [oracleLin_def, show k ≠ 0 by omega, ↓reduceIte, bregmanDiv_ceProx]
        rw [ceOracleVal_of_ne hzk_ne, ceOracleVal_of_ne hxk_ne, ceOracleGrad_of_ne hxk_ne]
        simp only [ceObj]
        have h8_ge : (4 : ℝ) ≤ (8 : ℝ) ^ k := by
          calc (4 : ℝ) ≤ (8 : ℝ) ^ 1 := by norm_num
            _ ≤ (8 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
        have hsq : 0 ≤ (1 / 2 : ℝ) * (zSeq k - xSeq k) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h8_ge hsq, sq_nonneg (zSeq k - xSeq k)]
      hAk := fun k hk ↦ by
        rcases k with _ | m
        · omega
        · simp only [ASeq, Nat.add_sub_cancel, Finset.sum_range_succ]
      hyk := fun k hk ↦ by
        rcases k with _ | m
        · omega
        · simp only [ySeq, Nat.add_sub_cancel, smul_eq_mul] }
  refine ⟨ceObj, ceProx, fun _ ↦ ceOracleVal, fun _ ↦ ceOracleGrad, it,
    convex_univ, ceObj_convexOn, ceProx_strongConvexOn.convexOn (fun r ↦ by positivity),
    fun z _ ↦ ceProx_diff z, by simp [ceProx, it, xSeq], ceProx_triangularScaling,
    fun _ ↦ ceOracle_isInexact, Set.mem_univ 0, fun z _ ↦ ?_, ?_, ?_, ?_⟩
  · change ceObj 0 ≤ ceObj z
    simp only [ceObj]
    nlinarith [sq_nonneg z]
  · simp only [it, ASeq, αSeq, hy0_eq, hz0_eq_one, xSeq, ceObj, ceProx, psiEst_zero,
      oracleLin_def, ↓reduceIte, sub_zero, Finset.range_one, Finset.sum_singleton]
    rw [ceOracleVal_zero, ceOracleGrad_zero]
    norm_num
  · simp only [it, ASeq, αSeq, hy0_eq, ceObj, ceProx, ↓reduceIte, Finset.range_one,
      Finset.sum_singleton]
    norm_num
  · simp only [it, hy0_eq, ceObj]
    norm_num

end InexactnessCounterexamples

section KLCounterexample

/-- The printed generalized KL divergence formula from Eq. (8) (`main.tex:157`):
`∑ i, (x_i log(x_i / y_i) - x_i - y_i)`. -/
noncomputable def printedGeneralizedKLDiv {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (x i * Real.log (x i / y i) - x i - y i)

/-- The negated entropic potential `d(x) = -∑ i, x_i log(x_i)` printed at `main.tex:155`. -/
noncomputable def printedNegEntropicPotential {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  -∑ i, x i * Real.log (x i)

/-- **Counterexample to Eq. (8) (`main.tex:155-157`)**: at `x = (1) ∈ ℝ^1_{++}`,
the printed formula `printedGeneralizedKLDiv x x` equals `-2 ≠ 0` (violating `V(x, x) = 0` and
`V(x, y) ≥ 0` in Definition 2.1), and `printedNegEntropicPotential` is strictly
concave rather than `1`-strongly convex (`d(1/2 * 1 + 1/2 * 2) > 1/2 * d(1) + 1/2 * d(2)`). -/
theorem erratum_printed_kl_counterexample :
    let x : Fin 1 → ℝ := fun _ ↦ 1
    printedGeneralizedKLDiv x x = -2 ∧
      ¬ ConvexOn ℝ {z : Fin 1 → ℝ | ∀ i, 0 < z i} printedNegEntropicPotential := by
  intro x
  refine ⟨?_, ?_⟩
  · simp only [printedGeneralizedKLDiv, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, x, div_self one_ne_zero, Real.log_one, mul_zero, zero_sub]
    norm_num
  · intro hconv
    let y : Fin 1 → ℝ := fun _ ↦ 2
    have hx : x ∈ {z : Fin 1 → ℝ | ∀ i, 0 < z i} := fun _ ↦ zero_lt_one
    have hy : y ∈ {z : Fin 1 → ℝ | ∀ i, 0 < z i} := fun _ ↦ zero_lt_two
    have hineq := hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [printedNegEntropicPotential, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, y] at hineq
    have hlog1 : Real.log 1 = 0 := Real.log_one
    rw [hlog1] at hineq
    have hpos : 0 < Real.log (32 / 27 : ℝ) := Real.log_pos (by norm_num)
    have hlog_eq : Real.log (32 / 27 : ℝ) =
        2 * Real.log 2 - 3 * Real.log (3 / 2 : ℝ) := by
      have h32 : (32 / 27 : ℝ) = (2 : ℝ) ^ 2 / (3 / 2 : ℝ) ^ 3 := by norm_num
      rw [h32, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast
      ring
    have hmid : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 2 = (3 / 2 : ℝ) := by norm_num
    rw [hmid] at hineq
    linarith

end KLCounterexample

end Papers.arxiv_2411_16743
