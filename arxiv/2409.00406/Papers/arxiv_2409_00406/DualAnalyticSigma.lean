module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.AnalyticSigma
public import Papers.arxiv_2409_00406.WeierstrassSigmaAnalytic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.WeierstrassZeta

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Dual-Number Analytic Weierstrass Sigma Solutions of Somos-5

Complete formalization under standard Lean axioms of Section 3 Proposition 3.2
(`\label{DualSomosSolutionProp}`,
`S5shadows.tex:460–543`) of Harrow and Hone, *Casting more light in the shadows: dual Somos-5
sequences* (`arXiv:2409.00406v1`).

## Main declarations

* `dualAnalyticSomos5Seq`, `dualSigmaAlpha`, `dualSigmaBeta`: the dual-number Weierstrass sigma
  Somos-5 sequence `X_n` and coefficients `(\alpha, \beta)` over `DualNumber ℂ`.
* `isDualSomos5_dualAnalyticSomos5Seq`: Proposition 3.2, Part 1 — `dualAnalyticSomos5Seq`
  satisfies `IsDualSomos5` whenever `G₂.fst ^ 3 - 27 * G₃.fst ^ 2 ≠ 0` and
  `Bminus`, `sigmaDual (2 * K) G₂ G₃` are units.
* `analyticSomos5FixedBInvariants`, `analyticSomos5Invariants`: invariant-parameterized Somos-5
  analytic formulas on `Fin 3 → ℂ`.
* `dualAnalyticSomos5Seq_fst_eq`, `dualAnalyticSomos5Seq_snd_eq_fixedB`,
  `dualAnalyticSomos5Seq_snd_eq`: Proposition 3.2, Part 2 — the
  even (`\varepsilon^0`) and odd (`\varepsilon^1`) logarithmic-derivative expansions.

## Source correspondence

* `S5shadows.tex` `\label{DualSomosSolutionProp}`, `\label{Shadow5}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_00406

open Complex DualNumber Filter PeriodPair Topology TrivSqZeroExt

/-! ### 1. Dual-number Somos-5 analytic sequence and recurrence -/

/-- Dual-number Somos-5 sequence `X_n`. -/
def dualAnalyticSomos5Seq (Aplus Aminus Bminus Z₀ K G₂ G₃ : DualNumber ℂ) (n : ℤ) :
    DualNumber ℂ :=
  let μ : DualNumber ℂ := -Ring.inverse (sigmaDual K G₂ G₃ ^ 4)
  let Bplus : DualNumber ℂ := sigmaDual K G₂ G₃ ^ 4 * Bminus
  (if n % 2 = 0 then Aplus else Aminus) *
    ringZPow (if n % 2 = 0 then Bplus else Bminus) (n / 2) *
    ringZPow μ ((n / 2) ^ 2) * sigmaDual ((n : DualNumber ℂ) * K + Z₀) G₂ G₃

theorem dualAnalyticSomos5Seq_def (Aplus Aminus Bminus Z₀ K G₂ G₃ : DualNumber ℂ) (n : ℤ) :
    dualAnalyticSomos5Seq Aplus Aminus Bminus Z₀ K G₂ G₃ n =
      (if n % 2 = 0 then Aplus else Aminus) *
        ringZPow (if n % 2 = 0 then sigmaDual K G₂ G₃ ^ 4 * Bminus else Bminus) (n / 2) *
        ringZPow (-Ring.inverse (sigmaDual K G₂ G₃ ^ 4)) ((n / 2) ^ 2) *
        sigmaDual ((n : DualNumber ℂ) * K + Z₀) G₂ G₃ := by rfl

@[simp, grind =]
theorem dualAnalyticSomos5Seq_apply (Aplus Aminus Bminus Z₀ K G₂ G₃ : DualNumber ℂ) (n : ℤ) :
    dualAnalyticSomos5Seq Aplus Aminus Bminus Z₀ K G₂ G₃ n =
      (if n % 2 = 0 then Aplus else Aminus) *
        ringZPow (if n % 2 = 0 then sigmaDual K G₂ G₃ ^ 4 * Bminus else Bminus) (n / 2) *
        ringZPow (-Ring.inverse (sigmaDual K G₂ G₃ ^ 4)) ((n / 2) ^ 2) *
        sigmaDual ((n : DualNumber ℂ) * K + Z₀) G₂ G₃ := by rfl

/-- Dual Somos-5 coefficient `\alpha = \sigma(3K) / \sigma(K)^9` (`S5shadows.tex:468`). -/
def dualSigmaAlpha (K G₂ G₃ : DualNumber ℂ) : DualNumber ℂ :=
  sigmaDual (3 * K) G₂ G₃ * Ring.inverse (sigmaDual K G₂ G₃ ^ 9)

theorem dualSigmaAlpha_def (K G₂ G₃ : DualNumber ℂ) :
    dualSigmaAlpha K G₂ G₃ = sigmaDual (3 * K) G₂ G₃ * Ring.inverse (sigmaDual K G₂ G₃ ^ 9) := by
  rfl

/-- Dual Somos-5 coefficient `\beta = -\sigma(4K) / (\sigma(2K) \sigma(K)^{12})`
(`S5shadows.tex:468`). -/
def dualSigmaBeta (K G₂ G₃ : DualNumber ℂ) : DualNumber ℂ :=
  -sigmaDual (4 * K) G₂ G₃ * Ring.inverse (sigmaDual (2 * K) G₂ G₃ * sigmaDual K G₂ G₃ ^ 12)

theorem dualSigmaBeta_def (K G₂ G₃ : DualNumber ℂ) :
    dualSigmaBeta K G₂ G₃ = -sigmaDual (4 * K) G₂ G₃ *
      Ring.inverse (sigmaDual (2 * K) G₂ G₃ * sigmaDual K G₂ G₃ ^ 12) := by rfl

/-- **Proposition 3.2, Part 1**:
when `G₂.fst ^ 3 - 27 * G₃.fst ^ 2 ≠ 0`, `Bminus` and `sigmaDual (2 * K) G₂ G₃` are units in
`DualNumber ℂ` (which automatically forces `sigmaDual K G₂ G₃` to be a unit), the sequence
`dualAnalyticSomos5Seq Aplus Aminus Bminus Z₀ K G₂ G₃` satisfies `IsDualSomos5`. -/
theorem isDualSomos5_dualAnalyticSomos5Seq {Aplus Aminus Bminus Z₀ K G₂ G₃ : DualNumber ℂ}
    (hΔ : G₂.fst ^ 3 - 27 * G₃.fst ^ 2 ≠ 0)
    (hB : IsUnit Bminus) (hσ2K : IsUnit (sigmaDual (2 * K) G₂ G₃)) :
    IsDualSomos5 (dualSigmaAlpha K G₂ G₃) (dualSigmaBeta K G₂ G₃)
      (dualAnalyticSomos5Seq Aplus Aminus Bminus Z₀ K G₂ G₃) := by
  have hσK : IsUnit (sigmaDual K G₂ G₃) := by
    set L := (PeriodPair.exists_g₂_g₃_eq hΔ).choose
    obtain ⟨hg₂, hg₃⟩ := (PeriodPair.exists_g₂_g₃_eq hΔ).choose_spec
    have h2 : L.weierstrassSigma (2 * K.fst) ≠ 0 := by
      have hu := (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hσ2K).ne_zero
      rwa [sigmaDual_fst, weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃] at hu
    have h2lat : 2 * K.fst ∉ L.lattice := mt (L.weierstrassSigma_eq_zero_iff _).mpr h2
    have h1 : L.weierstrassSigma K.fst ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (notMem_lattice_of_two_mul_notMem h2lat)
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, sigmaDual_fst,
      weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃]
    exact h1.isUnit
  exact isDualSomos5_iff_isSomos5.mpr (isSomos5_of_riemann_addition (fun Z ↦ sigmaDual Z G₂ G₃)
    (sigmaDual_riemann_addition hΔ) Aplus Aminus Bminus K Z₀ hB hσK hσ2K)

/-! ### 2. Invariant-parameterized Somos-5 formulas and `\varepsilon`-expansion -/

/-- Complex Somos-5 analytic sequence viewed as a function of `![κ, g₂, g₃]` with fixed independent
scaling constants `(Aplus, Aminus, Bplus, Bminus)` (`S5shadows.tex:484, 516–533`). -/
def analyticSomos5FixedBInvariants (Aplus Aminus Bplus Bminus z₀ : ℂ)
    (p : Fin 3 → ℂ) (n : ℤ) : ℂ :=
  (if n % 2 = 0 then Aplus else Aminus) *
    (if n % 2 = 0 then Bplus else Bminus) ^ (n / 2) *
    (-(weierstrassSigmaInvariants ![p 0, p 1, p 2] ^ 4)⁻¹) ^ ((n / 2) ^ 2) *
    weierstrassSigmaInvariants ![(n : ℂ) * p 0 + z₀, p 1, p 2]

theorem analyticSomos5FixedBInvariants_def (Aplus Aminus Bplus Bminus z₀ : ℂ)
    (p : Fin 3 → ℂ) (n : ℤ) :
    analyticSomos5FixedBInvariants Aplus Aminus Bplus Bminus z₀ p n =
      (if n % 2 = 0 then Aplus else Aminus) *
        (if n % 2 = 0 then Bplus else Bminus) ^ (n / 2) *
        (-(weierstrassSigmaInvariants ![p 0, p 1, p 2] ^ 4)⁻¹) ^ ((n / 2) ^ 2) *
        weierstrassSigmaInvariants ![(n : ℂ) * p 0 + z₀, p 1, p 2] := by rfl

/-- Complex Somos-5 analytic sequence as a function of `![κ, g₂, g₃]` with `B_+ = \sigma(\kappa)^4
B_-` substituted. -/
def analyticSomos5Invariants (Aplus Aminus Bminus z₀ : ℂ) (p : Fin 3 → ℂ) (n : ℤ) : ℂ :=
  analyticSomos5FixedBInvariants Aplus Aminus
    (weierstrassSigmaInvariants ![p 0, p 1, p 2] ^ 4 * Bminus) Bminus z₀ p n

theorem analyticSomos5Invariants_def (Aplus Aminus Bminus z₀ : ℂ) (p : Fin 3 → ℂ) (n : ℤ) :
    analyticSomos5Invariants Aplus Aminus Bminus z₀ p n =
      analyticSomos5FixedBInvariants Aplus Aminus
        (weierstrassSigmaInvariants ![p 0, p 1, p 2] ^ 4 * Bminus) Bminus z₀ p n := by rfl

@[simp, grind =]
theorem analyticSomos5Invariants_periodPair (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ)
    (n : ℤ) :
    analyticSomos5Invariants Aplus Aminus Bminus z₀ ![κ, L.g₂, L.g₃] n =
      analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n := by
  rw [analyticSomos5Invariants_def, analyticSomos5FixedBInvariants_def, analyticSomos5Seq_apply]
  simp

private lemma dualNumber_ringInverse {U : DualNumber ℂ} (hU : U.fst ≠ 0) :
    Ring.inverse U = inl U.fst⁻¹ + inr (-U.snd / U.fst ^ 2) := by
  have hu : IsUnit U := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hU.isUnit
  apply hu.mul_left_cancel
  rw [Ring.mul_inverse_cancel _ hu]
  ext
  · simp; field_simp [hU]
  · simp; field_simp [hU]; ring

private lemma dualNumber_pow_fst_snd (V : DualNumber ℂ) (hV : V.fst ≠ 0) (m : ℕ) :
    (V ^ m).fst = V.fst ^ m ∧ (V ^ m).snd = V.fst ^ m * ((m : ℂ) * (V.snd / V.fst)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, ih.1, ih.2]
    refine ⟨rfl, ?_⟩
    push_cast
    field_simp [hV]
    ring

private lemma ringZPow_dual_fst_snd {U : DualNumber ℂ} (hU : U.fst ≠ 0) (k : ℤ) :
    (ringZPow U k).fst = U.fst ^ k ∧
      (ringZPow U k).snd = U.fst ^ k * ((k : ℂ) * (U.snd / U.fst)) := by
  have hinv := dualNumber_ringInverse hU
  rw [ringZPow_def]; split_ifs with hk
  · obtain ⟨h1, h2⟩ := dualNumber_pow_fst_snd U hU k.toNat
    have hkn : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk
    have hk_c : ((k.toNat : ℕ) : ℂ) = (k : ℂ) := by exact_mod_cast hkn
    rw [h1, h2, hk_c, ← zpow_natCast, hkn]
    exact ⟨rfl, rfl⟩
  · set m := (-k).toNat
    have hm : k = -(m : ℤ) := by omega
    have hinv_ne : (Ring.inverse U).fst ≠ 0 := by simp [hinv, hU]
    obtain ⟨h1, h2⟩ := dualNumber_pow_fst_snd (Ring.inverse U) hinv_ne m
    have hfst_i : (Ring.inverse U).fst = U.fst⁻¹ := by simp [hinv]
    have hsnd_i : (Ring.inverse U).snd = -U.snd / U.fst ^ 2 := by simp [hinv]
    rw [h1, h2, hfst_i, hsnd_i, inv_pow, hm, zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast]
    refine ⟨rfl, ?_⟩
    field_simp [hU]

private lemma dualNumber_neg_inv_four_fst {x : DualNumber ℂ} {s : ℂ}
    (hx : x.fst = s) (hs : s ≠ 0) :
    (-Ring.inverse (x ^ 4)).fst = -(s ^ 4)⁻¹ := by
  have hx4 : (x ^ 4).fst = s ^ 4 := by rw [TrivSqZeroExt.fst_pow, hx]
  have hinv := dualNumber_ringInverse (U := x ^ 4) (hx4 ▸ pow_ne_zero 4 hs)
  rw [TrivSqZeroExt.fst_neg, hinv, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.fst_inr, add_zero, hx4]

/-- Even (`\varepsilon^0`) part of `dualAnalyticSomos5Seq`. -/
theorem dualAnalyticSomos5Seq_fst_eq (L : PeriodPair)
    {Aplus Aminus Bminus Z₀ K G₂ G₃ : DualNumber ℂ}
    (hg₂ : L.g₂ = G₂.fst) (hg₃ : L.g₃ = G₃.fst)
    (hBm : Bminus.fst ≠ 0) (hκ : K.fst ∉ L.lattice) (n : ℤ) :
    (dualAnalyticSomos5Seq Aplus Aminus Bminus Z₀ K G₂ G₃ n).fst =
      analyticSomos5Seq L Aplus.fst Aminus.fst Bminus.fst K.fst Z₀.fst n := by
  have hσK_fst : (sigmaDual K G₂ G₃).fst = L.weierstrassSigma K.fst := by
    rw [sigmaDual_fst]; exact weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃
  have hσκ : L.weierstrassSigma K.fst ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ
  have hB_fst : (if n % 2 = 0 then sigmaDual K G₂ G₃ ^ 4 * Bminus else Bminus).fst ≠ 0 := by
    split_ifs <;> simp [hσK_fst, hσκ, hBm]
  have hinv4_fst : (-Ring.inverse (sigmaDual K G₂ G₃ ^ 4)).fst =
      -(L.weierstrassSigma K.fst ^ 4)⁻¹ :=
    dualNumber_neg_inv_four_fst hσK_fst hσκ
  rw [dualAnalyticSomos5Seq_apply, analyticSomos5Seq_apply]
  have hBif : (if n % 2 = 0 then sigmaDual K G₂ G₃ ^ 4 * Bminus else Bminus).fst =
      if n % 2 = 0 then L.weierstrassSigma K.fst ^ 4 * Bminus.fst else Bminus.fst := by
    split_ifs <;> simp [hσK_fst]
  have hAif : (if n % 2 = 0 then Aplus else Aminus).fst =
      if n % 2 = 0 then Aplus.fst else Aminus.fst := by split_ifs <;> rfl
  have hσn_fst : (sigmaDual ((n : DualNumber ℂ) * K + Z₀) G₂ G₃).fst =
      L.weierstrassSigma ((n : ℂ) * K.fst + Z₀.fst) := by
    rw [sigmaDual_fst, weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃]
    simp
  rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, hAif,
    (ringZPow_dual_fst_snd hB_fst (n / 2)).1, hBif,
    (ringZPow_dual_fst_snd (by rw [hinv4_fst]; exact neg_ne_zero.mpr (inv_ne_zero
      (pow_ne_zero 4 hσκ))) ((n / 2) ^ 2)).1, hinv4_fst, hσn_fst]

private lemma differentiableAt_fin3_pi {p₀ : Fin 3 → ℂ} :
    DifferentiableAt ℂ (fun p : Fin 3 → ℂ ↦ p 0) p₀ ∧
      DifferentiableAt ℂ (fun p : Fin 3 → ℂ ↦ p 1) p₀ ∧
      DifferentiableAt ℂ (fun p : Fin 3 → ℂ ↦ p 2) p₀ :=
  ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0).differentiableAt,
   (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1).differentiableAt,
   (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2).differentiableAt⟩

private lemma differentiableAt_sigma_arg (L : PeriodPair) {p₀ : Fin 3 → ℂ}
    (hg₂ : L.g₂ = p₀ 1) (hg₃ : L.g₃ = p₀ 2) (c z₀ : ℂ) :
    DifferentiableAt ℂ
      (fun p : Fin 3 → ℂ ↦ weierstrassSigmaInvariants ![c * p 0 + z₀, p 1, p 2]) p₀ := by
  have hΔ : ![c * p₀ 0 + z₀, p₀ 1, p₀ 2] 1 ^ 3 -
      27 * ![c * p₀ 0 + z₀, p₀ 1, p₀ 2] 2 ^ 2 ≠ 0 := by
    change p₀ 1 ^ 3 - 27 * p₀ 2 ^ 2 ≠ 0
    rw [← hg₂, ← hg₃, ← L.weierstrassCurve_Δ]; exact L.weierstrassCurve_Δ_ne_zero
  obtain ⟨d0, d1, d2⟩ := differentiableAt_fin3_pi (p₀ := p₀)
  have hlin : DifferentiableAt ℂ (fun p : Fin 3 → ℂ ↦ ![c * p 0 + z₀, p 1, p 2]) p₀ :=
    differentiableAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact (d0.const_mul c).add (differentiableAt_const z₀)
      · exact d1
      · exact d2
  exact (analyticAt_weierstrassSigmaInvariants hΔ).differentiableAt.comp p₀ hlin

private lemma evalDual3_sigma_ray (L : PeriodPair) {G₂ G₃ : DualNumber ℂ}
    (hg₂ : L.g₂ = G₂.fst) (hg₃ : L.g₃ = G₃.fst) (Z : DualNumber ℂ) :
    sigmaDual Z G₂ G₃ = jetAtZero (fun t : ℂ ↦ weierstrassSigmaInvariants
      ![Z.fst + t * Z.snd, G₂.fst + t * G₂.snd, G₃.fst + t * G₃.snd]) ∧
    DifferentiableAt ℂ (fun t : ℂ ↦ weierstrassSigmaInvariants
      ![Z.fst + t * Z.snd, G₂.fst + t * G₂.snd, G₃.fst + t * G₃.snd]) 0 := by
  have hp : (fun i : Fin 3 ↦ (![Z, G₂, G₃] i).fst) = ![Z.fst, G₂.fst, G₃.fst] := by
    ext i; fin_cases i <;> rfl
  have hd := weierstrassSigmaInvariants_diff_at L (p₀ := ![Z.fst, G₂.fst, G₃.fst]) hg₂ hg₃
  have hjet := evalDual3_eq_jetAtZero ![Z, G₂, G₃] (hp ▸ hd)
  have hlin : DifferentiableAt ℂ
      (fun t : ℂ ↦ ![Z.fst + t * Z.snd, G₂.fst + t * G₂.snd, G₃.fst + t * G₃.snd]) 0 :=
    differentiableAt_pi.mpr fun i ↦ by
      fin_cases i <;> exact (differentiableAt_const _).add
        (differentiableAt_id.mul (differentiableAt_const _))
  refine ⟨?_, ?_⟩
  · rw [sigmaDual_def, hjet]; congr 1; ext t; congr 1; ext i; fin_cases i <;> rfl
  · exact (weierstrassSigmaInvariants_diff_at L (p₀ := ![Z.fst + 0 * Z.snd,
      G₂.fst + 0 * G₂.snd, G₃.fst + 0 * G₃.snd])
      (by simp only [Matrix.cons_val_one, zero_mul, add_zero]; exact hg₂)
      (by simp only [Matrix.cons_val_two, zero_mul, add_zero]; exact hg₃)).comp (0 : ℂ) hlin

private lemma muDual_eq_jetAtZero (L : PeriodPair) (G₂ G₃ K : DualNumber ℂ)
    (hg₂ : L.g₂ = G₂.fst) (hg₃ : L.g₃ = G₃.fst) (hκ : K.fst ∉ L.lattice) (k : ℤ) :
    DifferentiableAt ℂ (fun t : ℂ ↦ (-(weierstrassSigmaInvariants
      ![K.fst + t * K.snd, G₂.fst + t * G₂.snd, G₃.fst + t * G₃.snd] ^ 4)⁻¹) ^ k) 0 ∧
      ringZPow (-Ring.inverse (sigmaDual K G₂ G₃ ^ 4)) k =
        jetAtZero (fun t : ℂ ↦ (-(weierstrassSigmaInvariants
          ![K.fst + t * K.snd, G₂.fst + t * G₂.snd, G₃.fst + t * G₃.snd] ^ 4)⁻¹) ^ k) ∧
      (ringZPow (-Ring.inverse (sigmaDual K G₂ G₃ ^ 4)) k).fst =
        (-(L.weierstrassSigma K.fst ^ 4)⁻¹) ^ k := by
  set s_t : ℂ → ℂ := fun t ↦ weierstrassSigmaInvariants
    ![K.fst + t * K.snd, G₂.fst + t * G₂.snd, G₃.fst + t * G₃.snd]
  set m_t : ℂ → ℂ := fun t ↦ -(s_t t ^ 4)⁻¹
  have hσκ : L.weierstrassSigma K.fst ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ
  have hσK_fst : (sigmaDual K G₂ G₃).fst = L.weierstrassSigma K.fst := by
    rw [sigmaDual_fst]; exact weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃
  obtain ⟨hσK_ray, hds⟩ := evalDual3_sigma_ray L hg₂ hg₃ K
  change sigmaDual K G₂ G₃ = jetAtZero s_t at hσK_ray
  change DifferentiableAt ℂ s_t 0 at hds
  have hs0 : s_t 0 = L.weierstrassSigma K.fst := by
    have hp0 : ![K.fst + (0 : ℂ) * K.snd, G₂.fst + 0 * G₂.snd, G₃.fst + 0 * G₃.snd] =
        ![K.fst, G₂.fst, G₃.fst] := by simp
    dsimp only [s_t]; rw [hp0, weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃]; rfl
  have hm0 : m_t 0 ≠ 0 := by
    dsimp only [m_t]; rw [hs0]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 4 hσκ))
  have hdm : DifferentiableAt ℂ m_t 0 := ((hds.pow 4).inv (pow_ne_zero 4 (hs0 ▸ hσκ))).neg
  have hdm_pow : DifferentiableAt ℂ (fun t ↦ m_t t ^ k) 0 :=
    (hasDerivAt_zpow k (m_t 0) (Or.inl hm0)).differentiableAt.comp 0 hdm
  set μD : DualNumber ℂ := -Ring.inverse (sigmaDual K G₂ G₃ ^ 4)
  have hds2 : DifferentiableAt ℂ (fun t ↦ s_t t ^ 2) 0 := hds.pow 2
  have hds4 : DifferentiableAt ℂ (fun t ↦ s_t t ^ 4) 0 := hds.pow 4
  have hσ4_eq : sigmaDual K G₂ G₃ ^ 4 = jetAtZero (fun t ↦ s_t t ^ 4) := by
    have hsq_def : (fun t ↦ s_t t ^ 2) = fun t ↦ s_t t * s_t t := by ext t; ring
    have h4_def : (fun t ↦ s_t t ^ 4) = fun t ↦ s_t t ^ 2 * s_t t ^ 2 := by ext t; ring
    have hp2 : jetAtZero s_t * jetAtZero s_t = jetAtZero (fun t ↦ s_t t ^ 2) := by
      rw [hsq_def]; exact (jetAtZero_mul hds hds).symm
    have hp4 : jetAtZero (fun t ↦ s_t t ^ 2) * jetAtZero (fun t ↦ s_t t ^ 2) =
        jetAtZero (fun t ↦ s_t t ^ 4) := by
      rw [h4_def]; exact (jetAtZero_mul hds2 hds2).symm
    calc sigmaDual K G₂ G₃ ^ 4
        = (jetAtZero s_t * jetAtZero s_t) * (jetAtZero s_t * jetAtZero s_t) := by
          rw [hσK_ray]; ring
      _ = jetAtZero (fun t ↦ s_t t ^ 4) := by rw [hp2, hp4]
  have hu4 : IsUnit (sigmaDual K G₂ G₃ ^ 4) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by
      rw [hσ4_eq, jetAtZero_fst, hs0]; exact (pow_ne_zero 4 hσκ).isUnit)
  have hμ_ray : μD = jetAtZero m_t := by
    apply hu4.mul_left_cancel
    dsimp only [μD]; rw [mul_neg, Ring.mul_inverse_cancel _ hu4, hσ4_eq]
    have hmul_j := (jetAtZero_mul hds4 hdm).symm
    have hev : (fun t ↦ s_t t ^ 4 * m_t t) =ᶠ[𝓝 0] fun _ ↦ -1 := by
      filter_upwards [hds.continuousAt.eventually_ne (hs0 ▸ hσκ)] with t ht
      dsimp only [m_t]; field_simp [ht]
    rw [hmul_j]
    ext
    · simp only [TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_one, jetAtZero_fst]
      exact hev.self_of_nhds.symm
    · simp only [TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_one, neg_zero, jetAtZero_snd]
      simpa using hev.deriv_eq.symm
  have hμ0 : μD.fst = m_t 0 := by rw [hμ_ray, jetAtZero_fst]
  have hμ1 : μD.snd = deriv m_t 0 := by rw [hμ_ray, jetAtZero_snd]
  obtain ⟨hf, hs⟩ := ringZPow_dual_fst_snd (U := μD) (hμ0 ▸ hm0) k
  have hdz : deriv (fun t ↦ m_t t ^ k) 0 = ↑k * m_t 0 ^ (k - 1) * deriv m_t 0 :=
    ((hasDerivAt_zpow k (m_t 0) (Or.inl hm0)).comp (0 : ℂ) hdm.hasDerivAt).deriv
  have hμ_zpow : ringZPow μD k = jetAtZero (fun t ↦ m_t t ^ k) := by
    have hμ0' : (-Ring.inverse (sigmaDual K G₂ G₃ ^ 4)).fst = m_t 0 := hμ0
    ext
    · rw [hf, hμ0', jetAtZero_fst]
    · rw [hs, hμ0', hμ1, jetAtZero_snd, hdz]
      have hsub : m_t 0 ^ (k - 1) * m_t 0 = m_t 0 ^ k := by
        rw [← zpow_add_one₀ hm0, sub_add_cancel]
      calc m_t 0 ^ k * (↑k * (deriv m_t 0 / m_t 0))
          = ↑k * m_t 0 ^ k * deriv m_t 0 / m_t 0 := by ring
        _ = ↑k * (m_t 0 ^ (k - 1) * m_t 0) * deriv m_t 0 / m_t 0 := by rw [hsub]
        _ = ↑k * m_t 0 ^ (k - 1) * deriv m_t 0 := by field_simp [hm0]
  have hinv4_fst : μD.fst = -(L.weierstrassSigma K.fst ^ 4)⁻¹ :=
    dualNumber_neg_inv_four_fst hσK_fst hσκ
  exact ⟨hdm_pow, hμ_zpow, by rw [hf, hinv4_fst]⟩

private lemma sigmaDual_add_z0_split (L : PeriodPair) (G₂ G₃ K Z₀ : DualNumber ℂ) (n : ℤ)
    (hg₂ : L.g₂ = G₂.fst) (hg₃ : L.g₃ = G₃.fst)
    (hzn : (n : ℂ) * K.fst + Z₀.fst ∉ L.lattice) :
    sigmaDual ((n : DualNumber ℂ) * K + Z₀) G₂ G₃ =
      sigmaDual ((n : DualNumber ℂ) * K + inl Z₀.fst) G₂ G₃ +
        inr (Z₀.snd * L.weierstrassZeta ((n : ℂ) * K.fst + Z₀.fst) *
          L.weierstrassSigma ((n : ℂ) * K.fst + Z₀.fst)) := by
  have hΔ : G₂.fst ^ 3 - 27 * G₃.fst ^ 2 ≠ 0 := by
    rw [← hg₂, ← hg₃, ← L.weierstrassCurve_Δ]; exact L.weierstrassCurve_Δ_ne_zero
  have hσz : L.weierstrassSigma ((n : ℂ) * K.fst + Z₀.fst) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hzn
  set qz := ![(n : ℂ) * K.fst + Z₀.fst, G₂.fst, G₃.fst]
  have hqz_σ : weierstrassSigmaInvariants qz = L.weierstrassSigma ((n : ℂ) * K.fst + Z₀.fst) :=
    weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃
  have hqz_ζ : weierstrassZetaInvariants qz = L.weierstrassZeta ((n : ℂ) * K.fst + Z₀.fst) :=
    weierstrassZetaInvariants_eq_of_g₂_g₃ L hg₂ hg₃
  have hpd0 := partialDeriv_zero_weierstrassSigmaInvariants (p := qz)
    (by simpa [qz] using hΔ) (hqz_σ ▸ hσz)
  rw [hqz_σ, hqz_ζ] at hpd0
  have hf1 : (fun j : Fin 3 ↦ (![(n : DualNumber ℂ) * K + Z₀, G₂, G₃] j).fst) = qz := by
    ext j; fin_cases j <;> simp [qz]
  have hf2 :
      (fun j : Fin 3 ↦ (![(n : DualNumber ℂ) * K + inl Z₀.fst, G₂, G₃] j).fst) = qz := by
    ext j; fin_cases j <;> simp [qz]
  ext
  · simp [sigmaDual_def, hf1, hf2]
  · simp only [sigmaDual_def, evalDual3_snd, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr,
      hf1, hf2]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, TrivSqZeroExt.fst_intCast,
      TrivSqZeroExt.snd_intCast, zero_mul, add_zero, TrivSqZeroExt.snd_inl]
    rw [hpd0]; ring

private lemma coreDual_eq_evalDual3 (L : PeriodPair) (G₂ G₃ K : DualNumber ℂ) (z₀ : ℂ) (n : ℤ)
    (hg₂ : L.g₂ = G₂.fst) (hg₃ : L.g₃ = G₃.fst) (hκ : K.fst ∉ L.lattice) :
    let core : (Fin 3 → ℂ) → ℂ := fun p ↦
      (-(weierstrassSigmaInvariants ![p 0, p 1, p 2] ^ 4)⁻¹) ^ ((n / 2) ^ 2) *
        weierstrassSigmaInvariants ![(n : ℂ) * p 0 + z₀, p 1, p 2]
    DifferentiableAt ℂ core ![K.fst, G₂.fst, G₃.fst] ∧
      ringZPow (-Ring.inverse (sigmaDual K G₂ G₃ ^ 4)) ((n / 2) ^ 2) *
          sigmaDual ((n : DualNumber ℂ) * K + inl z₀) G₂ G₃ =
        evalDual3 core ![K, G₂, G₃] := by
  intro core
  set p₀ := ![K.fst, G₂.fst, G₃.fst]
  have hσκ : L.weierstrassSigma K.fst ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ
  have hcore_diff : DifferentiableAt ℂ core p₀ := by
    have h1eq : (fun p : Fin 3 → ℂ ↦ weierstrassSigmaInvariants ![p 0, p 1, p 2]) =
        fun p ↦ weierstrassSigmaInvariants ![(1 : ℂ) * p 0 + 0, p 1, p 2] := by
      ext p; congr 1; ext i; fin_cases i <;> simp
    have h1 : DifferentiableAt ℂ
        (fun p : Fin 3 → ℂ ↦ weierstrassSigmaInvariants ![p 0, p 1, p 2]) p₀ := by
      rw [h1eq]; exact differentiableAt_sigma_arg L (p₀ := p₀) hg₂ hg₃ 1 0
    have h2 := differentiableAt_sigma_arg L (p₀ := p₀) hg₂ hg₃ n z₀
    have hs4 : weierstrassSigmaInvariants ![p₀ 0, p₀ 1, p₀ 2] ^ 4 ≠ 0 := by
      rw [weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃]; exact pow_ne_zero 4 hσκ
    exact (((hasDerivAt_zpow ((n / 2) ^ 2) _ (Or.inl (neg_ne_zero.mpr (inv_ne_zero hs4))))
      |>.differentiableAt.comp p₀ ((h1.pow 4).inv hs4).neg)).mul h2
  refine ⟨hcore_diff, ?_⟩
  obtain ⟨hdm_pow, hμ_zpow, _⟩ := muDual_eq_jetAtZero L G₂ G₃ K hg₂ hg₃ hκ ((n / 2) ^ 2)
  obtain ⟨hσz_ray, hdz_ray⟩ := evalDual3_sigma_ray L hg₂ hg₃ ((n : DualNumber ℂ) * K + inl z₀)
  set z_t : ℂ → ℂ := fun t ↦ weierstrassSigmaInvariants
    ![(n : ℂ) * (K.fst + t * K.snd) + z₀, G₂.fst + t * G₂.snd, G₃.fst + t * G₃.snd]
  have hzt_eq : (fun t ↦ weierstrassSigmaInvariants
      ![((n : DualNumber ℂ) * K + inl z₀).fst + t * ((n : DualNumber ℂ) * K + inl z₀).snd,
        G₂.fst + t * G₂.snd, G₃.fst + t * G₃.snd]) = z_t := by
    ext t; congr 1; ext i; fin_cases i
    · simp; ring
    · simp
    · simp
  rw [hzt_eq] at hσz_ray hdz_ray
  have hpK : (fun i : Fin 3 ↦ (![K, G₂, G₃] i).fst) = p₀ := by ext i; fin_cases i <;> rfl
  rw [hμ_zpow, hσz_ray, ← jetAtZero_mul hdm_pow hdz_ray,
    evalDual3_eq_jetAtZero ![K, G₂, G₃] (hpK ▸ hcore_diff)]
  apply congrArg jetAtZero; ext t
  have h0 : (![K, G₂, G₃] 0).fst + t * (![K, G₂, G₃] 0).snd = K.fst + t * K.snd := rfl
  have h1 : (![K, G₂, G₃] 1).fst + t * (![K, G₂, G₃] 1).snd = G₂.fst + t * G₂.snd := rfl
  have h2 : (![K, G₂, G₃] 2).fst + t * (![K, G₂, G₃] 2).snd = G₃.fst + t * G₃.snd := rfl
  dsimp only [core, z_t]; rw [h0, h1, h2]

/-- **Proposition 3.2, Part 2**: odd (`\varepsilon^1`) component of
`dualAnalyticSomos5Seq` in terms of logarithmic derivatives of `x_n` with fixed `B_±^{(0)}`
(`S5shadows.tex:474, 516–533`). -/
theorem dualAnalyticSomos5Seq_snd_eq_fixedB (L : PeriodPair)
    {Aplus Aminus Bminus Z₀ K G₂ G₃ : DualNumber ℂ}
    (hg₂ : L.g₂ = G₂.fst) (hg₃ : L.g₃ = G₃.fst)
    (hAp : Aplus.fst ≠ 0) (hAm : Aminus.fst ≠ 0) (hBm : Bminus.fst ≠ 0)
    (hκ : K.fst ∉ L.lattice) (n : ℤ) (hzn : (n : ℂ) * K.fst + Z₀.fst ∉ L.lattice) :
    let x_n := analyticSomos5Seq L Aplus.fst Aminus.fst Bminus.fst K.fst Z₀.fst n
    let Bplus := sigmaDual K G₂ G₃ ^ 4 * Bminus
    let A := if n % 2 = 0 then Aplus else Aminus
    let B := if n % 2 = 0 then Bplus else Bminus
    let x_fixed := fun p ↦
      analyticSomos5FixedBInvariants Aplus.fst Aminus.fst Bplus.fst Bminus.fst Z₀.fst p n
    let p₀ := ![K.fst, G₂.fst, G₃.fst]
    (dualAnalyticSomos5Seq Aplus Aminus Bminus Z₀ K G₂ G₃ n).snd =
      x_n * (A.snd / A.fst + (n / 2 : ℤ) * (B.snd / B.fst) +
        Z₀.snd * L.weierstrassZeta ((n : ℂ) * K.fst + Z₀.fst) +
        (K.snd * TauCeti.partialDeriv 0 x_fixed p₀ +
          G₂.snd * TauCeti.partialDeriv 1 x_fixed p₀ +
          G₃.snd * TauCeti.partialDeriv 2 x_fixed p₀) / x_n) := by
  intro x_n Bplus A B x_fixed p₀
  have hσK_fst : (sigmaDual K G₂ G₃).fst = L.weierstrassSigma K.fst := by
    rw [sigmaDual_fst]; exact weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃
  have hσκ : L.weierstrassSigma K.fst ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ
  have hσz : L.weierstrassSigma ((n : ℂ) * K.fst + Z₀.fst) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hzn
  have hA0 : A.fst ≠ 0 := by dsimp [A]; split_ifs <;> assumption
  have hB0 : B.fst ≠ 0 := by dsimp [B, Bplus]; split_ifs <;> simp [hσK_fst, hσκ, hBm]
  set core : (Fin 3 → ℂ) → ℂ := fun p ↦
    (-(weierstrassSigmaInvariants ![p 0, p 1, p 2] ^ 4)⁻¹) ^ ((n / 2) ^ 2) *
      weierstrassSigmaInvariants ![(n : ℂ) * p 0 + Z₀.fst, p 1, p 2]
  obtain ⟨_, hcore_jet⟩ := coreDual_eq_evalDual3 L G₂ G₃ K Z₀.fst n hg₂ hg₃ hκ
  obtain ⟨_, _, hμ_fst⟩ := muDual_eq_jetAtZero L G₂ G₃ K hg₂ hg₃ hκ ((n / 2) ^ 2)
  have hσ_split := sigmaDual_add_z0_split L G₂ G₃ K Z₀ n hg₂ hg₃ hzn
  set C_scale : ℂ := A.fst * B.fst ^ (n / 2)
  have hC_ne : C_scale ≠ 0 := mul_ne_zero hA0 (zpow_ne_zero _ hB0)
  have hA_ite : A.fst = if n % 2 = 0 then Aplus.fst else Aminus.fst := by
    dsimp only [A]; split_ifs <;> rfl
  have hB_ite : B.fst = if n % 2 = 0 then Bplus.fst else Bminus.fst := by
    dsimp only [B]; split_ifs <;> rfl
  have hx_fixed_eq : x_fixed = fun p ↦ C_scale * core p := by
    ext p; dsimp only [x_fixed, analyticSomos5FixedBInvariants, C_scale, core]
    rw [hA_ite, hB_ite]; ring
  have hpd_scale : ∀ i : Fin 3, TauCeti.partialDeriv i x_fixed p₀ =
      C_scale * TauCeti.partialDeriv i core p₀ := fun i ↦ by
    rw [hx_fixed_eq]; exact congr_fun (TauCeti.partialDeriv_const_mul C_scale i) p₀
  have hcore_fst : core p₀ =
      (-(L.weierstrassSigma K.fst ^ 4)⁻¹) ^ ((n / 2) ^ 2) *
        L.weierstrassSigma ((n : ℂ) * K.fst + Z₀.fst) := by
    dsimp only [core, p₀]
    rw [weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃,
      weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃]
    rfl
  have hx_n_eq : x_n = C_scale * core p₀ := by
    dsimp only [x_n, C_scale, A, B, Bplus]; rw [analyticSomos5Seq_apply, hcore_fst]
    have hB_rw : (if n % 2 = 0 then sigmaDual K G₂ G₃ ^ 4 * Bminus else Bminus).fst =
        if n % 2 = 0 then L.weierstrassSigma K.fst ^ 4 * Bminus.fst else Bminus.fst := by
      rw [apply_ite TrivSqZeroExt.fst]; split_ifs <;> simp [hσK_fst]
    have hA_rw : (if n % 2 = 0 then Aplus else Aminus).fst =
        if n % 2 = 0 then Aplus.fst else Aminus.fst := by
      rw [apply_ite TrivSqZeroExt.fst]
    rw [hA_rw, hB_rw]; ring
  have hx_n_ne : x_n ≠ 0 := by
    rw [hx_n_eq, hcore_fst]
    exact mul_ne_zero hC_ne
      (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 4 hσκ)))) hσz)
  obtain ⟨hBz_fst, hBz_snd⟩ := ringZPow_dual_fst_snd hB0 (n / 2)
  set μD : DualNumber ℂ := -Ring.inverse (sigmaDual K G₂ G₃ ^ 4)
  have hU3 : ringZPow μD ((n / 2) ^ 2) * sigmaDual ((n : DualNumber ℂ) * K + Z₀) G₂ G₃ =
      evalDual3 core ![K, G₂, G₃] + inr (Z₀.snd * L.weierstrassZeta ((n : ℂ) * K.fst + Z₀.fst) *
        core p₀) := by
    have hμ_fst' : (ringZPow (-Ring.inverse (sigmaDual K G₂ G₃ ^ 4)) ((n / 2) ^ 2)).fst =
        (-(L.weierstrassSigma K.fst ^ 4)⁻¹) ^ ((n / 2) ^ 2) := hμ_fst
    rw [hσ_split, mul_add]; dsimp only [μD]; rw [hcore_jet]
    apply congrArg (evalDual3 core ![K, G₂, G₃] + ·)
    ext
    · simp [hμ_fst']
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        mul_zero, hμ_fst', hcore_fst]
      ring
  have hpK : (fun i : Fin 3 ↦ (![K, G₂, G₃] i).fst) = p₀ := by ext i; fin_cases i <;> rfl
  have heval_fst : (evalDual3 core ![K, G₂, G₃]).fst = core p₀ := by
    rw [evalDual3_fst, hpK]
  have heval_snd : (evalDual3 core ![K, G₂, G₃]).snd =
      K.snd * TauCeti.partialDeriv 0 core p₀ + G₂.snd * TauCeti.partialDeriv 1 core p₀ +
        G₃.snd * TauCeti.partialDeriv 2 core p₀ := by
    rw [evalDual3_snd, Fin.sum_univ_three, hpK]; rfl
  have hlhs_eq : dualAnalyticSomos5Seq Aplus Aminus Bminus Z₀ K G₂ G₃ n =
      (A * ringZPow B (n / 2)) *
        (ringZPow μD ((n / 2) ^ 2) * sigmaDual ((n : DualNumber ℂ) * K + Z₀) G₂ G₃) := by
    rw [dualAnalyticSomos5Seq_apply]; dsimp only [A, B, Bplus, μD]; ring
  rw [hlhs_eq, hU3]
  simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, hBz_fst,
    hBz_snd, heval_fst, heval_snd, hpd_scale 0, hpd_scale 1, hpd_scale 2]
  rw [hx_n_eq]; dsimp only [C_scale] at hC_ne ⊢
  have hcore_ne : core p₀ ≠ 0 := right_ne_zero_of_mul (hx_n_eq ▸ hx_n_ne)
  set p0 := TauCeti.partialDeriv 0 core p₀
  set p1 := TauCeti.partialDeriv 1 core p₀
  set p2 := TauCeti.partialDeriv 2 core p₀
  set ζv := L.weierstrassZeta ((n : ℂ) * K.fst + Z₀.fst)
  set b0 := B.fst ^ (n / 2)
  have hb0_ne : b0 ≠ 0 := zpow_ne_zero _ hB0
  change (A.fst * b0) *
        (K.snd * p0 + G₂.snd * p1 + G₃.snd * p2 + Z₀.snd * ζv * core p₀) +
      (A.fst * (b0 * ((n / 2 : ℤ) * (B.snd / B.fst))) + A.snd * b0) * core p₀ =
    A.fst * b0 * core p₀ * (A.snd / A.fst + (n / 2 : ℤ) * (B.snd / B.fst) + Z₀.snd * ζv +
      (K.snd * (A.fst * b0 * p0) + G₂.snd * (A.fst * b0 * p1) + G₃.snd * (A.fst * b0 * p2)) /
        (A.fst * b0 * core p₀))
  field_simp [hA0, hB0, hb0_ne, hcore_ne]; ring

private lemma partialDeriv_mul_eq {f g : (Fin 3 → ℂ) → ℂ} {p : Fin 3 → ℂ}
    (hf : DifferentiableAt ℂ f p) (hg : DifferentiableAt ℂ g p) (i : Fin 3) :
    TauCeti.partialDeriv i (fun q ↦ f q * g q) p =
      TauCeti.partialDeriv i f p * g p + f p * TauCeti.partialDeriv i g p := by
  have hfd : HasFDerivAt (fun q ↦ f q * g q)
      (f p • fderiv ℂ g p + g p • fderiv ℂ f p) p :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [TauCeti.partialDeriv_apply, hfd.fderiv, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← TauCeti.partialDeriv_apply, ← TauCeti.partialDeriv_apply]
  ring

private lemma partialDeriv_zpow_pow4_div {σ : (Fin 3 → ℂ) → ℂ} {p : Fin 3 → ℂ}
    (hσ : DifferentiableAt ℂ σ p) (hσ0 : σ p ≠ 0) (k : ℤ) (i : Fin 3) :
    TauCeti.partialDeriv i (fun q ↦ (σ q ^ 4) ^ k / (σ p ^ 4) ^ k) p =
      4 * (k : ℂ) * (TauCeti.partialDeriv i σ p / σ p) := by
  have hc_ne : (σ p ^ 4) ^ k ≠ 0 := zpow_ne_zero _ (pow_ne_zero 4 hσ0)
  have h4 : HasFDerivAt (fun q ↦ σ q ^ 4)
      ((4 * σ p ^ 3) • fderiv ℂ σ p) p := by
    simpa [Nat.add_sub_cancel] using hσ.hasFDerivAt.pow 4
  have hz : HasFDerivAt (fun q ↦ (σ q ^ 4) ^ k)
      (((k : ℂ) * (σ p ^ 4) ^ (k - 1)) • ((4 * σ p ^ 3) • fderiv ℂ σ p)) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun u : ℂ ↦ u ^ k) (f := fun q ↦ σ q ^ 4) p
      (hasDerivAt_zpow k (σ p ^ 4) (Or.inl (pow_ne_zero 4 hσ0))) h4
  have hdiv : HasFDerivAt (fun q ↦ (σ q ^ 4) ^ k / (σ p ^ 4) ^ k)
      (((σ p ^ 4) ^ k)⁻¹ •
        (((k : ℂ) * (σ p ^ 4) ^ (k - 1)) • ((4 * σ p ^ 3) • fderiv ℂ σ p))) p := by
    simpa [div_eq_inv_mul] using hz.const_mul ((σ p ^ 4) ^ k)⁻¹
  rw [TauCeti.partialDeriv_apply, hdiv.fderiv, smul_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ← TauCeti.partialDeriv_apply]
  have hsub : (σ p ^ 4) ^ (k - 1) * σ p ^ 4 = (σ p ^ 4) ^ k := by
    rw [← zpow_add_one₀ (pow_ne_zero 4 hσ0), sub_add_cancel]
  calc ((σ p ^ 4) ^ k)⁻¹ * ((k : ℂ) * (σ p ^ 4) ^ (k - 1) *
          (4 * σ p ^ 3 * TauCeti.partialDeriv i σ p))
      = ((σ p ^ 4) ^ k)⁻¹ * (4 * (k : ℂ) * ((σ p ^ 4) ^ (k - 1) * σ p ^ 4) *
          TauCeti.partialDeriv i σ p) / σ p := by
        field_simp [hσ0]
    _ = 4 * (k : ℂ) * (TauCeti.partialDeriv i σ p / σ p) := by
        rw [hsub]; field_simp [hσ0, hc_ne]

private lemma even_x_inv_partialDeriv (L : PeriodPair)
    {Aplus Aminus : ℂ} {Bminus : DualNumber ℂ} {z₀ : ℂ} {K G₂ G₃ : DualNumber ℂ}
    (hg₂ : L.g₂ = G₂.fst) (hg₃ : L.g₃ = G₃.fst) (hκ : K.fst ∉ L.lattice)
    {n : ℤ} (heven : n % 2 = 0) :
    let p₀ := ![K.fst, G₂.fst, G₃.fst]
    let Bplus0 := (sigmaDual K G₂ G₃ ^ 4 * Bminus).fst
    let x_fixed := fun p ↦ analyticSomos5FixedBInvariants Aplus Aminus Bplus0 Bminus.fst z₀ p n
    let x_inv := fun p ↦ analyticSomos5Invariants Aplus Aminus Bminus.fst z₀ p n
    let x_n := analyticSomos5Seq L Aplus Aminus Bminus.fst K.fst z₀ n
    ∀ i : Fin 3, TauCeti.partialDeriv i x_inv p₀ =
      TauCeti.partialDeriv i x_fixed p₀ +
        x_n * ((n / 2 : ℤ) * (4 * (TauCeti.partialDeriv i weierstrassSigmaInvariants p₀ /
          weierstrassSigmaInvariants p₀))) := by
  intro p₀ Bplus0 x_fixed x_inv x_n i
  have hσκ : L.weierstrassSigma K.fst ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ
  have hp₀_σ : weierstrassSigmaInvariants p₀ = L.weierstrassSigma K.fst :=
    weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃
  have hs0 : weierstrassSigmaInvariants p₀ ≠ 0 := hp₀_σ ▸ hσκ
  have hσK_fst : (sigmaDual K G₂ G₃).fst = weierstrassSigmaInvariants p₀ := by rw [sigmaDual_fst]
  have hBp0 : Bplus0 = weierstrassSigmaInvariants p₀ ^ 4 * Bminus.fst := by
    dsimp only [Bplus0]; rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, hσK_fst]
  have hx_fixed_p₀ : x_fixed p₀ = x_n := by
    dsimp only [x_fixed, analyticSomos5FixedBInvariants, x_n]
    rw [analyticSomos5Seq_apply]; simp only [heven, ↓reduceIte, hBp0]
    have hpz : weierstrassSigmaInvariants ![(n : ℂ) * p₀ 0 + z₀, p₀ 1, p₀ 2] =
        L.weierstrassSigma ((n : ℂ) * K.fst + z₀) :=
      weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃
    have hpσ : weierstrassSigmaInvariants ![p₀ 0, p₀ 1, p₀ 2] = L.weierstrassSigma K.fst :=
      weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃
    rw [hpz, hpσ, hp₀_σ]
  have hf_diff : DifferentiableAt ℂ x_fixed p₀ := by
    have h1eq : (fun p : Fin 3 → ℂ ↦ weierstrassSigmaInvariants ![p 0, p 1, p 2]) =
        fun p ↦ weierstrassSigmaInvariants ![(1 : ℂ) * p 0 + 0, p 1, p 2] := by
      ext p; congr 1; ext i; fin_cases i <;> simp
    have h1 : DifferentiableAt ℂ
        (fun p : Fin 3 → ℂ ↦ weierstrassSigmaInvariants ![p 0, p 1, p 2]) p₀ := by
      rw [h1eq]; exact differentiableAt_sigma_arg L (p₀ := p₀) hg₂ hg₃ 1 0
    have h2 := differentiableAt_sigma_arg L (p₀ := p₀) hg₂ hg₃ n z₀
    have hs4 : weierstrassSigmaInvariants ![p₀ 0, p₀ 1, p₀ 2] ^ 4 ≠ 0 := pow_ne_zero 4 hs0
    have hm0 : -(weierstrassSigmaInvariants ![p₀ 0, p₀ 1, p₀ 2] ^ 4)⁻¹ ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero hs4)
    exact ((differentiableAt_const _).mul
      ((hasDerivAt_zpow ((n / 2) ^ 2) _ (Or.inl hm0)).differentiableAt.comp p₀
        ((h1.pow 4).inv hs4).neg)).mul h2
  have hσ_diff : DifferentiableAt ℂ weierstrassSigmaInvariants p₀ :=
    weierstrassSigmaInvariants_diff_at L hg₂ hg₃
  let ratio : (Fin 3 → ℂ) → ℂ := fun p ↦
    (weierstrassSigmaInvariants p ^ 4) ^ (n / 2) / (weierstrassSigmaInvariants p₀ ^ 4) ^ (n / 2)
  have hpow4 : DifferentiableAt ℂ (fun p ↦ weierstrassSigmaInvariants p ^ 4) p₀ := hσ_diff.pow 4
  have hzpow : DifferentiableAt ℂ (fun p ↦ (weierstrassSigmaInvariants p ^ 4) ^ (n / 2)) p₀ :=
    hpow4.zpow (Or.inl (pow_ne_zero 4 hs0))
  have hratio_diff : DifferentiableAt ℂ ratio p₀ := by
    have hdiv : ratio = fun p ↦
        (weierstrassSigmaInvariants p ^ 4) ^ (n / 2) *
          ((weierstrassSigmaInvariants p₀ ^ 4) ^ (n / 2))⁻¹ := by
      ext p; exact div_eq_mul_inv _ _
    rw [hdiv]
    exact hzpow.mul (differentiableAt_const _)
  have hev_eq : x_inv =ᶠ[𝓝 p₀] fun p ↦ ratio p * x_fixed p := by
    filter_upwards [hσ_diff.continuousAt.eventually_ne hs0] with p _
    have hp_id : ![p 0, p 1, p 2] = p := by ext j; fin_cases j <;> rfl
    dsimp only [x_inv, x_fixed, analyticSomos5Invariants, analyticSomos5FixedBInvariants, ratio]
    simp only [heven, ↓reduceIte, hBp0, hp_id]
    rw [mul_zpow, mul_zpow]
    have hp0_ne : (weierstrassSigmaInvariants p₀ ^ 4) ^ (n / 2) ≠ 0 :=
      zpow_ne_zero _ (pow_ne_zero 4 hs0)
    field_simp [hp0_ne]
  have hpd_congr : TauCeti.partialDeriv i x_inv p₀ =
      TauCeti.partialDeriv i (fun p ↦ ratio p * x_fixed p) p₀ := by
    rw [TauCeti.partialDeriv_apply, TauCeti.partialDeriv_apply, hev_eq.fderiv_eq]
  have hr0 : ratio p₀ = 1 := div_self (zpow_ne_zero _ (pow_ne_zero 4 hs0))
  rw [hpd_congr, partialDeriv_mul_eq hratio_diff hf_diff i,
    partialDeriv_zpow_pow4_div hσ_diff hs0 (n / 2) i, hr0, hx_fixed_p₀]
  ring

private lemma sigmaDual_pow4_mul_snd_div (L : PeriodPair) {K G₂ G₃ Bminus : DualNumber ℂ}
    (hg₂ : L.g₂ = G₂.fst) (hg₃ : L.g₃ = G₃.fst) (hBm : Bminus.fst ≠ 0) (hκ : K.fst ∉ L.lattice) :
    let p₀ := ![K.fst, G₂.fst, G₃.fst]
    let Bplus := sigmaDual K G₂ G₃ ^ 4 * Bminus
    Bplus.snd / Bplus.fst = Bminus.snd / Bminus.fst +
      4 * ((sigmaDual K G₂ G₃).snd / weierstrassSigmaInvariants p₀) := by
  intro p₀ Bplus
  have hσκ : L.weierstrassSigma K.fst ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ
  have hp₀_σ : weierstrassSigmaInvariants p₀ = L.weierstrassSigma K.fst :=
    weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃
  have hσK_fst : (sigmaDual K G₂ G₃).fst = weierstrassSigmaInvariants p₀ := by rw [sigmaDual_fst]
  have hs0 : weierstrassSigmaInvariants p₀ ≠ 0 := hp₀_σ ▸ hσκ
  obtain ⟨h4f, h4s⟩ := dualNumber_pow_fst_snd (sigmaDual K G₂ G₃) (hσK_fst ▸ hs0) 4
  rw [hσK_fst] at h4f h4s
  dsimp only [Bplus]
  rw [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, h4f, h4s]
  push_cast
  field_simp [hs0, hBm]

/-- Substituted-`B_+` form of `\label{ExpandedDualSolution}` (`S5shadows.tex:572, 583`): writing
`B_+ = \sigma(\kappa; g_2, g_3)^4 B_-` inside `analyticSomos5Invariants` absorbs the
`B_+^{(1)} / B_+^{(0)} - B_-^{(1)} / B_-^{(0)}` variation into the `(κ, g₂, g₃)` logarithmic
derivatives, leaving `(n / 2 : ℤ) * (Bminus.snd / Bminus.fst)`. -/
theorem dualAnalyticSomos5Seq_snd_eq (L : PeriodPair)
    {Aplus Aminus Bminus Z₀ K G₂ G₃ : DualNumber ℂ}
    (hg₂ : L.g₂ = G₂.fst) (hg₃ : L.g₃ = G₃.fst)
    (hAp : Aplus.fst ≠ 0) (hAm : Aminus.fst ≠ 0) (hBm : Bminus.fst ≠ 0)
    (hκ : K.fst ∉ L.lattice) (n : ℤ) (hzn : (n : ℂ) * K.fst + Z₀.fst ∉ L.lattice) :
    let x_n := analyticSomos5Seq L Aplus.fst Aminus.fst Bminus.fst K.fst Z₀.fst n
    let A := if n % 2 = 0 then Aplus else Aminus
    let x_inv := fun p ↦
      analyticSomos5Invariants Aplus.fst Aminus.fst Bminus.fst Z₀.fst p n
    let p₀ := ![K.fst, G₂.fst, G₃.fst]
    (dualAnalyticSomos5Seq Aplus Aminus Bminus Z₀ K G₂ G₃ n).snd =
      x_n * (A.snd / A.fst + (n / 2 : ℤ) * (Bminus.snd / Bminus.fst) +
        Z₀.snd * L.weierstrassZeta ((n : ℂ) * K.fst + Z₀.fst) +
        (K.snd * TauCeti.partialDeriv 0 x_inv p₀ +
          G₂.snd * TauCeti.partialDeriv 1 x_inv p₀ +
          G₃.snd * TauCeti.partialDeriv 2 x_inv p₀) / x_n) := by
  intro x_n A x_inv p₀
  rw [dualAnalyticSomos5Seq_snd_eq_fixedB L hg₂ hg₃ hAp hAm hBm hκ n hzn]
  by_cases heven : n % 2 = 0
  · have hσκ : L.weierstrassSigma K.fst ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ
    have hσz : L.weierstrassSigma ((n : ℂ) * K.fst + Z₀.fst) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp hzn
    have hp₀_σ : weierstrassSigmaInvariants p₀ = L.weierstrassSigma K.fst :=
      weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃
    have hs0 : weierstrassSigmaInvariants p₀ ≠ 0 := hp₀_σ ▸ hσκ
    have hx_n_ne : x_n ≠ 0 := by
      dsimp only [x_n]; rw [analyticSomos5Seq_apply]; simp only [heven, ↓reduceIte]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hAp
        (zpow_ne_zero _ (mul_ne_zero (pow_ne_zero 4 hσκ) hBm)))
        (zpow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 4 hσκ))))) hσz
    have hBp_snd := sigmaDual_pow4_mul_snd_div L hg₂ hg₃ hBm hκ
    have hpd_diff := even_x_inv_partialDeriv L (Aplus := Aplus.fst) (Aminus := Aminus.fst)
      (Bminus := Bminus) (z₀ := Z₀.fst) hg₂ hg₃ hκ heven
    have hσK_snd : (sigmaDual K G₂ G₃).snd =
        K.snd * TauCeti.partialDeriv 0 weierstrassSigmaInvariants p₀ +
          G₂.snd * TauCeti.partialDeriv 1 weierstrassSigmaInvariants p₀ +
          G₃.snd * TauCeti.partialDeriv 2 weierstrassSigmaInvariants p₀ := by
      rw [sigmaDual_def, evalDual3_snd, Fin.sum_univ_three]
      have hpK : (fun j : Fin 3 ↦ (![K, G₂, G₃] j).fst) = p₀ := by ext j; fin_cases j <;> rfl
      rw [hpK]; rfl
    set Bplus := sigmaDual K G₂ G₃ ^ 4 * Bminus
    set x_fixed := fun p ↦
      analyticSomos5FixedBInvariants Aplus.fst Aminus.fst Bplus.fst Bminus.fst Z₀.fst p n
    have hA_rw : (if n % 2 = 0 then Aplus else Aminus) = Aplus :=
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h heven))
    have hB_rw : (if n % 2 = 0 then Bplus else Bminus) = Bplus :=
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h heven))
    dsimp only [A, Bplus, x_fixed, p₀, x_n] at *
    rw [hA_rw, hB_rw, hBp_snd, hpd_diff 0, hpd_diff 1, hpd_diff 2, hσK_snd]
    field_simp [hx_n_ne, hs0, hAp]; ring
  · have hfx : x_inv = fun p ↦
        analyticSomos5FixedBInvariants Aplus.fst Aminus.fst
          (sigmaDual K G₂ G₃ ^ 4 * Bminus).fst Bminus.fst Z₀.fst p n := by
      ext p
      simp only [x_inv, analyticSomos5Invariants_def, analyticSomos5FixedBInvariants_def, heven,
        ↓reduceIte]
    simp only [A, heven, ↓reduceIte]; rw [hfx]

end Papers.arxiv_2409_00406

end
