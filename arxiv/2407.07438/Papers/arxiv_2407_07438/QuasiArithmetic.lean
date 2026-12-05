module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinmi Hwang, Sejong Kim, "Near-order
   relation of power means", arXiv:2407.07438, https://arxiv.org/abs/2407.07438. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07438.MultiMeansDefs
public import Papers.arxiv_2407_07438.NearOrder

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.RingInverseOrder
import Mathlib.Analysis.Convex.Jensen

/-!
# Quasi-Arithmetic Means, Operator Convexity, and Near-Order Monotonicity

Formalization of Section 4 of `arXiv:2407.07438v1` for general unital $C^*$-algebras:
1. Operator convexity (`convexOn_rpow_Icc_one_two`) and weighted Jensen (`harmMean_le_arithMean`,
   `rpow_arithMean_le_sum`, `sum_rpow_le_rpow_arithMean`).
2. `[Kim18]` Loewner chain (`quasiArithMean_le_mono_of_one_le`, `quasiArithMean_chain_kim18`).
3. Norm limit `\eqref{E:guasi=LE}` (`tendsto_quasiArithMean_zero`, `norm_cfc_log_one_add_sub_le`,
   `norm_exp_smul_sub_one_sub_le`, `tendsto_rpow_inv_of_hasDerivAt_one`).
4. Variable monotonicity `\eqref{E:mono-variables}` (`quasiArithMean_nearOrder_mono`).
5. Parameter chain `Theorem \ref{T:mono-Quasi}` (`quasiArithMean_mono_nearOrder_chain`,
   `quasiArithMean₀_mono_nearOrder_chain`).
6. One-sided limits (`tendsto_quasiArithMean_logEuclidMean_right`,
   `tendsto_quasiArithMean_logEuclidMean_left`), repaired chain (`quasiArithMean_combined_chain`),
   `1 ≤ p ≤ 2` bounds (`quasiArithMean_inv_le_arithMean_of_one_le_two`), and `p = 3` refutation
   (`not_quasiArithMean_inv_le_arithMean`).

## Main declarations

* `convexOn_rpow_Icc_one_two`, `harmMean_le_arithMean`, `rpow_arithMean_le_sum`,
  `sum_rpow_le_rpow_arithMean`.
* `quasiArithMean_le_mono_of_one_le`, `quasiArithMean_le_mono_of_le_neg_one`,
  `quasiArithMean_chain_kim18`.
* `norm_cfc_log_one_add_sub_le`, `norm_exp_smul_sub_one_sub_le`,
  `tendsto_rpow_inv_of_hasDerivAt_one`, `tendsto_quasiArithMean_zero`.
* `quasiArithMean_nearOrder_mono_pos`, `quasiArithMean_nearOrder_mono_neg`,
  `quasiArithMean_nearOrder_mono`, `quasiArithMean_nearOrder_arithMean`,
  `harmMean_nearOrder_quasiArithMean`, `quasiArithMean_nearOrder_mono_param`,
  `quasiArithMean_nearOrder_mono_param_neg`, `logEuclidMean_nearOrder_quasiArithMean`,
  `quasiArithMean_nearOrder_logEuclidMean`, `quasiArithMean_mono_nearOrder_chain`,
  `quasiArithMean₀`, `quasiArithMean₀_mono_nearOrder_chain`.
* `tendsto_quasiArithMean_logEuclidMean_right`, `tendsto_quasiArithMean_logEuclidMean_left`,
  `quasiArithMean_inv_le_arithMean_of_one_le_two`,
  `harmMean_le_quasiArithMean_neg_inv_of_one_le_two`, `quasiArithMean_combined_chain`,
  `not_quasiArithMean_inv_le_arithMean`.

## Source correspondence (`main.tex`)

* `[Kim18]` Loewner chain (`main.tex:465-471`): `quasiArithMean_le_mono_of_one_le`,
  `quasiArithMean_le_mono_of_le_neg_one`, `quasiArithMean_chain_kim18`.
* `\eqref{E:guasi=LE}` (`main.tex:457`): `tendsto_quasiArithMean_zero`.
* Variable monotonicity (`\eqref{E:mono-variables}`, `main.tex:476-482`):
  `quasiArithMean_nearOrder_mono`.
* `Theorem \ref{T:mono-Quasi}` (`\eqref{E:mono-parameters}`, `main.tex:526-532`):
  `quasiArithMean_mono_nearOrder_chain`, `quasiArithMean₀_mono_nearOrder_chain`.
* One-sided near-order convergence Corollary (`main.tex:567-575`):
  `tendsto_quasiArithMean_logEuclidMean_right`, `tendsto_quasiArithMean_logEuclidMean_left`.
* Combined chain Remark (`main.tex:577-582`): `quasiArithMean_inv_le_arithMean_of_one_le_two`,
  `harmMean_le_quasiArithMean_neg_inv_of_one_le_two`, `quasiArithMean_combined_chain`,
  `not_quasiArithMean_inv_le_arithMean`.

## Formalization Notes

* **Erratum 5** (Remark in Section 4, `main.tex:577-582`): the combined chain states
  `Q_{1/p} \leq \mathcal{A}` (and symmetrically `\mathcal{H} \leq Q_{-1/p}`) in the Loewner order
  for `p \ge 1`. While valid for `1 \le p \le 2` (`quasiArithMean_inv_le_arithMean_of_one_le_two`),
  it fails in general for `p > 2` (`not_quasiArithMean_inv_le_arithMean` at `p = 3` on
  `EuclideanSpace ℂ (Fin 2)`). The universally valid order in `quasiArithMean_combined_chain` is
  `nearOrder` (`\preceq`).
-/

public section

namespace Papers.arxiv_2407_07438

open Filter MeasureTheory Ring Set Topology
open scoped CStarAlgebra InnerProductSpace NNReal

section ConvexityAndJensen

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma cfcₙ_rpowIntegrand₁₂_eq {a : A} (ha : 0 ≤ a) {p t : ℝ}
    (hp : p ∈ Ioo (1 : ℝ) 2) (ht : 0 < t) :
    cfcₙ (Real.rpowIntegrand₁₂ p t) a =
      t ^ (p - 1) • (t⁻¹ • a + t • Ring.inverse (algebraMap ℝ A t + a) - 1) := by
  have hq : ∀ x ∈ quasispectrum ℝ a, 0 ≤ x := quasispectrum_nonneg_of_nonneg a ha
  have hsp : ∀ x ∈ spectrum ℝ a, (fun z : ℝ ↦ t + z) x ≠ 0 :=
    fun x hx ↦ by dsimp; linarith [spectrum_nonneg_of_nonneg ha hx]
  have hc3 : ContinuousOn (fun x : ℝ ↦ (t + x)⁻¹) (spectrum ℝ a) :=
    ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) hsp
  have hc2 : ContinuousOn (fun x : ℝ ↦ t⁻¹ * x + t * (t + x)⁻¹) (spectrum ℝ a) :=
    (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hc3)
  have hcont : ContinuousOn (Real.rpowIntegrand₁₂ p t) (quasispectrum ℝ a) := by
    refine ContinuousOn.congr (f := fun x : ℝ ↦ t ^ (p - 1) * (t⁻¹ * x + t * (t + x)⁻¹ - 1))
      ?_ (fun x _ ↦ rfl)
    refine ContinuousOn.mul continuousOn_const ((ContinuousOn.add
      (continuousOn_const.mul continuousOn_id) (continuousOn_const.mul
        (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id)
          fun x hx ↦ by dsimp; linarith [hq x hx]))).sub continuousOn_const)
  rw [cfcₙ_eq_cfc (hf := hcont) (hf0 := Real.rpowIntegrand₁₂_zero ht)]
  have hc1 : ContinuousOn (fun x : ℝ ↦ t⁻¹ * x + t * (t + x)⁻¹ - 1) (spectrum ℝ a) :=
    hc2.sub continuousOn_const
  have hfn : cfc (Real.rpowIntegrand₁₂ p t) a =
      cfc (fun x : ℝ ↦ t ^ (p - 1) * (t⁻¹ * x + t * (t + x)⁻¹ - 1)) a := cfc_congr fun _ _ ↦ rfl
  have hadd : cfc (fun z : ℝ ↦ t + z) a = algebraMap ℝ A t + a := by
    rw [cfc_const_add t (fun z : ℝ ↦ z) a continuousOn_id ha.isSelfAdjoint,
      cfc_id' ℝ a ha.isSelfAdjoint]
  rw [hfn, cfc_const_mul (t ^ (p - 1)) _ a hc1]
  congr 1
  rw [cfc_sub (fun x : ℝ ↦ t⁻¹ * x + t * (t + x)⁻¹) (fun _ : ℝ ↦ 1) a hc2 continuousOn_const,
    cfc_add (f := fun x : ℝ ↦ t⁻¹ * x) (g := fun x : ℝ ↦ t * (t + x)⁻¹) (a := a)
      (continuousOn_const.mul continuousOn_id) (continuousOn_const.mul hc3),
    cfc_const_mul t⁻¹ (fun x : ℝ ↦ x) a continuousOn_id, cfc_id' ℝ a ha.isSelfAdjoint,
    cfc_const_mul t (fun x : ℝ ↦ (t + x)⁻¹) a hc3, cfc_inv (fun z : ℝ ↦ t + z) a hsp,
    hadd, cfc_const_one ℝ a]

private lemma convexOn_cfcₙ_rpowIntegrand₁₂ {p t : ℝ} (hp : p ∈ Ioo (1 : ℝ) 2) (ht : 0 < t) :
    ConvexOn ℝ (Ici (0 : A)) (cfcₙ (Real.rpowIntegrand₁₂ p t)) := by
  have hlin : ConvexOn ℝ (Ici (0 : A)) (fun a : A ↦ t⁻¹ • a) :=
    (t⁻¹ • LinearMap.id).convexOn (convex_Ici 0)
  have hinv : ConvexOn ℝ (Ici (0 : A))
      (fun a : A ↦ t • Ring.inverse (algebraMap ℝ A t + a)) :=
    (CStarAlgebra.convexOn_ringInverse_algebraMap_add ht).smul ht.le
  have hrhs : ConvexOn ℝ (Ici (0 : A))
      (fun a : A ↦ t ^ (p - 1) • (t⁻¹ • a + t • Ring.inverse (algebraMap ℝ A t + a) - 1)) :=
    ((hlin.add hinv).sub (concaveOn_const (1 : A) (convex_Ici 0))).smul
      (Real.rpow_nonneg ht.le (p - 1))
  exact hrhs.congr fun a ha ↦ (cfcₙ_rpowIntegrand₁₂_eq ha hp ht).symm

/-- Operator convexity of `a ↦ a ^ p` on the positive semidefinite cone `Ici (0 : A)`
for `p ∈ [1, 2]` in any unital $C^*$-algebra. -/
theorem convexOn_rpow_Icc_one_two {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
    ConvexOn ℝ (Ici (0 : A)) (fun a : A ↦ a ^ p) := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp1
  · exact (convexOn_id (convex_Ici (0 : A))).congr fun a ha ↦ (CFC.rpow_one a ha).symm
  rcases eq_or_lt_of_le hp.2 with rfl | hp2
  · refine ⟨convex_Ici 0, fun a ha b hb c d hc hd hcd ↦ ?_⟩
    dsimp only
    have hcomb : 0 ≤ c • a + d • b := add_nonneg (smul_nonneg hc ha) (smul_nonneg hd hb)
    have hsq : ∀ {m : A}, 0 ≤ m → m ^ (2 : ℝ) = m * m := fun {m} hm ↦ by
      simpa only [Nat.cast_ofNat, sq] using CFC.rpow_natCast m 2 hm
    rw [hsq ha, hsq hb, hsq hcomb, show c = 1 - d by linarith, ← sub_nonneg]
    have hexpand : (1 - d) • (a * a) + d • (b * b) -
          ((1 - d) • a + d • b) * ((1 - d) • a + d • b) =
        ((1 - d) * d) • (star (a - b) * (a - b)) := by
      rw [star_sub, ha.isSelfAdjoint.star_eq, hb.isSelfAdjoint.star_eq]
      simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      module
    rw [hexpand]
    exact smul_nonneg (mul_nonneg (by linarith) hd) (star_mul_self_nonneg (a - b))
  · let pnn : ℝ≥0 := ⟨p, by linarith⟩
    have hpnn_pos : 0 < pnn := lt_trans zero_lt_one hp1
    obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₁₂ A
      (⟨hp1, hp2⟩ : pnn ∈ Ioo (1 : ℝ≥0) 2)
    have heq : (Ici (0 : A)).EqOn (fun a : A ↦ a ^ p)
        (fun a : A ↦ ∫ t in Ioi 0, cfcₙ (Real.rpowIntegrand₁₂ (pnn : ℝ) t) a ∂μ) := fun a ha ↦ by
      dsimp only; change a ^ (pnn : ℝ) = _
      rw [← CFC.nnrpow_eq_rpow hpnn_pos]; exact (hμ a ha).2
    refine ConvexOn.congr ?_ heq.symm
    refine integral_convexOn_of_integrand_ae (convex_Ici 0) ?_ fun a ha ↦ (hμ a ha).1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact convexOn_cfcₙ_rpowIntegrand₁₂ ⟨hp1, hp2⟩ ht

/-- Weighted operator harmonic–arithmetic mean inequality:
`\mathcal{H}(\omega; \mathbb{A}) \le \mathcal{A}(\omega; \mathbb{A})`. -/
theorem harmMean_le_arithMean {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    harmMean ω a ≤ arithMean ω a := by
  have hconv := CStarAlgebra.convexOn_ringInverse (A := A)
  have hle : (arithMean ω a)⁻¹ʳ ≤ ∑ j, ω j • (a j)⁻¹ʳ := by
    rw [arithMean_def]
    exact hconv.map_sum_le (fun j _ ↦ hω.nonneg j) hω.sum_eq_one (fun j _ ↦ ha j)
  have hSa := isStrictlyPositive_arithMean hω ha
  have hSb := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).ringInverse
  rw [harmMean_def]
  simpa only [Ring.inverse_inverse hSa.isUnit] using
    (ringInverse_le_ringInverse_iff hSb hSa.ringInverse).mpr hle

/-- Weighted operator Jensen inequality for `x ↦ x ^ p` with `p ∈ [1, 2]`. -/
theorem rpow_arithMean_le_sum {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) {n : ℕ} {ω : Fin n → ℝ}
    (hω : IsPosProbVec ω) {a : Fin n → A} (ha : ∀ j, 0 ≤ a j) :
    (arithMean ω a) ^ p ≤ ∑ j, ω j • (a j) ^ p :=
  (convexOn_rpow_Icc_one_two hp).map_sum_le (fun j _ ↦ hω.nonneg j) hω.sum_eq_one
    (fun j _ ↦ ha j)

/-- Weighted operator Jensen inequality for `x ↦ x ^ p` with `p ∈ [0, 1]`. -/
theorem sum_rpow_le_rpow_arithMean {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {n : ℕ} {ω : Fin n → ℝ}
    (hω : IsPosProbVec ω) {a : Fin n → A} (ha : ∀ j, 0 ≤ a j) :
    ∑ j, ω j • (a j) ^ p ≤ (arithMean ω a) ^ p :=
  (CFC.concaveOn_rpow hp).le_map_sum (fun j _ ↦ hω.nonneg j) hω.sum_eq_one
    (fun j _ ↦ ha j)

end ConvexityAndJensen

section Kim18

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma quasiArithMean_le_mono_of_le_two_mul {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t)
    (ht2 : t ≤ 2 * s) {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    quasiArithMean s ω a ≤ quasiArithMean t ω a := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hjensen := rpow_arithMean_le_sum ⟨(one_le_div hs0).mpr hst, (div_le_iff₀ hs0).mpr ht2⟩
    hω (fun j ↦ ((ha j).rpow (a j) s).nonneg)
  have hrhs_eq : ∑ j, ω j • ((a j) ^ s) ^ (t / s) = ∑ j, ω j • (a j) ^ t :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [CFC.rpow_rpow (a j) s (t / s) (ha j), mul_div_cancel₀ _ hs0.ne']
  rw [arithMean_def, hrhs_eq] at hjensen
  have hstep := CFC.rpow_le_rpow (p := 1 / t)
    ⟨by positivity, (div_le_one ht0).mpr (by linarith)⟩ hjensen
  have hSs := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).rpow (a j) s
  rwa [CFC.rpow_rpow _ (t / s) (1 / t) hSs,
    show t / s * (1 / t) = 1 / s by field_simp [hs0.ne', ht0.ne']] at hstep

private lemma quasiArithMean_le_mono_of_le_pow_two {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    ∀ (k : ℕ) {s t : ℝ}, 1 ≤ s → s ≤ t → t ≤ (2 : ℝ) ^ k * s →
      quasiArithMean s ω a ≤ quasiArithMean t ω a
  | 0, s, t, hs, hst, hk => by
    rw [pow_zero, one_mul] at hk; rw [le_antisymm hst hk]
  | k + 1, s, t, hs, hst, hk => by
    by_cases h2 : t ≤ 2 * s
    · exact quasiArithMean_le_mono_of_le_two_mul hs hst h2 hω ha
    · push Not at h2
      have hk' : t / 2 ≤ (2 : ℝ) ^ k * s := by rw [pow_succ'] at hk; linarith
      exact (quasiArithMean_le_mono_of_le_pow_two hω ha k hs (by linarith) hk').trans
        (quasiArithMean_le_mono_of_le_two_mul (by linarith) (by linarith) (by linarith) hω ha)

/-- `[Kim18]` Loewner monotonicity of `quasiArithMean` for parameters `1 ≤ s ≤ t`. -/
theorem quasiArithMean_le_mono_of_one_le {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    quasiArithMean s ω a ≤ quasiArithMean t ω a := by
  have hs0 : 0 < s := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (t / s)
  have hnat : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  exact quasiArithMean_le_mono_of_le_pow_two hω ha k hs hst ((div_le_iff₀ hs0).mp (by linarith))

/-- `[Kim18]` Loewner monotonicity of `quasiArithMean` for negative parameters `s ≤ t ≤ -1`. -/
theorem quasiArithMean_le_mono_of_le_neg_one {s t : ℝ} (hst : s ≤ t) (ht : t ≤ -1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    quasiArithMean s ω a ≤ quasiArithMean t ω a := by
  have ha_inv : ∀ j, IsStrictlyPositive (a j)⁻¹ʳ := fun j ↦ (ha j).ringInverse
  have hinv := (ringInverse_le_ringInverse_iff
    (isStrictlyPositive_quasiArithMean (-s) hω ha_inv)
    (isStrictlyPositive_quasiArithMean (-t) hω ha_inv)).mpr
    (quasiArithMean_le_mono_of_one_le (by linarith) (by linarith) hω ha_inv)
  rwa [← quasiArithMean_neg (by linarith) hω ha, ← quasiArithMean_neg (by linarith) hω ha] at hinv

/-- `[Kim18]` full Loewner-order chain for `1 ≤ s ≤ t`:
`Q_{-t} ≤ Q_{-s} ≤ \mathcal{H} ≤ \mathcal{A} ≤ Q_s ≤ Q_t`. -/
theorem quasiArithMean_chain_kim18 {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    quasiArithMean (-t) ω a ≤ quasiArithMean (-s) ω a ∧
      quasiArithMean (-s) ω a ≤ harmMean ω a ∧
      harmMean ω a ≤ arithMean ω a ∧
      arithMean ω a ≤ quasiArithMean s ω a ∧
      quasiArithMean s ω a ≤ quasiArithMean t ω a :=
  ⟨quasiArithMean_le_mono_of_le_neg_one (by linarith) (by linarith) hω ha,
    by rw [← quasiArithMean_neg_one hω ha]
       exact quasiArithMean_le_mono_of_le_neg_one (by linarith) le_rfl hω ha,
    harmMean_le_arithMean hω ha,
    by rw [← quasiArithMean_one hω ha]
       exact quasiArithMean_le_mono_of_one_le le_rfl hs hω ha,
    quasiArithMean_le_mono_of_one_le hs hst hω ha⟩

end Kim18

section NormLimitToLogEuclidean

section CStarBounds

variable {A : Type*} [CStarAlgebra A]

private lemma abs_log_one_add_sub_le_sq {r : ℝ} (hr : |r| ≤ 1 / 2) :
    |Real.log (1 + r) - r| ≤ r ^ 2 := by
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  have h1r_pos : 0 < 1 + r := by linarith
  have hupper : Real.log (1 + r) - r ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1r_pos]
  have hlower : r - r ^ 2 ≤ Real.log (1 + r) := by
    rcases le_or_gt 0 r with hr0 | hr0
    · have hlog := Real.le_log_one_add_of_nonneg hr0
      have hdiff : 0 ≤ 2 * r / (r + 2) - (r - r ^ 2) := by
        have hpos : 0 < r + 2 := by linarith
        rw [show 2 * r / (r + 2) - (r - r ^ 2) = r ^ 2 * (r + 1) / (r + 2) by
          field_simp [hpos.ne']; ring]
        positivity
      linarith
    · let x : ℝ := -r
      let y : ℝ := x + x ^ 2
      have hx0 : 0 ≤ x := by dsimp only [x]; linarith
      have h1x_pos : 0 < 1 - x := by dsimp only [x]; linarith
      have hy0 : 0 ≤ y := by dsimp only [y]; positivity
      have hpoly : 0 ≤ 1 - x - x ^ 2 - x ^ 3 := by dsimp only [x]; nlinarith [sq_nonneg x]
      have hprod : 1 ≤ (1 - x) * (1 + y + y ^ 2 / 2) := by
        have hid : (1 - x) * (1 + y + y ^ 2 / 2) =
            1 + (1 / 2) * x ^ 2 * (1 - x - x ^ 2 - x ^ 3) := by dsimp only [y]; ring
        rw [hid]; nlinarith [sq_nonneg x]
      have hexp_ge : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
        have hsum := Real.sum_le_exp_of_nonneg hy0 3
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
        simpa [Nat.factorial] using hsum
      have hexp_le : Real.exp (-y) ≤ 1 - x := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos y)]
        linarith [hprod.trans (mul_le_mul_of_nonneg_left hexp_ge h1x_pos.le)]
      have hlog := (Real.le_log_iff_exp_le h1x_pos).mpr hexp_le
      rwa [show 1 - x = 1 + r by dsimp only [x]; ring,
        show -y = r - r ^ 2 by dsimp only [y, x]; ring] at hlog
  rw [abs_of_nonpos hupper]; linarith

/-- Logarithmic linearization error bound in a unital $C^*$-algebra:
for self-adjoint `u` with `‖u‖ ≤ 1 / 2`, `‖CFC.log (1 + u) - u‖ ≤ ‖u‖ ^ 2`. -/
theorem norm_cfc_log_one_add_sub_le {u : A} (hu : IsSelfAdjoint u) (hnorm : ‖u‖ ≤ 1 / 2) :
    ‖CFC.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 := by
  obtain (_ | _) := subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (CFC.log (1 + u) - u) 0, norm_zero]; positivity
  have hs_spec : ∀ r ∈ spectrum ℝ u, |r| ≤ ‖u‖ := fun r hr ↦ by
    simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hr
  have h1u_eq : (1 : A) + u = cfc (fun r : ℝ ↦ 1 + r) u := by
    rw [cfc_const_add (1 : ℝ) (fun r : ℝ ↦ r) u continuousOn_id hu, cfc_id' ℝ u hu, map_one]
  have hcont_add : ContinuousOn (fun r : ℝ ↦ 1 + r) (spectrum ℝ u) :=
    continuousOn_const.add continuousOn_id
  have hcont_log : ContinuousOn Real.log ((fun r : ℝ ↦ 1 + r) '' spectrum ℝ u) :=
    Real.continuousOn_log.mono fun y hy ↦ by
      obtain ⟨r, hr, rfl⟩ := hy
      exact ne_of_gt (by linarith [(abs_le.mp ((hs_spec r hr).trans hnorm)).1])
  have hlog_eq : CFC.log (1 + u) = cfc (fun r : ℝ ↦ Real.log (1 + r)) u := by
    rw [CFC.log, h1u_eq, ← cfc_comp' Real.log (fun r : ℝ ↦ 1 + r) u hcont_log hcont_add hu]
  have hcont_sub : ContinuousOn (fun r : ℝ ↦ Real.log (1 + r)) (spectrum ℝ u) :=
    hcont_log.comp hcont_add (Set.mapsTo_image _ _)
  have hsub_eq : CFC.log (1 + u) - u = cfc (fun r : ℝ ↦ Real.log (1 + r) - r) u := by
    rw [hlog_eq]
    conv_lhs => rhs; rw [← cfc_id' ℝ u hu]
    exact (cfc_sub _ _ u hcont_sub continuousOn_id).symm
  rw [hsub_eq]
  refine norm_cfc_le (sq_nonneg ‖u‖) fun r hr ↦ ?_
  calc ‖Real.log (1 + r) - r‖
      = |Real.log (1 + r) - r| := Real.norm_eq_abs _
    _ ≤ r ^ 2 := abs_log_one_add_sub_le_sq ((hs_spec r hr).trans hnorm)
    _ ≤ ‖u‖ ^ 2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg u)] using hs_spec r hr)

/-- Exponential linearization remainder bound in a unital $C^*$-algebra:
`‖NormedSpace.exp (p • x) - 1 - p • x‖ ≤ p ^ 2 * ‖x‖ ^ 2 * Real.exp (|p| * ‖x‖)`. -/
theorem norm_exp_smul_sub_one_sub_le (p : ℝ) (x : A) :
    ‖NormedSpace.exp (p • x) - 1 - p • x‖ ≤ p ^ 2 * ‖x‖ ^ 2 * Real.exp (|p| * ‖x‖) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let y : A := p • x
  let f : ℕ → A := fun n ↦ ((Nat.factorial n : ℝ)⁻¹) • y ^ n
  have hsum : Summable f := NormedSpace.expSeries_summable' (𝕂 := ℝ) y
  have hexp_eq : NormedSpace.exp y = ∑' n : ℕ, f n := by rw [NormedSpace.exp_eq_tsum ℝ]
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hhead : ∑ i ∈ Finset.range 2, f i = 1 + y := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [f]
  have htail : NormedSpace.exp y - 1 - y = ∑' n : ℕ, f (n + 2) := by
    rw [← hexp_eq, hhead, add_assoc] at hsplit; rw [← hsplit]; abel
  have hterm_le (n : ℕ) : ‖f (n + 2)‖ ≤ ‖y‖ ^ 2 * (‖y‖ ^ n / (Nat.factorial n : ℝ)) := by
    have hfac_inv : (Nat.factorial (n + 2) : ℝ)⁻¹ ≤ (Nat.factorial n : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
        (by exact_mod_cast Nat.factorial_le (by omega))
    calc ‖f (n + 2)‖
        = (Nat.factorial (n + 2) : ℝ)⁻¹ * ‖y ^ (n + 2)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      _ ≤ (Nat.factorial (n + 2) : ℝ)⁻¹ * ‖y‖ ^ (n + 2) :=
            mul_le_mul_of_nonneg_left (norm_pow_le' y (by omega))
              (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (Nat.factorial n : ℝ)⁻¹ * ‖y‖ ^ (n + 2) :=
            mul_le_mul_of_nonneg_right hfac_inv (pow_nonneg (norm_nonneg y) _)
      _ = ‖y‖ ^ 2 * (‖y‖ ^ n / (Nat.factorial n : ℝ)) := by rw [pow_add]; ring
  have hreal_hasSum : HasSum (fun n : ℕ ↦ ‖y‖ ^ 2 * (‖y‖ ^ n / (Nat.factorial n : ℝ)))
      (‖y‖ ^ 2 * Real.exp ‖y‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖y‖).mul_left (‖y‖ ^ 2)).congr_fun
      fun n ↦ by simp [div_eq_inv_mul]
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖f (n + 2)‖) :=
    (summable_nat_add_iff 2).mpr (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) y)
  have hbound : ‖NormedSpace.exp y - 1 - y‖ ≤ ‖y‖ ^ 2 * Real.exp ‖y‖ := by
    rw [htail]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((Summable.tsum_le_tsum hterm_le hnorm_sum hreal_hasSum.summable).trans_eq
        hreal_hasSum.tsum_eq)
  have hy_norm : ‖y‖ = |p| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hy_sq : ‖y‖ ^ 2 = p ^ 2 * ‖x‖ ^ 2 := by rw [hy_norm, mul_pow, sq_abs]
  rw [hy_sq, hy_norm] at hbound; exact hbound

private lemma hasDerivAt_exp_smul_zero (x : A) :
    HasDerivAt (fun p : ℝ ↦ NormedSpace.exp (p • x)) x 0 := by
  rw [hasDerivAt_iff_tendsto]
  have hbound : Tendsto (fun p : ℝ ↦ |p| * ‖x‖ ^ 2 * Real.exp (|p| * ‖x‖)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ ↦ |p| * ‖x‖ ^ 2 * Real.exp (|p| * ‖x‖)) := by fun_prop
    simpa only [abs_zero, zero_mul, Real.exp_zero, mul_one] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto
  refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (fun p ↦ ?_) hbound
  simp only [sub_zero, zero_smul, NormedSpace.exp_zero, Real.norm_eq_abs]
  by_cases hp : p = 0
  · subst hp; simp
  · calc |p|⁻¹ * ‖NormedSpace.exp (p • x) - 1 - p • x‖
        ≤ |p|⁻¹ * (p ^ 2 * ‖x‖ ^ 2 * Real.exp (|p| * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (norm_exp_smul_sub_one_sub_le p x)
            (inv_nonneg.mpr (abs_nonneg p))
      _ = |p| * ‖x‖ ^ 2 * Real.exp (|p| * ‖x‖) := by
          rw [← sq_abs p]; field_simp [abs_ne_zero.mpr hp]

end CStarBounds

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Exponential-derivative criterion for `(α s) ^ (1 / s) → exp (α'(0))` as `s → 0`:
if `α : ℝ → A` is strictly positive near `0` (on `𝓝[≠] 0`) with `α 0 = 1` and
`HasDerivAt α v 0`, then `(α s) ^ (1 / s) → NormedSpace.exp v` along `𝓝[≠] 0`. -/
theorem tendsto_rpow_inv_of_hasDerivAt_one {α : ℝ → A} {v : A}
    (hpos : ∀ᶠ s in 𝓝[≠] (0 : ℝ), IsStrictlyPositive (α s))
    (h0 : α 0 = 1) (hderiv : HasDerivAt α v 0) :
    Tendsto (fun s ↦ (α s) ^ (1 / s)) (𝓝[≠] (0 : ℝ)) (𝓝 (NormedSpace.exp v)) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • (α s - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    have hlim := (hasDerivAt_iff_tendsto.mp hderiv).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (hlim.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    have heq : s⁻¹ • (α s - 1) - v = s⁻¹ • (α s - α 0 - (s - 0) • v) := by
      rw [h0, sub_zero, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hs, one_smul, smul_sub]
    rw [heq, norm_smul, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
  have hcont : Tendsto (fun s : ℝ ↦ α s - 1) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : A)) := by
    have ht := hderiv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa only [h0, sub_self] using ht.sub_const (1 : A)
  have hnorm_tend : Tendsto (fun s : ℝ ↦ ‖α s - 1‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [norm_zero] using hcont.norm
  have hhalf : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖α s - 1‖ ≤ 1 / 2 :=
    hnorm_tend.eventually (Iic_mem_nhds (by norm_num))
  have hlog_err : Tendsto (fun s : ℝ ↦ s⁻¹ • (CFC.log (α s) - (α s - 1)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : A)) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using (hslope.norm.mul hnorm_tend))
    filter_upwards [hpos, hhalf] with s hs_pos hs_half
    have hu_sa : IsSelfAdjoint (α s - 1) :=
      hs_pos.isSelfAdjoint.sub (isSelfAdjoint_iff.mpr (star_one A))
    have hcfc := norm_cfc_log_one_add_sub_le hu_sa hs_half
    rw [add_sub_cancel] at hcfc
    calc ‖s⁻¹ • (CFC.log (α s) - (α s - 1))‖
        = |s⁻¹| * ‖CFC.log (α s) - (α s - 1)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |s⁻¹| * ‖α s - 1‖ ^ 2 := mul_le_mul_of_nonneg_left hcfc (abs_nonneg _)
      _ = ‖s⁻¹ • (α s - 1)‖ * ‖α s - 1‖ := by
          rw [norm_smul, Real.norm_eq_abs]; ring
  have hlog_tend : Tendsto (fun s : ℝ ↦ (1 / s) • CFC.log (α s)) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    have hsum := hslope.add hlog_err; rw [add_zero] at hsum
    exact hsum.congr fun s ↦ by rw [one_div, ← smul_add, add_sub_cancel]
  refine hlog_tend.exp.congr' ?_
  filter_upwards [hpos] with s hs_pos
  rw [← rpow_exp IsSelfAdjoint.log (1 / s), CFC.exp_log (α s) hs_pos]

/-- Norm limit `\eqref{E:guasi=LE}`: `lim_{p → 0} Q_p(ω; A) = LE(ω; A)`. -/
theorem tendsto_quasiArithMean_zero {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    Tendsto (fun p : ℝ ↦ quasiArithMean p ω a) (𝓝[≠] (0 : ℝ)) (𝓝 (logEuclidMean ω a)) := by
  let α : ℝ → A := fun p ↦ ∑ j, ω j • (a j) ^ p
  have hpos : ∀ᶠ p in 𝓝[≠] (0 : ℝ), IsStrictlyPositive (α p) :=
    Eventually.of_forall fun p ↦
      isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).rpow (a j) p
  have h0 : α 0 = 1 := by
    simp only [α]
    have hj (j : Fin n) : (a j) ^ (0 : ℝ) = 1 := CFC.rpow_zero (a j) (ha j).nonneg
    simp_rw [hj, ← Finset.sum_smul, hω.sum_eq_one, one_smul]
  have hderiv : HasDerivAt α (∑ j, ω j • CFC.log (a j)) 0 := by
    have hf : HasFDerivAt α
        (∑ j : Fin n, ω j • ContinuousLinearMap.toSpanSingleton ℝ (CFC.log (a j))) 0 := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have h1 := ((hasDerivAt_exp_smul_zero (CFC.log (a j))).hasFDerivAt).const_smul (ω j)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
      change ω j • (a j) ^ p = ω j • NormedSpace.exp (p • CFC.log (a j))
      rw [← rpow_exp IsSelfAdjoint.log p, CFC.exp_log (a j) (ha j)]
    have hsum1 : (∑ j : Fin n, ω j • ContinuousLinearMap.toSpanSingleton ℝ
        (CFC.log (a j))) 1 = ∑ j : Fin n, ω j • CFC.log (a j) := by simp
    exact hsum1 ▸ (hasFDerivAt_iff_hasDerivAt.mp hf)
  simpa only [quasiArithMean_def, logEuclidMean_def] using
    tendsto_rpow_inv_of_hasDerivAt_one hpos h0 hderiv

end NormLimitToLogEuclidean

section MonotonicityAndParameters

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Variable monotonicity `\eqref{E:mono-variables}` for `0 < p ≤ 1`. -/
theorem quasiArithMean_nearOrder_mono_pos {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a b : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) (hb : ∀ j, IsStrictlyPositive (b j))
    (hab : ∀ j, a j ≤ b j) :
    nearOrder (quasiArithMean p ω a) (quasiArithMean p ω b) := by
  have hsum_le : ∑ j, ω j • (a j) ^ p ≤ ∑ j, ω j • (b j) ^ p :=
    Finset.sum_le_sum fun j _ ↦
      smul_le_smul_of_nonneg_left (CFC.rpow_le_rpow ⟨hp.1.le, hp.2⟩ (hab j)) (hω.nonneg j)
  have hSa := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).rpow (a j) p
  have hSb := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (hb j).rpow (b j) p
  have h1p : 1 ≤ 1 / p := (one_le_div hp.1).mpr hp.2
  simpa only [quasiArithMean_def] using
    nearOrder_rpow_of_one_le h1p hSa hSb (nearOrder_of_le hSa hsum_le)

/-- Variable monotonicity `\eqref{E:mono-variables}` for `-1 ≤ p < 0`. -/
theorem quasiArithMean_nearOrder_mono_neg {p : ℝ} (hp : p ∈ Ico (-1 : ℝ) 0)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a b : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) (hb : ∀ j, IsStrictlyPositive (b j))
    (hab : ∀ j, a j ≤ b j) :
    nearOrder (quasiArithMean p ω a) (quasiArithMean p ω b) := by
  have hsum_le : ∑ j, ω j • (b j) ^ p ≤ ∑ j, ω j • (a j) ^ p :=
    Finset.sum_le_sum fun j _ ↦ smul_le_smul_of_nonneg_left
      (rpow_le_rpow_of_mem_Icc_neg_one_zero ⟨hp.1, hp.2.le⟩ (ha j) (hab j)) (hω.nonneg j)
  have hSa := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).rpow (a j) p
  have hSb := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (hb j).rpow (b j) p
  have h1p : 1 / p ≤ -1 := by
    have h1 : 1 ≤ 1 / (-p) := (one_le_div (neg_pos.mpr hp.2)).mpr (by linarith [hp.1])
    rw [div_neg] at h1; linarith
  simpa only [quasiArithMean_def] using
    nearOrder_rpow_of_le_neg_one h1p hSb hSa (nearOrder_of_le hSb hsum_le)

/-- Variable monotonicity `\eqref{E:mono-variables}`: if `A_j ≤ B_j` for all `j`, then
`Q_p(ω; A) ⪯ Q_p(ω; B)` for `0 < p ≤ 1` or `-1 ≤ p < 0`. -/
theorem quasiArithMean_nearOrder_mono {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1 ∨ p ∈ Ico (-1 : ℝ) 0)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a b : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) (hb : ∀ j, IsStrictlyPositive (b j))
    (hab : ∀ j, a j ≤ b j) :
    nearOrder (quasiArithMean p ω a) (quasiArithMean p ω b) := by
  rcases hp with hp_pos | hp_neg
  · exact quasiArithMean_nearOrder_mono_pos hp_pos hω ha hb hab
  · exact quasiArithMean_nearOrder_mono_neg hp_neg hω ha hb hab

/-- `Q_q(ω; A) ⪯ \mathcal{A}(ω; A)` for `0 < q ≤ 1`. -/
theorem quasiArithMean_nearOrder_arithMean {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    nearOrder (quasiArithMean q ω a) (arithMean ω a) := by
  have hjensen := sum_rpow_le_rpow_arithMean ⟨hq.1.le, hq.2⟩ hω fun j ↦ (ha j).nonneg
  have hSq := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).rpow (a j) q
  have hA := isStrictlyPositive_arithMean hω ha
  have h1q : 1 ≤ 1 / q := (one_le_div hq.1).mpr hq.2
  have hstep := nearOrder_rpow_of_one_le h1q hSq (hA.rpow _ q) (nearOrder_of_le hSq hjensen)
  rwa [CFC.rpow_rpow _ q (1 / q) hA, mul_one_div_cancel hq.1.ne',
    CFC.rpow_one _ hA.nonneg] at hstep

/-- `\mathcal{H}(ω; A) ⪯ Q_{-q}(ω; A)` for `0 < q ≤ 1`. -/
theorem harmMean_nearOrder_quasiArithMean {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    nearOrder (harmMean ω a) (quasiArithMean (-q) ω a) := by
  have ha_inv : ∀ j, IsStrictlyPositive (a j)⁻¹ʳ := fun j ↦ (ha j).ringInverse
  have hstep := quasiArithMean_nearOrder_arithMean hq hω ha_inv
  have hS := isStrictlyPositive_sum hω.pos hω.sum_eq_one ha_inv
  have hinv := (nearOrder_ringInverse_iff
    (isStrictlyPositive_quasiArithMean q hω ha_inv) hS).mpr hstep
  have hq_eq : (quasiArithMean q ω fun j ↦ (a j)⁻¹ʳ)⁻¹ʳ = quasiArithMean (-q) ω a := by
    simpa only [neg_neg] using (quasiArithMean_neg (neg_ne_zero.mpr hq.1.ne') hω ha).symm
  rwa [← harmMean_def, hq_eq] at hinv

/-- Parameter monotonicity in the near-order for `0 < p ≤ q ≤ 1`:
`Q_p(ω; A) ⪯ Q_q(ω; A)`. -/
theorem quasiArithMean_nearOrder_mono_param {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    nearOrder (quasiArithMean p ω a) (quasiArithMean q ω a) := by
  have hq0 : 0 < q := lt_of_lt_of_le hp hpq
  have hpq_mem : p / q ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hp hq0, (div_le_one hq0).mpr hpq⟩
  have hstep := quasiArithMean_nearOrder_arithMean hpq_mem hω fun j ↦ (ha j).rpow (a j) q
  have hrpow_eq : ∑ j, ω j • ((a j) ^ q) ^ (p / q) = ∑ j, ω j • (a j) ^ p :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [CFC.rpow_rpow (a j) q (p / q) (ha j), mul_div_cancel₀ _ hq0.ne']
  rw [quasiArithMean_def, hrpow_eq, arithMean_def] at hstep
  have hSp := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).rpow (a j) p
  have hSq := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).rpow (a j) q
  have hlift := nearOrder_rpow_of_one_le ((one_le_div hq0).mpr hq)
    (hSp.rpow _ (1 / (p / q))) hSq hstep
  rwa [CFC.rpow_rpow _ (1 / (p / q)) (1 / q) hSp,
    show 1 / (p / q) * (1 / q) = 1 / p by field_simp [hp.ne', hq0.ne']] at hlift

/-- Parameter monotonicity in the near-order for `-1 ≤ -q ≤ -p < 0`:
`Q_{-q}(ω; A) ⪯ Q_{-p}(ω; A)`. -/
theorem quasiArithMean_nearOrder_mono_param_neg {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hq : q ≤ 1) {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    nearOrder (quasiArithMean (-q) ω a) (quasiArithMean (-p) ω a) := by
  have hq0 : 0 < q := lt_of_lt_of_le hp hpq
  have ha_inv : ∀ j, IsStrictlyPositive (a j)⁻¹ʳ := fun j ↦ (ha j).ringInverse
  have hstep := quasiArithMean_nearOrder_mono_param hp hpq hq hω ha_inv
  have hinv := (nearOrder_ringInverse_iff
    (isStrictlyPositive_quasiArithMean p hω ha_inv)
    (isStrictlyPositive_quasiArithMean q hω ha_inv)).mpr hstep
  have hq_eq : (quasiArithMean q ω fun j ↦ (a j)⁻¹ʳ)⁻¹ʳ = quasiArithMean (-q) ω a := by
    simpa only [neg_neg] using (quasiArithMean_neg (neg_ne_zero.mpr hq0.ne') hω ha).symm
  have hp_eq : (quasiArithMean p ω fun j ↦ (a j)⁻¹ʳ)⁻¹ʳ = quasiArithMean (-p) ω a := by
    simpa only [neg_neg] using (quasiArithMean_neg (neg_ne_zero.mpr hp.ne') hω ha).symm
  rwa [hq_eq, hp_eq] at hinv

/-- `LE(ω; A) ⪯ Q_p(ω; A)` for `0 < p ≤ 1`. -/
theorem logEuclidMean_nearOrder_quasiArithMean {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    nearOrder (logEuclidMean ω a) (quasiArithMean p ω a) := by
  have htend : Tendsto (fun r : ℝ ↦ quasiArithMean r ω a) (𝓝[>] (0 : ℝ))
      (𝓝 (logEuclidMean ω a)) :=
    (tendsto_quasiArithMean_zero hω ha).mono_left (nhdsWithin_mono 0 fun _ hr ↦ ne_of_gt hr)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsStrictlyPositive (quasiArithMean r ω a) ∧
      IsStrictlyPositive (quasiArithMean p ω a) ∧
      nearOrder (quasiArithMean r ω a) (quasiArithMean p ω a) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hp.1)] with r hr0 hrp
    exact ⟨isStrictlyPositive_quasiArithMean r hω ha,
      isStrictlyPositive_quasiArithMean p hω ha,
      quasiArithMean_nearOrder_mono_param hr0 hrp.le hp.2 hω ha⟩
  exact nearOrder_of_tendsto htend tendsto_const_nhds (isStrictlyPositive_logEuclidMean ω a)
    (isStrictlyPositive_quasiArithMean p hω ha) hev

/-- `Q_{-p}(ω; A) ⪯ LE(ω; A)` for `0 < p ≤ 1`. -/
theorem quasiArithMean_nearOrder_logEuclidMean {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    nearOrder (quasiArithMean (-p) ω a) (logEuclidMean ω a) := by
  have htend : Tendsto (fun r : ℝ ↦ quasiArithMean r ω a) (𝓝[<] (0 : ℝ))
      (𝓝 (logEuclidMean ω a)) :=
    (tendsto_quasiArithMean_zero hω ha).mono_left (nhdsWithin_mono 0 fun _ hr ↦ ne_of_lt hr)
  have hev : ∀ᶠ r in 𝓝[<] (0 : ℝ), IsStrictlyPositive (quasiArithMean (-p) ω a) ∧
      IsStrictlyPositive (quasiArithMean r ω a) ∧
      nearOrder (quasiArithMean (-p) ω a) (quasiArithMean r ω a) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hp.1))]
      with r (hr0 : r < 0) (hpr : -p < r)
    refine ⟨isStrictlyPositive_quasiArithMean (-p) hω ha,
      isStrictlyPositive_quasiArithMean r hω ha, ?_⟩
    simpa only [neg_neg] using
      quasiArithMean_nearOrder_mono_param_neg (neg_pos.mpr hr0) (by linarith) hp.2 hω ha
  exact nearOrder_of_tendsto tendsto_const_nhds htend
    (isStrictlyPositive_quasiArithMean (-p) hω ha) (isStrictlyPositive_logEuclidMean ω a) hev

/-- Theorem `\ref{T:mono-Quasi}` (`\eqref{E:mono-parameters}`) for `0 < p ≤ q ≤ 1`:
`\mathcal{H} ⪯ Q_{-q} ⪯ Q_{-p} ⪯ \mathrm{LE} ⪯ Q_p ⪯ Q_q ⪯ \mathcal{A}`. -/
theorem quasiArithMean_mono_nearOrder_chain {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    nearOrder (harmMean ω a) (quasiArithMean (-q) ω a) ∧
      nearOrder (quasiArithMean (-q) ω a) (quasiArithMean (-p) ω a) ∧
      nearOrder (quasiArithMean (-p) ω a) (logEuclidMean ω a) ∧
      nearOrder (logEuclidMean ω a) (quasiArithMean p ω a) ∧
      nearOrder (quasiArithMean p ω a) (quasiArithMean q ω a) ∧
      nearOrder (quasiArithMean q ω a) (arithMean ω a) := by
  have hq0 : 0 < q := lt_of_lt_of_le hp hpq
  exact ⟨harmMean_nearOrder_quasiArithMean ⟨hq0, hq⟩ hω ha,
    quasiArithMean_nearOrder_mono_param_neg hp hpq hq hω ha,
    quasiArithMean_nearOrder_logEuclidMean ⟨hp, hpq.trans hq⟩ hω ha,
    logEuclidMean_nearOrder_quasiArithMean ⟨hp, hpq.trans hq⟩ hω ha,
    quasiArithMean_nearOrder_mono_param hp hpq hq hω ha,
    quasiArithMean_nearOrder_arithMean ⟨hq0, hq⟩ hω ha⟩

/-- Extended quasi-arithmetic mean `Q₀_p` equal to `logEuclidMean` at `p = 0` and
`quasiArithMean p` for `p ≠ 0`. -/
@[expose] noncomputable def quasiArithMean₀ (p : ℝ) {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) : A :=
  if p = 0 then logEuclidMean ω a else quasiArithMean p ω a

/-- Definitional unfolding of `quasiArithMean₀`. -/
theorem quasiArithMean₀_def (p : ℝ) {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) :
    quasiArithMean₀ p ω a = if p = 0 then logEuclidMean ω a else quasiArithMean p ω a := rfl

/-- Value of `quasiArithMean₀` at `p = 0`. -/
@[simp]
theorem quasiArithMean₀_zero {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) :
    quasiArithMean₀ 0 ω a = logEuclidMean ω a := by simp [quasiArithMean₀_def]

/-- Value of `quasiArithMean₀` for `p ≠ 0`. -/
@[simp]
theorem quasiArithMean₀_of_ne_zero {p : ℝ} (hp : p ≠ 0) {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) :
    quasiArithMean₀ p ω a = quasiArithMean p ω a := by simp [quasiArithMean₀_def, hp]

/-- Strict positivity of `quasiArithMean₀`. -/
theorem quasiArithMean₀_isStrictlyPositive (p : ℝ) {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    IsStrictlyPositive (quasiArithMean₀ p ω a) := by
  by_cases hp : p = 0
  · rw [hp, quasiArithMean₀_zero]; exact isStrictlyPositive_logEuclidMean ω a
  · rw [quasiArithMean₀_of_ne_zero hp]; exact isStrictlyPositive_quasiArithMean p hω ha

/-- Theorem `\ref{T:mono-Quasi}` (`\eqref{E:mono-parameters}`) on the closed range `0 ≤ p ≤ q ≤ 1`
using `quasiArithMean₀`:
`\mathcal{H} ⪯ Q₀_{-q} ⪯ Q₀_{-p} ⪯ \mathrm{LE} ⪯ Q₀_p ⪯ Q₀_q ⪯ \mathcal{A}`. -/
theorem quasiArithMean₀_mono_nearOrder_chain {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    nearOrder (harmMean ω a) (quasiArithMean₀ (-q) ω a) ∧
      nearOrder (quasiArithMean₀ (-q) ω a) (quasiArithMean₀ (-p) ω a) ∧
      nearOrder (quasiArithMean₀ (-p) ω a) (logEuclidMean ω a) ∧
      nearOrder (logEuclidMean ω a) (quasiArithMean₀ p ω a) ∧
      nearOrder (quasiArithMean₀ p ω a) (quasiArithMean₀ q ω a) ∧
      nearOrder (quasiArithMean₀ q ω a) (arithMean ω a) := by
  have hLE := isStrictlyPositive_logEuclidMean ω a
  rcases eq_or_lt_of_le hp with rfl | hp0
  · rw [neg_zero, quasiArithMean₀_zero]
    rcases eq_or_lt_of_le hpq with rfl | hq0
    · rw [neg_zero, quasiArithMean₀_zero]
      have h1 := quasiArithMean_mono_nearOrder_chain zero_lt_one le_rfl le_rfl hω ha
      have hH_LE : nearOrder (harmMean ω a) (logEuclidMean ω a) := by
        rw [quasiArithMean_neg_one hω ha] at h1
        exact near_trans_left (isStrictlyPositive_harmMean hω ha)
          (isStrictlyPositive_harmMean hω ha) hLE le_rfl h1.2.2.1
      have hLE_A : nearOrder (logEuclidMean ω a) (arithMean ω a) := by
        rw [quasiArithMean_one hω ha] at h1
        exact near_trans_right h1.2.2.2.1 le_rfl
      exact ⟨hH_LE, nearOrder_refl hLE, nearOrder_refl hLE, nearOrder_refl hLE,
        nearOrder_refl hLE, hLE_A⟩
    · rw [quasiArithMean₀_of_ne_zero (by linarith), quasiArithMean₀_of_ne_zero hq0.ne']
      have hc := quasiArithMean_mono_nearOrder_chain hq0 le_rfl hq hω ha
      exact ⟨hc.1, hc.2.2.1, nearOrder_refl hLE, nearOrder_refl hLE, hc.2.2.2.1, hc.2.2.2.2.2⟩
  · have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
    rw [quasiArithMean₀_of_ne_zero (by linarith), quasiArithMean₀_of_ne_zero (by linarith),
      quasiArithMean₀_of_ne_zero hp0.ne', quasiArithMean₀_of_ne_zero hq0.ne']
    exact quasiArithMean_mono_nearOrder_chain hp0 hpq hq hω ha

end MonotonicityAndParameters

section CombinedChainAndCounterexample

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Corollary: as `p → 0⁺`, `Q_p(ω; A)` converges to `LE(ω; A)` in norm while remaining above
`LE(ω; A)` and monotone increasing on `(0, 1]` with respect to `nearOrder`. -/
theorem tendsto_quasiArithMean_logEuclidMean_right {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    Tendsto (fun p : ℝ ↦ quasiArithMean p ω a) (𝓝[>] (0 : ℝ)) (𝓝 (logEuclidMean ω a)) ∧
      (∀ {p : ℝ}, p ∈ Ioc (0 : ℝ) 1 → nearOrder (logEuclidMean ω a) (quasiArithMean p ω a)) ∧
      (∀ {p q : ℝ}, 0 < p → p ≤ q → q ≤ 1 →
        nearOrder (quasiArithMean p ω a) (quasiArithMean q ω a)) :=
  ⟨(tendsto_quasiArithMean_zero hω ha).mono_left (nhdsWithin_mono 0 fun _ hr ↦ ne_of_gt hr),
    fun hp ↦ logEuclidMean_nearOrder_quasiArithMean hp hω ha,
    fun hp hpq hq ↦ quasiArithMean_nearOrder_mono_param hp hpq hq hω ha⟩

/-- Corollary: as `p → 0⁻`, `Q_p(ω; A)` converges to `LE(ω; A)` in norm while remaining below
`LE(ω; A)` and monotone increasing on `[-1, 0)` with respect to `nearOrder`. -/
theorem tendsto_quasiArithMean_logEuclidMean_left {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    Tendsto (fun p : ℝ ↦ quasiArithMean p ω a) (𝓝[<] (0 : ℝ)) (𝓝 (logEuclidMean ω a)) ∧
      (∀ {p : ℝ}, p ∈ Ico (-1 : ℝ) 0 → nearOrder (quasiArithMean p ω a) (logEuclidMean ω a)) ∧
      (∀ {p q : ℝ}, -1 ≤ p → p ≤ q → q < 0 →
        nearOrder (quasiArithMean p ω a) (quasiArithMean q ω a)) := by
  refine ⟨(tendsto_quasiArithMean_zero hω ha).mono_left
      (nhdsWithin_mono 0 fun _ hr ↦ ne_of_lt hr), ?_, ?_⟩
  · intro p hp
    simpa only [neg_neg] using
      quasiArithMean_nearOrder_logEuclidMean ⟨neg_pos.mpr hp.2, by linarith [hp.1]⟩ hω ha
  · intro p q hp hpq hq
    simpa only [neg_neg] using quasiArithMean_nearOrder_mono_param_neg
      (p := -q) (q := -p) (neg_pos.mpr hq) (by linarith) (by linarith) hω ha

/-- Sharp Loewner-order bound `Q_{1/p}(ω; A) ≤ \mathcal{A}(ω; A)` for `1 ≤ p ≤ 2`. -/
theorem quasiArithMean_inv_le_arithMean_of_one_le_two {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    quasiArithMean (1 / p) ω a ≤ arithMean ω a := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hjensen := rpow_arithMean_le_sum hp hω fun j ↦ ((ha j).rpow (a j) (1 / p)).nonneg
  have hrhs : ∑ j, ω j • ((a j) ^ (1 / p)) ^ p = arithMean ω a := by
    rw [arithMean_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [CFC.rpow_rpow (a j) (1 / p) p (ha j), one_div_mul_cancel hp0.ne',
      CFC.rpow_one (a j) (ha j).nonneg]
  rw [quasiArithMean_def, one_div_one_div, arithMean_def]; exact hjensen.trans_eq hrhs

/-- Sharp Loewner-order bound `\mathcal{H}(ω; A) ≤ Q_{-1/p}(ω; A)` for `1 ≤ p ≤ 2`. -/
theorem harmMean_le_quasiArithMean_neg_inv_of_one_le_two {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    harmMean ω a ≤ quasiArithMean (-1 / p) ω a := by
  have hp0 : (1 / p : ℝ) ≠ 0 := div_ne_zero one_ne_zero (by linarith [hp.1])
  have ha_inv : ∀ j, IsStrictlyPositive (a j)⁻¹ʳ := fun j ↦ (ha j).ringInverse
  have hle := quasiArithMean_inv_le_arithMean_of_one_le_two hp hω ha_inv
  have hQ := isStrictlyPositive_quasiArithMean (1 / p) hω ha_inv
  have hA := isStrictlyPositive_arithMean hω ha_inv
  have hinv := (ringInverse_le_ringInverse_iff hA hQ).mpr hle
  have hq_eq : (quasiArithMean (1 / p) ω fun j ↦ (a j)⁻¹ʳ)⁻¹ʳ = quasiArithMean (-1 / p) ω a := by
    rw [neg_div]
    simpa only [neg_neg] using (quasiArithMean_neg (neg_ne_zero.mpr hp0) hω ha).symm
  rwa [arithMean_def, ← harmMean_def, hq_eq] at hinv

/-- Full combined chain (Remark in Section 4) for `1 ≤ p ≤ q`:
`Q_{-q} ≤ Q_{-p} ≤ \mathcal{H} ⪯ Q_{-1/p} ⪯ Q_{-1/q} ⪯ \mathrm{LE} ⪯ Q_{1/q} ⪯ Q_{1/p} ⪯
\mathcal{A} ≤ Q_p ≤ Q_q`.
Note that the literal `\leq` in `Q_{1/p} \leq \mathcal{A}` in the source Remark holds for
`1 ≤ p ≤ 2` (`quasiArithMean_inv_le_arithMean_of_one_le_two`) but fails in general for `p > 2`
(`not_quasiArithMean_inv_le_arithMean`), so the universally valid order at `Q_{1/p}` and
`\mathcal{A}` is `nearOrder` (`\preceq`). -/
theorem quasiArithMean_combined_chain {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) :
    quasiArithMean (-q) ω a ≤ quasiArithMean (-p) ω a ∧
      quasiArithMean (-p) ω a ≤ harmMean ω a ∧
      nearOrder (harmMean ω a) (quasiArithMean (-1 / p) ω a) ∧
      nearOrder (quasiArithMean (-1 / p) ω a) (quasiArithMean (-1 / q) ω a) ∧
      nearOrder (quasiArithMean (-1 / q) ω a) (logEuclidMean ω a) ∧
      nearOrder (logEuclidMean ω a) (quasiArithMean (1 / q) ω a) ∧
      nearOrder (quasiArithMean (1 / q) ω a) (quasiArithMean (1 / p) ω a) ∧
      nearOrder (quasiArithMean (1 / p) ω a) (arithMean ω a) ∧
      arithMean ω a ≤ quasiArithMean p ω a ∧
      quasiArithMean p ω a ≤ quasiArithMean q ω a := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hkim := quasiArithMean_chain_kim18 hp hpq hω ha
  have hmono := quasiArithMean_mono_nearOrder_chain (div_pos one_pos hq0)
    ((one_div_le_one_div hq0 hp0).mpr hpq) ((div_le_one hp0).mpr hp) hω ha
  simpa only [neg_div] using
    ⟨hkim.1, hkim.2.1, hmono.1, hmono.2.1, hmono.2.2.1, hmono.2.2.2.1, hmono.2.2.2.2.1,
      hmono.2.2.2.2.2, hkim.2.2.2.1, hkim.2.2.2.2⟩

/-- Counterexample showing that the literal Loewner inequality `Q_{1/p}(ω; A) ≤ \mathcal{A}(ω; A)`
from the Remark in Section 4 fails in general for `p = 3` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem not_quasiArithMean_inv_le_arithMean :
    ¬ ∀ (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      (p : ℝ), 1 ≤ p → ∀ (n : ℕ) (ω : Fin n → ℝ), IsPosProbVec ω →
      ∀ (a : Fin n → A), (∀ j, IsStrictlyPositive (a j)) →
        quasiArithMean (1 / p) ω a ≤ arithMean ω a := by
  intro hall
  let H := EuclideanSpace ℂ (Fin 2)
  let E := H →L[ℂ] H
  let e₀ : H := EuclideanSpace.single 0 1
  let e₁ : H := EuclideanSpace.single 1 1
  let u : H := e₀ - (2 : ℂ) • e₁
  let v : H := e₀ + (2 : ℂ) • e₁
  let X : E := (1 / 2 : ℝ) • (1 : E) + (1 / 2 : ℝ) • InnerProductSpace.rankOne ℂ u u +
    (55 / 2 : ℝ) • InnerProductSpace.rankOne ℂ e₁ e₁
  let Y : E := (1 / 2 : ℝ) • (1 : E) + (4 : ℝ) • InnerProductSpace.rankOne ℂ e₀ e₀ +
    (1 / 2 : ℝ) • InnerProductSpace.rankOne ℂ v v +
    (55 / 2 : ℝ) • InnerProductSpace.rankOne ℂ e₁ e₁
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 0]; norm_num
  have he11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 1]; norm_num
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have he10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have hr1 (z : H) : 0 ≤ InnerProductSpace.rankOne ℂ z z :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self z)
  have hX_sp : IsStrictlyPositive X :=
    ((isStrictlyPositive_one.smul (by norm_num)).add_nonneg
      (smul_nonneg (by norm_num) (hr1 u))).add_nonneg (smul_nonneg (by norm_num) (hr1 e₁))
  have hY_sp : IsStrictlyPositive Y :=
    (((isStrictlyPositive_one.smul (by norm_num)).add_nonneg
      (smul_nonneg (by norm_num) (hr1 e₀))).add_nonneg
        (smul_nonneg (by norm_num) (hr1 v))).add_nonneg (smul_nonneg (by norm_num) (hr1 e₁))
  have hue0 : ⟪u, e₀⟫_ℂ = 1 := by
    simp only [u, inner_sub_left, inner_smul_left, he00, he10, Complex.conj_ofNat]; norm_num
  have hue1 : ⟪u, e₁⟫_ℂ = -2 := by
    simp only [u, inner_sub_left, inner_smul_left, he01, he11, Complex.conj_ofNat]; norm_num
  have hve0 : ⟪v, e₀⟫_ℂ = 1 := by
    simp only [v, inner_add_left, inner_smul_left, he00, he10, Complex.conj_ofNat]; norm_num
  have hve1 : ⟪v, e₁⟫_ℂ = 2 := by
    simp only [v, inner_add_left, inner_smul_left, he01, he11, Complex.conj_ofNat]; norm_num
  have hXe0 : X e₀ = e₀ - e₁ := by
    dsimp only [X]
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, one_apply_eq_self,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, hue0, he10]
    simp only [u, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_sub, smul_smul, one_smul,
      zero_smul, smul_zero, add_zero]
    push_cast; norm_num; module
  have hXe1 : X e₁ = -e₀ + (30 : ℂ) • e₁ := by
    dsimp only [X]
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, one_apply_eq_self,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, hue1, he11]
    simp only [u, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_sub, smul_smul, one_smul]
    push_cast; norm_num; module
  have hYe0 : Y e₀ = (5 : ℂ) • e₀ + e₁ := by
    dsimp only [Y]
    rw [add_apply, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
      one_apply_eq_self, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, he00, hve0, he10]
    simp only [v, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_add, smul_smul, one_smul,
      zero_smul, smul_zero, add_zero]
    push_cast; norm_num; module
  have hYe1 : Y e₁ = e₀ + (30 : ℂ) • e₁ := by
    dsimp only [Y]
    rw [add_apply, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
      one_apply_eq_self, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, he01, hve1, he11]
    simp only [v, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_add, smul_smul, one_smul,
      zero_smul, smul_zero, add_zero]
    push_cast; norm_num; module
  let ω : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hω : IsPosProbVec ω := by
    rw [isPosProbVec_iff]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [ω], by norm_num [ω, Fin.sum_univ_two]⟩
  let a : Fin 2 → E := ![X ^ (3 : ℝ), Y ^ (3 : ℝ)]
  have ha : ∀ j, IsStrictlyPositive (a j) := fun j ↦ by
    fin_cases j; exacts [hX_sp.rpow X 3, hY_sp.rpow Y 3]
  have hle := hall E 3 (by norm_num) 2 ω hω a ha
  have hr3 : ∀ {m : E}, IsStrictlyPositive m → m ^ (3 : ℝ) = m ^ (3 : ℕ) := fun {m} hm ↦ by
    simpa only [Nat.cast_ofNat] using CFC.rpow_natCast m 3 hm.nonneg
  have hr31 : ∀ {m : E}, IsStrictlyPositive m → (m ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = m := fun {m} hm ↦ by
    rw [CFC.rpow_rpow m 3 (1 / 3) hm, show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      CFC.rpow_one m hm.nonneg]
  let M : E := (1 / 2 : ℝ) • (X + Y)
  have hQ_eq : quasiArithMean (1 / 3) ω a = M ^ (3 : ℕ) := by
    rw [quasiArithMean_def, one_div_one_div, Fin.sum_univ_two]
    simp only [ω, a, Matrix.cons_val_zero, Matrix.cons_val_one, hr31 hX_sp, hr31 hY_sp, ← smul_add]
    exact hr3 ((hX_sp.add_nonneg hY_sp.nonneg).smul (by norm_num))
  have hA_eq : arithMean ω a = (1 / 2 : ℝ) • (X ^ (3 : ℕ) + Y ^ (3 : ℕ)) := by
    rw [arithMean_def, Fin.sum_univ_two]
    simp only [ω, a, Matrix.cons_val_zero, Matrix.cons_val_one, hr3 hX_sp, hr3 hY_sp, ← smul_add]
  rw [hQ_eq, hA_eq] at hle
  let w : H := e₀ - e₁
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sub_nonneg.mpr hle)).re_inner_nonneg_right w
  have hMe0 : M e₀ = (3 : ℂ) • e₀ := by
    simp only [M, smul_apply, add_apply, hXe0, hYe0, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast; norm_num; module
  have hMe1 : M e₁ = (30 : ℂ) • e₁ := by
    simp only [M, smul_apply, add_apply, hXe1, hYe1, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast; norm_num; module
  have hM3w : (M ^ (3 : ℕ)) w = (27 : ℂ) • e₀ - (27000 : ℂ) • e₁ := by
    simp only [pow_three, mul_apply_eq_comp, w, map_sub, map_smul, hMe0, hMe1]; module
  have hX3w : (X ^ (3 : ℕ)) w = (965 : ℂ) • e₀ - (27993 : ℂ) • e₁ := by
    simp only [pow_three, mul_apply_eq_comp, w, map_add, map_sub, map_neg, map_smul, hXe0, hXe1]
    module
  have hY3w : (Y ^ (3 : ℕ)) w = (-911 : ℂ) • e₀ - (25989 : ℂ) • e₁ := by
    simp only [pow_three, mul_apply_eq_comp, w, map_add, map_sub, map_smul, hYe0, hYe1]
    module
  have hDw : ((1 / 2 : ℝ) • (X ^ (3 : ℕ) + Y ^ (3 : ℕ)) - M ^ (3 : ℕ)) w = (9 : ℂ) • e₁ := by
    simp only [sub_apply, smul_apply, add_apply, hX3w, hY3w, hM3w,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast; norm_num; module
  have hval : RCLike.re ⟪w, ((1 / 2 : ℝ) • (X ^ (3 : ℕ) + Y ^ (3 : ℕ)) - M ^ (3 : ℕ)) w⟫_ℂ =
      -9 := by
    rw [hDw]; simp only [w, inner_sub_left, inner_smul_right, he01, he11, zero_sub,
      RCLike.re_to_complex]; norm_num
  linarith

end CombinedChainAndCounterexample

end Papers.arxiv_2407_07438
