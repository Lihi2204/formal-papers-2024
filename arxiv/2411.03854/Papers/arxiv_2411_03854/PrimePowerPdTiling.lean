module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté
   Matolcsi, Gábor Somlai, "Functional tilings and the Coven-Meyerowitz tiling conditions",
   arXiv:2411.03854, https://arxiv.org/abs/2411.03854. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03854.AutoCorrAveraging
public import Papers.arxiv_2411_03854.Defs
public import Papers.arxiv_2411_03854.DelsarteLP

import PaperLib.Combinatorics.IntegerTiling.StandardSet
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Linarith

/-!
# Section 4.1: Prime-Power pd-Tilings Tile Properly

This module formalizes Section 4.1 (`L777–807`, Proposition `\label{primep}`) of Kiss, Londner,
Matolcsi, and Somlai (*Functional Tilings and the Coven-Meyerowitz Tiling Conditions*,
`arXiv:2411.03854`, *Discrete Analysis* 2025:18, DOI: `10.19086/da.144131`):
if $M = p^\alpha$ is a prime power and $A \subseteq \mathbb{Z}/M\mathbb{Z}$ pd-tiles
$\mathbb{Z}/M\mathbb{Z}$, then $A$ satisfies `(T1)` and `(T2)` and hence properly tiles
$\mathbb{Z}/M\mathbb{Z}$ with complement `ZMod.complementStandardSet A`.

## Main declarations

* `Papers.arxiv_2411_03854.satisfiesT2_of_primePow`: condition `(T2)` holds unconditionally when
  the period $M = p^\alpha$ is a prime power.
* `Papers.arxiv_2411_03854.satisfiesT1_of_pdTiles_primePow`: any pd-tile $A$ in a cyclic
  prime-power group $\mathbb{Z}/p^\alpha\mathbb{Z}$ satisfies `(T1)`, proved via Delsarte LP
  duality (`delsartePlus_mul_delsarteMinus_eq`) and comparison with the standard tiling set
  `ZMod.standardSet A` (`delsarte_eq_of_isTiling_dft_support`).
* `Papers.arxiv_2411_03854.isTiling_complementStandardSet_of_pdTiles_primePow`: explicit tiling
  $A \oplus (\mathcal{P}_M \setminus S_A)^\flat = \mathbb{Z}/M\mathbb{Z}$.
* `Papers.arxiv_2411_03854.isTiling_of_pdTiles_primePow`: Proposition `\label{primep}`, every
  pd-tile in $\mathbb{Z}/p^\alpha\mathbb{Z}$ properly tiles $\mathbb{Z}/p^\alpha\mathbb{Z}$.
* `Papers.arxiv_2411_03854.pdTiles_and_isTiling_zmod_one` and
  `Papers.arxiv_2411_03854.nontrivial_primePow_pdTiling_witness`: boundary ($\alpha = 0$) and
  nontrivial ($M = 4$) prime-power witnesses.

## Source correspondence

* `Final_version.tex` (`arXiv:2411.03854`, Section 4.1,
  L777–807, Proposition `\label{primep}`): `satisfiesT2_of_primePow`,
  `satisfiesT1_of_pdTiles_primePow`, `isTiling_complementStandardSet_of_pdTiles_primePow`, and
  `isTiling_of_pdTiles_primePow`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2411_03854

section PrivateHelpers

private lemma dftReal_zero_eq_sum {M : ℕ} [NeZero M] (f : ZMod M → ℝ) :
    ZMod.dftReal M f 0 = ∑ z : ZMod M, f z := by
  simp [ZMod.dftReal_apply, ZMod.dft_apply_zero, Complex.re_sum]

private lemma dftReal_eq_sum_re {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (ξ : ZMod M) :
    ZMod.dftReal M f ξ = ∑ z : ZMod M, (ZMod.stdAddChar (-(z * ξ)) : ℂ).re * f z := by
  simp [ZMod.dftReal_apply, ZMod.dft_apply, Complex.re_sum, smul_eq_mul, Complex.mul_re]

private lemma dftReal_smul {M : ℕ} [NeZero M] (c : ℝ) (f : ZMod M → ℝ) (ξ : ZMod M) :
    ZMod.dftReal M (c • f) ξ = c * ZMod.dftReal M f ξ := by
  simp only [dftReal_eq_sum_re, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private lemma sum_dftReal_eq_mul_zero {M : ℕ} [NeZero M] {f : ZMod M → ℝ}
    (hf : ZMod.IsStepFun M f) : ∑ ξ : ZMod M, ZMod.dftReal M f ξ = (M : ℝ) * f 0 := by
  rw [← dftReal_zero_eq_sum, ZMod.dftReal_dftReal_of_isStepFun f hf, Pi.smul_apply, smul_eq_mul]

private lemma dftReal_unitAverage {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (ξ : ZMod M) :
    ZMod.dftReal M (ZMod.unitAverage M f) ξ =
      (M.totient : ℝ)⁻¹ *
        ∑ u : (ZMod M)ˣ, (ZMod.dft (Complex.ofReal ∘ f) ((u : ZMod M) * ξ)).re := by
  rw [ZMod.dftReal_apply, ZMod.dft_unitAverage, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

private lemma setAutoCorrAvg_dftReal_nonneg {M : ℕ} [NeZero M] (A : Finset (ZMod M))
    (ξ : ZMod M) : 0 ≤ ZMod.dftReal M (setAutoCorrAvg M A) ξ :=
  ZMod.dftReal_apply M _ ξ ▸ (isNonnegReal_iff.mp (dft_setAutoCorrAvg_isNonnegReal A ξ)).1

private lemma unit_of_mem_gcdStratum_one {M : ℕ} [NeZero M] {r : ZMod M}
    (hr : r ∈ ZMod.gcdStratum M 1) : ∃ u : (ZMod M)ˣ, (u : ZMod M) = r := by
  rw [ZMod.mem_gcdStratum_iff] at hr
  have hu : IsUnit r := by rw [← ZMod.natCast_zmod_val r, ZMod.isUnit_iff_coprime]; exact hr
  obtain ⟨u, rfl⟩ := hu
  exact ⟨u, rfl⟩

private lemma unitMul_mem_iff {M : ℕ} [NeZero M] {S : Set (ZMod M)}
    (hS : ZMod.IsStepClosed M S) (u : (ZMod M)ˣ) (z : ZMod M) :
    (u : ZMod M) * z ∈ S ↔ z ∈ S :=
  ⟨fun h ↦ by simpa [← mul_assoc] using (ZMod.isStepClosed_iff_forall_unitMul M S).mp hS u⁻¹ _ h,
    (ZMod.isStepClosed_iff_forall_unitMul M S).mp hS u z⟩

private lemma le_delsartePlus {M : ℕ} [NeZero M] {H : Finset (ZMod M)} {h : ZMod M → ℝ}
    (hh : IsDPlusAdmissible M H h) : ∑ z : ZMod M, h z ≤ delsartePlus M H :=
  (delsartePlus_def M H).symm ▸ le_csSup (bddAbove_delsartePlus M H) ⟨h, hh, rfl⟩

private lemma le_delsarteMinus {M : ℕ} [NeZero M] {H : Finset (ZMod M)} {h : ZMod M → ℝ}
    (hh : IsDMinusAdmissible M H h) : ∑ z : ZMod M, h z ≤ delsarteMinus M H :=
  (delsarteMinus_def M H).symm ▸ le_csSup (bddAbove_delsarteMinus M H) ⟨h, hh, rfl⟩

private lemma dftReal_setAutoCorrAvg_eq_zero_of_dft_eq_zero {M : ℕ} [NeZero M]
    (C : Finset (ZMod M)) {z : ZMod M}
    (hz : ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight C) z = 0) :
    ZMod.dftReal M (setAutoCorrAvg M C) z = 0 := by
  rw [ZMod.dftReal_apply, dft_setAutoCorrAvg, Complex.ofReal_re, mul_eq_zero]
  refine Or.inr (Finset.sum_eq_zero fun r hr ↦ ?_)
  obtain ⟨u, rfl⟩ := unit_of_mem_gcdStratum_one hr
  rw [(unitMul_mem_iff (ZMod.isStepClosed_zeroSet_dft_setRealWeight C) u z).mpr hz, norm_zero,
    sq, mul_zero]

private lemma dft_setRealWeight_zero_ne_zero {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hA : A.Nonempty) : ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) 0 ≠ 0 := by
  rw [ZMod.dft_apply_zero]
  change (∑ z : ZMod M, (ZMod.setRealWeight A z : ℂ)) ≠ 0
  rw [← Complex.ofReal_sum, ZMod.sum_setRealWeight, Complex.ofReal_natCast, Nat.cast_ne_zero]
  exact hA.card_pos.ne'

end PrivateHelpers

/-! ### Prime-Power `(T2)` and `(T1)` from Delsarte LP Duality -/

section PrimePowerTiling

/-- Condition `(T2)` holds unconditionally when the cyclic period $M = p^\alpha$ is a prime
power: every pairwise coprime nonempty subset $S \subseteq S_A$ is a singleton. -/
theorem satisfiesT2_of_primePow {p α M : ℕ} [NeZero M] (hp : p.Prime) (hM : M = p ^ α)
    (A : Finset (ZMod M)) : ZMod.SatisfiesT2 A := by
  rw [ZMod.satisfiesT2_iff]
  intro S hS hcop ⟨s₀, hs₀⟩
  have hS_eq : S = {s₀} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hs₀, fun s hs ↦ by_contra fun hne ↦ ?_⟩
    obtain ⟨k, _, rfl⟩ :=
      (Nat.dvd_prime_pow hp).mp (hM ▸ (ZMod.mem_primePowCyclotomicDivisors_iff.mp (hS hs)).1)
    obtain ⟨k₀, _, rfl⟩ :=
      (Nat.dvd_prime_pow hp).mp (hM ▸ (ZMod.mem_primePowCyclotomicDivisors_iff.mp (hS hs₀)).1)
    have hk : k ≠ 0 := fun hk0 ↦
      (ZMod.mem_primePowCyclotomicDivisors_iff.mp (hS hs)).2.1.ne_one (by simp [hk0])
    have hk₀ : k₀ ≠ 0 := fun hk0 ↦
      (ZMod.mem_primePowCyclotomicDivisors_iff.mp (hS hs₀)).2.1.ne_one (by simp [hk0])
    have hgcd_dvd : p ∣ Nat.gcd (p ^ k) (p ^ k₀) :=
      Nat.dvd_gcd (dvd_pow_self p hk) (dvd_pow_self p hk₀)
    rw [(hcop hs hs₀ hne).gcd_eq_one] at hgcd_dvd
    exact hp.not_dvd_one hgcd_dvd
  rw [hS_eq, Finset.prod_singleton]
  exact (ZMod.mem_primePowCyclotomicDivisors_iff.mp (hS hs₀)).2.2

private lemma isDMinusAdmissible_scaled_dftReal_setAutoCorrAvg {M : ℕ} [NeZero M]
    {A : Finset (ZMod M)} (hA : A.Nonempty) {H : Finset (ZMod M)}
    (hH : ∀ z : ZMod M, z ∈ H ↔ ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) z ≠ 0) :
    let u := (A.card : ℝ)⁻¹ • ZMod.dftReal M (setAutoCorrAvg M A)
    IsDMinusAdmissible M H u ∧ ∑ z : ZMod M, u z = (M : ℝ) / A.card := by
  intro u
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  refine ⟨isDMinusAdmissible_iff.mpr
    ⟨(ZMod.isStepFun_dftReal _ (isStepFun_setAutoCorrAvg A)).comp _, by
    dsimp only [u]
    rw [Pi.smul_apply, smul_eq_mul, dftReal_zero_eq_sum, sum_setAutoCorrAvg hA,
      inv_mul_cancel₀ hApos.ne'], fun ξ ↦ by
    rw [dftReal_smul,
      congrFun (ZMod.dftReal_dftReal_of_isStepFun _ (isStepFun_setAutoCorrAvg A)) ξ,
      Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hApos.le)
      (mul_nonneg (Nat.cast_nonneg _) (setAutoCorrAvg_nonneg A ξ)), fun z hz ↦ by
    have hz0 : ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) z = 0 :=
      by_contra fun hne ↦ hz ((hH z).mpr hne)
    dsimp only [u]
    rw [Pi.smul_apply, smul_eq_mul, dftReal_setAutoCorrAvg_eq_zero_of_dft_eq_zero A hz0,
      mul_zero]⟩, ?_⟩
  simp only [u, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_dftReal_eq_mul_zero (isStepFun_setAutoCorrAvg A), setAutoCorrAvg_zero hA, mul_one,
    div_eq_inv_mul]

private lemma isDPlusAdmissible_scaled_dftReal_unitAverage {M : ℕ} [NeZero M]
    {A : Finset (ZMod M)} {f : ZMod M → ℝ} (hf : IsPdTilingComplement M A f)
    {H : Finset (ZMod M)} (hH_step : ZMod.IsStepClosed M (H : Set (ZMod M)))
    (hH : ∀ z : ZMod M, z ∈ H ↔ ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) z ≠ 0) :
    let v := (totalWeight M f)⁻¹ • ZMod.dftReal M (ZMod.unitAverage M f)
    IsDPlusAdmissible M (standardComplement M H) v ∧ ∑ z : ZMod M, v z = (A.card : ℝ) := by
  intro v
  have hfd := (isPdTilingComplement_iff_dft A f).mp hf
  have hW_ge : 1 ≤ totalWeight M f := by
    rw [totalWeight_eq_sum, ← hfd.1]
    exact Finset.single_le_sum (fun z _ ↦ hfd.2.1 z) (Finset.mem_univ (0 : ZMod M))
  have hW_pos : 0 < totalWeight M f := zero_lt_one.trans_le hW_ge
  have htot_pos : (0 : ℝ) < M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  refine ⟨isDPlusAdmissible_iff.mpr
    ⟨(ZMod.isStepFun_dftReal _ (ZMod.isStepFun_unitAverage M f)).comp _, by
    dsimp only [v]
    rw [Pi.smul_apply, smul_eq_mul, dftReal_zero_eq_sum, ZMod.sum_unitAverage,
      ← totalWeight_eq_sum, inv_mul_cancel₀ hW_pos.ne'], fun ξ ↦ by
    rw [dftReal_smul,
      congrFun (ZMod.dftReal_dftReal_of_isStepFun _ (ZMod.isStepFun_unitAverage M f)) ξ,
      Pi.smul_apply, smul_eq_mul, ZMod.unitAverage_apply]
    exact mul_nonneg (inv_nonneg.mpr hW_pos.le) (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (inv_nonneg.mpr htot_pos.le) (Finset.sum_nonneg fun _ _ ↦ hfd.2.1 _))),
    fun z _ ↦ by
      dsimp only [v]
      rw [Pi.smul_apply, smul_eq_mul, dftReal_unitAverage]
      exact mul_nonneg (inv_nonneg.mpr hW_pos.le) (mul_nonneg (inv_nonneg.mpr htot_pos.le)
        (Finset.sum_nonneg fun u _ ↦ (isNonnegReal_iff.mp (hfd.2.2.1 _)).1)),
    fun z hz ↦ by
      rw [mem_standardComplement_iff, not_or, not_not] at hz
      dsimp only [v]
      rw [Pi.smul_apply, smul_eq_mul, dftReal_unitAverage, Finset.sum_eq_zero fun u _ ↦ ?_,
        mul_zero, mul_zero]
      have huz_ne : (u : ZMod M) * z ≠ 0 := fun h0 ↦ hz.1 (by
        have h1 := congrArg (fun x : ZMod M ↦ ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * x) h0
        simpa [← mul_assoc] using h1)
      have huz_mem : (u : ZMod M) * z ∈ H :=
        Finset.mem_coe.mp ((unitMul_mem_iff hH_step u z).mpr (Finset.mem_coe.mpr hz.2))
      have hdft_f : ZMod.dft (Complex.ofReal ∘ f) ((u : ZMod M) * z) = 0 :=
        (hfd.2.2.2.2 _ huz_ne).resolve_left ((hH _).mp huz_mem)
      rw [hdft_f, Complex.zero_re]⟩, ?_⟩
  have havg0 : ZMod.unitAverage M f 0 = 1 := by
    simp [ZMod.unitAverage_apply, hfd.1, ZMod.card_units_eq_totient, inv_mul_cancel₀ htot_pos.ne']
  simp only [v, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_dftReal_eq_mul_zero (ZMod.isStepFun_unitAverage M f), havg0, mul_one]
  exact (inv_mul_eq_iff_eq_mul₀ hW_pos.ne').mpr (by linarith [hfd.2.2.2.1])

private lemma dft_setRealWeight_standardSet_eq_zero_iff_of_primePow {p α M : ℕ} [NeZero M]
    (hp : p.Prime) (hM : M = p ^ α) {A : Finset (ZMod M)} (hA : A.Nonempty) (ξ : ZMod M) :
    ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ξ = 0 ↔
      ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight (ZMod.standardSet A)) ξ = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    exact iff_of_false (dft_setRealWeight_zero_ne_zero hA)
      (dft_setRealWeight_zero_ne_zero (ZMod.standardSet_nonempty A))
  · set g := Nat.gcd ξ.val M
    set s := M / g
    have hg_dvd : g ∣ M := Nat.gcd_dvd_right ξ.val M
    have hg_ne : g ≠ M := fun heq ↦ hξ <| ZMod.val_injective M <| by
      simpa using Nat.eq_zero_of_dvd_of_lt (heq.symm.dvd.trans (Nat.gcd_dvd_left ξ.val M))
        (ZMod.val_lt ξ)
    have hg_lt : g < M := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos M) hg_dvd) hg_ne
    have hs_dvd : s ∣ M := Nat.div_dvd_of_dvd hg_dvd
    have hs_one_lt : 1 < s := by
      have hmul : g * s = M := Nat.mul_div_cancel' hg_dvd
      by_contra hle
      have hs_le : s ≤ 1 := not_lt.mp hle
      nlinarith
    have hs_pp : IsPrimePow s := by
      obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp (hM ▸ hs_dvd)
      have hk : k ≠ 0 := fun hk0 ↦ by
        rw [hk0, pow_zero] at hk_eq
        exact hs_one_lt.ne' hk_eq
      rw [hk_eq]
      exact hp.isPrimePow.pow hk
    have hMs : M / s = g := Nat.div_div_self hg_dvd (NeZero.ne M)
    have hξ_mem : ξ ∈ ZMod.gcdStratum M (M / s) := ZMod.mem_gcdStratum_iff.mpr hMs.symm
    rw [ZMod.dft_setRealWeight_eq_zero_iff_cyclotomic_dvd hs_dvd hs_pp.ne_zero A hξ_mem,
      ZMod.dft_setRealWeight_eq_zero_iff_cyclotomic_dvd hs_dvd hs_pp.ne_zero
        (ZMod.standardSet A) hξ_mem]
    have heq := ZMod.primePowCyclotomicDivisors_standardSet A
    have hiff : s ∈ ZMod.primePowCyclotomicDivisors (ZMod.standardSet A) ↔
        s ∈ ZMod.primePowCyclotomicDivisors A := by rw [heq]
    simp only [ZMod.mem_primePowCyclotomicDivisors_iff, hs_dvd, hs_pp, true_and] at hiff
    exact hiff.symm

private lemma card_standardSet_eq_of_isPdTilingComplement_primePow {p α M : ℕ} [NeZero M]
    (hp : p.Prime) (hM : M = p ^ α) {A : Finset (ZMod M)} {f : ZMod M → ℝ}
    (hf : IsPdTilingComplement M A f) : (ZMod.standardSet A).card = A.card := by
  classical
  have hfd := (isPdTilingComplement_iff_dft A f).mp hf
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hA_card_pos : 0 < A.card := Nat.pos_of_ne_zero fun hc ↦ by
    have hm := hfd.2.2.2.1
    rw [hc, Nat.cast_zero, zero_mul] at hm
    exact hM_pos.ne' hm.symm
  have hA : A.Nonempty := Finset.card_pos.mp hA_card_pos
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA_card_pos
  let H : Finset (ZMod M) :=
    Finset.univ.filter fun ξ : ZMod M ↦ ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ξ ≠ 0
  have hH_mem : ∀ z : ZMod M, z ∈ H ↔ ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) z ≠ 0 :=
    fun z ↦ by simp [H]
  have h0H : (0 : ZMod M) ∈ H := (hH_mem 0).mpr (dft_setRealWeight_zero_ne_zero hA)
  have hH_supp : (H : Set (ZMod M)) =
      Function.support (ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A)) := by
    ext ξ; simp [H, Function.mem_support]
  have hH_step : ZMod.IsStepClosed M (H : Set (ZMod M)) :=
    hH_supp ▸ ZMod.isStepClosed_support_dft_setRealWeight A
  have hH_suppD : (H : Set (ZMod M)) =
      Function.support (ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight (ZMod.standardSet A))) := by
    ext ξ
    simp only [Finset.mem_coe, Function.mem_support, ne_eq, hH_mem ξ,
      dft_setRealWeight_standardSet_eq_zero_iff_of_primePow hp hM hA ξ]
  have hC_eq :
      ZMod.complementStandardSet (ZMod.standardSet A) = ZMod.complementStandardSet A := by
    rw [ZMod.complementStandardSet_def, ZMod.complementStandardSet_def,
      ZMod.primePowCyclotomicDivisors_standardSet]
  have hDC : ZMod.IsTiling (ZMod.standardSet A) (ZMod.complementStandardSet A) := by
    rw [← hC_eq]
    exact ZMod.isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2
      (ZMod.satisfiesT1_standardSet A) (ZMod.satisfiesT2_standardSet A)
  have hhat := delsarte_eq_of_isTiling_dft_support h0H hH_step hDC hH_suppD
  have hDp_eq : delsartePlus M (standardComplement M H) = ((ZMod.standardSet A).card : ℝ) :=
    hhat.2.1.trans (hhat.2.2.1.trans hhat.2.2.2)
  have hdual : delsartePlus M (standardComplement M H) * delsarteMinus M H = (M : ℝ) := by
    simpa [standardComplement_standardComplement h0H] using
      delsartePlus_mul_delsarteMinus_eq (zero_mem_standardComplement M H)
        (isStepClosed_standardComplement hH_step)
  obtain ⟨hu_adm, hu_sum⟩ := isDMinusAdmissible_scaled_dftReal_setAutoCorrAvg hA hH_mem
  obtain ⟨hv_adm, hv_sum⟩ := isDPlusAdmissible_scaled_dftReal_unitAverage hf hH_step hH_mem
  have hle_minus : (M : ℝ) / A.card ≤ delsarteMinus M H := hu_sum ▸ le_delsarteMinus hu_adm
  have hle_plus : (A.card : ℝ) ≤ delsartePlus M (standardComplement M H) :=
    hv_sum ▸ le_delsartePlus hv_adm
  have hDp_nn : 0 ≤ delsartePlus M (standardComplement M H) := by linarith
  have hmul_le : delsartePlus M (standardComplement M H) * ((M : ℝ) / A.card) ≤
      (A.card : ℝ) * ((M : ℝ) / A.card) := by
    have h1 := mul_le_mul_of_nonneg_left hle_minus hDp_nn
    rw [hdual] at h1
    have h2 : (A.card : ℝ) * ((M : ℝ) / A.card) = (M : ℝ) := mul_div_cancel₀ _ hApos.ne'
    linarith
  have hdiv_pos : 0 < (M : ℝ) / A.card := div_pos hM_pos hApos
  have hge_plus : delsartePlus M (standardComplement M H) ≤ (A.card : ℝ) :=
    le_of_mul_le_mul_right hmul_le hdiv_pos
  have hcardR : ((ZMod.standardSet A).card : ℝ) = (A.card : ℝ) := by linarith
  exact Nat.cast_inj.mp hcardR

/-- Any subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ that pd-tiles a cyclic prime-power group
$M = p^\alpha$ satisfies the Coven–Meyerowitz counting condition `(T1)`. -/
theorem satisfiesT1_of_pdTiles_primePow {p α M : ℕ} [NeZero M] (hp : p.Prime) (hM : M = p ^ α)
    {A : Finset (ZMod M)} (hpd : PdTiles M A) : ZMod.SatisfiesT1 A := by
  obtain ⟨f, hf⟩ := pdTiles_iff.mp hpd
  exact ZMod.satisfiesT1_iff_card_standardSet_eq.mpr
    (card_standardSet_eq_of_isPdTilingComplement_primePow hp hM hf)

/-- Any subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ that pd-tiles a cyclic prime-power group
$M = p^\alpha$ properly tiles $\mathbb{Z}/M\mathbb{Z}$ with the explicit standard complement
`ZMod.complementStandardSet A`. -/
theorem isTiling_complementStandardSet_of_pdTiles_primePow {p α M : ℕ} [NeZero M]
    (hp : p.Prime) (hM : M = p ^ α) {A : Finset (ZMod M)} (hpd : PdTiles M A) :
    ZMod.IsTiling A (ZMod.complementStandardSet A) :=
  ZMod.isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2
    (satisfiesT1_of_pdTiles_primePow hp hM hpd) (satisfiesT2_of_primePow hp hM A)

/-- **Proposition `primep`**: let $M = p^\alpha$ be a prime power. Then any subset
$A \subseteq \mathbb{Z}/M\mathbb{Z}$ which pd-tiles $\mathbb{Z}/M\mathbb{Z}$ also tiles
$\mathbb{Z}/M\mathbb{Z}$ properly. -/
theorem isTiling_of_pdTiles_primePow {p α M : ℕ} [NeZero M] (hp : p.Prime) (hM : M = p ^ α)
    {A : Finset (ZMod M)} (hpd : PdTiles M A) : ∃ B : Finset (ZMod M), ZMod.IsTiling A B :=
  ⟨ZMod.complementStandardSet A, isTiling_complementStandardSet_of_pdTiles_primePow hp hM hpd⟩

end PrimePowerTiling

/-! ### Boundary ($\alpha = 0$) and Nontrivial Prime-Power Sanity Checks -/

section BoundaryAndWitnesses

/-- Boundary sanity check for $\alpha = 0$ ($M = 1 = 2^0$): `{0}` pd-tiles
$\mathbb{Z}/1\mathbb{Z}$, `∅` does not pd-tile $\mathbb{Z}/1\mathbb{Z}$, and
`isTiling_of_pdTiles_primePow` yields the explicit proper tiling
`{0} ⊕ {0} = \mathbb{Z}/1\mathbb{Z}$. -/
theorem pdTiles_and_isTiling_zmod_one :
    PdTiles 1 ({0} : Finset (ZMod 1)) ∧
      ¬ PdTiles 1 (∅ : Finset (ZMod 1)) ∧
      ZMod.IsTiling ({0} : Finset (ZMod 1)) ({0} : Finset (ZMod 1)) := by
  have hpd0 : PdTiles 1 ({0} : Finset (ZMod 1)) := by
    refine pdTiles_iff.mpr ⟨fun _ ↦ 1, isPdTilingComplement_iff.mpr
      ⟨rfl, fun _ ↦ zero_le_one, fun ξ ↦ ?_, ?_⟩⟩
    · have hξ0 : ξ = 0 := Subsingleton.elim ξ 0
      subst hξ0
      rw [ZMod.dft_apply_zero]
      simp [isNonnegReal_iff]
    · ext x
      rw [ZMod.realConv_apply, Finset.sum_eq_single 0]
      · simp [ZMod.setRealWeight_apply]
      · intro y _ hy
        exact absurd (Subsingleton.elim y 0) hy
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
  have hnot_emp : ¬ PdTiles 1 (∅ : Finset (ZMod 1)) := by
    rw [pdTiles_iff]
    rintro ⟨f, hf⟩
    have hcard := ((isPdTilingComplement_iff_dft (∅ : Finset (ZMod 1)) f).mp hf).2.2.2.1
    simp at hcard
  have htil0 : ZMod.IsTiling ({0} : Finset (ZMod 1)) ({0} : Finset (ZMod 1)) := by
    obtain ⟨B, hB⟩ :=
      isTiling_of_pdTiles_primePow Nat.prime_two (by decide : (1 : ℕ) = 2 ^ 0) hpd0
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
      have hc := hB.card_mul_card
      rw [Finset.card_singleton, one_mul] at hc
      exact hc.symm ▸ Nat.zero_lt_one)
    have hBeq : B = {0} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨by simpa [Subsingleton.elim b 0] using hb, fun x _ ↦ Subsingleton.elim x 0⟩
    rwa [hBeq] at hB
  exact ⟨hpd0, hnot_emp, htil0⟩

/-- Nontrivial prime-power witness ($M = 4 = 2^2$): $A = \{0, 2\} \subseteq
\mathbb{Z}/4\mathbb{Z}$ pd-tiles $\mathbb{Z}/4\mathbb{Z}$ with complement
$h^{(1)}_{\{0, 1\}}$ (via `isPdTilingComplement_setAutoCorrUnavg_of_isTiling`) and properly tiles
$\mathbb{Z}/4\mathbb{Z}$ with `ZMod.complementStandardSet {0, 2}`. -/
theorem nontrivial_primePow_pdTiling_witness :
    let A : Finset (ZMod 4) := {0, 2}
    PdTiles 4 A ∧
      ZMod.SatisfiesT1 A ∧
      ZMod.SatisfiesT2 A ∧
      ZMod.IsTiling A (ZMod.complementStandardSet A) := by
  intro A
  have htil01 : ZMod.IsTiling A ({0, 1} : Finset (ZMod 4)) := by
    rw [ZMod.isTiling_iff_weightConv_setWeight, funext_iff]
    decide
  have hpd : PdTiles 4 A :=
    pdTiles_iff.mpr ⟨_, isPdTilingComplement_setAutoCorrUnavg_of_isTiling htil01⟩
  exact ⟨hpd, satisfiesT1_of_pdTiles_primePow Nat.prime_two (by decide : (4 : ℕ) = 2 ^ 2) hpd,
    satisfiesT2_of_primePow Nat.prime_two (by decide : (4 : ℕ) = 2 ^ 2) A,
    isTiling_complementStandardSet_of_pdTiles_primePow Nat.prime_two
      (by decide : (4 : ℕ) = 2 ^ 2) hpd⟩

end BoundaryAndWitnesses

end Papers.arxiv_2411_03854
