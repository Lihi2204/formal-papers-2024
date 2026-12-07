module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentino Smaldore, Corrado Zanella,
   Ferdinando Zullo, "New scattered linearized quadrinomials", arXiv:2402.14742,
   https://arxiv.org/abs/2402.14742, DOI: https://doi.org/10.1016/j.laa.2024.08.012. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14742.Defs

import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import PaperLib.Data.Nat.PowGcd
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom

/-!
# Section 2: Right $q^t$-Partial Scatteredness, Scatteredness Criteria, and Power Sets

Formalizes Section 2 (`main.tex`, lines 266–493,
`arXiv:2402.14742v5`): Theorem 2.2 (`isRightPartiallyScattered_quadrinomialMap`), Theorem 2.3
(`isScattered_quadrinomialMap`), Proposition 2.4
(`not_isScattered_quadrinomialMap_of_sigma_add_one_pow`), Proposition 2.5
(`skewPowerSet_eq_pow_eq`, `skewPowerSet_*`, `ncard_skewPowerSet_*`), Corollary 2.6
(`exists_isScattered_quadrinomialMap`), and Remark 2.7.
-/

public section

namespace Papers.arxiv_2402_14742

private lemma finite_base' (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E] : Finite F :=
  Finite.of_injective _ (algebraMap F E).injective

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-! ### 1. Arithmetic and Finite-Field Helpers -/

private lemma frobenius_inj (k : ℕ) :
    Function.Injective (fun x : E ↦ x ^ (Nat.card F ^ k)) := fun x y hxy ↦ by
  have hs := map_sub (FiniteField.frobeniusIterLinearMap F E k) x y
  simp only [FiniteField.frobeniusIterLinearMap_apply] at hs
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (hs ▸ sub_eq_zero.mpr hxy))
private lemma eq_of_add_mem_midField_skewSubspace (hchar : ringChar F ≠ 2) {t : ℕ} {a₁ b₁ a₂ b₂ : E}
    (ha₁ : a₁ ∈ midField F E t) (ha₂ : a₂ ∈ midField F E t) (hb₁ : b₁ ∈ skewSubspace F E t)
    (hb₂ : b₂ ∈ skewSubspace F E t) (heq : a₁ + b₁ = a₂ + b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  let h1 := eq_projMid_and_projSkew_of_mem hchar ha₁ hb₁ rfl
  let h2 := eq_projMid_and_projSkew_of_mem hchar ha₂ hb₂ heq
  ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
private lemma sigma_pow_odd_mem_skewSubspace {t : ℕ} {w : E} (hw : w ∈ skewSubspace F E t)
    {k : ℕ} (hk : Odd k) : w ^ k ∈ skewSubspace F E t := by
  rw [mem_skewSubspace_iff_pow_eq_neg] at hw ⊢; rw [← pow_mul, mul_comm k, pow_mul, hw, hk.neg_pow]
private lemma pow_even_mem_midField {t D : ℕ} (hD : Even D) {w : E} (hw : w ∈ skewSubspace F E t) :
    w ^ D ∈ midField F E t := by
  rw [mem_midField, ← pow_mul, mul_comm D, pow_mul, mem_skewSubspace_iff_pow_eq_neg.mp hw,
    hD.neg_pow]
private lemma alpha_apply_mem_midField (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 1 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hJc : Nat.Coprime J (2 * t)) {x : E}
    (hx : x ∈ midField F E t) : 2 * x ^ (Nat.card F ^ (J * (t - 1))) ∈ midField F E t := by
  rw [← alphaMap_apply_of_mem_midField ht hn (odd_of_coprime_two_mul hJc) hx]
  have h := LinearMap.mem_range_self (alphaMap F E t J) x; rwa [range_alphaMap hchar ht hn hJc] at h
private lemma beta_apply_mem_skewSubspace (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 1 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hJc : Nat.Coprime J (2 * t)) {m x : E}
    (hm : m ∈ midField F E t) (hm0 : m ≠ 0) (hx : x ∈ skewSubspace F E t) :
    2 * m * x ^ (Nat.card F ^ J) ∈ skewSubspace F E t := by
  rw [← betaMap_apply_of_mem_skewSubspace hn (odd_of_coprime_two_mul hJc) m hx]
  exact (range_betaMap hchar ht hn hJc hm hm0) ▸ LinearMap.mem_range_self (betaMap F E t J m) x
private lemma dvd_and_odd_sub_one_div_sub_one {q J : ℕ} (hq : Odd q) (hJ : Odd J) (hq1 : 1 < q) :
    (q - 1) ∣ (q ^ J - 1) ∧ Odd ((q ^ J - 1) / (q - 1)) := by
  refine ⟨by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 J, ?_⟩
  have hsum : (∑ i ∈ Finset.range J, q ^ i) * (q - 1) = q ^ J - 1 := by
    zify [show 1 ≤ q by omega, Nat.one_le_pow J q (by omega)]; exact geom_sum_mul (q : ℤ) J
  rw [show (q ^ J - 1) / (q - 1) = ∑ i ∈ Finset.range J, q ^ i by
    rw [← hsum, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hq1)], Nat.odd_iff, Finset.sum_nat_mod,
    Finset.sum_congr rfl fun i _ ↦ by rw [Nat.pow_mod, Nat.odd_iff.mp hq, one_pow, Nat.one_mod]]
  simpa using Nat.odd_iff.mp hJ
private lemma dvd_and_odd_add_one_div_add_one {q J : ℕ} (hq : Odd q) (hJ : Odd J) :
    (q + 1) ∣ (q ^ J + 1) ∧ Odd ((q ^ J + 1) / (q + 1)) := by
  obtain ⟨k, rfl⟩ := hJ; induction k with
  | zero => exact ⟨by simp, by simp [Nat.div_self (Nat.succ_pos q)]⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih.1; have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
    have hle : q - 1 ≤ m * q ^ 2 :=
      le_trans (by omega) ((Nat.le_self_pow (by decide) q).trans (Nat.le_mul_of_pos_left _ hm1))
    have hstep : q ^ (2 * (k + 1) + 1) + 1 = (q + 1) * (m * q ^ 2 - (q - 1)) := by
      zify [hq.pos, hle]; have hmz : (q : ℤ) ^ (2 * k + 1) + 1 = (q + 1) * m := by exact_mod_cast hm
      linear_combination (q : ℤ) ^ 2 * hmz
    refine ⟨⟨_, hstep⟩, ?_⟩; rw [hstep, Nat.mul_div_cancel_left _ (Nat.succ_pos q)]
    have hm_odd : Odd m := (show (q ^ (2 * k + 1) + 1) / (q + 1) = m by
      rw [hm, Nat.mul_div_cancel_left _ (Nat.succ_pos q)]) ▸ ih.2
    have hmq := hm_odd.mul (hq.pow (n := 2)); obtain ⟨r, hr⟩ := hq; rw [Nat.odd_iff] at hmq ⊢; omega

/-! ### 2. Theorem 2.2: Right $\mathbb{F}_{q^t}$-Partial Scatteredness -/

/-- **Theorem 2.2** (`\label{thm:Rscattpoly}`, `main.tex`, lines 266–307): for `ringChar F ≠ 2`,
$t \ge 3$, $[E : F] = 2t$, $\gcd(J, 2t) = 1$, and $m \in \mathbb{F}_{q^t}^*$, $\varphi_{m,\sigma}$
is $\mathrm{R}$-$q^t$-partially scattered. -/
theorem isRightPartiallyScattered_quadrinomialMap (hchar : ringChar F ≠ 2) {t J : ℕ}
    (ht : 3 ≤ t) (hn : Module.finrank F E = 2 * t)
    (hJc : Nat.Coprime J (2 * t)) {m : E} (hm : m ∈ midField F E t) (hm0 : m ≠ 0) :
    (quadrinomialMap F E t J m).IsRightPartiallyScattered (midField F E t) := by
  let _ : Finite F := finite_base' F E; have h2 : (2 : E) ≠ 0 := two_ne_zero_ext (F := F) hchar
  have ht1 : 1 ≤ t := by omega
  have hJo := odd_of_coprime_two_mul hJc
  refine LinearMap.isRightPartiallyScattered_iff_forall_mul.mpr fun ρ hρK x hx hmul ↦ ?_
  set x₁ := projMid F E t x; set x₂ := projSkew F E t x
  have hx₁ : x₁ ∈ midField F E t := projMid_mem_midField hn x
  have hx₂ : x₂ ∈ skewSubspace F E t := projSkew_mem_skewSubspace hn x
  have hx_eq : x = x₁ + x₂ := (projMid_add_projSkew hchar t x).symm
  have hρx₁ := (midField F E t).mul_mem hρK hx₁
  have hρx₂ := mul_mem_skewSubspace_of_mem_midField hρK hx₂
  rw [hx_eq, mul_add, quadrinomialMap_add_decomp ht1 hn hJo m hρx₁ hρx₂,
    quadrinomialMap_add_decomp ht1 hn hJo m hx₁ hx₂, mul_add] at hmul
  obtain ⟨hmid_eq, hskew_eq⟩ := eq_of_add_mem_midField_skewSubspace hchar
    (alpha_apply_mem_midField hchar ht1 hn hJc hρx₁)
    ((midField F E t).mul_mem hρK (alpha_apply_mem_midField hchar ht1 hn hJc hx₁))
    (beta_apply_mem_skewSubspace hchar ht1 hn hJc hm hm0 hρx₂)
    (mul_mem_skewSubspace_of_mem_midField hρK
      (beta_apply_mem_skewSubspace hchar ht1 hn hJc hm hm0 hx₂)) hmul
  have hfin_eq : ∀ d : ℕ, Nat.Coprime d t → ρ ^ (Nat.card F ^ d) = ρ →
      ∃ c : F, algebraMap F E c = ρ := fun d hd hpow ↦ by
    have hbot : IntermediateField.frobeniusPow F E d ⊓ IntermediateField.frobeniusPow F E t = ⊥ :=
      (IntermediateField.eq_iff_finrank_eq _ _).mpr <| by
        rw [IntermediateField.finrank_inf_eq_gcd, IntermediateField.finrank_frobeniusPow,
          IntermediateField.finrank_frobeniusPow, hn, Nat.gcd_eq_left (dvd_mul_left t 2),
          Nat.gcd_assoc, Nat.gcd_comm (2 * t) t, Nat.gcd_eq_left (dvd_mul_left t 2),
          hd.gcd_eq_one, IntermediateField.finrank_bot]
    exact IntermediateField.mem_bot.mp (hbot ▸ (⟨IntermediateField.mem_frobeniusPow.mpr hpow,
      IntermediateField.mem_frobeniusPow.mpr (mem_midField.mp hρK)⟩ :
      ρ ∈ IntermediateField.frobeniusPow F E d ⊓ IntermediateField.frobeniusPow F E t))
  by_cases hx₁0 : x₁ = 0
  · have hx₂0 : x₂ ≠ 0 := fun h0 ↦ hx (by rw [hx_eq, hx₁0, h0, add_zero])
    have heq₂ : 2 * (m * (ρ ^ (Nat.card F ^ J) - ρ) * x₂ ^ (Nat.card F ^ J)) = 0 := by
      rw [mul_pow] at hskew_eq; linear_combination hskew_eq
    exact hfin_eq J (hJc.coprime_dvd_right (dvd_mul_left t 2)) (sub_eq_zero.mp
      ((((mul_eq_zero.mp heq₂).resolve_left h2 |> mul_eq_zero.mp).resolve_right
        (pow_ne_zero _ hx₂0) |> mul_eq_zero.mp).resolve_left hm0))
  · have hcop_t : Nat.Coprime (J * (t - 1)) t := (hJc.coprime_dvd_right (dvd_mul_left t 2)).mul_left
      (by simpa [Nat.sub_add_cancel ht1] using (show (t - 1).Coprime ((t - 1) + 1) by simp))
    have heq₁ : 2 * ((ρ ^ (Nat.card F ^ (J * (t - 1))) - ρ) *
        x₁ ^ (Nat.card F ^ (J * (t - 1)))) = 0 := by
      rw [mul_pow] at hmid_eq; linear_combination hmid_eq
    exact hfin_eq (J * (t - 1)) hcop_t (sub_eq_zero.mp (((mul_eq_zero.mp heq₁).resolve_left h2 |>
      mul_eq_zero.mp).resolve_right (pow_ne_zero _ hx₁0)))

/-! ### 3. Theorem 2.3: Sufficient Condition for Scatteredness -/

private lemma quadrinomial_mul_iff_system (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 1 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hJc : Nat.Coprime J (2 * t)) {m : E}
    (hm : m ∈ midField F E t) (hm0 : m ≠ 0) {h r x₁ x₂ : E} (hh : h ∈ midField F E t)
    (hr : r ∈ skewSubspace F E t) (hx₁ : x₁ ∈ midField F E t) (hx₂ : x₂ ∈ skewSubspace F E t) :
    quadrinomialMap F E t J m ((h + r) * (x₁ + x₂)) =
      (h + r) * quadrinomialMap F E t J m (x₁ + x₂) ↔
      (-x₂ * r + m ^ (Nat.card F ^ J) * x₂ ^ (Nat.card F ^ (J * 2)) * r ^ (Nat.card F ^ J) =
          (h - h ^ (Nat.card F ^ J)) * x₁) ∧
        (-x₁ ^ (Nat.card F ^ (J * (t - 1))) * r + m * x₁ ^ (Nat.card F ^ J) * r ^ (Nat.card F ^ J) =
          m * (h - h ^ (Nat.card F ^ J)) * x₂ ^ (Nat.card F ^ J)) := by
  set q := Nat.card F; have hJo := odd_of_coprime_two_mul hJc
  have h2 : (2 : E) ≠ 0 := two_ne_zero_ext (F := F) hchar
  have h_mid := (midField F E t).add_mem ((midField F E t).mul_mem hh hx₁)
    (mul_mem_midField_of_mem_skewSubspace hr hx₂)
  have h_skew := (skewSubspace F E t).add_mem (mul_mem_skewSubspace_of_mem_midField hh hx₂)
    (mul_comm r x₁ ▸ mul_mem_skewSubspace_of_mem_midField hx₁ hr)
  have hadd1 := map_add (FiniteField.frobeniusIterLinearMap F E (J * (t - 1))) (h * x₁) (r * x₂)
  have hadd2 := map_add (FiniteField.frobeniusIterLinearMap F E J) (h * x₂) (r * x₁)
  simp only [FiniteField.frobeniusIterLinearMap_apply, mul_pow] at hadd1 hadd2
  have hsplit : (quadrinomialMap F E t J m ((h + r) * (x₁ + x₂)) =
      (h + r) * quadrinomialMap F E t J m (x₁ + x₂)) ↔
      (2 * (h ^ (q ^ (J * (t - 1))) * x₁ ^ (q ^ (J * (t - 1))) +
        r ^ (q ^ (J * (t - 1))) * x₂ ^ (q ^ (J * (t - 1)))) =
        h * (2 * x₁ ^ (q ^ (J * (t - 1)))) + r * (2 * m * x₂ ^ (q ^ J))) ∧
      (2 * m * (h ^ (q ^ J) * x₂ ^ (q ^ J) + r ^ (q ^ J) * x₁ ^ (q ^ J)) =
        h * (2 * m * x₂ ^ (q ^ J)) + r * (2 * x₁ ^ (q ^ (J * (t - 1))))) := by
    rw [show (h + r) * (x₁ + x₂) = (h * x₁ + r * x₂) + (h * x₂ + r * x₁) by ring,
      quadrinomialMap_add_decomp ht hn hJo m h_mid h_skew,
      quadrinomialMap_add_decomp ht hn hJo m hx₁ hx₂,
      show (h + r) * (2 * x₁ ^ (q ^ (J * (t - 1))) + 2 * m * x₂ ^ (q ^ J)) =
        (h * (2 * x₁ ^ (q ^ (J * (t - 1)))) + r * (2 * m * x₂ ^ (q ^ J))) +
        (h * (2 * m * x₂ ^ (q ^ J)) + r * (2 * x₁ ^ (q ^ (J * (t - 1))))) by ring]
    refine ⟨fun hmul ↦ ?_, fun ⟨e1, e2⟩ ↦ by rw [hadd1, hadd2, e1, e2]⟩
    have hAx₁ := alpha_apply_mem_midField hchar ht hn hJc hx₁
    have hBx₂ := beta_apply_mem_skewSubspace hchar ht hn hJc hm hm0 hx₂
    obtain ⟨e1, e2⟩ := eq_of_add_mem_midField_skewSubspace hchar
      (alpha_apply_mem_midField hchar ht hn hJc h_mid)
      ((midField F E t).add_mem ((midField F E t).mul_mem hh hAx₁)
        (mul_mem_midField_of_mem_skewSubspace hr hBx₂))
      (beta_apply_mem_skewSubspace hchar ht hn hJc hm hm0 h_skew)
      ((skewSubspace F E t).add_mem (mul_mem_skewSubspace_of_mem_midField hh hBx₂)
        (mul_comm r _ ▸ mul_mem_skewSubspace_of_mem_midField hAx₁ hr)) hmul
    exact ⟨hadd1 ▸ e1, hadd2 ▸ e2⟩
  have hlift : (m * x₂ ^ (q ^ J) * r - x₂ ^ (q ^ (J * (t - 1))) * r ^ (q ^ (J * (t - 1))) =
      (h ^ (q ^ (J * (t - 1))) - h) * x₁ ^ (q ^ (J * (t - 1)))) ↔
      (-x₂ * r + m ^ (q ^ J) * x₂ ^ (q ^ (J * 2)) * r ^ (q ^ J) = (h - h ^ (q ^ J)) * x₁) := by
    have hstep : ∀ (z : E) (a b : ℕ), (z ^ (q ^ a)) ^ (q ^ b) = z ^ (q ^ (a + b)) := fun z a b ↦ by
      rw [← pow_mul, ← pow_add]
    have hJt : J * (t - 1) + J = J * t := by rw [← mul_add_one, Nat.sub_add_cancel ht]
    have hL : (m * x₂ ^ (q ^ J) * r - x₂ ^ (q ^ (J * (t - 1))) * r ^ (q ^ (J * (t - 1)))) ^
        (q ^ J) = -x₂ * r + m ^ (q ^ J) * x₂ ^ (q ^ (J * 2)) * r ^ (q ^ J) := by
      have hF := map_sub (FiniteField.frobeniusIterLinearMap F E J) (m * x₂ ^ (q ^ J) * r)
        (x₂ ^ (q ^ (J * (t - 1))) * r ^ (q ^ (J * (t - 1))))
      simp only [FiniteField.frobeniusIterLinearMap_apply, mul_pow] at hF
      rw [hF, hstep, hstep, hstep, hJt, pow_natCard_pow_mul_half hn hJo,
        pow_natCard_pow_mul_half hn hJo, mem_skewSubspace_iff_pow_eq_neg.mp hr,
        mem_skewSubspace_iff_pow_eq_neg.mp hx₂, show J + J = J * 2 by ring]; ring
    have hR : ((h ^ (q ^ (J * (t - 1))) - h) * x₁ ^ (q ^ (J * (t - 1)))) ^ (q ^ J) =
        (h - h ^ (q ^ J)) * x₁ := by
      have hF := map_sub (FiniteField.frobeniusIterLinearMap F E J) (h ^ (q ^ (J * (t - 1)))) h
      simp only [FiniteField.frobeniusIterLinearMap_apply] at hF
      rw [mul_pow, hF, hstep, hstep, hJt, pow_natCard_pow_mul_half hn hJo,
        pow_natCard_pow_mul_half hn hJo, mem_midField.mp hh, mem_midField.mp hx₁]
    exact ⟨fun h1 ↦ hL.symm.trans ((congrArg (· ^ (q ^ J)) h1).trans hR),
      fun s1 ↦ frobenius_inj (F := F) J (hL.trans (s1.trans hR.symm))⟩
  rw [hsplit, ← hlift]
  exact ⟨fun ⟨e1, e2⟩ ↦ ⟨mul_left_cancel₀ h2 (by linear_combination -e1),
      mul_left_cancel₀ h2 (by linear_combination e2)⟩,
    fun ⟨s1, s2⟩ ↦ ⟨by linear_combination -2 * s1, by linear_combination 2 * s2⟩⟩
private lemma not_exists_pow_sub_one_mul_div (hchar : ringChar F ≠ 2) {t J : ℕ} (hJ : Odd J)
    {m : E} (hm_sub : ∀ w ∈ skewSubspace F E t, w ^ (Nat.card F - 1) ≠ m)
    {w : E} (hw : w ∈ skewSubspace F E t) : w ^ (Nat.card F ^ J - 1) ≠ m := fun heq ↦ by
  have ⟨hqo, hq3⟩ := odd_and_three_le_natCard (F := F) (E := E) hchar
  obtain ⟨hdvd, hodd⟩ := dvd_and_odd_sub_one_div_sub_one hqo hJ (by omega)
  exact hm_sub (w ^ ((Nat.card F ^ J - 1) / (Nat.card F - 1)))
    (sigma_pow_odd_mem_skewSubspace hw hodd) (by rw [← pow_mul, Nat.div_mul_cancel hdvd, heq])
private lemma not_exists_pow_add_one_mul_div (hchar : ringChar F ≠ 2) {t J : ℕ} (hJ : Odd J)
    {m : E} (hm_add : ∀ w ∈ skewSubspace F E t, w ^ (Nat.card F + 1) ≠ m)
    {w : E} (hw : w ∈ skewSubspace F E t) : w ^ (Nat.card F ^ J + 1) ≠ m := fun heq ↦ by
  obtain ⟨hdvd, hodd⟩ := dvd_and_odd_add_one_div_add_one
    (odd_and_three_le_natCard (F := F) (E := E) hchar).1 hJ
  exact hm_add (w ^ ((Nat.card F ^ J + 1) / (Nat.card F + 1)))
    (sigma_pow_odd_mem_skewSubspace hw hodd) (by rw [← pow_mul, Nat.div_mul_cancel hdvd, heq])
private lemma case1_contradiction (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hJ1 : 1 ≤ J) (hJo : Odd J)
    {m r x₂ : E} (hm_sub : ∀ w ∈ skewSubspace F E t, w ^ (Nat.card F - 1) ≠ m)
    (hr : r ∈ skewSubspace F E t) (hr0 : r ≠ 0) (hx₂ : x₂ ∈ skewSubspace F E t) (hx20 : x₂ ≠ 0)
    (heq : -x₂ * r + m ^ (Nat.card F ^ J) * x₂ ^ (Nat.card F ^ (J * 2)) *
      r ^ (Nat.card F ^ J) = 0) : False := by
  let _ : Finite F := finite_base' F E; set q := Nat.card F
  have hq3 := (odd_and_three_le_natCard (F := F) (E := E) hchar).2
  have hqJ_gt1 : 1 < q ^ J := one_lt_pow₀ (by omega) (by omega)
  set w := x₂⁻¹ ^ (q ^ J + 1) * r⁻¹
  have hw : w ∈ skewSubspace F E t := mul_mem_skewSubspace_of_mem_midField (by
    rw [pow_add, pow_one]; exact mul_mem_midField_of_mem_skewSubspace
      (pow_natCard_pow_mem_skewSubspace (inv_mem_skewSubspace hx₂) J)
      (inv_mem_skewSubspace hx₂)) (inv_mem_skewSubspace hr)
  have hw_pow : w ^ (q ^ J - 1) = m ^ (q ^ J) := by
    have hJJ : q ^ J * q ^ J = q ^ (J * 2) := by rw [← pow_add, show J + J = J * 2 by ring]
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (inv_ne_zero hx20)) (inv_ne_zero hr0)) (pow_ne_zero _ hx20))
      (pow_ne_zero _ hr0))
    calc w ^ (q ^ J - 1) * (w * x₂ ^ (q ^ (J * 2)) * r ^ (q ^ J))
        = (w ^ (q ^ J) * x₂ ^ (q ^ (J * 2))) * r ^ (q ^ J) := by
          rw [← mul_assoc, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hqJ_gt1.le]
      _ = x₂⁻¹ ^ (q ^ J) := by
          dsimp only [w]; rw [mul_pow, ← pow_mul, add_mul, one_mul, hJJ, pow_add (x₂⁻¹)]
          simp only [inv_pow]; field_simp [pow_ne_zero _ hx20, pow_ne_zero _ hr0]
      _ = w * (x₂ * r) := by dsimp only [w]; rw [pow_add, pow_one]; field_simp [hx20, hr0]
      _ = m ^ (q ^ J) * (w * x₂ ^ (q ^ (J * 2)) * r ^ (q ^ J)) := by linear_combination -w * heq
  refine not_exists_pow_sub_one_mul_div hchar hJo hm_sub
    (pow_natCard_pow_mem_skewSubspace hw (J * (2 * t - 1))) (frobenius_inj (F := F) J ?_)
  dsimp only; rw [pow_right_comm, ← pow_mul (w ^ _), ← pow_mul w, ← mul_assoc,
    show q ^ (J * (2 * t - 1)) * q ^ J = q ^ (J * (2 * t)) by
      rw [← pow_add, ← mul_add_one, Nat.sub_add_cancel (by omega)],
    pow_mul, FiniteField.pow_natCard_pow_mod_finrank, hn, Nat.mul_mod_left, pow_zero, pow_one,
    hw_pow]

/-- **Theorem 2.3** (`\label{thm:scattpoly}`, `main.tex`, lines 311–429): for `ringChar F ≠ 2`,
$t \ge 3$, $[E : F] = 2t$, and $\gcd(J, 2t) = 1$, if $m \in \mathbb{F}_{q^t}$ is neither a
$(q - 1)$-th nor $(q + 1)$-th power in $W$, then $\varphi_{m,\sigma}$ is scattered. -/
theorem isScattered_quadrinomialMap (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hJc : Nat.Coprime J (2 * t)) {m : E}
    (hm : m ∈ midField F E t)
    (hm_sub : ∀ w ∈ skewSubspace F E t, w ^ (Nat.card F - 1) ≠ m)
    (hm_add : ∀ w ∈ skewSubspace F E t, w ^ (Nat.card F + 1) ≠ m) :
    (quadrinomialMap F E t J m).IsScattered := by
  let _ : Finite F := finite_base' F E; have ht1 : 1 ≤ t := by omega
  have ⟨hqo, hq3⟩ := odd_and_three_le_natCard (F := F) (E := E) hchar
  have hm0 : m ≠ 0 := by
    have h0 := hm_sub 0 (zero_mem _); rw [zero_pow (by omega)] at h0; exact h0.symm
  have hJo := odd_of_coprime_two_mul hJc
  have hJ1 : 1 ≤ J := by obtain ⟨k, rfl⟩ := hJo; omega
  rw [LinearMap.isScattered_iff_left_and_right (midField F E t)]
  refine ⟨LinearMap.isLeftPartiallyScattered_iff_forall_mul.mpr fun ρ x hx hmul ↦ ?_,
    isRightPartiallyScattered_quadrinomialMap hchar ht hn hJc hm hm0⟩
  set h := projMid F E t ρ; set r := projSkew F E t ρ
  set x₁ := projMid F E t x; set x₂ := projSkew F E t x
  have hh : h ∈ midField F E t := projMid_mem_midField hn ρ
  have hr : r ∈ skewSubspace F E t := projSkew_mem_skewSubspace hn ρ
  have hx₁ : x₁ ∈ midField F E t := projMid_mem_midField hn x
  have hx₂ : x₂ ∈ skewSubspace F E t := projSkew_mem_skewSubspace hn x
  have hρ_eq : ρ = h + r := (projMid_add_projSkew hchar t ρ).symm
  have hx_eq : x = x₁ + x₂ := (projMid_add_projSkew hchar t x).symm
  rw [hρ_eq, hx_eq] at hmul
  obtain ⟨hsys1, hsys2⟩ :=
    (quadrinomial_mul_iff_system hchar ht1 hn hJc hm hm0 hh hr hx₁ hx₂).mp hmul
  set q := Nat.card F; have hqJ_gt1 : 1 < q ^ J := one_lt_pow₀ (by omega) (by omega)
  have hJJ : q ^ J * q ^ J = q ^ (J * 2) := by rw [← pow_add, show J + J = J * 2 by ring]
  by_contra hnot_mid; have hr0 : r ≠ 0 := fun h0 ↦ hnot_mid (by rwa [hρ_eq, h0, add_zero])
  by_cases hx10 : x₁ = 0
  · exact case1_contradiction hchar ht hn hJ1 hJo hm_sub hr hr0 hx₂
      (fun hx20 ↦ hx (by rw [hx_eq, hx10, hx20, add_zero])) (by rwa [hx10, mul_zero] at hsys1)
  · by_cases hx20 : x₂ = 0
    · rw [hx20, zero_pow (pow_ne_zero _ Nat.card_pos.ne'), mul_zero] at hsys2
      set p_exp := q ^ J * ∑ i ∈ Finset.range (t - 2), (q ^ J) ^ i
      have hp_id : p_exp * (q ^ J - 1) = q ^ (J * (t - 1)) - q ^ J := by
        have hgeom : (∑ i ∈ Finset.range (t - 2), (q ^ J) ^ i) * (q ^ J - 1) =
            (q ^ J) ^ (t - 2) - 1 := by
          zify [hqJ_gt1.le, Nat.one_le_pow (t - 2) (q ^ J) (by omega)]
          exact geom_sum_mul ((q ^ J : ℤ)) (t - 2)
        rw [mul_assoc, hgeom, Nat.mul_sub_left_distrib, ← pow_mul, ← pow_add, mul_one,
          show J + J * (t - 2) = J * (t - 1) by rw [show t - 1 = (t - 2) + 1 by omega]; ring]
      exact not_exists_pow_sub_one_mul_div hchar hJo hm_sub (w := x₁ ^ p_exp * r⁻¹)
        (mul_mem_skewSubspace_of_mem_midField
          (by rw [mem_midField, ← pow_mul, mul_comm p_exp, pow_mul, mem_midField.mp hx₁])
          (inv_mem_skewSubspace hr))
        (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hx10) (pow_ne_zero _ hr0)) <| by
          have hpow_le : q ^ J ≤ q ^ (J * (t - 1)) :=
            Nat.pow_le_pow_right Nat.card_pos (Nat.le_mul_of_pos_right J (by omega))
          calc (x₁ ^ p_exp * r⁻¹) ^ (q ^ J - 1) * (x₁ ^ (q ^ J) * r ^ (q ^ J))
              = x₁ ^ (p_exp * (q ^ J - 1) + q ^ J) * ((r⁻¹ * r) ^ (q ^ J - 1) * r) := by
                rw [mul_pow, ← pow_mul, pow_add, show r ^ (q ^ J) = r ^ (q ^ J - 1) * r by
                  rw [← pow_succ, Nat.sub_add_cancel hqJ_gt1.le], mul_pow]; ring
            _ = x₁ ^ (q ^ (J * (t - 1))) * r := by
                rw [hp_id, Nat.sub_add_cancel hpow_le, inv_mul_cancel₀ hr0, one_pow, one_mul]
            _ = m * (x₁ ^ (q ^ J) * r ^ (q ^ J)) := by linear_combination -hsys2)
    · by_cases hh0 : h - h ^ (q ^ J) = 0
      · exact case1_contradiction hchar ht hn hJ1 hJo hm_sub hr hr0 hx₂ hx20
          (by rwa [hh0, zero_mul] at hsys1)
      · set D : E := (-x₂) * (m * x₁ ^ (q ^ J)) -
          (-x₁ ^ (q ^ (J * (t - 1)))) * (m ^ (q ^ J) * x₂ ^ (q ^ (J * 2)))
        have hD_ne : D ≠ 0 := fun hD0 ↦ by
          have hfact : m * (h - h ^ (q ^ J)) *
              (m ^ (q ^ J) * x₂ ^ (q ^ (J * 2) + q ^ J) - x₁ ^ (q ^ J + 1)) = 0 := by
            rw [pow_add x₂, pow_add x₁, pow_one x₁]
            linear_combination -r * hD0 - m ^ (q ^ J) * x₂ ^ (q ^ (J * 2)) * hsys2 +
              m * x₁ ^ (q ^ J) * hsys1
          have hm_sig := sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left (mul_ne_zero hm0 hh0))
          refine not_exists_pow_add_one_mul_div hchar hJo hm_add
            (w := x₁ ^ (q ^ (J * (t - 1))) * x₂⁻¹)
            (mul_mem_skewSubspace_of_mem_midField
              (by rw [mem_midField, ← pow_mul, mul_comm (q ^ _), pow_mul, mem_midField.mp hx₁])
              (inv_mem_skewSubspace hx₂)) (frobenius_inj (F := F) J ?_)
          have hx1_id : (x₁ ^ (q ^ (J * (t - 1)))) ^ (q ^ J) = x₁ := by
            rw [← pow_mul, ← pow_add,
              show J * (t - 1) + J = J * t by rw [← mul_add_one, Nat.sub_add_cancel ht1],
              pow_natCard_pow_mul_half hn hJo, mem_midField.mp hx₁]
          dsimp only; rw [mul_pow, mul_pow, ← pow_mul (x₁ ^ _), mul_comm (q ^ J + 1), pow_mul,
            hx1_id, inv_pow, inv_pow, ← pow_mul, add_mul, one_mul, hJJ, ← hm_sig]
          field_simp [pow_ne_zero _ hx20]; rw [mul_comm]
        set A := -m * x₂ ^ (q ^ J + 1) + x₁ ^ (q ^ (J * (t - 1)) + 1)
        have hA_eq : m * x₁ ^ (q ^ J + 1) - m ^ (q ^ J + 1) * x₂ ^ (q ^ (J * 2) + q ^ J) =
            m * A ^ (q ^ J) := by
          have hFa := map_add (FiniteField.frobeniusIterLinearMap F E J)
            (-m * x₂ ^ (q ^ J + 1)) (x₁ ^ (q ^ (J * (t - 1)) + 1))
          simp only [FiniteField.frobeniusIterLinearMap_apply] at hFa
          have hx1_p : (x₁ ^ (q ^ (J * (t - 1)) + 1)) ^ (q ^ J) = x₁ ^ (q ^ J + 1) := by
            rw [← pow_mul, add_mul, one_mul, ← pow_add,
              show J * (t - 1) + J = J * t by rw [← mul_add_one, Nat.sub_add_cancel ht1],
              pow_add x₁, pow_natCard_pow_mul_half hn hJo, mem_midField.mp hx₁,
              pow_add x₁, pow_one, mul_comm]
          have hm_neg : ((-m) * x₂ ^ (q ^ J + 1)) ^ (q ^ J) =
              -(m ^ (q ^ J) * x₂ ^ (q ^ (J * 2) + q ^ J)) := by
            rw [mul_pow, neg_eq_neg_one_mul, mul_pow, (hqo.pow (n := J)).neg_one_pow,
              ← pow_mul, add_mul, one_mul, hJJ]; ring
          change A ^ (q ^ J) = _ at hFa; rw [hFa, hx1_p, hm_neg, pow_add m, pow_one m]; ring
        have hr_eq : D * r = (h - h ^ (q ^ J)) * (m * A ^ (q ^ J)) := by
          rw [← hA_eq, pow_add x₁, pow_one x₁, pow_add m, pow_one m, pow_add x₂]
          linear_combination m * x₁ ^ (q ^ J) * hsys1 - m ^ (q ^ J) * x₂ ^ (q ^ (J * 2)) * hsys2
        have hr_sig : D * r ^ (q ^ J) = (h - h ^ (q ^ J)) * A := by
          dsimp only [A]; rw [pow_add x₁, pow_one x₁, pow_add x₂, pow_one x₂]
          linear_combination (-x₂) * hsys2 + x₁ ^ (q ^ (J * (t - 1))) * hsys1
        have hA_ne : A ≠ 0 := fun hA0 ↦ (mul_eq_zero.mp (by
          rw [hr_eq, hA0, zero_pow (pow_ne_zero _ Nat.card_pos.ne'), mul_zero,
            mul_zero])).elim hD_ne hr0
        have hr_pow : r ^ (q ^ J - 1) = (m * A ^ (q ^ J - 1))⁻¹ := eq_inv_of_mul_eq_one_left
          (mul_left_cancel₀ (mul_ne_zero hD_ne hr0) <| by
            calc D * r * (r ^ (q ^ J - 1) * (m * A ^ (q ^ J - 1)))
                = D * (r ^ (q ^ J - 1) * r) * (m * A ^ (q ^ J - 1)) := by ring
              _ = (h - h ^ (q ^ J)) * (m * (A ^ (q ^ J - 1) * A)) := by
                  rw [← pow_succ, Nat.sub_add_cancel hqJ_gt1.le, hr_sig]; ring
              _ = D * r * 1 := by rw [← pow_succ, Nat.sub_add_cancel hqJ_gt1.le, ← hr_eq, mul_one])
        have hA_mid : A ∈ midField F E t := (midField F E t).add_mem
          ((midField F E t).mul_mem ((midField F E t).neg_mem hm)
            (pow_even_mem_midField (hqo.pow.add_odd odd_one) hx₂))
          (by rw [mem_midField, ← pow_mul, mul_comm (_ + 1), pow_mul, mem_midField.mp hx₁])
        exact not_exists_pow_sub_one_mul_div hchar hJo hm_sub (w := (r * A)⁻¹)
          (mul_comm A r ▸ inv_mem_skewSubspace (mul_mem_skewSubspace_of_mem_midField hA_mid hr))
          (by dsimp only [q] at hr_pow; rw [inv_pow, mul_pow, hr_pow, mul_inv]
              field_simp [pow_ne_zero _ hA_ne])

/-! ### 4. Proposition 2.4: Partial Converse -/

private lemma finrank_ker_two_term_frobenius_le {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (ιV : V →ₗ[F] E) (hι : Function.Injective ιV) (ιW : W →ₗ[F] E)
    {J : ℕ} (hJc : Nat.Coprime J (Module.finrank F E)) (T : V →ₗ[F] W) (a₀ a₁ : E) (ha : a₀ ≠ 0)
    (hmap : ∀ v : V, ιW (T v) = a₀ * ιV v + a₁ * (ιV v) ^ (Nat.card F ^ J)) :
    Module.finrank F (LinearMap.ker T) ≤ 1 := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let S : E →ₗ[F] E := a₀ • LinearMap.id + a₁ • FiniteField.frobeniusIterLinearMap F E J
  have hS_le : Module.finrank F (LinearMap.ker S) ≤ 1 := by
    rw [show S = ∑ i : Fin 2, (match i with | 0 => a₀ | 1 => a₁) •
        FiniteField.frobeniusIterLinearMap F E (J * (i : ℕ)) by
      ext z; simp [S, Fin.sum_univ_two, mul_zero, mul_one]]
    exact FiniteField.finrank_ker_sum_frobeniusIter_le hJc _ (fun h ↦ ha (congrFun h 0))
  let ιK : LinearMap.ker T →ₗ[F] LinearMap.ker S :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨ιV v, by
        rw [LinearMap.mem_ker] at hv ⊢; simp [S, smul_eq_mul, ← hmap v, hv]⟩
      map_add' := fun a b ↦ Subtype.ext (map_add ιV a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (map_smul ιV c a.1) }
  exact (LinearMap.finrank_le_finrank_of_injective (f := ιK) fun a b h ↦
    Subtype.ext (hι (congrArg Subtype.val h))).trans hS_le

/-- **Proposition 2.4** (`\label{p:vversa}`, `main.tex`, lines 433–444): for `ringChar F ≠ 2`,
$t \ge 3$, $[E : F] = 2t$, and $\gcd(J, 2t) = 1$, if $m = w^{\sigma + 1}$ for some $w \in W$, then
$\varphi_{m,\sigma}$ is not scattered. -/
theorem not_isScattered_quadrinomialMap_of_sigma_add_one_pow (hchar : ringChar F ≠ 2) {t J : ℕ}
    (ht : 3 ≤ t) (hn : Module.finrank F E = 2 * t)
    (hJc : Nat.Coprime J (2 * t)) {m : E}
    (hw : ∃ w ∈ skewSubspace F E t, w ^ (Nat.card F ^ J + 1) = m) :
    ¬ (quadrinomialMap F E t J m).IsScattered := by
  let _ : Finite F := finite_base' F E; have _ : FiniteDimensional F E := Module.Finite.of_finite
  have ht1 : 1 ≤ t := by omega
  have hJo := odd_of_coprime_two_mul hJc
  obtain ⟨w, hwW, rfl⟩ := hw; intro hscatt
  by_cases hw0 : w = 0
  · subst hw0; rw [zero_pow (Nat.succ_ne_zero _)] at hscatt
    have hker : skewSubspace F E t ≤
        LinearMap.ker ((0 : E) • (LinearMap.id : E →ₗ[F] E) +
          (1 : E) • quadrinomialMap F E t J 0) := fun x hx ↦ by
      rw [LinearMap.mem_ker, zero_smul, zero_add, one_smul, show x = 0 + x from (zero_add x).symm,
        quadrinomialMap_add_decomp ht1 hn hJo 0 (zero_mem _) hx,
        zero_pow (pow_ne_zero _ Nat.card_pos.ne')]; ring
    have hle := (Submodule.finrank_mono hker).trans
      (LinearMap.finrank_ker_add_smul_le_one_of_isScattered hscatt (Or.inr one_ne_zero))
    have hWdim := (finrank_and_natCard_skewSubspace hchar hn).1; omega
  · have hm_mid : w ^ (Nat.card F ^ J + 1) ∈ midField F E t := pow_even_mem_midField
      ((odd_and_three_le_natCard (F := F) (E := E) hchar).1.pow.add_odd odd_one) hwW
    have hw_inv : w⁻¹ ∈ skewSubspace F E t := inv_mem_skewSubspace hwW
    let FrobJ := FiniteField.frobeniusIterLinearMap F E J
    let T₁ : skewSubspace F E t →ₗ[F] skewSubspace F E t := LinearMap.codRestrict _
      (((-1 : E) • LinearMap.id + (w ^ (Nat.card F ^ J + 1)) • FrobJ).comp
        (skewSubspace F E t).subtype) fun r ↦ by
        simpa [FrobJ, smul_eq_mul] using (skewSubspace F E t).add_mem
          ((skewSubspace F E t).neg_mem r.2)
          (mul_mem_skewSubspace_of_mem_midField hm_mid (pow_natCard_pow_mem_skewSubspace r.2 J))
    let T₂ : (midField F E t).toSubmodule →ₗ[F] skewSubspace F E t := LinearMap.codRestrict _
      ((w • (LinearMap.id - FrobJ)).comp (midField F E t).toSubmodule.subtype) fun h ↦ by
        simp only [FrobJ, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.smul_apply,
          LinearMap.sub_apply, LinearMap.id_apply, FiniteField.frobeniusIterLinearMap_apply,
          smul_eq_mul]; rw [mul_comm]
        exact mul_mem_skewSubspace_of_mem_midField
          ((midField F E t).sub_mem h.2 ((midField F E t).toSubalgebra.pow_mem h.2 _)) hwW
    have hkerT₁ := finrank_ker_two_term_frobenius_le (skewSubspace F E t).subtype
      Subtype.val_injective (skewSubspace F E t).subtype (hn ▸ hJc) T₁ (-1)
      (w ^ (Nat.card F ^ J + 1)) (neg_ne_zero.mpr one_ne_zero)
      fun r ↦ by simp [T₁, FrobJ, smul_eq_mul]
    have hkerT₂ := finrank_ker_two_term_frobenius_le (midField F E t).toSubmodule.subtype
      Subtype.val_injective (skewSubspace F E t).subtype (hn ▸ hJc) T₂ w (-w) hw0 fun h ↦ by
        simp only [T₂, FrobJ, LinearMap.codRestrict_apply, LinearMap.comp_apply,
          Submodule.coe_subtype, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
          FiniteField.frobeniusIterLinearMap_apply, smul_eq_mul]; ring
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ LinearMap.range T₁ ⊓ LinearMap.range T₂, y ≠ 0 := by
      by_contra! h
      have hle := Submodule.finrank_add_finrank_le_of_disjoint
        (disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr h))
      have hWdim := (finrank_and_natCard_skewSubspace hchar hn).1
      have hMdim : Module.finrank F (midField F E t).toSubmodule = t := finrank_midField hn
      have hr1 := LinearMap.finrank_range_add_finrank_ker T₁
      have hr2 := LinearMap.finrank_range_add_finrank_ker T₂; rw [hWdim] at hle; omega
    obtain ⟨⟨r, hrW⟩, hr_eq⟩ := hy.1; obtain ⟨⟨h, hhM⟩, hh_eq⟩ := hy.2
    have hr0 : r ≠ 0 := fun h0 ↦ hy0 (by
      rw [← hr_eq]; ext; simp [T₁, FrobJ, h0, zero_pow (pow_ne_zero _ Nat.card_pos.ne')])
    have hrel : -r + w ^ (Nat.card F ^ J + 1) * r ^ (Nat.card F ^ J) =
        w * (h - h ^ (Nat.card F ^ J)) := by
      have h1 := congrArg Subtype.val hr_eq; have h2 := congrArg Subtype.val hh_eq
      simp only [T₁, T₂, FrobJ, LinearMap.codRestrict_apply, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.sub_apply, FiniteField.frobeniusIterLinearMap_apply, smul_eq_mul,
        neg_one_mul] at h1 h2; exact h1.trans h2.symm
    have hmul_eq : quadrinomialMap F E t J (w ^ (Nat.card F ^ J + 1)) ((h + r) * (1 + w⁻¹)) =
        (h + r) * quadrinomialMap F E t J (w ^ (Nat.card F ^ J + 1)) (1 + w⁻¹) := by
      rw [quadrinomial_mul_iff_system hchar ht1 hn hJc hm_mid (pow_ne_zero _ hw0) hhM hrW
        (midField F E t).one_mem hw_inv]
      refine ⟨?_, ?_⟩
      · have hcancel : (w ^ (Nat.card F ^ J + 1)) ^ (Nat.card F ^ J) *
            w⁻¹ ^ (Nat.card F ^ (J * 2)) = w ^ (Nat.card F ^ J) := by
          rw [← pow_mul, add_mul, one_mul, pow_add w, show Nat.card F ^ J * Nat.card F ^ J =
              Nat.card F ^ (J * 2) by rw [← pow_add, show J + J = J * 2 by ring],
            inv_pow, mul_comm (w ^ (Nat.card F ^ (J * 2))), mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ hw0), mul_one]
        rw [mul_one, hcancel, show -w⁻¹ * r + w ^ (Nat.card F ^ J) * r ^ (Nat.card F ^ J) =
            w⁻¹ * (-r + w ^ (Nat.card F ^ J + 1) * r ^ (Nat.card F ^ J)) by
          rw [pow_add w (Nat.card F ^ J) 1, pow_one]; field_simp [hw0], hrel]; field_simp [hw0]
      · simp only [one_pow, mul_one, neg_one_mul]
        rw [inv_pow, pow_add w (Nat.card F ^ J) 1, pow_one]
        have hwJ0 : w ^ (Nat.card F ^ J) ≠ 0 := pow_ne_zero _ hw0
        field_simp [hwJ0]; linear_combination hrel
    have hdisj : ∀ z : E, z ∈ midField F E t → z ∈ skewSubspace F E t → z = 0 := fun z hz1 hz2 ↦ by
      have hz : z ∈ (midField F E t).toSubmodule ⊓ skewSubspace F E t := ⟨hz1, hz2⟩
      rwa [(isCompl_midField_skewSubspace hchar hn).inf_eq_bot, Submodule.mem_bot] at hz
    have hx_ne : (1 : E) + w⁻¹ ≠ 0 := fun h0 ↦ one_ne_zero (hdisj 1 (midField F E t).one_mem
      (eq_neg_of_add_eq_zero_left h0 ▸ (skewSubspace F E t).neg_mem hw_inv))
    obtain ⟨c, hc⟩ := (LinearMap.isScattered_iff_forall_mul.mp hscatt) hx_ne hmul_eq
    have hmid_hr : h + r ∈ midField F E t := hc ▸ (midField F E t).algebraMap_mem c
    exact hr0 (hdisj r (by simpa [add_sub_cancel_left] using
      (midField F E t).sub_mem hmid_hr hhM) hrW)

/-! ### 5. Proposition 2.5: Skew Power Sets $S_{q-1}$ and $S_{q+1}$ -/

private lemma eq_pow_range_and_ncard (hchar : ringChar F ≠ 2) {t D : ℕ} (ht : 1 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hD_even : Even D) (hD_pos : 0 < D) :
    skewPowerSet F E t D =
        {x : E | x ^ ((Nat.card F ^ t - 1) / Nat.gcd D (Nat.card F ^ t - 1)) =
          (-1) ^ (D / Nat.gcd D (Nat.card F ^ t - 1))} ∧
      (skewPowerSet F E t D).ncard =
        (Nat.card F ^ t - 1) / Nat.gcd D (Nat.card F ^ t - 1) := by
  let _ : Finite F := finite_base' F E; let K := midField F E t
  set q := Nat.card F; set δ := Nat.gcd D (q ^ t - 1); set u := (q ^ t - 1) / δ
  have hq3 := (odd_and_three_le_natCard (F := F) (E := E) hchar).2
  have hqt_gt1 : 1 < q ^ t := one_lt_pow₀ (by omega) (by omega)
  have hcard_K : Nat.card Kˣ = q ^ t - 1 := by rw [Nat.card_units (α := K), natCard_midField hn]
  obtain ⟨w₀, hw₀, hw₀_ne, _⟩ := exists_skewSubspace_basis_elem hchar ht hn
  set x₀ := w₀ ^ D; have hx₀_mid := pow_even_mem_midField hD_even hw₀
  have hx₀_ne : x₀ ≠ 0 := pow_ne_zero _ hw₀_ne
  have hδ_dvd := Nat.gcd_dvd_right D (q ^ t - 1); have hδ_D := Nat.gcd_dvd_left D (q ^ t - 1)
  have hu_pos : 0 < u :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hδ_dvd) (Nat.gcd_pos_of_pos_left _ hD_pos)
  have hu_mul : u * δ = q ^ t - 1 := Nat.div_mul_cancel hδ_dvd
  have hDu : D * u = (D / δ) * (q ^ t - 1) := by
    calc D * u = (D / δ * δ) * u := by rw [Nat.div_mul_cancel hδ_D]
      _ = (D / δ) * (q ^ t - 1) := by rw [mul_assoc, mul_comm δ, hu_mul]
  have hx₀_u : x₀ ^ u = (-1) ^ (D / δ) := by
    have hw₀_qt : w₀ ^ (q ^ t - 1) = -1 := mul_right_cancel₀ hw₀_ne (by
      rw [← pow_succ, Nat.sub_add_cancel hqt_gt1.le, mem_skewSubspace_iff_pow_eq_neg.mp hw₀]; ring)
    dsimp only [x₀]; rw [← pow_mul, hDu, mul_comm (D / δ), pow_mul, hw₀_qt]
  let f : (powMonoidHom D : Kˣ →* Kˣ).range → E := fun y ↦ ((y.1 : K) : E) * x₀
  have hmk_range : ∀ {x : E}, x ^ u = (-1) ^ (D / δ) →
      ∃ y : (powMonoidHom D : Kˣ →* Kˣ).range, f y = x := fun {x} hx_u ↦ by
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hu_pos.ne'] at hx_u; exact pow_ne_zero _ (by norm_num) hx_u.symm
    have hx_mid : x ∈ K := mem_midField.mpr (mul_right_cancel₀ hx_ne (by
      rw [show x ^ (q ^ t) = x ^ (q ^ t - 1) * x by rw [← pow_succ, Nat.sub_add_cancel hqt_gt1.le],
        ← hu_mul, pow_mul, hx_u, ← pow_mul, mul_comm (D / δ), Nat.mul_div_cancel' hδ_D,
        hD_even.neg_one_pow, one_mul]))
    let z : Kˣ := Units.mk0 ⟨x * x₀⁻¹, K.mul_mem hx_mid (K.inv_mem hx₀_mid)⟩
      (fun h ↦ mul_ne_zero hx_ne (inv_ne_zero hx₀_ne) (congrArg Subtype.val h))
    have hz_r : z ∈ (powMonoidHom D : Kˣ →* Kˣ).range := by
      rw [IsCyclic.mem_range_powMonoidHom_iff, hcard_K, Nat.gcd_comm]
      ext; change (((z ^ u : Kˣ) : K) : E) = 1
      rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow]; change (x * x₀⁻¹) ^ u = 1
      rw [mul_pow, inv_pow, hx_u, hx₀_u, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))]
    exact ⟨⟨z, hz_r⟩, by simp [f, z, mul_assoc, inv_mul_cancel₀ hx₀_ne]⟩
  have hset : skewPowerSet F E t D = {x : E | x ^ u = (-1) ^ (D / δ)} := by
    ext x; rw [mem_skewPowerSet, Set.mem_ofPred_eq]; refine ⟨?_, fun hx_u ↦ ?_⟩
    · rintro ⟨w, hw, hw0, rfl⟩
      have ha_one : ((w * w₀⁻¹) ^ D) ^ u = 1 := by
        have hqt1 : (w * w₀⁻¹) ^ (q ^ t - 1) = 1 :=
          mul_right_cancel₀ (mul_ne_zero hw0 (inv_ne_zero hw₀_ne)) (by
            rw [← pow_succ, Nat.sub_add_cancel hqt_gt1.le, one_mul,
              mem_midField.mp (mul_mem_midField_of_mem_skewSubspace hw (inv_mem_skewSubspace hw₀))])
        rw [← pow_mul, hDu, mul_comm (D / δ), pow_mul, hqt1, one_pow]
      rw [show w ^ D = (w * w₀⁻¹) ^ D * x₀ by
        dsimp only [x₀]; rw [mul_pow, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw₀_ne),
          mul_one], mul_pow, ha_one, one_mul, hx₀_u]
    · obtain ⟨⟨z, y, hy⟩, hfx⟩ := hmk_range hx_u
      have hy_val : ((y : K) : E) ^ D = ((z : K) : E) := by
        rw [← SubmonoidClass.coe_pow]; exact congrArg (fun u : Kˣ ↦ ((u : K) : E)) hy
      exact ⟨((y : K) : E) * w₀, mul_mem_skewSubspace_of_mem_midField y.1.2 hw₀,
        mul_ne_zero (fun h0 ↦ y.ne_zero (Subtype.ext h0)) hw₀_ne,
        by rw [mul_pow, hy_val]; exact hfx⟩
  have himg : Set.range f = skewPowerSet F E t D := by
    ext x; rw [hset, Set.mem_range, Set.mem_ofPred_eq]; refine ⟨?_, hmk_range⟩
    rintro ⟨⟨y, hy_r⟩, rfl⟩
    rw [IsCyclic.mem_range_powMonoidHom_iff, hcard_K, Nat.gcd_comm] at hy_r
    have hy_e : ((y : K) : E) ^ u = 1 := by
      rw [← SubmonoidClass.coe_pow]; exact congrArg (fun z : Kˣ ↦ ((z : K) : E)) hy_r
    rw [mul_pow, hy_e, one_mul, hx₀_u]
  refine ⟨hset, ?_⟩
  rw [← himg, Set.ncard_range_of_injective fun _ _ hab ↦
    Subtype.ext (Units.ext (Subtype.ext (mul_right_cancel₀ hx₀_ne hab)))]
  have hcard_r := IsCyclic.card_powMonoidHom_range (G := Kˣ) D
  rwa [hcard_K, Nat.gcd_comm] at hcard_r

/-- **Proposition 2.5** (`\label{p:powers}`, Eq `\eqref{e:pow}`, `main.tex`, lines 458–472):
$S_D = \{x \in E : x^{(q^t - 1)/\delta} = (-1)^{D/\delta}\}$ for positive even $D$. -/
theorem skewPowerSet_eq_pow_eq (hchar : ringChar F ≠ 2) {t D : ℕ} (ht : 1 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hD_even : Even D) (hD_pos : 0 < D) :
    skewPowerSet F E t D =
      {x : E | x ^ ((Nat.card F ^ t - 1) / Nat.gcd D (Nat.card F ^ t - 1)) =
        (-1) ^ (D / Nat.gcd D (Nat.card F ^ t - 1))} :=
  (eq_pow_range_and_ncard hchar ht hn hD_even hD_pos).1
private lemma skewPowerSet_sub_one_aux (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) :
    skewPowerSet F E t (Nat.card F - 1) =
        {x : E | x ^ ((Nat.card F ^ t - 1) / (Nat.card F - 1)) = -1} ∧
      (skewPowerSet F E t (Nat.card F - 1)).ncard = (Nat.card F ^ t - 1) / (Nat.card F - 1) := by
  have ⟨⟨k, hk⟩, hq3⟩ := odd_and_three_le_natCard (F := F) (E := E) hchar
  have hdvd : Nat.card F - 1 ∣ Nat.card F ^ t - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card F) 1 t
  have h := eq_pow_range_and_ncard (F := F) (E := E) hchar (by omega : 1 ≤ t) hn
    (⟨k, by rw [hk]; omega⟩ : Even (Nat.card F - 1)) (by omega)
  rwa [Nat.gcd_eq_left hdvd, Nat.div_self (by omega), pow_one] at h
/-- **Proposition 2.5(i)** (`\label{p:powers}`, `main.tex`, lines 449–450). -/
theorem skewPowerSet_sub_one_eq (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) : skewPowerSet F E t (Nat.card F - 1) =
      {x : E | x ^ ((Nat.card F ^ t - 1) / (Nat.card F - 1)) = -1} :=
  (skewPowerSet_sub_one_aux hchar ht hn).1
/-- **Proposition 2.5(i), cardinality** (`\label{p:powers}`, `main.tex`, lines 449–450). -/
theorem ncard_skewPowerSet_sub_one (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) :
    (skewPowerSet F E t (Nat.card F - 1)).ncard = (Nat.card F ^ t - 1) / (Nat.card F - 1) :=
  (skewPowerSet_sub_one_aux hchar ht hn).2
private lemma skewPowerSet_add_one_even_aux (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_even : Even t) :
    skewPowerSet F E t (Nat.card F + 1) =
        {x : E | x ^ ((Nat.card F ^ t - 1) / (Nat.card F + 1)) = -1} ∧
      (skewPowerSet F E t (Nat.card F + 1)).ncard = (Nat.card F ^ t - 1) / (Nat.card F + 1) := by
  have ⟨hqo, hq3⟩ := odd_and_three_le_natCard (F := F) (E := E) hchar
  have hdvd : Nat.card F + 1 ∣ Nat.card F ^ t - 1 := by
    simpa only [one_mul, pow_one] using
      Nat.pow_add_one_dvd_pow_sub_one_of_even_mul (Nat.card F) 1 ht_even
  have h := eq_pow_range_and_ncard (F := F) (E := E) hchar (by omega : 1 ≤ t) hn
    (hqo.add_odd odd_one) (by omega)
  rwa [Nat.gcd_eq_left hdvd, Nat.div_self (by omega), pow_one] at h
/-- **Proposition 2.5(ii)** (`\label{p:powers}`, `main.tex`, lines 451–452). -/
theorem skewPowerSet_add_one_even_eq (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_even : Even t) : skewPowerSet F E t (Nat.card F + 1) =
      {x : E | x ^ ((Nat.card F ^ t - 1) / (Nat.card F + 1)) = -1} :=
  (skewPowerSet_add_one_even_aux hchar ht hn ht_even).1
/-- **Proposition 2.5(ii), cardinality** (`\label{p:powers}`, `main.tex`, lines 451–452). -/
theorem ncard_skewPowerSet_add_one_even (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_even : Even t) :
    (skewPowerSet F E t (Nat.card F + 1)).ncard = (Nat.card F ^ t - 1) / (Nat.card F + 1) :=
  (skewPowerSet_add_one_even_aux hchar ht hn ht_even).2
private lemma skewPowerSet_add_one_odd_aux (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_odd : Odd t) :
    skewPowerSet F E t (Nat.card F + 1) =
        {x : E | x ^ ((Nat.card F ^ t - 1) / 2) = (-1) ^ ((Nat.card F + 1) / 2)} ∧
      (skewPowerSet F E t (Nat.card F + 1)).ncard = (Nat.card F ^ t - 1) / 2 := by
  have ⟨hqo, hq3⟩ := odd_and_three_le_natCard (F := F) (E := E) hchar
  have hgcd : Nat.gcd (Nat.card F + 1) (Nat.card F ^ t - 1) = 2 := by
    rw [Nat.gcd_comm]; simpa [pow_one, Nat.not_even_iff_odd.mpr hqo] using
      Nat.gcd_pow_sub_one_pow_add_one_of_odd (a := Nat.card F) (by omega) ht_odd 1
  have h := eq_pow_range_and_ncard (F := F) (E := E) hchar (by omega : 1 ≤ t) hn
    (hqo.add_odd odd_one) (by omega)
  rwa [hgcd] at h
/-- **Proposition 2.5(iii)** (`\label{p:powers}`, `main.tex`, lines 453–454). -/
theorem skewPowerSet_add_one_odd_eq (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_odd : Odd t) : skewPowerSet F E t (Nat.card F + 1) =
      {x : E | x ^ ((Nat.card F ^ t - 1) / 2) = (-1) ^ ((Nat.card F + 1) / 2)} :=
  (skewPowerSet_add_one_odd_aux hchar ht hn ht_odd).1
/-- **Proposition 2.5(iii), cardinality** (`\label{p:powers}`, `main.tex`, lines 453–454). -/
theorem ncard_skewPowerSet_add_one_odd (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_odd : Odd t) :
    (skewPowerSet F E t (Nat.card F + 1)).ncard = (Nat.card F ^ t - 1) / 2 :=
  (skewPowerSet_add_one_odd_aux hchar ht hn ht_odd).2

/-! ### 6. Corollary 2.6 and Remark 2.7 -/

/-- **Corollary 2.6** (`\label{c:two}`, `main.tex`, lines 479–486): there exists a scattered
quadrinomial $\varphi_{m,\sigma}$ whenever $t \ge 4$ is even and $q \ge 3$, or $t \ge 3$ and
$q > 3$. -/
theorem exists_isScattered_quadrinomialMap (hchar : ringChar F ≠ 2) {t J : ℕ}
    (hcond : (4 ≤ t ∧ Even t ∧ 3 ≤ Nat.card F) ∨ (3 ≤ t ∧ 3 < Nat.card F))
    (hn : Module.finrank F E = 2 * t) (hJc : Nat.Coprime J (2 * t)) :
    ∃ m ∈ midField F E t, m ≠ 0 ∧ (quadrinomialMap F E t J m).IsScattered := by
  let _ : Finite F := finite_base' F E; set q := Nat.card F
  have ⟨hqo, hq3⟩ := odd_and_three_le_natCard (F := F) (E := E) hchar
  have ht3 : 3 ≤ t := hcond.elim (fun h ↦ by omega) (fun h ↦ h.1)
  let S₁ := skewPowerSet F E t (q - 1); let S₂ := skewPowerSet F E t (q + 1)
  have hS₁ : S₁.ncard = (q ^ t - 1) / (q - 1) := ncard_skewPowerSet_sub_one hchar ht3 hn
  have hsum_lt : S₁.ncard + S₂.ncard < q ^ t - 1 := by
    rcases Nat.even_or_odd t with ht_even | ht_odd
    · have hS₂ : S₂.ncard = (q ^ t - 1) / (q + 1) :=
        ncard_skewPowerSet_add_one_even hchar ht3 hn ht_even
      have h1 := Nat.div_le_div_left (a := q ^ t - 1) (by omega : 2 ≤ q - 1) (by decide)
      have h2 := Nat.div_le_div_left (a := q ^ t - 1) (by omega : 4 ≤ q + 1) (by decide)
      have hqt_ge : 27 ≤ q ^ t := (by decide : 27 ≤ 3 ^ 3).trans
        ((Nat.pow_le_pow_left hq3 3).trans (Nat.pow_le_pow_right (by omega) ht3))
      rw [hS₁, hS₂]; exact (Nat.add_le_add h1 h2).trans_lt (by omega)
    · have hq3' : 3 < q :=
        hcond.elim (fun h ↦ absurd ht_odd (Nat.not_odd_iff_even.mpr h.2.1)) (fun h ↦ h.2)
      have hq5 : 5 ≤ q := by obtain ⟨k, hk⟩ := hqo; omega
      have hS₂ : S₂.ncard = (q ^ t - 1) / 2 := ncard_skewPowerSet_add_one_odd hchar ht3 hn ht_odd
      have h1 := Nat.div_le_div_left (a := q ^ t - 1) (by omega : 4 ≤ q - 1) (by decide)
      have hqt_ge : 125 ≤ q ^ t := (by decide : 125 ≤ 5 ^ 3).trans
        ((Nat.pow_le_pow_left hq5 3).trans (Nat.pow_le_pow_right (by omega) ht3))
      rw [hS₁, hS₂]; exact (Nat.add_le_add_right h1 _).trans_lt (by omega)
  have hK0_card : ((midField F E t : Set E) \ {0}).ncard = q ^ t - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem (midField F E t).zero_mem, ← Nat.card_coe_set_eq]
    change Nat.card (midField F E t) - 1 = q ^ t - 1; rw [natCard_midField hn]
  obtain ⟨m, hmK, hmS⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    ((Set.ncard_union_le S₁ S₂).trans_lt (hsum_lt.trans_eq hK0_card.symm)) (Set.toFinite _)
  have hnot_mem : ∀ {D : ℕ}, 0 < D → m ∉ skewPowerSet F E t D →
      ∀ w ∈ skewSubspace F E t, w ^ D ≠ m := fun hD hmD w hw heq ↦
    (eq_or_ne w 0).elim (fun h0 ↦ hmK.2 (by rw [h0, zero_pow hD.ne'] at heq; exact heq.symm))
      (fun hw0 ↦ hmD (mem_skewPowerSet.mpr ⟨w, hw, hw0, heq⟩))
  exact ⟨m, hmK.1, hmK.2, isScattered_quadrinomialMap hchar ht3 hn hJc hmK.1
    (hnot_mem (by omega) fun hm1 ↦ hmS (Or.inl hm1))
    (hnot_mem (by omega) fun hm2 ↦ hmS (Or.inr hm2))⟩

/-- **Remark 2.7, scatteredness part** (`main.tex`, lines 488–493):
if $t$ is even or $q \equiv 1 \pmod{4}$, then $\varphi_{1, \sigma}$ is scattered. -/
theorem isScattered_quadrinomialMap_one_of_even_or_mod_four (hchar : ringChar F ≠ 2) {t J : ℕ}
    (ht : 3 ≤ t) (hn : Module.finrank F E = 2 * t)
    (hJc : Nat.Coprime J (2 * t)) (hcond : Even t ∨ Nat.card F % 4 = 1) :
    (quadrinomialMap F E t J 1).IsScattered := by
  have hq3 := (odd_and_three_le_natCard (F := F) (E := E) hchar).2
  have hnot1 : (-1 : E) ≠ 1 := fun h ↦ two_ne_zero_ext (F := F) hchar (by linear_combination -h)
  have hmem_one : ∀ {D : ℕ}, 0 < D → (∃ w ∈ skewSubspace F E t, w ^ D = (1 : E)) →
      (1 : E) ∈ skewPowerSet F E t D := fun hD ⟨w, hw, heq⟩ ↦ mem_skewPowerSet.mpr
    ⟨w, hw, fun h0 ↦ by rw [h0, zero_pow hD.ne'] at heq; exact one_ne_zero heq.symm, heq⟩
  refine isScattered_quadrinomialMap hchar ht hn hJc (midField F E t).one_mem
    (fun w hw heq ↦ ?_) (fun w hw heq ↦ ?_)
  · have h1 := hmem_one (by omega) ⟨w, hw, heq⟩
    rw [skewPowerSet_sub_one_eq hchar ht hn, Set.mem_ofPred_eq, one_pow] at h1; exact hnot1 h1.symm
  · have h1 := hmem_one (by omega) ⟨w, hw, heq⟩
    rcases Nat.even_or_odd t with ht_even | ht_odd
    · rw [skewPowerSet_add_one_even_eq hchar ht hn ht_even, Set.mem_ofPred_eq, one_pow] at h1
      exact hnot1 h1.symm
    · have hmod4 : Nat.card F % 4 = 1 :=
        hcond.elim (fun he ↦ absurd ht_odd (Nat.not_odd_iff_even.mpr he)) id
      rw [skewPowerSet_add_one_odd_eq hchar ht hn ht_odd, Set.mem_ofPred_eq, one_pow,
        Odd.neg_one_pow ⟨Nat.card F / 4, by omega⟩] at h1; exact hnot1 h1.symm

/-- **Remark 2.7, non-scatteredness part** (`main.tex`, lines 490–493): if $t$ is odd and
$q \equiv 3 \pmod{4}$, then $\varphi_{1, \sigma}$ is not scattered. -/
theorem not_isScattered_quadrinomialMap_one_of_odd_mod_four (hchar : ringChar F ≠ 2) {t J : ℕ}
    (ht : 3 ≤ t) (hn : Module.finrank F E = 2 * t)
    (hJc : Nat.Coprime J (2 * t)) (ht_odd : Odd t) (hmod4 : Nat.card F % 4 = 3) :
    ¬ (quadrinomialMap F E t J 1).IsScattered := by
  have ⟨hqo, _⟩ := odd_and_three_le_natCard (F := F) (E := E) hchar
  have hdvd : Nat.card F + 1 ∣ Nat.card F ^ J + 1 :=
    (dvd_and_odd_add_one_div_add_one hqo (odd_of_coprime_two_mul hJc)).1
  have h1_in : (1 : E) ∈ skewPowerSet F E t (Nat.card F + 1) := by
    rw [skewPowerSet_add_one_odd_eq hchar ht hn ht_odd, Set.mem_ofPred_eq, one_pow,
      Even.neg_one_pow ⟨Nat.card F / 4 + 1, by omega⟩]
  obtain ⟨w, hw, _, hw_eq⟩ := (mem_skewPowerSet (F := F) (E := E)).mp h1_in
  exact not_isScattered_quadrinomialMap_of_sigma_add_one_pow hchar ht hn hJc
    ⟨w, hw, by rw [← Nat.mul_div_cancel' hdvd, pow_mul, hw_eq, one_pow]⟩

end Papers.arxiv_2402_14742
