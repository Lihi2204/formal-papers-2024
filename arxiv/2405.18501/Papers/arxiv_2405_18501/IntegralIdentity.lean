module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Arman, Andriy Bondarenko, Fedor
   Nazarov, Andriy Prymak, Danylo Radchenko, "Small volume bodies of constant width",
   arXiv:2405.18501 (v2), https://arxiv.org/abs/2405.18501 (DOI:
   https://doi.org/10.1093/imrn/rnaf020). Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Corner Triangle Integrals and Claim 5

This module formalizes the corner triangle `Real.cornerTriangle` (`T_{α, β}`), its coordinate
scaling under `0 < α` and `0 < β`, and the combinatorial Beta/binomial integral identity from
Claim 5 (`main.tex:306–307, 346–357`) of Arman, Bondarenko, Nazarov, Prymak, and Radchenko,
*Small volume bodies of constant width*.

## Main declarations

- `Real.cornerTriangle`: the planar right triangle
  `T_{α, β} = {(a, b) ∈ ℝ × ℝ : 0 ≤ a ∧ 0 ≤ b ∧ a / α + b / β ≤ 1}`.
- `Real.cornerTriangle_def`, `Real.mem_cornerTriangle`, `Real.isClosed_cornerTriangle`,
  `Real.measurableSet_cornerTriangle`, `Real.isCompact_cornerTriangle`: basic topological and
  measure-theoretic properties of `Real.cornerTriangle`.
- `Real.setIntegral_cornerTriangle_scale`: scaling change of variables
  `∫ x in cornerTriangle α β, x.1 ^ p * x.2 ^ q =`
  `α ^ (p + 1) * β ^ (q + 1) * ∫ x in cornerTriangle 1 1, x.1 ^ p * x.2 ^ q`
  for `0 < α` and `0 < β`.
- `Real.integral_cornerTriangle_one_one_pow`: explicit Fubini/Beta formula
  `∫ x in cornerTriangle 1 1, x.1 ^ p * x.2 ^ q =`
  `((p + 1) * (q + 1) * ((p + q + 2).choose (p + 1)))⁻¹` for all `p q : ℕ`.
- `Real.mul_integral_cornerTriangle_one_one`: Claim 5 (`main.tex:346–357`): for `1 ≤ k` and
  `k < n`, `(k : ℝ) * (n - k : ℝ) * ∫ x in cornerTriangle 1 1,`
  `x.1 ^ (k - 1) * x.2 ^ (n - k - 1) = ((n.choose k : ℝ))⁻¹`.
- `Real.one_one_mem_cornerTriangle_two_two`, `Real.one_one_notMem_cornerTriangle_one_one`:
  domain-authentic membership and non-membership witnesses for `Real.cornerTriangle`.

## Source correspondence

Source: `main.tex`.

- Section 3 (`main.tex:278, 305–307`): `Real.cornerTriangle`,
  `Real.setIntegral_cornerTriangle_scale`.
- Appendix, Claim 5 (`main.tex:346–357`):
  `Real.integral_cornerTriangle_one_one_pow`, `Real.mul_integral_cornerTriangle_one_one`.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2405_18501

namespace Real

/-! ### The Corner Triangle `T_{α, β}` -/

/-- The planar corner triangle `T_{α, β} = {(a, b) ∈ ℝ × ℝ : 0 ≤ a ∧ 0 ≤ b ∧ a / α + b / β ≤ 1}`. -/
def cornerTriangle (α β : ℝ) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 / α + x.2 / β ≤ 1}

/-- Definitional unfolding of `Real.cornerTriangle`. -/
theorem cornerTriangle_def (α β : ℝ) :
    cornerTriangle α β = {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 / α + x.2 / β ≤ 1} :=
  rfl

@[simp, grind =]
theorem mem_cornerTriangle {α β : ℝ} {x : ℝ × ℝ} :
    x ∈ cornerTriangle α β ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 / α + x.2 / β ≤ 1 :=
  Iff.rfl

/-- `Real.cornerTriangle α β` is closed in `ℝ × ℝ`. -/
theorem isClosed_cornerTriangle (α β : ℝ) : IsClosed (cornerTriangle α β) := by
  have h1 : IsClosed {x : ℝ × ℝ | 0 ≤ x.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {x : ℝ × ℝ | 0 ≤ x.2} := isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {x : ℝ × ℝ | x.1 / α + x.2 / β ≤ 1} :=
    isClosed_le ((continuous_fst.div_const α).add (continuous_snd.div_const β)) continuous_const
  exact h1.inter (h2.inter h3)

/-- `Real.cornerTriangle α β` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_cornerTriangle (α β : ℝ) : MeasurableSet (cornerTriangle α β) :=
  (isClosed_cornerTriangle α β).measurableSet

/-- For `0 < α` and `0 < β`, `Real.cornerTriangle α β` is contained in `[0, α] × [0, β]`. -/
theorem cornerTriangle_subset_Icc_prod {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    cornerTriangle α β ⊆ Icc 0 α ×ˢ Icc 0 β := by
  rintro ⟨a, b⟩ ⟨ha, hb, hsum⟩
  have ha_le : a / α ≤ 1 := by linarith [div_nonneg hb hβ.le]
  have hb_le : b / β ≤ 1 := by linarith [div_nonneg ha hα.le]
  exact ⟨⟨ha, (div_le_one hα).mp ha_le⟩, ⟨hb, (div_le_one hβ).mp hb_le⟩⟩

/-- For `0 < α` and `0 < β`, `Real.cornerTriangle α β` is compact in `ℝ × ℝ`. -/
theorem isCompact_cornerTriangle {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsCompact (cornerTriangle α β) :=
  ((isCompact_Icc (a := (0 : ℝ)) (b := α)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := β))).of_isClosed_subset
    (isClosed_cornerTriangle α β) (cornerTriangle_subset_Icc_prod hα hβ)

/-- Characterization of `Real.cornerTriangle 1 1`: `(a, b) ∈ cornerTriangle 1 1` iff
`0 ≤ a`, `0 ≤ b`, and `a + b ≤ 1`. -/
theorem mem_cornerTriangle_one_one {x : ℝ × ℝ} :
    x ∈ cornerTriangle 1 1 ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 := by
  simp [cornerTriangle]

/-- Convexity of `Real.cornerTriangle α β` for all `α β : ℝ`. -/
theorem convex_cornerTriangle (α β : ℝ) : Convex ℝ (cornerTriangle α β) := by
  rw [cornerTriangle_def]
  intro x hx y hy u v hu hv huv
  refine ⟨add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1),
    add_nonneg (mul_nonneg hu hx.2.1) (mul_nonneg hv hy.2.1), ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have hlin : (u * x.1 + v * y.1) / α + (u * x.2 + v * y.2) / β =
      u * (x.1 / α + x.2 / β) + v * (y.1 / α + y.2 / β) := by ring
  rw [hlin]
  have hle : u * (x.1 / α + x.2 / β) + v * (y.1 / α + y.2 / β) ≤ u * 1 + v * 1 :=
    add_le_add (mul_le_mul_of_nonneg_left hx.2.2 hu) (mul_le_mul_of_nonneg_left hy.2.2 hv)
  linarith

/-! ### Integrability, Fubini Reduction, Scaling, and Claim 5 -/

/-- Any polynomial monomial `x ↦ x.1 ^ p * x.2 ^ q` is integrable on `cornerTriangle α β`
for `0 < α` and `0 < β`. -/
theorem integrableOn_pow_mul_pow_cornerTriangle {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p q : ℕ) :
    IntegrableOn (fun x : ℝ × ℝ ↦ x.1 ^ p * x.2 ^ q) (cornerTriangle α β) :=
  ((continuous_fst.pow p).mul (continuous_snd.pow q)).continuousOn.integrableOn_compact
    (isCompact_cornerTriangle hα hβ)

private lemma setIntegral_cornerTriangle_fubini {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : ℝ × ℝ → ℝ) (hf : IntegrableOn f (cornerTriangle α β)) :
    ∫ x in cornerTriangle α β, f x =
      ∫ a in (0 : ℝ)..α, ∫ b in (0 : ℝ)..(β * (1 - a / α)), f (a, b) := by
  have hmeas : MeasurableSet (cornerTriangle α β) := measurableSet_cornerTriangle α β
  have hint : Integrable ((cornerTriangle α β).indicator f) ((volume : Measure ℝ).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hf.integrable_indicator hmeas
  rw [← integral_indicator hmeas, Measure.volume_eq_prod, integral_prod _ hint]
  have hae : (fun a : ℝ ↦ ∫ b : ℝ, (cornerTriangle α β).indicator f (a, b)) =ᵐ[volume]
      (Ioc (0 : ℝ) α).indicator
        (fun a ↦ ∫ b in (0 : ℝ)..(β * (1 - a / α)), f (a, b)) := by
    have ha0_ae : ∀ᵐ a : ℝ ∂volume, a ≠ 0 := by
      rw [ae_iff]
      have hset : {a : ℝ | ¬a ≠ 0} = {0} := by ext x; simp
      rw [hset]
      exact measure_singleton (0 : ℝ)
    filter_upwards [ha0_ae] with a ha0'
    by_cases ha : a ∈ Ioc (0 : ℝ) α
    · have ha_nonneg : 0 ≤ a := ha.1.le
      have ha_le : a ≤ α := ha.2
      have hlen_nonneg : 0 ≤ β * (1 - a / α) :=
        mul_nonneg hβ.le (sub_nonneg.mpr ((div_le_one hα).mpr ha_le))
      rw [indicator_of_mem ha, intervalIntegral.integral_of_le hlen_nonneg,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [ha0_ae] with b hb0'
      by_cases hb : b ∈ Ioc (0 : ℝ) (β * (1 - a / α))
      · have hmem : (a, b) ∈ cornerTriangle α β := by
          refine ⟨ha_nonneg, hb.1.le, ?_⟩
          have hb_div : b / β ≤ 1 - a / α := (div_le_iff₀ hβ).mpr (by linarith [hb.2])
          linarith
        rw [indicator_of_mem hmem, indicator_of_mem hb]
      · have hnot : (a, b) ∉ cornerTriangle α β := by
          rintro ⟨_, hb_nonneg, hsum⟩
          apply hb
          refine ⟨lt_of_le_of_ne hb_nonneg (Ne.symm hb0'), ?_⟩
          have hdiv : b / β ≤ 1 - a / α := by linarith
          calc b = (b / β) * β := by field_simp [hβ.ne']
            _ ≤ (1 - a / α) * β := mul_le_mul_of_nonneg_right hdiv hβ.le
            _ = β * (1 - a / α) := mul_comm _ _
        rw [indicator_of_notMem hnot, indicator_of_notMem hb]
    · rw [indicator_of_notMem ha]
      have hzero : ∀ b : ℝ, (cornerTriangle α β).indicator f (a, b) = 0 := by
        intro b
        apply indicator_of_notMem
        rintro ⟨ha_nonneg, hb_nonneg, hsum⟩
        apply ha
        refine ⟨lt_of_le_of_ne ha_nonneg (Ne.symm ha0'), ?_⟩
        have hdiv : a / α ≤ 1 := by linarith [div_nonneg hb_nonneg hβ.le]
        exact (div_le_one hα).mp hdiv
      simp_rw [hzero, integral_zero]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le hα.le]

/-- Fubini/Beta evaluation of the monomial integral on `cornerTriangle α β` for `0 < α` and
`0 < β`. -/
private lemma setIntegral_cornerTriangle_pow_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p q : ℕ) :
    ∫ x in cornerTriangle α β, x.1 ^ p * x.2 ^ q =
      α ^ (p + 1) * β ^ (q + 1) * ((q + 1 : ℝ)⁻¹ * ProbabilityTheory.beta (p + 1) (q + 2)) := by
  rw [setIntegral_cornerTriangle_fubini hα hβ _ (integrableOn_pow_mul_pow_cornerTriangle hα hβ p q)]
  have hinner (a : ℝ) (_ : a ∈ Set.uIcc 0 α) :
      ∫ b in (0 : ℝ)..(β * (1 - a / α)), a ^ p * b ^ q =
        (β ^ (q + 1) / (q + 1 : ℝ)) * (a ^ p * (1 - a / α) ^ (q + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero q), sub_zero,
      mul_pow]
    ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul]
  have hsub : ∫ a in (0 : ℝ)..α, a ^ p * (1 - a / α) ^ (q + 1) =
      α * ∫ t in (0 : ℝ)..1, (α * t) ^ p * (1 - t) ^ (q + 1) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun a : ℝ ↦ a ^ p * (1 - a / α) ^ (q + 1)) (a := 0) (b := 1) (c := α) hα.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hsimp : (fun t : ℝ ↦ (α * t) ^ p * (1 - α * t / α) ^ (q + 1)) =
        (fun t : ℝ ↦ (α * t) ^ p * (1 - t) ^ (q + 1)) := by
      ext t
      have hdiv : α * t / α = t := by field_simp [hα.ne']
      rw [hdiv]
    rw [hsimp] at hcomp
    calc ∫ a in (0 : ℝ)..α, a ^ p * (1 - a / α) ^ (q + 1)
        = α * (α⁻¹ * ∫ a in (0 : ℝ)..α, a ^ p * (1 - a / α) ^ (q + 1)) := by
          field_simp [hα.ne']
      _ = α * ∫ t in (0 : ℝ)..1, (α * t) ^ p * (1 - t) ^ (q + 1) := by rw [hcomp]
  rw [hsub]
  have hpull : ∫ t in (0 : ℝ)..1, (α * t) ^ p * (1 - t) ^ (q + 1) =
      α ^ p * ∫ t in (0 : ℝ)..1, t ^ p * (1 - t) ^ (q + 1) := by
    have hfun : (fun t : ℝ ↦ (α * t) ^ p * (1 - t) ^ (q + 1)) =
        (fun t : ℝ ↦ α ^ p * (t ^ p * (1 - t) ^ (q + 1))) := by
      ext t
      rw [mul_pow, mul_assoc]
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hpull]
  have hbeta : ∫ t in (0 : ℝ)..1, t ^ p * (1 - t) ^ (q + 1) =
      ProbabilityTheory.beta (p + 1) (q + 2) := by
    have hr := TauCeti.integral_rpow_mul_one_sub_rpow
      (a := (p + 1 : ℝ)) (b := (q + 2 : ℝ)) (by positivity) (by positivity)
    have hcongr : (fun t : ℝ ↦ t ^ ((p + 1 : ℝ) - 1) * (1 - t) ^ ((q + 2 : ℝ) - 1)) =
        (fun t : ℝ ↦ t ^ p * (1 - t) ^ (q + 1)) := by
      ext t
      have hp1 : ((p + 1 : ℝ) - 1) = (p : ℕ) := by ring
      have hq1 : ((q + 2 : ℝ) - 1) = ((q + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hp1, hq1, Real.rpow_natCast, Real.rpow_natCast]
    rw [hcongr] at hr
    exact hr
  rw [hbeta, pow_succ α p]
  ring

/-- **Scaling on `Real.cornerTriangle` (`main.tex:306`)**: for `0 < α` and `0 < β`,
`∫ x in cornerTriangle α β, x.1 ^ p * x.2 ^ q =`
`α ^ (p + 1) * β ^ (q + 1) * ∫ x in cornerTriangle 1 1, x.1 ^ p * x.2 ^ q`. -/
theorem setIntegral_cornerTriangle_scale {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p q : ℕ) :
    ∫ x in cornerTriangle α β, x.1 ^ p * x.2 ^ q =
      α ^ (p + 1) * β ^ (q + 1) * ∫ x in cornerTriangle 1 1, x.1 ^ p * x.2 ^ q := by
  rw [setIntegral_cornerTriangle_pow_eq hα hβ p q,
    setIntegral_cornerTriangle_pow_eq one_pos one_pos p q, one_pow, one_pow, mul_one, one_mul]

/-- Helper binomial/Gamma evaluation of `ProbabilityTheory.beta (p + 1) (q + 2)`. -/
private lemma beta_nat_add_one_add_two (p q : ℕ) :
    ProbabilityTheory.beta (p + 1) (q + 2) =
      ((p + 1 : ℝ) * ((p + q + 2).choose (p + 1) : ℝ))⁻¹ := by
  rw [ProbabilityTheory.beta]
  have hsum : (p + 1 : ℝ) + (q + 2 : ℝ) = ((p + q + 2 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  rw [hsum]
  have hgam_p : Real.Gamma (p + 1 : ℝ) = (Nat.factorial p : ℝ) := by
    simpa using Real.Gamma_nat_eq_factorial p
  have hgam_q : Real.Gamma (q + 2 : ℝ) = (Nat.factorial (q + 1) : ℝ) := by
    have hq1 : (q + 2 : ℝ) = ((q + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hq1]
    exact Real.Gamma_nat_eq_factorial (q + 1)
  have hgam_sum : Real.Gamma (((p + q + 2 : ℕ) : ℝ) + 1) = (Nat.factorial (p + q + 2) : ℝ) :=
    Real.Gamma_nat_eq_factorial (p + q + 2)
  rw [hgam_p, hgam_q, hgam_sum]
  have hchoose : (p + q + 2).choose (p + 1) * Nat.factorial (p + 1) * Nat.factorial (q + 1) =
      Nat.factorial (p + q + 2) := by
    have hle : p + 1 ≤ p + q + 2 := by omega
    have hsub : p + q + 2 - (p + 1) = q + 1 := by omega
    have hmul := Nat.choose_mul_factorial_mul_factorial hle
    rwa [hsub] at hmul
  have hchooseR : ((p + q + 2).choose (p + 1) : ℝ) * ((p + 1 : ℝ) * (Nat.factorial p : ℝ)) *
      (Nat.factorial (q + 1) : ℝ) = (Nat.factorial (p + q + 2) : ℝ) := by
    have hp_fac : (Nat.factorial (p + 1) : ℝ) = (p + 1 : ℝ) * (Nat.factorial p : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [← hp_fac]
    exact_mod_cast hchoose
  have hp_pos : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hq_pos : (Nat.factorial (q + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + 1))
  have hc_pos : ((p + q + 2).choose (p + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hp1_pos : (p + 1 : ℝ) ≠ 0 := by positivity
  rw [← hchooseR]
  field_simp [hp_pos, hq_pos, hc_pos, hp1_pos]

/-- Explicit value of the monomial integral on the standard unit corner triangle
`cornerTriangle 1 1`:
`∫ x in cornerTriangle 1 1, x.1 ^ p * x.2 ^ q =`
`(((p + 1 : ℝ) * (q + 1 : ℝ)) * ((p + q + 2).choose (p + 1) : ℝ))⁻¹`. -/
theorem integral_cornerTriangle_one_one_pow (p q : ℕ) :
    ∫ x in cornerTriangle 1 1, x.1 ^ p * x.2 ^ q =
      (((p + 1 : ℝ) * (q + 1 : ℝ)) * ((p + q + 2).choose (p + 1) : ℝ))⁻¹ := by
  rw [setIntegral_cornerTriangle_pow_eq one_pos one_pos p q, one_pow, one_pow, mul_one, one_mul,
    beta_nat_add_one_add_two]
  have hp1 : (p + 1 : ℝ) ≠ 0 := by positivity
  have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
  have hc : ((p + q + 2).choose (p + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [hp1, hq1, hc]

/-- **Claim 5 (`main.tex:346–357`)**: for every `n : ℕ` and `k : ℕ` with
`1 ≤ k` and `k < n`,
`(k : ℝ) * (n - k : ℝ) * ∫ x in cornerTriangle 1 1, x.1 ^ (k - 1) * x.2 ^ (n - k - 1) =`
`((n.choose k : ℝ))⁻¹`. -/
theorem mul_integral_cornerTriangle_one_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (k : ℝ) * (n - k : ℝ) *
        ∫ x in cornerTriangle 1 1, x.1 ^ (k - 1) * x.2 ^ (n - k - 1) =
      ((n.choose k : ℝ))⁻¹ := by
  rw [integral_cornerTriangle_one_one_pow (k - 1) (n - k - 1)]
  have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : k - 1 + 1 = k := by omega
    exact_mod_cast this
  have hnk_cast : ((n - k - 1 : ℕ) : ℝ) + 1 = (n - k : ℝ) := by
    have : n - k - 1 + 1 = n - k := by omega
    rw [← Nat.cast_sub (le_of_lt hkn)]
    exact_mod_cast this
  have hsum_cast : (k - 1) + (n - k - 1) + 2 = n := by omega
  have hchoose_cast : (k - 1) + 1 = k := by omega
  rw [hk_cast, hnk_cast, hsum_cast, hchoose_cast]
  have hk_pos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk_pos : (n - k : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hkn.ne')
  have hc_pos : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn.le).ne'
  field_simp [hk_pos, hnk_pos, hc_pos]

/-! ### Concrete Witnesses -/

/-- Positive `[Nontrivial]` witness: `(1, 1) ∈ cornerTriangle 2 2`. -/
theorem one_one_mem_cornerTriangle_two_two :
    ((1 : ℝ), (1 : ℝ)) ∈ cornerTriangle 2 2 := by
  rw [mem_cornerTriangle]
  norm_num

/-- Negative `[Nontrivial]` witness: `(1, 1) ∉ cornerTriangle 1 1`. -/
theorem one_one_notMem_cornerTriangle_one_one :
    ((1 : ℝ), (1 : ℝ)) ∉ cornerTriangle 1 1 := by
  rw [mem_cornerTriangle]
  norm_num

/-- Active Claim 5 concrete witness (`n = 2, k = 1`):
`∫ x in cornerTriangle 1 1, x.1 ^ 0 * x.2 ^ 0 = 1 / 2`. -/
theorem integral_cornerTriangle_one_one_two_one :
    ∫ x in cornerTriangle 1 1, x.1 ^ (1 - 1) * x.2 ^ (2 - 1 - 1) = (2 : ℝ)⁻¹ := by
  have h := mul_integral_cornerTriangle_one_one (n := 2) (k := 1) le_rfl (by omega)
  simpa only [Nat.cast_one, Nat.cast_ofNat, Nat.choose_one_right, one_mul,
    show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using h

end Real

end Papers.arxiv_2405_18501
