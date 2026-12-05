module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.SharpBurkholder.Inequality
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2401_09583.FutureLevelStabilization
public import Papers.arxiv_2401_09583.RomegaDefs

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Random Block Vectors, Variance Estimates, and Inductive Sign Choice on `R_ω^{p,0}`

This module formalizes Notation `\label{Random Variables}` and Lemmas `\label{lem1}`, and
`\label{lem 4}` of `arXiv:2401.09583`
(`R_omega_p.tex:815-1023`):

- the random block vector `b_{B,M}(θ) = ∑_{K ∈ B} θ_K h_K^M` (`romegaRandBlockFun`,
  `romegaRandBlockLp`, `romegaRandBlockZero`), its three-valuedness, and its `L^r` norm
  `|⋃ B|^{1/r}` (`norm_romegaRandBlockLp`),
- the three random variables `Y_{B,M,f}`, `W_{B,M,x}`, and `Z_{B,M,T}` on `SignCube B`
  (`randVarY`, `randVarW`, `randVarZ`),
- expectation and variance bounds for `Y_{B,M,f}`, `W_{B,M,x}`, and `Z_{B,M,T}`
  (`signExpect_randVarY`, `signVariance_randVarY_le`, `signExpect_randVarW`,
  `signVariance_randVarW_le`, `signExpect_randVarZ`, `signVariance_randVarZ_le`),
- the Hahn–Banach / `L^q` dual representative `romegaAdjoint` and the Chebyshev / union-bound
  inductive sign selection lemma (`exists_signCube_small_of_log_lt`).

## Source correspondence

Formalizes Notation `\label{Random Variables}` (`R_omega_p.tex:815-831`), Lemma `\label{lem1}`
(`R_omega_p.tex:835-873`), Lemma `\label{lem2}` (`R_omega_p.tex:875-885`), Lemma `\label{lem 3}`
(`R_omega_p.tex:887-952`), and Lemma `\label{lem 4}` (`R_omega_p.tex:954-1023`) of
`arXiv:2401.09583`.

## Formalization Notes

In Notation `\label{Random Variables}` (`R_omega_p.tex:815`), Lemma `\label{lem 3}`
(`R_omega_p.tex:887`), and Lemma `\label{lem 4}` (`R_omega_p.tex:954`), the source writes
`M ≥ N` for `B ⊆ 𝒟^N`. Because `R_ω^{p,0}` is spanned by `h_K^M` with `(M, K) ∈ 𝒟_ω`
(`K ∈ 𝒟_{M-1}`, i.e. `K.level ≤ M - 1`), when `M = N` the vectors `h_K^M` (`K ∈ 𝒟^N`) lie
outside `R_ω^{p,0}` (verified in `romegaHaarLp_notMem_romegaZeroSubspace_of_eq` for `M = N = 1`).
In Theorem `\label{thm1}` (`R_omega_p.tex:1058, 1080`), these results are always applied with
`N < M` (`N ≤ M - 1`), which we require in `romegaRandBlockZero`, `randVarZ`, and Lemma
`\label{lem 4}`. Also in Lemma `\label{lem 4}` (`R_omega_p.tex:991-998`), the bad events use
non-strict inequalities `≥ η` / `≥ η_{(m,J)}` so that avoidance yields strict `< η` / `< η_{(m,J)}`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti.unitInterval
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2401_09583.BRS

/-! ### Part 1: Private `L^p`, Rademacher, and exponent helpers -/

private theorem coeFn_finsetSum_smul {r : ℝ≥0∞} {ι : Type*} [Countable ι]
    (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ r (volume : Measure unitInterval))
    {g : ι → unitInterval → ℝ} (hg : ∀ i, (f i : unitInterval → ℝ) =ᵐ[volume] g i) :
    ((∑ i ∈ s, c i • f i : Lp ℝ r (volume : Measure unitInterval)) : unitInterval → ℝ)
      =ᵐ[volume] fun t ↦ ∑ i ∈ s, c i * g i t := by
  filter_upwards [Lp.coeFn_finsetSum s fun i ↦ c i • f i,
    ae_all_iff.mpr fun i ↦ Lp.coeFn_smul (c i) (f i), ae_all_iff.mpr hg] with t h1 h2 h3
  rw [h1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h2 i, Pi.smul_apply, smul_eq_mul, h3 i]

private theorem lpDualPairing_sum_right {p q : ℝ≥0∞} [p.HolderConjugate q] {ι : Type*}
    (s : Finset ι) (g : Lp ℝ q (volume : Measure unitInterval))
    (c : ι → ℝ) (f : ι → Lp ℝ p (volume : Measure unitInterval)) :
    lpDualPairing g (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * lpDualPairing g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lpDualPairing_add_right,
      lpDualPairing_smul_right, ih]

private theorem lpDualPairing_sum_left {p q : ℝ≥0∞} [p.HolderConjugate q] {ι : Type*}
    (s : Finset ι) (c : ι → ℝ)
    (g : ι → Lp ℝ q (volume : Measure unitInterval))
    (f : Lp ℝ p (volume : Measure unitInterval)) :
    lpDualPairing (∑ i ∈ s, c i • g i) f = ∑ i ∈ s, c i * lpDualPairing (g i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lpDualPairing_add_left,
      lpDualPairing_smul_left, ih]

private theorem signExpect_const {B : Finset DyadicIdx} (c : ℝ) :
    signExpect (fun _ : SignCube B ↦ c) = c := by
  rw [signExpect_eq_inv_card_mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

private theorem signExpect_sum {B : Finset DyadicIdx} {ι : Type*}
    (s : Finset ι) (f : ι → SignCube B → ℝ) :
    signExpect (fun θ ↦ ∑ i ∈ s, f i θ) = ∑ i ∈ s, signExpect (f i) := by
  simp only [signExpect_eq_inv_card_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]

private theorem signExpect_const_mul {B : Finset DyadicIdx} (c : ℝ) (f : SignCube B → ℝ) :
    signExpect (fun θ ↦ c * f θ) = c * signExpect f := by
  simp only [signExpect_eq_inv_card_mul_sum, ← Finset.mul_sum]
  ring

private theorem signExpect_eq_zero_of_flip {B : Finset DyadicIdx} (K : B) (g : SignCube B → ℝ)
    (hflip : ∀ θ : SignCube B, g (Function.update θ K (!θ K)) = -g θ) : signExpect g = 0 := by
  let flip : SignCube B → SignCube B := fun θ ↦ Function.update θ K (!θ K)
  have hinv : Function.Involutive flip := fun θ ↦ by
    funext J; by_cases h : J = K
    · subst h; simp [flip]
    · simp [flip, h]
  have hsum : ∑ θ : SignCube B, g θ = ∑ θ : SignCube B, g (flip θ) :=
    (Fintype.sum_equiv hinv.toPerm _ _ fun _ ↦ rfl).symm
  have hneg : ∑ θ : SignCube B, g (flip θ) = -(∑ θ : SignCube B, g θ) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun θ _ ↦ hflip θ
  rw [signExpect_eq_inv_card_mul_sum, (by linarith : ∑ θ : SignCube B, g θ = 0), mul_zero]

private theorem signExpect_radSign_four {B : Finset DyadicIdx} {K₁ L₁ K₂ L₂ : B}
    (h1 : K₁ ≠ L₁) (h2 : K₂ ≠ L₂) :
    signExpect (fun θ : SignCube B ↦
      radSign (θ K₁) * radSign (θ L₁) * (radSign (θ K₂) * radSign (θ L₂))) =
      if (K₁ = K₂ ∧ L₁ = L₂) ∨ (K₁ = L₂ ∧ L₁ = K₂) then 1 else 0 := by
  by_cases hK1 : K₁ ≠ K₂ ∧ K₁ ≠ L₂
  · rw [ite_eq_right (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> tauto)]
    refine signExpect_eq_zero_of_flip K₁ _ fun θ ↦ ?_
    simp only [Function.update_self, radSign_not,
      Function.update_of_ne h1.symm, Function.update_of_ne hK1.1.symm,
      Function.update_of_ne hK1.2.symm]
    ring
  · push Not at hK1
    by_cases hL1 : L₁ ≠ K₂ ∧ L₁ ≠ L₂
    · rw [ite_eq_right (by rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> tauto)]
      refine signExpect_eq_zero_of_flip L₁ _ fun θ ↦ ?_
      simp only [Function.update_self, radSign_not,
        Function.update_of_ne h1, Function.update_of_ne hL1.1.symm,
        Function.update_of_ne hL1.2.symm]
      ring
    · push Not at hL1
      have hcase : (K₁ = K₂ ∧ L₁ = L₂) ∨ (K₁ = L₂ ∧ L₁ = K₂) := by
        by_cases hK12 : K₁ = K₂
        · exact Or.inl ⟨hK12, hL1 (hK12 ▸ h1.symm)⟩
        · have hK1L2 : K₁ = L₂ := hK1 hK12
          refine Or.inr ⟨hK1L2, ?_⟩
          by_contra hL1K2
          exact h1 (hK1L2.trans (hL1 hL1K2).symm)
      rw [ite_eq_left hcase]
      have hconst : (fun θ : SignCube B ↦
          radSign (θ K₁) * radSign (θ L₁) * (radSign (θ K₂) * radSign (θ L₂))) = fun _ ↦ 1 := by
        funext θ
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · calc radSign (θ K₁) * radSign (θ L₁) * (radSign (θ K₁) * radSign (θ L₁))
              = radSign (θ K₁) ^ 2 * radSign (θ L₁) ^ 2 := by ring
            _ = 1 := by rw [radSign_sq, radSign_sq, mul_one]
        · calc radSign (θ K₁) * radSign (θ L₁) * (radSign (θ L₁) * radSign (θ K₁))
              = radSign (θ K₁) ^ 2 * radSign (θ L₁) ^ 2 := by ring
            _ = 1 := by rw [radSign_sq, radSign_sq, mul_one]
      rw [hconst, signExpect_const]

private theorem mul_rpow_self_nonneg {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    x * x ^ s = x ^ (s + 1) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · calc x * x ^ s = x ^ (1 : ℝ) * x ^ s := by rw [Real.rpow_one]
      _ = x ^ (1 + s) := (Real.rpow_add hpos 1 s).symm
      _ = x ^ (s + 1) := by ring_nf

private theorem two_zpow_neg_eq_rpow (N : ℕ) :
    (2 : ℝ) ^ (-(N : ℤ)) = (2 : ℝ) ^ (-(N : ℝ)) := by
  rw [← Real.rpow_intCast]; norm_cast

private theorem two_rpow_neg_div_le_of_le {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (h : p₁ ≤ p₂) (N : ℕ) :
    (2 : ℝ) ^ (-(N : ℝ) / p₁) ≤ (2 : ℝ) ^ (-(N : ℝ) / p₂) := by
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h1 : (N : ℝ) / p₂ ≤ (N : ℝ) / p₁ := div_le_div_of_nonneg_left (Nat.cast_nonneg N) hp₁ h
  rw [neg_div, neg_div]
  linarith

private lemma conjExponent_setup {p₀ : ℝ} (hp₀ : 1 < p₀) :
    0 < p₀ ∧
    0 < p₀ / (p₀ - 1) ∧
    p₀.HolderConjugate (p₀ / (p₀ - 1)) ∧
    (ENNReal.ofReal p₀).HolderConjugate (ENNReal.ofReal (p₀ / (p₀ - 1))) ∧
    (1 : ℝ≥0∞) < ENNReal.ofReal p₀ ∧
    1 ≤ ENNReal.ofReal (p₀ / (p₀ - 1)) ∧
    (ENNReal.ofReal p₀).toReal = p₀ ∧
    (ENNReal.ofReal (p₀ / (p₀ - 1))).toReal = p₀ / (p₀ - 1) := by
  have hp0 : 0 < p₀ := by linarith
  have hpm1 : 0 < p₀ - 1 := by linarith
  have hq0 : 0 < p₀ / (p₀ - 1) := div_pos hp0 hpm1
  have hpq_real : p₀.HolderConjugate (p₀ / (p₀ - 1)) := Real.HolderConjugate.conjExponent hp₀
  refine ⟨hp0, hq0, hpq_real, hpq_real.ennrealOfReal, ?_, ?_,
    ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hq0.le⟩
  · rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp₀
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hpm1).2 (by linarith))

/-! ### Part 2: Random block vectors `b_{B,M}(θ)` and their `L^r` norm -/

/-- Pointwise evaluation of the random block vector `b_{B,M}(θ) = ∑_{K ∈ B} θ_K h_K^M`. -/
def romegaRandBlockFun (B : Finset DyadicIdx) (M : ℕ) (θ : SignCube B) (t : unitInterval) : ℝ :=
  ∑ K ∈ B.attach, radSign (θ K) * romegaHaarFun M K.1 t

/-- Definitional unfolding of `romegaRandBlockFun`. -/
theorem romegaRandBlockFun_def (B : Finset DyadicIdx) (M : ℕ) (θ : SignCube B) :
    romegaRandBlockFun B M θ = fun t ↦ ∑ K ∈ B.attach, radSign (θ K) * romegaHaarFun M K.1 t :=
  (rfl)

@[simp]
theorem romegaRandBlockFun_apply (B : Finset DyadicIdx) (M : ℕ) (θ : SignCube B)
    (t : unitInterval) :
    romegaRandBlockFun B M θ t = ∑ K ∈ B.attach, radSign (θ K) * romegaHaarFun M K.1 t :=
  (rfl)

/-- `romegaRandBlockFun B M θ` is Borel measurable. -/
theorem measurable_romegaRandBlockFun (B : Finset DyadicIdx) (M : ℕ) (θ : SignCube B) :
    Measurable (romegaRandBlockFun B M θ) := by
  rw [romegaRandBlockFun_def]
  exact Finset.measurable_sum _ fun K _ ↦ measurable_const.mul (measurable_romegaHaarFun M K.1)

/-- For `B ⊆ 𝒟^N`, `b_{B,M}(θ)` takes values in `{-1, 0, 1}` everywhere on `[0, 1]`. -/
theorem romegaRandBlockFun_mem_threeValued {N : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel N) (M : ℕ) (θ : SignCube B) (t : unitInterval) :
    romegaRandBlockFun B M θ t ∈ ({-1, 0, 1} : Set ℝ) := by
  rw [romegaRandBlockFun_apply]
  by_cases hex : ∃ K : B, romegaSeqMap t M ∈ K.1.toSet
  · obtain ⟨K, htK⟩ := hex
    rw [Finset.sum_eq_single K]
    · rcases romegaHaarFun_mem_threeValued M K.1 t with h | h | h
      · rw [h]; cases θ K <;> simp
      · exfalso
        rcases K.1.toSet_eq_union.subset htK with hl | hr
        · have := K.1.haarFun_eq_one_of_mem_left hl; rw [romegaHaarFun_apply] at h; linarith
        · have := K.1.haarFun_eq_neg_one_of_mem_right hr; rw [romegaHaarFun_apply] at h; linarith
      · rw [Set.mem_singleton_iff.1 h]; cases θ K <;> simp
    · intro K' _ hne
      have hdisj := DyadicIdx.disjoint_toSet_of_level_eq
        ((mem_dyadicLevel.1 (hB K.2)).trans (mem_dyadicLevel.1 (hB K'.2)).symm)
        (fun h ↦ hne (Subtype.ext h.symm))
      rw [romegaHaarFun_apply, DyadicIdx.haarFun_eq_zero_of_notMem (Set.disjoint_left.1 hdisj htK),
        mul_zero]
    · intro h; exact absurd (Finset.mem_attach B K) h
  · push Not at hex
    rw [Finset.sum_eq_zero fun K _ ↦ by
      rw [romegaHaarFun_apply, DyadicIdx.haarFun_eq_zero_of_notMem (hex K), mul_zero]]
    simp

/-- For `B ⊆ 𝒟^N`, `|b_{B,M}(θ)(t)| = ∑_{K ∈ B} χ_K(romegaSeqMap t M)`. -/
theorem abs_romegaRandBlockFun_eq_sum {N : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel N) (M : ℕ) (θ : SignCube B) (t : unitInterval) :
    |romegaRandBlockFun B M θ t| =
      ∑ K ∈ B.attach, K.1.toSet.indicator (1 : unitInterval → ℝ) (romegaSeqMap t M) := by
  rw [romegaRandBlockFun_apply]
  by_cases hex : ∃ K : B, romegaSeqMap t M ∈ K.1.toSet
  · obtain ⟨K, htK⟩ := hex
    have hdisj : ∀ K' ∈ B.attach, K' ≠ K → romegaSeqMap t M ∉ K'.1.toSet := fun K' _ hne ↦
      Set.disjoint_left.1 (DyadicIdx.disjoint_toSet_of_level_eq
        ((mem_dyadicLevel.1 (hB K.2)).trans (mem_dyadicLevel.1 (hB K'.2)).symm)
        (fun h ↦ hne (Subtype.ext h.symm))) htK
    rw [Finset.sum_eq_single K (fun K' hK' hne ↦ by
          rw [romegaHaarFun_apply, DyadicIdx.haarFun_eq_zero_of_notMem (hdisj K' hK' hne),
            mul_zero]) (fun h ↦ absurd (Finset.mem_attach B K) h),
      Finset.sum_eq_single K (fun K' hK' hne ↦ Set.indicator_of_notMem (hdisj K' hK' hne) _)
        (fun h ↦ absurd (Finset.mem_attach B K) h),
      abs_mul, romegaHaarFun_apply, DyadicIdx.abs_haarFun]
    have hrad : |radSign (θ K)| = 1 := by cases θ K <;> simp
    rw [hrad, one_mul]
  · push Not at hex
    rw [Finset.sum_eq_zero fun K _ ↦ by
          rw [romegaHaarFun_apply, DyadicIdx.haarFun_eq_zero_of_notMem (hex K), mul_zero],
      abs_zero, Finset.sum_eq_zero fun K _ ↦ Set.indicator_of_notMem (hex K) _]

/-- For `B ⊆ 𝒟^N`, `|b_{B,M}(θ)(t)| = χ_{⋃ B}(romegaSeqMap t M)`. -/
theorem abs_romegaRandBlockFun {N : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel N) (M : ℕ) (θ : SignCube B) (t : unitInterval) :
    |romegaRandBlockFun B M θ t| =
      (⋃ K ∈ B, K.toSet).indicator (1 : unitInterval → ℝ) (romegaSeqMap t M) := by
  rw [abs_romegaRandBlockFun_eq_sum hB M θ t]
  by_cases hex : ∃ K : B, romegaSeqMap t M ∈ K.1.toSet
  · obtain ⟨K, htK⟩ := hex
    have hmem : romegaSeqMap t M ∈ ⋃ K' ∈ B, K'.toSet :=
      Set.mem_biUnion K.2 htK
    rw [Set.indicator_of_mem hmem, Pi.one_apply, Finset.sum_eq_single K]
    · exact Set.indicator_of_mem htK _
    · intro K' _ hne
      have hdisj := DyadicIdx.disjoint_toSet_of_level_eq
        ((mem_dyadicLevel.1 (hB K.2)).trans (mem_dyadicLevel.1 (hB K'.2)).symm)
        (fun h ↦ hne (Subtype.ext h.symm))
      exact Set.indicator_of_notMem (Set.disjoint_left.1 hdisj htK) _
    · intro h; exact absurd (Finset.mem_attach B K) h
  · push Not at hex
    have hnmem : romegaSeqMap t M ∉ ⋃ K ∈ B, K.toSet := by
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact fun K hKB ↦ hex ⟨K, hKB⟩
    rw [Set.indicator_of_notMem hnmem,
      Finset.sum_eq_zero fun K _ ↦ Set.indicator_of_notMem (hex K) _]

/-- The random block vector `b_{B,M}(θ)` as an element of `L^r([0, 1])`. -/
def romegaRandBlockLp (r : ℝ≥0∞) (B : Finset DyadicIdx) (M : ℕ) (θ : SignCube B) :
    Lp ℝ r (volume : Measure unitInterval) :=
  ∑ K ∈ B.attach, radSign (θ K) • romegaHaarLp r M K.1

/-- Definitional unfolding of `romegaRandBlockLp`. -/
theorem romegaRandBlockLp_def (r : ℝ≥0∞) (B : Finset DyadicIdx) (M : ℕ) (θ : SignCube B) :
    romegaRandBlockLp r B M θ = ∑ K ∈ B.attach, radSign (θ K) • romegaHaarLp r M K.1 :=
  (rfl)

/-- Almost-everywhere representative of `romegaRandBlockLp r B M θ`. -/
theorem coeFn_romegaRandBlockLp (r : ℝ≥0∞) (B : Finset DyadicIdx) (M : ℕ) (θ : SignCube B) :
    (romegaRandBlockLp r B M θ : unitInterval → ℝ) =ᵐ[volume] romegaRandBlockFun B M θ := by
  rw [romegaRandBlockLp_def]
  exact coeFn_finsetSum_smul B.attach (fun K ↦ radSign (θ K))
    (fun K ↦ romegaHaarLp r M K.1) (fun K ↦ coeFn_romegaHaarLp r M K.1)

/-- For `B ⊆ 𝒟^N`, `∑_{K ∈ B} |K| = B.card * 2^{-N}`. -/
theorem sum_measure_eq_card_mul {N : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N) :
    ∑ K ∈ B, K.measure = (B.card : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) := by
  calc ∑ K ∈ B, K.measure
      = ∑ _K ∈ B, (2 : ℝ) ^ (-(N : ℤ)) := Finset.sum_congr rfl fun K hK ↦ by
        rw [DyadicIdx.measure_def, mem_dyadicLevel.1 (hB hK)]
    _ = (B.card : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Exact `L^r` norm `‖b_{B,M}(θ)‖_r = (∑_{K ∈ B} |K|)^{1/r}` for `1 ≤ r < ∞` and `B ⊆ 𝒟^N`. -/
theorem norm_romegaRandBlockLp {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r ≠ ∞)
    {N : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N) (M : ℕ) (θ : SignCube B) :
    ‖romegaRandBlockLp r B M θ‖ = (∑ K ∈ B, K.measure) ^ (1 / r.toReal) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_romegaRandBlockLp r B M θ),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr
      (measurable_romegaRandBlockFun B M θ).aestronglyMeasurable,
    ← ENNReal.toReal_rpow]
  congr 1
  have hpt : ∀ t : unitInterval,
      ‖romegaRandBlockFun B M θ t‖ₑ ^ r.toReal =
        ∑ K ∈ B.attach,
          ((fun s : unitInterval ↦ romegaSeqMap s M) ⁻¹' K.1.toSet).indicator
            (1 : unitInterval → ℝ≥0∞) t := fun t ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
    have hrpow : |romegaRandBlockFun B M θ t| ^ r.toReal = |romegaRandBlockFun B M θ t| := by
      rcases romegaRandBlockFun_mem_threeValued hB M θ t with h | h | h
      · rw [h]; simp
      · rw [h]; simp [Real.zero_rpow hr_pos.ne']
      · rw [Set.mem_singleton_iff.1 h]; simp
    rw [hrpow, abs_romegaRandBlockFun_eq_sum hB M θ t,
      ENNReal.ofReal_sum_of_nonneg
        (f := fun K : B ↦ K.1.toSet.indicator (1 : unitInterval → ℝ) (romegaSeqMap t M))
        fun K _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases ht : romegaSeqMap t M ∈ K.1.toSet
    · simp [ht]
    · simp [ht]
  have hlint_sum : ∀ (s : Finset B) (f : B → unitInterval → ℝ≥0∞),
      (∀ K ∈ s, Measurable (f K)) →
      ∫⁻ t, ∑ K ∈ s, f K t ∂volume = ∑ K ∈ s, ∫⁻ t, f K t ∂volume := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih fun K hK ↦ hf K (Finset.mem_insert_of_mem hK)]
  have hlint : ∫⁻ t, ‖romegaRandBlockFun B M θ t‖ₑ ^ r.toReal ∂volume =
      ENNReal.ofReal (∑ K ∈ B, K.measure) := by
    simp_rw [hpt]
    rw [hlint_sum B.attach
      (fun K ↦ ((fun s : unitInterval ↦ romegaSeqMap s M) ⁻¹' K.1.toSet).indicator
        (1 : unitInterval → ℝ≥0∞))
      fun K _ ↦ measurable_const.indicator
        (((measurable_pi_apply M).comp measurable_romegaSeqMap) K.1.measurableSet_toSet),
      ENNReal.ofReal_sum_of_nonneg fun K _ ↦ K.measure_pos.le,
      ← Finset.sum_attach B fun K ↦ ENNReal.ofReal K.measure]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hm : MeasurableSet ((fun s : unitInterval ↦ romegaSeqMap s M) ⁻¹' K.1.toSet) :=
      ((measurable_pi_apply M).comp measurable_romegaSeqMap) K.1.measurableSet_toSet
    rw [lintegral_indicator_one hm,
      (measurePreserving_romegaCoord M).measure_preimage K.1.measurableSet_toSet.nullMeasurableSet,
      K.1.volume_toSet]
  rw [hlint, ENNReal.toReal_ofReal (Finset.sum_nonneg fun K _ ↦ K.measure_pos.le)]

private theorem norm_sum_romegaHaarLp_le {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r ≠ ∞)
    {N : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N) (M : ℕ) (c : B → ℝ)
    {A : ℝ} (hA0 : 0 ≤ A) (hc : ∀ K : B, |c K| ≤ A) :
    ‖∑ K ∈ B.attach, c K • romegaHaarLp r M K.1‖ ≤
      A * (∑ K ∈ B, K.measure) ^ (1 / r.toReal) := by
  let g : Lp ℝ r (volume : Measure unitInterval) := ∑ K ∈ B.attach, c K • romegaHaarLp r M K.1
  let h : Lp ℝ r (volume : Measure unitInterval) := A • romegaRandBlockLp r B M (fun _ ↦ true)
  have hg_ae : (g : unitInterval →
    ℝ) =ᵐ[volume] fun t ↦ ∑ K ∈ B.attach, c K * romegaHaarFun M K.1 t :=
    coeFn_finsetSum_smul B.attach c (fun K ↦ romegaHaarLp r M K.1)
      (fun K ↦ coeFn_romegaHaarLp r M K.1)
  have hh_ae : (h : unitInterval → ℝ) =ᵐ[volume]
      fun t ↦ A * romegaRandBlockFun B M (fun _ ↦ true) t := by
    filter_upwards [Lp.coeFn_smul A (romegaRandBlockLp r B M (fun _ ↦ true)),
      coeFn_romegaRandBlockLp r B M (fun _ ↦ true)] with t h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hae : ∀ᵐ t ∂volume, ‖(g : unitInterval → ℝ) t‖ ≤ ‖(h : unitInterval → ℝ) t‖ := by
    filter_upwards [hg_ae, hh_ae] with t hgt hht
    rw [hgt, hht, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hA0]
    by_cases hex : ∃ K : B, romegaSeqMap t M ∈ K.1.toSet
    · obtain ⟨K, htK⟩ := hex
      have hdisj : ∀ K' ∈ B.attach, K' ≠ K → romegaSeqMap t M ∉ K'.1.toSet := fun K' _ hne ↦
        Set.disjoint_left.1 (DyadicIdx.disjoint_toSet_of_level_eq
          ((mem_dyadicLevel.1 (hB K.2)).trans (mem_dyadicLevel.1 (hB K'.2)).symm)
          (fun h ↦ hne (Subtype.ext h.symm))) htK
      rw [Finset.sum_eq_single K (fun K' hK' hne ↦ by
            rw [romegaHaarFun_apply, DyadicIdx.haarFun_eq_zero_of_notMem (hdisj K' hK' hne),
              mul_zero]) (fun h ↦ absurd (Finset.mem_attach B K) h),
        romegaRandBlockFun_apply,
        Finset.sum_eq_single K (fun K' hK' hne ↦ by
            rw [romegaHaarFun_apply, DyadicIdx.haarFun_eq_zero_of_notMem (hdisj K' hK' hne),
              mul_zero]) (fun h ↦ absurd (Finset.mem_attach B K) h),
        abs_mul, abs_mul, radSign_true, abs_one, one_mul]
      exact mul_le_mul_of_nonneg_right (hc K) (abs_nonneg _)
    · push Not at hex
      rw [Finset.sum_eq_zero fun K _ ↦ by
            rw [romegaHaarFun_apply, DyadicIdx.haarFun_eq_zero_of_notMem (hex K), mul_zero],
        romegaRandBlockFun_apply,
        Finset.sum_eq_zero fun K _ ↦ by
            rw [romegaHaarFun_apply, DyadicIdx.haarFun_eq_zero_of_notMem (hex K), mul_zero],
        abs_zero, mul_zero]
  have he : eLpNorm g r volume ≤ eLpNorm h r volume :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable g) hae
  have hnorm : ‖g‖ ≤ ‖h‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp h).eLpNorm_ne_top he
  refine hnorm.trans_eq ?_
  have _ : Fact (1 ≤ r) := ⟨hr1⟩
  dsimp only [h]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hA0, norm_romegaRandBlockLp hr1 hr hB]

/-- For `N < M` and `B ⊆ 𝒟^N`, the random block vector `b_{B,M}(θ)` belongs to `R_ω^{p,0}`. -/
def romegaRandBlockZero {p : ℝ≥0∞} [Fact (1 ≤ p)] {M N : ℕ} (hNM : N < M)
    {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N) (θ : SignCube B) :
    romegaZeroSubspace p :=
  ∑ K ∈ B.attach,
    radSign (θ K) •
      romegaHaarZero p ⟨M, by omega, K.1,
        mem_dyadicUpTo.2 (by rw [mem_dyadicLevel.1 (hB K.2)]; omega)⟩

/-- Definitional unfolding of `romegaRandBlockZero`. -/
theorem romegaRandBlockZero_def {p : ℝ≥0∞} [Fact (1 ≤ p)] {M N : ℕ} (hNM : N < M)
    {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N) (θ : SignCube B) :
    romegaRandBlockZero hNM hB θ =
      ∑ K ∈ B.attach,
        radSign (θ K) •
          romegaHaarZero p ⟨M, by omega, K.1,
            mem_dyadicUpTo.2 (by rw [mem_dyadicLevel.1 (hB K.2)]; omega)⟩ :=
  (rfl)

@[simp]
theorem coe_romegaRandBlockZero {p : ℝ≥0∞} [Fact (1 ≤ p)] {M N : ℕ} (hNM : N < M)
    {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N) (θ : SignCube B) :
    ((romegaRandBlockZero (p := p) hNM hB θ : romegaZeroSubspace p) :
      Lp ℝ p (volume : Measure unitInterval)) =
      romegaRandBlockLp p B M θ := by
  simp [romegaRandBlockZero_def, romegaRandBlockLp_def, SetLike.val_smul]

/-- Counterexample showing `M = N = 1` violates `h_K^M ∈ R_ω^{p,0}` for `K = [0, 1/2) ∈ 𝒟^1`. -/
theorem romegaHaarLp_notMem_romegaZeroSubspace_of_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    romegaHaarLp p 1 DyadicIdx.root.left ∉ romegaZeroSubspace p := by
  let K := DyadicIdx.root.left
  let φ : Lp ℝ p (volume : Measure unitInterval) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ t, romegaHaarFun 1 K t * (f : unitInterval → ℝ) t
        map_add' := fun f g ↦ by
          have hf := ((Lp.memLp f).integrable Fact.out).bdd_mul
            (measurable_romegaHaarFun 1 K).aestronglyMeasurable
            (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact abs_romegaHaarFun_le_one 1 K t)
          have hg := ((Lp.memLp g).integrable Fact.out).bdd_mul
            (measurable_romegaHaarFun 1 K).aestronglyMeasurable
            (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact abs_romegaHaarFun_le_one 1 K t)
          have hae : (fun t ↦ romegaHaarFun 1 K t *
                ((f + g : Lp ℝ p volume) : unitInterval → ℝ) t) =ᵐ[volume]
              fun t ↦ romegaHaarFun 1 K t * (f : unitInterval → ℝ) t +
                romegaHaarFun 1 K t * (g : unitInterval → ℝ) t := by
            filter_upwards [Lp.coeFn_add f g] with t ht
            rw [ht, Pi.add_apply, mul_add]
          rw [integral_congr_ae hae, integral_add hf hg]
        map_smul' := fun c f ↦ by
          simp only [RingHom.id_apply, smul_eq_mul]
          have hae : (fun t ↦ romegaHaarFun 1 K t *
                ((c • f : Lp ℝ p volume) : unitInterval → ℝ) t) =ᵐ[volume]
              fun t ↦ c * (romegaHaarFun 1 K t * (f : unitInterval → ℝ) t) := by
            filter_upwards [Lp.coeFn_smul c f] with t ht
            rw [ht, Pi.smul_apply, smul_eq_mul]; ring
          rw [integral_congr_ae hae, integral_const_mul] }
      1
      (fun f ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs]
        calc |∫ t, romegaHaarFun 1 K t * (f : unitInterval → ℝ) t|
            ≤ ∫ t, |romegaHaarFun 1 K t * (f : unitInterval → ℝ) t| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ t, |(f : unitInterval → ℝ) t| := by
              refine integral_mono
                (((Lp.memLp f).integrable Fact.out).bdd_mul
                  (measurable_romegaHaarFun 1 K).aestronglyMeasurable
                  (ae_of_all _ fun t ↦ by
                    rw [Real.norm_eq_abs]; exact abs_romegaHaarFun_le_one 1 K t)).norm
                ((Lp.memLp f).integrable Fact.out).norm fun t ↦ ?_
              rw [abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) (abs_romegaHaarFun_le_one 1 K t)
          _ ≤ ‖f‖ := by
              have h1 : ∫ t, |(f : unitInterval → ℝ) t| = (eLpNorm f 1 volume).toReal := by
                rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
                  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
                    (Lp.aestronglyMeasurable f).norm]
                congr 1; refine lintegral_congr fun t ↦ ?_
                rw [Real.eNorm_eq_ofReal_abs]
              rw [h1, Lp.norm_def]
              exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
                (eLpNorm_le_eLpNorm_of_exponent_le
                  (μ := (volume : Measure unitInterval)) (f := (f : unitInterval → ℝ))
                  (Fact.out : 1 ≤ p)))
  have hker : romegaZeroSubspace p ≤ LinearMap.ker φ.toLinearMap := by
    rw [romegaZeroSubspace_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_singleton.preimage φ.continuous)
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change ∫ t, romegaHaarFun 1 K t * (romegaHaarLp p x.level x.interval : unitInterval → ℝ) t = 0
    have hae : (fun t ↦ romegaHaarFun 1 K t *
          (romegaHaarLp p x.level x.interval : unitInterval → ℝ) t) =ᵐ[volume]
        fun t ↦ romegaHaarFun 1 K t * romegaHaarFun x.level x.interval t := by
      filter_upwards [coeFn_romegaHaarLp p x.level x.interval] with t ht
      rw [ht]
    rw [integral_congr_ae hae]
    by_cases hx1 : x.level = 1
    · have hxmem : x.interval ∈ dyadicUpTo 0 := by
        have h := x.interval_mem
        rwa [hx1] at h
      have hxlev : x.interval.level = 0 := by rw [mem_dyadicUpTo] at hxmem; omega
      have hne : K ≠ x.interval := fun h ↦ by
        have hl := congrArg DyadicIdx.level h
        simp [K, hxlev] at hl
      rw [hx1, integral_romegaHaarFun_mul_same, ite_eq_right hne]
    · exact integral_romegaHaarFun_mul_ne (Ne.symm hx1) K x.interval
  intro hmem
  have h0 : φ (romegaHaarLp p 1 K) = 0 := hker hmem
  have hval : φ (romegaHaarLp p 1 K) = K.measure := by
    change ∫ t, romegaHaarFun 1 K t * (romegaHaarLp p 1 K : unitInterval → ℝ) t = K.measure
    have hae : (fun t ↦ romegaHaarFun 1 K t * (romegaHaarLp p 1 K : unitInterval → ℝ) t) =ᵐ[volume]
        fun t ↦ romegaHaarFun 1 K t * romegaHaarFun 1 K t := by
      filter_upwards [coeFn_romegaHaarLp p 1 K] with t ht
      rw [ht]
    rw [integral_congr_ae hae, integral_romegaHaarFun_mul_same, ite_eq_left rfl]
  linarith [K.measure_pos]

/-! ### Part 3: The random variables `Y_{B,M,f}`, `W_{B,M,x}`, and `Z_{B,M,T}` -/

/-- The random variable `Y_{B,M,f}(θ) = ⟨f, b_{B,M}(θ)⟩` on `SignCube B`
(Notation `\label{Random Variables}`, `R_omega_p.tex:821`). -/
def randVarY {p q : ℝ≥0∞} (B : Finset DyadicIdx) (M : ℕ)
    (f : Lp ℝ q (volume : Measure unitInterval)) (θ : SignCube B) : ℝ :=
  lpDualPairing f (romegaRandBlockLp p B M θ)

/-- Definitional unfolding of `randVarY`. -/
theorem randVarY_def {p q : ℝ≥0∞} (B : Finset DyadicIdx) (M : ℕ)
    (f : Lp ℝ q (volume : Measure unitInterval)) (θ : SignCube B) :
    randVarY (p := p) B M f θ = lpDualPairing f (romegaRandBlockLp p B M θ) :=
  (rfl)

/-- The random variable `W_{B,M,x}(θ) = ⟨b_{B,M}(θ), x⟩` on `SignCube B`
(Notation `\label{Random Variables}`, `R_omega_p.tex:824`). -/
def randVarW {p q : ℝ≥0∞} (B : Finset DyadicIdx) (M : ℕ)
    (x : Lp ℝ p (volume : Measure unitInterval)) (θ : SignCube B) : ℝ :=
  lpDualPairing (romegaRandBlockLp q B M θ) x

/-- Definitional unfolding of `randVarW`. -/
theorem randVarW_def {p q : ℝ≥0∞} (B : Finset DyadicIdx) (M : ℕ)
    (x : Lp ℝ p (volume : Measure unitInterval)) (θ : SignCube B) :
    randVarW (q := q) B M x θ = lpDualPairing (romegaRandBlockLp q B M θ) x :=
  (rfl)

/-- The random variable `Z_{B,M,T}(θ) = ⟨b_{B,M}(θ), T b_{B,M}(θ)⟩ - ∑_{K ∈ B} ⟨h_K^M, T h_K^M⟩`
on `SignCube B` (Notation `\label{Random Variables}`, `R_omega_p.tex:828`). -/
def randVarZ {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞) {M N : ℕ}
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) (hNM : N < M)
    {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N) (θ : SignCube B) : ℝ :=
  lpDualPairing (romegaRandBlockLp q B M θ) (T (romegaRandBlockZero hNM hB θ)).1 -
    ∑ K ∈ B.attach,
      lpDualPairing (romegaHaarLp q M K.1)
        (T (romegaHaarZero p ⟨M, by omega, K.1,
          mem_dyadicUpTo.2 (by rw [mem_dyadicLevel.1 (hB K.2)]; omega)⟩)).1

/-- Definitional unfolding of `randVarZ`. -/
theorem randVarZ_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞) {M N : ℕ}
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) (hNM : N < M)
    {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N) (θ : SignCube B) :
    randVarZ q T hNM hB θ =
      lpDualPairing (romegaRandBlockLp q B M θ) (T (romegaRandBlockZero hNM hB θ)).1 -
        ∑ K ∈ B.attach,
          lpDualPairing (romegaHaarLp q M K.1)
            (T (romegaHaarZero p ⟨M, by omega, K.1,
              mem_dyadicUpTo.2 (by rw [mem_dyadicLevel.1 (hB K.2)]; omega)⟩)).1 :=
  (rfl)

/-! ### Part 4: Expectation and variance bounds (Lemmas 1, 2, 3) -/

private theorem randVarY_eq_sum {p q : ℝ≥0∞} [p.HolderConjugate q]
    (B : Finset DyadicIdx) (M : ℕ) (f : Lp ℝ q (volume : Measure unitInterval))
    (θ : SignCube B) :
    randVarY (p := p) B M f θ =
      ∑ K : B, lpDualPairing f (romegaHaarLp p M K.1) * radSign (θ K) := by
  rw [randVarY_def, romegaRandBlockLp_def, lpDualPairing_sum_right]
  rw [← Finset.sum_coe_sort_eq_attach B]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  ring

/-- Expectation of `Y_{B,M,f}` vanishes (Lemma `\label{lem1}`, `R_omega_p.tex:837`). -/
theorem signExpect_randVarY {p q : ℝ≥0∞} [p.HolderConjugate q]
    (B : Finset DyadicIdx) (M : ℕ) (f : Lp ℝ q (volume : Measure unitInterval)) :
    signExpect (randVarY (p := p) B M f) = 0 := by
  rw [funext (randVarY_eq_sum (p := p) B M f), signExpect_sum]
  refine Finset.sum_eq_zero fun K _ ↦ ?_
  rw [signExpect_const_mul, signExpect_radSign, mul_zero]

/-- Variance bound `Var(Y_{B,M,f}) ≤ ‖f‖_q^2 |⋃ B|^{1/p} 2^{-N/p}`
(Lemma `\label{lem1}`, `R_omega_p.tex:841`). -/
theorem signVariance_randVarY_le {p₀ : ℝ} (hp₀ : 1 < p₀)
    (M N : ℕ) {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N)
    (f : Lp ℝ (ENNReal.ofReal (p₀ / (p₀ - 1))) (volume : Measure unitInterval)) :
    signVariance (randVarY (p := ENNReal.ofReal p₀) B M f) ≤
      ‖f‖ ^ 2 * (∑ K ∈ B, K.measure) ^ (1 / p₀) * (2 : ℝ) ^ (-(N : ℝ) / p₀) := by
  let p := ENNReal.ofReal p₀
  let q := ENNReal.ofReal (p₀ / (p₀ - 1))
  obtain ⟨_, _, _, hpq, hp1_lt, hq1, hp_toReal, _⟩ := conjExponent_setup hp₀
  have _ : Fact (1 ≤ q) := ⟨hq1⟩
  have hp1 : 1 ≤ p := hp1_lt.le
  have hp_ne : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_ne : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hvar_eq : signVariance (randVarY (p := p) B M f) =
      ∑ K ∈ B.attach, lpDualPairing f (romegaHaarLp p M K.1) ^ 2 := by
    have hfun : randVarY (p := p) B M f =
        fun θ : SignCube B ↦ ∑ K : B, lpDualPairing f (romegaHaarLp p M K.1) * radSign (θ K) :=
      funext (randVarY_eq_sum B M f)
    rw [hfun, signVariance_rademacher_sum, Finset.sum_coe_sort_eq_attach B]
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp only [hvar_eq, Finset.attach_empty, Finset.sum_empty]
    positivity
  · let a : B → ℝ := fun K ↦ lpDualPairing f (romegaHaarLp p M K.1)
    have ha_le : ∀ K : B, |a K| ≤ ‖f‖ * (2 : ℝ) ^ (-(N : ℝ) / p₀) := fun K ↦ by
      have h1 := abs_lpDualPairing_le hp_ne hq_ne f (romegaHaarLp p M K.1)
      rw [norm_romegaHaarLp hp1 hp_ne M K.1, hp_toReal, DyadicIdx.measure_def,
        mem_dyadicLevel.1 (hB K.2), two_zpow_neg_eq_rpow,
        ← Real.rpow_mul two_pos.le, mul_one_div] at h1
      exact h1
    have hsum_eq : ∑ K ∈ B.attach, a K ^ 2 =
        lpDualPairing f (∑ K ∈ B.attach, a K • romegaHaarLp p M K.1) := by
      rw [lpDualPairing_sum_right]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [sq]
    have hnorm_sum : ‖∑ K ∈ B.attach, a K • romegaHaarLp p M K.1‖ ≤
        (‖f‖ * (2 : ℝ) ^ (-(N : ℝ) / p₀)) * (∑ K ∈ B, K.measure) ^ (1 / p₀) := by
      have h1 := norm_sum_romegaHaarLp_le hp1 hp_ne hB M a (by positivity) ha_le
      rwa [hp_toReal] at h1
    calc signVariance (randVarY (p := p) B M f)
        = lpDualPairing f (∑ K ∈ B.attach, a K • romegaHaarLp p M K.1) := by
            rw [hvar_eq, hsum_eq]
      _ ≤ |lpDualPairing f (∑ K ∈ B.attach, a K • romegaHaarLp p M K.1)| := le_abs_self _
      _ ≤ ‖f‖ * ‖∑ K ∈ B.attach, a K • romegaHaarLp p M K.1‖ :=
            abs_lpDualPairing_le hp_ne hq_ne _ _
      _ ≤ ‖f‖ * ((‖f‖ * (2 : ℝ) ^ (-(N : ℝ) / p₀)) * (∑ K ∈ B, K.measure) ^ (1 / p₀)) :=
            mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg f)
      _ = ‖f‖ ^ 2 * (∑ K ∈ B, K.measure) ^ (1 / p₀) * (2 : ℝ) ^ (-(N : ℝ) / p₀) := by ring

/-- Expectation of `W_{B,M,x}` vanishes (Lemma `\label{lem2}`, `R_omega_p.tex:877`). -/
theorem signExpect_randVarW {p q : ℝ≥0∞} [p.HolderConjugate q]
    (B : Finset DyadicIdx) (M : ℕ) (x : Lp ℝ p (volume : Measure unitInterval)) :
    signExpect (randVarW (q := q) B M x) = 0 := by
  have hfun : randVarW (q := q) B M x = randVarY (p := q) B M x := by
    funext θ; rw [randVarW_def, randVarY_def, lpDualPairing_comm]
  rw [hfun]
  exact signExpect_randVarY B M x

/-- Variance bound `Var(W_{B,M,x}) ≤ ‖x‖_p^2 |⋃ B|^{1/q} 2^{-N/q}`
(Lemma `\label{lem2}`, `R_omega_p.tex:881`). -/
theorem signVariance_randVarW_le {p₀ : ℝ} (hp₀ : 1 < p₀)
    (M N : ℕ) {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N)
    (x : Lp ℝ (ENNReal.ofReal p₀) (volume : Measure unitInterval)) :
    signVariance (randVarW (q := ENNReal.ofReal (p₀ / (p₀ - 1))) B M x) ≤
      ‖x‖ ^ 2 * (∑ K ∈ B, K.measure) ^ (1 / (p₀ / (p₀ - 1))) *
        (2 : ℝ) ^ (-(N : ℝ) / (p₀ / (p₀ - 1))) := by
  let q₀ := p₀ / (p₀ - 1)
  have hq₀ : 1 < q₀ := (Real.HolderConjugate.conjExponent hp₀).symm.lt
  have hq_conj : ENNReal.ofReal (q₀ / (q₀ - 1)) = ENNReal.ofReal p₀ := by
    congr 1
    have hpm1 : p₀ - 1 ≠ 0 := by linarith
    dsimp [q₀]
    field_simp [hpm1]
    ring
  have hfun : randVarW (q := ENNReal.ofReal q₀) B M x =
      randVarY (p := ENNReal.ofReal q₀) B M x := by
    funext θ; rw [randVarW_def, randVarY_def, lpDualPairing_comm]
  have hcast : ∀ {r₁ r₂ : ℝ≥0∞} (h : r₁ = r₂)
      (y : Lp ℝ r₁ (volume : Measure unitInterval)),
      ‖h ▸ y‖ = ‖y‖ ∧
        randVarY (p := ENNReal.ofReal q₀) B M (h ▸ y) =
          randVarY (p := ENNReal.ofReal q₀) B M y := by
    rintro _ _ rfl y; exact ⟨rfl, rfl⟩
  rw [hfun]
  have h := signVariance_randVarY_le hq₀ M N hB (hq_conj.symm ▸ x)
  rw [(hcast hq_conj.symm x).1, (hcast hq_conj.symm x).2] at h
  exact h

/-- Four-Rademacher expectation identity for off-diagonal double sums on `SignCube B`
(Lemma `\label{lem 3}`, `R_omega_p.tex:922-927`). -/
theorem signExpect_offDiag_rademacher_sq {B : Finset DyadicIdx} (a : B → B → ℝ) :
    signExpect (fun θ : SignCube B ↦
      (∑ K : B, ∑ L : B, if K = L then 0 else radSign (θ K) * radSign (θ L) * a K L) ^ 2) =
      ∑ K : B, ∑ L : B, if K = L then 0 else a K L * a L K + a K L ^ 2 := by
  let f : SignCube B → B → B → ℝ := fun θ K L ↦
    if K = L then 0 else radSign (θ K) * radSign (θ L) * a K L
  have hsq : ∀ θ : SignCube B, (∑ K : B, ∑ L : B, f θ K L) ^ 2 =
      ∑ K₁ : B, ∑ L₁ : B, ∑ K₂ : B, ∑ L₂ : B, f θ K₁ L₁ * f θ K₂ L₂ := fun θ ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun K₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun L₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K₂ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [funext hsq, signExpect_sum]
  refine Finset.sum_congr rfl fun K₁ _ ↦ ?_
  rw [signExpect_sum]
  refine Finset.sum_congr rfl fun L₁ _ ↦ ?_
  rw [signExpect_sum]
  simp_rw [signExpect_sum]
  by_cases h1 : K₁ = L₁
  · subst h1
    simp only [f, ↓reduceIte, zero_mul, signExpect_const, Finset.sum_const_zero]
  · simp only [f, ite_eq_right h1]
    have hinner : ∀ K₂ L₂ : B,
        signExpect (fun θ : SignCube B ↦
          (radSign (θ K₁) * radSign (θ L₁) * a K₁ L₁) *
            (if K₂ = L₂ then 0 else radSign (θ K₂) * radSign (θ L₂) * a K₂ L₂)) =
          (if K₂ = K₁ ∧ L₂ = L₁ then a K₁ L₁ * a K₁ L₁ else 0) +
          (if K₂ = L₁ ∧ L₂ = K₁ then a K₁ L₁ * a L₁ K₁ else 0) := fun K₂ L₂ ↦ by
      by_cases h2 : K₂ = L₂
      · subst h2
        have hK12 : ¬ (K₂ = K₁ ∧ K₂ = L₁) := fun ⟨hA, hB⟩ ↦ h1 (hA.symm.trans hB)
        have hL12 : ¬ (K₂ = L₁ ∧ K₂ = K₁) := fun ⟨hA, hB⟩ ↦ h1 (hB.symm.trans hA)
        simp [hK12, hL12, signExpect_const]
      · simp only [ite_eq_right h2]
        have hfac : (fun θ : SignCube B ↦
            (radSign (θ K₁) * radSign (θ L₁) * a K₁ L₁) *
              (radSign (θ K₂) * radSign (θ L₂) * a K₂ L₂)) =
            fun θ : SignCube B ↦
              (a K₁ L₁ * a K₂ L₂) *
                (radSign (θ K₁) * radSign (θ L₁) * (radSign (θ K₂) * radSign (θ L₂))) := by
          funext θ; ring
        rw [hfac, signExpect_const_mul, signExpect_radSign_four h1 h2]
        by_cases hA : K₂ = K₁ ∧ L₂ = L₁
        · rcases hA with ⟨rfl, rfl⟩
          have hnot : ¬ (K₂ = L₂ ∧ L₂ = K₂) := fun ⟨h, _⟩ ↦ h1 h
          simp [hnot]
        · by_cases hB : K₂ = L₁ ∧ L₂ = K₁
          · rcases hB with ⟨rfl, rfl⟩
            have hnot : ¬ (K₂ = L₂ ∧ L₂ = K₂) := fun ⟨h, _⟩ ↦ h2 h
            simp [hnot]
          · have hfalse : ¬ ((K₁ = K₂ ∧ L₁ = L₂) ∨ (K₁ = L₂ ∧ L₁ = K₂)) := by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hA ⟨rfl, rfl⟩
              · exact hB ⟨rfl, rfl⟩
            simp [hA, hB, hfalse]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hsum1 : (∑ K₂ : B, ∑ L₂ : B, if K₂ = K₁ ∧ L₂ = L₁ then a K₁ L₁ * a K₁ L₁ else 0) =
        a K₁ L₁ ^ 2 := by
      rw [Finset.sum_eq_single K₁ (fun K₂ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single L₁ (fun L₂ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [sq]
    have hsum2 : (∑ K₂ : B, ∑ L₂ : B, if K₂ = L₁ ∧ L₂ = K₁ then a K₁ L₁ * a L₁ K₁ else 0) =
        a K₁ L₁ * a L₁ K₁ := by
      rw [Finset.sum_eq_single L₁ (fun K₂ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single K₁ (fun L₂ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [hsum1, hsum2, add_comm]

private theorem randVarZ_eq_offDiag_sum {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {M N : ℕ} (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) (hNM : N < M)
    {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N) (θ : SignCube B) :
    randVarZ q T hNM hB θ =
      ∑ K : B, ∑ L : B,
        if K = L then 0
        else radSign (θ K) * radSign (θ L) *
          lpDualPairing (romegaHaarLp q M K.1)
            (T (romegaHaarZero p ⟨M, by omega, L.1,
              mem_dyadicUpTo.2 (by rw [mem_dyadicLevel.1 (hB L.2)]; omega)⟩)).1 := by
  let hMem : ∀ K : B, K.1 ∈ dyadicUpTo (M - 1) := fun K ↦
    mem_dyadicUpTo.2 (by rw [mem_dyadicLevel.1 (hB K.2)]; omega)
  let a : B → B → ℝ := fun K L ↦
    lpDualPairing (romegaHaarLp q M K.1) (T (romegaHaarZero p ⟨M, by omega, L.1, hMem L⟩)).1
  let hLp : B → Lp ℝ p (volume : Measure unitInterval) := fun L ↦
    (T (romegaHaarZero p ⟨M, by omega, L.1, hMem L⟩)).1
  have hT_block : (T (romegaRandBlockZero hNM hB θ)).1 =
      ∑ L ∈ B.attach, radSign (θ L) • hLp L := by
    rw [romegaRandBlockZero_def, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [map_smul, SetLike.val_smul]
  have hpair : lpDualPairing (romegaRandBlockLp q B M θ) (T (romegaRandBlockZero hNM hB θ)).1 =
      ∑ K : B, ∑ L : B, radSign (θ K) * radSign (θ L) * a K L := by
    rw [hT_block, lpDualPairing_sum_right, ← Finset.sum_coe_sort_eq_attach B]
    have hinner : (∑ L : B, radSign (θ L) * lpDualPairing (romegaRandBlockLp q B M θ) (hLp L)) =
        ∑ L : B, ∑ K : B, radSign (θ K) * radSign (θ L) * a K L := by
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [romegaRandBlockLp_def, lpDualPairing_sum_left, ← Finset.sum_coe_sort_eq_attach B,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      dsimp [a, hLp]
      ring
    rw [hinner, Finset.sum_comm]
  have hdiag : (∑ K ∈ B.attach, lpDualPairing (romegaHaarLp q M K.1)
        (T (romegaHaarZero p ⟨M, by omega, K.1, hMem K⟩)).1) =
      ∑ K : B, ∑ L : B, if K = L then radSign (θ K) * radSign (θ L) * a K L else 0 := by
    rw [← Finset.sum_coe_sort_eq_attach B]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Finset.sum_eq_single K (fun L _ hne ↦ ite_eq_right (Ne.symm hne))
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    calc a K K = 1 * a K K := (one_mul _).symm
      _ = radSign (θ K) ^ 2 * a K K := by rw [radSign_sq]
      _ = radSign (θ K) * radSign (θ K) * a K K := by ring
  rw [randVarZ_def, hpair, hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  by_cases hKL : K = L
  · subst hKL; simp
  · simp [hKL, a]

/-- Expectation of `Z_{B,M,T}` vanishes (Lemma `\label{lem 3}`, `R_omega_p.tex:889`). -/
theorem signExpect_randVarZ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {M N : ℕ} (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) (hNM : N < M)
    {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N) :
    signExpect (randVarZ q T hNM hB) = 0 := by
  rw [funext (randVarZ_eq_offDiag_sum (q := q) T hNM hB), signExpect_sum]
  refine Finset.sum_eq_zero fun K _ ↦ ?_
  rw [signExpect_sum]
  refine Finset.sum_eq_zero fun L _ ↦ ?_
  by_cases hKL : K = L
  · subst hKL; simp [signExpect_const]
  · simp_rw [ite_eq_right hKL]
    have hfac : (fun θ : SignCube B ↦
        radSign (θ K) * radSign (θ L) *
          lpDualPairing (romegaHaarLp q M K.1)
            (T (romegaHaarZero p ⟨M, by omega, L.1,
              mem_dyadicUpTo.2 (by rw [mem_dyadicLevel.1 (hB L.2)]; omega)⟩)).1) =
        fun θ : SignCube B ↦
          lpDualPairing (romegaHaarLp q M K.1)
            (T (romegaHaarZero p ⟨M, by omega, L.1,
              mem_dyadicUpTo.2 (by rw [mem_dyadicLevel.1 (hB L.2)]; omega)⟩)).1 *
            (radSign (θ K) * radSign (θ L)) := by
      funext θ; ring
    rw [hfac, signExpect_const_mul, signExpect_radSign_mul_ne hKL, mul_zero]

/-- Variance bound `Var(Z_{B,M,T}) ≤ 2 ‖T‖^2 |⋃ B|^{1/p + 1} 2^{-N/q}`
(Lemma `\label{lem 3}`, `R_omega_p.tex:893`). -/
theorem signVariance_randVarZ_le {p₀ : ℝ} (hp₀ : 1 < p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)]
    {M N : ℕ} (T : romegaZeroSubspace (ENNReal.ofReal p₀) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p₀))
    (hNM : N < M) {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N) :
    signVariance (randVarZ (ENNReal.ofReal (p₀ / (p₀ - 1))) T hNM hB) ≤
      2 * ‖T‖ ^ 2 * (∑ K ∈ B, K.measure) ^ (1 / p₀ + 1) *
        (2 : ℝ) ^ (-(N : ℝ) / (p₀ / (p₀ - 1))) := by
  let p := ENNReal.ofReal p₀
  let q₀ := p₀ / (p₀ - 1)
  let q := ENNReal.ofReal q₀
  obtain ⟨hp0_real, _, hpq_real, hpq, hp1_lt, hq1, hp_toReal, hq_toReal⟩ :=
    conjExponent_setup hp₀
  have _ : Fact (1 ≤ q) := ⟨hq1⟩
  have hp1 : 1 ≤ p := hp1_lt.le
  have hp_ne : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_ne : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hMem : ∀ K : B, K.1 ∈ dyadicUpTo (M - 1) := fun K ↦
    mem_dyadicUpTo.2 (by rw [mem_dyadicLevel.1 (hB K.2)]; omega)
  let hZero : B → romegaZeroSubspace p := fun L ↦
    romegaHaarZero p ⟨M, by omega, L.1, hMem L⟩
  let a : B → B → ℝ := fun K L ↦ lpDualPairing (romegaHaarLp q M K.1) (T (hZero L)).1
  have hvar_eq : signVariance (randVarZ q T hNM hB) =
      (∑ K : B, ∑ L : B, if K = L then 0 else a K L * a L K) +
      (∑ K : B, ∑ L : B, if K = L then 0 else a K L ^ 2) := by
    rw [signVariance_def, signExpect_randVarZ T hNM hB]
    have hfun : (fun θ : SignCube B ↦ (randVarZ q T hNM hB θ - 0) ^ 2) =
        fun θ : SignCube B ↦
          (∑ K : B, ∑ L : B, if K = L then 0 else radSign (θ K) * radSign (θ L) * a K L) ^ 2 := by
      funext θ
      rw [sub_zero, randVarZ_eq_offDiag_sum (q := q) T hNM hB θ]
    rw [hfun, signExpect_offDiag_rademacher_sq]
    have hsplit : (∑ K : B, ∑ L : B, if K = L then 0 else a K L * a L K + a K L ^ 2) =
        ∑ K : B, ∑ L : B,
          ((if K = L then 0 else a K L * a L K) + (if K = L then 0 else a K L ^ 2)) := by
      refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun L _ ↦ ?_
      by_cases hKL : K = L <;> simp [hKL]
    rw [hsplit]
    simp_rw [Finset.sum_add_distrib]
  have ha_le : ∀ K L : B, |a K L| ≤ ‖T‖ * (2 : ℝ) ^ (-(N : ℝ) / q₀) * (2 : ℝ) ^ (-(N : ℝ) / p₀) :=
    fun K L ↦ by
      have h1 := abs_lpDualPairing_le hp_ne hq_ne (romegaHaarLp q M K.1) (T (hZero L)).1
      have h2 : ‖(T (hZero L)).1‖ ≤ ‖T‖ * ‖hZero L‖ := T.le_opNorm _
      have h3 : ‖hZero L‖ = ‖romegaHaarLp p M L.1‖ := by
        change ‖(hZero L : Lp ℝ p (volume : Measure unitInterval))‖ = ‖romegaHaarLp p M L.1‖
        exact congrArg norm (coe_romegaHaarZero p ⟨M, by omega, L.1, hMem L⟩)
      rw [norm_romegaHaarLp hq1 hq_ne M K.1, hq_toReal, DyadicIdx.measure_def,
        mem_dyadicLevel.1 (hB K.2), two_zpow_neg_eq_rpow, ← Real.rpow_mul two_pos.le,
        mul_one_div] at h1
      rw [h3, norm_romegaHaarLp hp1 hp_ne M L.1, hp_toReal, DyadicIdx.measure_def,
        mem_dyadicLevel.1 (hB L.2), two_zpow_neg_eq_rpow, ← Real.rpow_mul two_pos.le,
        mul_one_div] at h2
      calc |a K L|
          ≤ (2 : ℝ) ^ (-(N : ℝ) / q₀) * ‖(T (hZero L)).1‖ := h1
        _ ≤ (2 : ℝ) ^ (-(N : ℝ) / q₀) * (‖T‖ * (2 : ℝ) ^ (-(N : ℝ) / p₀)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ‖T‖ * (2 : ℝ) ^ (-(N : ℝ) / q₀) * (2 : ℝ) ^ (-(N : ℝ) / p₀) := by ring
  have hsum_meas : (∑ K : B, K.1.measure) = ∑ K ∈ B, K.measure :=
    Finset.sum_coe_sort B (fun K ↦ K.measure)
  have hA_bound : ∀ (c : B → B → ℝ),
      (∀ K L : B, |c K L| ≤ ‖T‖ * (2 : ℝ) ^ (-(N : ℝ) / q₀) * (2 : ℝ) ^ (-(N : ℝ) / p₀)) →
      (∑ K : B, ∑ L : B, if K = L then 0 else a K L * c K L) ≤
        ‖T‖ ^ 2 * (∑ K ∈ B, K.measure) ^ (1 / p₀ + 1) * (2 : ℝ) ^ (-(N : ℝ) / q₀) := by
    intro c hc
    have hK_le : ∀ K : B, (∑ L : B, if K = L then 0 else a K L * c K L) ≤
        ‖T‖ ^ 2 * K.1.measure * (∑ J ∈ B, J.measure) ^ (1 / p₀) *
          (2 : ℝ) ^ (-(N : ℝ) / q₀) := fun K ↦ by
      let v : B → ℝ := fun L ↦ if K = L then 0 else c K L
      have hv_le : ∀ L : B, |v L| ≤ ‖T‖ * (2 : ℝ) ^ (-(N : ℝ) / q₀) * (2 : ℝ) ^ (-(N : ℝ) / p₀) :=
        fun L ↦ by
          by_cases hKL : K = L
          · simp only [v, hKL, ↓reduceIte, abs_zero]; positivity
          · simpa [v, hKL] using hc K L
      have hpair : (∑ L : B, if K = L then 0 else a K L * c K L) =
          lpDualPairing (romegaHaarLp q M K.1) (T (∑ L : B, v L • hZero L)).1 := by
        have hsum_T : (T (∑ L : B, v L • hZero L)).1 =
            ∑ L : B, v L • (T (hZero L)).1 := by
          rw [map_sum, Submodule.coe_sum]
          refine Finset.sum_congr rfl fun L _ ↦ ?_
          rw [map_smul, SetLike.val_smul]
        rw [hsum_T, lpDualPairing_sum_right]
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        by_cases hKL : K = L
        · simp [v, hKL]
        · simp [v, hKL, a, mul_comm]
      have hnorm_sum : ‖∑ L : B, v L • hZero L‖ ≤
          (‖T‖ * (2 : ℝ) ^ (-(N : ℝ) / q₀) * (2 : ℝ) ^ (-(N : ℝ) / p₀)) *
            (∑ J ∈ B, J.measure) ^ (1 / p₀) := by
        have hcoe : ((∑ L : B, v L • hZero L : romegaZeroSubspace p) :
              Lp ℝ p (volume : Measure unitInterval)) =
            ∑ L ∈ B.attach, v L • romegaHaarLp p M L.1 := by
          rw [Submodule.coe_sum, Finset.sum_coe_sort_eq_attach B]
          refine Finset.sum_congr rfl fun L _ ↦ ?_
          rw [SetLike.val_smul]
          exact congrArg (v L • ·) (coe_romegaHaarZero p ⟨M, by omega, L.1, hMem L⟩)
        change ‖((∑ L : B, v L • hZero L : romegaZeroSubspace p) :
            Lp ℝ p (volume : Measure unitInterval))‖ ≤ _
        rw [hcoe]
        have h1 := norm_sum_romegaHaarLp_le hp1 hp_ne hB M v (by positivity) hv_le
        rwa [hp_toReal] at h1
      have hqK : ‖romegaHaarLp q M K.1‖ = (2 : ℝ) ^ (-(N : ℝ) / q₀) := by
        rw [norm_romegaHaarLp hq1 hq_ne M K.1, hq_toReal, DyadicIdx.measure_def,
          mem_dyadicLevel.1 (hB K.2), two_zpow_neg_eq_rpow, ← Real.rpow_mul two_pos.le,
          mul_one_div]
      have hpow_add : (2 : ℝ) ^ (-(N : ℝ) / q₀) * (2 : ℝ) ^ (-(N : ℝ) / p₀) = K.1.measure := by
        rw [← Real.rpow_add two_pos, DyadicIdx.measure_def, mem_dyadicLevel.1 (hB K.2),
          two_zpow_neg_eq_rpow]
        congr 1
        have hinv := hpq_real.inv_add_inv_eq_one
        have h1 : 1 / p₀ + 1 / q₀ = 1 := by
          simp only [one_div]
          exact hinv
        calc -(N : ℝ) / q₀ + -(N : ℝ) / p₀
            = -(N : ℝ) * (1 / p₀ + 1 / q₀) := by ring
          _ = -(N : ℝ) := by rw [h1, mul_one]
      calc (∑ L : B, if K = L then 0 else a K L * c K L)
          = lpDualPairing (romegaHaarLp q M K.1) (T (∑ L : B, v L • hZero L)).1 := hpair
        _ ≤ |lpDualPairing (romegaHaarLp q M K.1) (T (∑ L : B, v L • hZero L)).1| :=
              le_abs_self _
        _ ≤ ‖romegaHaarLp q M K.1‖ * ‖(T (∑ L : B, v L • hZero L)).1‖ :=
              abs_lpDualPairing_le hp_ne hq_ne _ _
        _ ≤ ‖romegaHaarLp q M K.1‖ * (‖T‖ * ‖∑ L : B, v L • hZero L‖) :=
              mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
        _ ≤ (2 : ℝ) ^ (-(N : ℝ) / q₀) * (‖T‖ *
              ((‖T‖ * (2 : ℝ) ^ (-(N : ℝ) / q₀) * (2 : ℝ) ^ (-(N : ℝ) / p₀)) *
                (∑ J ∈ B, J.measure) ^ (1 / p₀))) := by
              rw [hqK]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg T)) (by positivity)
        _ = ‖T‖ ^ 2 * ((2 : ℝ) ^ (-(N : ℝ) / q₀) * (2 : ℝ) ^ (-(N : ℝ) / p₀)) *
              (∑ J ∈ B, J.measure) ^ (1 / p₀) * (2 : ℝ) ^ (-(N : ℝ) / q₀) := by ring
        _ = ‖T‖ ^ 2 * K.1.measure * (∑ J ∈ B, J.measure) ^ (1 / p₀) *
              (2 : ℝ) ^ (-(N : ℝ) / q₀) := by rw [hpow_add]
    calc (∑ K : B, ∑ L : B, if K = L then 0 else a K L * c K L)
        ≤ ∑ K : B, ‖T‖ ^ 2 * K.1.measure * (∑ J ∈ B, J.measure) ^ (1 / p₀) *
            (2 : ℝ) ^ (-(N : ℝ) / q₀) := Finset.sum_le_sum fun K _ ↦ hK_le K
      _ = ‖T‖ ^ 2 * ((∑ K : B, K.1.measure) * (∑ J ∈ B, J.measure) ^ (1 / p₀)) *
            (2 : ℝ) ^ (-(N : ℝ) / q₀) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ = ‖T‖ ^ 2 * (∑ K ∈ B, K.measure) ^ (1 / p₀ + 1) * (2 : ℝ) ^ (-(N : ℝ) / q₀) := by
          rw [hsum_meas, mul_rpow_self_nonneg
            (Finset.sum_nonneg fun K _ ↦ K.measure_pos.le) (div_pos one_pos hp0_real)]
  have h1 := hA_bound (fun K L ↦ a L K) (fun K L ↦ ha_le L K)
  have h2 := hA_bound a ha_le
  simp_rw [← sq] at h2
  dsimp only [q₀] at h1 h2
  linarith [hvar_eq]

/-! ### Part 5: Adjoint representative and inductive sign selection (Lemma `\label{lem 4}`) -/

private def romegaAdjointFunctional {p₀ : ℝ} (hp₀ : 1 < p₀) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (T : romegaZeroSubspace (ENNReal.ofReal p₀) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p₀))
    (f : Lp ℝ (ENNReal.ofReal (p₀ / (p₀ - 1))) (volume : Measure unitInterval)) :
    StrongDual ℝ (romegaZeroSubspace (ENNReal.ofReal p₀)) :=
  have _ := (conjExponent_setup hp₀).2.2.2.1
  have _ : Fact (1 ≤ ENNReal.ofReal (p₀ / (p₀ - 1))) := ⟨(conjExponent_setup hp₀).2.2.2.2.2.1⟩
  LinearMap.mkContinuous
    { toFun := fun x ↦ lpDualPairing f (T x).1
      map_add' := fun x₁ x₂ ↦ by rw [map_add, Submodule.coe_add, lpDualPairing_add_right]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, map_smul, SetLike.val_smul,
          lpDualPairing_smul_right] }
    (‖T‖ * ‖f‖)
    (fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |lpDualPairing f (T x).1|
          ≤ ‖f‖ * ‖(T x).1‖ :=
            abs_lpDualPairing_le ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ _
        _ ≤ ‖f‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg f)
        _ = ‖T‖ * ‖f‖ * ‖x‖ := by ring)

/-- For `1 < p₀`, `T : R_ω^{p,0} →L[ℝ] R_ω^{p,0}`, and `f ∈ L^q([0,1])`, a Hahn–Banach + `L^q`
dual representative `T^* f ∈ L^q([0,1])` satisfying `⟨T^* f, x⟩ = ⟨f, T x⟩` for all
`x ∈ R_ω^{p,0}` and `‖T^* f‖_q ≤ ‖T‖ ‖f‖_q`. -/
def romegaAdjoint {p₀ : ℝ} (hp₀ : 1 < p₀) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (T : romegaZeroSubspace (ENNReal.ofReal p₀) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p₀))
    (f : Lp ℝ (ENNReal.ofReal (p₀ / (p₀ - 1))) (volume : Measure unitInterval)) :
    Lp ℝ (ENNReal.ofReal (p₀ / (p₀ - 1))) (volume : Measure unitInterval) :=
  let p := ENNReal.ofReal p₀
  let q := ENNReal.ofReal (p₀ / (p₀ - 1))
  have h := conjExponent_setup hp₀
  have hpq : p.HolderConjugate q := h.2.2.2.1
  have _ : q.HolderConjugate p := hpq.symm
  have hp1_lt : (1 : ℝ≥0∞) < p := h.2.2.2.2.1
  have _ : Fact (1 ≤ q) := ⟨h.2.2.2.2.2.1⟩
  let φ : StrongDual ℝ (Lp ℝ p (volume : Measure unitInterval)) :=
    (exists_extension_norm_eq (romegaZeroSubspace p) (romegaAdjointFunctional hp₀ T f)).choose
  (Lp.dualEquiv ℝ (volume : Measure unitInterval) q p hp1_lt ENNReal.ofReal_ne_top).symm φ

/-- Pointwise duality identity `⟨romegaAdjoint hp₀ T f, x⟩ = ⟨f, T x⟩` on `R_ω^{p,0}`. -/
theorem lpDualPairing_romegaAdjoint {p₀ : ℝ} (hp₀ : 1 < p₀) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (T : romegaZeroSubspace (ENNReal.ofReal p₀) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p₀))
    (f : Lp ℝ (ENNReal.ofReal (p₀ / (p₀ - 1))) (volume : Measure unitInterval))
    (x : romegaZeroSubspace (ENNReal.ofReal p₀)) :
    lpDualPairing (romegaAdjoint hp₀ T f) x.1 = lpDualPairing f (T x).1 := by
  obtain ⟨_, _, _, hpq, hp1_lt, hq1, _, _⟩ := conjExponent_setup hp₀
  have _ : (ENNReal.ofReal (p₀ / (p₀ - 1))).HolderConjugate (ENNReal.ofReal p₀) := hpq.symm
  have _ : Fact (1 ≤ ENNReal.ofReal (p₀ / (p₀ - 1))) := ⟨hq1⟩
  have hspec :=
    (exists_extension_norm_eq (romegaZeroSubspace (ENNReal.ofReal p₀))
      (romegaAdjointFunctional hp₀ T f)).choose_spec
  rw [romegaAdjoint, lpDualPairing_def]
  exact (Lp.integral_dualEquiv_symm_mul (𝕜 := ℝ) (μ := (volume : Measure unitInterval))
    (p := ENNReal.ofReal (p₀ / (p₀ - 1))) (q := ENNReal.ofReal p₀)
    hp1_lt ENNReal.ofReal_ne_top _ x.1).trans (hspec.1 x)

/-- Norm bound `‖romegaAdjoint hp₀ T f‖ ≤ ‖T‖ * ‖f‖`. -/
theorem norm_romegaAdjoint_le {p₀ : ℝ} (hp₀ : 1 < p₀) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (T : romegaZeroSubspace (ENNReal.ofReal p₀) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p₀))
    (f : Lp ℝ (ENNReal.ofReal (p₀ / (p₀ - 1))) (volume : Measure unitInterval)) :
    ‖romegaAdjoint hp₀ T f‖ ≤ ‖T‖ * ‖f‖ := by
  obtain ⟨_, _, _, hpq, _, hq1, _, _⟩ := conjExponent_setup hp₀
  have _ : (ENNReal.ofReal (p₀ / (p₀ - 1))).HolderConjugate (ENNReal.ofReal p₀) := hpq.symm
  have _ : Fact (1 ≤ ENNReal.ofReal (p₀ / (p₀ - 1))) := ⟨hq1⟩
  have hspec :=
    (exists_extension_norm_eq (romegaZeroSubspace (ENNReal.ofReal p₀))
      (romegaAdjointFunctional hp₀ T f)).choose_spec
  rw [romegaAdjoint, LinearIsometryEquiv.norm_map, hspec.2]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg T) (norm_nonneg f))
    fun x ↦ ?_
  change |lpDualPairing f (T x).1| ≤ ‖T‖ * ‖f‖ * ‖x‖
  calc |lpDualPairing f (T x).1|
      ≤ ‖f‖ * ‖(T x).1‖ :=
        abs_lpDualPairing_le ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ _
    _ ≤ ‖f‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg f)
    _ = ‖T‖ * ‖f‖ * ‖x‖ := by ring

private theorem signMeasure_abs_ge_le {B : Finset DyadicIdx} (g : SignCube B → ℝ)
    (hgE : signExpect g = 0) {δ : ℝ} (hδ : 0 < δ) :
    signMeasure B {θ | δ ≤ |g θ|} ≤ ENNReal.ofReal (signVariance g / δ ^ 2) := by
  let _ : MeasurableSpace (SignCube B) := ⊤
  have _ : IsProbabilityMeasure (signMeasure B) := isProbabilityMeasure_signMeasure B
  have hc := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := signMeasure B) (MemLp.of_bound
    (show Measurable g from fun _ _ ↦ trivial).aestronglyMeasurable (∑ θ, ‖g θ‖)
    (ae_of_all _ fun θ ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ θ))) hδ
  rw [← signExpect_eq_integral, ← signVariance_eq_variance, hgE] at hc
  simpa only [sub_zero] using hc

private theorem dyadicIdx_measure_le_one (K : DyadicIdx) : K.measure ≤ 1 := by
  rw [DyadicIdx.measure_def, zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

private theorem signMeasure_randVarZ_ge_le {p₀ : ℝ} (hp₀ : 1 < p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p₀) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p₀)) (hT : ‖T‖ ≤ Γ)
    (x₀ : DOmegaIdx) {M N : ℕ} (hNM : N < M) {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel N) (hB_meas : ∑ K ∈ B, K.measure = x₀.interval.measure)
    {η : ℝ} (hη : 0 < η) :
    signMeasure B {θ | η ≤ |randVarZ (ENNReal.ofReal (p₀ / (p₀ - 1))) T hNM hB θ|} ≤
      ENNReal.ofReal ((2 / η ^ 2) * Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀)) := by
  obtain ⟨_, hq0, _, hpq, _, _, _, _⟩ := conjExponent_setup hp₀
  have hq_le_star : p₀ / (p₀ - 1) ≤ burkholderPStar p₀ := by
    rw [burkholderPStar_def]; exact le_max_right _ _
  have hI₀_pos : 0 < x₀.interval.measure := x₀.interval.measure_pos
  have hI₀_pow : x₀.interval.measure ^ (1 / p₀ + 1) ≤ 1 :=
    Real.rpow_le_one hI₀_pos.le (dyadicIdx_measure_le_one x₀.interval) (by positivity)
  refine (signMeasure_abs_ge_le _ (signExpect_randVarZ T hNM hB) hη).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hv : signVariance (randVarZ (ENNReal.ofReal (p₀ / (p₀ - 1))) T hNM hB) ≤
      2 * Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) := by
    refine (signVariance_randVarZ_le hp₀ T hNM hB).trans ?_
    rw [hB_meas]
    have hT2 : ‖T‖ ^ 2 ≤ Γ ^ 2 := pow_le_pow_left₀ (norm_nonneg T) hT 2
    have h2q : (2 : ℝ) ^ (-(N : ℝ) / (p₀ / (p₀ - 1))) ≤
        (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) :=
      two_rpow_neg_div_le_of_le hq0 hq_le_star N
    calc 2 * ‖T‖ ^ 2 * x₀.interval.measure ^ (1 / p₀ + 1) *
            (2 : ℝ) ^ (-(N : ℝ) / (p₀ / (p₀ - 1)))
        ≤ 2 * Γ ^ 2 * 1 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hT2 zero_le_two) hI₀_pow
            (Real.rpow_nonneg hI₀_pos.le _) (by positivity)) h2q (by positivity) (by positivity)
      _ = 2 * Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) := by ring
  exact (div_le_div_of_nonneg_right hv (sq_nonneg η)).trans_eq (by ring)

private theorem signMeasure_randVarY_adj_ge_le {p₀ : ℝ} (hp₀ : 1 < p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p₀) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p₀)) (hT : ‖T‖ ≤ Γ)
    (x₀ : DOmegaIdx) {M N : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel N) (hB_meas : ∑ K ∈ B, K.measure = x₀.interval.measure)
    (y : DOmegaIdx) (f : Lp ℝ (ENNReal.ofReal (p₀ / (p₀ - 1))) (volume : Measure unitInterval))
    (hf : ‖f‖ ≤ y.interval.measure ^ (1 / (p₀ / (p₀ - 1)))) {η : ℝ} (hη : 0 < η) :
    signMeasure B {θ | η ≤ |randVarY (p := ENNReal.ofReal p₀) B M (romegaAdjoint hp₀ T f) θ|} ≤
      ENNReal.ofReal ((1 / η ^ 2) * Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀)) := by
  obtain ⟨hp0, _, _, hpq, _, hq1, _, _⟩ := conjExponent_setup hp₀
  have _ : Fact (1 ≤ ENNReal.ofReal (p₀ / (p₀ - 1))) := ⟨hq1⟩
  have hp_le_star : p₀ ≤ burkholderPStar p₀ := by
    rw [burkholderPStar_def]; exact le_max_left _ _
  have hI₀_pos : 0 < x₀.interval.measure := x₀.interval.measure_pos
  have hy_pos : 0 < y.interval.measure := y.interval.measure_pos
  have hI₀_p : x₀.interval.measure ^ (1 / p₀) ≤ 1 :=
    Real.rpow_le_one hI₀_pos.le (dyadicIdx_measure_le_one x₀.interval) (by positivity)
  refine (signMeasure_abs_ge_le _ (signExpect_randVarY B M _) hη).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hadj : ‖romegaAdjoint hp₀ T f‖ ≤ Γ * y.interval.measure ^ (1 / (p₀ / (p₀ - 1))) :=
    (norm_romegaAdjoint_le hp₀ T f).trans (mul_le_mul hT hf (norm_nonneg _) hΓ.le)
  have hy_sq : (y.interval.measure ^ (1 / (p₀ / (p₀ - 1)))) ^ (2 : ℕ) =
      y.interval.measure ^ (2 / (p₀ / (p₀ - 1))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
    congr 1; push_cast; ring
  have hadj2 : ‖romegaAdjoint hp₀ T f‖ ^ 2 ≤
    Γ ^ 2 * y.interval.measure ^ (2 / (p₀ / (p₀ - 1))) := by
    calc ‖romegaAdjoint hp₀ T f‖ ^ 2
        ≤ (Γ * y.interval.measure ^ (1 / (p₀ / (p₀ - 1)))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hadj 2
      _ = Γ ^ 2 * (y.interval.measure ^ (1 / (p₀ / (p₀ - 1)))) ^ (2 : ℕ) := by ring
      _ = Γ ^ 2 * y.interval.measure ^ (2 / (p₀ / (p₀ - 1))) := by rw [hy_sq]
  have hy_meas2 : y.interval.measure ^ (2 / (p₀ / (p₀ - 1))) ≤ 1 :=
    Real.rpow_le_one hy_pos.le (dyadicIdx_measure_le_one y.interval) (by positivity)
  have hv : signVariance (randVarY (p := ENNReal.ofReal p₀) B M (romegaAdjoint hp₀ T f)) ≤
      Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) := by
    refine (signVariance_randVarY_le hp₀ M N hB (romegaAdjoint hp₀ T f)).trans ?_
    rw [hB_meas]
    have h2p : (2 : ℝ) ^ (-(N : ℝ) / p₀) ≤ (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) :=
      two_rpow_neg_div_le_of_le hp0 hp_le_star N
    calc ‖romegaAdjoint hp₀ T f‖ ^ 2 * x₀.interval.measure ^ (1 / p₀) *
            (2 : ℝ) ^ (-(N : ℝ) / p₀)
        ≤ (Γ ^ 2 * 1) * 1 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) :=
          mul_le_mul (mul_le_mul
            (hadj2.trans (mul_le_mul_of_nonneg_left hy_meas2 (sq_nonneg Γ)))
            hI₀_p (Real.rpow_nonneg hI₀_pos.le _) (by positivity))
            h2p (by positivity) (by positivity)
      _ = Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) := by ring
  exact (div_le_div_of_nonneg_right hv (sq_nonneg η)).trans_eq (by ring)

private theorem signMeasure_randVarW_ge_le {p₀ : ℝ} (hp₀ : 1 < p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p₀) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p₀)) (hT : ‖T‖ ≤ Γ)
    (x₀ : DOmegaIdx) {M N : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel N) (hB_meas : ∑ K ∈ B, K.measure = x₀.interval.measure)
    (y : DOmegaIdx) (x : romegaZeroSubspace (ENNReal.ofReal p₀))
    (hx : ‖x‖ ≤ y.interval.measure ^ (1 / p₀)) {η_y : ℝ} (hη_y : 0 < η_y) :
    signMeasure B {θ | η_y ≤ |randVarW (q := ENNReal.ofReal (p₀ / (p₀ - 1))) B M (T x).1 θ|} ≤
      ENNReal.ofReal ((1 / η_y ^ 2) * Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀)) := by
  obtain ⟨_, hq0, _, hpq, _, _, _, _⟩ := conjExponent_setup hp₀
  have hq_le_star : p₀ / (p₀ - 1) ≤ burkholderPStar p₀ := by
    rw [burkholderPStar_def]; exact le_max_right _ _
  have hI₀_pos : 0 < x₀.interval.measure := x₀.interval.measure_pos
  have hy_pos : 0 < y.interval.measure := y.interval.measure_pos
  have hI₀_q : x₀.interval.measure ^ (1 / (p₀ / (p₀ - 1))) ≤ 1 :=
    Real.rpow_le_one hI₀_pos.le (dyadicIdx_measure_le_one x₀.interval) (by positivity)
  refine (signMeasure_abs_ge_le _ (signExpect_randVarW B M _) hη_y).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hTx : ‖(T x).1‖ ≤ Γ * y.interval.measure ^ (1 / p₀) :=
    (T.le_opNorm x).trans (mul_le_mul hT hx (norm_nonneg _) hΓ.le)
  have hy_sq : (y.interval.measure ^ (1 / p₀)) ^ (2 : ℕ) = y.interval.measure ^ (2 / p₀) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
    congr 1; push_cast; ring
  have hTx2 : ‖(T x).1‖ ^ 2 ≤ Γ ^ 2 * y.interval.measure ^ (2 / p₀) := by
    calc ‖(T x).1‖ ^ 2
        ≤ (Γ * y.interval.measure ^ (1 / p₀)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hTx 2
      _ = Γ ^ 2 * (y.interval.measure ^ (1 / p₀)) ^ (2 : ℕ) := by ring
      _ = Γ ^ 2 * y.interval.measure ^ (2 / p₀) := by rw [hy_sq]
  have hy_meas2 : y.interval.measure ^ (2 / p₀) ≤ 1 :=
    Real.rpow_le_one hy_pos.le (dyadicIdx_measure_le_one y.interval) (by positivity)
  have hv : signVariance (randVarW (q := ENNReal.ofReal (p₀ / (p₀ - 1))) B M (T x).1) ≤
      Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) := by
    refine (signVariance_randVarW_le hp₀ M N hB (T x).1).trans ?_
    rw [hB_meas]
    have h2q : (2 : ℝ) ^ (-(N : ℝ) / (p₀ / (p₀ - 1))) ≤
        (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) :=
      two_rpow_neg_div_le_of_le hq0 hq_le_star N
    calc ‖(T x).1‖ ^ 2 * x₀.interval.measure ^ (1 / (p₀ / (p₀ - 1))) *
            (2 : ℝ) ^ (-(N : ℝ) / (p₀ / (p₀ - 1)))
        ≤ (Γ ^ 2 * 1) * 1 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) :=
          mul_le_mul (mul_le_mul
            (hTx2.trans (mul_le_mul_of_nonneg_left hy_meas2 (sq_nonneg Γ)))
            hI₀_q (Real.rpow_nonneg hI₀_pos.le _) (by positivity))
            h2q (by positivity) (by positivity)
      _ = Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) := by ring
  exact (div_le_div_of_nonneg_right hv (sq_nonneg η_y)).trans_eq (by ring)

private theorem log_level_rpow_lt_one {p₀ Γ S : ℝ} (hp₀ : 1 < p₀) (hΓ : 0 < Γ) (hS : 0 < S)
    {N : ℕ} (hN_log : (N : ℝ) > burkholderPStar p₀ * (2 * Real.logb 2 Γ + Real.logb 2 S)) :
    S * Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) < 1 := by
  have hpStar_pos : 0 < burkholderPStar p₀ := by linarith [two_le_burkholderPStar hp₀]
  have hdiv : 2 * Real.logb 2 Γ + Real.logb 2 S < (N : ℝ) / burkholderPStar p₀ :=
    (lt_div_iff₀ hpStar_pos).2 (by rw [mul_comm]; exact hN_log)
  have hlog : Real.logb 2 (S * Γ ^ 2) < (N : ℝ) / burkholderPStar p₀ := by
    rw [Real.logb_mul hS.ne' (pow_ne_zero 2 hΓ.ne'), Real.logb_pow, Nat.cast_ofNat]
    linarith
  have hpow : S * Γ ^ 2 < (2 : ℝ) ^ ((N : ℝ) / burkholderPStar p₀) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog
    rwa [Real.rpow_logb two_pos one_lt_two.ne' (mul_pos hS (sq_pos_of_pos hΓ))] at h
  rw [neg_div, Real.rpow_neg two_pos.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
  exact hpow

private theorem two_add_two_pow_succ_le (n : ℕ) :
    (2 : ℝ) + (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (2 * n + 3) := by
  have hx_pos : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
  have hx_sq : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ one_le_two (by omega)
  calc (2 : ℝ) + (2 : ℝ) ^ (n + 1)
      = 2 + 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    _ ≤ 2 * (2 : ℝ) ^ (2 * n) + 2 * (2 : ℝ) ^ (2 * n) := by linarith
    _ = 4 * (2 : ℝ) ^ (2 * n) := by ring
    _ ≤ 8 * (2 : ℝ) ^ (2 * n) := by
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n) by positivity]
    _ = (2 : ℝ) ^ (2 * n + 3) := by rw [pow_add]; norm_num; ring

/-- **Inductive sign choice** (Lemma `\label{lem 4}`, `R_omega_p.tex:954-1023`): under the
logarithmic level condition `N > p^* (2 log_2 Γ + log_2 (2^{2n+3}/η^2 + ∑_{y < x₀} 1/η_y^2))`
with `N < M`, `B ⊆ 𝒟^N` of measure `|I₀|`, and bounded predecessors, there exists `θ₀ : SignCube B`
simultaneously making `|Z_{B,M,T}(θ₀)| < η`, `|Y_{B,M,T^* f_y}(θ₀)| < η`, and
`|W_{B,M,T x_y}(θ₀)| < η_y` for all `y < x₀`. -/
theorem exists_signCube_small_of_log_lt {p₀ : ℝ} (hp₀ : 1 < p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)]
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p₀) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p₀))
    (hT : ‖T‖ ≤ Γ)
    (x₀ : DOmegaIdx)
    {M N : ℕ} (hNM : N < M) {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel N)
    (hB_meas : ∑ K ∈ B, K.measure = x₀.interval.measure)
    (x_pred : DOmegaIdx → romegaZeroSubspace (ENNReal.ofReal p₀))
    (hx_pred : ∀ y < x₀, ‖x_pred y‖ ≤ y.interval.measure ^ (1 / p₀))
    (f_pred : DOmegaIdx → Lp ℝ (ENNReal.ofReal (p₀ / (p₀ - 1))) (volume : Measure unitInterval))
    (hf_pred : ∀ y < x₀, ‖f_pred y‖ ≤ y.interval.measure ^ (1 / (p₀ / (p₀ - 1))))
    {η : ℝ} (hη : 0 < η) (η_pred : DOmegaIdx → ℝ) (hη_pred : ∀ y < x₀, 0 < η_pred y)
    (hN_log : (N : ℝ) > burkholderPStar p₀ * (2 * Real.logb 2 Γ +
      Real.logb 2 ((2 : ℝ) ^ (2 * x₀.level + 3) / η ^ 2 +
        ∑ y ∈ DOmegaIdx.predecessors x₀, 1 / (η_pred y) ^ 2))) :
    ∃ θ₀ : SignCube B,
      |randVarZ (ENNReal.ofReal (p₀ / (p₀ - 1))) T hNM hB θ₀| < η ∧
      (∀ y ∈ DOmegaIdx.predecessors x₀,
        |randVarY (p := ENNReal.ofReal p₀) B M (romegaAdjoint hp₀ T (f_pred y)) θ₀| < η) ∧
      (∀ y ∈ DOmegaIdx.predecessors x₀,
        |randVarW (q := ENNReal.ofReal (p₀ / (p₀ - 1))) B M (T (x_pred y)).1 θ₀| < η_pred y) := by
  have hS_pos : 0 < (2 : ℝ) ^ (2 * x₀.level + 3) / η ^ 2 +
      ∑ y ∈ DOmegaIdx.predecessors x₀, 1 / (η_pred y) ^ 2 :=
    add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦ by positivity)
  have hprob_lt := log_level_rpow_lt_one hp₀ hΓ hS_pos hN_log
  let _ : MeasurableSpace (SignCube B) := ⊤
  have _ : IsProbabilityMeasure (signMeasure B) := isProbabilityMeasure_signMeasure B
  set badZ : Set (SignCube B) :=
    {θ | η ≤ |randVarZ (ENNReal.ofReal (p₀ / (p₀ - 1))) T hNM hB θ|}
  set badY : DOmegaIdx → Set (SignCube B) := fun y ↦
    {θ | η ≤ |randVarY (p := ENNReal.ofReal p₀) B M (romegaAdjoint hp₀ T (f_pred y)) θ|}
  set badW : DOmegaIdx → Set (SignCube B) := fun y ↦
    {θ | η_pred y ≤ |randVarW (q := ENNReal.ofReal (p₀ / (p₀ - 1))) B M (T (x_pred y)).1 θ|}
  set bad : Set (SignCube B) :=
    badZ ∪ (⋃ y ∈ DOmegaIdx.predecessors x₀, badY y) ∪
      (⋃ y ∈ DOmegaIdx.predecessors x₀, badW y)
  have hZ_prob : signMeasure B badZ ≤
      ENNReal.ofReal ((2 / η ^ 2) * Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀)) :=
    signMeasure_randVarZ_ge_le hp₀ hΓ T hT x₀ hNM hB hB_meas hη
  have hY_prob : ∀ y ∈ DOmegaIdx.predecessors x₀,
      signMeasure B (badY y) ≤
        ENNReal.ofReal ((1 / η ^ 2) * Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀)) :=
    fun y hy ↦ signMeasure_randVarY_adj_ge_le hp₀ hΓ T hT x₀ hB hB_meas y (f_pred y)
      (hf_pred y (DOmegaIdx.mem_predecessors.1 hy)) hη
  have hW_prob : ∀ y ∈ DOmegaIdx.predecessors x₀,
      signMeasure B (badW y) ≤
        ENNReal.ofReal ((1 / (η_pred y) ^ 2) * Γ ^ 2 *
          (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀)) :=
    fun y hy ↦ signMeasure_randVarW_ge_le hp₀ hΓ T hT x₀ hB hB_meas y (x_pred y)
      (hx_pred y (DOmegaIdx.mem_predecessors.1 hy)) (hη_pred y (DOmegaIdx.mem_predecessors.1 hy))
  have hcard_pred : ((DOmegaIdx.predecessors x₀).card : ℝ) ≤ (2 : ℝ) ^ (x₀.level + 1) := by
    exact_mod_cast x₀.card_predecessors_le
  have hsum_Y : signMeasure B (⋃ y ∈ DOmegaIdx.predecessors x₀, badY y) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (x₀.level + 1) / η ^ 2) * Γ ^ 2 *
        (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀)) :=
    (measure_biUnion_finset_le _ _).trans <|
      (Finset.sum_le_sum hY_prob).trans <| by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnn : 0 ≤ (1 / η ^ 2) * Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) := by
          positivity
        calc ((DOmegaIdx.predecessors x₀).card : ℝ) *
              ((1 / η ^ 2) * Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀))
            ≤ (2 : ℝ) ^ (x₀.level + 1) *
                ((1 / η ^ 2) * Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀)) :=
              mul_le_mul_of_nonneg_right hcard_pred hnn
          _ = ((2 : ℝ) ^ (x₀.level + 1) / η ^ 2) * Γ ^ 2 *
                (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) := by ring
  have hsum_W : signMeasure B (⋃ y ∈ DOmegaIdx.predecessors x₀, badW y) ≤
      ENNReal.ofReal ((∑ y ∈ DOmegaIdx.predecessors x₀, 1 / (η_pred y) ^ 2) *
        Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀)) :=
    (measure_biUnion_finset_le _ _).trans <|
      (Finset.sum_le_sum hW_prob).trans <| by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hbad_le : signMeasure B bad ≤
      ENNReal.ofReal (((2 : ℝ) ^ (2 * x₀.level + 3) / η ^ 2 +
        ∑ y ∈ DOmegaIdx.predecessors x₀, 1 / (η_pred y) ^ 2) *
        Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀)) := by
    have hpow_add := two_add_two_pow_succ_le x₀.level
    have hsub1 : signMeasure B bad ≤
        signMeasure B badZ + signMeasure B (⋃ y ∈ DOmegaIdx.predecessors x₀, badY y) +
          signMeasure B (⋃ y ∈ DOmegaIdx.predecessors x₀, badW y) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    refine hsub1.trans ?_
    refine (add_le_add (add_le_add hZ_prob hsum_Y) hsum_W).trans ?_
    have hW_nn : 0 ≤ (∑ y ∈ DOmegaIdx.predecessors x₀, 1 / (η_pred y) ^ 2) * Γ ^ 2 *
        (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) :=
      mul_nonneg (mul_nonneg (Finset.sum_nonneg fun y _ ↦ by positivity) (sq_nonneg Γ))
        (by positivity)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) hW_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_eq : (2 / η ^ 2) * Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) +
        ((2 : ℝ) ^ (x₀.level + 1) / η ^ 2) * Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) +
        (∑ y ∈ DOmegaIdx.predecessors x₀, 1 / (η_pred y) ^ 2) * Γ ^ 2 *
          (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) =
        ((2 + (2 : ℝ) ^ (x₀.level + 1)) / η ^ 2 +
          ∑ y ∈ DOmegaIdx.predecessors x₀, 1 / (η_pred y) ^ 2) *
          Γ ^ 2 * (2 : ℝ) ^ (-(N : ℝ) / burkholderPStar p₀) := by ring
    rw [hsum_eq]
    gcongr
  have hbad_lt : signMeasure B bad < 1 :=
    hbad_le.trans_lt (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hprob_lt)
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : SignCube B, θ₀ ∉ bad := by
    by_contra hnone; push Not at hnone
    exact not_lt.mpr ((measure_univ (μ := signMeasure B)) ▸
      measure_mono fun θ _ ↦ hnone θ) hbad_lt
  refine ⟨θ₀, not_le.1 fun h ↦ hθ₀ (Or.inl (Or.inl h)),
    fun y hy ↦ not_le.1 fun h ↦ hθ₀ (Or.inl (Or.inr (Set.mem_biUnion hy h))),
    fun y hy ↦ not_le.1 fun h ↦ hθ₀ (Or.inr (Set.mem_biUnion hy h))⟩

end Papers.arxiv_2401_09583.BRS
