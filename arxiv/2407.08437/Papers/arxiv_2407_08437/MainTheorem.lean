module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TEWODROS AMDEBERHAN, KEN ONO, AJIT SINGH,
   "DERIVATIVES OF THETA FUNCTIONS AS TRACES OF PARTITION EISENSTEIN SERIES", arXiv:2407.08437,
   https://arxiv.org/abs/2407.08437, DOI: https://doi.org/10.1017/nmj.2024.30. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08437.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_08437.BernoulliSincPolya
import Papers.arxiv_2407_08437.LambertExponentials
import Papers.arxiv_2407_08437.ModularIdentities
import Papers.arxiv_2407_08437.ThetaGenFun
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Main Theorem: Ramanujan's $U_{2t}(q)$ and $V_{2t}(q)$ as Traces of Partition Eisenstein Series

This module proves the single-part partition Eisenstein identity $E_{(k^1)}(q) = E_{2k}(q)$,
`Theorem \ref{MainTheorem}` (1)–(2) of Amdeberhan, Ono, and Singh (`arXiv:2407.08437`), and
Ramanujan's weighted-homogeneous quasimodular polynomial representation for $U_{2t}(q)$ and
$V_{2t}(q)$.

## Main declarations

- `Papers.arxiv_2407_08437.partitionEisensteinSeries_singleton`: $E_{(k^1)}(q) = E_{2k}(q)$
  for $k \ge 1$.
- `Papers.arxiv_2407_08437.ramanujanU_eq_partitionEisensteinTrace`:
  $U_{2t}(q) = \mathrm{Tr}_t(\phi_U; q)$ for all $t \in \mathbb{N}$ (`Theorem \ref{MainTheorem}`
  (1)).
- `Papers.arxiv_2407_08437.ramanujanV_eq_partitionEisensteinTrace`:
  $V_{2t}(q) = \mathrm{Tr}_t(\phi_V; q)$ for all $t \in \mathbb{N}$ (`Theorem \ref{MainTheorem}`
  (2)).
- `Papers.arxiv_2407_08437.ramanujanU_eq_weighted_poly`,
  `Papers.arxiv_2407_08437.ramanujanV_eq_weighted_poly`: explicit weighted-homogeneous
  quasimodular polynomial representation in $E_2(q), E_4(q), E_6(q)$ (`main.tex` lines 229–230).

## Source correspondence

- `main.tex` (`arXiv:2407.08437`), Section 1 (lines 229–230,
  line 282, and `Theorem \ref{MainTheorem}` lines 302–311) and Section 3.3 (proof of
  `Theorem \ref{MainTheorem}`, lines 656–728).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_08437

open PowerSeries PaperLib PaperLib.PowerSeries

section PartitionAndExponentialHelpers

/-- For $k \ge 1$, the single-part partition $\lambda = (k^1) \vdash k$ satisfies
$E_{(k^1)}(q) = E_{2k}(q)$ (`main.tex` line 282). -/
theorem partitionEisensteinSeries_singleton (R : Type*) [CommRing R] [Algebra ℚ R]
    {k : ℕ} (hk : 1 ≤ k) :
    partitionEisensteinSeries R (Nat.Partition.indiscrete k) = eisensteinSeriesQ R k := by
  rw [partitionEisensteinSeries_def]
  have hmul : ∀ j ∈ Finset.Icc 1 k, j ≠ k →
      eisensteinSeriesQ R j ^ TauCeti.partMultiplicity (Nat.Partition.indiscrete k) j = 1 := by
    intro j _ hj
    rw [TauCeti.partMultiplicity_eq_count, Nat.Partition.indiscrete_parts (by omega),
      Multiset.count_singleton, ite_eq_right hj, pow_zero]
  rw [Finset.prod_eq_single k hmul (fun hkmem ↦ absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) hkmem),
    TauCeti.partMultiplicity_eq_count, Nat.Partition.indiscrete_parts (by omega),
    Multiset.count_singleton, ite_eq_left rfl, pow_one]

private lemma subst_exp_add {A : Type*} [CommRing A] [Algebra ℚ A] {a b : A⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    (exp A).subst (a + b) = (exp A).subst a * (exp A).subst b := by
  have hab : constantCoeff (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
  have hcc1 : constantCoeff ((exp A).subst (a + b)) = 1 := constantCoeff_subst_exp hab
  have hcc2 : constantCoeff ((exp A).subst a * (exp A).subst b) = 1 := by
    rw [map_mul, constantCoeff_subst_exp ha, constantCoeff_subst_exp hb, mul_one]
  rw [← logOf_inj hcc1 hcc2, logOf_mul (constantCoeff_subst_exp ha) (constantCoeff_subst_exp hb),
    logOf_subst_exp hab, logOf_subst_exp ha, logOf_subst_exp hb]

private lemma rescale_subst_exp {A : Type*} [CommRing A] [Algebra ℚ A] (c : A)
    {g : A⟦X⟧} (hg : constantCoeff g = 0) :
    PowerSeries.rescale c ((exp A).subst g) = (exp A).subst (PowerSeries.rescale c g) := by
  have hc : HasSubst (c • (X : A⟦X⟧)) := HasSubst.of_constantCoeff_zero' (by simp)
  have hg' : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply hg' hc,
    ← PowerSeries.rescale_eq_subst]

private lemma coeff_two_mul_exp_subst_partition
    (R : Type*) [CommRing R] [Algebra ℚ R] (t : ℕ) (f : ℕ → ℚ) :
    coeff (2 * t) ((exp (R⟦X⟧)).subst (mk fun m ↦
      if Even m ∧ 2 ≤ m then
        C (algebraMap ℚ R ((-4 : ℚ) ^ (m / 2) * f (m / 2))) * eisensteinSeriesQ R (m / 2)
      else 0)) =
      ∑ μ : t.Partition,
        C (algebraMap ℚ R ((-4 : ℚ) ^ t *
          ∏ k ∈ Finset.Icc 1 t,
            (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹ *
              f k ^ TauCeti.partMultiplicity μ k))) *
          partitionEisensteinSeries R μ := by
  let c : ℕ → R⟦X⟧ := fun k ↦ C (algebraMap ℚ R (f k)) * eisensteinSeriesQ R k
  let g : (R⟦X⟧)⟦X⟧ := mk fun k ↦ if k = 0 then 0 else c k
  have hg0 : constantCoeff g = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp [g]
  have harg : (mk fun m ↦
      if Even m ∧ 2 ≤ m then
        C (algebraMap ℚ R ((-4 : ℚ) ^ (m / 2) * f (m / 2))) * eisensteinSeriesQ R (m / 2)
      else 0) = expand 2 (NeZero.ne 2) (PowerSeries.rescale (C (-4 : R)) g) := by
    refine PowerSeries.ext fun m ↦ ?_
    rw [coeff_mk, coeff_expand]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
    · have hk2 : 2 ∣ k + k := ⟨k, by omega⟩
      rw [ite_eq_left hk2, show (k + k) / 2 = k by omega, coeff_rescale]
      dsimp [g, c]
      rw [coeff_mk]
      rcases eq_or_ne k 0 with rfl | hk0
      · have hnot : ¬ (Even 0 ∧ 2 ≤ 0) := by omega
        rw [ite_eq_right hnot, ite_eq_left rfl, mul_zero]
      · have hev : Even (k + k) ∧ 2 ≤ k + k := ⟨⟨k, rfl⟩, by omega⟩
        have h4 : (-4 : R) = algebraMap ℚ R (-4 : ℚ) := by rw [map_neg, map_ofNat]
        rw [ite_eq_left hev, ite_eq_right hk0, h4,
          ← map_pow C, ← map_pow (algebraMap ℚ R), ← mul_assoc, ← map_mul, ← map_mul]
    · have hndvd : ¬ 2 ∣ m := fun ⟨k, hk⟩ ↦ Nat.not_even_iff_odd.mpr hodd ⟨k, by omega⟩
      have hnot : ¬ (Even m ∧ 2 ≤ m) := fun h ↦ hndvd (even_iff_two_dvd.mp h.1)
      rw [ite_eq_right hnot, ite_eq_right hndvd]
  have hres0 : constantCoeff (PowerSeries.rescale (C (-4 : R)) g) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, hg0]
  have hsub := expand_subst 2 (NeZero.ne 2) (HasSubst.of_constantCoeff_zero' hres0) (exp (R⟦X⟧))
  change expand 2 (NeZero.ne 2) ((exp (R⟦X⟧)).subst (PowerSeries.rescale (C (-4 : R)) g)) =
    (exp (R⟦X⟧)).subst (expand 2 (NeZero.ne 2) (PowerSeries.rescale (C (-4 : R)) g)) at hsub
  rw [harg, ← hsub, coeff_expand_mul, ← rescale_subst_exp (C (-4 : R)) hg0,
    coeff_rescale, coeff_exp_subst_partition t c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hprod : (∏ k ∈ Finset.Icc 1 t,
      algebraMap ℚ (R⟦X⟧) (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹) *
        (c k) ^ TauCeti.partMultiplicity μ k) =
      C (algebraMap ℚ R (∏ k ∈ Finset.Icc 1 t,
        (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹ *
          f k ^ TauCeti.partMultiplicity μ k))) *
        partitionEisensteinSeries R μ := by
    have hfac : ∀ k ∈ Finset.Icc 1 t,
        algebraMap ℚ (R⟦X⟧) (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹) *
          (c k) ^ TauCeti.partMultiplicity μ k =
        C (algebraMap ℚ R (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹ *
          f k ^ TauCeti.partMultiplicity μ k)) *
          eisensteinSeriesQ R k ^ TauCeti.partMultiplicity μ k := by
      intro k _
      dsimp only [c]
      rw [PowerSeries.algebraMap_apply, mul_pow, ← map_pow C, ← map_pow (algebraMap ℚ R),
        ← mul_assoc, ← map_mul C, ← map_mul (algebraMap ℚ R)]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ← partitionEisensteinSeries_def,
      ← map_prod, ← map_prod]
  have h4 : (-4 : R) = algebraMap ℚ R (-4 : ℚ) := by rw [map_neg, map_ofNat]
  rw [hprod, ← mul_assoc, h4, ← map_pow C, ← map_pow (algebraMap ℚ R), ← map_mul, ← map_mul]

private lemma trace_eq_of_coeff_exp_subst
    (R : Type*) [CommRing R] [Algebra ℚ R] {t N : ℕ} {f : ℕ → ℚ}
    {lhs : R⟦X⟧} {φ : t.Partition → R}
    (hcoeff : (-1 : R⟦X⟧) ^ t * lhs * C (algebraMap ℚ R ((N.factorial : ℚ)⁻¹)) =
      ∑ μ : t.Partition,
        C (algebraMap ℚ R ((-4 : ℚ) ^ t *
          ∏ k ∈ Finset.Icc 1 t,
            (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹ *
              f k ^ TauCeti.partMultiplicity μ k))) *
          partitionEisensteinSeries R μ)
    (hφ : ∀ μ : t.Partition, φ μ = algebraMap ℚ R ((4 : ℚ) ^ t * (N.factorial : ℚ) *
      ∏ k ∈ Finset.Icc 1 t,
        (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹ *
          f k ^ TauCeti.partMultiplicity μ k))) :
    lhs = partitionEisensteinTrace R t φ := by
  have hmul := congrArg
    (fun z : R⟦X⟧ ↦ (-1 : R⟦X⟧) ^ t * C (algebraMap ℚ R (N.factorial : ℚ)) * z) hcoeff
  have hfact_ne : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hinv_fact : C (algebraMap ℚ R (N.factorial : ℚ)) *
      C (algebraMap ℚ R ((N.factorial : ℚ)⁻¹)) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hfact_ne, map_one, map_one]
  have hneg1 : (-1 : R⟦X⟧) ^ t * (-1 : R⟦X⟧) ^ t = 1 := by
    rw [← pow_add, ← two_mul, (even_two_mul t).neg_one_pow]
  have hL : (-1 : R⟦X⟧) ^ t * C (algebraMap ℚ R (N.factorial : ℚ)) *
      ((-1 : R⟦X⟧) ^ t * lhs * C (algebraMap ℚ R ((N.factorial : ℚ)⁻¹))) = lhs := by
    calc (-1 : R⟦X⟧) ^ t * C (algebraMap ℚ R (N.factorial : ℚ)) *
          ((-1 : R⟦X⟧) ^ t * lhs * C (algebraMap ℚ R ((N.factorial : ℚ)⁻¹)))
        = ((-1 : R⟦X⟧) ^ t * (-1 : R⟦X⟧) ^ t) *
            (C (algebraMap ℚ R (N.factorial : ℚ)) *
              C (algebraMap ℚ R ((N.factorial : ℚ)⁻¹))) * lhs := by ring
      _ = 1 * 1 * lhs := by rw [hneg1, hinv_fact]
      _ = lhs := by ring
  rw [hL, Finset.mul_sum] at hmul
  rw [hmul, partitionEisensteinTrace_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  have hneg1' : (-1 : R⟦X⟧) ^ t = C (algebraMap ℚ R ((-1 : ℚ) ^ t)) := by
    rw [map_pow, map_neg, map_one, map_pow, map_neg, map_one]
  have hpow4 : (-1 : ℚ) ^ t * (-4 : ℚ) ^ t = (4 : ℚ) ^ t := by
    rw [← mul_pow]
    norm_num
  rw [hneg1', ← map_mul C, ← map_mul C, ← map_mul (algebraMap ℚ R),
    ← map_mul (algebraMap ℚ R), hφ μ]
  congr 2
  calc (-1 : ℚ) ^ t * (N.factorial : ℚ) *
        ((-4 : ℚ) ^ t * ∏ k ∈ Finset.Icc 1 t,
          (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹ *
            f k ^ TauCeti.partMultiplicity μ k))
      = ((-1 : ℚ) ^ t * (-4 : ℚ) ^ t) * (N.factorial : ℚ) *
          ∏ k ∈ Finset.Icc 1 t, (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹ *
            f k ^ TauCeti.partMultiplicity μ k) := by ring
    _ = _ := by rw [hpow4]

end PartitionAndExponentialHelpers

section MainTheoremProof

/-- **Theorem \ref{MainTheorem} (1)** of `arXiv:2407.08437`: for every $t \in \mathbb{N}$
(in particular every positive integer $t$),
$U_{2t}(q) = \mathrm{Tr}_t(\phi_U; q)$. -/
theorem ramanujanU_eq_partitionEisensteinTrace (R : Type*) [CommRing R] [Algebra ℚ R] (t : ℕ) :
    ramanujanUSeries R t = partitionEisensteinTrace R t (phiU R) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let fU : ℕ → ℚ := fun k ↦ bernoulli (2 * k) / (2 * (k : ℚ) * ((2 * k).factorial : ℚ))
  let uTrace : (R⟦X⟧)⟦X⟧ := mk fun m ↦
    if Even m ∧ 2 ≤ m then
      C (algebraMap ℚ R ((-4 : ℚ) ^ (m / 2) * fU (m / 2))) * eisensteinSeriesQ R (m / 2)
    else 0
  have hu_split : uExpSeries R =
      PowerSeries.map (C : R →+* R⟦X⟧) (bernoulliSincExponent R) + uTrace := by
    refine PowerSeries.ext fun m ↦ ?_
    rw [map_add, coeff_map, uExpSeries_def, bernoulliSincExponent_def, coeff_mk, coeff_mk]
    dsimp [uTrace]
    rw [coeff_mk]
    split_ifs with hm
    · obtain ⟨k, rfl⟩ := hm.1
      have hk1 : 1 ≤ k := by omega
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hf0 : ((2 * k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hlam : lambertOddSeries R k =
          C (algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))) -
            C (algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))) * eisensteinSeriesQ R k := by
        rw [lambertOddSeries_eq R hk1, mul_sub, mul_one]
      rw [show k + k = 2 * k by omega, Nat.mul_div_right k (by decide), hlam]
      have h1 : C (algebraMap ℚ R (-2 * (-4 : ℚ) ^ k / ((2 * k).factorial : ℚ))) *
            C (algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))) =
          C (-algebraMap ℚ R ((-4 : ℚ) ^ k * bernoulli (2 * k) /
            (((2 * k : ℕ) : ℚ) * ((2 * k).factorial : ℚ)))) := by
        rw [← map_mul C, ← map_mul (algebraMap ℚ R), ← map_neg (algebraMap ℚ R)]
        congr 2
        push_cast
        field_simp [hk0, hf0]
        ring
      have h2 : -(C (algebraMap ℚ R (-2 * (-4 : ℚ) ^ k / ((2 * k).factorial : ℚ))) *
            (C (algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))) * eisensteinSeriesQ R k)) =
          C (algebraMap ℚ R ((-4 : ℚ) ^ k * fU k)) * eisensteinSeriesQ R k := by
        rw [← mul_assoc, ← neg_mul, ← map_mul C, ← map_neg C, ← map_mul (algebraMap ℚ R),
          ← map_neg (algebraMap ℚ R)]
        congr 3
        dsimp [fU]
        field_simp [hk0, hf0]
        ring
      rw [show ∀ a b c : R⟦X⟧, a * (b - c) = a * b + -(a * c) from fun _ _ _ ↦ by ring, h1, h2]
    · rw [map_zero, zero_add]
  have hb0 : constantCoeff (PowerSeries.map (C : R →+* R⟦X⟧) (bernoulliSincExponent R)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      constantCoeff_bernoulliSincExponent, map_zero]
  have ht0 : constantCoeff uTrace = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp [uTrace]
  have hsin_sinc : PowerSeries.sin (R⟦X⟧) *
      (exp (R⟦X⟧)).subst (PowerSeries.map (C : R →+* R⟦X⟧) (bernoulliSincExponent R)) =
      (X : (R⟦X⟧)⟦X⟧) := by
    have h0 := congrArg (PowerSeries.map (C : R →+* R⟦X⟧)) (sin_mul_exp_bernoulli_eq_X R)
    have hms := PowerSeries.map_subst (h := (C : R →+* R⟦X⟧))
      (HasSubst.of_constantCoeff_zero' (constantCoeff_bernoulliSincExponent R)) (exp R)
    change PowerSeries.map C ((exp R).subst (bernoulliSincExponent R)) =
      (PowerSeries.map C (exp R)).subst (PowerSeries.map C (bernoulliSincExponent R)) at hms
    erw [PowerSeries.map_exp] at hms
    rw [map_mul, PowerSeries.map_sin, PowerSeries.map_X, hms] at h0
    exact h0
  have hgen : uGenSeriesR R = (X : (R⟦X⟧)⟦X⟧) * (exp (R⟦X⟧)).subst uTrace := by
    rw [uGenSeriesR_eq_sin_mul_exp R, hu_split, subst_exp_add hb0 ht0, ← mul_assoc, hsin_sinc]
  have hcoeff := congrArg (coeff (2 * t + 1)) hgen
  rw [coeff_uGenSeriesR, ite_eq_left ⟨t, rfl⟩, show (2 * t + 1) / 2 = t by omega,
    coeff_succ_X_mul, coeff_two_mul_exp_subst_partition R t fU] at hcoeff
  exact trace_eq_of_coeff_exp_subst R hcoeff (fun μ ↦ phiU_def R μ)

/-- **Theorem \ref{MainTheorem} (2)** of `arXiv:2407.08437`: for every $t \in \mathbb{N}$
(in particular every positive integer $t$),
$V_{2t}(q) = \mathrm{Tr}_t(\phi_V; q)$. -/
theorem ramanujanV_eq_partitionEisensteinTrace (R : Type*) [CommRing R] [Algebra ℚ R] (t : ℕ) :
    ramanujanV R t = partitionEisensteinTrace R t (phiV R) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let fV : ℕ → ℚ := fun k ↦
    ((4 : ℚ) ^ k - 1) * bernoulli (2 * k) / (2 * (k : ℚ) * ((2 * k).factorial : ℚ))
  let vTrace : (R⟦X⟧)⟦X⟧ := mk fun m ↦
    if Even m ∧ 2 ≤ m then
      C (algebraMap ℚ R ((-4 : ℚ) ^ (m / 2) * fV (m / 2))) * eisensteinSeriesQ R (m / 2)
    else 0
  have hv_split : vExpOneSeries R + vExpTwoSeries R =
      PowerSeries.map (C : R →+* R⟦X⟧) (PowerSeries.rescale (2 : R) (bernoulliSincExponent R)) +
        PowerSeries.map (C : R →+* R⟦X⟧) (-bernoulliSincExponent R) + vTrace := by
    refine PowerSeries.ext fun m ↦ ?_
    rw [map_add, map_add, map_add, coeff_map, coeff_map, vExpOneSeries_def, vExpTwoSeries_def,
      coeff_mk, coeff_mk, coeff_rescale, map_neg, coeff_bernoulliSincExponent]
    dsimp [vTrace]
    rw [coeff_mk]
    split_ifs with hm
    · obtain ⟨k, rfl⟩ := hm.1
      have hk1 : 1 ≤ k := by omega
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hf0 : ((2 * k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk2 : k + k = 2 * k := by omega
      rw [hk2, Nat.mul_div_right k (by decide), altLambertOddSeries_eq R hk1]
      have hprod16 :
          C (algebraMap ℚ R (2 * (-4 : ℚ) ^ k / ((2 * k).factorial : ℚ))) * C ((4 : R) ^ k) =
          C (algebraMap ℚ R (2 * (-16 : ℚ) ^ k / ((2 * k).factorial : ℚ))) := by
        rw [← map_ofNat (algebraMap ℚ R) 4, ← map_pow (algebraMap ℚ R),
          ← map_mul C, ← map_mul (algebraMap ℚ R)]
        congr 2
        rw [show (-16 : ℚ) ^ k = 4 ^ k * (-4 : ℚ) ^ k by
          rw [show (-16 : ℚ) = 4 * (-4) by norm_num, mul_pow]]
        ring
      have hneg16 :
          C (algebraMap ℚ R (-2 * (-16 : ℚ) ^ k / ((2 * k).factorial : ℚ))) =
          -C (algebraMap ℚ R (2 * (-16 : ℚ) ^ k / ((2 * k).factorial : ℚ))) := by
        rw [← map_neg C, ← map_neg (algebraMap ℚ R)]
        congr 2
        ring
      have hsum_c :
          C (algebraMap ℚ R (2 * (-4 : ℚ) ^ k / ((2 * k).factorial : ℚ))) +
            C (algebraMap ℚ R (-2 * (-16 : ℚ) ^ k / ((2 * k).factorial : ℚ))) =
          C (algebraMap ℚ R
            (-2 * ((4 : ℚ) ^ k - 1) * (-4 : ℚ) ^ k / ((2 * k).factorial : ℚ))) := by
        rw [← map_add, ← map_add]
        congr 2
        rw [show (-16 : ℚ) ^ k = 4 ^ k * (-4 : ℚ) ^ k by
          rw [show (-16 : ℚ) = 4 * (-4) by norm_num, mul_pow]]
        ring
      have hcancel :
          C (algebraMap ℚ R (2 * (-4 : ℚ) ^ k / ((2 * k).factorial : ℚ))) *
              (lambertOddSeries R k -
                C ((4 : R) ^ k) * expand 2 (NeZero.ne 2) (lambertOddSeries R k)) +
            C (algebraMap ℚ R (-2 * (-16 : ℚ) ^ k / ((2 * k).factorial : ℚ))) *
              (lambertOddSeries R k - expand 2 (NeZero.ne 2) (lambertOddSeries R k)) =
          C (algebraMap ℚ R
            (-2 * ((4 : ℚ) ^ k - 1) * (-4 : ℚ) ^ k / ((2 * k).factorial : ℚ))) *
            lambertOddSeries R k := by
        calc _ = (C (algebraMap ℚ R (2 * (-4 : ℚ) ^ k / ((2 * k).factorial : ℚ))) +
                  C (algebraMap ℚ R (-2 * (-16 : ℚ) ^ k / ((2 * k).factorial : ℚ)))) *
                  lambertOddSeries R k -
                (C (algebraMap ℚ R (2 * (-4 : ℚ) ^ k / ((2 * k).factorial : ℚ))) *
                  C ((4 : R) ^ k) +
                  C (algebraMap ℚ R (-2 * (-16 : ℚ) ^ k / ((2 * k).factorial : ℚ)))) *
                  expand 2 (NeZero.ne 2) (lambertOddSeries R k) := by ring
          _ = C (algebraMap ℚ R
                  (-2 * ((4 : ℚ) ^ k - 1) * (-4 : ℚ) ^ k / ((2 * k).factorial : ℚ))) *
                  lambertOddSeries R k -
                (C (algebraMap ℚ R (2 * (-16 : ℚ) ^ k / ((2 * k).factorial : ℚ))) +
                  -C (algebraMap ℚ R (2 * (-16 : ℚ) ^ k / ((2 * k).factorial : ℚ)))) *
                  expand 2 (NeZero.ne 2) (lambertOddSeries R k) := by
              rw [hsum_c, hprod16, hneg16]
          _ = _ := by rw [add_neg_cancel, zero_mul, sub_zero]
      have hlam : lambertOddSeries R k =
          C (algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))) -
            C (algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))) * eisensteinSeriesQ R k := by
        rw [lambertOddSeries_eq R hk1, mul_sub, mul_one]
      have hL1 :
          C (algebraMap ℚ R (-2 * ((4 : ℚ) ^ k - 1) * (-4 : ℚ) ^ k / ((2 * k).factorial : ℚ))) *
            C (algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))) =
          C ((algebraMap ℚ R ((4 : ℚ) ^ k)) * (-algebraMap ℚ R ((-4 : ℚ) ^ k * bernoulli (2 * k) /
                (((2 * k : ℕ) : ℚ) * ((2 * k).factorial : ℚ)))) +
            -(-algebraMap ℚ R ((-4 : ℚ) ^ k * bernoulli (2 * k) /
                (((2 * k : ℕ) : ℚ) * ((2 * k).factorial : ℚ))))) := by
        rw [neg_neg, ← map_neg (algebraMap ℚ R), ← map_mul (algebraMap ℚ R),
          ← map_add (algebraMap ℚ R), ← map_mul C, ← map_mul (algebraMap ℚ R)]
        congr 2
        push_cast
        field_simp [hk0, hf0]
        ring
      have hL2 :
          -(C (algebraMap ℚ R
              (-2 * ((4 : ℚ) ^ k - 1) * (-4 : ℚ) ^ k / ((2 * k).factorial : ℚ))) *
            (C (algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))) * eisensteinSeriesQ R k)) =
          C (algebraMap ℚ R ((-4 : ℚ) ^ k * fV k)) * eisensteinSeriesQ R k := by
        rw [← mul_assoc, ← neg_mul, ← map_mul C, ← map_neg C, ← map_mul (algebraMap ℚ R),
          ← map_neg (algebraMap ℚ R)]
        congr 3
        dsimp [fV]
        field_simp [hk0, hf0]
        ring
      rw [hcancel, hlam,
        show ∀ a b c : R⟦X⟧, a * (b - c) = a * b + -(a * c) from fun _ _ _ ↦ by ring,
        show (2 : R) ^ (2 * k) = algebraMap ℚ R ((4 : ℚ) ^ k) by
          rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul, map_pow, map_ofNat],
        ← map_add C, hL1, hL2]
    · simp [map_zero]
  have hr0 : constantCoeff (PowerSeries.map (C : R →+* R⟦X⟧)
      (PowerSeries.rescale (2 : R) (bernoulliSincExponent R))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, constantCoeff_bernoulliSincExponent, map_zero]
  have hn0 : constantCoeff (PowerSeries.map (C : R →+* R⟦X⟧) (-bernoulliSincExponent R)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, map_neg, coeff_zero_eq_constantCoeff,
      constantCoeff_bernoulliSincExponent, neg_zero, map_zero]
  have ht0 : constantCoeff vTrace = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp [vTrace]
  have hcos_pair : PowerSeries.cos (R⟦X⟧) *
      (exp (R⟦X⟧)).subst (PowerSeries.map (C : R →+* R⟦X⟧)
        (PowerSeries.rescale (2 : R) (bernoulliSincExponent R))) *
      (exp (R⟦X⟧)).subst (PowerSeries.map (C : R →+* R⟦X⟧) (-bernoulliSincExponent R)) = 1 := by
    have h0 := congrArg (PowerSeries.map (C : R →+* R⟦X⟧)) (cos_mul_exp_bernoulli_pair R)
    have hres_cc : constantCoeff (PowerSeries.rescale (2 : R) (bernoulliSincExponent R)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff, constantCoeff_bernoulliSincExponent]
    have hneg_cc : constantCoeff (-bernoulliSincExponent R) = 0 := by
      rw [map_neg, constantCoeff_bernoulliSincExponent, neg_zero]
    have hms1 := PowerSeries.map_subst (h := (C : R →+* R⟦X⟧))
      (HasSubst.of_constantCoeff_zero' hres_cc) (exp R)
    have hms2 := PowerSeries.map_subst (h := (C : R →+* R⟦X⟧))
      (HasSubst.of_constantCoeff_zero' hneg_cc) (exp R)
    change PowerSeries.map C ((exp R).subst (PowerSeries.rescale 2 (bernoulliSincExponent R))) =
      (PowerSeries.map C (exp R)).subst
        (PowerSeries.map C (PowerSeries.rescale 2 (bernoulliSincExponent R))) at hms1
    change PowerSeries.map C ((exp R).subst (-bernoulliSincExponent R)) =
      (PowerSeries.map C (exp R)).subst (PowerSeries.map C (-bernoulliSincExponent R)) at hms2
    erw [PowerSeries.map_exp] at hms1 hms2
    rw [map_mul, map_mul, map_one, PowerSeries.map_cos, hms1, hms2] at h0
    exact h0
  have hgen : vGenSeriesR R = (exp (R⟦X⟧)).subst vTrace := by
    rw [vGenSeriesR_eq_cos_mul_exp_pair R, mul_assoc, ← subst_exp_add
        (by rw [← coeff_zero_eq_constantCoeff]; simp [vExpOneSeries_def])
        (by rw [← coeff_zero_eq_constantCoeff]; simp [vExpTwoSeries_def]),
      hv_split, subst_exp_add (by rw [map_add, hr0, hn0, add_zero]) ht0,
      subst_exp_add hr0 hn0, ← mul_assoc, ← mul_assoc, hcos_pair, one_mul]
  have hcoeff := congrArg (coeff (2 * t)) hgen
  rw [coeff_vGenSeriesR, ite_eq_left (even_two_mul t), Nat.mul_div_right t (by decide),
    coeff_two_mul_exp_subst_partition R t fV] at hcoeff
  exact trace_eq_of_coeff_exp_subst R hcoeff (fun μ ↦ phiV_def R μ)

/-- Ramanujan's quasimodular polynomial claim (`main.tex` lines 229–230) for $U_{2t}(q)$:
every $U_{2t}(q)$ is a weighted-homogeneous polynomial of weighted degree $t$ in
$E_2(q), E_4(q), E_6(q)$. -/
theorem ramanujanU_eq_weighted_poly (R : Type*) [CommRing R] [Algebra ℚ R] (t : ℕ) :
    ∃ K : ℕ × ℕ × ℕ → R,
      ramanujanUSeries R t =
        ∑ p ∈ (Finset.range (t + 1) ×ˢ Finset.range (t + 1) ×ˢ Finset.range (t + 1)).filter
            (fun p ↦ p.1 + 2 * p.2.1 + 3 * p.2.2 = t),
          C (K p) * eisensteinSeriesQ R 1 ^ p.1 *
            eisensteinSeriesQ R 2 ^ p.2.1 * eisensteinSeriesQ R 3 ^ p.2.2 := by
  rw [ramanujanU_eq_partitionEisensteinTrace]
  exact partitionEisensteinTrace_eq_weighted_poly R t (phiU R)

/-- Ramanujan's quasimodular polynomial claim (`main.tex` lines 229–230) for $V_{2t}(q)$:
every $V_{2t}(q)$ is a weighted-homogeneous polynomial of weighted degree $t$ in
$E_2(q), E_4(q), E_6(q)$. -/
theorem ramanujanV_eq_weighted_poly (R : Type*) [CommRing R] [Algebra ℚ R] (t : ℕ) :
    ∃ K : ℕ × ℕ × ℕ → R,
      ramanujanV R t =
        ∑ p ∈ (Finset.range (t + 1) ×ˢ Finset.range (t + 1) ×ˢ Finset.range (t + 1)).filter
            (fun p ↦ p.1 + 2 * p.2.1 + 3 * p.2.2 = t),
          C (K p) * eisensteinSeriesQ R 1 ^ p.1 *
            eisensteinSeriesQ R 2 ^ p.2.1 * eisensteinSeriesQ R 3 ^ p.2.2 := by
  rw [ramanujanV_eq_partitionEisensteinTrace]
  exact partitionEisensteinTrace_eq_weighted_poly R t (phiV R)

end MainTheoremProof

end Papers.arxiv_2407_08437

end
