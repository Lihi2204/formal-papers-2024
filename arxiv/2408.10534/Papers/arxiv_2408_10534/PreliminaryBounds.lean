module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "The Proportion of
   Irreducible p-adic Polynomials", arXiv:2408.10534, https://arxiv.org/abs/2408.10534. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2408_10534.HaarMeasure
public import Papers.arxiv_2408_10534.HenselBridges

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Preliminary Asymptotic Bounds, Newton Diagonal Scaling, and Single-Slope Criteria

This module formalizes the remaining preliminary results in Section 2 of `arXiv:2408.10534`
together with the shared single-slope Newton polygon root-valuation and irreducibility engine
used across prime degrees and quartics:

* `Papers.arxiv_2408_10534.theoremapprox_bound` and `Papers.arxiv_2408_10534.theoremapprox`:
  quantitative and asymptotic approximation `I = 1 / n + O(p ^ (-n / 2))` as `n → ∞` with
  `Nat.Coprime n p`.
* `Papers.arxiv_2408_10534.aboveNewtonDiagonalSet`,
  `Papers.arxiv_2408_10534.padicIntPiHaar_aboveNewtonDiagonalSet`,
  `Papers.arxiv_2408_10534.lemmaS_traceless`, and `Papers.arxiv_2408_10534.lemmaS`:
  reduction of the irreducible proportion of monic degree-`n` polynomials to the complement of
  the Newton diagonal region `{c | ∀ i, p ^ (n - i) ∣ c i}`.
* `Papers.arxiv_2408_10534.spectralNorm_root_pow_eq_of_single_slope`,
  `Papers.arxiv_2408_10534.irreducible_of_single_slope_coprime`, and
  `Papers.arxiv_2408_10534.quartic_slopeHalf_factorization`:
  spectral-norm valuation of roots on pure single-slope Newton polygons, irreducibility when
  `Nat.Coprime e n`, and quadratic factorization of reducible traceless quartics of pure slope
  `-1 / 2`.

## Source correspondence

* `new.tex` (`\label{sectionpreliminary}` and
  `\label{sectionquartics}`):
  * `Theorem \ref{theoremapprox}`: `theoremapprox_bound`, `theoremapprox`.
  * `Lemma \ref{lemmaS}`: `aboveNewtonDiagonalSet`, `padicIntPiHaar_aboveNewtonDiagonalSet`,
    `padicIntPiHaar_compl_aboveNewtonDiagonalSet`, `newtonScaleUp`,
    `tracelessMonicOfCoeff_newtonScaleUp`, `padicIntPiHaar_inter_aboveNewtonDiagonalSet`,
    `lemmaS_traceless`, `lemmaS`.
  * Newton polygon single-slope root and irreducibility criteria (`\S 2`, `\S 3`, and
    `Lemma \ref{lemmaSlope0.5}`): `spectralNorm_root_pow_eq_of_single_slope`,
    `irreducible_of_single_slope_coprime`, `quartic_slopeHalf_factorization`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial TauCeti TauCeti.Polynomial
open scoped ArithmeticFunction.Moebius ENNReal Pointwise Topology

namespace Papers.arxiv_2408_10534

/-! ### 1. Quantitative and Asymptotic `1 / n + O(p ^ (-n / 2))` Approximation -/

section TheoremApprox

private def zmodOneEquiv (p : ℕ) : ZMod (p ^ 1) ≃+* ZMod p :=
  ZMod.ringEquivCongr (pow_one p)

private theorem zmodOneEquiv_toZModPow_one {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    zmodOneEquiv p (PadicInt.toZModPow 1 x) = PadicInt.toZMod x := by
  have h1 : x - (x.appr 1 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    simpa only [pow_one] using PadicInt.appr_spec 1 x
  have hcongr := PadicInt.zmod_congr_of_sub_mem_max_ideal x (x.appr 1) x.zmodRepr h1
    (PadicInt.sub_zmodRepr_mem x)
  have htoZMod : PadicInt.toZMod x = (x.zmodRepr : ZMod p) := rfl
  have hpow : PadicInt.toZModPow 1 x = (x.appr 1 : ZMod (p ^ 1)) := rfl
  rw [htoZMod, hpow, map_natCast, hcongr]

private theorem irreducible_of_monic_of_irreducible_map_toZMod {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p][X]} (hf : f.Monic) (hdeg : 1 ≤ f.natDegree)
    (hirr : Irreducible (f.map PadicInt.toZMod)) :
    Irreducible f := by
  by_contra hred
  obtain ⟨g, h, hg, hh, hg1, hh1, hgh⟩ :=
    (not_irreducible_iff_exists_monic_mul hf hdeg).mp hred
  have hmap : f.map PadicInt.toZMod = (g.map PadicInt.toZMod) * (h.map PadicInt.toZMod) := by
    rw [← hgh, Polynomial.map_mul]
  rcases hirr.isUnit_or_isUnit hmap with hug | huh
  · have h0 : (g.map PadicInt.toZMod).natDegree = 0 := natDegree_eq_zero_of_isUnit hug
    rw [hg.natDegree_map] at h0
    omega
  · have h0 : (h.map PadicInt.toZMod).natDegree = 0 := natDegree_eq_zero_of_isUnit huh
    rw [hh.natDegree_map] at h0
    omega

private theorem isCoprime_multiset_prod_left {R : Type*} [CommRing R]
    (s : Multiset R) (b : R) (h : ∀ a ∈ s, IsCoprime a b) :
    IsCoprime s.prod b := by
  induction s using Multiset.induction with
  | empty => simpa using isCoprime_one_left
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a s)).mul_left
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

private theorem monic_of_mem_normalizedFactors {K : Type*} [Field K] [DecidableEq K] {f q : K[X]}
    (hq : q ∈ UniqueFactorizationMonoid.normalizedFactors f) :
    q.Monic := by
  have hnorm : normalize q = q := UniqueFactorizationMonoid.normalize_normalized_factor q hq
  have hq0 : q ≠ 0 := (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero
  exact (Polynomial.normalize_eq_self_iff_monic hq0).mp hnorm

private theorem monic_multiset_prod {K : Type*} [Field K] (s : Multiset K[X])
    (hs : ∀ q ∈ s, q.Monic) : s.prod.Monic := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hs a (Multiset.mem_cons_self a s)).mul
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))

private theorem exists_coprime_monic_mul_of_not_subsingleton_factors {K : Type*} [Field K]
    {f : K[X]} (hf : f.Monic) (hnsub : ¬ Subsingleton f.Factors) :
    ∃ g h : K[X], g.Monic ∧ h.Monic ∧ IsCoprime g h ∧
      1 ≤ g.natDegree ∧ 1 ≤ h.natDegree ∧ f = g * h := by
  classical
  let _ := Classical.decEq K
  have hnt : Nontrivial f.Factors := not_subsingleton_iff_nontrivial.mp hnsub
  obtain ⟨π₁, π₂, hne⟩ := exists_pair_ne f.Factors
  let M := UniqueFactorizationMonoid.normalizedFactors f
  let p₁ : K[X] := (π₁ : K[X])
  let p₂ : K[X] := (π₂ : K[X])
  have hp₁M : p₁ ∈ M :=
    (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mpr ⟨π₁.irreducible, π₁.monic, π₁.dvd⟩
  have hp₂M : p₂ ∈ M :=
    (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mpr ⟨π₂.irreducible, π₂.monic, π₂.dvd⟩
  let M₁ : Multiset K[X] := M.filter (fun q ↦ q = p₁)
  let M₂ : Multiset K[X] := M.filter (fun q ↦ q ≠ p₁)
  let g : K[X] := M₁.prod
  let h : K[X] := M₂.prod
  have hM_mon : ∀ q ∈ M, q.Monic := fun q hq ↦ monic_of_mem_normalizedFactors hq
  have hg : g.Monic :=
    monic_multiset_prod M₁ fun q hq ↦ hM_mon q (Multiset.mem_filter.mp hq).1
  have hh : h.Monic :=
    monic_multiset_prod M₂ fun q hq ↦ hM_mon q (Multiset.mem_filter.mp hq).1
  have hprod_eq : M.prod = f := by
    have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero
    exact eq_of_monic_of_associated (monic_multiset_prod M hM_mon) hf hassoc
  have hfgh : f = g * h := by
    change f = M₁.prod * M₂.prod
    rw [← Multiset.prod_add, Multiset.filter_add_not, hprod_eq]
  have hp₁_dvd : p₁ ∣ g := Multiset.dvd_prod (Multiset.mem_filter.mpr ⟨hp₁M, rfl⟩)
  have hp₂_dvd : p₂ ∣ h := Multiset.dvd_prod
    (Multiset.mem_filter.mpr ⟨hp₂M, fun heq ↦ hne (Subtype.ext heq.symm)⟩)
  have hg1 : 1 ≤ g.natDegree :=
    π₁.irreducible.natDegree_pos.trans_le (Polynomial.natDegree_le_of_dvd hp₁_dvd hg.ne_zero)
  have hh1 : 1 ≤ h.natDegree :=
    π₂.irreducible.natDegree_pos.trans_le (Polynomial.natDegree_le_of_dvd hp₂_dvd hh.ne_zero)
  have hp₁_ndvd : ¬ (p₁ ∣ h) := by
    intro hdvd
    obtain ⟨q, hqM₂, hp₁q⟩ := π₁.prime.exists_mem_multiset_dvd hdvd
    have hqM : q ∈ M := (Multiset.mem_filter.mp hqM₂).1
    have hqne : q ≠ p₁ := (Multiset.mem_filter.mp hqM₂).2
    have hqirr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqM
    have hqmon : q.Monic := hM_mon q hqM
    have hassoc : Associated p₁ q := π₁.irreducible.associated_of_dvd hqirr hp₁q
    exact hqne (eq_of_monic_of_associated π₁.monic hqmon hassoc).symm
  have hcop_p₁ : IsCoprime p₁ h := π₁.irreducible.coprime_iff_not_dvd.mpr hp₁_ndvd
  have hcop : IsCoprime g h := by
    refine isCoprime_multiset_prod_left M₁ h fun q hq ↦ ?_
    rw [(Multiset.mem_filter.mp hq).2]
    exact hcop_p₁
  exact ⟨g, h, hg, hh, hcop, hg1, hh1, hfgh⟩

private theorem associated_pow {M : Type*} [CommMonoid M] {a b : M} (e : ℕ)
    (h : Associated a b) : Associated (a ^ e) (b ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul_mul h

private theorem sum_range_pow_le_two_mul_pow {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ d ∈ Finset.range (m + 1), (p : ℝ) ^ d ≤ 2 * (p : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hpow_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ m := pow_nonneg (by positivity) m
    have hmul : 2 * (p : ℝ) ^ m ≤ (p : ℝ) ^ (m + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hp2 hpow_nonneg
    linarith

/-- Quantitative upper bound on the deviation of the `p`-adic monic irreducible proportion from
`1 / n` when `Nat.Coprime n p`. -/
theorem theoremapprox_bound {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p) :
    |irreducibleMonicProportion p n - (n : ℝ)⁻¹| ≤ 4 * (p : ℝ) ^ (-(n : ℝ) / 2) := by
  classical
  have hp : p.Prime := Fact.out
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop
    exact hp.ne_one hcop
  let e₁ : (Fin n → ZMod (p ^ 1)) ≃ (Fin n → ZMod p) :=
    Equiv.piCongrRight fun _ ↦ (zmodOneEquiv p).toEquiv
  let red : (Fin n → ℤ_[p]) → (Fin n → ZMod p) := fun c i ↦ PadicInt.toZMod (c i)
  let red₁ : (Fin n → ℤ_[p]) → (Fin n → ZMod (p ^ 1)) := fun c i ↦ PadicInt.toZModPow 1 (c i)
  have hred_eq : ∀ c : Fin n → ℤ_[p], red c = e₁ (red₁ c) := fun c ↦ by
    ext i
    exact (zmodOneEquiv_toZModPow_one (c i)).symm
  let S_irr : Finset (Fin n → ZMod p) :=
    Finset.univ.filter fun r ↦ Irreducible (monicOfCoeff r)
  let S_cop : Finset (Fin n → ZMod p) :=
    Finset.univ.filter fun r ↦ ∃ g₀ h₀ : (ZMod p)[X],
      g₀.Monic ∧ h₀.Monic ∧ IsCoprime g₀ h₀ ∧
      1 ≤ g₀.natDegree ∧ 1 ≤ h₀.natDegree ∧ monicOfCoeff r = g₀ * h₀
  let S_pow_upper : Finset (Fin n → ZMod p) :=
    n.properDivisors.biUnion fun d ↦
      (monicIrreduciblesFinset (ZMod p) d).image fun π ↦ fun i : Fin n ↦
        (π ^ (n / d)).coeff (i : ℕ)
  have hS_irr_card : S_irr.card = monicIrreducibleCount (ZMod p) n := by
    rw [← card_monicIrreduciblesFinset (ZMod p) n]
    refine Finset.card_bij (fun r _ ↦ monicOfCoeff r) (fun r hr ↦ ?_)
      (fun r₁ _ r₂ _ h ↦ (monicOfCoeff_inj r₁ r₂).mp h) (fun f hf ↦ ?_)
    · rw [Finset.mem_filter] at hr
      exact mem_monicIrreduciblesFinset.mpr ⟨monic_monicOfCoeff r, hr.2, natDegree_monicOfCoeff r⟩
    · obtain ⟨hfmon, hfirr, hfdeg⟩ := mem_monicIrreduciblesFinset.mp hf
      refine ⟨fun i ↦ f.coeff (i : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rwa [monicOfCoeff_coeff hfmon hfdeg]
      · exact monicOfCoeff_coeff hfmon hfdeg
  have hS_sub : Finset.univ \ S_cop ⊆ S_irr ∪ S_pow_upper := by
    intro r hr
    rw [Finset.mem_sdiff, Finset.mem_filter] at hr
    by_cases hirr : Irreducible (monicOfCoeff r)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hirr⟩)
    · refine Finset.mem_union_right _ ?_
      set f₀ := monicOfCoeff r
      have hf₀ : f₀.Monic := monic_monicOfCoeff r
      have hf₀_deg : f₀.natDegree = n := natDegree_monicOfCoeff r
      have hnu : ¬ IsUnit f₀ := fun hu ↦ by
        have h0 := natDegree_eq_zero_of_isUnit hu
        omega
      have hsub : Subsingleton f₀.Factors := by
        by_contra hnsub
        exact hr.2 ⟨Finset.mem_univ _,
          exists_coprime_monic_mul_of_not_subsingleton_factors hf₀ hnsub⟩
      obtain ⟨q, hq, e, hqf⟩ := Factors.subsingleton_iff_exists_associated_pow.mp hsub
      obtain ⟨π⟩ := Factors.nonempty hnu
      have hπq : (π : (ZMod p)[X]) ∣ q :=
        π.prime.dvd_of_dvd_pow (π.dvd.trans hqf.symm.dvd)
      have hassoc_πq : Associated (π : (ZMod p)[X]) q :=
        π.irreducible.associated_of_dvd hq hπq
      have hf₀_eq : (π : (ZMod p)[X]) ^ e = f₀ :=
        eq_of_monic_of_associated (π.monic.pow e) hf₀ ((associated_pow e hassoc_πq).trans hqf)
      set d := (π : (ZMod p)[X]).natDegree
      have hd_pos : 1 ≤ d := π.irreducible.natDegree_pos
      have hed : e * d = n := by
        rw [← hf₀_deg, ← hf₀_eq, natDegree_pow']
        simp [π.monic.leadingCoeff]
      have hd_ne_n : d ≠ n := by
        intro hdn
        have he1 : e = 1 := Nat.eq_of_mul_eq_mul_right hn_pos (by simpa [hdn] using hed)
        rw [he1, pow_one] at hf₀_eq
        exact hirr (hf₀_eq ▸ π.irreducible)
      have hd_dvd : d ∣ n := ⟨e, by rw [mul_comm, hed]⟩
      have hd_prop : d ∈ n.properDivisors :=
        Nat.mem_properDivisors.mpr ⟨hd_dvd, lt_of_le_of_ne (Nat.le_of_dvd hn_pos hd_dvd) hd_ne_n⟩
      have he_eq : e = n / d := (Nat.mul_div_cancel e hd_pos).symm.trans (by rw [hed])
      rw [Finset.mem_biUnion]
      refine ⟨d, hd_prop, Finset.mem_image.mpr ⟨(π : (ZMod p)[X]), ?_, ?_⟩⟩
      · exact mem_monicIrreduciblesFinset.mpr ⟨π.monic, π.irreducible, rfl⟩
      · ext i
        rw [← he_eq, hf₀_eq]
        exact coeff_monicOfCoeff r i
  have hS_pow_card :
      S_pow_upper.card ≤ ∑ d ∈ n.properDivisors, monicIrreducibleCount (ZMod p) d := by
    calc S_pow_upper.card
        ≤ ∑ d ∈ n.properDivisors,
            ((monicIrreduciblesFinset (ZMod p) d).image
              (fun π ↦ fun i : Fin n ↦ (π ^ (n / d)).coeff (i : ℕ))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ d ∈ n.properDivisors, (monicIrreduciblesFinset (ZMod p) d).card :=
          Finset.sum_le_sum fun d _ ↦ Finset.card_image_le
      _ = ∑ d ∈ n.properDivisors, monicIrreducibleCount (ZMod p) d :=
          Finset.sum_congr rfl fun d _ ↦ card_monicIrreduciblesFinset (ZMod p) d
  let T_irr : Finset (Fin n → ZMod (p ^ 1)) := S_irr.map e₁.symm.toEmbedding
  let T_not_cop : Finset (Fin n → ZMod (p ^ 1)) := (Finset.univ \ S_cop).map e₁.symm.toEmbedding
  have hpre_irr : red₁ ⁻¹' (T_irr : Set (Fin n → ZMod (p ^ 1))) ⊆ irreducibleMonicSet p n := by
    intro c hc
    rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_map] at hc
    obtain ⟨r, hr, hrc⟩ := hc
    have hred_c : red c = r := by
      rw [hred_eq c, ← hrc]
      simp
    rw [Finset.mem_filter] at hr
    have hred_fun : (fun i : Fin n ↦ PadicInt.toZMod (c i)) = r := hred_c
    have hmap_irr : Irreducible ((monicOfCoeff c).map PadicInt.toZMod) := by
      rw [map_monicOfCoeff, hred_fun]
      exact hr.2
    rw [mem_irreducibleMonicSet]
    exact irreducible_of_monic_of_irreducible_map_toZMod (monic_monicOfCoeff c)
      (by rw [natDegree_monicOfCoeff]; exact hn_pos) hmap_irr
  have hpre_not_cop :
      irreducibleMonicSet p n ⊆ red₁ ⁻¹' (T_not_cop : Set (Fin n → ZMod (p ^ 1))) := by
    intro c hc
    by_contra hnot
    have hmem_cop : red c ∈ S_cop := by
      by_contra hncop
      apply hnot
      rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_map]
      exact ⟨red c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hncop⟩,
        e₁.symm_apply_eq.mpr (hred_eq c)⟩
    obtain ⟨_, g₀, h₀, hg₀, hh₀, hcop₀, hg₀1, hh₀1, hfac⟩ := Finset.mem_filter.mp hmem_cop
    have hmap : (monicOfCoeff c).map PadicInt.toZMod = g₀ * h₀ := by
      rw [map_monicOfCoeff]
      exact hfac
    exact not_irreducible_of_map_toZMod_eq_mul_isCoprime (monic_monicOfCoeff c)
      hg₀ hh₀ hcop₀ hg₀1 hh₀1 hmap (mem_irreducibleMonicSet.mp hc)
  have hp_ne0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_inv_top : (p : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hp_ne0
  have hmeas_low_enn :
      (monicIrreducibleCount (ZMod p) n : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ n ≤
        padicIntPiHaar p n (irreducibleMonicSet p n) := by
    have h : padicIntPiHaar p n (red₁ ⁻¹' (T_irr : Set (Fin n → ZMod (p ^ 1)))) ≤
        padicIntPiHaar p n (irreducibleMonicSet p n) :=
      measure_mono hpre_irr
    rw [padicIntPiHaar_preimage_toZModPow 1 T_irr, Finset.card_map, hS_irr_card, mul_one] at h
    exact h
  have hmeas_high_enn :
      padicIntPiHaar p n (irreducibleMonicSet p n) ≤
        ((monicIrreducibleCount (ZMod p) n +
          ∑ d ∈ n.properDivisors, monicIrreducibleCount (ZMod p) d : ℕ) : ℝ≥0∞) *
          (p : ℝ≥0∞)⁻¹ ^ n := by
    have h : padicIntPiHaar p n (irreducibleMonicSet p n) ≤
        padicIntPiHaar p n (red₁ ⁻¹' (T_not_cop : Set (Fin n → ZMod (p ^ 1)))) :=
      measure_mono hpre_not_cop
    rw [padicIntPiHaar_preimage_toZModPow 1 T_not_cop, Finset.card_map, mul_one] at h
    have hcard_le : (Finset.univ \ S_cop).card ≤
        monicIrreducibleCount (ZMod p) n +
          ∑ d ∈ n.properDivisors, monicIrreducibleCount (ZMod p) d := by
      calc (Finset.univ \ S_cop).card
          ≤ (S_irr ∪ S_pow_upper).card := Finset.card_le_card hS_sub
        _ ≤ S_irr.card + S_pow_upper.card := Finset.card_union_le S_irr S_pow_upper
        _ ≤ monicIrreducibleCount (ZMod p) n +
            ∑ d ∈ n.properDivisors, monicIrreducibleCount (ZMod p) d :=
          add_le_add hS_irr_card.le hS_pow_card
    exact h.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (zero_le : (0 : ℝ≥0∞) ≤ _))
  set N := monicIrreducibleCount (ZMod p) n
  set E := ∑ d ∈ n.properDivisors, monicIrreducibleCount (ZMod p) d
  have hlow : (N : ℝ) * (p : ℝ)⁻¹ ^ n ≤ irreducibleMonicProportion p n := by
    have h := ENNReal.toReal_mono (measure_ne_top (padicIntPiHaar p n) _) hmeas_low_enn
    simpa [irreducibleMonicProportion_def] using h
  have hhigh : irreducibleMonicProportion p n ≤ ((N + E : ℕ) : ℝ) * (p : ℝ)⁻¹ ^ n := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hp_inv_top))
      hmeas_high_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← irreducibleMonicProportion_def] at h
    exact h
  have hhigh' :
      irreducibleMonicProportion p n ≤ (N : ℝ) * (p : ℝ)⁻¹ ^ n + (E : ℝ) * (p : ℝ)⁻¹ ^ n := by
    have hcast : ((N + E : ℕ) : ℝ) * (p : ℝ)⁻¹ ^ n =
        (N : ℝ) * (p : ℝ)⁻¹ ^ n + (E : ℝ) * (p : ℝ)⁻¹ ^ n := by
      push_cast
      ring
    linarith [hhigh, hcast]
  have hE_nonneg : 0 ≤ (E : ℝ) * (p : ℝ)⁻¹ ^ n := by positivity
  have habs_split :
      |irreducibleMonicProportion p n - (n : ℝ)⁻¹| ≤
        |(N : ℝ) * (p : ℝ)⁻¹ ^ n - (n : ℝ)⁻¹| + (E : ℝ) * (p : ℝ)⁻¹ ^ n := by
    rw [abs_le]
    obtain ⟨h1, h2⟩ := abs_le.mp (le_refl |(N : ℝ) * (p : ℝ)⁻¹ ^ n - (n : ℝ)⁻¹|)
    constructor <;> linarith
  have hmoeb : (n : ℝ) * (N : ℝ) - (p : ℝ) ^ n =
      ∑ d ∈ n.properDivisors, (μ (n / d) : ℝ) * (p : ℝ) ^ d := by
    have hz := mul_monicIrreducibleCount_eq_sum_moebius_divisors (ZMod p) hn_pos
    rw [Nat.card_zmod, ← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons,
      Nat.div_self hn_pos, ArithmeticFunction.moebius_apply_one, one_mul] at hz
    have hr := congrArg (Int.cast : ℤ → ℝ) hz
    push_cast at hr
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  have hnpn_pos : (0 : ℝ) < (n : ℝ) * (p : ℝ) ^ n := mul_pos hn_pos_real hpn_pos
  have hterm1 :
      |(N : ℝ) * (p : ℝ)⁻¹ ^ n - (n : ℝ)⁻¹| ≤
        (∑ d ∈ n.properDivisors, (p : ℝ) ^ d) * (p : ℝ)⁻¹ ^ n := by
    have heq : (N : ℝ) * (p : ℝ)⁻¹ ^ n - (n : ℝ)⁻¹ =
        ((n : ℝ) * (N : ℝ) - (p : ℝ) ^ n) / ((n : ℝ) * (p : ℝ) ^ n) := by
      have hn0 : (n : ℝ) ≠ 0 := hn_pos_real.ne'
      have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
      rw [inv_pow]
      field_simp
    have habs_moeb : |(n : ℝ) * (N : ℝ) - (p : ℝ) ^ n| ≤ ∑ d ∈ n.properDivisors, (p : ℝ) ^ d := by
      rw [hmoeb]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hp_pos.le d)]
      have hmu : |(μ (n / d) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n / d)
      exact mul_le_of_le_one_left (pow_nonneg hp_pos.le d) hmu
    rw [heq, abs_div, abs_of_pos hnpn_pos]
    calc |(n : ℝ) * (N : ℝ) - (p : ℝ) ^ n| / ((n : ℝ) * (p : ℝ) ^ n)
        ≤ (∑ d ∈ n.properDivisors, (p : ℝ) ^ d) / ((n : ℝ) * (p : ℝ) ^ n) :=
          div_le_div_of_nonneg_right habs_moeb hnpn_pos.le
      _ ≤ (∑ d ∈ n.properDivisors, (p : ℝ) ^ d) / (1 * (p : ℝ) ^ n) := by
          refine div_le_div_of_nonneg_left
            (Finset.sum_nonneg fun d _ ↦ pow_nonneg hp_pos.le d) (by simpa using hpn_pos) ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn_pos) hpn_pos.le
      _ = (∑ d ∈ n.properDivisors, (p : ℝ) ^ d) * (p : ℝ)⁻¹ ^ n := by
          rw [one_mul, inv_pow, div_eq_mul_inv]
  have hE_le : (E : ℝ) ≤ ∑ d ∈ n.properDivisors, (p : ℝ) ^ d := by
    have hE_nat : E ≤ ∑ d ∈ n.properDivisors, p ^ d := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 hn_pos
      calc monicIrreducibleCount (ZMod p) d
          ≤ d * monicIrreducibleCount (ZMod p) d := Nat.le_mul_of_pos_left _ hd_pos
        _ ≤ Nat.card (ZMod p) ^ d := mul_monicIrreducibleCount_le_natCard_pow (ZMod p) hd_pos
        _ = p ^ d := by rw [Nat.card_zmod]
    have hE_real : (E : ℝ) ≤ ((∑ d ∈ n.properDivisors, p ^ d : ℕ) : ℝ) := by
      exact_mod_cast hE_nat
    simpa using hE_real
  have hterm2 :
      (E : ℝ) * (p : ℝ)⁻¹ ^ n ≤ (∑ d ∈ n.properDivisors, (p : ℝ) ^ d) * (p : ℝ)⁻¹ ^ n :=
    mul_le_mul_of_nonneg_right hE_le (pow_nonneg (inv_nonneg.mpr hp_pos.le) n)
  have hsum_prop :
      ∑ d ∈ n.properDivisors, (p : ℝ) ^ d ≤ 2 * (p : ℝ) ^ (n / 2) := by
    have hsub : n.properDivisors ⊆ Finset.range (n / 2 + 1) := by
      intro d hd
      rw [Nat.mem_properDivisors] at hd
      rw [Finset.mem_range, Nat.lt_succ_iff]
      obtain ⟨k, hk⟩ := hd.1
      rcases k with _ | _ | k
      · omega
      · omega
      · exact (Nat.le_div_iff_mul_le two_pos).mpr
          (calc d * 2 ≤ d * (k + 2) := Nat.mul_le_mul_left d (by omega)
            _ = n := hk.symm)
    have h1 : ∑ d ∈ n.properDivisors, (p : ℝ) ^ d ≤
        ∑ d ∈ Finset.range (n / 2 + 1), (p : ℝ) ^ d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hp_pos.le _
    exact h1.trans (sum_range_pow_le_two_mul_pow hp.two_le (n / 2))
  have hp_one_le : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hrpow_le : (p : ℝ) ^ (n / 2) ≤ (p : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast (p : ℝ) (n / 2)]
    refine Real.rpow_le_rpow_of_exponent_le hp_one_le ?_
    rw [le_div_iff₀ two_pos]
    exact_mod_cast (Nat.div_mul_le_self n 2)
  have hrpow_div : (p : ℝ) ^ ((n : ℝ) / 2) * (p : ℝ)⁻¹ ^ n = (p : ℝ) ^ (-(n : ℝ) / 2) := by
    rw [inv_pow, ← div_eq_mul_inv, ← Real.rpow_natCast (p : ℝ) n, ← Real.rpow_sub hp_pos]
    ring_nf
  calc |irreducibleMonicProportion p n - (n : ℝ)⁻¹|
      ≤ |(N : ℝ) * (p : ℝ)⁻¹ ^ n - (n : ℝ)⁻¹| + (E : ℝ) * (p : ℝ)⁻¹ ^ n := habs_split
    _ ≤ (∑ d ∈ n.properDivisors, (p : ℝ) ^ d) * (p : ℝ)⁻¹ ^ n +
        (∑ d ∈ n.properDivisors, (p : ℝ) ^ d) * (p : ℝ)⁻¹ ^ n := add_le_add hterm1 hterm2
    _ = 2 * ((∑ d ∈ n.properDivisors, (p : ℝ) ^ d) * (p : ℝ)⁻¹ ^ n) := by ring
    _ ≤ 2 * ((2 * (p : ℝ) ^ (n / 2)) * (p : ℝ)⁻¹ ^ n) := by
        gcongr
    _ = 4 * ((p : ℝ) ^ (n / 2) * (p : ℝ)⁻¹ ^ n) := by ring
    _ ≤ 4 * ((p : ℝ) ^ ((n : ℝ) / 2) * (p : ℝ)⁻¹ ^ n) := by
        gcongr
    _ = 4 * (p : ℝ) ^ (-(n : ℝ) / 2) := by rw [hrpow_div]

/-- Asymptotic estimate `I = 1 / n + O(p ^ (-n / 2))` as `n → ∞` over integers coprime to `p`. -/
theorem theoremapprox (p : ℕ) [Fact p.Prime] :
    (fun n : ℕ ↦ irreducibleMonicProportion p n - (n : ℝ)⁻¹) =O[
      Filter.atTop ⊓ Filter.principal {n : ℕ | Nat.Coprime n p}]
      (fun n : ℕ ↦ (p : ℝ) ^ (-(n : ℝ) / 2)) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  rw [Filter.eventually_inf_principal]
  refine Filter.Eventually.of_forall fun n hn ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
  exact theoremapprox_bound hn

end TheoremApprox

/-! ### 2. Reduction Outside the Newton Diagonal (`Lemma \ref{lemmaS}`) -/

section NewtonDiagonal

/-- Set of traceless coefficient tuples `c : Fin (n - 1) → ℤ_[p]` whose Newton polygon lies on or
above the diagonal line from `(0, n)` to `(n, 0)`, i.e., `p ^ (n - i) ∣ c i` for all `i`. -/
def aboveNewtonDiagonalSet (p n : ℕ) [Fact p.Prime] : Set (Fin (n - 1) → ℤ_[p]) :=
  {c | ∀ i : Fin (n - 1), (p : ℤ_[p]) ^ (n - (i : ℕ)) ∣ c i}

@[simp]
theorem mem_aboveNewtonDiagonalSet {p n : ℕ} [Fact p.Prime] {c : Fin (n - 1) → ℤ_[p]} :
    c ∈ aboveNewtonDiagonalSet p n ↔ ∀ i : Fin (n - 1), (p : ℤ_[p]) ^ (n - (i : ℕ)) ∣ c i :=
  Iff.rfl

private theorem aboveNewtonDiagonalSet_eq_pi (p n : ℕ) [Fact p.Prime] :
    aboveNewtonDiagonalSet p n =
      Set.univ.pi fun i : Fin (n - 1) ↦ {x : ℤ_[p] | (p : ℤ_[p]) ^ (n - (i : ℕ)) ∣ x} := by
  ext c
  simp [aboveNewtonDiagonalSet]

private theorem measurableSet_dvd_pow (p k : ℕ) [Fact p.Prime] :
    MeasurableSet {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} := by
  have heq : {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} = PadicInt.toZModPow k ⁻¹' {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [heq]
  exact measurableSet_toZModPow_preimage_singleton k 0

/-- The Newton diagonal set `aboveNewtonDiagonalSet p n` is Borel measurable. -/
theorem measurableSet_aboveNewtonDiagonalSet (p n : ℕ) [Fact p.Prime] :
    MeasurableSet (aboveNewtonDiagonalSet p n) := by
  rw [aboveNewtonDiagonalSet_eq_pi]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_dvd_pow p (n - (i : ℕ))

private theorem sum_fin_sub_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin (n - 1), (n - (i : ℕ)) = n * (n + 1) / 2 - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hsum_range : ∀ k : ℕ,
      ∑ i ∈ Finset.range k, (k + 1 - i) = (k + 1) * (k + 2) / 2 - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, ih]
      obtain ⟨q, hq⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1))
      have hdiv1 : (k + 1) * (k + 2) / 2 = q := by
        rw [hq, Nat.mul_div_cancel_left q two_pos]
      have hprod2 : (k + 1 + 1) * (k + 1 + 2) = 2 * (q + (k + 2)) := by
        calc (k + 1 + 1) * (k + 1 + 2)
            = (k + 1) * (k + 2) + 2 * (k + 2) := by ring
          _ = 2 * q + 2 * (k + 2) := by rw [hq]
          _ = 2 * (q + (k + 2)) := by ring
      have hdiv2 : (k + 1 + 1) * (k + 1 + 2) / 2 = q + (k + 2) := by
        rw [hprod2, Nat.mul_div_cancel_left _ two_pos]
      have hq1 : 1 ≤ q := by nlinarith
      rw [hdiv1, hdiv2]
      omega
  have hfin : ∑ i : Fin (m + 1 - 1), (m + 1 - (i : ℕ)) = ∑ i ∈ Finset.range m, (m + 1 - i) := by
    simpa [Nat.add_sub_cancel] using (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ m + 1 - i) m)
  rw [hfin, hsum_range m]

/-- Haar measure of `aboveNewtonDiagonalSet p n` in `Fin (n - 1) → ℤ_[p]` for `2 ≤ n`. -/
theorem padicIntPiHaar_aboveNewtonDiagonalSet {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) :
    padicIntPiHaar p (n - 1) (aboveNewtonDiagonalSet p n) =
      (p : ℝ≥0∞)⁻¹ ^ (n * (n + 1) / 2 - 1) := by
  have heq : aboveNewtonDiagonalSet p n =
      Set.univ.pi fun i : Fin (n - 1) ↦
        PadicInt.toZModPow (n - (i : ℕ)) ⁻¹'
          (({0} : Finset (ZMod (p ^ (n - (i : ℕ))))) : Set (ZMod (p ^ (n - (i : ℕ))))) := by
    ext c
    simp only [mem_aboveNewtonDiagonalSet, Set.mem_univ_pi, Set.mem_preimage, Finset.coe_singleton,
      Set.mem_singleton_iff, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [heq, padicIntPiHaar_pi_toZModPow]
  simp only [Finset.card_singleton, Nat.cast_one, one_mul, Finset.prod_pow_eq_pow_sum,
    sum_fin_sub_eq (by omega : 1 ≤ n)]

/-- Haar measure of the complement `(aboveNewtonDiagonalSet p n)ᶜ` for `2 ≤ n`. -/
theorem padicIntPiHaar_compl_aboveNewtonDiagonalSet {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) :
    padicIntPiHaar p (n - 1) (aboveNewtonDiagonalSet p n)ᶜ =
      1 - (p : ℝ≥0∞)⁻¹ ^ (n * (n + 1) / 2 - 1) := by
  rw [measure_compl (measurableSet_aboveNewtonDiagonalSet p n)
    (measure_ne_top (padicIntPiHaar p (n - 1)) _),
    measure_univ, padicIntPiHaar_aboveNewtonDiagonalSet hn]

/-- Scaling map `c ↦ (p ^ (n - i) * c i)` mapping `Fin (n - 1) → ℤ_[p]` bijectively onto
`aboveNewtonDiagonalSet p n`. -/
noncomputable def newtonScaleUp (p n : ℕ) [Fact p.Prime] :
    (Fin (n - 1) → ℤ_[p]) → (Fin (n - 1) → ℤ_[p]) :=
  fun c i ↦ (p : ℤ_[p]) ^ (n - (i : ℕ)) * c i

/-- Definitional unfolding for `newtonScaleUp`. -/
theorem newtonScaleUp_def (p n : ℕ) [Fact p.Prime] (c : Fin (n - 1) → ℤ_[p]) :
    newtonScaleUp p n c = fun i : Fin (n - 1) ↦ (p : ℤ_[p]) ^ (n - (i : ℕ)) * c i :=
  rfl

/-- Polynomial scaling identity relating `tracelessMonicOfCoeff n (newtonScaleUp p n c)` to
`tracelessMonicOfCoeff n c` over `ℚ_[p]`. -/
theorem tracelessMonicOfCoeff_newtonScaleUp {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (c : Fin (n - 1) → ℤ_[p]) :
    ((tracelessMonicOfCoeff n (newtonScaleUp p n c)).map (algebraMap ℤ_[p] ℚ_[p])).comp
        (C (p : ℚ_[p]) * X) =
      C ((p : ℚ_[p]) ^ n) *
        ((tracelessMonicOfCoeff n c).map (algebraMap ℤ_[p] ℚ_[p])) := by
  ext k
  rw [Polynomial.comp_C_mul_X_coeff, coeff_C_mul, coeff_map, coeff_map]
  rcases lt_trichotomy k (n - 1) with hk | rfl | hk
  · have hk_lt : k < n := lt_of_lt_of_le hk (Nat.sub_le n 1)
    rw [coeff_tracelessMonicOfCoeff_lt (newtonScaleUp p n c) ⟨k, hk⟩,
      coeff_tracelessMonicOfCoeff_lt c ⟨k, hk⟩, newtonScaleUp_def]
    simp only [map_mul, map_pow, map_natCast]
    rw [mul_comm ((p : ℚ_[p]) ^ (n - k)), mul_assoc, ← pow_add, Nat.sub_add_cancel hk_lt.le,
      mul_comm]
  · rw [coeff_tracelessMonicOfCoeff_sub_one hn, coeff_tracelessMonicOfCoeff_sub_one hn]
    simp
  · rcases eq_or_lt_of_le (show n ≤ k by omega) with rfl | hnk
    · rw [tracelessMonicOfCoeff_def, tracelessMonicOfCoeff_def, coeff_monicOfCoeff_self,
        coeff_monicOfCoeff_self]
      simp
    · have hdeg1 : (tracelessMonicOfCoeff n (newtonScaleUp p n c)).natDegree = n :=
        natDegree_tracelessMonicOfCoeff n _
      have hdeg2 : (tracelessMonicOfCoeff n c).natDegree = n :=
        natDegree_tracelessMonicOfCoeff n _
      rw [coeff_eq_zero_of_natDegree_lt (hdeg1.symm ▸ hnk),
        coeff_eq_zero_of_natDegree_lt (hdeg2.symm ▸ hnk)]
      simp

/-- Direct polynomial scaling formula for
`(tracelessMonicOfCoeff n (newtonScaleUp p n c)).map (algebraMap ℤ_[p] ℚ_[p])` in terms of
`C (p : ℚ_[p])⁻¹ * X`. -/
theorem tracelessMonicOfCoeff_newtonScaleUp_eq {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (c : Fin (n - 1) → ℤ_[p]) :
    (tracelessMonicOfCoeff n (newtonScaleUp p n c)).map (algebraMap ℤ_[p] ℚ_[p]) =
      C ((p : ℚ_[p]) ^ n) *
        ((tracelessMonicOfCoeff n c).map (algebraMap ℤ_[p] ℚ_[p])).comp
          (C (p : ℚ_[p])⁻¹ * X) := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h := congrArg (fun P : ℚ_[p][X] ↦ P.comp (C (p : ℚ_[p])⁻¹ * X))
    (tracelessMonicOfCoeff_newtonScaleUp hn c)
  rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hp_ne,
    C_1, one_mul, comp_X, mul_comp, C_comp] at h
  exact h

private theorem isUnit_comp_C_mul_X_iff {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (P : K[X]) :
    IsUnit (P.comp (C a * X)) ↔ IsUnit P := by
  have hinv : ∀ (b : K), b ≠ 0 → ∀ Q : K[X], (Q.comp (C b * X)).comp (C b⁻¹ * X) = Q := by
    intro b hb Q
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hb, C_1, one_mul, comp_X]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨⟨(u : K[X]).comp (C a⁻¹ * X), ((u⁻¹ : K[X]ˣ) : K[X]).comp (C a⁻¹ * X),
    by rw [← mul_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_comp],
    by rw [← mul_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_comp]⟩, ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨⟨(u : K[X]).comp (C a * X), ((u⁻¹ : K[X]ˣ) : K[X]).comp (C a * X),
      by rw [← mul_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_comp],
      by rw [← mul_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_comp]⟩, ?_⟩⟩
  · change (u : K[X]).comp (C a⁻¹ * X) = P
    rw [hu, hinv a ha P]
  · change (u : K[X]).comp (C a * X) = P.comp (C a * X)
    rw [hu]

private theorem irreducible_comp_C_mul_X_iff {K : Type*} [Field K] {a : K} (ha : a ≠ 0)
    (P : K[X]) :
    Irreducible (P.comp (C a * X)) ↔ Irreducible P := by
  suffices h : ∀ (b : K), b ≠ 0 → ∀ Q : K[X], Irreducible Q → Irreducible (Q.comp (C b * X)) from
    ⟨fun hP ↦ by
      have h1 := h a⁻¹ (inv_ne_zero ha) _ hP
      rwa [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ ha, C_1, one_mul, comp_X] at h1,
      h a ha P⟩
  intro b hb Q hQ
  refine ⟨(isUnit_comp_C_mul_X_iff hb Q).not.mpr hQ.not_isUnit, fun p q hpq ↦ ?_⟩
  have hQ_eq : Q = p.comp (C b⁻¹ * X) * q.comp (C b⁻¹ * X) := by
    rw [← mul_comp, ← hpq, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hb, C_1, one_mul, comp_X]
  exact (hQ.isUnit_or_isUnit hQ_eq).imp
    (isUnit_comp_C_mul_X_iff (inv_ne_zero hb) p).mp
    (isUnit_comp_C_mul_X_iff (inv_ne_zero hb) q).mp

/-- `newtonScaleUp p n` preserves irreducibility of `tracelessMonicOfCoeff n c`. -/
theorem irreducible_tracelessMonicOfCoeff_newtonScaleUp_iff {p n : ℕ} [Fact p.Prime]
    (c : Fin (n - 1) → ℤ_[p]) :
    Irreducible (tracelessMonicOfCoeff n (newtonScaleUp p n c)) ↔
      Irreducible (tracelessMonicOfCoeff n c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc0 : newtonScaleUp p 0 c = c := funext fun i ↦ Fin.elim0 i
    rw [hc0]
  · have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [irreducible_iff_irreducible_map_padic (monic_tracelessMonicOfCoeff n _),
      irreducible_iff_irreducible_map_padic (monic_tracelessMonicOfCoeff n c),
      ← irreducible_comp_C_mul_X_iff hp_ne
        ((tracelessMonicOfCoeff n (newtonScaleUp p n c)).map (algebraMap ℤ_[p] ℚ_[p])),
      tracelessMonicOfCoeff_newtonScaleUp hn c]
    have hu : IsUnit (C ((p : ℚ_[p]) ^ n)) :=
      (IsUnit.mk0 ((p : ℚ_[p]) ^ n) (pow_ne_zero n hp_ne)).map C
    exact (associated_unit_mul_left _ _ hu).irreducible_iff

/-- Preimage of `tracelessIrreducibleMonicSet p n ∩ aboveNewtonDiagonalSet p n` under
`newtonScaleUp p n` equals `tracelessIrreducibleMonicSet p n`. -/
theorem newtonScaleUp_preimage_inter_aboveNewtonDiagonalSet (p n : ℕ) [Fact p.Prime] :
    newtonScaleUp p n ⁻¹' (tracelessIrreducibleMonicSet p n ∩ aboveNewtonDiagonalSet p n) =
      tracelessIrreducibleMonicSet p n := by
  ext c
  simp only [Set.mem_preimage, Set.mem_inter_iff, mem_tracelessIrreducibleMonicSet,
    mem_aboveNewtonDiagonalSet, irreducible_tracelessMonicOfCoeff_newtonScaleUp_iff]
  refine and_iff_left fun i ↦ ?_
  rw [newtonScaleUp_def]
  exact dvd_mul_right _ _

private theorem isOpen_dvd_pow (p k : ℕ) [Fact p.Prime] :
    IsOpen {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} := by
  refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
  refine ⟨(p : ℝ) ^ (-(k : ℤ)), zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _,
    fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hyx : (p : ℤ_[p]) ^ k ∣ y - x := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact hy.le
  simpa using dvd_add hyx hx

private theorem isTopologicalBasis_cylinders_one (p : ℕ) [Fact p.Prime] :
    TopologicalSpace.IsTopologicalBasis
      {s : Set ℤ_[p] | ∃ (r : ℕ) (a : ZMod (p ^ r)), s = PadicInt.toZModPow r ⁻¹' {a}} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro s ⟨r, a, rfl⟩
    obtain ⟨x, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow r) a
    have heq : PadicInt.toZModPow r ⁻¹' {PadicInt.toZModPow r x} =
        (fun y : ℤ_[p] ↦ y - x) ⁻¹' {z : ℤ_[p] | (p : ℤ_[p]) ^ r ∣ z} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
        sub_eq_zero]
    rw [heq]
    exact (isOpen_dvd_pow p r).preimage (continuous_id.sub continuous_const)
  · intro x U hx hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨r, hr⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨PadicInt.toZModPow r ⁻¹' {PadicInt.toZModPow r x},
      ⟨r, PadicInt.toZModPow r x, rfl⟩, rfl, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hker : y - x ∈ RingHom.ker (PadicInt.toZModPow r : ℤ_[p] →+* ZMod (p ^ r)) := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]
      exact hy
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hker
    exact hker.trans_lt hr

private theorem restrict_padicIntHaar_dvd_pow_eq_map (p k : ℕ) [Fact p.Prime] :
    (padicIntHaar p).restrict {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} =
      ((p : ℝ≥0∞)⁻¹ ^ k) • Measure.map (fun x : ℤ_[p] ↦ (p : ℤ_[p]) ^ k * x) (padicIntHaar p) := by
  have hp : p.Prime := Fact.out
  let mulP : ℤ_[p] → ℤ_[p] := fun x ↦ (p : ℤ_[p]) ^ k * x
  have hcont : Continuous mulP := continuous_const.mul continuous_id
  let C : Set (Set ℤ_[p]) :=
    {s | ∃ (r : ℕ) (a : ZMod (p ^ r)), s = PadicInt.toZModPow r ⁻¹' {a}}
  have hgen : (padicIntMeasurableSpace p) = MeasurableSpace.generateFrom C :=
    BorelSpace.measurable_eq.trans (isTopologicalBasis_cylinders_one p).borel_eq_generateFrom
  have hpi : IsPiSystem C := by
    rintro s₁ ⟨r₁, a₁, rfl⟩ s₂ ⟨r₂, a₂, rfl⟩ ⟨x, hx₁, hx₂⟩
    rcases le_total r₁ r₂ with hr | hr
    · refine ⟨r₂, a₂, ?_⟩
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        and_iff_right_iff_imp]
      intro hy₂
      have h1 := congrArg (ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₁))) hy₂
      have h2 := congrArg (ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₁))) hx₂
      simp only [ZMod.castHom_apply, PadicInt.cast_toZModPow r₁ r₂ hr] at h1 h2
      exact h1.trans (h2.symm.trans hx₁)
    · refine ⟨r₁, a₁, ?_⟩
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        and_iff_left_iff_imp]
      intro hy₁
      have h1 := congrArg (ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₂))) hy₁
      have h2 := congrArg (ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₂))) hx₁
      simp only [ZMod.castHom_apply, PadicInt.cast_toZModPow r₂ r₁ hr] at h1 h2
      exact h1.trans (h2.symm.trans hx₂)
  have huniv_eq :
      ((padicIntHaar p).restrict {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x}) Set.univ =
        (((p : ℝ≥0∞)⁻¹ ^ k) • Measure.map mulP (padicIntHaar p)) Set.univ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, padicIntHaar_dvd_pow k,
      smul_apply, smul_eq_mul, Measure.map_apply hcont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  refine MeasureTheory.ext_of_generate_finite C hgen hpi ?_ huniv_eq
  rintro s ⟨r, a, rfl⟩
  rw [Measure.restrict_apply (measurableSet_toZModPow_preimage_singleton r a), smul_apply,
    smul_eq_mul,
    Measure.map_apply hcont.measurable (measurableSet_toZModPow_preimage_singleton r a)]
  rcases le_or_gt r k with hrk | hkr
  · have hsub_zero : {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} ⊆ PadicInt.toZModPow r ⁻¹' {0} := by
      intro x hx
      rw [Set.mem_preimage, Set.mem_singleton_iff, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        Ideal.mem_span_singleton]
      exact (pow_dvd_pow (p : ℤ_[p]) hrk).trans hx
    rcases eq_or_ne a 0 with rfl | ha0
    · have hinter : PadicInt.toZModPow r ⁻¹' {0} ∩ {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} =
          {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} :=
        Set.inter_eq_right.mpr hsub_zero
      have hpre : mulP ⁻¹' (PadicInt.toZModPow r ⁻¹' {0}) = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact hsub_zero (dvd_mul_right _ _)
      rw [hinter, hpre, padicIntHaar_dvd_pow k, measure_univ, mul_one]
    · have hinter : PadicInt.toZModPow r ⁻¹' {a} ∩ {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hxa hxk
        have hx0 : PadicInt.toZModPow r x = 0 := hsub_zero hxk
        exact ha0 (hxa.symm.trans hx0)
      have hpre : mulP ⁻¹' (PadicInt.toZModPow r ⁻¹' {a}) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hxa
        have hx0 : PadicInt.toZModPow r (mulP x) = 0 := hsub_zero (dvd_mul_right _ _)
        exact ha0 (hxa.symm.trans hx0)
      rw [hinter, hpre, measure_empty, mul_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, r = k + m := ⟨r - k, (Nat.add_sub_cancel' hkr.le).symm⟩
    by_cases hex : ∃ y : ℤ_[p], PadicInt.toZModPow (k + m) (mulP y) = a
    · obtain ⟨y, rfl⟩ := hex
      have hsub_dvd : PadicInt.toZModPow (k + m) ⁻¹' {PadicInt.toZModPow (k + m) (mulP y)} ⊆
          {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} := by
        intro x hx
        have hker : x - mulP y ∈ Ideal.span {(p : ℤ_[p]) ^ (k + m)} := by
          rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
          exact hx
        rw [Ideal.mem_span_singleton] at hker
        have hdvd_sub : (p : ℤ_[p]) ^ k ∣ x - mulP y :=
          (pow_dvd_pow (p : ℤ_[p]) (Nat.le_add_right k m)).trans hker
        have hadd := dvd_add hdvd_sub (dvd_mul_right ((p : ℤ_[p]) ^ k) y)
        rwa [sub_add_cancel] at hadd
      have hinter :
          PadicInt.toZModPow (k + m) ⁻¹' {PadicInt.toZModPow (k + m) (mulP y)} ∩
            {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} =
          PadicInt.toZModPow (k + m) ⁻¹' {PadicInt.toZModPow (k + m) (mulP y)} :=
        Set.inter_eq_left.mpr hsub_dvd
      have hpre :
          mulP ⁻¹' (PadicInt.toZModPow (k + m) ⁻¹' {PadicInt.toZModPow (k + m) (mulP y)}) =
            PadicInt.toZModPow m ⁻¹' {PadicInt.toZModPow m y} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        conv_lhs =>
          rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
            Ideal.mem_span_singleton]
        conv_rhs =>
          rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
            Ideal.mem_span_singleton]
        dsimp only [mulP]
        rw [← mul_sub, pow_add]
        have hpk0 : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
        exact mul_dvd_mul_iff_left hpk0
      rw [hinter, hpre, padicIntHaar_toZModPow_singleton (k + m),
        padicIntHaar_toZModPow_singleton m, pow_add]
    · have hinter :
          PadicInt.toZModPow (k + m) ⁻¹' {a} ∩ {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro hxa ⟨y, rfl⟩
        exact hex ⟨y, hxa⟩
      have hpre : mulP ⁻¹' (PadicInt.toZModPow (k + m) ⁻¹' {a}) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hxa
        exact hex ⟨x, hxa⟩
      rw [hinter, hpre, measure_empty, mul_zero]

private theorem restrict_padicIntPiHaar_aboveNewtonDiagonalSet {p n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) :
    (padicIntPiHaar p (n - 1)).restrict (aboveNewtonDiagonalSet p n) =
      ((p : ℝ≥0∞)⁻¹ ^ (n * (n + 1) / 2 - 1)) •
        Measure.map (newtonScaleUp p n) (padicIntPiHaar p (n - 1)) := by
  have hcont : Continuous (newtonScaleUp p n) :=
    continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  rw [aboveNewtonDiagonalSet_eq_pi, padicIntPiHaar_def, Measure.restrict_pi_pi]
  refine Measure.pi_eq fun t ht ↦ ?_
  rw [smul_apply, smul_eq_mul,
    Measure.map_apply hcont.measurable (MeasurableSet.univ_pi ht)]
  have hpre : newtonScaleUp p n ⁻¹' Set.univ.pi t =
      Set.univ.pi fun i : Fin (n - 1) ↦
        (fun x : ℤ_[p] ↦ (p : ℤ_[p]) ^ (n - (i : ℕ)) * x) ⁻¹' t i := by
    ext c
    simp [newtonScaleUp]
  rw [hpre, Measure.pi_pi]
  have hterm : ∀ i : Fin (n - 1),
      ((padicIntHaar p).restrict {x : ℤ_[p] | (p : ℤ_[p]) ^ (n - (i : ℕ)) ∣ x}) (t i) =
        (p : ℝ≥0∞)⁻¹ ^ (n - (i : ℕ)) *
          padicIntHaar p ((fun x : ℤ_[p] ↦ (p : ℤ_[p]) ^ (n - (i : ℕ)) * x) ⁻¹' t i) := by
    intro i
    have hcont_i : Continuous (fun x : ℤ_[p] ↦ (p : ℤ_[p]) ^ (n - (i : ℕ)) * x) :=
      continuous_const.mul continuous_id
    rw [restrict_padicIntHaar_dvd_pow_eq_map p (n - (i : ℕ)), smul_apply, smul_eq_mul,
      Measure.map_apply hcont_i.measurable (ht i)]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_fin_sub_eq (by omega : 1 ≤ n)]

/-- Measure scaling identity for `tracelessIrreducibleMonicSet p n ∩ aboveNewtonDiagonalSet p n`. -/
theorem padicIntPiHaar_inter_aboveNewtonDiagonalSet {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) :
    padicIntPiHaar p (n - 1) (tracelessIrreducibleMonicSet p n ∩ aboveNewtonDiagonalSet p n) =
      (p : ℝ≥0∞)⁻¹ ^ (n * (n + 1) / 2 - 1) *
        padicIntPiHaar p (n - 1) (tracelessIrreducibleMonicSet p n) := by
  have hcont : Continuous (newtonScaleUp p n) :=
    continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  have hmeas_irr := measurableSet_tracelessIrreducibleMonicSet p n
  have hpre : newtonScaleUp p n ⁻¹' tracelessIrreducibleMonicSet p n =
      tracelessIrreducibleMonicSet p n := by
    ext c
    simp [irreducible_tracelessMonicOfCoeff_newtonScaleUp_iff]
  rw [← Measure.restrict_apply hmeas_irr, restrict_padicIntPiHaar_aboveNewtonDiagonalSet hn,
    smul_apply, smul_eq_mul, Measure.map_apply hcont.measurable hmeas_irr, hpre]

/-- Reduction of the traceless irreducible proportion to the complement of
`aboveNewtonDiagonalSet p n` for `2 ≤ n`. -/
theorem lemmaS_traceless {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) :
    tracelessIrreducibleMonicProportion p n =
      (padicIntPiHaar p (n - 1)
        (tracelessIrreducibleMonicSet p n \ aboveNewtonDiagonalSet p n)).toReal /
        (padicIntPiHaar p (n - 1) (aboveNewtonDiagonalSet p n)ᶜ).toReal := by
  have hp : p.Prime := Fact.out
  set m := padicIntPiHaar p (n - 1)
  set A := tracelessIrreducibleMonicSet p n
  set B := aboveNewtonDiagonalSet p n
  have hB_meas : MeasurableSet B := measurableSet_aboveNewtonDiagonalSet p n
  have hsplit : m A = m (A \ B) + m (A ∩ B) := (measure_sdiff_add_inter A hB_meas).symm
  have hinter : m (A ∩ B) = m B * m A := by
    rw [padicIntPiHaar_inter_aboveNewtonDiagonalSet hn, padicIntPiHaar_aboveNewtonDiagonalSet hn]
  have hcompl : m Bᶜ = 1 - m B := by
    rw [padicIntPiHaar_compl_aboveNewtonDiagonalSet hn, padicIntPiHaar_aboveNewtonDiagonalSet hn]
  have hB_le : m B ≤ 1 := (measure_mono (Set.subset_univ B)).trans_eq measure_univ
  have hAB_top : m (A \ B) ≠ ∞ := measure_ne_top m (A \ B)
  have hAiB_top : m (A ∩ B) ≠ ∞ := measure_ne_top m (A ∩ B)
  have hsplit_real : (m A).toReal = (m (A \ B)).toReal + (m B).toReal * (m A).toReal := by
    have h1 := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add hAB_top hAiB_top, hinter, ENNReal.toReal_mul] at h1
    exact h1
  have hcompl_real : (m Bᶜ).toReal = 1 - (m B).toReal := by
    have h1 := congrArg ENNReal.toReal hcompl
    rw [ENNReal.toReal_sub_of_le hB_le ENNReal.one_ne_top, ENNReal.toReal_one] at h1
    exact h1
  have hexp_pos : 1 ≤ n * (n + 1) / 2 - 1 := by
    have hprod : 6 ≤ n * (n + 1) := by nlinarith
    omega
  have hB_lt_one : (m B).toReal < 1 := by
    rw [padicIntPiHaar_aboveNewtonDiagonalSet hn]
    have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hinv_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt_one
    have hinv_nonneg : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
    have hpow_lt : (p : ℝ)⁻¹ ^ (n * (n + 1) / 2 - 1) < 1 :=
      pow_lt_one₀ hinv_nonneg hinv_lt_one (by omega)
    simpa using hpow_lt
  have hcompl_ne : (m Bᶜ).toReal ≠ 0 := by linarith
  rw [tracelessIrreducibleMonicProportion_def]
  change (m A).toReal = (m (A \ B)).toReal / (m Bᶜ).toReal
  rw [eq_div_iff hcompl_ne, hcompl_real]
  linarith

/-- Reduction of the monic irreducible proportion to the complement of `aboveNewtonDiagonalSet p n`
for `2 ≤ n` and `Nat.Coprime n p`. -/
theorem lemmaS {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) (hcop : Nat.Coprime n p) :
    irreducibleMonicProportion p n =
      (padicIntPiHaar p (n - 1)
        (tracelessIrreducibleMonicSet p n \ aboveNewtonDiagonalSet p n)).toReal /
        (padicIntPiHaar p (n - 1) (aboveNewtonDiagonalSet p n)ᶜ).toReal :=
  (lemmatrace hcop).trans (lemmaS_traceless hn)

end NewtonDiagonal

/-! ### 3. Shared Single-Slope Root Valuation and Irreducibility Engine -/

section SingleSlope

private theorem padicInt_norm_eq_zpow_neg_iff {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {k : ℕ} :
    ‖x‖ = (p : ℝ) ^ (-(k : ℤ)) ↔ (p : ℤ_[p]) ^ k ∣ x ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x := by
  have hp : p.Prime := Fact.out
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt_one
  simp only [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, not_le]
  constructor
  · intro hx
    refine ⟨hx.le, ?_⟩
    rw [hx]
    exact zpow_lt_zpow_right₀ hp_gt_one (by omega)
  · rintro ⟨hle, hgt⟩
    have hx_pos : 0 < ‖x‖ := (zpow_pos hp_pos _).trans hgt
    have hx0 : (x : ℚ_[p]) ≠ 0 := fun h0 ↦ by
      have hn0 : ‖x‖ = 0 := by simp [PadicInt.norm_def, h0]
      linarith
    have hnorm_val : ‖x‖ = (p : ℝ) ^ (-(x : ℚ_[p]).valuation) := by
      rw [PadicInt.norm_def]
      exact Padic.norm_eq_zpow_neg_valuation hx0
    rw [hnorm_val] at hle hgt ⊢
    have h1 : -((k + 1 : ℕ) : ℤ) < -(x : ℚ_[p]).valuation :=
      (zpow_lt_zpow_iff_right₀ hp_gt_one).mp hgt
    have h2 : -(x : ℚ_[p]).valuation ≤ -(k : ℤ) :=
      (zpow_le_zpow_iff_right₀ hp_gt_one).mp hle
    have hexp : -(x : ℚ_[p]).valuation = -(k : ℤ) := by omega
    rw [hexp]

private theorem norm_algExt_padicInt {p : ℕ} [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] (a : ℤ_[p]) :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
    ‖algebraMap ℚ_[p] L (algebraMap ℤ_[p] ℚ_[p] a)‖ = ‖a‖ := by
  dsimp only
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
  rw [TauCeti.algebraicExtensionNormedField_norm_algebraMap]
  change ((TauCeti.normalizedAbsoluteValue ℚ_[p] (a : ℚ_[p]) : NNReal) : ℝ) = ‖a‖
  rw [Padic.normalizedAbsoluteValue_eq_nnnorm]
  rfl

private theorem norm_add_eq_left_of_norm_lt {E : Type*} [NormedField E] [IsUltrametricDist E]
    {a b : E} (hab : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans (max_le le_rfl hab.le)) ?_
  have hmax : ‖a‖ ≤ max ‖a + b‖ ‖b‖ := by
    simpa [norm_neg] using IsUltrametricDist.norm_add_le_max (a + b) (-b)
  rcases le_max_iff.mp hmax with h | h
  · exact h
  · exact absurd (hab.trans_le h) (lt_irrefl _)

private theorem norm_sum_lt_of_forall_lt {E : Type*} [NormedField E] [IsUltrametricDist E]
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → E) {r : ℝ}
    (hf : ∀ i ∈ s, ‖f i‖ < r) :
    ‖∑ i ∈ s, f i‖ < r := by
  obtain ⟨b, hb⟩ := hs
  obtain ⟨M, hM_mem, hM_max⟩ := s.exists_max_image (fun i ↦ ‖f i‖) ⟨b, hb⟩
  have hle : ‖∑ i ∈ s, f i‖ ≤ ‖f M‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hM_max
  exact hle.trans_lt (hf M hM_mem)

private theorem multiset_prod_norm {E : Type*} [NormedField E] (s : Multiset E) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem multiset_prod_pow {R : Type*} [CommMonoid R] (s : Multiset R) (n : ℕ) :
    s.prod ^ n = (s.map (· ^ n)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [mul_pow, ih]

/-- **Single-slope root valuation theorem**: if `f : ℤ_[p][X]` is monic of degree `n ≥ 1` with
`v_p(f(0)) = e` and `v_p(f_i) ≥ e * (n - i) / n` for all `i < n`, then every root `y` of `f` in a
finite extension `L / ℚ_[p]` satisfies `‖y‖ ^ n = p ^ (-e)` and `‖y‖ ≤ 1`. -/
theorem spectralNorm_root_pow_eq_of_single_slope {p n e : ℕ} [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    {f : ℤ_[p][X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hn : 1 ≤ n)
    (h0_dvd : (p : ℤ_[p]) ^ e ∣ f.coeff 0)
    (h0_ndvd : ¬ (p : ℤ_[p]) ^ (e + 1) ∣ f.coeff 0)
    (hi_dvd : ∀ i < n, ∃ k : ℕ, (p : ℤ_[p]) ^ k ∣ f.coeff i ∧ e * (n - i) ≤ n * k)
    {y : L} (hy_root : (f.map (algebraMap ℤ_[p] ℚ_[p])).aeval y = 0) :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
    ‖y‖ ^ n = (p : ℝ) ^ (-(e : ℤ)) ∧ ‖y‖ ≤ 1 := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
  have := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] L
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_one_le : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hn_ne : n ≠ 0 := by omega
  let ψ : ℤ_[p] →+* L := (algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])
  let P : L[X] := f.map ψ
  have hP_eval : P.eval y = 0 := by
    dsimp only [P, ψ]
    rw [← Polynomial.map_map, ← eval₂_eq_eval_map, ← aeval_def]
    exact hy_root
  have hP_mon : P.Monic := hf.map ψ
  have hP_deg : P.natDegree = n := by rw [hf.natDegree_map, hdeg]
  have hP_coeff0 : ‖P.coeff 0‖ = (p : ℝ) ^ (-(e : ℤ)) := by
    dsimp only [P, ψ]
    rw [coeff_map, RingHom.comp_apply, norm_algExt_padicInt L]
    exact padicInt_norm_eq_zpow_neg_iff.mpr ⟨h0_dvd, h0_ndvd⟩
  have hP_coeff_le : ∀ i < n, ∃ k : ℕ,
      ‖P.coeff i‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧ e * (n - i) ≤ n * k := by
    intro i hi
    obtain ⟨k, hkdvd, hkle⟩ := hi_dvd i hi
    refine ⟨k, ?_, hkle⟩
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hkdvd
    dsimp only [P, ψ]
    rw [coeff_map, RingHom.comp_apply, norm_algExt_padicInt L]
    exact hkdvd
  set r : ℝ := (p : ℝ) ^ (-(e : ℤ))
  have hr_pos : 0 < r := zpow_pos hp_pos _
  have hpow_eq : ‖y‖ ^ n = r := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsum_split : P.eval y = P.coeff 0 + ∑ i ∈ Finset.Ico 1 (n + 1), P.coeff i * y ^ i := by
        rw [eval_eq_sum_range, hP_deg, Finset.sum_range_eq_add_Ico _ (by omega : 0 < n + 1)]
        simp
      have hterm_lt : ∀ i ∈ Finset.Ico 1 (n + 1), ‖P.coeff i * y ^ i‖ < ‖P.coeff 0‖ := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        rcases eq_or_lt_of_le (show i ≤ n by omega) with hin_eq | hin
        · rw [hin_eq]
          have hPn : P.coeff n = 1 := hP_deg ▸ hP_mon.coeff_natDegree
          rw [hPn, one_mul, norm_pow, hP_coeff0]
          exact hlt
        · obtain ⟨k, hci, hkle⟩ := hP_coeff_le i hin
          rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hn_ne,
            norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm i n, pow_mul, hP_coeff0]
          have hpow_k : ‖P.coeff i‖ ^ n ≤ (p : ℝ) ^ (-((n * k : ℕ) : ℤ)) := by
            calc ‖P.coeff i‖ ^ n
                ≤ ((p : ℝ) ^ (-(k : ℤ))) ^ n := pow_le_pow_left₀ (norm_nonneg _) hci n
              _ = (p : ℝ) ^ (-((n * k : ℕ) : ℤ)) := by
                  rw [← zpow_natCast, ← zpow_mul]
                  congr 1
                  push_cast
                  ring
          have hpow_y : (‖y‖ ^ n) ^ i < (p : ℝ) ^ (-((e * i : ℕ) : ℤ)) := by
            calc (‖y‖ ^ n) ^ i
                < r ^ i := pow_lt_pow_left₀ hlt (pow_nonneg (norm_nonneg y) n) (by omega)
              _ = (p : ℝ) ^ (-((e * i : ℕ) : ℤ)) := by
                  dsimp only [r]
                  rw [← zpow_natCast, ← zpow_mul]
                  congr 1
                  push_cast
                  ring
          have hexp_le : -((n * k + e * i : ℕ) : ℤ) ≤ -((e * n : ℕ) : ℤ) := by
            have hnat : e * n ≤ n * k + e * i := by
              have hsub : e * n = e * (n - i) + e * i := by
                rw [← mul_add, Nat.sub_add_cancel hin.le]
              omega
            omega
          calc ‖P.coeff i‖ ^ n * (‖y‖ ^ n) ^ i
              ≤ (p : ℝ) ^ (-((n * k : ℕ) : ℤ)) * (‖y‖ ^ n) ^ i :=
                mul_le_mul_of_nonneg_right hpow_k (pow_nonneg (pow_nonneg (norm_nonneg _) n) i)
            _ < (p : ℝ) ^ (-((n * k : ℕ) : ℤ)) * (p : ℝ) ^ (-((e * i : ℕ) : ℤ)) :=
                mul_lt_mul_of_pos_left hpow_y (zpow_pos hp_pos _)
            _ = (p : ℝ) ^ (-((n * k + e * i : ℕ) : ℤ)) := by
                rw [← zpow_add₀ hp_pos.ne']
                congr 1
                push_cast
                ring
            _ ≤ (p : ℝ) ^ (-((e * n : ℕ) : ℤ)) :=
                zpow_le_zpow_right₀ hp_one_le hexp_le
            _ = ((p : ℝ) ^ (-(e : ℤ))) ^ n := by
                rw [← zpow_natCast, ← zpow_mul]
                congr 1
                push_cast
                ring
      have hne_Ico : (Finset.Ico 1 (n + 1)).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      have hsum_lt := norm_sum_lt_of_forall_lt (Finset.Ico 1 (n + 1)) hne_Ico
        (fun i ↦ P.coeff i * y ^ i) hterm_lt
      have hnorm_eval : ‖P.eval y‖ = ‖P.coeff 0‖ := by
        rw [hsum_split]
        exact norm_add_eq_left_of_norm_lt hsum_lt
      rw [hP_eval, norm_zero, hP_coeff0] at hnorm_eval
      exact hr_pos.ne hnorm_eval
    · have hsum_split : P.eval y = y ^ n + ∑ i ∈ Finset.range n, P.coeff i * y ^ i := by
        rw [eval_eq_sum_range, hP_deg, Finset.sum_range_succ, add_comm]
        have hPn : P.coeff n = 1 := hP_deg ▸ hP_mon.coeff_natDegree
        rw [hPn, one_mul]
      have hterm_lt : ∀ i ∈ Finset.range n, ‖P.coeff i * y ^ i‖ < ‖y ^ n‖ := by
        intro i hi
        rw [Finset.mem_range] at hi
        obtain ⟨k, hci, hkle⟩ := hP_coeff_le i hi
        rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hn_ne,
          norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, mul_comm i n, pow_mul]
        have hpow_k : ‖P.coeff i‖ ^ n ≤ r ^ (n - i) := by
          calc ‖P.coeff i‖ ^ n
              ≤ ((p : ℝ) ^ (-(k : ℤ))) ^ n := pow_le_pow_left₀ (norm_nonneg _) hci n
            _ = (p : ℝ) ^ (-((n * k : ℕ) : ℤ)) := by
                rw [← zpow_natCast, ← zpow_mul]
                congr 1
                push_cast
                ring
            _ ≤ (p : ℝ) ^ (-((e * (n - i) : ℕ) : ℤ)) :=
                zpow_le_zpow_right₀ hp_one_le (by omega)
            _ = r ^ (n - i) := by
                dsimp only [r]
                rw [← zpow_natCast, ← zpow_mul]
                congr 1
                push_cast
                ring
        have hr_pow_lt : r ^ (n - i) < (‖y‖ ^ n) ^ (n - i) :=
          pow_lt_pow_left₀ hgt hr_pos.le (by omega)
        calc ‖P.coeff i‖ ^ n * (‖y‖ ^ n) ^ i
            ≤ r ^ (n - i) * (‖y‖ ^ n) ^ i :=
              mul_le_mul_of_nonneg_right hpow_k (pow_nonneg (pow_nonneg (norm_nonneg _) n) i)
          _ < (‖y‖ ^ n) ^ (n - i) * (‖y‖ ^ n) ^ i :=
              mul_lt_mul_of_pos_right hr_pow_lt (pow_pos (hr_pos.trans hgt) i)
          _ = (‖y‖ ^ n) ^ n := by
              rw [← pow_add, Nat.sub_add_cancel hi.le]
      have hne_range : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
      have hsum_lt := norm_sum_lt_of_forall_lt (Finset.range n) hne_range
        (fun i ↦ P.coeff i * y ^ i) hterm_lt
      have hnorm_eval : ‖P.eval y‖ = ‖y ^ n‖ := by
        rw [hsum_split]
        exact norm_add_eq_left_of_norm_lt hsum_lt
      rw [hP_eval, norm_zero, norm_pow] at hnorm_eval
      exact (hr_pos.trans hgt).ne hnorm_eval
  refine ⟨hpow_eq, ?_⟩
  have hr_le_one : r ≤ 1 := zpow_le_one_of_nonpos₀ hp_one_le (by omega)
  have hyn_le_one : ‖y‖ ^ n ≤ 1 := hpow_eq.trans_le hr_le_one
  by_contra hy_gt
  push Not at hy_gt
  linarith [one_lt_pow₀ hy_gt hn_ne]

private theorem norm_coeff_zero_pow_of_dvd_single_slope {p n e : ℕ} [Fact p.Prime]
    {f q : ℤ_[p][X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hn : 1 ≤ n)
    (h0_dvd : (p : ℤ_[p]) ^ e ∣ f.coeff 0)
    (h0_ndvd : ¬ (p : ℤ_[p]) ^ (e + 1) ∣ f.coeff 0)
    (hi_dvd : ∀ i < n, ∃ k : ℕ, (p : ℤ_[p]) ^ k ∣ f.coeff i ∧ e * (n - i) ≤ n * k)
    (hq : q.Monic) (hq_dvd : q ∣ f) :
    ‖q.coeff 0‖ ^ n = (p : ℝ) ^ (-((q.natDegree * e : ℕ) : ℤ)) := by
  let ι : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
  let qQ : ℚ_[p][X] := q.map ι
  let L := qQ.SplittingField
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
  let P : L[X] := qQ.map (algebraMap ℚ_[p] L)
  have hP_splits : P.Splits := SplittingField.splits qQ
  have hP_mon : P.Monic := (hq.map ι).map (algebraMap ℚ_[p] L)
  have hP_card : P.roots.card = q.natDegree := by
    rw [← hP_splits.natDegree_eq_card_roots]
    dsimp only [P, qQ]
    rw [(hq.map ι).natDegree_map, hq.natDegree_map]
  have hP_eval0 : P.eval 0 = (P.roots.map (0 - ·)).prod :=
    hP_splits.eval_eq_prod_roots_of_monic hP_mon 0
  have hP_coeff0_norm : ‖P.coeff 0‖ = ‖q.coeff 0‖ := by
    have hcoeff0 : P.coeff 0 = algebraMap ℚ_[p] L (ι (q.coeff 0)) := by
      rw [coeff_map, coeff_map]
    rw [hcoeff0, norm_algExt_padicInt L]
  have hroots_norm : ∀ α ∈ P.roots, ‖α‖ ^ n = (p : ℝ) ^ (-(e : ℤ)) := by
    intro α hα
    have hP_root : P.IsRoot α := isRoot_of_mem_roots hα
    have hqQ_root : qQ.aeval α = 0 := by
      rwa [aeval_def, eval₂_eq_eval_map]
    obtain ⟨r, hr⟩ := hq_dvd
    have hfQ_root : (f.map ι).aeval α = 0 := by
      rw [hr, Polynomial.map_mul, map_mul, hqQ_root, zero_mul]
    exact (spectralNorm_root_pow_eq_of_single_slope L hf hdeg hn h0_dvd h0_ndvd hi_dvd hfQ_root).1
  have hprod_norm : ‖P.eval 0‖ = (P.roots.map norm).prod := by
    rw [hP_eval0, multiset_prod_norm, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun α _ ↦ by simp
  rw [← hP_coeff0_norm, coeff_zero_eq_eval_zero, hprod_norm, multiset_prod_pow, Multiset.map_map]
  change (P.roots.map (fun α ↦ ‖α‖ ^ n)).prod = _
  have hmap_const : (P.roots.map (fun α ↦ ‖α‖ ^ n)).prod =
      (P.roots.map (fun _ : L ↦ (p : ℝ) ^ (-(e : ℤ)))).prod := by
    congr 1
    exact Multiset.map_congr rfl hroots_norm
  rw [hmap_const, Multiset.map_const', Multiset.prod_replicate, hP_card, ← zpow_natCast,
    ← zpow_mul]
  congr 1
  push_cast
  ring

/-- **Single-slope coprime irreducibility criterion**: if `f : ℤ_[p][X]` is monic of degree `n ≥ 1`
with pure Newton polygon from `(0, e)` to `(n, 0)`, `1 ≤ e`, and `Nat.Coprime e n`, then `f` is
irreducible in `ℤ_[p][X]`. -/
theorem irreducible_of_single_slope_coprime {p n e : ℕ} [Fact p.Prime]
    {f : ℤ_[p][X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hn : 1 ≤ n) (he : 1 ≤ e)
    (hcop : Nat.Coprime e n)
    (h0_dvd : (p : ℤ_[p]) ^ e ∣ f.coeff 0)
    (h0_ndvd : ¬ (p : ℤ_[p]) ^ (e + 1) ∣ f.coeff 0)
    (hi_dvd : ∀ i < n, ∃ k : ℕ, (p : ℤ_[p]) ^ k ∣ f.coeff i ∧ e * (n - i) ≤ n * k) :
    Irreducible f := by
  by_contra hred
  have hn_ne : n ≠ 0 := by omega
  obtain ⟨g, h, hg, hh, hg1, hh1, hgh⟩ :=
    (not_irreducible_iff_exists_monic_mul hf (hdeg ▸ hn)).mp hred
  have hdeg_sum : g.natDegree + h.natDegree = n := by
    rw [← hg.natDegree_mul hh, hgh, hdeg]
  have hgnorm := norm_coeff_zero_pow_of_dvd_single_slope hf hdeg hn h0_dvd h0_ndvd hi_dvd hg
    ⟨h, hgh.symm⟩
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hg0_ne : (g.coeff 0 : ℚ_[p]) ≠ 0 := by
    intro h0
    have hn0 : ‖g.coeff 0‖ = 0 := by simp [PadicInt.norm_def, h0]
    rw [hn0, zero_pow hn_ne] at hgnorm
    exact (zpow_pos hp_pos _).ne hgnorm
  have hval_eq : ‖g.coeff 0‖ = (p : ℝ) ^ (-(g.coeff 0 : ℚ_[p]).valuation) := by
    rw [PadicInt.norm_def]
    exact Padic.norm_eq_zpow_neg_valuation hg0_ne
  rw [hval_eq, ← zpow_natCast, ← zpow_mul] at hgnorm
  have hexp : -(g.coeff 0 : ℚ_[p]).valuation * (n : ℤ) = -((g.natDegree * e : ℕ) : ℤ) :=
    (zpow_right_strictMono₀ hp_gt_one).injective hgnorm
  have hde_pos : 0 < g.natDegree * e := Nat.mul_pos hg1 he
  have hval_nonneg : 0 ≤ (g.coeff 0 : ℚ_[p]).valuation := by nlinarith
  have hvn_int :
      ((g.coeff 0 : ℚ_[p]).valuation.natAbs : ℤ) * (n : ℤ) = ((g.natDegree * e : ℕ) : ℤ) := by
    rw [Int.natAbs_of_nonneg hval_nonneg]
    linarith
  have hvn : (g.coeff 0 : ℚ_[p]).valuation.natAbs * n = g.natDegree * e := by
    exact_mod_cast hvn_int
  have hdvd_nat : n ∣ g.natDegree * e :=
    ⟨(g.coeff 0 : ℚ_[p]).valuation.natAbs, by rw [← hvn, mul_comm]⟩
  have hdvd_g : n ∣ g.natDegree := hcop.symm.dvd_of_dvd_mul_right hdvd_nat
  have hle : n ≤ g.natDegree := Nat.le_of_dvd hg1 hdvd_g
  omega

private theorem quadratic_factor_coeffs_of_dvd_slopeHalf {p : ℕ} [Fact p.Prime]
    {f q : ℤ_[p][X]} (hf : f.Monic) (hdeg : f.natDegree = 4)
    (hf0_dvd : (p : ℤ_[p]) ^ 2 ∣ f.coeff 0) (hf0_ndvd : ¬ (p : ℤ_[p]) ^ 3 ∣ f.coeff 0)
    (hi_dvd : ∀ i < 4, ∃ k : ℕ, (p : ℤ_[p]) ^ k ∣ f.coeff i ∧ 2 * (4 - i) ≤ 4 * k)
    (hq : q.Monic) (hq_pos : 1 ≤ q.natDegree) (hq_lt : q.natDegree < 4) (hq_dvd : q ∣ f) :
    q.natDegree = 2 ∧ ((p : ℤ_[p]) ∣ q.coeff 0) ∧ ¬ ((p : ℤ_[p]) ^ 2 ∣ q.coeff 0) ∧
      ((p : ℤ_[p]) ∣ q.coeff 1) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hqnorm := norm_coeff_zero_pow_of_dvd_single_slope hf hdeg (by decide : 1 ≤ 4)
    hf0_dvd hf0_ndvd hi_dvd hq hq_dvd
  have hq0_ne : (q.coeff 0 : ℚ_[p]) ≠ 0 := by
    intro h0
    have hn0 : ‖q.coeff 0‖ = 0 := by simp [PadicInt.norm_def, h0]
    rw [hn0, zero_pow (by decide : 4 ≠ 0)] at hqnorm
    exact (zpow_pos hp_pos _).ne hqnorm
  have hval_eq : ‖q.coeff 0‖ = (p : ℝ) ^ (-(q.coeff 0 : ℚ_[p]).valuation) := by
    rw [PadicInt.norm_def]
    exact Padic.norm_eq_zpow_neg_valuation hq0_ne
  rw [hval_eq, ← zpow_natCast, ← zpow_mul] at hqnorm
  have hexp : -(q.coeff 0 : ℚ_[p]).valuation * (4 : ℤ) = -((q.natDegree * 2 : ℕ) : ℤ) :=
    (zpow_right_strictMono₀ hp_gt_one).injective hqnorm
  have hqdeg2 : q.natDegree = 2 := by omega
  have hval1 : (q.coeff 0 : ℚ_[p]).valuation = 1 := by omega
  have hq0_norm : ‖q.coeff 0‖ = (p : ℝ) ^ (-(1 : ℤ)) := by
    rw [hval_eq, hval1]
  obtain ⟨hq0_dvd, hq0_ndvd⟩ := padicInt_norm_eq_zpow_neg_iff.mp hq0_norm
  have hq0_dvd' : (p : ℤ_[p]) ∣ q.coeff 0 := by simpa using hq0_dvd
  refine ⟨hqdeg2, hq0_dvd', hq0_ndvd, ?_⟩
  by_contra hq1_ndvd
  have hq1_norm_one : ‖q.coeff 1‖ = 1 := by
    have h0_le : (p : ℤ_[p]) ^ 0 ∣ q.coeff 1 := by simp
    have h0_ndvd : ¬ (p : ℤ_[p]) ^ (0 + 1) ∣ q.coeff 1 := by simpa using hq1_ndvd
    simpa using padicInt_norm_eq_zpow_neg_iff.mpr ⟨h0_le, h0_ndvd⟩
  let ι : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
  let qQ : ℚ_[p][X] := q.map ι
  let L := qQ.SplittingField
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
  have := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] L
  let P : L[X] := qQ.map (algebraMap ℚ_[p] L)
  have hP_splits : P.Splits := SplittingField.splits qQ
  have hP_mon : P.Monic := (hq.map ι).map (algebraMap ℚ_[p] L)
  have hP_card : P.roots.card = 2 := by
    rw [← hP_splits.natDegree_eq_card_roots]
    dsimp only [P, qQ]
    rw [(hq.map ι).natDegree_map, hq.natDegree_map, hqdeg2]
  obtain ⟨α₁, α₂, hroots⟩ := Multiset.card_eq_two.mp hP_card
  have hP_prod : P = (X - C α₁) * (X - C α₂) := by
    rw [hP_splits.eq_prod_roots_of_monic hP_mon, hroots]
    simp [Multiset.insert_eq_cons]
  have hP_coeff1 : P.coeff 1 = -(α₁ + α₂) := by
    rw [hP_prod]
    have hexp1 : (X - C α₁) * (X - C α₂) =
        X ^ 2 + C (-(α₁ + α₂)) * X + C (α₁ * α₂) := by
      simp only [map_neg, map_add, map_mul]
      ring
    rw [hexp1]
    simp
  have hroot_norm : ∀ α : L, α ∈ P.roots → ‖α‖ ^ 4 = (p : ℝ) ^ (-(2 : ℤ)) := by
    intro α hα
    have hP_root : P.IsRoot α := isRoot_of_mem_roots hα
    have hqQ_root : qQ.aeval α = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
    obtain ⟨r, hr⟩ := hq_dvd
    have hfQ_root : (f.map ι).aeval α = 0 := by
      rw [hr, Polynomial.map_mul, map_mul, hqQ_root, zero_mul]
    exact (spectralNorm_root_pow_eq_of_single_slope L hf hdeg (by decide : 1 ≤ 4)
      hf0_dvd hf0_ndvd hi_dvd hfQ_root).1
  have hα₁_mem : α₁ ∈ P.roots := by rw [hroots]; simp
  have hα₂_mem : α₂ ∈ P.roots := by rw [hroots]; simp
  have hα₁_pow : ‖α₁‖ ^ 4 = (p : ℝ) ^ (-(2 : ℤ)) := hroot_norm α₁ hα₁_mem
  have hα₂_pow : ‖α₂‖ ^ 4 = (p : ℝ) ^ (-(2 : ℤ)) := hroot_norm α₂ hα₂_mem
  have hP_c1_norm : ‖P.coeff 1‖ = 1 := by
    have hc1 : P.coeff 1 = algebraMap ℚ_[p] L (ι (q.coeff 1)) := by
      rw [coeff_map, coeff_map]
    rw [hc1, norm_algExt_padicInt L, hq1_norm_one]
  have hle_max : 1 ≤ max ‖α₁‖ ‖α₂‖ := by
    calc (1 : ℝ) = ‖P.coeff 1‖ := hP_c1_norm.symm
      _ = ‖-(α₁ + α₂)‖ := by rw [hP_coeff1]
      _ = ‖α₁ + α₂‖ := norm_neg _
      _ ≤ max ‖α₁‖ ‖α₂‖ := IsUltrametricDist.norm_add_le_max α₁ α₂
  have hp2_lt : (p : ℝ) ^ (-(2 : ℤ)) < 1 := zpow_lt_one_of_neg₀ hp_gt_one (by decide)
  rcases le_max_iff.mp hle_max with h1 | h1
  · have hpow : (1 : ℝ) ≤ ‖α₁‖ ^ 4 := by simpa using pow_le_pow_left₀ zero_le_one h1 4
    linarith [hα₁_pow, hp2_lt]
  · have hpow : (1 : ℝ) ≤ ‖α₂‖ ^ 4 := by simpa using pow_le_pow_left₀ zero_le_one h1 4
    linarith [hα₂_pow, hp2_lt]

private theorem monic_quadratic_eq {R : Type*} [CommRing R] {q : R[X]}
    (hq : q.Monic) (hdeg : q.natDegree = 2) :
    q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  ext m
  rcases lt_trichotomy m 2 with hm | rfl | hm
  · interval_cases m <;> simp
  · have hq2 : q.coeff 2 = 1 := hdeg ▸ hq.coeff_natDegree
    simp [hq2]
  · rw [coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hm)]
    have hdeg_rhs : (X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0)).natDegree ≤ 2 := by
      compute_degree!
    rw [coeff_eq_zero_of_natDegree_lt (hdeg_rhs.trans_lt hm)]

/-- **Slope `-1 / 2` reducible quartic factorization**: any reducible traceless monic quartic
`f : ℤ_[p][X]` with `v_p(f(0)) = 2`, `p ^ 2 ∣ f'(0)`, and `p ∣ f''(0) / 2` factors as
`(X ^ 2 + p * α * X + p * β) * (X ^ 2 - p * α * X + p * γ)` with `¬ p ∣ β` and `¬ p ∣ γ`. -/
theorem quartic_slopeHalf_factorization {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    (hf : f.Monic) (hdeg : f.natDegree = 4) (hf3 : f.coeff 3 = 0)
    (hf0_dvd : (p : ℤ_[p]) ^ 2 ∣ f.coeff 0) (hf0_ndvd : ¬ (p : ℤ_[p]) ^ 3 ∣ f.coeff 0)
    (hf1_dvd : (p : ℤ_[p]) ^ 2 ∣ f.coeff 1) (hf2_dvd : (p : ℤ_[p]) ∣ f.coeff 2)
    (hred : ¬ Irreducible f) :
    ∃ α β γ : ℤ_[p], ¬ (p : ℤ_[p]) ∣ β ∧ ¬ (p : ℤ_[p]) ∣ γ ∧
      f = (X ^ 2 + C (p * α) * X + C (p * β)) * (X ^ 2 - C (p * α) * X + C (p * γ)) := by
  have hi_dvd : ∀ i < 4, ∃ k : ℕ, (p : ℤ_[p]) ^ k ∣ f.coeff i ∧ 2 * (4 - i) ≤ 4 * k := by
    intro i hi
    interval_cases i
    · exact ⟨2, hf0_dvd, by decide⟩
    · exact ⟨2, hf1_dvd, by decide⟩
    · exact ⟨1, by simpa using hf2_dvd, by decide⟩
    · exact ⟨1, by simp [hf3], by decide⟩
  obtain ⟨g, h, hg, hh, hg1, hh1, hgh⟩ :=
    (not_irreducible_iff_exists_monic_mul hf (by omega)).mp hred
  have hdeg_sum : g.natDegree + h.natDegree = 4 := by
    rw [← hg.natDegree_mul hh, hgh, hdeg]
  obtain ⟨hg2, hg0_dvd, hg0_ndvd, hg1_dvd⟩ :=
    quadratic_factor_coeffs_of_dvd_slopeHalf hf hdeg hf0_dvd hf0_ndvd hi_dvd hg hg1
      (by omega) ⟨h, hgh.symm⟩
  obtain ⟨hh2, hh0_dvd, hh0_ndvd, _⟩ :=
    quadratic_factor_coeffs_of_dvd_slopeHalf hf hdeg hf0_dvd hf0_ndvd hi_dvd hh hh1
      (by omega) ⟨g, by rw [mul_comm, hgh]⟩
  obtain ⟨α, hα⟩ := hg1_dvd
  obtain ⟨β, hβ⟩ := hg0_dvd
  obtain ⟨γ, hγ⟩ := hh0_dvd
  have hpβ : ¬ (p : ℤ_[p]) ∣ β := by
    rintro ⟨b, rfl⟩
    exact hg0_ndvd ⟨b, by rw [hβ]; ring⟩
  have hpγ : ¬ (p : ℤ_[p]) ∣ γ := by
    rintro ⟨c, rfl⟩
    exact hh0_ndvd ⟨c, by rw [hγ]; ring⟩
  have hg_eq : g = X ^ 2 + C ((p : ℤ_[p]) * α) * X + C ((p : ℤ_[p]) * β) := by
    rw [monic_quadratic_eq hg hg2, hα, hβ]
  have hh_coeff1 : h.coeff 1 = -((p : ℤ_[p]) * α) := by
    have hcoeff3 : (g * h).coeff 3 = 0 := by rw [hgh, hf3]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff3
    have hg3 : g.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hh3 : h.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hg2_c : g.coeff 2 = 1 := hg2 ▸ hg.coeff_natDegree
    have hh2_c : h.coeff 2 = 1 := hh2 ▸ hh.coeff_natDegree
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcoeff3
    rw [hg3, hh3, hg2_c, hh2_c, hα] at hcoeff3
    linear_combination hcoeff3
  have hh_eq : h = X ^ 2 - C ((p : ℤ_[p]) * α) * X + C ((p : ℤ_[p]) * γ) := by
    rw [monic_quadratic_eq hh hh2, hh_coeff1, hγ, map_neg, neg_mul, sub_eq_add_neg]
  refine ⟨α, β, γ, hpβ, hpγ, ?_⟩
  rw [← hgh, hg_eq, hh_eq]

end SingleSlope

end Papers.arxiv_2408_10534
