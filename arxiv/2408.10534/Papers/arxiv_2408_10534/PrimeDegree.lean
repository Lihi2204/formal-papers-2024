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

public import Papers.arxiv_2408_10534.HaarMeasure
public import Papers.arxiv_2408_10534.HenselBridges
public import Papers.arxiv_2408_10534.PreliminaryBounds

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Irreducible `p`-adic Polynomials of Prime Degree

This module establishes the Vieta root-norm inequality for irreducible monic polynomials over
`ℤ_[p]` and formalizes the exact prime-degree proportion formula of `arXiv:2408.10534` (Section 3):

* `Papers.arxiv_2408_10534.norm_coeff_pow_le_of_irreducible`: for any irreducible monic
  polynomial `f : ℤ_[p][X]` of degree `n ≥ 1` and any `i < n`,
  `‖(f.coeff i : ℚ_[p])‖ ^ n ≤ ‖(f.coeff 0 : ℚ_[p])‖ ^ (n - i)`.
* `Papers.arxiv_2408_10534.theoremprimes`: exact rational-function formula for the Haar
  proportion `irreducibleMonicProportion p r` when `r` is prime and `r ≠ p`.
* `Papers.arxiv_2408_10534.theoremprimes_quadratic`: specialization at `r = 2` (`p ≠ 2`),
  giving `irreducibleMonicProportion p 2 = (p + 2) / (2 * (p + 1))`.

## Source correspondence

* `new.tex` (`\label{sectionprimes}` and `\label{sectionquartics}`):
  * `Theorem \ref{theoremprimes}`: `theoremprimes`.
  * Quadratic specialization remark in `\S 4`: `theoremprimes_quadratic`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial TauCeti TauCeti.Polynomial
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2408_10534

/-! ### 1. Vieta Root-Norm Bound for Irreducible `p`-adic Polynomials -/

section VietaNormBound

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

private theorem norm_multiset_sum_le_of_forall_le {E : Type*} [NormedField E] [IsUltrametricDist E]
    (m : Multiset E) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ x ∈ m, ‖x‖ ≤ C) :
    ‖m.sum‖ ≤ C := by
  induction m using Multiset.induction with
  | empty => simpa using hC
  | cons a s ih =>
    rw [Multiset.sum_cons]
    refine (IsUltrametricDist.norm_add_le_max a s.sum).trans (max_le ?_ ?_)
    · exact hm a (Multiset.mem_cons_self a s)
    · exact ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)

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

/-- **Vieta root-norm inequality**: for any irreducible monic polynomial `f : ℤ_[p][X]` of degree
`n ≥ 1` and any `i < n`, every coefficient satisfies
`‖(f.coeff i : ℚ_[p])‖ ^ n ≤ ‖(f.coeff 0 : ℚ_[p])‖ ^ (n - i)`. -/
theorem norm_coeff_pow_le_of_irreducible {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {f : ℤ_[p][X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hirr : Irreducible f)
    (i : ℕ) (hi : i < n) :
    ‖(f.coeff i : ℚ_[p])‖ ^ n ≤ ‖(f.coeff 0 : ℚ_[p])‖ ^ (n - i) := by
  have hn_ne : n ≠ 0 := by omega
  let ι : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
  let fQ : ℚ_[p][X] := f.map ι
  let L := fQ.SplittingField
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] L
  have := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] L
  have := TauCeti.algebraicExtension_valuativeExtension ℚ_[p] L
  let P : L[X] := fQ.map (algebraMap ℚ_[p] L)
  have hP_splits : P.Splits := SplittingField.splits fQ
  have hfQ_mon : fQ.Monic := hf.map ι
  have hfQ_irr : Irreducible fQ := (irreducible_iff_irreducible_map_padic hf).mp hirr
  have hP_mon : P.Monic := hfQ_mon.map (algebraMap ℚ_[p] L)
  have hP_deg : P.natDegree = n := by rw [hfQ_mon.natDegree_map, hf.natDegree_map, hdeg]
  have hP_card : P.roots.card = n := by rw [← hP_splits.natDegree_eq_card_roots, hP_deg]
  have hP_ne_zero : P.roots ≠ 0 := Multiset.card_pos.mp (hP_card ▸ hn)
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hP_ne_zero
  have hmin_root : ∀ α ∈ P.roots, minpoly ℚ_[p] α = fQ := by
    intro α hα
    refine (minpoly.eq_of_irreducible_of_monic hfQ_irr ?_ hfQ_mon).symm
    have hr : P.IsRoot α := isRoot_of_mem_roots hα
    rwa [aeval_def, eval₂_eq_eval_map]
  have hroot_norm_eq : ∀ α ∈ P.roots, ‖α‖ = ‖y‖ := by
    intro α hα
    obtain ⟨σ, rfl⟩ := (_root_.Normal.minpoly_eq_iff_mem_orbit (F := ℚ_[p]) (E := L)).mp
      ((hmin_root α hα).trans (hmin_root y hy).symm)
    have hval : ValuativeRel.valuation L (σ y) = ValuativeRel.valuation L y :=
      AlgEquiv.valuation_eq σ y
    exact le_antisymm
      ((TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p] (σ y) y).mp
        ((ValuativeRel.valuation L).vle_iff_le.mpr hval.le))
      ((TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p] y (σ y)).mp
        ((ValuativeRel.valuation L).vle_iff_le.mpr hval.ge))
  have hy_pow : ‖y‖ ^ n = ‖(f.coeff 0 : ℚ_[p])‖ := by
    have hP_eval0 : P.eval 0 = (P.roots.map (0 - ·)).prod :=
      hP_splits.eval_eq_prod_roots_of_monic hP_mon 0
    have hP_c0 : ‖P.coeff 0‖ = ‖(f.coeff 0 : ℚ_[p])‖ := by
      have hc0 : P.coeff 0 = algebraMap ℚ_[p] L (ι (f.coeff 0)) := by
        rw [coeff_map, coeff_map]
      rw [hc0, norm_algExt_padicInt L, PadicInt.norm_def]
    have hprod_norm : ‖P.eval 0‖ = (P.roots.map norm).prod := by
      rw [hP_eval0, multiset_prod_norm, Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun α _ ↦ by simp
    have hmap_const : P.roots.map norm = P.roots.map (fun _ : L ↦ ‖y‖) :=
      Multiset.map_congr rfl hroot_norm_eq
    rw [← hP_c0, coeff_zero_eq_eval_zero, hprod_norm, hmap_const, Multiset.map_const',
      Multiset.prod_replicate, hP_card]
  have hroot_pow : ∀ α ∈ P.roots, ‖α‖ ^ n = ‖(f.coeff 0 : ℚ_[p])‖ :=
    fun α hα ↦ by rw [hroot_norm_eq α hα, hy_pow]
  have hvieta : P.coeff i = (-1) ^ (n - i) * P.roots.esymm (n - i) := by
    have h := Polynomial.coeff_eq_esymm_roots_of_splits hP_splits (hP_deg ▸ hi.le)
    rw [hP_mon.leadingCoeff, one_mul, hP_deg] at h
    exact h
  have hP_ci : ‖P.coeff i‖ = ‖(f.coeff i : ℚ_[p])‖ := by
    have hci : P.coeff i = algebraMap ℚ_[p] L (ι (f.coeff i)) := by
      rw [coeff_map, coeff_map]
    rw [hci, norm_algExt_padicInt L, PadicInt.norm_def]
  rw [← hP_ci, hvieta, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  by_cases hpc : P.roots.powersetCard (n - i) = 0
  · have hes0 : P.roots.esymm (n - i) = 0 := by
      rw [Multiset.esymm, hpc, Multiset.map_zero, Multiset.sum_zero]
    rw [hes0, norm_zero, zero_pow hn_ne]
    exact pow_nonneg (norm_nonneg _) _
  · obtain ⟨t₀, ht₀⟩ := Multiset.exists_mem_of_ne_zero hpc
    have ht_pow : ∀ t ∈ P.roots.powersetCard (n - i),
        ‖t.prod‖ ^ n = ‖(f.coeff 0 : ℚ_[p])‖ ^ (n - i) := by
      intro t ht
      obtain ⟨ht_sub, ht_card⟩ := Multiset.mem_powersetCard.mp ht
      rw [multiset_prod_norm, multiset_prod_pow, Multiset.map_map]
      change (t.map (fun α ↦ ‖α‖ ^ n)).prod = _
      have hmap_t : t.map (fun α ↦ ‖α‖ ^ n) = t.map (fun _ : L ↦ ‖(f.coeff 0 : ℚ_[p])‖) :=
        Multiset.map_congr rfl fun α hα ↦ hroot_pow α (Multiset.mem_of_le ht_sub hα)
      rw [hmap_t, Multiset.map_const', Multiset.prod_replicate, ht_card]
    have ht₀_pow : ‖t₀.prod‖ ^ n = ‖(f.coeff 0 : ℚ_[p])‖ ^ (n - i) := ht_pow t₀ ht₀
    have hes_le : ‖P.roots.esymm (n - i)‖ ≤ ‖t₀.prod‖ := by
      rw [Multiset.esymm]
      refine norm_multiset_sum_le_of_forall_le _ (norm_nonneg _) fun x hx ↦ ?_
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hn_ne).mp
        ((ht_pow t ht).trans ht₀_pow.symm).le
    calc ‖P.roots.esymm (n - i)‖ ^ n
        ≤ ‖t₀.prod‖ ^ n := pow_le_pow_left₀ (norm_nonneg _) hes_le n
      _ = ‖(f.coeff 0 : ℚ_[p])‖ ^ (n - i) := ht₀_pow

end VietaNormBound

/-! ### 2. Modulo-`p` Classification and Single-Slope Partition in Prime Degree -/

section PrimePartition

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

private theorem toZMod_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem natDegree_monicOfCoeff_le {R : Type*} [CommRing R] {k : ℕ} (c : Fin k → R) :
    (monicOfCoeff c).natDegree ≤ k := by
  nontriviality R
  exact (natDegree_monicOfCoeff c).le

private theorem tracelessMonicOfCoeff_zero_eq_X_pow {R : Type*} [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) :
    tracelessMonicOfCoeff n (fun _ : Fin (n - 1) ↦ (0 : R)) = X ^ n := by
  ext m
  rcases lt_trichotomy m (n - 1) with hm | rfl | hm
  · rw [coeff_tracelessMonicOfCoeff_lt _ ⟨m, hm⟩, coeff_X_pow]
    simp [show m ≠ n by omega]
  · rw [coeff_tracelessMonicOfCoeff_sub_one hn, coeff_X_pow]
    simp [show n - 1 ≠ n by omega]
  · rcases eq_or_lt_of_le (show n ≤ m by omega) with rfl | hnm
    · rw [tracelessMonicOfCoeff_def, coeff_monicOfCoeff_self, coeff_X_pow]
      simp
    · rw [tracelessMonicOfCoeff_def,
        coeff_eq_zero_of_natDegree_lt ((natDegree_monicOfCoeff_le _).trans_lt hnm),
        coeff_X_pow]
      simp [show m ≠ n by omega]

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

private theorem monic_deg_one_eq_X_add_C {K : Type*} [Field K] {g : K[X]}
    (hg : g.Monic) (hdeg : g.natDegree = 1) :
    g = X + C (g.coeff 0) := by
  ext m
  rcases lt_trichotomy m 1 with hm | rfl | hm
  · obtain rfl : m = 0 := by omega
    simp
  · have hg1 : g.coeff 1 = 1 := hdeg ▸ hg.coeff_natDegree
    simp [hg1]
  · rw [coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hm)]
    have hdeg_rhs : (X + C (g.coeff 0)).natDegree ≤ 1 := by compute_degree!
    rw [coeff_eq_zero_of_natDegree_lt (hdeg_rhs.trans_lt hm)]

private theorem coeff_X_add_C_pow_sub_one {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (a : R) :
    ((X + C a : R[X]) ^ n).coeff (n - 1) = (n : R) * a := by
  rw [add_pow, finsetSum_coeff]
  have hterm : ∀ m : ℕ, (X ^ m * C a ^ (n - m) * (n.choose m : R[X])).coeff (n - 1) =
      if m = n - 1 then (n : R) * a else 0 := by
    intro m
    have hcast : ((Nat.choose n m : ℕ) : R[X]) = C (Nat.choose n m : R) :=
      (map_natCast (C : R →+* R[X]) _).symm
    have heq : (X ^ m * C a ^ (n - m) * (n.choose m : R[X])) =
        C ((Nat.choose n m : R) * a ^ (n - m)) * X ^ m := by
      rw [hcast, ← C_pow, mul_assoc, ← map_mul, mul_comm (X ^ m), mul_comm (a ^ (n - m))]
    rw [heq, coeff_C_mul_X_pow]
    by_cases hmn : m = n - 1
    · subst hmn
      have hsub : n - (n - 1) = 1 := by omega
      have hchoose : n.choose (n - 1) = n := by
        rw [Nat.choose_symm hn, Nat.choose_one_right]
      simp [hsub, hchoose]
    · have hnm : n - 1 ≠ m := fun h ↦ hmn h.symm
      simp [hmn, hnm]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range]
  simp [show n - 1 < n + 1 by omega]

private theorem exists_coprime_or_X_add_C_pow_of_prime_deg (K : Type*) [Field K]
    {r : ℕ} (hr : r.Prime) {f₀ : K[X]} (hf₀ : f₀.Monic) (hf₀_deg : f₀.natDegree = r)
    (hnot : ¬ Irreducible f₀) :
    (∃ g₀ h₀ : K[X], g₀.Monic ∧ h₀.Monic ∧ IsCoprime g₀ h₀ ∧
      1 ≤ g₀.natDegree ∧ 1 ≤ h₀.natDegree ∧ f₀ = g₀ * h₀) ∨
      ∃ a : K, f₀ = (X + C a) ^ r := by
  classical
  by_cases hsub : Subsingleton f₀.Factors
  · refine Or.inr ?_
    have hnu : ¬ IsUnit f₀ := fun hu ↦ by
      have h0 := natDegree_eq_zero_of_isUnit hu
      have hpos := hr.pos
      omega
    obtain ⟨q, hq, e, hqf⟩ := Factors.subsingleton_iff_exists_associated_pow.mp hsub
    obtain ⟨π⟩ := Factors.nonempty hnu
    set p₀ : K[X] := (π : K[X])
    have hp₀_mon : p₀.Monic := π.monic
    have hπq : p₀ ∣ q := π.prime.dvd_of_dvd_pow (π.dvd.trans hqf.symm.dvd)
    have hassoc_πq : Associated p₀ q := π.irreducible.associated_of_dvd hq hπq
    have hf₀_eq : p₀ ^ e = f₀ :=
      eq_of_monic_of_associated (hp₀_mon.pow e) hf₀ ((associated_pow e hassoc_πq).trans hqf)
    have hed : e * p₀.natDegree = r := by
      rw [← hf₀_deg, ← hf₀_eq, natDegree_pow']
      simp [hp₀_mon.leadingCoeff]
    have hd_dvd : p₀.natDegree ∣ r := ⟨e, by rw [mul_comm, hed]⟩
    rcases hr.eq_one_or_self_of_dvd _ hd_dvd with hd1 | hdr
    · have he_eq : e = r := by simpa [hd1] using hed
      have hp₀_eq : p₀ = X + C (p₀.coeff 0) := monic_deg_one_eq_X_add_C hp₀_mon hd1
      refine ⟨p₀.coeff 0, ?_⟩
      rw [← hf₀_eq, he_eq, ← hp₀_eq]
    · have he1 : e = 1 := Nat.eq_of_mul_eq_mul_right hr.pos (by simpa [hdr] using hed)
      rw [he1, pow_one] at hf₀_eq
      exact absurd (hf₀_eq ▸ π.irreducible) hnot
  · exact Or.inl (exists_coprime_monic_mul_of_not_subsingleton_factors hf₀ hsub)

private theorem map_toZMod_eq_X_pow_of_traceless_irreducible {p r : ℕ} [Fact p.Prime]
    (hr : r.Prime) (hne : r ≠ p) {c : Fin (r - 1) → ℤ_[p]}
    (hirr : Irreducible (tracelessMonicOfCoeff r c))
    (hnot_mod : ¬ Irreducible ((tracelessMonicOfCoeff r c).map PadicInt.toZMod)) :
    (tracelessMonicOfCoeff r c).map PadicInt.toZMod = X ^ r := by
  have hp : p.Prime := Fact.out
  set f := tracelessMonicOfCoeff r c
  have hf : f.Monic := monic_tracelessMonicOfCoeff r c
  have hf_deg : f.natDegree = r := natDegree_tracelessMonicOfCoeff r c
  set f₀ : (ZMod p)[X] := f.map PadicInt.toZMod
  have hf₀ : f₀.Monic := hf.map PadicInt.toZMod
  have hf₀_deg : f₀.natDegree = r := by rw [hf.natDegree_map, hf_deg]
  rcases exists_coprime_or_X_add_C_pow_of_prime_deg (ZMod p) hr hf₀ hf₀_deg hnot_mod with
    ⟨g₀, h₀, hg₀, hh₀, hcop₀, hg₀1, hh₀1, hfac⟩ | ⟨a, ha⟩
  · exact absurd hirr
      (not_irreducible_of_map_toZMod_eq_mul_isCoprime hf hg₀ hh₀ hcop₀ hg₀1 hh₀1 hfac)
  · have hcoeff : f₀.coeff (r - 1) = ((X + C a : (ZMod p)[X]) ^ r).coeff (r - 1) :=
      congrArg (fun q : (ZMod p)[X] ↦ q.coeff (r - 1)) ha
    have hf_tr : f₀.coeff (r - 1) = 0 := by
      dsimp only [f₀, f]
      rw [coeff_map, coeff_tracelessMonicOfCoeff_sub_one hr.pos, map_zero]
    rw [hf_tr, coeff_X_add_C_pow_sub_one hr.pos a] at hcoeff
    have hr_ne : (r : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact hne ((hr.eq_one_or_self_of_dvd p h0).resolve_left hp.ne_one).symm
    have ha0 : a = 0 := (mul_eq_zero.mp hcoeff.symm).resolve_left hr_ne
    rw [ha, ha0, map_zero, add_zero]

private def modIrreducibleTracelessSet (p r : ℕ) [Fact p.Prime] : Set (Fin (r - 1) → ℤ_[p]) :=
  {c | Irreducible ((tracelessMonicOfCoeff r c).map PadicInt.toZMod)}

private def singleSlopeTracelessSet (p r e : ℕ) [Fact p.Prime] (hr : 2 ≤ r) :
    Set (Fin (r - 1) → ℤ_[p]) :=
  {c | ((p : ℤ_[p]) ^ e ∣ c ⟨0, Nat.sub_pos_of_lt hr⟩ ∧
      ¬ (p : ℤ_[p]) ^ (e + 1) ∣ c ⟨0, Nat.sub_pos_of_lt hr⟩) ∧
    ∀ i : Fin (r - 1), 1 ≤ (i : ℕ) →
      (p : ℤ_[p]) ^ ((e * (r - (i : ℕ))) / r + 1) ∣ c i}

private theorem mem_modIrreducibleTracelessSet {p r : ℕ} [Fact p.Prime]
    {c : Fin (r - 1) → ℤ_[p]} :
    c ∈ modIrreducibleTracelessSet p r ↔
      Irreducible ((tracelessMonicOfCoeff r c).map PadicInt.toZMod) :=
  Iff.rfl

private theorem mem_singleSlopeTracelessSet {p r e : ℕ} [Fact p.Prime] (hr : 2 ≤ r)
    {c : Fin (r - 1) → ℤ_[p]} :
    c ∈ singleSlopeTracelessSet p r e hr ↔
      ((p : ℤ_[p]) ^ e ∣ c ⟨0, Nat.sub_pos_of_lt hr⟩ ∧
        ¬ (p : ℤ_[p]) ^ (e + 1) ∣ c ⟨0, Nat.sub_pos_of_lt hr⟩) ∧
      ∀ i : Fin (r - 1), 1 ≤ (i : ℕ) →
        (p : ℤ_[p]) ^ ((e * (r - (i : ℕ))) / r + 1) ∣ c i :=
  Iff.rfl

private theorem sdiff_aboveNewtonDiagonalSet_eq_union {p r : ℕ} [Fact p.Prime]
    (hr : r.Prime) (hne : r ≠ p) :
    tracelessIrreducibleMonicSet p r \ aboveNewtonDiagonalSet p r =
      modIrreducibleTracelessSet p r ∪
        ⋃ e ∈ Finset.Icc 1 (r - 1), singleSlopeTracelessSet p r e hr.two_le := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  let idx0 : Fin (r - 1) := ⟨0, Nat.sub_pos_of_lt hr.two_le⟩
  ext c
  simp only [Set.mem_sdiff, mem_tracelessIrreducibleMonicSet, mem_aboveNewtonDiagonalSet,
    Set.mem_union, mem_modIrreducibleTracelessSet, Set.mem_iUnion, Finset.mem_Icc,
    mem_singleSlopeTracelessSet, exists_prop]
  constructor
  · rintro ⟨hirr, hnot_above⟩
    by_cases hirr_mod : Irreducible ((tracelessMonicOfCoeff r c).map PadicInt.toZMod)
    · exact Or.inl hirr_mod
    · refine Or.inr ?_
      have hmap_Xr : (tracelessMonicOfCoeff r c).map PadicInt.toZMod = X ^ r :=
        map_toZMod_eq_X_pow_of_traceless_irreducible hr hne hirr hirr_mod
      have hp_dvd : ∀ j : Fin (r - 1), (p : ℤ_[p]) ∣ c j := by
        intro j
        rw [← toZMod_eq_zero_iff_dvd]
        have hcoeff := congrArg (fun q : (ZMod p)[X] ↦ q.coeff (j : ℕ)) hmap_Xr
        rw [coeff_map, coeff_tracelessMonicOfCoeff_lt, coeff_X_pow] at hcoeff
        have hj_ne : (j : ℕ) ≠ r := by omega
        simpa [hj_ne] using hcoeff
      have hc0_ne : c idx0 ≠ 0 := by
        intro hc0_eq
        have hf0_eq : (tracelessMonicOfCoeff r c).coeff 0 = 0 := by
          change (tracelessMonicOfCoeff r c).coeff (idx0 : ℕ) = 0
          rw [coeff_tracelessMonicOfCoeff_lt, hc0_eq]
        have hXdvd : X ∣ tracelessMonicOfCoeff r c := X_dvd_iff.mpr hf0_eq
        obtain ⟨q, hq⟩ := hXdvd
        rcases hirr.isUnit_or_isUnit hq with hXu | hqu
        · have hdegX := natDegree_eq_zero_of_isUnit hXu
          simp at hdegX
        · have hdegq := natDegree_eq_zero_of_isUnit hqu
          have hq_ne : q ≠ 0 := by
            rintro rfl
            rw [mul_zero] at hq
            have h0 := congrArg natDegree hq
            rw [natDegree_tracelessMonicOfCoeff, natDegree_zero] at h0
            have hr2 := hr.two_le
            omega
          have hdeg_mul : (tracelessMonicOfCoeff r c).natDegree =
              q.natDegree + 1 := by
            rw [hq, natDegree_X_mul hq_ne]
          rw [natDegree_tracelessMonicOfCoeff, hdegq] at hdeg_mul
          have hr2 := hr.two_le
          omega
      have hc0_Q_ne : (c idx0 : ℚ_[p]) ≠ 0 := fun h0 ↦ hc0_ne (Subtype.ext h0)
      have hc0_norm_lt : ‖c idx0‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr (hp_dvd idx0)
      have hc0_val_eq : ‖c idx0‖ = (p : ℝ) ^ (-(c idx0 : ℚ_[p]).valuation) := by
        rw [PadicInt.norm_def]
        exact Padic.norm_eq_zpow_neg_valuation hc0_Q_ne
      have hc0_val_pos : 0 < (c idx0 : ℚ_[p]).valuation := by
        rw [hc0_val_eq] at hc0_norm_lt
        have h1 : -((c idx0 : ℚ_[p]).valuation) < 0 :=
          (zpow_lt_one_iff_right₀ hp_gt_one).mp hc0_norm_lt
        omega
      let e : ℕ := (c idx0 : ℚ_[p]).valuation.natAbs
      have he_pos : 1 ≤ e := by omega
      have he_cast : ((e : ℕ) : ℤ) = (c idx0 : ℚ_[p]).valuation :=
        Int.natAbs_of_nonneg (by omega)
      have hc0_norm_e : ‖c idx0‖ = (p : ℝ) ^ (-(e : ℤ)) := by
        rw [hc0_val_eq, ← he_cast]
      have hc0_exact := padicInt_norm_eq_zpow_neg_iff.mp hc0_norm_e
      have hvieta : ∀ j : Fin (r - 1),
          ‖c j‖ ^ r ≤ (p : ℝ) ^ (-((e * (r - (j : ℕ)) : ℕ) : ℤ)) := by
        intro j
        have hj_lt : (j : ℕ) < r := by omega
        have h1 := norm_coeff_pow_le_of_irreducible hr.pos (monic_tracelessMonicOfCoeff r c)
          (natDegree_tracelessMonicOfCoeff r c) hirr (j : ℕ) hj_lt
        rw [coeff_tracelessMonicOfCoeff_lt] at h1
        have h0_eq : (tracelessMonicOfCoeff r c).coeff 0 = c idx0 := by
          change (tracelessMonicOfCoeff r c).coeff (idx0 : ℕ) = c idx0
          exact coeff_tracelessMonicOfCoeff_lt c idx0
        rw [h0_eq] at h1
        have hcj_norm : ‖(c j : ℚ_[p])‖ = ‖c j‖ := rfl
        have hc0_norm : ‖(c idx0 : ℚ_[p])‖ = (p : ℝ) ^ (-(e : ℤ)) := hc0_norm_e
        rw [hcj_norm, hc0_norm, ← zpow_natCast ((p : ℝ) ^ (-(e : ℤ))) (r - (j : ℕ)),
          ← zpow_mul] at h1
        refine h1.trans_eq ?_
        congr 1
        push_cast
        ring
      have he_lt_r : e < r := by
        by_contra hge
        have hre : r ≤ e := not_lt.mp hge
        apply hnot_above
        intro j
        rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
        have hmul_le : -((e * (r - (j : ℕ)) : ℕ) : ℤ) ≤ -(((r - (j : ℕ)) * r : ℕ) : ℤ) := by
          have hmul : (r - (j : ℕ)) * r ≤ e * (r - (j : ℕ)) := by
            rw [mul_comm (r - (j : ℕ)) r]
            exact Nat.mul_le_mul_right _ hre
          omega
        have hpow_le : ‖c j‖ ^ r ≤ ((p : ℝ) ^ (-((r - (j : ℕ) : ℕ) : ℤ))) ^ r := by
          calc ‖c j‖ ^ r
              ≤ (p : ℝ) ^ (-((e * (r - (j : ℕ)) : ℕ) : ℤ)) := hvieta j
            _ ≤ (p : ℝ) ^ (-(((r - (j : ℕ)) * r : ℕ) : ℤ)) :=
                zpow_le_zpow_right₀ hp_gt_one.le hmul_le
            _ = ((p : ℝ) ^ (-((r - (j : ℕ) : ℕ) : ℤ))) ^ r := by
                rw [← zpow_natCast ((p : ℝ) ^ (-((r - (j : ℕ) : ℕ) : ℤ))) r, ← zpow_mul]
                congr 1
                push_cast
                ring
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (zpow_nonneg hp_pos.le _) hr.ne_zero).mp
          hpow_le
      refine ⟨e, ⟨he_pos, by omega⟩, hc0_exact, fun j hj1 ↦ ?_⟩
      by_cases hcj0 : c j = 0
      · rw [hcj0]
        exact dvd_zero _
      · have hcj_Q_ne : (c j : ℚ_[p]) ≠ 0 := fun h0 ↦ hcj0 (Subtype.ext h0)
        let v : ℤ := (c j : ℚ_[p]).valuation
        have hcj_val_eq : ‖c j‖ = (p : ℝ) ^ (-v) := by
          rw [PadicInt.norm_def]
          exact Padic.norm_eq_zpow_neg_valuation hcj_Q_ne
        have hv1 := hvieta j
        rw [hcj_val_eq, ← zpow_natCast ((p : ℝ) ^ (-v)) r, ← zpow_mul] at hv1
        have hexp_le : -v * (r : ℤ) ≤ -((e * (r - (j : ℕ)) : ℕ) : ℤ) :=
          (zpow_le_zpow_iff_right₀ hp_gt_one).mp hv1
        push_cast at hexp_le
        have hval_nonneg : 0 ≤ v := by nlinarith [hr.pos]
        have hv_abs : ((v.natAbs : ℕ) : ℤ) = v := Int.natAbs_of_nonneg hval_nonneg
        have hnat_le : e * (r - (j : ℕ)) ≤ v.natAbs * r := by
          have h1 : ((e * (r - (j : ℕ)) : ℕ) : ℤ) = (e : ℤ) * ((r - (j : ℕ) : ℕ) : ℤ) :=
            Nat.cast_mul _ _
          have h2 : ((v.natAbs * r : ℕ) : ℤ) = (v : ℤ) * (r : ℤ) := by
            rw [Nat.cast_mul, hv_abs]
          exact_mod_cast (show ((e * (r - (j : ℕ)) : ℕ) : ℤ) ≤ ((v.natAbs * r : ℕ) : ℤ) by
            linarith)
        have hndvd : ¬ r ∣ e * (r - (j : ℕ)) := by
          intro hdvd
          rcases hr.dvd_mul.mp hdvd with hre | hri
          · exact Nat.not_dvd_of_pos_of_lt he_pos he_lt_r hre
          · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hri
        have hnat_lt : e * (r - (j : ℕ)) < v.natAbs * r :=
          lt_of_le_of_ne hnat_le fun heq ↦ hndvd ⟨v.natAbs, by rw [heq, mul_comm]⟩
        have hk_le : (e * (r - (j : ℕ))) / r + 1 ≤ v.natAbs :=
          (Nat.div_lt_iff_lt_mul hr.pos).mpr hnat_lt
        have hk_le_int : (((e * (r - (j : ℕ))) / r + 1 : ℕ) : ℤ) ≤ v := by
          rw [← hv_abs]
          exact_mod_cast hk_le
        rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, hcj_val_eq]
        exact zpow_le_zpow_right₀ hp_gt_one.le (by linarith)
  · rintro (hirr_mod | ⟨e, ⟨he1, her⟩, hc0_exact, hci_dvd⟩)
    · refine ⟨irreducible_of_monic_of_irreducible_map_toZMod
        (monic_tracelessMonicOfCoeff r c) (by rw [natDegree_tracelessMonicOfCoeff]; exact hr.pos)
        hirr_mod, fun habove ↦ ?_⟩
      have hmap_zero : (fun j : Fin (r - 1) ↦ PadicInt.toZMod (c j)) = fun _ ↦ 0 := by
        ext j
        rw [toZMod_eq_zero_iff_dvd]
        simpa using (pow_dvd_pow (p : ℤ_[p]) (by omega : 1 ≤ r - (j : ℕ))).trans (habove j)
      have hmap_Xr : (tracelessMonicOfCoeff r c).map PadicInt.toZMod = X ^ r := by
        rw [map_tracelessMonicOfCoeff, hmap_zero]
        exact tracelessMonicOfCoeff_zero_eq_X_pow hr.pos
      rw [hmap_Xr] at hirr_mod
      exact not_irreducible_pow hr.ne_one hirr_mod
    · refine ⟨?_, fun habove ↦ ?_⟩
      · have hcop_er : Nat.Coprime e r :=
          (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt he1 (by omega))).symm
        have hf0_eq : (tracelessMonicOfCoeff r c).coeff 0 = c idx0 := by
          change (tracelessMonicOfCoeff r c).coeff (idx0 : ℕ) = c idx0
          exact coeff_tracelessMonicOfCoeff_lt c idx0
        refine irreducible_of_single_slope_coprime (monic_tracelessMonicOfCoeff r c)
          (natDegree_tracelessMonicOfCoeff r c) hr.pos he1 hcop_er (hf0_eq ▸ hc0_exact.1)
          (hf0_eq ▸ hc0_exact.2) fun i hi ↦ ?_
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
        · exact ⟨e, hf0_eq ▸ hc0_exact.1, by rw [tsub_zero, mul_comm]⟩
        · by_cases hi_sub : i < r - 1
          · refine ⟨(e * (r - i)) / r + 1, ?_, ?_⟩
            · rw [coeff_tracelessMonicOfCoeff_lt c ⟨i, hi_sub⟩]
              exact hci_dvd ⟨i, hi_sub⟩ hi_pos
            · exact (Nat.lt_mul_div_succ _ hr.pos).le
          · obtain rfl : i = r - 1 := by omega
            refine ⟨e, ?_, ?_⟩
            · rw [coeff_tracelessMonicOfCoeff_sub_one hr.pos]
              exact dvd_zero _
            · have hsub1 : r - (r - 1) = 1 := by omega
              rw [hsub1, mul_one]
              exact Nat.le_mul_of_pos_left e hr.pos
      · have hr_dvd : (p : ℤ_[p]) ^ r ∣ c idx0 := by
          simpa [idx0] using habove idx0
        exact hc0_exact.2 ((pow_dvd_pow (p : ℤ_[p]) (by omega : e + 1 ≤ r)).trans hr_dvd)

private theorem disjoint_modIrreducible_singleSlope {p r e : ℕ} [Fact p.Prime]
    (hr : r.Prime) (he : e ∈ Finset.Icc 1 (r - 1)) :
    Disjoint (modIrreducibleTracelessSet p r) (singleSlopeTracelessSet p r e hr.two_le) := by
  rw [Finset.mem_Icc] at he
  rw [Set.disjoint_left]
  intro c hc_mod hc_single
  rw [mem_modIrreducibleTracelessSet] at hc_mod
  rw [mem_singleSlopeTracelessSet] at hc_single
  have hmap_zero : (fun j : Fin (r - 1) ↦ PadicInt.toZMod (c j)) = fun _ ↦ 0 := by
    ext j
    rw [toZMod_eq_zero_iff_dvd]
    rcases eq_or_ne (j : ℕ) 0 with hj0 | hj0
    · have hj_eq : j = ⟨0, Nat.sub_pos_of_lt hr.two_le⟩ := Fin.ext hj0
      rw [hj_eq]
      simpa using (pow_dvd_pow (p : ℤ_[p]) he.1).trans hc_single.1.1
    · have hpos : 1 ≤ (e * (r - (j : ℕ))) / r + 1 := Nat.succ_pos _
      simpa using (pow_dvd_pow (p : ℤ_[p]) hpos).trans (hc_single.2 j (Nat.pos_of_ne_zero hj0))
  have hmap_Xr : (tracelessMonicOfCoeff r c).map PadicInt.toZMod = X ^ r := by
    rw [map_tracelessMonicOfCoeff, hmap_zero]
    exact tracelessMonicOfCoeff_zero_eq_X_pow hr.pos
  rw [hmap_Xr] at hc_mod
  exact not_irreducible_pow hr.ne_one hc_mod

private theorem pairwiseDisjoint_singleSlope {p r : ℕ} [Fact p.Prime] (hr : 2 ≤ r) :
    (Finset.Icc 1 (r - 1) : Set ℕ).PairwiseDisjoint
      (fun e ↦ singleSlopeTracelessSet p r e hr) := by
  intro e₁ _ e₂ _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro c hc₁ hc₂
  rw [mem_singleSlopeTracelessSet] at hc₁ hc₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hc₁.1.2 ((pow_dvd_pow (p : ℤ_[p]) (by omega : e₁ + 1 ≤ e₂)).trans hc₂.1.1)
  · exact hc₂.1.2 ((pow_dvd_pow (p : ℤ_[p]) (by omega : e₂ + 1 ≤ e₁)).trans hc₁.1.1)

private theorem zmodOneEquiv_symm_toZMod (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    (zmodOneEquiv p).symm (PadicInt.toZMod x) = PadicInt.toZModPow 1 x :=
  (zmodOneEquiv p).symm_apply_eq.mpr (zmodOneEquiv_toZModPow_one x).symm

private theorem tracelessMonicOfCoeff_coeff_eq {K : Type*} [Field K] {r : ℕ} (hr : 0 < r)
    {g : K[X]} (hg_mon : g.Monic) (hg_deg : g.natDegree = r) (hg_tr : g.coeff (r - 1) = 0) :
    tracelessMonicOfCoeff r (fun j : Fin (r - 1) ↦ g.coeff (j : ℕ)) = g := by
  ext m
  rcases lt_trichotomy m (r - 1) with hm | rfl | hm
  · exact coeff_tracelessMonicOfCoeff_lt _ ⟨m, hm⟩
  · rw [coeff_tracelessMonicOfCoeff_sub_one hr, hg_tr]
  · rcases eq_or_lt_of_le (show r ≤ m by omega) with rfl | hrm
    · rw [tracelessMonicOfCoeff_def, coeff_monicOfCoeff_self, ← hg_deg, hg_mon.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_tracelessMonicOfCoeff r _).trans_lt hrm),
        coeff_eq_zero_of_natDegree_lt (hg_deg.symm ▸ hrm)]

private theorem measurableSet_modIrreducibleTracelessSet (p r : ℕ) [Fact p.Prime] :
    MeasurableSet (modIrreducibleTracelessSet p r) := by
  classical
  let e₁ : (Fin (r - 1) → ZMod (p ^ 1)) ≃ (Fin (r - 1) → ZMod p) :=
    Equiv.piCongrRight fun _ ↦ (zmodOneEquiv p).toEquiv
  let red₁ : (Fin (r - 1) → ℤ_[p]) → (Fin (r - 1) → ZMod (p ^ 1)) :=
    fun c i ↦ PadicInt.toZModPow 1 (c i)
  let S₀ : Finset (Fin (r - 1) → ZMod p) :=
    Finset.univ.filter fun a ↦ Irreducible (tracelessMonicOfCoeff r a)
  let T₀_fin : Finset (Fin (r - 1) → ZMod (p ^ 1)) := S₀.map e₁.symm.toEmbedding
  have hpre : modIrreducibleTracelessSet p r =
      ⋃ u ∈ T₀_fin, {c : Fin (r - 1) → ℤ_[p] | (fun i ↦ PadicInt.toZModPow 1 (c i)) = u} := by
    ext c
    simp only [mem_modIrreducibleTracelessSet, Set.mem_iUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk, Set.mem_ofPred_eq, S₀, T₀_fin]
    constructor
    · intro hirr
      refine ⟨red₁ c, ⟨fun i ↦ PadicInt.toZMod (c i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← map_tracelessMonicOfCoeff]⟩, ?_⟩, rfl⟩
      ext i
      exact zmodOneEquiv_symm_toZMod p (c i)
    · rintro ⟨u, ⟨a, ha, rfl⟩, hcu⟩
      have hred_eq : (fun i ↦ PadicInt.toZMod (c i)) = a := by
        ext i
        have hi : (zmodOneEquiv p).symm (a i) = PadicInt.toZModPow 1 (c i) := (congrFun hcu i).symm
        rw [← zmodOneEquiv_toZModPow_one (c i), ← hi, (zmodOneEquiv p).apply_symm_apply]
      rw [map_tracelessMonicOfCoeff, hred_eq]
      exact (Finset.mem_filter.mp ha).2
  rw [hpre]
  exact Finset.measurableSet_biUnion T₀_fin fun u _ ↦ measurableSet_cylinder 1 u

private theorem padicIntPiHaar_modIrreducibleTracelessSet {p r : ℕ} [Fact p.Prime]
    (hr : r.Prime) :
    padicIntPiHaar p (r - 1) (modIrreducibleTracelessSet p r) =
      (tracelessMonicIrreducibleCount p r : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (r - 1) := by
  classical
  let e₁ : (Fin (r - 1) → ZMod (p ^ 1)) ≃ (Fin (r - 1) → ZMod p) :=
    Equiv.piCongrRight fun _ ↦ (zmodOneEquiv p).toEquiv
  let red₁ : (Fin (r - 1) → ℤ_[p]) → (Fin (r - 1) → ZMod (p ^ 1)) :=
    fun c i ↦ PadicInt.toZModPow 1 (c i)
  let S₀ : Finset (Fin (r - 1) → ZMod p) :=
    Finset.univ.filter fun a ↦ Irreducible (tracelessMonicOfCoeff r a)
  let T₀_fin : Finset (Fin (r - 1) → ZMod (p ^ 1)) := S₀.map e₁.symm.toEmbedding
  have hpre : modIrreducibleTracelessSet p r =
      red₁ ⁻¹' (T₀_fin : Set (Fin (r - 1) → ZMod (p ^ 1))) := by
    ext c
    simp only [mem_modIrreducibleTracelessSet, Set.mem_preimage, Finset.mem_coe, Finset.mem_map,
      Function.Embedding.coeFn_mk, S₀, T₀_fin]
    constructor
    · intro hirr
      refine ⟨fun i ↦ PadicInt.toZMod (c i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← map_tracelessMonicOfCoeff]⟩, ?_⟩
      ext i
      exact zmodOneEquiv_symm_toZMod p (c i)
    · rintro ⟨a, ha, hcu⟩
      have hred_eq : (fun i ↦ PadicInt.toZMod (c i)) = a := by
        ext i
        have hi : (zmodOneEquiv p).symm (a i) = PadicInt.toZModPow 1 (c i) := congrFun hcu i
        rw [← zmodOneEquiv_toZModPow_one (c i), ← hi, (zmodOneEquiv p).apply_symm_apply]
      rw [map_tracelessMonicOfCoeff, hred_eq]
      exact (Finset.mem_filter.mp ha).2
  have hcard : S₀.card = tracelessMonicIrreducibleCount p r := by
    rw [tracelessMonicIrreducibleCount_def]
    refine Finset.card_bij (fun a _ ↦ tracelessMonicOfCoeff r a) (fun a ha ↦ ?_)
      (fun a₁ _ a₂ _ h ↦ ?_) (fun g hg ↦ ?_)
    · rw [Finset.mem_filter] at ha
      exact mem_tracelessMonicIrreduciblesFinset.mpr
        ⟨monic_tracelessMonicOfCoeff r a, ha.2, natDegree_tracelessMonicOfCoeff r a,
          coeff_tracelessMonicOfCoeff_sub_one hr.pos a⟩
    · ext j
      have hj := congrArg (fun q : (ZMod p)[X] ↦ q.coeff (j : ℕ)) h
      simpa only [coeff_tracelessMonicOfCoeff_lt] using hj
    · obtain ⟨hg_mon, hg_irr, hg_deg, hg_tr⟩ := mem_tracelessMonicIrreduciblesFinset.mp hg
      have hpoly := tracelessMonicOfCoeff_coeff_eq hr.pos hg_mon hg_deg hg_tr
      exact ⟨fun j : Fin (r - 1) ↦ g.coeff (j : ℕ),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpoly.symm ▸ hg_irr⟩, hpoly⟩
  rw [hpre, padicIntPiHaar_preimage_toZModPow 1 T₀_fin, Finset.card_map, hcard, mul_one]

private theorem div_add_sub_div_of_not_dvd {a b r : ℕ} (hr : 0 < r) (hab : a ≤ b * r)
    (hndvd : ¬ r ∣ a) :
    a / r + (b * r - a) / r = b - 1 := by
  obtain ⟨q, rem, hdiv_mod, hrem_lt⟩ : ∃ q rem, r * q + rem = a ∧ rem < r :=
    ⟨a / r, a % r, Nat.div_add_mod a r, Nat.mod_lt a hr⟩
  have hrem_pos : 1 ≤ rem := Nat.pos_of_ne_zero fun h0 ↦
    hndvd (Nat.dvd_of_mod_eq_zero (by rw [← hdiv_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt,
      h0]))
  have ha_div : a / r = q := by
    rw [← hdiv_mod, Nat.mul_add_div hr, Nat.div_eq_of_lt hrem_lt, add_zero]
  have hqb : q + 1 ≤ b := by
    have hqr : q * r + 1 ≤ b * r := by rw [mul_comm q r]; omega
    by_contra hlt
    have hbq : b ≤ q := by omega
    have hmul : b * r ≤ q * r := Nat.mul_le_mul_right r hbq
    omega
  have hqb0 : q ≤ b := Nat.le_of_succ_le hqb
  have hqb1 : 1 ≤ b - q := Nat.le_sub_of_add_le' hqb
  have hsub_eq : b * r - a = (r - rem) + (b - q - 1) * r := by
    zify [hab, hqb0, hqb1, hrem_lt.le]
    have hcast : (r : ℤ) * (q : ℤ) + (rem : ℤ) = (a : ℤ) := by exact_mod_cast hdiv_mod
    linear_combination hcast
  have hsub_div : (b * r - a) / r = b - q - 1 := by
    rw [hsub_eq, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]
  rw [ha_div, hsub_div]
  omega

private theorem singleSlope_exponent_identity {r e : ℕ} (hr : r.Prime)
    (he : e ∈ Finset.Icc 1 (r - 1)) :
    (e + 1) + ∑ k ∈ Finset.Icc 1 (r - 2), ((e * (r - k)) / r + 1) = (r * e + r + e - 1) / 2 ∧
      2 ∣ r * e + r + e - 1 := by
  rw [Finset.mem_Icc] at he
  obtain ⟨he1, her⟩ := he
  have hr2 : 2 ≤ r := hr.two_le
  have hcard2 : (Finset.Icc 1 (r - 2)).card = r - 2 := by simp
  have hsum_split :
      ∑ k ∈ Finset.Icc 1 (r - 2), ((e * (r - k)) / r + 1) =
        (∑ k ∈ Finset.Icc 1 (r - 2), (e * (r - k)) / r) + (r - 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard2, smul_eq_mul, mul_one]
  set S : ℕ := ∑ k ∈ Finset.Icc 1 (r - 2), (e * (r - k)) / r
  have hIcc_ins : Finset.Icc 1 (r - 1) = insert (r - 1) (Finset.Icc 1 (r - 2)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hr1_notMem : r - 1 ∉ Finset.Icc 1 (r - 2) := by
    simp only [Finset.mem_Icc, not_and]
    omega
  have hS_eq1 : S = ∑ k ∈ Finset.Icc 1 (r - 1), (e * (r - k)) / r := by
    rw [hIcc_ins, Finset.sum_insert hr1_notMem]
    have hlast : (e * (r - (r - 1))) / r = 0 := by
      have hsub1 : r - (r - 1) = 1 := by omega
      rw [hsub1, mul_one]
      exact Nat.div_eq_of_lt (by omega)
    rw [hlast, zero_add]
  have hS_eq2 : S = ∑ k ∈ Finset.Icc 1 (r - 1), (e * k) / r := by
    rw [hS_eq1]
    refine Finset.sum_bij (fun k _ ↦ r - k) (fun k hk ↦ ?_) (fun a ha b hb h ↦ ?_)
      (fun k hk ↦ ?_) (fun k _ ↦ rfl)
    · rw [Finset.mem_Icc] at hk ⊢
      omega
    · rw [Finset.mem_Icc] at ha hb
      omega
    · rw [Finset.mem_Icc] at hk
      exact ⟨r - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have htwo_S : 2 * S = (r - 1) * (e - 1) := by
    have hadd : S + S = ∑ k ∈ Finset.Icc 1 (r - 1), ((e * k) / r + (e * (r - k)) / r) := by
      nth_rw 2 [hS_eq1]
      rw [hS_eq2, ← Finset.sum_add_distrib]
    have hpair : ∀ k ∈ Finset.Icc 1 (r - 1),
        (e * k) / r + (e * (r - k)) / r = e - 1 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hndvd : ¬ r ∣ e * k := by
        intro hdvd
        rcases hr.dvd_mul.mp hdvd with hre | hrk
        · exact Nat.not_dvd_of_pos_of_lt he1 (by omega) hre
        · exact Nat.not_dvd_of_pos_of_lt hk.1 (by omega) hrk
      have hsub_mul : e * (r - k) = e * r - e * k := Nat.mul_sub_left_distrib e r k
      rw [hsub_mul]
      exact div_add_sub_div_of_not_dvd hr.pos (Nat.mul_le_mul_left e (by omega)) hndvd
    have hcard1 : (Finset.Icc 1 (r - 1)).card = r - 1 := by simp
    rw [two_mul, hadd, Finset.sum_congr rfl hpair, Finset.sum_const, hcard1, smul_eq_mul]
  have hmul2 : r * e + r + e - 1 = 2 * ((e + 1) + (S + (r - 2))) := by
    have htwo_S_int : (2 : ℤ) * (S : ℤ) = ((r : ℤ) - 1) * ((e : ℤ) - 1) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) htwo_S
      zify [Nat.one_le_of_lt hr2, he1] at h
      exact h
    zify [hr2, he1, show 1 ≤ r * e + r + e by nlinarith]
    linear_combination -htwo_S_int
  refine ⟨?_, ⟨(e + 1) + (S + (r - 2)), hmul2⟩⟩
  rw [hsum_split, hmul2, Nat.mul_div_cancel_left _ two_pos]

private def singleSlopeBox (p r e : ℕ) [Fact p.Prime] (i : Fin (r - 1)) : Set ℤ_[p] :=
  if (i : ℕ) = 0 then
    {x : ℤ_[p] | (p : ℤ_[p]) ^ e ∣ x ∧ ¬ (p : ℤ_[p]) ^ (e + 1) ∣ x}
  else
    {x : ℤ_[p] | (p : ℤ_[p]) ^ ((e * (r - (i : ℕ))) / r + 1) ∣ x}

private theorem singleSlopeTracelessSet_eq_pi {p r e : ℕ} [Fact p.Prime] (hr : 2 ≤ r) :
    singleSlopeTracelessSet p r e hr = Set.univ.pi (singleSlopeBox p r e) := by
  let idx0 : Fin (r - 1) := ⟨0, Nat.sub_pos_of_lt hr⟩
  ext c
  simp only [mem_singleSlopeTracelessSet, Set.mem_univ_pi, singleSlopeBox]
  constructor
  · rintro ⟨hc0, hci⟩ i
    split_ifs with hi0
    · have hieq : i = idx0 := Fin.ext hi0
      rw [hieq]
      exact hc0
    · exact hci i (Nat.pos_of_ne_zero hi0)
  · intro hc
    refine ⟨?_, fun i hi1 ↦ ?_⟩
    · have h0 := hc idx0
      simpa [idx0] using h0
    · have hi0 : (i : ℕ) ≠ 0 := by omega
      have hi := hc i
      simpa [hi0] using hi

private theorem measurableSet_singleSlopeTracelessSet {p r e : ℕ} [Fact p.Prime] (hr : 2 ≤ r) :
    MeasurableSet (singleSlopeTracelessSet p r e hr) := by
  have hdvd_meas : ∀ k : ℕ, MeasurableSet {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} := fun k ↦ by
    have hpre : {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} = PadicInt.toZModPow k ⁻¹' {0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, ← RingHom.mem_ker,
        PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    rw [hpre]
    exact measurableSet_toZModPow_preimage_singleton k 0
  rw [singleSlopeTracelessSet_eq_pi]
  refine MeasurableSet.univ_pi fun i ↦ ?_
  dsimp only [singleSlopeBox]
  split_ifs
  · exact (hdvd_meas e).diff (hdvd_meas (e + 1))
  · exact hdvd_meas _

private theorem padicIntPiHaar_singleSlopeTracelessSet {p r e : ℕ} [Fact p.Prime]
    (hr : r.Prime) (he : e ∈ Finset.Icc 1 (r - 1)) :
    padicIntPiHaar p (r - 1) (singleSlopeTracelessSet p r e hr.two_le) =
      ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ ((r * e + r + e - 1) / 2) := by
  let idx0 : Fin (r - 1) := ⟨0, Nat.sub_pos_of_lt hr.two_le⟩
  rw [singleSlopeTracelessSet_eq_pi, padicIntPiHaar_def, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i : Fin (r - 1) ↦ padicIntHaar p (singleSlopeBox p r e i)) (Finset.mem_univ idx0)]
  have h0_meas : padicIntHaar p (singleSlopeBox p r e idx0) =
      ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (e + 1) := by
    dsimp only [singleSlopeBox]
    simp only [idx0, ↓reduceIte]
    exact padicIntHaar_exact_pow_dvd e
  have hi_meas : ∀ i ∈ Finset.univ.erase idx0,
      padicIntHaar p (singleSlopeBox p r e i) =
        (p : ℝ≥0∞)⁻¹ ^ ((e * (r - (i : ℕ))) / r + 1) := by
    intro i hi
    have hine : i ≠ idx0 := (Finset.mem_erase.mp hi).1
    have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hine (Fin.ext h)
    dsimp only [singleSlopeBox]
    simp only [hi0, ↓reduceIte]
    exact padicIntHaar_dvd_pow _
  rw [h0_meas, Finset.prod_congr rfl hi_meas, Finset.prod_pow_eq_pow_sum, mul_assoc, ← pow_add]
  have hsum_bij :
      ∑ i ∈ Finset.univ.erase idx0, ((e * (r - (i : ℕ))) / r + 1) =
        ∑ k ∈ Finset.Icc 1 (r - 2), ((e * (r - k)) / r + 1) := by
    refine Finset.sum_bij (fun (i : Fin (r - 1)) _ ↦ (i : ℕ)) (fun i hi ↦ ?_)
      (fun a _ b _ h ↦ Fin.ext h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    · have hine : i ≠ idx0 := (Finset.mem_erase.mp hi).1
      have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hine (Fin.ext h)
      have hilt : (i : ℕ) < r - 1 := i.2
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hi0, by omega⟩
    · rw [Finset.mem_Icc] at hk
      have hk_lt : k < r - 1 := by omega
      have hne0 : (⟨k, hk_lt⟩ : Fin (r - 1)) ≠ idx0 := fun h ↦ by
        have hv := congrArg Fin.val h
        simp [idx0] at hv
        omega
      exact ⟨⟨k, hk_lt⟩, Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩, rfl⟩
  rw [hsum_bij, (singleSlope_exponent_identity hr he).1]

private theorem padicIntPiHaar_sdiff_aboveNewtonDiagonalSet {p r : ℕ} [Fact p.Prime]
    (hr : r.Prime) (hne : r ≠ p) :
    padicIntPiHaar p (r - 1) (tracelessIrreducibleMonicSet p r \ aboveNewtonDiagonalSet p r) =
      (tracelessMonicIrreducibleCount p r : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (r - 1) +
        ∑ e ∈ Finset.Icc 1 (r - 1),
          ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ ((r * e + r + e - 1) / 2) := by
  rw [sdiff_aboveNewtonDiagonalSet_eq_union hr hne]
  have hunion_meas :
      MeasurableSet (⋃ e ∈ Finset.Icc 1 (r - 1), singleSlopeTracelessSet p r e hr.two_le) :=
    Finset.measurableSet_biUnion (Finset.Icc 1 (r - 1)) fun e _ ↦
      measurableSet_singleSlopeTracelessSet hr.two_le
  have hdisj_union :
      Disjoint (modIrreducibleTracelessSet p r)
        (⋃ e ∈ Finset.Icc 1 (r - 1), singleSlopeTracelessSet p r e hr.two_le) := by
    rw [Set.disjoint_iUnion₂_right]
    intro e he
    exact disjoint_modIrreducible_singleSlope hr he
  rw [measure_union hdisj_union hunion_meas,
    measure_biUnion_finset (pairwiseDisjoint_singleSlope hr.two_le)
      (fun e _ ↦ measurableSet_singleSlopeTracelessSet hr.two_le),
    padicIntPiHaar_modIrreducibleTracelessSet hr]
  congr 1
  exact Finset.sum_congr rfl fun e he ↦ padicIntPiHaar_singleSlopeTracelessSet hr he

end PrimePartition

/-! ### 3. Exact Prime-Degree Formula (`Theorem \ref{theoremprimes}`) -/

section TheoremPrimes

/-- **Prime-degree irreducible proportion theorem**: for any prime `r ≠ p`, the proportion of
monic polynomials of degree `r` in `ℤ_[p][X]` that are irreducible equals
`((p^r - p)(1 - p^(-(r+1)/2)) + r(p - 1)(1 - p^(-(r+1)(r-1)/2))) /`
`(r p^r (1 - p^(-r(r+1)/2 + 1))(1 - p^(-(r+1)/2)))`. -/
theorem theoremprimes {p r : ℕ} [Fact p.Prime] (hr : r.Prime) (hne : r ≠ p) :
    irreducibleMonicProportion p r =
      (((p : ℝ) ^ r - p) * (1 - (p : ℝ) ^ (-(((r : ℝ) + 1) / 2))) +
        (r : ℝ) * (p - 1) * (1 - (p : ℝ) ^ (-(((r : ℝ) + 1) * ((r : ℝ) - 1) / 2)))) /
      ((r : ℝ) * (p : ℝ) ^ r *
        (1 - (p : ℝ) ^ (-((r : ℝ) * ((r : ℝ) + 1) / 2) + 1)) *
        (1 - (p : ℝ) ^ (-(((r : ℝ) + 1) / 2)))) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hr_two_le : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.two_le
  have hcop : Nat.Coprime r p := (Nat.coprime_primes hr hp).mpr hne
  rw [lemmaS hr.two_le hcop, padicIntPiHaar_sdiff_aboveNewtonDiagonalSet hr hne,
    padicIntPiHaar_compl_aboveNewtonDiagonalSet hr.two_le]
  have hp_ne0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_inv_top : (p : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hp_ne0
  have hterm0_top :
      (tracelessMonicIrreducibleCount p r : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (r - 1) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hp_inv_top)
  have hsum_top :
      (∑ e ∈ Finset.Icc 1 (r - 1),
        ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ ((r * e + r + e - 1) / 2)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun e _ ↦
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hp_inv_top)
  rw [ENNReal.toReal_add hterm0_top hsum_top, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun e _ ↦
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hp_inv_top))]
  have hterm0_real :
      (tracelessMonicIrreducibleCount p r : ℝ) * (p : ℝ)⁻¹ ^ (r - 1) =
        ((p : ℝ) ^ r - (p : ℝ)) / ((r : ℝ) * (p : ℝ) ^ r) := by
    have hmul_nat : r * p * tracelessMonicIrreducibleCount p r = p ^ r - p := by
      rw [mul_assoc, mul_comm p (tracelessMonicIrreducibleCount p r),
        tracelessMonicIrreducibleCount_mul_eq hcop, prime_mul_monicIrreducibleCount (ZMod p) hr,
        Nat.card_zmod]
    have hp_le_pr : p ≤ p ^ r := Nat.le_self_pow hr.ne_zero p
    have hmul_real : (r : ℝ) * (p : ℝ) * (tracelessMonicIrreducibleCount p r : ℝ) =
        (p : ℝ) ^ r - (p : ℝ) := by
      have hcast := congrArg (Nat.cast : ℕ → ℝ) hmul_nat
      push_cast [hp_le_pr] at hcast
      exact hcast
    have hcnt : (tracelessMonicIrreducibleCount p r : ℝ) =
        ((p : ℝ) ^ r - (p : ℝ)) / ((r : ℝ) * (p : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hr_pos.ne' hp_pos.ne')]
      linarith
    have hpow_r : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ (r - 1) = ((p : ℝ) ^ r)⁻¹ := by
      rw [← pow_succ', Nat.sub_add_cancel hr.pos, inv_pow]
    rw [hcnt]
    calc (((p : ℝ) ^ r - (p : ℝ)) / ((r : ℝ) * (p : ℝ))) * (p : ℝ)⁻¹ ^ (r - 1)
        = ((p : ℝ) ^ r - (p : ℝ)) / (r : ℝ) * ((p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ (r - 1)) := by ring
      _ = ((p : ℝ) ^ r - (p : ℝ)) / ((r : ℝ) * (p : ℝ) ^ r) := by rw [hpow_r]; ring
  set q : ℝ := (p : ℝ) ^ (-(((r : ℝ) + 1) / 2))
  have hq_lt_one : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp_gt_one (by linarith)
  have hq_ne_one : q ≠ 1 := hq_lt_one.ne
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt_one.ne'
  have hsummand_real : ∀ e ∈ Finset.Icc 1 (r - 1),
      (((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ ((r * e + r + e - 1) / 2)).toReal =
        ((p : ℝ) - 1) * ((p : ℝ) ^ ((1 - (r : ℝ)) / 2) * q ^ e) := by
    intro e he
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    have hp_sub_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    obtain ⟨m, hm⟩ := (singleSlope_exponent_identity hr he).2
    have hm_div : (r * e + r + e - 1) / 2 = m := by
      rw [hm, Nat.mul_div_cancel_left m two_pos]
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hre_ge : 1 ≤ r * e + r + e := by nlinarith [hr.two_le]
    have hm_real : -((m : ℕ) : ℝ) =
        (1 - (r : ℝ)) / 2 + (e : ℝ) * (-(((r : ℝ) + 1) / 2)) := by
      have hcast : (2 : ℝ) * (m : ℝ) = (r : ℝ) * (e : ℝ) + (r : ℝ) + (e : ℝ) - 1 := by
        have h := congrArg (Nat.cast : ℕ → ℝ) hm
        push_cast [hre_ge] at h
        exact h.symm
      linarith
    have hpow_rpow : (p : ℝ)⁻¹ ^ m =
        (p : ℝ) ^ ((1 - (r : ℝ)) / 2) * q ^ e := by
      rw [inv_pow, ← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_neg hp_pos.le, hm_real,
        Real.rpow_add hp_pos, mul_comm (e : ℝ), Real.rpow_mul hp_pos.le, Real.rpow_natCast]
    rw [hp_sub_cast, hm_div, hpow_rpow]
  have hsum_real :
      (∑ e ∈ Finset.Icc 1 (r - 1),
        (((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ ((r * e + r + e - 1) / 2)).toReal) =
        ((p : ℝ) - 1) * ((p : ℝ) ^ r)⁻¹ *
          ((1 - (p : ℝ) ^ (-(((r : ℝ) + 1) * ((r : ℝ) - 1) / 2))) / (1 - q)) := by
    rw [Finset.sum_congr rfl hsummand_real, ← Finset.mul_sum, ← Finset.mul_sum]
    have hIcc_eq : Finset.Icc 1 (r - 1) = (Finset.range (r - 1)).image (· + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hx1, hxr⟩
        exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    have hgeom : ∑ e ∈ Finset.Icc 1 (r - 1), q ^ e =
        q * ((1 - q ^ (r - 1)) / (1 - q)) := by
      rw [hIcc_eq, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      simp_rw [pow_succ', ← Finset.mul_sum, geom_sum_eq hq_ne_one]
      rw [← neg_div_neg_eq (1 - q ^ (r - 1)) (1 - q), neg_sub, neg_sub]
    have hpref : (p : ℝ) ^ ((1 - (r : ℝ)) / 2) * q = ((p : ℝ) ^ r)⁻¹ := by
      dsimp only [q]
      rw [← Real.rpow_add hp_pos]
      have hexp : (1 - (r : ℝ)) / 2 + -(((r : ℝ) + 1) / 2) = -((r : ℕ) : ℝ) := by ring
      rw [hexp, Real.rpow_neg hp_pos.le, Real.rpow_natCast]
    have hq_pow : q ^ (r - 1) = (p : ℝ) ^ (-(((r : ℝ) + 1) * ((r : ℝ) - 1) / 2)) := by
      dsimp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Nat.cast_sub hr.pos, Nat.cast_one]
      congr 1
      ring
    rw [hgeom, hq_pow]
    calc ((p : ℝ) - 1) * ((p : ℝ) ^ ((1 - (r : ℝ)) / 2) *
            (q * ((1 - (p : ℝ) ^ (-(((r : ℝ) + 1) * ((r : ℝ) - 1) / 2))) / (1 - q))))
        = ((p : ℝ) - 1) * ((p : ℝ) ^ ((1 - (r : ℝ)) / 2) * q) *
            ((1 - (p : ℝ) ^ (-(((r : ℝ) + 1) * ((r : ℝ) - 1) / 2))) / (1 - q)) := by ring
      _ = ((p : ℝ) - 1) * ((p : ℝ) ^ r)⁻¹ *
            ((1 - (p : ℝ) ^ (-(((r : ℝ) + 1) * ((r : ℝ) - 1) / 2))) / (1 - q)) := by rw [hpref]
  have hden_le : (p : ℝ≥0∞)⁻¹ ^ (r * (r + 1) / 2 - 1) ≤ 1 := by
    have hinv_le : (p : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by exact_mod_cast hp.one_le)
    exact pow_le_one' hinv_le _
  have hden_real :
      (1 - (p : ℝ≥0∞)⁻¹ ^ (r * (r + 1) / 2 - 1)).toReal =
        1 - (p : ℝ) ^ (-((r : ℝ) * ((r : ℝ) + 1) / 2) + 1) := by
    rw [ENNReal.toReal_sub_of_le hden_le ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self r)
    have hdiv_eq : r * (r + 1) / 2 = k := by
      rw [hk, Nat.mul_div_cancel_left k two_pos]
    have hk_pos : 1 ≤ k := by nlinarith [hr.two_le]
    have hexp_den : -(((k - 1 : ℕ) : ℝ)) = -((r : ℝ) * ((r : ℝ) + 1) / 2) + 1 := by
      have hcast : (2 : ℝ) * (k : ℝ) = (r : ℝ) * ((r : ℝ) + 1) := by
        have h := congrArg (Nat.cast : ℕ → ℝ) hk
        push_cast at h
        exact h.symm
      rw [Nat.cast_sub hk_pos, Nat.cast_one]
      linarith
    rw [hdiv_eq, inv_pow, ← Real.rpow_natCast (p : ℝ) (k - 1), ← Real.rpow_neg hp_pos.le,
      hexp_den]
  rw [hterm0_real, hsum_real, hden_real]
  have hpr_ne : (p : ℝ) ^ r ≠ 0 := pow_ne_zero r hp_pos.ne'
  have hnum_eq :
      ((p : ℝ) ^ r - (p : ℝ)) / ((r : ℝ) * (p : ℝ) ^ r) +
          ((p : ℝ) - 1) * ((p : ℝ) ^ r)⁻¹ *
            ((1 - (p : ℝ) ^ (-(((r : ℝ) + 1) * ((r : ℝ) - 1) / 2))) / (1 - q)) =
        (((p : ℝ) ^ r - p) * (1 - q) +
          (r : ℝ) * (p - 1) * (1 - (p : ℝ) ^ (-(((r : ℝ) + 1) * ((r : ℝ) - 1) / 2)))) /
          ((r : ℝ) * (p : ℝ) ^ r * (1 - q)) := by
    field_simp [hr_pos.ne', hpr_ne, h1q_ne]
  rw [hnum_eq, div_div]
  ring

/-- **Quadratic specialization of the prime-degree theorem**: for any odd prime `p ≠ 2`, the
proportion of monic quadratic polynomials in `ℤ_[p][X]` that are irreducible equals
`(p + 2) / (2 * (p + 1))`. -/
theorem theoremprimes_quadratic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    irreducibleMonicProportion p 2 = ((p : ℝ) + 2) / (2 * ((p : ℝ) + 1)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [theoremprimes Nat.prime_two hp2.symm]
  push_cast
  have hexp_eq : -(((2 : ℝ) + 1) * ((2 : ℝ) - 1) / 2) = -(((2 : ℝ) + 1) / 2) := by ring
  have hexp_den : -((2 : ℝ) * ((2 : ℝ) + 1) / 2) + 1 = -(2 : ℝ) := by ring
  have hp_neg2 : (p : ℝ) ^ (-(2 : ℝ)) = ((p : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hp_pos.le, Real.rpow_two]
  rw [hexp_eq, hexp_den, hp_neg2]
  set u : ℝ := (p : ℝ) ^ (-(((2 : ℝ) + 1) / 2))
  have hu_lt_one : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt_one (by norm_num)
  have h1u_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu_lt_one.ne'
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by linarith
  have hden_ne : 2 * (p : ℝ) ^ 2 * (1 - ((p : ℝ) ^ 2)⁻¹) * (1 - u) ≠ 0 := by
    have h1p2 : 1 - ((p : ℝ) ^ 2)⁻¹ ≠ 0 := by
      have hp2_gt : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
      exact sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hp2_gt).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp_pos.ne')) h1p2)
      h1u_ne
  rw [div_eq_div_iff hden_ne (mul_ne_zero two_ne_zero hp1_ne)]
  field_simp [hp_pos.ne']
  ring

end TheoremPrimes

end Papers.arxiv_2408_10534
