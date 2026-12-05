module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Knapp, Chi Hoi Yip, "Upper Bounds on
   Polynomial Root Separation", arXiv:2410.01126, https://arxiv.org/abs/2410.01126, DOI:
   https://doi.org/10.1017/S0004972724001199. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Height.MahlerSeparation
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Set.Card

/-!
# Shared Definitions, Mahler's Bounds, Real Signatures, and Absolute Separation

Foundational carrier abbreviations, Mahler's separation inequalities, real polynomial root
signatures `(t, s)`, and the Section 1 absolute-separation erratum counterexample and repair for
`arXiv:2410.01126` (Knapp and Yip, *Upper Bounds on Polynomial Root Separation*).

## Main declarations

* `Papers.«arxiv-2410.01126».sep`, `Papers.«arxiv-2410.01126».sep_def`,
  `Papers.«arxiv-2410.01126».mahlerMeasure`, `Papers.«arxiv-2410.01126».mahlerMeasure_def`,
  `Papers.«arxiv-2410.01126».absSep`, `Papers.«arxiv-2410.01126».absSep_def`.
* `Papers.«arxiv-2410.01126».mahlerLowerBound`,
  `Papers.«arxiv-2410.01126».mahlerLowerBound_int`,
  `Papers.«arxiv-2410.01126».trivialUpperBound_two_mul_mahler`,
  `Papers.«arxiv-2410.01126».discrUpperBound_mahler`.
* `Papers.«arxiv-2410.01126».HasSignature`, `Papers.«arxiv-2410.01126».hasSignature_iff`,
  `Papers.«arxiv-2410.01126».HasSignature.natDegree_eq`,
  `Papers.«arxiv-2410.01126».HasSignature.all_roots_real_of_sig_zero`,
  `Papers.«arxiv-2410.01126».HasSignature.exists_roots_of_sig_one_one`,
  `Papers.«arxiv-2410.01126».HasSignature.exists_roots_of_sig_zero_two`.
* `Papers.«arxiv-2410.01126».absSep_counterexample_cubic`,
  `Papers.«arxiv-2410.01126».absSep_counterexample_totallyReal`,
  `Papers.«arxiv-2410.01126».absSep_counterexample_quartic`,
  `Papers.«arxiv-2410.01126».absSep_le_sep_of_injOn_norm`.

## Source correspondence

* `upper_bounds_on_polynomial_root_separation.tex`
  (`arXiv:2410.01126`):
  - `\label{def:separation}`: `Papers.«arxiv-2410.01126».sep`, `sep_def`.
  - `\label{def:mahlerMeasure}`: `Papers.«arxiv-2410.01126».mahlerMeasure`, `mahlerMeasure_def`.
  - `\label{thm:mahlerLowerBound}`: `mahlerLowerBound`, `mahlerLowerBound_int`.
  - Section 1, lines 95-98: `trivialUpperBound_two_mul_mahler`, `discrUpperBound_mahler`.
  - Section 1, footnote 2: `HasSignature`, `hasSignature_iff`, `HasSignature.natDegree_eq`.
  - Section 1, line 117 (`abs\,sep`): `absSep`, `absSep_counterexample_cubic`,
    `absSep_counterexample_totallyReal`, `absSep_counterexample_quartic`,
    `absSep_le_sep_of_injOn_norm`.

## Formalization notes

* Section 1, line 117 (`arXiv:2410.01126`) claims `abs sep(f) ≤ sep(f)` for all `f` and states
  that every main theorem immediately produces the same upper bound for `abs sep(f)`. Both claims
  fail whenever `f` has at least two distinct roots of equal modulus and a third root of distinct
  modulus; explicit monic separable counterexamples `(X^2 + 1)(X - 10)` (signature `(1, 1)`),
  `(X^2 - 1)(X - 100)(X - 200)` (signature `(4, 0)`), and `(X^2 + 1)(X^2 + 10000)` (signature
  `(0, 2)`) are formalized alongside the sharp repaired bound under `Set.InjOn norm (f.rootSet ℂ)`.
-/

public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2410_01126

/-- Paper notation `sep(f)` as an `abbrev` for `Polynomial.rootSeparation`. -/
abbrev sep (f : ℂ[X]) : ℝ := Polynomial.rootSeparation f

@[simp, grind =]
theorem sep_def (f : ℂ[X]) : sep f = f.rootSeparation := by rfl

/-- Paper notation `M(f)` as an `abbrev` for `Polynomial.mahlerMeasure`. -/
abbrev mahlerMeasure (f : ℂ[X]) : ℝ := Polynomial.mahlerMeasure f

@[simp, grind =]
theorem mahlerMeasure_def (f : ℂ[X]) : mahlerMeasure f = f.mahlerMeasure := by rfl

/-- Paper notation `abs\,sep(f)` as an `abbrev` for `Polynomial.absRootSeparation`. -/
abbrev absSep (f : ℂ[X]) : ℝ := Polynomial.absRootSeparation f

@[simp, grind =]
theorem absSep_def (f : ℂ[X]) : absSep f = f.absRootSeparation := by rfl

/-- **Theorem (`\label{thm:mahlerLowerBound}`, complex case)**: for separable `f : ℂ[X]` of degree
`n ≥ 2`, `√(3 * ‖f.discr‖) / (n ^ ((n + 2) / 2) * M(f) ^ (n - 1)) < sep(f)`. -/
theorem mahlerLowerBound {f : ℂ[X]} (hsep : f.Separable) (hn : 2 ≤ f.natDegree) :
    Real.sqrt (3 * ‖f.discr‖) /
        ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
          f.mahlerMeasure ^ (f.natDegree - 1)) <
      sep f :=
  hsep.mahler_lower_bound_rootSeparation hn

/-- **Theorem (`\label{thm:mahlerLowerBound}`, integer case)**: for `f : ℤ[X]` of degree `n ≥ 2`
with separable complexification, `√3 / (n ^ ((n + 2) / 2) * M(f_ℂ) ^ (n - 1)) < sep(f_ℂ)`. -/
theorem mahlerLowerBound_int {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℂ)).Separable) (hn : 2 ≤ f.natDegree) :
    Real.sqrt 3 /
        ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
          (f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (f.natDegree - 1)) <
      sep (f.map (Int.castRingHom ℂ)) :=
  mahler_lower_bound_rootSeparation_int hsep hn

/-- **Section 1 trivial upper bound**: for any monic `f : ℂ[X]`, `sep(f) ≤ 2 * M(f)`. -/
theorem trivialUpperBound_two_mul_mahler {f : ℂ[X]} (hf : f.Monic) :
    sep f ≤ 2 * mahlerMeasure f :=
  hf.rootSeparation_le_two_mul_mahlerMeasure

/-- **Section 1 discriminant upper bound**: for monic separable `f : ℂ[X]` of degree `n ≥ 2`,
`sep(f) ≤ n ^ (1 / (n - 1)) * M(f) ^ (2 / n)`. -/
theorem discrUpperBound_mahler {f : ℂ[X]} (hf : f.Monic) (hsep : f.Separable)
    (hn : 2 ≤ f.natDegree) :
    sep f ≤
      (f.natDegree : ℝ) ^ (1 / ((f.natDegree : ℝ) - 1)) *
        mahlerMeasure f ^ (2 / (f.natDegree : ℝ)) :=
  hf.rootSeparation_le_rpow_mahlerMeasure_two_div hsep hn

/-- Real polynomial signature `(t, s)` (`arXiv:2410.01126`, footnote 2): nonzero `f : ℝ[X]` has
`t` distinct real roots and `s` pairs of complex conjugate nonreal roots (represented by `s`
complex roots in the upper half-plane). -/
def HasSignature (f : ℝ[X]) (t s : ℕ) : Prop :=
  f ≠ 0 ∧ (f.rootSet ℝ).ncard = t ∧
    {z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ | 0 < z.im}.ncard = s

/-- Defining characterization of `HasSignature`. -/
theorem hasSignature_iff (f : ℝ[X]) (t s : ℕ) :
    HasSignature f t s ↔
      f ≠ 0 ∧ (f.rootSet ℝ).ncard = t ∧
        {z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ | 0 < z.im}.ncard = s := by
  rfl

private lemma eval_map_ofReal_iff_isRoot {f : ℝ[X]} (x : ℝ) :
    (f.map (algebraMap ℝ ℂ)).IsRoot (x : ℂ) ↔ f.IsRoot x := by
  simpa [Complex.coe_algebraMap] using
    (Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective (x := x) (p := f))

private lemma star_mem_rootSet_complex {f : ℝ[X]} {z : ℂ}
    (hz : z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ) :
    star z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ := by
  rw [mem_rootSet] at hz ⊢
  refine ⟨hz.1, ?_⟩
  have hz' : eval₂ (algebraMap ℝ ℂ) z f = 0 := by
    simpa [aeval_def] using hz.2
  have hstar : star (eval₂ (algebraMap ℝ ℂ) z f) = eval₂ (algebraMap ℝ ℂ) (star z) f := by
    rw [eval₂_eq_sum_range, eval₂_eq_sum_range, star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [star_mul, star_pow, Complex.coe_algebraMap, Complex.star_def, Complex.conj_ofReal,
      mul_comm]
  have hzero : eval₂ (algebraMap ℝ ℂ) (star z) f = 0 := by
    rw [← hstar, hz', star_zero]
  simpa [aeval_def] using hzero

private lemma isCoprime_X_sub_C_ne {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) :=
  isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 (a - b) (sub_ne_zero.mpr hab))

private lemma separable_prod_three {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((X - C a) * (X - C b) * (X - C c)).Separable := by
  have h12 : ((X - C a) * (X - C b)).Separable :=
    separable_X_sub_C.mul separable_X_sub_C (isCoprime_X_sub_C_ne hab)
  exact h12.mul separable_X_sub_C ((isCoprime_X_sub_C_ne hac).mul_left (isCoprime_X_sub_C_ne hbc))

private lemma separable_prod_four {a b c d : ℂ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ((X - C a) * (X - C b) * (X - C c) * (X - C d)).Separable :=
  (separable_prod_three hab hac hbc).mul separable_X_sub_C
    (((isCoprime_X_sub_C_ne had).mul_left (isCoprime_X_sub_C_ne hbd)).mul_left
      (isCoprime_X_sub_C_ne hcd))

/-- For a separable real polynomial `f` of signature `(t, s)`, `f.natDegree = t + 2 * s`. -/
theorem HasSignature.natDegree_eq {f : ℝ[X]} {t s : ℕ} (hsig : HasSignature f t s)
    (hsep : f.Separable) : f.natDegree = t + 2 * s := by
  classical
  rcases hsig with ⟨hf, ht, hs⟩
  set fC := f.map (algebraMap ℝ ℂ)
  have hfC : fC ≠ 0 := map_ne_zero hf
  have hsepC : fC.Separable := hsep.map
  have hsplits : (fC.map (algebraMap ℂ ℂ)).Splits := IsAlgClosed.splits _
  have hcard_C : (fC.rootSet ℂ).ncard = f.natDegree := by
    rw [Set.ncard_eq_toFinset_card' (fC.rootSet ℂ), Set.toFinset_card]
    simpa [fC, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective] using
      Polynomial.card_rootSet_eq_natDegree hsepC hsplits
  let Z : Set ℂ := fC.rootSet ℂ
  let Z0 : Set ℂ := {z ∈ Z | z.im = 0}
  let Zpos : Set ℂ := {z ∈ Z | 0 < z.im}
  let Zneg : Set ℂ := {z ∈ Z | z.im < 0}
  have hZ_fin : Z.Finite := Z.toFinite
  have hZ0_eq : Z0 = Complex.ofReal '' f.rootSet ℝ := by
    ext z
    simp only [Z0, Z, Set.mem_ofPred_eq, mem_rootSet_of_ne hfC, mem_rootSet_of_ne hf,
      Set.mem_image, fC]
    constructor
    · rintro ⟨hroot, him⟩
      refine ⟨z.re, ?_, Complex.ext rfl him.symm⟩
      have hroot' : (f.map (algebraMap ℝ ℂ)).IsRoot (z.re : ℂ) := by
        simpa [IsRoot, aeval_def, eval_map, show (z.re : ℂ) = z from Complex.ext rfl him.symm]
          using hroot
      simpa [IsRoot, aeval_def] using (eval_map_ofReal_iff_isRoot z.re).mp hroot'
    · rintro ⟨x, hx, rfl⟩
      have hx' : (f.map (algebraMap ℝ ℂ)).IsRoot (x : ℂ) :=
        (eval_map_ofReal_iff_isRoot x).mpr (by simpa [IsRoot, aeval_def] using hx)
      exact ⟨by simpa [IsRoot, aeval_def] using hx', Complex.ofReal_im x⟩
  have hZ0_card : Z0.ncard = t := by
    rw [hZ0_eq, Set.ncard_image_of_injective _ Complex.ofReal_injective, ht]
  have hZneg_eq : Zneg = star '' Zpos := by
    ext z
    simp only [Zneg, Zpos, Z, Set.mem_ofPred_eq, Set.mem_image, Complex.star_def]
    constructor
    · intro ⟨hz, him⟩
      refine ⟨star z, ⟨star_mem_rootSet_complex hz, ?_⟩, star_star z⟩
      simpa [Complex.star_def] using neg_pos.mpr him
    · rintro ⟨w, ⟨hw, hwim⟩, rfl⟩
      exact ⟨star_mem_rootSet_complex hw, by simpa [Complex.star_def] using neg_neg_of_pos hwim⟩
  have hZneg_card : Zneg.ncard = s := by
    rw [hZneg_eq, Set.ncard_image_of_injective _ star_injective, hs]
  have hpart1 : Z0 ∪ Zpos ∪ Zneg = Z := by
    ext z
    simp only [Set.mem_union, Z0, Zpos, Zneg, Set.mem_ofPred_eq]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hz
      rcases lt_trichotomy z.im 0 with him | him | him
      · exact Or.inr ⟨hz, him⟩
      · exact Or.inl (Or.inl ⟨hz, him⟩)
      · exact Or.inl (Or.inr ⟨hz, him⟩)
  have hdisj1 : Disjoint Z0 Zpos := Set.disjoint_left.mpr fun z ⟨_, h0⟩ ⟨_, hp⟩ ↦ by linarith
  have hdisj2 : Disjoint (Z0 ∪ Zpos) Zneg := Set.disjoint_left.mpr fun z hz ⟨_, hn⟩ ↦ by
    rcases hz with ⟨_, h0⟩ | ⟨_, hp⟩ <;> linarith
  have hZ0_fin : Z0.Finite := hZ_fin.subset fun _ h ↦ h.1
  have hZpos_fin : Zpos.Finite := hZ_fin.subset fun _ h ↦ h.1
  have hZneg_fin : Zneg.Finite := hZ_fin.subset fun _ h ↦ h.1
  change Z.ncard = f.natDegree at hcard_C
  rw [← hcard_C, ← hpart1, Set.ncard_union_eq hdisj2 (hZ0_fin.union hZpos_fin) hZneg_fin,
    Set.ncard_union_eq hdisj1 hZ0_fin hZpos_fin, hZ0_card, hs, hZneg_card]
  omega

/-- If a separable real polynomial `f` has signature `(t, 0)` (no conjugate pairs), then every
complex root of `f` is real (`z.im = 0`). -/
theorem HasSignature.all_roots_real_of_sig_zero {f : ℝ[X]} {t : ℕ} (hsig : HasSignature f t 0) :
    ∀ z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ, z.im = 0 := by
  rcases hsig with ⟨-, -, hs0⟩
  set Z := (f.map (algebraMap ℝ ℂ)).rootSet ℂ
  have hfin : ({z ∈ Z | 0 < z.im}).Finite := (Z.toFinite.subset fun _ h ↦ h.1)
  have hpos_empty : {z ∈ Z | 0 < z.im} = ∅ :=
    (Set.ncard_eq_zero hfin).mp hs0
  intro z hz
  by_contra hne
  rcases lt_or_gt_of_ne hne with him | him
  · have hmem : star z ∈ {z ∈ Z | 0 < z.im} :=
      ⟨star_mem_rootSet_complex hz, by simpa [Complex.star_def] using neg_pos.mpr him⟩
    rw [hpos_empty] at hmem
    exact hmem
  · have hmem : z ∈ {z ∈ Z | 0 < z.im} := ⟨hz, him⟩
    rw [hpos_empty] at hmem
    exact hmem

/-- Decomposition of a monic real cubic of signature `(1, 1)` into one real root `α`
and one conjugate pair `β, star β` (`0 < β.im`). -/
theorem HasSignature.exists_roots_of_sig_one_one {f : ℝ[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 3) (hsig : HasSignature f 1 1) :
    ∃ (α : ℝ) (β : ℂ), 0 < β.im ∧
      f.map (algebraMap ℝ ℂ) = (X - C (α : ℂ)) * (X - C β) * (X - C (star β)) := by
  rcases hsig with ⟨-, ht, hs⟩
  set fC := f.map (algebraMap ℝ ℂ)
  have hfinR : Finite (f.rootSet ℝ) := (f.rootSet ℝ).toFinite
  obtain ⟨α, hα_set⟩ := Set.ncard_pos (hs := hfinR) |>.mp (by omega : 0 < (f.rootSet ℝ).ncard)
  have hα_root : f.IsRoot α := (mem_rootSet.mp hα_set).2
  have hfinC : Finite {z ∈ fC.rootSet ℂ | 0 < z.im} :=
    (fC.rootSet ℂ).toFinite.subset fun _ h ↦ h.1
  obtain ⟨β, hβ_mem, hβ_im⟩ :=
    Set.ncard_pos (hs := hfinC) |>.mp (by omega : 0 < {z ∈ fC.rootSet ℂ | 0 < z.im}.ncard)
  have hβ_root : fC.IsRoot β := (mem_rootSet.mp hβ_mem).2
  have hstar_root : fC.IsRoot (star β) := (mem_rootSet.mp (star_mem_rootSet_complex hβ_mem)).2
  have hne_1 : (α : ℂ) ≠ β := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_2 : (α : ℂ) ≠ star β := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_3 : β ≠ star β := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hprod_dvd : (X - C (α : ℂ)) * (X - C β) * (X - C (star β)) ∣ fC := by
    have hd1 : (X - C (α : ℂ)) ∣ fC :=
      dvd_iff_isRoot.mpr ((eval_map_ofReal_iff_isRoot α).mpr hα_root)
    have hd2 : (X - C β) ∣ fC := dvd_iff_isRoot.mpr hβ_root
    have hd3 : (X - C (star β)) ∣ fC := dvd_iff_isRoot.mpr hstar_root
    exact ((isCoprime_X_sub_C_ne hne_1).mul_dvd hd1 hd2 |> fun h12 ↦
      ((isCoprime_X_sub_C_ne hne_2).mul_left (isCoprime_X_sub_C_ne hne_3)).mul_dvd h12 hd3)
  have hmonic_lhs : ((X - C (α : ℂ)) * (X - C β) * (X - C (star β))).Monic :=
    ((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)
  have hmonic_rhs : fC.Monic := hf.map (algebraMap ℝ ℂ)
  have hdeg_lhs : ((X - C (α : ℂ)) * (X - C β) * (X - C (star β))).natDegree = 3 := by
    have h12 : ((X - C (α : ℂ)) * (X - C β)).Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
    rw [Monic.natDegree_mul h12 (monic_X_sub_C _),
      Monic.natDegree_mul (monic_X_sub_C _) (monic_X_sub_C _)]
    simp
  have hdeg_rhs : fC.natDegree = 3 := by
    simpa [fC, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective] using hdeg
  refine ⟨α, β, hβ_im, eq_of_monic_of_dvd_of_natDegree_le hmonic_lhs hmonic_rhs
    hprod_dvd (by omega)⟩

/-- Decomposition of a monic real quartic of signature `(0, 2)` into two conjugate pairs
`α, star α` and `β, star β` (`0 < α.im`, `0 < β.im`, `‖α‖ ≤ ‖β‖`, `α ≠ β`). -/
theorem HasSignature.exists_roots_of_sig_zero_two {f : ℝ[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 4) (hsig : HasSignature f 0 2) :
    ∃ α β : ℂ, 0 < α.im ∧ 0 < β.im ∧ ‖α‖ ≤ ‖β‖ ∧ α ≠ β ∧
      f.map (algebraMap ℝ ℂ) =
        (X - C α) * (X - C (star α)) * (X - C β) * (X - C (star β)) := by
  rcases hsig with ⟨-, -, hs⟩
  set fC := f.map (algebraMap ℝ ℂ)
  set Zpos := {z ∈ fC.rootSet ℂ | 0 < z.im}
  have hZpos_fin : Zpos.Finite := (fC.rootSet ℂ).toFinite.subset fun _ h ↦ h.1
  have : Finite Zpos := hZpos_fin
  have hnotsub : ¬ Zpos.Subsingleton := fun hsub ↦ by
    have := Set.ncard_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Set.not_subsingleton_iff.mp hnotsub
  wlog huv_norm : ‖u‖ ≤ ‖v‖ generalizing u v
  · exact this v hv u hu huv.symm (le_of_not_ge huv_norm)
  rcases hu with ⟨hu_mem, hu_im⟩
  rcases hv with ⟨hv_mem, hv_im⟩
  have hu_root : fC.IsRoot u := (mem_rootSet.mp hu_mem).2
  have hustar_root : fC.IsRoot (star u) := (mem_rootSet.mp (star_mem_rootSet_complex hu_mem)).2
  have hv_root : fC.IsRoot v := (mem_rootSet.mp hv_mem).2
  have hvstar_root : fC.IsRoot (star v) := (mem_rootSet.mp (star_mem_rootSet_complex hv_mem)).2
  have hne_u_us : u ≠ star u := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_v_vs : v ≠ star v := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_u_vs : u ≠ star v := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_us_v : star u ≠ v := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_us_vs : star u ≠ star v := fun h ↦ huv (star_injective h)
  have hd12 : (X - C u) * (X - C (star u)) ∣ fC :=
    (isCoprime_X_sub_C_ne hne_u_us).mul_dvd (dvd_iff_isRoot.mpr hu_root)
      (dvd_iff_isRoot.mpr hustar_root)
  have hd123 : (X - C u) * (X - C (star u)) * (X - C v) ∣ fC :=
    ((isCoprime_X_sub_C_ne huv).mul_left (isCoprime_X_sub_C_ne hne_us_v)).mul_dvd hd12
      (dvd_iff_isRoot.mpr hv_root)
  have hd1234 : (X - C u) * (X - C (star u)) * (X - C v) * (X - C (star v)) ∣ fC :=
    (((isCoprime_X_sub_C_ne hne_u_vs).mul_left (isCoprime_X_sub_C_ne hne_us_vs)).mul_left
      (isCoprime_X_sub_C_ne hne_v_vs)).mul_dvd hd123 (dvd_iff_isRoot.mpr hvstar_root)
  have hm12 : ((X - C u) * (X - C (star u))).Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have hm123 : ((X - C u) * (X - C (star u)) * (X - C v)).Monic := hm12.mul (monic_X_sub_C _)
  have hm1234 : ((X - C u) * (X - C (star u)) * (X - C v) * (X - C (star v))).Monic :=
    hm123.mul (monic_X_sub_C _)
  have hdeg_lhs :
      ((X - C u) * (X - C (star u)) * (X - C v) * (X - C (star v))).natDegree = 4 := by
    rw [Monic.natDegree_mul hm123 (monic_X_sub_C _),
      Monic.natDegree_mul hm12 (monic_X_sub_C _),
      Monic.natDegree_mul (monic_X_sub_C _) (monic_X_sub_C _)]
    simp
  have hdeg_rhs : fC.natDegree = 4 := by
    simpa [fC, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective] using hdeg
  refine ⟨u, v, hu_im, hv_im, huv_norm, huv,
    eq_of_monic_of_dvd_of_natDegree_le hm1234 (hf.map (algebraMap ℝ ℂ))
      hd1234 (by omega)⟩

/-! ### Line 117 absolute-separation erratum counterexamples and sharp repair -/

private lemma isRoot_cubic_ce_iff (z : ℂ) :
    ((X ^ 2 + 1) * (X - 10) : ℂ[X]).IsRoot z ↔ z = Complex.I ∨ z = -Complex.I ∨ z = 10 := by
  rw [IsRoot.def, eval_mul, eval_add, eval_pow, eval_X, eval_one, eval_sub, eval_X, eval_ofNat,
    mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | rfl)
    · have hsq : z ^ 2 = -1 := by linear_combination h
      have hdiff : (z - Complex.I) * (z + Complex.I) = 0 := by
        linear_combination hsq - Complex.I_sq
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (add_eq_zero_iff_eq_neg.mp h2))
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;> simp

/-- **Erratum counterexample (line 117, cubic signature `(1, 1)`)**:
`f(X) = (X^2 + 1)(X - 10) ∈ ℝ[X]` is monic and separable of degree `3` with signature `(1, 1)`,
yet `sep(f) = 2 < 9 = absSep(f)`, violating `absSep(f) ≤ sep(f)` as well as
`absSep(f) ≤ √(3 * M(f))` and `absSep(f) ≤ 2 * M(f)^(1/2)`. -/
theorem absSep_counterexample_cubic :
    let fR : ℝ[X] := (X ^ 2 + 1) * (X - 10)
    let f : ℂ[X] := fR.map (algebraMap ℝ ℂ)
    fR.Monic ∧ fR.Separable ∧ fR.natDegree = 3 ∧ HasSignature fR 1 1 ∧
      sep f = 2 ∧ absSep f = 9 ∧ sep f < absSep f ∧
      Real.sqrt (3 * mahlerMeasure f) < absSep f ∧
      2 * mahlerMeasure f ^ ((1 : ℝ) / 2) < absSep f := by
  intro fR f
  have hf_eq : f = (X ^ 2 + 1) * (X - 10) := by
    simp only [f, fR, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_sub, Polynomial.map_ofNat]
  have hfac : f = (X - C Complex.I) * (X - C (-Complex.I)) * (X - C (10 : ℂ)) := by
    rw [hf_eq, show (1 : ℂ[X]) = C 1 by rfl, show (10 : ℂ[X]) = C 10 by rfl,
      show (1 : ℂ) = -(Complex.I ^ 2) by simp]
    simp only [map_neg, map_pow]
    ring
  have hf_ne : f ≠ 0 := by
    rw [hf_eq]
    intro h
    have h0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) h
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, eval_sub, eval_ofNat,
      eval_zero] at h0
    norm_num at h0
  have hfR_monic : fR.Monic :=
    (monic_X_pow_add_C (1 : ℝ) (by decide)).mul (monic_X_sub_C 10)
  have hfC_sep : f.Separable := by
    rw [hfac]
    exact separable_prod_three
      (by intro h; have := congrArg Complex.im h; simp at this; norm_num at this)
      (by intro h; have := congrArg Complex.im h; simp at this)
      (by intro h; have := congrArg Complex.im h; simp at this)
  have hfR_sep : fR.Separable := (separable_map (algebraMap ℝ ℂ)).mp hfC_sep
  have hfR_deg : fR.natDegree = 3 := by
    have hm1 : (X ^ 2 + C (1 : ℝ)).Monic := monic_X_pow_add_C (1 : ℝ) (by decide)
    have hm2 : (X - C (10 : ℝ)).Monic := monic_X_sub_C 10
    have hfR_eq : fR = (X ^ 2 + C (1 : ℝ)) * (X - C (10 : ℝ)) := by rfl
    rw [hfR_eq, Monic.natDegree_mul hm1 hm2, natDegree_X_pow_add_C, natDegree_X_sub_C]
  have hfR_ne : fR ≠ 0 := hfR_monic.ne_zero
  have hrootR : fR.rootSet ℝ = {10} := by
    ext x
    rw [mem_rootSet_of_ne hfR_ne]
    constructor
    · intro hx
      dsimp only [fR] at hx
      simp only [aeval_mul, aeval_add, map_pow, aeval_X, map_one, aeval_sub, map_ofNat,
        mul_eq_zero, sub_eq_zero] at hx
      rcases hx with hx1 | rfl
      · nlinarith [sq_nonneg x]
      · simp
    · intro hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      simp [fR]
  have hZpos : {z ∈ f.rootSet ℂ | 0 < z.im} = {Complex.I} := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_rootSet_of_ne hf_ne, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hroot, him⟩
      have hroot' : f.IsRoot z := by simpa [IsRoot, aeval_def] using hroot
      rw [hf_eq] at hroot'
      rcases (isRoot_cubic_ce_iff z).mp hroot' with rfl | rfl | rfl
      · rfl
      · simp [Complex.neg_im, Complex.I_im] at him; norm_num at him
      · simp at him
    · rintro rfl
      refine ⟨?_, by simp⟩
      have hroot' : f.IsRoot Complex.I := by
        rw [hf_eq]; exact (isRoot_cubic_ce_iff Complex.I).mpr (Or.inl rfl)
      simpa [IsRoot, aeval_def] using hroot'
  have hsig : HasSignature fR 1 1 :=
    ⟨hfR_ne, by rw [hrootR, Set.ncard_singleton], by simpa [f] using congrArg Set.ncard hZpos⟩
  have hsep_val : sep f = 2 := by
    rw [sep_def]
    have hrI : f.IsRoot Complex.I := by rw [hf_eq]; exact (isRoot_cubic_ce_iff _).mpr (Or.inl rfl)
    have hrmI : f.IsRoot (-Complex.I) := by
      rw [hf_eq]; exact (isRoot_cubic_ce_iff _).mpr (Or.inr (Or.inl rfl))
    have hr10 : f.IsRoot 10 := by
      rw [hf_eq]; exact (isRoot_cubic_ce_iff _).mpr (Or.inr (Or.inr rfl))
    have hcard2 : 2 ≤ (f.rootSet ℂ).ncard := by
      have : Finite (f.rootSet ℂ) := (f.rootSet ℂ).toFinite
      by_contra hlt
      have hsub := Set.ncard_le_one_iff_subsingleton.mp (by omega : (f.rootSet ℂ).ncard ≤ 1)
      have heq := hsub (mem_rootSet.mpr ⟨hf_ne, hrI⟩) (mem_rootSet.mpr ⟨hf_ne, hr10⟩)
      have := congrArg Complex.im heq
      simp at this
    refine le_antisymm ?_ ?_
    · calc
        f.rootSeparation ≤ ‖Complex.I - (-Complex.I)‖ :=
          rootSeparation_le_norm_sub hf_ne hrI hrmI
            (by intro h; have := congrArg Complex.im h; simp at this; norm_num at this)
        _ = 2 := by
          rw [show Complex.I - (-Complex.I) = (2 : ℂ) * Complex.I by ring, norm_mul]; simp
    · rw [le_rootSeparation_iff hcard2]
      intro α β hα hβ hne
      rw [hf_eq] at hα hβ
      rcases (isRoot_cubic_ce_iff α).mp hα with rfl | rfl | rfl <;>
        rcases (isRoot_cubic_ce_iff β).mp hβ with rfl | rfl | rfl
      · exact (hne rfl).elim
      · rw [show Complex.I - (-Complex.I) = (2 : ℂ) * Complex.I by ring, norm_mul]; simp
      · have hsq : ‖Complex.I - (10 : ℂ)‖ ^ 2 = 101 := by
          rw [Complex.sq_norm]; simp [Complex.normSq]; norm_num
        nlinarith [norm_nonneg (Complex.I - (10 : ℂ))]
      · rw [show -Complex.I - Complex.I = (-2 : ℂ) * Complex.I by ring, norm_mul]; simp
      · exact (hne rfl).elim
      · have hsq : ‖-Complex.I - (10 : ℂ)‖ ^ 2 = 101 := by
          rw [Complex.sq_norm]; simp [Complex.normSq]; norm_num
        nlinarith [norm_nonneg (-Complex.I - (10 : ℂ))]
      · have hsq : ‖(10 : ℂ) - Complex.I‖ ^ 2 = 101 := by
          rw [Complex.sq_norm]; simp [Complex.normSq]; norm_num
        nlinarith [norm_nonneg ((10 : ℂ) - Complex.I)]
      · have hsq : ‖(10 : ℂ) - (-Complex.I)‖ ^ 2 = 101 := by
          rw [Complex.sq_norm]; simp [Complex.normSq]; norm_num
        nlinarith [norm_nonneg ((10 : ℂ) - (-Complex.I))]
      · exact (hne rfl).elim
  have habs_val : absSep f = 9 := by
    rw [absSep_def, absRootSeparation_def]
    have hs :
        {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ‖α‖ ≠ ‖β‖ ∧ d = |‖α‖ - ‖β‖|} = {9} := by
      ext d
      simp only [Set.mem_ofPred_eq, mem_rootSet, ne_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨α, ⟨_, hα⟩, β, ⟨_, hβ⟩, hne, rfl⟩
        rw [hf_eq] at hα hβ
        rcases (isRoot_cubic_ce_iff α).mp hα with rfl | rfl | rfl <;>
          rcases (isRoot_cubic_ce_iff β).mp hβ with rfl | rfl | rfl <;>
          simp only [norm_neg, Complex.norm_I, Complex.norm_ofNat] at hne ⊢ <;>
          first | (norm_num; done) | (exfalso; simp at hne)
      · rintro rfl
        refine ⟨10, ⟨hf_ne, by rw [hf_eq]; exact (isRoot_cubic_ce_iff _).mpr (Or.inr (Or.inr rfl))⟩,
          Complex.I, ⟨hf_ne, by rw [hf_eq]; exact (isRoot_cubic_ce_iff _).mpr (Or.inl rfl)⟩,
          by simp, by simp; norm_num⟩
    rw [hs, csInf_singleton]
  have hM_val : mahlerMeasure f = 10 := by
    rw [mahlerMeasure_def, hfac, mahlerMeasure_mul, mahlerMeasure_mul,
      mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C]
    norm_num
  refine ⟨hfR_monic, hfR_sep, hfR_deg, hsig, hsep_val, habs_val, ?_, ?_, ?_⟩
  · linarith
  · rw [hM_val, habs_val]
    rw [show (9 : ℝ) = Real.sqrt 81 by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [hM_val, habs_val]
    have h10 : (10 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 10 := by rw [Real.sqrt_eq_rpow]
    rw [h10]
    have hsqrt : Real.sqrt 10 < 4 := by
      rw [show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- **Erratum counterexample (line 117, totally real degree-4 signature `(4, 0)`)**:
`f(X) = (X^2 - 1)(X - 100)(X - 200) ∈ ℝ[X]` is monic and separable of degree `4` with signature
`(4, 0)`, yet `sep(f) = 2 < 99 = absSep(f)` and `(6.33 / 4) * M(f)^(1/3) < absSep(f)`. -/
theorem absSep_counterexample_totallyReal :
    let fR : ℝ[X] := (X ^ 2 - 1) * (X - 100) * (X - 200)
    let f : ℂ[X] := fR.map (algebraMap ℝ ℂ)
    fR.Monic ∧ fR.Separable ∧ fR.natDegree = 4 ∧ HasSignature fR 4 0 ∧
      sep f = 2 ∧ absSep f = 99 ∧ sep f < absSep f ∧
      (6.33 / 4 : ℝ) * mahlerMeasure f ^ ((1 : ℝ) / 3) < absSep f := by
  intro fR f
  have hfacC : f = (X - 1) * (X + 1) * (X - 100) * (X - 200) := by
    simp only [f, fR, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
    ring
  have hf_ne : f ≠ 0 := by
    rw [hfacC]
    intro h
    have h0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) h
    simp only [eval_mul, eval_sub, eval_add, eval_X, eval_one, eval_ofNat, eval_zero] at h0
    norm_num at h0
  have hrootC : ∀ z : ℂ, f.IsRoot z ↔ z = 1 ∨ z = -1 ∨ z = 100 ∨ z = 200 := fun z ↦ by
    rw [hfacC, IsRoot.def, eval_mul, eval_mul, eval_mul, eval_sub, eval_add, eval_sub, eval_sub,
      eval_X, eval_one, eval_ofNat]
    simp [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]
  have hfR_monic : fR.Monic :=
    ((monic_X_pow_sub_C (1 : ℝ) (by decide)).mul (monic_X_sub_C 100)).mul (monic_X_sub_C 200)
  have hfR_ne : fR ≠ 0 := hfR_monic.ne_zero
  have hfC_sep : f.Separable := by
    rw [hfacC, show (1 : ℂ[X]) = C 1 by rfl, show (100 : ℂ[X]) = C 100 by rfl,
      show (200 : ℂ[X]) = C 200 by rfl, show X + C 1 = X - C (-1 : ℂ) by simp]
    exact separable_prod_four (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hfR_sep : fR.Separable := (separable_map (algebraMap ℝ ℂ)).mp hfC_sep
  have hfR_deg : fR.natDegree = 4 := by
    have hm12 : ((X ^ 2 - C (1 : ℝ)) * (X - C (100 : ℝ))).Monic :=
      (monic_X_pow_sub_C (1 : ℝ) (by decide)).mul (monic_X_sub_C 100)
    have hfR_eq : fR = (X ^ 2 - C (1 : ℝ)) * (X - C (100 : ℝ)) * (X - C (200 : ℝ)) := rfl
    rw [hfR_eq, Monic.natDegree_mul hm12 (monic_X_sub_C 200),
      Monic.natDegree_mul (monic_X_pow_sub_C (1 : ℝ) (by decide)) (monic_X_sub_C 100),
      natDegree_X_pow_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have hrootR : fR.rootSet ℝ = {1, -1, 100, 200} := by
    ext x
    rw [mem_rootSet_of_ne hfR_ne]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hx' : fR.IsRoot x := by simpa [IsRoot, aeval_def] using hx
      have hxC : f.IsRoot (x : ℂ) := (eval_map_ofReal_iff_isRoot x).mpr hx'
      rcases (hrootC (x : ℂ)).mp hxC with h | h | h | h <;>
        have h' := congrArg Complex.re h <;> simp at h' <;> simp [h']
    · rintro (rfl | rfl | rfl | rfl) <;> simp [fR]
  have hcardR : (fR.rootSet ℝ).ncard = 4 := by
    have hfin : ({(-1 : ℝ), 100, 200} : Set ℝ).Finite :=
      (Set.finite_singleton _).insert _ |>.insert _
    rw [hrootR, Set.ncard_insert_of_notMem (by norm_num) hfin,
      Set.ncard_insert_of_notMem (by norm_num) ((Set.finite_singleton _).insert _),
      Set.ncard_pair (by norm_num)]
  have hZpos : {z ∈ f.rootSet ℂ | 0 < z.im} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_rootSet_of_ne hf_ne, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hz him
    have hz' : f.IsRoot z := by simpa [IsRoot, aeval_def] using hz
    rcases (hrootC z).mp hz' with rfl | rfl | rfl | rfl <;> simp at him
  have hsig : HasSignature fR 4 0 :=
    ⟨hfR_ne, hcardR, by simpa [f] using congrArg Set.ncard hZpos⟩
  have hsep_val : sep f = 2 := by
    rw [sep_def]
    have hr1 : f.IsRoot 1 := (hrootC 1).mpr (Or.inl rfl)
    have hrm1 : f.IsRoot (-1) := (hrootC (-1)).mpr (Or.inr (Or.inl rfl))
    have hcard2 : 2 ≤ (f.rootSet ℂ).ncard := by
      have : Finite (f.rootSet ℂ) := (f.rootSet ℂ).toFinite
      by_contra hlt
      have hsub := Set.ncard_le_one_iff_subsingleton.mp (by omega : (f.rootSet ℂ).ncard ≤ 1)
      have heq := hsub (mem_rootSet.mpr ⟨hf_ne, hr1⟩) (mem_rootSet.mpr ⟨hf_ne, hrm1⟩)
      norm_num at heq
    refine le_antisymm ?_ ?_
    · calc
        f.rootSeparation ≤ ‖(1 : ℂ) - (-1)‖ :=
          rootSeparation_le_norm_sub hf_ne hr1 hrm1 (by norm_num)
        _ = 2 := by norm_num
    · rw [le_rootSeparation_iff hcard2]
      intro α β hα hβ hne
      rcases (hrootC α).mp hα with rfl | rfl | rfl | rfl <;>
        rcases (hrootC β).mp hβ with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | norm_num
  have habs_val : absSep f = 99 := by
    rw [absSep_def, absRootSeparation_def]
    have hr100 : f.IsRoot 100 := (hrootC 100).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hr1 : f.IsRoot 1 := (hrootC 1).mpr (Or.inl rfl)
    have h99_mem : (99 : ℝ) ∈
        {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ‖α‖ ≠ ‖β‖ ∧ d = |‖α‖ - ‖β‖|} :=
      ⟨100, mem_rootSet.mpr ⟨hf_ne, hr100⟩, 1, mem_rootSet.mpr ⟨hf_ne, hr1⟩,
        by norm_num, by norm_num⟩
    refine le_antisymm (csInf_le ⟨0, fun d ⟨_, _, _, _, _, hd⟩ ↦ hd ▸ abs_nonneg _⟩ h99_mem) ?_
    refine le_csInf ⟨99, h99_mem⟩ ?_
    rintro d ⟨α, hα, β, hβ, hne, rfl⟩
    rw [mem_rootSet] at hα hβ
    rcases (hrootC α).mp hα.2 with rfl | rfl | rfl | rfl <;>
      rcases (hrootC β).mp hβ.2 with rfl | rfl | rfl | rfl <;>
      simp only [norm_one, norm_neg, Complex.norm_ofNat] at hne ⊢ <;>
      first | (norm_num; done) | (exfalso; simp at hne)
  have hM_val : mahlerMeasure f = 20000 := by
    rw [mahlerMeasure_def, hfacC, show (1 : ℂ[X]) = C 1 by rfl,
      show X + C (1 : ℂ) = X - C (-1 : ℂ) by simp,
      show (100 : ℂ[X]) = C 100 by rfl, show (200 : ℂ[X]) = C 200 by rfl,
      mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_mul,
      mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C]
    norm_num
  refine ⟨hfR_monic, hfR_sep, hfR_deg, hsig, hsep_val, habs_val, ?_, ?_⟩
  · linarith
  · rw [hM_val, habs_val]
    have hrpow : (20000 : ℝ) ^ ((1 : ℝ) / 3) < 28 := by
      have h3 : ((20000 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < (28 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((20000 : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num),
          show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) h3
    nlinarith

/-- **Erratum counterexample (line 117, quartic signature `(0, 2)`)**:
`f(X) = (X^2 + 1)(X^2 + 10000) ∈ ℝ[X]` is monic and separable of degree `4` with signature
`(0, 2)`, yet `sep(f) = 2 < 99 = absSep(f)` and `√2 * M(f)^(1/4) < absSep(f)`. -/
theorem absSep_counterexample_quartic :
    let fR : ℝ[X] := (X ^ 2 + 1) * (X ^ 2 + 10000)
    let f : ℂ[X] := fR.map (algebraMap ℝ ℂ)
    fR.Monic ∧ fR.Separable ∧ fR.natDegree = 4 ∧ HasSignature fR 0 2 ∧
      sep f = 2 ∧ absSep f = 99 ∧ sep f < absSep f ∧
      Real.sqrt 2 * mahlerMeasure f ^ ((1 : ℝ) / 4) < absSep f := by
  intro fR f
  have hfacC : f = (X - C Complex.I) * (X - C (-Complex.I)) *
      (X - C (100 * Complex.I)) * (X - C (-100 * Complex.I)) := by
    have hf_simp : f = (X ^ 2 + 1) * (X ^ 2 + 10000) := by
      simp only [f, fR, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
    have hf1 : (X ^ 2 + 1 : ℂ[X]) = (X - C Complex.I) * (X - C (-Complex.I)) := by
      rw [show (1 : ℂ[X]) = C 1 by rfl, show (1 : ℂ) = -(Complex.I ^ 2) by simp]
      simp only [map_neg, map_pow]
      ring
    have hf2 : (X ^ 2 + 10000 : ℂ[X]) =
        (X - C (100 * Complex.I)) * (X - C (-100 * Complex.I)) := by
      rw [show (10000 : ℂ[X]) = C 10000 by rfl,
        show (10000 : ℂ) = -((100 * Complex.I) ^ 2) by rw [mul_pow, Complex.I_sq]; norm_num,
        show (-100 * Complex.I : ℂ) = -(100 * Complex.I) by ring]
      simp only [map_neg, map_pow]
      ring
    rw [hf_simp, hf1, hf2]
    ring
  have hf_ne : f ≠ 0 := by
    rw [hfacC]
    intro h
    have h0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) h
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_zero, zero_sub] at h0
    have h1 : Complex.I ≠ 0 := Complex.I_ne_zero
    simp [h1] at h0
  have hrootC : ∀ z : ℂ, f.IsRoot z ↔
      z = Complex.I ∨ z = -Complex.I ∨ z = 100 * Complex.I ∨ z = -100 * Complex.I := fun z ↦ by
    rw [hfacC, IsRoot.def, eval_mul, eval_mul, eval_mul, eval_sub, eval_sub, eval_sub, eval_sub,
      eval_X, eval_C, eval_C, eval_C, eval_C]
    simp only [mul_eq_zero, sub_eq_zero, or_assoc]
  have hfR_monic : fR.Monic :=
    (monic_X_pow_add_C (1 : ℝ) (by decide)).mul (monic_X_pow_add_C 10000 (by decide))
  have hfR_ne : fR ≠ 0 := hfR_monic.ne_zero
  have hfC_sep : f.Separable := by
    rw [hfacC]
    exact separable_prod_four
      (by intro h; have := congrArg Complex.im h; norm_num at this)
      (by intro h; have := congrArg Complex.im h; norm_num at this)
      (by intro h; have := congrArg Complex.im h; norm_num at this)
      (by intro h; have := congrArg Complex.im h; norm_num at this)
      (by intro h; have := congrArg Complex.im h; norm_num at this)
      (by intro h; have := congrArg Complex.im h; norm_num at this)
  have hfR_sep : fR.Separable := (separable_map (algebraMap ℝ ℂ)).mp hfC_sep
  have hfR_deg : fR.natDegree = 4 := by
    have hm1 : (X ^ 2 + C (1 : ℝ)).Monic := monic_X_pow_add_C (1 : ℝ) (by decide)
    have hm2 : (X ^ 2 + C (10000 : ℝ)).Monic := monic_X_pow_add_C (10000 : ℝ) (by decide)
    have hfR_eq : fR = (X ^ 2 + C (1 : ℝ)) * (X ^ 2 + C (10000 : ℝ)) := rfl
    rw [hfR_eq, Monic.natDegree_mul hm1 hm2, natDegree_X_pow_add_C, natDegree_X_pow_add_C]
  have hrootR : fR.rootSet ℝ = ∅ := by
    ext x
    rw [mem_rootSet_of_ne hfR_ne]
    simp only [Set.mem_empty_iff_false, iff_false]
    intro h
    dsimp only [fR] at h
    simp only [aeval_mul, aeval_add, map_pow, aeval_X, map_one, map_ofNat, mul_eq_zero] at h
    rcases h with h1 | h2 <;> nlinarith [sq_nonneg x]
  have hZpos : {z ∈ f.rootSet ℂ | 0 < z.im} = {Complex.I, 100 * Complex.I} := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_rootSet_of_ne hf_ne, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, him⟩
      have hz' : f.IsRoot z := by simpa [IsRoot, aeval_def] using hz
      rcases (hrootC z).mp hz' with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso; simp only [Complex.neg_im, Complex.I_im] at him; linarith
      · exact Or.inr rfl
      · exfalso; norm_num at him
    · rintro (rfl | rfl)
      · exact ⟨by simpa [IsRoot, aeval_def] using (hrootC Complex.I).mpr (Or.inl rfl), by simp⟩
      · exact ⟨by simpa [IsRoot, aeval_def] using (hrootC _).mpr (Or.inr (Or.inr (Or.inl rfl))),
          by simp⟩
  have hcard_Zpos : {z ∈ f.rootSet ℂ | 0 < z.im}.ncard = 2 := by
    rw [hZpos, Set.ncard_pair (by intro h; have := congrArg Complex.im h; norm_num at this)]
  have hsig : HasSignature fR 0 2 :=
    ⟨hfR_ne, by rw [hrootR, Set.ncard_empty], by simpa [f] using hcard_Zpos⟩
  have hsep_val : sep f = 2 := by
    rw [sep_def]
    have hrI : f.IsRoot Complex.I := (hrootC _).mpr (Or.inl rfl)
    have hrmI : f.IsRoot (-Complex.I) := (hrootC _).mpr (Or.inr (Or.inl rfl))
    have hcard2 : 2 ≤ (f.rootSet ℂ).ncard := by
      have : Finite (f.rootSet ℂ) := (f.rootSet ℂ).toFinite
      by_contra hlt
      have hsub := Set.ncard_le_one_iff_subsingleton.mp (by omega : (f.rootSet ℂ).ncard ≤ 1)
      have heq := hsub (mem_rootSet.mpr ⟨hf_ne, hrI⟩) (mem_rootSet.mpr ⟨hf_ne, hrmI⟩)
      have := congrArg Complex.im heq; norm_num at this
    refine le_antisymm ?_ ?_
    · calc
        f.rootSeparation ≤ ‖Complex.I - (-Complex.I)‖ :=
          rootSeparation_le_norm_sub hf_ne hrI hrmI
            (by intro h; have := congrArg Complex.im h; norm_num at this)
        _ = 2 := by
          rw [show Complex.I - (-Complex.I) = (2 : ℂ) * Complex.I by ring, norm_mul]; simp
    · rw [le_rootSeparation_iff hcard2]
      intro α β hα hβ hne
      rcases (hrootC α).mp hα with rfl | rfl | rfl | rfl <;>
        rcases (hrootC β).mp hβ with rfl | rfl | rfl | rfl <;>
        try (exact (hne rfl).elim)
      · rw [show Complex.I - (-Complex.I) = (2 : ℂ) * Complex.I by ring, norm_mul]; simp
      · rw [show Complex.I - 100 * Complex.I = (-99 : ℂ) * Complex.I by ring, norm_mul]; norm_num
      · rw [show Complex.I - (-100 * Complex.I) = (101 : ℂ) * Complex.I by ring, norm_mul]; norm_num
      · rw [show -Complex.I - Complex.I = (-2 : ℂ) * Complex.I by ring, norm_mul]; simp
      · rw [show -Complex.I - 100 * Complex.I = (-101 : ℂ) * Complex.I by ring, norm_mul]; norm_num
      · rw [show -Complex.I - (-100 * Complex.I) = (99 : ℂ) * Complex.I by ring, norm_mul]; norm_num
      · rw [show 100 * Complex.I - Complex.I = (99 : ℂ) * Complex.I by ring, norm_mul]; norm_num
      · rw [show 100 * Complex.I - (-Complex.I) = (101 : ℂ) * Complex.I by ring, norm_mul]; norm_num
      · rw [show 100 * Complex.I - (-100 * Complex.I) = (200 : ℂ) * Complex.I by ring, norm_mul]
        norm_num
      · rw [show -100 * Complex.I - Complex.I = (-101 : ℂ) * Complex.I by ring, norm_mul]
        norm_num
      · rw [show -100 * Complex.I - (-Complex.I) = (-99 : ℂ) * Complex.I by ring, norm_mul]
        norm_num
      · rw [show -100 * Complex.I - 100 * Complex.I = (-200 : ℂ) * Complex.I by ring, norm_mul]
        norm_num
  have habs_val : absSep f = 99 := by
    rw [absSep_def, absRootSeparation_def]
    have h99_mem : (99 : ℝ) ∈
        {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ‖α‖ ≠ ‖β‖ ∧ d = |‖α‖ - ‖β‖|} :=
      ⟨100 * Complex.I, mem_rootSet.mpr ⟨hf_ne, (hrootC _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩,
        Complex.I, mem_rootSet.mpr ⟨hf_ne, (hrootC _).mpr (Or.inl rfl)⟩,
        by norm_num, by norm_num⟩
    refine le_antisymm (csInf_le ⟨0, fun d ⟨_, _, _, _, _, hd⟩ ↦ hd ▸ abs_nonneg _⟩ h99_mem) ?_
    refine le_csInf ⟨99, h99_mem⟩ ?_
    rintro d ⟨α, hα, β, hβ, hne, rfl⟩
    rw [mem_rootSet] at hα hβ
    rcases (hrootC α).mp hα.2 with rfl | rfl | rfl | rfl <;>
      rcases (hrootC β).mp hβ.2 with rfl | rfl | rfl | rfl <;>
      simp only [norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one] at hne ⊢ <;>
      first | (norm_num; done) | (exfalso; simp at hne)
  have hM_val : mahlerMeasure f = 10000 := by
    rw [mahlerMeasure_def, hfacC, mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_mul,
      mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C]
    simp; norm_num
  refine ⟨hfR_monic, hfR_sep, hfR_deg, hsig, hsep_val, habs_val, ?_, ?_⟩
  · linarith
  · rw [hM_val, habs_val]
    have hrpow : (10000 : ℝ) ^ ((1 : ℝ) / 4) = 10 := by
      rw [show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hrpow]
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- **Sharp repair (line 117)**: if all distinct roots of `f : ℂ[X]` have distinct moduli
(`Set.InjOn norm (f.rootSet ℂ)`), then `absSep f ≤ sep f`. -/
theorem absSep_le_sep_of_injOn_norm {f : ℂ[X]} (hinj : Set.InjOn norm (f.rootSet ℂ)) :
    absSep f ≤ sep f :=
  Polynomial.absRootSeparation_le_rootSeparation_of_injOn_norm hinj

end Papers.arxiv_2410_01126

end
