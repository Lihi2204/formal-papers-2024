module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlin Wang, "Expansions in completions of
   global function fields", arXiv:2404.09175v1, https://arxiv.org/abs/2404.09175. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Papers.arxiv_2404_09175.Defs

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Formal Power-Series and Laurent-Series Embeddings $k⟦\pi⟧$ and $k((\pi))$

Construction and valuation/algebraicity properties of the canonical $k$-algebra embeddings
`PowerSeries k →ₐ[k] P.Completion` (`X ↦ π`) and `LaurentSeries k →ₐ[k] P.Completion`, together
with the embedded local subfield `laurentSubfield` representing $\mathbb{F}_q((\pi)) \subseteq K_v$.

## Main declarations

* `Papers.«arxiv-2404.09175».Place.powerSeriesPiEmbedding`: canonical $k$-algebra embedding
  `PowerSeries k →ₐ[k] P.Completion` sending `PowerSeries.X` to `π`.
* `Papers.«arxiv-2404.09175».Place.laurentPiEmbedding`: induced $k$-algebra embedding
  `LaurentSeries k →ₐ[k] P.Completion`.
* `Papers.«arxiv-2404.09175».Place.laurentSubfield`: the embedded subfield $k((\pi))$ inside
  `P.Completion`.
* `Papers.«arxiv-2404.09175».isAlgebraicOver_powerSeriesPiEmbedding_of_isAlgebraic` and
  `Papers.«arxiv-2404.09175».isAlgebraicOver_laurentPiEmbedding_of_isAlgebraic`: transfer of
  algebraicity along `powerSeriesPiEmbedding` and `laurentPiEmbedding`.

## Source correspondence

* `arXiv:2404.09175v1`, Section 2, opening paragraph ($\mathbb{F}_q(\pi)$ and its completion
  $\mathbb{F}_q((\pi))$ inside $K_v$) and Section 3 (`\label{atm to alg}`,
  `\label{add-cls case of B}`).
-/

public section

open scoped LaurentSeries PowerSeries Polynomial WithZero RatFunc

namespace Papers.arxiv_2404_09175

namespace Place

open TauCeti (Place)

section LaurentPiEmbedding
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma term_mem_filtration_emb {P : Place k F} {π c : P.Completion}
    (hc : c ∈ P.completionPlace.integers) (j : ℤ) :
    c * π ^ j ∈ P.completionPlace.filtration (j * P.completionPlace.ord π) := by
  have h2 := P.completionPlace.mem_filtration_ord (π ^ j); rw [P.completionPlace.ord_zpow] at h2
  simpa only [zero_add] using
    P.completionPlace.mul_mem_filtration (P.completionPlace.mem_filtration_zero_iff.mpr hc) h2

private lemma eq_zero_of_forall_mem_filtration_emb {P : Place k F} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) {z : P.Completion}
    (hz : ∀ N : ℕ, z ∈ P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)) :
    z = 0 := by
  by_contra hz0; let N : ℕ := (P.completionPlace.ord z).toNat + 1
  have hle := (P.completionPlace.mem_filtration_iff_le_ord hz0).mp (hz N)
  have hN : P.completionPlace.ord z < (N : ℤ) := by dsimp [N]; omega
  have h1 : (N : ℤ) ≤ (N : ℤ) * P.completionPlace.ord π :=
    le_mul_of_one_le_right (Nat.cast_nonneg N) (by omega)
  omega

private lemma existsUnique_series_limit_emb {P : Place k F} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) {c : ℕ → P.Completion}
    (hc : ∀ n, c n ∈ P.completionPlace.integers) :
    ∃! y : P.Completion, ∀ N : ℕ, y - ∑ n ∈ Finset.range N, c n * π ^ (n : ℤ) ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
  let S : ℕ → P.Completion := fun N ↦ ∑ n ∈ Finset.range N, c n * π ^ (n : ℤ)
  have hdiff : ∀ ⦃N M : ℕ⦄, N ≤ M → S M - S N ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := fun N M hNM ↦ by
    dsimp only [S]
    rw [← Finset.sum_Ico_eq_sub _ hNM]
    refine Submodule.sum_mem _ fun n hn ↦ P.completionPlace.filtration_antitone
      (mul_le_mul_of_nonneg_right (by have := (Finset.mem_Ico.mp hn).1; omega) hπ.le)
      (term_mem_filtration_emb (hc n) (n : ℤ))
  obtain ⟨y, hy⟩ := P.exists_forall_sub_mem_completionPlace_filtration (fun N M hNM ↦
    P.completionPlace.filtration_antitone (le_mul_of_one_le_right (Nat.cast_nonneg N) (by omega))
      (hdiff hNM))
  have hto : ((P.completionPlace.ord π).toNat : ℤ) = P.completionPlace.ord π := by omega
  have hy_filt : ∀ N : ℕ, y - S N ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := fun N ↦ by
    have hM_eq : ((N * (P.completionPlace.ord π).toNat : ℕ) : ℤ) =
        (N : ℤ) * P.completionPlace.ord π := by rw [Nat.cast_mul, hto]
    have h1 := hy (N * (P.completionPlace.ord π).toNat); rw [hM_eq] at h1
    convert (P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)).add_mem h1
      (hdiff (Nat.le_mul_of_pos_right N (Int.lt_toNat.mpr hπ))) using 1; ring
  refine ⟨y, hy_filt, fun z hz ↦
    sub_eq_zero.mp (eq_zero_of_forall_mem_filtration_emb hπ fun N ↦ ?_)⟩
  convert (P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)).sub_mem
    (hz N) (hy_filt N) using 1; ring

variable (P : Place k F)

private noncomputable def powerSeriesPartialSum {π : P.Completion} (f : PowerSeries k)
    (N : ℕ) : P.Completion := (f.trunc N).eval₂ (algebraMap k P.Completion) π

private lemma powerSeriesPartialSum_eq_sum {π : P.Completion} (f : PowerSeries k) (N : ℕ) :
    powerSeriesPartialSum P (π := π) f N =
      ∑ n ∈ Finset.range N, algebraMap k P.Completion (PowerSeries.coeff n f) * π ^ n :=
  PowerSeries.eval₂_trunc_eq_sum_range π (algebraMap k P.Completion) N f

private lemma existsUnique_powerSeriesPiLimit {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (f : PowerSeries k) :
    ∃! x : P.Completion, ∀ N : ℕ, x - powerSeriesPartialSum P (π := π) f N ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
  simpa only [powerSeriesPartialSum_eq_sum, zpow_natCast] using
    existsUnique_series_limit_emb hπ (fun n ↦ P.completionPlace.algebraMap_mem_integers _)

private noncomputable def powerSeriesPiFun {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (f : PowerSeries k) : P.Completion :=
  (existsUnique_powerSeriesPiLimit P hπ f).exists.choose

private lemma powerSeriesPiFun_spec {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    (f : PowerSeries k) (N : ℕ) :
    powerSeriesPiFun P hπ f - powerSeriesPartialSum P (π := π) f N ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) :=
  (existsUnique_powerSeriesPiLimit P hπ f).exists.choose_spec N

private lemma eq_powerSeriesPiFun {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    {f : PowerSeries k} {x : P.Completion}
    (hx : ∀ N : ℕ, x - powerSeriesPartialSum P (π := π) f N ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)) :
    x = powerSeriesPiFun P hπ f :=
  (existsUnique_powerSeriesPiLimit P hπ f).unique hx (powerSeriesPiFun_spec P hπ f)

/-- The canonical `k`-algebra embedding `PowerSeries k →ₐ[k] P.Completion` sending `X ↦ π`. -/
noncomputable def powerSeriesPiEmbedding {π : P.Completion} (hπ : 0 < P.completionPlace.ord π) :
    PowerSeries k →ₐ[k] P.Completion where
  toFun := powerSeriesPiFun P hπ
  map_one' := by
    symm; refine eq_powerSeriesPiFun P hπ fun N ↦ ?_; cases N <;> simp [powerSeriesPartialSum]
  map_mul' f g := by
    symm; refine eq_powerSeriesPiFun P hπ fun N ↦ ?_
    have hf0 : powerSeriesPiFun P hπ f ∈ P.completionPlace.filtration 0 := by
      simpa [powerSeriesPartialSum] using powerSeriesPiFun_spec P hπ f 0
    have hg0 : powerSeriesPiFun P hπ g ∈ P.completionPlace.filtration 0 := by
      simpa [powerSeriesPartialSum] using powerSeriesPiFun_spec P hπ g 0
    have hsf0 : powerSeriesPartialSum P (π := π) f N ∈ P.completionPlace.filtration 0 := by
      rw [powerSeriesPartialSum_eq_sum]
      exact Submodule.sum_mem _ fun n _ ↦ P.completionPlace.filtration_antitone
        (mul_nonneg (Nat.cast_nonneg n) hπ.le)
        (by simpa only [zpow_natCast] using
          term_mem_filtration_emb (P.completionPlace.algebraMap_mem_integers _) n)
    have h1 := P.completionPlace.mul_mem_filtration (powerSeriesPiFun_spec P hπ f N) hg0
    have h2 := P.completionPlace.mul_mem_filtration hsf0 (powerSeriesPiFun_spec P hπ g N)
    rw [add_zero] at h1; rw [zero_add] at h2
    let r : k[X] := f.trunc N * g.trunc N - (f * g).trunc N
    have hr_coeff : ∀ d < N, r.coeff d = 0 := fun d hd ↦ by
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hd,
        PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hd, ← Polynomial.coe_mul,
        Polynomial.coeff_coe, sub_self]
    have hprod : powerSeriesPartialSum P (π := π) f N * powerSeriesPartialSum P (π := π) g N -
        powerSeriesPartialSum P (π := π) (f * g) N ∈
          P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
      dsimp [powerSeriesPartialSum]
      rw [← Polynomial.eval₂_mul, ← Polynomial.eval₂_sub, show f.trunc N * g.trunc N -
        (f * g).trunc N = r from rfl, Polynomial.eval₂_eq_sum]
      refine Submodule.sum_mem _ fun d hd ↦ ?_
      have hNd : N ≤ d := not_lt.mp fun hlt ↦ (Polynomial.mem_support_iff.mp hd) (hr_coeff d hlt)
      refine P.completionPlace.filtration_antitone
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNd) hπ.le) ?_
      simpa only [zpow_natCast] using
        term_mem_filtration_emb (P.completionPlace.algebraMap_mem_integers (r.coeff d)) d
    convert (P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)).add_mem
      ((P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)).add_mem h1 h2)
      hprod using 1; ring
  map_zero' := by symm; exact eq_powerSeriesPiFun P hπ fun N ↦ by simp [powerSeriesPartialSum]
  map_add' f g := by
    symm; refine eq_powerSeriesPiFun P hπ fun N ↦ ?_
    rw [show powerSeriesPartialSum P (π := π) (f + g) N =
      powerSeriesPartialSum P (π := π) f N + powerSeriesPartialSum P (π := π) g N by
        dsimp [powerSeriesPartialSum]; rw [map_add, Polynomial.eval₂_add]]
    convert (P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)).add_mem
      (powerSeriesPiFun_spec P hπ f N) (powerSeriesPiFun_spec P hπ g N) using 1; ring
  commutes' c := by
    symm; refine eq_powerSeriesPiFun P hπ fun N ↦ ?_
    cases N with
    | zero =>
      simpa [powerSeriesPartialSum] using
        P.completionPlace.mem_filtration_zero_iff.mpr (P.completionPlace.algebraMap_mem_integers c)
    | succ N =>
      rw [powerSeriesPartialSum, PowerSeries.algebraMap_eq, PowerSeries.trunc_C,
        Polynomial.eval₂_C, sub_self]; exact Submodule.zero_mem _

private lemma powerSeriesPiEmbedding_apply {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    (f : PowerSeries k) : powerSeriesPiEmbedding P hπ f = powerSeriesPiFun P hπ f := by
  dsimp only [powerSeriesPiEmbedding]; rfl

@[simp] theorem powerSeriesPiEmbedding_X {π : P.Completion} (hπ : 0 < P.completionPlace.ord π) :
    powerSeriesPiEmbedding P hπ PowerSeries.X = π := by
  rw [powerSeriesPiEmbedding_apply]; symm; refine eq_powerSeriesPiFun P hπ fun N ↦ ?_
  rcases lt_trichotomy N 1 with h0 | rfl | h2
  · obtain rfl : N = 0 := by omega
    simpa [powerSeriesPartialSum] using P.completionPlace.filtration_antitone hπ.le
      (P.completionPlace.mem_filtration_ord π)
  · simpa [powerSeriesPartialSum] using P.completionPlace.mem_filtration_ord π
  · rw [powerSeriesPartialSum, PowerSeries.trunc_X_of h2, Polynomial.eval₂_X, sub_self]
    exact Submodule.zero_mem _

private lemma powerSeriesPiFun_ord_of_ne_zero {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) {f : PowerSeries k} (hf : f ≠ 0) :
    powerSeriesPiFun P hπ f ≠ 0 ∧ P.completionPlace.ord (powerSeriesPiFun P hπ f) =
      (f.order.toNat : ℤ) * P.completionPlace.ord π := by
  let d : ℕ := f.order.toNat
  have hord : f.order = (d : ℕ∞) :=
    (ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr hf)).symm
  have hsum : powerSeriesPartialSum P (π := π) f (d + 1) =
      algebraMap k P.Completion (PowerSeries.coeff d f) * π ^ d := by
    rw [powerSeriesPartialSum_eq_sum]
    refine Finset.sum_eq_single d (fun b hb hbd ↦ ?_)
      (fun hdmem ↦ (hdmem (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim)
    have hlt : (b : ℕ∞) < f.order := by
      rw [hord]; exact Nat.cast_lt.mpr (by have := Finset.mem_range.mp hb; omega)
    simp [PowerSeries.coeff_of_lt_order b hlt]
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  have hs_ne : powerSeriesPartialSum P (π := π) f (d + 1) ≠ 0 := by
    rw [hsum]; exact mul_ne_zero ((map_ne_zero _).mpr (PowerSeries.coeff_order hf))
      (pow_ne_zero d hπ0)
  have hs_ord : P.completionPlace.ord (powerSeriesPartialSum P (π := π) f (d + 1)) =
      (d : ℤ) * P.completionPlace.ord π := by
    rw [hsum, P.completionPlace.ord_mul ((map_ne_zero _).mpr (PowerSeries.coeff_order hf))
      (pow_ne_zero d hπ0), P.completionPlace.ord_algebraMap, zero_add, P.completionPlace.ord_pow]
  have hrem := powerSeriesPiFun_spec P hπ f (d + 1)
  rcases eq_or_ne (powerSeriesPiFun P hπ f - powerSeriesPartialSum P (π := π) f (d + 1)) 0 with
    hzero | hne
  · rw [sub_eq_zero.mp hzero]; exact ⟨hs_ne, hs_ord⟩
  · have hle := (P.completionPlace.mem_filtration_iff_le_ord hne).mp hrem
    have hlt : P.completionPlace.ord (powerSeriesPartialSum P (π := π) f (d + 1)) <
        P.completionPlace.ord
          (powerSeriesPiFun P hπ f - powerSeriesPartialSum P (π := π) f (d + 1)) := by
      rw [hs_ord]; push_cast at hle; nlinarith
    have hne_fun : powerSeriesPiFun P hπ f ≠ 0 := fun h0 ↦ by
      rw [h0, zero_sub, P.completionPlace.ord_neg] at hlt; exact lt_irrefl _ hlt
    have hmin := P.completionPlace.ord_add_eq_min_of_ord_ne hne hs_ne (ne_of_gt hlt)
    rw [sub_add_cancel] at hmin; exact ⟨hne_fun, by rw [hmin, min_eq_right hlt.le, hs_ord]⟩

/-- `powerSeriesPiEmbedding P hπ` scales `PowerSeries.order` by `P.completionPlace.ord π`. -/
theorem ord_powerSeriesPiEmbedding {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    (f : PowerSeries k) : P.completionPlace.ord (powerSeriesPiEmbedding P hπ f) =
      (f.order.toNat : ℤ) * P.completionPlace.ord π := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [powerSeriesPiEmbedding_apply]; exact (powerSeriesPiFun_ord_of_ne_zero P hπ hf).2

/-- `powerSeriesPiEmbedding P hπ` is injective. -/
theorem powerSeriesPiEmbedding_injective {π : P.Completion} (hπ : 0 < P.completionPlace.ord π) :
    Function.Injective (powerSeriesPiEmbedding P hπ) := by
  rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0
  rw [powerSeriesPiEmbedding_apply] at hf; exact (powerSeriesPiFun_ord_of_ne_zero P hπ hf0).1 hf

/-- Every power series in `k⟦π⟧` lies in the valuation ring `P.completionPlace.integers`. -/
theorem powerSeriesPiEmbedding_mem_integers {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    (f : PowerSeries k) : powerSeriesPiEmbedding P hπ f ∈ P.completionPlace.integers := by
  rw [powerSeriesPiEmbedding_apply]; apply P.completionPlace.mem_filtration_zero_iff.mp
  simpa [powerSeriesPartialSum] using powerSeriesPiFun_spec P hπ f 0

/-- Evaluating `powerSeriesPiEmbedding P hπ` on a coerced polynomial agrees with `aeval π`. -/
theorem powerSeriesPiEmbedding_coe_polynomial {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    (p : k[X]) : powerSeriesPiEmbedding P hπ (p : PowerSeries k) = Polynomial.aeval π p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add, map_add, hp, hq, map_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow, ← PowerSeries.algebraMap_eq,
      AlgHom.commutes, powerSeriesPiEmbedding_X, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]

/-- The canonical `k`-algebra embedding `LaurentSeries k →ₐ[k] P.Completion` sending
`HahnSeries.single 1 1` to `π`. -/
noncomputable def laurentPiEmbedding {π : P.Completion} (hπ : 0 < P.completionPlace.ord π) :
    LaurentSeries k →ₐ[k] P.Completion :=
  IsFractionRing.liftAlgHom (powerSeriesPiEmbedding_injective P hπ)

@[simp] theorem laurentPiEmbedding_coe_powerSeries {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (f : PowerSeries k) :
    laurentPiEmbedding P hπ (f : LaurentSeries k) = powerSeriesPiEmbedding P hπ f := by
  change (IsFractionRing.liftAlgHom (powerSeriesPiEmbedding_injective P hπ) :
    LaurentSeries k →ₐ[k] P.Completion) (algebraMap (PowerSeries k) (LaurentSeries k) f) =
    powerSeriesPiEmbedding P hπ f
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl

@[simp] theorem laurentPiEmbedding_single {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    (n : ℤ) (c : k) :
    laurentPiEmbedding P hπ (HahnSeries.single n c) = algebraMap k P.Completion c * π ^ n := by
  have hsingle : (HahnSeries.single n c : LaurentSeries k) = algebraMap k (LaurentSeries k) c *
      ((PowerSeries.X : PowerSeries k) : LaurentSeries k) ^ n := by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_X, ← RatFunc.single_zpow, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one]
  rw [hsingle, map_mul, map_zpow₀, AlgHom.commutes, laurentPiEmbedding_coe_powerSeries,
    powerSeriesPiEmbedding_X]

/-- `laurentPiEmbedding P hπ` scales Laurent order by `P.completionPlace.ord π`. -/
theorem ord_laurentPiEmbedding {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    (f : LaurentSeries k) :
    P.completionPlace.ord (laurentPiEmbedding P hπ f) = f.order * P.completionPlace.ord π := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
    have hps_ne : f.powerSeriesPart ≠ 0 := (LaurentSeries.powerSeriesPart_eq_zero f).not.mpr hf
    have hps_ord : f.powerSeriesPart.order = 0 := by
      refine le_zero_iff.mp (PowerSeries.order_le 0 fun h0 ↦ ?_)
      rw [LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero] at h0
      exact HahnSeries.coeff_order_eq_zero.not.mpr hf h0
    have himg_ne : powerSeriesPiEmbedding P hπ f.powerSeriesPart ≠ 0 :=
      (map_ne_zero_iff _ (powerSeriesPiEmbedding_injective P hπ)).mpr hps_ne
    have hmul : laurentPiEmbedding P hπ f =
        π ^ f.order * powerSeriesPiEmbedding P hπ f.powerSeriesPart := by
      conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart f]
      rw [map_mul, laurentPiEmbedding_single, laurentPiEmbedding_coe_powerSeries, map_one, one_mul]
    rw [hmul, P.completionPlace.ord_mul (zpow_ne_zero _ hπ0) himg_ne,
      P.completionPlace.ord_zpow, ord_powerSeriesPiEmbedding, hps_ord, ENat.toNat_zero,
      Nat.cast_zero, zero_mul, add_zero]

/-- `laurentPiEmbedding P hπ f` lies in `P.completionPlace.integers` if and only if `f` comes from
a formal power series. -/
theorem laurentPiEmbedding_mem_integers_iff {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    (f : LaurentSeries k) :
    laurentPiEmbedding P hπ f ∈ P.completionPlace.integers ↔
      ∃ g : PowerSeries k, (g : LaurentSeries k) = f := by
  rw [← LaurentSeries.val_le_one_iff_eq_coe, LaurentSeries.valuation_le_one_iff]
  constructor
  · intro hf n hn; by_contra hcoeff
    have hord_le : f.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hcoeff
    have hnonneg := P.completionPlace.mem_integers_iff_ord_nonneg.mp hf
    rw [ord_laurentPiEmbedding] at hnonneg
    have hord_nn : 0 ≤ f.order := by nlinarith
    omega
  · intro hf; rcases eq_or_ne f 0 with rfl | hf0
    · simp
    · rw [P.completionPlace.mem_integers_iff_ord_nonneg, ord_laurentPiEmbedding]
      have hord_nn : 0 ≤ f.order := by
        by_contra hlt; exact HahnSeries.coeff_order_eq_zero.not.mpr hf0 (hf f.order (not_le.mp hlt))
      exact mul_nonneg hord_nn hπ.le

/-- `laurentPiEmbedding P hπ` maps rational Laurent series onto `k(π)`. -/
theorem image_range_ratFunc_laurentPiEmbedding {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) :
    laurentPiEmbedding P hπ '' Set.range (algebraMap (RatFunc k) (LaurentSeries k)) =
      (IntermediateField.adjoin k ({π} : Set P.Completion) : Set P.Completion) := by
  let ψ : RatFunc k →ₐ[k] P.Completion :=
    { toRingHom := (laurentPiEmbedding P hπ).toRingHom.comp
        (algebraMap (RatFunc k) (LaurentSeries k))
      commutes' := fun c ↦ by
        change laurentPiEmbedding P hπ (algebraMap (RatFunc k) (LaurentSeries k)
          (algebraMap k (RatFunc k) c)) = algebraMap k P.Completion c
        rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← RatFunc.coePolynomial_eq_algebraMap,
          show algebraMap (RatFunc k) (LaurentSeries k) (Polynomial.C c : RatFunc k) =
            ((Polynomial.C c : RatFunc k) : LaurentSeries k) from rfl,
          ← RatFunc.coe_coe, Polynomial.coe_C, ← PowerSeries.algebraMap_eq,
          laurentPiEmbedding_coe_powerSeries, AlgHom.commutes] }
  have hcomp : RingHom.comp (ψ : RatFunc k →+* P.Completion) (algebraMap k[X] (RatFunc k)) =
      ((Polynomial.aeval π : k[X] →ₐ[k] P.Completion) : k[X] →+* P.Completion) := by
    apply Polynomial.ringHom_ext'
    · ext c; simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
        RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ψ.commutes, Polynomial.aeval_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
        RatFunc.algebraMap_X, Polynomial.aeval_X]
      change laurentPiEmbedding P hπ (algebraMap (RatFunc k) (LaurentSeries k) RatFunc.X) = π
      rw [show algebraMap (RatFunc k) (LaurentSeries k) RatFunc.X =
        ((RatFunc.X : RatFunc k) : LaurentSeries k) from rfl, RatFunc.coe_X]
      simp
  have hfieldRange : ψ.fieldRange = IntermediateField.adjoin k ({π} : Set P.Completion) :=
    IsFractionRing.algHom_fieldRange_eq_of_comp_eq_of_range_eq hcomp
      (Algebra.adjoin_singleton_eq_range_aeval k π).symm
  rw [← hfieldRange]; ext y; simp [ψ, Set.mem_image]

/-- `laurentPiEmbedding P hπ` restricts to a bijection between rational Laurent series
and `k(π)`. -/
theorem bijOn_range_ratFunc_laurentPiEmbedding {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) :
    Set.BijOn (laurentPiEmbedding P hπ) (Set.range (algebraMap (RatFunc k) (LaurentSeries k)))
      (IntermediateField.adjoin k ({π} : Set P.Completion) : Set P.Completion) :=
  ⟨fun _ hx ↦ image_range_ratFunc_laurentPiEmbedding P hπ ▸ Set.mem_image_of_mem _ hx,
    (laurentPiEmbedding P hπ).injective.injOn,
    (image_range_ratFunc_laurentPiEmbedding P hπ).symm.subset⟩

/-- `laurentPiEmbedding P hπ f` lies in `k(π)` if and only if `f` is a rational Laurent series. -/
theorem laurentPiEmbedding_mem_adjoin_iff {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    (f : LaurentSeries k) :
    laurentPiEmbedding P hπ f ∈ IntermediateField.adjoin k ({π} : Set P.Completion) ↔
      LaurentSeries.IsRational f := by
  have hinj : Function.Injective (laurentPiEmbedding P hπ) := (laurentPiEmbedding P hπ).injective
  rw [← SetLike.mem_coe, ← image_range_ratFunc_laurentPiEmbedding P hπ, hinj.mem_set_image,
    LaurentSeries.isRational_iff]

/-- The embedded subfield `k((π))` inside `P.Completion`, defined as
`(laurentPiEmbedding P hπ).fieldRange`. -/
noncomputable def laurentSubfield {π : P.Completion} (hπ : 0 < P.completionPlace.ord π) :
    IntermediateField k P.Completion := (laurentPiEmbedding P hπ).fieldRange
theorem laurentSubfield_def {π : P.Completion} (hπ : 0 < P.completionPlace.ord π) :
    laurentSubfield P hπ = (laurentPiEmbedding P hπ).fieldRange := (rfl)
theorem mem_laurentSubfield_iff {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    {x : P.Completion} :
    x ∈ laurentSubfield P hπ ↔ x ∈ Set.range (laurentPiEmbedding P hπ) := (Iff.rfl)
/-- The rational function subfield `k(π)` is contained in `laurentSubfield P hπ`. -/
theorem adjoin_le_laurentSubfield {π : P.Completion} (hπ : 0 < P.completionPlace.ord π) :
    IntermediateField.adjoin k ({π} : Set P.Completion) ≤ laurentSubfield P hπ := by
  rw [IntermediateField.adjoin_le_iff]; intro y hy
  rw [Set.mem_singleton_iff.mp hy, SetLike.mem_coe, mem_laurentSubfield_iff]
  exact ⟨HahnSeries.single 1 1, by simp⟩
end LaurentPiEmbedding

end Place

section AlgebraicEmbeddings

open TauCeti

private lemma isAlgebraicOver_iff_isAlgebraic_completionEmbedding {k F : Type*} [Field k] [Field F]
    [Algebra k F] (P : Place k F) (x : P.Completion) :
    let _ : Algebra F P.Completion := P.completionEmbedding.toAlgebra
    Place.IsAlgebraicOver P x ↔ IsAlgebraic F x := by
  let _ : Algebra F P.Completion := P.completionEmbedding.toAlgebra
  rw [Place.isAlgebraicOver_iff]
  let e : F ≃+* P.completionEmbedding.fieldRange :=
    RingEquiv.ofBijective P.completionEmbedding.rangeRestrictField
      ⟨fun a b h ↦ P.completionEmbedding.injective (congrArg Subtype.val h),
        fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩
  have hcomp : (algebraMap P.completionEmbedding.fieldRange P.Completion).comp e.toRingHom =
      algebraMap F P.Completion := by
    ext y; rfl
  constructor
  · rintro ⟨R, hR_ne, hR_eval⟩
    refine ⟨R.map e.symm.toRingHom, ?_, ?_⟩
    · intro h0; apply hR_ne; refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      have hn := congrArg (fun p : F[X] ↦ p.coeff n) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, map_eq_zero] at hn
      exact hn
    · have hcomp' : (algebraMap F P.Completion).comp e.symm.toRingHom =
          algebraMap P.completionEmbedding.fieldRange P.Completion := by
        ext z
        change P.completionEmbedding (e.symm z) = z.1
        have hez : e (e.symm z) = z := e.apply_symm_apply z
        exact congrArg Subtype.val hez
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp']
      exact hR_eval
  · rintro ⟨S, hS_ne, hS_eval⟩
    refine ⟨S.map e.toRingHom, ?_, ?_⟩
    · intro h0; apply hS_ne; ext n
      have hn := congrArg (fun p : (P.completionEmbedding.fieldRange)[X] ↦ p.coeff n) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, map_eq_zero] at hn
      exact hn
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      exact hS_eval

/-- If `f : PowerSeries k` is algebraic over `k[X]` and `π` is algebraic over `F`, then
`Place.powerSeriesPiEmbedding P hπ f` is algebraic over `F`. -/
lemma isAlgebraicOver_powerSeriesPiEmbedding_of_isAlgebraic {k F : Type*} [Field k] [Field F]
    [Algebra k F] (P : Place k F) {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    (hπ_alg : Place.IsAlgebraicOver P π) {f : PowerSeries k} (hf : IsAlgebraic k[X] f) :
    Place.IsAlgebraicOver P (Place.powerSeriesPiEmbedding P hπ f) := by
  obtain ⟨Q, hQ_ne, hQ_eval⟩ := hf
  let φ : k[X] →+* P.Completion :=
    (Place.powerSeriesPiEmbedding P hπ).toRingHom.comp
      (Polynomial.coeToPowerSeries.ringHom (R := k))
  have hcoe_inj : Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := k)) := by
    intro p q h
    ext n
    simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff n) h
  have hφ_inj : Function.Injective φ :=
    (Place.powerSeriesPiEmbedding_injective P hπ).comp hcoe_inj
  let _ : Algebra F P.Completion := P.completionEmbedding.toAlgebra
  have hπ_isAlg : IsAlgebraic F π :=
    (isAlgebraicOver_iff_isAlgebraic_completionEmbedding P π).mp hπ_alg
  let E : IntermediateField F P.Completion := IntermediateField.adjoin F ({π} : Set P.Completion)
  have hφ_mem : ∀ p : k[X], φ p ∈ E := by
    intro p
    change Place.powerSeriesPiEmbedding P hπ (p : PowerSeries k) ∈ E
    rw [Place.powerSeriesPiEmbedding_coe_polynomial P hπ p, Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range]
    refine sum_mem fun n _ ↦ ?_
    refine E.mul_mem ?_ (E.pow_mem (IntermediateField.subset_adjoin F _ (Set.mem_singleton π)) n)
    have hcomm : algebraMap k P.Completion (p.coeff n) =
        algebraMap F P.Completion (algebraMap k F (p.coeff n)) :=
      IsScalarTower.algebraMap_apply k F P.Completion (p.coeff n)
    rw [hcomm]; exact E.algebraMap_mem _
  let ψ : k[X] →+* E := φ.codRestrict E.toSubring hφ_mem
  have hψ_inj : Function.Injective ψ := fun p q h ↦ hφ_inj (congrArg Subtype.val h)
  let Q_E : E[X] := Q.map ψ
  have hQ_E_ne : Q_E ≠ 0 := by
    intro h0; apply hQ_ne; refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    have hn := congrArg (fun p : E[X] ↦ p.coeff n) h0
    dsimp only [Q_E] at hn
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
    exact hψ_inj (hn.trans (map_zero ψ).symm)
  have hQ_E_eval : Polynomial.aeval (Place.powerSeriesPiEmbedding P hπ f) Q_E = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap E P.Completion).comp ψ = φ := by
      ext p <;> rfl
    rw [hcomp]
    have hev : Polynomial.eval₂ φ (Place.powerSeriesPiEmbedding P hπ f) Q =
        Place.powerSeriesPiEmbedding P hπ (Polynomial.aeval f Q) := by
      rw [Polynomial.aeval_def]
      symm
      exact Polynomial.hom_eval₂ Q (algebraMap k[X] (PowerSeries k))
        (Place.powerSeriesPiEmbedding P hπ).toRingHom f
    rw [hev, hQ_eval, map_zero]
  have halg_E : IsAlgebraic E (Place.powerSeriesPiEmbedding P hπ f) := ⟨Q_E, hQ_E_ne, hQ_E_eval⟩
  have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hπ_isAlg.isIntegral
  let E' : IntermediateField E P.Completion :=
    IntermediateField.adjoin E ({Place.powerSeriesPiEmbedding P hπ f} : Set P.Completion)
  have : FiniteDimensional E E' := IntermediateField.adjoin.finiteDimensional halg_E.isIntegral
  let E'_F : IntermediateField F P.Completion := E'.restrictScalars F
  have : FiniteDimensional F E'_F := FiniteDimensional.trans F E E'
  have : Algebra.IsIntegral F E'_F := Algebra.IsIntegral.of_finite F E'_F
  have halg_F : IsAlgebraic F (Place.powerSeriesPiEmbedding P hπ f) :=
    isAlgebraic_iff_isIntegral.mpr
      ((Algebra.IsIntegral.isIntegral (R := F)
        (⟨Place.powerSeriesPiEmbedding P hπ f,
          IntermediateField.mem_adjoin_simple_self E _⟩ : E'_F)).map E'_F.val)
  exact (isAlgebraicOver_iff_isAlgebraic_completionEmbedding P _).mpr halg_F

/-- If `f : LaurentSeries k` is algebraic over `RatFunc k` and `π` is algebraic over `F`, then
`Place.laurentPiEmbedding P hπ f` is algebraic over `F`. -/
lemma isAlgebraicOver_laurentPiEmbedding_of_isAlgebraic {k F : Type*} [Field k] [Field F]
    [Algebra k F] (P : Place k F) {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    (hπ_alg : Place.IsAlgebraicOver P π) {f : LaurentSeries k} (hf : IsAlgebraic (RatFunc k) f) :
    Place.IsAlgebraicOver P (Place.laurentPiEmbedding P hπ f) := by
  have hf_ps : IsAlgebraic k[X] f.powerSeriesPart := by
    have hmul : (HahnSeries.single f.order (1 : k) : LaurentSeries k) *
        (f.powerSeriesPart : LaurentSeries k) = f :=
      LaurentSeries.single_order_mul_powerSeriesPart f
    have hsingle_rat : LaurentSeries.IsRational (HahnSeries.single f.order (1 : k)) :=
      LaurentSeries.isRational_single f.order 1
    obtain ⟨r, hr⟩ := Eq.mp (LaurentSeries.isRational_def _) hsingle_rat
    have hsingle_alg : IsAlgebraic (RatFunc k)
        (HahnSeries.single f.order (1 : k) : LaurentSeries k) := by
      rw [← hr]; exact isAlgebraic_algebraMap r
    have hunit : IsUnit (HahnSeries.single f.order (1 : k) : LaurentSeries k) :=
      Ne.isUnit (by simp)
    have hps_eq : (f.powerSeriesPart : LaurentSeries k) =
        (HahnSeries.single f.order (1 : k) : LaurentSeries k)⁻¹ * f := by
      calc (f.powerSeriesPart : LaurentSeries k) =
            ((HahnSeries.single f.order (1 : k) : LaurentSeries k)⁻¹ *
              (HahnSeries.single f.order (1 : k) : LaurentSeries k)) *
              (f.powerSeriesPart : LaurentSeries k) := by
            rw [inv_mul_cancel₀ hunit.ne_zero, one_mul]
        _ = (HahnSeries.single f.order (1 : k) : LaurentSeries k)⁻¹ * f := by
            rw [mul_assoc, hmul]
    have hps_alg : IsAlgebraic (RatFunc k) (f.powerSeriesPart : LaurentSeries k) := by
      rw [hps_eq]; exact hsingle_alg.inv.mul hf
    rw [LaurentSeries.isAlgebraic_ratFunc_iff_polynomial] at hps_alg
    obtain ⟨Q, hQ_ne, hQ_eval⟩ := hps_alg
    refine ⟨Q, hQ_ne, ?_⟩
    have hzero_ls :
        ((Polynomial.aeval f.powerSeriesPart Q : PowerSeries k) : LaurentSeries k) = 0 := by
      have hcomp_ls : (HahnSeries.ofPowerSeries ℤ k).comp (algebraMap k[X] (PowerSeries k)) =
          algebraMap k[X] (LaurentSeries k) := rfl
      have hev : ((Polynomial.aeval f.powerSeriesPart Q : PowerSeries k) : LaurentSeries k) =
          Polynomial.aeval (f.powerSeriesPart : LaurentSeries k) Q := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, ← hcomp_ls]
        exact Polynomial.hom_eval₂ Q (algebraMap k[X] (PowerSeries k))
          (HahnSeries.ofPowerSeries ℤ k) f.powerSeriesPart
      rw [hev, hQ_eval]
    ext n
    simpa using congrArg (fun s : LaurentSeries k ↦ s.coeff (n : ℤ)) hzero_ls
  have hmul_emb : Place.laurentPiEmbedding P hπ f =
      π ^ f.order * Place.powerSeriesPiEmbedding P hπ f.powerSeriesPart := by
    conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart f]
    rw [map_mul, Place.laurentPiEmbedding_single, Place.laurentPiEmbedding_coe_powerSeries,
      map_one, one_mul]
  rw [hmul_emb]
  exact (hπ_alg.zpow f.order).mul
    (isAlgebraicOver_powerSeriesPiEmbedding_of_isAlgebraic P hπ hπ_alg hf_ps)

end AlgebraicEmbeddings

end Papers.arxiv_2404_09175
