module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Omid Hasanzadeh, Arash
   Javan, Ahmad Moussavi, "Rings whose Non-Invertible Elements are Strongly Nil-Clean",
   arXiv:2404.10651, https://arxiv.org/abs/2404.10651. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Papers.arxiv_2404_10651.GsncStructure

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Quotient Polynomial Rings, Trivial Extensions, and Skew Upper Triangular Rings

This module formalizes Section 4 (Part 3D: Example 4.31 through Corollary 4.35, Lemma 4.41,
Proposition 4.42, and Corollaries 4.44–4.46, labeled `\label{exa3.30}`–`\label{cor3.34}` and
`\label{lem3.40}`–`\label{cor3.45}` in the TeX source) of Peter Danchev, Omid Hasanzadeh, Arash
Javan, and Ahmad Moussavi, *Rings whose Non-Invertible Elements are Strongly Nil-Clean*
(`arXiv:2404.10651v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_10651.isGSNC_powerSeries_quotient_pow_iff`,
  `Papers.arxiv_2404_10651.isGSNC_polynomial_quotient_pow_iff`: Theorem 4.34
  and Corollary 4.35 for $R[[x]]/\langle x^n \rangle$ and
  $R[x]/\langle x^n \rangle$ ($n \ge 1$).
- `Papers.arxiv_2404_10651.isNilpotent_trivSqZeroExt_iff`,
  `Papers.arxiv_2404_10651.isGSNC_trivSqZeroExt_iff`,
  `Papers.arxiv_2404_10651.tfae_trivSqZeroExt`: Lemma 4.41, Proposition 4.42, and
  Corollary 4.44 for trivial extensions $R \ltimes M$.
- `Papers.arxiv_2404_10651.DoubleTrivSqZeroExt`,
  `Papers.arxiv_2404_10651.tfae_doubleTrivSqZeroExt`: double trivial extensions
  $\mathrm{DT}(R, M)$ and Corollary 4.45.
- `Papers.arxiv_2404_10651.SkewUpperTriangularRing`,
  `Papers.arxiv_2404_10651.isGSNC_skewUpperTriangularRing_iff`: skew upper-triangular matrix
  rings $\mathrm{T}_n(R, \alpha)$ ($n \ge 1$) and Corollary 4.46.
- `Papers.arxiv_2404_10651.thm3_33_cor3_34_cor3_45_counterexample_zero`: $n = 0$ counterexample
  for Theorem 4.34, Corollary 4.35, and Corollary 4.46.
- `Papers.arxiv_2404_10651.isGSNC_upperTriangular_imp`,
  `Papers.arxiv_2404_10651.not_isGSNC_upperTriangular_zmod_three`: Example 4.31 on
  $\mathrm{T}_n(R)$ ($n \ge 1$) and $\mathrm{T}_2(\mathbb{Z}_3)$.
- `Papers.arxiv_2404_10651.IsGSNC.no_matrix_corner_of_gt_two`,
  `Papers.arxiv_2404_10651.IsGSNC.isDedekindFiniteMonoid`: Proposition 4.32
  and Proposition 4.33.

## Source correspondence

- Section 4, Example 4.31: `isGSNC_upperTriangular_imp`,
  `not_isGSNC_upperTriangular_zmod_three`.
- Section 4, Proposition 4.32: `IsGSNC.no_matrix_corner_of_gt_two`.
- Section 4, Proposition 4.33: `IsGSNC.isDedekindFiniteMonoid`.
- Section 4, Theorem 4.34: `isGSNC_powerSeries_quotient_pow_iff` ($n \ge 1$).
- Section 4, Corollary 4.35: `isGSNC_polynomial_quotient_pow_iff` ($n \ge 1$).
- Section 4, Lemma 4.41: `isNilpotent_trivSqZeroExt_iff`.
- Section 4, Proposition 4.42: `isGSNC_trivSqZeroExt_iff`.
- Section 4, Corollary 4.44: `tfae_trivSqZeroExt`.
- Section 4, Corollary 4.45: `DoubleTrivSqZeroExt`, `tfae_doubleTrivSqZeroExt`.
- Section 4, Corollary 4.46: `SkewUpperTriangularRing`,
  `isGSNC_skewUpperTriangularRing_iff` ($n \ge 1$).

## Formalization notes

- Under Lean's convention $0 \in \mathbb{N}$, Theorem 4.34, Corollary 4.35, and Corollary 4.46
  take `1 ≤ n`; for $n = 0$, $R[[x]]/\langle x^0\rangle$, $R[x]/\langle x^0\rangle$, and
  $\mathrm{T}_0(R, \alpha)$ are zero rings and hence trivially GSNC even when
  $R = \mathrm{M}_3(\mathbb{Z}_2)$ is not (`thm3_33_cor3_34_cor3_45_counterexample_zero`).
  See `Papers/arxiv_2404_10651/README.md`.
-/

public section

namespace Papers.arxiv_2404_10651

universe u v

section SharedHelpers

private theorem isGSNC_of_ringEquiv {R : Type u} {S : Type v} [Ring R] [Ring S] (e : R ≃+* S)
    (hR : IsGSNC R) : IsGSNC S := by
  intro y hy
  obtain ⟨idR, q, hid, ⟨k, hk⟩, hcomm, heq⟩ :=
    hR (e.symm y) fun hu ↦ hy (by simpa using hu.map e.toRingHom)
  exact ⟨e idR, e q, by rw [IsIdempotentElem, ← map_mul, hid.eq],
    ⟨k, by rw [← map_pow, hk, map_zero]⟩,
    by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hcomm.eq],
    by rw [← map_add, ← heq, e.apply_symm_apply]⟩

private theorem isGSNC_iff_of_surjective_nil_ker {R : Type u} {S : Type v} [Ring R] [Ring S]
    (f : R →+* S) (hsurj : Function.Surjective f) (hker : ∀ x : R, f x = 0 → IsNilpotent x) :
    IsGSNC R ↔ IsGSNC S := by
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {x | f x = 0} (map_zero f)
    (fun ha hb ↦ by change f (_ + _) = 0; rw [map_add, ha, hb, add_zero])
    (fun ha ↦ by change f (-_) = 0; rw [map_neg, ha, neg_zero])
    (fun ha ↦ by change f (_ * _) = 0; rw [map_mul, ha, mul_zero])
    (fun ha ↦ by change f (_ * _) = 0; rw [map_mul, ha, zero_mul])
  have hmem : ∀ x : R, x ∈ I ↔ f x = 0 := fun x ↦ by change x - 0 ∈ {x | f x = 0} ↔ _; simp
  let e : (R ⧸ I.asIdeal) ≃+* S := RingEquiv.ofBijective
    (Ideal.Quotient.lift I.asIdeal f fun x hx ↦ (hmem x).mp (TwoSidedIdeal.mem_asIdeal.mp hx))
    ⟨fun x y hxy ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mp
        ((hmem (a - b)).mpr (by rw [map_sub]; exact sub_eq_zero.mpr hxy)))),
    fun y ↦ by obtain ⟨a, rfl⟩ := hsurj y; exact ⟨Ideal.Quotient.mk I.asIdeal a, rfl⟩⟩
  exact (isGSNC_iff_quotient_nil_ideal I fun x hx ↦ hker x ((hmem x).mp hx)).trans
    ⟨isGSNC_of_ringEquiv e, isGSNC_of_ringEquiv e.symm⟩

end SharedHelpers

/-! ### Power series and polynomial quotients (`thm3.33`–`cor3.34`) -/

section PowerSeriesAndPolynomialQuotients

/-- **Theorem 4.34**: For any ring $R$ and $n \ge 1$, $R$ is GSNC if and
only if $R[[x]]/\langle x^n \rangle$ is GSNC. -/
theorem isGSNC_powerSeries_quotient_pow_iff (R : Type u) [Ring R] {n : ℕ} (hn : 1 ≤ n) :
    IsGSNC R ↔
      IsGSNC (PowerSeries R ⧸
        (TwoSidedIdeal.span {(PowerSeries.X : PowerSeries R) ^ n}).asIdeal) := by
  let I := TwoSidedIdeal.span {(PowerSeries.X : PowerSeries R) ^ n}
  let π : (PowerSeries R ⧸ I.asIdeal) →+* R :=
    Ideal.Quotient.lift I.asIdeal PowerSeries.constantCoeff fun f hf ↦ by
      rw [TwoSidedIdeal.mem_asIdeal] at hf
      induction hf using TwoSidedIdeal.span_induction with
      | mem _ hx =>
        rcases hx with rfl
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp [pow_succ]
      | zero => exact map_zero _
      | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
      | neg _ _ ih => rw [map_neg, ih, neg_zero]
      | left_absorb _ _ _ ih => rw [map_mul, ih, mul_zero]
      | right_absorb _ _ _ ih => rw [map_mul, ih, zero_mul]
  refine (isGSNC_iff_of_surjective_nil_ker π
    (fun r ↦ ⟨Ideal.Quotient.mk I.asIdeal (PowerSeries.C r), by simp [π]⟩)
    (fun z hz ↦ ⟨n, ?_⟩)).symm
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hfX : ∃ g : PowerSeries R, f = PowerSeries.X * g :=
    ⟨PowerSeries.mk fun d ↦ f.coeff (d + 1), PowerSeries.ext fun d ↦ by
      cases d with
      | zero => simpa [π] using hz
      | succ d => simp⟩
  obtain ⟨g, rfl⟩ := hfX
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  have hcomm : Commute (PowerSeries.X : PowerSeries R) g :=
    PowerSeries.ext fun d ↦ by cases d <;> simp
  rw [hcomm.mul_pow]
  exact TwoSidedIdeal.mul_mem_right I ((PowerSeries.X : PowerSeries R) ^ n) (g ^ n)
    (TwoSidedIdeal.subset_span (Set.mem_singleton _))

/-- **Corollary 4.35**: For any ring $R$ and $n \ge 1$, $R$ is GSNC if and only
if $R[x]/\langle x^n \rangle$ is GSNC. -/
theorem isGSNC_polynomial_quotient_pow_iff (R : Type u) [Ring R] {n : ℕ} (hn : 1 ≤ n) :
    IsGSNC R ↔
      IsGSNC (Polynomial R ⧸ (TwoSidedIdeal.span {(Polynomial.X : Polynomial R) ^ n}).asIdeal) := by
  let I := TwoSidedIdeal.span {(Polynomial.X : Polynomial R) ^ n}
  let π : (Polynomial R ⧸ I.asIdeal) →+* R :=
    Ideal.Quotient.lift I.asIdeal Polynomial.constantCoeff fun f hf ↦ by
      rw [TwoSidedIdeal.mem_asIdeal] at hf
      induction hf using TwoSidedIdeal.span_induction with
      | mem _ hx =>
        rcases hx with rfl
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp [pow_succ]
      | zero => exact map_zero _
      | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
      | neg _ _ ih => rw [map_neg, ih, neg_zero]
      | left_absorb _ _ _ ih => rw [map_mul, ih, mul_zero]
      | right_absorb _ _ _ ih => rw [map_mul, ih, zero_mul]
  refine (isGSNC_iff_of_surjective_nil_ker π
    (fun r ↦ ⟨Ideal.Quotient.mk I.asIdeal (Polynomial.C r), by simp [π]⟩)
    (fun z hz ↦ ⟨n, ?_⟩)).symm
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hfX : ∃ g : Polynomial R, f = Polynomial.X * g :=
    ⟨f.divX, by
      have h := Polynomial.X_mul_divX_add f
      rw [show f.coeff 0 = 0 from hz, map_zero, add_zero] at h
      exact h.symm⟩
  obtain ⟨g, rfl⟩ := hfX
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal,
    (Polynomial.commute_X g).mul_pow]
  exact TwoSidedIdeal.mul_mem_right I ((Polynomial.X : Polynomial R) ^ n) (g ^ n)
    (TwoSidedIdeal.subset_span (Set.mem_singleton _))

end PowerSeriesAndPolynomialQuotients

/-! ### Trivial extensions and skew upper triangular rings (`lem3.40`–`cor3.45`) -/

section TrivialExtensionsAndSkewUpper

/-- **Lemma 4.41**: An element $(r, m)$ of the trivial extension
$R \ltimes M$ is nilpotent if and only if $r \in R$ is nilpotent. -/
theorem isNilpotent_trivSqZeroExt_iff {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] (x : TrivSqZeroExt R M) :
    IsNilpotent x ↔ IsNilpotent x.fst := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hfst : ∀ m : ℕ, (x ^ m).fst = x.fst ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ x m, TrivSqZeroExt.fst_mul, ih, pow_succ]
    rw [← hfst k, hk, TrivSqZeroExt.fst_zero]
  · rintro ⟨k, hk⟩
    have hpow : ∀ m : ℕ, (x ^ (m + 1)).fst = x.fst ^ (m + 1) ∧
        (x ^ (m + 1)).snd = ∑ i ∈ Finset.range (m + 1),
          x.fst ^ i • (MulOpposite.op (x.fst ^ (m - i)) • x.snd) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨ih1, ih2⟩ := ih
        refine ⟨by rw [pow_succ x (m + 1), TrivSqZeroExt.fst_mul, ih1, ← pow_succ], ?_⟩
        rw [pow_succ x (m + 1), TrivSqZeroExt.snd_mul, ih1, ih2, Finset.smul_sum,
          Finset.sum_range_succ _ (m + 1), Nat.sub_self, pow_zero, MulOpposite.op_one, one_smul,
          add_comm]
        refine congrArg (· + x.fst ^ (m + 1) • x.snd) (Finset.sum_congr rfl fun i hi ↦ ?_)
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← smul_comm (x.fst ^ i) (MulOpposite.op x.fst), smul_smul, ← MulOpposite.op_mul,
          ← pow_succ, show m - i + 1 = m + 1 - i by omega]
    refine ⟨2 * k + 1, TrivSqZeroExt.ext ?_ ?_⟩
    · rw [(hpow (2 * k)).1, show 2 * k + 1 = k + (k + 1) by omega, pow_add, hk, zero_mul]
      rfl
    · rw [(hpow (2 * k)).2]; refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_le : i ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hik : k ≤ i
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
        rw [pow_add, hk, zero_mul, zero_smul]
      · have h2k : k ≤ 2 * k - i := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2k
        rw [hd, pow_add, hk, zero_mul, MulOpposite.op_zero, zero_smul, smul_zero]

/-- **Proposition 4.42**: For any ring $R$ and $(R, R)$-bimodule $M$,
$R \ltimes M$ is GSNC if and only if $R$ is GSNC. -/
theorem isGSNC_trivSqZeroExt_iff (R : Type u) (M : Type v) [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    IsGSNC (TrivSqZeroExt R M) ↔ IsGSNC R := by
  let fstRingHom : TrivSqZeroExt R M →+* R :=
    { toFun := TrivSqZeroExt.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact isGSNC_iff_of_surjective_nil_ker fstRingHom
    (fun r ↦ ⟨TrivSqZeroExt.inl r, rfl⟩)
    (fun x hx ↦ (isNilpotent_trivSqZeroExt_iff x).mpr (by
      have h0 : x.fst = 0 := hx
      rw [h0]; exact IsNilpotent.zero))

/-- **Corollary 4.44**: For any ring $R$ and $(R, R)$-bimodule $M$, the
conditions (1) $R$ is GSNC, (2) $R \ltimes M$ is GSNC, (3) $R \ltimes R$ is GSNC, and
(4) $R[x]/\langle x^2 \rangle$ is GSNC are equivalent. -/
theorem tfae_trivSqZeroExt (R : Type u) (M : Type v) [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    List.TFAE [IsGSNC R, IsGSNC (TrivSqZeroExt R M), IsGSNC (TrivSqZeroExt R R),
      IsGSNC (Polynomial R ⧸
        (TwoSidedIdeal.span {(Polynomial.X : Polynomial R) ^ 2}).asIdeal)] := by
  have h4 := isGSNC_polynomial_quotient_pow_iff R (n := 2) (by omega)
  tfae_have 1 ↔ 2 := (isGSNC_trivSqZeroExt_iff R M).symm
  tfae_have 1 ↔ 3 := (isGSNC_trivSqZeroExt_iff R R).symm
  tfae_have 1 ↔ 4 := by convert h4
  tfae_finish

/-- The double trivial extension $\mathrm{DT}(R, M) = (R \ltimes M) \ltimes (R \ltimes M)$
(`cor3.44`). -/
abbrev DoubleTrivSqZeroExt (R : Type u) (M : Type v) :=
  TrivSqZeroExt (TrivSqZeroExt R M) (TrivSqZeroExt R M)

/-- **Corollary 4.45**: For any ring $R$ and $(R, R)$-bimodule $M$, the
conditions (1) $R$ is GSNC, (2) $\mathrm{DT}(R, M)$ is GSNC, (3) $\mathrm{DT}(R, R)$ is GSNC, and
(4) $R[x, y]/\langle x^2, y^2 \rangle$ is GSNC are equivalent. -/
theorem tfae_doubleTrivSqZeroExt (R : Type u) (M : Type v) [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    List.TFAE [IsGSNC R, IsGSNC (DoubleTrivSqZeroExt R M), IsGSNC (DoubleTrivSqZeroExt R R),
      IsGSNC (Polynomial (Polynomial R) ⧸
        (TwoSidedIdeal.span
          {(Polynomial.C (Polynomial.X : Polynomial R)) ^ 2,
            (Polynomial.X : Polynomial (Polynomial R)) ^ 2}).asIdeal)] := by
  let X0 : Polynomial (Polynomial R) := Polynomial.C Polynomial.X
  let X1 : Polynomial (Polynomial R) := Polynomial.X
  let I := TwoSidedIdeal.span {X0 ^ 2, X1 ^ 2}
  let π : (Polynomial (Polynomial R) ⧸ I.asIdeal) →+* R :=
    Ideal.Quotient.lift I.asIdeal (Polynomial.constantCoeff.comp Polynomial.constantCoeff)
      fun p hp ↦ by
        rw [TwoSidedIdeal.mem_asIdeal] at hp
        induction hp using TwoSidedIdeal.span_induction with
        | mem _ hx =>
          rcases hx with rfl | rfl <;> simp [X0, X1, pow_two]
        | zero => exact map_zero _
        | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
        | neg _ _ ih => rw [map_neg, ih, neg_zero]
        | left_absorb _ _ _ ih => rw [map_mul, ih, mul_zero]
        | right_absorb _ _ _ ih => rw [map_mul, ih, zero_mul]
  have h14 : IsGSNC R ↔ IsGSNC (Polynomial (Polynomial R) ⧸ I.asIdeal) := by
    refine (isGSNC_iff_of_surjective_nil_ker π
      (fun r ↦ ⟨Ideal.Quotient.mk I.asIdeal (Polynomial.C (Polynomial.C r)), by simp [π]⟩)
      (fun z hz ↦ ⟨3, ?_⟩)).symm
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
    have hp0 : (p.coeff 0).coeff 0 = 0 := hz
    have hp_decomp : ∃ q r : Polynomial (Polynomial R), p = X0 * q + X1 * r := by
      refine ⟨Polynomial.C (p.coeff 0).divX, p.divX, ?_⟩
      have h1 := Polynomial.X_mul_divX_add p
      have h0 := Polynomial.X_mul_divX_add (p.coeff 0)
      simp only [hp0, map_zero, add_zero] at h0
      rw [← h0, map_mul] at h1
      rw [add_comm]; exact h1.symm
    obtain ⟨q, r, rfl⟩ := hp_decomp
    have hc_q : ∀ u : Polynomial (Polynomial R), Commute X0 u := fun u ↦ by
      ext d; simp [X0, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
        (Polynomial.commute_X (u.coeff d)).eq]
    have hc_r : ∀ u : Polynomial (Polynomial R), Commute X1 u := Polynomial.commute_X
    have h0 : (X0 * q) * (X0 * q) = X0 ^ 2 * q ^ 2 := by
      calc (X0 * q) * (X0 * q) = X0 * (q * X0) * q := by simp only [mul_assoc]
        _ = X0 * (X0 * q) * q := by rw [(hc_q q).eq]
        _ = X0 ^ 2 * q ^ 2 := by simp only [sq, mul_assoc]
    have h1 : (X1 * r) * (X1 * r) = X1 ^ 2 * r ^ 2 := by
      calc (X1 * r) * (X1 * r) = X1 * (r * X1) * r := by simp only [mul_assoc]
        _ = X1 * (X1 * r) * r := by rw [(hc_r r).eq]
        _ = X1 ^ 2 * r ^ 2 := by simp only [sq, mul_assoc]
    have haa : (X0 * q) * (X0 * q) ∈ I := by
      rw [h0]; exact TwoSidedIdeal.mul_mem_right I _ _ (TwoSidedIdeal.subset_span (by simp))
    have hbb : (X1 * r) * (X1 * r) ∈ I := by
      rw [h1]; exact TwoSidedIdeal.mul_mem_right I _ _ (TwoSidedIdeal.subset_span (by simp))
    have haba : (X0 * q) * (X1 * r) * (X0 * q) ∈ I := by
      have heq : (X0 * q) * (X1 * r) * (X0 * q) = X0 ^ 2 * (q * X1 * r * q) := by
        calc (X0 * q) * (X1 * r) * (X0 * q) = X0 * (q * X1 * r * X0) * q := by
              simp only [mul_assoc]
          _ = X0 * (X0 * (q * X1 * r)) * q := by rw [(hc_q (q * X1 * r)).eq]
          _ = X0 ^ 2 * (q * X1 * r * q) := by simp only [sq, mul_assoc]
      rw [heq]; exact TwoSidedIdeal.mul_mem_right I _ _ (TwoSidedIdeal.subset_span (by simp))
    have hbab : (X1 * r) * (X0 * q) * (X1 * r) ∈ I := by
      have heq : (X1 * r) * (X0 * q) * (X1 * r) = X1 ^ 2 * (r * X0 * q * r) := by
        calc (X1 * r) * (X0 * q) * (X1 * r) = X1 * (r * X0 * q * X1) * r := by
              simp only [mul_assoc]
          _ = X1 * (X1 * (r * X0 * q)) * r := by rw [(hc_r (r * X0 * q)).eq]
          _ = X1 ^ 2 * (r * X0 * q * r) := by simp only [sq, mul_assoc]
      rw [heq]; exact TwoSidedIdeal.mul_mem_right I _ _ (TwoSidedIdeal.subset_span (by simp))
    have hexp : (X0 * q + X1 * r) ^ 3 =
        ((X0 * q) * (X0 * q)) * (X0 * q) + ((X0 * q) * (X0 * q)) * (X1 * r) +
        (X0 * q) * (X1 * r) * (X0 * q) + (X0 * q) * ((X1 * r) * (X1 * r)) +
        (X1 * r) * ((X0 * q) * (X0 * q)) + (X1 * r) * (X0 * q) * (X1 * r) +
        ((X1 * r) * (X1 * r)) * (X0 * q) + ((X1 * r) * (X1 * r)) * (X1 * r) := by
      noncomm_ring
    rw [hexp]
    refine TwoSidedIdeal.add_mem I (TwoSidedIdeal.add_mem I (TwoSidedIdeal.add_mem I
      (TwoSidedIdeal.add_mem I (TwoSidedIdeal.add_mem I (TwoSidedIdeal.add_mem I
        (TwoSidedIdeal.add_mem I (I.mul_mem_right _ _ haa) (I.mul_mem_right _ _ haa))
        haba) (I.mul_mem_left _ _ hbb)) (I.mul_mem_left _ _ haa)) hbab)
      (I.mul_mem_right _ _ hbb)) (I.mul_mem_right _ _ hbb)
  tfae_have 1 ↔ 2 := ((isGSNC_trivSqZeroExt_iff _ _).trans (isGSNC_trivSqZeroExt_iff R M)).symm
  tfae_have 1 ↔ 3 := ((isGSNC_trivSqZeroExt_iff _ _).trans (isGSNC_trivSqZeroExt_iff R R)).symm
  tfae_have 1 ↔ 4 := h14
  tfae_finish

/-- The skew upper-triangular Toeplitz matrix ring $\mathrm{T}_n(R, \alpha)$ with entries
$(a_0, a_1, \dots, a_{n-1})$. -/
@[ext]
structure SkewUpperTriangularRing (R : Type u) [Ring R] (n : ℕ) (α : R →+* R) where
  /-- The sequence of superdiagonal entries $(a_0, a_1, \dots, a_{n-1})$. -/
  coeff : Fin n → R

instance {R : Type u} [Ring R] {n : ℕ} {α : R →+* R} : Zero (SkewUpperTriangularRing R n α) :=
  ⟨⟨fun _ ↦ 0⟩⟩

instance {R : Type u} [Ring R] {n : ℕ} {α : R →+* R} : One (SkewUpperTriangularRing R n α) :=
  ⟨⟨fun k ↦ if k.1 = 0 then 1 else 0⟩⟩

instance {R : Type u} [Ring R] {n : ℕ} {α : R →+* R} : Add (SkewUpperTriangularRing R n α) :=
  ⟨fun a b ↦ ⟨fun k ↦ a.coeff k + b.coeff k⟩⟩

instance {R : Type u} [Ring R] {n : ℕ} {α : R →+* R} : Neg (SkewUpperTriangularRing R n α) :=
  ⟨fun a ↦ ⟨fun k ↦ -a.coeff k⟩⟩

instance {R : Type u} [Ring R] {n : ℕ} {α : R →+* R} : Mul (SkewUpperTriangularRing R n α) :=
  ⟨fun a b ↦ ⟨fun k ↦ ∑ i : Fin n, if h : i.1 ≤ k.1 then
    a.coeff i * (α^[i.1]) (b.coeff ⟨k.1 - i.1, by omega⟩) else 0⟩⟩

instance {R : Type u} [Ring R] {n : ℕ} {α : R →+* R} : Ring (SkewUpperTriangularRing R n α) where
  add := (· + ·)
  add_assoc _ _ _ := by ext k; exact add_assoc _ _ _
  zero := 0
  zero_add _ := by ext k; exact zero_add _
  add_zero _ := by ext k; exact add_zero _
  nsmul m a := ⟨fun k ↦ m • a.coeff k⟩
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  neg := (- ·)
  zsmul z a := ⟨fun k ↦ z • a.coeff k⟩
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext k; exact neg_add_cancel _
  add_comm _ _ := by ext k; exact add_comm _ _
  one := 1
  mul := (· * ·)
  mul_assoc a b c := by
    ext k
    change (∑ i : Fin n, if h : i.1 ≤ k.1 then
      (∑ j : Fin n, if h' : j.1 ≤ i.1 then
        a.coeff j * (α^[j.1]) (b.coeff ⟨i.1 - j.1, by omega⟩) else 0) *
      (α^[i.1]) (c.coeff ⟨k.1 - i.1, by omega⟩) else 0) =
      ∑ j : Fin n, if h : j.1 ≤ k.1 then
        a.coeff j * (α^[j.1]) (∑ l : Fin n, if h' : l.1 ≤ k.1 - j.1 then
          b.coeff l * (α^[l.1]) (c.coeff ⟨k.1 - j.1 - l.1, by omega⟩) else 0) else 0
    have hterm : ∀ i : Fin n,
        (if h : i.1 ≤ k.1 then
          (∑ j : Fin n, if h' : j.1 ≤ i.1 then
            a.coeff j * (α^[j.1]) (b.coeff ⟨i.1 - j.1, by omega⟩) else 0) *
          (α^[i.1]) (c.coeff ⟨k.1 - i.1, by omega⟩) else 0) =
        ∑ j : Fin n, if h : i.1 ≤ k.1 then if h' : j.1 ≤ i.1 then
          a.coeff j * (α^[j.1]) (b.coeff ⟨i.1 - j.1, by omega⟩) *
            (α^[i.1]) (c.coeff ⟨k.1 - i.1, by omega⟩) else 0 else 0 := fun i ↦ by
      split_ifs <;> simp [Finset.sum_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i.1 ≤ k.1
    · simp only [hik, ↓reduceDIte]
      have hk_lt := k.isLt
      let ki : Fin n := ⟨k.1 - i.1, by omega⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.Icc i k))
        (fun x _ hx ↦ by
          simp only [Finset.mem_Icc, Fin.le_def, not_and_or, not_le] at hx
          split_ifs with hxk hix
          · rcases hx with h1 | h2 <;> omega
          · rfl
          · rfl),
        ← Finset.sum_subset (Finset.subset_univ (Finset.Iic ki))
        (fun l _ hl ↦ by
          simp only [Finset.mem_Iic] at hl
          split_ifs with hlk
          · exact absurd hlk hl
          · rfl)]
      have hiter_sum : ∀ (m : ℕ) (s : Finset (Fin n)) (f : Fin n → R),
          (α^[m]) (∑ x ∈ s, f x) = ∑ x ∈ s, (α^[m]) (f x) := by
        intro m s f
        induction m with
        | zero => rfl
        | succ m ih => simp [Function.iterate_succ_apply', ih, map_sum]
      have hiter_mul : ∀ (m : ℕ) (x y : R),
          (α^[m]) (x * y) = (α^[m]) x * (α^[m]) y := by
        intro m x y
        induction m with
        | zero => rfl
        | succ m ih => simp [Function.iterate_succ_apply', ih, map_mul]
      rw [hiter_sum, Finset.mul_sum]
      apply Finset.sum_nbij' (fun x : Fin n ↦ ⟨x.1 - i.1, by omega⟩)
        (fun l : Fin n ↦ ⟨min (i.1 + l.1) (n - 1), by omega⟩)
      · intro x hx
        simp only [Finset.mem_Icc, Finset.mem_Iic, Fin.le_def] at hx ⊢
        dsimp only [ki]; omega
      · intro l hl
        simp only [Finset.mem_Iic, Finset.mem_Icc, Fin.le_def] at hl ⊢
        dsimp only [ki] at hl; exact ⟨by omega, by omega⟩
      · intro x hx
        simp only [Finset.mem_Icc, Fin.le_def] at hx; ext; dsimp only; omega
      · intro l hl
        simp only [Finset.mem_Iic, Fin.le_def] at hl
        dsimp only [ki] at hl; ext; dsimp only; omega
      · intro x hx
        simp only [Finset.mem_Icc, Fin.le_def] at hx
        have hxl : (⟨x.1 - i.1, by omega⟩ : Fin n).1 ≤ k.1 - i.1 := by dsimp; omega
        simp only [hx.1, hx.2, hxl, ↓reduceDIte,
          show k.1 - i.1 - (x.1 - i.1) = k.1 - x.1 by omega,
          hiter_mul, ← Function.iterate_add_apply,
          show i.1 + (x.1 - i.1) = x.1 by omega, mul_assoc]
    · simp only [hik, ↓reduceDIte]
      refine Finset.sum_eq_zero fun l _ ↦ ?_; split_ifs <;> first | omega | rfl
  one_mul a := by
    ext k
    change (∑ i : Fin n, if h : i.1 ≤ k.1 then
      (if i.1 = 0 then (1 : R) else 0) * (α^[i.1]) (a.coeff ⟨k.1 - i.1, by omega⟩) else 0) = _
    rw [Finset.sum_eq_single ⟨0, k.pos⟩]
    · simp
    · intro i _ hi; have : i.1 ≠ 0 := Fin.val_ne_of_ne hi; simp [this]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  mul_one a := by
    ext k
    have hk_lt := k.isLt
    change (∑ i : Fin n, if h : i.1 ≤ k.1 then
      a.coeff i * (α^[i.1]) (if (⟨k.1 - i.1, by omega⟩ : Fin n).1 = 0 then (1 : R) else 0)
      else 0) = _
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      have hne : i.1 ≠ k.1 := Fin.val_ne_of_ne hi
      split_ifs with h1 h2
      · simp at h2; omega
      · simp
      · rfl
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  left_distrib a b c := by
    ext k
    change (∑ i : Fin n, if h : i.1 ≤ k.1 then
      a.coeff i * (α^[i.1]) (b.coeff ⟨k.1 - i.1, by omega⟩ + c.coeff ⟨k.1 - i.1, by omega⟩)
      else 0) =
      (∑ i : Fin n, if h : i.1 ≤ k.1 then
        a.coeff i * (α^[i.1]) (b.coeff ⟨k.1 - i.1, by omega⟩) else 0) +
      (∑ i : Fin n, if h : i.1 ≤ k.1 then
        a.coeff i * (α^[i.1]) (c.coeff ⟨k.1 - i.1, by omega⟩) else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp [mul_add]
  right_distrib a b c := by
    ext k
    change (∑ i : Fin n, if h : i.1 ≤ k.1 then
      (a.coeff i + b.coeff i) * (α^[i.1]) (c.coeff ⟨k.1 - i.1, by omega⟩) else 0) =
      (∑ i : Fin n, if h : i.1 ≤ k.1 then
        a.coeff i * (α^[i.1]) (c.coeff ⟨k.1 - i.1, by omega⟩) else 0) +
      (∑ i : Fin n, if h : i.1 ≤ k.1 then
        b.coeff i * (α^[i.1]) (c.coeff ⟨k.1 - i.1, by omega⟩) else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp [add_mul]
  zero_mul a := by
    ext k
    change (∑ i : Fin n, if h : i.1 ≤ k.1 then
      (0 : R) * (α^[i.1]) (a.coeff ⟨k.1 - i.1, by omega⟩) else 0) = 0
    simp
  mul_zero a := by
    ext k
    change (∑ i : Fin n, if h : i.1 ≤ k.1 then
      a.coeff i * (α^[i.1]) (0 : R) else 0) = 0
    refine Finset.sum_eq_zero fun i _ ↦ ?_; split_ifs <;> simp

/-- **Corollary 4.46**: For any ring $R$, $n \ge 1$, and ring endomorphism
$\alpha : R \to+* R$, $R$ is GSNC if and only if $\mathrm{T}_n(R, \alpha)$ is GSNC. -/
theorem isGSNC_skewUpperTriangularRing_iff (R : Type u) [Ring R] {n : ℕ} (hn : 1 ≤ n)
    (α : R →+* R) :
    IsGSNC R ↔ IsGSNC (SkewUpperTriangularRing R n α) := by
  let π : SkewUpperTriangularRing R n α →+* R :=
    { toFun := fun a ↦ a.coeff ⟨0, by omega⟩
      map_one' := rfl
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_mul' := fun a b ↦ by
        change (∑ i : Fin n, if h : i.1 ≤ 0 then
          a.coeff i * (α^[i.1]) (b.coeff ⟨0 - i.1, by omega⟩) else 0) = _
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro i _ hi; have : i.1 ≠ 0 := Fin.val_ne_of_ne hi; simp; omega
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _)) }
  have hiter0 : ∀ d : ℕ, (α^[d]) 0 = 0 := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih => simp [Function.iterate_succ_apply', ih]
  refine (isGSNC_iff_of_surjective_nil_ker π
    (fun r ↦ ⟨⟨fun k ↦ if k.1 = 0 then r else 0⟩, by
      change (if (0 : ℕ) = 0 then r else 0) = r; simp⟩)
    (fun a ha0 ↦ ⟨n, ?_⟩)).symm
  have hpow : ∀ m : ℕ, ∀ k : Fin n, k.1 < m → (a ^ m).coeff k = 0 := by
    intro m; induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk; rw [pow_succ]
      change (∑ i : Fin n, if h : i.1 ≤ k.1 then
        (a ^ m).coeff i * (α^[i.1]) (a.coeff ⟨k.1 - i.1, by omega⟩) else 0) = 0
      refine Finset.sum_eq_zero fun i _ ↦ ?_; split_ifs with hik
      · by_cases him : i.1 < m
        · rw [ih i him, zero_mul]
        · have h0 : (⟨k.1 - i.1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h0, show a.coeff ⟨0, by omega⟩ = 0 from ha0, hiter0, mul_zero]
      · rfl
  ext k; exact hpow n k k.isLt

/-- Counterexample showing Theorem 4.34, Corollary 4.35,
and Corollary 4.46 require $n \ge 1$: for $n = 0$,
$R[[x]]/\langle x^0\rangle$, $R[x]/\langle x^0\rangle$, and $\mathrm{T}_0(R, \alpha)$ are
zero rings and hence trivially GSNC even when $R = \mathrm{M}_3(\mathbb{Z}_2)$ is not. -/
theorem thm3_33_cor3_34_cor3_45_counterexample_zero :
    IsGSNC (PowerSeries (Matrix (Fin 3) (Fin 3) (ZMod 2)) ⧸
      (TwoSidedIdeal.span
        {(PowerSeries.X : PowerSeries (Matrix (Fin 3) (Fin 3) (ZMod 2))) ^ 0}).asIdeal) ∧
    IsGSNC (Polynomial (Matrix (Fin 3) (Fin 3) (ZMod 2)) ⧸
      (TwoSidedIdeal.span
        {(Polynomial.X : Polynomial (Matrix (Fin 3) (Fin 3) (ZMod 2))) ^ 0}).asIdeal) ∧
    IsGSNC (SkewUpperTriangularRing (Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 (RingHom.id _)) ∧
    ¬ IsGSNC (Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, not_isGSNC_matrix_three⟩
  · have h1 : (1 : PowerSeries (Matrix (Fin 3) (Fin 3) (ZMod 2)) ⧸
        (TwoSidedIdeal.span
          {(PowerSeries.X : PowerSeries (Matrix (Fin 3) (Fin 3) (ZMod 2))) ^ 0}).asIdeal) =
        0 := by
      change Ideal.Quotient.mk _ (1 : PowerSeries (Matrix (Fin 3) (Fin 3) (ZMod 2))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
      exact TwoSidedIdeal.subset_span (by rw [pow_zero]; exact Set.mem_singleton _)
    have hsub := subsingleton_of_zero_eq_one h1.symm
    exact (hy (@Subsingleton.elim _ hsub y 1 ▸ isUnit_one)).elim
  · have h1 : (1 : Polynomial (Matrix (Fin 3) (Fin 3) (ZMod 2)) ⧸
        (TwoSidedIdeal.span
          {(Polynomial.X : Polynomial (Matrix (Fin 3) (Fin 3) (ZMod 2))) ^ 0}).asIdeal) =
        0 := by
      change Ideal.Quotient.mk _ (1 : Polynomial (Matrix (Fin 3) (Fin 3) (ZMod 2))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
      exact TwoSidedIdeal.subset_span (by rw [pow_zero]; exact Set.mem_singleton _)
    have hsub := subsingleton_of_zero_eq_one h1.symm
    exact (hy (@Subsingleton.elim _ hsub y 1 ▸ isUnit_one)).elim
  · have hy1 : y = 1 := by ext k; exact Fin.elim0 k
    exact (hy (hy1 ▸ isUnit_one)).elim

end TrivialExtensionsAndSkewUpper

/-! ### Upper triangular counterexample, matrix corners, and Dedekind-finiteness
(`exa3.30`–`pro3.32`) -/

section UpperTriangularAndCorners

/-- **Example 4.31(i)**: For $n \ge 1$, if the upper triangular matrix ring
$\mathrm{T}_n(R)$ is GSNC, then $R$ is GSNC. -/
theorem isGSNC_upperTriangular_imp {R : Type u} [Ring R] {n : ℕ} (hn : 1 ≤ n)
    (hT : IsGSNC (Matrix.upperTriangularSubring (Fin n) R)) : IsGSNC R := by
  let i0 : Fin n := ⟨0, by omega⟩
  have hsingle_mul : ∀ r s : R,
      Matrix.single i0 i0 r * Matrix.single i0 i0 s = Matrix.single i0 i0 (r * s) :=
    fun r s ↦ Matrix.ext fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i0]
      · by_cases hi : i0 = i <;> by_cases hj : i0 = j <;> simp [hi, hj]
      · intro x _ hx; simp [Ne.symm hx]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i0))
  let e : Matrix.upperTriangularSubring (Fin n) R :=
    ⟨Matrix.single i0 i0 1, Matrix.single_mem_upperTriangularSubring (le_refl i0) 1⟩
  have he : IsIdempotentElem e :=
    Subtype.ext (by simp [e, hsingle_mul])
  let φ : R ≃+* he.Corner :=
    { toFun := fun r ↦ ⟨⟨Matrix.single i0 i0 r,
          Matrix.single_mem_upperTriangularSubring (le_refl i0) r⟩,
        ⟨⟨Matrix.single i0 i0 r, Matrix.single_mem_upperTriangularSubring (le_refl i0) r⟩,
          Subtype.ext (by
            change (Matrix.single i0 i0 1 * Matrix.single i0 i0 r) *
              Matrix.single i0 i0 1 = Matrix.single i0 i0 r
            rw [hsingle_mul, hsingle_mul, one_mul, mul_one])⟩⟩
      invFun := fun y ↦ y.1.1 i0 i0
      left_inv := fun r ↦ by change Matrix.single i0 i0 r i0 i0 = r; simp
      right_inv := fun y ↦ by
        obtain ⟨y_val, ⟨A, hA⟩⟩ := y
        apply Subtype.ext; apply Subtype.ext; ext i j
        change Matrix.single i0 i0 (y_val.1 i0 i0) i j = y_val.1 i j
        rw [← hA]
        by_cases h0 : i0 = i ∧ i0 = j
        · rcases h0 with ⟨rfl, rfl⟩; simp [e, Matrix.mul_apply, Matrix.single_apply]
        · have hzero : ((Matrix.single i0 i0 1 * A.1) * Matrix.single i0 i0 1 :
              Matrix (Fin n) (Fin n) R) i j = 0 := by
            rw [Matrix.mul_apply, Finset.sum_eq_zero]
            intro k _
            rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_eq_zero]
            intro l _
            simp only [Matrix.single_apply]
            split_ifs with h1 h2 <;> simp only [one_mul, mul_one, zero_mul, mul_zero]
            rcases h1 with ⟨rfl, rfl⟩
            rcases h2 with ⟨hki0, rfl⟩
            exact absurd ⟨rfl, rfl⟩ h0
          change Matrix.single i0 i0 (((Matrix.single i0 i0 1 * A.1) * Matrix.single i0 i0 1 :
              Matrix (Fin n) (Fin n) R) i0 i0) i j =
            ((Matrix.single i0 i0 1 * A.1) * Matrix.single i0 i0 1 :
              Matrix (Fin n) (Fin n) R) i j
          rw [hzero]
          simp [h0]
      map_mul' := fun a b ↦ Subtype.ext (Subtype.ext (hsingle_mul a b).symm)
      map_add' := fun a b ↦ Subtype.ext (Subtype.ext (by
        ext i j
        change Matrix.single i0 i0 (a + b) i j =
          Matrix.single i0 i0 a i j + Matrix.single i0 i0 b i j
        simp [Matrix.single_add])) }
  exact isGSNC_of_ringEquiv φ.symm (hT.isGSNC_corner he)

/-- **Example 4.31(ii)**: $\mathbb{Z}_3$ is GSNC, whereas
$\mathrm{T}_2(\mathbb{Z}_3)$ is not GSNC (witnessed by $\begin{pmatrix} 0 & 0 \\ 0 & 2
\end{pmatrix}$). -/
theorem not_isGSNC_upperTriangular_zmod_three :
    IsGSNC (ZMod 3) ∧ ¬ IsGSNC (Matrix.upperTriangularSubring (Fin 2) (ZMod 3)) := by
  refine ⟨not_isGSNC_prod_zmod_three.1, fun hT ↦ ?_⟩
  let A : Matrix.upperTriangularSubring (Fin 2) (ZMod 3) :=
    ⟨!![0, 0; 0, 2], Matrix.mem_upperTriangularSubring.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl⟩
  have hA_nu : ¬ IsUnit A := by
    rintro ⟨u, hu⟩
    have h00 := congrFun (congrFun (congrArg Subtype.val u.val_inv) 0) 0
    rw [hu] at h00
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h00
  obtain ⟨k, hk⟩ := isGSNC_iff_sub_sq_isNilpotent.mp hT A hA_nu
  have hB : A.1 - A.1 ^ 2 = !![0, 0; 0, 1] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hBk : ∀ m : ℕ, ((A.1 - A.1 ^ 2) ^ m) 1 1 = 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]
      have h01 : (A.1 - A.1 ^ 2) 0 1 = 0 := by rw [hB]; decide
      have h11 : (A.1 - A.1 ^ 2) 1 1 = 1 := by rw [hB]; decide
      rw [h01, h11, mul_zero, mul_one, zero_add]
  have h11 := congrFun (congrFun (congrArg Subtype.val hk) 1) 1
  change ((A.1 - A.1 ^ 2) ^ k) 1 1 = 0 at h11
  rw [hBk k] at h11
  revert h11; decide

/-- **Proposition 4.32**: If $R$ is GSNC and $n > 2$, there is no
idempotent $e \in R$ and nontrivial ring $S$ with $eRe \cong \mathrm{M}_n(S)$. -/
theorem IsGSNC.no_matrix_corner_of_gt_two {R : Type u} [Ring R] (hR : IsGSNC R) {n : ℕ}
    (hn : 2 < n) {e : R} (he : IsIdempotentElem e) {S : Type v} [Ring S] [Nontrivial S] :
    IsEmpty (he.Corner ≃+* Matrix (Fin n) (Fin n) S) :=
  ⟨fun φ ↦ not_isGSNC_matrix (S := S) (by omega)
    (isGSNC_of_ringEquiv φ (hR.isGSNC_corner he))⟩

private noncomputable def matrixUnitsCornerRingEquiv {R : Type u} [Ring R] {n : ℕ}
    (u : Fin n → Fin n → R)
    (hmul : ∀ i j s t, u i j * u s t = if j = s then u i t else 0) :
    Σ' (e : R) (he : IsIdempotentElem e) (S : Subring he.Corner),
      Nonempty (he.Corner ≃+* Matrix (Fin n) (Fin n) S) ∧
      ∀ i j, e * u i j * e = u i j := by
  let e : R := ∑ i : Fin n, u i i
  have hidem : IsIdempotentElem e := by
    rw [IsIdempotentElem]; simp only [e, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [hmul]
    · intro j _ hji; simp [hmul, hji]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have he_mul : ∀ i j : Fin n, e * u i j = u i j := fun i j ↦ by
    simp only [e, Finset.sum_mul]; rw [Finset.sum_eq_single i]
    · simp [hmul]
    · intro k _ hki; simp [hmul, hki]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have hmul_e : ∀ i j : Fin n, u i j * e = u i j := fun i j ↦ by
    simp only [e, Finset.mul_sum]; rw [Finset.sum_eq_single j]
    · simp [hmul]
    · intro k _ hkj; simp [hmul, hkj.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  let S : Subring hidem.Corner :=
    { carrier := {x : hidem.Corner | ∀ i j : Fin n, x.1 * u i j = u i j * x.1}
      mul_mem' := fun {a b} ha hb i j ↦ by
        change (a.1 * b.1) * u i j = u i j * (a.1 * b.1)
        rw [mul_assoc, hb i j, ← mul_assoc, ha i j, mul_assoc]
      one_mem' := fun i j ↦ by
        change e * u i j = u i j * e
        rw [he_mul, hmul_e]
      add_mem' := fun {a b} ha hb i j ↦ by
        change (a.1 + b.1) * u i j = u i j * (a.1 + b.1)
        rw [add_mul, mul_add, ha i j, hb i j]
      zero_mem' := fun i j ↦ by change (0 : R) * u i j = u i j * 0; simp
      neg_mem' := fun {a} ha i j ↦ by
        change (-a.1) * u i j = u i j * (-a.1)
        rw [neg_mul, mul_neg, ha i j] }
  have hu_mem : ∀ i j : Fin n, u i j ∈ Set.range (fun r : R ↦ e * r * e) :=
    fun i j ↦ ⟨u i j, by dsimp only; rw [he_mul, hmul_e]⟩
  let M : Matrix (Fin n) (Fin n) S → hidem.Corner := fun A ↦
    ⟨∑ i : Fin n, ∑ j : Fin n, (A i j).1.1 * u i j,
      ⟨∑ i : Fin n, ∑ j : Fin n, (A i j).1.1 * u i j, by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        obtain ⟨r, hr⟩ := (A i j).1.2; obtain ⟨s, hs⟩ := hu_mem i j
        rw [← hr, ← hs]
        calc e * (e * r * e * (e * s * e)) * e
            = ((e * e) * r * e * (e * s * e)) * e := by simp only [mul_assoc]
          _ = (e * r * e * (e * s * e)) * e := by rw [hidem.eq]
          _ = e * r * e * (e * s * (e * e)) := by simp only [mul_assoc]
          _ = e * r * e * (e * s * e) := by rw [hidem.eq]⟩⟩
  let inv : hidem.Corner → Matrix (Fin n) (Fin n) S := fun y i j ↦
    ⟨⟨∑ k : Fin n, u k i * y.1 * u j k,
      ⟨∑ k : Fin n, u k i * y.1 * u j k, by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        obtain ⟨s1, hs1⟩ := hu_mem k i; obtain ⟨s2, hs2⟩ := hu_mem j k
        rw [← hs1, ← hs2]
        calc e * (e * s1 * e * y.1 * (e * s2 * e)) * e
            = ((e * e) * s1 * e * y.1 * (e * s2 * e)) * e := by simp only [mul_assoc]
          _ = (e * s1 * e * y.1 * (e * s2 * e)) * e := by rw [hidem.eq]
          _ = e * s1 * e * y.1 * (e * s2 * (e * e)) := by simp only [mul_assoc]
          _ = e * s1 * e * y.1 * (e * s2 * e) := by rw [hidem.eq]⟩⟩,
      fun a b ↦ by
        change (∑ k : Fin n, u k i * y.1 * u j k) * u a b =
          u a b * (∑ k : Fin n, u k i * y.1 * u j k)
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_lhs =>
          rw [Finset.sum_eq_single a
            (fun k _ hka ↦ by simp only [mul_assoc, hmul, hka, ↓reduceIte, mul_zero])
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ a)))]
        conv_rhs =>
          rw [Finset.sum_eq_single b
            (fun k _ hkb ↦ by simp only [← mul_assoc, hmul, hkb.symm, ↓reduceIte, zero_mul])
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ b)))]
        simp only [mul_assoc, hmul, ↓reduceIte]
        have habi : u a i = u a b * u b i := by simp [hmul]
        rw [habi, mul_assoc]⟩
  have hleft : Function.LeftInverse inv M := fun A ↦ by
    ext i j
    apply Subtype.ext
    change ∑ k : Fin n, u k i * (∑ p : Fin n, ∑ q : Fin n, (A p q).1.1 * u p q) * u j k =
      (A i j).1.1
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    have hreidx_left :
        ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, u k i * ((A p q).1.1 * (u p q * u j k)) =
        ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, u k i * ((A p q).1.1 * (u p q * u j k)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hreidx_left]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · have hterm : ∀ k : Fin n,
            u k i * ((A i j).1.1 * (u i j * u j k)) = u k k * (A i j).1.1 := fun k ↦ by
          calc u k i * ((A i j).1.1 * (u i j * u j k))
              = u k i * ((A i j).1.1 * u i k) := by simp [hmul]
            _ = u k i * (u i k * (A i j).1.1) := by rw [(A i j).2 i k]
            _ = (u k i * u i k) * (A i j).1.1 := by simp only [mul_assoc]
            _ = u k k * (A i j).1.1 := by simp [hmul]
        simp_rw [hterm, ← Finset.sum_mul]
        obtain ⟨r, hr⟩ := (A i j).1.2
        rw [← hr]; calc e * (e * r * e) = (e * e) * r * e := by simp only [mul_assoc]
          _ = e * r * e := by rw [hidem.eq]
      · intro q _ hqj; refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [hmul, hqj]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
    · intro p _ hpi
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [← mul_assoc, hmul]
      split_ifs with hqj
      · rw [mul_assoc (u k i), (A p q).2 p k, ← mul_assoc, hmul,
          ite_eq_right_iff.mpr fun h ↦ absurd h hpi.symm, zero_mul]
      · simp
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have hright : Function.RightInverse inv M := fun y ↦ by
    rcases y with ⟨y_val, r, hr⟩
    apply Subtype.ext
    change ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, u k i * y_val * u j k) * u i j = y_val
    simp only [Finset.sum_mul]
    have hterm_right : ∀ i j k : Fin n,
        u k i * y_val * u j k * u i j = if k = i then u i i * y_val * u j j else 0 := fun i j k ↦ by
      calc u k i * y_val * u j k * u i j
          = u k i * y_val * (u j k * u i j) := by simp only [mul_assoc]
        _ = if k = i then u i i * y_val * u j j else 0 := by
              rw [hmul]; split_ifs with hki
              · subst hki; rfl
              · simp
    simp_rw [hterm_right, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum, ← Finset.sum_mul]
    change e * y_val * e = y_val
    rw [← hr]
    calc e * (e * r * e) * e = ((e * e) * r) * (e * e) := by simp only [mul_assoc]
      _ = e * r * e := by rw [hidem.eq]
  let φ : Matrix (Fin n) (Fin n) S →+* hidem.Corner :=
    { toFun := M
      map_one' := Subtype.ext (by
        change ∑ i : Fin n, ∑ j : Fin n,
          ((1 : Matrix (Fin n) (Fin n) S) i j).1.1 * u i j = e
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simpa using he_mul i i
        · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i)))
      map_mul' := fun A B ↦ Subtype.ext (by
        have hsum_val : ∀ (f : Fin n → S), (∑ k : Fin n, f k).1.1 = ∑ k : Fin n, (f k).1.1 := by
          intro f
          induction (Finset.univ : Finset (Fin n)) using Finset.induction with
          | empty => rfl
          | @insert x s hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx]
            exact congrArg ((f x).1.1 + ·) ih
        have hmul_entry : ∀ i k j : Fin n,
            ((A i k).1.1 * (B k j).1.1) * u i j =
            (A i k).1.1 * u i k * ((B k j).1.1 * u k j) := fun i k j ↦ by
          calc ((A i k).1.1 * (B k j).1.1) * u i j
              = (A i k).1.1 * ((B k j).1.1 * u i j) := by simp only [mul_assoc]
            _ = (A i k).1.1 * (u i j * (B k j).1.1) := by rw [(B k j).2 i j]
            _ = (A i k).1.1 * ((u i k * u k j) * (B k j).1.1) := by simp [hmul]
            _ = (A i k).1.1 * (u i k * (u k j * (B k j).1.1)) := by simp only [mul_assoc]
            _ = (A i k).1.1 * (u i k * ((B k j).1.1 * u k j)) := by rw [← (B k j).2 k j]
            _ = (A i k).1.1 * u i k * ((B k j).1.1 * u k j) := by simp only [mul_assoc]
        have hmul_zero : ∀ i k s j : Fin n, s ≠ k →
            (A i k).1.1 * u i k * ((B s j).1.1 * u s j) = 0 := fun i k s j hsk ↦ by
          calc (A i k).1.1 * u i k * ((B s j).1.1 * u s j)
              = (A i k).1.1 * (u i k * (B s j).1.1) * u s j := by simp only [mul_assoc]
            _ = (A i k).1.1 * ((B s j).1.1 * u i k) * u s j := by rw [← (B s j).2 i k]
            _ = (A i k).1.1 * (B s j).1.1 * (u i k * u s j) := by simp only [mul_assoc]
            _ = 0 := by simp [hmul, hsk.symm]
        change ∑ i : Fin n, ∑ j : Fin n, ((A * B) i j).1.1 * u i j =
          (∑ i : Fin n, ∑ k : Fin n, (A i k).1.1 * u i k) *
          (∑ s : Fin n, ∑ j : Fin n, (B s j).1.1 * u s j)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.mul_apply, hsum_val, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        have hrhs : (∑ s : Fin n, (A i k).1.1 * u i k * ∑ j : Fin n, (B s j).1.1 * u s j) =
            (A i k).1.1 * u i k * ∑ j : Fin n, (B k j).1.1 * u k j := by
          rw [Finset.sum_eq_single k]
          · intro s _ hsk; rw [Finset.mul_sum]
            exact Finset.sum_eq_zero fun j _ ↦ hmul_zero i k s j hsk
          · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
        rw [hrhs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hmul_entry i k j)
      map_zero' := Subtype.ext (by simp [M])
      map_add' := fun A B ↦ Subtype.ext (by
        change ∑ i : Fin n, ∑ j : Fin n, ((A i j).1.1 + (B i j).1.1) * u i j =
          (∑ i : Fin n, ∑ j : Fin n, (A i j).1.1 * u i j) +
          (∑ i : Fin n, ∑ j : Fin n, (B i j).1.1 * u i j)
        simp only [add_mul, Finset.sum_add_distrib]) }
  exact ⟨e, hidem, S, ⟨(RingEquiv.ofBijective φ
    ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩).symm⟩,
    fun i j ↦ by rw [he_mul, hmul_e]⟩

/-- **Proposition 4.33**: Every GSNC ring is directly finite. -/
theorem IsGSNC.isDedekindFiniteMonoid {R : Type u} [Ring R] (hR : IsGSNC R) :
    IsDedekindFiniteMonoid R := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  by_contra hba
  let u : Fin 3 → Fin 3 → R := fun i j ↦ b ^ i.1 * (1 - b * a) * a ^ j.1
  have hab_pow : ∀ k : ℕ, a ^ k * b ^ k = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ, ← mul_assoc (a * a ^ k),
        mul_assoc a (a ^ k) (b ^ k), ih, mul_one, hab]
  have h0 : (1 - b * a) * b = 0 := by
    calc (1 - b * a) * b = b - b * (a * b) := by noncomm_ring
      _ = 0 := by rw [hab]; noncomm_ring
  have h0' : a * (1 - b * a) = 0 := by
    calc a * (1 - b * a) = a - (a * b) * a := by noncomm_ring
      _ = 0 := by rw [hab]; noncomm_ring
  have hmul : ∀ i j s t : Fin 3, u i j * u s t = if j = s then u i t else 0 := fun i j s t ↦ by
    dsimp only [u]
    rcases lt_trichotomy j.1 s.1 with hlt | heq | hgt
    · have hne : j ≠ s := Fin.val_ne_iff.mp (ne_of_lt hlt)
      simp only [hne, ↓reduceIte]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
      cases d with
      | zero => omega
      | succ d' =>
        have hmid : a ^ j.1 * b ^ s.1 = b ^ (d' + 1) := by
          rw [hd, pow_add, ← mul_assoc (a ^ j.1), hab_pow, one_mul]
        calc b ^ i.1 * (1 - b * a) * a ^ j.1 * (b ^ s.1 * (1 - b * a) * a ^ t.1)
            = b ^ i.1 * ((1 - b * a) * (a ^ j.1 * b ^ s.1)) * (1 - b * a) * a ^ t.1 := by
                simp only [mul_assoc]
          _ = 0 := by
                rw [hmid, pow_succ', ← mul_assoc (1 - b * a) b, h0, zero_mul,
                  mul_zero, zero_mul, zero_mul]
    · have hjs : j = s := Fin.ext heq; subst hjs
      simp only [↓reduceIte]
      have hid : (1 - b * a) * (1 - b * a) = 1 - b * a := by
        have h1 : (1 - b * a) * (1 - b * a) - (1 - b * a) = b * (a * b - 1) * a := by
          noncomm_ring
        rw [hab, sub_self, mul_zero, zero_mul] at h1
        exact sub_eq_zero.mp h1
      calc b ^ i.1 * (1 - b * a) * a ^ j.1 * (b ^ j.1 * (1 - b * a) * a ^ t.1)
          = b ^ i.1 * ((1 - b * a) * (a ^ j.1 * b ^ j.1) * (1 - b * a)) * a ^ t.1 := by
              simp only [mul_assoc]
        _ = b ^ i.1 * (1 - b * a) * a ^ t.1 := by rw [hab_pow, mul_one, hid]
    · have hne : j ≠ s := Fin.val_ne_iff.mp (ne_of_gt hgt)
      simp only [hne, ↓reduceIte]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hgt)
      cases d with
      | zero => omega
      | succ d' =>
        have hd' : j.1 = (d' + 1) + s.1 := by omega
        have hmid : a ^ j.1 * b ^ s.1 = a ^ (d' + 1) := by
          rw [hd', pow_add, mul_assoc (a ^ (d' + 1)), hab_pow, mul_one]
        calc b ^ i.1 * (1 - b * a) * a ^ j.1 * (b ^ s.1 * (1 - b * a) * a ^ t.1)
            = b ^ i.1 * (1 - b * a) * ((a ^ j.1 * b ^ s.1) * (1 - b * a)) * a ^ t.1 := by
                simp only [mul_assoc]
          _ = 0 := by
                rw [hmid, pow_succ, mul_assoc _ a (1 - b * a), h0', mul_zero, mul_zero, zero_mul]
  obtain ⟨e, he, S, ⟨φ⟩, he_u⟩ := matrixUnitsCornerRingEquiv u hmul
  have hu00_ne : u 0 0 ≠ 0 := fun h00 ↦ hba (sub_eq_zero.mp (by
    change b ^ 0 * (1 - b * a) * a ^ 0 = 0 at h00
    simpa using h00)).symm
  have hntS : Nontrivial S := ⟨⟨0, 1, fun h01 ↦ hu00_ne (by
    have hval : (0 : R) = e := congrArg (fun x : S ↦ x.1.1) h01
    calc u 0 0 = e * u 0 0 * e := (he_u 0 0).symm
      _ = 0 * u 0 0 * 0 := by rw [← hval]
      _ = 0 := by simp)⟩⟩
  exact (hR.no_matrix_corner_of_gt_two (by omega : 2 < 3) he (S := S)).false φ

end UpperTriangularAndCorners

end Papers.arxiv_2404_10651
