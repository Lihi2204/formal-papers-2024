module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco-Javier Soto, Ana I. Gómez,
   Domingo Gómez-Pérez, "Generating gaussian pseudorandom noise with binary sequences",
   arXiv:2404.02251 (v1), https://arxiv.org/abs/2404.02251. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic
import PaperLib.NumberTheory.GaussSum.TraceExponentialSum

/-!
# Primitive Binary Polynomials and Binary $m$-Sequences

This module provides a self-contained formalization of primitive polynomials over $\mathbb{F}_2$
and binary maximum-length sequences ($m$-sequences) used in Section 3 (Definition 3) and the
degree-5 concrete Mersenne-prime witness for
Soto--Gómez--Gómez-Pérez, *Generating gaussian pseudorandom noise with binary sequences*
(`arXiv:2404.02251v1`):

- `IsPrimitiveBinaryPoly`: a polynomial $f \in \mathbb{F}_2[X]$ of degree $n \ge 1$ that is
  irreducible and whose adjoined root in $\mathbb{F}_2[X]/(f)$ is a primitive $(2^n - 1)$-th root
  of unity.
- `IsBinaryMSequence`: a nonzero binary sequence $u : \mathbb{N} \to \mathbb{F}_2$ solving a
  linear recurrence of order $n \ge 1$ whose characteristic polynomial is a primitive binary
  polynomial of degree $n$.
- Core structural properties proved via the finite-field trace representation
  $u(i) = \mathrm{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(c \alpha^i)$: periodicity $2^n - 1$
  (`IsBinaryMSequence.periodic`), minimal period $2^n - 1$ (`IsBinaryMSequence.minimalPeriod_eq`),
  the shift-and-add property (`IsBinaryMSequence.shift_and_add`), and Golomb balance
  (`IsBinaryMSequence.card_filter_eq_one`, `IsBinaryMSequence.card_filter_eq_zero`).

## Main declarations

- `Papers.arxiv_2404_02251.IsPrimitiveBinaryPoly`
- `Papers.arxiv_2404_02251.IsBinaryMSequence`
- `Papers.arxiv_2404_02251.IsBinaryMSequence.periodic`
- `Papers.arxiv_2404_02251.IsBinaryMSequence.minimalPeriod_eq`
- `Papers.arxiv_2404_02251.IsBinaryMSequence.shift_and_add`
- `Papers.arxiv_2404_02251.IsBinaryMSequence.card_filter_eq_one`
- `Papers.arxiv_2404_02251.IsBinaryMSequence.card_filter_eq_zero`
-/

public section

namespace Papers.arxiv_2404_02251

open Finset Polynomial

private lemma trace_zmod_two_surjective {F : Type*} [Field F] [Finite F]
    [instAlg : Algebra (ZMod 2) F] :
    Function.Surjective (Algebra.trace (ZMod 2) F) := by
  have _ : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have halg : instAlg = ZMod.algebra F 2 :=
    Algebra.algebra_ext _ _ fun c ↦
      congrFun (congrArg DFunLike.coe (RingHom.ext_zmod _ _)) c
  subst halg
  exact FiniteField.trace_zmod_surjective 2 F

/-! ### 1. Primitive Binary Polynomials -/

/-- A polynomial `f : (ZMod 2)[X]` is a **primitive binary polynomial** of degree `n` if `1 ≤ n`,
`f` is irreducible of degree `n`, and the adjoined root `AdjoinRoot.root f` in `AdjoinRoot f`
is a primitive `(2 ^ n - 1)`-th root of unity. -/
structure IsPrimitiveBinaryPoly (f : (ZMod 2)[X]) (n : ℕ) : Prop where
  /-- The degree is at least `1`. -/
  one_le : 1 ≤ n
  /-- The natural degree of `f` equals `n`. -/
  natDegree_eq : f.natDegree = n
  /-- The polynomial `f` is irreducible over `ZMod 2`. -/
  irreducible : Irreducible f
  /-- The adjoined root is a primitive `(2 ^ n - 1)`-th root of unity. -/
  isPrimitiveRoot_root : IsPrimitiveRoot (AdjoinRoot.root f) (2 ^ n - 1)

namespace IsPrimitiveBinaryPoly

theorem pos_deg {f : (ZMod 2)[X]} {n : ℕ} (hf : IsPrimitiveBinaryPoly f n) : 0 < n :=
  hf.one_le

theorem monic {f : (ZMod 2)[X]} {n : ℕ} (hf : IsPrimitiveBinaryPoly f n) : f.Monic := by
  have hne : f ≠ 0 := hf.irreducible.ne_zero
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hz2 f.leadingCoeff with h0 | h1
  · exact absurd h0 hlc
  · exact h1

theorem eval_zero_ne_zero {f : (ZMod 2)[X]} {n : ℕ} (hf : IsPrimitiveBinaryPoly f n) :
    f.eval 0 ≠ 0 := by
  intro h0
  have hdvd : X ∣ f := by
    rw [show (X : (ZMod 2)[X]) = X - C 0 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    exact h0
  rcases hdvd with ⟨q, hq⟩
  have hnuX : ¬ IsUnit (X : (ZMod 2)[X]) := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp at hdeg
  rcases hf.irreducible.isUnit_or_isUnit hq with huX | huq
  · exact hnuX huX
  · have hq0 : q ≠ 0 := huq.ne_zero
    have hdegq : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huq
    have hqC := Polynomial.eq_C_of_natDegree_eq_zero hdegq
    have hqc : q.coeff 0 = 1 := by
      have hne : q.coeff 0 ≠ 0 := fun hc0 ↦ hq0 (by rw [hqC, hc0, map_zero])
      have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      rcases hz2 (q.coeff 0) with h | h
      · exact absurd h hne
      · exact h
    have hq1 : q = 1 := by rw [hqC, hqc, map_one]
    have hfX : f = X := by rw [hq, hq1, mul_one]
    subst hfX
    have _ : Fact (Irreducible (X : (ZMod 2)[X])) := ⟨hf.irreducible⟩
    have hroot0 : AdjoinRoot.root (X : (ZMod 2)[X]) = 0 := by
      have h := AdjoinRoot.eval₂_root (X : (ZMod 2)[X])
      rwa [eval₂_X] at h
    have hpow := hf.isPrimitiveRoot_root.pow_eq_one
    have hpos : 0 < 2 ^ n - 1 := by
      have h2 : 2 ≤ 2 ^ n :=
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hf.one_le)
      omega
    rw [hroot0, zero_pow hpos.ne'] at hpow
    exact zero_ne_one hpow

end IsPrimitiveBinaryPoly

/-! ### 2. Binary $m$-Sequences and Trace Representation -/

/-- A binary sequence `u : ℕ → ZMod 2` is a **binary $m$-sequence** of order `n` if `1 ≤ n`
and `u` is a nonzero solution to a linear recurrence of order `n` whose characteristic
polynomial is a primitive binary polynomial of degree `n`. -/
@[expose] def IsBinaryMSequence (n : ℕ) (u : ℕ → ZMod 2) : Prop :=
  1 ≤ n ∧ ∃ R : LinearRecurrence (ZMod 2),
    R.order = n ∧ IsPrimitiveBinaryPoly R.charPoly n ∧ R.IsSolution u ∧ u ≠ 0

theorem isBinaryMSequence_iff {n : ℕ} {u : ℕ → ZMod 2} :
    IsBinaryMSequence n u ↔
      1 ≤ n ∧ ∃ R : LinearRecurrence (ZMod 2),
        R.order = n ∧ IsPrimitiveBinaryPoly R.charPoly n ∧ R.IsSolution u ∧ u ≠ 0 :=
  Iff.rfl

private lemma trace_seq_isSolution {R : LinearRecurrence (ZMod 2)}
    [Fact (Irreducible R.charPoly)] (c : AdjoinRoot R.charPoly) :
    R.IsSolution (fun i ↦ Algebra.trace (ZMod 2) (AdjoinRoot R.charPoly)
      (c * AdjoinRoot.root R.charPoly ^ i)) := by
  let F := AdjoinRoot R.charPoly
  let α : F := AdjoinRoot.root R.charPoly
  have hroot : Polynomial.aeval α
      (Polynomial.monomial R.order (1 : ZMod 2) -
        ∑ j : Fin R.order, Polynomial.monomial j.1 (R.coeffs j)) = 0 :=
    (AdjoinRoot.aeval_eq R.charPoly).trans (AdjoinRoot.mk_self)
  have hpow_eq : α ^ R.order = ∑ j : Fin R.order, (R.coeffs j) • α ^ j.1 := by
    rw [map_sub, map_sum] at hroot
    have h1 : Polynomial.aeval α (Polynomial.monomial R.order (1 : ZMod 2)) = α ^ R.order := by
      simp [Polynomial.aeval_monomial]
    have h2 : ∀ j : Fin R.order,
        Polynomial.aeval α (Polynomial.monomial j.1 (R.coeffs j)) = (R.coeffs j) • α ^ j.1 :=
      fun j ↦ by simp [Polynomial.aeval_monomial, Algebra.smul_def]
    rw [h1] at hroot
    simp_rw [h2] at hroot
    exact sub_eq_zero.mp hroot
  intro m
  have hmul : c * α ^ (m + R.order) = ∑ j : Fin R.order, (R.coeffs j) • (c * α ^ (m + j.1)) := by
    rw [pow_add, hpow_eq, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, mul_smul_comm, pow_add]
  have htr := congrArg (Algebra.trace (ZMod 2) F) hmul
  rw [map_sum] at htr
  simpa [LinearMap.map_smul, smul_eq_mul] using htr

private lemma trace_repr_of_isBinaryMSequence {n : ℕ} {u : ℕ → ZMod 2}
    (hu : IsBinaryMSequence n u) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : Algebra (ZMod 2) F),
      Module.finrank (ZMod 2) F = n ∧
      ∃ (α c : F), IsPrimitiveRoot α (2 ^ n - 1) ∧ c ≠ 0 ∧
        ∀ i : ℕ, u i = Algebra.trace (ZMod 2) F (c * α ^ i) := by
  classical
  rcases hu with ⟨hn, R, hord, hprim, hsol, hu0⟩
  have _ : Fact (Irreducible R.charPoly) := ⟨hprim.irreducible⟩
  let F := AdjoinRoot R.charPoly
  let α : F := AdjoinRoot.root R.charPoly
  let pb : PowerBasis (ZMod 2) F := AdjoinRoot.powerBasis' hprim.monic
  have _ : Module.Finite (ZMod 2) F := pb.finite
  have _ : Finite F := Module.finite_of_finite (ZMod 2)
  let _ : Fintype F := Fintype.ofFinite F
  have hfin : Module.finrank (ZMod 2) F = n := by
    rw [pb.finrank, AdjoinRoot.powerBasis'_dim, hprim.natDegree_eq]
  have hcardF : Fintype.card F = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod, hfin]
  have htr_surj : Function.Surjective (Algebra.trace (ZMod 2) F) := trace_zmod_two_surjective
  let φ : F → R.solSpace := fun c ↦
    ⟨fun i ↦ Algebra.trace (ZMod 2) F (c * α ^ i), trace_seq_isSolution c⟩
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ hEq
    have hval : ∀ i : ℕ, Algebra.trace (ZMod 2) F ((c₁ - c₂) * α ^ i) = 0 := fun i ↦ by
      have hi := congrFun (congrArg Subtype.val hEq) i
      dsimp [φ] at hi
      rw [sub_mul, map_sub, hi, sub_self]
    by_contra hne
    have hd : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
    have hall : ∀ x : F, Algebra.trace (ZMod 2) F ((c₁ - c₂) * x) = 0 := fun x ↦ by
      rw [← pb.basis.sum_repr x, mul_sum, map_sum]
      refine sum_eq_zero fun j _ ↦ ?_
      rw [mul_smul_comm, map_smul, pb.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
      change (pb.basis.repr x j) • Algebra.trace (ZMod 2) F ((c₁ - c₂) * α ^ j.1) = 0
      rw [hval j.1, smul_zero]
    obtain ⟨y, hy⟩ := htr_surj 1
    have hy0 := hall ((c₁ - c₂)⁻¹ * y)
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, hy] at hy0
    exact one_ne_zero hy0
  let _ : Fintype R.solSpace := Fintype.ofEquiv (Fin R.order → ZMod 2) R.toInit.toEquiv.symm
  have hcardS : Fintype.card R.solSpace = 2 ^ n := by
    rw [Fintype.card_congr R.toInit.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin, hord]
  have hφ_surj : Function.Surjective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [hcardF, hcardS]⟩ |>.2
  obtain ⟨c, hc⟩ := hφ_surj ⟨u, hsol⟩
  have hcu : ∀ i : ℕ, u i = Algebra.trace (ZMod 2) F (c * α ^ i) := fun i ↦
    (congrFun (congrArg Subtype.val hc) i).symm
  have hc0 : c ≠ 0 := by
    intro h0
    apply hu0
    funext i
    rw [hcu i, h0, zero_mul, map_zero]
    rfl
  exact ⟨F, inferInstance, inferInstance, inferInstance, hfin, α, c,
    hprim.isPrimitiveRoot_root, hc0, hcu⟩

private lemma trace_eq_zero_all_pow_imp_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {n : ℕ} (hfin : Module.finrank (ZMod 2) F = n)
    {α : F} (hα : IsPrimitiveRoot α (2 ^ n - 1)) {d : F}
    (h0 : ∀ i : ℕ, Algebra.trace (ZMod 2) F (d * α ^ i) = 0) : d = 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod, hfin]
  have htr_surj : Function.Surjective (Algebra.trace (ZMod 2) F) := trace_zmod_two_surjective
  have hα0 : α ≠ 0 := by
    intro h
    have hpos : 0 < 2 ^ n - 1 := by
      have h1 : 1 < Fintype.card F := Fintype.one_lt_card
      omega
    have h1 := hα.pow_eq_one
    rw [h, zero_pow hpos.ne'] at h1
    exact zero_ne_one h1
  have hinj : Set.InjOn (fun i : ℕ ↦ α ^ i) (Finset.range (2 ^ n - 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    dsimp only at hij
    rcases le_total i j with hle | hle
    · have hpow : α ^ (j - i) = 1 := by
        have hmul : α ^ i * α ^ (j - i) = α ^ i * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hij]
        exact mul_left_cancel₀ (pow_ne_zero i hα0) hmul
      have hdvd : (2 ^ n - 1) ∣ (j - i) := hα.dvd_of_pow_eq_one (j - i) hpow
      have hlt : j - i < 2 ^ n - 1 := by omega
      have hsub0 : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    · have hpow : α ^ (i - j) = 1 := by
        have hmul : α ^ j * α ^ (i - j) = α ^ j * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hij.symm]
        exact mul_left_cancel₀ (pow_ne_zero j hα0) hmul
      have hdvd : (2 ^ n - 1) ∣ (i - j) := hα.dvd_of_pow_eq_one (i - j) hpow
      have hlt : i - j < 2 ^ n - 1 := by omega
      have hsub0 : i - j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
  have himg : (Finset.range (2 ^ n - 1)).image (fun i ↦ α ^ i) = Finset.univ.erase (0 : F) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨pow_ne_zero i hα0, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have hall : ∀ x : F, Algebra.trace (ZMod 2) F (d * x) = 0 := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · have hmem : x ∈ (Finset.range (2 ^ n - 1)).image (fun i ↦ α ^ i) := by
        rw [himg]
        exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      exact h0 i
  by_contra hd0
  obtain ⟨y, hy⟩ := htr_surj 1
  have hy0 := hall (d⁻¹ * y)
  rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul, hy] at hy0
  exact one_ne_zero hy0

namespace IsBinaryMSequence

/-- Periodicity `2 ^ n - 1` of a binary $m$-sequence of order `n`. -/
theorem periodic {n : ℕ} {u : ℕ → ZMod 2} (hu : IsBinaryMSequence n u) (i : ℕ) :
    u (i + (2 ^ n - 1)) = u i := by
  obtain ⟨F, _, _, _, _, α, c, hα, _, hcu⟩ := trace_repr_of_isBinaryMSequence hu
  rw [hcu (i + (2 ^ n - 1)), hcu i, pow_add, hα.pow_eq_one, mul_one]

/-- Minimal period `2 ^ n - 1` of a binary $m$-sequence of order `n`. -/
theorem minimalPeriod_eq {n : ℕ} {u : ℕ → ZMod 2} (hu : IsBinaryMSequence n u) :
    Function.minimalPeriod (fun (v : ℕ → ZMod 2) i ↦ v (i + 1)) u = 2 ^ n - 1 := by
  let shift : (ℕ → ZMod 2) → (ℕ → ZMod 2) := fun v i ↦ v (i + 1)
  have hshift_iter : ∀ (k : ℕ) (v : ℕ → ZMod 2) (i : ℕ), (shift^[k] v) i = v (i + k) := by
    intro k
    induction k with
    | zero => intro v i; simp
    | succ k ih =>
      intro v i
      rw [Function.iterate_succ_apply']
      change (shift^[k] v) (i + 1) = v (i + (k + 1))
      rw [ih v (i + 1)]
      congr 1
      omega
  obtain ⟨F, _, _, _, hfin, α, c, hα, hc0, hcu⟩ := trace_repr_of_isBinaryMSequence hu
  have hn1 : 1 ≤ n := hu.1
  have hpos : 0 < 2 ^ n - 1 := by
    have h2 : 2 ≤ 2 ^ n :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn1)
    omega
  have hper : Function.IsPeriodicPt shift (2 ^ n - 1) u := by
    change shift^[2 ^ n - 1] u = u
    funext i
    rw [hshift_iter, hu.periodic]
  have hmp_pos : 0 < Function.minimalPeriod shift u :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨2 ^ n - 1, hpos, hper⟩
  have hmp_le : Function.minimalPeriod shift u ≤ 2 ^ n - 1 :=
    hper.minimalPeriod_le hpos
  by_contra hne
  have hmp_lt : Function.minimalPeriod shift u < 2 ^ n - 1 := lt_of_le_of_ne hmp_le hne
  have hmp_per : Function.IsPeriodicPt shift (Function.minimalPeriod shift u) u :=
    Function.isPeriodicPt_minimalPeriod shift u
  have htr0 : ∀ i : ℕ,
      Algebra.trace (ZMod 2) F ((c * (α ^ Function.minimalPeriod shift u - 1)) * α ^ i) = 0 := by
    intro i
    have hi : u (i + Function.minimalPeriod shift u) = u i := by
      have h1 := congrFun hmp_per i
      rwa [hshift_iter] at h1
    rw [hcu (i + Function.minimalPeriod shift u), hcu i] at hi
    have heq : (c * (α ^ Function.minimalPeriod shift u - 1)) * α ^ i =
        c * α ^ (i + Function.minimalPeriod shift u) - c * α ^ i := by
      rw [pow_add]
      ring
    rw [heq, map_sub, hi, sub_self]
  have hd0 : c * (α ^ Function.minimalPeriod shift u - 1) = 0 :=
    trace_eq_zero_all_pow_imp_zero hfin hα htr0
  have hpow1 : α ^ Function.minimalPeriod shift u = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left hc0)
  have hdvd : (2 ^ n - 1) ∣ Function.minimalPeriod shift u :=
    hα.dvd_of_pow_eq_one _ hpow1
  exact hmp_pos.ne' (Nat.eq_zero_of_dvd_of_lt hdvd hmp_lt)

/-- Shift-and-add property of a binary $m$-sequence of order `n`. -/
theorem shift_and_add {n : ℕ} {u : ℕ → ZMod 2} (hu : IsBinaryMSequence n u)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ n - 1) :
    ∃ τ', 1 ≤ τ' ∧ τ' < 2 ^ n - 1 ∧ ∀ i, u i + u (i + τ) = u (i + τ') := by
  classical
  obtain ⟨F, _, _, _, hfin, α, c, hα, _, hcu⟩ := trace_repr_of_isBinaryMSequence hu
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod, hfin]
  have _ : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hα0 : α ≠ 0 := by
    intro h
    have hpos : 0 < 2 ^ n - 1 := by omega
    have h1 := hα.pow_eq_one
    rw [h, zero_pow hpos.ne'] at h1
    exact zero_ne_one h1
  have hατ_ne1 : α ^ τ ≠ 1 := by
    intro h1
    have hdvd : (2 ^ n - 1) ∣ τ := hα.dvd_of_pow_eq_one τ h1
    have h0 : τ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hτ2
    omega
  have hsum_ne0 : 1 + α ^ τ ≠ 0 := by
    intro h0
    apply hατ_ne1
    calc α ^ τ = (1 + α ^ τ) + 1 - 2 * 1 := by ring
      _ = 0 + 1 - 0 * 1 := by rw [h0, h2]
      _ = 1 := by ring
  have hinj : Set.InjOn (fun i : ℕ ↦ α ^ i) (Finset.range (2 ^ n - 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    dsimp only at hij
    rcases le_total i j with hle | hle
    · have hpow : α ^ (j - i) = 1 := by
        have hmul : α ^ i * α ^ (j - i) = α ^ i * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hij]
        exact mul_left_cancel₀ (pow_ne_zero i hα0) hmul
      have hsub0 := Nat.eq_zero_of_dvd_of_lt (hα.dvd_of_pow_eq_one _ hpow) (by omega)
      omega
    · have hpow : α ^ (i - j) = 1 := by
        have hmul : α ^ j * α ^ (i - j) = α ^ j * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hij.symm]
        exact mul_left_cancel₀ (pow_ne_zero j hα0) hmul
      have hsub0 := Nat.eq_zero_of_dvd_of_lt (hα.dvd_of_pow_eq_one _ hpow) (by omega)
      omega
  have himg : (Finset.range (2 ^ n - 1)).image (fun i ↦ α ^ i) = Finset.univ.erase (0 : F) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨pow_ne_zero i hα0, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have hmem : 1 + α ^ τ ∈ (Finset.range (2 ^ n - 1)).image (fun i ↦ α ^ i) := by
    rw [himg]
    exact Finset.mem_erase.mpr ⟨hsum_ne0, Finset.mem_univ _⟩
  obtain ⟨τ', hτ'_mem, hτ'_eq⟩ := Finset.mem_image.mp hmem
  have hτ'_lt : τ' < 2 ^ n - 1 := Finset.mem_range.mp hτ'_mem
  have hτ'_pos : 1 ≤ τ' := by
    by_contra h0
    have hτ'0 : τ' = 0 := by omega
    rw [hτ'0, pow_zero] at hτ'_eq
    have hατ0 : α ^ τ = 0 := by
      calc α ^ τ = (1 + α ^ τ) - 1 := by ring
        _ = 1 - 1 := by rw [← hτ'_eq]
        _ = 0 := sub_self 1
    exact pow_ne_zero τ hα0 hατ0
  refine ⟨τ', hτ'_pos, hτ'_lt, fun i ↦ ?_⟩
  rw [hcu i, hcu (i + τ), hcu (i + τ'), ← map_add]
  congr 1
  rw [pow_add, pow_add, hτ'_eq]
  ring

/-- Golomb balance (count of `1`s) over one period `2 ^ n - 1`. -/
theorem card_filter_eq_one {n : ℕ} {u : ℕ → ZMod 2} (hu : IsBinaryMSequence n u) :
    ((Finset.range (2 ^ n - 1)).filter (fun i ↦ u i = 1)).card = 2 ^ (n - 1) := by
  classical
  obtain ⟨F, _, _, _, hfin, α, c, hα, hc0, hcu⟩ := trace_repr_of_isBinaryMSequence hu
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod, hfin]
  have htr_surj : Function.Surjective (Algebra.trace (ZMod 2) F) := trace_zmod_two_surjective
  have hn1 : 1 ≤ n := hu.1
  have hα0 : α ≠ 0 := by
    intro h
    have hpos : 0 < 2 ^ n - 1 := by
      have h2 : 2 ≤ 2 ^ n :=
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn1)
      omega
    have h1 := hα.pow_eq_one
    rw [h, zero_pow hpos.ne'] at h1
    exact zero_ne_one h1
  let g : ℕ → F := fun i ↦ c * α ^ i
  have hginj : Set.InjOn g (Finset.range (2 ^ n - 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have hαeq : α ^ i = α ^ j := mul_left_cancel₀ hc0 hij
    rcases le_total i j with hle | hle
    · have hpow : α ^ (j - i) = 1 := by
        have hmul : α ^ i * α ^ (j - i) = α ^ i * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hαeq]
        exact mul_left_cancel₀ (pow_ne_zero i hα0) hmul
      have hsub0 := Nat.eq_zero_of_dvd_of_lt (hα.dvd_of_pow_eq_one _ hpow) (by omega)
      omega
    · have hpow : α ^ (i - j) = 1 := by
        have hmul : α ^ j * α ^ (i - j) = α ^ j * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hαeq.symm]
        exact mul_left_cancel₀ (pow_ne_zero j hα0) hmul
      have hsub0 := Nat.eq_zero_of_dvd_of_lt (hα.dvd_of_pow_eq_one _ hpow) (by omega)
      omega
  have hgimg : (Finset.range (2 ^ n - 1)).image g = Finset.univ.erase (0 : F) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨mul_ne_zero hc0 (pow_ne_zero i hα0), Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injOn hginj, Finset.card_range,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have hcard_eq : ((Finset.range (2 ^ n - 1)).filter (fun i ↦ u i = 1)).card =
      (Finset.univ.filter (fun x : F ↦ Algebra.trace (ZMod 2) F x = 1)).card := by
    refine Finset.card_bij (fun i _ ↦ g i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by rw [← hcu i]; exact hi.2⟩
    · intro i₁ hi₁ i₂ hi₂ hEq
      exact hginj (Finset.mem_filter.mp hi₁).1 (Finset.mem_filter.mp hi₂).1 hEq
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hx
        exact zero_ne_one hx.2
      have hmem : x ∈ (Finset.range (2 ^ n - 1)).image g := by
        rw [hgimg]
        exact Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, by rw [hcu i]; exact hx.2⟩, rfl⟩
  rw [hcard_eq]
  obtain ⟨x₀, hx₀⟩ := htr_surj 1
  have hbal : (Finset.univ.filter (fun x : F ↦ Algebra.trace (ZMod 2) F x = 0)).card =
      (Finset.univ.filter (fun x : F ↦ Algebra.trace (ZMod 2) F x = 1)).card := by
    refine Finset.card_bij (fun x _ ↦ x + x₀) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [map_add, hx.2, hx₀, zero_add]⟩
    · intro x₁ _ x₂ _ hEq
      exact add_right_cancel hEq
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨y - x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel y x₀⟩
      rw [map_sub, hy.2, hx₀, sub_self]
  have hsum : (Finset.univ.filter (fun x : F ↦ Algebra.trace (ZMod 2) F x = 0)).card +
      (Finset.univ.filter (fun x : F ↦ Algebra.trace (ZMod 2) F x = 1)).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint]
    · have hunion : Finset.univ.filter (fun x : F ↦ Algebra.trace (ZMod 2) F x = 0) ∪
          Finset.univ.filter (fun x : F ↦ Algebra.trace (ZMod 2) F x = 1) = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        exact hz2 (Algebra.trace (ZMod 2) F x)
      rw [hunion, Finset.card_univ, hcard]
    · rw [Finset.disjoint_filter]
      intro x _ h0 h1
      exact zero_ne_one (h0.symm.trans h1)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
  omega

/-- Golomb balance (count of `0`s) over one period `2 ^ n - 1`. -/
theorem card_filter_eq_zero {n : ℕ} {u : ℕ → ZMod 2} (hu : IsBinaryMSequence n u) :
    ((Finset.range (2 ^ n - 1)).filter (fun i ↦ u i = 0)).card = 2 ^ (n - 1) - 1 := by
  have h1 := hu.card_filter_eq_one
  have hdisj : Disjoint ((Finset.range (2 ^ n - 1)).filter (fun i ↦ u i = 0))
      ((Finset.range (2 ^ n - 1)).filter (fun i ↦ u i = 1)) := by
    rw [Finset.disjoint_filter]
    intro i _ h0 h1'
    exact zero_ne_one (h0.symm.trans h1')
  have hunion : (Finset.range (2 ^ n - 1)).filter (fun i ↦ u i = 0) ∪
      (Finset.range (2 ^ n - 1)).filter (fun i ↦ u i = 1) = Finset.range (2 ^ n - 1) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      rcases hz2 (u i) with h | h
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, h⟩
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_range, h1] at hsum
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hu.1, pow_succ']
  omega

end IsBinaryMSequence

end Papers.arxiv_2404_02251
