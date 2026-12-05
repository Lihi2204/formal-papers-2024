module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilei Fan, Mamateli Kadir, Peishan Li,
   "The structure of tiles in $\mathbb{Z}_{p^n}\times \mathbb{Z}_q$ and $\mathbb{Z}_{p^n}\times
   \mathbb{Z}_p$", arXiv:2411.02696, https://arxiv.org/abs/2411.02696v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Papers.arxiv_2411_02696.Defs

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Preliminaries on Finite Abelian Fourier Zeros and Tilings

This module formalizes Sections 2.1 and 2.2 of Fan–Kadir–Li (2024), arXiv:2411.02696v1,
together with specializations to `ZMod M` and `ZMod M₁ × ZMod M₂`:
* Translation invariance (`fourierZeroSet_vadd`) and coprime-unit
  invariance (`mem_fourierZeroSet_zsmul`) of the Fourier zero set
  $\mathcal{Z}_A$.
* Slice periodicity (`fourierZeroSet_prodSlice_of_forall`): if
  $(h, s) \in \mathcal{Z}_A$ for all $s \in S$, then $h \in \mathcal{Z}_{A_s}$ for all $s \in S$.
* Equivalent characterizations of tiling pairs in finite abelian groups
  (`isTilingPair_tfae`), including the difference-intersection and Fourier
  zero-set union criteria.
* Replacement lemma (`isTilingPair_image_zsmul`, Szabó–Sands
  Theorem 3.17): if $(\Omega, T)$ is a tiling pair and $\gcd(k, |T|) = 1$, then $(\Omega, kT)$ is
  a tiling pair.
-/

public section

namespace Papers.arxiv_2411_02696

open scoped BigOperators Pointwise

section FourierZeroInvariance

/-- Scaling a character `χ : AddChar G ℂ` by `r : ℤ` evaluates as `χ (r • x)`. -/
private theorem zsmul_char_apply {G : Type*} [AddCommGroup G] (r : ℤ) (χ : AddChar G ℂ)
    (x : G) :
    (r • χ) x = χ (r • x) := by
  rw [AddChar.zsmul_apply, AddChar.map_zsmul_eq_zpow]

/-- Scaling `AddChar.zmodAddEquiv g` by `r : ℤ` corresponds to multiplying `g` by `(r : ZMod M)`.
-/
private theorem zmodAddEquiv_zsmul {M : ℕ} [NeZero M] (r : ℤ) (g : ZMod M) :
    r • AddChar.zmodAddEquiv g = AddChar.zmodAddEquiv ((r : ZMod M) * g) := by
  rw [← map_zsmul, zsmul_eq_mul]

/-- Scaling `prodChar M₁ M₂ g` by `r : ℤ` scales both coordinates by `r`. -/
theorem prodChar_zsmul {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (r : ℤ) (g : ZMod M₁ × ZMod M₂) :
    r • prodChar M₁ M₂ g = prodChar M₁ M₂ ((r : ZMod M₁) * g.1, (r : ZMod M₂) * g.2) := by
  ext x
  simp only [AddChar.zsmul_apply, prodChar_apply, mul_zpow]
  rw [← AddChar.zsmul_apply, ← AddChar.zsmul_apply, zmodAddEquiv_zsmul, zmodAddEquiv_zsmul]

/-- Every value of an additive character `χ : AddChar G ℂ` is nonzero. -/
private theorem addChar_apply_ne_zero {G : Type*} [AddCommGroup G]
    (χ : AddChar G ℂ) (g : G) : χ g ≠ 0 := by
  intro h
  have h1 : χ g * χ (-g) = 1 := by
    rw [← χ.map_add_eq_mul, add_neg_cancel, χ.map_zero_eq_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- Translating a set `A` by `g` multiplies `indicatorFourier A χ` by `χ g`. -/
theorem indicatorFourier_vadd {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (g : G) (χ : AddChar G ℂ) :
    indicatorFourier (g +ᵥ A) χ = χ g * indicatorFourier A χ := by
  rw [indicatorFourier_def, indicatorFourier_def, Finset.vadd_finset_def,
    Finset.sum_image (fun a _ b _ hab ↦ vadd_left_cancel g hab)]
  simp_rw [vadd_eq_add, χ.map_add_eq_mul, ← Finset.mul_sum]

/-- Translation invariance of the Fourier zero set $\mathcal{Z}_{A+g} = \mathcal{Z}_A$. -/
@[simp]
theorem fourierZeroSet_vadd {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (g : G) :
    fourierZeroSet (g +ᵥ A) = fourierZeroSet A := by
  ext χ
  simp only [mem_fourierZeroSet_iff, indicatorFourier_vadd, mul_eq_zero,
    addChar_apply_ne_zero χ g, false_or]

/-- Translation invariance of `zmodZeroSet` on `ZMod M`. -/
@[simp]
theorem zmodZeroSet_vadd {M : ℕ} [NeZero M] (A : Finset (ZMod M)) (g : ZMod M) :
    zmodZeroSet (g +ᵥ A) = zmodZeroSet A := by
  ext ξ
  simp only [mem_zmodZeroSet_iff, indicatorFourier_vadd, mul_eq_zero,
    addChar_apply_ne_zero (AddChar.zmodAddEquiv ξ) g, false_or]

/-- Translation invariance of `prodZeroSet` on `ZMod M₁ × ZMod M₂`. -/
@[simp]
theorem prodZeroSet_vadd {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (A : Finset (ZMod M₁ × ZMod M₂)) (g : ZMod M₁ × ZMod M₂) :
    prodZeroSet (g +ᵥ A) = prodZeroSet A := by
  ext ξ
  simp only [mem_prodZeroSet_iff, indicatorFourier_vadd, mul_eq_zero,
    addChar_apply_ne_zero (prodChar M₁ M₂ ξ) g, false_or]

/-- Unit-dilation invariance of the Fourier zero set: if $\chi \in \mathcal{Z}_A$ and
$\gcd(r, |G|) = 1$, then $r \cdot \chi \in \mathcal{Z}_A$. -/
theorem mem_fourierZeroSet_zsmul {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {χ : AddChar G ℂ} {r : ℤ} (hr : IsCoprime r (Fintype.card G : ℤ))
    (hχ : χ ∈ fourierZeroSet A) :
    r • χ ∈ fourierZeroSet A := by
  rw [mem_fourierZeroSet_iff] at hχ ⊢
  let M : ℕ := Fintype.card G
  have hM : M ≠ 0 := Fintype.card_ne_zero
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM
  have hpow : ∀ x : G, χ x ^ M = 1 := fun x ↦ by
    rw [← χ.map_nsmul_eq_pow, card_nsmul_eq_zero, χ.map_zero_eq_one]
  choose e _ he using fun x : G ↦ hζ.eq_pow_of_pow_eq_one (hpow x)
  let r' : ℕ := (r : ZMod M).val
  have : NeZero M := ⟨hM⟩
  have hr_mod : ∃ k : ℤ, r = (r' : ℤ) + (M : ℤ) * k := by
    have h0 : ((r - (r' : ℤ) : ℤ) : ZMod M) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, sub_self]
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0 with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  rcases hr_mod with ⟨k, hk⟩
  have hrcoprime : r'.Coprime M := by
    rcases hr with ⟨a, b, hab⟩
    have hcop : IsCoprime (r' : ℤ) (M : ℤ) := ⟨a, a * k + b, by
      calc a * (r' : ℤ) + (a * k + b) * (M : ℤ)
          = a * ((r' : ℤ) + (M : ℤ) * k) + b * (Fintype.card G : ℤ) := by ring
        _ = a * r + b * (Fintype.card G : ℤ) := by rw [← hk]
        _ = 1 := hab⟩
    exact Int.isCoprime_iff_nat_coprime.mp hcop
  have hζr : IsPrimitiveRoot (ζ ^ r') M := hζ.pow_of_coprime r' hrcoprime
  let P : Polynomial ℤ := ∑ x ∈ A, (Polynomial.X : Polynomial ℤ) ^ e x
  have hP0 : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sum, map_pow, Polynomial.aeval_X]; simpa [he] using hχ
  have hPr : Polynomial.aeval (ζ ^ r') P = 0 :=
    (hζr.aeval_eq_zero_iff_cyclotomic_int_dvd hM P).mpr
      ((hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hM P).mp hP0)
  have hsum_r : ∑ x ∈ A, (χ x) ^ r' = 0 := by
    have hPr' : ∑ x ∈ A, (ζ ^ r') ^ e x = 0 := by
      simpa [P, map_sum, map_pow, Polynomial.aeval_X] using hPr
    refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) hPr'
    rw [← he x, ← pow_mul, ← pow_mul, mul_comm]
  rw [indicatorFourier_def]
  refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) hsum_r
  have hMx : (M : ℤ) • x = 0 := by rw [natCast_zsmul, card_nsmul_eq_zero]
  rw [zsmul_char_apply, hk, add_smul, χ.map_add_eq_mul, mul_smul, zsmul_comm, hMx, smul_zero,
    χ.map_zero_eq_one, mul_one, natCast_zsmul, χ.map_nsmul_eq_pow]

/-- Equivalence form of unit-dilation invariance in `fourierZeroSet`. -/
theorem mem_fourierZeroSet_zsmul_iff {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {χ : AddChar G ℂ} {r : ℤ} (hr : IsCoprime r (Fintype.card G : ℤ)) :
    r • χ ∈ fourierZeroSet A ↔ χ ∈ fourierZeroSet A := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_fourierZeroSet_zsmul hr h⟩
  rcases hr with ⟨a, b, hab⟩
  have ha : IsCoprime a (Fintype.card G : ℤ) := ⟨r, b, by linarith⟩
  have h1 := mem_fourierZeroSet_zsmul ha h
  have har : a • (r • χ) = χ := by
    ext x
    rw [zsmul_char_apply, zsmul_char_apply, ← mul_smul]
    have hmul : r * a = 1 - b * (Fintype.card G : ℤ) := by linarith
    rw [hmul, sub_smul, one_smul, mul_smul, zsmul_comm, natCast_zsmul,
      card_nsmul_eq_zero, sub_zero]
  simpa [har] using h1

/-- Natural-number version of unit-dilation invariance in `fourierZeroSet`. -/
theorem mem_fourierZeroSet_nsmul_iff {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {χ : AddChar G ℂ} {r : ℕ} (hr : r.Coprime (Fintype.card G)) :
    (r : ℤ) • χ ∈ fourierZeroSet A ↔ χ ∈ fourierZeroSet A :=
  mem_fourierZeroSet_zsmul_iff (Int.isCoprime_iff_nat_coprime.mpr hr)

/-- Equivalence form of unit-dilation invariance in `zmodZeroSet`. -/
theorem zmodZeroSet_zsmul_iff {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {g : ZMod M}
    {r : ℤ} (hr : IsCoprime r (M : ℤ)) :
    (r : ZMod M) * g ∈ zmodZeroSet A ↔ g ∈ zmodZeroSet A := by
  rw [mem_zmodZeroSet_iff, mem_zmodZeroSet_iff, ← mem_fourierZeroSet_iff,
    ← mem_fourierZeroSet_iff, ← zmodAddEquiv_zsmul]
  have hrG : IsCoprime r (Fintype.card (ZMod M) : ℤ) := by simpa [ZMod.card] using hr
  exact mem_fourierZeroSet_zsmul_iff hrG

/-- Unit-dilation invariance in `zmodZeroSet`. -/
theorem zmodZeroSet_zsmul {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {g : ZMod M}
    {r : ℤ} (hr : IsCoprime r (M : ℤ)) (hg : g ∈ zmodZeroSet A) :
    (r : ZMod M) * g ∈ zmodZeroSet A :=
  (zmodZeroSet_zsmul_iff hr).mpr hg

/-- Multiplying by a unit in `(ZMod M)ˣ` preserves membership in `zmodZeroSet A`. -/
theorem zmodZeroSet_unit_mul_iff {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (a : ZMod M) (u : (ZMod M)ˣ) :
    a * (u : ZMod M) ∈ zmodZeroSet A ↔ a ∈ zmodZeroSet A := by
  have hcop : IsCoprime ((u : ZMod M).val : ℤ) (M : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (ZMod.val_coe_unit_coprime u)
  have hcast : (((u : ZMod M).val : ℤ) : ZMod M) = (u : ZMod M) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [mul_comm, ← hcast]
  exact zmodZeroSet_zsmul_iff (r := ((u : ZMod M).val : ℤ)) hcop

/-- Equivalence form of unit-dilation invariance in `prodZeroSet`. -/
theorem prodZeroSet_zsmul_iff {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {A : Finset (ZMod M₁ × ZMod M₂)} {g : ZMod M₁ × ZMod M₂}
    {r : ℤ} (hr1 : IsCoprime r (M₁ : ℤ)) (hr2 : IsCoprime r (M₂ : ℤ)) :
    ((r : ZMod M₁) * g.1, (r : ZMod M₂) * g.2) ∈ prodZeroSet A ↔ g ∈ prodZeroSet A := by
  rw [mem_prodZeroSet_iff, mem_prodZeroSet_iff, ← mem_fourierZeroSet_iff,
    ← mem_fourierZeroSet_iff, ← prodChar_zsmul]
  have hrG : IsCoprime r (Fintype.card (ZMod M₁ × ZMod M₂) : ℤ) := by
    simpa [Fintype.card_prod, ZMod.card, Nat.cast_mul] using hr1.mul_right hr2
  exact mem_fourierZeroSet_zsmul_iff hrG

/-- Unit-dilation invariance in `prodZeroSet`. -/
theorem prodZeroSet_zsmul {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {A : Finset (ZMod M₁ × ZMod M₂)} {g : ZMod M₁ × ZMod M₂}
    {r : ℤ} (hr1 : IsCoprime r (M₁ : ℤ)) (hr2 : IsCoprime r (M₂ : ℤ))
    (hg : g ∈ prodZeroSet A) :
    ((r : ZMod M₁) * g.1, (r : ZMod M₂) * g.2) ∈ prodZeroSet A :=
  (prodZeroSet_zsmul_iff hr1 hr2).mpr hg

/-- Scaling by `r : (ZMod (p ^ n))ˣ` preserves membership in `prodZeroSet A` for $n \ge 1$. -/
theorem prodZeroSet_zpUnitSmul_iff {p n : ℕ} [NeZero (p ^ n)] [NeZero p] (hn : 1 ≤ n)
    {A : Finset (ZMod (p ^ n) × ZMod p)} (r : (ZMod (p ^ n))ˣ)
    (d : ZMod (p ^ n) × ZMod p) :
    zpUnitSmul p n r d ∈ prodZeroSet A ↔ d ∈ prodZeroSet A := by
  have hcop_pn : ((r : ZMod (p ^ n)).val).Coprime (p ^ n) := ZMod.val_coe_unit_coprime r
  have hcop_p : ((r : ZMod (p ^ n)).val).Coprime p :=
    hcop_pn.coprime_dvd_right (dvd_pow_self p (by omega))
  have h1 : IsCoprime ((r : ZMod (p ^ n)).val : ℤ) ((p ^ n : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr hcop_pn
  have h2 : IsCoprime ((r : ZMod (p ^ n)).val : ℤ) (p : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr hcop_p
  have hsmul : zpUnitSmul p n r d =
      ((((r : ZMod (p ^ n)).val : ℤ) : ZMod (p ^ n)) * d.1,
        (((r : ZMod (p ^ n)).val : ℤ) : ZMod p) * d.2) := by
    simp [zpUnitSmul_apply]
  rw [hsmul]
  exact prodZeroSet_zsmul_iff h1 h2

end FourierZeroInvariance

section SlicePeriodicity

/-- Decomposition of the Fourier transform of `1_A` on `H × S` along the slices `prodSlice A s`.
-/
theorem indicatorFourier_prod_char_eq_sum_prodSlice {H S : Type*}
    [AddCommGroup H] [DecidableEq H] [AddCommGroup S] [Fintype S] [DecidableEq S]
    (A : Finset (H × S)) (χH : AddChar H ℂ) (χS : AddChar S ℂ) :
    indicatorFourier A
        (χH.compAddMonoidHom (AddMonoidHom.fst H S) +
          χS.compAddMonoidHom (AddMonoidHom.snd H S)) =
      ∑ s : S, indicatorFourier (prodSlice A s) χH * χS s := by
  rw [indicatorFourier_def]
  have hpart :
      ∑ x ∈ A, χH x.1 * χS x.2 =
        ∑ s : S, ∑ x ∈ A.filter (fun p : H × S ↦ p.2 = s), χH x.1 * χS s := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [eq_comm]
  have hchar :
      ∑ x ∈ A, (χH.compAddMonoidHom (AddMonoidHom.fst H S) +
          χS.compAddMonoidHom (AddMonoidHom.snd H S)) x =
        ∑ x ∈ A, χH x.1 * χS x.2 :=
    Finset.sum_congr rfl fun x _ ↦ by simp
  rw [hchar, hpart]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hinj : Set.InjOn Prod.fst (A.filter (fun p : H × S ↦ p.2 = s) : Set (H × S)) := by
    rintro ⟨h₁, s₁⟩ hx₁ ⟨h₂, s₂⟩ hx₂ heq
    exact Prod.ext heq ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
  rw [indicatorFourier_def, Finset.sum_mul, prodSlice_def, Finset.sum_image hinj]

/-- Slice periodicity: if `(χH, χS) ∈ fourierZeroSet A` for every
`χS : AddChar S ℂ`, then `χH ∈ fourierZeroSet (prodSlice A s)` for every `s : S`. -/
theorem fourierZeroSet_prodSlice_of_forall {H S : Type*}
    [AddCommGroup H] [DecidableEq H] [AddCommGroup S] [Finite S] [DecidableEq S]
    {A : Finset (H × S)} {χH : AddChar H ℂ}
    (h : ∀ χS : AddChar S ℂ,
      (χH.compAddMonoidHom (AddMonoidHom.fst H S) +
        χS.compAddMonoidHom (AddMonoidHom.snd H S)) ∈ fourierZeroSet A) :
    ∀ s : S, χH ∈ fourierZeroSet (prodSlice A s) := by
  cases nonempty_fintype S
  intro s₀
  rw [mem_fourierZeroSet_iff]
  have hsum : ∑ χS : AddChar S ℂ,
      (∑ s : S, indicatorFourier (prodSlice A s) χH * χS s) * χS (-s₀) = 0 := by
    refine Finset.sum_eq_zero fun χS _ ↦ ?_
    have hχS := h χS
    rw [mem_fourierZeroSet_iff, indicatorFourier_prod_char_eq_sum_prodSlice] at hχS
    rw [hχS, zero_mul]
  have hswap : ∑ χS : AddChar S ℂ,
      (∑ s : S, indicatorFourier (prodSlice A s) χH * χS s) * χS (-s₀) =
      indicatorFourier (prodSlice A s₀) χH * (Fintype.card S : ℂ) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hterm : ∀ s : S, ∑ χS : AddChar S ℂ,
        indicatorFourier (prodSlice A s) χH * (χS s * χS (-s₀)) =
        if s = s₀ then indicatorFourier (prodSlice A s₀) χH * (Fintype.card S : ℂ) else 0 :=
      fun s ↦ by
        rw [← Finset.mul_sum]
        have hchar : ∀ χS : AddChar S ℂ, χS s * χS (-s₀) = χS (s - s₀) := fun χS ↦ by
          rw [← χS.map_add_eq_mul, sub_eq_add_neg]
        simp_rw [hchar, AddChar.sum_apply_eq_ite, sub_eq_zero]
        split_ifs with hs <;> simp [hs]
    simp_rw [hterm]
    simp
  rw [hswap, mul_eq_zero] at hsum
  exact hsum.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Specialization of `fourierZeroSet_prodSlice_of_forall` to `ZMod M₁ × ZMod M₂`. -/
theorem zmodZeroSet_prodSlice_of_forall {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {A : Finset (ZMod M₁ × ZMod M₂)} {h : ZMod M₁}
    (hzero : ∀ s : ZMod M₂, (h, s) ∈ prodZeroSet A) :
    ∀ s : ZMod M₂, h ∈ zmodZeroSet (prodSlice A s) := by
  intro s₀
  rw [mem_zmodZeroSet_iff, ← mem_fourierZeroSet_iff]
  refine fourierZeroSet_prodSlice_of_forall (H := ZMod M₁) (S := ZMod M₂) (A := A) ?_ s₀
  intro χS
  obtain ⟨s, rfl⟩ := AddChar.zmodAddEquiv.surjective χS
  have heq : (AddChar.zmodAddEquiv h).compAddMonoidHom (AddMonoidHom.fst (ZMod M₁) (ZMod M₂)) +
      (AddChar.zmodAddEquiv s).compAddMonoidHom (AddMonoidHom.snd (ZMod M₁) (ZMod M₂)) =
      prodChar M₁ M₂ (h, s) := by
    ext x
    simp [prodChar_apply]
  rw [heq, mem_fourierZeroSet_iff, ← mem_prodZeroSet_iff]
  exact hzero s

end SlicePeriodicity

section TilingEquivalences

/-- Existence-uniqueness characterization of `IsTilingPair Ω T`. -/
theorem isTilingPair_iff_existsUnique {G : Type*} [AddCommGroup G] {Ω T : Finset G} :
    IsTilingPair Ω T ↔ ∀ g : G, ∃! p, p ∈ Ω ×ˢ T ∧ p.1 + p.2 = g := by
  rw [isTilingPair_iff, AddSubgroup.isComplement_iff_existsUnique]
  refine forall_congr' fun g ↦
    ⟨fun ⟨⟨a, t⟩, hsum, huniq⟩ ↦ ?_, fun ⟨⟨a, t⟩, ⟨hat, hsum⟩, huniq⟩ ↦ ?_⟩
  · refine ⟨(a.1, t.1), ⟨Finset.mem_product.mpr ⟨a.2, t.2⟩, hsum⟩, ?_⟩
    rintro ⟨a', t'⟩ ⟨hat', hsum'⟩
    rcases Finset.mem_product.mp hat' with ⟨ha', ht'⟩
    have heq := huniq (⟨a', ha'⟩, ⟨t', ht'⟩) hsum'
    exact Prod.ext (congrArg Subtype.val (Prod.ext_iff.mp heq).1)
      (congrArg Subtype.val (Prod.ext_iff.mp heq).2)
  · rcases Finset.mem_product.mp hat with ⟨ha, ht⟩
    refine ⟨(⟨a, ha⟩, ⟨t, ht⟩), hsum, ?_⟩
    rintro ⟨⟨a', ha'⟩, ⟨t', ht'⟩⟩ hsum'
    have heq := huniq (a', t') ⟨Finset.mem_product.mpr ⟨ha', ht'⟩, hsum'⟩
    exact Prod.ext (Subtype.ext (Prod.ext_iff.mp heq).1)
      (Subtype.ext (Prod.ext_iff.mp heq).2)

/-- Symmetry of tiling pairs: `IsTilingPair Ω T → IsTilingPair T Ω`. -/
theorem IsTilingPair.symm {G : Type*} [AddCommGroup G] {Ω T : Finset G}
    (h : IsTilingPair Ω T) : IsTilingPair T Ω := by
  rw [isTilingPair_iff_existsUnique] at h ⊢
  intro g
  obtain ⟨⟨a, t⟩, ⟨hat, hsum⟩, huniq⟩ := h g
  rcases Finset.mem_product.mp hat with ⟨ha, ht⟩
  refine ⟨(t, a), ⟨Finset.mem_product.mpr ⟨ht, ha⟩, by rw [add_comm, hsum]⟩, ?_⟩
  rintro ⟨t', a'⟩ ⟨hta', hsum'⟩
  rcases Finset.mem_product.mp hta' with ⟨ht', ha'⟩
  have heq := huniq (a', t') ⟨Finset.mem_product.mpr ⟨ha', ht'⟩, by rw [add_comm, hsum']⟩
  exact Prod.ext (Prod.ext_iff.mp heq).2 (Prod.ext_iff.mp heq).1

/-- Symmetry equivalence `IsTilingPair Ω T ↔ IsTilingPair T Ω`. -/
theorem isTilingPair_comm {G : Type*} [AddCommGroup G] {Ω T : Finset G} :
    IsTilingPair Ω T ↔ IsTilingPair T Ω :=
  ⟨IsTilingPair.symm, IsTilingPair.symm⟩

/-- The left factor of a tiling pair is nonempty. -/
theorem IsTilingPair.nonempty_left {G : Type*} [AddCommGroup G] {Ω T : Finset G}
    (h : IsTilingPair Ω T) : Ω.Nonempty := by
  rw [← Finset.coe_nonempty]
  exact AddSubgroup.IsComplement.nonempty_left (isTilingPair_iff.mp h)

/-- The right factor of a tiling pair is nonempty. -/
theorem IsTilingPair.nonempty_right {G : Type*} [AddCommGroup G] {Ω T : Finset G}
    (h : IsTilingPair Ω T) : T.Nonempty :=
  h.symm.nonempty_left

/-- Cardinality identity `Ω.card * T.card = Fintype.card G` for a tiling pair. -/
theorem IsTilingPair.card_mul_card {G : Type*} [AddCommGroup G] [Fintype G]
    {Ω T : Finset G} (h : IsTilingPair Ω T) : Ω.card * T.card = Fintype.card G := by
  simpa [Nat.card_eq_fintype_card] using
    AddSubgroup.IsComplement.card_mul_card (isTilingPair_iff.mp h)

/-- Translating the left tile factor preserves tiling pairs. -/
theorem IsTilingPair.vadd_left {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Ω T : Finset G} (h : IsTilingPair Ω T) (x : G) :
    IsTilingPair (x +ᵥ Ω) T := by
  rw [isTilingPair_iff_existsUnique] at h ⊢
  intro g
  obtain ⟨⟨a, t⟩, ⟨hat, hsum⟩, huniq⟩ := h (g - x)
  rcases Finset.mem_product.mp hat with ⟨ha, ht⟩
  refine ⟨(x + a, t), ⟨Finset.mem_product.mpr ⟨Finset.vadd_mem_vadd_finset ha, ht⟩, ?_⟩, ?_⟩
  · rw [add_assoc, hsum, add_sub_cancel]
  · rintro ⟨a', t'⟩ ⟨hat', hsum'⟩
    rcases Finset.mem_product.mp hat' with ⟨ha', ht'⟩
    rcases Finset.mem_vadd_finset.mp ha' with ⟨a₀, ha₀, rfl⟩
    have hsum₀ : a₀ + t' = g - x := by
      rw [eq_sub_iff_add_eq]
      calc a₀ + t' + x = x + a₀ + t' := by abel
        _ = g := hsum'
    rcases Prod.ext_iff.mp (huniq (a₀, t') ⟨Finset.mem_product.mpr ⟨ha₀, ht'⟩, hsum₀⟩) with
      ⟨rfl, rfl⟩
    rfl

/-- Translating the right tile factor preserves tiling pairs. -/
theorem IsTilingPair.vadd_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Ω T : Finset G} (h : IsTilingPair Ω T) (y : G) :
    IsTilingPair Ω (y +ᵥ T) :=
  (h.symm.vadd_left y).symm

/-- Translation equivalence on the left factor of `IsTilingPair`. -/
theorem isTilingPair_vadd_left_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Ω T : Finset G} (x : G) :
    IsTilingPair (x +ᵥ Ω) T ↔ IsTilingPair Ω T :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd_left (-x), fun h ↦ h.vadd_left x⟩

/-- Translation equivalence on the right factor of `IsTilingPair`. -/
theorem isTilingPair_vadd_right_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Ω T : Finset G} (y : G) :
    IsTilingPair Ω (y +ᵥ T) ↔ IsTilingPair Ω T :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd_right (-y), fun h ↦ h.vadd_right y⟩

/-- Characterization (1) ↔ (4) of `\label{2.6}`: `IsTilingPair Ω T` holds iff
`|Ω| * |T| = |G|` and `(Ω - Ω) ∩ (T - T) = {0}`. -/
theorem isTilingPair_iff_card_and_sub_inter {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Ω T : Finset G} :
    IsTilingPair Ω T ↔
      Ω.card * T.card = Fintype.card G ∧ ((Ω - Ω : Finset G) ∩ (T - T : Finset G)) = {0} := by
  constructor
  · intro h
    refine ⟨h.card_mul_card, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · obtain ⟨a, ha⟩ := h.nonempty_left
      obtain ⟨t, ht⟩ := h.nonempty_right
      exact Finset.mem_inter.mpr ⟨Finset.mem_sub.mpr ⟨a, ha, a, ha, sub_self a⟩,
        Finset.mem_sub.mpr ⟨t, ht, t, ht, sub_self t⟩⟩
    · intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzΩ, hzT⟩
      rcases Finset.mem_sub.mp hzΩ with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      rcases Finset.mem_sub.mp hzT with ⟨t₁, ht₁, t₂, ht₂, hsub⟩
      have heq : a₁ + t₂ = a₂ + t₁ := by
        calc a₁ + t₂ = (a₁ - a₂) + a₂ + t₂ := by abel
          _ = (t₁ - t₂) + a₂ + t₂ := by rw [hsub]
          _ = a₂ + t₁ := by abel
      have hinj := (isTilingPair_iff.mp h).1 (a₁ := (⟨a₁, ha₁⟩, ⟨t₂, ht₂⟩))
        (a₂ := (⟨a₂, ha₂⟩, ⟨t₁, ht₁⟩)) heq
      have haeq : a₁ = a₂ := Subtype.ext_iff.mp (Prod.ext_iff.mp hinj).1
      rw [haeq, sub_self]
  · rintro ⟨hcard, hinter⟩
    rw [isTilingPair_iff]
    change Function.Bijective _
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Fintype.card_prod, hcard]⟩
    rintro ⟨⟨a₁, ha₁⟩, ⟨t₁, ht₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨t₂, ht₂⟩⟩ heq
    dsimp only at heq
    have hdiff : a₁ - a₂ = t₂ - t₁ := by
      calc a₁ - a₂ = (a₁ + t₁) - t₁ - a₂ := by abel
        _ = (a₂ + t₂) - t₁ - a₂ := by rw [heq]
        _ = t₂ - t₁ := by abel
    have hmem : a₁ - a₂ ∈ (Ω - Ω : Finset G) ∩ (T - T : Finset G) :=
      Finset.mem_inter.mpr ⟨Finset.mem_sub.mpr ⟨a₁, ha₁, a₂, ha₂, rfl⟩,
        Finset.mem_sub.mpr ⟨t₂, ht₂, t₁, ht₁, hdiff.symm⟩⟩
    rw [hinter, Finset.mem_singleton] at hmem
    have haeq : a₁ = a₂ := sub_eq_zero.mp hmem
    have hteq : t₁ = t₂ := by rw [hmem] at hdiff; exact (sub_eq_zero.mp hdiff.symm).symm
    exact Prod.ext (Subtype.ext haeq) (Subtype.ext hteq)

/-- Characterization (1) ↔ (5) of `\label{2.6}`: `IsTilingPair Ω T` holds iff
`|Ω| * |T| = |G|` and `fourierZeroSet Ω ∪ fourierZeroSet T = Set.univ \ {0}`. -/
theorem isTilingPair_iff_card_and_fourierZeroSet_union {G : Type*} [AddCommGroup G]
    [Fintype G] {Ω T : Finset G} :
    IsTilingPair Ω T ↔
      Ω.card * T.card = Fintype.card G ∧
        fourierZeroSet Ω ∪ fourierZeroSet T = Set.univ \ {0} := by
  classical
  let c : G → ℕ := fun g ↦ ((Ω ×ˢ T).filter fun p ↦ p.1 + p.2 = g).card
  have hc_iff : IsTilingPair Ω T ↔ ∀ g : G, (c g : ℂ) = 1 := by
    rw [isTilingPair_iff_existsUnique]
    refine forall_congr' fun g ↦ ?_
    rw [← Nat.cast_one (R := ℂ), Nat.cast_inj]
    simp only [c, Finset.card_eq_one, Finset.eq_singleton_iff_unique_mem, Finset.mem_filter]
    exact ⟨fun ⟨p, hp, huniq⟩ ↦ ⟨p, hp, huniq⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp.1, hp.2⟩⟩
  have hconv : ∀ χ : AddChar G ℂ,
      ∑ g : G, (c g : ℂ) * χ g = indicatorFourier Ω χ * indicatorFourier T χ := fun χ ↦ by
    have h1 : ∀ g : G, (c g : ℂ) =
        ∑ p ∈ Ω ×ˢ T, if p.1 + p.2 = g then (1 : ℂ) else 0 := fun g ↦ by
      simp only [c, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    simp_rw [h1, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [indicatorFourier_def, indicatorFourier_def, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ χ.map_add_eq_mul p.1 p.2
  have hfourier : (∀ g : G, (c g : ℂ) = 1) ↔
      ∀ χ : AddChar G ℂ,
        indicatorFourier Ω χ * indicatorFourier T χ =
          if χ = 0 then (Fintype.card G : ℂ) else 0 := by
    constructor
    · intro hg χ; rw [← hconv χ]; simp_rw [hg, one_mul, AddChar.sum_eq_ite]
    · intro hχ g₀
      have hsum : ∑ χ : AddChar G ℂ, (∑ g : G, (c g : ℂ) * χ g) * χ (-g₀) =
          ∑ χ : AddChar G ℂ, (∑ g : G, (1 : ℂ) * χ g) * χ (-g₀) := by
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [hconv χ, hχ χ, ← AddChar.sum_eq_ite]
        simp_rw [one_mul]
      have hinv : ∀ f : G → ℂ,
          ∑ χ : AddChar G ℂ, (∑ g : G, f g * χ g) * χ (-g₀) =
            f g₀ * (Fintype.card G : ℂ) := fun f ↦ by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        have hterm : ∀ g : G,
            ∑ χ : AddChar G ℂ, f g * (χ g * χ (-g₀)) =
              if g = g₀ then f g₀ * (Fintype.card G : ℂ) else 0 := fun g ↦ by
          rw [← Finset.mul_sum]
          have hchar : ∀ χ : AddChar G ℂ, χ g * χ (-g₀) = χ (g - g₀) := fun χ ↦ by
            rw [← χ.map_add_eq_mul, sub_eq_add_neg]
          simp_rw [hchar, AddChar.sum_apply_eq_ite, sub_eq_zero]
          split_ifs with hg <;> simp [hg]
        simp [hterm]
      have hmul := (hinv fun g ↦ (c g : ℂ)).symm.trans (hsum.trans (hinv fun _ ↦ (1 : ℂ)))
      have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simpa using mul_right_cancel₀ hcard_ne hmul
  rw [hc_iff, hfourier]
  constructor
  · intro h
    have h0 := h 0
    simp only [↓reduceIte, indicatorFourier_def, AddChar.zero_apply, Finset.sum_const,
      nsmul_eq_mul, mul_one, ← Nat.cast_mul, Nat.cast_inj] at h0
    have hΩ0 : Ω.card ≠ 0 := fun hΩ ↦ by
      rw [hΩ, zero_mul] at h0; exact Fintype.card_ne_zero h0.symm
    have hT0 : T.card ≠ 0 := fun hT ↦ by
      rw [hT, mul_zero] at h0; exact Fintype.card_ne_zero h0.symm
    refine ⟨h0, Set.ext fun χ ↦ ?_⟩
    simp only [Set.mem_union, mem_fourierZeroSet_iff, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    by_cases hχ0 : χ = 0
    · subst hχ0
      simp only [indicatorFourier_def, AddChar.zero_apply, Finset.sum_const, nsmul_eq_mul,
        mul_one, Nat.cast_eq_zero, hΩ0, hT0, or_self, not_true_eq_false]
    · simpa [hχ0, mul_eq_zero] using h χ
  · rintro ⟨hcard, hunion⟩ χ
    by_cases hχ0 : χ = 0
    · subst hχ0
      simp only [↓reduceIte, indicatorFourier_apply, AddChar.zero_apply, Finset.sum_const,
        nsmul_eq_mul, mul_one, ← Nat.cast_mul, hcard]
    · have hmem : χ ∈ fourierZeroSet Ω ∪ fourierZeroSet T := hunion ▸ ⟨Set.mem_univ _, hχ0⟩
      rcases hmem with hmem | hmem <;> simp_all

/-- Equivalence of all five statements in Lemma `\label{2.6}` for a finite abelian group `G`. -/
theorem isTilingPair_tfae {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ω T : Finset G) :
    List.TFAE [
      IsTilingPair Ω T,
      IsTilingPair T Ω,
      ∀ x y : G, IsTilingPair (x +ᵥ Ω) (y +ᵥ T),
      Ω.card * T.card = Fintype.card G ∧ ((Ω - Ω : Finset G) ∩ (T - T : Finset G)) = {0},
      Ω.card * T.card = Fintype.card G ∧ fourierZeroSet Ω ∪ fourierZeroSet T = Set.univ \ {0}
    ] := by
  tfae_have 1 ↔ 2 := isTilingPair_comm
  tfae_have 1 ↔ 3 := ⟨fun h x y ↦ (h.vadd_left x).vadd_right y, fun h ↦ by simpa using h 0 0⟩
  tfae_have 1 ↔ 4 := isTilingPair_iff_card_and_sub_inter
  tfae_have 1 ↔ 5 := isTilingPair_iff_card_and_fourierZeroSet_union
  tfae_finish

/-- Specialization of `(1) ↔ (5)` in `\label{2.6}` to `ZMod M`. -/
theorem isTilingPair_iff_card_and_zmodZeroSet_union {M : ℕ} [NeZero M]
    {Ω T : Finset (ZMod M)} :
    IsTilingPair Ω T ↔
      Ω.card * T.card = M ∧ zmodZeroSet Ω ∪ zmodZeroSet T = Finset.univ.erase 0 := by
  rw [isTilingPair_iff_card_and_fourierZeroSet_union, ZMod.card]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    ext g
    have hmem : AddChar.zmodAddEquiv g ∈ fourierZeroSet Ω ∪ fourierZeroSet T ↔
        AddChar.zmodAddEquiv g ∈ Set.univ \ ({0} : Set (AddChar (ZMod M) ℂ)) := by rw [h]
    simp only [Set.mem_union, mem_fourierZeroSet_iff, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and, AddEquiv.map_eq_zero_iff] at hmem
    simpa only [Finset.mem_union, mem_zmodZeroSet_iff, Finset.mem_erase, Finset.mem_univ,
      and_true] using hmem
  · intro h
    ext χ
    obtain ⟨g, rfl⟩ := AddChar.zmodAddEquiv.surjective χ
    have hmem : g ∈ zmodZeroSet Ω ∪ zmodZeroSet T ↔ g ∈ Finset.univ.erase 0 := by rw [h]
    simp only [Finset.mem_union, mem_zmodZeroSet_iff, Finset.mem_erase, Finset.mem_univ,
      and_true] at hmem
    simpa only [Set.mem_union, mem_fourierZeroSet_iff, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and, AddEquiv.map_eq_zero_iff] using hmem

/-- Every nonzero frequency `g : ZMod M` belongs to `zmodZeroSet Ω ∪ zmodZeroSet T` when
`IsTilingPair Ω T`. -/
theorem IsTilingPair.mem_zmodZeroSet_or_mem_zmodZeroSet {M : ℕ} [NeZero M]
    {Ω T : Finset (ZMod M)} (h : IsTilingPair Ω T) {g : ZMod M} (hg : g ≠ 0) :
    g ∈ zmodZeroSet Ω ∨ g ∈ zmodZeroSet T := by
  have hunion := (isTilingPair_iff_card_and_zmodZeroSet_union.mp h).2
  exact Finset.mem_union.mp (hunion ▸ Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)

/-- Specialization of `(1) ↔ (5)` in `\label{2.6}` to `ZMod M₁ × ZMod M₂`. -/
theorem isTilingPair_iff_card_and_prodZeroSet_union {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {Ω T : Finset (ZMod M₁ × ZMod M₂)} :
    IsTilingPair Ω T ↔
      Ω.card * T.card = M₁ * M₂ ∧ prodZeroSet Ω ∪ prodZeroSet T = Finset.univ.erase 0 := by
  rw [isTilingPair_iff_card_and_fourierZeroSet_union, Fintype.card_prod, ZMod.card, ZMod.card]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    ext g
    have hmem : prodCharAddEquiv M₁ M₂ g ∈ fourierZeroSet Ω ∪ fourierZeroSet T ↔
        prodCharAddEquiv M₁ M₂ g ∈
          Set.univ \ ({0} : Set (AddChar (ZMod M₁ × ZMod M₂) ℂ)) := by rw [h]
    simp only [Set.mem_union, mem_fourierZeroSet_iff, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and, AddEquiv.map_eq_zero_iff] at hmem
    simp only [prodCharAddEquiv_apply] at hmem
    simpa only [Finset.mem_union, mem_prodZeroSet_iff, Finset.mem_erase, Finset.mem_univ,
      and_true] using hmem
  · intro h
    ext χ
    obtain ⟨g, rfl⟩ := (prodCharAddEquiv M₁ M₂).surjective χ
    have hmem : g ∈ prodZeroSet Ω ∪ prodZeroSet T ↔ g ∈ Finset.univ.erase 0 := by rw [h]
    simp only [Finset.mem_union, mem_prodZeroSet_iff, Finset.mem_erase, Finset.mem_univ,
      and_true] at hmem
    simp only [Set.mem_union, mem_fourierZeroSet_iff, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and, AddEquiv.map_eq_zero_iff]
    simpa only [prodCharAddEquiv_apply] using hmem

/-- Every nonzero frequency `g : ZMod M₁ × ZMod M₂` belongs to `prodZeroSet Ω ∪ prodZeroSet T`
when `IsTilingPair Ω T`. -/
theorem IsTilingPair.mem_prodZeroSet_or_mem_prodZeroSet {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {Ω T : Finset (ZMod M₁ × ZMod M₂)} (h : IsTilingPair Ω T)
    {g : ZMod M₁ × ZMod M₂} (hg : g ≠ 0) :
    g ∈ prodZeroSet Ω ∨ g ∈ prodZeroSet T := by
  have hunion := (isTilingPair_iff_card_and_prodZeroSet_union.mp h).2
  exact Finset.mem_union.mp (hunion ▸ Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)

end TilingEquivalences

section ReplacementLemma

/-- Negating the right tile factor preserves tiling pairs. -/
theorem isTilingPair_image_neg {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {Ω T : Finset G} (h : IsTilingPair Ω T) :
    IsTilingPair Ω (T.image fun t ↦ -t) := by
  cases nonempty_fintype G
  rcases isTilingPair_iff_card_and_sub_inter.mp h with ⟨hcard, hinter⟩
  refine isTilingPair_iff_card_and_sub_inter.mpr ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective T neg_injective, hcard]
  · have hsub : (T.image fun t : G ↦ -t) - (T.image fun t : G ↦ -t) = T - T := by
      ext z
      simp only [Finset.mem_sub, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨t₁, ht₁, rfl⟩, _, ⟨t₂, ht₂, rfl⟩, rfl⟩
        exact ⟨t₂, ht₂, t₁, ht₁, by abel⟩
      · rintro ⟨t₁, ht₁, t₂, ht₂, rfl⟩
        exact ⟨-t₂, ⟨t₂, ht₂, rfl⟩, -t₁, ⟨t₁, ht₁, rfl⟩, by abel⟩
    rw [hsub, hinter]

/-- Prime-dilation step for `\label{lemma-replace}` via `AddMonoidAlgebra (ZMod q) G`. -/
private theorem isTilingPair_image_nsmul_prime {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] {Ω T : Finset G} (h : IsTilingPair Ω T) {q : ℕ} (hq : q.Prime)
    (hndvd : ¬ q ∣ T.card) :
    IsTilingPair Ω (T.image fun t ↦ q • t) := by
  cases nonempty_fintype G
  have : Fact q.Prime := ⟨hq⟩
  have hinj : Function.Injective (algebraMap (ZMod q) (AddMonoidAlgebra (ZMod q) G)) := by
    intro a b hab
    have h0 := congrArg (fun f : AddMonoidAlgebra (ZMod q) G ↦ f.coeff 0) hab
    simpa [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coeff_single] using h0
  have : CharP (AddMonoidAlgebra (ZMod q) G) q := charP_of_injective_algebraMap hinj q
  let A : AddMonoidAlgebra (ZMod q) G := ∑ a ∈ Ω, AddMonoidAlgebra.single a (1 : ZMod q)
  let B : AddMonoidAlgebra (ZMod q) G := ∑ t ∈ T, AddMonoidAlgebra.single t (1 : ZMod q)
  let U : AddMonoidAlgebra (ZMod q) G := ∑ g : G, AddMonoidAlgebra.single g (1 : ZMod q)
  have hAB : A * B = U := by
    dsimp [A, B, U]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ p.1 + p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      fun _ _ ↦ rfl
    · rintro ⟨a₁, t₁⟩ hp₁ ⟨a₂, t₂⟩ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨ha₁, ht₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨ha₂, ht₂⟩
      have hinj := (isTilingPair_iff.mp h).1 (a₁ := (⟨a₁, ha₁⟩, ⟨t₁, ht₁⟩))
        (a₂ := (⟨a₂, ha₂⟩, ⟨t₂, ht₂⟩)) heq
      have ha : a₁ = a₂ := Subtype.ext_iff.mp (Prod.ext_iff.mp hinj).1
      have ht : t₁ = t₂ := Subtype.ext_iff.mp (Prod.ext_iff.mp hinj).2
      exact Prod.ext ha ht
    · intro g _
      obtain ⟨⟨a, t⟩, ⟨hat, hsum⟩, _⟩ := (isTilingPair_iff_existsUnique.mp h) g
      exact ⟨(a, t), hat, hsum⟩
  have hsingleU : ∀ g : G, AddMonoidAlgebra.single g (1 : ZMod q) * U = U := fun g ↦ by
    dsimp [U]; rw [Finset.mul_sum]
    simp_rw [AddMonoidAlgebra.single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.addLeft g) _ _ fun _ ↦ rfl
  have hBU : B * U = (T.card : AddMonoidAlgebra (ZMod q) G) * U := by
    dsimp [B]; rw [Finset.sum_mul]; simp_rw [hsingleU, Finset.sum_const, nsmul_eq_mul]
  have hBpowU : ∀ k : ℕ, B ^ k * U = (T.card : AddMonoidAlgebra (ZMod q) G) ^ k * U := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, mul_assoc, hBU, mul_left_comm, ih, ← mul_assoc, ← pow_succ']
  have hTne : (T.card : ZMod q) ≠ 0 := fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  have hTpowAlg : (T.card : AddMonoidAlgebra (ZMod q) G) ^ (q - 1) = 1 := by
    have hmap : (T.card : AddMonoidAlgebra (ZMod q) G) ^ (q - 1) =
        algebraMap (ZMod q) (AddMonoidAlgebra (ZMod q) G) ((T.card : ZMod q) ^ (q - 1)) := by
      simp [map_pow, map_natCast]
    rw [hmap, ZMod.pow_card_sub_one_eq_one hTne, map_one]
  have hABq : A * B ^ q = U := by
    calc A * B ^ q = A * (B * B ^ (q - 1)) := by rw [← pow_succ', Nat.sub_add_cancel hq.pos]
      _ = B ^ (q - 1) * (A * B) := by ring
      _ = B ^ (q - 1) * U := by rw [hAB]
      _ = (T.card : AddMonoidAlgebra (ZMod q) G) ^ (q - 1) * U := hBpowU (q - 1)
      _ = U := by rw [hTpowAlg, one_mul]
  have hBq : B ^ q = ∑ t ∈ T, AddMonoidAlgebra.single (q • t) (1 : ZMod q) := by
    dsimp [B]; rw [sum_pow_char]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [AddMonoidAlgebra.single_pow, one_pow]
  let c : G → ℕ := fun g ↦ ((Ω ×ˢ T).filter fun p ↦ p.1 + q • p.2 = g).card
  have hcoeff : ∀ g : G, (c g : ZMod q) = 1 := fun g ↦ by
    have hmul : A * B ^ q = ∑ p ∈ Ω ×ˢ T,
        AddMonoidAlgebra.single (p.1 + q • p.2) (1 : ZMod q) := by
      rw [hBq]; dsimp [A]; rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul]
      rw [← Finset.sum_product']
    have heq := congrArg (fun f : AddMonoidAlgebra (ZMod q) G ↦ f.coeff g) (hmul.symm.trans hABq)
    have hlhs : (∑ p ∈ Ω ×ˢ T, AddMonoidAlgebra.single (p.1 + q • p.2) (1 : ZMod q)).coeff g =
        (c g : ZMod q) := by
      simp only [c, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
    have hrhs : U.coeff g = (1 : ZMod q) := by
      simp [U, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact hlhs.symm.trans (heq.trans hrhs)
  have hc_pos : ∀ g : G, 1 ≤ c g := fun g ↦ by
    by_contra h0
    have h1 := hcoeff g
    rw [show c g = 0 by omega, Nat.cast_zero] at h1
    exact zero_ne_one h1
  have hsum_c : ∑ g : G, c g = ∑ _g : G, 1 := by
    have hcard : ∑ g : G, c g = (Ω ×ˢ T).card := by
      simpa [c] using Finset.sum_card_fiberwise_eq_card_filter (s := Ω ×ˢ T)
        (t := Finset.univ) (g := fun p : G × G ↦ p.1 + q • p.2)
    rw [hcard, Finset.card_product, h.card_mul_card]; simp
  have hc_one : ∀ g : G, c g = 1 := fun g ↦
    ((Finset.sum_eq_sum_iff_of_le fun x _ ↦ hc_pos x).mp hsum_c.symm g (Finset.mem_univ g)).symm
  rw [isTilingPair_iff_existsUnique]
  intro g
  have hc1 := hc_one g
  simp only [c, Finset.card_eq_one, Finset.eq_singleton_iff_unique_mem, Finset.mem_filter,
    Finset.mem_product] at hc1
  rcases hc1 with ⟨⟨a, t⟩, ⟨⟨ha, ht⟩, hsum⟩, huniq⟩
  refine ⟨(a, q • t), ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_image_of_mem _ ht⟩, hsum⟩, ?_⟩
  rintro ⟨a', u'⟩ ⟨hau', hsum'⟩
  rcases Finset.mem_product.mp hau' with ⟨ha', hu'⟩
  rcases Finset.mem_image.mp hu' with ⟨t', ht', rfl⟩
  rcases Prod.ext_iff.mp (huniq (a', t') ⟨⟨ha', ht'⟩, hsum'⟩) with ⟨rfl, rfl⟩
  rfl

/-- Natural-number dilation step for `\label{lemma-replace}` by strong induction. -/
theorem isTilingPair_image_nsmul {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {Ω T : Finset G} (h : IsTilingPair Ω T) {m : ℕ} (hm : m.Coprime T.card) :
    IsTilingPair Ω (T.image fun t ↦ m • t) := by
  cases nonempty_fintype G
  induction m using Nat.strong_induction_on generalizing T with
  | _ m ih =>
      rcases m with _ | m
      · have hT1 : T.card = 1 := (Nat.coprime_zero_left T.card).mp hm
        rcases Finset.card_eq_one.mp hT1 with ⟨t₀, rfl⟩
        have hΩ : Ω = Finset.univ := by
          have hc := h.card_mul_card
          rw [Finset.card_singleton, mul_one] at hc
          exact Finset.eq_univ_of_card Ω hc
        have himg : ({t₀} : Finset G).image (fun t ↦ 0 • t) = {0} := by simp
        rw [hΩ, himg, isTilingPair_iff]
        simpa using AddSubgroup.isComplement_univ_singleton (G := G) (g := 0)
      · rcases eq_or_lt_of_le (Nat.succ_le_succ (Nat.zero_le m)) with hm1 | hm2
        · rw [show m + 1 = 1 from hm1.symm]; simpa using h
        · let q := (m + 1).minFac
          have hq : q.Prime := Nat.minFac_prime (by omega)
          have hqdvd : q ∣ m + 1 := Nat.minFac_dvd (m + 1)
          let m' := (m + 1) / q
          have hm'_lt : m' < m + 1 := Nat.div_lt_self (by omega) hq.one_lt
          have hmul : m' * q = m + 1 := Nat.div_mul_cancel hqdvd
          have hm'_cop : m'.Coprime T.card := hm.coprime_dvd_left ⟨q, hmul.symm⟩
          have hq_cop : q.Coprime T.card := hm.coprime_dvd_left hqdvd
          have hT' : IsTilingPair Ω (T.image fun t ↦ m' • t) := ih m' hm'_lt h hm'_cop
          have hcard' : (T.image fun t ↦ m' • t).card = T.card :=
            Nat.eq_of_mul_eq_mul_left h.nonempty_left.card_pos
              (hT'.card_mul_card.trans h.card_mul_card.symm)
          have hq_ndvd : ¬ q ∣ (T.image fun t ↦ m' • t).card :=
            hcard' ▸ hq.coprime_iff_not_dvd.mp hq_cop
          have hstep := isTilingPair_image_nsmul_prime hT' hq hq_ndvd
          have himg : (T.image fun t ↦ m' • t).image (fun t ↦ q • t) =
              T.image (fun t ↦ (m + 1) • t) := by
            rw [Finset.image_image]
            exact Finset.image_congr fun t _ ↦ by dsimp; rw [← mul_nsmul', mul_comm, hmul]
          rwa [himg] at hstep

/-- Replacement lemma (`\label{lemma-replace}`, Szabó–Sands Theorem 3.17):
if `IsTilingPair Ω T` and `IsCoprime k (T.card : ℤ)`, then `IsTilingPair Ω (T.image (k • ·))`. -/
theorem isTilingPair_image_zsmul {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {Ω T : Finset G} (h : IsTilingPair Ω T) {k : ℤ} (hk : IsCoprime k (T.card : ℤ)) :
    IsTilingPair Ω (T.image fun t ↦ k • t) := by
  by_cases hk0 : 0 ≤ k
  · have hnat : k.toNat.Coprime T.card := by
      rw [← Int.natAbs_natCast k.toNat, ← Int.natAbs_natCast T.card,
        ← Int.isCoprime_iff_nat_coprime, Int.toNat_of_nonneg hk0]
      exact hk
    have himg : T.image (fun t ↦ k • t) = T.image (fun t ↦ k.toNat • t) :=
      Finset.image_congr fun t _ ↦ by rw [← natCast_zsmul, Int.toNat_of_nonneg hk0]
    rw [himg]
    exact isTilingPair_image_nsmul h hnat
  · have hkneg : 0 ≤ -k := by omega
    have hnat : (-k).toNat.Coprime T.card := by
      rw [← Int.natAbs_natCast (-k).toNat, ← Int.natAbs_natCast T.card,
        ← Int.isCoprime_iff_nat_coprime, Int.toNat_of_nonneg hkneg]
      exact hk.neg_left
    have hneg := isTilingPair_image_neg (isTilingPair_image_nsmul h hnat)
    have himg : (T.image fun t ↦ (-k).toNat • t).image (fun t ↦ -t) =
        T.image (fun t ↦ k • t) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun t _ ↦ by
        dsimp; rw [← natCast_zsmul, Int.toNat_of_nonneg hkneg, neg_smul, neg_neg]
    rwa [himg] at hneg

/-- Multiplication by `k : ℤ` coprime to `T.card` is injective on `T` for any tiling pair
`IsTilingPair Ω T`. -/
theorem injOn_zsmul_of_isTilingPair {G : Type*} [AddCommGroup G] [Finite G]
    {Ω T : Finset G} (h : IsTilingPair Ω T) {k : ℤ} (hk : IsCoprime k (T.card : ℤ)) :
    Set.InjOn (fun t : G ↦ k • t) T := by
  classical
  cases nonempty_fintype G
  have hkT := isTilingPair_image_zsmul h hk
  have hcard : (T.image fun t : G ↦ k • t).card = T.card :=
    Nat.eq_of_mul_eq_mul_left h.nonempty_left.card_pos
      (hkT.card_mul_card.trans h.card_mul_card.symm)
  exact Finset.card_image_iff.mp hcard

/-- Cardinality of `T.image (k • ·)` equals `T.card` when `IsTilingPair Ω T` and
`IsCoprime k (T.card : ℤ)`. -/
theorem card_image_zsmul_of_isTilingPair {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] {Ω T : Finset G} (h : IsTilingPair Ω T) {k : ℤ}
    (hk : IsCoprime k (T.card : ℤ)) :
    (T.image fun t : G ↦ k • t).card = T.card :=
  Finset.card_image_of_injOn (injOn_zsmul_of_isTilingPair h hk)

/-- Specialization of `isTilingPair_image_zsmul` to `ZMod M`. -/
theorem isTilingPair_zmod_image_mul {M : ℕ} [NeZero M] {Ω T : Finset (ZMod M)}
    (h : IsTilingPair Ω T) {k : ℤ} (hk : IsCoprime k (T.card : ℤ)) :
    IsTilingPair Ω (T.image fun t ↦ (k : ZMod M) * t) := by
  simpa [zsmul_eq_mul] using isTilingPair_image_zsmul h hk

/-- Specialization of `isTilingPair_image_zsmul` to `ZMod M₁ × ZMod M₂`. -/
theorem isTilingPair_prod_image_zsmul {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {Ω T : Finset (ZMod M₁ × ZMod M₂)} (h : IsTilingPair Ω T) {k : ℤ}
    (hk : IsCoprime k (T.card : ℤ)) :
    IsTilingPair Ω (T.image fun t ↦ ((k : ZMod M₁) * t.1, (k : ZMod M₂) * t.2)) := by
  have himg : (T.image fun t : ZMod M₁ × ZMod M₂ ↦ k • t) =
      T.image fun t ↦ ((k : ZMod M₁) * t.1, (k : ZMod M₂) * t.2) :=
    Finset.image_congr fun t _ ↦ by ext <;> simp [zsmul_eq_mul]
  rw [← himg]
  exact isTilingPair_image_zsmul h hk

/-- Specialization of `isTilingPair_image_zsmul` to `zpUnitSmul p n r` on
`ZMod (p ^ n) × ZMod p`. -/
theorem isTilingPair_image_zpUnitSmul {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {Ω T : Finset (ZMod (p ^ n) × ZMod p)} (h : IsTilingPair Ω T)
    (r : (ZMod (p ^ n))ˣ) :
    IsTilingPair Ω (T.image (zpUnitSmul p n r)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hT_dvd : T.card ∣ p ^ (n + 1) := by
    have hc := h.card_mul_card
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_succ] at hc
    exact ⟨Ω.card, by linarith⟩
  have hcop_pn : ((r : ZMod (p ^ n)).val).Coprime (p ^ n) := ZMod.val_coe_unit_coprime r
  have hcop_p : ((r : ZMod (p ^ n)).val).Coprime p :=
    hcop_pn.coprime_dvd_right (dvd_pow_self p (by omega))
  have hcop_T : ((r : ZMod (p ^ n)).val).Coprime T.card :=
    (hcop_p.pow_right (n + 1)).coprime_dvd_right hT_dvd
  have hres := isTilingPair_image_nsmul h hcop_T
  have himg : T.image (fun t ↦ (r : ZMod (p ^ n)).val • t) = T.image (zpUnitSmul p n r) :=
    Finset.image_congr fun t _ ↦ by ext <;> simp [zpUnitSmul_apply, nsmul_eq_mul]
  rwa [← himg]

end ReplacementLemma

end Papers.arxiv_2411_02696
