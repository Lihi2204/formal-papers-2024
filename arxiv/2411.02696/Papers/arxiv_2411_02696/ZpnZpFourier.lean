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

public import Papers.arxiv_2411_02696.PHomogeneous
public import Papers.arxiv_2411_02696.Preliminaries

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fourier Zeros and Equidistribution in $\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$

This module formalizes Section 4.1 and the preliminary Fourier-analytic lemmas of Section 4.2 of
Fan–Kadir–Li (2024), `arXiv:2411.02696v1`:
* `zpSim_equivalence`, `zpSim_normal_form`: unit-scaling equivalence $\sim$ on
  $\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$ and its orbit normal forms (with the
  slips at `p-homogenous1105arxiv.tex:872` corrected to `(0, 1)` and `(p^i, c)` for `i < n`).
* `prodZeroSet_equidistribution_tfae` (`\label{52}`, Shi [S19] Lemma 3.1): TFAE characterization
  of $\mathbf{d} \in \mathcal{Z}_A$ via unit scaling and plane equidistribution modulo $p^{n-1}$.
* `pow_card_dvd_card_of_prodZeroSet` (`\label{lem-3.2}`, Zhang [Z2022] Lemma 3.2) and
  `pow_card_prodBranchSet_dvd_card`: divisibility $p^s \mid |A|$ and $p^{|\mathcal{I}_A|} \mid |A|$.
* `card_prodBranchSet_eq_sub_one_or_self`: $|\mathcal{I}_\Omega| \in \{t - 1, t\}$ for a tile
  $\Omega$ of size $p^t$.
* `card_le_card_of_sub_mem_prodZeroSet`: character-orthogonality bound $|\Lambda| \le |T|$.
* `zero_one_mem_prodZeroSet_of_forall_notMem`, `gammaCandidates_nonempty`,
  `gammaOmega_mem_gammaCandidates`: well-definedness of $\gamma_\Omega$.
* `notMem_prodZeroSet_right_of_lt_gammaOmega`,
  `mem_prodZeroSet_of_lt_gammaOmega`: exclusion from $\mathcal{Z}_T$ and membership in
  $\mathcal{Z}_\Omega$ for $(p^i, b)$ with $i \in \mathcal{I}_\Omega$ and $i < \gamma_\Omega$.
-/

public section

namespace Papers.arxiv_2411_02696

open Polynomial
open scoped BigOperators

section EquivalenceClasses

private lemma zmod_val_cast_one {p n : ℕ} (hn : 1 ≤ n) :
    ((1 : ZMod (p ^ n)).val : ZMod p) = 1 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [zero_pow (by omega)]; rfl
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hp0)) with rfl | hp1
    · exact Subsingleton.elim _ _
    · have : Fact (1 < p ^ n) := ⟨one_lt_pow₀ hp1 (by omega)⟩
      rw [ZMod.val_one, Nat.cast_one]

private lemma zmod_zero_units_cast {m : ℕ} (hm : m = 0) (a b : (ZMod m)ˣ) :
    (((a * b : (ZMod m)ˣ) : ZMod m).val : ZMod 0) =
      ((a : ZMod m).val : ZMod 0) * ((b : ZMod m).val : ZMod 0) := by
  subst hm
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> rfl

private lemma zmod_val_cast_mul {p n : ℕ} (hn : 1 ≤ n) (a b : (ZMod (p ^ n))ˣ) :
    (((a * b : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)).val : ZMod p) =
      ((a : ZMod (p ^ n)).val : ZMod p) * ((b : ZMod (p ^ n)).val : ZMod p) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact zmod_zero_units_cast (zero_pow (by omega)) a b
  · have : NeZero (p ^ n) := ⟨pow_ne_zero n hp0⟩
    have hdvd : p ∣ p ^ n := dvd_pow_self p (by omega)
    rw [Units.val_mul, ZMod.natCast_val_eq_castHom hdvd, ZMod.natCast_val_eq_castHom hdvd,
      ZMod.natCast_val_eq_castHom hdvd, map_mul]

/-- Scaling by `1 : (ZMod (p ^ n))ˣ` fixes every element when `1 ≤ n`. -/
theorem zpUnitSmul_one {p n : ℕ} (hn : 1 ≤ n) (d : ZMod (p ^ n) × ZMod p) :
    zpUnitSmul p n 1 d = d := by
  ext <;> simp [zpUnitSmul_apply, zmod_val_cast_one hn]

/-- `zpUnitSmul` respects unit multiplication in `(ZMod (p ^ n))ˣ` when `1 ≤ n`. -/
theorem zpUnitSmul_mul {p n : ℕ} (hn : 1 ≤ n) (r₁ r₂ : (ZMod (p ^ n))ˣ)
    (d : ZMod (p ^ n) × ZMod p) :
    zpUnitSmul p n (r₁ * r₂) d = zpUnitSmul p n r₁ (zpUnitSmul p n r₂ d) := by
  ext
  · simp [zpUnitSmul_apply, mul_assoc]
  · simp only [zpUnitSmul_apply, zmod_val_cast_mul hn r₁ r₂, mul_assoc]

/-- `zpSim p n` is an equivalence relation on `ZMod (p ^ n) × ZMod p` whenever `1 ≤ n`. -/
theorem zpSim_equivalence {p n : ℕ} (hn : 1 ≤ n) : Equivalence (zpSim p n) where
  refl d := zpSim_iff.mpr ⟨1, (zpUnitSmul_one hn d).symm⟩
  symm h := by
    rcases zpSim_iff.mp h with ⟨r, hr⟩
    exact zpSim_iff.mpr ⟨r⁻¹, by rw [hr, ← zpUnitSmul_mul hn, inv_mul_cancel, zpUnitSmul_one hn]⟩
  trans h₁ h₂ := by
    rcases zpSim_iff.mp h₁ with ⟨r₁, hr₁⟩; rcases zpSim_iff.mp h₂ with ⟨r₂, hr₂⟩
    exact zpSim_iff.mpr ⟨r₁ * r₂, by rw [hr₁, hr₂, zpUnitSmul_mul hn]⟩

private lemma prime_pow_factorization_decompose {p n m : ℕ} (hp : p.Prime)
    (hm_pos : 0 < m) (hm_lt : m < p ^ n) :
    ∃ i < n, ∃ k : ℕ, k.Coprime p ∧ m = k * p ^ i := by
  let i := m.factorization p
  have hpi : p ^ i ∣ m := Nat.ordProj_dvd m p
  have hi_lt : i < n := by
    by_contra hle
    exact absurd (Nat.le_of_dvd hm_pos ((pow_dvd_pow p (not_lt.mp hle)).trans hpi))
      (not_le.mpr hm_lt)
  refine ⟨i, hi_lt, m / p ^ i, ?_, (Nat.div_mul_cancel hpi).symm⟩
  refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
  have hpi1 : p ^ (i + 1) ∣ m := by
    rw [pow_succ]; exact (Nat.mul_dvd_mul_left _ hdvd).trans (Nat.mul_div_cancel' hpi).dvd
  exact absurd ((hp.pow_dvd_iff_le_factorization hm_pos.ne').mp hpi1) (Nat.not_succ_le_self i)

private lemma unit_of_zmod_p_ne_zero {p n : ℕ} [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) {c : ZMod p} (hc : c ≠ 0) :
    ∃ r : (ZMod (p ^ n))ˣ, ((r : ZMod (p ^ n)).val : ZMod p) = c := by
  have hc_pos : 0 < c.val := Nat.pos_of_ne_zero fun h ↦
    hc (by rw [← ZMod.natCast_zmod_val c, h, Nat.cast_zero])
  have hcop : c.val.Coprime (p ^ n) :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      absurd (Nat.le_of_dvd hc_pos hdvd) (ZMod.val_lt c).not_ge).symm.pow_right n
  refine ⟨ZMod.unitOfCoprime c.val hcop, ?_⟩
  rw [ZMod.coe_unitOfCoprime,
    ZMod.val_natCast_of_lt ((ZMod.val_lt c).trans_le (le_self_pow₀ hp.one_lt.le (by omega))),
    ZMod.natCast_zmod_val]

/-- Orbit normal forms under `zpSim p n` for `p` prime and `1 ≤ n`: every element of
`ZMod (p ^ n) × ZMod p` is either `0`, equivalent to `(0, 1)`, or equivalent to `(p ^ i, c)` for
some `i < n` and `c : ZMod p`. -/
theorem zpSim_normal_form {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (u : ZMod (p ^ n) × ZMod p) :
    u = 0 ∨ zpSim p n u (0, 1) ∨
      ∃ i < n, ∃ c : ZMod p, zpSim p n u (((p ^ i : ℕ) : ZMod (p ^ n)), c) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  rcases eq_or_ne u.1 0 with hu1 | hu1
  · rcases eq_or_ne u.2 0 with hu2 | hu2
    · exact Or.inl (Prod.ext hu1 hu2)
    · right; left
      obtain ⟨r, hr⟩ := unit_of_zmod_p_ne_zero hp hn hu2
      exact zpSim_iff.mpr ⟨r, Prod.ext (by simp [zpUnitSmul_apply, hu1])
        (by rw [zpUnitSmul_apply, mul_one, hr])⟩
  · right; right
    have hu1_pos : 0 < u.1.val := Nat.pos_of_ne_zero fun h ↦
      hu1 (by rw [← ZMod.natCast_zmod_val u.1, h, Nat.cast_zero])
    obtain ⟨i, hi_lt, k, hk_cop, hk_eq⟩ :=
      prime_pow_factorization_decompose hp hu1_pos (ZMod.val_lt u.1)
    let r : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime k (hk_cop.pow_right n)
    have hr_ne : ((r : ZMod (p ^ n)).val : ZMod p) ≠ 0 := by
      rw [ZMod.natCast_val_eq_castHom (dvd_pow_self p (by omega)), ZMod.coe_unitOfCoprime,
        map_natCast]
      intro h0
      exact hp.not_dvd_one (hk_cop ▸ dvd_gcd ((ZMod.natCast_eq_zero_iff k p).mp h0) dvd_rfl)
    refine ⟨i, hi_lt, ((r : ZMod (p ^ n)).val : ZMod p)⁻¹ * u.2, zpSim_iff.mpr ⟨r, Prod.ext ?_ ?_⟩⟩
    · simp only [zpUnitSmul_apply, r, ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ← hk_eq,
        ZMod.natCast_zmod_val]
    · rw [zpUnitSmul_apply, ← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]

end EquivalenceClasses

section Equidistribution

private lemma zmodAddEquiv_apply_eq_cexp {M : ℕ} [NeZero M] (a b : ZMod M) :
    AddChar.zmodAddEquiv a b =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (M : ℂ)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b,
    ← Int.cast_natCast a.val, ← Int.cast_natCast b.val, AddChar.zmodAddEquiv_apply]
  change ((AddChar.zmod M ((a.val : ℤ) : ZMod M) ((b.val : ℤ) : ZMod M) : Circle) : ℂ) = _
  rw [AddChar.zmod_intCast, Circle.coe_exp]; congr 1; push_cast; ring

private lemma cexp_mul_nat_eq_primRootExp_pow (m k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) = primRootExp m ^ k := by
  rw [primRootExp_def, ← Complex.exp_nat_mul]; congr 1; ring

private lemma cexp_nat_eq_primRootExp_pow_val (m : ℕ) [NeZero m] (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) =
      primRootExp m ^ (k : ZMod m).val := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hk_decomp : (k : ℂ) = ((k : ZMod m).val : ℂ) + (m : ℂ) * ((k / m : ℕ) : ℂ) := by
    have hnat : k = k % m + m * (k / m) := (Nat.mod_add_div k m).symm
    rw [ZMod.val_natCast (n := m) k]; exact_mod_cast hnat
  rw [hk_decomp, mul_add, add_div, Complex.exp_add, cexp_mul_nat_eq_primRootExp_pow,
    show 2 * Real.pi * Complex.I * ((m : ℂ) * ((k / m : ℕ) : ℂ)) / (m : ℂ) =
      (((k / m : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      simp only [Int.cast_natCast]; field_simp [hm_ne],
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma prodChar_zp_eq_primRootExp {p n : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hn : 1 ≤ n) (d x : ZMod (p ^ n) × ZMod p) :
    prodChar (p ^ n) p d x = primRootExp (p ^ n) ^ (zpInnerProd p n x d).val := by
  rw [prodChar_apply, zmodAddEquiv_apply_eq_cexp, zmodAddEquiv_apply_eq_cexp]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpn_mul : ((p ^ n : ℕ) : ℂ) = ((p ^ (n - 1) : ℕ) : ℂ) * (p : ℂ) := by
    exact_mod_cast (by rw [← pow_succ, Nat.sub_add_cancel hn] : p ^ n = p ^ (n - 1) * p)
  have hp1_ne : ((p ^ (n - 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero (n - 1) (NeZero.ne p))
  have hdiv : 2 * Real.pi * Complex.I * ((d.2.val * x.2.val : ℕ) : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * ((p ^ (n - 1) * x.2.val * d.2.val : ℕ) : ℂ) /
        ((p ^ n : ℕ) : ℂ) := by
    rw [hpn_mul]; push_cast; field_simp [hp_ne, hp1_ne]
  rw [hdiv, ← Complex.exp_add, ← add_div, ← mul_add, ← Nat.cast_add,
    cexp_nat_eq_primRootExp_pow_val (p ^ n)]
  congr 2; rw [zpInnerProd_apply]; push_cast; simp only [ZMod.natCast_zmod_val]; ring

private lemma indicatorFourier_prod_eq_aeval_maskPoly {p n : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hn : 1 ≤ n) (A : Finset (ZMod (p ^ n) × ZMod p)) (d : ZMod (p ^ n) × ZMod p) :
    indicatorFourier A (prodChar (p ^ n) p d) =
      Polynomial.aeval (primRootExp (p ^ n))
        (ZMod.maskPoly fun t : ZMod (p ^ n) ↦ ((A ∩ zpPlane p n d t).card : ℤ)) := by
  classical
  rw [indicatorFourier_def, ZMod.maskPoly_def, map_sum]; simp only [aeval_monomial, eq_intCast]
  have hterm : ∀ t : ZMod (p ^ n),
      (((A ∩ zpPlane p n d t).card : ℤ) : ℂ) * primRootExp (p ^ n) ^ t.val =
        ∑ x ∈ A with zpInnerProd p n x d = t,
          primRootExp (p ^ n) ^ (zpInnerProd p n x d).val := fun t ↦ by
    have hfilt : A ∩ zpPlane p n d t = A.filter fun x ↦ zpInnerProd p n x d = t := by
      ext x; simp [Finset.mem_inter, Finset.mem_filter, mem_zpPlane_iff]
    rw [hfilt, Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]]
    simp [Finset.sum_const, nsmul_eq_mul]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun x _ ↦ prodChar_zp_eq_primRootExp hn d x

/-- Lemma `\label{52}` (Shi [S19] Lemma 3.1): for prime `p`, `1 ≤ n`, `A ⊆ ZMod (p ^ n) × ZMod p`,
and `d`, vanishing of `indicatorFourier A` at `d`, vanishing on the `zpSim` orbit of `d`, and
equidistribution of `A` on `zpPlane p n d t` modulo `p ^ (n - 1)` are equivalent. -/
theorem prodZeroSet_equidistribution_tfae {p n : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) (A : Finset (ZMod (p ^ n) × ZMod p))
    (d : ZMod (p ^ n) × ZMod p) :
    List.TFAE [
      d ∈ prodZeroSet A,
      ∀ r : (ZMod (p ^ n))ˣ, zpUnitSmul p n r d ∈ prodZeroSet A,
      ∀ t t' : ZMod (p ^ n), t.val % p ^ (n - 1) = t'.val % p ^ (n - 1) →
        (A ∩ zpPlane p n d t).card = (A ∩ zpPlane p n d t').card
    ] := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun hd r ↦ (prodZeroSet_zpUnitSmul_iff hn r d).mpr hd, fun h ↦ ?_⟩
    have h1 := h 1; rwa [zpUnitSmul_one hn] at h1
  tfae_have 1 ↔ 3 := by
    let w : ZMod (p ^ n) → ℤ := fun t ↦ ((A ∩ zpPlane p n d t).card : ℤ)
    have hζ : IsPrimitiveRoot (primRootExp (p ^ n)) (p ^ n) := by
      rw [primRootExp_def]; exact Complex.isPrimitiveRoot_exp (p ^ n) (NeZero.ne (p ^ n))
    have hdvd_iff : d ∈ prodZeroSet A ↔
        ∀ x : ZMod (p ^ n), (p : ℤ) * w x = ∑ a ∈ ZMod.plane p (n - 1) x, w a := by
      rw [mem_prodZeroSet_iff, indicatorFourier_prod_eq_aeval_maskPoly hn A d,
        hζ.aeval_eq_zero_iff_cyclotomic_int_dvd (NeZero.ne (p ^ n)),
        ZMod.cyclotomic_prime_pow_dvd_maskPoly_iff hp hn dvd_rfl w]
      refine forall_congr' fun x ↦ ?_
      have hplane_self : ZMod.plane p n x = {x} := by
        ext z; simp only [ZMod.mem_plane_iff, Finset.mem_singleton]
        exact ⟨fun ⟨y, hy⟩ ↦ by simpa [ZMod.natCast_self] using hy, fun hz ↦ ⟨0, by simp [hz]⟩⟩
      rw [hplane_self, Finset.sum_singleton]
    rw [hdvd_iff]
    have hdvd_pn : p ^ (n - 1) ∣ p ^ n := pow_dvd_pow p (Nat.sub_le n 1)
    constructor
    · intro h t t' hmod
      have hplane_eq : ZMod.plane p (n - 1) t = ZMod.plane p (n - 1) t' := by
        rw [ZMod.plane_def]
        exact (ZMod.grid_eq_of_mem hdvd_pn ((ZMod.mem_grid_iff_mod_eq hdvd_pn).mpr hmod.symm)).symm
      have heq : (p : ℤ) * w t = (p : ℤ) * w t' := by rw [h t, h t', hplane_eq]
      exact Int.ofNat.inj (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) heq)
    · intro h x
      have hconst : ∀ a ∈ ZMod.plane p (n - 1) x, w a = w x := fun a ha ↦ by
        rw [ZMod.plane_def, ZMod.mem_grid_iff_mod_eq hdvd_pn] at ha
        exact congrArg Nat.cast (h a x ha)
      have hdiv_p : p ^ n / p ^ (n - 1) = p := by
        rw [show p ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
        exact Nat.mul_div_right _ (pow_pos hp.pos _)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        ZMod.card_plane hdvd_pn x, hdiv_p]
  tfae_finish

end Equidistribution

section DivisibilityAndBranchCard

/-- Lemma `\label{lem-3.2}` (Zhang [Z2022] Lemma 3.2): if `(p ^ (i 0), a)` (when `0 < s`) and
`(p ^ (i k), 0)` (for `k.val ≠ 0`) belong to `prodZeroSet A` for a strictly increasing sequence
`i : Fin s → ℕ` below `n`, then `p ^ s ∣ A.card`. -/
theorem pow_card_dvd_card_of_prodZeroSet {p n : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) (A : Finset (ZMod (p ^ n) × ZMod p))
    (s : ℕ) (i : Fin s → ℕ) (hmono : StrictMono i) (hlt : ∀ k, i k < n) (a : ZMod p)
    (hs : ∀ h0 : 0 < s, (((p ^ i ⟨0, h0⟩ : ℕ) : ZMod (p ^ n)), a) ∈ prodZeroSet A)
    (hrest : ∀ k : Fin s, k.val ≠ 0 →
      (((p ^ i k : ℕ) : ZMod (p ^ n)), (0 : ZMod p)) ∈ prodZeroSet A) :
    p ^ s ∣ A.card := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | h0; · simp
  let i₀ : ℕ := i ⟨0, h0⟩
  let f : ZMod (p ^ n) × ZMod p → ZMod (p ^ n) := tiltMap p n i₀ a
  let w : ZMod (p ^ n) → ℤ := fun x ↦ ((A.filter fun z ↦ f z = x).card : ℤ)
  let S : Finset ℕ := Finset.univ.image fun k : Fin s ↦ n - i k
  have hS_sub : S ⊆ Finset.Icc 1 n := by
    intro α hα; rcases Finset.mem_image.mp hα with ⟨k, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt (hlt k), Nat.sub_le n (i k)⟩
  have hS_card : S.card = s := by
    have hinj : Function.Injective fun k : Fin s ↦ n - i k := fun k₁ k₂ heq ↦ by
      dsimp only at heq; have h1 := hlt k₁; have h2 := hlt k₂
      exact hmono.injective (by omega)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsum_w : ∑ x : ZMod (p ^ n), w x = (A.card : ℤ) := by
    have hnat := Finset.sum_card_fiberwise_eq_card_filter (s := A)
      (t := (Finset.univ : Finset (ZMod (p ^ n)))) (g := f)
    dsimp only [w]; simpa using congrArg (Nat.cast : ℕ → ℤ) hnat
  have hdvd_cyc : ∀ α ∈ S, Polynomial.cyclotomic (p ^ α) ℤ ∣ ZMod.maskPoly w := by
    intro α hα; rcases Finset.mem_image.mp hα with ⟨k, _, rfl⟩
    have hζ₀ : IsPrimitiveRoot (primRootExp (p ^ n)) (p ^ n) := by
      rw [primRootExp_def]; exact Complex.isPrimitiveRoot_exp (p ^ n) (NeZero.ne (p ^ n))
    have hζ := hζ₀.pow (pow_pos hp.pos n)
      (by rw [← pow_add, Nat.add_sub_cancel' (hlt k).le] : p ^ n = p ^ i k * p ^ (n - i k))
    rw [← hζ.aeval_eq_zero_iff_cyclotomic_int_dvd (pow_ne_zero _ hp.ne_zero),
      ZMod.maskPoly_def, map_sum]; simp only [aeval_monomial, eq_intCast]
    have hterm : ∀ x : ZMod (p ^ n),
        (w x : ℂ) * (primRootExp (p ^ n) ^ p ^ i k) ^ x.val =
          ∑ z ∈ A with f z = x, primRootExp (p ^ n) ^ (p ^ i k * (f z).val) := fun x ↦ by
      rw [← pow_mul, Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]]
      dsimp only [w]; rw [Finset.sum_const, nsmul_eq_mul, Int.cast_natCast]
    simp_rw [hterm]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
    have hpow_eq : ∀ z : ZMod (p ^ n) × ZMod p,
        primRootExp (p ^ n) ^ (p ^ i k * (f z).val) =
          primRootExp (p ^ n) ^ (((p ^ i k : ℕ) : ZMod (p ^ n)) * f z).val := fun z ↦ by
      rw [← cexp_mul_nat_eq_primRootExp_pow, cexp_nat_eq_primRootExp_pow_val (p ^ n)]
      push_cast; rw [ZMod.natCast_zmod_val]
    simp_rw [hpow_eq]
    by_cases hk0 : k.val = 0
    · have hi_eq : i k = i₀ := congrArg i (Fin.ext hk0)
      have hinner : ∀ z : ZMod (p ^ n) × ZMod p,
          ((p ^ i k : ℕ) : ZMod (p ^ n)) * f z =
            zpInnerProd p n z (((p ^ i₀ : ℕ) : ZMod (p ^ n)), a) := fun z ↦ by
        simp only [f, tiltMap_apply, hi_eq, zpInnerProd_apply, mul_add]
        have hexp : i₀ + (n - i₀ - 1) = n - 1 := by have := hlt ⟨0, h0⟩; omega
        have hp_mul : ((p ^ i₀ : ℕ) : ZMod (p ^ n)) * ((a.val : ZMod (p ^ n)) *
            (z.2.val : ZMod (p ^ n)) * ((p ^ (n - i₀ - 1) : ℕ) : ZMod (p ^ n))) =
            ((p ^ (n - 1) * z.2.val * a.val : ℕ) : ZMod (p ^ n)) := by
          push_cast; rw [mul_assoc, mul_left_comm ((p : ZMod (p ^ n)) ^ i₀),
            mul_left_comm ((p : ZMod (p ^ n)) ^ i₀), ← pow_add, hexp]; ring
        rw [hp_mul, mul_comm z.1]
      simp_rw [hinner, ← prodChar_zp_eq_primRootExp hn]
      simpa [mem_prodZeroSet_iff, indicatorFourier_def] using hs h0
    · have hi_gt : i₀ < i k := hmono (Nat.pos_of_ne_zero hk0)
      have hinner : ∀ z : ZMod (p ^ n) × ZMod p,
          ((p ^ i k : ℕ) : ZMod (p ^ n)) * f z =
            zpInnerProd p n z (((p ^ i k : ℕ) : ZMod (p ^ n)), (0 : ZMod p)) := fun z ↦ by
        simp only [f, tiltMap_apply, zpInnerProd_apply, mul_add, ZMod.val_zero, mul_zero,
          Nat.cast_zero, add_zero]
        have hi0_lt : i₀ < n := hlt ⟨0, h0⟩
        have hp_zero : ((p ^ i k : ℕ) : ZMod (p ^ n)) *
            ((p ^ (n - i₀ - 1) : ℕ) : ZMod (p ^ n)) = 0 := by
          rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p (by omega)
        rw [mul_comm z.1, mul_left_comm ((p ^ i k : ℕ) : ZMod (p ^ n)), mul_assoc, hp_zero,
          mul_zero, mul_zero, add_zero]
      simp_rw [hinner, ← prodChar_zp_eq_primRootExp hn]
      simpa [mem_prodZeroSet_iff, indicatorFourier_def] using hrest k hk0
  have hdvdZ := pow_card_dvd_sum_of_cyclotomic_dvd hp w hS_sub hdvd_cyc
  rw [hS_card, hsum_w] at hdvdZ; exact_mod_cast hdvdZ

/-- Corollary of `pow_card_dvd_card_of_prodZeroSet`: `p ^ (prodBranchSet p n p A).card ∣ A.card`.
-/
theorem pow_card_prodBranchSet_dvd_card {p n : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) (A : Finset (ZMod (p ^ n) × ZMod p)) :
    p ^ (prodBranchSet p n p A).card ∣ A.card := by
  let I := prodBranchSet p n p A
  let e := I.orderIsoOfFin rfl
  exact pow_card_dvd_card_of_prodZeroSet hp hn A I.card (fun k ↦ (e k).1)
    (fun _ _ hlt ↦ e.strictMono hlt) (fun k ↦ (mem_prodBranchSet_iff.mp (e k).2).1) 0
    (fun h0 ↦ (mem_prodBranchSet_iff.mp (e ⟨0, h0⟩).2).2)
    (fun k _ ↦ (mem_prodBranchSet_iff.mp (e k).2).2)

private lemma pow_pair_ne_zero {p n j : ℕ}
    (hp : p.Prime) (hj : j < n) (b : ZMod p) :
    (((p ^ j : ℕ) : ZMod (p ^ n)), b) ≠ 0 := by
  intro h0; have hfst := congrArg Prod.fst h0
  rw [Prod.fst_zero, ZMod.natCast_eq_zero_iff] at hfst
  exact absurd (Nat.le_of_dvd (pow_pos hp.pos j) hfst) (Nat.pow_lt_pow_right hp.one_lt hj).not_ge

private lemma card_complement_of_isTilingPair {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (htn : t ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t) :
    T.card = p ^ (n + 1 - t) := by
  have hmul := hTil.card_mul_card
  rw [hcard, Fintype.card_prod, ZMod.card, ZMod.card, ← pow_succ] at hmul
  have hpow : p ^ t * p ^ (n + 1 - t) = p ^ t * T.card := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega), hmul]
  exact (mul_left_cancel₀ (pow_ne_zero t hp.ne_zero) hpow).symm

/-- For a tiling pair `(Ω, T)` in `ZMod (p ^ n) × ZMod p` with `Ω.card = p ^ t` (`1 ≤ t ≤ n`),
`prodBranchSet p n p Ω` has cardinality `t - 1` or `t`. -/
theorem card_prodBranchSet_eq_sub_one_or_self {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    (prodBranchSet p n p Ω).card = t - 1 ∨ (prodBranchSet p n p Ω).card = t := by
  have hT_card := card_complement_of_isTilingPair hp htn hTil hcard
  have hΩ_le : (prodBranchSet p n p Ω).card ≤ t := by
    have hdvd := pow_card_prodBranchSet_dvd_card hp hn Ω
    rw [hcard] at hdvd; exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have hT_le : (prodBranchSet p n p T).card ≤ n + 1 - t := by
    have hdvd := pow_card_prodBranchSet_dvd_card hp hn T
    rw [hT_card] at hdvd; exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have hsub : Finset.range n ⊆ prodBranchSet p n p Ω ∪ prodBranchSet p n p T := by
    intro i hi; have hi_lt : i < n := Finset.mem_range.mp hi
    rcases hTil.mem_prodZeroSet_or_mem_prodZeroSet (pow_pair_ne_zero hp hi_lt 0) with hΩ | hT
    · exact Finset.mem_union_left _ (mem_prodBranchSet_iff.mpr ⟨hi_lt, hΩ⟩)
    · exact Finset.mem_union_right _ (mem_prodBranchSet_iff.mpr ⟨hi_lt, hT⟩)
  have hsum_ge : n ≤ (prodBranchSet p n p Ω).card + (prodBranchSet p n p T).card := by
    calc n = (Finset.range n).card := (Finset.card_range n).symm
      _ ≤ (prodBranchSet p n p Ω ∪ prodBranchSet p n p T).card := Finset.card_le_card hsub
      _ ≤ (prodBranchSet p n p Ω).card + (prodBranchSet p n p T).card :=
          Finset.card_union_le _ _
  omega

end DivisibilityAndBranchCard

section OrthogonalityBound

private lemma prodChar_sub_apply {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (x y t : ZMod M₁ × ZMod M₂) :
    prodChar M₁ M₂ x t * star (prodChar M₁ M₂ y t) = prodChar M₁ M₂ (x - y) t := by
  have hneg : prodChar M₁ M₂ (-y) t = star (prodChar M₁ M₂ y t) := by
    have h0 := DFunLike.congr_fun ((prodCharAddEquiv M₁ M₂).map_neg y) t
    simp only [prodCharAddEquiv_apply, AddChar.neg_apply] at h0
    rw [h0, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]
  rw [← hneg, sub_eq_add_neg]
  have hadd := DFunLike.congr_fun ((prodCharAddEquiv M₁ M₂).map_add x (-y)) t
  simpa [prodCharAddEquiv_apply, AddChar.add_apply] using hadd.symm

/-- Orthogonality cardinality bound: if `T` is nonempty and every nonzero difference of elements
in `Λ` lies in `prodZeroSet T`, then `Λ.card ≤ T.card`. -/
theorem card_le_card_of_sub_mem_prodZeroSet {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {T Λ : Finset (ZMod M₁ × ZMod M₂)} (hT : T.Nonempty)
    (hsub : ∀ x₁ ∈ Λ, ∀ x₂ ∈ Λ, x₁ ≠ x₂ → x₁ - x₂ ∈ prodZeroSet T) :
    Λ.card ≤ T.card := by
  have hli : LinearIndependent ℂ (fun x : Λ ↦ fun t : T ↦ prodChar M₁ M₂ x.1 t.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x₀
    have hsum_inner : ∑ t : T, (∑ x : Λ, c x * prodChar M₁ M₂ x.1 t.1) *
        star (prodChar M₁ M₂ x₀.1 t.1) = 0 := Finset.sum_eq_zero fun t _ ↦ by
      have ht := congrFun hc t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
      rw [ht, zero_mul]
    have hswap : ∑ t : T, (∑ x : Λ, c x * prodChar M₁ M₂ x.1 t.1) *
          star (prodChar M₁ M₂ x₀.1 t.1) =
        ∑ x : Λ, c x * ∑ t : T, prodChar M₁ M₂ (x.1 - x₀.1) t.1 := by
      simp_rw [Finset.sum_mul, mul_assoc, prodChar_sub_apply]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hswap, Finset.sum_eq_single x₀] at hsum_inner
    · have h0 : ∑ t : T, prodChar M₁ M₂ (x₀.1 - x₀.1) t.1 = (T.card : ℂ) := by
        simp [sub_self, prodChar_zero]
      rw [h0, mul_eq_zero] at hsum_inner
      exact hsum_inner.resolve_right (Nat.cast_ne_zero.mpr hT.card_pos.ne')
    · intro x _ hxne
      have hzero := hsub x.1 x.2 x₀.1 x₀.2 (fun h ↦ hxne (Subtype.ext h))
      rw [mem_prodZeroSet_iff, indicatorFourier_def] at hzero
      have hcoe : ∑ t : T, prodChar M₁ M₂ (x.1 - x₀.1) t.1 =
          ∑ t ∈ T, prodChar M₁ M₂ (x.1 - x₀.1) t := by
        simpa using Finset.sum_coe_sort T (fun t ↦ prodChar M₁ M₂ (x.1 - x₀.1) t)
      rw [hcoe, hzero, mul_zero]
    · intro hx0; exact absurd (Finset.mem_univ x₀) hx0
  have hle := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hle; simpa only [Fintype.card_coe] using hle

end OrthogonalityBound

section MinimalOffBranchIndex

private lemma sum_pow_inj_on_sub_range {p n : ℕ} [NeZero p] {S : Finset ℕ}
    (hS : S ⊆ Finset.range n) {s₁ s₂ : S → Fin p}
    (heq : ∑ k : S, ((s₁ k : ℕ) : ZMod (p ^ n)) * ((p ^ (k : ℕ) : ℕ) : ZMod (p ^ n)) =
      ∑ k : S, ((s₂ k : ℕ) : ZMod (p ^ n)) * ((p ^ (k : ℕ) : ℕ) : ZMod (p ^ n))) :
    s₁ = s₂ := by
  let t₁ : Fin n → Fin p := fun m ↦ if hm : (m : ℕ) ∈ S then s₁ ⟨m, hm⟩ else 0
  let t₂ : Fin n → Fin p := fun m ↦ if hm : (m : ℕ) ∈ S then s₂ ⟨m, hm⟩ else 0
  have hof : ∀ (s : S → Fin p) (t : Fin n → Fin p),
      (∀ m : Fin n, t m = if hm : (m : ℕ) ∈ S then s ⟨m, hm⟩ else 0) →
      ofDigitSeq p n t =
        ∑ k : S, ((s k : ℕ) : ZMod (p ^ n)) * ((p ^ (k : ℕ) : ℕ) : ZMod (p ^ n)) := by
    intro s t ht
    rw [ofDigitSeq_apply, Nat.cast_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin n ↦ (m : ℕ) ∈ S)]
    have hzero : ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ (m : ℕ) ∉ S),
        (((t m : ℕ) * p ^ (m : ℕ) : ℕ) : ZMod (p ^ n)) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [ht m]; split_ifs with h'
        · exact absurd h' (Finset.mem_filter.mp hm).2
        · simp
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun m hm ↦ ⟨m.1, (Finset.mem_filter.mp hm).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hm ↦ Fin.ext (congrArg Subtype.val hm))
      (fun k _ ↦ ⟨⟨k.1, Finset.mem_range.mp (hS k.2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
      (fun m hm ↦ by
        rw [ht m]; split_ifs with h'
        · push_cast; rfl
        · exact absurd (Finset.mem_filter.mp hm).2 h')
  have ht_eq : t₁ = t₂ := by
    have hof_eq : ofDigitSeq p n t₁ = ofDigitSeq p n t₂ := by
      rw [hof s₁ t₁ (fun _ ↦ rfl), hof s₂ t₂ (fun _ ↦ rfl), heq]
    simpa only [toDigitSeq_ofDigitSeq] using congrArg (toDigitSeq p n) hof_eq
  ext k; have hm := congrArg Fin.val (congrFun ht_eq ⟨k.1, Finset.mem_range.mp (hS k.2)⟩)
  simpa only [t₁, t₂, k.2, ↓reduceDIte] using hm

private lemma exists_zpUnitSmul_eq_sum_sub {p n : ℕ} [NeZero (p ^ n)]
    (hp : p.Prime) (hn : 1 ≤ n) {S : Finset ℕ} {s₁ s₂ : S → Fin p} (hne : s₁ ≠ s₂) :
    ∃ (l : ℕ) (hl : l ∈ S) (r : (ZMod (p ^ n))ˣ), s₁ ⟨l, hl⟩ ≠ s₂ ⟨l, hl⟩ ∧
      (∀ k : S, k.1 < l → s₁ k = s₂ k) ∧
      (∑ k : S, ((s₁ k : ℕ) : ZMod (p ^ n)) * ((p ^ (k : ℕ) : ℕ) : ZMod (p ^ n))) -
        (∑ k : S, ((s₂ k : ℕ) : ZMod (p ^ n)) * ((p ^ (k : ℕ) : ℕ) : ZMod (p ^ n))) =
        (r : ZMod (p ^ n)) * ((p ^ l : ℕ) : ZMod (p ^ n)) ∧
      ((r : ZMod (p ^ n)).val : ZMod p) =
        ((s₁ ⟨l, hl⟩ : ℕ) : ZMod p) - ((s₂ ⟨l, hl⟩ : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let D : Finset ℕ := S.filter fun j ↦ ∃ hj : j ∈ S, s₁ ⟨j, hj⟩ ≠ s₂ ⟨j, hj⟩
  have hD_ne : D.Nonempty := by
    by_contra hemp; apply hne; ext k; by_contra hkf
    exact hemp ⟨k.1, Finset.mem_filter.mpr ⟨k.2, k.2, fun h ↦ hkf (congrArg Fin.val h)⟩⟩
  let l := D.min' hD_ne
  rcases Finset.mem_filter.mp (Finset.min'_mem D hD_ne) with ⟨hlS, _, hl_ne⟩
  have hmin : ∀ k : S, k.1 < l → s₁ k = s₂ k := fun k hkl ↦ by
    by_contra hk_ne
    exact absurd (Finset.min'_le D k.1 (Finset.mem_filter.mpr ⟨k.2, k.2, hk_ne⟩)) (not_le.mpr hkl)
  let c : S → ℤ := fun k ↦ (s₁ k : ℤ) - (s₂ k : ℤ)
  let K : ZMod (p ^ n) := ∑ k ∈ Finset.univ.filter (fun k : S ↦ l ≤ k.1),
    (c k : ZMod (p ^ n)) * ((p ^ (k.1 - l) : ℕ) : ZMod (p ^ n))
  have hK_mod :
      (K.val : ZMod p) = ((s₁ ⟨l, hlS⟩ : ℕ) : ZMod p) - ((s₂ ⟨l, hlS⟩ : ℕ) : ZMod p) := by
    have hdvd : p ∣ p ^ n := dvd_pow_self p (by omega)
    rw [ZMod.natCast_val_eq_castHom hdvd, map_sum]
    have hsplit : Finset.univ.filter (fun k : S ↦ l ≤ k.1) =
        insert ⟨l, hlS⟩ (Finset.univ.filter (fun k : S ↦ l < k.1)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; rcases eq_or_lt_of_le h with heq | hlt
        · exact Or.inl (Subtype.ext heq.symm)
        · exact Or.inr hlt
      · intro h; rcases h with rfl | hlt
        · exact le_rfl
        · exact hlt.le
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest_zero : ∑ k ∈ Finset.univ.filter (fun k : S ↦ l < k.1),
        ZMod.castHom hdvd (ZMod p)
          ((c k : ZMod (p ^ n)) * ((p ^ (k.1 - l) : ℕ) : ZMod (p ^ n))) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkl : l < k.1 := (Finset.mem_filter.mp hk).2
        rw [map_mul, map_natCast, Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega), mul_zero]
    rw [hrest_zero, add_zero, map_mul, map_intCast, map_natCast, Nat.sub_self, pow_zero,
      Nat.cast_one, mul_one]; simp [c]
  have hK_ne : (K.val : ZMod p) ≠ 0 := by
    rw [hK_mod, sub_ne_zero]; intro heq; have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (s₁ ⟨l, hlS⟩).isLt,
      ZMod.val_natCast_of_lt (s₂ ⟨l, hlS⟩).isLt] at hv; exact hl_ne (Fin.ext hv)
  let r : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime K.val
    ((hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hK_ne ((ZMod.natCast_eq_zero_iff K.val p).mpr hdvd)).symm.pow_right n)
  refine ⟨l, hlS, r, hl_ne, hmin, ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    have hdiff : ∑ k : S,
        (((s₁ k : ℕ) : ZMod (p ^ n)) * ((p ^ (k : ℕ) : ℕ) : ZMod (p ^ n)) -
          ((s₂ k : ℕ) : ZMod (p ^ n)) * ((p ^ (k : ℕ) : ℕ) : ZMod (p ^ n))) =
        ∑ k ∈ Finset.univ.filter (fun k : S ↦ l ≤ k.1),
          (c k : ZMod (p ^ n)) * ((p ^ (k.1 : ℕ) : ℕ) : ZMod (p ^ n)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkl : l ≤ k.1
      · simp only [c, hkl, ↓reduceIte, Int.cast_sub, Int.cast_natCast, sub_mul]
      · simp [hkl, hmin k (not_le.mp hkl)]
    rw [hdiff, show (r : ZMod (p ^ n)) = K by simp [r, ZMod.coe_unitOfCoprime], Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [mul_assoc, ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (Finset.mem_filter.mp hk).2]
  · rw [← hK_mod, ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]

private lemma zmod_cast_val_sub_ne_zero {p n : ℕ}
    {a b : Fin p} (hab : a ≠ b) (r : (ZMod (p ^ n))ˣ)
    (hcast : ((r : ZMod (p ^ n)).val : ZMod p) = ((a : ℕ) : ZMod p) - ((b : ℕ) : ZMod p)) :
    ((r : ZMod (p ^ n)).val : ZMod p) ≠ 0 := by
  rw [hcast, sub_ne_zero]; intro h0; have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv; exact hab (Fin.ext hv)

private lemma not_card_image_eq_pow_succ_le_complement {p n t : ℕ}
    [NeZero (p ^ n)] [NeZero p] {α : Type*} [Fintype α]
    (hp : p.Prime) (htn : t ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t)
    (hα : Fintype.card α = p ^ (n + 1 - t + 1))
    (f : α → ZMod (p ^ n) × ZMod p) (hinj : Function.Injective f)
    (hsub : ∀ x₁ ∈ Finset.univ.image f, ∀ x₂ ∈ Finset.univ.image f,
      x₁ ≠ x₂ → x₁ - x₂ ∈ prodZeroSet T) :
    False := by
  have hle := card_le_card_of_sub_mem_prodZeroSet hTil.nonempty_right hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hα,
    card_complement_of_isTilingPair hp htn hTil hcard] at hle
  have hpow := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle; omega

private lemma card_sdiff_prodBranchSet {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    {Ω : Finset (ZMod (p ^ n) × ZMod p)} (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hI : (prodBranchSet p n p Ω).card = t - 1) :
    (Finset.range n \ prodBranchSet p n p Ω).card = n + 1 - t := by
  have hsub : prodBranchSet p n p Ω ⊆ Finset.range n := fun k hk ↦
    Finset.mem_range.mpr (mem_prodBranchSet_iff.mp hk).1
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hI]; omega

private lemma notMem_prodZeroSet_right_of_lt_gammaOmega_aux {p n : ℕ} [NeZero (p ^ n)] [NeZero p]
    {Ω : Finset (ZMod (p ^ n) × ZMod p)} (j : ℕ)
    (hj : j ∈ Finset.range n \ prodBranchSet p n p Ω) (hjg : j < gammaOmega p n Ω)
    (b : ZMod p) :
    (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∉ prodZeroSet Ω := by
  rcases Finset.mem_sdiff.mp hj with ⟨hj_range, hj_notI⟩
  rcases eq_or_ne b 0 with rfl | hb0
  · exact fun hm ↦ hj_notI (mem_prodBranchSet_iff.mpr ⟨Finset.mem_range.mp hj_range, hm⟩)
  · exact fun hm ↦ absurd (gammaOmega_le (mem_gammaCandidates_iff.mpr
      ⟨(Finset.mem_range.mp hj_range).le, hj_notI, b, hb0, hm⟩)) (not_le.mpr hjg)

/-- Lemma `\label{lem-min}`: if `(Ω, T)` is a tiling pair in `ZMod (p ^ n) × ZMod p`,
`Ω.card = p ^ t` (`1 ≤ t ≤ n`), `(prodBranchSet p n p Ω).card = t - 1`, and no `(p ^ i, b)`
with `i ∈ Finset.range n \ prodBranchSet p n p Ω` and `b ≠ 0` lies in `prodZeroSet Ω`, then
`(0, 1) ∈ prodZeroSet Ω`. -/
theorem zero_one_mem_prodZeroSet_of_forall_notMem {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hI : (prodBranchSet p n p Ω).card = t - 1)
    (hnot : ∀ i ∈ Finset.range n \ prodBranchSet p n p Ω,
      ∀ b : ZMod p, b ≠ 0 → (((p ^ i : ℕ) : ZMod (p ^ n)), b) ∉ prodZeroSet Ω) :
    ((0 : ZMod (p ^ n)), (1 : ZMod p)) ∈ prodZeroSet Ω := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra h01_not
  have h01_T : ((0 : ZMod (p ^ n)), (1 : ZMod p)) ∈ prodZeroSet T :=
    (hTil.mem_prodZeroSet_or_mem_prodZeroSet fun h0 ↦
      zero_ne_one (congrArg Prod.snd h0).symm).resolve_left h01_not
  let J := Finset.range n \ prodBranchSet p n p Ω
  have hJ_sub : J ⊆ Finset.range n := Finset.sdiff_subset
  have hJ_T : ∀ j ∈ J, ∀ b : ZMod p, (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet T := by
    intro j hj b; have hj_lt : j < n := Finset.mem_range.mp (hJ_sub hj)
    have hnotΩ : (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∉ prodZeroSet Ω := by
      rcases eq_or_ne b 0 with rfl | hb0
      · exact fun hm ↦ (Finset.mem_sdiff.mp hj).2 (mem_prodBranchSet_iff.mpr ⟨hj_lt, hm⟩)
      · exact hnot j hj b hb0
    exact (hTil.mem_prodZeroSet_or_mem_prodZeroSet (pow_pair_ne_zero hp hj_lt b)).resolve_left hnotΩ
  let φ : (J → Fin p) × Fin p → ZMod (p ^ n) × ZMod p := fun q ↦
    (∑ j : J, ((q.1 j : ℕ) : ZMod (p ^ n)) * ((p ^ (j : ℕ) : ℕ) : ZMod (p ^ n)), (q.2 : ZMod p))
  have hφ_inj : Function.Injective φ := by
    rintro ⟨s₁, sn₁⟩ ⟨s₂, sn₂⟩ heq
    have hs := sum_pow_inj_on_sub_range hJ_sub (congrArg Prod.fst heq)
    have hsn := congrArg ZMod.val (congrArg Prod.snd heq)
    simp only [φ, ZMod.val_natCast_of_lt sn₁.isLt, ZMod.val_natCast_of_lt sn₂.isLt] at hsn
    exact Prod.ext hs (Fin.ext hsn)
  have hcard_dom : Fintype.card ((J → Fin p) × Fin p) = p ^ (n + 1 - t + 1) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      card_sdiff_prodBranchSet ht1 htn hI, ← pow_succ]
  refine not_card_image_eq_pow_succ_le_complement hp htn hTil hcard hcard_dom φ hφ_inj ?_
  intro x₁ hx₁ x₂ hx₂ hne
  rcases Finset.mem_image.mp hx₁ with ⟨⟨s₁, sn₁⟩, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨⟨s₂, sn₂⟩, _, rfl⟩
  by_cases hs_eq : s₁ = s₂
  · subst hs_eq
    have hc : (sn₁ : ZMod p) - (sn₂ : ZMod p) ≠ 0 := by
      intro h0; have hv := congrArg ZMod.val (sub_eq_zero.mp h0)
      rw [ZMod.val_natCast_of_lt sn₁.isLt, ZMod.val_natCast_of_lt sn₂.isLt] at hv
      exact hne (by rw [Fin.ext hv])
    obtain ⟨r, hr⟩ := unit_of_zmod_p_ne_zero hp hn hc
    have hsmul : φ (s₁, sn₁) - φ (s₁, sn₂) =
        zpUnitSmul p n r ((0 : ZMod (p ^ n)), (1 : ZMod p)) := by
      ext
      · simp [φ, zpUnitSmul_apply]
      · rw [Prod.snd_sub]; dsimp only [φ]; rw [zpUnitSmul_apply, mul_one, hr]
    rw [hsmul]; exact (prodZeroSet_zpUnitSmul_iff hn r _).mpr h01_T
  · obtain ⟨l, hlJ, r, hl_ne, _, hfst, hr_cast⟩ := exists_zpUnitSmul_eq_sum_sub hp hn hs_eq
    have hr_ne := zmod_cast_val_sub_ne_zero hl_ne r hr_cast
    let b' : ZMod p := ((r : ZMod (p ^ n)).val : ZMod p)⁻¹ * ((sn₁ : ZMod p) - (sn₂ : ZMod p))
    have hsmul : φ (s₁, sn₁) - φ (s₂, sn₂) =
        zpUnitSmul p n r (((p ^ l : ℕ) : ZMod (p ^ n)), b') := by
      ext
      · simpa [φ, zpUnitSmul_apply] using hfst
      · rw [Prod.snd_sub]; dsimp only [φ]; rw [zpUnitSmul_apply]; dsimp only [b']
        rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
    rw [hsmul]; exact (prodZeroSet_zpUnitSmul_iff hn r _).mpr (hJ_T l hlJ b')

/-- Corollary of `zero_one_mem_prodZeroSet_of_forall_notMem`: `gammaCandidates p n Ω` is
nonempty when `Ω` tiles with `T`, `Ω.card = p ^ t` (`1 ≤ t ≤ n`), and
`(prodBranchSet p n p Ω).card = t - 1`. -/
theorem gammaCandidates_nonempty {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hI : (prodBranchSet p n p Ω).card = t - 1) :
    (gammaCandidates p n Ω).Nonempty := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hex : ∃ j ∈ Finset.range n \ prodBranchSet p n p Ω,
      ∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω
  · rcases hex with ⟨j, hj, b, hb, hmem⟩
    rcases Finset.mem_sdiff.mp hj with ⟨hj_range, hj_notI⟩
    exact ⟨j, mem_gammaCandidates_iff.mpr
      ⟨(Finset.mem_range.mp hj_range).le, hj_notI, b, hb, hmem⟩⟩
  · push Not at hex
    have h01 := zero_one_mem_prodZeroSet_of_forall_notMem hp hn hTil hcard ht1 htn hI hex
    refine ⟨n, mem_gammaCandidates_iff.mpr ⟨le_rfl, ?_, 1, one_ne_zero, ?_⟩⟩
    · exact fun hnI ↦ (Nat.lt_irrefl n) (mem_prodBranchSet_iff.mp hnI).1
    · simpa [ZMod.natCast_self] using h01

/-- Corollary: `gammaOmega p n Ω ∈ gammaCandidates p n Ω` under the hypotheses of
`gammaCandidates_nonempty`. -/
theorem gammaOmega_mem_gammaCandidates {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hI : (prodBranchSet p n p Ω).card = t - 1) :
    gammaOmega p n Ω ∈ gammaCandidates p n Ω :=
  gammaOmega_mem (gammaCandidates_nonempty hp hn hTil hcard ht1 htn hI)

/-- Lemma `\label{lem-min2}`: if `(Ω, T)` is a tiling pair in `ZMod (p ^ n) × ZMod p` with
`Ω.card = p ^ t` (`1 ≤ t ≤ n`) and `(prodBranchSet p n p Ω).card = t - 1`, then for every
`i ∈ prodBranchSet p n p Ω` with `i < gammaOmega p n Ω` and every `b : ZMod p`,
`(((p ^ i : ℕ) : ZMod (p ^ n)), b) ∉ prodZeroSet T`. -/
theorem notMem_prodZeroSet_right_of_lt_gammaOmega {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hI : (prodBranchSet p n p Ω).card = t - 1) {i : ℕ}
    (hi : i ∈ prodBranchSet p n p Ω) (hig : i < gammaOmega p n Ω) (b : ZMod p) :
    (((p ^ i : ℕ) : ZMod (p ^ n)), b) ∉ prodZeroSet T := by
  have : Fact p.Prime := ⟨hp⟩
  intro hi_T
  let J := Finset.range n \ prodBranchSet p n p Ω
  let S := insert i J
  have hi_lt : i < n := (mem_prodBranchSet_iff.mp hi).1
  have hiJ : i ∉ J := fun h ↦ (Finset.mem_sdiff.mp h).2 hi
  have hS_sub : S ⊆ Finset.range n := Finset.insert_subset (Finset.mem_range.mpr hi_lt)
    Finset.sdiff_subset
  have hiS : i ∈ S := Finset.mem_insert_self i J
  have hJ_lt_T : ∀ j ∈ J, j < gammaOmega p n Ω →
      ∀ b' : ZMod p, (((p ^ j : ℕ) : ZMod (p ^ n)), b') ∈ prodZeroSet T := fun j hj hjg b' ↦
    (hTil.mem_prodZeroSet_or_mem_prodZeroSet
      (pow_pair_ne_zero hp (Finset.mem_range.mp (Finset.sdiff_subset hj)) b')).resolve_left
      (notMem_prodZeroSet_right_of_lt_gammaOmega_aux j hj hjg b')
  have hJ_zero_T : ∀ j ∈ J, (((p ^ j : ℕ) : ZMod (p ^ n)), (0 : ZMod p)) ∈ prodZeroSet T := by
    intro j hj; rcases Finset.mem_sdiff.mp hj with ⟨hj_range, hj_notI⟩
    have hj_lt : j < n := Finset.mem_range.mp hj_range
    exact (hTil.mem_prodZeroSet_or_mem_prodZeroSet (pow_pair_ne_zero hp hj_lt 0)).resolve_left
      fun hm ↦ hj_notI (mem_prodBranchSet_iff.mpr ⟨hj_lt, hm⟩)
  let ψ : (S → Fin p) → ZMod (p ^ n) × ZMod p := fun s ↦
    (∑ k : S, ((s k : ℕ) : ZMod (p ^ n)) * ((p ^ (k : ℕ) : ℕ) : ZMod (p ^ n)),
      (s ⟨i, hiS⟩ : ZMod p) * b)
  have hψ_inj : Function.Injective ψ := fun s₁ s₂ heq ↦
    sum_pow_inj_on_sub_range hS_sub (congrArg Prod.fst heq)
  have hcard_dom : Fintype.card (S → Fin p) = p ^ (n + 1 - t + 1) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      Finset.card_insert_of_notMem hiJ, card_sdiff_prodBranchSet ht1 htn hI]
  refine not_card_image_eq_pow_succ_le_complement hp htn hTil hcard hcard_dom ψ hψ_inj ?_
  intro x₁ hx₁ x₂ hx₂ hne
  rcases Finset.mem_image.mp hx₁ with ⟨s₁, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨s₂, _, rfl⟩
  have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (by rw [h])
  obtain ⟨l, hlS, r, hl_ne, hmin, hfst, hr_cast⟩ := exists_zpUnitSmul_eq_sum_sub hp hn hs_ne
  have hr_ne := zmod_cast_val_sub_ne_zero hl_ne r hr_cast
  rcases lt_trichotomy l i with hli | hli | hil
  · have hlJ : l ∈ J := (Finset.mem_insert.mp hlS).resolve_left hli.ne
    let b' : ZMod p := ((r : ZMod (p ^ n)).val : ZMod p)⁻¹ *
      ((((s₁ ⟨i, hiS⟩ : ℕ) : ZMod p) - ((s₂ ⟨i, hiS⟩ : ℕ) : ZMod p)) * b)
    have hsmul : ψ s₁ - ψ s₂ = zpUnitSmul p n r (((p ^ l : ℕ) : ZMod (p ^ n)), b') := by
      ext
      · rw [Prod.fst_sub]; dsimp only [ψ]; rw [zpUnitSmul_apply]; exact hfst
      · rw [Prod.snd_sub]; dsimp only [ψ]; rw [zpUnitSmul_apply]; dsimp only [b']
        rw [← sub_mul, ← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
    rw [hsmul]; exact (prodZeroSet_zpUnitSmul_iff hn r _).mpr (hJ_lt_T l hlJ (hli.trans hig) b')
  · have hsub_i : (⟨l, hlS⟩ : S) = ⟨i, hiS⟩ := Subtype.ext hli
    have hsmul : ψ s₁ - ψ s₂ = zpUnitSmul p n r (((p ^ l : ℕ) : ZMod (p ^ n)), b) := by
      ext
      · rw [Prod.fst_sub]; dsimp only [ψ]; rw [zpUnitSmul_apply]; exact hfst
      · rw [Prod.snd_sub]; dsimp only [ψ]; rw [zpUnitSmul_apply, hr_cast, hsub_i, sub_mul]
    rw [hsmul, hli]; exact (prodZeroSet_zpUnitSmul_iff hn r _).mpr hi_T
  · have hlJ : l ∈ J := (Finset.mem_insert.mp hlS).resolve_left hil.ne'
    have heq_i : s₁ ⟨i, hiS⟩ = s₂ ⟨i, hiS⟩ := hmin ⟨i, hiS⟩ hil
    have hsmul : ψ s₁ - ψ s₂ =
        zpUnitSmul p n r (((p ^ l : ℕ) : ZMod (p ^ n)), (0 : ZMod p)) := by
      ext
      · rw [Prod.fst_sub]; dsimp only [ψ]; rw [zpUnitSmul_apply]; exact hfst
      · simp [ψ, zpUnitSmul_apply, heq_i]
    rw [hsmul]; exact (prodZeroSet_zpUnitSmul_iff hn r _).mpr (hJ_zero_T l hlJ)

/-- Corollary of `notMem_prodZeroSet_right_of_lt_gammaOmega`: under the same hypotheses,
`(((p ^ i : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω` for all `b : ZMod p`. -/
theorem mem_prodZeroSet_of_lt_gammaOmega {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hI : (prodBranchSet p n p Ω).card = t - 1) {i : ℕ}
    (hi : i ∈ prodBranchSet p n p Ω) (hig : i < gammaOmega p n Ω) (b : ZMod p) :
    (((p ^ i : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω :=
  (hTil.mem_prodZeroSet_or_mem_prodZeroSet
    (pow_pair_ne_zero hp (mem_prodBranchSet_iff.mp hi).1 b)).resolve_right
    (notMem_prodZeroSet_right_of_lt_gammaOmega hp hn hTil hcard ht1 htn hI hi hig b)

end MinimalOffBranchIndex

end Papers.arxiv_2411_02696
