module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyễn Duy Tân,
   "On the gcd-graphs over polynomial rings", arXiv:2409.01929,
   https://arxiv.org/abs/2409.01929, DOI: https://doi.org/10.4153/s0008414x25101673. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Papers.arxiv_2409_01929.SymmetricAlgebra
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Ramanujan Sums over Polynomial Quotient Rings

This module formalizes Section 6.2 of Mináč, Nguyen, and Tân:

- `polyRamanujanSum` (Definition 6.11), character orthogonality (`sum_char_eq_zero_of_ne_one`,
  Lemma 6.14), `polyRamanujanSum_one_eq_moebius` (Proposition 6.15), and
  `polyRamanujanSum_eq_moebius_mul_totient` (Theorem 6.16), together with shared primitive-root
  and polynomial-division helpers (including `pow_zmod_add_prim`) used in `Spectrum`.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01929

open Polynomial

section CharacterSums

/-- Lemma 6.14 (`lem:sum_of_chars`): For a finite group `G` and a nontrivial character
`χ : G →* ℂˣ`, `∑ g : G, (χ g : ℂ) = 0`. -/
theorem sum_char_eq_zero_of_ne_one {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂˣ) (hχ : χ ≠ 1) : ∑ g : G, (χ g : ℂ) = 0 := by
  obtain ⟨h, hh⟩ : ∃ h : G, χ h ≠ 1 := by
    by_contra hall; push Not at hall; exact hχ (MonoidHom.ext hall)
  have hshift : (χ h : ℂ) * ∑ g : G, (χ g : ℂ) = ∑ g : G, (χ g : ℂ) := by
    rw [Finset.mul_sum]; exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by simp [map_mul]
  exact (mul_eq_zero.mp (show ((χ h : ℂ) - 1) * ∑ g : G, (χ g : ℂ) = 0 by
    linear_combination hshift)).resolve_left (sub_ne_zero.mpr fun h1 => hh (Units.ext h1))

/-- Additive version of Lemma 6.14: For a finite additive group `G` and nontrivial
`χ : AddChar G ℂ`, `∑ g : G, χ g = 0`. -/
theorem sum_addChar_eq_zero_of_ne_one {G : Type*} [AddGroup G] [Fintype G]
    (χ : AddChar G ℂ) (hχ : χ ≠ 1) : ∑ g : G, χ g = 0 := by
  obtain ⟨h, hh⟩ : ∃ h : G, χ h ≠ 1 := by
    by_contra hall; push Not at hall; exact hχ (by ext g; exact hall g)
  have hshift : χ h * ∑ g : G, χ g = ∑ g : G, χ g := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft h) _ _ fun g => (AddChar.map_add_eq_mul χ h g).symm
  exact (mul_eq_zero.mp (show (χ h - 1) * ∑ g : G, χ g = 0 by
    linear_combination hshift)).resolve_left (sub_ne_zero.mpr hh)

/-- Reducing the exponent of a primitive `n`-th root of unity modulo `n`. -/
lemma pow_mod_eq_pow_prim {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (k : ℕ) :
    ζ ^ (k % n) = ζ ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

/-- Multiplicativity of `x ↦ ζ ^ x.val` on `ZMod n` for a primitive `n`-th root of unity `ζ`. -/
lemma pow_zmod_add_prim {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (x y : ZMod n) : ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [← pow_add, ZMod.val_add, pow_mod_eq_pow_prim hζ]

end CharacterSums

section RamanujanSums

variable {K : Type*} [Field K]

/-- Definition 6.11 (`def:ramanujan_sum`): The Ramanujan sum `c_φ(g, f)` over `K[X]`, defined as
`∑_{a ∈ (PolyQuot f)ˣ} ζ ^ (Tr_{K/F_p}(φ(g * a))).val`. -/
noncomputable def polyRamanujanSum (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (ζ : ℂ) (f : K[X]) (φ : PolyQuot f →ₗ[K] K) (g : K[X]) : ℂ :=
  ∑ᶠ a : (PolyQuot f)ˣ, ζ ^ (Algebra.trace (ZMod p) K (φ (mkQ f g * (a : PolyQuot f)))).val

lemma polyRamanujanSum_eq_sum (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (ζ : ℂ) (f : K[X]) (φ : PolyQuot f →ₗ[K] K) (g : K[X]) [Fintype (PolyQuot f)ˣ] :
    polyRamanujanSum p ζ f φ g =
      ∑ a : (PolyQuot f)ˣ, ζ ^ (Algebra.trace (ZMod p) K (φ (mkQ f g * (a : PolyQuot f)))).val := by
  unfold polyRamanujanSum; exact finsum_eq_sum_of_fintype _

/-- Exact division identity `g * (f / g) = f` for a nonzero polynomial divisor `g ∣ f`. -/
lemma mul_div_eq_of_dvd {f g : K[X]} (hg : g ≠ 0) (hgf : g ∣ f) : g * (f / g) = f := by
  obtain ⟨q, rfl⟩ := hgf; rw [mul_div_cancel_left₀ q hg]

/-- The quotient `f / g` of two monic polynomials with `g ∣ f` is monic. -/
lemma monic_div_of_dvd {f g : K[X]} (hf : f.Monic) (hg : g.Monic) (hgf : g ∣ f) :
    (f / g).Monic := by
  have hlc : g.leadingCoeff * (f / g).leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, mul_div_eq_of_dvd hg.ne_zero hgf, hf.leadingCoeff]
  rwa [hg.leadingCoeff, one_mul] at hlc

private lemma crt_smul {f₁ f₂ : K[X]} (hcop : IsCoprime f₁ f₂) (c : K)
    (x : PolyQuot (f₁ * f₂)) : crtRingEquiv hcop (c • x) = c • crtRingEquiv hcop x := by
  obtain ⟨p, rfl⟩ := mkQ_surjective (f₁ * f₂) x
  have hsm : ∀ (h : K[X]), c • mkQ h p = mkQ h (c • p) := fun h => by
    rw [mkQ_def]; exact (map_smul (Ideal.Quotient.mkₐ K (Ideal.span ({h} : Set K[X]))) c p).symm
  rw [hsm, crtRingEquiv_mkQ, crtRingEquiv_mkQ, Prod.smul_mk, hsm, hsm]

private lemma crt_symm_smul {f₁ f₂ : K[X]} (hcop : IsCoprime f₁ f₂) (c : K)
    (y : PolyQuot f₁ × PolyQuot f₂) :
    (crtRingEquiv hcop).symm (c • y) = c • (crtRingEquiv hcop).symm y :=
  (crtRingEquiv hcop).injective (by simp [crt_smul])

private noncomputable def crtLeftFunctional {f₁ f₂ : K[X]} (hcop : IsCoprime f₁ f₂)
    (φ : PolyQuot (f₁ * f₂) →ₗ[K] K) : PolyQuot f₁ →ₗ[K] K where
  toFun x := φ ((crtRingEquiv hcop).symm (x, 0))
  map_add' x₁ x₂ := by
    rw [show (x₁ + x₂, (0 : PolyQuot f₂)) = (x₁, 0) + (x₂, 0) by simp, map_add, map_add]
  map_smul' c x := by
    rw [show (c • x, (0 : PolyQuot f₂)) = c • (x, 0) by simp, crt_symm_smul, map_smul]; rfl

private noncomputable def crtRightFunctional {f₁ f₂ : K[X]} (hcop : IsCoprime f₁ f₂)
    (φ : PolyQuot (f₁ * f₂) →ₗ[K] K) : PolyQuot f₂ →ₗ[K] K where
  toFun y := φ ((crtRingEquiv hcop).symm (0, y))
  map_add' y₁ y₂ := by
    rw [show ((0 : PolyQuot f₁), y₁ + y₂) = (0, y₁) + (0, y₂) by simp, map_add, map_add]
  map_smul' c y := by
    rw [show ((0 : PolyQuot f₁), c • y) = c • (0, y) by simp, crt_symm_smul, map_smul]; rfl

private lemma crtLeftFunctional_nonDegenerate {f₁ f₂ : K[X]} (hcop : IsCoprime f₁ f₂)
    {φ : PolyQuot (f₁ * f₂) →ₗ[K] K} (hφ : IsNonDegenerateLinearFunctional φ) :
    IsNonDegenerateLinearFunctional (crtLeftFunctional hcop φ) := by
  rw [isNonDegenerate_iff_forall_mul] at hφ ⊢; intro a ha
  have h0 : (crtRingEquiv hcop).symm (a, 0) = 0 := hφ _ fun w => by
    rw [show (crtRingEquiv hcop).symm (a, 0) * w =
      (crtRingEquiv hcop).symm (a * (crtRingEquiv hcop w).1, 0) from
        (crtRingEquiv hcop).injective (by simp [map_mul, Prod.ext_iff])]
    exact ha (crtRingEquiv hcop w).1
  simpa using congrArg (crtRingEquiv hcop) h0

private lemma crtRightFunctional_nonDegenerate {f₁ f₂ : K[X]} (hcop : IsCoprime f₁ f₂)
    {φ : PolyQuot (f₁ * f₂) →ₗ[K] K} (hφ : IsNonDegenerateLinearFunctional φ) :
    IsNonDegenerateLinearFunctional (crtRightFunctional hcop φ) := by
  rw [isNonDegenerate_iff_forall_mul] at hφ ⊢; intro b hb
  have h0 : (crtRingEquiv hcop).symm (0, b) = 0 := hφ _ fun w => by
    rw [show (crtRingEquiv hcop).symm (0, b) * w =
      (crtRingEquiv hcop).symm (0, b * (crtRingEquiv hcop w).2) from
        (crtRingEquiv hcop).injective (by simp [map_mul, Prod.ext_iff])]
    exact hb (crtRingEquiv hcop w).2
  simpa using congrArg (crtRingEquiv hcop) h0

private lemma polyRamanujanSum_one_mul [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    {f₁ f₂ : K[X]} (hf₁ : f₁.Monic) (hf₂ : f₂.Monic) (hcop : IsCoprime f₁ f₂)
    (φ : PolyQuot (f₁ * f₂) →ₗ[K] K) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    polyRamanujanSum p ζ (f₁ * f₂) φ 1 =
      polyRamanujanSum p ζ f₁ (crtLeftFunctional hcop φ) 1 *
        polyRamanujanSum p ζ f₂ (crtRightFunctional hcop φ) 1 := by
  have _ : Finite (PolyQuot f₁) := polyQuot_finite hf₁.ne_zero
  have _ : Finite (PolyQuot f₂) := polyQuot_finite hf₂.ne_zero
  have _ : Finite (PolyQuot (f₁ * f₂)) := polyQuot_finite (mul_ne_zero hf₁.ne_zero hf₂.ne_zero)
  let _ : Fintype (PolyQuot f₁)ˣ := Fintype.ofFinite _
  let _ : Fintype (PolyQuot f₂)ˣ := Fintype.ofFinite _
  let _ : Fintype (PolyQuot (f₁ * f₂))ˣ := Fintype.ofFinite _
  rw [polyRamanujanSum_eq_sum, polyRamanujanSum_eq_sum, polyRamanujanSum_eq_sum,
    Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  let eU : (PolyQuot (f₁ * f₂))ˣ ≃ (PolyQuot f₁)ˣ × (PolyQuot f₂)ˣ :=
    (Units.mapEquiv (crtRingEquiv hcop).toMulEquiv).toEquiv.trans MulEquiv.prodUnits.toEquiv
  refine Fintype.sum_equiv eU _ _ fun u => ?_
  have hu : (u : PolyQuot (f₁ * f₂)) =
      (crtRingEquiv hcop).symm (((eU u).1 : PolyQuot f₁), 0) +
        (crtRingEquiv hcop).symm (0, ((eU u).2 : PolyQuot f₂)) :=
    (crtRingEquiv hcop).injective <| by
      simp only [map_add, RingEquiv.apply_symm_apply]
      exact Prod.ext (by change (crtRingEquiv hcop u).1 = (crtRingEquiv hcop u).1 + 0; simp)
        (by change (crtRingEquiv hcop u).2 = 0 + (crtRingEquiv hcop u).2; simp)
  simp only [map_one, one_mul]; rw [hu, map_add, map_add, pow_zmod_add_prim hζ]; rfl

private lemma polyMoebius_mul_of_coprime {f₁ f₂ : K[X]} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hcop : IsCoprime f₁ f₂) : polyMoebius (f₁ * f₂) = polyMoebius f₁ * polyMoebius f₂ := by
  classical
  by_cases hsq : Squarefree (f₁ * f₂)
  · rw [polyMoebius_of_squarefree hsq,
      polyMoebius_of_squarefree (hsq.squarefree_of_dvd (dvd_mul_right f₁ f₂)),
      polyMoebius_of_squarefree (hsq.squarefree_of_dvd (dvd_mul_left f₂ f₁)), ← pow_add,
      polyOmega_def, polyOmega_def, polyOmega_def]
    congr 1; rw [UniqueFactorizationMonoid.normalizedFactors_mul hf₁ hf₂, Multiset.toFinset_add]
    refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun q hq1 hq2 => ?_)
    exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q
      (Multiset.mem_toFinset.mp hq1)).not_isUnit (hcop.isUnit_of_dvd'
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hq1))
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hq2)))
  · rw [polyMoebius_of_not_squarefree hsq]
    have hnot : ¬ Squarefree f₁ ∨ ¬ Squarefree f₂ := by
      by_contra hboth; push Not at hboth; apply hsq; intro d hd; by_contra hnu
      have hdne : d ≠ 0 := fun h0 => mul_ne_zero hf₁ hf₂ (by simpa [h0] using hd)
      obtain ⟨q, hqi, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hdne
      have hq2 : q * q ∣ f₁ * f₂ := dvd_trans (mul_dvd_mul hqd hqd) hd
      rcases hqi.prime.dvd_mul.mp (dvd_trans (dvd_mul_right q q) hq2) with h1 | h2
      · have hc := hqi.coprime_iff_not_dvd.mpr fun h => hqi.not_isUnit (hcop.isUnit_of_dvd' h1 h)
        exact hqi.not_isUnit (hboth.1 q ((hc.mul_left hc).dvd_of_dvd_mul_right hq2))
      · have hc := hqi.coprime_iff_not_dvd.mpr fun h => hqi.not_isUnit (hcop.isUnit_of_dvd' h h2)
        exact hqi.not_isUnit (hboth.2 q ((hc.mul_left hc).dvd_of_dvd_mul_left hq2))
    rcases hnot with h1 | h2
    · rw [polyMoebius_of_not_squarefree h1, zero_mul]
    · rw [polyMoebius_of_not_squarefree h2, mul_zero]

private lemma polyRamanujanSum_one_prime_pow [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    {P : K[X]} (hPm : P.Monic) (hPi : Irreducible P) (k : ℕ) (hk : 1 ≤ k)
    {φ : PolyQuot (P ^ k) →ₗ[K] K} (hφ : IsNonDegenerateLinearFunctional φ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    polyRamanujanSum p ζ (P ^ k) φ 1 = (polyMoebius (P ^ k) : ℂ) := by
  have hPk_mon : (P ^ k).Monic := hPm.pow k; have hPk_ne : P ^ k ≠ 0 := hPk_mon.ne_zero
  have _ : Finite (PolyQuot (P ^ k)) := polyQuot_finite hPk_ne
  let _ : Fintype (PolyQuot (P ^ k)) := Fintype.ofFinite _
  let _ : Fintype (PolyQuot (P ^ k))ˣ := Fintype.ofFinite _
  classical
  let χ : AddChar (PolyQuot (P ^ k)) ℂ := polyQuotAddChar p (P ^ k) φ ζ hζ 1
  have hχ_ne : χ ≠ 1 := fun h1 => by
    have h0 : (1 : PolyQuot (P ^ k)) = 0 := (polyQuotAddCharEquiv p hPk_mon hφ ζ hζ).injective <| by
      rw [polyQuotAddCharEquiv_apply, polyQuotAddCharEquiv_apply]
      change χ = _; rw [h1]; ext x; simp [polyQuotAddChar_apply]
    have hdvd : P ^ k ∣ 1 := by rw [← mkQ_eq_zero_iff, map_one]; exact h0
    exact hPi.not_isUnit (isUnit_of_dvd_one (dvd_trans (dvd_pow_self P (by omega)) hdvd))
  have hsum_all : ∑ x : PolyQuot (P ^ k), χ x = 0 := sum_addChar_eq_zero_of_ne_one χ hχ_ne
  rw [polyRamanujanSum_eq_sum]
  have hsplit : ∑ x : PolyQuot (P ^ k), χ x =
      (∑ u : (PolyQuot (P ^ k))ˣ, χ (u : PolyQuot (P ^ k))) +
        ∑ x ∈ Finset.univ.filter (fun x : PolyQuot (P ^ k) => ¬ IsUnit x), χ x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : PolyQuot (P ^ k) => IsUnit x)]
    congr 1; exact Finset.sum_bij (fun x hx => (Finset.mem_filter.mp hx).2.unit)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by simpa using congrArg Units.val h)
      (fun u _ => ⟨(u : PolyQuot (P ^ k)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩,
        by ext; simp⟩) (fun _ _ => by simp)
  rw [show ∑ u : (PolyQuot (P ^ k))ˣ,
      ζ ^ (Algebra.trace (ZMod p) K (φ (mkQ (P ^ k) 1 * (u : PolyQuot (P ^ k))))).val =
      ∑ u : (PolyQuot (P ^ k))ˣ, χ (u : PolyQuot (P ^ k)) from
      Finset.sum_congr rfl fun u _ => by simp [χ, polyQuotAddChar_apply],
    show ∑ u : (PolyQuot (P ^ k))ˣ, χ (u : PolyQuot (P ^ k)) =
      - ∑ x ∈ Finset.univ.filter (fun x : PolyQuot (P ^ k) => ¬ IsUnit x), χ x by
    linear_combination hsum_all - hsplit]
  have hdiv : P ^ (k - 1) ∣ P ^ k := pow_dvd_pow P (Nat.sub_le k 1)
  have hPk_eq : P ^ k = P * P ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ', mul_comm]
    ring
  have hquot_div : P ^ k / P ^ (k - 1) = P := by
    rw [hPk_eq, mul_div_cancel_right₀ P (hPm.pow (k - 1)).ne_zero]
  have hPk1_mon : (P ^ (k - 1)).Monic := hPm.pow (k - 1)
  have _ : Finite (PolyQuot (P ^ (k - 1))) := polyQuot_finite hPk1_mon.ne_zero
  let _ : Fintype (PolyQuot (P ^ (k - 1))) := Fintype.ofFinite _
  let φ' : PolyQuot (P ^ (k - 1)) →ₗ[K] K := inducedFunctional hdiv φ
  have hφ' : IsNonDegenerateLinearFunctional φ' :=
    inducedFunctional_nonDegenerate hPk_mon hPk1_mon hdiv hφ
  let χ' : AddChar (PolyQuot (P ^ (k - 1))) ℂ := polyQuotAddChar p (P ^ (k - 1)) φ' ζ hζ 1
  have hnonunit_eq :
      ∑ x ∈ Finset.univ.filter (fun x : PolyQuot (P ^ k) => ¬ IsUnit x), χ x =
        ∑ y : PolyQuot (P ^ (k - 1)), χ' y := by
    let emb : PolyQuot (P ^ (k - 1)) → PolyQuot (P ^ k) := fun y =>
      mkQ (P ^ k) (P * Classical.choose (mkQ_surjective (P ^ (k - 1)) y))
    have hemb_mk : ∀ a : K[X], emb (mkQ (P ^ (k - 1)) a) = mkQ (P ^ k) (P * a) := fun a => by
      dsimp only [emb]
      have hch := Classical.choose_spec (mkQ_surjective (P ^ (k - 1)) (mkQ (P ^ (k - 1)) a))
      rw [mkQ_eq_iff] at hch ⊢; rw [← mul_sub, hPk_eq]; exact mul_dvd_mul_left P hch
    symm; refine Finset.sum_bij (fun y _ => emb y) ?_ ?_ ?_ ?_
    · intro y _; obtain ⟨a, rfl⟩ := mkQ_surjective (P ^ (k - 1)) y
      rw [hemb_mk, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun hu => ?_⟩
      have h1 := (polyGcdMod_eq_one_iff_isUnit hPk_ne _).mpr hu; rw [polyGcdMod_mkQ] at h1
      have hPdvd : P ∣ polyGcd (P * a) (P ^ k) :=
        dvd_polyGcd (dvd_mul_right P a) (dvd_pow_self P (by omega))
      rw [h1] at hPdvd; exact hPi.not_isUnit (isUnit_of_dvd_one hPdvd)
    · intro y₁ _ y₂ _ h
      obtain ⟨a₁, rfl⟩ := mkQ_surjective (P ^ (k - 1)) y₁
      obtain ⟨a₂, rfl⟩ := mkQ_surjective (P ^ (k - 1)) y₂
      rw [hemb_mk, hemb_mk, mkQ_eq_iff, ← mul_sub, hPk_eq] at h
      rw [mkQ_eq_iff]; exact (mul_dvd_mul_iff_left hPm.ne_zero).mp h
    · intro x hx; obtain ⟨b, rfl⟩ := mkQ_surjective (P ^ k) x
      have hnotcop : ¬ IsCoprime b (P ^ k) := by
        rw [← polyGcd_eq_one_iff_isCoprime hPk_ne, ← polyGcdMod_mkQ,
          polyGcdMod_eq_one_iff_isUnit hPk_ne]; exact (Finset.mem_filter.mp hx).2
      have hPb : P ∣ b := by
        by_contra hndvd
        exact hnotcop (isCoprime_comm.mp (hPi.coprime_iff_not_dvd.mpr hndvd)).pow_right
      obtain ⟨a, rfl⟩ := hPb; exact ⟨mkQ (P ^ (k - 1)) a, Finset.mem_univ _, hemb_mk a⟩
    · intro y _; obtain ⟨a, rfl⟩ := mkQ_surjective (P ^ (k - 1)) y
      rw [hemb_mk]
      simp only [χ, χ', polyQuotAddChar_apply, one_mul, φ', inducedFunctional_mkQ, hquot_div]
  rw [hnonunit_eq]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have _ : Subsingleton (PolyQuot (P ^ (1 - 1))) := ⟨fun x y => by
      obtain ⟨a, rfl⟩ := mkQ_surjective _ x; obtain ⟨b, rfl⟩ := mkQ_surjective _ y
      rw [mkQ_eq_iff]; simp⟩
    rw [Fintype.sum_subsingleton _ 0, AddChar.map_zero_eq_one, pow_one,
      polyMoebius_of_squarefree hPi.squarefree, polyOmega_def,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hPi]; simp
  · have hχ'_ne : χ' ≠ 1 := fun h1 => by
      have h0 : (1 : PolyQuot (P ^ (k - 1))) = 0 :=
        (polyQuotAddCharEquiv p hPk1_mon hφ' ζ hζ).injective <| by
          rw [polyQuotAddCharEquiv_apply, polyQuotAddCharEquiv_apply]
          change χ' = _; rw [h1]; ext x; simp [polyQuotAddChar_apply]
      have hdvd : P ^ (k - 1) ∣ 1 := by rw [← mkQ_eq_zero_iff, map_one]; exact h0
      exact hPi.not_isUnit (isUnit_of_dvd_one (dvd_trans (dvd_pow_self P (by omega)) hdvd))
    rw [sum_addChar_eq_zero_of_ne_one χ' hχ'_ne, neg_zero, polyMoebius_of_not_squarefree
      (fun hsq => hPi.not_isUnit (hsq P (by rw [← sq]; exact pow_dvd_pow P hk2)))]; simp

private lemma exists_prime_pow_factor_split {f : K[X]} (hf : f.Monic) (hf1 : f ≠ 1) :
    ∃ (P r : K[X]) (k : ℕ), P.Monic ∧ Irreducible P ∧ 1 ≤ k ∧ r.Monic ∧
      f = P ^ k * r ∧ IsCoprime (P ^ k) r ∧ r.natDegree < f.natDegree := by
  classical
  have hnu : ¬ IsUnit f := fun hu => hf1 (monic_eq_one_of_dvd_one hf hu.dvd)
  obtain ⟨q, hqi, hqf⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf.ne_zero
  set P : K[X] := normalize q
  have hPm : P.Monic := Polynomial.monic_normalize hqi.ne_zero
  have hPi : Irreducible P := (normalize_associated q).irreducible_iff.mpr hqi
  have hPf : P ∣ f := (normalize_associated q).dvd_iff_dvd_left.mpr hqf
  have hPdeg : 0 < P.natDegree := by
    by_contra h0
    exact hPi.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hPm (Nat.eq_zero_of_not_pos h0)
      ▸ isUnit_one)
  have hfin : ∃ k : ℕ, 1 ≤ k ∧ P ^ k ∣ f ∧ ¬ P ^ (k + 1) ∣ f := by
    have hex : ∃ m, ¬ P ^ m ∣ f := ⟨f.natDegree + 1, fun hdvd => by
      have hle := Polynomial.natDegree_le_of_dvd hdvd hf.ne_zero; rw [hPm.natDegree_pow] at hle
      have : f.natDegree + 1 ≤ (f.natDegree + 1) * P.natDegree := Nat.le_mul_of_pos_right _ hPdeg
      omega⟩
    let m := Nat.find hex; have hm_not : ¬ P ^ m ∣ f := Nat.find_spec hex
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt; rcases (show m = 0 ∨ m = 1 by omega) with hm0 | hm1
      · rw [hm0] at hm_not; exact hm_not (by simp)
      · rw [hm1] at hm_not; exact hm_not (by simpa using hPf)
    refine ⟨m - 1, by omega, ?_, by rwa [Nat.sub_add_cancel (by omega)]⟩
    have := Nat.find_min hex (show m - 1 < m by omega); push Not at this; exact this
  obtain ⟨k, hk, hPkf, hPk1f⟩ := hfin; set r : K[X] := f / P ^ k
  have hrm : r.Monic := monic_div_of_dvd hf (hPm.pow k) hPkf
  have hfeq : f = P ^ k * r := (mul_div_eq_of_dvd (hPm.pow k).ne_zero hPkf).symm
  have hndvd : ¬ P ∣ r := fun hPr => hPk1f (by rw [hfeq, pow_succ]; exact mul_dvd_mul_left _ hPr)
  have hdeg_lt : r.natDegree < f.natDegree := by
    rw [hfeq, (hPm.pow k).natDegree_mul' hrm.ne_zero, hPm.natDegree_pow]
    have : 1 ≤ k * P.natDegree := Nat.mul_pos (by omega) hPdeg; omega
  exact ⟨P, r, k, hPm, hPi, hk, hrm, hfeq, (hPi.coprime_iff_not_dvd.mpr hndvd).pow_left, hdeg_lt⟩

/-- Proposition 6.15 (`prop:ramanujan_sum_1`): For a monic polynomial `f` over a finite field `K`
of characteristic `p`, any non-degenerate `φ : PolyQuot f →ₗ[K] K`, and any primitive `p`-th root
of unity `ζ`, `c_φ(1, f) = μ(f)`. -/
theorem polyRamanujanSum_one_eq_moebius [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    {f : K[X]} (hf : f.Monic) {φ : PolyQuot f →ₗ[K] K}
    (hφ : IsNonDegenerateLinearFunctional φ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    polyRamanujanSum p ζ f φ 1 = (polyMoebius f : ℂ) := by
  suffices ∀ n (f : K[X]), f.natDegree ≤ n → f.Monic →
      ∀ (φ : PolyQuot f →ₗ[K] K), IsNonDegenerateLinearFunctional φ →
      polyRamanujanSum p ζ f φ 1 = (polyMoebius f : ℂ) from
    this f.natDegree f le_rfl hf φ hφ
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hdeg hf φ hφ
    by_cases hf1 : f = 1
    · subst hf1
      have _ : Subsingleton (PolyQuot (1 : K[X])) := ⟨fun x y => by
        obtain ⟨a, rfl⟩ := mkQ_surjective 1 x; obtain ⟨b, rfl⟩ := mkQ_surjective 1 y
        rw [mkQ_eq_iff]; exact one_dvd _⟩
      have _ : Subsingleton (PolyQuot (1 : K[X]))ˣ := ⟨fun _ _ => Units.ext (Subsingleton.elim _ _)⟩
      let _ : Fintype (PolyQuot (1 : K[X]))ˣ := Fintype.ofFinite _
      rw [polyRamanujanSum_eq_sum, Fintype.sum_subsingleton _ 1, polyMoebius_one,
        show mkQ (1 : K[X]) 1 * ((1 : (PolyQuot (1 : K[X]))ˣ) : PolyQuot (1 : K[X])) = 0 from
          Subsingleton.elim _ _, map_zero, map_zero]; simp
    · obtain ⟨P, r, k, hPm, hPi, hk, hrm, hfeq, hcop, hdeg_lt⟩ :=
        exists_prime_pow_factor_split hf hf1
      subst hfeq
      rw [polyRamanujanSum_one_mul p (hPm.pow k) hrm hcop φ hζ,
        polyRamanujanSum_one_prime_pow p hPm hPi k hk (crtLeftFunctional_nonDegenerate hcop hφ) hζ,
        ih r.natDegree (lt_of_lt_of_le hdeg_lt hdeg) r le_rfl hrm
          (crtRightFunctional hcop φ) (crtRightFunctional_nonDegenerate hcop hφ),
        polyMoebius_mul_of_coprime (hPm.pow k).ne_zero hrm.ne_zero hcop, Int.cast_mul]

private lemma exists_coprime_split_of_dvd {f t : K[X]} (hf : f.Monic) (ht : t.Monic)
    (htf : t ∣ f) :
    ∃ f₁ f₂ : K[X], f₁.Monic ∧ f₂.Monic ∧ f = f₁ * f₂ ∧ t ∣ f₁ ∧ IsCoprime f₁ f₂ ∧
      ∀ q : K[X], Irreducible q → q ∣ f₁ → q ∣ t := by
  suffices ∀ n (f t : K[X]), f.natDegree ≤ n → f.Monic → t.Monic → t ∣ f →
      ∃ f₁ f₂ : K[X], f₁.Monic ∧ f₂.Monic ∧ f = f₁ * f₂ ∧ t ∣ f₁ ∧ IsCoprime f₁ f₂ ∧
        ∀ q : K[X], Irreducible q → q ∣ f₁ → q ∣ t from
    this f.natDegree f t le_rfl hf ht htf
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f t hdeg hf ht htf
    by_cases hf1 : f = 1
    · subst hf1; have ht1 := monic_eq_one_of_dvd_one ht htf; subst ht1
      exact ⟨1, 1, Polynomial.monic_one, Polynomial.monic_one, by simp, dvd_rfl,
        isCoprime_one_left, fun _ hq h1 => absurd (isUnit_of_dvd_one h1) hq.not_isUnit⟩
    · obtain ⟨P, r, k, hPm, hPi, hk, hrm, hfeq, hcop, hdeg_lt⟩ :=
        exists_prime_pow_factor_split hf hf1
      subst hfeq
      by_cases hPt : P ∣ t
      · let t' := polyGcd t r
        obtain ⟨r₁, r₂, hr₁m, hr₂m, hreq, ht'r₁, hcop_r, hr₁_irr⟩ :=
          ih r.natDegree (lt_of_lt_of_le hdeg_lt hdeg) r t' le_rfl hrm
            (polyGcd_monic_of_ne_zero hrm.ne_zero) (polyGcd_dvd_right t r)
        refine ⟨P ^ k * r₁, r₂, (hPm.pow k).mul hr₁m, hr₂m, by rw [hreq, mul_assoc], ?_, ?_, ?_⟩
        · have ht_eq : t ∣ P ^ k * t' := by
            rw [← polyGcd_mul_left (hPm.pow k)]; exact dvd_polyGcd (dvd_mul_left t _) htf
          exact dvd_trans ht_eq (mul_dvd_mul_left (P ^ k) ht'r₁)
        · rw [hreq] at hcop; exact ((IsCoprime.mul_right_iff.mp hcop).2).mul_left hcop_r
        · intro q hqi hq; rcases hqi.prime.dvd_mul.mp hq with hqP | hqr₁
          · exact dvd_trans (hqi.prime.dvd_of_dvd_pow hqP) hPt
          · exact dvd_trans (hr₁_irr q hqi hqr₁) (polyGcd_dvd_left t r)
      · have htr : t ∣ r := (hPi.coprime_iff_not_dvd.mpr hPt).pow_left.symm.dvd_of_dvd_mul_left htf
        obtain ⟨r₁, r₂, hr₁m, hr₂m, hreq, htr₁, hcop_r, hr₁_irr⟩ :=
          ih r.natDegree (lt_of_lt_of_le hdeg_lt hdeg) r t le_rfl hrm ht htr
        refine ⟨r₁, P ^ k * r₂, hr₁m, (hPm.pow k).mul hr₂m, by rw [hreq]; ring, htr₁, ?_, hr₁_irr⟩
        rw [hreq] at hcop; exact ((IsCoprime.mul_right_iff.mp hcop).1.symm).mul_right hcop_r

/-- Surjectivity of `Units.map (projMap htf) : (PolyQuot f)ˣ →* (PolyQuot t)ˣ` for monic `t ∣ f`. -/
lemma units_projMap_surjective {f t : K[X]} (hf : f.Monic) (ht : t.Monic) (htf : t ∣ f) :
    Function.Surjective (Units.map (projMap htf).toMonoidHom) := by
  intro u; obtain ⟨a, ha⟩ := mkQ_surjective t (u : PolyQuot t)
  have hacop : IsCoprime a t := by
    rw [← polyGcd_eq_one_iff_isCoprime ht.ne_zero, ← polyGcdMod_mkQ, ha,
      polyGcdMod_eq_one_iff_isUnit ht.ne_zero]; exact u.isUnit
  obtain ⟨f₁, f₂, hf₁m, hf₂m, hfeq, htf₁, hcop, hf₁_irr⟩ := exists_coprime_split_of_dvd hf ht htf
  subst hfeq
  obtain ⟨b, hb⟩ := mkQ_surjective (f₁ * f₂) ((crtRingEquiv hcop).symm (mkQ f₁ a, 1))
  have hb_crt : (mkQ f₁ b, mkQ f₂ b) = (mkQ f₁ a, 1) := by
    rw [← crtRingEquiv_mkQ hcop b, hb, RingEquiv.apply_symm_apply]
  have hb1 : f₁ ∣ b - a := mkQ_eq_iff.mp (congrArg Prod.fst hb_crt)
  have hb2 : f₂ ∣ b - 1 := by
    have := congrArg Prod.snd hb_crt; rw [← map_one (mkQ f₂), mkQ_eq_iff] at this; exact this
  have hbcop1 : IsCoprime b f₁ := by
    rw [← polyGcd_eq_one_iff_isCoprime hf₁m.ne_zero]; by_contra hne
    have hnu : ¬ IsUnit (polyGcd b f₁) := fun hu =>
      hne (monic_eq_one_of_dvd_one (polyGcd_monic_of_ne_zero hf₁m.ne_zero) hu.dvd)
    obtain ⟨q, hqi, hqg⟩ := WfDvdMonoid.exists_irreducible_factor hnu
      (polyGcd_monic_of_ne_zero hf₁m.ne_zero).ne_zero
    have hqb : q ∣ b := dvd_trans hqg (polyGcd_dvd_left b f₁)
    have hqf₁ : q ∣ f₁ := dvd_trans hqg (polyGcd_dvd_right b f₁)
    exact hqi.not_isUnit (hacop.isUnit_of_dvd' (by simpa using dvd_sub hqb (dvd_trans hqf₁ hb1))
      (hf₁_irr q hqi hqf₁))
  have hbcop2 : IsCoprime b f₂ := by obtain ⟨r, hr⟩ := hb2; exact ⟨1, -r, by linear_combination hr⟩
  have hbu : IsUnit (mkQ (f₁ * f₂) b) := by
    rw [← polyGcdMod_eq_one_iff_isUnit (mul_ne_zero hf₁m.ne_zero hf₂m.ne_zero),
      polyGcdMod_mkQ, polyGcd_eq_one_iff_isCoprime (mul_ne_zero hf₁m.ne_zero hf₂m.ne_zero)]
    exact hbcop1.mul_right hbcop2
  refine ⟨hbu.unit, Units.ext ?_⟩
  change projMap htf (mkQ (f₁ * f₂) b) = (u : PolyQuot t)
  rw [projMap_mkQ, ← ha, mkQ_eq_iff]; exact dvd_trans htf₁ hb1

/-- Divisibility of Euler's totient on `K[X]`: if `t ∣ f` with `f, t` monic, then
`polyTotient t ∣ polyTotient f`. -/
theorem polyTotient_dvd_of_dvd [Finite K] {f t : K[X]} (hf : f.Monic) (ht : t.Monic)
    (htf : t ∣ f) : polyTotient t ∣ polyTotient f := by
  have _ : Finite (PolyQuot f) := polyQuot_finite hf.ne_zero
  have _ : Finite (PolyQuot t) := polyQuot_finite ht.ne_zero
  let π := Units.map (projMap htf).toMonoidHom
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π
    (units_projMap_surjective hf ht htf)).toEquiv] at hlag
  rw [polyTotient_def, polyTotient_def]; exact ⟨Nat.card π.ker, hlag⟩

/-- Theorem 6.16: For a monic polynomial `f` over a finite field `K` of characteristic `p`,
any polynomial `g : K[X]`, non-degenerate `φ : PolyQuot f →ₗ[K] K`, and primitive `p`-th root of
unity `ζ`, letting `t = f / polyGcd g f`,
`c_φ(g, f) = μ(t) * (φ(f) / φ(t))`. -/
theorem polyRamanujanSum_eq_moebius_mul_totient [Finite K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] {f : K[X]} (hf : f.Monic) (g : K[X])
    {φ : PolyQuot f →ₗ[K] K} (hφ : IsNonDegenerateLinearFunctional φ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    polyRamanujanSum p ζ f φ g =
      (polyMoebius (f / polyGcd g f) : ℂ) *
        ((polyTotient f / polyTotient (f / polyGcd g f) : ℕ) : ℂ) := by
  set h : K[X] := polyGcd g f; set t : K[X] := f / h; set g' : K[X] := g / h
  have hh_mon : h.Monic := polyGcd_monic_of_ne_zero hf.ne_zero
  have hhf : h ∣ f := polyGcd_dvd_right g f
  have hht : h * t = f := mul_div_eq_of_dvd hh_mon.ne_zero hhf
  have ht_mon : t.Monic := monic_div_of_dvd hf hh_mon hhf
  have htf : t ∣ f := ⟨h, by rw [← hht, mul_comm]⟩
  have hft_eq : f / t = h := by rw [← hht, mul_div_cancel_right₀ h ht_mon.ne_zero]
  have hhg' : h * g' = g := mul_div_eq_of_dvd hh_mon.ne_zero (polyGcd_dvd_left g f)
  have _ : Finite (PolyQuot f) := polyQuot_finite hf.ne_zero
  have _ : Finite (PolyQuot t) := polyQuot_finite ht_mon.ne_zero
  let _ : Fintype (PolyQuot f)ˣ := Fintype.ofFinite _
  let _ : Fintype (PolyQuot t)ˣ := Fintype.ofFinite _
  classical
  let π : (PolyQuot f)ˣ →* (PolyQuot t)ˣ := Units.map (projMap htf).toMonoidHom
  have hsurj : Function.Surjective π := units_projMap_surjective hf ht_mon htf
  have hker_card : Nat.card π.ker = polyTotient f / polyTotient t := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hsurj).toEquiv] at hlag
    rw [polyTotient_def, polyTotient_def, hlag, Nat.mul_div_cancel_left _ Nat.card_pos]
  have hfiber_card : ∀ u : (PolyQuot t)ˣ,
      (Finset.univ.filter (fun a : (PolyQuot f)ˣ => π a = u)).card =
        polyTotient f / polyTotient t := fun u => by
    obtain ⟨a₀, rfl⟩ := hsurj u; rw [← hker_card, Nat.card_eq_fintype_card]
    exact Finset.card_bij (fun a ha => ⟨a * a₀⁻¹, by
      change π (a * a₀⁻¹) = 1; rw [map_mul, map_inv, (Finset.mem_filter.mp ha).2, mul_inv_cancel]⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => mul_right_cancel (congrArg Subtype.val h))
      (fun k _ => ⟨(k : (PolyQuot f)ˣ) * a₀,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, k.2, one_mul]⟩, by ext; simp⟩)
  let φt : PolyQuot t →ₗ[K] K := inducedFunctional htf φ
  have hval_eq : ∀ a : (PolyQuot f)ˣ,
      φ (mkQ f g * (a : PolyQuot f)) = φt (mkQ t g' * ((π a : (PolyQuot t)ˣ) : PolyQuot t)) := by
    intro a; obtain ⟨p, hp⟩ := mkQ_surjective f (a : PolyQuot f)
    have hπa : ((π a : (PolyQuot t)ˣ) : PolyQuot t) = mkQ t p := by
      change projMap htf (a : PolyQuot f) = mkQ t p; rw [← hp, projMap_mkQ]
    rw [← hp, hπa, ← map_mul, ← map_mul, inducedFunctional_mkQ, hft_eq, ← mul_assoc, hhg']
  rw [polyRamanujanSum_eq_sum]
  have hgroup : ∑ a : (PolyQuot f)ˣ,
      ζ ^ (Algebra.trace (ZMod p) K (φ (mkQ f g * (a : PolyQuot f)))).val =
      ∑ u : (PolyQuot t)ˣ, ∑ a ∈ Finset.univ.filter (fun a : (PolyQuot f)ˣ => π a = u),
        ζ ^ (Algebra.trace (ZMod p) K (φt (mkQ t g' * (u : PolyQuot t)))).val := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a ha => by
      rw [hval_eq a, (Finset.mem_filter.mp ha).2]
  rw [hgroup]; simp_rw [Finset.sum_const, hfiber_card, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_comm]; congr 1
  have hg'u : IsUnit (mkQ t g') := by
    rw [← polyGcdMod_eq_one_iff_isUnit ht_mon.ne_zero, polyGcdMod_mkQ]
    exact mul_left_cancel₀ hh_mon.ne_zero (by rw [← polyGcd_mul_left hh_mon, hhg', hht, mul_one])
  rw [show ∑ u : (PolyQuot t)ˣ,
      ζ ^ (Algebra.trace (ZMod p) K (φt (mkQ t g' * (u : PolyQuot t)))).val =
      polyRamanujanSum p ζ t φt 1 by
    rw [polyRamanujanSum_eq_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft hg'u.unit) _ _ fun u => by simp [map_one]]
  exact polyRamanujanSum_one_eq_moebius p ht_mon
    (inducedFunctional_nonDegenerate hf ht_mon htf hφ) hζ

/-- Corollary of Theorem 6.16: Every Ramanujan sum `c_φ(g, f)` is an integer. -/
theorem polyRamanujanSum_isInt [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    {f : K[X]} (hf : f.Monic) (g : K[X])
    {φ : PolyQuot f →ₗ[K] K} (hφ : IsNonDegenerateLinearFunctional φ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∃ z : ℤ, polyRamanujanSum p ζ f φ g = (z : ℂ) := by
  rw [polyRamanujanSum_eq_moebius_mul_totient p hf g hφ hζ]
  exact ⟨polyMoebius (f / polyGcd g f) *
    ((polyTotient f / polyTotient (f / polyGcd g f) : ℕ) : ℤ), by push_cast; rfl⟩

end RamanujanSums

end Papers.arxiv_2409_01929
