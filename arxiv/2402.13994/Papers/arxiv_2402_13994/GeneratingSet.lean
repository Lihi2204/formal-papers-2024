module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, Jacek Horecki, Konrad Deka, Jan
   Tulowiecki, "Clifford circuits over non-cyclic abelian groups", arXiv:2402.13994,
   https://arxiv.org/abs/2402.13994. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13994.SymplecticAction
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.PrimeFin

/-!
# Theorem `main-theorem-1`: Generating Set for $\mathrm{Cliff}(G)$

This module formalizes Section 3 and Section 7 (`main.tex:316-317, 630-785`) of
`arXiv:2402.13994`: the Clifford group $\mathrm{Cliff}(G)$ over any finite abelian group $G$ is
generated (up to global phase) by automorphism gates $A_\tau$, quadratic phase gates $S_\xi$, and
Fourier transforms $\mathcal{F}_i$, with every Clifford operator expressible as a product of at
most $23 \lfloor \log_2 |G| \rfloor + 4$ elementary gates.

## Main results

- `Papers.arxiv_2402_13994.exists_circuit_symplectic`: every $\varphi \in \mathrm{Sp}(G)$ is
  realized by an elementary Clifford circuit of length at most $23 \lfloor \log_2 |G| \rfloor$.
- `Papers.arxiv_2402_13994.cliffordToSymplectic_surjective`: surjectivity of
  $\mathrm{Cliff}(G) \to \mathrm{Sp}(G)$, completing the short exact sequence of Section 7.
- `Papers.arxiv_2402_13994.clifford_generating_set_theorem`: Theorem `main-theorem-1`
  (`main.tex:316-317, 630-785`) with explicit $O(\log |G|)$ gate-count bound
  $L.\mathrm{length} \le 23 \lfloor \log_2 |G| \rfloor + 4$.
-/

public section

namespace Papers.arxiv_2402_13994

/-! ### Key lemmas for the one-step symplectic reduction -/

/-- If $(g, s) \in M \times M$ has order $q = \exp(M)$, then there exists $k \in \mathbb{N}$ such
that $g^k s$ has order $q$. -/
private theorem exists_pow_mul_orderOf_eq {M : Type*} [CommGroup M] [Finite M]
    (g s : M) (hord : orderOf (g, s) = Monoid.exponent M) :
    ∃ k : ℕ, orderOf (g ^ k * s) = Monoid.exponent M := by
  classical
  set q := Monoid.exponent M
  have hq_pos : 0 < q := by
    have hfin := Monoid.ExponentExists.of_finite (G := M)
    obtain ⟨x, hx⟩ := Monoid.exists_orderOf_eq_exponent hfin
    change 0 < Monoid.exponent M
    rw [← hx]
    exact hfin.orderOf_pos x
  have hg_pow : g ^ q = 1 := Monoid.pow_exponent_eq_one g
  have hs_pow : s ^ q = 1 := Monoid.pow_exponent_eq_one s
  let S : Finset ℕ := q.primeFactors.filter (fun p ↦ s ^ (q / p) ≠ 1)
  let k : ℕ := ∏ p ∈ S, p
  refine ⟨k, ?_⟩
  have hpow : (g ^ k * s) ^ q = 1 := Monoid.pow_exponent_eq_one _
  have hdvd : orderOf (g ^ k * s) ∣ q := orderOf_dvd_of_pow_eq_one hpow
  by_contra hne
  have hlt : orderOf (g ^ k * s) < q :=
    lt_of_le_of_ne (Nat.le_of_dvd hq_pos hdvd) hne
  obtain ⟨m, hm⟩ := hdvd
  have hm_gt : 1 < m := by
    by_contra hle
    have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; omega
    have hm1 : m = 1 := by omega
    rw [hm1, mul_one] at hm
    omega
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hpq : p ∣ q := by rw [hm]; exact dvd_mul_of_dvd_right hpm _
  have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, hq_pos.ne'⟩
  have hord_dvd_div : orderOf (g ^ k * s) ∣ q / p := by
    obtain ⟨r, hr⟩ := hpm
    have hq_eq : q = p * (orderOf (g ^ k * s) * r) := by rw [hm, hr]; ring
    have hdiv_eq : q / p = orderOf (g ^ k * s) * r := by
      rw [hq_eq, Nat.mul_div_cancel_left _ hp.pos]
    rw [hdiv_eq]
    exact dvd_mul_right _ _
  have hkill : (g ^ k * s) ^ (q / p) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
  have hdiv_mul : p * (q / p) = q := Nat.mul_div_cancel' hpq
  by_cases hs_ne : s ^ (q / p) ≠ 1
  · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp_mem, hs_ne⟩
    have hpk : p ∣ k := Finset.dvd_prod_of_mem _ hpS
    obtain ⟨t, ht⟩ := hpk
    have hgk : (g ^ k) ^ (q / p) = 1 := by
      rw [ht, ← pow_mul, mul_comm p t, mul_assoc, hdiv_mul, mul_comm t q, pow_mul, hg_pow, one_pow]
    rw [mul_pow, hgk, one_mul] at hkill
    exact hs_ne hkill
  · push Not at hs_ne
    rw [mul_pow, hs_ne, mul_one] at hkill
    have hg_ne : g ^ (q / p) ≠ 1 := by
      intro hg1
      have hpair : (g, s) ^ (q / p) = 1 := Prod.ext hg1 hs_ne
      have hdvd_pair : q ∣ q / p := by
        have := orderOf_dvd_of_pow_eq_one hpair
        rwa [hord] at this
      have hlt_div : q / p < q := Nat.div_lt_self hq_pos hp.one_lt
      have hzero : q / p = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_pair hlt_div
      have hpos_div : 0 < q / p := Nat.div_pos (Nat.le_of_dvd hq_pos hpq) hp.pos
      omega
    have hord_gp : orderOf (g ^ (q / p)) = p := by
      have hp1 : (g ^ (q / p)) ^ p = 1 := by rw [← pow_mul, mul_comm, hdiv_mul, hg_pow]
      have hdvd_p : orderOf (g ^ (q / p)) ∣ p := orderOf_dvd_of_pow_eq_one hp1
      rcases (Nat.dvd_prime hp).mp hdvd_p with h1 | hp_eq
      · exact absurd (orderOf_eq_one_iff.mp h1) hg_ne
      · exact hp_eq
    have hpk_dvd : p ∣ k := by
      rw [← hord_gp, orderOf_dvd_iff_pow_eq_one]
      simpa [← pow_mul, mul_comm k (q / p)] using hkill
    have hdvd_prod : ∀ t : Finset ℕ, p ∣ ∏ r ∈ t, r → ∃ r ∈ t, p ∣ r := by
      intro t
      induction t using Finset.induction with
      | empty => intro h0; exact absurd h0 hp.not_dvd_one
      | insert a t ha ih =>
        intro h0
        rw [Finset.prod_insert ha] at h0
        rcases hp.dvd_mul.mp h0 with hpa | hpt
        · exact ⟨a, Finset.mem_insert_self a t, hpa⟩
        · obtain ⟨r, hr, hpr⟩ := ih hpt
          exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
    obtain ⟨r, hrS, hpr⟩ := hdvd_prod S hpk_dvd
    have hr_prime : r.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hrS).1).1
    have hr_ne : s ^ (q / r) ≠ 1 := (Finset.mem_filter.mp hrS).2
    have heq_pr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr
    exact hr_ne (heq_pr ▸ hs_ne)

/-- For any element $s$ of order $\exp(M) > 1$ in a finite abelian group $M$ and any character
$\psi \in \widehat{M}$, there exists a quadratic form $\xi \in \mathrm{Quad}(M)$ whose
polarization satisfies $b_\xi(s, -) = \psi$. -/
private theorem exists_quad_bichar_toChar_eq_of_order_eq_exponent {M : Type*} [CommGroup M]
    [Finite M] (s : M) (hs : orderOf s = Monoid.exponent M) (hgt : 1 < orderOf s)
    (ψ : Char M) : ∃ ξ : QuadraticFormG M, ξ.bichar.toChar s = ψ := by
  obtain ⟨K, e, hes, _⟩ := split_maximal_order_element s hs
  have : NeZero (orderOf s) := ⟨by omega⟩
  have hexpK : Monoid.exponent K ∣ orderOf s := by
    rw [hs]
    exact Monoid.exponent_dvd_of_monoidHom K.subtype Subtype.val_injective
  let ψ' : Char (Multiplicative (ZMod (orderOf s)) × K) := ψ.comp e.symm.toMonoidHom
  let u₀ : Multiplicative (ZMod (orderOf s)) × K := (Multiplicative.ofAdd (1 : ZMod (orderOf s)), 1)
  have hu₀_pow : u₀ ^ (orderOf s) = 1 := by
    apply Prod.ext
    · change (Multiplicative.ofAdd (1 : ZMod (orderOf s))) ^ (orderOf s) = 1
      apply Multiplicative.toAdd.injective
      simp
    · change (1 : K) ^ (orderOf s) = 1
      exact one_pow _
  have hψ'u_pow : (ψ' u₀) ^ (orderOf s) = 1 := by rw [← map_pow, hu₀_pow, map_one]
  have hψ'K_pow : ∀ k : K, (ψ' (1, k)) ^ (orderOf s) = 1 := fun k ↦ by
    rw [← map_pow]
    have hk : ((1 : Multiplicative (ZMod (orderOf s))), k) ^ (orderOf s) = 1 := by
      apply Prod.ext
      · change (1 : Multiplicative (ZMod (orderOf s))) ^ (orderOf s) = 1; exact one_pow _
      · exact (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexpK) k
    rw [hk, map_one]
  have hpow_mod : ∀ (z : ℂˣ), z ^ (orderOf s) = 1 → ∀ n : ℕ, z ^ (n % orderOf s) = z ^ n :=
    fun z hz n ↦ by
      conv_rhs => rw [← Nat.div_add_mod n (orderOf s)]
      rw [pow_add, pow_mul, hz, one_pow, one_mul]
  let b' : SymBichar (Multiplicative (ZMod (orderOf s)) × K) :=
    { toFun := fun p₁ p₂ ↦
        (ψ' u₀) ^ ((Multiplicative.toAdd p₁.1).val * (Multiplicative.toAdd p₂.1).val) *
        (ψ' (1, p₂.2)) ^ (Multiplicative.toAdd p₁.1).val *
        (ψ' (1, p₁.2)) ^ (Multiplicative.toAdd p₂.1).val
      map_mul_left' := fun ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ ⟨a₃, k₃⟩ ↦ by
        change (ψ' u₀) ^ ((Multiplicative.toAdd a₁ + Multiplicative.toAdd a₂).val *
              (Multiplicative.toAdd a₃).val) *
            (ψ' (1, k₃)) ^ (Multiplicative.toAdd a₁ + Multiplicative.toAdd a₂).val *
            (ψ' (1, k₁ * k₂)) ^ (Multiplicative.toAdd a₃).val = _
        have h1 : (ψ' u₀) ^ ((Multiplicative.toAdd a₁ + Multiplicative.toAdd a₂).val *
            (Multiplicative.toAdd a₃).val) =
            (ψ' u₀) ^ ((Multiplicative.toAdd a₁).val * (Multiplicative.toAdd a₃).val) *
            (ψ' u₀) ^ ((Multiplicative.toAdd a₂).val * (Multiplicative.toAdd a₃).val) := by
          rw [ZMod.val_add, ← hpow_mod _ hψ'u_pow, Nat.mod_mul_mod,
            hpow_mod _ hψ'u_pow, add_mul, pow_add]
        have h2 : (ψ' (1, k₃)) ^ (Multiplicative.toAdd a₁ + Multiplicative.toAdd a₂).val =
            (ψ' (1, k₃)) ^ (Multiplicative.toAdd a₁).val *
            (ψ' (1, k₃)) ^ (Multiplicative.toAdd a₂).val := by
          rw [ZMod.val_add, hpow_mod _ (hψ'K_pow k₃), pow_add]
        have h3 : (ψ' (1, k₁ * k₂)) ^ (Multiplicative.toAdd a₃).val =
            (ψ' (1, k₁)) ^ (Multiplicative.toAdd a₃).val *
            (ψ' (1, k₂)) ^ (Multiplicative.toAdd a₃).val := by
          have hpair : ((1 : Multiplicative (ZMod (orderOf s))), k₁ * k₂) = (1, k₁) * (1, k₂) := by
            simp
          rw [hpair, map_mul, mul_pow]
        rw [h1, h2, h3]
        ac_rfl
      symm' := fun ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ ↦ by
        change (ψ' u₀) ^ ((Multiplicative.toAdd a₁).val * (Multiplicative.toAdd a₂).val) *
            (ψ' (1, k₂)) ^ (Multiplicative.toAdd a₁).val *
            (ψ' (1, k₁)) ^ (Multiplicative.toAdd a₂).val =
          (ψ' u₀) ^ ((Multiplicative.toAdd a₂).val * (Multiplicative.toAdd a₁).val) *
            (ψ' (1, k₁)) ^ (Multiplicative.toAdd a₂).val *
            (ψ' (1, k₂)) ^ (Multiplicative.toAdd a₁).val
        rw [mul_comm (Multiplicative.toAdd a₁).val]
        ac_rfl }
  let b : SymBichar M :=
    { toFun := fun x y ↦ b' (e x) (e y)
      map_mul_left' := fun x₁ x₂ y ↦ by simp [map_mul]
      symm' := fun x y ↦ b'.symm _ _ }
  obtain ⟨ξ, hξ⟩ := (short_exact_char_quad_symBichar M).2.2 b
  refine ⟨ξ, ?_⟩
  apply MonoidHom.ext
  intro y
  have hval1 : (1 : ZMod (orderOf s)).val = 1 := ZMod.val_one'' (by omega)
  have hby : ξ.bichar.toChar s y = b s y := by
    rw [SymBichar.toChar_apply, ← quadToSymBichar_eq_bichar]
    exact congrArg (fun B : SymBichar M ↦ B s y) hξ
  rw [hby]
  change b' (e s) (e y) = ψ y
  rw [hes]
  rcases hpy : e y with ⟨a, k⟩
  have hya : y = e.symm (a, k) := by rw [← hpy, MulEquiv.symm_apply_apply]
  have ha_pow : (a, (1 : K)) = u₀ ^ (Multiplicative.toAdd a).val := by
    apply Prod.ext
    · change a = (Multiplicative.ofAdd (1 : ZMod (orderOf s))) ^ (Multiplicative.toAdd a).val
      apply Multiplicative.toAdd.injective
      simp [← ofAdd_nsmul]
    · change (1 : K) = (1 : K) ^ (Multiplicative.toAdd a).val
      exact (one_pow _).symm
  have hsplit_ak : (a, k) = u₀ ^ (Multiplicative.toAdd a).val * (1, k) := by
    rw [← ha_pow]; simp
  change (ψ' u₀) ^ ((1 : ZMod (orderOf s)).val * (Multiplicative.toAdd a).val) *
      (ψ' (1, k)) ^ (1 : ZMod (orderOf s)).val *
      (ψ' (1, (1 : K))) ^ (Multiplicative.toAdd a).val = ψ y
  rw [hval1, one_mul, pow_one]
  have hone1 : ψ' (1, (1 : K)) = 1 := map_one ψ'
  rw [hone1, one_pow, mul_one, ← map_pow, ← map_mul, ← hsplit_ak, hya]
  rfl

/-! ### One-step symplectic reduction on $\mathbb{Z}_q \times H$ -/

/-- Step 6 helper: if $\psi \in \mathrm{Sp}(\mathbb{Z}_q \times H)$ fixes $(u_0, 1)$ and
$(1, \chi_0)$, then $\psi$ lies in the image of `embedSymplecticRight`. -/
private theorem extract_right_symplectic_of_fixes_left {H : Type*} [CommGroup H]
    (q : ℕ) [NeZero q] (ζ : ℂˣ) (hζ_prim : IsPrimitiveRoot (ζ : ℂ) q)
    (χ₀ : Char (Multiplicative (ZMod q) × H))
    (hχ₀_apply : ∀ a h, χ₀ (a, h) = ζ ^ (Multiplicative.toAdd a).val)
    (ψ : symplecticGroup (Multiplicative (ZMod q) × H))
    (hψ_u₀ : ψ.1 ((Multiplicative.ofAdd (1 : ZMod q), 1), 1) =
      ((Multiplicative.ofAdd (1 : ZMod q), 1), 1))
    (hψ_χ₀ : ψ.1 (1, χ₀) = (1, χ₀)) :
    ∃ φH : symplecticGroup H, ψ = embedSymplecticRight (Multiplicative (ZMod q)) H φH := by
  let M := Multiplicative (ZMod q) × H
  let u₀ : M := (Multiplicative.ofAdd (1 : ZMod q), 1)
  have hζ_inj : ∀ a b : Multiplicative (ZMod q),
      ζ ^ (Multiplicative.toAdd a).val = ζ ^ (Multiplicative.toAdd b).val → a = b := by
    intro a b hab
    have hc : (ζ : ℂ) ^ (Multiplicative.toAdd a).val = (ζ : ℂ) ^ (Multiplicative.toAdd b).val := by
      simpa using congrArg Units.val hab
    have hval := hζ_prim.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _))) hc
    exact Multiplicative.toAdd.injective (ZMod.val_injective q hval)
  have hfix_left : ∀ (φ' : symplecticGroup M), φ'.1 (u₀, 1) = (u₀, 1) → φ'.1 (1, χ₀) = (1, χ₀) →
      ∀ (h : H) (ηH : Char H),
        (φ'.1 ((1, h), (charProdEquiv _ _).symm (1, ηH))).1.1 = 1 ∧
        (charProdEquiv _ _ (φ'.1 ((1, h), (charProdEquiv _ _).symm (1, ηH))).2).1 = 1 := by
    intro φ' hfu hfχ h ηH
    set p : M × Char M := ((1, h), (charProdEquiv (Multiplicative (ZMod q)) H).symm (1, ηH))
    rcases hq' : φ'.1 p with ⟨⟨a', h'⟩, η'⟩
    constructor
    · have hpres := (mem_symplecticGroup_iff.mp φ'.2) (1, χ₀) p
      rw [hfχ, hq'] at hpres
      simp only [p, symplecticForm_apply, map_one, inv_one, mul_one] at hpres
      rw [hχ₀_apply a' h', hχ₀_apply 1 h] at hpres
      exact hζ_inj a' 1 hpres
    · have hpres := (mem_symplecticGroup_iff.mp φ'.2) (u₀, 1) p
      rw [hfu, hq'] at hpres
      simp only [p, symplecticForm_apply, MonoidHom.one_apply, one_mul] at hpres
      have hpu : ((charProdEquiv (Multiplicative (ZMod q)) H).symm (1, ηH)) u₀ = 1 := by
        change ((charProdEquiv (Multiplicative (ZMod q)) H).symm (1, ηH))
          (Multiplicative.ofAdd (1 : ZMod q), 1) = 1
        rw [charProdEquiv_symm_apply]
        simp
      rw [hpu, inv_one] at hpres
      have hη'u₀ : η' u₀ = 1 := inv_eq_one.mp hpres
      apply MonoidHom.ext; intro a
      rw [charProdEquiv_apply_fst]
      have ha : (a, (1 : H)) = u₀ ^ (Multiplicative.toAdd a).val := by
        apply Prod.ext
        · change a = (Multiplicative.ofAdd (1 : ZMod q)) ^ (Multiplicative.toAdd a).val
          apply Multiplicative.toAdd.injective; simp [← ofAdd_nsmul]
        · change (1 : H) = (1 : H) ^ (Multiplicative.toAdd a).val; exact (one_pow _).symm
      rw [ha, map_pow, hη'u₀, one_pow, MonoidHom.one_apply]
  have hψ_inv_u₀ : (ψ⁻¹).1 (u₀, 1) = (u₀, 1) := by
    change ψ.1.symm (u₀, 1) = (u₀, 1)
    exact ψ.1.injective (by rw [MulEquiv.apply_symm_apply, hψ_u₀])
  have hψ_inv_χ₀ : (ψ⁻¹).1 (1, χ₀) = (1, χ₀) := by
    change ψ.1.symm (1, χ₀) = (1, χ₀)
    exact ψ.1.injective (by rw [MulEquiv.apply_symm_apply, hψ_χ₀])
  let injR : H × Char H →* M × Char M :=
    { toFun := fun q' ↦ ((1, q'.1), (charProdEquiv _ _).symm (1, q'.2))
      map_one' := by
        change ((1, 1), (charProdEquiv (Multiplicative (ZMod q)) H).symm (1, 1)) = (1, 1)
        exact Prod.ext rfl (map_one _)
      map_mul' := fun x y ↦ by
        apply Prod.ext
        · exact Prod.ext (one_mul 1).symm rfl
        · change (charProdEquiv _ _).symm (1, x.2 * y.2) =
            (charProdEquiv _ _).symm (1, x.2) * (charProdEquiv _ _).symm (1, y.2)
          rw [← map_mul]
          exact congrArg (charProdEquiv _ _).symm (Prod.ext (one_mul 1).symm rfl) }
  let projR : M × Char M →* H × Char H :=
    { toFun := fun p ↦ (p.1.2, (charProdEquiv (Multiplicative (ZMod q)) H p.2).2)
      map_one' := by
        apply Prod.ext
        · rfl
        · simp only [Prod.snd_one, map_one]
      map_mul' := fun x y ↦ by
        apply Prod.ext
        · rfl
        · simp only [Prod.snd_mul, map_mul] }
  have hinj_proj_ψ : ∀ q' : H × Char H, injR (projR (ψ.1 (injR q'))) = ψ.1 (injR q') := by
    rintro ⟨h, ηH⟩
    have hfix := hfix_left ψ hψ_u₀ hψ_χ₀ h ηH
    rcases hp : ψ.1 (injR (h, ηH)) with ⟨⟨a', h'⟩, η'⟩
    rw [show ((1, h), (charProdEquiv _ _).symm (1, ηH)) = injR (h, ηH) from rfl, hp] at hfix
    have ha' : a' = 1 := hfix.1
    have hη' : (charProdEquiv _ _ η').1 = 1 := hfix.2
    change ((1, h'), (charProdEquiv _ _).symm (1, (charProdEquiv _ _ η').2)) = ((a', h'), η')
    apply Prod.ext
    · exact Prod.ext ha'.symm rfl
    · rw [← hη', Prod.mk.eta, MulEquiv.symm_apply_apply]
  have hinj_proj_ψ_inv : ∀ q' : H × Char H,
      injR (projR ((ψ⁻¹).1 (injR q'))) = (ψ⁻¹).1 (injR q') := by
    rintro ⟨h, ηH⟩
    have hfix := hfix_left ψ⁻¹ hψ_inv_u₀ hψ_inv_χ₀ h ηH
    rcases hp : (ψ⁻¹).1 (injR (h, ηH)) with ⟨⟨a', h'⟩, η'⟩
    rw [show ((1, h), (charProdEquiv _ _).symm (1, ηH)) = injR (h, ηH) from rfl, hp] at hfix
    have ha' : a' = 1 := hfix.1
    have hη' : (charProdEquiv _ _ η').1 = 1 := hfix.2
    change ((1, h'), (charProdEquiv _ _).symm (1, (charProdEquiv _ _ η').2)) = ((a', h'), η')
    apply Prod.ext
    · exact Prod.ext ha'.symm rfl
    · rw [← hη', Prod.mk.eta, MulEquiv.symm_apply_apply]
  have hproj_inj : ∀ q' : H × Char H, projR (injR q') = q' := fun ⟨h, ηH⟩ ↦ by
    simp only [projR, injR, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply]
  let φH_equiv : H × Char H ≃* H × Char H :=
    { toFun := fun q' ↦ projR (ψ.1 (injR q'))
      invFun := fun q' ↦ projR ((ψ⁻¹).1 (injR q'))
      left_inv := fun q' ↦ by
        dsimp only
        rw [hinj_proj_ψ]
        change projR (ψ.1.symm (ψ.1 (injR q'))) = q'
        rw [MulEquiv.symm_apply_apply, hproj_inj]
      right_inv := fun q' ↦ by
        dsimp only
        rw [hinj_proj_ψ_inv]
        change projR (ψ.1 (ψ.1.symm (injR q'))) = q'
        rw [MulEquiv.apply_symm_apply, hproj_inj]
      map_mul' := fun x y ↦ by simp [map_mul] }
  have hsymp_inj : ∀ q₁ q₂ : H × Char H,
      symplecticForm M (injR q₁) (injR q₂) = symplecticForm H q₁ q₂ := by
    rintro ⟨h₁, η₁'⟩ ⟨h₂, η₂'⟩
    have hi1 : injR (h₁, η₁') =
        ((1, h₁), (charProdEquiv (Multiplicative (ZMod q)) H).symm (1, η₁')) := rfl
    have hi2 : injR (h₂, η₂') =
        ((1, h₂), (charProdEquiv (Multiplicative (ZMod q)) H).symm (1, η₂')) := rfl
    rw [hi1, hi2, symplecticForm_apply, symplecticForm_apply, charProdEquiv_symm_apply,
      charProdEquiv_symm_apply]
    simp
  let φH : symplecticGroup H := ⟨φH_equiv, by
    rw [mem_symplecticGroup_iff]
    intro q₁ q₂
    rw [← hsymp_inj, ← hsymp_inj q₁ q₂]
    change symplecticForm M (injR (projR (ψ.1 (injR q₁)))) (injR (projR (ψ.1 (injR q₂)))) = _
    rw [hinj_proj_ψ, hinj_proj_ψ]
    exact (mem_symplecticGroup_iff.mp ψ.2) (injR q₁) (injR q₂)⟩
  refine ⟨φH, ?_⟩
  apply Subtype.ext
  apply MulEquiv.ext
  rintro ⟨⟨a, h⟩, χ⟩
  let χZ := (charProdEquiv _ _ χ).1
  let χH := (charProdEquiv _ _ χ).2
  have hχ_eq : χ = (charProdEquiv _ _).symm (χZ, χH) := (MulEquiv.symm_apply_apply _ χ).symm
  rw [hχ_eq, embedSymplecticRight_apply]
  have hsplit : ((a, h), (charProdEquiv _ _).symm (χZ, χH)) =
      ((a, 1), 1) * ((1, 1), (charProdEquiv _ _).symm (χZ, 1)) * injR (h, χH) := by
    apply Prod.ext
    · exact Prod.ext (by simp [injR]) (by simp [injR])
    · change (charProdEquiv _ _).symm (χZ, χH) =
        1 * (charProdEquiv _ _).symm (χZ, 1) * (charProdEquiv _ _).symm (1, χH)
      rw [one_mul, ← map_mul]
      exact congrArg (charProdEquiv _ _).symm (Prod.ext (mul_one χZ).symm (one_mul χH).symm)
  have hfix_a : ψ.1 ((a, 1), 1) = ((a, 1), 1) := by
    have ha : ((a, (1 : H)), (1 : Char M)) =
        (u₀, (1 : Char M)) ^ (Multiplicative.toAdd a).val := by
      apply Prod.ext
      · apply Prod.ext
        · change a = (Multiplicative.ofAdd (1 : ZMod q)) ^ (Multiplicative.toAdd a).val
          apply Multiplicative.toAdd.injective; simp [← ofAdd_nsmul]
        · change (1 : H) = (1 : H) ^ (Multiplicative.toAdd a).val; exact (one_pow _).symm
      · change (1 : Char M) = (1 : Char M) ^ (Multiplicative.toAdd a).val; exact (one_pow _).symm
    rw [ha, map_pow, hψ_u₀]
  have hfix_χZ : ψ.1 ((1, 1), (charProdEquiv _ _).symm (χZ, 1)) =
      ((1, 1), (charProdEquiv _ _).symm (χZ, 1)) := by
    have hpow : (χZ (Multiplicative.ofAdd (1 : ZMod q))) ^ q = 1 := by
      rw [← map_pow]
      have h1 : (Multiplicative.ofAdd (1 : ZMod q)) ^ q = 1 := by
        apply Multiplicative.toAdd.injective; simp
      rw [h1, map_one]
    have hc : (χZ (Multiplicative.ofAdd (1 : ZMod q)) : ℂ) ^ q = 1 := by
      simpa using congrArg Units.val hpow
    obtain ⟨m, _, hzm⟩ := hζ_prim.eq_pow_of_pow_eq_one hc
    have hchar_pow : (charProdEquiv _ _).symm (χZ, 1) = χ₀ ^ m := by
      apply MonoidHom.ext; rintro ⟨x, y⟩
      rw [charProdEquiv_symm_apply, MonoidHom.one_apply, mul_one, MonoidHom.pow_apply, hχ₀_apply]
      have hx : x = (Multiplicative.ofAdd (1 : ZMod q)) ^ (Multiplicative.toAdd x).val := by
        apply Multiplicative.toAdd.injective; simp [← ofAdd_nsmul]
      conv_lhs => rw [hx]
      rw [map_pow, ← pow_mul, mul_comm (Multiplicative.toAdd x).val m, pow_mul]
      congr 1
      exact Units.ext (by simpa using hzm.symm)
    have hp : (((1 : Multiplicative (ZMod q)), (1 : H)),
        (charProdEquiv (Multiplicative (ZMod q)) H).symm (χZ, 1)) = (1, χ₀) ^ m := by
      apply Prod.ext
      · exact (one_pow m).symm
      · exact hchar_pow
    rw [hp, map_pow, hψ_χ₀]
  rw [hsplit, map_mul, map_mul, hfix_a, hfix_χZ, ← hinj_proj_ψ (h, χH)]
  apply Prod.ext
  · exact Prod.ext (by simp [injR, projR]) (by simp [injR, projR]; rfl)
  · apply MonoidHom.ext; rintro ⟨x, y⟩
    change (1 : Char M) (x, y) * ((charProdEquiv _ _).symm (χZ, 1)) (x, y) *
        ((charProdEquiv _ _).symm (1, (φH.1 (h, χH)).2)) (x, y) =
      ((charProdEquiv _ _).symm (χZ, (φH.1 (h, χH)).2)) (x, y)
    rw [MonoidHom.one_apply, one_mul, charProdEquiv_symm_apply, charProdEquiv_symm_apply,
      charProdEquiv_symm_apply]
    simp

/-- One-step symplectic reduction on $M = \mathbb{Z}_q \times H$ ($1 < q$, $\exp(H) \mid q$):
every $\varphi \in \mathrm{Sp}(M)$ can be reduced by a `LiftableGate` list $L$ of total lift cost
at most $23$ to an element of $\mathrm{embedSymplecticRight}(\mathrm{Sp}(H))$. -/
private theorem symplectic_reduce_factor {H : Type*} [CommGroup H] [Fintype H]
    (q : ℕ) (hq : 1 < q) (hexp : Monoid.exponent H ∣ q)
    (φ : symplecticGroup (Multiplicative (ZMod q) × H)) :
    let _ : NeZero q := ⟨by omega⟩
    ∃ (L : List (LiftableGate (Multiplicative (ZMod q) × H))) (φH : symplecticGroup H),
      (L.map liftableCost).sum ≤ 23 ∧
      evalElementarySymplectic (L.map liftableToElem) * φ =
        embedSymplecticRight (Multiplicative (ZMod q)) H φH := by
  intro _
  let M := Multiplicative (ZMod q) × H
  have hval1 : (1 : ZMod q).val = 1 := ZMod.val_one'' (by omega)
  let u₀ : M := (Multiplicative.ofAdd (1 : ZMod q), 1)
  have hu₀_ord : orderOf u₀ = q := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨?_, ?_⟩
    · apply Prod.ext
      · change (Multiplicative.ofAdd (1 : ZMod q)) ^ q = 1
        apply Multiplicative.toAdd.injective; simp
      · change (1 : H) ^ q = 1; exact one_pow q
    · intro m hm_lt hm_pos hpow
      have h1 : ((m : ℕ) : ZMod q) = 0 := by
        have hp1 := congrArg (fun p : M ↦ Multiplicative.toAdd p.1) hpow
        have hfst : (u₀ ^ m).1 = (Multiplicative.ofAdd (1 : ZMod q)) ^ m := rfl
        rw [hfst, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at hp1
        simpa using hp1
      have hdvd : q ∣ m := (ZMod.natCast_eq_zero_iff _ _).mp h1
      have h0 : m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hm_lt
      omega
  have hexp_M : Monoid.exponent M = q := by
    apply Nat.dvd_antisymm
    · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      rintro ⟨a, h⟩
      apply Prod.ext
      · change a ^ q = 1; apply Multiplicative.toAdd.injective; simp
      · exact (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp) h
    · have hdvd := orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one u₀)
      rwa [hu₀_ord] at hdvd
  -- Canonical primitive q-th root of unity and dual basis character χ₀
  let ζ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / q)) (Complex.exp_ne_zero _)
  have hζ_prim : IsPrimitiveRoot (ζ : ℂ) q := Complex.isPrimitiveRoot_exp q (by omega)
  have hζ_pow : ζ ^ q = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hζ_prim.pow_eq_one
  have hζ_mod : ∀ n : ℕ, ζ ^ (n % q) = ζ ^ n := fun n ↦ by
    conv_rhs => rw [← Nat.div_add_mod n q]
    rw [pow_add, pow_mul, hζ_pow, one_pow, one_mul]
  let χ₀ : Char M :=
    { toFun := fun p ↦ ζ ^ (Multiplicative.toAdd p.1).val
      map_one' := by simp
      map_mul' := fun p₁ p₂ ↦ by
        change ζ ^ (Multiplicative.toAdd p₁.1 + Multiplicative.toAdd p₂.1).val = _
        rw [ZMod.val_add, hζ_mod, pow_add] }
  have hχ₀_u₀ : χ₀ u₀ = ζ := by
    change ζ ^ (1 : ZMod q).val = ζ
    rw [hval1, pow_one]
  have hχ₀_ord : orderOf χ₀ = q := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨?_, ?_⟩
    · apply MonoidHom.ext; intro p
      simp only [MonoidHom.pow_apply, MonoidHom.one_apply]
      change (ζ ^ (Multiplicative.toAdd p.1).val) ^ q = 1
      rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
    · intro m hm_lt hm_pos hpow
      have h1 := congrArg (fun f : Char M ↦ (f u₀ : ℂ)) hpow
      simp only [MonoidHom.pow_apply, hχ₀_u₀, MonoidHom.one_apply, Units.val_pow_eq_pow_val,
        Units.val_one] at h1
      have hdvd : q ∣ m := hζ_prim.dvd_of_pow_eq_one m h1
      have h0 : m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hm_lt
      omega
  obtain ⟨ξM, hξM⟩ := exists_nonDegenerate_quad M
  let iM : Char M ≃* M := dualIsoOfQuad ξM hξM
  have hiM : IsSymmetricDualIso iM := isSymmetricDualIso_dualIsoOfQuad ξM hξM
  -- Step 1: pick k so that iM ((ξM⁻¹ ^ k).bichar.toChar g₁ * η₁) has order q
  set g₁ := (φ.1 (u₀, 1)).1
  set η₁ := (φ.1 (u₀, 1)).2
  have hpair_ord : orderOf (g₁, iM η₁) = Monoid.exponent M := by
    have h1 : orderOf (g₁, η₁) = q := by
      have : (g₁, η₁) = φ.1 (u₀, 1) := rfl
      rw [this, MulEquiv.orderOf_eq]
      have hu : orderOf (u₀, (1 : Char M)) = orderOf u₀ := by
        rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_right]
      rw [hu, hu₀_ord]
    have h2 : orderOf (g₁, iM η₁) = orderOf (g₁, η₁) := by
      rw [Prod.orderOf_mk (a := g₁) (b := iM η₁), Prod.orderOf_mk (a := g₁) (b := η₁),
        MulEquiv.orderOf_eq]
    rw [h2, h1, hexp_M]
  obtain ⟨k, hk_ord⟩ := exists_pow_mul_orderOf_eq g₁ (iM η₁) hpair_ord
  let ξ₁ : QuadraticFormG M := ξM⁻¹ ^ k
  have hξ₁_bichar : iM (ξ₁.bichar.toChar g₁ * η₁) = g₁ ^ k * iM η₁ := by
    have hb_eq : ξ₁.bichar.toChar g₁ = (ξM.bichar.toHom g₁)⁻¹ ^ k := by
      have hpow_q : ∀ n : ℕ, (ξM⁻¹ ^ n).bichar = (ξM.bichar)⁻¹ ^ n := by
        intro n
        rw [← quadToSymBichar_eq_bichar, ← quadToSymBichar_eq_bichar, map_pow, map_inv]
      apply MonoidHom.ext; intro y
      have h1 := congrArg (fun B : SymBichar M ↦ B g₁ y) (hpow_q k)
      have hb_pow : ∀ (B : SymBichar M) (n : ℕ) (x y : M), (B ^ n) x y = (B x y) ^ n := by
        intro B n
        induction n with
        | zero => intro x y; simp
        | succ n ih => intro x y; rw [pow_succ, pow_succ, SymBichar.mul_apply, ih]
      simp only [SymBichar.toChar_apply, MonoidHom.pow_apply, MonoidHom.inv_apply,
        SymBichar.toHom_apply]
      change ξ₁.bichar g₁ y = (ξM.bichar g₁ y)⁻¹ ^ k
      rw [h1, hb_pow]
      rfl
    have hiM_bichar : iM (ξM.bichar.toHom g₁)⁻¹ = g₁ := by
      apply ((QuadraticFormG.isNonDegenerate_iff ξM).mp hξM).1
      apply MonoidHom.ext; intro y
      have hspec := dualIsoOfQuad_spec ξM hξM y (ξM.bichar.toHom g₁)⁻¹
      have h1 : ξM.bichar y (iM (ξM.bichar.toHom g₁)⁻¹) = ξM.bichar y g₁ := by
        rw [QuadraticFormG.bichar_apply]
        have hinv := congrArg Inv.inv hspec
        simp only [MonoidHom.inv_apply, SymBichar.toHom_apply, inv_inv, mul_inv] at hinv
        have h2 : ξM (y * iM (ξM.bichar.toHom g₁)⁻¹) *
            (ξM y * ξM (iM (ξM.bichar.toHom g₁)⁻¹))⁻¹ = ξM.bichar g₁ y := by
          simpa [mul_inv, mul_assoc, mul_left_comm, mul_comm] using hinv
        rw [h2, ξM.bichar.symm]
      rw [SymBichar.toHom_apply, SymBichar.toHom_apply, ξM.bichar.symm, ξM.bichar.symm _ y]
      exact h1
    rw [hb_eq, map_mul, map_pow, hiM_bichar]
  -- Step 1 + Step 2: G₁ = S_{ξ₁}, G₂ = F_{iM}
  let φ₂ : symplecticGroup M :=
    evalElementarySymplectic [liftableToElem (.fourierQuad ξM hξM),
      liftableToElem (.quadPhase ξ₁)] * φ
  have hφ₂_fst : (φ₂.1 (u₀, 1)).1 = g₁ ^ k * iM η₁ := by
    have hsplit : evalElementarySymplectic
        [liftableToElem (.fourierQuad ξM hξM), liftableToElem (.quadPhase ξ₁)] =
        evalElementarySymplectic [liftableToElem (.fourierQuad ξM hξM)] *
        evalElementarySymplectic [liftableToElem (.quadPhase ξ₁)] := by
      change evalElementarySymplectic ([liftableToElem (.fourierQuad ξM hξM)] ++
        [liftableToElem (.quadPhase ξ₁)]) = _
      exact evalElementarySymplectic_append _ _
    have hstep : φ₂.1 (u₀, 1) =
        (cliffordToSymplectic M ⟨fourierGate iM, fourierGate_mem_cliffordGroup iM⟩).1
          ((cliffordToSymplectic M ⟨quadPhaseGate ξ₁, quadPhaseGate_mem_cliffordGroup ξ₁⟩).1
            (g₁, η₁)) := by
      change ((evalElementarySymplectic
        [liftableToElem (.fourierQuad ξM hξM), liftableToElem (.quadPhase ξ₁)] * φ).1 (u₀, 1)) = _
      rw [hsplit, symplectic_mul_apply, symplectic_mul_apply,
        evalElementarySymplectic_singleton, evalElementarySymplectic_singleton]
      simp only [liftableToElem_fourierQuad, liftableToElem_quadPhase,
        evalElementaryGate_fourier, evalElementaryGate_quadPhase]
      rfl
    rw [hstep, cliffordToSymplectic_quadPhaseGate,
      cliffordToSymplectic_fourierGate_of_isSymmetric iM hiM]
    exact hξ₁_bichar
  -- Step 3: automorphism τ₃ mapping (φ₂ (u₀, 1)).1 to u₀
  have hs₂_ord : orderOf (φ₂.1 (u₀, 1)).1 = q := by rw [hφ₂_fst, hk_ord, hexp_M]
  obtain ⟨τ₃, hτ₃⟩ := exists_aut_map_maximal_order q (by omega) hexp (φ₂.1 (u₀, 1)).1 hs₂_ord
  let φ₃ : symplecticGroup M :=
    evalElementarySymplectic [liftableToElem (.aut τ₃)] * φ₂
  have hφ₃_fst : (φ₃.1 (u₀, 1)).1 = u₀ := by
    simp only [φ₃, symplectic_mul_apply, evalElementarySymplectic_singleton,
      liftableToElem_aut, evalElementaryGate_aut]
    rcases h2 : φ₂.1 (u₀, 1) with ⟨s₂, η₂⟩
    rw [cliffordToSymplectic_autGate]
    have : s₂ = (φ₂.1 (u₀, 1)).1 := by rw [h2]
    rw [this, hτ₃]
  -- Step 4: quadratic phase gate ξ₄ killing (φ₃ (u₀, 1)).2
  set η₃ := (φ₃.1 (u₀, 1)).2
  obtain ⟨ξ₄, hξ₄⟩ := exists_quad_bichar_toChar_eq_of_order_eq_exponent u₀
    (hu₀_ord.trans hexp_M.symm) (by omega) η₃⁻¹
  let φ₄ : symplecticGroup M :=
    evalElementarySymplectic [liftableToElem (.quadPhase ξ₄)] * φ₃
  have hφ₄_u₀ : φ₄.1 (u₀, 1) = (u₀, 1) := by
    simp only [φ₄, symplectic_mul_apply, evalElementarySymplectic_singleton,
      liftableToElem_quadPhase, evalElementaryGate_quadPhase]
    have h3 : φ₃.1 (u₀, 1) = (u₀, η₃) := Prod.ext hφ₃_fst rfl
    rw [h3, cliffordToSymplectic_quadPhaseGate, hξ₄, inv_mul_cancel]
  -- Step 5a: automorphism τ₅ fixing u₀ and mapping η₄ ∘ τ₅⁻¹ = χ₀
  set η₄ := (φ₄.1 (1, χ₀)).2
  have hη₄_u₀ : η₄ u₀ = ζ := by
    have hpres := (mem_symplecticGroup_iff.mp φ₄.2) (u₀, 1) (1, χ₀)
    rw [hφ₄_u₀] at hpres
    rcases h4 : φ₄.1 (1, χ₀) with ⟨p₄, η₄'⟩
    have hη_eq : η₄' = η₄ := (congrArg Prod.snd h4).symm
    rw [h4, hη_eq, symplecticForm_apply, symplecticForm_apply] at hpres
    simp only [MonoidHom.one_apply, one_mul, hχ₀_u₀] at hpres
    exact inv_injective hpres
  have hη₄_H_pow : ∀ h : H, (η₄ (1, h)) ^ q = 1 := fun h ↦ by
    rw [← map_pow]
    have hh : ((1 : Multiplicative (ZMod q)), h) ^ q = 1 := by
      apply Prod.ext
      · change (1 : Multiplicative (ZMod q)) ^ q = 1; exact one_pow q
      · exact (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp) h
    rw [hh, map_one]
  have hex_k : ∀ h : H, ∃ k : ℕ, k < q ∧ ζ ^ k = η₄ (1, h) := fun h ↦ by
    have hc : (η₄ (1, h) : ℂ) ^ q = 1 := by simpa using congrArg Units.val (hη₄_H_pow h)
    obtain ⟨m, hm, hzm⟩ := hζ_prim.eq_pow_of_pow_eq_one hc
    exact ⟨m, hm, Units.ext (by simpa using hzm)⟩
  let fH_fun : H → Multiplicative (ZMod q) :=
    fun h ↦ Multiplicative.ofAdd ((Classical.choose (hex_k h) : ℕ) : ZMod q)
  have hfH_spec : ∀ h : H, ζ ^ (Multiplicative.toAdd (fH_fun h)).val = η₄ (1, h) := fun h ↦ by
    have hspec := Classical.choose_spec (hex_k h)
    simp only [fH_fun, toAdd_ofAdd, ZMod.val_natCast_of_lt hspec.1]
    exact hspec.2
  have hζ_inj : ∀ a b : Multiplicative (ZMod q),
      ζ ^ (Multiplicative.toAdd a).val = ζ ^ (Multiplicative.toAdd b).val → a = b := by
    intro a b hab
    have hc : (ζ : ℂ) ^ (Multiplicative.toAdd a).val = (ζ : ℂ) ^ (Multiplicative.toAdd b).val := by
      simpa using congrArg Units.val hab
    have hval := hζ_prim.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _))) hc
    exact Multiplicative.toAdd.injective (ZMod.val_injective q hval)
  let fH : H →* Multiplicative (ZMod q) :=
    { toFun := fH_fun
      map_one' := hζ_inj _ _ (by
        rw [hfH_spec]
        change η₄ (1 : M) = ζ ^ (0 : ZMod q).val
        simp)
      map_mul' := fun h₁ h₂ ↦ hζ_inj _ _ (by
        change ζ ^ (Multiplicative.toAdd (fH_fun (h₁ * h₂))).val =
          ζ ^ (Multiplicative.toAdd (fH_fun h₁) + Multiplicative.toAdd (fH_fun h₂)).val
        rw [ZMod.val_add, hζ_mod, pow_add, hfH_spec, hfH_spec, hfH_spec, ← map_mul]
        exact congrArg η₄ (Prod.ext (one_mul 1).symm rfl)) }
  let τ₅ : M ≃* M :=
    { toFun := fun p ↦ (p.1 * fH p.2, p.2)
      invFun := fun p ↦ (p.1 * (fH p.2)⁻¹, p.2)
      left_inv := fun ⟨a, h⟩ ↦ by apply Prod.ext <;> simp
      right_inv := fun ⟨a, h⟩ ↦ by apply Prod.ext <;> simp
      map_mul' := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ ↦ by
        apply Prod.ext
        · change a₁ * a₂ * fH (h₁ * h₂) = a₁ * fH h₁ * (a₂ * fH h₂)
          rw [map_mul]; ac_rfl
        · rfl }
  let φ₅ : symplecticGroup M :=
    evalElementarySymplectic [liftableToElem (.aut τ₅)] * φ₄
  have hφ₅_u₀ : φ₅.1 (u₀, 1) = (u₀, 1) := by
    simp only [φ₅, symplectic_mul_apply, evalElementarySymplectic_singleton,
      liftableToElem_aut, evalElementaryGate_aut, hφ₄_u₀, cliffordToSymplectic_autGate]
    apply Prod.ext
    · change (Multiplicative.ofAdd (1 : ZMod q) * fH 1, (1 : H)) = u₀
      simp [u₀]
    · apply MonoidHom.ext; intro p; simp
  have hφ₅_χ₀_snd : (φ₅.1 (1, χ₀)).2 = χ₀ := by
    simp only [φ₅, symplectic_mul_apply, evalElementarySymplectic_singleton,
      liftableToElem_aut, evalElementaryGate_aut]
    rcases h4 : φ₄.1 (1, χ₀) with ⟨p₄, η₄'⟩
    have hη_eq : η₄' = η₄ := (congrArg Prod.snd h4).symm
    rw [hη_eq, cliffordToSymplectic_autGate]
    apply MonoidHom.ext
    rintro ⟨a, h⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    change η₄ (a * (fH h)⁻¹, h) = ζ ^ (Multiplicative.toAdd a).val
    have hsplit : (a * (fH h)⁻¹, h) = (a, (1 : H)) * ((fH h)⁻¹, 1) * (1, h) := by
      apply Prod.ext <;> simp
    have hfirst : ∀ x : Multiplicative (ZMod q), η₄ (x, (1 : H)) =
        ζ ^ (Multiplicative.toAdd x).val := fun x ↦ by
      have hx : (x, (1 : H)) = u₀ ^ (Multiplicative.toAdd x).val := by
        apply Prod.ext
        · change x = (Multiplicative.ofAdd (1 : ZMod q)) ^ (Multiplicative.toAdd x).val
          apply Multiplicative.toAdd.injective; simp [← ofAdd_nsmul]
        · change (1 : H) = (1 : H) ^ (Multiplicative.toAdd x).val; exact (one_pow _).symm
      rw [hx, map_pow, hη₄_u₀]
    have hinv_fH : ((fH h)⁻¹, (1 : H)) = (fH h, (1 : H))⁻¹ := by
      apply Prod.ext <;> simp
    have hfH_apply : ∀ h : H, fH h = fH_fun h := fun _ ↦ rfl
    rw [hsplit, map_mul, map_mul, hinv_fH, map_inv, hfirst a, hfirst (fH h), hfH_apply, hfH_spec h,
      mul_assoc, inv_mul_cancel, mul_one]
  -- Step 5b: dualized quadratic phase gate F_{iM} S_{ξ₅} F_{\overline{iM}}
  set g₅ := (φ₅.1 (1, χ₀)).1
  have hiχ₀_ord : orderOf (iM χ₀) = Monoid.exponent M := by
    rw [MulEquiv.orderOf_eq, hχ₀_ord, hexp_M]
  obtain ⟨ξ₅, hξ₅⟩ := exists_quad_bichar_toChar_eq_of_order_eq_exponent (iM χ₀)
    hiχ₀_ord (by rw [hiχ₀_ord, hexp_M]; exact hq) (iM.symm g₅)
  let L₅b : List (LiftableGate M) :=
    [.fourierQuad ξM hξM, .quadPhase ξ₅, .fourierQuadInv ξM hξM]
  let L : List (LiftableGate M) :=
    L₅b ++ [.aut τ₅, .quadPhase ξ₄, .aut τ₃, .fourierQuad ξM hξM, .quadPhase ξ₁]
  let ψ : symplecticGroup M := evalElementarySymplectic (L.map liftableToElem) * φ
  have hψ_eq : ψ = evalElementarySymplectic (L₅b.map liftableToElem) * φ₅ := by
    simp only [ψ, L, φ₅, φ₄, φ₃, φ₂, List.map_append, evalElementarySymplectic_append, mul_assoc]
    congr 1
    have hsplit : ([LiftableGate.aut τ₅, .quadPhase ξ₄, .aut τ₃, .fourierQuad ξM hξM,
        .quadPhase ξ₁]).map liftableToElem =
        [liftableToElem (.aut τ₅)] ++ [liftableToElem (.quadPhase ξ₄)] ++
        [liftableToElem (.aut τ₃)] ++
        [liftableToElem (.fourierQuad ξM hξM), liftableToElem (.quadPhase ξ₁)] := rfl
    rw [hsplit, evalElementarySymplectic_append, evalElementarySymplectic_append,
      evalElementarySymplectic_append]
    simp only [mul_assoc]
  have hL₅b_map : L₅b.map liftableToElem =
      [.fourier iM, .quadPhase ξ₅, .fourier ((MulEquiv.inv (Char M)).trans iM)] := by
    simp [L₅b, iM]
  have hψ_u₀ : ψ.1 (u₀, 1) = (u₀, 1) := by
    rw [hψ_eq, symplectic_mul_apply, hL₅b_map, hφ₅_u₀,
      evalElementarySymplectic_dualizedQuad iM hiM ξ₅]
    have hb1 : ξ₅.bichar.toChar 1 = 1 := by
      apply MonoidHom.ext; intro y; simp
    simp [hb1]
  have hψ_χ₀ : ψ.1 (1, χ₀) = (1, χ₀) := by
    rw [hψ_eq, symplectic_mul_apply, hL₅b_map]
    have h5 : φ₅.1 (1, χ₀) = (g₅, χ₀) := Prod.ext rfl hφ₅_χ₀_snd
    rw [h5, evalElementarySymplectic_dualizedQuad iM hiM ξ₅, hξ₅, MulEquiv.apply_symm_apply,
      inv_mul_cancel]
  -- Step 6: Extract φH ∈ Sp(H) using symplecticity
  obtain ⟨φH, hψ_embed⟩ :=
    extract_right_symplectic_of_fixes_left q ζ hζ_prim χ₀ (fun _ _ ↦ rfl) ψ hψ_u₀ hψ_χ₀
  refine ⟨L, φH, ?_, hψ_embed⟩
  simp [L, L₅b]

/-! ### Full symplectic surjectivity with explicit $O(\log |G|)$ gate count -/

/-- Lifting a circuit for `embedSymplecticRight A B φ` directly to `A × B` with gate count
$\le 23 \lfloor \log_2 |B| \rfloor$. -/
private theorem exists_circuit_embedSymplecticRight :
    ∀ n : ℕ, ∀ (A B : Type*) [CommGroup A] [CommGroup B] [Fintype A] [Fintype B],
      Fintype.card B = n →
      ∀ φ : symplecticGroup B,
        ∃ L : List (ElementaryCliffordGate (A × B)),
          L.length ≤ 23 * Nat.log 2 (Fintype.card B) ∧
          evalElementarySymplectic L = embedSymplecticRight A B φ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B _ _ _ _ hcard φ
    by_cases htriv : n ≤ 1
    · have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have : Subsingleton (Char B) := ⟨fun χ₁ χ₂ ↦ by
        apply MonoidHom.ext; intro b
        rw [Subsingleton.elim b 1, map_one, map_one]⟩
      have hφ1 : φ = 1 := by
        apply Subtype.ext; apply MulEquiv.ext; intro p; exact Subsingleton.elim _ _
      exact ⟨[], by simp, by simp [hφ1]⟩
    · have hexp_gt : 1 < Monoid.exponent B := by
        by_contra hle
        obtain ⟨g₀, hg₀⟩ :=
          Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := B))
        have hpos : 0 < Monoid.exponent B :=
          hg₀ ▸ (Monoid.ExponentExists.of_finite (G := B)).orderOf_pos g₀
        have heq1 : Monoid.exponent B = 1 := by omega
        have : Subsingleton B := ⟨fun a b ↦ by
          have ha : a = 1 := by simpa [heq1] using Monoid.pow_exponent_eq_one a
          have hb : b = 1 := by simpa [heq1] using Monoid.pow_exponent_eq_one b
          rw [ha, hb]⟩
        have := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton B)
        omega
      obtain ⟨s, hs⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := B))
      obtain ⟨H, eB, _, _⟩ := split_maximal_order_element s hs
      classical
      set q₀ := orderOf s
      have hq₀_gt : 1 < q₀ := by rw [← hs] at hexp_gt; exact hexp_gt
      have : NeZero q₀ := ⟨by omega⟩
      have hexpH : Monoid.exponent H ∣ q₀ := by
        change Monoid.exponent H ∣ orderOf s
        have hord_s : orderOf s = Monoid.exponent B := hs
        rw [hord_s]
        exact Monoid.exponent_dvd_of_monoidHom H.subtype Subtype.val_injective
      have hcard_eq : Fintype.card B = q₀ * Fintype.card H := by
        rw [Fintype.card_congr eB.toEquiv, Fintype.card_prod]; simp [ZMod.card, q₀]
      have hH_pos : 0 < Fintype.card H := Fintype.card_pos
      have hH_lt : Fintype.card H < n := by
        rw [← hcard, hcard_eq]; exact lt_mul_of_one_lt_left hH_pos hq₀_gt
      have hlog_step : Nat.log 2 (Fintype.card H) + 1 ≤ Nat.log 2 (Fintype.card B) := by
        have hge : 2 * Fintype.card H ≤ Fintype.card B := by
          rw [hcard_eq]; exact Nat.mul_le_mul_right _ hq₀_gt
        have h1 : Nat.log 2 (Fintype.card H) + 1 = Nat.log 2 (2 * Fintype.card H) := by
          rw [mul_comm 2, Nat.log_mul_base (by norm_num) hH_pos.ne']
        exact h1 ▸ Nat.log_mono_right hge
      let M := Multiplicative (ZMod q₀) × H
      let φM : symplecticGroup M := symplecticEquiv eB φ
      obtain ⟨Lred, φH, hLred_cost, hLred_eq⟩ := symplectic_reduce_factor q₀ hq₀_gt hexpH φM
      let Linv : List (LiftableGate M) := Lred.reverse.map invLiftableGate
      have hLinv_cost : (Linv.map liftableCost).sum ≤ 23 := by
        have hcomp : liftableCost ∘ invLiftableGate = (liftableCost : LiftableGate M → ℕ) :=
          funext liftableCost_inv
        have h1 : (Linv.map liftableCost).sum = (Lred.map liftableCost).sum := by
          simp only [Linv, List.map_map, hcomp]
          rw [List.map_reverse, List.sum_reverse]
        omega
      have hLinv_symp : evalElementarySymplectic (Linv.map liftableToElem) =
          (evalElementarySymplectic (Lred.map liftableToElem))⁻¹ := by
        have haux : ∀ L : List (LiftableGate M),
            evalElementarySymplectic ((L.reverse.map invLiftableGate).map liftableToElem) =
              (evalElementarySymplectic (L.map liftableToElem))⁻¹ := by
          intro L
          induction L with
          | nil => simp
          | cons g rest ih' =>
            rw [List.reverse_cons, List.map_append, List.map_append,
              evalElementarySymplectic_append, ih', List.map_singleton, List.map_singleton,
              evalElementarySymplectic_invLiftable]
            conv_rhs => rw [List.map_cons, evalElementarySymplectic_cons, mul_inv_rev]
        exact haux Lred
      have hφM_eq : φM = evalElementarySymplectic (Linv.map liftableToElem) *
          embedSymplecticRight (Multiplicative (ZMod q₀)) H φH := by
        rw [hLinv_symp, ← hLred_eq, inv_mul_cancel_left]
      obtain ⟨L₁_AM, hL₁_len, hL₁_eq⟩ := lift_list_to_right (A := A) Linv
      obtain ⟨L₂_AZH, hL₂_len, hL₂_eq⟩ :=
        ih (Fintype.card H) hH_lt (A × Multiplicative (ZMod q₀)) H rfl φH
      let eAB_AM : A × B ≃* A × M := MulEquiv.prodCongr (MulEquiv.refl A) eB
      let eAM_AZH : A × M ≃* (A × Multiplicative (ZMod q₀)) × H :=
        (MulEquiv.prodAssoc (M := A) (N := Multiplicative (ZMod q₀)) (P := H)).symm
      let eAB_AZH : A × B ≃* (A × Multiplicative (ZMod q₀)) × H := eAB_AM.trans eAM_AZH
      let L₁ : List (ElementaryCliffordGate (A × B)) := L₁_AM.map (transportElementaryGate eAB_AM)
      let L₂ : List (ElementaryCliffordGate (A × B)) := L₂_AZH.map (transportElementaryGate eAB_AZH)
      refine ⟨L₁ ++ L₂, ?_, ?_⟩
      · simp only [L₁, L₂, List.length_append, List.length_map]
        omega
      · rw [evalElementarySymplectic_append, evalElementarySymplectic_transport,
          evalElementarySymplectic_transport, hL₁_eq, hL₂_eq]
        have hcomp_assoc :
            (symplecticEquiv eAB_AZH).symm
              (embedSymplecticRight (A × Multiplicative (ZMod q₀)) H φH) =
            (symplecticEquiv eAB_AM).symm
              (embedSymplecticRight A M
                (embedSymplecticRight (Multiplicative (ZMod q₀)) H φH)) := by
          apply Subtype.ext; apply MulEquiv.ext
          rintro ⟨⟨a, b⟩, χ⟩
          let χA := (charProdEquiv A B χ).1
          let χB := (charProdEquiv A B χ).2
          have hχ : χ = (charProdEquiv A B).symm (χA, χB) := (MulEquiv.symm_apply_apply _ χ).symm
          rcases hbe : eB b with ⟨z, h⟩
          let χM := charCongr eB χB
          let χZ := (charProdEquiv (Multiplicative (ZMod q₀)) H χM).1
          let χH := (charProdEquiv (Multiplicative (ZMod q₀)) H χM).2
          have hχM : χM = (charProdEquiv (Multiplicative (ZMod q₀)) H).symm (χZ, χH) :=
            (MulEquiv.symm_apply_apply _ χM).symm
          have hchar_AM : charCongr eAB_AM χ = (charProdEquiv A M).symm (χA, χM) := by
            rw [hχ]; apply MonoidHom.ext; rintro ⟨a', m'⟩
            rw [charCongr_apply, charProdEquiv_symm_apply]
            have hsymm : eAB_AM.symm (a', m') = (a', eB.symm m') := rfl
            rw [hsymm, charProdEquiv_symm_apply, show χM m' = χB (eB.symm m') from
              charCongr_apply eB χB m']
          have hchar_AZH : charCongr eAB_AZH χ =
              (charProdEquiv (A × Multiplicative (ZMod q₀)) H).symm
                ((charProdEquiv A (Multiplicative (ZMod q₀))).symm (χA, χZ), χH) := by
            rw [hχ]; apply MonoidHom.ext; rintro ⟨⟨a', z'⟩, h'⟩
            rw [charCongr_apply, charProdEquiv_symm_apply, charProdEquiv_symm_apply]
            have hsymm : eAB_AZH.symm ((a', z'), h') = (a', eB.symm (z', h')) := rfl
            rw [hsymm, charProdEquiv_symm_apply]
            have hm : χB (eB.symm (z', h')) = χZ z' * χH h' := by
              rw [← charCongr_apply eB χB (z', h')]
              change χM (z', h') = χZ z' * χH h'
              rw [hχM, charProdEquiv_symm_apply]
            rw [hm, mul_assoc]
          rcases hφH_eq : φH.1 (h, χH) with ⟨h', χH'⟩
          rw [symplecticEquiv_symm_apply, symplecticEquiv_symm_apply, hchar_AZH, hchar_AM]
          have he1 : eAB_AZH (a, b) = ((a, z), h) := by
            change ((a, (eB b).1), (eB b).2) = ((a, z), h); rw [hbe]
          have he2 : eAB_AM (a, b) = (a, (z, h)) := by
            change (a, eB b) = (a, (z, h)); rw [hbe]
          rw [he1, he2, embedSymplecticRight_apply, embedSymplecticRight_apply, hχM,
            embedSymplecticRight_apply, hφH_eq]
          apply Prod.ext
          · rfl
          · apply MonoidHom.ext; rintro ⟨a', b'⟩
            dsimp only
            rw [charCongr_symm_apply, charCongr_symm_apply]
            have ha1 : eAB_AZH (a', b') = ((a', (eB b').1), (eB b').2) := rfl
            have ha2 : eAB_AM (a', b') = (a', eB b') := rfl
            rw [ha1, ha2, charProdEquiv_symm_apply, charProdEquiv_symm_apply,
              charProdEquiv_symm_apply]
            have hb_eta : eB b' = ((eB b').1, (eB b').2) := rfl
            rw [hb_eta, charProdEquiv_symm_apply, mul_assoc]
        rw [hcomp_assoc, ← map_mul, ← map_mul, ← hφM_eq]
        apply Subtype.ext; apply MulEquiv.ext
        rintro ⟨⟨a, b⟩, χ⟩
        let χA := (charProdEquiv A B χ).1
        let χB := (charProdEquiv A B χ).2
        have hχ : χ = (charProdEquiv A B).symm (χA, χB) := (MulEquiv.symm_apply_apply _ χ).symm
        have hchar_AM : charCongr eAB_AM χ = (charProdEquiv A M).symm (χA, charCongr eB χB) := by
          rw [hχ]; apply MonoidHom.ext; rintro ⟨a', m'⟩
          rw [charCongr_apply, charProdEquiv_symm_apply]
          have hsymm : eAB_AM.symm (a', m') = (a', eB.symm m') := rfl
          rw [hsymm, charProdEquiv_symm_apply, charCongr_apply]
        rw [symplecticEquiv_symm_apply, hchar_AM]
        have he1 : eAB_AM (a, b) = (a, eB b) := rfl
        rw [he1, embedSymplecticRight_apply]
        have hφM_apply : φM.1 (eB b, charCongr eB χB) =
            (eB (φ.1 (b, χB)).1, charCongr eB (φ.1 (b, χB)).2) := by
          simp [φM]
        rw [hφM_apply, hχ, embedSymplecticRight_apply]
        apply Prod.ext
        · change (a, eB.symm (eB (φ.1 (b, χB)).1)) = (a, (φ.1 (b, χB)).1)
          rw [MulEquiv.symm_apply_apply]
        · apply MonoidHom.ext; rintro ⟨a', b'⟩
          dsimp only
          rw [charCongr_symm_apply, charProdEquiv_symm_apply]
          have ha2 : eAB_AM (a', b') = (a', eB b') := rfl
          rw [ha2, charProdEquiv_symm_apply, charCongr_apply, MulEquiv.symm_apply_apply]

/-- Surjectivity of $\mathrm{Cliff}(G) \to \mathrm{Sp}(G)$ with explicit $O(\log |G|)$
elementary circuit length: every $\varphi \in \mathrm{Sp}(G)$ is realized by an elementary
Clifford circuit of length at most $23 \lfloor \log_2 |G| \rfloor$. -/
public theorem exists_circuit_symplectic {G : Type*} [CommGroup G] [Fintype G]
    (φ : symplecticGroup G) :
    ∃ L : List (ElementaryCliffordGate G),
      L.length ≤ 23 * Nat.log 2 (Fintype.card G) ∧
      evalElementarySymplectic L = φ := by
  obtain ⟨L_PG, hlen, heq⟩ :=
    exists_circuit_embedSymplecticRight (Fintype.card G) Unit G rfl φ
  let e : G ≃* Unit × G :=
    { toFun := fun g ↦ ((), g)
      invFun := Prod.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨u, _⟩ ↦ by cases u; rfl
      map_mul' := fun _ _ ↦ rfl }
  refine ⟨L_PG.map (transportElementaryGate e), by simpa using hlen, ?_⟩
  rw [evalElementarySymplectic_transport, heq]
  apply Subtype.ext; apply MulEquiv.ext
  rintro ⟨g, χ⟩
  have hchar : charCongr e χ = (charProdEquiv Unit G).symm (1, χ) := by
    apply MonoidHom.ext; rintro ⟨u, g'⟩
    cases u
    rw [charCongr_apply, charProdEquiv_symm_apply]
    simp [e]
  rw [symplecticEquiv_symm_apply, hchar]
  have he1 : e g = ((), g) := rfl
  rw [he1, embedSymplecticRight_apply]
  apply Prod.ext
  · rfl
  · apply MonoidHom.ext; intro g'
    dsimp only
    rw [charCongr_symm_apply]
    have hg : e g' = ((), g') := rfl
    rw [hg, charProdEquiv_symm_apply]
    simp

/-- Section 7: The homomorphism $\mathrm{Cliff}(G) \to \mathrm{Sp}(G)$ is surjective,
completing the short exact sequence
$1 \to \mathrm{Pauli}(G) \to \mathrm{Cliff}(G) \to \mathrm{Sp}(G) \to 1$. -/
public theorem cliffordToSymplectic_surjective (G : Type*) [CommGroup G] [Fintype G] :
    Function.Surjective (cliffordToSymplectic G) := by
  intro φ
  obtain ⟨L, _, hL⟩ := exists_circuit_symplectic φ
  exact ⟨⟨evalElementaryCircuit L, evalElementaryCircuit_mem_cliffordGroup L⟩,
    (cliffordToSymplectic_evalElementaryCircuit L).trans hL⟩

/-- Theorem `main-theorem-1` (`main.tex:316-317, 630-785`): for every finite abelian group $G$,
every Clifford operator $U \in \mathrm{Cliff}(G)$ decomposes (up to global phase) as a product of
at most $23 \lfloor \log_2 |G| \rfloor + 4$ elementary gates from
$\{A_\tau, S_\xi, \mathcal{F}_i\}$. -/
public theorem clifford_generating_set_theorem {G : Type*} [CommGroup G] [Fintype G]
    (U : UnitaryOp G) (hU : U ∈ cliffordGroup G) :
    ∃ (ω : Circle) (L : List (ElementaryCliffordGate G)),
      L.length ≤ 23 * Nat.log 2 (Fintype.card G) + 4 ∧
      U = phaseOp ω * evalElementaryCircuit L := by
  let U' : cliffordGroup G := ⟨U, hU⟩
  obtain ⟨L₁, hL₁_len, hL₁_eq⟩ := exists_circuit_symplectic (cliffordToSymplectic G U')
  let V : cliffordGroup G :=
    ⟨evalElementaryCircuit L₁, evalElementaryCircuit_mem_cliffordGroup L₁⟩
  have hker : V⁻¹ * U' ∈ (cliffordToSymplectic G).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    have hV : cliffordToSymplectic G V = cliffordToSymplectic G U' :=
      (cliffordToSymplectic_evalElementaryCircuit L₁).trans hL₁_eq
    rw [hV, inv_mul_cancel]
  rw [(short_exact_pauli_clifford_symplectic G).2] at hker
  obtain ⟨⟨P, hP⟩, hP_eq⟩ := hker
  obtain ⟨ω, L₂, hL₂_len, hP_circ⟩ := exists_circuit_pauli P hP
  refine ⟨ω, L₁ ++ L₂, by simp; omega, ?_⟩
  have hVU : V.1⁻¹ * U = P := (congrArg Subtype.val hP_eq.symm).trans (pauliIncl_apply ⟨P, hP⟩)
  have hU_eq : U = evalElementaryCircuit L₁ * P := by
    calc U = V.1 * (V.1⁻¹ * U) := by simp
      _ = evalElementaryCircuit L₁ * P := by rw [hVU]
  rw [hU_eq, hP_circ, evalElementaryCircuit_append, ← mul_assoc,
    ← phaseOp_comm ω (evalElementaryCircuit L₁), mul_assoc]

end Papers.arxiv_2402_13994
