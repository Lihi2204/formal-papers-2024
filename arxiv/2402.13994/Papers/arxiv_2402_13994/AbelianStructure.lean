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

public import Papers.arxiv_2402_13994.Gates
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.DirectSum.Finsupp

/-!
# Finite Abelian Group Structure for Clifford Circuit Decomposition

This module provides the structural finite abelian group theory used in the proofs of
Theorem `main-theorem-1`, Theorem `main-theorem-2`, and the Generalized Gottesman–Knill theorem
in `arXiv:2402.13994`.

## Main results

- `Papers.arxiv_2402_13994.exists_gcd_add_mul_eq_gcd_three`: stable-range-1 greatest common
  divisor reduction ($\gcd(b + k a, q) = \gcd(a, b, q)$).
- `Papers.arxiv_2402_13994.split_maximal_order_element`: any element $s \in G$ of order
  $\exp(G)$ generates a direct factor $G \simeq \mathbb{Z}_{\exp(G)} \times H$.
- `Papers.arxiv_2402_13994.exists_invariant_factor_equiv`: invariant-factor decomposition
  $G \simeq \prod_{k=0}^{d-1} \mathbb{Z}_{q_k}$ with $1 < q_k$, $q_{k+1} \mid q_k$, and
  $d \le \lfloor \log_2 |G| \rfloor$.
- `Papers.arxiv_2402_13994.mulEquiv_of_prod_mulEquiv_left`: cancellation of direct factors for
  finite abelian groups ($Z \times K \simeq Z \times H \implies K \simeq H$).
- `Papers.arxiv_2402_13994.exists_aut_map_maximal_order`: transitivity of $\mathrm{Aut}(G)$ on
  elements of order $\exp(G)$ in $\mathbb{Z}_q \times H$ ($\exp(H) \mid q$).
- `Papers.arxiv_2402_13994.exists_nonDegenerate_quad` and
  `Papers.arxiv_2402_13994.exists_isSymmetricDualIso`: existence of a non-degenerate quadratic
  form and a symmetric dual isomorphism on every finite abelian group.
-/

public section

namespace Papers.arxiv_2402_13994

/-! ### Stable-range-1 gcd reduction -/

/-- Stable-range-1 lemma for $\mathbb{Z}/q\mathbb{Z}$: for all $a, b, q \in \mathbb{N}$ with
$q > 0$, there exists $k \in \mathbb{N}$ such that $\gcd(b + ka, q) = \gcd(a, b, q)$. -/
public theorem exists_gcd_add_mul_eq_gcd_three (a b q : ℕ) (hq : 0 < q) :
    ∃ k : ℕ, Nat.gcd (b + k * a) q = Nat.gcd (Nat.gcd a b) q := by
  set g := Nat.gcd (Nat.gcd a b) q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have hga : g ∣ a := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hgq : g ∣ q := Nat.gcd_dvd_right _ _
  obtain ⟨a', ha'⟩ := hga
  obtain ⟨b', hb'⟩ := hgb
  obtain ⟨q', hq'⟩ := hgq
  have hq'_ne : q' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq'
    omega
  have hcop : Nat.gcd (Nat.gcd a' b') q' = 1 := by
    have hmul : g * Nat.gcd (Nat.gcd a' b') q' = g * 1 := by
      rw [mul_one, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← ha', ← hb', ← hq']
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  let S : Finset ℕ := q'.primeFactors.filter (fun p ↦ ¬ p ∣ b')
  let k : ℕ := ∏ p ∈ S, p
  have hk_cop : Nat.Coprime (b' + k * a') q' := by
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
    have hp_mem : p ∈ q'.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp2, hq'_ne⟩
    by_cases hpb' : p ∣ b'
    · have hpka' : p ∣ k * a' := (Nat.dvd_add_right hpb').mp hp1
      rcases hp.dvd_mul.mp hpka' with hpk | hpa'
      · have hdvd_prod : ∀ t : Finset ℕ, p ∣ ∏ r ∈ t, r → ∃ r ∈ t, p ∣ r := by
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
        obtain ⟨r, hrS, hpr⟩ := hdvd_prod S hpk
        have hr_mem : r ∈ q'.primeFactors := (Finset.mem_filter.mp hrS).1
        have hr_prime : r.Prime := (Nat.mem_primeFactors.mp hr_mem).1
        have hr_not : ¬ r ∣ b' := (Finset.mem_filter.mp hrS).2
        have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr
        exact hr_not (heq ▸ hpb')
      · have hdiv : p ∣ Nat.gcd (Nat.gcd a' b') q' :=
          Nat.dvd_gcd (Nat.dvd_gcd hpa' hpb') hp2
        rw [hcop] at hdiv
        exact hp.not_dvd_one hdiv
    · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp_mem, hpb'⟩
      have hpk : p ∣ k := Finset.dvd_prod_of_mem _ hpS
      have hpb_dvd : p ∣ b' := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpk a')).mp hp1
      exact hpb' hpb_dvd
  refine ⟨k, ?_⟩
  have h1 : b + k * a = g * (b' + k * a') := by rw [hb', ha']; ring
  rw [h1, hq', Nat.gcd_mul_left, hk_cop.gcd_eq_one, mul_one]

/-! ### Splitting maximal-order elements & invariant-factor decomposition -/

/-- Any element $s \in G$ of a finite abelian group whose order equals $\exp(G)$ generates a
direct summand: $G \simeq \mathbb{Z}_{\mathrm{ord}(s)} \times H$ sending $s \mapsto (1, 1)$. -/
public theorem split_maximal_order_element {G : Type*} [CommGroup G] [Finite G]
    (s : G) (hs : orderOf s = Monoid.exponent G) :
    ∃ (H : Subgroup G) (e : G ≃* Multiplicative (ZMod (orderOf s)) × H),
      e s = (Multiplicative.ofAdd (1 : ZMod (orderOf s)), 1) ∧
      ∀ h : H, e h.1 = (1, h) := by
  let _ := Fintype.ofFinite G
  set q := orderOf s
  have hq_pos : 0 < q := (Monoid.ExponentExists.of_finite (G := G)).orderOf_pos s
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have : NeZero q := ⟨hq_ne⟩
  have hspow : s ^ q = 1 := pow_orderOf_eq_one s
  have hpow_mod : ∀ n : ℕ, s ^ (n % q) = s ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n q]
    rw [pow_add, pow_mul, hspow, one_pow, one_mul]
  let S : Subgroup G := Subgroup.zpowers s
  let φ : Multiplicative (ZMod q) →* S :=
    { toFun := fun x ↦ ⟨s ^ (Multiplicative.toAdd x).val, Subgroup.npow_mem_zpowers s _⟩
      map_one' := by
        apply Subtype.ext
        change s ^ (0 : ZMod q).val = 1
        simp
      map_mul' := fun x y ↦ by
        apply Subtype.ext
        change s ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          s ^ (Multiplicative.toAdd x).val * s ^ (Multiplicative.toAdd y).val
        rw [ZMod.val_add, hpow_mod, pow_add] }
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have heq : s ^ (Multiplicative.toAdd x).val = s ^ (Multiplicative.toAdd y).val :=
        congrArg Subtype.val hxy
      have hxlt : (Multiplicative.toAdd x).val < q := ZMod.val_lt _
      have hylt : (Multiplicative.toAdd y).val < q := ZMod.val_lt _
      have hval : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
        rcases le_total (Multiplicative.toAdd x).val (Multiplicative.toAdd y).val with hle | hle
        · have hsub : s ^ ((Multiplicative.toAdd y).val - (Multiplicative.toAdd x).val) = 1 := by
            have h1 : s ^ (Multiplicative.toAdd x).val *
                s ^ ((Multiplicative.toAdd y).val - (Multiplicative.toAdd x).val) =
                s ^ (Multiplicative.toAdd x).val * 1 := by
              rw [← pow_add, Nat.add_sub_of_le hle, heq, mul_one]
            exact mul_left_cancel h1
          have hdvd : q ∣ (Multiplicative.toAdd y).val - (Multiplicative.toAdd x).val :=
            orderOf_dvd_iff_pow_eq_one.mpr hsub
          have hzero : (Multiplicative.toAdd y).val - (Multiplicative.toAdd x).val = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          omega
        · have hsub : s ^ ((Multiplicative.toAdd x).val - (Multiplicative.toAdd y).val) = 1 := by
            have h1 : s ^ (Multiplicative.toAdd y).val *
                s ^ ((Multiplicative.toAdd x).val - (Multiplicative.toAdd y).val) =
                s ^ (Multiplicative.toAdd y).val * 1 := by
              rw [← pow_add, Nat.add_sub_of_le hle, heq, mul_one]
            exact mul_left_cancel h1
          have hdvd : q ∣ (Multiplicative.toAdd x).val - (Multiplicative.toAdd y).val :=
            orderOf_dvd_iff_pow_eq_one.mpr hsub
          have hzero : (Multiplicative.toAdd x).val - (Multiplicative.toAdd y).val = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          omega
      exact Multiplicative.toAdd.injective (ZMod.val_injective q hval)
    · rintro ⟨g, hg⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      have hmod_nonneg : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (by exact_mod_cast hq_ne)
      have hmod_lt : m % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hq_pos)
      let k : ℕ := (m % (q : ℤ)).toNat
      have hk_lt : k < q := by
        have hk_eq : (k : ℤ) = m % (q : ℤ) := Int.toNat_of_nonneg hmod_nonneg
        omega
      refine ⟨Multiplicative.ofAdd (k : ZMod q), ?_⟩
      apply Subtype.ext
      change s ^ ((k : ZMod q).val) = s ^ m
      rw [ZMod.val_natCast_of_lt hk_lt, ← zpow_natCast]
      have hdiv : m = (q : ℤ) * (m / (q : ℤ)) + m % (q : ℤ) := by
        have := Int.emod_add_mul_ediv m q
        linarith
      have hk_eq : (k : ℤ) = m % (q : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      rw [hk_eq]
      conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hspow, one_zpow, one_mul]
  let eS : Multiplicative (ZMod q) ≃* S := MulEquiv.ofBijective φ hφ_bij
  let ζ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / q)) (Complex.exp_ne_zero _)
  have hζ_prim : IsPrimitiveRoot (ζ : ℂ) q := Complex.isPrimitiveRoot_exp q hq_ne
  have hζ_pow : ζ ^ q = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact hζ_prim.pow_eq_one
  have hζ_mod : ∀ n : ℕ, ζ ^ (n % q) = ζ ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n q]
    rw [pow_add, pow_mul, hζ_pow, one_pow, one_mul]
  let χ₀ : Char S :=
    { toFun := fun x ↦ ζ ^ (Multiplicative.toAdd (eS.symm x)).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [map_mul]
        change ζ ^ (Multiplicative.toAdd (eS.symm x) + Multiplicative.toAdd (eS.symm y)).val = _
        rw [ZMod.val_add, hζ_mod, pow_add] }
  have hχ₀_inj : Function.Injective χ₀ := by
    intro x y hxy
    have hc : (ζ : ℂ) ^ (Multiplicative.toAdd (eS.symm x)).val =
        (ζ : ℂ) ^ (Multiplicative.toAdd (eS.symm y)).val := by
      simpa [χ₀] using congrArg Units.val hxy
    have hval := hζ_prim.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt (Multiplicative.toAdd (eS.symm x)))))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt (Multiplicative.toAdd (eS.symm y)))))
      hc
    exact eS.symm.injective (Multiplicative.toAdd.injective (ZMod.val_injective q hval))
  have hχ₀_roots : ∀ z : ℂˣ, z ^ q = 1 → ∃ x : S, χ₀ x = z := by
    intro z hz
    have hzc : (z : ℂ) ^ q = 1 := by simpa using congrArg Units.val hz
    obtain ⟨k, hk, hzk⟩ := hζ_prim.eq_pow_of_pow_eq_one hzc
    refine ⟨eS (Multiplicative.ofAdd (k : ZMod q)), ?_⟩
    apply Units.ext
    simp only [χ₀, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.symm_apply_apply, toAdd_ofAdd,
      ZMod.val_natCast_of_lt hk, Units.val_pow_eq_pow_val]
    exact hzk
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) := hasEnoughRootsOfUnity_complex_exponent G
  obtain ⟨χ, hχ⟩ := MonoidHom.domRestrict_surjective (G := G) (M := ℂ) S χ₀
  have hχ_res : ∀ x : S, χ x.1 = χ₀ x := fun x ↦ congrArg (fun f : Char S ↦ f x) hχ
  have himg : ∀ g : G, ∃ x : S, χ₀ x = χ g := by
    intro g
    apply hχ₀_roots
    rw [← map_pow, hs, Monoid.pow_exponent_eq_one, map_one]
  let rFun : G → S := fun g ↦ Classical.choose (himg g)
  have hr_spec : ∀ g : G, χ₀ (rFun g) = χ g := fun g ↦ Classical.choose_spec (himg g)
  let r : G →* S :=
    { toFun := rFun
      map_one' := hχ₀_inj (by rw [hr_spec, map_one, map_one])
      map_mul' := fun g₁ g₂ ↦ hχ₀_inj (by rw [hr_spec, map_mul, map_mul, hr_spec, hr_spec]) }
  have hr_idem : ∀ x : S, r x.1 = x := fun x ↦ hχ₀_inj (by
    change χ₀ (rFun x.1) = χ₀ x
    rw [hr_spec, hχ_res])
  let H : Subgroup G := r.ker
  let e : G ≃* Multiplicative (ZMod q) × H :=
    { toFun := fun g ↦ (eS.symm (r g), ⟨g * (r g).1⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hr_idem, mul_inv_cancel]⟩)
      invFun := fun p ↦ (eS p.1).1 * p.2.1
      left_inv := fun g ↦ by
        change (eS (eS.symm (r g))).1 * (g * (r g).1⁻¹) = g
        rw [MulEquiv.apply_symm_apply]
        calc (r g).1 * (g * (r g).1⁻¹) = g * ((r g).1 * (r g).1⁻¹) := by ac_rfl
          _ = g := by simp
      right_inv := fun p ↦ by
        rcases p with ⟨a, ⟨h, hh⟩⟩
        have hr_prod : r ((eS a).1 * h) = eS a := by
          rw [map_mul, hr_idem, MonoidHom.mem_ker.mp hh, mul_one]
        apply Prod.ext
        · change eS.symm (r ((eS a).1 * h)) = a
          rw [hr_prod, MulEquiv.symm_apply_apply]
        · apply Subtype.ext
          change (eS a).1 * h * (r ((eS a).1 * h)).1⁻¹ = h
          rw [hr_prod]
          calc (eS a).1 * h * (eS a).1⁻¹ = h * ((eS a).1 * (eS a).1⁻¹) := by ac_rfl
            _ = h := by simp
      map_mul' := fun g₁ g₂ ↦ by
        apply Prod.ext
        · simp [map_mul]
        · apply Subtype.ext
          change (g₁ * g₂) * (r (g₁ * g₂)).1⁻¹ = (g₁ * (r g₁).1⁻¹) * (g₂ * (r g₂).1⁻¹)
          rw [map_mul, Subgroup.coe_mul, mul_inv]
          ac_rfl }
  have hes_one : eS (Multiplicative.ofAdd (1 : ZMod q)) = ⟨s, Subgroup.mem_zpowers s⟩ := by
    apply Subtype.ext
    change s ^ (1 : ZMod q).val = s
    by_cases hq1 : q = 1
    · have hs1 : s = 1 := orderOf_eq_one_iff.mp hq1
      rw [hs1, one_pow]
    · have h1lt : 1 < q := by omega
      have hval1 : (1 : ZMod q).val = 1 := ZMod.val_one'' hq1
      rw [hval1, pow_one]
  refine ⟨H, e, ?_, ?_⟩
  · apply Prod.ext
    · change eS.symm (r (⟨s, Subgroup.mem_zpowers s⟩ : S).1) =
        Multiplicative.ofAdd (1 : ZMod q)
      rw [hr_idem, ← hes_one, MulEquiv.symm_apply_apply]
    · apply Subtype.ext
      change s * (r (⟨s, Subgroup.mem_zpowers s⟩ : S).1).1⁻¹ = 1
      rw [hr_idem, mul_inv_cancel]
  · intro ⟨h, hh⟩
    apply Prod.ext
    · change eS.symm (r h) = 1
      rw [MonoidHom.mem_ker.mp hh, map_one]
    · apply Subtype.ext
      change h * (r h).1⁻¹ = h
      rw [MonoidHom.mem_ker.mp hh, OneMemClass.coe_one, inv_one, mul_one]

/-- Invariant-factor decomposition of any finite abelian group:
$G \simeq \prod_{k=0}^{d-1} \mathbb{Z}_{q_k}$ with $1 < q_k$, $q_{k+1} \mid q_k$, and
$d \le \lfloor \log_2 |G| \rfloor$. -/
public theorem exists_invariant_factor_equiv (G : Type*) [CommGroup G] [Fintype G] :
    ∃ (d : ℕ) (q : Fin d → ℕ),
      (∀ k : Fin d, 1 < q k) ∧
      (∀ (k : Fin d) (hk : k.1 + 1 < d), q ⟨k.1 + 1, hk⟩ ∣ q k) ∧
      d ≤ Nat.log 2 (Fintype.card G) ∧
      Nonempty (G ≃* ((k : Fin d) → Multiplicative (ZMod (q k)))) := by
  suffices hmain : ∀ n : ℕ, ∀ (A : Type u_1) [CommGroup A] [Fintype A], Fintype.card A = n →
      ∃ (d : ℕ) (q : Fin d → ℕ),
        (∀ k : Fin d, 1 < q k) ∧
        (∀ (k : Fin d) (hk : k.1 + 1 < d), q ⟨k.1 + 1, hk⟩ ∣ q k) ∧
        d ≤ Nat.log 2 (Fintype.card A) ∧
        Nonempty (A ≃* ((k : Fin d) → Multiplicative (ZMod (q k)))) by
    exact hmain (Fintype.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ hcard
    by_cases htriv : n ≤ 1
    · have hcard1 : Fintype.card A = 1 := by
        have := Fintype.card_pos (α := A); omega
      have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, Nat.zero_le _, ⟨?_⟩⟩
      exact
        { toFun := fun _ k ↦ k.elim0
          invFun := fun _ ↦ 1
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun f ↦ funext fun k ↦ k.elim0
          map_mul' := fun _ _ ↦ funext fun k ↦ k.elim0 }
    · have hn_gt : 1 < n := by omega
      have hexp_gt : 1 < Monoid.exponent A := by
        by_contra hle
        obtain ⟨g₀, hg₀⟩ :=
          Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := A))
        have hpos : 0 < Monoid.exponent A :=
          hg₀ ▸ (Monoid.ExponentExists.of_finite (G := A)).orderOf_pos g₀
        have heq1 : Monoid.exponent A = 1 := by omega
        have : Subsingleton A := ⟨fun a b ↦ by
          have ha : a = 1 := by simpa [heq1] using Monoid.pow_exponent_eq_one a
          have hb : b = 1 := by simpa [heq1] using Monoid.pow_exponent_eq_one b
          rw [ha, hb]⟩
        have := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton A)
        omega
      obtain ⟨s, hs⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := A))
      obtain ⟨H, e, _, _⟩ := split_maximal_order_element s hs
      classical
      let q₀ : ℕ := orderOf s
      have hq₀_gt : 1 < q₀ := by rw [← hs] at hexp_gt; exact hexp_gt
      have : NeZero q₀ := ⟨by omega⟩
      have hcard_eq : Fintype.card A = q₀ * Fintype.card H := by
        rw [Fintype.card_congr e.toEquiv, Fintype.card_prod]
        simp [ZMod.card, q₀]
      have hH_pos : 0 < Fintype.card H := Fintype.card_pos
      have hH_lt : Fintype.card H < n := by
        rw [← hcard, hcard_eq]
        exact lt_mul_of_one_lt_left hH_pos hq₀_gt
      obtain ⟨d', q', hq'_gt, hq'_dvd, hd'_le, ⟨eH⟩⟩ := ih (Fintype.card H) hH_lt H rfl
      let q : Fin (d' + 1) → ℕ := Fin.cons q₀ q'
      have hq_gt : ∀ k : Fin (d' + 1), 1 < q k :=
        Fin.cases hq₀_gt hq'_gt
      have hq_dvd : ∀ (k : Fin (d' + 1)) (hk : k.1 + 1 < d' + 1), q ⟨k.1 + 1, hk⟩ ∣ q k := by
        intro k
        refine Fin.cases ?_ ?_ k
        · intro hk'
          have h0_lt : 0 < d' := by omega
          have hexpH_dvd : Monoid.exponent H ∣ q₀ := by
            change Monoid.exponent H ∣ orderOf s
            rw [hs]
            exact Monoid.exponent_dvd_of_monoidHom H.subtype Subtype.val_injective
          have hq'0_dvd : q' ⟨0, h0_lt⟩ ∣ Monoid.exponent H := by
            have : NeZero (q' ⟨0, h0_lt⟩) := ⟨by have := hq'_gt ⟨0, h0_lt⟩; omega⟩
            let gen : (j : Fin d') → Multiplicative (ZMod (q' j)) :=
              Pi.mulSingle ⟨0, h0_lt⟩ (Multiplicative.ofAdd (1 : ZMod (q' ⟨0, h0_lt⟩)))
            have hord : orderOf gen = q' ⟨0, h0_lt⟩ := by
              rw [orderOf_eq_iff (by have := hq'_gt ⟨0, h0_lt⟩; omega)]
              refine ⟨?_, ?_⟩
              · ext j
                by_cases hj : j = ⟨0, h0_lt⟩
                · subst hj
                  simp [gen, ← ofAdd_nsmul]
                · simp [gen, Pi.mulSingle_eq_of_ne hj]
              · intro m hm_lt hm_pos hpow
                have h0 := congrArg (fun f ↦ Multiplicative.toAdd (f ⟨0, h0_lt⟩)) hpow
                simp only [gen, Pi.pow_apply, Pi.mulSingle_eq_same, toAdd_pow, toAdd_ofAdd,
                  nsmul_eq_mul, mul_one, Pi.one_apply, toAdd_one] at h0
                have hdvd0 : q' ⟨0, h0_lt⟩ ∣ m := (ZMod.natCast_eq_zero_iff _ _).mp h0
                have hzero : m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd0 hm_lt
                omega
            rw [← hord, Monoid.exponent_eq_of_mulEquiv eH]
            exact orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one gen)
          exact dvd_trans hq'0_dvd hexpH_dvd
        · intro j hj
          exact hq'_dvd j (by simpa using hj)
      have hd_le : d' + 1 ≤ Nat.log 2 (Fintype.card A) := by
        have hge : 2 * Fintype.card H ≤ Fintype.card A := by
          rw [hcard_eq]
          exact Nat.mul_le_mul_right _ hq₀_gt
        have hlog1 : Nat.log 2 (Fintype.card H) + 1 = Nat.log 2 (2 * Fintype.card H) := by
          rw [mul_comm 2, Nat.log_mul_base (by norm_num) hH_pos.ne']
        have hlog2 : Nat.log 2 (2 * Fintype.card H) ≤ Nat.log 2 (Fintype.card A) :=
          Nat.log_mono_right hge
        omega
      let eCons : Multiplicative (ZMod q₀) × ((j : Fin d') → Multiplicative (ZMod (q' j))) ≃*
          ((k : Fin (d' + 1)) → Multiplicative (ZMod (q k))) :=
        { toFun := fun p ↦ Fin.cons (α := fun k ↦ Multiplicative (ZMod (q k))) p.1 p.2
          invFun := fun f ↦ (f 0, fun j ↦ f j.succ)
          left_inv := fun ⟨a, f⟩ ↦ by
            apply Prod.ext
            · rfl
            · funext j; rfl
          right_inv := fun f ↦ by
            funext k
            refine Fin.cases rfl (fun j ↦ rfl) k
          map_mul' := fun p₁ p₂ ↦ by
            funext k
            refine Fin.cases rfl (fun j ↦ rfl) k }
      refine ⟨d' + 1, q, hq_gt, hq_dvd, hd_le,
        ⟨e.trans ((MulEquiv.prodCongr (MulEquiv.refl _) eH).trans eCons)⟩⟩

/-! ### Prime-power decomposition & direct-factor cancellation -/

/-- Prime-power cyclic decomposition of any finite abelian group with strictly positive
exponents. -/
public theorem exists_prod_prime_pow_equiv (G : Type*) [CommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (p e : ι → ℕ),
      (∀ i, (p i).Prime) ∧ (∀ i, 0 < e i) ∧
      Nonempty (G ≃* ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) := by
  obtain ⟨ι₀, _, p₀, hp₀, e₀, ⟨eAdd⟩⟩ :=
    AddCommGroup.equiv_directSum_zmod_of_finite (G := Additive G)
  classical
  have hds_sum : ∀ (t : Finset ι₀)
      (F : ι₀ → DirectSum ι₀ (fun k ↦ ZMod (p₀ k ^ e₀ k))) (j : ι₀),
      (∑ i ∈ t, F i) j = ∑ i ∈ t, F i j := by
    intro t F j
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
  let e1 : G ≃* ((i : ι₀) → Multiplicative (ZMod (p₀ i ^ e₀ i))) :=
    { toFun := fun g i ↦ Multiplicative.ofAdd (eAdd (Additive.ofMul g) i)
      invFun := fun f ↦ Additive.toMul (eAdd.symm
        (∑ i : ι₀, DirectSum.of (fun j ↦ ZMod (p₀ j ^ e₀ j)) i (Multiplicative.toAdd (f i))))
      left_inv := fun g ↦ by
        have hsum : ∑ i : ι₀, DirectSum.of (fun j ↦ ZMod (p₀ j ^ e₀ j)) i
            (eAdd (Additive.ofMul g) i) = eAdd (Additive.ofMul g) := by
          ext j
          rw [hds_sum, Finset.sum_eq_single j]
          · simp
          · intro i _ hij
            exact DirectSum.of_eq_of_ne i j _ hij.symm
          · intro hj; exact absurd (Finset.mem_univ j) hj
        change Additive.toMul (eAdd.symm (∑ i : ι₀,
          DirectSum.of (fun j ↦ ZMod (p₀ j ^ e₀ j)) i (eAdd (Additive.ofMul g) i))) = g
        rw [hsum, AddEquiv.symm_apply_apply]
        rfl
      right_inv := fun f ↦ by
        funext j
        change Multiplicative.ofAdd (eAdd (eAdd.symm (∑ i : ι₀,
          DirectSum.of (fun k ↦ ZMod (p₀ k ^ e₀ k)) i (Multiplicative.toAdd (f i)))) j) = f j
        rw [AddEquiv.apply_symm_apply, hds_sum, Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          exact DirectSum.of_eq_of_ne i j _ hij.symm
        · intro hj; exact absurd (Finset.mem_univ j) hj
      map_mul' := fun g₁ g₂ ↦ by
        funext i
        change Multiplicative.ofAdd (eAdd (Additive.ofMul (g₁ * g₂)) i) =
          Multiplicative.ofAdd (eAdd (Additive.ofMul g₁) i) *
            Multiplicative.ofAdd (eAdd (Additive.ofMul g₂) i)
        rw [ofMul_mul, map_add, DirectSum.add_apply, ofAdd_add] }
  let ι := { i : ι₀ // 0 < e₀ i }
  let e2 : ((i : ι₀) → Multiplicative (ZMod (p₀ i ^ e₀ i))) ≃*
      ((i : ι) → Multiplicative (ZMod (p₀ i.1 ^ e₀ i.1))) :=
    { toFun := fun f i ↦ f i.1
      invFun := fun f i ↦ if hi : 0 < e₀ i then f ⟨i, hi⟩ else 1
      left_inv := fun f ↦ by
        funext i
        by_cases hi : 0 < e₀ i
        · simp [hi]
        · have he0 : e₀ i = 0 := by omega
          simp only [hi, ↓reduceDIte]
          have hsub : Subsingleton (Multiplicative (ZMod (p₀ i ^ e₀ i))) := by
            rw [he0, pow_zero]; infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun f ↦ by
        funext ⟨i, hi⟩
        simp [hi]
      map_mul' := fun _ _ ↦ rfl }
  refine ⟨ι, inferInstance, fun i ↦ p₀ i.1, fun i ↦ e₀ i.1, fun i ↦ hp₀ i.1, fun i ↦ i.2,
    ⟨e1.trans e2⟩⟩

/-- Cardinality of the $m$-torsion subgroup $\{x \in A \mid x^m = 1\}$. -/
private noncomputable def torsionCard (A : Type*) [CommGroup A] (m : ℕ) : ℕ :=
  Nat.card { x : A // x ^ m = 1 }

private theorem torsionCard_pos (A : Type*) [CommGroup A] [Finite A] (m : ℕ) :
    0 < torsionCard A m := by
  have : Nonempty { x : A // x ^ m = 1 } := ⟨⟨1, one_pow m⟩⟩
  exact Nat.card_pos

private theorem torsionCard_congr {A B : Type*} [CommGroup A] [CommGroup B]
    (e : A ≃* B) (m : ℕ) : torsionCard A m = torsionCard B m := by
  unfold torsionCard
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, by rw [← map_pow, x.2, map_one]⟩
      invFun := fun y ↦ ⟨e.symm y.1, by rw [← map_pow, y.2, map_one]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

private theorem torsionCard_prod (A B : Type*) [CommGroup A] [CommGroup B] (m : ℕ) :
    torsionCard (A × B) m = torsionCard A m * torsionCard B m := by
  unfold torsionCard
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun p ↦ (⟨p.1.1, (Prod.ext_iff.mp p.2).1⟩, ⟨p.1.2, (Prod.ext_iff.mp p.2).2⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem torsionCard_pi {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, CommGroup (A i)] (m : ℕ) :
    torsionCard ((i : ι) → A i) m = ∏ i : ι, torsionCard (A i) m := by
  unfold torsionCard
  rw [← Nat.card_pi]
  refine Nat.card_congr
    { toFun := fun f i ↦ ⟨f.1 i, congrFun f.2 i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, funext fun i ↦ (f i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem torsionCard_zmod_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (e m : ℕ) :
    torsionCard (Multiplicative (ZMod (q ^ e))) (p ^ m) =
      if q = p then p ^ min m e else 1 := by
  unfold torsionCard
  have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
  have : NeZero (q ^ e) := ⟨hqe_pos.ne'⟩
  have hmem_iff : ∀ x : Multiplicative (ZMod (q ^ e)),
      x ^ (p ^ m) = 1 ↔ q ^ e ∣ p ^ m * (Multiplicative.toAdd x).val := by
    intro x
    have h1 : x ^ (p ^ m) = 1 ↔ p ^ m • Multiplicative.toAdd x = 0 := by
      constructor
      · intro hx
        have := congrArg Multiplicative.toAdd hx
        simpa using this
      · intro hx
        exact Multiplicative.toAdd.injective (by simpa using hx)
    rw [h1, nsmul_eq_mul]
    conv_lhs => rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x)]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  by_cases hqp : q = p
  · subst hqp
    simp only [↓reduceIte]
    set k := min m e
    have hpe_eq : q ^ e = q ^ k * q ^ (e - k) := by
      rw [← pow_add, Nat.add_sub_of_le (min_le_right _ _)]
    have hpm_eq : q ^ m = q ^ k * q ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_of_le (min_le_left _ _)]
    have hdvd_iff : ∀ a : ℕ, q ^ e ∣ q ^ m * a ↔ q ^ (e - k) ∣ a := by
      intro a
      rw [hpe_eq, hpm_eq, mul_assoc, Nat.mul_dvd_mul_iff_left (pow_pos hq.pos k)]
      by_cases hme : m ≤ e
      · have hmk : m - k = 0 := by omega
        rw [hmk, pow_zero, one_mul]
      · have hek : e - k = 0 := by omega
        rw [hek, pow_zero]
        simp
    have hcard_fin : Nat.card (Fin (q ^ k)) = q ^ k := by simp
    rw [← hcard_fin]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨(Multiplicative.toAdd x.1).val / q ^ (e - k), by
          have hlt : (Multiplicative.toAdd x.1).val < q ^ (e - k) * q ^ k :=
            lt_of_lt_of_eq (ZMod.val_lt _) (hpe_eq.trans (mul_comm _ _))
          exact Nat.div_lt_of_lt_mul hlt⟩
        invFun := fun j ↦ ⟨Multiplicative.ofAdd ((j.1 * q ^ (e - k) : ℕ) : ZMod (q ^ e)), by
          rw [hmem_iff, toAdd_ofAdd, hdvd_iff]
          have hlt : j.1 * q ^ (e - k) < q ^ e := by
            rw [hpe_eq]
            exact Nat.mul_lt_mul_of_pos_right j.2 (pow_pos hq.pos _)
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_left _ _⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          have hdvd : q ^ (e - k) ∣ (Multiplicative.toAdd x.1).val :=
            (hdvd_iff _).mp ((hmem_iff x.1).mp x.2)
          apply Multiplicative.toAdd.injective
          simp only [toAdd_ofAdd]
          rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]
        right_inv := fun j ↦ by
          apply Fin.ext
          have hlt : j.1 * q ^ (e - k) < q ^ e := by
            rw [hpe_eq]
            exact Nat.mul_lt_mul_of_pos_right j.2 (pow_pos hq.pos _)
          simp only [toAdd_ofAdd, ZMod.val_natCast_of_lt hlt,
            Nat.mul_div_cancel _ (pow_pos hq.pos _)] }
  · simp only [hqp, ↓reduceIte]
    have hcop : Nat.Coprime (q ^ e) (p ^ m) :=
      ((Nat.coprime_primes hq hp).mpr hqp).pow e m
    have huniq : ∀ x : { x : Multiplicative (ZMod (q ^ e)) // x ^ (p ^ m) = 1 },
        x = ⟨1, one_pow _⟩ := by
      intro x
      apply Subtype.ext
      have hdvd : q ^ e ∣ (Multiplicative.toAdd x.1).val :=
        hcop.dvd_of_dvd_mul_left ((hmem_iff x.1).mp x.2)
      have hzero : (Multiplicative.toAdd x.1).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
      exact Multiplicative.toAdd.injective (ZMod.val_injective (q ^ e) (by simpa using hzero))
    have : Unique { x : Multiplicative (ZMod (q ^ e)) // x ^ (p ^ m) = 1 } :=
      ⟨⟨⟨1, one_pow _⟩⟩, huniq⟩
    exact Nat.card_unique

/-- Transport isomorphism between $\mathrm{Multiplicative}(\mathrm{ZMod}\,a)$ and
$\mathrm{Multiplicative}(\mathrm{ZMod}\,b)$ along $a = b$. -/
private def mulZModCast {a b : ℕ} (h : a = b) :
    Multiplicative (ZMod a) ≃* Multiplicative (ZMod b) := by
  subst h
  exact MulEquiv.refl _

private theorem mulZModCast_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (x : Multiplicative (ZMod a)) :
    mulZModCast h2 (mulZModCast h1 x) = mulZModCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem mulZModCast_refl {a : ℕ} (x : Multiplicative (ZMod a)) :
    mulZModCast rfl x = x :=
  rfl

private theorem mulZModCast_ofAdd_one {a b : ℕ} (h : a = b) :
    mulZModCast h (Multiplicative.ofAdd (1 : ZMod a)) = Multiplicative.ofAdd (1 : ZMod b) := by
  subst h; rfl

/-- Cancellation of direct factors for finite abelian groups:
if $Z \times K \simeq Z \times H$, then $K \simeq H$. -/
public theorem mulEquiv_of_prod_mulEquiv_left {Z K H : Type*}
    [CommGroup Z] [CommGroup K] [CommGroup H] [Finite Z] [Finite K] [Finite H]
    (e : Z × K ≃* Z × H) : Nonempty (K ≃* H) := by
  have htors : ∀ m : ℕ, torsionCard K m = torsionCard H m := by
    intro m
    have h1 := torsionCard_congr e m
    rw [torsionCard_prod, torsionCard_prod] at h1
    exact Nat.eq_of_mul_eq_mul_left (torsionCard_pos Z m) h1
  obtain ⟨ιK, _, pK, eK, hpK, heK, ⟨φK⟩⟩ := exists_prod_prime_pow_equiv K
  obtain ⟨ιH, _, pH, eH, hpH, heH, ⟨φH⟩⟩ := exists_prod_prime_pow_equiv H
  classical
  have hsum_min : ∀ (p : ℕ), p.Prime → ∀ m : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i : ιK ↦ pK i = p), min m (eK i) =
      ∑ j ∈ Finset.univ.filter (fun j : ιH ↦ pH j = p), min m (eH j) := by
    intro p hp m
    have hK : torsionCard K (p ^ m) =
        p ^ ∑ i ∈ Finset.univ.filter (fun i : ιK ↦ pK i = p), min m (eK i) := by
      rw [torsionCard_congr φK (p ^ m), torsionCard_pi]
      simp_rw [fun i ↦ torsionCard_zmod_prime_pow hp (hpK i) (eK i) m]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
    have hH : torsionCard H (p ^ m) =
        p ^ ∑ j ∈ Finset.univ.filter (fun j : ιH ↦ pH j = p), min m (eH j) := by
      rw [torsionCard_congr φH (p ^ m), torsionCard_pi]
      simp_rw [fun j ↦ torsionCard_zmod_prime_pow hp (hpH j) (eH j) m]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
    have heq := htors (p ^ m)
    rw [hK, hH] at heq
    exact Nat.pow_right_injective hp.two_le heq
  have hcard_gt : ∀ (p : ℕ), p.Prime → ∀ m : ℕ,
      (Finset.univ.filter (fun i : ιK ↦ pK i = p ∧ m < eK i)).card =
      (Finset.univ.filter (fun j : ιH ↦ pH j = p ∧ m < eH j)).card := by
    intro p hp m
    have hstepK :
        ∑ i ∈ Finset.univ.filter (fun i : ιK ↦ pK i = p), min (m + 1) (eK i) =
        (∑ i ∈ Finset.univ.filter (fun i : ιK ↦ pK i = p), min m (eK i)) +
          (Finset.univ.filter (fun i : ιK ↦ pK i = p ∧ m < eK i)).card := by
      have hpoint : ∀ i : ιK, min (m + 1) (eK i) = min m (eK i) + if m < eK i then 1 else 0 := by
        intro i; split_ifs <;> omega
      simp_rw [hpoint, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.filter_filter]
    have hstepH :
        ∑ j ∈ Finset.univ.filter (fun j : ιH ↦ pH j = p), min (m + 1) (eH j) =
        (∑ j ∈ Finset.univ.filter (fun j : ιH ↦ pH j = p), min m (eH j)) +
          (Finset.univ.filter (fun j : ιH ↦ pH j = p ∧ m < eH j)).card := by
      have hpoint : ∀ j : ιH, min (m + 1) (eH j) = min m (eH j) + if m < eH j then 1 else 0 := by
        intro j; split_ifs <;> omega
      simp_rw [hpoint, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.filter_filter]
    have h1 := hsum_min p hp (m + 1)
    have h0 := hsum_min p hp m
    omega
  have hfiber_card : ∀ pe : ℕ × ℕ,
      Fintype.card { i : ιK // (pK i, eK i) = pe } =
      Fintype.card { j : ιH // (pH j, eH j) = pe } := by
    rintro ⟨p, k⟩
    by_cases hpk : p.Prime ∧ 0 < k
    · rcases hpk with ⟨hp, hk⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hsplitK : (Finset.univ.filter (fun i : ιK ↦ pK i = p ∧ m < eK i)).card =
          (Finset.univ.filter (fun i : ιK ↦ pK i = p ∧ m + 1 < eK i)).card +
          (Finset.univ.filter (fun i : ιK ↦ (pK i, eK i) = (p, m + 1))).card := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun i : ιK ↦ pK i = p ∧ m + 1 < eK i))
            (Finset.univ.filter (fun i : ιK ↦ (pK i, eK i) = (p, m + 1))) := by
          rw [Finset.disjoint_filter]
          intro i _ h1 h2
          rcases Prod.mk.inj h2 with ⟨_, h2b⟩
          omega
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Prod.mk.injEq]
        omega
      have hsplitH : (Finset.univ.filter (fun j : ιH ↦ pH j = p ∧ m < eH j)).card =
          (Finset.univ.filter (fun j : ιH ↦ pH j = p ∧ m + 1 < eH j)).card +
          (Finset.univ.filter (fun j : ιH ↦ (pH j, eH j) = (p, m + 1))).card := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : ιH ↦ pH j = p ∧ m + 1 < eH j))
            (Finset.univ.filter (fun j : ιH ↦ (pH j, eH j) = (p, m + 1))) := by
          rw [Finset.disjoint_filter]
          intro j _ h1 h2
          rcases Prod.mk.inj h2 with ⟨_, h2b⟩
          omega
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Prod.mk.injEq]
        omega
      have h0 := hcard_gt p hp m
      have h1 := hcard_gt p hp (m + 1)
      have hK_eq : Fintype.card { i : ιK // (pK i, eK i) = (p, m.succ) } =
          (Finset.univ.filter (fun i : ιK ↦ (pK i, eK i) = (p, m + 1))).card := by
        rw [Fintype.card_subtype]
      have hH_eq : Fintype.card { j : ιH // (pH j, eH j) = (p, m.succ) } =
          (Finset.univ.filter (fun j : ιH ↦ (pH j, eH j) = (p, m + 1))).card := by
        rw [Fintype.card_subtype]
      omega
    · have : IsEmpty { i : ιK // (pK i, eK i) = (p, k) } := ⟨fun ⟨i, hi⟩ ↦ by
        rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
        exact hpk ⟨hpK i, heK i⟩⟩
      have : IsEmpty { j : ιH // (pH j, eH j) = (p, k) } := ⟨fun ⟨j, hj⟩ ↦ by
        rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
        exact hpk ⟨hpH j, heH j⟩⟩
      rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
  let fiberEquiv : ∀ pe : ℕ × ℕ,
      { i : ιK // (pK i, eK i) = pe } ≃ { j : ιH // (pH j, eH j) = pe } :=
    fun pe ↦ Fintype.equivOfCardEq (hfiber_card pe)
  let σ : ιK ≃ ιH :=
    (Equiv.sigmaFiberEquiv (fun i : ιK ↦ (pK i, eK i))).symm.trans
      ((Equiv.sigmaCongrRight fiberEquiv).trans
        (Equiv.sigmaFiberEquiv (fun j : ιH ↦ (pH j, eH j))))
  have hσ_eq : ∀ i : ιK, pH (σ i) ^ eH (σ i) = pK i ^ eK i := by
    intro i
    have hmem : (pH (σ i), eH (σ i)) = (pK i, eK i) :=
      (fiberEquiv (pK i, eK i) ⟨i, rfl⟩).2
    rcases Prod.mk.inj hmem with ⟨h1, h2⟩
    rw [h1, h2]
  have hσ_symm_eq : ∀ j : ιH, pK (σ.symm j) ^ eK (σ.symm j) = pH j ^ eH j := fun j ↦ by
    simpa using (hσ_eq (σ.symm j)).symm
  let ePi : ((i : ιK) → Multiplicative (ZMod (pK i ^ eK i))) ≃*
      ((j : ιH) → Multiplicative (ZMod (pH j ^ eH j))) :=
    { toFun := fun f j ↦ mulZModCast (hσ_symm_eq j) (f (σ.symm j))
      invFun := fun g i ↦ mulZModCast (hσ_eq i) (g (σ i))
      left_inv := fun f ↦ by
        funext i
        have h1 : ∀ (i' : ιK) (hi' : i' = i) (ha : pK i' ^ eK i' = pH (σ i) ^ eH (σ i))
            (hb : pH (σ i) ^ eH (σ i) = pK i ^ eK i),
            mulZModCast hb (mulZModCast ha (f i')) = f i := by
          intro i' hi' ha hb
          subst hi'
          rw [mulZModCast_trans, mulZModCast_refl]
        exact h1 (σ.symm (σ i)) (Equiv.symm_apply_apply σ i) (hσ_symm_eq (σ i)) (hσ_eq i)
      right_inv := fun g ↦ by
        funext j
        have h1 : ∀ (j' : ιH) (hj' : j' = j)
            (ha : pH j' ^ eH j' = pK (σ.symm j) ^ eK (σ.symm j))
            (hb : pK (σ.symm j) ^ eK (σ.symm j) = pH j ^ eH j),
            mulZModCast hb (mulZModCast ha (g j')) = g j := by
          intro j' hj' ha hb
          subst hj'
          rw [mulZModCast_trans, mulZModCast_refl]
        exact h1 (σ (σ.symm j)) (Equiv.apply_symm_apply σ j) (hσ_eq (σ.symm j)) (hσ_symm_eq j)
      map_mul' := fun f₁ f₂ ↦ by
        funext j
        exact map_mul (mulZModCast (hσ_symm_eq j)) _ _ }
  exact ⟨φK.trans (ePi.trans φH.symm)⟩

/-- In $G = \mathbb{Z}_q \times H$ with $\exp(H) \mid q$ ($q > 0$), every element $s \in G$ of
order $q$ can be mapped to $(1, 1)$ by an automorphism $\tau \in \mathrm{Aut}(G)$. -/
public theorem exists_aut_map_maximal_order {H : Type*} [CommGroup H] [Finite H]
    (q : ℕ) (hq : 0 < q) (hexp : Monoid.exponent H ∣ q)
    (s : Multiplicative (ZMod q) × H) (hs : orderOf s = q) :
    ∃ τ : (Multiplicative (ZMod q) × H) ≃* (Multiplicative (ZMod q) × H),
      τ s = (Multiplicative.ofAdd (1 : ZMod q), 1) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hexp_eq : Monoid.exponent (Multiplicative (ZMod q) × H) = q := by
    apply Nat.dvd_antisymm
    · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      rintro ⟨a, h⟩
      apply Prod.ext
      · change a ^ q = 1
        apply Multiplicative.toAdd.injective
        simp
      · exact (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp) h
    · have hdvd : orderOf s ∣ Monoid.exponent (Multiplicative (ZMod q) × H) :=
        orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one s)
      rwa [hs] at hdvd
  obtain ⟨K, eK, heKs, _⟩ := split_maximal_order_element s (hs.trans hexp_eq.symm)
  let eK' : (Multiplicative (ZMod q) × H) ≃* (Multiplicative (ZMod q) × K) :=
    eK.trans (MulEquiv.prodCongr (mulZModCast hs) (MulEquiv.refl K))
  obtain ⟨eKH⟩ := mulEquiv_of_prod_mulEquiv_left eK'.symm
  let τ : (Multiplicative (ZMod q) × H) ≃* (Multiplicative (ZMod q) × H) :=
    eK'.trans (MulEquiv.prodCongr (MulEquiv.refl _) eKH)
  refine ⟨τ, ?_⟩
  have h1 : τ s = (mulZModCast hs (eK s).1, eKH (eK s).2) := by
    simp only [τ, eK', MulEquiv.trans_apply]
    rfl
  rw [h1, heKs]
  apply Prod.ext
  · exact mulZModCast_ofAdd_one hs
  · exact map_one eKH

/-! ### Canonical non-degenerate quadratic forms and symmetric dual isomorphisms -/

/-- Canonical non-degenerate quadratic form on $\mathbb{Z}_q$ ($q > 0$):
$\xi(x) = \exp(\pi i \cdot x (x + q) / q)$. -/
public noncomputable def zmodQuad (q : ℕ) (hq : 0 < q) :
    QuadraticFormG (Multiplicative (ZMod q)) := by
  have hq_ne : q ≠ 0 := hq.ne'
  have : NeZero q := ⟨hq_ne⟩
  let ζ : ℂˣ :=
    Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / ((2 * q : ℕ) : ℂ))) (Complex.exp_ne_zero _)
  have hζ_prim : IsPrimitiveRoot (ζ : ℂ) (2 * q) :=
    Complex.isPrimitiveRoot_exp (2 * q) (by omega)
  have hζ_pow : ζ ^ (2 * q) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact hζ_prim.pow_eq_one
  let f : Multiplicative (ZMod q) → ℂˣ :=
    fun g ↦ ζ ^ ((Multiplicative.toAdd g).val * ((Multiplicative.toAdd g).val + q))
  have hbichar : ∀ g h : Multiplicative (ZMod q),
      f (g * h) * (f g * f h)⁻¹ =
        (ζ ^ 2) ^ ((Multiplicative.toAdd g).val * (Multiplicative.toAdd h).val) := by
    intro g h
    set x := Multiplicative.toAdd g
    set y := Multiplicative.toAdd h
    have hxlt : x.val < q := ZMod.val_lt x
    have hylt : y.val < q := ZMod.val_lt y
    have hval_add : (x + y).val = (x.val + y.val) % q := ZMod.val_add x y
    have hpow_eq : ζ ^ ((x + y).val * ((x + y).val + q)) =
        ζ ^ ((x.val + y.val) * (x.val + y.val + q)) := by
      by_cases hlt : x.val + y.val < q
      · rw [hval_add, Nat.mod_eq_of_lt hlt]
      · set d := x.val + y.val - q
        have hsum : x.val + y.val = d + q := by omega
        have hmod : (x.val + y.val) % q = d := by
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hval_add, hmod]
        have hexp : (d + q) * (d + q + q) = d * (d + q) + (2 * q) * (d + q) := by ring
        rw [hsum, hexp, pow_add, pow_mul ζ (2 * q), hζ_pow, one_pow, mul_one]
    change ζ ^ ((x + y).val * ((x + y).val + q)) *
        (ζ ^ (x.val * (x.val + q)) * ζ ^ (y.val * (y.val + q)))⁻¹ = _
    rw [hpow_eq]
    have hring : (x.val + y.val) * (x.val + y.val + q) =
        x.val * (x.val + q) + y.val * (y.val + q) + 2 * (x.val * y.val) := by ring
    rw [hring, pow_add, pow_add, pow_mul ζ 2, mul_inv]
    set a := ζ ^ (x.val * (x.val + q))
    set b := ζ ^ (y.val * (y.val + q))
    set c := (ζ ^ 2) ^ (x.val * y.val)
    calc a * b * c * (a⁻¹ * b⁻¹) = c * ((a * a⁻¹) * (b * b⁻¹)) := by ac_rfl
      _ = c := by rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
  have hζ2_pow : (ζ ^ 2) ^ q = 1 := by rw [← pow_mul, hζ_pow]
  have hζ2_mod : ∀ n : ℕ, (ζ ^ 2) ^ (n % q) = (ζ ^ 2) ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n q]
    rw [pow_add, pow_mul, hζ2_pow, one_pow, one_mul]
  exact
    { toFun := f
      bichar_mul_left' := fun g₁ g₂ h ↦ by
        rw [hbichar, hbichar, hbichar]
        change (ζ ^ 2) ^ ((Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val *
            (Multiplicative.toAdd h).val) =
          (ζ ^ 2) ^ ((Multiplicative.toAdd g₁).val * (Multiplicative.toAdd h).val) *
            (ζ ^ 2) ^ ((Multiplicative.toAdd g₂).val * (Multiplicative.toAdd h).val)
        rw [← pow_add, ← add_mul, ZMod.val_add, ← hζ2_mod, ← hζ2_mod ((_ + _) * _),
          Nat.mod_mul_mod] }

/-- `zmodQuad q hq` is non-degenerate for every $q > 0$. -/
public theorem zmodQuad_isNonDegenerate (q : ℕ) (hq : 0 < q) :
    (zmodQuad q hq).IsNonDegenerate := by
  have hq_ne : q ≠ 0 := hq.ne'
  have : NeZero q := ⟨hq_ne⟩
  rw [QuadraticFormG.isNonDegenerate_iff]
  let ζ : ℂˣ :=
    Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / ((2 * q : ℕ) : ℂ))) (Complex.exp_ne_zero _)
  have hζ_prim : IsPrimitiveRoot (ζ : ℂ) (2 * q) :=
    Complex.isPrimitiveRoot_exp (2 * q) (by omega)
  have hζ_pow : ζ ^ (2 * q) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact hζ_prim.pow_eq_one
  have hbichar : ∀ x y : Multiplicative (ZMod q),
      (zmodQuad q hq).bichar x y =
        (ζ ^ 2) ^ ((Multiplicative.toAdd x).val * (Multiplicative.toAdd y).val) := by
    intro x y
    rw [QuadraticFormG.bichar_apply]
    set a := Multiplicative.toAdd x
    set b := Multiplicative.toAdd y
    have halt : a.val < q := ZMod.val_lt a
    have hblt : b.val < q := ZMod.val_lt b
    have hval_add : (a + b).val = (a.val + b.val) % q := ZMod.val_add a b
    have hpow_eq : ζ ^ ((a + b).val * ((a + b).val + q)) =
        ζ ^ ((a.val + b.val) * (a.val + b.val + q)) := by
      by_cases hlt : a.val + b.val < q
      · rw [hval_add, Nat.mod_eq_of_lt hlt]
      · set d := a.val + b.val - q
        have hsum : a.val + b.val = d + q := by omega
        have hmod : (a.val + b.val) % q = d := by
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hval_add, hmod]
        have hexp : (d + q) * (d + q + q) = d * (d + q) + (2 * q) * (d + q) := by ring
        rw [hsum, hexp, pow_add, pow_mul ζ (2 * q), hζ_pow, one_pow, mul_one]
    change ζ ^ ((a + b).val * ((a + b).val + q)) *
        (ζ ^ (a.val * (a.val + q)) * ζ ^ (b.val * (b.val + q)))⁻¹ = _
    rw [hpow_eq]
    have hring : (a.val + b.val) * (a.val + b.val + q) =
        a.val * (a.val + q) + b.val * (b.val + q) + 2 * (a.val * b.val) := by ring
    rw [hring, pow_add, pow_add, pow_mul ζ 2, mul_inv]
    set u := ζ ^ (a.val * (a.val + q))
    set v := ζ ^ (b.val * (b.val + q))
    set w := (ζ ^ 2) ^ (a.val * b.val)
    calc u * v * w * (u⁻¹ * v⁻¹) = w * ((u * u⁻¹) * (v * v⁻¹)) := by ac_rfl
      _ = w := by rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
  have hinj : Function.Injective (zmodQuad q hq).bichar.toHom := by
    intro x y hxy
    by_cases hq1 : q = 1
    · have : Subsingleton (Multiplicative (ZMod q)) := by rw [hq1]; infer_instance
      exact Subsingleton.elim x y
    · have h1 : (zmodQuad q hq).bichar.toHom x (Multiplicative.ofAdd (1 : ZMod q)) =
          (zmodQuad q hq).bichar.toHom y (Multiplicative.ofAdd (1 : ZMod q)) :=
        congrArg (fun φ : Char _ ↦ φ (Multiplicative.ofAdd (1 : ZMod q))) hxy
      rw [SymBichar.toHom_apply, SymBichar.toHom_apply, hbichar, hbichar] at h1
      have hval1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod q))).val = 1 :=
        ZMod.val_one'' hq1
      rw [hval1, mul_one, mul_one, ← pow_mul, ← pow_mul] at h1
      have hc : (ζ : ℂ) ^ (2 * (Multiplicative.toAdd x).val) =
          (ζ : ℂ) ^ (2 * (Multiplicative.toAdd y).val) := by
        simpa using congrArg Units.val h1
      have hxlt : 2 * (Multiplicative.toAdd x).val < 2 * q := by
        have := ZMod.val_lt (Multiplicative.toAdd x); omega
      have hylt : 2 * (Multiplicative.toAdd y).val < 2 * q := by
        have := ZMod.val_lt (Multiplicative.toAdd y); omega
      have h2eq := hζ_prim.injOn_pow
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hxlt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hylt)) hc
      exact Multiplicative.toAdd.injective (ZMod.val_injective q (by omega))
  have hcard : Fintype.card (Multiplicative (ZMod q)) =
      Fintype.card (Char (Multiplicative (ZMod q))) := (card_char_eq).symm
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Every finite abelian group admits a non-degenerate quadratic form. -/
public theorem exists_nonDegenerate_quad (G : Type*) [CommGroup G] [Finite G] :
    ∃ ξ : QuadraticFormG G, ξ.IsNonDegenerate := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hpos : ∀ j : ι, 0 < n j := fun j ↦ by have := hn j; omega
  have : ∀ j : ι, NeZero (n j) := fun j ↦ ⟨(hpos j).ne'⟩
  let ξPi : QuadraticFormG ((j : ι) → Multiplicative (ZMod (n j))) :=
    { toFun := fun f ↦ ∏ j : ι, zmodQuad (n j) (hpos j) (f j)
      bichar_mul_left' := fun f₁ f₂ g ↦ by
        have hfac : ∀ a b : (j : ι) → Multiplicative (ZMod (n j)),
            (∏ j : ι, zmodQuad (n j) (hpos j) ((a * b) j)) *
              ((∏ j : ι, zmodQuad (n j) (hpos j) (a j)) *
                (∏ j : ι, zmodQuad (n j) (hpos j) (b j)))⁻¹ =
            ∏ j : ι, (zmodQuad (n j) (hpos j)).bichar (a j) (b j) := by
          intro a b
          rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [QuadraticFormG.bichar_apply]
          rfl
        rw [hfac (f₁ * f₂) g, hfac f₁ g, hfac f₂ g, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact (zmodQuad (n j) (hpos j)).bichar.map_mul_left (f₁ j) (f₂ j) (g j) }
  have hξPi_nd : ξPi.IsNonDegenerate := by
    rw [QuadraticFormG.isNonDegenerate_iff]
    have hinj : Function.Injective ξPi.bichar.toHom := by
      intro f₁ f₂ hf
      funext j
      have hj_eq : (zmodQuad (n j) (hpos j)).bichar.toHom (f₁ j) =
          (zmodQuad (n j) (hpos j)).bichar.toHom (f₂ j) := by
        apply MonoidHom.ext
        intro x
        have h1 := congrArg (fun φ : Char _ ↦
          φ (Pi.mulSingle (M := fun k ↦ Multiplicative (ZMod (n k))) j x)) hf
        have hsingle : ∀ a : (k : ι) → Multiplicative (ZMod (n k)),
            ξPi.bichar a (Pi.mulSingle (M := fun k ↦ Multiplicative (ZMod (n k))) j x) =
              (zmodQuad (n j) (hpos j)).bichar (a j) x := by
          intro a
          rw [QuadraticFormG.bichar_apply]
          change (∏ k : ι, zmodQuad (n k) (hpos k)
              ((a * Pi.mulSingle (M := fun m ↦ Multiplicative (ZMod (n m))) j x) k)) *
            ((∏ k : ι, zmodQuad (n k) (hpos k) (a k)) *
              (∏ k : ι, zmodQuad (n k) (hpos k)
                (Pi.mulSingle (M := fun m ↦ Multiplicative (ZMod (n m))) j x k)))⁻¹ = _
          rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
            Finset.prod_eq_single j]
          · simp [QuadraticFormG.bichar_apply]
          · intro k _ hkj
            simp [Pi.mulSingle_eq_of_ne hkj, QuadraticFormG.map_one]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [SymBichar.toHom_apply, SymBichar.toHom_apply, ← hsingle f₁, ← hsingle f₂]
        simpa only [SymBichar.toHom_apply] using h1
      exact ((QuadraticFormG.isNonDegenerate_iff _).mp (zmodQuad_isNonDegenerate (n j) (hpos j))).1
        hj_eq
    have hcard : Fintype.card ((j : ι) → Multiplicative (ZMod (n j))) =
        Fintype.card (Char ((j : ι) → Multiplicative (ZMod (n j)))) := (card_char_eq).symm
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  let ξ : QuadraticFormG G :=
    { toFun := fun g ↦ ξPi (e g)
      bichar_mul_left' := fun g₁ g₂ h ↦ by
        have h1 := ξPi.bichar.map_mul_left (e g₁) (e g₂) (e h)
        simpa only [QuadraticFormG.bichar_apply, map_mul] using h1 }
  refine ⟨ξ, ?_⟩
  rw [QuadraticFormG.isNonDegenerate_iff]
  have hinj : Function.Injective ξ.bichar.toHom := by
    intro g₁ g₂ hg
    apply e.injective
    apply ((QuadraticFormG.isNonDegenerate_iff _).mp hξPi_nd).1
    apply MonoidHom.ext
    intro x
    have h1 := congrArg (fun φ : Char G ↦ φ (e.symm x)) hg
    have hrew : ∀ a : G, ξ.bichar a (e.symm x) = ξPi.bichar (e a) x := fun a ↦ by
      rw [QuadraticFormG.bichar_apply, QuadraticFormG.bichar_apply]
      change ξPi (e (a * e.symm x)) * (ξPi (e a) * ξPi (e (e.symm x)))⁻¹ = _
      rw [map_mul, MulEquiv.apply_symm_apply]
    rw [SymBichar.toHom_apply, SymBichar.toHom_apply, ← hrew g₁, ← hrew g₂]
    simpa only [SymBichar.toHom_apply] using h1
  have hcard : Fintype.card G = Fintype.card (Char G) := (card_char_eq).symm
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Every finite abelian group admits a symmetric dual isomorphism
$i : \widehat{G} \xrightarrow{\sim} G$. -/
public theorem exists_isSymmetricDualIso (G : Type*) [CommGroup G] [Finite G] :
    ∃ i : Char G ≃* G, IsSymmetricDualIso i := by
  obtain ⟨ξ, hξ⟩ := exists_nonDegenerate_quad G
  exact ⟨dualIsoOfQuad ξ hξ, isSymmetricDualIso_dualIsoOfQuad ξ hξ⟩

end Papers.arxiv_2402_13994
