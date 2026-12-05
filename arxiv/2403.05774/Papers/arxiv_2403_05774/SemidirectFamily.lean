module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "On CLT and non-CLT
   groups", arXiv:2403.05774, https://arxiv.org/abs/2403.05774, DOI:
   https://doi.org/10.1007/s10231-024-01450-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.Crown.Basic
public import PaperLib.GroupTheory.Subgroup.FrobeniusSubgroup
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2403_05774.Defs

import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Frobenius Semidirect Family and Explicit Realization in GF(p^2)^x

This module formalizes the Frobenius and irreducibility properties, exact subgroup-order
spectrum, and CLT-degree formula for $(C_p^2 \rtimes_\varphi C_q) \times C_q^n$ from Section 3 of
Marius Tărnăuceanu, *On CLT and non-CLT groups* (`arXiv:2403.05774`), together with an explicit
canonical realization `DenseSemidirectGroup` constructed from an order-$q$ unit in
$\mathbb{F}_{p^2}^\times$. All results are proved unconditionally under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2403_05774`:
* `ne_of_prime_dvd_succ`, `not_dvd_sub_one_of_odd_prime_dvd_succ`: arithmetic prime divisibility
  lemmas for $q \mid p + 1$.
* `distribMulActionOfMulAutHom`, `distribMulActionOfMulAutHom_def`,
  `distribMulActionOfMulAutHom_smul`: `DistribMulAction` on $V$ induced by
  $H \to^* \mathrm{Aut}(\mathrm{Multiplicative}\,V)$.
* `finite_semidirect_zmod`, `fixedPointFree_of_ne_one_semidirect_zmod`,
  `isFrobeniusGroup_semidirect_zmod`, `isFrobeniusKernel_inl_range_semidirect_zmod`,
  `not_exists_subgroup_card_mul_semidirect_zmod`, `isIrreducibleGModule_semidirect_zmod`:
  fixed-point-freeness, Frobenius group/kernel structure, missing order-$pq$ subgroup, and
  irreducible $C_q$-module structure for every nontrivial $\varphi : C_q \to^* \mathrm{Aut}(C_p^2)$.
* `exists_subgroup_card_semidirect_prod_pi_zmod_iff`, `cltDegree_semidirect_prod_pi_zmod`,
  `not_isCLT_semidirect_prod_pi_zmod`: exact realized subgroup-order characterization (every
  divisor of $p^2 q^{n+1}$ except $p q^{n+1}$), CLT-degree $(3n + 5) / (3n + 6)$, and non-CLT
  status for $(C_p^2 \rtimes_\varphi C_q) \times C_q^n$.
* `exists_galoisField_unit_orderOf`, `denseSemidirectUnit`, `denseSemidirectUnit_orderOf`,
  `galoisFieldAddEquiv`, `denseSemidirectUnitHom`, `denseSemidirectUnitHom_apply`,
  `denseSemidirectAction`, `denseSemidirectAction_apply`, `denseSemidirectAction_ne_one`,
  `DenseSemidirectGroup`, `finite_denseSemidirectGroup`, `natCard_denseSemidirectGroup`,
  `cltDegree_denseSemidirectGroup`, `not_isCLT_denseSemidirectGroup`: canonical realization via
  $\mathbb{F}_{p^2}^\times$ acting on $\mathbb{F}_{p^2} \simeq_+ \mathbb{F}_p^2$.

## Source correspondence

* `main.tex` (`arXiv:2403.05774`, Section 3; no `\label`
  anchors):
  * Lines 191--203 (Lemma 3.2 and its proof): `fixedPointFree_of_ne_one_semidirect_zmod`,
    `isFrobeniusGroup_semidirect_zmod`, `isFrobeniusKernel_inl_range_semidirect_zmod`,
    `not_exists_subgroup_card_mul_semidirect_zmod`, `isIrreducibleGModule_semidirect_zmod`,
    `exists_subgroup_card_semidirect_prod_pi_zmod_iff`, `cltDegree_semidirect_prod_pi_zmod`,
    `not_isCLT_semidirect_prod_pi_zmod`, `denseSemidirectAction`, `DenseSemidirectGroup`,
    `natCard_denseSemidirectGroup`, `cltDegree_denseSemidirectGroup`,
    `not_isCLT_denseSemidirectGroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05774

open Group

/-! ### 1. Arithmetic Preliminaries and Induced Module Action -/

/-- If a prime $q$ divides $p + 1$, then $p \ne q$. -/
theorem ne_of_prime_dvd_succ {p q : ℕ} (hq : q.Prime) (hdvd : q ∣ p + 1) : p ≠ q := by
  rintro rfl
  exact hq.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp hdvd)

/-- If an odd prime $q$ divides $p + 1$ for a prime $p$, then $q \nmid p - 1$. -/
theorem not_dvd_sub_one_of_odd_prime_dvd_succ {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_odd : Odd q) (hdvd : q ∣ p + 1) : ¬ q ∣ p - 1 := by
  intro hsub
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : q ∣ 2 := (show p + 1 - (p - 1) = 2 by omega) ▸ Nat.dvd_sub hdvd hsub
  have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
  exact (by decide : ¬ Odd 2) (hq_eq ▸ hq_odd)

/-- Scalar action of $H$ on an additive commutative group $V$ induced by a homomorphism
$H \to^* \mathrm{Aut}(\mathrm{Multiplicative}\,V)$. -/
@[instance_reducible]
def distribMulActionOfMulAutHom {H V : Type*} [Group H] [AddCommGroup V]
    (φ : H →* MulAut (Multiplicative V)) : DistribMulAction H V where
  smul h v := (φ h (Multiplicative.ofAdd v)).toAdd
  one_smul v := by change (φ 1 (Multiplicative.ofAdd v)).toAdd = v; rw [map_one]; rfl
  mul_smul h₁ h₂ v := by
    change (φ (h₁ * h₂) (Multiplicative.ofAdd v)).toAdd =
      (φ h₁ (Multiplicative.ofAdd (φ h₂ (Multiplicative.ofAdd v)).toAdd)).toAdd
    rw [map_mul, MulAut.mul_apply]; rfl
  smul_zero h := by change (φ h 1).toAdd = 0; rw [map_one]; rfl
  smul_add h u v := by
    change (φ h (Multiplicative.ofAdd u * Multiplicative.ofAdd v)).toAdd = _
    rw [map_mul]; rfl

/-- Definitional expansion of `distribMulActionOfMulAutHom`. -/
theorem distribMulActionOfMulAutHom_def {H V : Type*} [Group H] [AddCommGroup V]
    (φ : H →* MulAut (Multiplicative V)) :
    distribMulActionOfMulAutHom φ =
      { smul := fun h v ↦ (φ h (Multiplicative.ofAdd v)).toAdd
        one_smul := fun v ↦ by
          change (φ 1 (Multiplicative.ofAdd v)).toAdd = v; rw [map_one]; rfl
        mul_smul := fun h₁ h₂ v ↦ by
          change (φ (h₁ * h₂) (Multiplicative.ofAdd v)).toAdd = _
          rw [map_mul, MulAut.mul_apply]; rfl
        smul_zero := fun h ↦ by change (φ h 1).toAdd = 0; rw [map_one]; rfl
        smul_add := fun h u v ↦ by
          change (φ h (Multiplicative.ofAdd u * Multiplicative.ofAdd v)).toAdd = _
          rw [map_mul]; rfl } := by
  rfl

/-- Evaluation formula for `distribMulActionOfMulAutHom`. -/
theorem distribMulActionOfMulAutHom_smul {H V : Type*} [Group H] [AddCommGroup V]
    (φ : H →* MulAut (Multiplicative V)) (h : H) (v : V) :
    @HSMul.hSMul H V V (@instHSMul H V (distribMulActionOfMulAutHom φ).toSMul) h v =
      (φ h (Multiplicative.ofAdd v)).toAdd := by
  rfl

/-- For primes $p, q$, the semidirect product `C_p^2 ⋊[φ] C_q` is finite. -/
theorem finite_semidirect_zmod {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin 2 → ZMod p))) :
    Finite (Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  exact Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-! ### 2. Frobenius Action and Irreducibility on C_p^2 ⋊ C_q -/

section SemidirectHelpers

private lemma natCard_multiplicative_zmod (m : ℕ) :
    Nat.card (Multiplicative (ZMod m)) = m :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod m)

private lemma natCard_multiplicative_fin_two_zmod (p : ℕ) :
    Nat.card (Multiplicative (Fin 2 → ZMod p)) = p ^ 2 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

private lemma nontrivial_multiplicative_fin_two_zmod {p : ℕ} (hp : p.Prime) :
    Nontrivial (Multiplicative (Fin 2 → ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← Finite.one_lt_card_iff_nontrivial, natCard_multiplicative_fin_two_zmod]
  have h2 : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
  omega

private lemma nontrivial_multiplicative_zmod {q : ℕ} (hq : q.Prime) :
    Nontrivial (Multiplicative (ZMod q)) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [← Finite.one_lt_card_iff_nontrivial, natCard_multiplicative_zmod]
  exact hq.one_lt

private lemma pow_natCard_eq_one {G : Type*} [Group G] [Finite G] (x : G) :
    x ^ Nat.card G = 1 := by
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

private lemma pow_p_eq_one_multiplicative_fin_two_zmod {p : ℕ}
    (x : Multiplicative (Fin 2 → ZMod p)) : x ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  ext i
  change (p • x.toAdd) i = 0
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma iterate_map_eq_id_of_prime_card {A : Type*} [Group A]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hA : Nat.card A = p) (hndvd : ¬ q ∣ p - 1)
    (f : A →* A) (hf_inj : Function.Injective f) (hfq : ∀ x : A, (f^[q]) x = x) :
    ∀ x : A, f x = x := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u, hu_gen⟩ := (isCyclic_of_prime_card hA).exists_generator
  have hgen : Subgroup.zpowers u = ⊤ := eq_top_iff.mpr fun y _ ↦ hu_gen y
  have hord_u : orderOf u = p := by rw [← Nat.card_zpowers, hgen, Subgroup.card_top, hA]
  have hu_ne1 : u ≠ 1 := fun h1 ↦ hp.ne_one <| by rw [← hord_u, h1, orderOf_one]
  obtain ⟨m, hk_eq⟩ : ∃ m : ℕ, u ^ m = f u := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hu_gen (f u))
    refine ⟨(k % (p : ℤ)).toNat, ?_⟩
    have hk_nn : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [← zpow_natCast, Int.toNat_of_nonneg hk_nn,
      show (p : ℤ) = (orderOf u : ℤ) from congrArg Nat.cast hord_u.symm, zpow_mod_orderOf, hk]
  have hiter : ∀ r : ℕ, (f^[r]) u = u ^ (m ^ r) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, ← hk_eq, ← pow_mul, mul_comm, pow_succ]
  have hmod_q : m ^ q ≡ 1 [MOD p] := by
    rw [← hord_u, ← pow_eq_pow_iff_modEq, pow_one, ← hiter q, hfq u]
  have hm_ne0 : (m : ZMod p) ≠ 0 := fun hm0 ↦ by
    have hpdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hm0
    have hfu1 : f u = 1 := hk_eq ▸ orderOf_dvd_iff_pow_eq_one.mp (hord_u ▸ hpdvd)
    exact hu_ne1 (hf_inj (hfu1.trans (map_one f).symm))
  let v := Units.mk0 (m : ZMod p) hm_ne0
  have hv_q : v ^ q = 1 := Units.ext <| by
    simpa [v] using (ZMod.natCast_eq_natCast_iff (m ^ q) 1 p).mpr hmod_q
  have hv_p : v ^ (p - 1) = 1 := Units.ext <| by
    simpa [v] using ZMod.pow_card_sub_one_eq_one hm_ne0
  have hord_v : orderOf v = 1 := Nat.dvd_one.mp
    ((hq.coprime_iff_not_dvd.mpr hndvd).gcd_eq_one ▸
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hv_q) (orderOf_dvd_of_pow_eq_one hv_p))
  have hm1 : (m : ZMod p) = 1 := congrArg Units.val (orderOf_eq_one_iff.mp hord_v)
  have hmod1 : m ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff m 1 p).mp (by simpa using hm1)
  have hfu : f u = u := by
    rw [← hk_eq, show u ^ m = u ^ 1 from pow_eq_pow_iff_modEq.mpr (hord_u ▸ hmod1), pow_one]
  intro x
  obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hu_gen x)
  rw [map_zpow, hfu]

private lemma not_exists_subgroup_card_mul_of_isFrobeniusKernel
    {M : Type*} [Group M] [Finite M] {N : Subgroup M} (hN : N.IsFrobeniusKernel)
    {q₁ q₂ : ℕ} (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (hcopN : Nat.Coprime (Nat.card N) q₂) (hndvd : ¬ q₂ ∣ q₁ - 1)
    (K : Subgroup M) (hK : Nat.card K = q₁ * q₂)
    (hcopQ : Nat.Coprime q₁ (Nat.card (K ⧸ N.subgroupOf K))) : False := by
  let a := Nat.card (N.subgroupOf K)
  let b := Nat.card (K ⧸ N.subgroupOf K)
  have hlag := (N.subgroupOf K).card_eq_card_quotient_mul_card_subgroup
  have hab : a * b = q₁ * q₂ := by rw [mul_comm, ← hlag, hK]
  have ha_dvd_N : a ∣ Nat.card N := by
    let φ : N.subgroupOf K →* N :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hφ_inj : Function.Injective φ :=
      fun x y hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z : N ↦ (z : M)) hxy))
    dsimp only [a]
    rw [Nat.card_congr (MonoidHom.ofInjective hφ_inj).toEquiv]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have ha_eq : a = q₁ := Nat.dvd_antisymm
    ((hcopN.coprime_dvd_left ha_dvd_N).dvd_of_dvd_mul_right ⟨b, hab.symm⟩)
    (hcopQ.dvd_of_dvd_mul_right ⟨q₂, hab⟩)
  have hb_eq : b = q₂ :=
    Nat.mul_left_cancel (by omega : 0 < q₁) (calc q₁ * b = a * b := by rw [ha_eq]
      _ = q₁ * q₂ := hab)
  rcases hN.subgroup_trichotomy K with hle | hdisj | ⟨hNK, _⟩
  · have hb1 : b = 1 := by
      change Nat.card (K ⧸ N.subgroupOf K) = 1
      rw [← (N.subgroupOf K).index_eq_card, Subgroup.subgroupOf_eq_top.mpr hle,
        Subgroup.index_top]
    omega
  · have hbot : N.subgroupOf K = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦
      Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.disjoint_def.mp hdisj x.2 hx))
    have ha1 : a = 1 := by change Nat.card (N.subgroupOf K) = 1; rw [hbot, Subgroup.card_bot]
    omega
  · have hNK' : (N.subgroupOf K).IsFrobeniusKernel := hNK
    obtain ⟨H_K, hH_K, heq⟩ := Subgroup.isFrobeniusKernel_iff.mp hNK
    have hcomp : (N.subgroupOf K).IsComplement' H_K :=
      heq ▸ TauCeti.frobeniusKernel_isComplement' hH_K.isTISubgroup
    have hHK_mul : a * Nat.card H_K = a * b := by
      change Nat.card (N.subgroupOf K) * Nat.card H_K =
        Nat.card (N.subgroupOf K) * Nat.card (K ⧸ N.subgroupOf K)
      rw [hcomp.card_mul_card, mul_comm, ← hlag]
    have hHK_card : Nat.card H_K = q₂ :=
      (Nat.mul_left_cancel (by rw [ha_eq]; omega : 0 < a) hHK_mul).trans hb_eq
    have hdvd := hNK'.card_dvd_sub_one hcomp
    have ha_val : Nat.card (N.subgroupOf K) = q₁ := ha_eq
    rw [hHK_card, ha_val] at hdvd
    exact hndvd hdvd

end SemidirectHelpers

/-- For primes $p, q$ with $q$ odd and $q \mid p + 1$, every nontrivial homomorphism
$\varphi : C_q \to^* \mathrm{Aut}(C_p^2)$ acts fixed-point-freely at every $h \ne 1$. -/
theorem fixedPointFree_of_ne_one_semidirect_zmod {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_odd : Odd q) (hdvd : q ∣ p + 1)
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin 2 → ZMod p))) (hφ : φ ≠ 1) :
    ∀ h : Multiplicative (ZMod q), h ≠ 1 → MonoidHom.FixedPointFree (φ h) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hpq : p ≠ q := ne_of_prime_dvd_succ hq hdvd
  have hndvd : ¬ q ∣ p - 1 := not_dvd_sub_one_of_odd_prime_dvd_succ hp hq hq_odd hdvd
  have hcardH : Nat.card (Multiplicative (ZMod q)) = q := natCard_multiplicative_zmod q
  have hcardN : Nat.card (Multiplicative (Fin 2 → ZMod p)) = p ^ 2 :=
    natCard_multiplicative_fin_two_zmod p
  intro h hh1 n hn
  by_contra hn1
  have hord_h : orderOf h = q := by
    have hdvd_h : orderOf h ∣ q := (congrArg (orderOf h ∣ ·) hcardH).mp (orderOf_dvd_natCard h)
    exact (hq.eq_one_or_self_of_dvd _ hdvd_h).resolve_left fun h1 ↦ hh1 (orderOf_eq_one_iff.mp h1)
  have hgen_h : Subgroup.zpowers h = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_h, hcardH])
  have hfix_all : ∀ h' : Multiplicative (ZMod q), φ h' n = n := fun h' ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen_h ▸ Subgroup.mem_top h')
    have hpow : ∀ m : ℕ, ((φ h) ^ m) n = n := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ, MulAut.mul_apply, hn, ih]
    have hk_nn : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hq.ne_zero)
    have hk_eq : h ^ (k % (q : ℤ)).toNat = h' := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hk_nn,
        show (q : ℤ) = (orderOf h : ℤ) from congrArg Nat.cast hord_h.symm, zpow_mod_orderOf, hk]
    simpa [← hk_eq, map_pow] using hpow (k % (q : ℤ)).toNat
  let C : Subgroup (Multiplicative (Fin 2 → ZMod p)) :=
    { carrier := {x | ∀ h' : Multiplicative (ZMod q), φ h' x = x}
      one_mem' := fun h' ↦ map_one (φ h')
      mul_mem' := fun hx hy h' ↦ by rw [map_mul, hx h', hy h']
      inv_mem' := fun hx h' ↦ by rw [map_inv, hx h'] }
  have hC_norm : C.Normal := inferInstance
  have hC_ne_bot : C ≠ ⊥ := fun hbot ↦
    hn1 (Subgroup.mem_bot.mp (hbot ▸ (hfix_all : n ∈ C)))
  have hC_ne_top : C ≠ ⊤ := fun htop ↦ hφ <|
    DFunLike.ext _ _ fun h' ↦ DFunLike.ext _ _ fun x ↦
      (htop ▸ Subgroup.mem_top x : x ∈ C) h'
  have hC_card : Nat.card C = p := by
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp
      (hcardN ▸ Subgroup.card_subgroup_dvd_card C)
    have hC_gt1 : 1 < Nat.card C := (C.one_lt_card_iff_ne_bot).mpr hC_ne_bot
    have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hk_eq; omega
    have hk2 : k ≠ 2 := fun h2 ↦
      hC_ne_top (Subgroup.eq_top_of_card_eq _ (by rw [hk_eq, h2, hcardN]))
    rw [hk_eq, (by omega : k = 1), pow_one]
  have hQ_card : Nat.card (Multiplicative (Fin 2 → ZMod p) ⧸ C) = p := by
    have hlag := C.card_eq_card_quotient_mul_card_subgroup
    rw [hcardN, hC_card, sq] at hlag
    exact (Nat.mul_right_cancel hp.pos hlag).symm
  have htriv_all : ∀ h' : Multiplicative (ZMod q), ∀ x : Multiplicative (Fin 2 → ZMod p),
      φ h' x = x := fun h' x ↦ by
    let f : (Multiplicative (Fin 2 → ZMod p) ⧸ C) →* (Multiplicative (Fin 2 → ZMod p) ⧸ C) :=
      QuotientGroup.map C C (φ h').toMonoidHom fun y hy g' ↦ by
        change φ g' (φ h' y) = φ h' y; rw [hy h']; exact hy g'
    let f_inv : (Multiplicative (Fin 2 → ZMod p) ⧸ C) →*
        (Multiplicative (Fin 2 → ZMod p) ⧸ C) :=
      QuotientGroup.map C C (φ h'⁻¹).toMonoidHom fun y hy g' ↦ by
        change φ g' (φ h'⁻¹ y) = φ h'⁻¹ y; rw [hy h'⁻¹]; exact hy g'
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      refine QuotientGroup.induction_on a
        (fun y₁ ↦ QuotientGroup.induction_on b fun y₂ h12 ↦ ?_) (congrArg f_inv hab)
      simpa [f, f_inv, ← MulAut.mul_apply, ← map_mul] using h12
    have hq1 : h' ^ q = 1 :=
      (congrArg (fun k ↦ h' ^ k = 1) hcardH).mp (pow_natCard_eq_one h')
    have hfq : ∀ y : Multiplicative (Fin 2 → ZMod p) ⧸ C, (f^[q]) y = y := fun y ↦
      QuotientGroup.induction_on y fun z ↦ by
        have hiter : ∀ r : ℕ, (f^[r]) (QuotientGroup.mk z) =
            QuotientGroup.mk (((φ h') ^ r) z) := fun r ↦ by
          induction r with
          | zero => rfl
          | succ r ih => rw [Function.iterate_succ_apply', ih, pow_succ', MulAut.mul_apply]; rfl
        rw [hiter q, ← map_pow, hq1, map_one]; rfl
    have hfix_q : f (QuotientGroup.mk x) = QuotientGroup.mk x :=
      iterate_map_eq_id_of_prime_card hp hq hQ_card hndvd f hf_inj hfq (QuotientGroup.mk x)
    let c := φ h' x * x⁻¹
    have hc_mem : c ∈ C := by
      have hinv_mem : ((φ h' x)⁻¹ * x)⁻¹ ∈ C := C.inv_mem (QuotientGroup.eq.mp hfix_q)
      simpa [c, mul_comm] using hinv_mem
    have hc_pow : ∀ r : ℕ, ((φ h') ^ r) x = c ^ r * x := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        have hstep : φ h' x = c * x := by simp [c]
        have hcfix : φ h' c = c := hc_mem h'
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hcfix, hstep]
        group
    have hq_id : ((φ h') ^ q) x = x := by rw [← map_pow, hq1, map_one]; rfl
    have hcq : c ^ q = 1 := mul_right_cancel (by rw [← hc_pow q, hq_id, one_mul])
    have hcp : c ^ p = 1 := pow_p_eq_one_multiplicative_fin_two_zmod c
    have hord_c : orderOf c = 1 := Nat.dvd_one.mp
      (((Nat.coprime_primes hp hq).mpr hpq).gcd_eq_one ▸
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hcp) (orderOf_dvd_of_pow_eq_one hcq))
    exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hord_c)
  exact hφ (DFunLike.ext _ _ fun h' ↦ DFunLike.ext _ _ fun x ↦ htriv_all h' x)

/-- For primes $p, q$ with $q$ odd and $q \mid p + 1$, any nontrivial semidirect product
$C_p^2 \rtimes_\varphi C_q$ is a Frobenius group. -/
theorem isFrobeniusGroup_semidirect_zmod {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_odd : Odd q) (hdvd : q ∣ p + 1)
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin 2 → ZMod p))) (hφ : φ ≠ 1) :
    IsFrobeniusGroup (Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)) :=
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have := nontrivial_multiplicative_fin_two_zmod hp
  have := nontrivial_multiplicative_zmod hq
  SemidirectProduct.isFrobeniusGroup_of_fixedPointFree
    (fixedPointFree_of_ne_one_semidirect_zmod hp hq hq_odd hdvd φ hφ)

/-- In any nontrivial semidirect product $C_p^2 \rtimes_\varphi C_q$ ($q$ odd prime dividing
$p + 1$), the left factor $\mathrm{inl}(C_p^2)$ is a Frobenius kernel. -/
theorem isFrobeniusKernel_inl_range_semidirect_zmod {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_odd : Odd q) (hdvd : q ∣ p + 1)
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin 2 → ZMod p))) (hφ : φ ≠ 1) :
    let M := Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)
    let _ := finite_semidirect_zmod hp hq φ
    (SemidirectProduct.inl : Multiplicative (Fin 2 → ZMod p) →* M).range.IsFrobeniusKernel := by
  intro M _
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have := nontrivial_multiplicative_fin_two_zmod hp
  have := nontrivial_multiplicative_zmod hq
  have hfpf := fixedPointFree_of_ne_one_semidirect_zmod hp hq hq_odd hdvd φ hφ
  exact Subgroup.isFrobeniusKernel_iff.mpr
    ⟨_, SemidirectProduct.isFrobeniusComplement_range_inr hfpf,
      SemidirectProduct.frobeniusKernelSubgroup_range_inr hfpf⟩

/-- A nontrivial semidirect product $C_p^2 \rtimes_\varphi C_q$ ($q$ odd prime dividing $p + 1$)
has no subgroup of order $p q$. -/
theorem not_exists_subgroup_card_mul_semidirect_zmod {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_odd : Odd q) (hdvd : q ∣ p + 1)
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin 2 → ZMod p))) (hφ : φ ≠ 1) :
    ¬ ∃ K : Subgroup (Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)),
        Nat.card K = p * q := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Finite (Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)) :=
    finite_semidirect_zmod hp hq φ
  have hpq : p ≠ q := ne_of_prime_dvd_succ hq hdvd
  have hndvd : ¬ q ∣ p - 1 := not_dvd_sub_one_of_odd_prime_dvd_succ hp hq hq_odd hdvd
  let M := Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)
  let N : Subgroup M := (SemidirectProduct.inl : Multiplicative (Fin 2 → ZMod p) →* M).range
  have hN_frob : N.IsFrobeniusKernel :=
    isFrobeniusKernel_inl_range_semidirect_zmod hp hq hq_odd hdvd φ hφ
  have hN_card : Nat.card N = p ^ 2 :=
    (Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inl_injective).toEquiv.symm).trans
      (natCard_multiplicative_fin_two_zmod p)
  have hcopN : Nat.Coprime (Nat.card N) q := by
    rw [hN_card]
    exact ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
  rintro ⟨K, hK⟩
  have hQ_dvd : Nat.card (K ⧸ N.subgroupOf K) ∣ q := by
    let g := SemidirectProduct.rightHom.domRestrict K
    have hg_ker : g.ker = N.subgroupOf K := by
      ext ⟨x, hx⟩
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      change SemidirectProduct.rightHom x = 1 ↔ x ∈ N
      dsimp only [N]
      rw [← MonoidHom.mem_ker, SemidirectProduct.range_inl_eq_ker_rightHom]
    have hcard_Q : Nat.card (K ⧸ N.subgroupOf K) = Nat.card g.range := by
      rw [← hg_ker]; exact Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv
    rw [hcard_Q]
    exact dvd_trans (Subgroup.card_subgroup_dvd_card g.range) (natCard_multiplicative_zmod q).dvd
  have hcopQ : Nat.Coprime p (Nat.card (K ⧸ N.subgroupOf K)) :=
    ((Nat.coprime_primes hp hq).mpr hpq).coprime_dvd_right hQ_dvd
  exact not_exists_subgroup_card_mul_of_isFrobeniusKernel hN_frob hp.one_lt hq.one_lt hcopN hndvd
    K hK hcopQ

/-- For primes $p, q$ with $q$ odd and $q \mid p + 1$, every nontrivial homomorphism
$\varphi : C_q \to^* \mathrm{Aut}(C_p^2)$ makes $\mathbb{F}_p^2$ an irreducible
$C_q$-module. -/
theorem isIrreducibleGModule_semidirect_zmod {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_odd : Odd q) (hdvd : q ∣ p + 1)
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin 2 → ZMod p))) (hφ : φ ≠ 1) :
    let _ := distribMulActionOfMulAutHom φ
    IsIrreducibleGModule (Multiplicative (ZMod q)) (Fin 2 → ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hndvd : ¬ q ∣ p - 1 := not_dvd_sub_one_of_odd_prime_dvd_succ hp hq hq_odd hdvd
  have hfpf := fixedPointFree_of_ne_one_semidirect_zmod hp hq hq_odd hdvd φ hφ
  have hnt : Nontrivial (Fin 2 → ZMod p) := by
    rw [← Finite.one_lt_card_iff_nontrivial, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    have h2 : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
    omega
  refine ⟨hnt, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  by_cases htop : W = ⊤
  · exact Or.inr htop
  exfalso
  let W₀ : Subgroup (Multiplicative (Fin 2 → ZMod p)) := W.toSubgroup
  have hcardW₀ : Nat.card W₀ = p := by
    have hc : Nat.card (Fin 2 → ZMod p) = p ^ 2 := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp
      (hc ▸ AddSubgroup.card_addSubgroup_dvd_card W)
    have : Nontrivial W := (AddSubgroup.nontrivial_iff_ne_bot W).mpr hbot
    have hW_gt1 : 1 < Nat.card W := Finite.one_lt_card
    have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hk_eq; omega
    have hk2 : k ≠ 2 := fun h2 ↦ htop (AddSubgroup.eq_top_of_card_eq _ (by rw [hk_eq, h2, hc]))
    change Nat.card W = p
    rw [hk_eq, (by omega : k = 1), pow_one]
  obtain ⟨g, hg1⟩ : ∃ g : Multiplicative (ZMod q), g ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hφ (DFunLike.ext _ _ fun g ↦ DFunLike.ext _ _ fun x ↦ by rw [hall g, map_one]; rfl)
  let fw : ∀ w : W₀, φ g w.1 ∈ W₀ := fun w ↦ hW g w.1.toAdd w.2
  let f : W₀ →* W₀ :=
    { toFun := fun w ↦ ⟨φ g w.1, fw w⟩
      map_one' := Subtype.ext (map_one (φ g))
      map_mul' := fun a b ↦ Subtype.ext (map_mul (φ g) a.1 b.1) }
  have hf_inj : Function.Injective f :=
    fun a b hab ↦ Subtype.ext ((φ g).injective (congrArg Subtype.val hab))
  have hfq : ∀ w : W₀, (f^[q]) w = w := fun w ↦ by
    have hiter : ∀ r : ℕ, ((f^[r]) w).1 = ((φ g) ^ r) w.1 := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply']; change φ g ((f^[r]) w).1 = _
        rw [ih, pow_succ', MulAut.mul_apply]
    have hq1 : g ^ q = 1 :=
      (congrArg (fun k ↦ g ^ k = 1) (natCard_multiplicative_zmod q)).mp (pow_natCard_eq_one g)
    exact Subtype.ext (by rw [hiter q, ← map_pow, hq1, map_one]; rfl)
  have hfix : ∀ w : W₀, f w = w :=
    iterate_map_eq_id_of_prime_card hp hq hcardW₀ hndvd f hf_inj hfq
  have : Nontrivial W := (AddSubgroup.nontrivial_iff_ne_bot W).mpr hbot
  obtain ⟨⟨w, hw⟩, hw0⟩ := exists_ne (0 : W)
  let w₀ : W₀ := ⟨Multiplicative.ofAdd w, hw⟩
  have hw₀_ne1 : w₀ ≠ 1 := fun h1 ↦ hw0 (Subtype.ext (congrArg (fun z : W₀ ↦ z.1.toAdd) h1))
  exact hw₀_ne1 (Subtype.ext (hfpf g hg1 w₀.1 (congrArg Subtype.val (hfix w₀))))

/-! ### 3. Exact Subgroup-Order Spectrum and CLT Degree of (C_p^2 ⋊ C_q) × C_q^n -/

private lemma not_exists_subgroup_card_semidirect_prod_pi_zmod {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq_odd : Odd q) (hdvd : q ∣ p + 1)
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin 2 → ZMod p))) (hφ : φ ≠ 1) :
    ¬ ∃ H : Subgroup
        ((Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)) ×
          (Fin n → Multiplicative (ZMod q))),
        Nat.card H = p * q ^ (n + 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hpq : p ≠ q := ne_of_prime_dvd_succ hq hdvd
  let M := Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)
  let Q := Fin n → Multiplicative (ZMod q)
  have hcardM : Nat.card M = p ^ 2 * q := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
      natCard_multiplicative_fin_two_zmod, natCard_multiplicative_zmod]
  have hcardQ : Nat.card Q = q ^ n := by
    rw [Nat.card_fun, natCard_multiplicative_zmod, Nat.card_fin]
  rintro ⟨H, hH⟩
  let π : H →* M := (MonoidHom.fst M Q).comp H.subtype
  have hker_dvd : Nat.card π.ker ∣ q ^ n := by
    let ψ : π.ker →* Q := (MonoidHom.snd M Q).comp (H.subtype.comp π.ker.subtype)
    have hψ_inj : Function.Injective ψ :=
      (injective_iff_map_eq_one ψ).mpr fun x hx ↦ Subtype.ext (Subtype.ext (Prod.ext x.2 hx))
    rw [Nat.card_congr (MonoidHom.ofInjective hψ_inj).toEquiv, ← hcardQ]
    exact Subgroup.card_subgroup_dvd_card ψ.range
  have hrange_dvd : Nat.card π.range ∣ p ^ 2 * q :=
    hcardM ▸ Subgroup.card_subgroup_dvd_card π.range
  have hmul : Nat.card π.ker * Nat.card π.range = p * q ^ (n + 1) := by
    rw [Subgroup.card_ker_mul_card_range π, hH]
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hq).mp hker_dvd
  have hrange_eq1 : Nat.card π.range = p * q ^ (n + 1 - k) := by
    have hpow_split : p * q ^ (n + 1) = q ^ k * (p * q ^ (n + 1 - k)) := by
      calc p * q ^ (n + 1)
          = p * (q ^ k * q ^ (n + 1 - k)) := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega : k ≤ n + 1)]
        _ = q ^ k * (p * q ^ (n + 1 - k)) := by ring
    rw [hk_eq, hpow_split] at hmul
    exact Nat.mul_left_cancel (pow_pos hq.pos k) hmul
  have hp_dvd_range : p ∣ Nat.card π.range := ⟨q ^ (n + 1 - k), hrange_eq1⟩
  have hq_dvd_range : q ∣ Nat.card π.range :=
    hrange_eq1 ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega : n + 1 - k ≠ 0)) p
  have hpq_dvd_range : p * q ∣ Nat.card π.range :=
    ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hp_dvd_range hq_dvd_range
  have hnp2_dvd_range : ¬ p ^ 2 ∣ Nat.card π.range := fun hp2 ↦ by
    have hp2_dvd : p ^ 2 ∣ p * q ^ (n + 1) := hp2.trans ⟨Nat.card π.ker, by rw [← hmul, mul_comm]⟩
    have hp_dvd_qpow : p ∣ q ^ (n + 1) :=
      (Nat.mul_dvd_mul_iff_left hp.pos).mp (sq p ▸ hp2_dvd)
    have hcop : Nat.Coprime p (q ^ (n + 1)) := ((Nat.coprime_primes hp hq).mpr hpq).pow_right _
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_dvd_qpow)
  obtain ⟨m, hm⟩ := hpq_dvd_range
  have hm_dvd_p : m ∣ p := by
    rw [hm, show p ^ 2 * q = p * q * p by ring] at hrange_dvd
    exact (Nat.mul_dvd_mul_iff_left (mul_pos hp.pos hq.pos)).mp hrange_dvd
  rcases hp.eq_one_or_self_of_dvd m hm_dvd_p with rfl | rfl
  · rw [mul_one] at hm
    exact not_exists_subgroup_card_mul_semidirect_zmod hp hq hq_odd hdvd φ hφ ⟨π.range, hm⟩
  · exact hnp2_dvd_range ⟨q, by rw [hm]; ring⟩

private lemma exists_subgroup_card_semidirect_prod_pi_zmod {p q n d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdvd : d ∣ p ^ 2 * q ^ (n + 1))
    (hne : d ≠ p * q ^ (n + 1))
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin 2 → ZMod p))) :
    ∃ H : Subgroup
        ((Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)) ×
          (Fin n → Multiplicative (ZMod q))),
        Nat.card H = d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)) :=
    finite_semidirect_zmod hp hq φ
  let M := Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)
  let Q := Fin n → Multiplicative (ZMod q)
  have hcardM : Nat.card M = p ^ 2 * q := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
      natCard_multiplicative_fin_two_zmod, natCard_multiplicative_zmod]
  have hcardQ : Nat.card Q = q ^ n := by
    rw [Nat.card_fun, natCard_multiplicative_zmod, Nat.card_fin]
  have hQ_clt : IsCLT Q := IsCLT.of_isMulCommutative
  obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hdvd
  obtain ⟨a, ha_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
  obtain ⟨b, hb_le, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd₂
  have mk_prod : ∀ {m₁ m₂ : ℕ}, (∃ H₁ : Subgroup M, Nat.card H₁ = m₁) →
      (∃ H₂ : Subgroup Q, Nat.card H₂ = m₂) →
      ∃ H : Subgroup (M × Q), Nat.card H = m₁ * m₂ := by
    rintro m₁ m₂ ⟨H₁, rfl⟩ ⟨H₂, rfl⟩
    refine ⟨H₁.prod H₂, ?_⟩
    exact (Nat.card_congr (H₁.prodEquiv H₂).toEquiv).trans (Nat.card_prod H₁ H₂)
  have hM1 : ∃ H₁ : Subgroup M, Nat.card H₁ = p ^ 0 := ⟨⊥, Subgroup.card_bot⟩
  have hMp : ∃ H₁ : Subgroup M, Nat.card H₁ = p ^ 1 := Sylow.exists_subgroup_card_pow_prime p
    (n := 1) (by rw [hcardM, pow_one, sq]; exact dvd_mul_of_dvd_left (dvd_mul_right p p) q)
  have hMp2 : ∃ H₁ : Subgroup M, Nat.card H₁ = p ^ 2 :=
    ⟨(SemidirectProduct.inl : Multiplicative (Fin 2 → ZMod p) →* M).range,
      (Nat.card_congr
        (MonoidHom.ofInjective SemidirectProduct.inl_injective).toEquiv.symm).trans
          (natCard_multiplicative_fin_two_zmod p)⟩
  have hMq : ∃ H₁ : Subgroup M, Nat.card H₁ = q :=
    ⟨(SemidirectProduct.inr : Multiplicative (ZMod q) →* M).range,
      (Nat.card_congr
        (MonoidHom.ofInjective SemidirectProduct.inr_injective).toEquiv.symm).trans
          (natCard_multiplicative_zmod q)⟩
  have hMtop : ∃ H₁ : Subgroup M, Nat.card H₁ = p ^ 2 * q := ⟨⊤, Subgroup.card_top.trans hcardM⟩
  by_cases hb_eq : b = n + 1
  · subst hb_eq
    have ha_ne1 : a ≠ 1 := fun h1 ↦ hne (by rw [h1, pow_one])
    rcases (by omega : a = 0 ∨ a = 2) with rfl | rfl
    · rw [pow_zero, one_mul, pow_succ']
      exact mk_prod hMq ⟨⊤, Subgroup.card_top.trans hcardQ⟩
    · rw [pow_succ' q n, ← mul_assoc]
      exact mk_prod hMtop ⟨⊤, Subgroup.card_top.trans hcardQ⟩
  · have hQ_sub : ∃ H₂ : Subgroup Q, Nat.card H₂ = q ^ b :=
      hQ_clt.exists_subgroup_card (hcardQ ▸ Nat.pow_dvd_pow q (by omega : b ≤ n))
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · exact mk_prod hM1 hQ_sub
    · exact mk_prod hMp hQ_sub
    · exact mk_prod hMp2 hQ_sub

/-- For primes $p, q$ with $q$ odd and $q \mid p + 1$ and any nontrivial homomorphism
$\varphi : C_q \to^* \mathrm{Aut}(C_p^2)$, a divisor $d \mid p^2 q^{n+1}$ occurs as the order
of a subgroup of $(C_p^2 \rtimes_\varphi C_q) \times C_q^n$ if and only if $d \ne p q^{n+1}$. -/
theorem exists_subgroup_card_semidirect_prod_pi_zmod_iff {p q n d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq_odd : Odd q) (hdvd : q ∣ p + 1)
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin 2 → ZMod p))) (hφ : φ ≠ 1)
    (hd : d ∣ p ^ 2 * q ^ (n + 1)) :
    (∃ H : Subgroup
        ((Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)) ×
          (Fin n → Multiplicative (ZMod q))),
        Nat.card H = d) ↔
      d ≠ p * q ^ (n + 1) :=
  ⟨fun ⟨H, hH⟩ hbad ↦
      not_exists_subgroup_card_semidirect_prod_pi_zmod hp hq hq_odd hdvd φ hφ ⟨H, hH.trans hbad⟩,
    fun hne ↦ exists_subgroup_card_semidirect_prod_pi_zmod hp hq hd hne φ⟩

/-- For primes $p, q$ with $q$ odd and $q \mid p + 1$, every nontrivial semidirect product
$(C_p^2 \rtimes_\varphi C_q) \times C_q^n$ ($n \ge 0$) has CLT degree $(3n + 5) / (3n + 6)$. -/
theorem cltDegree_semidirect_prod_pi_zmod {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_odd : Odd q) (hdvd : q ∣ p + 1)
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin 2 → ZMod p))) (hφ : φ ≠ 1)
    (n : ℕ) :
    cltDegree
        ((Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)) ×
          (Fin n → Multiplicative (ZMod q))) =
      (3 * n + 5 : ℝ) / (3 * n + 6 : ℝ) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hpq : p ≠ q := ne_of_prime_dvd_succ hq hdvd
  let G :=
    (Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)) ×
      (Fin n → Multiplicative (ZMod q))
  have hcardG : Nat.card G = p ^ 2 * q ^ (n + 1) := by
    rw [Nat.card_prod, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
      natCard_multiplicative_fin_two_zmod, natCard_multiplicative_zmod, Nat.card_fun,
      natCard_multiplicative_zmod, Nat.card_fin, mul_assoc, ← pow_succ']
  have hcop : Nat.Coprime (p ^ 2) (q ^ (n + 1)) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow 2 (n + 1)
  have hcard_div : (Nat.card G).divisors.card = 3 * n + 6 := by
    rw [hcardG, Nat.Coprime.card_divisors_mul hcop, Nat.divisors_prime_pow hp,
      Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_map, Finset.card_range,
      Finset.card_range]
    ring
  let bad := p * q ^ (n + 1)
  have hbad_mem : bad ∈ (Nat.card G).divisors := by
    rw [hcardG, Nat.mem_divisors]
    refine ⟨mul_dvd_mul_right (by rw [sq]; exact dvd_mul_right p p) _,
      mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  have hfilter :
      ((Nat.card G).divisors.filter fun d ↦ ∃ H : Subgroup G, Nat.card H = d) =
        (Nat.card G).divisors.erase bad := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors]
    refine ⟨fun ⟨⟨hd_dvd, hG_ne0⟩, hex⟩ ↦ ⟨?_, ⟨hd_dvd, hG_ne0⟩⟩,
      fun ⟨hne_bad, ⟨hd_dvd, hG_ne0⟩⟩ ↦ ⟨⟨hd_dvd, hG_ne0⟩, ?_⟩⟩
    · exact (exists_subgroup_card_semidirect_prod_pi_zmod_iff hp hq hq_odd hdvd φ hφ
        (hcardG ▸ hd_dvd)).mp hex
    · exact (exists_subgroup_card_semidirect_prod_pi_zmod_iff hp hq hq_odd hdvd φ hφ
        (hcardG ▸ hd_dvd)).mpr hne_bad
  have hcount : subgroupOrderCount G = 3 * n + 5 := by
    rw [subgroupOrderCount_eq_card_filter, hfilter, Finset.card_erase_of_mem hbad_mem, hcard_div]
    omega
  rw [cltDegree_def, hcount, hcard_div]
  push_cast
  rfl

/-- For primes $p, q$ with $q$ odd and $q \mid p + 1$, every nontrivial semidirect product
$(C_p^2 \rtimes_\varphi C_q) \times C_q^n$ ($n \ge 0$) is non-CLT. -/
theorem not_isCLT_semidirect_prod_pi_zmod {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_odd : Odd q) (hdvd : q ∣ p + 1)
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin 2 → ZMod p))) (hφ : φ ≠ 1)
    (n : ℕ) :
    ¬ IsCLT
        ((Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)) ×
          (Fin n → Multiplicative (ZMod q))) := by
  have : Finite (Multiplicative (Fin 2 → ZMod p) ⋊[φ] Multiplicative (ZMod q)) :=
    finite_semidirect_zmod hp hq φ
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [← cltDegree_lt_one_iff, cltDegree_semidirect_prod_pi_zmod hp hq hq_odd hdvd φ hφ n,
    div_lt_one (by positivity)]
  linarith

/-! ### 4. Canonical Realization via GF(p^2)^x -/

section CanonicalConstruction

/-- For primes $p, q$ with $q \mid p + 1$, $\mathbb{F}_{p^2}^\times$ contains a unit of
multiplicative order $q$. -/
theorem exists_galoisField_unit_orderOf {p q : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hq : q.Prime) (hdvd : q ∣ p + 1) :
    ∃ ζ : (GaloisField p 2)ˣ, orderOf ζ = q := by
  have : Fact q.Prime := ⟨hq⟩
  have hcardU : Nat.card (GaloisField p 2)ˣ = p ^ 2 - 1 := by
    rw [Nat.card_units, GaloisField.card p 2 (by decide)]
  have hp1 : 1 ≤ p := hp.pos
  have hp2_1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hmul_eq : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [hp1, hp2_1]; ring
  have hdvdU : q ∣ Nat.card (GaloisField p 2)ˣ := by
    rw [hcardU, hmul_eq]; exact dvd_mul_of_dvd_right hdvd (p - 1)
  exact exists_prime_orderOf_dvd_card' (G := (GaloisField p 2)ˣ) q hdvdU

/-- Canonical unit of order $q$ in $\mathbb{F}_{p^2}^\times$ for primes $p, q$ with
$q \mid p + 1$. -/
noncomputable def denseSemidirectUnit {p q : ℕ} [Fact p.Prime] (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p + 1) : (GaloisField p 2)ˣ :=
  Classical.choose (exists_galoisField_unit_orderOf hp hq hdvd)

/-- Specification of `denseSemidirectUnit`: its multiplicative order equals $q$. -/
theorem denseSemidirectUnit_orderOf {p q : ℕ} [Fact p.Prime] (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p + 1) :
    orderOf (denseSemidirectUnit hp hq hdvd) = q :=
  Classical.choose_spec (exists_galoisField_unit_orderOf hp hq hdvd)

/-- Additive equivalence $\mathbb{F}_{p^2} \simeq_+ \mathbb{F}_p^2$ via an
$\mathbb{F}_p$-basis. -/
noncomputable def galoisFieldAddEquiv (p : ℕ) [Fact p.Prime] :
    GaloisField p 2 ≃+ (Fin 2 → ZMod p) :=
  let hfr : Module.finrank (ZMod p) (GaloisField p 2) = 2 := GaloisField.finrank p (by decide)
  ((Module.finBasis (ZMod p) (GaloisField p 2)).reindex (finCongr hfr)).equivFun.toAddEquiv

/-- Homomorphism embedding $\mathbb{F}_{p^2}^\times$ into $\mathrm{Aut}(C_p^2)$ via
`galoisFieldAddEquiv`. -/
noncomputable def denseSemidirectUnitHom (p : ℕ) [Fact p.Prime] :
    (GaloisField p 2)ˣ →* MulAut (Multiplicative (Fin 2 → ZMod p)) :=
  let e := galoisFieldAddEquiv p
  let mulAddEquiv (u : (GaloisField p 2)ˣ) : GaloisField p 2 ≃+ GaloisField p 2 :=
    { toFun := fun x ↦ (u : GaloisField p 2) * x
      invFun := fun x ↦ ((u⁻¹ : (GaloisField p 2)ˣ) : GaloisField p 2) * x
      left_inv := fun x ↦ by
        change ((u⁻¹ : (GaloisField p 2)ˣ) : GaloisField p 2) * ((u : GaloisField p 2) * x) = x
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun x ↦ by
        change (u : GaloisField p 2) * (((u⁻¹ : (GaloisField p 2)ˣ) : GaloisField p 2) * x) = x
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      map_add' := fun x y ↦ mul_add _ x y }
  { toFun := fun u ↦ ((e.symm.trans (mulAddEquiv u)).trans e).toMultiplicative
    map_one' := DFunLike.ext _ _ fun x ↦ by
      change Multiplicative.ofAdd (e ((1 : GaloisField p 2) * e.symm x.toAdd)) = x
      simp
    map_mul' := fun u₁ u₂ ↦ DFunLike.ext _ _ fun x ↦ by
      change Multiplicative.ofAdd (e (((u₁ * u₂ : (GaloisField p 2)ˣ) : GaloisField p 2) *
        e.symm x.toAdd)) =
        Multiplicative.ofAdd (e ((u₁ : GaloisField p 2) *
          e.symm (e ((u₂ : GaloisField p 2) * e.symm x.toAdd))))
      simp [mul_assoc] }

/-- Evaluation of `denseSemidirectUnitHom` on a unit and vector. -/
@[simp, grind =]
theorem denseSemidirectUnitHom_apply {p : ℕ} [Fact p.Prime] (u : (GaloisField p 2)ˣ)
    (x : Multiplicative (Fin 2 → ZMod p)) :
    denseSemidirectUnitHom p u x =
      Multiplicative.ofAdd (galoisFieldAddEquiv p
        ((u : GaloisField p 2) * (galoisFieldAddEquiv p).symm x.toAdd)) := by
  rfl

private lemma denseSemidirectUnitHom_injective {p : ℕ} [Fact p.Prime] :
    Function.Injective (denseSemidirectUnitHom p) := fun u₁ u₂ h ↦ by
  have happ := congrArg (fun f : MulAut (Multiplicative (Fin 2 → ZMod p)) ↦
    (galoisFieldAddEquiv p).symm (f (Multiplicative.ofAdd (galoisFieldAddEquiv p 1))).toAdd) h
  exact Units.ext (by simpa [denseSemidirectUnitHom_apply] using happ)

/-- Canonical nontrivial homomorphism
`Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin 2 → ZMod p))` for primes $p, q$ with
$q \mid p + 1$, constructed from `denseSemidirectUnit` of order $q$ in
$\mathbb{F}_{p^2}^\times$. -/
noncomputable def denseSemidirectAction {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p + 1) :
    Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin 2 → ZMod p)) :=
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let ζ := denseSemidirectUnit hp hq hdvd
  let powHom : Multiplicative (ZMod q) →* (GaloisField p 2)ˣ :=
    { toFun := fun x ↦ ζ ^ x.toAdd.val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hq_pow : ζ ^ q = 1 :=
          denseSemidirectUnit_orderOf hp hq hdvd ▸ pow_orderOf_eq_one ζ
        have hadd : (a * b).toAdd.val = (a.toAdd.val + b.toAdd.val) % q := by
          change (a.toAdd + b.toAdd).val = _
          exact ZMod.val_add a.toAdd b.toAdd
        rw [hadd, ← pow_add]
        have hdiv : (a.toAdd.val + b.toAdd.val) =
            q * ((a.toAdd.val + b.toAdd.val) / q) + (a.toAdd.val + b.toAdd.val) % q :=
          (Nat.div_add_mod _ _).symm
        nth_rw 2 [hdiv]
        rw [pow_add, pow_mul, hq_pow, one_pow, one_mul] }
  (denseSemidirectUnitHom p).comp powHom

/-- Evaluation of `denseSemidirectAction` on an element of `Multiplicative (ZMod q)`. -/
@[simp, grind =]
theorem denseSemidirectAction_apply {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p + 1) (x : Multiplicative (ZMod q)) :
    denseSemidirectAction hp hq hdvd x =
      @denseSemidirectUnitHom p ⟨hp⟩ (@denseSemidirectUnit p q ⟨hp⟩ hp hq hdvd ^ x.toAdd.val) := by
  rfl

/-- The canonical action `denseSemidirectAction` is nontrivial. -/
theorem denseSemidirectAction_ne_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p + 1) :
    denseSemidirectAction hp hq hdvd ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  have hζ_ne1 : denseSemidirectUnit hp hq hdvd ≠ 1 := fun h1 ↦ hq.ne_one <| by
    rw [← denseSemidirectUnit_orderOf hp hq hdvd, h1, orderOf_one]
  intro htriv
  have hval : denseSemidirectAction hp hq hdvd (Multiplicative.ofAdd (1 : ZMod q)) = 1 := by
    rw [htriv]; rfl
  rw [denseSemidirectAction_apply, toAdd_ofAdd, ZMod.val_one, pow_one,
    ← map_one (denseSemidirectUnitHom p)] at hval
  exact hζ_ne1 (denseSemidirectUnitHom_injective hval)

/-- Explicit finite non-CLT family $G_{p,q}^n = (C_p^2 \rtimes C_q) \times C_q^n$ for primes
$p, q$ with $q \mid p + 1$. -/
abbrev DenseSemidirectGroup {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p + 1)
    (n : ℕ) : Type :=
  (Multiplicative (Fin 2 → ZMod p) ⋊[denseSemidirectAction hp hq hdvd]
    Multiplicative (ZMod q)) × (Fin n → Multiplicative (ZMod q))

/-- Each group `DenseSemidirectGroup` is finite. -/
theorem finite_denseSemidirectGroup {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p + 1) (n : ℕ) :
    Finite (DenseSemidirectGroup hp hq hdvd n) := by
  have : Finite (Multiplicative (Fin 2 → ZMod p) ⋊[denseSemidirectAction hp hq hdvd]
      Multiplicative (ZMod q)) :=
    finite_semidirect_zmod hp hq (denseSemidirectAction hp hq hdvd)
  have : NeZero q := ⟨hq.ne_zero⟩
  infer_instance

/-- The order of `DenseSemidirectGroup` is $p^2 q^{n+1}$. -/
theorem natCard_denseSemidirectGroup {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p + 1) (n : ℕ) :
    Nat.card (DenseSemidirectGroup hp hq hdvd n) = p ^ 2 * q ^ (n + 1) := by
  rw [Nat.card_prod, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
    natCard_multiplicative_fin_two_zmod, natCard_multiplicative_zmod, Nat.card_fun,
    natCard_multiplicative_zmod, Nat.card_fin, mul_assoc, ← pow_succ']

/-- The CLT degree of `DenseSemidirectGroup` equals $(3n + 5) / (3n + 6)$. -/
theorem cltDegree_denseSemidirectGroup {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_odd : Odd q) (hdvd : q ∣ p + 1) (n : ℕ) :
    cltDegree (DenseSemidirectGroup hp hq hdvd n) = (3 * n + 5 : ℝ) / (3 * n + 6 : ℝ) :=
  cltDegree_semidirect_prod_pi_zmod hp hq hq_odd hdvd (denseSemidirectAction hp hq hdvd)
    (denseSemidirectAction_ne_one hp hq hdvd) n

/-- Every group in `DenseSemidirectGroup` (with $q$ odd) is non-CLT. -/
theorem not_isCLT_denseSemidirectGroup {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_odd : Odd q) (hdvd : q ∣ p + 1) (n : ℕ) :
    ¬ IsCLT (DenseSemidirectGroup hp hq hdvd n) :=
  not_isCLT_semidirect_prod_pi_zmod hp hq hq_odd hdvd (denseSemidirectAction hp hq hdvd)
    (denseSemidirectAction_ne_one hp hq hdvd) n

end CanonicalConstruction

end Papers.arxiv_2403_05774
