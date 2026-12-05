module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "Element orders in
   extraspecial groups", arXiv:2405.04141, https://arxiv.org/abs/2405.04141. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2405_04141.IteratedCentralProducts

import Mathlib.Tactic.Ring

/-!
# Factor-Exchange Isomorphism $He_p \\circ C_{p^2} \\simeq_* M_{p^3} \\circ C_{p^2}$

Formalizes the odd-prime factor-exchange isomorphism $He_p \\circ C_{p^2} \\simeq_* M_{p^3}
    \\circ C_{p^2}$
(`main.tex` Section 2, line 124).
-/

public section

namespace Papers.arxiv_2405_04141

open Subgroup
open scoped commutatorElement

lemma heisenberg_decomp {p : ℕ} [NeZero p] (a : TauCeti.HeisenbergGroup (ZMod p)) :
    a = TauCeti.HeisenbergGroup.genU p ^ a.y.val *
      TauCeti.HeisenbergGroup.genV p ^ a.x.val * TauCeti.HeisenbergGroup.genW p ^ a.z.val := by
  rw [TauCeti.HeisenbergGroup.pow_eq, TauCeti.HeisenbergGroup.pow_eq,
    TauCeti.HeisenbergGroup.pow_eq]
  ext <;> simp [nsmul_eq_mul]

lemma modular_decomp {p : ℕ} [NeZero p] (g : ModularMaximalCyclicGroup p 0) :
    g = ModularMaximalCyclicGroup.genU p ^ (Multiplicative.toAdd g.left).val *
      ModularMaximalCyclicGroup.genV p ^ (Multiplicative.toAdd g.right).val := by
  have h1 : ModularMaximalCyclicGroup.genU p ^ (Multiplicative.toAdd g.left).val =
      SemidirectProduct.inl g.left := by
    rw [ModularMaximalCyclicGroup.genU_def, ← SemidirectProduct.inl.map_pow]
    congr 1; exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
  have h2 : ModularMaximalCyclicGroup.genV p ^ (Multiplicative.toAdd g.right).val =
      SemidirectProduct.inr g.right := by
    rw [ModularMaximalCyclicGroup.genV_def, ← SemidirectProduct.inr.map_pow]
    congr 1; exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
  rw [h1, h2]
  refine SemidirectProduct.ext ?_ ?_ <;> simp

lemma modular_genU_pow_prime_mem_center (p : ℕ) [Fact p.Prime] :
    (ModularMaximalCyclicGroup.genU p) ^ p ∈
      Subgroup.center (ModularMaximalCyclicGroup p 0) := by
  have hcomm : ⁅ModularMaximalCyclicGroup.genV p, ModularMaximalCyclicGroup.genU p⁆ =
      (ModularMaximalCyclicGroup.genU p) ^ p := by
    rw [commutatorElement_def, ModularMaximalCyclicGroup.genV_mul_genU p, mul_inv_cancel_right]
    exact (congrArg (· * (ModularMaximalCyclicGroup.genU p)⁻¹)
      (pow_succ (ModularMaximalCyclicGroup.genU p) p)).trans (mul_inv_cancel_right _ _)
  rw [← (isExtraspecialPGroup_iff.mp
      (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.1,
    ← hcomm, _root_.commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma modular_comm_genV_genU (p : ℕ) [Fact p.Prime] :
    ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p =
      ModularMaximalCyclicGroup.genU p * ModularMaximalCyclicGroup.genV p *
        ModularMaximalCyclicGroup.genU p ^ p := by
  calc ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p
      = ModularMaximalCyclicGroup.genU p ^ (p + 1) * ModularMaximalCyclicGroup.genV p :=
          ModularMaximalCyclicGroup.genV_mul_genU p
    _ = (ModularMaximalCyclicGroup.genU p * ModularMaximalCyclicGroup.genU p ^ p) *
          ModularMaximalCyclicGroup.genV p :=
          congrArg (· * ModularMaximalCyclicGroup.genV p)
            (pow_succ' (ModularMaximalCyclicGroup.genU p) p)
    _ = ModularMaximalCyclicGroup.genU p *
          (ModularMaximalCyclicGroup.genU p ^ p * ModularMaximalCyclicGroup.genV p) :=
          mul_assoc _ _ _
    _ = ModularMaximalCyclicGroup.genU p *
          (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p ^ p) := by
          congr 1; exact (Subgroup.mem_center_iff.mp (modular_genU_pow_prime_mem_center p) _).symm
    _ = ModularMaximalCyclicGroup.genU p * ModularMaximalCyclicGroup.genV p *
          ModularMaximalCyclicGroup.genU p ^ p := (mul_assoc _ _ _).symm

lemma modular_genU_pow_prime_pow_prime (p : ℕ) :
    (ModularMaximalCyclicGroup.genU p ^ p) ^ p = 1 := by
  rw [← pow_mul, ← sq]; exact ModularMaximalCyclicGroup.genU_pow_sq p

lemma heisenberg_genV_inv_mul_genU (p : ℕ) :
    (TauCeti.HeisenbergGroup.genV p)⁻¹ * TauCeti.HeisenbergGroup.genU p =
      TauCeti.HeisenbergGroup.genU p * (TauCeti.HeisenbergGroup.genV p)⁻¹ *
        (TauCeti.HeisenbergGroup.genW p)⁻¹ := by
  let u := TauCeti.HeisenbergGroup.genU p
  let v := TauCeti.HeisenbergGroup.genV p
  let w := TauCeti.HeisenbergGroup.genW p
  have hwv : Commute w v := TauCeti.HeisenbergGroup.genW_mul_genV p
  have h1 : u * v⁻¹ = (v⁻¹ * u) * w := by
    calc u * v⁻¹ = v⁻¹ * (v * u) * v⁻¹ := by simp only [inv_mul_cancel_left]
      _ = v⁻¹ * (u * v * w) * v⁻¹ := by rw [TauCeti.HeisenbergGroup.genV_mul_genU p]
      _ = (v⁻¹ * u) * (v * (w * v⁻¹)) := by simp only [mul_assoc]
      _ = (v⁻¹ * u) * w := by rw [hwv.inv_right.eq, ← mul_assoc v, mul_inv_cancel, one_mul]
  rw [h1, mul_inv_cancel_right]

lemma modular_genV_mul_genU_inv (p : ℕ) [Fact p.Prime] :
    ModularMaximalCyclicGroup.genV p * (ModularMaximalCyclicGroup.genU p)⁻¹ =
      (ModularMaximalCyclicGroup.genU p)⁻¹ * ModularMaximalCyclicGroup.genV p *
        (ModularMaximalCyclicGroup.genU p ^ p)⁻¹ := by
  let u := ModularMaximalCyclicGroup.genU p
  let v := ModularMaximalCyclicGroup.genV p
  have hcu : Commute (u ^ p) u⁻¹ := (Commute.self_pow u p).symm.inv_right
  have h1 : u⁻¹ * v = (v * u⁻¹) * u ^ p := by
    calc u⁻¹ * v = u⁻¹ * (v * (u * u⁻¹)) := by rw [mul_inv_cancel, mul_one]
      _ = u⁻¹ * ((v * u) * u⁻¹) := by rw [mul_assoc v u u⁻¹]
      _ = u⁻¹ * ((u * v * u ^ p) * u⁻¹) := by rw [modular_comm_genV_genU p]
      _ = (u⁻¹ * u) * (v * (u ^ p * u⁻¹)) := by simp only [mul_assoc]
      _ = v * (u⁻¹ * u ^ p) := by rw [inv_mul_cancel, one_mul, hcu.eq]
      _ = (v * u⁻¹) * u ^ p := by rw [mul_assoc]
  rw [h1, mul_inv_cancel_right]

/-- For finite groups $H_1, H_2$ of prime order $p$, construct an isomorphism $H_1 \simeq_* H_2$
sending a chosen nontrivial element $x \in H_1$ to a chosen nontrivial element $y \in H_2$. -/
@[expose] noncomputable def mulEquivOfPrimeOrderGen {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    [Finite H₁] [Finite H₂] {p : ℕ} [Fact p.Prime]
    (h1 : Nat.card H₁ = p) (h2 : Nat.card H₂ = p)
    {x : H₁} (hx : x ≠ 1) {y : H₂} (hy : y ≠ 1) : H₁ ≃* H₂ := by
  let e₁ := primeOrderMulEquivZModAux h1
  let e₂ := primeOrderMulEquivZModAux h2
  let a : ZMod p := Multiplicative.toAdd (e₁ x)
  let b : ZMod p := Multiplicative.toAdd (e₂ y)
  have ha : a ≠ 0 := fun h ↦
    hx (e₁.injective (Multiplicative.toAdd.injective (by simpa [a] using h)))
  have hb : b ≠ 0 := fun h ↦
    hy (e₂.injective (Multiplicative.toAdd.injective (by simpa [b] using h)))
  let scale : Multiplicative (ZMod p) ≃* Multiplicative (ZMod p) :=
    { toFun := fun u ↦ Multiplicative.ofAdd ((b * a⁻¹) * Multiplicative.toAdd u)
      invFun := fun u ↦ Multiplicative.ofAdd ((a * b⁻¹) * Multiplicative.toAdd u)
      left_inv := fun u ↦ Multiplicative.toAdd.injective <| by
        simp only [toAdd_ofAdd]
        calc (a * b⁻¹) * ((b * a⁻¹) * Multiplicative.toAdd u)
            = (a * a⁻¹) * (b * b⁻¹) * Multiplicative.toAdd u := by ring
          _ = Multiplicative.toAdd u := by
              rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, one_mul, one_mul]
      right_inv := fun u ↦ Multiplicative.toAdd.injective <| by
        simp only [toAdd_ofAdd]
        calc (b * a⁻¹) * ((a * b⁻¹) * Multiplicative.toAdd u)
            = (b * b⁻¹) * (a * a⁻¹) * Multiplicative.toAdd u := by ring
          _ = Multiplicative.toAdd u := by
              rw [mul_inv_cancel₀ hb, mul_inv_cancel₀ ha, one_mul, one_mul]
      map_mul' := fun u v ↦ Multiplicative.toAdd.injective <| by
        simp only [toAdd_ofAdd, toAdd_mul, mul_add] }
  exact (e₁.trans scale).trans e₂.symm

lemma mulEquivOfPrimeOrderGen_apply {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    [Finite H₁] [Finite H₂] {p : ℕ} [Fact p.Prime]
    (h1 : Nat.card H₁ = p) (h2 : Nat.card H₂ = p)
    {x : H₁} (hx : x ≠ 1) {y : H₂} (hy : y ≠ 1) :
    mulEquivOfPrimeOrderGen h1 h2 hx hy x = y := by
  dsimp only [mulEquivOfPrimeOrderGen, MulEquiv.trans_apply]
  apply (primeOrderMulEquivZModAux h2).injective; rw [MulEquiv.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd]
  have ha : Multiplicative.toAdd (primeOrderMulEquivZModAux h1 x) ≠ 0 := fun h ↦
    hx ((primeOrderMulEquivZModAux h1).injective
      (Multiplicative.toAdd.injective (by simpa using h)))
  rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]

/-- For any prime $p$, central products with $\langle p \rangle \le C_{p^2}$ are independent of
the identifying isomorphism $\theta : Z_1 \simeq_* \langle p \rangle$. -/
noncomputable def centralProductPrimeSq_independent_of_theta {p : ℕ} [Fact p.Prime]
    {G₁ : Type*} [Group G₁] {Z₁ : Subgroup G₁} (hZ₁ : Z₁ ≤ Subgroup.center G₁)
    (θ₁ θ₂ : Z₁ ≃* Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) :
    Group.CentralProduct hZ₁ (by rw [Subgroup.center_eq_top]; exact le_top) θ₁ ≃*
      Group.CentralProduct hZ₁ (by rw [Subgroup.center_eq_top]; exact le_top) θ₂ := by
  have hp : p.Prime := Fact.out
  have hZ_p2 : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
      Subgroup.center (Multiplicative (ZMod (p ^ 2))) :=
          by rw [Subgroup.center_eq_top]; exact le_top
  let α_Z : ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) := θ₁.symm.trans θ₂
  let g₀ : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) :=
    ⟨Multiplicative.ofAdd (p : ZMod (p ^ 2)), Subgroup.mem_zpowers _⟩
  have hex := Subgroup.mem_zpowers_iff.mp (α_Z g₀).2
  let k := Classical.choose hex
  have hk := Classical.choose_spec hex
  let c : ZMod (p ^ 2) := (k : ZMod (p ^ 2))
  have hg₀_ne : g₀ ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun u : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ↦
      Multiplicative.toAdd (u : Multiplicative (ZMod (p ^ 2)))) h
    simp only [g₀, Subgroup.coe_one, toAdd_ofAdd, toAdd_one] at h0
    have hle := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p (p ^ 2)).mp h0)
    nlinarith [hp.one_lt]
  have hαg₀_val : ((α_Z g₀ : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) :
      Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (c * (p : ZMod (p ^ 2))) := by
    rw [← hk]
    exact Multiplicative.toAdd.injective (by dsimp only [c, k]; simp [zsmul_eq_mul])
  have hndvd : ¬ (p ∣ c.val) := by
    rintro ⟨q, hq⟩
    have hc_eq : c = (p : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c, hq, Nat.cast_mul]
    have h1 : α_Z g₀ = 1 := Subtype.ext <| by
      rw [hαg₀_val, hc_eq, Subgroup.coe_one]
      exact Multiplicative.toAdd.injective <| by
        simp only [toAdd_ofAdd, toAdd_one]
        calc (p : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
            = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) := by push_cast; ring
          _ = 0 := by rw [ZMod.natCast_self, zero_mul]
    exact hg₀_ne (α_Z.injective (h1.trans (map_one α_Z).symm))
  have hunit : IsUnit c := by
    rw [← ZMod.natCast_zmod_val c]
    exact (ZMod.isUnit_iff_coprime c.val (p ^ 2)).mpr
      (((hp.coprime_iff_not_dvd).mpr hndvd).pow_left 2).symm
  let u : (ZMod (p ^ 2))ˣ := hunit.unit
  let φ : Multiplicative (ZMod (p ^ 2)) ≃* Multiplicative (ZMod (p ^ 2)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((u : ZMod (p ^ 2)) * Multiplicative.toAdd x)
      invFun := fun x ↦
        Multiplicative.ofAdd (((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * Multiplicative.toAdd x)
      left_inv := fun x ↦ Multiplicative.toAdd.injective <| by
        simp only [toAdd_ofAdd, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun x ↦ Multiplicative.toAdd.injective <| by
        simp only [toAdd_ofAdd, ← mul_assoc, Units.mul_inv, one_mul]
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective <| by
        simp only [toAdd_ofAdd, toAdd_mul, mul_add] }
  have hφ_spec : ∀ z : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))),
      φ (z : Multiplicative (ZMod (p ^ 2))) =
        ((α_Z z : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) :
          Multiplicative (ZMod (p ^ 2))) := fun z ↦ by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp z.2
    have hz_eq : z = g₀ ^ m := Subtype.ext hm.symm
    rw [hz_eq, Subgroup.coe_zpow, map_zpow, map_zpow, Subgroup.coe_zpow]
    congr 1; rw [hαg₀_val]
    exact Multiplicative.toAdd.injective (by simp [φ, g₀, u])
  refine (centralProductMulEquivOfAutRight hZ₁ hZ_p2 θ₁ φ α_Z hφ_spec).trans
    (centralProductMulEquivOfThetaEq hZ₁ hZ_p2 (MulEquiv.ext fun z ↦ ?_))
  simp only [α_Z, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

private noncomputable def heCentralCp2_toR {p : ℕ} [Fact p.Prime]
    (θ_H : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (θ_M : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (m : ZMod (p ^ 2))
    (hθH : (θ_H ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))))
    (hθM : (θ_M ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2)))) :
    Group.CentralProduct (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
        (by rw [Subgroup.center_eq_top]; exact le_top) θ_H →*
      Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (by rw [Subgroup.center_eq_top]; exact le_top) θ_M := by
  have hZ_p2 : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
      Subgroup.center (Multiplicative (ZMod (p ^ 2))) :=
          by rw [Subgroup.center_eq_top]; exact le_top
  let inlM := Group.CentralProduct.inl (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    hZ_p2 θ_M
  let inrM := Group.CentralProduct.inr (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    hZ_p2 θ_M
  have hcommM := Group.CentralProduct.commute_inl_inr
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) hZ_p2 θ_M
  have huMp_eq : inlM ((ModularMaximalCyclicGroup.genU p) ^ p) =
      inrM (Multiplicative.ofAdd (m * (p : ZMod (p ^ 2)))) :=
    (Group.CentralProduct.inl_coe_eq_inr_theta _ hZ_p2 θ_M
      ⟨_, modular_genU_pow_prime_mem_center p⟩).trans (congrArg inrM hθM)
  have hwM_c := Subgroup.mem_center_iff.mp
    (inl_mem_center_of_mem_center (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
      hZ_p2 θ_M (modular_genU_pow_prime_mem_center p))
  let φH := TauCeti.HeisenbergGroup.liftHomZMod p
    (inlM (ModularMaximalCyclicGroup.genU p) * inrM (Multiplicative.ofAdd (-m)))
    (inlM (ModularMaximalCyclicGroup.genV p)) (inlM ((ModularMaximalCyclicGroup.genU p) ^ p))
    (by
      rw [(hcommM (ModularMaximalCyclicGroup.genU p) (Multiplicative.ofAdd (-m))).mul_pow p,
        ← map_pow, ← map_pow, huMp_eq,
        show Multiplicative.ofAdd (-m) ^ p =
          (Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))))⁻¹ from
          Multiplicative.toAdd.injective (by simp [nsmul_eq_mul, mul_comm]),
        map_inv, mul_inv_cancel])
    (by rw [← map_pow, ModularMaximalCyclicGroup.genV_pow p, map_one])
    (by rw [← map_pow, modular_genU_pow_prime_pow_prime, map_one])
    (hwM_c _).symm (hwM_c _).symm
    (by
      calc inlM (ModularMaximalCyclicGroup.genV p) *
            (inlM (ModularMaximalCyclicGroup.genU p) * inrM (Multiplicative.ofAdd (-m)))
          = inlM (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p) *
              inrM (Multiplicative.ofAdd (-m)) := by rw [← mul_assoc, ← map_mul]
        _ = (inlM (ModularMaximalCyclicGroup.genU p) * inlM (ModularMaximalCyclicGroup.genV p)) *
              (inlM ((ModularMaximalCyclicGroup.genU p) ^ p) * inrM (Multiplicative.ofAdd
                  (-m))) := by
              rw [modular_comm_genV_genU, map_mul, map_mul, mul_assoc]
        _ = (inlM (ModularMaximalCyclicGroup.genU p) * inrM (Multiplicative.ofAdd (-m))) *
              inlM (ModularMaximalCyclicGroup.genV p) *
              inlM ((ModularMaximalCyclicGroup.genU p) ^ p) := by
              rw [← mul_assoc (inlM (ModularMaximalCyclicGroup.genU p) *
                  inlM (ModularMaximalCyclicGroup.genV p)),
                mul_assoc (inlM (ModularMaximalCyclicGroup.genU p) *
                  inlM (ModularMaximalCyclicGroup.genV p)),
                ← hwM_c (inrM (Multiplicative.ofAdd (-m))),
                ← mul_assoc, mul_assoc (inlM (ModularMaximalCyclicGroup.genU p)),
                (hcommM (ModularMaximalCyclicGroup.genV p) (Multiplicative.ofAdd (-m))).eq,
                ← mul_assoc])
  exact centralProductLiftHom (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
    hZ_p2 θ_H φH inrM
    (fun a b ↦ Subgroup.mem_center_iff.mp (inr_mem_center_of_mem_center _ hZ_p2 θ_M
      (by rw [Subgroup.center_eq_top]; trivial)) (φH a))
    (fun z ↦ by
      have hz_eq : z = ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩ ^ z.1.z.val :=
        Subtype.ext <| by
          rw [Subgroup.coe_pow, TauCeti.HeisenbergGroup.pow_eq]
          ext <;> simp [(heisenberg_center_xy p z).1, (heisenberg_center_xy p z).2]
      rw [hz_eq, Subgroup.coe_pow, map_pow, map_pow, Subgroup.coe_pow, map_pow]; congr 1
      dsimp only [φH]; rw [TauCeti.HeisenbergGroup.liftHomZMod_genW, huMp_eq]
      exact congrArg inrM hθH.symm)

private noncomputable def heCentralCp2_toL {p : ℕ} [Fact p.Prime]
    (θ_H : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (θ_M : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (m : ZMod (p ^ 2))
    (hθH : (θ_H ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))))
    (hθM : (θ_M ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2)))) :
    Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (by rw [Subgroup.center_eq_top]; exact le_top) θ_M →*
      Group.CentralProduct (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
        (by rw [Subgroup.center_eq_top]; exact le_top) θ_H := by
  have hZ_p2 : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
      Subgroup.center (Multiplicative (ZMod (p ^ 2))) :=
          by rw [Subgroup.center_eq_top]; exact le_top
  let inlH := Group.CentralProduct.inl (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod
      p))))
    hZ_p2 θ_H
  let inrH := Group.CentralProduct.inr (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod
      p))))
    hZ_p2 θ_H
  have hcommH := Group.CentralProduct.commute_inl_inr
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) hZ_p2 θ_H
  have hwH_eq : inlH (TauCeti.HeisenbergGroup.genW p) =
      inrH (Multiplicative.ofAdd (m * (p : ZMod (p ^ 2)))) :=
    (Group.CentralProduct.inl_coe_eq_inr_theta _ hZ_p2 θ_H
      ⟨_, heisenberg_genW_mem_center p⟩).trans (congrArg inrH hθH)
  have hwH_c := Subgroup.mem_center_iff.mp
    (inl_mem_center_of_mem_center (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
      hZ_p2 θ_H (heisenberg_genW_mem_center p))
  have hu''_p : (inlH (TauCeti.HeisenbergGroup.genU p) * inrH (Multiplicative.ofAdd m)) ^ p =
      inlH (TauCeti.HeisenbergGroup.genW p) := by
    rw [(hcommH (TauCeti.HeisenbergGroup.genU p) (Multiplicative.ofAdd m)).mul_pow p,
      ← map_pow, ← map_pow, TauCeti.HeisenbergGroup.genU_pow p, map_one, one_mul,
      show Multiplicative.ofAdd m ^ p = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))) from
        Multiplicative.toAdd.injective (by simp [nsmul_eq_mul, mul_comm]), ← hwH_eq]
  let φM := ModularMaximalCyclicGroup.liftHomZero p
    (inlH (TauCeti.HeisenbergGroup.genU p) * inrH (Multiplicative.ofAdd m))
    (inlH (TauCeti.HeisenbergGroup.genV p))
    (by
      calc (inlH (TauCeti.HeisenbergGroup.genU p) * inrH (Multiplicative.ofAdd m)) ^ (p ^ 2)
          = (inlH (TauCeti.HeisenbergGroup.genU p) * inrH (Multiplicative.ofAdd m)) ^ (p * p) :=
              congrArg ((inlH _ * inrH _) ^ ·) (sq p)
        _ = ((inlH (TauCeti.HeisenbergGroup.genU p) * inrH (Multiplicative.ofAdd m)) ^ p) ^ p :=
              pow_mul _ p p
        _ = (inlH (TauCeti.HeisenbergGroup.genW p)) ^ p := congrArg (· ^ p) hu''_p
        _ = inlH ((TauCeti.HeisenbergGroup.genW p) ^ p) := (map_pow inlH _ p).symm
        _ = 1 := by rw [TauCeti.HeisenbergGroup.genW_pow p, map_one])
    (by rw [← map_pow, TauCeti.HeisenbergGroup.genV_pow p, map_one])
    (by
      calc inlH (TauCeti.HeisenbergGroup.genV p) *
            (inlH (TauCeti.HeisenbergGroup.genU p) * inrH (Multiplicative.ofAdd m))
          = inlH (TauCeti.HeisenbergGroup.genV p * TauCeti.HeisenbergGroup.genU p) *
              inrH (Multiplicative.ofAdd m) := by rw [← mul_assoc, ← map_mul]
        _ = inlH (TauCeti.HeisenbergGroup.genU p * TauCeti.HeisenbergGroup.genV p *
              TauCeti.HeisenbergGroup.genW p) * inrH (Multiplicative.ofAdd m) := by
              rw [TauCeti.HeisenbergGroup.genV_mul_genU p]
        _ = inlH (TauCeti.HeisenbergGroup.genW p) *
              (inlH (TauCeti.HeisenbergGroup.genU p) * inrH (Multiplicative.ofAdd m)) *
              inlH (TauCeti.HeisenbergGroup.genV p) := by
              rw [map_mul, map_mul,
                hwH_c (inlH (TauCeti.HeisenbergGroup.genU p) * inlH
                    (TauCeti.HeisenbergGroup.genV p)),
                mul_assoc (inlH (TauCeti.HeisenbergGroup.genW p)),
                mul_assoc (inlH (TauCeti.HeisenbergGroup.genU p)),
                (hcommH (TauCeti.HeisenbergGroup.genV p) (Multiplicative.ofAdd m)).eq,
                ← mul_assoc (inlH (TauCeti.HeisenbergGroup.genU p)), ← mul_assoc]
        _ = ((inlH (TauCeti.HeisenbergGroup.genU p) * inrH (Multiplicative.ofAdd m)) ^ p *
              (inlH (TauCeti.HeisenbergGroup.genU p) * inrH (Multiplicative.ofAdd m))) *
              inlH (TauCeti.HeisenbergGroup.genV p) := by rw [hu''_p]
        _ = (inlH (TauCeti.HeisenbergGroup.genU p) * inrH (Multiplicative.ofAdd m)) ^ (p + 1) *
              inlH (TauCeti.HeisenbergGroup.genV p) := by rw [← pow_succ])
  have hzM_eq : Subgroup.zpowers
      (⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
        Subgroup.center (ModularMaximalCyclicGroup p 0)) = ⊤ := by
    refine subgroup_eq_of_le_of_natCard_eq le_top ?_
    rw [Nat.card_zpowers, Subgroup.orderOf_mk,
      orderOf_eq_prime (modular_genU_pow_prime_pow_prime p)
        ModularMaximalCyclicGroup.genU_pow_prime_ne_one,
      natCard_eq_of_equiv Subgroup.topEquiv.toEquiv,
      (isExtraspecialPGroup_iff.mp (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2]
  exact centralProductLiftHom (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    hZ_p2 θ_M φM inrH
    (fun a b ↦ Subgroup.mem_center_iff.mp (inr_mem_center_of_mem_center _ hZ_p2 θ_H
      (by rw [Subgroup.center_eq_top]; trivial)) (φM a))
    (fun z ↦ by
      have hz_mem : z ∈ Subgroup.zpowers
          (⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
            Subgroup.center (ModularMaximalCyclicGroup p 0)) := by rw [hzM_eq]; trivial
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hz_mem
      rw [← hj, Subgroup.coe_zpow, map_zpow, map_zpow, Subgroup.coe_zpow, map_zpow]; congr 1
      dsimp only [φM]; rw [map_pow, ModularMaximalCyclicGroup.liftHomZero_genU, hu''_p, hwH_eq]
      exact congrArg inrH hθM.symm)

private lemma heCentralCp2_toR_genU {p : ℕ} [Fact p.Prime]
    (θ_H : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (θ_M : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (m : ZMod (p ^ 2))
    (hθH : (θ_H ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))))
    (hθM : (θ_M ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2)))) :
    heCentralCp2_toR θ_H θ_M m hθH hθM
        (Group.CentralProduct.inl (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top) θ_H
          (TauCeti.HeisenbergGroup.genU p)) =
      Group.CentralProduct.inl (le_refl _) _ θ_M
          (ModularMaximalCyclicGroup.genU p) *
        Group.CentralProduct.inr (le_refl _) _ θ_M
          (Multiplicative.ofAdd (-m)) := by
  dsimp only [heCentralCp2_toR]
  exact (centralProductLiftHom_inl _ _ _ _ _ _ _ _).trans
    (TauCeti.HeisenbergGroup.liftHomZMod_genU _ _ _ _ _ _ _ _ _ _)

private lemma heCentralCp2_toR_genV {p : ℕ} [Fact p.Prime]
    (θ_H : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (θ_M : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (m : ZMod (p ^ 2))
    (hθH : (θ_H ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))))
    (hθM : (θ_M ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2)))) :
    heCentralCp2_toR θ_H θ_M m hθH hθM
        (Group.CentralProduct.inl (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top) θ_H
          (TauCeti.HeisenbergGroup.genV p)) =
      Group.CentralProduct.inl (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top) θ_M
        (ModularMaximalCyclicGroup.genV p) := by
  dsimp only [heCentralCp2_toR]
  exact (centralProductLiftHom_inl _ _ _ _ _ _ _ _).trans
    (TauCeti.HeisenbergGroup.liftHomZMod_genV _ _ _ _ _ _ _ _ _ _)

private lemma heCentralCp2_toR_genW {p : ℕ} [Fact p.Prime]
    (θ_H : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (θ_M : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (m : ZMod (p ^ 2))
    (hθH : (θ_H ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))))
    (hθM : (θ_M ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2)))) :
    heCentralCp2_toR θ_H θ_M m hθH hθM
        (Group.CentralProduct.inl (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top) θ_H
          (TauCeti.HeisenbergGroup.genW p)) =
      Group.CentralProduct.inl (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top) θ_M
        ((ModularMaximalCyclicGroup.genU p) ^ p) := by
  dsimp only [heCentralCp2_toR]
  exact (centralProductLiftHom_inl _ _ _ _ _ _ _ _).trans
    (TauCeti.HeisenbergGroup.liftHomZMod_genW _ _ _ _ _ _ _ _ _ _)

private lemma heCentralCp2_toR_inr {p : ℕ} [Fact p.Prime]
    (θ_H : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (θ_M : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (m : ZMod (p ^ 2))
    (hθH : (θ_H ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))))
    (hθM : (θ_M ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))))
    (c : Multiplicative (ZMod (p ^ 2))) :
    heCentralCp2_toR θ_H θ_M m hθH hθM
        (Group.CentralProduct.inr (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top)
            θ_H c) =
      Group.CentralProduct.inr (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top) θ_M c
          := by
  dsimp only [heCentralCp2_toR]; exact centralProductLiftHom_inr _ _ _ _ _ _ _ _

private lemma heCentralCp2_toL_genU {p : ℕ} [Fact p.Prime]
    (θ_H : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (θ_M : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (m : ZMod (p ^ 2))
    (hθH : (θ_H ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))))
    (hθM : (θ_M ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2)))) :
    heCentralCp2_toL θ_H θ_M m hθH hθM
        (Group.CentralProduct.inl (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top) θ_M
          (ModularMaximalCyclicGroup.genU p)) =
      Group.CentralProduct.inl (le_refl _) _ θ_H
          (TauCeti.HeisenbergGroup.genU p) *
        Group.CentralProduct.inr (le_refl _) _ θ_H
          (Multiplicative.ofAdd m) := by
  dsimp only [heCentralCp2_toL]
  exact (centralProductLiftHom_inl _ _ _ _ _ _ _ _).trans
    (ModularMaximalCyclicGroup.liftHomZero_genU _ _ _ _ _ _)

private lemma heCentralCp2_toL_genV {p : ℕ} [Fact p.Prime]
    (θ_H : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (θ_M : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (m : ZMod (p ^ 2))
    (hθH : (θ_H ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))))
    (hθM : (θ_M ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2)))) :
    heCentralCp2_toL θ_H θ_M m hθH hθM
        (Group.CentralProduct.inl (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top) θ_M
          (ModularMaximalCyclicGroup.genV p)) =
      Group.CentralProduct.inl (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top) θ_H
        (TauCeti.HeisenbergGroup.genV p) := by
  dsimp only [heCentralCp2_toL]
  exact (centralProductLiftHom_inl _ _ _ _ _ _ _ _).trans
    (ModularMaximalCyclicGroup.liftHomZero_genV _ _ _ _ _ _)

private lemma heCentralCp2_toL_inr {p : ℕ} [Fact p.Prime]
    (θ_H : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (θ_M : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (m : ZMod (p ^ 2))
    (hθH : (θ_H ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))))
    (hθM : (θ_M ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
        Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))))
    (c : Multiplicative (ZMod (p ^ 2))) :
    heCentralCp2_toL θ_H θ_M m hθH hθM
        (Group.CentralProduct.inr (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top)
            θ_M c) =
      Group.CentralProduct.inr (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top) θ_H c
          := by
  dsimp only [heCentralCp2_toL]; exact centralProductLiftHom_inr _ _ _ _ _ _ _ _

/-- Isomorphism $He_p \circ C_{p^2} \simeq_* M_{p^3} \circ C_{p^2}$ for odd prime $p$
(`main.tex` line 127). -/
noncomputable def heCentralCp2MulEquivModCentralCp2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {θ_H : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))))} :
    Group.CentralProduct (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
        (by rw [Subgroup.center_eq_top]; exact le_top) θ_H ≃*
      Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (by rw [Subgroup.center_eq_top]; exact le_top)
        (centerIsoCyclicPrimeSq (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)) := by
  have hp : p.Prime := Fact.out
  have _ : Odd p := hp.odd_of_ne_two hp2
  have hZ_p2 : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
      Subgroup.center (Multiplicative (ZMod (p ^ 2))) :=
          by rw [Subgroup.center_eq_top]; exact le_top
  let θ_M_to_H : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) :=
    mulEquivOfPrimeOrderGen
      (isExtraspecialPGroup_iff.mp
        (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
      (isExtraspecialPGroup_iff.mp
        (isExtraspecialPGroup_heisenbergGroup_zmod (p := p))).2.2.2
      (x := ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩)
      (fun h ↦ ModularMaximalCyclicGroup.genU_pow_prime_ne_one (congrArg Subtype.val h))
      (y := ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩)
      (fun h ↦ one_ne_zero (congrArg TauCeti.HeisenbergGroup.z (congrArg Subtype.val h)))
  have hθ_MH := mulEquivOfPrimeOrderGen_apply
    (isExtraspecialPGroup_iff.mp
      (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
    (isExtraspecialPGroup_iff.mp
      (isExtraspecialPGroup_heisenbergGroup_zmod (p := p))).2.2.2
    (x := ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩)
    (fun h ↦ ModularMaximalCyclicGroup.genU_pow_prime_ne_one (congrArg Subtype.val h))
    (y := ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩)
    (fun h ↦ one_ne_zero (congrArg TauCeti.HeisenbergGroup.z (congrArg Subtype.val h)))
  let θ_M : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) := θ_M_to_H.trans θ_H
  have hex := Subgroup.mem_zpowers_iff.mp
    (θ_H ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩).2
  let k : ℤ := Classical.choose hex
  have hk : Multiplicative.ofAdd (p : ZMod (p ^ 2)) ^ k =
      θ_H ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩ :=
    Classical.choose_spec hex
  let m : ZMod (p ^ 2) := (k : ZMod (p ^ 2))
  have hθH : (θ_H ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩ :
      Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))) := by
    rw [← hk, ← ofAdd_zsmul, zsmul_eq_mul]
  have hθM : (θ_M ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
      Multiplicative (ZMod (p ^ 2))) = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))) := by
    change (θ_H (θ_M_to_H _) : Multiplicative (ZMod (p ^ 2))) = _
    rw [hθ_MH, hθH]
  let toR := heCentralCp2_toR θ_H θ_M m hθH hθM
  let toL := heCentralCp2_toL θ_H θ_M m hθH hθM
  let inlH := Group.CentralProduct.inl (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod
      p))))
    hZ_p2 θ_H
  let inrH := Group.CentralProduct.inr (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod
      p))))
    hZ_p2 θ_H
  let inlM := Group.CentralProduct.inl (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    hZ_p2 θ_M
  let inrM := Group.CentralProduct.inr (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    hZ_p2 θ_M
  have hLR_u : toL (toR (inlH (TauCeti.HeisenbergGroup.genU p))) =
      inlH (TauCeti.HeisenbergGroup.genU p) := by
    dsimp only [toR, toL]
    rw [heCentralCp2_toR_genU, map_mul, heCentralCp2_toL_genU, heCentralCp2_toL_inr,
      mul_assoc, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one, mul_one]
  have hLR_v : toL (toR (inlH (TauCeti.HeisenbergGroup.genV p))) =
      inlH (TauCeti.HeisenbergGroup.genV p) := by
    dsimp only [toR, toL]; rw [heCentralCp2_toR_genV, heCentralCp2_toL_genV]
  have hLR_w : toL (toR (inlH (TauCeti.HeisenbergGroup.genW p))) =
      inlH (TauCeti.HeisenbergGroup.genW p) := by
    dsimp only [toR, toL]
    rw [heCentralCp2_toR_genW,
      map_pow (Group.CentralProduct.inl (le_refl _) (by rw [Subgroup.center_eq_top]; exact
          le_top) θ_M)
        (ModularMaximalCyclicGroup.genU p) p,
      map_pow (heCentralCp2_toL θ_H θ_M m hθH hθM) _ p, heCentralCp2_toL_genU]
    have hcommH := Group.CentralProduct.commute_inl_inr
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) hZ_p2 θ_H
    have hwH_eq : inlH (TauCeti.HeisenbergGroup.genW p) =
        inrH (Multiplicative.ofAdd (m * (p : ZMod (p ^ 2)))) :=
      (Group.CentralProduct.inl_coe_eq_inr_theta _ hZ_p2 θ_H
        ⟨_, heisenberg_genW_mem_center p⟩).trans (congrArg inrH hθH)
    rw [(hcommH (TauCeti.HeisenbergGroup.genU p) (Multiplicative.ofAdd m)).mul_pow p,
      ← map_pow, ← map_pow, TauCeti.HeisenbergGroup.genU_pow p, map_one, one_mul,
      show Multiplicative.ofAdd m ^ p = Multiplicative.ofAdd (m * (p : ZMod (p ^ 2))) from
        Multiplicative.toAdd.injective (by simp [nsmul_eq_mul, mul_comm]), ← hwH_eq]
  have hLR_c : ∀ c : Multiplicative (ZMod (p ^ 2)), toL (toR (inrH c)) = inrH c := fun c ↦ by
    dsimp only [toR, toL]; rw [heCentralCp2_toR_inr, heCentralCp2_toL_inr]
  have hRL_u : toR (toL (inlM (ModularMaximalCyclicGroup.genU p))) =
      inlM (ModularMaximalCyclicGroup.genU p) := by
    dsimp only [toR, toL]
    rw [heCentralCp2_toL_genU, map_mul, heCentralCp2_toR_genU, heCentralCp2_toR_inr,
      mul_assoc, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, mul_one]
  have hRL_v : toR (toL (inlM (ModularMaximalCyclicGroup.genV p))) =
      inlM (ModularMaximalCyclicGroup.genV p) := by
    dsimp only [toR, toL]; rw [heCentralCp2_toL_genV, heCentralCp2_toR_genV]
  have hRL_c : ∀ c : Multiplicative (ZMod (p ^ 2)), toR (toL (inrM c)) = inrM c := fun c ↦ by
    dsimp only [toR, toL]; rw [heCentralCp2_toL_inr, heCentralCp2_toR_inr]
  refine (centralProductMulEquivOfLift
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) hZ_p2 θ_H
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) hZ_p2 θ_M toR toL
    (fun a ↦ by
      change toL (toR (inlH a)) = inlH a
      rw [heisenberg_decomp a]; simp only [map_mul, map_pow, hLR_u, hLR_v, hLR_w])
    hLR_c
    (fun g ↦ by
      change toR (toL (inlM g)) = inlM g
      rw [modular_decomp g]; simp only [map_mul, map_pow, hRL_u, hRL_v])
    hRL_c).trans ?_
  exact centralProductPrimeSq_independent_of_theta _ θ_M
    (centerIsoCyclicPrimeSq (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p))


end Papers.arxiv_2405_04141

end
