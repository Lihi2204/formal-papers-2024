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


public import Papers.arxiv_2405_04141.OddHeisenbergFactorExchange

/-!
# Factor-Exchange Isomorphism $M_{p^3} \\circ M_{p^3} \\simeq_* M_{p^3} \\circ He_p$

Formalizes the odd-prime extraspecial factor-exchange isomorphism
$M_{p^3} \\circ M_{p^3} \\simeq_* M_{p^3} \\circ He_p$ (`main.tex` Section 2, line 127).
-/

public section

namespace Papers.arxiv_2405_04141

open Subgroup
open scoped commutatorElement

private lemma centralProduct_commute_anti_swap_odd {G₁ G₂ P : Type*} [Group G₁] [Group G₂] [Group P]
    (inl : G₁ →* P) (inr : G₂ →* P) (hcomm : ∀ a b, Commute (inl a) (inr b))
    (x₁ y₁ z₁ : G₁) (x₂ y₂ z₂ : G₂)
    (hz : inl z₁ = inr z₂) (hz_c : ∀ g : P, g * inl z₁ = inl z₁ * g)
    (h1 : x₁ * y₁ = z₁ * (y₁ * x₁)) (h2 : y₂ * x₂ = z₂⁻¹ * (x₂ * y₂)) :
    Commute (inl x₁ * inr y₂) (inr x₂ * inl y₁) := by
  unfold Commute SemiconjBy
  calc (inl x₁ * inr y₂) * (inr x₂ * inl y₁)
      = inl (x₁ * y₁) * inr (y₂ * x₂) := by
          rw [mul_assoc, ← mul_assoc (inr y₂), ← map_mul, (hcomm y₁ (y₂ * x₂)).symm.eq,
            ← mul_assoc, ← map_mul]
    _ = (inl z₁ * (inl y₁ * inl x₁)) * ((inr z₂)⁻¹ * (inr x₂ * inr y₂)) := by
          rw [h1, h2, map_mul, map_mul, map_mul, map_mul, map_inv]
    _ = ((inl y₁ * inl x₁) * (inl z₁ * (inl z₁)⁻¹)) * (inr x₂ * inr y₂) := by
          rw [← hz, (hz_c (inl y₁ * inl x₁)).symm, ← mul_assoc _ (inl z₁)⁻¹,
            mul_assoc (inl y₁ * inl x₁)]
    _ = (inl y₁ * inl x₁) * (inr x₂ * inr y₂) := by rw [mul_inv_cancel, mul_one]
    _ = (inr x₂ * inl y₁) * (inl x₁ * inr y₂) := by
          rw [mul_assoc, ← mul_assoc (inl x₁), (hcomm x₁ x₂).eq, mul_assoc (inr x₂),
            ← mul_assoc, (hcomm y₁ x₂).eq]

private lemma modular_zpowers_genU_pow_prime_eq_top (p : ℕ) [Fact p.Prime] :
    Subgroup.zpowers
      (⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
        Subgroup.center (ModularMaximalCyclicGroup p 0)) = ⊤ := by
  refine subgroup_eq_of_le_of_natCard_eq le_top ?_
  rw [Nat.card_zpowers, Subgroup.orderOf_mk,
    orderOf_eq_prime (modular_genU_pow_prime_pow_prime p)
      ModularMaximalCyclicGroup.genU_pow_prime_ne_one,
    natCard_eq_of_equiv Subgroup.topEquiv.toEquiv,
    (isExtraspecialPGroup_iff.mp (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2]

private noncomputable def modCentralMod_phi1 {p : ℕ} [Fact p.Prime]
    (θ_R : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) :
    ModularMaximalCyclicGroup p 0 →*
      Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R :=
  let inlR := Group.CentralProduct.inl (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R
  let inrR := Group.CentralProduct.inr (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R
  have hcommR := Group.CentralProduct.commute_inl_inr
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R
  ModularMaximalCyclicGroup.liftHomZero p
    (inlR (ModularMaximalCyclicGroup.genU p))
    (inlR (ModularMaximalCyclicGroup.genV p) * (inrR (TauCeti.HeisenbergGroup.genV p))⁻¹)
    (by rw [← map_pow, ModularMaximalCyclicGroup.genU_pow_sq p, map_one])
    (by
      rw [(hcommR (ModularMaximalCyclicGroup.genV p)
          (TauCeti.HeisenbergGroup.genV p)).inv_right.mul_pow p,
        ← map_pow, inv_pow, ← map_pow, ModularMaximalCyclicGroup.genV_pow p,
        TauCeti.HeisenbergGroup.genV_pow p, map_one, map_one, inv_one, mul_one])
    (by
      calc (inlR (ModularMaximalCyclicGroup.genV p) *
              (inrR (TauCeti.HeisenbergGroup.genV p))⁻¹) * inlR (ModularMaximalCyclicGroup.genU p)
          = inlR (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p) *
              (inrR (TauCeti.HeisenbergGroup.genV p))⁻¹ := by
              rw [mul_assoc, (hcommR (ModularMaximalCyclicGroup.genU p)
                (TauCeti.HeisenbergGroup.genV p)).inv_right.symm.eq, ← mul_assoc, ← map_mul]
        _ = (inlR (ModularMaximalCyclicGroup.genU p)) ^ (p + 1) *
              (inlR (ModularMaximalCyclicGroup.genV p) *
                (inrR (TauCeti.HeisenbergGroup.genV p))⁻¹) := by
              rw [ModularMaximalCyclicGroup.genV_mul_genU p, map_mul, map_pow, mul_assoc])

private noncomputable def modCentralMod_phi2 {p : ℕ} [Fact p.Prime]
    (θ_R : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
    (hθR : θ_R ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ =
      ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩) :
    ModularMaximalCyclicGroup p 0 →*
      Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R :=
  let inlR := Group.CentralProduct.inl (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R
  let inrR := Group.CentralProduct.inr (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R
  have hcommR := Group.CentralProduct.commute_inl_inr
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R
  have huMp_eq_R : inlR ((ModularMaximalCyclicGroup.genU p) ^ p) =
      inrR (TauCeti.HeisenbergGroup.genW p) :=
    (Group.CentralProduct.inl_coe_eq_inr_theta _ _ θ_R
      ⟨_, modular_genU_pow_prime_mem_center p⟩).trans
      (congrArg (fun z : Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)) ↦ inrR z.1) hθR)
  have hR_c := Subgroup.mem_center_iff.mp
    (inl_mem_center_of_mem_center (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R
      (modular_genU_pow_prime_mem_center p))
  have hu₂'_p : (inlR (ModularMaximalCyclicGroup.genU p) *
      inrR (TauCeti.HeisenbergGroup.genU p)) ^ p = inlR ((ModularMaximalCyclicGroup.genU p) ^ p) :=
        by
    rw [(hcommR (ModularMaximalCyclicGroup.genU p) (TauCeti.HeisenbergGroup.genU p)).mul_pow p,
      ← map_pow, ← map_pow, TauCeti.HeisenbergGroup.genU_pow p, map_one, mul_one]
  ModularMaximalCyclicGroup.liftHomZero p
    (inlR (ModularMaximalCyclicGroup.genU p) * inrR (TauCeti.HeisenbergGroup.genU p))
    (inrR (TauCeti.HeisenbergGroup.genV p))
    (by
      calc (inlR (ModularMaximalCyclicGroup.genU p) *
              inrR (TauCeti.HeisenbergGroup.genU p)) ^ (p ^ 2)
          = (inlR (ModularMaximalCyclicGroup.genU p) *
              inrR (TauCeti.HeisenbergGroup.genU p)) ^ (p * p) :=
              congrArg ((inlR _ * inrR _) ^ ·) (sq p)
        _ = ((inlR (ModularMaximalCyclicGroup.genU p) *
              inrR (TauCeti.HeisenbergGroup.genU p)) ^ p) ^ p := pow_mul _ p p
        _ = (inlR ((ModularMaximalCyclicGroup.genU p) ^ p)) ^ p := congrArg (· ^ p) hu₂'_p
        _ = inlR (((ModularMaximalCyclicGroup.genU p) ^ p) ^ p) := (map_pow inlR _ p).symm
        _ = 1 := by rw [modular_genU_pow_prime_pow_prime, map_one])
    (by rw [← map_pow, TauCeti.HeisenbergGroup.genV_pow p, map_one])
    (by
      calc inrR (TauCeti.HeisenbergGroup.genV p) *
            (inlR (ModularMaximalCyclicGroup.genU p) * inrR (TauCeti.HeisenbergGroup.genU p))
          = inlR (ModularMaximalCyclicGroup.genU p) *
              inrR (TauCeti.HeisenbergGroup.genV p * TauCeti.HeisenbergGroup.genU p) := by
              rw [← mul_assoc, (hcommR (ModularMaximalCyclicGroup.genU p)
                (TauCeti.HeisenbergGroup.genV p)).symm.eq, mul_assoc, ← map_mul]
        _ = inlR (ModularMaximalCyclicGroup.genU p) *
              inrR (TauCeti.HeisenbergGroup.genU p * TauCeti.HeisenbergGroup.genV p *
                TauCeti.HeisenbergGroup.genW p) := by
              rw [TauCeti.HeisenbergGroup.genV_mul_genU p]
        _ = inlR ((ModularMaximalCyclicGroup.genU p) ^ p) *
              (inlR (ModularMaximalCyclicGroup.genU p) * inrR (TauCeti.HeisenbergGroup.genU p)) *
              inrR (TauCeti.HeisenbergGroup.genV p) := by
              rw [map_mul inrR _ (TauCeti.HeisenbergGroup.genW p), ← huMp_eq_R,
                ← mul_assoc (inlR (ModularMaximalCyclicGroup.genU p)),
                hR_c (inlR (ModularMaximalCyclicGroup.genU p) * inrR _),
                map_mul inrR (TauCeti.HeisenbergGroup.genU p) (TauCeti.HeisenbergGroup.genV p),
                ← mul_assoc (inlR (ModularMaximalCyclicGroup.genU p)), ← mul_assoc]
        _ = ((inlR (ModularMaximalCyclicGroup.genU p) * inrR (TauCeti.HeisenbergGroup.genU p)) ^ p *
              (inlR (ModularMaximalCyclicGroup.genU p) *
                inrR (TauCeti.HeisenbergGroup.genU p))) * inrR (TauCeti.HeisenbergGroup.genV p) :=
                  by
              rw [hu₂'_p]
        _ = (inlR (ModularMaximalCyclicGroup.genU p) *
              inrR (TauCeti.HeisenbergGroup.genU p)) ^ (p + 1) *
              inrR (TauCeti.HeisenbergGroup.genV p) := by rw [← pow_succ])

private noncomputable def modCentralMod_toR {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (θ_R : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
    (hθR : θ_R ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ =
      ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩) :
    Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _) →*
      Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R := by
  have hp : p.Prime := Fact.out
  have _ : Odd p := hp.odd_of_ne_two hp2
  let inlR := Group.CentralProduct.inl (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R
  let inrR := Group.CentralProduct.inr (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R
  have hcommR := Group.CentralProduct.commute_inl_inr
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R
  have huMp_eq_R : inlR ((ModularMaximalCyclicGroup.genU p) ^ p) =
      inrR (TauCeti.HeisenbergGroup.genW p) :=
    (Group.CentralProduct.inl_coe_eq_inr_theta _ _ θ_R
      ⟨_, modular_genU_pow_prime_mem_center p⟩).trans
      (congrArg (fun z : Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)) ↦ inrR z.1) hθR)
  have hR_c := Subgroup.mem_center_iff.mp
    (inl_mem_center_of_mem_center (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R
      (modular_genU_pow_prime_mem_center p))
  let φ₁' := modCentralMod_phi1 θ_R
  let φ₂' := modCentralMod_phi2 θ_R hθR
  have h11 : Commute (φ₁' (ModularMaximalCyclicGroup.genU p))
      (φ₂' (ModularMaximalCyclicGroup.genU p)) := by
    simp only [φ₁', φ₂', modCentralMod_phi1, modCentralMod_phi2,
      ModularMaximalCyclicGroup.liftHomZero_genU]
    exact (Commute.refl (inlR (ModularMaximalCyclicGroup.genU p))).mul_right
      (hcommR (ModularMaximalCyclicGroup.genU p) (TauCeti.HeisenbergGroup.genU p))
  have h12 : Commute (φ₁' (ModularMaximalCyclicGroup.genU p))
      (φ₂' (ModularMaximalCyclicGroup.genV p)) := by
    simp only [φ₁', φ₂', modCentralMod_phi1, modCentralMod_phi2,
      ModularMaximalCyclicGroup.liftHomZero_genU, ModularMaximalCyclicGroup.liftHomZero_genV]
    exact hcommR (ModularMaximalCyclicGroup.genU p) (TauCeti.HeisenbergGroup.genV p)
  have h22 : Commute (φ₁' (ModularMaximalCyclicGroup.genV p))
      (φ₂' (ModularMaximalCyclicGroup.genV p)) := by
    simp only [φ₁', φ₂', modCentralMod_phi1, modCentralMod_phi2,
      ModularMaximalCyclicGroup.liftHomZero_genV]
    exact Commute.mul_left (hcommR (ModularMaximalCyclicGroup.genV p)
      (TauCeti.HeisenbergGroup.genV p))
        (Commute.refl (inrR (TauCeti.HeisenbergGroup.genV p))).inv_left
  have h21 : Commute (φ₁' (ModularMaximalCyclicGroup.genV p))
      (φ₂' (ModularMaximalCyclicGroup.genU p)) := by
    simp only [φ₁', φ₂', modCentralMod_phi1, modCentralMod_phi2,
      ModularMaximalCyclicGroup.liftHomZero_genV, ModularMaximalCyclicGroup.liftHomZero_genU]
    rw [← map_inv inrR (TauCeti.HeisenbergGroup.genV p),
      (hcommR (ModularMaximalCyclicGroup.genU p) (TauCeti.HeisenbergGroup.genU p)).eq]
    exact centralProduct_commute_anti_swap_odd inlR inrR hcommR
      (ModularMaximalCyclicGroup.genV p) (ModularMaximalCyclicGroup.genU p)
      ((ModularMaximalCyclicGroup.genU p) ^ p) (TauCeti.HeisenbergGroup.genU p)
      (TauCeti.HeisenbergGroup.genV p)⁻¹ (TauCeti.HeisenbergGroup.genW p)
      huMp_eq_R hR_c
      ((modular_comm_genV_genU p).trans
        (Subgroup.mem_center_iff.mp (modular_genU_pow_prime_mem_center p) _))
      ((heisenberg_genV_inv_mul_genU p).trans
        (Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (heisenberg_genW_mem_center p)) _))
  exact centralProductLiftHom
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (MulEquiv.refl _) φ₁' φ₂'
    (fun a b ↦ by
      rw [modular_decomp a, modular_decomp b, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
      exact Commute.mul_left
        (Commute.mul_right (h11.pow_left _ |>.pow_right _) (h12.pow_left _ |>.pow_right _))
        (Commute.mul_right (h21.pow_left _ |>.pow_right _) (h22.pow_left _ |>.pow_right _)))
    (fun z ↦ by
      have hz_mem : z ∈ Subgroup.zpowers
          (⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
            Subgroup.center (ModularMaximalCyclicGroup p 0)) := by
        rw [modular_zpowers_genU_pow_prime_eq_top]; trivial
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hz_mem
      rw [← hj, MulEquiv.refl_apply, Subgroup.coe_zpow, map_zpow, map_zpow]; congr 1
      simp only [φ₁', φ₂', modCentralMod_phi1, modCentralMod_phi2, map_pow,
        ModularMaximalCyclicGroup.liftHomZero_genU]
      rw [(hcommR (ModularMaximalCyclicGroup.genU p) (TauCeti.HeisenbergGroup.genU p)).mul_pow p,
        ← map_pow, ← map_pow, TauCeti.HeisenbergGroup.genU_pow p, map_one, mul_one])

private noncomputable def modCentralMod_psi1 (p : ℕ) [Fact p.Prime] :
    ModularMaximalCyclicGroup p 0 →*
      Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _) :=
  let inlL := Group.CentralProduct.inl (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _)
  let inrL := Group.CentralProduct.inr (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _)
  have hcommL := Group.CentralProduct.commute_inl_inr
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _)
  ModularMaximalCyclicGroup.liftHomZero p
    (inlL (ModularMaximalCyclicGroup.genU p))
    (inlL (ModularMaximalCyclicGroup.genV p) * inrL (ModularMaximalCyclicGroup.genV p))
    (by rw [← map_pow, ModularMaximalCyclicGroup.genU_pow_sq p, map_one])
    (by
      rw [(hcommL (ModularMaximalCyclicGroup.genV p)
          (ModularMaximalCyclicGroup.genV p)).mul_pow p,
        ← map_pow, ← map_pow, ModularMaximalCyclicGroup.genV_pow p, map_one, map_one, mul_one])
    (by
      calc (inlL (ModularMaximalCyclicGroup.genV p) * inrL (ModularMaximalCyclicGroup.genV p)) *
            inlL (ModularMaximalCyclicGroup.genU p)
          = inlL (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p) *
              inrL (ModularMaximalCyclicGroup.genV p) := by
              rw [mul_assoc, (hcommL (ModularMaximalCyclicGroup.genU p)
                (ModularMaximalCyclicGroup.genV p)).symm.eq, ← mul_assoc, ← map_mul]
        _ = (inlL (ModularMaximalCyclicGroup.genU p)) ^ (p + 1) *
              (inlL (ModularMaximalCyclicGroup.genV p) * inrL (ModularMaximalCyclicGroup.genV p)) :=
                by
              rw [ModularMaximalCyclicGroup.genV_mul_genU p, map_mul, map_pow, mul_assoc])

private noncomputable def modCentralMod_psi2 (p : ℕ) [Fact p.Prime] :
    TauCeti.HeisenbergGroup (ZMod p) →*
      Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _) :=
  let inlL := Group.CentralProduct.inl (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _)
  let inrL := Group.CentralProduct.inr (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _)
  have hcommL := Group.CentralProduct.commute_inl_inr
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _)
  have huMp_eq_L : inlL ((ModularMaximalCyclicGroup.genU p) ^ p) =
      inrL ((ModularMaximalCyclicGroup.genU p) ^ p) :=
    Group.CentralProduct.inl_coe_eq_inr_theta _ _ (MulEquiv.refl _)
      ⟨_, modular_genU_pow_prime_mem_center p⟩
  have hL_c := Subgroup.mem_center_iff.mp
    (inl_mem_center_of_mem_center (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
      (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _)
      (modular_genU_pow_prime_mem_center p))
  TauCeti.HeisenbergGroup.liftHomZMod p
    ((inlL (ModularMaximalCyclicGroup.genU p))⁻¹ * inrL (ModularMaximalCyclicGroup.genU p))
    (inrL (ModularMaximalCyclicGroup.genV p))
    (inlL ((ModularMaximalCyclicGroup.genU p) ^ p))
    (by
      rw [(hcommL (ModularMaximalCyclicGroup.genU p)
          (ModularMaximalCyclicGroup.genU p)).inv_left.mul_pow p,
        inv_pow, ← map_pow, ← map_pow, huMp_eq_L, inv_mul_cancel])
    (by rw [← map_pow, ModularMaximalCyclicGroup.genV_pow p, map_one])
    (by rw [← map_pow, modular_genU_pow_prime_pow_prime, map_one])
    (hL_c _).symm (hL_c _).symm
    (by
      calc inrL (ModularMaximalCyclicGroup.genV p) *
            ((inlL (ModularMaximalCyclicGroup.genU p))⁻¹ * inrL (ModularMaximalCyclicGroup.genU p))
          = (inlL (ModularMaximalCyclicGroup.genU p))⁻¹ *
              inrL (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p) := by
              rw [← mul_assoc, (hcommL (ModularMaximalCyclicGroup.genU p)
                (ModularMaximalCyclicGroup.genV p)).inv_left.symm.eq, mul_assoc, ← map_mul]
        _ = (inlL (ModularMaximalCyclicGroup.genU p))⁻¹ *
              (inrL (ModularMaximalCyclicGroup.genU p) * inrL (ModularMaximalCyclicGroup.genV p) *
                inrL ((ModularMaximalCyclicGroup.genU p) ^ p)) := by
              rw [modular_comm_genV_genU, map_mul, map_mul]
        _ = ((inlL (ModularMaximalCyclicGroup.genU p))⁻¹ * inrL (ModularMaximalCyclicGroup.genU
            p)) *
              inrL (ModularMaximalCyclicGroup.genV p) *
              inlL ((ModularMaximalCyclicGroup.genU p) ^ p) := by
              rw [huMp_eq_L]; simp only [mul_assoc])

private noncomputable def modCentralMod_toL {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (θ_R : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
    (hθR : θ_R ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ =
      ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩) :
    Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R →*
      Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _) := by
  have hp : p.Prime := Fact.out
  have _ : Odd p := hp.odd_of_ne_two hp2
  let inlL := Group.CentralProduct.inl (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _)
  let inrL := Group.CentralProduct.inr (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _)
  have hcommL := Group.CentralProduct.commute_inl_inr
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _)
  have huMp_eq_L : inlL ((ModularMaximalCyclicGroup.genU p) ^ p) =
      inrL ((ModularMaximalCyclicGroup.genU p) ^ p) :=
    Group.CentralProduct.inl_coe_eq_inr_theta _ _ (MulEquiv.refl _)
      ⟨_, modular_genU_pow_prime_mem_center p⟩
  have hL_c := Subgroup.mem_center_iff.mp
    (inl_mem_center_of_mem_center (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
      (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _)
      (modular_genU_pow_prime_mem_center p))
  let psi1 := modCentralMod_psi1 p
  let psi2 := modCentralMod_psi2 p
  have h21 : Commute (psi1 (ModularMaximalCyclicGroup.genV p))
      (psi2 (TauCeti.HeisenbergGroup.genU p)) := by
    simp only [psi1, psi2, modCentralMod_psi1, modCentralMod_psi2,
      ModularMaximalCyclicGroup.liftHomZero_genV, TauCeti.HeisenbergGroup.liftHomZMod_genU]
    rw [← map_inv inlL (ModularMaximalCyclicGroup.genU p),
      (hcommL (ModularMaximalCyclicGroup.genU p)⁻¹ (ModularMaximalCyclicGroup.genU p)).eq]
    have h2 : ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p =
        (((ModularMaximalCyclicGroup.genU p) ^ p)⁻¹)⁻¹ *
          (ModularMaximalCyclicGroup.genU p * ModularMaximalCyclicGroup.genV p) := by
      rw [inv_inv]
      exact (modular_comm_genV_genU p).trans
        (Subgroup.mem_center_iff.mp (modular_genU_pow_prime_mem_center p) _)
    exact centralProduct_commute_anti_swap_odd inlL inrL hcommL
      (ModularMaximalCyclicGroup.genV p) (ModularMaximalCyclicGroup.genU p)⁻¹
      ((ModularMaximalCyclicGroup.genU p) ^ p)⁻¹ (ModularMaximalCyclicGroup.genU p)
      (ModularMaximalCyclicGroup.genV p) ((ModularMaximalCyclicGroup.genU p) ^ p)⁻¹
      (by rw [map_inv, map_inv, huMp_eq_L])
      (fun g ↦ by rw [map_inv]; exact (Commute.inv_right (hL_c g)).eq)
      ((modular_genV_mul_genU_inv p).trans
        (Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (modular_genU_pow_prime_mem_center p)) _))
      h2
  have h11 : Commute (psi1 (ModularMaximalCyclicGroup.genU p))
      (psi2 (TauCeti.HeisenbergGroup.genU p)) := by
    simp only [psi1, psi2, modCentralMod_psi1, modCentralMod_psi2,
      ModularMaximalCyclicGroup.liftHomZero_genU, TauCeti.HeisenbergGroup.liftHomZMod_genU]
    exact (Commute.refl (inlL (ModularMaximalCyclicGroup.genU p))).inv_right.mul_right
      (hcommL (ModularMaximalCyclicGroup.genU p) (ModularMaximalCyclicGroup.genU p))
  have h12 : Commute (psi1 (ModularMaximalCyclicGroup.genU p))
      (psi2 (TauCeti.HeisenbergGroup.genV p)) := by
    simp only [psi1, psi2, modCentralMod_psi1, modCentralMod_psi2,
      ModularMaximalCyclicGroup.liftHomZero_genU, TauCeti.HeisenbergGroup.liftHomZMod_genV]
    exact hcommL (ModularMaximalCyclicGroup.genU p) (ModularMaximalCyclicGroup.genV p)
  have h13 : Commute (psi1 (ModularMaximalCyclicGroup.genU p))
      (psi2 (TauCeti.HeisenbergGroup.genW p)) := by
    simp only [psi1, psi2, modCentralMod_psi1, modCentralMod_psi2,
      ModularMaximalCyclicGroup.liftHomZero_genU, TauCeti.HeisenbergGroup.liftHomZMod_genW]
    exact hL_c _
  have h22 : Commute (psi1 (ModularMaximalCyclicGroup.genV p))
      (psi2 (TauCeti.HeisenbergGroup.genV p)) := by
    simp only [psi1, psi2, modCentralMod_psi1, modCentralMod_psi2,
      ModularMaximalCyclicGroup.liftHomZero_genV, TauCeti.HeisenbergGroup.liftHomZMod_genV]
    exact Commute.mul_left (hcommL (ModularMaximalCyclicGroup.genV p)
      (ModularMaximalCyclicGroup.genV p)) (Commute.refl (inrL (ModularMaximalCyclicGroup.genV p)))
  have h23 : Commute (psi1 (ModularMaximalCyclicGroup.genV p))
      (psi2 (TauCeti.HeisenbergGroup.genW p)) := by
    simp only [psi1, psi2, modCentralMod_psi1, modCentralMod_psi2,
      ModularMaximalCyclicGroup.liftHomZero_genV, TauCeti.HeisenbergGroup.liftHomZMod_genW]
    exact hL_c _
  exact centralProductLiftHom
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
    θ_R psi1 psi2
    (fun a b ↦ by
      rw [modular_decomp a, heisenberg_decomp b, map_mul, map_pow, map_pow, map_mul, map_mul,
        map_pow, map_pow, map_pow]
      exact Commute.mul_left
        (Commute.mul_right (Commute.mul_right (h11.pow_left _ |>.pow_right _)
          (h12.pow_left _ |>.pow_right _)) (h13.pow_left _ |>.pow_right _))
        (Commute.mul_right (Commute.mul_right (h21.pow_left _ |>.pow_right _)
          (h22.pow_left _ |>.pow_right _)) (h23.pow_left _ |>.pow_right _)))
    (fun z ↦ by
      have hz_mem : z ∈ Subgroup.zpowers
          (⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩ :
            Subgroup.center (ModularMaximalCyclicGroup p 0)) := by
        rw [modular_zpowers_genU_pow_prime_eq_top]; trivial
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hz_mem
      rw [← hj, Subgroup.coe_zpow, map_zpow, map_zpow, Subgroup.coe_zpow, map_zpow]; congr 1
      simp only [psi1, psi2, modCentralMod_psi1, modCentralMod_psi2, map_pow,
        ModularMaximalCyclicGroup.liftHomZero_genU, hθR, TauCeti.HeisenbergGroup.liftHomZMod_genW])

/-- Factor-exchange isomorphism $M_{p^3} \circ M_{p^3} \simeq_* M_{p^3} \circ He_p$ for odd
prime $p$ (`main.tex` line 127 / Lemma 2.1(i) for odd $p$). -/
noncomputable def modCentralModMulEquivModCentralHe {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _) ≃*
      Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
        (centerIsoOfPrimeOrder
          (isExtraspecialPGroup_iff.mp
            (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
          (isExtraspecialPGroup_iff.mp
            (isExtraspecialPGroup_heisenbergGroup_zmod (p := p))).2.2.2) := by
  let θ_R : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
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
  have hθR := mulEquivOfPrimeOrderGen_apply
    (isExtraspecialPGroup_iff.mp
      (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
    (isExtraspecialPGroup_iff.mp
      (isExtraspecialPGroup_heisenbergGroup_zmod (p := p))).2.2.2
    (x := ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩)
    (fun h ↦ ModularMaximalCyclicGroup.genU_pow_prime_ne_one (congrArg Subtype.val h))
    (y := ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩)
    (fun h ↦ one_ne_zero (congrArg TauCeti.HeisenbergGroup.z (congrArg Subtype.val h)))
  let toR := modCentralMod_toR hp2 θ_R hθR
  let toL := modCentralMod_toL hp2 θ_R hθR
  have hLR_u1 : toL (toR (Group.CentralProduct.inl (le_refl _) (le_refl _) (MulEquiv.refl _)
      (ModularMaximalCyclicGroup.genU p))) =
      Group.CentralProduct.inl (le_refl _) (le_refl _) (MulEquiv.refl _)
        (ModularMaximalCyclicGroup.genU p) := by
    dsimp only [toR, toL, modCentralMod_toR, modCentralMod_toL]
    rw [centralProductLiftHom_inl]; dsimp only [modCentralMod_phi1]
    rw [ModularMaximalCyclicGroup.liftHomZero_genU, centralProductLiftHom_inl]
    dsimp only [modCentralMod_psi1]; rw [ModularMaximalCyclicGroup.liftHomZero_genU]
  have hLR_v1 : toL (toR (Group.CentralProduct.inl (le_refl _) (le_refl _) (MulEquiv.refl _)
      (ModularMaximalCyclicGroup.genV p))) =
      Group.CentralProduct.inl (le_refl _) (le_refl _) (MulEquiv.refl _)
        (ModularMaximalCyclicGroup.genV p) := by
    dsimp only [toR, toL, modCentralMod_toR, modCentralMod_toL]
    rw [centralProductLiftHom_inl]; dsimp only [modCentralMod_phi1]
    rw [ModularMaximalCyclicGroup.liftHomZero_genV, map_mul, map_inv,
      centralProductLiftHom_inl, centralProductLiftHom_inr]
    dsimp only [modCentralMod_psi1, modCentralMod_psi2]
    rw [ModularMaximalCyclicGroup.liftHomZero_genV, TauCeti.HeisenbergGroup.liftHomZMod_genV,
      mul_inv_cancel_right]
  have hLR_u2 : toL (toR (Group.CentralProduct.inr (le_refl _) (le_refl _) (MulEquiv.refl _)
      (ModularMaximalCyclicGroup.genU p))) =
      Group.CentralProduct.inr (le_refl _) (le_refl _) (MulEquiv.refl _)
        (ModularMaximalCyclicGroup.genU p) := by
    dsimp only [toR, toL, modCentralMod_toR, modCentralMod_toL]
    rw [centralProductLiftHom_inr]; dsimp only [modCentralMod_phi2]
    rw [ModularMaximalCyclicGroup.liftHomZero_genU, map_mul,
      centralProductLiftHom_inl, centralProductLiftHom_inr]
    dsimp only [modCentralMod_psi1, modCentralMod_psi2]
    rw [ModularMaximalCyclicGroup.liftHomZero_genU, TauCeti.HeisenbergGroup.liftHomZMod_genU,
      mul_inv_cancel_left]
  have hLR_v2 : toL (toR (Group.CentralProduct.inr (le_refl _) (le_refl _) (MulEquiv.refl _)
      (ModularMaximalCyclicGroup.genV p))) =
      Group.CentralProduct.inr (le_refl _) (le_refl _) (MulEquiv.refl _)
        (ModularMaximalCyclicGroup.genV p) := by
    dsimp only [toR, toL, modCentralMod_toR, modCentralMod_toL]
    rw [centralProductLiftHom_inr]; dsimp only [modCentralMod_phi2]
    rw [ModularMaximalCyclicGroup.liftHomZero_genV, centralProductLiftHom_inr]
    dsimp only [modCentralMod_psi2]; rw [TauCeti.HeisenbergGroup.liftHomZMod_genV]
  have hRL_u1 : toR (toL (Group.CentralProduct.inl (le_refl _) (le_refl _) θ_R
      (ModularMaximalCyclicGroup.genU p))) =
      Group.CentralProduct.inl (le_refl _) (le_refl _) θ_R (ModularMaximalCyclicGroup.genU p) := by
    dsimp only [toR, toL, modCentralMod_toR, modCentralMod_toL]
    rw [centralProductLiftHom_inl]; dsimp only [modCentralMod_psi1]
    rw [ModularMaximalCyclicGroup.liftHomZero_genU, centralProductLiftHom_inl]
    dsimp only [modCentralMod_phi1]; rw [ModularMaximalCyclicGroup.liftHomZero_genU]
  have hRL_v1 : toR (toL (Group.CentralProduct.inl (le_refl _) (le_refl _) θ_R
      (ModularMaximalCyclicGroup.genV p))) =
      Group.CentralProduct.inl (le_refl _) (le_refl _) θ_R (ModularMaximalCyclicGroup.genV p) := by
    dsimp only [toR, toL, modCentralMod_toR, modCentralMod_toL]
    rw [centralProductLiftHom_inl]; dsimp only [modCentralMod_psi1]
    rw [ModularMaximalCyclicGroup.liftHomZero_genV, map_mul,
      centralProductLiftHom_inl, centralProductLiftHom_inr]
    dsimp only [modCentralMod_phi1, modCentralMod_phi2]
    rw [ModularMaximalCyclicGroup.liftHomZero_genV, ModularMaximalCyclicGroup.liftHomZero_genV,
      inv_mul_cancel_right]
  have hRL_u2 : toR (toL (Group.CentralProduct.inr (le_refl _) (le_refl _) θ_R
      (TauCeti.HeisenbergGroup.genU p))) =
      Group.CentralProduct.inr (le_refl _) (le_refl _) θ_R (TauCeti.HeisenbergGroup.genU p) := by
    dsimp only [toR, toL, modCentralMod_toR, modCentralMod_toL]
    rw [centralProductLiftHom_inr]; dsimp only [modCentralMod_psi2]
    rw [TauCeti.HeisenbergGroup.liftHomZMod_genU, map_mul, map_inv,
      centralProductLiftHom_inl, centralProductLiftHom_inr]
    dsimp only [modCentralMod_phi1, modCentralMod_phi2]
    rw [ModularMaximalCyclicGroup.liftHomZero_genU, ModularMaximalCyclicGroup.liftHomZero_genU,
      inv_mul_cancel_left]
  have hRL_v2 : toR (toL (Group.CentralProduct.inr (le_refl _) (le_refl _) θ_R
      (TauCeti.HeisenbergGroup.genV p))) =
      Group.CentralProduct.inr (le_refl _) (le_refl _) θ_R (TauCeti.HeisenbergGroup.genV p) := by
    dsimp only [toR, toL, modCentralMod_toR, modCentralMod_toL]
    rw [centralProductLiftHom_inr]; dsimp only [modCentralMod_psi2]
    rw [TauCeti.HeisenbergGroup.liftHomZMod_genV, centralProductLiftHom_inr]
    dsimp only [modCentralMod_phi2]; rw [ModularMaximalCyclicGroup.liftHomZero_genV]
  have hRL_w2 : toR (toL (Group.CentralProduct.inr (le_refl _) (le_refl _) θ_R
      (TauCeti.HeisenbergGroup.genW p))) =
      Group.CentralProduct.inr (le_refl _) (le_refl _) θ_R (TauCeti.HeisenbergGroup.genW p) := by
    dsimp only [toR, toL, modCentralMod_toR, modCentralMod_toL]
    rw [centralProductLiftHom_inr]; dsimp only [modCentralMod_psi2]
    rw [TauCeti.HeisenbergGroup.liftHomZMod_genW, centralProductLiftHom_inl]
    dsimp only [modCentralMod_phi1]
    rw [map_pow, ModularMaximalCyclicGroup.liftHomZero_genU, ← map_pow,
      Group.CentralProduct.inl_coe_eq_inr_theta _ _ θ_R ⟨_, modular_genU_pow_prime_mem_center p⟩]
    exact congrArg (fun z : Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)) ↦
      Group.CentralProduct.inr _ _ θ_R z.1) hθR
  let θ_target : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) :=
    centerIsoOfPrimeOrder
      (isExtraspecialPGroup_iff.mp
        (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
      (isExtraspecialPGroup_iff.mp
        (isExtraspecialPGroup_heisenbergGroup_zmod (p := p))).2.2.2
  refine (centralProductMulEquivOfLift
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) (MulEquiv.refl _)
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_R toR toL
    (fun g ↦ by rw [modular_decomp g]; simp only [map_mul, map_pow, hLR_u1, hLR_v1])
    (fun g ↦ by rw [modular_decomp g]; simp only [map_mul, map_pow, hLR_u2, hLR_v2])
    (fun g ↦ by rw [modular_decomp g]; simp only [map_mul, map_pow, hRL_u1, hRL_v1])
    (fun a ↦ by
      rw [heisenberg_decomp a]
      simp only [map_mul, map_pow, hRL_u2, hRL_v2, hRL_w2])).trans ?_
  exact (centralProductSymmMulEquiv _ _ θ_R).trans
    ((heisenbergCentralProductMulEquivOfCenterIso (p := p)
      (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ_R.symm θ_target.symm).trans
      (centralProductSymmMulEquiv _ _ θ_target.symm))

end Papers.arxiv_2405_04141

end
