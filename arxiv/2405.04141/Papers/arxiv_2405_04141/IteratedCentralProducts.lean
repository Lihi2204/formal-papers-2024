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


public import Papers.arxiv_2405_04141.CentralProductBasic
public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models

/-!
# Iterated Central Products and Cocycle Model Equivalences

Constructs the iterated central product families $D_8^{\\circ n}$, $D_8^{\\circ (n-1)} \\circ Q_8$,
$D_8^{\\circ n} \\circ C_4$, $He_p^{\\circ n}$, $M_{p^3}^{\\circ n}$,
    and $He_p^{\\circ n} \\circ C_{p^2}$ (`main.tex` Section 2,
lines 102–121) and establishes their isomorphisms with the symplectic cocycle models.
-/

public section

namespace Papers.arxiv_2405_04141

open Subgroup
open scoped commutatorElement

/-! ### 2. Canonical Iterated Central Products -/

section IteratedCentralProducts

/-- Generic structurally-recursive bundle constructing $G_0^{\circ (m+1)}$ together with its
`Group`, `Finite`, and extraspecial witness. -/
@[expose] noncomputable def iteratedCentralPowerPosBundle {p : ℕ} [Fact p.Prime]
    (G₀ : Type) [Group G₀] [Finite G₀] (hG₀ : IsExtraspecialPGroup p G₀) :
    (m : ℕ) → Σ (G : Type), { _instG : Group G // Finite G ∧ IsExtraspecialPGroup p G }
  | 0 => ⟨G₀, ⟨inferInstance, inferInstance, hG₀⟩⟩
  | m + 1 =>
      let prev := iteratedCentralPowerPosBundle G₀ hG₀ m
      let _ : Group prev.1 := prev.2.1
      let _ : Finite prev.1 := prev.2.2.1
      have hprev : IsExtraspecialPGroup p prev.1 := prev.2.2.2
      let θ := centerIsoOfPrimeOrder
        (isExtraspecialPGroup_iff.mp hG₀).2.2.2 (isExtraspecialPGroup_iff.mp hprev).2.2.2
      ⟨Group.CentralProduct (le_refl (Subgroup.center G₀)) (le_refl (Subgroup.center prev.1)) θ,
        ⟨Group.CentralProduct.instGroup _ _ θ, Group.CentralProduct.instFinite _ _ θ,
          Group.CentralProduct.isExtraspecialPGroup hG₀ hprev θ⟩⟩

/-- Generic bundle constructing $G_0^{\circ n}$ for all $n \ge 0$. -/
@[expose] noncomputable def iteratedCentralPowerBundle {p : ℕ} [Fact p.Prime]
    (G₀ : Type) [Group G₀] [Finite G₀] (hG₀ : IsExtraspecialPGroup p G₀) :
    (n : ℕ) → Σ (G : Type), { _instG : Group G // Finite G ∧ (1 ≤ n → IsExtraspecialPGroup p G) }
  | 0 => ⟨Unit, ⟨inferInstance, inferInstance, fun h ↦ by omega⟩⟩
  | m + 1 =>
      let b := iteratedCentralPowerPosBundle G₀ hG₀ m
      ⟨b.1, ⟨b.2.1, b.2.2.1, fun _ ↦ b.2.2.2⟩⟩

private theorem natCard_iteratedCentralPower {p n : ℕ} [Fact p.Prime]
    (G₀ : Type) [Group G₀] [Finite G₀] (hG₀ : IsExtraspecialPGroup p G₀)
    (hcard : Nat.card G₀ = p ^ 3) (hn : 1 ≤ n) :
    @Nat.card (iteratedCentralPowerBundle G₀ hG₀ n).1 = p ^ (2 * n + 1) := by
  have hp : p.Prime := Fact.out
  refine Nat.le_induction ?_ (fun m hm ih ↦ ?_) n hn
  · conv_lhs => dsimp only [iteratedCentralPowerBundle, iteratedCentralPowerPosBundle]
    exact hcard
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    conv_lhs => dsimp only [iteratedCentralPowerBundle, iteratedCentralPowerPosBundle]
    let _ : Group (iteratedCentralPowerPosBundle G₀ hG₀ k).1 :=
      (iteratedCentralPowerPosBundle G₀ hG₀ k).2.1
    rw [Group.CentralProduct.natCard_of_isExtraspecialPGroup hG₀, hcard]
    change p ^ 3 * @Nat.card (iteratedCentralPowerBundle G₀ hG₀ (k + 1)).1 / p =
      p ^ (2 * (k + 2) + 1)
    rw [ih, ← pow_add, show 3 + (2 * (k + 1) + 1) = (2 * (k + 2) + 1) + 1 by omega, pow_succ,
      Nat.mul_div_cancel _ hp.pos]

/-- Auxiliary bundle constructing `D8Pow n` together with its `Group`, `Finite`, and extraspecial
witnesses. -/
@[expose] noncomputable def d8PowBundle (n : ℕ) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  iteratedCentralPowerBundle (DihedralGroup 4) isExtraspecialPGroup_two_dihedralGroup_four n

/-- Canonical `n`-fold central power $D_8^{\circ n}$, with $D_8^{\circ 0} = 1$,
$D_8^{\circ 1} = D_8$, and $D_8^{\circ (n+1)} = D_8 \circ D_8^{\circ n}$ for $n \ge 1$. -/
@[expose] noncomputable def D8Pow (n : ℕ) : Type := (d8PowBundle n).1

noncomputable instance instGroupD8Pow (n : ℕ) : Group (D8Pow n) := (d8PowBundle n).2.1

instance instFiniteD8Pow (n : ℕ) : Finite (D8Pow n) := (d8PowBundle n).2.2.1

/-- For every $n \ge 1$, `D8Pow n` ($D_8^{\circ n}$) is an extraspecial $2$-group. -/
theorem isExtraspecialPGroup_d8Pow {n : ℕ} (hn : 1 ≤ n) : IsExtraspecialPGroup 2 (D8Pow n) :=
  (d8PowBundle n).2.2.2 hn

/-- For every $n \ge 1$, $|D_8^{\circ n}| = 2^{2n+1}$. -/
theorem natCard_d8Pow {n : ℕ} (hn : 1 ≤ n) : Nat.card (D8Pow n) = 2 ^ (2 * n + 1) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  natCard_iteratedCentralPower (DihedralGroup 4) isExtraspecialPGroup_two_dihedralGroup_four
    (by rw [DihedralGroup.nat_card]; decide) hn

/-- Canonical center isomorphism $Z(D_8^{\circ (n+1)}) \simeq_* Z(Q_8)$. -/
@[expose] noncomputable def d8PowQ8StepTheta (n : ℕ) :
    ↥(Subgroup.center (D8Pow (n + 1))) ≃* ↥(Subgroup.center (QuaternionGroup 2)) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  centerIsoOfPrimeOrder
    (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow (by omega : 1 ≤ n + 1))).2.2.2
    (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_quaternionGroup_two).2.2.2

/-- Auxiliary bundle constructing `D8PowQ8 n` together with its `Group`, `Finite`, and
extraspecial witness. -/
@[expose] noncomputable def d8PowQ8Bundle :
    (n : ℕ) → Σ (G : Type), { _instG : Group G // Finite G ∧ (1 ≤ n → IsExtraspecialPGroup 2 G) }
  | 0 => ⟨Unit, ⟨inferInstance, inferInstance, fun h ↦ by omega⟩⟩
  | n + 1 =>
      match n with
      | 0 => ⟨QuaternionGroup 2, ⟨inferInstance, inferInstance,
          fun _ ↦ isExtraspecialPGroup_two_quaternionGroup_two⟩⟩
      | m + 1 =>
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          ⟨Group.CentralProduct (le_refl (Subgroup.center (D8Pow (m + 1))))
              (le_refl (Subgroup.center (QuaternionGroup 2))) (d8PowQ8StepTheta m),
            ⟨Group.CentralProduct.instGroup _ _ (d8PowQ8StepTheta m),
              Group.CentralProduct.instFinite _ _ (d8PowQ8StepTheta m),
              fun _ ↦ Group.CentralProduct.isExtraspecialPGroup
                (isExtraspecialPGroup_d8Pow (by omega)) isExtraspecialPGroup_two_quaternionGroup_two
                (d8PowQ8StepTheta m)⟩⟩

/-- Canonical minus-type extraspecial $2$-group $D_8^{\circ (n-1)} \circ Q_8$, with
`D8PowQ8 0 = Unit`, `D8PowQ8 1 = QuaternionGroup 2`, and
`D8PowQ8 (n + 1) = D8Pow n ∘ QuaternionGroup 2` for $n \ge 1$. -/
@[expose] noncomputable def D8PowQ8 (n : ℕ) : Type := (d8PowQ8Bundle n).1

noncomputable instance instGroupD8PowQ8 (n : ℕ) : Group (D8PowQ8 n) :=
  (d8PowQ8Bundle n).2.1

instance instFiniteD8PowQ8 (n : ℕ) : Finite (D8PowQ8 n) :=
  (d8PowQ8Bundle n).2.2.1

/-- For every $n \ge 1$, `D8PowQ8 n` ($D_8^{\circ (n-1)} \circ Q_8$) is an extraspecial
$2$-group. -/
theorem isExtraspecialPGroup_d8PowQ8 {n : ℕ} (hn : 1 ≤ n) : IsExtraspecialPGroup 2 (D8PowQ8 n) :=
  (d8PowQ8Bundle n).2.2.2 hn

/-- For every $n \ge 1$, $|D_8^{\circ (n-1)} \circ Q_8| = 2^{2n+1}$. -/
theorem natCard_d8PowQ8 {n : ℕ} (hn : 1 ≤ n) : Nat.card (D8PowQ8 n) = 2 ^ (2 * n + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases n with _ | _ | m
  · omega
  · conv_lhs => dsimp only [D8PowQ8, d8PowQ8Bundle]
    rw [QuaternionGroup.nat_card]; decide
  · conv_lhs => dsimp only [D8PowQ8, d8PowQ8Bundle]
    rw [Group.CentralProduct.natCard_of_isExtraspecialPGroup
      (isExtraspecialPGroup_d8Pow (by omega)), natCard_d8Pow (by omega),
      QuaternionGroup.nat_card]
    calc 2 ^ (2 * (m + 1) + 1) * (4 * 2) / 2 = 2 ^ (2 * (m + 1) + 1) * 2 ^ 2 := by omega
      _ = 2 ^ (2 * (m + 1) + 1 + 2) := (pow_add _ _ _).symm
      _ = 2 ^ (2 * (m + 2) + 1) := by congr 1

/-- Canonical center isomorphism $Z(D_8^{\circ (n+1)}) \simeq_* \langle 2 \rangle \le C_4$. -/
@[expose] noncomputable def d8PowC4StepTheta (n : ℕ) :
    ↥(Subgroup.center (D8Pow (n + 1))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  centerIsoCyclicPrimeSq (isExtraspecialPGroup_d8Pow (Nat.succ_pos n))

/-- Auxiliary bundle constructing `D8PowC4 n` together with its `Group` and `Finite` instances. -/
@[expose] noncomputable def d8PowC4Bundle :
    (n : ℕ) → Σ (G : Type), { _instG : Group G // Finite G }
  | 0 => ⟨Multiplicative (ZMod 4), ⟨inferInstance, inferInstance⟩⟩
  | n + 1 =>
      ⟨Group.CentralProduct (le_refl (Subgroup.center (D8Pow (n + 1))))
          (by rw [Subgroup.center_eq_top]; exact le_top) (d8PowC4StepTheta n),
        ⟨Group.CentralProduct.instGroup _ _ (d8PowC4StepTheta n),
          Group.CentralProduct.instFinite _ _ (d8PowC4StepTheta n)⟩⟩

/-- Canonical almost extraspecial $2$-group $D_8^{\circ n} \circ C_4$, with
`D8PowC4 0 = Multiplicative (ZMod 4)` and `D8PowC4 (n + 1) = D8Pow (n + 1) ∘ C_4`. -/
@[expose] noncomputable def D8PowC4 (n : ℕ) : Type := (d8PowC4Bundle n).1

noncomputable instance instGroupD8PowC4 (n : ℕ) : Group (D8PowC4 n) :=
  (d8PowC4Bundle n).2.1

instance instFiniteD8PowC4 (n : ℕ) : Finite (D8PowC4 n) := (d8PowC4Bundle n).2.2

/-- For every $n \ge 1$, $|D_8^{\circ n} \circ C_4| = 2^{2n+2}$. -/
theorem natCard_d8PowC4 {n : ℕ} (hn : 1 ≤ n) : Nat.card (D8PowC4 n) = 2 ^ (2 * n + 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases n with _ | m
  · omega
  · conv_lhs => dsimp only [D8PowC4, d8PowC4Bundle]
    have hmul := Group.CentralProduct.natCard_centralProduct_mul_natCard
      (le_refl (Subgroup.center (D8Pow (m + 1)))) (by rw [Subgroup.center_eq_top]; exact le_top)
      (centerIsoCyclicPrimeSq (isExtraspecialPGroup_d8Pow (Nat.succ_pos m)))
    rw [(isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow (Nat.succ_pos m))).2.2.2,
      natCard_d8Pow (Nat.succ_pos m), Nat.card_congr Multiplicative.toAdd] at hmul
    have h4 : 2 ^ (2 * (m + 1) + 1) * Nat.card (ZMod (2 ^ 2)) = 2 ^ (2 * (m + 1) + 2) * 2 := by
      rw [Nat.card_zmod, ← pow_add, ← pow_succ]
    rw [h4] at hmul; exact Nat.mul_right_cancel (by decide : 0 < 2) hmul

/-- Auxiliary bundle constructing `HePow p n` together with its `Group`, `Finite`, and
extraspecial witnesses. -/
@[expose] noncomputable def hePowBundle (p n : ℕ) [Fact p.Prime] :=
  iteratedCentralPowerBundle (TauCeti.HeisenbergGroup (ZMod p))
    isExtraspecialPGroup_heisenbergGroup_zmod n

/-- Canonical `n`-fold central power $He_p^{\circ n}$ built iteratively from
`TauCeti.HeisenbergGroup (ZMod p)`. -/
@[expose] noncomputable def HePow (p n : ℕ) [Fact p.Prime] : Type := (hePowBundle p n).1

noncomputable instance instGroupHePow (p n : ℕ) [Fact p.Prime] : Group (HePow p n) :=
  (hePowBundle p n).2.1

instance instFiniteHePow (p n : ℕ) [Fact p.Prime] : Finite (HePow p n) :=
  (hePowBundle p n).2.2.1

/-- For every prime $p$ and $n \ge 1$, `HePow p n` ($He_p^{\circ n}$) is an extraspecial
$p$-group. -/
theorem isExtraspecialPGroup_hePow {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    IsExtraspecialPGroup p (HePow p n) :=
  (hePowBundle p n).2.2.2 hn

/-- For every prime $p$ and $n \ge 1$, $|He_p^{\circ n}| = p^{2n+1}$. -/
theorem natCard_hePow {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    Nat.card (HePow p n) = p ^ (2 * n + 1) :=
  natCard_iteratedCentralPower (TauCeti.HeisenbergGroup (ZMod p))
    isExtraspecialPGroup_heisenbergGroup_zmod
    (by rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]) hn

/-- Auxiliary bundle constructing `ModPow p n` together with its `Group`, `Finite`, and
extraspecial witnesses. -/
@[expose] noncomputable def modPowBundle (p n : ℕ) [Fact p.Prime] :=
  iteratedCentralPowerBundle (ModularMaximalCyclicGroup p 0)
    (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p) n

/-- Canonical `n`-fold central power $M_{p^3}^{\circ n}$ built iteratively from
`ModularMaximalCyclicGroup p 0`. -/
@[expose] noncomputable def ModPow (p n : ℕ) [Fact p.Prime] : Type := (modPowBundle p n).1

noncomputable instance instGroupModPow (p n : ℕ) [Fact p.Prime] : Group (ModPow p n) :=
  (modPowBundle p n).2.1

instance instFiniteModPow (p n : ℕ) [Fact p.Prime] : Finite (ModPow p n) :=
  (modPowBundle p n).2.2.1

/-- For every prime $p$ and $n \ge 1$, `ModPow p n` ($M_{p^3}^{\circ n}$) is an extraspecial
$p$-group. -/
theorem isExtraspecialPGroup_modPow {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    IsExtraspecialPGroup p (ModPow p n) :=
  (modPowBundle p n).2.2.2 hn

/-- For every prime $p$ and $n \ge 1$, $|M_{p^3}^{\circ n}| = p^{2n+1}$. -/
theorem natCard_modPow {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    Nat.card (ModPow p n) = p ^ (2 * n + 1) :=
  natCard_iteratedCentralPower (ModularMaximalCyclicGroup p 0)
    (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)
    (ModularMaximalCyclicGroup.nat_card p 0) hn

/-- Auxiliary bundle constructing `HePowCp2 p n` together with its `Group` and `Finite`
instances. -/
@[expose] noncomputable def hePowCp2Bundle (p : ℕ) [Fact p.Prime] :
    (n : ℕ) → Σ (G : Type), { _instG : Group G // Finite G }
  | 0 => ⟨Multiplicative (ZMod (p ^ 2)), ⟨inferInstance, inferInstance⟩⟩
  | n + 1 =>
      let θ := centerIsoCyclicPrimeSq (isExtraspecialPGroup_hePow (Nat.succ_pos n))
      ⟨Group.CentralProduct (le_refl (Subgroup.center (HePow p (n + 1))))
          (by rw [Subgroup.center_eq_top]; exact le_top) θ,
        ⟨Group.CentralProduct.instGroup _ _ θ, Group.CentralProduct.instFinite _ _ θ⟩⟩

/-- Canonical almost extraspecial $p$-group $He_p^{\circ n} \circ C_{p^2}$, with
`HePowCp2 p 0 = Multiplicative (ZMod (p ^ 2))` and
`HePowCp2 p (n + 1) = HePow p (n + 1) ∘ C_{p^2}`. -/
@[expose] noncomputable def HePowCp2 (p n : ℕ) [Fact p.Prime] : Type := (hePowCp2Bundle p n).1

noncomputable instance instGroupHePowCp2 (p n : ℕ) [Fact p.Prime] :
    Group (HePowCp2 p n) :=
  (hePowCp2Bundle p n).2.1

instance instFiniteHePowCp2 (p n : ℕ) [Fact p.Prime] : Finite (HePowCp2 p n) :=
  (hePowCp2Bundle p n).2.2

/-- For every prime $p$ and $n \ge 1$, $|He_p^{\circ n} \circ C_{p^2}| = p^{2n+2}$. -/
theorem natCard_hePowCp2 {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    Nat.card (HePowCp2 p n) = p ^ (2 * n + 2) := by
  have hp : p.Prime := Fact.out
  rcases n with _ | m
  · omega
  · conv_lhs => dsimp only [HePowCp2, hePowCp2Bundle]
    have hmul := Group.CentralProduct.natCard_centralProduct_mul_natCard
      (le_refl (Subgroup.center (HePow p (m + 1)))) (by rw [Subgroup.center_eq_top]; exact le_top)
      (centerIsoCyclicPrimeSq (isExtraspecialPGroup_hePow (Nat.succ_pos m)))
    rw [(isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_hePow (Nat.succ_pos m))).2.2.2,
      natCard_hePow (Nat.succ_pos m), Nat.card_congr Multiplicative.toAdd] at hmul
    have hp2 : p ^ (2 * (m + 1) + 1) * Nat.card (ZMod (p ^ 2)) = p ^ (2 * (m + 1) + 2) * p := by
      rw [Nat.card_zmod, ← pow_add, ← pow_succ]
    rw [hp2] at hmul; exact Nat.mul_right_cancel hp.pos hmul

/-- Canonical step isomorphism $D_8^{\circ (n+2)} \simeq_* D_8 \circ D_8^{\circ (n+1)}$. -/
noncomputable def d8PowSuccStep (n : ℕ) :
    D8Pow (n + 2) ≃*
      Group.CentralProduct (le_refl (Subgroup.center (DihedralGroup 4)))
        (le_refl (Subgroup.center (D8Pow (n + 1))))
        (centerIsoOfPrimeOrder
          (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_dihedralGroup_four).2.2.2
          (isExtraspecialPGroup_iff.mp
            (isExtraspecialPGroup_d8Pow (by omega : 1 ≤ n + 1))).2.2.2) :=
  MulEquiv.refl _

/-- Canonical step isomorphism
$D_8^{\circ (n+1)} \circ Q_8 \simeq_* D_8^{\circ (n+1)} \circ Q_8$. -/
noncomputable def d8PowQ8SuccStepSymm (n : ℕ) :
    Group.CentralProduct (le_refl (Subgroup.center (D8Pow (n + 1))))
      (le_refl (Subgroup.center (QuaternionGroup 2))) (d8PowQ8StepTheta n) ≃*
      D8PowQ8 (n + 2) :=
  MulEquiv.refl _

/-- Step decomposition $D_8^{\circ n} \circ Q_8 \simeq_* D_8 \circ (D_8^{\circ (n-1)} \circ Q_8)$
for every $n \ge 1$. -/
noncomputable def d8PowQ8SuccMulEquiv : {n : ℕ} → (hn : 1 ≤ n) →
    D8PowQ8 (n + 1) ≃*
      Group.CentralProduct (le_refl (Subgroup.center (DihedralGroup 4)))
        (le_refl (Subgroup.center (D8PowQ8 n)))
        (centerIsoOfPrimeOrder
          (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_dihedralGroup_four).2.2.2
          (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8PowQ8 hn)).2.2.2)
  | 0, hn => by omega
  | 1, hn => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact centralProductMulEquivOfThetaEq _ _ (mulEquiv_eq_of_natCard_eq_two
        (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8PowQ8 hn)).2.2.2 _ _)
  | k + 2, hn => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hQ := (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_quaternionGroup_two).2.2.2
      have hDk1 := (isExtraspecialPGroup_iff.mp
        (isExtraspecialPGroup_d8Pow (by omega : 1 ≤ k + 1))).2.2.2
      have hDk2 := (isExtraspecialPGroup_iff.mp
        (isExtraspecialPGroup_d8Pow (by omega : 1 ≤ k + 2))).2.2.2
      have hQ2 := (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8PowQ8 hn)).2.2.2
      have hR := map_inl_center_eq_center_of_natCard_eq (d8PowQ8StepTheta k) hDk1
        ((Nat.card_congr (centerRestrictionMulEquiv (d8PowQ8SuccStepSymm k)).toEquiv).trans hQ2)
      refine centralProductAssocOrderTwo (le_refl _) (le_refl _) (le_refl _)
        hDk1 hQ hDk2 hQ2 _ (d8PowQ8StepTheta k) _ _ (d8PowSuccStep k) (d8PowQ8SuccStepSymm k) ?_
      rw [hR]
      exact Subgroup.ext fun x ↦
        ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (centerRestrictionMulEquiv (d8PowQ8SuccStepSymm k) ⟨y, hy⟩).2,
         fun hx ↦ ⟨(d8PowQ8SuccStepSymm k).symm x,
           (centerRestrictionMulEquiv (d8PowQ8SuccStepSymm k).symm ⟨x, hx⟩).2,
           (d8PowQ8SuccStepSymm k).apply_symm_apply x⟩⟩

/-- Adjusting the identifying center isomorphism on `TauCeti.HeisenbergGroup (ZMod p)` yields
an isomorphic central product. -/
noncomputable def heisenbergCentralProductMulEquivOfCenterIso
    {p : ℕ} [Fact p.Prime] {G₂ : Type*} [Group G₂]
    {Z₂ : Subgroup G₂} (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (θ₁ θ₂ : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃* Z₂) :
    Group.CentralProduct
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) hZ₂ θ₁ ≃*
      Group.CentralProduct
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) hZ₂ θ₂ := by
  let α_Z := θ₁.trans θ₂.symm
  refine (centralProductMulEquivOfAut (le_refl _) hZ₂ θ₁
    (extendCenterAutHeisenberg p α_Z) α_Z (extendCenterAutHeisenberg_spec p α_Z)).trans
    (centralProductMulEquivOfThetaEq _ _ (MulEquiv.ext fun z ↦ by
      simp only [α_Z, MulEquiv.symm_trans_apply, MulEquiv.symm_symm, MulEquiv.trans_apply,
        MulEquiv.apply_symm_apply]))

end IteratedCentralProducts

/-! ### 3. Cocycle Model Equivalences -/

section CocycleModelEquivalences

/-- Canonical isomorphism $D_8^{\circ n} \simeq_* E_n^+(2)$ for every $n \ge 1$. -/
noncomputable def d8PowMulEquivExtraspecialPlusTwo :
    {n : ℕ} → (hn : 1 ≤ n) → D8Pow n ≃* ExtraspecialPlus 2 n
  | 0, hn => by omega
  | 1, _ => ExtraspecialPlus.mulEquivDihedralGroupFour.symm
  | k + 2, _ => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let ih := d8PowMulEquivExtraspecialPlusTwo (by omega : 1 ≤ k + 1)
      have hEk := isExtraspecialPGroup_iff.mp
        (ExtraspecialPlus.isExtraspecialPGroup (p := 2) (by omega : 1 ≤ k + 1))
      let eR := (ExtraspecialPlus.mulEquivCentralProductSucc 2 (k + 1)).trans
        (centralProductSymmMulEquiv (le_refl _) (le_refl _) (ExtraspecialPlus.centerEquiv 2 (k
            + 1) 1))
      exact (centralProductMulEquivOfMulEquivOfOrderTwo hEk.2.2.2
        (le_refl _) (le_refl _) (le_refl _) (le_refl _)
        _ (ExtraspecialPlus.centerEquiv 2 (k + 1) 1).symm
        ExtraspecialPlus.mulEquivDihedralGroupFour.symm ih
        (centerRestrictionMulEquiv ExtraspecialPlus.mulEquivDihedralGroupFour.symm)
        (centerRestrictionMulEquiv ih) (fun _ ↦ rfl) (fun _ ↦ rfl)).trans eR.symm

/-- Canonical isomorphism $D_8^{\circ (n-1)} \circ Q_8 \simeq_* E_n^-$ for every $n \ge 1$. -/
noncomputable def d8PowQ8MulEquivExtraspecialMinusTwo :
    {n : ℕ} → (hn : 1 ≤ n) → D8PowQ8 n ≃* ExtraspecialMinusTwo n
  | 0, hn => by omega
  | 1, _ => ExtraspecialMinusTwo.mulEquivQuaternionGroupTwo.symm
  | k + 2, _ => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let ih := d8PowQ8MulEquivExtraspecialMinusTwo (by omega : 1 ≤ k + 1)
      have hEk := isExtraspecialPGroup_iff.mp
        (ExtraspecialMinusTwo.isExtraspecialPGroup (by omega : 1 ≤ k + 1))
      let eR := (ExtraspecialMinusTwo.mulEquivCentralProductSucc (by omega : 1 ≤ k + 1)).trans
        (centralProductSymmMulEquiv (le_refl _) (le_refl _)
          (ExtraspecialMinusTwo.centerEquivPlusOne (k + 1)))
      exact ((d8PowQ8SuccMulEquiv (by omega : 1 ≤ k + 1)).trans
        (centralProductMulEquivOfMulEquivOfOrderTwo hEk.2.2.2
          (le_refl _) (le_refl _) (le_refl _) (le_refl _)
          _ (ExtraspecialMinusTwo.centerEquivPlusOne (k + 1)).symm
          ExtraspecialPlus.mulEquivDihedralGroupFour.symm ih
          (centerRestrictionMulEquiv ExtraspecialPlus.mulEquivDihedralGroupFour.symm)
          (centerRestrictionMulEquiv ih) (fun _ ↦ rfl) (fun _ ↦ rfl))).trans eR.symm

/-- Canonical isomorphism $D_8^{\circ n} \circ C_4 \simeq_* E_n^0$ for every $n \ge 1$. -/
noncomputable def d8PowC4MulEquivAlmostExtraspecialTwo :
    {n : ℕ} → (hn : 1 ≤ n) → D8PowC4 n ≃* AlmostExtraspecialTwo n
  | 0, hn => by omega
  | m + 1, _ => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let eD := d8PowMulEquivExtraspecialPlusTwo (Nat.succ_pos m)
      have hZ4 : Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≤
          Subgroup.center (Multiplicative (ZMod 4)) := by rw [Subgroup.center_eq_top]; exact le_top
      change Group.CentralProduct _ _ _ ≃* _
      exact (centralProductMulEquivOfMulEquivOfOrderTwo (natCard_zpowers_primeSq 2)
        (le_refl _) hZ4 (le_refl _) hZ4 _ (AlmostExtraspecialTwo.centerEquivZModFour (m + 1))
        eD (MulEquiv.refl (Multiplicative (ZMod 4)))
        (centerRestrictionMulEquiv eD) (MulEquiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
        (AlmostExtraspecialTwo.mulEquivCentralProductZModFour (m + 1)).symm

/-- For every $n \ge 1$, the commutator subgroup of `D8PowC4 n` lies in its center and has
cardinality $2$. -/
theorem commutator_le_center_d8PowC4 {n : ℕ} (hn : 1 ≤ n) :
    commutator (D8PowC4 n) ≤ Subgroup.center (D8PowC4 n) := by
  let e := d8PowC4MulEquivAlmostExtraspecialTwo hn
  intro x hx; rw [Subgroup.mem_center_iff]; intro y; apply e.injective; rw [map_mul, map_mul]
  have hex : e x ∈ commutator (AlmostExtraspecialTwo n) := by
    rw [_root_.commutator_def, ← Subgroup.map_top_of_surjective e.toMonoidHom e.surjective,
      ← Subgroup.map_commutator]
    exact Subgroup.mem_map_of_mem _ hx
  rw [AlmostExtraspecialTwo.commutator_eq hn, Subgroup.mem_zpowers_iff] at hex
  obtain ⟨k, hk⟩ := hex; rw [← hk]
  exact (Commute.zpow_right
    (Subgroup.mem_center_iff.mp AlmostExtraspecialTwo.centralGen_mem_center (e y)) k).eq

theorem natCard_commutator_d8PowC4 {n : ℕ} (hn : 1 ≤ n) :
    Nat.card ↥(commutator (D8PowC4 n)) = 2 := by
  let e := d8PowC4MulEquivAlmostExtraspecialTwo hn
  have hmap : (commutator (D8PowC4 n)).map e.toMonoidHom =
      commutator (AlmostExtraspecialTwo n) := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective]
  rw [← AlmostExtraspecialTwo.natCard_commutator hn, ← hmap]
  exact Nat.card_congr
    (Subgroup.equivMapOfInjective (commutator (D8PowC4 n)) e.toMonoidHom e.injective).toEquiv

/-- Canonical isomorphism between $Z(D_8)$ and $[D_8^{\circ n} \circ C_4, D_8^{\circ n} \circ C_4]$
for $n \ge 1$. -/
noncomputable def centerIsoCommutatorD8PowC4 {n : ℕ} (hn : 1 ≤ n) :
    ↥(Subgroup.center (DihedralGroup 4)) ≃* ↥(commutator (D8PowC4 n)) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (primeOrderMulEquivZModAux
    (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_dihedralGroup_four).2.2.2).trans
    (primeOrderMulEquivZModAux (natCard_commutator_d8PowC4 hn)).symm

/-- Canonical step isomorphism
$D_8^{\circ (n+1)} \circ C_4 \simeq_* D_8^{\circ (n+1)} \circ C_4$. -/
noncomputable def d8PowC4SuccStepSymm (n : ℕ) :
    Group.CentralProduct (le_refl (Subgroup.center (D8Pow (n + 1))))
      (by rw [Subgroup.center_eq_top]; exact le_top) (d8PowC4StepTheta n) ≃*
      D8PowC4 (n + 1) :=
  show _ ≃* Group.CentralProduct _ _ _ from MulEquiv.refl _

/-- Step decomposition $D_8^{\circ (n+1)} \circ C_4 \simeq_* D_8 \circ (D_8^{\circ n} \circ C_4)$
for every $n \ge 1$. -/
noncomputable def d8PowC4SuccMulEquiv : {n : ℕ} → (hn : 1 ≤ n) →
    D8PowC4 (n + 1) ≃*
      Group.CentralProduct (le_refl (Subgroup.center (DihedralGroup 4)))
        (commutator_le_center_d8PowC4 hn) (centerIsoCommutatorD8PowC4 hn)
  | 0, hn => by omega
  | m + 1, hn => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hcomm_eq :=
        (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow (by omega : 1 ≤ m + 1))).2.2.1
      have hcomm_card := natCard_commutator_d8PowC4 hn
      have hDm1 := (isExtraspecialPGroup_iff.mp
        (isExtraspecialPGroup_d8Pow (by omega : 1 ≤ m + 1))).2.2.2
      have hDm2 := (isExtraspecialPGroup_iff.mp
        (isExtraspecialPGroup_d8Pow (by omega : 1 ≤ m + 2))).2.2.2
      have hZ₄ : Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≤
          Subgroup.center (Multiplicative (ZMod 4)) := by rw [Subgroup.center_eq_top]; exact le_top
      have hR : (Subgroup.center (D8Pow (m + 1))).map
          (Group.CentralProduct.inl (le_refl _) hZ₄ (d8PowC4StepTheta m)) =
          commutator (Group.CentralProduct (le_refl _) hZ₄ (d8PowC4StepTheta m)) := by
        refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
        · conv_lhs => arg 2; rw [← hcomm_eq]
          rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
          exact Subgroup.commutator_mono le_top le_top
        · exact (Nat.card_congr (Subgroup.equivMapOfInjective _ _
            (Group.CentralProduct.inl_injective _ _ (d8PowC4StepTheta m))).symm.toEquiv).trans <|
            hDm1.trans hcomm_card.symm
      change Group.CentralProduct _ _ _ ≃* _
      refine centralProductAssocOrderTwo (le_refl _) hZ₄ (commutator_le_center_d8PowC4 hn)
        hDm1 (natCard_zpowers_primeSq 2) hDm2 hcomm_card _ (d8PowC4StepTheta m) _ _
        (d8PowSuccStep m) (d8PowC4SuccStepSymm m) ?_
      rw [hR, _root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (d8PowC4SuccStepSymm m).surjective]

/-- Canonical isomorphism $He_p^{\circ n} \simeq_* E_n^+(p)$ for every prime $p$ and $n \ge 1$. -/
noncomputable def hePowMulEquivExtraspecialPlus {p : ℕ} [Fact p.Prime] :
    {n : ℕ} → (hn : 1 ≤ n) → HePow p n ≃* ExtraspecialPlus p n
  | 0, hn => by omega
  | 1, _ => by
      change TauCeti.HeisenbergGroup (ZMod p) ≃* _
      exact (ExtraspecialPlus.mulEquivHeisenbergGroup p).symm
  | k + 2, _ => by
      let _ : Group (iteratedCentralPowerPosBundle (TauCeti.HeisenbergGroup (ZMod p))
          isExtraspecialPGroup_heisenbergGroup_zmod k).1 :=
        (iteratedCentralPowerPosBundle (TauCeti.HeisenbergGroup (ZMod p))
          isExtraspecialPGroup_heisenbergGroup_zmod k).2.1
      let ih := hePowMulEquivExtraspecialPlus (p := p) (by omega : 1 ≤ k + 1)
      let e1 := (ExtraspecialPlus.mulEquivHeisenbergGroup p).symm
      let θ := (centerRestrictionMulEquiv e1).trans
        ((ExtraspecialPlus.centerEquiv p (k + 1) 1).symm.trans (centerRestrictionMulEquiv ih).symm)
      let eR := (ExtraspecialPlus.mulEquivCentralProductSucc p (k + 1)).trans
        (centralProductSymmMulEquiv (le_refl _) (le_refl _) (ExtraspecialPlus.centerEquiv p (k
            + 1) 1))
      let eMid := (centralProductMulEquivOfMulEquiv
        (le_refl _) (le_refl _) (le_refl _) (le_refl _)
        θ e1 ih (centerRestrictionMulEquiv e1) (centerRestrictionMulEquiv ih)
        (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
        (centralProductMulEquivOfThetaEq _ _
          (θ₂ := (ExtraspecialPlus.centerEquiv p (k + 1) 1).symm) (by ext z : 1; simp [θ]))
      change Group.CentralProduct _ _ _ ≃* _
      exact ((heisenbergCentralProductMulEquivOfCenterIso
        (le_refl (Subgroup.center (HePow p (k + 1))))
        (centerIsoOfPrimeOrder
          (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_heisenbergGroup_zmod).2.2.2
          (isExtraspecialPGroup_iff.mp
            (isExtraspecialPGroup_hePow (by omega : 1 ≤ k + 1))).2.2.2) θ).trans eMid).trans
        eR.symm

end CocycleModelEquivalences

end Papers.arxiv_2405_04141

end
