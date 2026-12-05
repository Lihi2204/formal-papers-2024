module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, William Cocke, Andrew
   Misseldine, Geetha Venkataraman, "Exponent-Critical Groups", arXiv:2401.07834,
   https://arxiv.org/abs/2401.07834, DOI: https://doi.org/10.1515/jgth-2024-0177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07834.ClassTwoPresentationDefs
public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup

import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Commutator

/-!
# Structure, Exponents, and Isomorphism Invariants of $2$-Generated Class-$2$ $p$-Groups

Building on `Papers.arxiv_2401_07834.ClassTwoPresentationDefs`, this module establishes the
$p$-group property, non-commutativity, derived subgroup of order $p$, abelianization
$\mathbb{Z}/p^\alpha\mathbb{Z} \times \mathbb{Z}/p^\beta\mathbb{Z}$, invariant factors,
power calculus, exponents, and pairwise non-isomorphism of the canonical odd-prime and $2$-group
parameter tuples (`Papers.arxiv_2401_07834.IsOddClassTwoParam`,
`Papers.arxiv_2401_07834.IsTwoClassTwoParam`) for
`Papers.arxiv_2401_07834.ClassTwoPresentedGroup p α β ρ σ`. The full existence and `∃!`
classification theorems are proved in `Papers.arxiv_2401_07834.ClassTwoPresentation`.

## Main declarations

* `Papers.arxiv_2401_07834.isPGroup_classTwoPresentedGroup`,
  `Papers.arxiv_2401_07834.not_isMulCommutative_classTwoPresentedGroup`,
  `Papers.arxiv_2401_07834.natCard_commutator_classTwoPresentedGroup`,
  `Papers.arxiv_2401_07834.classTwoAbelianizationMulEquiv`,
  `Papers.arxiv_2401_07834.exponent_classTwoPresentedGroup_of_rho_eq_zero`,
  `Papers.arxiv_2401_07834.exponent_classTwoPresentedGroup_of_rho_eq_one`.
* `Papers.arxiv_2401_07834.IsOddClassTwoParam`,
  `Papers.arxiv_2401_07834.IsTwoClassTwoParam`,
  `Papers.arxiv_2401_07834.oddClassTwoParam_eq_of_mulEquiv`,
  `Papers.arxiv_2401_07834.twoClassTwoParam_eq_of_mulEquiv`.

## Source correspondence

* `main.tex`, `\label{expcriticalpgrp_nc2}` (Theorem 4.2,
  lines 276–310): abelianization, exponents, and canonical parameter uniqueness for finite
  non-abelian $2$-generated $p$-groups of order $p^n$ with derived subgroup of order $p$.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2401_07834

/-! ### 3. Derived Subgroup, Abelianization, and Invariant Factors -/

/-- For $p$ prime and $\alpha, \beta \ge 1$, `ClassTwoPresentedGroup p α β ρ σ` is a $p$-group. -/
theorem isPGroup_classTwoPresentedGroup {p α β : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (ρ σ : ℕ) :
    IsPGroup p (ClassTwoPresentedGroup p α β ρ σ) := by
  have : Fact p.Prime := ⟨hp⟩
  exact IsPGroup.of_card (natCard_classTwoPresentedGroup hp hα hβ ρ σ)

/-- The commutator generator `classTwoComm` is nontrivial whenever $p$ is prime and
$\alpha, \beta \ge 1$. -/
theorem classTwoComm_ne_one {p α β : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hβ : 1 ≤ β) (ρ σ : ℕ) :
    classTwoComm p α β ρ σ ≠ 1 := by
  intro hc1
  have hinj := (classTwoNormalFormEquiv hp hα hβ ρ σ).injective
  have heq : classTwoNormalFormEquiv hp hα hβ ρ σ
      (⟨0, pow_pos hp.pos α⟩, ⟨0, pow_pos hp.pos β⟩, ⟨1, hp.one_lt⟩) =
      classTwoNormalFormEquiv hp hα hβ ρ σ
      (⟨0, pow_pos hp.pos α⟩, ⟨0, pow_pos hp.pos β⟩, ⟨0, hp.pos⟩) := by
    simp [hc1]
  exact one_ne_zero (congrArg (fun t : Fin (p ^ α) × Fin (p ^ β) × Fin p ↦ t.2.2.1) (hinj heq))

/-- For $p$ prime and $\alpha, \beta \ge 1$, `classTwoComm p α β ρ σ` has exact order $p$. -/
theorem orderOf_classTwoComm {p α β : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hβ : 1 ≤ β) (ρ σ : ℕ) :
    orderOf (classTwoComm p α β ρ σ) = p := by
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one (classTwoComm_pow_eq_one p α β ρ σ))
    with h1 | hp_eq
  · exact absurd (orderOf_eq_one_iff.mp h1) (classTwoComm_ne_one hp hα hβ ρ σ)
  · exact hp_eq

/-- For $p$ prime and $\alpha, \beta \ge 1$, `ClassTwoPresentedGroup p α β ρ σ` is non-abelian. -/
theorem not_isMulCommutative_classTwoPresentedGroup {p α β : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hβ : 1 ≤ β) (ρ σ : ℕ) :
    ¬ IsMulCommutative (ClassTwoPresentedGroup p α β ρ σ) := by
  intro hcomm
  have hc1 : classTwoComm p α β ρ σ = 1 := by
    rw [← commutatorElement_genA_genB, commutatorElement_eq_one_iff_commute]
    exact hcomm.1.comm (classTwoGenA p α β ρ σ) (classTwoGenB p α β ρ σ)
  exact classTwoComm_ne_one hp hα hβ ρ σ hc1

/-- The derived subgroup of `ClassTwoPresentedGroup p α β ρ σ` is the cyclic subgroup generated
by `classTwoComm`. -/
theorem commutator_classTwoPresentedGroup (p α β ρ σ : ℕ) :
    commutator (ClassTwoPresentedGroup p α β ρ σ) =
      Subgroup.zpowers (classTwoComm p α β ρ σ) := by
  set G := ClassTwoPresentedGroup p α β ρ σ
  set a := classTwoGenA p α β ρ σ; set b := classTwoGenB p α β ρ σ
  set c := classTwoComm p α β ρ σ
  let N : Subgroup G := Subgroup.zpowers c
  have hN_norm : N.Normal :=
    Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr (classTwoComm_mem_center p α β ρ σ))
  apply le_antisymm
  · have hcomm_ab : Commute (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) := by
      rw [commute_iff_eq, ← map_mul, ← map_mul]; apply QuotientGroup.eq.mpr
      have heq : (a * b)⁻¹ * (b * a) = c⁻¹ := by
        rw [show c = a⁻¹ * b⁻¹ * a * b from classTwoComm_def p α β ρ σ]; group
      rw [heq]; exact inv_mem (Subgroup.mem_zpowers c)
    have htop_q : Subgroup.closure ({QuotientGroup.mk' N a, QuotientGroup.mk' N b} :
        Set (G ⧸ N)) = ⊤ := by
      have hmap := congrArg (Subgroup.map (QuotientGroup.mk' N))
        (closure_classTwoGenA_genB p α β ρ σ)
      rwa [MonoidHom.map_closure, Set.image_pair,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] at hmap
    have : IsMulCommutative (G ⧸ N) := ⟨⟨fun x y ↦ by
      have hx : x ∈ Subgroup.closure ({QuotientGroup.mk' N a, QuotientGroup.mk' N b} : Set _) :=
        htop_q ▸ Subgroup.mem_top x
      have hy : y ∈ Subgroup.closure ({QuotientGroup.mk' N a, QuotientGroup.mk' N b} : Set _) :=
        htop_q ▸ Subgroup.mem_top y
      have hle1 : Subgroup.closure ({QuotientGroup.mk' N a, QuotientGroup.mk' N b} : Set _) ≤
          Subgroup.centralizer ({QuotientGroup.mk' N a, QuotientGroup.mk' N b} : Set _) := by
        rw [Subgroup.closure_le]; intro u hu; rcases Set.mem_insert_iff.mp hu with rfl | huB
        · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]; intro v hv
          rcases Set.mem_insert_iff.mp hv with rfl | hvB
          · rfl
          · rw [Set.mem_singleton_iff.mp hvB]; exact hcomm_ab.symm.eq
        · rw [Set.mem_singleton_iff.mp huB, SetLike.mem_coe, Subgroup.mem_centralizer_iff]
          intro v hv; rcases Set.mem_insert_iff.mp hv with rfl | hvB
          · exact hcomm_ab.eq
          · rw [Set.mem_singleton_iff.mp hvB]
      have hle2 : Subgroup.closure ({QuotientGroup.mk' N a, QuotientGroup.mk' N b} : Set _) ≤
          Subgroup.centralizer {x} := by
        rw [Subgroup.closure_le]; intro v hv; rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        intro _ hz; rw [Set.mem_singleton_iff.mp hz]
        exact (Subgroup.mem_centralizer_iff.mp (hle1 hx) v hv).symm
      exact Subgroup.mem_centralizer_iff.mp (hle2 hy) x rfl⟩⟩
    change commutator G ≤ N; rw [← QuotientGroup.ker_mk' N]
    exact Group.Abelianization.commutator_le_ker (QuotientGroup.mk' N)
  · change Subgroup.zpowers c ≤ commutator G
    rw [Subgroup.zpowers_le, show c = ⁅a, b⁆ from (commutatorElement_genA_genB p α β ρ σ).symm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

/-- For $p$ prime and $\alpha, \beta \ge 1$, the derived subgroup of
`ClassTwoPresentedGroup p α β ρ σ` has order $p$. -/
theorem natCard_commutator_classTwoPresentedGroup {p α β : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hβ : 1 ≤ β) (ρ σ : ℕ) :
    Nat.card (commutator (ClassTwoPresentedGroup p α β ρ σ)) = p := by
  have : Finite (ClassTwoPresentedGroup p α β ρ σ) := finite_classTwoPresentedGroup hp α β ρ σ
  rw [commutator_classTwoPresentedGroup, Nat.card_zpowers, orderOf_classTwoComm hp hα hβ ρ σ]

/-- `ClassTwoPresentedGroup p α β ρ σ` is generated by two elements. -/
theorem exists_closure_pair_classTwoPresentedGroup (p α β ρ σ : ℕ) :
    ∃ x y : ClassTwoPresentedGroup p α β ρ σ, Subgroup.closure ({x, y} : Set _) = ⊤ :=
  ⟨classTwoGenA p α β ρ σ, classTwoGenB p α β ρ σ, closure_classTwoGenA_genB p α β ρ σ⟩

/-- Homomorphism from `ClassTwoPresentedGroup p α β ρ σ` onto the abelianization target
`Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod (p ^ β))`. -/
def toAbelianizationProdHom (p α β ρ σ : ℕ) :
    ClassTwoPresentedGroup p α β ρ σ →*
      Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod (p ^ β)) := by
  let ga : Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod (p ^ β)) :=
    (Multiplicative.ofAdd 1, 1)
  let gb : Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod (p ^ β)) :=
    (1, Multiplicative.ofAdd 1)
  have hc1 : ga⁻¹ * gb⁻¹ * ga * gb = 1 := by ext <;> simp [ga, gb]
  refine classTwoLift ga gb (by rw [hc1, one_pow]) (by rw [hc1]; exact Commute.one_left _)
    (by rw [hc1]; exact Commute.one_left _) ?_ ?_
  · rw [hc1, one_pow]; ext
    · change Multiplicative.ofAdd (1 : ZMod (p ^ α)) ^ (p ^ α) = 1
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]; rfl
    · simp [ga]
  · rw [hc1, one_pow]; ext
    · simp [gb]
    · change Multiplicative.ofAdd (1 : ZMod (p ^ β)) ^ (p ^ β) = 1
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]; rfl

@[simp, grind =]
theorem toAbelianizationProdHom_normalForm (p α β ρ σ i j k : ℕ) :
    toAbelianizationProdHom p α β ρ σ
        (classTwoGenA p α β ρ σ ^ i * classTwoGenB p α β ρ σ ^ j *
          classTwoComm p α β ρ σ ^ k) =
      (Multiplicative.ofAdd (i : ZMod (p ^ α)), Multiplicative.ofAdd (j : ZMod (p ^ β))) := by
  simp only [toAbelianizationProdHom, map_mul, map_pow, classTwoLift_genA, classTwoLift_genB,
    classTwoLift_comm]
  have hc1 : ((Multiplicative.ofAdd (1 : ZMod (p ^ α)), (1 : Multiplicative (ZMod (p ^ β))))⁻¹ *
      ((1 : Multiplicative (ZMod (p ^ α))), Multiplicative.ofAdd (1 : ZMod (p ^ β)))⁻¹ *
      (Multiplicative.ofAdd 1, 1) * (1, Multiplicative.ofAdd 1)) = 1 := by ext <;> simp
  rw [hc1, one_pow, mul_one]; ext
  · change (Multiplicative.ofAdd (1 : ZMod (p ^ α)) ^ i) * 1 ^ j =
      Multiplicative.ofAdd (i : ZMod (p ^ α))
    rw [one_pow, mul_one, ← ofAdd_nsmul, nsmul_one]
  · change (1 : Multiplicative (ZMod (p ^ β))) ^ i * Multiplicative.ofAdd (1 : ZMod (p ^ β)) ^ j =
      Multiplicative.ofAdd (j : ZMod (p ^ β))
    rw [one_pow, one_mul, ← ofAdd_nsmul, nsmul_one]

/-- Canonical isomorphism from the abelianization of `ClassTwoPresentedGroup p α β ρ σ` onto
`Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod (p ^ β))`. -/
noncomputable def classTwoAbelianizationMulEquiv {p α β : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hβ : 1 ≤ β) (ρ σ : ℕ) :
    (ClassTwoPresentedGroup p α β ρ σ ⧸ commutator (ClassTwoPresentedGroup p α β ρ σ)) ≃*
      Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod (p ^ β)) := by
  have : Finite (ClassTwoPresentedGroup p α β ρ σ) := finite_classTwoPresentedGroup hp α β ρ σ
  have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ β) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let φ := QuotientGroup.lift (commutator (ClassTwoPresentedGroup p α β ρ σ))
    (toAbelianizationProdHom p α β ρ σ)
    (Group.Abelianization.commutator_le_ker (toAbelianizationProdHom p α β ρ σ))
  have hsurj : Function.Surjective φ := by
    rintro ⟨x, y⟩
    obtain ⟨ix, hix⟩ := (⟨(Multiplicative.toAdd x).val,
      ZMod.natCast_zmod_val (Multiplicative.toAdd x)⟩ :
        ∃ m : ℕ, (m : ZMod (p ^ α)) = Multiplicative.toAdd x)
    obtain ⟨jy, hjy⟩ := (⟨(Multiplicative.toAdd y).val,
      ZMod.natCast_zmod_val (Multiplicative.toAdd y)⟩ :
        ∃ m : ℕ, (m : ZMod (p ^ β)) = Multiplicative.toAdd y)
    refine ⟨QuotientGroup.mk' _ (classTwoGenA p α β ρ σ ^ ix * classTwoGenB p α β ρ σ ^ jy *
      classTwoComm p α β ρ σ ^ 0), ?_⟩
    change (toAbelianizationProdHom p α β ρ σ) (classTwoGenA p α β ρ σ ^ ix *
      classTwoGenB p α β ρ σ ^ jy * classTwoComm p α β ρ σ ^ 0) = (x, y)
    rw [toAbelianizationProdHom_normalForm, hix, hjy, ofAdd_toAdd, ofAdd_toAdd]
  have hcardQ : Nat.card (ClassTwoPresentedGroup p α β ρ σ ⧸
      commutator (ClassTwoPresentedGroup p α β ρ σ)) = p ^ (α + β) := by
    have hprod := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (commutator (ClassTwoPresentedGroup p α β ρ σ))
    rw [natCard_classTwoPresentedGroup hp hα hβ ρ σ,
      natCard_commutator_classTwoPresentedGroup hp hα hβ ρ σ, pow_succ] at hprod
    exact Nat.eq_of_mul_eq_mul_right hp.pos hprod.symm
  have hcardP : Nat.card (Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod (p ^ β))) =
      p ^ (α + β) := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, ← pow_add]
  exact MulEquiv.ofBijective φ (hsurj.bijective_of_nat_card_le (hcardQ.trans hcardP.symm).le)

/-- For $1 \le \beta \le \alpha$, the canonical invariant-factor chain of
`Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod (p ^ β))` is `[p ^ β, p ^ α]`. -/
theorem invariantFactors_abelianizationProd {p α β : ℕ} (hp : p.Prime)
    (hβ : 1 ≤ β) (hβα : β ≤ α) :
    have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : NeZero (p ^ β) := ⟨pow_ne_zero _ hp.ne_zero⟩
    CommGroup.invariantFactors
        (Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod (p ^ β))) =
      [p ^ β, p ^ α] := by
  have hα : 1 ≤ α := hβ.trans hβα
  have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ β) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine CommGroup.invariantFactors_eq_iff.mpr ?_
  refine ⟨AddCommGroup.isInvariantFactorChain_cons_cons_iff.mpr
    ⟨one_lt_pow' hp.one_lt (by omega), Nat.pow_dvd_pow p hβα,
      AddCommGroup.isInvariantFactorChain_singleton_iff.mpr (one_lt_pow' hp.one_lt (by omega))⟩,
    ?_⟩
  let eSwap : Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod (p ^ β)) ≃*
      (∀ i : Fin [p ^ β, p ^ α].length, Multiplicative (ZMod [p ^ β, p ^ α][i])) :=
    { toFun := fun xy i ↦ Fin.cases xy.2 (fun j ↦ Fin.cases xy.1 (fun k ↦ Fin.elim0 k) j) i
      invFun := fun f ↦ (f ⟨1, Nat.one_lt_succ_succ _⟩, f ⟨0, Nat.zero_lt_succ _⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      map_mul' := fun u v ↦ by ext i; fin_cases i <;> rfl }
  exact ⟨eSwap⟩

/-- For $1 \le \beta \le \alpha$, the abelianization of `ClassTwoPresentedGroup p α β ρ σ` has
exponent $p^\alpha$. -/
theorem exponent_quotient_commutator_classTwoPresentedGroup {p α β : ℕ} (hp : p.Prime)
    (hβ : 1 ≤ β) (hβα : β ≤ α) (ρ σ : ℕ) :
    Monoid.exponent
        (ClassTwoPresentedGroup p α β ρ σ ⧸ commutator (ClassTwoPresentedGroup p α β ρ σ)) =
      p ^ α := by
  have hα : 1 ≤ α := hβ.trans hβα
  have : Finite (ClassTwoPresentedGroup p α β ρ σ) := finite_classTwoPresentedGroup hp α β ρ σ
  have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ β) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Monoid.exponent_eq_of_mulEquiv (classTwoAbelianizationMulEquiv hp hα hβ ρ σ),
    ← CommGroup.getLastD_invariantFactors_eq_exponent,
    invariantFactors_abelianizationProd hp hβ hβα]
  rfl

/-! ### 4. Power Calculus, Exponents, and Separating Isomorphism Invariants -/

/-- Power formula in `ClassTwoPresentedGroup p α β ρ σ` for a normal-form word. -/
theorem normalForm_pow (p α β ρ σ i j k m : ℕ) :
    (classTwoGenA p α β ρ σ ^ i * classTwoGenB p α β ρ σ ^ j *
        classTwoComm p α β ρ σ ^ k) ^ m =
      classTwoGenA p α β ρ σ ^ (i * m) * classTwoGenB p α β ρ σ ^ (j * m) *
        (classTwoComm p α β ρ σ)⁻¹ ^ (i * j * m.choose 2) *
        classTwoComm p α β ρ σ ^ (k * m) := by
  set a := classTwoGenA p α β ρ σ; set b := classTwoGenB p α β ρ σ
  set c := classTwoComm p α β ρ σ
  have hc_cent := classTwoComm_mem_center p α β ρ σ
  have hcomm_ck : Commute (a ^ i * b ^ j) (c ^ k) :=
    Subgroup.mem_center_iff.mp (pow_mem hc_cent k) _
  rw [hcomm_ck.mul_pow, ← pow_mul c]
  have hba_eq : ⁅b ^ j, a ^ i⁆ = c⁻¹ ^ (i * j) := by
    have hca : Commute a ⁅a, b⁆ := by
      rw [commutatorElement_genA_genB]; exact (commute_classTwoComm_genA p α β ρ σ).symm
    have hcb : Commute b ⁅a, b⁆ := by
      rw [commutatorElement_genA_genB]; exact (commute_classTwoComm_genB p α β ρ σ).symm
    have h1 : ⁅a ^ i, b ^ j⁆ = c ^ (i * j) := by
      have ha_pow : ⁅a ^ i, b⁆ = ⁅a, b⁆ ^ i := (hca.commutatorElement_pow_left i).symm
      have hb_comp : Commute b ⁅a ^ i, b⁆ := ha_pow ▸ hcb.pow_right i
      rw [← hb_comp.commutatorElement_pow_right j, ha_pow, commutatorElement_genA_genB, pow_mul]
    rw [← commutatorElement_inv, h1, inv_pow]
  have hc_ai : Commute (a ^ i) ⁅b ^ j, a ^ i⁆ := by
    rw [hba_eq, commute_iff_eq]; exact Subgroup.mem_center_iff.mp (pow_mem (inv_mem hc_cent) _) _
  have hc_bj : Commute (b ^ j) ⁅b ^ j, a ^ i⁆ := by
    rw [hba_eq, commute_iff_eq]; exact Subgroup.mem_center_iff.mp (pow_mem (inv_mem hc_cent) _) _
  rw [hc_ai.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hc_bj m,
    ← pow_mul a, ← pow_mul b, hba_eq, ← pow_mul]

private lemma dvd_choose_prime_pow_two {p α : ℕ} (hp : p.Prime)
    (h : (Odd p ∧ 1 ≤ α) ∨ 2 ≤ α) : p ∣ (p ^ α).choose 2 := by
  rw [Nat.choose_two_right]
  rcases h with ⟨⟨m, hm⟩, hα⟩ | hα2
  · obtain ⟨t, ht⟩ := Odd.pow (n := α) ⟨m, hm⟩
    have hsub : p ^ α - 1 = 2 * t := by rw [ht]; omega
    rw [hsub, mul_comm (p ^ α) (2 * t), mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hα2
    rcases hp.eq_two_or_odd' with rfl | hp_odd
    · rw [show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by ring, mul_assoc,
        Nat.mul_div_cancel_left _ (by omega)]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero k)) _
    · obtain ⟨t, ht⟩ := hp_odd.pow (n := k + 2)
      have hsub : p ^ (k + 2) - 1 = 2 * t := by rw [ht]; omega
      rw [hsub, mul_comm (p ^ (k + 2)) (2 * t), mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
      exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t

/-- When $\rho = 0$ and $1 \le \beta \le \alpha$, `ClassTwoPresentedGroup p α β 0 σ` has exponent
$p^{\alpha + 1}$. -/
theorem exponent_classTwoPresentedGroup_of_rho_eq_zero {p α β : ℕ} (hp : p.Prime) (hβ : 1 ≤ β)
    (hβα : β ≤ α) (σ : ℕ) :
    Monoid.exponent (ClassTwoPresentedGroup p α β 0 σ) = p ^ (α + 1) := by
  have hα : 1 ≤ α := hβ.trans hβα
  set G := ClassTwoPresentedGroup p α β 0 σ
  set a := classTwoGenA p α β 0 σ; set b := classTwoGenB p α β 0 σ
  set c := classTwoComm p α β 0 σ
  have : Finite G := finite_classTwoPresentedGroup hp α β 0 σ
  have hcp : c ^ p = 1 := classTwoComm_pow_eq_one p α β 0 σ
  apply Nat.dvd_antisymm
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ ?_
    obtain ⟨⟨i, j, k⟩, rfl⟩ := normalFormMap_surjective hp 0 σ g
    rw [normalFormMap_apply, normalForm_pow]
    have ha1 : a ^ (i.1 * p ^ (α + 1)) = 1 := by
      rw [pow_succ, ← mul_assoc, mul_comm i.1, mul_assoc, pow_mul, classTwoGenA_pow_eq, pow_zero,
        pow_one, mul_comm (i.1 : ℕ) p, pow_mul, show classTwoComm p α β 0 σ ^ p = 1 from hcp,
        one_pow]
    have hb1 : b ^ (j.1 * p ^ (α + 1)) = 1 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hβα
      have hexp : j.1 * p ^ (β + d + 1) = p ^ β * (p * (j.1 * p ^ d)) := by
        rw [pow_add, pow_add, pow_one]; ring
      rw [hexp, pow_mul, classTwoGenB_pow_eq, ← pow_mul, mul_comm (p ^ σ) (p * (j.1 * p ^ d)),
        mul_assoc p (j.1 * p ^ d), pow_mul, show classTwoComm p (β + d) β 0 σ ^ p = 1 from hcp,
        one_pow]
    have hc1 : c⁻¹ ^ (i.1 * j.1 * (p ^ (α + 1)).choose 2) = 1 := by
      have hα2 : 2 ≤ α + 1 := by omega
      obtain ⟨q, hq⟩ := dvd_choose_prime_pow_two (α := α + 1) hp (Or.inr hα2)
      rw [hq, mul_comm p q, ← mul_assoc, mul_comm _ p, pow_mul, inv_pow, hcp, inv_one, one_pow]
    have hc2 : c ^ (k.1 * p ^ (α + 1)) = 1 := by
      rw [pow_succ, mul_comm (p ^ α) p, ← mul_assoc, mul_comm k.1 p, mul_assoc p k.1, pow_mul,
        hcp, one_pow]
    rw [ha1, hb1, hc1, hc2, one_mul, one_mul, one_mul]
  · have ha_pow_ne : a ^ (p ^ α) ≠ 1 := by
      rw [classTwoGenA_pow_eq, pow_zero, pow_one]; exact classTwoComm_ne_one hp hα hβ 0 σ
    have ha_pow_eq : a ^ (p ^ (α + 1)) = 1 := by
      rw [pow_succ, pow_mul, classTwoGenA_pow_eq, pow_zero, pow_one, hcp]
    have hord_a : orderOf a = p ^ (α + 1) := by
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one ha_pow_eq)
      have hk_gt : ¬ k ≤ α := fun hle ↦ ha_pow_ne (by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [show a ^ p ^ α = a ^ (p ^ k * p ^ d) by rw [← pow_add, ← hd], pow_mul, ← hk_eq,
          pow_orderOf_eq_one, one_pow])
      rw [hk_eq, show k = α + 1 by omega]
    rw [← hord_a]; exact Monoid.order_dvd_exponent a

/-- When $\rho = 1$, $1 \le \beta \le \alpha$, `(Odd p ∧ 1 ≤ α) ∨ 2 ≤ α`, and
`σ = 1 ∨ β < α`, `ClassTwoPresentedGroup p α β 1 σ` has exponent $p^\alpha$. -/
theorem exponent_classTwoPresentedGroup_of_rho_eq_one {p α β σ : ℕ} (hp : p.Prime)
    (hβ : 1 ≤ β) (hβα : β ≤ α) (hpa : (Odd p ∧ 1 ≤ α) ∨ 2 ≤ α) (hσ : σ = 1 ∨ β < α) :
    Monoid.exponent (ClassTwoPresentedGroup p α β 1 σ) = p ^ α := by
  set G := ClassTwoPresentedGroup p α β 1 σ
  set a := classTwoGenA p α β 1 σ; set b := classTwoGenB p α β 1 σ
  set c := classTwoComm p α β 1 σ
  have : Finite G := finite_classTwoPresentedGroup hp α β 1 σ
  have hcp : c ^ p = 1 := classTwoComm_pow_eq_one p α β 1 σ
  apply Nat.dvd_antisymm
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ ?_
    obtain ⟨⟨i, j, k⟩, rfl⟩ := normalFormMap_surjective hp 1 σ g
    rw [normalFormMap_apply, normalForm_pow]
    have ha1 : a ^ (i.1 * p ^ α) = 1 := by
      rw [mul_comm, pow_mul, classTwoGenA_pow_eq, pow_one, hcp, one_pow]
    have hb1 : b ^ (j.1 * p ^ α) = 1 := by
      rcases hσ with rfl | hlt
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hβα
        rw [show j.1 * p ^ (β + d) = p ^ β * (j.1 * p ^ d) by rw [pow_add]; ring,
          pow_mul, classTwoGenB_pow_eq, pow_one, hcp, one_pow]
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
        have hexp : j.1 * p ^ α = p ^ β * (p * (j.1 * p ^ d)) := by
          rw [hd, Nat.succ_eq_add_one, pow_add, pow_add, pow_one]; ring
        rw [hexp, pow_mul, classTwoGenB_pow_eq, ← pow_mul, mul_comm (p ^ σ) (p * (j.1 * p ^ d)),
          mul_assoc p (j.1 * p ^ d), pow_mul, show classTwoComm p α β 1 σ ^ p = 1 from hcp,
          one_pow]
    have hc1 : c⁻¹ ^ (i.1 * j.1 * (p ^ α).choose 2) = 1 := by
      obtain ⟨q, hq⟩ := dvd_choose_prime_pow_two hp hpa
      rw [hq, mul_comm p q, ← mul_assoc, mul_comm _ p, pow_mul, inv_pow, hcp, inv_one, one_pow]
    have hc2 : c ^ (k.1 * p ^ α) = 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hβ.trans hβα)
      rw [pow_succ, mul_comm (p ^ m) p, ← mul_assoc, mul_comm k.1 p, mul_assoc p k.1, pow_mul,
        hcp, one_pow]
    rw [ha1, hb1, hc1, hc2, one_mul, one_mul, one_mul]
  · rw [← exponent_quotient_commutator_classTwoPresentedGroup hp hβ hβα 1 σ]
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun q ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) q
    rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]

private lemma exists_pow_beta_mem_commutator_ne_one_of_one_zero {p α β : ℕ} (hp : p.Prime)
    (hα : 1 ≤ α) (hβ : 1 ≤ β) :
    ∃ g : ClassTwoPresentedGroup p α β 1 0,
      g ^ (p ^ β) ∈ commutator (ClassTwoPresentedGroup p α β 1 0) ∧ g ^ (p ^ β) ≠ 1 :=
  ⟨classTwoGenB p α β 1 0,
    by rw [classTwoGenB_pow_eq, pow_zero, pow_one, commutator_classTwoPresentedGroup]
       exact Subgroup.mem_zpowers _,
    by rw [classTwoGenB_pow_eq, pow_zero, pow_one]; exact classTwoComm_ne_one hp hα hβ 1 0⟩

private lemma forall_pow_beta_mem_commutator_eq_one_of_one_one {p α β : ℕ} (hp : p.Prime)
    (hβ : 1 ≤ β) (hlt : β < α) :
    ∀ g : ClassTwoPresentedGroup p α β 1 1,
      g ^ (p ^ β) ∈ commutator (ClassTwoPresentedGroup p α β 1 1) → g ^ (p ^ β) = 1 := by
  set a := classTwoGenA p α β 1 1; set b := classTwoGenB p α β 1 1
  set c := classTwoComm p α β 1 1
  have hcp : c ^ p = 1 := classTwoComm_pow_eq_one p α β 1 1
  intro g hg; obtain ⟨⟨i, j, k⟩, rfl⟩ := normalFormMap_surjective hp 1 1 g
  rw [normalFormMap_apply] at hg ⊢
  have hproj : toAbelianizationProdHom p α β 1 1 ((a ^ i.1 * b ^ j.1 * c ^ k.1) ^ (p ^ β)) = 1 :=
    Group.Abelianization.commutator_le_ker (toAbelianizationProdHom p α β 1 1) hg
  rw [map_pow, toAbelianizationProdHom_normalForm] at hproj
  have hfst :=
    congrArg (fun x : Multiplicative (ZMod (p ^ α)) × _ ↦ Multiplicative.toAdd x.1) hproj
  change p ^ β • (i.1 : ZMod (p ^ α)) = 0 at hfst
  rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hfst
  have hp_dvd_i : p ∣ i.1 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hsplit : p ^ β * p ∣ p ^ α := by
      rw [hd, Nat.succ_eq_add_one, pow_add, pow_add, pow_one]; exact dvd_mul_right _ _
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos β)).mp (dvd_trans hsplit hfst)
  rw [normalForm_pow]
  have ha1 : a ^ (i.1 * p ^ β) = 1 := by
    obtain ⟨q, hq⟩ := hfst
    rw [mul_comm i.1, hq, pow_mul, classTwoGenA_pow_eq, pow_one, hcp, one_pow]
  have hb1 : b ^ (j.1 * p ^ β) = 1 := by
    rw [mul_comm, pow_mul, classTwoGenB_pow_eq, pow_one, hcp, one_pow]
  have hc1 : c⁻¹ ^ (i.1 * j.1 * (p ^ β).choose 2) = 1 := by
    obtain ⟨q, hq⟩ := hp_dvd_i
    rw [show i.1 * j.1 * (p ^ β).choose 2 = p * (q * j.1 * (p ^ β).choose 2) by rw [hq]; ring,
      pow_mul, inv_pow, hcp, inv_one, one_pow]
  have hc2 : c ^ (k.1 * p ^ β) = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hβ
    rw [pow_succ, mul_comm (p ^ m) p, ← mul_assoc, mul_comm k.1 p, mul_assoc p k.1, pow_mul,
      hcp, one_pow]
  rw [ha1, hb1, hc1, hc2, one_mul, one_mul, one_mul]

private lemma forall_sq_eq_one_mem_commutator_two_zero_zero :
    ∀ g : ClassTwoPresentedGroup 2 1 1 0 0,
      g ^ 2 = 1 → g ∈ commutator (ClassTwoPresentedGroup 2 1 1 0 0) := by
  set a := classTwoGenA 2 1 1 0 0; set b := classTwoGenB 2 1 1 0 0
  set c := classTwoComm 2 1 1 0 0
  have hc2 : c ^ 2 = 1 := classTwoComm_pow_eq_one 2 1 1 0 0
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by simpa [sq] using hc2)
  have hc_ne1 : c ≠ 1 := classTwoComm_ne_one Nat.prime_two le_rfl le_rfl 0 0
  intro g hg2; obtain ⟨⟨i, j, k⟩, rfl⟩ := normalFormMap_surjective Nat.prime_two 0 0 g
  rw [normalFormMap_apply] at hg2 ⊢
  rw [normalForm_pow, Nat.choose_self, mul_one, hcinv] at hg2
  have ha2 : a ^ (i.1 * 2) = c ^ i.1 := by
    rw [mul_comm, pow_mul, show a ^ 2 = c from by simpa using classTwoGenA_pow_eq 2 1 1 0 0]
  have hb2 : b ^ (j.1 * 2) = c ^ j.1 := by
    rw [mul_comm, pow_mul, show b ^ 2 = c from by simpa using classTwoGenB_pow_eq 2 1 1 0 0]
  have hck2 : c ^ (k.1 * 2) = 1 := by rw [mul_comm, pow_mul, hc2, one_pow]
  rw [ha2, hb2, hck2, mul_one, ← pow_add, ← pow_add] at hg2
  have hij_lt : i.1 < 2 ∧ j.1 < 2 := ⟨by simpa using i.2, by simpa using j.2⟩
  rcases hij_lt with ⟨hi2, hj2⟩
  interval_cases h_i : i.1 <;> interval_cases h_j : j.1
  · simp only [pow_zero, one_mul, commutator_classTwoPresentedGroup]
    exact Subgroup.zpow_mem_zpowers c k.1
  · simp only [zero_add] at hg2; rw [show 1 + 0 * 1 = 1 from rfl, pow_one] at hg2
    exact absurd hg2 hc_ne1
  · simp only [add_zero, mul_zero, pow_one] at hg2; exact absurd hg2 hc_ne1
  · have h3 : c ^ 3 = c := by rw [show 3 = 2 + 1 from rfl, pow_add, hc2, one_mul, pow_one]
    rw [show 1 + 1 + 1 * 1 = 3 from rfl, h3] at hg2; exact absurd hg2 hc_ne1

private lemma exists_sq_eq_one_not_mem_commutator_two_one_one :
    ∃ g : ClassTwoPresentedGroup 2 1 1 1 1,
      g ^ 2 = 1 ∧ g ∉ commutator (ClassTwoPresentedGroup 2 1 1 1 1) := by
  refine ⟨classTwoGenA 2 1 1 1 1, ?_, fun hmem ↦ ?_⟩
  · simpa [classTwoComm_pow_eq_one 2 1 1 1 1] using classTwoGenA_pow_eq 2 1 1 1 1
  · have hproj : classTwoGenA 2 1 1 1 1 ∈ (toAbelianizationProdHom 2 1 1 1 1).ker :=
      Group.Abelianization.commutator_le_ker (toAbelianizationProdHom 2 1 1 1 1) hmem
    rw [MonoidHom.mem_ker, show toAbelianizationProdHom 2 1 1 1 1 (classTwoGenA 2 1 1 1 1) =
        (Multiplicative.ofAdd 1, 1) from by
      simpa using toAbelianizationProdHom_normalForm 2 1 1 1 1 1 0 0] at hproj
    exact one_ne_zero (congrArg
      (fun x : Multiplicative (ZMod 2) × _ ↦ Multiplicative.toAdd x.1) hproj)

/-! ### 5. Canonical Parameter Predicates and Parameter Uniqueness -/

/-- Canonical parameter tuples $(\alpha, \beta, \rho, \sigma)$ classifying finite non-abelian
$2$-generated $p$-groups of order $p^n$ with $|P'| = p$ when $p$ is an odd prime:
* `1 ≤ β < α` with `(ρ, σ) ∈ {(0, 1), (1, 1), (1, 0)}`, or
* `1 ≤ α = β` with `(ρ, σ) ∈ {(0, 1), (1, 1)}`,
together with $\alpha + \beta + 1 = n$ (equivalently $\alpha + \beta = n - 1$). -/
def IsOddClassTwoParam (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  q.1 + q.2.1 + 1 = n ∧
    ((1 ≤ q.2.1 ∧ q.2.1 < q.1 ∧
        ((q.2.2.1 = 0 ∧ q.2.2.2 = 1) ∨ (q.2.2.1 = 1 ∧ q.2.2.2 = 1) ∨
         (q.2.2.1 = 1 ∧ q.2.2.2 = 0))) ∨
     (1 ≤ q.1 ∧ q.1 = q.2.1 ∧ ((q.2.2.1 = 0 ∧ q.2.2.2 = 1) ∨ (q.2.2.1 = 1 ∧ q.2.2.2 = 1))))

/-- Definitional unfolding of `Papers.arxiv_2401_07834.IsOddClassTwoParam`. -/
theorem isOddClassTwoParam_def (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) :
    IsOddClassTwoParam n q =
      (q.1 + q.2.1 + 1 = n ∧
        ((1 ≤ q.2.1 ∧ q.2.1 < q.1 ∧
            ((q.2.2.1 = 0 ∧ q.2.2.2 = 1) ∨ (q.2.2.1 = 1 ∧ q.2.2.2 = 1) ∨
             (q.2.2.1 = 1 ∧ q.2.2.2 = 0))) ∨
         (1 ≤ q.1 ∧ q.1 = q.2.1 ∧
            ((q.2.2.1 = 0 ∧ q.2.2.2 = 1) ∨ (q.2.2.1 = 1 ∧ q.2.2.2 = 1))))) := by rfl

@[simp, grind =]
theorem isOddClassTwoParam_iff {n α β ρ σ : ℕ} :
    IsOddClassTwoParam n (α, β, ρ, σ) ↔
      α + β + 1 = n ∧
        ((1 ≤ β ∧ β < α ∧ ((ρ = 0 ∧ σ = 1) ∨ (ρ = 1 ∧ σ = 1) ∨ (ρ = 1 ∧ σ = 0))) ∨
         (1 ≤ α ∧ α = β ∧ ((ρ = 0 ∧ σ = 1) ∨ (ρ = 1 ∧ σ = 1)))) := by rfl

/-- Every canonical odd-prime parameter tuple satisfies $1 \le \beta \le \alpha$,
$\alpha + \beta = n - 1$, $\rho \le 1$, and $\sigma \le 1$. -/
theorem IsOddClassTwoParam.bounds {n : ℕ} {q : ℕ × ℕ × ℕ × ℕ} (hq : IsOddClassTwoParam n q) :
    1 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧ q.1 + q.2.1 = n - 1 ∧ q.2.2.1 ≤ 1 ∧ q.2.2.2 ≤ 1 := by
  rcases q with ⟨α, β, ρ, σ⟩; rcases hq with ⟨hn, hcases⟩; omega

/-- Canonical parameter tuples $(\alpha, \beta, \rho, \sigma)$ classifying finite non-abelian
$2$-generated $2$-groups of order $2^n$ with $|P'| = 2$:
* `1 ≤ β < α` with `(ρ, σ) ∈ {(0, 1), (1, 1), (1, 0)}`, or
* `1 < α = β` with `(ρ, σ) ∈ {(0, 1), (1, 1)}`, or
* `(α, β) = (1, 1)` with `(ρ, σ) ∈ {(0, 0), (1, 1)}`,
together with $\alpha + \beta + 1 = n$ (equivalently $\alpha + \beta = n - 1$). -/
def IsTwoClassTwoParam (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  q.1 + q.2.1 + 1 = n ∧
    ((1 ≤ q.2.1 ∧ q.2.1 < q.1 ∧
        ((q.2.2.1 = 0 ∧ q.2.2.2 = 1) ∨ (q.2.2.1 = 1 ∧ q.2.2.2 = 1) ∨
         (q.2.2.1 = 1 ∧ q.2.2.2 = 0))) ∨
     (1 < q.1 ∧ q.1 = q.2.1 ∧ ((q.2.2.1 = 0 ∧ q.2.2.2 = 1) ∨ (q.2.2.1 = 1 ∧ q.2.2.2 = 1))) ∨
     (q.1 = 1 ∧ q.2.1 = 1 ∧ ((q.2.2.1 = 0 ∧ q.2.2.2 = 0) ∨ (q.2.2.1 = 1 ∧ q.2.2.2 = 1))))

/-- Definitional unfolding of `Papers.arxiv_2401_07834.IsTwoClassTwoParam`. -/
theorem isTwoClassTwoParam_def (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) :
    IsTwoClassTwoParam n q =
      (q.1 + q.2.1 + 1 = n ∧
        ((1 ≤ q.2.1 ∧ q.2.1 < q.1 ∧
            ((q.2.2.1 = 0 ∧ q.2.2.2 = 1) ∨ (q.2.2.1 = 1 ∧ q.2.2.2 = 1) ∨
             (q.2.2.1 = 1 ∧ q.2.2.2 = 0))) ∨
         (1 < q.1 ∧ q.1 = q.2.1 ∧
            ((q.2.2.1 = 0 ∧ q.2.2.2 = 1) ∨ (q.2.2.1 = 1 ∧ q.2.2.2 = 1))) ∨
         (q.1 = 1 ∧ q.2.1 = 1 ∧
            ((q.2.2.1 = 0 ∧ q.2.2.2 = 0) ∨ (q.2.2.1 = 1 ∧ q.2.2.2 = 1))))) := by
  rfl

@[simp, grind =]
theorem isTwoClassTwoParam_iff {n α β ρ σ : ℕ} :
    IsTwoClassTwoParam n (α, β, ρ, σ) ↔
      α + β + 1 = n ∧
        ((1 ≤ β ∧ β < α ∧ ((ρ = 0 ∧ σ = 1) ∨ (ρ = 1 ∧ σ = 1) ∨ (ρ = 1 ∧ σ = 0))) ∨
         (1 < α ∧ α = β ∧ ((ρ = 0 ∧ σ = 1) ∨ (ρ = 1 ∧ σ = 1))) ∨
         (α = 1 ∧ β = 1 ∧ ((ρ = 0 ∧ σ = 0) ∨ (ρ = 1 ∧ σ = 1)))) := by rfl

/-- Every canonical $2$-group parameter tuple satisfies $1 \le \beta \le \alpha$,
$\alpha + \beta = n - 1$, $\rho \le 1$, and $\sigma \le 1$. -/
theorem IsTwoClassTwoParam.bounds {n : ℕ} {q : ℕ × ℕ × ℕ × ℕ} (hq : IsTwoClassTwoParam n q) :
    1 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧ q.1 + q.2.1 = n - 1 ∧ q.2.2.1 ≤ 1 ∧ q.2.2.2 ≤ 1 := by
  rcases q with ⟨α, β, ρ, σ⟩; rcases hq with ⟨hn, hcases⟩; omega

private def quotientCommutatorMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    (G₁ ⧸ commutator G₁) ≃* (G₂ ⧸ commutator G₂) :=
  QuotientGroup.congr (commutator G₁) (commutator G₂) e (by
    rw [commutator_def, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective])

private lemma alpha_beta_eq_of_mulEquiv {p α₁ β₁ ρ₁ σ₁ α₂ β₂ ρ₂ σ₂ : ℕ} (hp : p.Prime)
    (hβ₁ : 1 ≤ β₁) (hβα₁ : β₁ ≤ α₁) (hβ₂ : 1 ≤ β₂) (hβα₂ : β₂ ≤ α₂)
    (e : ClassTwoPresentedGroup p α₁ β₁ ρ₁ σ₁ ≃* ClassTwoPresentedGroup p α₂ β₂ ρ₂ σ₂) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  have hα₁ : 1 ≤ α₁ := hβ₁.trans hβα₁; have hα₂ : 1 ≤ α₂ := hβ₂.trans hβα₂
  have : Finite (ClassTwoPresentedGroup p α₁ β₁ ρ₁ σ₁) :=
    finite_classTwoPresentedGroup hp α₁ β₁ ρ₁ σ₁
  have : Finite (ClassTwoPresentedGroup p α₂ β₂ ρ₂ σ₂) :=
    finite_classTwoPresentedGroup hp α₂ β₂ ρ₂ σ₂
  let eAb := (classTwoAbelianizationMulEquiv hp hα₁ hβ₁ ρ₁ σ₁).symm.trans
    ((quotientCommutatorMulEquiv e).trans (classTwoAbelianizationMulEquiv hp hα₂ hβ₂ ρ₂ σ₂))
  have hcard : Nat.card (Multiplicative (ZMod (p ^ α₁)) × Multiplicative (ZMod (p ^ β₁))) =
      Nat.card (Multiplicative (ZMod (p ^ α₂)) × Multiplicative (ZMod (p ^ β₂))) :=
    Nat.card_congr eAb.toEquiv
  have hexp : Monoid.exponent (Multiplicative (ZMod (p ^ α₁)) × Multiplicative (ZMod (p ^ β₁))) =
      Monoid.exponent (Multiplicative (ZMod (p ^ α₂)) × Multiplicative (ZMod (p ^ β₂))) :=
    Monoid.exponent_eq_of_mulEquiv eAb
  have hα_eq : α₁ = α₂ := Nat.pow_right_injective hp.two_le <|
    ((Monoid.exponent_eq_of_mulEquiv (classTwoAbelianizationMulEquiv hp hα₁ hβ₁ ρ₁ σ₁)).symm.trans
      (exponent_quotient_commutator_classTwoPresentedGroup hp hβ₁ hβα₁ ρ₁ σ₁)).symm.trans <|
      hexp.trans ((Monoid.exponent_eq_of_mulEquiv
        (classTwoAbelianizationMulEquiv hp hα₂ hβ₂ ρ₂ σ₂)).symm.trans
        (exponent_quotient_commutator_classTwoPresentedGroup hp hβ₂ hβα₂ ρ₂ σ₂))
  have : NeZero (p ^ α₁) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ β₁) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ α₂) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ β₂) := ⟨pow_ne_zero _ hp.ne_zero⟩
  simp only [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    ← pow_add] at hcard
  have hsum := Nat.pow_right_injective hp.two_le hcard
  exact ⟨hα_eq, by omega⟩

private lemma map_mem_commutator {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    {x : G₁} (hx : x ∈ commutator G₁) : e x ∈ commutator G₂ := by
  have hmap : Subgroup.map e.toMonoidHom (commutator G₁) = commutator G₂ := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective]
  rw [← hmap]; exact ⟨x, hx, rfl⟩

private lemma rho_sigma_eq_of_lt {p α β ρ₁ σ₁ ρ₂ σ₂ : ℕ} (hp : p.Prime) (hβ : 1 ≤ β)
    (hlt : β < α)
    (h₁ : (ρ₁ = 0 ∧ σ₁ = 1) ∨ (ρ₁ = 1 ∧ σ₁ = 1) ∨ (ρ₁ = 1 ∧ σ₁ = 0))
    (h₂ : (ρ₂ = 0 ∧ σ₂ = 1) ∨ (ρ₂ = 1 ∧ σ₂ = 1) ∨ (ρ₂ = 1 ∧ σ₂ = 0))
    (e : ClassTwoPresentedGroup p α β ρ₁ σ₁ ≃* ClassTwoPresentedGroup p α β ρ₂ σ₂) :
    ρ₁ = ρ₂ ∧ σ₁ = σ₂ := by
  have hα2 : 2 ≤ α := by omega
  have hβα : β ≤ α := hlt.le
  have hexp_eq := Monoid.exponent_eq_of_mulEquiv e
  have hpow_ne : p ^ (α + 1) ≠ p ^ α := (Nat.pow_right_injective hp.two_le).ne (by omega)
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rw [exponent_classTwoPresentedGroup_of_rho_eq_zero hp hβ hβα,
      exponent_classTwoPresentedGroup_of_rho_eq_one hp hβ hβα (Or.inr hα2)
        (Or.inl rfl)] at hexp_eq
    exact absurd hexp_eq hpow_ne
  · rw [exponent_classTwoPresentedGroup_of_rho_eq_zero hp hβ hβα,
      exponent_classTwoPresentedGroup_of_rho_eq_one hp hβ hβα (Or.inr hα2)
        (Or.inr hlt)] at hexp_eq
    exact absurd hexp_eq hpow_ne
  · rw [exponent_classTwoPresentedGroup_of_rho_eq_one hp hβ hβα (Or.inr hα2) (Or.inl rfl),
      exponent_classTwoPresentedGroup_of_rho_eq_zero hp hβ hβα] at hexp_eq
    exact absurd hexp_eq.symm hpow_ne
  · exact ⟨rfl, rfl⟩
  · obtain ⟨g, hg_mem, hg_ne⟩ :=
      exists_pow_beta_mem_commutator_ne_one_of_one_zero (α := α) hp (by omega) hβ
    have hg'_eq1 := forall_pow_beta_mem_commutator_eq_one_of_one_one hp hβ hlt (e.symm g)
      (by rw [← map_pow]; exact map_mem_commutator e.symm hg_mem)
    rw [← map_pow] at hg'_eq1
    exact absurd (e.symm.injective (hg'_eq1.trans (map_one e.symm).symm)) hg_ne
  · rw [exponent_classTwoPresentedGroup_of_rho_eq_one hp hβ hβα (Or.inr hα2) (Or.inr hlt),
      exponent_classTwoPresentedGroup_of_rho_eq_zero hp hβ hβα] at hexp_eq
    exact absurd hexp_eq.symm hpow_ne
  · obtain ⟨g, hg_mem, hg_ne⟩ :=
      exists_pow_beta_mem_commutator_ne_one_of_one_zero (α := α) hp (by omega) hβ
    have hg'_eq1 := forall_pow_beta_mem_commutator_eq_one_of_one_one hp hβ hlt (e g)
      (by rw [← map_pow]; exact map_mem_commutator e hg_mem)
    rw [← map_pow] at hg'_eq1
    exact absurd (e.injective (hg'_eq1.trans (map_one e).symm)) hg_ne
  · exact ⟨rfl, rfl⟩

/-- Pairwise non-isomorphism of distinct canonical odd-prime presentations: if two parameter
tuples satisfying `Papers.arxiv_2401_07834.IsOddClassTwoParam` yield isomorphic groups for an
odd prime $p$, then their orders and parameter tuples coincide. -/
theorem oddClassTwoParam_eq_of_mulEquiv {p n₁ n₂ : ℕ} {q₁ q₂ : ℕ × ℕ × ℕ × ℕ}
    (hp : p.Prime) (hodd : Odd p) (hq₁ : IsOddClassTwoParam n₁ q₁)
    (hq₂ : IsOddClassTwoParam n₂ q₂)
    (e : ClassTwoPresentedGroup p q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 ≃*
      ClassTwoPresentedGroup p q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2) :
    n₁ = n₂ ∧ q₁ = q₂ := by
  rcases q₁ with ⟨α₁, β₁, ρ₁, σ₁⟩; rcases q₂ with ⟨α₂, β₂, ρ₂, σ₂⟩
  have hb₁ := hq₁.bounds; have hb₂ := hq₂.bounds
  obtain ⟨rfl, rfl⟩ := alpha_beta_eq_of_mulEquiv hp hb₁.1 hb₁.2.1 hb₂.1 hb₂.2.1 e
  obtain ⟨hn₁, hcases₁⟩ := isOddClassTwoParam_iff.mp hq₁
  obtain ⟨hn₂, hcases₂⟩ := isOddClassTwoParam_iff.mp hq₂
  refine ⟨hn₁.symm.trans hn₂, ?_⟩
  rcases hcases₁ with ⟨hβ, hlt, hc₁⟩ | ⟨hα, hαβ₁, hc₁⟩
  · rcases hcases₂ with ⟨_, _, hc₂⟩ | ⟨_, hαβ₂, _⟩
    · obtain ⟨rfl, rfl⟩ := rho_sigma_eq_of_lt hp hβ hlt hc₁ hc₂ e; rfl
    · omega
  · rcases hcases₂ with ⟨_, hlt, _⟩ | ⟨_, _, hc₂⟩
    · omega
    · have hexp_eq := Monoid.exponent_eq_of_mulEquiv e
      have hpow_ne : p ^ (α₁ + 1) ≠ p ^ α₁ := (Nat.pow_right_injective hp.two_le).ne (by omega)
      rcases hc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [exponent_classTwoPresentedGroup_of_rho_eq_zero hp hb₁.1 hb₁.2.1,
          exponent_classTwoPresentedGroup_of_rho_eq_one hp hb₁.1 hb₁.2.1 (Or.inl ⟨hodd, hα⟩)
            (Or.inl rfl)] at hexp_eq
        exact absurd hexp_eq hpow_ne
      · rw [exponent_classTwoPresentedGroup_of_rho_eq_one hp hb₁.1 hb₁.2.1 (Or.inl ⟨hodd, hα⟩)
            (Or.inl rfl),
          exponent_classTwoPresentedGroup_of_rho_eq_zero hp hb₁.1 hb₁.2.1] at hexp_eq
        exact absurd hexp_eq.symm hpow_ne
      · rfl

/-- Pairwise non-isomorphism of distinct canonical $2$-group presentations: if two parameter
tuples satisfying `Papers.arxiv_2401_07834.IsTwoClassTwoParam` yield isomorphic groups at
$p = 2$, then their orders and parameter tuples coincide. -/
theorem twoClassTwoParam_eq_of_mulEquiv {n₁ n₂ : ℕ} {q₁ q₂ : ℕ × ℕ × ℕ × ℕ}
    (hq₁ : IsTwoClassTwoParam n₁ q₁) (hq₂ : IsTwoClassTwoParam n₂ q₂)
    (e : ClassTwoPresentedGroup 2 q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 ≃*
      ClassTwoPresentedGroup 2 q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2) :
    n₁ = n₂ ∧ q₁ = q₂ := by
  rcases q₁ with ⟨α₁, β₁, ρ₁, σ₁⟩; rcases q₂ with ⟨α₂, β₂, ρ₂, σ₂⟩
  have hb₁ := hq₁.bounds; have hb₂ := hq₂.bounds
  obtain ⟨rfl, rfl⟩ := alpha_beta_eq_of_mulEquiv Nat.prime_two hb₁.1 hb₁.2.1 hb₂.1 hb₂.2.1 e
  obtain ⟨hn₁, hcases₁⟩ := isTwoClassTwoParam_iff.mp hq₁
  obtain ⟨hn₂, hcases₂⟩ := isTwoClassTwoParam_iff.mp hq₂
  refine ⟨hn₁.symm.trans hn₂, ?_⟩
  rcases hcases₁ with ⟨hβ, hlt, hc₁⟩ | ⟨hα_gt, hαβ₁, hc₁⟩ | ⟨hα1, hβ1, hc₁⟩
  · rcases hcases₂ with ⟨_, _, hc₂⟩ | ⟨_, hαβ₂, _⟩ | ⟨hα1', hβ1', _⟩
    · obtain ⟨rfl, rfl⟩ := rho_sigma_eq_of_lt Nat.prime_two hβ hlt hc₁ hc₂ e; rfl
    · omega
    · omega
  · rcases hcases₂ with ⟨_, hlt, _⟩ | ⟨_, _, hc₂⟩ | ⟨hα1', _, _⟩
    · omega
    · have hexp_eq := Monoid.exponent_eq_of_mulEquiv e
      have hpow_ne : 2 ^ (α₁ + 1) ≠ 2 ^ α₁ :=
        (Nat.pow_right_injective (by decide : 2 ≤ 2)).ne (by omega)
      rcases hc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [exponent_classTwoPresentedGroup_of_rho_eq_zero Nat.prime_two hb₁.1 hb₁.2.1,
          exponent_classTwoPresentedGroup_of_rho_eq_one Nat.prime_two hb₁.1 hb₁.2.1
            (Or.inr hα_gt) (Or.inl rfl)] at hexp_eq
        exact absurd hexp_eq hpow_ne
      · rw [exponent_classTwoPresentedGroup_of_rho_eq_one Nat.prime_two hb₁.1 hb₁.2.1
          (Or.inr hα_gt) (Or.inl rfl),
          exponent_classTwoPresentedGroup_of_rho_eq_zero Nat.prime_two hb₁.1 hb₁.2.1] at hexp_eq
        exact absurd hexp_eq.symm hpow_ne
      · rfl
    · omega
  · rcases hcases₂ with ⟨_, hlt, _⟩ | ⟨hα_gt, _, _⟩ | ⟨_, _, hc₂⟩
    · omega
    · omega
    · subst hα1; subst hβ1
      rcases hc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · obtain ⟨g, hg2, hg_not⟩ := exists_sq_eq_one_not_mem_commutator_two_one_one
        have hg'_mem := forall_sq_eq_one_mem_commutator_two_zero_zero (e.symm g)
          (by rw [← map_pow, hg2, map_one])
        exact absurd (by simpa using map_mem_commutator e hg'_mem) hg_not
      · obtain ⟨g, hg2, hg_not⟩ := exists_sq_eq_one_not_mem_commutator_two_one_one
        have hg'_mem := forall_sq_eq_one_mem_commutator_two_zero_zero (e g)
          (by rw [← map_pow, hg2, map_one])
        exact absurd (by simpa using map_mem_commutator e.symm hg'_mem) hg_not
      · rfl

end Papers.arxiv_2401_07834
