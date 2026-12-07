module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Czesław Bagiński, Kamil Zabielski, "The
   Modular Isomorphism Problem – the alternative perspective on counterexamples",
   arXiv:2406.01810 (v2), https://arxiv.org/abs/2406.01810, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.MaximalClass
public import Mathlib.GroupTheory.CommutingProbability
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2406_01810.DerivedCentralizerIdeal
public import Papers.arxiv_2406_01810.GroupStructure

import PaperLib.Data.Fintype.DoubleCount
import PaperLib.GroupTheory.Commutator.CommutingProbability
import PaperLib.GroupTheory.LatticeNormalReflection.MousaviDedekind
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.QuotientGroup.MulAut

/-!
# Proposition 8: Abelian Derived-Frattini Centralizer Invariance

We formalize Proposition 8 (`\label{prop}`, `arXiv:2406.01810v2`, lines 348–385) of Bagiński and
Zabielski under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`): if $G$ is a
finite $p$-group over a characteristic-$p$ field $F$ with $N = C_G(G' / \Phi(G'))$ abelian of
index $p$ in $G$, and $F[G] \simeq_F F[H]$ for a finite $p$-group $H$, then $M = C_H(H' /
\Phi(H'))$ is also abelian of index $p$ and $N \cong M$ (both in the unconditional finite-$p$-group
form and the paper's explicit $2$-generated form). The proof bypasses the flawed class-sum
argument in lines 368–383 via an exact commuting-pairs counting identity modulo
$M' = [M, M] \le \Phi(H')$.

See `Papers/arxiv-2406.01810/OddPrimeWitnesses.lean` for the Section 2 $p > 2$ construction and
concrete $p = 3$ joint non-vacuity witness, and `Papers/arxiv-2406.01810/ErrataDisproofs.lean` for
the Proposition 8 proof errata witness and line 387 $p = 2$ contrast.

## Main declarations

* `Papers.«arxiv-2406.01810».derivedFrattiniCentralizer_isMulCommutative_of_algEquiv`,
  `Papers.«arxiv-2406.01810».nonempty_mulEquiv_derivedFrattiniCentralizer_of_algEquiv`,
  `Papers.«arxiv-2406.01810».nonempty_mulEquiv_derivedFrattiniCentralizer_of_rank_two`:
  Proposition 8 (`\label{prop}`).

## Source correspondence

* `main.tex` (`arXiv:2406.01810v2`), lines 348–385
  (`\label{prop}`): `derivedFrattiniCentralizer_isMulCommutative_of_algEquiv`,
  `nonempty_mulEquiv_derivedFrattiniCentralizer_of_algEquiv`,
  `nonempty_mulEquiv_derivedFrattiniCentralizer_of_rank_two`.

## Formalization notes

* Proof of Proposition 8 (`arXiv:2406.01810v2`, lines 368–380): claims $\Phi(N) - Z(G)$ consists
  of $p$-th powers of non-central elements of $G$, and in $H = \langle h, y \rangle$ with
  $y \in M$ and $\Phi(M) \ne 1$ claims $y^p \notin \Phi(H') \implies y^p \notin Z(H)$ because
  $|H' \cap Z(H)| = p$ gives $H' \cap Z(H) \le \Phi(H')$. Refuted under all hypotheses of
  Proposition 8 by `errataG81_refutes_prop8_proof` in
  `Papers/arxiv-2406.01810/ErrataDisproofs.lean`.
-/

public section

open Subgroup
open scoped commutatorElement Pointwise

namespace Papers.arxiv_2406_01810

/-! ### 1. Exact Counting Formula and Proof of Proposition 8 (`\label{prop}`) -/

section Proposition8

private lemma finrank_quotient_commutator (F X : Type*) [Field F] [Group X] [Finite X] :
    Module.finrank F (MonoidAlgebra F X ⧸
        (MonoidAlgebra.leftSubgroupAugIdeal F (commutator X)).restrictScalars F) =
      (commutator X).index := by
  let _ := Fintype.ofFinite (X ⧸ commutator X)
  let e : (MonoidAlgebra F X ⧸
      (MonoidAlgebra.leftSubgroupAugIdeal F (commutator X)).restrictScalars F) ≃ₗ[F]
      (X ⧸ commutator X →₀ F) :=
    MonoidAlgebra.quotientLeftSubgroupAugIdealEquiv F (commutator X)
  rw [LinearEquiv.finrank_eq e,
    Module.finrank_eq_card_basis (Finsupp.basisSingleOne (ι := X ⧸ commutator X) (R := F)),
    ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]

private lemma natCard_commutator_eq_of_algEquiv {F G H : Type*} [Field F] [Group G] [Group H]
    [Finite G] [Finite H] (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    Nat.card ↥(commutator G) = Nat.card ↥(commutator H) := by
  let IG : Submodule F (MonoidAlgebra F G) :=
    (MonoidAlgebra.leftSubgroupAugIdeal F (commutator G)).restrictScalars F
  let IH : Submodule F (MonoidAlgebra F H) :=
    (MonoidAlgebra.leftSubgroupAugIdeal F (commutator H)).restrictScalars F
  have hmap : IG.map e.toLinearMap = IH := by
    ext w; rw [Submodule.mem_map]
    change (∃ x ∈ MonoidAlgebra.leftSubgroupAugIdeal F (commutator G), e x = w) ↔
      w ∈ MonoidAlgebra.leftSubgroupAugIdeal F (commutator H)
    exact ⟨fun ⟨x, hx, hxw⟩ ↦
        hxw ▸ (mem_leftSubgroupAugIdeal_commutator_iff_of_algEquiv e x).mpr hx,
      fun hw ↦ ⟨e.symm w,
        (mem_leftSubgroupAugIdeal_commutator_iff_of_algEquiv e.symm w).mpr hw,
        e.apply_symm_apply w⟩⟩
  have hidx_eq : (commutator G).index = (commutator H).index := by
    rw [← finrank_quotient_commutator F G, ← finrank_quotient_commutator F H]
    exact LinearEquiv.finrank_eq (Submodule.Quotient.equiv IG IH e.toLinearEquiv hmap)
  have hGmul := (commutator G).card_mul_index
  have hHmul := (commutator H).card_mul_index
  rw [natCard_eq_of_algEquiv e, hidx_eq] at hGmul
  exact Nat.eq_of_mul_eq_mul_right Subgroup.index_pos (hGmul.trans hHmul.symm)

private lemma natCard_commutingPairs_eq_mul_conjClasses {X : Type*} [Group X] [Finite X] :
    Nat.card { p : X × X // Commute p.1 p.2 } = Nat.card X * Nat.card (ConjClasses X) := by
  have hcp := commProb_def (M := X)
  rw [commProb_def'] at hcp
  have hXpos : (0 : ℚ) < Nat.card X := Nat.cast_pos.mpr Nat.card_pos
  have hq : (Nat.card { p : X × X // Commute p.1 p.2 } : ℚ) =
      (Nat.card X : ℚ) * (Nat.card (ConjClasses X) : ℚ) := by
    field_simp [hXpos.ne'] at hcp; linarith
  exact_mod_cast hq

private lemma card_prod_subtype_eq_sum_left {α β : Type*} [Fintype α] [Finite β]
    (P : α × β → Prop) :
    Nat.card { p : α × β // P p } = ∑ a : α, Nat.card { b : β // P (a, b) } := by
  classical
  have : Fintype β := Fintype.ofFinite β
  let e : { p : α × β // P p } ≃ Σ a : α, { b : β // P (a, b) } :=
    ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, ⟨b, h⟩⟩, fun ⟨a, ⟨b, h⟩⟩ ↦ ⟨⟨a, b⟩, h⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Nat.card_eq_fintype_card]

private lemma card_prod_subtype_eq_sum_right {α β : Type*} [Finite α] [Fintype β]
    (P : α × β → Prop) :
    Nat.card { p : α × β // P p } = ∑ b : β, Nat.card { a : α // P (a, b) } := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let e : { p : α × β // P p } ≃ Σ b : β, { a : α // P (a, b) } :=
    ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨b, ⟨a, h⟩⟩, fun ⟨b, ⟨a, h⟩⟩ ↦ ⟨⟨a, b⟩, h⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Nat.card_eq_fintype_card]

private lemma natCard_mul_conjClasses_eq_sum_centralizer {X : Type*} [Group X] [Fintype X] :
    Nat.card X * Nat.card (ConjClasses X) =
      ∑ x : X, Nat.card { y : X // y * x = x * y } := by
  rw [← natCard_commutingPairs_eq_mul_conjClasses,
    card_prod_subtype_eq_sum_right (fun p : X × X ↦ Commute p.1 p.2)]
  rfl

private lemma normal_of_isPGroup_of_index_prime {X : Type*} [Group X] [Finite X] {p : ℕ}
    [Fact p.Prime] (hX : IsPGroup p X) {A : Subgroup X} (hAidx : A.index = p) : A.Normal :=
  have : Group.IsNilpotent X := hX.isNilpotent
  (hX.normal_and_index_eq_prime_of_isCoatom
    (Subgroup.isCoatom_of_index_prime (hAidx ▸ Fact.out))).1

private lemma isMulCommutative_of_sup_le_center {X : Type*} [Group X] {A Z : Subgroup X}
    (hA : IsMulCommutative ↥A) (hZ : Z ≤ Subgroup.center X) (hsup : A ⊔ Z = ⊤) :
    IsMulCommutative X := by
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  have hle : A ⊔ Z ≤ Subgroup.closure ((A : Set X) ∪ (Z : Set X)) := by
    rw [sup_le_iff]
    exact ⟨Subgroup.subset_closure.trans (Subgroup.closure_mono Set.subset_union_left),
      Subgroup.subset_closure.trans (Subgroup.closure_mono Set.subset_union_right)⟩
  have hmem_z : ∀ u ∈ (A : Set X) ∪ (Z : Set X),
      ∀ v ∈ (A : Set X) ∪ (Z : Set X), u * v = v * u := by
    rintro u (hu | hu) v (hv | hv)
    · exact congrArg Subtype.val (hA.is_comm.comm ⟨u, hu⟩ ⟨v, hv⟩)
    · exact Subgroup.mem_center_iff.mp (hZ hv) u
    · exact (Subgroup.mem_center_iff.mp (hZ hu) v).symm
    · exact (Subgroup.mem_center_iff.mp (hZ hu) v).symm
  have hx' := hle (hsup.symm ▸ mem_top x)
  have hy' := hle (hsup.symm ▸ mem_top y)
  induction hx' using Subgroup.closure_induction with
  | mem u hu =>
    induction hy' using Subgroup.closure_induction with
    | mem v hv => exact hmem_z u hu v hv
    | one => simp
    | mul a b _ _ ha hb => rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
    | inv a _ ha =>
      have hcomm : Commute a u := ha.symm
      exact hcomm.inv_left.symm.eq
  | one => simp
  | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | inv a _ ha => exact (Commute.inv_left ha).eq

private lemma sup_eq_top_of_index_prime_notMem {X : Type*} [Group X] {p : ℕ} [hp : Fact p.Prime]
    {A : Subgroup X} (hAidx : A.index = p) {x : X} (hxA : x ∉ A) :
    A ⊔ Subgroup.zpowers x = ⊤ :=
  (Subgroup.isCoatom_of_index_prime (hAidx ▸ hp.out)).2 _
    (lt_of_le_of_ne le_sup_left fun h ↦ hxA (le_sup_right.trans h.symm.le (mem_zpowers x)))

private lemma center_le_of_isMulCommutative_of_index_prime {X : Type*} [Group X] {p : ℕ}
    [hp : Fact p.Prime] {A : Subgroup X} (hAidx : A.index = p) (hAcomm : IsMulCommutative ↥A)
    (hnc : ¬ IsMulCommutative X) : Subgroup.center X ≤ A := by
  intro z hz; by_contra hzA
  exact hnc (isMulCommutative_of_sup_le_center hAcomm (Subgroup.zpowers_le.mpr hz)
    (sup_eq_top_of_index_prime_notMem hAidx hzA))

private lemma abelian_index_prime_commutator_mul_center {X : Type*} [Group X] [Finite X] {p : ℕ}
    [hp : Fact p.Prime] (hX : IsPGroup p X) {A : Subgroup X} (hAidx : A.index = p)
    (hAcomm : IsMulCommutative ↥A) (hnc : ¬ IsMulCommutative X) :
    Nat.card ↥(commutator X) * Nat.card ↥(Subgroup.center X) = Nat.card ↥A := by
  have hAnorm : A.Normal := normal_of_isPGroup_of_index_prime hX hAidx
  have hZA : Subgroup.center X ≤ A := center_le_of_isMulCommutative_of_index_prime hAidx hAcomm hnc
  have hAnotTop : A ≠ ⊤ := fun htop ↦ by
    rw [htop, Subgroup.index_top] at hAidx; exact hp.out.ne_one hAidx.symm
  obtain ⟨x, hxA⟩ : ∃ x : X, x ∉ A := by
    by_contra h; push Not at h; exact hAnotTop (eq_top_iff.mpr fun y _ ↦ h y)
  have hsup : A ⊔ Subgroup.zpowers x = ⊤ := sup_eq_top_of_index_prime_notMem hAidx hxA
  have hcycQ : IsCyclic (X ⧸ A) :=
    isCyclic_of_prime_card (p := p) (A.index_eq_card.symm.trans hAidx)
  have hcomm_le_A : commutator X ≤ A :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcycQ.isMulCommutative
  let D : ↥A →* ↥(commutator X) :=
    { toFun := fun a ↦ ⟨⁅x, a.1⁆, Subgroup.commutator_mem_commutator (mem_top x) (mem_top a.1)⟩
      map_one' := Subtype.ext (commutatorElement_one_right x)
      map_mul' := fun a b ↦ Subtype.ext (by
        have hba : ⁅x, b.1⁆ ∈ A :=
          hcomm_le_A (Subgroup.commutator_mem_commutator (mem_top x) (mem_top b.1))
        have hcomm : Commute ⁅x, b.1⁆ a.1 :=
          congrArg Subtype.val (hAcomm.is_comm.comm ⟨⁅x, b.1⁆, hba⟩ a)
        change ⁅x, a.1 * b.1⁆ = ⁅x, a.1⁆ * ⁅x, b.1⁆
        rw [commutatorElement_mul_right_eq_mul_conj]
        calc ⁅x, a.1⁆ * a.1 * ⁅x, b.1⁆ * a.1⁻¹
            = ⁅x, a.1⁆ * (a.1 * ⁅x, b.1⁆) * a.1⁻¹ := by group
          _ = ⁅x, a.1⁆ * (⁅x, b.1⁆ * a.1) * a.1⁻¹ := by rw [hcomm.symm.eq]
          _ = ⁅x, a.1⁆ * ⁅x, b.1⁆ := by group) }
  have hker : D.ker = (Subgroup.center X).subgroupOf A := by
    ext ⟨a, ha⟩
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, Subgroup.mem_subgroupOf, D,
      MonoidHom.coe_mk, OneHom.coe_mk, commutatorElement_eq_one_iff_mul_comm]
    refine ⟨fun hxa ↦ Subgroup.mem_center_iff.mpr fun g ↦ ?_,
      fun haZ ↦ Subgroup.mem_center_iff.mp haZ x⟩
    have hle : A ⊔ Subgroup.zpowers x ≤ Subgroup.centralizer {a} := by
      rw [sup_le_iff]; refine ⟨fun u hu ↦ ?_, fun u ⟨k, hk⟩ ↦ ?_⟩
      · rw [Subgroup.mem_centralizer_singleton_iff]
        exact congrArg Subtype.val (hAcomm.is_comm.comm ⟨u, hu⟩ ⟨a, ha⟩)
      · subst hk; rw [Subgroup.mem_centralizer_singleton_iff]
        exact (Commute.zpow_left hxa k).eq
    exact Subgroup.mem_centralizer_singleton_iff.mp (hle (hsup.symm ▸ mem_top g))
  let R : Subgroup X := D.range.map (commutator X).subtype
  have hR_le : R ≤ commutator X := (Subgroup.map_le_range _ _).trans_eq (commutator X).range_subtype
  have hR_norm : R.Normal := by
    refine ⟨fun g hg y ↦ ?_⟩
    have hle : A ⊔ Subgroup.zpowers x ≤ Subgroup.normalizer (R : Set X) := by
      rw [sup_le_iff]
      refine ⟨fun u hu ↦ Subgroup.mem_normalizer_iff.mpr fun w ↦ ?_, fun u ⟨k, hk⟩ ↦ ?_⟩
      · have hw_conj : ∀ (v : X) (hv : v ∈ A), ∀ z ∈ R, v * z * v⁻¹ ∈ R := by
          rintro v hv _ ⟨_, ⟨b, rfl⟩, rfl⟩
          have hxb : ⁅x, b.1⁆ ∈ A :=
            hcomm_le_A (Subgroup.commutator_mem_commutator (mem_top x) (mem_top b.1))
          have hc' : v * ⁅x, b.1⁆ = ⁅x, b.1⁆ * v :=
            congrArg Subtype.val (hAcomm.is_comm.comm ⟨v, hv⟩ ⟨⁅x, b.1⁆, hxb⟩)
          have hb_conj : v * (D b).1 * v⁻¹ = (D b).1 := by
            change v * ⁅x, b.1⁆ * v⁻¹ = ⁅x, b.1⁆
            calc v * ⁅x, b.1⁆ * v⁻¹ = ⁅x, b.1⁆ * v * v⁻¹ := by rw [hc']
              _ = ⁅x, b.1⁆ := by group
          rw [show (commutator X).subtype (D b) = (D b).1 from rfl, hb_conj]
          exact ⟨D b, ⟨b, rfl⟩, rfl⟩
        exact ⟨hw_conj u hu w, fun hw' ↦ by
          have hinv : u⁻¹ * (u * w * u⁻¹) * (u⁻¹)⁻¹ = w := by group
          exact hinv ▸ hw_conj u⁻¹ (inv_mem hu) _ hw'⟩
      · subst hk; rw [Subgroup.mem_normalizer_iff]
        have hconj_x : ∀ z ∈ R, x * z * x⁻¹ ∈ R := by
          rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
          have hxb : x * (D b).1 * x⁻¹ = ⁅x, x * b.1 * x⁻¹⁆ := by
            change x * ⁅x, b.1⁆ * x⁻¹ = _
            simp only [commutatorElement_def]; group
          rw [show (commutator X).subtype (D b) = (D b).1 from rfl, hxb]
          exact ⟨D ⟨x * b.1 * x⁻¹, hAnorm.conj_mem b.1 b.2 x⟩,
            ⟨⟨x * b.1 * x⁻¹, hAnorm.conj_mem b.1 b.2 x⟩, rfl⟩, rfl⟩
        have hconj_xinv : ∀ z ∈ R, x⁻¹ * z * x ∈ R := by
          rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
          have hxb : x⁻¹ * (D b).1 * x = ⁅x, x⁻¹ * b.1 * x⁆ := by
            change x⁻¹ * ⁅x, b.1⁆ * x = _
            simp only [commutatorElement_def]; group
          rw [show (commutator X).subtype (D b) = (D b).1 from rfl, hxb]
          exact ⟨D ⟨x⁻¹ * b.1 * x, by simpa using hAnorm.conj_mem b.1 b.2 x⁻¹⟩,
            ⟨⟨x⁻¹ * b.1 * x, by simpa using hAnorm.conj_mem b.1 b.2 x⁻¹⟩, rfl⟩, rfl⟩
        have hpow : ∀ n : ℤ, ∀ z ∈ R, x ^ n * z * (x ^ n)⁻¹ ∈ R := by
          intro n z hz; induction n using Int.induction_on generalizing z with
          | zero => simpa using hz
          | succ m ih =>
            rw [zpow_add, zpow_one, show x ^ (m : ℤ) * x * z * (x ^ (m : ℤ) * x)⁻¹ =
              x ^ (m : ℤ) * (x * z * x⁻¹) * (x ^ (m : ℤ))⁻¹ by group]
            exact ih _ (hconj_x z hz)
          | pred m ih =>
            rw [sub_eq_add_neg, zpow_add, zpow_neg_one,
              show x ^ (-(m : ℤ)) * x⁻¹ * z * (x ^ (-(m : ℤ)) * x⁻¹)⁻¹ =
                x ^ (-(m : ℤ)) * (x⁻¹ * z * x) * (x ^ (-(m : ℤ)))⁻¹ by group]
            exact ih _ (hconj_xinv z hz)
        intro w; exact ⟨fun hw ↦ hpow k w hw, fun hw ↦ by
          have h' := hpow (-k) (x ^ k * w * (x ^ k)⁻¹) hw
          simpa [mul_assoc] using h'⟩
    have htop : Subgroup.normalizer (R : Set X) = ⊤ := eq_top_iff.mpr (hsup.symm ▸ hle)
    exact (Subgroup.mem_normalizer_iff.mp (htop.symm ▸ mem_top y) _).mp hg
  have hxR : (x : X ⧸ R) ∈ Subgroup.center (X ⧸ R) := by
    rw [Subgroup.mem_center_iff]; intro q; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    have hle : A ⊔ Subgroup.zpowers x ≤
        Subgroup.comap (QuotientGroup.mk' R) (Subgroup.centralizer {(x : X ⧸ R)}) := by
      rw [sup_le_iff]; refine ⟨fun a ha ↦ ?_, fun u ⟨k, hk⟩ ↦ ?_⟩
      · simp only [Subgroup.mem_comap, QuotientGroup.mk'_apply,
          Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
          show (a * x)⁻¹ * (x * a) = x⁻¹ * ⁅x, a⁻¹⁆⁻¹ * x by simp [commutatorElement_def]; group]
        have h1 : ⁅x, a⁻¹⁆ ∈ R := ⟨D ⟨a⁻¹, inv_mem ha⟩, ⟨⟨a⁻¹, inv_mem ha⟩, rfl⟩, rfl⟩
        simpa [mul_assoc] using hR_norm.conj_mem _ (inv_mem h1) x⁻¹
      · subst hk; simp only [Subgroup.mem_comap, QuotientGroup.mk'_apply,
          Subgroup.mem_centralizer_singleton_iff, QuotientGroup.mk_zpow]
        exact ((Commute.refl (x : X ⧸ R)).zpow_left k).eq
    exact Subgroup.mem_centralizer_singleton_iff.mp (hle (hsup.symm ▸ mem_top y))
  have hcomm_Q : IsMulCommutative (X ⧸ R) := by
    let π := QuotientGroup.mk' R
    have hAR : A.map π ⊔ Subgroup.zpowers (x : X ⧸ R) = ⊤ := by
      rw [eq_top_iff]; intro y _; obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective R y
      have hw : w ∈ A ⊔ Subgroup.zpowers x := hsup.symm ▸ mem_top w
      have hle' : A ⊔ Subgroup.zpowers x ≤ (A.map π ⊔ Subgroup.zpowers (x : X ⧸ R)).comap π := by
        rw [sup_le_iff]; refine ⟨fun a ha ↦ Subgroup.mem_sup_left ⟨a, ha, rfl⟩, fun u ⟨k, hk⟩ ↦ ?_⟩
        subst hk; exact Subgroup.mem_sup_right ⟨k, rfl⟩
      exact hle' hw
    have hA_comm_map : IsMulCommutative ↥(A.map π) :=
      ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext (by
        obtain ⟨a, ha, rfl⟩ := hu; obtain ⟨b, hb, rfl⟩ := hv
        change π a * π b = π b * π a
        rw [← map_mul, ← map_mul]
        exact congrArg π (congrArg Subtype.val (hAcomm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)))⟩⟩
    exact isMulCommutative_of_sup_le_center hA_comm_map (Subgroup.zpowers_le.mpr hxR) hAR
  have hcomm_le_R : commutator X ≤ R :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm_Q
  have hR_eq : R = commutator X := le_antisymm hR_le hcomm_le_R
  have hrange : D.range = ⊤ := by
    rw [eq_top_iff]; intro c _
    have hcm : (c : X) ∈ R := hR_eq.symm ▸ c.2
    obtain ⟨c', hc', heq⟩ := hcm; rwa [← Subtype.ext heq]
  have hmul : Nat.card ↥D.ker * Nat.card ↥D.range = Nat.card ↥A :=
    Subgroup.card_ker_mul_card_range D
  have hDrange_card : Nat.card ↥D.range = Nat.card ↥(commutator X) := by
    rw [hrange, Subgroup.card_top]
  rw [hDrange_card, hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZA).toEquiv,
    mul_comm] at hmul
  exact hmul

private lemma natCard_subtype_split {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card { a : α // P a } + Nat.card { a : α // ¬ P a } = Nat.card α := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl P]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le P)

private lemma centralizer_notMem_map_eq_top {X : Type*} [Group X] {p : ℕ} [hp : Fact p.Prime]
    {A : Subgroup X} [A.Normal] (hAidx : A.index = p) {x : X} (hxA : x ∉ A) :
    (Subgroup.centralizer ({x} : Set X)).map (QuotientGroup.mk' A) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A q
  have hsup : A ⊔ Subgroup.zpowers x = ⊤ := sup_eq_top_of_index_prime_notMem hAidx hxA
  have hg : g ∈ (A ⊔ Subgroup.zpowers x : Subgroup X) := hsup.symm ▸ mem_top g
  have hmul_set : (↑(A ⊔ Subgroup.zpowers x) : Set X) = A * (Subgroup.zpowers x : Set X) :=
    Subgroup.normal_mul A (Subgroup.zpowers x)
  rw [← SetLike.mem_coe, hmul_set] at hg
  obtain ⟨a, ha, u, ⟨k, rfl⟩, rfl⟩ := Set.mem_mul.mp hg
  refine ⟨x ^ k, Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl x).zpow_left k).eq, ?_⟩
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff a).mpr ha, one_mul]

private lemma card_centralizer_of_notMem {X : Type*} [Group X] {p : ℕ}
    [hp : Fact p.Prime] {A : Subgroup X} [A.Normal] (hAidx : A.index = p) {x : X} (hxA : x ∉ A) :
    Nat.card ↥(Subgroup.centralizer ({x} : Set X)) =
      p * Nat.card ↥(Subgroup.centralizer ({x} : Set X) ⊓ A) := by
  let Cx := Subgroup.centralizer ({x} : Set X)
  let π := QuotientGroup.mk' A
  have hmap : Cx.map π = ⊤ := centralizer_notMem_map_eq_top hAidx hxA
  have hker : (π.domRestrict Cx).ker = A.subgroupOf Cx := by
    ext ⟨z, hzCx⟩
    simp only [MonoidHom.mem_ker, MonoidHom.domRestrict_apply, Subgroup.mem_subgroupOf]
    exact QuotientGroup.eq_one_iff z
  have hrange : (π.domRestrict Cx).range = ⊤ := by
    rw [eq_top_iff]; intro q _
    obtain ⟨y, hyCx, hyq⟩ := hmap.symm ▸ mem_top q
    exact ⟨⟨y, hyCx⟩, hyq⟩
  have hmul := (π.domRestrict Cx).ker.card_mul_index
  rw [Subgroup.index_ker, hrange, Subgroup.card_top, ← Subgroup.index_eq_card, hAidx, hker,
    Nat.card_congr (show ↥(A.subgroupOf Cx) ≃ ↥(Cx ⊓ A) from
      ⟨fun z ↦ ⟨z.1.1, z.1.2, z.2⟩, fun z ↦ ⟨⟨z.1, z.2.1⟩, z.2.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩), mul_comm] at hmul
  exact hmul.symm

private lemma abelian_index_prime_counting {X : Type*} [Group X] [Finite X] {p : ℕ}
    [hp : Fact p.Prime] (hX : IsPGroup p X) {A : Subgroup X} (hAidx : A.index = p)
    (hAcomm : IsMulCommutative ↥A) (hnc : ¬ IsMulCommutative X) :
    Nat.card X * Nat.card (ConjClasses X) =
      Nat.card ↥A ^ 2 + (p ^ 2 - 1) * Nat.card ↥A * Nat.card ↥(Subgroup.center X) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have hAnorm : A.Normal := normal_of_isPGroup_of_index_prime hX hAidx
  have hZA : Subgroup.center X ≤ A := center_le_of_isMulCommutative_of_index_prime hAidx hAcomm hnc
  have hcard_split : Nat.card X = p * Nat.card ↥A := by
    rw [← Subgroup.card_mul_index A, hAidx, mul_comm]
  have hfib : ∀ x : X, Nat.card { y : X // y * x = x * y } =
      if x ∈ Subgroup.center X then p * Nat.card ↥A
      else if x ∈ A then Nat.card ↥A
      else p * Nat.card ↥(Subgroup.center X) := by
    intro x
    let eC : { y : X // y * x = x * y } ≃ ↥(Subgroup.centralizer ({x} : Set X)) :=
      { toFun := fun y ↦ ⟨y.1, Subgroup.mem_centralizer_singleton_iff.mpr y.2⟩
        invFun := fun y ↦ ⟨y.1, Subgroup.mem_centralizer_singleton_iff.mp y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eC]
    split_ifs with hxZ hxA
    · have htop : Subgroup.centralizer ({x} : Set X) = ⊤ :=
        eq_top_iff.mpr fun y _ ↦ Subgroup.mem_centralizer_singleton_iff.mpr
          (Subgroup.mem_center_iff.mp hxZ y)
      rw [htop, Subgroup.card_top, hcard_split]
    · have hA_le : A ≤ Subgroup.centralizer ({x} : Set X) := fun a ha ↦
        Subgroup.mem_centralizer_singleton_iff.mpr
          (congrArg Subtype.val (hAcomm.is_comm.comm ⟨a, ha⟩ ⟨x, hxA⟩))
      have hco : IsCoatom A := Subgroup.isCoatom_of_index_prime (hAidx ▸ hp.out)
      rcases hco.le_iff.mp hA_le with heq | heq
      · exfalso
        have hxZ' : x ∈ Subgroup.center X := Subgroup.mem_center_iff.mpr fun y ↦ by
          have hy : y ∈ Subgroup.centralizer ({x} : Set X) := heq.symm ▸ mem_top y
          exact Subgroup.mem_centralizer_singleton_iff.mp hy
        exact hxZ hxZ'
      · rw [heq]
    · have hCx_inf_A : Subgroup.centralizer ({x} : Set X) ⊓ A = Subgroup.center X := by
        refine le_antisymm ?_ ?_
        · intro z ⟨hzCx, hzA⟩
          rw [Subgroup.mem_center_iff]; intro g
          have hsup : A ⊔ Subgroup.zpowers x = ⊤ := sup_eq_top_of_index_prime_notMem hAidx hxA
          have hle : A ⊔ Subgroup.zpowers x ≤ Subgroup.centralizer {z} := by
            rw [sup_le_iff]; refine ⟨fun a ha ↦ ?_, fun u ⟨k, hk⟩ ↦ ?_⟩
            · rw [Subgroup.mem_centralizer_singleton_iff]
              exact congrArg Subtype.val (hAcomm.is_comm.comm ⟨a, ha⟩ ⟨z, hzA⟩)
            · subst hk; rw [Subgroup.mem_centralizer_singleton_iff]
              exact (Commute.zpow_right (Subgroup.mem_centralizer_singleton_iff.mp hzCx) k).symm.eq
          exact Subgroup.mem_centralizer_singleton_iff.mp (hle (hsup.symm ▸ mem_top g))
        · exact le_inf (fun z hz ↦ Subgroup.mem_centralizer_singleton_iff.mpr
            (Subgroup.mem_center_iff.mp hz x).symm) hZA
      rw [card_centralizer_of_notMem hAidx hxA, hCx_inf_A]
  rw [natCard_mul_conjClasses_eq_sum_centralizer]
  simp_rw [hfib]
  have hsum_split : (∑ x : X, if x ∈ Subgroup.center X then p * Nat.card ↥A
        else if x ∈ A then Nat.card ↥A else p * Nat.card ↥(Subgroup.center X)) =
      (Finset.univ.filter (· ∈ Subgroup.center X)).card * (p * Nat.card ↥A) +
        (Finset.univ.filter (fun x : X ↦ x ∉ Subgroup.center X ∧ x ∈ A)).card * Nat.card ↥A +
        (Finset.univ.filter (· ∉ A)).card * (p * Nat.card ↥(Subgroup.center X)) := by
    have hsplit1 : ∀ s : Finset X, (∑ x ∈ s, if x ∈ Subgroup.center X then p * Nat.card ↥A
          else if x ∈ A then Nat.card ↥A else p * Nat.card ↥(Subgroup.center X)) =
        ∑ x ∈ s, ((if x ∈ Subgroup.center X then p * Nat.card ↥A else 0) +
          (if x ∉ Subgroup.center X ∧ x ∈ A then Nat.card ↥A else 0) +
          (if x ∉ A then p * Nat.card ↥(Subgroup.center X) else 0)) := by
      intro s; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxZ : x ∈ Subgroup.center X
      · have hxA : x ∈ A := hZA hxZ
        simp [hxZ, hxA]
      · by_cases hxA : x ∈ A <;> simp [hxZ, hxA]
    rw [hsplit1 Finset.univ, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rw [hsum_split]
  have hZcard : (Finset.univ.filter (· ∈ Subgroup.center X)).card =
      Nat.card ↥(Subgroup.center X) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hAcard : (Finset.univ.filter (· ∈ A)).card = Nat.card ↥A := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hAnotZ : (Finset.univ.filter (fun x : X ↦ x ∉ Subgroup.center X ∧ x ∈ A)).card +
      Nat.card ↥(Subgroup.center X) = Nat.card ↥A := by
    rw [← hZcard, ← hAcard, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr
      fun _ _ h1 h2 ↦ h1.1 h2)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim And.right (fun hz ↦ hZA hz),
      fun hxA ↦ by
        by_cases hxZ : x ∈ Subgroup.center X
        · exact Or.inr hxZ
        · exact Or.inl ⟨hxZ, hxA⟩⟩
  have hnotA : (Finset.univ.filter (· ∉ A)).card + Nat.card ↥A = Nat.card X := by
    rw [← hAcard, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr
      fun _ _ h1 h2 ↦ h1 h2)]
    rw [show Finset.univ.filter (· ∉ A) ∪ Finset.univ.filter (· ∈ A) = Finset.univ by
      ext x; simp [or_comm, Classical.em], Finset.card_univ, Nat.card_eq_fintype_card]
  have hZleA : Nat.card ↥(Subgroup.center X) ≤ Nat.card ↥A := Subgroup.card_le_of_le hZA
  have hp_sq_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.out.pos
  have hp1 : 1 ≤ p := hp.out.pos
  zify [hZleA, hp_sq_ge, hp1]
  have h1 : ((Finset.univ.filter (fun x : X ↦ x ∉ Subgroup.center X ∧ x ∈ A)).card : ℤ) =
      (Nat.card ↥A : ℤ) - (Nat.card ↥(Subgroup.center X) : ℤ) := by omega
  have h2 : ((Finset.univ.filter (· ∉ A)).card : ℤ) =
      (p : ℤ) * (Nat.card ↥A : ℤ) - (Nat.card ↥A : ℤ) := by omega
  have h3 : ((Finset.univ.filter (· ∈ Subgroup.center X)).card : ℤ) =
      (Nat.card ↥(Subgroup.center X) : ℤ) := by exact_mod_cast hZcard
  rw [h1, h2, h3]; ring

private lemma prime_le_index_of_lt_top {X : Type*} [Group X] [Finite X] {p : ℕ} [hp : Fact p.Prime]
    (hX : IsPGroup p X) {S : Subgroup X} (hS : S < ⊤) : p ≤ S.index := by
  have hne1 : S.index ≠ 1 := fun h1 ↦ hS.ne (Subgroup.index_eq_one.mp h1)
  have hdvd : S.index ∣ Nat.card X := Subgroup.index_dvd_card S
  obtain ⟨k, hk⟩ := hX.exists_card_eq
  rw [hk] at hdvd
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  have hr0 : r ≠ 0 := fun hr0 ↦ hne1 (by simpa [hr0] using hr)
  rw [hr, ← Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0), pow_add, pow_one]
  exact Nat.le_mul_of_pos_left p (pow_pos hp.out.pos _)

private lemma card_comm_split_of_normal_index_prime {X : Type*} [Group X] [Finite X]
    {p : ℕ} (M : Subgroup X) [M.Normal] (hMidx : M.index = p) [Fact p.Prime] :
    Nat.card X * Nat.card (ConjClasses X) =
      Nat.card ↥M * Nat.card (ConjClasses ↥M) +
        (p + 1) * Nat.card { q : X × X // q.1 ∉ M ∧ q.2 ∈ M ∧ q.1 * q.2 = q.2 * q.1 } := by
  classical
  have : Fintype X := Fintype.ofFinite X
  rw [← natCard_commutingPairs_eq_mul_conjClasses,
    ← natCard_commutingPairs_eq_mul_conjClasses (X := ↥M)]
  have hpartM : Nat.card { q : X × X // Commute q.1 q.2 } =
      Nat.card { q : X × X // q.1 ∈ M ∧ q.1 * q.2 = q.2 * q.1 } +
        Nat.card { q : X × X // q.1 ∉ M ∧ q.1 * q.2 = q.2 * q.1 } := by
    have heq := natCard_subtype_split (fun q : { q : X × X // Commute q.1 q.2 } ↦ q.1.1 ∈ M)
    have e1 : { q : { q : X × X // Commute q.1 q.2 } // q.1.1 ∈ M } ≃
        { q : X × X // q.1 ∈ M ∧ q.1 * q.2 = q.2 * q.1 } :=
      ⟨fun q ↦ ⟨q.1.1, q.2, q.1.2.eq⟩, fun q ↦ ⟨⟨q.1, q.2.2⟩, q.2.1⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have e2 : { q : { q : X × X // Commute q.1 q.2 } // ¬ q.1.1 ∈ M } ≃
        { q : X × X // q.1 ∉ M ∧ q.1 * q.2 = q.2 * q.1 } :=
      ⟨fun q ↦ ⟨q.1.1, q.2, q.1.2.eq⟩, fun q ↦ ⟨⟨q.1, q.2.2⟩, q.2.1⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Nat.card_congr e1, ← Nat.card_congr e2, heq]
  have hpartM2 : Nat.card { q : X × X // q.1 ∈ M ∧ q.1 * q.2 = q.2 * q.1 } =
      Nat.card { q : ↥M × ↥M // Commute q.1 q.2 } +
        Nat.card { q : X × X // q.1 ∉ M ∧ q.2 ∈ M ∧ q.1 * q.2 = q.2 * q.1 } := by
    have heq := natCard_subtype_split
      (fun q : { q : X × X // q.1 ∈ M ∧ q.1 * q.2 = q.2 * q.1 } ↦ q.1.2 ∈ M)
    have e1 : { q : { q : X × X // q.1 ∈ M ∧ q.1 * q.2 = q.2 * q.1 } // q.1.2 ∈ M } ≃
        { q : ↥M × ↥M // Commute q.1 q.2 } :=
      ⟨fun q ↦ ⟨(⟨q.1.1.1, q.1.2.1⟩, ⟨q.1.1.2, q.2⟩), Subtype.ext q.1.2.2⟩,
       fun q ↦ ⟨⟨(q.1.1.1, q.1.2.1), q.1.1.2, congrArg Subtype.val q.2.eq⟩, q.1.2.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    have e2 : { q : { q : X × X // q.1 ∈ M ∧ q.1 * q.2 = q.2 * q.1 } // ¬ q.1.2 ∈ M } ≃
        { q : X × X // q.1 ∉ M ∧ q.2 ∈ M ∧ q.1 * q.2 = q.2 * q.1 } :=
      ⟨fun q ↦ ⟨(q.1.1.2, q.1.1.1), q.2, q.1.2.1, q.1.2.2.symm⟩,
       fun q ↦ ⟨⟨(q.1.2, q.1.1), q.2.2.1, q.2.2.2.symm⟩, q.2.1⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Nat.card_congr e1, ← Nat.card_congr e2, heq]
  have hnotM_part : Nat.card { q : X × X // q.1 ∉ M ∧ q.1 * q.2 = q.2 * q.1 } =
      p * Nat.card { q : X × X // q.1 ∉ M ∧ q.2 ∈ M ∧ q.1 * q.2 = q.2 * q.1 } := by
    rw [card_prod_subtype_eq_sum_left (fun q : X × X ↦ q.1 ∉ M ∧ q.1 * q.2 = q.2 * q.1),
      card_prod_subtype_eq_sum_left (fun q : X × X ↦ q.1 ∉ M ∧ q.2 ∈ M ∧ q.1 * q.2 = q.2 * q.1),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxM : x ∈ M
    · have h0a : Nat.card { y : X // x ∉ M ∧ x * y = y * x } = 0 := by
        rw [Nat.card_eq_zero]; exact Or.inl ⟨fun y ↦ y.2.1 hxM⟩
      have h0b : Nat.card { y : X // x ∉ M ∧ y ∈ M ∧ x * y = y * x } = 0 := by
        rw [Nat.card_eq_zero]; exact Or.inl ⟨fun y ↦ y.2.1 hxM⟩
      rw [h0a, h0b, mul_zero]
    · let eA : { y : X // x ∉ M ∧ x * y = y * x } ≃ ↥(Subgroup.centralizer ({x} : Set X)) :=
        ⟨fun y ↦ ⟨y.1, Subgroup.mem_centralizer_singleton_iff.mpr y.2.2.symm⟩,
         fun y ↦ ⟨y.1, hxM, (Subgroup.mem_centralizer_singleton_iff.mp y.2).symm⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      let eB : { y : X // x ∉ M ∧ y ∈ M ∧ x * y = y * x } ≃
          ↥(Subgroup.centralizer ({x} : Set X) ⊓ M) :=
        ⟨fun y ↦ ⟨y.1, Subgroup.mem_centralizer_singleton_iff.mpr y.2.2.2.symm, y.2.2.1⟩,
         fun y ↦ ⟨y.1, hxM, y.2.2, (Subgroup.mem_centralizer_singleton_iff.mp y.2.1).symm⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr eA, Nat.card_congr eB, card_centralizer_of_notMem hMidx hxM]
  rw [hpartM, hpartM2, hnotM_part]; ring

private lemma cross_comm_bound_of_normal_index_prime {X Q : Type*} [Group X] [Finite X] [Group Q]
    {p : ℕ} [hp : Fact p.Prime] {M : Subgroup X} [M.Normal] (hMidx : M.index = p)
    (hMp : IsPGroup p ↥M) (π : X →* Q) (hπ_surj : Function.Surjective π) (hπ_ker : π.ker ≤ M)
    (A : Subgroup Q) (hA_eq : A = M.map π) (hAcomm : IsMulCommutative ↥A) (K0 : Subgroup X)
    (hK0_def : K0 = (Subgroup.center Q).comap π) (hK0_le_M : K0 ≤ M) :
    p * Nat.card { q : X × X // q.1 ∉ M ∧ q.2 ∈ M ∧ q.1 * q.2 = q.2 * q.1 } ≤
      (p - 1) * Nat.card ↥M * ((p - 1) * Nat.card ↥(Subgroup.center X) + Nat.card ↥K0) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype ↥M := Fintype.ofFinite ↥M
  have hZH_le_K0 : Subgroup.center X ≤ K0 := by
    rw [hK0_def]; intro z hz
    rw [Subgroup.mem_comap, Subgroup.mem_center_iff]
    intro q; obtain ⟨g, rfl⟩ := hπ_surj q
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz g]
  have hZH_le_M : Subgroup.center X ≤ M := hZH_le_K0.trans hK0_le_M
  have hAidx : A.index = p := by rw [hA_eq, M.index_map_eq hπ_surj hπ_ker, hMidx]
  have hnotM_card : Nat.card { x : X // x ∉ M } = (p - 1) * Nat.card ↥M := by
    have hsp := natCard_subtype_split (fun x : X ↦ x ∈ M)
    have hM_sub : Nat.card { x : X // x ∈ M } = Nat.card ↥M := rfl
    have hXsplit : Nat.card X = p * Nat.card ↥M := by rw [← M.card_mul_index, hMidx, mul_comm]
    rw [hM_sub, hXsplit] at hsp
    have hsub : Nat.card { x : X // x ∉ M } = p * Nat.card ↥M - Nat.card ↥M := by omega
    rw [hsub]
    have h1M : Nat.card ↥M = 1 * Nat.card ↥M := (one_mul _).symm
    nth_rw 2 [h1M]; rw [← Nat.sub_mul]
  have ePair : { q : X × X // q.1 ∉ M ∧ q.2 ∈ M ∧ q.1 * q.2 = q.2 * q.1 } ≃
      { q : X × ↥M // q.1 ∉ M ∧ q.2.1 * q.1 = q.1 * q.2.1 } :=
    ⟨fun q ↦ ⟨(q.1.1, ⟨q.1.2, q.2.2.1⟩), q.2.1, q.2.2.2.symm⟩,
     fun q ↦ ⟨(q.1.1, q.1.2.1), q.2.1, q.1.2.2, q.2.2.symm⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr ePair,
    card_prod_subtype_eq_sum_right (fun q : X × ↥M ↦ q.1 ∉ M ∧ q.2.1 * q.1 = q.1 * q.2.1),
    Finset.mul_sum]
  let c : ℕ := (p - 1) * Nat.card ↥M
  have hpt : ∀ m : ↥M, p * Nat.card { x : X // x ∉ M ∧ m.1 * x = x * m.1 } ≤
      (if m.1 ∈ Subgroup.center X then (p - 1) * c else 0) +
        (if m.1 ∈ K0 then c else 0) := by
    intro m
    by_cases hmZ : m.1 ∈ Subgroup.center X
    · have hmK0 : m.1 ∈ K0 := hZH_le_K0 hmZ
      simp only [hmZ, hmK0, ↓reduceIte]
      have hle : Nat.card { x : X // x ∉ M ∧ m.1 * x = x * m.1 } ≤ Nat.card { x : X // x ∉ M } :=
        Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, x.2.1⟩) fun a b h ↦
          Subtype.ext (congrArg (fun u : { x : X // x ∉ M } ↦ u.1) h)
      have hsum_c : (p - 1) * c + c = p * c := by
        have hp1 : 1 ≤ p := hp.out.pos
        zify [hp1]; ring
      rw [hsum_c]
      exact Nat.mul_le_mul_left p (hle.trans_eq hnotM_card)
    · simp only [hmZ, ↓reduceIte, zero_add]
      by_cases hmK0 : m.1 ∈ K0
      · simp only [hmK0, ↓reduceIte]
        by_cases hne : Nonempty { x : X // x ∉ M ∧ m.1 * x = x * m.1 }
        · obtain ⟨x₀, hx₀M, hcomm₀⟩ := hne
          let Cm : Subgroup X := Subgroup.centralizer ({m.1} : Set X)
          have hnot_le : ¬ (M ≤ Cm) := by
            intro hMle
            have hsup : M ⊔ Subgroup.zpowers x₀ = ⊤ := sup_eq_top_of_index_prime_notMem hMidx hx₀M
            have hle_Cm : M ⊔ Subgroup.zpowers x₀ ≤ Cm :=
              sup_le hMle (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr
                hcomm₀.symm))
            have hCm_top : Cm = ⊤ := eq_top_iff.mpr (hsup.symm ▸ hle_Cm)
            exact hmZ (Subgroup.mem_center_iff.mpr fun g ↦ by
              have hgCm : g ∈ Cm := hCm_top.symm ▸ mem_top g
              exact Subgroup.mem_centralizer_singleton_iff.mp hgCm)
          have hinf_lt : Cm.subgroupOf M < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
            hnot_le fun u huM ↦ by
              have hu : (⟨u, huM⟩ : ↥M) ∈ Cm.subgroupOf M := htop.symm ▸ mem_top _
              exact hu
          have hidx_M : p ≤ (Cm.subgroupOf M).index := prime_le_index_of_lt_top hMp hinf_lt
          have hcard_inf : p * Nat.card ↥(Cm.subgroupOf M) ≤ Nat.card ↥M := by
            calc p * Nat.card ↥(Cm.subgroupOf M)
                ≤ (Cm.subgroupOf M).index * Nat.card ↥(Cm.subgroupOf M) :=
                    Nat.mul_le_mul_right _ hidx_M
              _ = Nat.card ↥M := (Cm.subgroupOf M).index_mul_card
          have hnotM_eq : Nat.card { x : X // x ∉ M ∧ m.1 * x = x * m.1 } =
              (p - 1) * Nat.card ↥(Cm.subgroupOf M) := by
            let πM : Cm →* X ⧸ M := (QuotientGroup.mk' M).comp Cm.subtype
            have hker_πM : πM.ker = (Cm ⊓ M).subgroupOf Cm := by
              ext ⟨y, hy⟩
              simp [πM, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
            have hrange_πM : πM.range = ⊤ := by
              rw [eq_top_iff]; intro q _
              obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
              have hsup : M ⊔ Subgroup.zpowers x₀ = ⊤ := sup_eq_top_of_index_prime_notMem hMidx hx₀M
              have hg_sup : g ∈ (M ⊔ Subgroup.zpowers x₀ : Subgroup X) := hsup.symm ▸ mem_top g
              have hmul_set : (↑(M ⊔ Subgroup.zpowers x₀) : Set X) =
                  (M : Set X) * (Subgroup.zpowers x₀ : Set X) :=
                Subgroup.normal_mul M (Subgroup.zpowers x₀)
              rw [← SetLike.mem_coe, hmul_set] at hg_sup
              obtain ⟨a, ha, u, ⟨k, rfl⟩, rfl⟩ := Set.mem_mul.mp hg_sup
              have hxk_Cm : x₀ ^ k ∈ Cm := Subgroup.mem_centralizer_singleton_iff.mpr
                ((Commute.zpow_left hcomm₀.symm k).eq)
              refine ⟨⟨x₀ ^ k, hxk_Cm⟩, ?_⟩
              change QuotientGroup.mk' M (x₀ ^ k) = QuotientGroup.mk' M (a * x₀ ^ k)
              rw [map_mul, show QuotientGroup.mk' M a = 1 from (QuotientGroup.eq_one_iff a).mpr ha,
                one_mul]
            have hCm_mul := πM.ker.card_mul_index
            have hCm_iso : Nat.card ↥((Cm ⊓ M).subgroupOf Cm) = Nat.card ↥(Cm ⊓ M) :=
              Nat.card_congr ⟨fun y ↦ ⟨y.1.1, y.2⟩, fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.1, y.2.2⟩,
                fun _ ↦ rfl, fun _ ↦ rfl⟩
            rw [Subgroup.index_ker, hrange_πM, Subgroup.card_top, ← M.index_eq_card, hMidx,
              hker_πM, hCm_iso, mul_comm] at hCm_mul
            have hCm_card : Nat.card ↥Cm = p * Nat.card ↥(Cm ⊓ M) := hCm_mul.symm
            have hCm_inf_card : Nat.card ↥(Cm ⊓ M) = Nat.card ↥(Cm.subgroupOf M) :=
              Nat.card_congr ⟨fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2.1⟩,
                fun y ↦ ⟨y.1.1, y.2, y.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
            have hC_split : Nat.card { x : X // x ∈ M ∧ m.1 * x = x * m.1 } +
                Nat.card { x : X // x ∉ M ∧ m.1 * x = x * m.1 } = Nat.card ↥Cm := by
              have hsp := natCard_subtype_split (fun x : { x : X // m.1 * x = x * m.1 } ↦ x.1 ∈ M)
              have e0 : { x : X // m.1 * x = x * m.1 } ≃ ↥Cm :=
                ⟨fun x ↦ ⟨x.1, Subgroup.mem_centralizer_singleton_iff.mpr x.2.symm⟩,
                 fun x ↦ ⟨x.1, (Subgroup.mem_centralizer_singleton_iff.mp x.2).symm⟩,
                 fun _ ↦ rfl, fun _ ↦ rfl⟩
              have e1 : { x : { x : X // m.1 * x = x * m.1 } // x.1 ∈ M } ≃
                  { x : X // x ∈ M ∧ m.1 * x = x * m.1 } :=
                ⟨fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩,
                  fun _ ↦ rfl, fun _ ↦ rfl⟩
              have e2 : { x : { x : X // m.1 * x = x * m.1 } // ¬ x.1 ∈ M } ≃
                  { x : X // x ∉ M ∧ m.1 * x = x * m.1 } :=
                ⟨fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩,
                  fun _ ↦ rfl, fun _ ↦ rfl⟩
              rw [← Nat.card_congr e1, ← Nat.card_congr e2, hsp, Nat.card_congr e0]
            have hM_cent : Nat.card { x : X // x ∈ M ∧ m.1 * x = x * m.1 } =
                Nat.card ↥(Cm.subgroupOf M) :=
              Nat.card_congr ⟨fun x ↦ ⟨⟨x.1, x.2.1⟩,
                Subgroup.mem_centralizer_singleton_iff.mpr x.2.2.symm⟩,
                fun x ↦ ⟨x.1.1, x.1.2, (Subgroup.mem_centralizer_singleton_iff.mp x.2).symm⟩,
                fun _ ↦ rfl, fun _ ↦ rfl⟩
            rw [hM_cent, hCm_card, hCm_inf_card] at hC_split
            have hp1 : 1 ≤ p := hp.out.pos
            have hsub : Nat.card { x : X // x ∉ M ∧ m.1 * x = x * m.1 } =
                p * Nat.card ↥(Cm.subgroupOf M) - Nat.card ↥(Cm.subgroupOf M) := by omega
            rw [hsub]
            have h1c : Nat.card ↥(Cm.subgroupOf M) = 1 * Nat.card ↥(Cm.subgroupOf M) :=
              (one_mul _).symm
            nth_rw 2 [h1c]; rw [← Nat.sub_mul]
          rw [hnotM_eq]
          calc p * ((p - 1) * Nat.card ↥(Cm.subgroupOf M))
              = (p - 1) * (p * Nat.card ↥(Cm.subgroupOf M)) := by ring
            _ ≤ (p - 1) * Nat.card ↥M := Nat.mul_le_mul_left _ hcard_inf
        · rw [not_nonempty_iff] at hne
          have h0 : Nat.card { x : X // x ∉ M ∧ m.1 * x = x * m.1 } = 0 := by
            rw [Nat.card_eq_zero]; exact Or.inl hne
          rw [h0, mul_zero]; exact Nat.zero_le _
      · simp only [hmK0, ↓reduceIte]
        have hempty : IsEmpty { x : X // x ∉ M ∧ m.1 * x = x * m.1 } := ⟨fun ⟨x, hxM, hcomm⟩ ↦ by
          have hxA : π x ∉ A := by
            intro hxA
            rw [hA_eq] at hxA
            obtain ⟨y, hyM, hyx⟩ := hxA
            have hker : y⁻¹ * x ∈ π.ker := by
              rw [MonoidHom.mem_ker, map_mul, map_inv, hyx, inv_mul_cancel]
            exact hxM ((mul_inv_cancel_left y x) ▸ M.mul_mem hyM (hπ_ker hker))
          have hsup : A ⊔ Subgroup.zpowers (π x) = ⊤ := sup_eq_top_of_index_prime_notMem hAidx hxA
          have hmA : π m.1 ∈ A := hA_eq ▸ ⟨m.1, m.2, rfl⟩
          have hle_cent : A ⊔ Subgroup.zpowers (π x) ≤ Subgroup.centralizer {π m.1} := by
            rw [sup_le_iff]; refine ⟨fun a ha ↦ ?_, fun u ⟨k, hk⟩ ↦ ?_⟩
            · rw [Subgroup.mem_centralizer_singleton_iff]
              exact congrArg Subtype.val (hAcomm.is_comm.comm ⟨a, ha⟩ ⟨π m.1, hmA⟩)
            · subst hk; rw [Subgroup.mem_centralizer_singleton_iff]
              have hcommπ : π x * π m.1 = π m.1 * π x := by rw [← map_mul, ← map_mul, hcomm]
              exact (Commute.zpow_left hcommπ k).eq
          have hcent_top : Subgroup.centralizer {π m.1} = ⊤ := eq_top_iff.mpr (hsup.symm ▸ hle_cent)
          exact hmK0 (hK0_def ▸ Subgroup.mem_center_iff.mpr fun q ↦
            Subgroup.mem_centralizer_singleton_iff.mp (hcent_top.symm ▸ mem_top q))⟩
        have h0 : Nat.card { x : X // x ∉ M ∧ m.1 * x = x * m.1 } = 0 := by
          rw [Nat.card_eq_zero]; exact Or.inl hempty
        rw [h0, mul_zero]
  have hsum_le : ∑ m : ↥M, p * Nat.card { x : X // x ∉ M ∧ m.1 * x = x * m.1 } ≤
      ∑ m : ↥M, ((if m.1 ∈ Subgroup.center X then (p - 1) * c else 0) +
        (if m.1 ∈ K0 then c else 0)) := Finset.sum_le_sum fun m _ ↦ hpt m
  rw [Finset.sum_add_distrib] at hsum_le
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    smul_eq_mul] at hsum_le
  have hZcard : (Finset.univ.filter (fun m : ↥M ↦ m.1 ∈ Subgroup.center X)).card =
      Nat.card ↥(Subgroup.center X) := by
    let eZ : { m : ↥M // m.1 ∈ Subgroup.center X } ≃ ↥(Subgroup.center X) :=
      ⟨fun m ↦ ⟨m.1.1, m.2⟩, fun z ↦ ⟨⟨z.1, hZH_le_M z.2⟩, z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_subtype, Fintype.card_congr eZ, ← Nat.card_eq_fintype_card]
  have hK0card : (Finset.univ.filter (fun m : ↥M ↦ m.1 ∈ K0)).card = Nat.card ↥K0 := by
    let eK : { m : ↥M // m.1 ∈ K0 } ≃ ↥K0 :=
      ⟨fun m ↦ ⟨m.1.1, m.2⟩, fun k ↦ ⟨⟨k.1, hK0_le_M k.2⟩, k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_subtype, Fintype.card_congr eK, ← Nat.card_eq_fintype_card]
  rw [hZcard, hK0card] at hsum_le
  refine hsum_le.trans_eq ?_
  dsimp [c]; ring

private lemma quotient_commutator_frattini_card_gt_prime {X : Type*} [Group X] [Finite X] {p : ℕ}
    [hp : Fact p.Prime] (hX : IsPGroup p X)
    (hidx : (derivedFrattiniCentralizer X).index = p)
    (hnc : ¬ IsMulCommutative X) :
    p < Nat.card (↥(commutator X) ⧸ frattini ↥(commutator X)) := by
  let M := derivedFrattiniCentralizer X
  have hH'_pg : IsPGroup p ↥(commutator X) := hX.to_subgroup _
  have hH'_ne_bot : commutator X ≠ ⊥ := fun hbot ↦
    hnc (Group.commutator_eq_bot_iff_isMulCommutative.mp hbot)
  have hH'_nt : Nontrivial ↥(commutator X) := (Subgroup.nontrivial_iff_ne_bot _).mpr hH'_ne_bot
  have hfrat_ne_top : frattini ↥(commutator X) ≠ ⊤ := by
    intro htop
    have hq_sub : Subsingleton (↥(commutator X) ⧸ frattini ↥(commutator X)) := by
      rw [htop]; exact QuotientGroup.subsingleton_quotient_top
    have hpow := hH'_pg.natCard_quotient_frattini_eq_pow_rank
    have hq1 : Nat.card (↥(commutator X) ⧸ frattini ↥(commutator X)) = 1 := Nat.card_unique
    rw [hq1] at hpow
    have hrank : Group.rank ↥(commutator X) = 0 := by
      by_contra hr0; exact (one_lt_pow₀ hp.out.one_lt hr0).ne hpow
    have hcyc : IsCyclic ↥(commutator X) := Group.isCyclic_iff_rank_le_one.mpr (by omega)
    have hr : Group.rank ↥(commutator X) = 1 := (Group.isCyclic_iff_rank_eq_one).mp hcyc
    omega
  have hquot_nt : Nontrivial (↥(commutator X) ⧸ frattini ↥(commutator X)) :=
    QuotientGroup.nontrivial_iff.mpr hfrat_ne_top
  have hdvd_p : p ∣ Nat.card (↥(commutator X) ⧸ frattini ↥(commutator X)) :=
    (hH'_pg.to_quotient _).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  by_contra hle
  have hcard_eq_p : Nat.card (↥(commutator X) ⧸ frattini ↥(commutator X)) = p :=
    Nat.le_antisymm (not_lt.mp hle) (Nat.le_of_dvd Nat.card_pos hdvd_p)
  have hcyc : IsCyclic (↥(commutator X) ⧸ frattini ↥(commutator X)) :=
    isCyclic_of_prime_card hcard_eq_p
  let α : X →* MulAut (↥(commutator X) ⧸ frattini ↥(commutator X)) :=
    { toFun := fun g ↦ MulAut.mapQuotient (frattini ↥(commutator X)) (MulAut.conjNormal g)
      map_one' := by ext q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q; simp
      map_mul' := fun g₁ g₂ ↦ by
        ext q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q; simp [MulAut.mapQuotient_mk] }
  have hker_α : α.ker = M := by
    ext g; rw [MonoidHom.mem_ker, mem_derivedFrattiniCentralizer_iff_conj_quotient_frattini]
    refine ⟨fun h u ↦ ?_, fun h ↦ ?_⟩
    · have hq := DFunLike.congr_fun h (QuotientGroup.mk u)
      change (MulAut.mapQuotient (frattini ↥(commutator X)) (MulAut.conjNormal g))
        (QuotientGroup.mk u) = QuotientGroup.mk u at hq
      rwa [MulAut.mapQuotient_mk] at hq
    · ext q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      change (MulAut.mapQuotient (frattini ↥(commutator X)) (MulAut.conjNormal g))
        (QuotientGroup.mk u) = QuotientGroup.mk u
      rw [MulAut.mapQuotient_mk]; exact h u
  have hidx_dvd : p ∣ Nat.card (MulAut (↥(commutator X) ⧸ frattini ↥(commutator X))) := by
    have hm : Nat.card α.range = p := by
      let eR := QuotientGroup.quotientKerEquivRange α
      rw [← Nat.card_congr eR.toEquiv, hker_α, ← Subgroup.index_eq_card, hidx]
    rw [← hm]; exact Subgroup.card_subgroup_dvd_card α.range
  have htot_eq : Nat.card (MulAut (↥(commutator X) ⧸ frattini ↥(commutator X))) = p - 1 := by
    have hcard_tot := IsCyclic.card_mulAut (G := ↥(commutator X) ⧸ frattini ↥(commutator X))
    rwa [hcard_eq_p, Nat.totient_prime hp.out] at hcard_tot
  rw [htot_eq] at hidx_dvd
  exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.out.one_lt)
    (Nat.sub_lt hp.out.pos Nat.one_pos)) hidx_dvd

private lemma combine_prop8_arithmetic {p cardX clX cardM clM crossN cardK0 cardZ : ℕ}
    (hp : 2 ≤ p) (hm_pos : 0 < cardM) (hz_pos : 0 < cardZ)
    (hM_comm : p ^ 3 * (cardM * clM) ≤ (p ^ 2 + p - 1) * cardM ^ 2)
    (hsplit : cardX * clX = cardM * clM + (p + 1) * crossN)
    (hcross : p * crossN ≤ (p - 1) * cardM * ((p - 1) * cardZ + cardK0))
    (hK0 : p ^ 2 * cardK0 ≤ cardM) :
    cardX * clX < cardM ^ 2 + (p ^ 2 - 1) * cardM * cardZ := by
  have h1 := Nat.mul_le_mul_left (p ^ 2 * (p + 1)) hcross
  have hp1 : 1 ≤ p := by omega
  have hp_sq_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp1
  have h2 : (p ^ 2 * (p + 1)) * ((p - 1) * cardM * cardK0) ≤ (p ^ 2 - 1) * cardM ^ 2 := by
    have hK0' := Nat.mul_le_mul_left ((p ^ 2 - 1) * cardM) hK0
    have heq : (p ^ 2 * (p + 1)) * ((p - 1) * cardM * cardK0) =
        (p ^ 2 - 1) * cardM * (p ^ 2 * cardK0) := by
      zify [hp1, hp_sq_ge]; ring
    rw [heq]; exact hK0'.trans_eq (by ring)
  have h3 : (p ^ 2 * (p + 1)) * ((p - 1) * cardM * ((p - 1) * cardZ + cardK0)) =
      p ^ 2 * (p ^ 2 - 1) * (p - 1) * cardM * cardZ +
        (p ^ 2 * (p + 1)) * ((p - 1) * cardM * cardK0) := by
    zify [hp1, hp_sq_ge]; ring
  rw [h3] at h1
  have hcross2 : p ^ 2 * (p + 1) * (p * crossN) ≤
      (p ^ 2 - 1) * cardM ^ 2 + p ^ 2 * (p ^ 2 - 1) * (p - 1) * cardM * cardZ := by
    calc p ^ 2 * (p + 1) * (p * crossN)
        ≤ p ^ 2 * (p ^ 2 - 1) * (p - 1) * cardM * cardZ +
            (p ^ 2 * (p + 1)) * ((p - 1) * cardM * cardK0) := h1
      _ ≤ p ^ 2 * (p ^ 2 - 1) * (p - 1) * cardM * cardZ + (p ^ 2 - 1) * cardM ^ 2 :=
            Nat.add_le_add_left h2 _
      _ = (p ^ 2 - 1) * cardM ^ 2 + p ^ 2 * (p ^ 2 - 1) * (p - 1) * cardM * cardZ := by ring
  have hX_mul : p ^ 3 * (cardX * clX) ≤
      (2 * p ^ 2 + p - 2) * cardM ^ 2 + p ^ 2 * (p ^ 2 - 1) * (p - 1) * cardM * cardZ := by
    have hsplit' : p ^ 3 * (cardX * clX) =
        p ^ 3 * (cardM * clM) + p ^ 2 * (p + 1) * (p * crossN) := by
      rw [hsplit]; ring
    rw [hsplit']
    have hcomb := Nat.add_le_add hM_comm hcross2
    have hge1 : 1 ≤ p ^ 2 + p := by omega
    have hge2 : 2 ≤ 2 * p ^ 2 + p := by nlinarith
    refine hcomb.trans_eq ?_
    zify [hge1, hp_sq_ge, hge2]; ring
  have hge2 : 2 ≤ 2 * p ^ 2 + p := by nlinarith
  have hstrict_z : ((p ^ 3 * (cardX * clX) : ℕ) : ℤ) <
      ((p ^ 3 * (cardM ^ 2 + (p ^ 2 - 1) * cardM * cardZ) : ℕ) : ℤ) := by
    have hle_z : ((p ^ 3 * (cardX * clX) : ℕ) : ℤ) ≤
        ((2 * p ^ 2 + p - 2) * cardM ^ 2 + p ^ 2 * (p ^ 2 - 1) * (p - 1) * cardM * cardZ : ℕ) :=
      Int.ofNat_le.mpr hX_mul
    zify [hp1, hp_sq_ge, hge2] at hle_z ⊢
    let pz : ℤ := (p : ℤ)
    let mz : ℤ := (cardM : ℤ)
    let zz : ℤ := (cardZ : ℤ)
    have hpz : 2 ≤ pz := Int.ofNat_le.mpr hp
    have hm_pos_z : 0 < mz := Int.natCast_pos.mpr hm_pos
    have hz_pos_z : 0 < zz := Int.natCast_pos.mpr hz_pos
    have h_m_nonneg : 0 ≤ (pz ^ 3 - (2 * pz ^ 2 + pz - 2)) * mz ^ 2 := by
      have hf : pz ^ 3 - (2 * pz ^ 2 + pz - 2) = (pz - 1) * (pz - 2) * (pz + 1) := by ring
      rw [hf]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) (sq_nonneg mz)
    have h_mz_pos : 0 < (pz ^ 3 * (pz ^ 2 - 1) - pz ^ 2 * (pz ^ 2 - 1) * (pz - 1)) * (mz * zz) := by
      have hf : pz ^ 3 * (pz ^ 2 - 1) - pz ^ 2 * (pz ^ 2 - 1) * (pz - 1) =
          pz ^ 2 * (pz ^ 2 - 1) := by ring
      rw [hf]
      have h1 : 0 < pz ^ 2 := pow_pos (by omega) 2
      have h2 : 0 < pz ^ 2 - 1 := by
        rw [show pz ^ 2 - 1 = (pz - 1) * (pz + 1) by ring]
        exact mul_pos (by omega) (by omega)
      exact mul_pos (mul_pos h1 h2) (mul_pos hm_pos_z hz_pos_z)
    have h_rhs_sub : (pz ^ 3 * (mz ^ 2 + (pz ^ 2 - 1) * mz * zz)) -
          ((2 * pz ^ 2 + pz - 2) * mz ^ 2 + pz ^ 2 * (pz ^ 2 - 1) * (pz - 1) * mz * zz) =
        (pz ^ 3 - (2 * pz ^ 2 + pz - 2)) * mz ^ 2 +
          (pz ^ 3 * (pz ^ 2 - 1) - pz ^ 2 * (pz ^ 2 - 1) * (pz - 1)) * (mz * zz) := by ring
    change ((p : ℤ) ^ 3 * ((cardX : ℤ) * (clX : ℤ))) ≤
      (2 * (p : ℤ) ^ 2 + (p : ℤ) - 2) * (cardM : ℤ) ^ 2 +
        (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - 1) * ((p : ℤ) - 1) * (cardM : ℤ) * (cardZ : ℤ) at hle_z
    change pz ^ 3 * (mz ^ 2 + (pz ^ 2 - 1) * mz * zz) -
          ((2 * pz ^ 2 + pz - 2) * mz ^ 2 + pz ^ 2 * (pz ^ 2 - 1) * (pz - 1) * mz * zz) =
        _ at h_rhs_sub
    have h_lt_z : (2 * pz ^ 2 + pz - 2) * mz ^ 2 + pz ^ 2 * (pz ^ 2 - 1) * (pz - 1) * mz * zz <
        pz ^ 3 * (mz ^ 2 + (pz ^ 2 - 1) * mz * zz) := by
      have hsum_pos : 0 < pz ^ 3 * (mz ^ 2 + (pz ^ 2 - 1) * mz * zz) -
          ((2 * pz ^ 2 + pz - 2) * mz ^ 2 + pz ^ 2 * (pz ^ 2 - 1) * (pz - 1) * mz * zz) := by
        rw [h_rhs_sub]; exact add_pos_of_nonneg_of_pos h_m_nonneg h_mz_pos
      omega
    exact lt_of_le_of_lt hle_z h_lt_z
  exact Nat.lt_of_mul_lt_mul_left (Int.ofNat_lt.mp hstrict_z)

private lemma non_abelian_derivedFrattiniCentralizer_upper_bound {F G H : Type*} [Field F] {p : ℕ}
    [CharP F p] [hp : Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H] (hG : IsPGroup p G)
    (hH : IsPGroup p H) (hGidx : (derivedFrattiniCentralizer G).index = p)
    [hNcomm : IsMulCommutative ↥(derivedFrattiniCentralizer G)]
    (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H)
    (hMnc : ¬ IsMulCommutative ↥(derivedFrattiniCentralizer H)) :
    Nat.card H * Nat.card (ConjClasses H) <
      Nat.card ↥(derivedFrattiniCentralizer H) ^ 2 +
        (p ^ 2 - 1) * Nat.card ↥(derivedFrattiniCentralizer H) *
          Nat.card ↥(Subgroup.center H) := by
  let M := derivedFrattiniCentralizer H
  have hMidx : M.index = p :=
    (index_derivedFrattiniCentralizer_eq_of_algEquiv hG hH e).symm.trans hGidx
  have hMnorm : M.Normal := normal_of_isPGroup_of_index_prime hH hMidx
  have hHnc : ¬ IsMulCommutative H := fun hHc ↦ hMnc inferInstance
  have hM'_le_frat : (commutator ↥M).map M.subtype ≤ derivedFrattini H :=
    commutator_derivedFrattiniCentralizer_le_of_algEquiv hG hH e
  let M' : Subgroup H := (commutator ↥M).map M.subtype
  have hM'_norm : M'.Normal := by
    have hch : (commutator ↥M).Characteristic := by
      rw [Subgroup.characteristic_iff_map_eq]; intro φ
      rw [_root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ φ.surjective]
    exact ⟨fun w hw g ↦ by
      obtain ⟨m, hm, rfl⟩ := hw
      have hconj := (Subgroup.characteristic_iff_map_eq.mp hch) (MulAut.conjNormal g)
      have hm' : MulAut.conjNormal g m ∈ commutator ↥M := by
        rw [← hconj]; exact ⟨m, hm, rfl⟩
      refine ⟨MulAut.conjNormal g m, hm', ?_⟩
      change M.subtype (MulAut.conjNormal g m) = g * M.subtype m * g⁻¹
      exact MulAut.conjNormal_apply g m⟩
  have hH'_card_gt : p < Nat.card (↥(commutator H) ⧸ frattini ↥(commutator H)) :=
    quotient_commutator_frattini_card_gt_prime hH hMidx hHnc
  have hM'_dvd_frat : Nat.card ↥M' ∣ Nat.card ↥(frattini ↥(commutator H)) := by
    let S : Subgroup ↥(commutator H) := M'.subgroupOf (commutator H)
    have hS_le : S ≤ frattini ↥(commutator H) := fun ⟨x, hx⟩ hxM' ↦ by
      obtain ⟨_, hfr⟩ := mem_derivedFrattini_iff.mp (hM'_le_frat hxM')
      exact hfr
    have hM'_le_comm : M' ≤ commutator H := hM'_le_frat.trans (derivedFrattini_le_commutator H)
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hM'_le_comm).toEquiv]
    exact Subgroup.card_dvd_of_le hS_le
  have hp_sq_dvd_quot : p ^ 2 ∣ Nat.card (↥(commutator H) ⧸ frattini ↥(commutator H)) := by
    have hp_quot : IsPGroup p (↥(commutator H) ⧸ frattini ↥(commutator H)) :=
      (hH.to_subgroup _).to_quotient _
    obtain ⟨t, ht⟩ := hp_quot.exists_card_eq
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have hle1 : t ≤ 1 := by omega
      have hpow : p ^ t ≤ p ^ 1 := Nat.pow_le_pow_right hp.out.pos hle1
      rw [← ht, pow_one] at hpow; omega
    rw [ht, ← Nat.sub_add_cancel ht2, pow_add]; exact dvd_mul_left _ _
  have hH'_card_ge : p ^ 2 * Nat.card ↥M' ≤ Nat.card ↥(commutator H) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini ↥(commutator H))
    have hle1 := Nat.le_of_dvd Nat.card_pos hp_sq_dvd_quot
    have hle2 := Nat.le_of_dvd Nat.card_pos hM'_dvd_frat
    calc p ^ 2 * Nat.card ↥M'
        ≤ Nat.card (↥(commutator H) ⧸ frattini ↥(commutator H)) *
            Nat.card ↥(frattini ↥(commutator H)) := Nat.mul_le_mul hle1 hle2
      _ = Nat.card ↥(commutator H) := hmul.symm
  let Q := H ⧸ M'; let π : H →* Q := QuotientGroup.mk' M'
  let A : Subgroup Q := M.map π
  have hM'_le_M : M' ≤ M := hM'_le_frat.trans (derivedFrattini_le_derivedFrattiniCentralizer H)
  have hker_le : π.ker ≤ M := by rw [QuotientGroup.ker_mk']; exact hM'_le_M
  have hAidx : A.index = p := by
    rw [← hMidx]; exact M.index_map_eq (QuotientGroup.mk'_surjective M') hker_le
  have hAcomm : IsMulCommutative ↥A := by
    refine ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext (by
      obtain ⟨a, ha, rfl⟩ := hu; obtain ⟨b, hb, rfl⟩ := hv
      change π a * π b = π b * π a
      rw [← mul_inv_eq_one, show π a * π b * (π b * π a)⁻¹ = π ((a * b) * (b * a)⁻¹) by
        rw [map_mul, map_inv, map_mul, map_mul]]
      have hcomm : (a * b) * (b * a)⁻¹ = ⁅a, b⁆ := by simp [commutatorElement_def]; group
      rw [hcomm]
      exact (QuotientGroup.eq_one_iff ⁅a, b⁆).mpr
        ⟨⁅(⟨a, ha⟩ : ↥M), ⟨b, hb⟩⁆,
          Subgroup.commutator_mem_commutator (mem_top _) (mem_top _), rfl⟩)⟩⟩
  have hM'_lt_H' : M' < commutator H := by
    refine lt_of_le_of_ne (hM'_le_frat.trans (derivedFrattini_le_commutator H)) fun heq ↦ ?_
    have h1 : p ^ 2 * Nat.card ↥(commutator H) ≤ Nat.card ↥(commutator H) := heq ▸ hH'_card_ge
    have hp_sq_gt : 1 < p ^ 2 := one_lt_pow₀ hp.out.one_lt (by decide)
    exact (lt_mul_of_one_lt_left (Nat.card_pos (α := ↥(commutator H))) hp_sq_gt).not_ge h1
  have hQnc : ¬ IsMulCommutative Q := fun hQc ↦ by
    have hle := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQc
    exact hM'_lt_H'.not_ge hle
  have hQ_comm_eq : Nat.card ↥(commutator Q) * Nat.card ↥M' = Nat.card ↥(commutator H) := by
    rw [Group.commutator_quotient_eq_map M']
    let f := (QuotientGroup.mk' M').domRestrict (commutator H)
    have hker_f : f.ker = M'.subgroupOf (commutator H) := by
      ext ⟨u, hu⟩; exact QuotientGroup.eq_one_iff u
    have hrange_f : f.range = (commutator H).map π := by ext q; simp [f, π]
    have hmul := f.ker.card_mul_index
    rw [Subgroup.index_ker, hrange_f, hker_f, Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      hM'_lt_H'.le).toEquiv, mul_comm] at hmul
    exact hmul
  have hA_card_eq : Nat.card ↥A * Nat.card ↥M' = Nat.card ↥M := by
    let f := (QuotientGroup.mk' M').domRestrict M
    have hker_f : f.ker = M'.subgroupOf M := by
      ext ⟨u, hu⟩; exact QuotientGroup.eq_one_iff u
    have hrange_f : f.range = A := by ext q; simp [f, A, π]
    have hmul := f.ker.card_mul_index
    rw [Subgroup.index_ker, hrange_f, hker_f, Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      hM'_le_M).toEquiv, mul_comm] at hmul
    exact hmul
  let K0 : Subgroup H := (Subgroup.center Q).comap π
  have hK0_le_M : K0 ≤ M := fun k hk ↦ by
    have hkA : π k ∈ A := center_le_of_isMulCommutative_of_index_prime hAidx hAcomm hQnc hk
    obtain ⟨m, hm, hmk⟩ := hkA
    have hkm' : k * m⁻¹ ∈ M' := (QuotientGroup.eq_one_iff (k * m⁻¹)).mp (by
      change π (k * m⁻¹) = 1; rw [map_mul, map_inv, hmk, mul_inv_cancel])
    have hk_eq : k = (k * m⁻¹) * m := (inv_mul_cancel_right k m).symm
    exact hk_eq ▸ M.mul_mem (hM'_le_M hkm') hm
  have hp_sq_le_Qcomm : p ^ 2 ≤ Nat.card ↥(commutator Q) := by
    have hM'_pos : 0 < Nat.card ↥M' := Nat.card_pos
    exact Nat.le_of_mul_le_mul_right (hH'_card_ge.trans_eq hQ_comm_eq.symm) hM'_pos
  have hK0_card_eq : Nat.card ↥K0 = Nat.card ↥(Subgroup.center Q) * Nat.card ↥M' := by
    let f := π.domRestrict K0
    have hM'_le_K0 : M' ≤ K0 := fun u hu ↦ by
      rw [Subgroup.mem_comap, show π u = 1 from (QuotientGroup.eq_one_iff u).mpr hu]
      exact one_mem _
    have hker_f : f.ker = M'.subgroupOf K0 := by
      ext ⟨u, hu⟩; exact QuotientGroup.eq_one_iff u
    have hrange_f : f.range = Subgroup.center Q := by
      ext q; refine ⟨fun ⟨⟨u, hu⟩, huq⟩ ↦ huq ▸ hu, fun hq ↦ ?_⟩
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective M' q
      exact ⟨⟨u, hq⟩, rfl⟩
    have hmul := f.ker.card_mul_index
    rw [Subgroup.index_ker, hrange_f, hker_f, Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      hM'_le_K0).toEquiv, mul_comm] at hmul
    exact hmul.symm
  have hK0_bound : p ^ 2 * Nat.card ↥K0 ≤ Nat.card ↥M := by
    have hQ_eq := abelian_index_prime_commutator_mul_center (hH.to_quotient M') hAidx hAcomm hQnc
    calc p ^ 2 * Nat.card ↥K0
        = p ^ 2 * (Nat.card ↥(Subgroup.center Q) * Nat.card ↥M') := by rw [hK0_card_eq]
      _ ≤ Nat.card ↥(commutator Q) * (Nat.card ↥(Subgroup.center Q) * Nat.card ↥M') :=
          Nat.mul_le_mul_right _ hp_sq_le_Qcomm
      _ = (Nat.card ↥(commutator Q) * Nat.card ↥(Subgroup.center Q)) * Nat.card ↥M' :=
          (mul_assoc _ _ _).symm
      _ = Nat.card ↥A * Nat.card ↥M' := by rw [hQ_eq]
      _ = Nat.card ↥M := hA_card_eq
  have hZM_bound : p ^ 2 * Nat.card ↥(Subgroup.center ↥M) ≤ Nat.card ↥M := by
    have hMpg : IsPGroup p ↥M := hH.to_subgroup M
    let ZM := Subgroup.center ↥M
    have hQnt : ¬ IsCyclic (↥M ⧸ ZM) :=
      fun hcyc ↦ hMnc (@isMulCommutative_of_isCyclic_quotient_center_self _ _ hcyc)
    have hp_quot : IsPGroup p (↥M ⧸ ZM) := hMpg.to_quotient ZM
    obtain ⟨t, ht⟩ := hp_quot.exists_card_eq
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have hle1 : t ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
      · rw [pow_zero] at ht
        have : Subsingleton (↥M ⧸ ZM) := Finite.card_le_one_iff_subsingleton.mp ht.le
        exact hQnt inferInstance
      · rw [pow_one] at ht
        exact hQnt (isCyclic_of_prime_card ht)
    have hp_sq_le : p ^ 2 ≤ Nat.card (↥M ⧸ ZM) := by
      rw [ht]; exact Nat.pow_le_pow_right hp.out.pos ht2
    calc p ^ 2 * Nat.card ↥ZM
        ≤ Nat.card (↥M ⧸ ZM) * Nat.card ↥ZM := Nat.mul_le_mul_right _ hp_sq_le
      _ = Nat.card ↥M := (Subgroup.card_eq_card_quotient_mul_card_subgroup ZM).symm
  have hM_classes : p * (Nat.card ↥M * Nat.card (ConjClasses ↥M)) ≤
      Nat.card ↥M ^ 2 + (p - 1) * Nat.card ↥M * Nat.card ↥(Subgroup.center ↥M) := by
    have hcent : ∀ x : ↥M, x ∉ Subgroup.center ↥M →
        p ≤ (Subgroup.centralizer ({x} : Set ↥M)).index := fun x hx ↦
      prime_le_index_of_lt_top (hH.to_subgroup M) (lt_top_iff_ne_top.mpr fun htop ↦
        hx (Subgroup.mem_center_iff.mpr fun y ↦ Subgroup.mem_centralizer_singleton_iff.mp
          (htop.symm ▸ mem_top y)))
    have hcp := Group.mul_card_conjClasses_le_card_add_sub_one_mul_card_center (G := ↥M)
      hp.out.pos hcent
    have hmul := Nat.mul_le_mul_left (Nat.card ↥M) hcp
    calc p * (Nat.card ↥M * Nat.card (ConjClasses ↥M))
        = Nat.card ↥M * (p * Nat.card (ConjClasses ↥M)) := by ring
      _ ≤ Nat.card ↥M * (Nat.card ↥M + (p - 1) * Nat.card ↥(Subgroup.center ↥M)) := hmul
      _ = Nat.card ↥M ^ 2 + (p - 1) * Nat.card ↥M * Nat.card ↥(Subgroup.center ↥M) := by ring
  have hM_comm_bound : p ^ 3 * (Nat.card ↥M * Nat.card (ConjClasses ↥M)) ≤
      (p ^ 2 + p - 1) * Nat.card ↥M ^ 2 := by
    have h1 := Nat.mul_le_mul_left (p ^ 2) hM_classes
    have h2 : p ^ 2 * ((p - 1) * Nat.card ↥M * Nat.card ↥(Subgroup.center ↥M)) ≤
        (p - 1) * Nat.card ↥M ^ 2 := by
      have hZM' := Nat.mul_le_mul_left ((p - 1) * Nat.card ↥M) hZM_bound
      calc p ^ 2 * ((p - 1) * Nat.card ↥M * Nat.card ↥(Subgroup.center ↥M))
          = (p - 1) * Nat.card ↥M * (p ^ 2 * Nat.card ↥(Subgroup.center ↥M)) := by ring
        _ ≤ (p - 1) * Nat.card ↥M * Nat.card ↥M := hZM'
        _ = (p - 1) * Nat.card ↥M ^ 2 := by ring
    have hp1 : 1 ≤ p := hp.out.pos
    have hp_add : 1 ≤ p ^ 2 + p := by omega
    calc p ^ 3 * (Nat.card ↥M * Nat.card (ConjClasses ↥M))
        = p ^ 2 * (p * (Nat.card ↥M * Nat.card (ConjClasses ↥M))) := by ring
      _ ≤ p ^ 2 * (Nat.card ↥M ^ 2 + (p - 1) * Nat.card ↥M * Nat.card ↥(Subgroup.center ↥M)) := h1
      _ = p ^ 2 * Nat.card ↥M ^ 2 +
            p ^ 2 * ((p - 1) * Nat.card ↥M * Nat.card ↥(Subgroup.center ↥M)) := by ring
      _ ≤ p ^ 2 * Nat.card ↥M ^ 2 + (p - 1) * Nat.card ↥M ^ 2 := Nat.add_le_add_left h2 _
      _ = (p ^ 2 + p - 1) * Nat.card ↥M ^ 2 := by zify [hp1, hp_add]; ring
  exact combine_prop8_arithmetic hp.out.two_le Nat.card_pos Nat.card_pos hM_comm_bound
    (card_comm_split_of_normal_index_prime M hMidx)
    (cross_comm_bound_of_normal_index_prime hMidx (hH.to_subgroup M) π
      (QuotientGroup.mk'_surjective M') hker_le A rfl hAcomm K0 rfl hK0_le_M)
    hK0_bound

/-- **Proposition 8 (`\label{prop}`), commutativity half**: if $G$ is a finite $p$-group over a
characteristic-$p$ field $F$ with $N = C_G(G' / \Phi(G'))$ abelian of index $p$, and $F[G] \simeq_F
F[H]$ for a finite $p$-group $H$, then $M = C_H(H' / \Phi(H'))$ is also abelian and of index $p$. -/
theorem derivedFrattiniCentralizer_isMulCommutative_of_algEquiv {F G H : Type*} [Field F] {p : ℕ}
    [CharP F p] [hp : Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H] (hG : IsPGroup p G)
    (hH : IsPGroup p H) (hGidx : (derivedFrattiniCentralizer G).index = p)
    [hNcomm : IsMulCommutative ↥(derivedFrattiniCentralizer G)]
    (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    IsMulCommutative ↥(derivedFrattiniCentralizer H) ∧
      (derivedFrattiniCentralizer H).index = p := by
  have hMidx : (derivedFrattiniCentralizer H).index = p :=
    (index_derivedFrattiniCentralizer_eq_of_algEquiv hG hH e).symm.trans hGidx
  refine ⟨?_, hMidx⟩
  by_contra hMnc
  have hGnc : ¬ IsMulCommutative G := by
    intro hGc
    have htop : derivedFrattiniCentralizer G = ⊤ := by
      rw [eq_top_iff]; intro g _
      rw [mem_derivedFrattiniCentralizer_iff]; intro u _
      rw [commutatorElement_def, hGc.is_comm.comm g u, mul_inv_cancel_right, mul_inv_cancel]
      exact one_mem _
    rw [htop, Subgroup.index_top] at hGidx
    exact hp.out.ne_one hGidx.symm
  have hG_cnt := abelian_index_prime_counting hG hGidx hNcomm hGnc
  have hH_lt := non_abelian_derivedFrattiniCentralizer_upper_bound hG hH hGidx e hMnc
  have hG_eq_H : Nat.card G = Nat.card H := natCard_eq_of_algEquiv e
  have hCl_eq : Nat.card (ConjClasses G) = Nat.card (ConjClasses H) :=
    natCard_conjClasses_eq_of_algEquiv e
  have hZ_eq : Nat.card ↥(Subgroup.center G) = Nat.card ↥(Subgroup.center H) :=
    natCard_center_eq_of_algEquiv hG hH e
  have hNM_eq : Nat.card ↥(derivedFrattiniCentralizer G) =
      Nat.card ↥(derivedFrattiniCentralizer H) := by
    have h1 := (derivedFrattiniCentralizer G).card_mul_index
    have h2 := (derivedFrattiniCentralizer H).card_mul_index
    rw [hGidx, hG_eq_H] at h1
    rw [hMidx] at h2
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (h1.trans h2.symm)
  rw [hG_eq_H, hCl_eq, hZ_eq, hNM_eq] at hG_cnt
  omega

/-- **Proposition 8 (`\label{prop}`), unconditional finite-$p$-group version**: if $G$ is a finite
$p$-group over a characteristic-$p$ field $F$ with $N = C_G(G' / \Phi(G'))$ abelian of index $p$,
and $F[G] \simeq_F F[H]$ for a finite $p$-group $H$, then $N \cong M = C_H(H' / \Phi(H'))$. -/
theorem nonempty_mulEquiv_derivedFrattiniCentralizer_of_algEquiv {F G H : Type*} [Field F] {p : ℕ}
    [CharP F p] [hp : Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H] (hG : IsPGroup p G)
    (hH : IsPGroup p H) (hGidx : (derivedFrattiniCentralizer G).index = p)
    [hNcomm : IsMulCommutative ↥(derivedFrattiniCentralizer G)]
    (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    Nonempty (↥(derivedFrattiniCentralizer G) ≃* ↥(derivedFrattiniCentralizer H)) := by
  have ⟨hMcomm, _⟩ := derivedFrattiniCentralizer_isMulCommutative_of_algEquiv hG hH hGidx e
  exact IsPGroup.nonempty_mulEquiv_of_restrictedLowerPCentralSeries_quotient_card_eq hp.out
    (hG.to_subgroup _) (hH.to_subgroup _)
    (restrictedLowerPCentralSeries_derivedFrattiniCentralizer_card_eq hG hH e)

/-- **Proposition 8 (`\label{prop}`), paper statement (`Group.rank G = 2`)**: if $G$ is a finite
$2$-generated $p$-group over a characteristic-$p$ field $F$ with $N = C_G(G' / \Phi(G'))$ abelian
of index $p$, and $F[G] \simeq_F F[H]$ for a finite $p$-group $H$, then $H$ is also $2$-generated,
$M = C_H(H' / \Phi(H'))$ is abelian of index $p$, and $N \cong M$. -/
theorem nonempty_mulEquiv_derivedFrattiniCentralizer_of_rank_two {F G H : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroup p G) (hH : IsPGroup p H) (hGrank : Group.rank G = 2)
    (hGidx : (derivedFrattiniCentralizer G).index = p)
    [hNcomm : IsMulCommutative ↥(derivedFrattiniCentralizer G)]
    (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    Group.rank H = 2 ∧ IsMulCommutative ↥(derivedFrattiniCentralizer H) ∧
      (derivedFrattiniCentralizer H).index = p ∧
      Nonempty (↥(derivedFrattiniCentralizer G) ≃* ↥(derivedFrattiniCentralizer H)) := by
  have hHrank : Group.rank H = 2 := (rank_eq_of_algEquiv hG hH e).symm.trans hGrank
  have ⟨hMcomm, hMidx⟩ := derivedFrattiniCentralizer_isMulCommutative_of_algEquiv hG hH hGidx e
  have hNiso := nonempty_mulEquiv_derivedFrattiniCentralizer_of_algEquiv hG hH hGidx e
  exact ⟨hHrank, hMcomm, hMidx, hNiso⟩

end Proposition8

end Papers.arxiv_2406_01810

end

