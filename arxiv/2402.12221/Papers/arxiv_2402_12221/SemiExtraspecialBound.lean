module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, "A lower bound on the size
   of maximal abelian subgroups", arXiv:2402.12221, https://arxiv.org/abs/2402.12221. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.PGroup.SemiExtraspecial
public import PaperLib.GroupTheory.PGroup.SemifieldGroup
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2402_12221.CentersOfCentralizers
public import Papers.arxiv_2402_12221.LowerBound
public import Papers.arxiv_2402_12221.MaximalAbelian

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.GroupTheory.Commutator

/-!
# Maximal Abelian Subgroups in Semi-Extraspecial and Ultraspecial $p$-Groups

This file formalizes Section 4 (`\label{ses}`) of Mark L. Lewis, "A lower bound on the size of
maximal abelian subgroups" (`arXiv:2402.12221`), together with the joint non-vacuity witness on an
ultraspecial $3$-group of order $3^9$.

## Main results

* `semiExtraspecial_sharp_bound` (Corollary `\label{threei}`, part (2)): in a finite
  semi-extraspecial $p$-group $G$ with $|G : Z(G)| = p^{2n}$, $|Z(G)| = p^m$, and maximal
  abelian subgroup $A$ of central index $|A : Z(G)| = p^a$, if $p^l = \max \{|Z : Z(G)| \mid Z \in
  \mathcal{Z}(G)\}$, then $a \ge 2n / (m + l)$.
* `semiExtraspecial_general_bound` (Corollary `\label{threei}`, part (1)): under the same
  hypotheses, $a \ge n / m$, and if $n \ge 2$ then $a \ge 2$.
* `extraspecial_maximal_abelian_natCard` (Section 4 extraspecial remark): in a finite
  extraspecial $p$-group with $|G : Z(G)| = p^{2n}$, Corollary `\label{threei}` gives
  $|A : Z(G)| \ge p^n$, and hence every maximal abelian subgroup $A$ satisfies $|A| = p^{n+1}$.
* `exists_ultraspecial_maximal_abelian_card_pow_add_two` (Section 4 unnamed Lemma): for every odd
  prime $p$ and $n \ge 3$, there exists an ultraspecial $p$-group of order $p^{3n}$ containing a
  maximal abelian subgroup of order $p^{n+2}$.
* `semiExtraspecial_conditional_bound` (Section 4 closing observation): assuming the dichotomy
  `(1)` from the closing question of Section 4, any maximal abelian subgroup $A$ with
  $|A : Z(G)| < p^n$ satisfies $a \ge 2kn / (m + l)$.
* `ultraspecial_three_three_witness`: joint witness at $p = 3, n = 3$ on the explicit generalized
  semifield group of order $3^9$ hitting equality $a = 2$ in `semiExtraspecial_general_bound`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2402_12221

public section

open scoped commutatorElement
open Group

/-! ### 1. Corollary `\label{threei}`: General and Sharp Bounds for S.E.S. Groups -/

/-- Corollary (`\label{threei}`, part (2)): in a finite semi-extraspecial $p$-group $G$ with
$|G : Z(G)| = p^{2n}$, $|Z(G)| = p^m$, and maximal abelian subgroup $A$ with $|A : Z(G)| = p^a$,
if $p^l = \max \{|Z : Z(G)| \mid Z \in \mathcal{Z}(G)\}$, then $a \ge 2n / (m + l)$. -/
theorem semiExtraspecial_sharp_bound {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsSemiExtraspecialPGroup p G) {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) {n m l a : ℕ}
    (hn : (Subgroup.center G).index = p ^ (2 * n))
    (hm : Nat.card ↥(Subgroup.center G) = p ^ m)
    (hl : IsGreatest { k : ℕ | ∃ Z ∈ centerCentralizerSet G,
      k = (Subgroup.center G).relIndex Z } (p ^ l))
    (ha : (Subgroup.center G).relIndex A = p ^ a) :
    (2 * (n : ℝ)) / ((m : ℝ) + (l : ℝ)) ≤ (a : ℝ) := by
  have hx₀ : ∃ x₀ : G, x₀ ∉ Subgroup.center G := by
    by_contra! hall
    exact hG.not_isMulCommutative
      (Subgroup.center_eq_top_iff.mp ((Subgroup.eq_top_iff' (Subgroup.center G)).mpr hall))
  obtain ⟨x₀, hx₀⟩ := hx₀
  have hb : IsGreatest { k : ℕ | ∃ x : G, x ∉ Subgroup.center G ∧
      k = (Subgroup.centralizer ({x} : Set G)).index } (p ^ m) := by
    refine ⟨⟨x₀, hx₀, ((hG.index_centralizer_eq_natCard_center hx₀).trans hm).symm⟩, ?_⟩
    rintro k ⟨x, hx, rfl⟩
    rw [hG.index_centralizer_eq_natCard_center hx, hm]
  have hmain := lower_bound_maximal_abelian hG.isPGroup hA hn hl hb ha
  simpa [Nat.cast_mul, Nat.cast_ofNat] using hmain

/-- Corollary (`\label{threei}`, part (1)): in a finite semi-extraspecial $p$-group $G$ with
$|G : Z(G)| = p^{2n}$, $|Z(G)| = p^m$, and maximal abelian subgroup $A$ with $|A : Z(G)| = p^a$,
we have $a \ge n / m$, and if $n \ge 2$ then $a \ge 2$. -/
theorem semiExtraspecial_general_bound {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsSemiExtraspecialPGroup p G) {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) {n m a : ℕ}
    (hn : (Subgroup.center G).index = p ^ (2 * n))
    (hm : Nat.card ↥(Subgroup.center G) = p ^ m)
    (ha : (Subgroup.center G).relIndex A = p ^ a) :
    (n : ℝ) / (m : ℝ) ≤ (a : ℝ) ∧ (2 ≤ n → 2 ≤ a) := by
  have hp : p.Prime := Fact.out
  have hp_gt1 : 1 < p := hp.one_lt
  obtain ⟨-, l, -, a', -, hl_pos, -, ha'_pos, -, hl, -, ha'⟩ :=
    exists_isGreatest_centerCentralizerSet_and_centralizer_index
      hG.isPGroup hG.not_isMulCommutative hA
  have ha'_eq : a' = a := Nat.pow_right_injective hp_gt1 (ha'.symm.trans ha)
  have hl_le_m : l ≤ m := by
    rcases hl.1 with ⟨Z, hZ, hZ_eq⟩
    rw [mem_centerCentralizerSet_iff] at hZ
    rcases hZ with ⟨g, hgZ, rfl⟩
    have hle_pow : p ^ l ≤ p ^ m := by
      rw [hZ_eq, ← hm, centerCentralizer_def]
      exact hG.relIndex_center_map_centralizer_le_natCard_center hgZ
    exact (Nat.pow_le_pow_iff_right hp_gt1).mp hle_pow
  have hm_pos : 1 ≤ m := le_trans hl_pos hl_le_m
  have hbound : (n : ℝ) / (m : ℝ) ≤ (a : ℝ) := by
    have hsharp := semiExtraspecial_sharp_bound hG hA hn hm hl ha
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_pos
    have hml_le : (m : ℝ) + (l : ℝ) ≤ 2 * (m : ℝ) := by
      have hlm : (l : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hl_le_m
      linarith
    have hml_pos : (0 : ℝ) < (m : ℝ) + (l : ℝ) := add_pos hmR hlR
    have h2n_nn : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    have hdiv_le : (2 * (n : ℝ)) / (2 * (m : ℝ)) ≤ (2 * (n : ℝ)) / ((m : ℝ) + (l : ℝ)) :=
      div_le_div_of_nonneg_left h2n_nn hml_pos hml_le
    have hdiv_eq : (n : ℝ) / (m : ℝ) = (2 * (n : ℝ)) / (2 * (m : ℝ)) := by
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      field_simp [hm0]
    exact hdiv_eq.symm ▸ hdiv_le.trans hsharp
  refine ⟨hbound, fun hn2 ↦ ?_⟩
  have ha1 : 1 ≤ a := ha'_eq ▸ ha'_pos
  by_contra! ha_lt
  have ha_eq1 : a = 1 := by omega
  have hrel_p : ((Subgroup.center G).relIndex A).Prime := by
    rw [ha, ha_eq1, pow_one]
    exact hp
  obtain ⟨g, -, hA_eq⟩ := exists_eq_centralizer_of_prime_relIndex hA hrel_p
  have hgZ : g ∉ Subgroup.center G := by
    intro hg_mem
    have hA_top : A = ⊤ := by
      rw [hA_eq, Subgroup.eq_top_iff']
      intro x
      exact Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp hg_mem x)
    apply hG.not_isMulCommutative
    have hcommA : IsMulCommutative ↥A := hA.1
    refine ⟨⟨fun x y ↦ ?_⟩⟩
    exact congrArg Subtype.val
      (hcommA.is_comm.comm ⟨x, hA_top ▸ Subgroup.mem_top x⟩ ⟨y, hA_top ▸ Subgroup.mem_top y⟩)
  have hA_idx : A.index = p ^ m := by
    rw [hA_eq, hG.index_centralizer_eq_natCard_center hgZ, hm]
  have hmul := Subgroup.relIndex_mul_index (center_le_of_maximal_abelian hA)
  rw [ha, ha_eq1, pow_one, hA_idx, hn, ← pow_succ'] at hmul
  have h1m : 2 * n = m + 1 := Nat.pow_right_injective hp_gt1 (hmul.symm)
  have hbv : p ^ (2 * m) ≤ p ^ (2 * n) := by
    simpa [hm, hn, ← pow_mul, mul_comm m 2] using hG.natCard_center_sq_le_index_center
  have hmn : m ≤ n := by
    have hle := (Nat.pow_le_pow_iff_right hp_gt1).mp hbv
    omega
  omega

/-! ### 2. Section 4 Remark: Maximal Abelian Subgroups of Extraspecial Groups -/

private lemma natCard_le_of_isotropic_bilinear {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (hSep : B.SeparatingLeft)
    (S : Set V) (hS_orth : ∀ s₁ ∈ S, ∀ s₂ ∈ S, B s₁ s₂ = 0) :
    Nat.card S * Nat.card S ≤ Nat.card V := by
  classical
  let W : Submodule (ZMod p) V := Submodule.span (ZMod p) S
  have horth_right : ∀ s ∈ S, ∀ w ∈ W, B s w = 0 := fun s hs w hw ↦
    Submodule.span_induction (fun u hu ↦ hS_orth s hs u hu) (map_zero (B s))
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
      (fun c u _ hu ↦ by rw [map_smul, hu, smul_zero]) hw
  have horth : ∀ w₁ ∈ W, ∀ w₂ ∈ W, B w₁ w₂ = 0 := fun w₁ hw₁ w₂ hw₂ ↦
    Submodule.span_induction (fun u hu ↦ horth_right u hu w₂ hw₂) (by simp)
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero])
      (fun c u _ hu ↦ by rw [map_smul, LinearMap.smul_apply, hu, smul_zero]) hw₁
  let liftFn (w : W) : Module.Dual (ZMod p) (V ⧸ W) :=
    W.liftQ (B w.1) fun v hv ↦ by
      rw [LinearMap.mem_ker]
      exact horth w.1 w.2 v hv
  let Φ : W →+ Module.Dual (ZMod p) (V ⧸ W) :=
    { toFun := liftFn
      map_zero' := LinearMap.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
        change liftFn 0 (W.mkQ v) = 0
        simp [liftFn]
      map_add' := fun w₁ w₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
        change liftFn (w₁ + w₂) (W.mkQ v) = liftFn w₁ (W.mkQ v) + liftFn w₂ (W.mkQ v)
        simp [liftFn] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply Subtype.ext
    refine hSep w.1 fun v ↦ ?_
    have hv : liftFn w (W.mkQ v) = 0 := DFunLike.congr_fun hw (W.mkQ v)
    simpa [liftFn] using hv
  have hS_le_W : Nat.card S ≤ Nat.card W :=
    Nat.card_le_card_of_injective (fun s : S ↦ (⟨s.1, Submodule.subset_span s.2⟩ : W))
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : W ↦ (x : V)) h)
  have hcard_mul : Nat.card (V ⧸ W) * Nat.card W = Nat.card V := by
    have hidx := W.toAddSubgroup.index_mul_card
    rwa [AddSubgroup.index_eq_card] at hidx
  have hcard_dual : Nat.card (Module.Dual (ZMod p) (V ⧸ W)) = Nat.card (V ⧸ W) :=
    (AddEquiv.refl (ZMod p)).natCard_linearMap_zmod
  have _ : Finite (V ⧸ W) :=
    Finite.of_surjective (fun v : V ↦ W.mkQ v) (Submodule.Quotient.mk_surjective W)
  have _ : Finite (Module.Dual (ZMod p) (V ⧸ W)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_dual]; exact Nat.card_pos.ne')
  have hW_le_VW : Nat.card W ≤ Nat.card (V ⧸ W) := by
    rw [← hcard_dual]
    exact Nat.card_le_card_of_injective Φ hΦ_inj
  calc Nat.card S * Nat.card S
      ≤ Nat.card W * Nat.card W := Nat.mul_le_mul hS_le_W hS_le_W
    _ ≤ Nat.card (V ⧸ W) * Nat.card W := Nat.mul_le_mul_right (Nat.card W) hW_le_VW
    _ = Nat.card V := hcard_mul

/-- Section 4 remark on extraspecial groups: in a finite extraspecial $p$-group $G$ with
$|G : Z(G)| = p^{2n}$, Corollary `\label{threei}` gives $|A : Z(G)| \ge p^n$, and hence every
maximal abelian subgroup $A$ satisfies $|A : Z(G)| = p^n$ and $|A| = p^{n+1}$. -/
theorem extraspecial_maximal_abelian_natCard {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsExtraspecialPGroup p G) {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) {n : ℕ}
    (hn : (Subgroup.center G).index = p ^ (2 * n)) :
    p ^ n ≤ (Subgroup.center G).relIndex A ∧
      (Subgroup.center G).relIndex A = p ^ n ∧
      Nat.card ↥A = p ^ (n + 1) := by
  classical
  have hp : p.Prime := Fact.out
  have hp_gt1 : 1 < p := hp.one_lt
  have hS : IsSemiExtraspecialPGroup p G := isSemiExtraspecialPGroup_of_isExtraspecial hG
  obtain ⟨-, -, -, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  have hm : Nat.card ↥(Subgroup.center G) = p ^ 1 := by simpa using hZcard
  obtain ⟨-, -, -, a, -, -, -, -, -, -, -, ha⟩ :=
    exists_isGreatest_centerCentralizerSet_and_centralizer_index
      hS.isPGroup hS.not_isMulCommutative hA
  have hgen := (semiExtraspecial_general_bound hS hA hn hm ha).1
  have hn_le_a : n ≤ a := by
    have hR : (n : ℝ) ≤ (a : ℝ) := by simpa using hgen
    exact Nat.cast_le.mp hR
  have h_pow_ge : p ^ n ≤ (Subgroup.center G).relIndex A := by
    rw [ha]
    exact Nat.pow_le_pow_right hp.pos hn_le_a
  have _ : Nontrivial ↥(Subgroup.center G) := hS.nontrivial_center
  obtain ⟨⟨z, hz⟩, hz_ne⟩ := exists_ne (1 : ↥(Subgroup.center G))
  have hz1 : z ≠ 1 := fun h ↦ hz_ne (Subtype.ext h)
  let Q := G ⧸ Subgroup.center G
  let S : Set (Additive Q) := {v | ∃ x ∈ A, v = Additive.ofMul (x : Q)}
  have hS_orth : ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      hG.commutatorForm hz hz1 s₁ s₂ = 0 := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    have hcommA : IsMulCommutative ↥A := hA.1
    have hcomm1 : ⁅x₁, x₂⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (setLike_mul_comm hx₁ hx₂)
    exact (hG.commutatorForm_eq_iff hz hz1 x₁ x₂ 0).mpr (by simpa using hcomm1)
  have h_iso := @natCard_le_of_isotropic_bilinear p _ (Additive Q)
    (@Additive.addCommGroup Q hG.commGroupQuotientCenter)
    hG.moduleZModAdditiveQuotientCenter
    (inferInstanceAs (Finite Q))
    (hG.commutatorForm hz hz1)
    (hG.nondegenerate_commutatorForm hz hz1).1
    S hS_orth
  let eS : S ≃ A.map (QuotientGroup.mk' (Subgroup.center G)) :=
    { toFun := fun s ↦ ⟨s.1.toMul, by
        rcases s.2 with ⟨x, hx, hx_eq⟩
        exact ⟨x, hx, by rw [hx_eq, toMul_ofMul]; rfl⟩⟩
      invFun := fun q ↦ ⟨Additive.ofMul q.1, by
        rcases q.2 with ⟨x, hx, hx_eq⟩
        exact ⟨x, hx, by rw [← hx_eq]; rfl⟩⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (ofMul_toMul v)
      right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (toMul_ofMul q) }
  have hcard_S : Nat.card S = p ^ a := by
    rw [Nat.card_congr eS, ← ha, ← Subgroup.relIndex_ker (K := A)
      (QuotientGroup.mk' (Subgroup.center G)), QuotientGroup.ker_mk']
  have hcard_V : Nat.card (Additive Q) = p ^ (2 * n) := by
    rw [Nat.card_congr Additive.toMul, ← Subgroup.index_eq_card, hn]
  have hpow_le : p ^ (2 * a) ≤ p ^ (2 * n) := by
    calc p ^ (2 * a) = p ^ a * p ^ a := by rw [← pow_add, two_mul]
      _ = Nat.card S * Nat.card S := by rw [hcard_S]
      _ ≤ Nat.card (Additive Q) := h_iso
      _ = p ^ (2 * n) := hcard_V
  have ha_le_n : a ≤ n := by
    have hle := (Nat.pow_le_pow_iff_right hp_gt1).mp hpow_le
    omega
  have ha_eq_n : a = n := le_antisymm ha_le_n hn_le_a
  have hrel_eq : (Subgroup.center G).relIndex A = p ^ n := ha.trans (by rw [ha_eq_n])
  have hZ_le_A : Subgroup.center G ≤ A := center_le_of_maximal_abelian hA
  have hA_mul := ((Subgroup.center G).subgroupOf A).card_mul_index
  have hZ_sub : Nat.card ↥((Subgroup.center G).subgroupOf A) = p := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_A).toEquiv, hZcard]
  have hA_card : Nat.card ↥A = p ^ (n + 1) := by
    rw [← hA_mul, hZ_sub, show ((Subgroup.center G).subgroupOf A).index =
      (Subgroup.center G).relIndex A from rfl, hrel_eq, pow_succ']
  exact ⟨h_pow_ge, hrel_eq, hA_card⟩

/-! ### 3. Section 4 Unnamed Lemma: Sharpness in Ultraspecial Groups of Order $p^{3n}$ -/

private noncomputable def twistBasis (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    Module.Basis (Fin n) (ZMod p) (GaloisField p n) :=
  Module.finBasisOfFinrankEq (ZMod p) (GaloisField p n) (GaloisField.finrank p (by omega))

private lemma twistBasis_coord_self {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (i : Fin n) :
    (twistBasis p n hn).coord i (twistBasis p n hn i) = 1 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

private lemma twistBasis_coord_ne {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) {i j : Fin n}
    (hij : i ≠ j) :
    (twistBasis p n hn).coord i (twistBasis p n hn j) = 0 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hij]

private def finCastSub {n : ℕ} (k : Fin (n - 2)) : Fin n :=
  ⟨k.1, lt_of_lt_of_le k.isLt (Nat.sub_le n 2)⟩

private def finAddTwo {n : ℕ} (k : Fin (n - 2)) : Fin n :=
  ⟨k.1 + 2, Nat.add_lt_of_lt_sub k.isLt⟩

private def finSubTwo {n : ℕ} {j : Fin n} (hj : 2 ≤ j.1) : Fin (n - 2) :=
  ⟨j.1 - 2, Nat.sub_lt_sub_right hj j.isLt⟩

private noncomputable def twistAlt (p n : ℕ) [Fact p.Prime] (hn : 3 ≤ n) :
    GaloisField p n →ₗ[ZMod p] GaloisField p n →ₗ[ZMod p] GaloisField p n :=
  let b := twistBasis p n (by omega)
  let γ : ZMod p := (2 : ZMod p)⁻¹
  LinearMap.mk₂ (ZMod p)
    (fun u v ↦ γ • ∑ k : Fin (n - 2),
      (b.coord ⟨1, by omega⟩ u * b.coord (finAddTwo k) v -
       b.coord (finAddTwo k) u * b.coord ⟨1, by omega⟩ v) •
        b (finCastSub k))
    (fun u₁ u₂ v ↦ by
      rw [← smul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_add, ← add_smul]
      congr 1
      ring)
    (fun c u v ↦ by
      rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_smul, smul_eq_mul, smul_smul]
      congr 1
      ring)
    (fun u v₁ v₂ ↦ by
      rw [← smul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_add, ← add_smul]
      congr 1
      ring)
    (fun c u v ↦ by
      rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_smul, smul_eq_mul, smul_smul]
      congr 1
      ring)

private lemma twistAlt_self {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (y : GaloisField p n) :
    twistAlt p n hn y y = 0 := by
  dsimp [twistAlt]
  have hsum : (∑ k : Fin (n - 2),
      ((twistBasis p n (by omega)).coord ⟨1, by omega⟩ y *
        (twistBasis p n (by omega)).coord (finAddTwo k) y -
       (twistBasis p n (by omega)).coord (finAddTwo k) y *
        (twistBasis p n (by omega)).coord ⟨1, by omega⟩ y) •
        twistBasis p n (by omega) (finCastSub k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [mul_comm ((twistBasis p n (by omega)).coord (finAddTwo k) y), sub_self, zero_smul]
  rw [hsum, smul_zero]

private lemma twistAlt_zero_annihilates {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n)
    (w : GaloisField p n) :
    twistAlt p n hn (twistBasis p n (by omega) ⟨0, by omega⟩) w = 0 := by
  dsimp [twistAlt]
  have h1 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have h2 : ∀ k : Fin (n - 2), finAddTwo k ≠ ⟨0, by omega⟩ := fun k ↦ by
    simp [finAddTwo, Fin.ext_iff]
  have hsum : (∑ k : Fin (n - 2),
      ((twistBasis p n (by omega)).coord ⟨1, by omega⟩
          (twistBasis p n (by omega) ⟨0, by omega⟩) *
        (twistBasis p n (by omega)).coord (finAddTwo k) w -
       (twistBasis p n (by omega)).coord (finAddTwo k)
          (twistBasis p n (by omega) ⟨0, by omega⟩) *
        (twistBasis p n (by omega)).coord ⟨1, by omega⟩ w) •
        twistBasis p n (by omega) (finCastSub k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [twistBasis_coord_ne (by omega) h1, twistBasis_coord_ne (by omega) (h2 k),
        zero_mul, zero_mul, sub_zero, zero_smul]
  rw [hsum, smul_zero]

private lemma two_zmod_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  exact hp2 (le_antisymm hle (Fact.out : p.Prime).two_le)

private abbrev TwistSemifieldGroup (p n : ℕ) [Fact p.Prime] (hn : 3 ≤ n) :=
  GeneralizedSemifieldGroup (GeneralizedSemifieldGroup.semifieldMulBilin p (GaloisField p n))
    (twistAlt p n hn) (twistAlt_self hn)

private noncomputable def twistSubgroupA (p n : ℕ) [Fact p.Prime] (hn : 3 ≤ n) :
    Subgroup (TwistSemifieldGroup p n hn) :=
  let b := twistBasis p n (by omega)
  Subgroup.centralizer ({⟨0, b ⟨0, by omega⟩, 0⟩} : Set (TwistSemifieldGroup p n hn)) ⊓
    Subgroup.centralizer ({⟨0, b ⟨1, by omega⟩, 0⟩} : Set (TwistSemifieldGroup p n hn))

private lemma mem_twistSubgroupA_iff {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 3 ≤ n)
    {g : TwistSemifieldGroup p n hn} :
    g ∈ twistSubgroupA p n hn ↔
      g.x = 0 ∧ ∀ j : Fin n, 2 ≤ j.1 → (twistBasis p n (by omega)).coord j g.y = 0 := by
  let b := twistBasis p n (by omega)
  let F := GaloisField p n
  have hαR : ∀ v : F, v ≠ 0 →
      Function.Bijective ((GeneralizedSemifieldGroup.semifieldMulBilin p F).flip v) :=
    fun v hv ↦ NonAssocRing.IsRightDivisionRing.bijective_mul_right v hv
  have hcent0 : Subgroup.centralizer
      ({⟨0, b ⟨0, by omega⟩, 0⟩} : Set (TwistSemifieldGroup p n hn)) =
      GeneralizedSemifieldGroup.subgroupB
        (GeneralizedSemifieldGroup.semifieldMulBilin p F) (twistAlt p n hn) (twistAlt_self hn) :=
    GeneralizedSemifieldGroup.centralizer_zero_left hαR (b.ne_zero ⟨0, by omega⟩)
      (twistAlt_zero_annihilates hn)
  rw [twistSubgroupA, Subgroup.mem_inf, hcent0, GeneralizedSemifieldGroup.mem_subgroupB_iff]
  refine and_congr_right fun hgx ↦ ?_
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq,
    ← commutatorElement_eq_one_iff_mul_comm, GeneralizedSemifieldGroup.ext_iff]
  simp only [GeneralizedSemifieldGroup.commutatorElement_x, GeneralizedSemifieldGroup.one_x,
    GeneralizedSemifieldGroup.commutatorElement_y, GeneralizedSemifieldGroup.one_y,
    GeneralizedSemifieldGroup.commutatorElement_z, GeneralizedSemifieldGroup.one_z,
    hgx, map_zero, LinearMap.zero_apply, sub_zero, zero_add, true_and]
  have h2ne : (2 : ZMod p) ≠ 0 := two_zmod_ne_zero hp2
  have hcalc : ∀ y : F,
      (2 : ℕ) • twistAlt p n hn y (b ⟨1, by omega⟩) =
        ∑ k : Fin (n - 2), (- b.coord (finAddTwo k) y) • b (finCastSub k) := by
    intro y
    rw [← Nat.cast_smul_eq_nsmul (ZMod p) 2, Nat.cast_ofNat]
    dsimp [twistAlt]
    rw [smul_smul, mul_inv_cancel₀ h2ne, one_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_ne : finAddTwo k ≠ ⟨1, by omega⟩ := by
      simp [finAddTwo, Fin.ext_iff]
    rw [twistBasis_coord_self (by omega) ⟨1, by omega⟩,
      twistBasis_coord_ne (by omega) hk_ne, mul_zero, zero_sub, mul_one]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · rw [hcalc] at h
    have hcoord := congrArg (b.coord (finCastSub (finSubTwo hj))) h
    rw [map_sum, map_zero] at hcoord
    have hsingle : (∑ k : Fin (n - 2),
        b.coord (finCastSub (finSubTwo hj))
          ((- b.coord (finAddTwo k) g.y) • b (finCastSub k))) =
        - b.coord (finAddTwo (finSubTwo hj)) g.y := by
      rw [Finset.sum_eq_single (finSubTwo hj)]
      · rw [map_smul, twistBasis_coord_self (by omega) _, smul_eq_mul, mul_one]
      · intro k _ hkne
        have hne : finCastSub (finSubTwo hj) ≠ finCastSub k := by
          intro heq
          apply hkne
          exact Fin.ext (congrArg Fin.val heq).symm
        rw [map_smul, twistBasis_coord_ne (by omega) hne, smul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ (finSubTwo hj)) hmem
    rw [hsingle, neg_eq_zero] at hcoord
    have hj_eq : finAddTwo (finSubTwo hj) = j := Fin.ext (Nat.sub_add_cancel hj)
    exact hj_eq ▸ hcoord
  · rw [hcalc]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [h (finAddTwo k) (Nat.le_add_left 2 k.1), neg_zero, zero_smul]

private lemma twistSubgroupA_isMulCommutative {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 3 ≤ n) :
    IsMulCommutative ↥(twistSubgroupA p n hn) := by
  refine IsMulCommutative.of_setLike_mul_comm fun g₁ hg₁ g₂ hg₂ ↦ ?_
  rw [mem_twistSubgroupA_iff hp2 hn] at hg₁ hg₂
  rw [← commutatorElement_eq_one_iff_mul_comm]
  have hβ0 : twistAlt p n hn g₁.y g₂.y = 0 := by
    dsimp [twistAlt]
    have hsum : (∑ k : Fin (n - 2),
        ((twistBasis p n (by omega)).coord ⟨1, by omega⟩ g₁.y *
          (twistBasis p n (by omega)).coord (finAddTwo k) g₂.y -
         (twistBasis p n (by omega)).coord (finAddTwo k) g₁.y *
          (twistBasis p n (by omega)).coord ⟨1, by omega⟩ g₂.y) •
          twistBasis p n (by omega) (finCastSub k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [hg₁.2 (finAddTwo k) (Nat.le_add_left 2 k.1),
          hg₂.2 (finAddTwo k) (Nat.le_add_left 2 k.1),
          mul_zero, zero_mul, sub_self, zero_smul]
    rw [hsum, smul_zero]
  ext <;> simp [hg₁.1, hg₂.1, hβ0]

private lemma twistSubgroupA_maximal {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 3 ≤ n) :
    Maximal (fun H : Subgroup (TwistSemifieldGroup p n hn) ↦ IsMulCommutative ↥H)
      (twistSubgroupA p n hn) := by
  refine ⟨twistSubgroupA_isMulCommutative hp2 hn, fun H hH hAH h hmem ↦ ?_⟩
  let b := twistBasis p n (by omega)
  have hcommH : IsMulCommutative ↥H := hH
  have ha0 : (⟨0, b ⟨0, by omega⟩, 0⟩ : TwistSemifieldGroup p n hn) ∈ twistSubgroupA p n hn :=
    (mem_twistSubgroupA_iff hp2 hn).mpr ⟨rfl, fun j hj ↦
      twistBasis_coord_ne (by omega) (by simp [Fin.ext_iff]; omega)⟩
  have ha1 : (⟨0, b ⟨1, by omega⟩, 0⟩ : TwistSemifieldGroup p n hn) ∈ twistSubgroupA p n hn :=
    (mem_twistSubgroupA_iff hp2 hn).mpr ⟨rfl, fun j hj ↦
      twistBasis_coord_ne (by omega) (by simp [Fin.ext_iff]; omega)⟩
  rw [twistSubgroupA, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  exact ⟨setLike_mul_comm hmem (hAH ha0), setLike_mul_comm hmem (hAH ha1)⟩

private lemma twistSubgroupA_natCard {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 3 ≤ n) :
    Nat.card ↥(twistSubgroupA p n hn) = p ^ (n + 2) := by
  let b := twistBasis p n (by omega)
  let e₀ := b ⟨0, by omega⟩
  let e₁ := b ⟨1, by omega⟩
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  let e : ↥(twistSubgroupA p n hn) ≃ ZMod p × ZMod p × GaloisField p n :=
    { toFun := fun g ↦ (b.coord ⟨0, by omega⟩ g.1.y, b.coord ⟨1, by omega⟩ g.1.y, g.1.z)
      invFun := fun t ↦ ⟨⟨0, t.1 • e₀ + t.2.1 • e₁, t.2.2⟩,
        (mem_twistSubgroupA_iff hp2 hn).mpr ⟨rfl, fun j hj ↦ by
          have hj0 : j ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]; omega
          have hj1 : j ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]; omega
          rw [map_add, map_smul, map_smul, twistBasis_coord_ne (by omega) hj0,
            twistBasis_coord_ne (by omega) hj1, smul_zero, smul_zero, add_zero]⟩⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        have hg' := (mem_twistSubgroupA_iff hp2 hn).mp hg
        have hy_eq : b.coord ⟨0, by omega⟩ g.y • e₀ + b.coord ⟨1, by omega⟩ g.y • e₁ = g.y := by
          refine b.ext_elem fun j ↦ ?_
          change b.coord j (b.coord ⟨0, by omega⟩ g.y • b ⟨0, by omega⟩ +
            b.coord ⟨1, by omega⟩ g.y • b ⟨1, by omega⟩) = b.coord j g.y
          rw [map_add, map_smul, map_smul]
          by_cases hj0 : j = ⟨0, by omega⟩
          · subst hj0
            rw [twistBasis_coord_self (by omega) ⟨0, by omega⟩,
              twistBasis_coord_ne (by omega) h01, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
              add_zero]
          · by_cases hj1 : j = ⟨1, by omega⟩
            · subst hj1
              rw [twistBasis_coord_ne (by omega) h10,
                twistBasis_coord_self (by omega) ⟨1, by omega⟩, smul_eq_mul, smul_eq_mul,
                mul_zero, mul_one, zero_add]
            · have hj_lt : j.1 < n := j.isLt
              have hj2 : 2 ≤ j.1 := by
                have hne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
                have hne1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
                omega
              rw [twistBasis_coord_ne (by omega) hj0, twistBasis_coord_ne (by omega) hj1,
                smul_zero, smul_zero, add_zero, hg'.2 j hj2]
        exact Subtype.ext (GeneralizedSemifieldGroup.ext hg'.1.symm hy_eq rfl)
      right_inv := fun ⟨c₀, c₁, z⟩ ↦ by
        ext <;> dsimp only
        · rw [map_add, map_smul, map_smul, twistBasis_coord_self (by omega) ⟨0, by omega⟩,
            twistBasis_coord_ne (by omega) h01, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
            add_zero]
        · rw [map_add, map_smul, map_smul, twistBasis_coord_ne (by omega) h10,
            twistBasis_coord_self (by omega) ⟨1, by omega⟩, smul_eq_mul, smul_eq_mul, mul_zero,
            mul_one, zero_add] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    GaloisField.card p n (by omega), pow_add p n 2]
  ring

/-- Section 4 unnamed Lemma: for every odd prime $p$ and every $n \ge 3$, there exists an
ultraspecial $p$-group of order $p^{3n}$ containing a maximal abelian subgroup of order
$p^{n+2}$. -/
theorem exists_ultraspecial_maximal_abelian_card_pow_add_two {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {n : ℕ} (hn : 3 ≤ n) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsUltraspecialPGroup p G ∧
      Nat.card G = p ^ (3 * n) ∧
      ∃ A : Subgroup G,
        Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A ∧
        Nat.card ↥A = p ^ (n + 2) := by
  obtain ⟨hU, hGcard⟩ := GeneralizedSemifieldGroup.isUltraspecialPGroup_galoisField
    (p := p) (n := n) hp2 (by omega) (twistAlt p n hn) (twistAlt_self hn)
  refine ⟨TwistSemifieldGroup p n hn, inferInstance, inferInstance, hU, hGcard,
    twistSubgroupA p n hn, twistSubgroupA_maximal hp2 hn, twistSubgroupA_natCard hp2 hn⟩

/-! ### 4. Section 4 Closing Conditional Observation -/

private noncomputable def sesChainSup {G : Type*} [Group G] (Q : Subgroup G) {t : ℕ}
    (g : Fin t → G) (k : ℕ) : Subgroup G :=
  Q ⊔ ⨆ j : Fin t, if j.1 < k then centerCentralizer G (g j) else ⊥

private lemma sesChainSup_zero {G : Type*} [Group G] (Q : Subgroup G) {t : ℕ} (g : Fin t → G) :
    sesChainSup Q g 0 = Q := by
  unfold sesChainSup
  simp

private lemma sesChainSup_self {G : Type*} [Group G] (Q : Subgroup G) {t : ℕ} (g : Fin t → G) :
    sesChainSup Q g t = Q ⊔ ⨆ j : Fin t, centerCentralizer G (g j) := by
  unfold sesChainSup
  congr 1
  exact iSup_congr fun j ↦ by simp [j.isLt]

private lemma sesChainSup_succ {G : Type*} [Group G] (Q : Subgroup G) {t : ℕ} (g : Fin t → G)
    (k : Fin t) :
    sesChainSup Q g (k.1 + 1) = sesChainSup Q g k.1 ⊔ centerCentralizer G (g k) := by
  unfold sesChainSup
  rw [sup_assoc]
  congr 1
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j ↦ ?_
    split_ifs with hj
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · refine le_sup_of_le_left (le_iSup_of_le j ?_)
        simp [hlt]
      · have hjk : j = k := Fin.ext heq
        subst hjk
        exact le_sup_right
    · exact bot_le
  · refine sup_le (iSup_le fun j ↦ ?_) (le_iSup_of_le k ?_)
    · split_ifs with hj
      · refine le_iSup_of_le j ?_
        simp [Nat.lt_succ_of_lt hj]
      · exact bot_le
    · simp

private lemma sesChainSup_cons_succ {G : Type*} [Group G] (Q : Subgroup G) {t' : ℕ} (x : G)
    (g' : Fin t' → G) (m : ℕ) :
    sesChainSup Q (Fin.cons x g') (m + 1) = sesChainSup (Q ⊔ centerCentralizer G x) g' m := by
  unfold sesChainSup
  rw [sup_assoc]
  congr 1
  refine le_antisymm ?_ ?_
  · refine iSup_le (Fin.cases ?_ fun j ↦ ?_)
    · simp
    · split_ifs with hj
      · refine le_sup_of_le_right (le_iSup_of_le j ?_)
        simp [Nat.succ_lt_succ_iff.mp hj]
      · exact bot_le
  · refine sup_le (le_iSup_of_le (0 : Fin (t' + 1)) (by simp)) (iSup_le fun j ↦ ?_)
    split_ifs with hj
    · refine le_iSup_of_le j.succ ?_
      simp [Nat.succ_lt_succ hj]
    · exact bot_le

private lemma sesChainSup_mono {G : Type*} [Group G] (Q : Subgroup G) {t : ℕ} (g : Fin t → G)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : sesChainSup Q g k₁ ≤ sesChainSup Q g k₂ := by
  unfold sesChainSup
  refine sup_le_sup_left (iSup_le fun j ↦ ?_) Q
  split_ifs with hj
  · refine le_iSup_of_le j ?_
    simp [lt_of_lt_of_le hj hk]
  · exact bot_le

private lemma sesChainSup_le_of_le {G : Type*} [Group G] {A Q : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) (hQA : Q ≤ A) {t : ℕ}
    {g : Fin t → G} (hg : ∀ i, g i ∈ A) (k : ℕ) : sesChainSup Q g k ≤ A := by
  unfold sesChainSup
  refine sup_le hQA (iSup_le fun i ↦ ?_)
  split_ifs
  · exact centerCentralizer_le_of_maximal_abelian hA (hg i)
  · exact bot_le

private lemma relIndex_sesChainSup {G : Type*} [Group G] {Q : Subgroup G} {t : ℕ}
    (g : Fin t → G) (k : ℕ) (hk : k ≤ t) :
    Q.relIndex (sesChainSup Q g k) =
      ∏ j : Fin k, (sesChainSup Q g j.1).relIndex (sesChainSup Q g (j.1 + 1)) := by
  induction k with
  | zero =>
    rw [sesChainSup_zero, Subgroup.relIndex_self, Finset.prod_eq_one fun j _ ↦ j.elim0]
  | succ k ih =>
    have h1 : Q ≤ sesChainSup Q g k := le_sup_left
    have h2 : sesChainSup Q g k ≤ sesChainSup Q g (k + 1) := sesChainSup_mono Q g (Nat.le_succ k)
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ h1 h2, ih (Nat.le_of_succ_le hk),
      Fin.prod_univ_castSucc]
    simp

private lemma exists_irredundant_ses_chain_aux {G : Type*} [Group G] [Finite G] {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) :
    ∀ (m : ℕ) (Q : Subgroup G), Q ≤ A → Q.relIndex A = m →
      ∃ (t : ℕ) (g : Fin t → G),
        (∀ i, g i ∈ A ∧ g i ∉ Q) ∧
        A = sesChainSup Q g t ∧
        ∀ k : Fin t, g k ∉ sesChainSup Q g k.1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Q hQA hm
    by_cases hEq : Q = A
    · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, ?_, fun k ↦ k.elim0⟩
      rw [sesChainSup_zero, hEq]
    · have hlt : Q < A := lt_of_le_of_ne hQA hEq
      obtain ⟨x, hxA, hxQ⟩ := IsConcreteLE.exists_of_lt hlt
      let Q' := Q ⊔ centerCentralizer G x
      have hQQ' : Q ≤ Q' := le_sup_left
      have hQ_lt_Q' : Q < Q' := lt_of_le_of_ne hQQ' fun h ↦
        hxQ (h ▸ Subgroup.mem_sup_right (self_mem_centerCentralizer x))
      have hQ'A : Q' ≤ A := sup_le hQA (centerCentralizer_le_of_maximal_abelian hA hxA)
      have hrel_mul := Subgroup.relIndex_mul_relIndex Q Q' A hQQ' hQ'A
      have hQ'A_pos : 0 < Q'.relIndex A := by
        have hdvd := Subgroup.relIndex_dvd_card Q' A
        exact Nat.pos_of_ne_zero fun h0 ↦ Nat.card_pos.ne' (eq_zero_of_zero_dvd (h0 ▸ hdvd))
      have hQQ'_gt_one : 1 < Q.relIndex Q' := by
        have hdvd := Subgroup.relIndex_dvd_card Q Q'
        have hpos : 0 < Q.relIndex Q' :=
          Nat.pos_of_ne_zero fun h0 ↦ Nat.card_pos.ne' (eq_zero_of_zero_dvd (h0 ▸ hdvd))
        have hne1 : Q.relIndex Q' ≠ 1 := fun h1 ↦
          hQ_lt_Q'.not_ge (Subgroup.relIndex_eq_one.mp h1)
        exact Nat.lt_of_le_of_ne hpos hne1.symm
      have hm_lt : Q'.relIndex A < m := by
        rw [← hm, ← hrel_mul]
        simpa [one_mul] using Nat.mul_lt_mul_of_pos_right hQQ'_gt_one hQ'A_pos
      obtain ⟨t', g', hg'_mem, hA_eq, hg'_irred⟩ := ih (Q'.relIndex A) hm_lt Q' hQ'A rfl
      refine ⟨t' + 1, Fin.cons x g', ?_, ?_, ?_⟩
      · refine Fin.cases ⟨hxA, hxQ⟩ fun j ↦
          ⟨(hg'_mem j).1, fun hjQ ↦ (hg'_mem j).2 (hQQ' hjQ)⟩
      · rw [sesChainSup_cons_succ]
        exact hA_eq
      · refine Fin.cases ?_ fun j ↦ ?_
        · rw [Fin.val_zero, sesChainSup_zero]
          exact hxQ
        · change g' j ∉ sesChainSup Q (Fin.cons x g') (j.1 + 1)
          rw [sesChainSup_cons_succ]
          exact hg'_irred j

/-- Section 4 closing observation: in a finite semi-extraspecial $p$-group $G$ with
$|G : Z(G)| = p^{2n}$, $|Z(G)| = p^m$, maximal invariant $p^l$ over $\mathcal{Z}(G)$, and
minimum non-trivial centralizer-center index $p^k = \min \{|Z : Z(G)| \mid Z \in \mathcal{Z}(G),
|Z : Z(G)| < p^n\}$, if the dichotomy `(1)` of Section 4 holds (every $Z(a)$ either lies in
$\prod_{i=1}^s Z(b_i)$ or intersects it in $G'$), then every maximal abelian subgroup $A$ with
$|A : Z(G)| = p^a < p^n$ satisfies $a \ge 2kn / (m + l)$. -/
theorem semiExtraspecial_conditional_bound {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsSemiExtraspecialPGroup p G) {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) {n m l k a : ℕ}
    (hn : (Subgroup.center G).index = p ^ (2 * n))
    (hm : Nat.card ↥(Subgroup.center G) = p ^ m)
    (hl : IsGreatest { r : ℕ | ∃ Z ∈ centerCentralizerSet G,
      r = (Subgroup.center G).relIndex Z } (p ^ l))
    (hk : IsLeast { r : ℕ | ∃ Z ∈ centerCentralizerSet G,
      (Subgroup.center G).relIndex Z < p ^ n ∧ r = (Subgroup.center G).relIndex Z } (p ^ k))
    (ha : (Subgroup.center G).relIndex A = p ^ a)
    (ha_lt : (Subgroup.center G).relIndex A < p ^ n)
    (hdichotomy : ∀ (a₀ : G) (s : ℕ) (b : Fin (s + 1) → G),
      a₀ ∉ commutator G → (∀ i, b i ∉ commutator G) →
      (centerCentralizer G a₀ : Set G) ⊆
        orderedSetProd (fun i ↦ centerCentralizer G (b i)) ∨
      ((centerCentralizer G a₀ : Set G) ∩
        orderedSetProd (fun i ↦ centerCentralizer G (b i)) = (commutator G : Set G))) :
    2 * (k : ℝ) * (n : ℝ) / ((m : ℝ) + (l : ℝ)) ≤ (a : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp_gt1 : 1 < p := hp.one_lt
  have hx₀ : ∃ x₀ ∈ A, x₀ ∉ Subgroup.center G := by
    by_contra! hsubZ
    have hAZ : A = Subgroup.center G := le_antisymm hsubZ (center_le_of_maximal_abelian hA)
    have hne : Subgroup.center G ≠ ⊤ := fun htop ↦
      hG.not_isMulCommutative (Subgroup.center_eq_top_iff.mp htop)
    obtain ⟨g, hgZ⟩ : ∃ g : G, g ∉ Subgroup.center G := by
      by_contra! hall
      exact hne ((Subgroup.eq_top_iff' (Subgroup.center G)).mpr hall)
    have hcommA : IsMulCommutative ↥A := hA.1
    have hcent : A ≤ Subgroup.centralizer ({g} : Set G) := fun x hx ↦
      Subgroup.center_le_centralizer {g} (hAZ ▸ hx)
    have hsup_comm : IsMulCommutative ↥(A ⊔ Subgroup.zpowers g) := by
      rw [← Subgroup.closure_eq A, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union]
      refine Subgroup.isMulCommutative_closure ?_
      intro x hx y hy _
      rcases hx with hxA | rfl <;> rcases hy with hyA | rfl
      · exact setLike_mul_comm hxA hyA
      · exact Subgroup.mem_centralizer_singleton_iff.mp (hcent hxA)
      · exact (Subgroup.mem_centralizer_singleton_iff.mp (hcent hyA)).symm
      · rfl
    exact hgZ (hAZ ▸ (hA.2 hsup_comm le_sup_left
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers g))))
  obtain ⟨x₀, hx₀A, hx₀Z⟩ := hx₀
  have hZA_lt : Subgroup.center G < A :=
    lt_of_le_of_ne (center_le_of_maximal_abelian hA) fun h ↦ hx₀Z (h ▸ hx₀A)
  have hb : IsGreatest { r : ℕ | ∃ x : G, x ∉ Subgroup.center G ∧
      r = (Subgroup.centralizer ({x} : Set G)).index } (p ^ m) := by
    refine ⟨⟨x₀, hx₀Z, ((hG.index_centralizer_eq_natCard_center hx₀Z).trans hm).symm⟩, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    rw [hG.index_centralizer_eq_natCard_center hx, hm]
  obtain ⟨t, g, hg_mem, hA_eq, hg_irred⟩ :=
    exists_irredundant_ses_chain_aux hA ((Subgroup.center G).relIndex A)
      (Subgroup.center G) hZA_lt.le rfl
  have ht_pos : 1 ≤ t := by
    by_contra! ht0
    have ht_zero : t = 0 := Nat.lt_one_iff.mp ht0
    subst ht_zero
    rw [sesChainSup_zero] at hA_eq
    exact hZA_lt.ne hA_eq.symm
  have hA_sup : A = ⨆ i, centerCentralizer G (g i) := by
    rw [hA_eq, sesChainSup_self]
    exact sup_of_le_right ((center_le_centerCentralizer (g ⟨0, ht_pos⟩)).trans
      (le_iSup (fun j ↦ centerCentralizer G (g j)) ⟨0, ht_pos⟩))
  have hcommA : IsMulCommutative ↥A := hA.1
  have hcomm_factors : ∀ i j : Fin t, i ≠ j →
      ∀ x ∈ centerCentralizer G (g i), ∀ y ∈ centerCentralizer G (g j), x * y = y * x :=
    fun i j _ x hx y hy ↦ setLike_mul_comm
      (centerCentralizer_le_of_maximal_abelian hA (hg_mem i).1 hx)
      (centerCentralizer_le_of_maximal_abelian hA (hg_mem j).1 hy)
  have hprod : (A : Set G) = orderedSetProd (fun i ↦ centerCentralizer G (g i)) := by
    rw [orderedSetProd_eq_iSup_of_pairwise_comm _ hcomm_factors, ← hA_sup]
  have hA_inf : A = ⨅ i, Subgroup.centralizer ({g i} : Set G) :=
    (maximal_abelian_iff_eq_iInf_of_eq_orderedSetProd hprod).mp hA
  have hZk_ge_pk : ∀ j : Fin t,
      p ^ k ≤ (Subgroup.center G).relIndex (centerCentralizer G (g j)) := by
    intro j
    have hZk_le_A : centerCentralizer G (g j) ≤ A :=
      centerCentralizer_le_of_maximal_abelian hA (hg_mem j).1
    have hZA_ne0 : (Subgroup.center G).relIndex A ≠ 0 := by
      have hdvd := Subgroup.relIndex_dvd_card (Subgroup.center G) A
      exact fun h0 ↦ Nat.card_pos.ne' (eq_zero_of_zero_dvd (h0 ▸ hdvd))
    have hZk_lt_n : (Subgroup.center G).relIndex (centerCentralizer G (g j)) < p ^ n :=
      lt_of_le_of_lt (Subgroup.relIndex_le_of_le_right hZk_le_A hZA_ne0) ha_lt
    exact hk.2 ⟨centerCentralizer G (g j),
      mem_centerCentralizerSet_iff.mpr ⟨g j, (hg_mem j).2, rfl⟩, hZk_lt_n, rfl⟩
  have h_rel_sup : ∀ (P Q : Subgroup G), P ≤ A → Q ≤ A →
      P.relIndex (P ⊔ Q) = P.relIndex Q := by
    intro P Q hPA hQA
    have hnorm : (P.subgroupOf A).Normal :=
      ⟨fun n hn x ↦ by simpa [hcommA.is_comm.comm x n] using hn⟩
    have hsub := @Subgroup.relIndex_sup_right _ _ (Q.subgroupOf A) (P.subgroupOf A) hnorm
    rw [sup_comm, ← Subgroup.relIndex_map_map_of_injective _ _ A.subtype_injective,
      ← Subgroup.relIndex_map_map_of_injective _ _ A.subtype_injective,
      Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hPA,
      Subgroup.map_subgroupOf_eq_of_le hQA] at hsub
    exact hsub
  have hZ_le_A : Subgroup.center G ≤ A := center_le_of_maximal_abelian hA
  have h_step_ge : ∀ j : Fin t,
      p ^ k ≤ (sesChainSup (Subgroup.center G) g j.1).relIndex
        (sesChainSup (Subgroup.center G) g (j.1 + 1)) := by
    intro j
    have hPj_le : sesChainSup (Subgroup.center G) g j.1 ≤ A :=
      sesChainSup_le_of_le hA hZ_le_A (fun i ↦ (hg_mem i).1) j.1
    have hZj_le : centerCentralizer G (g j) ≤ A :=
      centerCentralizer_le_of_maximal_abelian hA (hg_mem j).1
    have hinf_eq : sesChainSup (Subgroup.center G) g j.1 ⊓ centerCentralizer G (g j) =
        Subgroup.center G := by
      cases hj0 : j.1 with
      | zero =>
        rw [sesChainSup_zero]
        exact inf_of_le_left (center_le_centerCentralizer (g j))
      | succ s =>
        let b : Fin (s + 1) → G := fun i ↦ g ⟨i.1, by omega⟩
        have hb_nc : ∀ i : Fin (s + 1), b i ∉ commutator G := fun i ↦ by
          rw [hG.commutator_eq_center]
          exact (hg_mem ⟨i.1, by omega⟩).2
        have hga_nc : g j ∉ commutator G := by
          rw [hG.commutator_eq_center]
          exact (hg_mem j).2
        have hP_eq_sup : sesChainSup (Subgroup.center G) g j.1 =
            ⨆ i : Fin (s + 1), centerCentralizer G (b i) := by
          refine le_antisymm ?_ ?_
          · unfold sesChainSup
            refine sup_le ((center_le_centerCentralizer (b 0)).trans
              (le_iSup (fun m ↦ centerCentralizer G (b m)) 0)) (iSup_le fun i ↦ ?_)
            split_ifs with hi
            · have hi_lt : i.1 < s + 1 := by omega
              have hieq : b ⟨i.1, hi_lt⟩ = g i := by simp [b]
              exact hieq ▸ le_iSup (fun m ↦ centerCentralizer G (b m)) ⟨i.1, hi_lt⟩
            · exact bot_le
          · refine iSup_le fun i ↦ ?_
            unfold sesChainSup
            refine le_sup_of_le_right (le_iSup_of_le ⟨i.1, by omega⟩ ?_)
            simp [b, hj0, i.isLt]
        have hcomm_b : ∀ i₁ i₂ : Fin (s + 1), i₁ ≠ i₂ →
            ∀ x ∈ centerCentralizer G (b i₁), ∀ y ∈ centerCentralizer G (b i₂), x * y = y * x :=
          fun i₁ i₂ _ x hx y hy ↦ setLike_mul_comm
            (centerCentralizer_le_of_maximal_abelian hA (hg_mem _).1 hx)
            (centerCentralizer_le_of_maximal_abelian hA (hg_mem _).1 hy)
        have hprod_P : (sesChainSup (Subgroup.center G) g j.1 : Set G) =
            orderedSetProd (fun i ↦ centerCentralizer G (b i)) := by
          rw [orderedSetProd_eq_iSup_of_pairwise_comm _ hcomm_b, ← hP_eq_sup]
        rcases hdichotomy (g j) s b hga_nc hb_nc with hsub | hinter
        · exfalso
          have hmemP : g j ∈ sesChainSup (Subgroup.center G) g j.1 := by
            change g j ∈ (sesChainSup (Subgroup.center G) g j.1 : Set G)
            rw [hprod_P]
            exact hsub (self_mem_centerCentralizer (g j))
          exact hg_irred j (hj0 ▸ hmemP)
        · rw [← hj0]
          rw [← SetLike.coe_set_eq, Subgroup.coe_inf, Set.inter_comm, hprod_P, hinter,
            hG.commutator_eq_center]
    have hrel_inf : (sesChainSup (Subgroup.center G) g j.1).relIndex (centerCentralizer G (g j)) =
        (Subgroup.center G).relIndex (centerCentralizer G (g j)) := by
      have hsub_eq : (sesChainSup (Subgroup.center G) g j.1).subgroupOf
            (centerCentralizer G (g j)) =
          (Subgroup.center G).subgroupOf (centerCentralizer G (g j)) := by
        ext ⟨x, hx⟩
        exact ⟨fun hxP ↦ hinf_eq ▸ ⟨hxP, hx⟩, fun hxZ ↦ (le_sup_left : Subgroup.center G ≤ _) hxZ⟩
      simp only [Subgroup.relIndex, hsub_eq]
    rw [sesChainSup_succ, h_rel_sup _ _ hPj_le hZj_le, hrel_inf]
    exact hZk_ge_pk j
  have hA_rel_eq : (Subgroup.center G).relIndex A =
      ∏ j : Fin t, (sesChainSup (Subgroup.center G) g j.1).relIndex
        (sesChainSup (Subgroup.center G) g (j.1 + 1)) := by
    have hA_chain : A = sesChainSup (Subgroup.center G) g t := by
      rw [sesChainSup_self, ← hA_sup]
      exact (sup_of_le_right hZ_le_A).symm
    exact hA_chain ▸ relIndex_sesChainSup g t le_rfl
  have h_pow_kt_le : p ^ (k * t) ≤ p ^ a := by
    calc p ^ (k * t) = (p ^ k) ^ t := pow_mul p k t
      _ = ∏ _ : Fin t, p ^ k := by simp
      _ ≤ ∏ j : Fin t, (sesChainSup (Subgroup.center G) g j.1).relIndex
            (sesChainSup (Subgroup.center G) g (j.1 + 1)) :=
          Finset.prod_le_prod fun j _ ↦ h_step_ge j
      _ = (Subgroup.center G).relIndex A := hA_rel_eq.symm
      _ = p ^ a := ha
  have hkt_le_a : k * t ≤ a := (Nat.pow_le_pow_iff_right hp_gt1).mp h_pow_kt_le
  have hA_idx_le : A.index ≤ p ^ (m * t) := by
    calc A.index = (⨅ i : Fin t, Subgroup.centralizer ({g i} : Set G)).index := by rw [hA_inf]
      _ ≤ ∏ i : Fin t, (Subgroup.centralizer ({g i} : Set G)).index := Subgroup.index_iInf_le _
      _ ≤ ∏ _ : Fin t, p ^ m := Finset.prod_le_prod fun i _ ↦ hb.2 ⟨g i, (hg_mem i).2, rfl⟩
      _ = (p ^ m) ^ t := by simp
      _ = p ^ (m * t) := (pow_mul p m t).symm
  have hA_rel_le : (Subgroup.center G).relIndex A ≤ p ^ (l * t) := by
    have hstep_le : ∀ j : Fin t, (sesChainSup (Subgroup.center G) g j.1).relIndex
        (sesChainSup (Subgroup.center G) g (j.1 + 1)) ≤ p ^ l := by
      intro j
      have hPj_le := sesChainSup_le_of_le hA hZ_le_A (fun i ↦ (hg_mem i).1) j.1
      have hZj_le := centerCentralizer_le_of_maximal_abelian hA (hg_mem j).1
      rw [sesChainSup_succ, h_rel_sup _ _ hPj_le hZj_le]
      have hrel_le : (sesChainSup (Subgroup.center G) g j.1).relIndex
            (centerCentralizer G (g j)) ≤
          (Subgroup.center G).relIndex (centerCentralizer G (g j)) := by
        refine Subgroup.relIndex_le_of_le_left le_sup_left ?_
        have hdvd := Subgroup.relIndex_dvd_card (Subgroup.center G) (centerCentralizer G (g j))
        exact fun h0 ↦ Nat.card_pos.ne' (eq_zero_of_zero_dvd (h0 ▸ hdvd))
      exact hrel_le.trans (hl.2 ⟨centerCentralizer G (g j),
        mem_centerCentralizerSet_iff.mpr ⟨g j, (hg_mem j).2, rfl⟩, rfl⟩)
    calc (Subgroup.center G).relIndex A
        = ∏ j : Fin t, (sesChainSup (Subgroup.center G) g j.1).relIndex
            (sesChainSup (Subgroup.center G) g (j.1 + 1)) := hA_rel_eq
      _ ≤ ∏ _ : Fin t, p ^ l := Finset.prod_le_prod fun j _ ↦ hstep_le j
      _ = (p ^ l) ^ t := by simp
      _ = p ^ (l * t) := (pow_mul p l t).symm
  have h2n_le : 2 * n ≤ (m + l) * t := by
    have hpow : p ^ (2 * n) ≤ p ^ ((m + l) * t) := by
      calc p ^ (2 * n) = (Subgroup.center G).index := hn.symm
        _ = (Subgroup.center G).relIndex A * A.index :=
            (Subgroup.relIndex_mul_index hZ_le_A).symm
        _ ≤ p ^ (l * t) * p ^ (m * t) := Nat.mul_le_mul hA_rel_le hA_idx_le
        _ = p ^ ((m + l) * t) := by rw [← pow_add, add_mul, add_comm (m * t) (l * t)]
    exact (Nat.pow_le_pow_iff_right hp_gt1).mp hpow
  have hml_pos : 0 < m + l := by
    have hm_pos : 0 < m := by
      have _ := hG.nontrivial_center
      have h1lt : 1 < p ^ m := hm ▸ Finite.one_lt_card
      exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h1lt
    omega
  have hdiv_pos : (0 : ℝ) < (m : ℝ) + (l : ℝ) := by
    have := Nat.cast_pos (α := ℝ) |>.mpr hml_pos
    simpa [Nat.cast_add] using this
  rw [div_le_iff₀ hdiv_pos]
  have hnat : 2 * k * n ≤ a * (m + l) := by
    calc 2 * k * n = k * (2 * n) := by ring
      _ ≤ k * ((m + l) * t) := Nat.mul_le_mul_left k h2n_le
      _ = (k * t) * (m + l) := by ring
      _ ≤ a * (m + l) := Nat.mul_le_mul_right (m + l) hkt_le_a
  have hcast : ((2 * k * n : ℕ) : ℝ) ≤ ((a * (m + l) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hcast

/-! ### 5. Joint Non-Vacuity Witness on an Ultraspecial $3$-Group of Order $3^9$ -/

/-- Joint non-vacuity witness at `p = 3`, `n = 3`: the explicit generalized semifield group over
`GaloisField 3 3` with alternating twist `twistAlt 3 3` is an ultraspecial $3$-group of order
$3^9$ ($|G : Z(G)| = 3^6$, $|Z(G)| = 3^3$) whose maximal abelian subgroup has $|A : Z(G)| = 3^2$,
$|A| = 3^5$, and achieves equality `2 ≤ 2` in `semiExtraspecial_general_bound`. -/
theorem ultraspecial_three_three_witness :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ (β : GaloisField 3 3 →ₗ[ZMod 3] GaloisField 3 3 →ₗ[ZMod 3] GaloisField 3 3)
      (hβ : ∀ y : GaloisField 3 3, β y y = 0),
      let G := GeneralizedSemifieldGroup
        (GeneralizedSemifieldGroup.semifieldMulBilin 3 (GaloisField 3 3)) β hβ
      IsUltraspecialPGroup 3 G ∧
        Nat.card G = 3 ^ 9 ∧
        (Subgroup.center G).index = 3 ^ (2 * 3) ∧
        Nat.card ↥(Subgroup.center G) = 3 ^ 3 ∧
        ∃ A : Subgroup G,
          Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A ∧
          (Subgroup.center G).relIndex A = 3 ^ 2 ∧
          Nat.card ↥A = 3 ^ 5 ∧
          ((3 : ℝ) / (3 : ℝ) ≤ (2 : ℝ) ∧ (2 ≤ 3 → 2 ≤ 2)) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let G := TwistSemifieldGroup 3 3 (by decide)
  let A := twistSubgroupA 3 3 (by decide)
  obtain ⟨hU, hGcard⟩ := GeneralizedSemifieldGroup.isUltraspecialPGroup_galoisField
    (p := 3) (n := 3) (by decide) (by decide) (twistAlt 3 3 (by decide)) (twistAlt_self (by decide))
  have hS : IsSemiExtraspecialPGroup 3 G := hU.isSemiExtraspecialPGroup
  have hA_max : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A :=
    twistSubgroupA_maximal (by decide) (by decide)
  have hA_card : Nat.card ↥A = 3 ^ 5 := twistSubgroupA_natCard (by decide) (by decide)
  have hZ_eq : Subgroup.center G =
      GeneralizedSemifieldGroup.zAxis (GeneralizedSemifieldGroup.semifieldMulBilin 3
        (GaloisField 3 3)) (twistAlt 3 3 (by decide)) (twistAlt_self (by decide)) :=
    GeneralizedSemifieldGroup.center_eq_zAxis
      (fun u hu ↦ NonAssocRing.IsLeftDivisionRing.bijective_mul_left u hu)
      (fun v hv ↦ NonAssocRing.IsRightDivisionRing.bijective_mul_right v hv)
  have hZ_card : Nat.card ↥(Subgroup.center G) = 3 ^ 3 := by
    rw [hZ_eq, GeneralizedSemifieldGroup.natCard_zAxis, GaloisField.card 3 3 (by decide)]
  have hZ_idx : (Subgroup.center G).index = 3 ^ (2 * 3) := by
    have hmul := (Subgroup.center G).card_mul_index
    rw [hZ_card, hGcard] at hmul
    have hpow : 3 ^ 3 * (Subgroup.center G).index = 3 ^ 3 * 3 ^ (2 * 3) :=
      hmul.trans (by ring)
    exact Nat.mul_left_cancel (by decide : 0 < 3 ^ 3) hpow
  have hA_rel : (Subgroup.center G).relIndex A = 3 ^ 2 := by
    have hZ_le_A : Subgroup.center G ≤ A := center_le_of_maximal_abelian hA_max
    have hA_mul := ((Subgroup.center G).subgroupOf A).card_mul_index
    have hZ_sub : Nat.card ↥((Subgroup.center G).subgroupOf A) = 3 ^ 3 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_A).toEquiv, hZ_card]
    rw [hZ_sub, hA_card] at hA_mul
    have hpow : 3 ^ 3 * (Subgroup.center G).relIndex A = 3 ^ 3 * 3 ^ 2 :=
      hA_mul.trans (by ring)
    exact Nat.mul_left_cancel (by decide : 0 < 3 ^ 3) hpow
  refine ⟨twistAlt 3 3 (by decide), twistAlt_self (by decide), hU, hGcard, hZ_idx, hZ_card,
    A, hA_max, hA_rel, hA_card, ?_⟩
  exact semiExtraspecial_general_bound hS hA_max hZ_idx hZ_card hA_rel

end

end Papers.arxiv_2402_12221
