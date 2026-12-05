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

public import Papers.arxiv_2401_07834.TwoPrimesConverse

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Module.ZMod.MulAut

/-!
# Section 3 Classification (Part I): Normal Sylow $p$-Subgroup Case of Theorem C

This module formalizes Part I of the proof of Theorem C in
Simon R. Blackburn, William Cocke, Andrew Misseldine, and Geetha Venkataraman,
*Exponent-Critical Groups* (`arXiv:2401.07834`), handling the case where a finite non-abelian
group $G$ of order $p^\alpha q^\beta$ with no $p$-witness has a normal Sylow $p$-subgroup $P$.

* If a Sylow $q$-complement $Q$ is also normal, then $P$ is cyclic and $Q$ is minimal
  non-abelian (`twoPrimes_partI_normal_complement`, Family (i)).
* If $Q$ is not normal, then $Q$ is cyclic, $|G : \mathbf{C}_G(P)| = q$, and Maschke
  decomposition of the $\mathbb{F}_p Q$-module $V = P / P^p$ relative to $U = P[p^{m-1}] / P^p$
  splits into Sub-case 1 (Family (ii), homocyclic $P$) and Sub-case 2 (Family (iii),
  $P = C \times A$ with $C$ cyclic centralized and $A$ elementary abelian irreducible)
  (`twoPrimes_partI_nonnormal_complement`).

## Main declarations

* `Papers.arxiv_2401_07834.twoPrimes_sylow_card_mul_and_isComplement'`,
  `Papers.arxiv_2401_07834.card_sup_eq_mul_of_norm_disjoint`,
  `Papers.arxiv_2401_07834.ordProj_exponent_eq_exponent_sylow`.
* `Papers.arxiv_2401_07834.twoPrimes_partI_normal_complement`,
  `Papers.arxiv_2401_07834.twoPrimes_partI_nonnormal_complement`.

## Source correspondence

* `main.tex` (`arXiv:2401.07834`):
  * Proof of Theorem C, Part I (lines 212–236): `twoPrimes_partI_normal_complement`,
    `twoPrimes_partI_nonnormal_complement`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2401_07834

open PaperLib
open scoped IsMulCommutative

/-! ### 1. Shared Two-Prime Sylow and Cardinality Lemmas -/

section SharedHelpers

/-- If `A` and `B` are abelian subgroups of `G` that commute elementwise, then `A ⊔ B` is
abelian. -/
theorem isMulCommutative_of_sup_of_centralize {G : Type*} [Group G] {A B : Subgroup G}
    (hA : IsMulCommutative A) (hB : IsMulCommutative B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    IsMulCommutative ↥(A ⊔ B) := by
  have hle_cent : A ⊔ B ≤ Subgroup.centralizer ((A ⊔ B : Subgroup G) : Set G) := by
    refine sup_le (fun a ha ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_)
      (fun b hb ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_)
    · have hle : A ⊔ B ≤ Subgroup.centralizer {a} := sup_le
        (fun a' ha' ↦ Subgroup.mem_centralizer_iff.mpr fun _ h ↦
          h ▸ congrArg Subtype.val (hA.is_comm.comm ⟨a, ha⟩ ⟨a', ha'⟩))
        (fun b hb ↦ Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ hAB a ha b hb)
      exact (Subgroup.mem_centralizer_iff.mp (hle hy) a rfl).symm
    · have hle : A ⊔ B ≤ Subgroup.centralizer {b} := sup_le
        (fun a ha ↦ Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ (hAB a ha b hb).symm)
        (fun b' hb' ↦ Subgroup.mem_centralizer_iff.mpr fun _ h ↦
          h ▸ congrArg Subtype.val (hB.is_comm.comm ⟨b, hb⟩ ⟨b', hb'⟩))
      exact (Subgroup.mem_centralizer_iff.mp (hle hy) b rfl).symm
  exact ⟨⟨fun x y ↦ Subtype.ext (Subgroup.mem_centralizer_iff.mp (hle_cent y.2) x.1 x.2)⟩⟩

/-- In a finite group whose order has prime factors `{p, q}` (`p ≠ q`), any Sylow $p$-subgroup `P`
and Sylow $q$-subgroup `Q` are nontrivial coprime complements with `|P| * |Q| = |G|`. -/
theorem twoPrimes_sylow_card_mul_and_isComplement' {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {G : Type*} [Group G] [Finite G]
    (hpf : (Nat.card G).primeFactors = {p, q}) (P : Sylow p G) (Q : Sylow q G) :
    Nat.card P * Nat.card Q = Nat.card G ∧
      Nat.Coprime (Nat.card P) (Nat.card Q) ∧
      (P : Subgroup G).IsComplement' (Q : Subgroup G) ∧
      1 < Nat.card P ∧ 1 < Nat.card Q := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hprod := Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := G)).ne'
  rw [hpf, Finset.prod_pair hpq] at hprod
  have hmul : Nat.card P * Nat.card Q = Nat.card G := by
    rw [P.card_eq_multiplicity, Q.card_eq_multiplicity]; exact hprod.symm
  have hcop : Nat.Coprime (Nat.card P) (Nat.card Q) := by
    rw [P.card_eq_multiplicity, Q.card_eq_multiplicity]
    exact (hp.coprime_iff_not_dvd.mpr fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)).pow _ _
  have hp_mem : p ∈ (Nat.card G).primeFactors := hpf ▸ Finset.mem_insert_self p {q}
  have hq_mem : q ∈ (Nat.card G).primeFactors :=
    hpf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hP_gt1 : 1 < Nat.card P := by
    rw [P.card_eq_multiplicity]
    exact one_lt_pow₀ hp.one_lt (Finsupp.mem_support_iff.mp hp_mem)
  have hQ_gt1 : 1 < Nat.card Q := by
    rw [Q.card_eq_multiplicity]
    exact one_lt_pow₀ hq.one_lt (Finsupp.mem_support_iff.mp hq_mem)
  exact ⟨hmul, hcop, Subgroup.isComplement'_of_coprime hmul hcop, hP_gt1, hQ_gt1⟩

/-- If `B` normalizes `A` and `A ⊓ B = ⊥` in a group `G`, then `|A ⊔ B| = |A| * |B|`. -/
theorem card_sup_eq_mul_of_norm_disjoint {G : Type*} [Group G]
    {A B : Subgroup G} (hnorm : B ≤ Subgroup.normalizer (A : Set G)) (hdisj : Disjoint A B) :
    Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B := by
  have hAB : (A.subgroupOf (A ⊔ B)).IsComplement' (B.subgroupOf (A ⊔ B)) := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      intro x hxA hxB
      exact Subtype.ext (Subgroup.mem_bot.mp (disjoint_iff.mp hdisj ▸ ⟨hxA, hxB⟩))
    · ext ⟨x, hx⟩
      simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
      let S : Subgroup G :=
        { carrier := {g | ∃ a ∈ A, ∃ b ∈ B, g = a * b}
          one_mem' := ⟨1, A.one_mem, 1, B.one_mem, (mul_one 1).symm⟩
          mul_mem' := by
            rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
            have hconj : b₁ * a₂ * b₁⁻¹ ∈ A :=
              (Subgroup.mem_normalizer_iff.mp (hnorm hb₁) a₂).mp ha₂
            exact ⟨a₁ * (b₁ * a₂ * b₁⁻¹), A.mul_mem ha₁ hconj, b₁ * b₂, B.mul_mem hb₁ hb₂, by
              group⟩
          inv_mem' := by
            rintro _ ⟨a, ha, b, hb, rfl⟩
            have hconj : b⁻¹ * a⁻¹ * b ∈ A := by
              have h := (Subgroup.mem_normalizer_iff.mp (hnorm (B.inv_mem hb)) a⁻¹).mp
                (A.inv_mem ha)
              simpa only [inv_inv] using h
            exact ⟨b⁻¹ * a⁻¹ * b, hconj, b⁻¹, B.inv_mem hb, by group⟩ }
      have hle : A ⊔ B ≤ S := sup_le
        (fun a ha ↦ ⟨a, ha, 1, B.one_mem, (mul_one a).symm⟩)
        (fun b hb ↦ ⟨1, A.one_mem, b, hb, (one_mul b).symm⟩)
      obtain ⟨a, ha, b, hb, rfl⟩ := hle hx
      exact ⟨⟨a, Subgroup.mem_sup_left ha⟩, ha, ⟨b, Subgroup.mem_sup_right hb⟩, hb, rfl⟩
  have hcard := hAB.card_mul_card
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : A ≤ A ⊔ B)).toEquiv,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : B ≤ A ⊔ B)).toEquiv] at hcard
  exact hcard.symm

/-- The $p$-part of `Monoid.exponent G` equals `Monoid.exponent P` for any Sylow $p$-subgroup `P`.
-/
theorem ordProj_exponent_eq_exponent_sylow {p : ℕ} (hp : p.Prime) {G : Type*} [Group G]
    [Finite G] (P : Sylow p G) :
    ordProj[p] (Monoid.exponent G) = Monoid.exponent (P : Subgroup G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hP_exp : ordProj[p] (Monoid.exponent (P : Subgroup G)) =
      Monoid.exponent (P : Subgroup G) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ Group.exponent_dvd_nat_card)
    rw [hm, Nat.ordProj_self_pow hp]
  refine Nat.dvd_antisymm (ordProj_exponent_dvd_exponent_sylow P) ?_
  rw [← hP_exp]
  exact ordProj_exponent_subgroup_dvd p (P : Subgroup G)

end SharedHelpers

/-! ### 2. Private Maschke Complementation and Homocyclic Characterization -/

section MaschkeHelpers

private lemma exists_isCompl_invariant_subspace {K V A : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Group A] [Finite A] (ρ : A →* (V ≃ₗ[K] V)) (hcard : (Nat.card A : K) ≠ 0)
    (W : Submodule K V) (hW : ∀ a : A, ∀ w ∈ W, ρ a w ∈ W) :
    ∃ W' : Submodule K V, IsCompl W W' ∧ ∀ a : A, ∀ w' ∈ W', ρ a w' ∈ W' := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  let p₀ : V →ₗ[K] V := W.subtype.comp (LinearMap.ofIsCompl hWU LinearMap.id 0)
  have hp₀_mem : ∀ v : V, p₀ v ∈ W := fun v ↦ (LinearMap.ofIsCompl hWU LinearMap.id 0 v).2
  have hp₀_id : ∀ w ∈ W, p₀ w = w := fun w hw ↦ by
    simpa [p₀] using congrArg Subtype.val
      (LinearMap.ofIsCompl_apply_left hWU (φ := LinearMap.id) (ψ := (0 : U →ₗ[K] W)) ⟨w, hw⟩)
  let c : K := (Nat.card A : K)⁻¹
  let P : V →ₗ[K] V := c • ∑ a : A, (ρ a).toLinearMap.comp (p₀.comp (ρ a⁻¹).toLinearMap)
  have hP_eval : ∀ v : V, P v = c • ∑ a : A, ρ a (p₀ (ρ a⁻¹ v)) := fun v ↦ by
    simp [P, LinearMap.sum_apply]
  have hP_mem : ∀ v : V, P v ∈ W := fun v ↦ by
    rw [hP_eval]
    exact W.smul_mem c (Submodule.sum_mem W fun a _ ↦ hW a _ (hp₀_mem (ρ a⁻¹ v)))
  have hP_id : ∀ w ∈ W, P w = w := fun w hw ↦ by
    rw [hP_eval]
    have hterm : ∀ a : A, ρ a (p₀ (ρ a⁻¹ w)) = w := fun a ↦ by
      rw [hp₀_id (ρ a⁻¹ w) (hW a⁻¹ w hw), ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
        map_one]
      rfl
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul K, smul_smul, c, inv_mul_cancel₀ hcard, one_smul]
  have hP_equiv : ∀ (b : A) (v : V), P (ρ b v) = ρ b (P v) := fun b v ↦ by
    rw [hP_eval, hP_eval, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft b⁻¹) _ _ fun a ↦ ?_
    change ρ a (p₀ ((ρ a⁻¹) (ρ b v))) = ρ b (ρ (b⁻¹ * a) (p₀ (ρ (b⁻¹ * a)⁻¹ v)))
    have h1 : (ρ a⁻¹) (ρ b v) = ρ (b⁻¹ * a)⁻¹ v := by
      rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
    have h2 : ρ a (p₀ (ρ (b⁻¹ * a)⁻¹ v)) = ρ b (ρ (b⁻¹ * a) (p₀ (ρ (b⁻¹ * a)⁻¹ v))) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    rw [h1, h2]
  refine ⟨LinearMap.ker P, ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun v ⟨hvW, hvK⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩, fun b v hv ↦ ?_⟩
  · exact (Submodule.mem_bot K).mpr ((hP_id v hvW).symm.trans hvK)
  · have hsub : v - P v ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker, map_sub, hP_id (P v) (hP_mem v), sub_self]
    rw [show v = P v + (v - P v) by abel]
    exact Submodule.add_mem_sup (hP_mem v) hsub
  · rw [LinearMap.mem_ker] at hv ⊢
    rw [hP_equiv, hv, map_zero]

private lemma exists_isCompl_isAutInvariant_zmod {p : ℕ} [Fact p.Prime] {E A : Type*}
    [CommGroup E] [Module (ZMod p) (Additive E)] [Group A] [Finite A]
    (φ : A →* MulAut E) (hcop : Nat.Coprime (Nat.card A) p) {W₀ : Subgroup E}
    (hW₀ : W₀.IsAutInvariant φ) :
    ∃ W₀' : Subgroup E, W₀ ⊔ W₀' = ⊤ ∧ W₀ ⊓ W₀' = ⊥ ∧ W₀'.IsAutInvariant φ := by
  have hp : p.Prime := Fact.out
  have hcard_ne : (Nat.card A : ZMod p) ≠ 0 := fun h0 ↦
    (hp.coprime_iff_not_dvd.mp hcop.symm) ((ZMod.natCast_eq_zero_iff (Nat.card A) p).mp h0)
  let ρ : A →* (Additive E ≃ₗ[ZMod p] Additive E) :=
    (TauCeti.mulAutEquivZModLinearEquiv p E).toMonoidHom.comp φ
  let W : Submodule (ZMod p) (Additive E) :=
    { Subgroup.toAddSubgroup W₀ with
      smul_mem' := fun c v hv ↦ by
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        exact (Subgroup.toAddSubgroup W₀).nsmul_mem hv c.val }
  have hW_inv : ∀ a : A, ∀ w ∈ W, ρ a w ∈ W := fun a w hw ↦ by
    change (ρ a w).toMul ∈ W₀
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, TauCeti.mulAutEquivZModLinearEquiv_apply,
      toMul_ofMul]
    exact hW₀.apply_mem a hw
  obtain ⟨W', hWW', hW'_inv⟩ := exists_isCompl_invariant_subspace ρ hcard_ne W hW_inv
  let W₀' : Subgroup E :=
    { carrier := {x : E | Additive.ofMul x ∈ W'}
      one_mem' := W'.zero_mem
      mul_mem' := fun {a b} ha hb ↦ by
        change Additive.ofMul (a * b) ∈ W'
        rw [ofMul_mul]; exact W'.add_mem ha hb
      inv_mem' := fun {a} ha ↦ by
        change Additive.ofMul a⁻¹ ∈ W'
        rw [ofMul_inv]; exact W'.neg_mem ha }
  have hsup : W₀ ⊔ W₀' = ⊤ := (Subgroup.eq_top_iff' _).mpr fun x ↦ by
    have hmem : Additive.ofMul x ∈ W ⊔ W' := hWW'.sup_eq_top.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, huv⟩
    have hx : x = u.toMul * v.toMul := by rw [← toMul_add, huv, toMul_ofMul]
    have hv' : v.toMul ∈ W₀' := by change Additive.ofMul v.toMul ∈ W'; rwa [ofMul_toMul]
    exact hx ▸ Subgroup.mul_mem_sup hu hv'
  have hinf : W₀ ⊓ W₀' = ⊥ := eq_bot_iff.mpr fun x ⟨hxW₀, hxW₀'⟩ ↦ by
    have hmem : Additive.ofMul x ∈ W ⊓ W' := ⟨hxW₀, hxW₀'⟩
    rw [hWW'.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (Additive.ofMul.injective hmem)
  refine ⟨W₀', hsup, hinf, Subgroup.isAutInvariant_iff_forall_mem.mpr fun a x hx ↦ ?_⟩
  change Additive.ofMul (φ a x) ∈ W'
  simpa [ρ, TauCeti.mulAutEquivZModLinearEquiv_apply] using hW'_inv a (Additive.ofMul x) hx

private lemma exists_isCompl_isAutInvariant_of_pow_eq_one {p : ℕ} [Fact p.Prime] {E A : Type*}
    [Group E] [IsMulCommutative E] [Group A] [Finite A] (hpow : ∀ x : E, x ^ p = 1)
    (φ : A →* MulAut E) (hcop : Nat.Coprime (Nat.card A) p) {W₀ : Subgroup E}
    (hW₀ : W₀.IsAutInvariant φ) :
    ∃ W₀' : Subgroup E, W₀ ⊔ W₀' = ⊤ ∧ W₀ ⊓ W₀' = ⊥ ∧ W₀'.IsAutInvariant φ := by
  let commE : CommGroup E := { ‹Group E› with mul_comm := mul_comm' }
  let modE : Module (ZMod p) (Additive E) :=
    @AddCommGroup.zmodModule p (Additive E) (@Additive.addCommGroup E commE) fun v ↦ by
      change Additive.ofMul (Additive.toMul v ^ p) = Additive.ofMul (1 : E)
      rw [hpow]
  exact @exists_isCompl_isAutInvariant_zmod p _ E A commE modE _ _ φ hcop W₀ hW₀

private lemma exists_irreducible_not_centralized_le {p : ℕ} [Fact p.Prime] {E A : Type*}
    [Group E] [IsMulCommutative E] [Finite E] [Group A] [Finite A] (hpow : ∀ x : E, x ^ p = 1)
    (φ : A →* MulAut E) (hcop : Nat.Coprime (Nat.card A) p) {K : Subgroup E}
    (hK_inv : K.IsAutInvariant φ) (hK_nc : ¬ K.IsAutCentralized φ) :
    ∃ M : Subgroup E, M ≤ K ∧ M.IsAutInvariant φ ∧ ¬ M.IsAutCentralized φ ∧
      ∀ L : Subgroup E, L ≤ M → L.IsAutInvariant φ → L = ⊥ ∨ L = M := by
  suffices ∀ n : ℕ, ∀ K : Subgroup E, Nat.card K = n → K.IsAutInvariant φ →
      ¬ K.IsAutCentralized φ →
      ∃ M : Subgroup E, M ≤ K ∧ M.IsAutInvariant φ ∧ ¬ M.IsAutCentralized φ ∧
        ∀ L : Subgroup E, L ≤ M → L.IsAutInvariant φ → L = ⊥ ∨ L = M from
    this (Nat.card K) K rfl hK_inv hK_nc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hKn hK_inv hK_nc
    by_cases hirr : ∀ L : Subgroup E, L ≤ K → L.IsAutInvariant φ → L = ⊥ ∨ L = K
    · exact ⟨K, le_rfl, hK_inv, hK_nc, hirr⟩
    · push Not at hirr
      obtain ⟨L, hLK, hL_inv, hL_ne_bot, hL_ne_K⟩ := hirr
      have hpowK : ∀ x : K, x ^ p = 1 := fun x ↦ Subtype.ext (hpow x.1)
      let φK := autRestrict φ hK_inv
      let L₀ : Subgroup K := L.subgroupOf K
      have hL₀_inv : L₀.IsAutInvariant φK := (isAutInvariant_autRestrict_iff φ hK_inv).mpr <| by
        rwa [Subgroup.map_subgroupOf_eq_of_le hLK]
      obtain ⟨L₀', hsup₀, hinf₀, hL₀'_inv⟩ :=
        exists_isCompl_isAutInvariant_of_pow_eq_one hpowK φK hcop hL₀_inv
      let L' : Subgroup E := L₀'.map K.subtype
      have hL'K : L' ≤ K := by rintro _ ⟨x, -, rfl⟩; exact x.2
      have hL'_inv : L'.IsAutInvariant φ := (isAutInvariant_autRestrict_iff φ hK_inv).mp hL₀'_inv
      have hsup : L ⊔ L' = K := by
        have hmap := congrArg (Subgroup.map K.subtype) hsup₀
        rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hLK,
          ← MonoidHom.range_eq_map, K.range_subtype] at hmap
        exact hmap
      have hL'_ne_K : L' ≠ K := fun htop ↦ hL_ne_bot <| by
        have hL₀'_top : L₀' = ⊤ := eq_top_iff.mpr fun x _ ↦ by
          have hx : (x : E) ∈ L' := by rw [htop]; exact x.2
          rcases hx with ⟨y, hy, hyx⟩
          exact Subtype.ext hyx ▸ hy
        have hL₀_bot : L₀ = ⊥ := by rw [← inf_top_eq L₀, ← hL₀'_top, hinf₀]
        rw [← Subgroup.map_subgroupOf_eq_of_le hLK, show L.subgroupOf K = ⊥ from hL₀_bot,
          Subgroup.map_bot]
      have hcard_lt : ∀ {M : Subgroup E}, M ≤ K → M ≠ K → Nat.card M < n := fun hMK hne ↦ by
        rw [← hKn]
        refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hMK)) fun heq ↦
          hne (Subgroup.eq_of_le_of_card_ge hMK heq.ge)
      by_cases hL_cent : L.IsAutCentralized φ
      · have hL'_nc : ¬ L'.IsAutCentralized φ := fun hL'_cent ↦
          hK_nc (hsup ▸ hL_cent.sup hL'_cent)
        obtain ⟨M, hML', hM_inv, hM_nc, hM_irr⟩ :=
          ih (Nat.card L') (hcard_lt hL'K hL'_ne_K) L' rfl hL'_inv hL'_nc
        exact ⟨M, hML'.trans hL'K, hM_inv, hM_nc, hM_irr⟩
      · obtain ⟨M, hML, hM_inv, hM_nc, hM_irr⟩ :=
          ih (Nat.card L) (hcard_lt hLK hL_ne_K) L rfl hL_inv hL_cent
        exact ⟨M, hML.trans hLK, hM_inv, hM_nc, hM_irr⟩

private lemma homocyclic_of_ohm_eq_agemo {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    {P : Type*} [Group P] [Finite P] [IsMulCommutative P]
    (hexp : Monoid.exponent P = p ^ m)
    (heq : (⊤ : Subgroup P).ohm p (m - 1) = (⊤ : Subgroup P).agemo p 1) :
    ∃ k : ℕ, 0 < k ∧ Nonempty (P ≃* (Fin k → Multiplicative (ZMod (p ^ m)))) := by
  let _ : CommGroup P := { ‹Group P› with mul_comm := mul_comm' }
  let d := CommGroup.invariantFactors P
  have hd_chain := CommGroup.isInvariantFactorChain_invariantFactors (G := P)
  obtain ⟨e⟩ := CommGroup.nonempty_mulEquiv_invariantFactors (G := P)
  have hd_ne : d ≠ [] := by
    intro hnil
    have hsub : Subsingleton P := (CommGroup.invariantFactors_eq_nil_iff (G := P)).mp hnil
    have h1 : Monoid.exponent P = 1 := Monoid.exp_eq_one_iff.mpr hsub
    have hgt : 1 < p ^ m := one_lt_pow₀ hp.one_lt hm.ne'
    omega
  have hk_pos : 0 < d.length := List.length_pos_of_ne_nil hd_ne
  have hdi_eq : ∀ i : Fin d.length, d[i] = p ^ m := by
    intro i
    have hdvd_last : d[i] ∣ Monoid.exponent P := by
      rw [← CommGroup.getLast_invariantFactors_eq_exponent hd_ne]
      exact hd_chain.dvd_getLast hd_ne (List.getElem_mem i.2)
    rw [hexp] at hdvd_last
    obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd_last
    have hr_pos : 0 < r := by
      have h1lt : 1 < d[i] := hd_chain.one_lt (List.getElem_mem i.2)
      rw [hr] at h1lt
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero] at h1lt
      omega
    have hrm : r = m := by
      by_contra hne
      have hr_le' : r ≤ m - 1 := by omega
      classical
      let x : ∀ j : Fin d.length, Multiplicative (ZMod d[j]) :=
        fun j ↦ if h : i = j then h ▸ Multiplicative.ofAdd (1 : ZMod d[i]) else 1
      have hx_pow : x ^ (p ^ (m - 1)) = 1 := by
        ext j
        change (x j) ^ (p ^ (m - 1)) = 1
        by_cases hj : i = j
        · subst hj
          simp only [x, dite_true]
          have hdvd_r : d[i] ∣ p ^ (m - 1) := hr ▸ pow_dvd_pow p hr_le'
          have : NeZero d[i] := ⟨(hd_chain.pos (List.getElem_mem i.2)).ne'⟩
          rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one,
            (ZMod.natCast_eq_zero_iff (p ^ (m - 1)) d[i]).mpr hdvd_r, ofAdd_zero]
        · simp [x, hj]
      have hx_ohm : e.symm x ∈ (⊤ : Subgroup P).ohm p (m - 1) :=
        Subgroup.mem_top_ohm_iff_pow_eq_one.mpr (by rw [← map_pow, hx_pow, map_one])
      have hx_ag : e.symm x ∈ (⊤ : Subgroup P).agemo p 1 := heq ▸ hx_ohm
      obtain ⟨z, hz⟩ := Subgroup.mem_top_agemo_iff_exists_pow.mp hx_ag
      have hx_eq : x = (e z) ^ p := by
        have h1 := congrArg e hz
        rw [map_pow, pow_one, e.apply_symm_apply] at h1
        exact h1.symm
      have hi := congrFun hx_eq i
      simp only [x, dite_true, Pi.pow_apply] at hi
      have hcast_dvd : p ∣ d[i] := hr ▸ dvd_pow_self p hr_pos.ne'
      have : Fact p.Prime := ⟨hp⟩
      let castp : ZMod d[i] →+* ZMod p := ZMod.castHom hcast_dvd (ZMod p)
      have hadd : (1 : ZMod d[i]) = p • Multiplicative.toAdd ((e z) i) := by
        have hi' := congrArg Multiplicative.toAdd hi
        simpa only [toAdd_ofAdd, toAdd_pow] using hi'
      have h0 := congrArg castp hadd
      rw [map_one, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul] at h0
      exact one_ne_zero h0
    exact hr.trans (by rw [hrm])
  let e2 : (∀ i : Fin d.length, Multiplicative (ZMod d[i])) ≃*
      (Fin d.length → Multiplicative (ZMod (p ^ m))) :=
    MulEquiv.piCongrRight fun i ↦
      AddEquiv.toMultiplicative (ZMod.ringEquivCongr (hdi_eq i)).toAddEquiv
  exact ⟨d.length, hk_pos, ⟨e.trans e2⟩⟩

end MaschkeHelpers

/-! ### 3. Theorem C — Part I ($P$ Normal) -/

section PartI

/-- **Theorem C, Part I (normal complement)**: if $G$ has no $p$-witness and both a Sylow
$p$-subgroup $P$ and a complementary Sylow $q$-subgroup $Q$ are normal, then $G$ lies in
Family (i). -/
theorem twoPrimes_partI_normal_complement {p q : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) (hno : ¬ ∃ H : Subgroup G, IsPWitness G p H)
    {P : Sylow p G} {Q : Sylow q G} [hP_norm : (P : Subgroup G).Normal]
    [hQ_norm : (Q : Subgroup G).Normal] (hP_comm : IsMulCommutative P)
    (hcomp : (P : Subgroup G).IsComplement' (Q : Subgroup G)) :
    IsTwoPrimeFamilyI p q G := by
  have : Fact p.Prime := ⟨hp⟩
  have hdisj : Disjoint (P : Subgroup G) (Q : Subgroup G) :=
    (Subgroup.isComplement'_iff_card_mul_and_disjoint.mp hcomp).2
  have hPQ_comm : ∀ a ∈ (P : Subgroup G), ∀ b ∈ (Q : Subgroup G), a * b = b * a := by
    intro a ha b hb
    have hcomm_mem : a * b * a⁻¹ * b⁻¹ ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) := by
      refine ⟨?_, Q.mul_mem (hQ_norm.conj_mem b hb a) (Q.inv_mem hb)⟩
      have h1 : b * a⁻¹ * b⁻¹ ∈ (P : Subgroup G) := hP_norm.conj_mem a⁻¹ (P.inv_mem ha) b
      have h2 : a * (b * a⁻¹ * b⁻¹) ∈ (P : Subgroup G) := (P : Subgroup G).mul_mem ha h1
      rwa [← mul_assoc, ← mul_assoc] at h2
    have h1 : a * b * a⁻¹ * b⁻¹ = 1 :=
      Subgroup.mem_bot.mp ((disjoint_iff.mp hdisj) ▸ hcomm_mem)
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = b * a := by rw [h1, one_mul]
  have hPQ_top : (P : Subgroup G) ⊔ (Q : Subgroup G) = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := hcomp.existsUnique g
    exact (show a * b = g from hab) ▸ Subgroup.mul_mem_sup ha hb
  have hQ_nc : ¬ IsMulCommutative Q := fun hQ_comm ↦ hnc <| by
    have htop_comm : IsMulCommutative (⊤ : Subgroup G) :=
      hPQ_top ▸ isMulCommutative_of_sup_of_centralize hP_comm hQ_comm hPQ_comm
    exact ⟨⟨fun x y ↦ congrArg Subtype.val
      (htop_comm.is_comm.comm ⟨x, Subgroup.mem_top x⟩ ⟨y, Subgroup.mem_top y⟩)⟩⟩
  have hQ_mna : Group.IsMinimalNonAbelian Q := by
    refine Group.isMinimalNonAbelian_iff.mpr ⟨hQ_nc, fun K hK_lt ↦ ?_⟩
    let K' : Subgroup G := K.map (Q : Subgroup G).subtype
    have hK'_le_Q : K' ≤ (Q : Subgroup G) := by rintro _ ⟨x, -, rfl⟩; exact x.2
    have hK'_lt_Q : Nat.card K' < Nat.card Q := by
      have hcardK : Nat.card K' = Nat.card K :=
        Nat.card_congr (Subgroup.equivMapOfInjective K (Q : Subgroup G).subtype
          (Q : Subgroup G).subtype_injective).symm.toEquiv
      rw [hcardK]
      refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card K))
        fun heq ↦ hK_lt.ne (Subgroup.eq_top_of_card_eq K heq)
    let H : Subgroup G := (P : Subgroup G) ⊔ K'
    have hH_card : Nat.card H = Nat.card P * Nat.card K' :=
      card_sup_eq_mul_of_norm_disjoint
        (fun _ _ ↦ Subgroup.normalizer_eq_top_iff.mpr hP_norm ▸ Subgroup.mem_top _)
        (hdisj.mono_right hK'_le_Q)
    have hH_lt : H < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
      have hcardG : Nat.card H = Nat.card G := by rw [htop, Subgroup.card_top]
      rw [hH_card, ← hcomp.card_mul_card] at hcardG
      exact hK'_lt_Q.ne (Nat.eq_of_mul_eq_mul_left Nat.card_pos hcardG)
    have hH_ab : IsMulCommutative H :=
      isMulCommutative_of_no_pWitness_of_sylow_le hno P hH_lt le_sup_left
    exact ⟨⟨fun a b ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : H → G)
      (hH_ab.is_comm.comm
        ⟨a.1.1, Subgroup.mem_sup_right ⟨a.1, a.2, rfl⟩⟩
        ⟨b.1.1, Subgroup.mem_sup_right ⟨b.1, b.2, rfl⟩⟩)))⟩⟩
  have hP_cyc : IsCyclic P := by
    by_contra hP_ncyc
    obtain ⟨a, ha_ord⟩ := exists_orderOf_eq_exponent_of_isPGroup hp P.isPGroup
    have hza_lt : Subgroup.zpowers a < ⊤ := lt_of_le_of_ne le_top fun htop ↦
      hP_ncyc ⟨a, fun x ↦ Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top x)⟩
    let Z : Subgroup G := Subgroup.zpowers (a : G)
    have hZ_le_P : Z ≤ (P : Subgroup G) := Subgroup.zpowers_le.mpr a.2
    have hZ_card_lt : Nat.card Z < Nat.card P := by
      have h1 : Nat.card Z = Nat.card (Subgroup.zpowers a) := by
        rw [Nat.card_zpowers, Nat.card_zpowers, Subgroup.orderOf_coe]
      rw [h1]
      exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _))
        fun heq ↦ hza_lt.ne (Subgroup.eq_top_of_card_eq _ heq)
    let H : Subgroup G := Z ⊔ (Q : Subgroup G)
    have hH_card : Nat.card H = Nat.card Z * Nat.card Q := by
      have h1 : Nat.card ↥((Q : Subgroup G) ⊔ Z) = Nat.card Q * Nat.card Z :=
        card_sup_eq_mul_of_norm_disjoint
          (fun _ _ ↦ Subgroup.normalizer_eq_top_iff.mpr hQ_norm ▸ Subgroup.mem_top _)
          (hdisj.symm.mono_right hZ_le_P)
      rw [sup_comm, mul_comm] at h1
      exact h1
    have hH_lt : H < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
      have hcardG : Nat.card H = Nat.card G := by rw [htop, Subgroup.card_top]
      rw [hH_card, ← hcomp.card_mul_card] at hcardG
      exact hZ_card_lt.ne (Nat.eq_of_mul_eq_mul_right Nat.card_pos hcardG)
    have hH_nc : ¬ IsMulCommutative H := fun hH_ab ↦ hQ_nc
      ⟨⟨fun x y ↦ Subtype.ext (congrArg (Subtype.val : H → G)
        (hH_ab.is_comm.comm ⟨x.1, Subgroup.mem_sup_right x.2⟩
          ⟨y.1, Subgroup.mem_sup_right y.2⟩))⟩⟩
    have ha_ordG : ordProj[p] (Monoid.exponent G) ∣ orderOf (a : G) := by
      rw [ordProj_exponent_eq_exponent_sylow hp P, Subgroup.orderOf_coe, ha_ord]
    exact hno ⟨H, isPWitness_of_exists_ordProj_dvd_orderOf hH_nc hH_lt
      ⟨(a : G), Subgroup.mem_sup_left (Subgroup.mem_zpowers _), ha_ordG⟩⟩
  exact isTwoPrimeFamilyI_iff.mpr ⟨P, Q, hP_norm, hQ_norm, hcomp, hP_cyc, hQ_mna⟩

/-- **Theorem C, Part I (non-normal complement)**: if $G$ has no $p$-witness, a Sylow
$p$-subgroup $P$ is normal, and a complementary Sylow $q$-subgroup $Q$ is not normal, then $G$
lies in Family (ii) or Family (iii). -/
theorem twoPrimes_partI_nonnormal_complement {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) (hno : ¬ ∃ H : Subgroup G, IsPWitness G p H)
    {P : Sylow p G} {Q : Sylow q G} [hP_norm : (P : Subgroup G).Normal]
    (hQ_not_norm : ¬ (Q : Subgroup G).Normal) (hP_comm : IsMulCommutative P)
    (hcomp : (P : Subgroup G).IsComplement' (Q : Subgroup G))
    (hP_gt1 : 1 < Nat.card P) :
    IsTwoPrimeFamilyII p q G ∨ IsTwoPrimeFamilyIII p q G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hdisj : Disjoint (P : Subgroup G) (Q : Subgroup G) :=
    (Subgroup.isComplement'_iff_card_mul_and_disjoint.mp hcomp).2
  -- Step 1: Q is cyclic and |G : C_G(P)| = q.
  have hQ_not_le_cent : ¬ (Q : Subgroup G) ≤ Subgroup.centralizer (P : Set G) := by
    intro hle
    apply hQ_not_norm
    refine ⟨fun x hx g ↦ ?_⟩
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := hcomp.existsUnique g
    have hab' : a * b = g := hab
    have hbxQ : b * x * b⁻¹ ∈ (Q : Subgroup G) := Q.mul_mem (Q.mul_mem hb hx) (Q.inv_mem hb)
    have hcomm : a * (b * x * b⁻¹) = (b * x * b⁻¹) * a :=
      Subgroup.mem_centralizer_iff.mp (hle hbxQ) a ha
    have hconj : g * x * g⁻¹ = b * x * b⁻¹ := by
      calc g * x * g⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by rw [← hab']; group
        _ = (b * x * b⁻¹) * a * a⁻¹ := by rw [hcomm]
        _ = b * x * b⁻¹ := mul_inv_cancel_right _ _
    rw [hconj]
    exact hbxQ
  obtain ⟨y, hyQ, hy_ncent⟩ : ∃ y ∈ (Q : Subgroup G), y ∉ Subgroup.centralizer (P : Set G) := by
    by_contra hall; push Not at hall; exact hQ_not_le_cent hall
  have hP_sup_y : (P : Subgroup G) ⊔ Subgroup.zpowers y = ⊤ := by
    by_contra hne
    have hlt : (P : Subgroup G) ⊔ Subgroup.zpowers y < ⊤ := lt_of_le_of_ne le_top hne
    have hab : IsMulCommutative ↥((P : Subgroup G) ⊔ Subgroup.zpowers y) :=
      isMulCommutative_of_no_pWitness_of_sylow_le hno P hlt le_sup_left
    exact hy_ncent (Subgroup.mem_centralizer_iff.mpr fun x hxP ↦ congrArg Subtype.val
      (hab.is_comm.comm ⟨x, Subgroup.mem_sup_left hxP⟩
        ⟨y, Subgroup.mem_sup_right (Subgroup.mem_zpowers y)⟩))
  have hQ_eq_zy : Subgroup.zpowers y = (Q : Subgroup G) := by
    have hzy_le : Subgroup.zpowers y ≤ (Q : Subgroup G) := Subgroup.zpowers_le.mpr hyQ
    have hcard : Nat.card P * Nat.card (Subgroup.zpowers y) = Nat.card G := by
      have h1 := card_sup_eq_mul_of_norm_disjoint
        (fun _ _ ↦ Subgroup.normalizer_eq_top_iff.mpr hP_norm ▸ Subgroup.mem_top _)
        (hdisj.mono_right hzy_le)
      rw [hP_sup_y, Subgroup.card_top] at h1
      exact h1.symm
    rw [← hcomp.card_mul_card] at hcard
    exact Subgroup.eq_of_le_of_card_ge hzy_le (Nat.eq_of_mul_eq_mul_left Nat.card_pos hcard).ge
  have hQ_cyc : IsCyclic Q := ⟨⟨y, hyQ⟩, fun z ↦ by
    have hz_mem : (z : G) ∈ Subgroup.zpowers y := hQ_eq_zy.symm ▸ z.2
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz_mem
    exact ⟨k, Subtype.ext hk⟩⟩
  have hyq_cent : y ^ q ∈ Subgroup.centralizer (P : Set G) := by
    have hy_ne1 : y ≠ 1 := fun h1 ↦ hy_ncent (h1 ▸ (Subgroup.centralizer (P : Set G)).one_mem)
    obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp Q.isPGroup
    have hord_y : orderOf y = q ^ r := by rw [← Nat.card_zpowers, hQ_eq_zy, hr]
    have hr_pos : 0 < r := by
      by_contra h0; have hr0 : r = 0 := by omega
      rw [hr0, pow_zero] at hord_y; exact hy_ne1 (orderOf_eq_one_iff.mp hord_y)
    have hord_yq : orderOf (y ^ q) < Nat.card Q := by
      rw [orderOf_pow' y hq.ne_zero, hord_y, hr]
      have hgcd : Nat.gcd (q ^ r) q = q := Nat.gcd_eq_right (dvd_pow_self q hr_pos.ne')
      rw [hgcd]
      exact Nat.div_lt_self (pow_pos hq.pos r) hq.one_lt
    let H₁ : Subgroup G := (P : Subgroup G) ⊔ Subgroup.zpowers (y ^ q)
    have hH₁_card : Nat.card H₁ = Nat.card P * Nat.card (Subgroup.zpowers (y ^ q)) :=
      card_sup_eq_mul_of_norm_disjoint
        (fun _ _ ↦ Subgroup.normalizer_eq_top_iff.mpr hP_norm ▸ Subgroup.mem_top _)
        (hdisj.mono_right (Subgroup.zpowers_le.mpr (Q.pow_mem hyQ q)))
    have hH₁_lt : H₁ < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
      have h1 : Nat.card H₁ = Nat.card G := by rw [htop, Subgroup.card_top]
      rw [hH₁_card, ← hcomp.card_mul_card, Nat.card_zpowers] at h1
      exact hord_yq.ne (Nat.eq_of_mul_eq_mul_left Nat.card_pos h1)
    have hH₁_ab : IsMulCommutative H₁ :=
      isMulCommutative_of_no_pWitness_of_sylow_le hno P hH₁_lt le_sup_left
    exact Subgroup.mem_centralizer_iff.mpr fun x hxP ↦ congrArg Subtype.val
      (hH₁_ab.is_comm.comm ⟨x, Subgroup.mem_sup_left hxP⟩
        ⟨y ^ q, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩)
  have hidx_q : (Subgroup.centralizer (P : Set G)).index = q := by
    let C : Subgroup G := Subgroup.centralizer (P : Set G)
    have hP_le_C : (P : Subgroup G) ≤ C := fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun z hz ↦
      congrArg Subtype.val (hP_comm.is_comm.comm ⟨z, hz⟩ ⟨x, hx⟩)
    have hC_norm : C.Normal := ⟨fun c hc g ↦ Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
      have hx' : g⁻¹ * x * g ∈ (P : Subgroup G) := by
        have h := hP_norm.conj_mem x hx g⁻¹; rwa [inv_inv] at h
      have hcomm := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * x * g) hx'
      calc x * (g * c * g⁻¹) = g * ((g⁻¹ * x * g) * c) * g⁻¹ := by group
        _ = g * (c * (g⁻¹ * x * g)) * g⁻¹ := by rw [hcomm]
        _ = (g * c * g⁻¹) * x := by group⟩
    have hquot_gen : ∀ u : G ⧸ C, u ∈ Subgroup.zpowers (y : G ⧸ C) := by
      intro u
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
      obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := hcomp.existsUnique g
      have hab' : a * b = g := hab
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hQ_eq_zy.symm ▸ hb)
      have ha1 : (a : G ⧸ C) = 1 := (QuotientGroup.eq_one_iff a).mpr (hP_le_C ha)
      rw [← hab', ← ht, QuotientGroup.mk_mul, ha1, one_mul, QuotientGroup.mk_zpow]
      exact Subgroup.mem_zpowers_iff.mpr ⟨t, rfl⟩
    have hpow_q : (y : G ⧸ C) ^ q = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hyq_cent
    have hdvd_q : C.index ∣ q := by
      have hcard_q : C.index = orderOf (y : G ⧸ C) := by
        change Nat.card (G ⧸ C) = _
        rw [← Nat.card_zpowers, show Subgroup.zpowers (y : G ⧸ C) = ⊤ from
          eq_top_iff.mpr fun u _ ↦ hquot_gen u, Subgroup.card_top]
      exact hcard_q ▸ orderOf_dvd_of_pow_eq_one hpow_q
    exact (hq.eq_one_or_self_of_dvd C.index hdvd_q).resolve_left fun h1 ↦ by
      have htop : C = ⊤ := Subgroup.index_eq_one.mp h1
      exact hy_ncent (show y ∈ C by rw [htop]; exact Subgroup.mem_top y)
  -- Step 2: Set up V = P / P^p, U = P[p^{m-1}] / P^p, and Maschke complement W.
  obtain ⟨kP, hkP⟩ := IsPGroup.iff_card.mp P.isPGroup
  obtain ⟨m, _, hm_exp⟩ := (Nat.dvd_prime_pow hp).mp (hkP ▸ Group.exponent_dvd_nat_card)
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hm_exp
    have hsub : Subsingleton P := Monoid.exp_eq_one_iff.mp hm_exp
    have h1 : Nat.card P = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩
    omega
  have hordG : ordProj[p] (Monoid.exponent G) = p ^ m := by
    rw [ordProj_exponent_eq_exponent_sylow hp P, hm_exp]
  let φ := Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)
  have hφ_ne : φ ≠ 1 := fun h1 ↦ hQ_not_le_cent (Subgroup.conjNormalHom_eq_one_iff.mp h1)
  have hcop_Qp : Nat.Coprime (Nat.card Q) p := by
    obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp Q.isPGroup
    rw [hr]
    exact (hq.coprime_iff_not_dvd.mpr fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm).pow_left r
  let P_ag : Subgroup P := (⊤ : Subgroup P).agemo p 1
  have hfrat_P : frattini P = P_ag := P.isPGroup.frattini_eq_top_agemo_one
  let V := P ⧸ P_ag
  let π := QuotientGroup.mk' P_ag
  let φbar : Q →* MulAut V := (MulAut.mapQuotient P_ag).comp φ
  have hφbar_ne : φbar ≠ 1 := by
    have hne := P.isPGroup.mapQuotient_frattini_comp_ne_one_of_coprime hp hcop_Qp hφ_ne
    intro h1
    apply hne
    refine MonoidHom.ext fun q₀ ↦ MulEquiv.ext fun u ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
    change MulAut.mapQuotient (frattini P) (φ q₀) (x : P ⧸ frattini P) = (x : P ⧸ frattini P)
    rw [MulAut.mapQuotient_mk, eq_comm, QuotientGroup.eq]
    have h2 := DFunLike.congr_fun (DFunLike.congr_fun h1 q₀) (x : V)
    change MulAut.mapQuotient P_ag (φ q₀) (x : V) = (x : V) at h2
    rw [MulAut.mapQuotient_mk, eq_comm, QuotientGroup.eq] at h2
    exact hfrat_P ▸ h2
  have hV_comm : IsMulCommutative V := by
    let eV : (P ⧸ frattini P) ≃* V := QuotientGroup.quotientMulEquivOfEq hfrat_P
    have hfc := P.isPGroup.isMulCommutative_quotient_frattini
    exact ⟨⟨fun u v ↦ by
      obtain ⟨a, rfl⟩ := eV.surjective u; obtain ⟨b, rfl⟩ := eV.surjective v
      rw [← map_mul, ← map_mul, hfc.is_comm.comm]⟩⟩
  have hV_pow : ∀ v : V, v ^ p = 1 := fun v ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective v
    have hxpow : x ^ p ∈ P_ag := by
      simpa only [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top x)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hxpow
  let P_ohm : Subgroup P := (⊤ : Subgroup P).ohm p (m - 1)
  have hPag_le_ohm : P_ag ≤ P_ohm := fun z hz ↦ by
    rw [Subgroup.mem_top_ohm_iff_pow_eq_one]
    obtain ⟨u, rfl⟩ := Subgroup.mem_top_agemo_iff_exists_pow.mp hz
    rw [pow_one, ← pow_mul, show p * p ^ (m - 1) = p ^ m by
      rw [← pow_succ', Nat.sub_add_cancel hm_pos], ← hm_exp]
    exact Monoid.pow_exponent_eq_one u
  have hPohm_lt : P_ohm < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
    obtain ⟨a, ha_ord⟩ := exists_orderOf_eq_exponent_of_isPGroup hp P.isPGroup
    have ha_mem : a ∈ P_ohm := htop.symm ▸ Subgroup.mem_top a
    have ha_pow : a ^ (p ^ (m - 1)) = 1 := Subgroup.mem_top_ohm_iff_pow_eq_one.mp ha_mem
    have hdvd : p ^ m ∣ p ^ (m - 1) := by
      rw [← hm_exp, ← ha_ord]; exact orderOf_dvd_of_pow_eq_one ha_pow
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  let U : Subgroup V := P_ohm.map π
  have hU_inv : U.IsAutInvariant φbar := (Subgroup.isAutInvariant_top_ohm φ p (m - 1)).map_mk' P_ag
  have hU_comap : U.comap π = P_ohm := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hPag_le_ohm]
  have hU_ne_top : U ≠ ⊤ := fun htop ↦ hPohm_lt.ne (by rw [← hU_comap, htop, Subgroup.comap_top])
  obtain ⟨W, hUW_sup, hUW_inf, hW_inv⟩ :=
    exists_isCompl_isAutInvariant_of_pow_eq_one hV_pow φbar hcop_Qp hU_inv
  have hW_ne_bot : W ≠ ⊥ := fun hbot ↦ hU_ne_top (by rw [← sup_bot_eq U, ← hbot, hUW_sup])
  -- Helper: any φbar-invariant L ≤ V not contained in U and not centralized by φbar must be ⊤.
  have hfull_of_witness : ∀ L : Subgroup V, L.IsAutInvariant φbar → ¬ L ≤ U →
      ¬ L.IsAutCentralized φbar → L = ⊤ := by
    intro L hL_inv hL_not_U hL_nc
    let P₁ : Subgroup P := L.comap π
    have hP₁_inv : P₁.IsAutInvariant φ := Subgroup.isAutInvariant_comap_mk'_iff.mpr hL_inv
    have hP₁_not_ohm : ¬ P₁ ≤ P_ohm := fun hle ↦ hL_not_U <| by
      rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective P_ag) L]
      exact Subgroup.map_mono hle
    obtain ⟨a, haP₁, ha_not_ohm⟩ : ∃ a ∈ P₁, a ∉ P_ohm := by
      by_contra hall; push Not at hall; exact hP₁_not_ohm hall
    have ha_ord : orderOf a = p ^ m := by
      have hdvd : orderOf a ∣ p ^ m := hm_exp ▸ Monoid.order_dvd_exponent a
      obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hrm : r = m := by
        by_contra hne
        have hr' : r ≤ m - 1 := by omega
        exact ha_not_ohm (Subgroup.mem_top_ohm_iff_pow_eq_one.mpr
          (orderOf_dvd_iff_pow_eq_one.mp (hr ▸ pow_dvd_pow p hr')))
      exact hr.trans (by rw [hrm])
    let P₁' : Subgroup G := P₁.map (P : Subgroup G).subtype
    have hP₁'_le_P : P₁' ≤ (P : Subgroup G) := by rintro _ ⟨x, -, rfl⟩; exact x.2
    have hQ_norm_P₁' : (Q : Subgroup G) ≤ Subgroup.normalizer (P₁' : Set G) := fun b hbQ ↦
      Subgroup.mem_normalizer_iff.mpr fun g ↦ ⟨by
        rintro ⟨x, hxP₁, rfl⟩
        exact ⟨φ ⟨b, hbQ⟩ x, hP₁_inv.apply_mem ⟨b, hbQ⟩ hxP₁,
          Subgroup.coe_conjNormalHom_apply (P : Subgroup G) (Q : Subgroup G) ⟨b, hbQ⟩ x⟩, by
        rintro ⟨z, hzP₁, hzg⟩
        refine ⟨(φ ⟨b, hbQ⟩).symm z, hP₁_inv.symm_apply_mem ⟨b, hbQ⟩ hzP₁, ?_⟩
        have h1 := congrArg Subtype.val ((φ ⟨b, hbQ⟩).apply_symm_apply z)
        simp only [φ, Subgroup.coe_conjNormalHom_apply] at h1
        have hz_eq : (z : G) = b * g * b⁻¹ := hzg
        rw [hz_eq] at h1
        exact mul_left_cancel (mul_right_cancel h1)⟩
    let H : Subgroup G := P₁' ⊔ (Q : Subgroup G)
    have hH_nc : ¬ IsMulCommutative H := fun hH_ab ↦ hL_nc <| by
      have hP₁_cent : P₁.IsAutCentralized φ := Subgroup.isAutCentralized_iff.mpr fun b x hxP₁ ↦
        Subtype.ext <| by
          simp only [φ, Subgroup.coe_conjNormalHom_apply]
          have hcomm : (b : G) * (x : G) = (x : G) * (b : G) := congrArg Subtype.val
            (hH_ab.is_comm.comm ⟨b.1, Subgroup.mem_sup_right b.2⟩
              ⟨x.1, Subgroup.mem_sup_left ⟨x, hxP₁, rfl⟩⟩)
          rw [hcomm, mul_inv_cancel_right]
      have hL_map := hP₁_cent.map_mk' P_ag
      rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective P_ag)] at hL_map
    have hH_top : H = ⊤ := by
      by_contra hne
      have hlt : H < ⊤ := lt_of_le_of_ne le_top hne
      have ha_dvd : ordProj[p] (Monoid.exponent G) ∣ orderOf (a : G) := by
        rw [hordG, Subgroup.orderOf_coe, ha_ord]
      exact hno ⟨H, isPWitness_of_exists_ordProj_dvd_orderOf hH_nc hlt
        ⟨(a : G), Subgroup.mem_sup_left ⟨a, haP₁, rfl⟩, ha_dvd⟩⟩
    have hcard_P₁ : Nat.card P₁ = Nat.card P := by
      have hcardH : Nat.card H = Nat.card P₁' * Nat.card Q :=
        card_sup_eq_mul_of_norm_disjoint hQ_norm_P₁' (hdisj.mono_left hP₁'_le_P)
      rw [hH_top, Subgroup.card_top, ← hcomp.card_mul_card] at hcardH
      have heq : Nat.card P₁' = Nat.card P := Nat.eq_of_mul_eq_mul_right Nat.card_pos hcardH.symm
      have he1 : Nat.card P₁' = Nat.card P₁ :=
        Nat.card_congr (Subgroup.equivMapOfInjective P₁ (P : Subgroup G).subtype
          (P : Subgroup G).subtype_injective).symm.toEquiv
      exact he1.symm.trans heq
    have hP₁_top : P₁ = ⊤ := Subgroup.eq_top_of_card_eq P₁ hcard_P₁
    rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective P_ag) L,
      show L.comap π = ⊤ from hP₁_top,
      Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective P_ag)]
  -- Split into Sub-case 1 (W not centralized) vs Sub-case 2 (W centralized).
  by_cases hW_cent : W.IsAutCentralized φbar
  · -- Sub-case 2 -> Family (iii).
    right
    have hU_nc : ¬ U.IsAutCentralized φbar := fun hU_cent ↦
      hφbar_ne (Subgroup.isAutCentralized_top_iff.mp (hUW_sup ▸ hU_cent.sup hW_cent))
    have hU_ne_bot : U ≠ ⊥ := fun hbot ↦ hU_nc (hbot ▸ Subgroup.isAutCentralized_bot φbar)
    have hm_gt1 : 1 < m := by
      by_contra hle
      have hm1 : m = 1 := by omega
      have hohm0 : P_ohm = ⊥ := by simp [P_ohm, hm1]
      exact hU_ne_bot (by simp [U, hohm0])
    obtain ⟨U₁, hU₁_le_U, hU₁_inv, hU₁_nc, hU₁_irr⟩ :=
      exists_irreducible_not_centralized_le hV_pow φbar hcop_Qp hU_inv hU_nc
    obtain ⟨w₀, hw₀W, hw₀_ne1⟩ : ∃ w₀ ∈ W, w₀ ≠ 1 := by
      by_contra hall; push Not at hall
      exact hW_ne_bot (eq_bot_iff.mpr fun w hw ↦ Subgroup.mem_bot.mpr (hall w hw))
    let W₁ : Subgroup V := Subgroup.zpowers w₀
    have hW₁_le_W : W₁ ≤ W := Subgroup.zpowers_le.mpr hw₀W
    have hW₁_cent : W₁.IsAutCentralized φbar := hW_cent.mono hW₁_le_W
    have hW₁_inv : W₁.IsAutInvariant φbar := hW₁_cent.isAutInvariant
    have hw₀_ord : orderOf w₀ = p :=
      (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hV_pow w₀))).resolve_left
        (fun h1 ↦ hw₀_ne1 (orderOf_eq_one_iff.mp h1))
    have hW₁_card : Nat.card W₁ = p := by rw [Nat.card_zpowers, hw₀_ord]
    have hU₁W₁_top : U₁ ⊔ W₁ = ⊤ := by
      refine hfull_of_witness (U₁ ⊔ W₁) (hU₁_inv.sup hW₁_inv) ?_ ?_
      · intro hle
        have hw₀U : w₀ ∈ U := hle (Subgroup.mem_sup_right (Subgroup.mem_zpowers w₀))
        exact hw₀_ne1 (Subgroup.mem_bot.mp (hUW_inf ▸ ⟨hw₀U, hw₀W⟩))
      · exact fun hcent ↦ hU₁_nc (hcent.mono le_sup_left)
    have hU₁W₁_inf : U₁ ⊓ W₁ = ⊥ := eq_bot_iff.mpr fun v ⟨hvU, hvW⟩ ↦
      hUW_inf ▸ ⟨hU₁_le_U hvU, hW₁_le_W hvW⟩
    have hU₁_eq_U : U₁ = U := le_antisymm hU₁_le_U fun u huU ↦ by
      have hmem : u ∈ U₁ ⊔ W₁ := hU₁W₁_top ▸ Subgroup.mem_top u
      obtain ⟨u₁, hu₁, w₁, hw₁, rfl⟩ := Subgroup.mem_sup.mp hmem
      have hw₁_bot : w₁ ∈ U ⊓ W := ⟨by
        have h : u₁⁻¹ * (u₁ * w₁) ∈ U := U.mul_mem (U.inv_mem (hU₁_le_U hu₁)) huU
        rwa [inv_mul_cancel_left] at h, hW₁_le_W hw₁⟩
      have hw₁_one : w₁ = 1 := Subgroup.mem_bot.mp (hUW_inf ▸ hw₁_bot)
      rwa [hw₁_one, mul_one]
    have hU₁_ne_bot : U₁ ≠ ⊥ := fun hbot ↦ hU₁_nc (hbot ▸ Subgroup.isAutCentralized_bot φbar)
    -- Show P₂ = W₁.comap π is centralized by Q (so both P_ag and x ∈ π⁻¹(w₀) are centralized!).
    let P₂ : Subgroup P := W₁.comap π
    have hP₂_inv : P₂.IsAutInvariant φ := Subgroup.isAutInvariant_comap_mk'_iff.mpr hW₁_inv
    obtain ⟨x, hx_mk⟩ := QuotientGroup.mk_surjective w₀
    have hxP₂ : x ∈ P₂ := by change (x : V) ∈ W₁; rw [hx_mk]; exact Subgroup.mem_zpowers w₀
    have hx_not_ohm : x ∉ P_ohm := fun hxohm ↦ by
      have hw₀U : w₀ ∈ U := hx_mk ▸ ⟨x, hxohm, rfl⟩
      exact hw₀_ne1 (Subgroup.mem_bot.mp (hUW_inf ▸ ⟨hw₀U, hw₀W⟩))
    have hx_ord : orderOf x = p ^ m := by
      obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow hp).mp (hm_exp ▸ Monoid.order_dvd_exponent x)
      have hrm : r = m := by
        by_contra hne
        exact hx_not_ohm (Subgroup.mem_top_ohm_iff_pow_eq_one.mpr
          (orderOf_dvd_iff_pow_eq_one.mp (hr ▸ pow_dvd_pow p (by omega))))
      exact hr.trans (by rw [hrm])
    have hP₂_cent : P₂.IsAutCentralized φ := by
      let P₂' : Subgroup G := P₂.map (P : Subgroup G).subtype
      have hP₂'_le_P : P₂' ≤ (P : Subgroup G) := by rintro _ ⟨z, -, rfl⟩; exact z.2
      have hQ_norm_P₂' : (Q : Subgroup G) ≤ Subgroup.normalizer (P₂' : Set G) := fun b hbQ ↦
        Subgroup.mem_normalizer_iff.mpr fun g ↦ ⟨by
          rintro ⟨z, hzP₂, rfl⟩
          exact ⟨φ ⟨b, hbQ⟩ z, hP₂_inv.apply_mem ⟨b, hbQ⟩ hzP₂,
            Subgroup.coe_conjNormalHom_apply (P : Subgroup G) (Q : Subgroup G) ⟨b, hbQ⟩ z⟩, by
          rintro ⟨z, hzP₂, hzg⟩
          refine ⟨(φ ⟨b, hbQ⟩).symm z, hP₂_inv.symm_apply_mem ⟨b, hbQ⟩ hzP₂, ?_⟩
          have h1 := congrArg Subtype.val ((φ ⟨b, hbQ⟩).apply_symm_apply z)
          simp only [φ, Subgroup.coe_conjNormalHom_apply] at h1
          have hz_eq : (z : G) = b * g * b⁻¹ := hzg
          rw [hz_eq] at h1
          exact mul_left_cancel (mul_right_cancel h1)⟩
      let H₂ : Subgroup G := P₂' ⊔ (Q : Subgroup G)
      have hP₂_lt : P₂ < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hU₁_ne_bot <| by
        have hW₁_top : W₁ = ⊤ := by
          rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective P_ag) W₁,
            show W₁.comap π = ⊤ from htop,
            Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective P_ag)]
        rw [← inf_top_eq U₁, ← hW₁_top, hU₁W₁_inf]
      have hH₂_lt : H₂ < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hP₂_lt.ne <| by
        have h1 : Nat.card H₂ = Nat.card P₂' * Nat.card Q :=
          card_sup_eq_mul_of_norm_disjoint hQ_norm_P₂' (hdisj.mono_left hP₂'_le_P)
        rw [htop, Subgroup.card_top, ← hcomp.card_mul_card] at h1
        have heq : Nat.card P₂' = Nat.card P := Nat.eq_of_mul_eq_mul_right Nat.card_pos h1.symm
        have he1 : Nat.card P₂' = Nat.card P₂ :=
          Nat.card_congr (Subgroup.equivMapOfInjective P₂ (P : Subgroup G).subtype
            (P : Subgroup G).subtype_injective).symm.toEquiv
        exact Subgroup.eq_top_of_card_eq P₂ (he1.symm.trans heq)
      have hH₂_ab : IsMulCommutative H₂ := by
        by_contra hH₂_nc
        have hx_dvd : ordProj[p] (Monoid.exponent G) ∣ orderOf (x : G) := by
          rw [hordG, Subgroup.orderOf_coe, hx_ord]
        exact hno ⟨H₂, isPWitness_of_exists_ordProj_dvd_orderOf hH₂_nc hH₂_lt
          ⟨(x : G), Subgroup.mem_sup_left ⟨x, hxP₂, rfl⟩, hx_dvd⟩⟩
      exact Subgroup.isAutCentralized_iff.mpr fun b z hzP₂ ↦ Subtype.ext <| by
        simp only [φ, Subgroup.coe_conjNormalHom_apply]
        have hcomm : (b : G) * (z : G) = (z : G) * (b : G) := congrArg Subtype.val
          (hH₂_ab.is_comm.comm ⟨b.1, Subgroup.mem_sup_right b.2⟩
            ⟨z.1, Subgroup.mem_sup_left ⟨z, hzP₂, rfl⟩⟩)
        rw [hcomm, mul_inv_cancel_right]
    have hPag_cent : P_ag.IsAutCentralized φ :=
      hP₂_cent.mono (fun z hz ↦ by
        change (z : V) ∈ W₁
        rw [(QuotientGroup.eq_one_iff z).mpr hz]
        exact W₁.one_mem)
    -- Show P_ag is cyclic via f : V →* P_ag ⧸ frattini P_ag, hence P_ag ≤ C := zpowers x.
    have hPag_p : IsPGroup p P_ag := P.isPGroup.to_subgroup P_ag
    let q_ag := QuotientGroup.mk' (frattini P_ag)
    let ψ : P →* P_ag ⧸ frattini P_ag := q_ag.comp (Subgroup.topAgemoHom p 1)
    have hPag_le_ker : P_ag ≤ ψ.ker := fun z hz ↦ by
      rw [MonoidHom.mem_ker]
      change q_ag (Subgroup.topAgemoHom p 1 z) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, hPag_p.frattini_eq_top_agemo_one]
      have hpow_eq : Subgroup.topAgemoHom p 1 z = (⟨z, hz⟩ : P_ag) ^ (p ^ 1) :=
        Subtype.ext (Subgroup.coe_topAgemoHom_apply p 1 z)
      rw [hpow_eq]
      exact Subgroup.pow_mem_agemo (Subgroup.mem_top (⟨z, hz⟩ : P_ag))
    let f : V →* P_ag ⧸ frattini P_ag := QuotientGroup.lift P_ag ψ hPag_le_ker
    have hf_surj : Function.Surjective f := fun u ↦ by
      obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (frattini P_ag) u
      obtain ⟨z, rfl⟩ := Subgroup.topAgemoHom_surjective p 1 w
      exact ⟨(z : V), rfl⟩
    have hf_inv : ∀ (b : Q) (v : V), f (φbar b v) = f v := fun b v ↦ by
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective v
      change f (MulAut.mapQuotient P_ag (φ b) (z : V)) = f (z : V)
      rw [MulAut.mapQuotient_mk]
      change q_ag (Subgroup.topAgemoHom p 1 (φ b z)) = q_ag (Subgroup.topAgemoHom p 1 z)
      congr 1
      apply Subtype.ext
      rw [Subgroup.coe_topAgemoHom_apply, Subgroup.coe_topAgemoHom_apply, ← map_pow]
      exact Subgroup.isAutCentralized_iff.mp hPag_cent b (z ^ (p ^ 1))
        (Subgroup.pow_mem_agemo (Subgroup.mem_top z))
    have hker_inv : f.ker.IsAutInvariant φbar :=
      Subgroup.isAutInvariant_iff_forall_mem.mpr fun b v hv ↦ by
        rw [MonoidHom.mem_ker, hf_inv]; exact hv
    have hU₁_le_ker : U₁ ≤ f.ker := by
      rcases hU₁_irr (U₁ ⊓ f.ker) inf_le_left (hU₁_inv.inf hker_inv) with hbot | heq
      · exfalso
        refine hU₁_nc (Subgroup.isAutCentralized_iff.mpr fun b u hu ↦ ?_)
        have hdiff_U : φbar b u * u⁻¹ ∈ U₁ := U₁.mul_mem (hU₁_inv.apply_mem b hu) (U₁.inv_mem hu)
        have hdiff_ker : φbar b u * u⁻¹ ∈ f.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hf_inv, mul_inv_cancel]
        exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hbot ▸ ⟨hdiff_U, hdiff_ker⟩))
      · exact inf_eq_left.mp heq
    have hf_W₁_surj : Function.Surjective (f.comp W₁.subtype) := fun u ↦ by
      obtain ⟨v, rfl⟩ := hf_surj u
      have hv : v ∈ U₁ ⊔ W₁ := hU₁W₁_top ▸ Subgroup.mem_top v
      obtain ⟨u₁, hu₁, w₁, hw₁, rfl⟩ := Subgroup.mem_sup.mp hv
      refine ⟨⟨w₁, hw₁⟩, ?_⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul,
        MonoidHom.mem_ker.mp (hU₁_le_ker hu₁), one_mul]
    have hPag_cyc : IsCyclic P_ag :=
      hPag_p.isCyclic_iff_natCard_quotient_frattini_le.mpr
        ((Nat.card_le_card_of_surjective _ hf_W₁_surj).trans_eq hW₁_card)
    let C : Subgroup P := Subgroup.zpowers x
    have hC_card : Nat.card C = p ^ m := by rw [Nat.card_zpowers, hx_ord]
    have hC_cent : C.IsAutCentralized φ :=
      hP₂_cent.mono (Subgroup.zpowers_le.mpr hxP₂)
    have hxp_mem : x ^ p ∈ P_ag := by
      simpa only [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top x)
    have hxp_ord : orderOf (⟨x ^ p, hxp_mem⟩ : P_ag) = p ^ (m - 1) := by
      rw [← Subgroup.orderOf_coe (⟨x ^ p, hxp_mem⟩ : P_ag), orderOf_pow' x hp.ne_zero, hx_ord]
      have hgcd : Nat.gcd (p ^ m) p = p := Nat.gcd_eq_right (dvd_pow_self p hm_pos.ne')
      rw [hgcd, show p ^ m = p ^ (m - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hm_pos],
        Nat.mul_div_cancel _ hp.pos]
    have hPag_card : Nat.card P_ag = p ^ (m - 1) := by
      have hdvd1 : p ^ (m - 1) ∣ Nat.card P_ag := hxp_ord ▸ orderOf_dvd_natCard _
      have hdvd2 : Nat.card P_ag ∣ p ^ (m - 1) := by
        have hcyc_exp : Monoid.exponent P_ag = Nat.card P_ag := by
          obtain ⟨g, hg⟩ := hPag_cyc
          have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun z _ ↦ hg z
          have hord : orderOf g = Nat.card P_ag := by
            rw [← Nat.card_zpowers, htop, Subgroup.card_top]
          exact Nat.dvd_antisymm Group.exponent_dvd_nat_card (hord ▸ Monoid.order_dvd_exponent g)
        rw [← hcyc_exp]
        refine Monoid.exponent_dvd_of_forall_pow_eq_one fun z ↦ Subtype.ext ?_
        exact Subgroup.mem_top_ohm_iff_pow_eq_one.mp (hPag_le_ohm z.2)
      exact Nat.dvd_antisymm hdvd2 hdvd1
    have hPag_le_C : P_ag ≤ C := by
      have hsub : Subgroup.zpowers (⟨x ^ p, hxp_mem⟩ : P_ag) = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hxp_ord, hPag_card])
      intro z hz
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hsub ▸ Subgroup.mem_top (⟨z, hz⟩ : P_ag))
      have hz_eq : z = x ^ ((p : ℤ) * k) := by
        have h1 := congrArg Subtype.val hk
        simpa only [Subgroup.coe_zpow, ← zpow_natCast, ← zpow_mul] using h1.symm
      exact hz_eq ▸ Subgroup.mem_zpowers_iff.mpr ⟨(p : ℤ) * k, rfl⟩
    -- Take Maschke complement A to ⟨x^{p^{m-1}}⟩ in E = P[p].
    let E : Subgroup P := (⊤ : Subgroup P).ohm p 1
    have hE_inv : E.IsAutInvariant φ := Subgroup.isAutInvariant_top_ohm φ p 1
    have hE_pow : ∀ e : E, e ^ p = 1 := fun e ↦ Subtype.ext <| by
      rw [Subgroup.coe_pow, Subgroup.coe_one]
      simpa only [pow_one] using Subgroup.mem_top_ohm_iff_pow_eq_one.mp e.2
    let z : P := x ^ (p ^ (m - 1))
    have hz_ord : orderOf z = p := by
      rw [orderOf_pow' x (pow_pos hp.pos _).ne', hx_ord,
        Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le m 1)),
        show p ^ m = p ^ (m - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hm_pos],
        Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    have hz_mem_E : z ∈ E := Subgroup.mem_top_ohm_iff_pow_eq_one.mpr <| by
      rw [pow_one]
      simpa only [hz_ord] using pow_orderOf_eq_one z
    let Z₀ : Subgroup E := Subgroup.zpowers (⟨z, hz_mem_E⟩ : E)
    have hZ₀_card : Nat.card Z₀ = p := by
      rw [Nat.card_zpowers, ← Subgroup.orderOf_coe (⟨z, hz_mem_E⟩ : E), hz_ord]
    have hZ₀_inv : Z₀.IsAutInvariant (autRestrict φ hE_inv) :=
      Subgroup.isAutInvariant_iff_forall_mem.mpr fun b e he ↦ by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp he
        have hz_fix : autRestrict φ hE_inv b ⟨z, hz_mem_E⟩ = ⟨z, hz_mem_E⟩ :=
          Subtype.ext <| (coe_autRestrict_apply φ hE_inv b ⟨z, hz_mem_E⟩).trans
            (Subgroup.isAutCentralized_iff.mp hC_cent b z (C.pow_mem (Subgroup.mem_zpowers x) _))
        rw [map_zpow, hz_fix]
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
    obtain ⟨A₀, hZA_sup, hZA_inf, hA₀_inv⟩ :=
      exists_isCompl_isAutInvariant_of_pow_eq_one hE_pow (autRestrict φ hE_inv) hcop_Qp hZ₀_inv
    let A : Subgroup P := A₀.map E.subtype
    have hA_le_E : A ≤ E := by rintro _ ⟨e, -, rfl⟩; exact e.2
    have hA_inv : A.IsAutInvariant φ := (isAutInvariant_autRestrict_iff φ hE_inv).mp hA₀_inv
    have hA_pow : ∀ a : A, a ^ p = 1 := fun a ↦ Subtype.ext <| by
      rw [Subgroup.coe_pow, Subgroup.coe_one]
      simpa only [pow_one] using Subgroup.mem_top_ohm_iff_pow_eq_one.mp (hA_le_E a.2)
    have hCA_disj : Disjoint C A := by
      rw [Subgroup.disjoint_def]
      intro g hgC hgA
      have hg_pow : g ^ p = 1 := congrArg Subtype.val (hA_pow ⟨g, hgA⟩)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgC
      have hdvd_k : (p ^ (m - 1) : ℤ) ∣ k := by
        have hpow_x : x ^ (k * p) = 1 := by rw [zpow_mul, zpow_natCast, hk, hg_pow]
        have hdvd_m : (p ^ m : ℤ) ∣ k * p := by
          rw [← Nat.cast_pow, ← hx_ord]; exact orderOf_dvd_iff_zpow_eq_one.mpr hpow_x
        have hpm : (p ^ m : ℤ) = (p ^ (m - 1) : ℤ) * p := by
          exact_mod_cast (show p ^ m = p ^ (m - 1) * p by
            rw [← pow_succ, Nat.sub_add_cancel hm_pos])
        rw [hpm] at hdvd_m
        exact Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.mpr hp.ne_zero) hdvd_m
      obtain ⟨t, rfl⟩ := hdvd_k
      have hg_mem_Z : (⟨g, hA_le_E hgA⟩ : E) ∈ Z₀ :=
        Subgroup.mem_zpowers_iff.mpr ⟨t, Subtype.ext <| by
        change z ^ t = g
        rw [← hk, zpow_mul, ← Nat.cast_pow, zpow_natCast]⟩
      have hg_mem_A₀ : (⟨g, hA_le_E hgA⟩ : E) ∈ A₀ := by
        obtain ⟨e, heA₀, heg⟩ := Subgroup.mem_map.mp hgA
        have heq : e = ⟨g, hA_le_E hgA⟩ := Subtype.ext heg
        exact heq ▸ heA₀
      have h1 : (⟨g, hA_le_E hgA⟩ : E) = 1 :=
        Subgroup.mem_bot.mp (hZA_inf ▸ ⟨hg_mem_Z, hg_mem_A₀⟩)
      exact congrArg Subtype.val h1
    have hcard_E : Nat.card E = p * Nat.card A := by
      have hZA_comp : Z₀.IsComplement' A₀ := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
        (disjoint_iff.mpr hZA_inf) (by
          ext e
          simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
          obtain ⟨u, hu, v, hv, huv⟩ := Subgroup.mem_sup.mp (hZA_sup ▸ Subgroup.mem_top e)
          exact ⟨u, hu, v, hv, huv⟩)
      have h1 := hZA_comp.card_mul_card
      have hcardA : Nat.card A = Nat.card A₀ :=
        Nat.card_congr (Subgroup.equivMapOfInjective A₀ E.subtype E.subtype_injective).symm.toEquiv
      rw [hZ₀_card, ← hcardA] at h1
      exact h1.symm
    have hCA_card : Nat.card C * Nat.card A = Nat.card P := by
      have hEA := Subgroup.natCard_top_ohm_mul_natCard_top_agemo (G := P) p 1
      change Nat.card E * Nat.card P_ag = Nat.card P at hEA
      rw [hcard_E, hPag_card, mul_comm p (Nat.card A), mul_assoc,
        show p * p ^ (m - 1) = p ^ m by rw [← pow_succ', Nat.sub_add_cancel hm_pos],
        mul_comm, ← hC_card] at hEA
      exact hEA
    have hCA_comp : C.IsComplement' A :=
      Subgroup.isComplement'_of_card_mul_and_disjoint hCA_card hCA_disj
    -- Transfer irreducibility and nontriviality from U₁ to A via π|_A : A ≃* U₁.
    have hπA_inj : Function.Injective (π.comp A.subtype) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro a ha
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at ha
      exact Subgroup.mem_bot.mpr (Subtype.ext
        (Subgroup.disjoint_def.mp hCA_disj (hPag_le_C ha) a.2))
    have hA_map_le : A.map π ≤ U₁ := by
      rw [hU₁_eq_U]
      refine Subgroup.map_mono fun a ha ↦ Subgroup.mem_top_ohm_iff_pow_eq_one.mpr ?_
      have ha1 : a ^ p = 1 := congrArg Subtype.val (hA_pow ⟨a, ha⟩)
      have hm2 : 1 ≤ m - 1 := by omega
      rw [show p ^ (m - 1) = p * p ^ (m - 1 - 1) by rw [← pow_succ', Nat.sub_add_cancel hm2],
        pow_mul, ha1, one_pow]
    have hU₁_card : Nat.card U₁ = Nat.card A := by
      have hUW_comp : U₁.IsComplement' W₁ := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
        (disjoint_iff.mpr hU₁W₁_inf) (by
          ext v
          simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
          obtain ⟨u, hu, w, hw, huw⟩ := Subgroup.mem_sup.mp (hU₁W₁_top ▸ Subgroup.mem_top v)
          exact ⟨u, hu, w, hw, huw⟩)
      have hV_card : Nat.card U₁ * p = Nat.card V := by
        simpa only [hW₁_card] using hUW_comp.card_mul_card
      have hlagP : Nat.card P_ag * Nat.card V = Nat.card P := Subgroup.card_mul_index P_ag
      have hEA := Subgroup.natCard_top_ohm_mul_natCard_top_agemo (G := P) p 1
      change Nat.card E * Nat.card P_ag = Nat.card P at hEA
      rw [mul_comm] at hEA
      have hVE : Nat.card V = Nat.card E :=
        Nat.eq_of_mul_eq_mul_left Nat.card_pos (hlagP.trans hEA.symm)
      rw [hVE, hcard_E, mul_comm p] at hV_card
      exact Nat.eq_of_mul_eq_mul_right hp.pos hV_card
    let eA_range : A ≃* (A.map π) :=
      MulEquiv.ofBijective ((π.comp A.subtype).codRestrict (A.map π)
        fun a ↦ ⟨a.1, a.2, rfl⟩)
        ⟨fun a b h ↦ hπA_inj (congrArg Subtype.val h),
         fun ⟨_, ⟨a, ha, rfl⟩⟩ ↦ ⟨⟨a, ha⟩, rfl⟩⟩
    have hA_map_eq : A.map π = U₁ := by
      have hcard_map : Nat.card ↥(A.map π) = Nat.card A := Nat.card_congr eA_range.symm.toEquiv
      exact Subgroup.eq_of_le_of_card_ge hA_map_le (by rw [hcard_map, hU₁_card])
    let eA : A ≃* U₁ := eA_range.trans (MulEquiv.subgroupCongr hA_map_eq)
    have heA_val : ∀ a : A, (eA a : V) = π a.1 := fun _ ↦ rfl
    have heA_conj : (MulAut.congr eA).toMonoidHom.comp (autRestrict φ hA_inv) =
        autRestrict φbar hU₁_inv := by
      refine MonoidHom.ext fun b ↦ MulEquiv.ext fun u ↦ ?_
      obtain ⟨a, rfl⟩ := eA.surjective u
      apply Subtype.ext
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.congr_apply,
        MulEquiv.trans_apply, MulEquiv.symm_apply_apply, heA_val, coe_autRestrict_apply]
      exact (MulAut.mapQuotient_mk P_ag (φ b) a.1).symm
    have hU₁_act_ne : autRestrict φbar hU₁_inv ≠ 1 :=
      mt (autRestrict_eq_one_iff φbar hU₁_inv).mp hU₁_nc
    have hU₁_act_irr : Subgroup.IsIrreducibleAutAction (autRestrict φbar hU₁_inv) := by
      refine Subgroup.isIrreducibleAutAction_iff.mpr
        ⟨Subgroup.nontrivial_of_aut_ne_one hU₁_act_ne, fun L hL ↦ ?_⟩
      have hL_map_inv : (L.map U₁.subtype).IsAutInvariant φbar :=
        (isAutInvariant_autRestrict_iff φbar hU₁_inv).mp hL
      have hL_map_le : L.map U₁.subtype ≤ U₁ := by rintro _ ⟨u, -, rfl⟩; exact u.2
      rcases hU₁_irr (L.map U₁.subtype) hL_map_le hL_map_inv with hbot | htop
      · left
        rw [← Subgroup.comap_map_eq_self_of_injective U₁.subtype_injective L, hbot]
        exact U₁.ker_subtype
      · right
        refine eq_top_iff.mpr fun u _ ↦ ?_
        have hu_mem : (u : V) ∈ L.map U₁.subtype := by rw [htop]; exact u.2
        obtain ⟨u', hu'L, hu'u⟩ := hu_mem
        have heq : u' = u := Subtype.ext hu'u
        exact heq ▸ hu'L
    have hA_act_ne : autRestrict φ hA_inv ≠ 1 := fun h1 ↦ hU₁_act_ne (by
      rw [← heA_conj, h1, MonoidHom.comp_one])
    have hA_act_irr : Subgroup.IsIrreducibleAutAction (autRestrict φ hA_inv) :=
      (Subgroup.isIrreducibleAutAction_congr eA (autRestrict φ hA_inv)).mp
        (heA_conj ▸ hU₁_act_irr)
    exact isTwoPrimeFamilyIII_iff.mpr ⟨hnc, P, Q, hP_norm, hP_comm, hcomp, hQ_cyc, hidx_q,
      C, A, m, hm_gt1, hCA_comp, inferInstance, hC_card, hA_pow, hC_cent, hA_inv,
      hA_act_ne, hA_act_irr⟩
  · -- Sub-case 1 -> Family (ii).
    left
    obtain ⟨W₁, hW₁_le_W, hW₁_inv, hW₁_nc, hW₁_irr⟩ :=
      exists_irreducible_not_centralized_le hV_pow φbar hcop_Qp hW_inv hW_cent
    have hW₁_not_U : ¬ W₁ ≤ U := fun hle ↦ hW₁_nc <| by
      have hbot : W₁ = ⊥ := eq_bot_iff.mpr fun v hv ↦ hUW_inf ▸ ⟨hle hv, hW₁_le_W hv⟩
      exact hbot ▸ Subgroup.isAutCentralized_bot φbar
    have hW₁_top : W₁ = ⊤ := hfull_of_witness W₁ hW₁_inv hW₁_not_U hW₁_nc
    have hU_bot : U = ⊥ := eq_bot_iff.mpr fun v hv ↦
      hUW_inf ▸ ⟨hv, hW₁_le_W (hW₁_top ▸ Subgroup.mem_top v)⟩
    have hohm_eq_ag : P_ohm = P_ag := by
      rw [← hU_comap, hU_bot]
      exact QuotientGroup.ker_mk' P_ag
    obtain ⟨k, hk_pos, heP⟩ := homocyclic_of_ohm_eq_agemo hp hm_pos hm_exp hohm_eq_ag
    have hirr_V : Subgroup.IsIrreducibleAutAction φbar :=
      Subgroup.isIrreducibleAutAction_iff.mpr
        ⟨Subgroup.nontrivial_of_aut_ne_one hφbar_ne, fun L hL ↦ by
          rcases hW₁_irr L (hW₁_top ▸ le_top) hL with hbot | htop
          · exact Or.inl hbot
          · exact Or.inr (htop.trans hW₁_top)⟩
    exact isTwoPrimeFamilyII_iff.mpr ⟨hnc, P, Q, hP_norm, hP_comm, hcomp, hQ_cyc,
      ⟨m, k, hm_pos, hk_pos, heP⟩, hidx_q, hφbar_ne, hirr_V⟩

end PartI

end Papers.arxiv_2401_07834
