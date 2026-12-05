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
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2403_05774.Defs
public import Papers.arxiv_2403_05774.PrimePowerBound
public import Papers.arxiv_2403_05774.PrimePowerClassification
public import Papers.arxiv_2403_05774.SemidirectFamily

import PaperLib.GroupTheory.Finite.CLT
import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.NatDivisors
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Exact CLT-Degree Formula for $C_p^n \rtimes C_q$ and Witnesses ($A_4$, $C_6$)

This module formalizes the exact formula $d_{\mathrm{CLT}}(C_p^n \rtimes_\varphi C_q) =
(n + 3) / (2n + 2)$ for irreducible actions of $C_q$ on $C_p^n$ together with the concrete
$A_4 \simeq_* C_2^2 \rtimes C_3$ ($d_{\mathrm{CLT}}(A_4) = 5/6$) and cyclic $C_6$ equality
witnesses from Section 1 (Intro Bullet 4) of Marius Tărnăuceanu, *On CLT and non-CLT groups*
(`arXiv:2403.05774`), proved unconditionally under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2403_05774`:
* `mulAutOfDistribMulAction`, `mulAutOfDistribMulAction_def`, `mulAutOfDistribMulAction_apply`,
  `distribMulActionOfMulAutHom_mulAutOfDistribMulAction`: bridge converting `[DistribMulAction K V]`
  to `K →* MulAut (Multiplicative V)` and inverting `distribMulActionOfMulAutHom`.
* `subgroupOrderCount_semidirectProduct_zmod_eq`, `cltDegree_semidirectProduct_zmod_eq`,
  `cltDegree_semidirectProduct_zmod_of_distribMulAction`: exact formulas $D = n + 3$ and
  $d_{\mathrm{CLT}}(C_p^n \rtimes_\varphi C_q) = (n + 3) / (2n + 2)$.
* `exists_mulEquiv_semidirectProduct_alternatingGroup_fin_four`,
  `forall_proper_isPrimePow_alternatingGroup_fin_four`,
  `cltDegree_alternatingGroup_fin_four_eq_formula`,
  `cltDegree_alternatingGroup_fin_four_witness`: concrete $A_4$ witness realizing the
  $(n + 3) / (2n + 2)$ equality branch at $p = 2, n = 2, q = 3$.
* `forall_proper_isPrimePow_multiplicative_zmod_six`: concrete $C_6$ witness realizing the cyclic
  $p q$ equality branch.

## Source correspondence

* `main.tex` (`arXiv:2403.05774`, Section 1, lines 86--89; note
  `main.tex` has no `\label` anchors):
  * Formula $d_{\mathrm{CLT}}(C_p^n \rtimes C_q) = (n + 3) / (2n + 2)$:
    `subgroupOrderCount_semidirectProduct_zmod_eq`, `cltDegree_semidirectProduct_zmod_eq`,
    `cltDegree_semidirectProduct_zmod_of_distribMulAction`.
  * Concrete $A_4$ and $C_6$ equality witnesses:
    `exists_mulEquiv_semidirectProduct_alternatingGroup_fin_four`,
    `forall_proper_isPrimePow_alternatingGroup_fin_four`,
    `cltDegree_alternatingGroup_fin_four_eq_formula`,
    `cltDegree_alternatingGroup_fin_four_witness`,
    `forall_proper_isPrimePow_multiplicative_zmod_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05774

open Group
open scoped IsMulCommutative

/-! ### 1. Action Bridge and Exact Formula `(n + 3) / (2 * n + 2)` -/

/-- Homomorphism `K →* MulAut (Multiplicative V)` induced by `[DistribMulAction K V]`. -/
def mulAutOfDistribMulAction (K V : Type*) [Group K] [AddCommGroup V] [DistribMulAction K V] :
    K →* MulAut (Multiplicative V) where
  toFun k := (DistribMulAction.toAddEquiv V k).toMultiplicative
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_smul]

/-- Definitional expansion of `mulAutOfDistribMulAction`. -/
theorem mulAutOfDistribMulAction_def (K V : Type*) [Group K] [AddCommGroup V]
    [DistribMulAction K V] :
    mulAutOfDistribMulAction K V =
      { toFun := fun k ↦ (DistribMulAction.toAddEquiv V k).toMultiplicative
        map_one' := by ext x; simp
        map_mul' := fun a b ↦ by ext x; simp [mul_smul] } := by
  rfl

/-- Evaluation of `mulAutOfDistribMulAction` on `Multiplicative V`. -/
@[simp, grind =]
theorem mulAutOfDistribMulAction_apply {K V : Type*} [Group K] [AddCommGroup V]
    [DistribMulAction K V] (k : K) (x : Multiplicative V) :
    (mulAutOfDistribMulAction K V k x).toAdd = k • x.toAdd := by
  rfl

/-- Round-trip identity: recovering `[DistribMulAction K V]` from
`mulAutOfDistribMulAction K V` via `distribMulActionOfMulAutHom` yields the original action. -/
theorem distribMulActionOfMulAutHom_mulAutOfDistribMulAction (K V : Type*) [Group K]
    [AddCommGroup V] [act : DistribMulAction K V] :
    distribMulActionOfMulAutHom (mulAutOfDistribMulAction K V) = act := by
  refine DistribMulAction.ext ?_
  funext k v
  change @HSMul.hSMul K V V
    (@instHSMul K V (distribMulActionOfMulAutHom (mulAutOfDistribMulAction K V)).toSMul) k v = _
  rw [distribMulActionOfMulAutHom_smul, mulAutOfDistribMulAction_apply, toAdd_ofAdd]
  rfl

private lemma one_le_of_isIrreducibleGModule_formula {q p n : ℕ}
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin n → ZMod p)))
    (hirr : let _ := distribMulActionOfMulAutHom φ
      IsIrreducibleGModule (Multiplicative (ZMod q)) (Fin n → ZMod p)) : 1 ≤ n := by
  let _ := distribMulActionOfMulAutHom φ
  have := (isIrreducibleGModule_iff.mp hirr).1
  by_contra hn0
  have hn_zero : n = 0 := by omega
  subst hn_zero
  exact false_of_nontrivial_of_subsingleton (Fin 0 → ZMod p)

private lemma eq_one_of_prime_pow_prime_formula {p n : ℕ} (hp : p.Prime)
    (hpow : (p ^ n).Prime) : n = 1 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn0' : n = 0 := by omega
    subst hn0'
    rw [pow_zero] at hpow
    exact absurd hpow Nat.not_prime_one
  · rfl
  · exfalso
    have hdvd : p ∣ p ^ n := dvd_pow_self p (by omega)
    rcases hpow.eq_one_or_self_of_dvd p hdvd with h1 | hself
    · exact hp.ne_one h1
    · exact (lt_self_pow₀ hp.one_lt hn2).ne hself

private lemma card_semidirectProduct_zmod_formula {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin n → ZMod p))) :
    Nat.card (Multiplicative (Fin n → ZMod p) ⋊[φ] Multiplicative (ZMod q)) = p ^ n * q := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod,
    Nat.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Exact subgroup-order count `n + 3` for $C_p^n \rtimes_\varphi C_q$ when $C_q$ acts
irreducibly on $C_p^n$ ($p \neq q$ primes). -/
theorem subgroupOrderCount_semidirectProduct_zmod_eq {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin n → ZMod p)))
    (hirr : let _ := distribMulActionOfMulAutHom φ
      IsIrreducibleGModule (Multiplicative (ZMod q)) (Fin n → ZMod p)) :
    subgroupOrderCount (Multiplicative (Fin n → ZMod p) ⋊[φ] Multiplicative (ZMod q)) =
      n + 3 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hn_pos : 1 ≤ n := one_le_of_isIrreducibleGModule_formula φ hirr
  let G := Multiplicative (Fin n → ZMod p) ⋊[φ] Multiplicative (ZMod q)
  have : Finite G := Finite.of_equiv (Multiplicative (Fin n → ZMod p) × Multiplicative (ZMod q))
    SemidirectProduct.equivProd.symm
  have hcard : Nat.card G = p ^ n * q := card_semidirectProduct_zmod_formula hp hq φ
  have hpf_eq : (Nat.card G).primeFactors = {p, q} := by
    rw [hcard, Nat.primeFactors_mul (pow_ne_zero n hp.ne_zero) hq.ne_zero,
      Nat.primeFactors_pow p (by omega), hp.primeFactors, hq.primeFactors]
    rfl
  have hpf : 2 ≤ (Nat.card G).primeFactors.card := by rw [hpf_eq, Finset.card_pair hne]
  have hfac_p : (Nat.card G).factorization p = n := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero n hp.ne_zero) hq.ne_zero]
    simp [hp.factorization_pow, hq.factorization, hne]
  have hfac_q : (Nat.card G).factorization q = 1 := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero n hp.ne_zero) hq.ne_zero]
    simp [hp.factorization_pow, hq.factorization, hne.symm]
  have hsub_eq := (subgroupOrderCount_eq_sum_factorization_add_two_iff G hpf).mpr
    (forall_proper_isPrimePow_of_semidirectProduct hp hq hne φ hirr)
  change subgroupOrderCount G = n + 3
  rw [hsub_eq, hpf_eq, Finset.sum_pair hne, hfac_p, hfac_q]

/-- Exact CLT-degree formula: for any primes $p, q$ and irreducible action of $C_q$ on $C_p^n$
(forcing $1 \le n$, and when $p = q$ forcing $n = 1$ with a $p$-group of order $p^2$),
$$d_{\mathrm{CLT}}(C_p^n \rtimes_\varphi C_q) = \frac{n + 3}{2n + 2}.$$ -/
theorem cltDegree_semidirectProduct_zmod_eq {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin n → ZMod p)))
    (hirr : let _ := distribMulActionOfMulAutHom φ
      IsIrreducibleGModule (Multiplicative (ZMod q)) (Fin n → ZMod p)) :
    cltDegree (Multiplicative (Fin n → ZMod p) ⋊[φ] Multiplicative (ZMod q)) =
      ((n : ℝ) + 3) / (2 * (n : ℝ) + 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let G := Multiplicative (Fin n → ZMod p) ⋊[φ] Multiplicative (ZMod q)
  have : Finite G := Finite.of_equiv (Multiplicative (Fin n → ZMod p) × Multiplicative (ZMod q))
    SemidirectProduct.equivProd.symm
  have hcard : Nat.card G = p ^ n * q := card_semidirectProduct_zmod_formula hp hq φ
  by_cases hne : p = q
  · subst hne
    have : Fact p.Prime := ⟨hp⟩
    let instAct : DistribMulAction (Multiplicative (ZMod p)) (Fin n → ZMod p) :=
      distribMulActionOfMulAutHom φ
    have hn_pos : 1 ≤ n := one_le_of_isIrreducibleGModule_formula φ hirr
    have hQp : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1)
      (by rw [pow_one, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    have hp_dvd_V : p ∣ Nat.card (Fin n → ZMod p) := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; exact dvd_pow_self p (by omega)
    obtain ⟨v₀, hv₀_fix, hv₀_ne⟩ :=
      @IsPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point p (Multiplicative (ZMod p))
        _ hQp _ (Fin n → ZMod p) instAct.toMulAction _ hp_dvd_V (0 : Fin n → ZMod p) (by
          rw [@MulAction.mem_fixedPoints (Multiplicative (ZMod p)) (Fin n → ZMod p) _
            instAct.toMulAction]
          intro k
          exact instAct.smul_zero k)
    let W : AddSubgroup (Fin n → ZMod p) :=
      { carrier := {v : Fin n → ZMod p | ∀ k : Multiplicative (ZMod p),
          (φ k (Multiplicative.ofAdd v)).toAdd = v}
        zero_mem' := fun k ↦ by simp
        add_mem' := fun ha hb k ↦ by
          change (φ k (Multiplicative.ofAdd (_ + _))).toAdd = _
          rw [ofAdd_add, map_mul, toAdd_mul, ha k, hb k]
        neg_mem' := fun ha k ↦ by
          change (φ k (Multiplicative.ofAdd (-_))).toAdd = -_
          rw [ofAdd_neg, map_inv, toAdd_inv, ha k] }
    have hW_ne_bot : W ≠ ⊥ := fun hbot ↦ hv₀_ne (by
      have hv₀W : v₀ ∈ W := fun k ↦ by rw [← distribMulActionOfMulAutHom_smul]; exact hv₀_fix k
      rw [hbot, AddSubgroup.mem_bot] at hv₀W
      exact hv₀W.symm)
    have hW_top : W = ⊤ := by
      refine (((@isIrreducibleGModule_iff _ _ _ _ instAct).mp hirr).2 W
        fun k v hv ↦ ?_).resolve_left hW_ne_bot
      change @HSMul.hSMul (Multiplicative (ZMod p)) (Fin n → ZMod p) (Fin n → ZMod p)
        (@instHSMul _ _ instAct.toSMul) k v ∈ W
      rw [distribMulActionOfMulAutHom_smul, hv k]
      exact hv
    have hprime_V : Nat.Prime (Nat.card (Fin n → ZMod p)) :=
      (@IsIrreducibleGModule.prime_natCard_and_gEnd_eq_of_trivial _ _ _ _ instAct _ hirr
        (fun k v ↦ by
          change @HSMul.hSMul (Multiplicative (ZMod p)) (Fin n → ZMod p) (Fin n → ZMod p)
            (@instHSMul _ _ instAct.toSMul) k v = v
          rw [distribMulActionOfMulAutHom_smul]
          exact (hW_top ▸ trivial : v ∈ W) k)).1
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hprime_V
    have hn1 : n = 1 := eq_one_of_prime_pow_prime_formula hp hprime_V
    subst hn1
    have hGp : IsPGroup p G := IsPGroup.of_card (n := 2) (by rw [hcard, pow_one, sq])
    have : IsNilpotent G := hGp.isNilpotent
    have hclt : cltDegree G = 1 := (cltDegree_eq_one_iff G).mpr IsNilpotent.isCLT
    change cltDegree G = _
    rw [hclt]
    norm_num
  · have hcop : Nat.Coprime (p ^ n) q := ((Nat.coprime_primes hp hq).mpr hne).pow_left n
    have hdiv : (Nat.card G).divisors.card = 2 * n + 2 := by
      rw [hcard, Nat.Coprime.card_divisors_mul hcop, Nat.divisors_prime_pow hp, Finset.card_map,
        Finset.card_range, show q = q ^ 1 from (pow_one q).symm, Nat.divisors_prime_pow hq,
        Finset.card_map, Finset.card_range]
      ring
    change cltDegree G = _
    rw [cltDegree_def, subgroupOrderCount_semidirectProduct_zmod_eq hp hq hne φ hirr, hdiv]
    push_cast
    ring

/-- `DistribMulAction`-parameterized version of `cltDegree_semidirectProduct_zmod_eq`. -/
theorem cltDegree_semidirectProduct_zmod_of_distribMulAction {p q n : ℕ} (hp : p.Prime)
    (hq : q.Prime) [DistribMulAction (Multiplicative (ZMod q)) (Fin n → ZMod p)]
    (hirr : IsIrreducibleGModule (Multiplicative (ZMod q)) (Fin n → ZMod p)) :
    cltDegree (Multiplicative (Fin n → ZMod p) ⋊[mulAutOfDistribMulAction
      (Multiplicative (ZMod q)) (Fin n → ZMod p)] Multiplicative (ZMod q)) =
      ((n : ℝ) + 3) / (2 * (n : ℝ) + 2) := by
  have hirr' :
      (let _ := distribMulActionOfMulAutHom
        (mulAutOfDistribMulAction (Multiplicative (ZMod q)) (Fin n → ZMod p))
       IsIrreducibleGModule (Multiplicative (ZMod q)) (Fin n → ZMod p)) := by
    rw [distribMulActionOfMulAutHom_mulAutOfDistribMulAction]
    exact hirr
  exact cltDegree_semidirectProduct_zmod_eq hp hq
    (mulAutOfDistribMulAction (Multiplicative (ZMod q)) (Fin n → ZMod p)) hirr'

/-! ### 2. Concrete Witnesses (`A₄` and `C₆`) -/

/-- Concrete $A_4$ witness: $A_4 \simeq_* C_2^2 \rtimes_\varphi C_3$ where $C_3$ acts nontrivially
and irreducibly on $C_2^2$. -/
theorem exists_mulEquiv_semidirectProduct_alternatingGroup_fin_four :
    ∃ φ : Multiplicative (ZMod 3) →* MulAut (Multiplicative (Fin 2 → ZMod 2)),
      φ ≠ 1 ∧
      (let _ := distribMulActionOfMulAutHom φ
       IsIrreducibleGModule (Multiplicative (ZMod 3)) (Fin 2 → ZMod 2)) ∧
      Nonempty (alternatingGroup (Fin 4) ≃*
        Multiplicative (Fin 2 → ZMod 2) ⋊[φ] Multiplicative (ZMod 3)) := by
  let V : Subgroup (alternatingGroup (Fin 4)) := alternatingGroup.kleinFour (Fin 4)
  have hV_norm : V.Normal := alternatingGroup.normal_kleinFour (by simp)
  have hV_min : PaperLib.Subgroup.IsMinimalNormal V := Subgroup.isMinimalNormal_kleinFour_fin_four
  have hV_card : Nat.card V = 2 ^ 2 :=
    (alternatingGroup.kleinFour_card_of_card_eq_four (α := Fin 4) (by simp)).trans (by decide)
  have hVP : IsPGroup 2 V := IsPGroup.of_card hV_card
  let c : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hc3 : orderOf c = 3 := by
    have hc_pow : c ^ 3 = 1 := Subtype.ext (by decide)
    have hc_ne : c ≠ 1 := mt (congrArg Subtype.val) (by decide)
    exact (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hc_pow) |>.resolve_left
      (orderOf_eq_one_iff.not.mpr hc_ne)
  let Q : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers c
  have hQ_card : Nat.card Q = 3 := by rw [Nat.card_zpowers, hc3]
  have hcomp : V.IsComplement' Q := by
    have hcop : Nat.Coprime (Nat.card V) (Nat.card Q) := by rw [hV_card, hQ_card]; decide
    have hcard_prod : Nat.card V * Nat.card Q = Nat.card (alternatingGroup (Fin 4)) := by
      rw [hV_card, hQ_card, alternatingGroup.card_of_card_eq_four (by simp)]; decide
    exact Subgroup.isComplement'_of_coprime hcard_prod hcop
  obtain ⟨φ, hirr, ⟨e⟩⟩ := semidirect_of_isMinimalNormal_isComplement' Nat.prime_two
    Nat.prime_three (by decide : 1 ≤ 2) hV_min hVP hV_card hQ_card hcomp
  refine ⟨φ, ?_, hirr, ⟨e⟩⟩
  intro hφ1
  have hcomm : IsMulCommutative (alternatingGroup (Fin 4)) := by
    rw [hφ1] at e
    let e' := e.trans SemidirectProduct.mulEquivProd
    have : IsMulCommutative (Multiplicative (Fin 2 → ZMod 2) × Multiplicative (ZMod 3)) :=
      inferInstance
    exact ⟨⟨fun x y ↦ e'.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  have hne_comm : ¬ IsMulCommutative (alternatingGroup (Fin 4)) := by
    intro hc
    let c₂ : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have hval : (c * c₂).1 = (c₂ * c).1 := congrArg Subtype.val (@mul_comm' _ _ hc c c₂)
    revert hval
    decide
  exact hne_comm hcomm

/-- Every nontrivial proper subgroup of $A_4$ has prime-power order. -/
theorem forall_proper_isPrimePow_alternatingGroup_fin_four :
    ∀ H : Subgroup (alternatingGroup (Fin 4)), H ≠ ⊥ → H ≠ ⊤ → IsPrimePow (Nat.card H) := by
  obtain ⟨φ, hφ1, hirr, ⟨e⟩⟩ := exists_mulEquiv_semidirectProduct_alternatingGroup_fin_four
  exact ((forall_proper_isPrimePow_iff (alternatingGroup (Fin 4))).mpr
    (Or.inr ⟨2, 3, 2, Nat.prime_two, Nat.prime_three, by decide, by decide, φ, hφ1, hirr,
      ⟨e⟩⟩)).2

/-- Re-derivation of $d_{\mathrm{CLT}}(A_4) = 5 / 6$ from the formula $(n + 3) / (2n + 2)$ at
$n = 2$. -/
theorem cltDegree_alternatingGroup_fin_four_eq_formula :
    cltDegree (alternatingGroup (Fin 4)) = ((2 : ℝ) + 3) / (2 * 2 + 2) := by
  obtain ⟨φ, _, hirr, ⟨e⟩⟩ := exists_mulEquiv_semidirectProduct_alternatingGroup_fin_four
  rw [cltDegree_congr e,
    cltDegree_semidirectProduct_zmod_eq Nat.prime_two Nat.prime_three φ hirr]
  norm_num

/-- Verification that `cltDegree_alternatingGroup_fin_four` (`5 / 6`) agrees with
$(n + 3) / (2n + 2)$ at $n = 2$. -/
theorem cltDegree_alternatingGroup_fin_four_witness :
    cltDegree (alternatingGroup (Fin 4)) = 5 / 6 ∧
      ((2 : ℝ) + 3) / (2 * 2 + 2) = 5 / 6 :=
  ⟨cltDegree_alternatingGroup_fin_four, by norm_num⟩

/-- Concrete $C_6$ witness: `Multiplicative (ZMod 6)` realizes the cyclic $p q$ equality branch of
the classification with every nontrivial proper subgroup of prime-power order. -/
theorem forall_proper_isPrimePow_multiplicative_zmod_six :
    (∀ H : Subgroup (Multiplicative (ZMod 6)), H ≠ ⊥ → H ≠ ⊤ → IsPrimePow (Nat.card H)) ∧
      cltDegree (Multiplicative (ZMod 6)) =
        ((∑ p ∈ (Nat.card (Multiplicative (ZMod 6))).primeFactors,
            ((Nat.card (Multiplicative (ZMod 6))).factorization p : ℝ)) + 2) /
          (∏ p ∈ (Nat.card (Multiplicative (ZMod 6))).primeFactors,
            ((Nat.card (Multiplicative (ZMod 6))).factorization p + 1 : ℝ)) := by
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 2 * 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcyc : IsCyclic (Multiplicative (ZMod 6)) :=
    isAddCyclic_additive_iff.mp (inferInstance : IsAddCyclic (ZMod 6))
  obtain ⟨hpf, hprop⟩ := (forall_proper_isPrimePow_iff (Multiplicative (ZMod 6))).mpr
    (Or.inl ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, hcyc, hcard⟩)
  exact ⟨hprop, (cltDegree_eq_sum_factorization_add_two_div_iff _ hpf).mpr hprop⟩

end Papers.arxiv_2403_05774
