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

public import Papers.arxiv_2405_04141.Defs
public import Papers.arxiv_2405_04141.TwoGroupFactorExchange

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Element Orders in Extraspecial, Almost Extraspecial, and Generalized Extraspecial 2-Groups

This module formalizes the $p = 2$ element-order counting results of Section 2 (`Lemma 2.4`,
inductive identity `(1)`, `Theorem 2.5` (i)–(vi), and the Section 2 omega-subgroup remark on
$D_8 \circ C_4$) of Mihai-Silviu Lazorec, *Element orders in extraspecial groups*
(`arXiv:2405.04141`, `main.tex`).

## Main declarations

* `exactOrderCount_two_dihedralFour`, `exactOrderCount_two_quaternionTwo`,
  `exactOrderCount_two_d8PowC4_one`, `exactOrderCount_two_elemAbelianTwo`: base-case counts of
  elements of order $2$ in $D_8$, $Q_8$, $D_8 \circ C_4$, and $C_2^k$.
* `lemma_2_4`, `lemma_2_4_d8Pow`, `lemma_2_4_d8PowQ8`, `lemma_2_4_d8PowC4`: central-product
  involution recurrence $n_2(D_8 \circ G_{n-1}) = 2^{m-2} + 2 n_2(G_{n-1}) + 1$.
* `inductive_involution_formula`: closed-form recurrence `(1)` for $n_2(G_n)$ ($n \ge 2$).
* `theorem_2_5_i`, `theorem_2_5_ii`, `theorem_2_5_iii`, `theorem_2_5_iv`, `theorem_2_5_v`,
  `theorem_2_5_vi`: exact formulas for $n_2(G)$, $n_4(G)$, and $\psi(G)$ across all six families of
  (generalized/almost) extraspecial $2$-groups.
* `natCard_omegaSet_one_d8PowC4_one`, `natCard_omegaSubgroup_one_d8PowC4_one`,
  `not_isRegularPGroup_d8PowC4_one`: verification that $|\Omega_{\{1\}}(D_8 \circ C_4)| = 8$ while
  $|\Omega_1(D_8 \circ C_4)| = 16$, so $D_8 \circ C_4$ is not regular.
-/

public section

namespace Papers.arxiv_2405_04141

open Subgroup

/-! ### 1. Base-Case Involution Counts and Exponents -/

section BaseCases

private lemma exactOrderCount_two_eq_filter_card (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] :
    exactOrderCount 2 G = (Finset.univ.filter fun x : G ↦ x ≠ 1 ∧ x ^ 2 = 1).card := by
  classical
  have h1 : Nat.card (Monoid.powSolSet 2 G) =
      (Finset.univ.filter fun x : G ↦ x ^ 2 = 1).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    congr 1; ext x
    rw [Set.mem_toFinset, Finset.mem_filter]
    simp [Monoid.mem_powSolSet_iff]
  have hsplit : (Finset.univ.filter fun x : G ↦ x ^ 2 = 1).card =
      (Finset.univ.filter fun x : G ↦ x ≠ 1 ∧ x ^ 2 = 1).card + 1 := by
    have heq : (Finset.univ.filter fun x : G ↦ x ^ 2 = 1) =
        insert (1 : G) (Finset.univ.filter fun x : G ↦ x ≠ 1 ∧ x ^ 2 = 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hx : x = 1 <;> simp [hx]
    rw [heq, Finset.card_insert_of_notMem (by simp)]
  rw [natCard_powSolSet_prime_eq 2] at h1
  omega

/-- $D_8$ has exactly $5$ elements of order $2$. -/
theorem exactOrderCount_two_dihedralFour :
    exactOrderCount 2 (DihedralGroup 4) = 5 := by
  rw [exactOrderCount_two_eq_filter_card]
  decide

/-- $Q_8$ has exactly $1$ element of order $2$. -/
theorem exactOrderCount_two_quaternionTwo :
    exactOrderCount 2 (QuaternionGroup 2) = 1 := by
  rw [exactOrderCount_two_eq_filter_card]
  decide

/-- $C_2^k$ has $2^k - 1$ elements of order $2$. -/
theorem exactOrderCount_two_elemAbelianTwo (k : ℕ) :
    exactOrderCount 2 (Fin k → Multiplicative (ZMod 2)) = 2 ^ k - 1 := by
  have hpow : Monoid.powSolSet 2 (Fin k → Multiplicative (ZMod 2)) = Set.univ := by
    ext x
    simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true]
    funext i
    exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul, CharTwo.two_eq_zero])
  have hcard : Nat.card (Monoid.powSolSet 2 (Fin k → Multiplicative (ZMod 2))) = 2 ^ k := by
    rw [hpow, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_pi,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    simp
  rw [natCard_powSolSet_prime_eq 2] at hcard
  omega

/-- Every element of a central product $G_1 \circ_\theta G_2$ has fourth power $1$ whenever both
factors do. -/
theorem centralProduct_pow_four_eq_one {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)
    (h1 : ∀ x : G₁, x ^ 4 = 1) (h2 : ∀ y : G₂, y ^ 4 = 1)
    (q : Group.CentralProduct hZ₁ hZ₂ θ) : q ^ 4 = 1 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective hZ₁ hZ₂ θ q
  rw [← map_pow]
  have hab : (a, b) ^ 4 = 1 := Prod.ext (h1 a) (h2 b)
  rw [hab, map_one]

/-- Every element of `D8Pow n` satisfies $x^4 = 1$. -/
theorem d8Pow_pow_four_eq_one (n : ℕ) : ∀ x : D8Pow n, x ^ 4 = 1 := by
  induction n with
  | zero =>
      change ∀ x : Unit, x ^ 4 = 1
      exact fun _ ↦ Subsingleton.elim _ _
  | succ m ih =>
      rcases m with _ | k
      · change ∀ x : DihedralGroup 4, x ^ 4 = 1
        decide
      · exact centralProduct_pow_four_eq_one
          (le_refl (Subgroup.center (DihedralGroup 4)))
          (le_refl (Subgroup.center (D8Pow (k + 1)))) _ (by decide) ih

/-- Every element of `D8PowQ8 n` satisfies $x^4 = 1$. -/
theorem d8PowQ8_pow_four_eq_one (n : ℕ) : ∀ x : D8PowQ8 n, x ^ 4 = 1 := by
  rcases n with _ | _ | k
  · change ∀ x : Unit, x ^ 4 = 1
    exact fun _ ↦ Subsingleton.elim _ _
  · change ∀ x : QuaternionGroup 2, x ^ 4 = 1
    decide
  · exact centralProduct_pow_four_eq_one _ _ _ (d8Pow_pow_four_eq_one _) (by decide)

/-- Every element of `D8PowC4 n` satisfies $x^4 = 1$. -/
theorem d8PowC4_pow_four_eq_one (n : ℕ) : ∀ x : D8PowC4 n, x ^ 4 = 1 := by
  rcases n with _ | k
  · change ∀ x : Multiplicative (ZMod 4), x ^ 4 = 1
    decide
  · exact centralProduct_pow_four_eq_one _ _ _ (d8Pow_pow_four_eq_one _) (by decide)

/-- Every element of `D8Pow n` has square in $Z(D_8^{\circ n})$. -/
theorem d8Pow_sq_mem_center {n : ℕ} (hn : 1 ≤ n) (x : D8Pow n) :
    x ^ 2 ∈ Subgroup.center (D8Pow n) := by
  obtain ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow hn)
  exact hP.pow_prime_mem_center hΦ hZ x

/-- Every element of `D8PowQ8 n` has square in $Z(D_8^{\circ (n-1)} \circ Q_8)$. -/
theorem d8PowQ8_sq_mem_center {n : ℕ} (hn : 1 ≤ n) (x : D8PowQ8 n) :
    x ^ 2 ∈ Subgroup.center (D8PowQ8 n) := by
  obtain ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8PowQ8 hn)
  exact hP.pow_prime_mem_center hΦ hZ x

/-- Every element of `D8PowC4 n` has square in $Z(D_8^{\circ n} \circ C_4)$. -/
theorem d8PowC4_sq_mem_center {n : ℕ} (hn : 1 ≤ n) (x : D8PowC4 n) :
    x ^ 2 ∈ Subgroup.center (D8PowC4 n) := by
  rcases n with _ | k
  · omega
  · have hZ₄ : Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≤
        Subgroup.center (Multiplicative (ZMod 4)) := by rw [Subgroup.center_eq_top]; exact le_top
    obtain ⟨⟨a, c⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective
      (le_refl (Subgroup.center (D8Pow (k + 1)))) hZ₄ (d8PowC4StepTheta k) x
    have hcomm := Group.CentralProduct.commute_inl_inr
      (le_refl (Subgroup.center (D8Pow (k + 1)))) hZ₄ (d8PowC4StepTheta k) a c
    have hmem :
        ((Group.CentralProduct.inl
            (le_refl (Subgroup.center (D8Pow (k + 1)))) hZ₄ (d8PowC4StepTheta k) a *
          Group.CentralProduct.inr
            (le_refl (Subgroup.center (D8Pow (k + 1)))) hZ₄ (d8PowC4StepTheta k) c) ^ 2) ∈
          Subgroup.center (Group.CentralProduct
            (le_refl (Subgroup.center (D8Pow (k + 1)))) hZ₄ (d8PowC4StepTheta k)) := by
      rw [hcomm.mul_pow 2, ← map_pow, ← map_pow]
      exact Subgroup.mul_mem _
        (inl_mem_center_of_mem_center _ _ _ (d8Pow_sq_mem_center (Nat.succ_pos k) a))
        (inr_mem_center_of_mem_center _ _ _ (by rw [Subgroup.center_eq_top]; trivial))
    rw [mkHom_eq_inl_mul_inr]
    exact hmem

private lemma orderOf_eq_four_of_pow_four_of_sq_ne_one {G : Type*} [Group G] (g : G)
    (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) : orderOf g = 4 := by
  have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf g
  · have hg1 : g = 1 := orderOf_eq_one_iff.mp h
    exact absurd (by simp [hg1]) h2
  · have hp := pow_orderOf_eq_one g
    rw [h] at hp
    exact absurd hp h2
  · have hdvd3 : 3 ∣ 4 := h ▸ hdvd
    exact absurd hdvd3 (by decide)
  · rfl

/-- Exponent $4$ for a finite group `G` satisfying `∀ x : G, x ^ 4 = 1` and admitting an element
of order $4$. -/
theorem exponent_eq_four_of_pow_four_of_exists_order_four {G : Type*} [Group G]
    (h4 : ∀ x : G, x ^ 4 = 1) {g : G} (hg : orderOf g = 4) :
    Monoid.exponent G = 4 := by
  refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one h4) ?_
  rw [← hg]
  exact Monoid.order_dvd_exponent g

/-- `D8Pow n` has exponent $4$ for all $n \ge 1$. -/
theorem exponent_d8Pow {n : ℕ} (hn : 1 ≤ n) : Monoid.exponent (D8Pow n) = 4 := by
  have hg4 : orderOf (DihedralGroup.r (1 : ZMod 4)) = 4 :=
    orderOf_eq_four_of_pow_four_of_sq_ne_one _ (by decide) (by decide)
  rcases n with _ | m
  · omega
  · rcases m with _ | k
    · exact exponent_eq_four_of_pow_four_of_exists_order_four (d8Pow_pow_four_eq_one 1)
        (g := DihedralGroup.r (1 : ZMod 4)) hg4
    · let θ := centerIsoOfPrimeOrder
          (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_dihedralGroup_four).2.2.2
          (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow (by omega : 1 ≤ k + 1))).2.2.2
      let inl := Group.CentralProduct.inl (le_refl (Subgroup.center (DihedralGroup 4)))
        (le_refl (Subgroup.center (D8Pow (k + 1)))) θ
      have hinj := Group.CentralProduct.inl_injective (le_refl (Subgroup.center (DihedralGroup 4)))
        (le_refl (Subgroup.center (D8Pow (k + 1)))) θ
      exact exponent_eq_four_of_pow_four_of_exists_order_four (d8Pow_pow_four_eq_one (k + 2))
        (g := inl (DihedralGroup.r (1 : ZMod 4)))
        ((orderOf_injective inl hinj _).trans hg4)

/-- `D8PowQ8 n` has exponent $4$ for all $n \ge 1$. -/
theorem exponent_d8PowQ8 {n : ℕ} (hn : 1 ≤ n) : Monoid.exponent (D8PowQ8 n) = 4 := by
  have hg4 : orderOf (QuaternionGroup.a (n := 2) (1 : ZMod 4)) = 4 :=
    orderOf_eq_four_of_pow_four_of_sq_ne_one _ (by decide) (by decide)
  rcases n with _ | _ | k
  · omega
  · exact exponent_eq_four_of_pow_four_of_exists_order_four (d8PowQ8_pow_four_eq_one 1)
      (g := QuaternionGroup.a (n := 2) (1 : ZMod 4)) hg4
  · let inr := Group.CentralProduct.inr (le_refl (Subgroup.center (D8Pow (k + 1))))
        (le_refl (Subgroup.center (QuaternionGroup 2))) (d8PowQ8StepTheta k)
    have hinj := Group.CentralProduct.inr_injective (le_refl (Subgroup.center (D8Pow (k + 1))))
      (le_refl (Subgroup.center (QuaternionGroup 2))) (d8PowQ8StepTheta k)
    exact exponent_eq_four_of_pow_four_of_exists_order_four (d8PowQ8_pow_four_eq_one (k + 2))
      (g := inr (QuaternionGroup.a (n := 2) (1 : ZMod 4)))
      ((orderOf_injective inr hinj _).trans hg4)

/-- `D8PowC4 n` has exponent $4$ for all $n \ge 1$. -/
theorem exponent_d8PowC4 {n : ℕ} (hn : 1 ≤ n) : Monoid.exponent (D8PowC4 n) = 4 := by
  have hg4 : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 :=
    orderOf_eq_four_of_pow_four_of_sq_ne_one _ (by decide) (by decide)
  rcases n with _ | k
  · omega
  · have hZ₄ : Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≤
        Subgroup.center (Multiplicative (ZMod 4)) := by rw [Subgroup.center_eq_top]; exact le_top
    let inr := Group.CentralProduct.inr (le_refl (Subgroup.center (D8Pow (k + 1)))) hZ₄
      (d8PowC4StepTheta k)
    have hinj := Group.CentralProduct.inr_injective (le_refl (Subgroup.center (D8Pow (k + 1)))) hZ₄
      (d8PowC4StepTheta k)
    exact exponent_eq_four_of_pow_four_of_exists_order_four (d8PowC4_pow_four_eq_one (k + 1))
      (g := inr (Multiplicative.ofAdd (1 : ZMod 4)))
      ((orderOf_injective inr hinj _).trans hg4)

/-- Taking a direct product with $C_2^k$ preserves exponent $4$. -/
theorem exponent_prod_elemAbelianTwo {G : Type*} [Group G]
    (hexp : Monoid.exponent G = 4) (k : ℕ) :
    Monoid.exponent (G × (Fin k → Multiplicative (ZMod 2))) = 4 := by
  have h4_2 : (4 : ZMod 2) = 0 := by decide
  have h4 : ∀ x : G × (Fin k → Multiplicative (ZMod 2)), x ^ 4 = 1 := by
    rintro ⟨g, v⟩
    refine Prod.ext ?_ ?_
    · rw [← hexp]; exact Monoid.pow_exponent_eq_one g
    · funext i
      exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul, h4_2])
  refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one h4) ?_
  rw [← hexp]
  exact Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦
    congrArg Prod.fst (Monoid.pow_exponent_eq_one (g, (1 : Fin k → Multiplicative (ZMod 2))))

end BaseCases

/-! ### 2. Lemma 2.4: Central-Product Involution Recurrence -/

section Lemma2_4

private def dihedralFourCosetRep : Fin 4 → DihedralGroup 4
  | 0 => 1
  | 1 => .r 1
  | 2 => .sr 0
  | 3 => .sr 1

private lemma dihedralFourCosetRep_sq_or :
    ∀ t : Fin 4,
      (t ≠ 1 ∧ dihedralFourCosetRep t ^ 2 = 1) ∨
        (t = 1 ∧ dihedralFourCosetRep t ^ 2 = .r 2) := by
  intro t
  fin_cases t <;> decide

private lemma dihedralFour_decomp_coset (x : DihedralGroup 4) :
    ∃ (t : Fin 4) (c : ZMod 2),
      x = dihedralFourCosetRep t * (DihedralGroup.r (2 : ZMod 4)) ^ c.val := by
  rcases x with i | i <;> fin_cases i
  · exact ⟨0, 0, by decide⟩
  · exact ⟨1, 0, by decide⟩
  · exact ⟨0, 1, by decide⟩
  · exact ⟨1, 1, by decide⟩
  · exact ⟨2, 0, by decide⟩
  · exact ⟨3, 0, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨3, 1, by decide⟩

private lemma dihedralFourCosetRep_div_mem_center_iff (t₁ t₂ : Fin 4) :
    (dihedralFourCosetRep t₂)⁻¹ * dihedralFourCosetRep t₁ ∈
      Subgroup.center (DihedralGroup 4) ↔ t₁ = t₂ := by
  rw [mem_center_dihedralFour_iff]
  fin_cases t₁ <;> fin_cases t₂ <;> decide

/-- Generalization of `Lemma 2.4` where $D_8$ is amalgamated with a central subgroup
$Z_H \le Z(H)$ of order $2$ containing all squares of $H$. -/
theorem lemma_2_4_of_subgroup_center {m : ℕ} (_hm : 3 ≤ m) {H : Type*} [Group H] [Finite H]
    (hcardH : Nat.card H = 2 ^ (m - 2)) {Z_H : Subgroup H} (hZ_H : Z_H ≤ Subgroup.center H)
    (hZH : Nat.card Z_H = 2) (_h4 : ∀ y : H, y ^ 4 = 1) (hsqZ : ∀ y : H, y ^ 2 ∈ Z_H)
    (θ : ↥(Subgroup.center (DihedralGroup 4)) ≃* Z_H) :
    exactOrderCount 2
        (Group.CentralProduct (le_refl (Subgroup.center (DihedralGroup 4))) hZ_H θ) =
      2 ^ (m - 2) + 2 * exactOrderCount 2 H + 1 := by
  classical
  let hZD := le_refl (Subgroup.center (DihedralGroup 4))
  let G := Group.CentralProduct hZD hZ_H θ
  let inl := Group.CentralProduct.inl hZD hZ_H θ
  let inr := Group.CentralProduct.inr hZD hZ_H θ
  have hr2_mem : (DihedralGroup.r (2 : ZMod 4)) ∈ Subgroup.center (DihedralGroup 4) :=
    (mem_center_dihedralFour_iff _).mpr (Or.inr rfl)
  let zH : H := (θ ⟨.r 2, hr2_mem⟩ : H)
  have hzH_mem : zH ∈ Z_H := (θ ⟨.r 2, hr2_mem⟩).2
  have hzH_ne : zH ≠ 1 := fun h1 ↦ by
    have hθ1 : θ ⟨.r 2, hr2_mem⟩ = 1 := Subtype.ext h1
    have hr2_1 : (⟨.r 2, hr2_mem⟩ : Subgroup.center (DihedralGroup 4)) = 1 :=
      θ.injective (hθ1.trans (map_one θ).symm)
    exact (by decide : (DihedralGroup.r (2 : ZMod 4)) ≠ 1) (congrArg Subtype.val hr2_1)
  have hzH_sq : zH ^ 2 = 1 := by
    have hsq : (θ ⟨.r 2, hr2_mem⟩) ^ 2 = 1 := by
      rw [← map_pow]
      have hr2_sq : (⟨.r 2, hr2_mem⟩ : Subgroup.center (DihedralGroup 4)) ^ 2 = 1 :=
        Subtype.ext (by change (DihedralGroup.r (2 : ZMod 4)) ^ 2 = 1; decide)
      rw [hr2_sq, map_one]
    exact congrArg Subtype.val hsq
  have hcenterH_or : ∀ w ∈ Z_H, w = 1 ∨ w = zH := by
    intro w hw
    by_contra hne
    push Not at hne
    let _ : Fintype H := Fintype.ofFinite H
    have hinj : Function.Injective ![(⟨1, one_mem _⟩ : Z_H),
        ⟨zH, hzH_mem⟩, ⟨w, hw⟩] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [Subtype.ext_iff, Ne.symm, hzH_ne.symm]
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hZH] at hle
    omega
  have hinl_r2 : inl (.r 2) = inr zH :=
    Group.CentralProduct.inl_coe_eq_inr_theta hZD hZ_H θ ⟨.r 2, hr2_mem⟩
  let φ : Fin 4 × H → G := fun p ↦ inl (dihedralFourCosetRep p.1) * inr p.2
  have hφ_bij : Function.Bijective φ := by
    let _ : Fintype H := Fintype.ofFinite H
    let _ : Fintype G := Fintype.ofFinite G
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨?_, ?_⟩
    · rintro ⟨t₁, y₁⟩ ⟨t₂, y₂⟩ heq
      dsimp only [φ] at heq
      have hdiv_eq :
          inl ((dihedralFourCosetRep t₂)⁻¹ * dihedralFourCosetRep t₁) = inr (y₂ * y₁⁻¹) := by
        calc inl ((dihedralFourCosetRep t₂)⁻¹ * dihedralFourCosetRep t₁)
            = (inl (dihedralFourCosetRep t₂))⁻¹ * inl (dihedralFourCosetRep t₁) := by
                rw [map_mul, map_inv]
          _ = (inl (dihedralFourCosetRep t₂))⁻¹ *
                ((inl (dihedralFourCosetRep t₁) * inr y₁) * (inr y₁)⁻¹) := by
                rw [mul_inv_cancel_right]
          _ = (inl (dihedralFourCosetRep t₂))⁻¹ *
                ((inl (dihedralFourCosetRep t₂) * inr y₂) * (inr y₁)⁻¹) := by rw [heq]
          _ = ((inl (dihedralFourCosetRep t₂))⁻¹ * inl (dihedralFourCosetRep t₂)) *
                (inr y₂ * (inr y₁)⁻¹) := by simp only [mul_assoc]
          _ = inr (y₂ * y₁⁻¹) := by rw [inv_mul_cancel, one_mul, map_mul, map_inv]
      have hmem_inf : inl ((dihedralFourCosetRep t₂)⁻¹ * dihedralFourCosetRep t₁) ∈
          inl.range ⊓ inr.range :=
        ⟨⟨_, rfl⟩, ⟨y₂ * y₁⁻¹, hdiv_eq.symm⟩⟩
      rw [Group.CentralProduct.inl_range_inf_inr_range] at hmem_inf
      obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := hmem_inf
      have ht_mem : (dihedralFourCosetRep t₂)⁻¹ * dihedralFourCosetRep t₁ ∈
          Subgroup.center (DihedralGroup 4) := by
        rw [← Group.CentralProduct.inl_injective hZD hZ_H θ hz₁_eq]; exact hz₁_mem
      have ht_eq : t₁ = t₂ := (dihedralFourCosetRep_div_mem_center_iff t₁ t₂).mp ht_mem
      subst ht_eq
      exact Prod.ext rfl (Group.CentralProduct.inr_injective hZD hZ_H θ (mul_left_cancel heq))
    · have hG_card : Nat.card G * 2 = 8 * Nat.card H := by
        have h := Group.CentralProduct.natCard_centralProduct_mul_natCard hZD hZ_H θ
        rw [(isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_dihedralGroup_four).2.2.2,
          DihedralGroup.nat_card] at h
        simpa [Nat.reduceMul] using h
      rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
      omega
  have hφ_sq : ∀ (t : Fin 4) (y : H),
      φ (t, y) ^ 2 =
        inr (y ^ 2 * (if t = 1 then zH else 1)) := fun t y ↦ by
    dsimp only [φ]
    rw [(Group.CentralProduct.commute_inl_inr hZD hZ_H θ _ y).mul_pow 2, ← map_pow, ← map_pow]
    rcases dihedralFourCosetRep_sq_or t with ⟨ht1, hsq1⟩ | ⟨rfl, hsq2⟩
    · change inl (dihedralFourCosetRep t ^ 2) * inr (y ^ 2) =
        inr (y ^ 2 * if t = 1 then zH else 1)
      simp only [hsq1, map_one, one_mul, ht1, ↓reduceIte, mul_one]
    · change inl (dihedralFourCosetRep 1 ^ 2) * inr (y ^ 2) =
        inr (y ^ 2 * if (1 : Fin 4) = 1 then zH else 1)
      simp only [hsq2, hinl_r2, ↓reduceIte, ← map_mul]
      congr 1
      exact (Subgroup.mem_center_iff.mp (hZ_H hzH_mem) _).symm
  have hφ_ne_one : ∀ (t : Fin 4) (y : H), φ (t, y) ≠ 1 ↔ ¬ (t = 0 ∧ y = 1) := fun t y ↦ by
    constructor
    · rintro hne ⟨rfl, rfl⟩
      apply hne
      simp [φ, dihedralFourCosetRep]
    · intro hnot h1
      have h0 := hφ_bij.1 (h1.trans (by simp [φ, dihedralFourCosetRep] :
        (1 : G) = φ (0, 1)))
      exact hnot ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  have hφ_sq_eq_one : ∀ (t : Fin 4) (y : H),
      φ (t, y) ^ 2 = 1 ↔
        (t ≠ 1 ∧ y ^ 2 = 1) ∨ (t = 1 ∧ y ^ 2 = zH) := fun t y ↦ by
    rw [hφ_sq]
    constructor
    · intro h1
      have hprod : y ^ 2 * (if t = 1 then zH else 1) = 1 :=
        Group.CentralProduct.inr_injective hZD hZ_H θ (h1.trans (map_one inr).symm)
      by_cases ht1 : t = 1
      · simp only [ht1, ↓reduceIte] at hprod
        refine Or.inr ⟨ht1, ?_⟩
        calc y ^ 2 = (y ^ 2 * zH) * zH := by rw [mul_assoc, ← sq, hzH_sq, mul_one]
          _ = zH := by rw [hprod, one_mul]
      · simp only [ht1, ↓reduceIte, mul_one] at hprod
        exact Or.inl ⟨ht1, hprod⟩
    · rintro (⟨ht1, hy2⟩ | ⟨rfl, hy2⟩)
      · simp only [ht1, ↓reduceIte, hy2, mul_one, map_one]
      · simp only [↓reduceIte, hy2, ← sq, hzH_sq, map_one]
  let _ : Fintype H := Fintype.ofFinite H
  let _ : DecidableEq H := Classical.decEq H
  let S_even : Finset (Fin 4 × H) :=
    ({0, 2, 3} : Finset (Fin 4)) ×ˢ (Finset.univ.filter fun y : H ↦ y ^ 2 = 1)
  let S_odd : Finset (Fin 4 × H) :=
    ({1} : Finset (Fin 4)) ×ˢ (Finset.univ.filter fun y : H ↦ y ^ 2 = zH)
  have hdisj : Disjoint S_even S_odd := by
    rw [Finset.disjoint_left]
    rintro ⟨t, y⟩ hp1 hp2
    simp only [S_even, S_odd, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at hp1 hp2
    omega
  have hfilter :
      (Finset.univ.filter fun p : Fin 4 × H ↦ φ p ^ 2 = 1) = S_even ∪ S_odd := by
    ext ⟨t, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      S_even, S_odd, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    rw [hφ_sq_eq_one]
    constructor
    · rintro (⟨ht1, hy2⟩ | ⟨rfl, hy2⟩)
      · refine Or.inl ⟨?_, hy2⟩
        fin_cases t <;> simp_all
      · exact Or.inr ⟨rfl, hy2⟩
    · rintro (⟨ht, hy2⟩ | ⟨rfl, hy2⟩)
      · refine Or.inl ⟨?_, hy2⟩
        rcases ht with rfl | rfl | rfl <;> decide
      · exact Or.inr ⟨rfl, hy2⟩
  have hpowSol_H : (Finset.univ.filter fun y : H ↦ y ^ 2 = 1).card =
      exactOrderCount 2 H + 1 := by
    have h1 : Nat.card (Monoid.powSolSet 2 H) =
        (Finset.univ.filter fun y : H ↦ y ^ 2 = 1).card := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
      congr 1; ext y
      rw [Set.mem_toFinset, Finset.mem_filter]
      simp [Monoid.mem_powSolSet_iff]
    rw [← h1, natCard_powSolSet_prime_eq 2]
  have hodd_card : (Finset.univ.filter fun y : H ↦ y ^ 2 = zH).card =
      2 ^ (m - 2) - (exactOrderCount 2 H + 1) := by
    have huniv : Finset.univ =
        (Finset.univ.filter fun y : H ↦ y ^ 2 = 1) ∪
          (Finset.univ.filter fun y : H ↦ y ^ 2 = zH) := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact hcenterH_or (y ^ 2) (hsqZ y)
    have hdisj_y : Disjoint (Finset.univ.filter fun y : H ↦ y ^ 2 = 1)
        (Finset.univ.filter fun y : H ↦ y ^ 2 = zH) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      exact hzH_ne (hy2.symm.trans hy1)
    have hsum := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj_y, Finset.card_univ, ← Nat.card_eq_fintype_card,
      hcardH, hpowSol_H] at hsum
    omega
  have hpowSol_G : Nat.card (Monoid.powSolSet 2 G) =
      (Finset.univ.filter fun p : Fin 4 × H ↦ φ p ^ 2 = 1).card := by
    let eSol : Monoid.powSolSet 2 G ≃ { p : Fin 4 × H // φ p ^ 2 = 1 } :=
      { toFun := fun g ↦ ⟨(Equiv.ofBijective φ hφ_bij).symm g.1, by
          have hg : φ ((Equiv.ofBijective φ hφ_bij).symm g.1) = g.1 :=
            (Equiv.ofBijective φ hφ_bij).apply_symm_apply g.1
          rw [hg]; exact g.2⟩
        invFun := fun p ↦ ⟨φ p.1, p.2⟩
        left_inv := fun g ↦ Subtype.ext ((Equiv.ofBijective φ hφ_bij).apply_symm_apply g.1)
        right_inv := fun p ↦ Subtype.ext ((Equiv.ofBijective φ hφ_bij).symm_apply_apply p.1) }
    rw [Nat.card_congr eSol, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hle_H : exactOrderCount 2 H + 1 ≤ 2 ^ (m - 2) := by
    rw [← hpowSol_H]
    exact (Finset.card_filter_le _ _).trans_eq
      (Finset.card_univ.trans (Nat.card_eq_fintype_card.symm.trans hcardH))
  have hG_eq := natCard_powSolSet_prime_eq 2 G
  rw [hpowSol_G, hfilter, Finset.card_union_of_disjoint hdisj, Finset.card_product,
    Finset.card_product, hpowSol_H, hodd_card] at hG_eq
  have h3 : ({0, 2, 3} : Finset (Fin 4)).card = 3 := by decide
  have h1 : ({1} : Finset (Fin 4)).card = 1 := by decide
  rw [h3, h1] at hG_eq
  change exactOrderCount 2 G = 2 ^ (m - 2) + 2 * exactOrderCount 2 H + 1
  omega

/-- $D_8 \circ C_4$ (`D8PowC4 1`) has exactly $7$ elements of order $2$. -/
theorem exactOrderCount_two_d8PowC4_one :
    exactOrderCount 2 (D8PowC4 1) = 7 := by
  have hC4_n2 : exactOrderCount 2 (Multiplicative (ZMod 4)) = 1 := by
    rw [exactOrderCount_two_eq_filter_card]
    decide
  have hZ₄ : Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≤
      Subgroup.center (Multiplicative (ZMod 4)) := by rw [Subgroup.center_eq_top]; exact le_top
  have hZH : Nat.card ↥(Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact natCard_zpowers_primeSq 2
  have hsqZ : ∀ y : Multiplicative (ZMod 4),
      y ^ 2 ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := by
    intro y
    refine ⟨((Multiplicative.toAdd y).val : ℤ), Multiplicative.toAdd.injective ?_⟩
    have hcoe : ((fun x : ℤ ↦ Multiplicative.ofAdd (2 : ZMod 4) ^ x)
        ((Multiplicative.toAdd y).val : ℤ)) =
      Multiplicative.ofAdd (2 : ZMod 4) ^ ((Multiplicative.toAdd y).val : ℤ) := rfl
    rw [hcoe, ← ofAdd_zsmul]
    simp [toAdd_pow, zsmul_eq_mul, nsmul_eq_mul, mul_comm]
  have hrec := lemma_2_4_of_subgroup_center (m := 4) (by omega)
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; norm_num)
    hZ₄ hZH (by intro y; revert y; decide) hsqZ (d8PowC4StepTheta 0)
  rw [hC4_n2] at hrec
  exact hrec.trans (by norm_num)

/-- **Lemma 2.4** (`main.tex` line 151): if $G_n \cong D_8 \circ G_{n-1}$ where $G_{n-1}$ has
order $2^{m-2}$ ($m \ge 3$), $|Z(G_{n-1})| = 2$, $y^4 = 1$, and $y^2 \in Z(G_{n-1})$ for all
$y \in G_{n-1}$, then $n_2(G_n) = 2^{m-2} + 2 n_2(G_{n-1}) + 1$. -/
theorem lemma_2_4 {m : ℕ} (hm : 3 ≤ m) {H : Type*} [Group H] [Finite H]
    (hcardH : Nat.card H = 2 ^ (m - 2)) (hZH : Nat.card ↥(Subgroup.center H) = 2)
    (h4 : ∀ y : H, y ^ 4 = 1) (hsqZ : ∀ y : H, y ^ 2 ∈ Subgroup.center H)
    (θ : ↥(Subgroup.center (DihedralGroup 4)) ≃* ↥(Subgroup.center H)) :
    exactOrderCount 2
        (Group.CentralProduct (le_refl (Subgroup.center (DihedralGroup 4)))
          (le_refl (Subgroup.center H)) θ) =
      2 ^ (m - 2) + 2 * exactOrderCount 2 H + 1 :=
  lemma_2_4_of_subgroup_center hm hcardH (le_refl (Subgroup.center H)) hZH h4 hsqZ θ

/-- Specialization of Lemma 2.4 to $D_8^{\circ n} = D_8 \circ D_8^{\circ (n-1)}$ ($n \ge 2$). -/
theorem lemma_2_4_d8Pow {n : ℕ} (hn : 2 ≤ n) :
    exactOrderCount 2 (D8Pow n) =
      2 ^ (2 * n - 1) + 2 * exactOrderCount 2 (D8Pow (n - 1)) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 ≤ k + 1 := by omega
  rw [show 2 + k = (k + 1) + 1 by omega,
    exactOrderCount_congr 2 (d8PowSuccStep k),
    show k + 1 + 1 - 1 = k + 1 by omega,
    show 2 * (k + 1 + 1) - 1 = 2 * (k + 1) + 1 by omega]
  exact lemma_2_4 (m := 2 * (k + 1) + 3) (by omega)
    (by rw [show 2 * (k + 1) + 3 - 2 = 2 * (k + 1) + 1 by omega]; exact natCard_d8Pow h1)
    (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow h1)).2.2.2
    (d8Pow_pow_four_eq_one (k + 1)) (d8Pow_sq_mem_center h1) _

/-- Specialization of Lemma 2.4 to $D_8^{\circ (n-1)} \circ Q_8 \simeq_*
$D_8 \circ (D_8^{\circ (n-2)} \circ Q_8)$ ($n \ge 2$). -/
theorem lemma_2_4_d8PowQ8 {n : ℕ} (hn : 2 ≤ n) :
    exactOrderCount 2 (D8PowQ8 n) =
      2 ^ (2 * n - 1) + 2 * exactOrderCount 2 (D8PowQ8 (n - 1)) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 ≤ k + 1 := by omega
  rw [show 2 + k = (k + 1) + 1 by omega,
    exactOrderCount_congr 2 (d8PowQ8SuccMulEquiv h1),
    show k + 1 + 1 - 1 = k + 1 by omega,
    show 2 * (k + 1 + 1) - 1 = 2 * (k + 1) + 1 by omega]
  exact lemma_2_4 (m := 2 * (k + 1) + 3) (by omega)
    (by rw [show 2 * (k + 1) + 3 - 2 = 2 * (k + 1) + 1 by omega]; exact natCard_d8PowQ8 h1)
    (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8PowQ8 h1)).2.2.2
    (d8PowQ8_pow_four_eq_one (k + 1)) (d8PowQ8_sq_mem_center h1) _

private lemma d8PowC4_sq_mem_commutator {k : ℕ} (y : D8PowC4 (k + 1)) :
    y ^ 2 ∈ commutator (D8PowC4 (k + 1)) := by
  have h1 : 1 ≤ k + 1 := by omega
  have hZ₄ : Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≤
      Subgroup.center (Multiplicative (ZMod 4)) := by rw [Subgroup.center_eq_top]; exact le_top
  have hcomm_eq := (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow h1)).2.2.1
  have hDm1 := (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow h1)).2.2.2
  have hR : (Subgroup.center (D8Pow (k + 1))).map
      (Group.CentralProduct.inl (le_refl _) hZ₄ (d8PowC4StepTheta k)) =
      commutator (D8PowC4 (k + 1)) := by
    refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
    · conv_lhs => arg 2; rw [← hcomm_eq]
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    · exact (Nat.card_congr (Subgroup.equivMapOfInjective _ _
        (Group.CentralProduct.inl_injective _ _ (d8PowC4StepTheta k))).symm.toEquiv).trans <|
        hDm1.trans (natCard_commutator_d8PowC4 h1).symm
  rw [← hR]
  obtain ⟨⟨a, c⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective
    (le_refl (Subgroup.center (D8Pow (k + 1)))) hZ₄ (d8PowC4StepTheta k) y
  have hc2 : c ^ 2 ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := by
    refine ⟨((Multiplicative.toAdd c).val : ℤ), Multiplicative.toAdd.injective ?_⟩
    have hcoe : ((fun x : ℤ ↦ Multiplicative.ofAdd (2 : ZMod 4) ^ x)
        ((Multiplicative.toAdd c).val : ℤ)) =
      Multiplicative.ofAdd (2 : ZMod 4) ^ ((Multiplicative.toAdd c).val : ℤ) := rfl
    rw [hcoe, ← ofAdd_zsmul]
    simp [toAdd_pow, zsmul_eq_mul, nsmul_eq_mul, mul_comm]
  let z₁ : Subgroup.center (D8Pow (k + 1)) := ⟨a ^ 2, d8Pow_sq_mem_center h1 a⟩
  let z₂ : Subgroup.center (D8Pow (k + 1)) := (d8PowC4StepTheta k).symm ⟨c ^ 2, hc2⟩
  have hmem :
      ((Group.CentralProduct.inl
          (le_refl (Subgroup.center (D8Pow (k + 1)))) hZ₄ (d8PowC4StepTheta k) a *
        Group.CentralProduct.inr
          (le_refl (Subgroup.center (D8Pow (k + 1)))) hZ₄ (d8PowC4StepTheta k) c) ^ 2) ∈
        (Subgroup.center (D8Pow (k + 1))).map
          (Group.CentralProduct.inl (le_refl _) hZ₄ (d8PowC4StepTheta k)) := by
    rw [(Group.CentralProduct.commute_inl_inr _ hZ₄ (d8PowC4StepTheta k) a c).mul_pow 2,
      ← map_pow, ← map_pow]
    refine ⟨(z₁ * z₂).1, (z₁ * z₂).2, ?_⟩
    rw [Subgroup.coe_mul, map_mul]
    congr 1
    exact (Group.CentralProduct.inl_coe_eq_inr_theta _ hZ₄ (d8PowC4StepTheta k) z₂).trans (by
      dsimp only [z₂]; simp)
  rw [mkHom_eq_inl_mul_inr]
  exact hmem

/-- Specialization of Lemma 2.4 to $D_8^{\circ n} \circ C_4 \simeq_*
$D_8 \circ (D_8^{\circ (n-1)} \circ C_4)$ ($n \ge 2$). -/
theorem lemma_2_4_d8PowC4 {n : ℕ} (hn : 2 ≤ n) :
    exactOrderCount 2 (D8PowC4 n) =
      2 ^ (2 * n) + 2 * exactOrderCount 2 (D8PowC4 (n - 1)) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 ≤ k + 1 := by omega
  rw [show 2 + k = (k + 1) + 1 by omega,
    exactOrderCount_congr 2 (d8PowC4SuccMulEquiv h1),
    show k + 1 + 1 - 1 = k + 1 by omega,
    show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega]
  exact lemma_2_4_of_subgroup_center (m := 2 * (k + 1) + 4) (by omega)
    (by rw [show 2 * (k + 1) + 4 - 2 = 2 * (k + 1) + 2 by omega]; exact natCard_d8PowC4 h1)
    (commutator_le_center_d8PowC4 h1) (natCard_commutator_d8PowC4 h1)
    (d8PowC4_pow_four_eq_one (k + 1)) d8PowC4_sq_mem_commutator _

end Lemma2_4

/-! ### 3. Theorem 2.5: Exact Element Orders and $\psi(G)$ for $p = 2$ -/

section Theorem2_5

/-- Inductive relation `(1)` (`main.tex` line 169): for any sequence of finite groups $G_n$ with
$n_2(G_n) = 2^{m(n) - 2} + 2 n_2(G_{n-1}) + 1$ and $m(n) = d + 2n$ ($d \in \{1, 2\}$),
$n_2(G_n) = 2^{m(n) - n} (2^{n-1} - 1) + 2^{n-1} n_2(G_1) + 2^{n-1} - 1$ for all $n \ge 2$. -/
theorem inductive_involution_formula {d : ℕ} {c : ℕ → ℕ}
    (hrec : ∀ n ≥ 2, c n = 2 ^ (d + 2 * n - 2) + 2 * c (n - 1) + 1) :
    ∀ n ≥ 2, c n = 2 ^ (d + n) * (2 ^ (n - 1) - 1) + 2 ^ (n - 1) * c 1 + 2 ^ (n - 1) - 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [hrec 2 (le_refl 2)]
    simp
  | succ k hk ih =>
    have hk1 : 1 ≤ k := by omega
    have hk2 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    have hpow_split : 2 ^ (d + 2 * (k + 1) - 2) = 2 ^ (d + k + 1) * 2 ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have h2dk : 2 * 2 ^ (d + k) = 2 ^ (d + k + 1) := by
      conv_rhs => rw [pow_succ']
    rw [hrec (k + 1) (by omega), Nat.add_sub_cancel, ih]
    have hge : 1 ≤ 2 ^ (d + k) * (2 ^ (k - 1) - 1) + 2 ^ (k - 1) * c 1 + 2 ^ (k - 1) := by
      omega
    calc 2 ^ (d + 2 * (k + 1) - 2) +
            2 * (2 ^ (d + k) * (2 ^ (k - 1) - 1) + 2 ^ (k - 1) * c 1 + 2 ^ (k - 1) - 1) + 1
        = 2 ^ (d + k + 1) * 2 ^ (k - 1) +
            (2 * (2 ^ (d + k) * (2 ^ (k - 1) - 1) + 2 ^ (k - 1) * c 1 + 2 ^ (k - 1)) - 2) + 1 := by
            rw [hpow_split, Nat.mul_sub, Nat.mul_one]
      _ = 2 ^ (d + k + 1) * 2 ^ (k - 1) +
            2 * (2 ^ (d + k) * (2 ^ (k - 1) - 1)) + 2 * (2 ^ (k - 1) * c 1) +
            2 * 2 ^ (k - 1) - 1 := by omega
      _ = 2 ^ (d + k + 1) * 2 ^ (k - 1) +
            2 ^ (d + k + 1) * (2 ^ (k - 1) - 1) + 2 ^ k * c 1 + 2 ^ k - 1 := by
            rw [← mul_assoc 2 (2 ^ (d + k)), h2dk, ← mul_assoc 2 (2 ^ (k - 1)), h2k]
      _ = 2 ^ (d + k + 1) * (2 ^ (k - 1) + (2 ^ (k - 1) - 1)) + 2 ^ k * c 1 + 2 ^ k - 1 := by
            rw [← Nat.mul_add]
      _ = 2 ^ (d + (k + 1)) * (2 ^ (k + 1 - 1) - 1) + 2 ^ (k + 1 - 1) * c 1 +
            2 ^ (k + 1 - 1) - 1 := by
            rw [Nat.add_sub_cancel, show d + (k + 1) = d + k + 1 by omega,
              show 2 ^ (k - 1) + (2 ^ (k - 1) - 1) = 2 ^ k - 1 by omega]

private lemma exactOrderCount_two_d8Pow_one : exactOrderCount 2 (D8Pow 1) = 5 :=
  exactOrderCount_two_dihedralFour

private lemma exactOrderCount_two_d8PowQ8_one : exactOrderCount 2 (D8PowQ8 1) = 1 :=
  exactOrderCount_two_quaternionTwo

private lemma theorem_2_5_i_n2 {n : ℕ} (hn : 1 ≤ n) :
    exactOrderCount 2 (D8Pow n) = 4 ^ n + 2 ^ n - 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [exactOrderCount_two_d8Pow_one]; norm_num
  · have hform := inductive_involution_formula (d := 1)
      (fun m hm ↦ by
        rw [show 1 + 2 * m - 2 = 2 * m - 1 by omega]
        exact lemma_2_4_d8Pow hm) n hn2
    rw [exactOrderCount_two_d8Pow_one] at hform
    have h4n : 4 ^ n = 2 ^ (1 + n) * 2 ^ (n - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
    have h2n : 2 ^ (1 + n) = 2 * 2 ^ n := by rw [add_comm, pow_succ']
    have h2n1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have h1le : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
    have hsub_mul : 2 ^ (1 + n) * (2 ^ (n - 1) - 1) = 4 ^ n - 2 * 2 ^ n := by
      rw [Nat.mul_sub, Nat.mul_one, ← h4n, h2n]
    have h2le : 2 * 2 ^ n ≤ 4 ^ n := by
      rw [← h2n, h4n]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ (1 + n)) h1le
    rw [hform, hsub_mul, h2n1] at *
    omega

private lemma theorem_2_5_ii_n2 {n : ℕ} (hn : 1 ≤ n) :
    exactOrderCount 2 (D8PowQ8 n) = 4 ^ n - 2 ^ n - 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [exactOrderCount_two_d8PowQ8_one]; norm_num
  · have hform := inductive_involution_formula (d := 1)
      (fun m hm ↦ by
        rw [show 1 + 2 * m - 2 = 2 * m - 1 by omega]
        exact lemma_2_4_d8PowQ8 hm) n hn2
    rw [exactOrderCount_two_d8PowQ8_one] at hform
    have h4n : 4 ^ n = 2 ^ (1 + n) * 2 ^ (n - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
    have h2n : 2 ^ (1 + n) = 2 * 2 ^ n := by rw [add_comm, pow_succ']
    have h2n1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have h1le : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
    have hsub_mul : 2 ^ (1 + n) * (2 ^ (n - 1) - 1) = 4 ^ n - 2 * 2 ^ n := by
      rw [Nat.mul_sub, Nat.mul_one, ← h4n, h2n]
    have h2le : 2 * 2 ^ n ≤ 4 ^ n := by
      rw [← h2n, h4n]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ (1 + n)) h1le
    rw [hform, hsub_mul, h2n1] at *
    omega

private lemma theorem_2_5_iii_n2 {n : ℕ} (hn : 1 ≤ n) :
    exactOrderCount 2 (D8PowC4 n) = 2 ^ (2 * n + 1) - 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [exactOrderCount_two_d8PowC4_one]; norm_num
  · have hform := inductive_involution_formula (d := 2)
      (fun m hm ↦ by
        rw [show 2 + 2 * m - 2 = 2 * m by omega]
        exact lemma_2_4_d8PowC4 hm) n hn2
    rw [exactOrderCount_two_d8PowC4_one] at hform
    have h2n1 : 2 ^ (2 * n + 1) = 2 ^ (2 + n) * 2 ^ (n - 1) := by
      rw [← pow_add]; congr 1; omega
    have h2n2 : 2 ^ (2 + n) = 8 * 2 ^ (n - 1) := by
      rw [show 2 + n = 3 + (n - 1) by omega, pow_add]; norm_num
    have h1le : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
    have hge8 : 8 * 2 ^ (n - 1) ≤ 8 * 2 ^ (n - 1) * 2 ^ (n - 1) :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hlin : 2 ^ (2 + n) * (2 ^ (n - 1) - 1) + 2 ^ (n - 1) * 7 + 2 ^ (n - 1) =
        2 ^ (2 + n) * 2 ^ (n - 1) := by
      rw [Nat.mul_sub, Nat.mul_one, h2n2]; omega
    rw [hform, hlin, ← h2n1]

private lemma finish_two_group_formulas {m A : ℕ} {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 2 ^ m) (hexp : Monoid.exponent G = 4)
    (hn2 : exactOrderCount 2 G = A) :
    exactOrderCount 4 G = 2 ^ m - 1 - A ∧
      sumElementOrders G = 1 + 2 * A + 4 * (2 ^ m - 1 - A) := by
  have h := exactOrderCount_and_sumElementOrders_of_exponent_eq_prime_sq (p := 2) hexp
  norm_num at h
  rw [hcard, hn2] at h
  exact ⟨h.1, h.1 ▸ h.2⟩

/-- **Theorem 2.5 (i)** (`main.tex` line 157): for $G = D_8^{\circ n}$ ($n \ge 1$),
$n_2(G) = 4^n + 2^n - 1$, $n_4(G) = 4^n - 2^n$, and $\psi(G) = 6 \cdot 2^{2n} - 2 \cdot 2^n - 1$. -/
theorem theorem_2_5_i {n : ℕ} (hn : 1 ≤ n) :
    exactOrderCount 2 (D8Pow n) = 4 ^ n + 2 ^ n - 1 ∧
      exactOrderCount 4 (D8Pow n) = 4 ^ n - 2 ^ n ∧
      sumElementOrders (D8Pow n) = 6 * 2 ^ (2 * n) - 2 * 2 ^ n - 1 := by
  have hn2 := theorem_2_5_i_n2 hn
  have h4n : 4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h2pow : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ', h4n]
  have hle : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  obtain ⟨hn4, hpsi⟩ := finish_two_group_formulas (natCard_d8Pow hn) (exponent_d8Pow hn) hn2
  refine ⟨hn2, ?_, ?_⟩ <;> omega

/-- **Theorem 2.5 (ii)** (`main.tex` line 158): for $G = D_8^{\circ (n-1)} \circ Q_8$ ($n \ge 1$),
$n_2(G) = 4^n - 2^n - 1$, $n_4(G) = 4^n + 2^n$, and $\psi(G) = 6 \cdot 2^{2n} + 2 \cdot 2^n - 1$. -/
theorem theorem_2_5_ii {n : ℕ} (hn : 1 ≤ n) :
    exactOrderCount 2 (D8PowQ8 n) = 4 ^ n - 2 ^ n - 1 ∧
      exactOrderCount 4 (D8PowQ8 n) = 4 ^ n + 2 ^ n ∧
      sumElementOrders (D8PowQ8 n) = 6 * 2 ^ (2 * n) + 2 * 2 ^ n - 1 := by
  have hn2 := theorem_2_5_ii_n2 hn
  have h4n : 4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h2pow : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ', h4n]
  have h2_le : 2 * 2 ^ n ≤ 4 ^ n := by
    rw [h4n, ← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  obtain ⟨hn4, hpsi⟩ := finish_two_group_formulas (natCard_d8PowQ8 hn) (exponent_d8PowQ8 hn) hn2
  refine ⟨hn2, ?_, ?_⟩ <;> omega

/-- **Theorem 2.5 (iii)** (`main.tex` line 159): for $G = D_8^{\circ n} \circ C_4$ ($n \ge 1$),
$n_2(G) = 2^{2n+1} - 1$, $n_4(G) = 2^{2n+1}$, and $\psi(G) = 12 \cdot 2^{2n} - 1$. -/
theorem theorem_2_5_iii {n : ℕ} (hn : 1 ≤ n) :
    exactOrderCount 2 (D8PowC4 n) = 2 ^ (2 * n + 1) - 1 ∧
      exactOrderCount 4 (D8PowC4 n) = 2 ^ (2 * n + 1) ∧
      sumElementOrders (D8PowC4 n) = 12 * 2 ^ (2 * n) - 1 := by
  have hn2 := theorem_2_5_iii_n2 hn
  have h2pow : 2 ^ (2 * n + 2) = 2 * 2 ^ (2 * n + 1) := by rw [pow_succ']
  have h2n1 : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by rw [pow_succ']
  have h1 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by decide)
  obtain ⟨hn4, hpsi⟩ := finish_two_group_formulas (natCard_d8PowC4 hn) (exponent_d8PowC4 hn) hn2
  refine ⟨hn2, ?_, ?_⟩ <;> omega

/-- **Theorem 2.5 (iv)** (`main.tex` line 160): for $G = D_8^{\circ n} \times C_2^k$
($n \ge 1, k \ge 0$), $n_2(G) = 2^{2n+k} + 2^{n+k} - 1$, $n_4(G) = 2^{2n+k} - 2^{n+k}$, and
$\psi(G) = 6 \cdot 2^{2n+k} - 2 \cdot 2^{n+k} - 1$. -/
theorem theorem_2_5_iv {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    exactOrderCount 2 (D8Pow n × (Fin k → Multiplicative (ZMod 2))) =
        2 ^ (2 * n + k) + 2 ^ (n + k) - 1 ∧
      exactOrderCount 4 (D8Pow n × (Fin k → Multiplicative (ZMod 2))) =
        2 ^ (2 * n + k) - 2 ^ (n + k) ∧
      sumElementOrders (D8Pow n × (Fin k → Multiplicative (ZMod 2))) =
        6 * 2 ^ (2 * n + k) - 2 * 2 ^ (n + k) - 1 := by
  have h4n : 4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h1_4n : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by decide)
  have h1_2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have hsub1 : 4 ^ n + 2 ^ n - 1 + 1 = 4 ^ n + 2 ^ n :=
    Nat.sub_add_cancel (Nat.le_add_right_of_le h1_4n)
  have hn2 : exactOrderCount 2 (D8Pow n × (Fin k → Multiplicative (ZMod 2))) =
      2 ^ (2 * n + k) + 2 ^ (n + k) - 1 := by
    rw [proposition_2_3_prod (p := 2), theorem_2_5_i_n2 hn, exactOrderCount_two_elemAbelianTwo k,
      hsub1, Nat.sub_add_cancel h1_2k, Nat.add_mul, h4n, ← pow_add, ← pow_add]
  have hcard : Nat.card (D8Pow n × (Fin k → Multiplicative (ZMod 2))) = 2 ^ (2 * n + k + 1) := by
    rw [Nat.card_prod, natCard_d8Pow hn, Nat.card_pi]
    simp [← pow_add]; ring_nf
  have h2pow : 2 ^ (2 * n + k + 1) = 2 * 2 ^ (2 * n + k) := by rw [pow_succ']
  have hle : 2 ^ (n + k) ≤ 2 ^ (2 * n + k) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 1 ≤ 2 ^ (n + k) := Nat.one_le_pow _ _ (by decide)
  obtain ⟨hn4, hpsi⟩ := finish_two_group_formulas hcard
    (exponent_prod_elemAbelianTwo (exponent_d8Pow hn) k) hn2
  refine ⟨hn2, ?_, ?_⟩ <;> omega

/-- **Theorem 2.5 (v)** (`main.tex` line 161): for $G = (D_8^{\circ (n-1)} \circ Q_8) \times C_2^k$
($n \ge 1, k \ge 0$), $n_2(G) = 2^{2n+k} - 2^{n+k} - 1$, $n_4(G) = 2^{2n+k} + 2^{n+k}$, and
$\psi(G) = 6 \cdot 2^{2n+k} + 2 \cdot 2^{n+k} - 1$. -/
theorem theorem_2_5_v {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    exactOrderCount 2 (D8PowQ8 n × (Fin k → Multiplicative (ZMod 2))) =
        2 ^ (2 * n + k) - 2 ^ (n + k) - 1 ∧
      exactOrderCount 4 (D8PowQ8 n × (Fin k → Multiplicative (ZMod 2))) =
        2 ^ (2 * n + k) + 2 ^ (n + k) ∧
      sumElementOrders (D8PowQ8 n × (Fin k → Multiplicative (ZMod 2))) =
        6 * 2 ^ (2 * n + k) + 2 * 2 ^ (n + k) - 1 := by
  have h4n : 4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h2_le_n : 2 * 2 ^ n ≤ 4 ^ n := by
    rw [h4n, ← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1_2n : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  have h1_2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have hsub1 : 4 ^ n - 2 ^ n - 1 + 1 = 4 ^ n - 2 ^ n := by omega
  have hn2 : exactOrderCount 2 (D8PowQ8 n × (Fin k → Multiplicative (ZMod 2))) =
      2 ^ (2 * n + k) - 2 ^ (n + k) - 1 := by
    rw [proposition_2_3_prod (p := 2), theorem_2_5_ii_n2 hn, exactOrderCount_two_elemAbelianTwo k,
      hsub1, Nat.sub_add_cancel h1_2k, Nat.sub_mul, h4n, ← pow_add, ← pow_add]
  have hcard : Nat.card (D8PowQ8 n × (Fin k → Multiplicative (ZMod 2))) = 2 ^ (2 * n + k + 1) := by
    rw [Nat.card_prod, natCard_d8PowQ8 hn, Nat.card_pi]
    simp [← pow_add]; ring_nf
  have h2pow : 2 ^ (2 * n + k + 1) = 2 * 2 ^ (2 * n + k) := by rw [pow_succ']
  have h2_le : 2 * 2 ^ (n + k) ≤ 2 ^ (2 * n + k) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 1 ≤ 2 ^ (n + k) := Nat.one_le_pow _ _ (by decide)
  obtain ⟨hn4, hpsi⟩ := finish_two_group_formulas hcard
    (exponent_prod_elemAbelianTwo (exponent_d8PowQ8 hn) k) hn2
  refine ⟨hn2, ?_, ?_⟩ <;> omega

/-- **Theorem 2.5 (vi)** (`main.tex` line 162): for $G = (D_8^{\circ n} \circ C_4) \times C_2^k$
($n \ge 1, k \ge 0$), $n_2(G) = 2^{2n+k+1} - 1$, $n_4(G) = 2^{2n+k+1}$, and
$\psi(G) = 12 \cdot 2^{2n+k} - 1$. -/
theorem theorem_2_5_vi {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    exactOrderCount 2 (D8PowC4 n × (Fin k → Multiplicative (ZMod 2))) =
        2 ^ (2 * n + k + 1) - 1 ∧
      exactOrderCount 4 (D8PowC4 n × (Fin k → Multiplicative (ZMod 2))) =
        2 ^ (2 * n + k + 1) ∧
      sumElementOrders (D8PowC4 n × (Fin k → Multiplicative (ZMod 2))) =
        12 * 2 ^ (2 * n + k) - 1 := by
  have h1_base : 1 ≤ 2 ^ (2 * n + 1) := Nat.one_le_pow _ _ (by decide)
  have h1_2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have hn2 : exactOrderCount 2 (D8PowC4 n × (Fin k → Multiplicative (ZMod 2))) =
      2 ^ (2 * n + k + 1) - 1 := by
    rw [proposition_2_3_prod (p := 2), theorem_2_5_iii_n2 hn, exactOrderCount_two_elemAbelianTwo k,
      Nat.sub_add_cancel h1_base, Nat.sub_add_cancel h1_2k, ← pow_add]
    congr 2; omega
  have hcard : Nat.card (D8PowC4 n × (Fin k → Multiplicative (ZMod 2))) = 2 ^ (2 * n + k + 2) := by
    rw [Nat.card_prod, natCard_d8PowC4 hn, Nat.card_pi]
    simp [← pow_add]; ring_nf
  have h2pow : 2 ^ (2 * n + k + 2) = 2 * 2 ^ (2 * n + k + 1) := by rw [pow_succ']
  have h2n1 : 2 ^ (2 * n + k + 1) = 2 * 2 ^ (2 * n + k) := by rw [pow_succ']
  have h1 : 1 ≤ 2 ^ (2 * n + k) := Nat.one_le_pow _ _ (by decide)
  obtain ⟨hn4, hpsi⟩ := finish_two_group_formulas hcard
    (exponent_prod_elemAbelianTwo (exponent_d8PowC4 hn) k) hn2
  refine ⟨hn2, ?_, ?_⟩ <;> omega

end Theorem2_5

/-! ### 4. Section 2 Remark: $|\Omega_{\{1\}}(D_8 \circ C_4)| = 8$ vs
$|\Omega_1(D_8 \circ C_4)| = 16$ -/

section OmegaRemark

/-- For $G = D_8 \circ C_4$ (`D8PowC4 1`), $|\Omega_{\{1\}}(G)| = 8$ (`main.tex` line 212). -/
theorem natCard_omegaSet_one_d8PowC4_one :
    Nat.card (omegaSet 2 1 (D8PowC4 1)) = 8 := by
  rw [omegaSet_def, pow_one, natCard_powSolSet_prime_eq 2, exactOrderCount_two_d8PowC4_one]

/-- For $G = D_8 \circ C_4$ (`D8PowC4 1`), $|\Omega_1(G)| = 16$ (`main.tex` line 212). -/
theorem natCard_omegaSubgroup_one_d8PowC4_one :
    Nat.card ↥(omegaSubgroup 2 1 (D8PowC4 1)) = 16 := by
  have hZ₄ : Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≤
      Subgroup.center (Multiplicative (ZMod 4)) := by rw [Subgroup.center_eq_top]; exact le_top
  let θ := d8PowC4StepTheta 0
  let G := Group.CentralProduct (le_refl (Subgroup.center (D8Pow 1))) hZ₄ θ
  let inl := Group.CentralProduct.inl (le_refl (Subgroup.center (D8Pow 1))) hZ₄ θ
  let inr := Group.CentralProduct.inr (le_refl (Subgroup.center (D8Pow 1))) hZ₄ θ
  change Nat.card ↥(omegaSubgroup 2 1 G) = 16
  have htop : omegaSubgroup 2 1 G = ⊤ := by
    rw [omegaSubgroup_def, Subgroup.ohm_def, eq_top_iff]
    intro x _
    obtain ⟨⟨a, c⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective
      (le_refl (Subgroup.center (D8Pow 1))) hZ₄ θ x
    let r (i : ZMod 4) : D8Pow 1 := DihedralGroup.r i
    let sr (i : ZMod 4) : D8Pow 1 := DihedralGroup.sr i
    have hr2_mem : r 2 ∈ Subgroup.center (D8Pow 1) :=
      (mem_center_dihedralFour_iff (r 2)).mpr (Or.inr rfl)
    have hθ_r2 : (θ ⟨r 2, hr2_mem⟩ : Multiplicative (ZMod 4)) =
        Multiplicative.ofAdd (2 : ZMod 4) := by
      have hne1 : θ ⟨r 2, hr2_mem⟩ ≠ 1 := fun h1 ↦
        (by decide : (DihedralGroup.r (2 : ZMod 4)) ≠ 1)
          (congrArg Subtype.val (θ.injective (h1.trans (map_one θ).symm)))
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (θ ⟨r 2, hr2_mem⟩).2
      have hjeq : (θ ⟨r 2, hr2_mem⟩ : Multiplicative (ZMod 4)) =
          Multiplicative.ofAdd (2 : ZMod 4) ^ j := hj.symm
      have hj_odd : j % 2 ≠ 0 := fun hev ↦ hne1 <| Subtype.ext <| by
        obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero hev
        have hsq : (Multiplicative.ofAdd (2 : ZMod 4)) ^ (2 : ℤ) = 1 := by decide
        rw [hjeq, zpow_mul, hsq, one_zpow]
        rfl
      obtain ⟨q, hq⟩ : ∃ q : ℤ, j = 2 * q + 1 := ⟨j / 2, by omega⟩
      rw [hjeq, hq, zpow_add, zpow_mul, zpow_one]
      have hsq : (Multiplicative.ofAdd (2 : ZMod 4)) ^ (2 : ℤ) = 1 := by decide
      rw [hsq, one_zpow, one_mul]
    have hinl_r2 : inl (r 2) = inr (Multiplicative.ofAdd (2 : ZMod 4)) :=
      (Group.CentralProduct.inl_coe_eq_inr_theta _ hZ₄ θ ⟨r 2, hr2_mem⟩).trans
        (congrArg inr hθ_r2)
    have hsr0_sq : sr 0 ^ 2 = 1 := by
      change (DihedralGroup.sr (0 : ZMod 4)) ^ 2 = (1 : DihedralGroup 4); decide
    have hsr1_sq : sr 1 ^ 2 = 1 := by
      change (DihedralGroup.sr (1 : ZMod 4)) ^ 2 = (1 : DihedralGroup 4); decide
    have hr1_sq : r 1 ^ 2 = r 2 := by
      change (DihedralGroup.r (1 : ZMod 4)) ^ 2 = .r 2; decide
    have hr1_cube : r 1 ^ 3 = r 3 := by
      change (DihedralGroup.r (1 : ZMod 4)) ^ 3 = .r 3; decide
    have hsr_mul : sr 0 * sr 1 = r 1 := by
      change DihedralGroup.sr (0 : ZMod 4) * .sr 1 = .r 1; decide
    have hsr0_r2 : sr 0 * r 2 = sr 2 := by
      change DihedralGroup.sr (0 : ZMod 4) * .r 2 = .sr 2; decide
    have hsr0_r3 : sr 0 * r 3 = sr 3 := by
      change DihedralGroup.sr (0 : ZMod 4) * .r 3 = .sr 3; decide
    let g_sr : G := inl (sr 0)
    let g_sr1 : G := inl (sr 1)
    let g_diag : G := inl (r 1) * inr (Multiplicative.ofAdd (1 : ZMod 4))
    let S := Subgroup.closure (Monoid.powSolSet (2 ^ 1) G)
    have hg_sr : g_sr ∈ S :=
      Subgroup.subset_closure (Monoid.mem_powSolSet_iff.mpr (by
        dsimp only [g_sr]; rw [pow_one, ← map_pow, hsr0_sq, map_one]))
    have hg_sr1 : g_sr1 ∈ S :=
      Subgroup.subset_closure (Monoid.mem_powSolSet_iff.mpr (by
        dsimp only [g_sr1]; rw [pow_one, ← map_pow, hsr1_sq, map_one]))
    have hg_diag : g_diag ∈ S :=
      Subgroup.subset_closure (Monoid.mem_powSolSet_iff.mpr (by
        dsimp only [g_diag]
        have hcomm := Group.CentralProduct.commute_inl_inr
          (le_refl (Subgroup.center (D8Pow 1))) hZ₄ θ (r 1) (Multiplicative.ofAdd 1)
        rw [pow_one, hcomm.mul_pow 2, ← map_pow, ← map_pow]
        have hc1_sq : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = Multiplicative.ofAdd 2 := by decide
        rw [hr1_sq, hc1_sq, hinl_r2, ← map_mul]
        exact (congrArg inr (by decide)).trans (map_one inr)))
    have hinl_r1 : inl (r 1) ∈ S := by
      have heq : inl (r 1) = g_sr * g_sr1 := by
        dsimp only [g_sr, g_sr1]; rw [← map_mul, hsr_mul]
      rw [heq]; exact S.mul_mem hg_sr hg_sr1
    have hinr_c1 : inr (Multiplicative.ofAdd (1 : ZMod 4)) ∈ S := by
      have heq : inr (Multiplicative.ofAdd (1 : ZMod 4)) = (inl (r 1))⁻¹ * g_diag := by
        dsimp only [g_diag]; rw [inv_mul_cancel_left]
      rw [heq]; exact S.mul_mem (S.inv_mem hinl_r1) hg_diag
    have hinl_mem : ∀ d : D8Pow 1, inl d ∈ S := by
      change ∀ d : DihedralGroup 4, inl (d : D8Pow 1) ∈ S
      intro d
      rcases d with i | i <;> fin_cases i
      · change inl (r 0) ∈ S
        have h0 : r 0 = 1 := rfl
        rw [h0, map_one]; exact S.one_mem
      · exact hinl_r1
      · change inl (r 2) ∈ S
        have heq : inl (r 2) = inl (r 1) ^ 2 := by rw [← map_pow, hr1_sq]
        rw [heq]; exact S.pow_mem hinl_r1 2
      · change inl (r 3) ∈ S
        have heq : inl (r 3) = inl (r 1) ^ 3 := by rw [← map_pow, hr1_cube]
        rw [heq]; exact S.pow_mem hinl_r1 3
      · exact hg_sr
      · exact hg_sr1
      · change inl (sr 2) ∈ S
        have heq : inl (sr 2) = inl (sr 0) * inl (r 1) ^ 2 := by
          rw [← map_pow, hr1_sq, ← map_mul, hsr0_r2]
        rw [heq]; exact S.mul_mem hg_sr (S.pow_mem hinl_r1 2)
      · change inl (sr 3) ∈ S
        have heq : inl (sr 3) = inl (sr 0) * inl (r 1) ^ 3 := by
          rw [← map_pow, hr1_cube, ← map_mul, hsr0_r3]
        rw [heq]; exact S.mul_mem hg_sr (S.pow_mem hinl_r1 3)
    have hinr_mem : ∀ u : Multiplicative (ZMod 4), inr u ∈ S := by
      intro u
      have hu : u = Multiplicative.ofAdd (1 : ZMod 4) ^ (Multiplicative.toAdd u).val :=
        Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
      rw [hu, map_pow]
      exact S.pow_mem hinr_c1 _
    have hmk : Group.CentralProduct.mkHom (le_refl (Subgroup.center (D8Pow 1))) hZ₄ θ (a, c) =
        inl a * inr c :=
      mkHom_eq_inl_mul_inr (le_refl (Subgroup.center (D8Pow 1))) hZ₄ θ a c
    have hmem : inl a * inr c ∈ S := S.mul_mem (hinl_mem a) (hinr_mem c)
    rw [hmk]
    have hsub : Monoid.powSolSet (2 ^ 1) G ⊆ {x | x ∈ (⊤ : Subgroup G) ∧ x ^ 2 ^ 1 = 1} :=
      fun x hx ↦ ⟨trivial, hx⟩
    exact Subgroup.closure_mono hsub hmem
  rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv]
  exact (natCard_d8PowC4 (n := 1) (by decide)).trans (by norm_num)

end OmegaRemark

end Papers.arxiv_2405_04141

end
