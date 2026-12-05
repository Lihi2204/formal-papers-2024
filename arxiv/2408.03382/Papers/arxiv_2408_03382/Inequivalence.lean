module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Hridesh Kumar, "Local
   permutation polynomials and their companions", arXiv:2408.03382,
   https://arxiv.org/abs/2408.03382, DOI: https://doi.org/10.1016/j.ffa.2025.102717. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03382.Family1
public import Papers.arxiv_2408_03382.Family2
public import Papers.arxiv_2408_03382.Family3
public import Papers.arxiv_2408_03382.Klenian
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.OrderOfElement

/-!
# Pairwise Inequivalence of Permutation Group Polynomials (Remark 3.4 and Theorem 3.5)

This module formalizes Remark 3.4 and Theorem 3.5 (the inequivalence
theorem at the end of Section 3) of Hasan–Kumar (`arXiv:2408.03382`), together with a joint
non-vacuity instantiation on `GaloisField 2 4`:
- `isAbelian_of_conj` and `card_orderTwo_eq_of_conj`: conjugation invariance of commutativity and
  the number of elements of order `2` in a subgroup of `Equiv.Perm F`;
- `remark34_groups_not_abelian_vs_klenian`: Remark 3.4, contrasting the
  non-abelian subgroups `G₁, G₂, G₃` with the abelian `e`-Klenian subgroup `G`;
- `not_lppEquiv_family1_klenian`, `not_lppEquiv_family2_klenian`, `not_lppEquiv_family3_klenian`,
  `not_lppEquiv_family1_family2`, `not_lppEquiv_family1_family3`, `not_lppEquiv_family2_family3`,
  and `theorem35_inequivalence`: Theorem 3.5 proving that `f₁, f₂, f₃` are inequivalent to every
  `e`-Klenian polynomial and pairwise inequivalent among themselves for `q = 4 * 2 ^ ℓ` (`ℓ ≥ 2`);
- `nonvacuity_gf16`: concrete instantiation over `GaloisField 2 4` verifying that all hypotheses of
  Theorems 3.1–3.3, 3.5, 4.5–4.6, and 4.8–4.10 hold jointly on a genuine finite field.
-/

namespace Papers.arxiv_2408_03382

public section

section ConjugationInvariants

/-- Conjugation preserves commutativity of subgroups of `Equiv.Perm F`. -/
theorem isAbelian_of_conj {F : Type*} {G₁ G₂ : Subgroup (Equiv.Perm F)} {σ : Equiv.Perm F}
    (hconj : G₂ = G₁.map (MulAut.conj σ).toMonoidHom)
    (hab : ∀ g₁ ∈ G₁, ∀ g₂ ∈ G₁, g₁ * g₂ = g₂ * g₁) :
    ∀ g₁ ∈ G₂, ∀ g₂ ∈ G₂, g₁ * g₂ = g₂ * g₁ := by
  intro g₁ hg₁ g₂ hg₂
  rw [hconj] at hg₁ hg₂
  rcases Subgroup.mem_map.mp hg₁ with ⟨a₁, ha₁, rfl⟩
  rcases Subgroup.mem_map.mp hg₂ with ⟨a₂, ha₂, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, ← map_mul, hab a₁ ha₁ a₂ ha₂]

/-- Conjugate subgroups of `Equiv.Perm F` have the same number of elements of order `2`. -/
theorem card_orderTwo_eq_of_conj {F : Type*} {G₁ G₂ : Subgroup (Equiv.Perm F)}
    {σ : Equiv.Perm F} (hconj : G₂ = G₁.map (MulAut.conj σ).toMonoidHom) :
    Nat.card {g : G₁ // orderOf g.1 = 2} = Nat.card {g : G₂ // orderOf g.1 = 2} := by
  let Φ := MulAut.conj σ
  let eSub : G₁ ≃* G₂ := (Φ.subgroupMap G₁).trans (MulEquiv.subgroupCongr hconj.symm)
  have heSub_val : ∀ g : G₁, (eSub g).1 = Φ g.1 := fun _ ↦ rfl
  let eOrd : {g : G₁ // orderOf g.1 = 2} ≃ {g : G₂ // orderOf g.1 = 2} :=
    { toFun := fun g ↦ ⟨eSub g.1, by rw [heSub_val, Φ.orderOf_eq, g.2]⟩
      invFun := fun g ↦ ⟨eSub.symm g.1, by
        have h1 : Φ (eSub.symm g.1).1 = g.1.1 := by
          rw [← heSub_val, MulEquiv.apply_symm_apply]
        rw [← Φ.orderOf_eq, h1, g.2]⟩
      left_inv := fun g ↦ Subtype.ext (eSub.symm_apply_apply g.1)
      right_inv := fun g ↦ Subtype.ext (eSub.apply_symm_apply g.1) }
  exact Nat.card_congr eOrd

end ConjugationInvariants

section Remark34

/-- Remark 3.4: the subgroups `G₁`, `G₂`, and `G₃` of Theorems 3.1–3.3 are
all non-abelian, whereas the `e`-Klenian subgroup `G` of Lemma 2.2 is abelian. -/
theorem remark34_groups_not_abelian_vs_klenian {F : Type*} [Fintype F]
    {ℓ m p r e : ℕ} (c : Fin (Fintype.card F) ≃ F)
    (hℓ : 2 ≤ ℓ) (hq₁ : Fintype.card F = 4 * 2 ^ ℓ)
    (hm : 3 ≤ m) (hq₂ : Fintype.card F = 2 ^ m)
    (hqK : Fintype.card F = p ^ r) (hp : p.Prime) (he : e < r) :
    (∃ g₁ ∈ family1Group c hℓ hq₁, ∃ g₂ ∈ family1Group c hℓ hq₁, g₁ * g₂ ≠ g₂ * g₁) ∧
      (∃ g₁ ∈ family2Group c hm hq₂, ∃ g₂ ∈ family2Group c hm hq₂, g₁ * g₂ ≠ g₂ * g₁) ∧
      (∃ g₁ ∈ family3Group c hℓ hq₁, ∃ g₂ ∈ family3Group c hℓ hq₁, g₁ * g₂ ≠ g₂ * g₁) ∧
      (∀ g₁ ∈ klenianGroup c hqK hp he, ∀ g₂ ∈ klenianGroup c hqK hp he, g₁ * g₂ = g₂ * g₁) :=
  ⟨family1Group_not_abelian c hℓ hq₁,
    family2Group_not_abelian c hm hq₂,
    family3Group_not_abelian c hℓ hq₁,
    (klenianGroup_spec c hqK hp he).2.2.2⟩

end Remark34

section Theorem35

private lemma lppEquiv_symm {F : Type*} [Field F] [Fintype F]
    {c : Fin (Fintype.card F) ≃ F} {f₁ f₂ : MvPolynomial (Fin 2) F}
    (h : LPPEquiv c f₁ f₂) : LPPEquiv c f₂ f₁ := by
  rcases lppEquiv_iff.mp h with ⟨hf₁, hf₂, β₁, β₂, σ, τ, hβ₁, hass₁, hβ₂, hass₂, hrel⟩
  refine lppEquiv_iff.mpr ⟨hf₂, hf₁, β₂, β₁, σ⁻¹, τ⁻¹, hβ₂, hass₂, hβ₁, hass₁, fun i ↦ ?_⟩
  rw [hrel i]
  group

/-- No Family 1 permutation group polynomial is equivalent to any `e`-Klenian polynomial. -/
theorem not_lppEquiv_family1_klenian {F : Type*} [Field F] [Fintype F] {ℓ p r e : ℕ}
    {c : Fin (Fintype.card F) ≃ F} {hℓ : 2 ≤ ℓ} {hq : Fintype.card F = 4 * 2 ^ ℓ}
    {hqK : Fintype.card F = p ^ r} {hp : p.Prime} {he : e < r}
    {f₁ fK : MvPolynomial (Fin 2) F}
    (hf₁ : IsFamily1Poly c hℓ hq f₁) (hfK : IsKlenianPoly c hqK hp he fK) :
    ¬ LPPEquiv c f₁ fK := by
  intro heq
  rcases exists_conj_eq_of_lppEquiv (isKlenianPoly_iff.mp hfK) (isFamily1Poly_iff.mp hf₁)
    (lppEquiv_symm heq) with ⟨σ, hconj⟩
  have hab := isAbelian_of_conj hconj (klenianGroup_spec c hqK hp he).2.2.2
  rcases family1Group_not_abelian c hℓ hq with ⟨g₁, hg₁, g₂, hg₂, hne⟩
  exact hne (hab g₁ hg₁ g₂ hg₂)

/-- No Family 2 permutation group polynomial is equivalent to any `e`-Klenian polynomial. -/
theorem not_lppEquiv_family2_klenian {F : Type*} [Field F] [Fintype F] {m p r e : ℕ}
    {c : Fin (Fintype.card F) ≃ F} {hm : 3 ≤ m} {hq : Fintype.card F = 2 ^ m}
    {hqK : Fintype.card F = p ^ r} {hp : p.Prime} {he : e < r}
    {f₂ fK : MvPolynomial (Fin 2) F}
    (hf₂ : IsFamily2Poly c hm hq f₂) (hfK : IsKlenianPoly c hqK hp he fK) :
    ¬ LPPEquiv c f₂ fK := by
  intro heq
  rcases exists_conj_eq_of_lppEquiv (isKlenianPoly_iff.mp hfK) (isFamily2Poly_iff.mp hf₂)
    (lppEquiv_symm heq) with ⟨σ, hconj⟩
  have hab := isAbelian_of_conj hconj (klenianGroup_spec c hqK hp he).2.2.2
  rcases family2Group_not_abelian c hm hq with ⟨g₁, hg₁, g₂, hg₂, hne⟩
  exact hne (hab g₁ hg₁ g₂ hg₂)

/-- No Family 3 permutation group polynomial is equivalent to any `e`-Klenian polynomial. -/
theorem not_lppEquiv_family3_klenian {F : Type*} [Field F] [Fintype F] {ℓ p r e : ℕ}
    {c : Fin (Fintype.card F) ≃ F} {hℓ : 2 ≤ ℓ} {hq : Fintype.card F = 4 * 2 ^ ℓ}
    {hqK : Fintype.card F = p ^ r} {hp : p.Prime} {he : e < r}
    {f₃ fK : MvPolynomial (Fin 2) F}
    (hf₃ : IsFamily3Poly c hℓ hq f₃) (hfK : IsKlenianPoly c hqK hp he fK) :
    ¬ LPPEquiv c f₃ fK := by
  intro heq
  rcases exists_conj_eq_of_lppEquiv (isKlenianPoly_iff.mp hfK) (isFamily3Poly_iff.mp hf₃)
    (lppEquiv_symm heq) with ⟨σ, hconj⟩
  have hab := isAbelian_of_conj hconj (klenianGroup_spec c hqK hp he).2.2.2
  rcases family3Group_not_abelian c hℓ hq with ⟨g₁, hg₁, g₂, hg₂, hne⟩
  exact hne (hab g₁ hg₁ g₂ hg₂)

private lemma half_two_pow_eq_two_mul {ℓ m : ℕ} (hm : 3 ≤ m)
    (hcard : 4 * 2 ^ ℓ = 2 ^ m) : 2 ^ (m - 1) = 2 * 2 ^ ℓ := by
  have h1 : 2 * 2 ^ (m - 1) = 2 ^ m := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
  omega

/-- No Family 1 permutation group polynomial is equivalent to a Family 2 permutation group
polynomial over a field of order `4 * 2 ^ ℓ = 2 ^ m` (`ℓ ≥ 2`). -/
theorem not_lppEquiv_family1_family2 {F : Type*} [Field F] [Fintype F] {ℓ m : ℕ}
    {c : Fin (Fintype.card F) ≃ F} {hℓ : 2 ≤ ℓ} {hq₁ : Fintype.card F = 4 * 2 ^ ℓ}
    {hm : 3 ≤ m} {hq₂ : Fintype.card F = 2 ^ m}
    {f₁ f₂ : MvPolynomial (Fin 2) F}
    (hf₁ : IsFamily1Poly c hℓ hq₁ f₁) (hf₂ : IsFamily2Poly c hm hq₂ f₂) :
    ¬ LPPEquiv c f₁ f₂ := by
  intro heq
  rcases exists_conj_eq_of_lppEquiv (isFamily1Poly_iff.mp hf₁) (isFamily2Poly_iff.mp hf₂) heq with
    ⟨σ, hconj⟩
  have hcard := card_orderTwo_eq_of_conj hconj
  rw [family1Group_card_orderTwo c hℓ hq₁, family2Group_card_orderTwo c hm hq₂] at hcard
  have hpow : 2 ^ (m - 1) = 2 * 2 ^ ℓ := half_two_pow_eq_two_mul hm (hq₁.symm.trans hq₂)
  have h4 : 4 ≤ 2 ^ ℓ :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  omega

/-- No Family 1 permutation group polynomial is equivalent to a Family 3 permutation group
polynomial over a field of order `4 * 2 ^ ℓ` (`ℓ ≥ 2`). -/
theorem not_lppEquiv_family1_family3 {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    {c : Fin (Fintype.card F) ≃ F} {hℓ : 2 ≤ ℓ} {hq : Fintype.card F = 4 * 2 ^ ℓ}
    {f₁ f₃ : MvPolynomial (Fin 2) F}
    (hf₁ : IsFamily1Poly c hℓ hq f₁) (hf₃ : IsFamily3Poly c hℓ hq f₃) :
    ¬ LPPEquiv c f₁ f₃ := by
  intro heq
  rcases exists_conj_eq_of_lppEquiv (isFamily1Poly_iff.mp hf₁) (isFamily3Poly_iff.mp hf₃) heq with
    ⟨σ, hconj⟩
  have hcard := card_orderTwo_eq_of_conj hconj
  rw [family1Group_card_orderTwo c hℓ hq, family3Group_card_orderTwo c hℓ hq] at hcard
  have h4 : 4 ≤ 2 ^ ℓ :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  omega

/-- No Family 2 permutation group polynomial is equivalent to a Family 3 permutation group
polynomial over a field of order `4 * 2 ^ ℓ = 2 ^ m` (`ℓ ≥ 2`). -/
theorem not_lppEquiv_family2_family3 {F : Type*} [Field F] [Fintype F] {ℓ m : ℕ}
    {c : Fin (Fintype.card F) ≃ F} {hℓ : 2 ≤ ℓ} {hq₁ : Fintype.card F = 4 * 2 ^ ℓ}
    {hm : 3 ≤ m} {hq₂ : Fintype.card F = 2 ^ m}
    {f₂ f₃ : MvPolynomial (Fin 2) F}
    (hf₂ : IsFamily2Poly c hm hq₂ f₂) (hf₃ : IsFamily3Poly c hℓ hq₁ f₃) :
    ¬ LPPEquiv c f₂ f₃ := by
  intro heq
  rcases exists_conj_eq_of_lppEquiv (isFamily2Poly_iff.mp hf₂) (isFamily3Poly_iff.mp hf₃) heq with
    ⟨σ, hconj⟩
  have hcard := card_orderTwo_eq_of_conj hconj
  rw [family2Group_card_orderTwo c hm hq₂, family3Group_card_orderTwo c hℓ hq₁] at hcard
  have hpow : 2 ^ (m - 1) = 2 * 2 ^ ℓ := half_two_pow_eq_two_mul hm (hq₁.symm.trans hq₂)
  have h4 : 4 ≤ 2 ^ ℓ :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  omega

/-- Theorem 3.5 (Section 3, Hasan–Kumar `arXiv:2408.03382`): over any finite field `F` of
cardinality `q = 4 * 2 ^ ℓ = 2 ^ m` (`ℓ ≥ 2`), the permutation group polynomials `f₁, f₂, f₃`
corresponding to `G₁, G₂, G₃` are inequivalent to every `e`-Klenian polynomial `fK` and are
pairwise inequivalent among themselves. -/
theorem theorem35_inequivalence {F : Type*} [Field F] [Fintype F] {ℓ m p r e : ℕ}
    {c : Fin (Fintype.card F) ≃ F}
    {hℓ : 2 ≤ ℓ} {hq₁ : Fintype.card F = 4 * 2 ^ ℓ}
    {hm : 3 ≤ m} {hq₂ : Fintype.card F = 2 ^ m}
    {hqK : Fintype.card F = p ^ r} {hp : p.Prime} {he : e < r}
    {f₁ f₂ f₃ fK : MvPolynomial (Fin 2) F}
    (hf₁ : IsFamily1Poly c hℓ hq₁ f₁) (hf₂ : IsFamily2Poly c hm hq₂ f₂)
    (hf₃ : IsFamily3Poly c hℓ hq₁ f₃) (hfK : IsKlenianPoly c hqK hp he fK) :
    ¬ LPPEquiv c f₁ fK ∧ ¬ LPPEquiv c f₂ fK ∧ ¬ LPPEquiv c f₃ fK ∧
      ¬ LPPEquiv c f₁ f₂ ∧ ¬ LPPEquiv c f₁ f₃ ∧ ¬ LPPEquiv c f₂ f₃ :=
  ⟨not_lppEquiv_family1_klenian hf₁ hfK,
    not_lppEquiv_family2_klenian hf₂ hfK,
    not_lppEquiv_family3_klenian hf₃ hfK,
    not_lppEquiv_family1_family2 hf₁ hf₂,
    not_lppEquiv_family1_family3 hf₁ hf₃,
    not_lppEquiv_family2_family3 hf₂ hf₃⟩

end Theorem35

section NonVacuity

/-- Joint non-vacuity instantiation on `GaloisField 2 4` (`q = 16 = 4 * 2^2 = 2^4`):
demonstrates simultaneously the existence of `0`-Klenian, `1`-Klenian, Family 1, Family 2, and
Family 3 permutation group polynomials, all pairwise inequivalences of Theorem 3.5, the
non-existence of a companion for the `0`-Klenian polynomial (Theorem 4.5), and the existence of
companions for the `1`-Klenian, Family 1, Family 2, and Family 3 polynomials
(Theorems 4.6 and 4.8–4.10). -/
theorem nonvacuity_gf16 :
    ∃ (_ : Fintype (GaloisField 2 4))
      (c : Fin (Fintype.card (GaloisField 2 4)) ≃ GaloisField 2 4)
      (hq₁ : Fintype.card (GaloisField 2 4) = 4 * 2 ^ 2)
      (hq₂ : Fintype.card (GaloisField 2 4) = 2 ^ 4)
      (fK₀ fK₁ f₁ f₂ f₃ : MvPolynomial (Fin 2) (GaloisField 2 4)),
      IsKlenianPoly c hq₂ Nat.prime_two (by decide : 0 < 4) fK₀ ∧
      IsKlenianPoly c hq₂ Nat.prime_two (by decide : 1 < 4) fK₁ ∧
      IsFamily1Poly c (by decide : 2 ≤ 2) hq₁ f₁ ∧
      IsFamily2Poly c (by decide : 3 ≤ 4) hq₂ f₂ ∧
      IsFamily3Poly c (by decide : 2 ≤ 2) hq₁ f₃ ∧
      ¬ LPPEquiv c f₁ fK₁ ∧ ¬ LPPEquiv c f₂ fK₁ ∧ ¬ LPPEquiv c f₃ fK₁ ∧
      ¬ LPPEquiv c f₁ f₂ ∧ ¬ LPPEquiv c f₁ f₃ ∧ ¬ LPPEquiv c f₂ f₃ ∧
      ¬ HasCompanion fK₀ ∧
      HasCompanion fK₁ ∧ HasCompanion f₁ ∧ HasCompanion f₂ ∧ HasCompanion f₃ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let inst : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 2 ^ 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
  have hq₁ : Fintype.card (GaloisField 2 4) = 4 * 2 ^ 2 := by
    rw [hcard]; norm_num
  let c : Fin (Fintype.card (GaloisField 2 4)) ≃ GaloisField 2 4 := (Fintype.equivFin _).symm
  rcases exists_klenianPoly c hcard Nat.prime_two (by decide : 0 < 4) with ⟨fK₀, hfK₀⟩
  rcases exists_klenianPoly c hcard Nat.prime_two (by decide : 1 < 4) with ⟨fK₁, hfK₁⟩
  rcases exists_family1Poly c (by decide : 2 ≤ 2) hq₁ with ⟨f₁, hf₁⟩
  rcases exists_family2Poly c (by decide : 3 ≤ 4) hcard with ⟨f₂, hf₂⟩
  rcases exists_family3Poly c (by decide : 2 ≤ 2) hq₁ with ⟨f₃, hf₃⟩
  rcases theorem35_inequivalence hf₁ hf₂ hf₃ hfK₁ with ⟨h1K, h2K, h3K, h12, h13, h23⟩
  refine ⟨inst, c, hq₁, hcard, fK₀, fK₁, f₁, f₂, f₃, hfK₀, hfK₁, hf₁, hf₂, hf₃,
    h1K, h2K, h3K, h12, h13, h23,
    not_hasCompanion_zeroKlenian (by decide : 1 ≤ 4) hcard c fK₀ hfK₀,
    hasCompanion_klenian (by decide : 1 ≤ 1) (by decide : 1 < 4) hcard c fK₁ hfK₁,
    hasCompanion_family1 c (by decide : 2 ≤ 2) hq₁ hf₁,
    hasCompanion_family2 c (by decide : 3 ≤ 4) hcard hf₂,
    hasCompanion_family3 c (by decide : 2 ≤ 2) hq₁ hf₃⟩

end NonVacuity

end

end Papers.arxiv_2408_03382
