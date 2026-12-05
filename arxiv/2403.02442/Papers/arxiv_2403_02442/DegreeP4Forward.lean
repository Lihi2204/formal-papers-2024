module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant Moles, "Non-Abelian extensions of
   degree $p^3$ and $p^4$ in characteristic $p>2$", arXiv:2403.02442 (v1),
   https://arxiv.org/abs/2403.02442v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Papers.arxiv_2403_02442.DegreeP3Extensions
public import Papers.arxiv_2403_02442.DegreeP4Presentation
public import Papers.arxiv_2403_02442.WittPolynomials

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02442.ArtinSchreierScaffold
import Papers.arxiv_2403_02442.DegreeP4GroupSubgroups
import Papers.arxiv_2403_02442.GroupPresentations
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Forward Artin–Schreier Construction for Degree-$p^4$ Extensions with Group $G_{\vec{a},\vec{b}}$

This module formalizes the forward direction of Theorem 3.1 of Moles (arXiv:2403.02442): given a
degree-$p^4$ Galois extension $K_4 / K_0$ in odd prime characteristic $p$ with
$\mathrm{Gal}(K_4 / K_0) \simeq_* G_{\vec{a},\vec{b}}$ (`DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃`),
there exist Artin–Schreier generators $x_1, x_2, x_3, x_4 \in K_4$ and coefficients
$\beta_1, \beta_2, \beta_3, \beta_4 \in K_0$ satisfying the canonical Artin–Schreier equations and
Galois actions. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_02442.theorem_3_1_forward_of_generators`: constructs $x_4$ and $\beta_4$
  from adapted base generators $x_1, x_2, x_3$.
* `Papers.arxiv_2403_02442.theorem_3_1_forward`: unconditional forward construction of
  $x_1, x_2, x_3, x_4$ and $\beta_1, \beta_2, \beta_3, \beta_4$ from any isomorphism
  $\mathrm{Gal}(K_4 / K_0) \simeq_* G_{\vec{a},\vec{b}}$.

## Source correspondence

* `GaloisResearchPaper.tex`:
  * Section 3, Theorem 3.1, forward direction (lines 236--290):
    `theorem_3_1_forward_of_generators`, `theorem_3_1_forward`.

## Formalization Notes

None (the compatibility relation $a_1 b_3 = 0$ holds automatically whenever
$\lvert G_{\vec{a},\vec{b}} \rvert = p^4$).
-/

public section

open IntermediateField

namespace Papers.arxiv_2403_02442

section ForwardHelpers

private lemma closure_insert_closure_two4 {H : Type*} [Group H] (x y z : H) :
    Subgroup.closure (insert x (Subgroup.closure ({y, z} : Set H) : Set H)) =
      Subgroup.closure ({x, y, z} : Set H) := by
  rw [Set.insert_eq, Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.closure_union,
    Set.singleton_union]

private lemma closure_insert_closure_three4 {H : Type*} [Group H] (w x y z : H) :
    Subgroup.closure (insert w (Subgroup.closure ({x, y, z} : Set H) : Set H)) =
      Subgroup.closure ({w, x, y, z} : Set H) := by
  rw [Set.insert_eq, Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.closure_union,
    Set.singleton_union]

private lemma intermediateField_eq_of_toSubmodule_eq4 {K₀ L : Type*} [Field K₀] [Field L]
    [Algebra K₀ L] {E F : IntermediateField K₀ L} (h : E.toSubmodule = F.toSubmodule) :
    E = F := by
  ext x
  exact SetLike.ext_iff.mp h x

private lemma aut_map_zmodCast4 {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {p : ℕ} [CharP L p] (σ : Gal(L/K₀)) (c : ZMod p) :
    σ (ZMod.cast c : L) = (ZMod.cast c : L) :=
  RingHom.map_zmodCast σ.toRingHom c

private lemma aut_wittD₁Eval_shift {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {p : ℕ} [Fact p.Prime] [CharP L p] (σ : Gal(L/K₀)) {x : L} {β : K₀}
    (hwp : x ^ p - x = algebraMap K₀ L β) (hσx : σ x - x = 1) :
    σ (wittD₁Eval p x) - wittD₁Eval p x = (wittC₁Eval p x) ^ p - wittC₁Eval p x := by
  have hbiv := wittD₁Eval_eq_bivar_of_pow_sub_eq p hwp
  have hbiv1 := wittD₁Eval_add_one_eq_bivar_of_pow_sub_eq p hwp
  have hmap : σ (wittD₁Eval p x) = wittD₁Eval p (x + 1) := by
    change σ.toRingHom (wittD₁Eval p x) = wittD₁Eval p (x + 1)
    rw [hbiv, hbiv1, MvPolynomial.hom_eval₂]
    have hring : σ.toRingHom.comp (ZMod.castHom dvd_rfl L) = ZMod.castHom dvd_rfl L :=
      RingHom.ext_zmod _ _
    have hvec : (fun i ↦ σ.toRingHom (![x, algebraMap K₀ L β] i)) =
        ![x + 1, algebraMap K₀ L β] := by
      ext i
      fin_cases i
      · exact eq_add_of_sub_eq' hσx
      · exact σ.commutes β
    rw [hring, hvec]
  rw [hmap, wp_wittC₁Eval p x]

private lemma aut_wittD₁Eval_fix {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {p : ℕ} [CharP L p] (σ : Gal(L/K₀)) {x : L} (hσx : σ x = x) :
    σ (wittD₁Eval p x) = wittD₁Eval p x := by
  change σ.toRingHom (wittD₁Eval p x) = wittD₁Eval p x
  rw [map_wittD₁Eval p σ.toRingHom]
  change wittD₁Eval p (σ x) = wittD₁Eval p x
  rw [hσx]

private lemma aut_wittC₁Eval_fix {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {p : ℕ} [CharP L p] (σ : Gal(L/K₀)) {x : L} (hσx : σ x = x) :
    σ (wittC₁Eval p x) = wittC₁Eval p x := by
  change σ.toRingHom (wittC₁Eval p x) = wittC₁Eval p x
  rw [map_wittC₁Eval p σ.toRingHom]
  change wittC₁Eval p (σ x) = wittC₁Eval p x
  rw [hσx]

private lemma aut_binomTwoEval_fix {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {p : ℕ} [CharP L p] (σ : Gal(L/K₀)) {x : L} (hσx : σ x = x) :
    σ (binomTwoEval p x) = binomTwoEval p x := by
  change σ.toRingHom (binomTwoEval p x) = binomTwoEval p x
  rw [map_binomTwoEval p σ.toRingHom]
  change binomTwoEval p (σ x) = binomTwoEval p x
  rw [hσx]

private lemma aut_binomTwoEval_add_one {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP L p] (σ : Gal(L/K₀)) {x : L}
    (hσx : σ x - x = 1) :
    σ (binomTwoEval p x) = binomTwoEval p x + x := by
  change σ.toRingHom (binomTwoEval p x) = _
  rw [map_binomTwoEval p σ.toRingHom]
  change binomTwoEval p (σ x) = _
  rw [eq_add_of_sub_eq' hσx]
  have h := binomTwoEval_add_one_sub hp x
  linear_combination h

private lemma zmodCast_mul_eq_zero_of_mul_eq_zero {L : Type*} [Field L] {p : ℕ} [CharP L p]
    {a b : ZMod p} (hab : a * b = 0) : (ZMod.cast a : L) * (ZMod.cast b : L) = 0 := by
  rw [← ZMod.castHom_apply (h := dvd_rfl) a, ← ZMod.castHom_apply (h := dvd_rfl) b,
    ← map_mul, hab, map_zero]

end ForwardHelpers

/-- Given a degree-$p^4$ Galois extension $K_4 / K_0$ in odd prime characteristic $p$ with Galois
group isomorphism $\varphi : \mathrm{Gal}(K_4 / K_0) \simeq_* G_{\vec{a},\vec{b}}$ and base
Artin–Schreier generators $x_1, x_2, x_3 \in K_4$ adapted to the canonical fixed-field tower, there
exist $x_4 \in K_4$ and $\beta_4 \in K_0$ generating $K_4$ over $K_0$ and satisfying the canonical
automorphism shifts and Artin–Schreier equation for $G_{\vec{a},\vec{b}}$. -/
theorem theorem_3_1_forward_of_generators {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP K₀ p] [IsGalois K₀ K₄]
    (hdeg : Module.finrank K₀ K₄ = p ^ 4) {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p}
    (φ : Gal(K₄/K₀) ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) {x₁ x₂ x₃ : K₄} {β₁ β₂ β₃ : K₀}
    (hK₁ : K₀⟮x₁⟯ = IntermediateField.fixedField
      (Subgroup.closure {φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃),
        φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃), φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)}))
    (hK₂ : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ = IntermediateField.fixedField
      (Subgroup.closure {φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃),
        φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)}))
    (hK₃ : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ = IntermediateField.fixedField
      (Subgroup.zpowers (φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃))))
    (hσ₁x₁ : (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₁ - x₁ = 1)
    (hσ₂x₂ : (φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) x₂ - x₂ = 1)
    (hσ₁x₂ : (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₂ - x₂ = 0)
    (hσ₃x₃ : (φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)) x₃ - x₃ = 1)
    (hσ₂x₃ : (φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) x₃ - x₃ = 0)
    (hσ₁x₃ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₃ - x₃ =
        (ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁)
    (hwp₁ : x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁)
    (hwp₂ : x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂)
    (hwp₃ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      x₃ ^ p - x₃ =
        (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃) :
    have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
    ∃ (x₄ : K₄) (β₄ : K₀),
      IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ ∧
      (φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ = 1 ∧
      (φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ = 0 ∧
      (φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ =
        (ZMod.cast b₂ : K₄) * wittC₁Eval p x₂ ∧
      (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ =
        (ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
          (ZMod.cast b₃ : K₄) * x₃ ∧
      x₄ ^ p - x₄ =
        (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ +
          (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
          (ZMod.cast b₃ : K₄) *
            ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
              algebraMap K₀ K₄ β₃ * x₁) +
          algebraMap K₀ K₄ β₄ := by
  have hp_prime : p.Prime := Fact.out
  let _ : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
  let _ : FiniteDimensional K₀ K₄ := Module.finite_of_finrank_pos (hdeg ▸ pow_pos hp_prime.pos 4)
  have hab : a₁ * b₃ = 0 := by
    refine (DegreeP4Group.natCard_eq_pow_four_iff hp a₀ a₁ b₀ b₁ b₂ b₃).mp ?_
    rw [← Nat.card_congr φ.toEquiv, IsGalois.card_aut_eq_finrank K₀ K₄, hdeg]
  let g₁ : Gal(K₄/K₀) := φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)
  let g₂ : Gal(K₄/K₀) := φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)
  let g₃ : Gal(K₄/K₀) := φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)
  let g₄ : Gal(K₄/K₀) := φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)
  have hg₁_p : g₁ ^ p = g₃ ^ a₁.val * g₄ ^ b₁.val := by
    dsimp [g₁, g₃, g₄]; rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, DegreeP4Group.σ₁_pow_p]
  have hg₂_p : g₂ ^ p = g₄ ^ b₂.val := by
    dsimp [g₂, g₄]; rw [← map_pow, ← map_pow, DegreeP4Group.σ₂_pow_p]
  have hg₄₁ : g₄ * g₁ = g₁ * g₄ := by
    dsimp [g₁, g₄]; rw [← map_mul, ← map_mul, DegreeP4Group.σ₄_mul_σ₁]
  have hg₄₂ : g₄ * g₂ = g₂ * g₄ := by
    dsimp [g₂, g₄]; rw [← map_mul, ← map_mul, DegreeP4Group.σ₄_mul_σ₂]
  have hg₄₃ : g₄ * g₃ = g₃ * g₄ := by
    dsimp [g₃, g₄]; rw [← map_mul, ← map_mul, DegreeP4Group.σ₄_mul_σ₃]
  have hg₃₂ : g₃ * g₂ = g₂ * g₃ := by
    dsimp [g₂, g₃]; rw [← map_mul, ← map_mul, DegreeP4Group.σ₃_mul_σ₂]
  have hg₃₁ : g₃ * g₁ = g₁ * g₃ * g₄ ^ b₃.val := by
    dsimp [g₁, g₃, g₄]
    rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, DegreeP4Group.σ₃_mul_σ₁]
  have hg₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val * g₄ ^ b₀.val := by
    dsimp [g₁, g₂, g₃, g₄]
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      DegreeP4Group.σ₂_mul_σ₁]
  let H₃₄ : Subgroup Gal(K₄/K₀) := Subgroup.closure {g₃, g₄}
  let H₂₃₄ : Subgroup Gal(K₄/K₀) := Subgroup.closure {g₂, g₃, g₄}
  have hH₃₄_norm : H₃₄.Normal := normal_closure_symm_σ₃_σ₄ φ
  have hH₂₃₄_norm : H₂₃₄.Normal := normal_closure_symm_σ₂_σ₃_σ₄ φ
  have hH₃₄_card : Nat.card H₃₄ = p ^ 2 := natCard_closure_symm_σ₃_σ₄ hp hab φ
  have hH₂₃₄_card : Nat.card H₂₃₄ = p ^ 3 := natCard_closure_symm_σ₂_σ₃_σ₄ hp hab φ
  have hz₃_le : Subgroup.zpowers g₃ ≤ H₃₄ :=
    Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert g₃ _))
  have hz₃_comm : ∀ m ∈ H₃₄, m * g₃ = g₃ * m := by
    intro m hm
    induction hm using Subgroup.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · rfl
      · rw [Set.mem_singleton_iff.mp hx]; exact hg₄₃
    | one => simp
    | mul u v _ _ ihu ihv => rw [mul_assoc, ihv, ← mul_assoc, ihu, mul_assoc]
    | inv u _ ihu =>
      calc u⁻¹ * g₃ = u⁻¹ * (g₃ * u) * u⁻¹ := by simp [mul_assoc]
        _ = u⁻¹ * (u * g₃) * u⁻¹ := by rw [ihu]
        _ = g₃ * u⁻¹ := by simp
  have hz₃_norm : ∀ n ∈ Subgroup.zpowers g₃, ∀ m ∈ H₃₄, m * n * m⁻¹ ∈ Subgroup.zpowers g₃ := by
    intro n hn m hm
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    have hc : m * g₃ ^ k = g₃ ^ k * m := (Commute.zpow_right (hz₃_comm m hm) k).eq
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
    exact Subgroup.zpow_mem_zpowers g₃ k
  have hH₃₄_gen : H₃₄ = Subgroup.closure (insert g₄ (Subgroup.zpowers g₃ : Set Gal(K₄/K₀))) := by
    rw [Set.insert_eq, Subgroup.closure_union, Subgroup.zpowers_eq_closure, Subgroup.closure_eq,
      ← Subgroup.closure_union, Set.singleton_union, Set.pair_comm]
  have hH₃₄_card_mul : Nat.card H₃₄ = p * Nat.card (Subgroup.zpowers g₃) := by
    rw [hH₃₄_card, natCard_zpowers_symm_σ₃ hp hab φ, sq]
  obtain ⟨y₄, hy₄_fix₃, -, hg₄y₄, -, -⟩ :=
    exists_fixedField_artinSchreier_gen hz₃_le hz₃_norm
      (Subgroup.subset_closure (Set.mem_insert_of_mem g₃ (Set.mem_singleton g₄)))
      hH₃₄_gen hH₃₄_card_mul
  have hg₃y₄ : g₃ y₄ = y₄ := (mem_fixedField_zpowers_iff g₃ y₄).mp hy₄_fix₃
  have hx₁_H₂₃₄ : x₁ ∈ IntermediateField.fixedField H₂₃₄ :=
    hK₁ ▸ IntermediateField.mem_adjoin_simple_self K₀ x₁
  have hx₁_fix : g₂ x₁ = x₁ ∧ g₃ x₁ = x₁ ∧ g₄ x₁ = x₁ := by
    have hall := (mem_fixedField_closure_iff {g₂, g₃, g₄} x₁).mp hx₁_H₂₃₄
    exact ⟨hall g₂ (by simp), hall g₃ (by simp), hall g₄ (by simp)⟩
  have hx₂_H₃₄ : x₂ ∈ IntermediateField.fixedField H₃₄ :=
    hK₂ ▸ (le_sup_right : K₀⟮x₂⟯ ≤ K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯)
      (IntermediateField.mem_adjoin_simple_self K₀ x₂)
  have hx₂_fix : g₃ x₂ = x₂ ∧ g₄ x₂ = x₂ := by
    have hall := (mem_fixedField_closure_iff {g₃, g₄} x₂).mp hx₂_H₃₄
    exact ⟨hall g₃ (by simp), hall g₄ (by simp)⟩
  have hg₄x₃ : g₄ x₃ = x₃ := by
    have hx₃_fix : x₃ ∈ IntermediateField.fixedField (Subgroup.zpowers g₄) :=
      hK₃ ▸ (le_sup_right : K₀⟮x₃⟯ ≤ K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯)
        (IntermediateField.mem_adjoin_simple_self K₀ x₃)
    exact (mem_fixedField_zpowers_iff g₄ x₃).mp hx₃_fix
  let B₂ : K₄ := g₂ y₄ - y₄
  have hg₃B₂ : g₃ B₂ = B₂ :=
    aut_sub_comm_of_comm hg₃₂ (by rw [hg₃y₄, sub_self, map_zero])
  have hg₄B₂ : g₄ B₂ = B₂ :=
    aut_sub_comm_of_comm hg₄₂ (by rw [hg₄y₄, map_one])
  let u₂ : K₄ := B₂ - (ZMod.cast b₂ : K₄) * wittC₁Eval p x₂
  have hu₂_H₃₄ : u₂ ∈ IntermediateField.fixedField H₃₄ := by
    rw [mem_fixedField_closure_iff]
    intro τ hτ
    rcases Set.mem_insert_iff.mp hτ with rfl | hτ
    · simp only [u₂, map_sub, map_mul, aut_map_zmodCast4 g₃,
        aut_wittC₁Eval_fix g₃ hx₂_fix.1, hg₃B₂]
    · rw [Set.mem_singleton_iff.mp hτ]
      simp only [u₂, map_sub, map_mul, aut_map_zmodCast4 g₄,
        aut_wittC₁Eval_fix g₄ hx₂_fix.2, hg₄B₂]
  have hH₃₄_le : H₃₄ ≤ H₂₃₄ :=
    Subgroup.closure_mono (Set.subset_insert _ _)
  have hH₂₃₄_gen : H₂₃₄ = Subgroup.closure (insert g₂ (H₃₄ : Set Gal(K₄/K₀))) := by
    rw [closure_insert_closure_two4]
  have hH₂₃₄_quot : Nat.card H₂₃₄ / Nat.card H₃₄ = p := by
    rw [hH₂₃₄_card, hH₃₄_card, show p ^ 3 = p * p ^ 2 by ring,
      Nat.mul_div_cancel _ (pow_pos hp_prime.pos 2)]
  have hsum_u₂ : ∑ j ∈ Finset.range (Nat.card H₂₃₄ / Nat.card H₃₄), (g₂ ^ j) u₂ = 0 := by
    rw [hH₂₃₄_quot]
    have hsumB₂ : ∑ j ∈ Finset.range p, (g₂ ^ j) B₂ = (ZMod.cast b₂ : K₄) := by
      dsimp [B₂]
      rw [sum_range_pow_aut_sub, hg₂_p, aut_zmod_pow_apply_of_sub_eq_one hg₄y₄ b₂]
      ring
    have hsum_C₁ : ∑ j ∈ Finset.range p, (g₂ ^ j) ((ZMod.cast b₂ : K₄) * wittC₁Eval p x₂) =
        (ZMod.cast b₂ : K₄) := by
      have hterm (j : ℕ) : (g₂ ^ j) ((ZMod.cast b₂ : K₄) * wittC₁Eval p x₂) =
          (ZMod.cast b₂ : K₄) * (g₂ ^ j) (wittC₁Eval p x₂) := by
        rw [map_mul, aut_map_zmodCast4 (g₂ ^ j) b₂]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
        sum_pow_aut_wittC₁Eval_eq_one g₂ hσ₂x₂, mul_one]
    have hexp : ∑ j ∈ Finset.range p, (g₂ ^ j) u₂ =
        (∑ j ∈ Finset.range p, (g₂ ^ j) B₂) -
          ∑ j ∈ Finset.range p, (g₂ ^ j) ((ZMod.cast b₂ : K₄) * wittC₁Eval p x₂) := by
      simp only [u₂, map_sub, Finset.sum_sub_distrib]
    rw [hexp, hsumB₂, hsum_C₁, sub_self]
  obtain ⟨k₂, hk₂_H₃₄, hg₂k₂⟩ := exists_mem_fixedField_aut_sub_eq hH₃₄_le
    (fun n hn m _ ↦ hH₃₄_norm.conj_mem n hn m) (Subgroup.subset_closure (by simp))
    hH₂₃₄_gen hu₂_H₃₄ hsum_u₂
  have hk₂_fix : g₃ k₂ = k₂ ∧ g₄ k₂ = k₂ := by
    have hall := (mem_fixedField_closure_iff {g₃, g₄} k₂).mp hk₂_H₃₄
    exact ⟨hall g₃ (by simp), hall g₄ (by simp)⟩
  let x₄₀ : K₄ := y₄ - k₂
  have hg₄x₄₀ : g₄ x₄₀ - x₄₀ = 1 := by
    dsimp [x₄₀]; rw [map_sub, hk₂_fix.2]; linear_combination hg₄y₄
  have hg₃x₄₀ : g₃ x₄₀ = x₄₀ := by
    dsimp [x₄₀]; rw [map_sub, hg₃y₄, hk₂_fix.1]
  have hg₂x₄₀ : g₂ x₄₀ - x₄₀ = (ZMod.cast b₂ : K₄) * wittC₁Eval p x₂ := by
    have hcalc : g₂ x₄₀ - x₄₀ = B₂ - (g₂ k₂ - k₂) := by dsimp [x₄₀, B₂]; rw [map_sub]; ring
    rw [hcalc, hg₂k₂]; dsimp [u₂]; ring
  let K₃ : IntermediateField K₀ K₄ := K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯
  have hx₄₀_not_K₃ : x₄₀ ∉ K₃ := by
    dsimp [K₃]; rw [hK₃]
    refine notMem_fixedField_of_mem_of_aut_ne (Subgroup.mem_zpowers g₄) fun heq ↦ ?_
    rw [heq, sub_self] at hg₄x₄₀
    exact zero_ne_one hg₄x₄₀
  have hx₄₀_wp_K₃ : x₄₀ ^ p - x₄₀ ∈ K₃ := by
    dsimp [K₃]; rw [hK₃, mem_fixedField_zpowers_iff]
    have hdiff := aut_sub_pow_sub_self p g₄ x₄₀
    rw [hg₄x₄₀, one_pow, sub_self, sub_eq_zero] at hdiff
    exact hdiff
  have hdeg_K₃ : Module.finrank K₀ K₃ = p ^ 3 := by
    have hmul := Module.finrank_mul_finrank K₀ K₃ K₄
    have hcard_K₃ : Module.finrank K₃ K₄ = p := by
      have heq : Module.finrank ↥(IntermediateField.fixedField (Subgroup.zpowers g₄)) K₄ =
          Nat.card (Subgroup.zpowers g₄) := IntermediateField.finrank_fixedField_eq_card _
      rw [← hK₃] at heq
      exact heq.trans (natCard_zpowers_symm_σ₄ hp hab φ)
    rw [hcard_K₃, hdeg] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp_prime.pos (hmul.trans (by ring))
  have htop_x₄₀ : K₃ ⊔ K₀⟮x₄₀⟯ = ⊤ := by
    have hfin : Module.finrank K₀ (K₃ ⊔ K₀⟮x₄₀⟯).toSubmodule = Module.finrank K₀ K₄ := by
      change Module.finrank K₀ ↥(K₃ ⊔ K₀⟮x₄₀⟯) = Module.finrank K₀ K₄
      rw [finrank_sup_adjoin_eq_mul_of_notMem K₃ hx₄₀_wp_K₃ hx₄₀_not_K₃, hdeg_K₃, hdeg]
      ring
    exact intermediateField_eq_of_toSubmodule_eq4 (Submodule.eq_top_of_finrank_eq hfin)
  let A : K₄ := g₁ x₄₀ - x₄₀
  have hg₄A : g₄ A = A :=
    aut_sub_comm_of_comm hg₄₁ (by rw [hg₄x₄₀, map_one])
  have hg₃A : g₃ A - A = (ZMod.cast b₃ : K₄) :=
    aut_sub_aut_sub_of_mul_eq hg₃₁ (aut_zmod_pow_apply_of_sub_eq_one hg₄x₄₀ b₃)
      (aut_map_zmodCast4 g₁ b₃) (aut_map_zmodCast4 g₃ b₃)
      (by rw [hg₃x₄₀, sub_self, map_zero])
  have hg₂A : g₂ A - A = (ZMod.cast b₀ : K₄) := by
    have hC₁_fix₁ : g₁ (wittC₁Eval p x₂) = wittC₁Eval p x₂ :=
      aut_wittC₁Eval_fix g₁ (sub_eq_zero.mp hσ₁x₂)
    have hγx₄₀ : (g₃ ^ a₀.val * g₄ ^ b₀.val) x₄₀ = x₄₀ + (ZMod.cast b₀ : K₄) := by
      have hpow₃ : ∀ k : ℕ, (g₃ ^ k) x₄₀ = x₄₀ := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hg₃x₄₀]
      rw [AlgEquiv.mul_apply, aut_zmod_pow_apply_of_sub_eq_one hg₄x₄₀ b₀, map_add, hpow₃,
        aut_map_zmodCast4 (g₃ ^ a₀.val) b₀]
    have hlhs : (g₂ * g₁) x₄₀ = g₂ x₄₀ + g₂ A := by
      have h1 : g₁ x₄₀ = x₄₀ + A := by dsimp [A]; ring
      rw [AlgEquiv.mul_apply, h1, map_add]
    have hrhs : (g₁ * g₂ * g₃ ^ a₀.val * g₄ ^ b₀.val) x₄₀ =
        g₁ (g₂ x₄₀) + (ZMod.cast b₀ : K₄) := by
      have h4 : (g₁ * g₂) (x₄₀ + (ZMod.cast b₀ : K₄)) =
          (g₁ * g₂) x₄₀ + (ZMod.cast b₀ : K₄) := by
        rw [map_add, aut_map_zmodCast4 (g₁ * g₂) b₀]
      rw [mul_assoc (g₁ * g₂), AlgEquiv.mul_apply, hγx₄₀, h4, AlgEquiv.mul_apply]
    have heq := congrArg (fun f : Gal(K₄/K₀) ↦ f x₄₀) hg₂₁
    rw [hlhs, hrhs] at heq
    have hdiff : g₁ (g₂ x₄₀) - g₂ x₄₀ = g₁ x₄₀ - x₄₀ := by
      rw [eq_add_of_sub_eq' hg₂x₄₀, map_add, map_mul, aut_map_zmodCast4 g₁ b₂, hC₁_fix₁]
      ring
    linear_combination heq + hdiff
  let A₀ : K₄ := A - (ZMod.cast b₀ : K₄) * x₂ - (ZMod.cast b₃ : K₄) * x₃
  have hA₀_H₂₃₄ : A₀ ∈ IntermediateField.fixedField H₂₃₄ := by
    rw [mem_fixedField_closure_iff]
    intro τ hτ
    rcases Set.mem_insert_iff.mp hτ with rfl | hτ
    · have h2A : g₂ A = A + (ZMod.cast b₀ : K₄) := eq_add_of_sub_eq' hg₂A
      have h2x₂ : g₂ x₂ = x₂ + 1 := eq_add_of_sub_eq' hσ₂x₂
      have h2x₃ : g₂ x₃ = x₃ := sub_eq_zero.mp hσ₂x₃
      simp only [A₀, map_sub, map_mul, aut_map_zmodCast4 g₂, h2A, h2x₂, h2x₃]
      ring
    · rcases Set.mem_insert_iff.mp hτ with rfl | hτ
      · have h3A : g₃ A = A + (ZMod.cast b₃ : K₄) := eq_add_of_sub_eq' hg₃A
        have h3x₃ : g₃ x₃ = x₃ + 1 := eq_add_of_sub_eq' hσ₃x₃
        simp only [A₀, map_sub, map_mul, aut_map_zmodCast4 g₃, h3A, hx₂_fix.1, h3x₃]
        ring
      · rw [Set.mem_singleton_iff.mp hτ]
        simp only [A₀, map_sub, map_mul, aut_map_zmodCast4 g₄, hg₄A, hx₂_fix.2, hg₄x₃]
  have hsum_A₀ : ∑ j ∈ Finset.range p, (g₁ ^ j) A₀ = (ZMod.cast b₁ : K₄) := by
    have hsumA : ∑ j ∈ Finset.range p, (g₁ ^ j) A = (ZMod.cast b₁ : K₄) := by
      dsimp [A]
      rw [sum_range_pow_aut_sub, hg₁_p, AlgEquiv.mul_apply,
        aut_zmod_pow_apply_of_sub_eq_one hg₄x₄₀ b₁]
      have hpow₃ : ∀ k : ℕ, (g₃ ^ k) (x₄₀ + (ZMod.cast b₁ : K₄)) =
          x₄₀ + (ZMod.cast b₁ : K₄) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, hg₃x₄₀, aut_map_zmodCast4 g₃ b₁]
      rw [hpow₃]
      ring
    have hsum_b₀x₂ : ∑ j ∈ Finset.range p, (g₁ ^ j) ((ZMod.cast b₀ : K₄) * x₂) = 0 := by
      have hg₁x₂_eq : g₁ x₂ = x₂ := sub_eq_zero.mp hσ₁x₂
      have hpow₁x₂ : ∀ j : ℕ, (g₁ ^ j) ((ZMod.cast b₀ : K₄) * x₂) =
          (ZMod.cast b₀ : K₄) * x₂ := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, aut_map_zmodCast4 g₁ b₀, hg₁x₂_eq]
      rw [Finset.sum_congr rfl fun j _ ↦ hpow₁x₂ j, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, CharP.cast_eq_zero K₄ p, zero_mul]
    have hsum_b₃x₃ : ∑ j ∈ Finset.range p, (g₁ ^ j) ((ZMod.cast b₃ : K₄) * x₃) = 0 := by
      have hstep : ∀ j : ℕ, (g₁ ^ j) x₃ =
          x₃ + (j : K₄) * ((ZMod.cast a₀ : K₄) * x₂) +
            (ZMod.cast a₁ : K₄) * ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + i) := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          have hpow₁_C₁ : ∀ i : ℕ, g₁ (wittC₁Eval p (x₁ + i)) =
              wittC₁Eval p (x₁ + ((i + 1 : ℕ) : K₄)) := fun i ↦ by
            change g₁.toRingHom (wittC₁Eval p (x₁ + i)) = _
            rw [map_wittC₁Eval p g₁.toRingHom, map_add, map_natCast]
            change wittC₁Eval p (g₁ x₁ + i) = _
            rw [eq_add_of_sub_eq' hσ₁x₁, Nat.cast_add, Nat.cast_one]
            ring_nf
          have hsum_shift : ∑ i ∈ Finset.range j, g₁ (wittC₁Eval p (x₁ + i)) =
              ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + ((i + 1 : ℕ) : K₄)) :=
            Finset.sum_congr rfl fun i _ ↦ hpow₁_C₁ i
          have hsum_succ : wittC₁Eval p x₁ +
              ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + ((i + 1 : ℕ) : K₄)) =
              ∑ i ∈ Finset.range (j + 1), wittC₁Eval p (x₁ + i) := by
            rw [Finset.sum_range_succ' (fun i ↦ wittC₁Eval p (x₁ + i)) j, Nat.cast_zero,
              add_zero, add_comm]
          rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_add,
            eq_add_of_sub_eq' hσ₁x₃, map_mul, map_mul, map_natCast, aut_map_zmodCast4 g₁ a₀,
            sub_eq_zero.mp hσ₁x₂, map_mul, aut_map_zmodCast4 g₁ a₁, map_sum, hsum_shift]
          calc x₃ + ((ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁) +
                (j : K₄) * ((ZMod.cast a₀ : K₄) * x₂) +
                (ZMod.cast a₁ : K₄) *
                  ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + ((i + 1 : ℕ) : K₄))
              = x₃ + ((j + 1 : ℕ) : K₄) * ((ZMod.cast a₀ : K₄) * x₂) +
                  (ZMod.cast a₁ : K₄) * (wittC₁Eval p x₁ +
                    ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + ((i + 1 : ℕ) : K₄))) := by
                  push_cast; ring
            _ = _ := by rw [hsum_succ]
      have hterm : ∀ j : ℕ, (g₁ ^ j) ((ZMod.cast b₃ : K₄) * x₃) =
          (ZMod.cast b₃ : K₄) * x₃ + (j : K₄) * ((ZMod.cast b₃ : K₄) *
            ((ZMod.cast a₀ : K₄) * x₂)) := fun j ↦ by
        rw [map_mul, aut_map_zmodCast4 (g₁ ^ j) b₃, hstep j]
        have ha₁b₃ : (ZMod.cast b₃ : K₄) * (ZMod.cast a₁ : K₄) = 0 := by
          rw [mul_comm]; exact zmodCast_mul_eq_zero_of_mul_eq_zero hab
        calc (ZMod.cast b₃ : K₄) * (x₃ + (j : K₄) * ((ZMod.cast a₀ : K₄) * x₂) +
                (ZMod.cast a₁ : K₄) * ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + i))
            = (ZMod.cast b₃ : K₄) * x₃ + (j : K₄) * ((ZMod.cast b₃ : K₄) *
                ((ZMod.cast a₀ : K₄) * x₂)) +
              ((ZMod.cast b₃ : K₄) * (ZMod.cast a₁ : K₄)) *
                ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + i) := by ring
          _ = _ := by rw [ha₁b₃, zero_mul, add_zero]
      have hsum_nat : (∑ j ∈ Finset.range p, (j : K₄)) = 0 := by
        have htwo : (2 : K₄) ≠ 0 := by
          intro h2
          have hdvd := (CharP.cast_eq_zero_iff K₄ p 2).mp h2
          have hp_ge3 : 3 ≤ p := by
            rcases hp_prime.eq_two_or_odd with rfl | hodd
            · exact (hp rfl).elim
            · have h2p := hp_prime.two_le; omega
          have hle := Nat.le_of_dvd (by decide) hdvd
          omega
        have hdiv : 2 * (p * (p - 1) / 2) = p * (p - 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
        have hid : (2 : K₄) * ∑ j ∈ Finset.range p, (j : K₄) = (p : K₄) * ((p : K₄) - 1) := by
          rw [← Nat.cast_ofNat, ← Nat.cast_sum, Finset.sum_range_id, ← Nat.cast_mul, hdiv]
          cases p with
          | zero => exact (hp_prime.ne_zero rfl).elim
          | succ p' => push_cast; ring
        rw [CharP.cast_eq_zero K₄ p, zero_mul] at hid
        exact (mul_eq_zero.mp hid).resolve_left htwo
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, CharP.cast_eq_zero K₄ p, zero_mul, zero_add,
        ← Finset.sum_mul, hsum_nat, zero_mul]
    calc ∑ j ∈ Finset.range p, (g₁ ^ j) A₀
        = (∑ j ∈ Finset.range p, (g₁ ^ j) A) -
            (∑ j ∈ Finset.range p, (g₁ ^ j) ((ZMod.cast b₀ : K₄) * x₂)) -
            ∑ j ∈ Finset.range p, (g₁ ^ j) ((ZMod.cast b₃ : K₄) * x₃) := by
          simp only [A₀, map_sub, Finset.sum_sub_distrib]
      _ = (ZMod.cast b₁ : K₄) := by rw [hsumA, hsum_b₀x₂, hsum_b₃x₃, sub_zero, sub_zero]
  let u₁ : K₄ := A₀ - (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁
  have hu₁_H₂₃₄ : u₁ ∈ IntermediateField.fixedField H₂₃₄ := by
    refine IntermediateField.sub_mem _ hA₀_H₂₃₄ ?_
    refine IntermediateField.mul_mem _ ?_ ?_
    · rw [mem_fixedField_closure_iff]
      intro τ _
      exact aut_map_zmodCast4 τ b₁
    · rw [mem_fixedField_closure_iff]
      intro τ hτ
      rcases Set.mem_insert_iff.mp hτ with rfl | hτ
      · exact aut_wittC₁Eval_fix g₂ hx₁_fix.1
      · rcases Set.mem_insert_iff.mp hτ with rfl | hτ
        · exact aut_wittC₁Eval_fix g₃ hx₁_fix.2.1
        · rw [Set.mem_singleton_iff.mp hτ]
          exact aut_wittC₁Eval_fix g₄ hx₁_fix.2.2
  have hG_gen : (⊤ : Subgroup Gal(K₄/K₀)) =
      Subgroup.closure (insert g₁ (H₂₃₄ : Set Gal(K₄/K₀))) := by
    rw [closure_insert_closure_three4]
    exact (closure_symm_σ₁_σ₂_σ₃_σ₄ φ).symm
  have hG_quot : Nat.card (⊤ : Subgroup Gal(K₄/K₀)) / Nat.card H₂₃₄ = p := by
    rw [Subgroup.card_top, IsGalois.card_aut_eq_finrank K₀ K₄, hdeg, hH₂₃₄_card,
      show p ^ 4 = p * p ^ 3 by ring, Nat.mul_div_cancel _ (pow_pos hp_prime.pos 3)]
  have hsum_u₁ : ∑ j ∈ Finset.range (Nat.card (⊤ : Subgroup Gal(K₄/K₀)) / Nat.card H₂₃₄),
      (g₁ ^ j) u₁ = 0 := by
    rw [hG_quot]
    have hsum_C₁ : ∑ j ∈ Finset.range p, (g₁ ^ j) ((ZMod.cast b₁ : K₄) * wittC₁Eval p x₁) =
        (ZMod.cast b₁ : K₄) := by
      have hterm (j : ℕ) : (g₁ ^ j) ((ZMod.cast b₁ : K₄) * wittC₁Eval p x₁) =
          (ZMod.cast b₁ : K₄) * (g₁ ^ j) (wittC₁Eval p x₁) := by
        rw [map_mul, aut_map_zmodCast4 (g₁ ^ j) b₁]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
        sum_pow_aut_wittC₁Eval_eq_one g₁ hσ₁x₁, mul_one]
    have hexp : ∑ j ∈ Finset.range p, (g₁ ^ j) u₁ =
        (∑ j ∈ Finset.range p, (g₁ ^ j) A₀) -
          ∑ j ∈ Finset.range p, (g₁ ^ j) ((ZMod.cast b₁ : K₄) * wittC₁Eval p x₁) := by
      simp only [u₁, map_sub, Finset.sum_sub_distrib]
    rw [hexp, hsum_A₀, hsum_C₁, sub_self]
  obtain ⟨k₁, hk₁_H₂₃₄, hg₁k₁⟩ := exists_mem_fixedField_aut_sub_eq (le_top : H₂₃₄ ≤ ⊤)
    (fun n hn m _ ↦ hH₂₃₄_norm.conj_mem n hn m) (Subgroup.mem_top g₁) hG_gen hu₁_H₂₃₄ hsum_u₁
  have hk₁_fix : g₂ k₁ = k₁ ∧ g₃ k₁ = k₁ ∧ g₄ k₁ = k₁ := by
    have hall := (mem_fixedField_closure_iff {g₂, g₃, g₄} k₁).mp hk₁_H₂₃₄
    exact ⟨hall g₂ (by simp), hall g₃ (by simp), hall g₄ (by simp)⟩
  let x₄ : K₄ := x₄₀ - k₁
  have hg₄x₄ : g₄ x₄ - x₄ = 1 := by
    dsimp [x₄]; rw [map_sub, hk₁_fix.2.2]; linear_combination hg₄x₄₀
  have hg₃x₄ : g₃ x₄ - x₄ = 0 := by
    dsimp [x₄]; rw [map_sub, hg₃x₄₀, hk₁_fix.2.1, sub_self]
  have hg₂x₄ : g₂ x₄ - x₄ = (ZMod.cast b₂ : K₄) * wittC₁Eval p x₂ := by
    dsimp [x₄]; rw [map_sub, hk₁_fix.1]; linear_combination hg₂x₄₀
  have hg₁x₄ : g₁ x₄ - x₄ =
      (ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
        (ZMod.cast b₃ : K₄) * x₃ := by
    have hcalc : g₁ x₄ - x₄ = A - (g₁ k₁ - k₁) := by dsimp [x₄, A]; rw [map_sub]; ring
    rw [hcalc, hg₁k₁]; dsimp [u₁, A₀]; ring
  have hk₁_K₃ : k₁ ∈ K₃ := by
    have hK₁_le : IntermediateField.fixedField H₂₃₄ ≤ K₃ := by
      rw [← hK₁]
      exact le_sup_left.trans le_sup_left
    exact hK₁_le hk₁_H₂₃₄
  have hx₄₀_mem_adj : x₄₀ ∈ K₃ ⊔ K₀⟮x₄⟯ := by
    have hx₄_mem : x₄ ∈ K₃ ⊔ K₀⟮x₄⟯ :=
      (le_sup_right : K₀⟮x₄⟯ ≤ K₃ ⊔ K₀⟮x₄⟯) (IntermediateField.mem_adjoin_simple_self K₀ x₄)
    have hk₁_mem : k₁ ∈ K₃ ⊔ K₀⟮x₄⟯ := (le_sup_left : K₃ ≤ K₃ ⊔ K₀⟮x₄⟯) hk₁_K₃
    simpa [x₄] using (K₃ ⊔ K₀⟮x₄⟯).add_mem hx₄_mem hk₁_mem
  have htop_x₄ : IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ := by
    have hle : K₃ ⊔ K₀⟮x₄₀⟯ ≤ K₃ ⊔ K₀⟮x₄⟯ := by
      refine sup_le le_sup_left ?_
      rw [IntermediateField.adjoin_simple_le_iff]
      exact hx₄₀_mem_adj
    have hsup : K₃ ⊔ K₀⟮x₄⟯ = ⊤ := eq_top_iff.mpr (htop_x₄₀ ▸ hle)
    rw [Set.insert_eq, Set.insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      IntermediateField.adjoin_union, IntermediateField.adjoin_union, ← sup_assoc, ← sup_assoc]
    exact hsup
  let P : K₄ :=
    (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
      (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ +
      (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
      (ZMod.cast b₃ : K₄) *
        ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
          algebraMap K₀ K₄ β₃ * x₁)
  let B : K₄ := x₄ ^ p - x₄
  let diff : K₄ := B - P
  have hwp_comm : ∀ (σ : Gal(K₄/K₀)) (y : K₄),
      σ (y ^ p - y) = (σ y - y) ^ p - (σ y - y) + (y ^ p - y) := by
    intro σ y
    have h := aut_sub_pow_sub_self p σ y
    exact eq_add_of_sub_eq h
  have zmod_pow_p : ∀ c : ZMod p, (ZMod.cast c : K₄) ^ p = (ZMod.cast c : K₄) := fun c ↦ by
    rw [← ZMod.cast_pow' c p, ZMod.pow_card]
  have hg₄diff : g₄ diff = diff := by
    have hB : g₄ B = B := by
      dsimp [B]
      rw [hwp_comm g₄ x₄, hg₄x₄, one_pow, sub_self, zero_add]
    have hP : g₄ P = P := by
      dsimp [P]
      simp only [map_add, map_mul, aut_map_zmodCast4 g₄, g₄.commutes, hx₁_fix.2.2,
        aut_wittD₁Eval_fix g₄ hx₁_fix.2.2, aut_wittD₁Eval_fix g₄ hx₂_fix.2,
        aut_binomTwoEval_fix g₄ hx₁_fix.2.2]
    dsimp [diff]; rw [map_sub, hB, hP]
  have hg₃diff : g₃ diff = diff := by
    have hB : g₃ B = B := by
      dsimp [B]
      rw [hwp_comm g₃ x₄, hg₃x₄, zero_pow hp_prime.ne_zero, sub_self, zero_add]
    have hP : g₃ P = P := by
      dsimp [P]
      simp only [map_add, map_mul, aut_map_zmodCast4 g₃, g₃.commutes, hx₁_fix.2.1,
        aut_wittD₁Eval_fix g₃ hx₁_fix.2.1, aut_wittD₁Eval_fix g₃ hx₂_fix.1,
        aut_binomTwoEval_fix g₃ hx₁_fix.2.1]
    dsimp [diff]; rw [map_sub, hB, hP]
  have hg₂diff : g₂ diff = diff := by
    have hB : g₂ B - B =
        (ZMod.cast b₂ : K₄) * (g₂ (wittD₁Eval p x₂) - wittD₁Eval p x₂) := by
      dsimp [B]
      rw [hwp_comm g₂ x₄, hg₂x₄, sub_pow_char, mul_pow, zmod_pow_p,
        aut_wittD₁Eval_shift g₂ hwp₂ hσ₂x₂]
      ring
    have hP : g₂ P - P =
        (ZMod.cast b₂ : K₄) * (g₂ (wittD₁Eval p x₂) - wittD₁Eval p x₂) := by
      dsimp [P]
      simp only [map_add, map_mul, aut_map_zmodCast4 g₂, g₂.commutes, hx₁_fix.1,
        aut_wittD₁Eval_fix g₂ hx₁_fix.1, aut_binomTwoEval_fix g₂ hx₁_fix.1]
      ring
    dsimp [diff]; rw [map_sub]; linear_combination hB - hP
  have hg₁diff : g₁ diff = diff := by
    have hB : g₁ B - B =
        ((ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂) +
        (ZMod.cast b₁ : K₄) * (g₁ (wittD₁Eval p x₁) - wittD₁Eval p x₁) +
        (ZMod.cast b₃ : K₄) *
          ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ + algebraMap K₀ K₄ β₃) := by
      dsimp [B]
      rw [hwp_comm g₁ x₄, hg₁x₄]
      have hpow :
          ((ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
            (ZMod.cast b₃ : K₄) * x₃) ^ p =
          (ZMod.cast b₀ : K₄) * x₂ ^ p + (ZMod.cast b₁ : K₄) * (wittC₁Eval p x₁) ^ p +
            (ZMod.cast b₃ : K₄) * x₃ ^ p := by
        rw [add_pow_char, add_pow_char, mul_pow, mul_pow, mul_pow, zmod_pow_p,
          zmod_pow_p, zmod_pow_p]
      have ha₁b₃ : (ZMod.cast b₃ : K₄) * (ZMod.cast a₁ : K₄) = 0 := by
        rw [mul_comm]; exact zmodCast_mul_eq_zero_of_mul_eq_zero hab
      have hwp₂' : x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂ := hwp₂
      have hwp₃' : x₃ ^ p - x₃ =
          (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
            (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ := hwp₃
      have hD₁ := aut_wittD₁Eval_shift g₁ hwp₁ hσ₁x₁
      have hzero : (ZMod.cast b₃ : K₄) * (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ = 0 := by
        rw [ha₁b₃, zero_mul]
      calc ((ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
              (ZMod.cast b₃ : K₄) * x₃) ^ p -
              ((ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
              (ZMod.cast b₃ : K₄) * x₃) + B - B
          = (ZMod.cast b₀ : K₄) * x₂ ^ p - (ZMod.cast b₀ : K₄) * x₂ +
              ((ZMod.cast b₁ : K₄) * (wittC₁Eval p x₁) ^ p -
                (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁) +
              ((ZMod.cast b₃ : K₄) * x₃ ^ p - (ZMod.cast b₃ : K₄) * x₃) := by
            rw [hpow]; ring
        _ = (ZMod.cast b₀ : K₄) * (x₂ ^ p - x₂) +
              (ZMod.cast b₁ : K₄) * ((wittC₁Eval p x₁) ^ p - wittC₁Eval p x₁) +
              (ZMod.cast b₃ : K₄) * (x₃ ^ p - x₃) := by ring
        _ = ((ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂) +
              (ZMod.cast b₁ : K₄) * (g₁ (wittD₁Eval p x₁) - wittD₁Eval p x₁) +
              (ZMod.cast b₃ : K₄) *
                ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ + algebraMap K₀ K₄ β₃) +
              ((ZMod.cast b₃ : K₄) * (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁) := by
            rw [hwp₂', ← hD₁, hwp₃']; ring
        _ = _ := by rw [hzero, add_zero]
    have hP : g₁ P - P =
        ((ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂) +
        (ZMod.cast b₁ : K₄) * (g₁ (wittD₁Eval p x₁) - wittD₁Eval p x₁) +
        (ZMod.cast b₃ : K₄) *
          ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ + algebraMap K₀ K₄ β₃) := by
      dsimp [P]
      have h1x₁ : g₁ x₁ = x₁ + 1 := eq_add_of_sub_eq' hσ₁x₁
      have h1x₂ : g₁ x₂ = x₂ := sub_eq_zero.mp hσ₁x₂
      have h1D₂ : g₁ (wittD₁Eval p x₂) = wittD₁Eval p x₂ := aut_wittD₁Eval_fix g₁ h1x₂
      have h1bin : g₁ (binomTwoEval p x₁) = binomTwoEval p x₁ + x₁ :=
        aut_binomTwoEval_add_one hp g₁ hσ₁x₁
      simp only [map_add, map_mul, aut_map_zmodCast4 g₁, g₁.commutes, h1x₁, h1D₂, h1bin]
      ring
    dsimp [diff]; rw [map_sub]; linear_combination hB - hP
  have hdiff_bot : diff ∈ (⊥ : IntermediateField K₀ K₄) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro τ
    have hτ : τ ∈ Subgroup.closure {g₁, g₂, g₃, g₄} := by
      rw [closure_symm_σ₁_σ₂_σ₃_σ₄ φ]; exact Subgroup.mem_top τ
    induction hτ using Subgroup.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hg₁diff
      · rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact hg₂diff
        · rcases Set.mem_insert_iff.mp hx with rfl | hx
          · exact hg₃diff
          · rw [Set.mem_singleton_iff.mp hx]; exact hg₄diff
    | one => rfl
    | mul u v _ _ ihu ihv => rw [AlgEquiv.mul_apply, ihv, ihu]
    | inv u _ ihu =>
      calc u⁻¹ diff = u⁻¹ (u diff) := by rw [ihu]
        _ = diff := u.symm_apply_apply diff
  obtain ⟨β₄, hβ₄⟩ := IntermediateField.mem_bot.mp hdiff_bot
  refine ⟨x₄, β₄, htop_x₄, hg₄x₄, hg₃x₄, hg₂x₄, hg₁x₄, ?_⟩
  have hsub_eq : x₄ ^ p - x₄ - P = algebraMap K₀ K₄ β₄ := hβ₄.symm
  linear_combination hsub_eq

private noncomputable def autQuotientIsoDegreeP3 {K₀ K₄ : Type*} [Field K₀] [Field K₄]
    [Algebra K₀ K₄] {p : ℕ} [IsGalois K₀ K₄] [FiniteDimensional K₀ K₄]
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (φ : Gal(K₄/K₀) ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)
    (hN₄ : (Subgroup.zpowers (φ.symm (DegreeP4Group.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃))).Normal) :
    Gal(IntermediateField.fixedField
      (Subgroup.zpowers (φ.symm (DegreeP4Group.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)))/K₀) ≃*
      DegreeP3Group p a₀ a₁ := by
  let N₄ := Subgroup.zpowers (φ.symm (DegreeP4Group.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃))
  let q₁ : Gal(K₄/K₀) ⧸ N₄ ≃* Gal(IntermediateField.fixedField N₄/K₀) :=
    IsGalois.normalAutEquivQuotient N₄
  let q₂ := DegreeP4Group.quotientZPowersσ₄MulEquiv p a₀ a₁ b₀ b₁ b₂ b₃
  have hmap_N₄ : N₄.map (φ : Gal(K₄/K₀) →* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) =
      Subgroup.zpowers (DegreeP4Group.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) := by
    dsimp [N₄]
    rw [MonoidHom.map_zpowers]
    simp
  have : (Subgroup.zpowers (DegreeP4Group.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)).Normal :=
    Subgroup.normal_of_le_center
      (Subgroup.zpowers_le.mpr (DegreeP4Group.σ₄_mem_center p a₀ a₁ b₀ b₁ b₂ b₃))
  exact q₁.symm.trans ((QuotientGroup.congr N₄ _ φ hmap_N₄).trans q₂)

private lemma autQuotientIsoDegreeP3_symm_of {K₀ K₄ : Type*} [Field K₀] [Field K₄]
    [Algebra K₀ K₄] {p : ℕ} [IsGalois K₀ K₄] [FiniteDimensional K₀ K₄]
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (φ : Gal(K₄/K₀) ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)
    (hN₄ : (Subgroup.zpowers (φ.symm (DegreeP4Group.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃))).Normal) (i : Fin 3) :
    (autQuotientIsoDegreeP3 φ hN₄).symm (PresentedGroup.of i) =
      AlgEquiv.restrictNormalHom
        (IntermediateField.fixedField
          (Subgroup.zpowers (φ.symm (DegreeP4Group.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃))))
        (φ.symm (if i = 0 then DegreeP4Group.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃
                 else if i = 1 then DegreeP4Group.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃
                 else DegreeP4Group.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)) := by
  let N₄ := Subgroup.zpowers (φ.symm (DegreeP4Group.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃))
  let K₃ := IntermediateField.fixedField N₄
  let q₁ : Gal(K₄/K₀) ⧸ N₄ ≃* Gal(K₃/K₀) := IsGalois.normalAutEquivQuotient N₄
  let q₂ := DegreeP4Group.quotientZPowersσ₄MulEquiv p a₀ a₁ b₀ b₁ b₂ b₃
  have hmap_N₄ : N₄.map (φ : Gal(K₄/K₀) →* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) =
      Subgroup.zpowers (DegreeP4Group.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) := by
    dsimp [N₄]; rw [MonoidHom.map_zpowers]; simp
  have : (Subgroup.zpowers (DegreeP4Group.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)).Normal :=
    Subgroup.normal_of_le_center
      (Subgroup.zpowers_le.mpr (DegreeP4Group.σ₄_mem_center p a₀ a₁ b₀ b₁ b₂ b₃))
  fin_cases i
  · change q₁ ((QuotientGroup.congr N₄ _ φ hmap_N₄).symm (q₂.symm (.σ₁ p a₀ a₁))) = _
    have hq₂ : q₂ (QuotientGroup.mk (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) = .σ₁ p a₀ a₁ :=
      DegreeP4Group.quotientZPowersσ₄MulEquiv_mk_σ₁ p a₀ a₁ b₀ b₁ b₂ b₃
    rw [← hq₂, q₂.symm_apply_apply]
    have hc : QuotientGroup.congr N₄ _ φ hmap_N₄
        (QuotientGroup.mk (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃))) =
        QuotientGroup.mk (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) := by
      simp
    rw [← hc, MulEquiv.symm_apply_apply]
    rfl
  · change q₁ ((QuotientGroup.congr N₄ _ φ hmap_N₄).symm (q₂.symm (.σ₂ p a₀ a₁))) = _
    have hq₂ : q₂ (QuotientGroup.mk (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) = .σ₂ p a₀ a₁ :=
      DegreeP4Group.quotientZPowersσ₄MulEquiv_mk_σ₂ p a₀ a₁ b₀ b₁ b₂ b₃
    rw [← hq₂, q₂.symm_apply_apply]
    have hc : QuotientGroup.congr N₄ _ φ hmap_N₄
        (QuotientGroup.mk (φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃))) =
        QuotientGroup.mk (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) := by
      simp
    rw [← hc, MulEquiv.symm_apply_apply]
    rfl
  · change q₁ ((QuotientGroup.congr N₄ _ φ hmap_N₄).symm (q₂.symm (.σ₃ p a₀ a₁))) = _
    have hq₂ : q₂ (QuotientGroup.mk (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)) = .σ₃ p a₀ a₁ :=
      DegreeP4Group.quotientZPowersσ₄MulEquiv_mk_σ₃ p a₀ a₁ b₀ b₁ b₂ b₃
    rw [← hq₂, q₂.symm_apply_apply]
    have hc : QuotientGroup.congr N₄ _ φ hmap_N₄
        (QuotientGroup.mk (φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃))) =
        QuotientGroup.mk (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) := by
      simp
    rw [← hc, MulEquiv.symm_apply_apply]
    rfl

/-- Forward Artin–Schreier characterization for an arbitrary degree-$p^4$ Galois extension
$K_4 / K_0$ in odd prime characteristic $p$ with
$\mathrm{Gal}(K_4 / K_0) \simeq_* G_{\vec{a},\vec{b}}$: there exist generators $x_1, x_2, x_3,
x_4 \in K_4$ and coefficients $\beta_1, \beta_2, \beta_3, \beta_4 \in K_0$ satisfying all four
Artin–Schreier equations and the canonical Galois actions. -/
theorem theorem_3_1_forward {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP K₀ p] [IsGalois K₀ K₄]
    (hdeg : Module.finrank K₀ K₄ = p ^ 4) {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p}
    (φ : Gal(K₄/K₀) ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :
    have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
    ∃ (x₁ x₂ x₃ x₄ : K₄) (β₁ β₂ β₃ β₄ : K₀),
      IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ ∧
      x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁ ∧
      x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂ ∧
      x₃ ^ p - x₃ =
        (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ ∧
      x₄ ^ p - x₄ =
        (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ +
          (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
          (ZMod.cast b₃ : K₄) *
            ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
              algebraMap K₀ K₄ β₃ * x₁) +
          algebraMap K₀ K₄ β₄ ∧
      (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₁ - x₁ = 1 ∧
      (φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) x₂ - x₂ = 1 ∧
      (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₂ - x₂ = 0 ∧
      (φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)) x₃ - x₃ = 1 ∧
      (φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) x₃ - x₃ = 0 ∧
      (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₃ - x₃ =
        (ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁ ∧
      (φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ = 1 ∧
      (φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ = 0 ∧
      (φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ =
        (ZMod.cast b₂ : K₄) * wittC₁Eval p x₂ ∧
      (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ =
        (ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
          (ZMod.cast b₃ : K₄) * x₃ := by
  have hp_prime : p.Prime := Fact.out
  let _ : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
  let _ : FiniteDimensional K₀ K₄ := Module.finite_of_finrank_pos (hdeg ▸ pow_pos hp_prime.pos 4)
  have hab : a₁ * b₃ = 0 := by
    refine (DegreeP4Group.natCard_eq_pow_four_iff hp a₀ a₁ b₀ b₁ b₂ b₃).mp ?_
    rw [← Nat.card_congr φ.toEquiv, IsGalois.card_aut_eq_finrank K₀ K₄, hdeg]
  let g₁ : Gal(K₄/K₀) := φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)
  let g₂ : Gal(K₄/K₀) := φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)
  let g₃ : Gal(K₄/K₀) := φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)
  let g₄ : Gal(K₄/K₀) := φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)
  let N₄ : Subgroup Gal(K₄/K₀) := Subgroup.zpowers g₄
  have hN₄_norm : N₄.Normal := by
    have hcenter : g₄ ∈ Subgroup.center Gal(K₄/K₀) := by
      rw [Subgroup.mem_center_iff]
      intro τ
      have hc := Subgroup.mem_center_iff.mp (DegreeP4Group.σ₄_mem_center p a₀ a₁ b₀ b₁ b₂ b₃) (φ τ)
      exact φ.injective (by simpa [g₄] using hc)
    exact Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hcenter)
  let K₃ := IntermediateField.fixedField N₄
  have hK₃_gal : IsGalois K₀ K₃ := IsGalois.of_fixedField_normal_subgroup N₄
  have hK₃_deg : Module.finrank K₀ K₃ = p ^ 3 := by
    have hmul := Module.finrank_mul_finrank K₀ K₃ K₄
    have hcard : Module.finrank K₃ K₄ = p :=
      (IntermediateField.finrank_fixedField_eq_card N₄).trans (natCard_zpowers_symm_σ₄ hp hab φ)
    rw [hcard, hdeg] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp_prime.pos (hmul.trans (by ring))
  let ψ : Gal(K₃/K₀) ≃* DegreeP3Group p a₀ a₁ := autQuotientIsoDegreeP3 φ hN₄_norm
  have hg₁_res : AlgEquiv.restrictNormalHom K₃ g₁ = ψ.symm (.σ₁ p a₀ a₁) :=
    (autQuotientIsoDegreeP3_symm_of φ hN₄_norm 0).symm
  have hg₂_res : AlgEquiv.restrictNormalHom K₃ g₂ = ψ.symm (.σ₂ p a₀ a₁) :=
    (autQuotientIsoDegreeP3_symm_of φ hN₄_norm 1).symm
  have hg₃_res : AlgEquiv.restrictNormalHom K₃ g₃ = ψ.symm (.σ₃ p a₀ a₁) :=
    (autQuotientIsoDegreeP3_symm_of φ hN₄_norm 2).symm
  obtain ⟨y₁, y₂, y₃, β₁, β₂, β₃, hK₁_K₃, hK₂_K₃, htop_K₃, hψ₁y₁, hψ₂y₁, hψ₃y₁, hψ₁y₂, hψ₂y₂,
      hψ₃y₂, hψ₃y₃, hψ₂y₃, hψ₁y₃, hwp₁, hwp₂, hwp₃⟩ :=
    proposition_2_2_forward (K₀ := K₀) (K₃ := K₃) hK₃_deg ψ
  let x₁ : K₄ := y₁
  let x₂ : K₄ := y₂
  let x₃ : K₄ := y₃
  have hact (g : Gal(K₄/K₀)) (y r : K₃)
      (h : (AlgEquiv.restrictNormalHom K₃ g) y = r) : g (y : K₄) = (r : K₄) := by
    rw [← AlgEquiv.restrictNormalHom_apply K₃ g y, h]
  have hsub (g : Gal(K₄/K₀)) (y d : K₃)
      (h : (AlgEquiv.restrictNormalHom K₃ g) y - y = d) : g (y : K₄) - (y : K₄) = (d : K₄) := by
    rw [← AlgEquiv.restrictNormalHom_apply K₃ g y]
    exact_mod_cast h
  have hσ₁x₁ : g₁ x₁ - x₁ = 1 := by
    have h1 := hsub g₁ y₁ 1 (hg₁_res ▸ hψ₁y₁)
    simpa [x₁] using h1
  have hσ₂x₂ : g₂ x₂ - x₂ = 1 := by
    have h1 := hsub g₂ y₂ 1 (hg₂_res ▸ hψ₂y₂)
    simpa [x₂] using h1
  have hσ₁x₂ : g₁ x₂ - x₂ = 0 := by
    have h1 := hsub g₁ y₂ 0 (hg₁_res ▸ hψ₁y₂)
    simpa [x₂] using h1
  have hσ₃x₃ : g₃ x₃ - x₃ = 1 := by
    have h1 := hsub g₃ y₃ 1 (hg₃_res ▸ hψ₃y₃)
    simpa [x₃] using h1
  have hσ₂x₃ : g₂ x₃ - x₃ = 0 := by
    have h1 := hsub g₂ y₃ 0 (hg₂_res ▸ hψ₂y₃)
    simpa [x₃] using h1
  have hσ₁x₃ : g₁ x₃ - x₃ = (ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁ := by
    let _ : CharP K₃ p := charP_of_injective_algebraMap (algebraMap K₀ K₃).injective p
    have h1 := hsub g₁ y₃ ((ZMod.cast a₀ : K₃) * y₂ + (ZMod.cast a₁ : K₃) * wittC₁Eval p y₁)
      (hg₁_res ▸ hψ₁y₃)
    have hcast :
        (((ZMod.cast a₀ : K₃) * y₂ + (ZMod.cast a₁ : K₃) * wittC₁Eval p y₁ : K₃) : K₄) =
        (ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁ := by
      have hval : K₃.val ((ZMod.cast a₀ : K₃) * y₂ + (ZMod.cast a₁ : K₃) * wittC₁Eval p y₁) =
          K₃.val.toRingHom ((ZMod.cast a₀ : K₃) * y₂ + (ZMod.cast a₁ : K₃) * wittC₁Eval p y₁) :=
        rfl
      change K₃.val ((ZMod.cast a₀ : K₃) * y₂ + (ZMod.cast a₁ : K₃) * wittC₁Eval p y₁) = _
      rw [hval]
      simp only [map_add, map_mul, RingHom.map_zmodCast K₃.val.toRingHom,
        map_wittC₁Eval p K₃.val.toRingHom]
      rfl
    exact h1.trans hcast
  have hwp₁' : x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁ := by
    have h := congrArg (fun z : K₃ ↦ (z : K₄)) hwp₁
    simpa [x₁] using h
  have hwp₂' : x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂ := by
    have h := congrArg (fun z : K₃ ↦ (z : K₄)) hwp₂
    simpa [x₂] using h
  have hwp₃' : x₃ ^ p - x₃ =
      (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
        (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ := by
    let _ : CharP K₃ p := charP_of_injective_algebraMap (algebraMap K₀ K₃).injective p
    have h := congrArg (fun z : K₃ ↦ (z : K₄)) hwp₃
    have hL : ((y₃ ^ p - y₃ : K₃) : K₄) = x₃ ^ p - x₃ := by rfl
    have hR : (((ZMod.cast a₀ : K₃) * algebraMap K₀ K₃ β₂ * y₁ +
        (ZMod.cast a₁ : K₃) * wittD₁Eval p y₁ + algebraMap K₀ K₃ β₃ : K₃) : K₄) =
        (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ := by
      have hval : K₃.val ((ZMod.cast a₀ : K₃) * algebraMap K₀ K₃ β₂ * y₁ +
          (ZMod.cast a₁ : K₃) * wittD₁Eval p y₁ + algebraMap K₀ K₃ β₃) =
          K₃.val.toRingHom ((ZMod.cast a₀ : K₃) * algebraMap K₀ K₃ β₂ * y₁ +
            (ZMod.cast a₁ : K₃) * wittD₁Eval p y₁ + algebraMap K₀ K₃ β₃) := rfl
      change K₃.val ((ZMod.cast a₀ : K₃) * algebraMap K₀ K₃ β₂ * y₁ +
        (ZMod.cast a₁ : K₃) * wittD₁Eval p y₁ + algebraMap K₀ K₃ β₃) = _
      rw [hval]
      simp only [map_add, map_mul, RingHom.map_zmodCast K₃.val.toRingHom,
        map_wittD₁Eval p K₃.val.toRingHom]
      rfl
    exact hL.symm.trans (h.trans hR)
  have hx₁_fix : g₂ x₁ = x₁ ∧ g₃ x₁ = x₁ ∧ g₄ x₁ = x₁ :=
    ⟨hact g₂ y₁ y₁ (hg₂_res.symm ▸ hψ₂y₁), hact g₃ y₁ y₁ (hg₃_res.symm ▸ hψ₃y₁),
      (mem_fixedField_zpowers_iff g₄ x₁).mp y₁.2⟩
  have hx₂_fix : g₃ x₂ = x₂ ∧ g₄ x₂ = x₂ :=
    ⟨hact g₃ y₂ y₂ (hg₃_res.symm ▸ hψ₃y₂), (mem_fixedField_zpowers_iff g₄ x₂).mp y₂.2⟩
  have hK₃_eq : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ = IntermediateField.fixedField N₄ := by
    have hlift : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ =
        K₃.lift (K₀⟮y₁⟯ ⊔ K₀⟮y₂⟯ ⊔ K₀⟮y₃⟯) := by
      rw [IntermediateField.lift_sup, IntermediateField.lift_sup]
      simp only [x₁, x₂, x₃, IntermediateField.lift_adjoin_simple]
    have htop' : K₀⟮y₁⟯ ⊔ K₀⟮y₂⟯ ⊔ K₀⟮y₃⟯ = ⊤ :=
      (sup_adjoin_three_eq_adjoin y₁ y₂ y₃).trans htop_K₃
    rw [hlift, htop', IntermediateField.lift_top]
  have hK₂_eq : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ = IntermediateField.fixedField (Subgroup.closure {g₃, g₄}) := by
    have hle : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ≤
        IntermediateField.fixedField (Subgroup.closure {g₃, g₄}) := by
      refine sup_le ?_ ?_ <;>
        rw [IntermediateField.adjoin_simple_le_iff, mem_fixedField_closure_iff]
      · intro τ hτ
        rcases Set.mem_insert_iff.mp hτ with rfl | hτ
        · exact hx₁_fix.2.1
        · rw [Set.mem_singleton_iff.mp hτ]; exact hx₁_fix.2.2
      · intro τ hτ
        rcases Set.mem_insert_iff.mp hτ with rfl | hτ
        · exact hx₂_fix.1
        · rw [Set.mem_singleton_iff.mp hτ]; exact hx₂_fix.2
    have hcard_R :
        Module.finrank K₀
          (IntermediateField.fixedField (Subgroup.closure {g₃, g₄})).toSubmodule = p ^ 2 := by
      change Module.finrank K₀
        ↥(IntermediateField.fixedField (Subgroup.closure {g₃, g₄})) = p ^ 2
      have hmul := Module.finrank_mul_finrank K₀
        ↥(IntermediateField.fixedField (Subgroup.closure {g₃, g₄})) K₄
      rw [IntermediateField.finrank_fixedField_eq_card,
        natCard_closure_symm_σ₃_σ₄ hp hab φ, hdeg] at hmul
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos 2) (hmul.trans (by ring))
    have hcard_L : Module.finrank K₀ (K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯).toSubmodule = p ^ 2 := by
      change Module.finrank K₀ ↥(K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯) = p ^ 2
      have h_sub : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ = K₃.lift (K₀⟮y₁⟯ ⊔ K₀⟮y₂⟯) := by
        rw [IntermediateField.lift_sup]; simp [x₁, x₂]
      rw [h_sub,
        (IntermediateField.liftAlgEquiv (K₀⟮y₁⟯ ⊔ K₀⟮y₂⟯)).symm.toLinearEquiv.finrank_eq]
      have hmul := Module.finrank_mul_finrank K₀ ↥(K₀⟮y₁⟯ ⊔ K₀⟮y₂⟯) K₃
      have hcard_z : Module.finrank ↥(K₀⟮y₁⟯ ⊔ K₀⟮y₂⟯) K₃ = p := by
        rw [hK₂_K₃, IntermediateField.finrank_fixedField_eq_card]
        have hz_eq : Subgroup.zpowers (ψ.symm (.σ₃ p a₀ a₁)) =
            (Subgroup.zpowers (.σ₃ p a₀ a₁)).map ψ.symm.toMonoidHom :=
          (MonoidHom.map_zpowers ψ.symm.toMonoidHom _).symm
        rw [hz_eq]
        exact (Nat.card_congr (ψ.symm.subgroupMap _).symm.toEquiv).trans
          (DegreeP3Group.natCard_zpowers_σ₃ p a₀ a₁)
      rw [hcard_z, hK₃_deg] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp_prime.pos (hmul.trans (by ring))
    exact intermediateField_eq_of_toSubmodule_eq4
      (Submodule.eq_of_le_of_finrank_eq hle (hcard_L.trans hcard_R.symm))
  have hK₁_eq : K₀⟮x₁⟯ = IntermediateField.fixedField (Subgroup.closure {g₂, g₃, g₄}) := by
    have hle : K₀⟮x₁⟯ ≤ IntermediateField.fixedField (Subgroup.closure {g₂, g₃, g₄}) := by
      rw [IntermediateField.adjoin_simple_le_iff, mem_fixedField_closure_iff]
      intro τ hτ
      rcases Set.mem_insert_iff.mp hτ with rfl | hτ
      · exact hx₁_fix.1
      · rcases Set.mem_insert_iff.mp hτ with rfl | hτ
        · exact hx₁_fix.2.1
        · rw [Set.mem_singleton_iff.mp hτ]; exact hx₁_fix.2.2
    have hcard_R :
        Module.finrank K₀
          (IntermediateField.fixedField (Subgroup.closure {g₂, g₃, g₄})).toSubmodule = p := by
      change Module.finrank K₀ ↥(IntermediateField.fixedField (Subgroup.closure {g₂, g₃, g₄})) = p
      have hmul := Module.finrank_mul_finrank K₀
        ↥(IntermediateField.fixedField (Subgroup.closure {g₂, g₃, g₄})) K₄
      rw [IntermediateField.finrank_fixedField_eq_card,
        natCard_closure_symm_σ₂_σ₃_σ₄ hp hab φ, hdeg] at hmul
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos 3) (hmul.trans (by ring))
    have hcard_L : Module.finrank K₀ (K₀⟮x₁⟯).toSubmodule = p := by
      change Module.finrank K₀ ↥K₀⟮x₁⟯ = p
      have hx₁_not : x₁ ∉ (⊥ : IntermediateField K₀ K₄) := by
        intro hx₁_bot
        have hfix := (IsGalois.mem_bot_iff_fixed x₁).mp hx₁_bot g₁
        rw [hfix, sub_self] at hσ₁x₁
        exact zero_ne_one hσ₁x₁
      have hbot : x₁ ^ p - x₁ ∈ (⊥ : IntermediateField K₀ K₄) :=
        hwp₁' ▸ (⊥ : IntermediateField K₀ K₄).algebraMap_mem β₁
      have hmul := finrank_sup_adjoin_eq_mul_of_notMem (⊥ : IntermediateField K₀ K₄) hbot hx₁_not
      rw [bot_sup_eq, IntermediateField.finrank_bot, one_mul] at hmul
      exact hmul
    exact intermediateField_eq_of_toSubmodule_eq4
      (Submodule.eq_of_le_of_finrank_eq hle (hcard_L.trans hcard_R.symm))
  obtain ⟨x₄, β₄, htop_x₄, hg₄x₄, hg₃x₄, hg₂x₄, hg₁x₄, hwp₄⟩ :=
    theorem_3_1_forward_of_generators hp hdeg φ hK₁_eq hK₂_eq hK₃_eq hσ₁x₁ hσ₂x₂ hσ₁x₂ hσ₃x₃
      hσ₂x₃ hσ₁x₃ hwp₁' hwp₂' hwp₃'
  exact ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htop_x₄, hwp₁', hwp₂', hwp₃', hwp₄, hσ₁x₁, hσ₂x₂,
    hσ₁x₂, hσ₃x₃, hσ₂x₃, hσ₁x₃, hg₄x₄, hg₃x₄, hg₂x₄, hg₁x₄⟩

end Papers.arxiv_2403_02442
