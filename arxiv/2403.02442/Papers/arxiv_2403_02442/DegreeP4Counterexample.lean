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
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Defs
public import Papers.arxiv_2403_02442.DegreeP4Presentation
public import Papers.arxiv_2403_02442.WittPolynomials

import PaperLib.FieldTheory.Galois.ArtinSchreier
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02442.ArtinSchreierScaffold
import Papers.arxiv_2403_02442.DegreeP3Extensions

/-!
# Counterexample to the Unconstrained Theorem 3.1 Converse When $a_1 b_3 \neq 0$

This module formalizes an explicit family of degree-$p^4$ Artin–Schreier towers over
$K_0 = \mathbb{F}_p(X)$ (for every odd prime $p$) satisfying all four Artin–Schreier equations
of Theorem 3.1 for $(a_0, a_1, b_0, b_1, b_2, b_3) = (0, 1, 0, 0, 0, 1)$ ($a_1 b_3 = 1 \neq 0$),
yet failing to be Galois over $K_0$ (while $\lvert G_{\vec{a},\vec{b}} \rvert = p^3$). All results
are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_02442.theorem_3_1_converse_counterexample_of_mul_ne_zero`: for every odd
  prime $p$, over $K_0 = \mathbb{F}_p(X)$, constructs $E_4 / K_0$ inside $\overline{K_0}$ with
  $[E_4 : K_0] = p^4$ and generators $x_1, x_2, x_3, x_4$ satisfying the Theorem 3.1
  Artin–Schreier equations for $(a_0, a_1, b_0, b_1, b_2, b_3) = (0, 1, 0, 0, 0, 1)$, such that
  $E_4 / K_0$ is not Galois and $\lvert G_{0,1,0,0,0,1} \rvert = p^3$.

## Source correspondence

* `GaloisResearchPaper.tex`:
  * Section 3, Theorem 3.1 converse boundary (lines 236--244, 268, 291--314 of
    `arXiv:2403.02442v1`): `theorem_3_1_converse_counterexample_of_mul_ne_zero`.

## Formalization Notes

* Section 3, Theorem 3.1 converse (lines 236--244 and 291--314 of
  `GaloisResearchPaper.tex`, `arXiv:2403.02442v1`): Theorem 3.1
  states the parameter bounds $a_0, a_1, b_0, b_1, b_3 \in \{0, 1\}$ and $b_2 \in \{0, 1, \alpha\}$
  without explicitly imposing $a_1 b_3 = 0$. When $a_1 = b_3 = 1$, the Artin–Schreier equations do
  not force $K_4 / K_0$ to be Galois: over $K_0 = \mathbb{F}_p(X)$, taking
  $\wp(x_1) = X$, $\wp(x_2) = X^{p+1}$, $\wp(x_3) = D_1(x_1) + X^{2p+1}$, and
  $\wp(x_4) = X^{2p+1} x_1$ produces a tower of degree $p^4$ satisfying the Theorem 3.1
  equations for $(0, 1, 0, 0, 0, 1)$ that is not Galois over $K_0$
  (`theorem_3_1_converse_counterexample_of_mul_ne_zero`).
-/

public section

open Polynomial IntermediateField

namespace Papers.arxiv_2403_02442

section CounterexampleHelpers

private lemma exists_artinSchreier_root_in_algClosure {p : ℕ} [Fact p.Prime]
    {K₀ : Type*} [Field K₀] [CharP K₀ p] (u : AlgebraicClosure K₀) :
    ∃ x : AlgebraicClosure K₀, x ^ p - x = u := by
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨x, hx⟩ :=
    Polynomial.exists_aeval_artinSchreier_eq_zero_of_isSepClosed (AlgebraicClosure K₀) hp_gt u
  exact ⟨x, (Polynomial.aeval_artinSchreier_eq_zero_iff p u x).mp hx⟩

private lemma cokerMk_ne_zero_of_linearIndependent {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [CharP F p] {ι : Type*} {v : ι → Field.ArtinSchreierCoker F p}
    (hli : LinearIndependent (ZMod p) v) (i : ι) : v i ≠ 0 :=
  hli.ne_zero i

private lemma linearIndependent_artinSchreierCokerMk_three (p : ℕ) [Fact p.Prime] :
    LinearIndependent (ZMod p)
      (fun i : Fin 3 ↦
        Field.artinSchreierCokerMk (RatFunc (ZMod p)) p
          ((RatFunc.X : RatFunc (ZMod p)) ^ (i.1 * p + 1))) :=
  (RatFunc.linearIndependent_artinSchreierCokerMk (ZMod p) p).comp
    (Fin.val : Fin 3 → ℕ) Fin.val_injective

private lemma aut_pow_sum_wittC₁Eval_of_add_one {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {p : ℕ} [Fact p.Prime] [CharP K₀ p] [CharP L p] (σ : Gal(L/K₀)) {x : L} (hx : σ x = x + 1) :
    (∑ j ∈ Finset.range p, (σ ^ j) (wittC₁Eval p x)) = 1 :=
  sum_pow_aut_wittC₁Eval_eq_one σ (sub_eq_iff_eq_add'.mpr hx)

private lemma zmodCast_eq_of_pow_sub_eq_zero {L : Type*} [Field L] {p : ℕ} [Fact p.Prime]
    [CharP L p] {y : L} (hy : y ^ p - y = 0) : ∃ c : ZMod p, y = (ZMod.cast c : L) := by
  have hp_pow : y ^ p = y := sub_eq_zero.mp hy
  rw [← Subfield.mem_bot_iff_pow_eq_self L p, ← ZMod.fieldRange_castHom_eq_bot p] at hp_pow
  obtain ⟨c, hc⟩ := hp_pow
  exact ⟨c, hc.symm⟩

private lemma aut_sub_pow_sub_eq {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (σ : Gal(L/K₀)) (y : L) :
    (σ y - y) ^ p - (σ y - y) = σ (y ^ p - y) - (y ^ p - y) := by
  rw [← aut_sub_pow_sub_self p σ y]

private lemma aut_zmodCast_fix {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {p : ℕ} [CharP L p] (σ : Gal(L/K₀)) (c : ZMod p) :
    σ (ZMod.cast c : L) = (ZMod.cast c : L) :=
  RingHom.map_zmodCast σ.toRingHom c

private lemma aut_sub_zmodCast_of_fix {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (σ : Gal(L/K₀)) {y b : L} (hb : σ b = b)
    (hy : y ^ p - y = b) : ∃ c : ZMod p, σ y = y + (ZMod.cast c : L) := by
  have hsub : (σ y - y) ^ p - (σ y - y) = 0 := by
    rw [aut_sub_pow_sub_eq, hy, hb, sub_self]
  obtain ⟨c, hc⟩ := zmodCast_eq_of_pow_sub_eq_zero hsub
  exact ⟨c, eq_add_of_sub_eq' hc⟩

private lemma E₂_no_wp_step {p : ℕ} [Fact p.Prime] {K₀ Ω : Type*} [Field K₀] [Field Ω]
    [CharP K₀ p] [Algebra K₀ Ω]
    {ξ₁ ξ₂ : Ω} {β₁ β₂ β₃ : K₀}
    (hξ₁ : ξ₁ ^ p - ξ₁ = algebraMap K₀ Ω β₁)
    (hξ₂ : ξ₂ ^ p - ξ₂ = algebraMap K₀ Ω β₂)
    (hξ₁_not : ξ₁ ∉ (⊥ : IntermediateField K₀ Ω))
    (hξ₂_not : ξ₂ ∉ K₀⟮ξ₁⟯) :
    let E₂ : IntermediateField K₀ Ω := K₀⟮ξ₁⟯ ⊔ K₀⟮ξ₂⟯
    let _ : CharP E₂ p := charP_of_injective_algebraMap (algebraMap K₀ E₂).injective p
    ∀ y : E₂, y ^ p - y ≠
      wittD₁Eval p (⟨ξ₁, (le_sup_left : K₀⟮ξ₁⟯ ≤ E₂)
        (IntermediateField.mem_adjoin_simple_self K₀ ξ₁)⟩ : E₂) + algebraMap K₀ E₂ β₃ := by
  intro E₂ _ y hy
  let E₁ : IntermediateField K₀ Ω := K₀⟮ξ₁⟯
  let _ : CharP E₁ p := charP_of_injective_algebraMap (algebraMap K₀ E₁).injective p
  have hp_prime : p.Prime := Fact.out
  have hξ₁_wp : ξ₁ ^ p - ξ₁ ∈ (⊥ : IntermediateField K₀ Ω) :=
    hξ₁ ▸ (⊥ : IntermediateField K₀ Ω).algebraMap_mem β₁
  have hdeg_E₁ : Module.finrank K₀ E₁ = p := by
    have h := finrank_sup_adjoin_eq_mul_of_notMem (⊥ : IntermediateField K₀ Ω) hξ₁_wp hξ₁_not
    rwa [bot_sup_eq, IntermediateField.finrank_bot, one_mul] at h
  have : FiniteDimensional K₀ E₁ := FiniteDimensional.of_finrank_pos
    (by change 0 < Module.finrank K₀ E₁; rw [hdeg_E₁]; exact hp_prime.pos)
  let ξ₁_E₁ : E₁ := ⟨ξ₁, IntermediateField.mem_adjoin_simple_self K₀ ξ₁⟩
  let ξ₁_E₂ : E₂ := ⟨ξ₁, (le_sup_left : E₁ ≤ E₂) (IntermediateField.mem_adjoin_simple_self K₀ ξ₁)⟩
  let ξ₂_E₂ : E₂ := ⟨ξ₂, (le_sup_right : K₀⟮ξ₂⟯ ≤ E₂)
    (IntermediateField.mem_adjoin_simple_self K₀ ξ₂)⟩
  have hξ₁_E₁_wp : ξ₁_E₁ ^ p - ξ₁_E₁ = algebraMap K₀ E₁ β₁ := Subtype.ext hξ₁
  have hξ₁_E₁_not : ξ₁_E₁ ∉ (⊥ : IntermediateField K₀ E₁) := fun hm ↦ by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
    exact hξ₁_not (IntermediateField.mem_bot.mpr ⟨c, congrArg E₁.val hc⟩)
  have hξ₁_E₁_top : (K₀⟮ξ₁_E₁⟯ : IntermediateField K₀ E₁) = ⊤ := by
    refine IntermediateField.lift_injective E₁ ?_
    rw [IntermediateField.lift_top, IntermediateField.lift_adjoin]
    have himg : (Subtype.val : E₁ → Ω) '' {ξ₁_E₁} = {ξ₁} := Set.image_singleton
    rw [himg]
  have hy₁_wp : (ξ₁_E₁ + 1) ^ p - (ξ₁_E₁ + 1) = algebraMap K₀ E₁ ((1 : Gal(K₀/K₀)) β₁) := by
    rw [add_pow_char, one_pow, add_sub_add_right_eq_sub, AlgEquiv.one_apply, hξ₁_E₁_wp]
  let τ₁ : Gal(E₁/K₀) :=
    liftAutArtinSchreier hξ₁_E₁_wp hξ₁_E₁_not hξ₁_E₁_top (1 : Gal(K₀/K₀)) hy₁_wp
  have hτ₁ξ₁ : τ₁ ξ₁_E₁ = ξ₁_E₁ + 1 :=
    liftAutArtinSchreier_gen hξ₁_E₁_wp hξ₁_E₁_not hξ₁_E₁_top (1 : Gal(K₀/K₀)) hy₁_wp
  let _ : Algebra E₁ E₂ := (IntermediateField.inclusion (le_sup_left : E₁ ≤ E₂)).toAlgebra
  have : IsScalarTower K₀ E₁ E₂ := IsScalarTower.of_algebraMap_eq' rfl
  have hξ₂_E₂_wp : ξ₂_E₂ ^ p - ξ₂_E₂ = algebraMap E₁ E₂ (algebraMap K₀ E₁ β₂) := Subtype.ext hξ₂
  have hξ₂_E₂_not : ξ₂_E₂ ∉ (⊥ : IntermediateField E₁ E₂) := fun hm ↦ by
    obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp hm
    exact hξ₂_not ((show ξ₂ = e.1 from (congrArg E₂.val he).symm) ▸ e.2)
  have hξ₂_E₂_top : (E₁⟮ξ₂_E₂⟯ : IntermediateField E₁ E₂) = ⊤ :=
    adjoin_simple_sup_eq_top E₁ ξ₂
  have hy₂_wp : ξ₂_E₂ ^ p - ξ₂_E₂ = algebraMap E₁ E₂ (τ₁ (algebraMap K₀ E₁ β₂)) := by
    rw [τ₁.commutes β₂, hξ₂_E₂_wp]
  let τ₂ : Gal(E₂/K₀) :=
    liftAutArtinSchreier hξ₂_E₂_wp hξ₂_E₂_not hξ₂_E₂_top τ₁ hy₂_wp
  have hτ₂_alg : ∀ e : E₁, τ₂ (algebraMap E₁ E₂ e) = algebraMap E₁ E₂ (τ₁ e) :=
    liftAutArtinSchreier_algebraMap hξ₂_E₂_wp hξ₂_E₂_not hξ₂_E₂_top τ₁ hy₂_wp
  have hτ₂ξ₁ : τ₂ ξ₁_E₂ = ξ₁_E₂ + 1 := by
    change τ₂ (algebraMap E₁ E₂ ξ₁_E₁) = algebraMap E₁ E₂ ξ₁_E₁ + 1
    rw [hτ₂_alg, hτ₁ξ₁, map_add, map_one]
  have hτ₂ξ₂ : τ₂ ξ₂_E₂ = ξ₂_E₂ :=
    liftAutArtinSchreier_gen hξ₂_E₂_wp hξ₂_E₂_not hξ₂_E₂_top τ₁ hy₂_wp
  have htop_E₂ : IntermediateField.adjoin K₀ ({ξ₁_E₂, ξ₂_E₂} : Set E₂) = ⊤ := by
    refine IntermediateField.lift_injective E₂ ?_
    rw [IntermediateField.lift_top, IntermediateField.lift_adjoin]
    have himg : (Subtype.val : E₂ → Ω) '' {ξ₁_E₂, ξ₂_E₂} = {ξ₁, ξ₂} := by
      ext z; simp [ξ₁_E₂, ξ₂_E₂]
    rw [himg, ← sup_adjoin_two_eq_adjoin]
  have hτ₂_ord : τ₂ ^ p = 1 := by
    refine algEquiv_ext_of_adjoin_two htop_E₂ ?_ ?_
    · have hsub1 : τ₂ ξ₁_E₂ - ξ₁_E₂ = 1 := sub_eq_iff_eq_add'.mpr hτ₂ξ₁
      rw [aut_pow_apply_of_sub_eq_one hsub1 p, CharP.cast_eq_zero E₂ p, add_zero,
        AlgEquiv.one_apply]
    · have hpow2 : ∀ k : ℕ, (τ₂ ^ k) ξ₂_E₂ = ξ₂_E₂ := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hτ₂ξ₂]
      exact hpow2 p
  have hwp_diff : (τ₂ y - y) ^ p - (τ₂ y - y) = (wittC₁Eval p ξ₁_E₂) ^ p - wittC₁Eval p ξ₁_E₂ := by
    rw [aut_sub_pow_sub_eq]
    have hmap : τ₂ (y ^ p - y) = wittD₁Eval p (ξ₁_E₂ + 1) + algebraMap K₀ E₂ β₃ := by
      rw [hy, map_add, τ₂.commutes β₃]
      change τ₂.toRingHom (wittD₁Eval p ξ₁_E₂) + _ = _
      rw [map_wittD₁Eval p τ₂.toRingHom]
      change wittD₁Eval p (τ₂ ξ₁_E₂) + _ = _
      rw [hτ₂ξ₁]
    rw [hmap, hy]
    have hD₁ : wittD₁Eval p (ξ₁_E₂ + 1) - wittD₁Eval p ξ₁_E₂ =
        (wittC₁Eval p ξ₁_E₂) ^ p - wittC₁Eval p ξ₁_E₂ := by
      have h := wp_wittC₁Eval p ξ₁_E₂
      linear_combination -h
    linear_combination hD₁
  have hsub_fix : (τ₂ y - y - wittC₁Eval p ξ₁_E₂) ^ p - (τ₂ y - y - wittC₁Eval p ξ₁_E₂) = 0 := by
    rw [sub_pow_char]
    linear_combination hwp_diff
  obtain ⟨c, hc⟩ := zmodCast_eq_of_pow_sub_eq_zero hsub_fix
  have hdiff_eq : τ₂ y - y = wittC₁Eval p ξ₁_E₂ + (ZMod.cast c : E₂) := by
    linear_combination hc
  have hsum_zero : (∑ j ∈ Finset.range p, (τ₂ ^ j) (τ₂ y - y)) = 0 := by
    rw [sum_range_pow_aut_sub, hτ₂_ord, AlgEquiv.one_apply, sub_self]
  have hsum_rhs : (∑ j ∈ Finset.range p, (τ₂ ^ j) (wittC₁Eval p ξ₁_E₂ + (ZMod.cast c : E₂))) =
      1 := by
    have hterm (j : ℕ) : (τ₂ ^ j) (wittC₁Eval p ξ₁_E₂ + (ZMod.cast c : E₂)) =
        (τ₂ ^ j) (wittC₁Eval p ξ₁_E₂) + (ZMod.cast c : E₂) := by
      rw [map_add, aut_zmodCast_fix (τ₂ ^ j) c]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, CharP.cast_eq_zero E₂ p, zero_mul, add_zero,
      aut_pow_sum_wittC₁Eval_of_add_one τ₂ hτ₂ξ₁]
  rw [hdiff_eq, hsum_rhs] at hsum_zero
  exact one_ne_zero hsum_zero

private lemma E₃_no_β₃_step (p : ℕ) [Fact p.Prime] {Ω : Type*} [Field Ω]
    [Algebra (RatFunc (ZMod p)) Ω]
    {E₃ : IntermediateField (RatFunc (ZMod p)) Ω} [FiniteDimensional (RatFunc (ZMod p)) E₃]
    (hdeg_E₃ : Module.finrank (RatFunc (ZMod p)) E₃ = p ^ 3)
    {ξ₁ ξ₂ : Ω} (hξ₁_mem : ξ₁ ∈ E₃) (hξ₂_mem : ξ₂ ∈ E₃)
    (hξ₁_not : ξ₁ ∉ (⊥ : IntermediateField (RatFunc (ZMod p)) Ω))
    {β₁ β₂ β₃ : RatFunc (ZMod p)}
    (hβ₁ : β₁ = RatFunc.X) (hβ₂ : β₂ = RatFunc.X ^ (p + 1)) (hβ₃ : β₃ = RatFunc.X ^ (2 * p + 1))
    (hx₁_wp : (⟨ξ₁, hξ₁_mem⟩ : E₃) ^ p - ⟨ξ₁, hξ₁_mem⟩ = algebraMap (RatFunc (ZMod p)) E₃ β₁)
    (hx₂_wp : (⟨ξ₂, hξ₂_mem⟩ : E₃) ^ p - ⟨ξ₂, hξ₂_mem⟩ = algebraMap (RatFunc (ZMod p)) E₃ β₂)
    (ψ : Gal(E₃/(RatFunc (ZMod p))) ≃* DegreeP3Group p 0 1)
    (hψ₂x₁ : (ψ.symm (.σ₂ p 0 1)) ⟨ξ₁, hξ₁_mem⟩ = ⟨ξ₁, hξ₁_mem⟩)
    (hψ₂x₂ : (ψ.symm (.σ₂ p 0 1)) ⟨ξ₂, hξ₂_mem⟩ = ⟨ξ₂, hξ₂_mem⟩ + 1)
    (hψ₃x₁ : (ψ.symm (.σ₃ p 0 1)) ⟨ξ₁, hξ₁_mem⟩ = ⟨ξ₁, hξ₁_mem⟩)
    (hψ₃x₂ : (ψ.symm (.σ₃ p 0 1)) ⟨ξ₂, hξ₂_mem⟩ = ⟨ξ₂, hξ₂_mem⟩) :
    let _ : CharP E₃ p :=
      charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) E₃).injective p
    ∀ (c : ZMod p), c ≠ 0 → ∀ w : E₃,
      w ^ p - w ≠ (ZMod.cast c : E₃) * algebraMap (RatFunc (ZMod p)) E₃ β₃ := by
  intro _ c hc w hw
  let K₀ := RatFunc (ZMod p)
  have hp_prime : p.Prime := Fact.out
  let x₁_E₃ : E₃ := ⟨ξ₁, hξ₁_mem⟩
  let x₂_E₃ : E₃ := ⟨ξ₂, hξ₂_mem⟩
  let g₁ : Gal(E₃/K₀) := ψ.symm (.σ₁ p 0 1)
  let g₂ : Gal(E₃/K₀) := ψ.symm (.σ₂ p 0 1)
  let g₃ : Gal(E₃/K₀) := ψ.symm (.σ₃ p 0 1)
  have hg₁_p : g₁ ^ p = g₃ := by
    dsimp [g₁, g₃]
    rw [← map_pow, DegreeP3Group.σ₁_pow_p, ZMod.val_one, pow_one]
  have hg₁_fix : g₁ ((ZMod.cast c : E₃) * algebraMap K₀ E₃ β₃) =
      (ZMod.cast c : E₃) * algebraMap K₀ E₃ β₃ := by
    rw [map_mul, aut_zmodCast_fix g₁ c, g₁.commutes β₃]
  obtain ⟨d₁, hg₁w⟩ := aut_sub_zmodCast_of_fix p g₁ hg₁_fix hw
  have hg₁_pow_w : ∀ k : ℕ, (g₁ ^ k) w = w + (k : E₃) * (ZMod.cast d₁ : E₃) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_mul, map_natCast,
        aut_zmodCast_fix g₁ d₁, hg₁w]
      push_cast; ring
  have hg₃w : g₃ w = w := by
    rw [← hg₁_p, hg₁_pow_w p, CharP.cast_eq_zero E₃ p, zero_mul, add_zero]
  have hg₂_fix : g₂ ((ZMod.cast c : E₃) * algebraMap K₀ E₃ β₃) =
      (ZMod.cast c : E₃) * algebraMap K₀ E₃ β₃ := by
    rw [map_mul, aut_zmodCast_fix g₂ c, g₂.commutes β₃]
  obtain ⟨d₂, hg₂w⟩ := aut_sub_zmodCast_of_fix p g₂ hg₂_fix hw
  let v : E₃ := w - (ZMod.cast d₂ : E₃) * x₂_E₃
  have hg₂v : g₂ v = v := by
    dsimp [v]
    rw [map_sub, map_mul, aut_zmodCast_fix g₂ d₂, hg₂w, hψ₂x₂]
    ring
  have hg₃v : g₃ v = v := by
    dsimp [v]
    rw [map_sub, map_mul, aut_zmodCast_fix g₃ d₂, hg₃w, hψ₃x₂]
  have hv_wp : v ^ p - v =
      (ZMod.cast c : E₃) * algebraMap K₀ E₃ β₃ - (ZMod.cast d₂ : E₃) * algebraMap K₀ E₃ β₂ := by
    dsimp [v]
    rw [sub_pow_char, mul_pow, ← ZMod.cast_pow' d₂ p, ZMod.pow_card]
    calc w ^ p - (ZMod.cast d₂ : E₃) * x₂_E₃ ^ p - (w - (ZMod.cast d₂ : E₃) * x₂_E₃)
        = (w ^ p - w) - (ZMod.cast d₂ : E₃) * (x₂_E₃ ^ p - x₂_E₃) := by ring
      _ = _ := by rw [hw, hx₂_wp]
  let H₂₃ : Subgroup Gal(E₃/K₀) := Subgroup.closure {g₂, g₃}
  have hv_H₂₃ : v ∈ IntermediateField.fixedField H₂₃ := by
    rw [mem_fixedField_closure_iff]
    intro τ hτ
    rcases Set.mem_insert_iff.mp hτ with rfl | hτ
    · exact hg₂v
    · rw [Set.mem_singleton_iff.mp hτ]; exact hg₃v
  have hK₁_le : K₀⟮x₁_E₃⟯ ≤ IntermediateField.fixedField H₂₃ := by
    rw [IntermediateField.adjoin_simple_le_iff, mem_fixedField_closure_iff]
    intro τ hτ
    rcases Set.mem_insert_iff.mp hτ with rfl | hτ
    · exact hψ₂x₁
    · rw [Set.mem_singleton_iff.mp hτ]; exact hψ₃x₁
  have hH₂₃_card : Nat.card H₂₃ = p ^ 2 := by
    have himg : H₂₃ = (Subgroup.closure {DegreeP3Group.σ₂ p 0 1, DegreeP3Group.σ₃ p 0 1}).map
        ψ.symm.toMonoidHom := by
      rw [MonoidHom.map_closure, Set.image_pair]; rfl
    rw [himg]
    exact (Nat.card_congr (ψ.symm.subgroupMap _).symm.toEquiv).trans
      (DegreeP3Group.natCard_closure_σ₂_σ₃ p 0 1)
  have hcard_R : Module.finrank K₀ (IntermediateField.fixedField H₂₃).toSubmodule = p := by
    change Module.finrank K₀ ↥(IntermediateField.fixedField H₂₃) = p
    have hmul := Module.finrank_mul_finrank K₀ ↥(IntermediateField.fixedField H₂₃) E₃
    rw [IntermediateField.finrank_fixedField_eq_card, hH₂₃_card, hdeg_E₃] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos 2) (hmul.trans (by ring))
  have hcard_L : Module.finrank K₀ (K₀⟮x₁_E₃⟯).toSubmodule = p := by
    change Module.finrank K₀ ↥K₀⟮x₁_E₃⟯ = p
    have hx₁_wp_bot : x₁_E₃ ^ p - x₁_E₃ ∈ (⊥ : IntermediateField K₀ E₃) :=
      hx₁_wp ▸ (⊥ : IntermediateField K₀ E₃).algebraMap_mem β₁
    have hx₁_not_bot : x₁_E₃ ∉ (⊥ : IntermediateField K₀ E₃) := fun hm ↦ by
      obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp hm
      exact hξ₁_not (IntermediateField.mem_bot.mpr ⟨e, congrArg E₃.val he⟩)
    have hmul := finrank_sup_adjoin_eq_mul_of_notMem (⊥ : IntermediateField K₀ E₃)
      hx₁_wp_bot hx₁_not_bot
    rwa [bot_sup_eq, IntermediateField.finrank_bot, one_mul] at hmul
  have hK₁_eq : K₀⟮x₁_E₃⟯ = IntermediateField.fixedField H₂₃ := by
    ext z
    exact SetLike.ext_iff.mp
      (Submodule.eq_of_le_of_finrank_eq hK₁_le (hcard_L.trans hcard_R.symm)) z
  have hv_K₁ : v ∈ K₀⟮x₁_E₃⟯ := hK₁_eq ▸ hv_H₂₃
  let v' : K₀⟮x₁_E₃⟯ := ⟨v, hv_K₁⟩
  have hv'_wp : v' ^ p - v' = algebraMap K₀ K₀⟮x₁_E₃⟯ ((ZMod.cast c : K₀) * β₃ -
      (ZMod.cast d₂ : K₀) * β₂) := by
    apply K₀⟮x₁_E₃⟯.val.injective
    change v ^ p - v = algebraMap K₀ E₃ ((ZMod.cast c : K₀) * β₃ - (ZMod.cast d₂ : K₀) * β₂)
    rw [hv_wp, map_sub, map_mul, map_mul, RingHom.map_zmodCast (algebraMap K₀ E₃) c,
      RingHom.map_zmodCast (algebraMap K₀ E₃) d₂]
  have hx₁_root : aeval x₁_E₃ (artinSchreier p β₁) = 0 :=
    (aeval_artinSchreier_eq_zero_iff p β₁ x₁_E₃).mpr hx₁_wp
  obtain ⟨d₃, hd₃⟩ := Field.ArtinSchreierCoker.exists_eq_smul_of_mem_adjoin p hx₁_root hv'_wp
  rw [map_sub, Field.artinSchreierCokerMk_zmodCast_mul,
    Field.artinSchreierCokerMk_zmodCast_mul] at hd₃
  have hli := linearIndependent_artinSchreierCokerMk_three p
  let f : Fin 3 →₀ ZMod p :=
    c • Finsupp.single 2 1 - d₂ • Finsupp.single 1 1 - d₃ • Finsupp.single 0 1
  have hf0 : f = 0 := hli <| by
    simp only [f, map_sub, map_smul, Finsupp.linearCombination_single, one_smul]
    have h0' : (RatFunc.X : K₀) ^ (0 * p + 1) = β₁ := by rw [zero_mul, zero_add, pow_one, hβ₁]
    have h1' : (RatFunc.X : K₀) ^ (1 * p + 1) = β₂ := by rw [one_mul, hβ₂]
    have h2' : (RatFunc.X : K₀) ^ (2 * p + 1) = β₃ := by rw [hβ₃]
    change c • Field.artinSchreierCokerMk K₀ p ((RatFunc.X : K₀) ^ (2 * p + 1)) -
        d₂ • Field.artinSchreierCokerMk K₀ p ((RatFunc.X : K₀) ^ (1 * p + 1)) -
        d₃ • Field.artinSchreierCokerMk K₀ p ((RatFunc.X : K₀) ^ (0 * p + 1)) = 0
    rw [h0', h1', h2']
    exact sub_eq_zero.mpr hd₃
  have h2 : f 2 = c := by simp [f]
  rw [hf0] at h2
  exact hc h2.symm

private lemma not_galois_counterexample_step {p : ℕ} [Fact p.Prime]
    {K₀ : Type*} [Field K₀] [CharP K₀ p] {Ω : Type*} [Field Ω] [Algebra K₀ Ω]
    {E₃ E₄ : IntermediateField K₀ Ω} (h₃₄ : E₃ ≤ E₄) [FiniteDimensional K₀ E₃]
    {ξ₁ ξ₄ : Ω} (hξ₁ : ξ₁ ∈ E₃) (hξ₄ : ξ₄ ∈ E₄)
    (hE₄_top : E₃ ⊔ K₀⟮ξ₄⟯ = E₄)
    {β₃ : K₀} (hξ₄_eq : ξ₄ ^ p - ξ₄ = algebraMap K₀ Ω β₃ * ξ₁)
    (g₁ : Gal(E₃/K₀)) (hg₁x₁ : g₁ ⟨ξ₁, hξ₁⟩ = ⟨ξ₁, hξ₁⟩ + 1)
    (hE₃_no_β₃ : ∀ (c : ZMod p), c ≠ 0 → ∀ w : E₃,
      w ^ p - w ≠ (ZMod.cast c : E₃) * algebraMap K₀ E₃ β₃) :
    ¬ IsGalois K₀ E₄ := by
  intro hgal
  have hp_prime : p.Prime := Fact.out
  let _ : CharP E₃ p := charP_of_injective_algebraMap (algebraMap K₀ E₃).injective p
  let _ : CharP E₄ p := charP_of_injective_algebraMap (algebraMap K₀ E₄).injective p
  let _ : Algebra E₃ E₄ := (IntermediateField.inclusion h₃₄).toAlgebra
  have : IsScalarTower K₀ E₃ E₄ := IsScalarTower.of_algebraMap_eq' rfl
  let x₁_E₃ : E₃ := ⟨ξ₁, hξ₁⟩
  let x₁_E₄ : E₄ := algebraMap E₃ E₄ x₁_E₃
  let x₄_E₄ : E₄ := ⟨ξ₄, hξ₄⟩
  have hE₃_no_β₃x₁ : ∀ w : E₃, w ^ p - w ≠ algebraMap K₀ E₃ β₃ * x₁_E₃ := by
    intro w hw
    let u : E₃ := g₁ w - w
    have hu : u ^ p - u = (ZMod.cast (1 : ZMod p) : E₃) * algebraMap K₀ E₃ β₃ := by
      rw [aut_sub_pow_sub_eq, hw, map_mul, g₁.commutes β₃, hg₁x₁,
        ZMod.cast_one (h := (dvd_rfl : p ∣ p))]
      ring
    exact hE₃_no_β₃ 1 one_ne_zero u hu
  have hx₄_wp_E₃ : x₄_E₄ ^ p - x₄_E₄ = algebraMap E₃ E₄ (algebraMap K₀ E₃ β₃ * x₁_E₃) := by
    apply E₄.val.injective
    change ξ₄ ^ p - ξ₄ = algebraMap K₀ Ω β₃ * ξ₁
    exact hξ₄_eq
  have hx₄_top_E₃ : (E₃⟮x₄_E₄⟯ : IntermediateField E₃ E₄) = ⊤ := by
    refine IntermediateField.restrictScalars_injective K₀ ?_
    rw [IntermediateField.restrictScalars_top]
    apply IntermediateField.lift_injective E₄
    rw [IntermediateField.lift_top]
    change (E₃⟮x₄_E₄⟯.restrictScalars K₀).map (IsScalarTower.toAlgHom K₀ E₄ Ω) = E₄
    have hsup : E₃ ⊔ K₀⟮ξ₄⟯ = (E₃⟮x₄_E₄⟯.restrictScalars K₀).map
        (IsScalarTower.toAlgHom K₀ E₄ Ω) := by
      refine le_antisymm (sup_le ?_ ?_) ?_
      · intro y hy
        exact ⟨algebraMap E₃ E₄ (⟨y, hy⟩ : E₃),
          IntermediateField.algebraMap_mem E₃⟮x₄_E₄⟯ (⟨y, hy⟩ : E₃), rfl⟩
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact ⟨x₄_E₄, IntermediateField.mem_adjoin_simple_self E₃ x₄_E₄, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        have hy_mem : (y : Ω) ∈ E₃ ⊔ K₀⟮ξ₄⟯ := by
          have hsub : ∀ z ∈ (E₃⟮x₄_E₄⟯ : IntermediateField E₃ E₄), (z : Ω) ∈ E₃ ⊔ K₀⟮ξ₄⟯ := by
            intro z hz
            induction hz using IntermediateField.adjoin_induction with
            | mem w hw =>
              rw [Set.mem_singleton_iff.mp hw]
              exact (le_sup_right : K₀⟮ξ₄⟯ ≤ E₃ ⊔ K₀⟮ξ₄⟯)
                (IntermediateField.mem_adjoin_simple_self K₀ ξ₄)
            | algebraMap e => exact (le_sup_left : E₃ ≤ E₃ ⊔ K₀⟮ξ₄⟯) e.2
            | add _ _ _ _ ha hb => exact (E₃ ⊔ K₀⟮ξ₄⟯).add_mem ha hb
            | inv _ _ ha => exact (E₃ ⊔ K₀⟮ξ₄⟯).inv_mem ha
            | mul _ _ _ _ ha hb => exact (E₃ ⊔ K₀⟮ξ₄⟯).mul_mem ha hb
          exact hsub y hy
        exact hE₄_top ▸ hy_mem
    exact hsup.symm.trans hE₄_top
  let e₄ : Gal(E₄/E₃) ≃* Multiplicative (ZMod p) :=
    TauCeti.ArtinSchreier.autEquivZmod hx₄_wp_E₃ hx₄_top_E₃ hE₃_no_β₃x₁
  let σ₄_rel : Gal(E₄/E₃) := e₄.symm (.ofAdd 1)
  let σ₄ : Gal(E₄/K₀) := σ₄_rel.restrictScalars K₀
  have hσ₄x₄ : σ₄ x₄_E₄ = x₄_E₄ + 1 := by
    have h := TauCeti.ArtinSchreier.autEquivZmod_symm_apply hx₄_wp_E₃ hx₄_top_E₃ hE₃_no_β₃x₁
      (.ofAdd 1)
    simp [σ₄, σ₄_rel, e₄, toAdd_ofAdd, ZMod.cast_one, h]
  have hE₄_gal_E₃ : IsGalois E₃ E₄ := TauCeti.ArtinSchreier.isGalois hx₄_wp_E₃ hx₄_top_E₃
  have hx₄_aeval : aeval x₄_E₄ (artinSchreier p (algebraMap K₀ E₃ β₃ * x₁_E₃)) = 0 :=
    (aeval_artinSchreier_eq_zero_iff p (algebraMap K₀ E₃ β₃ * x₁_E₃) x₄_E₄).mpr hx₄_wp_E₃
  have hfd_E₃_E₄ : FiniteDimensional E₃ E₄ :=
    IntermediateField.finiteDimensional_of_aeval_artinSchreier_eq_zero_of_adjoin_eq_top
      hp_prime.one_lt hx₄_aeval hx₄_top_E₃
  have hfd_E₄ : FiniteDimensional K₀ E₄ := Module.Finite.trans E₃ E₄
  have hE₄_norm : Normal K₀ E₄ := hgal.to_normal
  let σ₁ : Gal(E₄/K₀) := g₁.liftNormal E₄
  have hσ₁_alg : ∀ y : E₃, σ₁ (algebraMap E₃ E₄ y) = algebraMap E₃ E₄ (g₁ y) := fun y ↦
    AlgEquiv.liftNormal_commutes g₁ E₄ y
  have hσ₁x₁ : σ₁ x₁_E₄ = x₁_E₄ + 1 := by
    dsimp [x₁_E₄]
    rw [hσ₁_alg, hg₁x₁, map_add, map_one]
  let z : E₄ := σ₁ x₄_E₄ - x₄_E₄
  have hz_wp : z ^ p - z = algebraMap K₀ E₄ β₃ := by
    have h1 : x₄_E₄ ^ p - x₄_E₄ = algebraMap K₀ E₄ β₃ * x₁_E₄ := by
      simpa [x₁_E₄, IsScalarTower.algebraMap_apply K₀ E₃ E₄] using hx₄_wp_E₃
    dsimp [z]
    rw [aut_sub_pow_sub_eq, h1, map_mul, σ₁.commutes β₃, hσ₁x₁]
    ring
  obtain ⟨d₄, hσ₄z⟩ := aut_sub_zmodCast_of_fix p σ₄ (σ₄.commutes β₃) hz_wp
  have mem_E₃_of_fix_σ₄ : ∀ t : E₄, σ₄ t = t → ∃ t₀ : E₃, algebraMap E₃ E₄ t₀ = t := by
    intro t ht
    have hfix : t ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(E₄/E₃)) := by
      intro ⟨τ, _⟩
      change τ t = t
      have hτ : τ = σ₄_rel ^ (Multiplicative.toAdd (e₄ τ)).val := e₄.injective <|
        Multiplicative.toAdd.injective <| by
          rw [map_pow, toAdd_pow, e₄.apply_symm_apply, toAdd_ofAdd, nsmul_one,
            ZMod.natCast_zmod_val]
      rw [hτ]
      induction (Multiplicative.toAdd (e₄ τ)).val with
      | zero => simp
      | succ _ ih => rw [pow_succ', AlgEquiv.mul_apply, ih]; exact ht
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix
    exact hfix
  by_cases hd4_0 : d₄ = 0
  · subst hd4_0
    rw [ZMod.cast_zero, add_zero] at hσ₄z
    obtain ⟨z₀, hz₀⟩ := mem_E₃_of_fix_σ₄ z hσ₄z
    have hz₀_wp : z₀ ^ p - z₀ = (ZMod.cast (1 : ZMod p) : E₃) * algebraMap K₀ E₃ β₃ := by
      apply (algebraMap E₃ E₄).injective
      rw [map_sub, map_pow, hz₀, hz_wp, map_mul, RingHom.map_zmodCast (algebraMap E₃ E₄) 1,
        ZMod.cast_one (h := (dvd_rfl : p ∣ p)), one_mul]
      rfl
    exact hE₃_no_β₃ 1 one_ne_zero z₀ hz₀_wp
  · let w : E₄ := z - (ZMod.cast d₄ : E₄) * x₄_E₄
    have hσ₄w : σ₄ w = w := by
      dsimp [w]
      rw [map_sub, map_mul, aut_zmodCast_fix σ₄ d₄, hσ₄z, hσ₄x₄]
      ring
    obtain ⟨w₀, hw₀⟩ := mem_E₃_of_fix_σ₄ w hσ₄w
    have hw₀_wp : w₀ ^ p - w₀ =
        algebraMap K₀ E₃ β₃ * (1 - (ZMod.cast d₄ : E₃) * x₁_E₃) := by
      apply (algebraMap E₃ E₄).injective
      rw [map_sub, map_pow, hw₀]
      have hw_wp : w ^ p - w =
          algebraMap K₀ E₄ β₃ * (1 - (ZMod.cast d₄ : E₄) * x₁_E₄) := by
        dsimp [w]
        rw [sub_pow_char, mul_pow, ← ZMod.cast_pow' d₄ p, ZMod.pow_card]
        have hx₄_eq : x₄_E₄ ^ p - x₄_E₄ = algebraMap K₀ E₄ β₃ * x₁_E₄ := by
          simpa [x₁_E₄, IsScalarTower.algebraMap_apply K₀ E₃ E₄] using hx₄_wp_E₃
        calc z ^ p - (ZMod.cast d₄ : E₄) * x₄_E₄ ^ p - (z - (ZMod.cast d₄ : E₄) * x₄_E₄)
            = (z ^ p - z) - (ZMod.cast d₄ : E₄) * (x₄_E₄ ^ p - x₄_E₄) := by ring
          _ = algebraMap K₀ E₄ β₃ -
                (ZMod.cast d₄ : E₄) * (algebraMap K₀ E₄ β₃ * x₁_E₄) := by
              rw [hz_wp, hx₄_eq]
          _ = _ := by ring
      rw [hw_wp, map_mul, map_sub, map_one, map_mul, RingHom.map_zmodCast (algebraMap E₃ E₄) d₄]
      rfl
    let u₀ : E₃ := g₁ w₀ - w₀
    have hu₀ : u₀ ^ p - u₀ = (ZMod.cast (-d₄) : E₃) * algebraMap K₀ E₃ β₃ := by
      dsimp [u₀]
      rw [aut_sub_pow_sub_eq, hw₀_wp, map_mul, map_sub, map_one, map_mul, g₁.commutes β₃,
        aut_zmodCast_fix g₁ d₄, hg₁x₁, ZMod.cast_neg (h := (dvd_rfl : p ∣ p))]
      ring
    exact hE₃_no_β₃ (-d₄) (neg_ne_zero.mpr hd4_0) u₀ hu₀

end CounterexampleHelpers

/-- Explicit counterexample to the unconstrained degree-$p^4$ Artin–Schreier converse when
$a_1 b_3 \neq 0$: for every prime $p$, over $K_0 = \mathbb{F}_p(X)$, the tower defined by
$\wp(x_1) = X$, $\wp(x_2) = X^{p+1}$, $\wp(x_3) = D_1(x_1) + X^{2p+1}$, and
$\wp(x_4) = X^{2p+1} x_1$ satisfies $[E_4 : K_0] = p^4$ and the four Artin–Schreier equations for
$(a_0, a_1, b_0, b_1, b_2, b_3) = (0, 1, 0, 0, 0, 1)$, yet $E_4 / K_0$ is not Galois and
$\lvert G_{0,1,0,0,0,1} \rvert = p^3$. -/
theorem theorem_3_1_converse_counterexample_of_mul_ne_zero (p : ℕ) [Fact p.Prime] :
    ∃ (E₄ : IntermediateField (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
      (x₁ x₂ x₃ x₄ : E₄) (β₁ β₂ β₃ β₄ : RatFunc (ZMod p)),
      Module.finrank (RatFunc (ZMod p)) E₄ = p ^ 4 ∧
      IntermediateField.adjoin (RatFunc (ZMod p)) ({x₁, x₂, x₃, x₄} : Set E₄) = ⊤ ∧
      x₁ ^ p - x₁ = algebraMap (RatFunc (ZMod p)) E₄ β₁ ∧
      x₂ ^ p - x₂ = algebraMap (RatFunc (ZMod p)) E₄ β₂ ∧
      (have : CharP E₄ p := charP_of_injective_algebraMap
        (algebraMap (RatFunc (ZMod p)) E₄).injective p;
        x₃ ^ p - x₃ =
          (ZMod.cast (0 : ZMod p) : E₄) * algebraMap (RatFunc (ZMod p)) E₄ β₂ * x₁ +
            (ZMod.cast (1 : ZMod p) : E₄) * wittD₁Eval p x₁ +
            algebraMap (RatFunc (ZMod p)) E₄ β₃) ∧
      (have : CharP E₄ p := charP_of_injective_algebraMap
        (algebraMap (RatFunc (ZMod p)) E₄).injective p;
        x₄ ^ p - x₄ =
          (ZMod.cast (0 : ZMod p) : E₄) * algebraMap (RatFunc (ZMod p)) E₄ β₂ * x₁ +
            (ZMod.cast (0 : ZMod p) : E₄) * wittD₁Eval p x₁ +
            (ZMod.cast (0 : ZMod p) : E₄) * wittD₁Eval p x₂ +
            (ZMod.cast (1 : ZMod p) : E₄) *
              ((ZMod.cast (0 : ZMod p) : E₄) * algebraMap (RatFunc (ZMod p)) E₄ β₂ *
                binomTwoEval p x₁ +
                algebraMap (RatFunc (ZMod p)) E₄ β₃ * x₁) +
            algebraMap (RatFunc (ZMod p)) E₄ β₄) ∧
      ¬ IsGalois (RatFunc (ZMod p)) E₄ ∧
      Nat.card (DegreeP4Group p 0 1 0 0 0 1) = p ^ 3 := by
  let K₀ := RatFunc (ZMod p)
  let Ω := AlgebraicClosure K₀
  have hp_prime : p.Prime := Fact.out
  let _ : CharP K₀ p := inferInstance
  let _ : CharP Ω p := charP_of_injective_algebraMap (algebraMap K₀ Ω).injective p
  let β₁ : K₀ := RatFunc.X
  let β₂ : K₀ := RatFunc.X ^ (p + 1)
  let β₃ : K₀ := RatFunc.X ^ (2 * p + 1)
  let β₄ : K₀ := 0
  have hli := linearIndependent_artinSchreierCokerMk_three p
  let a : Fin 3 → K₀ := fun i ↦ (RatFunc.X : K₀) ^ (i.1 * p + 1)
  have ha₀ : a 0 = β₁ := by simp [a, β₁]
  have ha₁ : a 1 = β₂ := by simp [a, β₂]
  obtain ⟨ξ₁, hξ₁⟩ := exists_artinSchreier_root_in_algClosure (algebraMap K₀ Ω β₁)
  obtain ⟨ξ₂, hξ₂⟩ := exists_artinSchreier_root_in_algClosure (algebraMap K₀ Ω β₂)
  obtain ⟨ξ₃, hξ₃⟩ :=
    exists_artinSchreier_root_in_algClosure (wittD₁Eval p ξ₁ + algebraMap K₀ Ω β₃)
  obtain ⟨ξ₄, hξ₄⟩ := exists_artinSchreier_root_in_algClosure (algebraMap K₀ Ω β₃ * ξ₁)
  let E₁ : IntermediateField K₀ Ω := K₀⟮ξ₁⟯
  let E₂ : IntermediateField K₀ Ω := E₁ ⊔ K₀⟮ξ₂⟯
  let E₃ : IntermediateField K₀ Ω := E₂ ⊔ K₀⟮ξ₃⟯
  let E₄ : IntermediateField K₀ Ω := E₃ ⊔ K₀⟮ξ₄⟯
  let _ : CharP E₁ p := charP_of_injective_algebraMap (algebraMap K₀ E₁).injective p
  let _ : CharP E₂ p := charP_of_injective_algebraMap (algebraMap K₀ E₂).injective p
  let _ : CharP E₃ p := charP_of_injective_algebraMap (algebraMap K₀ E₃).injective p
  let _ : CharP E₄ p := charP_of_injective_algebraMap (algebraMap K₀ E₄).injective p
  have hξ₁_wp : ξ₁ ^ p - ξ₁ ∈ (⊥ : IntermediateField K₀ Ω) :=
    hξ₁ ▸ (⊥ : IntermediateField K₀ Ω).algebraMap_mem β₁
  have hξ₂_wp : ξ₂ ^ p - ξ₂ ∈ E₁ := hξ₂ ▸ E₁.algebraMap_mem β₂
  have hξ₃_wp : ξ₃ ^ p - ξ₃ ∈ E₂ := by
    rw [hξ₃]
    have h1 : ξ₁ ∈ E₂ := (le_sup_left : E₁ ≤ E₂) (IntermediateField.mem_adjoin_simple_self K₀ ξ₁)
    let ξ₁_E₂ : E₂ := ⟨ξ₁, h1⟩
    let r : E₂ := wittD₁Eval p ξ₁_E₂ + algebraMap K₀ E₂ β₃
    have hr : (r : Ω) = wittD₁Eval p ξ₁ + algebraMap K₀ Ω β₃ := by
      change E₂.val.toRingHom r = _
      simp only [r, map_add, map_wittD₁Eval p E₂.val.toRingHom]
      rfl
    exact hr ▸ r.2
  have hξ₄_wp : ξ₄ ^ p - ξ₄ ∈ E₃ := by
    rw [hξ₄]
    have h1 : ξ₁ ∈ E₃ := (le_sup_left : E₂ ≤ E₃)
      ((le_sup_left : E₁ ≤ E₂) (IntermediateField.mem_adjoin_simple_self K₀ ξ₁))
    exact E₃.mul_mem (E₃.algebraMap_mem β₃) h1
  have hξ₁_not : ξ₁ ∉ (⊥ : IntermediateField K₀ Ω) := by
    intro hmem
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp hmem
    have hw_wp : w ^ p - w = β₁ := (algebraMap K₀ Ω).injective <| by
      rw [map_sub, map_pow, hw]; exact hξ₁
    have hc : Field.artinSchreierCokerMk K₀ p (a 0) = 0 := by
      rw [ha₀, Field.artinSchreierCokerMk_eq_zero_iff]
      exact ⟨w, hw_wp⟩
    exact cokerMk_ne_zero_of_linearIndependent hli 0 hc
  have hξ₂_not : ξ₂ ∉ E₁ := by
    intro hmem
    let y : K₀⟮ξ₁⟯ := ⟨ξ₂, hmem⟩
    have hy : y ^ p - y = algebraMap K₀ K₀⟮ξ₁⟯ (a 1) :=
      Subtype.ext (by simpa [y, ha₁] using hξ₂)
    have hξ₁_root : aeval ξ₁ (artinSchreier p (a 0)) = 0 :=
      (aeval_artinSchreier_eq_zero_iff p (a 0) ξ₁).mpr (by simpa [ha₀] using hξ₁)
    obtain ⟨c, hc⟩ := Field.ArtinSchreierCoker.exists_eq_smul_of_mem_adjoin p hξ₁_root hy
    let f : Fin 3 →₀ ZMod p := Finsupp.single 1 1 - Finsupp.single 0 c
    have hf0 : f = 0 := hli <| by
      simp only [f, map_sub, Finsupp.linearCombination_single, one_smul]
      exact sub_eq_zero.mpr hc
    have h1 : f 1 = 1 := by simp [f]
    rw [hf0] at h1
    exact one_ne_zero h1.symm
  have hdeg_E₁ : Module.finrank K₀ E₁ = p := by
    have h := finrank_sup_adjoin_eq_mul_of_notMem (⊥ : IntermediateField K₀ Ω) hξ₁_wp hξ₁_not
    rwa [bot_sup_eq, IntermediateField.finrank_bot, one_mul] at h
  have : FiniteDimensional K₀ E₁ := FiniteDimensional.of_finrank_pos
    (by change 0 < Module.finrank K₀ E₁; rw [hdeg_E₁]; exact hp_prime.pos)
  have hdeg_E₂ : Module.finrank K₀ E₂ = p ^ 2 := by
    rw [finrank_sup_adjoin_eq_mul_of_notMem E₁ hξ₂_wp hξ₂_not, hdeg_E₁, sq]
  have : FiniteDimensional K₀ E₂ :=
    FiniteDimensional.of_finrank_pos (hdeg_E₂ ▸ pow_pos hp_prime.pos 2)
  have hE₂_no_wp := E₂_no_wp_step hξ₁ hξ₂ hξ₁_not hξ₂_not (β₃ := β₃)
  have hξ₃_not : ξ₃ ∉ E₂ := fun hm ↦ hE₂_no_wp ⟨ξ₃, hm⟩ (by
    apply E₂.val.injective
    change ξ₃ ^ p - ξ₃ = E₂.val.toRingHom _
    simp only [map_add, map_wittD₁Eval p E₂.val.toRingHom]
    exact hξ₃)
  have hdeg_E₃ : Module.finrank K₀ E₃ = p ^ 3 := by
    rw [finrank_sup_adjoin_eq_mul_of_notMem E₂ hξ₃_wp hξ₃_not, hdeg_E₂]
    ring
  have : FiniteDimensional K₀ E₃ :=
    FiniteDimensional.of_finrank_pos (hdeg_E₃ ▸ pow_pos hp_prime.pos 3)
  have hξ₁_E₃_mem : ξ₁ ∈ E₃ := (le_sup_left : E₂ ≤ E₃)
    ((le_sup_left : E₁ ≤ E₂) (IntermediateField.mem_adjoin_simple_self K₀ ξ₁))
  have hξ₂_E₃_mem : ξ₂ ∈ E₃ := (le_sup_left : E₂ ≤ E₃)
    ((le_sup_right : K₀⟮ξ₂⟯ ≤ E₂) (IntermediateField.mem_adjoin_simple_self K₀ ξ₂))
  let x₁_E₃ : E₃ := ⟨ξ₁, hξ₁_E₃_mem⟩
  let x₂_E₃ : E₃ := ⟨ξ₂, hξ₂_E₃_mem⟩
  let x₃_E₃ : E₃ := ⟨ξ₃, (le_sup_right : K₀⟮ξ₃⟯ ≤ E₃)
    (IntermediateField.mem_adjoin_simple_self K₀ ξ₃)⟩
  have htop_E₃ : IntermediateField.adjoin K₀ ({x₁_E₃, x₂_E₃, x₃_E₃} : Set E₃) = ⊤ := by
    refine IntermediateField.lift_injective E₃ ?_
    rw [IntermediateField.lift_top, IntermediateField.lift_adjoin]
    have himg : (Subtype.val : E₃ → Ω) '' {x₁_E₃, x₂_E₃, x₃_E₃} = {ξ₁, ξ₂, ξ₃} := by
      ext z; simp [x₁_E₃, x₂_E₃, x₃_E₃]
    rw [himg, ← sup_adjoin_three_eq_adjoin]
  have hx₁_wp' : x₁_E₃ ^ p - x₁_E₃ = algebraMap K₀ E₃ β₁ := Subtype.ext hξ₁
  have hx₂_wp' : x₂_E₃ ^ p - x₂_E₃ = algebraMap K₀ E₃ β₂ := Subtype.ext hξ₂
  have hx₃_wp' : x₃_E₃ ^ p - x₃_E₃ =
      (ZMod.cast (0 : ZMod p) : E₃) * algebraMap K₀ E₃ β₂ * x₁_E₃ +
        (ZMod.cast (1 : ZMod p) : E₃) * wittD₁Eval p x₁_E₃ + algebraMap K₀ E₃ β₃ := by
    apply E₃.val.injective
    change ξ₃ ^ p - ξ₃ = E₃.val.toRingHom _
    simp only [map_add, map_mul, RingHom.map_zmodCast E₃.val.toRingHom,
      map_wittD₁Eval p E₃.val.toRingHom]
    simpa [ZMod.cast_zero, ZMod.cast_one] using hξ₃
  obtain ⟨-, ψ, hψ₁x₁, _, _, hψ₂x₁, hψ₂x₂, _, hψ₃x₁, hψ₃x₂, _⟩ :=
    proposition_2_2_converse_with_generators (a₀ := (0 : ZMod p)) (a₁ := (1 : ZMod p))
      hdeg_E₃ htop_E₃ hx₁_wp' hx₂_wp' hx₃_wp'
  let g₁ : Gal(E₃/K₀) := ψ.symm (.σ₁ p 0 1)
  have hE₃_no_β₃ := E₃_no_β₃_step p hdeg_E₃ hξ₁_E₃_mem hξ₂_E₃_mem hξ₁_not rfl rfl rfl
    hx₁_wp' hx₂_wp' ψ hψ₂x₁ hψ₂x₂ hψ₃x₁ hψ₃x₂
  have hE₃_no_β₃x₁ : ∀ w : E₃, w ^ p - w ≠ algebraMap K₀ E₃ β₃ * x₁_E₃ := by
    intro w hw
    let u : E₃ := g₁ w - w
    have hu : u ^ p - u = (ZMod.cast (1 : ZMod p) : E₃) * algebraMap K₀ E₃ β₃ := by
      rw [aut_sub_pow_sub_eq, hw, map_mul, g₁.commutes β₃, hψ₁x₁,
        ZMod.cast_one (h := (dvd_rfl : p ∣ p))]
      ring
    exact hE₃_no_β₃ 1 one_ne_zero u hu
  have hξ₄_not : ξ₄ ∉ E₃ := fun hmem ↦ hE₃_no_β₃x₁ ⟨ξ₄, hmem⟩ (Subtype.ext hξ₄)
  have hdeg_E₄ : Module.finrank K₀ E₄ = p ^ 4 := by
    rw [finrank_sup_adjoin_eq_mul_of_notMem E₃ hξ₄_wp hξ₄_not, hdeg_E₃]
    ring
  have hξ₄_E₄_mem : ξ₄ ∈ E₄ :=
    (le_sup_right : K₀⟮ξ₄⟯ ≤ E₄) (IntermediateField.mem_adjoin_simple_self K₀ ξ₄)
  have hnot_gal : ¬ IsGalois K₀ E₄ :=
    not_galois_counterexample_step (le_sup_left : E₃ ≤ E₄) hξ₁_E₃_mem hξ₄_E₄_mem rfl hξ₄
      g₁ hψ₁x₁ hE₃_no_β₃
  let x₁ : E₄ := ⟨ξ₁, (le_sup_left : E₃ ≤ E₄) hξ₁_E₃_mem⟩
  let x₂ : E₄ := ⟨ξ₂, (le_sup_left : E₃ ≤ E₄) hξ₂_E₃_mem⟩
  let x₃ : E₄ := ⟨ξ₃, (le_sup_left : E₃ ≤ E₄) ((le_sup_right : K₀⟮ξ₃⟯ ≤ E₃)
    (IntermediateField.mem_adjoin_simple_self K₀ ξ₃))⟩
  let x₄ : E₄ := ⟨ξ₄, hξ₄_E₄_mem⟩
  have htop_E₄ : IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set E₄) = ⊤ := by
    refine IntermediateField.lift_injective E₄ ?_
    rw [IntermediateField.lift_top, IntermediateField.lift_adjoin]
    have himg : (Subtype.val : E₄ → Ω) '' {x₁, x₂, x₃, x₄} = {ξ₁, ξ₂, ξ₃, ξ₄} := by
      ext z; simp [x₁, x₂, x₃, x₄]
    rw [himg, ← sup_adjoin_four_eq_adjoin]
  refine ⟨E₄, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, hdeg_E₄, htop_E₄,
    Subtype.ext hξ₁, Subtype.ext hξ₂, ?_, ?_, hnot_gal, ?_⟩
  · apply E₄.val.injective
    change ξ₃ ^ p - ξ₃ = E₄.val.toRingHom _
    simp only [map_add, map_mul, RingHom.map_zmodCast E₄.val.toRingHom,
      map_wittD₁Eval p E₄.val.toRingHom]
    simpa [ZMod.cast_zero, ZMod.cast_one] using hξ₃
  · apply E₄.val.injective
    change ξ₄ ^ p - ξ₄ = E₄.val.toRingHom _
    simp only [map_add, map_mul, RingHom.map_zmodCast E₄.val.toRingHom,
      map_wittD₁Eval p E₄.val.toRingHom, map_binomTwoEval p E₄.val.toRingHom, β₄, map_zero,
      add_zero]
    simpa [ZMod.cast_zero, ZMod.cast_one] using hξ₄
  · have hmul_ne : (1 : ZMod p) * (1 : ZMod p) ≠ 0 := by
      let _ : NeZero p := ⟨hp_prime.ne_zero⟩
      rw [mul_one]
      exact one_ne_zero
    exact DegreeP4Group.natCard_of_mul_ne_zero hmul_ne

/-- Full standing-assumption counterexample for every odd prime $p$: exhibits a quadratic
non-residue $\alpha \in \mathbb{Z}/p\mathbb{Z}$, parameters
$a_0, a_1, b_0, b_1, b_3 \in \{0, 1\}$ and $b_2 \in \{0, 1, \alpha\}$, and a degree-$p^4$
Artin–Schreier tower $E_4 / \mathbb{F}_p(X)$ satisfying $2 \binom{x_1}{2} = x_1 (x_1 - 1)$ and all
four Artin–Schreier equations, yet failing to be Galois over $\mathbb{F}_p(X)$ and having
$\lvert G_{\vec{a},\vec{b}} \rvert \neq p^4$. -/
theorem theorem_3_1_converse_counterexample_odd_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ (α a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p)
      (E₄ : IntermediateField (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
      (x₁ x₂ x₃ x₄ : E₄) (β₁ β₂ β₃ β₄ : RatFunc (ZMod p)),
      ¬ IsSquare α ∧
      (a₀ = 0 ∨ a₀ = 1) ∧ (a₁ = 0 ∨ a₁ = 1) ∧ (b₀ = 0 ∨ b₀ = 1) ∧ (b₁ = 0 ∨ b₁ = 1) ∧
      (b₂ = 0 ∨ b₂ = 1 ∨ b₂ = α) ∧ (b₃ = 0 ∨ b₃ = 1) ∧
      Module.finrank (RatFunc (ZMod p)) E₄ = p ^ 4 ∧
      IntermediateField.adjoin (RatFunc (ZMod p)) ({x₁, x₂, x₃, x₄} : Set E₄) = ⊤ ∧
      x₁ ^ p - x₁ = algebraMap (RatFunc (ZMod p)) E₄ β₁ ∧
      x₂ ^ p - x₂ = algebraMap (RatFunc (ZMod p)) E₄ β₂ ∧
      (have : CharP E₄ p := charP_of_injective_algebraMap
        (algebraMap (RatFunc (ZMod p)) E₄).injective p;
        2 * binomTwoEval p x₁ = x₁ * (x₁ - 1) ∧
        x₃ ^ p - x₃ =
          (ZMod.cast a₀ : E₄) * algebraMap (RatFunc (ZMod p)) E₄ β₂ * x₁ +
            (ZMod.cast a₁ : E₄) * wittD₁Eval p x₁ +
            algebraMap (RatFunc (ZMod p)) E₄ β₃ ∧
        x₄ ^ p - x₄ =
          (ZMod.cast b₀ : E₄) * algebraMap (RatFunc (ZMod p)) E₄ β₂ * x₁ +
            (ZMod.cast b₁ : E₄) * wittD₁Eval p x₁ +
            (ZMod.cast b₂ : E₄) * wittD₁Eval p x₂ +
            (ZMod.cast b₃ : E₄) *
              ((ZMod.cast a₀ : E₄) * algebraMap (RatFunc (ZMod p)) E₄ β₂ * binomTwoEval p x₁ +
                algebraMap (RatFunc (ZMod p)) E₄ β₃ * x₁) +
            algebraMap (RatFunc (ZMod p)) E₄ β₄) ∧
      ¬ IsGalois (RatFunc (ZMod p)) E₄ ∧
      Nat.card (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) ≠ p ^ 4 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨α, hα⟩ := FiniteField.exists_nonsquare hrc
  obtain ⟨E₄, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, hdeg, htop, hwp₁, hwp₂, hwp₃, hwp₄, hngal, hcard⟩ :=
    theorem_3_1_converse_counterexample_of_mul_ne_zero p
  let _ : CharP E₄ p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) E₄).injective p
  have hp_lt : p ^ 3 < p ^ 4 := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
  refine ⟨α, 0, 1, 0, 0, 0, 1, E₄, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, hα,
    Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl,
    hdeg, htop, hwp₁, hwp₂, ⟨two_mul_binomTwoEval hp x₁, hwp₃, hwp₄⟩, hngal, ?_⟩
  rw [hcard]
  exact hp_lt.ne

end Papers.arxiv_2403_02442
