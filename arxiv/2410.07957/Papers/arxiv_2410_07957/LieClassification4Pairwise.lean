module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v2,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07957.LieClassification4Invariants

import Mathlib.Data.Multiset.ZeroCons
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pairwise Non-Isomorphism and Parameter Equivalences for Four-Dimensional Complex Lie Algebras

Complete pairwise non-isomorphism and intra-family parameter equivalence criteria across all twelve
canonical `BurdeSteinhoff4` complex Lie algebra families of Burde and Steinhoff (1999, Lemma 3),
together with the induced Poisson isomorphism criterion on `ZeroMulPoisson`, formalized under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».lie4G5_nonempty_lieEquiv_iff`: parameter criterion
  $\mathfrak{g}_5(\alpha) \simeq \mathfrak{g}_5(\beta) \iff \alpha = \beta$.
* `Papers.«arxiv-2410.07957».lie4HeisDiag_nonempty_lieEquiv_iff`: parameter criterion
  $(\mathfrak{n}_3 \rtimes_\alpha \mathbb{C}) \simeq (\mathfrak{n}_3 \rtimes_\beta \mathbb{C})
  \iff (\alpha - \beta)(\alpha\beta - 1) = 0$.
* `Papers.«arxiv-2410.07957».lie4G7_nonempty_lieEquiv_iff`: parameter criterion
  $\mathfrak{g}_7(\alpha_1, \beta_1) \simeq \mathfrak{g}_7(\alpha_2, \beta_2) \iff
  \exists c \neq 0,\ \{1, \alpha_1, \beta_1\} = \{c, c\alpha_2, c\beta_2\}$.
* `Papers.«arxiv-2410.07957».BurdeSteinhoff4.ParametersEquiv`: explicit equivalence relation on
  `BurdeSteinhoff4` tags capturing parameter symmetries.
* `Papers.«arxiv-2410.07957».burdeSteinhoff4_canonical_nonempty_lieEquiv_iff`: full pairwise
  non-isomorphism and parameter equivalence for canonical `BurdeSteinhoff4` Lie algebras.
* `Papers.«arxiv-2410.07957».zeroMulPoisson_burdeSteinhoff4_equiv_iff`: induced Poisson algebra
  isomorphism criterion for zero-multiplication four-dimensional complex Poisson algebras.

## Source correspondence

* Supports `main` in `arXiv:2410.07957` (the $\mathcal{A}_{01}$ case via Burde and Steinhoff 1999,
  Lemma 3).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_07957

/-! ### Part A: Scalar Jordan Helpers and Intra-Family Parameter Equivalences -/

section ParameterEquivalences

private lemma jordan_scalar_zero (a p q : ℂ) (hp : a * p = p) (hq : a * q = p + q) :
    p = 0 := by
  by_cases ha : a = 1
  · subst ha; rw [one_mul] at hq; exact add_eq_right.mp hq.symm
  · have h1 : (a - 1) * p = 0 := by linear_combination hp
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr ha)

private lemma lie4G5_eq_of_lieEquiv_of_ne_one {α β : ℂ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (e : Lie4G5 α ≃ₗ⁅ℂ⁆ Lie4G5 β) : α = β := by
  let x := e (Lie4G5.e₁ α)
  let u := e (Lie4G5.e₂ α)
  let v := e (Lie4G5.e₃ α)
  let w := e (Lie4G5.e₄ α)
  have he2 : Lie4G5.e₂ α ∈ LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1 := by
    change Lie4G5.e₂ α ∈ (LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1 : Submodule ℂ (Lie4G5 α))
    rw [derivedOne_lie4G5_ne_zero hα0]; exact Submodule.subset_span (by simp)
  have he3 : Lie4G5.e₃ α ∈ LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1 := by
    change Lie4G5.e₃ α ∈ (LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1 : Submodule ℂ (Lie4G5 α))
    rw [derivedOne_lie4G5_ne_zero hα0]; exact Submodule.subset_span (by simp)
  have he4 : Lie4G5.e₄ α ∈ LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1 := by
    change Lie4G5.e₄ α ∈ (LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1 : Submodule ℂ (Lie4G5 α))
    rw [derivedOne_lie4G5_ne_zero hα0]; exact Submodule.subset_span (by simp)
  have hu1 : u.x₁ = 0 := derivedOne_lie4G5_x₁_eq_zero (mem_derivedOne_map_of_lieEquiv e he2)
  have hv1 : v.x₁ = 0 := derivedOne_lie4G5_x₁_eq_zero (mem_derivedOne_map_of_lieEquiv e he3)
  have hw1 : w.x₁ = 0 := derivedOne_lie4G5_x₁_eq_zero (mem_derivedOne_map_of_lieEquiv e he4)
  have hxu : ⁅x, u⁆ = u := by
    change ⁅e (Lie4G5.e₁ α), e (Lie4G5.e₂ α)⁆ = e (Lie4G5.e₂ α)
    rw [← e.map_lie, Lie4G5.lie_e₁_e₂]
  have hxv : ⁅x, v⁆ = u + v := by
    change ⁅e (Lie4G5.e₁ α), e (Lie4G5.e₃ α)⁆ = e (Lie4G5.e₂ α) + e (Lie4G5.e₃ α)
    rw [← e.map_lie, Lie4G5.lie_e₁_e₃, map_add]
  have hxw : ⁅x, w⁆ = α • w := by
    change ⁅e (Lie4G5.e₁ α), e (Lie4G5.e₄ α)⁆ = α • e (Lie4G5.e₄ α)
    rw [← e.map_lie, Lie4G5.lie_e₁_e₄, map_smul]
  have hu3 : u.x₃ = 0 := jordan_scalar_zero x.x₁ u.x₃ v.x₃
    (by simpa [hu1] using congr_arg CoordLie4.x₃ hxu)
    (by simpa [hv1] using congr_arg CoordLie4.x₃ hxv)
  have hu4 : u.x₄ = 0 := jordan_scalar_zero (x.x₁ * β) u.x₄ v.x₄
    (by
      have h := congr_arg CoordLie4.x₄ hxu; simp only [CoordLie4.lie_x₄, hu1] at h
      linear_combination h)
    (by
      have h := congr_arg CoordLie4.x₄ hxv; simp only [CoordLie4.lie_x₄, CoordLie4.add_x₄, hv1] at h
      linear_combination h)
  have hu_ne : u ≠ 0 := fun h ↦ coordLie4_e₂_ne_zero (e.injective (h.trans (map_zero e).symm))
  have hu2_ne : u.x₂ ≠ 0 := fun hu2 ↦ hu_ne (by ext <;> simp [hu1, hu2, hu3, hu4])
  have hx1 : x.x₁ = 1 := by
    have h := congr_arg CoordLie4.x₂ hxu; simp only [CoordLie4.lie_x₂, hu1, hu3] at h
    have h' : (x.x₁ - 1) * u.x₂ = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hu2_ne)
  have hw3 : w.x₃ = 0 := by
    have h := congr_arg CoordLie4.x₃ hxw
    simp only [CoordLie4.lie_x₃, CoordLie4.smul_x₃, hw1, hx1] at h
    have h' : (1 - α) * w.x₃ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hα1.symm)
  have hw2 : w.x₂ = 0 := by
    have h := congr_arg CoordLie4.x₂ hxw
    simp only [CoordLie4.lie_x₂, CoordLie4.smul_x₂, hw1, hw3, hx1] at h
    have h' : (1 - α) * w.x₂ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hα1.symm)
  have hw_ne : w ≠ 0 := fun h ↦ coordLie4_e₄_ne_zero (e.injective (h.trans (map_zero e).symm))
  have hw4_ne : w.x₄ ≠ 0 := fun hw4 ↦ hw_ne (by ext <;> simp [hw1, hw2, hw3, hw4])
  have h4 := congr_arg CoordLie4.x₄ hxw
  simp only [CoordLie4.lie_x₄, CoordLie4.smul_x₄, hw1, hx1] at h4
  have h4' : (β - α) * w.x₄ = 0 := by linear_combination h4
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h4').resolve_right hw4_ne)).symm

/-- Parameter equivalence for the Jordan-plus-eigenvalue family:
$\mathfrak{g}_5(\alpha) \simeq \mathfrak{g}_5(\beta) \iff \alpha = \beta$. -/
theorem lie4G5_nonempty_lieEquiv_iff (α β : ℂ) :
    Nonempty (Lie4G5 α ≃ₗ⁅ℂ⁆ Lie4G5 β) ↔ α = β := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨LieEquiv.refl⟩⟩
  have hdim := finrank_derivedOne_eq_of_lieEquiv e
  rw [finrank_derivedOne_lie4G5, finrank_derivedOne_lie4G5] at hdim
  by_cases hα0 : α = 0
  · subst hα0; by_contra hβ0
    have hβ' : β ≠ 0 := Ne.symm hβ0
    simp [hβ'] at hdim
  · have hβ0 : β ≠ 0 := by intro hβ0; subst hβ0; simp [hα0] at hdim
    by_cases hα1 : α = 1
    · subst hα1; by_contra hβ1
      exact hβ1 (lie4G5_eq_of_lieEquiv_of_ne_one hβ0 (Ne.symm hβ1) e.symm).symm
    · exact lie4G5_eq_of_lieEquiv_of_ne_one hα0 hα1 e

/-- Parameter equivalence for the diagonal Heisenberg extension family:
$(\mathfrak{n}_3 \rtimes_\alpha \mathbb{C}) \simeq (\mathfrak{n}_3 \rtimes_\beta \mathbb{C})
\iff (\alpha - \beta)(\alpha\beta - 1) = 0$. -/
theorem lie4HeisDiag_nonempty_lieEquiv_iff (α β : ℂ) :
    Nonempty (Lie4HeisDiag α ≃ₗ⁅ℂ⁆ Lie4HeisDiag β) ↔ (α - β) * (α * β - 1) = 0 := by
  constructor
  · rintro ⟨e⟩
    have hdim := finrank_derivedOne_eq_of_lieEquiv e
    rw [finrank_derivedOne_lie4HeisDiag, finrank_derivedOne_lie4HeisDiag] at hdim
    by_cases hα0 : α = 0
    · subst hα0
      have hβ0 : β = 0 := by by_contra hβ0; simp [hβ0] at hdim
      simp [hβ0]
    · have hβ0 : β ≠ 0 := by intro hβ0; subst hβ0; simp [hα0] at hdim
      let x := e (Lie4HeisDiag.e₁ α)
      let u := e (Lie4HeisDiag.e₂ α)
      let v := e (Lie4HeisDiag.e₃ α)
      have he2 : Lie4HeisDiag.e₂ α ∈ LieAlgebra.derivedSeries ℂ (Lie4HeisDiag α) 1 := by
        change Lie4HeisDiag.e₂ α ∈ (LieAlgebra.derivedSeries ℂ (Lie4HeisDiag α) 1 :
          Submodule ℂ (Lie4HeisDiag α))
        rw [derivedOne_lie4HeisDiag_ne_zero hα0]; exact Submodule.subset_span (by simp)
      have he3 : Lie4HeisDiag.e₃ α ∈ LieAlgebra.derivedSeries ℂ (Lie4HeisDiag α) 1 := by
        change Lie4HeisDiag.e₃ α ∈ (LieAlgebra.derivedSeries ℂ (Lie4HeisDiag α) 1 :
          Submodule ℂ (Lie4HeisDiag α))
        rw [derivedOne_lie4HeisDiag_ne_zero hα0]; exact Submodule.subset_span (by simp)
      have hu1 : u.x₁ = 0 :=
        derivedOne_lie4HeisDiag_x₁_eq_zero (mem_derivedOne_map_of_lieEquiv e he2)
      have hv1 : v.x₁ = 0 :=
        derivedOne_lie4HeisDiag_x₁_eq_zero (mem_derivedOne_map_of_lieEquiv e he3)
      have hxu : ⁅x, u⁆ = u := by
        change ⁅e (Lie4HeisDiag.e₁ α), e (Lie4HeisDiag.e₂ α)⁆ = e (Lie4HeisDiag.e₂ α)
        rw [← e.map_lie, Lie4HeisDiag.lie_e₁_e₂]
      have hxv : ⁅x, v⁆ = α • v := by
        change ⁅e (Lie4HeisDiag.e₁ α), e (Lie4HeisDiag.e₃ α)⁆ = α • e (Lie4HeisDiag.e₃ α)
        rw [← e.map_lie, Lie4HeisDiag.lie_e₁_e₃, map_smul]
      have huv_ne : ⁅u, v⁆ ≠ 0 := by
        change ⁅e (Lie4HeisDiag.e₂ α), e (Lie4HeisDiag.e₃ α)⁆ ≠ 0
        rw [← e.map_lie, Lie4HeisDiag.lie_e₂_e₃]
        exact fun h ↦ coordLie4_e₄_ne_zero (e.injective (h.trans (map_zero e).symm))
      have hdet : u.x₂ * v.x₃ - u.x₃ * v.x₂ ≠ 0 := fun hd ↦ huv_ne <| by
        ext <;> simp [hu1, hv1]; linear_combination hd
      have h1 : (x.x₁ - 1) * u.x₂ = 0 := by
        have h := congr_arg CoordLie4.x₂ hxu; simp only [CoordLie4.lie_x₂, hu1] at h
        linear_combination h
      have h2 : (x.x₁ * β - 1) * u.x₃ = 0 := by
        have h := congr_arg CoordLie4.x₃ hxu; simp only [CoordLie4.lie_x₃, hu1] at h
        linear_combination h
      have h3 : (x.x₁ - α) * v.x₂ = 0 := by
        have h := congr_arg CoordLie4.x₂ hxv
        simp only [CoordLie4.lie_x₂, CoordLie4.smul_x₂, hv1] at h; linear_combination h
      have h4 : (x.x₁ * β - α) * v.x₃ = 0 := by
        have h := congr_arg CoordLie4.x₃ hxv
        simp only [CoordLie4.lie_x₃, CoordLie4.smul_x₃, hv1] at h; linear_combination h
      by_cases h23 : u.x₂ * v.x₃ ≠ 0
      · have hx1 : x.x₁ = 1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (left_ne_zero_of_mul h23))
        have hαβ : α = β := by
          have := (mul_eq_zero.mp h4).resolve_right (right_ne_zero_of_mul h23)
          rw [hx1, one_mul] at this; exact (sub_eq_zero.mp this).symm
        simp [hαβ]
      · push Not at h23
        have h32 : u.x₃ * v.x₂ ≠ 0 := fun h0 ↦ hdet (by simp [h23, h0])
        have hx1 : x.x₁ = α :=
          sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (right_ne_zero_of_mul h32))
        have hprod : α * β - 1 = 0 := by
          have := (mul_eq_zero.mp h2).resolve_right (left_ne_zero_of_mul h32)
          rwa [hx1] at this
        simp [hprod]
  · intro h
    rcases mul_eq_zero.mp h with hsub | hprod
    · have hab : α = β := sub_eq_zero.mp hsub
      subst hab; exact ⟨LieEquiv.refl⟩
    · have hab : α * β = 1 := sub_eq_zero.mp hprod
      have hα : α ≠ 0 := left_ne_zero_of_mul_eq_one hab
      let v : Fin 4 → Lie4HeisDiag β :=
        ![α • Lie4HeisDiag.e₁ β, Lie4HeisDiag.e₃ β, Lie4HeisDiag.e₂ β, -Lie4HeisDiag.e₄ β]
      have hli : LinearIndependent ℂ v := by
        rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
        · have h : c 0 * α = 0 := by simpa [Fin.sum_univ_four, v] using congr_arg CoordLie4.x₁ hc
          exact (mul_eq_zero.mp h).resolve_right hα
        · simpa [Fin.sum_univ_four, v] using congr_arg CoordLie4.x₃ hc
        · simpa [Fin.sum_univ_four, v] using congr_arg CoordLie4.x₂ hc
        · simpa [Fin.sum_univ_four, v] using congr_arg CoordLie4.x₄ hc
      let b : Module.Basis (Fin 4) ℂ (Lie4HeisDiag β) := Module.Basis.mk hli
        (Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card hli, Fintype.card_fin, Lie4HeisDiag.finrank_eq])).ge
      have hb0 : b 0 = α • Lie4HeisDiag.e₁ β := by simp [b, v]
      have hb1 : b 1 = Lie4HeisDiag.e₃ β := by simp [b, v]
      have hb2 : b 2 = Lie4HeisDiag.e₂ β := by simp [b, v]
      have hb3 : b 3 = -Lie4HeisDiag.e₄ β := by simp [b, v]
      refine ⟨lieEquivCoordLie4OfBasis (fun x y z ↦ LieRing.leibniz_lie x y z) b
        ?_ ?_ ?_ ?_ ?_ ?_⟩
      · rw [hb0, hb1, smul_lie, Lie4HeisDiag.lie_e₁_e₃, smul_smul, hab, one_smul]; simp
      · rw [hb0, hb2, smul_lie, Lie4HeisDiag.lie_e₁_e₂]; simp
      · rw [hb0, hb3, smul_lie, lie_neg, Lie4HeisDiag.lie_e₁_e₄, smul_neg, smul_smul,
          show α * (1 + β) = 1 + α by linear_combination hab]
        simp [smul_neg]
      · rw [hb1, hb2, ← lie_skew (Lie4HeisDiag.e₃ β), Lie4HeisDiag.lie_e₂_e₃]; simp [hb3]
      · rw [hb1, hb3]; ext <;> simp
      · rw [hb2, hb3]; ext <;> simp

private lemma multiset_pair_eq {a₁ a₂ b₁ b₂ : ℂ}
    (h : ({a₁, a₂} : Multiset ℂ) = {b₁, b₂}) :
    (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
  change a₁ ::ₘ a₂ ::ₘ 0 = b₁ ::ₘ b₂ ::ₘ 0 at h
  rw [Multiset.cons_eq_cons] at h
  rcases h with ⟨rfl, h'⟩ | ⟨_, cs, h1, h2⟩
  · left; exact ⟨rfl, by simpa using h'⟩
  · have hcs : cs = 0 := by simpa using congr_arg Multiset.card h1
    subst hcs; right; exact ⟨by simpa using h2.symm, by simpa using h1⟩

private lemma multiset_triple_eq {a₁ a₂ a₃ b₁ b₂ b₃ : ℂ}
    (h : ({a₁, a₂, a₃} : Multiset ℂ) = {b₁, b₂, b₃}) :
    (a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃) ∨ (a₁ = b₁ ∧ a₂ = b₃ ∧ a₃ = b₂) ∨
    (a₁ = b₂ ∧ a₂ = b₁ ∧ a₃ = b₃) ∨ (a₁ = b₂ ∧ a₂ = b₃ ∧ a₃ = b₁) ∨
    (a₁ = b₃ ∧ a₂ = b₁ ∧ a₃ = b₂) ∨ (a₁ = b₃ ∧ a₂ = b₂ ∧ a₃ = b₁) := by
  change a₁ ::ₘ {a₂, a₃} = b₁ ::ₘ {b₂, b₃} at h
  rw [Multiset.cons_eq_cons] at h
  rcases h with ⟨rfl, h'⟩ | ⟨_, cs, h1, h2⟩
  · rcases multiset_pair_eq h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · obtain ⟨x, rfl⟩ : ∃ x : ℂ, cs = {x} := by
      have hc := congr_arg Multiset.card h1
      have h1' : Multiset.card cs = 1 := by simp at hc; omega
      exact Multiset.card_eq_one.mp h1'
    rcases multiset_pair_eq h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases multiset_pair_eq h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all

private lemma lie4G7_equiv_of_idx {α₁ β₁ α₂ β₂ c : ℂ} (hc : c ≠ 0) (i₀ i₁ i₂ : Fin 3)
    (hinj : Function.Injective ![i₀, i₁, i₂])
    (h0 : 1 = c * (![1, α₂, β₂] : Fin 3 → ℂ) i₀)
    (h1 : α₁ = c * (![1, α₂, β₂] : Fin 3 → ℂ) i₁)
    (h2 : β₁ = c * (![1, α₂, β₂] : Fin 3 → ℂ) i₂) :
    Nonempty (Lie4G7 α₁ β₁ ≃ₗ⁅ℂ⁆ Lie4G7 α₂ β₂) := by
  let u : Fin 3 → Lie4G7 α₂ β₂ := ![Lie4G7.e₂ α₂ β₂, Lie4G7.e₃ α₂ β₂, Lie4G7.e₄ α₂ β₂]
  let μ : Fin 3 → ℂ := ![1, α₂, β₂]
  have hu_x1 : ∀ k : Fin 3, (u k).x₁ = 0 := fun k ↦ by fin_cases k <;> simp [u]
  have hu_lie : ∀ k : Fin 3, ⁅Lie4G7.e₁ α₂ β₂, u k⁆ = μ k • u k := fun k ↦ by
    fin_cases k
    · simp [u, μ, Lie4G7.lie_e₁_e₂]
    · simp [u, μ, Lie4G7.lie_e₁_e₃]
    · simp [u, μ, Lie4G7.lie_e₁_e₄]
  let v : Fin 4 → Lie4G7 α₂ β₂ := ![c • Lie4G7.e₁ α₂ β₂, u i₀, u i₁, u i₂]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro d hd
    have hd0 : d 0 = 0 := by
      have h : d 0 * c = 0 := by
        simpa [Fin.sum_univ_four, v, hu_x1] using congr_arg CoordLie4.x₁ hd
      exact (mul_eq_zero.mp h).resolve_right hc
    have hli3 : LinearIndependent ℂ (u ∘ ![i₀, i₁, i₂]) :=
      linearIndependent_coordLie4_e₂_e₃_e₄.comp ![i₀, i₁, i₂] hinj
    have hd3 := Fintype.linearIndependent_iff.mp hli3 ![d 1, d 2, d 3] (by
      simpa [Fin.sum_univ_three, Fin.sum_univ_four, v, hd0] using hd)
    intro i; fin_cases i
    · exact hd0
    · exact hd3 0
    · exact hd3 1
    · exact hd3 2
  let b : Module.Basis (Fin 4) ℂ (Lie4G7 α₂ β₂) := Module.Basis.mk hli
    (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Fintype.card_fin, Lie4G7.finrank_eq])).ge
  have hb0 : b 0 = c • Lie4G7.e₁ α₂ β₂ := by simp [b, v]
  have hb1 : b 1 = u i₀ := by simp [b, v]
  have hb2 : b 2 = u i₁ := by simp [b, v]
  have hb3 : b 3 = u i₂ := by simp [b, v]
  refine ⟨lieEquivCoordLie4OfBasis (fun x y z ↦ LieRing.leibniz_lie x y z) b
    ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [hb0, hb1, smul_lie, hu_lie, smul_smul, ← h0]; simp
  · rw [hb0, hb2, smul_lie, hu_lie, smul_smul, ← h1]; simp
  · rw [hb0, hb3, smul_lie, hu_lie, smul_smul, ← h2]; simp
  · rw [hb1, hb2]; ext <;> simp [hu_x1]
  · rw [hb1, hb3]; ext <;> simp [hu_x1]
  · rw [hb2, hb3]; ext <;> simp [hu_x1]

private lemma multiset_triple_perm {x y z : ℂ} :
    ({x, y, z} : Multiset ℂ) = {x, z, y} ∧ ({x, y, z} : Multiset ℂ) = {y, x, z} ∧
    ({x, y, z} : Multiset ℂ) = {y, z, x} ∧ ({x, y, z} : Multiset ℂ) = {z, x, y} ∧
    ({x, y, z} : Multiset ℂ) = {z, y, x} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change x ::ₘ y ::ₘ z ::ₘ 0 = x ::ₘ z ::ₘ y ::ₘ 0; rw [Multiset.cons_swap y z]
  · change x ::ₘ y ::ₘ z ::ₘ 0 = y ::ₘ x ::ₘ z ::ₘ 0; rw [Multiset.cons_swap x y]
  · change x ::ₘ y ::ₘ z ::ₘ 0 = y ::ₘ z ::ₘ x ::ₘ 0
    rw [Multiset.cons_swap x y, Multiset.cons_swap x z]
  · change x ::ₘ y ::ₘ z ::ₘ 0 = z ::ₘ x ::ₘ y ::ₘ 0
    rw [Multiset.cons_swap y z, Multiset.cons_swap x z]
  · change x ::ₘ y ::ₘ z ::ₘ 0 = z ::ₘ y ::ₘ x ::ₘ 0
    rw [Multiset.cons_swap x y, Multiset.cons_swap x z, Multiset.cons_swap y z]

/-- Parameter equivalence for the diagonal abelian-nilradical family:
$\mathfrak{g}_7(\alpha_1, \beta_1) \simeq \mathfrak{g}_7(\alpha_2, \beta_2)$ if and only if
$\{1, \alpha_1, \beta_1\}$ and $\{1, \alpha_2, \beta_2\}$ agree as multisets up to a nonzero scalar
factor. -/
theorem lie4G7_nonempty_lieEquiv_iff (α₁ β₁ α₂ β₂ : ℂ) :
    Nonempty (Lie4G7 α₁ β₁ ≃ₗ⁅ℂ⁆ Lie4G7 α₂ β₂) ↔
      ∃ c : ℂ, c ≠ 0 ∧ ({1, α₁, β₁} : Multiset ℂ) = {c, c * α₂, c * β₂} := by
  constructor
  · rintro ⟨e⟩
    let x := e (Lie4G7.e₁ α₁ β₁)
    let v : Fin 3 → Lie4G7 α₂ β₂ :=
      ![e (Lie4G7.e₂ α₁ β₁), e (Lie4G7.e₃ α₁ β₁), e (Lie4G7.e₄ α₁ β₁)]
    have hmap : (Submodule.span ℂ {Lie4G7.e₂ α₁ β₁, Lie4G7.e₃ α₁ β₁, Lie4G7.e₄ α₁ β₁}).map
        (e : Lie4G7 α₁ β₁ →ₗ[ℂ] Lie4G7 α₂ β₂) =
        Submodule.span ℂ {Lie4G7.e₂ α₂ β₂, Lie4G7.e₃ α₂ β₂, Lie4G7.e₄ α₂ β₂} := by
      rw [← derivedOne_sup_center_lie4G7, ← derivedOne_sup_center_lie4G7, Submodule.map_sup,
        map_derivedOne_eq_of_lieEquiv, map_center_eq_of_lieEquiv]
    have hv_x1 : ∀ i : Fin 3, (v i).x₁ = 0 := fun i ↦ by
      have hmem : v i ∈ Submodule.span ℂ {Lie4G7.e₂ α₂ β₂, Lie4G7.e₃ α₂ β₂, Lie4G7.e₄ α₂ β₂} := by
        rw [← hmap]; refine Submodule.mem_map.mpr ?_
        fin_cases i
        · exact ⟨Lie4G7.e₂ α₁ β₁, Submodule.subset_span (by simp), rfl⟩
        · exact ⟨Lie4G7.e₃ α₁ β₁, Submodule.subset_span (by simp), rfl⟩
        · exact ⟨Lie4G7.e₄ α₁ β₁, Submodule.subset_span (by simp), rfl⟩
      refine Submodule.span_induction ?_ rfl
        (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun c a _ ha ↦ by simp [ha]) hmem
      rintro _ (rfl | rfl | rfl) <;> simp
    have hli : LinearIndependent ℂ v := by
      have hcomp : v = e.toLinearEquiv ∘
          ![Lie4G7.e₂ α₁ β₁, Lie4G7.e₃ α₁ β₁, Lie4G7.e₄ α₁ β₁] := by
        ext i <;> fin_cases i <;> rfl
      rw [hcomp]
      exact linearIndependent_coordLie4_e₂_e₃_e₄.map' e.toLinearEquiv.toLinearMap
        e.toLinearEquiv.ker
    let M : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ (![(v i).x₂, (v i).x₃, (v i).x₄] : Fin 3 → ℂ) j
    have hdet : M.det ≠ 0 := by
      intro h0
      obtain ⟨r, hr_ne, hrM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
      have hsum : ∑ i : Fin 3, r i • v i = 0 := by
        ext
        · simp [Fin.sum_univ_three, hv_x1]
        · simpa [Fin.sum_univ_three, Matrix.vecMul, dotProduct, M] using congrFun hrM 0
        · simpa [Fin.sum_univ_three, Matrix.vecMul, dotProduct, M] using congrFun hrM 1
        · simpa [Fin.sum_univ_three, Matrix.vecMul, dotProduct, M] using congrFun hrM 2
      exact hr_ne (funext (Fintype.linearIndependent_iff.mp hli r hsum))
    let l : Fin 3 → ℂ := ![1, α₁, β₁]
    let μ : Fin 3 → ℂ := ![x.x₁, x.x₁ * α₂, x.x₁ * β₂]
    have hl_lie : ∀ i : Fin 3, ⁅x, v i⁆ = l i • v i := fun i ↦ by
      fin_cases i
      · change ⁅e (Lie4G7.e₁ α₁ β₁), e (Lie4G7.e₂ α₁ β₁)⁆ = (1 : ℂ) • e (Lie4G7.e₂ α₁ β₁)
        rw [← e.map_lie, Lie4G7.lie_e₁_e₂, one_smul]
      · change ⁅e (Lie4G7.e₁ α₁ β₁), e (Lie4G7.e₃ α₁ β₁)⁆ = α₁ • e (Lie4G7.e₃ α₁ β₁)
        rw [← e.map_lie, Lie4G7.lie_e₁_e₃, map_smul]
      · change ⁅e (Lie4G7.e₁ α₁ β₁), e (Lie4G7.e₄ α₁ β₁)⁆ = β₁ • e (Lie4G7.e₄ α₁ β₁)
        rw [← e.map_lie, Lie4G7.lie_e₁_e₄, map_smul]
    have hmatch : ∀ i j : Fin 3, M i j ≠ 0 → l i = μ j := fun i j hij ↦ by
      have hcoord : μ j * M i j = l i * M i j := by
        fin_cases j
        · simpa [M, μ, hv_x1 i] using congr_arg CoordLie4.x₂ (hl_lie i)
        · have h := congr_arg CoordLie4.x₃ (hl_lie i)
          simp only [CoordLie4.lie_x₃, CoordLie4.smul_x₃, hv_x1 i] at h
          change x.x₁ * α₂ * (v i).x₃ = l i * (v i).x₃; linear_combination h
        · have h := congr_arg CoordLie4.x₄ (hl_lie i)
          simp only [CoordLie4.lie_x₄, CoordLie4.smul_x₄, hv_x1 i] at h
          change x.x₁ * β₂ * (v i).x₄ = l i * (v i).x₄; linear_combination h
      exact (mul_right_cancel₀ hij hcoord).symm
    have hcases :
        (M 0 0 ≠ 0 ∧ M 1 1 ≠ 0 ∧ M 2 2 ≠ 0) ∨ (M 0 0 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 2 1 ≠ 0) ∨
        (M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 2 2 ≠ 0) ∨ (M 0 1 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 2 0 ≠ 0) ∨
        (M 0 2 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 2 1 ≠ 0) ∨ (M 0 2 ≠ 0 ∧ M 1 1 ≠ 0 ∧ M 2 0 ≠ 0) := by
      by_contra hnone
      apply hdet; rw [Matrix.det_fin_three]
      push Not at hnone
      rcases hnone with ⟨h1, h2, h3, h4, h5, h6⟩
      have p1 : M 0 0 * M 1 1 * M 2 2 = 0 := by
        by_cases a : M 0 0 = 0
        · simp [a]
        · by_cases b : M 1 1 = 0
          · simp [b]
          · simp [h1 a b]
      have p2 : M 0 0 * M 1 2 * M 2 1 = 0 := by
        by_cases a : M 0 0 = 0
        · simp [a]
        · by_cases b : M 1 2 = 0
          · simp [b]
          · simp [h2 a b]
      have p3 : M 0 1 * M 1 0 * M 2 2 = 0 := by
        by_cases a : M 0 1 = 0
        · simp [a]
        · by_cases b : M 1 0 = 0
          · simp [b]
          · simp [h3 a b]
      have p4 : M 0 1 * M 1 2 * M 2 0 = 0 := by
        by_cases a : M 0 1 = 0
        · simp [a]
        · by_cases b : M 1 2 = 0
          · simp [b]
          · simp [h4 a b]
      have p5 : M 0 2 * M 1 0 * M 2 1 = 0 := by
        by_cases a : M 0 2 = 0
        · simp [a]
        · by_cases b : M 1 0 = 0
          · simp [b]
          · simp [h5 a b]
      have p6 : M 0 2 * M 1 1 * M 2 0 = 0 := by
        by_cases a : M 0 2 = 0
        · simp [a]
        · by_cases b : M 1 1 = 0
          · simp [b]
          · simp [h6 a b]
      linear_combination p1 - p2 - p3 + p4 + p5 - p6
    have hx1_ne : x.x₁ ≠ 0 := by
      intro hx0
      have hμ0 : ∀ j : Fin 3, μ j = 0 := fun j ↦ by fin_cases j <;> simp [μ, hx0]
      rcases hcases with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      all_goals
        have h10 := hmatch 0 _ h
        simp [l, hμ0] at h10
    refine ⟨x.x₁, hx1_ne, ?_⟩
    change ({l 0, l 1, l 2} : Multiset ℂ) = {μ 0, μ 1, μ 2}
    rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
      ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · rw [hmatch 0 0 ha, hmatch 1 1 hb, hmatch 2 2 hc]
    · rw [hmatch 0 0 ha, hmatch 1 2 hb, hmatch 2 1 hc]; exact multiset_triple_perm.1.symm
    · rw [hmatch 0 1 ha, hmatch 1 0 hb, hmatch 2 2 hc]; exact multiset_triple_perm.2.1.symm
    · rw [hmatch 0 1 ha, hmatch 1 2 hb, hmatch 2 0 hc]; exact multiset_triple_perm.2.2.1.symm
    · rw [hmatch 0 2 ha, hmatch 1 0 hb, hmatch 2 1 hc]; exact multiset_triple_perm.2.2.2.1.symm
    · rw [hmatch 0 2 ha, hmatch 1 1 hb, hmatch 2 0 hc]; exact multiset_triple_perm.2.2.2.2.symm
  · rintro ⟨c, hc, hms⟩
    rcases multiset_triple_eq hms with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact lie4G7_equiv_of_idx hc 0 1 2 (by decide)
        (by simpa using h0) (by simpa using h1) (by simpa using h2)
    · exact lie4G7_equiv_of_idx hc 0 2 1 (by decide)
        (by simpa using h0) (by simpa using h1) (by simpa using h2)
    · exact lie4G7_equiv_of_idx hc 1 0 2 (by decide)
        (by simpa using h0) (by simpa using h1) (by simpa using h2)
    · exact lie4G7_equiv_of_idx hc 1 2 0 (by decide)
        (by simpa using h0) (by simpa using h1) (by simpa using h2)
    · exact lie4G7_equiv_of_idx hc 2 0 1 (by decide)
        (by simpa using h0) (by simpa using h1) (by simpa using h2)
    · exact lie4G7_equiv_of_idx hc 2 1 0 (by decide)
        (by simpa using h0) (by simpa using h1) (by simpa using h2)

end ParameterEquivalences

/-! ### Part B: Structural Separation Predicates and Complete Pairwise Theorem -/

section PairwiseSeparation

private def HasAbelianDerived (L : Type*) [LieRing L] [LieAlgebra ℂ L] : Prop :=
  ∀ x y : L, x ∈ LieAlgebra.derivedSeries ℂ L 1 →
    y ∈ LieAlgebra.derivedSeries ℂ L 1 → ⁅x, y⁆ = 0

private def HasQuadAnnihilatorOnDerived (L : Type*) [LieRing L] [LieAlgebra ℂ L] : Prop :=
  ∀ x : L, ∃ c : ℂ, ∀ u : L, u ∈ LieAlgebra.derivedSeries ℂ L 1 →
    ⁅x, ⁅x, u⁆⁆ - (2 * c) • ⁅x, u⁆ + (c ^ 2) • u = 0

private def HasJordan2OnDerived (L : Type*) [LieRing L] [LieAlgebra ℂ L] : Prop :=
  ∃ x p q : L, p ∈ LieAlgebra.derivedSeries ℂ L 1 ∧ q ∈ LieAlgebra.derivedSeries ℂ L 1 ∧
    p ≠ 0 ∧ ⁅x, p⁆ = p ∧ ⁅x, q⁆ = p + q

private def HasJordan3OnDerived (L : Type*) [LieRing L] [LieAlgebra ℂ L] : Prop :=
  ∃ x p q r : L, p ∈ LieAlgebra.derivedSeries ℂ L 1 ∧ q ∈ LieAlgebra.derivedSeries ℂ L 1 ∧
    r ∈ LieAlgebra.derivedSeries ℂ L 1 ∧ p ≠ 0 ∧
    ⁅x, p⁆ = p ∧ ⁅x, q⁆ = p + q ∧ ⁅x, r⁆ = q + r

private def HasNonCommJordanOnDerived (L : Type*) [LieRing L] [LieAlgebra ℂ L] : Prop :=
  ∃ x u v : L, u ∈ LieAlgebra.derivedSeries ℂ L 1 ∧ v ∈ LieAlgebra.derivedSeries ℂ L 1 ∧
    ⁅u, v⁆ ≠ 0 ∧ ⁅x, u⁆ = u ∧ ⁅x, v⁆ = u + v

private lemma hasQuadAnnihilator_iff {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    HasQuadAnnihilatorOnDerived L₁ ↔ HasQuadAnnihilatorOnDerived L₂ := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h (e.symm x)
    refine ⟨c, fun u hu ↦ ?_⟩
    have h1 := congr_arg e (hc (e.symm u) (mem_derivedOne_map_of_lieEquiv e.symm hu))
    simpa [e.map_lie, e.apply_symm_apply] using h1
  · obtain ⟨c, hc⟩ := h (e x)
    refine ⟨c, fun u hu ↦ ?_⟩
    have h1 := congr_arg e.symm (hc (e u) (mem_derivedOne_map_of_lieEquiv e hu))
    simpa [e.symm.map_lie, e.symm_apply_apply] using h1

private lemma hasJordan2_iff {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    HasJordan2OnDerived L₁ ↔ HasJordan2OnDerived L₂ := by
  refine ⟨fun ⟨x, p, q, hp, hq, hne, h1, h2⟩ ↦
    ⟨e x, e p, e q, mem_derivedOne_map_of_lieEquiv e hp, mem_derivedOne_map_of_lieEquiv e hq,
      fun h ↦ hne (e.injective (h.trans (map_zero e).symm)),
      by rw [← e.map_lie, h1], by rw [← e.map_lie, h2, map_add]⟩,
    fun ⟨x, p, q, hp, hq, hne, h1, h2⟩ ↦
    ⟨e.symm x, e.symm p, e.symm q, mem_derivedOne_map_of_lieEquiv e.symm hp,
      mem_derivedOne_map_of_lieEquiv e.symm hq,
      fun h ↦ hne (e.symm.injective (h.trans (map_zero e.symm).symm)),
      by rw [← e.symm.map_lie, h1], by rw [← e.symm.map_lie, h2, map_add]⟩⟩

private lemma hasJordan3_iff {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    HasJordan3OnDerived L₁ ↔ HasJordan3OnDerived L₂ := by
  refine ⟨fun ⟨x, p, q, r, hp, hq, hr, hne, h1, h2, h3⟩ ↦
    ⟨e x, e p, e q, e r, mem_derivedOne_map_of_lieEquiv e hp, mem_derivedOne_map_of_lieEquiv e hq,
      mem_derivedOne_map_of_lieEquiv e hr,
      fun h ↦ hne (e.injective (h.trans (map_zero e).symm)),
      by rw [← e.map_lie, h1], by rw [← e.map_lie, h2, map_add],
      by rw [← e.map_lie, h3, map_add]⟩,
    fun ⟨x, p, q, r, hp, hq, hr, hne, h1, h2, h3⟩ ↦
    ⟨e.symm x, e.symm p, e.symm q, e.symm r, mem_derivedOne_map_of_lieEquiv e.symm hp,
      mem_derivedOne_map_of_lieEquiv e.symm hq, mem_derivedOne_map_of_lieEquiv e.symm hr,
      fun h ↦ hne (e.symm.injective (h.trans (map_zero e.symm).symm)),
      by rw [← e.symm.map_lie, h1], by rw [← e.symm.map_lie, h2, map_add],
      by rw [← e.symm.map_lie, h3, map_add]⟩⟩

private lemma hasNonCommJordan_iff {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    HasNonCommJordanOnDerived L₁ ↔ HasNonCommJordanOnDerived L₂ := by
  refine ⟨fun ⟨x, u, v, hu, hv, hne, h1, h2⟩ ↦
    ⟨e x, e u, e v, mem_derivedOne_map_of_lieEquiv e hu, mem_derivedOne_map_of_lieEquiv e hv,
      fun h ↦ hne (e.injective ((e.map_lie u v).trans (h.trans (map_zero e).symm))),
      by rw [← e.map_lie, h1], by rw [← e.map_lie, h2, map_add]⟩,
    fun ⟨x, u, v, hu, hv, hne, h1, h2⟩ ↦
    ⟨e.symm x, e.symm u, e.symm v, mem_derivedOne_map_of_lieEquiv e.symm hu,
      mem_derivedOne_map_of_lieEquiv e.symm hv,
      fun h ↦ hne (e.symm.injective ((e.symm.map_lie u v).trans (h.trans (map_zero e.symm).symm))),
      by rw [← e.symm.map_lie, h1], by rw [← e.symm.map_lie, h2, map_add]⟩⟩

private lemma not_hasQuadAnnihilator_lie4G3 : ¬ HasQuadAnnihilatorOnDerived Lie4G3 := by
  intro h; obtain ⟨c, hc⟩ := h Lie4G3.e₁
  have he2 : Lie4G3.e₂ ∈ LieAlgebra.derivedSeries ℂ Lie4G3 1 := by
    change Lie4G3.e₂ ∈ (LieAlgebra.derivedSeries ℂ Lie4G3 1 : Submodule ℂ Lie4G3)
    rw [derivedOne_lie4G3]; exact Submodule.subset_span (by simp)
  have he4 : Lie4G3.e₄ ∈ LieAlgebra.derivedSeries ℂ Lie4G3 1 := by
    change Lie4G3.e₄ ∈ (LieAlgebra.derivedSeries ℂ Lie4G3 1 : Submodule ℂ Lie4G3)
    rw [derivedOne_lie4G3]; exact Submodule.subset_span (by simp)
  have h4 := congr_arg CoordLie4.x₄ (hc Lie4G3.e₄ he4)
  have hc0 : c = 0 := sq_eq_zero_iff.mp (by simpa using h4)
  have h2 := congr_arg CoordLie4.x₂ (hc Lie4G3.e₂ he2)
  simp [hc0] at h2

private lemma hasQuadAnnihilator_lie4HeisDiag_zero :
    HasQuadAnnihilatorOnDerived (Lie4HeisDiag 0) := fun x ↦ ⟨x.x₁, fun u hu ↦ by
  have hu' : u ∈ (LieAlgebra.derivedSeries ℂ (Lie4HeisDiag 0) 1 :
      Submodule ℂ (Lie4HeisDiag 0)) := hu
  rw [derivedOne_lie4HeisDiag_zero, Submodule.mem_span_pair] at hu'
  rcases hu' with ⟨a, b, rfl⟩
  ext <;> simp <;> ring⟩

private lemma hasJordan2_lie4G5 (α : ℂ) : HasJordan2OnDerived (Lie4G5 α) := by
  have he2 : Lie4G5.e₂ α ∈ LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1 := by
    change Lie4G5.e₂ α ∈ (LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1 : Submodule ℂ (Lie4G5 α))
    by_cases hα : α = 0
    · subst hα; rw [derivedOne_lie4G5_zero]; exact Submodule.subset_span (by simp)
    · rw [derivedOne_lie4G5_ne_zero hα]; exact Submodule.subset_span (by simp)
  have he3 : Lie4G5.e₃ α ∈ LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1 := by
    change Lie4G5.e₃ α ∈ (LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1 : Submodule ℂ (Lie4G5 α))
    by_cases hα : α = 0
    · subst hα; rw [derivedOne_lie4G5_zero]; exact Submodule.subset_span (by simp)
    · rw [derivedOne_lie4G5_ne_zero hα]; exact Submodule.subset_span (by simp)
  exact ⟨Lie4G5.e₁ α, Lie4G5.e₂ α, Lie4G5.e₃ α, he2, he3, coordLie4_e₂_ne_zero,
    Lie4G5.lie_e₁_e₂, Lie4G5.lie_e₁_e₃⟩

private lemma not_hasJordan3_lie4G5 (α : ℂ) : ¬ HasJordan3OnDerived (Lie4G5 α) := by
  rintro ⟨x, p, q, r, hp, hq, hr, hpne, h1, h2, h3⟩
  have hp1 : p.x₁ = 0 := derivedOne_lie4G5_x₁_eq_zero hp
  have hq1 : q.x₁ = 0 := derivedOne_lie4G5_x₁_eq_zero hq
  have hr1 : r.x₁ = 0 := derivedOne_lie4G5_x₁_eq_zero hr
  have hp4 : p.x₄ = 0 := jordan_scalar_zero (x.x₁ * α) p.x₄ q.x₄
    (by have h := congr_arg CoordLie4.x₄ h1; simp only [CoordLie4.lie_x₄, hp1] at h
        linear_combination h)
    (by have h := congr_arg CoordLie4.x₄ h2
        simp only [CoordLie4.lie_x₄, CoordLie4.add_x₄, hq1] at h; linear_combination h)
  have hp3 : p.x₃ = 0 := jordan_scalar_zero x.x₁ p.x₃ q.x₃
    (by simpa [hp1] using congr_arg CoordLie4.x₃ h1)
    (by simpa [hq1] using congr_arg CoordLie4.x₃ h2)
  have hq3 : q.x₃ = 0 := jordan_scalar_zero x.x₁ q.x₃ r.x₃
    (by simpa [hq1, hp3] using congr_arg CoordLie4.x₃ h2)
    (by simpa [hr1] using congr_arg CoordLie4.x₃ h3)
  have hp2 : p.x₂ = 0 := jordan_scalar_zero x.x₁ p.x₂ q.x₂
    (by simpa [hp1, hp3] using congr_arg CoordLie4.x₂ h1)
    (by simpa [hq1, hq3] using congr_arg CoordLie4.x₂ h2)
  exact hpne (by ext <;> simp [hp1, hp2, hp3, hp4])

private lemma hasJordan3_lie4G6 : HasJordan3OnDerived Lie4G6 := by
  have he2 : Lie4G6.e₂ ∈ LieAlgebra.derivedSeries ℂ Lie4G6 1 := by
    change Lie4G6.e₂ ∈ (LieAlgebra.derivedSeries ℂ Lie4G6 1 : Submodule ℂ Lie4G6)
    rw [derivedOne_lie4G6]; exact Submodule.subset_span (by simp)
  have he3 : Lie4G6.e₃ ∈ LieAlgebra.derivedSeries ℂ Lie4G6 1 := by
    change Lie4G6.e₃ ∈ (LieAlgebra.derivedSeries ℂ Lie4G6 1 : Submodule ℂ Lie4G6)
    rw [derivedOne_lie4G6]; exact Submodule.subset_span (by simp)
  have he4 : Lie4G6.e₄ ∈ LieAlgebra.derivedSeries ℂ Lie4G6 1 := by
    change Lie4G6.e₄ ∈ (LieAlgebra.derivedSeries ℂ Lie4G6 1 : Submodule ℂ Lie4G6)
    rw [derivedOne_lie4G6]; exact Submodule.subset_span (by simp)
  exact ⟨Lie4G6.e₁, Lie4G6.e₂, Lie4G6.e₃, Lie4G6.e₄, he2, he3, he4, coordLie4_e₂_ne_zero,
    Lie4G6.lie_e₁_e₂, Lie4G6.lie_e₁_e₃, Lie4G6.lie_e₁_e₄⟩

private lemma not_hasJordan2_lie4G7 (α β : ℂ) : ¬ HasJordan2OnDerived (Lie4G7 α β) := by
  rintro ⟨x, p, q, hp, hq, hpne, h1, h2⟩
  have hp1 : p.x₁ = 0 := derivedOne_lie4G7_x₁_eq_zero hp
  have hq1 : q.x₁ = 0 := derivedOne_lie4G7_x₁_eq_zero hq
  have hp2 : p.x₂ = 0 := jordan_scalar_zero x.x₁ p.x₂ q.x₂
    (by simpa [hp1] using congr_arg CoordLie4.x₂ h1)
    (by simpa [hq1] using congr_arg CoordLie4.x₂ h2)
  have hp3 : p.x₃ = 0 := jordan_scalar_zero (x.x₁ * α) p.x₃ q.x₃
    (by have h := congr_arg CoordLie4.x₃ h1; simp only [CoordLie4.lie_x₃, hp1] at h
        linear_combination h)
    (by have h := congr_arg CoordLie4.x₃ h2
        simp only [CoordLie4.lie_x₃, CoordLie4.add_x₃, hq1] at h; linear_combination h)
  have hp4 : p.x₄ = 0 := jordan_scalar_zero (x.x₁ * β) p.x₄ q.x₄
    (by have h := congr_arg CoordLie4.x₄ h1; simp only [CoordLie4.lie_x₄, hp1] at h
        linear_combination h)
    (by have h := congr_arg CoordLie4.x₄ h2
        simp only [CoordLie4.lie_x₄, CoordLie4.add_x₄, hq1] at h; linear_combination h)
  exact hpne (by ext <;> simp [hp1, hp2, hp3, hp4])

private lemma not_hasJordan3_of_not_hasJordan2 {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (h : ¬ HasJordan2OnDerived L) : ¬ HasJordan3OnDerived L :=
  fun ⟨x, p, q, _, hp, hq, _, hne, h1, h2, _⟩ ↦ h ⟨x, p, q, hp, hq, hne, h1, h2⟩

private lemma not_hasNonCommJordan_lie4HeisDiag (α : ℂ) :
    ¬ HasNonCommJordanOnDerived (Lie4HeisDiag α) := by
  rintro ⟨x, u, v, hu, hv, hne, h1, h2⟩
  have hu1 : u.x₁ = 0 := derivedOne_lie4HeisDiag_x₁_eq_zero hu
  have hv1 : v.x₁ = 0 := derivedOne_lie4HeisDiag_x₁_eq_zero hv
  have hu2 : u.x₂ = 0 := jordan_scalar_zero x.x₁ u.x₂ v.x₂
    (by simpa [hu1] using congr_arg CoordLie4.x₂ h1)
    (by simpa [hv1] using congr_arg CoordLie4.x₂ h2)
  have hu3 : u.x₃ = 0 := jordan_scalar_zero (x.x₁ * α) u.x₃ v.x₃
    (by have h := congr_arg CoordLie4.x₃ h1; simp only [CoordLie4.lie_x₃, hu1] at h
        linear_combination h)
    (by have h := congr_arg CoordLie4.x₃ h2
        simp only [CoordLie4.lie_x₃, CoordLie4.add_x₃, hv1] at h; linear_combination h)
  exact hne (by ext <;> simp [hu1, hv1, hu2, hu3])

private lemma hasNonCommJordan_lie4HeisJordan : HasNonCommJordanOnDerived Lie4HeisJordan := by
  have he2 : Lie4HeisJordan.e₂ ∈ LieAlgebra.derivedSeries ℂ Lie4HeisJordan 1 := by
    change Lie4HeisJordan.e₂ ∈ (LieAlgebra.derivedSeries ℂ Lie4HeisJordan 1 :
      Submodule ℂ Lie4HeisJordan)
    rw [derivedOne_lie4HeisJordan]; exact Submodule.subset_span (by simp)
  have he3 : Lie4HeisJordan.e₃ ∈ LieAlgebra.derivedSeries ℂ Lie4HeisJordan 1 := by
    change Lie4HeisJordan.e₃ ∈ (LieAlgebra.derivedSeries ℂ Lie4HeisJordan 1 :
      Submodule ℂ Lie4HeisJordan)
    rw [derivedOne_lie4HeisJordan]; exact Submodule.subset_span (by simp)
  exact ⟨Lie4HeisJordan.e₁, Lie4HeisJordan.e₂, Lie4HeisJordan.e₃, he2, he3,
    by rw [Lie4HeisJordan.lie_e₂_e₃]; exact coordLie4_e₄_ne_zero,
    Lie4HeisJordan.lie_e₁_e₂, Lie4HeisJordan.lie_e₁_e₃⟩

private noncomputable def familyCode (L : Type*) [LieRing L] [LieAlgebra ℂ L] : ℕ := by
  classical
  let d := Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1)
  let z := Module.finrank ℂ (LieAlgebra.center ℂ L)
  let l2 := Module.finrank ℂ (LieModule.lowerCentralSeries ℂ L L 2)
  exact if d = 0 then 0
    else if d = 1 then if LieRing.IsNilpotent L then 2 else 1
    else if d = 2 then
      if LieRing.IsNilpotent L then 4
      else if z = 0 then if HasQuadAnnihilatorOnDerived L then 9 else 3
      else if l2 = 1 then 8
      else if HasJordan2OnDerived L then 5 else 7
    else if ¬ LieAlgebra.IsSolvable L then 11
    else if HasAbelianDerived L then
      if HasJordan3OnDerived L then 6 else if HasJordan2OnDerived L then 5 else 7
    else if HasNonCommJordanOnDerived L then 10 else 9

private lemma ite_eq_ite_of_iff {P Q : Prop} [Decidable P] [Decidable Q] {α : Type*}
    {a b c d : α} (h : P ↔ Q) (h1 : a = c) (h2 : b = d) :
    (if P then a else b) = (if Q then c else d) := by
  by_cases hP : P
  · simp [hP, h.mp hP, h1]
  · simp [hP, mt h.mpr hP, h2]

private lemma familyCode_eq_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    familyCode L₁ = familyCode L₂ := by
  classical
  unfold familyCode
  simp only [finrank_derivedOne_eq_of_lieEquiv e, finrank_center_eq_of_lieEquiv e,
    finrank_lcs_eq_of_lieEquiv e 2]
  refine ite_eq_ite_of_iff Iff.rfl rfl (ite_eq_ite_of_iff Iff.rfl
    (ite_eq_ite_of_iff e.nilpotent_iff_equiv_nilpotent rfl rfl)
    (ite_eq_ite_of_iff Iff.rfl
      (ite_eq_ite_of_iff e.nilpotent_iff_equiv_nilpotent rfl
        (ite_eq_ite_of_iff Iff.rfl
          (ite_eq_ite_of_iff (hasQuadAnnihilator_iff e) rfl rfl)
          (ite_eq_ite_of_iff Iff.rfl rfl
            (ite_eq_ite_of_iff (hasJordan2_iff e) rfl rfl))))
      (ite_eq_ite_of_iff (not_congr (LieAlgebra.solvable_iff_equiv_solvable e)) rfl
        (ite_eq_ite_of_iff (abelian_derivedOne_iff_of_lieEquiv e)
          (ite_eq_ite_of_iff (hasJordan3_iff e) rfl
            (ite_eq_ite_of_iff (hasJordan2_iff e) rfl rfl))
          (ite_eq_ite_of_iff (hasNonCommJordan_iff e) rfl rfl)))))

private def BurdeSteinhoff4.familyIdx : BurdeSteinhoff4 → ℕ
  | .abelian => 0
  | .g1 => 1
  | .g2 => 2
  | .g3 => 3
  | .g4 => 4
  | .g5 _ => 5
  | .g6 => 6
  | .g7 _ _ => 7
  | .abelianNilpExt => 8
  | .heisDiag _ => 9
  | .heisJordan => 10
  | .sl2PlusC => 11

private lemma familyCode_burdeSteinhoff4 {m : BurdeSteinhoff4} (hm : m.IsCanonical) :
    familyCode m.toLie = m.familyIdx := by
  cases m with
  | abelian =>
    simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4Abelian]
  | g1 =>
    simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4G1,
      not_isNilpotent_lie4G1]
  | g2 =>
    simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4G2, isNilpotent_lie4G2]
  | g3 =>
    simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4G3,
      not_isNilpotent_lie4G3, finrank_center_lie4G3, not_hasQuadAnnihilator_lie4G3]
  | g4 =>
    simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4G4, isNilpotent_lie4G4]
  | g5 α =>
    by_cases hα : α = 0
    · subst hα
      simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4G5,
        not_isNilpotent_lie4G5, finrank_center_lie4G5_zero, finrank_lcs_two_lie4G5_zero,
        hasJordan2_lie4G5]
    · have hab : HasAbelianDerived (Lie4G5 α) := abelian_derivedOne_lie4G5 α
      simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4G5, hα,
        isSolvable_lie4G5, hab, not_hasJordan3_lie4G5, hasJordan2_lie4G5]
  | g6 =>
    have hab : HasAbelianDerived Lie4G6 := abelian_derivedOne_lie4G6
    simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4G6,
      isSolvable_lie4G6, hab, hasJordan3_lie4G6]
  | g7 α β =>
    have hnot2 := not_hasJordan2_lie4G7 α β
    have hnot3 := not_hasJordan3_of_not_hasJordan2 hnot2
    by_cases hα : α = 0
    · subst hα
      have hβ : β ≠ 0 := hm.resolve_left (by simp)
      simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4G7_of_zero_one hβ,
        not_isNilpotent_lie4G7, finrank_center_lie4G7_of_zero_one hβ,
        finrank_lcs_two_lie4G7_of_zero_one hβ, hnot2]
    · by_cases hβ : β = 0
      · subst hβ
        simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4G7_of_one_zero hα,
          not_isNilpotent_lie4G7, finrank_center_lie4G7_of_one_zero hα,
          finrank_lcs_two_lie4G7_of_one_zero hα, hnot2]
      · have hab : HasAbelianDerived (Lie4G7 α β) := abelian_derivedOne_lie4G7 α β
        simp [familyCode, BurdeSteinhoff4.familyIdx,
          finrank_derivedOne_lie4G7_of_both_ne_zero hα hβ, isSolvable_lie4G7, hab, hnot2, hnot3]
  | abelianNilpExt =>
    simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4AbelianNilpExt,
      not_isNilpotent_lie4AbelianNilpExt, finrank_center_lie4AbelianNilpExt,
      finrank_lcs_two_lie4AbelianNilpExt]
  | heisDiag α =>
    by_cases hα : α = 0
    · subst hα
      simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4HeisDiag,
        not_isNilpotent_lie4HeisDiag, finrank_center_lie4HeisDiag_zero,
        hasQuadAnnihilator_lie4HeisDiag_zero]
    · have hnab : ¬ HasAbelianDerived (Lie4HeisDiag α) :=
        not_abelian_derivedOne_lie4HeisDiag_ne_zero hα
      simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4HeisDiag, hα,
        isSolvable_lie4HeisDiag, hnab, not_hasNonCommJordan_lie4HeisDiag]
  | heisJordan =>
    have hnab : ¬ HasAbelianDerived Lie4HeisJordan := not_abelian_derivedOne_lie4HeisJordan
    simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4HeisJordan,
      isSolvable_lie4HeisJordan, hnab, hasNonCommJordan_lie4HeisJordan]
  | sl2PlusC =>
    simp [familyCode, BurdeSteinhoff4.familyIdx, finrank_derivedOne_lie4Sl2PlusC,
      not_isSolvable_lie4Sl2PlusC]

/-- Explicit parameter equivalence relation across the twelve `BurdeSteinhoff4` families. -/
@[expose, reducible]
def BurdeSteinhoff4.ParametersEquiv : BurdeSteinhoff4 → BurdeSteinhoff4 → Prop
  | .abelian, .abelian => True
  | .g1, .g1 => True
  | .g2, .g2 => True
  | .g3, .g3 => True
  | .g4, .g4 => True
  | .g5 α, .g5 β => α = β
  | .g6, .g6 => True
  | .g7 α₁ β₁, .g7 α₂ β₂ =>
      ∃ c : ℂ, c ≠ 0 ∧ ({1, α₁, β₁} : Multiset ℂ) = {c, c * α₂, c * β₂}
  | .abelianNilpExt, .abelianNilpExt => True
  | .heisDiag α, .heisDiag β => (α - β) * (α * β - 1) = 0
  | .heisJordan, .heisJordan => True
  | .sl2PlusC, .sl2PlusC => True
  | _, _ => False

/-- Complete pairwise non-isomorphism and parameter equivalence for canonical `BurdeSteinhoff4`
complex Lie algebras. -/
theorem burdeSteinhoff4_canonical_nonempty_lieEquiv_iff {m₁ m₂ : BurdeSteinhoff4}
    (h₁ : m₁.IsCanonical) (h₂ : m₂.IsCanonical) :
    Nonempty (m₁.toLie ≃ₗ⁅ℂ⁆ m₂.toLie) ↔ BurdeSteinhoff4.ParametersEquiv m₁ m₂ := by
  have hneq : ∀ (h : m₁.familyIdx ≠ m₂.familyIdx), ¬ Nonempty (m₁.toLie ≃ₗ⁅ℂ⁆ m₂.toLie) :=
    fun h ⟨e⟩ ↦ h <| by
      rw [← familyCode_burdeSteinhoff4 h₁, ← familyCode_burdeSteinhoff4 h₂]
      exact familyCode_eq_of_lieEquiv e
  cases m₁ <;> cases m₂
  all_goals first
    | exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨LieEquiv.refl⟩⟩
    | exact lie4G5_nonempty_lieEquiv_iff _ _
    | exact lie4G7_nonempty_lieEquiv_iff _ _ _ _
    | exact lie4HeisDiag_nonempty_lieEquiv_iff _ _
    | exact ⟨fun hne ↦ False.elim (hneq (by simp [BurdeSteinhoff4.familyIdx]) hne), False.elim⟩

/-- Complete pairwise non-isomorphism and parameter equivalence for four-dimensional complex
zero-multiplication Poisson algebras `ZeroMulPoisson m.toLie`. -/
theorem zeroMulPoisson_burdeSteinhoff4_equiv_iff {m₁ m₂ : BurdeSteinhoff4}
    (h₁ : m₁.IsCanonical) (h₂ : m₂.IsCanonical) :
    Nonempty (ZeroMulPoisson m₁.toLie ≃ₚₐ[ℂ] ZeroMulPoisson m₂.toLie) ↔
      BurdeSteinhoff4.ParametersEquiv m₁ m₂ :=
  (ZeroMulPoisson.poissonAlgEquiv_iff_lieEquiv (R := ℂ)).trans
    (burdeSteinhoff4_canonical_nonempty_lieEquiv_iff h₁ h₂)

end PairwiseSeparation

end Papers.arxiv_2410_07957
