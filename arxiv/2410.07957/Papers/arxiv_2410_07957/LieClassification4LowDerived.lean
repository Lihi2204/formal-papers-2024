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

public import Papers.arxiv_2410_07957.LieClassification4Pairwise

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Classification of Four-Dimensional Complex Lie Algebras with $\dim [L, L] \le 1$

Constructive classification up to Lie algebra isomorphism of four-dimensional complex Lie algebras
$L$ whose derived ideal $[L, L]$ has complex dimension $0$ or $1$ into the canonical
`BurdeSteinhoff4` model families of Burde and Steinhoff (1999, Lemma 3), together with shared
two- and four-dimensional basis and restricted adjoint helpers, formalized under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».exists_burdeSteinhoff4_of_finrank_derivedOne_zero`: every
  four-dimensional complex Lie algebra with $\dim_{\mathbb{C}} [L, L] = 0$ is isomorphic to
  `BurdeSteinhoff4.abelian`.
* `Papers.«arxiv-2410.07957».exists_burdeSteinhoff4_of_finrank_derivedOne_one`: every
  four-dimensional complex Lie algebra with $\dim_{\mathbb{C}} [L, L] = 1$ is isomorphic to
  `BurdeSteinhoff4.g1` or `BurdeSteinhoff4.g2`.

## Source correspondence

* Supports `main` in `arXiv:2410.07957` (the $\mathcal{A}_{01}$ case via Burde and Steinhoff 1999,
  Lemma 3).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_07957

/-! ### Part A: Shared Linear-Algebraic, Basis, and Restricted Adjoint Helpers -/

namespace LowDerived

/-- Skew-symmetry of the Lie bracket written as $⁅x, y⁆ = -⁅y, x⁆$. -/
theorem lie_comm_neg {L : Type*} [LieRing L] (x y : L) : ⁅x, y⁆ = -⁅y, x⁆ :=
  (lie_skew x y).symm

/-- Every Lie bracket belongs to the first derived ideal $[L, L]$. -/
theorem bracket_mem_derivedOne {L : Type*} [LieRing L] [LieAlgebra ℂ L] (x y : L) :
    ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) := by
  rw [LieAlgebra.coe_derivedSeries_one_eq]
  exact Submodule.subset_span ⟨x, y, rfl⟩

/-- Dimension of the span of a single vector over $\mathbb{C}$ is at most one. -/
theorem finrank_span_singleton_le_one {V : Type*} [AddCommGroup V] [Module ℂ V] (v : V) :
    Module.finrank ℂ (ℂ ∙ v) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; rw [Submodule.span_zero_singleton, finrank_bot]; omega
  · rw [finrank_span_singleton hv]

/-- Construct a `Fin 2` basis of a two-dimensional complex vector space from two linearly
independent vectors. -/
noncomputable def mkBasis2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 2) {v₀ v₁ : V}
    (hli : LinearIndependent ℂ ![v₀, v₁]) : Module.Basis (Fin 2) ℂ V :=
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hV])).ge

/-- Evaluation of `mkBasis2` at index `0`. -/
@[simp]
theorem mkBasis2_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 2) {v₀ v₁ : V} (hli : LinearIndependent ℂ ![v₀, v₁]) :
    mkBasis2 hV hli 0 = v₀ := by
  simp [mkBasis2]

/-- Evaluation of `mkBasis2` at index `1`. -/
@[simp]
theorem mkBasis2_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 2) {v₀ v₁ : V} (hli : LinearIndependent ℂ ![v₀, v₁]) :
    mkBasis2 hV hli 1 = v₁ := by
  simp [mkBasis2]

/-- Linear independence of the two vectors of a `Fin 2` basis. -/
theorem basis2_linearIndependent {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 2) ℂ V) : LinearIndependent ℂ ![b 0, b 1] := by
  convert b.linearIndependent
  ext i; fin_cases i <;> rfl

/-- Linear independence in the ambient space of the coerced vectors of a `Fin 2` submodule
basis. -/
theorem basis2_coe_linearIndependent {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Submodule ℂ V} (b : Module.Basis (Fin 2) ℂ S) :
    LinearIndependent ℂ ![(b 0 : V), (b 1 : V)] := by
  have h := (basis2_linearIndependent b).map' S.subtype S.ker_subtype
  convert h using 1
  ext i; fin_cases i <;> rfl

/-- Coordinate expansion of a vector with respect to a `Fin 2` basis. -/
theorem eq_repr_of_basis2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 2) ℂ V) (u : V) :
    u = b.repr u 0 • b 0 + b.repr u 1 • b 1 := by
  conv_lhs => rw [← b.sum_repr u]
  rw [Fin.sum_univ_two]

/-- Ambient coordinate expansion of an element of a submodule $S$ in a `Fin 2` basis of $S$. -/
theorem coe_eq_repr_of_basis2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Submodule ℂ V} (b : Module.Basis (Fin 2) ℂ S) {u : V} (hu : u ∈ S) :
    u = b.repr ⟨u, hu⟩ 0 • (b 0 : V) + b.repr ⟨u, hu⟩ 1 • (b 1 : V) := by
  have h := congr_arg Subtype.val (eq_repr_of_basis2 b ⟨u, hu⟩)
  simpa using h

/-- Equating coordinates with respect to a `Fin 2` basis. -/
theorem coeff_eq_of_basis2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 2) ℂ V) {a₀ a₁ c₀ c₁ : ℂ}
    (h : a₀ • b 0 + a₁ • b 1 = c₀ • b 0 + c₁ • b 1) : a₀ = c₀ ∧ a₁ = c₁ := by
  have h0 := congr_arg (fun v ↦ b.repr v 0) h
  have h1 := congr_arg (fun v ↦ b.repr v 1) h
  simp only [map_add, map_smul, Module.Basis.repr_self] at h0 h1
  exact ⟨by simpa using h0, by simpa using h1⟩

/-- Construct a `Fin 4` basis of a four-dimensional complex vector space from four linearly
independent vectors. -/
noncomputable def mkBasis4 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 4) {v₀ v₁ v₂ v₃ : V}
    (hli : LinearIndependent ℂ ![v₀, v₁, v₂, v₃]) : Module.Basis (Fin 4) ℂ V :=
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hV])).ge

/-- Evaluation of `mkBasis4` at index `0`. -/
@[simp]
theorem mkBasis4_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 4) {v₀ v₁ v₂ v₃ : V}
    (hli : LinearIndependent ℂ ![v₀, v₁, v₂, v₃]) :
    mkBasis4 hV hli 0 = v₀ := by
  simp [mkBasis4]

/-- Evaluation of `mkBasis4` at index `1`. -/
@[simp]
theorem mkBasis4_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 4) {v₀ v₁ v₂ v₃ : V}
    (hli : LinearIndependent ℂ ![v₀, v₁, v₂, v₃]) :
    mkBasis4 hV hli 1 = v₁ := by
  simp [mkBasis4]

/-- Evaluation of `mkBasis4` at index `2`. -/
@[simp]
theorem mkBasis4_two {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 4) {v₀ v₁ v₂ v₃ : V}
    (hli : LinearIndependent ℂ ![v₀, v₁, v₂, v₃]) :
    mkBasis4 hV hli 2 = v₂ := by
  simp [mkBasis4]

/-- Evaluation of `mkBasis4` at index `3`. -/
@[simp]
theorem mkBasis4_three {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 4) {v₀ v₁ v₂ v₃ : V}
    (hli : LinearIndependent ℂ ![v₀, v₁, v₂, v₃]) :
    mkBasis4 hV hli 3 = v₃ := by
  simp [mkBasis4]

/-- Invertible $2 \times 2$ linear combinations preserve linear independence of a pair. -/
theorem linearIndependent_pair_of_det {V : Type*} [AddCommGroup V] [Module ℂ V]
    {u₀ u₁ : V} (hu : LinearIndependent ℂ ![u₀, u₁]) {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    LinearIndependent ℂ ![a • u₀ + b • u₁, c • u₀ + d • u₁] := by
  rw [Fintype.linearIndependent_iff]
  intro k hk
  have hsum : (k 0 * a + k 1 * c) • u₀ + (k 0 * b + k 1 * d) • u₁ = 0 := by
    calc (k 0 * a + k 1 * c) • u₀ + (k 0 * b + k 1 * d) • u₁
        = k 0 • (a • u₀ + b • u₁) + k 1 • (c • u₀ + d • u₁) := by module
      _ = 0 := by simpa [Fin.sum_univ_two] using hk
  have h01 := (Fintype.linearIndependent_iff.mp hu) ![k 0 * a + k 1 * c, k 0 * b + k 1 * d]
    (by simpa [Fin.sum_univ_two] using hsum)
  have eq0 : k 0 * a + k 1 * c = 0 := h01 0
  have eq1 : k 0 * b + k 1 * d = 0 := h01 1
  have hk0 : k 0 * (a * d - b * c) = 0 := by linear_combination d * eq0 - c * eq1
  have hk1 : k 1 * (a * d - b * c) = 0 := by linear_combination a * eq1 - b * eq0
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hk0).resolve_right hdet
  · exact (mul_eq_zero.mp hk1).resolve_right hdet

/-- Extend any nonzero vector in a two-dimensional complex vector space to a `Fin 2` basis. -/
theorem exists_basis2_extending {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 2) {v₀ : V} (hv₀ : v₀ ≠ 0) :
    ∃ b : Module.Basis (Fin 2) ℂ V, b 0 = v₀ := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (ℂ ∙ v₀)
  have hQdim : Module.finrank ℂ Q = 1 := by
    have h1 : Module.finrank ℂ (ℂ ∙ v₀) = 1 := finrank_span_singleton hv₀
    have h := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ v₀) Q
    rw [hQ.sup_eq_top, hQ.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at h
    omega
  let bQ := Module.finBasisOfFinrankEq ℂ Q hQdim
  let v₁ : V := (bQ 0 : V)
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ bQ.ne_zero 0 (Subtype.ext h0)
  have hli : LinearIndependent ℂ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v₀ + c 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1_mem : c 1 • v₁ ∈ (ℂ ∙ v₀) ⊓ Q := by
      refine ⟨?_, Q.smul_mem _ (bQ 0).property⟩
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₀))
    rw [hQ.disjoint.eq_bot, Submodule.mem_bot] at hc1_mem
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hc1_mem).resolve_right hv₁_ne
    have hc0 : c 0 = 0 := (smul_eq_zero.mp (by simpa [hc1] using hsum)).resolve_right hv₀
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  exact ⟨mkBasis2 hV hli, mkBasis2_zero hV hli⟩

/-- Four-vector linear independence from a pair disjoint from a submodule $D$ and a linearly
independent pair inside $D$. -/
theorem linearIndependent_four_of_span_disjoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D : Submodule ℂ V} {w₀ w₁ u₀ u₁ : V}
    (hdisj : ∀ a b : ℂ, a • w₀ + b • w₁ ∈ D → a = 0 ∧ b = 0)
    (hu₀ : u₀ ∈ D) (hu₁ : u₁ ∈ D) (hu : LinearIndependent ℂ ![u₀, u₁]) :
    LinearIndependent ℂ ![w₀, w₁, u₀, u₁] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : (c 0 • w₀ + c 1 • w₁) + (c 2 • u₀ + c 3 • u₁) = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hc
  have hmem : c 0 • w₀ + c 1 • w₁ ∈ D := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact D.neg_mem (D.add_mem (D.smul_mem _ hu₀) (D.smul_mem _ hu₁))
  obtain ⟨hc0, hc1⟩ := hdisj (c 0) (c 1) hmem
  have hu_eq : c 2 • u₀ + c 3 • u₁ = 0 := by simpa [hc0, hc1] using hsum
  have h23 := (Fintype.linearIndependent_iff.mp hu) ![c 2, c 3]
    (by simpa [Fin.sum_univ_two] using hu_eq)
  intro i; fin_cases i
  · exact hc0
  · exact hc1
  · exact h23 0
  · exact h23 1

/-- Invertible $2 \times 2$ linear combinations preserve span disjointness from a submodule $D$. -/
theorem span_disjoint_of_det {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D : Submodule ℂ V} {w₀ w₁ : V}
    (hdisj : ∀ p q : ℂ, p • w₀ + q • w₁ ∈ D → p = 0 ∧ q = 0)
    {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    ∀ p q : ℂ, p • (a • w₀ + b • w₁) + q • (c • w₀ + d • w₁) ∈ D → p = 0 ∧ q = 0 := by
  intro p q hpq
  have hrew : (p * a + q * c) • w₀ + (p * b + q * d) • w₁ ∈ D := by
    convert hpq using 1; module
  obtain ⟨eq0, eq1⟩ := hdisj (p * a + q * c) (p * b + q * d) hrew
  have hp0 : p * (a * d - b * c) = 0 := by linear_combination d * eq0 - c * eq1
  have hq0 : q * (a * d - b * c) = 0 := by linear_combination a * eq1 - b * eq0
  exact ⟨(mul_eq_zero.mp hp0).resolve_right hdet, (mul_eq_zero.mp hq0).resolve_right hdet⟩

/-- Shifting basis vectors of a complementary subspace $Q$ by elements of $D$ preserves span
disjointness from $D$. -/
theorem span_disjoint_of_compl_shift {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D Q : Submodule ℂ V} (hQ : IsCompl D Q) (bQ : Module.Basis (Fin 2) ℂ Q)
    {d₀ d₁ : V} (hd₀ : d₀ ∈ D) (hd₁ : d₁ ∈ D) :
    ∀ p q : ℂ, p • ((bQ 0 : V) - d₀) + q • ((bQ 1 : V) - d₁) ∈ D → p = 0 ∧ q = 0 := by
  intro p q hpq
  have hmemD : p • (bQ 0 : V) + q • (bQ 1 : V) ∈ D := by
    have h1 : p • (bQ 0 : V) + q • (bQ 1 : V) =
        (p • ((bQ 0 : V) - d₀) + q • ((bQ 1 : V) - d₁)) + (p • d₀ + q • d₁) := by module
    rw [h1]
    exact D.add_mem hpq (D.add_mem (D.smul_mem p hd₀) (D.smul_mem q hd₁))
  have hmemQ : p • (bQ 0 : V) + q • (bQ 1 : V) ∈ Q :=
    Q.add_mem (Q.smul_mem p (bQ 0).property) (Q.smul_mem q (bQ 1).property)
  have hbot : p • (bQ 0 : V) + q • (bQ 1 : V) ∈ D ⊓ Q := ⟨hmemD, hmemQ⟩
  rw [hQ.disjoint.eq_bot, Submodule.mem_bot] at hbot
  have hQeq : p • bQ 0 + q • bQ 1 = 0 := Subtype.ext hbot
  have hli := (Fintype.linearIndependent_iff.mp bQ.linearIndependent) ![p, q]
    (by simpa [Fin.sum_univ_two] using hQeq)
  exact ⟨hli 0, hli 1⟩

/-- Swapping the middle two entries preserves linear independence of four vectors. -/
theorem linearIndependent_four_swap12 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {v₀ v₁ v₂ v₃ : V} (h : LinearIndependent ℂ ![v₀, v₁, v₂, v₃]) :
    LinearIndependent ℂ ![v₀, v₂, v₁, v₃] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • v₀ + c 2 • v₁ + c 1 • v₂ + c 3 • v₃ = 0 := by
    calc c 0 • v₀ + c 2 • v₁ + c 1 • v₂ + c 3 • v₃
        = c 0 • v₀ + c 1 • v₂ + c 2 • v₁ + c 3 • v₃ := by abel
      _ = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hc
  have h0 := (Fintype.linearIndependent_iff.mp h) ![c 0, c 2, c 1, c 3]
    (by simpa [Fin.sum_univ_four, add_assoc] using hsum)
  intro i; fin_cases i
  · exact h0 0
  · exact h0 2
  · exact h0 1
  · exact h0 3

/-- Cyclic permutation $(1, 3, 2)$ of the last three entries preserves linear independence of four
vectors. -/
theorem linearIndependent_four_perm_heis {V : Type*} [AddCommGroup V] [Module ℂ V]
    {v₀ v₁ v₂ v₃ : V} (h : LinearIndependent ℂ ![v₀, v₁, v₂, v₃]) :
    LinearIndependent ℂ ![v₀, v₃, v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • v₀ + c 2 • v₁ + c 3 • v₂ + c 1 • v₃ = 0 := by
    calc c 0 • v₀ + c 2 • v₁ + c 3 • v₂ + c 1 • v₃
        = c 0 • v₀ + c 1 • v₃ + c 2 • v₁ + c 3 • v₂ := by abel
      _ = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hc
  have h0 := (Fintype.linearIndependent_iff.mp h) ![c 0, c 2, c 3, c 1]
    (by simpa [Fin.sum_univ_four, add_assoc] using hsum)
  intro i; fin_cases i
  · exact h0 0
  · exact h0 3
  · exact h0 1
  · exact h0 2

/-- Restriction of the adjoint representation $x \mapsto \mathrm{ad}_x$ to a submodule
$D \subseteq L$ containing all Lie brackets. -/
def adSubmodule {L : Type*} [LieRing L] [LieAlgebra ℂ L] {D : Submodule ℂ L}
    (hbr : ∀ x y : L, ⁅x, y⁆ ∈ D) : L →ₗ[ℂ] Module.End ℂ D where
  toFun x := (LieAlgebra.ad ℂ L x).restrict fun u _ ↦ hbr x u
  map_add' x y := by ext u; exact add_lie x y u.1
  map_smul' c x := by ext u; exact smul_lie c x u.1

/-- Ambient coercion of `adSubmodule` applied to an element of $D$. -/
@[simp]
theorem coe_adSubmodule_apply {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {D : Submodule ℂ L} (hbr : ∀ x y : L, ⁅x, y⁆ ∈ D) (x : L) (u : D) :
    (adSubmodule hbr x u : L) = ⁅x, (u : L)⁆ := by
  rfl

/-- When $D$ is abelian, the restricted adjoint operators commute pairwise. -/
theorem adSubmodule_comm {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {D : Submodule ℂ L} (hbr : ∀ x y : L, ⁅x, y⁆ ∈ D)
    (hab : ∀ u ∈ D, ∀ v ∈ D, ⁅u, v⁆ = 0) (x y : L) (u : D) :
    adSubmodule hbr x (adSubmodule hbr y u) = adSubmodule hbr y (adSubmodule hbr x u) := by
  apply Subtype.ext
  change ⁅x, ⁅y, (u : L)⁆⁆ = ⁅y, ⁅x, (u : L)⁆⁆
  rw [LieRing.leibniz_lie x y u.1, hab ⁅x, y⁆ (hbr x y) u.1 u.2, zero_add]

end LowDerived

open LowDerived

section LowDerivedLocalHelpers

private lemma exists_basis3_extending {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 3) {v₀ : V} (hv₀ : v₀ ≠ 0) :
    ∃ v₁ v₂ : V, LinearIndependent ℂ ![v₀, v₁, v₂] ∧ Submodule.span ℂ {v₀, v₁, v₂} = ⊤ := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (ℂ ∙ v₀)
  have hQdim : Module.finrank ℂ Q = 2 := by
    have h1 : Module.finrank ℂ (ℂ ∙ v₀) = 1 := finrank_span_singleton hv₀
    have h := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ v₀) Q
    rw [hQ.sup_eq_top, hQ.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at h
    omega
  let bQ := Module.finBasisOfFinrankEq ℂ Q hQdim
  let v₁ : V := (bQ 0 : V)
  let v₂ : V := (bQ 1 : V)
  have hli : LinearIndependent ℂ ![v₀, v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v₀ + (c 1 • v₁ + c 2 • v₂) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc0_mem : c 0 • v₀ ∈ (ℂ ∙ v₀) ⊓ Q := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₀), ?_⟩
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact Q.neg_mem (Q.add_mem (Q.smul_mem _ (bQ 0).property) (Q.smul_mem _ (bQ 1).property))
    rw [hQ.disjoint.eq_bot, Submodule.mem_bot] at hc0_mem
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc0_mem).resolve_right hv₀
    have hQeq : (c 1 • bQ 0 + c 2 • bQ 1 : Q) = 0 :=
      Subtype.ext (by change c 1 • v₁ + c 2 • v₂ = 0; simpa [hc0] using hsum)
    have hliQ := (Fintype.linearIndependent_iff.mp bQ.linearIndependent) ![c 1, c 2]
      (by simpa [Fin.sum_univ_two] using hQeq)
    intro i; fin_cases i
    · exact hc0
    · exact hliQ 0
    · exact hliQ 1
  have htop : Submodule.span ℂ {v₀, v₁, v₂} = ⊤ := by
    have hrange : ({v₀, v₁, v₂} : Set V) = Set.range ![v₀, v₁, v₂] := by
      ext x; simp; tauto
    rw [hrange]
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hV])
  exact ⟨v₁, v₂, hli, htop⟩

private lemma linearIndependent_cons_of_not_mem_three {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : Submodule ℂ V} {w u₀ u₁ u₂ : V} (hw : w ∉ K)
    (hu₀ : u₀ ∈ K) (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K) (hli : LinearIndependent ℂ ![u₀, u₁, u₂]) :
    LinearIndependent ℂ ![w, u₀, u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • w + (c 1 • u₀ + c 2 • u₁ + c 3 • u₂) = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hc
  have hc0 : c 0 = 0 := by
    by_contra hne
    have hw_eq : w = (c 0)⁻¹ • (-(c 1 • u₀ + c 2 • u₁ + c 3 • u₂)) := by
      calc w = (c 0)⁻¹ • (c 0 • w) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (c 0)⁻¹ • (-(c 1 • u₀ + c 2 • u₁ + c 3 • u₂)) := by
          rw [eq_neg_of_add_eq_zero_left hsum]
    have hwK : w ∈ K := by
      rw [hw_eq]
      exact K.smul_mem _ (K.neg_mem (K.add_mem (K.add_mem (K.smul_mem _ hu₀) (K.smul_mem _ hu₁))
        (K.smul_mem _ hu₂)))
    exact hw hwK
  have hK : c 1 • u₀ + c 2 • u₁ + c 3 • u₂ = 0 := by simpa [hc0] using hsum
  have hli' := (Fintype.linearIndependent_iff.mp hli) ![c 1, c 2, c 3]
    (by simpa [Fin.sum_univ_three, add_assoc] using hK)
  intro i; fin_cases i
  · exact hc0
  · exact hli' 0
  · exact hli' 1
  · exact hli' 2

end LowDerivedLocalHelpers

/-! ### Part B: Dimension Zero ($\dim_{\mathbb{C}} [L, L] = 0$) -/

/-- Every four-dimensional complex Lie algebra with $\dim_{\mathbb{C}} [L, L] = 0$ is isomorphic
to the abelian Lie algebra `BurdeSteinhoff4.abelian`. -/
theorem exists_burdeSteinhoff4_of_finrank_derivedOne_zero {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] (hdim : Module.finrank ℂ L = 4)
    (hD : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 0) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  have hD_bot : (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = ⊥ :=
    Submodule.finrank_eq_zero.mp hD
  have hzero : ∀ x y : L, ⁅x, y⁆ = 0 := fun x y ↦ by
    have hm := bracket_mem_derivedOne x y
    rwa [hD_bot, Submodule.mem_bot] at hm
  let b := Module.finBasisOfFinrankEq ℂ L hdim
  refine ⟨.abelian, trivial, ⟨(lieEquivCoordLie4OfBasis
    (fun x y z ↦ LieRing.leibniz_lie x y z) b ?_ ?_ ?_ ?_ ?_ ?_).symm⟩⟩ <;>
    simp [hzero]

/-! ### Part C: Dimension One ($\dim_{\mathbb{C}} [L, L] = 1$) -/

section DimOneDerived

private lemma exists_g1_of_derivedOne_one_noncentral {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 4) {z : L} (hz_ne : z ≠ 0)
    (φ : L →ₗ[ℂ] ℂ) (hφ : ∀ x : L, ⁅x, z⁆ = φ x • z)
    (hbr : ∀ x y : L, ∃ c : ℂ, ⁅x, y⁆ = c • z) (hφ_ne : φ ≠ 0) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : L, φ x₀ ≠ 0 := by
    by_contra! hall
    exact hφ_ne (LinearMap.ext hall)
  let e₁ : L := (φ x₀)⁻¹ • x₀
  have hφ_e1 : φ e₁ = 1 := by simp [e₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hx₀]
  have he₁_z : ⁅e₁, z⁆ = z := by rw [hφ e₁, hφ_e1, one_smul]
  let K : Submodule ℂ L := LinearMap.ker φ
  have he₁_not_mem : e₁ ∉ K := by
    rw [LinearMap.mem_ker, hφ_e1]
    exact one_ne_zero
  have hz_mem : z ∈ K := by
    rw [LinearMap.mem_ker]
    have hzz : φ z • z = 0 := by rw [← hφ z, lie_self]
    exact (smul_eq_zero.mp hzz).resolve_right hz_ne
  have hK_dim : Module.finrank ℂ K = 3 := by
    have hrange : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun c _ ↦
      ⟨c • e₁, by rw [map_smul, hφ_e1, smul_eq_mul, mul_one]⟩
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    have htop1 : Module.finrank ℂ (⊤ : Submodule ℂ ℂ) = 1 := by
      rw [finrank_top, Module.finrank_self]
    rw [hrange, htop1, hdim] at hr
    change 1 + Module.finrank ℂ K = 4 at hr
    omega
  let zK : K := ⟨z, hz_mem⟩
  have hzK_ne : zK ≠ 0 := fun h0 ↦ hz_ne (congr_arg Subtype.val h0)
  obtain ⟨u₃K, u₄K, hliK, _⟩ := exists_basis3_extending hK_dim hzK_ne
  let u₃ : L := (u₃K : L)
  let u₄ : L := (u₄K : L)
  have hK_abelian : ∀ u ∈ K, ∀ v ∈ K, ⁅u, v⁆ = 0 := by
    intro u hu v hv
    obtain ⟨ω, hω⟩ := hbr u v
    obtain ⟨cu, hcu⟩ := hbr e₁ u
    obtain ⟨cv, hcv⟩ := hbr e₁ v
    have huz : ⁅u, z⁆ = 0 := by rw [hφ u, LinearMap.mem_ker.mp hu, zero_smul]
    have hvz : ⁅v, z⁆ = 0 := by rw [hφ v, LinearMap.mem_ker.mp hv, zero_smul]
    have hjac := LieRing.leibniz_lie e₁ u v
    rw [hω, lie_smul, he₁_z, hcu, hcv, smul_lie, lie_smul, lie_comm_neg z v, hvz, huz,
      neg_zero, smul_zero, smul_zero, add_zero] at hjac
    rw [hω, hjac]
  obtain ⟨c₃, hc₃⟩ := hbr e₁ u₃
  obtain ⟨c₄, hc₄⟩ := hbr e₁ u₄
  let e₃ : L := u₃ - c₃ • z
  let e₄ : L := u₄ - c₄ • z
  have he₃_mem : e₃ ∈ K := K.sub_mem u₃K.property (K.smul_mem c₃ hz_mem)
  have he₄_mem : e₄ ∈ K := K.sub_mem u₄K.property (K.smul_mem c₄ hz_mem)
  have hli_ze : LinearIndependent ℂ ![z, e₃, e₄] := by
    rw [Fintype.linearIndependent_iff]
    intro k hk
    have hsub : (k 0 - k 1 * c₃ - k 2 * c₄) • zK + k 1 • u₃K + k 2 • u₄K = 0 := by
      apply Subtype.ext
      calc (k 0 - k 1 * c₃ - k 2 * c₄) • z + k 1 • u₃ + k 2 • u₄
          = k 0 • z + k 1 • (u₃ - c₃ • z) + k 2 • (u₄ - c₄ • z) := by module
        _ = 0 := by simpa [Fin.sum_univ_three, e₃, e₄, add_assoc] using hk
    have h0 := (Fintype.linearIndependent_iff.mp hliK) ![k 0 - k 1 * c₃ - k 2 * c₄, k 1, k 2]
      (by simpa [Fin.sum_univ_three, add_assoc] using hsub)
    have hk1 : k 1 = 0 := h0 1
    have hk2 : k 2 = 0 := h0 2
    have hk0 : k 0 = 0 := by
      have h0' := h0 0; dsimp at h0'
      rw [hk1, hk2] at h0'; linear_combination h0'
    intro i; fin_cases i
    · exact hk0
    · exact hk1
    · exact hk2
  have hli4 : LinearIndependent ℂ ![e₁, z, e₃, e₄] :=
    linearIndependent_cons_of_not_mem_three he₁_not_mem hz_mem he₃_mem he₄_mem hli_ze
  refine ⟨.g1, trivial, ⟨(lieEquivCoordLie4OfBasis
    (fun x y w ↦ LieRing.leibniz_lie x y w) (mkBasis4 hdim hli4)
    ?_ ?_ ?_ ?_ ?_ ?_).symm⟩⟩
  · simp [he₁_z]
  · simp [e₃, lie_sub, hc₃, lie_smul, he₁_z]
  · simp [e₄, lie_sub, hc₄, lie_smul, he₁_z]
  · simp [hK_abelian z hz_mem e₃ he₃_mem]
  · simp [hK_abelian z hz_mem e₄ he₄_mem]
  · simp [hK_abelian e₃ he₃_mem e₄ he₄_mem]

private lemma exists_g2_of_derivedOne_one_central {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 4)
    (hD : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 1)
    {z : L} (hz_ne : z ≠ 0) (hz_cent : ∀ x : L, ⁅x, z⁆ = 0)
    (hbr : ∀ x y : L, ∃ c : ℂ, ⁅x, y⁆ = c • z) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (ℂ ∙ z)
  have hQ_dim : Module.finrank ℂ Q = 3 := by
    have h1 : Module.finrank ℂ (ℂ ∙ z) = 1 := finrank_span_singleton hz_ne
    have h := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ z) Q
    rw [hQ.sup_eq_top, hQ.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at h
    omega
  have hz_not_Q : z ∉ Q := fun hzQ ↦ hz_ne <| by
    have hm : z ∈ (ℂ ∙ z) ⊓ Q := ⟨Submodule.mem_span_singleton_self z, hzQ⟩
    rwa [hQ.disjoint.eq_bot, Submodule.mem_bot] at hm
  let bQ := Module.finBasisOfFinrankEq ℂ Q hQ_dim
  let w₁ : L := (bQ 0 : L)
  let w₂ : L := (bQ 1 : L)
  let w₃ : L := (bQ 2 : L)
  have hli_w : LinearIndependent ℂ ![w₁, w₂, w₃] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hQeq : (c 0 • bQ 0 + c 1 • bQ 1 + c 2 • bQ 2 : Q) = 0 :=
      Subtype.ext (by simpa [Fin.sum_univ_three, w₁, w₂, w₃, add_assoc] using hc)
    exact (Fintype.linearIndependent_iff.mp bQ.linearIndependent) c
      (by simpa [Fin.sum_univ_three, add_assoc] using hQeq)
  obtain ⟨α, hα⟩ := hbr w₁ w₂
  obtain ⟨β, hβ⟩ := hbr w₁ w₃
  obtain ⟨γ, hγ⟩ := hbr w₂ w₃
  have hnot_all_zero : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
    by_contra! hall
    rcases hall with ⟨rfl, rfl, rfl⟩
    have hli_wz : LinearIndependent ℂ ![z, w₁, w₂, w₃] :=
      linearIndependent_cons_of_not_mem_three hz_not_Q (bQ 0).property (bQ 1).property
        (bQ 2).property hli_w
    let bw := mkBasis4 hdim hli_wz
    have hspan := derivedOne_eq_span_of_basis4 bw
    have hzw : ∀ x : L, ⁅z, x⁆ = 0 := fun x ↦ by rw [lie_comm_neg z x, hz_cent x, neg_zero]
    simp only [bw, mkBasis4_zero, mkBasis4_one, mkBasis4_two, mkBasis4_three, hzw,
      hα, hβ, hγ, zero_smul] at hspan
    have hbot : (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = ⊥ := by
      rw [hspan]; simp
    have h0 : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = 0 := by
      rw [hbot, finrank_bot]
    exact one_ne_zero (hD.symm.trans h0)
  have hexists_Q : ∃ e₁ e₂ e₄ : L, e₁ ∈ Q ∧ e₂ ∈ Q ∧ e₄ ∈ Q ∧
      LinearIndependent ℂ ![e₁, e₂, e₄] ∧ ⁅e₁, e₂⁆ = z ∧ ⁅e₁, e₄⁆ = 0 ∧ ⁅e₂, e₄⁆ = 0 := by
    by_cases hα0 : α ≠ 0
    · refine ⟨α⁻¹ • w₁, w₂, w₃ + (α⁻¹ * γ) • w₁ - (α⁻¹ * β) • w₂,
        Q.smul_mem _ (bQ 0).property, (bQ 1).property,
        Q.sub_mem (Q.add_mem (bQ 2).property (Q.smul_mem _ (bQ 0).property))
          (Q.smul_mem _ (bQ 1).property), ?_, ?_, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro k hk
        have hsum : (k 0 * α⁻¹ + k 2 * (α⁻¹ * γ)) • w₁ +
            (k 1 - k 2 * (α⁻¹ * β)) • w₂ + k 2 • w₃ = 0 := by
          calc (k 0 * α⁻¹ + k 2 * (α⁻¹ * γ)) • w₁ + (k 1 - k 2 * (α⁻¹ * β)) • w₂ + k 2 • w₃
              = k 0 • (α⁻¹ • w₁) + k 1 • w₂ +
                k 2 • (w₃ + (α⁻¹ * γ) • w₁ - (α⁻¹ * β) • w₂) := by module
            _ = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hk
        have h0 := (Fintype.linearIndependent_iff.mp hli_w)
          ![k 0 * α⁻¹ + k 2 * (α⁻¹ * γ), k 1 - k 2 * (α⁻¹ * β), k 2]
          (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
        have hk2 : k 2 = 0 := h0 2
        have hk1 : k 1 = 0 := by
          have h1 := h0 1; dsimp at h1; rw [hk2] at h1; linear_combination h1
        have hk0 : k 0 = 0 := by
          have h0' := h0 0; dsimp at h0'; rw [hk2, zero_mul, add_zero] at h0'
          exact (mul_eq_zero.mp h0').resolve_right (inv_ne_zero hα0)
        intro i; fin_cases i
        · exact hk0
        · exact hk1
        · exact hk2
      · rw [smul_lie, hα, smul_smul, inv_mul_cancel₀ hα0, one_smul]
      · have hcancel : α⁻¹ * β * α = β := by
          calc α⁻¹ * β * α = β * (α⁻¹ * α) := by ring
            _ = β := by rw [inv_mul_cancel₀ hα0, mul_one]
        rw [smul_lie, lie_sub, lie_add, lie_smul, lie_smul, lie_self, smul_zero, add_zero,
          hβ, hα, smul_smul, hcancel, sub_self, smul_zero]
      · have hcancel : α⁻¹ * γ * α = γ := by
          calc α⁻¹ * γ * α = γ * (α⁻¹ * α) := by ring
            _ = γ := by rw [inv_mul_cancel₀ hα0, mul_one]
        rw [lie_sub, lie_add, lie_smul, lie_smul, lie_self, smul_zero, sub_zero,
          lie_comm_neg w₂ w₁, hγ, hα, smul_neg, smul_smul, hcancel, add_neg_cancel]
    · push Not at hα0
      by_cases hβ0 : β ≠ 0
      · refine ⟨β⁻¹ • w₁, w₃, w₂ - (β⁻¹ * γ) • w₁,
          Q.smul_mem _ (bQ 0).property, (bQ 2).property,
          Q.sub_mem (bQ 1).property (Q.smul_mem _ (bQ 0).property), ?_, ?_, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro k hk
          have hsum : (k 0 * β⁻¹ - k 2 * (β⁻¹ * γ)) • w₁ + k 2 • w₂ + k 1 • w₃ = 0 := by
            calc (k 0 * β⁻¹ - k 2 * (β⁻¹ * γ)) • w₁ + k 2 • w₂ + k 1 • w₃
                = k 0 • (β⁻¹ • w₁) + k 1 • w₃ + k 2 • (w₂ - (β⁻¹ * γ) • w₁) := by module
              _ = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hk
          have h0 := (Fintype.linearIndependent_iff.mp hli_w)
            ![k 0 * β⁻¹ - k 2 * (β⁻¹ * γ), k 2, k 1]
            (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
          have hk2 : k 2 = 0 := h0 1
          have hk1 : k 1 = 0 := h0 2
          have hk0 : k 0 = 0 := by
            have h0' := h0 0; dsimp at h0'; rw [hk2, zero_mul, sub_zero] at h0'
            exact (mul_eq_zero.mp h0').resolve_right (inv_ne_zero hβ0)
          intro i; fin_cases i
          · exact hk0
          · exact hk1
          · exact hk2
        · rw [smul_lie, hβ, smul_smul, inv_mul_cancel₀ hβ0, one_smul]
        · rw [smul_lie, lie_sub, lie_smul, lie_self, smul_zero, sub_zero, hα, hα0,
            zero_smul, smul_zero]
        · have hcancel : β⁻¹ * γ * β = γ := by
            calc β⁻¹ * γ * β = γ * (β⁻¹ * β) := by ring
              _ = γ := by rw [inv_mul_cancel₀ hβ0, mul_one]
          rw [lie_sub, lie_smul, lie_comm_neg w₃ w₂, lie_comm_neg w₃ w₁, hγ, hβ,
            smul_neg, sub_neg_eq_add, smul_smul, hcancel, neg_add_cancel]
      · push Not at hβ0
        have hγ0 : γ ≠ 0 := by tauto
        refine ⟨γ⁻¹ • w₂, w₃, w₁, Q.smul_mem _ (bQ 1).property, (bQ 2).property,
          (bQ 0).property, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro k hk
          have hsum : k 2 • w₁ + (k 0 * γ⁻¹) • w₂ + k 1 • w₃ = 0 := by
            calc k 2 • w₁ + (k 0 * γ⁻¹) • w₂ + k 1 • w₃
                = k 0 • (γ⁻¹ • w₂) + k 1 • w₃ + k 2 • w₁ := by module
              _ = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hk
          have h0 := (Fintype.linearIndependent_iff.mp hli_w) ![k 2, k 0 * γ⁻¹, k 1]
            (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
          intro i; fin_cases i
          · exact (mul_eq_zero.mp (h0 1)).resolve_right (inv_ne_zero hγ0)
          · exact h0 2
          · exact h0 0
        · rw [smul_lie, hγ, smul_smul, inv_mul_cancel₀ hγ0, one_smul]
        · rw [smul_lie, lie_comm_neg w₂ w₁, hα, hα0, zero_smul, neg_zero, smul_zero]
        · rw [lie_comm_neg w₃ w₁, hβ, hβ0, zero_smul, neg_zero]
  obtain ⟨e₁, e₂, e₄, he₁Q, he₂Q, he₄Q, hliQ, h12, h14, h24⟩ := hexists_Q
  have hli_z124 : LinearIndependent ℂ ![z, e₁, e₂, e₄] :=
    linearIndependent_cons_of_not_mem_three hz_not_Q he₁Q he₂Q he₄Q hliQ
  have hli_12z4 : LinearIndependent ℂ ![e₁, e₂, z, e₄] := by
    rw [Fintype.linearIndependent_iff]
    intro k hk
    have hsum : k 2 • z + k 0 • e₁ + k 1 • e₂ + k 3 • e₄ = 0 := by
      calc k 2 • z + k 0 • e₁ + k 1 • e₂ + k 3 • e₄
          = k 0 • e₁ + k 1 • e₂ + k 2 • z + k 3 • e₄ := by abel
        _ = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hk
    have h0 := (Fintype.linearIndependent_iff.mp hli_z124) ![k 2, k 0, k 1, k 3]
      (by simpa [Fin.sum_univ_four, add_assoc] using hsum)
    intro i; fin_cases i
    · exact h0 1
    · exact h0 2
    · exact h0 0
    · exact h0 3
  refine ⟨.g2, trivial, ⟨(lieEquivCoordLie4OfBasis
    (fun x y w ↦ LieRing.leibniz_lie x y w) (mkBasis4 hdim hli_12z4)
    ?_ ?_ ?_ ?_ ?_ ?_).symm⟩⟩
  · simp [h12]
  · simp [hz_cent e₁]
  · simp [h14]
  · simp [hz_cent e₂]
  · simp [h24]
  · simp [lie_comm_neg z e₄, hz_cent e₄]

/-- Every four-dimensional complex Lie algebra with $\dim_{\mathbb{C}} [L, L] = 1$ is isomorphic
to `BurdeSteinhoff4.g1` or `BurdeSteinhoff4.g2`. -/
theorem exists_burdeSteinhoff4_of_finrank_derivedOne_one {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] (hdim : Module.finrank ℂ L = 4)
    (hD : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 1) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  let D : Submodule ℂ L := (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
  have hD' : Module.finrank ℂ D = 1 := hD
  let bD := Module.finBasisOfFinrankEq ℂ D hD'
  let z : L := (bD 0 : L)
  have hz_ne : z ≠ 0 := fun h0 ↦ bD.ne_zero 0 (Subtype.ext h0)
  have hrep_D : ∀ u : D, (u : L) = bD.repr u 0 • z := fun u ↦ by
    have hr := congr_arg Subtype.val (bD.sum_repr u).symm
    simpa [Fin.sum_univ_one, z] using hr
  have hbr : ∀ x y : L, ∃ c : ℂ, ⁅x, y⁆ = c • z := fun x y ↦
    ⟨bD.repr ⟨⁅x, y⁆, bracket_mem_derivedOne x y⟩ 0,
      hrep_D ⟨⁅x, y⁆, bracket_mem_derivedOne x y⟩⟩
  let φ : L →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ bD.repr ⟨⁅x, z⁆, bracket_mem_derivedOne x z⟩ 0
      map_add' := fun x y ↦ by
        have heq : (⟨⁅x + y, z⁆, bracket_mem_derivedOne (x + y) z⟩ : D) =
            ⟨⁅x, z⁆, bracket_mem_derivedOne x z⟩ + ⟨⁅y, z⁆, bracket_mem_derivedOne y z⟩ :=
          Subtype.ext (add_lie x y z)
        rw [heq, map_add, Finsupp.add_apply]
      map_smul' := fun c x ↦ by
        have heq : (⟨⁅c • x, z⁆, bracket_mem_derivedOne (c • x) z⟩ : D) =
            c • ⟨⁅x, z⁆, bracket_mem_derivedOne x z⟩ :=
          Subtype.ext (smul_lie c x z)
        rw [heq, map_smul, Finsupp.smul_apply, RingHom.id_apply] }
  have hφ : ∀ x : L, ⁅x, z⁆ = φ x • z := fun x ↦ hrep_D ⟨⁅x, z⁆, bracket_mem_derivedOne x z⟩
  by_cases hφ_ne : φ = 0
  · refine exists_g2_of_derivedOne_one_central hdim hD hz_ne (fun x ↦ ?_) hbr
    rw [hφ x, hφ_ne, LinearMap.zero_apply, zero_smul]
  · exact exists_g1_of_derivedOne_one_noncentral hdim hz_ne φ hφ hbr hφ_ne

end DimOneDerived

end Papers.arxiv_2410_07957
