module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kexiang Cao, Fangyang Zheng, "Streets-Tian
   Conjecture on Lie algebras with codimension $2$ abelian ideals", arXiv:2410.04791 (v1),
   https://arxiv.org/abs/2410.04791. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04791.BracketConstants
public import Mathlib.Algebra.Lie.Solvable

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Adapted Admissible Frames in the Non-Abelian and Abelian Quotient Cases

Existence and normal-form classification of adapted admissible frames in both Case 1 (non-abelian
quotient $L / \mathfrak{a}$, filtration $\mathfrak{a}_J \subsetneq \mathfrak{b} \subsetneq
\mathfrak{a} \subsetneq \mathfrak{a}' \subsetneq L$, and generic / half-generic / degenerate
subtypes) and Case 2 (abelian quotient $L / \mathfrak{a}$ and rank $r_0 \le 2$), formalizing the
case-analysis constructions in Section 3 (lines 282–375) of Kexiang Cao and Fangyang Zheng,
*"Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals"*
(`arXiv:2410.04791v1`) under standard Lean axioms.

## Main declarations

- **Case 1 (non-abelian quotient)**:
  `Papers.arxiv_2410_04791.subalgebraAPrime`, `Papers.arxiv_2410_04791.subspaceB`,
  `Papers.arxiv_2410_04791.finrank_subalgebraAPrime_add_one`,
  `Papers.arxiv_2410_04791.finrank_subspaceB_add_three`,
  `Papers.arxiv_2410_04791.filtration_nonabelian`,
  `Papers.arxiv_2410_04791.apply_J_mem_subalgebraAPrime_sdiff`,
  `Papers.arxiv_2410_04791.apply_J_not_mem_subalgebraAPrime`,
  `Papers.arxiv_2410_04791.IsGenericJ`, `Papers.arxiv_2410_04791.IsHalfGenericJ`,
  `Papers.arxiv_2410_04791.IsDegenerateJ`,
  `Papers.arxiv_2410_04791.isGenericJ_or_isHalfGenericJ_or_isDegenerateJ`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.case1_classification_iff`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.abcd_cases`,
  `Papers.arxiv_2410_04791.exists_admissibleFrame_nonabelian`.
- **Case 2 (abelian quotient)**:
  `Papers.arxiv_2410_04791.rankAbelianCase`,
  `Papers.arxiv_2410_04791.rankAbelianCase_le_two`,
  `Papers.arxiv_2410_04791.rankAbelianCase_eq_zero_iff`,
  `Papers.arxiv_2410_04791.exists_admissibleFrame_abelian`.

## Source correspondence

In `main.tex` (Section 3, lines 282–375):
- `\label{a'andb}` (lines 286–298): `subalgebraAPrime`, `subspaceB`, `filtration_nonabelian`,
  `IsGenericJ`, `IsHalfGenericJ`, `IsDegenerateJ`.
- `\label{abcd3}` (lines 335–348): `IsAdmissibleFrame.case1_classification_iff`,
  `IsAdmissibleFrame.abcd_cases`, `exists_admissibleFrame_nonabelian`.
- Case 2 (lines 364–374): `rankAbelianCase`, `rankAbelianCase_le_two`,
  `rankAbelianCase_eq_zero_iff`, `exists_admissibleFrame_abelian`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2410_04791

noncomputable section

/-! ### 1. Case 1: Non-Abelian Quotient $L / \mathfrak{a}$ -/

section NonAbelianCase

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private lemma derivedSeries_one_toSubmodule (M : Type*) [LieRing M] [LieAlgebra ℝ M] :
    (LieAlgebra.derivedSeries ℝ M 1).toSubmodule =
      Submodule.span ℝ {⁅u, v⁆ | (u : M) (v : M)} := by
  simpa only [LieIdeal.toLieSubalgebra_toSubmodule] using LieAlgebra.coe_derivedSeries_one_eq ℝ M

/-- The Lie ideal $\mathfrak{a}' = \mathfrak{a} + [L, L]$. -/
def subalgebraAPrime (𝔞 : LieIdeal ℝ L) : LieIdeal ℝ L :=
  𝔞 ⊔ LieAlgebra.derivedSeries ℝ L 1

theorem subalgebraAPrime_def (𝔞 : LieIdeal ℝ L) :
    subalgebraAPrime 𝔞 = 𝔞 ⊔ LieAlgebra.derivedSeries ℝ L 1 := rfl

theorem le_subalgebraAPrime (𝔞 : LieIdeal ℝ L) : 𝔞 ≤ subalgebraAPrime 𝔞 := le_sup_left

/-- The subspace $\mathfrak{b} = \mathfrak{a} \cap J \mathfrak{a}'$. -/
def subspaceB (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) : Submodule ℝ L :=
  𝔞.toSubmodule ⊓ Submodule.map J (subalgebraAPrime 𝔞).toSubmodule

theorem subspaceB_def (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) :
    subspaceB J 𝔞 = 𝔞.toSubmodule ⊓ Submodule.map J (subalgebraAPrime 𝔞).toSubmodule := rfl

theorem idealAJ_le_subspaceB (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) :
    idealAJ J 𝔞 ≤ subspaceB J 𝔞 :=
  inf_le_inf_left _ (Submodule.map_mono (le_subalgebraAPrime 𝔞))

theorem subspaceB_le_ideal (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) :
    subspaceB J 𝔞 ≤ 𝔞.toSubmodule := inf_le_left

/-- When $L / \mathfrak{a}$ is $2$-dimensional and non-abelian,
$\mathfrak{a}' = \mathfrak{a} + [L, L]$ has codimension $1$ in $L$. -/
theorem finrank_subalgebraAPrime_add_one [FiniteDimensional ℝ L] {𝔞 : LieIdeal ℝ L}
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2) (hnonab : ¬IsLieAbelian (L ⧸ 𝔞)) :
    Module.finrank ℝ (subalgebraAPrime 𝔞).toSubmodule + 1 = Module.finrank ℝ L := by
  let D : LieIdeal ℝ (L ⧸ 𝔞) := LieAlgebra.derivedSeries ℝ (L ⧸ 𝔞) 1
  have hD_ne : D ≠ ⊥ := by
    intro hbot
    apply hnonab
    refine ⟨fun x y ↦ ?_⟩
    have hmem : ⁅x, y⁆ ∈ D.toSubmodule := by
      rw [derivedSeries_one_toSubmodule]; exact Submodule.subset_span ⟨x, y, rfl⟩
    simpa [hbot] using hmem
  have hD_sub : D.toSubmodule ≠ ⊥ := fun h ↦
    hD_ne (by
      ext x
      change x ∈ D.toSubmodule ↔ x ∈ (⊥ : LieIdeal ℝ (L ⧸ 𝔞)).toSubmodule
      rw [h]; rfl)
  have hD_pos : 0 < Module.finrank ℝ D.toSubmodule := by
    obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD_sub
    have : Nontrivial D.toSubmodule := ⟨⟨⟨z, hz⟩, 0, Subtype.coe_ne_coe.mp hzne⟩⟩
    exact Module.finrank_pos
  have hD_le1 : Module.finrank ℝ D.toSubmodule ≤ 1 := by
    let b := Module.finBasisOfFinrankEq ℝ (L ⧸ 𝔞) hcodim
    have hle : D.toSubmodule ≤ ℝ ∙ ⁅b 0, b 1⁆ := by
      rw [derivedSeries_one_toSubmodule, Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      have hu : u = b.repr u 0 • b 0 + b.repr u 1 • b 1 := by
        simpa only [Fin.sum_univ_two] using (b.sum_repr u).symm
      have hv : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by
        simpa only [Fin.sum_univ_two] using (b.sum_repr v).symm
      have hbr : ⁅u, v⁆ = (b.repr u 0 * b.repr v 1 - b.repr u 1 * b.repr v 0) • ⁅b 0, b 1⁆ := by
        conv_lhs => rw [hu, hv]
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, ← lie_skew (b 0) (b 1)]
        module
      rw [hbr]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    by_cases h0 : ⁅b 0, b 1⁆ = 0
    · rw [h0, Submodule.span_zero_singleton] at hle
      exact (Submodule.finrank_mono hle).trans (by simp)
    · exact (Submodule.finrank_mono hle).trans (by rw [finrank_span_singleton h0])
  have hD_dim : Module.finrank ℝ D.toSubmodule = 1 := by omega
  have hmap_D : Submodule.map 𝔞.mkQ.toLinearMap (subalgebraAPrime 𝔞).toSubmodule =
      D.toSubmodule := by
    have hsup : (subalgebraAPrime 𝔞).toSubmodule =
        𝔞.toSubmodule ⊔ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule := rfl
    have hmap_a : Submodule.map 𝔞.mkQ.toLinearMap 𝔞.toSubmodule = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun _ ⟨z, hz, hy⟩ ↦ hy ▸ (𝔞.mkQ_eq_zero).mpr hz
    rw [hsup, Submodule.map_sup, hmap_a, bot_sup_eq, derivedSeries_one_toSubmodule,
      derivedSeries_one_toSubmodule, Submodule.map_span]
    congr 1; ext w
    simp only [Set.mem_image, LieHom.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨u, v, rfl⟩, rfl⟩
      exact ⟨𝔞.mkQ u, 𝔞.mkQ v, (LieHom.map_lie _ _ _).symm⟩
    · rintro ⟨u', v', rfl⟩
      obtain ⟨u, rfl⟩ := 𝔞.surjective_mkQ u'
      obtain ⟨v, rfl⟩ := 𝔞.surjective_mkQ v'
      exact ⟨⁅u, v⁆, ⟨u, v, rfl⟩, LieHom.map_lie _ _ _⟩
  have hdim_quot : Module.finrank ℝ (subalgebraAPrime 𝔞).toSubmodule =
      Module.finrank ℝ 𝔞.toSubmodule + 1 := by
    let f := 𝔞.mkQ.toLinearMap.domRestrict (subalgebraAPrime 𝔞).toSubmodule
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hrange : LinearMap.range f = D.toSubmodule := by
      rw [LinearMap.range_domRestrict, hmap_D]
    have hker : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ 𝔞.toSubmodule := by
      let e : 𝔞.toSubmodule ≃ₗ[ℝ] LinearMap.ker f :=
        { toFun := fun z ↦ ⟨⟨z.1, le_subalgebraAPrime 𝔞 z.2⟩, 𝔞.mkQ_eq_zero.mpr z.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun z ↦ ⟨z.1.1, 𝔞.mkQ_eq_zero.mp z.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact e.finrank_eq.symm
    rw [hrange, hD_dim, hker] at hrn; omega
  have hq := Submodule.finrank_quotient_add_finrank 𝔞.toSubmodule
  change Module.finrank ℝ (L ⧸ 𝔞) + Module.finrank ℝ 𝔞.toSubmodule = Module.finrank ℝ L at hq
  omega

/-- Under the Case 1 assumptions, $\mathfrak{b} = \mathfrak{a} \cap J\mathfrak{a}'$ has codimension
$3$ in $L$ (hence $\dim \mathfrak{b} = \dim \mathfrak{a}_J + 1$). -/
theorem finrank_subspaceB_add_three [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {𝔞 : LieIdeal ℝ L}
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hnonab : ¬IsLieAbelian (L ⧸ 𝔞)) :
    Module.finrank ℝ (subspaceB J 𝔞) + 3 = Module.finrank ℝ L := by
  have hsup : 𝔞.toSubmodule ⊔ Submodule.map J (subalgebraAPrime 𝔞).toSubmodule = ⊤ :=
    eq_top_iff.mpr <| (sup_map_J_eq_top hJ2 hcodim hJ𝔞).symm.le.trans <|
      sup_le_sup_left (Submodule.map_mono (le_subalgebraAPrime 𝔞)) _
  have hdimJ : Module.finrank ℝ (Submodule.map J (subalgebraAPrime 𝔞).toSubmodule) =
      Module.finrank ℝ (subalgebraAPrime 𝔞).toSubmodule :=
    LinearEquiv.finrank_map_eq (equivOfSqEqNegId hJ2) (subalgebraAPrime 𝔞).toSubmodule
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    𝔞.toSubmodule (Submodule.map J (subalgebraAPrime 𝔞).toSubmodule)
  rw [hsup, finrank_top, ← subspaceB_def, hdimJ] at hgrass
  have hA' := finrank_subalgebraAPrime_add_one hcodim hnonab
  have hq := Submodule.finrank_quotient_add_finrank 𝔞.toSubmodule
  change Module.finrank ℝ (L ⧸ 𝔞) + Module.finrank ℝ 𝔞.toSubmodule = Module.finrank ℝ L at hq
  omega

/-- Strict filtration $\mathfrak{a}_J \subsetneq \mathfrak{b} \subsetneq \mathfrak{a} \subsetneq
\mathfrak{a}' \subsetneq L$ in Case 1 (`\cite[Lemma 3]{CaoZ}`). -/
theorem filtration_nonabelian [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {𝔞 : LieIdeal ℝ L}
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hnonab : ¬IsLieAbelian (L ⧸ 𝔞)) :
    idealAJ J 𝔞 < subspaceB J 𝔞 ∧
      subspaceB J 𝔞 < 𝔞.toSubmodule ∧
      𝔞.toSubmodule < (subalgebraAPrime 𝔞).toSubmodule ∧
      (subalgebraAPrime 𝔞).toSubmodule < ⊤ := by
  have h4 := finrank_idealAJ_add_four hJ2 hcodim hJ𝔞
  have h3 := finrank_subspaceB_add_three hJ2 hcodim hJ𝔞 hnonab
  have h1 := finrank_subalgebraAPrime_add_one hcodim hnonab
  have hq := Submodule.finrank_quotient_add_finrank 𝔞.toSubmodule
  change Module.finrank ℝ (L ⧸ 𝔞) + Module.finrank ℝ 𝔞.toSubmodule = Module.finrank ℝ L at hq
  refine ⟨lt_of_le_of_ne (idealAJ_le_subspaceB J 𝔞) fun heq ↦ by rw [heq] at h4; omega,
    lt_of_le_of_ne (subspaceB_le_ideal J 𝔞) fun heq ↦ by rw [heq] at h3; omega,
    lt_of_le_of_ne (le_subalgebraAPrime 𝔞) fun heq ↦ by rw [heq] at hq; omega,
    lt_of_le_of_ne le_top fun heq ↦ by rw [heq, finrank_top] at h1; omega⟩

/-- If $x \in \mathfrak{b} \setminus \mathfrak{a}_J$, then
$J x \in \mathfrak{a}' \setminus \mathfrak{a}$. -/
theorem apply_J_mem_subalgebraAPrime_sdiff {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {𝔞 : LieIdeal ℝ L} {x : L} (hxB : x ∈ subspaceB J 𝔞) (hxAJ : x ∉ idealAJ J 𝔞) :
    J x ∈ subalgebraAPrime 𝔞 ∧ J x ∉ 𝔞 := by
  have hJJ : ∀ z : L, J (J z) = -z := fun z ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 z
  rcases Submodule.mem_inf.mp hxB with ⟨hx𝔞, w, hw, hwx⟩
  refine ⟨?_, fun hJx ↦ hxAJ ((mem_idealAJ_iff hJ2 𝔞).mpr ⟨hx𝔞, hJx⟩)⟩
  rw [← hwx, hJJ]
  exact (subalgebraAPrime 𝔞).neg_mem hw

/-- If $y \in \mathfrak{a} \setminus \mathfrak{b}$, then $J y \notin \mathfrak{a}'$. -/
theorem apply_J_not_mem_subalgebraAPrime {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {𝔞 : LieIdeal ℝ L} {y : L} (hy𝔞 : y ∈ 𝔞) (hyB : y ∉ subspaceB J 𝔞) :
    J y ∉ subalgebraAPrime 𝔞 := by
  have hJJ : J (J y) = -y := by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 y
  intro hJy
  apply hyB
  refine Submodule.mem_inf.mpr ⟨hy𝔞, -J y, (subalgebraAPrime 𝔞).neg_mem hJy, ?_⟩
  rw [map_neg, hJJ, neg_neg]

/-- In Case 1, $J$ is *generic* if $[J \mathfrak{b}, \mathfrak{b}] \not\subseteq \mathfrak{b}$. -/
def IsGenericJ (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) : Prop :=
  ¬ (∀ u ∈ subspaceB J 𝔞, ∀ v ∈ subspaceB J 𝔞, ⁅J u, v⁆ ∈ subspaceB J 𝔞)

/-- In Case 1, $J$ is *half-generic* if $[J \mathfrak{b}, \mathfrak{b}] \subseteq \mathfrak{b}$
and $[J \mathfrak{b}, \mathfrak{a}] \not\subseteq \mathfrak{a}_J$. -/
def IsHalfGenericJ (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) : Prop :=
  (∀ u ∈ subspaceB J 𝔞, ∀ v ∈ subspaceB J 𝔞, ⁅J u, v⁆ ∈ subspaceB J 𝔞) ∧
    ¬ (∀ u ∈ subspaceB J 𝔞, ∀ v ∈ 𝔞, ⁅J u, v⁆ ∈ idealAJ J 𝔞)

/-- In Case 1, $J$ is *degenerate* if $[J \mathfrak{b}, \mathfrak{a}] \subseteq \mathfrak{a}_J$. -/
def IsDegenerateJ (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) : Prop :=
  ∀ u ∈ subspaceB J 𝔞, ∀ v ∈ 𝔞, ⁅J u, v⁆ ∈ idealAJ J 𝔞

/-- Generic, half-generic, and degenerate complex structures form a partition in Case 1. -/
theorem isGenericJ_or_isHalfGenericJ_or_isDegenerateJ (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) :
    (IsGenericJ J 𝔞 ∨ IsHalfGenericJ J 𝔞 ∨ IsDegenerateJ J 𝔞) ∧
      (IsGenericJ J 𝔞 → ¬IsHalfGenericJ J 𝔞) ∧
      (IsGenericJ J 𝔞 → ¬IsDegenerateJ J 𝔞) ∧
      (IsHalfGenericJ J 𝔞 → ¬IsDegenerateJ J 𝔞) := by
  refine ⟨?_, fun h1 h2 ↦ h1 h2.1, fun h1 h3 ↦ h1 fun u hu v hv ↦
      idealAJ_le_subspaceB J 𝔞 (h3 u hu v (subspaceB_le_ideal J 𝔞 hv)), fun h2 h3 ↦ h2.2 h3⟩
  by_cases h1 : ∀ u ∈ subspaceB J 𝔞, ∀ v ∈ subspaceB J 𝔞, ⁅J u, v⁆ ∈ subspaceB J 𝔞
  · by_cases h2 : ∀ u ∈ subspaceB J 𝔞, ∀ v ∈ 𝔞, ⁅J u, v⁆ ∈ idealAJ J 𝔞
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inl h1

namespace IsAdmissibleFrame

variable {n : ℕ} {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} {𝔞 : LieIdeal ℝ L}
  {hn : 2 ≤ n} {e : Fin n → ℂ ⊗[ℝ] L} {x y : L}

/-- In Case 1 with $x \in \mathfrak{b}$, $\mathfrak{b} = \mathfrak{a}_J \oplus \mathbb{R} x$
and $y \notin \mathfrak{b}$. -/
private lemma subspaceB_eq_sup_span_x [FiniteDimensional ℝ L] (hJ2 : J ∘ₗ J = -LinearMap.id)
    (hg : IsHermitianMetric J g) (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hnonab : ¬IsLieAbelian (L ⧸ 𝔞))
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) (hxB : x ∈ subspaceB J 𝔞) :
    subspaceB J 𝔞 = idealAJ J 𝔞 ⊔ (ℝ ∙ x) ∧ y ∉ subspaceB J 𝔞 := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by have := hadm.x_norm; simp [h0] at this
  have hle : idealAJ J 𝔞 ⊔ (ℝ ∙ x) ≤ subspaceB J 𝔞 :=
    sup_le (idealAJ_le_subspaceB J 𝔞) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxB))
  have hinf : idealAJ J 𝔞 ⊓ (ℝ ∙ x) = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    rcases Submodule.mem_inf.mp hz with ⟨hzAJ, hzx⟩
    rcases Submodule.mem_span_singleton.mp hzx with ⟨r, rfl⟩
    have hr : r = 0 := by
      have h0 := hadm.x_orth _ hzAJ
      simp only [map_smul, smul_eq_mul, hadm.x_norm, mul_one] at h0; exact h0
    simp [hr]
  have hdim : Module.finrank ℝ ↥(idealAJ J 𝔞 ⊔ (ℝ ∙ x)) = Module.finrank ℝ (subspaceB J 𝔞) := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (idealAJ J 𝔞) (ℝ ∙ x)
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hx_ne] at hs
    have h4 := finrank_idealAJ_add_four hJ2 hcodim hJ𝔞
    have h3 := finrank_subspaceB_add_three hJ2 hcodim hJ𝔞 hnonab
    omega
  have hBeq : subspaceB J 𝔞 = idealAJ J 𝔞 ⊔ (ℝ ∙ x) :=
    (Submodule.eq_of_le_of_finrank_eq hle hdim).symm
  refine ⟨hBeq, fun hyB ↦ ?_⟩
  rw [hBeq] at hyB
  rcases Submodule.mem_sup.mp hyB with ⟨z, hz, w, hw, hzw⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
  have hmem : (-r) • x + (1 : ℝ) • y ∈ idealAJ J 𝔞 := by
    have : (-r) • x + (1 : ℝ) • y = z := by rw [← hzw]; module
    rwa [this]
  have hzero := (hadm.coeff_eq_zero_of_mem_idealAJ hg hmem).2
  norm_num at hzero

/-- In Case 1 with $x \in \mathfrak{b}$, $J$ is generic iff $b \neq 0$, half-generic iff
$b = 0 \wedge c \neq 0$, and degenerate iff $b = 0 \wedge c = 0$. -/
theorem case1_classification_iff [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hnonab : ¬IsLieAbelian (L ⧸ 𝔞))
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) (hxB : x ∈ subspaceB J 𝔞)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) (hσ : σ ≠ 0) :
    (IsGenericJ J 𝔞 ↔ b ≠ 0) ∧
      (IsHalfGenericJ J 𝔞 ↔ b = 0 ∧ c ≠ 0) ∧
      (IsDegenerateJ J 𝔞 ↔ b = 0 ∧ c = 0) := by
  obtain ⟨hBeq, hyB⟩ := hadm.subspaceB_eq_sup_span_x hJ.1 hg hcodim hJ𝔞 hnonab hxB
  have hsq : a ^ 2 + b * c = 0 := hadm.sq_add_mul_eq_zero hJ hg hcodim hJ𝔞 hbc hσ
  have hgen : IsGenericJ J 𝔞 ↔ b ≠ 0 := by
    rw [IsGenericJ, not_iff_comm, not_not]
    constructor
    · intro hb0 u hu v hv
      rw [hBeq] at hu hv
      rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, _, hu₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu₂ with ⟨r₁, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, _, hv₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv₂ with ⟨r₂, rfl⟩
      have h1 : ⁅J u₁, v₁ + r₂ • x⁆ = 0 := lie_eq_zero_of_mem_abelian
        (idealAJ_le J 𝔞 (apply_J_mem_idealAJ hJ.1 hu₁))
        (𝔞.add_mem (idealAJ_le J 𝔞 hv₁) (𝔞.smul_mem r₂ hadm.x_mem))
      have h3 : ⁅J x, x⁆ ∈ subspaceB J 𝔞 := by
        have hmem := hbc.1; rw [hb0, zero_smul, add_zero] at hmem
        have : ⁅J x, x⁆ = (⁅J x, x⁆ - a • x) + a • x := by abel
        rw [this]
        exact (subspaceB J 𝔞).add_mem (idealAJ_le_subspaceB J 𝔞 hmem)
          ((subspaceB J 𝔞).smul_mem a hxB)
      rw [map_add, map_smul, add_lie, h1, zero_add, smul_lie, lie_add, lie_smul]
      exact (subspaceB J 𝔞).smul_mem r₁ ((subspaceB J 𝔞).add_mem
        (idealAJ_le_subspaceB J 𝔞 (lie_mem_idealAJ hJ hcodim hJ𝔞 (J x) hv₁))
        ((subspaceB J 𝔞).smul_mem r₂ h3))
    · intro hall
      have hby : b • y ∈ subspaceB J 𝔞 := by
        have : b • y = ⁅J x, x⁆ - (⁅J x, x⁆ - (a • x + b • y)) - a • x := by abel
        rw [this]
        exact (subspaceB J 𝔞).sub_mem
          ((subspaceB J 𝔞).sub_mem (hall x hxB x hxB) (idealAJ_le_subspaceB J 𝔞 hbc.1))
          ((subspaceB J 𝔞).smul_mem a hxB)
      by_contra hb
      have : y = b⁻¹ • (b • y) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
      exact hyB (this ▸ (subspaceB J 𝔞).smul_mem b⁻¹ hby)
  have hdeg : IsDegenerateJ J 𝔞 ↔ b = 0 ∧ c = 0 := by
    rw [IsDegenerateJ]
    constructor
    · intro hall
      have h1 : a • x + b • y ∈ idealAJ J 𝔞 := by
        simpa using (idealAJ J 𝔞).sub_mem (hall x hxB x hadm.x_mem) hbc.1
      have h2 : c • x + (-a) • y ∈ idealAJ J 𝔞 := by
        have hsub := (idealAJ J 𝔞).sub_mem (hall x hxB y hadm.y_mem) hbc.2.1
        have heq : ⁅J x, y⁆ - (⁅J x, y⁆ - (c • x - a • y)) = c • x + (-a) • y := by module
        rwa [heq] at hsub
      exact ⟨(hadm.coeff_eq_zero_of_mem_idealAJ hg h1).2,
        (hadm.coeff_eq_zero_of_mem_idealAJ hg h2).1⟩
    · rintro ⟨hb0, hc0⟩ u hu v hv
      have ha0 : a = 0 := by rw [hb0] at hsq; nlinarith
      rw [hBeq] at hu
      rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, _, hu₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu₂ with ⟨r, rfl⟩
      have h1 : ⁅J u₁, v⁆ = 0 :=
        lie_eq_zero_of_mem_abelian (idealAJ_le J 𝔞 (apply_J_mem_idealAJ hJ.1 hu₁)) hv
      have hxx : ⁅J x, x⁆ ∈ idealAJ J 𝔞 := by simpa [ha0, hb0] using hbc.1
      have hxy : ⁅J x, y⁆ ∈ idealAJ J 𝔞 := by simpa [ha0, hc0] using hbc.2.1
      rw [map_add, map_smul, add_lie, h1, zero_add, smul_lie]
      exact (idealAJ J 𝔞).smul_mem r (hadm.lie_mem_idealAJ_of_mem hJ hg hcodim hJ𝔞 hv hxx hxy)
  have hhalf : IsHalfGenericJ J 𝔞 ↔ b = 0 ∧ c ≠ 0 := by
    rw [IsHalfGenericJ]
    change _ ∧ ¬IsDegenerateJ J 𝔞 ↔ _
    have h1 : (∀ u ∈ subspaceB J 𝔞, ∀ v ∈ subspaceB J 𝔞, ⁅J u, v⁆ ∈ subspaceB J 𝔞) ↔ b = 0 := by
      have := hgen; rw [IsGenericJ] at this; tauto
    rw [h1, hdeg]; tauto
  exact ⟨hgen, hhalf, hdeg⟩

/-- Algebraic normal-form relations for the three Case 1 subtypes. -/
theorem abcd_cases [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hnonab : ¬IsLieAbelian (L ⧸ 𝔞))
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) (hxB : x ∈ subspaceB J 𝔞)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) (hσ : σ ≠ 0) :
    (IsGenericJ J 𝔞 → b ≠ 0 ∧ c = -(a ^ 2) / b ∧ c' = -(a / b) * (c + σ) ∧ d' = -c - 2 * σ) ∧
      (IsHalfGenericJ J 𝔞 → c ≠ 0 ∧ a = 0 ∧ b = 0 ∧ d' = c) ∧
      (IsDegenerateJ J 𝔞 → a = 0 ∧ b = 0 ∧ c = 0) := by
  obtain ⟨hgen, hhalf, hdeg⟩ := hadm.case1_classification_iff hJ hg hcodim hJ𝔞 hnonab hxB hbc hσ
  obtain ⟨h1, h2, h3⟩ := hadm.abcd_relations hJ hg hcodim hJ𝔞 hbc
  have hsq : a ^ 2 + b * c = 0 := hadm.sq_add_mul_eq_zero hJ hg hcodim hJ𝔞 hbc hσ
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_, fun hD ↦ ?_⟩
  · have hb : b ≠ 0 := hgen.mp hG
    refine ⟨hb, ?_, ?_, ?_⟩
    · field_simp [hb]; linarith
    · field_simp [hb]; linarith
    · have : b * (d' + c + 2 * σ) = 0 := by linear_combination h2 + 2 * hsq
      linarith [(mul_eq_zero.mp this).resolve_left hb]
  · obtain ⟨hb, hc⟩ := hhalf.mp hH
    have ha : a = 0 := by rw [hb] at hsq; nlinarith
    have hd' : d' = c := by
      have : c * (d' - c) = 0 := by rw [ha] at h3; linarith
      linarith [(mul_eq_zero.mp this).resolve_left hc]
    exact ⟨hc, ha, hb, hd'⟩
  · obtain ⟨hb, hc⟩ := hdeg.mp hD
    exact ⟨by rw [hb] at hsq; nlinarith, hb, hc⟩

end IsAdmissibleFrame

/-- **Existence of an adapted admissible frame in Case 1** (`L ⧸ 𝔞` non-abelian):
there exist an admissible frame `e` relative to `(x, y)` with `x ∈ subspaceB J 𝔞` and real
bracket constants `(a, b, c, c', d', σ)` satisfying `HasBracketConstants`, `σ ≠ 0`, and
`a ^ 2 + b * c = 0`. -/
theorem exists_admissibleFrame_nonabelian [FiniteDimensional ℝ L] {n : ℕ}
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hnonab : ¬IsLieAbelian (L ⧸ 𝔞))
    (hdim : 2 * n = Module.finrank ℝ L) (hn : 2 ≤ n) :
    ∃ (e : Fin n → ℂ ⊗[ℝ] L) (x y : L) (a b c c' d' σ : ℝ),
      IsAdmissibleFrame J g 𝔞 hn e x y ∧
        HasBracketConstants J 𝔞 x y a b c c' d' σ ∧
        σ ≠ 0 ∧ a ^ 2 + b * c = 0 ∧ x ∈ subspaceB J 𝔞 := by
  have hfilt := filtration_nonabelian hJ.1 hcodim hJ𝔞 hnonab
  obtain ⟨x, hxB, hx_norm, hx_orth⟩ := exists_unit_orth_of_lt hg hfilt.1
  obtain ⟨y, hy𝔞, hy_norm, hy_orthB⟩ := exists_unit_orth_of_lt hg hfilt.2.1
  have hx𝔞 : x ∈ 𝔞 := subspaceB_le_ideal J 𝔞 hxB
  have hy_orth : ∀ z ∈ idealAJ J 𝔞, g y z = 0 := fun z hz ↦ hy_orthB z (idealAJ_le_subspaceB J 𝔞 hz)
  have hxy_orth : g x y = 0 := by rw [hg.isSymm.eq, hy_orthB x hxB]
  obtain ⟨e, hadm⟩ := exists_isAdmissibleFrame hJ.1 hg hcodim hJ𝔞 hdim hn hx𝔞 hy𝔞 hx_orth hy_orth
    hx_norm hy_norm hxy_orth
  have hx_not_AJ : x ∉ idealAJ J 𝔞 := fun hxAJ ↦ by linarith [hx_orth x hxAJ]
  obtain ⟨hJx_A', hJx_not_𝔞⟩ := apply_J_mem_subalgebraAPrime_sdiff hJ.1 hxB hx_not_AJ
  have hA'_eq : (subalgebraAPrime 𝔞).toSubmodule = 𝔞.toSubmodule ⊔ (ℝ ∙ J x) := by
    have hle : 𝔞.toSubmodule ⊔ (ℝ ∙ J x) ≤ (subalgebraAPrime 𝔞).toSubmodule :=
      sup_le (le_subalgebraAPrime 𝔞) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hJx_A'))
    have hinf : 𝔞.toSubmodule ⊓ (ℝ ∙ J x) = ⊥ := by
      rw [eq_bot_iff]; intro z hz
      rcases Submodule.mem_inf.mp hz with ⟨hz𝔞, hzJx⟩
      rcases Submodule.mem_span_singleton.mp hzJx with ⟨r, rfl⟩
      by_cases hr : r = 0
      · simp [hr]
      · exfalso; apply hJx_not_𝔞
        have : J x = r⁻¹ • (r • J x) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
        rw [this]; exact 𝔞.smul_mem r⁻¹ hz𝔞
    have hJx_ne : J x ≠ 0 := fun h0 ↦ hJx_not_𝔞 (h0 ▸ 𝔞.zero_mem)
    have hdim_sup : Module.finrank ℝ ↥(𝔞.toSubmodule ⊔ (ℝ ∙ J x)) =
        Module.finrank ℝ (subalgebraAPrime 𝔞).toSubmodule := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq 𝔞.toSubmodule (ℝ ∙ J x)
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton hJx_ne] at hs
      have h1 := finrank_subalgebraAPrime_add_one hcodim hnonab
      have hq := Submodule.finrank_quotient_add_finrank 𝔞.toSubmodule
      change Module.finrank ℝ (L ⧸ 𝔞) + Module.finrank ℝ 𝔞.toSubmodule = Module.finrank ℝ L at hq
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hdim_sup).symm
  have hJxJy_A' : ⁅J x, J y⁆ ∈ (subalgebraAPrime 𝔞).toSubmodule := by
    apply (le_sup_right : LieAlgebra.derivedSeries ℝ L 1 ≤ subalgebraAPrime 𝔞)
    rw [← LieSubmodule.mem_toSubmodule, derivedSeries_one_toSubmodule]
    exact Submodule.subset_span ⟨J x, J y, rfl⟩
  rw [hA'_eq] at hJxJy_A'
  rcases Submodule.mem_sup.mp hJxJy_A' with ⟨w₀, hw₀, v₀, hv₀, hJxJy_eq⟩
  rcases Submodule.mem_span_singleton.mp hv₀ with ⟨σ, rfl⟩
  have h5 : ⁅J x, J y⁆ - σ • J x ∈ 𝔞 := by
    have : ⁅J x, J y⁆ - σ • J x = w₀ := by rw [← hJxJy_eq]; abel
    rwa [this]
  have hσ : σ ≠ 0 := by
    intro hσ0
    have hJxJy_𝔞 : ⁅J x, J y⁆ ∈ 𝔞 := by simpa [hσ0] using h5
    apply hnonab; refine ⟨fun u' v' ↦ ?_⟩
    obtain ⟨u, rfl⟩ := 𝔞.surjective_mkQ u'; obtain ⟨v, rfl⟩ := 𝔞.surjective_mkQ v'
    rw [← LieHom.map_lie, 𝔞.mkQ_eq_zero]
    exact hadm.bracket_mem_of_generators hJ.1 hg hcodim hJ𝔞 (S := 𝔞.toSubmodule)
      (fun _ hw ↦ 𝔞.lie_mem hw) (fun _ hw ↦ 𝔞.lie_mem hw) hJxJy_𝔞 u v
  let a := g ⁅J x, x⁆ x; let b := g ⁅J x, x⁆ y
  let c := g ⁅J x, y⁆ x; let d := g ⁅J x, y⁆ y
  let c' := g ⁅J y, y⁆ x; let d' := g ⁅J y, y⁆ y
  have h1 : ⁅J x, x⁆ - (a • x + b • y) ∈ idealAJ J 𝔞 :=
    hadm.sub_proj_mem_idealAJ hJ.1 hg hcodim hJ𝔞 (𝔞.lie_mem hx𝔞)
  have h2 : ⁅J x, y⁆ - (c • x + d • y) ∈ idealAJ J 𝔞 :=
    hadm.sub_proj_mem_idealAJ hJ.1 hg hcodim hJ𝔞 (𝔞.lie_mem hy𝔞)
  have h4 : ⁅J y, y⁆ - (c' • x + d' • y) ∈ idealAJ J 𝔞 :=
    hadm.sub_proj_mem_idealAJ hJ.1 hg hcodim hJ𝔞 (𝔞.lie_mem hy𝔞)
  have hJxJy := lie_Jx_Jy_eq_J_sub hJ hx𝔞 hy𝔞
  have hdiff_AJ : (⁅J x, y⁆ - ⁅J y, x⁆) - σ • x ∈ idealAJ J 𝔞 := by
    rw [mem_idealAJ_iff hJ.1]
    refine ⟨𝔞.sub_mem (𝔞.sub_mem (𝔞.lie_mem hy𝔞) (𝔞.lie_mem hx𝔞)) (𝔞.smul_mem σ hx𝔞), ?_⟩
    rwa [map_sub, map_smul, ← hJxJy]
  have h3 : ⁅J y, x⁆ - ((c - σ) • x + d • y) ∈ idealAJ J 𝔞 := by
    have hsub := (idealAJ J 𝔞).sub_mem h2 hdiff_AJ
    have heq : (⁅J x, y⁆ - (c • x + d • y)) - ((⁅J x, y⁆ - ⁅J y, x⁆) - σ • x) =
        ⁅J y, x⁆ - ((c - σ) • x + d • y) := by module
    rwa [heq] at hsub
  have h5_AJ : ⁅J x, J y⁆ - σ • J x ∈ idealAJ J 𝔞 := by
    have hJdiff := apply_J_mem_idealAJ hJ.1 hdiff_AJ
    rwa [map_sub, map_smul, ← hJxJy] at hJdiff
  have hd_eq : d = -a := by
    obtain ⟨hc1, _, _, hc2⟩ := hadm.jacobi_bracket_coeffs hJ hg hcodim hJ𝔞 h1 h2 h3 h4 h5_AJ
    have htr : σ * (a + d) = 0 := by linarith
    linarith [(mul_eq_zero.mp htr).resolve_left hσ]
  have hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ := by
    refine ⟨h1, ?_, ?_, h4, h5⟩
    · have : c • x - a • y = c • x + d • y := by rw [hd_eq]; module
      rwa [this]
    · have : (c - σ) • x - a • y = (c - σ) • x + d • y := by rw [hd_eq]; module
      rwa [this]
  exact ⟨e, x, y, a, b, c, c', d', σ, hadm, hbc, hσ,
    hadm.sq_add_mul_eq_zero hJ hg hcodim hJ𝔞 hbc hσ, hxB⟩

end NonAbelianCase

/-! ### 2. Case 2: Abelian Quotient $L / \mathfrak{a}$ -/

section AbelianCase

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The rank $r_0 = \dim_{\mathbb{R}}((\mathfrak{g}' + \mathfrak{a}_J) / \mathfrak{a}_J)$ in
Case 2, where $\mathfrak{g}' = [L, L]$. -/
def rankAbelianCase (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) : ℕ :=
  Module.finrank ℝ (Submodule.map (idealAJ J 𝔞).mkQ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule)

/-- In Case 2 ($L / \mathfrak{a}$ abelian), the rank $r_0$ satisfies $r_0 \le 2$. -/
theorem rankAbelianCase_le_two [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {𝔞 : LieIdeal ℝ L}
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    [IsLieAbelian (L ⧸ 𝔞)] :
    rankAbelianCase J 𝔞 ≤ 2 := by
  have hD_le : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule ≤ 𝔞.toSubmodule := by
    rw [derivedSeries_one_toSubmodule, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    change ⁅u, v⁆ ∈ 𝔞
    rw [← 𝔞.mkQ_eq_zero, LieHom.map_lie]
    exact LieModule.IsTrivial.trivial (𝔞.mkQ u) (𝔞.mkQ v)
  have hle : rankAbelianCase J 𝔞 ≤
      Module.finrank ℝ (Submodule.map (idealAJ J 𝔞).mkQ 𝔞.toSubmodule) :=
    Submodule.finrank_mono (Submodule.map_mono hD_le)
  let f := (idealAJ J 𝔞).mkQ.domRestrict 𝔞.toSubmodule
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = Submodule.map (idealAJ J 𝔞).mkQ 𝔞.toSubmodule :=
    LinearMap.range_domRestrict _ _
  have hker : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ (idealAJ J 𝔞) := by
    let e : idealAJ J 𝔞 ≃ₗ[ℝ] LinearMap.ker f :=
      { toFun := fun z ↦ ⟨⟨z.1, idealAJ_le J 𝔞 z.2⟩, (Submodule.Quotient.mk_eq_zero _).mpr z.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun z ↦ ⟨z.1.1, (Submodule.Quotient.mk_eq_zero _).mp z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq.symm
  have h2 := finrank_idealAJ_add_two hJ2 hcodim hJ𝔞
  rw [hrange, hker] at hrn
  omega

/-- In Case 2, $r_0 = 0$ if and only if all five bracket constants vanish. -/
theorem rankAbelianCase_eq_zero_iff [FiniteDimensional ℝ L] {n : ℕ}
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    {hn : 2 ≤ n} {e : Fin n → ℂ ⊗[ℝ] L} {x y : L}
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' 0) :
    rankAbelianCase J 𝔞 = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ c' = 0 ∧ d' = 0 := by
  have hzero_iff : rankAbelianCase J 𝔞 = 0 ↔ ∀ u v : L, ⁅u, v⁆ ∈ idealAJ J 𝔞 := by
    rw [rankAbelianCase, Submodule.finrank_eq_zero]
    constructor
    · intro hbot u v
      have hmem : (idealAJ J 𝔞).mkQ ⁅u, v⁆ ∈
          Submodule.map (idealAJ J 𝔞).mkQ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule :=
        ⟨⁅u, v⁆,
          by rw [derivedSeries_one_toSubmodule]; exact Submodule.subset_span ⟨u, v, rfl⟩, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact (Submodule.Quotient.mk_eq_zero _).mp hmem
    · intro hall
      refine (Submodule.eq_bot_iff _).mpr fun _ ⟨z, hz, hy⟩ ↦ ?_
      have hle : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule ≤ idealAJ J 𝔞 := by
        rw [derivedSeries_one_toSubmodule, Submodule.span_le]
        rintro _ ⟨u, v, rfl⟩; exact hall u v
      rw [← hy]; exact (Submodule.Quotient.mk_eq_zero _).mpr (hle hz)
  rw [hzero_iff]
  constructor
  · intro hall
    have h1 : a • x + b • y ∈ idealAJ J 𝔞 := by
      simpa using (idealAJ J 𝔞).sub_mem (hall (J x) x) hbc.1
    have h2 : c • x + (-a) • y ∈ idealAJ J 𝔞 := by
      have hsub := (idealAJ J 𝔞).sub_mem (hall (J x) y) hbc.2.1
      have heq : ⁅J x, y⁆ - (⁅J x, y⁆ - (c • x - a • y)) = c • x + (-a) • y := by module
      rwa [heq] at hsub
    have h4 : c' • x + d' • y ∈ idealAJ J 𝔞 := by
      simpa using (idealAJ J 𝔞).sub_mem (hall (J y) y) hbc.2.2.2.1
    obtain ⟨ha, hb⟩ := hadm.coeff_eq_zero_of_mem_idealAJ hg h1
    obtain ⟨hc, _⟩ := hadm.coeff_eq_zero_of_mem_idealAJ hg h2
    obtain ⟨hc', hd'⟩ := hadm.coeff_eq_zero_of_mem_idealAJ hg h4
    exact ⟨ha, hb, hc, hc', hd'⟩
  · rintro ⟨ha, hb, hc, hc', hd'⟩ u v
    have hxx : ⁅J x, x⁆ ∈ idealAJ J 𝔞 := by simpa [ha, hb] using hbc.1
    have hxy : ⁅J x, y⁆ ∈ idealAJ J 𝔞 := by simpa [ha, hc] using hbc.2.1
    have hyx : ⁅J y, x⁆ ∈ idealAJ J 𝔞 := by simpa [ha, hc] using hbc.2.2.1
    have hyy : ⁅J y, y⁆ ∈ idealAJ J 𝔞 := by simpa [hc', hd'] using hbc.2.2.2.1
    have hJxJy : ⁅J x, J y⁆ ∈ idealAJ J 𝔞 := by
      simpa using hbc.lie_Jx_Jy_sub_mem_idealAJ hJ hadm.x_mem hadm.y_mem
    exact hadm.bracket_mem_of_generators hJ.1 hg hcodim hJ𝔞 (S := idealAJ J 𝔞)
      (fun _ hw ↦ hadm.lie_mem_idealAJ_of_mem hJ hg hcodim hJ𝔞 hw hxx hxy)
      (fun _ hw ↦ hadm.lie_mem_idealAJ_of_mem hJ hg hcodim hJ𝔞 hw hyx hyy) hJxJy u v

/-- **Existence of an adapted admissible frame in Case 2** (`L ⧸ 𝔞` abelian):
there exist an admissible frame `e` relative to `(x, y)` and real bracket constants
`(a, b, c, c', d')` satisfying `HasBracketConstants J 𝔞 x y a b c c' d' 0`. -/
theorem exists_admissibleFrame_abelian [FiniteDimensional ℝ L] {n : ℕ}
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    [IsLieAbelian (L ⧸ 𝔞)]
    (hdim : 2 * n = Module.finrank ℝ L) (hn : 2 ≤ n) :
    ∃ (e : Fin n → ℂ ⊗[ℝ] L) (x y : L) (a b c c' d' : ℝ),
      IsAdmissibleFrame J g 𝔞 hn e x y ∧
        HasBracketConstants J 𝔞 x y a b c c' d' 0 := by
  have h2 := finrank_idealAJ_add_two hJ.1 hcodim hJ𝔞
  have hlt1 : idealAJ J 𝔞 < 𝔞.toSubmodule :=
    lt_of_le_of_ne (idealAJ_le J 𝔞) fun heq ↦ by rw [heq] at h2; omega
  obtain ⟨x₀, hx₀𝔞, hx₀_norm, hx₀_orth⟩ := exists_unit_orth_of_lt hg hlt1
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀_norm
  let W : Submodule ℝ L := idealAJ J 𝔞 ⊔ (ℝ ∙ x₀)
  have hW_le : W ≤ 𝔞.toSubmodule :=
    sup_le (idealAJ_le J 𝔞) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀𝔞))
  have hW_inf : idealAJ J 𝔞 ⊓ (ℝ ∙ x₀) = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    rcases Submodule.mem_inf.mp hz with ⟨hzAJ, hzx⟩
    rcases Submodule.mem_span_singleton.mp hzx with ⟨r, rfl⟩
    have hr : r = 0 := by
      have h0 := hx₀_orth _ hzAJ
      simp only [map_smul, smul_eq_mul, hx₀_norm, mul_one] at h0; exact h0
    simp [hr]
  have hW_lt : W < 𝔞.toSubmodule := lt_of_le_of_ne hW_le fun heq ↦ by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (idealAJ J 𝔞) (ℝ ∙ x₀)
    rw [hW_inf, finrank_bot, add_zero, finrank_span_singleton hx₀_ne] at hs
    change Module.finrank ℝ W = _ at hs
    rw [heq] at hs; omega
  obtain ⟨y₀, hy₀𝔞, hy₀_norm, hy₀_orthW⟩ := exists_unit_orth_of_lt hg hW_lt
  have hy₀_orth : ∀ z ∈ idealAJ J 𝔞, g y₀ z = 0 :=
    fun z hz ↦ hy₀_orthW z (Submodule.mem_sup_left hz)
  have hx₀y₀ : g x₀ y₀ = 0 := by
    rw [hg.isSymm.eq]
    exact hy₀_orthW x₀ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₀))
  have hy₀x₀ : g y₀ x₀ = 0 := by rw [hg.isSymm.eq, hx₀y₀]
  let t₁ := g ⁅J x₀, x₀⁆ x₀ + g ⁅J x₀, y₀⁆ y₀
  let t₂ := g ⁅J y₀, x₀⁆ x₀ + g ⁅J y₀, y₀⁆ y₀
  have huv : ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ u * t₁ + v * t₂ = 0 := by
    by_cases h0 : t₁ = 0 ∧ t₂ = 0
    · exact ⟨1, 0, by norm_num, by simp [h0.1, h0.2]⟩
    · have hpos : 0 < t₁ ^ 2 + t₂ ^ 2 := by
        rcases not_and_or.mp h0 with h1 | h2
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg t₂]
        · nlinarith [sq_nonneg t₁, sq_pos_of_ne_zero h2]
      let r := Real.sqrt (t₁ ^ 2 + t₂ ^ 2)
      have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      have hr2 : r ^ 2 = t₁ ^ 2 + t₂ ^ 2 := Real.sq_sqrt (le_of_lt hpos)
      refine ⟨-t₂ / r, t₁ / r, ?_, by ring⟩
      field_simp [hr]; linear_combination -hr2
  obtain ⟨u, v, huv1, huv_tr⟩ := huv
  let x := u • x₀ + v • y₀
  let y := (-v) • x₀ + u • y₀
  have hx𝔞 : x ∈ 𝔞 := 𝔞.add_mem (𝔞.smul_mem u hx₀𝔞) (𝔞.smul_mem v hy₀𝔞)
  have hy𝔞 : y ∈ 𝔞 := 𝔞.add_mem (𝔞.smul_mem (-v) hx₀𝔞) (𝔞.smul_mem u hy₀𝔞)
  have hx_orth : ∀ z ∈ idealAJ J 𝔞, g x z = 0 := fun z hz ↦ by
    simp [x, hx₀_orth z hz, hy₀_orth z hz]
  have hy_orth : ∀ z ∈ idealAJ J 𝔞, g y z = 0 := fun z hz ↦ by
    simp [y, hx₀_orth z hz, hy₀_orth z hz]
  have hx_norm : g x x = 1 := by
    simp only [x, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hx₀_norm, hy₀_norm, hx₀y₀, hy₀x₀]
    linear_combination huv1
  have hy_norm : g y y = 1 := by
    simp only [y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hx₀_norm, hy₀_norm, hx₀y₀, hy₀x₀]
    linear_combination huv1
  have hxy_orth : g x y = 0 := by
    simp only [x, y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hx₀_norm, hy₀_norm, hx₀y₀, hy₀x₀]
    ring
  obtain ⟨e, hadm⟩ := exists_isAdmissibleFrame hJ.1 hg hcodim hJ𝔞 hdim hn hx𝔞 hy𝔞 hx_orth hy_orth
    hx_norm hy_norm hxy_orth
  have htr_zero : g ⁅J x, x⁆ x + g ⁅J x, y⁆ y = 0 := by
    have hrot : ∀ w : L, g ⁅w, x⁆ x + g ⁅w, y⁆ y = g ⁅w, x₀⁆ x₀ + g ⁅w, y₀⁆ y₀ := fun w ↦ by
      simp only [x, y, lie_add, lie_smul, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      linear_combination (g ⁅w, x₀⁆ x₀ + g ⁅w, y₀⁆ y₀) * huv1
    rw [hrot (J x)]
    simp only [x, map_add, map_smul, add_lie, smul_lie, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    linear_combination huv_tr
  let a := g ⁅J x, x⁆ x; let b := g ⁅J x, x⁆ y
  let c := g ⁅J x, y⁆ x; let c' := g ⁅J y, y⁆ x; let d' := g ⁅J y, y⁆ y
  have h1 : ⁅J x, x⁆ - (a • x + b • y) ∈ idealAJ J 𝔞 :=
    hadm.sub_proj_mem_idealAJ hJ.1 hg hcodim hJ𝔞 (𝔞.lie_mem hx𝔞)
  have h2 : ⁅J x, y⁆ - (c • x - a • y) ∈ idealAJ J 𝔞 := by
    have h2' : ⁅J x, y⁆ - (g ⁅J x, y⁆ x • x + g ⁅J x, y⁆ y • y) ∈ idealAJ J 𝔞 :=
      hadm.sub_proj_mem_idealAJ hJ.1 hg hcodim hJ𝔞 (𝔞.lie_mem hy𝔞)
    have hga : g ⁅J x, y⁆ y = -a := by linarith
    rw [hga] at h2'
    have heq : c • x + (-a) • y = c • x - a • y := by module
    rwa [heq] at h2'
  have h5 : ⁅J x, J y⁆ - (0 : ℝ) • J x ∈ 𝔞 := by
    rw [zero_smul, sub_zero, ← 𝔞.mkQ_eq_zero, LieHom.map_lie]
    exact LieModule.IsTrivial.trivial (𝔞.mkQ (J x)) (𝔞.mkQ (J y))
  have h3 : ⁅J y, x⁆ - ((c - 0) • x - a • y) ∈ idealAJ J 𝔞 := by
    have hdiff : ⁅J x, y⁆ - ⁅J y, x⁆ ∈ idealAJ J 𝔞 := by
      rw [mem_idealAJ_iff hJ.1]
      refine ⟨𝔞.sub_mem (𝔞.lie_mem hy𝔞) (𝔞.lie_mem hx𝔞), ?_⟩
      rw [← lie_Jx_Jy_eq_J_sub hJ hx𝔞 hy𝔞]
      simpa using h5
    have hsub := (idealAJ J 𝔞).sub_mem h2 hdiff
    have heq : (⁅J x, y⁆ - (c • x - a • y)) - (⁅J x, y⁆ - ⁅J y, x⁆) =
        ⁅J y, x⁆ - ((c - 0) • x - a • y) := by module
    rwa [heq] at hsub
  have h4 : ⁅J y, y⁆ - (c' • x + d' • y) ∈ idealAJ J 𝔞 :=
    hadm.sub_proj_mem_idealAJ hJ.1 hg hcodim hJ𝔞 (𝔞.lie_mem hy𝔞)
  exact ⟨e, x, y, a, b, c, c', d', hadm, ⟨h1, h2, h3, h4, h5⟩⟩

end AbelianCase

end
end Papers.arxiv_2410_04791
