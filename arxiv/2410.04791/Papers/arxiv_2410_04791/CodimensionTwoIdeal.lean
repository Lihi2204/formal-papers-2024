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

public import Papers.arxiv_2410_04791.ChernTorsion

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Lie Algebras with Codimension $2$ Abelian Ideals and Admissible Frames

Structural theory and admissible-frame structure-constant relations for finite-dimensional real Lie
algebras $L$ equipped with an integrable complex structure $J$, a compatible Hermitian metric $g$,
and a codimension-$2$ abelian ideal $\mathfrak{a}$ satisfying $J\mathfrak{a} \neq \mathfrak{a}$,
formalizing the first half of Section 3 (definitions of $\mathfrak{a}_J$, admissible frames, and
`\label{lemma2}`) of Kexiang Cao and Fangyang Zheng,
*"Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals"*
(`arXiv:2410.04791v1`) in Lean with standard axioms.

## Main declarations

- **Fundamental subspaces and the $J$-invariant Lie ideal $\mathfrak{a}_J$**:
  `Papers.arxiv_2410_04791.idealAJ`, `Papers.arxiv_2410_04791.sup_map_J_eq_top`,
  `Papers.arxiv_2410_04791.finrank_idealAJ_add_four`,
  `Papers.arxiv_2410_04791.lieIdealAJ`.
- **Head/tail index splitting and admissible unitary frames**:
  `Papers.arxiv_2410_04791.headIdx`, `Papers.arxiv_2410_04791.tailIdx`,
  `Papers.arxiv_2410_04791.headTailEquiv`,
  `Papers.arxiv_2410_04791.paramDelta`, `Papers.arxiv_2410_04791.paramDeltaPrime`,
  `Papers.arxiv_2410_04791.paramT`, `Papers.arxiv_2410_04791.IsAdmissibleFrame`,
  `Papers.arxiv_2410_04791.exists_isAdmissibleFrame`.
- **Structure-constant relations for tail-adapted and admissible frames**:
  `Papers.arxiv_2410_04791.structC_tail_tail_eq_zero_of_tail`,
  `Papers.arxiv_2410_04791.structD_tail_eq_zero_of_tail`,
  `Papers.arxiv_2410_04791.structC_head_head_tail_eq_zero_of_tail`,
  `Papers.arxiv_2410_04791.structD_tail_head_head_eq_zero_of_tail`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structC_tail_tail_eq_zero`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structD_tail_eq_zero`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structC_head_head_tail_eq_zero`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structD_tail_head_head_eq_zero`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structC_head0_tail`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structC_head1_tail`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structC_head0_head1`.

## Source correspondence

In `main.tex` (Section 3, lines 270–318):
- `\label{a'andb}` (lines 286–290): `idealAJ`, `finrank_idealAJ_add_four`, `lieIdealAJ`.
- `\label{def}` and `\label{def2}` (lines 299–307): `IsAdmissibleFrame`, `paramDelta`,
  `paramDeltaPrime`, `paramT`, `exists_isAdmissibleFrame`.
- `\label{lemma2}`, and `\label{eqCD2}` (lines 310–318):
  `IsAdmissibleFrame.structC_tail_tail_eq_zero`, `IsAdmissibleFrame.structD_tail_eq_zero`,
  `IsAdmissibleFrame.structC_head_head_tail_eq_zero`,
  `IsAdmissibleFrame.structD_tail_head_head_eq_zero`,
  `IsAdmissibleFrame.structC_head0_tail`, `IsAdmissibleFrame.structC_head1_tail`,
  `IsAdmissibleFrame.structC_head0_head1`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2410_04791

noncomputable section

/-! ### 1. Fundamental Subspace $\mathfrak{a}_J$, Lie Ideal Structure, and Dimension Bounds -/

section IdealAJ

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Elements of an abelian Lie ideal commute in the ambient Lie algebra. -/
theorem lie_eq_zero_of_mem_abelian {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞] {x y : L}
    (hx : x ∈ 𝔞) (hy : y ∈ 𝔞) : ⁅x, y⁆ = 0 := by
  have h := LieModule.IsTrivial.trivial (⟨x, hx⟩ : 𝔞) (⟨y, hy⟩ : 𝔞)
  rwa [LieIdeal.coe_bracket_of_module, Subtype.ext_iff, ZeroMemClass.coe_zero] at h

/-- The $J$-invariant core $\mathfrak{a}_J = \mathfrak{a} \cap J\mathfrak{a}$ of a Lie ideal
$\mathfrak{a} \subseteq L$ as an $\mathbb{R}$-submodule of $L$. -/
def idealAJ (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) : Submodule ℝ L :=
  𝔞.toSubmodule ⊓ Submodule.map J 𝔞.toSubmodule

/-- Definitional unfolding of `idealAJ`. -/
theorem idealAJ_def (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) :
    idealAJ J 𝔞 = 𝔞.toSubmodule ⊓ Submodule.map J 𝔞.toSubmodule := rfl

/-- `idealAJ J 𝔞` is contained in `𝔞`. -/
theorem idealAJ_le (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) :
    idealAJ J 𝔞 ≤ 𝔞.toSubmodule := inf_le_left

/-- When $J^2 = -\mathrm{id}$, a vector $x \in L$ lies in `idealAJ J 𝔞` if and only if
$x \in \mathfrak{a}$ and $J x \in \mathfrak{a}$. -/
theorem mem_idealAJ_iff {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    (𝔞 : LieIdeal ℝ L) {x : L} :
    x ∈ idealAJ J 𝔞 ↔ x ∈ 𝔞 ∧ J x ∈ 𝔞 := by
  have hJJ : ∀ z : L, J (J z) = -z := fun z ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 z
  rw [idealAJ, Submodule.mem_inf, Submodule.mem_map]
  refine ⟨fun ⟨hx, u, hu, hux⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hJx⟩ ↦ ⟨hx, -J x, ?_, ?_⟩⟩
  · rw [← hux, hJJ]
    exact 𝔞.neg_mem hu
  · exact 𝔞.neg_mem hJx
  · rw [map_neg, hJJ, neg_neg]

/-- When $J^2 = -\mathrm{id}$, `idealAJ J 𝔞` is $J$-invariant: $x \in \mathfrak{a}_J$ implies
$J x \in \mathfrak{a}_J$. -/
theorem apply_J_mem_idealAJ {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {𝔞 : LieIdeal ℝ L} {x : L} (hx : x ∈ idealAJ J 𝔞) :
    J x ∈ idealAJ J 𝔞 := by
  have hJJ : J (J x) = -x := by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x
  rw [mem_idealAJ_iff hJ2] at hx ⊢
  exact ⟨hx.2, hJJ.symm ▸ 𝔞.neg_mem hx.1⟩

/-- Linear equivalence $L \simeq_{\mathbb{R}} L$ induced by an almost complex structure $J$ with
$J^2 = -\mathrm{id}$ (having inverse $-J$). -/
def equivOfSqEqNegId {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) : L ≃ₗ[ℝ] L :=
  { J with
    invFun := fun x ↦ -J x
    left_inv := fun x ↦ by
      have hJJ : J (J x) = -x := by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x
      change -J (J x) = x
      rw [hJJ, neg_neg]
    right_inv := fun x ↦ by
      have hJJ : J (J x) = -x := by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x
      change J (-J x) = x
      rw [map_neg, hJJ, neg_neg] }

@[simp]
theorem equivOfSqEqNegId_apply {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) (x : L) :
    equivOfSqEqNegId hJ2 x = J x := rfl

@[simp]
theorem equivOfSqEqNegId_symm_apply {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) (x : L) :
    (equivOfSqEqNegId hJ2).symm x = -J x := rfl

/-- Any $J$-invariant $\mathbb{R}$-submodule of $L$ has even real dimension when
$J^2 = -\mathrm{id}$. -/
private lemma even_finrank_of_J_invariant [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) (W : Submodule ℝ L) (hW : ∀ x ∈ W, J x ∈ W) :
    Even (Module.finrank ℝ W) := by
  let JW : Module.End ℝ W := J.restrict hW
  have hJW2 : JW ∘ₗ JW = (-1 : ℝ) • LinearMap.id := by
    ext ⟨x, hx⟩
    have hJJ : J (J x) = -x := by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x
    simpa [JW, LinearMap.comp_apply] using hJJ
  have hdet1 : LinearMap.det (JW ∘ₗ JW) = LinearMap.det JW * LinearMap.det JW :=
    LinearMap.det_comp JW JW
  have hdet2 : LinearMap.det (JW ∘ₗ JW) = (-1 : ℝ) ^ Module.finrank ℝ W := by
    rw [hJW2, LinearMap.det_smul, LinearMap.det_id, mul_one]
  rcases Nat.even_or_odd (Module.finrank ℝ W) with hev | hodd
  · exact hev
  · exfalso
    have hneg : (-1 : ℝ) ^ Module.finrank ℝ W = -1 := hodd.neg_one_pow
    have hnn : 0 ≤ LinearMap.det JW * LinearMap.det JW := mul_self_nonneg _
    linarith

/-- For a codimension-$2$ Lie ideal $\mathfrak{a} \subseteq L$ with
$J\mathfrak{a} \neq \mathfrak{a}$ and $J^2 = -\mathrm{id}$, $\mathfrak{a}$ and $J\mathfrak{a}$
span $L$: $\mathfrak{a} + J\mathfrak{a} = L$. -/
theorem sup_map_J_eq_top [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {𝔞 : LieIdeal ℝ L}
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule) :
    𝔞.toSubmodule ⊔ Submodule.map J 𝔞.toSubmodule = ⊤ := by
  have hJJ : ∀ z : L, J (J z) = -z := fun z ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 z
  have hdimL : Module.finrank ℝ 𝔞.toSubmodule + 2 = Module.finrank ℝ L := by
    have hq := Submodule.finrank_quotient_add_finrank 𝔞.toSubmodule
    change Module.finrank ℝ (L ⧸ 𝔞) + Module.finrank ℝ 𝔞.toSubmodule = Module.finrank ℝ L at hq
    omega
  have hdimJ𝔞 : Module.finrank ℝ (Submodule.map J 𝔞.toSubmodule) =
      Module.finrank ℝ 𝔞.toSubmodule :=
    LinearEquiv.finrank_map_eq (equivOfSqEqNegId hJ2) 𝔞.toSubmodule
  let S : Submodule ℝ L := 𝔞.toSubmodule ⊔ Submodule.map J 𝔞.toSubmodule
  have hS_inv : ∀ x ∈ S, J x ∈ S := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩
    rw [map_add, hJJ]
    exact Submodule.add_mem S
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem hu))
      (Submodule.mem_sup_left (𝔞.neg_mem hw))
  obtain ⟨kS, hkS⟩ := even_finrank_of_J_invariant hJ2 S hS_inv
  obtain ⟨kL, hkL⟩ := even_finrank_of_J_invariant hJ2 ⊤ (fun _ _ ↦ trivial)
  rw [finrank_top] at hkL
  have hle1 : Module.finrank ℝ 𝔞.toSubmodule ≤ Module.finrank ℝ S :=
    Submodule.finrank_mono le_sup_left
  have hne1 : Module.finrank ℝ 𝔞.toSubmodule ≠ Module.finrank ℝ S := by
    intro heq
    have hS_eq : 𝔞.toSubmodule = S := Submodule.eq_of_le_of_finrank_eq le_sup_left heq
    have hmap_le : Submodule.map J 𝔞.toSubmodule ≤ 𝔞.toSubmodule :=
      (le_sup_right : Submodule.map J 𝔞.toSubmodule ≤ S).trans hS_eq.symm.le
    exact hJ𝔞 (Submodule.eq_of_le_of_finrank_eq hmap_le hdimJ𝔞)
  have hle2 : Module.finrank ℝ S ≤ Module.finrank ℝ L := Submodule.finrank_le S
  have hS_top : Module.finrank ℝ S = Module.finrank ℝ L := by omega
  exact Submodule.eq_top_of_finrank_eq hS_top

/-- When $\mathfrak{a}$ has codimension $2$ in $L$ and $J\mathfrak{a} \neq \mathfrak{a}$,
$\mathfrak{a}_J = \mathfrak{a} \cap J\mathfrak{a}$ has codimension $2$ in $\mathfrak{a}$:
$\dim_{\mathbb{R}} \mathfrak{a}_J + 2 = \dim_{\mathbb{R}} \mathfrak{a}$. -/
theorem finrank_idealAJ_add_two [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {𝔞 : LieIdeal ℝ L}
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule) :
    Module.finrank ℝ (idealAJ J 𝔞) + 2 = Module.finrank ℝ 𝔞.toSubmodule := by
  have hdimL : Module.finrank ℝ 𝔞.toSubmodule + 2 = Module.finrank ℝ L := by
    have hq := Submodule.finrank_quotient_add_finrank 𝔞.toSubmodule
    change Module.finrank ℝ (L ⧸ 𝔞) + Module.finrank ℝ 𝔞.toSubmodule = Module.finrank ℝ L at hq
    omega
  have hdimJ𝔞 : Module.finrank ℝ (Submodule.map J 𝔞.toSubmodule) =
      Module.finrank ℝ 𝔞.toSubmodule :=
    LinearEquiv.finrank_map_eq (equivOfSqEqNegId hJ2) 𝔞.toSubmodule
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    𝔞.toSubmodule (Submodule.map J 𝔞.toSubmodule)
  rw [sup_map_J_eq_top hJ2 hcodim hJ𝔞, finrank_top, ← idealAJ_def, hdimJ𝔞] at hsup
  omega

/-- When $\mathfrak{a}$ has codimension $2$ in $L$ and $J\mathfrak{a} \neq \mathfrak{a}$,
$\mathfrak{a}_J = \mathfrak{a} \cap J\mathfrak{a}$ has codimension $4$ in $L$:
$\dim_{\mathbb{R}} \mathfrak{a}_J + 4 = \dim_{\mathbb{R}} L$. -/
theorem finrank_idealAJ_add_four [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {𝔞 : LieIdeal ℝ L}
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule) :
    Module.finrank ℝ (idealAJ J 𝔞) + 4 = Module.finrank ℝ L := by
  have h1 := finrank_idealAJ_add_two hJ2 hcodim hJ𝔞
  have hq := Submodule.finrank_quotient_add_finrank 𝔞.toSubmodule
  change Module.finrank ℝ (L ⧸ 𝔞) + Module.finrank ℝ 𝔞.toSubmodule = Module.finrank ℝ L at hq
  omega

/-- Any Lie algebra $L$ admitting an almost complex structure $J$ and a codimension-$2$ ideal
$\mathfrak{a}$ with $J\mathfrak{a} \neq \mathfrak{a}$ has complex dimension $n \geq 2$. -/
theorem two_le_of_two_mul_eq_finrank [FiniteDimensional ℝ L] {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {𝔞 : LieIdeal ℝ L}
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hdim : 2 * n = Module.finrank ℝ L) : 2 ≤ n := by
  have h4 := finrank_idealAJ_add_four hJ2 hcodim hJ𝔞
  omega

/-- Every frame `e : Fin n → ℂ ⊗[ℝ] L` of $(L, J)$ satisfies $2n = \dim_{\mathbb{R}} L$. -/
theorem IsFrame.two_mul_eq_finrank [FiniteDimensional ℝ L] {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) :
    2 * n = Module.finrank ℝ L := by
  have hcard : Module.finrank ℂ (Module.End.eigenspace (J.baseChange ℂ) Complex.I) = n := by
    rw [Module.finrank_eq_card_basis he.oneZeroBasis, Fintype.card_fin]
  rw [← hcard]
  exact finrank_oneZero_mul_two hJ2

/-- For an integrable complex structure $J$ and a codimension-$2$ abelian ideal $\mathfrak{a}$ with
$J\mathfrak{a} \neq \mathfrak{a}$, the subspace $\mathfrak{a}_J = \mathfrak{a} \cap J\mathfrak{a}$
is closed under the Lie bracket with all of $L$. -/
theorem lie_mem_idealAJ [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (v : L) {z : L} (hz : z ∈ idealAJ J 𝔞) :
    ⁅v, z⁆ ∈ idealAJ J 𝔞 := by
  have hint := (isComplexLieStructure_iff_integrability J).mp hJ
  have hz_mem : z ∈ 𝔞 ∧ J z ∈ 𝔞 := (mem_idealAJ_iff hJ.1 𝔞).mp hz
  have htop : v ∈ 𝔞.toSubmodule ⊔ Submodule.map J 𝔞.toSubmodule := by
    rw [sup_map_J_eq_top hJ.1 hcodim hJ𝔞]; trivial
  rcases Submodule.mem_sup.mp htop with ⟨u, hu, v', hv', rfl⟩
  rcases Submodule.mem_map.mp hv' with ⟨w, hw, rfl⟩
  rw [add_lie]
  have huz : ⁅u, z⁆ = 0 := lie_eq_zero_of_mem_abelian hu hz_mem.1
  rw [huz, zero_add]
  have hzw : ⁅z, w⁆ = 0 := lie_eq_zero_of_mem_abelian hz_mem.1 hw
  have hJzw : ⁅J z, w⁆ = 0 := lie_eq_zero_of_mem_abelian hz_mem.2 hw
  have hN := hint.2 z w
  rw [hzw, hJzw, map_zero, zero_sub, add_zero] at hN
  have hJ_eq : J ⁅z, J w⁆ = ⁅J z, J w⁆ := by
    have h0 : ⁅J z, J w⁆ = J ⁅z, J w⁆ := sub_eq_zero.mp (by
      have : -(⁅J z, J w⁆ - J ⁅z, J w⁆) = 0 := by abel_nf at hN ⊢; exact hN
      exact neg_eq_zero.mp this)
    exact h0.symm
  have hzJw_in : ⁅z, J w⁆ ∈ idealAJ J 𝔞 := by
    rw [mem_idealAJ_iff hJ.1]
    refine ⟨?_, ?_⟩
    · rw [← lie_skew]
      exact 𝔞.neg_mem (𝔞.lie_mem hz_mem.1)
    · rw [hJ_eq, ← lie_skew]
      exact 𝔞.neg_mem (𝔞.lie_mem hz_mem.2)
  rw [← lie_skew (J w) z]
  exact (idealAJ J 𝔞).neg_mem hzJw_in

/-- The $J$-invariant Lie ideal $\mathfrak{a}_J = \mathfrak{a} \cap J\mathfrak{a}$ of $L$. -/
def lieIdealAJ [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (𝔞 : LieIdeal ℝ L) [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule) : LieIdeal ℝ L :=
  { idealAJ J 𝔞 with
    lie_mem := fun {v _} hz ↦ lie_mem_idealAJ hJ hcodim hJ𝔞 v hz }

@[simp]
theorem lieIdealAJ_toSubmodule [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (𝔞 : LieIdeal ℝ L) [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule) :
    (lieIdealAJ hJ 𝔞 hcodim hJ𝔞).toSubmodule = idealAJ J 𝔞 := rfl

@[simp]
theorem mem_lieIdealAJ_iff [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (𝔞 : LieIdeal ℝ L) [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule) {x : L} :
    x ∈ lieIdealAJ hJ 𝔞 hcodim hJ𝔞 ↔ x ∈ idealAJ J 𝔞 := Iff.rfl

end IdealAJ

/-! ### 2. Head/Tail Index Splitting on `Fin n` -/

section IndexSplitting

/-- Embedding of the two head indices `0, 1` (corresponding to frame indices $1, 2$) into `Fin n`
for $n \geq 2$. -/
def headIdx {n : ℕ} (hn : 2 ≤ n) (α : Fin 2) : Fin n :=
  ⟨α.1, by omega⟩

/-- Definitional unfolding of `headIdx`. -/
theorem headIdx_def {n : ℕ} (hn : 2 ≤ n) (α : Fin 2) :
    headIdx hn α = ⟨α.1, by omega⟩ := rfl

@[simp, grind =]
theorem val_headIdx {n : ℕ} (hn : 2 ≤ n) (α : Fin 2) :
    (headIdx hn α).1 = α.1 := rfl

/-- Embedding of the $n - 2$ tail indices `r ↦ r + 2` (corresponding to frame indices
$3, \dots, n$) into `Fin n` for $n \geq 2$. -/
def tailIdx {n : ℕ} (hn : 2 ≤ n) (r : Fin (n - 2)) : Fin n :=
  ⟨r.1 + 2, by omega⟩

/-- Definitional unfolding of `tailIdx`. -/
theorem tailIdx_def {n : ℕ} (hn : 2 ≤ n) (r : Fin (n - 2)) :
    tailIdx hn r = ⟨r.1 + 2, by omega⟩ := rfl

@[simp, grind =]
theorem val_tailIdx {n : ℕ} (hn : 2 ≤ n) (r : Fin (n - 2)) :
    (tailIdx hn r).1 = r.1 + 2 := rfl

theorem headIdx_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (headIdx hn) :=
  fun _ _ h ↦ Fin.ext (by simpa [headIdx] using congrArg Fin.val h)

theorem tailIdx_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (tailIdx hn) :=
  fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

@[simp]
theorem headIdx_inj {n : ℕ} (hn : 2 ≤ n) {α β : Fin 2} :
    headIdx hn α = headIdx hn β ↔ α = β :=
  (headIdx_injective hn).eq_iff

@[simp]
theorem tailIdx_inj {n : ℕ} (hn : 2 ≤ n) {r s : Fin (n - 2)} :
    tailIdx hn r = tailIdx hn s ↔ r = s :=
  (tailIdx_injective hn).eq_iff

@[simp]
theorem headIdx_ne_tailIdx {n : ℕ} (hn : 2 ≤ n) (α : Fin 2) (r : Fin (n - 2)) :
    headIdx hn α ≠ tailIdx hn r := by
  intro h
  have := congrArg Fin.val h
  dsimp at this
  omega

@[simp]
theorem tailIdx_ne_headIdx {n : ℕ} (hn : 2 ≤ n) (r : Fin (n - 2)) (α : Fin 2) :
    tailIdx hn r ≠ headIdx hn α :=
  (headIdx_ne_tailIdx hn α r).symm

/-- Equivalence `Fin 2 ⊕ Fin (n - 2) ≃ Fin n` partitioning `Fin n` into head and tail indices. -/
def headTailEquiv {n : ℕ} (hn : 2 ≤ n) : Fin 2 ⊕ Fin (n - 2) ≃ Fin n where
  toFun := Sum.elim (headIdx hn) (tailIdx hn)
  invFun k := if hk : k.1 < 2 then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - 2, by omega⟩
  left_inv x := by
    rcases x with α | r
    · simp [headIdx, α.isLt]
    · have hnot : ¬ (r.1 + 2 < 2) := by omega
      simp [tailIdx, hnot]
  right_inv k := by
    by_cases hk : k.1 < 2
    · simp [hk, headIdx]
    · simp only [hk, ↓reduceDIte, Sum.elim_inr]
      exact Fin.ext (by dsimp [tailIdx]; omega)

/-- Every index in `Fin n` ($n \geq 2$) is either a head index or a tail index. -/
theorem eq_headIdx_or_tailIdx {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    (∃ α : Fin 2, k = headIdx hn α) ∨ (∃ r : Fin (n - 2), k = tailIdx hn r) := by
  by_cases hk : k.1 < 2
  · exact Or.inl ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨k.1 - 2, by omega⟩, Fin.ext (by dsimp [tailIdx]; omega)⟩

/-- Splitting a sum over `Fin n` ($n \geq 2$) into head indices `0, 1` and tail indices. -/
theorem sum_fin_eq_sum_headIdx_add_sum_tailIdx {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : 2 ≤ n) (f : Fin n → M) :
    ∑ k : Fin n, f k =
      (∑ α : Fin 2, f (headIdx hn α)) + ∑ r : Fin (n - 2), f (tailIdx hn r) := by
  rw [← Equiv.sum_comp (headTailEquiv hn) f, Fintype.sum_sum_type]
  rfl

end IndexSplitting

/-! ### 3. Admissible Frames, Existence, and Structure-Constant Relations -/

section AdmissibleFrames

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Scalar parameter $\delta = g(J x, y)$ associated to $(x, y)$ in $(L, J, g)$. -/
def paramDelta (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) (x y : L) : ℝ :=
  g (J x) y

theorem paramDelta_def (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) (x y : L) :
    paramDelta J g x y = g (J x) y := rfl

/-- Scalar parameter $\delta' = \sqrt{1 - \delta^2}$ associated to $(x, y)$ in $(L, J, g)$. -/
def paramDeltaPrime (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) (x y : L) : ℝ :=
  Real.sqrt (1 - (paramDelta J g x y) ^ 2)

theorem paramDeltaPrime_def (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) (x y : L) :
    paramDeltaPrime J g x y = Real.sqrt (1 - (paramDelta J g x y) ^ 2) := rfl

/-- Purely imaginary parameter $t = i \delta / \delta'$ associated to $(x, y)$ in $(L, J, g)$. -/
def paramT (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) (x y : L) : ℂ :=
  Complex.I * (paramDelta J g x y : ℂ) / (paramDeltaPrime J g x y : ℂ)

theorem paramT_def (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) (x y : L) :
    paramT J g x y = Complex.I * (paramDelta J g x y : ℂ) / (paramDeltaPrime J g x y : ℂ) := rfl

/-- Complex conjugation negates the purely imaginary parameter `paramT`: $\bar{t} = -t$. -/
@[simp]
theorem star_paramT (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) (x y : L) :
    star (paramT J g x y) = -paramT J g x y := by
  simp only [paramT, Complex.star_def, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Cauchy–Schwarz bound $|\delta| < 1$ and $\delta' > 0$ for unit vectors $x, y \in \mathfrak{a}$
with $y \perp \mathfrak{a}_J$. -/
theorem abs_paramDelta_lt_one {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {𝔞 : LieIdeal ℝ L} {x y : L} (hx_mem : x ∈ 𝔞) (hy_mem : y ∈ 𝔞)
    (hy_orth : ∀ z ∈ idealAJ J 𝔞, g y z = 0) (hx_norm : g x x = 1) (hy_norm : g y y = 1) :
    1 - (paramDelta J g x y) ^ 2 > 0 ∧
      -1 < paramDelta J g x y ∧ paramDelta J g x y < 1 ∧
      0 < paramDeltaPrime J g x y ∧ paramDeltaPrime J g x y ≤ 1 := by
  let δ := paramDelta J g x y
  have hJJ : ∀ z : L, J (J z) = -z := fun z ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 z
  have hJx_norm : g (J x) (J x) = 1 := by rw [hg.apply_J_J, hx_norm]
  have hw_eq : g (y - δ • J x) (y - δ • J x) = 1 - δ ^ 2 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hy_norm, hJx_norm, hg.isSymm.eq y (J x)]
    dsimp only [δ, paramDelta]
    ring
  have hw_ne : y - δ • J x ≠ 0 := by
    intro h0
    have hy_eq : y = δ • J x := sub_eq_zero.mp h0
    have hy_AJ : y ∈ idealAJ J 𝔞 := by
      rw [mem_idealAJ_iff hJ2]
      refine ⟨hy_mem, ?_⟩
      rw [hy_eq, map_smul, hJJ, smul_neg]
      exact 𝔞.neg_mem (𝔞.smul_mem δ hx_mem)
    linarith [hy_orth y hy_AJ]
  have hpos : 0 < 1 - δ ^ 2 := hw_eq ▸ hg.self_pos hw_ne
  have hm1 : -1 < δ := by nlinarith [sq_nonneg (δ + 1)]
  have hp1 : δ < 1 := by nlinarith [sq_nonneg (δ - 1)]
  have hdp_pos : 0 < paramDeltaPrime J g x y := Real.sqrt_pos.mpr hpos
  have hdp_le : paramDeltaPrime J g x y ≤ 1 := by
    rw [paramDeltaPrime, Real.sqrt_le_one]
    nlinarith [sq_nonneg δ]
  exact ⟨hpos, hm1, hp1, hdp_pos, hdp_le⟩

/-- A unitary frame `e : Fin n → ℂ ⊗[ℝ] L` of $(L, J, g)$ ($n \geq 2$) is an *admissible frame*
with respect to an orthonormal pair $(x, y)$ in $\mathfrak{a} \cap \mathfrak{a}_J^\perp$ if its
tail vectors $e_3, \dots, e_n$ have real parts in $\mathfrak{a}_J$,
$e_1 = \frac{1}{\sqrt{2}} \iota_{1,0}(x)$, and
$\frac{1}{\sqrt{2}} \iota_{1,0}(y) = i\delta e_1 + \delta' e_2$. -/
def IsAdmissibleFrame {n : ℕ} (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L)
    (𝔞 : LieIdeal ℝ L) (hn : 2 ≤ n) (e : Fin n → ℂ ⊗[ℝ] L) (x y : L) : Prop :=
  IsUnitaryFrame J g e ∧
    x ∈ 𝔞 ∧ y ∈ 𝔞 ∧
    (∀ z ∈ idealAJ J 𝔞, g x z = 0) ∧
    (∀ z ∈ idealAJ J 𝔞, g y z = 0) ∧
    g x x = 1 ∧ g y y = 1 ∧ g x y = 0 ∧
    (∀ r : Fin (n - 2), TauCeti.realPart L (e (tailIdx hn r)) ∈ idealAJ J 𝔞) ∧
    e (headIdx hn 0) = (Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J x ∧
    (Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J y =
      (Complex.I * (paramDelta J g x y : ℂ)) • e (headIdx hn 0) +
        (paramDeltaPrime J g x y : ℂ) • e (headIdx hn 1)

/-- Definitional unfolding of `IsAdmissibleFrame`. -/
theorem isAdmissibleFrame_def {n : ℕ} (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L)
    (𝔞 : LieIdeal ℝ L) (hn : 2 ≤ n) (e : Fin n → ℂ ⊗[ℝ] L) (x y : L) :
    IsAdmissibleFrame J g 𝔞 hn e x y =
      (IsUnitaryFrame J g e ∧
        x ∈ 𝔞 ∧ y ∈ 𝔞 ∧
        (∀ z ∈ idealAJ J 𝔞, g x z = 0) ∧
        (∀ z ∈ idealAJ J 𝔞, g y z = 0) ∧
        g x x = 1 ∧ g y y = 1 ∧ g x y = 0 ∧
        (∀ r : Fin (n - 2), TauCeti.realPart L (e (tailIdx hn r)) ∈ idealAJ J 𝔞) ∧
        e (headIdx hn 0) = (Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J x ∧
        (Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J y =
          (Complex.I * (paramDelta J g x y : ℂ)) • e (headIdx hn 0) +
            (paramDeltaPrime J g x y : ℂ) • e (headIdx hn 1)) := rfl

namespace IsAdmissibleFrame

variable {n : ℕ} {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} {𝔞 : LieIdeal ℝ L}
  {hn : 2 ≤ n} {e : Fin n → ℂ ⊗[ℝ] L} {x y : L}

theorem isUnitaryFrame (h : IsAdmissibleFrame J g 𝔞 hn e x y) : IsUnitaryFrame J g e := h.1
theorem isFrame (h : IsAdmissibleFrame J g 𝔞 hn e x y) : IsFrame J e := h.1.isFrame
theorem x_mem (h : IsAdmissibleFrame J g 𝔞 hn e x y) : x ∈ 𝔞 := h.2.1
theorem y_mem (h : IsAdmissibleFrame J g 𝔞 hn e x y) : y ∈ 𝔞 := h.2.2.1
theorem x_orth (h : IsAdmissibleFrame J g 𝔞 hn e x y) : ∀ z ∈ idealAJ J 𝔞, g x z = 0 := h.2.2.2.1
theorem y_orth (h : IsAdmissibleFrame J g 𝔞 hn e x y) : ∀ z ∈ idealAJ J 𝔞, g y z = 0 :=
  h.2.2.2.2.1
theorem x_norm (h : IsAdmissibleFrame J g 𝔞 hn e x y) : g x x = 1 := h.2.2.2.2.2.1
theorem y_norm (h : IsAdmissibleFrame J g 𝔞 hn e x y) : g y y = 1 := h.2.2.2.2.2.2.1
theorem xy_orth (h : IsAdmissibleFrame J g 𝔞 hn e x y) : g x y = 0 := h.2.2.2.2.2.2.2.1
theorem tail_realPart_mem (h : IsAdmissibleFrame J g 𝔞 hn e x y) :
    ∀ r : Fin (n - 2), TauCeti.realPart L (e (tailIdx hn r)) ∈ idealAJ J 𝔞 :=
  h.2.2.2.2.2.2.2.2.1
theorem head_zero (h : IsAdmissibleFrame J g 𝔞 hn e x y) :
    e (headIdx hn 0) = (Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J x := h.2.2.2.2.2.2.2.2.2.1
theorem iotaOneZero_y_eq (h : IsAdmissibleFrame J g 𝔞 hn e x y) :
    (Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J y =
      (Complex.I * (paramDelta J g x y : ℂ)) • e (headIdx hn 0) +
        (paramDeltaPrime J g x y : ℂ) • e (headIdx hn 1) := h.2.2.2.2.2.2.2.2.2.2

theorem paramDeltaPrime_pos (hJ2 : J ∘ₗ J = -LinearMap.id) (hg : IsHermitianMetric J g)
    (h : IsAdmissibleFrame J g 𝔞 hn e x y) : 0 < paramDeltaPrime J g x y :=
  (abs_paramDelta_lt_one hJ2 hg h.x_mem h.y_mem h.y_orth h.x_norm h.y_norm).2.2.2.1

theorem sq_paramDeltaPrime (hJ2 : J ∘ₗ J = -LinearMap.id) (hg : IsHermitianMetric J g)
    (h : IsAdmissibleFrame J g 𝔞 hn e x y) :
    (paramDeltaPrime J g x y) ^ 2 = 1 - (paramDelta J g x y) ^ 2 :=
  Real.sq_sqrt
    (le_of_lt (abs_paramDelta_lt_one hJ2 hg h.x_mem h.y_mem h.y_orth h.x_norm h.y_norm).1)

theorem head_one (hJ2 : J ∘ₗ J = -LinearMap.id) (hg : IsHermitianMetric J g)
    (h : IsAdmissibleFrame J g 𝔞 hn e x y) :
    e (headIdx hn 1) = (paramDeltaPrime J g x y : ℂ)⁻¹ •
      ((Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J y -
        (Complex.I * (paramDelta J g x y : ℂ)) • e (headIdx hn 0)) := by
  have hne : (paramDeltaPrime J g x y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (h.paramDeltaPrime_pos hJ2 hg))
  rw [h.iotaOneZero_y_eq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hne, one_smul]

end IsAdmissibleFrame

/-- Orthogonal complement of any submodule with respect to a Hermitian metric is complementary. -/
theorem isCompl_orthogonal_of_hermitian [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g) (W : Submodule ℝ L) :
    IsCompl W (g.orthogonal W) := by
  rw [g.isCompl_orthogonal_iff_disjoint hg.isSymm.isRefl, Submodule.disjoint_def]
  intro z hz hzo
  by_contra hz0
  linarith [hg.self_pos hz0, hzo z hz]

/-- Given $V_1 < V_2$, there exists a unit vector $u \in V_2$ with $g(u, z) = 0$ for all
$z \in V_1$. -/
theorem exists_unit_orth_of_lt [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {V₁ V₂ : Submodule ℝ L} (hlt : V₁ < V₂) :
    ∃ u ∈ V₂, g u u = 1 ∧ ∀ z ∈ V₁, g u z = 0 := by
  have hnot : ¬ V₂ ≤ V₁ := not_le_of_gt hlt
  obtain ⟨v, hv2, hv1⟩ : ∃ v ∈ V₂, v ∉ V₁ := by
    by_contra hall; push Not at hall; exact hnot hall
  have htop : v ∈ V₁ ⊔ g.orthogonal V₁ := by
    rw [(isCompl_orthogonal_of_hermitian hg V₁).sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp htop with ⟨v₁, hv₁, w, hw_orth, rfl⟩
  have hw2 : w ∈ V₂ := by
    have : v₁ + w - v₁ ∈ V₂ := V₂.sub_mem hv2 (hlt.le hv₁)
    simpa using this
  have hw0 : w ≠ 0 := fun h0 ↦ hv1 (by simpa [h0] using hv₁)
  have hgw_pos : 0 < g w w := hg.self_pos hw0
  let r := (Real.sqrt (g w w))⁻¹
  refine ⟨r • w, V₂.smul_mem r hw2, ?_, fun z hz ↦ ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, r]
    have hsq : Real.sqrt (g w w) ^ 2 = g w w := Real.sq_sqrt (le_of_lt hgw_pos)
    have hne : Real.sqrt (g w w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hgw_pos)
    field_simp [hne]
    exact hsq.symm
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hg.isSymm.eq w z, hw_orth z hz, mul_zero]

/-- On any $J$-invariant subspace $W \subseteq L$ of real dimension $2m$, there exist $m$ vectors
$u_r \in W$ such that $\{\frac{1}{\sqrt{2}} \iota_{1,0}(u_r)\}$ is $g_{\mathbb{C}}$-orthonormal. -/
private lemma exists_orthonormal_tail_in_subspace [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g) :
    ∀ (m : ℕ) (W : Submodule ℝ L), (∀ z ∈ W, J z ∈ W) → Module.finrank ℝ W = 2 * m →
      ∃ u : Fin m → L, (∀ r : Fin m, u r ∈ W) ∧
        ∀ r s : Fin m,
          gComplex g ((Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J (u r))
            (TauCeti.tmulConj L ((Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J (u s))) =
            if r = s then 1 else 0
  | 0, W, _, _ => ⟨Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩
  | m + 1, W, hW, hdim => by
    have hJJ : ∀ z : L, J (J z) = -z := fun z ↦ by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 z
    have hlt : (⊥ : Submodule ℝ L) < W := by
      rw [bot_lt_iff_ne_bot]
      intro hbot; rw [hbot, finrank_bot] at hdim; omega
    obtain ⟨u₀, hu₀W, hu₀_norm, _⟩ := exists_unit_orth_of_lt hg hlt
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
    have hJu₀W : J u₀ ∈ W := hW u₀ hu₀W
    have hJu₀_norm : g (J u₀) (J u₀) = 1 := by rw [hg.apply_J_J, hu₀_norm]
    have hJu₀_ne : J u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hJu₀_norm
    have hu₀_Ju₀ : g u₀ (J u₀) = 0 := hg.apply_J_self hJ2 u₀
    have hJu₀_u₀ : g (J u₀) u₀ = 0 := by rw [hg.isSymm.eq, hu₀_Ju₀]
    let W₀ : Submodule ℝ L := W ⊓ LinearMap.ker (g u₀) ⊓ LinearMap.ker (g (J u₀))
    have hW₀_mem : ∀ z : L, z ∈ W₀ ↔ z ∈ W ∧ g u₀ z = 0 ∧ g (J u₀) z = 0 := fun z ↦ by
      simp [W₀, Submodule.mem_inf, LinearMap.mem_ker, and_assoc]
    have hW₀_inv : ∀ z ∈ W₀, J z ∈ W₀ := by
      intro z hz
      rw [hW₀_mem] at hz ⊢
      refine ⟨hW z hz.1, ?_, ?_⟩
      · rw [← neg_eq_zero, ← hg.apply_J_left hJ2 u₀ z, hz.2.2]
      · rw [hg.apply_J_J, hz.2.1]
    let P : Submodule ℝ L := (ℝ ∙ u₀) ⊔ (ℝ ∙ J u₀)
    have hP_finrank : Module.finrank ℝ P = 2 := by
      have hinf : (ℝ ∙ u₀) ⊓ (ℝ ∙ J u₀) = ⊥ := by
        rw [eq_bot_iff]
        intro z hz
        rcases Submodule.mem_inf.mp hz with ⟨hz1, hz2⟩
        rcases Submodule.mem_span_singleton.mp hz1 with ⟨a, rfl⟩
        rcases Submodule.mem_span_singleton.mp hz2 with ⟨b, hb⟩
        have ha : a = 0 := by
          have h1 := congrArg (g u₀) hb
          simp only [LinearMap.map_smul, hu₀_Ju₀, hu₀_norm, smul_eq_mul, mul_zero,
            mul_one] at h1
          exact h1.symm
        simp [ha]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ u₀) (ℝ ∙ J u₀)
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton hu₀_ne,
        finrank_span_singleton hJu₀_ne] at hsup
      exact hsup
    have hP_le : P ≤ W := sup_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₀W))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hJu₀W))
    have hPW₀_sup : P ⊔ W₀ = W := by
      apply le_antisymm
      · exact sup_le hP_le (inf_le_left.trans inf_le_left)
      · intro z hz
        let p := g u₀ z • u₀ + g (J u₀) z • J u₀
        have hpP : p ∈ P := Submodule.add_mem P
          (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
        have hqW₀ : z - p ∈ W₀ := by
          rw [hW₀_mem]
          refine ⟨W.sub_mem hz (hP_le hpP), ?_, ?_⟩
          · simp [p, hu₀_norm, hu₀_Ju₀]
          · simp [p, hJu₀_u₀, hJu₀_norm]
        have heq : p + (z - p) = z := add_sub_cancel p z
        exact heq ▸ Submodule.add_mem _ (Submodule.mem_sup_left hpP) (Submodule.mem_sup_right hqW₀)
    have hPW₀_inf : P ⊓ W₀ = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rcases Submodule.mem_inf.mp hz with ⟨hzP, hzW₀⟩
      rw [hW₀_mem] at hzW₀
      rcases Submodule.mem_sup.mp hzP with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv₁ with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv₂ with ⟨b, rfl⟩
      have ha : a = 0 := by
        have h1 := hzW₀.2.1
        simp only [map_add, map_smul, smul_eq_mul, hu₀_norm, hu₀_Ju₀, mul_one, mul_zero,
          add_zero] at h1
        exact h1
      have hb : b = 0 := by
        have h2 := hzW₀.2.2
        simp only [map_add, map_smul, smul_eq_mul, hJu₀_u₀, hJu₀_norm, mul_zero, mul_one,
          zero_add] at h2
        exact h2
      simp [ha, hb]
    have hW₀_dim : Module.finrank ℝ W₀ = 2 * m := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq P W₀
      rw [hPW₀_sup, hPW₀_inf, finrank_bot, hP_finrank, hdim] at hsup
      omega
    obtain ⟨u', hu'W₀, hu'orth⟩ := exists_orthonormal_tail_in_subspace hJ2 hg m W₀ hW₀_inv hW₀_dim
    refine ⟨Fin.cons u₀ u', fun r ↦ ?_, fun r s ↦ ?_⟩
    · refine Fin.cases hu₀W (fun j ↦ ((hW₀_mem (u' j)).mp (hu'W₀ j)).1) r
    · have hpair : ∀ a b : L,
          gComplex g ((Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J a)
            (TauCeti.tmulConj L ((Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J b)) =
          (g a b : ℂ) - Complex.I * (g (J a) b : ℂ) := fun a b ↦ by
        rw [map_smul, LinearMap.smul_apply, map_smulₛₗ (TauCeti.tmulConj L), map_inv₀,
          Complex.conj_ofReal, tmulConj_iotaOneZero, map_smul, smul_eq_mul, smul_eq_mul,
          gComplex_iotaOneZero_iotaZeroOne hJ2 hg]
        have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
          exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
        field_simp [hne]
        linear_combination -((g a b : ℂ) - Complex.I * (g (J a) b : ℂ)) * hsq
      refine Fin.cases ?_ (fun i ↦ ?_) r
      · refine Fin.cases ?_ (fun j ↦ ?_) s
        · simp only [Fin.cons_zero, ↓reduceIte, hpair, hu₀_norm, hJu₀_u₀,
            Complex.ofReal_one, Complex.ofReal_zero, mul_zero, sub_zero]
        · have hj := (hW₀_mem (u' j)).mp (hu'W₀ j)
          simp only [Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte, hpair,
            hj.2.1, hj.2.2, Complex.ofReal_zero, mul_zero, sub_zero]
      · refine Fin.cases ?_ (fun j ↦ ?_) s
        · have hi := (hW₀_mem (u' i)).mp (hu'W₀ i)
          have h1 : g (u' i) u₀ = 0 := by rw [hg.isSymm.eq, hi.2.1]
          have h2 : g (J (u' i)) u₀ = 0 := by
            rw [hg.apply_J_left hJ2, hg.isSymm.eq, hi.2.2, neg_zero]
          simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte, hpair,
            h1, h2, Complex.ofReal_zero, mul_zero, sub_zero]
        · simpa only [Fin.cons_succ, Fin.succ_inj] using hu'orth i j

/-- **Existence of an admissible frame**: given any orthonormal pair $(x, y)$ in
$\mathfrak{a} \cap \mathfrak{a}_J^\perp$, $(L, J, g)$ admits an admissible unitary frame `e`
relative to $(x, y)$. -/
theorem exists_isAdmissibleFrame [FiniteDimensional ℝ L] {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {𝔞 : LieIdeal ℝ L} (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hdim : 2 * n = Module.finrank ℝ L) (hn : 2 ≤ n)
    {x y : L} (hx_mem : x ∈ 𝔞) (hy_mem : y ∈ 𝔞)
    (hx_orth : ∀ z ∈ idealAJ J 𝔞, g x z = 0) (hy_orth : ∀ z ∈ idealAJ J 𝔞, g y z = 0)
    (hx_norm : g x x = 1) (hy_norm : g y y = 1) (hxy_orth : g x y = 0) :
    ∃ e : Fin n → ℂ ⊗[ℝ] L, IsAdmissibleFrame J g 𝔞 hn e x y := by
  have hdimAJ : Module.finrank ℝ (idealAJ J 𝔞) = 2 * (n - 2) := by
    have h4 := finrank_idealAJ_add_four hJ2 hcodim hJ𝔞
    omega
  obtain ⟨u, hu_mem, hu_orth⟩ := exists_orthonormal_tail_in_subspace hJ2 hg (n - 2)
    (idealAJ J 𝔞) (fun _ hz ↦ apply_J_mem_idealAJ hJ2 hz) hdimAJ
  let δ := paramDelta J g x y
  let δ' := paramDeltaPrime J g x y
  have hbounds := abs_paramDelta_lt_one hJ2 hg hx_mem hy_mem hy_orth hx_norm hy_norm
  have hδ'_pos : 0 < δ' := hbounds.2.2.2.1
  have hδ'_ne : (δ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδ'_pos)
  have hδ'_sq : δ' ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt (le_of_lt hbounds.1)
  let e₀ : ℂ ⊗[ℝ] L := (Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J x
  let Y : ℂ ⊗[ℝ] L := (Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J y
  let e₁ : ℂ ⊗[ℝ] L := (δ' : ℂ)⁻¹ • (Y - (Complex.I * (δ : ℂ)) • e₀)
  let e : Fin n → ℂ ⊗[ℝ] L := fun k ↦
    if hk0 : k.1 = 0 then e₀
    else if hk1 : k.1 = 1 then e₁
    else (Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J (u ⟨k.1 - 2, by omega⟩)
  have he_head0 : e (headIdx hn 0) = e₀ := by simp [e, headIdx]
  have he_head1 : e (headIdx hn 1) = e₁ := by simp [e, headIdx]
  have he_tail : ∀ r : Fin (n - 2),
      e (tailIdx hn r) = (Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J (u r) := fun r ↦ by
    have h1 : r.1 + 2 ≠ 1 := by omega
    simp [e, tailIdx, h1]
  have hpair : ∀ a b : L,
      gComplex g ((Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J a)
        (TauCeti.tmulConj L ((Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J b)) =
      (g a b : ℂ) - Complex.I * (g (J a) b : ℂ) := fun a b ↦ by
    rw [map_smul, LinearMap.smul_apply, map_smulₛₗ (TauCeti.tmulConj L), map_inv₀,
      Complex.conj_ofReal, tmulConj_iotaOneZero, map_smul, smul_eq_mul, smul_eq_mul,
      gComplex_iotaOneZero_iotaZeroOne hJ2 hg]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    field_simp [hne]
    linear_combination -((g a b : ℂ) - Complex.I * (g (J a) b : ℂ)) * hsq
  have he₀e₀ : gComplex g e₀ (TauCeti.tmulConj L e₀) = 1 := by
    rw [hpair x x, hx_norm, hg.isSymm.eq (J x) x, hg.apply_J_self hJ2 x]
    simp
  have hYY : gComplex g Y (TauCeti.tmulConj L Y) = 1 := by
    rw [hpair y y, hy_norm, hg.isSymm.eq (J y) y, hg.apply_J_self hJ2 y]
    simp
  have he₀Y : gComplex g e₀ (TauCeti.tmulConj L Y) = -Complex.I * (δ : ℂ) := by
    rw [hpair x y, hxy_orth]; simp [δ, paramDelta]
  have hYe₀ : gComplex g Y (TauCeti.tmulConj L e₀) = Complex.I * (δ : ℂ) := by
    rw [hpair y x, hg.isSymm.eq y x, hxy_orth, hg.apply_J_left hJ2 y x, hg.isSymm.eq y (J x)]
    simp [δ, paramDelta]
  have hconj_e1 : TauCeti.tmulConj L e₁ =
      (δ' : ℂ)⁻¹ • (TauCeti.tmulConj L Y - (-Complex.I * (δ : ℂ)) • TauCeti.tmulConj L e₀) := by
    simp only [e₁, map_smulₛₗ, map_sub, map_inv₀, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have he₀e₁ : gComplex g e₀ (TauCeti.tmulConj L e₁) = 0 := by
    rw [hconj_e1, map_smul (gComplex g e₀), map_sub (gComplex g e₀), map_smul (gComplex g e₀),
      he₀Y, he₀e₀]
    simp only [smul_eq_mul]
    ring
  have he₁e₀ : gComplex g e₁ (TauCeti.tmulConj L e₀) = 0 := by
    simp only [e₁, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      hYe₀, he₀e₀]
    ring
  have he₁e₁ : gComplex g e₁ (TauCeti.tmulConj L e₁) = 1 := by
    rw [hconj_e1]
    simp only [e₁, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      hYY, hYe₀, he₀Y, he₀e₀]
    have hsqC : (δ' : ℂ) ^ 2 = 1 - (δ : ℂ) ^ 2 := by exact_mod_cast hδ'_sq
    field_simp [hδ'_ne]
    linear_combination -hsqC + (δ : ℂ) ^ 2 * Complex.I_mul_I
  have he₀_tail : ∀ r : Fin (n - 2),
      gComplex g e₀ (TauCeti.tmulConj L (e (tailIdx hn r))) = 0 ∧
        gComplex g (e (tailIdx hn r)) (TauCeti.tmulConj L e₀) = 0 := fun r ↦ by
    rw [he_tail r]
    have hur := hu_mem r
    have hJur := apply_J_mem_idealAJ hJ2 hur
    have h1 : g x (u r) = 0 := hx_orth _ hur
    have h2 : g (J x) (u r) = 0 := by rw [hg.apply_J_left hJ2, hx_orth _ hJur, neg_zero]
    have h3 : g (u r) x = 0 := by rw [hg.isSymm.eq, h1]
    have h4 : g (J (u r)) x = 0 := by rw [hg.isSymm.eq, hx_orth _ hJur]
    refine ⟨?_, ?_⟩
    · dsimp only [e₀]; rw [hpair, h1, h2]; simp
    · dsimp only [e₀]; rw [hpair, h3, h4]; simp
  have hY_tail : ∀ r : Fin (n - 2),
      gComplex g Y (TauCeti.tmulConj L (e (tailIdx hn r))) = 0 ∧
        gComplex g (e (tailIdx hn r)) (TauCeti.tmulConj L Y) = 0 := fun r ↦ by
    rw [he_tail r]
    have hur := hu_mem r
    have hJur := apply_J_mem_idealAJ hJ2 hur
    have h1 : g y (u r) = 0 := hy_orth _ hur
    have h2 : g (J y) (u r) = 0 := by rw [hg.apply_J_left hJ2, hy_orth _ hJur, neg_zero]
    have h3 : g (u r) y = 0 := by rw [hg.isSymm.eq, h1]
    have h4 : g (J (u r)) y = 0 := by rw [hg.isSymm.eq, hy_orth _ hJur]
    refine ⟨?_, ?_⟩
    · dsimp only [Y]; rw [hpair, h1, h2]; simp
    · dsimp only [Y]; rw [hpair, h3, h4]; simp
  have he₁_tail : ∀ r : Fin (n - 2),
      gComplex g e₁ (TauCeti.tmulConj L (e (tailIdx hn r))) = 0 ∧
        gComplex g (e (tailIdx hn r)) (TauCeti.tmulConj L e₁) = 0 := fun r ↦ by
    refine ⟨?_, ?_⟩
    · simp only [e₁, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
        (hY_tail r).1, (he₀_tail r).1, mul_zero, sub_zero]
    · rw [hconj_e1, map_smul (gComplex g (e (tailIdx hn r))),
        map_sub (gComplex g (e (tailIdx hn r))), map_smul (gComplex g (e (tailIdx hn r))),
        (hY_tail r).2, (he₀_tail r).2]
      simp
  have hmem : ∀ k : Fin n, e k ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := fun k ↦ by
    rcases eq_headIdx_or_tailIdx hn k with ⟨α, rfl⟩ | ⟨r, rfl⟩
    · fin_cases α
      · change e (headIdx hn 0) ∈ _
        rw [he_head0]
        exact Submodule.smul_mem _ _ (iotaOneZero_mem_eigenspace hJ2 x)
      · change e (headIdx hn 1) ∈ _
        rw [he_head1]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.smul_mem _ _ (iotaOneZero_mem_eigenspace hJ2 y))
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (iotaOneZero_mem_eigenspace hJ2 x))))
    · rw [he_tail r]
      exact Submodule.smul_mem _ _ (iotaOneZero_mem_eigenspace hJ2 (u r))
  have horth : ∀ i j : Fin n,
      gComplex g (e i) (TauCeti.tmulConj L (e j)) = if i = j then 1 else 0 := fun i j ↦ by
    rcases eq_headIdx_or_tailIdx hn i with ⟨α, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases eq_headIdx_or_tailIdx hn j with ⟨β, rfl⟩ | ⟨s, rfl⟩
    · fin_cases α <;> fin_cases β <;>
        simp [he_head0, he_head1, he₀e₀, he₀e₁, he₁e₀, he₁e₁, headIdx_inj hn]
    · fin_cases α
      · simp [he_head0, (he₀_tail s).1, headIdx_ne_tailIdx hn]
      · simp [he_head1, (he₁_tail s).1, headIdx_ne_tailIdx hn]
    · fin_cases β
      · simp [he_head0, (he₀_tail r).2, tailIdx_ne_headIdx hn]
      · simp [he_head1, (he₁_tail r).2, tailIdx_ne_headIdx hn]
    · simp only [tailIdx_inj hn, he_tail r, he_tail s, hu_orth r s]
  have he_unit : IsUnitaryFrame J g e := isUnitaryFrame_of_orthonormal hJ2 hdim hmem horth
  refine ⟨e, he_unit, hx_mem, hy_mem, hx_orth, hy_orth, hx_norm, hy_norm, hxy_orth,
    fun r ↦ ?_, he_head0, ?_⟩
  · rw [he_tail r]
    have hsmul : ((Real.sqrt 2 : ℂ)⁻¹ : ℂ) • iotaOneZero J (u r) =
        ((Real.sqrt 2)⁻¹ : ℝ) • iotaOneZero J (u r) := by
      rw [← Complex.ofReal_inv, Complex.coe_smul]
      rfl
    rw [hsmul, ← map_smul (iotaOneZero J), realPart_iotaOneZero]
    exact (idealAJ J 𝔞).smul_mem _ (hu_mem r)
  · rw [he_head0, he_head1]
    change Y = (Complex.I * (δ : ℂ)) • e₀ + (δ' : ℂ) • e₁
    simp only [e₁, smul_smul, mul_inv_cancel₀ hδ'_ne, one_smul]
    abel

/-- Helper: if `u ∈ idealAJ J 𝔞` and `z ∈ eigenspace (-I)`, then `⁅z, iotaOneZero J u⁆` lies in
`eigenspace I`. -/
private lemma lie_zeroOne_iotaOneZero_mem_oneZero [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    {z : ℂ ⊗[ℝ] L} (hz : z ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    {u : L} (hu : u ∈ idealAJ J 𝔞) :
    ⁅z, iotaOneZero J u⁆ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := by
  have hint := (isComplexLieStructure_iff_integrability J).mp hJ
  have hu_mem : u ∈ 𝔞 ∧ J u ∈ 𝔞 := (mem_idealAJ_iff hJ.1 𝔞).mp hu
  have hreal : ∀ w ∈ 𝔞,
      ⁅iotaZeroOne J w, iotaOneZero J u⁆ = Complex.I • iotaOneZero J ⁅J w, u⁆ := by
    intro w hw
    have hwu : ⁅w, u⁆ = 0 := lie_eq_zero_of_mem_abelian hw hu_mem.1
    have hwJu : ⁅w, J u⁆ = 0 := lie_eq_zero_of_mem_abelian hw hu_mem.2
    have hN := hint.2 w u
    rw [hwu, hwJu, map_zero, zero_sub, add_zero] at hN
    have hJJ : ⁅J w, J u⁆ = J ⁅J w, u⁆ := sub_eq_zero.mp (by
      have : -(⁅J w, J u⁆ - J ⁅J w, u⁆) = 0 := by abel_nf at hN ⊢; exact hN
      exact neg_eq_zero.mp this)
    rw [iotaZeroOne_apply, iotaOneZero_apply, iotaOneZero_apply]
    simp only [add_lie, lie_sub, smul_sub, LieAlgebra.ExtendScalars.bracket_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, one_mul, mul_one, Complex.I_mul_I,
      hwu, hwJu, hJJ, TensorProduct.tmul_zero, TensorProduct.neg_tmul]
    abel
  have hz_conj : TauCeti.tmulConj L z ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I :=
    mem_eigenspace_neg_I_iff_tmulConj_mem.mp hz
  let v := TauCeti.realPart L (TauCeti.tmulConj L z)
  have hzv : z = iotaZeroOne J v := by
    have h1 := eq_iotaOneZero_realPart hJ.1 hz_conj
    have h2 := congrArg (TauCeti.tmulConj L) h1
    rw [tmulConj_iotaOneZero, TauCeti.tmulConj_tmulConj] at h2
    exact h2.symm
  have htop : v ∈ 𝔞.toSubmodule ⊔ Submodule.map J 𝔞.toSubmodule := by
    rw [sup_map_J_eq_top hJ.1 hcodim hJ𝔞]; trivial
  rcases Submodule.mem_sup.mp htop with ⟨w₁, hw₁, v', hv', hv_eq⟩
  rcases Submodule.mem_map.mp hv' with ⟨w₂, hw₂, rfl⟩
  rw [hzv, ← hv_eq, map_add, iotaZeroOne_apply_J hJ.1, add_lie, smul_lie,
    hreal w₁ hw₁, hreal w₂ hw₂]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (iotaOneZero_mem_eigenspace hJ.1 ⁅J w₁, u⁆))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (iotaOneZero_mem_eigenspace hJ.1 ⁅J w₂, u⁆)))

/-- Helper: when the tail of a frame `e` has real parts in `idealAJ J 𝔞`, every complexified
vector whose real and imaginary parts lie in `idealAJ J 𝔞` is annihilated by the head coframes
and conjugate coframes. -/
private lemma head_coframes_eq_zero_of_parts_mem_idealAJ [FiniteDimensional ℝ L] {n : ℕ}
    (hn : 2 ≤ n) {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {𝔞 : LieIdeal ℝ L} (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e)
    (htail : ∀ r : Fin (n - 2), TauCeti.realPart L (e (tailIdx hn r)) ∈ idealAJ J 𝔞)
    {w : ℂ ⊗[ℝ] L} (hre : TauCeti.realPart L w ∈ idealAJ J 𝔞)
    (him : TauCeti.imaginaryPart L w ∈ idealAJ J 𝔞) (α : Fin 2) :
    coframe hJ2 he (headIdx hn α) w = 0 ∧ conjCoframe hJ2 he (headIdx hn α) w = 0 := by
  have hdim : 2 * n = Module.finrank ℝ L := he.two_mul_eq_finrank hJ2
  have hdimAJ : Module.finrank ℝ (idealAJ J 𝔞) = 2 * (n - 2) := by
    have h4 := finrank_idealAJ_add_four hJ2 hcodim hJ𝔞
    omega
  let W10 : Submodule ℂ (ℂ ⊗[ℝ] L) :=
    { carrier := {z ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I |
        TauCeti.realPart L z ∈ idealAJ J 𝔞}
      add_mem' := fun {a b} ha hb ↦ ⟨Submodule.add_mem _ ha.1 hb.1, by
        rw [map_add]; exact Submodule.add_mem _ ha.2 hb.2⟩
      zero_mem' := ⟨Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _⟩
      smul_mem' := fun c z hz ↦ ⟨Submodule.smul_mem _ c hz.1, by
        have h1 : z = iotaOneZero J (TauCeti.realPart L z) :=
          (eq_iotaOneZero_realPart hJ2 hz.1).symm
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        have hcz : c • z = iotaOneZero J (c.re • TauCeti.realPart L z +
            c.im • J (TauCeti.realPart L z)) := by
          rw [map_add, map_smul, map_smul, iotaOneZero_apply_J hJ2, ← h1]
          conv_lhs => rw [hc]
          rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
          rfl
        rw [hcz, realPart_iotaOneZero]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hz.2)
          (Submodule.smul_mem _ _ (apply_J_mem_idealAJ hJ2 hz.2))⟩ }
  let fR : idealAJ J 𝔞 ≃ₗ[ℝ] W10.restrictScalars ℝ :=
    { toFun := fun u ↦ ⟨iotaOneZero J u.1,
        iotaOneZero_mem_eigenspace hJ2 u.1, by simp [u.2]⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (iotaOneZero J) u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext (map_smul (iotaOneZero J) r u.1)
      invFun := fun z ↦ ⟨TauCeti.realPart L z.1, z.2.2⟩
      left_inv := fun u ↦ Subtype.ext (realPart_iotaOneZero J u.1)
      right_inv := fun z ↦ Subtype.ext (eq_iotaOneZero_realPart hJ2 z.2.1) }
  have hfinW10 : Module.finrank ℂ W10 = n - 2 := by
    have hR : Module.finrank ℝ (idealAJ J 𝔞) = Module.finrank ℝ W10 := fR.finrank_eq
    have hC : 2 * Module.finrank ℂ W10 = Module.finrank ℝ W10 := by
      rw [← Complex.finrank_real_complex, Module.finrank_mul_finrank ℝ ℂ W10]
    omega
  let et : Fin (n - 2) → ℂ ⊗[ℝ] L := fun r ↦ e (tailIdx hn r)
  have het_li : LinearIndependent ℂ et := he.linearIndependent.comp _ (tailIdx_injective hn)
  have het_le : Submodule.span ℂ (Set.range et) ≤ W10 := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact ⟨he.mem_oneZero (tailIdx hn r), htail r⟩
  have het_eq : Submodule.span ℂ (Set.range et) = W10 :=
    Submodule.eq_of_le_of_finrank_eq het_le
      ((finrank_span_eq_card het_li).trans (by rw [Fintype.card_fin, hfinW10]))
  have hvanish_10 : ∀ u ∈ idealAJ J 𝔞,
      coframe hJ2 he (headIdx hn α) (iotaOneZero J u) = 0 ∧
        conjCoframe hJ2 he (headIdx hn α) (iotaOneZero J u) = 0 := by
    intro u hu
    have hmem : iotaOneZero J u ∈ Submodule.span ℂ (Set.range et) := by
      rw [het_eq]; exact ⟨iotaOneZero_mem_eigenspace hJ2 u, by simp [hu]⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    rw [← hc, map_sum, map_sum]
    exact ⟨Finset.sum_eq_zero fun r _ ↦ by
        simp [et, coframe_apply_frame, headIdx_ne_tailIdx hn],
      Finset.sum_eq_zero fun r _ ↦ by simp [et, conjCoframe_apply_frame]⟩
  have hvanish_01 : ∀ u ∈ idealAJ J 𝔞,
      coframe hJ2 he (headIdx hn α) (iotaZeroOne J u) = 0 ∧
        conjCoframe hJ2 he (headIdx hn α) (iotaZeroOne J u) = 0 := by
    intro u hu
    have hmem : iotaOneZero J u ∈ Submodule.span ℂ (Set.range et) := by
      rw [het_eq]; exact ⟨iotaOneZero_mem_eigenspace hJ2 u, by simp [hu]⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    have hconj := congrArg (TauCeti.tmulConj L) hc
    rw [tmulConj_iotaOneZero, map_sum] at hconj
    rw [← hconj, map_sum, map_sum]
    exact ⟨Finset.sum_eq_zero fun r _ ↦ by
        simp [et, map_smulₛₗ, coframe_apply_conjFrame],
      Finset.sum_eq_zero fun r _ ↦ by
        simp [et, map_smulₛₗ, conjCoframe_apply_conjFrame, headIdx_ne_tailIdx hn]⟩
  have hvanish_tmul : ∀ u ∈ idealAJ J 𝔞,
      coframe hJ2 he (headIdx hn α) ((1 : ℂ) ⊗ₜ[ℝ] u) = 0 ∧
        conjCoframe hJ2 he (headIdx hn α) ((1 : ℂ) ⊗ₜ[ℝ] u) = 0 := fun u hu ↦ by
    rw [one_tmul_eq_half_iotaOneZero_add_iotaZeroOne J u]
    exact ⟨by rw [map_add, map_smul, map_smul, (hvanish_10 u hu).1, (hvanish_01 u hu).1]; simp,
      by rw [map_add, map_smul, map_smul, (hvanish_10 u hu).2, (hvanish_01 u hu).2]; simp⟩
  have hw_eq : w = (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart L w +
      Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.imaginaryPart L w) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart L w).symm
  rw [hw_eq]
  simp [(hvanish_tmul _ hre).1, (hvanish_tmul _ hre).2,
    (hvanish_tmul _ him).1, (hvanish_tmul _ him).2]

/-- Vanishing of $C^k_{rs} = 0$ ($r, s \geq 3$) for any frame whose tail vectors have real parts
in $\mathfrak{a}_J$. -/
theorem structC_tail_tail_eq_zero_of_tail {n : ℕ} (hn : 2 ≤ n) {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e)
    (htail : ∀ r : Fin (n - 2), TauCeti.realPart L (e (tailIdx hn r)) ∈ idealAJ J 𝔞)
    (k : Fin n) (r s : Fin (n - 2)) :
    structC hJ2 he k (tailIdx hn r) (tailIdx hn s) = 0 := by
  have her : e (tailIdx hn r) = iotaOneZero J (TauCeti.realPart L (e (tailIdx hn r))) :=
    (eq_iotaOneZero_realPart hJ2 (he.mem_oneZero _)).symm
  have hes : e (tailIdx hn s) = iotaOneZero J (TauCeti.realPart L (e (tailIdx hn s))) :=
    (eq_iotaOneZero_realPart hJ2 (he.mem_oneZero _)).symm
  have hr_mem := (mem_idealAJ_iff hJ2 𝔞).mp (htail r)
  have hs_mem := (mem_idealAJ_iff hJ2 𝔞).mp (htail s)
  have hlie : ⁅e (tailIdx hn r), e (tailIdx hn s)⁆ = 0 := by
    rw [her, hes, iotaOneZero_apply, iotaOneZero_apply]
    simp [sub_lie, lie_sub, LieAlgebra.ExtendScalars.bracket_tmul,
      lie_eq_zero_of_mem_abelian hr_mem.1 hs_mem.1,
      lie_eq_zero_of_mem_abelian hr_mem.1 hs_mem.2,
      lie_eq_zero_of_mem_abelian hr_mem.2 hs_mem.1,
      lie_eq_zero_of_mem_abelian hr_mem.2 hs_mem.2]
  rw [structC_def, hlie, map_zero]

/-- Vanishing of $D^j_{mr} = 0$ ($r \geq 3$) for any frame whose tail vectors have real parts in
$\mathfrak{a}_J$. -/
theorem structD_tail_eq_zero_of_tail [FiniteDimensional ℝ L] {n : ℕ} (hn : 2 ≤ n)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e)
    (htail : ∀ r : Fin (n - 2), TauCeti.realPart L (e (tailIdx hn r)) ∈ idealAJ J 𝔞)
    (j m : Fin n) (r : Fin (n - 2)) :
    structD hJ.1 he j m (tailIdx hn r) = 0 := by
  have her : e (tailIdx hn r) = iotaOneZero J (TauCeti.realPart L (e (tailIdx hn r))) :=
    (eq_iotaOneZero_realPart hJ.1 (he.mem_oneZero _)).symm
  have hj01 : TauCeti.tmulConj L (e j) ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) :=
    mem_eigenspace_neg_I_iff_tmulConj_mem.mpr
      (by rw [TauCeti.tmulConj_tmulConj]; exact he.mem_oneZero j)
  have hmem10 : ⁅TauCeti.tmulConj L (e j), e (tailIdx hn r)⁆ ∈
      Module.End.eigenspace (J.baseChange ℂ) Complex.I := by
    rw [her]
    exact lie_zeroOne_iotaOneZero_mem_oneZero hJ hcodim hJ𝔞 hj01 (htail r)
  rw [structD_def, ← sum_coframe_of_mem_oneZero hJ.1 he hmem10, map_sum]
  exact Finset.sum_eq_zero fun x _ ↦ by simp [conjCoframe_apply_frame]

/-- Vanishing of $C^\alpha_{\beta r} = 0$ ($\alpha, \beta \in \{1, 2\}$, $r \geq 3$) for any frame
whose tail vectors have real parts in $\mathfrak{a}_J$. -/
theorem structC_head_head_tail_eq_zero_of_tail [FiniteDimensional ℝ L] {n : ℕ} (hn : 2 ≤ n)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e)
    (htail : ∀ r : Fin (n - 2), TauCeti.realPart L (e (tailIdx hn r)) ∈ idealAJ J 𝔞)
    (α β : Fin 2) (r : Fin (n - 2)) :
    structC hJ.1 he (headIdx hn α) (headIdx hn β) (tailIdx hn r) = 0 := by
  have her : e (tailIdx hn r) = iotaOneZero J (TauCeti.realPart L (e (tailIdx hn r))) :=
    (eq_iotaOneZero_realPart hJ.1 (he.mem_oneZero _)).symm
  have him_r : TauCeti.imaginaryPart L (e (tailIdx hn r)) ∈ idealAJ J 𝔞 := by
    rw [her, imaginaryPart_iotaOneZero]
    exact (idealAJ J 𝔞).neg_mem (apply_J_mem_idealAJ hJ.1 (htail r))
  have hre_lie : TauCeti.realPart L ⁅e (headIdx hn β), e (tailIdx hn r)⁆ ∈ idealAJ J 𝔞 := by
    rw [LieAlgebra.realPart_lie]
    exact (idealAJ J 𝔞).sub_mem
      (lie_mem_idealAJ hJ hcodim hJ𝔞 _ (htail r))
      (lie_mem_idealAJ hJ hcodim hJ𝔞 _ him_r)
  have him_lie : TauCeti.imaginaryPart L ⁅e (headIdx hn β), e (tailIdx hn r)⁆ ∈ idealAJ J 𝔞 := by
    rw [LieAlgebra.imaginaryPart_lie]
    exact (idealAJ J 𝔞).add_mem
      (lie_mem_idealAJ hJ hcodim hJ𝔞 _ him_r)
      (lie_mem_idealAJ hJ hcodim hJ𝔞 _ (htail r))
  exact (head_coframes_eq_zero_of_parts_mem_idealAJ hn hJ.1 hcodim hJ𝔞 he htail hre_lie him_lie α).1

/-- Vanishing of $D^r_{\alpha\beta} = 0$ ($\alpha, \beta \in \{1, 2\}$, $r \geq 3$) for any frame
whose tail vectors have real parts in $\mathfrak{a}_J$. -/
theorem structD_tail_head_head_eq_zero_of_tail [FiniteDimensional ℝ L] {n : ℕ} (hn : 2 ≤ n)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e)
    (htail : ∀ r : Fin (n - 2), TauCeti.realPart L (e (tailIdx hn r)) ∈ idealAJ J 𝔞)
    (r : Fin (n - 2)) (α β : Fin 2) :
    structD hJ.1 he (tailIdx hn r) (headIdx hn α) (headIdx hn β) = 0 := by
  have her : e (tailIdx hn r) = iotaOneZero J (TauCeti.realPart L (e (tailIdx hn r))) :=
    (eq_iotaOneZero_realPart hJ.1 (he.mem_oneZero _)).symm
  have hconj_r : TauCeti.tmulConj L (e (tailIdx hn r)) =
      iotaZeroOne J (TauCeti.realPart L (e (tailIdx hn r))) := by
    conv_lhs => rw [her]
    rw [tmulConj_iotaOneZero]
  have hre_c : TauCeti.realPart L (TauCeti.tmulConj L (e (tailIdx hn r))) ∈ idealAJ J 𝔞 := by
    rw [hconj_r, iotaZeroOne_apply]; simp [htail r]
  have him_c : TauCeti.imaginaryPart L (TauCeti.tmulConj L (e (tailIdx hn r))) ∈ idealAJ J 𝔞 := by
    rw [hconj_r, iotaZeroOne_apply]; simp [apply_J_mem_idealAJ hJ.1 (htail r)]
  have hre_lie :
      TauCeti.realPart L ⁅TauCeti.tmulConj L (e (tailIdx hn r)), e (headIdx hn β)⁆ ∈
        idealAJ J 𝔞 := by
    rw [LieAlgebra.realPart_lie, ← lie_skew _ (TauCeti.realPart L (e (headIdx hn β))),
      ← lie_skew _ (TauCeti.imaginaryPart L (e (headIdx hn β)))]
    exact (idealAJ J 𝔞).sub_mem
      ((idealAJ J 𝔞).neg_mem (lie_mem_idealAJ hJ hcodim hJ𝔞 _ hre_c))
      ((idealAJ J 𝔞).neg_mem (lie_mem_idealAJ hJ hcodim hJ𝔞 _ him_c))
  have him_lie :
      TauCeti.imaginaryPart L ⁅TauCeti.tmulConj L (e (tailIdx hn r)), e (headIdx hn β)⁆ ∈
        idealAJ J 𝔞 := by
    rw [LieAlgebra.imaginaryPart_lie, ← lie_skew _ (TauCeti.imaginaryPart L (e (headIdx hn β))),
      ← lie_skew _ (TauCeti.realPart L (e (headIdx hn β)))]
    exact (idealAJ J 𝔞).add_mem
      ((idealAJ J 𝔞).neg_mem (lie_mem_idealAJ hJ hcodim hJ𝔞 _ hre_c))
      ((idealAJ J 𝔞).neg_mem (lie_mem_idealAJ hJ hcodim hJ𝔞 _ him_c))
  exact (head_coframes_eq_zero_of_parts_mem_idealAJ hn hJ.1 hcodim hJ𝔞 he htail hre_lie him_lie α).2

namespace IsAdmissibleFrame

variable {n : ℕ} {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} {𝔞 : LieIdeal ℝ L}
  {hn : 2 ≤ n} {e : Fin n → ℂ ⊗[ℝ] L} {x y : L}

/-- Under an admissible frame, the real parts and $-J$-parts of the tail vectors span
$\mathfrak{a}_J$, and $\mathfrak{a} = \mathfrak{a}_J + \mathrm{span}_{\mathbb{R}}\{x, y\}$. -/
theorem ideal_eq_sup_span [FiniteDimensional ℝ L] (hJ2 : J ∘ₗ J = -LinearMap.id)
    (hg : IsHermitianMetric J g) (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) :
    𝔞.toSubmodule = idealAJ J 𝔞 ⊔ Submodule.span ℝ {x, y} := by
  have hle : idealAJ J 𝔞 ⊔ Submodule.span ℝ {x, y} ≤ 𝔞.toSubmodule := by
    refine sup_le (idealAJ_le J 𝔞) ?_
    rw [Submodule.span_le]
    rintro z (rfl | rfl)
    · exact hadm.x_mem
    · exact hadm.y_mem
  have hx_ne : x ≠ 0 := fun h0 ↦ by have := hadm.x_norm; simp [h0] at this
  have hy_ne : y ≠ 0 := fun h0 ↦ by have := hadm.y_norm; simp [h0] at this
  have hspan_xy : Submodule.span ℝ {x, y} = (ℝ ∙ x) ⊔ (ℝ ∙ y) := by
    rw [Set.pair_comm, ← Set.singleton_union, Submodule.span_union, sup_comm]
  have hxy_inf : (ℝ ∙ x) ⊓ (ℝ ∙ y) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rcases Submodule.mem_inf.mp hz with ⟨hzx, hzy⟩
    rcases Submodule.mem_span_singleton.mp hzx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hzy with ⟨b, hb⟩
    have ha : a = 0 := by
      have h1 := congrArg (g x) hb
      simp only [LinearMap.map_smul, hadm.xy_orth, hadm.x_norm, smul_eq_mul, mul_zero,
        mul_one] at h1
      exact h1.symm
    simp [ha]
  have hdim_xy : Module.finrank ℝ (Submodule.span ℝ {x, y}) = 2 := by
    rw [hspan_xy]
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ x) (ℝ ∙ y)
    rw [hxy_inf, finrank_bot, add_zero, finrank_span_singleton hx_ne,
      finrank_span_singleton hy_ne] at hs
    exact hs
  have hAJ_inf : idealAJ J 𝔞 ⊓ Submodule.span ℝ {x, y} = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rcases Submodule.mem_inf.mp hz with ⟨hzAJ, hzxy⟩
    rw [hspan_xy] at hzxy
    rcases Submodule.mem_sup.mp hzxy with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv₁ with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv₂ with ⟨b, rfl⟩
    have ha : a = 0 := by
      have h1 := hadm.x_orth _ hzAJ
      simp only [map_add, map_smul, smul_eq_mul, hadm.x_norm, hadm.xy_orth, mul_one, mul_zero,
        add_zero] at h1
      exact h1
    have hb : b = 0 := by
      have h2 := hadm.y_orth _ hzAJ
      have hyx : g y x = 0 := by rw [hg.isSymm.eq, hadm.xy_orth]
      simp only [map_add, map_smul, smul_eq_mul, hyx, hadm.y_norm, mul_zero, mul_one,
        zero_add] at h2
      exact h2
    simp [ha, hb]
  have hdim_sup : Module.finrank ℝ ↥(idealAJ J 𝔞 ⊔ Submodule.span ℝ {x, y}) =
      Module.finrank ℝ 𝔞.toSubmodule := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (idealAJ J 𝔞) (Submodule.span ℝ {x, y})
    rw [hAJ_inf, finrank_bot, add_zero, hdim_xy] at hs
    exact hs.trans (finrank_idealAJ_add_two hJ2 hcodim hJ𝔞)
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim_sup).symm

/-- Vanishing of $C^k_{rs} = 0$ ($r, s \geq 3$) for an admissible frame. -/
theorem structC_tail_tail_eq_zero (hJ2 : J ∘ₗ J = -LinearMap.id) [IsLieAbelian 𝔞]
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) (k : Fin n) (r s : Fin (n - 2)) :
    structC hJ2 hadm.isFrame k (tailIdx hn r) (tailIdx hn s) = 0 :=
  structC_tail_tail_eq_zero_of_tail hn hJ2 hadm.isFrame hadm.tail_realPart_mem k r s

/-- Vanishing of $D^j_{mr} = 0$ ($r \geq 3$) for an admissible frame. -/
theorem structD_tail_eq_zero [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) (j m : Fin n) (r : Fin (n - 2)) :
    structD hJ.1 hadm.isFrame j m (tailIdx hn r) = 0 :=
  structD_tail_eq_zero_of_tail hn hJ hcodim hJ𝔞 hadm.isFrame hadm.tail_realPart_mem j m r

/-- Vanishing of $C^\alpha_{\beta r} = 0$ ($\alpha, \beta \in \{1, 2\}$, $r \geq 3$) for an
admissible frame. -/
theorem structC_head_head_tail_eq_zero [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) (α β : Fin 2) (r : Fin (n - 2)) :
    structC hJ.1 hadm.isFrame (headIdx hn α) (headIdx hn β) (tailIdx hn r) = 0 :=
  structC_head_head_tail_eq_zero_of_tail hn hJ hcodim hJ𝔞 hadm.isFrame hadm.tail_realPart_mem α β r

/-- Vanishing of $D^r_{\alpha\beta} = 0$ ($\alpha, \beta \in \{1, 2\}$, $r \geq 3$) for an
admissible frame. -/
theorem structD_tail_head_head_eq_zero [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) (r : Fin (n - 2)) (α β : Fin 2) :
    structD hJ.1 hadm.isFrame (tailIdx hn r) (headIdx hn α) (headIdx hn β) = 0 :=
  structD_tail_head_head_eq_zero_of_tail hn hJ hcodim hJ𝔞 hadm.isFrame hadm.tail_realPart_mem r α β

/-- Helper: if real and imaginary parts of `u, v : ℂ ⊗[ℝ] L` lie in the abelian ideal `𝔞`, then
`⁅u, v⁆ = 0`. -/
private lemma lie_eq_zero_of_parts_mem_abelian [IsLieAbelian 𝔞] {u v : ℂ ⊗[ℝ] L}
    (hure : TauCeti.realPart L u ∈ 𝔞) (huim : TauCeti.imaginaryPart L u ∈ 𝔞)
    (hvre : TauCeti.realPart L v ∈ 𝔞) (hvim : TauCeti.imaginaryPart L v ∈ 𝔞) :
    ⁅u, v⁆ = 0 := by
  have hu := (TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart L u).symm
  have hv := (TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart L v).symm
  conv_lhs => rw [hu, hv]
  simp only [add_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul,
    lie_eq_zero_of_mem_abelian hure hvre, lie_eq_zero_of_mem_abelian hure hvim,
    lie_eq_zero_of_mem_abelian huim hvre, lie_eq_zero_of_mem_abelian huim hvim,
    TensorProduct.tmul_zero, add_zero]

/-- Helper: `e_0 + ē_0` and `e_1 + ē_1 - 2 t • ē_0` have real and imaginary parts in `𝔞`. -/
private lemma head_combinations_parts_mem (hJ2 : J ∘ₗ J = -LinearMap.id)
    (hg : IsHermitianMetric J g) (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) :
    (TauCeti.realPart L (e (headIdx hn 0) + TauCeti.tmulConj L (e (headIdx hn 0))) ∈ 𝔞 ∧
      TauCeti.imaginaryPart L (e (headIdx hn 0) + TauCeti.tmulConj L (e (headIdx hn 0))) ∈ 𝔞) ∧
    (TauCeti.realPart L (e (headIdx hn 1) + TauCeti.tmulConj L (e (headIdx hn 1)) -
        (2 * paramT J g x y) • TauCeti.tmulConj L (e (headIdx hn 0))) ∈ 𝔞 ∧
      TauCeti.imaginaryPart L (e (headIdx hn 1) + TauCeti.tmulConj L (e (headIdx hn 1)) -
        (2 * paramT J g x y) • TauCeti.tmulConj L (e (headIdx hn 0))) ∈ 𝔞) := by
  have h0_eq : e (headIdx hn 0) + TauCeti.tmulConj L (e (headIdx hn 0)) =
      (2 * (Real.sqrt 2 : ℂ)⁻¹) • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
    rw [hadm.head_zero, map_smulₛₗ, map_inv₀, Complex.conj_ofReal,
      tmulConj_iotaOneZero, ← smul_add, iotaOneZero_add_iotaZeroOne, smul_smul]
    congr 1; ring
  have hδ'_ne : (paramDeltaPrime J g x y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hadm.paramDeltaPrime_pos hJ2 hg))
  have h1_eq : e (headIdx hn 1) + TauCeti.tmulConj L (e (headIdx hn 1)) -
      (2 * paramT J g x y) • TauCeti.tmulConj L (e (headIdx hn 0)) =
      (2 * (Real.sqrt 2 : ℂ)⁻¹ * (paramDeltaPrime J g x y : ℂ)⁻¹) • ((1 : ℂ) ⊗ₜ[ℝ] y) -
        (paramT J g x y * 2 * (Real.sqrt 2 : ℂ)⁻¹) • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
    have he1 := hadm.head_one hJ2 hg
    have hconj1 := congrArg (TauCeti.tmulConj L) he1
    simp only [map_smulₛₗ, map_sub, map_inv₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
      tmulConj_iotaOneZero] at hconj1
    have h0_eq' : (paramT J g x y * 2 * (Real.sqrt 2 : ℂ)⁻¹) • ((1 : ℂ) ⊗ₜ[ℝ] x) =
        paramT J g x y • (e (headIdx hn 0) + TauCeti.tmulConj L (e (headIdx hn 0))) := by
      rw [h0_eq, smul_smul]; congr 1; ring
    rw [hconj1, he1, h0_eq']
    simp only [paramT_def, smul_add, smul_sub, smul_smul]
    have hY_comb :
        ((paramDeltaPrime J g x y : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) • iotaOneZero J y +
        ((paramDeltaPrime J g x y : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) • iotaZeroOne J y =
        (2 * (Real.sqrt 2 : ℂ)⁻¹ * (paramDeltaPrime J g x y : ℂ)⁻¹) • ((1 : ℂ) ⊗ₜ[ℝ] y) := by
      rw [← smul_add, iotaOneZero_add_iotaZeroOne, smul_smul]
      congr 1; ring
    have he0_c : (paramDeltaPrime J g x y : ℂ)⁻¹ * (Complex.I * (paramDelta J g x y : ℂ)) =
        Complex.I * (paramDelta J g x y : ℂ) / (paramDeltaPrime J g x y : ℂ) := by
      field_simp [hδ'_ne]
    have he0_c' : (paramDeltaPrime J g x y : ℂ)⁻¹ * (-Complex.I * (paramDelta J g x y : ℂ)) =
        -(Complex.I * (paramDelta J g x y : ℂ) / (paramDeltaPrime J g x y : ℂ)) := by
      field_simp [hδ'_ne]
    rw [he0_c, he0_c', ← hY_comb]
    module
  have htmul_mem : ∀ (c : ℂ) {v : L}, v ∈ 𝔞 →
      TauCeti.realPart L (c • ((1 : ℂ) ⊗ₜ[ℝ] v)) ∈ 𝔞 ∧
        TauCeti.imaginaryPart L (c • ((1 : ℂ) ⊗ₜ[ℝ] v)) ∈ 𝔞 := fun c v hv ↦ by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TauCeti.realPart_tmul,
      TauCeti.imaginaryPart_tmul]
    exact ⟨𝔞.smul_mem c.re hv, 𝔞.smul_mem c.im hv⟩
  refine ⟨?_, ?_⟩
  · rw [h0_eq]; exact htmul_mem _ hadm.x_mem
  · rw [h1_eq, map_sub, map_sub]
    exact ⟨𝔞.sub_mem (htmul_mem _ hadm.y_mem).1 (htmul_mem _ hadm.x_mem).1,
      𝔞.sub_mem (htmul_mem _ hadm.y_mem).2 (htmul_mem _ hadm.x_mem).2⟩

/-- Helper: $\varphi_k([\bar{e}_a, e_b]) = -\overline{D^b_{ka}}$. -/
private lemma coframe_lie_conjFrame_frame (hJ2 : J ∘ₗ J = -LinearMap.id)
    (he : IsFrame J e) (k a b : Fin n) :
    coframe hJ2 he k ⁅TauCeti.tmulConj L (e a), e b⁆ = -star (structD hJ2 he b k a) := by
  rw [lie_conjFrame_frame hJ2 he a b, map_sum]
  simp only [map_sub, map_smul, smul_eq_mul, coframe_apply_conjFrame, coframe_apply_frame,
    mul_zero, zero_sub, mul_ite, mul_one, Finset.sum_neg_distrib]
  rw [Finset.sum_ite_eq]
  congr 1
  exact ite_eq_left (Finset.mem_univ k)

/-- Relation $C^k_{1 r} = \overline{D^r_{k 1}}$ ($r \geq 3$) for an admissible frame. -/
theorem structC_head0_tail (hJ2 : J ∘ₗ J = -LinearMap.id) (hg : IsHermitianMetric J g)
    [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) (k : Fin n) (r : Fin (n - 2)) :
    structC hJ2 hadm.isFrame k (headIdx hn 0) (tailIdx hn r) =
      star (structD hJ2 hadm.isFrame (tailIdx hn r) k (headIdx hn 0)) := by
  have hp := (head_combinations_parts_mem hJ2 hg hadm).1
  have her : e (tailIdx hn r) = iotaOneZero J (TauCeti.realPart L (e (tailIdx hn r))) :=
    (eq_iotaOneZero_realPart hJ2 (hadm.isFrame.mem_oneZero _)).symm
  have hr_mem := (mem_idealAJ_iff hJ2 𝔞).mp (hadm.tail_realPart_mem r)
  have him_r : TauCeti.imaginaryPart L (e (tailIdx hn r)) ∈ 𝔞 := by
    rw [her, imaginaryPart_iotaOneZero]; exact 𝔞.neg_mem hr_mem.2
  have hlie := lie_eq_zero_of_parts_mem_abelian hp.1 hp.2 hr_mem.1 him_r
  have hco := congrArg (coframe hJ2 hadm.isFrame k) hlie
  rw [add_lie, map_add, map_zero, ← structC_def,
    coframe_lie_conjFrame_frame hJ2 hadm.isFrame] at hco
  linear_combination hco

/-- Relation $C^k_{2 r} = \overline{D^r_{k 2}} - 2t \overline{D^r_{k 1}}$ ($r \geq 3$) for an
admissible frame. -/
theorem structC_head1_tail (hJ2 : J ∘ₗ J = -LinearMap.id) (hg : IsHermitianMetric J g)
    [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) (k : Fin n) (r : Fin (n - 2)) :
    structC hJ2 hadm.isFrame k (headIdx hn 1) (tailIdx hn r) =
      star (structD hJ2 hadm.isFrame (tailIdx hn r) k (headIdx hn 1)) -
        2 * paramT J g x y * star (structD hJ2 hadm.isFrame (tailIdx hn r) k (headIdx hn 0)) := by
  have hp := (head_combinations_parts_mem hJ2 hg hadm).2
  have her : e (tailIdx hn r) = iotaOneZero J (TauCeti.realPart L (e (tailIdx hn r))) :=
    (eq_iotaOneZero_realPart hJ2 (hadm.isFrame.mem_oneZero _)).symm
  have hr_mem := (mem_idealAJ_iff hJ2 𝔞).mp (hadm.tail_realPart_mem r)
  have him_r : TauCeti.imaginaryPart L (e (tailIdx hn r)) ∈ 𝔞 := by
    rw [her, imaginaryPart_iotaOneZero]; exact 𝔞.neg_mem hr_mem.2
  have hlie := lie_eq_zero_of_parts_mem_abelian hp.1 hp.2 hr_mem.1 him_r
  have hco := congrArg (coframe hJ2 hadm.isFrame k) hlie
  rw [sub_lie, add_lie, smul_lie, map_sub, map_add, map_smul, smul_eq_mul, map_zero,
    ← structC_def, coframe_lie_conjFrame_frame hJ2 hadm.isFrame,
    coframe_lie_conjFrame_frame hJ2 hadm.isFrame] at hco
  linear_combination hco

/-- Relation $C^k_{1 2} = \overline{D^2_{k 1}} - \overline{D^1_{k 2}} + 2t \overline{D^1_{k 1}}$
for an admissible frame. -/
theorem structC_head0_head1 (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    (k : Fin n) :
    structC hJ.1 hadm.isFrame k (headIdx hn 0) (headIdx hn 1) =
      star (structD hJ.1 hadm.isFrame (headIdx hn 1) k (headIdx hn 0)) -
        star (structD hJ.1 hadm.isFrame (headIdx hn 0) k (headIdx hn 1)) +
        2 * paramT J g x y * star (structD hJ.1 hadm.isFrame (headIdx hn 0) k (headIdx hn 0)) := by
  obtain ⟨hp0, hp1⟩ := head_combinations_parts_mem hJ.1 hg hadm
  have hlie := lie_eq_zero_of_parts_mem_abelian hp0.1 hp0.2 hp1.1 hp1.2
  have hco := congrArg (coframe hJ.1 hadm.isFrame k) hlie
  have h00 : ∀ a b : Fin n,
      coframe hJ.1 hadm.isFrame k ⁅TauCeti.tmulConj L (e a), TauCeti.tmulConj L (e b)⁆ = 0 :=
    fun a b ↦ by
      rw [lie_conjFrame_conjFrame hJ hadm.isFrame a b, map_sum]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [map_smul, coframe_apply_conjFrame, smul_zero]
  have h10 : ∀ a b : Fin n,
      coframe hJ.1 hadm.isFrame k ⁅e a, TauCeti.tmulConj L (e b)⁆ =
        star (structD hJ.1 hadm.isFrame a k b) := fun a b ↦ by
    rw [← lie_skew, map_neg, coframe_lie_conjFrame_frame hJ.1 hadm.isFrame, neg_neg]
  simp only [add_lie, lie_sub, lie_add, lie_smul, map_add, map_sub, map_smul, smul_eq_mul,
    map_zero, ← structC_def, h00, h10, coframe_lie_conjFrame_frame hJ.1 hadm.isFrame,
    add_zero] at hco
  linear_combination hco

end IsAdmissibleFrame

end AdmissibleFrames

end
end Papers.arxiv_2410_04791
