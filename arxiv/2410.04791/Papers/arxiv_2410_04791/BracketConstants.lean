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

public import Papers.arxiv_2410_04791.CodimensionTwoIdeal

import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Bracket Constants and Block Structure-Constant Matrices

Block decomposition of the structure-constant matrices $D_\alpha$, real bracket parameters
$(a, b, c, c', d', \sigma)$, explicit head structure constants, Jacobi commutator relations, and
unimodularity trace identities, formalizing the block-matrix and bracket-constant computations in
Section 3 of Kexiang Cao and Fangyang Zheng, *"Streets-Tian Conjecture on Lie algebras with
codimension $2$ abelian ideals"* (`arXiv:2410.04791v1`) under standard Lean axioms.

## Main declarations

- **Block matrices and real bracket constants**:
  `Papers.arxiv_2410_04791.blockE`, `Papers.arxiv_2410_04791.blockV`,
  `Papers.arxiv_2410_04791.colV`, `Papers.arxiv_2410_04791.blockY`,
  `Papers.arxiv_2410_04791.HasBracketConstants`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.abcd_relations`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.sq_add_mul_eq_zero`.
- **Explicit structure constants, Jacobi commutators, and unimodularity trace**:
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structC_head0_head0_head1`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structC_head1_head0_head1`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structD_head0_head0_head0`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structD_head0_head1_head0`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structD_head1_head0_head0`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structD_head1_head1_head0`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structD_head0_head0_head1`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structD_head0_head1_head1`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structD_head1_head0_head1`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.structD_head1_head1_head1`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.commutator_blockE`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.commutator_blockY`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.jacobi_blockV`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.trace_blockY_zero_unimodular`,
  `Papers.arxiv_2410_04791.IsAdmissibleFrame.trace_blockY_unimodular`.

## Source correspondence

In `main.tex` (Section 3, lines 320–359):
- `\label{11}`, and `\label{abcd1}` (lines 320–345):
  `blockE`, `blockV`, `colV`, `blockY`, `HasBracketConstants`,
  `IsAdmissibleFrame.abcd_relations`, `IsAdmissibleFrame.sq_add_mul_eq_zero`.
- `\label{C12}`–`\label{D4}`, and `\label{unimo}`
  (lines 350–359): `IsAdmissibleFrame.structC_head0_head0_head1`,
  `IsAdmissibleFrame.structC_head1_head0_head1`,
  `IsAdmissibleFrame.structD_head0_head0_head0` through
  `IsAdmissibleFrame.structD_head1_head1_head1`,
  `IsAdmissibleFrame.commutator_blockE`, `IsAdmissibleFrame.commutator_blockY`,
  `IsAdmissibleFrame.jacobi_blockV`, `IsAdmissibleFrame.trace_blockY_zero_unimodular`,
  `IsAdmissibleFrame.trace_blockY_unimodular`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2410_04791

noncomputable section

/-! ### 1. Block Matrices and Real Bracket Constants -/

section BlocksAndBracketConstants

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

section Blocks
variable {n : ℕ} (hn : 2 ≤ n) {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
  {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e)

/-- Upper-left $2 \times 2$ block $E_\alpha = (D^\beta_{\gamma \alpha})_{\gamma, \beta}$ of the
structure-constant matrix $D_\alpha$. -/
def blockE (α : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun row col ↦ structD hJ2 he (headIdx hn col) (headIdx hn row) (headIdx hn α)

theorem blockE_def (α : Fin 2) : blockE hn hJ2 he α =
    fun row col ↦ structD hJ2 he (headIdx hn col) (headIdx hn row) (headIdx hn α) := rfl

@[simp, grind =]
theorem blockE_apply (α row col : Fin 2) :
    blockE hn hJ2 he α row col =
      structD hJ2 he (headIdx hn col) (headIdx hn row) (headIdx hn α) := rfl

/-- Lower-left $(n - 2) \times 2$ block $V_\alpha = [v^1_\alpha, v^2_\alpha]$ of the
structure-constant matrix $D_\alpha$. -/
def blockV (α : Fin 2) : Matrix (Fin (n - 2)) (Fin 2) ℂ :=
  fun r col ↦ structD hJ2 he (headIdx hn col) (tailIdx hn r) (headIdx hn α)

theorem blockV_def (α : Fin 2) : blockV hn hJ2 he α =
    fun r col ↦ structD hJ2 he (headIdx hn col) (tailIdx hn r) (headIdx hn α) := rfl

@[simp, grind =]
theorem blockV_apply (α : Fin 2) (r : Fin (n - 2)) (col : Fin 2) :
    blockV hn hJ2 he α r col =
      structD hJ2 he (headIdx hn col) (tailIdx hn r) (headIdx hn α) := rfl

/-- Column vector $v^\beta_\alpha \in \mathbb{C}^{n-2}$ ($\beta$-th column of `blockV` for
$\alpha \in \mathrm{Fin}\, 2$). -/
def colV (α β : Fin 2) : Fin (n - 2) → ℂ := fun r ↦ blockV hn hJ2 he α r β

theorem colV_def (α β : Fin 2) : colV hn hJ2 he α β = fun r ↦ blockV hn hJ2 he α r β := rfl

@[simp, grind =]
theorem colV_apply (α β : Fin 2) (r : Fin (n - 2)) :
    colV hn hJ2 he α β r = structD hJ2 he (headIdx hn β) (tailIdx hn r) (headIdx hn α) := rfl

/-- Lower-right $(n - 2) \times (n - 2)$ block $Y_\alpha = (D^s_{r \alpha})_{r, s}$ of the
structure-constant matrix $D_\alpha$. -/
def blockY (α : Fin 2) : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ :=
  fun r s ↦ structD hJ2 he (tailIdx hn s) (tailIdx hn r) (headIdx hn α)

theorem blockY_def (α : Fin 2) : blockY hn hJ2 he α =
    fun r s ↦ structD hJ2 he (tailIdx hn s) (tailIdx hn r) (headIdx hn α) := rfl

@[simp, grind =]
theorem blockY_apply (α : Fin 2) (r s : Fin (n - 2)) :
    blockY hn hJ2 he α r s =
      structD hJ2 he (tailIdx hn s) (tailIdx hn r) (headIdx hn α) := rfl

end Blocks

/-- Real structure constants $(a, b, c, c', d', \sigma)$ governing the Lie brackets of
$(x, y, J x, J y)$ modulo $\mathfrak{a}_J$ and $\mathfrak{a}$. -/
def HasBracketConstants (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) (x y : L)
    (a b c c' d' σ : ℝ) : Prop :=
  ⁅J x, x⁆ - (a • x + b • y) ∈ idealAJ J 𝔞 ∧
    ⁅J x, y⁆ - (c • x - a • y) ∈ idealAJ J 𝔞 ∧
    ⁅J y, x⁆ - ((c - σ) • x - a • y) ∈ idealAJ J 𝔞 ∧
    ⁅J y, y⁆ - (c' • x + d' • y) ∈ idealAJ J 𝔞 ∧
    ⁅J x, J y⁆ - σ • J x ∈ 𝔞

/-- Definitional unfolding of `HasBracketConstants`. -/
theorem hasBracketConstants_def (J : Module.End ℝ L) (𝔞 : LieIdeal ℝ L) (x y : L)
    (a b c c' d' σ : ℝ) :
    HasBracketConstants J 𝔞 x y a b c c' d' σ =
      (⁅J x, x⁆ - (a • x + b • y) ∈ idealAJ J 𝔞 ∧
        ⁅J x, y⁆ - (c • x - a • y) ∈ idealAJ J 𝔞 ∧
        ⁅J y, x⁆ - ((c - σ) • x - a • y) ∈ idealAJ J 𝔞 ∧
        ⁅J y, y⁆ - (c' • x + d' • y) ∈ idealAJ J 𝔞 ∧
        ⁅J x, J y⁆ - σ • J x ∈ 𝔞) := rfl

/-- Integrability identity $[J x, J y] = J([J x, y] - [J y, x])$ for $x, y \in \mathfrak{a}$. -/
theorem lie_Jx_Jy_eq_J_sub {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞] {x y : L} (hx : x ∈ 𝔞) (hy : y ∈ 𝔞) :
    ⁅J x, J y⁆ = J (⁅J x, y⁆ - ⁅J y, x⁆) := by
  have hN := ((isComplexLieStructure_iff_integrability J).mp hJ).2 x y
  rw [lie_eq_zero_of_mem_abelian hx hy, zero_sub, ← lie_skew x (J y), map_neg] at hN
  rw [map_sub]
  exact sub_eq_zero.mp (neg_eq_zero.mp (by abel_nf at hN ⊢; exact hN))

/-- Integrability of $J$ upgrades $[J x, J y] - \sigma J x \in \mathfrak{a}$ to membership in
$\mathfrak{a}_J$. -/
theorem HasBracketConstants.lie_Jx_Jy_sub_mem_idealAJ {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞] {x y : L} (hx : x ∈ 𝔞) (hy : y ∈ 𝔞)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    ⁅J x, J y⁆ - σ • J x ∈ idealAJ J 𝔞 := by
  have hdiff : (⁅J x, y⁆ - ⁅J y, x⁆) - σ • x ∈ idealAJ J 𝔞 := by
    have hsub := (idealAJ J 𝔞).sub_mem hbc.2.1 hbc.2.2.1
    have heq : (⁅J x, y⁆ - (c • x - a • y)) - (⁅J y, x⁆ - ((c - σ) • x - a • y)) =
        (⁅J x, y⁆ - ⁅J y, x⁆) - σ • x := by module
    rwa [heq] at hsub
  have hJdiff := apply_J_mem_idealAJ hJ.1 hdiff
  rwa [map_sub, map_smul, ← lie_Jx_Jy_eq_J_sub hJ hx hy] at hJdiff

namespace IsAdmissibleFrame

variable {n : ℕ} {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} {𝔞 : LieIdeal ℝ L}
  {hn : 2 ≤ n} {e : Fin n → ℂ ⊗[ℝ] L} {x y : L}

private lemma sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

private lemma paramDeltaPrime_complex_ne_zero (hJ2 : J ∘ₗ J = -LinearMap.id)
    (hg : IsHermitianMetric J g) (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) :
    (paramDeltaPrime J g x y : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (hadm.paramDeltaPrime_pos hJ2 hg))

/-- Linear independence of $(x, y)$ modulo $\mathfrak{a}_J$ for an admissible frame. -/
theorem coeff_eq_zero_of_mem_idealAJ (hg : IsHermitianMetric J g)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) {α β : ℝ}
    (hmem : α • x + β • y ∈ idealAJ J 𝔞) : α = 0 ∧ β = 0 := by
  have hx0 := hadm.x_orth _ hmem; have hy0 := hadm.y_orth _ hmem
  have hyx : g y x = 0 := by rw [hg.isSymm.eq, hadm.xy_orth]
  simp only [map_add, map_smul, smul_eq_mul, hadm.x_norm, hadm.xy_orth, hyx, hadm.y_norm] at hx0 hy0
  exact ⟨by linarith, by linarith⟩

/-- Orthogonal projection of any $w \in \mathfrak{a}$ onto $\mathrm{span}\{x, y\}$ differs
from $w$ by an element of $\mathfrak{a}_J$. -/
theorem sub_proj_mem_idealAJ [FiniteDimensional ℝ L] (hJ2 : J ∘ₗ J = -LinearMap.id)
    (hg : IsHermitianMetric J g) (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) {w : L} (hw : w ∈ 𝔞) :
    w - (g w x • x + g w y • y) ∈ idealAJ J 𝔞 := by
  have hw' : w ∈ idealAJ J 𝔞 ⊔ Submodule.span ℝ {x, y} := by
    rwa [← hadm.ideal_eq_sup_span hJ2 hg hcodim hJ𝔞]
  rcases Submodule.mem_sup.mp hw' with ⟨z, hz, v, hv, rfl⟩
  rw [Set.pair_comm, ← Set.singleton_union, Submodule.span_union, sup_comm] at hv
  rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv₁ with ⟨r₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv₂ with ⟨r₂, rfl⟩
  have hzx : g z x = 0 := by rw [hg.isSymm.eq, hadm.x_orth z hz]
  have hzy : g z y = 0 := by rw [hg.isSymm.eq, hadm.y_orth z hz]
  have hyx : g y x = 0 := by rw [hg.isSymm.eq, hadm.xy_orth]
  have hgx : g (z + (r₁ • x + r₂ • y)) x = r₁ := by simp [hzx, hadm.x_norm, hyx]
  have hgy : g (z + (r₁ • x + r₂ • y)) y = r₂ := by simp [hzy, hadm.xy_orth, hadm.y_norm]
  rw [hgx, hgy]; simpa using hz

/-- If $[u, x], [u, y] \in \mathfrak{a}_J$, then $[u, w] \in \mathfrak{a}_J$ for every
$w \in \mathfrak{a}$. -/
theorem lie_mem_idealAJ_of_mem [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) {u w : L} (hw : w ∈ 𝔞)
    (hx : ⁅u, x⁆ ∈ idealAJ J 𝔞) (hy : ⁅u, y⁆ ∈ idealAJ J 𝔞) : ⁅u, w⁆ ∈ idealAJ J 𝔞 := by
  have hp := hadm.sub_proj_mem_idealAJ hJ.1 hg hcodim hJ𝔞 hw
  have heq : ⁅u, w⁆ = ⁅u, w - (g w x • x + g w y • y)⁆ + g w x • ⁅u, x⁆ + g w y • ⁅u, y⁆ := by
    simp only [lie_sub, lie_add, lie_smul]; abel
  rw [heq]
  exact (idealAJ J 𝔞).add_mem ((idealAJ J 𝔞).add_mem (lie_mem_idealAJ hJ hcodim hJ𝔞 u hp)
    ((idealAJ J 𝔞).smul_mem _ hx)) ((idealAJ J 𝔞).smul_mem _ hy)

/-- Decomposition $L = \mathfrak{a} + \mathrm{span}\{J x, J y\}$ for an admissible frame. -/
theorem exists_decomp_ideal_J [FiniteDimensional ℝ L] (hJ2 : J ∘ₗ J = -LinearMap.id)
    (hg : IsHermitianMetric J g) (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) (z : L) :
    ∃ a₀ ∈ 𝔞, ∃ r₁ r₂ : ℝ, z = a₀ + (r₁ • J x + r₂ • J y) := by
  have hJmap : Submodule.map J 𝔞.toSubmodule ≤ 𝔞.toSubmodule ⊔ Submodule.span ℝ {J x, J y} := by
    conv_lhs => rw [hadm.ideal_eq_sup_span hJ2 hg hcodim hJ𝔞, Submodule.map_sup]
    refine sup_le ?_ (by rw [Submodule.map_span, Set.image_pair]; exact le_sup_right)
    rintro _ ⟨u, hu, rfl⟩
    exact Submodule.mem_sup_left (idealAJ_le J 𝔞 (apply_J_mem_idealAJ hJ2 hu))
  have htop : 𝔞.toSubmodule ⊔ Submodule.span ℝ {J x, J y} = ⊤ :=
    eq_top_iff.mpr <| (sup_map_J_eq_top hJ2 hcodim hJ𝔞).symm.le.trans <| sup_le le_sup_left hJmap
  have hz : z ∈ 𝔞.toSubmodule ⊔ Submodule.span ℝ {J x, J y} := by rw [htop]; trivial
  rcases Submodule.mem_sup.mp hz with ⟨a₀, ha₀, w, hw, rfl⟩
  rw [Set.pair_comm, ← Set.singleton_union, Submodule.span_union, sup_comm] at hw
  rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hw₁ with ⟨r₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hw₂ with ⟨r₂, rfl⟩
  exact ⟨a₀, ha₀, r₁, r₂, rfl⟩

/-- If $S \subseteq L$ contains $[J x, \mathfrak{a}]$, $[J y, \mathfrak{a}]$, and $[J x, J y]$,
then $[L, L] \subseteq S$. -/
theorem bracket_mem_of_generators [FiniteDimensional ℝ L] (hJ2 : J ∘ₗ J = -LinearMap.id)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) {S : Submodule ℝ L}
    (hJx : ∀ w ∈ 𝔞, ⁅J x, w⁆ ∈ S) (hJy : ∀ w ∈ 𝔞, ⁅J y, w⁆ ∈ S)
    (hJxJy : ⁅J x, J y⁆ ∈ S) (u v : L) : ⁅u, v⁆ ∈ S := by
  obtain ⟨a₁, ha₁, r₁, r₂, rfl⟩ := hadm.exists_decomp_ideal_J hJ2 hg hcodim hJ𝔞 u
  obtain ⟨a₂, ha₂, s₁, s₂, rfl⟩ := hadm.exists_decomp_ideal_J hJ2 hg hcodim hJ𝔞 v
  have hexp : ⁅a₁ + (r₁ • J x + r₂ • J y), a₂ + (s₁ • J x + s₂ • J y)⁆ =
      -s₁ • ⁅J x, a₁⁆ - s₂ • ⁅J y, a₁⁆ + r₁ • ⁅J x, a₂⁆ + r₂ • ⁅J y, a₂⁆ +
      (r₁ * s₂ - r₂ * s₁) • ⁅J x, J y⁆ := by
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero,
      lie_eq_zero_of_mem_abelian ha₁ ha₂, ← lie_skew (J x) a₁, ← lie_skew (J y) a₁,
      ← lie_skew (J x) (J y)]
    module
  rw [hexp]
  exact S.add_mem (S.add_mem (S.add_mem (S.sub_mem (S.smul_mem (-s₁) (hJx a₁ ha₁))
    (S.smul_mem s₂ (hJy a₁ ha₁))) (S.smul_mem r₁ (hJx a₂ ha₂)))
    (S.smul_mem r₂ (hJy a₂ ha₂))) (S.smul_mem _ hJxJy)

/-- Shared Jacobi coefficient equations on $(a, b, c, d, c', d', \sigma)$ modulo
$\mathfrak{a}_J$. -/
theorem jacobi_bracket_coeffs [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) {a b c d c' d' σ : ℝ}
    (h1 : ⁅J x, x⁆ - (a • x + b • y) ∈ idealAJ J 𝔞)
    (h2 : ⁅J x, y⁆ - (c • x + d • y) ∈ idealAJ J 𝔞)
    (h3 : ⁅J y, x⁆ - ((c - σ) • x + d • y) ∈ idealAJ J 𝔞)
    (h4 : ⁅J y, y⁆ - (c' • x + d' • y) ∈ idealAJ J 𝔞)
    (h5 : ⁅J x, J y⁆ - σ • J x ∈ idealAJ J 𝔞) :
    c * d - b * c' - σ * a = 0 ∧
      (c - σ) * b + d ^ 2 - a * d - b * d' - σ * b = 0 ∧
      c' * a + d' * c - c * (c - σ) - d * c' - σ * c = 0 ∧
      b * c' - c * d - σ * d = 0 := by
  let q := (idealAJ J 𝔞).mkQ
  have hqz : ∀ (u : L) {z : L}, z ∈ idealAJ J 𝔞 → q ⁅u, z⁆ = 0 := fun u _ hz ↦
    (Submodule.Quotient.mk_eq_zero _).mpr (lie_mem_idealAJ hJ hcodim hJ𝔞 u hz)
  have hq_eq : ∀ {w : L} {r₁ r₂ : ℝ}, w - (r₁ • x + r₂ • y) ∈ idealAJ J 𝔞 →
      q w = r₁ • q x + r₂ • q y := fun h ↦ by
    have h0 : q (_ - _) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h
    rw [map_sub, map_add, map_smul, map_smul, sub_eq_zero] at h0; exact h0
  have hq1 := hq_eq h1; have hq2 := hq_eq h2; have hq3 := hq_eq h3; have hq4 := hq_eq h4
  have hact_Jx : ∀ r₁ r₂ : ℝ, ∀ w : L, w - (r₁ • x + r₂ • y) ∈ idealAJ J 𝔞 →
      q ⁅J x, w⁆ = (r₁ * a + r₂ * c) • q x + (r₁ * b + r₂ * d) • q y := fun r₁ r₂ w hw ↦ by
    have heq : ⁅J x, w⁆ = ⁅J x, w - (r₁ • x + r₂ • y)⁆ + r₁ • ⁅J x, x⁆ + r₂ • ⁅J x, y⁆ := by
      simp [lie_sub, lie_add, lie_smul]; abel
    rw [heq, map_add, map_add, hqz _ hw, zero_add, map_smul, map_smul, hq1, hq2]; module
  have hact_Jy : ∀ r₁ r₂ : ℝ, ∀ w : L, w - (r₁ • x + r₂ • y) ∈ idealAJ J 𝔞 →
      q ⁅J y, w⁆ = (r₁ * (c - σ) + r₂ * c') • q x + (r₁ * d + r₂ * d') • q y := fun r₁ r₂ w hw ↦ by
    have heq : ⁅J y, w⁆ = ⁅J y, w - (r₁ • x + r₂ • y)⁆ + r₁ • ⁅J y, x⁆ + r₂ • ⁅J y, y⁆ := by
      simp [lie_sub, lie_add, lie_smul]; abel
    rw [heq, map_add, map_add, hqz _ hw, zero_add, map_smul, map_smul, hq3, hq4]; module
  have hjac : ∀ v : L, q ⁅J x, ⁅J y, v⁆⁆ - q ⁅J y, ⁅J x, v⁆⁆ - σ • q ⁅J x, v⁆ = 0 := fun v ↦ by
    have hj := lie_jacobi (J x) (J y) v
    have hj' : ⁅J x, ⁅J y, v⁆⁆ - ⁅J y, ⁅J x, v⁆⁆ = ⁅⁅J x, J y⁆, v⁆ := by
      rw [← lie_skew v (J x), ← lie_skew v ⁅J x, J y⁆, lie_neg] at hj
      exact sub_eq_of_eq_add (eq_of_sub_eq_zero (by abel_nf at hj ⊢; exact hj))
    have h5v : q ⁅⁅J x, J y⁆, v⁆ = σ • q ⁅J x, v⁆ := by
      have heq : ⁅⁅J x, J y⁆, v⁆ = -⁅v, ⁅J x, J y⁆ - σ • J x⁆ + σ • ⁅J x, v⁆ := by
        rw [← lie_skew v]; simp [sub_lie, smul_lie]
      rw [heq, map_add, map_neg, hqz v h5, neg_zero, zero_add, map_smul]
    rw [← map_sub, hj', h5v, sub_self]
  have hjx := hjac x
  rw [hact_Jx (c - σ) d ⁅J y, x⁆ h3, hact_Jy a b ⁅J x, x⁆ h1, hq1] at hjx
  have hx_mem : (c * d - b * c' - σ * a) • x +
      ((c - σ) * b + d ^ 2 - a * d - b * d' - σ * b) • y ∈ idealAJ J 𝔞 := by
    rw [← Submodule.Quotient.mk_eq_zero]; change q _ = 0
    rw [map_add, map_smul, map_smul, ← hjx]; module
  have hjy := hjac y
  rw [hact_Jx c' d' ⁅J y, y⁆ h4, hact_Jy c d ⁅J x, y⁆ h2, hq2] at hjy
  have hy_mem : (c' * a + d' * c - c * (c - σ) - d * c' - σ * c) • x +
      (b * c' - c * d - σ * d) • y ∈ idealAJ J 𝔞 := by
    rw [← Submodule.Quotient.mk_eq_zero]; change q _ = 0
    rw [map_add, map_smul, map_smul, ← hjy]; module
  obtain ⟨r1, r2⟩ := hadm.coeff_eq_zero_of_mem_idealAJ hg hx_mem
  obtain ⟨r3, r4⟩ := hadm.coeff_eq_zero_of_mem_idealAJ hg hy_mem
  exact ⟨r1, r2, r3, r4⟩

/-- Polynomial Jacobi relations on $(a, b, c, c', d', \sigma)$ for an
admissible frame with `HasBracketConstants`. -/
theorem abcd_relations [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    b * c' = -a * (c + σ) ∧
      b * d' = 2 * a ^ 2 + b * c - 2 * b * σ ∧
      2 * a * c' + c * d' = c ^ 2 := by
  have h2' : ⁅J x, y⁆ - (c • x + (-a) • y) ∈ idealAJ J 𝔞 := by
    simpa [sub_eq_add_neg, neg_smul] using hbc.2.1
  have h3' : ⁅J y, x⁆ - ((c - σ) • x + (-a) • y) ∈ idealAJ J 𝔞 := by
    simpa [sub_eq_add_neg, neg_smul] using hbc.2.2.1
  obtain ⟨r1, r2, r3, _⟩ := hadm.jacobi_bracket_coeffs hJ hg hcodim hJ𝔞 hbc.1 h2' h3' hbc.2.2.2.1
    (hbc.lie_Jx_Jy_sub_mem_idealAJ hJ hadm.x_mem hadm.y_mem)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- When $\sigma \neq 0$, the Jacobi relations force $a^2 + bc = 0$. -/
theorem sq_add_mul_eq_zero [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) (hσ : σ ≠ 0) :
    a ^ 2 + b * c = 0 := by
  obtain ⟨h1, h2, h3⟩ := hadm.abcd_relations hJ hg hcodim hJ𝔞 hbc
  have hmul : 2 * σ * (a ^ 2 + b * c) = 0 := by
    linear_combination 2 * a * h1 + c * h2 - b * h3
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hσ)

/-! ### 2. Explicit Structure Constants, Jacobi Commutators, and Unimodularity Trace -/

/-- Helper evaluating $\bar{\varphi}_0$ and $\bar{\varphi}_1$ on pure real vectors $1 \otimes x$,
$1 \otimes y$, $1 \otimes J x$, and elements of $\mathfrak{a}_J$. -/
private lemma conjCoframe_head_evals (hJ2 : J ∘ₗ J = -LinearMap.id) (hg : IsHermitianMetric J g)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) :
    conjCoframe hJ2 hadm.isFrame (headIdx hn 0) ((1 : ℂ) ⊗ₜ[ℝ] x) = (Real.sqrt 2 : ℂ)⁻¹ ∧
      conjCoframe hJ2 hadm.isFrame (headIdx hn 1) ((1 : ℂ) ⊗ₜ[ℝ] x) = 0 ∧
      conjCoframe hJ2 hadm.isFrame (headIdx hn 0) ((1 : ℂ) ⊗ₜ[ℝ] y) =
        -Complex.I * (paramDelta J g x y : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ ∧
      conjCoframe hJ2 hadm.isFrame (headIdx hn 1) ((1 : ℂ) ⊗ₜ[ℝ] y) =
        (paramDeltaPrime J g x y : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ ∧
      conjCoframe hJ2 hadm.isFrame (headIdx hn 0) ((1 : ℂ) ⊗ₜ[ℝ] J x) =
        -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ ∧
      conjCoframe hJ2 hadm.isFrame (headIdx hn 1) ((1 : ℂ) ⊗ₜ[ℝ] J x) = 0 ∧
      (∀ z ∈ idealAJ J 𝔞, ∀ α : Fin 2,
        conjCoframe hJ2 hadm.isFrame (headIdx hn α) ((1 : ℂ) ⊗ₜ[ℝ] z) = 0) := by
  have hconj_eq : ∀ (k : Fin n) (v : L),
      conjCoframe hJ2 hadm.isFrame k ((1 : ℂ) ⊗ₜ[ℝ] v) = gComplex g ((1 : ℂ) ⊗ₜ[ℝ] v) (e k) :=
    fun k v ↦ by
      rw [conjCoframe_apply, hadm.isUnitaryFrame.coframe_eq_gComplex hJ2 hg,
        ← gComplex_tmulConj_tmulConj, TauCeti.tmulConj_tmulConj, TauCeti.tmulConj_tmulConj]
  have hg_iota : ∀ v w : L, gComplex g ((1 : ℂ) ⊗ₜ[ℝ] v) (iotaOneZero J w) =
      (g v w : ℂ) - Complex.I * (g v (J w) : ℂ) := fun v w ↦ by
    rw [iotaOneZero_apply, map_sub, gComplex_tmul, gComplex_tmul]; ring
  have hδ'_ne := hadm.paramDeltaPrime_complex_ne_zero hJ2 hg
  have hxJx : g x (J x) = 0 := hg.apply_J_self hJ2 x
  have hyJy : g y (J y) = 0 := hg.apply_J_self hJ2 y
  have hxJy : g x (J y) = -paramDelta J g x y := by
    linarith [hg.apply_J_left hJ2 x y, paramDelta_def J g x y]
  have hyJx : g y (J x) = paramDelta J g x y := by rw [hg.isSymm.eq y (J x)]; rfl
  have hJxJx : g (J x) (J x) = 1 := by rw [hg.apply_J_J, hadm.x_norm]
  have hJxJy : g (J x) (J y) = 0 := by rw [hg.apply_J_J, hadm.xy_orth]
  have hsq : (paramDeltaPrime J g x y : ℂ) ^ 2 = 1 - (paramDelta J g x y : ℂ) ^ 2 := by
    exact_mod_cast hadm.sq_paramDeltaPrime hJ2 hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hconj_eq, hadm.head_zero, map_smul, hg_iota, hadm.x_norm, hxJx, smul_eq_mul]; simp
  · rw [hconj_eq, hadm.head_one hJ2 hg, map_smul, map_sub, map_smul, map_smul, hadm.head_zero,
      map_smul, hg_iota, hg_iota, hadm.xy_orth, hxJy, hadm.x_norm, hxJx]
    simp only [smul_eq_mul, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one]; ring
  · rw [hconj_eq, hadm.head_zero, map_smul, hg_iota, hg.isSymm.eq y x, hadm.xy_orth, hyJx,
      smul_eq_mul]; simp; ring
  · rw [hconj_eq, hadm.head_one hJ2 hg, map_smul, map_sub, map_smul, map_smul, hadm.head_zero,
      map_smul, hg_iota, hg_iota, hadm.y_norm, hyJy, hg.isSymm.eq y x, hadm.xy_orth, hyJx]
    simp only [smul_eq_mul, Complex.ofReal_one, Complex.ofReal_zero]
    field_simp [hδ'_ne, sqrt_two_ne_zero]
    linear_combination -hsq + (paramDelta J g x y : ℂ) ^ 2 * Complex.I_sq
  · rw [hconj_eq, hadm.head_zero, map_smul, hg_iota, hg.isSymm.eq (J x) x, hxJx, hJxJx,
      smul_eq_mul]; simp; ring
  · rw [hconj_eq, hadm.head_one hJ2 hg, map_smul, map_sub, map_smul, map_smul, hadm.head_zero,
      map_smul, hg_iota, hg_iota, hJxJy, hg.isSymm.eq (J x) x, hxJx, hJxJx]
    simp only [smul_eq_mul, Complex.ofReal_zero, Complex.ofReal_one, paramDelta_def]
    linear_combination
      (paramDeltaPrime J g x y : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * (g (J x) y : ℂ) * Complex.I_mul_I
  · intro z hz α
    have hJz := apply_J_mem_idealAJ hJ2 hz
    have hzx : g z x = 0 := by rw [hg.isSymm.eq, hadm.x_orth z hz]
    have hzJx : g z (J x) = 0 := by
      linarith [hg.apply_J_left hJ2 z x, show g (J z) x = 0 by rw [hg.isSymm.eq, hadm.x_orth _ hJz]]
    have hzy : g z y = 0 := by rw [hg.isSymm.eq, hadm.y_orth z hz]
    have hzJy : g z (J y) = 0 := by
      linarith [hg.apply_J_left hJ2 z y, show g (J z) y = 0 by rw [hg.isSymm.eq, hadm.y_orth _ hJz]]
    fin_cases α
    · change conjCoframe hJ2 hadm.isFrame (headIdx hn 0) _ = 0
      rw [hconj_eq, hadm.head_zero, map_smul, hg_iota, hzx, hzJx]; simp
    · change conjCoframe hJ2 hadm.isFrame (headIdx hn 1) _ = 0
      rw [hconj_eq, hadm.head_one hJ2 hg, map_smul, map_sub, map_smul, map_smul,
        hadm.head_zero, map_smul, hg_iota, hg_iota, hzx, hzJx, hzy, hzJy]; simp

/-- Helper evaluating $\bar{\varphi}_\alpha$ on unnormalized brackets
$[\iota_{0,1}(u), \iota_{1,0}(v)]$ for $u, v \in \{x, y\}$. -/
private lemma conjCoframe_bracket_xy
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hJ2 : J ∘ₗ J = -LinearMap.id) (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞]
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    conjCoframe hJ2 hadm.isFrame (headIdx hn 0) ⁅iotaZeroOne J x, iotaOneZero J x⁆ =
        (Real.sqrt 2 : ℂ) * ((b : ℂ) * (paramDelta J g x y : ℂ) + Complex.I * (a : ℂ)) ∧
      conjCoframe hJ2 hadm.isFrame (headIdx hn 1) ⁅iotaZeroOne J x, iotaOneZero J x⁆ =
        (Real.sqrt 2 : ℂ) * (Complex.I * (b : ℂ) * (paramDeltaPrime J g x y : ℂ)) ∧
      conjCoframe hJ2 hadm.isFrame (headIdx hn 0) ⁅iotaZeroOne J y, iotaOneZero J x⁆ =
        (Real.sqrt 2 : ℂ) * (-(a : ℂ) * (paramDelta J g x y : ℂ) + Complex.I * (c : ℂ)) ∧
      conjCoframe hJ2 hadm.isFrame (headIdx hn 1) ⁅iotaZeroOne J y, iotaOneZero J x⁆ =
        (Real.sqrt 2 : ℂ) * (-Complex.I * (a : ℂ) * (paramDeltaPrime J g x y : ℂ)) ∧
      conjCoframe hJ2 hadm.isFrame (headIdx hn 0) ⁅iotaZeroOne J x, iotaOneZero J y⁆ =
        (Real.sqrt 2 : ℂ) *
          (-(a : ℂ) * (paramDelta J g x y : ℂ) + Complex.I * ((c : ℂ) - (σ : ℂ))) ∧
      conjCoframe hJ2 hadm.isFrame (headIdx hn 1) ⁅iotaZeroOne J x, iotaOneZero J y⁆ =
        (Real.sqrt 2 : ℂ) * (-Complex.I * (a : ℂ) * (paramDeltaPrime J g x y : ℂ)) ∧
      conjCoframe hJ2 hadm.isFrame (headIdx hn 0) ⁅iotaZeroOne J y, iotaOneZero J y⁆ =
        (Real.sqrt 2 : ℂ) * ((d' : ℂ) * (paramDelta J g x y : ℂ) + Complex.I * (c' : ℂ)) ∧
      conjCoframe hJ2 hadm.isFrame (headIdx hn 1) ⁅iotaZeroOne J y, iotaOneZero J y⁆ =
        (Real.sqrt 2 : ℂ) * (Complex.I * (d' : ℂ) * (paramDeltaPrime J g x y : ℂ)) := by
  obtain ⟨h0x, h1x, h0y, h1y, h0Jx, h1Jx, hAJ⟩ := conjCoframe_head_evals hJ2 hg hadm
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq]; exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  let cφ := conjCoframe hJ2 hadm.isFrame
  have hφ_mod : ∀ (α : Fin 2) {w w' : L}, w - w' ∈ idealAJ J 𝔞 →
      cφ (headIdx hn α) ((1 : ℂ) ⊗ₜ[ℝ] w) = cφ (headIdx hn α) ((1 : ℂ) ⊗ₜ[ℝ] w') := fun α _ _ h ↦ by
    have h0 := hAJ _ h α; rw [TensorProduct.tmul_sub, map_sub] at h0; exact sub_eq_zero.mp h0
  have htmul_smul : ∀ (α : Fin 2) (r : ℝ) (v : L),
      cφ (headIdx hn α) ((1 : ℂ) ⊗ₜ[ℝ] (r • v)) = (r : ℂ) * cφ (headIdx hn α) ((1 : ℂ) ⊗ₜ[ℝ] v) :=
    fun α r v ↦ by
      rw [← TensorProduct.smul_tmul, Complex.real_smul, ← smul_eq_mul (r : ℂ) 1,
        ← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
  have heval : ∀ {u v : L} (hu : u ∈ 𝔞) (hv : v ∈ 𝔞) {s r₁ r₂ : ℝ},
      ⁅J u, J v⁆ - s • J x ∈ idealAJ J 𝔞 →
      (⁅J u, v⁆ + ⁅J v, u⁆) - (r₁ • x + r₂ • y) ∈ idealAJ J 𝔞 →
      cφ (headIdx hn 0) ⁅iotaZeroOne J u, iotaOneZero J v⁆ =
        ((r₂ : ℂ) * (paramDelta J g x y : ℂ) + Complex.I * ((r₁ : ℂ) - (s : ℂ))) /
          (Real.sqrt 2 : ℂ) ∧
      cφ (headIdx hn 1) ⁅iotaZeroOne J u, iotaOneZero J v⁆ =
        Complex.I * (r₂ : ℂ) * (paramDeltaPrime J g x y : ℂ) / (Real.sqrt 2 : ℂ) := by
    intro u v hu hv s r₁ r₂ hs hr
    have hbr : ⁅iotaZeroOne J u, iotaOneZero J v⁆ =
        (1 : ℂ) ⊗ₜ[ℝ] ⁅J u, J v⁆ + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (⁅J u, v⁆ + ⁅J v, u⁆)) := by
      have huv : ⁅u, v⁆ = 0 := lie_eq_zero_of_mem_abelian hu hv
      have huJv : ⁅u, J v⁆ = -⁅J v, u⁆ := (lie_skew u (J v)).symm
      rw [iotaZeroOne_apply, iotaOneZero_apply, TensorProduct.tmul_add, smul_add]
      simp only [add_lie, lie_sub, LieAlgebra.ExtendScalars.bracket_tmul, huv, huJv,
        TensorProduct.tmul_zero, TensorProduct.tmul_neg, Complex.I_mul_I, one_mul, mul_one,
        TensorProduct.neg_tmul, TensorProduct.smul_tmul', smul_eq_mul]; abel
    rw [hbr]
    refine ⟨?_, ?_⟩
    · rw [map_add, map_smul, hφ_mod 0 hs, hφ_mod 0 hr, htmul_smul, TensorProduct.tmul_add, map_add,
        htmul_smul, htmul_smul, h0Jx, h0x, h0y, smul_eq_mul]
      field_simp [sqrt_two_ne_zero]
      linear_combination -(r₂ : ℂ) * (paramDelta J g x y : ℂ) * Complex.I_sq
    · rw [map_add, map_smul, hφ_mod 1 hs, hφ_mod 1 hr, htmul_smul, TensorProduct.tmul_add, map_add,
        htmul_smul, htmul_smul, h1Jx, h1x, h1y, smul_eq_mul]
      field_simp [sqrt_two_ne_zero]; ring
  have hJxJy := hbc.lie_Jx_Jy_sub_mem_idealAJ hJ hadm.x_mem hadm.y_mem
  have hJyJx : ⁅J y, J x⁆ - (-σ) • J x ∈ idealAJ J 𝔞 := by
    have h := (idealAJ J 𝔞).neg_mem hJxJy
    have heq : -(⁅J x, J y⁆ - σ • J x) = ⁅J y, J x⁆ - (-σ) • J x := by
      rw [← lie_skew (J y) (J x)]; module
    rwa [heq] at h
  have h0s : ∀ u : L, ⁅J u, J u⁆ - (0 : ℝ) • J x ∈ idealAJ J 𝔞 := fun _ ↦ by
    simp [(idealAJ J 𝔞).zero_mem]
  have hxx_s : (⁅J x, x⁆ + ⁅J x, x⁆) - ((2 * a) • x + (2 * b) • y) ∈ idealAJ J 𝔞 := by
    have h := (idealAJ J 𝔞).add_mem hbc.1 hbc.1
    have heq : (⁅J x, x⁆ - (a • x + b • y)) + (⁅J x, x⁆ - (a • x + b • y)) =
        (⁅J x, x⁆ + ⁅J x, x⁆) - ((2 * a) • x + (2 * b) • y) := by module
    rwa [heq] at h
  have hyy_s : (⁅J y, y⁆ + ⁅J y, y⁆) - ((2 * c') • x + (2 * d') • y) ∈ idealAJ J 𝔞 := by
    have h := (idealAJ J 𝔞).add_mem hbc.2.2.2.1 hbc.2.2.2.1
    have heq : (⁅J y, y⁆ - (c' • x + d' • y)) + (⁅J y, y⁆ - (c' • x + d' • y)) =
        (⁅J y, y⁆ + ⁅J y, y⁆) - ((2 * c') • x + (2 * d') • y) := by module
    rwa [heq] at h
  have hxy_s : (⁅J x, y⁆ + ⁅J y, x⁆) - ((2 * c - σ) • x + (-2 * a) • y) ∈ idealAJ J 𝔞 := by
    have h := (idealAJ J 𝔞).add_mem hbc.2.1 hbc.2.2.1
    have heq : (⁅J x, y⁆ - (c • x - a • y)) + (⁅J y, x⁆ - ((c - σ) • x - a • y)) =
        (⁅J x, y⁆ + ⁅J y, x⁆) - ((2 * c - σ) • x + (-2 * a) • y) := by module
    rwa [heq] at h
  obtain ⟨hxx0, hxx1⟩ := heval hadm.x_mem hadm.x_mem (h0s x) hxx_s
  obtain ⟨hyx0, hyx1⟩ := heval hadm.y_mem hadm.x_mem hJyJx (by rwa [add_comm ⁅J y, x⁆ ⁅J x, y⁆])
  obtain ⟨hxy0, hxy1⟩ := heval hadm.x_mem hadm.y_mem hJxJy hxy_s
  obtain ⟨hyy0, hyy1⟩ := heval hadm.y_mem hadm.y_mem (h0s y) hyy_s
  exact ⟨by rw [hxx0]; field_simp [sqrt_two_ne_zero]; push_cast; rw [hsq2]; ring,
    by rw [hxx1]; field_simp [sqrt_two_ne_zero]; push_cast; rw [hsq2]; ring,
    by rw [hyx0]; field_simp [sqrt_two_ne_zero]; push_cast; rw [hsq2]; ring,
    by rw [hyx1]; field_simp [sqrt_two_ne_zero]; push_cast; rw [hsq2]; ring,
    by rw [hxy0]; field_simp [sqrt_two_ne_zero]; push_cast; rw [hsq2]; ring,
    by rw [hxy1]; field_simp [sqrt_two_ne_zero]; push_cast; rw [hsq2]; ring,
    by rw [hyy0]; field_simp [sqrt_two_ne_zero]; push_cast; rw [hsq2]; ring,
    by rw [hyy1]; field_simp [sqrt_two_ne_zero]; push_cast; rw [hsq2]; ring⟩

/-- Helper expanding `ē (headIdx hn 0)` and `ē (headIdx hn 1)` in terms of `iotaZeroOne`. -/
private lemma conj_head_eq (hJ2 : J ∘ₗ J = -LinearMap.id) (hg : IsHermitianMetric J g)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y) :
    TauCeti.tmulConj L (e (headIdx hn 0)) = (Real.sqrt 2 : ℂ)⁻¹ • iotaZeroOne J x ∧
      TauCeti.tmulConj L (e (headIdx hn 1)) = (paramDeltaPrime J g x y : ℂ)⁻¹ •
        ((Real.sqrt 2 : ℂ)⁻¹ • iotaZeroOne J y +
          (Complex.I * (paramDelta J g x y : ℂ)) • ((Real.sqrt 2 : ℂ)⁻¹ • iotaZeroOne J x)) := by
  have h0 : TauCeti.tmulConj L (e (headIdx hn 0)) = (Real.sqrt 2 : ℂ)⁻¹ • iotaZeroOne J x := by
    rw [hadm.head_zero, map_smulₛₗ, map_inv₀, Complex.conj_ofReal, tmulConj_iotaOneZero]
  refine ⟨h0, ?_⟩
  rw [hadm.head_one hJ2 hg, map_smulₛₗ, map_sub, map_smulₛₗ, map_smulₛₗ, map_inv₀, map_inv₀,
    map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    tmulConj_iotaOneZero, h0]
  congr 1; module

/-- Formula $D^1_{11} = (b \delta + i a) / \sqrt{2}$. -/
theorem structD_head0_head0_head0
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    structD hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 0) =
      ((b : ℂ) * (paramDelta J g x y : ℂ) + Complex.I * (a : ℂ)) / (Real.sqrt 2 : ℂ) := by
  have hJ2 : J ∘ₗ J = -LinearMap.id := hJ.1
  change structD hJ2 hadm.isFrame _ _ _ = _
  rw [structD_def, (conj_head_eq hJ2 hg hadm).1, hadm.head_zero, smul_lie, lie_smul, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, (conjCoframe_bracket_xy hJ hJ2 hg hadm hbc).1]
  field_simp [sqrt_two_ne_zero]

/-- Formula $D^1_{21} = i b \delta' / \sqrt{2}$. -/
theorem structD_head0_head1_head0
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    structD hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 1) (headIdx hn 0) =
      (Complex.I * (b : ℂ) * (paramDeltaPrime J g x y : ℂ)) / (Real.sqrt 2 : ℂ) := by
  have hJ2 : J ∘ₗ J = -LinearMap.id := hJ.1
  change structD hJ2 hadm.isFrame _ _ _ = _
  rw [structD_def, (conj_head_eq hJ2 hg hadm).1, hadm.head_zero, smul_lie, lie_smul, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, (conjCoframe_bracket_xy hJ hJ2 hg hadm hbc).2.1]
  field_simp [sqrt_two_ne_zero]

/-- Formula $D^2_{11} = (-2 a \delta + i c + i b \delta^2) / (\sqrt{2} \delta')$. -/
theorem structD_head1_head0_head0
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    structD hJ.1 hadm.isFrame (headIdx hn 1) (headIdx hn 0) (headIdx hn 0) =
      (-2 * (a : ℂ) * (paramDelta J g x y : ℂ) + Complex.I * (c : ℂ) +
        Complex.I * (b : ℂ) * (paramDelta J g x y : ℂ) ^ 2) /
      ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ)) := by
  have hJ2 : J ∘ₗ J = -LinearMap.id := hJ.1
  change structD hJ2 hadm.isFrame _ _ _ = _
  obtain ⟨hxx0, _, hyx0, _⟩ := conjCoframe_bracket_xy hJ hJ2 hg hadm hbc
  rw [structD_def, (conj_head_eq hJ2 hg hadm).2, hadm.head_zero]
  simp only [smul_lie, lie_smul, add_lie, map_smul, map_add, smul_eq_mul, hyx0, hxx0]
  field_simp [hadm.paramDeltaPrime_complex_ne_zero hJ2 hg, sqrt_two_ne_zero]
  linear_combination (a : ℂ) * (paramDelta J g x y : ℂ) * Complex.I_sq

/-- Formula $D^2_{21} = -(b \delta + i a) / \sqrt{2}$. -/
theorem structD_head1_head1_head0
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    structD hJ.1 hadm.isFrame (headIdx hn 1) (headIdx hn 1) (headIdx hn 0) =
      -((b : ℂ) * (paramDelta J g x y : ℂ) + Complex.I * (a : ℂ)) / (Real.sqrt 2 : ℂ) := by
  have hJ2 : J ∘ₗ J = -LinearMap.id := hJ.1
  change structD hJ2 hadm.isFrame _ _ _ = _
  obtain ⟨_, hxx1, _, hyx1, _⟩ := conjCoframe_bracket_xy hJ hJ2 hg hadm hbc
  rw [structD_def, (conj_head_eq hJ2 hg hadm).2, hadm.head_zero]
  simp only [smul_lie, lie_smul, add_lie, map_smul, map_add, smul_eq_mul, hyx1, hxx1]
  field_simp [hadm.paramDeltaPrime_complex_ne_zero hJ2 hg, sqrt_two_ne_zero]
  linear_combination (b : ℂ) * (paramDelta J g x y : ℂ) * Complex.I_sq

/-- Formula $D^1_{12} = i(c - \sigma - b \delta^2) / (\sqrt{2} \delta')$. -/
theorem structD_head0_head0_head1
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    structD hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 1) =
      Complex.I * ((c : ℂ) - (σ : ℂ) - (b : ℂ) * (paramDelta J g x y : ℂ) ^ 2) /
        ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ)) := by
  have hJ2 : J ∘ₗ J = -LinearMap.id := hJ.1
  change structD hJ2 hadm.isFrame _ _ _ = _
  obtain ⟨hxx0, _, _, _, hxy0, _⟩ := conjCoframe_bracket_xy hJ hJ2 hg hadm hbc
  rw [structD_def, (conj_head_eq hJ2 hg hadm).1, hadm.head_one hJ2 hg, hadm.head_zero]
  simp only [smul_lie, lie_smul, lie_sub, map_smul, map_sub, smul_eq_mul, hxy0, hxx0]
  field_simp [hadm.paramDeltaPrime_complex_ne_zero hJ2 hg, sqrt_two_ne_zero]
  linear_combination -(a : ℂ) * (paramDelta J g x y : ℂ) * Complex.I_sq

/-- Formula $D^1_{22} = (b \delta - i a) / \sqrt{2}$. -/
theorem structD_head0_head1_head1
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    structD hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 1) (headIdx hn 1) =
      ((b : ℂ) * (paramDelta J g x y : ℂ) - Complex.I * (a : ℂ)) / (Real.sqrt 2 : ℂ) := by
  have hJ2 : J ∘ₗ J = -LinearMap.id := hJ.1
  change structD hJ2 hadm.isFrame _ _ _ = _
  obtain ⟨_, hxx1, _, _, _, hxy1, _⟩ := conjCoframe_bracket_xy hJ hJ2 hg hadm hbc
  rw [structD_def, (conj_head_eq hJ2 hg hadm).1, hadm.head_one hJ2 hg, hadm.head_zero]
  simp only [smul_lie, lie_smul, lie_sub, map_smul, map_sub, smul_eq_mul, hxy1, hxx1]
  field_simp [hadm.paramDeltaPrime_complex_ne_zero hJ2 hg, sqrt_two_ne_zero]
  linear_combination -(b : ℂ) * (paramDelta J g x y : ℂ) * Complex.I_sq

/-- Formula
$D^2_{12} = (i(c' + a \delta^2) + \delta(d' + b \delta^2 + \sigma)) / (\sqrt{2} \delta'^2)$. -/
theorem structD_head1_head0_head1
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    structD hJ.1 hadm.isFrame (headIdx hn 1) (headIdx hn 0) (headIdx hn 1) =
      (Complex.I * ((c' : ℂ) + (a : ℂ) * (paramDelta J g x y : ℂ) ^ 2) +
        (paramDelta J g x y : ℂ) * ((d' : ℂ) + (b : ℂ) * (paramDelta J g x y : ℂ) ^ 2 + (σ : ℂ))) /
      ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ) ^ 2) := by
  have hJ2 : J ∘ₗ J = -LinearMap.id := hJ.1
  change structD hJ2 hadm.isFrame _ _ _ = _
  obtain ⟨hxx0, _, hyx0, _, hxy0, _, hyy0, _⟩ := conjCoframe_bracket_xy hJ hJ2 hg hadm hbc
  rw [structD_def, (conj_head_eq hJ2 hg hadm).2, hadm.head_one hJ2 hg, hadm.head_zero]
  simp only [smul_lie, lie_smul, add_lie, lie_sub, map_smul, map_add, map_sub, smul_eq_mul,
    hyy0, hyx0, hxy0, hxx0]
  field_simp [hadm.paramDeltaPrime_complex_ne_zero hJ2 hg, sqrt_two_ne_zero]
  linear_combination
    (-(σ : ℂ) * (paramDelta J g x y : ℂ) - (b : ℂ) * (paramDelta J g x y : ℂ) ^ 3 -
      Complex.I * (a : ℂ) * (paramDelta J g x y : ℂ) ^ 2) * Complex.I_sq

/-- Formula $D^2_{22} = i(d' + b \delta^2) / (\sqrt{2} \delta')$. -/
theorem structD_head1_head1_head1
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    structD hJ.1 hadm.isFrame (headIdx hn 1) (headIdx hn 1) (headIdx hn 1) =
      Complex.I * ((d' : ℂ) + (b : ℂ) * (paramDelta J g x y : ℂ) ^ 2) /
        ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ)) := by
  have hJ2 : J ∘ₗ J = -LinearMap.id := hJ.1
  change structD hJ2 hadm.isFrame _ _ _ = _
  obtain ⟨_, hxx1, _, hyx1, _, hxy1, _, hyy1⟩ := conjCoframe_bracket_xy hJ hJ2 hg hadm hbc
  rw [structD_def, (conj_head_eq hJ2 hg hadm).2, hadm.head_one hJ2 hg, hadm.head_zero]
  simp only [smul_lie, lie_smul, add_lie, lie_sub, map_smul, map_add, map_sub, smul_eq_mul,
    hyy1, hyx1, hxy1, hxx1]
  field_simp [hadm.paramDeltaPrime_complex_ne_zero hJ2 hg, sqrt_two_ne_zero]
  linear_combination -(b : ℂ) * (paramDelta J g x y : ℂ) ^ 2 * Complex.I_sq

/-- Formula $C^1_{12} = -i \sigma / (\sqrt{2} \delta')$. -/
theorem structC_head0_head0_head1
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    structC hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 1) =
      -(Complex.I * (σ : ℂ)) / ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ)) := by
  rw [hadm.structC_head0_head1 hJ hg, hadm.structD_head1_head0_head0 hJ hg hbc,
    hadm.structD_head0_head0_head1 hJ hg hbc, hadm.structD_head0_head0_head0 hJ hg hbc, paramT_def]
  simp only [Complex.star_def, map_div₀, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal]
  field_simp [hadm.paramDeltaPrime_complex_ne_zero hJ.1 hg, sqrt_two_ne_zero]
  linear_combination -2 * (a : ℂ) * (paramDelta J g x y : ℂ) * Complex.I_mul_I

/-- Formula $C^2_{12} = 0$. -/
theorem structC_head1_head0_head1
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    structC hJ.1 hadm.isFrame (headIdx hn 1) (headIdx hn 0) (headIdx hn 1) = 0 := by
  rw [hadm.structC_head0_head1 hJ hg, hadm.structD_head1_head1_head0 hJ hg hbc,
    hadm.structD_head0_head1_head1 hJ hg hbc, hadm.structD_head0_head1_head0 hJ hg hbc, paramT_def]
  simp only [Complex.star_def, map_div₀, map_add, map_sub, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  field_simp [hadm.paramDeltaPrime_complex_ne_zero hJ.1 hg, sqrt_two_ne_zero]
  linear_combination -2 * (b : ℂ) * (paramDelta J g x y : ℂ) * Complex.I_mul_I

/-- Unified Jacobi commutator on the structure-constant matrices $D_1, D_2$. -/
private lemma sum_structD_comm_head0_head1 [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) (j l : Fin n) :
    ∑ r : Fin n, (structD hJ.1 hadm.isFrame r j (headIdx hn 0) *
          structD hJ.1 hadm.isFrame l r (headIdx hn 1) -
        structD hJ.1 hadm.isFrame r j (headIdx hn 1) *
          structD hJ.1 hadm.isFrame l r (headIdx hn 0)) =
      (Complex.I * (σ : ℂ) / ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ))) *
        structD hJ.1 hadm.isFrame l j (headIdx hn 0) := by
  have hjac := jacobi_structC_structD hJ hadm.isFrame (headIdx hn 0) j (headIdx hn 1) l
  have hC_sum : ∑ r : Fin n, structC hJ.1 hadm.isFrame r (headIdx hn 0) (headIdx hn 1) *
        structD hJ.1 hadm.isFrame l j r =
      -(Complex.I * (σ : ℂ) / ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ))) *
        structD hJ.1 hadm.isFrame l j (headIdx hn 0) := by
    rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn, Fin.sum_univ_two,
      Finset.sum_eq_zero fun r _ ↦ by rw [hadm.structD_tail_eq_zero hJ hcodim hJ𝔞 l j r, mul_zero],
      add_zero, hadm.structC_head0_head0_head1 hJ hg hbc,
      hadm.structC_head1_head0_head1 hJ hg hbc, zero_mul, add_zero]; ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hjac ⊢
  rw [hC_sum] at hjac
  have h1 : ∑ r : Fin n, structD hJ.1 hadm.isFrame l r (headIdx hn 0) *
      structD hJ.1 hadm.isFrame r j (headIdx hn 1) = ∑ r : Fin n,
      structD hJ.1 hadm.isFrame r j (headIdx hn 1) * structD hJ.1 hadm.isFrame l r (headIdx hn 0) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ r : Fin n, structD hJ.1 hadm.isFrame l r (headIdx hn 1) *
      structD hJ.1 hadm.isFrame r j (headIdx hn 0) = ∑ r : Fin n,
      structD hJ.1 hadm.isFrame r j (headIdx hn 0) * structD hJ.1 hadm.isFrame l r (headIdx hn 1) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1, h2] at hjac; linear_combination hjac

/-- Matrix Jacobi identity $[E_1, E_2] = \frac{i \sigma}{\sqrt{2} \delta'} E_1$.
-/
theorem commutator_blockE [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    blockE hn hJ.1 hadm.isFrame 0 * blockE hn hJ.1 hadm.isFrame 1 -
        blockE hn hJ.1 hadm.isFrame 1 * blockE hn hJ.1 hadm.isFrame 0 =
      (Complex.I * (σ : ℂ) / ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ))) •
        blockE hn hJ.1 hadm.isFrame 0 := by
  ext row col
  have h := hadm.sum_structD_comm_head0_head1 hJ hg hcodim hJ𝔞 hbc (headIdx hn row) (headIdx hn col)
  rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn,
    Finset.sum_eq_zero fun (r : Fin (n - 2)) _ ↦ by
      rw [hadm.structD_tail_head_head_eq_zero hJ hcodim hJ𝔞 r row 0,
        hadm.structD_tail_head_head_eq_zero hJ hcodim hJ𝔞 r row 1]; ring, add_zero] at h
  simpa only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, blockE_apply,
    Finset.sum_sub_distrib] using h

/-- Matrix Jacobi identity $[Y_1, Y_2] = \frac{i \sigma}{\sqrt{2} \delta'} Y_1$.
-/
theorem commutator_blockY [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    blockY hn hJ.1 hadm.isFrame 0 * blockY hn hJ.1 hadm.isFrame 1 -
        blockY hn hJ.1 hadm.isFrame 1 * blockY hn hJ.1 hadm.isFrame 0 =
      (Complex.I * (σ : ℂ) / ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ))) •
        blockY hn hJ.1 hadm.isFrame 0 := by
  ext r s
  have h := hadm.sum_structD_comm_head0_head1 hJ hg hcodim hJ𝔞 hbc (tailIdx hn r) (tailIdx hn s)
  rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn,
    Finset.sum_eq_zero fun α _ ↦ by
      rw [hadm.structD_tail_head_head_eq_zero hJ hcodim hJ𝔞 s α 1,
        hadm.structD_tail_head_head_eq_zero hJ hcodim hJ𝔞 s α 0]; ring, zero_add] at h
  simpa only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, blockY_apply,
    Finset.sum_sub_distrib] using h

/-- Matrix Jacobi identity
$V_1 E_2 + Y_1 V_2 - V_2 E_1 - Y_2 V_1 = \frac{i \sigma}{\sqrt{2} \delta'} V_1$. -/
theorem jacobi_blockV [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    blockV hn hJ.1 hadm.isFrame 0 * blockE hn hJ.1 hadm.isFrame 1 +
        blockY hn hJ.1 hadm.isFrame 0 * blockV hn hJ.1 hadm.isFrame 1 -
        blockV hn hJ.1 hadm.isFrame 1 * blockE hn hJ.1 hadm.isFrame 0 -
        blockY hn hJ.1 hadm.isFrame 1 * blockV hn hJ.1 hadm.isFrame 0 =
      (Complex.I * (σ : ℂ) / ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ))) •
        blockV hn hJ.1 hadm.isFrame 0 := by
  ext r col
  have h := hadm.sum_structD_comm_head0_head1 hJ hg hcodim hJ𝔞 hbc (tailIdx hn r) (headIdx hn col)
  rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn] at h
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    blockV_apply, blockE_apply, blockY_apply]
  simp only [Finset.sum_sub_distrib] at h; linear_combination h

/-- Unimodularity trace identity for $Y_1$:
$\mathrm{tr}(Y_1) = \overline{\mathrm{tr}(Y_1)}$. -/
theorem trace_blockY_zero_unimodular [FiniteDimensional ℝ L] [LieAlgebra.IsUnimodular ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    Matrix.trace (blockY hn hJ.1 hadm.isFrame 0) =
      star (Matrix.trace (blockY hn hJ.1 hadm.isFrame 0)) := by
  have hunim := (isUnimodular_iff_sum_structC_add_structD_eq_zero hJ hadm.isFrame).mp
    inferInstance (headIdx hn 0)
  rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn, Fin.sum_univ_two, structC_self,
    structC_skew, hadm.structC_head1_head0_head1 hJ hg hbc, neg_zero, zero_add, zero_add] at hunim
  have hhead : structD hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 0) +
      structD hJ.1 hadm.isFrame (headIdx hn 1) (headIdx hn 1) (headIdx hn 0) = 0 := by
    rw [hadm.structD_head0_head0_head0 hJ hg hbc, hadm.structD_head1_head1_head0 hJ hg hbc]; ring
  have htail : ∀ r : Fin (n - 2),
      structC hJ.1 hadm.isFrame (tailIdx hn r) (tailIdx hn r) (headIdx hn 0) +
        structD hJ.1 hadm.isFrame (tailIdx hn r) (tailIdx hn r) (headIdx hn 0) =
      blockY hn hJ.1 hadm.isFrame 0 r r - star (blockY hn hJ.1 hadm.isFrame 0 r r) := fun r ↦ by
    rw [structC_skew, hadm.structC_head0_tail hJ.1 hg, blockY_apply]; ring
  simp only [htail, Finset.sum_sub_distrib] at hunim
  simp only [Matrix.trace, Matrix.diag_apply, star_sum]
  linear_combination hunim - hhead

/-- Unimodularity trace identity:
$\mathrm{tr}(Y_2) - \overline{\mathrm{tr}(Y_2)} + 2 t \overline{\mathrm{tr}(Y_1)}
  = \frac{i}{\sqrt{2} \delta'} (2 \sigma - d' - c)$. -/
theorem trace_blockY_unimodular [FiniteDimensional ℝ L] [LieAlgebra.IsUnimodular ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞] (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' σ : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' σ) :
    Matrix.trace (blockY hn hJ.1 hadm.isFrame 1) -
        star (Matrix.trace (blockY hn hJ.1 hadm.isFrame 1)) +
        2 * paramT J g x y * star (Matrix.trace (blockY hn hJ.1 hadm.isFrame 0)) =
      (Complex.I / ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ))) *
        (2 * (σ : ℂ) - (d' : ℂ) - (c : ℂ)) := by
  have hunim := (isUnimodular_iff_sum_structC_add_structD_eq_zero hJ hadm.isFrame).mp
    inferInstance (headIdx hn 1)
  rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn, Fin.sum_univ_two, structC_self] at hunim
  have hhead : (structC hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 1) +
        structD hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 1)) +
      (0 + structD hJ.1 hadm.isFrame (headIdx hn 1) (headIdx hn 1) (headIdx hn 1)) =
      -(Complex.I / ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ))) *
        (2 * (σ : ℂ) - (d' : ℂ) - (c : ℂ)) := by
    rw [hadm.structC_head0_head0_head1 hJ hg hbc, hadm.structD_head0_head0_head1 hJ hg hbc,
      hadm.structD_head1_head1_head1 hJ hg hbc]; ring
  have htail : ∀ r : Fin (n - 2),
      structC hJ.1 hadm.isFrame (tailIdx hn r) (tailIdx hn r) (headIdx hn 1) +
        structD hJ.1 hadm.isFrame (tailIdx hn r) (tailIdx hn r) (headIdx hn 1) =
      blockY hn hJ.1 hadm.isFrame 1 r r - star (blockY hn hJ.1 hadm.isFrame 1 r r) +
        2 * paramT J g x y * star (blockY hn hJ.1 hadm.isFrame 0 r r) := fun r ↦ by
    rw [structC_skew, hadm.structC_head1_tail hJ.1 hg, blockY_apply, blockY_apply]; ring
  rw [hhead] at hunim
  simp only [htail, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hunim
  simp only [Matrix.trace, Matrix.diag_apply, star_sum]
  linear_combination hunim

end IsAdmissibleFrame

end BlocksAndBracketConstants

end
end Papers.arxiv_2410_04791
