module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyes Aberaouze, Mohamed Boucetta,
   "Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left
   invariant Lorentzian metric", arXiv:2402.16381, https://arxiv.org/abs/2402.16381. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Algebra.Lie.Pi
public import Papers.arxiv_2402_16381.CodazziDefs

/-!
# Preliminary Bracket Systems for Lorentzian Codazzi Operators

Preliminary trilinear Lie-bracket characterizations of `g`-self-adjoint Codazzi operators on a
finite-dimensional real Lorentzian Lie algebra across all four O'Neill normal-form eigenspace
decompositions (`{Diag}`, `{n-2, z\bar{z}}`, `{n, a2}`, and `{n, a3}`), together with a concrete
6-dimensional Lorentzian Lie algebra counterexample to the `u_j ∈ \mathfrak{h}_k` misprint in
item 2 of the `{n, a3}` preliminary proposition.

## Main declarations

* `Papers.arxiv_2402_16381.codazzi_h_block_iff`: algebraic equivalence of the trilinear Codazzi
  bracket identity on a direct sum of eigenspaces with distinct real eigenvalues.
* `Papers.arxiv_2402_16381.isCodazziOp_diag_iff`: diagonal Codazzi characterization.
* `Papers.arxiv_2402_16381.IsZZEigenspaceDecomp.lie_span_subset_iSup_iff`: equivalence between
  `[span{e, eb}, span{e, eb}] ⊆ ⨆ i, H i` and `g ⁅e, eb⁆ e = 0 ∧ g ⁅e, eb⁆ eb = 0`.
* `Papers.arxiv_2402_16381.isCodazziOp_zz_prelim_iff`: preliminary 9-equation system for
  Codazzi operators of type `{n-2, z\bar{z}}`.
* `Papers.arxiv_2402_16381.isCodazziOp_a2_prelim_iff`: preliminary 9-equation system for
  Codazzi operators of type `{n, a2}`.
* `Papers.arxiv_2402_16381.isCodazziOp_a3_prelim_iff`: preliminary 24-equation system for
  Codazzi operators of type `{n, a3}` (with `u_j ∈ H j` in item 2).
* `Papers.arxiv_2402_16381.counterexample_prop_a3_item2_typo`: concrete 6-dimensional Lorentzian
  Lie algebra on `𝔰𝔩(2, ℝ) × (Fin 3 → 𝔰𝔬(2))` satisfying items 1, 3, 4 and the literal
  `u_j ∈ H k` condition in item 2, yet not satisfying `IsCodazziOp`.

## Source correspondence

* `main.tex` (`arXiv:2402.16381v1`), Section 2: Propositions
  `\ref{diag}`, `\ref{zz}`, `\ref{a2}`, `\ref{a3}`, and Appendix 7.1–7.5.

## Formalization Notes

* In `main.tex:506` (Proposition `\ref{a3}`, item 2), the membership `u_j \in \mathfrak{h}_k` is a
  typographical slip for `u_j \in \mathfrak{h}_j` (cf. `main.tex:394`, `409`, `462`, `880`).
  `counterexample_prop_a3_item2_typo` exhibits a 6-dimensional Lorentzian Lie algebra where the
  literal `u_j \in \mathfrak{h}_k` statement holds alongside items 1, 3, and 4 while `A` fails to
  be a Codazzi operator.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16381

/-! ### 1. Diagonal Eigenspace Block and Proposition `diag` -/

section DiagBlock

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Across a family of eigenspaces `H i` of `A` with pairwise distinct eigenvalues `α i`, the
trilinear Codazzi bracket equation holds on all triples from `⋃ i, H i` if and only if each `H i`
has orthogonal self-brackets against `H j` (`i ≠ j`) with skew-symmetric adjoint action, and
distinct triples satisfy the quadratic eigenvalue relation. -/
theorem codazzi_h_block_iff {g : LinearMap.BilinForm ℝ L} {A : L →ₗ[ℝ] L} {ι : Type*}
    {H : ι → Submodule ℝ L} {α : ι → ℝ} (hα : Function.Injective α)
    (hAH : ∀ i, ∀ u ∈ H i, A u = α i • u) :
    (∀ i j k, ∀ u ∈ H i, ∀ v ∈ H j, ∀ w ∈ H k, codazziBracketEq g A u v w) ↔
      (∀ i j, i ≠ j → ∀ u ∈ H i, ∀ v ∈ H i, ∀ w ∈ H j,
        g ⁅u, v⁆ w = 0 ∧ g ⁅w, u⁆ v + g ⁅w, v⁆ u = 0) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u_i ∈ H i, ∀ u_j ∈ H j, ∀ u_k ∈ H k,
        (α i - α j) ^ 2 * g ⁅u_j, u_k⁆ u_i + (α j - α k) ^ 2 * g ⁅u_j, u_i⁆ u_k = 0) := by
  refine ⟨fun h ↦ ⟨fun i j hij u hu v hv w hw ↦ ?_,
      fun i j k hij hjk hik u_i hu_i u_j hu_j u_k hu_k ↦ ?_⟩,
    fun ⟨h1, h2⟩ i j k u hu v hv w hw ↦ ?_⟩
  · have hne : α j - α i ≠ 0 := sub_ne_zero.mpr (hα.ne hij.symm)
    have hne' : α i - α j ≠ 0 := sub_ne_zero.mpr (hα.ne hij)
    have eq1 := (codazziBracketEq_eig_eig_eig (hAH i u hu) (hAH i v hv) (hAH j w hw)).mp
      (h i i j u hu v hv w hw)
    have huv0 : g ⁅u, v⁆ w = 0 :=
      (mul_eq_zero.mp (show (α j - α i) * g ⁅u, v⁆ w = 0 by linarith)).resolve_left hne
    have eq2 := (codazziBracketEq_eig_eig_eig (hAH j w hw) (hAH i u hu) (hAH i v hv)).mp
      (h j i i w hw u hu v hv)
    rw [huv0] at eq2
    refine ⟨huv0, (mul_eq_zero.mp (show (α i - α j) * (g ⁅w, u⁆ v + g ⁅w, v⁆ u) = 0 by
      linarith)).resolve_left hne'⟩
  · have ek := (codazziBracketEq_eig_eig_eig (hAH i u_i hu_i) (hAH j u_j hu_j)
      (hAH k u_k hu_k)).mp (h i j k u_i hu_i u_j hu_j u_k hu_k)
    have ei := (codazziBracketEq_eig_eig_eig (hAH j u_j hu_j) (hAH k u_k hu_k)
      (hAH i u_i hu_i)).mp (h j k i u_j hu_j u_k hu_k u_i hu_i)
    rw [← lie_skew u_i u_k, map_neg, LinearMap.neg_apply] at ek
    rw [← lie_skew u_j u_i, map_neg, LinearMap.neg_apply] at ei ⊢
    linear_combination (1 / 2) * (α i - α j) * ei + (1 / 2) * (α j - α k) * ek
  · rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne i k with rfl | hik
      · exact codazziBracketEq_eig_same (hAH i u hu) (hAH i v hv) (hAH i w hw)
      · rw [codazziBracketEq_eig_eig_eig (hAH i u hu) (hAH i v hv) (hAH k w hw),
          (h1 i k hik u hu v hv w hw).1]
        ring
    · rcases eq_or_ne j k with rfl | hjk
      · rw [codazziBracketEq_eig_eig_eig (hAH i u hu) (hAH j v hv) (hAH j w hw)]
        have ⟨hvw0, hsum⟩ := h1 j i hij.symm v hv w hw u hu
        rw [hvw0]
        linear_combination (α j - α i) * hsum
      · rcases eq_or_ne i k with rfl | hik
        · rw [codazziBracketEq_swap,
            codazziBracketEq_eig_eig_eig (hAH j v hv) (hAH i u hu) (hAH i w hw)]
          have ⟨huw0, hsum⟩ := h1 i j hij u hu w hw v hv
          rw [huw0]
          linear_combination (α i - α j) * hsum
        · rw [codazziBracketEq_eig_eig_eig (hAH i u hu) (hAH j v hv) (hAH k w hw)]
          have hsq : (α i - α j) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (hα.ne hij))
          have c1 := h2 i j k hij hjk hik u hu v hv w hw
          have c2 := h2 k i j hik.symm hij hjk.symm w hw u hu v hv
          rw [← lie_skew v u, map_neg, LinearMap.neg_apply] at c1
          suffices (α i - α j) ^ 2 * ((2 * α k - α i - α j) * g ⁅u, v⁆ w -
              (α i - α j) * (g ⁅v, w⁆ u + g ⁅u, w⁆ v)) = 0 by
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hsq)
          linear_combination -(α i - α j) * c1 - (α i - α j) * c2

/-- A `g`-self-adjoint operator `A` admitting a diagonal eigenspace decomposition `L = ⨁_i H_i`
with distinct eigenvalues `α i` is a Codazzi operator if and only if each eigenspace has
`g`-orthogonal self-brackets with skew-symmetric adjoint action on complementary eigenspaces and
all triples of distinct eigenspaces satisfy the quadratic eigenvalue relation. -/
theorem isCodazziOp_diag_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hnd : g.Nondegenerate) {A : L →ₗ[ℝ] L} {ι : Type*} {H : ι → Submodule ℝ L} {α : ι → ℝ}
    (hD : IsDiagEigenspaceDecomp g A H α) :
    IsCodazziOp g hnd A ↔
      (∀ i j, i ≠ j → ∀ u ∈ H i, ∀ v ∈ H i, ∀ w ∈ H j,
        g ⁅u, v⁆ w = 0 ∧ g ⁅w, u⁆ v + g ⁅w, v⁆ u = 0) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u_i ∈ H i, ∀ u_j ∈ H j, ∀ u_k ∈ H k,
        (α i - α j) ^ 2 * g ⁅u_j, u_k⁆ u_i + (α j - α k) ^ 2 * g ⁅u_j, u_i⁆ u_k = 0) := by
  rw [isDiagEigenspaceDecomp_iff] at hD
  rcases hD with ⟨hSA, hα, htop, hAH⟩
  rw [isCodazziOp_iff_forall_codazziBracketEq hnd hSA, forall_codazziBracketEq_iff_iSup htop,
    codazzi_h_block_iff hα hAH]

end DiagBlock

/-! ### 2. Shifted-Eigenvalue Reduction Lemmas -/

section ShiftReductions

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem codazzi_shift_l {g : LinearMap.BilinForm ℝ L} {A : L →ₗ[ℝ] L}
    {x y z x' y' z' : L} {a : ℝ}
    (hx : A x = x' + a • x) (hy : A y = y' + a • y) (hz : A z = z' + a • z) :
    codazziBracketEq g A x y z ↔
      2 * g ⁅x, y⁆ z' - g ⁅x', y⁆ z - g ⁅x, y'⁆ z =
        g ⁅y, z⁆ x' - g ⁅y', z⁆ x + g ⁅x', z⁆ y - g ⁅x, z⁆ y' := by
  rw [codazziBracketEq_iff, hx, hy, hz]
  simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem codazzi_shift_hl0 {g : LinearMap.BilinForm ℝ L} {A : L →ₗ[ℝ] L}
    {u v x x' : L} {α β a : ℝ}
    (hu : A u = α • u) (hv : A v = β • v) (hx : A x = x' + a • x) :
    codazziBracketEq g A u v x ↔
      2 * g ⁅u, v⁆ x' + (2 * a - α - β) * g ⁅u, v⁆ x +
        (β - α) * g ⁅u, x⁆ v + (β - α) * g ⁅v, x⁆ u = 0 := by
  rw [codazziBracketEq_iff, hu, hv, hx]
  simp only [smul_lie, lie_smul, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem codazzi_shift_hl1 {g : LinearMap.BilinForm ℝ L} {A : L →ₗ[ℝ] L}
    {u x v x' : L} {α β a : ℝ}
    (hu : A u = α • u) (hx : A x = x' + a • x) (hv : A v = β • v) :
    codazziBracketEq g A u x v ↔
      -g ⁅u, x'⁆ v - g ⁅v, x'⁆ u + (2 * β - α - a) * g ⁅u, x⁆ v +
        (a - α) * g ⁅x, v⁆ u + (a - α) * g ⁅u, v⁆ x + g ⁅u, v⁆ x' = 0 := by
  rw [codazziBracketEq_iff, hu, hx, hv]
  simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [← lie_skew x' v, map_neg, LinearMap.neg_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem codazzi_shift_lh0 {g : LinearMap.BilinForm ℝ L} {A : L →ₗ[ℝ] L}
    {x y u x' y' : L} {α a : ℝ}
    (hx : A x = x' + a • x) (hy : A y = y' + a • y) (hu : A u = α • u) :
    codazziBracketEq g A x y u ↔
      (2 * α - 2 * a) * g ⁅x, y⁆ u - g ⁅x', y⁆ u - g ⁅x, y'⁆ u -
        g ⁅y, u⁆ x' + g ⁅y', u⁆ x - g ⁅x', u⁆ y + g ⁅x, u⁆ y' = 0 := by
  rw [codazziBracketEq_iff, hx, hy, hu]
  simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem codazzi_shift_lh1 {g : LinearMap.BilinForm ℝ L} {A : L →ₗ[ℝ] L}
    {x u z x' z' : L} {α a : ℝ}
    (hx : A x = x' + a • x) (hu : A u = α • u) (hz : A z = z' + a • z) :
    codazziBracketEq g A x u z ↔
      2 * g ⁅x, u⁆ z' + (a - α) * g ⁅x, u⁆ z - g ⁅x', u⁆ z +
        g ⁅z, u⁆ x' + (a - α) * g ⁅z, u⁆ x - g ⁅x', z⁆ u + (α - a) * g ⁅x, z⁆ u = 0 := by
  rw [codazziBracketEq_iff, hx, hu, hz]
  simp only [add_lie, smul_lie, lie_smul, ← lie_skew u z, map_add, map_smul, map_neg,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem forall_mem_and_iff₁ {ι : Type*} {H : ι → Submodule ℝ L}
    {P Q R : ι → L → Prop} (step : ∀ i, ∀ u ∈ H i, P i u ∧ Q i u ↔ R i u) :
    ((∀ i, ∀ u ∈ H i, P i u) ∧ (∀ i, ∀ u ∈ H i, Q i u)) ↔ ∀ i, ∀ u ∈ H i, R i u :=
  ⟨fun ⟨h0, h1⟩ i u hu ↦ (step i u hu).mp ⟨h0 i u hu, h1 i u hu⟩,
    fun h ↦ ⟨fun i u hu ↦ ((step i u hu).mpr (h i u hu)).1,
      fun i u hu ↦ ((step i u hu).mpr (h i u hu)).2⟩⟩

private theorem forall_mem_and_iff₂ {ι : Type*} {H : ι → Submodule ℝ L}
    {P Q R : ι → ι → L → L → Prop}
    (step : ∀ i j, ∀ u ∈ H i, ∀ v ∈ H j, P i j u v ∧ Q i j u v ↔ R i j u v) :
    ((∀ i j, ∀ u ∈ H i, ∀ v ∈ H j, P i j u v) ∧ (∀ i j, ∀ u ∈ H i, ∀ v ∈ H j, Q i j u v)) ↔
      ∀ i j, ∀ u ∈ H i, ∀ v ∈ H j, R i j u v :=
  ⟨fun ⟨h0, h1⟩ i j u hu v hv ↦ (step i j u hu v hv).mp ⟨h0 i j u hu v hv, h1 i j u hu v hv⟩,
    fun h ↦ ⟨fun i j u hu v hv ↦ ((step i j u hu v hv).mpr (h i j u hu v hv)).1,
      fun i j u hu v hv ↦ ((step i j u hu v hv).mpr (h i j u hu v hv)).2⟩⟩

private theorem combine_five_blocks_iff {B₁ B₂ L₀ L₁ HL₀ HL₁ HL₂ LH₀ LH₁ LH₂ : Prop}
    (h_l : L₀ ↔ L₁) (h_hl : HL₀ ∧ HL₁ ↔ HL₂) (h_lh : LH₀ ∧ LH₁ ↔ LH₂) :
    ((B₁ ∧ B₂) ∧ L₀ ∧ HL₀ ∧ HL₁ ∧ LH₀ ∧ LH₁) ↔ B₁ ∧ B₂ ∧ L₁ ∧ HL₂ ∧ LH₂ :=
  ⟨fun ⟨⟨b1, b2⟩, l, hl0, hl1, lh0, lh1⟩ ↦
      ⟨b1, b2, h_l.mp l, h_hl.mp ⟨hl0, hl1⟩, h_lh.mp ⟨lh0, lh1⟩⟩,
    fun ⟨b1, b2, l, hl, lh⟩ ↦
      ⟨⟨b1, b2⟩, h_l.mpr l, (h_hl.mpr hl).1, (h_hl.mpr hl).2, (h_lh.mpr lh).1, (h_lh.mpr lh).2⟩⟩

end ShiftReductions

/-! ### 3. Preliminary System for Type `{n-2, z\bar{z}}` -/

section ZZPrelim

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- For a `{n-2, z\bar{z}}` eigenspace decomposition under a symmetric bilinear form `g`, the
brackets of `span ℝ {e, eb}` land in `⨆ i, H i` if and only if `g ⁅e, eb⁆ e = 0` and
`g ⁅e, eb⁆ eb = 0`. -/
theorem IsZZEigenspaceDecomp.lie_span_subset_iSup_iff {g : LinearMap.BilinForm ℝ L}
    {A : L →ₗ[ℝ] L} {ι : Type*} {H : ι → Submodule ℝ L} {e eb : L} {α : ι → ℝ} {a b : ℝ}
    (hD : IsZZEigenspaceDecomp g A H e eb α a b) (hg : g.IsSymm) :
    (∀ x ∈ Submodule.span ℝ {e, eb}, ∀ y ∈ Submodule.span ℝ {e, eb}, ⁅x, y⁆ ∈ ⨆ i, H i) ↔
      g ⁅e, eb⁆ e = 0 ∧ g ⁅e, eb⁆ eb = 0 := by
  rw [← hD.mem_iSup_iff hg ⁅e, eb⁆]
  refine ⟨fun h ↦ h e (Submodule.subset_span (by simp)) eb (Submodule.subset_span (by simp)),
    fun h x hx y hy ↦ ?_⟩
  obtain ⟨c₁, d₁, rfl⟩ := Submodule.mem_span_pair.mp hx
  obtain ⟨c₂, d₂, rfl⟩ := Submodule.mem_span_pair.mp hy
  have heba : ⁅eb, e⁆ = -⁅e, eb⁆ := (lie_skew eb e).symm
  have hcalc : ⁅c₁ • e + d₁ • eb, c₂ • e + d₂ • eb⁆ = (c₁ * d₂ - d₁ * c₂) • ⁅e, eb⁆ := by
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, heba, smul_zero, add_zero, zero_add,
      smul_neg]
    module
  rw [hcalc]
  exact Submodule.smul_mem _ _ h

/-- Preliminary characterization of a Codazzi operator `A` of type `{n-2, z\bar{z}}` on a
Lorentzian Lie algebra `(L, g)` in terms of the diagonal block conditions, `[span{e, eb},
span{e, eb}] ⊆ ⨆ i, H i`, and the 9 linear bracket equations mixing `H i` and `{e, eb}`. -/
theorem isCodazziOp_zz_prelim_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {A : L →ₗ[ℝ] L} {ι : Type*} {H : ι → Submodule ℝ L}
    {e eb : L} {α : ι → ℝ} {a b : ℝ} (hD : IsZZEigenspaceDecomp g A H e eb α a b) :
    IsCodazziOp g hg.nondegenerate A ↔
      (∀ i j, i ≠ j → ∀ u ∈ H i, ∀ v ∈ H i, ∀ w ∈ H j,
        g ⁅u, v⁆ w = 0 ∧ g ⁅w, u⁆ v + g ⁅w, v⁆ u = 0) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u_i ∈ H i, ∀ u_j ∈ H j, ∀ u_k ∈ H k,
        (α i - α j) ^ 2 * g ⁅u_j, u_k⁆ u_i + (α j - α k) ^ 2 * g ⁅u_j, u_i⁆ u_k = 0) ∧
      (∀ x ∈ Submodule.span ℝ {e, eb}, ∀ y ∈ Submodule.span ℝ {e, eb}, ⁅x, y⁆ ∈ ⨆ i, H i) ∧
      (∀ i j, ∀ u_i ∈ H i, ∀ v_j ∈ H j,
        (2 * a - α i - α j) * g ⁅u_i, v_j⁆ e - 2 * b * g ⁅u_i, v_j⁆ eb +
          (α j - α i) * g ⁅u_i, e⁆ v_j + (α j - α i) * g ⁅v_j, e⁆ u_i = 0 ∧
        2 * b * g ⁅u_i, v_j⁆ e + (2 * a - α i - α j) * g ⁅u_i, v_j⁆ eb +
          (α j - α i) * g ⁅u_i, eb⁆ v_j + (α j - α i) * g ⁅v_j, eb⁆ u_i = 0 ∧
        (2 * α j - α i - a) * g ⁅u_i, e⁆ v_j + b * g ⁅u_i, eb⁆ v_j +
          (a - α i) * g ⁅e, v_j⁆ u_i - b * g ⁅eb, v_j⁆ u_i +
          (a - α i) * g ⁅u_i, v_j⁆ e - b * g ⁅u_i, v_j⁆ eb = 0 ∧
        (2 * α j - α i - a) * g ⁅u_i, eb⁆ v_j - b * g ⁅u_i, e⁆ v_j +
          (a - α i) * g ⁅eb, v_j⁆ u_i + b * g ⁅e, v_j⁆ u_i +
          (a - α i) * g ⁅u_i, v_j⁆ eb + b * g ⁅u_i, v_j⁆ e = 0) ∧
      (∀ i, ∀ u_i ∈ H i,
        (α i - a) * g ⁅e, eb⁆ u_i + b * g ⁅eb, u_i⁆ eb + b * g ⁅e, u_i⁆ e = 0 ∧
        2 * (a - α i) * g ⁅e, u_i⁆ e - 3 * b * g ⁅e, u_i⁆ eb +
          b * g ⁅eb, u_i⁆ e - b * g ⁅e, eb⁆ u_i = 0 ∧
        2 * (a - α i) * g ⁅eb, u_i⁆ eb + 3 * b * g ⁅eb, u_i⁆ e -
          b * g ⁅e, u_i⁆ eb - b * g ⁅e, eb⁆ u_i = 0 ∧
        2 * b * g ⁅e, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ eb +
          (a - α i) * g ⁅eb, u_i⁆ e + (α i - a) * g ⁅e, eb⁆ u_i = 0 ∧
        (a - α i) * g ⁅eb, u_i⁆ e - 2 * b * g ⁅eb, u_i⁆ eb +
          (a - α i) * g ⁅e, u_i⁆ eb + (a - α i) * g ⁅e, eb⁆ u_i = 0) := by
  have hD' := hD
  rw [isZZEigenspaceDecomp_iff] at hD'
  rcases hD' with ⟨hSA, hb, hα, htop, -, -, -, -, hAH, hAe0, hAeb⟩
  have hAe : A e = (-b) • eb + a • e := by rw [hAe0, neg_smul]; abel
  rw [isCodazziOp_iff_forall_codazziBracketEq hg.nondegenerate hSA,
    forall_codazziBracketEq_iff_pair htop, codazzi_h_block_iff hα hAH,
    hD.lie_span_subset_iSup_iff hg.symm]
  have hbe : ⁅eb, e⁆ = -⁅e, eb⁆ := (lie_skew eb e).symm
  have h_l : (codazziBracketEq g A e eb e ∧ codazziBracketEq g A e eb eb) ↔
      g ⁅e, eb⁆ e = 0 ∧ g ⁅e, eb⁆ eb = 0 := by
    rw [codazzi_shift_l hAe hAeb hAe, codazzi_shift_l hAe hAeb hAeb]
    simp only [smul_lie, lie_smul, lie_self, hbe, map_smul, map_neg, map_zero,
      LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.zero_apply, smul_eq_mul]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨he, heb⟩ ↦ ⟨by rw [heb]; ring, by rw [he]; ring⟩⟩
    · exact (mul_eq_zero.mp (show b * g ⁅e, eb⁆ e = 0 by linarith)).resolve_left hb
    · exact (mul_eq_zero.mp (show b * g ⁅e, eb⁆ eb = 0 by linarith)).resolve_left hb
  have h_hl : ((∀ i j, ∀ u ∈ H i, ∀ v ∈ H j,
        codazziBracketEq g A u v e ∧ codazziBracketEq g A u v eb) ∧
      (∀ i j, ∀ u ∈ H i, ∀ w ∈ H j,
        codazziBracketEq g A u e w ∧ codazziBracketEq g A u eb w)) ↔
      ∀ i j, ∀ u_i ∈ H i, ∀ v_j ∈ H j,
        (2 * a - α i - α j) * g ⁅u_i, v_j⁆ e - 2 * b * g ⁅u_i, v_j⁆ eb +
          (α j - α i) * g ⁅u_i, e⁆ v_j + (α j - α i) * g ⁅v_j, e⁆ u_i = 0 ∧
        2 * b * g ⁅u_i, v_j⁆ e + (2 * a - α i - α j) * g ⁅u_i, v_j⁆ eb +
          (α j - α i) * g ⁅u_i, eb⁆ v_j + (α j - α i) * g ⁅v_j, eb⁆ u_i = 0 ∧
        (2 * α j - α i - a) * g ⁅u_i, e⁆ v_j + b * g ⁅u_i, eb⁆ v_j +
          (a - α i) * g ⁅e, v_j⁆ u_i - b * g ⁅eb, v_j⁆ u_i +
          (a - α i) * g ⁅u_i, v_j⁆ e - b * g ⁅u_i, v_j⁆ eb = 0 ∧
        (2 * α j - α i - a) * g ⁅u_i, eb⁆ v_j - b * g ⁅u_i, e⁆ v_j +
          (a - α i) * g ⁅eb, v_j⁆ u_i + b * g ⁅e, v_j⁆ u_i +
          (a - α i) * g ⁅u_i, v_j⁆ eb + b * g ⁅u_i, v_j⁆ e = 0 := by
    have step (i j : ι) (u : L) (hu : u ∈ H i) (v : L) (hv : v ∈ H j) :
        ((codazziBracketEq g A u v e ∧ codazziBracketEq g A u v eb) ∧
          (codazziBracketEq g A u e v ∧ codazziBracketEq g A u eb v)) ↔
        ((2 * a - α i - α j) * g ⁅u, v⁆ e - 2 * b * g ⁅u, v⁆ eb +
            (α j - α i) * g ⁅u, e⁆ v + (α j - α i) * g ⁅v, e⁆ u = 0 ∧
          2 * b * g ⁅u, v⁆ e + (2 * a - α i - α j) * g ⁅u, v⁆ eb +
            (α j - α i) * g ⁅u, eb⁆ v + (α j - α i) * g ⁅v, eb⁆ u = 0 ∧
          (2 * α j - α i - a) * g ⁅u, e⁆ v + b * g ⁅u, eb⁆ v +
            (a - α i) * g ⁅e, v⁆ u - b * g ⁅eb, v⁆ u +
            (a - α i) * g ⁅u, v⁆ e - b * g ⁅u, v⁆ eb = 0 ∧
          (2 * α j - α i - a) * g ⁅u, eb⁆ v - b * g ⁅u, e⁆ v +
            (a - α i) * g ⁅eb, v⁆ u + b * g ⁅e, v⁆ u +
            (a - α i) * g ⁅u, v⁆ eb + b * g ⁅u, v⁆ e = 0) := by
      rw [codazzi_shift_hl0 (hAH i u hu) (hAH j v hv) hAe,
        codazzi_shift_hl0 (hAH i u hu) (hAH j v hv) hAeb,
        codazzi_shift_hl1 (hAH i u hu) hAe (hAH j v hv),
        codazzi_shift_hl1 (hAH i u hu) hAeb (hAH j v hv)]
      simp only [lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
        ← lie_skew v eb, ← lie_skew v e, map_neg, LinearMap.neg_apply]
      exact ⟨fun ⟨⟨e1, e2⟩, e3, e4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
        fun ⟨c1, c2, c3, c4⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
    exact forall_mem_and_iff₂ step
  have h_lh : ((∀ i, ∀ w ∈ H i, codazziBracketEq g A e eb w) ∧
      (∀ i, ∀ v ∈ H i, codazziBracketEq g A e v e ∧ codazziBracketEq g A e v eb ∧
        codazziBracketEq g A eb v e ∧ codazziBracketEq g A eb v eb)) ↔
      ∀ i, ∀ u_i ∈ H i,
        (α i - a) * g ⁅e, eb⁆ u_i + b * g ⁅eb, u_i⁆ eb + b * g ⁅e, u_i⁆ e = 0 ∧
        2 * (a - α i) * g ⁅e, u_i⁆ e - 3 * b * g ⁅e, u_i⁆ eb +
          b * g ⁅eb, u_i⁆ e - b * g ⁅e, eb⁆ u_i = 0 ∧
        2 * (a - α i) * g ⁅eb, u_i⁆ eb + 3 * b * g ⁅eb, u_i⁆ e -
          b * g ⁅e, u_i⁆ eb - b * g ⁅e, eb⁆ u_i = 0 ∧
        2 * b * g ⁅e, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ eb +
          (a - α i) * g ⁅eb, u_i⁆ e + (α i - a) * g ⁅e, eb⁆ u_i = 0 ∧
        (a - α i) * g ⁅eb, u_i⁆ e - 2 * b * g ⁅eb, u_i⁆ eb +
          (a - α i) * g ⁅e, u_i⁆ eb + (a - α i) * g ⁅e, eb⁆ u_i = 0 := by
    have step (i : ι) (u : L) (hu : u ∈ H i) :
        (codazziBracketEq g A e eb u ∧ (codazziBracketEq g A e u e ∧ codazziBracketEq g A e u eb ∧
          codazziBracketEq g A eb u e ∧ codazziBracketEq g A eb u eb)) ↔
        ((α i - a) * g ⁅e, eb⁆ u + b * g ⁅eb, u⁆ eb + b * g ⁅e, u⁆ e = 0 ∧
          2 * (a - α i) * g ⁅e, u⁆ e - 3 * b * g ⁅e, u⁆ eb +
            b * g ⁅eb, u⁆ e - b * g ⁅e, eb⁆ u = 0 ∧
          2 * (a - α i) * g ⁅eb, u⁆ eb + 3 * b * g ⁅eb, u⁆ e -
            b * g ⁅e, u⁆ eb - b * g ⁅e, eb⁆ u = 0 ∧
          2 * b * g ⁅e, u⁆ e + (a - α i) * g ⁅e, u⁆ eb +
            (a - α i) * g ⁅eb, u⁆ e + (α i - a) * g ⁅e, eb⁆ u = 0 ∧
          (a - α i) * g ⁅eb, u⁆ e - 2 * b * g ⁅eb, u⁆ eb +
            (a - α i) * g ⁅e, u⁆ eb + (a - α i) * g ⁅e, eb⁆ u = 0) := by
      rw [codazzi_shift_lh0 hAe hAeb (hAH i u hu),
        codazzi_shift_lh1 hAe (hAH i u hu) hAe,
        codazzi_shift_lh1 hAe (hAH i u hu) hAeb,
        codazzi_shift_lh1 hAeb (hAH i u hu) hAe,
        codazzi_shift_lh1 hAeb (hAH i u hu) hAeb]
      simp only [smul_lie, lie_smul, lie_self, hbe, map_smul, map_neg, map_zero,
        LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.zero_apply, smul_eq_mul]
      exact ⟨fun ⟨e5, e6, e8, e9, e7⟩ ↦
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
        fun ⟨c5, c6, c7, c8, c9⟩ ↦
          ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
    exact forall_mem_and_iff₁ step
  exact combine_five_blocks_iff h_l h_hl h_lh

end ZZPrelim

/-! ### 4. Preliminary System for Type `{n, a2}` -/

section A2Prelim

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Preliminary characterization of a Codazzi operator `A` of type `{n, a2}` (`A e = a • e`,
`A eb = e + a • eb`) on a Lorentzian Lie algebra `(L, g)` in terms of the diagonal block
conditions, `g ⁅e, eb⁆ e = 0`, and the 9 linear bracket equations mixing `H i` and `{e, eb}`. -/
theorem isCodazziOp_a2_prelim_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {A : L →ₗ[ℝ] L} {ι : Type*} {H : ι → Submodule ℝ L}
    {e eb : L} {α : ι → ℝ} {a : ℝ} (hD : IsA2EigenspaceDecomp g A H e eb α a) :
    IsCodazziOp g hg.nondegenerate A ↔
      (∀ i j, i ≠ j → ∀ u ∈ H i, ∀ v ∈ H i, ∀ w ∈ H j,
        g ⁅u, v⁆ w = 0 ∧ g ⁅w, u⁆ v + g ⁅w, v⁆ u = 0) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u_i ∈ H i, ∀ u_j ∈ H j, ∀ u_k ∈ H k,
        (α i - α j) ^ 2 * g ⁅u_j, u_k⁆ u_i + (α j - α k) ^ 2 * g ⁅u_j, u_i⁆ u_k = 0) ∧
      g ⁅e, eb⁆ e = 0 ∧
      (∀ i j, ∀ u_i ∈ H i, ∀ v_j ∈ H j,
        (2 * a - α i - α j) * g ⁅u_i, v_j⁆ e + (α j - α i) * g ⁅u_i, e⁆ v_j +
          (α j - α i) * g ⁅v_j, e⁆ u_i = 0 ∧
        2 * g ⁅u_i, v_j⁆ e + (2 * a - α i - α j) * g ⁅u_i, v_j⁆ eb +
          (α j - α i) * g ⁅u_i, eb⁆ v_j + (α j - α i) * g ⁅v_j, eb⁆ u_i = 0 ∧
        (2 * α j - α i - a) * g ⁅u_i, e⁆ v_j + (a - α i) * g ⁅e, v_j⁆ u_i +
          (a - α i) * g ⁅u_i, v_j⁆ e = 0 ∧
        -g ⁅u_i, e⁆ v_j - g ⁅v_j, e⁆ u_i + (2 * α j - α i - a) * g ⁅u_i, eb⁆ v_j +
          (a - α i) * g ⁅eb, v_j⁆ u_i + (a - α i) * g ⁅u_i, v_j⁆ eb +
          g ⁅u_i, v_j⁆ e = 0) ∧
      (∀ i, ∀ u_i ∈ H i,
        (2 * α i - 2 * a) * g ⁅e, eb⁆ u_i + 2 * g ⁅e, u_i⁆ e = 0 ∧
        2 * (a - α i) * g ⁅e, u_i⁆ e = 0 ∧
        3 * g ⁅eb, u_i⁆ e + 2 * (a - α i) * g ⁅eb, u_i⁆ eb -
          g ⁅e, u_i⁆ eb - g ⁅e, eb⁆ u_i = 0 ∧
        2 * g ⁅e, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ eb +
          (a - α i) * g ⁅eb, u_i⁆ e + (α i - a) * g ⁅e, eb⁆ u_i = 0 ∧
        (a - α i) * g ⁅eb, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ eb +
          (α i - a) * g ⁅eb, e⁆ u_i = 0) := by
  rw [isA2EigenspaceDecomp_iff] at hD
  rcases hD with ⟨hSA, hα, htop, -, -, -, -, hAH, hAe0, hAeb⟩
  have hAe : A e = (0 : L) + a • e := by rw [zero_add, hAe0]
  rw [isCodazziOp_iff_forall_codazziBracketEq hg.nondegenerate hSA,
    forall_codazziBracketEq_iff_pair htop, codazzi_h_block_iff hα hAH]
  have hbe : ⁅eb, e⁆ = -⁅e, eb⁆ := (lie_skew eb e).symm
  have h_l : (codazziBracketEq g A e eb e ∧ codazziBracketEq g A e eb eb) ↔ g ⁅e, eb⁆ e = 0 := by
    rw [codazzi_shift_l hAe hAeb hAe, codazzi_shift_l hAe hAeb hAeb]
    simp only [zero_lie, lie_self, hbe, map_neg, map_zero, LinearMap.zero_apply]
    exact ⟨fun ⟨_, h2⟩ ↦ by linarith, fun he ↦ ⟨by ring, by rw [he]; ring⟩⟩
  have h_hl : ((∀ i j, ∀ u ∈ H i, ∀ v ∈ H j,
        codazziBracketEq g A u v e ∧ codazziBracketEq g A u v eb) ∧
      (∀ i j, ∀ u ∈ H i, ∀ w ∈ H j,
        codazziBracketEq g A u e w ∧ codazziBracketEq g A u eb w)) ↔
      ∀ i j, ∀ u_i ∈ H i, ∀ v_j ∈ H j,
        (2 * a - α i - α j) * g ⁅u_i, v_j⁆ e + (α j - α i) * g ⁅u_i, e⁆ v_j +
          (α j - α i) * g ⁅v_j, e⁆ u_i = 0 ∧
        2 * g ⁅u_i, v_j⁆ e + (2 * a - α i - α j) * g ⁅u_i, v_j⁆ eb +
          (α j - α i) * g ⁅u_i, eb⁆ v_j + (α j - α i) * g ⁅v_j, eb⁆ u_i = 0 ∧
        (2 * α j - α i - a) * g ⁅u_i, e⁆ v_j + (a - α i) * g ⁅e, v_j⁆ u_i +
          (a - α i) * g ⁅u_i, v_j⁆ e = 0 ∧
        -g ⁅u_i, e⁆ v_j - g ⁅v_j, e⁆ u_i + (2 * α j - α i - a) * g ⁅u_i, eb⁆ v_j +
          (a - α i) * g ⁅eb, v_j⁆ u_i + (a - α i) * g ⁅u_i, v_j⁆ eb +
          g ⁅u_i, v_j⁆ e = 0 := by
    have step (i j : ι) (u : L) (hu : u ∈ H i) (v : L) (hv : v ∈ H j) :
        ((codazziBracketEq g A u v e ∧ codazziBracketEq g A u v eb) ∧
          (codazziBracketEq g A u e v ∧ codazziBracketEq g A u eb v)) ↔
        ((2 * a - α i - α j) * g ⁅u, v⁆ e + (α j - α i) * g ⁅u, e⁆ v +
            (α j - α i) * g ⁅v, e⁆ u = 0 ∧
          2 * g ⁅u, v⁆ e + (2 * a - α i - α j) * g ⁅u, v⁆ eb +
            (α j - α i) * g ⁅u, eb⁆ v + (α j - α i) * g ⁅v, eb⁆ u = 0 ∧
          (2 * α j - α i - a) * g ⁅u, e⁆ v + (a - α i) * g ⁅e, v⁆ u +
            (a - α i) * g ⁅u, v⁆ e = 0 ∧
          -g ⁅u, e⁆ v - g ⁅v, e⁆ u + (2 * α j - α i - a) * g ⁅u, eb⁆ v +
            (a - α i) * g ⁅eb, v⁆ u + (a - α i) * g ⁅u, v⁆ eb +
            g ⁅u, v⁆ e = 0) := by
      rw [codazzi_shift_hl0 (hAH i u hu) (hAH j v hv) hAe,
        codazzi_shift_hl0 (hAH i u hu) (hAH j v hv) hAeb,
        codazzi_shift_hl1 (hAH i u hu) hAe (hAH j v hv),
        codazzi_shift_hl1 (hAH i u hu) hAeb (hAH j v hv)]
      simp only [lie_zero, map_zero, LinearMap.zero_apply]
      exact ⟨fun ⟨⟨e1, e2⟩, e3, e4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
        fun ⟨c1, c2, c3, c4⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
    exact forall_mem_and_iff₂ step
  have h_lh : ((∀ i, ∀ w ∈ H i, codazziBracketEq g A e eb w) ∧
      (∀ i, ∀ v ∈ H i, codazziBracketEq g A e v e ∧ codazziBracketEq g A e v eb ∧
        codazziBracketEq g A eb v e ∧ codazziBracketEq g A eb v eb)) ↔
      ∀ i, ∀ u_i ∈ H i,
        (2 * α i - 2 * a) * g ⁅e, eb⁆ u_i + 2 * g ⁅e, u_i⁆ e = 0 ∧
        2 * (a - α i) * g ⁅e, u_i⁆ e = 0 ∧
        3 * g ⁅eb, u_i⁆ e + 2 * (a - α i) * g ⁅eb, u_i⁆ eb -
          g ⁅e, u_i⁆ eb - g ⁅e, eb⁆ u_i = 0 ∧
        2 * g ⁅e, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ eb +
          (a - α i) * g ⁅eb, u_i⁆ e + (α i - a) * g ⁅e, eb⁆ u_i = 0 ∧
        (a - α i) * g ⁅eb, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ eb +
          (α i - a) * g ⁅eb, e⁆ u_i = 0 := by
    have step (i : ι) (u : L) (hu : u ∈ H i) :
        (codazziBracketEq g A e eb u ∧ (codazziBracketEq g A e u e ∧ codazziBracketEq g A e u eb ∧
          codazziBracketEq g A eb u e ∧ codazziBracketEq g A eb u eb)) ↔
        ((2 * α i - 2 * a) * g ⁅e, eb⁆ u + 2 * g ⁅e, u⁆ e = 0 ∧
          2 * (a - α i) * g ⁅e, u⁆ e = 0 ∧
          3 * g ⁅eb, u⁆ e + 2 * (a - α i) * g ⁅eb, u⁆ eb -
            g ⁅e, u⁆ eb - g ⁅e, eb⁆ u = 0 ∧
          2 * g ⁅e, u⁆ e + (a - α i) * g ⁅e, u⁆ eb +
            (a - α i) * g ⁅eb, u⁆ e + (α i - a) * g ⁅e, eb⁆ u = 0 ∧
          (a - α i) * g ⁅eb, u⁆ e + (a - α i) * g ⁅e, u⁆ eb +
            (α i - a) * g ⁅eb, e⁆ u = 0) := by
      rw [codazzi_shift_lh0 hAe hAeb (hAH i u hu),
        codazzi_shift_lh1 hAe (hAH i u hu) hAe,
        codazzi_shift_lh1 hAe (hAH i u hu) hAeb,
        codazzi_shift_lh1 hAeb (hAH i u hu) hAe,
        codazzi_shift_lh1 hAeb (hAH i u hu) hAeb]
      simp only [zero_lie, lie_self, hbe, map_neg, map_zero, LinearMap.neg_apply,
        LinearMap.zero_apply]
      exact ⟨fun ⟨e5, e6, e8, e9, e7⟩ ↦
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
        fun ⟨c5, c6, c7, c8, c9⟩ ↦
          ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
    exact forall_mem_and_iff₁ step
  exact combine_five_blocks_iff h_l h_hl h_lh

end A2Prelim

/-! ### 5. Preliminary System for Type `{n, a3}` -/

section A3Prelim

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem forall_codazziBracketEq_iff_triple {ι : Type*} {g : LinearMap.BilinForm ℝ L}
    {A : L →ₗ[ℝ] L} {H : ι → Submodule ℝ L} {e f₀ eb : L}
    (htop : (⨆ i, H i) ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤) :
    (∀ u v w : L, codazziBracketEq g A u v w) ↔
      (∀ i j k, ∀ u ∈ H i, ∀ v ∈ H j, ∀ w ∈ H k, codazziBracketEq g A u v w) ∧
      (codazziBracketEq g A e f₀ e ∧ codazziBracketEq g A e f₀ f₀ ∧
        codazziBracketEq g A e f₀ eb ∧ codazziBracketEq g A e eb e ∧
        codazziBracketEq g A e eb f₀ ∧ codazziBracketEq g A e eb eb ∧
        codazziBracketEq g A eb f₀ e ∧ codazziBracketEq g A eb f₀ f₀ ∧
        codazziBracketEq g A eb f₀ eb) ∧
      (∀ i j, ∀ u ∈ H i, ∀ v ∈ H j, codazziBracketEq g A u v e ∧ codazziBracketEq g A u v f₀ ∧
        codazziBracketEq g A u v eb) ∧
      (∀ i j, ∀ u ∈ H i, ∀ w ∈ H j, codazziBracketEq g A u e w ∧ codazziBracketEq g A u f₀ w ∧
        codazziBracketEq g A u eb w) ∧
      (∀ i, ∀ w ∈ H i, codazziBracketEq g A e f₀ w ∧ codazziBracketEq g A e eb w ∧
        codazziBracketEq g A f₀ eb w) ∧
      (∀ i, ∀ v ∈ H i,
        codazziBracketEq g A e v e ∧ codazziBracketEq g A f₀ v f₀ ∧ codazziBracketEq g A eb v eb ∧
        codazziBracketEq g A e v f₀ ∧ codazziBracketEq g A f₀ v e ∧ codazziBracketEq g A e v eb ∧
        codazziBracketEq g A eb v e ∧ codazziBracketEq g A f₀ v eb ∧
        codazziBracketEq g A eb v f₀) := by
  rw [forall_codazziBracketEq_iff_split htop]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hl, hhl0, hhl1, hlh0, hlh1⟩
    have me : e ∈ ({e, f₀, eb} : Set L) := by simp
    have mf : f₀ ∈ ({e, f₀, eb} : Set L) := by simp
    have mb : eb ∈ ({e, f₀, eb} : Set L) := by simp
    exact ⟨⟨hl e me f₀ mf e me, hl e me f₀ mf f₀ mf, hl e me f₀ mf eb mb,
        hl e me eb mb e me, hl e me eb mb f₀ mf, hl e me eb mb eb mb,
        hl eb mb f₀ mf e me, hl eb mb f₀ mf f₀ mf, hl eb mb f₀ mf eb mb⟩,
      fun i j u hu v hv ↦ ⟨hhl0 i j u hu v hv e me, hhl0 i j u hu v hv f₀ mf,
        hhl0 i j u hu v hv eb mb⟩,
      fun i j u hu w hw ↦ ⟨hhl1 i j u hu e me w hw, hhl1 i j u hu f₀ mf w hw,
        hhl1 i j u hu eb mb w hw⟩,
      fun i w hw ↦ ⟨hlh0 i e me f₀ mf w hw, hlh0 i e me eb mb w hw, hlh0 i f₀ mf eb mb w hw⟩,
      fun i v hv ↦ ⟨hlh1 i e me v hv e me, hlh1 i f₀ mf v hv f₀ mf, hlh1 i eb mb v hv eb mb,
        hlh1 i e me v hv f₀ mf, hlh1 i f₀ mf v hv e me, hlh1 i e me v hv eb mb,
        hlh1 i eb mb v hv e me, hlh1 i f₀ mf v hv eb mb, hlh1 i eb mb v hv f₀ mf⟩⟩
  · rintro ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩, hhl0, hhl1, hlh0, hlh1⟩
    refine ⟨?_, fun i j u hu v hv w hw ↦ ?_, fun i j u hu v hv w hw ↦ ?_,
      fun i u hu v hv w hw ↦ ?_, fun i u hu v hv w hw ↦ ?_⟩
    · rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) w (rfl | rfl | rfl)
      · exact codazziBracketEq_self_left g A _ _
      · exact codazziBracketEq_self_left g A _ _
      · exact codazziBracketEq_self_left g A _ _
      · exact l1
      · exact l2
      · exact l3
      · exact l4
      · exact l5
      · exact l6
      · exact (codazziBracketEq_swap g A _ _ _).mpr l1
      · exact (codazziBracketEq_swap g A _ _ _).mpr l2
      · exact (codazziBracketEq_swap g A _ _ _).mpr l3
      · exact codazziBracketEq_self_left g A _ _
      · exact codazziBracketEq_self_left g A _ _
      · exact codazziBracketEq_self_left g A _ _
      · exact (codazziBracketEq_swap g A _ _ _).mpr l7
      · exact (codazziBracketEq_swap g A _ _ _).mpr l8
      · exact (codazziBracketEq_swap g A _ _ _).mpr l9
      · exact (codazziBracketEq_swap g A _ _ _).mpr l4
      · exact (codazziBracketEq_swap g A _ _ _).mpr l5
      · exact (codazziBracketEq_swap g A _ _ _).mpr l6
      · exact l7
      · exact l8
      · exact l9
      · exact codazziBracketEq_self_left g A _ _
      · exact codazziBracketEq_self_left g A _ _
      · exact codazziBracketEq_self_left g A _ _
    · rcases hw with rfl | rfl | rfl
      exacts [(hhl0 i j u hu v hv).1, (hhl0 i j u hu v hv).2.1, (hhl0 i j u hu v hv).2.2]
    · rcases hv with rfl | rfl | rfl
      exacts [(hhl1 i j u hu w hw).1, (hhl1 i j u hu w hw).2.1, (hhl1 i j u hu w hw).2.2]
    · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact codazziBracketEq_self_left g A _ _
      · exact (hlh0 i w hw).1
      · exact (hlh0 i w hw).2.1
      · exact (codazziBracketEq_swap g A _ _ _).mpr (hlh0 i w hw).1
      · exact codazziBracketEq_self_left g A _ _
      · exact (hlh0 i w hw).2.2
      · exact (codazziBracketEq_swap g A _ _ _).mpr (hlh0 i w hw).2.1
      · exact (codazziBracketEq_swap g A _ _ _).mpr (hlh0 i w hw).2.2
      · exact codazziBracketEq_self_left g A _ _
    · obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hlh1 i v hv
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
      exacts [q1, q4, q6, q5, q2, q8, q7, q9, q3]

/-- Preliminary characterization of a Codazzi operator `A` of type `{n, a3}` (`A e = a • e`,
`A f₀ = e + a • f₀`, `A eb = f₀ + a • eb`) on a Lorentzian Lie algebra `(L, g)` in terms of the
diagonal block conditions (with `u_j ∈ H j` in the triple-eigenspace relation), the 6 radical
bracket equations on `{e, f₀, eb}`, and the 18 linear bracket equations mixing `H i` and
`{e, f₀, eb}`. -/
theorem isCodazziOp_a3_prelim_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {A : L →ₗ[ℝ] L} {ι : Type*} {H : ι → Submodule ℝ L}
    {e f₀ eb : L} {α : ι → ℝ} {a : ℝ} (hD : IsA3EigenspaceDecomp g A H e f₀ eb α a) :
    IsCodazziOp g hg.nondegenerate A ↔
      (∀ i j, i ≠ j → ∀ u ∈ H i, ∀ v ∈ H i, ∀ w ∈ H j,
        g ⁅u, v⁆ w = 0 ∧ g ⁅w, u⁆ v + g ⁅w, v⁆ u = 0) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u_i ∈ H i, ∀ u_j ∈ H j, ∀ u_k ∈ H k,
        (α i - α j) ^ 2 * g ⁅u_j, u_k⁆ u_i + (α j - α k) ^ 2 * g ⁅u_j, u_i⁆ u_k = 0) ∧
      (g ⁅e, f₀⁆ e = 0 ∧ g ⁅f₀, e⁆ f₀ = 0 ∧ g ⁅e, eb⁆ e = 0 ∧
        3 * g ⁅e, eb⁆ f₀ - g ⁅e, f₀⁆ eb + g ⁅f₀, eb⁆ e = 0 ∧
        2 * g ⁅eb, f₀⁆ f₀ - g ⁅eb, e⁆ eb = 0 ∧
        3 * g ⁅eb, f₀⁆ e - g ⁅eb, e⁆ f₀ + g ⁅e, f₀⁆ eb = 0) ∧
      (∀ i j, ∀ u_i ∈ H i, ∀ v_j ∈ H j,
        (2 * a - α i - α j) * g ⁅u_i, v_j⁆ e + (α j - α i) * g ⁅u_i, e⁆ v_j +
          (α j - α i) * g ⁅v_j, e⁆ u_i = 0 ∧
        2 * g ⁅u_i, v_j⁆ e + (2 * a - α i - α j) * g ⁅u_i, v_j⁆ f₀ +
          (α j - α i) * g ⁅u_i, f₀⁆ v_j + (α j - α i) * g ⁅v_j, f₀⁆ u_i = 0 ∧
        2 * g ⁅u_i, v_j⁆ f₀ + (2 * a - α i - α j) * g ⁅u_i, v_j⁆ eb +
          (α j - α i) * g ⁅u_i, eb⁆ v_j + (α j - α i) * g ⁅v_j, eb⁆ u_i = 0 ∧
        (2 * α j - α i - a) * g ⁅u_i, e⁆ v_j + (a - α i) * g ⁅e, v_j⁆ u_i +
          (a - α i) * g ⁅u_i, v_j⁆ e = 0 ∧
        -g ⁅u_i, e⁆ v_j - g ⁅v_j, e⁆ u_i + (2 * α j - α i - a) * g ⁅u_i, f₀⁆ v_j +
          (a - α i) * g ⁅f₀, v_j⁆ u_i + (a - α i) * g ⁅u_i, v_j⁆ f₀ +
          g ⁅u_i, v_j⁆ e = 0 ∧
        -g ⁅u_i, f₀⁆ v_j - g ⁅v_j, f₀⁆ u_i + (2 * α j - α i - a) * g ⁅u_i, eb⁆ v_j +
          (a - α i) * g ⁅eb, v_j⁆ u_i + (a - α i) * g ⁅u_i, v_j⁆ eb +
          g ⁅u_i, v_j⁆ f₀ = 0) ∧
      (∀ i, ∀ u_i ∈ H i,
        (2 * α i - 2 * a) * g ⁅e, f₀⁆ u_i + 2 * g ⁅e, u_i⁆ e = 0 ∧
        (2 * α i - 2 * a) * g ⁅e, eb⁆ u_i - g ⁅e, f₀⁆ u_i +
          g ⁅f₀, u_i⁆ e + g ⁅e, u_i⁆ f₀ = 0 ∧
        (2 * α i - 2 * a) * g ⁅f₀, eb⁆ u_i - g ⁅e, eb⁆ u_i -
          g ⁅eb, u_i⁆ e - g ⁅e, u_i⁆ eb + 2 * g ⁅f₀, u_i⁆ f₀ = 0 ∧
        2 * (a - α i) * g ⁅e, u_i⁆ e = 0 ∧
        3 * g ⁅f₀, u_i⁆ e + 2 * (a - α i) * g ⁅f₀, u_i⁆ f₀ -
          g ⁅e, u_i⁆ f₀ - g ⁅e, f₀⁆ u_i = 0 ∧
        3 * g ⁅eb, u_i⁆ f₀ + 2 * (a - α i) * g ⁅eb, u_i⁆ eb -
          g ⁅f₀, u_i⁆ eb - g ⁅f₀, eb⁆ u_i = 0 ∧
        2 * g ⁅e, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ f₀ +
          (a - α i) * g ⁅f₀, u_i⁆ e + (α i - a) * g ⁅e, f₀⁆ u_i = 0 ∧
        (a - α i) * g ⁅f₀, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ f₀ +
          (a - α i) * g ⁅e, f₀⁆ u_i = 0 ∧
        2 * g ⁅e, u_i⁆ f₀ + (a - α i) * g ⁅e, u_i⁆ eb +
          (a - α i) * g ⁅eb, u_i⁆ e + (a - α i) * g ⁅eb, e⁆ u_i = 0 ∧
        (a - α i) * g ⁅eb, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ eb -
          g ⁅f₀, u_i⁆ e + g ⁅e, u_i⁆ f₀ + g ⁅e, f₀⁆ u_i +
          (a - α i) * g ⁅e, eb⁆ u_i = 0 ∧
        2 * g ⁅f₀, u_i⁆ f₀ + (a - α i) * g ⁅f₀, u_i⁆ eb -
          g ⁅e, u_i⁆ eb + g ⁅eb, u_i⁆ e + (a - α i) * g ⁅eb, u_i⁆ f₀ +
          (α i - a) * g ⁅f₀, eb⁆ u_i - g ⁅e, eb⁆ u_i = 0 ∧
        2 * g ⁅eb, u_i⁆ e + (a - α i) * g ⁅eb, u_i⁆ f₀ +
          (a - α i) * g ⁅f₀, u_i⁆ eb + (a - α i) * g ⁅f₀, eb⁆ u_i = 0) := by
  rw [isA3EigenspaceDecomp_iff] at hD
  rcases hD with ⟨hSA, hα, htop, -, -, -, -, -, -, -, hAH, hAe0, hAf₀, hAeb⟩
  have hAe : A e = (0 : L) + a • e := by rw [zero_add, hAe0]
  rw [isCodazziOp_iff_forall_codazziBracketEq hg.nondegenerate hSA,
    forall_codazziBracketEq_iff_triple htop, codazzi_h_block_iff hα hAH]
  have hfe : ⁅f₀, e⁆ = -⁅e, f₀⁆ := (lie_skew f₀ e).symm
  have hbe : ⁅eb, e⁆ = -⁅e, eb⁆ := (lie_skew eb e).symm
  have hbf : ⁅eb, f₀⁆ = -⁅f₀, eb⁆ := (lie_skew eb f₀).symm
  have h_l : (codazziBracketEq g A e f₀ e ∧ codazziBracketEq g A e f₀ f₀ ∧
        codazziBracketEq g A e f₀ eb ∧ codazziBracketEq g A e eb e ∧
        codazziBracketEq g A e eb f₀ ∧ codazziBracketEq g A e eb eb ∧
        codazziBracketEq g A eb f₀ e ∧ codazziBracketEq g A eb f₀ f₀ ∧
        codazziBracketEq g A eb f₀ eb) ↔
      (g ⁅e, f₀⁆ e = 0 ∧ g ⁅f₀, e⁆ f₀ = 0 ∧ g ⁅e, eb⁆ e = 0 ∧
        3 * g ⁅e, eb⁆ f₀ - g ⁅e, f₀⁆ eb + g ⁅f₀, eb⁆ e = 0 ∧
        2 * g ⁅eb, f₀⁆ f₀ - g ⁅eb, e⁆ eb = 0 ∧
        3 * g ⁅eb, f₀⁆ e - g ⁅eb, e⁆ f₀ + g ⁅e, f₀⁆ eb = 0) := by
    rw [codazzi_shift_l hAe hAf₀ hAe, codazzi_shift_l hAe hAf₀ hAf₀,
      codazzi_shift_l hAe hAf₀ hAeb, codazzi_shift_l hAe hAeb hAe,
      codazzi_shift_l hAe hAeb hAf₀, codazzi_shift_l hAe hAeb hAeb,
      codazzi_shift_l hAeb hAf₀ hAe, codazzi_shift_l hAeb hAf₀ hAf₀,
      codazzi_shift_l hAeb hAf₀ hAeb]
    simp only [zero_lie, lie_self, hfe, hbe, hbf, map_neg, map_zero, LinearMap.neg_apply,
      LinearMap.zero_apply]
    refine ⟨fun ⟨_, h2, h3, _, h5, h6, _, h8, h9⟩ ↦
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      fun ⟨c1, c2, c3, c4, c5, c6⟩ ↦ ⟨by ring, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
  have h_hl : ((∀ i j, ∀ u ∈ H i, ∀ v ∈ H j, codazziBracketEq g A u v e ∧
          codazziBracketEq g A u v f₀ ∧ codazziBracketEq g A u v eb) ∧
        (∀ i j, ∀ u ∈ H i, ∀ w ∈ H j, codazziBracketEq g A u e w ∧ codazziBracketEq g A u f₀ w ∧
          codazziBracketEq g A u eb w)) ↔
      ∀ i j, ∀ u_i ∈ H i, ∀ v_j ∈ H j,
        (2 * a - α i - α j) * g ⁅u_i, v_j⁆ e + (α j - α i) * g ⁅u_i, e⁆ v_j +
          (α j - α i) * g ⁅v_j, e⁆ u_i = 0 ∧
        2 * g ⁅u_i, v_j⁆ e + (2 * a - α i - α j) * g ⁅u_i, v_j⁆ f₀ +
          (α j - α i) * g ⁅u_i, f₀⁆ v_j + (α j - α i) * g ⁅v_j, f₀⁆ u_i = 0 ∧
        2 * g ⁅u_i, v_j⁆ f₀ + (2 * a - α i - α j) * g ⁅u_i, v_j⁆ eb +
          (α j - α i) * g ⁅u_i, eb⁆ v_j + (α j - α i) * g ⁅v_j, eb⁆ u_i = 0 ∧
        (2 * α j - α i - a) * g ⁅u_i, e⁆ v_j + (a - α i) * g ⁅e, v_j⁆ u_i +
          (a - α i) * g ⁅u_i, v_j⁆ e = 0 ∧
        -g ⁅u_i, e⁆ v_j - g ⁅v_j, e⁆ u_i + (2 * α j - α i - a) * g ⁅u_i, f₀⁆ v_j +
          (a - α i) * g ⁅f₀, v_j⁆ u_i + (a - α i) * g ⁅u_i, v_j⁆ f₀ +
          g ⁅u_i, v_j⁆ e = 0 ∧
        -g ⁅u_i, f₀⁆ v_j - g ⁅v_j, f₀⁆ u_i + (2 * α j - α i - a) * g ⁅u_i, eb⁆ v_j +
          (a - α i) * g ⁅eb, v_j⁆ u_i + (a - α i) * g ⁅u_i, v_j⁆ eb +
          g ⁅u_i, v_j⁆ f₀ = 0 := by
    have step (i j : ι) (u : L) (hu : u ∈ H i) (v : L) (hv : v ∈ H j) :
        ((codazziBracketEq g A u v e ∧ codazziBracketEq g A u v f₀ ∧
            codazziBracketEq g A u v eb) ∧
          (codazziBracketEq g A u e v ∧ codazziBracketEq g A u f₀ v ∧
            codazziBracketEq g A u eb v)) ↔
        ((2 * a - α i - α j) * g ⁅u, v⁆ e + (α j - α i) * g ⁅u, e⁆ v +
            (α j - α i) * g ⁅v, e⁆ u = 0 ∧
          2 * g ⁅u, v⁆ e + (2 * a - α i - α j) * g ⁅u, v⁆ f₀ +
            (α j - α i) * g ⁅u, f₀⁆ v + (α j - α i) * g ⁅v, f₀⁆ u = 0 ∧
          2 * g ⁅u, v⁆ f₀ + (2 * a - α i - α j) * g ⁅u, v⁆ eb +
            (α j - α i) * g ⁅u, eb⁆ v + (α j - α i) * g ⁅v, eb⁆ u = 0 ∧
          (2 * α j - α i - a) * g ⁅u, e⁆ v + (a - α i) * g ⁅e, v⁆ u +
            (a - α i) * g ⁅u, v⁆ e = 0 ∧
          -g ⁅u, e⁆ v - g ⁅v, e⁆ u + (2 * α j - α i - a) * g ⁅u, f₀⁆ v +
            (a - α i) * g ⁅f₀, v⁆ u + (a - α i) * g ⁅u, v⁆ f₀ +
            g ⁅u, v⁆ e = 0 ∧
          -g ⁅u, f₀⁆ v - g ⁅v, f₀⁆ u + (2 * α j - α i - a) * g ⁅u, eb⁆ v +
            (a - α i) * g ⁅eb, v⁆ u + (a - α i) * g ⁅u, v⁆ eb +
            g ⁅u, v⁆ f₀ = 0) := by
      rw [codazzi_shift_hl0 (hAH i u hu) (hAH j v hv) hAe,
        codazzi_shift_hl0 (hAH i u hu) (hAH j v hv) hAf₀,
        codazzi_shift_hl0 (hAH i u hu) (hAH j v hv) hAeb,
        codazzi_shift_hl1 (hAH i u hu) hAe (hAH j v hv),
        codazzi_shift_hl1 (hAH i u hu) hAf₀ (hAH j v hv),
        codazzi_shift_hl1 (hAH i u hu) hAeb (hAH j v hv)]
      simp only [lie_zero, map_zero, LinearMap.zero_apply]
      exact ⟨fun ⟨⟨e1, e2, e3⟩, e4, e5, e6⟩ ↦
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
        fun ⟨c1, c2, c3, c4, c5, c6⟩ ↦
          ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩⟩
    exact forall_mem_and_iff₂ step
  have h_lh : ((∀ i, ∀ w ∈ H i, codazziBracketEq g A e f₀ w ∧ codazziBracketEq g A e eb w ∧
          codazziBracketEq g A f₀ eb w) ∧
        (∀ i, ∀ v ∈ H i, codazziBracketEq g A e v e ∧ codazziBracketEq g A f₀ v f₀ ∧
          codazziBracketEq g A eb v eb ∧ codazziBracketEq g A e v f₀ ∧
          codazziBracketEq g A f₀ v e ∧ codazziBracketEq g A e v eb ∧
          codazziBracketEq g A eb v e ∧ codazziBracketEq g A f₀ v eb ∧
          codazziBracketEq g A eb v f₀)) ↔
      ∀ i, ∀ u_i ∈ H i,
        (2 * α i - 2 * a) * g ⁅e, f₀⁆ u_i + 2 * g ⁅e, u_i⁆ e = 0 ∧
        (2 * α i - 2 * a) * g ⁅e, eb⁆ u_i - g ⁅e, f₀⁆ u_i +
          g ⁅f₀, u_i⁆ e + g ⁅e, u_i⁆ f₀ = 0 ∧
        (2 * α i - 2 * a) * g ⁅f₀, eb⁆ u_i - g ⁅e, eb⁆ u_i -
          g ⁅eb, u_i⁆ e - g ⁅e, u_i⁆ eb + 2 * g ⁅f₀, u_i⁆ f₀ = 0 ∧
        2 * (a - α i) * g ⁅e, u_i⁆ e = 0 ∧
        3 * g ⁅f₀, u_i⁆ e + 2 * (a - α i) * g ⁅f₀, u_i⁆ f₀ -
          g ⁅e, u_i⁆ f₀ - g ⁅e, f₀⁆ u_i = 0 ∧
        3 * g ⁅eb, u_i⁆ f₀ + 2 * (a - α i) * g ⁅eb, u_i⁆ eb -
          g ⁅f₀, u_i⁆ eb - g ⁅f₀, eb⁆ u_i = 0 ∧
        2 * g ⁅e, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ f₀ +
          (a - α i) * g ⁅f₀, u_i⁆ e + (α i - a) * g ⁅e, f₀⁆ u_i = 0 ∧
        (a - α i) * g ⁅f₀, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ f₀ +
          (a - α i) * g ⁅e, f₀⁆ u_i = 0 ∧
        2 * g ⁅e, u_i⁆ f₀ + (a - α i) * g ⁅e, u_i⁆ eb +
          (a - α i) * g ⁅eb, u_i⁆ e + (a - α i) * g ⁅eb, e⁆ u_i = 0 ∧
        (a - α i) * g ⁅eb, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ eb -
          g ⁅f₀, u_i⁆ e + g ⁅e, u_i⁆ f₀ + g ⁅e, f₀⁆ u_i +
          (a - α i) * g ⁅e, eb⁆ u_i = 0 ∧
        2 * g ⁅f₀, u_i⁆ f₀ + (a - α i) * g ⁅f₀, u_i⁆ eb -
          g ⁅e, u_i⁆ eb + g ⁅eb, u_i⁆ e + (a - α i) * g ⁅eb, u_i⁆ f₀ +
          (α i - a) * g ⁅f₀, eb⁆ u_i - g ⁅e, eb⁆ u_i = 0 ∧
        2 * g ⁅eb, u_i⁆ e + (a - α i) * g ⁅eb, u_i⁆ f₀ +
          (a - α i) * g ⁅f₀, u_i⁆ eb + (a - α i) * g ⁅f₀, eb⁆ u_i = 0 := by
    have step (i : ι) (u : L) (hu : u ∈ H i) :
        ((codazziBracketEq g A e f₀ u ∧ codazziBracketEq g A e eb u ∧
            codazziBracketEq g A f₀ eb u) ∧
          (codazziBracketEq g A e u e ∧ codazziBracketEq g A f₀ u f₀ ∧
            codazziBracketEq g A eb u eb ∧ codazziBracketEq g A e u f₀ ∧
            codazziBracketEq g A f₀ u e ∧ codazziBracketEq g A e u eb ∧
            codazziBracketEq g A eb u e ∧ codazziBracketEq g A f₀ u eb ∧
            codazziBracketEq g A eb u f₀)) ↔
        ((2 * α i - 2 * a) * g ⁅e, f₀⁆ u + 2 * g ⁅e, u⁆ e = 0 ∧
          (2 * α i - 2 * a) * g ⁅e, eb⁆ u - g ⁅e, f₀⁆ u +
            g ⁅f₀, u⁆ e + g ⁅e, u⁆ f₀ = 0 ∧
          (2 * α i - 2 * a) * g ⁅f₀, eb⁆ u - g ⁅e, eb⁆ u -
            g ⁅eb, u⁆ e - g ⁅e, u⁆ eb + 2 * g ⁅f₀, u⁆ f₀ = 0 ∧
          2 * (a - α i) * g ⁅e, u⁆ e = 0 ∧
          3 * g ⁅f₀, u⁆ e + 2 * (a - α i) * g ⁅f₀, u⁆ f₀ -
            g ⁅e, u⁆ f₀ - g ⁅e, f₀⁆ u = 0 ∧
          3 * g ⁅eb, u⁆ f₀ + 2 * (a - α i) * g ⁅eb, u⁆ eb -
            g ⁅f₀, u⁆ eb - g ⁅f₀, eb⁆ u = 0 ∧
          2 * g ⁅e, u⁆ e + (a - α i) * g ⁅e, u⁆ f₀ +
            (a - α i) * g ⁅f₀, u⁆ e + (α i - a) * g ⁅e, f₀⁆ u = 0 ∧
          (a - α i) * g ⁅f₀, u⁆ e + (a - α i) * g ⁅e, u⁆ f₀ +
            (a - α i) * g ⁅e, f₀⁆ u = 0 ∧
          2 * g ⁅e, u⁆ f₀ + (a - α i) * g ⁅e, u⁆ eb +
            (a - α i) * g ⁅eb, u⁆ e + (a - α i) * g ⁅eb, e⁆ u = 0 ∧
          (a - α i) * g ⁅eb, u⁆ e + (a - α i) * g ⁅e, u⁆ eb -
            g ⁅f₀, u⁆ e + g ⁅e, u⁆ f₀ + g ⁅e, f₀⁆ u +
            (a - α i) * g ⁅e, eb⁆ u = 0 ∧
          2 * g ⁅f₀, u⁆ f₀ + (a - α i) * g ⁅f₀, u⁆ eb -
            g ⁅e, u⁆ eb + g ⁅eb, u⁆ e + (a - α i) * g ⁅eb, u⁆ f₀ +
            (α i - a) * g ⁅f₀, eb⁆ u - g ⁅e, eb⁆ u = 0 ∧
          2 * g ⁅eb, u⁆ e + (a - α i) * g ⁅eb, u⁆ f₀ +
            (a - α i) * g ⁅f₀, u⁆ eb + (a - α i) * g ⁅f₀, eb⁆ u = 0) := by
      rw [codazzi_shift_lh0 hAe hAf₀ (hAH i u hu),
        codazzi_shift_lh0 hAe hAeb (hAH i u hu),
        codazzi_shift_lh0 hAf₀ hAeb (hAH i u hu),
        codazzi_shift_lh1 hAe (hAH i u hu) hAe,
        codazzi_shift_lh1 hAf₀ (hAH i u hu) hAf₀,
        codazzi_shift_lh1 hAeb (hAH i u hu) hAeb,
        codazzi_shift_lh1 hAe (hAH i u hu) hAf₀,
        codazzi_shift_lh1 hAf₀ (hAH i u hu) hAe,
        codazzi_shift_lh1 hAe (hAH i u hu) hAeb,
        codazzi_shift_lh1 hAeb (hAH i u hu) hAe,
        codazzi_shift_lh1 hAf₀ (hAH i u hu) hAeb,
        codazzi_shift_lh1 hAeb (hAH i u hu) hAf₀]
      simp only [zero_lie, lie_self, hfe, hbe, hbf, map_neg, map_zero, LinearMap.neg_apply,
        LinearMap.zero_apply]
      exact ⟨fun ⟨⟨e7, e8, e9⟩, e10, e11, e12, e13, e14, e15, e16, e17, e18⟩ ↦
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
        fun ⟨c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18⟩ ↦
          ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith,
            by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
    exact forall_mem_and_iff₁ step
  exact combine_five_blocks_iff h_l h_hl h_lh

end A3Prelim

/-! ### 6. Six-Dimensional Counterexample to the `u_j ∈ \mathfrak{h}_k` Typo in Item 2 -/

section A3TypoCounterexample

private abbrev A3TypoLie :=
  LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × (Fin 3 → LieAlgebra.Orthogonal.so (Fin 2) ℝ)

private def a3TypoSo2Gen : LieAlgebra.Orthogonal.so (Fin 2) ℝ :=
  ⟨Matrix.of ![![0, 1], ![-1, 0]], by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private theorem a3TypoSo2_eq_smul (S : LieAlgebra.Orthogonal.so (Fin 2) ℝ) :
    S = (S.1 0 1) • a3TypoSo2Gen := by
  have hS := (LieAlgebra.Orthogonal.mem_so (Fin 2) ℝ S.1).mp S.2
  have h00 : S.1 0 0 = 0 := by
    have h := congr_fun (congr_fun hS 0) 0; simp at h; linarith
  have h11 : S.1 1 1 = 0 := by
    have h := congr_fun (congr_fun hS 1) 1; simp at h; linarith
  have h10 : S.1 1 0 = -S.1 0 1 := by
    have h := congr_fun (congr_fun hS 0) 1; simp at h; linarith
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [a3TypoSo2Gen, h00, h11, h10]

private theorem a3TypoSo2_lie_zero (S₁ S₂ : LieAlgebra.Orthogonal.so (Fin 2) ℝ) :
    ⁅S₁, S₂⁆ = 0 := by
  rw [a3TypoSo2_eq_smul S₁, a3TypoSo2_eq_smul S₂, smul_lie, lie_smul, lie_self, smul_zero,
    smul_zero]

private def a3TypoBilin : LinearMap.BilinForm ℝ A3TypoLie :=
  LinearMap.mk₂ ℝ
    (fun p q ↦ (1 / 2 : ℝ) *
        (p.1.1 0 0 * q.1.1 0 0 + p.1.1 0 1 * q.1.1 0 1 +
          p.1.1 1 0 * q.1.1 1 0 + p.1.1 1 1 * q.1.1 1 1) +
      ((p.2 1).1 0 1 * (q.2 1).1 0 1 +
        (p.2 0).1 0 1 * (q.2 2).1 0 1 + (p.2 2).1 0 1 * (q.2 0).1 0 1))
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, AddMemClass.coe_add, Matrix.add_apply]
      ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, SetLike.val_smul, Matrix.smul_apply,
        smul_eq_mul]
      ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, AddMemClass.coe_add, Matrix.add_apply]
      ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, SetLike.val_smul, Matrix.smul_apply,
        smul_eq_mul]
      ring)

private def a3TypoOp : A3TypoLie →ₗ[ℝ] A3TypoLie where
  toFun p :=
    (⟨Matrix.of ![![2 * p.1.1 0 0, (p.1.1 0 1 + p.1.1 1 0) / 2],
        ![(p.1.1 0 1 + p.1.1 1 0) / 2, 2 * p.1.1 1 1]], by
        have hp : p.1.1 0 0 + p.1.1 1 1 = 0 := by
          have h := LinearMap.mem_ker.mp p.1.2
          simpa [Matrix.trace, Fin.sum_univ_two] using h
        exact LinearMap.mem_ker.mpr (by simp [Matrix.trace, Fin.sum_univ_two]; linarith)⟩,
      ![p.2 1, p.2 2, 0])
  map_add' p q := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    · ext i; fin_cases i <;> simp
  map_smul' c p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    · ext i; fin_cases i <;> simp

private def a3TypoVec : Fin 3 → A3TypoLie
  | 0 => (⟨Matrix.of ![![0, 1], ![-1, 0]],
      LinearMap.mem_ker.mpr (by simp [Matrix.trace, Fin.sum_univ_two])⟩, 0)
  | 1 => (⟨Matrix.of ![![0, 1], ![1, 0]],
      LinearMap.mem_ker.mpr (by simp [Matrix.trace, Fin.sum_univ_two])⟩, 0)
  | 2 => (⟨Matrix.of ![![1, 0], ![0, -1]],
      LinearMap.mem_ker.mpr (by simp [Matrix.trace, Fin.sum_univ_two])⟩, 0)

private def a3TypoE : A3TypoLie := (0, ![a3TypoSo2Gen, 0, 0])
private def a3TypoF0 : A3TypoLie := (0, ![0, a3TypoSo2Gen, 0])
private def a3TypoEb : A3TypoLie := (0, ![0, 0, a3TypoSo2Gen])
private def a3TypoH (i : Fin 3) : Submodule ℝ A3TypoLie := Submodule.span ℝ {a3TypoVec i}
private def a3TypoAlpha : Fin 3 → ℝ := ![0, 1, 2]

private theorem a3Typo_lie_01 : ⁅a3TypoVec 0, a3TypoVec 1⁆ = (2 : ℝ) • a3TypoVec 2 := by
  refine Prod.ext (Subtype.ext ?_) (by simp [a3TypoVec])
  change (a3TypoVec 0).1.1 * (a3TypoVec 1).1.1 - (a3TypoVec 1).1.1 * (a3TypoVec 0).1.1 =
    (2 : ℝ) • (a3TypoVec 2).1.1
  ext i j; fin_cases i <;> fin_cases j <;> simp [a3TypoVec] <;> norm_num

private theorem a3Typo_lie_12 : ⁅a3TypoVec 1, a3TypoVec 2⁆ = (-2 : ℝ) • a3TypoVec 0 := by
  refine Prod.ext (Subtype.ext ?_) (by simp [a3TypoVec])
  change (a3TypoVec 1).1.1 * (a3TypoVec 2).1.1 - (a3TypoVec 2).1.1 * (a3TypoVec 1).1.1 =
    (-2 : ℝ) • (a3TypoVec 0).1.1
  ext i j; fin_cases i <;> fin_cases j <;> simp [a3TypoVec] <;> norm_num

private theorem a3Typo_lie_20 : ⁅a3TypoVec 2, a3TypoVec 0⁆ = (2 : ℝ) • a3TypoVec 1 := by
  refine Prod.ext (Subtype.ext ?_) (by simp [a3TypoVec])
  change (a3TypoVec 2).1.1 * (a3TypoVec 0).1.1 - (a3TypoVec 0).1.1 * (a3TypoVec 2).1.1 =
    (2 : ℝ) • (a3TypoVec 1).1.1
  ext i j; fin_cases i <;> fin_cases j <;> simp [a3TypoVec] <;> norm_num

private theorem a3Typo_fin3_cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

private theorem a3TypoVec_orth (i j : Fin 3) :
    a3TypoBilin ⁅a3TypoVec i, a3TypoVec j⁆ (a3TypoVec j) = 0 ∧
    a3TypoBilin ⁅a3TypoVec i, a3TypoVec j⁆ a3TypoE = 0 ∧
    a3TypoBilin ⁅a3TypoVec i, a3TypoVec j⁆ a3TypoF0 = 0 ∧
    a3TypoBilin ⁅a3TypoVec i, a3TypoVec j⁆ a3TypoEb = 0 := by
  have hv (k m : Fin 3) : a3TypoBilin (a3TypoVec k) (a3TypoVec m) = if k = m then 1 else 0 := by
    fin_cases k <;> fin_cases m <;> simp [a3TypoBilin, a3TypoVec] <;> norm_num
  have hve (k : Fin 3) :
      a3TypoBilin (a3TypoVec k) a3TypoE = 0 ∧
      a3TypoBilin (a3TypoVec k) a3TypoF0 = 0 ∧
      a3TypoBilin (a3TypoVec k) a3TypoEb = 0 := by
    fin_cases k <;> simp [a3TypoBilin, a3TypoVec, a3TypoE, a3TypoF0, a3TypoEb, a3TypoSo2Gen]
  rcases a3Typo_fin3_cases i with rfl | rfl | rfl <;>
    rcases a3Typo_fin3_cases j with rfl | rfl | rfl
  · simp [lie_self]
  · rw [a3Typo_lie_01]; simp [hv, hve]
  · rw [← lie_skew (a3TypoVec 0) (a3TypoVec 2), a3Typo_lie_20]; simp [hv, hve]
  · rw [← lie_skew (a3TypoVec 1) (a3TypoVec 0), a3Typo_lie_01]; simp [hv, hve]
  · simp [lie_self]
  · rw [a3Typo_lie_12]; simp [hv, hve]
  · rw [a3Typo_lie_20]; simp [hv, hve]
  · rw [← lie_skew (a3TypoVec 2) (a3TypoVec 1), a3Typo_lie_12]; simp [hv, hve]
  · simp [lie_self]

private theorem a3TypoBilin_isLorentzian : IsLorentzianBilin a3TypoBilin := by
  have hgSymm : a3TypoBilin.IsSymm :=
    ⟨fun p q ↦ by simp only [a3TypoBilin, LinearMap.mk₂_apply]; ring⟩
  let proj02 : A3TypoLie →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun u ↦ ((u.2 0).1 0 1, (u.2 2).1 0 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Heucl : Submodule ℝ A3TypoLie := LinearMap.ker proj02
  refine isLorentzianBilin_of_hyperbolic_split a3TypoBilin hgSymm a3TypoE a3TypoEb Heucl
    (by simp [a3TypoBilin, a3TypoE, a3TypoSo2Gen])
    (by simp [a3TypoBilin, a3TypoEb, a3TypoSo2Gen])
    (by simp [a3TypoBilin, a3TypoE, a3TypoEb, a3TypoSo2Gen])
    (fun u hu ↦ by
      obtain ⟨h0, h2⟩ : (u.2 0).1 0 1 = 0 ∧ (u.2 2).1 0 1 = 0 := Prod.mk.inj hu
      simp [a3TypoBilin, a3TypoE, a3TypoSo2Gen, h2])
    (fun u hu ↦ by
      obtain ⟨h0, _⟩ : (u.2 0).1 0 1 = 0 ∧ (u.2 2).1 0 1 = 0 := Prod.mk.inj hu
      simp [a3TypoBilin, a3TypoEb, a3TypoSo2Gen, h0])
    (fun u hu hne ↦ ?_)
    (fun v ↦ ⟨(v.2 0).1 0 1, (v.2 2).1 0 1, (v.1, ![0, v.2 1, 0]),
      show ((0 : LieAlgebra.Orthogonal.so (Fin 2) ℝ).1 0 1,
        (0 : LieAlgebra.Orthogonal.so (Fin 2) ℝ).1 0 1) = (0, 0) by simp, ?_⟩)
  · obtain ⟨h0, h2⟩ : (u.2 0).1 0 1 = 0 ∧ (u.2 2).1 0 1 = 0 := Prod.mk.inj hu
    have hu20 : u.2 0 = 0 := by rw [a3TypoSo2_eq_smul (u.2 0), h0, zero_smul]
    have hu22 : u.2 2 = 0 := by rw [a3TypoSo2_eq_smul (u.2 2), h2, zero_smul]
    have hentry : u.1.1 0 0 ≠ 0 ∨ u.1.1 0 1 ≠ 0 ∨ u.1.1 1 0 ≠ 0 ∨
        u.1.1 1 1 ≠ 0 ∨ (u.2 1).1 0 1 ≠ 0 := by
      by_contra! hc
      apply hne
      refine Prod.ext (Subtype.ext ?_) ?_
      · ext i j; fin_cases i <;> fin_cases j <;> simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]
      · funext k; rcases a3Typo_fin3_cases k with rfl | rfl | rfl
        · exact hu20
        · change u.2 1 = 0
          rw [a3TypoSo2_eq_smul (u.2 1), hc.2.2.2.2, zero_smul]
        · exact hu22
    change 0 < (1 / 2 : ℝ) * (u.1.1 0 0 * u.1.1 0 0 + u.1.1 0 1 * u.1.1 0 1 +
        u.1.1 1 0 * u.1.1 1 0 + u.1.1 1 1 * u.1.1 1 1) +
      ((u.2 1).1 0 1 * (u.2 1).1 0 1 +
        (u.2 0).1 0 1 * (u.2 2).1 0 1 + (u.2 2).1 0 1 * (u.2 0).1 0 1)
    rw [h0, h2]
    rcases hentry with h | h | h | h | h <;>
      nlinarith [mul_self_pos.mpr h, mul_self_nonneg (u.1.1 0 0), mul_self_nonneg (u.1.1 0 1),
        mul_self_nonneg (u.1.1 1 0), mul_self_nonneg (u.1.1 1 1),
        mul_self_nonneg ((u.2 1).1 0 1)]
  · refine Prod.ext (by simp [a3TypoE, a3TypoEb]) ?_
    funext k; fin_cases k <;> dsimp [a3TypoE, a3TypoEb]
    · simp only [smul_zero, add_zero]
      exact a3TypoSo2_eq_smul (v.2 0)
    · simp only [smul_zero, add_zero, zero_add]
    · simp only [smul_zero, zero_add, add_zero]
      exact a3TypoSo2_eq_smul (v.2 2)

private theorem a3Typo_decomp_all (p : A3TypoLie) :
    p = (((p.1.1 0 1 - p.1.1 1 0) / 2) • a3TypoVec 0 +
        ((p.1.1 0 1 + p.1.1 1 0) / 2) • a3TypoVec 1 + p.1.1 0 0 • a3TypoVec 2) +
      ((p.2 0).1 0 1 • a3TypoE + (p.2 1).1 0 1 • a3TypoF0 + (p.2 2).1 0 1 • a3TypoEb) := by
  have htr : p.1.1 0 0 + p.1.1 1 1 = 0 := by
    have h := LinearMap.mem_ker.mp p.1.2
    simpa [Matrix.trace, Fin.sum_univ_two] using h
  refine Prod.ext (Subtype.ext ?_) ?_
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [a3TypoVec, a3TypoE, a3TypoF0, a3TypoEb] <;> linarith
  · funext k; fin_cases k <;> dsimp [a3TypoVec, a3TypoE, a3TypoF0, a3TypoEb]
    · simp only [smul_zero, add_zero, zero_add]
      exact a3TypoSo2_eq_smul (p.2 0)
    · simp only [smul_zero, add_zero, zero_add]
      exact a3TypoSo2_eq_smul (p.2 1)
    · simp only [smul_zero, zero_add]
      exact a3TypoSo2_eq_smul (p.2 2)

private theorem a3Typo_finrank : Module.finrank ℝ A3TypoLie = 6 := by
  let fam : Fin 3 ⊕ Fin 3 → A3TypoLie := Sum.elim a3TypoVec ![a3TypoE, a3TypoF0, a3TypoEb]
  have hsp_fam : Submodule.span ℝ (Set.range fam) = ⊤ := by
    rw [eq_top_iff]
    intro p _
    rw [a3Typo_decomp_all p]
    have memL (i : Fin 3) : a3TypoVec i ∈ Submodule.span ℝ (Set.range fam) :=
      Submodule.subset_span ⟨Sum.inl i, rfl⟩
    have memR (j : Fin 3) : ![a3TypoE, a3TypoF0, a3TypoEb] j ∈ Submodule.span ℝ (Set.range fam) :=
      Submodule.subset_span ⟨Sum.inr j, rfl⟩
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (memL 0))
        (Submodule.smul_mem _ _ (memL 1))) (Submodule.smul_mem _ _ (memL 2)))
      (add_mem (add_mem (Submodule.smul_mem _ _ (memR 0))
        (Submodule.smul_mem _ _ (memR 1))) (Submodule.smul_mem _ _ (memR 2)))
  have hli_fam : LinearIndependent ℝ fam := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three] at hc
    change (c (Sum.inl 0) • a3TypoVec 0 + c (Sum.inl 1) • a3TypoVec 1 +
        c (Sum.inl 2) • a3TypoVec 2) +
      (c (Sum.inr 0) • a3TypoE + c (Sum.inr 1) • a3TypoF0 + c (Sum.inr 2) • a3TypoEb) = 0 at hc
    have pair_eq (w : A3TypoLie) :
        c (Sum.inl 0) * a3TypoBilin (a3TypoVec 0) w + c (Sum.inl 1) * a3TypoBilin (a3TypoVec 1) w +
          c (Sum.inl 2) * a3TypoBilin (a3TypoVec 2) w + c (Sum.inr 0) * a3TypoBilin a3TypoE w +
          c (Sum.inr 1) * a3TypoBilin a3TypoF0 w + c (Sum.inr 2) * a3TypoBilin a3TypoEb w = 0 := by
      have h := congrArg (fun z ↦ a3TypoBilin z w) hc
      simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, smul_eq_mul] at h
      linarith
    have c0 : c (Sum.inl 0) = 0 := by
      simpa [a3TypoBilin, a3TypoVec, a3TypoE, a3TypoF0, a3TypoEb, a3TypoSo2Gen] using
        pair_eq (a3TypoVec 0)
    have c1 : c (Sum.inl 1) = 0 := by
      simpa [a3TypoBilin, a3TypoVec, a3TypoE, a3TypoF0, a3TypoEb, a3TypoSo2Gen] using
        pair_eq (a3TypoVec 1)
    have c2 : c (Sum.inl 2) = 0 := by
      simpa [a3TypoBilin, a3TypoVec, a3TypoE, a3TypoF0, a3TypoEb, a3TypoSo2Gen] using
        pair_eq (a3TypoVec 2)
    have r0 : c (Sum.inr 0) = 0 := by
      simpa [a3TypoBilin, a3TypoVec, a3TypoE, a3TypoF0, a3TypoEb, a3TypoSo2Gen] using
        pair_eq a3TypoEb
    have r1 : c (Sum.inr 1) = 0 := by
      simpa [a3TypoBilin, a3TypoVec, a3TypoE, a3TypoF0, a3TypoEb, a3TypoSo2Gen] using
        pair_eq a3TypoF0
    have r2 : c (Sum.inr 2) = 0 := by
      simpa [a3TypoBilin, a3TypoVec, a3TypoE, a3TypoF0, a3TypoEb, a3TypoSo2Gen] using
        pair_eq a3TypoE
    rintro (i | j)
    · fin_cases i <;> assumption
    · fin_cases j <;> assumption
  let B := Module.Basis.mk hli_fam hsp_fam.ge
  rw [Module.finrank_eq_card_basis B]
  decide

private theorem a3Typo_isDecomp :
    IsA3EigenspaceDecomp a3TypoBilin a3TypoOp a3TypoH a3TypoE a3TypoF0 a3TypoEb a3TypoAlpha 0 := by
  have hSA : IsGSelfAdjoint a3TypoBilin a3TypoOp := fun p q ↦ by
    simp [a3TypoBilin, a3TypoOp]
    ring
  have hα : Function.Injective a3TypoAlpha := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [a3TypoAlpha] at hij ⊢
  have htop : (⨆ i, a3TypoH i) ⊔ Submodule.span ℝ {a3TypoE, a3TypoF0, a3TypoEb} = ⊤ := by
    rw [eq_top_iff]
    intro p _
    rw [a3Typo_decomp_all p]
    refine Submodule.add_mem_sup ?_ ?_
    · exact add_mem (add_mem
        (le_iSup a3TypoH 0 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (le_iSup a3TypoH 1 (Submodule.smul_mem _ _ (Submodule.subset_span rfl))))
        (le_iSup a3TypoH 2 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    · exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hAvec (i : Fin 3) : a3TypoOp (a3TypoVec i) = a3TypoAlpha i • a3TypoVec i := by
    refine Prod.ext (Subtype.ext ?_) (by ext r; fin_cases i <;> fin_cases r <;>
      simp [a3TypoOp, a3TypoVec, a3TypoAlpha])
    ext r s; fin_cases i <;> fin_cases r <;> fin_cases s <;>
      simp [a3TypoOp, a3TypoVec, a3TypoAlpha]
  rw [isA3EigenspaceDecomp_iff]
  refine ⟨hSA, hα, htop, fun i u hu ↦ ?_,
    by simp [a3TypoBilin, a3TypoE, a3TypoSo2Gen],
    by simp [a3TypoBilin, a3TypoEb, a3TypoSo2Gen],
    by simp [a3TypoBilin, a3TypoE, a3TypoF0, a3TypoSo2Gen],
    by simp [a3TypoBilin, a3TypoEb, a3TypoF0, a3TypoSo2Gen],
    by simp [a3TypoBilin, a3TypoE, a3TypoEb, a3TypoSo2Gen],
    by simp [a3TypoBilin, a3TypoF0, a3TypoSo2Gen],
    fun i u hu ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    fin_cases i <;> simp [a3TypoBilin, a3TypoVec, a3TypoE, a3TypoF0, a3TypoEb, a3TypoSo2Gen]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul, hAvec i, smul_comm]
  · refine Prod.ext (Subtype.ext ?_) (by ext r; fin_cases r <;> simp [a3TypoOp, a3TypoE])
    ext r s; fin_cases r <;> fin_cases s <;> simp [a3TypoOp, a3TypoE]
  · refine Prod.ext (Subtype.ext ?_)
      (by ext r; fin_cases r <;> simp [a3TypoOp, a3TypoE, a3TypoF0])
    ext r s; fin_cases r <;> fin_cases s <;> simp [a3TypoOp, a3TypoE, a3TypoF0]
  · refine Prod.ext (Subtype.ext ?_)
      (by ext r; fin_cases r <;> simp [a3TypoOp, a3TypoF0, a3TypoEb])
    ext r s; fin_cases r <;> fin_cases s <;> simp [a3TypoOp, a3TypoF0, a3TypoEb]

/-- Concrete 6-dimensional Lorentzian Lie algebra
`LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × (Fin 3 → LieAlgebra.Orthogonal.so (Fin 2) ℝ)` on which
`A` admits a genuine `{n, a3}` eigenspace decomposition with three 1-dimensional eigenspaces
`H 0`, `H 1`, `H 2` (`α = ![0, 1, 2]`, `a = 0`) and satisfies the pairwise-eigenspace, radical,
and mixed bracket equations together with the `u_j ∈ H k` variant of the triple-eigenspace
relation, while `¬ IsCodazziOp g hg.nondegenerate A` holds. -/
theorem counterexample_prop_a3_item2_typo :
    ∃ (g : LinearMap.BilinForm ℝ
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × (Fin 3 → LieAlgebra.Orthogonal.so (Fin 2) ℝ)))
      (hg : IsLorentzianBilin g)
      (A : (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ×
          (Fin 3 → LieAlgebra.Orthogonal.so (Fin 2) ℝ)) →ₗ[ℝ]
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × (Fin 3 → LieAlgebra.Orthogonal.so (Fin 2) ℝ)))
      (H : Fin 3 → Submodule ℝ
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × (Fin 3 → LieAlgebra.Orthogonal.so (Fin 2) ℝ)))
      (e f₀ eb :
        LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × (Fin 3 → LieAlgebra.Orthogonal.so (Fin 2) ℝ))
      (α : Fin 3 → ℝ) (a : ℝ),
      Module.finrank ℝ
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ×
          (Fin 3 → LieAlgebra.Orthogonal.so (Fin 2) ℝ)) = 6 ∧
      IsA3EigenspaceDecomp g A H e f₀ eb α a ∧
      (∀ i j, i ≠ j → ∀ u ∈ H i, ∀ v ∈ H i, ∀ w ∈ H j,
        g ⁅u, v⁆ w = 0 ∧ g ⁅w, u⁆ v + g ⁅w, v⁆ u = 0) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u_i ∈ H i, ∀ u_j ∈ H k, ∀ u_k ∈ H k,
        (α i - α j) ^ 2 * g ⁅u_j, u_k⁆ u_i + (α j - α k) ^ 2 * g ⁅u_j, u_i⁆ u_k = 0) ∧
      (g ⁅e, f₀⁆ e = 0 ∧ g ⁅f₀, e⁆ f₀ = 0 ∧ g ⁅e, eb⁆ e = 0 ∧
        3 * g ⁅e, eb⁆ f₀ - g ⁅e, f₀⁆ eb + g ⁅f₀, eb⁆ e = 0 ∧
        2 * g ⁅eb, f₀⁆ f₀ - g ⁅eb, e⁆ eb = 0 ∧
        3 * g ⁅eb, f₀⁆ e - g ⁅eb, e⁆ f₀ + g ⁅e, f₀⁆ eb = 0) ∧
      (∀ i j, ∀ u_i ∈ H i, ∀ v_j ∈ H j,
        (2 * a - α i - α j) * g ⁅u_i, v_j⁆ e + (α j - α i) * g ⁅u_i, e⁆ v_j +
          (α j - α i) * g ⁅v_j, e⁆ u_i = 0 ∧
        2 * g ⁅u_i, v_j⁆ e + (2 * a - α i - α j) * g ⁅u_i, v_j⁆ f₀ +
          (α j - α i) * g ⁅u_i, f₀⁆ v_j + (α j - α i) * g ⁅v_j, f₀⁆ u_i = 0 ∧
        2 * g ⁅u_i, v_j⁆ f₀ + (2 * a - α i - α j) * g ⁅u_i, v_j⁆ eb +
          (α j - α i) * g ⁅u_i, eb⁆ v_j + (α j - α i) * g ⁅v_j, eb⁆ u_i = 0 ∧
        (2 * α j - α i - a) * g ⁅u_i, e⁆ v_j + (a - α i) * g ⁅e, v_j⁆ u_i +
          (a - α i) * g ⁅u_i, v_j⁆ e = 0 ∧
        -g ⁅u_i, e⁆ v_j - g ⁅v_j, e⁆ u_i + (2 * α j - α i - a) * g ⁅u_i, f₀⁆ v_j +
          (a - α i) * g ⁅f₀, v_j⁆ u_i + (a - α i) * g ⁅u_i, v_j⁆ f₀ +
          g ⁅u_i, v_j⁆ e = 0 ∧
        -g ⁅u_i, f₀⁆ v_j - g ⁅v_j, f₀⁆ u_i + (2 * α j - α i - a) * g ⁅u_i, eb⁆ v_j +
          (a - α i) * g ⁅eb, v_j⁆ u_i + (a - α i) * g ⁅u_i, v_j⁆ eb +
          g ⁅u_i, v_j⁆ f₀ = 0) ∧
      (∀ i, ∀ u_i ∈ H i,
        (2 * α i - 2 * a) * g ⁅e, f₀⁆ u_i + 2 * g ⁅e, u_i⁆ e = 0 ∧
        (2 * α i - 2 * a) * g ⁅e, eb⁆ u_i - g ⁅e, f₀⁆ u_i +
          g ⁅f₀, u_i⁆ e + g ⁅e, u_i⁆ f₀ = 0 ∧
        (2 * α i - 2 * a) * g ⁅f₀, eb⁆ u_i - g ⁅e, eb⁆ u_i -
          g ⁅eb, u_i⁆ e - g ⁅e, u_i⁆ eb + 2 * g ⁅f₀, u_i⁆ f₀ = 0 ∧
        2 * (a - α i) * g ⁅e, u_i⁆ e = 0 ∧
        3 * g ⁅f₀, u_i⁆ e + 2 * (a - α i) * g ⁅f₀, u_i⁆ f₀ -
          g ⁅e, u_i⁆ f₀ - g ⁅e, f₀⁆ u_i = 0 ∧
        3 * g ⁅eb, u_i⁆ f₀ + 2 * (a - α i) * g ⁅eb, u_i⁆ eb -
          g ⁅f₀, u_i⁆ eb - g ⁅f₀, eb⁆ u_i = 0 ∧
        2 * g ⁅e, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ f₀ +
          (a - α i) * g ⁅f₀, u_i⁆ e + (α i - a) * g ⁅e, f₀⁆ u_i = 0 ∧
        (a - α i) * g ⁅f₀, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ f₀ +
          (a - α i) * g ⁅e, f₀⁆ u_i = 0 ∧
        2 * g ⁅e, u_i⁆ f₀ + (a - α i) * g ⁅e, u_i⁆ eb +
          (a - α i) * g ⁅eb, u_i⁆ e + (a - α i) * g ⁅eb, e⁆ u_i = 0 ∧
        (a - α i) * g ⁅eb, u_i⁆ e + (a - α i) * g ⁅e, u_i⁆ eb -
          g ⁅f₀, u_i⁆ e + g ⁅e, u_i⁆ f₀ + g ⁅e, f₀⁆ u_i +
          (a - α i) * g ⁅e, eb⁆ u_i = 0 ∧
        2 * g ⁅f₀, u_i⁆ f₀ + (a - α i) * g ⁅f₀, u_i⁆ eb -
          g ⁅e, u_i⁆ eb + g ⁅eb, u_i⁆ e + (a - α i) * g ⁅eb, u_i⁆ f₀ +
          (α i - a) * g ⁅f₀, eb⁆ u_i - g ⁅e, eb⁆ u_i = 0 ∧
        2 * g ⁅eb, u_i⁆ e + (a - α i) * g ⁅eb, u_i⁆ f₀ +
          (a - α i) * g ⁅f₀, u_i⁆ eb + (a - α i) * g ⁅f₀, eb⁆ u_i = 0) ∧
      ¬ IsCodazziOp g hg.nondegenerate A := by
  have hcent_snd (z : Fin 3 → LieAlgebra.Orthogonal.so (Fin 2) ℝ) (x : A3TypoLie) :
      ⁅((0 : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ), z), x⁆ = 0 :=
    Prod.ext (zero_lie x.1) (funext fun k ↦ a3TypoSo2_lie_zero (z k) (x.2 k))
  have hcent_e (x : A3TypoLie) : ⁅a3TypoE, x⁆ = 0 := hcent_snd _ x
  have hcent_f (x : A3TypoLie) : ⁅a3TypoF0, x⁆ = 0 := hcent_snd _ x
  have hcent_eb (x : A3TypoLie) : ⁅a3TypoEb, x⁆ = 0 := hcent_snd _ x
  have hcent_e' (x : A3TypoLie) : ⁅x, a3TypoE⁆ = 0 := by
    rw [← lie_skew x a3TypoE, hcent_e, neg_zero]
  have hcent_f' (x : A3TypoLie) : ⁅x, a3TypoF0⁆ = 0 := by
    rw [← lie_skew x a3TypoF0, hcent_f, neg_zero]
  have hcent_eb' (x : A3TypoLie) : ⁅x, a3TypoEb⁆ = 0 := by
    rw [← lie_skew x a3TypoEb, hcent_eb, neg_zero]
  have hc1 : ∀ i j, i ≠ j → ∀ u ∈ a3TypoH i, ∀ v ∈ a3TypoH i, ∀ w ∈ a3TypoH j,
      a3TypoBilin ⁅u, v⁆ w = 0 ∧ a3TypoBilin ⁅w, u⁆ v + a3TypoBilin ⁅w, v⁆ u = 0 := by
    intro i j _ u hu v hv w hw
    obtain ⟨cu, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨cv, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨cw, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp only [smul_lie, lie_smul, lie_self, smul_zero, map_zero, LinearMap.zero_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, (a3TypoVec_orth j i).1, mul_zero, add_zero, and_self]
  have hc2 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ∀ u_i ∈ a3TypoH i, ∀ u_j ∈ a3TypoH k, ∀ u_k ∈ a3TypoH k,
        (a3TypoAlpha i - a3TypoAlpha j) ^ 2 * a3TypoBilin ⁅u_j, u_k⁆ u_i +
          (a3TypoAlpha j - a3TypoAlpha k) ^ 2 * a3TypoBilin ⁅u_j, u_i⁆ u_k = 0 := by
    intro i j k _ _ _ u_i hu_i u_j hu_j u_k hu_k
    obtain ⟨ci, rfl⟩ := Submodule.mem_span_singleton.mp hu_i
    obtain ⟨cj, rfl⟩ := Submodule.mem_span_singleton.mp hu_j
    obtain ⟨ck, rfl⟩ := Submodule.mem_span_singleton.mp hu_k
    have hki : a3TypoBilin ⁅a3TypoVec k, a3TypoVec i⁆ (a3TypoVec k) = 0 := by
      rw [← lie_skew (a3TypoVec k) (a3TypoVec i), map_neg, LinearMap.neg_apply,
        (a3TypoVec_orth i k).1, neg_zero]
    simp only [smul_lie, lie_smul, lie_self, smul_zero, map_zero, LinearMap.zero_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hki, mul_zero, add_zero]
  have hnot : ¬ IsCodazziOp a3TypoBilin a3TypoBilin_isLorentzian.nondegenerate a3TypoOp := by
    let _ : FiniteDimensional ℝ A3TypoLie :=
      Module.finite_of_finrank_pos (by rw [a3Typo_finrank]; decide)
    rw [isCodazziOp_a3_prelim_iff a3TypoBilin_isLorentzian a3Typo_isDecomp]
    rintro ⟨-, h2, -⟩
    have hbad := h2 0 1 2 (by decide) (by decide) (by decide)
      (a3TypoVec 0) (Submodule.subset_span rfl)
      (a3TypoVec 1) (Submodule.subset_span rfl)
      (a3TypoVec 2) (Submodule.subset_span rfl)
    have hb12 : a3TypoBilin ⁅a3TypoVec 1, a3TypoVec 2⁆ (a3TypoVec 0) = -2 := by
      rw [a3Typo_lie_12]
      simp [a3TypoBilin, a3TypoVec]
      norm_num
    have hb10 : a3TypoBilin ⁅a3TypoVec 1, a3TypoVec 0⁆ (a3TypoVec 2) = -2 := by
      rw [← lie_skew (a3TypoVec 1) (a3TypoVec 0), a3Typo_lie_01]
      simp [a3TypoBilin, a3TypoVec]
      norm_num
    rw [hb12, hb10] at hbad
    simp [a3TypoAlpha] at hbad
    norm_num at hbad
  refine ⟨a3TypoBilin, a3TypoBilin_isLorentzian, a3TypoOp, a3TypoH, a3TypoE, a3TypoF0, a3TypoEb,
    a3TypoAlpha, 0, a3Typo_finrank, a3Typo_isDecomp, hc1, hc2, ?_, ?_, ?_, hnot⟩
  · simp [hcent_e, hcent_f, hcent_eb]
  · intro i j u_i hu_i v_j hv_j
    obtain ⟨ci, rfl⟩ := Submodule.mem_span_singleton.mp hu_i
    obtain ⟨cj, rfl⟩ := Submodule.mem_span_singleton.mp hv_j
    simp only [hcent_e, hcent_f, hcent_eb, hcent_e', hcent_f', hcent_eb', smul_lie, lie_smul,
      map_smul, map_zero, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
      (a3TypoVec_orth i j).2.1, (a3TypoVec_orth i j).2.2.1, (a3TypoVec_orth i j).2.2.2]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  · intro i u_i _
    simp [hcent_e, hcent_f, hcent_eb]

end A3TypoCounterexample

end Papers.arxiv_2402_16381
