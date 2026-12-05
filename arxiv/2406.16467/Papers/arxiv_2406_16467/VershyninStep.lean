module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "Almost Auerbach,
   Markushevich and Schauder bases in Hilbert and Banach spaces", arXiv:2406.16467,
   https://arxiv.org/abs/2406.16467v1, DOI: https://doi.org/10.1016/j.jfa.2025.110895. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16467.Defs
public import Papers.arxiv_2406_16467.QuotientDvoretzky

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Vershynin's Inductive Block Perturbation Method and `(1 + εₙ)`-Bounded Markushevich Bases

This module formalizes under standard Lean axioms Vershynin's inductive block perturbation
construction over `ℝ` and `ℂ` (`[RCLike 𝕜]`) for `(1 + εₙ)`-bounded Markushevich bases under the
square-divergence condition `∑ (ε n)^2 = ∞`, used in Anton Tselishchev, *Almost Auerbach,
Markushevich and Schauder bases in Hilbert and Banach spaces* (`arXiv:2406.16467`).

Starting from finite biorthogonal prefixes satisfying `‖x n‖ * ‖f n‖ ≤ 1 + ε n`, we establish:
1. Single-step unit-norm Auerbach prefix extension via Day's Birkhoff–James lemma.
2. Orthogonal matrix row decomposition extending a prescribed unit vector `α` in `ℝ^(N + 1)` so
   that the tail rows `w i` satisfy `α i * α i' + ⟪w i, w i'⟫ = δ_{i, i'}` and `∑ i, α i • w i = 0`.
3. Primal Vershynin block extension: using simultaneous Quotient-Dvoretzky embeddings into `X` and
   Hahn–Banach dual extensions, any finite valid prefix can be extended to capture an arbitrary
   target vector `u : X` in its linear span while preserving `‖x' n‖ * ‖f' n‖ ≤ 1 + ε n`.
4. Dual Vershynin block extension: using simultaneous Quotient-Dvoretzky embeddings into
   `StrongDual 𝕜 X` and Helly's finite-functional interpolation lemma, any finite valid prefix can
   be extended to capture an arbitrary target functional `ψ : StrongDual 𝕜 X` in its dual span
   while preserving `‖x' n‖ * ‖f' n‖ ≤ 1 + ε n`.
5. Existence of countable dense primal and total dual sequences in any separable normed space, and
   inductive stage gluing yielding Vershynin's `(1 + εₙ)`-bounded Markushevich basis theorem in any
   infinite-dimensional separable normed space whenever `∑ (ε n)^2` diverges.

## Main declarations

- `Papers.arxiv_2406_16467.IsValidPrefix`,
  `Papers.arxiv_2406_16467.ExtendsPrefix`,
  `Papers.arxiv_2406_16467.ExtendsPrefix.refl`,
  `Papers.arxiv_2406_16467.ExtendsPrefix.trans`
- `Papers.arxiv_2406_16467.exists_auerbach_step_extension`
- `Papers.arxiv_2406_16467.exists_vershynin_orthogonal_rows`
- `Papers.arxiv_2406_16467.exists_primal_vershynin_block_extension`
- `Papers.arxiv_2406_16467.exists_dual_vershynin_block_extension`
- `Papers.arxiv_2406_16467.exists_oneAddBoundedBiorthogonal_of_validPrefix_chain`
- `Papers.arxiv_2406_16467.exists_denseRange_and_isTotalDual`
- `Papers.arxiv_2406_16467.exists_isOneAddBoundedMarkushevichBasis_of_not_summable_sq`

## Source correspondence

- Section 1.1 (`main.tex` line 78): Vershynin's theorem (`[Ver99]`) that every infinite-dimensional
  separable Banach space admits a `(1 + εₙ)`-bounded Markushevich basis whenever `∑ εₙ^2 = ∞`.
- Section 1.2 (`main.tex` lines 103–107): Primal and dual Vershynin Dvoretzky-block extension steps
  underlying the transfer of finite-dimensional biorthogonal blocks to general separable Banach
  spaces.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_16467

open Filter InnerProductSpace Set Topology
open scoped BigOperators

/-! ### Finite valid prefixes and Day's single-step Auerbach extension -/

section PrefixState

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A finite indexed pair `(x, f)` on `Fin K` is a **valid `(1 + ε)`-prefix** if `(x, f)` is
continuously biorthogonal and satisfies `‖x n‖ * ‖f n‖ ≤ 1 + ε n.1` for every `n : Fin K`. -/
def IsValidPrefix (ε : ℕ → ℝ) {K : ℕ} (x : Fin K → X) (f : Fin K → StrongDual 𝕜 X) : Prop :=
  NormedSpace.IsBiorthogonal x f ∧ ∀ n : Fin K, ‖x n‖ * ‖f n‖ ≤ 1 + ε n.1

/-- Definitional unfolding of `IsValidPrefix`. -/
theorem isValidPrefix_def (ε : ℕ → ℝ) {K : ℕ} (x : Fin K → X) (f : Fin K → StrongDual 𝕜 X) :
    IsValidPrefix ε x f =
      (NormedSpace.IsBiorthogonal x f ∧ ∀ n : Fin K, ‖x n‖ * ‖f n‖ ≤ 1 + ε n.1) := by
  rfl

/-- Characterization of `IsValidPrefix`. -/
@[simp, grind =]
theorem isValidPrefix_iff {ε : ℕ → ℝ} {K : ℕ} {x : Fin K → X} {f : Fin K → StrongDual 𝕜 X} :
    IsValidPrefix ε x f ↔
      NormedSpace.IsBiorthogonal x f ∧ ∀ n : Fin K, ‖x n‖ * ‖f n‖ ≤ 1 + ε n.1 := by
  rfl

/-- Underlying continuous biorthogonality of a valid finite prefix. -/
theorem IsValidPrefix.isBiorthogonal {ε : ℕ → ℝ} {K : ℕ} {x : Fin K → X}
    {f : Fin K → StrongDual 𝕜 X} (h : IsValidPrefix ε x f) :
    NormedSpace.IsBiorthogonal x f :=
  h.1

/-- Pointwise norm-product bound `‖x n‖ * ‖f n‖ ≤ 1 + ε n.1` of a valid finite prefix. -/
theorem IsValidPrefix.norm_mul_le {ε : ℕ → ℝ} {K : ℕ} {x : Fin K → X}
    {f : Fin K → StrongDual 𝕜 X} (h : IsValidPrefix ε x f) (n : Fin K) :
    ‖x n‖ * ‖f n‖ ≤ 1 + ε n.1 :=
  h.2 n

/-- Every `Fin 0`-indexed pair is vacuously a valid `(1 + ε)`-prefix. -/
theorem isValidPrefix_zero (ε : ℕ → ℝ) (x : Fin 0 → X) (f : Fin 0 → StrongDual 𝕜 X) :
    IsValidPrefix ε x f := by
  rw [isValidPrefix_iff, NormedSpace.isBiorthogonal_iff]
  exact ⟨⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i⟩

/-- A finite indexed pair `(x', f')` on `Fin K'` **extends** `(x, f)` on `Fin K` if `K ≤ K'` and
`(x', f')` agrees with `(x, f)` on the initial `K` indices. -/
def ExtendsPrefix {K K' : ℕ} (x : Fin K → X) (f : Fin K → StrongDual 𝕜 X)
    (x' : Fin K' → X) (f' : Fin K' → StrongDual 𝕜 X) : Prop :=
  ∃ h : K ≤ K', ∀ n : Fin K,
    x' ⟨n.1, n.2.trans_le h⟩ = x n ∧ f' ⟨n.1, n.2.trans_le h⟩ = f n

/-- Definitional unfolding of `ExtendsPrefix`. -/
theorem extendsPrefix_def {K K' : ℕ} (x : Fin K → X) (f : Fin K → StrongDual 𝕜 X)
    (x' : Fin K' → X) (f' : Fin K' → StrongDual 𝕜 X) :
    ExtendsPrefix x f x' f' =
      ∃ h : K ≤ K', ∀ n : Fin K,
        x' ⟨n.1, n.2.trans_le h⟩ = x n ∧ f' ⟨n.1, n.2.trans_le h⟩ = f n := by
  rfl

/-- Characterization of `ExtendsPrefix`. -/
@[simp, grind =]
theorem extendsPrefix_iff {K K' : ℕ} {x : Fin K → X} {f : Fin K → StrongDual 𝕜 X}
    {x' : Fin K' → X} {f' : Fin K' → StrongDual 𝕜 X} :
    ExtendsPrefix x f x' f' ↔
      ∃ h : K ≤ K', ∀ n : Fin K,
        x' ⟨n.1, n.2.trans_le h⟩ = x n ∧ f' ⟨n.1, n.2.trans_le h⟩ = f n := by
  rfl

/-- Reflexivity of `ExtendsPrefix`. -/
theorem ExtendsPrefix.refl {K : ℕ} (x : Fin K → X) (f : Fin K → StrongDual 𝕜 X) :
    ExtendsPrefix x f x f :=
  ⟨le_rfl, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Transitivity of `ExtendsPrefix`. -/
theorem ExtendsPrefix.trans {K₁ K₂ K₃ : ℕ}
    {x₁ : Fin K₁ → X} {f₁ : Fin K₁ → StrongDual 𝕜 X}
    {x₂ : Fin K₂ → X} {f₂ : Fin K₂ → StrongDual 𝕜 X}
    {x₃ : Fin K₃ → X} {f₃ : Fin K₃ → StrongDual 𝕜 X}
    (h₁₂ : ExtendsPrefix x₁ f₁ x₂ f₂) (h₂₃ : ExtendsPrefix x₂ f₂ x₃ f₃) :
    ExtendsPrefix x₁ f₁ x₃ f₃ := by
  obtain ⟨hle₁, h₁⟩ := h₁₂
  obtain ⟨hle₂, h₂⟩ := h₂₃
  refine ⟨hle₁.trans hle₂, fun n ↦ ?_⟩
  have hn₂ := h₂ ⟨n.1, n.2.trans_le hle₁⟩
  have hn₁ := h₁ n
  exact ⟨hn₂.1.trans hn₁.1, hn₂.2.trans hn₁.2⟩

/-- Length monotonicity `K ≤ K'` from `ExtendsPrefix x f x' f'`. -/
theorem ExtendsPrefix.le {K K' : ℕ} {x : Fin K → X} {f : Fin K → StrongDual 𝕜 X}
    {x' : Fin K' → X} {f' : Fin K' → StrongDual 𝕜 X} (h : ExtendsPrefix x f x' f') :
    K ≤ K' :=
  h.choose

/-- Extending a finite prefix preserves the primal range `Set.range x ⊆ Set.range x'`. -/
theorem ExtendsPrefix.range_left_subset {K K' : ℕ} {x : Fin K → X}
    {f : Fin K → StrongDual 𝕜 X} {x' : Fin K' → X} {f' : Fin K' → StrongDual 𝕜 X}
    (h : ExtendsPrefix x f x' f') : Set.range x ⊆ Set.range x' := by
  obtain ⟨hle, heq⟩ := h
  rintro _ ⟨n, rfl⟩
  exact ⟨⟨n.1, n.2.trans_le hle⟩, (heq n).1⟩

/-- Extending a finite prefix preserves the dual range `Set.range f ⊆ Set.range f'`. -/
theorem ExtendsPrefix.range_right_subset {K K' : ℕ} {x : Fin K → X}
    {f : Fin K → StrongDual 𝕜 X} {x' : Fin K' → X} {f' : Fin K' → StrongDual 𝕜 X}
    (h : ExtendsPrefix x f x' f') : Set.range f ⊆ Set.range f' := by
  obtain ⟨hle, heq⟩ := h
  rintro _ ⟨n, rfl⟩
  exact ⟨⟨n.1, n.2.trans_le hle⟩, (heq n).2⟩

/-- Extending a finite prefix enlarges the primal linear span. -/
theorem ExtendsPrefix.span_left_le {K K' : ℕ} {x : Fin K → X}
    {f : Fin K → StrongDual 𝕜 X} {x' : Fin K' → X} {f' : Fin K' → StrongDual 𝕜 X}
    (h : ExtendsPrefix x f x' f') :
    Submodule.span 𝕜 (Set.range x) ≤ Submodule.span 𝕜 (Set.range x') :=
  Submodule.span_mono h.range_left_subset

/-- Extending a finite prefix enlarges the dual linear span. -/
theorem ExtendsPrefix.span_right_le {K K' : ℕ} {x : Fin K → X}
    {f : Fin K → StrongDual 𝕜 X} {x' : Fin K' → X} {f' : Fin K' → StrongDual 𝕜 X}
    (h : ExtendsPrefix x f x' f') :
    Submodule.span 𝕜 (Set.range f) ≤ Submodule.span 𝕜 (Set.range f') :=
  Submodule.span_mono h.range_right_subset

/-- **Single-step Auerbach prefix extension.** In an infinite-dimensional normed space `X` over `𝕜`,
any valid `(1 + ε)`-prefix on `Fin K` (with `ε` nonnegative) extends to a valid `(1 + ε)`-prefix on
`Fin (K + 1)` whose new vector and functional both have norm `1`. -/
theorem exists_auerbach_step_extension
    (hX : ¬ FiniteDimensional 𝕜 X) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    {K : ℕ} (x : Fin K → X) (f : Fin K → StrongDual 𝕜 X) (hpref : IsValidPrefix ε x f) :
    ∃ (x' : Fin (K + 1) → X) (f' : Fin (K + 1) → StrongDual 𝕜 X),
      ExtendsPrefix x f x' f' ∧ IsValidPrefix ε x' f' ∧
        ‖x' (Fin.last K)‖ = 1 ∧ ‖f' (Fin.last K)‖ = 1 := by
  let E : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range x)
  have : FiniteDimensional 𝕜 E := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
  obtain ⟨u, uStar, hu_ker, huStar_E, huStar_u, hu_norm, huStar_norm⟩ :=
    exists_isAuerbach_pair_ortho_subspace hX E f
  let x' : Fin (K + 1) → X := Fin.snoc x u
  let f' : Fin (K + 1) → StrongDual 𝕜 X := Fin.snoc f uStar
  refine ⟨x', f', ⟨Nat.le_succ K, fun n ↦ ?_⟩, ?_, ?_, ?_⟩
  · have hcast : (⟨n.1, n.2.trans_le (Nat.le_succ K)⟩ : Fin (K + 1)) = n.castSucc := rfl
    rw [hcast]
    exact ⟨by simp [x'], by simp [f']⟩
  · rw [isValidPrefix_iff, NormedSpace.isBiorthogonal_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simp [x', f', huStar_u]
      | cast n => simp [x', f', hpref.1.apply_same n]
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact (hij rfl).elim
        | cast m =>
          simp only [x', f', Fin.snoc_last, Fin.snoc_castSucc]
          exact huStar_E (x m) (Submodule.subset_span (Set.mem_range_self m))
      | cast n =>
        induction j using Fin.lastCases with
        | last => simp [x', f', hu_ker n]
        | cast m =>
          simp only [x', f', Fin.snoc_castSucc]
          exact hpref.1.apply_ne fun hnm ↦ hij (congrArg Fin.castSucc hnm)
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [x', f', Fin.snoc_last, Fin.val_last, hu_norm, huStar_norm, mul_one]
        linarith [hε K]
      | cast n =>
        simp only [x', f', Fin.snoc_castSucc, Fin.val_castSucc]
        exact hpref.2 n
  · simp [x', hu_norm]
  · simp [f', huStar_norm]

end PrefixState

/-! ### Real orthogonal matrix row decomposition for Vershynin rotations -/

section OrthogonalRows

/-- Given a unit vector `α : EuclideanSpace ℝ (Fin (N + 1))`, extending `α` to an orthonormal basis
of `ℝ^(N + 1)` and reading the last `N` coordinates of its rows produces vectors
`w : Fin (N + 1) → EuclideanSpace ℝ (Fin N)` satisfying row-orthonormality
`α i * α i' + ⟪w i, w i'⟫ = δ_{i, i'}`, `‖w i‖ ≤ 1`, `∑ i, (α i)^2 = 1`, and column-orthogonality
`∑ i, α i • w i = 0`. -/
theorem exists_vershynin_orthogonal_rows
    {N : ℕ} {α : EuclideanSpace ℝ (Fin (N + 1))} (hα : ‖α‖ = 1) :
    ∃ w : Fin (N + 1) → EuclideanSpace ℝ (Fin N),
      (∀ i i' : Fin (N + 1), α i * α i' + inner ℝ (w i) (w i') = if i = i' then 1 else 0) ∧
      (∀ i : Fin (N + 1), (α i) ^ 2 + ‖w i‖ ^ 2 = 1) ∧
      (∀ i : Fin (N + 1), ‖w i‖ ≤ 1) ∧
      (∑ i : Fin (N + 1), (α i) ^ 2 = 1) ∧
      (∑ i : Fin (N + 1), α i • w i = 0) := by
  let s : Set (Fin (N + 1)) := {0}
  have hortho : Orthonormal ℝ (s.domRestrict (fun _ : Fin (N + 1) ↦ α)) := by
    refine ⟨fun ⟨_, _⟩ ↦ hα, fun {i j} hij ↦ ?_⟩
    exfalso
    have heq : (i : Fin (N + 1)) = j :=
      (Set.mem_singleton_iff.mp i.2).trans (Set.mem_singleton_iff.mp j.2).symm
    exact hij (Subtype.ext heq)
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) = Fintype.card (Fin (N + 1)) :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hortho
  have hb0 : b 0 = α := hb 0 (Set.mem_singleton 0)
  let w : Fin (N + 1) → EuclideanSpace ℝ (Fin N) :=
    fun i ↦ WithLp.toLp 2 (fun m : Fin N ↦ b m.succ i)
  have hrepr_single (i j : Fin (N + 1)) :
      b.repr (EuclideanSpace.single i (1 : ℝ)) j = b j i := by
    rw [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply]
    simp [PiLp.single_apply]
  have hrow_ortho (i i' : Fin (N + 1)) :
      α i * α i' + inner ℝ (w i) (w i') = if i = i' then 1 else 0 := by
    have hiso : inner ℝ (b.repr (EuclideanSpace.single i (1 : ℝ)))
        (b.repr (EuclideanSpace.single i' (1 : ℝ))) =
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i' (1 : ℝ)) :=
      b.repr.inner_map_map _ _
    have hrhs : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i' (1 : ℝ)) =
        if i = i' then 1 else 0 := by
      rw [PiLp.inner_apply]
      simp [PiLp.single_apply, eq_comm]
    have hlhs : inner ℝ (b.repr (EuclideanSpace.single i (1 : ℝ)))
        (b.repr (EuclideanSpace.single i' (1 : ℝ))) = α i * α i' + inner ℝ (w i) (w i') := by
      rw [PiLp.inner_apply, Fin.sum_univ_succ]
      simp only [RCLike.inner_apply, conj_trivial, hrepr_single, hb0]
      rw [PiLp.inner_apply]
      congr 1
      ring
    linarith
  have hrow_sq (i : Fin (N + 1)) : (α i) ^ 2 + ‖w i‖ ^ 2 = 1 := by
    have hdiag := hrow_ortho i i
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, ← sq] at hdiag
    exact hdiag
  have hw_le (i : Fin (N + 1)) : ‖w i‖ ≤ 1 := by
    nlinarith [hrow_sq i, sq_nonneg (α i), norm_nonneg (w i)]
  have hα_sq : ∑ i : Fin (N + 1), (α i) ^ 2 = 1 := by
    have hn : ‖α‖ ^ 2 = 1 := by rw [hα, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hw_sum : ∑ i : Fin (N + 1), α i • w i = 0 := by
    ext m
    simp only [PiLp.zero_apply]
    have hsum_apply : (∑ i : Fin (N + 1), α i • w i) m =
        ∑ i : Fin (N + 1), α i * b m.succ i := by
      change (WithLp.ofLp (∑ i : Fin (N + 1), α i • w i)) m = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsum_apply]
    have horth_col : inner ℝ (b m.succ) (b 0) = 0 :=
      b.orthonormal.2 (Fin.succ_ne_zero m)
    rw [hb0, PiLp.inner_apply] at horth_col
    simpa [RCLike.inner_apply, conj_trivial] using horth_col
  exact ⟨w, hrow_ortho, hrow_sq, hw_le, hα_sq, hw_sum⟩

end OrthogonalRows

/-! ### Shared block parameters, scalar promotion, and block assembly helpers -/

section BlockHelpers

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Promotes a real Euclidean vector `u : EuclideanSpace ℝ (Fin N)` to `EuclideanSpace 𝕜 (Fin N)`
via `(u m : 𝕜)`. -/
private def realToRCLikeVec {N : ℕ}
    (u : EuclideanSpace ℝ (Fin N)) : EuclideanSpace 𝕜 (Fin N) :=
  WithLp.toLp 2 (fun m : Fin N ↦ (u m : 𝕜))

private lemma realToRCLikeVec_apply {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) (m : Fin N) :
    (realToRCLikeVec (𝕜 := 𝕜) u) m = (u m : 𝕜) :=
  rfl

private lemma norm_realToRCLikeVec {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    ‖realToRCLikeVec (𝕜 := 𝕜) u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [realToRCLikeVec_apply]

private lemma inner_realToRCLikeVec {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    inner 𝕜 (realToRCLikeVec (𝕜 := 𝕜) u) (realToRCLikeVec (𝕜 := 𝕜) v) =
      ((inner ℝ u v : ℝ) : 𝕜) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [realToRCLikeVec_apply, RCLike.inner_apply]

private lemma sum_smul_realToRCLikeVec {M N : ℕ} (α : Fin M → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin M, (α i : 𝕜) • realToRCLikeVec (𝕜 := 𝕜) (w i) =
      realToRCLikeVec (𝕜 := 𝕜) (∑ i : Fin M, α i • w i) := by
  ext m
  change (WithLp.ofLp (∑ i : Fin M, (α i : 𝕜) • realToRCLikeVec (𝕜 := 𝕜) (w i))) m =
    (((WithLp.ofLp (∑ i : Fin M, α i • w i)) m : ℝ) : 𝕜)
  rw [WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    RCLike.ofReal_mul]
  rfl

private lemma realToRCLikeVec_zero {N : ℕ} :
    realToRCLikeVec (𝕜 := 𝕜) (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  ext m
  simp [realToRCLikeVec_apply]

private lemma euclideanSpace_eq_sum_single {N : ℕ} (v : EuclideanSpace 𝕜 (Fin N)) :
    ∑ m : Fin N, v m • EuclideanSpace.single m (1 : 𝕜) = v := by
  ext m
  change (WithLp.ofLp (∑ m' : Fin N, v m' • EuclideanSpace.single m' (1 : 𝕜))) m = v m
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp

private lemma sqrt_ge_one_specs {M : ℝ} (hM : 1 ≤ M) :
    1 ≤ Real.sqrt M ∧ 0 < Real.sqrt M ∧ (Real.sqrt M) ^ 2 = M := by
  have h1 : 1 ≤ Real.sqrt M := (Real.le_sqrt zero_le_one (by linarith)).mpr (by simpa using hM)
  exact ⟨h1, by linarith, Real.sq_sqrt (by linarith)⟩

private lemma not_summable_min_one_sq_shift {ε : ℕ → ℝ} (_hε : ∀ n, 0 ≤ ε n)
    (hsq : ¬ Summable (fun n : ℕ ↦ (ε n) ^ 2)) (K : ℕ) :
    ¬ Summable (fun j : ℕ ↦ (min (ε (K + j)) 1) ^ 2) := by
  intro hs
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero 1 zero_lt_one
  have heq : (fun j : ℕ ↦ (ε (K + (j + J₀))) ^ 2) =
      fun j : ℕ ↦ (min (ε (K + (j + J₀))) 1) ^ 2 := by
    ext j
    have hd := hJ₀ (j + J₀) (Nat.le_add_left J₀ j)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hd
    have hlt : ε (K + (j + J₀)) < 1 := by
      by_contra hge
      have hmin : min (ε (K + (j + J₀))) 1 = 1 := min_eq_right (not_lt.mp hge)
      rw [hmin, one_pow] at hd
      exact lt_irrefl 1 hd
    rw [min_eq_left hlt.le]
  have hs_shift : Summable (fun j : ℕ ↦ (ε (j + K)) ^ 2) := by
    have hs1 : Summable (fun j : ℕ ↦ (ε (K + (j + J₀))) ^ 2) := by
      rw [heq]
      exact (summable_nat_add_iff J₀).mpr hs
    have hs2 : Summable (fun j : ℕ ↦ (ε (K + j)) ^ 2) :=
      (summable_nat_add_iff (f := fun j ↦ (ε (K + j)) ^ 2) J₀).mp hs1
    simpa [Nat.add_comm K] using hs2
  exact hsq ((summable_nat_add_iff K).mp hs_shift)

/-- Common block-parameter extraction from `¬ Summable (fun n ↦ (ε n)^2)` for a positive threshold
`1 ≤ M` (`s = √M`). -/
private lemma exists_vershynin_block_params {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (hsq : ¬ Summable (fun n : ℕ ↦ (ε n) ^ 2)) (K : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ (L N : ℕ) (J_pos : Finset (Fin L)) (e_pos : Fin (N + 1) ≃ J_pos)
      (α : EuclideanSpace ℝ (Fin (N + 1))) (δ : ℝ),
      0 < L ∧ 1 ≤ N ∧ ‖α‖ = 1 ∧ 0 < δ ∧ δ ≤ 1 / 32 ∧
      (∀ j : Fin L, j ∈ J_pos ↔ 0 < ε (K + j.1)) ∧
      (∀ i : Fin (N + 1),
        Real.sqrt M * |α i| ≤ min (ε (K + (e_pos i).1.1)) 1 / 8 ∧
        δ ≤ min (ε (K + (e_pos i).1.1)) 1 / 32 ∧
        0 < min (ε (K + (e_pos i).1.1)) 1) := by
  have hns := not_summable_min_one_sq_shift hε hsq K
  have hexL : ∃ L : ℕ, 64 * M < ∑ j ∈ Finset.range L, (min (ε (K + j)) 1) ^ 2 := by
    by_contra hall
    push Not at hall
    exact hns (summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hall)
  obtain ⟨L, hL_sum⟩ := hexL
  have hL_pos : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | hpos
    · simp at hL_sum
      linarith
    · exact hpos
  let J_pos : Finset (Fin L) := Finset.univ.filter (fun j : Fin L ↦ 0 < ε (K + j.1))
  have hsum_J : ∑ j ∈ J_pos, (min (ε (K + j.1)) 1) ^ 2 =
      ∑ j ∈ Finset.range L, (min (ε (K + j)) 1) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (min (ε (K + j)) 1) ^ 2) L]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
    simp only [J_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj_not
    have hj0 : ε (K + j.1) = 0 := le_antisymm hj_not (hε (K + j.1))
    simp [hj0]
  have hcard_gt : (64 : ℝ) < (J_pos.card : ℝ) := by
    calc (64 : ℝ) ≤ 64 * M := by linarith
      _ < ∑ j ∈ J_pos, (min (ε (K + j.1)) 1) ^ 2 := by rwa [hsum_J]
      _ ≤ ∑ _j ∈ J_pos, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h0 : 0 ≤ min (ε (K + j.1)) 1 := le_min (hε _) zero_le_one
          have h1 : min (ε (K + j.1)) 1 ≤ 1 := min_le_right _ _
          nlinarith
      _ = (J_pos.card : ℝ) := by simp
  have hcard_nat : 64 < J_pos.card := by exact_mod_cast hcard_gt
  let N : ℕ := J_pos.card - 1
  have hN1 : 1 ≤ N := by omega
  have hcard_eq : Fintype.card (Fin (N + 1)) = Fintype.card J_pos := by
    rw [Fintype.card_fin, Fintype.card_coe]
    omega
  let e_pos : Fin (N + 1) ≃ J_pos := Fintype.equivOfCardEq hcard_eq
  let s : ℝ := Real.sqrt M
  have hs_ge_one : 1 ≤ s := (sqrt_ge_one_specs hM).1
  have hs_pos : 0 < s := (sqrt_ge_one_specs hM).2.1
  have hs_sq : s ^ 2 = M := (sqrt_ge_one_specs hM).2.2
  let m_fn : Fin (N + 1) → ℝ := fun i ↦ min (ε (K + (e_pos i).1.1)) 1
  have hm_pos (i : Fin (N + 1)) : 0 < m_fn i := by
    have hi : 0 < ε (K + (e_pos i).1.1) := (Finset.mem_filter.mp (e_pos i).2).2
    exact lt_min hi zero_lt_one
  have hm_le_one (i : Fin (N + 1)) : m_fn i ≤ 1 := min_le_right _ _
  have hsum_m_sq : 64 * M < ∑ i : Fin (N + 1), (m_fn i) ^ 2 := by
    have heq_sum : ∑ i : Fin (N + 1), (m_fn i) ^ 2 =
        ∑ j ∈ J_pos, (min (ε (K + j.1)) 1) ^ 2 := by
      rw [← Finset.sum_coe_sort J_pos (fun j ↦ (min (ε (K + j.1)) 1) ^ 2)]
      exact Equiv.sum_comp e_pos (fun x : J_pos ↦ (min (ε (K + x.1.1)) 1) ^ 2)
    rw [heq_sum, hsum_J]
    exact hL_sum
  let β_raw : Fin (N + 1) → ℝ := fun i ↦ m_fn i / (8 * s)
  have hsum_β_ge_one : 1 ≤ ∑ i : Fin (N + 1), (β_raw i) ^ 2 := by
    have hsum_eq : ∑ i : Fin (N + 1), (β_raw i) ^ 2 =
        (∑ i : Fin (N + 1), (m_fn i) ^ 2) / (64 * M) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [β_raw]
      rw [div_pow, mul_pow, hs_sq]
      norm_num
    rw [hsum_eq, one_le_div (by positivity)]
    exact hsum_m_sq.le
  let R : ℝ := Real.sqrt (∑ i : Fin (N + 1), (β_raw i) ^ 2)
  have hR_ge_one : 1 ≤ R := by
    rw [Real.le_sqrt zero_le_one (by linarith)]
    linarith
  have hR_pos : 0 < R := by linarith
  have hR_sq : R ^ 2 = ∑ i : Fin (N + 1), (β_raw i) ^ 2 := Real.sq_sqrt (by linarith)
  let α : EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 (fun i ↦ β_raw i / R)
  have hα_norm : ‖α‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
    have hsq_sum : ∑ i : Fin (N + 1), ‖α i‖ ^ 2 =
        (∑ i : Fin (N + 1), (β_raw i) ^ 2) / R ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖β_raw i / R‖ ^ 2 = (β_raw i) ^ 2 / R ^ 2
      rw [Real.norm_eq_abs, sq_abs, div_pow]
    rw [hsq_sum, ← hR_sq, div_self (pow_ne_zero 2 hR_pos.ne')]
  let ε_min : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty m_fn
  have hε_min_pos : 0 < ε_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hm_pos i
  have hε_min_le (i : Fin (N + 1)) : ε_min ≤ m_fn i := Finset.inf'_le m_fn (Finset.mem_univ i)
  let δ : ℝ := ε_min / 32
  refine ⟨L, N, J_pos, e_pos, α, δ, hL_pos, hN1, hα_norm, by positivity, ?_, fun j ↦ ?_,
    fun i ↦ ⟨?_, ?_, hm_pos i⟩⟩
  · have h1 : ε_min ≤ 1 := (hε_min_le 0).trans (hm_le_one 0)
    dsimp [δ]
    linarith
  · simp [J_pos]
  · have hβ_pos : 0 < β_raw i := div_pos (hm_pos i) (by positivity)
    have hα_pos : 0 < α i := div_pos hβ_pos hR_pos
    rw [abs_of_pos hα_pos]
    have hα_le : α i ≤ β_raw i := div_le_self hβ_pos.le hR_ge_one
    calc s * α i ≤ s * β_raw i := mul_le_mul_of_nonneg_left hα_le hs_pos.le
      _ = s * (m_fn i / (8 * s)) := rfl
      _ = m_fn i / 8 := by field_simp [hs_pos.ne']
  · dsimp [δ]
    linarith [hε_min_le i]

/-- Common norm-product estimate for primal and dual Vershynin rotation vectors. -/
private lemma norm_mul_vershynin_le {a b m δ : ℝ} (_ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (_hm0 : 0 ≤ m) (_hm1 : m ≤ 1) (_hδ0 : 0 < δ) (hδm : δ ≤ m / 32)
    (ha : a ≤ (1 - δ)⁻¹ + δ + m / 8) (hb : b ≤ 1 + δ + m / 8) :
    a * b ≤ 1 + m := by
  have hδ_small : δ ≤ 1 / 32 := by linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hinv_le : (1 - δ)⁻¹ ≤ 1 + 2 * δ :=
    (inv_le_iff_one_le_mul₀' h1δ_pos).mpr (by nlinarith)
  have ha_le : a ≤ 1 + m / 4 := by linarith
  have hb_le : b ≤ 1 + m / 4 := by linarith
  have hprod : a * b ≤ (1 + m / 4) * (1 + m / 4) :=
    mul_le_mul ha_le hb_le hb0 (by linarith)
  nlinarith

/-- Iterated Day extension producing `M₀` mutually biorthogonal unit Auerbach pairs orthogonal to
an existing finite system `(x_base, f_base)`. -/
private lemma exists_auerbach_multi_ortho (hX : ¬ FiniteDimensional 𝕜 X)
    {B : ℕ} (x_base : Fin B → X) (f_base : Fin B → StrongDual 𝕜 X) :
    ∀ M₀ : ℕ, ∃ (x_z : Fin M₀ → X) (f_z : Fin M₀ → StrongDual 𝕜 X),
      NormedSpace.IsBiorthogonal x_z f_z ∧
      (∀ r : Fin M₀, ‖x_z r‖ = 1 ∧ ‖f_z r‖ = 1) ∧
      (∀ (b : Fin B) (r : Fin M₀), f_base b (x_z r) = 0 ∧ f_z r (x_base b) = 0)
  | 0 => by
      refine ⟨Fin.elim0, Fin.elim0, ?_, fun r ↦ Fin.elim0 r, fun _ r ↦ Fin.elim0 r⟩
      rw [NormedSpace.isBiorthogonal_iff]
      exact ⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  | M₀ + 1 => by
      obtain ⟨x_z, f_z, hbio_z, hnorm_z, hortho_z⟩ :=
        exists_auerbach_multi_ortho hX x_base f_base M₀
      let x_tot : Fin (B + M₀) → X := Fin.append x_base x_z
      let f_tot : Fin (B + M₀) → StrongDual 𝕜 X := Fin.append f_base f_z
      let E_tot : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range x_tot)
      have : FiniteDimensional 𝕜 E_tot :=
        FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x_tot)
      obtain ⟨u, uStar, hu_ker, huStar_E, huStar_u, hu_norm, huStar_norm⟩ :=
        exists_isAuerbach_pair_ortho_subspace hX E_tot f_tot
      refine ⟨Fin.snoc x_z u, Fin.snoc f_z uStar, ?_, ?_, ?_⟩
      · rw [NormedSpace.isBiorthogonal_iff]
        refine ⟨?_, ?_⟩
        · intro r
          induction r using Fin.lastCases with
          | last => simp [huStar_u]
          | cast s => simp [hbio_z.apply_same s]
        · intro r₁ r₂ hne
          induction r₁ using Fin.lastCases with
          | last =>
            induction r₂ using Fin.lastCases with
            | last => exact (hne rfl).elim
            | cast s₂ =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              have hmem : x_z s₂ ∈ E_tot := by
                have heq : x_tot (Fin.natAdd B s₂) = x_z s₂ := Fin.append_right x_base x_z s₂
                rw [← heq]
                exact Submodule.subset_span (Set.mem_range_self _)
              exact huStar_E _ hmem
          | cast s₁ =>
            induction r₂ using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              have hfk : f_tot (Fin.natAdd B s₁) u = 0 := hu_ker (Fin.natAdd B s₁)
              simpa [f_tot] using hfk
            | cast s₂ =>
              simp only [Fin.snoc_castSucc]
              exact hbio_z.apply_ne fun hs ↦ hne (congrArg Fin.castSucc hs)
      · intro r
        induction r using Fin.lastCases with
        | last => simp [hu_norm, huStar_norm]
        | cast s => simpa using hnorm_z s
      · intro b r
        induction r using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          refine ⟨?_, ?_⟩
          · have hfk : f_tot (Fin.castAdd M₀ b) u = 0 := hu_ker (Fin.castAdd M₀ b)
            simpa [f_tot] using hfk
          · have hmem : x_base b ∈ E_tot := by
              have heq : x_tot (Fin.castAdd M₀ b) = x_base b := Fin.append_left x_base x_z b
              rw [← heq]
              exact Submodule.subset_span (Set.mem_range_self _)
            exact huStar_E _ hmem
        | cast s => simpa using hortho_z b s

/-- Assembles a full valid prefix `(x', f')` on `Fin (K + L)` from positive-support Vershynin pairs
`(x_pos, f_pos)` on `J_pos` while filling `Fin L \ J_pos` with unit Auerbach pairs. -/
private lemma assemble_vershynin_block (hX : ¬ FiniteDimensional 𝕜 X)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    {K L N : ℕ} (x : Fin K → X) (f : Fin K → StrongDual 𝕜 X) (hpref : IsValidPrefix ε x f)
    (J_pos : Finset (Fin L)) (e_pos : Fin (N + 1) ≃ J_pos)
    (x_pos : Fin (N + 1) → X) (f_pos : Fin (N + 1) → StrongDual 𝕜 X)
    (hbio_pos : NormedSpace.IsBiorthogonal x_pos f_pos)
    (hortho_pos : ∀ (n : Fin K) (i : Fin (N + 1)), f n (x_pos i) = 0 ∧ f_pos i (x n) = 0)
    (hbound_pos : ∀ i : Fin (N + 1), ‖x_pos i‖ * ‖f_pos i‖ ≤ 1 + ε (K + (e_pos i).1.1)) :
    ∃ (x' : Fin (K + L) → X) (f' : Fin (K + L) → StrongDual 𝕜 X),
      ExtendsPrefix x f x' f' ∧ IsValidPrefix ε x' f' ∧
      Set.range x_pos ⊆ Set.range x' ∧ Set.range f_pos ⊆ Set.range f' := by
  let J_zero : Finset (Fin L) := Finset.univ \ J_pos
  let M₀ : ℕ := J_zero.card
  have hcard_zero : Fintype.card (Fin M₀) = Fintype.card J_zero := by
    rw [Fintype.card_fin, Fintype.card_coe]
  let e_zero : Fin M₀ ≃ J_zero := Fintype.equivOfCardEq hcard_zero
  let x_base : Fin (K + (N + 1)) → X := Fin.append x x_pos
  let f_base : Fin (K + (N + 1)) → StrongDual 𝕜 X := Fin.append f f_pos
  obtain ⟨x_z, f_z, hbio_z, hnorm_z, hortho_z⟩ :=
    exists_auerbach_multi_ortho hX x_base f_base M₀
  have hmem_zero {j : Fin L} (hj : j ∉ J_pos) : j ∈ J_zero :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  let x_blk : Fin L → X := fun j ↦
    if hj : j ∈ J_pos then x_pos (e_pos.symm ⟨j, hj⟩) else x_z (e_zero.symm ⟨j, hmem_zero hj⟩)
  let f_blk : Fin L → StrongDual 𝕜 X := fun j ↦
    if hj : j ∈ J_pos then f_pos (e_pos.symm ⟨j, hj⟩) else f_z (e_zero.symm ⟨j, hmem_zero hj⟩)
  have hbio_blk : NormedSpace.IsBiorthogonal x_blk f_blk := by
    rw [NormedSpace.isBiorthogonal_iff]
    refine ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩
    · dsimp only [x_blk, f_blk]
      split_ifs with hj
      · exact hbio_pos.apply_same _
      · exact hbio_z.apply_same _
    · dsimp only [x_blk, f_blk]
      by_cases hj₁ : j₁ ∈ J_pos <;> by_cases hj₂ : j₂ ∈ J_pos
      · simp only [dite_eq_left hj₁, dite_eq_left hj₂]
        refine hbio_pos.apply_ne fun heq ↦ hne ?_
        exact congrArg Subtype.val (e_pos.symm.injective heq)
      · simp only [dite_eq_left hj₁, dite_eq_right hj₂]
        have hor := hortho_z (Fin.natAdd K (e_pos.symm ⟨j₁, hj₁⟩))
          (e_zero.symm ⟨j₂, hmem_zero hj₂⟩)
        simpa [f_base] using hor.1
      · simp only [dite_eq_right hj₁, dite_eq_left hj₂]
        have hor := hortho_z (Fin.natAdd K (e_pos.symm ⟨j₂, hj₂⟩))
          (e_zero.symm ⟨j₁, hmem_zero hj₁⟩)
        simpa [x_base] using hor.2
      · simp only [dite_eq_right hj₁, dite_eq_right hj₂]
        refine hbio_z.apply_ne fun heq ↦ hne ?_
        exact congrArg Subtype.val (e_zero.symm.injective heq)
  have hortho_blk (n : Fin K) (j : Fin L) : f n (x_blk j) = 0 ∧ f_blk j (x n) = 0 := by
    dsimp only [x_blk, f_blk]
    split_ifs with hj
    · exact hortho_pos n _
    · have hor := hortho_z (Fin.castAdd (N + 1) n) (e_zero.symm ⟨j, hmem_zero hj⟩)
      simpa [x_base, f_base] using hor
  have hbound_blk (j : Fin L) : ‖x_blk j‖ * ‖f_blk j‖ ≤ 1 + ε (K + j.1) := by
    dsimp only [x_blk, f_blk]
    split_ifs with hj
    · let i := e_pos.symm ⟨j, hj⟩
      have hij : (e_pos i).1 = j := congrArg Subtype.val (e_pos.apply_symm_apply ⟨j, hj⟩)
      simpa [i, hij] using hbound_pos i
    · obtain ⟨hnx, hnf⟩ := hnorm_z (e_zero.symm ⟨j, hmem_zero hj⟩)
      rw [hnx, hnf, mul_one]
      linarith [hε (K + j.1)]
  let x' : Fin (K + L) → X := Fin.append x x_blk
  let f' : Fin (K + L) → StrongDual 𝕜 X := Fin.append f f_blk
  refine ⟨x', f', ⟨Nat.le_add_right K L, fun n ↦ ?_⟩, ?_, ?_, ?_⟩
  · have hcast : (⟨n.1, n.2.trans_le (Nat.le_add_right K L)⟩ : Fin (K + L)) =
        Fin.castAdd L n := rfl
    rw [hcast]
    exact ⟨Fin.append_left x x_blk n, Fin.append_left f f_blk n⟩
  · rw [isValidPrefix_iff, NormedSpace.isBiorthogonal_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro k
      induction k using Fin.addCases with
      | left n => simp [x', f', hpref.1.apply_same n]
      | right j => simp [x', f', hbio_blk.apply_same j]
    · intro k₁ k₂ hne
      induction k₁ using Fin.addCases with
      | left n₁ =>
        induction k₂ using Fin.addCases with
        | left n₂ =>
          simp only [x', f', Fin.append_left]
          exact hpref.1.apply_ne fun hn ↦ hne (congrArg (Fin.castAdd L) hn)
        | right j₂ => simp [x', f', (hortho_blk n₁ j₂).1]
      | right j₁ =>
        induction k₂ using Fin.addCases with
        | left n₂ => simp [x', f', (hortho_blk n₂ j₁).2]
        | right j₂ =>
          simp only [x', f', Fin.append_right]
          exact hbio_blk.apply_ne fun hj ↦ hne (congrArg (Fin.natAdd K) hj)
    · intro k
      induction k using Fin.addCases with
      | left n => simpa [x', f'] using hpref.2 n
      | right j => simpa [x', f'] using hbound_blk j
  · rintro _ ⟨i, rfl⟩
    let j : Fin L := (e_pos i).1
    have hj : j ∈ J_pos := (e_pos i).2
    refine ⟨Fin.natAdd K j, ?_⟩
    simp only [x', Fin.append_right]
    dsimp only [x_blk]
    rw [dite_eq_left hj]
    have hsym : e_pos.symm ⟨j, hj⟩ = i := e_pos.symm_apply_apply i
    rw [hsym]
  · rintro _ ⟨i, rfl⟩
    let j : Fin L := (e_pos i).1
    have hj : j ∈ J_pos := (e_pos i).2
    refine ⟨Fin.natAdd K j, ?_⟩
    simp only [f', Fin.append_right]
    dsimp only [f_blk]
    rw [dite_eq_left hj]
    have hsym : e_pos.symm ⟨j, hj⟩ = i := e_pos.symm_apply_apply i
    rw [hsym]

end BlockHelpers

/-! ### Primal and dual Vershynin block extensions -/

section VershyninBlocks

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Primal Vershynin block extension.** In an infinite-dimensional normed space `X` over `𝕜`,
for any nonnegative sequence `ε : ℕ → ℝ` with `∑ (ε n)^2 = ∞`, any valid `(1 + ε)`-prefix `(x, f)`
on `Fin K`, and any vector `u : X`, there exists a strictly longer valid `(1 + ε)`-prefix `(x', f')`
extending `(x, f)` such that `u ∈ Submodule.span 𝕜 (Set.range x')`. -/
theorem exists_primal_vershynin_block_extension
    (hX : ¬ FiniteDimensional 𝕜 X) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (hsq : ¬ Summable (fun n : ℕ ↦ (ε n) ^ 2))
    {K : ℕ} (x : Fin K → X) (f : Fin K → StrongDual 𝕜 X)
    (hpref : IsValidPrefix ε x f) (u : X) :
    ∃ (K' : ℕ) (x' : Fin K' → X) (f' : Fin K' → StrongDual 𝕜 X),
      K < K' ∧ ExtendsPrefix x f x' f' ∧ IsValidPrefix ε x' f' ∧
      u ∈ Submodule.span 𝕜 (Set.range x') := by
  let u_proj : X := ∑ n : Fin K, f n u • x n
  let u_tilde : X := u - u_proj
  have hu_proj_mem : u_proj ∈ Submodule.span 𝕜 (Set.range x) :=
    Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))
  by_cases hu0 : u_tilde = 0
  · obtain ⟨x', f', hext, hvalid, -, -⟩ := exists_auerbach_step_extension hX hε x f hpref
    have hu_eq : u = u_proj := sub_eq_zero.mp hu0
    refine ⟨K + 1, x', f', Nat.lt_succ_self K, hext, hvalid, ?_⟩
    rw [hu_eq]
    exact hext.span_left_le hu_proj_mem
  · have hcu_pos : 0 < ‖u_tilde‖ := norm_pos_iff.mpr hu0
    have hcu_ne : (‖u_tilde‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hcu_pos.ne'
    let z₀ : X := (‖u_tilde‖ : 𝕜)⁻¹ • u_tilde
    have hz₀_norm : ‖z₀‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hcu_pos,
        inv_mul_cancel₀ hcu_pos.ne']
    have hu_tilde_ker (m : Fin K) : f m u_tilde = 0 := by
      change f m (u - u_proj) = 0
      rw [map_sub]
      have hsum : f m u_proj = f m u := by
        dsimp only [u_proj]
        rw [map_sum]
        calc ∑ n : Fin K, f m (f n u • x n)
            = ∑ n : Fin K, if m = n then f n u else 0 := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [map_smul, hpref.1.apply_eq_ite m n, smul_eq_mul]
              split_ifs <;> simp
          _ = f m u := by simp
      rw [hsum, sub_self]
    have hz₀_ker (m : Fin K) : f m z₀ = 0 := by
      rw [map_smul, hu_tilde_ker m, smul_zero]
    let E : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range x)
    have : FiniteDimensional 𝕜 E := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
    have : IsClosed (E.toAddSubgroup : Set X) := E.isClosed_of_finiteDimensional
    have hz₀_not_E : z₀ ∉ E := by
      intro hzE
      have hid_on_E : ∀ e ∈ E, e = ∑ m : Fin K, f m e • x m := by
        intro e he
        refine Submodule.span_induction ?_ ?_ ?_ ?_ he
        · rintro _ ⟨n, rfl⟩
          symm
          calc ∑ m : Fin K, f m (x n) • x m
              = ∑ m : Fin K, if m = n then x m else 0 := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [hpref.1.apply_eq_ite m n]
                split_ifs <;> simp
            _ = x n := by simp
        · simp
        · intro v₁ v₂ _ _ hv₁ hv₂
          simp only [map_add, add_smul, Finset.sum_add_distrib]
          rw [← hv₁, ← hv₂]
        · intro c v _ hv
          simp only [map_smul, smul_assoc, ← Finset.smul_sum]
          rw [← hv]
      have hz0_eq : z₀ = 0 := by
        rw [hid_on_E z₀ hzE]
        simp [hz₀_ker]
      rw [hz0_eq, norm_zero] at hz₀_norm
      exact zero_ne_one hz₀_norm
    let q : X →L[𝕜] X ⧸ E :=
      E.mkQ.mkContinuous 1 fun v ↦ by simpa [one_mul] using Submodule.Quotient.norm_mk_le E v
    have hqz₀_ne : q z₀ ≠ 0 := by
      change (Submodule.Quotient.mk z₀ : X ⧸ E) ≠ 0
      rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
    have hd₀_pos : 0 < ‖q z₀‖ := norm_pos_iff.mpr hqz₀_ne
    have hd₀_ne : (‖q z₀‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hd₀_pos.ne'
    obtain ⟨g_quot, -, hg_val⟩ := exists_dual_vector 𝕜 (q z₀) hd₀_pos.ne'
    let z₀Star : StrongDual 𝕜 X := (‖q z₀‖ : 𝕜)⁻¹ • (g_quot.comp q)
    have hz₀Star_E (e : X) (he : e ∈ E) : z₀Star e = 0 := by
      have hqe : q e = 0 := (Submodule.Quotient.mk_eq_zero E).mpr he
      simp [z₀Star, hqe]
    have hz₀Star_z₀ : z₀Star z₀ = 1 := by
      change (‖q z₀‖ : 𝕜)⁻¹ * g_quot (q z₀) = 1
      rw [hg_val, inv_mul_cancel₀ hd₀_ne]
    let M : ℝ := max ‖z₀Star‖ 1
    have hM1 : 1 ≤ M := le_max_right _ 1
    let s : ℝ := Real.sqrt M
    have hs_ge_one : 1 ≤ s := (sqrt_ge_one_specs hM1).1
    have hs_pos : 0 < s := (sqrt_ge_one_specs hM1).2.1
    have hs_sq : s ^ 2 = M := (sqrt_ge_one_specs hM1).2.2
    obtain ⟨L, N, J_pos, e_pos, α, δ, hL_pos, _, hα_norm, hδ0, hδ32, _, hparams⟩ :=
      exists_vershynin_block_params hε hsq K hM1
    obtain ⟨w, hw_ortho, _, hw_le, hα_sq, hw_sum⟩ := exists_vershynin_orthogonal_rows hα_norm
    let w_k : Fin (N + 1) → EuclideanSpace 𝕜 (Fin N) := fun i ↦ realToRCLikeVec (w i)
    let x₁ : Fin (K + 1) → X := Fin.snoc x z₀
    let f₁ : Fin (K + 1) → StrongDual 𝕜 X := Fin.snoc f z₀Star
    let E₁ : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range x₁)
    have : FiniteDimensional 𝕜 E₁ := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x₁)
    obtain ⟨T, hT_ker, hT_norm, hT_quot⟩ :=
      exists_quotient_dvoretzky_embedding hX E₁ f₁ N hδ0 (by linarith)
    have hwStar_ex (i : Fin (N + 1)) :
        ∃ φ : StrongDual 𝕜 X,
          (∀ e ∈ E₁, φ e = 0) ∧
          (∀ a : EuclideanSpace 𝕜 (Fin N), φ (T a) = inner 𝕜 (w_k i) a) ∧
          ‖φ‖ ≤ (1 - δ)⁻¹ := by
      let ℓ : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin N)) := innerSL 𝕜 (w_k i)
      obtain ⟨φ, hφ_E₁, hφ_T, hφ_norm⟩ :=
        exists_dual_extension_vanishing_on_subspace E₁ T (by linarith) hT_quot ℓ
      have hℓ_le : ‖ℓ‖ ≤ 1 := by
        rw [innerSL_apply_norm, norm_realToRCLikeVec]
        exact hw_le i
      have h1δ_pos : 0 < 1 - δ := by linarith
      refine ⟨φ, hφ_E₁, fun a ↦ hφ_T a, hφ_norm.trans ?_⟩
      exact mul_le_of_le_one_right (inv_nonneg.mpr h1δ_pos.le) hℓ_le
    choose wStar hwStar using hwStar_ex
    let x_pos : Fin (N + 1) → X := fun i ↦ ((α i * s : ℝ) : 𝕜) • z₀ + T (w_k i)
    let f_pos : Fin (N + 1) → StrongDual 𝕜 X :=
      fun i ↦ ((α i * s⁻¹ : ℝ) : 𝕜) • z₀Star + wStar i
    have hz₀_E₁ : z₀ ∈ E₁ := by
      have heq : x₁ (Fin.last K) = z₀ := by simp [x₁]
      rw [← heq]
      exact Submodule.subset_span (Set.mem_range_self _)
    have hx_E₁ (n : Fin K) : x n ∈ E₁ := by
      have heq : x₁ n.castSucc = x n := by simp [x₁]
      rw [← heq]
      exact Submodule.subset_span (Set.mem_range_self _)
    have hbio_pos : NormedSpace.IsBiorthogonal x_pos f_pos := by
      have heval (i i' : Fin (N + 1)) : f_pos i (x_pos i') = if i = i' then 1 else 0 := by
        change (((α i * s⁻¹ : ℝ) : 𝕜) • z₀Star + wStar i)
          (((α i' * s : ℝ) : 𝕜) • z₀ + T (w_k i')) = _
        have hz₀_T : z₀Star (T (w_k i')) = 0 := by
          simpa [f₁] using hT_ker (Fin.last K) (w_k i')
        have hw_z₀ : wStar i z₀ = 0 := (hwStar i).1 z₀ hz₀_E₁
        have hw_T : wStar i (T (w_k i')) = ((inner ℝ (w i) (w i') : ℝ) : 𝕜) := by
          rw [(hwStar i).2.1 (w_k i'), inner_realToRCLikeVec]
        simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul, hz₀Star_z₀, hz₀_T,
          hw_z₀, hw_T, mul_one, mul_zero, add_zero, zero_add]
        have hcancel : (α i' * s) * (α i * s⁻¹) = α i * α i' := by
          field_simp [hs_pos.ne']
        rw [← RCLike.ofReal_mul, hcancel, ← RCLike.ofReal_add, hw_ortho i i']
        split_ifs <;> simp
      rw [NormedSpace.isBiorthogonal_iff]
      exact ⟨fun i ↦ by simp [heval i i], fun i i' hne ↦ by simp [heval i i', hne]⟩
    have hortho_pos (n : Fin K) (i : Fin (N + 1)) :
        f n (x_pos i) = 0 ∧ f_pos i (x n) = 0 := by
      refine ⟨?_, ?_⟩
      · have hf_T : f n (T (w_k i)) = 0 := by
          simpa [f₁] using hT_ker n.castSucc (w_k i)
        simp [x_pos, hz₀_ker n, hf_T]
      · have hz₀_x : z₀Star (x n) = 0 :=
          hz₀Star_E (x n) (Submodule.subset_span (Set.mem_range_self n))
        have hw_x : wStar i (x n) = 0 := (hwStar i).1 (x n) (hx_E₁ n)
        simp [f_pos, hz₀_x, hw_x]
    have hbound_pos (i : Fin (N + 1)) :
        ‖x_pos i‖ * ‖f_pos i‖ ≤ 1 + ε (K + (e_pos i).1.1) := by
      set mi := min (ε (K + (e_pos i).1.1)) 1
      obtain ⟨hsα, hδm, hmi_pos⟩ := hparams i
      have hx_le : ‖x_pos i‖ ≤ 1 + δ + mi / 8 := by
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖((α i * s : ℝ) : 𝕜) • z₀‖ = s * |α i| := by
          rw [norm_smul, RCLike.norm_ofReal, hz₀_norm, mul_one, abs_mul, abs_of_pos hs_pos,
            mul_comm]
        have h2 : ‖T (w_k i)‖ ≤ 1 + δ := by
          calc ‖T (w_k i)‖ ≤ (1 + δ) * ‖w_k i‖ := (hT_norm (w_k i)).2
            _ = (1 + δ) * ‖w i‖ := by rw [norm_realToRCLikeVec]
            _ ≤ (1 + δ) * 1 := mul_le_mul_of_nonneg_left (hw_le i) (by linarith)
            _ = 1 + δ := mul_one _
        linarith
      have hf_le : ‖f_pos i‖ ≤ (1 - δ)⁻¹ + δ + mi / 8 := by
        refine (norm_add_le _ _).trans ?_
        have hzStar_le : ‖z₀Star‖ ≤ s ^ 2 := hs_sq.symm ▸ le_max_left ‖z₀Star‖ 1
        have h1 : ‖((α i * s⁻¹ : ℝ) : 𝕜) • z₀Star‖ ≤ s * |α i| := by
          rw [norm_smul, RCLike.norm_ofReal, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
          calc |α i| * s⁻¹ * ‖z₀Star‖
              ≤ |α i| * s⁻¹ * s ^ 2 :=
                mul_le_mul_of_nonneg_left hzStar_le (by positivity)
            _ = s * |α i| := by field_simp [hs_pos.ne']
        have h2 : ‖wStar i‖ ≤ (1 - δ)⁻¹ := (hwStar i).2.2
        linarith
      have hmul : ‖f_pos i‖ * ‖x_pos i‖ ≤ 1 + mi :=
        norm_mul_vershynin_le (norm_nonneg _) (norm_nonneg _) hmi_pos.le (min_le_right _ _)
          hδ0 hδm hf_le hx_le
      rw [mul_comm]
      exact hmul.trans (by linarith [min_le_left (ε (K + (e_pos i).1.1)) 1])
    obtain ⟨x', f', hext, hvalid, hrange_x, -⟩ :=
      assemble_vershynin_block hX hε x f hpref J_pos e_pos x_pos f_pos
        hbio_pos hortho_pos hbound_pos
    refine ⟨K + L, x', f', Nat.lt_add_of_pos_right hL_pos, hext, hvalid, ?_⟩
    have hz₀_span : z₀ ∈ Submodule.span 𝕜 (Set.range x') := by
      have hsum_xpos : ∑ i : Fin (N + 1), (α i : 𝕜) • x_pos i = (s : 𝕜) • z₀ := by
        simp only [x_pos, smul_add, Finset.sum_add_distrib]
        have hT0 : ∑ i : Fin (N + 1), (α i : 𝕜) • T (w_k i) = 0 := by
          have hlin : ∑ i : Fin (N + 1), (α i : 𝕜) • T (w_k i) =
              T (∑ i : Fin (N + 1), (α i : 𝕜) • w_k i) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul]
          rw [hlin, sum_smul_realToRCLikeVec, hw_sum, realToRCLikeVec_zero, map_zero]
        have hz0_sum : ∑ i : Fin (N + 1), (α i : 𝕜) • (((α i * s : ℝ) : 𝕜) • z₀) =
            (s : 𝕜) • z₀ := by
          simp_rw [smul_smul]
          rw [← Finset.sum_smul]
          congr 1
          have hsc : ∑ i : Fin (N + 1), (α i : 𝕜) * ((α i * s : ℝ) : 𝕜) =
              (((∑ i : Fin (N + 1), (α i) ^ 2) * s : ℝ) : 𝕜) := by
            rw [Finset.sum_mul, RCLike.ofReal_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [sq, mul_assoc]
          rw [hsc, hα_sq, one_mul]
        rw [hz0_sum, hT0, add_zero]
      have hs_ne : (s : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hs_pos.ne'
      have hz₀_eq : z₀ = (s : 𝕜)⁻¹ • ∑ i : Fin (N + 1), (α i : 𝕜) • x_pos i := by
        rw [hsum_xpos, inv_smul_smul₀ hs_ne]
      rw [hz₀_eq]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span (hrange_x (Set.mem_range_self i)))
    have hu_decomp : u = (‖u_tilde‖ : 𝕜) • z₀ + u_proj := by
      dsimp [z₀, u_tilde]
      rw [smul_inv_smul₀ hcu_ne, sub_add_cancel]
    rw [hu_decomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hz₀_span) (hext.span_left_le hu_proj_mem)

/-- **Dual Vershynin block extension.** In an infinite-dimensional normed space `X` over `𝕜`,
for any nonnegative sequence `ε : ℕ → ℝ` with `∑ (ε n)^2 = ∞`, any valid `(1 + ε)`-prefix `(x, f)`
on `Fin K`, and any continuous linear functional `ψ : StrongDual 𝕜 X`, there exists a strictly
longer valid `(1 + ε)`-prefix `(x', f')` extending `(x, f)` such that
`ψ ∈ Submodule.span 𝕜 (Set.range f')`. -/
theorem exists_dual_vershynin_block_extension
    (hX : ¬ FiniteDimensional 𝕜 X) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (hsq : ¬ Summable (fun n : ℕ ↦ (ε n) ^ 2))
    {K : ℕ} (x : Fin K → X) (f : Fin K → StrongDual 𝕜 X)
    (hpref : IsValidPrefix ε x f) (ψ : StrongDual 𝕜 X) :
    ∃ (K' : ℕ) (x' : Fin K' → X) (f' : Fin K' → StrongDual 𝕜 X),
      K < K' ∧ ExtendsPrefix x f x' f' ∧ IsValidPrefix ε x' f' ∧
      ψ ∈ Submodule.span 𝕜 (Set.range f') := by
  let ψ_proj : StrongDual 𝕜 X := ∑ n : Fin K, ψ (x n) • f n
  let ψ_tilde : StrongDual 𝕜 X := ψ - ψ_proj
  have hψ_proj_mem : ψ_proj ∈ Submodule.span 𝕜 (Set.range f) :=
    Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))
  by_cases hψ0 : ψ_tilde = 0
  · obtain ⟨x', f', hext, hvalid, -, -⟩ := exists_auerbach_step_extension hX hε x f hpref
    have hψ_eq : ψ = ψ_proj := sub_eq_zero.mp hψ0
    refine ⟨K + 1, x', f', Nat.lt_succ_self K, hext, hvalid, ?_⟩
    rw [hψ_eq]
    exact hext.span_right_le hψ_proj_mem
  · have hψ_tilde_x (m : Fin K) : ψ_tilde (x m) = 0 := by
      change ψ (x m) - ψ_proj (x m) = 0
      have hsum : ψ_proj (x m) = ψ (x m) := by
        dsimp only [ψ_proj]
        rw [sum_apply]
        calc ∑ n : Fin K, (ψ (x n) • f n) (x m)
            = ∑ n : Fin K, if n = m then ψ (x n) else 0 := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [smul_apply, hpref.1.apply_eq_ite n m, smul_eq_mul]
              split_ifs <;> simp
          _ = ψ (x m) := by simp
      rw [hsum, sub_self]
    have hex_v : ∃ v : X, ψ_tilde v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hψ0 (ContinuousLinearMap.ext hall)
    obtain ⟨v₀, hv₀⟩ := hex_v
    let w₀ : X := v₀ - ∑ n : Fin K, f n v₀ • x n
    have hw₀_ker (m : Fin K) : f m w₀ = 0 := by
      change f m (v₀ - ∑ n : Fin K, f n v₀ • x n) = 0
      rw [map_sub, map_sum]
      have hsum : ∑ n : Fin K, f m (f n v₀ • x n) = f m v₀ := by
        calc ∑ n : Fin K, f m (f n v₀ • x n)
            = ∑ n : Fin K, if m = n then f n v₀ else 0 := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [map_smul, hpref.1.apply_eq_ite m n, smul_eq_mul]
              split_ifs <;> simp
          _ = f m v₀ := by simp
      rw [hsum, sub_self]
    have hψ_w₀ : ψ_tilde w₀ ≠ 0 := by
      have heq : ψ_tilde w₀ = ψ_tilde v₀ := by
        change ψ_tilde (v₀ - ∑ n : Fin K, f n v₀ • x n) = ψ_tilde v₀
        rw [map_sub, map_sum]
        simp [hψ_tilde_x]
      rwa [heq]
    let w₁ : X := (ψ_tilde w₀)⁻¹ • w₀
    have hψ_w₁ : ψ_tilde w₁ = 1 := by
      change ψ_tilde ((ψ_tilde w₀)⁻¹ • w₀) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hψ_w₀]
    have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hψ_w₁, h0, map_zero])
    have hcw_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁_ne
    have hcw_ne : (‖w₁‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hcw_pos.ne'
    let z₁ : X := (‖w₁‖ : 𝕜)⁻¹ • w₁
    let z₁Star : StrongDual 𝕜 X := (‖w₁‖ : 𝕜) • ψ_tilde
    have hz₁_norm : ‖z₁‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hcw_pos,
        inv_mul_cancel₀ hcw_pos.ne']
    have hz₁Star_z₁ : z₁Star z₁ = 1 := by
      change (‖w₁‖ : 𝕜) * ψ_tilde ((‖w₁‖ : 𝕜)⁻¹ • w₁) = 1
      rw [map_smul, smul_eq_mul, hψ_w₁, mul_one, mul_inv_cancel₀ hcw_ne]
    have hz₁_ker (m : Fin K) : f m z₁ = 0 := by
      simp [z₁, w₁, hw₀_ker m]
    have hz₁Star_x (m : Fin K) : z₁Star (x m) = 0 := by
      simp [z₁Star, hψ_tilde_x m]
    let M : ℝ := max ‖z₁Star‖ 1
    have hM1 : 1 ≤ M := le_max_right _ 1
    let s : ℝ := Real.sqrt M
    have hs_ge_one : 1 ≤ s := (sqrt_ge_one_specs hM1).1
    have hs_pos : 0 < s := (sqrt_ge_one_specs hM1).2.1
    have hs_sq : s ^ 2 = M := (sqrt_ge_one_specs hM1).2.2
    obtain ⟨L, N, J_pos, e_pos, α, δ, hL_pos, _, hα_norm, hδ0, hδ32, _, hparams⟩ :=
      exists_vershynin_block_params hε hsq K hM1
    obtain ⟨w, hw_ortho, _, hw_le, hα_sq, hw_sum⟩ := exists_vershynin_orthogonal_rows hα_norm
    let w_k : Fin (N + 1) → EuclideanSpace 𝕜 (Fin N) := fun i ↦ realToRCLikeVec (w i)
    let x₁ : Fin (K + 1) → X := Fin.snoc x z₁
    let f₁ : Fin (K + 1) → StrongDual 𝕜 X := Fin.snoc f z₁Star
    let F₁ : Submodule 𝕜 (StrongDual 𝕜 X) := Submodule.span 𝕜 (Set.range f₁)
    have : FiniteDimensional 𝕜 F₁ := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f₁)
    let ev₁ : Fin (K + 1) → StrongDual 𝕜 (StrongDual 𝕜 X) :=
      fun k ↦ ContinuousLinearMap.apply 𝕜 𝕜 (x₁ k)
    obtain ⟨S, hS_ker, hS_norm, hS_quot⟩ :=
      exists_quotient_dvoretzky_embedding (not_finiteDimensional_strongDual hX) F₁ ev₁ N
        hδ0 (by linarith)
    have h1δ_pos : 0 < 1 - δ := by linarith
    let Φ : Fin ((K + 1) + N) → StrongDual 𝕜 X :=
      Fin.append f₁ (fun m : Fin N ↦ S (EuclideanSpace.single m 1))
    have hwVec_ex (i : Fin (N + 1)) :
        ∃ v : X,
          (∀ k : Fin (K + 1), f₁ k v = 0) ∧
          (∀ m : Fin N, (S (EuclideanSpace.single m 1)) v = (w i m : 𝕜)) ∧
          ‖v‖ ≤ (1 - δ)⁻¹ + δ := by
      let c_target : Fin ((K + 1) + N) → 𝕜 :=
        Fin.append (0 : Fin (K + 1) → 𝕜) (fun m : Fin N ↦ (w i m : 𝕜))
      have hhelly_bound (β : Fin ((K + 1) + N) → 𝕜) :
          ‖∑ r : Fin ((K + 1) + N), β r * c_target r‖ ≤
            (1 - δ)⁻¹ * ‖∑ r : Fin ((K + 1) + N), β r • Φ r‖ := by
        let b_vec : EuclideanSpace 𝕜 (Fin N) :=
          WithLp.toLp 2 (fun m : Fin N ↦ β (Fin.natAdd (K + 1) m))
        have hlhs : ∑ r : Fin ((K + 1) + N), β r * c_target r =
            inner 𝕜 (w_k i) b_vec := by
          rw [Fin.sum_univ_add]
          have h0 : ∑ k : Fin (K + 1),
              β (Fin.castAdd N k) * c_target (Fin.castAdd N k) = 0 := by
            simp [c_target]
          rw [h0, zero_add, PiLp.inner_apply]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp [c_target, b_vec, w_k, realToRCLikeVec_apply, RCLike.inner_apply]
        have hlhs_le : ‖∑ r : Fin ((K + 1) + N), β r * c_target r‖ ≤ ‖b_vec‖ := by
          rw [hlhs]
          calc ‖inner 𝕜 (w_k i) b_vec‖ ≤ ‖w_k i‖ * ‖b_vec‖ := norm_inner_le_norm _ _
            _ = ‖w i‖ * ‖b_vec‖ := by rw [norm_realToRCLikeVec]
            _ ≤ 1 * ‖b_vec‖ := mul_le_mul_of_nonneg_right (hw_le i) (norm_nonneg _)
            _ = ‖b_vec‖ := one_mul _
        let φ_sub : StrongDual 𝕜 X := ∑ k : Fin (K + 1), β (Fin.castAdd N k) • f₁ k
        have hφ_mem : φ_sub ∈ F₁ :=
          Submodule.sum_mem _ fun k _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
        have hb_sum : ∑ m : Fin N, b_vec m • EuclideanSpace.single m (1 : 𝕜) = b_vec :=
          euclideanSpace_eq_sum_single b_vec
        have hrhs_eq : ∑ r : Fin ((K + 1) + N), β r • Φ r = S b_vec + φ_sub := by
          rw [Fin.sum_univ_add]
          have h1 : ∑ k : Fin (K + 1), β (Fin.castAdd N k) • Φ (Fin.castAdd N k) = φ_sub := by
            simp [Φ, φ_sub]
          have h2 : ∑ m : Fin N, β (Fin.natAdd (K + 1) m) • Φ (Fin.natAdd (K + 1) m) =
              S b_vec := by
            conv_rhs => rw [← hb_sum, map_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp [Φ, b_vec]
          rw [h1, h2, add_comm]
        have hquot := hS_quot b_vec φ_sub hφ_mem
        rw [← hrhs_eq] at hquot
        have hb_le : ‖b_vec‖ ≤ (1 - δ)⁻¹ * ‖∑ r : Fin ((K + 1) + N), β r • Φ r‖ :=
          (le_inv_mul_iff₀' h1δ_pos).mpr (by linarith)
        exact hlhs_le.trans hb_le
      obtain ⟨v, hv_eq, hv_norm⟩ :=
        exists_helly_vector_of_dual_bound Φ c_target (inv_nonneg.mpr h1δ_pos.le) hδ0 hhelly_bound
      refine ⟨v, fun k ↦ ?_, fun m ↦ ?_, hv_norm⟩
      · simpa [Φ, c_target] using hv_eq (Fin.castAdd N k)
      · simpa [Φ, c_target] using hv_eq (Fin.natAdd (K + 1) m)
    choose wVec hwVec using hwVec_ex
    have hS_wVec (i i' : Fin (N + 1)) :
        (S (w_k i)) (wVec i') = ((inner ℝ (w i) (w i') : ℝ) : 𝕜) := by
      have hw_decomp : w_k i = ∑ m : Fin N, (w i m : 𝕜) • EuclideanSpace.single m (1 : 𝕜) :=
        (euclideanSpace_eq_sum_single (w_k i)).symm
      rw [hw_decomp, map_sum, sum_apply, PiLp.inner_apply, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul, (hwVec i').2.1 m]
      simp [RCLike.inner_apply, mul_comm]
    let x_pos : Fin (N + 1) → X := fun i ↦ ((α i * s : ℝ) : 𝕜) • z₁ + wVec i
    let f_pos : Fin (N + 1) → StrongDual 𝕜 X :=
      fun i ↦ ((α i * s⁻¹ : ℝ) : 𝕜) • z₁Star + S (w_k i)
    have hbio_pos : NormedSpace.IsBiorthogonal x_pos f_pos := by
      have heval (i i' : Fin (N + 1)) : f_pos i (x_pos i') = if i = i' then 1 else 0 := by
        change (((α i * s⁻¹ : ℝ) : 𝕜) • z₁Star + S (w_k i))
          (((α i' * s : ℝ) : 𝕜) • z₁ + wVec i') = _
        have hz₁_wVec : z₁Star (wVec i') = 0 := by
          simpa [f₁] using (hwVec i').1 (Fin.last K)
        have hS_z₁ : (S (w_k i)) z₁ = 0 := by
          simpa [ev₁, x₁] using hS_ker (Fin.last K) (w_k i)
        simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul, hz₁Star_z₁, hz₁_wVec,
          hS_z₁, hS_wVec i i', mul_one, mul_zero, add_zero, zero_add]
        have hcancel : (α i' * s) * (α i * s⁻¹) = α i * α i' := by
          field_simp [hs_pos.ne']
        rw [← RCLike.ofReal_mul, hcancel, ← RCLike.ofReal_add, hw_ortho i i']
        split_ifs <;> simp
      rw [NormedSpace.isBiorthogonal_iff]
      exact ⟨fun i ↦ by simp [heval i i], fun i i' hne ↦ by simp [heval i i', hne]⟩
    have hortho_pos (n : Fin K) (i : Fin (N + 1)) :
        f n (x_pos i) = 0 ∧ f_pos i (x n) = 0 := by
      refine ⟨?_, ?_⟩
      · have hf_wVec : f n (wVec i) = 0 := by
          simpa [f₁] using (hwVec i).1 n.castSucc
        simp [x_pos, hz₁_ker n, hf_wVec]
      · have hS_x : (S (w_k i)) (x n) = 0 := by
          simpa [ev₁, x₁] using hS_ker n.castSucc (w_k i)
        simp [f_pos, hz₁Star_x n, hS_x]
    have hbound_pos (i : Fin (N + 1)) :
        ‖x_pos i‖ * ‖f_pos i‖ ≤ 1 + ε (K + (e_pos i).1.1) := by
      set mi := min (ε (K + (e_pos i).1.1)) 1
      obtain ⟨hsα, hδm, hmi_pos⟩ := hparams i
      have hx_le : ‖x_pos i‖ ≤ (1 - δ)⁻¹ + δ + mi / 8 := by
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖((α i * s : ℝ) : 𝕜) • z₁‖ = s * |α i| := by
          rw [norm_smul, RCLike.norm_ofReal, hz₁_norm, mul_one, abs_mul, abs_of_pos hs_pos,
            mul_comm]
        have h2 : ‖wVec i‖ ≤ (1 - δ)⁻¹ + δ := (hwVec i).2.2
        linarith
      have hf_le : ‖f_pos i‖ ≤ 1 + δ + mi / 8 := by
        refine (norm_add_le _ _).trans ?_
        have hzStar_le : ‖z₁Star‖ ≤ s ^ 2 := hs_sq.symm ▸ le_max_left ‖z₁Star‖ 1
        have h1 : ‖((α i * s⁻¹ : ℝ) : 𝕜) • z₁Star‖ ≤ s * |α i| := by
          rw [norm_smul, RCLike.norm_ofReal, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
          calc |α i| * s⁻¹ * ‖z₁Star‖
              ≤ |α i| * s⁻¹ * s ^ 2 :=
                mul_le_mul_of_nonneg_left hzStar_le (by positivity)
            _ = s * |α i| := by field_simp [hs_pos.ne']
        have h2 : ‖S (w_k i)‖ ≤ 1 + δ := by
          calc ‖S (w_k i)‖ ≤ (1 + δ) * ‖w_k i‖ := (hS_norm (w_k i)).2
            _ = (1 + δ) * ‖w i‖ := by rw [norm_realToRCLikeVec]
            _ ≤ (1 + δ) * 1 := mul_le_mul_of_nonneg_left (hw_le i) (by linarith)
            _ = 1 + δ := mul_one _
        linarith
      have hmul : ‖x_pos i‖ * ‖f_pos i‖ ≤ 1 + mi :=
        norm_mul_vershynin_le (norm_nonneg _) (norm_nonneg _) hmi_pos.le (min_le_right _ _)
          hδ0 hδm hx_le hf_le
      exact hmul.trans (by linarith [min_le_left (ε (K + (e_pos i).1.1)) 1])
    obtain ⟨x', f', hext, hvalid, -, hrange_f⟩ :=
      assemble_vershynin_block hX hε x f hpref J_pos e_pos x_pos f_pos
        hbio_pos hortho_pos hbound_pos
    refine ⟨K + L, x', f', Nat.lt_add_of_pos_right hL_pos, hext, hvalid, ?_⟩
    have hz₁Star_span : z₁Star ∈ Submodule.span 𝕜 (Set.range f') := by
      have hsum_fpos : ∑ i : Fin (N + 1), (α i : 𝕜) • f_pos i = (s⁻¹ : 𝕜) • z₁Star := by
        simp only [f_pos, smul_add, Finset.sum_add_distrib]
        have hS0 : ∑ i : Fin (N + 1), (α i : 𝕜) • S (w_k i) = 0 := by
          have hlin : ∑ i : Fin (N + 1), (α i : 𝕜) • S (w_k i) =
              S (∑ i : Fin (N + 1), (α i : 𝕜) • w_k i) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul]
          rw [hlin, sum_smul_realToRCLikeVec, hw_sum, realToRCLikeVec_zero, map_zero]
        have hz1_sum : ∑ i : Fin (N + 1), (α i : 𝕜) • (((α i * s⁻¹ : ℝ) : 𝕜) • z₁Star) =
            (s⁻¹ : 𝕜) • z₁Star := by
          simp_rw [smul_smul]
          rw [← Finset.sum_smul]
          congr 1
          have hsc : ∑ i : Fin (N + 1), (α i : 𝕜) * ((α i * s⁻¹ : ℝ) : 𝕜) =
              (((∑ i : Fin (N + 1), (α i) ^ 2) * s⁻¹ : ℝ) : 𝕜) := by
            rw [Finset.sum_mul, RCLike.ofReal_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [sq, mul_assoc]
          rw [hsc, hα_sq, one_mul, RCLike.ofReal_inv]
        rw [hz1_sum, hS0, add_zero]
      have hs_ne : (s : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hs_pos.ne'
      have hz₁Star_eq : z₁Star = (s : 𝕜) • ∑ i : Fin (N + 1), (α i : 𝕜) • f_pos i := by
        rw [hsum_fpos, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
      rw [hz₁Star_eq]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span (hrange_f (Set.mem_range_self i)))
    have hψ_decomp : ψ = (‖w₁‖ : 𝕜)⁻¹ • z₁Star + ψ_proj := by
      dsimp [z₁Star, ψ_tilde]
      rw [inv_smul_smul₀ hcw_ne, sub_add_cancel]
    rw [hψ_decomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hz₁Star_span) (hext.span_right_le hψ_proj_mem)

end VershyninBlocks

/-! ### Prefix-chain gluing, separable total duals, and Vershynin's M-basis theorem -/

section VershyninTheorem

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Gluing a strictly increasing chain of valid `(1 + ε)`-prefixes.** Given strictly increasing
lengths `K : ℕ → ℕ` and valid `(1 + ε)`-prefixes `(x_seq m, f_seq m)` on `Fin (K m)` where each
stage extends the previous stage, there exists a sequential `(1 + ε)`-bounded biorthogonal system
`(x, f)` agreeing with `(x_seq m, f_seq m)` on every finite prefix `Fin (K m)`. -/
theorem exists_oneAddBoundedBiorthogonal_of_validPrefix_chain
    {ε : ℕ → ℝ} {K : ℕ → ℕ} (hK : StrictMono K)
    (x_seq : ∀ m : ℕ, Fin (K m) → X) (f_seq : ∀ m : ℕ, Fin (K m) → StrongDual 𝕜 X)
    (hvalid : ∀ m : ℕ, IsValidPrefix ε (x_seq m) (f_seq m))
    (hext : ∀ m : ℕ, ExtendsPrefix (x_seq m) (f_seq m) (x_seq (m + 1)) (f_seq (m + 1))) :
    ∃ (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X),
      IsOneAddBoundedBiorthogonal ε x f ∧
      ∀ (m : ℕ) (n : Fin (K m)), x n.1 = x_seq m n ∧ f n.1 = f_seq m n := by
  have hext_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
      ExtendsPrefix (x_seq m₁) (f_seq m₁) (x_seq m₂) (f_seq m₂) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => exact ExtendsPrefix.refl _ _
    | succ d ih => exact (ih (Nat.le_add_right m₁ d)).trans (hext (m₁ + d))
  have hn_lt (n : ℕ) : n < K (n + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hK.id_le (n + 1))
  let x : ℕ → X := fun n ↦ x_seq (n + 1) ⟨n, hn_lt n⟩
  let f : ℕ → StrongDual 𝕜 X := fun n ↦ f_seq (n + 1) ⟨n, hn_lt n⟩
  have hagree (m : ℕ) (n : Fin (K m)) : x n.1 = x_seq m n ∧ f n.1 = f_seq m n := by
    rcases le_total m (n.1 + 1) with hle | hge
    · obtain ⟨_, h⟩ := hext_le hle
      exact h n
    · obtain ⟨_, h⟩ := hext_le hge
      have hn' := h ⟨n.1, hn_lt n.1⟩
      exact ⟨hn'.1.symm, hn'.2.symm⟩
  refine ⟨x, f, ?_, hagree⟩
  rw [isOneAddBoundedBiorthogonal_iff, NormedSpace.isBiorthogonal_iff]
  refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun i ↦ ?_⟩
  · exact (hvalid (i + 1)).1.apply_same ⟨i, hn_lt i⟩
  · let M : ℕ := max (i + 1) (j + 1)
    have hiM : i < K M := (hn_lt i).trans_le (hK.monotone (le_max_left _ _))
    have hjM : j < K M := (hn_lt j).trans_le (hK.monotone (le_max_right _ _))
    rw [(hagree M ⟨i, hiM⟩).2, (hagree M ⟨j, hjM⟩).1]
    exact (hvalid M).1.apply_ne fun h ↦ hij (congrArg Fin.val h)
  · exact (hvalid (i + 1)).2 ⟨i, hn_lt i⟩

/-- Every separable normed space `X` over `𝕜` (`ℝ` or `ℂ`) admits a dense sequence `u : ℕ → X` and
a countable total dual sequence `ψ : ℕ → StrongDual 𝕜 X`. -/
theorem exists_denseRange_and_isTotalDual [TopologicalSpace.SeparableSpace X] :
    ∃ (u : ℕ → X) (ψ : ℕ → StrongDual 𝕜 X),
      DenseRange u ∧ NormedSpace.IsTotalDual ψ := by
  let u : ℕ → X := TopologicalSpace.denseSeq X
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq X
  choose ψ hψ using fun m : ℕ ↦ exists_dual_vector'' 𝕜 (u m)
  refine ⟨u, ψ, hu, NormedSpace.isTotalDual_iff.mpr fun v hv0 ↦ ?_⟩
  by_contra hv_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hu v (‖v‖ / 3) (by positivity)
  rw [dist_comm, dist_eq_norm] at hm
  have hum_le : ‖u m‖ ≤ ‖u m - v‖ := by
    have heval : ψ m (u m - v) = (‖u m‖ : 𝕜) := by
      rw [map_sub, (hψ m).2, hv0 m, sub_zero]
    calc ‖u m‖ = ‖(‖u m‖ : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      _ = ‖ψ m (u m - v)‖ := by rw [heval]
      _ ≤ ‖ψ m‖ * ‖u m - v‖ := (ψ m).le_opNorm _
      _ ≤ 1 * ‖u m - v‖ := mul_le_mul_of_nonneg_right (hψ m).1 (norm_nonneg _)
      _ = ‖u m - v‖ := one_mul _
  have hv_le : ‖v‖ ≤ ‖u m‖ + ‖u m - v‖ := by
    calc ‖v‖ = ‖u m - (u m - v)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖u m‖ + ‖u m - v‖ := norm_sub_le _ _
  linarith

end VershyninTheorem

private structure VershyninStage (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (ε : ℕ → ℝ) where
  K : ℕ
  x : Fin K → X
  f : Fin K → StrongDual 𝕜 X
  valid : IsValidPrefix ε x f

section VershyninTheoremMain

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Vershynin's `(1 + εₙ)`-bounded Markushevich basis theorem.** In any infinite-dimensional
separable normed space `X` over `𝕜` (`ℝ` or `ℂ`), for every nonnegative sequence `ε : ℕ → ℝ`
satisfying `¬ Summable (fun n ↦ (ε n)^2)`, there exists a `(1 + ε)`-bounded Markushevich basis
`(x, f)` of `X`. -/
theorem exists_isOneAddBoundedMarkushevichBasis_of_not_summable_sq
    [TopologicalSpace.SeparableSpace X] (hX : ¬ FiniteDimensional 𝕜 X)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hsq : ¬ Summable (fun n : ℕ ↦ (ε n) ^ 2)) :
    ∃ (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X),
      IsOneAddBoundedMarkushevichBasis ε x f := by
  obtain ⟨u, ψ, hu_dense, hψ_total⟩ := exists_denseRange_and_isTotalDual (𝕜 := 𝕜) (X := X)
  have hstep (m : ℕ) (S : VershyninStage 𝕜 X ε) :
      ∃ S' : VershyninStage 𝕜 X ε,
        S.K < S'.K ∧ ExtendsPrefix S.x S.f S'.x S'.f ∧
        u m ∈ Submodule.span 𝕜 (Set.range S'.x) ∧
        ψ m ∈ Submodule.span 𝕜 (Set.range S'.f) := by
    obtain ⟨K₁, x₁, f₁, hlt₁, hext₁, hval₁, hu_mem⟩ :=
      exists_primal_vershynin_block_extension hX hε hsq S.x S.f S.valid (u m)
    obtain ⟨K₂, x₂, f₂, hlt₂, hext₂, hval₂, hψ_mem⟩ :=
      exists_dual_vershynin_block_extension hX hε hsq x₁ f₁ hval₁ (ψ m)
    exact ⟨⟨K₂, x₂, f₂, hval₂⟩, hlt₁.trans hlt₂, hext₁.trans hext₂,
      hext₂.span_left_le hu_mem, hψ_mem⟩
  choose nextStage hnextStage using hstep
  let stage : ℕ → VershyninStage 𝕜 X ε :=
    Nat.rec ⟨0, Fin.elim0, Fin.elim0, isValidPrefix_zero ε Fin.elim0 Fin.elim0⟩ nextStage
  have hK_mono : StrictMono (fun m ↦ (stage m).K) :=
    strictMono_nat_of_lt_succ fun m ↦ (hnextStage m (stage m)).1
  obtain ⟨x, f, hbio_bound, hagree⟩ :=
    exists_oneAddBoundedBiorthogonal_of_validPrefix_chain hK_mono
      (fun m ↦ (stage m).x) (fun m ↦ (stage m).f)
      (fun m ↦ (stage m).valid) (fun m ↦ (hnextStage m (stage m)).2.1)
  refine ⟨x, f, ?_⟩
  rw [isOneAddBoundedMarkushevichBasis_iff, NormedSpace.isMarkushevichBasis_iff]
  refine ⟨⟨hbio_bound.isBiorthogonal, ?_, ?_⟩, hbio_bound.norm_mul_le⟩
  · rw [NormedSpace.isFundamental_iff]
    let S_span : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range x)
    have hu_in_C (m : ℕ) : u m ∈ S_span.topologicalClosure := by
      refine Submodule.le_topologicalClosure _ ?_
      have hsub : Set.range (stage (m + 1)).x ⊆ Set.range x := by
        rintro _ ⟨n, rfl⟩
        exact ⟨n.1, (hagree (m + 1) n).1⟩
      exact Submodule.span_mono hsub (hnextStage m (stage m)).2.2.1
    have hcl : closure (Set.range u) ⊆ (S_span.topologicalClosure : Set X) :=
      closure_minimal (by rintro _ ⟨m, rfl⟩; exact hu_in_C m) S_span.isClosed_topologicalClosure
    rw [hu_dense.closure_eq] at hcl
    exact eq_top_iff.mpr fun v _ ↦ hcl (Set.mem_univ v)
  · rw [NormedSpace.isTotalDual_iff]
    intro v hv0
    refine NormedSpace.isTotalDual_iff.mp hψ_total v fun m ↦ ?_
    have hψ_mem : ψ m ∈ Submodule.span 𝕜 (Set.range f) := by
      have hsub : Set.range (stage (m + 1)).f ⊆ Set.range f := by
        rintro _ ⟨n, rfl⟩
        exact ⟨n.1, (hagree (m + 1) n).2⟩
      exact Submodule.span_mono hsub (hnextStage m (stage m)).2.2.2
    let V_ker : Submodule 𝕜 (StrongDual 𝕜 X) :=
      LinearMap.ker ((ContinuousLinearMap.apply 𝕜 𝕜 v) : StrongDual 𝕜 X →ₗ[𝕜] 𝕜)
    have hle : Submodule.span 𝕜 (Set.range f) ≤ V_ker := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact hv0 n
    exact hle hψ_mem

end VershyninTheoremMain

end Papers.arxiv_2406_16467
