module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Wickstead, "Tensor Products of
   Archimedean Riesz Spaces: a Representational Approach", arXiv:2402.04934,
   https://arxiv.org/abs/2402.04934, DOI: https://doi.org/10.1090/bproc/251. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.VectorLattice.Bimorphism
public import PaperLib.Algebra.VectorLattice.KreinKakutani

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# Natural Product Bilinear Embedding and Factorization on `C(X × Y, ℝ)`

This module formalizes the continuous-function preliminaries and Section 3 factorization results
of Wickstead (*Tensor products of Archimedean Riesz spaces: a representational approach*,
`arXiv:2402.04934`):

1. **Natural bilinear embedding `natProdBilin`**:
   for topological spaces `X` and `Y`, the `ℝ`-bilinear map
   `χ : C(X, ℝ) →ₗ[ℝ] C(Y, ℝ) →ₗ[ℝ] C(X × Y, ℝ)` defined by `χ f g (x, y) = f x * g y`, shown to be
   a bi-injective Riesz bimorphism sending `(1, 1)` to `1`.
2. **Stone–Weierstrass density of pure products**:
   when `X` and `Y` are compact Hausdorff spaces and `E ⊆ C(X, ℝ)`, `F ⊆ C(Y, ℝ)` are uniformly
   dense Riesz subspaces, the linear span of `{χ f g | f ∈ E, g ∈ F}` is uniformly dense in
   `C(X × Y, ℝ)`.
3. **Dense Riesz-subspace Urysohn separation (`exists_mem_rieszSubspace_urysohn`)**:
   if `E` is a uniformly dense Riesz subspace of `C(X, ℝ)` containing `1` on a compact Hausdorff
   space `X`, `U` is open, and `w ∈ U`, there exists `h ∈ E` with `0 ≤ h ≤ 1`, `h w = 1`, and
   `h x = 0` for all `x ∉ U`.
4. **Schaefer factorization (`existsUnique_rieszHom_comp_natProdBilin`)**:
   every Riesz bimorphism `φ : E × F → C(Z, ℝ)` from uniformly dense Riesz subspaces `E ⊆ C(X, ℝ)`
   and `F ⊆ C(Y, ℝ)` containing `1` factors uniquely through `natProdBilin` via a Riesz
   homomorphism `T : RieszHom ℝ C(X × Y, ℝ) C(Z, ℝ)`.
5. **Injectivity under unitality and bi-injectivity (`injective_of_natProdBilin_factorization`)**:
   if `φ (1, 1) = 1` and `φ` is bi-injective, then the induced factorization `T` is injective.

## Main declarations

- `Papers.arxiv_2402_04934.natProdBilin`, `Papers.arxiv_2402_04934.natProdBilin_apply`,
  `Papers.arxiv_2402_04934.natProdBilin_one_one`,
  `Papers.arxiv_2402_04934.isRieszBimorphism_natProdBilin`,
  `Papers.arxiv_2402_04934.isBiInjective_natProdBilin`,
  `Papers.arxiv_2402_04934.natProdBilinSubspace`
- `Papers.arxiv_2402_04934.dense_span_natProdBilin_range`
- `Papers.arxiv_2402_04934.exists_mem_rieszSubspace_urysohn`
- `Papers.arxiv_2402_04934.existsUnique_rieszHom_comp_natProdBilin`
- `Papers.arxiv_2402_04934.injective_of_natProdBilin_factorization`

## Source correspondence (`main.tex`)

- Section 2 (natural bilinear embedding $\chi$): `natProdBilin`, `natProdBilin_apply`,
  `natProdBilin_one_one`, `isRieszBimorphism_natProdBilin`, `isBiInjective_natProdBilin`
- Section 3, Theorem `\ref{Schaefer}`: `existsUnique_rieszHom_comp_natProdBilin`
- Section 3, Lemma `\ref{Urysohn}`: `exists_mem_rieszSubspace_urysohn`
- Section 3, Proposition (unlabelled, lines 134–138): `injective_of_natProdBilin_factorization`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_04934

open PaperLib (RieszHom)

/-! ### Section 1: Natural Bilinear Embedding `C(X, ℝ) × C(Y, ℝ) → C(X × Y, ℝ)` -/

section NatProdBilin

variable (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]

/-- The natural bilinear embedding `χ : C(X, ℝ) →ₗ[ℝ] C(Y, ℝ) →ₗ[ℝ] C(X × Y, ℝ)` sending
`(f, g)` to `(x, y) ↦ f x * g y`. -/
def natProdBilin : C(X, ℝ) →ₗ[ℝ] C(Y, ℝ) →ₗ[ℝ] C(X × Y, ℝ) where
  toFun f :=
    { toFun := fun g ↦ (f.comp ContinuousMap.fst) * (g.comp ContinuousMap.snd)
      map_add' := fun g₁ g₂ ↦ by
        ext p
        change f p.1 * (g₁ p.2 + g₂ p.2) = f p.1 * g₁ p.2 + f p.1 * g₂ p.2
        ring
      map_smul' := fun r g ↦ by
        ext p
        change f p.1 * (r * g p.2) = r * (f p.1 * g p.2)
        ring }
  map_add' f₁ f₂ := by
    ext g p
    change (f₁ p.1 + f₂ p.1) * g p.2 = f₁ p.1 * g p.2 + f₂ p.1 * g p.2
    ring
  map_smul' r f := by
    ext g p
    change (r * f p.1) * g p.2 = r * (f p.1 * g p.2)
    ring

/-- Definitional unfolding of `natProdBilin`. -/
lemma natProdBilin_def (f : C(X, ℝ)) (g : C(Y, ℝ)) :
    natProdBilin X Y f g = (f.comp ContinuousMap.fst) * (g.comp ContinuousMap.snd) := rfl

/-- Pointwise evaluation of `natProdBilin X Y f g` at `(x, y)`. -/
@[simp, grind =]
lemma natProdBilin_apply (f : C(X, ℝ)) (g : C(Y, ℝ)) (p : X × Y) :
    natProdBilin X Y f g p = f p.1 * g p.2 := rfl

/-- `natProdBilin X Y` sends `(1, 1)` to `1 : C(X × Y, ℝ)`. -/
@[simp, grind =]
theorem natProdBilin_one_one :
    natProdBilin X Y (1 : C(X, ℝ)) (1 : C(Y, ℝ)) = (1 : C(X × Y, ℝ)) := by
  ext p
  simp

/-- Multiplication of two pure products in `C(X × Y, ℝ)` is the pure product of pointwise
products. -/
theorem natProdBilin_mul_natProdBilin (f₁ f₂ : C(X, ℝ)) (g₁ g₂ : C(Y, ℝ)) :
    natProdBilin X Y f₁ g₁ * natProdBilin X Y f₂ g₂ =
      natProdBilin X Y (f₁ * f₂) (g₁ * g₂) := by
  ext p
  change (f₁ p.1 * g₁ p.2) * (f₂ p.1 * g₂ p.2) = (f₁ p.1 * f₂ p.1) * (g₁ p.2 * g₂ p.2)
  ring

/-- `natProdBilin X Y` is a Riesz bimorphism. -/
theorem isRieszBimorphism_natProdBilin :
    (natProdBilin X Y).IsRieszBimorphism := by
  refine ⟨fun g hg f₁ f₂ ↦ ?_, fun f hf g₁ g₂ ↦ ?_⟩
  · ext p
    change (max (f₁ p.1) (f₂ p.1)) * g p.2 = max (f₁ p.1 * g p.2) (f₂ p.1 * g p.2)
    exact max_mul_of_nonneg (f₁ p.1) (f₂ p.1) (hg p.2)
  · ext p
    change f p.1 * (max (g₁ p.2) (g₂ p.2)) = max (f p.1 * g₁ p.2) (f p.1 * g₂ p.2)
    exact mul_max_of_nonneg (g₁ p.2) (g₂ p.2) (hf p.1)

/-- `natProdBilin X Y` is bi-injective. -/
theorem isBiInjective_natProdBilin :
    (natProdBilin X Y).IsBiInjective := by
  intro f g hfg
  by_cases hf : f = 0
  · exact Or.inl hf
  · right
    obtain ⟨x, hx⟩ : ∃ x : X, f x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf (ContinuousMap.ext hall)
    ext y
    have hmul : f x * g y = 0 := by
      simpa only [natProdBilin_apply, ContinuousMap.zero_apply] using
        DFunLike.congr_fun hfg (x, y)
    exact (mul_eq_zero.mp hmul).resolve_left hx

end NatProdBilin

section NatProdBilinSubspace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restriction of `natProdBilin X Y` to Riesz subspaces `E ⊆ C(X, ℝ)` and `F ⊆ C(Y, ℝ)`. -/
def natProdBilinSubspace
    (E : VectorLattice.RieszSubspace C(X, ℝ)) (F : VectorLattice.RieszSubspace C(Y, ℝ)) :
    E →ₗ[ℝ] F →ₗ[ℝ] C(X × Y, ℝ) :=
  (natProdBilin X Y).compl₁₂ E.subtype.toLinearMap F.subtype.toLinearMap

/-- Definitional unfolding of `natProdBilinSubspace`. -/
lemma natProdBilinSubspace_def
    (E : VectorLattice.RieszSubspace C(X, ℝ)) (F : VectorLattice.RieszSubspace C(Y, ℝ))
    (f : E) (g : F) :
    natProdBilinSubspace E F f g = natProdBilin X Y f g := rfl

/-- Evaluation of `natProdBilinSubspace` agrees with `natProdBilin`. -/
@[simp, grind =]
lemma natProdBilinSubspace_apply
    (E : VectorLattice.RieszSubspace C(X, ℝ)) (F : VectorLattice.RieszSubspace C(Y, ℝ))
    (f : E) (g : F) :
    natProdBilinSubspace E F f g = natProdBilin X Y f g := rfl

/-- `natProdBilinSubspace E F` is a Riesz bimorphism. -/
theorem isRieszBimorphism_natProdBilinSubspace
    (E : VectorLattice.RieszSubspace C(X, ℝ)) (F : VectorLattice.RieszSubspace C(Y, ℝ)) :
    (natProdBilinSubspace E F).IsRieszBimorphism :=
  (isRieszBimorphism_natProdBilin X Y).restrict E F

/-- `natProdBilinSubspace E F` is bi-injective. -/
theorem isBiInjective_natProdBilinSubspace
    (E : VectorLattice.RieszSubspace C(X, ℝ)) (F : VectorLattice.RieszSubspace C(Y, ℝ)) :
    (natProdBilinSubspace E F).IsBiInjective :=
  (isBiInjective_natProdBilin X Y).restrict E F

end NatProdBilinSubspace

/-! ### Section 2: Stone–Weierstrass Density and Dense-Subspace Urysohn Lemma -/

section StoneWeierstrassAndUrysohn

private def fullTensorSpan (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Submodule ℝ C(X × Y, ℝ) :=
  Submodule.span ℝ (Set.range fun p : C(X, ℝ) × C(Y, ℝ) ↦ natProdBilin X Y p.1 p.2)

private def fullTensorSubalgebra (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Subalgebra ℝ C(X × Y, ℝ) where
  carrier := (fullTensorSpan X Y : Set C(X × Y, ℝ))
  zero_mem' := Submodule.zero_mem _
  add_mem' ha hb := Submodule.add_mem _ ha hb
  one_mem' := Submodule.subset_span ⟨(1, 1), natProdBilin_one_one X Y⟩
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨(1, 1), natProdBilin_one_one X Y⟩)
  mul_mem' {a b} ha hb := by
    change a ∈ fullTensorSpan X Y at ha
    change b ∈ fullTensorSpan X Y at hb
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨f₁, g₁⟩, rfl⟩ := hx
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨⟨f₂, g₂⟩, rfl⟩ := hy
        rw [natProdBilin_mul_natProdBilin]
        exact Submodule.subset_span ⟨(f₁ * f₂, g₁ * g₂), rfl⟩
      | zero =>
        rw [mul_zero]
        exact Submodule.zero_mem _
      | add y₁ y₂ _ _ ihy₁ ihy₂ =>
        rw [mul_add]
        exact Submodule.add_mem _ ihy₁ ihy₂
      | smul r y _ ihy =>
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ r ihy
    | zero =>
      rw [zero_mul]
      exact Submodule.zero_mem _
    | add x₁ x₂ _ _ ihx₁ ihx₂ =>
      rw [add_mul]
      exact Submodule.add_mem _ ihx₁ ihx₂
    | smul r x _ ihx =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r ihx

private lemma fullTensorSubalgebra_separatesPoints (X Y : Type*)
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    (fullTensorSubalgebra X Y).SeparatesPoints := by
  intro p q hpq
  by_cases hx : p.1 = q.1
  · have hy : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hx h)
    obtain ⟨g, hg0, hg1, _⟩ :=
      exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton
        (Set.disjoint_singleton.mpr hy)
    refine ⟨⇑(natProdBilin X Y 1 g),
      ⟨natProdBilin X Y 1 g, Submodule.subset_span (Set.mem_range.mpr ⟨(1, g), rfl⟩), rfl⟩, ?_⟩
    simp only [natProdBilin_apply, ContinuousMap.one_apply, one_mul]
    rw [hg0 rfl, hg1 rfl]
    exact zero_ne_one
  · obtain ⟨f, hf0, hf1, _⟩ :=
      exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton
        (Set.disjoint_singleton.mpr hx)
    refine ⟨⇑(natProdBilin X Y f 1),
      ⟨natProdBilin X Y f 1, Submodule.subset_span (Set.mem_range.mpr ⟨(f, 1), rfl⟩), rfl⟩, ?_⟩
    simp only [natProdBilin_apply, ContinuousMap.one_apply, mul_one]
    rw [hf0 rfl, hf1 rfl]
    exact zero_ne_one

private lemma norm_natProdBilin_le {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (f : C(X, ℝ)) (g : C(Y, ℝ)) :
    ‖natProdBilin X Y f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg g))).mpr fun p ↦ ?_
  calc ‖natProdBilin X Y f g p‖ = ‖f p.1‖ * ‖g p.2‖ := norm_mul (f p.1) (g p.2)
    _ ≤ ‖f‖ * ‖g‖ := mul_le_mul (f.norm_coe_le_norm p.1) (g.norm_coe_le_norm p.2)
        (norm_nonneg _) (norm_nonneg _)

/-- When `E ⊆ C(X, ℝ)` and `F ⊆ C(Y, ℝ)` are uniformly dense subspaces on compact Hausdorff
spaces `X` and `Y`, the linear span of `{natProdBilin X Y f g | f ∈ E, g ∈ F}` is uniformly
dense in `C(X × Y, ℝ)`. -/
theorem dense_span_natProdBilin_range {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {E : VectorLattice.RieszSubspace C(X, ℝ)} {F : VectorLattice.RieszSubspace C(Y, ℝ)}
    (hEdense : Dense (E : Set C(X, ℝ))) (hFdense : Dense (F : Set C(Y, ℝ))) :
    Dense (Submodule.span ℝ (Set.range fun p : E × F ↦ natProdBilin X Y p.1 p.2) :
      Set C(X × Y, ℝ)) := by
  set M : Submodule ℝ C(X × Y, ℝ) :=
    Submodule.span ℝ (Set.range fun p : E × F ↦ natProdBilin X Y p.1 p.2)
  have hpure_cl : ∀ (f : C(X, ℝ)) (g : C(Y, ℝ)),
      natProdBilin X Y f g ∈ closure (M : Set C(X × Y, ℝ)) := by
    intro f g
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ₁ : ℝ := ε / (2 * (‖g‖ + 1))
    have hδ₁ : 0 < δ₁ := div_pos hε (by positivity)
    obtain ⟨f₀, hf₀E, hf₀_dist⟩ := Metric.mem_closure_iff.mp (hEdense f) δ₁ hδ₁
    let δ₂ : ℝ := ε / (2 * (‖f₀‖ + 1))
    have hδ₂ : 0 < δ₂ := div_pos hε (by positivity)
    obtain ⟨g₀, hg₀F, hg₀_dist⟩ := Metric.mem_closure_iff.mp (hFdense g) δ₂ hδ₂
    refine ⟨natProdBilin X Y f₀ g₀,
      Submodule.subset_span ⟨(⟨f₀, hf₀E⟩, ⟨g₀, hg₀F⟩), rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsplit : natProdBilin X Y f g - natProdBilin X Y f₀ g₀ =
        natProdBilin X Y (f - f₀) g + natProdBilin X Y f₀ (g - g₀) := by
      ext p
      simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, natProdBilin_apply]
      ring
    rw [hsplit]
    have h1 : ‖natProdBilin X Y (f - f₀) g‖ < ε / 2 := by
      calc ‖natProdBilin X Y (f - f₀) g‖ ≤ ‖f - f₀‖ * ‖g‖ := norm_natProdBilin_le (f - f₀) g
        _ ≤ δ₁ * ‖g‖ := mul_le_mul_of_nonneg_right
            (by simpa only [dist_eq_norm] using hf₀_dist.le) (norm_nonneg g)
        _ < δ₁ * (‖g‖ + 1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hδ₁
        _ = ε / 2 := by
            dsimp [δ₁]
            field_simp [show (‖g‖ + 1 : ℝ) ≠ 0 by positivity]
    have h2 : ‖natProdBilin X Y f₀ (g - g₀)‖ < ε / 2 := by
      calc ‖natProdBilin X Y f₀ (g - g₀)‖ ≤ ‖f₀‖ * ‖g - g₀‖ := norm_natProdBilin_le f₀ (g - g₀)
        _ ≤ ‖f₀‖ * δ₂ := mul_le_mul_of_nonneg_left
            (by simpa only [dist_eq_norm] using hg₀_dist.le) (norm_nonneg f₀)
        _ < (‖f₀‖ + 1) * δ₂ := mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hδ₂
        _ = ε / 2 := by
            dsimp [δ₂]
            field_simp [show (‖f₀‖ + 1 : ℝ) ≠ 0 by positivity]
    calc ‖natProdBilin X Y (f - f₀) g + natProdBilin X Y f₀ (g - g₀)‖
        ≤ ‖natProdBilin X Y (f - f₀) g‖ + ‖natProdBilin X Y f₀ (g - g₀)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hfull_sub : ((fullTensorSubalgebra X Y : Subalgebra ℝ C(X × Y, ℝ)) :
      Set C(X × Y, ℝ)) ⊆ closure (M : Set C(X × Y, ℝ)) := by
    intro h hh
    change h ∈ fullTensorSpan X Y at hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨f, g⟩, rfl⟩ := hx
      exact hpure_cl f g
    | zero =>
      exact subset_closure (Submodule.zero_mem M)
    | add x y _ _ ihx ihy =>
      exact M.topologicalClosure.add_mem ihx ihy
    | smul r x _ ihx =>
      exact M.topologicalClosure.smul_mem r ihx
  have hsw := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (fullTensorSubalgebra X Y) (fullTensorSubalgebra_separatesPoints X Y)
  intro h
  have hh_top : h ∈ (fullTensorSubalgebra X Y).topologicalClosure := by
    rw [hsw]
    trivial
  exact closure_minimal hfull_sub isClosed_closure hh_top

/-- **Urysohn separation inside a dense unital Riesz subspace**: if `E` is a uniformly dense
Riesz subspace of `C(X, ℝ)` containing `1` on a compact Hausdorff space `X`, `U` is open, and
`w ∈ U`, then there exists `h ∈ E` with `0 ≤ h`, `h ≤ 1`, `h w = 1`, and `∀ x ∉ U, h x = 0`. -/
theorem exists_mem_rieszSubspace_urysohn {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {E : VectorLattice.RieszSubspace C(X, ℝ)}
    (hEdense : Dense (E : Set C(X, ℝ))) (hE1 : (1 : C(X, ℝ)) ∈ E)
    {U : Set X} (hU : IsOpen U) {w : X} (hw : w ∈ U) :
    ∃ h ∈ E, (0 : C(X, ℝ)) ≤ h ∧ h ≤ (1 : C(X, ℝ)) ∧ h w = 1 ∧ ∀ x ∉ U, h x = 0 := by
  have hdisj : Disjoint (Uᶜ) ({w} : Set X) :=
    Set.disjoint_left.mpr fun _ hxU hxw ↦ hxU (hxw ▸ hw)
  obtain ⟨f₀, hf₀_compl, hf₀_w, _⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl isClosed_singleton hdisj
  let f : C(X, ℝ) := (2 : ℝ) • f₀ - ((1 / 2 : ℝ) • (1 : C(X, ℝ)))
  obtain ⟨g, hgE, hfg⟩ := Metric.mem_closure_iff.mp (hEdense f) (1 / 2) (by norm_num)
  rw [dist_eq_norm] at hfg
  let h : C(X, ℝ) := (g ⊔ 0) ⊓ 1
  have hhE : h ∈ E := E.inf_mem (E.sup_mem hgE E.zero_mem) hE1
  refine ⟨h, hhE, ?_, inf_le_right, ?_, ?_⟩
  · exact le_inf le_sup_right fun _ ↦ zero_le_one
  · have hgw : 1 ≤ g w := by
      have hdiff : |f w - g w| < 1 / 2 := by
        simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
          ((f - g).norm_coe_le_norm w).trans_lt hfg
      have hfw : f w = 3 / 2 := by
        change 2 * f₀ w - 1 / 2 * 1 = 3 / 2
        rw [hf₀_w rfl]
        norm_num
      have ⟨hdiff1, _⟩ := abs_lt.mp hdiff
      linarith
    change min (max (g w) 0) 1 = 1
    have hmax : max (g w) 0 = g w := max_eq_left (zero_le_one.trans hgw)
    rw [hmax]
    exact min_eq_right hgw
  · intro x hxU
    have hgx : g x ≤ 0 := by
      have hdiff : |f x - g x| < 1 / 2 := by
        simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
          ((f - g).norm_coe_le_norm x).trans_lt hfg
      have hfx : f x = -(1 / 2) := by
        change 2 * f₀ x - 1 / 2 * 1 = -(1 / 2)
        rw [hf₀_compl hxU]
        norm_num
      have ⟨_, hdiff2⟩ := abs_lt.mp hdiff
      linarith
    change min (max (g x) 0) 1 = 0
    rw [max_eq_right hgx]
    norm_num

end StoneWeierstrassAndUrysohn

/-! ### Section 3: Schaefer Factorization and Injectivity on `C(X × Y, ℝ)` -/

section SchaeferFactorization

private lemma norm_rieszBimorphism_le {X Y Z : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [CompactSpace Z]
    {E : VectorLattice.RieszSubspace C(X, ℝ)} {F : VectorLattice.RieszSubspace C(Y, ℝ)}
    (hE1 : (1 : C(X, ℝ)) ∈ E) (hF1 : (1 : C(Y, ℝ)) ∈ F)
    {φ : E →ₗ[ℝ] F →ₗ[ℝ] C(Z, ℝ)} (hφ : φ.IsRieszBimorphism)
    (f : E) (g : F) :
    ‖φ f g‖ ≤ ‖φ ⟨1, hE1⟩ ⟨1, hF1⟩‖ * ‖(f : C(X, ℝ))‖ * ‖(g : C(Y, ℝ))‖ := by
  have hf_le : |f| ≤ ‖(f : C(X, ℝ))‖ • (⟨1, hE1⟩ : E) := Subtype.coe_le_coe.mp fun x ↦ by
    change |(f : C(X, ℝ)) x| ≤ ‖(f : C(X, ℝ))‖ * 1
    rw [mul_one]
    simpa only [Real.norm_eq_abs] using (f : C(X, ℝ)).norm_coe_le_norm x
  have hg_le : |g| ≤ ‖(g : C(Y, ℝ))‖ • (⟨1, hF1⟩ : F) := Subtype.coe_le_coe.mp fun y ↦ by
    change |(g : C(Y, ℝ)) y| ≤ ‖(g : C(Y, ℝ))‖ * 1
    rw [mul_one]
    simpa only [Real.norm_eq_abs] using (g : C(Y, ℝ)).norm_coe_le_norm y
  have hsmul_nonneg : (0 : F) ≤ ‖(g : C(Y, ℝ))‖ • (⟨1, hF1⟩ : F) :=
    Subtype.coe_le_coe.mp fun _ ↦ mul_nonneg (norm_nonneg _) zero_le_one
  have hφ_le : |φ f g| ≤ (‖(f : C(X, ℝ))‖ * ‖(g : C(Y, ℝ))‖) • φ ⟨1, hE1⟩ ⟨1, hF1⟩ := by
    rw [hφ.map_abs_eq f g]
    calc φ |f| |g| ≤ φ (‖(f : C(X, ℝ))‖ • ⟨1, hE1⟩) (‖(g : C(Y, ℝ))‖ • ⟨1, hF1⟩) :=
          hφ.mono hf_le hg_le (abs_nonneg f) hsmul_nonneg
      _ = (‖(f : C(X, ℝ))‖ * ‖(g : C(Y, ℝ))‖) • φ ⟨1, hE1⟩ ⟨1, hF1⟩ := by
          rw [LinearMap.map_smul₂, map_smul, smul_smul]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z ↦ ?_
  have hz1 : |(φ f g) z| ≤
      (‖(f : C(X, ℝ))‖ * ‖(g : C(Y, ℝ))‖) * (φ ⟨1, hE1⟩ ⟨1, hF1⟩) z := hφ_le z
  have hz2 : (φ ⟨1, hE1⟩ ⟨1, hF1⟩) z ≤ ‖φ ⟨1, hE1⟩ ⟨1, hF1⟩‖ :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using (φ ⟨1, hE1⟩ ⟨1, hF1⟩).norm_coe_le_norm z)
  calc ‖(φ f g) z‖ = |(φ f g) z| := Real.norm_eq_abs _
    _ ≤ (‖(f : C(X, ℝ))‖ * ‖(g : C(Y, ℝ))‖) * (φ ⟨1, hE1⟩ ⟨1, hF1⟩) z := hz1
    _ ≤ (‖(f : C(X, ℝ))‖ * ‖(g : C(Y, ℝ))‖) * ‖φ ⟨1, hE1⟩ ⟨1, hF1⟩‖ :=
        mul_le_mul_of_nonneg_left hz2 (by positivity)
    _ = ‖φ ⟨1, hE1⟩ ⟨1, hF1⟩‖ * ‖(f : C(X, ℝ))‖ * ‖(g : C(Y, ℝ))‖ := by ring

private lemma rieszHom_real_lipschitz_of_dense {X : Type*}
    [TopologicalSpace X] [CompactSpace X]
    {E : VectorLattice.RieszSubspace C(X, ℝ)}
    (hEdense : Dense (E : Set C(X, ℝ))) (hE1 : (1 : C(X, ℝ)) ∈ E)
    (ψ : RieszHom ℝ E ℝ) :
    ∃ (extFun : C(X, ℝ) → ℝ),
      Continuous extFun ∧ (∀ f : E, extFun f = ψ f) := by
  let C0 : ℝ := ψ ⟨1, hE1⟩
  have h1_nonneg : (0 : E) ≤ ⟨1, hE1⟩ := Subtype.coe_le_coe.mp fun _ ↦ zero_le_one
  have hC0 : 0 ≤ C0 := ψ.isRieszHom_toLinearMap.nonneg_of_nonneg h1_nonneg
  have hlip : ∀ f₁ f₂ : E, dist (ψ f₁) (ψ f₂) ≤ C0 * dist f₁ f₂ := fun f₁ f₂ ↦ by
    have hle : |f₁ - f₂| ≤ ‖(f₁ : C(X, ℝ)) - (f₂ : C(X, ℝ))‖ • (⟨1, hE1⟩ : E) :=
      Subtype.coe_le_coe.mp fun x ↦ by
        change |(f₁ : C(X, ℝ)) x - (f₂ : C(X, ℝ)) x| ≤ ‖(f₁ : C(X, ℝ)) - (f₂ : C(X, ℝ))‖ * 1
        rw [mul_one]
        simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
          ((f₁ : C(X, ℝ)) - (f₂ : C(X, ℝ))).norm_coe_le_norm x
    have h1 : |ψ (f₁ - f₂)| ≤ ‖(f₁ : C(X, ℝ)) - (f₂ : C(X, ℝ))‖ * C0 := by
      calc |ψ (f₁ - f₂)| = ψ |f₁ - f₂| := (ψ.map_abs (f₁ - f₂)).symm
        _ ≤ ψ (‖(f₁ : C(X, ℝ)) - (f₂ : C(X, ℝ))‖ • ⟨1, hE1⟩) :=
            ψ.isRieszHom_toLinearMap.monotone hle
        _ = ‖(f₁ : C(X, ℝ)) - (f₂ : C(X, ℝ))‖ * C0 := by
            rw [map_smul]
            rfl
    rw [Real.dist_eq, ← map_sub]
    have hdist : dist f₁ f₂ = ‖(f₁ : C(X, ℝ)) - (f₂ : C(X, ℝ))‖ := dist_eq_norm _ _
    rw [hdist]
    linarith [mul_comm C0 ‖(f₁ : C(X, ℝ)) - (f₂ : C(X, ℝ))‖]
  have huc : UniformContinuous ψ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨C0, hC0⟩) hlip).uniformContinuous
  let ind : IsDenseInducing ((↑) : E → C(X, ℝ)) := hEdense.isDenseInducing_val
  have hext_exists : ∀ b : C(X, ℝ),
      ∃ c : ℝ, Filter.Tendsto ψ (Filter.comap Subtype.val (nhds b)) (nhds c) := by
    intro b
    have hne : (Filter.comap ((↑) : E → C(X, ℝ)) (nhds b)).NeBot := by
      rw [Filter.comap_neBot_iff]
      intro U hU
      obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
      obtain ⟨y, hyE, hyU⟩ := Metric.mem_closure_iff.mp (hEdense b) δ hδ
      exact ⟨⟨y, hyE⟩, hball (Metric.mem_ball.mpr (dist_comm b y ▸ hyU))⟩
    have hcauchy_dom : Cauchy (Filter.comap ((↑) : E → C(X, ℝ)) (nhds b)) := by
      rw [Metric.cauchy_iff]
      refine ⟨hne, fun ε hε ↦ ?_⟩
      refine ⟨{f : E | (f : C(X, ℝ)) ∈ Metric.ball b (ε / 2)},
        Filter.mem_comap.mpr ⟨Metric.ball b (ε / 2), Metric.ball_mem_nhds b (half_pos hε),
          fun _ h ↦ h⟩, fun f₁ hf₁ f₂ hf₂ ↦ ?_⟩
      change dist (f₁ : C(X, ℝ)) (f₂ : C(X, ℝ)) < ε
      exact (dist_triangle_right _ _ b).trans_lt (add_halves ε ▸ add_lt_add hf₁ hf₂)
    exact CompleteSpace.complete (hcauchy_dom.map huc)
  exact ⟨ind.extend ψ, ind.continuous_extend hext_exists, ind.extend_eq huc.continuous⟩

private noncomputable def extendDenseRieszHom {X : Type*}
    [TopologicalSpace X] [CompactSpace X]
    {E : VectorLattice.RieszSubspace C(X, ℝ)}
    (hEdense : Dense (E : Set C(X, ℝ))) (hE1 : (1 : C(X, ℝ)) ∈ E)
    (ψ : RieszHom ℝ E ℝ) : RieszHom ℝ C(X, ℝ) ℝ := by
  let hspec := rieszHom_real_lipschitz_of_dense hEdense hE1 ψ
  let extFun : C(X, ℝ) → ℝ := hspec.choose
  have hext_cont : Continuous extFun := hspec.choose_spec.1
  have hext_val : ∀ f : E, extFun f = ψ f := hspec.choose_spec.2
  have hext_add : ∀ f g : C(X, ℝ), extFun (f + g) = extFun f + extFun g := by
    have hclosed : IsClosed
        {p : C(X, ℝ) × C(X, ℝ) | extFun (p.1 + p.2) = extFun p.1 + extFun p.2} :=
      isClosed_eq (hext_cont.comp (continuous_fst.add continuous_snd))
        ((hext_cont.comp continuous_fst).add (hext_cont.comp continuous_snd))
    have hsub : ((E : Set C(X, ℝ)) ×ˢ (E : Set C(X, ℝ))) ⊆
        {p : C(X, ℝ) × C(X, ℝ) | extFun (p.1 + p.2) = extFun p.1 + extFun p.2} := by
      rintro ⟨f₀, g₀⟩ ⟨hf₀, hg₀⟩
      let e₁ : E := ⟨f₀, hf₀⟩
      let e₂ : E := ⟨g₀, hg₀⟩
      change extFun ((e₁ + e₂ : E) : C(X, ℝ)) = extFun (e₁ : C(X, ℝ)) + extFun (e₂ : C(X, ℝ))
      rw [hext_val, hext_val, hext_val, map_add]
    intro f g
    exact (IsClosed.closure_subset_iff hclosed).mpr hsub ((hEdense.prod hEdense) (f, g))
  have hext_smul : ∀ (r : ℝ) (f : C(X, ℝ)), extFun (r • f) = r * extFun f := by
    intro r
    have hclosed : IsClosed {f : C(X, ℝ) | extFun (r • f) = r * extFun f} :=
      isClosed_eq (hext_cont.comp (continuous_const_smul r))
        (continuous_const.mul hext_cont)
    have hsub : (E : Set C(X, ℝ)) ⊆ {f : C(X, ℝ) | extFun (r • f) = r * extFun f} := by
      intro f₀ hf₀
      let e₀ : E := ⟨f₀, hf₀⟩
      change extFun ((r • e₀ : E) : C(X, ℝ)) = r * extFun (e₀ : C(X, ℝ))
      rw [hext_val, hext_val, map_smul]
      rfl
    intro f
    exact (IsClosed.closure_subset_iff hclosed).mpr hsub (hEdense f)
  have hext_abs : ∀ f : C(X, ℝ), extFun |f| = |extFun f| := by
    have hcont_abs_C : Continuous (fun f : C(X, ℝ) ↦ |f|) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ by
          simpa only [Real.norm_eq_abs, ContinuousMap.abs_apply, ContinuousMap.sub_apply] using
            (abs_abs_sub_abs_le (f x) (g x)).trans (by
              simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
                (f - g).norm_coe_le_norm x)).continuous
    have hclosed : IsClosed {f : C(X, ℝ) | extFun |f| = |extFun f|} :=
      isClosed_eq (hext_cont.comp hcont_abs_C) (continuous_abs.comp hext_cont)
    have hsub : (E : Set C(X, ℝ)) ⊆ {f : C(X, ℝ) | extFun |f| = |extFun f|} := by
      intro f₀ hf₀
      let e₀ : E := ⟨f₀, hf₀⟩
      change extFun ((|e₀| : E) : C(X, ℝ)) = |extFun (e₀ : C(X, ℝ))|
      rw [hext_val, hext_val, ψ.map_abs]
    intro f
    exact (IsClosed.closure_subset_iff hclosed).mpr hsub (hEdense f)
  exact
    { toFun := extFun
      map_add' := hext_add
      map_smul' := hext_smul
      map_sup' := fun f g ↦ by
        have hsub : g - f = g + (-1 : ℝ) • f := by rw [neg_one_smul, sub_eq_add_neg]
        rw [sup_eq_half_smul_add_add_abs_sub' ℝ f g, hext_smul, hext_add, hext_add, hext_abs,
          hsub, hext_add, hext_smul, sup_eq_half_smul_add_add_abs_sub' ℝ (extFun f) (extFun g)]
        simp only [smul_eq_mul, sub_eq_add_neg, neg_one_mul] }

private lemma extendDenseRieszHom_apply {X : Type*}
    [TopologicalSpace X] [CompactSpace X]
    {E : VectorLattice.RieszSubspace C(X, ℝ)}
    (hEdense : Dense (E : Set C(X, ℝ))) (hE1 : (1 : C(X, ℝ)) ∈ E)
    (ψ : RieszHom ℝ E ℝ) (f : E) :
    extendDenseRieszHom hEdense hE1 ψ f = ψ f :=
  (rieszHom_real_lipschitz_of_dense hEdense hE1 ψ).choose_spec.2 f

/-- **Schaefer Factorization Theorem**: if `X, Y, Z` are compact Hausdorff spaces,
`E ⊆ C(X, ℝ)` and `F ⊆ C(Y, ℝ)` are uniformly dense Riesz subspaces containing the constant
function `1`, and `φ : E →ₗ[ℝ] F →ₗ[ℝ] C(Z, ℝ)` is a Riesz bimorphism, then there exists a unique
Riesz homomorphism `T : RieszHom ℝ C(X × Y, ℝ) C(Z, ℝ)` such that
`T (natProdBilin X Y f g) = φ f g` for all `f : E` and `g : F`. -/
theorem existsUnique_rieszHom_comp_natProdBilin {X Y Z : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace Z] [CompactSpace Z]
    {E : VectorLattice.RieszSubspace C(X, ℝ)} {F : VectorLattice.RieszSubspace C(Y, ℝ)}
    (hEdense : Dense (E : Set C(X, ℝ))) (hFdense : Dense (F : Set C(Y, ℝ)))
    (hE1 : (1 : C(X, ℝ)) ∈ E) (hF1 : (1 : C(Y, ℝ)) ∈ F)
    {φ : E →ₗ[ℝ] F →ₗ[ℝ] C(Z, ℝ)} (hφ : φ.IsRieszBimorphism) :
    ∃! T : RieszHom ℝ C(X × Y, ℝ) C(Z, ℝ),
      ∀ (f : E) (g : F), T (natProdBilin X Y f g) = φ f g := by
  let uE : E := ⟨1, hE1⟩
  let uF : F := ⟨1, hF1⟩
  by_cases hX : IsEmpty X
  · have huE0 : uE = 0 := Subtype.ext (ContinuousMap.ext fun x ↦ hX.elim x)
    let T0 : RieszHom ℝ C(X × Y, ℝ) C(Z, ℝ) :=
      { toFun := fun _ ↦ 0
        map_add' := fun _ _ ↦ (add_zero 0).symm
        map_smul' := fun _ _ ↦ (smul_zero _).symm
        map_sup' := fun _ _ ↦ (sup_idem 0).symm }
    refine ⟨T0, fun f g ↦ ?_, fun T' _ ↦ ?_⟩
    · have hn := norm_rieszBimorphism_le hE1 hF1 hφ f g
      have h0 : φ uE uF = 0 := by rw [huE0, map_zero, LinearMap.zero_apply]
      rw [h0, norm_zero, zero_mul, zero_mul] at hn
      exact (norm_le_zero_iff.mp hn).symm
    · ext h
      have hh0 : h = 0 := ContinuousMap.ext fun p ↦ hX.elim p.1
      rw [hh0, map_zero]
      rfl
  by_cases hY : IsEmpty Y
  · have huF0 : uF = 0 := Subtype.ext (ContinuousMap.ext fun y ↦ hY.elim y)
    let T0 : RieszHom ℝ C(X × Y, ℝ) C(Z, ℝ) :=
      { toFun := fun _ ↦ 0
        map_add' := fun _ _ ↦ (add_zero 0).symm
        map_smul' := fun _ _ ↦ (smul_zero _).symm
        map_sup' := fun _ _ ↦ (sup_idem 0).symm }
    refine ⟨T0, fun f g ↦ ?_, fun T' _ ↦ ?_⟩
    · have hn := norm_rieszBimorphism_le hE1 hF1 hφ f g
      have h0 : φ uE uF = 0 := by rw [huF0, map_zero]
      rw [h0, norm_zero, zero_mul, zero_mul] at hn
      exact (norm_le_zero_iff.mp hn).symm
    · ext h
      have hh0 : h = 0 := ContinuousMap.ext fun p ↦ hY.elim p.2
      rw [hh0, map_zero]
      rfl
  push Not at hX hY
  let evalZ : Z → RieszHom ℝ C(Z, ℝ) ℝ := fun z ↦
    { toFun := fun h ↦ h z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_sup' := fun _ _ ↦ rfl }
  have hpoint : ∀ z : Z, ∃ (lam : ℝ) (p : X × Y),
      0 ≤ lam ∧ ∀ (f : E) (g : F), (φ f g) z = lam * natProdBilin X Y f g p := by
    intro z
    have huE_nonneg : (0 : E) ≤ uE := Subtype.coe_le_coe.mp fun _ ↦ zero_le_one
    have huF_nonneg : (0 : F) ≤ uF := Subtype.coe_le_coe.mp fun _ ↦ zero_le_one
    let ψX : RieszHom ℝ E ℝ := (evalZ z).comp ⟨φ.flip uF, hφ.1 uF huF_nonneg⟩
    let ψY : RieszHom ℝ F ℝ := (evalZ z).comp ⟨φ uE, hφ.2 uE huE_nonneg⟩
    obtain ⟨lam, x₀, hlam, hx₀⟩ := VectorLattice.exists_smul_eval_of_rieszHom_continuousMap_real
      (extendDenseRieszHom hEdense hE1 ψX)
    obtain ⟨mu, y₀, hmu, hy₀⟩ := VectorLattice.exists_smul_eval_of_rieszHom_continuousMap_real
      (extendDenseRieszHom hFdense hF1 ψY)
    have hlam_eq : lam = (φ uE uF) z := by
      have h1 := hx₀ 1
      have h1_eq : (1 : C(X, ℝ)) = (uE : C(X, ℝ)) := rfl
      rw [h1_eq, extendDenseRieszHom_apply] at h1
      change (φ uE uF) z = lam * 1 at h1
      linarith
    have hmu_eq : mu = (φ uE uF) z := by
      have h1 := hy₀ 1
      have h1_eq : (1 : C(Y, ℝ)) = (uF : C(Y, ℝ)) := rfl
      rw [h1_eq, extendDenseRieszHom_apply] at h1
      change (φ uE uF) z = mu * 1 at h1
      linarith
    have hlam_mu : lam = mu := hlam_eq.trans hmu_eq.symm
    refine ⟨lam, (x₀, y₀), hlam, fun f g ↦ ?_⟩
    have hf_eval : (φ f uF) z = lam * (f : C(X, ℝ)) x₀ := by
      have h1 := hx₀ f
      rwa [extendDenseRieszHom_apply] at h1
    let c : ℝ := (g : C(Y, ℝ)) y₀
    let g₀ : F := g - c • uF
    have hg₀_zero : (φ f g₀) z = 0 := by
      have hle1 : |(φ f g₀) z| ≤ (φ |f| |g₀|) z := by
        have habs_eq : |φ f g₀| z = (φ |f| |g₀|) z :=
          DFunLike.congr_fun (hφ.map_abs_eq f g₀) z
        exact habs_eq.le
      have hf_bound : |f| ≤ ‖(f : C(X, ℝ))‖ • uE := Subtype.coe_le_coe.mp fun x ↦ by
        change |(f : C(X, ℝ)) x| ≤ ‖(f : C(X, ℝ))‖ * 1
        rw [mul_one]
        simpa only [Real.norm_eq_abs] using (f : C(X, ℝ)).norm_coe_le_norm x
      have hle2 : φ |f| |g₀| ≤ φ (‖(f : C(X, ℝ))‖ • uE) |g₀| :=
        hφ.mono hf_bound le_rfl (abs_nonneg f) (abs_nonneg g₀)
      have hg₀_eval : (φ uE |g₀|) z = 0 := by
        have h1 := hy₀ |g₀|
        have h1' : ψY |g₀| = mu * (|g₀| : C(Y, ℝ)) y₀ :=
          (extendDenseRieszHom_apply hFdense hF1 ψY |g₀|).symm.trans h1
        have hg₀_y : (|g₀| : C(Y, ℝ)) y₀ = 0 := by
          change |(g : C(Y, ℝ)) y₀ - c * 1| = 0
          simp [c]
        change ψY |g₀| = 0
        rw [h1', hg₀_y, mul_zero]
      have hle3 : |(φ f g₀) z| ≤ 0 := by
        calc |(φ f g₀) z| ≤ (φ |f| |g₀|) z := hle1
          _ ≤ (φ (‖(f : C(X, ℝ))‖ • uE) |g₀|) z := hle2 z
          _ = ‖(f : C(X, ℝ))‖ * (φ uE |g₀|) z := by
              rw [LinearMap.map_smul₂]
              rfl
          _ = 0 := by rw [hg₀_eval, mul_zero]
      exact abs_eq_zero.mp (le_antisymm hle3 (abs_nonneg _))
    have hg_decomp : g = g₀ + c • uF := by simp [g₀]
    calc (φ f g) z = (φ f (g₀ + c • uF)) z := by rw [← hg_decomp]
      _ = (φ f g₀) z + c * (φ f uF) z := by
          rw [map_add, map_smul]
          rfl
      _ = 0 + c * (lam * (f : C(X, ℝ)) x₀) := by rw [hg₀_zero, hf_eval]
      _ = lam * ((f : C(X, ℝ)) x₀ * (g : C(Y, ℝ)) y₀) := by dsimp [c]; ring
      _ = lam * natProdBilin X Y f g (x₀, y₀) := rfl
  choose lam pt hlam_nonneg hpt_eq using hpoint
  have hlam_bound : ∀ z : Z, lam z ≤ ‖φ uE uF‖ := fun z ↦ by
    have h1 : (φ uE uF) z = lam z := by
      have h := hpt_eq z uE uF
      change (φ uE uF) z = lam z * (1 * 1) at h
      linarith
    rw [← h1]
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using (φ uE uF).norm_coe_le_norm z)
  let M : Submodule ℝ C(X × Y, ℝ) :=
    Submodule.span ℝ (Set.range fun p : E × F ↦ natProdBilin X Y p.1 p.2)
  have hcont_span : ∀ h ∈ M, Continuous (fun z : Z ↦ lam z * h (pt z)) := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨f, g⟩, rfl⟩ := hx
      have heq : (fun z : Z ↦ lam z * natProdBilin X Y f g (pt z)) = φ f g :=
        funext fun z ↦ (hpt_eq z f g).symm
      rw [heq]
      exact (φ f g).continuous
    | zero =>
      simpa only [ContinuousMap.zero_apply, mul_zero] using continuous_const
    | add x y _ _ ihx ihy =>
      have heq : (fun z : Z ↦ lam z * (x + y) (pt z)) =
          (fun z : Z ↦ lam z * x (pt z)) + (fun z : Z ↦ lam z * y (pt z)) := funext fun z ↦ by
        change lam z * (x (pt z) + y (pt z)) = lam z * x (pt z) + lam z * y (pt z)
        ring
      rw [heq]
      exact ihx.add ihy
    | smul r x _ ihx =>
      have heq : (fun z : Z ↦ lam z * (r • x) (pt z)) =
          fun z : Z ↦ r * (lam z * x (pt z)) := funext fun z ↦ by
        change lam z * (r * x (pt z)) = r * (lam z * x (pt z))
        ring
      rw [heq]
      exact continuous_const.mul ihx
  have hcont_all : ∀ h : C(X × Y, ℝ), Continuous (fun z : Z ↦ lam z * h (pt z)) := by
    intro h
    rw [continuous_iff_continuousAt]
    intro z₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let B : ℝ := ‖φ uE uF‖ + 1
    have hB : 0 < B := by positivity
    obtain ⟨h₀, hh₀M, hh₀_dist⟩ := Metric.mem_closure_iff.mp
      (dense_span_natProdBilin_range hEdense hFdense h) (ε / (3 * B)) (div_pos hε (by positivity))
    rw [dist_eq_norm] at hh₀_dist
    have hU_nhds : ∀ᶠ z in nhds z₀,
        dist (lam z * h₀ (pt z)) (lam z₀ * h₀ (pt z₀)) < ε / 3 :=
      Metric.tendsto_nhds.mp (hcont_span h₀ hh₀M).continuousAt (ε / 3) (by linarith)
    refine hU_nhds.mono fun z hz ↦ ?_
    rw [Real.dist_eq] at hz ⊢
    have h1 : |lam z * h (pt z) - lam z * h₀ (pt z)| < ε / 3 := by
      have hsub : lam z * h (pt z) - lam z * h₀ (pt z) = lam z * (h (pt z) - h₀ (pt z)) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (hlam_nonneg z)]
      have hh_pt : |h (pt z) - h₀ (pt z)| ≤ ‖h - h₀‖ := by
        simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
          (h - h₀).norm_coe_le_norm (pt z)
      calc lam z * |h (pt z) - h₀ (pt z)| ≤ ‖φ uE uF‖ * ‖h - h₀‖ :=
            mul_le_mul (hlam_bound z) hh_pt (abs_nonneg _) (norm_nonneg _)
        _ < B * (ε / (3 * B)) :=
            mul_lt_mul'' (lt_add_of_pos_right _ zero_lt_one) hh₀_dist
              (norm_nonneg _) (norm_nonneg _)
        _ = ε / 3 := by field_simp [hB.ne']
    have h2 : |lam z * h₀ (pt z) - lam z₀ * h₀ (pt z₀)| < ε / 3 := hz
    have h3 : |lam z₀ * h₀ (pt z₀) - lam z₀ * h (pt z₀)| < ε / 3 := by
      have hsub : lam z₀ * h₀ (pt z₀) - lam z₀ * h (pt z₀) =
          lam z₀ * (h₀ (pt z₀) - h (pt z₀)) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (hlam_nonneg z₀), abs_sub_comm]
      have hh_pt : |h (pt z₀) - h₀ (pt z₀)| ≤ ‖h - h₀‖ := by
        simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
          (h - h₀).norm_coe_le_norm (pt z₀)
      calc lam z₀ * |h (pt z₀) - h₀ (pt z₀)| ≤ ‖φ uE uF‖ * ‖h - h₀‖ :=
            mul_le_mul (hlam_bound z₀) hh_pt (abs_nonneg _) (norm_nonneg _)
        _ < B * (ε / (3 * B)) :=
            mul_lt_mul'' (lt_add_of_pos_right _ zero_lt_one) hh₀_dist
              (norm_nonneg _) (norm_nonneg _)
        _ = ε / 3 := by field_simp [hB.ne']
    calc |lam z * h (pt z) - lam z₀ * h (pt z₀)|
        = |(lam z * h (pt z) - lam z * h₀ (pt z)) +
            (lam z * h₀ (pt z) - lam z₀ * h₀ (pt z₀)) +
            (lam z₀ * h₀ (pt z₀) - lam z₀ * h (pt z₀))| := by ring_nf
      _ ≤ |lam z * h (pt z) - lam z * h₀ (pt z)| +
            |lam z * h₀ (pt z) - lam z₀ * h₀ (pt z₀)| +
            |lam z₀ * h₀ (pt z₀) - lam z₀ * h (pt z₀)| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
      _ = ε := by ring
  let T : RieszHom ℝ C(X × Y, ℝ) C(Z, ℝ) :=
    { toFun := fun h ↦ ⟨fun z ↦ lam z * h (pt z), hcont_all h⟩
      map_add' := fun h₁ h₂ ↦ ContinuousMap.ext fun z ↦ by
        change lam z * (h₁ (pt z) + h₂ (pt z)) = lam z * h₁ (pt z) + lam z * h₂ (pt z)
        ring
      map_smul' := fun r h ↦ ContinuousMap.ext fun z ↦ by
        change lam z * (r * h (pt z)) = r * (lam z * h (pt z))
        ring
      map_sup' := fun h₁ h₂ ↦ ContinuousMap.ext fun z ↦ by
        change lam z * max (h₁ (pt z)) (h₂ (pt z)) =
          max (lam z * h₁ (pt z)) (lam z * h₂ (pt z))
        exact mul_max_of_nonneg (h₁ (pt z)) (h₂ (pt z)) (hlam_nonneg z) }
  refine ⟨T, fun f g ↦ ContinuousMap.ext fun z ↦ (hpt_eq z f g).symm, fun T' hT' ↦ ?_⟩
  have hT_cont : Continuous T := VectorLattice.continuous_of_rieszHom_continuousMap T
  have hT'_cont : Continuous T' := VectorLattice.continuous_of_rieszHom_continuousMap T'
  have hagree : Set.EqOn T' T (M : Set C(X × Y, ℝ)) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨f, g⟩, rfl⟩ := hx
      exact (hT' f g).trans (ContinuousMap.ext fun z ↦ hpt_eq z f g)
    | zero => rw [map_zero, map_zero]
    | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]
    | smul r x _ ihx => rw [map_smul, map_smul, ihx]
  ext h
  have heq_h : T' h = T h :=
    (IsClosed.closure_subset_iff (isClosed_eq hT'_cont hT_cont)).mpr
      (fun w hw ↦ hagree hw) (dense_span_natProdBilin_range hEdense hFdense h)
  exact DFunLike.congr_fun heq_h _

/-- **Injectivity of unital bi-injective Schaefer factorizations**: under the hypotheses of
`existsUnique_rieszHom_comp_natProdBilin`, if additionally `φ ⟨1, hE1⟩ ⟨1, hF1⟩ = 1` and `φ` is
bi-injective, then `T` is injective. -/
theorem injective_of_natProdBilin_factorization {X Y Z : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace Z] [CompactSpace Z]
    {E : VectorLattice.RieszSubspace C(X, ℝ)} {F : VectorLattice.RieszSubspace C(Y, ℝ)}
    (hEdense : Dense (E : Set C(X, ℝ))) (hFdense : Dense (F : Set C(Y, ℝ)))
    (hE1 : (1 : C(X, ℝ)) ∈ E) (hF1 : (1 : C(Y, ℝ)) ∈ F)
    {φ : E →ₗ[ℝ] F →ₗ[ℝ] C(Z, ℝ)} (hφ_bi : φ.IsBiInjective)
    (hφ_one : φ ⟨1, hE1⟩ ⟨1, hF1⟩ = 1)
    {T : RieszHom ℝ C(X × Y, ℝ) C(Z, ℝ)}
    (hT : ∀ (f : E) (g : F), T (natProdBilin X Y f g) = φ f g) :
    Function.Injective T := by
  have hT1 : T 1 = 1 := by
    calc T 1 = T (natProdBilin X Y (1 : C(X, ℝ)) (1 : C(Y, ℝ))) := by rw [natProdBilin_one_one]
      _ = φ ⟨1, hE1⟩ ⟨1, hF1⟩ := hT ⟨1, hE1⟩ ⟨1, hF1⟩
      _ = 1 := hφ_one
  obtain ⟨π, ⟨hπ_cont, hπ_eq⟩, _⟩ :=
    VectorLattice.existsUnique_continuous_comp_of_unital_rieszHom T hT1
  have hπ_surj : Function.Surjective π := by
    by_contra hnot
    rw [Function.Surjective, not_forall] at hnot
    obtain ⟨⟨x, y⟩, hxy⟩ := hnot
    have hclosed : IsClosed (Set.range π) := (isCompact_range hπ_cont).isClosed
    have hopen : IsOpen (Set.range π)ᶜ := hclosed.isOpen_compl
    have hmem : (x, y) ∈ (Set.range π)ᶜ := hxy
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hopen x y hmem
    obtain ⟨f, hfE, _, _, hfx, hfU⟩ := exists_mem_rieszSubspace_urysohn hEdense hE1 hU hxU
    obtain ⟨g, hgF, _, _, hgy, hgV⟩ := exists_mem_rieszSubspace_urysohn hFdense hF1 hV hyV
    have hφfg_zero : φ ⟨f, hfE⟩ ⟨g, hgF⟩ = 0 := by
      rw [← hT ⟨f, hfE⟩ ⟨g, hgF⟩]
      ext z
      rw [hπ_eq, ContinuousMap.zero_apply, natProdBilin_apply]
      have hnotUV : π z ∉ U ×ˢ V := fun hmemUV ↦ hUV hmemUV (Set.mem_range_self z)
      rw [Set.mem_prod, not_and_or] at hnotUV
      rcases hnotUV with hx_notU | hy_notV
      · rw [hfU _ hx_notU, zero_mul]
      · rw [hgV _ hy_notV, mul_zero]
    rcases hφ_bi ⟨f, hfE⟩ ⟨g, hgF⟩ hφfg_zero with hf0 | hg0
    · have hf1 : f x = 0 :=
        (DFunLike.congr_fun (congrArg Subtype.val hf0) x).trans (ContinuousMap.zero_apply x)
      linarith
    · have hg1 : g y = 0 :=
        (DFunLike.congr_fun (congrArg Subtype.val hg0) y).trans (ContinuousMap.zero_apply y)
      linarith
  intro h₁ h₂ h12
  ext p
  obtain ⟨z, rfl⟩ := hπ_surj p
  calc h₁ (π z) = T h₁ z := (hπ_eq h₁ z).symm
    _ = T h₂ z := DFunLike.congr_fun h12 z
    _ = h₂ (π z) := hπ_eq h₂ z

end SchaeferFactorization

end Papers.arxiv_2402_04934
