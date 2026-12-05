module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salah Eddargani, Carla Manni, Hendrik
   Speleers, "Quadrature rules for splines of high smoothness on uniformly refined triangles",
   arXiv:2412.06678, https://arxiv.org/abs/2412.06678, DOI: https://doi.org/10.1090/mcom/4058.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06678.StarDimension

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Div
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Sub-Triangle Vertex-Knot Bernstein Identity and Boundary Cofactor Vanishing

This module establishes the multiset knot-permutation invariance, sub-triangle vertex-knot
Bernstein reduction, and boundary cofactor degree-vanishing lemmas used across both the
Clough--Tocher (Section 3) and Powell--Sabin (Section 4) simplex spline constructions in
Eddargani, Manni, and Speleers (`arXiv:2412.06678`):

1. **Multiset permutation invariance and disjoint open-simplex support**:
   `normAreaSpline_eq_of_card_filter_eq`, `normAreaSpline_eq_zero_of_range_subset_closedSimplex`,
   and `notMem_closedSimplex_of_mem_openSimplex_of_disjoint`.
2. **Master sub-triangle vertex-knot Bernstein identity**:
   `normAreaSpline_vertexKnots_eq_bernsteinFun`, expressing `normAreaSpline T K` on `S.openSimplex`
   as `(|T| / |S|) * bernsteinFun S a b c` whenever `K` places multiplicities `(a, b, c)` at the
   three vertices of `S`.
3. **Boundary cofactor degree vanishing**:
   `eq_zero_of_baryCoord_pow_dvd`, proving that any degree-`≤ d` bivariate polynomial divisible by
   `α_0^a`, `α_1^b`, and `α_2^c` with `d < a + b + c` vanishes identically.

## Main declarations

- `Papers.arxiv_2412_06678.normAreaSpline_eq_of_card_filter_eq`,
  `Papers.arxiv_2412_06678.normAreaSpline_eq_zero_of_range_subset_closedSimplex`,
  `Papers.arxiv_2412_06678.notMem_closedSimplex_of_mem_openSimplex_of_disjoint`.
- `Papers.arxiv_2412_06678.normAreaSpline_vertexKnots_eq_bernsteinFun`,
  `Papers.arxiv_2412_06678.eq_zero_of_baryCoord_pow_dvd`.

## Source correspondence

- `EMS_MCOM_final.tex`, Section 2.1 (lines 198--246), equation
  `\label{eq:Bernstein}` (line 515), and Section 4 Bernstein/sub-triangle reductions
  (lines 680--684, 775--798).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06678

open Finset Set WithLp
open scoped Polynomial

section SubTriangleBernstein

private lemma exists_perm_of_card_filter_eq :
    ∀ {n : ℕ} {α : Type*} [DecidableEq α] (K₁ K₂ : Fin n → α),
      (∀ q : α, (Finset.univ.filter fun m ↦ K₁ m = q).card =
        (Finset.univ.filter fun m ↦ K₂ m = q).card) →
      ∃ π : Equiv.Perm (Fin n), K₁ ∘ π = K₂
  | 0, _, _, K₁, K₂, _ => ⟨1, funext fun i ↦ i.elim0⟩
  | n + 1, α, _, K₁, K₂, hcard => by
      have hpos : 0 < (Finset.univ.filter fun m : Fin (n + 1) ↦ K₁ m = K₂ 0).card := by
        rw [hcard (K₂ 0)]
        exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      have ha_eq : K₁ a = K₂ 0 := (Finset.mem_filter.mp ha).2
      let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 a
      have hτ0 : (K₁ ∘ τ) 0 = K₂ 0 := by simp [τ, ha_eq]
      have hcard_τ : ∀ q : α,
          (Finset.univ.filter fun m : Fin (n + 1) ↦ (K₁ ∘ τ) m = q).card =
            (Finset.univ.filter fun m : Fin (n + 1) ↦ K₂ m = q).card := fun q ↦ by
        rw [← hcard q]
        refine Finset.card_bij (fun m _ ↦ τ m)
          (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
          (fun m₁ _ m₂ _ h ↦ τ.injective h)
          (fun m hm ↦ ⟨τ.symm m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [Function.comp_apply] using (Finset.mem_filter.mp hm).2⟩, τ.apply_symm_apply m⟩)
      have hsucc_card : ∀ (F : Fin (n + 1) → α) (q : α),
          (Finset.univ.filter fun m : Fin (n + 1) ↦ F m = q).card =
            (if F 0 = q then 1 else 0) +
              (Finset.univ.filter fun j : Fin n ↦ F j.succ = q).card := fun F q ↦ by
        have hsplit : (Finset.univ.filter fun m : Fin (n + 1) ↦ F m = q) =
            (if F 0 = q then ({0} : Finset (Fin (n + 1))) else ∅) ∪
              ((Finset.univ.filter fun j : Fin n ↦ F j.succ = q).map
                ⟨Fin.succ, Fin.succ_injective _⟩) := by
          ext m; cases m using Fin.cases with
          | zero => by_cases h0 : F 0 = q <;> simp [h0]
          | succ j => by_cases h0 : F 0 = q <;> simp [h0, Fin.succ_ne_zero]
        have hdisj : Disjoint (if F 0 = q then ({0} : Finset (Fin (n + 1))) else ∅)
            ((Finset.univ.filter fun j : Fin n ↦ F j.succ = q).map
              ⟨Fin.succ, Fin.succ_injective _⟩) := by
          by_cases h0 : F 0 = q <;> simp [h0]
        rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
        by_cases h0 : F 0 = q <;> simp [h0]
      have hcard' : ∀ q : α,
          (Finset.univ.filter fun j : Fin n ↦ (K₁ ∘ τ) j.succ = q).card =
            (Finset.univ.filter fun j : Fin n ↦ K₂ j.succ = q).card := fun q ↦ by
        have h := hcard_τ q
        rw [hsucc_card (K₁ ∘ τ) q, hsucc_card K₂ q, hτ0] at h
        omega
      obtain ⟨π', hπ'⟩ := exists_perm_of_card_filter_eq
        (fun j : Fin n ↦ (K₁ ∘ τ) j.succ) (fun j : Fin n ↦ K₂ j.succ) hcard'
      let σ : Equiv.Perm (Fin (n + 1)) :=
        { toFun := Fin.cases 0 (fun j ↦ (π' j).succ)
          invFun := Fin.cases 0 (fun j ↦ (π'.symm j).succ)
          left_inv := fun m ↦ by cases m using Fin.cases <;> simp
          right_inv := fun m ↦ by cases m using Fin.cases <;> simp }
      refine ⟨σ.trans τ, funext fun m ↦ ?_⟩
      cases m using Fin.cases with
      | zero => simpa [σ] using hτ0
      | succ j => simpa [σ, Function.comp_apply] using congrFun hπ' j

/-- Two knot sequences on `Fin (d + 3)` with identical point multiplicities define the exact same
`normAreaSpline T` everywhere on `ℝ²`. -/
theorem normAreaSpline_eq_of_card_filter_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (K₁ K₂ : Fin (d + 3) → EuclideanSpace ℝ (Fin 2))
    (hcard : ∀ q : EuclideanSpace ℝ (Fin 2),
      by classical exact (Finset.univ.filter fun m ↦ K₁ m = q).card =
        (Finset.univ.filter fun m ↦ K₂ m = q).card)
    (x : EuclideanSpace ℝ (Fin 2)) :
    normAreaSpline T K₁ x = normAreaSpline T K₂ x := by
  classical
  obtain ⟨π, rfl⟩ := exists_perm_of_card_filter_eq K₁ K₂ hcard
  exact (normAreaSpline_comp_perm T K₁ π x).symm

/-- If all knots of `K` belong to `S.closedSimplex` and `x ∉ S.closedSimplex`, then
`normAreaSpline T K x = 0`. -/
theorem normAreaSpline_eq_zero_of_range_subset_closedSimplex
    (T S : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    {K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)}
    (hrange : Set.range K ⊆ S.closedSimplex)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ S.closedSimplex) :
    normAreaSpline T K x = 0 :=
  normAreaSpline_eq_zero_of_notMem_convexHull T fun hmem ↦
    hx (convexHull_min hrange S.convex_closedSimplex hmem)

/-- If two planar triangles `S₁` and `S₂` have disjoint open simplices, no point of
`S₁.openSimplex` belongs to `S₂.closedSimplex`. -/
theorem notMem_closedSimplex_of_mem_openSimplex_of_disjoint
    {S₁ S₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint S₁.openSimplex S₂.openSimplex)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S₁.openSimplex) :
    x ∉ S₂.closedSimplex := by
  intro hcl
  rw [← S₂.closure_openSimplex, mem_closure_iff] at hcl
  obtain ⟨y, hy1, hy2⟩ := hcl S₁.openSimplex (isOpen_openSimplex_triangle S₁) hx
  exact Set.disjoint_left.mp hdisj hy1 hy2

/-- Exact knot-count reduction when deleting `m` from a tuple `K : Fin (n + 1) → α` via
`m.succAbove`. -/
theorem card_filter_succAbove {n : ℕ} {α : Type*} [DecidableEq α]
    (K : Fin (n + 1) → α) (m : Fin (n + 1)) (q : α) :
    (Finset.univ.filter fun j : Fin n ↦ K (m.succAbove j) = q).card =
      (Finset.univ.filter fun i : Fin (n + 1) ↦ K i = q).card -
        (if K m = q then 1 else 0) := by
  have hmap : (Finset.univ.filter fun j : Fin n ↦ K (m.succAbove j) = q).map
      ⟨m.succAbove, Fin.succAbove_right_injective⟩ =
      (Finset.univ.filter fun i : Fin (n + 1) ↦ K i = q).erase m := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_erase]
    exact ⟨fun ⟨j, hj, hk⟩ ↦ hk ▸ ⟨Fin.succAbove_ne m j, hj⟩,
      fun ⟨hne, hk⟩ ↦ let ⟨j, hj⟩ := Fin.exists_succAbove_eq hne; ⟨j, hj.symm ▸ hk, hj⟩⟩
  rw [← Finset.card_map ⟨m.succAbove, Fin.succAbove_right_injective⟩, hmap]
  by_cases hmq : K m = q
  · have hmem : m ∈ Finset.univ.filter fun i : Fin (n + 1) ↦ K i = q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmq⟩
    have her := Finset.card_erase_add_one hmem
    simp only [hmq, ↓reduceIte]; omega
  · rw [Finset.erase_eq_of_notMem (by simp [hmq])]
    simp [hmq]

/-- Signed area of three barycentric points `triPoint T α`, `triPoint T β`, `triPoint T γ` (`∑ = 1`)
expressed as the $3 \times 3$ barycentric determinant times `signedArea` of `T`. -/
theorem signedArea_triPoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (α β γ : Fin 3 → ℝ) (hα : ∑ s, α s = 1) (hβ : ∑ s, β s = 1) (hγ : ∑ s, γ s = 1) :
    SimplexSpline.signedArea (Quadrature.triPoint T α) (Quadrature.triPoint T β)
      (Quadrature.triPoint T γ) =
    ((α 0 * β 1 * γ 2 + α 1 * β 2 * γ 0 + α 2 * β 0 * γ 1) -
      (α 0 * β 2 * γ 1 + α 1 * β 0 * γ 2 + α 2 * β 1 * γ 0)) *
      SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2) := by
  rw [Fin.sum_univ_three] at hα hβ hγ
  have eα : α 0 = 1 - α 1 - α 2 := by linarith
  have eβ : β 0 = 1 - β 1 - β 2 := by linarith
  have eγ : γ 0 = 1 - γ 1 - γ 2 := by linarith
  rw [Quadrature.triPoint_def, Quadrature.triPoint_def, Quadrature.triPoint_def,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, eα, eβ, eγ]
  simp only [SimplexSpline.signedArea_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Master sub-triangle vertex-knot Bernstein identity**: if `K : Fin (d + 3) → ℝ²` places
multiplicities `(a, b, c) ∈ bernsteinTriples d` at the vertices `(S.points 0, S.points 1,
S.points 2)` of any planar triangle `S`, then for every `x ∈ S.openSimplex`,
`normAreaSpline T K x = (triAreaOf T / triAreaOf S) * bernsteinFun S a b c x`. -/
theorem normAreaSpline_vertexKnots_eq_bernsteinFun
    (T S : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d a b c : ℕ}
    (habc : (a, b, c) ∈ bernsteinTriples d)
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2))
    (ha : by classical exact (Finset.univ.filter fun m ↦ K m = S.points 0).card = a)
    (hb : by classical exact (Finset.univ.filter fun m ↦ K m = S.points 1).card = b)
    (hc : by classical exact (Finset.univ.filter fun m ↦ K m = S.points 2).card = c)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S.openSimplex) :
    normAreaSpline T K x = (triAreaOf T / triAreaOf S) * bernsteinFun S a b c x := by
  classical
  have hinj : Function.Injective S.points := S.independent.injective
  have hp01 : S.points 0 ≠ S.points 1 := hinj.ne (by decide)
  have hp02 : S.points 0 ≠ S.points 2 := hinj.ne (by decide)
  have hp12 : S.points 1 ≠ S.points 2 := hinj.ne (by decide)
  induction d generalizing a b c with
  | zero =>
    obtain ⟨ha1, hb1, hc1, hsum⟩ := mem_bernsteinTriples_iff.mp habc
    dsimp only at ha1 hb1 hc1 hsum
    have habc1 : a = 1 ∧ b = 1 ∧ c = 1 := ⟨by omega, by omega, by omega⟩
    rcases habc1 with ⟨rfl, rfl, rfl⟩
    let A₀ := Finset.univ.filter fun m : Fin 3 ↦ K m = S.points 0
    let A₁ := Finset.univ.filter fun m : Fin 3 ↦ K m = S.points 1
    let A₂ := Finset.univ.filter fun m : Fin 3 ↦ K m = S.points 2
    have hdisj01 : Disjoint A₀ A₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ hp01 (h0 ▸ h1)
    have hdisj012 : Disjoint (A₀ ∪ A₁) A₂ := Finset.disjoint_left.mpr fun m hm h2 ↦ by
      rcases Finset.mem_union.mp hm with h0 | h1
      · exact hp02 ((Finset.mem_filter.mp h0).2 ▸ (Finset.mem_filter.mp h2).2)
      · exact hp12 ((Finset.mem_filter.mp h1).2 ▸ (Finset.mem_filter.mp h2).2)
    have huniv : A₀ ∪ A₁ ∪ A₂ = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by
        rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
          ha, hb, hc, Finset.card_univ, Fintype.card_fin])
    have hcard_eq : ∀ q : EuclideanSpace ℝ (Fin 2),
        (Finset.univ.filter fun m : Fin 3 ↦ K m = q).card =
          (Finset.univ.filter fun m : Fin 3 ↦ S.points m = q).card := fun q ↦ by
      by_cases hq0 : q = S.points 0
      · subst hq0
        have hrhs : (Finset.univ.filter fun m : Fin 3 ↦ S.points m = S.points 0) = {0} := by
          ext m; fin_cases m <;> simp [hp01.symm, hp02.symm]
        rw [ha, hrhs, Finset.card_singleton]
      · by_cases hq1 : q = S.points 1
        · subst hq1
          have hrhs : (Finset.univ.filter fun m : Fin 3 ↦ S.points m = S.points 1) = {1} := by
            ext m; fin_cases m <;> simp [hp01, hp12.symm]
          rw [hb, hrhs, Finset.card_singleton]
        · by_cases hq2 : q = S.points 2
          · subst hq2
            have hrhs : (Finset.univ.filter fun m : Fin 3 ↦ S.points m = S.points 2) = {2} := by
              ext m; fin_cases m <;> simp [hp02, hp12]
            rw [hc, hrhs, Finset.card_singleton]
          · have hlhs : (Finset.univ.filter fun m : Fin 3 ↦ K m = q) = ∅ := by
              ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]
              have hm : m ∈ A₀ ∪ A₁ ∪ A₂ := huniv ▸ Finset.mem_univ m
              rcases Finset.mem_union.mp hm with hm01 | hm2
              · rcases Finset.mem_union.mp hm01 with hm0 | hm1
                · intro h; exact hq0 (h.symm.trans (Finset.mem_filter.mp hm0).2)
                · intro h; exact hq1 (h.symm.trans (Finset.mem_filter.mp hm1).2)
              · intro h; exact hq2 (h.symm.trans (Finset.mem_filter.mp hm2).2)
            have hrhs : (Finset.univ.filter fun m : Fin 3 ↦ S.points m = q) = ∅ := by
              ext m; fin_cases m <;> simp [Ne.symm hq0, Ne.symm hq1, Ne.symm hq2]
            rw [hlhs, hrhs]
    rw [normAreaSpline_eq_of_card_filter_eq T K S.points hcard_eq x,
      normAreaSpline_zero_of_mem_openSimplex T S hx, bernsteinFun_apply]
    simp
  | succ d ih =>
    obtain ⟨ha1, hb1, hc1, hsum⟩ := mem_bernsteinTriples_iff.mp habc
    dsimp only at ha1 hb1 hc1 hsum
    let A₀ := Finset.univ.filter fun m : Fin (d + 4) ↦ K m = S.points 0
    let A₁ := Finset.univ.filter fun m : Fin (d + 4) ↦ K m = S.points 1
    let A₂ := Finset.univ.filter fun m : Fin (d + 4) ↦ K m = S.points 2
    have hdisj01 : Disjoint A₀ A₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ hp01 (h0 ▸ h1)
    have hdisj012 : Disjoint (A₀ ∪ A₁) A₂ := Finset.disjoint_left.mpr fun m hm h2 ↦ by
      rcases Finset.mem_union.mp hm with h0 | h1
      · exact hp02 ((Finset.mem_filter.mp h0).2 ▸ (Finset.mem_filter.mp h2).2)
      · exact hp12 ((Finset.mem_filter.mp h1).2 ▸ (Finset.mem_filter.mp h2).2)
    have huniv : A₀ ∪ A₁ ∪ A₂ = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by
        rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
          ha, hb, hc, Finset.card_univ, Fintype.card_fin]; omega)
    have hall : ∀ m : Fin (d + 4), K m = S.points 0 ∨ K m = S.points 1 ∨ K m = S.points 2 := by
      intro m
      have hm : m ∈ A₀ ∪ A₁ ∪ A₂ := huniv ▸ Finset.mem_univ m
      rcases Finset.mem_union.mp hm with hm01 | hm2
      · rcases Finset.mem_union.mp hm01 with hm0 | hm1
        · exact Or.inl (Finset.mem_filter.mp hm0).2
        · exact Or.inr (Or.inl (Finset.mem_filter.mp hm1).2)
      · exact Or.inr (Or.inr (Finset.mem_filter.mp hm2).2)
    obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by rw [ha]; omega : 0 < A₀.card)
    obtain ⟨m₁, hm₁⟩ := Finset.card_pos.mp (by rw [hb]; omega : 0 < A₁.card)
    obtain ⟨m₂, hm₂⟩ := Finset.card_pos.mp (by rw [hc]; omega : 0 < A₂.card)
    have hKpos : SimplexSpline.hasPositiveArea K := ⟨m₀, m₁, m₂, by
      rw [(Finset.mem_filter.mp hm₀).2, (Finset.mem_filter.mp hm₁).2,
        (Finset.mem_filter.mp hm₂).2]
      exact signedArea_points_ne_zero S⟩
    let β : Fin (d + 4) → ℝ := fun m ↦
      if K m = S.points 0 then baryCoord S 0 x / (a : ℝ)
      else if K m = S.points 1 then baryCoord S 1 x / (b : ℝ)
      else baryCoord S 2 x / (c : ℝ)
    have hβ_split : ∀ {M : Type} [AddCommMonoid M] (f : Fin (d + 4) → M),
        ∑ m : Fin (d + 4), f m = ∑ m ∈ A₀, f m + ∑ m ∈ A₁, f m + ∑ m ∈ A₂, f m := fun f ↦ by
      rw [← huniv, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hβ1 : ∑ m, β m = 1 := by
      rw [hβ_split β,
        Finset.sum_congr rfl (s₁ := A₀) (g := fun _ ↦ baryCoord S 0 x / (a : ℝ))
          (fun m hm ↦ by simp [β, (Finset.mem_filter.mp hm).2]),
        Finset.sum_congr rfl (s₁ := A₁) (g := fun _ ↦ baryCoord S 1 x / (b : ℝ))
          (fun m hm ↦ by have h1 := (Finset.mem_filter.mp hm).2; simp [β, h1, hp01.symm]),
        Finset.sum_congr rfl (s₁ := A₂) (g := fun _ ↦ baryCoord S 2 x / (c : ℝ))
          (fun m hm ↦ by
            have h2 := (Finset.mem_filter.mp hm).2; simp [β, h2, hp02.symm, hp12.symm])]
      simp only [Finset.sum_const, nsmul_eq_mul]
      dsimp only [A₀, A₁, A₂]
      rw [ha, hb, hc, mul_div_cancel₀ _ ha_ne, mul_div_cancel₀ _ hb_ne, mul_div_cancel₀ _ hc_ne]
      simpa [Fin.sum_univ_three, add_assoc] using sum_baryCoord S x
    have hβx : ∑ m, β m • K m = x := by
      rw [hβ_split (fun m ↦ β m • K m),
        Finset.sum_congr rfl (s₁ := A₀) (g := fun _ ↦ (baryCoord S 0 x / (a : ℝ)) • S.points 0)
          (fun m hm ↦ by have h0 := (Finset.mem_filter.mp hm).2; simp [β, h0]),
        Finset.sum_congr rfl (s₁ := A₁) (g := fun _ ↦ (baryCoord S 1 x / (b : ℝ)) • S.points 1)
          (fun m hm ↦ by have h1 := (Finset.mem_filter.mp hm).2; simp [β, h1, hp01.symm]),
        Finset.sum_congr rfl (s₁ := A₂) (g := fun _ ↦ (baryCoord S 2 x / (c : ℝ)) • S.points 2)
          (fun m hm ↦ by
            have h2 := (Finset.mem_filter.mp hm).2; simp [β, h2, hp02.symm, hp12.symm])]
      simp only [Finset.sum_const]
      dsimp only [A₀, A₁, A₂]
      rw [ha, hb, hc, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, smul_smul,
        mul_div_cancel₀ _ ha_ne, mul_div_cancel₀ _ hb_ne, mul_div_cancel₀ _ hc_ne]
      simpa [Quadrature.triPoint_def, Fin.sum_univ_three, add_assoc] using triPoint_baryCoord S x
    rw [normAreaSpline_recurrence T hKpos x β hβ1 hβx, hβ_split]
    have hpos := (mem_openSimplex_iff_baryCoord_pos S).mp hx
    have hvanish_edge : ∀ (i₀ : Fin 3) (K' : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)),
        (∀ j, baryCoord S i₀ (K' j) = 0) → normAreaSpline T K' x = 0 := fun i₀ K' h0 ↦ by
      refine normAreaSpline_eq_zero_of_notMem_convexHull T fun hmem ↦ (hpos i₀).ne' ?_
      have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | baryCoord S i₀ z = 0} := by
        have heq : {z : EuclideanSpace ℝ (Fin 2) | baryCoord S i₀ z = 0} =
            (baryCoord S i₀) ⁻¹' ({0} : Set ℝ) := rfl
        rw [heq]
        exact (convex_singleton 0).affine_preimage (baryCoord S i₀)
      exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact h0 j) hconv hmem
    have hterm0 : ∑ m ∈ A₀, β m * normAreaSpline T (K ∘ m.succAbove) x =
        (((a - 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) *
          ((triAreaOf T / triAreaOf S) * bernsteinFun S a b c x) := by
      have hm_val : ∀ m ∈ A₀, β m * normAreaSpline T (K ∘ m.succAbove) x =
          (1 / (a : ℝ)) * (((a - 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) *
            ((triAreaOf T / triAreaOf S) * bernsteinFun S a b c x)) := fun m hm ↦ by
        have hm0 : K m = S.points 0 := (Finset.mem_filter.mp hm).2
        have hca : (Finset.univ.filter fun j ↦ (K ∘ m.succAbove) j = S.points 0).card = a - 1 := by
          simpa [Function.comp_apply, ha, hm0] using card_filter_succAbove K m (S.points 0)
        have hcb : (Finset.univ.filter fun j ↦ (K ∘ m.succAbove) j = S.points 1).card = b := by
          simpa [Function.comp_apply, hb, hm0, hp01] using card_filter_succAbove K m (S.points 1)
        have hcc : (Finset.univ.filter fun j ↦ (K ∘ m.succAbove) j = S.points 2).card = c := by
          simpa [Function.comp_apply, hc, hm0, hp02] using card_filter_succAbove K m (S.points 2)
        have hβm : β m = baryCoord S 0 x / (a : ℝ) := by simp [β, hm0]
        rw [hβm]
        by_cases ha2 : 2 ≤ a
        · have hbt_a : (a - 1, b, c) ∈ bernsteinTriples d :=
            mem_bernsteinTriples_iff.mpr ⟨by dsimp only; omega, hb1, hc1, by dsimp only; omega⟩
          have hrec := ih (a := a - 1) (b := b) (c := c) hbt_a (K ∘ m.succAbove) hca hcb hcc
          rw [hrec, bernsteinFun_apply, bernsteinFun_apply]
          have hsum1 : a - 1 + b + c - 3 = d := by omega
          have hsum2 : a + b + c - 3 = d + 1 := by omega
          have hfac_a : ((a - 1).factorial : ℝ) =
              ((a - 1 : ℕ) : ℝ) * ((a - 2).factorial : ℝ) := by
            rw [show a - 1 = (a - 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
          have hfac_d : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; rfl
          have hp_pow : baryCoord S 0 x ^ (a - 1) =
              baryCoord S 0 x * baryCoord S 0 x ^ (a - 2) := by
            rw [← pow_succ', show a - 2 + 1 = a - 1 by omega]
          rw [hsum1, hsum2, show a - 1 - 1 = a - 2 by omega]
          push_cast at hfac_a ⊢
          rw [hp_pow, hfac_a, hfac_d]
          have hd1_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
          have hf1 : (((a - 2).factorial : ℝ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf2 : (((b - 1).factorial : ℝ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf3 : (((c - 1).factorial : ℝ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have ha1_ne : (((a - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [ha_ne, hd1_ne, hf1, hf2, hf3, ha1_ne]
          push_cast; ring
        · have ha_eq : a = 1 := by omega
          subst ha_eq
          have hv : normAreaSpline T (K ∘ m.succAbove) x = 0 := hvanish_edge 0 _ fun j ↦ by
            rcases hall (m.succAbove j) with h0 | h1 | h2
            · exfalso
              have hmem : j ∈ Finset.univ.filter fun k ↦ (K ∘ m.succAbove) k = S.points 0 :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩
              have := Finset.card_pos.mpr ⟨j, hmem⟩; omega
            · simp [h1]
            · simp [h2]
          simp [hv]
      rw [Finset.sum_congr rfl hm_val, Finset.sum_const, ha, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel ha_ne, one_mul]
    have hterm1 : ∑ m ∈ A₁, β m * normAreaSpline T (K ∘ m.succAbove) x =
        (((b - 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) *
          ((triAreaOf T / triAreaOf S) * bernsteinFun S a b c x) := by
      have hm_val : ∀ m ∈ A₁, β m * normAreaSpline T (K ∘ m.succAbove) x =
          (1 / (b : ℝ)) * (((b - 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) *
            ((triAreaOf T / triAreaOf S) * bernsteinFun S a b c x)) := fun m hm ↦ by
        have hm1 : K m = S.points 1 := (Finset.mem_filter.mp hm).2
        have hca : (Finset.univ.filter fun j ↦ (K ∘ m.succAbove) j = S.points 0).card = a := by
          simpa [Function.comp_apply, ha, hm1, hp01.symm] using
            card_filter_succAbove K m (S.points 0)
        have hcb : (Finset.univ.filter fun j ↦ (K ∘ m.succAbove) j = S.points 1).card = b - 1 := by
          simpa [Function.comp_apply, hb, hm1] using card_filter_succAbove K m (S.points 1)
        have hcc : (Finset.univ.filter fun j ↦ (K ∘ m.succAbove) j = S.points 2).card = c := by
          simpa [Function.comp_apply, hc, hm1, hp12] using card_filter_succAbove K m (S.points 2)
        have hβm : β m = baryCoord S 1 x / (b : ℝ) := by simp [β, hm1, hp01.symm]
        rw [hβm]
        by_cases hb2 : 2 ≤ b
        · have hbt_b : (a, b - 1, c) ∈ bernsteinTriples d :=
            mem_bernsteinTriples_iff.mpr ⟨ha1, by dsimp only; omega, hc1, by dsimp only; omega⟩
          have hrec := ih (a := a) (b := b - 1) (c := c) hbt_b (K ∘ m.succAbove) hca hcb hcc
          rw [hrec, bernsteinFun_apply, bernsteinFun_apply]
          have hsum1 : a + (b - 1) + c - 3 = d := by omega
          have hsum2 : a + b + c - 3 = d + 1 := by omega
          have hfac_b : ((b - 1).factorial : ℝ) =
              ((b - 1 : ℕ) : ℝ) * ((b - 2).factorial : ℝ) := by
            rw [show b - 1 = (b - 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
          have hfac_d : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; rfl
          have hp_pow : baryCoord S 1 x ^ (b - 1) =
              baryCoord S 1 x * baryCoord S 1 x ^ (b - 2) := by
            rw [← pow_succ', show b - 2 + 1 = b - 1 by omega]
          rw [hsum1, hsum2, show b - 1 - 1 = b - 2 by omega]
          push_cast at hfac_b ⊢
          rw [hp_pow, hfac_b, hfac_d]
          have hd1_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
          have hf1 : (((a - 1).factorial : ℝ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf2 : (((b - 2).factorial : ℝ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf3 : (((c - 1).factorial : ℝ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hb1_ne : (((b - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hb_ne, hd1_ne, hf1, hf2, hf3, hb1_ne]
          push_cast; ring
        · have hb_eq : b = 1 := by omega
          subst hb_eq
          have hv : normAreaSpline T (K ∘ m.succAbove) x = 0 := hvanish_edge 1 _ fun j ↦ by
            rcases hall (m.succAbove j) with h0 | h1 | h2
            · simp [h0]
            · exfalso
              have hmem : j ∈ Finset.univ.filter fun k ↦ (K ∘ m.succAbove) k = S.points 1 :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
              have := Finset.card_pos.mpr ⟨j, hmem⟩; omega
            · simp [h2]
          simp [hv]
      rw [Finset.sum_congr rfl hm_val, Finset.sum_const, hb, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel hb_ne, one_mul]
    have hterm2 : ∑ m ∈ A₂, β m * normAreaSpline T (K ∘ m.succAbove) x =
        (((c - 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) *
          ((triAreaOf T / triAreaOf S) * bernsteinFun S a b c x) := by
      have hm_val : ∀ m ∈ A₂, β m * normAreaSpline T (K ∘ m.succAbove) x =
          (1 / (c : ℝ)) * (((c - 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) *
            ((triAreaOf T / triAreaOf S) * bernsteinFun S a b c x)) := fun m hm ↦ by
        have hm2 : K m = S.points 2 := (Finset.mem_filter.mp hm).2
        have hca : (Finset.univ.filter fun j ↦ (K ∘ m.succAbove) j = S.points 0).card = a := by
          simpa [Function.comp_apply, ha, hm2, hp02.symm] using
            card_filter_succAbove K m (S.points 0)
        have hcb : (Finset.univ.filter fun j ↦ (K ∘ m.succAbove) j = S.points 1).card = b := by
          simpa [Function.comp_apply, hb, hm2, hp12.symm] using
            card_filter_succAbove K m (S.points 1)
        have hcc : (Finset.univ.filter fun j ↦ (K ∘ m.succAbove) j = S.points 2).card = c - 1 := by
          simpa [Function.comp_apply, hc, hm2] using card_filter_succAbove K m (S.points 2)
        have hβm : β m = baryCoord S 2 x / (c : ℝ) := by simp [β, hm2, hp02.symm, hp12.symm]
        rw [hβm]
        by_cases hc2 : 2 ≤ c
        · have hbt_c : (a, b, c - 1) ∈ bernsteinTriples d :=
            mem_bernsteinTriples_iff.mpr ⟨ha1, hb1, by dsimp only; omega, by dsimp only; omega⟩
          have hrec := ih (a := a) (b := b) (c := c - 1) hbt_c (K ∘ m.succAbove) hca hcb hcc
          rw [hrec, bernsteinFun_apply, bernsteinFun_apply]
          have hsum1 : a + b + (c - 1) - 3 = d := by omega
          have hsum2 : a + b + c - 3 = d + 1 := by omega
          have hfac_c : ((c - 1).factorial : ℝ) =
              ((c - 1 : ℕ) : ℝ) * ((c - 2).factorial : ℝ) := by
            rw [show c - 1 = (c - 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
          have hfac_d : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; rfl
          have hp_pow : baryCoord S 2 x ^ (c - 1) =
              baryCoord S 2 x * baryCoord S 2 x ^ (c - 2) := by
            rw [← pow_succ', show c - 2 + 1 = c - 1 by omega]
          rw [hsum1, hsum2, show c - 1 - 1 = c - 2 by omega]
          push_cast at hfac_c ⊢
          rw [hp_pow, hfac_c, hfac_d]
          have hd1_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
          have hf1 : (((a - 1).factorial : ℝ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf2 : (((b - 1).factorial : ℝ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf3 : (((c - 2).factorial : ℝ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hc1_ne : (((c - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hc_ne, hd1_ne, hf1, hf2, hf3, hc1_ne]
          push_cast; ring
        · have hc_eq : c = 1 := by omega
          subst hc_eq
          have hv : normAreaSpline T (K ∘ m.succAbove) x = 0 := hvanish_edge 2 _ fun j ↦ by
            rcases hall (m.succAbove j) with h0 | h1 | h2
            · simp [h0]
            · simp [h1]
            · exfalso
              have hmem : j ∈ Finset.univ.filter fun k ↦ (K ∘ m.succAbove) k = S.points 2 :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩
              have := Finset.card_pos.mpr ⟨j, hmem⟩; omega
          simp [hv]
      rw [Finset.sum_congr rfl hm_val, Finset.sum_const, hc, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel hc_ne, one_mul]
    rw [hterm0, hterm1, hterm2]
    have hnum : ((a - 1 : ℕ) : ℝ) + ((b - 1 : ℕ) : ℝ) + ((c - 1 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (a - 1) + (b - 1) + (c - 1) = d + 1)
    have hd1_ne : (((d + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← add_mul, ← add_mul, ← add_div, ← add_div, hnum, div_self hd1_ne, one_mul]

/-- **Boundary cofactor degree vanishing theorem**: if `P ∈ restrictTotalDegree (Fin 2) ℝ d` is
divisible by `(baryCoord T 0)^a`, `(baryCoord T 1)^b`, and `(baryCoord T 2)^c` with
`d < a + b + c`, then `P = 0`. -/
theorem eq_zero_of_baryCoord_pow_dvd (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {d a b c : ℕ} (hlt : d < a + b + c)
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d)
    (h0 : (SimplexSpline.affineToMvPoly (baryCoord T 0)) ^ a ∣ P)
    (h1 : (SimplexSpline.affineToMvPoly (baryCoord T 1)) ^ b ∣ P)
    (h2 : (SimplexSpline.affineToMvPoly (baryCoord T 2)) ^ c ∣ P) :
    P = 0 := by
  let f : Fin 2 → MvPolynomial (Fin 2) ℝ := fun k ↦
    SimplexSpline.affineToMvPoly
      ((EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap.toAffineMap.comp T.coordMap)
  have hfdeg : ∀ k : Fin 2, (f k).totalDegree ≤ 1 := fun k ↦
    SimplexSpline.totalDegree_affineToMvPoly_le _
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval f
  have hφ_eval : ∀ (Q : MvPolynomial (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      SimplexSpline.polyEval2 (φ Q) u = SimplexSpline.polyEval2 Q (T.coordMap u) := fun Q u ↦ by
    rw [SimplexSpline.polyEval2_apply, SimplexSpline.polyEval2_apply]
    have hcomp : (MvPolynomial.eval (fun i ↦ u i)).comp φ.toRingHom =
        MvPolynomial.eval (fun k ↦ T.coordMap u k) := by
      refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun k ↦ ?_)
      dsimp only [φ, f]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        MvPolynomial.eval_X]
      rw [← SimplexSpline.polyEval2_apply]
      exact SimplexSpline.polyEval2_affineToMvPoly _ u
    exact congrArg (fun ψ : MvPolynomial (Fin 2) ℝ →+* ℝ ↦ ψ Q) hcomp
  have hφ_b0 : φ (SimplexSpline.affineToMvPoly (baryCoord T 0)) =
      1 - MvPolynomial.X 0 - MvPolynomial.X 1 := by
    apply SimplexSpline.polyEval2_injective; ext u
    rw [hφ_eval, SimplexSpline.polyEval2_affineToMvPoly, (baryCoord_coordMap T u).1,
      SimplexSpline.polyEval2_apply]
    simp
  have hφ_b1 : φ (SimplexSpline.affineToMvPoly (baryCoord T 1)) = MvPolynomial.X 0 := by
    apply SimplexSpline.polyEval2_injective; ext u
    rw [hφ_eval, SimplexSpline.polyEval2_affineToMvPoly, (baryCoord_coordMap T u).2.1,
      SimplexSpline.polyEval2_apply, MvPolynomial.eval_X]
  have hφ_b2 : φ (SimplexSpline.affineToMvPoly (baryCoord T 2)) = MvPolynomial.X 1 := by
    apply SimplexSpline.polyEval2_injective; ext u
    rw [hφ_eval, SimplexSpline.polyEval2_affineToMvPoly, (baryCoord_coordMap T u).2.2,
      SimplexSpline.polyEval2_apply, MvPolynomial.eval_X]
  set Pt : MvPolynomial (Fin 2) ℝ := φ P
  have hPt_deg : Pt ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d :=
    MvPolynomial.aeval_mem_restrictTotalDegree hfdeg hP
  have hdvd0 : (1 - MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1) ^ a ∣ Pt := by
    obtain ⟨Q₀, hQ₀⟩ := h0; exact ⟨φ Q₀, by rw [← hφ_b0, ← map_pow, ← map_mul, ← hQ₀]⟩
  have hdvd1 : MvPolynomial.X (0 : Fin 2) ^ b ∣ Pt := by
    obtain ⟨Q₁, hQ₁⟩ := h1; exact ⟨φ Q₁, by rw [← hφ_b1, ← map_pow, ← map_mul, ← hQ₁]⟩
  have hdvd2 : MvPolynomial.X (1 : Fin 2) ^ c ∣ Pt := by
    obtain ⟨Q₂, hQ₂⟩ := h2; exact ⟨φ Q₂, by rw [← hφ_b2, ← map_pow, ← map_mul, ← hQ₂]⟩
  have hsupp_b : ∀ m ∈ Pt.support, b ≤ m 0 := fun m hm ↦ by
    obtain ⟨Q₁, hQ₁⟩ := hdvd1
    have hne := MvPolynomial.mem_support_iff.mp hm
    rw [hQ₁, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul'] at hne
    by_contra! hlt_b
    have hnle : ¬ Finsupp.single (0 : Fin 2) b ≤ m := fun hle ↦ by
      have := hle 0; simp at this; omega
    simp [hnle] at hne
  have hsupp_c : ∀ m ∈ Pt.support, c ≤ m 1 := fun m hm ↦ by
    obtain ⟨Q₂, hQ₂⟩ := hdvd2
    have hne := MvPolynomial.mem_support_iff.mp hm
    rw [hQ₂, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul'] at hne
    by_contra! hlt_c
    have hnle : ¬ Finsupp.single (1 : Fin 2) c ≤ m := fun hle ↦ by
      have := hle 1; simp at this; omega
    simp [hnle] at hne
  have hPt_zero : Pt = 0 := by
    by_cases hbc : d < b + c
    · ext m
      change Pt.coeff m = 0
      by_contra hne
      have hm := MvPolynomial.mem_support_iff.mpr hne
      have htot := (MvPolynomial.le_totalDegree hm).trans
        ((MvPolynomial.mem_restrictTotalDegree (Fin 2) d Pt).mp hPt_deg)
      have hsum : m.sum (fun _ e ↦ e) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
      have hb_m := hsupp_b m hm
      have hc_m := hsupp_c m hm
      omega
    · push Not at hbc
      let bc_f : Fin 2 →₀ ℕ := Finsupp.single 0 b + Finsupp.single 1 c
      let H : MvPolynomial (Fin 2) ℝ :=
        ∑ m ∈ Pt.support, MvPolynomial.monomial (m - bc_f) (Pt.coeff m)
      have hPt_fac : Pt = MvPolynomial.X 0 ^ b * MvPolynomial.X 1 ^ c * H := by
        conv_lhs => rw [Pt.as_sum]
        dsimp only [H]
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg (fun d' ↦ MvPolynomial.monomial d' (Pt.coeff m)) ?_
        have hb_m := hsupp_b m hm
        have hc_m := hsupp_c m hm
        ext i; fin_cases i <;> (simp [bc_f]; omega)
      have hH_deg : H.totalDegree ≤ d - (b + c) := by
        rw [← MvPolynomial.mem_restrictTotalDegree (Fin 2) (d - (b + c)) H]
        dsimp only [H]
        refine Submodule.sum_mem _ fun m hm ↦ ?_
        rw [MvPolynomial.mem_restrictTotalDegree]
        refine Finset.sup_le fun d' hd' ↦ ?_
        have hd'_eq : d' = m - bc_f := by
          by_contra hne
          exact (MvPolynomial.mem_support_iff.mp hd')
            (by simp [MvPolynomial.coeff_monomial, Ne.symm hne])
        subst hd'_eq
        have htot := (MvPolynomial.le_totalDegree hm).trans
          ((MvPolynomial.mem_restrictTotalDegree (Fin 2) d Pt).mp hPt_deg)
        have hsum1 : (m - bc_f).sum (fun _ e ↦ e) = (m - bc_f) 0 + (m - bc_f) 1 := by
          rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
        have hsum2 : m.sum (fun _ e ↦ e) = m 0 + m 1 := by
          rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
        have hb_m := hsupp_b m hm
        have hc_m := hsupp_c m hm
        have hm0 : (m - bc_f) 0 = m 0 - b := by simp [bc_f]
        have hm1 : (m - bc_f) 1 = m 1 - c := by simp [bc_f]
        rw [hsum1, hm0, hm1]
        omega
      have hH_zero : H = 0 := by
        refine SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
          (((isOpen_Ioi (a := (0 : ℝ))).preimage
              (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
            ((isOpen_Ioi (a := (0 : ℝ))).preimage (EuclideanSpace.proj (1 : Fin 2)).continuous))
          ⟨toLp 2 ![1, 1], by simp⟩ fun z ⟨hz0, hz1⟩ ↦ ?_
        change (0 : ℝ) < z 0 at hz0; change (0 : ℝ) < z 1 at hz1
        set u : ℝ := z 0 + z 1
        have hu : 0 < u := by positivity
        let t : ℝ := z 0 / u
        have ht0 : 0 < t := div_pos hz0 hu
        have ht1 : 0 < 1 - t := by
          have : 1 - t = z 1 / u := by dsimp [t, u]; field_simp [hu.ne']; ring
          rw [this]; exact div_pos hz1 hu
        let ψ : MvPolynomial (Fin 2) ℝ →+* ℝ[X] := MvPolynomial.eval₂Hom Polynomial.C
          ![Polynomial.C t * Polynomial.X, Polynomial.C (1 - t) * Polynomial.X]
        have hψ_deg : (ψ H).natDegree ≤ H.totalDegree := by
          have hHsum := H.as_sum
          conv_lhs => rw [hHsum, map_sum]
          refine (Polynomial.natDegree_sum_le _ _).trans (Finset.fold_max_le _ |>.mpr ⟨by omega,
            fun m hm ↦ ?_⟩)
          dsimp only [Function.comp_apply, ψ]
          rw [MvPolynomial.eval₂Hom_monomial]
          have hm_le := MvPolynomial.le_totalDegree hm
          have hsum_m : m.sum (fun _ e ↦ e) = m 0 + m 1 := by
            rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
          have hprod : (m.prod fun i e ↦
              (![Polynomial.C t * Polynomial.X, Polynomial.C (1 - t) * Polynomial.X] i) ^ e) =
              Polynomial.C (t ^ (m 0) * (1 - t) ^ (m 1)) * Polynomial.X ^ (m 0 + m 1) := by
            rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_zero, mul_pow, mul_pow, ← map_pow, ← map_pow,
              pow_add, map_mul]
            ring
          rw [hprod, ← mul_assoc, ← Polynomial.C_mul]
          exact Polynomial.natDegree_C_mul_X_pow_le _ _ |>.trans (by omega)
        have hψ_dvd : (1 - Polynomial.X : ℝ[X]) ^ a ∣
            Polynomial.C (t ^ b * (1 - t) ^ c) * Polynomial.X ^ (b + c) * ψ H := by
          obtain ⟨Q₀, hQ₀⟩ := hdvd0
          have hmap := congrArg ψ hQ₀
          rw [hPt_fac, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow] at hmap
          have hl : ψ (1 - MvPolynomial.X 0 - MvPolynomial.X 1) = 1 - Polynomial.X := by
            simp only [ψ, map_sub, map_one, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
              Matrix.cons_val_one]
            ring
          have hx0 : ψ (MvPolynomial.X 0) = Polynomial.C t * Polynomial.X := by simp [ψ]
          have hx1 : ψ (MvPolynomial.X 1) = Polynomial.C (1 - t) * Polynomial.X := by simp [ψ]
          rw [hl, hx0, hx1] at hmap
          refine ⟨ψ Q₀, ?_⟩
          have hrw : (Polynomial.C t * Polynomial.X) ^ b *
              (Polynomial.C (1 - t) * Polynomial.X) ^ c * ψ H =
              Polynomial.C (t ^ b * (1 - t) ^ c) * Polynomial.X ^ (b + c) * ψ H := by
            rw [mul_pow, mul_pow, ← map_pow, ← map_pow, map_mul, pow_add]; ring
          rw [← hrw, hmap]
        have hcop_X : IsCoprime ((1 - Polynomial.X : ℝ[X]) ^ a) (Polynomial.X ^ (b + c)) :=
          (show IsCoprime (1 - Polynomial.X : ℝ[X]) Polynomial.X from ⟨1, 1, by ring⟩).pow
        have htc_ne : t ^ b * (1 - t) ^ c ≠ 0 :=
          mul_ne_zero (pow_ne_zero b ht0.ne') (pow_ne_zero c ht1.ne')
        have hcop_C : IsCoprime ((1 - Polynomial.X : ℝ[X]) ^ a)
            (Polynomial.C (t ^ b * (1 - t) ^ c)) :=
          ⟨0, Polynomial.C (t ^ b * (1 - t) ^ c)⁻¹, by
            rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ htc_ne, map_one]⟩
        have hdvd_H : (1 - Polynomial.X : ℝ[X]) ^ a ∣ ψ H := by
          have h1' : (1 - Polynomial.X : ℝ[X]) ^ a ∣
              Polynomial.X ^ (b + c) * (Polynomial.C (t ^ b * (1 - t) ^ c) * ψ H) := by
            convert hψ_dvd using 1; ring
          exact hcop_C.dvd_of_dvd_mul_left (hcop_X.dvd_of_dvd_mul_left h1')
        have hψH0 : ψ H = 0 := by
          by_contra hne
          have hle := Polynomial.natDegree_le_of_dvd hdvd_H hne
          have hdeg_1X : ((1 - Polynomial.X : ℝ[X]) ^ a).natDegree = a := by
            have h1X : (1 - Polynomial.X : ℝ[X]) = -(Polynomial.X + Polynomial.C (-1)) := by
              simp only [Polynomial.C_neg, Polynomial.C_1]; ring
            rw [h1X, neg_pow, Polynomial.natDegree_mul
                (pow_ne_zero a (by norm_num))
                (pow_ne_zero a (Polynomial.X_add_C_ne_zero (-1))),
              show ((-1 : ℝ[X]) ^ a).natDegree = 0 by
                rw [show (-1 : ℝ[X]) = Polynomial.C (-1) by simp, ← map_pow,
                  Polynomial.natDegree_C],
              zero_add, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
          have := hψ_deg.trans hH_deg
          omega
        have heval : (ψ H).eval u = SimplexSpline.polyEval2 H z := by
          rw [SimplexSpline.polyEval2_apply]
          have hcomp : (Polynomial.evalRingHom u).comp ψ = MvPolynomial.eval (fun i ↦ z i) := by
            refine MvPolynomial.ringHom_ext (fun r ↦ by simp [ψ]) (fun i ↦ ?_)
            fin_cases i
            · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, ψ,
                MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, Fin.zero_eta,
                Fin.isValue]
              exact div_mul_cancel₀ (z 0) hu.ne'
            · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, ψ,
                MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero,
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X,
                Fin.mk_one, Fin.isValue]
              dsimp [t, u]; field_simp [hu.ne']; ring
          exact congrArg (fun ρ : MvPolynomial (Fin 2) ℝ →+* ℝ ↦ ρ H) hcomp
        rw [← heval, hψH0, Polynomial.eval_zero]
      rw [hPt_fac, hH_zero, mul_zero]
  apply SimplexSpline.polyEval2_injective
  ext x
  have hx_inv : T.coordMap (T.coordLinearEquiv.symm (x - T.points 0)) = x := by
    rw [Affine.Simplex.coordMap_eq_add_coordLinear, ← Affine.Simplex.coordLinearEquiv_apply,
      ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  rw [← hx_inv, ← hφ_eval P]
  change SimplexSpline.polyEval2 Pt _ = _
  rw [hPt_zero, map_zero]
  rfl

end SubTriangleBernstein

end Papers.arxiv_2412_06678
