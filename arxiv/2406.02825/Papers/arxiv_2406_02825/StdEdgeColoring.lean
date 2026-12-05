module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Ruijun Wang, Tianhao Wang,
   "Continuous Edge Chromatic Numbers of Abelian Group Actions", arXiv:2406.02825v1,
   https://arxiv.org/abs/2406.02825v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.SubgroupMarkerRegions
public import Papers.arxiv_2406_02825.LowerBound
public import Papers.arxiv_2406_02825.RectColoring

/-!
# Continuous Edge Colorings from Marker Regions on $F(2^{\mathbb{Z}^n})$

This module formalizes Section 4.2 of `arXiv:2406.02825v1` (Gao, Wang, and Wang, 2024) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): the basic and subgroup clopen
marker lemmas (`MarkerPoint`, `MarkerRegion`, `GenMarkerPoint`, `GenMarkerRegion`), a general
shifted-core marker-region coloring builder `shiftedCoreColoringOfRegionMap`, continuous proper
$(2m+1)$- and $(2n+1)$-edge-colorings satisfying the boundary and core conditions on marker
regions (`nonstandard`, `standard`), the exact evaluation $\chi'_c(F(2^{\mathbb{Z}^n})) = 2n + 1$
for $n \ge 1$ (`cor:main`), and a two-dimensional non-vacuity witness.

## Main declarations

- `Papers.arxiv_2406_02825.linIndepLatticeHom`, `Papers.arxiv_2406_02825.stdLatticeHom`,
  `Papers.arxiv_2406_02825.linIndepOrbitPullback`: lattice-to-Schreier orbit embeddings and edge
  coloring pullbacks.
- `Papers.arxiv_2406_02825.satisfiesBoundaryCondition_congr`,
  `Papers.arxiv_2406_02825.satisfiesShiftedCoreCondition_congr`,
  `Papers.arxiv_2406_02825.satisfiesCoreCondition_congr`: congruence of boundary and core
  conditions on edges in or adjacent to a rectangle.
- `Papers.arxiv_2406_02825.rectOfSideLen`: origin-anchored integer rectangle of prescribed
  side lengths.
- `Papers.arxiv_2406_02825.shiftedCoreColoringOfRegionMap`,
  `Papers.arxiv_2406_02825.shiftedCoreColoringOfRegionMap_spec`: general continuous proper
  edge $(2m+1)$-coloring builder from a locally constant marker-region map and shift map.
- `Papers.arxiv_2406_02825.exists_clopen_markerPoint_std`,
  `Papers.arxiv_2406_02825.exists_clopen_markerRegion_std`,
  `Papers.arxiv_2406_02825.exists_clopen_markerPoint_linIndep`,
  `Papers.arxiv_2406_02825.exists_clopen_markerRegion_linIndep`,
  `Papers.arxiv_2406_02825.exists_continuous_rect_coloring_linIndep`,
  `Papers.arxiv_2406_02825.exists_continuous_rect_coloring_std`,
  `Papers.arxiv_2406_02825.contEdgeChromaticNumber_stdSchreierGraph`: Section 4.2 results.
- `Papers.arxiv_2406_02825.stdEdgeColoring_two_dim_witness`: joint non-vacuity witness for
  $n = 2$, $k = 0$.

## Source correspondence

- `main.tex` (Section 4.2, lines 632--738), `arXiv:2406.02825v1`:
  - `\label{MarkerPoint}` (lines 634--640): `exists_clopen_markerPoint_std`.
  - `\label{MarkerRegion}` (lines 643--645): `exists_clopen_markerRegion_std`.
  - `\label{standard}` (lines 651--657): `exists_continuous_rect_coloring_std`.
  - `\label{cor:main}` (line 664): `contEdgeChromaticNumber_stdSchreierGraph`.
  - `\label{GenMarkerPoint}` (lines 718--724): `exists_clopen_markerPoint_linIndep`.
  - `\label{GenMarkerRegion}` (lines 726--728): `exists_clopen_markerRegion_linIndep`.
  - `\label{nonstandard}` (lines 732--738): `exists_continuous_rect_coloring_linIndep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_02825

open Descriptive PaperLib.Descriptive SimpleGraph PaperLib.SimpleGraph Combinatorics.Grid

section LatticeEmbeddingAndCongruence

/-- The finite symmetric standard basis set
`\{\pm e_0, ..., \pm e_{n-1}\} \subseteq \mathbb{Z}^n`. -/
def stdBasisSymmFinset (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ.image (stdBasisVec n)) ∪ (Finset.univ.image fun i : Fin n ↦ -stdBasisVec n i)

lemma stdBasisSymmFinset_def (n : ℕ) :
    stdBasisSymmFinset n =
      (Finset.univ.image (stdBasisVec n)) ∪
        (Finset.univ.image fun i : Fin n ↦ -stdBasisVec n i) := by rfl

@[simp, grind =] lemma mem_stdBasisSymmFinset {n : ℕ} {s : Fin n → ℤ} :
    s ∈ stdBasisSymmFinset n ↔ ∃ i : Fin n, s = stdBasisVec n i ∨ s = -stdBasisVec n i := by
  simp only [stdBasisSymmFinset_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i, Or.inl hi.symm⟩) (fun ⟨i, hi⟩ ↦ ⟨i, Or.inr hi.symm⟩),
    fun ⟨i, hi⟩ ↦ hi.elim (fun h ↦ Or.inl ⟨i, h.symm⟩) (fun h ↦ Or.inr ⟨i, h.symm⟩)⟩

lemma stdBasisSymmFinset_symm (n : ℕ) :
    ∀ s ∈ stdBasisSymmFinset n, -s ∈ stdBasisSymmFinset n := fun s hs ↦ by
  rw [mem_stdBasisSymmFinset] at hs ⊢
  rcases hs with ⟨i, rfl | rfl⟩
  · exact ⟨i, Or.inr rfl⟩
  · exact ⟨i, Or.inl (neg_neg _)⟩

lemma zero_notMem_stdBasisSymmFinset (n : ℕ) : (0 : Fin n → ℤ) ∉ stdBasisSymmFinset n := by
  rw [mem_stdBasisSymmFinset]
  rintro ⟨i, h | h⟩
  · exact stdBasisVec_ne_zero i h.symm
  · exact stdBasisVec_ne_zero i (neg_eq_zero.mp h.symm)

lemma card_stdBasisSymmFinset (n : ℕ) : (stdBasisSymmFinset n).card = 2 * n := by
  rw [stdBasisSymmFinset_def, Finset.card_union_of_disjoint]
  · have hinj₁ : Function.Injective (stdBasisVec n) := stdBasisVec_injective n
    have hinj₂ : Function.Injective (fun i : Fin n ↦ -stdBasisVec n i) :=
      neg_injective.comp (stdBasisVec_injective n)
    rw [Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂,
      Finset.card_fin, two_mul]
  · rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hs₂
    have hi := congr_fun hj i
    by_cases hij : i = j
    · subst hij; simp only [Pi.neg_apply, stdBasisVec_self] at hi; omega
    · simp only [Pi.neg_apply, stdBasisVec_self, stdBasisVec_ne hij, neg_zero] at hi; omega

lemma stdSchreierGraph_eq_schreierGraph_stdBasisSymmFinset (A : Type*) (n : ℕ) :
    stdSchreierGraph A n = schreierGraph (A := A) (stdBasisSymmFinset n : Set (Fin n → ℤ)) := by
  ext x y
  simp only [stdSchreierGraph_adj_iff, schreierGraph_adj_iff, Finset.mem_coe,
    mem_stdBasisSymmFinset]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨fun hxy ↦ ?_, stdBasisVec n i, ⟨i, Or.inl rfl⟩, h⟩
    subst hxy
    rcases h with h1 | h2
    · exact stdBasisVec_ne_zero i (eq_zero_of_freeShift_eq h1)
    · exact stdBasisVec_ne_zero i (neg_eq_zero.mp (eq_zero_of_freeShift_eq h2))
  · rintro ⟨_, s, ⟨i, rfl | rfl⟩, h1 | h2⟩
    · exact ⟨i, Or.inl h1⟩
    · exact ⟨i, Or.inr h2⟩
    · exact ⟨i, Or.inr h1⟩
    · exact ⟨i, Or.inl (by simpa using h2)⟩

lemma stdSchreierGraph_eq_schreierGraph_symmBasis (A : Type*) (n : ℕ) :
    stdSchreierGraph A n =
      schreierGraph (A := A) {s | ∃ i : Fin n, s = stdBasisVec n i ∨ s = -stdBasisVec n i} := by
  rw [stdSchreierGraph_eq_schreierGraph_stdBasisSymmFinset]
  congr 1; ext s; exact mem_stdBasisSymmFinset

lemma linIndepVecHom_stdBasisVec_apply (n : ℕ) (g : Fin n → ℤ) :
    linIndepVecHom (stdBasisVec n) g = g := by
  ext j; rw [linIndepVecHom_apply, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [stdBasisVec_self]
  · intro i _ hij; simp [stdBasisVec_ne hij.symm]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

lemma linIndepVecHom_stdBasisVec_injective (n : ℕ) :
    Function.Injective (linIndepVecHom (stdBasisVec n)) := by
  intro a b hab
  rwa [linIndepVecHom_stdBasisVec_apply, linIndepVecHom_stdBasisVec_apply] at hab

lemma schreierGraph_symmRange_le {A : Type*} {n m : ℕ} {S : Set (Fin n → ℤ)}
    (hSymm : ∀ s ∈ S, -s ∈ S) {e : Fin m → (Fin n → ℤ)} (he_mem : ∀ i : Fin m, e i ∈ S) :
    schreierGraph (A := A) {s | ∃ i : Fin m, s = e i ∨ s = -e i} ≤ schreierGraph (A := A) S := by
  rintro x y ⟨hxy, s, ⟨i, rfl | rfl⟩, h⟩
  · exact ⟨hxy, e i, he_mem i, h⟩
  · exact ⟨hxy, -e i, hSymm (e i) (he_mem i), h⟩

/-- Orbit embedding of `intLatticeGraph m` into the Schreier graph generated by `{\pm e_i}`
at `x`, mapping `g ↦ freeShift (linIndepVecHom e g) x`. -/
def linIndepLatticeHom {A : Type*} {m n : ℕ} (e : Fin m → (Fin n → ℤ))
    (he : Function.Injective (linIndepVecHom e)) (x : addFreePart A (Fin n → ℤ)) :
    intLatticeGraph m →g schreierGraph (A := A) {s | ∃ i : Fin m, s = e i ∨ s = -e i} where
  toFun g := freeShift (linIndepVecHom e g) x
  map_rel' {a b} hab := by
    have hcomp : freeShift (linIndepVecHom e b) x =
        freeShift (linIndepVecHom e (b - a)) (freeShift (linIndepVecHom e a) x) := by
      rw [map_sub, ← freeShift_add, sub_add_cancel]
    rw [hcomp, schreierGraph_linIndep_adj_iff he]
    rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_comm, intL1Dist_def] at hab
    exact hab

lemma linIndepLatticeHom_def {A : Type*} {m n : ℕ} (e : Fin m → (Fin n → ℤ))
    (he : Function.Injective (linIndepVecHom e)) (x : addFreePart A (Fin n → ℤ)) :
    (linIndepLatticeHom e he x : (Fin m → ℤ) → addFreePart A (Fin n → ℤ)) =
      fun g ↦ freeShift (linIndepVecHom e g) x := by rfl

@[simp, grind =] lemma linIndepLatticeHom_apply {A : Type*} {m n : ℕ} (e : Fin m → (Fin n → ℤ))
    (he : Function.Injective (linIndepVecHom e)) (x : addFreePart A (Fin n → ℤ))
    (g : Fin m → ℤ) :
    linIndepLatticeHom e he x g = freeShift (linIndepVecHom e g) x := by rfl

lemma linIndepLatticeHom_injective {A : Type*} {m n : ℕ} (e : Fin m → (Fin n → ℤ))
    (he : Function.Injective (linIndepVecHom e)) (x : addFreePart A (Fin n → ℤ)) :
    Function.Injective (linIndepLatticeHom e he x) := fun _ _ hab ↦
  he (freeShift_eq_iff_eq.mp hab)

/-- Orbit embedding of `intLatticeGraph n` into `stdSchreierGraph A n` at `x`, mapping
`g ↦ freeShift g x`. -/
def stdLatticeHom (A : Type*) (n : ℕ) (x : addFreePart A (Fin n → ℤ)) :
    intLatticeGraph n →g stdSchreierGraph A n where
  toFun g := freeShift g x
  map_rel' {a b} hab := by
    rw [intLatticeGraph_adj_iff_exists_unique_coord] at hab
    obtain ⟨i, hieq, hiabs⟩ := hab
    rw [stdSchreierGraph_adj_iff]
    have hcases : b i - a i = 1 ∨ b i - a i = -1 := by
      rcases le_or_gt 0 (a i - b i) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hiabs; exact Or.inr (by omega)
      · rw [abs_of_neg hneg] at hiabs; exact Or.inl (by omega)
    refine ⟨i, ?_⟩
    rcases hcases with h1 | h1
    · left; rw [← freeShift_add]; congr 1; ext j; by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply, stdBasisVec_self]; omega
      · simp only [Pi.add_apply, stdBasisVec_ne hj, zero_add]; exact hieq j hj
    · right; rw [← freeShift_add]; congr 1; ext j; by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply, Pi.neg_apply, stdBasisVec_self]; omega
      · simp only [Pi.add_apply, Pi.neg_apply, stdBasisVec_ne hj, neg_zero, zero_add]
        exact hieq j hj

lemma stdLatticeHom_def (A : Type*) (n : ℕ) (x : addFreePart A (Fin n → ℤ)) :
    (stdLatticeHom A n x : (Fin n → ℤ) → addFreePart A (Fin n → ℤ)) =
      fun g ↦ freeShift g x := by rfl

@[simp, grind =] lemma stdLatticeHom_apply (A : Type*) (n : ℕ) (x : addFreePart A (Fin n → ℤ))
    (g : Fin n → ℤ) : stdLatticeHom A n x g = freeShift g x := by rfl

lemma stdLatticeHom_injective (A : Type*) (n : ℕ) (x : addFreePart A (Fin n → ℤ)) :
    Function.Injective (stdLatticeHom A n x) := fun _ _ hab ↦ freeShift_eq_iff_eq.mp hab

private lemma edgeLabeling_get_pullback_hom {V V' K : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (C : G'.EdgeLabeling K) (f : G →g G') (u v : V) (h : G.Adj u v) :
    (C.pullback f).get u v h = C.get (f u) (f v) (f.map_rel h) := by
  rw [EdgeLabeling.get_eq, EdgeLabeling.pullback_apply, EdgeLabeling.get_eq]
  congr 1

/-- Pulling back an edge labeling of the Schreier graph generated by `{\pm e_i}` along the
orbit embedding `linIndepLatticeHom e he x`. -/
def linIndepOrbitPullback {A : Type*} {m n : ℕ} (e : Fin m → (Fin n → ℤ))
    (he : Function.Injective (linIndepVecHom e)) {K : Type*}
    (c : (schreierGraph (A := A) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).EdgeLabeling K)
    (x : addFreePart A (Fin n → ℤ)) : (intLatticeGraph m).EdgeLabeling K :=
  c.pullback (linIndepLatticeHom e he x)

lemma linIndepOrbitPullback_def {A : Type*} {m n : ℕ} (e : Fin m → (Fin n → ℤ))
    (he : Function.Injective (linIndepVecHom e)) {K : Type*}
    (c : (schreierGraph (A := A) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).EdgeLabeling K)
    (x : addFreePart A (Fin n → ℤ)) :
    linIndepOrbitPullback e he c x = c.pullback (linIndepLatticeHom e he x) := by rfl

@[simp, grind =] lemma linIndepOrbitPullback_get {A : Type*} {m n : ℕ}
    (e : Fin m → (Fin n → ℤ)) (he : Function.Injective (linIndepVecHom e)) {K : Type*}
    (c : (schreierGraph (A := A) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).EdgeLabeling K)
    (x : addFreePart A (Fin n → ℤ)) (u v : Fin m → ℤ) (h : (intLatticeGraph m).Adj u v) :
    (linIndepOrbitPullback e he c x).get u v h =
      c.get (freeShift (linIndepVecHom e u) x) (freeShift (linIndepVecHom e v) x)
        (by
          have hrel := (linIndepLatticeHom e he x).map_rel h
          rwa [linIndepLatticeHom_apply, linIndepLatticeHom_apply] at hrel) := by
  rw [linIndepOrbitPullback_def, edgeLabeling_get_pullback_hom]
  simp only [linIndepLatticeHom_apply]

private lemma isProperOnRectAndAdj_congr {n : ℕ} {R : GenIntRect n} {K : Type*}
    {c₁ c₂ : (intLatticeGraph n).EdgeLabeling K}
    (hcongr : ∀ u v (h : (intLatticeGraph n).Adj u v),
      InOrAdjRectEdge R u v → c₁.get u v h = c₂.get u v h)
    (hc : IsProperOnRectAndAdj R c₁) : IsProperOnRectAndAdj R c₂ := by
  rw [isProperOnRectAndAdj_iff]
  intro v w₁ w₂ h₁ h₂ hr₁ hr₂ hcol
  rw [← hcongr v w₁ h₁ hr₁, ← hcongr v w₂ h₂ hr₂] at hcol
  exact hc.eq_of_eq h₁ h₂ hr₁ hr₂ hcol

/-- Congruence for `SatisfiesBoundaryCondition` on edges in or adjacent to `R`. -/
theorem satisfiesBoundaryCondition_congr {n : ℕ} {R : GenIntRect n}
    {c₁ c₂ : (intLatticeGraph n).EdgeLabeling (RectColor n)}
    (hcongr : ∀ u v (h : (intLatticeGraph n).Adj u v),
      InOrAdjRectEdge R u v → c₁.get u v h = c₂.get u v h)
    (hc : SatisfiesBoundaryCondition R c₁) : SatisfiesBoundaryCondition R c₂ := by
  refine satisfiesBoundaryCondition_iff.mpr
    ⟨isProperOnRectAndAdj_congr hcongr hc.isProper, fun i u v h hadj hpar ↦ ?_⟩
  rw [← hcongr u v h (InOrAdjRectEdge.of_adj hadj)]
  exact hc.adj_eq h hadj hpar

/-- Congruence for `SatisfiesShiftedCoreCondition` on edges in or adjacent to `R`. -/
theorem satisfiesShiftedCoreCondition_congr {n : ℕ} {R : GenIntRect n} {t : Fin n → ℤ}
    {c₁ c₂ : (intLatticeGraph n).EdgeLabeling (RectColor n)}
    (hcongr : ∀ u v (h : (intLatticeGraph n).Adj u v),
      InOrAdjRectEdge R u v → c₁.get u v h = c₂.get u v h)
    (hc : SatisfiesShiftedCoreCondition R t c₁) : SatisfiesShiftedCoreCondition R t c₂ := by
  refine satisfiesShiftedCoreCondition_iff.mpr
    ⟨isProperOnRectAndAdj_congr hcongr hc.isProper, fun u v h hr hcol ↦ ?_⟩
  rw [← hcongr u v h hr] at hcol
  exact hc.core_mem h hr hcol

/-- Congruence for `SatisfiesCoreCondition` on edges in or adjacent to `R`. -/
theorem satisfiesCoreCondition_congr {n : ℕ} {R : GenIntRect n}
    {c₁ c₂ : (intLatticeGraph n).EdgeLabeling (RectColor n)}
    (hcongr : ∀ u v (h : (intLatticeGraph n).Adj u v),
      InOrAdjRectEdge R u v → c₁.get u v h = c₂.get u v h)
    (hc : SatisfiesCoreCondition R c₁) : SatisfiesCoreCondition R c₂ := by
  rw [satisfiesCoreCondition_iff] at hc ⊢
  exact satisfiesShiftedCoreCondition_congr hcongr hc

/-- The origin-anchored generalized integer rectangle `∏ i, [0, s i]`. -/
def rectOfSideLen {m : ℕ} (s : Fin m → ℕ) : GenIntRect m where
  lower := 0
  upper := fun i ↦ (s i : ℤ)
  le := fun i ↦ Int.natCast_nonneg (s i)

lemma rectOfSideLen_def {m : ℕ} (s : Fin m → ℕ) :
    rectOfSideLen s = ⟨0, fun i ↦ (s i : ℤ), fun i ↦ Int.natCast_nonneg (s i)⟩ := by rfl

@[simp, grind =] lemma rectOfSideLen_lower {m : ℕ} (s : Fin m → ℕ) (i : Fin m) :
    (rectOfSideLen s).lower i = 0 := by rfl

@[simp, grind =] lemma rectOfSideLen_upper {m : ℕ} (s : Fin m → ℕ) (i : Fin m) :
    (rectOfSideLen s).upper i = (s i : ℤ) := by rfl

@[simp, grind =] lemma rectOfSideLen_sideLen {m : ℕ} (s : Fin m → ℕ) (i : Fin m) :
    (rectOfSideLen s).sideLen i = s i := by
  simp only [GenIntRect.sideLen_def, rectOfSideLen_upper, rectOfSideLen_lower, sub_zero,
    Int.toNat_natCast]

lemma rectOfSideLen_isNondegen_iff {m : ℕ} {s : Fin m → ℕ} :
    (rectOfSideLen s).IsNondegen ↔ ∀ i : Fin m, 1 ≤ s i := by
  simp only [GenIntRect.isNondegen_iff_one_le_sideLen, rectOfSideLen_sideLen]

lemma mem_rectOfSideLen_toSet {m : ℕ} {s : Fin m → ℕ} {x : Fin m → ℤ} :
    x ∈ (rectOfSideLen s).toSet ↔ ∀ i : Fin m, 0 ≤ x i ∧ x i ≤ (s i : ℤ) := by
  simp only [GenIntRect.mem_toSet, rectOfSideLen_lower, rectOfSideLen_upper]

lemma translateRect_rectOfSideLen {m : ℕ} (R : GenIntRect m) :
    translateRect R.lower (rectOfSideLen R.sideLen) = R := by
  ext i
  · simp [translateRect_lower]
  · simp only [translateRect_upper, rectOfSideLen_upper, R.natCast_sideLen]; omega

end LatticeEmbeddingAndCongruence

section ShiftedCoreRegionColoring

private lemma intL1Norm_eq_one_iff {m : ℕ} {g : Fin m → ℤ} :
    intL1Norm g = 1 ↔ ∃ i : Fin m, g = stdBasisVec m i ∨ g = -stdBasisVec m i := by
  rw [← intL1Dist_zero_left, ← intLatticeGraph_adj_iff_intL1Dist_eq_one,
    ← mem_intLatticeNeighbors, intLatticeNeighbors_def, Finset.mem_union,
    Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
    · exact ⟨i, Or.inl (by ext j; simp [intAxisPoint_apply, stdBasisVec_apply])⟩
    · exact ⟨i, Or.inr (by ext j; simp [intAxisPoint_apply, stdBasisVec_apply])⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact Or.inl ⟨i, Finset.mem_univ i, by ext j; simp [intAxisPoint_apply, stdBasisVec_apply]⟩
    · exact Or.inr ⟨i, Finset.mem_univ i, by ext j; simp [intAxisPoint_apply, stdBasisVec_apply]⟩

private lemma isLocallyConstant_prodMk {X Y Z : Type*} [TopologicalSpace X]
    {f : X → Y} {g : X → Z} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsLocallyConstant (fun x ↦ (f x, g x)) := by
  rw [IsLocallyConstant.iff_exists_open] at hf hg ⊢
  intro x
  obtain ⟨U, hUo, hxU, hUf⟩ := hf x
  obtain ⟨V, hVo, hxV, hVg⟩ := hg x
  exact ⟨U ∩ V, hUo.inter hVo, ⟨hxU, hxV⟩, fun y hy ↦ Prod.ext (hUf y hy.1) (hVg y hy.2)⟩

private def ValidShiftedCoreParam (k : ℕ) {m : ℕ} (s : Fin m → ℕ) (t : Fin m → ℤ) : Prop :=
  (∀ i, s i = 4 * k + 2) ∧
    ((k = 0 ∧ t = 0) ∨
     (1 ≤ k ∧ (∀ i, -(2 * (k : ℤ) - 2) ≤ t i ∧ t i ≤ 2 * (k : ℤ) - 2) ∧ ∀ i, Even (t i)))

private noncomputable def canonicalRectColoring {m : ℕ} (k : ℕ) (hm : 1 ≤ m)
    (s : Fin m → ℕ) (t : Fin m → ℤ) : (intLatticeGraph m).EdgeLabeling (RectColor m) := by
  classical
  exact if h : ValidShiftedCoreParam k s t then
    if hk : k = 0 then
      (exists_rect_coloring_core hm 0 (rectOfSideLen s) fun i ↦ by
        simpa [hk] using h.1 i).choose
    else
      (exists_rect_coloring_shifted_core hm k (rectOfSideLen s)
        (fun i ↦ by simp [h.1 i]) t
        (h.2.resolve_left (fun h0 ↦ hk h0.1)).2.1
        (h.2.resolve_left (fun h0 ↦ hk h0.1)).2.2).choose
  else if hodd : (∀ i, s i = 4 * k + 2 ∨ s i = 4 * k + 3) ∧ ∃ i, s i = 4 * k + 3 then
    (exists_rect_coloring_boundary_of_odd hm (rectOfSideLen s)
      (rectOfSideLen_isNondegen_iff.mpr fun i ↦ by rcases hodd.1 i with hi | hi <;> omega)
      (i₀ := hodd.2.choose) (by
        rw [rectOfSideLen_sideLen, hodd.2.choose_spec]
        exact ⟨2 * k + 1, by omega⟩)).choose
  else
    EdgeLabeling.mk (fun _ _ _ ↦ interiorColor 0) (fun _ _ _ ↦ rfl)

private lemma canonicalRectColoring_spec {m : ℕ} (k : ℕ) (hm : 1 ≤ m)
    (s : Fin m → ℕ) (t : Fin m → ℤ)
    (hs : ∀ i, s i = 4 * k + 2 ∨ s i = 4 * k + 3)
    (ht : (∀ i, s i = 4 * k + 2) →
      (k = 0 ∧ t = 0) ∨
      (1 ≤ k ∧ (∀ i, -(2 * (k : ℤ) - 2) ≤ t i ∧ t i ≤ 2 * (k : ℤ) - 2) ∧ ∀ i, Even (t i))) :
    SatisfiesBoundaryCondition (rectOfSideLen s) (canonicalRectColoring k hm s t) ∧
    SatisfiesShiftedCoreCondition (rectOfSideLen s) t (canonicalRectColoring k hm s t) := by
  dsimp only [canonicalRectColoring]
  by_cases hval : ValidShiftedCoreParam k s t
  · rw [dite_eq_left hval]
    by_cases hk : k = 0
    · rw [dite_eq_left hk]
      have hspec := (exists_rect_coloring_core hm 0 (rectOfSideLen s) fun i ↦ by
        simpa [hk] using hval.1 i).choose_spec
      have ht0 : t = 0 := (hval.2.resolve_right (fun h1 ↦ by omega)).2
      refine ⟨hspec.1, ?_⟩
      nth_rw 1 [ht0]
      exact satisfiesCoreCondition_iff.mp hspec.2
    · rw [dite_eq_right hk]
      exact (exists_rect_coloring_shifted_core hm k (rectOfSideLen s)
        (fun i ↦ by simp [hval.1 i]) t
        (hval.2.resolve_left (fun h0 ↦ hk h0.1)).2.1
        (hval.2.resolve_left (fun h0 ↦ hk h0.1)).2.2).choose_spec
  · rw [dite_eq_right hval]
    have hodd_ex : ∃ i, s i = 4 * k + 3 := by
      by_contra hnone; push Not at hnone
      have hall : ∀ i, s i = 4 * k + 2 := fun i ↦ (hs i).resolve_right (hnone i)
      exact hval ⟨hall, ht hall⟩
    have hodd : (∀ i, s i = 4 * k + 2 ∨ s i = 4 * k + 3) ∧ ∃ i, s i = 4 * k + 3 :=
      ⟨hs, hodd_ex⟩
    rw [dite_eq_left hodd]
    have hspec := (exists_rect_coloring_boundary_of_odd hm (rectOfSideLen s)
      (rectOfSideLen_isNondegen_iff.mpr fun i ↦ by rcases hodd.1 i with hi | hi <;> omega)
      (i₀ := hodd.2.choose) (by
        rw [rectOfSideLen_sideLen, hodd.2.choose_spec]
        exact ⟨2 * k + 1, by omega⟩)).choose_spec
    refine ⟨hspec.1, satisfiesShiftedCoreCondition_iff.mpr
      ⟨hspec.1.isProper, fun u v h _ hcol ↦ ?_⟩⟩
    rw [EdgeLabeling.get_eq] at hcol
    exact False.elim (isNonCoreColor_iff.mp (hspec.2 ⟨s(u, v), h⟩) hcol)

private lemma edgeDir_exists {m n : ℕ} (e : Fin m → (Fin n → ℤ))
    {x y : addFreePart Bool (Fin n → ℤ)}
    (h : (schreierGraph (A := Bool) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).Adj x y) :
    ∃ δ : Fin m → ℤ, intL1Norm δ = 1 ∧ freeShift (linIndepVecHom e δ) x = y := by
  rcases (schreierGraph_adj_iff.mp h).2 with ⟨s, ⟨i, rfl | rfl⟩, hxy | hxy⟩
  · refine ⟨stdBasisVec m i, ?_, ?_⟩
    · rw [intL1Norm_eq_one_iff]; exact ⟨i, Or.inl rfl⟩
    · rwa [linIndepVecHom_stdBasisVec]
  · refine ⟨-stdBasisVec m i, ?_, ?_⟩
    · rw [intL1Norm_eq_one_iff]; exact ⟨i, Or.inr rfl⟩
    · rwa [map_neg, linIndepVecHom_stdBasisVec]
  · refine ⟨-stdBasisVec m i, ?_, ?_⟩
    · rw [intL1Norm_eq_one_iff]; exact ⟨i, Or.inr rfl⟩
    · rwa [map_neg, linIndepVecHom_stdBasisVec]
  · refine ⟨stdBasisVec m i, ?_, ?_⟩
    · rw [intL1Norm_eq_one_iff]; exact ⟨i, Or.inl rfl⟩
    · rw [neg_neg] at hxy; rwa [linIndepVecHom_stdBasisVec]

private noncomputable def edgeDir {m n : ℕ} (e : Fin m → (Fin n → ℤ))
    {x y : addFreePart Bool (Fin n → ℤ)}
    (h : (schreierGraph (A := Bool) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).Adj x y) :
    Fin m → ℤ :=
  (edgeDir_exists e h).choose

private lemma edgeDir_spec {m n : ℕ} (e : Fin m → (Fin n → ℤ))
    {x y : addFreePart Bool (Fin n → ℤ)}
    (h : (schreierGraph (A := Bool) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).Adj x y) :
    intL1Norm (edgeDir e h) = 1 ∧ freeShift (linIndepVecHom e (edgeDir e h)) x = y :=
  (edgeDir_exists e h).choose_spec

private lemma edgeDir_eq_of {m n : ℕ} (e : Fin m → (Fin n → ℤ))
    (he : Function.Injective (linIndepVecHom e))
    {x y : addFreePart Bool (Fin n → ℤ)}
    (h : (schreierGraph (A := Bool) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).Adj x y)
    {δ : Fin m → ℤ} (hδ : freeShift (linIndepVecHom e δ) x = y) :
    edgeDir e h = δ :=
  he (freeShift_eq_iff_eq.mp ((edgeDir_spec e h).2.trans hδ.symm))

private lemma edgeDir_symm {m n : ℕ} (e : Fin m → (Fin n → ℤ))
    (he : Function.Injective (linIndepVecHom e))
    {x y : addFreePart Bool (Fin n → ℤ)}
    (h : (schreierGraph (A := Bool) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).Adj x y) :
    edgeDir e h.symm = -edgeDir e h := by
  refine edgeDir_eq_of e he h.symm ?_
  have hy : freeShift (linIndepVecHom e (edgeDir e h)) x = y := (edgeDir_spec e h).2
  rw [map_neg]
  exact (congrArg (freeShift (-(linIndepVecHom e (edgeDir e h)))) hy.symm).trans
    (freeShift_neg_add _ x)

private lemma adj_neg_lower_add_of_norm_one {m : ℕ} (u δ : Fin m → ℤ)
    (hδ : intL1Norm δ = 1) : (intLatticeGraph m).Adj u (u + δ) := by
  rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def, sub_add_cancel_left,
    intL1Norm_neg, hδ]

private lemma neg_lower_add_mem_rectOfSideLen_iff {m : ℕ} (R : GenIntRect m) (g : Fin m → ℤ) :
    -R.lower + g ∈ (rectOfSideLen R.sideLen).toSet ↔ g ∈ R.toSet := by
  rw [mem_rectOfSideLen_toSet, GenIntRect.mem_toSet]
  refine forall_congr' fun i ↦ ?_
  have := R.natCast_sideLen i
  simp only [Pi.add_apply, Pi.neg_apply]
  omega

private noncomputable def shiftedCoreRawColor {n m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (e : Fin m → (Fin n → ℤ)) (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect m)
    (tOf : addFreePart Bool (Fin n → ℤ) → (Fin m → ℤ))
    (x y : addFreePart Bool (Fin n → ℤ))
    (h : (schreierGraph (A := Bool) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).Adj x y) :
    RectColor m :=
  (canonicalRectColoring k hm (reg x).sideLen (tOf x)).get
    (-(reg x).lower) (-(reg x).lower + edgeDir e h)
    (adj_neg_lower_add_of_norm_one _ _ (edgeDir_spec e h).1)

private lemma shiftedCoreRawColor_symm {n m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (e : Fin m → (Fin n → ℤ)) (he : Function.Injective (linIndepVecHom e))
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect m)
    (hreg_side : ∀ x i, (reg x).sideLen i = 4 * k + 2 ∨ (reg x).sideLen i = 4 * k + 3)
    (hreg_zero : ∀ x, (0 : Fin m → ℤ) ∈ (reg x).toSet)
    (hreg_shift : ∀ x, ∀ g ∈ (reg x).toSet,
      (reg (freeShift (linIndepVecHom e g) x)).lower = (reg x).lower - g ∧
      (reg (freeShift (linIndepVecHom e g) x)).upper = (reg x).upper - g)
    (tOf : addFreePart Bool (Fin n → ℤ) → (Fin m → ℤ))
    (ht_shift : ∀ x, ∀ g ∈ (reg x).toSet, tOf (freeShift (linIndepVecHom e g) x) = tOf x)
    (ht_spec : ∀ x, (∀ i, (reg x).sideLen i = 4 * k + 2) →
      (k = 0 ∧ tOf x = 0) ∨
      (1 ≤ k ∧ (∀ i, -(2 * (k : ℤ) - 2) ≤ tOf x i ∧ tOf x i ≤ 2 * (k : ℤ) - 2) ∧
        ∀ i, Even (tOf x i)))
    (x y : addFreePart Bool (Fin n → ℤ))
    (h : (schreierGraph (A := Bool) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).Adj x y) :
    shiftedCoreRawColor hm k e reg tOf y x h.symm =
      shiftedCoreRawColor hm k e reg tOf x y h := by
  let δ := edgeDir e h
  have hy_eq : freeShift (linIndepVecHom e δ) x = y := (edgeDir_spec e h).2
  have hdir_symm : edgeDir e h.symm = -δ := edgeDir_symm e he h
  by_cases hδ : δ ∈ (reg x).toSet
  · obtain ⟨hlo, hhi⟩ := hreg_shift x δ hδ
    rw [hy_eq] at hlo hhi
    have hside_eq : (reg y).sideLen = (reg x).sideLen := by
      ext i
      rw [GenIntRect.sideLen_def, GenIntRect.sideLen_def, congr_fun hhi i, congr_fun hlo i]
      simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
    have ht_eq : tOf y = tOf x := by rw [← hy_eq]; exact ht_shift x δ hδ
    have hu_eq : -(reg y).lower = -(reg x).lower + δ := by
      rw [hlo]; ext i; simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply]; omega
    have hv_eq : -(reg y).lower + edgeDir e h.symm = -(reg x).lower := by
      rw [hdir_symm, hu_eq]; ext i; simp only [Pi.add_apply, Pi.neg_apply]; omega
    have h_pair :
        s(-(reg y).lower, -(reg y).lower + edgeDir e h.symm) =
          s(-(reg x).lower, -(reg x).lower + δ) := by
      rw [hv_eq, hu_eq, Sym2.eq_swap]
    dsimp only [shiftedCoreRawColor]
    rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]
    simp only [hside_eq, ht_eq]
    congr 1
    exact Subtype.ext h_pair
  · have hndel : -δ ∉ (reg y).toSet := by
      intro hmem
      have hsh := hreg_shift y (-δ) hmem
      have hx_eq : freeShift (linIndepVecHom e (-δ)) y = x := by
        rw [map_neg, ← hy_eq, freeShift_neg_add]
      rw [hx_eq] at hsh
      apply hδ; intro i
      have h0 := hreg_zero y i
      have hlo := congr_fun hsh.1 i
      have hhi := congr_fun hsh.2 i
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.neg_apply] at h0 hlo hhi ⊢
      omega
    obtain ⟨i, hi_eq⟩ := intL1Norm_eq_one_iff.mp (edgeDir_spec e h).1
    have hpar_x : IsParallelEdge i (-(reg x).lower) (-(reg x).lower + δ) := by
      rw [isParallelEdge_iff]
      rcases hi_eq with hpos | hneg
      · left; change δ = stdBasisVec m i at hpos; rw [hpos]
      · right; change δ = -stdBasisVec m i at hneg
        rw [hneg]; ext j; simp only [Pi.add_apply, Pi.neg_apply]; omega
    have hpar_y : IsParallelEdge i (-(reg y).lower) (-(reg y).lower + edgeDir e h.symm) := by
      rw [isParallelEdge_iff, hdir_symm]
      rcases hi_eq with hpos | hneg
      · right; change δ = stdBasisVec m i at hpos
        rw [hpos]; ext j; simp only [Pi.add_apply, Pi.neg_apply]; omega
      · left; change δ = -stdBasisVec m i at hneg; rw [hneg, neg_neg]
    have hRx_nd : (rectOfSideLen (reg x).sideLen).IsNondegen :=
      rectOfSideLen_isNondegen_iff.mpr fun j ↦ by rcases hreg_side x j with hj | hj <;> omega
    have hRy_nd : (rectOfSideLen (reg y).sideLen).IsNondegen :=
      rectOfSideLen_isNondegen_iff.mpr fun j ↦ by rcases hreg_side y j with hj | hj <;> omega
    have hx_in : -(reg x).lower ∈ (rectOfSideLen (reg x).sideLen).toSet := by
      simpa using (neg_lower_add_mem_rectOfSideLen_iff (reg x) 0).mpr (hreg_zero x)
    have hy_in : -(reg y).lower ∈ (rectOfSideLen (reg y).sideLen).toSet := by
      simpa using (neg_lower_add_mem_rectOfSideLen_iff (reg y) 0).mpr (hreg_zero y)
    have hx_out : -(reg x).lower + δ ∉ (rectOfSideLen (reg x).sideLen).toSet := by
      rwa [neg_lower_add_mem_rectOfSideLen_iff]
    have hy_out : -(reg y).lower + edgeDir e h.symm ∉ (rectOfSideLen (reg y).sideLen).toSet := by
      rw [hdir_symm, neg_lower_add_mem_rectOfSideLen_iff]; exact hndel
    have hadj_x : AdjToRectEdge (rectOfSideLen (reg x).sideLen)
        (-(reg x).lower) (-(reg x).lower + δ) :=
      (adjToRectEdge_iff_of_isNondegen hRx_nd).mpr
        ⟨adj_neg_lower_add_of_norm_one _ _ (edgeDir_spec e h).1, Or.inl ⟨hx_in, hx_out⟩⟩
    have hadj_y : AdjToRectEdge (rectOfSideLen (reg y).sideLen)
        (-(reg y).lower) (-(reg y).lower + edgeDir e h.symm) :=
      (adjToRectEdge_iff_of_isNondegen hRy_nd).mpr
        ⟨adj_neg_lower_add_of_norm_one _ _ (edgeDir_spec e h.symm).1, Or.inl ⟨hy_in, hy_out⟩⟩
    have hbc_x := (canonicalRectColoring_spec k hm (reg x).sideLen (tOf x)
      (hreg_side x) (ht_spec x)).1
    have hbc_y := (canonicalRectColoring_spec k hm (reg y).sideLen (tOf y)
      (hreg_side y) (ht_spec y)).1
    dsimp only [shiftedCoreRawColor]
    rw [hbc_x.adj_eq (adj_neg_lower_add_of_norm_one _ _ (edgeDir_spec e h).1) hadj_x hpar_x,
      hbc_y.adj_eq (adj_neg_lower_add_of_norm_one _ _ (edgeDir_spec e h.symm).1) hadj_y hpar_y]

/-- General continuous proper edge $(2m+1)$-coloring builder from a marker-region map `reg` and
shift map `tOf` on `F(2^{\mathbb{Z}^n})`. -/
noncomputable def shiftedCoreColoringOfRegionMap {n m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (e : Fin m → (Fin n → ℤ)) (he : Function.Injective (linIndepVecHom e))
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect m)
    (hreg_side : ∀ x i, (reg x).sideLen i = 4 * k + 2 ∨ (reg x).sideLen i = 4 * k + 3)
    (hreg_zero : ∀ x, (0 : Fin m → ℤ) ∈ (reg x).toSet)
    (hreg_shift : ∀ x, ∀ g ∈ (reg x).toSet,
      (reg (freeShift (linIndepVecHom e g) x)).lower = (reg x).lower - g ∧
      (reg (freeShift (linIndepVecHom e g) x)).upper = (reg x).upper - g)
    (tOf : addFreePart Bool (Fin n → ℤ) → (Fin m → ℤ))
    (ht_shift : ∀ x, ∀ g ∈ (reg x).toSet, tOf (freeShift (linIndepVecHom e g) x) = tOf x)
    (ht_spec : ∀ x, (∀ i, (reg x).sideLen i = 4 * k + 2) →
      (k = 0 ∧ tOf x = 0) ∨
      (1 ≤ k ∧ (∀ i, -(2 * (k : ℤ) - 2) ≤ tOf x i ∧ tOf x i ≤ 2 * (k : ℤ) - 2) ∧
        ∀ i, Even (tOf x i))) :
    (schreierGraph (A := Bool) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).EdgeLabeling
      (RectColor m) :=
  EdgeLabeling.mk (shiftedCoreRawColor hm k e reg tOf)
    (shiftedCoreRawColor_symm hm k e he reg hreg_side hreg_zero hreg_shift tOf ht_shift ht_spec)

/-- Specification of `shiftedCoreColoringOfRegionMap`: continuous properness, boundary condition,
$t$-shifted core condition on every marker-region orbit pullback, and core containment whenever
`coreSpecialColor m` is used. -/
theorem shiftedCoreColoringOfRegionMap_spec {n m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (e : Fin m → (Fin n → ℤ)) (he : Function.Injective (linIndepVecHom e))
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect m)
    (hreg_lc : IsLocallyConstant reg)
    (hreg_side : ∀ x i, (reg x).sideLen i = 4 * k + 2 ∨ (reg x).sideLen i = 4 * k + 3)
    (hreg_zero : ∀ x, (0 : Fin m → ℤ) ∈ (reg x).toSet)
    (hreg_shift : ∀ x, ∀ g ∈ (reg x).toSet,
      (reg (freeShift (linIndepVecHom e g) x)).lower = (reg x).lower - g ∧
      (reg (freeShift (linIndepVecHom e g) x)).upper = (reg x).upper - g)
    (tOf : addFreePart Bool (Fin n → ℤ) → (Fin m → ℤ))
    (ht_lc : IsLocallyConstant tOf)
    (ht_shift : ∀ x, ∀ g ∈ (reg x).toSet, tOf (freeShift (linIndepVecHom e g) x) = tOf x)
    (ht_spec : ∀ x, (∀ i, (reg x).sideLen i = 4 * k + 2) →
      (k = 0 ∧ tOf x = 0) ∨
      (1 ≤ k ∧ (∀ i, -(2 * (k : ℤ) - 2) ≤ tOf x i ∧ tOf x i ≤ 2 * (k : ℤ) - 2) ∧
        ∀ i, Even (tOf x i))) :
    let c := shiftedCoreColoringOfRegionMap hm k e he reg hreg_side hreg_zero
      hreg_shift tOf ht_shift ht_spec
    IsContinuousProperEdgeColoring (schreierGraph (A := Bool)
      {s | ∃ i : Fin m, s = e i ∨ s = -e i}) c ∧
    (∀ x, SatisfiesBoundaryCondition (reg x) (linIndepOrbitPullback e he c x)) ∧
    (∀ x, SatisfiesShiftedCoreCondition (reg x) (tOf x) (linIndepOrbitPullback e he c x)) ∧
    ∀ x y h, c.get x y h = coreSpecialColor m →
      (0 : Fin m → ℤ) ∈ rectCoreOpt (reg x) (tOf x) := by
  classical
  let c := shiftedCoreColoringOfRegionMap hm k e he reg hreg_side hreg_zero
    hreg_shift tOf ht_shift ht_spec
  let G := schreierGraph (A := Bool) {s | ∃ i : Fin m, s = e i ∨ s = -e i}
  have hc_get : ∀ x y (h : G.Adj x y),
      c.get x y h = shiftedCoreRawColor hm k e reg tOf x y h := fun x y h ↦ by
    dsimp only [c, shiftedCoreColoringOfRegionMap]; rw [EdgeLabeling.get_mk]
  have hc_proper : G.IsProperEdgeColoring c := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    simp only [← EdgeLabeling.get_eq] at hcol
    rw [hc_get v w₁ h₁, hc_get v w₂ h₂] at hcol
    dsimp only [shiftedCoreRawColor] at hcol
    have hRv_nd : (rectOfSideLen (reg v).sideLen).IsNondegen :=
      rectOfSideLen_isNondegen_iff.mpr fun j ↦ by rcases hreg_side v j with hj | hj <;> omega
    have hv_in : -(reg v).lower ∈ (rectOfSideLen (reg v).sideLen).toSet := by
      simpa using (neg_lower_add_mem_rectOfSideLen_iff (reg v) 0).mpr (hreg_zero v)
    have hr₁ : InOrAdjRectEdge (rectOfSideLen (reg v).sideLen)
        (-(reg v).lower) (-(reg v).lower + edgeDir e h₁) :=
      (inOrAdjRectEdge_iff_of_isNondegen hRv_nd).mpr
        ⟨adj_neg_lower_add_of_norm_one _ _ (edgeDir_spec e h₁).1, Or.inl hv_in⟩
    have hr₂ : InOrAdjRectEdge (rectOfSideLen (reg v).sideLen)
        (-(reg v).lower) (-(reg v).lower + edgeDir e h₂) :=
      (inOrAdjRectEdge_iff_of_isNondegen hRv_nd).mpr
        ⟨adj_neg_lower_add_of_norm_one _ _ (edgeDir_spec e h₂).1, Or.inl hv_in⟩
    have hprop := (canonicalRectColoring_spec k hm (reg v).sideLen (tOf v)
      (hreg_side v) (ht_spec v)).1.isProper
    have hpt := hprop.eq_of_eq (adj_neg_lower_add_of_norm_one _ _ (edgeDir_spec e h₁).1)
      (adj_neg_lower_add_of_norm_one _ _ (edgeDir_spec e h₂).1) hr₁ hr₂ hcol
    have hdir : edgeDir e h₁ = edgeDir e h₂ := add_left_cancel hpt
    rw [← (edgeDir_spec e h₁).2, ← (edgeDir_spec e h₂).2, hdir]
  have hc_cont : IsContinuousProperEdgeColoring G c := by
    let S : Finset (Fin n → ℤ) :=
      (Finset.univ.image e) ∪ (Finset.univ.image fun i : Fin m ↦ -e i)
    have hS_coe : (S : Set (Fin n → ℤ)) = {s | ∃ i : Fin m, s = e i ∨ s = -e i} := by
      ext s; simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_union, Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i, Or.inl hi.symm⟩)
        (fun ⟨i, hi⟩ ↦ ⟨i, Or.inr hi.symm⟩),
        fun ⟨i, hi⟩ ↦ hi.elim (fun h ↦ Or.inl ⟨i, h.symm⟩) (fun h ↦ Or.inr ⟨i, h.symm⟩)⟩
    have hSymm : ∀ s ∈ S, -s ∈ S := fun s hs ↦ by
      have hs' : s ∈ (S : Set (Fin n → ℤ)) := hs
      rw [hS_coe] at hs'
      change -s ∈ (S : Set (Fin n → ℤ))
      rw [hS_coe]
      rcases hs' with ⟨i, rfl | rfl⟩
      · exact ⟨i, Or.inr rfl⟩
      · exact ⟨i, Or.inl (neg_neg _)⟩
    have h0 : (0 : Fin n → ℤ) ∉ S := fun h0S ↦ by
      have h0' : (0 : Fin n → ℤ) ∈ (S : Set (Fin n → ℤ)) := h0S
      rw [hS_coe] at h0'
      rcases h0' with ⟨i, hi | hi⟩
      · exact stdBasisVec_ne_zero i
          (he (by rw [linIndepVecHom_stdBasisVec, ← hi, map_zero]))
      · exact neg_ne_zero.mpr (stdBasisVec_ne_zero i)
          (he (by rw [map_neg, linIndepVecHom_stdBasisVec, ← hi, map_zero]))
    have hG_eq : G = schreierGraph (A := Bool) (S : Set (Fin n → ℤ)) := by simp [G, hS_coe]
    let f_to : schreierGraph (A := Bool) (S : Set (Fin n → ℤ)) →g G :=
      SimpleGraph.Hom.ofLE (le_of_eq hG_eq.symm)
    let f_back : G →g schreierGraph (A := Bool) (S : Set (Fin n → ℤ)) :=
      SimpleGraph.Hom.ofLE (le_of_eq hG_eq)
    let c' := c.pullback f_to
    have hc_proper' :
        (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).IsProperEdgeColoring c' := by
      rw [isProperEdgeColoring_iff_forall_adj]
      intro v w₁ w₂ h₁ h₂ hcol
      simp only [← EdgeLabeling.get_eq] at hcol
      rw [edgeLabeling_get_pullback_hom, edgeLabeling_get_pullback_hom] at hcol
      rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq] at hcol
      exact (isProperEdgeColoring_iff_forall_adj.mp hc_proper) v w₁ w₂
        (f_to.map_rel h₁) (f_to.map_rel h₂) hcol
    have hc_cont' :
        IsContinuousProperEdgeColoring (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) c' := by
      rw [schreierGraph_isContinuousProperEdgeColoring_iff S hSymm h0]
      refine ⟨hc_proper', fun s hs ↦ ?_⟩
      have hs' : s ∈ {s | ∃ i : Fin m, s = e i ∨ s = -e i} := by rwa [← hS_coe]
      obtain ⟨δ, hδ_norm, hδ_hom⟩ :
          ∃ δ : Fin m → ℤ, intL1Norm δ = 1 ∧ linIndepVecHom e δ = s := by
        rcases hs' with ⟨i, rfl | rfl⟩
        · exact ⟨stdBasisVec m i, intL1Norm_eq_one_iff.mpr ⟨i, Or.inl rfl⟩,
            linIndepVecHom_stdBasisVec e i⟩
        · exact ⟨-stdBasisVec m i, intL1Norm_eq_one_iff.mpr ⟨i, Or.inr rfl⟩,
            by rw [map_neg, linIndepVecHom_stdBasisVec]⟩
      let F : GenIntRect m × (Fin m → ℤ) → RectColor m := fun p ↦
        (canonicalRectColoring k hm p.1.sideLen p.2).get (-p.1.lower) (-p.1.lower + δ)
          (adj_neg_lower_add_of_norm_one _ _ hδ_norm)
      have hfun_eq : (fun x : addFreePart Bool (Fin n → ℤ) ↦
          c'.get x (freeShift s x) (schreierGraph_adj_iff.mpr
            ⟨fun hx ↦ h0 (by simpa [eq_zero_of_freeShift_eq hx.symm] using hs),
              s, hs, Or.inl rfl⟩)) =
          fun x ↦ F (reg x, tOf x) := by
        ext x
        have hadjS :
            (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).Adj x (freeShift s x) :=
          schreierGraph_adj_iff.mpr
            ⟨fun hx ↦ h0 (by simpa [eq_zero_of_freeShift_eq hx.symm] using hs),
              s, hs, Or.inl rfl⟩
        have hadjG : G.Adj x (freeShift s x) := f_to.map_rel hadjS
        have hdir : edgeDir e hadjG = δ := edgeDir_eq_of e he hadjG (by rw [hδ_hom])
        change c'.get x (freeShift s x) hadjS = F (reg x, tOf x)
        rw [edgeLabeling_get_pullback_hom]
        change c.get x (freeShift s x) hadjG = F (reg x, tOf x)
        rw [hc_get x (freeShift s x) hadjG]
        dsimp only [shiftedCoreRawColor, F]
        simp only [EdgeLabeling.get_eq, hdir]
      rw [hfun_eq]
      exact ((isLocallyConstant_prodMk hreg_lc ht_lc).comp F).continuous
    have hc_pull : IsContinuousProperEdgeColoring G (c'.pullback f_back) :=
      hc_cont'.pullback_of_injective f_back continuous_id Function.injective_id
    have hc_eq : c'.pullback f_back = c := by
      apply EdgeLabeling.ext_get
      intro x y h
      rw [edgeLabeling_get_pullback_hom, edgeLabeling_get_pullback_hom]
      rfl
    exact hc_eq ▸ hc_pull
  have hc_pullback : ∀ x,
      SatisfiesBoundaryCondition (reg x) (linIndepOrbitPullback e he c x) ∧
      SatisfiesShiftedCoreCondition (reg x) (tOf x) (linIndepOrbitPullback e he c x) := by
    intro x
    let R := reg x
    let t := tOf x
    let c₀ := canonicalRectColoring k hm R.sideLen t
    have hc₀ := canonicalRectColoring_spec k hm R.sideLen t (hreg_side x) (ht_spec x)
    let c₀' : (intLatticeGraph m).EdgeLabeling (RectColor m) :=
      c₀.pullback (intLatticeTranslateIso R.lower).symm.toHom
    have hbc' : SatisfiesBoundaryCondition R c₀' := by
      simpa only [translateRect_rectOfSideLen] using
        satisfiesBoundaryCondition_translate R.lower hc₀.1
    have hsc' : SatisfiesShiftedCoreCondition R t c₀' := by
      simpa only [translateRect_rectOfSideLen] using
        satisfiesShiftedCoreCondition_translate R.lower hc₀.2
    have hcongr_mem : ∀ w w' (hw : (intLatticeGraph m).Adj w w'), w ∈ R.toSet →
        (linIndepOrbitPullback e he c x).get w w' hw = c₀'.get w w' hw := by
      intro w w' hw hwR
      let y := freeShift (linIndepVecHom e w) x
      let z := freeShift (linIndepVecHom e w') x
      have hadj : G.Adj y z := (linIndepLatticeHom e he x).map_rel hw
      rw [linIndepOrbitPullback_get, hc_get y z hadj]
      obtain ⟨hlo, hhi⟩ := hreg_shift x w hwR
      have hside_eq : (reg y).sideLen = R.sideLen := by
        ext i
        rw [GenIntRect.sideLen_def, GenIntRect.sideLen_def, congr_fun hhi i, congr_fun hlo i]
        simp only [Pi.sub_apply, sub_sub_sub_cancel_right]; rfl
      have ht_eq : tOf y = t := ht_shift x w hwR
      have hdir : edgeDir e hadj = w' - w := by
        refine edgeDir_eq_of e he hadj ?_
        rw [map_sub, ← freeShift_add, sub_add_cancel]
      have hu_eq : -(reg y).lower = (intLatticeTranslateIso R.lower).symm w := by
        rw [hlo, intLatticeTranslateIso_symm_apply]; ext i; simp only [Pi.neg_apply, Pi.sub_apply]
        change -(R.lower i - w i) = w i - R.lower i; omega
      have hv_eq :
          -(reg y).lower + edgeDir e hadj = (intLatticeTranslateIso R.lower).symm w' := by
        rw [hdir, hu_eq, intLatticeTranslateIso_symm_apply, intLatticeTranslateIso_symm_apply]
        ext i; simp only [Pi.add_apply, Pi.sub_apply]; omega
      have h_pair :
          s(-(reg y).lower, -(reg y).lower + edgeDir e hadj) =
            s((intLatticeTranslateIso R.lower).symm w,
              (intLatticeTranslateIso R.lower).symm w') := by
        rw [hv_eq, hu_eq]
      dsimp only [shiftedCoreRawColor, c₀']
      rw [edgeLabeling_get_pullback_hom, EdgeLabeling.get_eq, EdgeLabeling.get_eq]
      simp only [hside_eq, ht_eq]
      congr 1
      exact Subtype.ext h_pair
    have hcongr : ∀ u v (h : (intLatticeGraph m).Adj u v), InOrAdjRectEdge R u v →
        c₀'.get u v h = (linIndepOrbitPullback e he c x).get u v h := by
      intro u v h hr
      rcases hr.mem_left_or_right with hu | hv
      · exact (hcongr_mem u v h hu).symm
      · rw [EdgeLabeling.get_comm (C := c₀'), EdgeLabeling.get_comm
          (C := linIndepOrbitPullback e he c x)]
        exact (hcongr_mem v u h.symm hv).symm
    exact ⟨satisfiesBoundaryCondition_congr hcongr hbc',
      satisfiesShiftedCoreCondition_congr hcongr hsc'⟩
  refine ⟨hc_cont, fun x ↦ (hc_pullback x).1, fun x ↦ (hc_pullback x).2, fun x y h hcol ↦ ?_⟩
  let δ := edgeDir e h
  have h0δ : (intLatticeGraph m).Adj 0 δ := by
    rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_zero_left]
    exact (edgeDir_spec e h).1
  have hRx_nd : (reg x).IsNondegen :=
    GenIntRect.isNondegen_iff_one_le_sideLen.mpr fun j ↦ by
      rcases hreg_side x j with hj | hj <;> omega
  have hr : InOrAdjRectEdge (reg x) 0 δ :=
    (inOrAdjRectEdge_iff_of_isNondegen hRx_nd).mpr ⟨h0δ, Or.inl (hreg_zero x)⟩
  have hpull_col : (linIndepOrbitPullback e he c x).get 0 δ h0δ = coreSpecialColor m := by
    rw [linIndepOrbitPullback_get, EdgeLabeling.get_eq]
    have h0' : freeShift (linIndepVecHom e (0 : Fin m → ℤ)) x = x := by
      rw [map_zero, freeShift_zero]
    have hδ' : freeShift (linIndepVecHom e δ) x = y := (edgeDir_spec e h).2
    have h_pair :
        s(freeShift (linIndepVecHom e (0 : Fin m → ℤ)) x,
          freeShift (linIndepVecHom e δ) x) = s(x, y) := by
      rw [h0', hδ']
    rw [← hcol, EdgeLabeling.get_eq]
    congr 1
    exact Subtype.ext h_pair
  exact ((hc_pullback x).2.core_mem h0δ hr hpull_col).1

end ShiftedCoreRegionColoring

section MarkerAndColoringTheorems

/-- Basic clopen marker lemma: for any `d ≥ 1`, there exists a clopen
set `M ⊆ F(2^(ℤ^n))` with pairwise path distance `> d` and covering radius `≤ d`. -/
theorem exists_clopen_markerPoint_std (n d : ℕ) (hd : 1 ≤ d) :
    ∃ M : Set (addFreePart Bool (Fin n → ℤ)), IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → (d : ℕ∞) < (stdSchreierGraph Bool n).edist x y) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), ∃ y ∈ M, (stdSchreierGraph Bool n).edist x y ≤ d) :=
  exists_clopen_pathMarker_std n d hd

/-- Marker regions lemma: for `d ≥ 1`, there exists a relatively clopen
subequivalence relation `E` on `F(2^(ℤ^n))` whose classes are `n`-dimensional rectangles with side
lengths in `{d, d + 1}`. -/
theorem exists_clopen_markerRegion_std (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ E : addFreePart Bool (Fin n → ℤ) → addFreePart Bool (Fin n → ℤ) → Prop,
      Equivalence E ∧
      IsClosed {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) | E p.1 p.2} ∧
      IsClopen {p : addFreePart Bool (Fin n → ℤ) × (Fin n → ℤ) | E p.1 (freeShift p.2 p.1)} ∧
      (∀ h : Fin n → ℤ, IsClopen {x : addFreePart Bool (Fin n → ℤ) | E x (freeShift h x)}) ∧
      (∀ x y : addFreePart Bool (Fin n → ℤ), E x y → ∃ g : Fin n → ℤ, freeShift g x = y) ∧
      ∀ x : addFreePart Bool (Fin n → ℤ),
        ∃ R : GenIntRect n,
          R.IsNondegen ∧
          (∀ i : Fin n, R.sideLen i = d ∨ R.sideLen i = d + 1) ∧
          (0 : Fin n → ℤ) ∈ R.toSet ∧
          ∀ g : Fin n → ℤ, E x (freeShift g x) ↔ g ∈ R.toSet := by
  obtain ⟨E, hequiv, hclosed, hprod, hslice, horb, hrect⟩ :=
    exists_clopen_subgroup_rect_equivalence_sideLen (AddMonoidHom.id (Fin n → ℤ))
      Function.injective_id d
  refine ⟨E, hequiv, hclosed, hprod, hslice, horb, fun x ↦ ?_⟩
  obtain ⟨R, hside, hzero, hiff⟩ := hrect x
  have hnd : R.IsNondegen :=
    GenIntRect.isNondegen_iff_one_le_sideLen.mpr fun i ↦ by rcases hside i with h | h <;> omega
  exact ⟨R, hnd, hside, hzero, hiff⟩

/-- Linearly independent clopen marker lemma: for any finite symmetric
0-free linearly independent set `S ⊆ ℤ^n` and `d ≥ 1`, there exists a clopen path-distance
`d`-marker in `schreierGraph (S : Set (Fin n → ℤ))`. -/
theorem exists_clopen_markerPoint_linIndep {n d : ℕ} (hd : 1 ≤ d)
    {S : Finset (Fin n → ℤ)} (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hInd : AddSubgroup.IsLinIndepSymm (S : Set (Fin n → ℤ))) :
    ∃ M : Set (addFreePart Bool (Fin n → ℤ)), IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y →
        (d : ℕ∞) < (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).edist x y) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ),
        ∃ y ∈ M, (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).edist x y ≤ d) :=
  exists_clopen_pathMarker_of_linIndep hd hSymm h0 hInd

/-- Linearly independent marker regions lemma: for any finite
symmetric 0-free linearly independent set `S ⊆ ℤ^n` of cardinality `2 * m` and `d ≥ 1`, there
exists a relatively clopen subequivalence relation `E` of the `⟨S⟩`-orbit relation whose classes
are `m`-dimensional rectangles with side lengths in `{d, d + 1}`. -/
theorem exists_clopen_markerRegion_linIndep {n m : ℕ} {S : Finset (Fin n → ℤ)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hLin : AddSubgroup.IsLinIndepSymm (S : Set (Fin n → ℤ)))
    (hcard : S.card = 2 * m) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (e : Fin m → (Fin n → ℤ))
      (E : addFreePart Bool (Fin n → ℤ) → addFreePart Bool (Fin n → ℤ) → Prop),
      Function.Injective e ∧
      (∀ i : Fin m, e i ∈ S) ∧
      (∀ s : Fin n → ℤ, s ∈ S ↔ ∃ i : Fin m, s = e i ∨ s = -e i) ∧
      Function.Injective (linIndepVecHom e) ∧
      (AddSubgroup.closure (S : Set (Fin n → ℤ)) : Set (Fin n → ℤ)) =
        Set.range (linIndepVecHom e) ∧
      Equivalence E ∧
      IsClosed {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) | E p.1 p.2} ∧
      IsClopen {p : addFreePart Bool (Fin n → ℤ) × (Fin n → ℤ) | E p.1 (freeShift p.2 p.1)} ∧
      (∀ h : Fin n → ℤ, IsClopen {x : addFreePart Bool (Fin n → ℤ) | E x (freeShift h x)}) ∧
      (∀ x y : addFreePart Bool (Fin n → ℤ),
        E x y → ∃ g : Fin m → ℤ, freeShift (linIndepVecHom e g) x = y) ∧
      ∀ x : addFreePart Bool (Fin n → ℤ),
        ∃ R : GenIntRect m,
          R.IsNondegen ∧
          (∀ i : Fin m, R.sideLen i = d ∨ R.sideLen i = d + 1) ∧
          (0 : Fin m → ℤ) ∈ R.toSet ∧
          ∀ g : Fin m → ℤ, E x (freeShift (linIndepVecHom e g) x) ↔ g ∈ R.toSet := by
  obtain ⟨e, he_inj, he_mem, hS_iff, he, hrange, reg, _, hside, hzero, _, hequiv, hclosed,
    hslice⟩ := exists_clopen_linIndep_rect_region_map hSymm h0 hLin hcard d
  let E : addFreePart Bool (Fin n → ℤ) → addFreePart Bool (Fin n → ℤ) → Prop :=
    fun x y ↦ ∃ g ∈ (reg x).toSet, freeShift (linIndepVecHom e g) x = y
  refine ⟨e, E, he_inj, he_mem, hS_iff, he, hrange, hequiv, hclosed,
    isClopen_prod_discrete_of_slice_clopen hslice, hslice,
    fun x y ⟨g, _, hxy⟩ ↦ ⟨g, hxy⟩, fun x ↦ ?_⟩
  have hnd : (reg x).IsNondegen :=
    GenIntRect.isNondegen_iff_one_le_sideLen.mpr fun i ↦ by rcases hside x i with h | h <;> omega
  exact ⟨reg x, hnd, hside x, hzero x, fun g ↦
    ⟨fun ⟨g', hg', hfg⟩ ↦ (he (freeShift_eq_iff_eq.mp hfg)) ▸ hg', fun hg ↦ ⟨g, hg, rfl⟩⟩⟩

/-- Linearly independent marker-region edge coloring: for any finite
symmetric 0-free linearly independent set `S ⊆ ℤ^n` of cardinality `2 * m` and `d = 4 * k + 2`,
there exist a relatively clopen marker-region subequivalence relation `E` and a continuous proper
edge `(2m+1)`-coloring of `schreierGraph S` satisfying the boundary and core conditions on each
marker region. -/
theorem exists_continuous_rect_coloring_linIndep {n m : ℕ} {S : Finset (Fin n → ℤ)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hLin : AddSubgroup.IsLinIndepSymm (S : Set (Fin n → ℤ)))
    (hcard : S.card = 2 * m) (k : ℕ) :
    ∃ (e : Fin m → (Fin n → ℤ))
      (E : addFreePart Bool (Fin n → ℤ) → addFreePart Bool (Fin n → ℤ) → Prop)
      (c : (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).EdgeLabeling (RectColor m))
      (he_mem : ∀ i : Fin m, e i ∈ S)
      (he : Function.Injective (linIndepVecHom e)),
      Function.Injective e ∧
      (∀ s : Fin n → ℤ, s ∈ S ↔ ∃ i : Fin m, s = e i ∨ s = -e i) ∧
      (AddSubgroup.closure (S : Set (Fin n → ℤ)) : Set (Fin n → ℤ)) =
        Set.range (linIndepVecHom e) ∧
      Equivalence E ∧
      IsClosed {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) | E p.1 p.2} ∧
      IsClopen {p : addFreePart Bool (Fin n → ℤ) × (Fin n → ℤ) | E p.1 (freeShift p.2 p.1)} ∧
      (∀ h : Fin n → ℤ, IsClopen {x : addFreePart Bool (Fin n → ℤ) | E x (freeShift h x)}) ∧
      (∀ x y : addFreePart Bool (Fin n → ℤ),
        E x y → ∃ g : Fin m → ℤ, freeShift (linIndepVecHom e g) x = y) ∧
      IsContinuousProperEdgeColoring (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) c ∧
      ∀ x : addFreePart Bool (Fin n → ℤ),
        ∃ R : GenIntRect m,
          R.IsNondegen ∧
          (∀ i : Fin m, R.sideLen i = 4 * k + 2 ∨ R.sideLen i = 4 * k + 3) ∧
          (0 : Fin m → ℤ) ∈ R.toSet ∧
          (∀ g : Fin m → ℤ, E x (freeShift (linIndepVecHom e g) x) ↔ g ∈ R.toSet) ∧
          SatisfiesBoundaryCondition R
            (linIndepOrbitPullback e he
              (c.pullback (SimpleGraph.Hom.ofLE (schreierGraph_symmRange_le hSymm he_mem))) x) ∧
          SatisfiesCoreCondition R
            (linIndepOrbitPullback e he
              (c.pullback (SimpleGraph.Hom.ofLE (schreierGraph_symmRange_le hSymm he_mem)))
              x) := by
  obtain ⟨e, he_inj, he_mem, hS_iff, he, hrange, reg, hreg_lc, hside, hzero, hshift, hequiv,
    hclosed, hslice⟩ := exists_clopen_linIndep_rect_region_map hSymm h0 hLin hcard (4 * k + 2)
  let E : addFreePart Bool (Fin n → ℤ) → addFreePart Bool (Fin n → ℤ) → Prop :=
    fun x y ↦ ∃ g ∈ (reg x).toSet, freeShift (linIndepVecHom e g) x = y
  have hprod := isClopen_prod_discrete_of_slice_clopen hslice
  have horb : ∀ x y, E x y → ∃ g : Fin m → ℤ, freeShift (linIndepVecHom e g) x = y :=
    fun _ _ ⟨g, _, hxy⟩ ↦ ⟨g, hxy⟩
  have hrect_base : ∀ x, (reg x).IsNondegen ∧
      (∀ i : Fin m, (reg x).sideLen i = 4 * k + 2 ∨ (reg x).sideLen i = 4 * k + 3) ∧
      (0 : Fin m → ℤ) ∈ (reg x).toSet ∧
      (∀ g : Fin m → ℤ, E x (freeShift (linIndepVecHom e g) x) ↔ g ∈ (reg x).toSet) := fun x ↦
    ⟨GenIntRect.isNondegen_iff_one_le_sideLen.mpr fun i ↦ by
      rcases hside x i with h | h <;> omega,
     hside x, hzero x, fun g ↦
      ⟨fun ⟨g', hg', hfg⟩ ↦ (he (freeShift_eq_iff_eq.mp hfg)) ▸ hg',
       fun hg ↦ ⟨g, hg, rfl⟩⟩⟩
  cases m with
  | zero =>
    let c : (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).EdgeLabeling (RectColor 0) :=
      fun _ ↦ interiorColor 0
    have hS_emp : S = ∅ := Finset.card_eq_zero.mp hcard
    have hG_bot : schreierGraph (A := Bool) (S : Set (Fin n → ℤ)) = ⊥ := by
      ext x y; simp [schreierGraph_adj_iff, hS_emp]
    have hc_cont :
        IsContinuousProperEdgeColoring (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) c := by
      refine ⟨isProperEdgeColoring_iff_forall_adj.mpr fun v w₁ w₂ h₁ _ _ ↦ ?_, ?_⟩
      · exfalso; rw [hG_bot] at h₁; simp at h₁
      · have hempty : IsEmpty {p : addFreePart Bool (Fin n → ℤ) ×
            addFreePart Bool (Fin n → ℤ) //
            (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).Adj p.1 p.2} :=
          ⟨fun ⟨⟨x, y⟩, hxy⟩ ↦ by rw [hG_bot] at hxy; simp at hxy⟩
        exact continuous_of_discreteTopology
    refine ⟨e, E, c, he_mem, he, he_inj, hS_iff, hrange, hequiv, hclosed, hprod, hslice, horb,
      hc_cont, fun x ↦ ?_⟩
    obtain ⟨hnd, hs, hz, hiff⟩ := hrect_base x
    refine ⟨reg x, hnd, hs, hz, hiff,
      satisfiesBoundaryCondition_iff.mpr ⟨isProperOnRectAndAdj_iff.mpr fun _ _ _ h₁ _ _ _ _ ↦ by
        simp [intLatticeGraph_adj] at h₁, fun i ↦ Fin.elim0 i⟩,
      satisfiesCoreCondition_iff.mpr (satisfiesShiftedCoreCondition_iff.mpr
        ⟨isProperOnRectAndAdj_iff.mpr fun _ _ _ h₁ _ _ _ _ ↦ by
          simp [intLatticeGraph_adj] at h₁, fun _ _ h₁ _ _ ↦ by
          simp [intLatticeGraph_adj] at h₁⟩)⟩
  | succ m' =>
    have hle_symm : schreierGraph (A := Bool) (S : Set (Fin n → ℤ)) ≤
        schreierGraph (A := Bool) {s | ∃ i : Fin (m' + 1), s = e i ∨ s = -e i} := by
      intro x y ⟨hxy, s, hs, h⟩; exact ⟨hxy, s, (hS_iff s).mp hs, h⟩
    let c₀ := shiftedCoreColoringOfRegionMap (Nat.succ_pos m') k e he reg hside hzero
      hshift (fun _ ↦ 0) (fun _ _ _ ↦ rfl)
      (fun _ _ ↦ by
        cases k with
        | zero => exact Or.inl ⟨rfl, rfl⟩
        | succ k' =>
          refine Or.inr ⟨Nat.succ_pos k', fun _ ↦ ?_, fun _ ↦ Even.zero⟩
          simp only [Pi.zero_apply]; constructor <;> omega)
    have hspec := shiftedCoreColoringOfRegionMap_spec (Nat.succ_pos m') k e he reg hreg_lc hside
      hzero hshift (fun _ ↦ 0) (IsLocallyConstant.const 0) (fun _ _ _ ↦ rfl)
      (fun _ _ ↦ by
        cases k with
        | zero => exact Or.inl ⟨rfl, rfl⟩
        | succ k' =>
          refine Or.inr ⟨Nat.succ_pos k', fun _ ↦ ?_, fun _ ↦ Even.zero⟩
          simp only [Pi.zero_apply]; constructor <;> omega)
    let c : (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).EdgeLabeling
        (RectColor (m' + 1)) :=
      c₀.pullback (SimpleGraph.Hom.ofLE hle_symm)
    have hc_cont :
        IsContinuousProperEdgeColoring (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) c :=
      hspec.1.pullback_of_injective (SimpleGraph.Hom.ofLE hle_symm) continuous_id
        Function.injective_id
    refine ⟨e, E, c, he_mem, he, he_inj, hS_iff, hrange, hequiv, hclosed, hprod, hslice, horb,
      hc_cont, fun x ↦ ?_⟩
    obtain ⟨hnd, hs, hz, hiff⟩ := hrect_base x
    have hcongr : ∀ u v (h : (intLatticeGraph (m' + 1)).Adj u v), InOrAdjRectEdge (reg x) u v →
        (linIndepOrbitPullback e he c₀ x).get u v h =
        (linIndepOrbitPullback e he
          (c.pullback (SimpleGraph.Hom.ofLE (schreierGraph_symmRange_le hSymm he_mem))) x).get
          u v h := fun u v h _ ↦ by
      rw [linIndepOrbitPullback_get, linIndepOrbitPullback_get, edgeLabeling_get_pullback_hom,
        edgeLabeling_get_pullback_hom]
      rfl
    exact ⟨reg x, hnd, hs, hz, hiff,
      satisfiesBoundaryCondition_congr hcongr (hspec.2.1 x),
      satisfiesCoreCondition_congr hcongr (satisfiesCoreCondition_iff.mpr (hspec.2.2.1 x))⟩

/-- Standard marker-region edge coloring: for any `n, k : ℕ` and
`d = 4 * k + 2`, there exist a relatively clopen marker-region subequivalence relation `E` on
`F(2^(ℤ^n))` and a continuous proper edge `(2n+1)`-coloring of `stdSchreierGraph Bool n`
satisfying the boundary and core conditions on each marker region. -/
theorem exists_continuous_rect_coloring_std (n k : ℕ) :
    ∃ (E : addFreePart Bool (Fin n → ℤ) → addFreePart Bool (Fin n → ℤ) → Prop)
      (c : (stdSchreierGraph Bool n).EdgeLabeling (RectColor n)),
      Equivalence E ∧
      IsClosed {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) | E p.1 p.2} ∧
      IsClopen {p : addFreePart Bool (Fin n → ℤ) × (Fin n → ℤ) | E p.1 (freeShift p.2 p.1)} ∧
      (∀ h : Fin n → ℤ, IsClopen {x : addFreePart Bool (Fin n → ℤ) | E x (freeShift h x)}) ∧
      (∀ x y : addFreePart Bool (Fin n → ℤ), E x y → ∃ g : Fin n → ℤ, freeShift g x = y) ∧
      IsContinuousProperEdgeColoring (stdSchreierGraph Bool n) c ∧
      ∀ x : addFreePart Bool (Fin n → ℤ),
        ∃ R : GenIntRect n,
          R.IsNondegen ∧
          (∀ i : Fin n, R.sideLen i = 4 * k + 2 ∨ R.sideLen i = 4 * k + 3) ∧
          (0 : Fin n → ℤ) ∈ R.toSet ∧
          (∀ g : Fin n → ℤ, E x (freeShift g x) ↔ g ∈ R.toSet) ∧
          SatisfiesBoundaryCondition R (c.pullback (stdLatticeHom Bool n x)) ∧
          SatisfiesCoreCondition R (c.pullback (stdLatticeHom Bool n x)) := by
  let e := stdBasisVec n
  have he : Function.Injective (linIndepVecHom e) := linIndepVecHom_stdBasisVec_injective n
  obtain ⟨reg, hreg_lc, hside, hzero, hshift, hequiv, hclosed, hslice⟩ :=
    exists_clopen_subgroup_rect_region_map_sideLen (linIndepVecHom e) he (4 * k + 2)
  let E : addFreePart Bool (Fin n → ℤ) → addFreePart Bool (Fin n → ℤ) → Prop :=
    fun x y ↦ ∃ g ∈ (reg x).toSet, freeShift (linIndepVecHom e g) x = y
  have hprod := isClopen_prod_discrete_of_slice_clopen hslice
  have horb : ∀ x y, E x y → ∃ g : Fin n → ℤ, freeShift g x = y := fun x y ⟨g, _, hxy⟩ ↦
    ⟨g, by rwa [linIndepVecHom_stdBasisVec_apply] at hxy⟩
  have hrect_base : ∀ x, (reg x).IsNondegen ∧
      (∀ i : Fin n, (reg x).sideLen i = 4 * k + 2 ∨ (reg x).sideLen i = 4 * k + 3) ∧
      (0 : Fin n → ℤ) ∈ (reg x).toSet ∧
      (∀ g : Fin n → ℤ, E x (freeShift g x) ↔ g ∈ (reg x).toSet) := fun x ↦
    ⟨GenIntRect.isNondegen_iff_one_le_sideLen.mpr fun i ↦ by
      rcases hside x i with h | h <;> omega,
     hside x, hzero x, fun g ↦
      ⟨fun ⟨g', hg', hfg⟩ ↦ by
        rw [linIndepVecHom_stdBasisVec_apply] at hfg
        exact (freeShift_eq_iff_eq.mp hfg) ▸ hg',
       fun hg ↦ ⟨g, hg, by rw [linIndepVecHom_stdBasisVec_apply]⟩⟩⟩
  cases n with
  | zero =>
    let c : (stdSchreierGraph Bool 0).EdgeLabeling (RectColor 0) := fun _ ↦ interiorColor 0
    have hG_bot : stdSchreierGraph Bool 0 = ⊥ := by
      ext x y; simp only [stdSchreierGraph_adj_iff, SimpleGraph.bot_adj, iff_false]
      rintro ⟨i, _⟩; exact Fin.elim0 i
    have hc_cont : IsContinuousProperEdgeColoring (stdSchreierGraph Bool 0) c := by
      refine ⟨isProperEdgeColoring_iff_forall_adj.mpr fun v w₁ w₂ h₁ _ _ ↦ ?_, ?_⟩
      · exfalso; rw [hG_bot] at h₁; simp at h₁
      · have hempty : IsEmpty {p : addFreePart Bool (Fin 0 → ℤ) ×
            addFreePart Bool (Fin 0 → ℤ) // (stdSchreierGraph Bool 0).Adj p.1 p.2} :=
          ⟨fun ⟨⟨x, y⟩, hxy⟩ ↦ by rw [hG_bot] at hxy; simp at hxy⟩
        exact continuous_of_discreteTopology
    refine ⟨E, c, hequiv, hclosed, hprod, hslice, horb, hc_cont, fun x ↦ ?_⟩
    obtain ⟨hnd, hs, hz, hiff⟩ := hrect_base x
    refine ⟨reg x, hnd, hs, hz, hiff,
      satisfiesBoundaryCondition_iff.mpr ⟨isProperOnRectAndAdj_iff.mpr fun _ _ _ h₁ _ _ _ _ ↦ by
        simp [intLatticeGraph_adj] at h₁, fun i ↦ Fin.elim0 i⟩,
      satisfiesCoreCondition_iff.mpr (satisfiesShiftedCoreCondition_iff.mpr
        ⟨isProperOnRectAndAdj_iff.mpr fun _ _ _ h₁ _ _ _ _ ↦ by
          simp [intLatticeGraph_adj] at h₁, fun _ _ h₁ _ _ ↦ by
          simp [intLatticeGraph_adj] at h₁⟩)⟩
  | succ n' =>
    have hG_le : stdSchreierGraph Bool (n' + 1) ≤
        schreierGraph (A := Bool) {s | ∃ i : Fin (n' + 1), s = e i ∨ s = -e i} :=
      le_of_eq (stdSchreierGraph_eq_schreierGraph_symmBasis Bool (n' + 1))
    let c₀ := shiftedCoreColoringOfRegionMap (Nat.succ_pos n') k e he reg hside hzero
      hshift (fun _ ↦ 0) (fun _ _ _ ↦ rfl)
      (fun _ _ ↦ by
        cases k with
        | zero => exact Or.inl ⟨rfl, rfl⟩
        | succ k' =>
          refine Or.inr ⟨Nat.succ_pos k', fun _ ↦ ?_, fun _ ↦ Even.zero⟩
          simp only [Pi.zero_apply]; constructor <;> omega)
    have hspec := shiftedCoreColoringOfRegionMap_spec (Nat.succ_pos n') k e he reg hreg_lc hside
      hzero hshift (fun _ ↦ 0) (IsLocallyConstant.const 0) (fun _ _ _ ↦ rfl)
      (fun _ _ ↦ by
        cases k with
        | zero => exact Or.inl ⟨rfl, rfl⟩
        | succ k' =>
          refine Or.inr ⟨Nat.succ_pos k', fun _ ↦ ?_, fun _ ↦ Even.zero⟩
          simp only [Pi.zero_apply]; constructor <;> omega)
    let c : (stdSchreierGraph Bool (n' + 1)).EdgeLabeling (RectColor (n' + 1)) :=
      c₀.pullback (SimpleGraph.Hom.ofLE hG_le)
    have hc_cont : IsContinuousProperEdgeColoring (stdSchreierGraph Bool (n' + 1)) c :=
      hspec.1.pullback_of_injective (SimpleGraph.Hom.ofLE hG_le) continuous_id
        Function.injective_id
    refine ⟨E, c, hequiv, hclosed, hprod, hslice, horb, hc_cont, fun x ↦ ?_⟩
    obtain ⟨hnd, hs, hz, hiff⟩ := hrect_base x
    have hcongr : ∀ u v (h : (intLatticeGraph (n' + 1)).Adj u v), InOrAdjRectEdge (reg x) u v →
        (linIndepOrbitPullback e he c₀ x).get u v h =
        (c.pullback (stdLatticeHom Bool (n' + 1) x)).get u v h := fun u v h _ ↦ by
      rw [linIndepOrbitPullback_get, edgeLabeling_get_pullback_hom, edgeLabeling_get_pullback_hom]
      dsimp only [e]
      simp only [stdLatticeHom_apply, SimpleGraph.Hom.ofLE_apply,
        linIndepVecHom_stdBasisVec_apply]
    exact ⟨reg x, hnd, hs, hz, hiff,
      satisfiesBoundaryCondition_congr hcongr (hspec.2.1 x),
      satisfiesCoreCondition_congr hcongr (satisfiesCoreCondition_iff.mpr (hspec.2.2.1 x))⟩

/-- Main corollary for the standard generating set: for every `n ≥ 1`,
`stdSchreierGraph Bool n` is continuously `(2n+1)`-edge-colorable and satisfies
`χ'_c(F(2^(ℤ^n))) = 2n + 1`. -/
theorem contEdgeChromaticNumber_stdSchreierGraph {n : ℕ} (hn : 1 ≤ n) :
    ContinuousEdgeColorable (stdSchreierGraph Bool n) (2 * n + 1) ∧
    contEdgeChromaticNumber (stdSchreierGraph Bool n) = 2 * n + 1 := by
  obtain ⟨_, c, _, _, _, _, _, hc_cont, _⟩ := exists_continuous_rect_coloring_std n 0
  have hcol : ContinuousEdgeColorable (stdSchreierGraph Bool n) (2 * n + 1) :=
    (continuousEdgeColorable_iff_exists_fintype (card_rectColor n)).mpr ⟨c, hc_cont⟩
  have hle : contEdgeChromaticNumber (stdSchreierGraph Bool n) ≤ 2 * n + 1 :=
    hcol.contEdgeChromaticNumber_le
  have hSne : (stdBasisSymmFinset n).Nonempty :=
    ⟨stdBasisVec n ⟨0, hn⟩, mem_stdBasisSymmFinset.mpr ⟨⟨0, hn⟩, Or.inl rfl⟩⟩
  have hge := card_add_one_le_contEdgeChromaticNumber_schreierGraph (stdBasisSymmFinset n)
    (stdBasisSymmFinset_symm n) (zero_notMem_stdBasisSymmFinset n) hSne
  rw [← stdSchreierGraph_eq_schreierGraph_stdBasisSymmFinset, card_stdBasisSymmFinset] at hge
  exact ⟨hcol, le_antisymm hle hge⟩

end MarkerAndColoringTheorems

section Witnesses

/-- Non-vacuity witness for `n = 2`, `k = 0`: `stdSchreierGraph Bool 2` admits a relatively
clopen marker-region subequivalence relation `E` with nontrivial 2-dimensional classes of side
lengths in `{2, 3}`, a continuous proper 5-edge-coloring satisfying the boundary and core
conditions on each marker region, and exact continuous chromatic index `5`. -/
theorem stdEdgeColoring_two_dim_witness :
    ∃ (E : addFreePart Bool (Fin 2 → ℤ) → addFreePart Bool (Fin 2 → ℤ) → Prop)
      (c : (stdSchreierGraph Bool 2).EdgeLabeling (RectColor 2)),
      Equivalence E ∧
      IsClosed {p : addFreePart Bool (Fin 2 → ℤ) × addFreePart Bool (Fin 2 → ℤ) | E p.1 p.2} ∧
      IsClopen {p : addFreePart Bool (Fin 2 → ℤ) × (Fin 2 → ℤ) | E p.1 (freeShift p.2 p.1)} ∧
      IsContinuousProperEdgeColoring (stdSchreierGraph Bool 2) c ∧
      contEdgeChromaticNumber (stdSchreierGraph Bool 2) = 5 ∧
      ∃ x : addFreePart Bool (Fin 2 → ℤ),
        (∃ g : Fin 2 → ℤ, g ≠ 0 ∧ E x (freeShift g x)) ∧
        (∃ g : Fin 2 → ℤ, ¬ E x (freeShift g x)) ∧
        ∃ R : GenIntRect 2,
          R.IsNondegen ∧
          (∀ i : Fin 2, R.sideLen i = 2 ∨ R.sideLen i = 3) ∧
          (0 : Fin 2 → ℤ) ∈ R.toSet ∧
          (∀ g : Fin 2 → ℤ, E x (freeShift g x) ↔ g ∈ R.toSet) ∧
          SatisfiesBoundaryCondition R (c.pullback (stdLatticeHom Bool 2 x)) ∧
          SatisfiesCoreCondition R (c.pullback (stdLatticeHom Bool 2 x)) := by
  obtain ⟨E, c, hequiv, hclosed, hprod, _, _, hc_cont, hrect⟩ :=
    exists_continuous_rect_coloring_std 2 0
  have hchi : contEdgeChromaticNumber (stdSchreierGraph Bool 2) = 5 :=
    (contEdgeChromaticNumber_stdSchreierGraph (n := 2) (by decide)).2
  obtain ⟨x⟩ := (nontrivial_addFreePart_bool_intVec 2).to_nonempty
  obtain ⟨R, hnd, hside, hzero, hiff, hbc, hcc⟩ := hrect x
  have hlt : R.lower 0 < R.upper 0 := hnd 0
  have h00 := hzero 0; simp only [Pi.zero_apply] at h00
  let t : ℤ := if R.lower 0 < 0 then R.lower 0 else R.upper 0
  have ht_ne : t ≠ 0 := by dsimp only [t]; split_ifs <;> omega
  let g₁ : Fin 2 → ℤ := fun i ↦ if i = 0 then t else 0
  have hg₁_ne : g₁ ≠ 0 := fun h ↦ ht_ne (by simpa [g₁] using congr_fun h 0)
  have hg₁_mem : g₁ ∈ R.toSet := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; dsimp only [g₁, t]; split_ifs <;> exact ⟨by omega, by omega⟩
    · dsimp only [g₁]; split_ifs; exact hzero i
  let g₂ : Fin 2 → ℤ := fun _ ↦ R.upper 0 + 1
  have hg₂_not : g₂ ∉ R.toSet := fun h ↦ by have := (h 0).2; dsimp only [g₂] at this; omega
  exact ⟨E, c, hequiv, hclosed, hprod, hc_cont, hchi, x,
    ⟨g₁, hg₁_ne, (hiff g₁).mpr hg₁_mem⟩, ⟨g₂, fun h ↦ hg₂_not ((hiff g₂).mp h)⟩,
    R, hnd, hside, hzero, hiff, hbc, hcc⟩

end Witnesses

end Papers.arxiv_2406_02825
