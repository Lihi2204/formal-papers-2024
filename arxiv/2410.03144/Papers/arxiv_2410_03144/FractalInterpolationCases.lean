module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Pasupathi, "Box dimension of fractal
   functions on attractors", arXiv:2410.03144 (v1), https://arxiv.org/abs/2410.03144. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03144.CubeMultilinear
public import Papers.arxiv_2410_03144.FractalInterpolation
public import Papers.arxiv_2410_03144.SierpinskiGasket

/-!
# Special Cases of Fractal Interpolation Functions (Section 3, Cases 1 and 2)

This module formalizes the two concrete self-similar domain cases of Section 3 of R. Pasupathi,
*"Box dimension of fractal functions on attractors"* (`arXiv:2410.03144v1`), under standard Lean
axioms: post-critically finite (p.c.f.) self-similar sets (including iterated word refinements
$\mathcal{S}^n$ and the Sierpiński Gasket) and $m$-dimensional rectangular grids (including
univariate zipper FIFs, planar non-p.c.f. / overlap counterexamples, adjacent-face compatibility,
and Malysz multivariate multilinear FIFs).

## Main declarations

- `Papers.«arxiv-2410.03144».isRBWellDefined_of_isPcfIFS`,
  `Papers.«arxiv-2410.03144».existsUnique_fractalInterpFun_of_isPcfIFS`,
  `Papers.«arxiv-2410.03144».exists_joinUp_and_fif_of_isPcfIFS`,
  `Papers.«arxiv-2410.03144».IteratedWord`,
  `Papers.«arxiv-2410.03144».iteratedWordIFS`,
  `Papers.«arxiv-2410.03144».isRBWellDefined_iteratedWordIFS`,
  `Papers.«arxiv-2410.03144».existsUnique_fractalInterpFun_iteratedWordIFS`,
  `Papers.«arxiv-2410.03144».ifsVertexCompacts`,
  `Papers.«arxiv-2410.03144».tendsto_ifsVertexCompacts_attractor`,
  `Papers.«arxiv-2410.03144».existsUnique_fractalInterpFun_sierpinskiGasket_iterated`,
  `Papers.«arxiv-2410.03144».existsUnique_fractalInterpFun_sierpinskiGasket`: p.c.f. self-similar
  FIFs, $n$-th iterate vertex refinements $V_n \to K$, and Sierpiński Gasket FIFs.
- `Papers.«arxiv-2410.03144».isRBWellDefined_cubeGrid_dim_one`,
  `Papers.«arxiv-2410.03144».existsUnique_zipperFIF_dim_one`,
  `Papers.«arxiv-2410.03144».not_isPcfIFS_cubeIFSMap_of_two_le_dim`,
  `Papers.«arxiv-2410.03144».not_isPcfIFS_unitSquareGrid`,
  `Papers.«arxiv-2410.03144».exists_joinUp_not_isRBWellDefined_unitSquareGrid`,
  `Papers.«arxiv-2410.03144».IsAdjacentFaceCompatible`,
  `Papers.«arxiv-2410.03144».isRBWellDefined_of_isAlternatingSignature`,
  `Papers.«arxiv-2410.03144».cubeMultilinearOffset`,
  `Papers.«arxiv-2410.03144».isAdjacentFaceCompatible_multilinear`,
  `Papers.«arxiv-2410.03144».isRBWellDefined_multilinear`,
  `Papers.«arxiv-2410.03144».existsUnique_multilinearFIF`: rectangular-grid zipper FIFs,
  $m \ge 2$ non-p.c.f. and join-up insufficiency theorems, and Malysz multilinear FIFs.

## Source correspondence

Corresponds to `arXiv:2410.03144v1` (`boxdimfifa.tex`), Section 3
(`boxdimfifa.tex`, lines 238–296): Case 1 (`\label{1324ca1}`, equations `\label{0407e1}` and
`\label{0407e2}`), Remark 3.1 (harmonic data extension), Remark 3.2 (`\label{13324r1}`, iterated
word IFS $\mathcal{S}^n$ and $V_n \to K$), Remark 3.3 (Sierpiński Gasket), and Case 2
(`\label{1324ca2}`, univariate zipper FIFs, $m \ge 2$ failure of p.c.f. and join-up sufficiency,
adjacent-face compatibility, and Malysz multivariate multilinear FIFs).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_03144

open Filter Metric Set TopologicalSpace
open scoped CubeGridScopes ENNReal NNReal Topology

local notation:1024 "Euc " m:1024 => EuclideanSpace ℝ (Fin m)

/-! ### Section 3.3: Case 1 — Post-Critically Finite Sets, Iterated Words, and Sierpiński Gasket -/

section PcfCase

@[simp] lemma interpNodes_ifsBoundary_eq_ifsVertexSet_one {m : ℕ} {ι : Type*}
    (l : ι → Euc m → Euc m) (K : Set (Euc m)) (π : (ℕ → ι) → Euc m) :
    interpNodes l (Dynamics.ifsBoundary l K π) = Dynamics.ifsVertexSet l K π 1 := rfl

/-- On any p.c.f. self-similar set $K$, `IsJoinUp` implies `IsRBWellDefined`. -/
theorem isRBWellDefined_of_isPcfIFS {m : ℕ} {K : Set (Euc m)} {ι : Type*} {r₀ : ℝ≥0}
    {l : ι → Euc m → Euc m} {π : (ℕ → ι) → Euc m} {p : Euc m → ℝ} {s q : ι → C(K, ℝ)}
    (h : Dynamics.IsPcfIFS r₀ l K π) (hjoin : IsJoinUp K l (Dynamics.ifsBoundary l K π) p s q) :
    IsRBWellDefined K l (Dynamics.ifsBoundary l K π) p s q := by
  intro f hf i j x₁ x₂ hlij; by_cases hij : i = j
  · subst hij; rw [Subtype.ext (h.isInjectiveIFS i hlij)]
  · have hinter : l i x₁.1 ∈ Dynamics.ifsCell l K [i] ∩ Dynamics.ifsCell l K [j] :=
      ⟨⟨x₁.1, x₁.2, rfl⟩, ⟨x₂.1, x₂.2, hlij.symm⟩⟩
    rw [Dynamics.ifsCell_inter_ifsCell_eq_of_ne h.isCodingMap h.isInjectiveIFS
      (w₁ := [i]) (w₂ := [j]) rfl (by simp [hij])] at hinter
    rcases hinter with ⟨⟨v₁, hv₁, hlv₁⟩, ⟨v₂, hv₂, hlv₂⟩⟩
    have hx₁V : x₁.1 ∈ Dynamics.ifsBoundary l K π := h.isInjectiveIFS i hlv₁ ▸ hv₁
    have hx₂V : x₂.1 ∈ Dynamics.ifsBoundary l K π := h.isInjectiveIFS j (hlv₂.trans hlij) ▸ hv₂
    rw [hf x₁ hx₁V, hf x₂ hx₂V, hjoin.verticalMap_eq i x₁ hx₁V,
      hjoin.verticalMap_eq j x₂ hx₂V, hlij]

/-- Existence and uniqueness of the FIF on any compact p.c.f. self-similar set $K$. -/
theorem existsUnique_fractalInterpFun_of_isPcfIFS {m : ℕ} {K : Set (Euc m)} [CompactSpace K]
    {ι : Type*} [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {l : ι → Euc m → Euc m}
    {π : (ℕ → ι) → Euc m} {p : Euc m → ℝ} {s q : ι → C(K, ℝ)} (h : Dynamics.IsPcfIFS r₀ l K π)
    (hjoin : IsJoinUp K l (Dynamics.ifsBoundary l K π) p s q) (hs : maxScaleNorm s < 1) :
    ∃! fStar : C(K, ℝ), (∀ x : K, x.1 ∈ Dynamics.ifsVertexSet l K π 1 → fStar x = p x.1) ∧
      ∀ (i : ι) (x : K),
        fStar ⟨l i x.1, h.isCodingMap.image_subset i ⟨x.1, x.2, rfl⟩⟩ = s i x * fStar x + q i x :=
  existsUnique_fractalInterpFun h.isCodingMap.attractor_eq_iUnion.symm
    h.isHyperbolicIFSWith.continuous (fun i ↦ (h.isInjectiveIFS i).injOn) h.finite_ifsBoundary
    (Dynamics.ifsBoundary_subset h.isCodingMap)
    (Dynamics.ifsBoundary_subset_ifsVertexSet_one h.isCodingMap) hjoin
    (isRBWellDefined_of_isPcfIFS h hjoin) hs

/-- Arbitrary data $p$ and scales $s$ with $\|s\|_\infty < 1$ admit join-up offsets and a FIF. -/
theorem exists_joinUp_and_fif_of_isPcfIFS {m : ℕ} {K : Set (Euc m)} [CompactSpace K]
    {ι : Type*} [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {l : ι → Euc m → Euc m}
    {π : (ℕ → ι) → Euc m} (h : Dynamics.IsPcfIFS r₀ l K π) (p : Euc m → ℝ)
    {s : ι → C(K, ℝ)} (hs : maxScaleNorm s < 1) :
    ∃ q : ι → C(K, ℝ), IsJoinUp K l (Dynamics.ifsBoundary l K π) p s q ∧
      ∃! fStar : C(K, ℝ), (∀ x : K, x.1 ∈ Dynamics.ifsVertexSet l K π 1 → fStar x = p x.1) ∧
        ∀ (i : ι) (x : K),
          fStar ⟨l i x.1, h.isCodingMap.image_subset i ⟨x.1, x.2, rfl⟩⟩ =
            s i x * fStar x + q i x := by
  rcases exists_joinUp_offsets K l h.finite_ifsBoundary p s with ⟨q, hjoin⟩
  exact ⟨q, hjoin, existsUnique_fractalInterpFun_of_isPcfIFS h hjoin hs⟩

/-- Finite tuple index type `Fin n → ι` of words of length $n$, indexing $\mathcal{S}^n$. -/
abbrev IteratedWord (ι : Type*) (n : ℕ) := Fin n → ι

/-- Branch maps $l_w := l_{w_0} \circ \dots \circ l_{w_{n-1}}$ of the $n$-th iterate IFS. -/
def iteratedWordIFS {X ι : Type*} (l : ι → X → X) (n : ℕ) (w : IteratedWord ι n) : X → X :=
  Dynamics.wordMap l (List.ofFn w)

lemma iteratedWordIFS_def {X ι : Type*} (l : ι → X → X) (n : ℕ) (w : IteratedWord ι n) :
    iteratedWordIFS l n w = Dynamics.wordMap l (List.ofFn w) := rfl

@[simp, grind =] lemma iteratedWordIFS_apply {X ι : Type*} (l : ι → X → X) (n : ℕ)
    (w : IteratedWord ι n) (x : X) :
    iteratedWordIFS l n w x = Dynamics.wordMap l (List.ofFn w) x := rfl

private lemma exists_ofFn_eq_of_length {ι : Type*} {n : ℕ} {u : Dynamics.Word ι}
    (hu : u.length = n) : ∃ w : IteratedWord ι n, List.ofFn w = u :=
  ⟨fun j ↦ u[j.1]'(hu ▸ j.2), List.ext_getElem (by simp [hu]) fun _ _ _ ↦ by simp⟩

/-- Self-covering identity $\bigcup_{w \in \iota^n} l_w(K) = K$ for the $n$-th iterate IFS. -/
theorem iUnion_iteratedWordIFS_eq {X ι : Type*} {l : ι → X → X} {K : Set X}
    (hcov : (⋃ i : ι, l i '' K) = K) (n : ℕ) :
    (⋃ w : IteratedWord ι n, iteratedWordIFS l n w '' K) = K := by
  ext x; conv_rhs => rw [Dynamics.attractor_eq_iUnion_ifsCell hcov.symm n]
  simp only [mem_iUnion, Dynamics.mem_wordsOfLength_iff, iteratedWordIFS_def, Dynamics.ifsCell_def]
  refine ⟨fun ⟨w, hx⟩ ↦ ⟨List.ofFn w, List.length_ofFn, hx⟩, fun ⟨u, hu, hx⟩ ↦ ?_⟩
  rcases exists_ofFn_eq_of_length hu with ⟨w, rfl⟩; exact ⟨w, hx⟩

/-- Distinct $n$-word cells $l_{w_1}(K)$ and $l_{w_2}(K)$ intersect only within the images
of the Kigami boundary `Dynamics.ifsBoundary`. -/
theorem iteratedWordIFS_inter_eq_of_ne {X ι : Type*} {l : ι → X → X} {K : Set X}
    {π : (ℕ → ι) → X} (hπ : Dynamics.IsCodingMap l K π) (hinj : Dynamics.IsInjectiveIFS l)
    {n : ℕ} {w₁ w₂ : IteratedWord ι n} (hne : w₁ ≠ w₂) :
    (iteratedWordIFS l n w₁ '' K) ∩ (iteratedWordIFS l n w₂ '' K) =
      (iteratedWordIFS l n w₁ '' Dynamics.ifsBoundary l K π) ∩
        (iteratedWordIFS l n w₂ '' Dynamics.ifsBoundary l K π) :=
  Dynamics.ifsCell_inter_ifsCell_eq_of_ne hπ hinj (by simp) (fun h ↦ hne (List.ofFn_injective h))

@[simp] theorem interpNodes_iteratedWordIFS_eq_ifsVertexSet {m : ℕ} {ι : Type*}
    (l : ι → Euc m → Euc m) (K : Set (Euc m)) (π : (ℕ → ι) → Euc m) (n : ℕ) :
    interpNodes (iteratedWordIFS l n) (Dynamics.ifsBoundary l K π) =
      Dynamics.ifsVertexSet l K π n := by
  ext x; rw [Dynamics.ifsVertexSet_eq_iUnion_ifsBoundary]
  simp only [mem_interpNodes_iff, mem_iUnion, mem_image, Dynamics.mem_wordsOfLength_iff,
    iteratedWordIFS_apply]
  refine ⟨fun ⟨w, y, hy, hxy⟩ ↦ ⟨List.ofFn w, List.length_ofFn, y, hy, hxy⟩,
    fun ⟨u, hu, y, hy, hxy⟩ ↦ ?_⟩
  rcases exists_ofFn_eq_of_length hu with ⟨w, rfl⟩; exact ⟨w, y, hy, hxy⟩

private lemma injective_iteratedWordIFS {X ι : Type*} {l : ι → X → X}
    (hinj : Dynamics.IsInjectiveIFS l) {n : ℕ} (w : IteratedWord ι n) :
    Function.Injective (iteratedWordIFS l n w) := by
  have hu : ∀ u : Dynamics.Word ι, Function.Injective (Dynamics.wordMap l u) := fun u ↦ by
    induction u with | nil => exact Function.injective_id | cons i v ih => exact (hinj i).comp ih
  exact hu (List.ofFn w)

private lemma continuous_iteratedWordIFS {X ι : Type*} [TopologicalSpace X] {l : ι → X → X}
    (hl : ∀ i : ι, Continuous (l i)) {n : ℕ} (w : IteratedWord ι n) :
    Continuous (iteratedWordIFS l n w) := by
  have hu : ∀ u : Dynamics.Word ι, Continuous (Dynamics.wordMap l u) := fun u ↦ by
    induction u with | nil => exact continuous_id | cons i v ih => exact (hl i).comp ih
  exact hu (List.ofFn w)

/-- Well-definedness of $T$ for the $n$-th iterate IFS `iteratedWordIFS l n` over $V_0$. -/
theorem isRBWellDefined_iteratedWordIFS {m : ℕ} {K : Set (Euc m)} {ι : Type*} {r₀ : ℝ≥0}
    {l : ι → Euc m → Euc m} {π : (ℕ → ι) → Euc m} (h : Dynamics.IsPcfIFS r₀ l K π) (n : ℕ)
    {p : Euc m → ℝ} {s q : IteratedWord ι n → C(K, ℝ)}
    (hjoin : IsJoinUp K (iteratedWordIFS l n) (Dynamics.ifsBoundary l K π) p s q) :
    IsRBWellDefined K (iteratedWordIFS l n) (Dynamics.ifsBoundary l K π) p s q := by
  intro f hf w₁ w₂ x₁ x₂ hlij; by_cases hw : w₁ = w₂
  · subst hw; rw [Subtype.ext (injective_iteratedWordIFS h.isInjectiveIFS w₁ hlij)]
  · have hinter : iteratedWordIFS l n w₁ x₁.1 ∈
        (iteratedWordIFS l n w₁ '' K) ∩ (iteratedWordIFS l n w₂ '' K) :=
      ⟨⟨x₁.1, x₁.2, rfl⟩, ⟨x₂.1, x₂.2, hlij.symm⟩⟩
    rw [iteratedWordIFS_inter_eq_of_ne h.isCodingMap h.isInjectiveIFS hw] at hinter
    rcases hinter with ⟨⟨v₁, hv₁, hlv₁⟩, ⟨v₂, hv₂, hlv₂⟩⟩
    have hx₁V : x₁.1 ∈ Dynamics.ifsBoundary l K π :=
      injective_iteratedWordIFS h.isInjectiveIFS w₁ hlv₁ ▸ hv₁
    have hx₂V : x₂.1 ∈ Dynamics.ifsBoundary l K π :=
      injective_iteratedWordIFS h.isInjectiveIFS w₂ (hlv₂.trans hlij) ▸ hv₂
    rw [hf x₁ hx₁V, hf x₂ hx₂V, hjoin.verticalMap_eq w₁ x₁ hx₁V,
      hjoin.verticalMap_eq w₂ x₂ hx₂V, hlij]

/-- Existence and uniqueness of the FIF for $\mathcal{S}^n$, interpolating $p$ on $V_n$. -/
theorem existsUnique_fractalInterpFun_iteratedWordIFS {m : ℕ} {K : Set (Euc m)} [CompactSpace K]
    {ι : Type*} [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {l : ι → Euc m → Euc m}
    {π : (ℕ → ι) → Euc m} (h : Dynamics.IsPcfIFS r₀ l K π) (n : ℕ) {p : Euc m → ℝ}
    {s q : IteratedWord ι n → C(K, ℝ)}
    (hjoin : IsJoinUp K (iteratedWordIFS l n) (Dynamics.ifsBoundary l K π) p s q)
    (hs : maxScaleNorm s < 1) :
    ∃! fStar : C(K, ℝ), (∀ x : K, x.1 ∈ Dynamics.ifsVertexSet l K π n → fStar x = p x.1) ∧
      ∀ (w : IteratedWord ι n) (x : K),
        fStar ⟨iteratedWordIFS l n w x.1, mapsTo_of_iUnion_image_eq
          (iUnion_iteratedWordIFS_eq h.isCodingMap.attractor_eq_iUnion.symm n) w x.2⟩ =
          s w x * fStar x + q w x := by
  have hV₀V : Dynamics.ifsBoundary l K π ⊆ interpNodes (iteratedWordIFS l n)
      (Dynamics.ifsBoundary l K π) := by
    rw [interpNodes_iteratedWordIFS_eq_ifsVertexSet]
    exact Dynamics.monotone_ifsVertexSet h.isCodingMap (Nat.zero_le n)
  simpa only [interpNodes_iteratedWordIFS_eq_ifsVertexSet] using
    existsUnique_fractalInterpFun
      (iUnion_iteratedWordIFS_eq h.isCodingMap.attractor_eq_iUnion.symm n)
      (continuous_iteratedWordIFS h.isHyperbolicIFSWith.continuous)
      (fun w ↦ (injective_iteratedWordIFS h.isInjectiveIFS w).injOn)
      h.finite_ifsBoundary (Dynamics.ifsBoundary_subset h.isCodingMap) hV₀V hjoin
      (isRBWellDefined_iteratedWordIFS h n hjoin) hs

/-- Level-$n$ vertex set $V_n$ bundled as a `NonemptyCompacts` when $V_0 \ne \emptyset$. -/
def ifsVertexCompacts {m : ℕ} {K : Set (Euc m)} {ι : Type*} [Finite ι] {r₀ : ℝ≥0}
    {l : ι → Euc m → Euc m} {π : (ℕ → ι) → Euc m} (h : Dynamics.IsPcfIFS r₀ l K π)
    (hV₀ : (Dynamics.ifsBoundary l K π).Nonempty) (n : ℕ) : NonemptyCompacts (Euc m) where
  carrier := Dynamics.ifsVertexSet l K π n
  isCompact' := (h.finite_ifsVertexSet n).isCompact
  nonempty' := hV₀.mono (Dynamics.monotone_ifsVertexSet h.isCodingMap (Nat.zero_le n))

/-- The level-$n$ vertex sets $V_n$ converge in the Hausdorff metric to $K$ as $n \to \infty$. -/
theorem tendsto_ifsVertexCompacts_attractor {m : ℕ} {K : Set (Euc m)} [CompactSpace K]
    {ι : Type*} [Finite ι] [Nonempty ι] {r₀ : ℝ≥0} {l : ι → Euc m → Euc m}
    {π : (ℕ → ι) → Euc m} (h : Dynamics.IsPcfIFS r₀ l K π)
    (hV₀ : (Dynamics.ifsBoundary l K π).Nonempty) :
    Tendsto (ifsVertexCompacts h hV₀) atTop
      (𝓝 ⟨⟨K, isCompact_iff_compactSpace.mpr inferInstance⟩,
        hV₀.mono (Dynamics.ifsBoundary_subset h.isCodingMap)⟩) := by
  let _ := Fintype.ofFinite ι
  have hiter : ifsVertexCompacts h hV₀ = fun n ↦
      (Dynamics.hutchinsonOp l h.isHyperbolicIFSWith.continuous)^[n]
        (ifsVertexCompacts h hV₀ 0) := by
    funext n; induction n with
    | zero => rfl
    | succ n ih => ext x; rw [Function.iterate_succ_apply', Dynamics.coe_hutchinsonOp, ← ih]; rfl
  have hK_eq : (⟨⟨K, isCompact_iff_compactSpace.mpr inferInstance⟩,
      hV₀.mono (Dynamics.ifsBoundary_subset h.isCodingMap)⟩ : NonemptyCompacts (Euc m)) =
      h.isHyperbolicIFSWith.isHyperbolicIFS.attractor :=
    Dynamics.eq_attractor_of_iUnion_image_eq h.isHyperbolicIFSWith.isHyperbolicIFS
      h.isCodingMap.attractor_eq_iUnion.symm
  rw [hiter, hK_eq]
  exact Dynamics.tendsto_iterate_hutchinsonOp h.isHyperbolicIFSWith.isHyperbolicIFS _

/-- Sierpiński Gasket FIF existence and uniqueness at refinement level $n$. -/
theorem existsUnique_fractalInterpFun_sierpinskiGasket_iterated {v : Fin 3 → Euc 2}
    (hv : IsEquilateralTriangle v) (n : ℕ) {p : Euc 2 → ℝ}
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)}
    (hjoin : IsJoinUp (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (Set.range v) p s q) (hs : maxScaleNorm s < 1) :
    ∃! fStar : C(sierpinskiGasket v, ℝ),
      (∀ x : sierpinskiGasket v,
        x.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
          (sierpinskiCodingMap v) n → fStar x = p x.1) ∧
        ∀ (w : IteratedWord (Fin 3) n) (x : sierpinskiGasket v),
          fStar ⟨Dynamics.wordMap (sierpinskiMap v) (List.ofFn w) x.1,
            Dynamics.ifsCell_subset_of_mapsTo (isCodingMap_sierpinskiCodingMap v).image_subset
              (List.ofFn w) ⟨x.1, x.2, rfl⟩⟩ = s w x * fStar x + q w x := by
  have hjoin' : IsJoinUp (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (Dynamics.ifsBoundary (sierpinskiMap v) (sierpinskiGasket v) (sierpinskiCodingMap v))
      p s q := by rwa [ifsBoundary_sierpinskiGasket_eq hv]
  exact existsUnique_fractalInterpFun_iteratedWordIFS (isPcfIFS_sierpinskiMap hv) n hjoin' hs

/-- Level-$1$ Sierpiński Gasket FIF existence and uniqueness with $V_0 = \{v_0, v_1, v_2\}$. -/
theorem existsUnique_fractalInterpFun_sierpinskiGasket {v : Fin 3 → Euc 2}
    (hv : IsEquilateralTriangle v) {p : Euc 2 → ℝ} {s q : Fin 3 → C(sierpinskiGasket v, ℝ)}
    (hjoin : IsJoinUp (sierpinskiGasket v) (sierpinskiMap v) (Set.range v) p s q)
    (hs : maxScaleNorm s < 1) :
    ∃! fStar : C(sierpinskiGasket v, ℝ),
      (∀ x : sierpinskiGasket v,
        x.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
          (sierpinskiCodingMap v) 1 → fStar x = p x.1) ∧
        ∀ (i : Fin 3) (x : sierpinskiGasket v),
          fStar ⟨sierpinskiMap v i x.1,
            (isCodingMap_sierpinskiCodingMap v).image_subset i ⟨x.1, x.2, rfl⟩⟩ =
            s i x * fStar x + q i x := by
  have hjoin' : IsJoinUp (sierpinskiGasket v) (sierpinskiMap v)
      (Dynamics.ifsBoundary (sierpinskiMap v) (sierpinskiGasket v) (sierpinskiCodingMap v))
      p s q := by rwa [ifsBoundary_sierpinskiGasket_eq hv]
  exact existsUnique_fractalInterpFun_of_isPcfIFS (isPcfIFS_sierpinskiMap hv) hjoin' hs

end PcfCase

/-! ### Section 3.4: Case 2 — Rectangular Grids, Zipper FIFs, and Multivariate Multilinear FIFs -/

section CubeGridCase

@[simp] theorem interpNodes_cubeIFSMap_cubeCorners {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) :
    interpNodes (cubeIFSMap G ε) (cubeCorners G) = cubeGridSet G :=
  iUnion_cubeIFSMap_cubeCorners G ε

/-- Case 2(i): On any 1D grid `G : CubeGrid 1`, `IsJoinUp` implies `IsRBWellDefined`. -/
theorem isRBWellDefined_cubeGrid_dim_one (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool) {p : Euc 1 → ℝ}
    {s q : CubeIndex G → C(cubeBox G, ℝ)}
    (hjoin : IsJoinUp (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q) :
    IsRBWellDefined (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q := by
  rcases lt_or_ge (G.subdiv 0) 2 with h1 | h2
  · intro f _ i j x₁ x₂ hlij
    have hij : i = j := funext fun u ↦ by
      rw [Subsingleton.elim u 0]; exact Fin.ext (by have := (i 0).2; have := (j 0).2; omega)
    subst hij; rw [Subtype.ext (injective_cubeIFSMap G ε i hlij)]
  · rcases exists_isPcfIFS_cubeIFSMap_dim_one G h2 ε with ⟨π, hpcf, hbdry⟩
    rw [← hbdry] at hjoin ⊢; exact isRBWellDefined_of_isPcfIFS hpcf hjoin

/-- Existence and uniqueness of the univariate zipper FIF (and Barnsley's standard FIF). -/
theorem existsUnique_zipperFIF_dim_one (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool) {p : Euc 1 → ℝ}
    {s q : CubeIndex G → C(cubeBox G, ℝ)}
    (hjoin : IsJoinUp (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hs : maxScaleNorm s < 1) :
    ∃! fStar : C(cubeBox G, ℝ), (∀ x : cubeBox G, x.1 ∈ cubeGridSet G → fStar x = p x.1) ∧
      ∀ (i : CubeIndex G) (x : cubeBox G),
        fStar ⟨cubeIFSMap G ε i x.1,
          mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε) i x.2⟩ =
          s i x * fStar x + q i x := by
  have hV₀V : cubeCorners G ⊆ interpNodes (cubeIFSMap G ε) (cubeCorners G) := by
    rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G
  simpa only [interpNodes_cubeIFSMap_cubeCorners] using
    existsUnique_fractalInterpFun (iUnion_cubeIFSMap_cubeBox G ε) (continuous_cubeIFSMap G ε)
      (fun i ↦ (injective_cubeIFSMap G ε i).injOn) (finite_cubeCorners G)
      (cubeCorners_subset_cubeBox G) hV₀V hjoin (isRBWellDefined_cubeGrid_dim_one G ε hjoin) hs

/-- In dimension $m \ge 2$ with $n_{u_0} \ge 2$, `cubeIFSMap G ε` is not post-critically finite. -/
theorem not_isPcfIFS_cubeIFSMap_of_two_le_dim {m : ℕ} (hm : 2 ≤ m) (G : CubeGrid m)
    {u₀ : Fin m} (h2 : 2 ≤ G.subdiv u₀) (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    (r : ℝ≥0) (π : (ℕ → CubeIndex G) → Euc m) :
    ¬ Dynamics.IsPcfIFS r (cubeIFSMap G ε) (cubeBox G) π := by
  intro hpcf
  let u₁ : Fin m := if u₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hu₁_ne : u₁ ≠ u₀ := by
    by_cases h0 : u₀.1 = 0
    · intro h; have hv := congr_arg Fin.val h; simp [u₁, h0] at hv
    · intro h; have hv := congr_arg Fin.val h; simp [u₁, h0] at hv; exact h0 hv.symm
  let j₀ : Fin (G.subdiv u₀) := ⟨0, by omega⟩; let j₁ : Fin (G.subdiv u₀) := ⟨1, by omega⟩
  have hj_ne : j₀ ≠ j₁ := fun h ↦ by simpa [j₀, j₁] using congr_arg Fin.val h
  let i₀ : CubeIndex G := fun u ↦ ⟨0, (Nat.one_le_iff_ne_zero.mp (G.one_le_subdiv u)).bot_lt⟩
  let i₁ : CubeIndex G := Function.update i₀ u₀ j₁
  have hi_ne : i₀ ≠ i₁ := fun h ↦ hj_ne (by simpa [i₀, i₁] using congr_fun h u₀)
  let sNode := G.nodes u₀ j₀.succ
  have hs0 : sNode ∈ Icc (G.nodes u₀ j₀.castSucc) (G.nodes u₀ j₀.succ) :=
    right_mem_Icc.mpr ((G.strictMono_nodes u₀) Fin.castSucc_lt_succ).le
  have hs1 : sNode ∈ Icc (G.nodes u₀ j₁.castSucc) (G.nodes u₀ j₁.succ) := by
    have heq : j₀.succ = j₁.castSucc := Fin.ext rfl
    dsimp only [sNode]; rw [heq]
    exact left_mem_Icc.mpr ((G.strictMono_nodes u₀) Fin.castSucc_lt_succ).le
  rcases (image_cubeCoordMap_Icc G ε u₀ j₀).symm ▸ hs0 with ⟨c₀, hc₀, hmap0⟩
  rcases (image_cubeCoordMap_Icc G ε u₀ j₁).symm ▸ hs1 with ⟨c₁, hc₁, hmap1⟩
  let xPt : ℝ → ℝ → Euc m := fun c t ↦ WithLp.toLp 2 fun u ↦
    if u = u₀ then c else if u = u₁ then t else cubeLeftEndpoint G u
  have hx_mem : ∀ {c t : ℝ}, c ∈ Icc (cubeLeftEndpoint G u₀) (cubeRightEndpoint G u₀) →
      t ∈ Icc (cubeLeftEndpoint G u₁) (cubeRightEndpoint G u₁) → xPt c t ∈ cubeBox G := by
    intro c t hc ht u
    change (if u = u₀ then c else if u = u₁ then t else cubeLeftEndpoint G u) ∈ _
    split_ifs with h0 h1
    · exact h0 ▸ hc
    · exact h1 ▸ ht
    · exact left_mem_Icc.mpr (cubeLeftEndpoint_lt_cubeRightEndpoint G u).le
  have hsub : xPt c₁ '' Icc (cubeLeftEndpoint G u₁) (cubeRightEndpoint G u₁) ⊆
      Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π := by
    rintro _ ⟨t, ht, rfl⟩
    rcases hpcf.isCodingMap.range_eq.symm ▸ hx_mem hc₁ ht with ⟨ω, hω⟩
    have hl01 : cubeIFSMap G ε i₀ (xPt c₀ t) = cubeIFSMap G ε i₁ (xPt c₁ t) := by
      ext u; rw [cubeIFSMap_apply, cubeIFSMap_apply]
      by_cases hu : u = u₀
      · subst hu
        have hx0 : (xPt c₀ t).ofLp u = c₀ := by simp [xPt]
        have hx1 : (xPt c₁ t).ofLp u = c₁ := by simp [xPt]
        have hi0 : i₀ u = j₀ := rfl
        have hi1 : i₁ u = j₁ := Function.update_self u j₁ i₀
        rw [hx0, hx1, hi0, hi1, hmap0, hmap1]
      · have hi_eq : i₁ u = i₀ u := Function.update_of_ne hu j₁ i₀
        rw [hi_eq]; congr 1
        change (if u = u₀ then c₀ else _) = (if u = u₀ then c₁ else _); simp [hu]
    have hcrit : Dynamics.seqPrepend i₁ ω ∈
        Dynamics.criticalSet (cubeIFSMap G ε) (cubeBox G) π := by
      rw [Dynamics.mem_criticalSet_iff, hpcf.isCodingMap.map_seqPrepend, hω]
      exact Dynamics.mem_criticalOverlap_iff.mpr ⟨i₀, i₁, hi_ne,
        ⟨xPt c₀ t, hx_mem hc₀ ht, hl01⟩, ⟨xPt c₁ t, hx_mem hc₁ ht, rfl⟩⟩
    exact ⟨ω, Dynamics.mem_postCriticalSet_iff.mpr ⟨0, Dynamics.seqPrepend i₁ ω, hcrit, by simp⟩,
      hω⟩
  have hinj : Function.Injective (xPt c₁) := fun t₁ t₂ h ↦ by
    simpa [xPt, hu₁_ne] using congr_arg (fun z : Euc m ↦ z u₁) h
  exact (Set.Icc_infinite (cubeLeftEndpoint_lt_cubeRightEndpoint G u₁)).image hinj.injOn
    (hpcf.finite_ifsBoundary.subset hsub)

/-- On `unitSquareGrid`, `cubeIFSMap unitSquareGrid ε` is not post-critically finite for any
signature `ε` and coding map `π`. -/
theorem not_isPcfIFS_unitSquareGrid (ε : ∀ u : Fin 2, Fin (unitSquareGrid.subdiv u) → Bool)
    (r : ℝ≥0) (π : (ℕ → CubeIndex unitSquareGrid) → Euc 2) :
    ¬ Dynamics.IsPcfIFS r (cubeIFSMap unitSquareGrid ε) (cubeBox unitSquareGrid) π :=
  not_isPcfIFS_cubeIFSMap_of_two_le_dim le_rfl unitSquareGrid (u₀ := 0) le_rfl ε r π

/-- In $m = 2$, `IsJoinUp` on `cubeCorners unitSquareGrid` does not imply `IsRBWellDefined`. -/
theorem exists_joinUp_not_isRBWellDefined_unitSquareGrid :
    ∃ (s q : CubeIndex unitSquareGrid → C(cubeBox unitSquareGrid, ℝ)), maxScaleNorm s < 1 ∧
      IsJoinUp (cubeBox unitSquareGrid)
        (cubeIFSMap unitSquareGrid (evenAlternatingSignature unitSquareGrid))
        (cubeCorners unitSquareGrid) 0 s q ∧
      ¬ IsRBWellDefined (cubeBox unitSquareGrid)
        (cubeIFSMap unitSquareGrid (evenAlternatingSignature unitSquareGrid))
        (cubeCorners unitSquareGrid) 0 s q := by
  classical
  let G := unitSquareGrid; let ε := evenAlternatingSignature G
  let i₀ : CubeIndex G := fun _ ↦ ⟨0, Nat.zero_lt_two⟩
  let i₁ : CubeIndex G := fun u ↦ if u = 0 then ⟨1, Nat.one_lt_two⟩ else ⟨0, Nat.zero_lt_two⟩
  let s : CubeIndex G → C(cubeBox G, ℝ) := fun _ ↦ ContinuousMap.const _ 0
  have hcoord1 : Continuous (fun x : cubeBox G ↦ x.1 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  let q₀ : C(cubeBox G, ℝ) :=
    ⟨fun x ↦ x.1 1 * (1 - x.1 1), hcoord1.mul (continuous_const.sub hcoord1)⟩
  let q : CubeIndex G → C(cubeBox G, ℝ) := fun i ↦ if i = i₀ then q₀ else ContinuousMap.const _ 0
  have hL : ∀ u : Fin 2, cubeLeftEndpoint G u = 0 := fun u ↦
    cubeLeftEndpoint_uniformCubeGrid 2 2 (by omega) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ by norm_num) u
  have hR : ∀ u : Fin 2, cubeRightEndpoint G u = 1 := fun u ↦
    cubeRightEndpoint_uniformCubeGrid 2 2 (by omega) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ by norm_num) u
  refine ⟨s, q, by simp [s], fun i x hx ↦ ?_, fun hwd ↦ ?_⟩
  · simp only [Pi.zero_apply, mul_zero, sub_zero]; by_cases hi : i = i₀
    · subst hi; change x.1 1 * (1 - x.1 1) = 0
      rcases hx 1 with hx0 | hx1 <;> [rw [hL] at hx0; rw [hR] at hx1] <;> simp [*]
    · simp [q, hi]
  · let pt : Euc 2 := WithLp.toLp 2 ![1, (1 / 2 : ℝ)]
    have hpt_mem : pt ∈ cubeBox G := fun u ↦ by fin_cases u <;> simp [pt, hL, hR]; norm_num
    have hl01 : cubeIFSMap G ε i₀ pt = cubeIFSMap G ε i₁ pt := by
      ext u; fin_cases u
      · have hpt0 : pt 0 = cubeRightEndpoint G 0 := by simp [pt, hR]
        rw [cubeIFSMap_apply, cubeIFSMap_apply]
        change cubeCoordMap G ε 0 (i₀ 0) (pt 0) = cubeCoordMap G ε 0 (i₁ 0) (pt 0)
        rw [hpt0, cubeCoordMap_rightEndpoint, cubeCoordMap_rightEndpoint]
        have hε₀ : ε 0 (i₀ 0) = false := rfl
        have hε₁ : ε 0 (i₁ 0) = true := rfl
        rw [hε₀, hε₁]; simp only [i₀, i₁, ↓reduceIte, Bool.false_eq_true]; congr 1
      · simp [cubeIFSMap_apply, i₀, i₁]
    have heval := hwd (ContinuousMap.const (cubeBox G) 0) (fun _ _ ↦ rfl) i₀ i₁
      ⟨pt, hpt_mem⟩ ⟨pt, hpt_mem⟩ hl01
    have hne : i₁ ≠ i₀ := fun h ↦ by simpa [i₀, i₁] using congr_arg (fun k ↦ (k 0).1) h
    have hq0 : q i₀ = q₀ := by simp [q]
    have hq1 : q i₁ = ContinuousMap.const _ 0 := by simp [q, hne]
    rw [verticalMap_apply, verticalMap_apply, hq0, hq1] at heval
    change 0 * 0 + pt 1 * (1 - pt 1) = 0 * 0 + 0 at heval; simp [pt] at heval; norm_num at heval

/-- Adjacent codimension-$1$ face compatibility condition at $x_j = l_{j,i_j}^{-1}(x_{j,i_j})$. -/
def IsAdjacentFaceCompatible {m : ℕ} (G : CubeGrid m) (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    (s q : CubeIndex G → C(cubeBox G, ℝ)) : Prop :=
  ∀ (i₁ i₂ : CubeIndex G) (j : Fin m),
    (i₂ j).1 = (i₁ j).1 + 1 → (∀ u : Fin m, u ≠ j → i₁ u = i₂ u) →
    ∀ (x : cubeBox G) (z : ℝ),
      x.1 j = cubeCoordInvMap G ε j (i₁ j) (G.nodes j (i₁ j).succ) →
      verticalMap s q i₁ x z = verticalMap s q i₂ x z

lemma isAdjacentFaceCompatible_def {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (s q : CubeIndex G → C(cubeBox G, ℝ)) :
    IsAdjacentFaceCompatible G ε s q =
      (∀ (i₁ i₂ : CubeIndex G) (j : Fin m),
        (i₂ j).1 = (i₁ j).1 + 1 → (∀ u : Fin m, u ≠ j → i₁ u = i₂ u) →
        ∀ (x : cubeBox G) (z : ℝ),
          x.1 j = cubeCoordInvMap G ε j (i₁ j) (G.nodes j (i₁ j).succ) →
          verticalMap s q i₁ x z = verticalMap s q i₂ x z) := rfl

private lemma adj_coord_of_mem_inter {m : ℕ} {G : CubeGrid m}
    {ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool} {u : Fin m}
    {j₁ j₂ : Fin (G.subdiv u)} (hlt : j₁ < j₂) {x y : ℝ}
    (hx : x ∈ Icc (cubeLeftEndpoint G u) (cubeRightEndpoint G u))
    (hy1 : y = cubeCoordMap G ε u j₁ x) (hy2 : y = cubeCoordMap G ε u j₂ x) :
    j₂.1 = j₁.1 + 1 ∧ x = cubeCoordInvMap G ε u j₁ (G.nodes u j₁.succ) := by
  have h1 : y ∈ Icc (G.nodes u j₁.castSucc) (G.nodes u j₁.succ) :=
    image_cubeCoordMap_Icc G ε u j₁ ▸ ⟨x, hx, hy1.symm⟩
  have h2 : y ∈ Icc (G.nodes u j₂.castSucc) (G.nodes u j₂.succ) :=
    image_cubeCoordMap_Icc G ε u j₂ ▸ ⟨x, hx, hy2.symm⟩
  have hle := (G.strictMono_nodes u).monotone (Fin.succ_le_castSucc_iff.mpr hlt)
  have hy_eq : y = G.nodes u j₁.succ := le_antisymm h1.2 (hle.trans h2.1)
  refine ⟨(congr_arg Fin.val ((G.strictMono_nodes u).injective
    (le_antisymm hle (by linarith [h1.2, h2.1])))).symm, ?_⟩
  rw [← hy_eq, hy1, cubeCoordInvMap_cubeCoordMap]

/-- Case 2(ii): Under `IsAlternatingSignature` and `IsAdjacentFaceCompatible`, `IsRBWellDefined`
holds in all dimensions $m \ge 1$. -/
theorem isRBWellDefined_of_isAlternatingSignature {m : ℕ} (G : CubeGrid m)
    {ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool} (hε : IsAlternatingSignature ε)
    (p : Euc m → ℝ) {s q : CubeIndex G → C(cubeBox G, ℝ)}
    (hadj : IsAdjacentFaceCompatible G ε s q) :
    IsRBWellDefined (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q := by
  classical
  intro f _ i₁ i₂ x₁ x₂ hlij
  let y := cubeIFSMap G ε i₁ x₁.1
  rcases hε.exists_common_preimage_of_mem_inter ⟨x₁.1, x₁.2, rfl⟩ ⟨x₂.1, x₂.2, hlij.symm⟩ with
    ⟨hinv_eq, _, _⟩
  have hx12 : x₁ = x₂ := Subtype.ext <| by
    have h1 : cubeIFSInvMap G ε i₁ y = x₁.1 := cubeIFSInvMap_cubeIFSMap G ε i₁ x₁.1
    have h2 : cubeIFSInvMap G ε i₂ y = x₂.1 := by dsimp [y]; rw [hlij, cubeIFSInvMap_cubeIFSMap]
    exact h1.symm.trans (hinv_eq.trans h2)
  subst hx12
  have hy2_u : ∀ u : Fin m, y u = cubeCoordMap G ε u (i₂ u) (x₁.1 u) := fun u ↦ by
    dsimp only [y]; simpa only [cubeIFSMap_apply] using congr_arg (fun z : Euc m ↦ z u) hlij
  have hstep_rel : ∀ u : Fin m, i₁ u ≠ i₂ u →
      ((i₂ u).1 = (i₁ u).1 + 1 ∧
        x₁.1 u = cubeCoordInvMap G ε u (i₁ u) (G.nodes u (i₁ u).succ)) ∨
      ((i₁ u).1 = (i₂ u).1 + 1 ∧
        x₁.1 u = cubeCoordInvMap G ε u (i₂ u) (G.nodes u (i₂ u).succ)) := fun u hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (adj_coord_of_mem_inter hlt (x₁.2 u) rfl (hy2_u u))
    · exact Or.inr (adj_coord_of_mem_inter hgt (x₁.2 u) (hy2_u u) rfl)
  let diffSet : CubeIndex G → CubeIndex G → Finset (Fin m) :=
    fun a b ↦ Finset.univ.filter fun u ↦ a u ≠ b u
  suffices ∀ (k : ℕ) (a b : CubeIndex G), (diffSet a b).card = k →
      (∀ u : Fin m, a u ≠ b u →
        ((b u).1 = (a u).1 + 1 ∧
          x₁.1 u = cubeCoordInvMap G ε u (a u) (G.nodes u (a u).succ)) ∨
        ((a u).1 = (b u).1 + 1 ∧
          x₁.1 u = cubeCoordInvMap G ε u (b u) (G.nodes u (b u).succ))) →
      verticalMap s q a x₁ (f x₁) = verticalMap s q b x₁ (f x₁) from
    this (diffSet i₁ i₂).card i₁ i₂ rfl hstep_rel
  intro k; induction k with
  | zero =>
    intro a b hcard _
    have hab : a = b := funext fun u ↦ by
      by_contra hne
      exact Finset.notMem_empty u (Finset.card_eq_zero.mp hcard ▸ by simp [diffSet, hne])
    rw [hab]
  | succ k ih =>
    intro a b hcard hrel
    obtain ⟨u₀, hu₀⟩ : (diffSet a b).Nonempty := Finset.card_pos.mp (by omega)
    let a' : CubeIndex G := Function.update a u₀ (b u₀)
    have hstep1 : verticalMap s q a x₁ (f x₁) = verticalMap s q a' x₁ (f x₁) := by
      rcases hrel u₀ (Finset.mem_filter.mp hu₀).2 with ⟨hsucc, hx_u₀⟩ | ⟨hsucc, hx_u₀⟩
      · exact hadj a a' u₀ (by simpa [a'] using hsucc)
          (fun u hu ↦ (Function.update_of_ne hu _ _).symm) x₁ (f x₁) hx_u₀
      · exact (hadj a' a u₀ (by simpa [a'] using hsucc)
          (fun u hu ↦ Function.update_of_ne hu _ _) x₁ (f x₁) (by simpa [a'] using hx_u₀)).symm
    have hdiff_eq : diffSet a' b = (diffSet a b).erase u₀ := by
      ext u; by_cases h : u = u₀ <;> simp [diffSet, a', h]
    refine hstep1.trans (ih a' b (by rw [hdiff_eq, Finset.card_erase_of_mem hu₀, hcard]; rfl) ?_)
    intro u hne'
    have hu_ne : u ≠ u₀ := fun h ↦ hne' (by subst h; simp [a'])
    dsimp only [a'] at hne' ⊢; rw [Function.update_of_ne hu_ne] at hne' ⊢
    exact hrel u hne'

/-- Continuous multilinear offset on `cubeBox G`. -/
def cubeMultilinearOffset {m : ℕ} (G : CubeGrid m) (e : Finset (Fin m) → ℝ) : C(cubeBox G, ℝ) where
  toFun x := multilinearFun e x.1
  continuous_toFun := (continuous_multilinearFun e).comp continuous_subtype_val

@[simp, grind =] lemma cubeMultilinearOffset_apply {m : ℕ} (G : CubeGrid m)
    (e : Finset (Fin m) → ℝ) (x : cubeBox G) :
    cubeMultilinearOffset G e x = multilinearFun e x.1 := rfl

/-- Malysz multilinear compatibility under `IsAlternatingSignature` and `IsJoinUp`. -/
theorem isAdjacentFaceCompatible_multilinear {m : ℕ} (G : CubeGrid m)
    {ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool} (hε : IsAlternatingSignature ε)
    {p : Euc m → ℝ} {s₀ : ℝ} {e : CubeIndex G → Finset (Fin m) → ℝ}
    (hjoin : IsJoinUp (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p
      (fun _ ↦ ContinuousMap.const _ s₀) (fun i ↦ cubeMultilinearOffset G (e i))) :
    IsAdjacentFaceCompatible G ε (fun _ ↦ ContinuousMap.const _ s₀)
      (fun i ↦ cubeMultilinearOffset G (e i)) := by
  intro i₁ i₂ j hsucc hother x z hxj
  simp only [verticalMap_apply, ContinuousMap.const_apply, cubeMultilinearOffset_apply]; congr 1
  rcases hε.cubeCoordInvMap_shared_node j hsucc with ⟨hinv_j, hend_j⟩
  refine multilinearFun_eq_on_coord_hyperplane_of_corners G j
    (cubeCoordInvMap G ε j (i₁ j) (G.nodes j (i₁ j).succ)) (fun w hwj hw_other ↦ ?_) hxj
  have hw_corn : w ∈ cubeCorners G := fun u ↦ by
    by_cases huj : u = j; · subst huj; rwa [hwj]
    · exact hw_other u huj
  let wSub : cubeBox G := ⟨w, cubeCorners_subset_cubeBox G hw_corn⟩
  have hl_eq : cubeIFSMap G ε i₁ w = cubeIFSMap G ε i₂ w := by
    ext u; rw [cubeIFSMap_apply, cubeIFSMap_apply]
    by_cases huj : u = j
    · subst huj; rw [hwj, cubeCoordMap_cubeCoordInvMap, hinv_j, cubeCoordMap_cubeCoordInvMap]
    · rw [hother u huj]
  have h1 := hjoin i₁ wSub hw_corn; have h2 := hjoin i₂ wSub hw_corn
  simp only [ContinuousMap.const_apply, cubeMultilinearOffset_apply, wSub] at h1 h2
  rw [h1, h2, hl_eq]

/-- Malysz multilinear well-definedness under `IsAlternatingSignature` and `IsJoinUp`. -/
theorem isRBWellDefined_multilinear {m : ℕ} (G : CubeGrid m)
    {ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool} (hε : IsAlternatingSignature ε)
    {p : Euc m → ℝ} {s₀ : ℝ} {e : CubeIndex G → Finset (Fin m) → ℝ}
    (hjoin : IsJoinUp (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p
      (fun _ ↦ ContinuousMap.const _ s₀) (fun i ↦ cubeMultilinearOffset G (e i))) :
    IsRBWellDefined (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p
      (fun _ ↦ ContinuousMap.const _ s₀) (fun i ↦ cubeMultilinearOffset G (e i)) :=
  isRBWellDefined_of_isAlternatingSignature G hε p
    (isAdjacentFaceCompatible_multilinear G hε hjoin)

/-- Existence and uniqueness of the Malysz multivariate FIF on `G : CubeGrid m`. -/
theorem existsUnique_multilinearFIF {m : ℕ} (G : CubeGrid m)
    {ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool} (hε : IsAlternatingSignature ε)
    (p : Euc m → ℝ) {s₀ : ℝ} (hs₀ : |s₀| < 1) :
    let e : CubeIndex G → Finset (Fin m) → ℝ := fun i ↦
      multilinearInterpCoeffs G (fun x ↦ p (cubeIFSMap G ε i x) - s₀ * p x)
    ∃! fStar : C(cubeBox G, ℝ), (∀ x : cubeBox G, x.1 ∈ cubeGridSet G → fStar x = p x.1) ∧
      ∀ (i : CubeIndex G) (x : cubeBox G),
        fStar ⟨cubeIFSMap G ε i x.1,
          mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε) i x.2⟩ =
          s₀ * fStar x + multilinearFun (e i) x.1 := by
  intro e
  let s : CubeIndex G → C(cubeBox G, ℝ) := fun _ ↦ ContinuousMap.const _ s₀
  let q : CubeIndex G → C(cubeBox G, ℝ) := fun i ↦ cubeMultilinearOffset G (e i)
  have hjoin : IsJoinUp (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q :=
    fun i x hx ↦ multilinearFun_multilinearInterpCoeffs_eq G _ hx
  have hs_lt : maxScaleNorm s < 1 := (maxScaleNorm_lt_one_iff.mpr fun _ ↦ lt_of_le_of_lt
    ((ContinuousMap.norm_le _ (abs_nonneg s₀)).mpr fun _ ↦ by simp [s, Real.norm_eq_abs]) hs₀)
  have hV₀V : cubeCorners G ⊆ interpNodes (cubeIFSMap G ε) (cubeCorners G) := by
    rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G
  simpa only [interpNodes_cubeIFSMap_cubeCorners, s, q, ContinuousMap.const_apply,
    cubeMultilinearOffset_apply] using
    existsUnique_fractalInterpFun (iUnion_cubeIFSMap_cubeBox G ε) (continuous_cubeIFSMap G ε)
      (fun i ↦ (injective_cubeIFSMap G ε i).injOn) (finite_cubeCorners G)
      (cubeCorners_subset_cubeBox G) hV₀V hjoin (isRBWellDefined_multilinear G hε hjoin) hs_lt

end CubeGridCase

end Papers.arxiv_2410_03144
