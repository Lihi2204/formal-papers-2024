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

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2410_03144.Preliminaries

import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
import Mathlib.Topology.TietzeExtension

/-!
# Fractal Interpolation Functions on Attractors

This module formalizes the general Section 3 FIF theory of R. Pasupathi, *"Box dimension of
fractal functions on attractors"* (`arXiv:2410.03144v1`), in Lean with standard axioms. Over compact
subsets $K \subseteq \mathbb{R}^m$, $C(K, \mathbb{R})$, and the Euclidean graph cylinder
$K \times \mathbb{R}$ (`GraphDomain K`), we construct the Read–Bajraktarević operator $T$ on
$\mathcal{C}^*$, prove its contractivity and unique fractal interpolation function (FIF) fixed
point $f^*$, and identify the graph $G_{f^*}$ as fixed point and global attractor under Hölder
scaling maps. (See `FractalInterpolationCases.lean` for Cases 1 and 2 on p.c.f. self-similar
sets, the Sierpiński Gasket, and rectangular grids.)

## Main declarations

- `Papers.«arxiv-2410.03144».interpNodes`, `Papers.«arxiv-2410.03144».maxScaleNorm`,
  `Papers.«arxiv-2410.03144».maxOffsetNorm`, `Papers.«arxiv-2410.03144».fifHeightBound`,
  `Papers.«arxiv-2410.03144».verticalMap`, `Papers.«arxiv-2410.03144».IsJoinUp`,
  `Papers.«arxiv-2410.03144».exists_joinUp_offsets`, `Papers.«arxiv-2410.03144».GraphDomain`,
  `Papers.«arxiv-2410.03144».fifIFSMap`, `Papers.«arxiv-2410.03144».interpSpaceV0`,
  `Papers.«arxiv-2410.03144».interpSpaceV`, `Papers.«arxiv-2410.03144».IsRBWellDefined`,
  `Papers.«arxiv-2410.03144».rbOperator`, `Papers.«arxiv-2410.03144».rbSelfMap`: FIF setup,
  interpolation spaces $\mathcal{C}^*, \mathcal{C}^{**}$, and Read–Bajraktarević operator $T$.
- `Papers.«arxiv-2410.03144».isContractionWith_rbSelfMap`,
  `Papers.«arxiv-2410.03144».existsUnique_fractalInterpFun`,
  `Papers.«arxiv-2410.03144».fractalInterpFun`,
  `Papers.«arxiv-2410.03144».norm_fractalInterpFun_le_fifHeightBound`,
  `Papers.«arxiv-2410.03144».fifGraphCompacts`,
  `Papers.«arxiv-2410.03144».hutchinsonOp_fifGraphCompacts`,
  `Papers.«arxiv-2410.03144».attractor_eq_fifGraphCompacts`,
  `Papers.«arxiv-2410.03144».mapsTo_fifIFSMap_cylinder`,
  `Papers.«arxiv-2410.03144».hasIFSAttractor_fifGraphCompacts_of_holder`: contraction of $T$,
  existence/uniqueness of $f^*$, $\|f^*\|_\infty \le M$, and global graph attractor theorems.

## Source correspondence

Corresponds to `arXiv:2410.03144v1` (`boxdimfifa.tex`), Section 3
(`\label{2401s3}`, lines 135–236): Equations `\label{0702e1}`, `\label{1324e2}`, Lemma 3.1
(`\label{1706r1}`, equation `\label{11324e1}`), Theorem 3.1 (`\label{306t1}`), Corollary 3.1
(`\label{2101e1}`), Proposition 3.1 (`\label{167p1}`, equation `\label{47e4}`), Theorem 3.2,
Lemma 3.2, and Proposition 3.2 (equations `\label{0702e2}`, `\label{0702e11}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_03144

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

local notation:1024 "Euc " m:1024 => EuclideanSpace ℝ (Fin m)

/-! ### Section 3.1: Nodes, Norms, Fiber Maps, Join-Up, and the Read–Bajraktarević Operator -/

section SetupAndNorms

/-- Self-covering $\bigcup_i l_i(K) = K$ implies that every branch $l_i$ maps $K$ into $K$. -/
lemma mapsTo_of_iUnion_image_eq {X ι : Type*} {K : Set X} {l : ι → X → X}
    (hcov : (⋃ i : ι, l i '' K) = K) (i : ι) : MapsTo (l i) K K := fun _ hx ↦
  hcov ▸ mem_iUnion.mpr ⟨i, mem_image_of_mem (l i) hx⟩

variable {m : ℕ} {K V₀ : Set (Euc m)} {ι : Type*}

/-- First-level interpolation node set $V := \bigcup_{i \in \iota} l_i(V_0)$. -/
def interpNodes (l : ι → Euc m → Euc m) (V₀ : Set (Euc m)) : Set (Euc m) := ⋃ i : ι, l i '' V₀
lemma interpNodes_def (l : ι → Euc m → Euc m) (V₀ : Set (Euc m)) :
    interpNodes l V₀ = ⋃ i : ι, l i '' V₀ := rfl
@[simp, grind =] lemma mem_interpNodes_iff {l : ι → Euc m → Euc m} {y : Euc m} :
    y ∈ interpNodes l V₀ ↔ ∃ i : ι, ∃ x ∈ V₀, l i x = y := by simp [interpNodes]
lemma image_subset_interpNodes (l : ι → Euc m → Euc m) (V₀ : Set (Euc m)) (i : ι) :
    l i '' V₀ ⊆ interpNodes l V₀ := subset_iUnion (fun j ↦ l j '' V₀) i

/-- If $V_0 \subseteq K$ and each $l_i$ maps $K$ into $K$, then $V \subseteq K$. -/
theorem interpNodes_subset_of_mapsTo {l : ι → Euc m → Euc m} (hV₀ : V₀ ⊆ K)
    (hl : ∀ i : ι, MapsTo (l i) K K) : interpNodes l V₀ ⊆ K :=
  iUnion_subset fun i ↦ (image_mono hV₀).trans (hl i).image_subset

/-- If $V_0 \subseteq K$ and $\bigcup_i l_i(K) = K$, then $V \subseteq K$. -/
theorem interpNodes_subset_of_iUnion_eq {l : ι → Euc m → Euc m} (hV₀ : V₀ ⊆ K)
    (hcov : (⋃ i : ι, l i '' K) = K) : interpNodes l V₀ ⊆ K :=
  interpNodes_subset_of_mapsTo hV₀ (mapsTo_of_iUnion_image_eq hcov)

/-- When $\iota$ and $V_0$ are finite, `interpNodes l V₀` is finite. -/
theorem finite_interpNodes [Finite ι] (l : ι → Euc m → Euc m) (hV₀ : V₀.Finite) :
    (interpNodes l V₀).Finite := finite_iUnion fun i ↦ hV₀.image (l i)

/-- Maximum vertical scaling norm $\|s\|_\infty := \max_{i \in \iota} \|s_i\|_\infty$. -/
noncomputable def maxScaleNorm [CompactSpace K] [Fintype ι] [Nonempty ι] (s : ι → C(K, ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖s i‖
lemma maxScaleNorm_def [CompactSpace K] [Fintype ι] [Nonempty ι] (s : ι → C(K, ℝ)) :
    maxScaleNorm s = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖s i‖ := rfl
lemma norm_le_maxScaleNorm [CompactSpace K] [Fintype ι] [Nonempty ι] (s : ι → C(K, ℝ)) (i : ι) :
    ‖s i‖ ≤ maxScaleNorm s := Finset.le_sup' (fun j ↦ ‖s j‖) (Finset.mem_univ i)
lemma abs_apply_le_maxScaleNorm [CompactSpace K] [Fintype ι] [Nonempty ι]
    (s : ι → C(K, ℝ)) (i : ι) (x : K) : |s i x| ≤ maxScaleNorm s := by
  simpa only [Real.norm_eq_abs] using ((s i).norm_coe_le_norm x).trans (norm_le_maxScaleNorm s i)
lemma maxScaleNorm_nonneg [CompactSpace K] [Fintype ι] [Nonempty ι] (s : ι → C(K, ℝ)) :
    0 ≤ maxScaleNorm s :=
  let ⟨i₀⟩ := ‹Nonempty ι›; (norm_nonneg (s i₀)).trans (norm_le_maxScaleNorm s i₀)
@[simp, grind =] lemma maxScaleNorm_lt_one_iff [CompactSpace K] [Fintype ι] [Nonempty ι]
    {s : ι → C(K, ℝ)} : maxScaleNorm s < 1 ↔ ∀ i : ι, ‖s i‖ < 1 := by simp [maxScaleNorm]

/-- Maximum vertical offset norm $\max_{i \in \iota} \|q_i\|_\infty$. -/
noncomputable def maxOffsetNorm [CompactSpace K] [Fintype ι] [Nonempty ι] (q : ι → C(K, ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖q i‖
lemma maxOffsetNorm_def [CompactSpace K] [Fintype ι] [Nonempty ι] (q : ι → C(K, ℝ)) :
    maxOffsetNorm q = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖q i‖ := rfl
lemma norm_le_maxOffsetNorm [CompactSpace K] [Fintype ι] [Nonempty ι] (q : ι → C(K, ℝ)) (i : ι) :
    ‖q i‖ ≤ maxOffsetNorm q := Finset.le_sup' (fun j ↦ ‖q j‖) (Finset.mem_univ i)
lemma abs_apply_le_maxOffsetNorm [CompactSpace K] [Fintype ι] [Nonempty ι]
    (q : ι → C(K, ℝ)) (i : ι) (x : K) : |q i x| ≤ maxOffsetNorm q := by
  simpa only [Real.norm_eq_abs] using ((q i).norm_coe_le_norm x).trans (norm_le_maxOffsetNorm q i)
lemma maxOffsetNorm_nonneg [CompactSpace K] [Fintype ι] [Nonempty ι] (q : ι → C(K, ℝ)) :
    0 ≤ maxOffsetNorm q :=
  let ⟨i₀⟩ := ‹Nonempty ι›; (norm_nonneg (q i₀)).trans (norm_le_maxOffsetNorm q i₀)

/-- Vertical height bound $M := \frac{\max_{i \in \iota} \|q_i\|_\infty}{1 - \|s\|_\infty}$. -/
noncomputable def fifHeightBound [CompactSpace K] [Fintype ι] [Nonempty ι]
    (s q : ι → C(K, ℝ)) : ℝ := maxOffsetNorm q / (1 - maxScaleNorm s)
lemma fifHeightBound_def [CompactSpace K] [Fintype ι] [Nonempty ι] (s q : ι → C(K, ℝ)) :
    fifHeightBound s q = maxOffsetNorm q / (1 - maxScaleNorm s) := rfl
lemma fifHeightBound_nonneg [CompactSpace K] [Fintype ι] [Nonempty ι] {s : ι → C(K, ℝ)}
    (q : ι → C(K, ℝ)) (hs : maxScaleNorm s < 1) : 0 ≤ fifHeightBound s q :=
  div_nonneg (maxOffsetNorm_nonneg q) (sub_nonneg.mpr hs.le)
lemma maxScaleNorm_mul_fifHeightBound_add [CompactSpace K] [Fintype ι] [Nonempty ι]
    {s : ι → C(K, ℝ)} (q : ι → C(K, ℝ)) (hs : maxScaleNorm s < 1) :
    maxScaleNorm s * fifHeightBound s q + maxOffsetNorm q = fifHeightBound s q := by
  have hpos : 0 < 1 - maxScaleNorm s := sub_pos.mpr hs
  rw [fifHeightBound_def]; field_simp [hpos.ne']; ring

/-- Vertical fiber map $g_i(x, z) = s_i(x) z + q_i(x)$ on $K \times \mathbb{R}$. -/
def verticalMap (s q : ι → C(K, ℝ)) (i : ι) (x : K) (z : ℝ) : ℝ := s i x * z + q i x
lemma verticalMap_def (s q : ι → C(K, ℝ)) (i : ι) :
    verticalMap s q i = fun (x : K) (z : ℝ) ↦ s i x * z + q i x := rfl
@[simp, grind =] lemma verticalMap_apply (s q : ι → C(K, ℝ)) (i : ι) (x : K) (z : ℝ) :
    verticalMap s q i x z = s i x * z + q i x := rfl
@[fun_prop] lemma continuous_verticalMap (s q : ι → C(K, ℝ)) (i : ι) :
    Continuous (fun p : K × ℝ ↦ verticalMap s q i p.1 p.2) :=
  (((s i).continuous.comp continuous_fst).mul continuous_snd).add
    ((q i).continuous.comp continuous_fst)
lemma verticalMap_sub_verticalMap (s q : ι → C(K, ℝ)) (i : ι) (x : K) (z₁ z₂ : ℝ) :
    verticalMap s q i x z₁ - verticalMap s q i x z₂ = s i x * (z₁ - z₂) := by
  simp only [verticalMap_apply]; ring

/-- Join-up condition $q_i(k) = p(l_i(k)) - s_i(k) p(k)$ for $k \in K \cap V_0$. -/
def IsJoinUp (K : Set (Euc m)) (l : ι → Euc m → Euc m) (V₀ : Set (Euc m)) (p : Euc m → ℝ)
    (s q : ι → C(K, ℝ)) : Prop :=
  ∀ (i : ι) (x : K), x.1 ∈ V₀ → q i x = p (l i x.1) - s i x * p x.1
lemma isJoinUp_def (K : Set (Euc m)) (l : ι → Euc m → Euc m) (V₀ : Set (Euc m)) (p : Euc m → ℝ)
    (s q : ι → C(K, ℝ)) :
    IsJoinUp K l V₀ p s q = ∀ (i : ι) (x : K), x.1 ∈ V₀ → q i x = p (l i x.1) - s i x * p x.1 := rfl
@[simp, grind =] lemma isJoinUp_iff {l : ι → Euc m → Euc m} {p : Euc m → ℝ} {s q : ι → C(K, ℝ)} :
    IsJoinUp K l V₀ p s q ↔
      ∀ (i : ι) (x : K), x.1 ∈ V₀ → q i x = p (l i x.1) - s i x * p x.1 := Iff.rfl
lemma IsJoinUp.verticalMap_eq {l : ι → Euc m → Euc m} {p : Euc m → ℝ} {s q : ι → C(K, ℝ)}
    (hjoin : IsJoinUp K l V₀ p s q) (i : ι) (x : K) (hx : x.1 ∈ V₀) :
    verticalMap s q i x (p x.1) = p (l i x.1) := by rw [verticalMap_apply, hjoin i x hx]; ring

private lemma exists_continuousMap_eq_on_finite (K : Set (Euc m)) (hV₀ : V₀.Finite) (g : K → ℝ) :
    ∃ f : C(K, ℝ), ∀ x : K, x.1 ∈ V₀ → f x = g x := by
  let S : Set K := (Subtype.val : K → Euc m) ⁻¹' V₀
  have hS_closed : IsClosed S := hV₀.isClosed.preimage continuous_subtype_val
  have : Finite S := (hV₀.preimage Subtype.val_injective.injOn).to_subtype
  have : DiscreteTopology S := Finite.instDiscreteTopology
  rcases ContinuousMap.exists_restrict_eq hS_closed ⟨fun y : S ↦ g y.1,
    continuous_of_discreteTopology⟩ with ⟨f, hf⟩
  exact ⟨f, fun x hx ↦ congr_arg (fun h : C(S, ℝ) ↦ h ⟨x, hx⟩) hf⟩

/-- Existence of continuous join-up offsets $q : \iota \to C(K, \mathbb{R})$ for finite $V_0$. -/
theorem exists_joinUp_offsets (K : Set (Euc m)) (l : ι → Euc m → Euc m) (hV₀ : V₀.Finite)
    (p : Euc m → ℝ) (s : ι → C(K, ℝ)) : ∃ q : ι → C(K, ℝ), IsJoinUp K l V₀ p s q := by
  choose q hq using fun i : ι ↦
    exists_continuousMap_eq_on_finite K hV₀ fun x ↦ p (l i x.1) - s i x * p x.1
  exact ⟨q, hq⟩

end SetupAndNorms

/-! ### Graph Cylinder Domain, Skew-Product IFS, Interpolation Spaces, and RB Operator -/

section GraphDomainAndRBOperator

variable {m : ℕ} {K V₀ : Set (Euc m)} {ι : Type*}

/-- Euclidean graph cylinder $(K \times \mathbb{R}, \|\cdot\|_2)$, modeled as `WithLp 2 (K × ℝ)`. -/
abbrev GraphDomain (K : Set (Euc m)) := WithLp 2 (K × ℝ)

/-- Any closed subset $K \subseteq \mathbb{R}^m$ induces a complete `GraphDomain K`. -/
theorem completeSpace_graphDomain_of_isClosed (hK : IsClosed K) : CompleteSpace (GraphDomain K) :=
  by have : CompleteSpace K := hK.completeSpace_coe; infer_instance

/-- Any compact subset $K \subseteq \mathbb{R}^m$ induces a complete `GraphDomain K`. -/
theorem completeSpace_graphDomain_of_isCompact (hK : IsCompact K) : CompleteSpace (GraphDomain K) :=
  completeSpace_graphDomain_of_isClosed hK.isClosed

lemma nonempty_graphDomain (hK : K.Nonempty) : Nonempty (GraphDomain K) :=
  let ⟨x, hx⟩ := hK; ⟨WithLp.toLp 2 (⟨x, hx⟩, 0)⟩

/-- Isometric embedding $(K \times \mathbb{R}, \|\cdot\|_2) \hookrightarrow \mathrm{GraphSpace}$. -/
def graphDomainEmbedding (K : Set (Euc m)) : GraphDomain K → GraphSpace m :=
  WithLp.map 2 (Prod.map (Subtype.val : K → Euc m) id)
lemma graphDomainEmbedding_def (K : Set (Euc m)) :
    graphDomainEmbedding K = WithLp.map 2 (Prod.map (Subtype.val : K → Euc m) id) := rfl
@[simp, grind =] lemma graphDomainEmbedding_toLp (K : Set (Euc m)) (x : K) (z : ℝ) :
    graphDomainEmbedding K (WithLp.toLp 2 (x, z)) = WithLp.toLp 2 (x.1, z) := rfl
@[simp, grind =] lemma graphDomainEmbedding_fst (K : Set (Euc m)) (w : GraphDomain K) :
    (graphDomainEmbedding K w).fst = w.fst.1 := rfl
@[simp, grind =] lemma graphDomainEmbedding_snd (K : Set (Euc m)) (w : GraphDomain K) :
    (graphDomainEmbedding K w).snd = w.snd := rfl

/-- The canonical embedding `graphDomainEmbedding K` into `GraphSpace m` is an isometry. -/
theorem isometry_graphDomainEmbedding (K : Set (Euc m)) : Isometry (graphDomainEmbedding K) :=
  isometry_subtype_coe.withLpProdMap 2 isometry_id
@[fun_prop] lemma continuous_graphDomainEmbedding (K : Set (Euc m)) :
    Continuous (graphDomainEmbedding K) := (isometry_graphDomainEmbedding K).continuous
lemma injective_graphDomainEmbedding (K : Set (Euc m)) :
    Function.Injective (graphDomainEmbedding K) := (isometry_graphDomainEmbedding K).injective

/-- Skew-product IFS branch $f_i(x, z) = (l_i(x), g_i(x, z))$ on `GraphDomain K`. -/
def fifIFSMap (l : ι → Euc m → Euc m) (hlK : ∀ i : ι, MapsTo (l i) K K) (s q : ι → C(K, ℝ))
    (i : ι) (w : GraphDomain K) : GraphDomain K :=
  WithLp.toLp 2 (⟨l i w.fst.1, hlK i w.fst.2⟩, verticalMap s q i w.fst w.snd)
lemma fifIFSMap_def (l : ι → Euc m → Euc m) (hlK : ∀ i : ι, MapsTo (l i) K K) (s q : ι → C(K, ℝ))
    (i : ι) (w : GraphDomain K) : fifIFSMap l hlK s q i w =
      WithLp.toLp 2 (⟨l i w.fst.1, hlK i w.fst.2⟩, verticalMap s q i w.fst w.snd) := rfl
@[simp, grind =] lemma fifIFSMap_toLp (l : ι → Euc m → Euc m) (hlK : ∀ i : ι, MapsTo (l i) K K)
    (s q : ι → C(K, ℝ)) (i : ι) (x : K) (z : ℝ) :
    fifIFSMap l hlK s q i (WithLp.toLp 2 (x, z)) =
      WithLp.toLp 2 (⟨l i x.1, hlK i x.2⟩, verticalMap s q i x z) := rfl
@[simp, grind =] lemma fifIFSMap_fst_coe (l : ι → Euc m → Euc m) (hlK : ∀ i : ι, MapsTo (l i) K K)
    (s q : ι → C(K, ℝ)) (i : ι) (w : GraphDomain K) :
    (fifIFSMap l hlK s q i w).fst.1 = l i w.fst.1 := rfl
@[simp, grind =] lemma fifIFSMap_snd (l : ι → Euc m → Euc m) (hlK : ∀ i : ι, MapsTo (l i) K K)
    (s q : ι → C(K, ℝ)) (i : ι) (w : GraphDomain K) :
    (fifIFSMap l hlK s q i w).snd = verticalMap s q i w.fst w.snd := rfl

/-- Continuity of the skew-product branch `fifIFSMap` when each $l_i$ is continuous. -/
theorem continuous_fifIFSMap {l : ι → Euc m → Euc m} (hlK : ∀ i : ι, MapsTo (l i) K K)
    (hl_cont : ∀ i : ι, Continuous (l i)) (s q : ι → C(K, ℝ)) (i : ι) :
    Continuous (fifIFSMap l hlK s q i) := by
  have hfst : Continuous (fun w : GraphDomain K ↦ (⟨l i w.fst.1, hlK i w.fst.2⟩ : K)) :=
    Continuous.subtype_mk
      ((hl_cont i).comp (continuous_subtype_val.comp (WithLp.continuous_fst 2 K ℝ)))
      fun w ↦ hlK i w.fst.2
  have hsnd : Continuous (fun w : GraphDomain K ↦ verticalMap s q i w.fst w.snd) :=
    (continuous_verticalMap s q i).comp
      ((WithLp.continuous_fst 2 K ℝ).prodMk (WithLp.continuous_snd 2 K ℝ))
  exact (WithLp.prod_continuous_toLp 2 K ℝ).comp (hfst.prodMk hsnd)

/-- Boundary space $\mathcal{C}^* := \{f \in C(K, \mathbb{R}) \mid f|_{V_0} = p|_{V_0}\}$. -/
def interpSpaceV0 (K V₀ : Set (Euc m)) (p : Euc m → ℝ) : Set C(K, ℝ) :=
  {f : C(K, ℝ) | ∀ x : K, x.1 ∈ V₀ → f x = p x.1}
lemma interpSpaceV0_def (K V₀ : Set (Euc m)) (p : Euc m → ℝ) :
    interpSpaceV0 K V₀ p = {f : C(K, ℝ) | ∀ x : K, x.1 ∈ V₀ → f x = p x.1} := rfl
@[simp, grind =] lemma mem_interpSpaceV0_iff {p : Euc m → ℝ} {f : C(K, ℝ)} :
    f ∈ interpSpaceV0 K V₀ p ↔ ∀ x : K, x.1 ∈ V₀ → f x = p x.1 := Iff.rfl

/-- The boundary interpolation space $\mathcal{C}^*$ is closed in $C(K, \mathbb{R})$. -/
theorem isClosed_interpSpaceV0 (K V₀ : Set (Euc m)) (p : Euc m → ℝ) :
    IsClosed (interpSpaceV0 K V₀ p) := by
  have heq : interpSpaceV0 K V₀ p = ⋂ (x : K) (_ : x.1 ∈ V₀), {f : C(K, ℝ) | f x = p x.1} := by
    ext f; simp
  rw [heq]; exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_eval_const x) continuous_const

/-- Completeness of $\mathcal{C}^* = \mathrm{interpSpaceV0}\,K\,V_0\,p$ as a closed subspace. -/
instance instCompleteSpaceInterpSpaceV0 (K V₀ : Set (Euc m)) (p : Euc m → ℝ) :
    CompleteSpace (interpSpaceV0 K V₀ p) := (isClosed_interpSpaceV0 K V₀ p).completeSpace_coe

/-- For finite $V_0$, $\mathcal{C}^*$ is nonempty by Tietze extension. -/
theorem nonempty_interpSpaceV0 (K : Set (Euc m)) (hV₀ : V₀.Finite) (p : Euc m → ℝ) :
    (interpSpaceV0 K V₀ p).Nonempty := exists_continuousMap_eq_on_finite K hV₀ fun x ↦ p x.1

/-- Node interpolation space $\mathcal{C}^{**} := \{f \in C(K, \mathbb{R}) \mid f|_V = p|_V\}$. -/
def interpSpaceV (K : Set (Euc m)) (l : ι → Euc m → Euc m) (V₀ : Set (Euc m)) (p : Euc m → ℝ) :
    Set C(K, ℝ) := {f : C(K, ℝ) | ∀ x : K, x.1 ∈ interpNodes l V₀ → f x = p x.1}
lemma interpSpaceV_def (K : Set (Euc m)) (l : ι → Euc m → Euc m) (V₀ : Set (Euc m))
    (p : Euc m → ℝ) :
    interpSpaceV K l V₀ p = {f : C(K, ℝ) | ∀ x : K, x.1 ∈ interpNodes l V₀ → f x = p x.1} := rfl
@[simp, grind =] lemma mem_interpSpaceV_iff {l : ι → Euc m → Euc m} {p : Euc m → ℝ} {f : C(K, ℝ)} :
    f ∈ interpSpaceV K l V₀ p ↔ ∀ x : K, x.1 ∈ interpNodes l V₀ → f x = p x.1 := Iff.rfl

/-- The node interpolation space $\mathcal{C}^{**}$ is closed in $C(K, \mathbb{R})$. -/
theorem isClosed_interpSpaceV (K : Set (Euc m)) (l : ι → Euc m → Euc m) (V₀ : Set (Euc m))
    (p : Euc m → ℝ) : IsClosed (interpSpaceV K l V₀ p) :=
  isClosed_interpSpaceV0 K (interpNodes l V₀) p

/-- Overlap compatibility predicate for the Read–Bajraktarević operator on $\mathcal{C}^*$. -/
def IsRBWellDefined (K : Set (Euc m)) (l : ι → Euc m → Euc m) (V₀ : Set (Euc m)) (p : Euc m → ℝ)
    (s q : ι → C(K, ℝ)) : Prop :=
  ∀ f ∈ interpSpaceV0 K V₀ p, ∀ (i j : ι) (x₁ x₂ : K),
    l i x₁.1 = l j x₂.1 → verticalMap s q i x₁ (f x₁) = verticalMap s q j x₂ (f x₂)
lemma isRBWellDefined_def (K : Set (Euc m)) (l : ι → Euc m → Euc m) (V₀ : Set (Euc m))
    (p : Euc m → ℝ) (s q : ι → C(K, ℝ)) :
    IsRBWellDefined K l V₀ p s q = (∀ f ∈ interpSpaceV0 K V₀ p, ∀ (i j : ι) (x₁ x₂ : K),
      l i x₁.1 = l j x₂.1 → verticalMap s q i x₁ (f x₁) = verticalMap s q j x₂ (f x₂)) := rfl
@[simp, grind =] lemma isRBWellDefined_iff {l : ι → Euc m → Euc m} {p : Euc m → ℝ}
    {s q : ι → C(K, ℝ)} : IsRBWellDefined K l V₀ p s q ↔
      ∀ f ∈ interpSpaceV0 K V₀ p, ∀ (i j : ι) (x₁ x₂ : K),
        l i x₁.1 = l j x₂.1 → verticalMap s q i x₁ (f x₁) = verticalMap s q j x₂ (f x₂) := Iff.rfl

lemma exists_continuous_rbOperator [CompactSpace K] [Finite ι] {l : ι → Euc m → Euc m}
    {p : Euc m → ℝ} {s q : ι → C(K, ℝ)} (hcov : (⋃ i : ι, l i '' K) = K)
    (hl_cont : ∀ i : ι, Continuous (l i)) (hl_inj : ∀ i : ι, Set.InjOn (l i) K)
    (hwd : IsRBWellDefined K l V₀ p s q) (f : interpSpaceV0 K V₀ p) :
    ∃ g : C(K, ℝ), ∀ (i : ι) (x : K) (hx : l i x.1 ∈ K),
      g ⟨l i x.1, hx⟩ = verticalMap s q i x (f.1 x) := by
  classical
  let bSub : ι → K → K := fun i x ↦ ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩
  have hb_cont : ∀ i : ι, Continuous (bSub i) :=
    fun i ↦ Continuous.subtype_mk ((hl_cont i).comp continuous_subtype_val) _
  have hb_inj : ∀ i : ι, Function.Injective (bSub i) :=
    fun i x₁ x₂ h ↦ Subtype.ext (hl_inj i x₁.2 x₂.2 (congr_arg Subtype.val h))
  let e : ∀ i : ι, K ≃ₜ Set.range (bSub i) := fun i ↦
    have hrf : Continuous (Equiv.ofInjective (bSub i) (hb_inj i)) := (hb_cont i).rangeFactorization
    hrf.homeoOfEquivCompactToT2
  let loc : ι → K → ℝ := fun i y ↦
    if hy : y ∈ Set.range (bSub i) then verticalMap s q i ((e i).symm ⟨y, hy⟩)
      (f.1 ((e i).symm ⟨y, hy⟩)) else 0
  have hloc_apply : ∀ (i : ι) (x : K), loc i (bSub i x) = verticalMap s q i x (f.1 x) := by
    intro i x; dsimp only [loc]; split_ifs with hmem
    · have hsymm : (e i).symm ⟨bSub i x, hmem⟩ = x :=
        (Equiv.ofInjective (bSub i) (hb_inj i)).symm_apply_apply x
      rw [hsymm]
    · exact (hmem ⟨x, rfl⟩).elim
  have hclosed : ∀ i : ι, IsClosed (Set.range (bSub i)) :=
    fun i ↦ (isCompact_range (hb_cont i)).isClosed
  have hiUnion : (⋃ i : ι, Set.range (bSub i)) = Set.univ := by
    ext y; simp only [mem_iUnion, mem_range, mem_univ, iff_true]
    have hyK : y.1 ∈ ⋃ i : ι, l i '' K := hcov.symm ▸ y.2
    rcases mem_iUnion.mp hyK with ⟨i, x, hxK, hxy⟩; exact ⟨i, ⟨x, hxK⟩, Subtype.ext hxy⟩
  have hover : ∀ ⦃i j : ι⦄ ⦃y : K⦄,
      y ∈ Set.range (bSub i) → y ∈ Set.range (bSub j) → loc i y = loc j y := by
    rintro i j _ ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
    have hy₂ := hloc_apply j x₂; rw [hx₂] at hy₂; rw [hloc_apply, hy₂]
    exact hwd f.1 f.2 i j x₁ x₂ (congr_arg Subtype.val hx₂).symm
  have hg_cont : ∀ i : ι, ContinuousOn (loc i) (Set.range (bSub i)) := fun i ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestr : (Set.range (bSub i)).domRestrict (loc i) =
        fun z : Set.range (bSub i) ↦ verticalMap s q i ((e i).symm z) (f.1 ((e i).symm z)) := by
      ext z; change loc i z.1 = _; dsimp only [loc]; split_ifs with hz
      · rfl
      · exact (hz z.2).elim
    rw [hrestr]; exact (continuous_verticalMap s q i).comp
      ((e i).symm.continuous.prodMk (f.1.continuous.comp (e i).symm.continuous))
  refine ⟨⟨Set.piecewiseCover (fun i ↦ Set.range (bSub i)) loc 0,
    Set.continuous_piecewiseCover_of_iUnion_eq_univ hclosed hiUnion hover hg_cont⟩, fun i x hx ↦ ?_⟩
  change Set.piecewiseCover (fun j ↦ Set.range (bSub j)) loc 0 (bSub i x) = _
  rw [Set.piecewiseCover_of_mem (f₀ := 0) hover ⟨x, rfl⟩, hloc_apply]

/-- The Read–Bajraktarević operator $T : \mathcal{C}^* \to C(K, \mathbb{R})$ defined by
$T(f)(l_i(x)) = g_i(x, f(x))$ across $\{l_i(K)\}_{i \in \iota}$. -/
noncomputable def rbOperator [CompactSpace K] [Finite ι] {l : ι → Euc m → Euc m} {p : Euc m → ℝ}
    {s q : ι → C(K, ℝ)} (hcov : (⋃ i : ι, l i '' K) = K) (hl_cont : ∀ i : ι, Continuous (l i))
    (hl_inj : ∀ i : ι, Set.InjOn (l i) K) (hwd : IsRBWellDefined K l V₀ p s q)
    (f : interpSpaceV0 K V₀ p) : C(K, ℝ) :=
  (exists_continuous_rbOperator hcov hl_cont hl_inj hwd f).choose
@[simp, grind =] theorem rbOperator_apply_branch [CompactSpace K] [Finite ι] {l : ι → Euc m → Euc m}
    {p : Euc m → ℝ} {s q : ι → C(K, ℝ)} (hcov : (⋃ i : ι, l i '' K) = K)
    (hl_cont : ∀ i : ι, Continuous (l i)) (hl_inj : ∀ i : ι, Set.InjOn (l i) K)
    (hwd : IsRBWellDefined K l V₀ p s q) (f : interpSpaceV0 K V₀ p) (i : ι) (x : K)
    (hx : l i x.1 ∈ K) :
    rbOperator hcov hl_cont hl_inj hwd f ⟨l i x.1, hx⟩ = verticalMap s q i x (f.1 x) :=
  (exists_continuous_rbOperator hcov hl_cont hl_inj hwd f).choose_spec i x hx

/-- Exact characterization of well-definedness of $T : \mathcal{C}^* \to C(K, \mathbb{R})$. -/
theorem exists_rbOperator_iff_isRBWellDefined [CompactSpace K] [Finite ι] {l : ι → Euc m → Euc m}
    {p : Euc m → ℝ} {s q : ι → C(K, ℝ)} (hcov : (⋃ i : ι, l i '' K) = K)
    (hl_cont : ∀ i : ι, Continuous (l i)) (hl_inj : ∀ i : ι, Set.InjOn (l i) K) :
    (∃ T : interpSpaceV0 K V₀ p → C(K, ℝ),
      ∀ (f : interpSpaceV0 K V₀ p) (i : ι) (x : K),
        T f ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = verticalMap s q i x (f.1 x)) ↔
      IsRBWellDefined K l V₀ p s q := by
  refine ⟨fun ⟨T, hT⟩ f hf i j x₁ x₂ hlij ↦ ?_, fun hwd ↦ ⟨rbOperator hcov hl_cont hl_inj hwd,
    fun f i x ↦ rbOperator_apply_branch hcov hl_cont hl_inj hwd f i x _⟩⟩
  have hsub : (⟨l i x₁.1, mapsTo_of_iUnion_image_eq hcov i x₁.2⟩ : K) =
      ⟨l j x₂.1, mapsTo_of_iUnion_image_eq hcov j x₂.2⟩ := Subtype.ext hlij
  rw [← hT ⟨f, hf⟩ i x₁, hsub, hT ⟨f, hf⟩ j x₂]

end GraphDomainAndRBOperator

/-! ### Section 3.2: Contraction of $T$, Existence and Uniqueness of FIF, and Graph Attractor -/

section CoreFIFTheory

variable {m : ℕ} {K V₀ : Set (Euc m)} {ι : Type*} {l : ι → Euc m → Euc m} {p : Euc m → ℝ}
  {s q : ι → C(K, ℝ)}

/-- Inclusion $T(\mathcal{C}^*) \subseteq \mathcal{C}^{**}$ under `IsJoinUp`. -/
theorem rbOperator_mem_interpSpaceV [CompactSpace K] [Finite ι] (hcov : (⋃ i : ι, l i '' K) = K)
    (hl_cont : ∀ i : ι, Continuous (l i)) (hl_inj : ∀ i : ι, Set.InjOn (l i) K)
    (hwd : IsRBWellDefined K l V₀ p s q) (hV₀K : V₀ ⊆ K) (hjoin : IsJoinUp K l V₀ p s q)
    (f : interpSpaceV0 K V₀ p) : rbOperator hcov hl_cont hl_inj hwd f ∈ interpSpaceV K l V₀ p := by
  intro y hy; rcases mem_interpNodes_iff.mp hy with ⟨i, v, hvV₀, hlv⟩
  let x : K := ⟨v, hV₀K hvV₀⟩
  have hy_eq : y = ⟨l i x.1, hlv.symm ▸ y.2⟩ := Subtype.ext hlv.symm
  rw [hy_eq, rbOperator_apply_branch hcov hl_cont hl_inj hwd f i x _, f.2 x hvV₀,
    hjoin.verticalMap_eq i x hvV₀]

/-- Inclusion $\mathcal{C}^{**} \subseteq \mathcal{C}^*$ when $V_0 \subseteq V$. -/
theorem interpSpaceV_subset_interpSpaceV0 (hV₀V : V₀ ⊆ interpNodes l V₀) :
    interpSpaceV K l V₀ p ⊆ interpSpaceV0 K V₀ p := fun _ hf x hx ↦ hf x (hV₀V hx)

/-- Restricted Read–Bajraktarević self-map $T : \mathcal{C}^* \to \mathcal{C}^*$. -/
noncomputable def rbSelfMap [CompactSpace K] [Finite ι] (hcov : (⋃ i : ι, l i '' K) = K)
    (hl_cont : ∀ i : ι, Continuous (l i)) (hl_inj : ∀ i : ι, Set.InjOn (l i) K) (hV₀K : V₀ ⊆ K)
    (hV₀V : V₀ ⊆ interpNodes l V₀) (hjoin : IsJoinUp K l V₀ p s q)
    (hwd : IsRBWellDefined K l V₀ p s q) (f : interpSpaceV0 K V₀ p) : interpSpaceV0 K V₀ p :=
  ⟨rbOperator hcov hl_cont hl_inj hwd f, interpSpaceV_subset_interpSpaceV0 hV₀V
    (rbOperator_mem_interpSpaceV hcov hl_cont hl_inj hwd hV₀K hjoin f)⟩
lemma rbSelfMap_def [CompactSpace K] [Finite ι] (hcov : (⋃ i : ι, l i '' K) = K)
    (hl_cont : ∀ i : ι, Continuous (l i)) (hl_inj : ∀ i : ι, Set.InjOn (l i) K) (hV₀K : V₀ ⊆ K)
    (hV₀V : V₀ ⊆ interpNodes l V₀) (hjoin : IsJoinUp K l V₀ p s q)
    (hwd : IsRBWellDefined K l V₀ p s q) (f : interpSpaceV0 K V₀ p) :
    (rbSelfMap hcov hl_cont hl_inj hV₀K hV₀V hjoin hwd f).1 =
      rbOperator hcov hl_cont hl_inj hwd f := rfl
@[simp, grind =] lemma coe_rbSelfMap [CompactSpace K] [Finite ι] (hcov : (⋃ i : ι, l i '' K) = K)
    (hl_cont : ∀ i : ι, Continuous (l i)) (hl_inj : ∀ i : ι, Set.InjOn (l i) K) (hV₀K : V₀ ⊆ K)
    (hV₀V : V₀ ⊆ interpNodes l V₀) (hjoin : IsJoinUp K l V₀ p s q)
    (hwd : IsRBWellDefined K l V₀ p s q) (f : interpSpaceV0 K V₀ p) :
    ((rbSelfMap hcov hl_cont hl_inj hV₀K hV₀V hjoin hwd f : interpSpaceV0 K V₀ p) : C(K, ℝ)) =
      rbOperator hcov hl_cont hl_inj hwd f := rfl

private lemma dist_le_maxScaleNorm_mul_of_branch [CompactSpace K] [Fintype ι] [Nonempty ι]
    (hcov : (⋃ i : ι, l i '' K) = K) {g₁ g₂ f₁ f₂ : C(K, ℝ)}
    (hg₁ : ∀ (i : ι) (x : K),
      g₁ ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = verticalMap s q i x (f₁ x))
    (hg₂ : ∀ (i : ι) (x : K),
      g₂ ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = verticalMap s q i x (f₂ x)) :
    dist g₁ g₂ ≤ maxScaleNorm s * dist f₁ f₂ := by
  refine (ContinuousMap.dist_le (mul_nonneg (maxScaleNorm_nonneg s) dist_nonneg)).mpr fun y ↦ ?_
  have hyK : y.1 ∈ ⋃ i : ι, l i '' K := hcov.symm ▸ y.2
  rcases mem_iUnion.mp hyK with ⟨i, x₀, hx₀, hlx⟩
  let x : K := ⟨x₀, hx₀⟩
  have hy : y = ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ := Subtype.ext hlx.symm
  rw [hy, hg₁ i x, hg₂ i x, Real.dist_eq, verticalMap_sub_verticalMap, abs_mul]
  exact mul_le_mul (abs_apply_le_maxScaleNorm s i x)
    (by simpa only [Real.dist_eq] using ContinuousMap.dist_apply_le_dist x (f := f₁) (g := f₂))
    (abs_nonneg _) (maxScaleNorm_nonneg s)

/-- Uniform Lipschitz bound $\|T(f_1) - T(f_2)\|_\infty \le \|s\|_\infty \|f_1 - f_2\|_\infty$. -/
theorem dist_rbOperator_le [CompactSpace K] [Fintype ι] [Nonempty ι]
    (hcov : (⋃ i : ι, l i '' K) = K) (hl_cont : ∀ i : ι, Continuous (l i))
    (hl_inj : ∀ i : ι, Set.InjOn (l i) K) (hwd : IsRBWellDefined K l V₀ p s q)
    (f₁ f₂ : interpSpaceV0 K V₀ p) :
    dist (rbOperator hcov hl_cont hl_inj hwd f₁) (rbOperator hcov hl_cont hl_inj hwd f₂) ≤
      maxScaleNorm s * dist f₁ f₂ :=
  dist_le_maxScaleNorm_mul_of_branch hcov
    (fun i x ↦ rbOperator_apply_branch hcov hl_cont hl_inj hwd f₁ i x _)
    (fun i x ↦ rbOperator_apply_branch hcov hl_cont hl_inj hwd f₂ i x _)

/-- When $\|s\|_\infty < 1$, `rbSelfMap` is a contraction with factor `maxScaleNorm s`. -/
theorem isContractionWith_rbSelfMap [CompactSpace K] [Fintype ι] [Nonempty ι]
    (hcov : (⋃ i : ι, l i '' K) = K) (hl_cont : ∀ i : ι, Continuous (l i))
    (hl_inj : ∀ i : ι, Set.InjOn (l i) K) (hV₀K : V₀ ⊆ K) (hV₀V : V₀ ⊆ interpNodes l V₀)
    (hjoin : IsJoinUp K l V₀ p s q) (hwd : IsRBWellDefined K l V₀ p s q)
    (hs : maxScaleNorm s < 1) :
    IsContractionWith (maxScaleNorm s) (rbSelfMap hcov hl_cont hl_inj hV₀K hV₀V hjoin hwd) :=
  ⟨maxScaleNorm_nonneg s, hs, fun f₁ f₂ ↦ by
    simpa only [Subtype.dist_eq, coe_rbSelfMap] using
      dist_rbOperator_le hcov hl_cont hl_inj hwd f₁ f₂⟩

/-- Existence and uniqueness of the fractal interpolation function $f^* \in C(K, \mathbb{R})$. -/
theorem existsUnique_fractalInterpFun [CompactSpace K] [Fintype ι] [Nonempty ι]
    (hcov : (⋃ i : ι, l i '' K) = K) (hl_cont : ∀ i : ι, Continuous (l i))
    (hl_inj : ∀ i : ι, Set.InjOn (l i) K) (hV₀_fin : V₀.Finite) (hV₀K : V₀ ⊆ K)
    (hV₀V : V₀ ⊆ interpNodes l V₀) (hjoin : IsJoinUp K l V₀ p s q)
    (hwd : IsRBWellDefined K l V₀ p s q) (hs : maxScaleNorm s < 1) :
    ∃! fStar : C(K, ℝ), (∀ x : K, x.1 ∈ interpNodes l V₀ → fStar x = p x.1) ∧
      ∀ (i : ι) (x : K),
        fStar ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * fStar x + q i x := by
  have : Nonempty (interpSpaceV0 K V₀ p) := (nonempty_interpSpaceV0 K hV₀_fin p).to_subtype
  let T := rbSelfMap hcov hl_cont hl_inj hV₀K hV₀V hjoin hwd
  have hcontr := (isContractionWith_rbSelfMap hcov hl_cont hl_inj hV₀K hV₀V hjoin hwd
    hs).contractingWith
  let fp : interpSpaceV0 K V₀ p := ContractingWith.fixedPoint T hcontr
  have hfp_eq : T fp = fp := ContractingWith.fixedPoint_isFixedPt hcontr
  have hfp_V : fp.1 ∈ interpSpaceV K l V₀ p := by
    rw [← congr_arg Subtype.val hfp_eq]
    exact rbOperator_mem_interpSpaceV hcov hl_cont hl_inj hwd hV₀K hjoin fp
  refine ⟨fp.1, ⟨hfp_V, fun i x ↦ ?_⟩, fun g ⟨hgV, hgfe⟩ ↦ ?_⟩
  · conv_lhs => rw [(congr_arg Subtype.val hfp_eq).symm]
    exact rbOperator_apply_branch hcov hl_cont hl_inj hwd fp i x _
  · let gSub : interpSpaceV0 K V₀ p := ⟨g, interpSpaceV_subset_interpSpaceV0 hV₀V hgV⟩
    have hg_fix : T gSub = gSub := by
      ext y; have hyK : y.1 ∈ ⋃ i : ι, l i '' K := hcov.symm ▸ y.2
      rcases mem_iUnion.mp hyK with ⟨i, x₀, hx₀, hlx⟩
      let x : K := ⟨x₀, hx₀⟩
      have hy : y = ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ := Subtype.ext hlx.symm
      rw [hy, coe_rbSelfMap, rbOperator_apply_branch, verticalMap_apply, ← hgfe i x]
    exact congr_arg Subtype.val (hcontr.fixedPoint_unique hg_fix)

/-- Uniqueness of solutions to the FIF functional equation when $\|s\|_\infty < 1$. -/
theorem fractalInterpFun_unique_of_functional_eq [CompactSpace K] [Fintype ι] [Nonempty ι]
    (hcov : (⋃ i : ι, l i '' K) = K) (hs : maxScaleNorm s < 1) {f₁ f₂ : C(K, ℝ)}
    (hf₁ : ∀ (i : ι) (x : K),
      f₁ ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * f₁ x + q i x)
    (hf₂ : ∀ (i : ι) (x : K),
      f₂ ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * f₂ x + q i x) : f₁ = f₂ := by
  have hle := dist_le_maxScaleNorm_mul_of_branch hcov hf₁ hf₂
  exact dist_le_zero.mp (by nlinarith [hs, @dist_nonneg _ _ f₁ f₂])

/-- Uniform height bound $\|f\|_\infty \le M = \mathrm{fifHeightBound}\,s\,q$ for any solution. -/
theorem norm_le_fifHeightBound_of_functional_eq [CompactSpace K] [Fintype ι] [Nonempty ι]
    (hcov : (⋃ i : ι, l i '' K) = K) (hs : maxScaleNorm s < 1) {f : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K),
      f ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * f x + q i x) :
    ‖f‖ ≤ fifHeightBound s q := by
  have hstep : ‖f‖ ≤ maxScaleNorm s * ‖f‖ + maxOffsetNorm q := by
    refine (f.norm_le (add_nonneg (mul_nonneg (maxScaleNorm_nonneg s) (norm_nonneg f))
      (maxOffsetNorm_nonneg q))).mpr fun y ↦ ?_
    have hyK : y.1 ∈ ⋃ i : ι, l i '' K := hcov.symm ▸ y.2
    rcases mem_iUnion.mp hyK with ⟨i, x₀, hx₀, hlx⟩
    let x : K := ⟨x₀, hx₀⟩
    have hy : y = ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ := Subtype.ext hlx.symm
    rw [hy, hf i x, Real.norm_eq_abs]
    refine (abs_add_le (s i x * f x) (q i x)).trans ?_
    rw [abs_mul]; refine add_le_add (mul_le_mul (abs_apply_le_maxScaleNorm s i x) ?_
      (abs_nonneg _) (maxScaleNorm_nonneg s)) (abs_apply_le_maxOffsetNorm q i x)
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x
  rw [fifHeightBound_def, le_div_iff₀ (sub_pos.mpr hs)]; linarith

/-- Graph $\{(x, f(x)) : x \in K\} \subseteq \mathrm{GraphDomain}\,K$ of $f : K \to \mathbb{R}$. -/
def fifGraph (f : K → ℝ) : Set (GraphDomain K) := Set.range fun x : K ↦ WithLp.toLp 2 (x, f x)
lemma fifGraph_def (f : K → ℝ) : fifGraph f = Set.range fun x : K ↦ WithLp.toLp 2 (x, f x) := rfl
@[simp, grind =] lemma mem_fifGraph_iff {f : K → ℝ} {w : GraphDomain K} :
    w ∈ fifGraph f ↔ w.snd = f w.fst := by
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ rfl, fun hw ↦ ⟨w.fst, ?_⟩⟩
  rcases w with ⟨⟨x, z⟩⟩; exact congr_arg (WithLp.toLp 2) (Prod.ext rfl hw.symm)
@[simp, grind =] theorem image_graphDomainEmbedding_fifGraph (f : K → ℝ) :
    graphDomainEmbedding K '' fifGraph f = graphOf f := by
  ext p; rw [fifGraph_def, ← Set.range_comp]
  simp only [Function.comp_apply, graphDomainEmbedding_toLp, mem_range, mem_graphOf_iff, eq_comm]
@[simp] theorem dimH_fifGraph (f : K → ℝ) : dimH (fifGraph f) = dimH (graphOf f) := by
  rw [← image_graphDomainEmbedding_fifGraph f, (isometry_graphDomainEmbedding K).dimH_image]
@[simp] theorem lowerBoxDim_fifGraph (f : K → ℝ) :
    Metric.lowerBoxDim (fifGraph f) = Metric.lowerBoxDim (graphOf f) := by
  rw [← image_graphDomainEmbedding_fifGraph f,
    (isometry_graphDomainEmbedding K).biLipschitzOnWith.lowerBoxDim_image]
@[simp] theorem upperBoxDim_fifGraph (f : K → ℝ) :
    Metric.upperBoxDim (fifGraph f) = Metric.upperBoxDim (graphOf f) := by
  rw [← image_graphDomainEmbedding_fifGraph f,
    (isometry_graphDomainEmbedding K).biLipschitzOnWith.upperBoxDim_image]

/-- Compact graph of any $f \in C(K, \mathbb{R})$ on nonempty compact $K$. -/
def fifGraphOf [CompactSpace K] (hK_ne : K.Nonempty) (f : C(K, ℝ)) :
    NonemptyCompacts (GraphDomain K) where
  carrier := fifGraph f
  isCompact' := isCompact_range
    ((WithLp.prod_continuous_toLp 2 K ℝ).comp (continuous_id.prodMk f.continuous))
  nonempty' := let ⟨x, hx⟩ := hK_ne; ⟨WithLp.toLp 2 (⟨x, hx⟩, f ⟨x, hx⟩), ⟨⟨x, hx⟩, rfl⟩⟩
@[simp, norm_cast, grind =] lemma coe_fifGraphOf [CompactSpace K] (hK_ne : K.Nonempty)
    (f : C(K, ℝ)) : (fifGraphOf hK_ne f : Set (GraphDomain K)) = fifGraph f := rfl

/-- Set-level self-tiling $\bigcup_{i \in \iota} f_i(G_f) = G_f$. -/
theorem iUnion_fifIFSMap_fifGraph_of_functional_eq (hcov : (⋃ i : ι, l i '' K) = K) {f : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K),
      f ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * f x + q i x) :
    (⋃ i : ι, fifIFSMap l (mapsTo_of_iUnion_image_eq hcov) s q i '' fifGraph f) = fifGraph f := by
  ext w; simp only [mem_iUnion, mem_image, mem_fifGraph_iff]
  refine ⟨fun ⟨i, u, hu, hfu⟩ ↦ ?_, fun hw ↦ ?_⟩
  · subst hfu; rw [fifIFSMap_snd, verticalMap_apply, hu, ← hf i u.fst]; rfl
  · have hwK : w.fst.1 ∈ ⋃ i : ι, l i '' K := hcov.symm ▸ w.fst.2
    rcases mem_iUnion.mp hwK with ⟨i, x₀, hx₀, hlx⟩
    let x : K := ⟨x₀, hx₀⟩
    refine ⟨i, WithLp.toLp 2 (x, f x), rfl, ?_⟩
    rcases w with ⟨⟨y, z⟩⟩; apply WithLp.ofLp_injective 2; refine Prod.ext (Subtype.ext hlx) ?_
    have hy : y = ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ := Subtype.ext hlx.symm
    change s i x * f x + q i x = z; change z = f y at hw; rw [hw, hy, hf i x]

/-- Hutchinson fixed-point identity $\mathcal{F}_{\mathcal{S}}(G_f) = G_f$. -/
theorem hutchinsonOp_fifGraphOf_of_functional_eq [CompactSpace K] [Finite ι] [Nonempty ι]
    (hK_ne : K.Nonempty) (hcov : (⋃ i : ι, l i '' K) = K) (hl_cont : ∀ i : ι, Continuous (l i))
    {f : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K),
      f ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * f x + q i x) :
    Dynamics.hutchinsonOp (fifIFSMap l (mapsTo_of_iUnion_image_eq hcov) s q)
        (continuous_fifIFSMap (mapsTo_of_iUnion_image_eq hcov) hl_cont s q)
        (fifGraphOf hK_ne f) = fifGraphOf hK_ne f :=
  NonemptyCompacts.ext (iUnion_fifIFSMap_fifGraph_of_functional_eq hcov hf)

section BundledFIF

variable [CompactSpace K] [Fintype ι] [Nonempty ι] (hK_ne : K.Nonempty)
  (hcov : (⋃ i : ι, l i '' K) = K) (hl_cont : ∀ i : ι, Continuous (l i))
  (hl_inj : ∀ i : ι, Set.InjOn (l i) K) (hV₀_fin : V₀.Finite) (hV₀K : V₀ ⊆ K)
  (hV₀V : V₀ ⊆ interpNodes l V₀) (hjoin : IsJoinUp K l V₀ p s q)
  (hwd : IsRBWellDefined K l V₀ p s q) (hs : maxScaleNorm s < 1)

/-- The unique fractal interpolation function (FIF) $f^* \in C(K, \mathbb{R})$. -/
noncomputable def fractalInterpFun : C(K, ℝ) :=
  (existsUnique_fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs).choose

/-- Interpolation identity $f^*(x) = p(x)$ for all $x \in K \cap V$. -/
theorem fractalInterpFun_eq_on_interpNodes (x : K) (hx : x.1 ∈ interpNodes l V₀) :
    fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs x = p x.1 :=
  (existsUnique_fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd
    hs).choose_spec.1.1 x hx

/-- Boundary interpolation identity $f^*(x) = p(x)$ for all $x \in K \cap V_0$. -/
theorem fractalInterpFun_eq_on_V0 (x : K) (hx : x.1 ∈ V₀) :
    fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs x = p x.1 :=
  fractalInterpFun_eq_on_interpNodes hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs x (hV₀V hx)

@[simp] theorem fractalInterpFun_functional_eq (i : ι) (x : K) (hx : l i x.1 ∈ K) :
    fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs ⟨l i x.1, hx⟩ =
      s i x * fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs x + q i x :=
  (existsUnique_fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd
    hs).choose_spec.1.2 i x

/-- Uniqueness of `fractalInterpFun` among all solutions $g \in C(K, \mathbb{R})$ of the
branch functional equation. -/
theorem fractalInterpFun_unique {g : C(K, ℝ)}
    (hg : ∀ (i : ι) (x : K),
      g ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * g x + q i x) :
    g = fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs :=
  fractalInterpFun_unique_of_functional_eq hcov hs hg fun i x ↦
    fractalInterpFun_functional_eq hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs i x _

/-- Uniform norm estimate $\|f^*\|_\infty \le M = \mathrm{fifHeightBound}\,s\,q$. -/
theorem norm_fractalInterpFun_le_fifHeightBound :
    ‖fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs‖ ≤ fifHeightBound s q :=
  norm_le_fifHeightBound_of_functional_eq hcov hs fun i x ↦
    fractalInterpFun_functional_eq hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs i x _

/-- The compact graph $G_{f^*} \in \mathcal{H}(K \times \mathbb{R})$ of `fractalInterpFun`. -/
noncomputable def fifGraphCompacts : NonemptyCompacts (GraphDomain K) :=
  fifGraphOf hK_ne (fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs)
lemma fifGraphCompacts_def :
    fifGraphCompacts hK_ne hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs =
      fifGraphOf hK_ne (fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs) := rfl
@[simp] theorem image_graphDomainEmbedding_fifGraphCompacts :
    graphDomainEmbedding K ''
        (fifGraphCompacts hK_ne hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs :
          Set (GraphDomain K)) =
      graphOf (fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs) :=
  image_graphDomainEmbedding_fifGraph _

/-- The graph `fifGraphCompacts` is a fixed point of the Hutchinson operator
`Dynamics.hutchinsonOp` for `fifIFSMap`. -/
theorem hutchinsonOp_fifGraphCompacts :
    Dynamics.hutchinsonOp (fifIFSMap l (mapsTo_of_iUnion_image_eq hcov) s q)
        (continuous_fifIFSMap (mapsTo_of_iUnion_image_eq hcov) hl_cont s q)
        (fifGraphCompacts hK_ne hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs) =
      fifGraphCompacts hK_ne hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs :=
  hutchinsonOp_fifGraphOf_of_functional_eq hK_ne hcov hl_cont fun i x ↦
    fractalInterpFun_functional_eq hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs i x _

/-- Set-level self-tiling $\bigcup_{i \in \iota} f_i(G_{f^*}) = G_{f^*}$ for the graph of
`fractalInterpFun`. -/
theorem iUnion_fifIFSMap_fifGraph_fractalInterpFun :
    (⋃ i : ι, fifIFSMap l (mapsTo_of_iUnion_image_eq hcov) s q i ''
        fifGraph (fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs)) =
      fifGraph (fractalInterpFun hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs) :=
  iUnion_fifIFSMap_fifGraph_of_functional_eq hcov fun i x ↦
    fractalInterpFun_functional_eq hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs i x _

/-- Every attractor $A_{\mathcal{S}}$ of the skew-product graph IFS coincides with the graph
`fifGraphCompacts` of `fractalInterpFun`. -/
theorem attractor_eq_fifGraphCompacts {A : NonemptyCompacts (GraphDomain K)}
    (hA : HasIFSAttractor (fifIFSMap l (mapsTo_of_iUnion_image_eq hcov) s q)
      (continuous_fifIFSMap (mapsTo_of_iUnion_image_eq hcov) hl_cont s q) A) :
    A = fifGraphCompacts hK_ne hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs :=
  (hA.eq_of_hutchinsonOp_eq
    (hutchinsonOp_fifGraphCompacts hK_ne hcov hl_cont hl_inj hV₀_fin hV₀K hV₀V hjoin hwd hs)).symm

end BundledFIF

/-- Forward invariance of any cylinder $K \times [-R, R]$ with $R \ge M$ under `fifIFSMap`. -/
private lemma mapsTo_fifIFSMap_cylinder_of_ge [CompactSpace K] [Fintype ι] [Nonempty ι]
    (hlK : ∀ i : ι, MapsTo (l i) K K) (hs : maxScaleNorm s < 1) {R : ℝ}
    (hR : fifHeightBound s q ≤ R) (i : ι) :
    MapsTo (fifIFSMap l hlK s q i) {w : GraphDomain K | w.snd ∈ Icc (-R) R}
      {w : GraphDomain K | w.snd ∈ Icc (-R) R} := by
  intro w hw
  change verticalMap s q i w.fst w.snd ∈ Icc (-R) R
  rw [Set.mem_Icc, ← abs_le, verticalMap_apply]
  refine ((abs_add_le _ _).trans_eq (by simp [abs_mul])).trans ((add_le_add
    (mul_le_mul (abs_apply_le_maxScaleNorm s i w.fst) (abs_le.mpr hw) (abs_nonneg _)
      (maxScaleNorm_nonneg s)) (abs_apply_le_maxOffsetNorm q i w.fst)).trans ?_)
  have hM := maxScaleNorm_mul_fifHeightBound_add q hs
  linarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr hR)]

/-- Forward invariance of the compact cylinder $K \times [-M, M]$ (`M = fifHeightBound s q`). -/
theorem mapsTo_fifIFSMap_cylinder [CompactSpace K] [Fintype ι] [Nonempty ι]
    (hlK : ∀ i : ι, MapsTo (l i) K K) (hs : maxScaleNorm s < 1) (i : ι) :
    MapsTo (fifIFSMap l hlK s q i)
      {w : GraphDomain K | w.snd ∈ Icc (-fifHeightBound s q) (fifHeightBound s q)}
      {w : GraphDomain K | w.snd ∈ Icc (-fifHeightBound s q) (fifHeightBound s q)} :=
  mapsTo_fifIFSMap_cylinder_of_ge hlK hs le_rfl i

/-! ### Hölder Scaling Contraction and Global Graph Attractor (Proposition 3.2) -/

/-- On a compact space, $\eta_2$-Hölder implies $\eta_1$-Hölder for $\eta_1 \in (0, \eta_2]$. -/
theorem IsHolderWithExp.mono_of_compact {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] {η₁ η₂ : ℝ} {f : X → Y} (hf : IsHolderWithExp η₂ f)
    (hη₁ : 0 < η₁) (h₁₂ : η₁ ≤ η₂) : IsHolderWithExp η₁ f := by
  rcases hf with ⟨⟨hη₂0, hη₂1⟩, H, hH, hdist⟩
  let D : ℝ := Metric.diam (Set.univ : Set X)
  refine ⟨⟨hη₁, h₁₂.trans hη₂1⟩, H * D ^ (η₂ - η₁),
    mul_nonneg hH (Real.rpow_nonneg Metric.diam_nonneg _), fun x x' ↦ ?_⟩
  rcases eq_or_lt_of_le (@dist_nonneg _ _ x x') with hd0 | hd_pos
  · rw [← hd0, Real.zero_rpow hη₁.ne', mul_zero]
    exact (hdist x x').trans (by rw [← hd0, Real.zero_rpow hη₂0.ne', mul_zero])
  · have hdD : dist x x' ≤ D :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ x')
    have hrpow : dist x x' ^ η₂ ≤ D ^ (η₂ - η₁) * dist x x' ^ η₁ := by
      conv_lhs => rw [show η₂ = (η₂ - η₁) + η₁ by ring, Real.rpow_add hd_pos]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hdD (sub_nonneg.mpr h₁₂))
        (Real.rpow_nonneg hd_pos.le _)
    exact (hdist x x').trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrpow hH)

private lemma coe_iterate_hutchinsonOp_eq_iUnion_wordsOfLength {X σ : Type*} [TopologicalSpace X]
    [Finite σ] [Nonempty σ] (F : σ → X → X) (hF : ∀ i, Continuous (F i))
    (B : NonemptyCompacts X) (k : ℕ) :
    ((Dynamics.hutchinsonOp F hF)^[k] B : Set X) =
      ⋃ w ∈ Dynamics.wordsOfLength σ k, Dynamics.wordMap F w '' (B : Set X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Dynamics.coe_hutchinsonOp, ih]
    ext x; simp only [mem_iUnion, mem_image, Dynamics.mem_wordsOfLength_iff]
    refine ⟨fun ⟨i, _, ⟨w, hw, y, hy, hwy⟩, hix⟩ ↦ ⟨i :: w, congr_arg Nat.succ hw, y, hy,
      by simp [hwy, hix]⟩, fun ⟨w, hw, y, hy, hwy⟩ ↦ ?_⟩
    cases w with
    | nil => simp at hw
    | cons i u => exact ⟨i, Dynamics.wordMap F u y, ⟨u, Nat.succ.inj hw, y, hy, rfl⟩, hwy⟩

/-- Common-exponent Hölder global attractor theorem for `fifGraphOf`. -/
theorem hasIFSAttractor_fifGraphOf_of_holder_common [CompactSpace K] [Fintype ι] [Nonempty ι]
    (hK_ne : K.Nonempty) (hcov : (⋃ i : ι, l i '' K) = K)
    {r : ι → ℝ} (hl : ∀ i : ι, IsContractionWith (r i) (l i))
    (hs : maxScaleNorm s < 1) {η : ℝ} (hη : ∀ i : ι, IsHolderWithExp η (s i)) {f : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K),
      f ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * f x + q i x) :
    HasIFSAttractor (fifIFSMap l (mapsTo_of_iUnion_image_eq hcov) s q)
      (continuous_fifIFSMap (mapsTo_of_iUnion_image_eq hcov) (fun i ↦ (hl i).continuous) s q)
      (fifGraphOf hK_ne f) := by
  let ⟨i₀⟩ := ‹Nonempty ι›; have hη0 : 0 < η := (hη i₀).pos
  have hhex : ∀ i : ι, ∃ H : ℝ, 0 ≤ H ∧ ∀ x x' : K, |s i x - s i x'| ≤ H * dist x x' ^ η :=
    fun i ↦ let ⟨H, hH, hd⟩ := (hη i).2; ⟨H, hH, fun x x' ↦ by simpa [Real.dist_eq] using hd x x'⟩
  choose H hH_nn hH_dist using hhex
  let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ r i ^ η
  have hrMax_lt : rMax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦
    Real.rpow_lt_one (hl i).nonneg (hl i).lt_one hη0
  let HMax : ℝ := Finset.univ.sup' Finset.univ_nonempty H
  have hHMax_nn : 0 ≤ HMax := (hH_nn i₀).trans (Finset.le_sup' H (Finset.mem_univ i₀))
  let hlK := mapsTo_of_iUnion_image_eq hcov; let F := fifIFSMap l hlK s q
  let hF_cont := continuous_fifIFSMap hlK (fun i ↦ (hl i).continuous) s q
  have hnorm_f : ‖f‖ ≤ fifHeightBound s q := norm_le_fifHeightBound_of_functional_eq hcov hs hf
  refine hasIFSAttractor_of_fixed_and_tendsto
    (hutchinsonOp_fifGraphOf_of_functional_eq hK_ne hcov (fun i ↦ (hl i).continuous) hf) fun B₀ ↦ ?_
  rcases (B₀.isCompact.image (continuous_abs.comp (WithLp.continuous_snd 2 K ℝ))).bddAbove with
    ⟨R₀, hR₀⟩
  let R : ℝ := max (fifHeightBound s q) R₀
  have hMR : fifHeightBound s q ≤ R := le_max_left _ _
  have hR_nn : 0 ≤ R := (fifHeightBound_nonneg q hs).trans hMR
  let Cyl : Set (GraphDomain K) := {w | w.snd ∈ Icc (-R) R}
  have hB₀_sub : (B₀ : Set (GraphDomain K)) ⊆ Cyl := fun w hw ↦
    abs_le.mp ((hR₀ ⟨w, hw, rfl⟩).trans (le_max_right _ _))
  have hGf_sub : (fifGraphOf hK_ne f : Set (GraphDomain K)) ⊆ Cyl := fun _ ⟨x, hx⟩ ↦ hx ▸
    abs_le.mp (((by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x : |f x| ≤ ‖f‖).trans
      hnorm_f).trans hMR)
  have hmaps_word : ∀ w : Dynamics.Word ι, MapsTo (Dynamics.wordMap F w) Cyl Cyl := fun w ↦ by
    induction w with
    | nil => exact mapsTo_id _
    | cons i w ih => exact (mapsTo_fifIFSMap_cylinder_of_ge hlK hs hMR i).comp ih
  let θ : ℝ := (1 - rMax) / (4 * R * HMax + 1)
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hrMax_lt) (by positivity)
  let c : ℝ := max ((1 + rMax) / 2) (maxScaleNorm s)
  have hc_nn : 0 ≤ c := (maxScaleNorm_nonneg s).trans (le_max_right _ _)
  have hc_lt : c < 1 := max_lt (by linarith) hs
  let dθ : GraphDomain K → GraphDomain K → ℝ := fun u v ↦
    dist u.fst v.fst ^ η + θ * |(u.snd - f u.fst) - (v.snd - f v.fst)|
  have hdθ_step : ∀ (i : ι) {u v : GraphDomain K}, u ∈ Cyl → v ∈ Cyl →
      dθ (F i u) (F i v) ≤ c * dθ u v := by
    intro i u v _ hv
    have hf_v : |f v.fst| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm v.fst
    have hf_le : |f v.fst| ≤ R := hf_v.trans (hnorm_f.trans hMR)
    have hΔv : |v.snd - f v.fst| ≤ 2 * R := by linarith [abs_le.mpr hv, abs_sub v.snd (f v.fst)]
    have hfst_le : dist (F i u).fst (F i v).fst ^ η ≤ rMax * dist u.fst v.fst ^ η :=
      (Real.rpow_le_rpow dist_nonneg ((hl i).dist_le u.fst.1 v.fst.1) hη0.le).trans
        ((Real.mul_rpow (hl i).nonneg dist_nonneg).trans_le (mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun j ↦ r j ^ η) (Finset.mem_univ i)) (Real.rpow_nonneg dist_nonneg _)))
    have hsnd_eq : ((F i u).snd - f (F i u).fst) - ((F i v).snd - f (F i v).fst) =
        s i u.fst * ((u.snd - f u.fst) - (v.snd - f v.fst)) +
          (s i u.fst - s i v.fst) * (v.snd - f v.fst) := by
      have hfu : f (F i u).fst = s i u.fst * f u.fst + q i u.fst := hf i u.fst
      have hfv : f (F i v).fst = s i v.fst * f v.fst + q i v.fst := hf i v.fst
      change (s i u.fst * u.snd + q i u.fst - f (F i u).fst) -
        (s i v.fst * v.snd + q i v.fst - f (F i v).fst) = _; rw [hfu, hfv]; ring
    have hsnd_le : |((F i u).snd - f (F i u).fst) - ((F i v).snd - f (F i v).fst)| ≤
        maxScaleNorm s * |(u.snd - f u.fst) - (v.snd - f v.fst)| +
          2 * R * HMax * dist u.fst v.fst ^ η := by
      rw [hsnd_eq]
      calc |s i u.fst * ((u.snd - f u.fst) - (v.snd - f v.fst)) +
            (s i u.fst - s i v.fst) * (v.snd - f v.fst)|
          ≤ |s i u.fst| * |(u.snd - f u.fst) - (v.snd - f v.fst)| +
              |s i u.fst - s i v.fst| * |v.snd - f v.fst| :=
            (abs_add_le _ _).trans_eq (by simp [abs_mul])
        _ ≤ maxScaleNorm s * |(u.snd - f u.fst) - (v.snd - f v.fst)| +
              (HMax * dist u.fst v.fst ^ η) * (2 * R) :=
            add_le_add (mul_le_mul_of_nonneg_right (abs_apply_le_maxScaleNorm s i u.fst)
              (abs_nonneg _)) (mul_le_mul ((hH_dist i u.fst v.fst).trans
                (mul_le_mul_of_nonneg_right (Finset.le_sup' H (Finset.mem_univ i))
                  (Real.rpow_nonneg dist_nonneg _))) hΔv (abs_nonneg _)
                (mul_nonneg hHMax_nn (Real.rpow_nonneg dist_nonneg _)))
        _ = maxScaleNorm s * |(u.snd - f u.fst) - (v.snd - f v.fst)| +
              2 * R * HMax * dist u.fst v.fst ^ η := by ring
    have hcoeff1 : rMax + θ * (2 * R * HMax) ≤ c := by
      have h2le : θ * (2 * R * HMax) ≤ (1 - rMax) / 2 := by
        dsimp only [θ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [sub_pos.mpr hrMax_lt, mul_nonneg hR_nn hHMax_nn]
      exact (by linarith : rMax + θ * (2 * R * HMax) ≤ (1 + rMax) / 2).trans (le_max_left _ _)
    dsimp only [dθ]
    calc dist (F i u).fst (F i v).fst ^ η +
          θ * |((F i u).snd - f (F i u).fst) - ((F i v).snd - f (F i v).fst)|
        ≤ (rMax + θ * (2 * R * HMax)) * dist u.fst v.fst ^ η +
            maxScaleNorm s * (θ * |(u.snd - f u.fst) - (v.snd - f v.fst)|) :=
          (add_le_add hfst_le (mul_le_mul_of_nonneg_left hsnd_le hθ_pos.le)).trans_eq (by ring)
      _ ≤ c * (dist u.fst v.fst ^ η + θ * |(u.snd - f u.fst) - (v.snd - f v.fst)|) :=
          (add_le_add (mul_le_mul_of_nonneg_right hcoeff1 (Real.rpow_nonneg dist_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg hθ_pos.le (abs_nonneg _)))).trans_eq (by ring)
  have hdθ_word : ∀ (w : Dynamics.Word ι) {u v : GraphDomain K}, u ∈ Cyl → v ∈ Cyl →
      dθ (Dynamics.wordMap F w u) (Dynamics.wordMap F w v) ≤ c ^ w.length * dθ u v := by
    intro w; induction w with
    | nil => intro _ _ _ _; simp
    | cons i w ih =>
      intro _ _ hu hv
      exact (hdθ_step i (hmaps_word w hu) (hmaps_word w hv)).trans
        ((mul_le_mul_of_nonneg_left (ih hu hv) hc_nn).trans_eq (by simp [pow_succ', mul_assoc]))
  let Md : ℝ := Metric.diam (Set.univ : Set K) ^ η + θ * (4 * R) + 1
  have hdθ_bdd : ∀ {u v : GraphDomain K}, u ∈ Cyl → v ∈ Cyl → dθ u v ≤ Md := by
    intro u v hu hv
    have hdK := Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ u.fst)
      (mem_univ v.fst)
    have hf1_n : |f u.fst| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm u.fst
    have hf2_n : |f v.fst| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm v.fst
    have hf1 : |f u.fst| ≤ R := (hf1_n.trans hnorm_f).trans hMR
    have hf2 : |f v.fst| ≤ R := (hf2_n.trans hnorm_f).trans hMR
    have h4R : |(u.snd - f u.fst) - (v.snd - f v.fst)| ≤ 4 * R :=
      (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans
        (by linarith [abs_le.mpr hu, abs_le.mpr hv]))
    have h1 := Real.rpow_le_rpow dist_nonneg hdK hη0.le
    have h2 := mul_le_mul_of_nonneg_left h4R hθ_pos.le
    dsimp only [dθ, Md]; linarith
  rcases B₀.nonempty with ⟨u₀, hu₀B⟩; rcases (fifGraphOf hK_ne f).nonempty with ⟨v₀, hv₀G⟩
  have hfixG : ∀ k : ℕ, (Dynamics.hutchinsonOp F hF_cont)^[k] (fifGraphOf hK_ne f) =
      fifGraphOf hK_ne f := Function.IsFixedPt.iterate
    (hutchinsonOp_fifGraphOf_of_functional_eq hK_ne hcov (fun i ↦ (hl i).continuous) hf)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  rcases Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 4) (by positivity) with
    ⟨δ, hδ_pos, hδ_uc⟩
  let δ₀ : ℝ := min δ (ε / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos (by positivity)
  have htend0 : Tendsto (fun k : ℕ ↦ c ^ k * Md) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nn hc_lt).mul_const Md
  have htend_rpow : Tendsto (fun k : ℕ ↦ (c ^ k * Md) ^ (1 / η)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hη0).ne'] using
      ((Real.continuous_rpow_const (one_div_nonneg.mpr hη0.le)).tendsto 0).comp htend0
  have htend_div : Tendsto (fun k : ℕ ↦ (c ^ k * Md) / θ) atTop (𝓝 0) := by
    simpa using htend0.div_const θ
  filter_upwards [htend_rpow.eventually (gt_mem_nhds hδ₀_pos),
      htend_div.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))] with k hk1 hk2
  have hdist_of_dθ : ∀ {p q_pt : GraphDomain K}, dθ p q_pt ≤ c ^ k * Md →
      dist p q_pt ≤ 2 * (ε / 4) + δ₀ := by
    intro p q_pt hle
    have hnn2 : 0 ≤ θ * |(p.snd - f p.fst) - (q_pt.snd - f q_pt.fst)| :=
      mul_nonneg hθ_pos.le (abs_nonneg _)
    have hfst_lt : dist p.fst q_pt.fst < δ₀ := by
      rw [show dist p.fst q_pt.fst = (dist p.fst q_pt.fst ^ η) ^ (1 / η) by
        rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hη0.ne', Real.rpow_one]]
      exact (Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _)
        (by dsimp only [dθ] at hle; linarith) (one_div_nonneg.mpr hη0.le)).trans_lt hk1
    have hf_diff : |f p.fst - f q_pt.fst| < ε / 4 := by
      simpa only [Real.dist_eq] using hδ_uc (hfst_lt.trans_le (min_le_left _ _))
    have hsnd_lt : |(p.snd - f p.fst) - (q_pt.snd - f q_pt.fst)| < ε / 4 :=
      ((le_div_iff₀' hθ_pos).mpr (by
        have hnn1 : 0 ≤ dist p.fst q_pt.fst ^ η := Real.rpow_nonneg dist_nonneg _
        dsimp only [dθ] at hle; linarith)).trans_lt hk2
    have htri : |p.snd - q_pt.snd| ≤
        |(p.snd - f p.fst) - (q_pt.snd - f q_pt.fst)| + |f p.fst - f q_pt.fst| := by
      rw [show p.snd - q_pt.snd = ((p.snd - f p.fst) - (q_pt.snd - f q_pt.fst)) +
        (f p.fst - f q_pt.fst) by ring]; exact abs_add_le _ _
    have hL2 : dist p q_pt ≤ dist p.fst q_pt.fst + |p.snd - q_pt.snd| := by
      rw [← (isometry_graphDomainEmbedding K).dist_eq, WithLp.prod_dist_eq_of_L2,
        graphDomainEmbedding_fst, graphDomainEmbedding_fst,
        graphDomainEmbedding_snd, graphDomainEmbedding_snd, ← Subtype.dist_eq, Real.dist_eq]
      exact Real.sqrt_le_iff.mpr ⟨add_nonneg dist_nonneg (abs_nonneg _),
        by nlinarith [dist_nonneg (x := p.fst) (y := q_pt.fst), abs_nonneg (p.snd - q_pt.snd)]⟩
    linarith
  set η_bnd : ℝ := 2 * (ε / 4) + δ₀
  have hη_bnd_lt : η_bnd < ε := by have : δ₀ ≤ ε / 4 := min_le_right _ _; dsimp [η_bnd]; linarith
  have hinf : ∀ {A B : NonemptyCompacts (GraphDomain K)} {b₀ : GraphDomain K},
      (A : Set (GraphDomain K)) ⊆ Cyl → b₀ ∈ B → (B : Set (GraphDomain K)) ⊆ Cyl →
      ∀ p ∈ ((Dynamics.hutchinsonOp F hF_cont)^[k] A : Set (GraphDomain K)),
        infEDist p ((Dynamics.hutchinsonOp F hF_cont)^[k] B : Set (GraphDomain K)) ≤
          ENNReal.ofReal η_bnd := by
    intro A B b₀ hAC hbB hBC p hp
    rw [coe_iterate_hutchinsonOp_eq_iUnion_wordsOfLength] at hp
    rcases mem_iUnion₂.mp hp with ⟨w, hw, a, haA, rfl⟩
    have hbm : Dynamics.wordMap F w b₀ ∈
        ((Dynamics.hutchinsonOp F hF_cont)^[k] B : Set (GraphDomain K)) := by
      rw [coe_iterate_hutchinsonOp_eq_iUnion_wordsOfLength]
      exact mem_iUnion₂.mpr ⟨w, hw, b₀, hbB, rfl⟩
    have hlen : w.length = k := hw
    have hd_le : dθ (Dynamics.wordMap F w a) (Dynamics.wordMap F w b₀) ≤ c ^ k * Md := by
      rw [← hlen]; exact (hdθ_word w (hAC haA) (hBC hbB)).trans
        (mul_le_mul_of_nonneg_left (hdθ_bdd (hAC haA) (hBC hbB)) (pow_nonneg hc_nn _))
    exact (infEDist_le_edist_of_mem hbm).trans
      (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hdist_of_dθ hd_le))
  have hed : edist ((Dynamics.hutchinsonOp F hF_cont)^[k] B₀) (fifGraphOf hK_ne f) ≤
      ENNReal.ofReal η_bnd := by
    rw [NonemptyCompacts.edist_eq, ← hfixG k]
    exact hausdorffEDist_le_of_infEDist (hinf hB₀_sub hv₀G hGf_sub) (hinf hGf_sub hu₀B hB₀_sub)
  rw [dist_edist]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
    (ENNReal.toReal_ofReal (by positivity))).trans_lt hη_bnd_lt

/-- Global attractor theorem for `fifGraphOf` when each $s_i$ is Hölder continuous. -/
theorem hasIFSAttractor_fifGraphOf_of_holder [CompactSpace K] [Fintype ι] [Nonempty ι]
    (hK_ne : K.Nonempty) (hcov : (⋃ i : ι, l i '' K) = K)
    {r : ι → ℝ} (hl : ∀ i : ι, IsContractionWith (r i) (l i))
    (hs : maxScaleNorm s < 1) (hs_holder : ∀ i : ι, ∃ η : ℝ, IsHolderWithExp η (s i)) {f : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K),
      f ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * f x + q i x) :
    HasIFSAttractor (fifIFSMap l (mapsTo_of_iUnion_image_eq hcov) s q)
      (continuous_fifIFSMap (mapsTo_of_iUnion_image_eq hcov) (fun i ↦ (hl i).continuous) s q)
      (fifGraphOf hK_ne f) := by
  choose ηf hηf using hs_holder
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty ηf
  have hη_pos : 0 < η := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hηf i).pos
  exact hasIFSAttractor_fifGraphOf_of_holder_common hK_ne hcov hl hs
    (fun i ↦ (hηf i).mono_of_compact hη_pos (Finset.inf'_le ηf (Finset.mem_univ i))) hf

/-- Global attractor theorem for `fifGraphCompacts` when each $s_i$ is Hölder continuous. -/
theorem hasIFSAttractor_fifGraphCompacts_of_holder [CompactSpace K] [Fintype ι] [Nonempty ι]
    (hK_ne : K.Nonempty) (hcov : (⋃ i : ι, l i '' K) = K)
    {r : ι → ℝ} (hl : ∀ i : ι, IsContractionWith (r i) (l i)) (hl_inj : ∀ i : ι, Set.InjOn (l i) K)
    (hV₀_fin : V₀.Finite) (hV₀K : V₀ ⊆ K) (hV₀V : V₀ ⊆ interpNodes l V₀)
    (hjoin : IsJoinUp K l V₀ p s q) (hwd : IsRBWellDefined K l V₀ p s q)
    (hs : maxScaleNorm s < 1) (hs_holder : ∀ i : ι, ∃ η : ℝ, IsHolderWithExp η (s i)) :
    HasIFSAttractor (fifIFSMap l (mapsTo_of_iUnion_image_eq hcov) s q)
      (continuous_fifIFSMap (mapsTo_of_iUnion_image_eq hcov) (fun i ↦ (hl i).continuous) s q)
      (fifGraphCompacts hK_ne hcov (fun i ↦ (hl i).continuous) hl_inj hV₀_fin hV₀K hV₀V
        hjoin hwd hs) :=
  hasIFSAttractor_fifGraphOf_of_holder hK_ne hcov hl hs hs_holder fun i x ↦
    fractalInterpFun_functional_eq hcov (fun j ↦ (hl j).continuous) hl_inj hV₀_fin hV₀K hV₀V
      hjoin hwd hs i x _

end CoreFIFTheory

end Papers.arxiv_2410_03144
