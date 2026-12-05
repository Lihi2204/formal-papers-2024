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

public import Papers.arxiv_2410_03144.Preliminaries
public import Papers.arxiv_2410_03144.CubeMultilinear
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Oscillation Spaces on IFS Attractors, Hölder Embeddings, and Bounded Variation

This module formalizes the oscillation space infrastructure from Section 4 (`boxdimfifa.tex`,
lines 299–328) of R. Pasupathi, *"Box dimension of fractal functions on attractors"*
(`arXiv:2410.03144v1`), in Lean with standard axioms: piecewise cell oscillations
$\mathrm{Osc}_\omega(f)$, level-$k$ total oscillations $\mathrm{Osc}(k, f)$, $\Lambda$, the
seminorms $[f]_\eta$, the space $\mathcal{C}^\eta(K)$, Hölder/Lipschitz embeddings, and both the
one-dimensional bounded-variation equivalence on grid partitions and an overlapping similarity
counterexample.

## Main declarations

- `Papers.«arxiv-2410.03144».ifsCellSub`, `Papers.«arxiv-2410.03144».oscOnPiece`,
  `Papers.«arxiv-2410.03144».exists_mem_ifsCellSub_oscOnPiece_eq`,
  `Papers.«arxiv-2410.03144».oscOnPiece_eq_sSup_abs_sub`, `Papers.«arxiv-2410.03144».totalOsc`:
  subtype cell slices $K_\omega \subseteq K$, piecewise oscillation, compact extremum attainment,
  pairwise-difference supremum characterization, and total order-$k$ oscillation.
- `Papers.«arxiv-2410.03144».ifsMaxRatio`, `Papers.«arxiv-2410.03144».ifsLambda`,
  `Papers.«arxiv-2410.03144».oscESeminorm`, `Papers.«arxiv-2410.03144».oscSeminorm`,
  `Papers.«arxiv-2410.03144».MemOscSpace`: maximum contraction ratio, $\Lambda$, oscillation
  seminorms $[f]_\eta$, and $\mathcal{C}^\eta(K)$ with vector-space closure and monotonicity.
- `Papers.«arxiv-2410.03144».memOscSpace_of_isHolderWithExp`,
  `Papers.«arxiv-2410.03144».oscSeminorm_le_of_holder`,
  `Papers.«arxiv-2410.03144».memOscSpace_of_isHolderWithExp_of_le`,
  `Papers.«arxiv-2410.03144».memOscSpace_of_lipschitzOnWith`,
  `Papers.«arxiv-2410.03144».memOscSpace_multilinearFun`: Hölder, Lipschitz, affine, and
  multilinear embeddings into $\mathcal{C}^\eta(K)$ with $[f]_\eta \le H\, \mathrm{diam}(K)^\eta$.
- `Papers.«arxiv-2410.03144».cubeIntervalIsometryEquiv`,
  `Papers.«arxiv-2410.03144».memOscSpace_cubeIFSMap_dim_one_iff_boundedVariationOn`,
  `Papers.«arxiv-2410.03144».memOscSpace_cubeIFSMap_dim_one_iff_boundedVariationOn_comp`,
  `Papers.«arxiv-2410.03144».exists_continuous_bv_not_memOscSpace_dim_one`: one-dimensional
  bounded-variation equivalence on `CubeGrid 1`, alongside an overlapping similarity IFS on
  $[0, 1]$ where $f(x) = x$ is continuous and BV yet has $[f]_{\log_\Lambda N} = \infty$.

## Source correspondence

- Section 4, $\mathrm{Osc}_\omega(f)$, $\mathrm{Osc}(k, f)$, $\Lambda$, $[f]_\eta$,
  $\mathcal{C}^\eta(K)$ (`boxdimfifa.tex`, lines 300–309): `oscOnPiece`,
  `oscOnPiece_eq_sSup_abs_sub`, `totalOsc`, `ifsMaxRatio`, `ifsLambda`, `oscESeminorm`,
  `oscSeminorm`, `MemOscSpace`.
- Section 4, Remark 4.1 (`boxdimfifa.tex`, lines 310–313):
  `memOscSpace_cubeIFSMap_dim_one_iff_boundedVariationOn`,
  `memOscSpace_cubeIFSMap_dim_one_iff_boundedVariationOn_comp`,
  `exists_continuous_bv_not_memOscSpace_dim_one`.
- Section 4, Proposition 4.1 (`\label{2612prop1}`, `boxdimfifa.tex`, lines 315–328):
  `memOscSpace_of_isHolderWithExp`, `oscSeminorm_le_of_holder`,
  `memOscSpace_of_isHolderWithExp_of_le`, `memOscSpace_of_lipschitzOnWith`.

## Formalization notes

- In `arXiv:2410.03144v1`, Section 4, Remark 4.1 (`boxdimfifa.tex`, lines 310–313), the statement
  that $\mathcal{C}^{\log_\Lambda N}(K) = C(K) \cap \mathrm{BV}(K)$ when $m = 1$ requires a
  non-overlapping interval partition (`memOscSpace_cubeIFSMap_dim_one_iff_boundedVariationOn`, as
  in Deliu–Jawerth and Corollary 4.2); for overlapping similarity IFSs on $K = [0, 1]$ such as
  $l_0(x) = \frac{2}{3} x$, $l_1(x) = \frac{2}{3} x + \frac{1}{3}$, even $f(x) = x$ has
  $\mathrm{Osc}(k, f) = (4/3)^k \to \infty$ (`exists_continuous_bv_not_memOscSpace_dim_one`).
-/

@[expose] public section

namespace Papers.arxiv_2410_03144

open Set TopologicalSpace Metric Filter Bornology
open scoped CubeGridScopes NNReal ENNReal Topology

private lemma sum_wordsOfLengthFinset_succ {α M : Type*} [Fintype α] [AddCommMonoid M]
    (k : ℕ) (g : Dynamics.Word α → M) :
    ∑ w ∈ Dynamics.wordsOfLengthFinset α (k + 1), g w =
      ∑ i : α, ∑ u ∈ Dynamics.wordsOfLengthFinset α k, g (i :: u) := by
  classical
  by_cases hα : Nonempty α
  · obtain ⟨i₀⟩ := hα
    rw [show (∑ i : α, ∑ u ∈ Dynamics.wordsOfLengthFinset α k, g (i :: u)) =
      ∑ p ∈ (Finset.univ : Finset α) ×ˢ Dynamics.wordsOfLengthFinset α k, g (p.1 :: p.2) from
      (Finset.sum_product' _ _ _).symm]
    refine Finset.sum_nbij'
      (fun w ↦ match w with | [] => (i₀, []) | i :: u => (i, u))
      (fun p ↦ p.1 :: p.2) ?_ ?_ ?_ ?_ ?_
    · rintro (_ | ⟨i, u⟩) hw
      · simp at hw
      · simp only [Finset.mem_product, Finset.mem_univ, true_and,
          Dynamics.mem_wordsOfLengthFinset_iff] at hw ⊢
        exact Nat.succ.inj hw
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and,
        Dynamics.mem_wordsOfLengthFinset_iff] at hp ⊢
      simp [hp]
    · rintro (_ | ⟨i, u⟩) hw; · simp at hw
      rfl
    · rintro ⟨i, u⟩ _; rfl
    · rintro (_ | ⟨i, u⟩) hw; · simp at hw
      rfl
  · have : IsEmpty α := not_nonempty_iff.mp hα
    have hemp : Dynamics.wordsOfLengthFinset α (k + 1) = ∅ := by
      ext (_ | ⟨i, _⟩)
      · simp
      · exact isEmptyElim i
    simp [hemp]

/-! ### Subtype Cell Slices, Piecewise Oscillation, and Total Oscillation -/

section PiecewiseOscillation

variable {m : ℕ} {ι : Type*}

section PiecewiseExplicit

variable (K : Set (EuclideanSpace ℝ (Fin m)))
  (l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))

/-- The subtype cell slice $K_\omega = \{x \in K : x \in l_\omega(K)\} \subseteq K$ associated with
a subset $K \subseteq \mathbb{R}^m$, an IFS map family $l$, and a finite word $\omega$. -/
def ifsCellSub (w : Dynamics.Word ι) : Set K := {x : K | x.1 ∈ Dynamics.ifsCell l K w}

lemma ifsCellSub_def (w : Dynamics.Word ι) :
    ifsCellSub K l w = {x : K | x.1 ∈ Dynamics.ifsCell l K w} := rfl

@[simp]
lemma ifsCellSub_nil : ifsCellSub K l [] = Set.univ := by ext x; simp [ifsCellSub]

/-- Oscillation $\mathrm{Osc}_\omega(f) = \sup_{x \in K_\omega} f(x) - \inf_{x \in K_\omega} f(x)$
of $f : K \to \mathbb{R}$ over the cell $l_\omega(K)$. -/
noncomputable def oscOnPiece (w : Dynamics.Word ι) (f : K → ℝ) : ℝ :=
  sSup (f '' ifsCellSub K l w) - sInf (f '' ifsCellSub K l w)

lemma oscOnPiece_def (w : Dynamics.Word ι) (f : K → ℝ) :
    oscOnPiece K l w f = sSup (f '' ifsCellSub K l w) - sInf (f '' ifsCellSub K l w) := rfl

open scoped Pointwise in
@[simp]
theorem oscOnPiece_neg (w : Dynamics.Word ι) (f : K → ℝ) :
    oscOnPiece K l w (-f) = oscOnPiece K l w f := by
  have himg : (-f) '' ifsCellSub K l w = -(f '' ifsCellSub K l w) := by
    ext t; simp [Set.mem_neg, neg_eq_iff_eq_neg]
  rw [oscOnPiece_def, oscOnPiece_def, himg, Real.sSup_neg, Real.sInf_neg]; ring

end PiecewiseExplicit

section PiecewiseLemmas

variable {K : Set (EuclideanSpace ℝ (Fin m))}
  {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}

@[simp, grind =]
lemma mem_ifsCellSub_iff {w : Dynamics.Word ι} {x : K} :
    x ∈ ifsCellSub K l w ↔ x.1 ∈ Dynamics.ifsCell l K w := Iff.rfl

/-- Characterization of membership in `ifsCellSub K l w` via `Dynamics.wordMap l w`. -/
theorem mem_ifsCellSub_iff_exists_wordMap {w : Dynamics.Word ι} {x : K} :
    x ∈ ifsCellSub K l w ↔ ∃ y : K, x.1 = Dynamics.wordMap l w y.1 := by
  rw [mem_ifsCellSub_iff, Dynamics.ifsCell_def, Set.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨⟨y, hy⟩, hyx.symm⟩, fun ⟨y, hyx⟩ ↦ ⟨y.1, y.2, hyx.symm⟩⟩

/-- When each $l_i$ maps $K$ into $K$, `Dynamics.wordMap l w` maps $K$ into $K$. -/
lemma mapsTo_wordMap_of_mapsTo (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι) :
    Set.MapsTo (Dynamics.wordMap l w) K K := by
  induction w with
  | nil => intro x hx; simpa using hx
  | cons i w ih => intro x hx; exact hlK i (ih hx)

/-- Canonical subtype lift of `Dynamics.wordMap l w` when $l$ leaves $K$ invariant. -/
def wordMapSub (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι) (y : K) : K :=
  ⟨Dynamics.wordMap l w y.1, mapsTo_wordMap_of_mapsTo hlK w y.2⟩

@[simp, grind =]
lemma coe_wordMapSub (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι) (y : K) :
    (wordMapSub hlK w y : EuclideanSpace ℝ (Fin m)) = Dynamics.wordMap l w y.1 := rfl

lemma wordMapSub_mem_ifsCellSub (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι)
    (y : K) : wordMapSub hlK w y ∈ ifsCellSub K l w :=
  mem_ifsCellSub_iff_exists_wordMap.mpr ⟨y, rfl⟩

private lemma continuous_wordMapSub (hlc : ∀ i : ι, Continuous (l i))
    (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι) :
    Continuous (wordMapSub hlK w) :=
  ((Dynamics.continuous_wordMap hlc w).comp continuous_subtype_val).subtype_mk _

private lemma ifsCellSub_eq_range_wordMapSub (hlK : ∀ i : ι, Set.MapsTo (l i) K K)
    (w : Dynamics.Word ι) : ifsCellSub K l w = Set.range (wordMapSub hlK w) := by
  ext x; rw [mem_ifsCellSub_iff_exists_wordMap, Set.mem_range]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, congr_arg Subtype.val hy.symm⟩⟩

/-- Nonemptiness of `ifsCellSub K l w` when $K$ is nonempty and $l$-invariant. -/
theorem ifsCellSub_nonempty (hK_ne : K.Nonempty) (hlK : ∀ i : ι, Set.MapsTo (l i) K K)
    (w : Dynamics.Word ι) : (ifsCellSub K l w).Nonempty :=
  let ⟨x, hx⟩ := hK_ne
  ⟨wordMapSub hlK w ⟨x, hx⟩, wordMapSub_mem_ifsCellSub hlK w ⟨x, hx⟩⟩

/-- Compactness of `ifsCellSub K l w` inside $K$ when $K$ is compact and $l$-invariant. -/
theorem isCompact_ifsCellSub (hK : IsCompact K) (hlc : ∀ i : ι, Continuous (l i))
    (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι) :
    IsCompact (ifsCellSub K l w) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [ifsCellSub_eq_range_wordMapSub hlK w]
  exact isCompact_range (continuous_wordMapSub hlc hlK w)

private lemma isCompact_image_ifsCellSub (hK : IsCompact K) (hlc : ∀ i : ι, Continuous (l i))
    (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι) {f : K → ℝ} (hf : Continuous f) :
    IsCompact (f '' ifsCellSub K l w) :=
  (isCompact_ifsCellSub hK hlc hlK w).image hf

/-- Compact extremum attainment on $K_\omega$: for continuous $f : K \to \mathbb{R}$, there exist
$x_{\min}, x_{\max} \in K_\omega$ with $\mathrm{Osc}_\omega(f) = f(x_{\max}) - f(x_{\min})$. -/
theorem exists_mem_ifsCellSub_oscOnPiece_eq (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι)
    {f : K → ℝ} (hf : Continuous f) :
    ∃ xmin ∈ ifsCellSub K l w, ∃ xmax ∈ ifsCellSub K l w,
      f xmin = sInf (f '' ifsCellSub K l w) ∧
        f xmax = sSup (f '' ifsCellSub K l w) ∧
        oscOnPiece K l w f = f xmax - f xmin := by
  have hc := isCompact_image_ifsCellSub hK hlc hlK w hf
  have hne : (f '' ifsCellSub K l w).Nonempty := (ifsCellSub_nonempty hK_ne hlK w).image f
  rcases hc.sInf_mem hne with ⟨xmin, hxmin, hmin_eq⟩
  rcases hc.sSup_mem hne with ⟨xmax, hxmax, hmax_eq⟩
  exact ⟨xmin, hxmin, xmax, hxmax, hmin_eq, hmax_eq, by rw [oscOnPiece_def, hmax_eq, hmin_eq]⟩

/-- Pairwise bound $|f(x) - f(x')| \le \mathrm{Osc}_\omega(f)$ for all $x, x' \in K_\omega$. -/
theorem abs_sub_le_oscOnPiece (hK : IsCompact K) (hlc : ∀ i : ι, Continuous (l i))
    (hlK : ∀ i : ι, Set.MapsTo (l i) K K) {w : Dynamics.Word ι} {f : K → ℝ} (hf : Continuous f)
    {x x' : K} (hx : x ∈ ifsCellSub K l w) (hx' : x' ∈ ifsCellSub K l w) :
    |f x - f x'| ≤ oscOnPiece K l w f := by
  have hc := isCompact_image_ifsCellSub hK hlc hlK w hf
  rw [oscOnPiece_def, abs_le]
  exact ⟨by linarith [csInf_le hc.bddBelow (mem_image_of_mem f hx),
      le_csSup hc.bddAbove (mem_image_of_mem f hx')],
    by linarith [le_csSup hc.bddAbove (mem_image_of_mem f hx),
      csInf_le hc.bddBelow (mem_image_of_mem f hx')]⟩

/-- Pairwise bound $|f(l_\omega(y)) - f(l_\omega(y'))| \le \mathrm{Osc}_\omega(f)$ on $K$. -/
theorem abs_sub_wordMap_le_oscOnPiece (hK : IsCompact K) (hlc : ∀ i : ι, Continuous (l i))
    (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι) {f : K → ℝ} (hf : Continuous f)
    (y y' : K) : |f (wordMapSub hlK w y) - f (wordMapSub hlK w y')| ≤ oscOnPiece K l w f :=
  abs_sub_le_oscOnPiece hK hlc hlK hf (wordMapSub_mem_ifsCellSub hlK w y)
    (wordMapSub_mem_ifsCellSub hlK w y')

/-- Nonnegativity $0 \le \mathrm{Osc}_\omega(f)$ on a nonempty compact $l$-invariant domain. -/
theorem oscOnPiece_nonneg (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι)
    {f : K → ℝ} (hf : Continuous f) : 0 ≤ oscOnPiece K l w f := by
  rcases ifsCellSub_nonempty hK_ne hlK w with ⟨x, hx⟩
  simpa using abs_sub_le_oscOnPiece hK hlc hlK hf hx hx

/-- Second equality in the definition of piecewise oscillation:
$\mathrm{Osc}_\omega(f) = \sup_{x, x' \in K_\omega} |f(x) - f(x')|$. -/
theorem oscOnPiece_eq_sSup_abs_sub (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι)
    {f : K → ℝ} (hf : Continuous f) :
    oscOnPiece K l w f =
      sSup {t : ℝ | ∃ x ∈ ifsCellSub K l w, ∃ x' ∈ ifsCellSub K l w, t = |f x - f x'|} := by
  set D : Set ℝ := {t : ℝ | ∃ x ∈ ifsCellSub K l w, ∃ x' ∈ ifsCellSub K l w, t = |f x - f x'|}
  rcases exists_mem_ifsCellSub_oscOnPiece_eq hK hK_ne hlc hlK w hf with
    ⟨xmin, hxmin, xmax, hxmax, _, _, hosc⟩
  have hne : D.Nonempty := ⟨|f xmax - f xmin|, xmax, hxmax, xmin, hxmin, rfl⟩
  have hbdd : BddAbove D := ⟨oscOnPiece K l w f, fun _ ⟨x, hx, x', hx', ht⟩ ↦
    ht ▸ abs_sub_le_oscOnPiece hK hlc hlK hf hx hx'⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨x, hx, x', hx', ht⟩ ↦
    ht ▸ abs_sub_le_oscOnPiece hK hlc hlK hf hx hx')
  refine le_csSup hbdd ⟨xmax, hxmax, xmin, hxmin, ?_⟩
  rw [← hosc, abs_of_nonneg (oscOnPiece_nonneg hK hK_ne hlc hlK w hf)]

/-- Upper bound criterion: if $|f(x) - f(x')| \le B$ on $K_\omega$, then
$\mathrm{Osc}_\omega(f) \le B$. -/
theorem oscOnPiece_le_of_forall_abs_sub_le (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι)
    {f : K → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ x ∈ ifsCellSub K l w, ∀ x' ∈ ifsCellSub K l w, |f x - f x'| ≤ B) :
    oscOnPiece K l w f ≤ B := by
  rcases exists_mem_ifsCellSub_oscOnPiece_eq hK hK_ne hlc hlK w hf with
    ⟨xmin, hxmin, xmax, hxmax, _, _, hosc⟩
  exact (le_abs_self (oscOnPiece K l w f)).trans (hosc ▸ hB xmax hxmax xmin hxmin)

@[simp]
theorem oscOnPiece_const (hK_ne : K.Nonempty) (hlK : ∀ i : ι, Set.MapsTo (l i) K K)
    (w : Dynamics.Word ι) (c : ℝ) : oscOnPiece K l w (fun _ : K ↦ c) = 0 := by
  rw [oscOnPiece_def, Set.Nonempty.image_const (ifsCellSub_nonempty hK_ne hlK w) c,
    csSup_singleton, csInf_singleton, sub_self]

/-- Homogeneous scaling $\mathrm{Osc}_\omega(c \cdot f) = |c|\, \mathrm{Osc}_\omega(f)$. -/
theorem oscOnPiece_smul (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι)
    (c : ℝ) {f : K → ℝ} (hf : Continuous f) :
    oscOnPiece K l w (c • f) = |c| * oscOnPiece K l w f := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa [zero_smul, Pi.zero_def] using oscOnPiece_const hK_ne hlK w 0
  · refine le_antisymm ?_ ?_
    · refine oscOnPiece_le_of_forall_abs_sub_le hK hK_ne hlc hlK w (hf.const_smul c)
        fun x hx x' hx' ↦ ?_
      change |c * f x - c * f x'| ≤ |c| * oscOnPiece K l w f
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_oscOnPiece hK hlc hlK hf hx hx') (abs_nonneg c)
    · rcases exists_mem_ifsCellSub_oscOnPiece_eq hK hK_ne hlc hlK w hf with
        ⟨xmin, hxmin, xmax, hxmax, _, _, hosc⟩
      have hle := abs_sub_le_oscOnPiece hK hlc hlK (hf.const_smul c) hxmax hxmin
      change |c * f xmax - c * f xmin| ≤ oscOnPiece K l w (c • f) at hle
      rwa [← mul_sub, abs_mul, ← hosc,
        abs_of_nonneg (oscOnPiece_nonneg hK hK_ne hlc hlK w hf)] at hle

/-- Triangle inequality $\mathrm{Osc}_\omega(f + g) \le \mathrm{Osc}_\omega(f) +
\mathrm{Osc}_\omega(g)$. -/
theorem oscOnPiece_add_le (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (w : Dynamics.Word ι)
    {f g : K → ℝ} (hf : Continuous f) (hg : Continuous g) :
    oscOnPiece K l w (f + g) ≤ oscOnPiece K l w f + oscOnPiece K l w g := by
  refine oscOnPiece_le_of_forall_abs_sub_le hK hK_ne hlc hlK w (hf.add hg) fun x hx x' hx' ↦ ?_
  calc |(f + g) x - (f + g) x'|
      = |(f x - f x') + (g x - g x')| := by simp [Pi.add_apply]; ring_nf
    _ ≤ |f x - f x'| + |g x - g x'| := abs_add_le _ _
    _ ≤ oscOnPiece K l w f + oscOnPiece K l w g :=
      add_le_add (abs_sub_le_oscOnPiece hK hlc hlK hf hx hx')
        (abs_sub_le_oscOnPiece hK hlc hlK hg hx hx')

end PiecewiseLemmas

end PiecewiseOscillation

section TotalOscillation

variable {m : ℕ} {ι : Type*} [Fintype ι]

section TotalOscExplicit

variable (K : Set (EuclideanSpace ℝ (Fin m)))
  (l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))

/-- Total oscillation $\mathrm{Osc}(k, f) = \sum_{\omega \in \mathcal{N}^k} \mathrm{Osc}_\omega(f)$
of order $k \in \mathbb{N}$ over a finite alphabet $\iota$. -/
noncomputable def totalOsc (k : ℕ) (f : K → ℝ) : ℝ :=
  ∑ w ∈ Dynamics.wordsOfLengthFinset ι k, oscOnPiece K l w f

lemma totalOsc_def (k : ℕ) (f : K → ℝ) :
    totalOsc K l k f = ∑ w ∈ Dynamics.wordsOfLengthFinset ι k, oscOnPiece K l w f := rfl

@[simp]
lemma totalOsc_zero (f : K → ℝ) : totalOsc K l 0 f = oscOnPiece K l [] f := by
  simp [totalOsc, Dynamics.wordsOfLengthFinset_zero]

/-- Recursive decomposition
$\mathrm{Osc}(k + 1, f) = \sum_{i \in \iota} \sum_{\omega \in \iota^k}
\mathrm{Osc}_{i :: \omega}(f)$. -/
theorem totalOsc_succ (k : ℕ) (f : K → ℝ) :
    totalOsc K l (k + 1) f =
      ∑ i : ι, ∑ w ∈ Dynamics.wordsOfLengthFinset ι k, oscOnPiece K l (i :: w) f :=
  sum_wordsOfLengthFinset_succ k (oscOnPiece K l · f)

@[simp]
theorem totalOsc_neg (k : ℕ) (f : K → ℝ) : totalOsc K l k (-f) = totalOsc K l k f := by
  simp [totalOsc_def]

end TotalOscExplicit

section TotalOscLemmas

variable {K : Set (EuclideanSpace ℝ (Fin m))}
  {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}

/-- Nonnegativity $0 \le \mathrm{Osc}(k, f)$ for every $k \in \mathbb{N}$. -/
theorem totalOsc_nonneg (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (k : ℕ)
    {f : K → ℝ} (hf : Continuous f) : 0 ≤ totalOsc K l k f :=
  Finset.sum_nonneg fun w _ ↦ oscOnPiece_nonneg hK hK_ne hlc hlK w hf

@[simp]
theorem totalOsc_const (hK_ne : K.Nonempty) (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (k : ℕ)
    (c : ℝ) : totalOsc K l k (fun _ : K ↦ c) = 0 := by
  simp [totalOsc_def, oscOnPiece_const hK_ne hlK]

/-- Homogeneous scaling $\mathrm{Osc}(k, c \cdot f) = |c|\, \mathrm{Osc}(k, f)$. -/
theorem totalOsc_smul (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (k : ℕ) (c : ℝ)
    {f : K → ℝ} (hf : Continuous f) : totalOsc K l k (c • f) = |c| * totalOsc K l k f := by
  simp only [totalOsc_def, oscOnPiece_smul hK hK_ne hlc hlK _ c hf, ← Finset.mul_sum]

/-- Subadditivity $\mathrm{Osc}(k, f + g) \le \mathrm{Osc}(k, f) + \mathrm{Osc}(k, g)$. -/
theorem totalOsc_add_le (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (k : ℕ)
    {f g : K → ℝ} (hf : Continuous f) (hg : Continuous g) :
    totalOsc K l k (f + g) ≤ totalOsc K l k f + totalOsc K l k g := by
  rw [totalOsc_def, totalOsc_def, totalOsc_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun w _ ↦ oscOnPiece_add_le hK hK_ne hlc hlK w hf hg

end TotalOscLemmas

end TotalOscillation

/-! ### Maximum Ratio, $\Lambda$, Oscillation Seminorm, and Space $\mathcal{C}^\eta(K)$ -/

section OscillationSpaceDefs

variable {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum contraction ratio $\max_{i \in \iota} r_i$ over a finite nonempty index set $\iota$. -/
noncomputable def ifsMaxRatio (r : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty r

lemma ifsMaxRatio_def (r : ι → ℝ) : ifsMaxRatio r = Finset.univ.sup' Finset.univ_nonempty r := rfl

/-- Reciprocal maximum contraction ratio $\Lambda = (\max_{i \in \iota} r_i)^{-1}$. -/
noncomputable def ifsLambda (r : ι → ℝ) : ℝ := (ifsMaxRatio r)⁻¹

lemma ifsLambda_def (r : ι → ℝ) : ifsLambda r = (ifsMaxRatio r)⁻¹ := rfl

@[simp]
lemma inv_ifsLambda (r : ι → ℝ) : (ifsLambda r)⁻¹ = ifsMaxRatio r := inv_inv (ifsMaxRatio r)

lemma le_ifsMaxRatio (r : ι → ℝ) (i : ι) : r i ≤ ifsMaxRatio r :=
  Finset.le_sup' r (Finset.mem_univ i)

/-- Pointwise bound $r_i \le \Lambda^{-1}$ for every $i \in \iota$. -/
theorem r_le_inv_ifsLambda (r : ι → ℝ) (i : ι) : r i ≤ (ifsLambda r)⁻¹ := by
  rw [inv_ifsLambda]; exact le_ifsMaxRatio r i

/-- Positivity $0 < \max_{i \in \iota} r_i$ when $0 < r_i$ for every $i \in \iota$. -/
theorem ifsMaxRatio_pos {r : ι → ℝ} (hr : ∀ i : ι, 0 < r i) : 0 < ifsMaxRatio r :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  lt_of_lt_of_le (hr i₀) (le_ifsMaxRatio r i₀)

/-- Sub-unit bound $\max_{i \in \iota} r_i < 1$ when $r_i < 1$ for every $i \in \iota$. -/
theorem ifsMaxRatio_lt_one {r : ι → ℝ} (hr1 : ∀ i : ι, r i < 1) : ifsMaxRatio r < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hr1 i

/-- Strict expansion bound $1 < \Lambda$ when $0 < r_i < 1$ for every $i \in \iota$. -/
theorem one_lt_ifsLambda {r : ι → ℝ} (hr0 : ∀ i : ι, 0 < r i) (hr1 : ∀ i : ι, r i < 1) :
    1 < ifsLambda r :=
  one_lt_inv_iff₀.mpr ⟨ifsMaxRatio_pos hr0, ifsMaxRatio_lt_one hr1⟩

/-- Positivity $0 < \Lambda$ when $0 < r_i$ for every $i \in \iota$. -/
theorem ifsLambda_pos {r : ι → ℝ} (hr0 : ∀ i : ι, 0 < r i) : 0 < ifsLambda r :=
  inv_pos.mpr (ifsMaxRatio_pos hr0)

/-- Positivity $0 < \log \Lambda$ when $0 < r_i < 1$ for every $i \in \iota$. -/
theorem log_ifsLambda_pos {r : ι → ℝ} (hr0 : ∀ i : ι, 0 < r i) (hr1 : ∀ i : ι, r i < 1) :
    0 < Real.log (ifsLambda r) :=
  Real.log_pos (one_lt_ifsLambda hr0 hr1)

/-- Denominator identity $\Lambda^{k(\log_\Lambda N - \eta)} = N^k \Lambda^{-k \eta}$ for
$\Lambda > 1$. -/
theorem ifsLambda_rpow_sub_eq_card_pow_mul {r : ι → ℝ} (hΛ : 1 < ifsLambda r) (η : ℝ) (k : ℕ) :
    (ifsLambda r) ^ ((k : ℝ) * (Real.logb (ifsLambda r) (Fintype.card ι : ℝ) - η)) =
      (Fintype.card ι : ℝ) ^ k * (ifsLambda r) ^ (-(k : ℝ) * η) := by
  have hΛ_pos : 0 < ifsLambda r := zero_lt_one.trans hΛ
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hexp : (k : ℝ) * (Real.logb (ifsLambda r) (Fintype.card ι : ℝ) - η) =
      Real.logb (ifsLambda r) (Fintype.card ι : ℝ) * (k : ℝ) + (-(k : ℝ) * η) := by ring
  rw [hexp, Real.rpow_add hΛ_pos, Real.rpow_mul hΛ_pos.le,
    Real.rpow_logb hΛ_pos hΛ.ne' hN_pos, Real.rpow_natCast]

section OscSeminormExplicit

variable (K : Set (EuclideanSpace ℝ (Fin m)))
  (l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (r : ι → ℝ)

/-- Extended-real oscillation seminorm
$[f]_\eta = \sup_{k \ge 1} \frac{\mathrm{Osc}(k, f)}{\Lambda^{k(\log_\Lambda N - \eta)}} \in
\mathbb{R}_{\ge 0}^\infty$ indexed over $k + 1 \in \{1, 2, \dots\}$. -/
noncomputable def oscESeminorm (η : ℝ) (f : K → ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal
    (totalOsc K l (k + 1) f /
      (ifsLambda r) ^ (((k + 1 : ℕ) : ℝ) * (Real.logb (ifsLambda r) (Fintype.card ι : ℝ) - η)))

lemma oscESeminorm_def (η : ℝ) (f : K → ℝ) :
    oscESeminorm K l r η f = ⨆ k : ℕ, ENNReal.ofReal (totalOsc K l (k + 1) f /
      (ifsLambda r) ^
        (((k + 1 : ℕ) : ℝ) * (Real.logb (ifsLambda r) (Fintype.card ι : ℝ) - η))) := rfl

/-- Real-valued oscillation seminorm
$[f]_\eta = (\mathrm{oscESeminorm}\,K\,l\,r\,\eta\,f).\mathrm{toReal}$. -/
noncomputable def oscSeminorm (η : ℝ) (f : K → ℝ) : ℝ := (oscESeminorm K l r η f).toReal

lemma oscSeminorm_def (η : ℝ) (f : K → ℝ) :
    oscSeminorm K l r η f = (oscESeminorm K l r η f).toReal := rfl

lemma oscSeminorm_nonneg (η : ℝ) (f : K → ℝ) : 0 ≤ oscSeminorm K l r η f :=
  ENNReal.toReal_nonneg

@[simp]
theorem oscESeminorm_neg (η : ℝ) (f : K → ℝ) :
    oscESeminorm K l r η (-f) = oscESeminorm K l r η f := by simp [oscESeminorm_def]

@[simp]
theorem oscSeminorm_neg (η : ℝ) (f : K → ℝ) :
    oscSeminorm K l r η (-f) = oscSeminorm K l r η f := by simp [oscSeminorm_def]

/-- Membership predicate $f \in \mathcal{C}^\eta(K)$ for the oscillation space on $K$:
$f : K \to \mathbb{R}$ is continuous and has finite oscillation seminorm $[f]_\eta < \infty$. -/
def MemOscSpace (η : ℝ) (f : K → ℝ) : Prop := Continuous f ∧ oscESeminorm K l r η f < ⊤

lemma memOscSpace_def (η : ℝ) (f : K → ℝ) :
    MemOscSpace K l r η f = (Continuous f ∧ oscESeminorm K l r η f < ⊤) := rfl

end OscSeminormExplicit

section OscSpaceLemmas

variable {K : Set (EuclideanSpace ℝ (Fin m))}
  {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {r : ι → ℝ}

@[simp, grind =]
lemma memOscSpace_iff {η : ℝ} {f : K → ℝ} :
    MemOscSpace K l r η f ↔ Continuous f ∧ oscESeminorm K l r η f < ⊤ := Iff.rfl

lemma MemOscSpace.continuous {η : ℝ} {f : K → ℝ} (hf : MemOscSpace K l r η f) : Continuous f :=
  hf.1

lemma MemOscSpace.oscESeminorm_lt_top {η : ℝ} {f : K → ℝ} (hf : MemOscSpace K l r η f) :
    oscESeminorm K l r η f < ⊤ := hf.2

lemma MemOscSpace.ofReal_oscSeminorm {η : ℝ} {f : K → ℝ} (hf : MemOscSpace K l r η f) :
    ENNReal.ofReal (oscSeminorm K l r η f) = oscESeminorm K l r η f :=
  ENNReal.ofReal_toReal hf.oscESeminorm_lt_top.ne

/-- Level-$k$ total oscillation bound for $f \in \mathcal{C}^\eta(K)$ and $k \ge 1$ when
$0 < \Lambda$: $\mathrm{Osc}(k, f) \le [f]_\eta\, \Lambda^{k(\log_\Lambda N - \eta)}$. -/
theorem MemOscSpace.totalOsc_le (hΛ : 0 < ifsLambda r) {η : ℝ} {f : K → ℝ}
    (hf : MemOscSpace K l r η f) {k : ℕ} (hk : 1 ≤ k) :
    totalOsc K l k f ≤ oscSeminorm K l r η f *
      (ifsLambda r) ^ ((k : ℝ) * (Real.logb (ifsLambda r) (Fintype.card ι : ℝ) - η)) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  set denom :=
    (ifsLambda r) ^ (((j + 1 : ℕ) : ℝ) * (Real.logb (ifsLambda r) (Fintype.card ι : ℝ) - η))
  have hle_e : ENNReal.ofReal (totalOsc K l (j + 1) f / denom) ≤ oscESeminorm K l r η f :=
    le_iSup (fun n : ℕ ↦ ENNReal.ofReal (totalOsc K l (n + 1) f / (ifsLambda r) ^
      (((n + 1 : ℕ) : ℝ) * (Real.logb (ifsLambda r) (Fintype.card ι : ℝ) - η)))) j
  have hle_r : totalOsc K l (j + 1) f / denom ≤ oscSeminorm K l r η f := by
    by_cases hnonneg : 0 ≤ totalOsc K l (j + 1) f / denom
    · rwa [← ENNReal.ofReal_le_ofReal_iff (oscSeminorm_nonneg K l r η f), hf.ofReal_oscSeminorm]
    · exact (le_of_not_ge hnonneg).trans (oscSeminorm_nonneg K l r η f)
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hΛ _)).mp hle_r

/-- Expanded level-$k$ total oscillation bound for $f \in \mathcal{C}^\eta(K)$, $k \ge 1$, and
$1 < \Lambda$: $\mathrm{Osc}(k, f) \le [f]_\eta\, N^k\, \Lambda^{-k \eta}$. -/
theorem MemOscSpace.totalOsc_le_card_mul (hΛ : 1 < ifsLambda r) {η : ℝ} {f : K → ℝ}
    (hf : MemOscSpace K l r η f) {k : ℕ} (hk : 1 ≤ k) :
    totalOsc K l k f ≤
      oscSeminorm K l r η f * (Fintype.card ι : ℝ) ^ k * (ifsLambda r) ^ (-(k : ℝ) * η) := by
  have h := hf.totalOsc_le (zero_lt_one.trans hΛ) hk
  rwa [ifsLambda_rpow_sub_eq_card_pow_mul hΛ η k, ← mul_assoc] at h

/-- Sufficient criterion for membership in $\mathcal{C}^\eta(K)$ and $[f]_\eta \le C$. -/
theorem memOscSpace_of_forall_totalOsc_le (hΛ : 0 < ifsLambda r) {η : ℝ} {f : K → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k : ℕ, 1 ≤ k → totalOsc K l k f ≤
      C * (ifsLambda r) ^ ((k : ℝ) * (Real.logb (ifsLambda r) (Fintype.card ι : ℝ) - η))) :
    MemOscSpace K l r η f ∧ oscSeminorm K l r η f ≤ C := by
  have hle_e : oscESeminorm K l r η f ≤ ENNReal.ofReal C := iSup_le fun j ↦
    ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Real.rpow_pos_of_pos hΛ _)).mpr
      (hbound (j + 1) (Nat.succ_le_succ (Nat.zero_le j))))
  exact ⟨⟨hf, hle_e.trans_lt ENNReal.ofReal_lt_top⟩,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e).trans_eq (ENNReal.toReal_ofReal hC)⟩

/-- Every constant function on $K$ belongs to $\mathcal{C}^\eta(K)$. -/
theorem memOscSpace_const (hK_ne : K.Nonempty) (hlK : ∀ i : ι, Set.MapsTo (l i) K K)
    (r : ι → ℝ) (η c : ℝ) : MemOscSpace K l r η (fun _ : K ↦ c) :=
  ⟨continuous_const, by simp [oscESeminorm_def, totalOsc_const hK_ne hlK]⟩

@[simp]
theorem oscSeminorm_const (hK_ne : K.Nonempty) (hlK : ∀ i : ι, Set.MapsTo (l i) K K)
    (r : ι → ℝ) (η c : ℝ) : oscSeminorm K l r η (fun _ : K ↦ c) = 0 := by
  simp [oscSeminorm_def, oscESeminorm_def, totalOsc_const hK_ne hlK]

/-- Closure of $\mathcal{C}^\eta(K)$ under negation. -/
theorem MemOscSpace.neg {η : ℝ} {f : K → ℝ} (hf : MemOscSpace K l r η f) :
    MemOscSpace K l r η (-f) := ⟨hf.continuous.neg, by simpa using hf.oscESeminorm_lt_top⟩

/-- Closure of $\mathcal{C}^\eta(K)$ under addition, together with subadditivity of $[f]_\eta$. -/
theorem MemOscSpace.add_and_oscSeminorm_le (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, Set.MapsTo (l i) K K)
    (hΛ : 0 < ifsLambda r) {η : ℝ} {f g : K → ℝ}
    (hf : MemOscSpace K l r η f) (hg : MemOscSpace K l r η g) :
    MemOscSpace K l r η (f + g) ∧
      oscSeminorm K l r η (f + g) ≤ oscSeminorm K l r η f + oscSeminorm K l r η g := by
  refine memOscSpace_of_forall_totalOsc_le hΛ (hf.continuous.add hg.continuous)
    (add_nonneg (oscSeminorm_nonneg K l r η f) (oscSeminorm_nonneg K l r η g)) fun k hk ↦ ?_
  calc totalOsc K l k (f + g)
      ≤ totalOsc K l k f + totalOsc K l k g :=
        totalOsc_add_le hK hK_ne hlc hlK k hf.continuous hg.continuous
    _ ≤ oscSeminorm K l r η f *
          (ifsLambda r) ^ ((k : ℝ) * (Real.logb (ifsLambda r) (Fintype.card ι : ℝ) - η)) +
        oscSeminorm K l r η g *
          (ifsLambda r) ^ ((k : ℝ) * (Real.logb (ifsLambda r) (Fintype.card ι : ℝ) - η)) :=
        add_le_add (hf.totalOsc_le hΛ hk) (hg.totalOsc_le hΛ hk)
    _ = (oscSeminorm K l r η f + oscSeminorm K l r η g) *
          (ifsLambda r) ^ ((k : ℝ) * (Real.logb (ifsLambda r) (Fintype.card ι : ℝ) - η)) := by ring

/-- Closure of $\mathcal{C}^\eta(K)$ under addition. -/
theorem MemOscSpace.add (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, Set.MapsTo (l i) K K)
    (hΛ : 0 < ifsLambda r) {η : ℝ} {f g : K → ℝ}
    (hf : MemOscSpace K l r η f) (hg : MemOscSpace K l r η g) : MemOscSpace K l r η (f + g) :=
  (hf.add_and_oscSeminorm_le hK hK_ne hlc hlK hΛ hg).1

/-- Closure of $\mathcal{C}^\eta(K)$ under subtraction. -/
theorem MemOscSpace.sub (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, Set.MapsTo (l i) K K)
    (hΛ : 0 < ifsLambda r) {η : ℝ} {f g : K → ℝ}
    (hf : MemOscSpace K l r η f) (hg : MemOscSpace K l r η g) : MemOscSpace K l r η (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hK hK_ne hlc hlK hΛ hg.neg

/-- Closure of $\mathcal{C}^\eta(K)$ under scalar multiplication. -/
theorem MemOscSpace.smul (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, Set.MapsTo (l i) K K)
    (hΛ : 0 < ifsLambda r) {η : ℝ} (c : ℝ) {f : K → ℝ}
    (hf : MemOscSpace K l r η f) : MemOscSpace K l r η (c • f) := by
  refine (memOscSpace_of_forall_totalOsc_le hΛ (hf.continuous.const_smul c)
    (mul_nonneg (abs_nonneg c) (oscSeminorm_nonneg K l r η f)) fun k hk ↦ ?_).1
  rw [totalOsc_smul hK hK_ne hlc hlK k c hf.continuous, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.totalOsc_le hΛ hk) (abs_nonneg c)

/-- Exponent monotonicity: if $\eta_1 \le \eta_2$ and $1 < \Lambda$, then
$\mathcal{C}^{\eta_2}(K) \subseteq \mathcal{C}^{\eta_1}(K)$. -/
theorem MemOscSpace.mono_exp {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (hΛ : 1 < ifsLambda r)
    {f : K → ℝ} (hf : MemOscSpace K l r η₂ f) : MemOscSpace K l r η₁ f := by
  refine (memOscSpace_of_forall_totalOsc_le (zero_lt_one.trans hΛ) hf.continuous
    (oscSeminorm_nonneg K l r η₂ f) fun k hk ↦ ?_).1
  refine (hf.totalOsc_le (zero_lt_one.trans hΛ) hk).trans
    (mul_le_mul_of_nonneg_left ?_ (oscSeminorm_nonneg K l r η₂ f))
  exact Real.rpow_le_rpow_of_exponent_le hΛ.le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hη _) (Nat.cast_nonneg k))

end OscSpaceLemmas

end OscillationSpaceDefs

/-! ### Embedding of Hölder, Lipschitz, and Multilinear Functions into $\mathcal{C}^\eta(K)$ -/

section HolderEmbedding

variable {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
  {K : Set (EuclideanSpace ℝ (Fin m))}
  {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {r : ι → ℝ}

private lemma dist_wordMap_le_inv_ifsLambda_pow
    (hr0 : ∀ i : ι, 0 < r i) (hc : ∀ i : ι, IsContractionWith (r i) (l i))
    (w : Dynamics.Word ι) (x y : EuclideanSpace ℝ (Fin m)) :
    dist (Dynamics.wordMap l w x) (Dynamics.wordMap l w y) ≤
      ((ifsLambda r)⁻¹) ^ w.length * dist x y := by
  have hmax_nn : 0 ≤ (ifsLambda r)⁻¹ := by rw [inv_ifsLambda]; exact (ifsMaxRatio_pos hr0).le
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.length_cons, pow_succ', Dynamics.wordMap_cons]
    calc dist (l i (Dynamics.wordMap l w x)) (l i (Dynamics.wordMap l w y))
        ≤ r i * dist (Dynamics.wordMap l w x) (Dynamics.wordMap l w y) := (hc i).dist_le _ _
      _ ≤ (ifsLambda r)⁻¹ * (((ifsLambda r)⁻¹) ^ w.length * dist x y) :=
        mul_le_mul (r_le_inv_ifsLambda r i) ih dist_nonneg hmax_nn
      _ = (ifsLambda r)⁻¹ * ((ifsLambda r)⁻¹) ^ w.length * dist x y := by ring

/-- Explicit Hölder oscillation-seminorm estimate: if $|f(x) - f(x')| \le H\, d(x, x')^\eta$ on a
nonempty compact contraction-invariant set $K$ with $\eta \ge 0$ and $H \ge 0$, then
$f \in \mathcal{C}^\eta(K)$ and $[f]_\eta \le H\, \mathrm{diam}(K)^\eta$. -/
theorem oscSeminorm_le_of_holder (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hr0 : ∀ i : ι, 0 < r i) (hc : ∀ i : ι, IsContractionWith (r i) (l i))
    (hlK : ∀ i : ι, Set.MapsTo (l i) K K)
    {η H : ℝ} (hη : 0 ≤ η) (hH : 0 ≤ H) {f : K → ℝ} (hf_cont : Continuous f)
    (hf_hold : ∀ x x' : K, dist (f x) (f x') ≤ H * dist x x' ^ η) :
    MemOscSpace K l r η f ∧ oscSeminorm K l r η f ≤ H * (Metric.diam K) ^ η := by
  have hΛ1 : 1 < ifsLambda r := one_lt_ifsLambda hr0 fun i ↦ (hc i).lt_one
  have hΛ0 : 0 < ifsLambda r := zero_lt_one.trans hΛ1
  have hlc : ∀ i : ι, Continuous (l i) := fun i ↦ (hc i).continuous
  refine memOscSpace_of_forall_totalOsc_le hΛ0 hf_cont
    (mul_nonneg hH (Real.rpow_nonneg Metric.diam_nonneg η)) fun k _ ↦ ?_
  have hpiece : ∀ w ∈ Dynamics.wordsOfLengthFinset ι k,
      oscOnPiece K l w f ≤ H * (Metric.diam K) ^ η * (ifsLambda r) ^ (-(k : ℝ) * η) := by
    intro w hw; have hw_len : w.length = k := Dynamics.mem_wordsOfLengthFinset_iff.mp hw
    refine oscOnPiece_le_of_forall_abs_sub_le hK hK_ne hlc hlK w hf_cont fun x hx x' hx' ↦ ?_
    rcases mem_ifsCellSub_iff_exists_wordMap.mp hx with ⟨y, hy⟩
    rcases mem_ifsCellSub_iff_exists_wordMap.mp hx' with ⟨y', hy'⟩
    have hdist_xy : dist x x' ≤ ((ifsLambda r)⁻¹) ^ k * Metric.diam K := by
      calc dist x x' = dist (Dynamics.wordMap l w y.1) (Dynamics.wordMap l w y'.1) := by
            change dist x.1 x'.1 = _; rw [hy, hy']
        _ ≤ ((ifsLambda r)⁻¹) ^ k * dist y.1 y'.1 :=
          hw_len ▸ dist_wordMap_le_inv_ifsLambda_pow hr0 hc w y.1 y'.1
        _ ≤ ((ifsLambda r)⁻¹) ^ k * Metric.diam K :=
          mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hK.isBounded y.2 y'.2)
            (pow_nonneg (inv_nonneg.mpr hΛ0.le) k)
    have hrpow : ((ifsLambda r)⁻¹ ^ k) ^ η = (ifsLambda r) ^ (-(k : ℝ) * η) := by
      rw [← Real.rpow_natCast, Real.inv_rpow hΛ0.le, ← Real.rpow_neg hΛ0.le,
        ← Real.rpow_mul hΛ0.le]
    calc |f x - f x'| = dist (f x) (f x') := (Real.dist_eq _ _).symm
      _ ≤ H * dist x x' ^ η := hf_hold x x'
      _ ≤ H * (((ifsLambda r)⁻¹) ^ k * Metric.diam K) ^ η :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist_xy hη) hH
      _ = H * (((ifsLambda r)⁻¹ ^ k) ^ η * (Metric.diam K) ^ η) := by
        rw [Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hΛ0.le) k) Metric.diam_nonneg]
      _ = H * (Metric.diam K) ^ η * (ifsLambda r) ^ (-(k : ℝ) * η) := by rw [hrpow]; ring
  calc totalOsc K l k f
      ≤ ∑ _w ∈ Dynamics.wordsOfLengthFinset ι k,
          (H * (Metric.diam K) ^ η * (ifsLambda r) ^ (-(k : ℝ) * η)) := Finset.sum_le_sum hpiece
    _ = H * (Metric.diam K) ^ η * ((Fintype.card ι : ℝ) ^ k * (ifsLambda r) ^ (-(k : ℝ) * η)) := by
        simp [Dynamics.card_wordsOfLengthFinset]; ring
    _ = H * (Metric.diam K) ^ η *
          (ifsLambda r) ^ ((k : ℝ) * (Real.logb (ifsLambda r) (Fintype.card ι : ℝ) - η)) := by
        rw [ifsLambda_rpow_sub_eq_card_pow_mul hΛ1 η k]

/-- Every $\eta$-Hölder continuous function $f : K \to \mathbb{R}$ with exponent $\eta \in (0, 1]$
belongs to the oscillation space $\mathcal{C}^\eta(K)$. -/
theorem memOscSpace_of_isHolderWithExp (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hr0 : ∀ i : ι, 0 < r i) (hc : ∀ i : ι, IsContractionWith (r i) (l i))
    (hlK : ∀ i : ι, Set.MapsTo (l i) K K) {η : ℝ} {f : K → ℝ} (hf : IsHolderWithExp η f) :
    MemOscSpace K l r η f := by
  rcases hf with ⟨hη, H, hH, hdist⟩
  exact (oscSeminorm_le_of_holder hK hK_ne hr0 hc hlK hη.1.le hH
    (IsHolderWithExp.continuous ⟨hη, H, hH, hdist⟩) hdist).1

/-- If $f : K \to \mathbb{R}$ is $\alpha$-Hölder continuous with $\alpha \in (0, 1]$, then
$f \in \mathcal{C}^\eta(K)$ for every $\eta \in [0, \alpha]$. -/
theorem memOscSpace_of_isHolderWithExp_of_le (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hr0 : ∀ i : ι, 0 < r i) (hc : ∀ i : ι, IsContractionWith (r i) (l i))
    (hlK : ∀ i : ι, Set.MapsTo (l i) K K) {η α : ℝ} (hη : η ∈ Set.Icc 0 α) {f : K → ℝ}
    (hf : IsHolderWithExp α f) : MemOscSpace K l r η f :=
  (memOscSpace_of_isHolderWithExp hK hK_ne hr0 hc hlK hf).mono_exp hη.2
    (one_lt_ifsLambda hr0 fun i ↦ (hc i).lt_one)

/-- Every function $F : \mathbb{R}^m \to \mathbb{R}$ that is Lipschitz on $K$ restricts to an
element of $\mathcal{C}^\eta(K)$ for every $\eta \in [0, 1]$. -/
theorem memOscSpace_of_lipschitzOnWith (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hr0 : ∀ i : ι, 0 < r i) (hc : ∀ i : ι, IsContractionWith (r i) (l i))
    (hlK : ∀ i : ι, Set.MapsTo (l i) K K) {C : ℝ≥0} {F : EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : LipschitzOnWith C F K) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    MemOscSpace K l r η (K.domRestrict F) := by
  refine memOscSpace_of_isHolderWithExp_of_le hK hK_ne hr0 hc hlK hη
    ⟨⟨zero_lt_one, le_rfl⟩, (C : ℝ), C.coe_nonneg, fun x x' ↦ ?_⟩
  rw [Real.rpow_one]; exact hF.dist_le_mul x.1 x.2 x'.1 x'.2

/-- Every affine map $A : \mathbb{R}^m \to^{\mathrm{a}} \mathbb{R}$ restricts to an element of
$\mathcal{C}^\eta(K)$ for every $\eta \in [0, 1]$. -/
theorem memOscSpace_affineMap (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hr0 : ∀ i : ι, 0 < r i) (hc : ∀ i : ι, IsContractionWith (r i) (l i))
    (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (A : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] ℝ)
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) : MemOscSpace K l r η (K.domRestrict A) := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := A.linear.toContinuousLinearMap
  have hlip : LipschitzWith ‖L‖₊ A := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hv : A x - A y = L (x - y) := by
      simpa [L, vsub_eq_sub] using (A.linear_apply_vsub x y).symm
    rw [Real.dist_eq, hv, ← Real.norm_eq_abs, dist_eq_norm]
    exact L.le_opNorm (x - y)
  exact memOscSpace_of_lipschitzOnWith hK hK_ne hr0 hc hlK hlip.lipschitzOnWith hη

/-- Every multilinear polynomial `multilinearFun e` restricts to an element of
$\mathcal{C}^\eta(K)$ for every $\eta \in [0, 1]$. -/
theorem memOscSpace_multilinearFun (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hr0 : ∀ i : ι, 0 < r i) (hc : ∀ i : ι, IsContractionWith (r i) (l i))
    (hlK : ∀ i : ι, Set.MapsTo (l i) K K) (e : Finset (Fin m) → ℝ)
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    MemOscSpace K l r η (K.domRestrict (multilinearFun e)) := by
  obtain ⟨R, hR0, hRK⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ‖x‖ ≤ R := by
    rcases hK.isBounded.subset_closedBall 0 with ⟨R, hR⟩
    refine ⟨max R 0, le_max_right R 0, fun x hx ↦ ?_⟩
    have hxR : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hx)
    rw [dist_zero_right] at hxR; exact hxR.trans (le_max_left R 0)
  have hcoord_abs : ∀ (j : Fin m) (x y : EuclideanSpace ℝ (Fin m)),
      |x j - y j| ≤ dist x y := fun j x y ↦ by
    rw [← Real.norm_eq_abs, dist_eq_norm]; exact PiLp.norm_apply_le (x - y) j
  have hprod_lip : ∀ s : Finset (Fin m),
      ∃ C : ℝ≥0, LipschitzOnWith C (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ j ∈ s, x j) K := by
    intro s; classical
    refine Finset.induction_on s ⟨0, by simp⟩ fun j s hjs ⟨Cs, hCs⟩ ↦ ?_
    have hb1 : ∀ (i : Fin m), ∀ x ∈ K, |x i| ≤ R := fun i x hx ↦
      Real.norm_eq_abs (x i) ▸ (PiLp.norm_apply_le x i).trans (hRK x hx)
    have hb2 : ∀ x ∈ K, |∏ i ∈ s, x i| ≤ R ^ s.card := fun x hx ↦ by
      rw [Finset.abs_prod]
      calc ∏ i ∈ s, |x i|
          ≤ ∏ _i ∈ s, R := by gcongr with i; exact hb1 i x hx
        _ = R ^ s.card := by simp
    set M : ℝ := (Cs : ℝ) * R + R ^ s.card
    have hM0 : 0 ≤ M := by positivity
    refine ⟨Real.toNNReal M, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [Real.coe_toNNReal M hM0, Finset.prod_insert hjs, Finset.prod_insert hjs, Real.dist_eq]
    calc |x j * (∏ i ∈ s, x i) - y j * (∏ i ∈ s, y i)|
        = |x j * ((∏ i ∈ s, x i) - (∏ i ∈ s, y i)) + (x j - y j) * (∏ i ∈ s, y i)| := by ring_nf
      _ ≤ |x j| * |(∏ i ∈ s, x i) - (∏ i ∈ s, y i)| + |x j - y j| * |∏ i ∈ s, y i| := by
        simpa only [abs_mul] using abs_add_le
          (x j * ((∏ i ∈ s, x i) - (∏ i ∈ s, y i))) ((x j - y j) * (∏ i ∈ s, y i))
      _ ≤ R * ((Cs : ℝ) * dist x y) + dist x y * R ^ s.card :=
        add_le_add
          (mul_le_mul (hb1 j x hx)
            (Real.dist_eq (∏ i ∈ s, x i) (∏ i ∈ s, y i) ▸ hCs.dist_le_mul x hx y hy)
            (abs_nonneg _) hR0)
          (mul_le_mul (hcoord_abs j x y) (hb2 y hy) (abs_nonneg _) dist_nonneg)
      _ = M * dist x y := by dsimp [M]; ring
  choose Cprod hCprod using hprod_lip
  set Ctot : ℝ := ∑ J : Finset (Fin m), |e J| * (Cprod J : ℝ)
  have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg fun _ _ ↦ by positivity
  have htot_lip : LipschitzOnWith (Real.toNNReal Ctot) (multilinearFun e) K := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal Ctot hCtot0, Real.dist_eq]
    change |(∑ J : Finset (Fin m), e J * ∏ j ∈ J, x j) -
      ∑ J : Finset (Fin m), e J * ∏ j ∈ J, y j| ≤ Ctot * dist x y
    rw [← Finset.sum_sub_distrib]
    calc |∑ J : Finset (Fin m), (e J * (∏ j ∈ J, x j) - e J * (∏ j ∈ J, y j))|
        ≤ ∑ J : Finset (Fin m), |e J| * |(∏ j ∈ J, x j) - (∏ j ∈ J, y j)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun J _ ↦ ?_)
          rw [← mul_sub, abs_mul]
      _ ≤ ∑ J : Finset (Fin m), |e J| * ((Cprod J : ℝ) * dist x y) :=
          Finset.sum_le_sum fun J _ ↦ mul_le_mul_of_nonneg_left
            (Real.dist_eq (∏ j ∈ J, x j) (∏ j ∈ J, y j) ▸ (hCprod J).dist_le_mul x hx y hy)
            (abs_nonneg _)
      _ = Ctot * dist x y := by
          dsimp [Ctot]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  exact memOscSpace_of_lipschitzOnWith hK hK_ne hr0 hc hlK htot_lip hη

end HolderEmbedding

/-! ### One-Dimensional Bounded Variation Equivalence and Similarity Counterexample -/

section BoundedVariationDimOne

/-- Canonical isometric equivalence between $[x_{0,0}, x_{0,n_0}] \subseteq \mathbb{R}$ and the
one-dimensional box `cubeBox G` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def cubeIntervalIsometryEquiv (G : CubeGrid 1) :
    Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0) ≃ᵢ cubeBox G where
  toFun t := ⟨WithLp.toLp 2 (fun _ ↦ t.1), fun u ↦ by rw [Subsingleton.elim u 0]; exact t.2⟩
  invFun x := ⟨x.1 0, x.2 0⟩
  left_inv t := by ext; rfl
  right_inv x := by ext u; rw [Subsingleton.elim u 0]
  isometry_toFun := Isometry.of_dist_eq fun t₁ t₂ ↦ by
    have hsq : dist (WithLp.toLp 2 (fun _ : Fin 1 ↦ t₁.1) : EuclideanSpace ℝ (Fin 1))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ t₂.1)) ^ 2 = dist t₁ t₂ ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_one]; rfl
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

@[simp, grind =]
lemma cubeIntervalIsometryEquiv_apply_val (G : CubeGrid 1)
    (t : Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0)) (u : Fin 1) :
    (cubeIntervalIsometryEquiv G t).1 u = t.1 := rfl

@[simp, grind =]
lemma cubeIntervalIsometryEquiv_symm_apply (G : CubeGrid 1) (x : cubeBox G) :
    ((cubeIntervalIsometryEquiv G).symm x).1 = x.1 0 := rfl

private lemma mapsTo_cubeIFSMap_cubeBox {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G) :
    Set.MapsTo (cubeIFSMap G ε i) (cubeBox G) (cubeBox G) := fun x hx ↦
  iUnion_cubeIFSMap_cubeBox G ε ▸ Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩

private lemma image_ifsCellSub_cubeIFSMap_dim_one (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool) (w : Dynamics.Word (CubeIndex G)) (F : ℝ → ℝ) :
    (fun x : cubeBox G ↦ F (x.1 0)) '' ifsCellSub (cubeBox G) (cubeIFSMap G ε) w =
      F '' Set.Icc (cubeCoordWordLeft G ε 0 (w.map (· 0)))
        (cubeCoordWordRight G ε 0 (w.map (· 0))) := by
  ext z; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ifsCellSub_iff, Dynamics.ifsCell_def, image_wordMap_cubeIFSMap_cubeBox] at hx
    exact ⟨x.1 0, hx 0, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have ht_cell : (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1)) ∈
        Dynamics.ifsCell (cubeIFSMap G ε) (cubeBox G) w := by
      rw [Dynamics.ifsCell_def, image_wordMap_cubeIFSMap_cubeBox]
      intro u; rw [Subsingleton.elim u 0]; exact ht
    exact ⟨⟨WithLp.toLp 2 (fun _ ↦ t), Dynamics.ifsCell_subset_of_mapsTo
      (fun i ↦ (mapsTo_cubeIFSMap_cubeBox G ε i).image_subset) w ht_cell⟩, ht_cell, rfl⟩

private def wordDimOneEquiv (G : CubeGrid 1) (k : ℕ) :
    {w // w ∈ Dynamics.wordsOfLengthFinset (CubeIndex G) k} ≃
      {v // v ∈ Dynamics.wordsOfLengthFinset (Fin (G.subdiv 0)) k} where
  toFun w := ⟨w.1.map (· 0), by
    simpa [Dynamics.mem_wordsOfLengthFinset_iff] using Dynamics.mem_wordsOfLengthFinset_iff.mp w.2⟩
  invFun v := ⟨v.1.map (fun j u ↦ (Subsingleton.elim u 0).symm ▸ j), by
    simpa [Dynamics.mem_wordsOfLengthFinset_iff] using Dynamics.mem_wordsOfLengthFinset_iff.mp v.2⟩
  left_inv w := by
    apply Subtype.ext; dsimp only; rw [List.map_map]; convert List.map_id w.1
    ext i u; rw [Subsingleton.elim u 0]; rfl
  right_inv v := by
    apply Subtype.ext; dsimp only; rw [List.map_map]; convert List.map_id v.1; ext j; rfl

private lemma sum_words_cubeIndex_dim_one {M : Type*} [AddCommMonoid M] (G : CubeGrid 1) (k : ℕ)
    (g : Dynamics.Word (Fin (G.subdiv 0)) → M) :
    ∑ w ∈ Dynamics.wordsOfLengthFinset (CubeIndex G) k, g (w.map (· 0)) =
      ∑ v ∈ Dynamics.wordsOfLengthFinset (Fin (G.subdiv 0)) k, g v := by
  rw [← Finset.sum_attach, ← Finset.sum_attach (s := Dynamics.wordsOfLengthFinset _ k)]
  exact Equiv.sum_comp (wordDimOneEquiv G k) (fun v ↦ g v.1)

private lemma Icc_cubeCoordWord_subset (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool) (v : Dynamics.Word (Fin (G.subdiv 0))) :
    Set.Icc (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v) ⊆
      Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0) := by
  rw [← image_wordMap_cubeCoordMap_Icc]
  exact Dynamics.ifsCell_subset_of_mapsTo (fun idx ↦ by
    rw [image_cubeCoordMap_Icc]
    exact Icc_subset_Icc (nodes_mem_Icc G 0 idx.castSucc).1 (nodes_mem_Icc G 0 idx.succ).2) v

private lemma Ioo_cubeCoordWord_cons_subset_nodes (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool) (j : Fin (G.subdiv 0))
    (v : Dynamics.Word (Fin (G.subdiv 0))) :
    Set.Ioo (cubeCoordWordLeft G ε 0 (j :: v)) (cubeCoordWordRight G ε 0 (j :: v)) ⊆
      Set.Ioo (G.nodes 0 j.castSucc) (G.nodes 0 j.succ) := by
  have hsub := Icc_cubeCoordWord_subset G ε v
  have hL := hsub (left_mem_Icc.mpr (cubeCoordWordLeft_lt_right G ε 0 v).le)
  have hR := hsub (right_mem_Icc.mpr (cubeCoordWordLeft_lt_right G ε 0 v).le)
  rw [← image_wordMap_cubeCoordMap_Ioo G ε 0 (j :: v), Dynamics.wordMap_cons, image_comp,
    image_wordMap_cubeCoordMap_Ioo G ε 0 v, ← image_cubeCoordMap_Ioo G ε 0 j]
  exact image_mono fun _ ht ↦ ⟨lt_of_le_of_lt hL.1 ht.1, lt_of_lt_of_le ht.2 hR.2⟩

private lemma eVariationOn_comp_cubeCoordMap (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool) (j : Fin (G.subdiv 0)) (F : ℝ → ℝ) (t : Set ℝ) :
    eVariationOn (F ∘ cubeCoordMap G ε 0 j) t = eVariationOn F (cubeCoordMap G ε 0 j '' t) := by
  have hr := cubeCoordRatio_pos G 0 j
  by_cases hε : ε 0 j
  · refine eVariationOn.comp_eq_of_antitoneOn F _ fun x _ y _ hxy ↦ ?_
    have hsub := cubeCoordMap_sub G ε 0 j y x
    simp only [hε, ↓reduceIte] at hsub; linarith [mul_nonneg hr.le (sub_nonneg.mpr hxy)]
  · refine eVariationOn.comp_eq_of_monotoneOn F _ fun x _ y _ hxy ↦ ?_
    have hsub := cubeCoordMap_sub G ε 0 j y x
    simp only [hε, Bool.false_eq_true, ↓reduceIte] at hsub
    linarith [mul_nonneg hr.le (sub_nonneg.mpr hxy)]

private lemma sum_eVariationOn_nodes_dim_one (G : CubeGrid 1) (F : ℝ → ℝ) :
    ∑ j : Fin (G.subdiv 0), eVariationOn F (Set.Icc (G.nodes 0 j.castSucc) (G.nodes 0 j.succ)) =
      eVariationOn F (Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0)) := by
  let Iseq : ℕ → ℝ := fun k ↦
    G.nodes 0 ⟨min k (G.subdiv 0), Nat.lt_succ_of_le (Nat.min_le_right k (G.subdiv 0))⟩
  have hmono : Monotone Iseq := fun k₁ k₂ hk ↦
    (G.strictMono_nodes 0).monotone (Fin.le_def.mpr (by dsimp; omega))
  have hsum := eVariationOn.sum' F hmono (n := G.subdiv 0)
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  have hL : ∑ j : Fin (G.subdiv 0),
        eVariationOn F (Set.Icc (G.nodes 0 j.castSucc) (G.nodes 0 j.succ)) =
      ∑ j : Fin (G.subdiv 0), eVariationOn F (Set.Icc (Iseq j.1) (Iseq (j.1 + 1))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (⟨min j.1 (G.subdiv 0), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
        Fin (G.subdiv 0 + 1)) = j.castSucc := Fin.ext (Nat.min_eq_left j.2.le)
    have h2 : (⟨min (j.1 + 1) (G.subdiv 0), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
        Fin (G.subdiv 0 + 1)) = j.succ := Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt j.2))
    dsimp only [Iseq]; rw [h1, h2]
  have hR0 : Iseq 0 = cubeLeftEndpoint G 0 := by
    dsimp [Iseq]; rw [cubeLeftEndpoint_def]; congr 1
  have hRn : Iseq (G.subdiv 0) = cubeRightEndpoint G 0 := by
    dsimp [Iseq]; rw [cubeRightEndpoint_def]; congr 1; exact Fin.ext (Nat.min_self _)
  rw [hL, hsum, hR0, hRn]

private lemma sum_eVariationOn_cubeCoordWord_dim_one (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool) (k : ℕ) (F : ℝ → ℝ) :
    ∑ v ∈ Dynamics.wordsOfLengthFinset (Fin (G.subdiv 0)) k,
        eVariationOn F (Set.Icc (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v)) =
      eVariationOn F (Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0)) := by
  induction k generalizing F with
  | zero =>
    rw [Dynamics.wordsOfLengthFinset_zero, Finset.sum_singleton,
      ← image_wordMap_cubeCoordMap_Icc G ε 0 []]
    simp
  | succ k ih =>
    rw [sum_wordsOfLengthFinset_succ]
    have hstep : ∀ j : Fin (G.subdiv 0),
        ∑ v ∈ Dynamics.wordsOfLengthFinset (Fin (G.subdiv 0)) k, eVariationOn F
            (Set.Icc (cubeCoordWordLeft G ε 0 (j :: v)) (cubeCoordWordRight G ε 0 (j :: v))) =
        eVariationOn F (Set.Icc (G.nodes 0 j.castSucc) (G.nodes 0 j.succ)) := fun j ↦ by
      have hcongr : ∀ v ∈ Dynamics.wordsOfLengthFinset (Fin (G.subdiv 0)) k,
          eVariationOn F
              (Set.Icc (cubeCoordWordLeft G ε 0 (j :: v)) (cubeCoordWordRight G ε 0 (j :: v))) =
            eVariationOn (F ∘ cubeCoordMap G ε 0 j)
              (Set.Icc (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v)) := fun v _ ↦ by
        rw [← image_wordMap_cubeCoordMap_Icc G ε 0 (j :: v), Dynamics.wordMap_cons, image_comp,
          image_wordMap_cubeCoordMap_Icc G ε 0 v, eVariationOn_comp_cubeCoordMap]
      rw [Finset.sum_congr rfl hcongr, ih (F ∘ cubeCoordMap G ε 0 j),
        eVariationOn_comp_cubeCoordMap, image_cubeCoordMap_Icc]
    rw [Finset.sum_congr rfl fun j _ ↦ hstep j, sum_eVariationOn_nodes_dim_one]

private lemma sum_fin_sub_telescope {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (g j.succ - g j.castSucc) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp [Fin.last]
  | succ m ihm =>
    rw [Fin.sum_univ_castSucc]
    have hcomm : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ ↦ Fin.ext rfl
    simp_rw [hcomm]; rw [ihm (fun j ↦ g j.castSucc)]; simp [Fin.last]

private noncomputable def pieceOscIfInter (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool) (F : ℝ → ℝ) (x y : ℝ)
    (v : Dynamics.Word (Fin (G.subdiv 0))) : ℝ := by
  classical
  exact
    if (Set.Ioo (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v) ∩ Set.Ioo x y).Nonempty
    then sSup (F '' Set.Icc (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v)) -
      sInf (F '' Set.Icc (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v))
    else 0

private lemma abs_sub_le_sum_pieceOscIfInter (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool) (k : ℕ)
    {F : ℝ → ℝ} (hFc : ContinuousOn F (Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0)))
    {x y : ℝ} (hx : x ∈ Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0))
    (hy : y ∈ Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0)) (hxy : x ≤ y) :
    |F y - F x| ≤ ∑ v ∈ Dynamics.wordsOfLengthFinset (Fin (G.subdiv 0)) k,
      pieceOscIfInter G ε F x y v := by
  induction k generalizing F x y with
  | zero =>
    rw [Dynamics.wordsOfLengthFinset_zero, Finset.sum_singleton, pieceOscIfInter]
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hIoo0 : Set.Ioo (cubeCoordWordLeft G ε 0 []) (cubeCoordWordRight G ε 0 []) =
          Set.Ioo (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0) := by
        simpa using (image_wordMap_cubeCoordMap_Ioo G ε 0 []).symm
      have hIcc0 : Set.Icc (cubeCoordWordLeft G ε 0 []) (cubeCoordWordRight G ε 0 []) =
          Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0) := by
        simpa using (image_wordMap_cubeCoordMap_Icc G ε 0 []).symm
      have hne : (Set.Ioo (cubeCoordWordLeft G ε 0 []) (cubeCoordWordRight G ε 0 []) ∩
          Set.Ioo x y).Nonempty := ⟨(x + y) / 2,
        hIoo0.symm ▸ ⟨by linarith [hx.1], by linarith [hy.2]⟩, ⟨by linarith, by linarith⟩⟩
      simp only [hne, ↓reduceIte, hIcc0]
      have hc : IsCompact (F '' Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0)) :=
        isCompact_Icc.image_of_continuousOn hFc
      exact abs_le.mpr
        ⟨by linarith [le_csSup hc.bddAbove (mem_image_of_mem F hx),
            csInf_le hc.bddBelow (mem_image_of_mem F hy)],
         by linarith [le_csSup hc.bddAbove (mem_image_of_mem F hy),
            csInf_le hc.bddBelow (mem_image_of_mem F hx)]⟩
  | succ k ih =>
    let c : Fin (G.subdiv 0 + 1) → ℝ := fun j ↦ max x (min y (G.nodes 0 j))
    have hc0 : c 0 = x := by
      dsimp [c]; rw [← cubeLeftEndpoint_def, min_eq_right (le_trans hx.1 hxy), max_eq_left hx.1]
    have hclast : c (Fin.last (G.subdiv 0)) = y := by
      dsimp [c]; rw [← cubeRightEndpoint_def, min_eq_left hy.2, max_eq_right hxy]
    have htri : |F y - F x| ≤ ∑ j : Fin (G.subdiv 0), |F (c j.succ) - F (c j.castSucc)| := by
      rw [← hclast, ← hc0, ← sum_fin_sub_telescope (fun j ↦ F (c j))]
      exact Finset.abs_sum_le_sum_abs _ _
    rw [sum_wordsOfLengthFinset_succ]
    refine htri.trans (Finset.sum_le_sum fun j _ ↦ ?_)
    set pj := G.nodes 0 j.castSucc; set qj := G.nodes 0 j.succ
    by_cases hinter : (Set.Ioo pj qj ∩ Set.Ioo x y).Nonempty
    · rcases hinter with ⟨z, ⟨hzp, hzq⟩, ⟨hzx, hzy⟩⟩
      have hcj : c j.castSucc = max x pj := by dsimp [c, pj]; rw [min_eq_right (hzp.trans hzy).le]
      have hcj1 : c j.succ = min y qj := by
        dsimp [c, qj]; exact max_eq_right (lt_min (hzx.trans hzy) (hzx.trans hzq)).le
      have hcj_mem : c j.castSucc ∈ Set.Icc pj qj := by
        rw [hcj]; exact ⟨le_max_right x pj, (max_lt (hzx.trans hzq) (hzp.trans hzq)).le⟩
      have hcj1_mem : c j.succ ∈ Set.Icc pj qj := by
        rw [hcj1]; exact ⟨(lt_min (hzp.trans hzy) (hzp.trans hzq)).le, min_le_right y qj⟩
      have hIoo_eq : Set.Ioo (c j.castSucc) (c j.succ) = Set.Ioo pj qj ∩ Set.Ioo x y := by
        ext t; rw [hcj, hcj1]; simp only [Set.mem_Ioo, Set.mem_inter_iff, max_lt_iff, lt_min_iff]
        tauto
      have hFj_cont : ContinuousOn (F ∘ cubeCoordMap G ε 0 j)
          (Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0)) :=
        hFc.comp (continuous_cubeCoordMap G ε 0 j).continuousOn fun t ht ↦ by
          have hm : cubeCoordMap G ε 0 j t ∈ Set.Icc pj qj :=
            image_cubeCoordMap_Icc G ε 0 j ▸ mem_image_of_mem _ ht
          exact ⟨(nodes_mem_Icc G 0 j.castSucc).1.trans hm.1,
            hm.2.trans (nodes_mem_Icc G 0 j.succ).2⟩
      have hinv_mem : ∀ s ∈ Set.Icc pj qj,
          cubeCoordInvMap G ε 0 j s ∈ Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0) := by
        intro s hs; rw [← image_cubeCoordMap_Icc G ε 0 j] at hs
        rcases hs with ⟨t, ht, rfl⟩; rwa [cubeCoordInvMap_cubeCoordMap]
      let x' := if ε 0 j then cubeCoordInvMap G ε 0 j (c j.succ)
                else cubeCoordInvMap G ε 0 j (c j.castSucc)
      let y' := if ε 0 j then cubeCoordInvMap G ε 0 j (c j.castSucc)
                else cubeCoordInvMap G ε 0 j (c j.succ)
      have hx'_mem : x' ∈ Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0) := by
        dsimp [x']; split_ifs <;> exact hinv_mem _ ‹_›
      have hy'_mem : y' ∈ Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0) := by
        dsimp [y']; split_ifs <;> exact hinv_mem _ ‹_›
      have hcj_lt : c j.castSucc < c j.succ := by
        rw [hcj, hcj1]; exact max_lt (lt_min (hzx.trans hzy) (hzx.trans hzq))
          (lt_min (hzp.trans hzy) (hzp.trans hzq))
      have hxy'_lt : x' < y' := by
        have hr := cubeCoordRatio_pos G 0 j
        by_cases hε : ε 0 j
        · dsimp [x', y']; simp only [hε, ↓reduceIte]; by_contra hge; push Not at hge
          have hsub := cubeCoordMap_sub G ε 0 j (cubeCoordInvMap G ε 0 j (c j.castSucc))
            (cubeCoordInvMap G ε 0 j (c j.succ))
          simp only [cubeCoordMap_cubeCoordInvMap, hε, ↓reduceIte] at hsub
          linarith [mul_nonneg hr.le (sub_nonneg.mpr hge)]
        · dsimp [x', y']; simp only [hε, Bool.false_eq_true, ↓reduceIte]
          by_contra hge; push Not at hge
          have hsub := cubeCoordMap_sub G ε 0 j (cubeCoordInvMap G ε 0 j (c j.succ))
            (cubeCoordInvMap G ε 0 j (c j.castSucc))
          simp only [cubeCoordMap_cubeCoordInvMap, hε, Bool.false_eq_true, ↓reduceIte] at hsub
          linarith [mul_nonneg hr.le (sub_nonneg.mpr hge)]
      have himg_Ioo :
          cubeCoordMap G ε 0 j '' Set.Ioo x' y' = Set.Ioo (c j.castSucc) (c j.succ) := by
        rw [image_cubeCoordMap_Ioo_of_lt G ε 0 j x' y']
        by_cases hε : ε 0 j <;> simp [x', y', hε, cubeCoordMap_cubeCoordInvMap]
      have habs_eq : |F (c j.succ) - F (c j.castSucc)| =
          |(F ∘ cubeCoordMap G ε 0 j) y' - (F ∘ cubeCoordMap G ε 0 j) x'| := by
        by_cases hε : ε 0 j
        · simp only [Function.comp_apply, x', y', hε, ↓reduceIte, cubeCoordMap_cubeCoordInvMap]
          exact abs_sub_comm _ _
        · simp [Function.comp_apply, x', y', hε, cubeCoordMap_cubeCoordInvMap]
      rw [habs_eq]
      refine (ih hFj_cont hx'_mem hy'_mem hxy'_lt.le).trans (le_of_eq (Finset.sum_congr rfl ?_))
      intro v _
      have himg_jv : cubeCoordMap G ε 0 j ''
          Set.Ioo (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v) =
          Set.Ioo (cubeCoordWordLeft G ε 0 (j :: v)) (cubeCoordWordRight G ε 0 (j :: v)) := by
        rw [← image_wordMap_cubeCoordMap_Ioo G ε 0 v, ← image_comp, ← Dynamics.wordMap_cons,
          image_wordMap_cubeCoordMap_Ioo G ε 0 (j :: v)]
      have hinter_iff : (Set.Ioo (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v) ∩
            Set.Ioo x' y').Nonempty ↔
          (Set.Ioo (cubeCoordWordLeft G ε 0 (j :: v)) (cubeCoordWordRight G ε 0 (j :: v)) ∩
            Set.Ioo x y).Nonempty := by
        have hinter_eq : Set.Ioo (cubeCoordWordLeft G ε 0 (j :: v))
              (cubeCoordWordRight G ε 0 (j :: v)) ∩ Set.Ioo x y =
            cubeCoordMap G ε 0 j '' (Set.Ioo (cubeCoordWordLeft G ε 0 v)
              (cubeCoordWordRight G ε 0 v) ∩ Set.Ioo x' y') := by
          calc Set.Ioo (cubeCoordWordLeft G ε 0 (j :: v)) (cubeCoordWordRight G ε 0 (j :: v)) ∩
                Set.Ioo x y
              = Set.Ioo (cubeCoordWordLeft G ε 0 (j :: v)) (cubeCoordWordRight G ε 0 (j :: v)) ∩
                  (Set.Ioo pj qj ∩ Set.Ioo x y) := by
                ext s
                exact ⟨fun ⟨hs1, hs2⟩ ↦ ⟨hs1, Ioo_cubeCoordWord_cons_subset_nodes G ε j v hs1, hs2⟩,
                  fun ⟨hs1, _, hs2⟩ ↦ ⟨hs1, hs2⟩⟩
            _ = (cubeCoordMap G ε 0 j ''
                  Set.Ioo (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v)) ∩
                (cubeCoordMap G ε 0 j '' Set.Ioo x' y') := by rw [himg_jv, ← hIoo_eq, himg_Ioo]
            _ = cubeCoordMap G ε 0 j '' (Set.Ioo (cubeCoordWordLeft G ε 0 v)
                  (cubeCoordWordRight G ε 0 v) ∩ Set.Ioo x' y') :=
                (Set.image_inter (injective_cubeCoordMap G ε 0 j)).symm
        rw [hinter_eq, Set.image_nonempty]
      have himg_Icc : (F ∘ cubeCoordMap G ε 0 j) ''
          Set.Icc (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v) =
          F '' Set.Icc (cubeCoordWordLeft G ε 0 (j :: v)) (cubeCoordWordRight G ε 0 (j :: v)) := by
        rw [image_comp, ← image_wordMap_cubeCoordMap_Icc G ε 0 v,
          ← image_comp (cubeCoordMap G ε 0 j), ← Dynamics.wordMap_cons,
          image_wordMap_cubeCoordMap_Icc G ε 0 (j :: v)]
      dsimp [pieceOscIfInter]; classical
      by_cases hv_in : (Set.Ioo (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v) ∩
          Set.Ioo x' y').Nonempty
      · have hjv_in := hinter_iff.mp hv_in; simp only [hv_in, hjv_in, ↓reduceIte, himg_Icc]
      · have hjv_out : ¬ (Set.Ioo (cubeCoordWordLeft G ε 0 (j :: v))
            (cubeCoordWordRight G ε 0 (j :: v)) ∩ Set.Ioo x y).Nonempty :=
          fun h ↦ hv_in (hinter_iff.mpr h)
        simp [hv_in, hjv_out]
    · have hpq : pj < qj := G.strictMono_nodes 0 j.castSucc_lt_succ
      have hc_eq : c j.castSucc = c j.succ := by
        by_cases hxy_eq : x = y
        · subst hxy_eq; dsimp [c]
          rw [max_eq_left (min_le_left x _), max_eq_left (min_le_left x _)]
        · have hdisj : y ≤ pj ∨ qj ≤ x := by
            by_contra hboth; push Not at hboth
            have hlt : max x pj < min y qj :=
              max_lt (lt_min (lt_of_le_of_ne hxy hxy_eq) hboth.2) (lt_min hboth.1 hpq)
            exact hinter ⟨(max x pj + min y qj) / 2,
              ⟨by linarith [le_max_right x pj], by linarith [min_le_right y qj]⟩,
              ⟨by linarith [le_max_left x pj], by linarith [min_le_left y qj]⟩⟩
          rcases hdisj with hyp | hqx
          · dsimp [c, pj, qj] at hyp ⊢; rw [min_eq_left hyp, min_eq_left (hyp.trans hpq.le)]
          · dsimp [c, pj, qj] at hqx ⊢
            rw [max_eq_left ((min_le_right y _).trans (hpq.le.trans hqx)),
              max_eq_left ((min_le_right y _).trans hqx)]
      rw [hc_eq, sub_self, abs_zero]
      refine Finset.sum_nonneg fun v _ ↦ ?_
      dsimp [pieceOscIfInter]; classical
      split_ifs with hv_ne
      · exact (hinter (hv_ne.mono
          (Set.inter_subset_inter_left _ (Ioo_cubeCoordWord_cons_subset_nodes G ε j v)))).elim
      · exact le_rfl

/-- **Repaired one-dimensional bounded-variation equivalence**: for any grid partition
`G : CubeGrid 1` with $2 \le n_0$, any signature $\varepsilon$, and $\eta = \log_\Lambda N$, a
real-valued function $F : \mathbb{R} \to \mathbb{R}$ induces an element
$x \mapsto F(x_0)$ of $\mathcal{C}^\eta(\mathrm{cubeBox}\,G)$ if and only if $F$ is continuous and
of bounded variation on $[x_{0,0}, x_{0,n_0}]$. -/
theorem memOscSpace_cubeIFSMap_dim_one_iff_boundedVariationOn
    (G : CubeGrid 1) (h2 : 2 ≤ G.subdiv 0)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool) (F : ℝ → ℝ) :
    MemOscSpace (cubeBox G) (cubeIFSMap G ε)
        (fun i : CubeIndex G ↦ cubeCoordRatio G 0 (i 0))
        (Real.logb (ifsLambda (fun i : CubeIndex G ↦ cubeCoordRatio G 0 (i 0)))
          (Fintype.card (CubeIndex G) : ℝ))
        (fun x : cubeBox G ↦ F (x.1 0)) ↔
      ContinuousOn F (Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0)) ∧
        BoundedVariationOn F (Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0)) := by
  let K := cubeBox G; let l := cubeIFSMap G ε
  let r : CubeIndex G → ℝ := fun i ↦ cubeCoordRatio G 0 (i 0)
  let η := Real.logb (ifsLambda r) (Fintype.card (CubeIndex G) : ℝ)
  let f : K → ℝ := fun x ↦ F (x.1 0)
  let I := Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0)
  have hK : IsCompact K := isCompact_cubeBox G
  have hK_ne : K.Nonempty := cubeBox_nonempty G
  have hlc : ∀ i : CubeIndex G, Continuous (l i) := continuous_cubeIFSMap G ε
  have hlK : ∀ i : CubeIndex G, Set.MapsTo (l i) K K := mapsTo_cubeIFSMap_cubeBox G ε
  have hΛ0 : 0 < ifsLambda r := ifsLambda_pos fun i ↦ cubeCoordRatio_pos G 0 (i 0)
  have hcont_iff : Continuous f ↔ ContinuousOn F I := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : I.domRestrict F = f ∘ cubeIntervalIsometryEquiv G := by ext t; simp [f, I]
    have h2 : f = I.domRestrict F ∘ (cubeIntervalIsometryEquiv G).symm := by ext x; simp [f, I]
    exact ⟨fun hf ↦ h1 ▸ hf.comp (cubeIntervalIsometryEquiv G).continuous,
      fun hFI ↦ h2 ▸ hFI.comp (cubeIntervalIsometryEquiv G).symm.continuous⟩
  have hpiece_eq : ∀ w : Dynamics.Word (CubeIndex G), oscOnPiece K l w f =
      sSup (F '' Set.Icc (cubeCoordWordLeft G ε 0 (w.map (· 0)))
        (cubeCoordWordRight G ε 0 (w.map (· 0)))) -
      sInf (F '' Set.Icc (cubeCoordWordLeft G ε 0 (w.map (· 0)))
        (cubeCoordWordRight G ε 0 (w.map (· 0)))) := fun w ↦ by
    rw [oscOnPiece_def, image_ifsCellSub_cubeIFSMap_dim_one]
  constructor
  · rintro ⟨hf_cont, hfin⟩
    have hFc : ContinuousOn F I := hcont_iff.mp hf_cont
    refine ⟨hFc, ?_⟩
    let M := oscSeminorm K l r η f
    have htot_le : ∀ k : ℕ, 1 ≤ k → totalOsc K l k f ≤ M := fun k hk ↦ by
      have h := MemOscSpace.totalOsc_le hΛ0 ⟨hf_cont, hfin⟩ hk
      change totalOsc K l k f ≤
        M * (ifsLambda r) ^ ((k : ℝ) * (Real.logb (ifsLambda r) (Fintype.card (CubeIndex G) : ℝ) -
          Real.logb (ifsLambda r) (Fintype.card (CubeIndex G) : ℝ))) at h
      rwa [sub_self, mul_zero, Real.rpow_zero, mul_one] at h
    suffices hvar : eVariationOn F I ≤ ENNReal.ofReal (2 * M) from
      (hvar.trans_lt ENNReal.ofReal_lt_top).ne
    rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le ?_; rintro ⟨p, u, u_mono, u_mem⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · simp
    · classical
      let δ := (Finset.range p).inf' (Finset.nonempty_range_iff.mpr hp_pos.ne')
        (fun q ↦ u (q + 1) - u q)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun q hq ↦ by
        rw [Finset.mem_range] at hq
        exact sub_pos.mpr (u_mono (by simp; omega) (by simp; omega) (Nat.lt_succ_self q))
      have hδ_le : ∀ q ∈ Finset.range p, δ ≤ u (q + 1) - u q := fun q hq ↦ Finset.inf'_le _ hq
      have hρ_lt : (cubeMaxRatio G : ℝ) < 1 := by
        exact_mod_cast cubeMaxRatio_lt_one G (fun u ↦ by rw [Subsingleton.elim u 0]; exact h2)
      have hρ_nn : 0 ≤ (cubeMaxRatio G : ℝ) := NNReal.coe_nonneg _
      have htend : Tendsto (fun k : ℕ ↦ (cubeMaxRatio G : ℝ) ^ k * cubeSideLength G 0)
          atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const
          (cubeSideLength G 0)
      obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ_pos))
      set k := max k₀ 1; have hk1 : 1 ≤ k := le_max_right k₀ 1
      have hk_small : (cubeMaxRatio G : ℝ) ^ k * cubeSideLength G 0 < δ :=
        hk₀ k (le_max_left k₀ 1)
      have hv_len_lt : ∀ v ∈ Dynamics.wordsOfLengthFinset (Fin (G.subdiv 0)) k,
          cubeCoordWordRight G ε 0 v - cubeCoordWordLeft G ε 0 v < δ := fun v hv ↦ by
        have hv_len : v.length = k := Dynamics.mem_wordsOfLengthFinset_iff.mp hv
        have hprod_le : Dynamics.wordProd (cubeCoordRatio G 0) v ≤
            (cubeMaxRatio G : ℝ) ^ v.length := by
          clear hv hv_len; induction v with
          | nil => simp
          | cons j v ih =>
            rw [List.length_cons, pow_succ', Dynamics.wordProd_cons]
            exact mul_le_mul (cubeCoordRatio_le_cubeMaxRatio G 0 j) ih
              (Dynamics.wordProd_nonneg (fun idx ↦ (cubeCoordRatio_pos G 0 idx).le) v) hρ_nn
        rw [cubeCoordWordRight_sub_left]
        exact (mul_le_mul_of_nonneg_right (hv_len ▸ hprod_le)
          (cubeSideLength_pos G 0).le).trans_lt hk_small
      let osc1D : Dynamics.Word (Fin (G.subdiv 0)) → ℝ := fun v ↦
        sSup (F '' Set.Icc (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v)) -
          sInf (F '' Set.Icc (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v))
      have hosc1D_nn : ∀ v, 0 ≤ osc1D v := fun v ↦ by
        have hcI : IsCompact (F '' Set.Icc (cubeCoordWordLeft G ε 0 v)
            (cubeCoordWordRight G ε 0 v)) :=
          isCompact_Icc.image_of_continuousOn (hFc.mono (Icc_cubeCoordWord_subset G ε v))
        have ht₀ := left_mem_Icc.mpr (cubeCoordWordLeft_lt_right G ε 0 v).le
        linarith [le_csSup hcI.bddAbove (mem_image_of_mem F ht₀),
          csInf_le hcI.bddBelow (mem_image_of_mem F ht₀)]
      have hcard_le_two : ∀ v ∈ Dynamics.wordsOfLengthFinset (Fin (G.subdiv 0)) k,
          ((Finset.range p).filter (fun q ↦
            (Set.Ioo (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v) ∩
              Set.Ioo (u q) (u (q + 1))).Nonempty)).card ≤ 2 := fun v hv ↦ by
        set Q := (Finset.range p).filter (fun q ↦
          (Set.Ioo (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v) ∩
            Set.Ioo (u q) (u (q + 1))).Nonempty)
        rcases Q.eq_empty_or_nonempty with hQ0 | hQ
        · simp [hQ0]
        · set q₁ := Q.min' hQ; set q₃ := Q.max' hQ
          have hq₃_le : q₃ ≤ q₁ + 1 := by
            by_contra hgt; push Not at hgt
            have hq₁_mem := Finset.min'_mem Q hQ; have hq₃_mem := Finset.max'_mem Q hQ
            rcases (Finset.mem_filter.mp hq₁_mem).2 with ⟨z₁, hz₁v, hz₁u⟩
            rcases (Finset.mem_filter.mp hq₃_mem).2 with ⟨z₃, hz₃v, hz₃u⟩
            have hq₃_lt_p : q₃ < p := Finset.mem_range.mp (Finset.mem_filter.mp hq₃_mem).1
            have hgap := hδ_le (q₁ + 1) (Finset.mem_range.mpr (by omega))
            have hu_le : u (q₁ + 2) ≤ u q₃ :=
              u_mono.monotoneOn (by simp; omega) (by simp; omega) (by omega)
            linarith [hv_len_lt v hv, hz₁v.1, hz₁u.2, hz₃u.1, hz₃v.2]
          have hsub_pair : Q ⊆ {q₁, q₁ + 1} := fun q hq ↦ by
            have h1 := Finset.min'_le Q q hq; have h2 := (Finset.le_max' Q q hq).trans hq₃_le
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          exact (Finset.card_le_card hsub_pair).trans Finset.card_le_two
      have hreal_sum : ∑ q ∈ Finset.range p, |F (u (q + 1)) - F (u q)| ≤ 2 * M := by
        calc ∑ q ∈ Finset.range p, |F (u (q + 1)) - F (u q)|
            ≤ ∑ q ∈ Finset.range p, ∑ v ∈ Dynamics.wordsOfLengthFinset (Fin (G.subdiv 0)) k,
                  pieceOscIfInter G ε F (u q) (u (q + 1)) v := by
              refine Finset.sum_le_sum fun q hq ↦ ?_; rw [Finset.mem_range] at hq
              exact abs_sub_le_sum_pieceOscIfInter G ε k hFc
                (u_mem q (by simp; omega)) (u_mem (q + 1) (by simp; omega))
                (u_mono (by simp; omega) (by simp; omega) (Nat.lt_succ_self q)).le
          _ = ∑ v ∈ Dynamics.wordsOfLengthFinset (Fin (G.subdiv 0)) k,
                (((Finset.range p).filter (fun q ↦
                  (Set.Ioo (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v) ∩
                    Set.Ioo (u q) (u (q + 1))).Nonempty)).card : ℝ) * osc1D v := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
              have hcongr_if : ∀ q ∈ Finset.range p,
                  pieceOscIfInter G ε F (u q) (u (q + 1)) v =
                    if (Set.Ioo (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v) ∩
                        Set.Ioo (u q) (u (q + 1))).Nonempty
                    then osc1D v else 0 := fun q _ ↦ by dsimp [pieceOscIfInter, osc1D]
              rw [Finset.sum_congr rfl hcongr_if, ← Finset.sum_filter, Finset.sum_const,
                nsmul_eq_mul]
          _ ≤ ∑ v ∈ Dynamics.wordsOfLengthFinset (Fin (G.subdiv 0)) k, 2 * osc1D v :=
              Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right
                (by exact_mod_cast hcard_le_two v hv) (hosc1D_nn v)
          _ = 2 * totalOsc K l k f := by
              rw [← Finset.mul_sum, totalOsc_def, ← sum_words_cubeIndex_dim_one G k osc1D]
              congr 1; exact Finset.sum_congr rfl fun w _ ↦ (hpiece_eq w).symm
          _ ≤ 2 * M := mul_le_mul_of_nonneg_left (htot_le k hk1) zero_le_two
      calc ∑ q ∈ Finset.range p, edist (F (u (q + 1))) (F (u q))
          = ENNReal.ofReal (∑ q ∈ Finset.range p, |F (u (q + 1)) - F (u q)|) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
            refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [edist_dist, Real.dist_eq]
        _ ≤ ENNReal.ofReal (2 * M) := ENNReal.ofReal_le_ofReal hreal_sum
  · rintro ⟨hFc, hFbv⟩
    have hf_cont : Continuous f := hcont_iff.mpr hFc
    refine ⟨hf_cont, ?_⟩
    have hle_var : oscESeminorm K l r η f ≤ eVariationOn F I := by
      refine iSup_le fun k ↦ ?_
      have hdenom : (ifsLambda r) ^
          (((k + 1 : ℕ) : ℝ) * (Real.logb (ifsLambda r) (Fintype.card (CubeIndex G) : ℝ) - η)) =
          1 := by simp [η]
      rw [hdenom, div_one, totalOsc_def,
        ENNReal.ofReal_sum_of_nonneg fun w _ ↦ oscOnPiece_nonneg hK hK_ne hlc hlK w hf_cont]
      have hpiece_var : ∀ w ∈ Dynamics.wordsOfLengthFinset (CubeIndex G) (k + 1),
          ENNReal.ofReal (oscOnPiece K l w f) ≤
            eVariationOn F (Set.Icc (cubeCoordWordLeft G ε 0 (w.map (· 0)))
              (cubeCoordWordRight G ε 0 (w.map (· 0)))) := fun w _ ↦ by
        rcases exists_mem_ifsCellSub_oscOnPiece_eq hK hK_ne hlc hlK w hf_cont with
          ⟨xmin, hxmin, xmax, hxmax, _, _, hosc⟩
        have hosc_nn := oscOnPiece_nonneg hK hK_ne hlc hlK w hf_cont
        rw [mem_ifsCellSub_iff, Dynamics.ifsCell_def, image_wordMap_cubeIFSMap_cubeBox]
          at hxmin hxmax
        have hdist : ENNReal.ofReal (oscOnPiece K l w f) = edist (F (xmax.1 0)) (F (xmin.1 0)) := by
          rw [edist_dist, Real.dist_eq, show F (xmax.1 0) - F (xmin.1 0) = oscOnPiece K l w f from
            hosc.symm, abs_of_nonneg hosc_nn]
        rw [hdist]; exact eVariationOn.edist_le F (hxmax 0) (hxmin 0)
      calc ∑ w ∈ Dynamics.wordsOfLengthFinset (CubeIndex G) (k + 1),
              ENNReal.ofReal (oscOnPiece K l w f)
          ≤ ∑ w ∈ Dynamics.wordsOfLengthFinset (CubeIndex G) (k + 1),
              eVariationOn F (Set.Icc (cubeCoordWordLeft G ε 0 (w.map (· 0)))
                (cubeCoordWordRight G ε 0 (w.map (· 0)))) := Finset.sum_le_sum hpiece_var
        _ = ∑ v ∈ Dynamics.wordsOfLengthFinset (Fin (G.subdiv 0)) (k + 1),
              eVariationOn F (Set.Icc (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v)) :=
            sum_words_cubeIndex_dim_one G (k + 1) (fun v ↦ eVariationOn F
              (Set.Icc (cubeCoordWordLeft G ε 0 v) (cubeCoordWordRight G ε 0 v)))
        _ = eVariationOn F I := sum_eVariationOn_cubeCoordWord_dim_one G ε (k + 1) F
    exact hle_var.trans_lt hFbv.lt_top

/-- Intrinsic subtype formulation of the one-dimensional bounded-variation equivalence directly for
$f : \mathrm{cubeBox}\,G \to \mathbb{R}$ via `cubeIntervalIsometryEquiv`. -/
theorem memOscSpace_cubeIFSMap_dim_one_iff_boundedVariationOn_comp
    (G : CubeGrid 1) (h2 : 2 ≤ G.subdiv 0)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool) (f : cubeBox G → ℝ) :
    MemOscSpace (cubeBox G) (cubeIFSMap G ε)
        (fun i : CubeIndex G ↦ cubeCoordRatio G 0 (i 0))
        (Real.logb (ifsLambda (fun i : CubeIndex G ↦ cubeCoordRatio G 0 (i 0)))
          (Fintype.card (CubeIndex G) : ℝ)) f ↔
      Continuous f ∧ BoundedVariationOn
        (Set.IccExtend (cubeLeftEndpoint_le_cubeRightEndpoint G 0)
          (f ∘ cubeIntervalIsometryEquiv G))
        (Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0)) := by
  let F : ℝ → ℝ :=
    Set.IccExtend (cubeLeftEndpoint_le_cubeRightEndpoint G 0) (f ∘ cubeIntervalIsometryEquiv G)
  have hf_eq : (fun x : cubeBox G ↦ F (x.1 0)) = f := by
    ext x; dsimp [F]; rw [Set.IccExtend_of_mem _ _ (x.2 0),
      show (⟨x.1 0, x.2 0⟩ : Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0)) =
        (cubeIntervalIsometryEquiv G).symm x from
        Subtype.ext (cubeIntervalIsometryEquiv_symm_apply G x).symm]
    exact congr_arg f ((cubeIntervalIsometryEquiv G).apply_symm_apply x)
  have hiff := hf_eq ▸ memOscSpace_cubeIFSMap_dim_one_iff_boundedVariationOn G h2 ε F
  rw [hiff]; refine and_congr_left fun _ ↦ ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hdom : (Set.Icc (cubeLeftEndpoint G 0) (cubeRightEndpoint G 0)).domRestrict F =
      f ∘ cubeIntervalIsometryEquiv G := by ext t; dsimp [F]; rw [Set.IccExtend_of_mem _ _ t.2]; rfl
  rw [hdom]; refine ⟨fun h ↦ ?_, fun h ↦ h.comp (cubeIntervalIsometryEquiv G).continuous⟩
  have hcomp := h.comp (cubeIntervalIsometryEquiv G).symm.continuous
  rwa [show (f ∘ cubeIntervalIsometryEquiv G) ∘ (cubeIntervalIsometryEquiv G).symm = f by
    ext x; exact congr_arg f ((cubeIntervalIsometryEquiv G).apply_symm_apply x)] at hcomp

/-- **Overlapping one-dimensional similarity counterexample**: on
$K = [0, 1] \subseteq \mathbb{R}^1$, the contracting similarity IFS
$l_0(x) = \frac{2}{3} x$, $l_1(x) = \frac{2}{3} x + \frac{1}{3}$ has $K$ as its unique compact
attractor, and $f(x) = x_0$ is continuous and of bounded variation on $[0, 1]$, yet for
$\eta = \log_\Lambda 2$ one has $\mathrm{Osc}(k, f) = (4 / 3)^k$ for all $k \in \mathbb{N}$,
$\mathrm{oscESeminorm}\,K\,l\,r\,\eta\,f = \infty$, and $f \notin \mathcal{C}^\eta(K)$. -/
theorem exists_continuous_bv_not_memOscSpace_dim_one :
    let l : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i x ↦ if i = 0 then (2 / 3 : ℝ) • x
        else (2 / 3 : ℝ) • x + WithLp.toLp 2 (fun _ ↦ (1 / 3 : ℝ))
    let r : Fin 2 → ℝ := fun _ ↦ (2 / 3 : ℝ)
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let f : K → ℝ := fun x ↦ x.1 0
    let η : ℝ := Real.logb (ifsLambda r) (Fintype.card (Fin 2) : ℝ)
    (0 < (2 / 3 : ℝ) ∧ ∀ i : Fin 2, IsSimilarityWith (2 / 3 : ℝ) (l i)) ∧
      (IsCompact K ∧ K.Nonempty ∧ IsConnected K ∧ (⋃ i : Fin 2, l i '' K) = K) ∧
      (Continuous f ∧ BoundedVariationOn id (Set.Icc (0 : ℝ) 1)) ∧
      (∀ k : ℕ, totalOsc K l k f = (4 / 3 : ℝ) ^ k) ∧
      oscESeminorm K l r η f = ⊤ ∧ ¬ MemOscSpace K l r η f := by
  intro l r K f η
  have hsim : ∀ i : Fin 2, IsSimilarityWith (2 / 3 : ℝ) (l i) := fun i ↦ by
    refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩; fin_cases i <;> dsimp [l]
    · rw [dist_smul₀, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    · rw [dist_add_right, dist_smul₀, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have hK_eq_cube : K =
      cubeBox (uniformCubeGrid 1 1 le_rfl (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)) := by
    ext x; simp [K]
  have hK_comp : IsCompact K := hK_eq_cube ▸ isCompact_cubeBox _
  have hK_ne : K.Nonempty := hK_eq_cube ▸ cubeBox_nonempty _
  have hK_conn : IsConnected K := hK_eq_cube ▸ isConnected_cubeBox _
  have hlK : ∀ i : Fin 2, Set.MapsTo (l i) K K := fun i x hx ↦ by
    fin_cases i <;> [change (2 / 3 : ℝ) * x 0 ∈ Set.Icc 0 1;
      change (2 / 3 : ℝ) * x 0 + 1 / 3 ∈ Set.Icc 0 1] <;>
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK_union : (⋃ i : Fin 2, l i '' K) = K := by
    refine Subset.antisymm (iUnion_subset fun i ↦ (hlK i).image_subset) fun y hy ↦ ?_
    rw [Set.mem_iUnion]; by_cases hy23 : y 0 ≤ (2 / 3 : ℝ)
    · refine ⟨0, WithLp.toLp 2 (fun _ ↦ (3 / 2 : ℝ) * y 0), ⟨by linarith [hy.1], by linarith⟩, ?_⟩
      ext u; rw [Subsingleton.elim u 0]; change (2 / 3 : ℝ) * ((3 / 2 : ℝ) * y 0) = y 0; ring
    · refine ⟨1, WithLp.toLp 2 (fun _ ↦ (3 / 2 : ℝ) * (y 0 - 1 / 3)),
        ⟨by linarith, by linarith [hy.2]⟩, ?_⟩
      ext u; rw [Subsingleton.elim u 0]
      change (2 / 3 : ℝ) * ((3 / 2 : ℝ) * (y 0 - 1 / 3)) + 1 / 3 = y 0; ring
  have hf_cont : Continuous f :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val
  have hlc : ∀ i : Fin 2, Continuous (l i) := fun i ↦ (hsim i).continuous
  have hword_eval : ∀ (w : Dynamics.Word (Fin 2)) (x : EuclideanSpace ℝ (Fin 1)),
      Dynamics.wordMap l w x 0 = (2 / 3 : ℝ) ^ w.length * x 0 + Dynamics.wordMap l w 0 0 := by
    intro w; induction w with
    | nil => intro x; simp
    | cons i w ih =>
      intro x; rw [List.length_cons, pow_succ', Dynamics.wordMap_cons]; fin_cases i
      · change (2 / 3 : ℝ) * Dynamics.wordMap l w x 0 =
          2 / 3 * (2 / 3 : ℝ) ^ w.length * x 0 + (2 / 3 : ℝ) * Dynamics.wordMap l w 0 0
        rw [ih x]; ring
      · change (2 / 3 : ℝ) * Dynamics.wordMap l w x 0 + 1 / 3 =
          2 / 3 * (2 / 3 : ℝ) ^ w.length * x 0 + ((2 / 3 : ℝ) * Dynamics.wordMap l w 0 0 + 1 / 3)
        rw [ih x]; ring
  have hpiece : ∀ w : Dynamics.Word (Fin 2), oscOnPiece K l w f = (2 / 3 : ℝ) ^ w.length := by
    intro w; refine le_antisymm ?_ ?_
    · refine oscOnPiece_le_of_forall_abs_sub_le hK_comp hK_ne hlc hlK w hf_cont
        fun z hz z' hz' ↦ ?_
      rcases mem_ifsCellSub_iff_exists_wordMap.mp hz with ⟨y, hy⟩
      rcases mem_ifsCellSub_iff_exists_wordMap.mp hz' with ⟨y', hy'⟩
      have hdiff : f z - f z' = (2 / 3 : ℝ) ^ w.length * (y.1 0 - y'.1 0) := by
        dsimp [f]; rw [hy, hy', hword_eval w y.1, hword_eval w y'.1]; ring
      rw [hdiff, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) w.length)]
      exact mul_le_of_le_one_right (pow_nonneg (by norm_num) w.length)
        (abs_le.mpr ⟨by linarith [y.2.1, y'.2.2], by linarith [y.2.2, y'.2.1]⟩)
    · let y₀ : K := ⟨0, by simp [K]⟩
      let y₁ : K := ⟨WithLp.toLp 2 (fun _ ↦ 1), by change (1 : ℝ) ∈ Set.Icc 0 1; norm_num⟩
      have hle := abs_sub_wordMap_le_oscOnPiece hK_comp hlc hlK w hf_cont y₁ y₀
      have hval : f (wordMapSub hlK w y₁) - f (wordMapSub hlK w y₀) = (2 / 3 : ℝ) ^ w.length := by
        dsimp [f, wordMapSub, y₀]; rw [hword_eval w y₁.1]
        change (2 / 3 : ℝ) ^ w.length * 1 + Dynamics.wordMap l w 0 0 -
          Dynamics.wordMap l w 0 0 = (2 / 3 : ℝ) ^ w.length; ring
      rwa [hval, abs_of_nonneg (pow_nonneg (by norm_num) w.length)] at hle
  have htot : ∀ k : ℕ, totalOsc K l k f = (4 / 3 : ℝ) ^ k := fun k ↦ by
    rw [totalOsc_def]
    have hcongr : ∀ w ∈ Dynamics.wordsOfLengthFinset (Fin 2) k,
        oscOnPiece K l w f = (2 / 3 : ℝ) ^ k := fun w hw ↦ by
      rw [hpiece w, Dynamics.mem_wordsOfLengthFinset_iff.mp hw]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Dynamics.card_wordsOfLengthFinset,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  have htop : oscESeminorm K l r η f = ⊤ := by
    rw [eq_top_iff]; refine le_of_forall_lt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_real_btwn.mp hb with ⟨c, _, hbc, _⟩
    have htend : Tendsto (fun k : ℕ ↦ (4 / 3 : ℝ) ^ (k + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨k, hk⟩ := (htend.eventually (Filter.eventually_ge_atTop (max c 0))).exists
    refine hbc.trans_le (le_trans ?_ (le_iSup (fun n : ℕ ↦ ENNReal.ofReal
      (totalOsc K l (n + 1) f / (ifsLambda r) ^
        (((n + 1 : ℕ) : ℝ) * (Real.logb (ifsLambda r) (Fintype.card (Fin 2) : ℝ) - η)))) k))
    have hdenom : (ifsLambda r) ^
        (((k + 1 : ℕ) : ℝ) * (Real.logb (ifsLambda r) (Fintype.card (Fin 2) : ℝ) - η)) = 1 := by
      simp [η]
    rw [hdenom, div_one, htot (k + 1)]
    exact ENNReal.ofReal_le_ofReal ((le_max_left c 0).trans hk)
  exact ⟨⟨by norm_num, hsim⟩, ⟨hK_comp, hK_ne, hK_conn, hK_union⟩,
    ⟨hf_cont, BoundedVariationOn.id_Icc 0 1⟩, htot, htop,
    fun hmem ↦ hmem.oscESeminorm_lt_top.ne htop⟩

end BoundedVariationDimOne

end Papers.arxiv_2410_03144
