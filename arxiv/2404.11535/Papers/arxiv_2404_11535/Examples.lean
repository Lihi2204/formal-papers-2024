module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535,
   https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, and Lejla
Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535 (v1),
https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2404.11535/README.md.
-/

public import Papers.arxiv_2404_11535.ParametrixTheorem
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Explicit Heat Kernels on $\mathbb{Z}$ and Regular Trees $T_{q+1}$ (Section 5 Examples 1 & 2)

This module formalizes Section 5 Examples 1 and 2 (`main.tex:255–260, 826–961`) of
`arXiv:2404.11535v1`, proved under standard Lean axioms:

- **Example 1 (`main.tex:826–873`)**: `intLineHeatKernel`, defining
  $H_{\mathbb{Z}}(x, y; t) = e^{-2t} I_{|x-y|}(2t)$ for $t \ge 0$ (and $0$ for $t < 0$), together
  with the integer-order symmetry `intLineHeatKernel_eq_besselI_sub`, the generating-series /
  multinomial product identity `intLineHeatKernel_series_eq`, verification of `IsHeatKernel`
  (`isHeatKernel_intLineHeatKernel`), and uniqueness (`intLineHeatKernel_eq_of_isHeatKernel`).
- **Example 2 (`\label{ex. dirac seed tree}`, `\eqref{eq:heat_kernel_tree}`,
  `main.tex:255–260, 875–961`)**: `regularTreeHeatKernel`, defining
  $$H_{T_{q+1}}(x, y; t) = e^{-(q+1)t}\Bigl(q^{-r/2} I_r(2\sqrt{q}t)
    - (q - 1)\sum_{j=1}^{\infty} q^{-(r+2j)/2} I_{2j+r}(2\sqrt{q}t)\Bigr)$$
  for $r = \mathrm{dist}_{T_{q+1}}(x, y)$ and $t \ge 0$, together with verification of
  `IsHeatKernel` for every $q \ge 2$ (`isHeatKernel_regularTreeHeatKernel`) and uniqueness
  (`regularTreeHeatKernel_eq_of_isHeatKernel`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11535v1`):
- Section 1.2.4 (`main.tex:255–260`): explicit heat kernel formula on $(q + 1)$-regular trees.
- Section 5 (`\label{sec. Dirac delta param}`, `main.tex:826–961`): Example 1 ($\mathbb{Z}$) and
  Example 2 ($T_{q+1}$, `\label{ex. dirac seed tree}`, `\eqref{eq:heat_kernel_tree}`).
-/

@[expose] public section

open scoped ENNReal NNReal Topology Filter Interval

namespace Papers.arxiv_2404_11535

/-! ### 1. Example 1: Explicit Heat Kernel on $\mathbb{Z}$ (`main.tex:826–873`) -/

section IntLineExample

/-- The explicit heat kernel $H_{\mathbb{Z}}(x, y; t) = e^{-2t} I_{|x - y|}(2t)$ ($t \ge 0$) on
the integer line graph $\mathbb{Z}$ with unit edge and vertex weights. -/
noncomputable def intLineHeatKernel (x y : ℤ) (t : ℝ) : ℝ :=
  if t < 0 then 0 else Real.exp (-2 * t) * Real.besselI (|x - y|) (2 * t)

/-- Definitional unfolding of `intLineHeatKernel`. -/
lemma intLineHeatKernel_def (x y : ℤ) (t : ℝ) :
    intLineHeatKernel x y t =
      if t < 0 then 0 else Real.exp (-2 * t) * Real.besselI (|x - y|) (2 * t) := rfl

/-- For $t < 0$, `intLineHeatKernel x y t` vanishes. -/
lemma intLineHeatKernel_of_neg {x y : ℤ} {t : ℝ} (ht : t < 0) :
    intLineHeatKernel x y t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- For $t \ge 0$, $H_{\mathbb{Z}}(x, y; t) = e^{-2t} I_{|x - y|}(2t)$. -/
lemma intLineHeatKernel_eq_of_nonneg (x y : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    intLineHeatKernel x y t = Real.exp (-2 * t) * Real.besselI (|x - y|) (2 * t) :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht (not_le_of_gt h)

private lemma besselI_abs_int (m : ℤ) (s : ℝ) :
    Real.besselI (|m|) s = Real.besselI m s := by
  rcases le_total (0 : ℝ) (m : ℝ) with hm | hm
  · rw [abs_of_nonneg hm]
  · rw [abs_of_nonpos hm, Real.besselI_neg_int]

/-- By the symmetry $I_{-n} = I_n$ for $n \in \mathbb{Z}$, for $t \ge 0$ we have
$H_{\mathbb{Z}}(x, y; t) = e^{-2t} I_{x - y}(2t)$. -/
lemma intLineHeatKernel_eq_besselI_sub (x y : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    intLineHeatKernel x y t = Real.exp (-2 * t) * Real.besselI (x - y) (2 * t) := by
  rw [intLineHeatKernel_eq_of_nonneg x y ht, ← Int.cast_sub, besselI_abs_int]

private lemma graphWeightLaplacian_intLine (f : ℤ → ℝ) (x : ℤ) :
    graphWeightLaplacian (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
      (fun _ : ℤ ↦ 1) f x = 2 * f x - f (x - 1) - f (x + 1) := by
  rw [graphWeightLaplacian_real, inv_one, one_mul]
  rw [tsum_eq_sum (s := ({x - 1, x + 1} : Finset ℤ))]
  · rw [Finset.sum_pair (by omega : x - 1 ≠ x + 1)]
    have hadj_sub : SimpleGraph.intLineGraph.Adj x (x - 1) :=
      (SimpleGraph.intLineGraph_adj_iff_eq_add_or_sub x (x - 1)).mpr (Or.inr rfl)
    have hadj_add : SimpleGraph.intLineGraph.Adj x (x + 1) :=
      (SimpleGraph.intLineGraph_adj_iff_eq_add_or_sub x (x + 1)).mpr (Or.inl rfl)
    rw [WeightedGraph.simpleGraphWeight_of_adj hadj_sub,
      WeightedGraph.simpleGraphWeight_of_adj hadj_add]
    ring
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    have hnadj : ¬ SimpleGraph.intLineGraph.Adj x y := by
      rw [SimpleGraph.intLineGraph_adj_iff_eq_add_or_sub]
      tauto
    rw [WeightedGraph.simpleGraphWeight_of_not_adj hnadj, zero_mul]

private noncomputable def intLineMode (n : ℤ) (t : ℝ) : ℝ :=
  Real.exp (-2 * t) * Real.besselI n (2 * t)

private lemma hasDerivAt_intLineMode (n : ℤ) (t : ℝ) :
    HasDerivAt (intLineMode n)
      (intLineMode (n - 1) t + intLineMode (n + 1) t - 2 * intLineMode n t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.besselI n (2 * s))
      (((Real.besselI ((n : ℝ) - 1) (2 * t) + Real.besselI ((n : ℝ) + 1) (2 * t)) / 2) * 2) t :=
    ((Real.hasDerivAt_besselI_int n (2 * t)).comp t
      ((hasDerivAt_id' t).const_mul (2 : ℝ))).congr_deriv (by ring)
  refine (h1.mul h2).congr_deriv ?_
  dsimp only [intLineMode]
  rw [show ((n - 1 : ℤ) : ℝ) = (n : ℝ) - 1 by push_cast; ring,
    show ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
  ring

private lemma intLineHeatKernel_eventuallyEq_mode (x y : ℤ) {t : ℝ} (ht : 0 < t) :
    (fun s : ℝ ↦ intLineHeatKernel x y s) =ᶠ[𝓝 t] intLineMode (x - y) := by
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
  refine (intLineHeatKernel_eq_besselI_sub x y hs.le).trans ?_
  dsimp only [intLineMode]
  push_cast
  rfl

private lemma abs_intLineHeatKernel_le_one (x y : ℤ) (t : ℝ) :
    |intLineHeatKernel x y t| ≤ 1 := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [intLineHeatKernel_of_neg ht, abs_zero]
    exact zero_le_one
  · rw [intLineHeatKernel_eq_of_nonneg x y ht, abs_mul, Real.abs_exp]
    have hb : |Real.besselI (|x - y|) (2 * t)| ≤ Real.exp (2 * t) := by
      simpa [abs_of_nonneg (mul_nonneg zero_le_two ht)] using
        Real.abs_besselI_int_le_exp_abs (|x - y|) (2 * t)
    calc Real.exp (-2 * t) * |Real.besselI (|x - y|) (2 * t)|
        ≤ Real.exp (-2 * t) * Real.exp (2 * t) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = Real.exp (-2 * t + 2 * t) := (Real.exp_add _ _).symm
      _ = 1 := by simp

/-- **Example 1 (`main.tex:826–873`)**: $H_{\mathbb{Z}}(x, y; t) = e^{-2t} I_{|x - y|}(2t)$ is a
heat kernel on the integer line graph $\mathbb{Z}$ with unit edge and vertex weights. -/
theorem isHeatKernel_intLineHeatKernel :
    IsHeatKernel (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
      (fun _ : ℤ ↦ 1) intLineHeatKernel := by
  have hcont : ∀ x y : ℤ, ContinuousOn (fun t : ℝ ↦ intLineHeatKernel x y t) (Set.Ici 0) := by
    intro x y
    have hc : Continuous (intLineMode (x - y)) :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-2 * s)).mul
        ((Real.contDiff_besselI_int (x - y)).continuous.comp
          (by fun_prop : Continuous fun s : ℝ ↦ 2 * s))
    exact hc.continuousOn.congr fun t (ht : 0 ≤ t) ↦
      (intLineHeatKernel_eq_besselI_sub x y ht).trans (by dsimp only [intLineMode]; push_cast; rfl)
  have hat_zero : ∀ x y : ℤ, intLineHeatKernel x y 0 = if x = y then 1 else 0 := by
    intro x y
    rw [intLineHeatKernel_eq_of_nonneg x y le_rfl]
    simp only [mul_zero, Real.exp_zero, one_mul, Real.besselI_zero, abs_eq_zero, sub_eq_zero]
    by_cases hxy : x = y <;> simp [hxy]
  refine ⟨hcont, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y t ht
    exact ((hasDerivAt_intLineMode (x - y) t).congr_of_eventuallyEq
      (intLineHeatKernel_eventuallyEq_mode x y ht)).differentiableAt
  · intro x y t ht
    rw [heatOp_def, graphWeightLaplacian_intLine,
      ((hasDerivAt_intLineMode (x - y) t).congr_of_eventuallyEq
        (intLineHeatKernel_eventuallyEq_mode x y ht)).deriv]
    rw [intLineHeatKernel_eq_besselI_sub x y ht.le,
      intLineHeatKernel_eq_besselI_sub (x - 1) y ht.le,
      intLineHeatKernel_eq_besselI_sub (x + 1) y ht.le]
    have hsub : ((x - 1 : ℤ) : ℝ) - (y : ℝ) = ((x - y - 1 : ℤ) : ℝ) := by push_cast; ring
    have hadd : ((x + 1 : ℤ) : ℝ) - (y : ℝ) = ((x - y + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [hsub, hadd]
    dsimp only [intLineMode]
    push_cast
    ring
  · intro x y
    rw [hat_zero x y]
    by_cases hxy : x = y <;> simp [hxy]
  · intro x y
    have hlim : Filter.Tendsto (fun t : ℝ ↦ intLineHeatKernel x y t) (𝓝[>] 0)
        (𝓝 (intLineHeatKernel x y 0)) :=
      ((hcont x y).continuousWithinAt le_rfl).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ h.1.le)
    rw [hat_zero x y] at hlim
    by_cases hxy : x = y <;> simpa [hxy] using hlim
  · intro T _
    exact ⟨1, fun x y t _ ↦ abs_intLineHeatKernel_le_one x y t⟩

/-- Any bounded heat kernel on $\mathbb{Z}$ with unit weights coincides with `intLineHeatKernel`
for all $t \ge 0$. -/
theorem intLineHeatKernel_eq_of_isHeatKernel
    {H : ℤ → ℤ → ℝ → ℝ}
    (hH : IsHeatKernel (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
      (fun _ : ℤ ↦ 1) H)
    (x y : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    H x y t = intLineHeatKernel x y t :=
  heatKernel_eq_of_isHeatKernel
    (hG := intLine_isInfiniteWeightedGraph) (hbd := intLine_isLaplacianBounded)
    hH isHeatKernel_intLineHeatKernel x y ht

/-- **Multinomial / Bessel generating-series identity (`main.tex:858–861`)**:
$$\left(\sum_{k=0}^{\infty} \frac{(-2t)^k}{k!}\right)
  \left(\sum_{i=0}^{\infty} \frac{t^{j + 2i}}{i!\,(j + i)!}\right)
  = e^{-2t} I_j(2t)$$
for every $j \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem intLineHeatKernel_series_eq (j : ℕ) (t : ℝ) :
    (∑' k : ℕ, (-2 * t) ^ k / (k.factorial : ℝ)) *
      (∑' i : ℕ, t ^ (j + 2 * i) / ((i.factorial : ℝ) * ((j + i).factorial : ℝ))) =
    Real.exp (-2 * t) * Real.besselI (j : ℕ) (2 * t) := by
  have hexp : (∑' k : ℕ, (-2 * t) ^ k / (k.factorial : ℝ)) = Real.exp (-2 * t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hbess : HasSum
      (fun i : ℕ ↦ t ^ (j + 2 * i) / ((i.factorial : ℝ) * ((j + i).factorial : ℝ)))
      (Real.besselI (j : ℕ) (2 * t)) := by
    refine (Real.hasSum_besselI_natCast j (2 * t)).congr_fun fun i ↦ ?_
    have h2 : (2 * t) / 2 = t := by ring
    rw [h2, show 2 * i + j = j + 2 * i by omega, show i + j = j + i by omega]
  rw [hexp, hbess.tsum_eq]

end IntLineExample

/-! ### 2. Example 2: Explicit Heat Kernel on $T_{q+1}$ (`main.tex:875–961`) -/

section RegularTreeExample

/-- The explicit heat kernel on the $(q + 1)$-regular tree $T_{q+1}$ (`\eqref{eq:heat_kernel_tree}`,
`main.tex:256, 948`):
$$H_{T_{q+1}}(x, y; t) = e^{-(q+1)t}\Bigl(q^{-r/2} I_r(2\sqrt{q}t)
  - (q - 1)\sum_{j=1}^{\infty} q^{-(r+2j)/2} I_{2j+r}(2\sqrt{q}t)\Bigr)$$
for $t \ge 0$ (and $0$ for $t < 0$), where $r = \mathrm{dist}_{T_{q+1}}(x, y)$. -/
noncomputable def regularTreeHeatKernel (q : ℕ)
    (x y : SimpleGraph.RegularTreeVertex (q + 1)) (t : ℝ) : ℝ :=
  if t < 0 then 0 else
    let r : ℕ := (SimpleGraph.regularTreeGraph (q + 1)).dist x y
    Real.exp (-((q + 1 : ℝ) * t)) *
      ((q : ℝ) ^ (-(r : ℝ) / 2) * Real.besselI r (2 * Real.sqrt q * t) -
        ((q : ℝ) - 1) * ∑' j : ℕ,
          (q : ℝ) ^ (-((r + 2 * (j + 1) : ℝ) / 2)) *
            Real.besselI (r + 2 * (j + 1)) (2 * Real.sqrt q * t))

/-- Definitional unfolding of `regularTreeHeatKernel`. -/
lemma regularTreeHeatKernel_def (q : ℕ)
    (x y : SimpleGraph.RegularTreeVertex (q + 1)) (t : ℝ) :
    regularTreeHeatKernel q x y t =
      if t < 0 then 0 else
        let r : ℕ := (SimpleGraph.regularTreeGraph (q + 1)).dist x y
        Real.exp (-((q + 1 : ℝ) * t)) *
          ((q : ℝ) ^ (-(r : ℝ) / 2) * Real.besselI r (2 * Real.sqrt q * t) -
            ((q : ℝ) - 1) * ∑' j : ℕ,
              (q : ℝ) ^ (-((r + 2 * (j + 1) : ℝ) / 2)) *
                Real.besselI (r + 2 * (j + 1)) (2 * Real.sqrt q * t)) := rfl

/-- For $t < 0$, `regularTreeHeatKernel q x y t` vanishes. -/
lemma regularTreeHeatKernel_of_neg (q : ℕ)
    {x y : SimpleGraph.RegularTreeVertex (q + 1)} {t : ℝ} (ht : t < 0) :
    regularTreeHeatKernel q x y t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Formula `\eqref{eq:heat_kernel_tree}` (`main.tex:948`) for $t \ge 0$. -/
lemma regularTreeHeatKernel_eq_of_nonneg (q : ℕ)
    (x y : SimpleGraph.RegularTreeVertex (q + 1)) {t : ℝ} (ht : 0 ≤ t) :
    regularTreeHeatKernel q x y t =
      let r : ℕ := (SimpleGraph.regularTreeGraph (q + 1)).dist x y
      Real.exp (-((q + 1 : ℝ) * t)) *
        ((q : ℝ) ^ (-(r : ℝ) / 2) * Real.besselI r (2 * Real.sqrt q * t) -
          ((q : ℝ) - 1) * ∑' j : ℕ,
            (q : ℝ) ^ (-((r + 2 * (j + 1) : ℝ) / 2)) *
              Real.besselI (r + 2 * (j + 1)) (2 * Real.sqrt q * t)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht (not_le_of_gt h)

private lemma dist_eq_length_of_isPath {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : G.dist u v = p.length := by
  obtain ⟨q, hq_path, hq_len⟩ := hG.connected.exists_path_of_dist u v
  have hpq : p = q :=
    Subtype.mk.inj (hG.isAcyclic.subsingleton_path u v |>.elim ⟨p, hp⟩ ⟨q, hq_path⟩)
  rw [hpq, hq_len]

private lemma tree_neighbor_dist_split {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {x y : V} (hxy : x ≠ y) :
    1 ≤ G.dist x y ∧ ∃ z₀ : V, G.Adj x z₀ ∧ G.dist z₀ y = G.dist x y - 1 ∧
      ∀ z : V, G.Adj x z → z ≠ z₀ → G.dist z y = G.dist x y + 1 := by
  obtain ⟨p, hp⟩ := (hG.existsUnique_path x y).exists
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ z₀ _ hadj₀ q =>
    obtain ⟨hq, _⟩ := (SimpleGraph.Walk.cons_isPath_iff hadj₀ q).mp hp
    have hdist_xy : G.dist x y = q.length + 1 := by
      rw [dist_eq_length_of_isPath hG hp, SimpleGraph.Walk.length_cons]
    have hdist_z0 : G.dist z₀ y = q.length := dist_eq_length_of_isPath hG hq
    refine ⟨by omega, z₀, hadj₀, by omega, fun z hadj hz_ne ↦ ?_⟩
    have hz_not_q : z ∉ q.support := by
      intro hzq
      have hz_supp : z ∈ (SimpleGraph.Walk.cons hadj₀ q).support := List.mem_cons_of_mem x hzq
      have hsnd : z = (SimpleGraph.Walk.cons hadj₀ q).snd :=
        hG.isAcyclic.eq_snd_of_adj_start hp hadj hz_supp
      rw [SimpleGraph.Walk.snd_cons] at hsnd
      exact hz_ne hsnd
    have hz_not_p : z ∉ (SimpleGraph.Walk.cons hadj₀ q).support := by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      exact ⟨hadj.ne.symm, hz_not_q⟩
    let p' : G.Walk z y := SimpleGraph.Walk.cons hadj.symm (SimpleGraph.Walk.cons hadj₀ q)
    have hp' : p'.IsPath := (SimpleGraph.Walk.cons_isPath_iff hadj.symm _).mpr ⟨hp, hz_not_p⟩
    rw [dist_eq_length_of_isPath hG hp']
    simp [p', hdist_xy]

private lemma graphWeightLaplacian_regularTree_radial (q : ℕ) (φ : ℕ → ℝ)
    (x y : SimpleGraph.RegularTreeVertex (q + 1)) :
    let G := SimpleGraph.regularTreeGraph (q + 1)
    graphWeightLaplacian (WeightedGraph.simpleGraphWeight G)
      (fun _ : SimpleGraph.RegularTreeVertex (q + 1) ↦ 1) (fun z ↦ φ (G.dist z y)) x =
      if x = y then
        ((q : ℝ) + 1) * (φ 0 - φ 1)
      else
        ((q : ℝ) + 1) * φ (G.dist x y) - φ (G.dist x y - 1) - (q : ℝ) * φ (G.dist x y + 1) := by
  dsimp only
  set G := SimpleGraph.regularTreeGraph (q + 1)
  rw [graphWeightLaplacian_real, inv_one, one_mul]
  rw [tsum_eq_sum (s := G.neighborFinset x)]
  swap
  · intro z hz
    have hnadj : ¬ G.Adj x z := fun h ↦ hz ((G.mem_neighborFinset x z).mpr h)
    rw [WeightedGraph.simpleGraphWeight_of_not_adj hnadj, zero_mul]
  have hsum_nb : ∑ z ∈ G.neighborFinset x,
      WeightedGraph.simpleGraphWeight G x z * (φ (G.dist x y) - φ (G.dist z y)) =
      ∑ z ∈ G.neighborFinset x, (φ (G.dist x y) - φ (G.dist z y)) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [WeightedGraph.simpleGraphWeight_of_adj ((G.mem_neighborFinset x z).mp hz), one_mul]
  rw [hsum_nb]
  split_ifs with hxy
  · subst hxy
    simp only [SimpleGraph.dist_self]
    have hconst : ∑ z ∈ G.neighborFinset x, (φ 0 - φ (G.dist z x)) =
        ∑ _z ∈ G.neighborFinset x, (φ 0 - φ 1) := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hadj : G.Adj z x := ((G.mem_neighborFinset x z).mp hz).symm
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree,
      SimpleGraph.degree_regularTreeGraph]
    push_cast; ring
  · obtain ⟨_, z₀, hadj₀, hdist₀, hdist_other⟩ :=
      tree_neighbor_dist_split (SimpleGraph.isTree_regularTreeGraph (q + 1)) hxy
    have hz₀_mem : z₀ ∈ G.neighborFinset x := (G.mem_neighborFinset x z₀).mpr hadj₀
    rw [← Finset.add_sum_erase (G.neighborFinset x)
      (fun z ↦ φ (G.dist x y) - φ (G.dist z y)) hz₀_mem, hdist₀]
    have hrest : ∑ z ∈ (G.neighborFinset x).erase z₀, (φ (G.dist x y) - φ (G.dist z y)) =
        ∑ _z ∈ (G.neighborFinset x).erase z₀, (φ (G.dist x y) - φ (G.dist x y + 1)) := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [Finset.mem_erase] at hz
      rw [hdist_other z ((G.mem_neighborFinset x z).mp hz.2) hz.1]
    rw [hrest, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hz₀_mem,
      G.card_neighborFinset_eq_degree, SimpleGraph.degree_regularTreeGraph]
    simp only [Nat.add_sub_cancel]
    ring

private noncomputable def treeBesselMode (q : ℕ) (m : ℤ) (t : ℝ) : ℝ :=
  (q : ℝ) ^ (-(m : ℝ) / 2) * Real.besselI m (2 * Real.sqrt q * t)

private lemma treeBesselMode_neg_one (q : ℕ) (hq : 2 ≤ q) (t : ℝ) :
    treeBesselMode q (-1) t = (q : ℝ) * treeBesselMode q 1 t := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hb1 : Real.besselI (-1) (2 * Real.sqrt q * t) = Real.besselI 1 (2 * Real.sqrt q * t) := by
    simpa using Real.besselI_neg_int 1 (2 * Real.sqrt q * t)
  dsimp only [treeBesselMode]
  rw [Int.cast_neg, Int.cast_one, hb1, ← mul_assoc]
  congr 1
  calc (q : ℝ) ^ (- -(1 : ℝ) / 2)
      = (q : ℝ) ^ ((1 : ℝ) + -(1 : ℝ) / 2) := by congr 1; ring
    _ = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_add hq_pos _ _
    _ = (q : ℝ) * (q : ℝ) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]

private lemma hasDerivAt_treeBesselMode (q : ℕ) (hq : 2 ≤ q) (m : ℤ) (t : ℝ) :
    HasDerivAt (treeBesselMode q m)
      (treeBesselMode q (m - 1) t + (q : ℝ) * treeBesselMode q (m + 1) t) t := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hb : HasDerivAt (fun s : ℝ ↦ Real.besselI m (2 * Real.sqrt q * s))
      (((Real.besselI ((m : ℝ) - 1) (2 * Real.sqrt q * t) +
        Real.besselI ((m : ℝ) + 1) (2 * Real.sqrt q * t)) / 2) * (2 * Real.sqrt q)) t :=
    ((Real.hasDerivAt_besselI_int m (2 * Real.sqrt q * t)).comp t
      ((hasDerivAt_id' t).const_mul (2 * Real.sqrt q))).congr_deriv (by ring)
  refine (hb.const_mul ((q : ℝ) ^ (-(m : ℝ) / 2))).congr_deriv ?_
  dsimp only [treeBesselMode]
  have hp1 : (q : ℝ) ^ (-(m : ℝ) / 2) * Real.sqrt q = (q : ℝ) ^ (-((m : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq_pos]; congr 1; ring
  have hp2 : (q : ℝ) ^ (-(m : ℝ) / 2) * Real.sqrt q =
      (q : ℝ) * (q : ℝ) ^ (-((m : ℝ) + 1) / 2) := by
    calc (q : ℝ) ^ (-(m : ℝ) / 2) * Real.sqrt q
        = (q : ℝ) ^ (-(m : ℝ) / 2) * (q : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.sqrt_eq_rpow]
      _ = (q : ℝ) ^ ((1 : ℝ) + -((m : ℝ) + 1) / 2) := by
          rw [← Real.rpow_add hq_pos]; congr 1; ring
      _ = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-((m : ℝ) + 1) / 2) := Real.rpow_add hq_pos _ _
      _ = (q : ℝ) * (q : ℝ) ^ (-((m : ℝ) + 1) / 2) := by rw [Real.rpow_one]
  rw [show ((m - 1 : ℤ) : ℝ) = (m : ℝ) - 1 by push_cast; ring,
    show ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
  calc (q : ℝ) ^ (-(m : ℝ) / 2) *
        (((Real.besselI ((m : ℝ) - 1) (2 * Real.sqrt q * t) +
          Real.besselI ((m : ℝ) + 1) (2 * Real.sqrt q * t)) / 2) * (2 * Real.sqrt q))
      = ((q : ℝ) ^ (-(m : ℝ) / 2) * Real.sqrt q) *
          Real.besselI ((m : ℝ) - 1) (2 * Real.sqrt q * t) +
        ((q : ℝ) ^ (-(m : ℝ) / 2) * Real.sqrt q) *
          Real.besselI ((m : ℝ) + 1) (2 * Real.sqrt q * t) := by ring
    _ = (q : ℝ) ^ (-((m : ℝ) - 1) / 2) * Real.besselI ((m : ℝ) - 1) (2 * Real.sqrt q * t) +
        (q : ℝ) * ((q : ℝ) ^ (-((m : ℝ) + 1) / 2) *
          Real.besselI ((m : ℝ) + 1) (2 * Real.sqrt q * t)) := by
        congr 1
        · rw [hp1]
        · rw [hp2, mul_assoc]

private lemma abs_treeBesselMode_nat_le (q : ℕ) (hq : 2 ≤ q) (k : ℕ) {R s : ℝ} (hs : |s| ≤ R) :
    |treeBesselMode q (k : ℤ) s| ≤ (1 / 2 : ℝ) ^ (k / 2) * Real.exp (2 * Real.sqrt q * R) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq_ge_two : (2 : ℝ) ≤ q := by exact_mod_cast hq
  dsimp only [treeBesselMode]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq_pos _)]
  have hb : |Real.besselI (k : ℤ) (2 * Real.sqrt q * s)| ≤ Real.exp (2 * Real.sqrt q * R) := by
    have harg : |2 * Real.sqrt q * s| ≤ 2 * Real.sqrt q * R := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt q)]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    exact (Real.abs_besselI_int_le_exp_abs (k : ℤ) (2 * Real.sqrt q * s)).trans
      (Real.exp_le_exp.mpr harg)
  have hpow_le : (q : ℝ) ^ (-((k : ℤ) : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (k / 2) := by
    have hcast : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
      have hk2 : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
      have hk2' : ((2 * (k / 2) : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
      push_cast at hk2'; linarith
    calc (q : ℝ) ^ (-((k : ℤ) : ℝ) / 2)
        ≤ (q : ℝ) ^ (-((k / 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [Int.cast_natCast]; linarith)
      _ = ((q : ℝ)⁻¹) ^ (k / 2) := by
          rw [Real.rpow_neg hq_pos.le, Real.rpow_natCast, inv_pow]
      _ ≤ (1 / 2 : ℝ) ^ (k / 2) := by
          rw [one_div]
          exact pow_le_pow_left₀ (inv_nonneg.mpr hq_pos.le)
            (inv_anti₀ zero_lt_two hq_ge_two) _
  exact mul_le_mul hpow_le hb (abs_nonneg _) (by positivity)

private noncomputable def treeTailSum (q r : ℕ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, treeBesselMode q (r + 2 * (j + 1) : ℕ) t

private lemma hasDerivAt_treeTailSum (q : ℕ) (hq : 2 ≤ q) (r : ℕ) (t : ℝ) :
    HasDerivAt (treeTailSum q r)
      (∑' j : ℕ, (treeBesselMode q ((r + 2 * (j + 1) : ℕ) - 1) t +
        (q : ℝ) * treeBesselMode q ((r + 2 * (j + 1) : ℕ) + 1) t)) t := by
  let R : ℝ := |t| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let C : ℝ := (1 + (q : ℝ)) * Real.exp (2 * Real.sqrt q * R)
  refine hasDerivAt_tsum_of_isPreconnected (u := fun j : ℕ ↦ C * (1 / 2 : ℝ) ^ j)
    (t := Set.Ioo (-R) R) (y₀ := 0)
    ((summable_geometric_two).mul_left C) isOpen_Ioo isPreconnected_Ioo
    (fun j s _ ↦ hasDerivAt_treeBesselMode q hq (r + 2 * (j + 1) : ℕ) s)
    (fun j s hs ↦ ?_) ⟨neg_lt_zero.mpr hR, hR⟩
    (by
      refine summable_zero.congr fun j ↦ ?_
      dsimp only [treeBesselMode]
      have hne : (((r + 2 * (j + 1) : ℕ) : ℤ) : ℝ) ≠ 0 := by positivity
      rw [mul_zero, Real.besselI_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero])
    ⟨by dsimp [R]; linarith [neg_abs_le t], by dsimp [R]; linarith [le_abs_self t]⟩
  have hsR : |s| ≤ R := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
  have hm1 : ((r + 2 * (j + 1) : ℕ) : ℤ) - 1 = ((r + 2 * j + 1 : ℕ) : ℤ) := by push_cast; ring
  have hm2 : ((r + 2 * (j + 1) : ℕ) : ℤ) + 1 = ((r + 2 * j + 3 : ℕ) : ℤ) := by push_cast; ring
  rw [Real.norm_eq_abs, hm1, hm2]
  have hb1 : |treeBesselMode q (r + 2 * j + 1 : ℕ) s| ≤
      (1 / 2 : ℝ) ^ j * Real.exp (2 * Real.sqrt q * R) :=
    (abs_treeBesselMode_nat_le q hq (r + 2 * j + 1) hsR).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (Real.exp_pos _).le)
  have hb2 : |treeBesselMode q (r + 2 * j + 3 : ℕ) s| ≤
      (1 / 2 : ℝ) ^ j * Real.exp (2 * Real.sqrt q * R) :=
    (abs_treeBesselMode_nat_le q hq (r + 2 * j + 3) hsR).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (Real.exp_pos _).le)
  have hq_abs : (q : ℝ) * |treeBesselMode q (r + 2 * j + 3 : ℕ) s| =
      |(q : ℝ) * treeBesselMode q (r + 2 * j + 3 : ℕ) s| := by
    rw [abs_mul, abs_of_nonneg (a := (q : ℝ)) (Nat.cast_nonneg q)]
  calc |treeBesselMode q (r + 2 * j + 1 : ℕ) s +
          (q : ℝ) * treeBesselMode q (r + 2 * j + 3 : ℕ) s|
      ≤ |treeBesselMode q (r + 2 * j + 1 : ℕ) s| +
          (q : ℝ) * |treeBesselMode q (r + 2 * j + 3 : ℕ) s| := by
        rw [hq_abs]; exact abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) ^ j * Real.exp (2 * Real.sqrt q * R) +
          (q : ℝ) * ((1 / 2 : ℝ) ^ j * Real.exp (2 * Real.sqrt q * R)) := by gcongr
    _ = C * (1 / 2 : ℝ) ^ j := by dsimp [C]; ring

private lemma summable_treeBesselMode_odd (q : ℕ) (hq : 2 ≤ q) (r : ℕ) (t : ℝ) :
    Summable (fun j : ℕ ↦ treeBesselMode q (r + 2 * j + 1 : ℕ) t) := by
  refine Summable.of_norm_bounded ((summable_geometric_two).mul_left
    (Real.exp (2 * Real.sqrt q * |t|))) fun j ↦ ?_
  rw [Real.norm_eq_abs]
  refine (abs_treeBesselMode_nat_le q hq (r + 2 * j + 1) le_rfl).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : j ≤ (r + 2 * j + 1) / 2))
    (Real.exp_pos _).le

private noncomputable def treeFactor (q r : ℕ) (t : ℝ) : ℝ :=
  treeBesselMode q r t - ((q : ℝ) - 1) * treeTailSum q r t

private lemma hasDerivAt_treeFactor_pos (q : ℕ) (hq : 2 ≤ q) {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    HasDerivAt (treeFactor q r) (treeFactor q (r - 1) t + (q : ℝ) * treeFactor q (r + 1) t) t := by
  have hd := (hasDerivAt_treeBesselMode q hq r t).sub
    ((hasDerivAt_treeTailSum q hq r t).const_mul ((q : ℝ) - 1))
  refine hd.congr_deriv ?_
  have hs_odd := summable_treeBesselMode_odd q hq r t
  have hs_shift : Summable (fun j : ℕ ↦ treeBesselMode q (r + 2 * j + 3 : ℕ) t) := by
    refine ((summable_nat_add_iff 1).mpr hs_odd).congr fun j ↦ ?_
    congr 1
  have hsplit : ∑' j : ℕ, (treeBesselMode q ((r + 2 * (j + 1) : ℕ) - 1) t +
        (q : ℝ) * treeBesselMode q ((r + 2 * (j + 1) : ℕ) + 1) t) =
      treeBesselMode q (r + 1 : ℕ) t +
        ((q : ℝ) + 1) * ∑' j : ℕ, treeBesselMode q (r + 2 * j + 3 : ℕ) t := by
    have hrew : (fun j : ℕ ↦ treeBesselMode q ((r + 2 * (j + 1) : ℕ) - 1) t +
        (q : ℝ) * treeBesselMode q ((r + 2 * (j + 1) : ℕ) + 1) t) =
        fun j : ℕ ↦ treeBesselMode q (r + 2 * j + 1 : ℕ) t +
          (q : ℝ) * treeBesselMode q (r + 2 * j + 3 : ℕ) t := funext fun j ↦ by
      rw [show ((r + 2 * (j + 1) : ℕ) : ℤ) - 1 = ((r + 2 * j + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((r + 2 * (j + 1) : ℕ) : ℤ) + 1 = ((r + 2 * j + 3 : ℕ) : ℤ) by push_cast; ring]
    rw [hrew, hs_odd.tsum_add (hs_shift.mul_left _), tsum_mul_left, hs_odd.tsum_eq_zero_add]
    have h0 : treeBesselMode q (r + 2 * 0 + 1 : ℕ) t = treeBesselMode q (r + 1 : ℕ) t := rfl
    have htail : (∑' j : ℕ, treeBesselMode q (r + 2 * (j + 1) + 1 : ℕ) t) =
        ∑' j : ℕ, treeBesselMode q (r + 2 * j + 3 : ℕ) t := by
      refine tsum_congr fun j ↦ ?_; congr 1
    rw [h0, htail]; ring
  have htail_m : treeTailSum q (r - 1) t =
      treeBesselMode q (r + 1 : ℕ) t + ∑' j : ℕ, treeBesselMode q (r + 2 * j + 3 : ℕ) t := by
    dsimp only [treeTailSum]
    have hrew : (fun j : ℕ ↦ treeBesselMode q ((r - 1) + 2 * (j + 1) : ℕ) t) =
        fun j : ℕ ↦ treeBesselMode q (r + 2 * j + 1 : ℕ) t := funext fun j ↦ by
      congr 1; norm_cast; omega
    rw [hrew, hs_odd.tsum_eq_zero_add]
    have h0 : treeBesselMode q (r + 2 * 0 + 1 : ℕ) t = treeBesselMode q (r + 1 : ℕ) t := rfl
    have htail : (∑' j : ℕ, treeBesselMode q (r + 2 * (j + 1) + 1 : ℕ) t) =
        ∑' j : ℕ, treeBesselMode q (r + 2 * j + 3 : ℕ) t := by
      refine tsum_congr fun j ↦ ?_; congr 1
    rw [h0, htail]
  have htail_p : treeTailSum q (r + 1) t =
      ∑' j : ℕ, treeBesselMode q (r + 2 * j + 3 : ℕ) t := by
    dsimp only [treeTailSum]
    refine tsum_congr fun j ↦ ?_; congr 1; push_cast; ring
  dsimp only [treeFactor]
  rw [hsplit, htail_m, htail_p, show ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) by omega,
    show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; ring]
  ring

private lemma hasDerivAt_treeFactor_zero (q : ℕ) (hq : 2 ≤ q) (t : ℝ) :
    HasDerivAt (treeFactor q 0) (((q : ℝ) + 1) * treeFactor q 1 t) t := by
  have hd := (hasDerivAt_treeBesselMode q hq 0 t).sub
    ((hasDerivAt_treeTailSum q hq 0 t).const_mul ((q : ℝ) - 1))
  refine hd.congr_deriv ?_
  have hs_odd := summable_treeBesselMode_odd q hq 0 t
  have hs_shift : Summable (fun j : ℕ ↦ treeBesselMode q (0 + 2 * j + 3 : ℕ) t) := by
    refine ((summable_nat_add_iff 1).mpr hs_odd).congr fun j ↦ ?_
    congr 1
  have hsplit : ∑' j : ℕ, (treeBesselMode q ((0 + 2 * (j + 1) : ℕ) - 1) t +
        (q : ℝ) * treeBesselMode q ((0 + 2 * (j + 1) : ℕ) + 1) t) =
      treeBesselMode q (1 : ℕ) t +
        ((q : ℝ) + 1) * ∑' j : ℕ, treeBesselMode q (0 + 2 * j + 3 : ℕ) t := by
    have hrew : (fun j : ℕ ↦ treeBesselMode q ((0 + 2 * (j + 1) : ℕ) - 1) t +
        (q : ℝ) * treeBesselMode q ((0 + 2 * (j + 1) : ℕ) + 1) t) =
        fun j : ℕ ↦ treeBesselMode q (0 + 2 * j + 1 : ℕ) t +
          (q : ℝ) * treeBesselMode q (0 + 2 * j + 3 : ℕ) t := funext fun j ↦ by
      rw [show ((0 + 2 * (j + 1) : ℕ) : ℤ) - 1 = ((0 + 2 * j + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((0 + 2 * (j + 1) : ℕ) : ℤ) + 1 = ((0 + 2 * j + 3 : ℕ) : ℤ) by push_cast; ring]
    rw [hrew, hs_odd.tsum_add (hs_shift.mul_left _), tsum_mul_left, hs_odd.tsum_eq_zero_add]
    have h0 : treeBesselMode q (0 + 2 * 0 + 1 : ℕ) t = treeBesselMode q (1 : ℕ) t := rfl
    have htail : (∑' j : ℕ, treeBesselMode q (0 + 2 * (j + 1) + 1 : ℕ) t) =
        ∑' j : ℕ, treeBesselMode q (0 + 2 * j + 3 : ℕ) t := by
      refine tsum_congr fun j ↦ ?_; congr 1
    rw [h0, htail]; ring
  have htail_one : treeTailSum q 1 t = ∑' j : ℕ, treeBesselMode q (0 + 2 * j + 3 : ℕ) t := by
    dsimp only [treeTailSum]
    refine tsum_congr fun j ↦ ?_; congr 1; push_cast; ring
  dsimp only [treeFactor]
  rw [hsplit, htail_one, show ((0 : ℤ) - 1) = (-1 : ℤ) by ring, treeBesselMode_neg_one q hq t]
  simp only [Nat.cast_one, zero_add]
  ring

private lemma regularTreeHeatKernel_eq_exp_mul_treeFactor (q : ℕ)
    (x y : SimpleGraph.RegularTreeVertex (q + 1)) {t : ℝ} (ht : 0 ≤ t) :
    regularTreeHeatKernel q x y t =
      Real.exp (-((q + 1 : ℝ) * t)) *
        treeFactor q ((SimpleGraph.regularTreeGraph (q + 1)).dist x y) t := by
  rw [regularTreeHeatKernel_eq_of_nonneg q x y ht]
  dsimp only [treeFactor, treeTailSum, treeBesselMode]
  push_cast
  simp_rw [neg_div]

private lemma abs_regularTreeHeatKernel_le (q : ℕ) (hq : 2 ≤ q)
    (x y : SimpleGraph.RegularTreeVertex (q + 1)) {t T : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |regularTreeHeatKernel q x y t| ≤ (q : ℝ) * Real.exp (2 * Real.sqrt q * T) := by
  rw [regularTreeHeatKernel_eq_exp_mul_treeFactor q x y ht.1, abs_mul, Real.abs_exp]
  have hexp_le : Real.exp (-((q + 1 : ℝ) * t)) ≤ 1 := by
    have hnn : (0 : ℝ) ≤ ((q : ℝ) + 1) * t := by have := ht.1; positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  set r := (SimpleGraph.regularTreeGraph (q + 1)).dist x y
  have ht_abs_le : |t| ≤ T := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hlead : |treeBesselMode q r t| ≤ Real.exp (2 * Real.sqrt q * T) := by
    refine (abs_treeBesselMode_nat_le q hq r ht_abs_le).trans ?_
    simpa using mul_le_mul_of_nonneg_right
      (pow_le_one₀ (by norm_num) (by norm_num) : (1 / 2 : ℝ) ^ (r / 2) ≤ 1)
      (Real.exp_pos (2 * Real.sqrt q * T)).le
  have htail_sum : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) * Real.exp (2 * Real.sqrt q * T)) :=
    ((summable_geometric_two).comp_injective (add_left_injective 1)).mul_right _
  have htail_le : |treeTailSum q r t| ≤ Real.exp (2 * Real.sqrt q * T) := by
    have hterm_sum : Summable (fun j : ℕ ↦ ‖treeBesselMode q (r + 2 * (j + 1) : ℕ) t‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) htail_sum
      rw [Real.norm_eq_abs]
      refine (abs_treeBesselMode_nat_le q hq (r + 2 * (j + 1)) ht_abs_le).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega : j + 1 ≤ (r + 2 * (j + 1)) / 2))
        (Real.exp_pos _).le
    have hnorm : |treeTailSum q r t| ≤ ∑' j : ℕ, ‖treeBesselMode q (r + 2 * (j + 1) : ℕ) t‖ :=
      norm_tsum_le_tsum_norm hterm_sum
    refine hnorm.trans ?_
    have hts : (∑' j : ℕ, ‖treeBesselMode q (r + 2 * (j + 1) : ℕ) t‖) ≤
        ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * Real.exp (2 * Real.sqrt q * T) := by
      refine hterm_sum.tsum_le_tsum (fun j ↦ ?_) htail_sum
      rw [Real.norm_eq_abs]
      refine (abs_treeBesselMode_nat_le q hq (r + 2 * (j + 1)) ht_abs_le).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega : j + 1 ≤ (r + 2 * (j + 1)) / 2))
        (Real.exp_pos _).le
    refine hts.trans_eq ?_
    rw [tsum_mul_right, show (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) = 1 by
      simp_rw [pow_succ', tsum_mul_left, tsum_geometric_two]; norm_num, one_mul]
  have hq1_nn : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hfac : |treeFactor q r t| ≤ (q : ℝ) * Real.exp (2 * Real.sqrt q * T) := by
    dsimp only [treeFactor]
    have hq1_abs : ((q : ℝ) - 1) * |treeTailSum q r t| =
        |((q : ℝ) - 1) * treeTailSum q r t| := by
      rw [abs_mul, abs_of_nonneg hq1_nn]
    calc |treeBesselMode q r t - ((q : ℝ) - 1) * treeTailSum q r t|
        ≤ |treeBesselMode q r t| + ((q : ℝ) - 1) * |treeTailSum q r t| := by
          rw [hq1_abs]; exact abs_sub _ _
      _ ≤ Real.exp (2 * Real.sqrt q * T) + ((q : ℝ) - 1) * Real.exp (2 * Real.sqrt q * T) := by
          gcongr
      _ = (q : ℝ) * Real.exp (2 * Real.sqrt q * T) := by ring
  calc Real.exp (-((q + 1 : ℝ) * t)) * |treeFactor q r t|
      ≤ 1 * ((q : ℝ) * Real.exp (2 * Real.sqrt q * T)) :=
        mul_le_mul hexp_le hfac (abs_nonneg _) zero_le_one
    _ = (q : ℝ) * Real.exp (2 * Real.sqrt q * T) := one_mul _

/-- **Example 2 (`\label{ex. dirac seed tree}`, `\eqref{eq:heat_kernel_tree}`,
`main.tex:875–961`)**: for every $q \ge 2$, `regularTreeHeatKernel q` is a heat kernel on the
$(q + 1)$-regular tree $T_{q+1}$ with unit edge and vertex weights. -/
theorem isHeatKernel_regularTreeHeatKernel (q : ℕ) (hq : 2 ≤ q) :
    IsHeatKernel (WeightedGraph.simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1)))
      (fun _ : SimpleGraph.RegularTreeVertex (q + 1) ↦ 1) (regularTreeHeatKernel q) := by
  have hcont : ∀ x y : SimpleGraph.RegularTreeVertex (q + 1),
      ContinuousOn (fun t : ℝ ↦ regularTreeHeatKernel q x y t) (Set.Ici 0) := by
    intro x y
    set r := (SimpleGraph.regularTreeGraph (q + 1)).dist x y
    have hdiff_fac : Differentiable ℝ (treeFactor q r) := fun t ↦ by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · rw [hr0]; exact (hasDerivAt_treeFactor_zero q hq t).differentiableAt
      · exact (hasDerivAt_treeFactor_pos q hq hrpos t).differentiableAt
    have hc : Continuous (fun t : ℝ ↦ Real.exp (-((q + 1 : ℝ) * t)) * treeFactor q r t) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-((q + 1 : ℝ) * t))).mul
        hdiff_fac.continuous
    exact hc.continuousOn.congr fun t (ht : 0 ≤ t) ↦
      regularTreeHeatKernel_eq_exp_mul_treeFactor q x y ht
  have hat_zero : ∀ x y : SimpleGraph.RegularTreeVertex (q + 1),
      regularTreeHeatKernel q x y 0 = if x = y then 1 else 0 := by
    intro x y
    rw [regularTreeHeatKernel_eq_of_nonneg q x y le_rfl]
    dsimp only
    set r := (SimpleGraph.regularTreeGraph (q + 1)).dist x y
    have htail0 : (∑' j : ℕ, (q : ℝ) ^ (-((r + 2 * (j + 1) : ℝ) / 2)) *
        Real.besselI (r + 2 * (j + 1)) (2 * Real.sqrt q * 0)) = 0 := by
      have hzero_fn : (fun j : ℕ ↦ (q : ℝ) ^ (-((r + 2 * (j + 1) : ℝ) / 2)) *
          Real.besselI (r + 2 * (j + 1)) (2 * Real.sqrt q * 0)) = 0 := by
        ext j
        have hne : (r : ℝ) + 2 * ((j : ℝ) + 1) ≠ 0 := by positivity
        rw [Pi.zero_apply, mul_zero, Real.besselI_zero,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      rw [hzero_fn]
      change (∑' _ : ℕ, (0 : ℝ)) = 0
      exact tsum_zero
    rw [htail0]
    simp only [mul_zero, sub_zero, neg_zero, Real.exp_zero, one_mul,
      Real.besselI_zero, Nat.cast_eq_zero]
    have hr0 : r = 0 ↔ x = y :=
      (SimpleGraph.connected_regularTreeGraph (q + 1)).dist_eq_zero_iff
    by_cases hxy : x = y
    · have hr : r = 0 := hr0.mpr hxy; simp [hxy, hr]
    · have hr : r ≠ 0 := mt hr0.mp hxy; simp [hxy, hr]
  refine ⟨hcont, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y t ht
    set r := (SimpleGraph.regularTreeGraph (q + 1)).dist x y
    have hev : (fun s : ℝ ↦ regularTreeHeatKernel q x y s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Real.exp (-((q + 1 : ℝ) * s)) * treeFactor q r s := by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
      exact regularTreeHeatKernel_eq_exp_mul_treeFactor q x y hs.le
    have hdiff_fac : DifferentiableAt ℝ (treeFactor q r) t := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · rw [hr0]; exact (hasDerivAt_treeFactor_zero q hq t).differentiableAt
      · exact (hasDerivAt_treeFactor_pos q hq hrpos t).differentiableAt
    exact (((by fun_prop : DifferentiableAt ℝ
      (fun s : ℝ ↦ Real.exp (-((q + 1 : ℝ) * s))) t).fun_mul hdiff_fac).congr_of_eventuallyEq hev)
  · intro x y t ht
    set G := SimpleGraph.regularTreeGraph (q + 1)
    set r := G.dist x y
    have hev : (fun s : ℝ ↦ regularTreeHeatKernel q x y s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Real.exp (-((q + 1 : ℝ) * s)) * treeFactor q r s := by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
      exact regularTreeHeatKernel_eq_exp_mul_treeFactor q x y hs.le
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-((q + 1 : ℝ) * s)))
        (Real.exp (-((q + 1 : ℝ) * t)) * (-((q : ℝ) + 1))) t := by
      refine (((hasDerivAt_id' t).const_mul (-((q : ℝ) + 1))).exp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp only [Function.comp_apply, id_eq]; congr 1; ring
      · congr 1
        · congr 1; ring
        · ring
    have hlap : graphWeightLaplacian (WeightedGraph.simpleGraphWeight G)
        (fun _ : SimpleGraph.RegularTreeVertex (q + 1) ↦ 1)
        (fun z ↦ regularTreeHeatKernel q z y t) x =
        Real.exp (-((q + 1 : ℝ) * t)) *
          (if x = y then
            ((q : ℝ) + 1) * (treeFactor q 0 t - treeFactor q 1 t)
          else
            ((q : ℝ) + 1) * treeFactor q r t - treeFactor q (r - 1) t -
              (q : ℝ) * treeFactor q (r + 1) t) := by
      have hslice : (fun z ↦ regularTreeHeatKernel q z y t) =
          fun z ↦ Real.exp (-((q + 1 : ℝ) * t)) * treeFactor q (G.dist z y) t :=
        funext fun z ↦ regularTreeHeatKernel_eq_exp_mul_treeFactor q z y ht.le
      rw [hslice]
      change graphWeightLaplacian (WeightedGraph.simpleGraphWeight G)
        (fun _ ↦ 1) (Real.exp (-((q + 1 : ℝ) * t)) • fun z ↦ treeFactor q (G.dist z y) t) x = _
      rw [graphWeightLaplacian_smul,
        graphWeightLaplacian_regularTree_radial q (fun m ↦ treeFactor q m t) x y]
      rfl
    rw [heatOp_def, hlap]
    by_cases hxy : x = y
    · have hr0 : r = 0 :=
        (SimpleGraph.connected_regularTreeGraph (q + 1)).dist_eq_zero_iff.mpr hxy
      have hfac_d : HasDerivAt (treeFactor q r) (((q : ℝ) + 1) * treeFactor q 1 t) t := by
        rw [hr0]; exact hasDerivAt_treeFactor_zero q hq t
      rw [((hexp_d.mul hfac_d).congr_of_eventuallyEq hev).deriv,
        ite_eq_left_iff.mpr (fun h ↦ absurd hxy h), hr0]
      ring
    · have hrpos : 1 ≤ r :=
        (SimpleGraph.connected_regularTreeGraph (q + 1)).pos_dist_of_ne hxy
      have hfac_d := hasDerivAt_treeFactor_pos q hq hrpos t
      rw [((hexp_d.mul hfac_d).congr_of_eventuallyEq hev).deriv,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
      ring
  · intro x y
    rw [hat_zero x y]
    by_cases hxy : x = y <;> simp [hxy]
  · intro x y
    have hlim : Filter.Tendsto (fun t : ℝ ↦ regularTreeHeatKernel q x y t) (𝓝[>] 0)
        (𝓝 (regularTreeHeatKernel q x y 0)) :=
      ((hcont x y).continuousWithinAt le_rfl).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ h.1.le)
    rw [hat_zero x y] at hlim
    by_cases hxy : x = y <;> simpa [hxy] using hlim
  · intro T _
    exact ⟨(q : ℝ) * Real.exp (2 * Real.sqrt q * T),
      fun x y t ht ↦ abs_regularTreeHeatKernel_le q hq x y ht⟩

/-- **Uniqueness corollary for regular trees (`\eqref{eq:heat_kernel_tree}`, `main.tex:948`)**:
for every $q \ge 2$, any bounded heat kernel on $T_{q+1}$ with unit edge and vertex weights
coincides with `regularTreeHeatKernel q` for all $t \ge 0$. -/
theorem regularTreeHeatKernel_eq_of_isHeatKernel (q : ℕ) (hq : 2 ≤ q)
    {H : SimpleGraph.RegularTreeVertex (q + 1) → SimpleGraph.RegularTreeVertex (q + 1) → ℝ → ℝ}
    (hH : IsHeatKernel (WeightedGraph.simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1)))
      (fun _ : SimpleGraph.RegularTreeVertex (q + 1) ↦ 1) H)
    (x y : SimpleGraph.RegularTreeVertex (q + 1)) {t : ℝ} (ht : 0 ≤ t) :
    H x y t = regularTreeHeatKernel q x y t := by
  have : NeZero q := ⟨by omega⟩
  exact heatKernel_eq_of_isHeatKernel
    (hG := regularTree_isInfiniteWeightedGraph q) (hbd := regularTree_isLaplacianBounded q)
    hH (isHeatKernel_regularTreeHeatKernel q hq) x y ht

end RegularTreeExample

end Papers.arxiv_2404_11535
