module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yi C. Huang and Ze Yang, "Refined Diameter Bounds under Curvature Dimension Conditions",
arXiv:2405.11174, https://arxiv.org/abs/2405.11174. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.GraphCurvature.BakryEmery
public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Core Definitions for Bakry–Émery Diameter Bounds (`arXiv:2405.11174`)

This module formalizes the foundational definitions of locally summable weighted graphs,
non-degenerate vertex measures, discrete Laplacians, Bakry–Émery $\Gamma$ and $\Gamma_2$
operators, curvature-dimension conditions $CD(K, n)$ for $K \in \mathbb{R}$ and
$n \in (0, \infty]$, combinatorial and resistance distances and diameters, normalized vertex
degrees, and graph completeness (in the sense of Hua–Lin and Gong–Lin) from Section 1 of
Yi C. Huang and Ze Yang, *Refined Diameter Bounds under Curvature Dimension Conditions*
(`arXiv:2405.11174`).

## Main declarations

- **Vertex measures and connectivity**: `Papers.arxiv_2405_11174.IsNonDegenerateMeasure`,
  `Papers.arxiv_2405_11174.isNonDegenerateMeasure_iff_zero_lt_iInf`,
  `Papers.arxiv_2405_11174.countable_of_isGraphWeight_connected`.
- **Discrete Laplacian and Bakry–Émery operators**:
  `Papers.arxiv_2405_11174.measureLaplacian`, `Papers.arxiv_2405_11174.beGammaBilin`,
  `Papers.arxiv_2405_11174.beGamma`, `Papers.arxiv_2405_11174.beGamma2Bilin`,
  `Papers.arxiv_2405_11174.beGamma2`, `Papers.arxiv_2405_11174.HasFiniteGamma`,
  `Papers.arxiv_2405_11174.HasGammaLe`, `Papers.arxiv_2405_11174.InCurvatureDomain`.
- **Curvature-dimension conditions**: `Papers.arxiv_2405_11174.SatisfiesCD`,
  `Papers.arxiv_2405_11174.SatisfiesCDInfty`, `Papers.arxiv_2405_11174.SatisfiesCDExt`,
  together with equivalence bridges to `SimpleGraph.SatisfiesCD` and
  `SimpleGraph.SatisfiesCDInfty` on locally finite support graphs.
- **Distances, diameters, and normalized degree**: `Papers.arxiv_2405_11174.combDist`,
  `Papers.arxiv_2405_11174.combEDiam`, `Papers.arxiv_2405_11174.combDiam`,
  `Papers.arxiv_2405_11174.resistanceDist`, `Papers.arxiv_2405_11174.resistanceEDiam`,
  `Papers.arxiv_2405_11174.resistanceDiam`, `Papers.arxiv_2405_11174.normDeg`,
  `Papers.arxiv_2405_11174.HasBoundedNormDeg`, `Papers.arxiv_2405_11174.maxNormDeg`.
- **Graph completeness**: `Papers.arxiv_2405_11174.IsCompleteGraph`,
  `Papers.arxiv_2405_11174.isCompleteGraph_of_finite`,
  `Papers.arxiv_2405_11174.isCompleteGraph_of_locallyFinite_hasBoundedNormDeg`.

## Source correspondence

- `main.tex` (Section 1):
  - Definition 1.1 (weighted graphs and non-degeneracy, lines 100–105):
    `WeightedGraph.IsGraphWeight`, `WeightedGraph.supportGraph`,
    `Papers.arxiv_2405_11174.IsNonDegenerateMeasure`.
  - Definition 1.2 (locally finite graphs, vertex degree, connectedness, lines 106–109):
    `WeightedGraph.weightedDegree`, `SimpleGraph.Connected`.
  - Definition 1.3 (graph Laplacian, lines 110–114):
    `Papers.arxiv_2405_11174.measureLaplacian`.
  - Definition 1.4 (Bakry–Émery operators and $CD(K, n)$, lines 115–130):
    `Papers.arxiv_2405_11174.beGammaBilin`, `Papers.arxiv_2405_11174.beGamma`,
    `Papers.arxiv_2405_11174.beGamma2Bilin`, `Papers.arxiv_2405_11174.beGamma2`,
    `Papers.arxiv_2405_11174.SatisfiesCD`, `Papers.arxiv_2405_11174.SatisfiesCDInfty`,
    `Papers.arxiv_2405_11174.SatisfiesCDExt`.
  - Definition 1.5 (combinatorial distance and diameter, lines 131–139):
    `Papers.arxiv_2405_11174.combDist`, `Papers.arxiv_2405_11174.combEDiam`,
    `Papers.arxiv_2405_11174.combDiam`.
  - Definition 1.6 (resistance distance and diameter, lines 141–149):
    `Papers.arxiv_2405_11174.HasGammaLe`, `Papers.arxiv_2405_11174.resistanceDist`,
    `Papers.arxiv_2405_11174.resistanceEDiam`, `Papers.arxiv_2405_11174.resistanceDiam`.
  - Normalized degrees and completeness (lines 150, 167):
    `Papers.arxiv_2405_11174.normDeg`, `Papers.arxiv_2405_11174.HasBoundedNormDeg`,
    `Papers.arxiv_2405_11174.maxNormDeg`, `Papers.arxiv_2405_11174.IsCompleteGraph`.

## Formalization Notes

None for Section 1 definitions.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2405_11174

open WeightedGraph

section MeasuresAndConnectivity

variable {V : Type*}

/-- A vertex measure `m : V → ℝ` is non-degenerate if it is strictly positive everywhere and
uniformly bounded below by a positive constant `c > 0`. -/
def IsNonDegenerateMeasure (m : V → ℝ) : Prop :=
  (∀ x, 0 < m x) ∧ ∃ c > 0, ∀ x, c ≤ m x

lemma isNonDegenerateMeasure_def (m : V → ℝ) :
    IsNonDegenerateMeasure m = ((∀ x, 0 < m x) ∧ ∃ c > 0, ∀ x, c ≤ m x) := rfl

@[simp, grind =] lemma isNonDegenerateMeasure_iff (m : V → ℝ) :
    IsNonDegenerateMeasure m ↔ (∀ x, 0 < m x) ∧ ∃ c > 0, ∀ x, c ≤ m x := Iff.rfl

lemma IsNonDegenerateMeasure.pos {m : V → ℝ} (hm : IsNonDegenerateMeasure m) (x : V) :
    0 < m x :=
  hm.1 x

lemma IsNonDegenerateMeasure.exists_pos_le {m : V → ℝ} (hm : IsNonDegenerateMeasure m) :
    ∃ c > 0, ∀ x, c ≤ m x :=
  hm.2

/-- On a nonempty vertex set, `IsNonDegenerateMeasure m` holds if and only if `m` is everywhere
strictly positive and `0 < ⨅ x, m x`. -/
theorem isNonDegenerateMeasure_iff_zero_lt_iInf [Nonempty V] (m : V → ℝ) :
    IsNonDegenerateMeasure m ↔ (∀ x, 0 < m x) ∧ 0 < ⨅ x, m x := by
  constructor
  · rintro ⟨hm_pos, c, hc, hle⟩
    exact ⟨hm_pos, lt_of_lt_of_le hc (le_ciInf hle)⟩
  · rintro ⟨hm_pos, hinf⟩
    refine ⟨hm_pos, ⨅ x, m x, hinf, fun x ↦ ?_⟩
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun y ↦ (hm_pos y).le⟩ x

/-- Every connected locally summable weighted graph has a countable vertex set. -/
theorem countable_of_isGraphWeight_connected {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) : Countable V := by
  classical
  let G := supportGraph w hw
  have hadj_count : ∀ x : V, Set.Countable {y : V | G.Adj x y} := fun x ↦ by
    have hsub : {y : V | G.Adj x y} ⊆ Function.support (w x) := fun y hy ↦ by
      rw [Function.mem_support]
      exact ((supportGraph_adj w hw x y).mp hy).ne'
    exact (hw.summable x).countable_support.mono hsub
  let x₀ : V := hconn.nonempty.some
  let sphere : ℕ → Set V := Nat.rec {x₀} fun _ S ↦ S ∪ ⋃ x ∈ S, {y : V | G.Adj x y}
  have hsphere_count : ∀ n : ℕ, (sphere n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_singleton x₀
    | succ n ih => exact ih.union (ih.biUnion fun x _ ↦ hadj_count x)
  have hwalk_mem : ∀ {x y : V} (p : G.Walk x y) (n : ℕ),
      x ∈ sphere n → y ∈ sphere (n + p.length) := by
    intro x y p
    induction p with
    | nil =>
      intro n hx
      simpa using hx
    | @cons a b c hab q ih =>
      intro n ha
      have hb : b ∈ sphere (n + 1) :=
        Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨a, ha, hab⟩)
      have hlen : n + (SimpleGraph.Walk.cons hab q).length = (n + 1) + q.length := by
        simp [SimpleGraph.Walk.length_cons]; omega
      rw [hlen]
      exact ih (n + 1) hb
  have huniv : (Set.univ : Set V) ⊆ ⋃ n : ℕ, sphere n := by
    intro y _
    obtain ⟨p⟩ := hconn x₀ y
    exact Set.mem_iUnion.mpr ⟨p.length, by simpa using hwalk_mem p 0 (Set.mem_singleton x₀)⟩
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion hsphere_count).mono huniv)

end MeasuresAndConnectivity

/-! ### Discrete Laplacian and Bakry–Émery Operators -/

section Operators

variable {V : Type*}

/-- The graph Laplacian $\Delta f(x) = \frac{1}{m(x)} \sum_{y \in V} w(x, y) (f(y) - f(x))$. -/
noncomputable def measureLaplacian (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  (m x)⁻¹ * ∑' y, w x y * (f y - f x)

lemma measureLaplacian_def (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (x : V) :
    measureLaplacian w m f x = (m x)⁻¹ * ∑' y, w x y * (f y - f x) := rfl

/-- Relationship between `measureLaplacian` and the positive-semidefinite `formalLaplacian`. -/
theorem measureLaplacian_eq_neg_inv_mul_formalLaplacian (w : V → V → ℝ) (m : V → ℝ)
    (f : V → ℝ) (x : V) :
    measureLaplacian w m f x = -(m x)⁻¹ * formalLaplacian w f x := by
  rw [measureLaplacian_def, formalLaplacian_def]
  have hneg : (∑' y, w x y * (f y - f x)) = -(∑' y, w x y * (f x - f y)) := by
    rw [← tsum_neg]
    exact tsum_congr fun y ↦ by ring
  rw [hneg]; ring

/-- On a combinatorially locally finite support graph, `measureLaplacian` agrees with
`SimpleGraph.weightedLaplacian`. -/
theorem measureLaplacian_eq_weightedLaplacian {w : V → V → ℝ} (hw : IsGraphWeight w)
    [(supportGraph w hw).LocallyFinite] (m : V → ℝ) (f : V → ℝ) (x : V) :
    measureLaplacian w m f x = (supportGraph w hw).weightedLaplacian w m f x := by
  rw [measureLaplacian_def, SimpleGraph.weightedLaplacian_def]
  congr 1
  refine tsum_eq_sum fun y hy ↦ ?_
  have hle : w x y ≤ 0 := not_lt.mp fun hlt ↦
    hy ((SimpleGraph.mem_neighborFinset _ x y).mpr ((supportGraph_adj w hw x y).mpr hlt))
  have h0 : w x y = 0 := le_antisymm hle (hw.nonneg x y)
  rw [h0, zero_mul]

@[simp, grind =] lemma measureLaplacian_zero (w : V → V → ℝ) (m : V → ℝ) (x : V) :
    measureLaplacian w m 0 x = 0 := by
  simp [measureLaplacian_def]

@[simp] lemma measureLaplacian_const (w : V → V → ℝ) (m : V → ℝ) (c : ℝ) (x : V) :
    measureLaplacian w m (fun _ ↦ c) x = 0 := by
  simp [measureLaplacian_def]

lemma measureLaplacian_add_const (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (c : ℝ) (x : V) :
    measureLaplacian w m (fun y ↦ f y + c) x = measureLaplacian w m f x := by
  simp [measureLaplacian_def]

private lemma summable_weight_mul_diff {w : V → V → ℝ} (hw : IsGraphWeight w) {f : V → ℝ}
    (hf : InFormalDomain w f) (x : V) :
    Summable (fun y ↦ w x y * (f y - f x)) :=
  (summable_edge_diff hw hf x).neg.congr fun _ ↦ by ring

lemma measureLaplacian_add {w : V → V → ℝ} (hw : IsGraphWeight w) (m : V → ℝ) {f g : V → ℝ}
    (hf : InFormalDomain w f) (hg : InFormalDomain w g) (x : V) :
    measureLaplacian w m (f + g) x = measureLaplacian w m f x + measureLaplacian w m g x := by
  rw [measureLaplacian_def, measureLaplacian_def, measureLaplacian_def, ← mul_add,
    ← (summable_weight_mul_diff hw hf x).tsum_add (summable_weight_mul_diff hw hg x)]
  congr 1
  exact tsum_congr fun _ ↦ by simp only [Pi.add_apply]; ring

lemma measureLaplacian_neg (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (x : V) :
    measureLaplacian w m (-f) x = -measureLaplacian w m f x := by
  rw [measureLaplacian_def, measureLaplacian_def, ← mul_neg, ← tsum_neg]
  congr 1
  exact tsum_congr fun _ ↦ by simp only [Pi.neg_apply]; ring

lemma measureLaplacian_sub {w : V → V → ℝ} (hw : IsGraphWeight w) (m : V → ℝ) {f g : V → ℝ}
    (hf : InFormalDomain w f) (hg : InFormalDomain w g) (x : V) :
    measureLaplacian w m (f - g) x = measureLaplacian w m f x - measureLaplacian w m g x := by
  rw [sub_eq_add_neg, measureLaplacian_add hw m hf (inFormalDomain_neg hg),
    measureLaplacian_neg, sub_eq_add_neg]

lemma measureLaplacian_smul (w : V → V → ℝ) (m : V → ℝ) (c : ℝ) (f : V → ℝ) (x : V) :
    measureLaplacian w m (c • f) x = c * measureLaplacian w m f x := by
  have hts : (∑' y, w x y * ((c • f) y - (c • f) x)) =
      ∑' y, c * (w x y * (f y - f x)) :=
    tsum_congr fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [measureLaplacian_def, measureLaplacian_def, hts, tsum_mul_left]; ring

/-- The bilinear Bakry–Émery carré du champ operator
$\Gamma(f, g)(x) = \frac{1}{2 m(x)} \sum_{y \in V} w(x, y)(f(y) - f(x))(g(y) - g(x))$. -/
noncomputable def beGammaBilin (w : V → V → ℝ) (m : V → ℝ) (f g : V → ℝ) (x : V) : ℝ :=
  (1 / 2 : ℝ) * (m x)⁻¹ * ∑' y, w x y * (f y - f x) * (g y - g x)

lemma beGammaBilin_def (w : V → V → ℝ) (m : V → ℝ) (f g : V → ℝ) (x : V) :
    beGammaBilin w m f g x =
      (1 / 2 : ℝ) * (m x)⁻¹ * ∑' y, w x y * (f y - f x) * (g y - g x) := rfl

lemma beGammaBilin_symm (w : V → V → ℝ) (m : V → ℝ) (f g : V → ℝ) (x : V) :
    beGammaBilin w m f g x = beGammaBilin w m g f x := by
  rw [beGammaBilin_def, beGammaBilin_def]
  congr 1
  exact tsum_congr fun _ ↦ by ring

@[simp, grind =] lemma beGammaBilin_zero_left (w : V → V → ℝ) (m : V → ℝ) (g : V → ℝ) (x : V) :
    beGammaBilin w m 0 g x = 0 := by
  simp [beGammaBilin_def]

@[simp, grind =] lemma beGammaBilin_zero_right (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (x : V) :
    beGammaBilin w m f 0 x = 0 := by
  simp [beGammaBilin_def]

@[simp] lemma beGammaBilin_const_left (w : V → V → ℝ) (m : V → ℝ) (c : ℝ) (g : V → ℝ) (x : V) :
    beGammaBilin w m (fun _ ↦ c) g x = 0 := by
  simp [beGammaBilin_def]

@[simp] lemma beGammaBilin_const_right (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (c : ℝ) (x : V) :
    beGammaBilin w m f (fun _ ↦ c) x = 0 := by
  simp [beGammaBilin_def]

lemma beGammaBilin_add_const (w : V → V → ℝ) (m : V → ℝ) (f g : V → ℝ) (c₁ c₂ : ℝ) (x : V) :
    beGammaBilin w m (fun y ↦ f y + c₁) (fun y ↦ g y + c₂) x = beGammaBilin w m f g x := by
  simp [beGammaBilin_def]

/-- On a combinatorially locally finite support graph, `beGammaBilin` agrees with
`SimpleGraph.gammaBilin`. -/
theorem beGammaBilin_eq_gammaBilin {w : V → V → ℝ} (hw : IsGraphWeight w)
    [(supportGraph w hw).LocallyFinite] (m : V → ℝ) (f g : V → ℝ) (x : V) :
    beGammaBilin w m f g x = (supportGraph w hw).gammaBilin w m f g x := by
  rw [beGammaBilin_def, SimpleGraph.gammaBilin_def]
  congr 1
  refine tsum_eq_sum fun y hy ↦ ?_
  have hle : w x y ≤ 0 := not_lt.mp fun hlt ↦
    hy ((SimpleGraph.mem_neighborFinset _ x y).mpr ((supportGraph_adj w hw x y).mpr hlt))
  have h0 : w x y = 0 := le_antisymm hle (hw.nonneg x y)
  rw [h0, zero_mul, zero_mul]

/-- Leibniz identity $2 \Gamma(f, g) = \Delta(fg) - f \Delta g - g \Delta f$ whenever $f$, $g$, and
$f g$ lie in the formal domain of $w$. -/
theorem beGammaBilin_eq_leibniz {w : V → V → ℝ} (hw : IsGraphWeight w) (m : V → ℝ)
    {f g : V → ℝ} (hf : InFormalDomain w f) (hg : InFormalDomain w g)
    (hfg : InFormalDomain w (f * g)) (x : V) :
    beGammaBilin w m f g x =
      (1 / 2 : ℝ) * (measureLaplacian w m (f * g) x -
        f x * measureLaplacian w m g x - g x * measureLaplacian w m f x) := by
  have hs1 := summable_weight_mul_diff hw hfg x
  have hs2 := (summable_weight_mul_diff hw hg x).mul_left (f x)
  have hs3 := (summable_weight_mul_diff hw hf x).mul_left (g x)
  rw [beGammaBilin_def, measureLaplacian_def, measureLaplacian_def, measureLaplacian_def]
  have hsum :
      (∑' y, w x y * (f y - f x) * (g y - g x)) =
        (∑' y, w x y * ((f * g) y - (f * g) x)) -
        f x * (∑' y, w x y * (g y - g x)) - g x * (∑' y, w x y * (f y - f x)) := by
    rw [← tsum_mul_left (a := f x), ← tsum_mul_left (a := g x), ← hs1.tsum_sub hs2,
      ← (hs1.sub hs2).tsum_sub hs3]
    exact tsum_congr fun y ↦ by simp only [Pi.mul_apply]; ring
  rw [hsum]; ring

/-- The diagonal Bakry–Émery carré du champ operator $\Gamma f(x) = \Gamma(f, f)(x)$. -/
noncomputable def beGamma (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  beGammaBilin w m f f x

lemma beGamma_def (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (x : V) :
    beGamma w m f x = beGammaBilin w m f f x := rfl

lemma beGamma_eq_tsum (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (x : V) :
    beGamma w m f x = (1 / 2 : ℝ) * (m x)⁻¹ * ∑' y, w x y * (f y - f x) ^ 2 := by
  rw [beGamma_def, beGammaBilin_def]
  congr 1
  exact tsum_congr fun _ ↦ by ring

@[simp, grind =] lemma beGamma_zero (w : V → V → ℝ) (m : V → ℝ) (x : V) :
    beGamma w m 0 x = 0 := by
  simp [beGamma_def]

@[simp] lemma beGamma_const (w : V → V → ℝ) (m : V → ℝ) (c : ℝ) (x : V) :
    beGamma w m (fun _ ↦ c) x = 0 := by
  simp [beGamma_def]

lemma beGamma_add_const (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (c : ℝ) (x : V) :
    beGamma w m (fun y ↦ f y + c) x = beGamma w m f x :=
  beGammaBilin_add_const w m f f c c x

lemma beGamma_smul (w : V → V → ℝ) (m : V → ℝ) (c : ℝ) (f : V → ℝ) (x : V) :
    beGamma w m (c • f) x = c ^ 2 * beGamma w m f x := by
  have hts : (∑' y, w x y * ((c • f) y - (c • f) x) ^ 2) =
      ∑' y, c ^ 2 * (w x y * (f y - f x) ^ 2) :=
    tsum_congr fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [beGamma_eq_tsum, beGamma_eq_tsum, hts, tsum_mul_left]; ring

lemma beGamma_neg (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (x : V) :
    beGamma w m (-f) x = beGamma w m f x := by
  have h := beGamma_smul w m (-1) f x
  simpa using h

lemma beGamma_nonneg {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ} {x : V}
    (hm : 0 ≤ m x) (f : V → ℝ) : 0 ≤ beGamma w m f x := by
  rw [beGamma_eq_tsum]
  refine mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hm)) ?_
  exact tsum_nonneg fun y ↦ mul_nonneg (hw.nonneg x y) (sq_nonneg _)

/-- On a combinatorially locally finite support graph, `beGamma` agrees with
`SimpleGraph.gamma`. -/
theorem beGamma_eq_gamma {w : V → V → ℝ} (hw : IsGraphWeight w)
    [(supportGraph w hw).LocallyFinite] (m : V → ℝ) (f : V → ℝ) (x : V) :
    beGamma w m f x = (supportGraph w hw).gamma w m f x :=
  beGammaBilin_eq_gammaBilin hw m f f x

/-- Guard predicate asserting that the gradient series $\sum_y w(x, y) (f(y) - f(x))^2$ is
summable at every vertex $x \in V$, preventing `tsum` from defaulting to `0` on divergent series. -/
def HasFiniteGamma (w : V → V → ℝ) (f : V → ℝ) : Prop :=
  ∀ x, Summable (fun y ↦ w x y * (f y - f x) ^ 2)

lemma hasFiniteGamma_def (w : V → V → ℝ) (f : V → ℝ) :
    HasFiniteGamma w f = ∀ x, Summable (fun y ↦ w x y * (f y - f x) ^ 2) := rfl

@[simp, grind =] lemma hasFiniteGamma_iff (w : V → V → ℝ) (f : V → ℝ) :
    HasFiniteGamma w f ↔ ∀ x, Summable (fun y ↦ w x y * (f y - f x) ^ 2) := Iff.rfl

/-- Every uniformly bounded function on a locally summable weighted graph satisfies
`HasFiniteGamma`. -/
theorem HasFiniteGamma.of_bdd {w : V → V → ℝ} (hw : IsGraphWeight w) {f : V → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) : HasFiniteGamma w f := fun x ↦ by
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hw.nonneg x y) (sq_nonneg _))
    (fun y ↦ ?_) ((hw.summable x).mul_right ((2 * C) ^ 2))
  have hbd : (f y - f x) ^ 2 ≤ (2 * C) ^ 2 := by
    rw [← sq_abs (f y - f x)]
    have habs : |f y - f x| ≤ 2 * C :=
      (abs_sub _ _).trans (by linarith [hf y, hf x])
    exact sq_le_sq' (by linarith [abs_nonneg (f y - f x)]) habs
  exact mul_le_mul_of_nonneg_left hbd (hw.nonneg x y)

/-- On a combinatorially locally finite support graph, every function satisfies
`HasFiniteGamma`. -/
theorem HasFiniteGamma.of_locallyFinite {w : V → V → ℝ} (hw : IsGraphWeight w)
    [(supportGraph w hw).LocallyFinite] (f : V → ℝ) : HasFiniteGamma w f := fun x ↦ by
  refine summable_of_ne_finset_zero (s := (supportGraph w hw).neighborFinset x) fun y hy ↦ ?_
  have hle : w x y ≤ 0 := not_lt.mp fun hlt ↦
    hy ((SimpleGraph.mem_neighborFinset _ x y).mpr ((supportGraph_adj w hw x y).mpr hlt))
  rw [le_antisymm hle (hw.nonneg x y), zero_mul]

/-- Any function with finite $\Gamma$-energy has its square in the formal domain of `w`. -/
theorem HasFiniteGamma.sq_inFormalDomain {w : V → V → ℝ} (hw : IsGraphWeight w) {f : V → ℝ}
    (hf : HasFiniteGamma w f) : InFormalDomain w (fun y ↦ (f y) ^ 2) := fun x ↦ by
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hw.nonneg x y) (abs_nonneg _))
    (fun y ↦ ?_) (((hf x).mul_left 2).add ((hw.summable x).mul_left (2 * (f x) ^ 2)))
  have hsq : |f y ^ 2| ≤ 2 * (f y - f x) ^ 2 + 2 * (f x) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f y - 2 * f x)]
  calc w x y * |f y ^ 2|
      ≤ w x y * (2 * (f y - f x) ^ 2 + 2 * (f x) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (hw.nonneg x y)
    _ = 2 * (w x y * (f y - f x) ^ 2) + 2 * (f x) ^ 2 * w x y := by ring

/-- Any function with finite $\Gamma$-energy lies in the formal domain of `w`. -/
theorem HasFiniteGamma.inFormalDomain {w : V → V → ℝ} (hw : IsGraphWeight w) {f : V → ℝ}
    (hf : HasFiniteGamma w f) : InFormalDomain w f := fun x ↦ by
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hw.nonneg x y) (abs_nonneg _))
    (fun y ↦ ?_) (((hw.summable x).add (hf.sq_inFormalDomain hw x)).mul_left (1 / 2))
  have hlin : |f y| ≤ (1 / 2 : ℝ) * (1 + |(f y) ^ 2|) := by
    rw [abs_of_nonneg (sq_nonneg (f y)), ← sq_abs (f y)]
    nlinarith [sq_nonneg (|f y| - 1)]
  calc w x y * |f y|
      ≤ w x y * ((1 / 2 : ℝ) * (1 + |(f y) ^ 2|)) :=
        mul_le_mul_of_nonneg_left hlin (hw.nonneg x y)
    _ = (1 / 2 : ℝ) * (w x y + w x y * |(f y) ^ 2|) := by ring

/-- Leibniz identity $\Gamma f(x) = \frac{1}{2} \Delta(f^2)(x) - f(x) \Delta f(x)$ whenever $f$
has finite $\Gamma$-energy. -/
theorem HasFiniteGamma.beGamma_eq_leibniz {w : V → V → ℝ} (hw : IsGraphWeight w) (m : V → ℝ)
    {f : V → ℝ} (hf : HasFiniteGamma w f) (x : V) :
    beGamma w m f x =
      (1 / 2 : ℝ) * measureLaplacian w m (fun y ↦ (f y) ^ 2) x -
        f x * measureLaplacian w m f x := by
  have hf1 : InFormalDomain w f := hf.inFormalDomain hw
  have hf2 : InFormalDomain w (f * f) := fun z ↦
    (hf.sq_inFormalDomain hw z).congr fun y ↦ by simp only [Pi.mul_apply, sq]
  have hleib := beGammaBilin_eq_leibniz hw m hf1 hf1 hf2 x
  have heq : f * f = fun y ↦ (f y) ^ 2 := funext fun y ↦ by simp [Pi.mul_apply, sq]
  rw [beGamma_def, hleib, heq]
  ring

lemma HasFiniteGamma.add {w : V → V → ℝ} (hw : IsGraphWeight w) {f g : V → ℝ}
    (hf : HasFiniteGamma w f) (hg : HasFiniteGamma w g) : HasFiniteGamma w (f + g) := fun x ↦ by
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hw.nonneg x y) (sq_nonneg _))
    (fun y ↦ ?_) (((hf x).add (hg x)).mul_left 2)
  have hsq : ((f + g) y - (f + g) x) ^ 2 ≤ 2 * ((f y - f x) ^ 2 + (g y - g x) ^ 2) := by
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg ((f y - f x) - (g y - g x))]
  calc w x y * ((f + g) y - (f + g) x) ^ 2
      ≤ w x y * (2 * ((f y - f x) ^ 2 + (g y - g x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (hw.nonneg x y)
    _ = 2 * (w x y * (f y - f x) ^ 2 + w x y * (g y - g x) ^ 2) := by ring

lemma HasFiniteGamma.smul {w : V → V → ℝ} (c : ℝ) {f : V → ℝ}
    (hf : HasFiniteGamma w f) : HasFiniteGamma w (c • f) := fun x ↦
  ((hf x).mul_left (c ^ 2)).congr fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma HasFiniteGamma.summable_abs_bilin {w : V → V → ℝ} (hw : IsGraphWeight w) {f g : V → ℝ}
    (hf : HasFiniteGamma w f) (hg : HasFiniteGamma w g) (x : V) :
    Summable (fun y ↦ w x y * |f y - f x| * |g y - g x|) := by
  refine Summable.of_nonneg_of_le
    (fun y ↦ mul_nonneg (mul_nonneg (hw.nonneg x y) (abs_nonneg _)) (abs_nonneg _))
    (fun y ↦ ?_) (((hf x).add (hg x)).mul_left (1 / 2))
  have hcs : |f y - f x| * |g y - g x| ≤ (1 / 2 : ℝ) * ((f y - f x) ^ 2 + (g y - g x) ^ 2) := by
    rw [← sq_abs (f y - f x), ← sq_abs (g y - g x)]
    nlinarith [sq_nonneg (|f y - f x| - |g y - g x|)]
  calc w x y * |f y - f x| * |g y - g x|
      = w x y * (|f y - f x| * |g y - g x|) := by ring
    _ ≤ w x y * ((1 / 2 : ℝ) * ((f y - f x) ^ 2 + (g y - g x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (hw.nonneg x y)
    _ = (1 / 2 : ℝ) * (w x y * (f y - f x) ^ 2 + w x y * (g y - g x) ^ 2) := by ring

lemma HasFiniteGamma.summable_bilin {w : V → V → ℝ} (hw : IsGraphWeight w) {f g : V → ℝ}
    (hf : HasFiniteGamma w f) (hg : HasFiniteGamma w g) (x : V) :
    Summable (fun y ↦ w x y * (f y - f x) * (g y - g x)) :=
  Summable.of_abs ((hf.summable_abs_bilin hw hg x).congr fun y ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (hw.nonneg x y)])

lemma beGammaBilin_add_left {w : V → V → ℝ} (hw : IsGraphWeight w) (m : V → ℝ)
    {f₁ f₂ g : V → ℝ} (hf₁ : HasFiniteGamma w f₁) (hf₂ : HasFiniteGamma w f₂)
    (hg : HasFiniteGamma w g) (x : V) :
    beGammaBilin w m (f₁ + f₂) g x = beGammaBilin w m f₁ g x + beGammaBilin w m f₂ g x := by
  have hs1 := hf₁.summable_bilin hw hg x
  have hs2 := hf₂.summable_bilin hw hg x
  rw [beGammaBilin_def, beGammaBilin_def, beGammaBilin_def, ← mul_add, ← hs1.tsum_add hs2]
  congr 1
  exact tsum_congr fun _ ↦ by simp only [Pi.add_apply]; ring

lemma beGammaBilin_add_right {w : V → V → ℝ} (hw : IsGraphWeight w) (m : V → ℝ)
    {f g₁ g₂ : V → ℝ} (hf : HasFiniteGamma w f) (hg₁ : HasFiniteGamma w g₁)
    (hg₂ : HasFiniteGamma w g₂) (x : V) :
    beGammaBilin w m f (g₁ + g₂) x = beGammaBilin w m f g₁ x + beGammaBilin w m f g₂ x := by
  rw [beGammaBilin_symm, beGammaBilin_add_left hw m hg₁ hg₂ hf x,
    beGammaBilin_symm w m f g₁, beGammaBilin_symm w m f g₂]

lemma beGammaBilin_smul_left (w : V → V → ℝ) (m : V → ℝ) (c : ℝ) (f g : V → ℝ) (x : V) :
    beGammaBilin w m (c • f) g x = c * beGammaBilin w m f g x := by
  have hts : (∑' y, w x y * ((c • f) y - (c • f) x) * (g y - g x)) =
      ∑' y, c * (w x y * (f y - f x) * (g y - g x)) :=
    tsum_congr fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [beGammaBilin_def, beGammaBilin_def, hts, tsum_mul_left]; ring

lemma beGammaBilin_smul_right (w : V → V → ℝ) (m : V → ℝ) (c : ℝ) (f g : V → ℝ) (x : V) :
    beGammaBilin w m f (c • g) x = c * beGammaBilin w m f g x := by
  rw [beGammaBilin_symm, beGammaBilin_smul_left, beGammaBilin_symm]

/-- Cauchy–Schwarz inequality for `beGammaBilin`:
$\Gamma(f, g)(x)^2 \le \Gamma f(x) \Gamma g(x)$. -/
theorem beGammaBilin_sq_le {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ} {x : V}
    (hm : 0 ≤ m x) {f g : V → ℝ} (hf : HasFiniteGamma w f) (hg : HasFiniteGamma w g) :
    (beGammaBilin w m f g x) ^ 2 ≤ beGamma w m f x * beGamma w m g x := by
  have hquad : ∀ t : ℝ,
      0 ≤ beGamma w m f x + 2 * t * beGammaBilin w m f g x + t ^ 2 * beGamma w m g x := by
    intro t
    have hnn := beGamma_nonneg hw hm (f + t • g)
    have h1 : beGamma w m (f + t • g) x =
        beGamma w m f x + 2 * t * beGammaBilin w m f g x + t ^ 2 * beGamma w m g x := by
      rw [beGamma_def, beGammaBilin_add_left hw m hf (hg.smul t) (hf.add hw (hg.smul t)) x,
        beGammaBilin_add_right hw m hf hf (hg.smul t) x,
        beGammaBilin_add_right hw m (hg.smul t) hf (hg.smul t) x,
        beGammaBilin_smul_right, beGammaBilin_smul_left, beGammaBilin_smul_left,
        beGammaBilin_smul_right, beGammaBilin_symm w m g f x, ← beGamma_def, ← beGamma_def]
      ring
    linarith
  rcases (beGamma_nonneg hw hm g).eq_or_lt with hg0 | hgpos
  · rw [← hg0, mul_zero]
    by_contra! hne
    have hpos : beGammaBilin w m f g x ≠ 0 := fun h0 ↦ by simp [h0] at hne
    have ht := hquad (-(beGamma w m f x + 1) / (2 * beGammaBilin w m f g x))
    rw [← hg0, mul_zero, add_zero] at ht
    have hcancel : 2 * (-(beGamma w m f x + 1) / (2 * beGammaBilin w m f g x)) *
        beGammaBilin w m f g x = -(beGamma w m f x + 1) := by
      field_simp [hpos]
    linarith
  · have ht := hquad (-beGammaBilin w m f g x / beGamma w m g x)
    have hsimp : beGamma w m f x + 2 * (-beGammaBilin w m f g x / beGamma w m g x) *
        beGammaBilin w m f g x + (-beGammaBilin w m f g x / beGamma w m g x) ^ 2 * beGamma w m g x =
        beGamma w m f x - (beGammaBilin w m f g x) ^ 2 / beGamma w m g x := by
      field_simp [hgpos.ne']
      ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hgpos] at ht
    linarith

/-- Guarded uniform gradient bound $\Gamma f \le C$ combining summability of the defining series
with the pointwise bound $\Gamma f(x) \le C$. -/
def HasGammaLe (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (C : ℝ) : Prop :=
  HasFiniteGamma w f ∧ ∀ x, beGamma w m f x ≤ C

lemma hasGammaLe_def (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (C : ℝ) :
    HasGammaLe w m f C = (HasFiniteGamma w f ∧ ∀ x, beGamma w m f x ≤ C) := rfl

@[simp, grind =] lemma hasGammaLe_iff (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (C : ℝ) :
    HasGammaLe w m f C ↔ HasFiniteGamma w f ∧ ∀ x, beGamma w m f x ≤ C := Iff.rfl

lemma hasGammaLe_zero (w : V → V → ℝ) (m : V → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    HasGammaLe w m 0 C :=
  ⟨fun _ ↦ by simp [summable_zero], fun x ↦ by simp [hC]⟩

lemma HasGammaLe.mono {w : V → V → ℝ} {m : V → ℝ} {f : V → ℝ} {C₁ C₂ : ℝ}
    (hf : HasGammaLe w m f C₁) (hC : C₁ ≤ C₂) : HasGammaLe w m f C₂ :=
  ⟨hf.1, fun x ↦ (hf.2 x).trans hC⟩

lemma HasGammaLe.smul_inv {w : V → V → ℝ} {m : V → ℝ} {f : V → ℝ} {C : ℝ}
    (hf : HasGammaLe w m f C) (A : ℝ) :
    HasGammaLe w m (fun x ↦ f x / A) (C / A ^ 2) := by
  have heq : (fun x ↦ f x / A) = A⁻¹ • f := funext fun x ↦ by
    simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  refine ⟨heq ▸ hf.1.smul A⁻¹, fun x ↦ ?_⟩
  rw [heq, beGamma_smul, inv_pow, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (hf.2 x) (sq_nonneg A)

/-- Two-sided truncation `x ↦ max (-M) (min M (f x))` preserves `HasGammaLe w m · C`. -/
theorem HasGammaLe.truncate {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : ∀ x, 0 ≤ m x) {f : V → ℝ} {C : ℝ} (hf : HasGammaLe w m f C) (M : ℝ) :
    HasGammaLe w m (fun x ↦ max (-M) (min M (f x))) C := by
  let g : V → ℝ := fun x ↦ max (-M) (min M (f x))
  have hlip : ∀ x y, |g y - g x| ≤ |f y - f x| := fun x y ↦ by
    have h1 : |min M (f y) - min M (f x)| ≤ |f y - f x| := by
      rcases le_total M (f y) with hmy | hmy <;> rcases le_total M (f x) with hmx | hmx
      · rw [min_eq_left hmy, min_eq_left hmx, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hmy, min_eq_right hmx, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hmy, min_eq_left hmx, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right hmy, min_eq_right hmx]
    have h2 : |max (-M) (min M (f y)) - max (-M) (min M (f x))| ≤
        |min M (f y) - min M (f x)| := by
      rcases le_total (-M) (min M (f y)) with hmy | hmy <;>
        rcases le_total (-M) (min M (f x)) with hmx | hmx
      · rw [max_eq_right hmy, max_eq_right hmx]
      · rw [max_eq_right hmy, max_eq_left hmx, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left hmy, max_eq_right hmx, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left hmy, max_eq_left hmx, sub_self, abs_zero]; exact abs_nonneg _
    exact h2.trans h1
  have hsq : ∀ x y, (g y - g x) ^ 2 ≤ (f y - f x) ^ 2 := fun x y ↦ by
    rw [← sq_abs (g y - g x), ← sq_abs (f y - f x)]
    exact sq_le_sq' (by linarith [abs_nonneg (g y - g x), hlip x y]) (hlip x y)
  have hfin : HasFiniteGamma w g := fun x ↦
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hw.nonneg x y) (sq_nonneg _))
      (fun y ↦ mul_le_mul_of_nonneg_left (hsq x y) (hw.nonneg x y)) (hf.1 x)
  refine ⟨hfin, fun x ↦ le_trans ?_ (hf.2 x)⟩
  rw [beGamma_eq_tsum, beGamma_eq_tsum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (inv_nonneg.mpr (hm x)))
  exact (hfin x).tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left (hsq x y) (hw.nonneg x y))
    (hf.1 x)

/-- The bilinear iterated Bakry–Émery operator
$\Gamma_2(f, g) = \frac{1}{2} (\Delta \Gamma(f, g) - \Gamma(f, \Delta g) - \Gamma(g, \Delta f))$. -/
noncomputable def beGamma2Bilin (w : V → V → ℝ) (m : V → ℝ) (f g : V → ℝ) (x : V) : ℝ :=
  (1 / 2 : ℝ) * (measureLaplacian w m (beGammaBilin w m f g) x -
    beGammaBilin w m f (measureLaplacian w m g) x -
    beGammaBilin w m g (measureLaplacian w m f) x)

lemma beGamma2Bilin_def (w : V → V → ℝ) (m : V → ℝ) (f g : V → ℝ) (x : V) :
    beGamma2Bilin w m f g x =
      (1 / 2 : ℝ) * (measureLaplacian w m (beGammaBilin w m f g) x -
        beGammaBilin w m f (measureLaplacian w m g) x -
        beGammaBilin w m g (measureLaplacian w m f) x) := rfl

/-- The diagonal iterated Bakry–Émery operator
$\Gamma_2 f = \frac{1}{2} \Delta \Gamma f - \Gamma(f, \Delta f)$. -/
noncomputable def beGamma2 (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  (1 / 2 : ℝ) * measureLaplacian w m (beGamma w m f) x -
    beGammaBilin w m f (measureLaplacian w m f) x

lemma beGamma2_def (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (x : V) :
    beGamma2 w m f x =
      (1 / 2 : ℝ) * measureLaplacian w m (beGamma w m f) x -
        beGammaBilin w m f (measureLaplacian w m f) x := rfl

/-- Diagonal $\Gamma_2 f$ agrees with the diagonal evaluation $\Gamma_2(f, f)$ of the bilinear
iterated Bakry–Émery operator. -/
theorem beGamma2_eq_beGamma2Bilin (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (x : V) :
    beGamma2 w m f x = beGamma2Bilin w m f f x := by
  rw [beGamma2_def, beGamma2Bilin_def]
  have heq : beGammaBilin w m f f = beGamma w m f := rfl
  rw [heq]; ring

/-- On a combinatorially locally finite support graph, `beGamma2` agrees with
`SimpleGraph.gamma2`. -/
theorem beGamma2_eq_gamma2 {w : V → V → ℝ} (hw : IsGraphWeight w)
    [(supportGraph w hw).LocallyFinite] (m : V → ℝ) (f : V → ℝ) (x : V) :
    beGamma2 w m f x = (supportGraph w hw).gamma2 w m f x := by
  have hΓ : beGamma w m f = (supportGraph w hw).gamma w m f :=
    funext (beGamma_eq_gamma hw m f)
  have hΔ : measureLaplacian w m f = (supportGraph w hw).weightedLaplacian w m f :=
    funext (measureLaplacian_eq_weightedLaplacian hw m f)
  rw [beGamma2_def, SimpleGraph.gamma2_def, hΓ, hΔ, measureLaplacian_eq_weightedLaplacian hw,
    beGammaBilin_eq_gammaBilin hw]

@[simp] lemma beGamma2_const (w : V → V → ℝ) (m : V → ℝ) (c : ℝ) (x : V) :
    beGamma2 w m (fun _ ↦ c) x = 0 := by
  rw [beGamma2_def]
  have hΓ : beGamma w m (fun _ ↦ c) = 0 := funext (beGamma_const w m c)
  rw [hΓ, measureLaplacian_zero, beGammaBilin_const_left]; ring

lemma beGamma2_add_const (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) (c : ℝ) (x : V) :
    beGamma2 w m (fun y ↦ f y + c) x = beGamma2 w m f x := by
  have hΓ : beGamma w m (fun y ↦ f y + c) = beGamma w m f :=
    funext fun y ↦ beGamma_add_const w m f c y
  have hΔ : measureLaplacian w m (fun y ↦ f y + c) = measureLaplacian w m f :=
    funext fun y ↦ measureLaplacian_add_const w m f c y
  rw [beGamma2_def, beGamma2_def, hΓ, hΔ]
  have hB := beGammaBilin_add_const w m f (measureLaplacian w m f) c 0 x
  simpa using hB

end Operators

/-! ### Curvature Domain and Bakry–Émery Curvature Dimension Conditions -/

section CurvatureDimension

variable {V : Type*}

/-- Convergence domain for $\Gamma_2 f$: all defining series for $\Delta f$, $\Gamma f$,
$\Delta \Gamma f$, and $\Gamma(f, \Delta f)$ converge absolutely at every vertex. -/
def InCurvatureDomain (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) : Prop :=
  InFormalDomain w f ∧
  HasFiniteGamma w f ∧
  InFormalDomain w (beGamma w m f) ∧
  ∀ x, Summable (fun y ↦
    w x y * |f y - f x| * |measureLaplacian w m f y - measureLaplacian w m f x|)

lemma inCurvatureDomain_def (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) :
    InCurvatureDomain w m f =
      (InFormalDomain w f ∧ HasFiniteGamma w f ∧ InFormalDomain w (beGamma w m f) ∧
        ∀ x, Summable (fun y ↦
          w x y * |f y - f x| * |measureLaplacian w m f y - measureLaplacian w m f x|)) := rfl

@[simp, grind =] lemma inCurvatureDomain_iff (w : V → V → ℝ) (m : V → ℝ) (f : V → ℝ) :
    InCurvatureDomain w m f ↔
      InFormalDomain w f ∧ HasFiniteGamma w f ∧ InFormalDomain w (beGamma w m f) ∧
        ∀ x, Summable (fun y ↦
          w x y * |f y - f x| * |measureLaplacian w m f y - measureLaplacian w m f x|) :=
  Iff.rfl

/-- On a combinatorially locally finite support graph, every function lies in `InCurvatureDomain`.
-/
theorem inCurvatureDomain_of_locallyFinite {w : V → V → ℝ} (hw : IsGraphWeight w)
    [(supportGraph w hw).LocallyFinite] (m : V → ℝ) (f : V → ℝ) :
    InCurvatureDomain w m f := by
  have hlf : ∀ x : V, {y | w x y ≠ 0}.Finite := fun x ↦
    ((supportGraph w hw).neighborFinset x).finite_toSet.subset fun y hy ↦ by
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, supportGraph_adj]
      exact lt_of_le_of_ne (hw.nonneg x y) hy.symm
  refine ⟨inFormalDomain_of_locallyFinite hlf f, HasFiniteGamma.of_locallyFinite hw f,
    inFormalDomain_of_locallyFinite hlf _, fun x ↦ ?_⟩
  refine summable_of_ne_finset_zero (s := (supportGraph w hw).neighborFinset x) fun y hy ↦ ?_
  have hle : w x y ≤ 0 := not_lt.mp fun hlt ↦
    hy ((SimpleGraph.mem_neighborFinset _ x y).mpr ((supportGraph_adj w hw x y).mpr hlt))
  rw [le_antisymm hle (hw.nonneg x y), zero_mul, zero_mul]

/-- Any function `f` such that `f`, `Δ f`, and `Γ f` are uniformly bounded lies in
`InCurvatureDomain w m`. -/
theorem inCurvatureDomain_of_bdd {w : V → V → ℝ} (hw : IsGraphWeight w) (m : V → ℝ)
    {f : V → ℝ} {Cf CΔ CΓ : ℝ}
    (hf : ∀ x, |f x| ≤ Cf) (hΔ : ∀ x, |measureLaplacian w m f x| ≤ CΔ)
    (hΓ : ∀ x, |beGamma w m f x| ≤ CΓ) :
    InCurvatureDomain w m f := by
  refine ⟨inFormalDomain_of_bdd hw hf, HasFiniteGamma.of_bdd hw hf,
    inFormalDomain_of_bdd hw hΓ, fun x ↦ ?_⟩
  refine Summable.of_nonneg_of_le
    (fun y ↦ mul_nonneg (mul_nonneg (hw.nonneg x y) (abs_nonneg _)) (abs_nonneg _))
    (fun y ↦ ?_) ((hw.summable x).mul_right ((2 * Cf) * (2 * CΔ)))
  have h1 : |f y - f x| ≤ 2 * Cf := (abs_sub _ _).trans (by linarith [hf y, hf x])
  have h2 : |measureLaplacian w m f y - measureLaplacian w m f x| ≤ 2 * CΔ :=
    (abs_sub _ _).trans (by linarith [hΔ y, hΔ x])
  calc w x y * |f y - f x| * |measureLaplacian w m f y - measureLaplacian w m f x|
      ≤ w x y * (2 * Cf) * (2 * CΔ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (hw.nonneg x y)) h2 (abs_nonneg _)
          (mul_nonneg (hw.nonneg x y) (by linarith [abs_nonneg (f y - f x), h1]))
    _ = w x y * (2 * Cf * (2 * CΔ)) := by ring

/-- When `m` is non-degenerate, every finitely supported function `φ : V →₀ ℝ` has bounded `φ`,
bounded `Δ φ`, and bounded `Γ φ`, hence lies in `InCurvatureDomain w m`. -/
theorem inCurvatureDomain_finsupp {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (φ : V →₀ ℝ) :
    InCurvatureDomain w m φ := by
  classical
  obtain ⟨c, hc, hcm⟩ := hm.exists_pos_le
  let Cf : ℝ := ∑ z ∈ φ.support, |φ z|
  have hCf : ∀ x, |φ x| ≤ Cf := fun x ↦ by
    by_cases hx : x ∈ φ.support
    · exact Finset.single_le_sum (fun z _ ↦ abs_nonneg (φ z)) hx
    · rw [Finsupp.notMem_support_iff.mp hx, abs_zero]
      exact Finset.sum_nonneg fun z _ ↦ abs_nonneg (φ z)
  let BΔ_out : ℝ := c⁻¹ * ∑ z ∈ φ.support, weightedDegree w z * |φ z|
  let BΔ : ℝ := BΔ_out + ∑ x ∈ φ.support, |measureLaplacian w m φ x|
  have hΔ : ∀ x, |measureLaplacian w m φ x| ≤ BΔ := fun x ↦ by
    by_cases hx : x ∈ φ.support
    · exact le_trans
        (Finset.single_le_sum (f := fun z ↦ |measureLaplacian w m φ z|)
          (fun z _ ↦ abs_nonneg _) hx)
        (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hc.le)
          (Finset.sum_nonneg fun z _ ↦ mul_nonneg (weightedDegree_nonneg hw z) (abs_nonneg _))))
    · have hφx : φ x = 0 := Finsupp.notMem_support_iff.mp hx
      have hts : (∑' y, w x y * (φ y - φ x)) = ∑ y ∈ φ.support, w x y * φ y := by
        rw [tsum_eq_sum (s := φ.support)]
        · exact Finset.sum_congr rfl fun y _ ↦ by rw [hφx, sub_zero]
        · intro y hy
          rw [Finsupp.notMem_support_iff.mp hy, hφx, sub_self, mul_zero]
      have hmx : (m x)⁻¹ ≤ c⁻¹ := inv_anti₀ hc (hcm x)
      have habs : |measureLaplacian w m φ x| ≤ BΔ_out := by
        rw [measureLaplacian_def, hts, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hm.pos x).le)]
        refine mul_le_mul hmx ?_ (abs_nonneg _) (inv_nonneg.mpr hc.le)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hw.nonneg x y), hw.symm x y, weightedDegree_def]
        exact mul_le_mul_of_nonneg_right
          ((hw.summable y).le_tsum x fun z _ ↦ hw.nonneg y z) (abs_nonneg _)
      exact habs.trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun z _ ↦ abs_nonneg _))
  let BΓ_out : ℝ := (1 / 2 : ℝ) * c⁻¹ * ∑ z ∈ φ.support, weightedDegree w z * (φ z) ^ 2
  let BΓ : ℝ := BΓ_out + ∑ x ∈ φ.support, |beGamma w m φ x|
  have hΓ : ∀ x, |beGamma w m φ x| ≤ BΓ := fun x ↦ by
    by_cases hx : x ∈ φ.support
    · exact le_trans
        (Finset.single_le_sum (f := fun z ↦ |beGamma w m φ z|)
          (fun z _ ↦ abs_nonneg _) hx)
        (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hc.le))
          (Finset.sum_nonneg fun z _ ↦ mul_nonneg (weightedDegree_nonneg hw z) (sq_nonneg _))))
    · have hφx : φ x = 0 := Finsupp.notMem_support_iff.mp hx
      have hts : (∑' y, w x y * (φ y - φ x) ^ 2) = ∑ y ∈ φ.support, w x y * (φ y) ^ 2 := by
        rw [tsum_eq_sum (s := φ.support)]
        · exact Finset.sum_congr rfl fun y _ ↦ by rw [hφx, sub_zero]
        · intro y hy
          rw [Finsupp.notMem_support_iff.mp hy, hφx, sub_self, sq, mul_zero, mul_zero]
      have hmx : (m x)⁻¹ ≤ c⁻¹ := inv_anti₀ hc (hcm x)
      have habs : |beGamma w m φ x| ≤ BΓ_out := by
        rw [abs_of_nonneg (beGamma_nonneg hw (hm.pos x).le φ), beGamma_eq_tsum, hts]
        refine mul_le_mul (mul_le_mul_of_nonneg_left hmx (by norm_num))
          (Finset.sum_le_sum fun y _ ↦ ?_)
          (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hw.nonneg x y) (sq_nonneg _))
          (mul_nonneg (by norm_num) (inv_nonneg.mpr hc.le))
        rw [hw.symm x y, weightedDegree_def]
        exact mul_le_mul_of_nonneg_right
          ((hw.summable y).le_tsum x fun z _ ↦ hw.nonneg y z) (sq_nonneg _)
      exact habs.trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun z _ ↦ abs_nonneg _))
  exact inCurvatureDomain_of_bdd hw m hCf hΔ hΓ

/-- The Bakry–Émery curvature-dimension condition $CD(K, n)$ for finite $n \in (0, \infty)$:
$\Gamma_2(f) \ge \frac{1}{n} (\Delta f)^2 + K \Gamma f$ for every $f$ in the curvature domain. -/
def SatisfiesCD (w : V → V → ℝ) (m : V → ℝ) (K n : ℝ) : Prop :=
  ∀ f : V → ℝ, InCurvatureDomain w m f →
    ∀ x, (1 / n) * (measureLaplacian w m f x) ^ 2 + K * beGamma w m f x ≤ beGamma2 w m f x

lemma satisfiesCD_def (w : V → V → ℝ) (m : V → ℝ) (K n : ℝ) :
    SatisfiesCD w m K n =
      (∀ f : V → ℝ, InCurvatureDomain w m f →
        ∀ x, (1 / n) * (measureLaplacian w m f x) ^ 2 + K * beGamma w m f x ≤ beGamma2 w m f x) :=
  rfl

@[simp, grind =] lemma satisfiesCD_iff (w : V → V → ℝ) (m : V → ℝ) (K n : ℝ) :
    SatisfiesCD w m K n ↔
      ∀ f : V → ℝ, InCurvatureDomain w m f →
        ∀ x, (1 / n) * (measureLaplacian w m f x) ^ 2 + K * beGamma w m f x ≤ beGamma2 w m f x :=
  Iff.rfl

/-- The infinite-dimensional Bakry–Émery condition $CD(K, \infty)$:
$\Gamma_2(f) \ge K \Gamma f$ for every $f$ in the curvature domain. -/
def SatisfiesCDInfty (w : V → V → ℝ) (m : V → ℝ) (K : ℝ) : Prop :=
  ∀ f : V → ℝ, InCurvatureDomain w m f → ∀ x, K * beGamma w m f x ≤ beGamma2 w m f x

lemma satisfiesCDInfty_def (w : V → V → ℝ) (m : V → ℝ) (K : ℝ) :
    SatisfiesCDInfty w m K =
      (∀ f : V → ℝ, InCurvatureDomain w m f → ∀ x, K * beGamma w m f x ≤ beGamma2 w m f x) := rfl

@[simp, grind =] lemma satisfiesCDInfty_iff (w : V → V → ℝ) (m : V → ℝ) (K : ℝ) :
    SatisfiesCDInfty w m K ↔
      ∀ f : V → ℝ, InCurvatureDomain w m f → ∀ x, K * beGamma w m f x ≤ beGamma2 w m f x :=
  Iff.rfl

/-- Unified Bakry–Émery curvature-dimension condition $CD(K, n)$ for $n \in (0, \infty]$. -/
def SatisfiesCDExt (w : V → V → ℝ) (m : V → ℝ) (K : ℝ) (n : WithTop ℝ) : Prop :=
  match n with
  | ⊤ => SatisfiesCDInfty w m K
  | (n' : ℝ) => SatisfiesCD w m K n'

lemma satisfiesCDExt_def (w : V → V → ℝ) (m : V → ℝ) (K : ℝ) (n : WithTop ℝ) :
    SatisfiesCDExt w m K n =
      (match n with | ⊤ => SatisfiesCDInfty w m K | (n' : ℝ) => SatisfiesCD w m K n') := rfl

@[simp, grind =] lemma satisfiesCDExt_top (w : V → V → ℝ) (m : V → ℝ) (K : ℝ) :
    SatisfiesCDExt w m K ⊤ ↔ SatisfiesCDInfty w m K := Iff.rfl

@[simp, grind =] lemma satisfiesCDExt_coe (w : V → V → ℝ) (m : V → ℝ) (K n : ℝ) :
    SatisfiesCDExt w m K (n : WithTop ℝ) ↔ SatisfiesCD w m K n := Iff.rfl

/-- Any graph satisfying $CD(K, n)$ with $0 < n$ also satisfies $CD(K, \infty)$. -/
theorem SatisfiesCD.satisfiesCDInfty {w : V → V → ℝ} {m : V → ℝ} {K n : ℝ} (hn : 0 < n)
    (hCD : SatisfiesCD w m K n) : SatisfiesCDInfty w m K := by
  intro f hf x
  have hnn : 0 ≤ (1 / n) * (measureLaplacian w m f x) ^ 2 :=
    mul_nonneg (div_nonneg zero_le_one hn.le) (sq_nonneg _)
  linarith [hCD f hf x]

/-- Monotonicity of $CD(K, n)$ in the curvature parameter `K`: $K_1 \le K_2$ implies
`CD(K_2, n) → CD(K_1, n)` when `m ≥ 0`. -/
theorem SatisfiesCD.mono_K {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ} (hm : ∀ x, 0 ≤ m x)
    {K₁ K₂ n : ℝ} (hK : K₁ ≤ K₂) (hCD : SatisfiesCD w m K₂ n) : SatisfiesCD w m K₁ n := by
  intro f hf x
  have hγ : 0 ≤ beGamma w m f x := beGamma_nonneg hw (hm x) f
  have hmul : K₁ * beGamma w m f x ≤ K₂ * beGamma w m f x :=
    mul_le_mul_of_nonneg_right hK hγ
  linarith [hCD f hf x]

/-- Equivalence between `Papers.arxiv_2405_11174.SatisfiesCD` and `SimpleGraph.SatisfiesCD`
on combinatorially locally finite support graphs. -/
theorem satisfiesCD_iff_simpleGraph_satisfiesCD {w : V → V → ℝ} (hw : IsGraphWeight w)
    [(supportGraph w hw).LocallyFinite] (m : V → ℝ) (K n : ℝ) :
    SatisfiesCD w m K n ↔ (supportGraph w hw).SatisfiesCD w m n K := by
  constructor
  · intro h x f
    have hf := h f (inCurvatureDomain_of_locallyFinite hw m f) x
    rwa [measureLaplacian_eq_weightedLaplacian hw, beGamma_eq_gamma hw, beGamma2_eq_gamma2 hw] at hf
  · intro h f _ x
    have hf := h x f
    rwa [← measureLaplacian_eq_weightedLaplacian hw, ← beGamma_eq_gamma hw, ← beGamma2_eq_gamma2 hw]
      at hf

/-- Equivalence between `Papers.arxiv_2405_11174.SatisfiesCDInfty` and
`SimpleGraph.SatisfiesCDInfty` on combinatorially locally finite support graphs. -/
theorem satisfiesCDInfty_iff_simpleGraph_satisfiesCDInfty {w : V → V → ℝ} (hw : IsGraphWeight w)
    [(supportGraph w hw).LocallyFinite] (m : V → ℝ) (K : ℝ) :
    SatisfiesCDInfty w m K ↔ (supportGraph w hw).SatisfiesCDInfty w m K := by
  constructor
  · intro h x f
    have hf := h f (inCurvatureDomain_of_locallyFinite hw m f) x
    rwa [beGamma_eq_gamma hw, beGamma2_eq_gamma2 hw] at hf
  · intro h f _ x
    have hf := h x f
    rwa [← beGamma_eq_gamma hw, ← beGamma2_eq_gamma2 hw] at hf

end CurvatureDimension

/-! ### Distances, Diameters, and Normalized Vertex Degrees -/

section DistancesAndDegrees

variable {V : Type*}

/-- Combinatorial graph distance `d(x, y)` on the support graph of `w`. -/
noncomputable def combDist {w : V → V → ℝ} (hw : IsGraphWeight w) (x y : V) : ℝ :=
  ((supportGraph w hw).dist x y : ℝ)

lemma combDist_def {w : V → V → ℝ} (hw : IsGraphWeight w) (x y : V) :
    combDist hw x y = ((supportGraph w hw).dist x y : ℝ) := rfl

lemma combDist_nonneg {w : V → V → ℝ} (hw : IsGraphWeight w) (x y : V) :
    0 ≤ combDist hw x y := by
  simp [combDist_def]

@[simp, grind =] lemma combDist_self {w : V → V → ℝ} (hw : IsGraphWeight w) (x : V) :
    combDist hw x x = 0 := by
  simp [combDist_def]

lemma combDist_symm {w : V → V → ℝ} (hw : IsGraphWeight w) (x y : V) :
    combDist hw x y = combDist hw y x := by
  simp [combDist_def, SimpleGraph.dist_comm]

lemma combDist_triangle {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) (x y z : V) :
    combDist hw x z ≤ combDist hw x y + combDist hw y z := by
  simp only [combDist_def]
  exact mod_cast hconn.dist_triangle (u := x) (v := y) (w := z)

/-- Extended combinatorial diameter $\mathrm{diam}_d(G) \in [0, \infty]$ of a weighted graph. -/
noncomputable def combEDiam {w : V → V → ℝ} (hw : IsGraphWeight w) : ℝ≥0∞ :=
  ⨆ x : V, ⨆ y : V, ENNReal.ofReal (combDist hw x y)

lemma combEDiam_def {w : V → V → ℝ} (hw : IsGraphWeight w) :
    combEDiam hw = ⨆ x : V, ⨆ y : V, ENNReal.ofReal (combDist hw x y) := rfl

/-- Extended combinatorial diameter `combEDiam hw ≤ ENNReal.ofReal R` holds if and only if
every pairwise combinatorial distance is at most `R` (for `0 ≤ R`). -/
theorem combEDiam_le_ofReal_iff {w : V → V → ℝ} (hw : IsGraphWeight w) {R : ℝ} (hR : 0 ≤ R) :
    combEDiam hw ≤ ENNReal.ofReal R ↔ ∀ x y : V, combDist hw x y ≤ R := by
  simp only [combEDiam_def, iSup_le_iff]
  exact forall₂_congr fun x y ↦ ENNReal.ofReal_le_ofReal_iff hR

/-- Real-valued combinatorial diameter `combDiam hw = ((supportGraph w hw).diam : ℝ)`. -/
noncomputable def combDiam {w : V → V → ℝ} (hw : IsGraphWeight w) : ℝ :=
  ((supportGraph w hw).diam : ℝ)

lemma combDiam_def {w : V → V → ℝ} (hw : IsGraphWeight w) :
    combDiam hw = ((supportGraph w hw).diam : ℝ) := rfl

/-- When `(supportGraph w hw).ediam ≠ ⊤`, every combinatorial distance `combDist hw x y` is
bounded above by `combDiam hw`. -/
theorem combDist_le_combDiam {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hfin : (supportGraph w hw).ediam ≠ ⊤) (x y : V) :
    combDist hw x y ≤ combDiam hw := by
  rw [combDist_def, combDiam_def]
  exact mod_cast (supportGraph w hw).dist_le_diam hfin

/-- On a connected graph with `(supportGraph w hw).ediam ≠ ⊤`, `combEDiam hw` equals
`ENNReal.ofReal (combDiam hw)`. -/
theorem combEDiam_eq_ofReal_combDiam {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) (hfin : (supportGraph w hw).ediam ≠ ⊤) :
    combEDiam hw = ENNReal.ofReal (combDiam hw) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := (supportGraph w hw).exists_edist_eq_ediam_of_ne_top hfin
  have hdiam_uv : (supportGraph w hw).dist u v = (supportGraph w hw).diam := by
    rw [SimpleGraph.dist, SimpleGraph.diam, huv]
  refine le_antisymm ((combEDiam_le_ofReal_iff hw (by simp [combDiam_def])).mpr fun x y ↦
    combDist_le_combDiam hw hfin x y) ?_
  have h1 : ENNReal.ofReal (combDist hw u v) ≤ combEDiam hw :=
    le_iSup_of_le u (le_iSup (fun b ↦ ENNReal.ofReal (combDist hw u b)) v)
  rwa [combDist_def, hdiam_uv, ← combDiam_def] at h1

/-- Resistance distance $\rho(x, y) = \sup \{ |f(y) - f(x)| : \Gamma f \le 1 \text{ everywhere} \}$.
-/
noncomputable def resistanceDist (w : V → V → ℝ) (m : V → ℝ) (x y : V) : ℝ :=
  sSup {r : ℝ | ∃ f : V → ℝ, HasGammaLe w m f 1 ∧ r = |f y - f x|}

lemma resistanceDist_def (w : V → V → ℝ) (m : V → ℝ) (x y : V) :
    resistanceDist w m x y =
      sSup {r : ℝ | ∃ f : V → ℝ, HasGammaLe w m f 1 ∧ r = |f y - f x|} := rfl

/-- The candidate set defining `resistanceDist w m x y` is nonempty (containing `0` from `f = 0`).
-/
theorem nonempty_resistanceDistSet (w : V → V → ℝ) (m : V → ℝ) (x y : V) :
    {r : ℝ | ∃ f : V → ℝ, HasGammaLe w m f 1 ∧ r = |f y - f x|}.Nonempty :=
  ⟨0, 0, hasGammaLe_zero w m zero_le_one, by simp⟩

private theorem abs_sub_le_walk_bound {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : ∀ x, 0 < m x) {f : V → ℝ} (hf : HasGammaLe w m f 1) :
    ∀ {u v : V} (p : (supportGraph w hw).Walk u v),
      |f v - f u| ≤ SimpleGraph.Walk.weight (fun a b ↦ Real.sqrt (2 * m a / w a b)) p := by
  intro u v p
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hwa : 0 < w a b := (supportGraph_adj w hw a b).mp hab
    have hterm : w a b * (f b - f a) ^ 2 ≤ ∑' z, w a z * (f z - f a) ^ 2 :=
      (hf.1 a).le_tsum b fun z _ ↦ mul_nonneg (hw.nonneg a z) (sq_nonneg _)
    have hts : ∑' z, w a z * (f z - f a) ^ 2 = 2 * m a * beGamma w m f a := by
      rw [beGamma_eq_tsum]
      have hma : m a ≠ 0 := (hm a).ne'
      field_simp [hma]
    have hgam : (f b - f a) ^ 2 ≤ 2 * m a / w a b := by
      rw [le_div_iff₀ hwa, mul_comm _ (w a b)]
      calc w a b * (f b - f a) ^ 2 ≤ 2 * m a * beGamma w m f a := hts ▸ hterm
        _ ≤ 2 * m a * 1 := mul_le_mul_of_nonneg_left (hf.2 a) (mul_nonneg two_pos.le (hm a).le)
        _ = 2 * m a := mul_one _
    have hadj : |f b - f a| ≤ Real.sqrt (2 * m a / w a b) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hgam
    rw [SimpleGraph.Walk.weight_cons]
    calc |f c - f a| = |(f c - f b) + (f b - f a)| := by ring_nf
      _ ≤ |f c - f b| + |f b - f a| := abs_add_le _ _
      _ ≤ SimpleGraph.Walk.weight (fun x y ↦ Real.sqrt (2 * m x / w x y)) q +
            Real.sqrt (2 * m a / w a b) := add_le_add ih hadj
      _ = Real.sqrt (2 * m a / w a b) +
            SimpleGraph.Walk.weight (fun x y ↦ Real.sqrt (2 * m x / w x y)) q := add_comm _ _

/-- The candidate set defining `resistanceDist w m x y` is bounded above whenever the support graph
is connected and `m > 0`. -/
theorem bddAbove_resistanceDistSet {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) {m : V → ℝ} (hm : ∀ x, 0 < m x) (x y : V) :
    BddAbove {r : ℝ | ∃ f : V → ℝ, HasGammaLe w m f 1 ∧ r = |f y - f x|} := by
  obtain ⟨p⟩ := hconn x y
  refine ⟨SimpleGraph.Walk.weight (fun a b ↦ Real.sqrt (2 * m a / w a b)) p, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  exact abs_sub_le_walk_bound hw hm hf p

/-- Gradient-Lipschitz estimate: if `Γ f ≤ 1` (`HasGammaLe w m f 1`), then
`|f y - f x| ≤ resistanceDist w m x y`. -/
theorem abs_sub_le_resistanceDist {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) {m : V → ℝ} (hm : ∀ x, 0 < m x) {f : V → ℝ}
    (hf : HasGammaLe w m f 1) (x y : V) :
    |f y - f x| ≤ resistanceDist w m x y :=
  le_csSup (bddAbove_resistanceDistSet hw hconn hm x y) ⟨f, hf, rfl⟩

/-- Nonnegativity of `resistanceDist w m x y`. -/
theorem resistanceDist_nonneg (w : V → V → ℝ) (m : V → ℝ) (x y : V) :
    0 ≤ resistanceDist w m x y :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

@[simp, grind =] theorem resistanceDist_self (w : V → V → ℝ) (m : V → ℝ) (x : V) :
    resistanceDist w m x x = 0 := by
  rw [resistanceDist_def]
  have hset : {r : ℝ | ∃ f : V → ℝ, HasGammaLe w m f 1 ∧ r = |f x - f x|} = {0} := by
    ext r
    simp only [sub_self, abs_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨0, hasGammaLe_zero w m zero_le_one, hr⟩⟩
  rw [hset, csSup_singleton]

/-- Symmetry `resistanceDist w m x y = resistanceDist w m y x`. -/
theorem resistanceDist_symm (w : V → V → ℝ) (m : V → ℝ) (x y : V) :
    resistanceDist w m x y = resistanceDist w m y x := by
  rw [resistanceDist_def, resistanceDist_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, abs_sub_comm]

/-- Triangle inequality for `resistanceDist` on connected graphs with `m > 0`. -/
theorem resistanceDist_triangle {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) {m : V → ℝ} (hm : ∀ x, 0 < m x) (x y z : V) :
    resistanceDist w m x z ≤ resistanceDist w m x y + resistanceDist w m y z := by
  refine csSup_le (nonempty_resistanceDistSet w m x z) ?_
  rintro r ⟨f, hf, rfl⟩
  calc |f z - f x| = |(f z - f y) + (f y - f x)| := by ring_nf
    _ ≤ |f z - f y| + |f y - f x| := abs_add_le _ _
    _ = |f y - f x| + |f z - f y| := add_comm _ _
    _ ≤ resistanceDist w m x y + resistanceDist w m y z :=
        add_le_add (abs_sub_le_resistanceDist hw hconn hm hf x y)
          (abs_sub_le_resistanceDist hw hconn hm hf y z)

/-- Extended resistance diameter $\mathrm{diam}_\rho(G) \in [0, \infty]$. -/
noncomputable def resistanceEDiam (w : V → V → ℝ) (m : V → ℝ) : ℝ≥0∞ :=
  ⨆ x : V, ⨆ y : V, ENNReal.ofReal (resistanceDist w m x y)

lemma resistanceEDiam_def (w : V → V → ℝ) (m : V → ℝ) :
    resistanceEDiam w m = ⨆ x : V, ⨆ y : V, ENNReal.ofReal (resistanceDist w m x y) := rfl

/-- Real-valued resistance diameter $\mathrm{diam}_\rho(G) = \sup_{x, y \in V} \rho(x, y)$. -/
noncomputable def resistanceDiam (w : V → V → ℝ) (m : V → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : V, r = resistanceDist w m x y}

lemma resistanceDiam_def (w : V → V → ℝ) (m : V → ℝ) :
    resistanceDiam w m = sSup {r : ℝ | ∃ x y : V, r = resistanceDist w m x y} := rfl

/-- Normalized vertex degree $\mathrm{Deg}(x) = \deg(x) / m(x)$. -/
noncomputable def normDeg (w : V → V → ℝ) (m : V → ℝ) (x : V) : ℝ :=
  weightedDegree w x / m x

lemma normDeg_def (w : V → V → ℝ) (m : V → ℝ) (x : V) :
    normDeg w m x = weightedDegree w x / m x := rfl

lemma normDeg_nonneg {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ} (hm : ∀ x, 0 ≤ m x)
    (x : V) : 0 ≤ normDeg w m x :=
  div_nonneg (weightedDegree_nonneg hw x) (hm x)

/-- Boundedness of the normalized vertex degree $\mathrm{Deg}_{\max} < \infty$. -/
def HasBoundedNormDeg (w : V → V → ℝ) (m : V → ℝ) : Prop :=
  BddAbove (Set.range (normDeg w m))

lemma hasBoundedNormDeg_def (w : V → V → ℝ) (m : V → ℝ) :
    HasBoundedNormDeg w m = BddAbove (Set.range (normDeg w m)) := rfl

@[simp, grind =] lemma hasBoundedNormDeg_iff (w : V → V → ℝ) (m : V → ℝ) :
    HasBoundedNormDeg w m ↔ BddAbove (Set.range (normDeg w m)) := Iff.rfl

/-- Maximum normalized vertex degree $\mathrm{Deg}_{\max} = \sup_{x \in V} \mathrm{Deg}(x)$. -/
noncomputable def maxNormDeg (w : V → V → ℝ) (m : V → ℝ) : ℝ :=
  sSup (Set.range (normDeg w m))

lemma maxNormDeg_def (w : V → V → ℝ) (m : V → ℝ) :
    maxNormDeg w m = sSup (Set.range (normDeg w m)) := rfl

lemma normDeg_le_maxNormDeg {w : V → V → ℝ} {m : V → ℝ} (hbdd : HasBoundedNormDeg w m) (x : V) :
    normDeg w m x ≤ maxNormDeg w m :=
  le_csSup hbdd ⟨x, rfl⟩

lemma maxNormDeg_nonneg {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ} (hm : ∀ x, 0 ≤ m x) :
    0 ≤ maxNormDeg w m := by
  by_cases hne : (Set.range (normDeg w m)).Nonempty
  · obtain ⟨_, x, rfl⟩ := hne
    exact Real.sSup_nonneg fun _ ⟨y, hy⟩ ↦ hy ▸ normDeg_nonneg hw hm y
  · rw [maxNormDeg_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- On a connected graph with at least two vertices and strictly positive measure, every vertex
has strictly positive normalized degree. -/
theorem normDeg_pos_of_nontrivial_connected [Nontrivial V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) {m : V → ℝ} (hm : ∀ x, 0 < m x) (x : V) :
    0 < normDeg w m x := by
  obtain ⟨y, hxy⟩ := exists_ne x
  obtain ⟨p⟩ := hconn x y
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ z _ haz _ =>
    have hwpos : 0 < w x z := (supportGraph_adj w hw x z).mp haz
    have hdeg : 0 < weightedDegree w x :=
      lt_of_lt_of_le hwpos ((hw.summable x).le_tsum z fun u _ ↦ hw.nonneg x u)
    exact div_pos hdeg (hm x)

end DistancesAndDegrees

/-! ### Graph Completeness (`IsCompleteGraph`) -/

section Completeness

variable {V : Type*}

/-- Completeness of a weighted graph `(V, w, m)` in the sense of Hua–Lin (2017) and Gong–Lin
(2017): there exists a monotone sequence of finitely supported cutoff functions `η k : V →₀ ℝ`
with `0 ≤ η k ≤ 1`, `η k → 1` pointwise, and `Γ(η k) ≤ 1 / (k + 1)` everywhere. -/
def IsCompleteGraph (w : V → V → ℝ) (m : V → ℝ) : Prop :=
  ∃ η : ℕ → V →₀ ℝ,
    (∀ k x, 0 ≤ η k x ∧ η k x ≤ 1) ∧
    (∀ k x, η k x ≤ η (k + 1) x) ∧
    (∀ x, Filter.Tendsto (fun k ↦ η k x) Filter.atTop (nhds 1)) ∧
    ∀ k x, beGamma w m (η k) x ≤ 1 / ((k : ℝ) + 1)

lemma isCompleteGraph_def (w : V → V → ℝ) (m : V → ℝ) :
    IsCompleteGraph w m =
      (∃ η : ℕ → V →₀ ℝ,
        (∀ k x, 0 ≤ η k x ∧ η k x ≤ 1) ∧
        (∀ k x, η k x ≤ η (k + 1) x) ∧
        (∀ x, Filter.Tendsto (fun k ↦ η k x) Filter.atTop (nhds 1)) ∧
        ∀ k x, beGamma w m (η k) x ≤ 1 / ((k : ℝ) + 1)) := rfl

@[simp, grind =] lemma isCompleteGraph_iff (w : V → V → ℝ) (m : V → ℝ) :
    IsCompleteGraph w m ↔
      ∃ η : ℕ → V →₀ ℝ,
        (∀ k x, 0 ≤ η k x ∧ η k x ≤ 1) ∧
        (∀ k x, η k x ≤ η (k + 1) x) ∧
        (∀ x, Filter.Tendsto (fun k ↦ η k x) Filter.atTop (nhds 1)) ∧
        ∀ k x, beGamma w m (η k) x ≤ 1 / ((k : ℝ) + 1) := Iff.rfl

/-- Every finite weighted graph is complete. -/
theorem isCompleteGraph_of_finite [Finite V] (w : V → V → ℝ) (m : V → ℝ) :
    IsCompleteGraph w m := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let oneFinsupp : V →₀ ℝ := Finsupp.onFinset Finset.univ (fun _ ↦ 1) (fun _ _ ↦ Finset.mem_univ _)
  refine ⟨fun _ ↦ oneFinsupp, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ le_rfl,
    fun _ ↦ tendsto_const_nhds, fun k x ↦ ?_⟩
  have h1 : (oneFinsupp : V → ℝ) = fun _ ↦ 1 := funext fun _ ↦ rfl
  rw [h1, beGamma_const]
  positivity

private lemma finite_closedBall_edist (G : SimpleGraph V) [G.LocallyFinite] (x₀ : V) :
    ∀ r : ℕ, {y : V | G.edist x₀ y ≤ r}.Finite
  | 0 => Set.finite_singleton x₀ |>.subset fun y hy ↦ by
    simpa [SimpleGraph.edist_eq_zero_iff] using hy
  | r + 1 => by
    have ih := finite_closedBall_edist G x₀ r
    have hsub : {y : V | G.edist x₀ y ≤ ((r + 1 : ℕ) : ℕ∞)} ⊆
        {y : V | G.edist x₀ y ≤ r} ∪
          ⋃ z ∈ {y : V | G.edist x₀ y ≤ r}, (G.neighborFinset z : Set V) := by
      intro y hy
      rw [Set.mem_ofPred_eq] at hy
      rcases le_or_gt (G.edist x₀ y) r with hle | hgt
      · exact Set.mem_union_left _ hle
      · have hne : G.edist x₀ y ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top (r + 1)) hy
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
        have hk_eq : k = r + 1 := by
          have hk1 : (k : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) := hk.symm ▸ hy
          have hk2 : (r : ℕ∞) < (k : ℕ∞) := hk.symm ▸ hgt
          have : k ≤ r + 1 := ENat.natCast_le_natCast.mp hk1
          have : r < k := ENat.natCast_lt_natCast.mp hk2
          omega
        obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe (hk_eq ▸ hk.symm)
        have hlen : p.length = r + 1 := hp
        obtain ⟨z, q, hadj, _⟩ : ∃ z, ∃ (q : G.Walk x₀ z) (hadj : G.Adj z y),
            q.length = r := by
          have hrev_len : p.reverse.length = r + 1 := by
            rw [SimpleGraph.Walk.length_reverse, hlen]
          cases hrev_w : p.reverse with
          | nil => simp [hrev_w] at hrev_len
          | @cons _ z _ haz q' =>
            refine ⟨z, q'.reverse, haz.symm, ?_⟩
            rw [hrev_w, SimpleGraph.Walk.length_cons] at hrev_len
            simpa [SimpleGraph.Walk.length_reverse] using Nat.succ.inj hrev_len
        refine Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨z, ?_, ?_⟩)
        · exact (SimpleGraph.Walk.edist_le q).trans (by rw [‹q.length = r›])
        · exact Finset.mem_coe.mpr ((G.mem_neighborFinset z y).mpr hadj)
    exact (ih.union (ih.biUnion fun z _ ↦ (G.neighborFinset z).finite_toSet)).subset hsub

/-- Every combinatorially locally finite connected weighted graph with bounded normalized vertex
degree is complete. -/
theorem isCompleteGraph_of_locallyFinite_hasBoundedNormDeg {w : V → V → ℝ} (hw : IsGraphWeight w)
    [(supportGraph w hw).LocallyFinite] (hconn : (supportGraph w hw).Connected)
    {m : V → ℝ} (hm : ∀ x, 0 < m x) (hbdd : HasBoundedNormDeg w m) :
    IsCompleteGraph w m := by
  classical
  let G := supportGraph w hw
  let x₀ : V := hconn.nonempty.some
  let D : ℝ := maxNormDeg w m
  have hD : 0 ≤ D := maxNormDeg_nonneg hw (fun x ↦ (hm x).le)
  let R : ℕ → ℕ := fun k ↦ Nat.ceil (Real.sqrt ((D / 2 + 1) * ((k : ℝ) + 1)))
  have hR_pos : ∀ k : ℕ, 0 < R k := fun k ↦ Nat.ceil_pos.mpr
    (Real.sqrt_pos.mpr (mul_pos (by linarith) (by positivity)))
  have hR_mono : Monotone R := fun a b hab ↦ Nat.ceil_mono <| Real.sqrt_le_sqrt <|
    mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
  have hR_sq : ∀ k : ℕ, (D / 2 + 1) * ((k : ℝ) + 1) ≤ (R k : ℝ) ^ 2 := fun k ↦ by
    have h1 : Real.sqrt ((D / 2 + 1) * ((k : ℝ) + 1)) ≤ (R k : ℝ) := Nat.le_ceil _
    calc (D / 2 + 1) * ((k : ℝ) + 1)
        = (Real.sqrt ((D / 2 + 1) * ((k : ℝ) + 1))) ^ 2 :=
          (Real.sq_sqrt (mul_nonneg (by linarith) (by positivity))).symm
      _ ≤ (R k : ℝ) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg ((D / 2 + 1) * ((k : ℝ) + 1))]) h1
  have hR_tendsto : Filter.Tendsto (fun k : ℕ ↦ (R k : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨K, hK⟩ := exists_nat_gt ((max B 0) ^ 2 / (D / 2 + 1))
    refine ⟨K, fun k hk ↦ ?_⟩
    have hK' : (max B 0) ^ 2 < (D / 2 + 1) * ((k : ℝ) + 1) := by
      rw [div_lt_iff₀ (by linarith)] at hK
      have hkc : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      nlinarith
    have hsq : (max B 0) ^ 2 < (R k : ℝ) ^ 2 := hK'.trans_le (hR_sq k)
    have hlt : max B 0 < (R k : ℝ) := by nlinarith [le_max_right B 0]
    exact (le_max_left B 0).trans hlt.le
  let etaFun : ℕ → V → ℝ := fun k x ↦ max 0 (1 - (G.dist x₀ x : ℝ) / (R k : ℝ))
  have hsupp_finite : ∀ k : ℕ, {x : V | etaFun k x ≠ 0}.Finite := fun k ↦ by
    refine (finite_closedBall_edist G x₀ (R k)).subset fun x hx ↦ ?_
    change G.edist x₀ x ≤ ((R k : ℕ) : ℕ∞)
    have hpos : 0 < 1 - (G.dist x₀ x : ℝ) / (R k : ℝ) := by
      by_contra! hle
      exact hx (max_eq_left hle)
    have hlt : (G.dist x₀ x : ℝ) < (R k : ℝ) := by
      rw [sub_pos, div_lt_one (Nat.cast_pos.mpr (hR_pos k))] at hpos
      exact hpos
    have hle : G.dist x₀ x ≤ R k := Nat.cast_le.mp hlt.le
    have hcoe : (G.dist x₀ x : ℕ∞) = G.edist x₀ x := (hconn x₀ x).coe_dist_eq_edist
    simpa [← hcoe] using (ENat.natCast_le_natCast.mpr hle)
  let η : ℕ → V →₀ ℝ := fun k ↦ Finsupp.onFinset (hsupp_finite k).toFinset (etaFun k) fun x hx ↦ by
    rw [Set.Finite.mem_toFinset]; exact hx
  refine ⟨η, fun k x ↦ ?_, fun k x ↦ ?_, fun x ↦ ?_, fun k x ↦ ?_⟩
  · change 0 ≤ etaFun k x ∧ etaFun k x ≤ 1
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    exact sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · change etaFun k x ≤ etaFun (k + 1) x
    refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
    refine sub_le_sub_left ?_ 1
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (hR_pos k))
      (Nat.cast_le.mpr (hR_mono (Nat.le_succ k)))
  · have hev : (fun k ↦ η k x) = fun k ↦ etaFun k x := funext fun _ ↦ rfl
    rw [hev]
    have hdiv : Filter.Tendsto (fun k : ℕ ↦ (G.dist x₀ x : ℝ) / (R k : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hR_tendsto
    have hsub : Filter.Tendsto (fun k : ℕ ↦ 1 - (G.dist x₀ x : ℝ) / (R k : ℝ)) Filter.atTop
        (nhds 1) := by simpa using tendsto_const_nhds.sub hdiv
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hsub
  · have hlip : ∀ y : V, G.Adj x y → (η k y - η k x) ^ 2 ≤ 1 / (R k : ℝ) ^ 2 := fun y hadj ↦ by
      have hdiff : |(G.dist x₀ y : ℝ) - (G.dist x₀ x : ℝ)| ≤ 1 := by
        rcases hadj.diff_dist_adj (u := x₀) with h | h | h
        · rw [h, sub_self, abs_zero]; exact zero_le_one
        · rw [h, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one]
        · by_cases h0 : G.dist x₀ x = 0
          · rw [h, h0, zero_tsub, sub_self, abs_zero]; exact zero_le_one
          · have h1 : 1 ≤ G.dist x₀ x := Nat.one_le_iff_ne_zero.mpr h0
            rw [h, Nat.cast_sub h1, Nat.cast_one]
            rw [show ((G.dist x₀ x : ℝ) - 1 - G.dist x₀ x) = -1 by ring, abs_neg, abs_one]
      have hRpos : (0 : ℝ) < R k := Nat.cast_pos.mpr (hR_pos k)
      have habs : |etaFun k y - etaFun k x| ≤ 1 / (R k : ℝ) := by
        have hm0 : |max (0 : ℝ) (1 - (G.dist x₀ y : ℝ) / (R k : ℝ)) -
            max (0 : ℝ) (1 - (G.dist x₀ x : ℝ) / (R k : ℝ))| ≤
            |(1 - (G.dist x₀ y : ℝ) / (R k : ℝ)) - (1 - (G.dist x₀ x : ℝ) / (R k : ℝ))| := by
          rcases le_total 0 (1 - (G.dist x₀ y : ℝ) / (R k : ℝ)) with hy0 | hy0 <;>
            rcases le_total 0 (1 - (G.dist x₀ x : ℝ) / (R k : ℝ)) with hx0 | hx0
          · rw [max_eq_right hy0, max_eq_right hx0]
          · rw [max_eq_right hy0, max_eq_left hx0, abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith)]; linarith
          · rw [max_eq_left hy0, max_eq_right hx0, abs_of_nonpos (by linarith),
              abs_of_nonpos (by linarith)]; linarith
          · rw [max_eq_left hy0, max_eq_left hx0, sub_self, abs_zero]; exact abs_nonneg _
        refine hm0.trans ?_
        have hrew : (1 - (G.dist x₀ y : ℝ) / (R k : ℝ)) - (1 - (G.dist x₀ x : ℝ) / (R k : ℝ)) =
            -((G.dist x₀ y : ℝ) - (G.dist x₀ x : ℝ)) / (R k : ℝ) := by ring
        rw [hrew, abs_div, abs_neg, abs_of_pos hRpos]
        exact div_le_div_of_nonneg_right hdiff hRpos.le
      change (etaFun k y - etaFun k x) ^ 2 ≤ 1 / (R k : ℝ) ^ 2
      have habs' : |etaFun k y - etaFun k x| ≤ (R k : ℝ)⁻¹ := by simpa [one_div] using habs
      rw [← sq_abs (etaFun k y - etaFun k x), one_div, ← inv_pow]
      exact sq_le_sq' (by linarith [abs_nonneg (etaFun k y - etaFun k x), habs']) habs'
    have hsum_le : ∑' y, w x y * (η k y - η k x) ^ 2 ≤
        weightedDegree w x * (1 / (R k : ℝ) ^ 2) := by
      rw [weightedDegree_def, ← tsum_mul_right]
      have hs1 : Summable (fun y ↦ w x y * (η k y - η k x) ^ 2) :=
        HasFiniteGamma.of_locallyFinite hw (η k) x
      have hs2 : Summable (fun y ↦ w x y * (1 / (R k : ℝ) ^ 2)) :=
        (hw.summable x).mul_right _
      refine hs1.tsum_le_tsum (fun y ↦ ?_) hs2
      rcases (hw.nonneg x y).eq_or_lt with hw0 | hwpos
      · rw [← hw0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hlip y ((supportGraph_adj w hw x y).mpr hwpos)) hwpos.le
    have hstep1 : (normDeg w m x / 2) / (R k : ℝ) ^ 2 ≤ (D / 2 + 1) / (R k : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [normDeg_le_maxNormDeg hbdd x]) (sq_nonneg _)
    have hstep2 : (D / 2 + 1) / (R k : ℝ) ^ 2 ≤
        (D / 2 + 1) / ((D / 2 + 1) * ((k : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by linarith) (mul_pos (by linarith) (by positivity)) (hR_sq k)
    calc beGamma w m (η k) x
        = (1 / 2 : ℝ) * (m x)⁻¹ * ∑' y, w x y * (η k y - η k x) ^ 2 := beGamma_eq_tsum w m (η k) x
      _ ≤ (1 / 2 : ℝ) * (m x)⁻¹ * (weightedDegree w x * (1 / (R k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (by norm_num) (inv_nonneg.mpr (hm x).le))
      _ = (normDeg w m x / 2) / (R k : ℝ) ^ 2 := by rw [normDeg_def]; ring
      _ ≤ (D / 2 + 1) / ((D / 2 + 1) * ((k : ℝ) + 1)) := hstep1.trans hstep2
      _ = 1 / ((k : ℝ) + 1) := by
          have hpos : 0 < D / 2 + 1 := by linarith
          field_simp [hpos.ne']

end Completeness

end Papers.arxiv_2405_11174
