module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, "Nonsmooth Implicit Differentiation:
Deterministic and Stochastic Convergence Rates", arXiv:2403.11687 (v1),
https://arxiv.org/abs/2403.11687v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.AnalyticOMinimality.SmoothCell
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Papers.arxiv_2403_11687.Excess
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Conservative Derivatives, Continuous Selections, and Piecewise Lipschitz Bounds

Formalizes path differentiability and conservative derivatives (`IsConservativeDeriv`),
continuous selections of `C¹` mappings and active index sets (`IsContinuousSelection`,
`activeIndices`, `selectionDeriv`), o-minimal definability equivalence and path differentiability
(`thm:20240129a`), local active-index stability (`thm:20240130a`), the global piecewise Lipschitz
excess bound (`lm:glolip`), segment contraction along conservative derivatives, slice and finite-sum
rules (`rm:sumphi`), and the composite chain rule (`eq:dphi`) for `arXiv:2403.11687v1`
(Section 2.1, Section 3, Appendix A, Appendix B, and Appendix D).

## Main declarations

- `Papers.arxiv_2403_11687.pair2`, `Papers.arxiv_2403_11687.isOpen_snd2_preimage`: product
  pairing in `EucSum p₁ p₂` and open parameter slices.
- `Papers.arxiv_2403_11687.HasClosedGraphOn`, `Papers.arxiv_2403_11687.HasPathDerivOn`,
  `Papers.arxiv_2403_11687.IsConservativeDeriv`, `Papers.arxiv_2403_11687.LocallyBoundedOn`:
  conservative derivatives (Definition 2.1) and local boundedness.
- `Papers.arxiv_2403_11687.IsContinuousSelection`, `Papers.arxiv_2403_11687.activeIndices`,
  `Papers.arxiv_2403_11687.selectionDeriv`, `Papers.arxiv_2403_11687.localJumpConstant`:
  continuous selections, active index sets, convex-hull selection conservative derivatives
  (Definition 2.3), and local jump constants $M_x$.
- `Papers.arxiv_2403_11687.IsDefinableEucMap`, `Papers.arxiv_2403_11687.IsDefinableEucSumMap`,
  `Papers.arxiv_2403_11687.HasDefinableActiveIndices`,
  `Papers.arxiv_2403_11687.isDefinableMap_iff_isDefinable_activeIndices`,
  `Papers.arxiv_2403_11687.isConservativeDeriv_selectionDeriv`: Theorem `thm:20240129a`.
- `Papers.arxiv_2403_11687.exists_radius_activeIndices_subset`,
  `Papers.arxiv_2403_11687.exists_radius_excess_selectionDeriv_le`: Theorem `thm:20240130a`.
- `Papers.arxiv_2403_11687.glolip_selectionDeriv`: Lemma `lm:glolip`.
- `Papers.arxiv_2403_11687.IsConservativeDeriv.norm_sub_le`,
  `Papers.arxiv_2403_11687.isConservativeDeriv_comp_slice`,
  `Papers.arxiv_2403_11687.sumSet`, `Papers.arxiv_2403_11687.excess_sumSet_le`,
  `Papers.arxiv_2403_11687.locallyBoundedOn_sumSet`,
  `Papers.arxiv_2403_11687.isConservativeDeriv_sum`: segment contraction, slice restriction, and
  finite Minkowski sum rules (Remark `rm:sumphi`).

## Source correspondence

- `main.tex` (`arXiv:2403.11687v1`):
  - Definition 2.1 (lines 205–216): `Papers.arxiv_2403_11687.IsConservativeDeriv`.
  - Definition 2.3 (lines 232–244): `Papers.arxiv_2403_11687.IsContinuousSelection`,
    `Papers.arxiv_2403_11687.activeIndices`, `Papers.arxiv_2403_11687.selectionDeriv`.
  - Theorem `thm:20240129a` (lines 248–253):
    `Papers.arxiv_2403_11687.isDefinableMap_iff_isDefinable_activeIndices` and
    `Papers.arxiv_2403_11687.isConservativeDeriv_selectionDeriv`.
  - Theorem `thm:20240130a` (lines 965–991):
    `Papers.arxiv_2403_11687.exists_radius_excess_selectionDeriv_le`.
  - Lemma `lm:glolip` (lines 267–285, proof lines 995–1056):
    `Papers.arxiv_2403_11687.localJumpConstant` and
    `Papers.arxiv_2403_11687.glolip_selectionDeriv`.
  - Remark `rm:sumphi` (lines 385–389): `Papers.arxiv_2403_11687.sumSet`,
    `Papers.arxiv_2403_11687.excess_sumSet_le`, and
    `Papers.arxiv_2403_11687.isConservativeDeriv_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_11687

open Set Filter Metric MeasureTheory TopologicalSpace Topology Real.OMinimalStructure

/-! ### Product Pairing and Euclidean Slice Helpers -/

/-- Canonical pairing `(x, y) ↦ WithLp.toLp 2 (x, y)` into `EucSum p₁ p₂`. -/
def pair2 {p₁ p₂ : ℕ} (x : Euc p₁) (y : Euc p₂) : EucSum p₁ p₂ :=
  WithLp.toLp 2 (x, y)

@[simp] lemma pair2_def {p₁ p₂ : ℕ} (x : Euc p₁) (y : Euc p₂) :
    pair2 x y = WithLp.toLp 2 (x, y) := rfl

@[simp] lemma fst2_pair2 {p₁ p₂ : ℕ} (x : Euc p₁) (y : Euc p₂) :
    fst2 p₁ p₂ (pair2 x y) = x := rfl

@[simp] lemma snd2_pair2 {p₁ p₂ : ℕ} (x : Euc p₁) (y : Euc p₂) :
    snd2 p₁ p₂ (pair2 x y) = y := rfl

lemma pair2_fst2_snd2 {p₁ p₂ : ℕ} (z : EucSum p₁ p₂) :
    pair2 (fst2 p₁ p₂ z) (snd2 p₁ p₂ z) = z :=
  WithLp.ofLp_injective 2 rfl

lemma pair2_eq_inl2_add_inr2 {p₁ p₂ : ℕ} (x : Euc p₁) (y : Euc p₂) :
    pair2 x y = inl2 p₁ p₂ x + inr2 p₁ p₂ y := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

lemma pair2_sub {p₁ p₂ : ℕ} (x₁ x₂ : Euc p₁) (y₁ y₂ : Euc p₂) :
    pair2 x₁ y₁ - pair2 x₂ y₂ = pair2 (x₁ - x₂) (y₁ - y₂) := by
  apply WithLp.ofLp_injective 2
  rfl

lemma norm_pair2_sq {p₁ p₂ : ℕ} (x : Euc p₁) (y : Euc p₂) :
    ‖pair2 x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [pair2_def, WithLp.prod_norm_sq_eq_of_L2]
  rfl

lemma norm_pair2_left_zero {p₁ p₂ : ℕ} (x : Euc p₁) :
    ‖pair2 x (0 : Euc p₂)‖ = ‖x‖ := by
  rw [pair2_eq_inl2_add_inr2, map_zero, add_zero, norm_inl2_eq]

lemma norm_pair2_zero_right {p₁ p₂ : ℕ} (y : Euc p₂) :
    ‖pair2 (0 : Euc p₁) y‖ = ‖y‖ := by
  rw [pair2_eq_inl2_add_inr2, map_zero, zero_add, norm_inr2_eq]

lemma continuous_pair2 {p₁ p₂ : ℕ} :
    Continuous (fun p : Euc p₁ × Euc p₂ ↦ pair2 p.1 p.2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p₁) (Euc p₂)).symm.continuous

lemma isOpen_snd2_preimage {p₁ p₂ : ℕ} {O : Set (Euc p₂)} (hO : IsOpen O) :
    IsOpen (snd2 p₁ p₂ ⁻¹' O) :=
  hO.preimage (snd2 p₁ p₂).continuous

/-! ### Conservative Derivatives (Definition 2.1) -/

/-- Closed-graph property for a set-valued map `D_F : E → Set (E →L[ℝ] F)` on `U`. -/
def HasClosedGraphOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E)
    (D_F : E → Set (E →L[ℝ] F)) : Prop :=
  IsClosed {z : U × (E →L[ℝ] F) | z.2 ∈ D_F z.1}

lemma hasClosedGraphOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E)
    (D_F : E → Set (E →L[ℝ] F)) :
    HasClosedGraphOn U D_F =
      IsClosed {z : U × (E →L[ℝ] F) | z.2 ∈ D_F z.1} := rfl

lemma hasClosedGraphOn_iff_seq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E}
    {D_F : E → Set (E →L[ℝ] F)} :
    HasClosedGraphOn U D_F ↔
      ∀ (x : ℕ → E) (V : ℕ → E →L[ℝ] F) (x₀ : E) (V₀ : E →L[ℝ] F),
        (∀ n, x n ∈ U) → x₀ ∈ U → Tendsto x atTop (𝓝 x₀) →
        (∀ n, V n ∈ D_F (x n)) → Tendsto V atTop (𝓝 V₀) → V₀ ∈ D_F x₀ := by
  rw [hasClosedGraphOn_def, ← isSeqClosed_iff_isClosed]
  constructor
  · intro hseq x V x₀ V₀ hxU hx₀U hx hV hVlim
    let z : ℕ → U × (E →L[ℝ] F) := fun n ↦ (⟨x n, hxU n⟩, V n)
    let z₀ : U × (E →L[ℝ] F) := (⟨x₀, hx₀U⟩, V₀)
    have hz_mem : ∀ n, z n ∈ {w : U × (E →L[ℝ] F) | w.2 ∈ D_F w.1} := hV
    have hz_lim : Tendsto z atTop (𝓝 z₀) :=
      (tendsto_subtype_rng.mpr hx).prodMk_nhds hVlim
    exact hseq hz_mem hz_lim
  · intro h z z₀ hz_mem hz_lim
    exact h (fun n ↦ (z n).1.1) (fun n ↦ (z n).2) z₀.1.1 z₀.2
      (fun n ↦ (z n).1.2) z₀.1.2 (tendsto_subtype_rng.mp (continuous_fst.continuousAt.tendsto.comp
        hz_lim)) hz_mem (continuous_snd.continuousAt.tendsto.comp hz_lim)

/-- Path differentiation property \eqref{eq:CD} along all absolutely continuous curves
$\gamma \colon [0, 1] \to U$. -/
def HasPathDerivOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (F_map : E → F)
    (D_F : E → Set (E →L[ℝ] F)) : Prop :=
  ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U) →
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∃ v : E, HasDerivAt γ v t ∧
        ∀ V ∈ D_F (γ t), HasDerivAt (fun s ↦ F_map (γ s)) (V v) t

lemma hasPathDerivOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (F_map : E → F)
    (D_F : E → Set (E →L[ℝ] F)) :
    HasPathDerivOn U F_map D_F =
      (∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U) →
        ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
          ∃ v : E, HasDerivAt γ v t ∧
            ∀ V ∈ D_F (γ t), HasDerivAt (fun s ↦ F_map (γ s)) (V v) t) := rfl

/-- Local boundedness of a set-valued operator mapping `D_F : U ⇉ (E →L[ℝ] F)` on `U`. -/
def LocallyBoundedOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E)
    (D_F : E → Set (E →L[ℝ] F)) : Prop :=
  ∀ x ∈ U, ∃ δ > 0, ∃ C : ℝ, ∀ y ∈ U, dist y x < δ → ∀ V ∈ D_F y, ‖V‖ ≤ C

lemma locallyBoundedOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E)
    (D_F : E → Set (E →L[ℝ] F)) :
    LocallyBoundedOn U D_F =
      (∀ x ∈ U, ∃ δ > 0, ∃ C : ℝ, ∀ y ∈ U, dist y x < δ → ∀ V ∈ D_F y, ‖V‖ ≤ C) := rfl

/-- Conservative derivative `D_F : U ⇉ (E →L[ℝ] F)` of a locally Lipschitz map `F`
on an open set `U ⊆ E` (Definition 2.1). -/
structure IsConservativeDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (F_map : E → F)
    (D_F : E → Set (E →L[ℝ] F)) : Prop where
  isOpen : IsOpen U
  locallyLipschitzOn : LocallyLipschitzOn U F_map
  closedGraph : HasClosedGraphOn U D_F
  nonempty_and_compact : ∀ x ∈ U, (D_F x).Nonempty ∧ IsCompact (D_F x)
  pathDeriv : HasPathDerivOn U F_map D_F

lemma IsConservativeDeriv.nonempty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {F_map : E → F}
    {D_F : E → Set (E →L[ℝ] F)} (h : IsConservativeDeriv U F_map D_F)
    {x : E} (hx : x ∈ U) : (D_F x).Nonempty :=
  (h.nonempty_and_compact x hx).1

lemma IsConservativeDeriv.isCompact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {F_map : E → F}
    {D_F : E → Set (E →L[ℝ] F)} (h : IsConservativeDeriv U F_map D_F)
    {x : E} (hx : x ∈ U) : IsCompact (D_F x) :=
  (h.nonempty_and_compact x hx).2

lemma IsConservativeDeriv.isBounded {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {F_map : E → F}
    {D_F : E → Set (E →L[ℝ] F)} (h : IsConservativeDeriv U F_map D_F)
    {x : E} (hx : x ∈ U) : Bornology.IsBounded (D_F x) :=
  (h.isCompact hx).isBounded

lemma IsConservativeDeriv.isClosed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {F_map : E → F}
    {D_F : E → Set (E →L[ℝ] F)} (h : IsConservativeDeriv U F_map D_F)
    {x : E} (hx : x ∈ U) : IsClosed (D_F x) :=
  (h.isCompact hx).isClosed

/-! ### Continuous Selections and Active Index Sets (Definition 2.3) -/

/-- Continuous selection predicate on `U` for a finite family `F_seq : Fin r → E → F`
(Definition 2.3). -/
def IsContinuousSelection {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {r : ℕ} (U : Set E) (F_seq : Fin r → E → F) (F_map : E → F) : Prop :=
  ContinuousOn F_map U ∧ ∀ x ∈ U, ∃ i : Fin r, F_seq i x = F_map x

lemma isContinuousSelection_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {r : ℕ} (U : Set E) (F_seq : Fin r → E → F) (F_map : E → F) :
    IsContinuousSelection U F_seq F_map =
      (ContinuousOn F_map U ∧ ∀ x ∈ U, ∃ i : Fin r, F_seq i x = F_map x) := rfl

/-- Active index set $I_F(x) = \{i \in [r] \mid F_i(x) = F(x)\}$ at `x`. -/
noncomputable def activeIndices {E F : Type*} {r : ℕ} (F_seq : Fin r → E → F)
    (F_map : E → F) (x : E) : Finset (Fin r) :=
  @Finset.filter (Fin r) (fun i ↦ F_seq i x = F_map x) (Classical.decPred _) Finset.univ

@[simp] lemma mem_activeIndices {E F : Type*} {r : ℕ}
    {F_seq : Fin r → E → F} {F_map : E → F} {x : E} {i : Fin r} :
    i ∈ activeIndices F_seq F_map x ↔ F_seq i x = F_map x := by
  classical
  simp [activeIndices]

lemma nonempty_activeIndices {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {r : ℕ} {U : Set E} {F_seq : Fin r → E → F} {F_map : E → F}
    (hSel : IsContinuousSelection U F_seq F_map) {x : E} (hx : x ∈ U) :
    (activeIndices F_seq F_map x).Nonempty := by
  obtain ⟨i, hi⟩ := hSel.2 x hx
  exact ⟨i, mem_activeIndices.mpr hi⟩

/-- Selection conservative derivative
$D_F^s(x) = \mathrm{co}(\{F'_i(x) \mid i \in I_F(x)\})$ of \eqref{eq:sCD}. -/
noncomputable def selectionDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} (F_seq : Fin r → E → F)
    (F'_seq : Fin r → E → (E →L[ℝ] F)) (F_map : E → F) (x : E) :
    Set (E →L[ℝ] F) :=
  convexHull ℝ ((fun i : Fin r ↦ F'_seq i x) '' (activeIndices F_seq F_map x : Set (Fin r)))

lemma selectionDeriv_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} (F_seq : Fin r → E → F)
    (F'_seq : Fin r → E → (E →L[ℝ] F)) (F_map : E → F) (x : E) :
    selectionDeriv F_seq F'_seq F_map x =
      convexHull ℝ ((fun i : Fin r ↦ F'_seq i x) '' (activeIndices F_seq F_map x : Set (Fin r))) :=
  rfl

lemma mem_selectionDeriv_of_mem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    {F_seq : Fin r → E → F} {F'_seq : Fin r → E → (E →L[ℝ] F)}
    {F_map : E → F} {x : E} {i : Fin r} (hi : i ∈ activeIndices F_seq F_map x) :
    F'_seq i x ∈ selectionDeriv F_seq F'_seq F_map x :=
  subset_convexHull ℝ _ (Set.mem_image_of_mem _ hi)

lemma nonempty_selectionDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    {U : Set E} {F_seq : Fin r → E → F}
    (F'_seq : Fin r → E → (E →L[ℝ] F)) {F_map : E → F}
    (hSel : IsContinuousSelection U F_seq F_map) {x : E} (hx : x ∈ U) :
    (selectionDeriv F_seq F'_seq F_map x).Nonempty := by
  obtain ⟨i, hi⟩ := nonempty_activeIndices hSel hx
  exact ⟨F'_seq i x, mem_selectionDeriv_of_mem hi⟩

lemma isCompact_selectionDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    (F_seq : Fin r → E → F) (F'_seq : Fin r → E → (E →L[ℝ] F))
    (F_map : E → F) (x : E) :
    IsCompact (selectionDeriv F_seq F'_seq F_map x) := by
  rw [selectionDeriv_def]
  exact ((activeIndices F_seq F_map x).finite_toSet.image _).isCompact_convexHull (𝕜 := ℝ)

private lemma mem_convexHull_finset_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (s : Finset (Fin r)) (g : Fin r → E) (V : E) :
    V ∈ convexHull ℝ (g '' (s : Set (Fin r))) ↔
      ∃ w : Fin r → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i ∉ s, w i = 0) ∧
        (∑ i : Fin r, w i = 1) ∧ (∑ i : Fin r, w i • g i = V) := by
  classical
  constructor
  · intro hV
    have himg : (g '' (s : Set (Fin r))) = ((s.image g : Finset E) : Set E) := by
      ext y; simp
    rw [himg, Finset.mem_convexHull] at hV
    obtain ⟨u, hu0, hu1, huV⟩ := hV
    have hu_sum : ∑ y ∈ s.image g, u y • y = V := by
      simpa only [id_eq] using
        (Finset.centerMass_eq_of_sum_1 (s.image g) id hu1).symm.trans huV
    have hpre : ∀ y ∈ s.image g, ∃ i ∈ s, g i = y := fun y hy ↦ by
      simpa only [Finset.mem_image] using hy
    choose idx hidx_s hidx_eq using hpre
    let w : Fin r → ℝ := fun i ↦
      ∑ y ∈ (s.image g).attach, if idx y.1 y.2 = i then u y.1 else 0
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Finset.sum_nonneg fun y _ ↦ by
        split_ifs
        · exact hu0 y.1 y.2
        · exact le_rfl
    · intro i hi
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : idx y.1 y.2 ≠ i := fun h ↦ hi (h ▸ hidx_s y.1 y.2)
      rw [ite_eq_right hne]
    · rw [Finset.sum_comm]
      have hterm : ∀ y ∈ (s.image g).attach,
          (∑ i : Fin r, if idx y.1 y.2 = i then u y.1 else 0) = u y.1 := fun y _ ↦ by
        rw [Finset.sum_ite_eq Finset.univ (idx y.1 y.2) (fun _ ↦ u y.1),
          ite_eq_left (Finset.mem_univ _)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_attach (s.image g) u, hu1]
    · simp_rw [w, Finset.sum_smul]
      rw [Finset.sum_comm]
      have hterm : ∀ y ∈ (s.image g).attach,
          (∑ i : Fin r, (if idx y.1 y.2 = i then u y.1 else 0) • g i) = u y.1 • y.1 := by
        intro y _
        have hite : ∀ i ∈ (Finset.univ : Finset (Fin r)),
            (if idx y.1 y.2 = i then u y.1 else 0) • g i =
              if idx y.1 y.2 = i then u y.1 • g i else 0 := fun i _ ↦ by
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hite,
          Finset.sum_ite_eq Finset.univ (idx y.1 y.2) (fun i ↦ u y.1 • g i),
          ite_eq_left (Finset.mem_univ _), hidx_eq y.1 y.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_attach (s.image g) (fun y ↦ u y • y)]
      exact hu_sum
  · rintro ⟨w, hw0, hws, hw1, rfl⟩
    have hsum1 : ∑ i ∈ s, w i = 1 := by
      rw [← hw1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
      have hzero : ∑ i ∈ Finset.univ.filter (· ∉ s), w i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hws i (Finset.mem_filter.mp hi).2
      rw [hzero, add_zero]
      congr 1
      ext i
      simp
    have hsumV : ∑ i : Fin r, w i • g i = ∑ i ∈ s, w i • g i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
      have hzero : ∑ i ∈ Finset.univ.filter (· ∉ s), w i • g i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hws i (Finset.mem_filter.mp hi).2, zero_smul]
      rw [hzero, add_zero]
      congr 1
      ext i
      simp
    rw [hsumV]
    exact (convex_convexHull ℝ (g '' (s : Set (Fin r)))).sum_mem
      (fun i _ ↦ hw0 i) hsum1 fun i hi ↦ subset_convexHull ℝ _ (Set.mem_image_of_mem g hi)

/-! ### Closed Graph, Local Lipschitzness, and Path Differentiability (`thm:20240129a`) -/

private lemma tendsto_finset_sum_univ {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {r : ℕ} {f : Fin r → ℕ → E} {l : Fin r → E}
    (hf : ∀ i : Fin r, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i : Fin r, f i n) atTop (𝓝 (∑ i : Fin r, l i)) := by
  classical
  have hgen : ∀ s : Finset (Fin r),
      Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hgen Finset.univ

private lemma hasClosedGraphOn_selectionDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    {U : Set E} (hUo : IsOpen U) {F_seq : Fin r → E → F}
    {F'_seq : Fin r → E → (E →L[ℝ] F)} {F_map : E → F}
    (hSel : IsContinuousSelection U F_seq F_map)
    (hF' : ∀ i : Fin r, ∀ x ∈ U, HasFDerivAt (F_seq i) (F'_seq i x) x)
    (hF'c : ∀ i : Fin r, ContinuousOn (F'_seq i) U) :
    HasClosedGraphOn U (selectionDeriv F_seq F'_seq F_map) := by
  rw [hasClosedGraphOn_iff_seq]
  intro x V x₀ V₀ hxU hx₀U hx hV hVlim
  have hmem_hull : ∀ n, ∃ w : Fin r → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ i ∉ activeIndices F_seq F_map (x n), w i = 0) ∧
      (∑ i : Fin r, w i = 1) ∧ (∑ i : Fin r, w i • F'_seq i (x n) = V n) :=
    fun n ↦ (mem_convexHull_finset_iff (activeIndices F_seq F_map (x n))
      (fun i ↦ F'_seq i (x n)) (V n)).1 (hV n)
  choose w hw0 hws hw1 hwV using hmem_hull
  let cube : Set (Fin r → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hcube_compact : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hw_cube : ∀ n, w n ∈ cube := fun n i _ ↦ by
    refine ⟨hw0 n i, ?_⟩
    have hle : w n i ≤ ∑ j : Fin r, w n j :=
      Finset.single_le_sum (fun j _ ↦ hw0 n j) (Finset.mem_univ i)
    exact hle.trans_eq (hw1 n)
  obtain ⟨w₀, hw₀_cube, φ, hφ_mono, hφ_lim⟩ := hcube_compact.tendsto_subseq hw_cube
  have hw₀_nonneg : ∀ i, 0 ≤ w₀ i := fun i ↦ (hw₀_cube i (Set.mem_univ i)).1
  have hw₀_sum : ∑ i : Fin r, w₀ i = 1 := by
    have ht : Tendsto (fun n ↦ ∑ i : Fin r, w (φ n) i) atTop (𝓝 (∑ i : Fin r, w₀ i)) :=
      tendsto_finset_sum_univ fun i ↦ (continuous_apply i).continuousAt.tendsto.comp hφ_lim
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n ↦ (hw1 (φ n)).symm)
  have hw₀_supp : ∀ i ∉ activeIndices F_seq F_map x₀, w₀ i = 0 := by
    intro i hi
    rw [mem_activeIndices] at hi
    have hFi_cont : ContinuousAt (F_seq i) x₀ :=
      (hF' i x₀ hx₀U).continuousAt
    have hF_cont : ContinuousWithinAt F_map U x₀ := hSel.1 x₀ hx₀U
    have hx_sub : Tendsto (fun n ↦ x (φ n)) atTop (𝓝[U] x₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨hx.comp hφ_mono.tendsto_atTop,
        Filter.Eventually.of_forall fun n ↦ hxU (φ n)⟩
    have hdiff_lim : Tendsto (fun n ↦ F_seq i (x (φ n)) - F_map (x (φ n))) atTop
        (𝓝 (F_seq i x₀ - F_map x₀)) :=
      (hFi_cont.tendsto.comp (hx.comp hφ_mono.tendsto_atTop)).sub (hF_cont.tendsto.comp hx_sub)
    have hne0 : F_seq i x₀ - F_map x₀ ≠ 0 := sub_ne_zero.mpr hi
    have hev : ∀ᶠ n in atTop, F_seq i (x (φ n)) - F_map (x (φ n)) ≠ 0 :=
      hdiff_lim.eventually_ne hne0
    have hw_ev : ∀ᶠ n in atTop, w (φ n) i = 0 := by
      filter_upwards [hev] with n hn
      exact hws (φ n) i (by simp [mem_activeIndices, sub_ne_zero.mp hn])
    exact tendsto_nhds_unique ((continuous_apply i).continuousAt.tendsto.comp hφ_lim)
      (tendsto_const_nhds.congr' (hw_ev.mono fun _ h ↦ h.symm))
  have hV_eq : ∑ i : Fin r, w₀ i • F'_seq i x₀ = V₀ := by
    have hsum_lim : Tendsto (fun n ↦ ∑ i : Fin r, w (φ n) i • F'_seq i (x (φ n))) atTop
        (𝓝 (∑ i : Fin r, w₀ i • F'_seq i x₀)) := by
      refine tendsto_finset_sum_univ fun i ↦ ?_
      have hwi : Tendsto (fun n ↦ w (φ n) i) atTop (𝓝 (w₀ i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hφ_lim
      have hF'i : Tendsto (fun n ↦ F'_seq i (x (φ n))) atTop (𝓝 (F'_seq i x₀)) := by
        have hcont : ContinuousAt (F'_seq i) x₀ := (hF'c i x₀ hx₀U).continuousAt (hUo.mem_nhds hx₀U)
        exact hcont.tendsto.comp (hx.comp hφ_mono.tendsto_atTop)
      exact hwi.smul hF'i
    exact tendsto_nhds_unique
      (hsum_lim.congr fun n ↦ hwV (φ n))
      (hVlim.comp hφ_mono.tendsto_atTop)
  rw [selectionDeriv_def, mem_convexHull_finset_iff]
  exact ⟨w₀, hw₀_nonneg, hw₀_supp, hw₀_sum, hV_eq⟩

private lemma locallyLipschitzOn_selection {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    {U : Set E} (hUo : IsOpen U) {F_seq : Fin r → E → F}
    {F'_seq : Fin r → E → (E →L[ℝ] F)} {F_map : E → F}
    (hSel : IsContinuousSelection U F_seq F_map)
    (hF' : ∀ i : Fin r, ∀ x ∈ U, HasFDerivAt (F_seq i) (F'_seq i x) x)
    (hF'c : ∀ i : Fin r, ContinuousOn (F'_seq i) U) :
    LocallyLipschitzOn U F_map := by
  classical
  intro x hxU
  obtain ⟨ρ, hρ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hUo x hxU
  set r2 : ℝ := ρ / 2
  have hr2_pos : 0 < r2 := half_pos hρ_pos
  set B : Set E := Metric.closedBall x r2
  set B₀ : Set E := Metric.ball x r2
  have hB_sub : B ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hρ_pos)).trans hball_sub
  have hB₀_sub : B₀ ⊆ B := Metric.ball_subset_closedBall
  have hB_compact : IsCompact B := isCompact_closedBall x r2
  have hB₀_convex : Convex ℝ B₀ := convex_ball x r2
  have hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : Fin r) (y : E), y ∈ B → ‖F'_seq i y‖ ≤ K := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exact ⟨0, le_rfl, fun i ↦ Fin.elim0 i⟩
    · have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty :=
        ⟨⟨0, hrpos⟩, Finset.mem_univ _⟩
      have hci : ∀ i : Fin r, ∃ Ki : ℝ, 0 ≤ Ki ∧ ∀ y ∈ B, ‖F'_seq i y‖ ≤ Ki := by
        intro i
        obtain ⟨y₀, _, hy₀_max⟩ := hB_compact.exists_isMaxOn
          ⟨x, Metric.mem_closedBall_self hr2_pos.le⟩
          ((continuous_norm.comp_continuousOn (hF'c i)).mono hB_sub)
        refine ⟨‖F'_seq i y₀‖, norm_nonneg _, fun y hy ↦ hy₀_max hy⟩
      choose Ki hKi0 hKi using hci
      refine ⟨Finset.univ.sup' huniv_ne Ki, ?_, fun i y hy ↦ ?_⟩
      · obtain ⟨i₀, hi₀⟩ := huniv_ne
        exact (hKi0 i₀).trans (Finset.le_sup' Ki hi₀)
      · exact (hKi i y hy).trans (Finset.le_sup' Ki (Finset.mem_univ i))
  obtain ⟨K, hK0, hK⟩ := hbound
  have hLip_piece : ∀ (i : Fin r) (y z : E), y ∈ B₀ → z ∈ B₀ →
      ‖F_seq i z - F_seq i y‖ ≤ K * ‖z - y‖ := by
    intro i y z hy hz
    have hdiff : ∀ u ∈ B₀, DifferentiableWithinAt ℝ (F_seq i) B₀ u := fun u hu ↦
      (hF' i u (hB_sub (hB₀_sub hu))).differentiableAt.differentiableWithinAt
    have hnorm_fd : ∀ u ∈ B₀, ‖fderivWithin ℝ (F_seq i) B₀ u‖ ≤ K := by
      intro u hu
      rw [(hF' i u (hB_sub (hB₀_sub hu))).hasFDerivWithinAt.fderivWithin
        (Metric.isOpen_ball.uniqueDiffWithinAt hu)]
      exact hK i u (hB₀_sub hu)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hK0, dist_eq_norm] using
      hB₀_convex.norm_image_sub_le_of_norm_fderivWithin_le hdiff hnorm_fd hy hz
  refine ⟨⟨K, hK0⟩, B₀, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr2_pos), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun z hz y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖F_map z - F_map y‖ ≤ K * ‖z - y‖
  let seg : ℝ → E := fun s ↦ (1 - s) • y + s • z
  have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, seg s ∈ B₀ := fun s hs ↦
    hB₀_convex hy hz (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hseg_sub : ∀ s t : ℝ, seg s - seg t = (s - t) • (z - y) := fun s t ↦ by
    simp only [seg]
    module
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | ‖F_map (seg s) - F_map y‖ ≤ K * s * ‖z - y‖}
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    have hseg0 : seg 0 = y := by simp [seg]
    simp [hseg0]
  have hS_closed : IsClosed S := by
    have hcont_Fseg : ContinuousOn (fun s ↦ F_map (seg s)) (Set.Icc (0 : ℝ) 1) :=
      (hSel.1.mono (hB₀_sub.trans hB_sub)).comp hseg_cont.continuousOn hseg_mem
    have hcont_lhs : ContinuousOn (fun s ↦ ‖F_map (seg s) - F_map y‖) (Set.Icc (0 : ℝ) 1) :=
      (hcont_Fseg.sub continuousOn_const).norm
    have hcont_rhs : ContinuousOn (fun s : ℝ ↦ K * s * ‖z - y‖) (Set.Icc (0 : ℝ) 1) :=
      ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
    exact isClosed_Icc.isClosed_le hcont_lhs hcont_rhs
  have hS_bdd : BddAbove S := ⟨1, fun _ hs ↦ hs.1.2⟩
  set sStar : ℝ := sSup S
  have hsStar_mem : sStar ∈ S := hS_closed.csSup_mem ⟨0, h0_mem⟩ hS_bdd
  have hsStar_eq : sStar = 1 := by
    by_contra hne
    have hsStar_lt : sStar < 1 := lt_of_le_of_ne hsStar_mem.1.2 hne
    set xStar : E := seg sStar
    let bad : Finset (Fin r) := Finset.univ.filter fun i ↦ F_seq i xStar ≠ F_map xStar
    have hstep_pos : ∃ δ : ℝ, 0 < δ ∧
        ∀ i ∈ bad, ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - sStar| < δ → F_seq i (seg s) ≠ F_map (seg s) := by
      have hi_delta : ∀ i : Fin r, i ∈ bad →
          ∃ δi > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - sStar| < δi →
            F_seq i (seg s) ≠ F_map (seg s) := by
        intro i hi
        have hne_i : F_seq i xStar ≠ F_map xStar := (Finset.mem_filter.mp hi).2
        have hFi_cont : ContinuousOn (F_seq i) U := fun u hu ↦
          (hF' i u hu).continuousAt.continuousWithinAt
        have hcont1 : ContinuousOn (fun s ↦ F_seq i (seg s)) (Set.Icc (0 : ℝ) 1) :=
          (hFi_cont.mono (hB₀_sub.trans hB_sub)).comp hseg_cont.continuousOn hseg_mem
        have hcont2 : ContinuousOn (fun s ↦ F_map (seg s)) (Set.Icc (0 : ℝ) 1) :=
          (hSel.1.mono (hB₀_sub.trans hB_sub)).comp hseg_cont.continuousOn hseg_mem
        have hcont_sub : ContinuousWithinAt (fun s ↦ F_seq i (seg s) - F_map (seg s))
            (Set.Icc (0 : ℝ) 1) sStar :=
          (hcont1 sStar hsStar_mem.1).sub (hcont2 sStar hsStar_mem.1)
        obtain ⟨δi, hδi_pos, hδi⟩ := Metric.continuousWithinAt_iff.mp hcont_sub
          ‖F_seq i xStar - F_map xStar‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hne_i))
        refine ⟨δi, hδi_pos, fun s hs hlt heq ↦ ?_⟩
        have hdist : dist (F_seq i (seg s) - F_map (seg s)) (F_seq i xStar - F_map xStar) <
            ‖F_seq i xStar - F_map xStar‖ :=
          hδi hs (by simpa [Real.dist_eq] using hlt)
        rw [heq, sub_self, dist_zero_left] at hdist
        exact lt_irrefl _ hdist
      by_cases hbad : bad.Nonempty
      · choose δi hδi_pos hδi using hi_delta
        let δvals : Finset ℝ := bad.attach.image fun i ↦ δi i.1 i.2
        have hδvals_ne : δvals.Nonempty := by
          obtain ⟨i₀, hi₀⟩ := hbad
          exact ⟨δi i₀ hi₀, Finset.mem_image.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_attach _ _, rfl⟩⟩
        refine ⟨δvals.min' hδvals_ne, ?_, fun i hi s hs hlt ↦ ?_⟩
        · rw [Finset.lt_min'_iff]
          intro r hr
          obtain ⟨⟨i₀, hi₀⟩, _, rfl⟩ := Finset.mem_image.mp hr
          exact hδi_pos i₀ hi₀
        · have hle : δvals.min' hδvals_ne ≤ δi i hi :=
            Finset.min'_le _ _ (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
          exact hδi i hi s hs (hlt.trans_le hle)
      · rw [Finset.not_nonempty_iff_eq_empty] at hbad
        exact ⟨1, zero_lt_one, fun i hi ↦
          False.elim (by rw [hbad] at hi; exact Finset.notMem_empty _ hi)⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := hstep_pos
    set s₁ : ℝ := min 1 (sStar + δ / 2)
    have hsStar_lt_s₁ : sStar < s₁ := lt_min hsStar_lt (by linarith)
    have hs₁_mem_Icc : s₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hsStar_mem.1.1.trans hsStar_lt_s₁.le, min_le_left _ _⟩
    have hs₁_dist : |s₁ - sStar| < δ := by
      have hnonneg : 0 ≤ s₁ - sStar := sub_nonneg.mpr hsStar_lt_s₁.le
      have hle : s₁ - sStar ≤ δ / 2 := by linarith [min_le_right (1 : ℝ) (sStar + δ / 2)]
      rw [abs_of_nonneg hnonneg]
      linarith
    obtain ⟨j, hj₁⟩ := hSel.2 (seg s₁) (hB_sub (hB₀_sub (hseg_mem s₁ hs₁_mem_Icc)))
    have hjStar : F_seq j xStar = F_map xStar := by
      by_contra hj_ne
      have hj_bad : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
      exact hδ j hj_bad s₁ hs₁_mem_Icc hs₁_dist hj₁
    have hnorm_step : ‖F_map (seg s₁) - F_map (seg sStar)‖ ≤ K * (s₁ - sStar) * ‖z - y‖ := by
      rw [← hj₁, ← hjStar]
      have h1 := hLip_piece j (seg sStar) (seg s₁)
        (hseg_mem sStar hsStar_mem.1) (hseg_mem s₁ hs₁_mem_Icc)
      rw [hseg_sub s₁ sStar, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hsStar_lt_s₁.le)] at h1
      linarith
    have hs₁_in_S : s₁ ∈ S := by
      refine ⟨hs₁_mem_Icc, ?_⟩
      calc ‖F_map (seg s₁) - F_map y‖
          = ‖(F_map (seg s₁) - F_map (seg sStar)) + (F_map (seg sStar) - F_map y)‖ := by
              congr 1; abel
        _ ≤ ‖F_map (seg s₁) - F_map (seg sStar)‖ + ‖F_map (seg sStar) - F_map y‖ := norm_add_le _ _
        _ ≤ K * (s₁ - sStar) * ‖z - y‖ + K * sStar * ‖z - y‖ :=
            add_le_add hnorm_step hsStar_mem.2
        _ = K * s₁ * ‖z - y‖ := by ring
    exact not_lt_of_ge (le_csSup hS_bdd hs₁_in_S) hsStar_lt_s₁
  have h1_mem : (1 : ℝ) ∈ S := hsStar_eq ▸ hsStar_mem
  have hseg1 : seg 1 = z := by simp [seg]
  have hres := h1_mem.2
  rw [hseg1, mul_one] at hres
  exact hres

private lemma countable_isolated_points_real (S : Set ℝ) :
    ({t ∈ S | ∃ ε > 0, ∀ s ∈ S, dist s t < ε → s = t}).Countable := by
  let Iso : Set ℝ := {t ∈ S | ∃ ε > 0, ∀ s ∈ S, dist s t < ε → s = t}
  have hrat : ∀ t : Iso, ∃ q : ℚ × ℚ, (q.1 : ℝ) < t.1 ∧ t.1 < (q.2 : ℝ) ∧
      ∀ s ∈ S, (q.1 : ℝ) < s → s < (q.2 : ℝ) → s = t.1 := by
    rintro ⟨t, _, ε, hε_pos, hε⟩
    obtain ⟨q₁, _, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self t hε_pos)
    obtain ⟨q₂, hq₂_lo, _⟩ := exists_rat_btwn (lt_add_of_pos_right t hε_pos)
    refine ⟨(q₁, q₂), hq₁_hi, hq₂_lo, fun s hs h1 h2 ↦ hε s hs ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  choose φ hφ₁ hφ₂ hφ_uniq using hrat
  have hφ_inj : Function.Injective φ := by
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    have h1 : (φ ⟨t₁, ht₁⟩).1 = (φ ⟨t₂, ht₂⟩).1 := congrArg Prod.fst heq
    have h2 : (φ ⟨t₁, ht₁⟩).2 = (φ ⟨t₂, ht₂⟩).2 := congrArg Prod.snd heq
    have ht₂_lo : ((φ ⟨t₁, ht₁⟩).1 : ℝ) < t₂ := h1 ▸ hφ₁ ⟨t₂, ht₂⟩
    have ht₂_hi : t₂ < ((φ ⟨t₁, ht₁⟩).2 : ℝ) := h2 ▸ hφ₂ ⟨t₂, ht₂⟩
    exact Subtype.ext (hφ_uniq ⟨t₁, ht₁⟩ t₂ ht₂.1 ht₂_lo ht₂_hi).symm
  exact Set.countable_iff_exists_injective.mpr
    ⟨fun t ↦ Encodable.encode (φ t), Encodable.encode_injective.comp hφ_inj⟩

/-- **Theorem `thm:20240129a` (Part 2 — Path Differentiability of Continuous Selections)**:
If `F_map : E → F` is a continuous selection on an open set `U` of `C¹` mappings `F_1, ..., F_r`,
then `selectionDeriv F_seq F'_seq F_map` is a conservative derivative of `F_map` on `U`. -/
theorem isConservativeDeriv_selectionDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {r : ℕ} {U : Set E} (hUo : IsOpen U) {F_seq : Fin r → E → F}
    {F'_seq : Fin r → E → (E →L[ℝ] F)} {F_map : E → F}
    (hSel : IsContinuousSelection U F_seq F_map)
    (hF' : ∀ i : Fin r, ∀ x ∈ U, HasFDerivAt (F_seq i) (F'_seq i x) x)
    (hF'c : ∀ i : Fin r, ContinuousOn (F'_seq i) U) :
    IsConservativeDeriv U F_map (selectionDeriv F_seq F'_seq F_map) := by
  have hLocLip : LocallyLipschitzOn U F_map :=
    locallyLipschitzOn_selection hUo hSel hF' hF'c
  refine ⟨hUo, hLocLip, hasClosedGraphOn_selectionDeriv hUo hSel hF' hF'c,
    fun x hx ↦ ⟨nonempty_selectionDeriv F'_seq hSel hx,
      isCompact_selectionDeriv F_seq F'_seq F_map x⟩,
    ?_⟩
  intro γ hγ hγU
  have hγU' : MapsTo γ (uIcc (0 : ℝ) 1) U := by
    rw [uIcc_of_le zero_le_one]
    exact hγU
  have hFγ : AbsolutelyContinuousOnInterval (F_map ∘ γ) 0 1 :=
    hLocLip.comp_absolutelyContinuousOnInterval hγU' hγ
  have hae_γ : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Icc (0 : ℝ) 1 → DifferentiableAt ℝ γ t := by
    simpa only [uIcc_of_le zero_le_one] using hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hae_Fγ : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.Icc (0 : ℝ) 1 → DifferentiableAt ℝ (F_map ∘ γ) t := by
    simpa only [uIcc_of_le zero_le_one] using hFγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  let A : Fin r → Set ℝ := fun i ↦ {t ∈ Set.Icc (0 : ℝ) 1 | F_seq i (γ t) = F_map (γ t)}
  let Iso : Fin r → Set ℝ := fun i ↦
    {t ∈ A i | ∃ ε > 0, ∀ s ∈ A i, dist s t < ε → s = t}
  have hIso_null : MeasureTheory.volume (⋃ i : Fin r, Iso i) = 0 :=
    measure_iUnion_null fun i ↦ (countable_isolated_points_real (A i)).measure_zero _
  have hae_not_iso : ∀ᵐ t ∂MeasureTheory.volume, t ∉ ⋃ i : Fin r, Iso i := by
    rw [ae_iff]
    convert hIso_null using 2
    ext t
    simp
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hae_γ, hae_Fγ, hae_not_iso] with t htγ htFγ htIso htIcc
  have hdiff_γ : DifferentiableAt ℝ γ t := htγ htIcc
  have hdiff_Fγ : DifferentiableAt ℝ (F_map ∘ γ) t := htFγ htIcc
  set v : E := deriv γ t
  set w : F := deriv (F_map ∘ γ) t
  have hv : HasDerivAt γ v t := hdiff_γ.hasDerivAt
  have hw : HasDerivAt (F_map ∘ γ) w t := hdiff_Fγ.hasDerivAt
  refine ⟨v, hv, fun V hV ↦ ?_⟩
  have hactive_eq : ∀ i ∈ activeIndices F_seq F_map (γ t), F'_seq i (γ t) v = w := by
    intro i hi
    rw [mem_activeIndices] at hi
    have htA : t ∈ A i := ⟨htIcc, hi⟩
    have ht_not_iso : t ∉ Iso i := fun h ↦ htIso (Set.mem_iUnion.mpr ⟨i, h⟩)
    have hnoniso : ∀ ε > 0, ∃ s ∈ A i, dist s t < ε ∧ s ≠ t := by
      intro ε hε
      by_contra hnone
      push Not at hnone
      exact ht_not_iso ⟨htA, ε, hε, fun s hs hlt ↦ hnone s hs hlt⟩
    have hseq_ex : ∀ n : ℕ, ∃ s ∈ A i, dist s t < 1 / ((n : ℝ) + 1) ∧ s ≠ t :=
      fun n ↦ hnoniso (1 / ((n : ℝ) + 1)) (by positivity)
    choose s hsA hs_dist hs_ne using hseq_ex
    have hs_tendsto : Tendsto s atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ (hs_dist n).trans_le ?_⟩
      have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
    have hs_within : Tendsto s atTop (𝓝[≠] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hs_tendsto, Filter.Eventually.of_forall hs_ne⟩
    have hFi_deriv : HasDerivAt (F_seq i ∘ γ) (F'_seq i (γ t) v) t :=
      (hF' i (γ t) (hγU t htIcc)).comp_hasDerivAt t hv
    have hslope1 : Tendsto (fun u : ℝ ↦ (u - t)⁻¹ • (F_seq i (γ u) - F_seq i (γ t)))
        (𝓝[≠] t) (𝓝 (F'_seq i (γ t) v)) :=
      (hasDerivAt_iff_tendsto_slope.mp hFi_deriv).congr fun u ↦ by
        simp [slope_def_module]
    have hslope2 : Tendsto (fun u : ℝ ↦ (u - t)⁻¹ • (F_map (γ u) - F_map (γ t)))
        (𝓝[≠] t) (𝓝 w) :=
      (hasDerivAt_iff_tendsto_slope.mp hw).congr fun u ↦ by
        simp [slope_def_module]
    have hlim_eq : Tendsto (fun n ↦ (s n - t)⁻¹ • (F_seq i (γ (s n)) - F_seq i (γ t)))
        atTop (𝓝 w) :=
      (hslope2.comp hs_within).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [(hsA n).2, hi]
    exact tendsto_nhds_unique (hslope1.comp hs_within) hlim_eq
  rw [selectionDeriv_def, mem_convexHull_finset_iff] at hV
  obtain ⟨α, _, hα_supp, hα_sum, hα_eq⟩ := hV
  have hVv : V v = w := by
    rw [← hα_eq, sum_apply]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin r)),
        (α i • F'_seq i (γ t)) v = α i • w := by
      intro i _
      rw [smul_apply]
      by_cases hi : i ∈ activeIndices F_seq F_map (γ t)
      · rw [hactive_eq i hi]
      · rw [hα_supp i hi, zero_smul, zero_smul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hα_sum, one_smul]
  rw [hVv]
  exact hw

/-- `selectionDeriv F_seq F'_seq F_map` is locally bounded on `U` when each `F'_seq i` is
continuous on `U`. -/
theorem locallyBoundedOn_selectionDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    {U : Set E} (hUo : IsOpen U) {F_seq : Fin r → E → F}
    {F'_seq : Fin r → E → (E →L[ℝ] F)} {F_map : E → F}
    (hF'c : ∀ i : Fin r, ContinuousOn (F'_seq i) U) :
    LocallyBoundedOn U (selectionDeriv F_seq F'_seq F_map) := by
  classical
  intro x hxU
  obtain ⟨ρ, hρ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hUo x hxU
  set r2 : ℝ := ρ / 2
  have hr2_pos : 0 < r2 := half_pos hρ_pos
  set B : Set E := Metric.closedBall x r2
  have hB_sub : B ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hρ_pos)).trans hball_sub
  have hB_compact : IsCompact B := isCompact_closedBall x r2
  have hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : Fin r) (y : E), y ∈ B → ‖F'_seq i y‖ ≤ K := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exact ⟨0, le_rfl, fun i ↦ Fin.elim0 i⟩
    · have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty :=
        ⟨⟨0, hrpos⟩, Finset.mem_univ _⟩
      have hci : ∀ i : Fin r, ∃ Ki : ℝ, 0 ≤ Ki ∧ ∀ y ∈ B, ‖F'_seq i y‖ ≤ Ki := by
        intro i
        obtain ⟨y₀, _, hy₀_max⟩ := hB_compact.exists_isMaxOn
          ⟨x, Metric.mem_closedBall_self hr2_pos.le⟩
          ((continuous_norm.comp_continuousOn (hF'c i)).mono hB_sub)
        refine ⟨‖F'_seq i y₀‖, norm_nonneg _, fun y hy ↦ hy₀_max hy⟩
      choose Ki hKi0 hKi using hci
      refine ⟨Finset.univ.sup' huniv_ne Ki, ?_, fun i y hy ↦ ?_⟩
      · obtain ⟨i₀, hi₀⟩ := huniv_ne
        exact (hKi0 i₀).trans (Finset.le_sup' Ki hi₀)
      · exact (hKi i y hy).trans (Finset.le_sup' Ki (Finset.mem_univ i))
  obtain ⟨K, _, hK⟩ := hbound
  refine ⟨r2, hr2_pos, K, fun y _ hy_dist V hV ↦ ?_⟩
  have hyB : y ∈ B := Metric.mem_closedBall.mpr hy_dist.le
  rw [selectionDeriv_def, mem_convexHull_finset_iff] at hV
  obtain ⟨α, hα0, _, hα_sum, hα_eq⟩ := hV
  rw [← hα_eq]
  calc ‖∑ i : Fin r, α i • F'_seq i y‖
      ≤ ∑ i : Fin r, ‖α i • F'_seq i y‖ := norm_sum_le _ _
    _ = ∑ i : Fin r, α i * ‖F'_seq i y‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hα0 i)]
    _ ≤ ∑ i : Fin r, α i * K :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hK i y hyB) (hα0 i)
    _ = K := by rw [← Finset.sum_mul, hα_sum, one_mul]

/-! ### O-Minimal Definability Equivalence (`thm:20240129a`, Part 1) -/

/-- A map `F : Euc p → Euc d` is definable on `U ⊆ Euc p` in an o-minimal structure `D` if its
coordinate representation `(eucEquiv p) '' U → (Fin d → ℝ)` is `D`-definable. -/
def IsDefinableEucMap (D : Real.OMinimalStructure) {p d : ℕ}
    (U : Set (Euc p)) (F : Euc p → Euc d) : Prop :=
  D.IsDefinableMap ((eucEquiv p) '' U) (fun x ↦ eucEquiv d (F ((eucEquiv p).symm x)))

lemma isDefinableEucMap_def (D : Real.OMinimalStructure) {p d : ℕ}
    (U : Set (Euc p)) (F : Euc p → Euc d) :
    IsDefinableEucMap D U F =
      D.IsDefinableMap ((eucEquiv p) '' U) (fun x ↦ eucEquiv d (F ((eucEquiv p).symm x))) := rfl

/-- A map `F : EucSum p₁ p₂ → Euc d` is definable on `U ⊆ EucSum p₁ p₂` in `D` if its
isometric direct-sum representation on `Euc (p₁ + p₂)` is `D`-definable. -/
def IsDefinableEucSumMap (D : Real.OMinimalStructure) {p₁ p₂ d : ℕ}
    (U : Set (EucSum p₁ p₂)) (F : EucSum p₁ p₂ → Euc d) : Prop :=
  IsDefinableEucMap D ((eucSumEquiv p₁ p₂) '' U)
    (fun z ↦ F ((eucSumEquiv p₁ p₂).symm z))

lemma isDefinableEucSumMap_def (D : Real.OMinimalStructure) {p₁ p₂ d : ℕ}
    (U : Set (EucSum p₁ p₂)) (F : EucSum p₁ p₂ → Euc d) :
    IsDefinableEucSumMap D U F =
      IsDefinableEucMap D ((eucSumEquiv p₁ p₂) '' U)
        (fun z ↦ F ((eucSumEquiv p₁ p₂).symm z)) := rfl

/-- Graph definability of the active-index set-valued mapping $I_F \colon U \rightrightarrows [r]$
in `Fin (p + 1) → ℝ`. -/
def HasDefinableActiveIndices (D : Real.OMinimalStructure) {p d r : ℕ}
    (U : Set (Euc p)) (F_seq : Fin r → Euc p → Euc d) (F : Euc p → Euc d) : Prop :=
  D.IsDefinable {z : Fin (p + 1) → ℝ |
    Fin.init z ∈ (eucEquiv p) '' U ∧
      ∃ i : Fin r, z (Fin.last p) = (i : ℝ) ∧
        i ∈ activeIndices F_seq F ((eucEquiv p).symm (Fin.init z))}

/-- **Theorem `thm:20240129a` (Part 1 — Definability Equivalence)**:
Let `F : U → Euc d` be a continuous selection of `D`-definable mappings `F_1, ..., F_r` on a
`D`-definable domain `U`. Then `F` is `D`-definable on `U` if and only if its active-index mapping
`I_F` is `D`-definable. -/
theorem isDefinableMap_iff_isDefinable_activeIndices
    (D : Real.OMinimalStructure) {p d r : ℕ}
    {U : Set (Euc p)} (hU : D.IsDefinable ((eucEquiv p) '' U))
    {F_seq : Fin r → Euc p → Euc d} {F : Euc p → Euc d}
    (hSel : IsContinuousSelection U F_seq F)
    (hF_seq : ∀ i : Fin r, IsDefinableEucMap D U (F_seq i)) :
    IsDefinableEucMap D U F ↔ HasDefinableActiveIndices D U F_seq F := by
  let U' : Set (Fin p → ℝ) := (eucEquiv p) '' U
  let A : Fin r → Set (Fin p → ℝ) := fun i ↦
    {x ∈ U' | F_seq i ((eucEquiv p).symm x) = F ((eucEquiv p).symm x)}
  have hA_iff_active :
      HasDefinableActiveIndices D U F_seq F ↔ ∀ i : Fin r, D.IsDefinable (A i) := by
    constructor
    · intro hG i
      have hslice : D.IsDefinable {z : Fin (p + 1) → ℝ |
          (Fin.init z ∈ U' ∧ ∃ j : Fin r, z (Fin.last p) = (j : ℝ) ∧
            j ∈ activeIndices F_seq F ((eucEquiv p).symm (Fin.init z))) ∧
          z (Fin.last p) = (i : ℝ)} :=
        hG.inter (IsDefinable.coord_eq_const D (Fin.last p) (i : ℝ))
      refine hslice.exists_snoc.of_eq (Set.ext fun x ↦ ?_)
      simp only [A, U', mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, mem_activeIndices]
      constructor
      · rintro ⟨t, ⟨hxU, j, htj, hj_eq⟩, rfl⟩
        have hji : j = i := Fin.ext (Nat.cast_injective htj.symm)
        exact ⟨hxU, hji ▸ hj_eq⟩
      · rintro ⟨hxU, hi_eq⟩
        exact ⟨(i : ℝ), ⟨hxU, i, rfl, hi_eq⟩, rfl⟩
    · intro hA
      have hunion : D.IsDefinable (⋃ i : Fin r,
          {z : Fin (p + 1) → ℝ | Fin.init z ∈ A i ∧ z (Fin.last p) = (i : ℝ)}) :=
        IsDefinable.iUnion_fin fun i ↦
          (hA i).preimage_init.inter (IsDefinable.coord_eq_const D (Fin.last p) (i : ℝ))
      refine hunion.of_eq (Set.ext fun z ↦ ?_)
      simp only [A, U', Set.mem_iUnion, mem_ofPred_eq, mem_activeIndices]
      constructor
      · rintro ⟨i, ⟨hxU, hi_eq⟩, hzi⟩
        exact ⟨hxU, i, hzi, hi_eq⟩
      · rintro ⟨hxU, i, hzi, hi_eq⟩
        exact ⟨i, ⟨hxU, hi_eq⟩, hzi⟩
  rw [hA_iff_active]
  constructor
  · intro hF i
    have hcoord : ∀ j : Fin d, D.IsDefinable
        {x ∈ U' | eucEquiv d (F_seq i ((eucEquiv p).symm x)) j =
          eucEquiv d (F ((eucEquiv p).symm x)) j} :=
      fun j ↦ IsDefinable.eq_fun ((hF_seq i).2 j) (hF.2 j)
    refine (hU.inter (IsDefinable.iInter_fin hcoord)).of_eq (Set.ext fun x ↦ ?_)
    simp only [A, U', Set.mem_inter_iff, Set.mem_iInter, mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨hx.1, (eucEquiv d).injective (funext fun j ↦ (hx.2 j).2)⟩
    · intro hx
      exact ⟨hx.1, fun j ↦ ⟨hx.1, congrArg (fun v ↦ eucEquiv d v j) hx.2⟩⟩
  · intro hA
    refine ⟨hU, fun j ↦ ?_⟩
    rw [isDefinableFun_iff]
    have hunion : D.IsDefinable (⋃ i : Fin r,
        {z : Fin (p + 1) → ℝ | Fin.init z ∈ A i ∧
          z (Fin.last p) = eucEquiv d (F_seq i ((eucEquiv p).symm (Fin.init z))) j}) :=
      IsDefinable.iUnion_fin fun i ↦
        ((hF_seq i).2 j).mono (hA i) (fun _ hx ↦ hx.1)
    refine hunion.of_eq (Set.ext fun z ↦ ?_)
    simp only [A, U', Set.mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨i, ⟨hxU, hi_eq⟩, hval⟩
      exact ⟨hxU, hval.trans (congrArg (fun v ↦ eucEquiv d v j) hi_eq)⟩
    · rintro ⟨hxU, hval⟩
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := hxU
      obtain ⟨i, hi_eq⟩ := hSel.2 x₀ hx₀
      have hsymm : (eucEquiv p).symm (Fin.init z) = x₀ := by
        rw [← hx₀_eq, ContinuousLinearEquiv.symm_apply_apply]
      refine ⟨i, ⟨⟨x₀, hx₀, hx₀_eq⟩, ?_⟩, ?_⟩
      · rw [hsymm, hi_eq]
      · rw [hsymm, hi_eq, ← hsymm]
        exact hval

/-! ### Active-Index Radius Stability (`thm:20240130a`) and Global Excess Bound (`lm:glolip`) -/

/-- For any continuous selection `F_map` of continuous functions `F_1, ..., F_r` on `U` and any
`x ∈ U`, there exists a radius `R_x > 0` such that `activeIndices x' ⊆ activeIndices x` whenever
`x' ∈ U` and `‖x' - x‖ ≤ R_x`. -/
theorem exists_radius_activeIndices_subset {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {r : ℕ}
    {U : Set E} {F_seq : Fin r → E → F} {F_map : E → F}
    (hSel : IsContinuousSelection U F_seq F_map)
    (hF_cont : ∀ i : Fin r, ContinuousOn (F_seq i) U)
    {x : E} (hx : x ∈ U) :
    ∃ R_x > 0, ∀ x' ∈ U, ‖x' - x‖ ≤ R_x →
      activeIndices F_seq F_map x' ⊆ activeIndices F_seq F_map x := by
  classical
  let bad : Finset (Fin r) := Finset.univ.filter fun i ↦ F_seq i x ≠ F_map x
  have hi_rad : ∀ i : Fin r, i ∈ bad →
      ∃ ri > 0, ∀ x' ∈ U, ‖x' - x‖ ≤ ri → F_seq i x' ≠ F_map x' := by
    intro i hi
    have hne : F_seq i x ≠ F_map x := (Finset.mem_filter.mp hi).2
    have hsub_cont : ContinuousWithinAt (fun y ↦ F_seq i y - F_map y) U x :=
      (hF_cont i x hx).sub (hSel.1 x hx)
    obtain ⟨δi, hδi_pos, hδi⟩ := Metric.continuousWithinAt_iff.mp hsub_cont
      ‖F_seq i x - F_map x‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    refine ⟨δi / 2, half_pos hδi_pos, fun x' hx' hle heq ↦ ?_⟩
    have hdist_lt : dist x' x < δi := by
      rw [dist_eq_norm]
      linarith
    have hfd := hδi hx' hdist_lt
    rw [heq, sub_self, dist_zero_left] at hfd
    exact lt_irrefl _ hfd
  by_cases hbad : bad.Nonempty
  · choose ri hri_pos hri using hi_rad
    let rvals : Finset ℝ := bad.attach.image fun i ↦ ri i.1 i.2
    have hrvals_ne : rvals.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hbad
      exact ⟨ri i₀ hi₀, Finset.mem_image.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_attach _ _, rfl⟩⟩
    refine ⟨rvals.min' hrvals_ne, ?_, fun x' hx' hle i hi' ↦ ?_⟩
    · refine (Finset.lt_min'_iff rvals hrvals_ne).mpr fun y hy ↦ ?_
      obtain ⟨⟨i₀, hi₀⟩, _, rfl⟩ := Finset.mem_image.mp hy
      exact hri_pos i₀ hi₀
    · by_contra hi
      have hibad : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hi⟩
      have hmin_le : rvals.min' hrvals_ne ≤ ri i hibad :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨⟨i, hibad⟩, Finset.mem_attach _ _, rfl⟩)
      exact hri i hibad x' hx' (hle.trans hmin_le) (mem_activeIndices.mp hi')
  · rw [Finset.not_nonempty_iff_eq_empty] at hbad
    refine ⟨1, zero_lt_one, fun x' _ _ i _ ↦ ?_⟩
    by_contra hi
    have hibad : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hi⟩
    rw [hbad] at hibad
    exact Finset.notMem_empty _ hibad

/-- **Theorem `thm:20240130a`**: For any continuous selection `F_map` of `L`-Lipschitz smooth
mappings `F_1, ..., F_r` on `U` (`0 ≤ L`) and any `x ∈ U`, there exists `R_x > 0` such that
`excess (D_F^s x') (D_F^s x) ≤ L * ‖x' - x‖` for all `x' ∈ U` with `‖x' - x‖ ≤ R_x`. -/
theorem exists_radius_excess_selectionDeriv_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    {U : Set E} {F_seq : Fin r → E → F}
    {F'_seq : Fin r → E → (E →L[ℝ] F)} {F_map : E → F} {L : ℝ}
    (hL : 0 ≤ L) (hSel : IsContinuousSelection U F_seq F_map)
    (hF' : ∀ i : Fin r, ∀ x ∈ U, HasFDerivAt (F_seq i) (F'_seq i x) x)
    (hLip : ∀ i : Fin r, ∀ x ∈ U, ∀ y ∈ U, ‖F'_seq i x - F'_seq i y‖ ≤ L * ‖x - y‖)
    {x : E} (hx : x ∈ U) :
    ∃ R_x > 0, ∀ x' ∈ U, ‖x' - x‖ ≤ R_x →
      excess (selectionDeriv F_seq F'_seq F_map x') (selectionDeriv F_seq F'_seq F_map x) ≤
        L * ‖x' - x‖ := by
  have hF_cont : ∀ i : Fin r, ContinuousOn (F_seq i) U := fun i y hy ↦
    (hF' i y hy).continuousAt.continuousWithinAt
  obtain ⟨R_x, hR_pos, hsub⟩ := exists_radius_activeIndices_subset hSel hF_cont hx
  refine ⟨R_x, hR_pos, fun x' hx' hle ↦ ?_⟩
  refine excess_le_of_forall_exists (mul_nonneg hL (norm_nonneg (x' - x))) fun V hV ↦ ?_
  rw [selectionDeriv_def, mem_convexHull_finset_iff] at hV
  obtain ⟨α, hα0, hα_supp, hα_sum, hα_eq⟩ := hV
  let W : E →L[ℝ] F := ∑ i : Fin r, α i • F'_seq i x
  have hW_mem : W ∈ selectionDeriv F_seq F'_seq F_map x := by
    rw [selectionDeriv_def, mem_convexHull_finset_iff]
    exact ⟨α, hα0, fun i hi ↦ hα_supp i fun hi' ↦ hi (hsub x' hx' hle hi'), hα_sum, rfl⟩
  refine ⟨W, hW_mem, ?_⟩
  rw [dist_eq_norm, ← hα_eq, ← Finset.sum_sub_distrib]
  calc ‖∑ i : Fin r, (α i • F'_seq i x' - α i • F'_seq i x)‖
      ≤ ∑ i : Fin r, ‖α i • F'_seq i x' - α i • F'_seq i x‖ := norm_sum_le _ _
    _ = ∑ i : Fin r, α i * ‖F'_seq i x' - F'_seq i x‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hα0 i)]
    _ ≤ ∑ i : Fin r, α i * (L * ‖x' - x‖) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hLip i x' hx' x hx) (hα0 i)
    _ = L * ‖x' - x‖ := by
        rw [← Finset.sum_mul, hα_sum, one_mul]

/-- Local Jacobian jump constant
$M_x := \max_{i \in [r]} \min_{j \in I_F(x)} \lVert F'_i(x) - F'_j(x) \rVert$
at `x` (returning `0` if `I_F(x)` is empty). -/
noncomputable def localJumpConstant {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    (F_seq : Fin r → E → F) (F'_seq : Fin r → E → (E →L[ℝ] F))
    (F_map : E → F) (x : E) : ℝ :=
  if hI : (activeIndices F_seq F_map x).Nonempty then
    Finset.univ.sup' ⟨hI.choose, Finset.mem_univ _⟩ fun i ↦
      (activeIndices F_seq F_map x).inf' hI fun j ↦ ‖F'_seq i x - F'_seq j x‖
  else 0

lemma localJumpConstant_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    (F_seq : Fin r → E → F) (F'_seq : Fin r → E → (E →L[ℝ] F))
    (F_map : E → F) (x : E) :
    0 ≤ localJumpConstant F_seq F'_seq F_map x := by
  dsimp only [localJumpConstant]
  split_ifs with hI
  · obtain ⟨i₀, hi₀⟩ := hI
    have h1 : 0 ≤ (activeIndices F_seq F_map x).inf' ⟨i₀, hi₀⟩
        fun j ↦ ‖F'_seq i₀ x - F'_seq j x‖ :=
      (Finset.le_inf'_iff _ _).mpr fun j _ ↦ norm_nonneg _
    exact h1.trans (Finset.le_sup' (fun i ↦ (activeIndices F_seq F_map x).inf' ⟨i₀, hi₀⟩
      fun j ↦ ‖F'_seq i x - F'_seq j x‖) (Finset.mem_univ i₀))
  · exact le_rfl

/-- **Lemma `lm:glolip`**: For any continuous selection `F_map` of `L`-Lipschitz smooth mappings
`F_1, ..., F_r` on `U` (`0 ≤ L`) and any `x ∈ U`, there exists `R_x > 0` such that for all `x' ∈ U`,
$$\gap(D_F^s(x'), D_F^s(x)) \le L_x(x') \lVert x - x' \rVert,$$
where $L_x(x') = L$ if $\lVert x - x' \rVert \le R_x$ and $L_x(x') = L + M_x / R_x$ otherwise. -/
theorem glolip_selectionDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    {U : Set E} {F_seq : Fin r → E → F}
    {F'_seq : Fin r → E → (E →L[ℝ] F)} {F_map : E → F} {L : ℝ}
    (hL : 0 ≤ L) (hSel : IsContinuousSelection U F_seq F_map)
    (hF' : ∀ i : Fin r, ∀ x ∈ U, HasFDerivAt (F_seq i) (F'_seq i x) x)
    (hLip : ∀ i : Fin r, ∀ x ∈ U, ∀ y ∈ U, ‖F'_seq i x - F'_seq i y‖ ≤ L * ‖x - y‖)
    {x : E} (hx : x ∈ U) :
    ∃ R_x > 0, ∀ x' ∈ U,
      excess (selectionDeriv F_seq F'_seq F_map x') (selectionDeriv F_seq F'_seq F_map x) ≤
        (if ‖x - x'‖ ≤ R_x then L
          else L + localJumpConstant F_seq F'_seq F_map x / R_x) * ‖x - x'‖ := by
  obtain ⟨R_x, hR_pos, hR_bound⟩ :=
    exists_radius_excess_selectionDeriv_le hL hSel hF' hLip hx
  refine ⟨R_x, hR_pos, fun x' hx' ↦ ?_⟩
  rw [norm_sub_rev x x']
  by_cases hle : ‖x' - x‖ ≤ R_x
  · rw [ite_eq_left hle]
    exact hR_bound x' hx' hle
  · rw [ite_eq_right hle]
    have hgt : R_x < ‖x' - x‖ := lt_of_not_ge hle
    have hIx : (activeIndices F_seq F_map x).Nonempty := nonempty_activeIndices hSel hx
    set M_x : ℝ := localJumpConstant F_seq F'_seq F_map x
    have hM0 : 0 ≤ M_x := localJumpConstant_nonneg F_seq F'_seq F_map x
    have hglobal : excess (selectionDeriv F_seq F'_seq F_map x')
        (selectionDeriv F_seq F'_seq F_map x) ≤ M_x + L * ‖x' - x‖ := by
      refine excess_le_of_forall_exists
        (add_nonneg hM0 (mul_nonneg hL (norm_nonneg _))) fun V hV ↦ ?_
      rw [selectionDeriv_def, mem_convexHull_finset_iff] at hV
      obtain ⟨α, hα0, _, hα_sum, hα_eq⟩ := hV
      have hmin_ex : ∀ i : Fin r, ∃ j ∈ activeIndices F_seq F_map x,
          ‖F'_seq i x - F'_seq j x‖ ≤ M_x := by
        intro i
        obtain ⟨j, hj, hj_min⟩ := Finset.exists_min_image (activeIndices F_seq F_map x)
          (fun j ↦ ‖F'_seq i x - F'_seq j x‖) hIx
        refine ⟨j, hj, ?_⟩
        have hinf_eq : (activeIndices F_seq F_map x).inf' hIx
            (fun k ↦ ‖F'_seq i x - F'_seq k x‖) = ‖F'_seq i x - F'_seq j x‖ :=
          le_antisymm (Finset.inf'_le _ hj) ((Finset.le_inf'_iff _ _).mpr hj_min)
        have hsup_le : (activeIndices F_seq F_map x).inf' hIx
            (fun k ↦ ‖F'_seq i x - F'_seq k x‖) ≤ M_x := by
          dsimp only [M_x, localJumpConstant]
          rw [dite_eq_left hIx]
          exact Finset.le_sup' (fun i' ↦ (activeIndices F_seq F_map x).inf' hIx
            (fun k ↦ ‖F'_seq i' x - F'_seq k x‖)) (Finset.mem_univ i)
        exact hinf_eq.symm.trans_le hsup_le
      choose j_of hj_of hj_le using hmin_ex
      let W : E →L[ℝ] F := ∑ i : Fin r, α i • F'_seq (j_of i) x
      have hW_mem : W ∈ selectionDeriv F_seq F'_seq F_map x := by
        rw [selectionDeriv_def]
        exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hα0 i) hα_sum fun i _ ↦
          subset_convexHull ℝ _ (Set.mem_image_of_mem _ (hj_of i))
      refine ⟨W, hW_mem, ?_⟩
      rw [dist_eq_norm, ← hα_eq, ← Finset.sum_sub_distrib]
      calc ‖∑ i : Fin r, (α i • F'_seq i x' - α i • F'_seq (j_of i) x)‖
          ≤ ∑ i : Fin r, ‖α i • F'_seq i x' - α i • F'_seq (j_of i) x‖ := norm_sum_le _ _
        _ = ∑ i : Fin r, α i * ‖F'_seq i x' - F'_seq (j_of i) x‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hα0 i)]
        _ ≤ ∑ i : Fin r, α i * (M_x + L * ‖x' - x‖) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hα0 i)
            calc ‖F'_seq i x' - F'_seq (j_of i) x‖
                = ‖(F'_seq i x' - F'_seq i x) + (F'_seq i x - F'_seq (j_of i) x)‖ := by
                    congr 1; abel
              _ ≤ ‖F'_seq i x' - F'_seq i x‖ + ‖F'_seq i x - F'_seq (j_of i) x‖ :=
                  norm_add_le _ _
              _ ≤ L * ‖x' - x‖ + M_x := add_le_add (hLip i x' hx' x hx) (hj_le i)
              _ = M_x + L * ‖x' - x‖ := add_comm _ _
        _ = M_x + L * ‖x' - x‖ := by
            rw [← Finset.sum_mul, hα_sum, one_mul]
    have hM_scale : M_x ≤ (M_x / R_x) * ‖x' - x‖ := by
      have h1 : 1 ≤ ‖x' - x‖ / R_x := (one_le_div hR_pos).2 hgt.le
      calc M_x = M_x * 1 := (mul_one M_x).symm
        _ ≤ M_x * (‖x' - x‖ / R_x) := mul_le_mul_of_nonneg_left h1 hM0
        _ = (M_x / R_x) * ‖x' - x‖ := by ring
    linarith

/-! ### Segment Contraction, Slice Restriction, and Finite Sums -/

/-- Segment bound: if `D_F` is a conservative derivative of `F_map` on an open convex set `U` and
`setSupNorm (D_F z) ≤ q` on `U`, then `‖F_map x - F_map y‖ ≤ q * ‖x - y‖` for all `x, y ∈ U`. -/
theorem IsConservativeDeriv.norm_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} {F_map : E → F} {D_F : E → Set (E →L[ℝ] F)}
    (hDF : IsConservativeDeriv U F_map D_F)
    (hU_conv : Convex ℝ U) {q : ℝ} (hbound : ∀ z ∈ U, setSupNorm (D_F z) ≤ q)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖F_map x - F_map y‖ ≤ q * ‖x - y‖ := by
  let γ : ℝ → E := fun t ↦ (1 - t) • y + t • x
  have hγ_sub : ∀ s t : ℝ, γ s - γ t = (s - t) • (x - y) := fun s t ↦ by
    simp only [γ]; module
  have hγ_lip : LipschitzWith ‖x - y‖₊ γ :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [dist_eq_norm, hγ_sub s t, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, coe_nnNorm,
        mul_comm]
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 1 :=
    hγ_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦
    hU_conv hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hFγ_ac : AbsolutelyContinuousOnInterval (F_map ∘ γ) 0 1 :=
    hDF.locallyLipschitzOn.comp_absolutelyContinuousOnInterval
      (by rw [uIcc_of_le zero_le_one]; exact hγ_mem) hγ_ac
  have hpath := hDF.pathDeriv γ hγ_ac hγ_mem
  have hftc : ∫ t in (0 : ℝ)..1, deriv (F_map ∘ γ) t = F_map x - F_map y := by
    have hsub := hFγ_ac.integral_deriv_eq_sub_of_finiteDimensional
    have h1 : (F_map ∘ γ) 1 = F_map x := by simp [γ]
    have h0 : (F_map ∘ γ) 0 = F_map y := by simp [γ]
    rwa [h1, h0] at hsub
  have hae_norm : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ‖deriv (F_map ∘ γ) t‖ ≤ q * ‖x - y‖ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    rw [ae_restrict_iff' measurableSet_Icc] at hpath
    filter_upwards [hpath] with t ht htIoc
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self htIoc
    obtain ⟨v, hv, hVderiv⟩ := ht htIcc
    have hv_eq : v = x - y := by
      have hlin : HasDerivAt γ (x - y) t := by
        have heq : γ = fun s ↦ y + s • (x - y) := by
          ext s; simp only [γ]; module
        rw [heq]
        simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
      exact hv.unique hlin
    subst hv_eq
    obtain ⟨V, hV⟩ := hDF.nonempty (hγ_mem t htIcc)
    have hFderiv : HasDerivAt (F_map ∘ γ) (V (x - y)) t := hVderiv V hV
    rw [hFderiv.deriv]
    calc ‖V (x - y)‖
        ≤ ‖V‖ * ‖x - y‖ := V.le_opNorm (x - y)
      _ ≤ setSupNorm (D_F (γ t)) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (norm_le_setSupNorm (hDF.isBounded (hγ_mem t htIcc)) hV)
            (norm_nonneg _)
      _ ≤ q * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (hbound (γ t) (hγ_mem t htIcc)) (norm_nonneg _)
  have hint1 : IntervalIntegrable (fun t ↦ ‖deriv (F_map ∘ γ) t‖) MeasureTheory.volume 0 1 :=
    hFγ_ac.intervalIntegrable_deriv_of_finiteDimensional.norm
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ q * ‖x - y‖) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  rw [← hftc]
  calc ‖∫ t in (0 : ℝ)..1, deriv (F_map ∘ γ) t‖
      ≤ ∫ t in (0 : ℝ)..1, ‖deriv (F_map ∘ γ) t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ t in Set.Ioc (0 : ℝ) 1, ‖deriv (F_map ∘ γ) t‖ :=
          intervalIntegral.integral_of_le zero_le_one
    _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, q * ‖x - y‖ :=
          MeasureTheory.integral_mono_ae hint1.1 hint2.1 hae_norm
    _ = q * ‖x - y‖ := by simp

/-- Restricting a locally bounded conservative derivative on `U ⊆ EucSum p₁ p₂` along a fixed
second coordinate `l` gives a conservative derivative `u ↦ block₁ '' D_F (pair2 u l)` on
`{u | pair2 u l ∈ U}`. -/
theorem isConservativeDeriv_comp_slice {p₁ p₂ d : ℕ} {U : Set (EucSum p₁ p₂)}
    {F : EucSum p₁ p₂ → Euc d} {D_F : EucSum p₁ p₂ → Set (EucSum p₁ p₂ →L[ℝ] Euc d)}
    (hDF : IsConservativeDeriv U F D_F) (hLB : LocallyBoundedOn U D_F) (l : Euc p₂) :
    IsConservativeDeriv {u : Euc p₁ | pair2 u l ∈ U} (fun u : Euc p₁ ↦ F (pair2 u l))
      (fun u : Euc p₁ ↦ block₁ '' D_F (pair2 u l)) := by
  let slice : Euc p₁ → EucSum p₁ p₂ := fun u ↦ pair2 u l
  let V : Set (Euc p₁) := {u | slice u ∈ U}
  have hslice_lip : LipschitzWith 1 slice :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, pair2_sub, sub_self, norm_pair2_left_zero,
        NNReal.coe_one, one_mul]
  have hVo : IsOpen V := hDF.isOpen.preimage hslice_lip.continuous
  refine ⟨hVo, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨K, W, hW, hLipW⟩ := hDF.locallyLipschitzOn hu
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hW
    obtain ⟨W₀, hW₀, hW₀U⟩ := hW
    refine ⟨K, V ∩ slice ⁻¹' W₀,
      inter_mem_nhdsWithin V (hslice_lip.continuous.continuousAt.preimage_mem_nhds hW₀),
      LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    have hlip := (hLipW.mono hW₀U).dist_le_mul (slice u₁) ⟨hu₁.2, hu₁.1⟩
      (slice u₂) ⟨hu₂.2, hu₂.1⟩
    have hsd : dist (slice u₁) (slice u₂) ≤ dist u₁ u₂ := by
      simpa using hslice_lip.dist_le_mul u₁ u₂
    exact hlip.trans (mul_le_mul_of_nonneg_left hsd K.2)
  · rw [hasClosedGraphOn_iff_seq]
    intro u M u₀ M₀ huV hu₀V hu hM hMlim
    have hA_ex : ∀ n, ∃ A ∈ D_F (slice (u n)), block₁ A = M n := fun n ↦ hM n
    choose A hA_mem hA_eq using hA_ex
    obtain ⟨δ, hδ_pos, C, hC⟩ := hLB (slice u₀) hu₀V
    have hsu_lim : Tendsto (fun n ↦ slice (u n)) atTop (𝓝 (slice u₀)) :=
      hslice_lip.continuous.continuousAt.tendsto.comp hu
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsu_lim δ hδ_pos
    have hA_bdd : ∀ n, A (n + N) ∈ Metric.closedBall (0 : EucSum p₁ p₂ →L[ℝ] Euc d) C := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hC (slice (u (n + N))) (huV (n + N)) (hN (n + N) (Nat.le_add_left N n))
        (A (n + N)) (hA_mem (n + N))
    obtain ⟨A₀, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : EucSum p₁ p₂ →L[ℝ] Euc d) C).tendsto_subseq hA_bdd
    have hidx : Tendsto (fun n ↦ φ n + N) atTop atTop :=
      (tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
    have hA₀_mem : A₀ ∈ D_F (slice u₀) :=
      (hasClosedGraphOn_iff_seq.mp hDF.closedGraph)
        (fun n ↦ slice (u (φ n + N))) (fun n ↦ A (φ n + N)) (slice u₀) A₀
        (fun n ↦ huV (φ n + N)) hu₀V (hsu_lim.comp hidx)
        (fun n ↦ hA_mem (φ n + N)) hφ_lim
    have hM₀_eq : block₁ A₀ = M₀ := by
      have hb1 : Tendsto (fun n ↦ block₁ (A (φ n + N))) atTop (𝓝 (block₁ A₀)) :=
        continuous_block₁.continuousAt.tendsto.comp hφ_lim
      have hm1 : Tendsto (fun n ↦ M (φ n + N)) atTop (𝓝 M₀) := hMlim.comp hidx
      exact tendsto_nhds_unique hb1 (hm1.congr fun n ↦ (hA_eq (φ n + N)).symm)
    exact ⟨A₀, hA₀_mem, hM₀_eq⟩
  · intro u hu
    exact ⟨(hDF.nonempty hu).image block₁, (hDF.isCompact hu).image continuous_block₁⟩
  · intro γ hγ hγV
    let η : ℝ → EucSum p₁ p₂ := slice ∘ γ
    have hη : AbsolutelyContinuousOnInterval η 0 1 :=
      hslice_lip.comp_absolutelyContinuousOnInterval hγ
    have hηU : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t ∈ U := fun t ht ↦ hγV t ht
    filter_upwards [hDF.pathDeriv η hη hηU] with t ht
    obtain ⟨w, hw, hBderiv⟩ := ht
    have hγ_diff : DifferentiableAt ℝ γ t := by
      have hfst : γ = fst2 p₁ p₂ ∘ η := by ext s; simp [η, slice]
      rw [hfst]
      exact (fst2 p₁ p₂).differentiableAt.comp t hw.differentiableAt
    refine ⟨deriv γ t, hγ_diff.hasDerivAt, fun M hM ↦ ?_⟩
    obtain ⟨A, hA_mem, rfl⟩ := hM
    have hw_eq : w = inl2 p₁ p₂ (deriv γ t) := by
      have hlin : HasDerivAt η (inl2 p₁ p₂ (deriv γ t)) t := by
        have heq : η = fun s ↦ inl2 p₁ p₂ (γ s) + inr2 p₁ p₂ l := by
          ext s
          change pair2 (γ s) l = inl2 p₁ p₂ (γ s) + inr2 p₁ p₂ l
          exact pair2_eq_inl2_add_inr2 (γ s) l
        rw [heq]
        exact ((inl2 p₁ p₂).hasFDerivAt.comp_hasDerivAt t hγ_diff.hasDerivAt).add_const _
      exact hw.unique hlin
    have hderiv := hBderiv A hA_mem
    rw [hw_eq] at hderiv
    exact hderiv

/-- Finite Minkowski sum $\sum_{i=1}^n \mathcal{S}_i$ of sets in an additive commutative monoid. -/
def sumSet {E : Type*} [AddCommMonoid E] {n : ℕ} (S : Fin n → Set E) : Set E :=
  {x | ∃ f : Fin n → E, (∀ i, f i ∈ S i) ∧ ∑ i, f i = x}

lemma mem_sumSet_iff {E : Type*} [AddCommMonoid E] {n : ℕ} (S : Fin n → Set E) (x : E) :
    x ∈ sumSet S ↔ ∃ f : Fin n → E, (∀ i, f i ∈ S i) ∧ ∑ i, f i = x := Iff.rfl

@[simp] lemma sumSet_zero {E : Type*} [AddCommMonoid E] (S : Fin 0 → Set E) :
    sumSet S = {0} := by
  ext x
  simp only [mem_sumSet_iff, Finset.univ_eq_empty, Finset.sum_empty, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, h.symm⟩⟩

lemma sumSet_succ {E : Type*} [AddCommMonoid E] {n : ℕ} (S : Fin (n + 1) → Set E) :
    sumSet S = setAdd (sumSet (S ∘ Fin.castSucc)) (S (Fin.last n)) := by
  ext x
  simp only [mem_sumSet_iff, mem_setAdd_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨∑ i : Fin n, f i.castSucc, ⟨fun i ↦ f i.castSucc, fun i ↦ hf i.castSucc, rfl⟩,
      f (Fin.last n), hf (Fin.last n), (Fin.sum_univ_castSucc f).symm⟩
  · rintro ⟨y, ⟨g, hg, rfl⟩, z, hz, rfl⟩
    refine ⟨Fin.snoc g z, fun i ↦ Fin.lastCases (by simpa using hz) (fun j ↦ by simpa using hg j) i,
      ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp

lemma nonempty_sumSet {E : Type*} [AddCommMonoid E] {n : ℕ} {S : Fin n → Set E}
    (hS : ∀ i, (S i).Nonempty) : (sumSet S).Nonempty := by
  choose f hf using hS
  exact ⟨∑ i, f i, f, hf, rfl⟩

lemma isCompact_sumSet {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    {n : ℕ} {S : Fin n → Set E} (hS : ∀ i, IsCompact (S i)) : IsCompact (sumSet S) := by
  induction n with
  | zero => simp [sumSet_zero]
  | succ n ih =>
    rw [sumSet_succ]
    exact isCompact_setAdd (ih fun i ↦ hS i.castSucc) (hS (Fin.last n))

private lemma isBounded_setAdd {E : Type*} [SeminormedAddCommGroup E] {A B : Set E}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (setAdd A B) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hA
  obtain ⟨R₂, hR₂⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hB
  refine ⟨R₁ + R₂, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have ha' : a ∈ Metric.closedBall (0 : E) R₁ := hR₁ ha
  have hb' : b ∈ Metric.closedBall (0 : E) R₂ := hR₂ hb
  rw [Metric.mem_closedBall, dist_zero_right] at ha' hb' ⊢
  exact (norm_add_le a b).trans (add_le_add ha' hb')

/-- Boundedness of `sumSet S` when each `S i` is bounded. -/
lemma isBounded_sumSet {E : Type*} [SeminormedAddCommGroup E] {n : ℕ} {S : Fin n → Set E}
    (hS : ∀ i, Bornology.IsBounded (S i)) : Bornology.IsBounded (sumSet S) := by
  induction n with
  | zero => simp [sumSet_zero]
  | succ n ih =>
    rw [sumSet_succ]
    exact isBounded_setAdd (ih fun i ↦ hS i.castSucc) (hS (Fin.last n))

/-- Subadditivity of excess under finite Minkowski sums (Remark `rm:sumphi`). -/
theorem excess_sumSet_le {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    {A B : Fin n → Set E} (hAb : ∀ i, Bornology.IsBounded (A i))
    (hBne : ∀ i, (B i).Nonempty) :
    excess (sumSet A) (sumSet B) ≤ ∑ i : Fin n, excess (A i) (B i) := by
  induction n with
  | zero => simp [sumSet_zero]
  | succ n ih =>
    rw [sumSet_succ, sumSet_succ, Fin.sum_univ_castSucc]
    have h1 := excess_add_le
      (isBounded_sumSet fun i ↦ hAb i.castSucc) (hAb (Fin.last n))
      (nonempty_sumSet fun i ↦ hBne i.castSucc) (hBne (Fin.last n))
    exact h1.trans (add_le_add (ih (fun i ↦ hAb i.castSucc) (fun i ↦ hBne i.castSucc)) le_rfl)

private lemma locallyBoundedOn_setAdd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E}
    {D₁ D₂ : E → Set (E →L[ℝ] F)}
    (h₁ : LocallyBoundedOn U D₁) (h₂ : LocallyBoundedOn U D₂) :
    LocallyBoundedOn U (fun x ↦ setAdd (D₁ x) (D₂ x)) := by
  intro x hx
  obtain ⟨δ₁, hδ₁, C₁, hC₁⟩ := h₁ x hx
  obtain ⟨δ₂, hδ₂, C₂, hC₂⟩ := h₂ x hx
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, C₁ + C₂, ?_⟩
  rintro y hy hdist _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩
  exact (norm_add_le A₁ A₂).trans (add_le_add
    (hC₁ y hy (hdist.trans_le (min_le_left _ _)) A₁ hA₁)
    (hC₂ y hy (hdist.trans_le (min_le_right _ _)) A₂ hA₂))

/-- Finite Minkowski sums of locally bounded set-valued operator maps on `U` are locally bounded
on `U`. -/
theorem locallyBoundedOn_sumSet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {U : Set E}
    {DF_seq : Fin n → E → Set (E →L[ℝ] F)}
    (hLB : ∀ i : Fin n, LocallyBoundedOn U (DF_seq i)) :
    LocallyBoundedOn U (fun x ↦ sumSet (fun i ↦ DF_seq i x)) := by
  induction n with
  | zero =>
    intro x _
    refine ⟨1, zero_lt_one, 0, fun y _ _ V hV ↦ ?_⟩
    have hV0 : V = 0 := by simpa [sumSet_zero] using hV
    simp [hV0]
  | succ n ih =>
    have hfun : (fun x ↦ sumSet (fun i : Fin (n + 1) ↦ DF_seq i x)) =
        (fun x ↦ setAdd (sumSet (fun i : Fin n ↦ DF_seq i.castSucc x))
          (DF_seq (Fin.last n) x)) := by
      funext x; exact sumSet_succ (fun i ↦ DF_seq i x)
    rw [hfun]
    exact locallyBoundedOn_setAdd (ih fun i ↦ hLB i.castSucc) (hLB (Fin.last n))

private lemma isConservativeDeriv_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} {F₁ F₂ : E → F} {D₁ D₂ : E → Set (E →L[ℝ] F)}
    (hDF₁ : IsConservativeDeriv U F₁ D₁) (hLB₁ : LocallyBoundedOn U D₁)
    (hDF₂ : IsConservativeDeriv U F₂ D₂) :
    IsConservativeDeriv U (fun x ↦ F₁ x + F₂ x) (fun x ↦ setAdd (D₁ x) (D₂ x)) := by
  refine ⟨hDF₁.isOpen, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨K₁, W₁, hW₁, hLip₁⟩ := hDF₁.locallyLipschitzOn hx
    obtain ⟨K₂, W₂, hW₂, hLip₂⟩ := hDF₂.locallyLipschitzOn hx
    refine ⟨K₁ + K₂, W₁ ∩ W₂, inter_mem hW₁ hW₂, ?_⟩
    exact (hLip₁.mono inter_subset_left).add (hLip₂.mono inter_subset_right)
  · rw [hasClosedGraphOn_iff_seq]
    intro x M x₀ M₀ hxU hx₀U hx hM hMlim
    have hpair_ex : ∀ k, ∃ A₁ ∈ D₁ (x k), ∃ A₂ ∈ D₂ (x k), A₁ + A₂ = M k := by
      intro k
      obtain ⟨A₁, hA₁, A₂, hA₂, hEq⟩ := hM k
      exact ⟨A₁, hA₁, A₂, hA₂, hEq⟩
    choose A₁ hA₁ A₂ hA₂ hMeq using hpair_ex
    obtain ⟨δ₁, hδ₁, C₁, hC₁⟩ := hLB₁ x₀ hx₀U
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx δ₁ hδ₁
    have hA₁_bdd : ∀ k, A₁ (k + N) ∈ Metric.closedBall (0 : E →L[ℝ] F) C₁ := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hC₁ (x (k + N)) (hxU (k + N)) (hN (k + N) (Nat.le_add_left N k))
        (A₁ (k + N)) (hA₁ (k + N))
    obtain ⟨A₁₀, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : E →L[ℝ] F) C₁).tendsto_subseq hA₁_bdd
    have hidx : Tendsto (fun k ↦ φ k + N) atTop atTop :=
      (tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
    have hA₁₀_mem : A₁₀ ∈ D₁ x₀ :=
      (hasClosedGraphOn_iff_seq.mp hDF₁.closedGraph)
        (fun k ↦ x (φ k + N)) (fun k ↦ A₁ (φ k + N)) x₀ A₁₀
        (fun k ↦ hxU (φ k + N)) hx₀U (hx.comp hidx)
        (fun k ↦ hA₁ (φ k + N)) hφ_lim
    have hA₂_lim : Tendsto (fun k ↦ A₂ (φ k + N)) atTop (𝓝 (M₀ - A₁₀)) := by
      have hsub : (fun k ↦ A₂ (φ k + N)) = (fun k ↦ M (φ k + N) - A₁ (φ k + N)) := by
        funext k; exact eq_sub_of_add_eq' (hMeq (φ k + N))
      rw [hsub]
      exact (hMlim.comp hidx).sub hφ_lim
    have hA₂₀_mem : M₀ - A₁₀ ∈ D₂ x₀ :=
      (hasClosedGraphOn_iff_seq.mp hDF₂.closedGraph)
        (fun k ↦ x (φ k + N)) (fun k ↦ A₂ (φ k + N)) x₀ (M₀ - A₁₀)
        (fun k ↦ hxU (φ k + N)) hx₀U (hx.comp hidx)
        (fun k ↦ hA₂ (φ k + N)) hA₂_lim
    exact ⟨A₁₀, hA₁₀_mem, M₀ - A₁₀, hA₂₀_mem, add_sub_cancel A₁₀ M₀⟩
  · intro x hx
    exact ⟨nonempty_setAdd (hDF₁.nonempty hx) (hDF₂.nonempty hx),
      isCompact_setAdd (hDF₁.isCompact hx) (hDF₂.isCompact hx)⟩
  · intro γ hγ hγU
    filter_upwards [hDF₁.pathDeriv γ hγ hγU, hDF₂.pathDeriv γ hγ hγU] with t ht₁ ht₂
    obtain ⟨v₁, hv₁, hD₁⟩ := ht₁
    obtain ⟨v₂, hv₂, hD₂⟩ := ht₂
    have hv_eq : v₁ = v₂ := hv₁.unique hv₂
    subst hv_eq
    refine ⟨v₁, hv₁, ?_⟩
    rintro _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    change HasDerivAt (fun s ↦ F₁ (γ s) + F₂ (γ s)) (A₁ v₁ + A₂ v₁) t
    exact (hD₁ A₁ hA₁).add (hD₂ A₂ hA₂)

/-- Finite Minkowski sum rule for conservative derivatives (Remark `rm:sumphi`): if each
`DF_seq i` is a locally bounded conservative derivative of `F_seq i` on an open set `U`, then
`x ↦ sumSet (fun i ↦ DF_seq i x)` is a conservative derivative of `x ↦ ∑ i, F_seq i x` on `U`. -/
theorem isConservativeDeriv_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {n : ℕ} {U : Set E} (hUo : IsOpen U) {F_seq : Fin n → E → F}
    {DF_seq : Fin n → E → Set (E →L[ℝ] F)}
    (hDF : ∀ i : Fin n, IsConservativeDeriv U (F_seq i) (DF_seq i))
    (hLB : ∀ i : Fin n, LocallyBoundedOn U (DF_seq i)) :
    IsConservativeDeriv U (fun x ↦ ∑ i : Fin n, F_seq i x)
      (fun x ↦ sumSet (fun i ↦ DF_seq i x)) := by
  induction n with
  | zero =>
    have hF0 : (fun x : E ↦ ∑ i : Fin 0, F_seq i x) = (fun _ ↦ 0) := by
      funext x; simp
    have hD0 : (fun x : E ↦ sumSet (fun i : Fin 0 ↦ DF_seq i x)) = (fun _ ↦ {0}) := by
      funext x; simp [sumSet_zero]
    rw [hF0, hD0]
    refine ⟨hUo, ?_, ?_, fun _ _ ↦ ⟨Set.singleton_nonempty 0, isCompact_singleton⟩, ?_⟩
    · intro x hx
      refine ⟨0, U, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hx), ?_⟩
      exact LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp
    · rw [hasClosedGraphOn_iff_seq]
      intro x M x₀ M₀ _ _ _ hM hMlim
      have hM0 : M = fun _ ↦ 0 := funext fun k ↦ by simpa using hM k
      rw [hM0] at hMlim
      have h0 : (0 : E →L[ℝ] F) = M₀ := tendsto_nhds_unique tendsto_const_nhds hMlim
      simp [← h0]
    · intro γ hγ _
      have hae_γ : ∀ᵐ t ∂MeasureTheory.volume,
          t ∈ Set.Icc (0 : ℝ) 1 → DifferentiableAt ℝ γ t := by
        simpa only [uIcc_of_le zero_le_one] using
          hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae_γ] with t htγ htIcc
      refine ⟨deriv γ t, (htγ htIcc).hasDerivAt, fun V hV ↦ ?_⟩
      have hV0 : V = 0 := by simpa using hV
      rw [hV0, zero_apply]
      exact hasDerivAt_const t (0 : F)
  | succ n ih =>
    have hFsucc : (fun x : E ↦ ∑ i : Fin (n + 1), F_seq i x) =
        (fun x ↦ (∑ i : Fin n, F_seq i.castSucc x) + F_seq (Fin.last n) x) := by
      funext x; exact Fin.sum_univ_castSucc (fun i ↦ F_seq i x)
    have hDsucc : (fun x : E ↦ sumSet (fun i : Fin (n + 1) ↦ DF_seq i x)) =
        (fun x ↦ setAdd (sumSet (fun i : Fin n ↦ DF_seq i.castSucc x))
          (DF_seq (Fin.last n) x)) := by
      funext x; exact sumSet_succ (fun i ↦ DF_seq i x)
    rw [hFsucc, hDsucc]
    exact isConservativeDeriv_add
      (ih (fun i ↦ hDF i.castSucc) (fun i ↦ hLB i.castSucc))
      (locallyBoundedOn_sumSet fun i ↦ hLB i.castSucc)
      (hDF (Fin.last n))

end Papers.arxiv_2403_11687
