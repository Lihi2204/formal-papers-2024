module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel Q. L. Chang, "Reformulating
   $\epsilon$-$\delta$ Limits in a Pedagogically Cleaner Way", arXiv:2403.09641 (v1),
   https://arxiv.org/abs/2403.09641v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centered-at-Zero Reformulation of $\varepsilon$-$\delta$ Limits and Algebraic Limit Laws

This module formalizes the centered-at-zero ("fizzle function") reformulation of classical
$\varepsilon$-$\delta$ limits for real-valued functions $f : A \to \mathbb{R}$ on arbitrary subsets
$A \subseteq \mathbb{R}$, together with the centered-at-zero limit laws and their algebraic
generalizations to arbitrary limit points $c \in \mathbb{R}$ and limit values $L \in \mathbb{R}$,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_09641.HasEpsDeltaLimit`: classical punctured-neighborhood
  $\varepsilon$-$\delta$ limit predicate $\lim_{x \to c} f(x) = L$ for $f : A \to \mathbb{R}$,
  together with `hasEpsDeltaLimit_iff_tendsto` and `hasEpsDeltaLimit_univ_iff_tendsto`.
* `Papers.arxiv_2403_09641.IsFizzle`: centered-at-zero zero-limit predicate
  $\lim_{t \to 0} f(t) = 0$ ("fizzle function"), together with `isFizzle_iff_hasEpsDeltaLimit`,
  `isFizzle_iff_tendsto`, and `isFizzle_iff_abs`.
* `Papers.arxiv_2403_09641.shiftedDom`, `Papers.arxiv_2403_09641.shiftedError`: translated
  domain $\{t \in \mathbb{R} \mid c + t \in A\}$ and shifted error function $t \mapsto f(c + t) - L$
  giving `hasEpsDeltaLimit_iff_shifted_zero`, `hasEpsDeltaLimit_iff_isFizzle`, and
  `tendsto_nhdsWithin_neq_iff_shifted_zero`.
* `Papers.arxiv_2403_09641.EventuallyNear`, `Papers.arxiv_2403_09641.nonzeroSubdom`,
  `Papers.arxiv_2403_09641.recipOn`, `Papers.arxiv_2403_09641.divOn`: punctured-neighborhood
  eventual predicate and non-vanishing subdomain reciprocal/quotient combinators.
* `Papers.arxiv_2403_09641.isFizzle_id`, `Papers.arxiv_2403_09641.IsFizzle.add`,
  `Papers.arxiv_2403_09641.IsFizzle.const_smul`, `Papers.arxiv_2403_09641.IsFizzle.mul`,
  `Papers.arxiv_2403_09641.isFizzle_sin`,
  `Papers.arxiv_2403_09641.hasEpsDeltaLimit_recip_zero_one`,
  `Papers.arxiv_2403_09641.hasEpsDeltaLimit_inv_zero_one`,
  `Papers.arxiv_2403_09641.IsFizzle.squeeze`: centered-at-zero $\varepsilon$-$\delta$ limit laws.
* `Papers.arxiv_2403_09641.hasEpsDeltaLimit_id`,
  `Papers.arxiv_2403_09641.HasEpsDeltaLimit.add_zero`,
  `Papers.arxiv_2403_09641.HasEpsDeltaLimit.const_smul_zero`,
  `Papers.arxiv_2403_09641.HasEpsDeltaLimit.mul_zero`,
  `Papers.arxiv_2403_09641.HasEpsDeltaLimit.recip_one`,
  `Papers.arxiv_2403_09641.HasEpsDeltaLimit.inv_one`,
  `Papers.arxiv_2403_09641.HasEpsDeltaLimit.squeeze_zero`,
  `Papers.arxiv_2403_09641.HasEpsDeltaLimit.add`,
  `Papers.arxiv_2403_09641.HasEpsDeltaLimit.const_smul`,
  `Papers.arxiv_2403_09641.HasEpsDeltaLimit.sub`,
  `Papers.arxiv_2403_09641.HasEpsDeltaLimit.mul`,
  `Papers.arxiv_2403_09641.HasEpsDeltaLimit.squeeze`,
  `Papers.arxiv_2403_09641.sin_add_sub_sin`,
  `Papers.arxiv_2403_09641.hasEpsDeltaLimit_sin`,
  `Papers.arxiv_2403_09641.HasEpsDeltaLimit.divOn`,
  `Papers.arxiv_2403_09641.HasEpsDeltaLimit.div`: generalized limit theorems derived
  algebraically from the centered-at-zero theory.

## Source correspondence

Formalizes Sections 1, 2, 4, and 5 (except the polynomial corollary deferred to
`Papers.arxiv-2403.09641.PolynomialsAndRationals`) and the scalar-multiple proof in Section 8 of
Joel Q. L. Chang, *Reformulating $\epsilon$-$\delta$ Limits in a Pedagogically Cleaner Way*,
`arXiv:2403.09641v1` (`outline_raw.tex`):
* `def: vanilla_epsilon_delta` -> `HasEpsDeltaLimit`, `hasEpsDeltaLimit_iff_tendsto`,
  `hasEpsDeltaLimit_univ_iff_tendsto`
* `def: zero_limit` -> `IsFizzle`, `isFizzle_iff_hasEpsDeltaLimit`, `isFizzle_iff_tendsto`,
  `isFizzle_iff_abs`
* `thm: novel_epsilon_delta` -> `shiftedDom`, `shiftedError`, `hasEpsDeltaLimit_iff_shifted_zero`,
  `hasEpsDeltaLimit_iff_isFizzle`, `tendsto_nhdsWithin_neq_iff_shifted_zero`
* `thm: baby_example` -> `isFizzle_id`
* `thm: limit_of_sum` -> `IsFizzle.add`
* `thm: limit_of_scalar_mult` (proof in `sec: appendix`) -> `IsFizzle.const_smul`
* `thm: multiplicativity_of_lim` -> `IsFizzle.mul`
* `thm: cty_of_sin_at_zero` -> `isFizzle_sin`
* `thm: limit_of_quotient` -> `hasEpsDeltaLimit_recip_zero_one`, `hasEpsDeltaLimit_inv_zero_one`
* `thm: squeeze_theorem` -> `IsFizzle.squeeze`
* `cor: baby_example` -> `hasEpsDeltaLimit_id`
* `cor: general_limit_point` -> `HasEpsDeltaLimit.add_zero`, `HasEpsDeltaLimit.const_smul_zero`,
  `HasEpsDeltaLimit.mul_zero`, `HasEpsDeltaLimit.recip_one`, `HasEpsDeltaLimit.inv_one`,
  `HasEpsDeltaLimit.squeeze_zero`
* `thm: generalise` -> `HasEpsDeltaLimit.add`, `HasEpsDeltaLimit.const_smul`,
  `HasEpsDeltaLimit.sub`, `HasEpsDeltaLimit.mul`, `HasEpsDeltaLimit.squeeze`
* `cor: cty_of_sin` -> `sin_add_sub_sin`, `hasEpsDeltaLimit_sin`
* `cor: limit_of_quotient` -> `HasEpsDeltaLimit.divOn`, `HasEpsDeltaLimit.div`

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2403_09641

/-! ### Classical $\varepsilon$-$\delta$ limits on subsets of $\mathbb{R}$ -/

/-- Classical $\varepsilon$-$\delta$ limit predicate on a subset $A \subseteq \mathbb{R}$:
$f : A \to \mathbb{R}$ has limit $L$ at $c$ when for every $\varepsilon > 0$ there exists
$\delta > 0$ such that every $x \in A$ satisfying $0 < |x - c| < \delta$ satisfies
$|f(x) - L| < \varepsilon$. -/
def HasEpsDeltaLimit {A : Set ℝ} (f : A → ℝ) (c L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : A, 0 < |(x : ℝ) - c| ∧ |(x : ℝ) - c| < δ → |f x - L| < ε

/-- Unfolding characterization of `HasEpsDeltaLimit`. -/
theorem hasEpsDeltaLimit_def {A : Set ℝ} (f : A → ℝ) (c L : ℝ) :
    HasEpsDeltaLimit f c L ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : A, 0 < |(x : ℝ) - c| ∧ |(x : ℝ) - c| < δ → |f x - L| < ε :=
  Iff.rfl

private lemma nhdsWithin_ne_hasBasis_ball (c : ℝ) :
    (𝓝[≠] c).HasBasis (fun δ : ℝ ↦ 0 < δ) (fun δ ↦ Metric.ball c δ ∩ ({c}ᶜ : Set ℝ)) := by
  rw [nhdsWithin]
  exact Metric.nhds_basis_ball.inf_principal ({c}ᶜ : Set ℝ)

private lemma mem_ball_inter_compl_singleton_iff {x c δ : ℝ} :
    x ∈ Metric.ball c δ ∩ ({c}ᶜ : Set ℝ) ↔ 0 < |x - c| ∧ |x - c| < δ := by
  simp only [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq, Set.mem_compl_iff,
    Set.mem_singleton_iff, abs_sub_pos]
  exact and_comm

/-- Equivalence between `HasEpsDeltaLimit f c L` on $A \subseteq \mathbb{R}$ and `Filter.Tendsto`
along the subspace punctured-neighborhood filter `Filter.comap Subtype.val (𝓝[≠] c)`. -/
theorem hasEpsDeltaLimit_iff_tendsto {A : Set ℝ} (f : A → ℝ) (c L : ℝ) :
    HasEpsDeltaLimit f c L ↔ Filter.Tendsto f (Filter.comap Subtype.val (𝓝[≠] c)) (𝓝 L) := by
  rw [hasEpsDeltaLimit_def,
    ((nhdsWithin_ne_hasBasis_ball c).comap Subtype.val).tendsto_iff Metric.nhds_basis_ball]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ ?_
  constructor
  · rintro ⟨hδ, h⟩
    refine ⟨hδ, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact h x (mem_ball_inter_compl_singleton_iff.mp hx)
  · rintro ⟨hδ, h⟩
    refine ⟨hδ, fun x hx ↦ ?_⟩
    have hx_mem : x ∈ Subtype.val ⁻¹' (Metric.ball c δ ∩ ({c}ᶜ : Set ℝ)) :=
      mem_ball_inter_compl_singleton_iff.mpr hx
    have hball : f x ∈ Metric.ball L ε := h x hx_mem
    rwa [Metric.mem_ball, Real.dist_eq] at hball

/-- Equivalence between `HasEpsDeltaLimit` on `Set.univ` and `Filter.Tendsto f (𝓝[≠] c) (𝓝 L)`
for total functions $f : \mathbb{R} \to \mathbb{R}$. -/
theorem hasEpsDeltaLimit_univ_iff_tendsto (f : ℝ → ℝ) (c L : ℝ) :
    HasEpsDeltaLimit (Set.univ.domRestrict f) c L ↔ Filter.Tendsto f (𝓝[≠] c) (𝓝 L) := by
  rw [hasEpsDeltaLimit_def, Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ ?_
  constructor
  · rintro ⟨hδ, h⟩
    refine ⟨hδ, fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hne : 0 < |x - c| := abs_sub_pos.mpr (Set.mem_compl_singleton_iff.mp hx)
    exact h ⟨x, trivial⟩ ⟨hne, hdist⟩
  · rintro ⟨hδ, h⟩
    refine ⟨hδ, fun x ⟨hne, hlt⟩ ↦ ?_⟩
    have hx : (x : ℝ) ∈ ({c}ᶜ : Set ℝ) := Set.mem_compl_singleton_iff.mpr (abs_sub_pos.mp hne)
    rw [Set.domRestrict_apply]
    have hdist : dist (x : ℝ) c < δ := by rwa [Real.dist_eq]
    have hres : dist (f x) L < ε := h hx hdist
    rwa [Real.dist_eq] at hres

/-- A constant function on $A \subseteq \mathbb{R}$ has $\varepsilon$-$\delta$ limit equal to its
constant value at every point $c \in \mathbb{R}$. -/
theorem hasEpsDeltaLimit_const (A : Set ℝ) (c L : ℝ) : HasEpsDeltaLimit (fun _ : A ↦ L) c L := by
  intro ε hε
  exact ⟨1, zero_lt_one, fun _ _ ↦ by simpa using hε⟩

/-- Restricting a function $f : A \to \mathbb{R}$ to a subset $B \subseteq A$ preserves
$\varepsilon$-$\delta$ limits. -/
theorem HasEpsDeltaLimit.mono_dom {A B : Set ℝ} (hBA : B ⊆ A) {f : A → ℝ} {c L : ℝ}
    (hf : HasEpsDeltaLimit f c L) :
    HasEpsDeltaLimit (fun x : B ↦ f ⟨x.1, hBA x.2⟩) c L := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  exact ⟨δ, hδ, fun x hx ↦ h ⟨x.1, hBA x.2⟩ hx⟩

/-- Pointwise equal functions on $A$ have identical $\varepsilon$-$\delta$ limits. -/
theorem HasEpsDeltaLimit.congr {A : Set ℝ} {f g : A → ℝ} {c L : ℝ}
    (hf : HasEpsDeltaLimit f c L) (hfg : ∀ x : A, f x = g x) :
    HasEpsDeltaLimit g c L := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  rw [← hfg x]
  exact h x hx

/-! ### Fizzle functions: centered-at-zero zero limits -/

/-- A function $f : A \to \mathbb{R}$ is a *fizzle function* ($\lim_{t \to 0} f(t) = 0$) when for
every output threshold $\varepsilon > 0$ there exists an input threshold $\delta > 0$ such that
every $t \in A$ with $0 < |t| < \delta$ satisfies $|f(t)| < \varepsilon$. -/
def IsFizzle {A : Set ℝ} (f : A → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t : A, 0 < |(t : ℝ)| ∧ |(t : ℝ)| < δ → |f t| < ε

/-- Unfolding characterization of `IsFizzle`. -/
theorem isFizzle_def {A : Set ℝ} (f : A → ℝ) :
    IsFizzle f ↔ ∀ ε > 0, ∃ δ > 0, ∀ t : A, 0 < |(t : ℝ)| ∧ |(t : ℝ)| < δ → |f t| < ε :=
  Iff.rfl

@[simp, grind =]
theorem isFizzle_iff_hasEpsDeltaLimit {A : Set ℝ} (f : A → ℝ) :
    IsFizzle f ↔ HasEpsDeltaLimit f 0 0 := by
  simp only [isFizzle_def, hasEpsDeltaLimit_def, sub_zero]

/-- Equivalence between `IsFizzle f` and convergence to $0$ along the subspace punctured
neighborhood filter of $0$. -/
theorem isFizzle_iff_tendsto {A : Set ℝ} (f : A → ℝ) :
    IsFizzle f ↔ Filter.Tendsto f (Filter.comap Subtype.val (𝓝[≠] 0)) (𝓝 0) := by
  rw [isFizzle_iff_hasEpsDeltaLimit, hasEpsDeltaLimit_iff_tendsto]

/-- Equivalence between `IsFizzle` on `Set.univ` and `Filter.Tendsto f (𝓝[≠] 0) (𝓝 0)` for total
functions $f : \mathbb{R} \to \mathbb{R}$. -/
theorem isFizzle_univ_iff_tendsto (f : ℝ → ℝ) :
    IsFizzle (Set.univ.domRestrict f) ↔ Filter.Tendsto f (𝓝[≠] 0) (𝓝 0) := by
  rw [isFizzle_iff_hasEpsDeltaLimit, hasEpsDeltaLimit_univ_iff_tendsto]

/-- A function $f : A \to \mathbb{R}$ has zero limit at $0$ if and only if $|f|$ has zero limit at
$0$. -/
theorem isFizzle_iff_abs {A : Set ℝ} (f : A → ℝ) :
    IsFizzle f ↔ IsFizzle (fun t ↦ |f t|) := by
  simp only [isFizzle_def, abs_abs]

/-- The identically zero function on $A \subseteq \mathbb{R}$ is a fizzle function. -/
theorem isFizzle_const_zero (A : Set ℝ) : IsFizzle (fun _ : A ↦ (0 : ℝ)) := by
  rw [isFizzle_iff_hasEpsDeltaLimit]
  exact hasEpsDeltaLimit_const A 0 0

/-- Restricting a fizzle function $f : A \to \mathbb{R}$ to $B \subseteq A$ yields a fizzle
function. -/
theorem IsFizzle.mono_dom {A B : Set ℝ} (hBA : B ⊆ A) {f : A → ℝ} (hf : IsFizzle f) :
    IsFizzle (fun t : B ↦ f ⟨t.1, hBA t.2⟩) := by
  rw [isFizzle_iff_hasEpsDeltaLimit] at hf ⊢
  exact hf.mono_dom hBA

/-- Pointwise equal functions on $A$ have identical `IsFizzle` status. -/
theorem IsFizzle.congr {A : Set ℝ} {f g : A → ℝ} (hf : IsFizzle f) (hfg : ∀ t : A, f t = g t) :
    IsFizzle g := by
  rw [isFizzle_iff_hasEpsDeltaLimit] at hf ⊢
  exact hf.congr hfg

/-- Non-vacuity benchmark: no nonzero constant function on $\mathbb{R}$ is a fizzle function. -/
theorem not_isFizzle_const_ne_zero {c : ℝ} (hc : c ≠ 0) :
    ¬ IsFizzle (fun _ : (Set.univ : Set ℝ) ↦ c) := by
  intro h
  obtain ⟨δ, hδ, hlt⟩ := h |c| (abs_pos.mpr hc)
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  have habs_pos : 0 < |δ / 2| := abs_pos.mpr hhalf_pos.ne'
  have habs_lt : |δ / 2| < δ := by
    rw [abs_of_pos hhalf_pos]
    exact half_lt_self hδ
  exact lt_irrefl |c| (hlt ⟨δ / 2, trivial⟩ ⟨habs_pos, habs_lt⟩)

/-! ### Affine shift reformulation of general $\varepsilon$-$\delta$ limits -/

/-- Translated domain $\{t \in \mathbb{R} \mid c + t \in A\}$ centering a subset
$A \subseteq \mathbb{R}$ at $c$. -/
def shiftedDom (A : Set ℝ) (c : ℝ) : Set ℝ :=
  {t : ℝ | c + t ∈ A}

/-- Unfolding equation for `shiftedDom`. -/
theorem shiftedDom_def (A : Set ℝ) (c : ℝ) :
    shiftedDom A c = {t : ℝ | c + t ∈ A} :=
  rfl

@[simp, grind =]
theorem mem_shiftedDom {A : Set ℝ} {c t : ℝ} :
    t ∈ shiftedDom A c ↔ c + t ∈ A :=
  Iff.rfl

/-- Shifted output-error function $t \mapsto f(c + t) - L$ on `shiftedDom A c`. -/
def shiftedError {A : Set ℝ} (f : A → ℝ) (c L : ℝ) : shiftedDom A c → ℝ :=
  fun t ↦ f ⟨c + t.1, t.2⟩ - L

/-- Unfolding equation for `shiftedError`. -/
theorem shiftedError_def {A : Set ℝ} (f : A → ℝ) (c L : ℝ) :
    shiftedError f c L = fun t ↦ f ⟨c + t.1, t.2⟩ - L :=
  rfl

@[simp, grind =]
theorem shiftedError_apply {A : Set ℝ} (f : A → ℝ) (c L : ℝ) (t : shiftedDom A c) :
    shiftedError f c L t = f ⟨c + t.1, t.2⟩ - L :=
  rfl

/-- Centered-at-zero reformulation of $\varepsilon$-$\delta$ limits: $\lim_{x \to c} f(x) = L$
holds if and only if $\lim_{t \to 0} (f(c + t) - L) = 0$. -/
theorem hasEpsDeltaLimit_iff_shifted_zero {A : Set ℝ} (f : A → ℝ) (c L : ℝ) :
    HasEpsDeltaLimit f c L ↔ HasEpsDeltaLimit (shiftedError f c L) 0 0 := by
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hx : 0 < |(c + t.1) - c| ∧ |(c + t.1) - c| < δ := by
      simpa only [add_sub_cancel_left, sub_zero] using ht
    simpa only [shiftedError_apply, sub_zero] using h ⟨c + t.1, t.2⟩ hx
  · intro hf ε hε
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hmem : (x : ℝ) - c ∈ shiftedDom A c := by
      rw [mem_shiftedDom, add_sub_cancel]
      exact x.2
    let t : shiftedDom A c := ⟨(x : ℝ) - c, hmem⟩
    have ht : 0 < |(t : ℝ) - 0| ∧ |(t : ℝ) - 0| < δ := by
      simpa only [t, sub_zero] using hx
    have hval : (⟨c + t.1, t.2⟩ : A) = x := by
      ext
      exact add_sub_cancel c (x : ℝ)
    simpa only [shiftedError_apply, sub_zero, hval] using h t ht

/-- Fizzle-function reformulation of $\varepsilon$-$\delta$ limits: $\lim_{x \to c} f(x) = L$ holds
if and only if `shiftedError f c L` is a fizzle function. -/
theorem hasEpsDeltaLimit_iff_isFizzle {A : Set ℝ} (f : A → ℝ) (c L : ℝ) :
    HasEpsDeltaLimit f c L ↔ IsFizzle (shiftedError f c L) := by
  rw [hasEpsDeltaLimit_iff_shifted_zero, isFizzle_iff_hasEpsDeltaLimit]

/-- Filter formulation of the affine shift equivalence for total functions
$f : \mathbb{R} \to \mathbb{R}$. -/
theorem tendsto_nhdsWithin_neq_iff_shifted_zero (f : ℝ → ℝ) (c L : ℝ) :
    Filter.Tendsto f (𝓝[≠] c) (𝓝 L) ↔
      Filter.Tendsto (fun t ↦ f (c + t) - L) (𝓝[≠] 0) (𝓝 0) := by
  rw [← hasEpsDeltaLimit_univ_iff_tendsto, ← isFizzle_univ_iff_tendsto,
    hasEpsDeltaLimit_iff_isFizzle]
  rfl

/-- Subtracting the limit value reduces $\lim_{x \to c} f(x) = L$ at $c$ to
$\lim_{x \to c} (f(x) - L) = 0$. -/
theorem hasEpsDeltaLimit_iff_sub_zero {A : Set ℝ} (f : A → ℝ) (c L : ℝ) :
    HasEpsDeltaLimit f c L ↔ HasEpsDeltaLimit (fun x : A ↦ f x - L) c 0 := by
  rw [hasEpsDeltaLimit_iff_isFizzle, hasEpsDeltaLimit_iff_isFizzle]
  have hEq : shiftedError f c L = shiftedError (fun x : A ↦ f x - L) c 0 := by
    ext t
    simp
  rw [hEq]

private lemma hasEpsDeltaLimit_iff_shifted {A : Set ℝ} (f : A → ℝ) (c L : ℝ) :
    HasEpsDeltaLimit f c L ↔
      HasEpsDeltaLimit (fun t : shiftedDom A c ↦ f ⟨c + t.1, t.2⟩) 0 L := by
  rw [hasEpsDeltaLimit_iff_isFizzle, hasEpsDeltaLimit_iff_isFizzle]
  constructor
  · intro hf
    have hsub : shiftedDom (shiftedDom A c) 0 ⊆ shiftedDom A c := fun x hx ↦ by
      rw [mem_shiftedDom, zero_add] at hx
      exact hx
    refine (hf.mono_dom hsub).congr fun s ↦ ?_
    simp
  · intro hf
    have hsub : shiftedDom A c ⊆ shiftedDom (shiftedDom A c) 0 := fun x hx ↦ by
      rw [mem_shiftedDom, zero_add]
      exact hx
    refine (hf.mono_dom hsub).congr fun t ↦ ?_
    simp

/-! ### Punctured-neighborhood eventual predicates and non-vanishing subdomains -/

/-- A predicate $P : A \to \mathrm{Prop}$ holds *near* $c$ when there exists $\delta > 0$ such that
$P(x)$ holds for every $x \in A$ satisfying $0 < |x - c| < \delta$. -/
def EventuallyNear {A : Set ℝ} (c : ℝ) (P : A → Prop) : Prop :=
  ∃ δ > 0, ∀ x : A, 0 < |(x : ℝ) - c| ∧ |(x : ℝ) - c| < δ → P x

/-- Unfolding characterization of `EventuallyNear`. -/
theorem eventuallyNear_def {A : Set ℝ} (c : ℝ) (P : A → Prop) :
    EventuallyNear c P ↔ ∃ δ > 0, ∀ x : A, 0 < |(x : ℝ) - c| ∧ |(x : ℝ) - c| < δ → P x :=
  Iff.rfl

/-- Equivalence between `EventuallyNear c P` and filter eventuality along
`Filter.comap Subtype.val (𝓝[≠] c)`. -/
theorem eventuallyNear_iff_eventually {A : Set ℝ} (c : ℝ) (P : A → Prop) :
    EventuallyNear c P ↔ ∀ᶠ x in Filter.comap Subtype.val (𝓝[≠] c), P x := by
  rw [eventuallyNear_def,
    ((nhdsWithin_ne_hasBasis_ball c).comap Subtype.val).eventually_iff]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx
    exact h x (mem_ball_inter_compl_singleton_iff.mp hx)
  · intro h x hx
    have hx_mem : x ∈ Subtype.val ⁻¹' (Metric.ball c δ ∩ ({c}ᶜ : Set ℝ)) :=
      mem_ball_inter_compl_singleton_iff.mpr hx
    exact h hx_mem

/-- A condition holding at every point of $A$ holds in a punctured neighborhood of any $c$. -/
theorem EventuallyNear.of_forall {A : Set ℝ} (c : ℝ) {P : A → Prop} (hP : ∀ x : A, P x) :
    EventuallyNear c P :=
  ⟨1, zero_lt_one, fun x _ ↦ hP x⟩

/-- Monotonicity of `EventuallyNear` with respect to pointwise implication. -/
theorem EventuallyNear.mono {A : Set ℝ} {c : ℝ} {P Q : A → Prop}
    (hP : EventuallyNear c P) (hPQ : ∀ x : A, P x → Q x) :
    EventuallyNear c Q := by
  obtain ⟨δ, hδ, h⟩ := hP
  exact ⟨δ, hδ, fun x hx ↦ hPQ x (h x hx)⟩

/-- Conjunction of two predicates holding near $c$. -/
theorem EventuallyNear.and {A : Set ℝ} {c : ℝ} {P Q : A → Prop}
    (hP : EventuallyNear c P) (hQ : EventuallyNear c Q) :
    EventuallyNear c (fun x ↦ P x ∧ Q x) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hP
  obtain ⟨δ₂, hδ₂, h₂⟩ := hQ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x ⟨hne, hlt⟩ ↦ ?_⟩
  exact ⟨h₁ x ⟨hne, lt_of_lt_of_le hlt (min_le_left _ _)⟩,
    h₂ x ⟨hne, lt_of_lt_of_le hlt (min_le_right _ _)⟩⟩

/-- Affine shift characterization of `EventuallyNear`: $P(x)$ holds for $x \in A$ near $c$ if and
only if $P(c + t)$ holds for $t \in \mathrm{shiftedDom}(A, c)$ near $0$. -/
theorem eventuallyNear_iff_shifted_zero {A : Set ℝ} (c : ℝ) (P : A → Prop) :
    EventuallyNear c P ↔ EventuallyNear 0 (fun t : shiftedDom A c ↦ P ⟨c + t.1, t.2⟩) := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hx : 0 < |(c + t.1) - c| ∧ |(c + t.1) - c| < δ := by
      simpa only [add_sub_cancel_left, sub_zero] using ht
    exact h ⟨c + t.1, t.2⟩ hx
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hmem : (x : ℝ) - c ∈ shiftedDom A c := by
      rw [mem_shiftedDom, add_sub_cancel]
      exact x.2
    let t : shiftedDom A c := ⟨(x : ℝ) - c, hmem⟩
    have ht : 0 < |(t : ℝ) - 0| ∧ |(t : ℝ) - 0| < δ := by
      simpa only [t, sub_zero] using hx
    have hval : (⟨c + t.1, t.2⟩ : A) = x := by
      ext
      exact add_sub_cancel c (x : ℝ)
    simpa only [hval] using h t ht

/-- Two functions on $A$ that agree in a punctured neighborhood of $c$ have the same
$\varepsilon$-$\delta$ limits at $c$. -/
theorem HasEpsDeltaLimit.congr_eventuallyNear {A : Set ℝ} {f g : A → ℝ} {c L : ℝ}
    (hfg : EventuallyNear c (fun x ↦ f x = g x)) :
    HasEpsDeltaLimit f c L ↔ HasEpsDeltaLimit g c L := by
  have aux : ∀ {u v : A → ℝ}, EventuallyNear c (fun x ↦ u x = v x) →
      HasEpsDeltaLimit u c L → HasEpsDeltaLimit v c L := by
    intro u v huv hu ε hε
    obtain ⟨δ₁, hδ₁, heq⟩ := huv
    obtain ⟨δ₂, hδ₂, hlt⟩ := hu ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x ⟨hne, hx⟩ ↦ ?_⟩
    rw [← heq x ⟨hne, lt_of_lt_of_le hx (min_le_left _ _)⟩]
    exact hlt x ⟨hne, lt_of_lt_of_le hx (min_le_right _ _)⟩
  exact ⟨aux hfg, aux (hfg.mono fun _ h ↦ h.symm)⟩

/-- Two functions on $A$ that agree in a punctured neighborhood of $0$ have the same `IsFizzle`
status. -/
theorem IsFizzle.congr_eventuallyNear {A : Set ℝ} {f g : A → ℝ}
    (hfg : EventuallyNear 0 (fun t ↦ f t = g t)) :
    IsFizzle f ↔ IsFizzle g := by
  simp only [isFizzle_iff_hasEpsDeltaLimit]
  exact HasEpsDeltaLimit.congr_eventuallyNear hfg

/-- Non-vanishing subdomain $\{x \in A \mid f(x) \neq 0\}$ of a function $f : A \to \mathbb{R}$. -/
def nonzeroSubdom {A : Set ℝ} (f : A → ℝ) : Set ℝ :=
  {x : ℝ | x ∈ A ∧ ∀ hx : x ∈ A, f ⟨x, hx⟩ ≠ 0}

/-- Unfolding equation for `nonzeroSubdom`. -/
theorem nonzeroSubdom_def {A : Set ℝ} (f : A → ℝ) :
    nonzeroSubdom f = {x : ℝ | x ∈ A ∧ ∀ hx : x ∈ A, f ⟨x, hx⟩ ≠ 0} :=
  rfl

@[simp, grind =]
theorem mem_nonzeroSubdom {A : Set ℝ} {f : A → ℝ} {x : ℝ} :
    x ∈ nonzeroSubdom f ↔ x ∈ A ∧ ∀ hx : x ∈ A, f ⟨x, hx⟩ ≠ 0 :=
  Iff.rfl

/-- The non-vanishing subdomain of $f : A \to \mathbb{R}$ is contained in $A$. -/
theorem nonzeroSubdom_subset {A : Set ℝ} (f : A → ℝ) : nonzeroSubdom f ⊆ A :=
  fun _ hx ↦ hx.1

/-- Membership in `nonzeroSubdom f` for an element already known to lie in $A$. -/
theorem mem_nonzeroSubdom_of_mem {A : Set ℝ} {f : A → ℝ} {x : ℝ} (hx : x ∈ A) :
    x ∈ nonzeroSubdom f ↔ f ⟨x, hx⟩ ≠ 0 :=
  ⟨fun h ↦ h.2 hx, fun h ↦ ⟨hx, fun _ ↦ h⟩⟩

/-- Reciprocal function $x \mapsto 1 / f(x)$ restricted to `nonzeroSubdom f`. -/
noncomputable def recipOn {A : Set ℝ} (f : A → ℝ) : nonzeroSubdom f → ℝ :=
  fun x ↦ 1 / f ⟨x.1, x.2.1⟩

/-- Unfolding equation for `recipOn`. -/
theorem recipOn_def {A : Set ℝ} (f : A → ℝ) :
    recipOn f = fun x ↦ 1 / f ⟨x.1, x.2.1⟩ :=
  rfl

@[simp, grind =]
theorem recipOn_apply {A : Set ℝ} (f : A → ℝ) (x : nonzeroSubdom f) :
    recipOn f x = 1 / f ⟨x.1, x.2.1⟩ :=
  rfl

/-- Every point in `nonzeroSubdom f` evaluates to a nonzero denominator under $f$. -/
theorem denom_ne_zero_of_mem_nonzeroSubdom {A : Set ℝ} {f : A → ℝ} (x : nonzeroSubdom f) :
    f ⟨x.1, x.2.1⟩ ≠ 0 :=
  x.2.2 x.2.1

/-- Quotient function $x \mapsto f(x) / g(x)$ restricted to `nonzeroSubdom g`. -/
noncomputable def divOn {A : Set ℝ} (f g : A → ℝ) : nonzeroSubdom g → ℝ :=
  fun x ↦ f ⟨x.1, x.2.1⟩ / g ⟨x.1, x.2.1⟩

/-- Unfolding equation for `divOn`. -/
theorem divOn_def {A : Set ℝ} (f g : A → ℝ) :
    divOn f g = fun x ↦ f ⟨x.1, x.2.1⟩ / g ⟨x.1, x.2.1⟩ :=
  rfl

@[simp, grind =]
theorem divOn_apply {A : Set ℝ} (f g : A → ℝ) (x : nonzeroSubdom g) :
    divOn f g x = f ⟨x.1, x.2.1⟩ / g ⟨x.1, x.2.1⟩ :=
  rfl

/-! ### Centered-at-zero limit theorems -/

/-- The identity inclusion $t \mapsto t$ on any $A \subseteq \mathbb{R}$ is a fizzle function:
$\lim_{t \to 0} t = 0$. -/
theorem isFizzle_id (A : Set ℝ) : IsFizzle (fun t : A ↦ (t : ℝ)) := by
  intro ε hε
  exact ⟨ε, hε, fun _ ⟨_, hlt⟩ ↦ hlt⟩

/-- Sum of two fizzle functions on $A \subseteq \mathbb{R}$ is a fizzle function: if
$\lim_{t \to 0} f(t) = 0$ and $\lim_{t \to 0} g(t) = 0$, then $\lim_{t \to 0} (f + g)(t) = 0$. -/
theorem IsFizzle.add {A : Set ℝ} {f g : A → ℝ} (hf : IsFizzle f) (hg : IsFizzle g) :
    IsFizzle (f + g) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ⟨hne, hlt⟩ ↦ ?_⟩
  have ht₁ : |f t| < ε / 2 := h₁ t ⟨hne, lt_of_lt_of_le hlt (min_le_left _ _)⟩
  have ht₂ : |g t| < ε / 2 := h₂ t ⟨hne, lt_of_lt_of_le hlt (min_le_right _ _)⟩
  calc |(f + g) t|
      = |f t + g t| := rfl
    _ ≤ |f t| + |g t| := abs_add_le (f t) (g t)
    _ < ε / 2 + ε / 2 := add_lt_add ht₁ ht₂
    _ = ε := add_halves ε

/-- Scalar multiple of a fizzle function on $A \subseteq \mathbb{R}$ is a fizzle function: if
$\lim_{t \to 0} f(t) = 0$, then $\lim_{t \to 0} (k \cdot f)(t) = 0$ for every $k \in \mathbb{R}$. -/
theorem IsFizzle.const_smul {A : Set ℝ} (k : ℝ) {f : A → ℝ} (hf : IsFizzle f) :
    IsFizzle (k • f) := by
  intro ε hε
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨1, zero_lt_one, fun _ _ ↦ by simpa using hε⟩
  · have hk_pos : 0 < |k| := abs_pos.mpr hk
    obtain ⟨δ, hδ, h⟩ := hf (ε / |k|) (div_pos hε hk_pos)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    calc |(k • f) t|
        = |k| * |f t| := abs_mul k (f t)
      _ < |k| * (ε / |k|) := mul_lt_mul_of_pos_left (h t ht) hk_pos
      _ = ε := mul_div_cancel₀ ε hk_pos.ne'

/-- Negation of a fizzle function is a fizzle function. -/
theorem IsFizzle.neg {A : Set ℝ} {f : A → ℝ} (hf : IsFizzle f) : IsFizzle (-f) := by
  refine (hf.const_smul (-1 : ℝ)).congr fun t ↦ ?_
  simp

/-- Difference of two fizzle functions is a fizzle function. -/
theorem IsFizzle.sub {A : Set ℝ} {f g : A → ℝ} (hf : IsFizzle f) (hg : IsFizzle g) :
    IsFizzle (f - g) := by
  refine (hf.add hg.neg).congr fun t ↦ ?_
  simp [sub_eq_add_neg]

/-- Product of two fizzle functions on $A \subseteq \mathbb{R}$ is a fizzle function: if
$\lim_{t \to 0} f(t) = 0$ and $\lim_{t \to 0} g(t) = 0$, then
$\lim_{t \to 0} (f \cdot g)(t) = 0$. -/
theorem IsFizzle.mul {A : Set ℝ} {f g : A → ℝ} (hf : IsFizzle f) (hg : IsFizzle g) :
    IsFizzle (f * g) := by
  intro ε hε
  have hsqrt : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (Real.sqrt ε) hsqrt
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (Real.sqrt ε) hsqrt
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ⟨hne, hlt⟩ ↦ ?_⟩
  have ht₁ : |f t| < Real.sqrt ε := h₁ t ⟨hne, lt_of_lt_of_le hlt (min_le_left _ _)⟩
  have ht₂ : |g t| < Real.sqrt ε := h₂ t ⟨hne, lt_of_lt_of_le hlt (min_le_right _ _)⟩
  calc |(f * g) t|
      = |f t| * |g t| := abs_mul (f t) (g t)
    _ < Real.sqrt ε * Real.sqrt ε := mul_lt_mul'' ht₁ ht₂ (abs_nonneg _) (abs_nonneg _)
    _ = ε := Real.mul_self_sqrt hε.le

/-- Any positive natural power $f^n$ ($n \neq 0$) of a fizzle function is a fizzle function. -/
theorem IsFizzle.pow {A : Set ℝ} {f : A → ℝ} (hf : IsFizzle f) {n : ℕ} (hn : n ≠ 0) :
    IsFizzle (f ^ n) := by
  induction n with
  | zero => exact absurd rfl hn
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · exact hf.congr fun t ↦ (pow_one (f t)).symm
    · exact ((ih hm).mul hf).congr fun t ↦ (pow_succ (f t) m).symm

/-- Finite sum of fizzle functions on $A \subseteq \mathbb{R}$ is a fizzle function. -/
theorem IsFizzle.sum {A : Set ℝ} {ι : Type*} (s : Finset ι) {f : ι → A → ℝ}
    (hf : ∀ i ∈ s, IsFizzle (f i)) :
    IsFizzle (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isFizzle_const_zero A
  | @insert a s ha ih =>
    have ha_f : IsFizzle (f a) := hf a (Finset.mem_insert_self a s)
    have hs_f : IsFizzle (fun t ↦ ∑ i ∈ s, f i t) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine (ha_f.add hs_f).congr fun t ↦ ?_
    exact (Finset.sum_insert ha (f := fun i ↦ f i t)).symm

/-- Continuity of $\sin$ at $0$: $\lim_{t \to 0} \sin(t) = 0$ on any subset
$A \subseteq \mathbb{R}$. -/
theorem isFizzle_sin (A : Set ℝ) : IsFizzle (fun t : A ↦ Real.sin (t : ℝ)) := by
  intro ε hε
  refine ⟨min (Real.pi / 2) ε, lt_min Real.pi_div_two_pos hε, fun t ⟨hne, hlt⟩ ↦ ?_⟩
  have ht_ne : (t : ℝ) ≠ 0 := abs_pos.mp hne
  exact lt_trans (Real.abs_sin_lt_abs ht_ne) (lt_of_lt_of_le hlt (min_le_right _ _))

/-- Reciprocal limit at $0$ with limit value $1$: if $\lim_{t \to 0} f(t) = 1$, then
$\lim_{t \to 0} (1 / f(t)) = 1$ on $A$. -/
theorem hasEpsDeltaLimit_inv_zero_one {A : Set ℝ} {f : A → ℝ}
    (hf : HasEpsDeltaLimit f 0 1) :
    HasEpsDeltaLimit (fun t : A ↦ 1 / f t) 0 1 := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (1 / 2) (by norm_num)
  intro ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ⟨hne, hlt⟩ ↦ ?_⟩
  have ht₁ : |f t - 1| < 1 / 2 := h₁ t ⟨hne, lt_of_lt_of_le hlt (min_le_left _ _)⟩
  have ht₂ : |f t - 1| < ε / 2 := h₂ t ⟨hne, lt_of_lt_of_le hlt (min_le_right _ _)⟩
  have hft_gt : 1 / 2 < f t := by linarith [(abs_lt.mp ht₁).1]
  have hft_pos : 0 < f t := by linarith
  have hft_ne : f t ≠ 0 := hft_pos.ne'
  have h_inv_lt : 1 / |f t| < 2 := by
    rw [abs_of_pos hft_pos, div_lt_iff₀ hft_pos]
    linarith
  have h_err : |1 / f t - 1| = (1 / |f t|) * |f t - 1| := by
    have hsub : 1 / f t - 1 = -(f t - 1) / f t := by
      field_simp [hft_ne]
      ring
    rw [hsub, abs_div, abs_neg, one_div_mul_eq_div]
  rw [h_err]
  calc (1 / |f t|) * |f t - 1|
      ≤ 2 * |f t - 1| := mul_le_mul_of_nonneg_right h_inv_lt.le (abs_nonneg _)
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left ht₂ two_pos
    _ = ε := mul_div_cancel₀ ε two_ne_zero

/-- Reciprocal limit at $0$ with limit value $1$ on the non-vanishing subdomain `nonzeroSubdom f`:
if $\lim_{t \to 0} f(t) = 1$, then $\lim_{t \to 0} \mathrm{recipOn}(f)(t) = 1$. -/
theorem hasEpsDeltaLimit_recip_zero_one {A : Set ℝ} {f : A → ℝ}
    (hf : HasEpsDeltaLimit f 0 1) :
    HasEpsDeltaLimit (recipOn f) 0 1 :=
  (hasEpsDeltaLimit_inv_zero_one hf).mono_dom (nonzeroSubdom_subset f)

/-- Centered-at-zero squeeze theorem: if $f$ and $h$ are fizzle functions on $A$ and
$f(t) \leq g(t) \leq h(t)$ holds for $t \in A$ near $0$, then $g$ is a fizzle function. -/
theorem IsFizzle.squeeze {A : Set ℝ} {f g h : A → ℝ}
    (hf : IsFizzle f) (hh : IsFizzle h)
    (hfg : EventuallyNear 0 (fun t ↦ f t ≤ g t ∧ g t ≤ h t)) :
    IsFizzle g := by
  obtain ⟨δ₁, hδ₁, hle⟩ := hfg
  intro ε hε
  obtain ⟨δ₂, hδ₂, hf'⟩ := hf ε hε
  obtain ⟨δ₃, hδ₃, hh'⟩ := hh ε hε
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun t ⟨hne, hlt⟩ ↦ ?_⟩
  have ht₁ : 0 < |(t : ℝ) - 0| ∧ |(t : ℝ) - 0| < δ₁ := by
    simpa only [sub_zero] using ⟨hne, lt_of_lt_of_le hlt (min_le_left _ _)⟩
  have hlt₂₃ : |(t : ℝ)| < min δ₂ δ₃ := lt_of_lt_of_le hlt (min_le_right _ _)
  have ht₂ : |f t| < ε := hf' t ⟨hne, lt_of_lt_of_le hlt₂₃ (min_le_left _ _)⟩
  have ht₃ : |h t| < ε := hh' t ⟨hne, lt_of_lt_of_le hlt₂₃ (min_le_right _ _)⟩
  obtain ⟨hfg_le, hgh_le⟩ := hle t ht₁
  exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp ht₂).1 hfg_le,
    lt_of_le_of_lt hgh_le (abs_lt.mp ht₃).2⟩

/-- Upper-bounding criterion for fizzle functions: if $g$ is a fizzle function and
$|f(t)| \leq g(t)$ holds near $0$, then $f$ is a fizzle function. -/
theorem IsFizzle.of_eventuallyNear_abs_le {A : Set ℝ} {f g : A → ℝ}
    (hg : IsFizzle g) (hfg : EventuallyNear 0 (fun t ↦ |f t| ≤ g t)) :
    IsFizzle f :=
  hg.neg.squeeze hg (hfg.mono fun _ h ↦ abs_le.mp h)

/-! ### Generalized limit theorems at arbitrary points and values -/

/-- For every subset $A \subseteq \mathbb{R}$ and every $c \in \mathbb{R}$,
$\lim_{x \to c} x = c$. -/
theorem hasEpsDeltaLimit_id (A : Set ℝ) (c : ℝ) :
    HasEpsDeltaLimit (fun x : A ↦ (x : ℝ)) c c := by
  rw [hasEpsDeltaLimit_iff_isFizzle]
  refine (isFizzle_id (shiftedDom A c)).congr fun t ↦ ?_
  simp

/-- Zero-limit sum rule at an arbitrary point $c \in \mathbb{R}$: if
$\lim_{x \to c} f(x) = 0$ and $\lim_{x \to c} g(x) = 0$, then
$\lim_{x \to c} (f + g)(x) = 0$. -/
theorem HasEpsDeltaLimit.add_zero {A : Set ℝ} {f g : A → ℝ} {c : ℝ}
    (hf : HasEpsDeltaLimit f c 0) (hg : HasEpsDeltaLimit g c 0) :
    HasEpsDeltaLimit (f + g) c 0 := by
  rw [hasEpsDeltaLimit_iff_isFizzle] at hf hg ⊢
  refine (hf.add hg).congr fun t ↦ ?_
  simp

/-- Zero-limit scalar multiplication rule at an arbitrary point $c \in \mathbb{R}$: if
$\lim_{x \to c} f(x) = 0$, then $\lim_{x \to c} (k \cdot f)(x) = 0$. -/
theorem HasEpsDeltaLimit.const_smul_zero {A : Set ℝ} (k : ℝ) {f : A → ℝ} {c : ℝ}
    (hf : HasEpsDeltaLimit f c 0) :
    HasEpsDeltaLimit (k • f) c 0 := by
  rw [hasEpsDeltaLimit_iff_isFizzle] at hf ⊢
  refine (hf.const_smul k).congr fun t ↦ ?_
  simp

/-- Zero-limit product rule at an arbitrary point $c \in \mathbb{R}$: if
$\lim_{x \to c} f(x) = 0$ and $\lim_{x \to c} g(x) = 0$, then
$\lim_{x \to c} (f \cdot g)(x) = 0$. -/
theorem HasEpsDeltaLimit.mul_zero {A : Set ℝ} {f g : A → ℝ} {c : ℝ}
    (hf : HasEpsDeltaLimit f c 0) (hg : HasEpsDeltaLimit g c 0) :
    HasEpsDeltaLimit (f * g) c 0 := by
  rw [hasEpsDeltaLimit_iff_isFizzle] at hf hg ⊢
  refine (hf.mul hg).congr fun t ↦ ?_
  simp

/-- Reciprocal rule at an arbitrary point $c \in \mathbb{R}$ for unit limits: if
$\lim_{x \to c} h(x) = 1$, then $\lim_{x \to c} (1 / h(x)) = 1$ on $A$. -/
theorem HasEpsDeltaLimit.inv_one {A : Set ℝ} {h : A → ℝ} {c : ℝ}
    (hh : HasEpsDeltaLimit h c 1) :
    HasEpsDeltaLimit (fun x : A ↦ 1 / h x) c 1 := by
  rw [hasEpsDeltaLimit_iff_shifted] at hh ⊢
  exact hasEpsDeltaLimit_inv_zero_one hh

/-- Reciprocal rule at an arbitrary point $c \in \mathbb{R}$ on `nonzeroSubdom h`: if
$\lim_{x \to c} h(x) = 1$, then $\lim_{x \to c} \mathrm{recipOn}(h)(x) = 1$. -/
theorem HasEpsDeltaLimit.recip_one {A : Set ℝ} {h : A → ℝ} {c : ℝ}
    (hh : HasEpsDeltaLimit h c 1) :
    HasEpsDeltaLimit (recipOn h) c 1 :=
  hh.inv_one.mono_dom (nonzeroSubdom_subset h)

/-- Zero-limit squeeze rule at an arbitrary point $c \in \mathbb{R}$: if
$\lim_{x \to c} f(x) = \lim_{x \to c} g(x) = 0$ and $f(x) \leq p(x) \leq g(x)$ near $c$, then
$\lim_{x \to c} p(x) = 0$. -/
theorem HasEpsDeltaLimit.squeeze_zero {A : Set ℝ} {f p g : A → ℝ} {c : ℝ}
    (hf : HasEpsDeltaLimit f c 0) (hg : HasEpsDeltaLimit g c 0)
    (hfp : EventuallyNear c (fun x ↦ f x ≤ p x ∧ p x ≤ g x)) :
    HasEpsDeltaLimit p c 0 := by
  rw [hasEpsDeltaLimit_iff_isFizzle] at hf hg ⊢
  rw [eventuallyNear_iff_shifted_zero] at hfp
  refine hf.squeeze hg (hfp.mono fun t ht ↦ ?_)
  simpa using ht

/-- General sum law for $\varepsilon$-$\delta$ limits: if $\lim_{x \to c} f(x) = L$ and
$\lim_{x \to c} g(x) = M$, then $\lim_{x \to c} (f + g)(x) = L + M$. -/
theorem HasEpsDeltaLimit.add {A : Set ℝ} {f g : A → ℝ} {c L M : ℝ}
    (hf : HasEpsDeltaLimit f c L) (hg : HasEpsDeltaLimit g c M) :
    HasEpsDeltaLimit (f + g) c (L + M) := by
  rw [hasEpsDeltaLimit_iff_sub_zero] at hf hg ⊢
  refine (hf.add_zero hg).congr fun x ↦ ?_
  change (f x - L) + (g x - M) = (f x + g x) - (L + M)
  ring

/-- General scalar-multiplication law for $\varepsilon$-$\delta$ limits: if
$\lim_{x \to c} f(x) = L$, then $\lim_{x \to c} (k \cdot f)(x) = k L$. -/
theorem HasEpsDeltaLimit.const_smul {A : Set ℝ} (k : ℝ) {f : A → ℝ} {c L : ℝ}
    (hf : HasEpsDeltaLimit f c L) :
    HasEpsDeltaLimit (k • f) c (k * L) := by
  rw [hasEpsDeltaLimit_iff_sub_zero] at hf ⊢
  refine (hf.const_smul_zero k).congr fun x ↦ ?_
  change k * (f x - L) = k * f x - k * L
  ring

/-- Negation law for $\varepsilon$-$\delta$ limits: if $\lim_{x \to c} f(x) = L$, then
$\lim_{x \to c} (-f)(x) = -L$. -/
theorem HasEpsDeltaLimit.neg {A : Set ℝ} {f : A → ℝ} {c L : ℝ}
    (hf : HasEpsDeltaLimit f c L) :
    HasEpsDeltaLimit (-f) c (-L) := by
  have h := hf.const_smul (-1 : ℝ)
  rw [neg_one_mul] at h
  exact h.congr fun x ↦ by simp

/-- General difference law for $\varepsilon$-$\delta$ limits: if $\lim_{x \to c} f(x) = L$ and
$\lim_{x \to c} g(x) = M$, then $\lim_{x \to c} (f - g)(x) = L - M$. -/
theorem HasEpsDeltaLimit.sub {A : Set ℝ} {f g : A → ℝ} {c L M : ℝ}
    (hf : HasEpsDeltaLimit f c L) (hg : HasEpsDeltaLimit g c M) :
    HasEpsDeltaLimit (f - g) c (L - M) := by
  have h := hf.add (hg.const_smul (-1 : ℝ))
  have hlim : L + -1 * M = L - M := by ring
  rw [hlim] at h
  refine h.congr fun x ↦ ?_
  change f x + -1 * g x = f x - g x
  ring

/-- General product law for $\varepsilon$-$\delta$ limits: if $\lim_{x \to c} f(x) = L$ and
$\lim_{x \to c} g(x) = M$, then $\lim_{x \to c} (f \cdot g)(x) = L M$. -/
theorem HasEpsDeltaLimit.mul {A : Set ℝ} {f g : A → ℝ} {c L M : ℝ}
    (hf : HasEpsDeltaLimit f c L) (hg : HasEpsDeltaLimit g c M) :
    HasEpsDeltaLimit (f * g) c (L * M) := by
  have hf₀ : HasEpsDeltaLimit (fun x : A ↦ f x - L) c 0 :=
    (hasEpsDeltaLimit_iff_sub_zero f c L).mp hf
  have hg₀ : HasEpsDeltaLimit (fun x : A ↦ g x - M) c 0 :=
    (hasEpsDeltaLimit_iff_sub_zero g c M).mp hg
  have hprod₀ : HasEpsDeltaLimit (fun x : A ↦ (f x - L) * (g x - M)) c 0 :=
    hf₀.mul_zero hg₀
  have hlin : HasEpsDeltaLimit
      (fun x : A ↦ M * f x + L * g x - L * M) c (M * L + L * M - L * M) :=
    ((hf.const_smul M).add (hg.const_smul L)).sub (hasEpsDeltaLimit_const A c (L * M))
  have hsum := hprod₀.add hlin
  have hval : 0 + (M * L + L * M - L * M) = L * M := by ring
  rw [hval] at hsum
  refine hsum.congr fun x ↦ ?_
  change (f x - L) * (g x - M) + (M * f x + L * g x - L * M) = f x * g x
  ring

/-- Natural-power law for $\varepsilon$-$\delta$ limits: if $\lim_{x \to c} f(x) = L$, then
$\lim_{x \to c} f(x)^n = L^n$ for every $n \in \mathbb{N}$. -/
theorem HasEpsDeltaLimit.pow {A : Set ℝ} {f : A → ℝ} {c L : ℝ}
    (hf : HasEpsDeltaLimit f c L) (n : ℕ) :
    HasEpsDeltaLimit (f ^ n) c (L ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (hasEpsDeltaLimit_const A c 1).congr fun x ↦ (pow_zero (f x)).symm
  | succ m ih =>
    rw [pow_succ]
    exact (ih.mul hf).congr fun x ↦ (pow_succ (f x) m).symm

/-- Finite-sum law for $\varepsilon$-$\delta$ limits. -/
theorem HasEpsDeltaLimit.sum {A : Set ℝ} {ι : Type*} (s : Finset ι) {f : ι → A → ℝ}
    {c : ℝ} {L : ι → ℝ} (hf : ∀ i ∈ s, HasEpsDeltaLimit (f i) c (L i)) :
    HasEpsDeltaLimit (fun x ↦ ∑ i ∈ s, f i x) c (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasEpsDeltaLimit_const A c 0
  | @insert a s ha ih =>
    have ha_f : HasEpsDeltaLimit (f a) c (L a) := hf a (Finset.mem_insert_self a s)
    have hs_f : HasEpsDeltaLimit (fun x ↦ ∑ i ∈ s, f i x) c (∑ i ∈ s, L i) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha]
    refine (ha_f.add hs_f).congr fun x ↦ ?_
    exact (Finset.sum_insert ha (f := fun i ↦ f i x)).symm

/-- General squeeze theorem for $\varepsilon$-$\delta$ limits: if
$\lim_{x \to c} f(x) = \lim_{x \to c} g(x) = L$ and $f(x) \leq p(x) \leq g(x)$ near $c$, then
$\lim_{x \to c} p(x) = L$. -/
theorem HasEpsDeltaLimit.squeeze {A : Set ℝ} {f p g : A → ℝ} {c L : ℝ}
    (hf : HasEpsDeltaLimit f c L) (hg : HasEpsDeltaLimit g c L)
    (hfp : EventuallyNear c (fun x ↦ f x ≤ p x ∧ p x ≤ g x)) :
    HasEpsDeltaLimit p c L := by
  rw [hasEpsDeltaLimit_iff_sub_zero] at hf hg ⊢
  refine hf.squeeze_zero hg (hfp.mono fun x ⟨h₁, h₂⟩ ↦ ?_)
  exact ⟨sub_le_sub_right h₁ L, sub_le_sub_right h₂ L⟩

/-! ### Continuity of $\sin$ and general quotient limits -/

/-- Trigonometric shift-difference identity:
$\sin(c + t) - \sin(c) = -\sin(c) \cdot 2 \sin^2(t / 2) + \cos(c) \sin(t)$. -/
theorem sin_add_sub_sin (c t : ℝ) :
    Real.sin (c + t) - Real.sin c =
      -Real.sin c * 2 * Real.sin (t / 2) ^ 2 + Real.cos c * Real.sin t := by
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have ht : t = 2 * (t / 2) := by ring
    nth_rw 1 [ht]
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  rw [Real.sin_add, hcos]
  ring

private lemma isFizzle_sin_half (B : Set ℝ) :
    IsFizzle (fun t : B ↦ Real.sin ((t : ℝ) / 2)) := by
  intro ε hε
  obtain ⟨δ, hδ, hsin⟩ := isFizzle_sin Set.univ ε hε
  refine ⟨2 * δ, mul_pos two_pos hδ, fun t ⟨hne, hlt⟩ ↦ ?_⟩
  have hhalf_ne : 0 < |(t : ℝ) / 2| := by
    rw [abs_div, abs_two]
    exact div_pos hne two_pos
  have hhalf_lt : |(t : ℝ) / 2| < δ := by
    rw [abs_div, abs_two, div_lt_iff₀ two_pos]
    linarith
  exact hsin ⟨(t : ℝ) / 2, trivial⟩ ⟨hhalf_ne, hhalf_lt⟩

/-- Continuity of $\sin$ at an arbitrary point $c \in \mathbb{R}$:
$\lim_{x \to c} \sin(x) = \sin(c)$ on any subset $A \subseteq \mathbb{R}$. -/
theorem hasEpsDeltaLimit_sin (A : Set ℝ) (c : ℝ) :
    HasEpsDeltaLimit (fun x : A ↦ Real.sin (x : ℝ)) c (Real.sin c) := by
  rw [hasEpsDeltaLimit_iff_isFizzle]
  have hsq : IsFizzle (fun t : shiftedDom A c ↦ Real.sin ((t : ℝ) / 2) ^ 2) :=
    (isFizzle_sin_half (shiftedDom A c)).pow (by decide)
  have hterm₁ : IsFizzle
      (fun t : shiftedDom A c ↦ (-Real.sin c * 2) * Real.sin ((t : ℝ) / 2) ^ 2) :=
    hsq.const_smul (-Real.sin c * 2)
  have hterm₂ : IsFizzle (fun t : shiftedDom A c ↦ Real.cos c * Real.sin (t : ℝ)) :=
    (isFizzle_sin (shiftedDom A c)).const_smul (Real.cos c)
  refine (hterm₁.add hterm₂).congr fun t ↦ ?_
  rw [Pi.add_apply, shiftedError_apply]
  exact (sin_add_sub_sin c (t : ℝ)).symm

/-- General quotient law for $\varepsilon$-$\delta$ limits on $A$: if $\lim_{x \to c} f(x) = L$,
$\lim_{x \to c} g(x) = M$, and $M \neq 0$, then $\lim_{x \to c} (f(x) / g(x)) = L / M$. -/
theorem HasEpsDeltaLimit.div {A : Set ℝ} {f g : A → ℝ} {c L M : ℝ}
    (hf : HasEpsDeltaLimit f c L) (hg : HasEpsDeltaLimit g c M) (hM : M ≠ 0) :
    HasEpsDeltaLimit (fun x : A ↦ f x / g x) c (L / M) := by
  have hg_unit : HasEpsDeltaLimit (fun x : A ↦ g x / M) c 1 := by
    have h := hg.const_smul (1 / M)
    rw [one_div_mul_cancel hM] at h
    refine h.congr fun x ↦ ?_
    change (1 / M) * g x = g x / M
    ring
  have hM_over_g : HasEpsDeltaLimit (fun x : A ↦ M / g x) c 1 :=
    hg_unit.inv_one.congr fun x ↦ one_div_div (g x) M
  have h_inv_g : HasEpsDeltaLimit (fun x : A ↦ 1 / g x) c (1 / M) := by
    have h := hM_over_g.const_smul (1 / M)
    rw [mul_one] at h
    refine h.congr fun x ↦ ?_
    change (1 / M) * (M / g x) = 1 / g x
    field_simp [hM]
  have hprod := hf.mul h_inv_g
  have hlim : L * (1 / M) = L / M := mul_one_div L M
  rw [hlim] at hprod
  refine hprod.congr fun x ↦ ?_
  change f x * (1 / g x) = f x / g x
  ring

/-- General quotient law for $\varepsilon$-$\delta$ limits on the non-vanishing subdomain
`nonzeroSubdom g`: if $\lim_{x \to c} f(x) = L$, $\lim_{x \to c} g(x) = M$, and $M \neq 0$, then
$\lim_{x \to c} \mathrm{divOn}(f, g)(x) = L / M$. -/
theorem HasEpsDeltaLimit.divOn {A : Set ℝ} {f g : A → ℝ} {c L M : ℝ}
    (hf : HasEpsDeltaLimit f c L) (hg : HasEpsDeltaLimit g c M) (hM : M ≠ 0) :
    HasEpsDeltaLimit (divOn f g) c (L / M) :=
  (hf.div hg hM).mono_dom (nonzeroSubdom_subset g)

end Papers.arxiv_2403_09641
