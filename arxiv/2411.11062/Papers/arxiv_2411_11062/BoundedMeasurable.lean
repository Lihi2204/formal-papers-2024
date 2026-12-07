module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stachurski, Jingni Yang, Ziyue Yang,
   "Dynamic Programming: From Local Optimality to Global Optimality", arXiv:2411.11062,
   https://arxiv.org/abs/2411.11062. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Bounded Borel Measurable Functions, Point Evaluations, and Markov Operators

Banach-space and order structure on bounded Borel measurable real-valued functions $b\mathsf{X}$,
embedding of bounded continuous functions $cb\mathsf{X}$, positivity and non-vanishing of point
evaluation functionals $\delta_x$, and bounded positive Markov operators induced by transition
kernels.

## Main declarations

- `Papers.arxiv_2411_11062.BoundedMeasurable`: the Banach space and partially ordered vector
  space of bounded measurable real-valued functions on a measurable space.
- `Papers.arxiv_2411_11062.BoundedMeasurable.ofContinuous`: canonical isometric embedding
  of `BoundedContinuousFunction X ℝ` into `BoundedMeasurable X`.
- `Papers.arxiv_2411_11062.BoundedMeasurable.pointEval`,
  `Papers.arxiv_2411_11062.BoundedMeasurable.pointEval_nonneg`,
  `Papers.arxiv_2411_11062.BoundedMeasurable.pointEval_ne_zero`: point evaluation functionals
  as nonzero positive continuous linear functionals (Lemma 2.1).
- `Papers.arxiv_2411_11062.markovOp`, `Papers.arxiv_2411_11062.markovOp_pow_apply`: the
  positive continuous linear Markov operator associated to a Markov transition kernel and its
  $n$-step kernel power representation.
- `Papers.arxiv_2411_11062.IsLatticeIdeal`, `Papers.arxiv_2411_11062.IsIrreducibleCLM`,
  `Papers.arxiv_2411_11062.IsStronglyIrreducible`, `Papers.arxiv_2411_11062.IsReachable`,
  `Papers.arxiv_2411_11062.IsOpenSetIrreducible`,
  `Papers.arxiv_2411_11062.IsMeasureIrreducible`, `Papers.arxiv_2411_11062.IsWeaklyIrreducible`,
  `Papers.arxiv_2411_11062.IsAccessible`, `Papers.arxiv_2411_11062.IsDiscretelyIrreducible`:
  Banach-lattice operator irreducibility and stochastic kernel reachability/irreducibility notions.

## Source correspondence

Corresponds to `opt.tex` (`arXiv:2411.11062v3`), Section 2.1, plus shared irreducibility
definitions from Sections 3.2, 4.1–4.3, and 5.4:
- Markov operator (Section 2.1): `Papers.arxiv_2411_11062.markovOp`.
- Lemma 2.1: `Papers.arxiv_2411_11062.BoundedMeasurable.pointEval_nonneg`,
  `Papers.arxiv_2411_11062.BoundedMeasurable.pointEval_ne_zero`.
-/

public section
noncomputable section

open scoped BoundedContinuousFunction ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace Papers.arxiv_2411_11062

/-- The space $b\mathsf{X}$ of bounded measurable real-valued functions on a measurable space
$\mathsf{X}$, equipped with the supremum norm and pointwise partial order. -/
structure BoundedMeasurable (X : Type*) [MeasurableSpace X] where
  /-- The underlying real-valued function on `X`. -/
  toFun : X → ℝ
  /-- Borel measurability of the underlying function. -/
  measurable' : Measurable toFun
  /-- Uniform boundedness of the underlying function. -/
  bounded' : ∃ C : ℝ, ∀ x : X, |toFun x| ≤ C

namespace BoundedMeasurable

section BasicAPI

variable {X : Type*} [MeasurableSpace X]

instance instCoeFun : CoeFun (BoundedMeasurable X) (fun _ ↦ X → ℝ) where
  coe f := f.toFun

@[ext]
theorem ext {f g : BoundedMeasurable X} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

/-- Every `BoundedMeasurable` function is measurable. -/
lemma measurable (f : BoundedMeasurable X) : Measurable (f : X → ℝ) := f.measurable'

/-- Every `BoundedMeasurable` function is uniformly bounded. -/
lemma bounded (f : BoundedMeasurable X) : ∃ C : ℝ, ∀ x : X, |f x| ≤ C := f.bounded'

/-- Construct a `BoundedMeasurable` function from measurability and an explicit uniform bound. -/
@[expose] def ofBound (f : X → ℝ) (hm : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    BoundedMeasurable X where
  toFun := f
  measurable' := hm
  bounded' := ⟨C, hC⟩

@[simp, grind =]
lemma ofBound_apply (f : X → ℝ) (hm : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) (x : X) :
    ofBound f hm C hC x = f x := rfl

instance instZero : Zero (BoundedMeasurable X) where
  zero := ⟨0, measurable_const, ⟨0, fun _ ↦ by simp⟩⟩

@[simp, grind =]
lemma zero_apply (x : X) : (0 : BoundedMeasurable X) x = 0 := rfl

instance instOne : One (BoundedMeasurable X) where
  one := ⟨1, measurable_const, ⟨1, fun _ ↦ by simp⟩⟩

@[simp, grind =]
lemma one_apply (x : X) : (1 : BoundedMeasurable X) x = 1 := rfl

instance instAdd : Add (BoundedMeasurable X) where
  add f g := ⟨fun x ↦ f x + g x, f.measurable.add g.measurable, by
    obtain ⟨Cf, hCf⟩ := f.bounded
    obtain ⟨Cg, hCg⟩ := g.bounded
    exact ⟨Cf + Cg, fun x ↦ (abs_add_le _ _).trans (add_le_add (hCf x) (hCg x))⟩⟩

@[simp, grind =]
lemma add_apply (f g : BoundedMeasurable X) (x : X) : (f + g) x = f x + g x := rfl

instance instNeg : Neg (BoundedMeasurable X) where
  neg f := ⟨fun x ↦ -f x, f.measurable.neg, by
    obtain ⟨Cf, hCf⟩ := f.bounded
    exact ⟨Cf, fun x ↦ by simpa [abs_neg] using hCf x⟩⟩

@[simp, grind =]
lemma neg_apply (f : BoundedMeasurable X) (x : X) : (-f) x = -f x := rfl

instance instSub : Sub (BoundedMeasurable X) where
  sub f g := ⟨fun x ↦ f x - g x, f.measurable.sub g.measurable, by
    obtain ⟨Cf, hCf⟩ := f.bounded
    obtain ⟨Cg, hCg⟩ := g.bounded
    exact ⟨Cf + Cg, fun x ↦ (abs_sub _ _).trans (add_le_add (hCf x) (hCg x))⟩⟩

@[simp, grind =]
lemma sub_apply (f g : BoundedMeasurable X) (x : X) : (f - g) x = f x - g x := rfl

instance instSMul : SMul ℝ (BoundedMeasurable X) where
  smul c f := ⟨fun x ↦ c * f x, f.measurable.const_mul c, by
    obtain ⟨Cf, hCf⟩ := f.bounded
    exact ⟨|c| * Cf, fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hCf x) (abs_nonneg c)⟩⟩

@[simp, grind =]
lemma smul_apply (c : ℝ) (f : BoundedMeasurable X) (x : X) : (c • f) x = c * f x := rfl

private lemma bddAbove_abs_range (f : BoundedMeasurable X) :
    BddAbove (Set.range fun x : X ↦ |f x|) := by
  obtain ⟨C, hC⟩ := f.bounded
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

lemma iSup_abs_nonneg (f : BoundedMeasurable X) : 0 ≤ ⨆ x : X, |f x| := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    exact (abs_nonneg (f x₀)).trans (le_ciSup (bddAbove_abs_range f) x₀)
  · have : IsEmpty X := not_nonempty_iff.mp hX
    simp

lemma iSup_abs_le_of_forall {f : BoundedMeasurable X} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |f x| ≤ C) : (⨆ x : X, |f x|) ≤ C := by
  by_cases hX : Nonempty X
  · exact ciSup_le hC
  · have : IsEmpty X := not_nonempty_iff.mp hX
    simpa using hC0

lemma iSup_abs_eq_zero_iff (f : BoundedMeasurable X) : (⨆ x : X, |f x|) = 0 ↔ f = 0 := by
  constructor
  · intro hf
    ext x
    have h0 : |f x| ≤ 0 := hf ▸ le_ciSup (bddAbove_abs_range f) x
    exact abs_nonpos_iff.mp h0
  · rintro rfl
    exact le_antisymm (iSup_abs_le_of_forall le_rfl fun _ ↦ by simp) (iSup_abs_nonneg 0)

lemma iSup_abs_add_le (f g : BoundedMeasurable X) :
    (⨆ x : X, |(f + g) x|) ≤ (⨆ x : X, |f x|) + (⨆ x : X, |g x|) :=
  iSup_abs_le_of_forall (add_nonneg (iSup_abs_nonneg f) (iSup_abs_nonneg g)) fun x ↦
    (abs_add_le (f x) (g x)).trans
      (add_le_add (le_ciSup (bddAbove_abs_range f) x) (le_ciSup (bddAbove_abs_range g) x))

lemma iSup_abs_neg (f : BoundedMeasurable X) :
    (⨆ x : X, |(-f) x|) = ⨆ x : X, |f x| :=
  le_antisymm
    (iSup_abs_le_of_forall (iSup_abs_nonneg f) fun x ↦ by
      simpa [abs_neg] using le_ciSup (bddAbove_abs_range f) x)
    (iSup_abs_le_of_forall (iSup_abs_nonneg (-f)) fun x ↦ by
      have h := le_ciSup (bddAbove_abs_range (-f)) x
      simpa [abs_neg] using h)

instance instAddCommGroup : AddCommGroup (BoundedMeasurable X) where
  add_assoc f g h := BoundedMeasurable.ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := BoundedMeasurable.ext fun x ↦ zero_add (f x)
  add_zero f := BoundedMeasurable.ext fun x ↦ add_zero (f x)
  nsmul n f := ⟨fun x ↦ (n : ℝ) * f x, f.measurable.const_mul (n : ℝ), by
    obtain ⟨Cf, hCf⟩ := f.bounded
    exact ⟨(n : ℝ) * Cf, fun x ↦ by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hCf x) (Nat.cast_nonneg n)⟩⟩
  nsmul_zero f := BoundedMeasurable.ext fun x ↦ by
    change ((0 : ℕ) : ℝ) * f x = 0; simp
  nsmul_succ n f := BoundedMeasurable.ext fun x ↦ by
    change ((n + 1 : ℕ) : ℝ) * f x = (n : ℝ) * f x + f x
    push_cast; ring
  zsmul z f := ⟨fun x ↦ (z : ℝ) * f x, f.measurable.const_mul (z : ℝ), by
    obtain ⟨Cf, hCf⟩ := f.bounded
    exact ⟨|(z : ℝ)| * Cf, fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hCf x) (abs_nonneg _)⟩⟩
  zsmul_zero' f := BoundedMeasurable.ext fun x ↦ by
    change ((0 : ℤ) : ℝ) * f x = 0; simp
  zsmul_succ' n f := BoundedMeasurable.ext fun x ↦ by
    change (((n + 1 : ℕ) : ℤ) : ℝ) * f x = ((n : ℤ) : ℝ) * f x + f x
    push_cast; ring
  zsmul_neg' n f := BoundedMeasurable.ext fun x ↦ by
    change ((Int.negSucc n : ℤ) : ℝ) * f x = -((((n + 1 : ℕ) : ℤ) : ℝ) * f x)
    rw [Int.cast_negSucc]
    push_cast; ring
  neg_add_cancel f := BoundedMeasurable.ext fun x ↦ neg_add_cancel (f x)
  add_comm f g := BoundedMeasurable.ext fun x ↦ add_comm (f x) (g x)
  sub_eq_add_neg f g := BoundedMeasurable.ext fun x ↦ sub_eq_add_neg (f x) (g x)

instance instNormedAddCommGroup : NormedAddCommGroup (BoundedMeasurable X) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ ⨆ x : X, |f x|
      map_zero' := (iSup_abs_eq_zero_iff 0).mpr rfl
      add_le' := iSup_abs_add_le
      neg' := iSup_abs_neg
      eq_zero_of_map_eq_zero' := fun f hf ↦ (iSup_abs_eq_zero_iff f).mp hf }

lemma norm_def (f : BoundedMeasurable X) : ‖f‖ = ⨆ x : X, |f x| := rfl

lemma abs_apply_le_norm (f : BoundedMeasurable X) (x : X) : |f x| ≤ ‖f‖ :=
  le_ciSup (bddAbove_abs_range f) x

lemma norm_le_of_forall_abs_le {f : BoundedMeasurable X} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |f x| ≤ C) : ‖f‖ ≤ C :=
  iSup_abs_le_of_forall hC0 hC

instance instNormedSpace : NormedSpace ℝ (BoundedMeasurable X) where
  one_smul _ := BoundedMeasurable.ext fun _ ↦ one_mul _
  mul_smul _ _ _ := BoundedMeasurable.ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := BoundedMeasurable.ext fun _ ↦ mul_zero _
  smul_add _ _ _ := BoundedMeasurable.ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := BoundedMeasurable.ext fun _ ↦ add_mul _ _ _
  zero_smul _ := BoundedMeasurable.ext fun _ ↦ zero_mul _
  norm_smul_le a f := by
    rw [Real.norm_eq_abs]
    refine norm_le_of_forall_abs_le (mul_nonneg (abs_nonneg a) (norm_nonneg f)) fun x ↦ ?_
    rw [smul_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f x) (abs_nonneg a)

/-- Constant function in `BoundedMeasurable X`. -/
@[expose] def const (c : ℝ) : BoundedMeasurable X :=
  ofBound (fun _ ↦ c) measurable_const |c| (fun _ ↦ le_rfl)

@[simp, grind =]
lemma const_apply (c : ℝ) (x : X) : (const c : BoundedMeasurable X) x = c := rfl

/-- Pointwise absolute value in `BoundedMeasurable X`. -/
@[expose] def abs (f : BoundedMeasurable X) : BoundedMeasurable X :=
  ofBound (fun x ↦ |f x|) (continuous_abs.measurable.comp f.measurable) ‖f‖
    (fun x ↦ by rw [abs_abs]; exact abs_apply_le_norm f x)

@[simp, grind =]
lemma abs_apply (f : BoundedMeasurable X) (x : X) : f.abs x = |f x| := rfl

/-- Pointwise maximum of two functions in `BoundedMeasurable X`. -/
@[expose] def max (f g : BoundedMeasurable X) : BoundedMeasurable X :=
  ofBound (fun x ↦ Max.max (f x) (g x)) (f.measurable.max g.measurable) (‖f‖ + ‖g‖) fun x ↦ by
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h]
      exact (abs_apply_le_norm g x).trans (le_add_of_nonneg_left (norm_nonneg f))
    · rw [max_eq_left h]
      exact (abs_apply_le_norm f x).trans (le_add_of_nonneg_right (norm_nonneg g))

@[simp, grind =]
lemma max_apply (f g : BoundedMeasurable X) (x : X) : f.max g x = Max.max (f x) (g x) := rfl

/-- Indicator function of a measurable set as an element of `BoundedMeasurable X`. -/
@[expose] def indicator (s : Set X) (hs : MeasurableSet s) : BoundedMeasurable X :=
  ofBound (s.indicator 1) (measurable_const.indicator hs) 1 (fun x ↦ by
    by_cases hx : x ∈ s <;> simp [hx])

@[simp, grind =]
lemma indicator_apply (s : Set X) (hs : MeasurableSet s) (x : X) :
    indicator s hs x = s.indicator 1 x := rfl

instance instPartialOrder : PartialOrder (BoundedMeasurable X) where
  le f g := ∀ x, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ hfg hgh x := (hfg x).trans (hgh x)
  le_antisymm _ _ hfg hgf := BoundedMeasurable.ext fun x ↦ le_antisymm (hfg x) (hgf x)

lemma le_iff {f g : BoundedMeasurable X} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

lemma abs_nonneg (f : BoundedMeasurable X) : 0 ≤ f.abs :=
  fun x ↦ _root_.abs_nonneg (f x)

@[simp]
lemma norm_const (c : ℝ) [Nonempty X] : ‖(const c : BoundedMeasurable X)‖ = |c| :=
  le_antisymm (norm_le_of_forall_abs_le (_root_.abs_nonneg c) (fun _ ↦ le_rfl))
    (abs_apply_le_norm (const c : BoundedMeasurable X) (Classical.arbitrary X))

@[simp]
lemma norm_one [Nonempty X] : ‖(1 : BoundedMeasurable X)‖ = 1 := by
  have h1 : (1 : BoundedMeasurable X) = const 1 := by ext; rfl
  rw [h1, norm_const, abs_one]

@[simp]
lemma norm_abs (f : BoundedMeasurable X) : ‖f.abs‖ = ‖f‖ :=
  le_antisymm
    (norm_le_of_forall_abs_le (norm_nonneg f) (fun x ↦ by
      rw [abs_apply, abs_abs]; exact abs_apply_le_norm f x))
    (norm_le_of_forall_abs_le (norm_nonneg f.abs) (fun x ↦ by
      simpa [abs_apply] using abs_apply_le_norm f.abs x))

lemma norm_mono {f g : BoundedMeasurable X} (h0 : 0 ≤ f) (hfg : f ≤ g) : ‖f‖ ≤ ‖g‖ :=
  norm_le_of_forall_abs_le (norm_nonneg g) fun x ↦ by
    rw [abs_of_nonneg (h0 x)]
    exact (hfg x).trans ((le_abs_self (g x)).trans (abs_apply_le_norm g x))

instance instCompleteSpace : CompleteSpace (BoundedMeasurable X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ x : X, CauchySeq (fun n ↦ u n x) := fun x ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact (abs_apply_le_norm (u m - u n) x).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  choose g₀ hg₀ using fun x ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
  have hg₀_meas : Measurable g₀ :=
    measurable_of_tendsto_metrizable (fun n ↦ (u n).measurable) (tendsto_pi_nhds.mpr hg₀)
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  have hg₀_bdd : ∀ x : X, |g₀ x| ≤ ‖u N₁‖ + 1 := fun x ↦ by
    have hlim : Tendsto (fun n ↦ |u n x|) atTop (𝓝 |g₀ x|) := (hg₀ x).norm
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩)
    calc |u n x| = |(u n - u N₁) x + u N₁ x| := by simp
      _ ≤ |(u n - u N₁) x| + |u N₁ x| := abs_add_le _ _
      _ ≤ ‖u n - u N₁‖ + ‖u N₁‖ :=
        add_le_add (abs_apply_le_norm (u n - u N₁) x) (abs_apply_le_norm (u N₁) x)
      _ ≤ 1 + ‖u N₁‖ :=
        add_le_add (by simpa [dist_eq_norm] using (hN₁ n hn N₁ le_rfl).le) le_rfl
      _ = ‖u N₁‖ + 1 := add_comm _ _
  let g : BoundedMeasurable X := ofBound g₀ hg₀_meas (‖u N₁‖ + 1) hg₀_bdd
  refine ⟨g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine (norm_le_of_forall_abs_le (half_pos hε).le fun x ↦ ?_).trans_lt (half_lt_self hε)
  have hlim : Tendsto (fun m ↦ |u n x - u m x|) atTop (𝓝 |u n x - g x|) :=
    (tendsto_const_nhds.sub (hg₀ x)).norm
  refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
  exact (abs_apply_le_norm (u n - u m) x).trans
    (by simpa [dist_eq_norm] using (hN n hn m hm).le)

end BasicAPI

section ContinuousEmbedding

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Canonical embedding of a bounded continuous function into `BoundedMeasurable X`. -/
@[expose] def ofContinuous (f : X →ᵇ ℝ) : BoundedMeasurable X :=
  ofBound f f.continuous.measurable ‖f‖ fun x ↦ by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x

@[simp, grind =]
lemma ofContinuous_apply (f : X →ᵇ ℝ) (x : X) : ofContinuous f x = f x := rfl

lemma norm_ofContinuous (f : X →ᵇ ℝ) : ‖ofContinuous f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · exact norm_le_of_forall_abs_le (norm_nonneg f) fun x ↦ by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg (ofContinuous f))]
    intro x
    simpa [Real.norm_eq_abs] using abs_apply_le_norm (ofContinuous f) x

/-- The range of `BoundedMeasurable.ofContinuous` (`cbX`) is closed in `bX`. -/
theorem isClosed_range_ofContinuous :
    IsClosed (range (ofContinuous : (X →ᵇ ℝ) → BoundedMeasurable X)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  choose g hg using hu
  have hcauchy : CauchySeq g := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := hN m hm n hn
    rw [dist_eq_norm, ← hg m, ← hg n] at h1
    have hdiff : ofContinuous (g m - g n) = ofContinuous (g m) - ofContinuous (g n) := by
      ext x; rfl
    rw [dist_eq_norm, ← norm_ofContinuous, hdiff]
    exact h1
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨g₀, ?_⟩
  have hlim' : Tendsto (fun n ↦ ofContinuous (g n)) atTop (𝓝 (ofContinuous g₀)) := by
    rw [Metric.tendsto_atTop] at hg₀ ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hg₀ ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff : ofContinuous (g n - g₀) = ofContinuous (g n) - ofContinuous g₀ := by
      ext x; rfl
    rw [dist_eq_norm, ← hdiff, norm_ofContinuous]
    have hdist := hN n hn
    rw [dist_eq_norm] at hdist
    exact hdist
  exact tendsto_nhds_unique hlim' (by simpa [hg] using hlim)

end ContinuousEmbedding

section PointEvaluation

variable {X : Type*} [MeasurableSpace X]

/-- Point evaluation functional $\delta_x(w) = w(x)$ on $b\mathsf{X}$. -/
@[expose] def pointEval (x : X) : BoundedMeasurable X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f : BoundedMeasurable X ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun f ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_apply_le_norm f x

@[simp, grind =]
lemma pointEval_apply (x : X) (f : BoundedMeasurable X) : pointEval x f = f x := rfl

/-- Point evaluation is positive: $w \ge 0 \implies \delta_x(w) \ge 0$ (Lemma 2.1). -/
theorem pointEval_nonneg (x : X) {f : BoundedMeasurable X} (hf : 0 ≤ f) : 0 ≤ pointEval x f :=
  hf x

/-- Every point evaluation functional is nonzero since $\delta_x(\mathbf{1}) = 1 \ne 0$
(Lemma 2.1). -/
theorem pointEval_ne_zero (x : X) : pointEval x ≠ 0 := by
  intro h
  have h1 : pointEval x 1 = 0 := by simp [h]
  simp at h1

end PointEvaluation

end BoundedMeasurable

section MarkovOperator

variable {X : Type*} [MeasurableSpace X]

/-- Integrability of any bounded measurable function against any finite measure. -/
lemma BoundedMeasurable.integrable (μ : Measure X) [IsFiniteMeasure μ]
    (f : BoundedMeasurable X) : Integrable (f : X → ℝ) μ := by
  refine ⟨f.measurable.aestronglyMeasurable, .of_bounded (C := ‖f‖) (ae_of_all μ fun x ↦ ?_)⟩
  rw [Real.norm_eq_abs]
  exact f.abs_apply_le_norm x

/-- The Markov operator $(Qf)(x) = \int f(x')\,Q(x, \mathrm{d}x')$ on $b\mathsf{X}$ induced by
a Markov transition kernel $Q$ (Equation (2)). -/
@[expose] def markovOp (Q : Kernel X X) [IsMarkovKernel Q] :
    BoundedMeasurable X →L[ℝ] BoundedMeasurable X :=
  LinearMap.mkContinuous
    { toFun := fun f : BoundedMeasurable X ↦
        BoundedMeasurable.ofBound (fun x ↦ ∫ x', f x' ∂Q x)
          f.measurable.stronglyMeasurable.integral_kernel.measurable ‖f‖ fun x ↦ by
            have hb : ∀ᵐ x' ∂Q x, ‖f x'‖ ≤ ‖f‖ :=
              ae_of_all (Q x) fun x' ↦ by simpa [Real.norm_eq_abs] using f.abs_apply_le_norm x'
            simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb
      map_add' := fun f g ↦ by
        ext x
        exact integral_add (f.integrable (Q x)) (g.integrable (Q x))
      map_smul' := fun c f ↦ by
        ext x
        exact integral_const_mul c (f : X → ℝ) }
    1
    fun f ↦ by
      rw [one_mul]
      refine BoundedMeasurable.norm_le_of_forall_abs_le (norm_nonneg f) fun x ↦ ?_
      have hb : ∀ᵐ x' ∂Q x, ‖f x'‖ ≤ ‖f‖ :=
        ae_of_all (Q x) fun x' ↦ by simpa [Real.norm_eq_abs] using f.abs_apply_le_norm x'
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb

@[simp, grind =]
lemma markovOp_apply (Q : Kernel X X) [IsMarkovKernel Q] (f : BoundedMeasurable X) (x : X) :
    markovOp Q f x = ∫ x', f x' ∂Q x := rfl

lemma markovOp_nonneg (Q : Kernel X X) [IsMarkovKernel Q] {f : BoundedMeasurable X}
    (hf : 0 ≤ f) : 0 ≤ markovOp Q f :=
  fun _ ↦ integral_nonneg hf

lemma markovOp_mono (Q : Kernel X X) [IsMarkovKernel Q] {f g : BoundedMeasurable X}
    (hfg : f ≤ g) : markovOp Q f ≤ markovOp Q g :=
  fun x ↦ integral_mono (f.integrable (Q x)) (g.integrable (Q x)) hfg

@[simp]
lemma markovOp_one (Q : Kernel X X) [IsMarkovKernel Q] :
    markovOp Q 1 = 1 := by
  apply BoundedMeasurable.ext
  intro _
  simp [markovOp_apply]

lemma norm_markovOp_le (Q : Kernel X X) [IsMarkovKernel Q] (f : BoundedMeasurable X) :
    ‖markovOp Q f‖ ≤ ‖f‖ := by
  refine BoundedMeasurable.norm_le_of_forall_abs_le (norm_nonneg f) fun x ↦ ?_
  have hb : ∀ᵐ x' ∂Q x, ‖f x'‖ ≤ ‖f‖ :=
    ae_of_all (Q x) fun x' ↦ by simpa [Real.norm_eq_abs] using f.abs_apply_le_norm x'
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb

lemma markovOp_comp (R Q : Kernel X X) [IsMarkovKernel R] [IsMarkovKernel Q]
    (f : BoundedMeasurable X) :
    markovOp (R ∘ₖ Q) f = markovOp Q (markovOp R f) := by
  ext x
  simp only [markovOp_apply]
  exact Kernel.integral_comp (f.integrable ((R ∘ₖ Q) x))

theorem isMarkovKernel_pow (Q : Kernel X X) [IsMarkovKernel Q] (n : ℕ) :
    IsMarkovKernel (Q ^ n) := by
  induction n with
  | zero => rw [_root_.pow_zero]; change IsMarkovKernel Kernel.id; infer_instance
  | succ n ih => exact Kernel.IsMarkovKernel.comp (Q ^ n) Q

/-- The $n$-th iterate of `markovOp Q` acts by integrating against the $n$-step kernel `Q ^ n`. -/
theorem markovOp_pow_apply (Q : Kernel X X) [IsMarkovKernel Q] (n : ℕ)
    (f : BoundedMeasurable X) (x : X) :
    ((markovOp Q ^ n) f) x = ∫ x', f x' ∂((Q ^ n) x) := by
  induction n generalizing f x with
  | zero =>
    rw [_root_.pow_zero, _root_.pow_zero]
    change f x = ∫ x', f x' ∂(Kernel.id x)
    rw [Kernel.id_apply, integral_dirac' f.toFun x f.measurable.stronglyMeasurable]
  | succ n ih =>
    have : IsMarkovKernel (Q ^ n) := isMarkovKernel_pow Q n
    rw [pow_succ', pow_succ]
    change markovOp Q ((markovOp Q ^ n) f) x = ∫ x', f x' ∂(((Q ^ n) ∘ₖ Q) x)
    rw [markovOp_apply]
    simp_rw [ih f]
    exact (Kernel.integral_comp (f.integrable (((Q ^ n) ∘ₖ Q) x))).symm

/-- Evaluating `(markovOp Q ^ n) (indicator B hB)` at $x$ yields the $n$-step transition
probability $(Q^n x).\mathrm{real}\, B$. -/
theorem markovOp_pow_indicator_apply (Q : Kernel X X) [IsMarkovKernel Q] (n : ℕ)
    {B : Set X} (hB : MeasurableSet B) (x : X) :
    ((markovOp Q ^ n) (BoundedMeasurable.indicator B hB)) x = ((Q ^ n) x).real B := by
  rw [markovOp_pow_apply]
  simp [BoundedMeasurable.indicator_apply, integral_indicator hB, Measure.real]

end MarkovOperator

section IrreducibilityDefs

/-- A linear subspace $I \subseteq b\mathsf{X}$ is a lattice ideal when $f \in I$ and
$|g| \le |f|$ imply $g \in I$. -/
def IsLatticeIdeal {X : Type*} [MeasurableSpace X]
    (I : Submodule ℝ (BoundedMeasurable X)) : Prop :=
  ∀ ⦃f g : BoundedMeasurable X⦄, f ∈ I → g.abs ≤ f.abs → g ∈ I

@[grind =]
lemma isLatticeIdeal_iff {X : Type*} [MeasurableSpace X]
    {I : Submodule ℝ (BoundedMeasurable X)} :
    IsLatticeIdeal I ↔ ∀ ⦃f g : BoundedMeasurable X⦄, f ∈ I → g.abs ≤ f.abs → g ∈ I :=
  Iff.rfl

/-- A submodule $I \subseteq b\mathsf{X}$ is invariant under a continuous linear operator $K$ when
$K(I) \subseteq I$. -/
def IsInvariantSubmodule {X : Type*} [MeasurableSpace X]
    (K : BoundedMeasurable X →L[ℝ] BoundedMeasurable X)
    (I : Submodule ℝ (BoundedMeasurable X)) : Prop :=
  ∀ ⦃f : BoundedMeasurable X⦄, f ∈ I → K f ∈ I

@[grind =]
lemma isInvariantSubmodule_iff {X : Type*} [MeasurableSpace X]
    {K : BoundedMeasurable X →L[ℝ] BoundedMeasurable X}
    {I : Submodule ℝ (BoundedMeasurable X)} :
    IsInvariantSubmodule K I ↔ ∀ ⦃f : BoundedMeasurable X⦄, f ∈ I → K f ∈ I :=
  Iff.rfl

/-- A continuous linear operator $K$ on $b\mathsf{X}$ is positive when $f \ge 0 \implies Kf \ge 0$.
-/
def IsPositiveCLM {X : Type*} [MeasurableSpace X]
    (K : BoundedMeasurable X →L[ℝ] BoundedMeasurable X) : Prop :=
  ∀ ⦃f : BoundedMeasurable X⦄, 0 ≤ f → 0 ≤ K f

@[grind =]
lemma isPositiveCLM_iff {X : Type*} [MeasurableSpace X]
    {K : BoundedMeasurable X →L[ℝ] BoundedMeasurable X} :
    IsPositiveCLM K ↔ ∀ ⦃f : BoundedMeasurable X⦄, 0 ≤ f → 0 ≤ K f :=
  Iff.rfl

/-- A positive continuous linear operator $K$ on $b\mathsf{X}$ is irreducible when the only
$K$-invariant lattice ideals are $\{0\}$ and $b\mathsf{X}$. -/
def IsIrreducibleCLM {X : Type*} [MeasurableSpace X]
    (K : BoundedMeasurable X →L[ℝ] BoundedMeasurable X) : Prop :=
  IsPositiveCLM K ∧
    ∀ I : Submodule ℝ (BoundedMeasurable X), IsLatticeIdeal I → IsInvariantSubmodule K I →
      I = ⊥ ∨ I = ⊤

lemma isIrreducibleCLM_def {X : Type*} [MeasurableSpace X]
    (K : BoundedMeasurable X →L[ℝ] BoundedMeasurable X) :
    IsIrreducibleCLM K ↔ IsPositiveCLM K ∧
      ∀ I : Submodule ℝ (BoundedMeasurable X), IsLatticeIdeal I → IsInvariantSubmodule K I →
        I = ⊥ ∨ I = ⊤ :=
  by rfl

/-- A Markov transition kernel $Q$ on $\mathsf{X}$ is strongly irreducible when its Markov
operator on $b\mathsf{X}$ is irreducible in the Banach-lattice sense. -/
def IsStronglyIrreducible {X : Type*} [MeasurableSpace X]
    (Q : Kernel X X) [IsMarkovKernel Q] : Prop :=
  IsIrreducibleCLM (markovOp Q)

@[grind =]
lemma isStronglyIrreducible_iff {X : Type*} [MeasurableSpace X]
    (Q : Kernel X X) [IsMarkovKernel Q] :
    IsStronglyIrreducible Q ↔ IsIrreducibleCLM (markovOp Q) :=
  Iff.rfl

/-- A state $y \in \mathsf{X}$ is $Q$-reachable from $x \in \mathsf{X}$ when every open
neighborhood $G$ of $y$ satisfies $Q^n(x, G) > 0$ for some $n \in \mathbb{N}$. -/
def IsReachable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (Q : Kernel X X) (x y : X) : Prop :=
  ∀ G : Set X, IsOpen G → y ∈ G → ∃ n : ℕ, 0 < ((Q ^ n) x) G

lemma isReachable_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (Q : Kernel X X) (x y : X) :
    IsReachable Q x y ↔ ∀ G : Set X, IsOpen G → y ∈ G → ∃ n : ℕ, 0 < ((Q ^ n) x) G :=
  Iff.rfl

/-- A transition kernel $Q$ on $\mathsf{X}$ is open set irreducible when every $y \in \mathsf{X}$
is $Q$-reachable from every $x \in \mathsf{X}$. -/
def IsOpenSetIrreducible {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (Q : Kernel X X) : Prop :=
  ∀ x y : X, IsReachable Q x y

@[grind =]
lemma isOpenSetIrreducible_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {Q : Kernel X X} :
    IsOpenSetIrreducible Q ↔ ∀ x y : X, IsReachable Q x y :=
  Iff.rfl

/-- Given a measure $\pi$ on $\mathsf{X}$, a transition kernel $Q$ is $\pi$-irreducible when, for
every $x \in \mathsf{X}$ and every measurable set $B$ with $\pi(B) > 0$, there exists
$n \in \mathbb{N}$ such that $Q^n(x, B) > 0$. -/
def IsMeasureIrreducible {X : Type*} [MeasurableSpace X]
    (Q : Kernel X X) (π : Measure X) : Prop :=
  ∀ x : X, ∀ B : Set X, MeasurableSet B → 0 < π B → ∃ n : ℕ, 0 < ((Q ^ n) x) B

lemma isMeasureIrreducible_def {X : Type*} [MeasurableSpace X]
    (Q : Kernel X X) (π : Measure X) :
    IsMeasureIrreducible Q π ↔
      ∀ x : X, ∀ B : Set X, MeasurableSet B → 0 < π B → ∃ n : ℕ, 0 < ((Q ^ n) x) B :=
  Iff.rfl

/-- A transition kernel $Q$ on $\mathsf{X}$ is weakly irreducible when there exists a measure
$\pi$ assigning positive measure to all nonempty open sets such that $Q$ is $\pi$-irreducible. -/
def IsWeaklyIrreducible {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (Q : Kernel X X) : Prop :=
  ∃ π : Measure X, (∀ G : Set X, IsOpen G → G.Nonempty → 0 < π G) ∧ IsMeasureIrreducible Q π

lemma isWeaklyIrreducible_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (Q : Kernel X X) :
    IsWeaklyIrreducible Q ↔
      ∃ π : Measure X, (∀ G : Set X, IsOpen G → G.Nonempty → 0 < π G) ∧ IsMeasureIrreducible Q π :=
  Iff.rfl

/-- A state $y \in \mathsf{X}$ is $Q$-accessible from $x \in \mathsf{X}$ when
$Q^m(x, \{y\}) > 0$ for some $m \in \mathbb{N}$. -/
def IsAccessible {X : Type*} [MeasurableSpace X] (Q : Kernel X X) (x y : X) : Prop :=
  ∃ m : ℕ, 0 < ((Q ^ m) x) {y}

@[grind =]
lemma isAccessible_iff {X : Type*} [MeasurableSpace X] {Q : Kernel X X} {x y : X} :
    IsAccessible Q x y ↔ ∃ m : ℕ, 0 < ((Q ^ m) x) {y} :=
  Iff.rfl

/-- A transition kernel $Q$ on $\mathsf{X}$ is discretely irreducible when every pair of states is
mutually $Q$-accessible. -/
def IsDiscretelyIrreducible {X : Type*} [MeasurableSpace X] (Q : Kernel X X) : Prop :=
  ∀ x y : X, IsAccessible Q x y ∧ IsAccessible Q y x

lemma isDiscretelyIrreducible_def {X : Type*} [MeasurableSpace X] (Q : Kernel X X) :
    IsDiscretelyIrreducible Q ↔ ∀ x y : X, IsAccessible Q x y ∧ IsAccessible Q y x :=
  Iff.rfl

end IrreducibilityDefs

end Papers.arxiv_2411_11062
