module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.RootedCountable
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Forward-Backward Metric Space and Polish Topology on `RootedDigraphSpace`

This module constructs the ultrametric Polish space structure on `RootedDigraphSpace`
(`\mathscr{G}_\star`, `def: Metric Space on Marked rooted graphs` of `arXiv:2403.02137v1`):

1. **Agreement radius and ultrametric**:
   `agreeRadius` (`R^\star`), `fbDist` (`1 / (R^\star + 1)`), ultrametric inequality
   `fbDist_triangle_max`, and `instMetricSpaceRootedDigraphSpace`.
2. **Continuity of local functions**:
   `localConstContinuous`, `continuous_ballClass`, `localConstBCF`, and `localConstBCF_apply`.
3. **Completeness, separability, Polish, and Borel structure**:
   `instCompleteSpaceRootedDigraphSpace` (via direct limit of stabilized `k`-balls),
   `instSeparableSpaceRootedDigraphSpace`, `instPolishSpaceRootedDigraphSpace`,
   `instMeasurableSpaceRootedDigraphSpace`, and `instBorelSpaceRootedDigraphSpace`.

## Main declarations

- `Papers.«arxiv-2403.02137».agreeRadius`, `Papers.«arxiv-2403.02137».fbDist`,
  `Papers.«arxiv-2403.02137».localConstBCF`
- `Papers.«arxiv-2403.02137».instMetricSpaceRootedDigraphSpace`,
  `Papers.«arxiv-2403.02137».instCompleteSpaceRootedDigraphSpace`,
  `Papers.«arxiv-2403.02137».instSeparableSpaceRootedDigraphSpace`,
  `Papers.«arxiv-2403.02137».instPolishSpaceRootedDigraphSpace`,
  `Papers.«arxiv-2403.02137».instBorelSpaceRootedDigraphSpace`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - `def: Metric Space on Marked rooted graphs` (lines 489-504): `agreeRadius`, `fbDist`,
    `instMetricSpaceRootedDigraphSpace`, `instPolishSpaceRootedDigraphSpace`.
-/

public section

open Filter Finset Function TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2403_02137

section MetricAndPolish

/-- Predicate asserting that `x` and `y` have isomorphic `k`-balls for all `1 ≤ k ≤ r`. -/
def agreeNatPred (x y : RootedDigraphSpace) (r : ℕ) : Prop :=
  ∀ k : ℕ, ∀ hk : 1 ≤ k, k ≤ r → ballClass k hk x = ballClass k hk y

private theorem agreeNatPred_zero (x y : RootedDigraphSpace) : agreeNatPred x y 0 :=
  fun _ _ h0 ↦ by omega

private theorem agreeNatPred_of_le {x y : RootedDigraphSpace} {r : ℕ} (hr : 1 ≤ r)
    (h : ballClass r hr x = ballClass r hr y) : agreeNatPred x y r :=
  fun _ hk hkr ↦ ballClass_of_le hk hkr (by simpa using h)

/-- Extended agreement radius `R^\star(x, y) ∈ ℕ∞` of two rooted digraph equivalence classes
(`def: Metric Space on Marked rooted graphs`, `R^\star = sup {r ≥ 0 : B_r(x) ≅ B_r(y)}`). -/
noncomputable def agreeRadius (x y : RootedDigraphSpace) : ℕ∞ :=
  ⨆ r : { r : ℕ // agreeNatPred x y r }, (r.1 : ℕ∞)

lemma agreeRadius_def (x y : RootedDigraphSpace) :
    agreeRadius x y = ⨆ r : { r : ℕ // agreeNatPred x y r }, (r.1 : ℕ∞) := by rfl

theorem le_agreeRadius_iff {x y : RootedDigraphSpace} {r : ℕ} (hr : 1 ≤ r) :
    (r : ℕ∞) ≤ agreeRadius x y ↔ ballClass r hr x = ballClass r hr y := by
  classical
  constructor
  · intro hle
    by_cases htop : agreeRadius x y = ⊤
    · have hnot : ¬ ∀ m : ℕ, (agreeNatPred x y m → m ≤ r) := by
        intro hall
        have hle_r : agreeRadius x y ≤ r := iSup_le fun s ↦ Nat.cast_le.mpr (hall s.1 s.2)
        rw [htop] at hle_r
        exact absurd hle_r (not_le.mpr (ENat.natCast_lt_top r))
      push Not at hnot
      obtain ⟨m, hm, hrm⟩ := hnot
      exact hm r hr hrm.le
    · have hmem : ∃ s : { k : ℕ // agreeNatPred x y k }, (s.1 : ℕ∞) = agreeRadius x y := by
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
        have hle_k : ⨆ s : { m : ℕ // agreeNatPred x y m }, (s.1 : ℕ∞) ≤ (k : ℕ∞) := hk.symm.le
        have hbdd : ∀ s : { m : ℕ // agreeNatPred x y m }, s.1 ≤ k :=
          fun s ↦ Nat.cast_le.mp ((le_iSup (fun s : { m : ℕ // agreeNatPred x y m } ↦
            (s.1 : ℕ∞)) s).trans hle_k)
        let S : Finset ℕ := (Finset.range (k + 1)).filter fun m ↦ agreeNatPred x y m
        have hS0 : 0 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), agreeNatPred_zero x y⟩
        have hSne : S.Nonempty := ⟨0, hS0⟩
        let m₀ := S.max' hSne
        have hm₀ : m₀ ∈ S := S.max'_mem hSne
        have hm₀_pred : agreeNatPred x y m₀ := (Finset.mem_filter.mp hm₀).2
        have hle_m₀ : agreeRadius x y ≤ m₀ := by
          refine iSup_le fun s ↦ Nat.cast_le.mpr ?_
          exact Finset.le_max' S s.1 (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd s)), s.2⟩)
        have hm₀_le : (m₀ : ℕ∞) ≤ agreeRadius x y :=
          le_iSup (fun s : { m : ℕ // agreeNatPred x y m } ↦ (s.1 : ℕ∞)) ⟨m₀, hm₀_pred⟩
        exact ⟨⟨m₀, hm₀_pred⟩, le_antisymm hm₀_le hle_m₀⟩
      obtain ⟨s, hs⟩ := hmem
      have hrs : r ≤ s.1 := Nat.cast_le.mp (hle.trans hs.symm.le)
      exact s.2 r hr hrs
  · intro h
    exact le_iSup_of_le ⟨r, agreeNatPred_of_le hr h⟩ le_rfl

theorem agreeRadius_eq_top_iff {x y : RootedDigraphSpace} :
    agreeRadius x y = ⊤ ↔ x = y := by
  rw [eq_iff_forall_ballClass_eq]
  constructor
  · intro h r hr
    exact (le_agreeRadius_iff hr).mp (h ▸ le_top)
  · intro h
    rw [eq_top_iff]
    by_contra hne
    have hlt_top : agreeRadius x y < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hne (htop ▸ le_rfl)
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hlt_top.ne
    have hlt : agreeRadius x y < (r + 1 : ℕ) := by
      rw [← hr]; exact_mod_cast Nat.lt_succ_self r
    have hle : ((r + 1 : ℕ) : ℕ∞) ≤ agreeRadius x y :=
      (le_agreeRadius_iff (Nat.succ_pos r)).mpr (h (r + 1) (Nat.succ_pos r))
    exact not_le.mpr hlt hle

@[simp]
theorem agreeRadius_self (x : RootedDigraphSpace) : agreeRadius x x = ⊤ :=
  agreeRadius_eq_top_iff.mpr rfl

theorem agreeRadius_comm (x y : RootedDigraphSpace) : agreeRadius x y = agreeRadius y x := by
  have heq : ∀ r : ℕ, agreeNatPred x y r ↔ agreeNatPred y x r := by
    intro r
    simp only [agreeNatPred, eq_comm]
  refine le_antisymm (iSup_le fun r ↦ ?_) (iSup_le fun r ↦ ?_)
  · exact le_iSup (fun s : { m : ℕ // agreeNatPred y x m } ↦ (s.1 : ℕ∞))
      ⟨r.1, (heq r.1).mp r.2⟩
  · exact le_iSup (fun s : { m : ℕ // agreeNatPred x y m } ↦ (s.1 : ℕ∞))
      ⟨r.1, (heq r.1).mpr r.2⟩

theorem min_agreeRadius_le {x y z : RootedDigraphSpace} :
    min (agreeRadius x y) (agreeRadius y z) ≤ agreeRadius x z := by
  by_contra hlt
  push Not at hlt
  have hxz : agreeRadius x z ≠ ⊤ := hlt.ne_top
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hxz
  have hle : ((r + 1 : ℕ) : ℕ∞) ≤ min (agreeRadius x y) (agreeRadius y z) := by
    rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top r), hr]
    exact hlt
  rw [le_min_iff, le_agreeRadius_iff (Nat.succ_pos r),
    le_agreeRadius_iff (Nat.succ_pos r)] at hle
  have hxz_le : ((r + 1 : ℕ) : ℕ∞) ≤ agreeRadius x z :=
    (le_agreeRadius_iff (Nat.succ_pos r)).mpr (hle.1.trans hle.2)
  rw [← hr] at hxz_le
  exact absurd hxz_le (not_le.mpr (by exact_mod_cast Nat.lt_succ_self r))

/-- Forward-backward distance `d_{\mathscr{G}_\star}(x, y) = 1 / (R^\star(x, y) + 1)` on
`RootedDigraphSpace` (`0` when `R^\star = ∞`; `def: Metric Space on Marked rooted graphs`). -/
noncomputable def fbDist (x y : RootedDigraphSpace) : ℝ :=
  if _ : agreeRadius x y = ⊤ then 0 else 1 / ((agreeRadius x y).toNat + 1 : ℝ)

lemma fbDist_eq_of_ne_top {x y : RootedDigraphSpace} (h : agreeRadius x y ≠ ⊤) :
    fbDist x y = 1 / ((agreeRadius x y).toNat + 1 : ℝ) := by
  simp [fbDist, h]

@[simp]
theorem fbDist_self (x : RootedDigraphSpace) : fbDist x x = 0 := by
  simp [fbDist]

theorem fbDist_nonneg (x y : RootedDigraphSpace) : 0 ≤ fbDist x y := by
  unfold fbDist
  split_ifs
  · exact le_rfl
  · positivity

theorem fbDist_le_one (x y : RootedDigraphSpace) : fbDist x y ≤ 1 := by
  unfold fbDist
  split_ifs
  · exact zero_le_one
  · exact div_le_one_of_le₀
      (by linarith [show (0 : ℝ) ≤ (agreeRadius x y).toNat by positivity]) (by positivity)

theorem fbDist_comm (x y : RootedDigraphSpace) : fbDist x y = fbDist y x := by
  simp only [fbDist, agreeRadius_comm]

theorem fbDist_eq_zero_iff {x y : RootedDigraphSpace} : fbDist x y = 0 ↔ x = y := by
  unfold fbDist
  rw [← agreeRadius_eq_top_iff]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false, one_div, inv_eq_zero]
    positivity

theorem fbDist_lt_inv_iff {x y : RootedDigraphSpace} {r : ℕ} (hr : 1 ≤ r) :
    fbDist x y < 1 / (r : ℝ) ↔ ballClass r hr x = ballClass r hr y := by
  rw [← le_agreeRadius_iff hr]
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  by_cases htop : agreeRadius x y = ⊤
  · simp [fbDist, htop, hrpos]
  · rw [fbDist_eq_of_ne_top htop]
    set m : ℕ := (agreeRadius x y).toNat
    have hm : agreeRadius x y = m := (ENat.natCast_toNat htop).symm
    rw [hm, Nat.cast_le, one_div_lt_one_div (by positivity) hrpos]
    norm_cast
    omega

theorem fbDist_le_inv_succ_iff {x y : RootedDigraphSpace} {r : ℕ} (hr : 1 ≤ r) :
    fbDist x y ≤ 1 / ((r : ℝ) + 1) ↔ ballClass r hr x = ballClass r hr y := by
  rw [← le_agreeRadius_iff hr]
  by_cases htop : agreeRadius x y = ⊤
  · simp only [fbDist, htop, ↓reduceDIte, one_div, le_top, iff_true]
    positivity
  · rw [fbDist_eq_of_ne_top htop]
    set m : ℕ := (agreeRadius x y).toNat
    have hm : agreeRadius x y = m := (ENat.natCast_toNat htop).symm
    rw [hm, Nat.cast_le, one_div_le_one_div (by positivity) (by positivity)]
    norm_cast
    omega

/-- Ultrametric inequality for `fbDist` (`d(x, z) ≤ max (d(x, y)) (d(y, z))`). -/
theorem fbDist_triangle_max (x y z : RootedDigraphSpace) :
    fbDist x z ≤ max (fbDist x y) (fbDist y z) := by
  by_cases hxy : agreeRadius x y = ⊤
  · rw [agreeRadius_eq_top_iff] at hxy; subst hxy; exact le_max_right _ _
  by_cases hyz : agreeRadius y z = ⊤
  · rw [agreeRadius_eq_top_iff] at hyz; subst hyz; exact le_max_left _ _
  by_cases hxz : agreeRadius x z = ⊤
  · have hxz0 : fbDist x z = 0 := by simp [fbDist, hxz]
    rw [hxz0]
    exact le_max_of_le_left (fbDist_nonneg x y)
  have hle : min (agreeRadius x y) (agreeRadius y z) ≤ agreeRadius x z := min_agreeRadius_le
  have hnat : min (agreeRadius x y).toNat (agreeRadius y z).toNat ≤ (agreeRadius x z).toNat := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hxz]
    refine le_trans (le_min ?_ ?_) hle
    · rw [← ENat.natCast_toNat hxy]; exact Nat.cast_le.mpr (min_le_left _ _)
    · rw [← ENat.natCast_toNat hyz]; exact Nat.cast_le.mpr (min_le_right _ _)
  rw [fbDist_eq_of_ne_top hxy, fbDist_eq_of_ne_top hyz, fbDist_eq_of_ne_top hxz]
  rcases min_cases (agreeRadius x y).toNat (agreeRadius y z).toNat with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · refine le_max_of_le_left ?_
    rw [one_div_le_one_div (by positivity) (by positivity)]
    exact_mod_cast Nat.succ_le_succ (hmin ▸ hnat)
  · refine le_max_of_le_right ?_
    rw [one_div_le_one_div (by positivity) (by positivity)]
    exact_mod_cast Nat.succ_le_succ (hmin ▸ hnat)

theorem fbDist_triangle (x y z : RootedDigraphSpace) :
    fbDist x z ≤ fbDist x y + fbDist y z :=
  (fbDist_triangle_max x y z).trans
    (max_le (le_add_of_nonneg_right (fbDist_nonneg y z))
      (le_add_of_nonneg_left (fbDist_nonneg x y)))

/-- Canonical ultrametric `MetricSpace` instance on `RootedDigraphSpace` (`\mathscr{G}_\star`). -/
noncomputable instance instMetricSpaceRootedDigraphSpace : MetricSpace RootedDigraphSpace where
  dist := fbDist
  dist_self := fbDist_self
  dist_comm := fbDist_comm
  dist_triangle := fbDist_triangle
  eq_of_dist_eq_zero := fun h ↦ fbDist_eq_zero_iff.mp h

theorem dist_eq_fbDist (x y : RootedDigraphSpace) : dist x y = fbDist x y := rfl

theorem ballClass_eq_of_dist_lt {r : ℕ} (hr : 1 ≤ r) {x y : RootedDigraphSpace}
    (h : dist x y < 1 / (r : ℝ)) : ballClass r hr x = ballClass r hr y :=
  (fbDist_lt_inv_iff hr).mp h

theorem dist_lt_of_ballClass_eq {r : ℕ} (hr : 1 ≤ r) {x y : RootedDigraphSpace}
    (h : ballClass r hr x = ballClass r hr y) : dist x y < 1 / (r : ℝ) :=
  (fbDist_lt_inv_iff hr).mpr h

theorem dist_ballClass_le (r : ℕ) (hr : 1 ≤ r) (x : RootedDigraphSpace) :
    dist (ballClass r hr x) x ≤ 1 / ((r : ℝ) + 1) := by
  rw [dist_eq_fbDist, fbDist_le_inv_succ_iff hr, ballClass_ballClass]

/-- Any function factoring through `ballClass r hr` for some `r ≥ 1` is continuous on
`RootedDigraphSpace`. -/
theorem localConstContinuous {β : Type*} [TopologicalSpace β] {r : ℕ} (hr : 1 ≤ r)
    (f : RootedDigraphSpace → β)
    (hf : ∀ x y : RootedDigraphSpace, ballClass r hr x = ballClass r hr y → f x = f y) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_const_nhds.congr' ?_
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds x (one_div_pos.mpr (Nat.cast_pos.mpr hr)))
    fun y hy ↦ ?_
  rw [Metric.mem_ball] at hy
  exact (hf y x (ballClass_eq_of_dist_lt hr hy)).symm

theorem continuous_ballClass (r : ℕ) (hr : 1 ≤ r) : Continuous (ballClass r hr) :=
  localConstContinuous hr (ballClass r hr) fun _ _ h ↦ h

/-- Canonical `BoundedContinuousFunction` lift of a bounded function on `RootedDigraphSpace` that
depends only on the `r`-ball around the root. -/
noncomputable def localConstBCF {r : ℕ} (hr : 1 ≤ r) (f : RootedDigraphSpace → ℝ)
    (hf : ∀ x y : RootedDigraphSpace, ballClass r hr x = ballClass r hr y → f x = f y)
    (C : ℝ) (hC : ∀ x : RootedDigraphSpace, |f x| ≤ C) : RootedDigraphSpace →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, localConstContinuous hr f hf⟩ (2 * max C 0) fun x y ↦ by
    have hx : |f x| ≤ max C 0 := (hC x).trans (le_max_left C 0)
    have hy : |f y| ≤ max C 0 := (hC y).trans (le_max_left C 0)
    rw [Real.dist_eq]
    exact (abs_sub (f x) (f y)).trans (by linarith)

@[simp]
theorem localConstBCF_apply {r : ℕ} (hr : 1 ≤ r) (f : RootedDigraphSpace → ℝ)
    (hf : ∀ x y : RootedDigraphSpace, ballClass r hr x = ballClass r hr y → f x = f y)
    (C : ℝ) (hC : ∀ x : RootedDigraphSpace, |f x| ≤ C) (x : RootedDigraphSpace) :
    localConstBCF hr f hf C hC x = f x := by
  simp [localConstBCF]

end MetricAndPolish

section CompletenessAndPolish

private def transFunIter {B : ℕ → Type} (eStep : ∀ k : ℕ, B k → B (k + 1)) :
    ∀ (d i : ℕ), B i → B (i + d)
  | 0, _, x => x
  | d + 1, i, x => eStep (i + d) (transFunIter eStep d i x)

private def recShift {B : ℕ → Type} (eStep : ∀ k : ℕ, B k → B (k + 1))
    {i j : ℕ} (hij : i ≤ j) (x : B i) : B j :=
  cast (congrArg B (Nat.add_sub_of_le hij)) (transFunIter eStep (j - i) i x)

private lemma recShift_refl {B : ℕ → Type} (eStep : ∀ k : ℕ, B k → B (k + 1))
    (i : ℕ) (x : B i) : recShift eStep (le_refl i) x = x := by
  dsimp [recShift]
  have hz : i - i = 0 := Nat.sub_self i
  have h1 : ∀ (d : ℕ) (hd : d = 0) (he : i + d = i),
      cast (congrArg B he) (transFunIter eStep d i x) = x := by
    rintro _ rfl _; rfl
  exact h1 (i - i) hz (Nat.add_sub_of_le (le_refl i))

private lemma recShift_succ {B : ℕ → Type} (eStep : ∀ k : ℕ, B k → B (k + 1))
    {i j : ℕ} (hij : i ≤ j) (x : B i) :
    recShift eStep (hij.trans (Nat.le_succ j)) x = eStep j (recShift eStep hij x) := by
  dsimp [recShift]
  have hgen : ∀ (d d1 : ℕ), d1 = d + 1 → ∀ (hj : i + d = j)
      (he1 : i + d1 = j + 1) (he2 : i + d = j),
      cast (congrArg B he1) (transFunIter eStep d1 i x) =
        eStep j (cast (congrArg B he2) (transFunIter eStep d i x)) := by
    intro d _ rfl rfl _ _; rfl
  exact hgen (j - i) (j + 1 - i) (by omega) (Nat.add_sub_of_le hij)
    (Nat.add_sub_of_le (hij.trans (Nat.le_succ j))) (Nat.add_sub_of_le hij)

private lemma recShift_trans {B : ℕ → Type} (eStep : ∀ k : ℕ, B k → B (k + 1))
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : B i) :
    recShift eStep hjk (recShift eStep hij x) = recShift eStep (hij.trans hjk) x := by
  induction hjk with
  | refl => rw [recShift_refl]
  | @step m hm ih =>
    rw [recShift_succ eStep hm, ih, recShift_succ eStep (hij.trans hm)]

private noncomputable def monotoneFindNseq (stepN : ℕ → ℕ) : ℕ → ℕ
  | 0 => stepN 0
  | k + 1 => max (monotoneFindNseq stepN k) (stepN (k + 1))

private lemma monotone_monotoneFindNseq (stepN : ℕ → ℕ) : Monotone (monotoneFindNseq stepN) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private lemma le_monotoneFindNseq (stepN : ℕ → ℕ) (k : ℕ) :
    stepN k ≤ monotoneFindNseq stepN k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

private lemma recShift_inj {B : ℕ → Type} (eStep : ∀ k : ℕ, B k → B (k + 1))
    (heStep_inj : ∀ k : ℕ, Function.Injective (eStep k)) {i j : ℕ} (hij : i ≤ j) :
    Function.Injective (recShift eStep hij) := by
  induction hij with
  | refl =>
    intro x y hxy
    simpa [recShift_refl] using hxy
  | @step m hm ih =>
    intro x y hxy
    rw [recShift_succ eStep hm, recShift_succ eStep hm] at hxy
    exact ih (heStep_inj m hxy)

private def directLimRel {B : ℕ → Type} (eStep : ∀ k : ℕ, B k → B (k + 1))
    (p q : Σ k : ℕ, B k) : Prop :=
  ∃ k : ℕ, ∃ hp : p.1 ≤ k, ∃ hq : q.1 ≤ k, recShift eStep hp p.2 = recShift eStep hq q.2

private lemma directLimRel_iff {B : ℕ → Type} (eStep : ∀ k : ℕ, B k → B (k + 1))
    (heStep_inj : ∀ k : ℕ, Function.Injective (eStep k)) {p q : Σ k : ℕ, B k} {k : ℕ}
    (hp : p.1 ≤ k) (hq : q.1 ≤ k) :
    directLimRel eStep p q ↔ recShift eStep hp p.2 = recShift eStep hq q.2 := by
  constructor
  · rintro ⟨m, hpm, hqm, heq⟩
    let M := max k m
    have hkm : k ≤ M := le_max_left k m
    have hmm : m ≤ M := le_max_right k m
    have h1 : recShift eStep hkm (recShift eStep hp p.2) =
        recShift eStep (hp.trans hkm) p.2 := recShift_trans eStep hp hkm p.2
    have h2 : recShift eStep hkm (recShift eStep hq q.2) =
        recShift eStep (hq.trans hkm) q.2 := recShift_trans eStep hq hkm q.2
    have h3 : recShift eStep (hp.trans hkm) p.2 =
        recShift eStep hmm (recShift eStep hpm p.2) :=
      (recShift_trans eStep hpm hmm p.2).symm
    have h4 : recShift eStep (hq.trans hkm) q.2 =
        recShift eStep hmm (recShift eStep hqm q.2) :=
      (recShift_trans eStep hqm hmm q.2).symm
    exact recShift_inj eStep heStep_inj hkm
      (h1.trans (h3.trans ((congrArg (recShift eStep hmm) heq).trans h4.symm) |>.trans h2.symm))
  · intro h
    exact ⟨k, hp, hq, h⟩

private def directLimSetoid {B : ℕ → Type} (eStep : ∀ k : ℕ, B k → B (k + 1)) :
    Setoid (Σ k : ℕ, B k) where
  r := directLimRel eStep
  iseqv :=
    ⟨fun p ↦ ⟨p.1, le_rfl, le_rfl, rfl⟩,
      fun ⟨k, hp, hq, h⟩ ↦ ⟨k, hq, hp, h.symm⟩,
      fun {p q r} hpq hqr ↦ by
        obtain ⟨k₁, hp₁, hq₁, h1⟩ := hpq
        obtain ⟨k₂, hq₂, hr₂, h2⟩ := hqr
        let M : ℕ := max k₁ k₂
        have hpM : p.1 ≤ M := hp₁.trans (le_max_left k₁ k₂)
        have hqM1 : q.1 ≤ M := hq₁.trans (le_max_left k₁ k₂)
        have hqM2 : q.1 ≤ M := hq₂.trans (le_max_right k₁ k₂)
        have hrM : r.1 ≤ M := hr₂.trans (le_max_right k₁ k₂)
        have h1M : recShift eStep hpM p.2 = recShift eStep hqM1 q.2 := by
          rw [← recShift_trans eStep hp₁ (le_max_left k₁ k₂) p.2,
            ← recShift_trans eStep hq₁ (le_max_left k₁ k₂) q.2, h1]
        have h2M : recShift eStep hqM2 q.2 = recShift eStep hrM r.2 := by
          rw [← recShift_trans eStep hq₂ (le_max_right k₁ k₂) q.2,
            ← recShift_trans eStep hr₂ (le_max_right k₁ k₂) r.2, h2]
        exact ⟨M, hpM, hrM, h1M.trans h2M⟩⟩

private noncomputable def stepBallMap (rep : ℕ → RootedCountableDigraph)
    (hstepIso : ∀ k : ℕ,
      IsPointedDigraphIso
        (fbBallDigraph (rep k).digraph (rep k).root (k + 1))
        (fbBallRoot (rep k).digraph (rep k).root (Nat.succ_pos k))
        (fbBallDigraph (rep (k + 1)).digraph (rep (k + 1)).root (k + 1))
        (fbBallRoot (rep (k + 1)).digraph (rep (k + 1)).root (Nat.succ_pos k)))
    (k : ℕ) (x : fbBallSet (rep k).digraph (rep k).root (k + 1)) :
    fbBallSet (rep (k + 1)).digraph (rep (k + 1)).root (k + 2) :=
  let e₀ := Classical.choice (isPointedDigraphIso_iff.mp (hstepIso k))
  ⟨(e₀ x).1, fbBallSet_mono _ _ (Nat.le_succ (k + 1)) (e₀ x).2⟩

private lemma stepBallMap_inj (rep : ℕ → RootedCountableDigraph)
    (hstepIso : ∀ k : ℕ,
      IsPointedDigraphIso
        (fbBallDigraph (rep k).digraph (rep k).root (k + 1))
        (fbBallRoot (rep k).digraph (rep k).root (Nat.succ_pos k))
        (fbBallDigraph (rep (k + 1)).digraph (rep (k + 1)).root (k + 1))
        (fbBallRoot (rep (k + 1)).digraph (rep (k + 1)).root (Nat.succ_pos k)))
    (k : ℕ) : Function.Injective (stepBallMap rep hstepIso k) := by
  intro x y hxy
  classical
  let e₀ := Classical.choice (isPointedDigraphIso_iff.mp (hstepIso k))
  have hval : (e₀ x).1 = (e₀ y).1 := by
    have h1 := congrArg Subtype.val hxy
    simpa [stepBallMap] using h1
  exact e₀.injective (Subtype.ext hval)

private lemma stepBallMap_root (rep : ℕ → RootedCountableDigraph)
    (hstepIso : ∀ k : ℕ,
      IsPointedDigraphIso
        (fbBallDigraph (rep k).digraph (rep k).root (k + 1))
        (fbBallRoot (rep k).digraph (rep k).root (Nat.succ_pos k))
        (fbBallDigraph (rep (k + 1)).digraph (rep (k + 1)).root (k + 1))
        (fbBallRoot (rep (k + 1)).digraph (rep (k + 1)).root (Nat.succ_pos k)))
    (k : ℕ) :
    stepBallMap rep hstepIso k (fbBallRoot (rep k).digraph (rep k).root (Nat.succ_pos k)) =
      fbBallRoot (rep (k + 1)).digraph (rep (k + 1)).root (Nat.succ_pos (k + 1)) := by
  classical
  let e₀ := Classical.choice (isPointedDigraphIso_iff.mp (hstepIso k))
  have hrt : (e₀ (fbBallRoot (rep k).digraph (rep k).root (Nat.succ_pos k))).1 =
      (rep (k + 1)).root :=
    (congrArg Subtype.val e₀.map_root).trans (fbBallRoot_coe _ _ _)
  exact Subtype.ext (hrt.trans (fbBallRoot_coe _ _ _).symm)

private lemma stepBallMap_adj (rep : ℕ → RootedCountableDigraph)
    (hstepIso : ∀ k : ℕ,
      IsPointedDigraphIso
        (fbBallDigraph (rep k).digraph (rep k).root (k + 1))
        (fbBallRoot (rep k).digraph (rep k).root (Nat.succ_pos k))
        (fbBallDigraph (rep (k + 1)).digraph (rep (k + 1)).root (k + 1))
        (fbBallRoot (rep (k + 1)).digraph (rep (k + 1)).root (Nat.succ_pos k)))
    (k : ℕ) (x y : fbBallSet (rep k).digraph (rep k).root (k + 1)) :
    (fbBallDigraph (rep (k + 1)).digraph (rep (k + 1)).root (k + 2)).Adj
        (stepBallMap rep hstepIso k x) (stepBallMap rep hstepIso k y) ↔
      (fbBallDigraph (rep k).digraph (rep k).root (k + 1)).Adj x y := by
  classical
  let e₀ := Classical.choice (isPointedDigraphIso_iff.mp (hstepIso k))
  simpa [stepBallMap, Digraph.induce_adj] using e₀.map_adj_iff (x := x) (y := y)

private lemma stepBallMap_mem_iff (rep : ℕ → RootedCountableDigraph)
    (hstepIso : ∀ k : ℕ,
      IsPointedDigraphIso
        (fbBallDigraph (rep k).digraph (rep k).root (k + 1))
        (fbBallRoot (rep k).digraph (rep k).root (Nat.succ_pos k))
        (fbBallDigraph (rep (k + 1)).digraph (rep (k + 1)).root (k + 1))
        (fbBallRoot (rep (k + 1)).digraph (rep (k + 1)).root (Nat.succ_pos k)))
    (k : ℕ) (y : fbBallSet (rep (k + 1)).digraph (rep (k + 1)).root (k + 2)) :
    (∃ x, stepBallMap rep hstepIso k x = y) ↔
      y.1 ∈ fbBallSet (rep (k + 1)).digraph (rep (k + 1)).root (k + 1) := by
  classical
  let e₀ := Classical.choice (isPointedDigraphIso_iff.mp (hstepIso k))
  constructor
  · rintro ⟨x, rfl⟩; exact (e₀ x).2
  · intro hy
    refine ⟨e₀.symm ⟨y.1, hy⟩, Subtype.ext ?_⟩
    change (e₀ (e₀.symm ⟨y.1, hy⟩)).1 = y.1
    rw [PointedDigraphIso.apply_symm_apply]

private lemma stepBallMap_edist_lt (rep : ℕ → RootedCountableDigraph)
    (hstepIso : ∀ k : ℕ,
      IsPointedDigraphIso
        (fbBallDigraph (rep k).digraph (rep k).root (k + 1))
        (fbBallRoot (rep k).digraph (rep k).root (Nat.succ_pos k))
        (fbBallDigraph (rep (k + 1)).digraph (rep (k + 1)).root (k + 1))
        (fbBallRoot (rep (k + 1)).digraph (rep (k + 1)).root (Nat.succ_pos k)))
    (k : ℕ) (x : fbBallSet (rep k).digraph (rep k).root (k + 1)) {m : ℕ} (hm : m ≤ k + 1) :
    ((rep (k + 1)).digraph.edist (stepBallMap rep hstepIso k x).1 (rep (k + 1)).root < m ↔
      (rep k).digraph.edist x.1 (rep k).root < m) ∧
    ((rep (k + 1)).digraph.edist (rep (k + 1)).root (stepBallMap rep hstepIso k x).1 < m ↔
      (rep k).digraph.edist (rep k).root x.1 < m) := by
  classical
  let e₀ := Classical.choice (isPointedDigraphIso_iff.mp (hstepIso k))
  have hin : ((rep (k + 1)).digraph.edist (e₀ x).1 (rep (k + 1)).root < m ↔
      (rep k).digraph.edist x.1 (rep k).root < m) := by
    rw [← edist_fbBallDigraph_root_lt_iff (Nat.succ_pos k) hm (e₀ x), e₀.edist_root_right]
    exact edist_fbBallDigraph_root_lt_iff (Nat.succ_pos k) hm x
  have hout : ((rep (k + 1)).digraph.edist (rep (k + 1)).root (e₀ x).1 < m ↔
      (rep k).digraph.edist (rep k).root x.1 < m) := by
    rw [← edist_root_fbBallDigraph_lt_iff (Nat.succ_pos k) hm (e₀ x), e₀.edist_root_left]
    exact edist_root_fbBallDigraph_lt_iff (Nat.succ_pos k) hm x
  exact ⟨hin, hout⟩

/-- Direct-limit completeness of `RootedDigraphSpace` under `fbDist`: given a Cauchy sequence
`u : ℕ → RootedDigraphSpace`, we select indices `Nseq k` where `ballClass (k + 1)` stabilizes,
choose `RootedCountableDigraph` representatives `rep k`, glue their finite `(k + 1)`-balls along
embeddings `eStep k : B k → B (k + 1)` into a countable direct limit quotient `Vlim`, and show
that every `(k + 1)`-ball of the limit is pointed-isomorphic to `B k`. -/
instance instCompleteSpaceRootedDigraphSpace : CompleteSpace RootedDigraphSpace := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have hN : ∀ (r : ℕ) (hr : 1 ≤ r), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ballClass r hr (u m) = ballClass r hr (u n) := by
    intro r hr
    obtain ⟨N, hN⟩ := hu (1 / (r : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hr))
    exact ⟨N, fun m hm n hn ↦ ballClass_eq_of_dist_lt hr (hN m hm n hn)⟩
  let stepN : ℕ → ℕ := fun k ↦ Nat.find (hN (k + 1) (Nat.succ_pos k))
  let Nseq : ℕ → ℕ := monotoneFindNseq stepN
  have hNseq_mono : Monotone Nseq := monotone_monotoneFindNseq stepN
  have hstep_le : ∀ k : ℕ, stepN k ≤ Nseq k := le_monotoneFindNseq stepN
  have hstab : ∀ {k m n : ℕ}, Nseq k ≤ m → Nseq k ≤ n →
      ballClass (k + 1) (Nat.succ_pos k) (u m) = ballClass (k + 1) (Nat.succ_pos k) (u n) :=
    fun hm hn ↦ Nat.find_spec (hN _ (Nat.succ_pos _)) _ ((hstep_le _).trans hm) _
      ((hstep_le _).trans hn)
  let rep : ℕ → RootedCountableDigraph := fun k ↦
    Classical.choose (exists_toRootedDigraphSpace (u (Nseq k)))
  have hrep : ∀ k : ℕ,
      toRootedDigraphSpace (rep k).digraph (rep k).root (rep k).root_ballFinite = u (Nseq k) :=
    fun k ↦ Classical.choose_spec (exists_toRootedDigraphSpace (u (Nseq k)))
  let B : ℕ → Type := fun k ↦ fbBallSet (rep k).digraph (rep k).root (k + 1)
  let BD : ∀ k : ℕ, Digraph (B k) := fun k ↦ fbBallDigraph (rep k).digraph (rep k).root (k + 1)
  let BR : ∀ k : ℕ, B k := fun k ↦ fbBallRoot (rep k).digraph (rep k).root (Nat.succ_pos k)
  have hstepIso : ∀ k : ℕ, IsPointedDigraphIso (BD k) (BR k)
      (fbBallDigraph (rep (k + 1)).digraph (rep (k + 1)).root (k + 1))
      (fbBallRoot (rep (k + 1)).digraph (rep (k + 1)).root (Nat.succ_pos k)) := by
    intro k
    rw [← ballClass_eq_iff_fbBall_iso (rep k).root_ballFinite (rep (k + 1)).root_ballFinite
      (Nat.succ_pos k), hrep k, hrep (k + 1)]
    exact hstab (le_refl (Nseq k)) (hNseq_mono (Nat.le_succ k))
  let eStep : ∀ k : ℕ, B k → B (k + 1) := stepBallMap rep hstepIso
  have heStep_inj : ∀ k : ℕ, Function.Injective (eStep k) := stepBallMap_inj rep hstepIso
  have heStep_root : ∀ k : ℕ, eStep k (BR k) = BR (k + 1) := stepBallMap_root rep hstepIso
  have heStep_adj : ∀ k : ℕ, ∀ x y : B k,
      (BD (k + 1)).Adj (eStep k x) (eStep k y) ↔ (BD k).Adj x y := stepBallMap_adj rep hstepIso
  have heStep_mem_iff : ∀ k : ℕ, ∀ y : B (k + 1),
      (∃ x : B k, eStep k x = y) ↔
        y.1 ∈ fbBallSet (rep (k + 1)).digraph (rep (k + 1)).root (k + 1) :=
    stepBallMap_mem_iff rep hstepIso
  have heStep_edist_lt : ∀ k : ℕ, ∀ x : B k, ∀ m : ℕ, m ≤ k + 1 →
      ((rep (k + 1)).digraph.edist (eStep k x).1 (rep (k + 1)).root < m ↔
        (rep k).digraph.edist x.1 (rep k).root < m) ∧
      ((rep (k + 1)).digraph.edist (rep (k + 1)).root (eStep k x).1 < m ↔
        (rep k).digraph.edist (rep k).root x.1 < m) :=
    fun k x _ hm ↦ stepBallMap_edist_lt rep hstepIso k x hm
  let σ := Σ k : ℕ, B k
  have hshift_inj : ∀ {i j : ℕ} (hij : i ≤ j), Function.Injective (recShift eStep hij) :=
    fun hij ↦ recShift_inj eStep heStep_inj hij
  have hshift_root : ∀ {i j : ℕ} (hij : i ≤ j), recShift eStep hij (BR i) = BR j := by
    intro i j hij
    induction hij with
    | refl => exact recShift_refl eStep i (BR i)
    | @step m hm ih => rw [recShift_succ eStep hm, ih, heStep_root m]
  have hshift_adj : ∀ {i j : ℕ} (hij : i ≤ j) (x y : B i),
      (BD j).Adj (recShift eStep hij x) (recShift eStep hij y) ↔ (BD i).Adj x y := by
    intro i j hij x y
    induction hij with
    | refl => rw [recShift_refl, recShift_refl]
    | @step m hm ih => rw [recShift_succ eStep hm, recShift_succ eStep hm, heStep_adj m, ih]
  have hshift_edist_lt : ∀ {i j : ℕ} (hij : i ≤ j) (x : B i) {m : ℕ}, m ≤ i + 1 →
      ((rep j).digraph.edist (recShift eStep hij x).1 (rep j).root < m ↔
        (rep i).digraph.edist x.1 (rep i).root < m) ∧
      ((rep j).digraph.edist (rep j).root (recShift eStep hij x).1 < m ↔
        (rep i).digraph.edist (rep i).root x.1 < m) := by
    intro i j hij x m hm
    induction hij with
    | refl => rw [recShift_refl]; exact ⟨Iff.rfl, Iff.rfl⟩
    | @step k hk ih =>
      have h1 := heStep_edist_lt k (recShift eStep hk x) m (hm.trans (Nat.succ_le_succ hk))
      rw [recShift_succ eStep hk]
      exact ⟨h1.1.trans ih.1, h1.2.trans ih.2⟩
  let limSetoid : Setoid σ := directLimSetoid eStep
  have hlimRel_iff : ∀ {p q : σ} {k : ℕ} (hp : p.1 ≤ k) (hq : q.1 ≤ k),
      limSetoid.r p q ↔ recShift eStep hp p.2 = recShift eStep hq q.2 :=
    fun hp hq ↦ directLimRel_iff eStep heStep_inj hp hq
  let Vlim : Type := Quotient limSetoid
  let mkLim : ∀ k : ℕ, B k → Vlim := fun k x ↦ Quotient.mk limSetoid ⟨k, x⟩
  have mkLim_inj : ∀ (k : ℕ) {x y : B k}, mkLim k x = mkLim k y → x = y := fun k {x y} hxy ↦ by
    have hrel : limSetoid.r ⟨k, x⟩ ⟨k, y⟩ := Quotient.exact hxy
    rw [hlimRel_iff (le_refl k) (le_refl k)] at hrel
    exact hshift_inj (le_refl k) hrel
  have mkLim_shift : ∀ {i j : ℕ} (hij : i ≤ j) (x : B i),
      mkLim j (recShift eStep hij x) = mkLim i x := by
    intro i j hij x
    apply Quotient.sound
    exact ⟨j, le_rfl, hij, recShift_refl eStep j (recShift eStep hij x)⟩
  let rlim : Vlim := mkLim 0 (BR 0)
  have mkLim_BR : ∀ k : ℕ, mkLim k (BR k) = rlim := fun k ↦ by
    rw [← hshift_root (Nat.zero_le k)]
    exact mkLim_shift (Nat.zero_le k) (BR 0)
  have mkLim_eStep : ∀ (k : ℕ) (x : B k), mkLim (k + 1) (eStep k x) = mkLim k x := by
    intro k x
    have hs : recShift eStep (Nat.le_succ k) x = eStep k x := by
      have h1 := recShift_succ eStep (le_refl k) x
      rwa [recShift_refl] at h1
    rw [← hs]
    exact mkLim_shift (Nat.le_succ k) x
  let Dlim : Digraph Vlim :=
    ⟨fun a b ↦ Quotient.liftOn₂ a b
      (fun p q ↦ (BD (max p.1 q.1)).Adj (recShift eStep (le_max_left _ _) p.2)
        (recShift eStep (le_max_right _ _) q.2))
      fun p₁ q₁ p₂ q₂ hp hq ↦ by
        let M := max (max p₁.1 q₁.1) (max p₂.1 q₂.1)
        have hp1 : p₁.1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
        have hq1 : q₁.1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
        have hp2 : p₂.1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
        have hq2 : q₂.1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        have hpM : recShift eStep hp1 p₁.2 = recShift eStep hp2 p₂.2 := (hlimRel_iff hp1 hp2).mp hp
        have hqM : recShift eStep hq1 q₁.2 = recShift eStep hq2 q₂.2 := (hlimRel_iff hq1 hq2).mp hq
        have hadj1 : (BD (max p₁.1 q₁.1)).Adj (recShift eStep (le_max_left _ _) p₁.2)
            (recShift eStep (le_max_right _ _) q₁.2) ↔
            (BD M).Adj (recShift eStep hp1 p₁.2) (recShift eStep hq1 q₁.2) := by
          rw [← recShift_trans eStep (le_max_left _ _) (le_max_left _ _) p₁.2,
            ← recShift_trans eStep (le_max_right _ _) (le_max_left _ _) q₁.2,
            hshift_adj (le_max_left _ _)]
        have hadj2 : (BD (max p₂.1 q₂.1)).Adj (recShift eStep (le_max_left _ _) p₂.2)
            (recShift eStep (le_max_right _ _) q₂.2) ↔
            (BD M).Adj (recShift eStep hp2 p₂.2) (recShift eStep hq2 q₂.2) := by
          rw [← recShift_trans eStep (le_max_left _ _) (le_max_right _ _) p₂.2,
            ← recShift_trans eStep (le_max_right _ _) (le_max_right _ _) q₂.2,
            hshift_adj (le_max_right _ _)]
        exact propext (hadj1.trans (by rw [hpM, hqM]; exact hadj2.symm))⟩
  have Dlim_adj_mkLim : ∀ (k : ℕ) (x y : B k),
      Dlim.Adj (mkLim k x) (mkLim k y) ↔ (BD k).Adj x y := by
    intro k x y
    change (BD (max k k)).Adj (recShift eStep (le_max_left k k) x)
      (recShift eStep (le_max_right k k) y) ↔ (BD k).Adj x y
    have hmax : max k k = k := max_self k
    have hcast : ∀ {n : ℕ} (hn : n = k) (hle1 hle2 : k ≤ n),
        (BD n).Adj (recShift eStep hle1 x) (recShift eStep hle2 y) ↔ (BD k).Adj x y := by
      rintro _ rfl _ _
      rw [recShift_refl, recShift_refl]
    exact hcast hmax (le_max_left k k) (le_max_right k k)
  have hpull : ∀ {a b : ℕ} (hab : a ≤ b) (z' : B b),
      z'.1 ∈ fbBallSet (rep b).digraph (rep b).root (a + 1) →
      ∃ u' : B a, recShift eStep hab u' = z' := by
    intro a b hab
    induction hab with
    | refl =>
      intro z' _; exact ⟨z', recShift_refl eStep a z'⟩
    | @step m hm ih' =>
      intro z' hz'
      have hz'_m : z'.1 ∈ fbBallSet (rep (m + 1)).digraph (rep (m + 1)).root (m + 1) :=
        fbBallSet_mono _ _ (Nat.succ_le_succ hm) hz'
      obtain ⟨z_m, hzm⟩ := (heStep_mem_iff m z').mpr hz'_m
      have hzm_a : z_m.1 ∈ fbBallSet (rep m).digraph (rep m).root (a + 1) := by
        rw [mem_fbBallSet_iff, min_lt_iff] at hz' ⊢
        rcases hz' with h1 | h2
        · left
          rw [← hzm] at h1
          exact (heStep_edist_lt m z_m (a + 1) (Nat.succ_le_succ hm)).1.mp h1
        · right
          rw [← hzm] at h2
          exact (heStep_edist_lt m z_m (a + 1) (Nat.succ_le_succ hm)).2.mp h2
      obtain ⟨u', hu'⟩ := ih' z_m hzm_a
      refine ⟨u', ?_⟩
      rw [recShift_succ eStep hm, hu', hzm]
  have hwalk_to : ∀ (L : ℕ) (z : Vlim), Dlim.edist z rlim ≤ L →
      ∃ x : B L, mkLim L x = z ∧ (rep L).digraph.edist x.1 (rep L).root ≤ L := by
    intro L
    induction L with
    | zero =>
      intro z hz
      have hzr : z = rlim := Digraph.edist_eq_zero_iff.mp (le_antisymm hz bot_le)
      subst hzr
      refine ⟨BR 0, mkLim_BR 0, by simp [BR]⟩
    | succ L ih =>
      intro z hz
      by_cases hzL : Dlim.edist z rlim ≤ L
      · obtain ⟨x, rfl, hx⟩ := ih z hzL
        refine ⟨eStep L x, mkLim_eStep L x, ?_⟩
        have htop : (rep L).digraph.edist x.1 (rep L).root < ((L + 1 : ℕ) : ℕ∞) :=
          hx.trans_lt (by exact_mod_cast Nat.lt_succ_self L)
        set m := ((rep L).digraph.edist x.1 (rep L).root).toNat
        have hm : (rep L).digraph.edist x.1 (rep L).root = m :=
          (ENat.natCast_toNat htop.ne_top).symm
        have hmk : m ≤ L := Nat.lt_succ_iff.mp (Nat.cast_lt.mp (hm ▸ htop))
        have heq := (heStep_edist_lt L x (m + 1) (by omega)).1.mpr
          (by rw [hm, Nat.cast_lt]; exact Nat.lt_succ_self m)
        have hle1 : (rep (L + 1)).digraph.edist (eStep L x).1 (rep (L + 1)).root ≤ m :=
          Order.le_of_lt_add_one (by simpa using heq)
        exact hle1.trans (by exact_mod_cast hmk.trans (Nat.le_succ L))
      · have hne : Dlim.edist z rlim ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hz
        set d := (Dlim.edist z rlim).toNat
        have hd : Dlim.edist z rlim = d := (ENat.natCast_toNat hne).symm
        have hd_eq : d = L + 1 := by
          have h1 : d ≤ L + 1 := ENat.toNat_le_of_le_natCast hz
          have h2 : ¬ d ≤ L := fun h ↦ hzL (hd ▸ Nat.cast_le.mpr h)
          omega
        rw [hd_eq] at hd
        obtain ⟨w, hzw, hwr⟩ := exists_vertex_edist_eq_of_le hd (Nat.le_succ L)
        have hzw1 : Dlim.edist z w = 1 := by rw [show L + 1 - L = 1 by omega] at hzw; exact hzw
        have hadj : Dlim.Adj z w := (Digraph.edist_eq_one_iff.mp hzw1).1
        obtain ⟨xw, rfl, hxw⟩ := ih w hwr.le
        rcases Quotient.exists_rep z with ⟨⟨n, y⟩, rfl⟩
        let M := max n (L + 1)
        have hadjM : (BD M).Adj (recShift eStep (le_max_left n (L + 1)) y)
            (recShift eStep (le_max_right n (L + 1)) (eStep L xw)) := by
          rw [← Dlim_adj_mkLim M, mkLim_shift (le_max_left n (L + 1)) y,
            mkLim_shift (le_max_right n (L + 1)) (eStep L xw), mkLim_eStep L xw]
          exact hadj
        have hxw_lt : (rep L).digraph.edist xw.1 (rep L).root < ((L + 1 : ℕ) : ℕ∞) :=
          hxw.trans_lt (by exact_mod_cast Nat.lt_succ_self L)
        have hxwM : (rep M).digraph.edist
            (recShift eStep (le_max_right n (L + 1)) (eStep L xw)).1
            (rep M).root < ((L + 1 : ℕ) : ℕ∞) := by
          rw [(hshift_edist_lt (le_max_right n (L + 1)) (eStep L xw) (by omega)).1]
          exact (heStep_edist_lt L xw (L + 1) le_rfl).1.mpr hxw_lt
        have hyM_dist : (rep M).digraph.edist (recShift eStep (le_max_left n (L + 1)) y).1
            (rep M).root ≤ ((L + 1 : ℕ) : ℕ∞) := by
          have hadjR : (rep M).digraph.Adj (recShift eStep (le_max_left n (L + 1)) y).1
              (recShift eStep (le_max_right n (L + 1)) (eStep L xw)).1 :=
            Digraph.induce_adj.mp hadjM
          have htri := (rep M).digraph.edist_triangle
            (recShift eStep (le_max_left n (L + 1)) y).1
            (recShift eStep (le_max_right n (L + 1)) (eStep L xw)).1 (rep M).root
          have h1 := (rep M).digraph.edist_le_of_adj hadjR
          have h2 : (rep M).digraph.edist
              (recShift eStep (le_max_right n (L + 1)) (eStep L xw)).1
              (rep M).root ≤ (L : ℕ∞) := Order.le_of_lt_add_one (by simpa using hxwM)
          calc (rep M).digraph.edist (recShift eStep (le_max_left n (L + 1)) y).1 (rep M).root
              ≤ 1 + (L : ℕ∞) := htri.trans (add_le_add h1 h2)
            _ = ((L + 1 : ℕ) : ℕ∞) := by push_cast; ring
        have hyM_ball : (recShift eStep (le_max_left n (L + 1)) y).1 ∈
            fbBallSet (rep M).digraph (rep M).root (L + 2) :=
          mem_fbBallSet_iff.mpr
            (min_lt_of_left_lt (hyM_dist.trans_lt (by exact_mod_cast Nat.lt_succ_self (L + 1))))
        obtain ⟨u', hu'⟩ :=
          hpull (le_max_right n (L + 1)) (recShift eStep (le_max_left n (L + 1)) y) hyM_ball
        refine ⟨u', ?_, ?_⟩
        · rw [← mkLim_shift (le_max_right n (L + 1)) u', hu',
            mkLim_shift (le_max_left n (L + 1)) y]
        · have huM : (rep M).digraph.edist (recShift eStep (le_max_right n (L + 1)) u').1
              (rep M).root < ((L + 2 : ℕ) : ℕ∞) := by
            rw [hu']
            exact hyM_dist.trans_lt (by exact_mod_cast Nat.lt_succ_self (L + 1))
          have huL : (rep (L + 1)).digraph.edist u'.1 (rep (L + 1)).root < ((L + 2 : ℕ) : ℕ∞) :=
            (hshift_edist_lt (le_max_right n (L + 1)) u' le_rfl).1.mp huM
          have huL' : (rep (L + 1)).digraph.edist u'.1 (rep (L + 1)).root <
              ((L + 1 : ℕ) : ℕ∞) + 1 := by
            have heq : (((L + 2 : ℕ) : ℕ∞)) = ((L + 1 : ℕ) : ℕ∞) + 1 := by push_cast; rfl
            exact heq ▸ huL
          exact Order.le_of_lt_add_one huL'
  have hwalk_from : ∀ (L : ℕ) (z : Vlim), Dlim.edist rlim z ≤ L →
      ∃ x : B L, mkLim L x = z ∧ (rep L).digraph.edist (rep L).root x.1 ≤ L := by
    intro L
    induction L with
    | zero =>
      intro z hz
      have hzr : z = rlim := (Digraph.edist_eq_zero_iff.mp (le_antisymm hz bot_le)).symm
      subst hzr
      refine ⟨BR 0, mkLim_BR 0, by simp [BR]⟩
    | succ L ih =>
      intro z hz
      by_cases hzL : Dlim.edist rlim z ≤ L
      · obtain ⟨x, rfl, hx⟩ := ih z hzL
        refine ⟨eStep L x, mkLim_eStep L x, ?_⟩
        have htop : (rep L).digraph.edist (rep L).root x.1 < ((L + 1 : ℕ) : ℕ∞) :=
          hx.trans_lt (by exact_mod_cast Nat.lt_succ_self L)
        set m := ((rep L).digraph.edist (rep L).root x.1).toNat
        have hm : (rep L).digraph.edist (rep L).root x.1 = m :=
          (ENat.natCast_toNat htop.ne_top).symm
        have hmk : m ≤ L := Nat.lt_succ_iff.mp (Nat.cast_lt.mp (hm ▸ htop))
        have heq := (heStep_edist_lt L x (m + 1) (by omega)).2.mpr
          (by rw [hm, Nat.cast_lt]; exact Nat.lt_succ_self m)
        have hle1 : (rep (L + 1)).digraph.edist (rep (L + 1)).root (eStep L x).1 ≤ m :=
          Order.le_of_lt_add_one (by simpa using heq)
        exact hle1.trans (by exact_mod_cast hmk.trans (Nat.le_succ L))
      · have hne : Dlim.edist rlim z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hz
        set d := (Dlim.edist rlim z).toNat
        have hd : Dlim.edist rlim z = d := (ENat.natCast_toNat hne).symm
        have hd_eq : d = L + 1 := by
          have h1 : d ≤ L + 1 := ENat.toNat_le_of_le_natCast hz
          have h2 : ¬ d ≤ L := fun h ↦ hzL (hd ▸ Nat.cast_le.mpr h)
          omega
        rw [hd_eq] at hd
        obtain ⟨w, hrw, hwz⟩ :=
          exists_vertex_edist_eq_of_le hd (Nat.one_le_iff_ne_zero.mpr (by omega))
        have hrw' : Dlim.edist rlim w ≤ L := by rw [hrw]; exact_mod_cast (by omega : L + 1 - 1 ≤ L)
        have hadj : Dlim.Adj w z := (Digraph.edist_eq_one_iff.mp hwz).1
        obtain ⟨xw, rfl, hxw⟩ := ih w hrw'
        rcases Quotient.exists_rep z with ⟨⟨n, y⟩, rfl⟩
        let M := max n (L + 1)
        have hadjM : (BD M).Adj (recShift eStep (le_max_right n (L + 1)) (eStep L xw))
            (recShift eStep (le_max_left n (L + 1)) y) := by
          rw [← Dlim_adj_mkLim M, mkLim_shift (le_max_left n (L + 1)) y,
            mkLim_shift (le_max_right n (L + 1)) (eStep L xw), mkLim_eStep L xw]
          exact hadj
        have hxw_lt : (rep L).digraph.edist (rep L).root xw.1 < ((L + 1 : ℕ) : ℕ∞) :=
          hxw.trans_lt (by exact_mod_cast Nat.lt_succ_self L)
        have hxwM : (rep M).digraph.edist (rep M).root
            (recShift eStep (le_max_right n (L + 1)) (eStep L xw)).1 < ((L + 1 : ℕ) : ℕ∞) := by
          rw [(hshift_edist_lt (le_max_right n (L + 1)) (eStep L xw) (by omega)).2]
          exact (heStep_edist_lt L xw (L + 1) le_rfl).2.mpr hxw_lt
        have hyM_dist : (rep M).digraph.edist (rep M).root
            (recShift eStep (le_max_left n (L + 1)) y).1 ≤ ((L + 1 : ℕ) : ℕ∞) := by
          have hadjR : (rep M).digraph.Adj
              (recShift eStep (le_max_right n (L + 1)) (eStep L xw)).1
              (recShift eStep (le_max_left n (L + 1)) y).1 := Digraph.induce_adj.mp hadjM
          have htri := (rep M).digraph.edist_triangle (rep M).root
            (recShift eStep (le_max_right n (L + 1)) (eStep L xw)).1
            (recShift eStep (le_max_left n (L + 1)) y).1
          have h1 := (rep M).digraph.edist_le_of_adj hadjR
          have h2 : (rep M).digraph.edist (rep M).root
              (recShift eStep (le_max_right n (L + 1)) (eStep L xw)).1 ≤ (L : ℕ∞) :=
            Order.le_of_lt_add_one (by simpa using hxwM)
          have hsum := htri.trans (add_le_add h2 h1)
          rwa [show (L : ℕ∞) + 1 = ((L + 1 : ℕ) : ℕ∞) by push_cast; ring] at hsum
        have hyM_ball : (recShift eStep (le_max_left n (L + 1)) y).1 ∈
            fbBallSet (rep M).digraph (rep M).root (L + 2) :=
          mem_fbBallSet_iff.mpr
            (min_lt_of_right_lt (hyM_dist.trans_lt (by exact_mod_cast Nat.lt_succ_self (L + 1))))
        obtain ⟨u', hu'⟩ :=
          hpull (le_max_right n (L + 1)) (recShift eStep (le_max_left n (L + 1)) y) hyM_ball
        refine ⟨u', ?_, ?_⟩
        · rw [← mkLim_shift (le_max_right n (L + 1)) u', hu',
            mkLim_shift (le_max_left n (L + 1)) y]
        · have huM : (rep M).digraph.edist (rep M).root
              (recShift eStep (le_max_right n (L + 1)) u').1 < ((L + 2 : ℕ) : ℕ∞) := by
            rw [hu']
            exact hyM_dist.trans_lt (by exact_mod_cast Nat.lt_succ_self (L + 1))
          have huL : (rep (L + 1)).digraph.edist (rep (L + 1)).root u'.1 < ((L + 2 : ℕ) : ℕ∞) :=
            (hshift_edist_lt (le_max_right n (L + 1)) u' le_rfl).2.mp huM
          have huL' : (rep (L + 1)).digraph.edist (rep (L + 1)).root u'.1 <
              ((L + 1 : ℕ) : ℕ∞) + 1 := by
            have heq : (((L + 2 : ℕ) : ℕ∞)) = ((L + 1 : ℕ) : ℕ∞) + 1 := by push_cast; rfl
            exact heq ▸ huL
          exact Order.le_of_lt_add_one huL'
  have hwalk_conv_to : ∀ (k : ℕ) (x : B k),
      (rep k).digraph.edist x.1 (rep k).root ≤ k →
      Dlim.edist (mkLim k x) rlim ≤ k := by
    intro k x hx
    have hlt : (rep k).digraph.edist x.1 (rep k).root < ((k + 1 : ℕ) : ℕ∞) :=
      hx.trans_lt (by exact_mod_cast Nat.lt_succ_self k)
    have hbd : (BD k).edist x (BR k) ≤ k := by
      set m := ((rep k).digraph.edist x.1 (rep k).root).toNat
      have hm : (rep k).digraph.edist x.1 (rep k).root = m :=
        (ENat.natCast_toNat hlt.ne_top).symm
      have hmk : m < k + 1 := Nat.cast_lt.mp (hm ▸ hlt)
      rw [(edist_fbBallDigraph_root_eq_coe_iff (Nat.succ_pos k) hmk x).mpr hm]
      exact hm ▸ hx
    have hhom : Dlim.edist (mkLim k x) rlim ≤ (BD k).edist x (BR k) := by
      rw [← mkLim_BR k]
      exact Digraph.Hom.edist_le
        ({ toFun := mkLim k, map_rel' := fun h ↦ (Dlim_adj_mkLim k _ _).mpr h } :
          (BD k).Hom Dlim) x (BR k)
    exact hhom.trans hbd
  have hwalk_conv_from : ∀ (k : ℕ) (x : B k),
      (rep k).digraph.edist (rep k).root x.1 ≤ k →
      Dlim.edist rlim (mkLim k x) ≤ k := by
    intro k x hx
    have hlt : (rep k).digraph.edist (rep k).root x.1 < ((k + 1 : ℕ) : ℕ∞) :=
      hx.trans_lt (by exact_mod_cast Nat.lt_succ_self k)
    have hbd : (BD k).edist (BR k) x ≤ k := by
      set m := ((rep k).digraph.edist (rep k).root x.1).toNat
      have hm : (rep k).digraph.edist (rep k).root x.1 = m :=
        (ENat.natCast_toNat hlt.ne_top).symm
      have hmk : m < k + 1 := Nat.cast_lt.mp (hm ▸ hlt)
      rw [(edist_root_fbBallDigraph_eq_coe_iff (Nat.succ_pos k) hmk x).mpr hm]
      exact hm ▸ hx
    have hhom : Dlim.edist rlim (mkLim k x) ≤ (BD k).edist (BR k) x := by
      rw [← mkLim_BR k]
      exact Digraph.Hom.edist_le
        ({ toFun := mkLim k, map_rel' := fun h ↦ (Dlim_adj_mkLim k _ _).mpr h } :
          (BD k).Hom Dlim) (BR k) x
    exact hhom.trans hbd
  have hball_eq_image : ∀ (k : ℕ) (z : Vlim),
      z ∈ fbBallSet Dlim rlim (k + 1) ↔ ∃ x : B k, mkLim k x = z := by
    intro k z
    constructor
    · intro hz
      rw [mem_fbBallSet_iff, min_lt_iff] at hz
      rcases hz with h1 | h2
      · obtain ⟨x, rfl, _⟩ := hwalk_to k z (Order.le_of_lt_add_one (by simpa using h1))
        exact ⟨x, rfl⟩
      · obtain ⟨x, rfl, _⟩ := hwalk_from k z (Order.le_of_lt_add_one (by simpa using h2))
        exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      have hx := mem_fbBallSet_iff.mp x.2
      rw [min_lt_iff] at hx
      rw [mem_fbBallSet_iff, min_lt_iff]
      rcases hx with h1 | h2
      · left
        exact (hwalk_conv_to k x (Order.le_of_lt_add_one (by simpa using h1))).trans_lt
          (by exact_mod_cast Nat.lt_succ_self k)
      · right
        exact (hwalk_conv_from k x (Order.le_of_lt_add_one (by simpa using h2))).trans_lt
          (by exact_mod_cast Nat.lt_succ_self k)
  have hfin_lim : IsBallFinite Dlim rlim := by
    rw [isBallFinite_def]
    intro r
    have hr : fbBallSet Dlim rlim r ⊆ fbBallSet Dlim rlim (r + 1) :=
      fbBallSet_mono Dlim rlim (Nat.le_succ r)
    refine Set.Finite.subset ?_ hr
    have heq : fbBallSet Dlim rlim (r + 1) = Set.range (mkLim r) := by
      ext z; exact hball_eq_image r z
    rw [heq]
    have : Finite (B r) := ((rep r).root_ballFinite.finite (r + 1)).to_subtype
    exact Set.finite_range (mkLim r)
  let xlim : RootedDigraphSpace := toRootedDigraphSpace Dlim rlim hfin_lim
  refine ⟨xlim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨r, hr1, hrε⟩ : ∃ r : ℕ, 1 ≤ r ∧ 1 / (r : ℝ) < ε := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact ⟨k + 1, Nat.succ_pos k, by simpa using hk⟩
  refine ⟨Nseq (r - 1), fun n hn ↦ ?_⟩
  have hball_un : ballClass r hr1 (u n) = ballClass r hr1 (u (Nseq (r - 1))) := by
    have heq : (r - 1) + 1 = r := Nat.sub_add_cancel hr1
    have hstab' := hstab (k := r - 1) (m := n) (n := Nseq (r - 1)) hn (le_refl _)
    simpa [heq] using hstab'
  have hball_lim : ballClass r hr1 xlim = ballClass r hr1 (u (Nseq (r - 1))) := by
    rw [← hrep (r - 1)]
    change ballClass r hr1 (toRootedDigraphSpace Dlim rlim hfin_lim) = _
    rw [ballClass_eq_iff_fbBall_iso]
    let k := r - 1
    have hkr : k + 1 = r := Nat.sub_add_cancel hr1
    let isoK : IsPointedDigraphIso (fbBallDigraph Dlim rlim (k + 1))
        (fbBallRoot Dlim rlim (Nat.succ_pos k)) (BD k) (BR k) := by
      let toF : fbBallSet Dlim rlim (k + 1) → B k :=
        fun z ↦ Classical.choose ((hball_eq_image k z.1).mp z.2)
      have htoF : ∀ z : fbBallSet Dlim rlim (k + 1), mkLim k (toF z) = z.1 :=
        fun z ↦ Classical.choose_spec ((hball_eq_image k z.1).mp z.2)
      let invF : B k → fbBallSet Dlim rlim (k + 1) :=
        fun x ↦ ⟨mkLim k x, (hball_eq_image k (mkLim k x)).mpr ⟨x, rfl⟩⟩
      refine isPointedDigraphIso_iff.mpr ⟨{ toIso := ?_, map_root' := ?_ }⟩
      · refine
          { toFun := toF
            invFun := invF
            left_inv := fun z ↦ Subtype.ext (htoF z)
            right_inv := fun x ↦ mkLim_inj k (htoF (invF x))
            map_rel_iff' := fun {z₁ z₂} ↦ ?_ }
        rw [Digraph.induce_adj, Digraph.induce_adj]
        change (rep k).digraph.Adj (toF z₁).1 (toF z₂).1 ↔ Dlim.Adj z₁.1 z₂.1
        rw [← htoF z₁, ← htoF z₂, Dlim_adj_mkLim]
        exact Digraph.induce_adj.symm
      · have hrt : mkLim k (BR k) = rlim := mkLim_BR k
        have hspec : mkLim k (toF (fbBallRoot Dlim rlim (Nat.succ_pos k))) = rlim := by
          simpa [fbBallRoot_coe] using htoF (fbBallRoot Dlim rlim (Nat.succ_pos k))
        exact mkLim_inj k (hspec.trans hrt.symm)
    have hcast : ∀ (m : ℕ) (hm : 1 ≤ m) (hm' : m = k + 1),
        IsPointedDigraphIso (fbBallDigraph Dlim rlim m) (fbBallRoot Dlim rlim hm)
          (fbBallDigraph (rep k).digraph (rep k).root m)
          (fbBallRoot (rep k).digraph (rep k).root hm) := by
      rintro _ _ rfl
      exact isoK
    exact hcast r hr1 hkr.symm
  have hdist : dist (u n) xlim < 1 / (r : ℝ) :=
    dist_lt_of_ballClass_eq hr1 (hball_un.trans hball_lim.symm)
  exact hdist.trans hrε

instance instSeparableSpaceRootedDigraphSpace : SeparableSpace RootedDigraphSpace := by
  classical
  have hcnt : ({ x : RootedDigraphSpace | IsFiniteSpace x }).Countable :=
    Set.countable_coe_iff.mp countable_finite_rootedDigraphSpace
  refine ⟨⟨{ x : RootedDigraphSpace | IsFiniteSpace x }, hcnt, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨r, hr1, hrε⟩ : ∃ r : ℕ, 1 ≤ r ∧ 1 / ((r : ℝ) + 1) < ε := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k + 1, Nat.succ_pos k, ?_⟩
    refine lt_trans (one_div_lt_one_div_of_lt (by positivity) ?_) hk
    push_cast; linarith
  exact ⟨ballClass r hr1 x, (dist_ballClass_le r hr1 x).trans_lt hrε,
    isFiniteSpace_ballClass r hr1 x⟩

instance instPolishSpaceRootedDigraphSpace : PolishSpace RootedDigraphSpace :=
  inferInstance

noncomputable instance instMeasurableSpaceRootedDigraphSpace :
    MeasurableSpace RootedDigraphSpace := borel RootedDigraphSpace

instance instBorelSpaceRootedDigraphSpace : BorelSpace RootedDigraphSpace := ⟨rfl⟩

end CompletenessAndPolish

end Papers.arxiv_2403_02137
