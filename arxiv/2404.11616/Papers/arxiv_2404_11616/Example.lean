module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdul Awal Hadi Ahmed, Bipan Hazarika, "On
   Abstract Nonlinear Integro-Dynamic Equations in Time Scale", arXiv:2404.11616 (v1),
   https://arxiv.org/abs/2404.11616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11616.BanachSpaces
public import Papers.arxiv_2404_11616.LocalExistence
public import Papers.arxiv_2404_11616.RefutedResults

import Mathlib.NumberTheory.Real.Irrational

/-!
# Section 3 Worked Example for `arXiv:2404.11616v1`

Formalization of the Section 3 worked example (`main.tex:793–827`):

1. **Time-scale structure of `P_ab`**: `not_isSemigroupTimeScale_P_ab`,
   `isEmpty_timeScaleSemigroup_P_ab`, and `not_mem_P_ab_two_mul_add_one_witness`.
2. **Forcing `exampleG` and `exampleF`**: `exampleG` in `AA`, `exampleF` in `AAA`, and
   verification of `(H1)` and `(H1')` with `L_F ≡ |α₁|`.
3. **Kernel `exampleH`**: `exampleH` in `bAA`, verification of `(H2)` with `L_H ≡ 2`, and
   disproof `hasH2'_exampleH_real_false` of the `(H2')` claim in `main.tex:823`.
4. **Local existence via `thm_3_1_sharp`**: `example_hasH4`, `example_localExistence`, and concrete
   `TimeScale.real` witness `example_localExistence_real`.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `main.tex` (`Example`, lines 793–827).
-/

public section

namespace Papers.arxiv_2404_11616

open Filter MeasureTheory Set Metric TimeScale
open scoped Topology

section WorkedExample

/-- `P_ab a b` fails the semigroup time-scale property (`a + b ∈ P_ab`,
`y = min (a / 2) (b / 2) ∈ P_ab`, `y < a + b`, yet `(a + b) - y ∈ (a, a + b)` is not in
`P_ab`). -/
theorem not_isSemigroupTimeScale_P_ab {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ IsSemigroupTimeScale (P_ab a b ha hb) := by
  rw [isSemigroupTimeScale_iff]
  intro hsemi
  let x : ℝ := a + b
  let y : ℝ := min (a / 2) (b / 2)
  have hx : x ∈ P_ab a b ha hb := by
    refine mem_P_ab.mpr ⟨1, ?_, ?_⟩
    · dsimp [x]; simp
    · dsimp [x]; simp [ha.le]
  have hy : y ∈ P_ab a b ha hb := by
    refine mem_P_ab.mpr ⟨0, ?_, ?_⟩
    · simp only [Nat.cast_zero, zero_mul]
      exact le_min (by linarith) (by linarith)
    · simp only [Nat.cast_zero, zero_mul, zero_add]
      exact (min_le_left _ _).trans (by linarith)
  have hyx : y < x := by
    dsimp [x, y]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsub := hsemi hx hy hyx
  obtain ⟨k, hk1, hk2⟩ := mem_P_ab.mp hsub
  have hy_pos : 0 < y := lt_min (by linarith) (by linarith)
  have hy_lt_b : y < b := (min_le_right _ _).trans_lt (by linarith)
  have hgt_a : a < x - y := by dsimp [x]; linarith
  have hlt_ab : x - y < a + b := by dsimp [x]; linarith
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add] at hk2
    linarith
  | succ m =>
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hmul : a + b ≤ ((m + 1 : ℕ) : ℝ) * (a + b) :=
      le_mul_of_one_le_left (add_pos ha hb).le hm1
    linarith

/-- Consequently, `TimeScaleSemigroup (P_ab a b ha hb) Y` is empty for every normed space
`Y` (`main.tex:801` cannot be instantiated on `P_ab` itself). -/
theorem isEmpty_timeScaleSemigroup_P_ab {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    IsEmpty (TimeScaleSemigroup (P_ab a b ha hb) Y) :=
  ⟨fun T ↦ not_isSemigroupTimeScale_P_ab ha hb T.isSemigroup⟩

/-- Sharpness witness for `main.tex:802`: in general `S = 2 m + 1` need not lie in `P_ab a b`. -/
theorem not_mem_P_ab_two_mul_add_one_witness :
    ∃ (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (m : ℕ),
      (2 * (m : ℝ) + 1) ∉ P_ab a b ha hb := by
  refine ⟨1, 2, zero_lt_one, zero_lt_two, 2, fun hmem ↦ ?_⟩
  obtain ⟨k, hk1, hk2⟩ := mem_P_ab.mp hmem
  norm_num at hk1 hk2
  rcases Nat.lt_trichotomy k 2 with hk_lt | rfl | hk_gt
  · have hk1' : (k : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hk_lt
    linarith
  · norm_num at hk1
  · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_gt
    linarith

private noncomputable def exampleDenom (s : ℝ) : ℝ :=
  2 + Real.cos s + Real.cos (Real.sqrt 2 * s)

private lemma exampleDenom_pos (s : ℝ) : 0 < exampleDenom s := by
  have h1 := Real.neg_one_le_cos s
  have h2 := Real.neg_one_le_cos (Real.sqrt 2 * s)
  refine lt_of_le_of_ne (by dsimp [exampleDenom]; linarith) fun heq ↦ ?_
  have hc1 : Real.cos s = -1 := by dsimp [exampleDenom] at heq; linarith
  have hc2 : Real.cos (Real.sqrt 2 * s) = -1 := by dsimp [exampleDenom] at heq; linarith
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp hc1
  obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.mp hc2
  have hk0 : 2 * (k : ℝ) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have hratio : Real.sqrt 2 = ((2 * m + 1 : ℤ) / (2 * k + 1 : ℤ) : ℚ) := by
    push_cast
    rw [eq_div_iff hk0]
    have hs1 : s = (2 * (k : ℝ) + 1) * Real.pi := by linarith
    have hs2 : Real.sqrt 2 * s = (2 * (m : ℝ) + 1) * Real.pi := by linarith
    have hprod : Real.sqrt 2 * ((2 * (k : ℝ) + 1) * Real.pi) =
        (2 * (m : ℝ) + 1) * Real.pi := by
      rw [← hs1, hs2]
    exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  exact irrational_sqrt_two ⟨(2 * m + 1 : ℤ) / (2 * k + 1 : ℤ), hratio.symm⟩

private lemma continuous_exampleDenom : Continuous exampleDenom := by
  unfold exampleDenom
  fun_prop

private lemma continuous_sin_inv_exampleDenom :
    Continuous (fun s : ℝ ↦ Real.sin (1 / exampleDenom s)) := by
  refine Real.continuous_sin.comp (continuous_const.div continuous_exampleDenom ?_)
  intro s
  exact (exampleDenom_pos s).ne'

/-- Principal almost automorphic term `G(s, x, y) = α₁ sin(1 / (2 + cos s + cos(√2 s))) *
(sin x + y)` from `main.tex:804, 806` (with the omitted `α₁` factor restored). -/
noncomputable def exampleG (α₁ s x y : ℝ) : ℝ :=
  α₁ * Real.sin (1 / exampleDenom s) * (Real.sin x + y)

/-- Definitional expansion of `exampleG`. -/
theorem exampleG_def (α₁ : ℝ) :
    exampleG α₁ = fun s x y ↦
      α₁ * Real.sin (1 / (2 + Real.cos s + Real.cos (Real.sqrt 2 * s))) * (Real.sin x + y) := by
  funext s x y
  rw [exampleG, exampleDenom]

/-- Evaluation lemma for `exampleG`. -/
@[simp]
theorem exampleG_apply (α₁ s x y : ℝ) :
    exampleG α₁ s x y =
      α₁ * Real.sin (1 / (2 + Real.cos s + Real.cos (Real.sqrt 2 * s))) * (Real.sin x + y) := by
  rw [exampleG_def]

/-- `exampleG α₁` is `rd`-continuous in `(s, x, y)` on any time scale `𝕋`. -/
theorem exampleG_isRdContinuous3 (𝕋 : TimeScale) (α₁ : ℝ) :
    IsRdContinuous3 𝕋 (exampleG α₁) := by
  rw [isRdContinuous3_iff]
  refine ⟨fun s _ ↦ ?_, fun x y ↦ ?_⟩
  · have hc : Continuous (fun p : ℝ × ℝ ↦ α₁ * Real.sin (1 / exampleDenom s) *
        (Real.sin p.1 + p.2)) :=
      continuous_const.mul ((Real.continuous_sin.comp continuous_fst).add continuous_snd)
    simpa [exampleG] using hc
  · have hc : Continuous (fun s : ℝ ↦ α₁ * Real.sin (1 / exampleDenom s) * (Real.sin x + y)) :=
      (continuous_const.mul continuous_sin_inv_exampleDenom).mul continuous_const
    exact TimeScale.continuousOn_isRdContinuous hc.continuousOn

private lemma shifted_exampleDenom_subsingleton (a b : ℝ) :
    Set.Subsingleton {u : ℝ | 2 + Real.cos (u + a) + Real.cos (Real.sqrt 2 * u + b) = 0} := by
  intro u₁ hu₁ u₂ hu₂
  rw [Set.mem_ofPred_eq] at hu₁ hu₂
  have h1a := Real.neg_one_le_cos (u₁ + a)
  have h1b := Real.neg_one_le_cos (Real.sqrt 2 * u₁ + b)
  have h2a := Real.neg_one_le_cos (u₂ + a)
  have h2b := Real.neg_one_le_cos (Real.sqrt 2 * u₂ + b)
  have hcos1_a : Real.cos (u₁ + a) = -1 := by linarith
  have hcos1_b : Real.cos (Real.sqrt 2 * u₁ + b) = -1 := by linarith
  have hcos2_a : Real.cos (u₂ + a) = -1 := by linarith
  have hcos2_b : Real.cos (Real.sqrt 2 * u₂ + b) = -1 := by linarith
  obtain ⟨k₁, hk₁⟩ := Real.cos_eq_neg_one_iff.mp hcos1_a
  obtain ⟨m₁, hm₁⟩ := Real.cos_eq_neg_one_iff.mp hcos1_b
  obtain ⟨k₂, hk₂⟩ := Real.cos_eq_neg_one_iff.mp hcos2_a
  obtain ⟨m₂, hm₂⟩ := Real.cos_eq_neg_one_iff.mp hcos2_b
  by_contra hne
  have hdu : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  have h1 : u₁ - u₂ = 2 * ((k₁ - k₂ : ℤ) : ℝ) * Real.pi := by push_cast; linarith
  have h2 : Real.sqrt 2 * (u₁ - u₂) = 2 * ((m₁ - m₂ : ℤ) : ℝ) * Real.pi := by
    push_cast; linarith
  have hk_ne : k₁ - k₂ ≠ 0 := by
    intro hk0
    rw [hk0, Int.cast_zero, mul_zero, zero_mul] at h1
    exact hdu h1
  have hk_neR : (k₁ : ℝ) - k₂ ≠ 0 := by
    rw [← Int.cast_sub]
    exact Int.cast_ne_zero.mpr hk_ne
  have hratio : Real.sqrt 2 = (((m₁ - m₂ : ℤ) / (k₁ - k₂ : ℤ) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hk_neR]
    push_cast at h1 h2
    have hprod : Real.sqrt 2 * (2 * ((k₁ : ℝ) - k₂) * Real.pi) =
        2 * ((m₁ : ℝ) - m₂) * Real.pi := by
      rw [← h1, h2]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact mul_right_cancel₀ h2pi (by linarith)
  exact irrational_sqrt_two ⟨(m₁ - m₂ : ℤ) / (k₁ - k₂ : ℤ), hratio.symm⟩

private lemma mod_two_pi_decomp (x : ℝ) :
    x = (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) +
      2 * Real.pi * Int.fract (x / (2 * Real.pi)) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  calc x = (x / (2 * Real.pi)) * (2 * Real.pi) := (div_mul_cancel₀ _ h2pi).symm
    _ = ((⌊x / (2 * Real.pi)⌋ : ℝ) + Int.fract (x / (2 * Real.pi))) * (2 * Real.pi) := by
        rw [Int.floor_add_fract]
    _ = (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) +
        2 * Real.pi * Int.fract (x / (2 * Real.pi)) := by ring

private lemma cos_add_mod_two_pi (u s : ℝ) :
    Real.cos (u + s) = Real.cos (u + 2 * Real.pi * Int.fract (s / (2 * Real.pi))) := by
  conv_lhs => rw [mod_two_pi_decomp s]
  rw [show u + ((⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) +
        2 * Real.pi * Int.fract (s / (2 * Real.pi))) =
      (u + 2 * Real.pi * Int.fract (s / (2 * Real.pi))) +
        (⌊s / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

private lemma cos_sub_mod_two_pi (t s a : ℝ) :
    Real.cos (t - s + a) = Real.cos (t - 2 * Real.pi * Int.fract (s / (2 * Real.pi)) + a) := by
  conv_lhs => rw [mod_two_pi_decomp s]
  rw [show t - ((⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) +
        2 * Real.pi * Int.fract (s / (2 * Real.pi))) + a =
      (t - 2 * Real.pi * Int.fract (s / (2 * Real.pi)) + a) +
        ((-⌊s / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]

private lemma exampleDenom_add_mod_two_pi (u s : ℝ) :
    exampleDenom (u + s) =
      2 + Real.cos (u + 2 * Real.pi * Int.fract (s / (2 * Real.pi))) +
        Real.cos (Real.sqrt 2 * u + 2 * Real.pi * Int.fract (Real.sqrt 2 * s / (2 * Real.pi))) := by
  rw [exampleDenom, mul_add, cos_add_mod_two_pi u s,
    cos_add_mod_two_pi (Real.sqrt 2 * u) (Real.sqrt 2 * s)]

private lemma exampleDenom_sub_mod_two_pi (t s a b : ℝ) :
    2 + Real.cos (t - s + a) + Real.cos (Real.sqrt 2 * (t - s) + b) =
      2 + Real.cos (t - 2 * Real.pi * Int.fract (s / (2 * Real.pi)) + a) +
        Real.cos (Real.sqrt 2 * t -
          2 * Real.pi * Int.fract (Real.sqrt 2 * s / (2 * Real.pi)) + b) := by
  rw [mul_sub, cos_sub_mod_two_pi t s a,
    cos_sub_mod_two_pi (Real.sqrt 2 * t) (Real.sqrt 2 * s) b]

private noncomputable def modTwoPiPair (s : ℝ) : ℝ × ℝ :=
  (2 * Real.pi * Int.fract (s / (2 * Real.pi)),
    2 * Real.pi * Int.fract (Real.sqrt 2 * s / (2 * Real.pi)))

private lemma modTwoPiPair_mem (s : ℝ) :
    modTwoPiPair s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
  ⟨⟨mul_nonneg (by positivity) (Int.fract_nonneg _),
      mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le⟩,
    ⟨mul_nonneg (by positivity) (Int.fract_nonneg _),
      mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le⟩⟩

private noncomputable def shiftedDenom (a b u : ℝ) : ℝ :=
  2 + Real.cos (u + a) + Real.cos (Real.sqrt 2 * u + b)

private noncomputable def limitSinInvDenom (a b c₀ u : ℝ) : ℝ :=
  if shiftedDenom a b u = 0 then c₀ else Real.sin (1 / shiftedDenom a b u)

private lemma tendsto_exampleDenom_fwd {s : ℕ → ℝ} {φ : ℕ → ℕ} {a b : ℝ}
    (hr1 : Tendsto (fun n ↦ (modTwoPiPair (s (φ n))).1) atTop (𝓝 a))
    (hr2 : Tendsto (fun n ↦ (modTwoPiPair (s (φ n))).2) atTop (𝓝 b)) (u : ℝ) :
    Tendsto (fun n ↦ exampleDenom (u + s (φ n))) atTop (𝓝 (shiftedDenom a b u)) := by
  have hcongr : (fun n ↦ exampleDenom (u + s (φ n))) = fun n ↦
      2 + Real.cos (u + (modTwoPiPair (s (φ n))).1) +
        Real.cos (Real.sqrt 2 * u + (modTwoPiPair (s (φ n))).2) := by
    ext n
    exact exampleDenom_add_mod_two_pi u (s (φ n))
  rw [hcongr, shiftedDenom]
  have hc1 := (Real.continuous_cos.tendsto (u + a)).comp (tendsto_const_nhds.add hr1)
  have hc2 := (Real.continuous_cos.tendsto (Real.sqrt 2 * u + b)).comp
    (tendsto_const_nhds.add hr2)
  exact (tendsto_const_nhds.add hc1).add hc2

private lemma tendsto_exampleDenom_bwd {s : ℕ → ℝ} {φ : ℕ → ℕ} {a b : ℝ}
    (hr1 : Tendsto (fun n ↦ (modTwoPiPair (s (φ n))).1) atTop (𝓝 a))
    (hr2 : Tendsto (fun n ↦ (modTwoPiPair (s (φ n))).2) atTop (𝓝 b)) (t : ℝ) :
    Tendsto (fun n ↦ shiftedDenom a b (t - s (φ n))) atTop (𝓝 (exampleDenom t)) := by
  have hcongr : (fun n ↦ shiftedDenom a b (t - s (φ n))) = fun n ↦
      2 + Real.cos (t - (modTwoPiPair (s (φ n))).1 + a) +
        Real.cos (Real.sqrt 2 * t - (modTwoPiPair (s (φ n))).2 + b) := by
    ext n
    exact exampleDenom_sub_mod_two_pi t (s (φ n)) a b
  rw [hcongr, exampleDenom]
  have hc1 : Tendsto (fun n ↦ Real.cos (t - (modTwoPiPair (s (φ n))).1 + a)) atTop
      (𝓝 (Real.cos t)) := by
    have h := (Real.continuous_cos.tendsto (t - a + a)).comp
      ((tendsto_const_nhds.sub hr1).add tendsto_const_nhds)
    rwa [sub_add_cancel] at h
  have hc2 : Tendsto (fun n ↦ Real.cos (Real.sqrt 2 * t - (modTwoPiPair (s (φ n))).2 + b)) atTop
      (𝓝 (Real.cos (Real.sqrt 2 * t))) := by
    have h := (Real.continuous_cos.tendsto (Real.sqrt 2 * t - b + b)).comp
      ((tendsto_const_nhds.sub hr2).add tendsto_const_nhds)
    rwa [sub_add_cancel] at h
  exact (tendsto_const_nhds.add hc1).add hc2

/-- `exampleG α₁` is almost automorphic in `(s, x, y)` on every time scale `𝕋`
(`main.tex:806`). -/
theorem exampleG_isAlmostAutomorphic3 (𝕋 : TimeScale) (α₁ : ℝ) :
    IsAlmostAutomorphic3 𝕋 (exampleG α₁) := by
  classical
  rw [isAlmostAutomorphic3_iff]
  refine ⟨exampleG_isRdContinuous3 𝕋 α₁, fun s _ ↦ ?_⟩
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    CompactIccSpace.isCompact_Icc.prod CompactIccSpace.isCompact_Icc
  obtain ⟨⟨a, b⟩, _, φ₁, hφ₁, hlim₁⟩ :=
    hcomp.tendsto_subseq (x := fun n ↦ modTwoPiPair (s n)) fun n ↦ modTwoPiPair_mem (s n)
  let u₀ : ℝ :=
    if h : ∃ u : ℝ, shiftedDenom a b u = 0 then Classical.choose h else 0
  have hf_mem : ∀ n, Real.sin (1 / exampleDenom (u₀ + s (φ₁ n))) ∈ Set.Icc (-1 : ℝ) 1 :=
    fun n ↦ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  obtain ⟨c₀, _, φ₂, hφ₂, hlim₂⟩ :=
    (CompactIccSpace.isCompact_Icc (a := (-1 : ℝ)) (b := 1)).tendsto_subseq hf_mem
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hlim_r : Tendsto (fun n ↦ modTwoPiPair (s (φ n))) atTop (𝓝 (a, b)) :=
    hlim₁.comp hφ₂.tendsto_atTop
  have hr1 : Tendsto (fun n ↦ (modTwoPiPair (s (φ n))).1) atTop (𝓝 a) :=
    continuous_fst.continuousAt.tendsto.comp hlim_r
  have hr2 : Tendsto (fun n ↦ (modTwoPiPair (s (φ n))).2) atTop (𝓝 b) :=
    continuous_snd.continuousAt.tendsto.comp hlim_r
  refine ⟨φ, (fun u x y ↦ α₁ * limitSinInvDenom a b c₀ u * (Real.sin x + y)), hφ,
    fun u _ x y ↦ ?_, fun t _ x y ↦ ?_⟩
  · have hf_fwd : Tendsto (fun n ↦ Real.sin (1 / exampleDenom (u + s (φ n)))) atTop
        (𝓝 (limitSinInvDenom a b c₀ u)) := by
      by_cases hdu : shiftedDenom a b u = 0
      · have hex : ∃ u' : ℝ, shiftedDenom a b u' = 0 := ⟨u, hdu⟩
        have hu0_eq : u = u₀ := by
          have hu0_def : u₀ = Classical.choose hex := dite_eq_left hex
          rw [hu0_def]
          exact shifted_exampleDenom_subsingleton a b hdu (Classical.choose_spec hex)
        have hlim_val : limitSinInvDenom a b c₀ u = c₀ := by
          simp only [limitSinInvDenom, hdu, ↓reduceIte]
        rw [hlim_val, hu0_eq]
        exact hlim₂
      · have hlim_val : limitSinInvDenom a b c₀ u = Real.sin (1 / shiftedDenom a b u) := by
          simp only [limitSinInvDenom, hdu, ↓reduceIte]
        rw [hlim_val]
        exact (Real.continuous_sin.continuousAt.comp
          (continuousAt_const.div continuousAt_id hdu)).tendsto.comp
          (tendsto_exampleDenom_fwd hr1 hr2 u)
    simpa only [exampleG] using (tendsto_const_nhds.mul hf_fwd).mul_const (Real.sin x + y)
  · have hf_bwd : Tendsto (fun n ↦ limitSinInvDenom a b c₀ (t - s (φ n))) atTop
        (𝓝 (Real.sin (1 / exampleDenom t))) := by
      have hpos : 0 < exampleDenom t := exampleDenom_pos t
      have hev_ne : ∀ᶠ n in atTop, shiftedDenom a b (t - s (φ n)) ≠ 0 := by
        have hlt : ∀ᶠ n in atTop, shiftedDenom a b (t - s (φ n)) ∈ Set.Ioi 0 :=
          (tendsto_exampleDenom_bwd hr1 hr2 t).eventually (Ioi_mem_nhds hpos)
        exact hlt.mono fun _ hn ↦ ne_of_gt hn
      have hsin_lim : Tendsto (fun n ↦ Real.sin (1 / shiftedDenom a b (t - s (φ n)))) atTop
          (𝓝 (Real.sin (1 / exampleDenom t))) :=
        (Real.continuous_sin.continuousAt.comp
          (continuousAt_const.div continuousAt_id hpos.ne')).tendsto.comp
          (tendsto_exampleDenom_bwd hr1 hr2 t)
      refine hsin_lim.congr' (hev_ne.mono fun n hn ↦ ?_)
      simp only [limitSinInvDenom, hn, ↓reduceIte]
    simpa only [exampleG] using (tendsto_const_nhds.mul hf_bwd).mul_const (Real.sin x + y)

/-- For any regressive `p` and `s₀ ∈ 𝕋`, `t ↦ 𝕋.timeScaleExp p t s₀` is `rd`-continuous on `𝕋`. -/
theorem timeScaleExp_isRdContinuous {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {s₀ : ℝ} (hs₀ : s₀ ∈ 𝕋) :
    𝕋.IsRdContinuous (fun t ↦ 𝕋.timeScaleExp p t s₀) := by
  refine continuousOn_isRdContinuous fun t ht ↦ ?_
  have hcI := hp.1.cylinderTransformC.continuousWithinAt_signedDeltaIntegral hs₀ ht
  have hcC := Complex.continuous_exp.continuousAt.comp_continuousWithinAt hcI
  exact Complex.continuous_re.continuousAt.comp_continuousWithinAt hcC

private lemma isRdContinuous_congr_on_aux {𝕋 : TimeScale} {Y : Type*} [TopologicalSpace Y]
    {f g : ℝ → Y} (hf : 𝕋.IsRdContinuous f) (heq : ∀ t ∈ 𝕋, f t = g t) :
    𝕋.IsRdContinuous g := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_mem : t ∈ 𝕋 := (TimeScale.isRightDense_iff_forall_exists.mp ht).1
    have hlim := (hf.continuousWithinAt_of_isRightDense ht).tendsto
    rw [heq t ht_mem] at hlim
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ heq x hx)
  · obtain ⟨l, hl⟩ := hf.exists_tendsto_left_of_isLeftDense ht
    exact ⟨l, hl.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ heq x hx.1)⟩

/-- `exampleF 𝕋 α α₁ α₂ s₀` is `rd`-continuous in `(s, x, y)` on any time scale `𝕋` with
`s₀ ∈ 𝕋` and `0 ≤ α`. -/
theorem exampleF_isRdContinuous3 {𝕋 : TimeScale} {α : ℝ} (hα : 0 ≤ α)
    (α₁ α₂ : ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ 𝕋) :
    IsRdContinuous3 𝕋 (exampleF 𝕋 α α₁ α₂ s₀) := by
  rw [isRdContinuous3_iff]
  have hexp_rd : 𝕋.IsRdContinuous
      (fun s ↦ α₂ * 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s s₀) :=
    (timeScaleExp_isRdContinuous (isPosRegressive_const_nonneg 𝕋 hα).isRegressive.circleNeg
      hs₀).const_smul α₂
  refine ⟨fun s _ ↦ ?_, fun x y ↦ ?_⟩
  · have hc : Continuous (fun p : ℝ × ℝ ↦ α₁ * Real.sin (1 / exampleDenom s) *
        (Real.sin p.1 + p.2) + α₂ * 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s s₀) :=
      (continuous_const.mul ((Real.continuous_sin.comp continuous_fst).add continuous_snd)).add
        continuous_const
    have heq : (fun p : ℝ × ℝ ↦ exampleF 𝕋 α α₁ α₂ s₀ s p.1 p.2) =
        fun p : ℝ × ℝ ↦ α₁ * Real.sin (1 / exampleDenom s) * (Real.sin p.1 + p.2) +
          α₂ * 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s s₀ := by
      ext p
      simp [exampleF_apply, exampleDenom]
    rwa [heq]
  · have hG_rd := ((isRdContinuous3_iff.mp (exampleG_isRdContinuous3 𝕋 α₁)).2 x y)
    refine isRdContinuous_congr_on_aux (hG_rd.add hexp_rd) fun s _ ↦ ?_
    simp [exampleF_apply, exampleG_apply]

/-- `exampleF 𝕋 α α₁ α₂ s₀` is asymptotically almost automorphic on any time scale `𝕋` with
`s₀ ∈ 𝕋` and `0 < α` (`main.tex:806`). -/
theorem exampleF_isAsymptoticallyAlmostAutomorphic3 {𝕋 : TimeScale} {α : ℝ} (hα : 0 < α)
    (α₁ α₂ : ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ 𝕋) :
    IsAsymptoticallyAlmostAutomorphic3 𝕋 (exampleF 𝕋 α α₁ α₂ s₀) := by
  rw [isAsymptoticallyAlmostAutomorphic3_def]
  let I : ℝ → ℝ → ℝ → ℝ := fun s _ _ ↦ α₂ * 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s s₀
  refine ⟨exampleG α₁, I, exampleG_isAlmostAutomorphic3 𝕋 α₁, ?_, fun s _ _ x y ↦ ?_⟩
  · rw [isCrdZero3_def]
    intro hne
    have hexp_rd : 𝕋.IsRdContinuous
        (fun s ↦ α₂ * 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s s₀) :=
      (timeScaleExp_isRdContinuous (isPosRegressive_const_nonneg 𝕋 hα.le).isRegressive.circleNeg
        hs₀).const_smul α₂
    refine ⟨isRdContinuous3_iff.mpr ⟨fun _ _ ↦ continuous_const,
      fun _ _ ↦ isRdContinuous_nonneg hne hexp_rd⟩, fun _ _ ↦ ?_⟩
    have hlim := ((lemma_2_1_atTop hα hs₀).const_mul α₂).norm
    rw [mul_zero, norm_zero] at hlim
    exact hlim.mono_left (inf_le_inf_left atTop (principal_mono.mpr Set.inter_subset_left))
  · simp [exampleF_apply, exampleG_apply, I]

/-- `exampleF 𝕋 α α₁ α₂ s₀` satisfies `(H1)` with Lipschitz bound `L_F ≡ |α₁|` (`main.tex:814`
after restoring the missing `|α₁|` factor on `‖y₁ - y₂‖`). -/
theorem exampleF_hasH1 {𝕋 : TimeScale} {α : ℝ} (hα : 0 ≤ α) (α₁ α₂ : ℝ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ 𝕋) :
    HasH1 𝕋 (exampleF 𝕋 α α₁ α₂ s₀) (fun _ ↦ |α₁|) := by
  rw [hasH1_iff]
  refine ⟨exampleF_isRdContinuous3 hα α₁ α₂ hs₀,
    isPosRegressive_const_nonneg 𝕋 (abs_nonneg α₁), fun _ _ ↦ abs_nonneg α₁,
    fun s _ x₁ x₂ y₁ y₂ ↦ ?_⟩
  have hsub : exampleF 𝕋 α α₁ α₂ s₀ s x₁ y₁ - exampleF 𝕋 α α₁ α₂ s₀ s x₂ y₂ =
      α₁ * Real.sin (1 / exampleDenom s) * ((Real.sin x₁ - Real.sin x₂) + (y₁ - y₂)) := by
    simp only [exampleF_apply, exampleDenom]
    ring
  rw [hsub, Real.norm_eq_abs, abs_mul, abs_mul]
  have hsin_le : |Real.sin (1 / exampleDenom s)| ≤ 1 := Real.abs_sin_le_one _
  have hxy : |(Real.sin x₁ - Real.sin x₂) + (y₁ - y₂)| ≤ ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by
    calc |(Real.sin x₁ - Real.sin x₂) + (y₁ - y₂)|
        ≤ |Real.sin x₁ - Real.sin x₂| + |y₁ - y₂| := abs_add_le _ _
      _ ≤ |x₁ - x₂| + |y₁ - y₂| := add_le_add (Real.abs_sin_sub_sin_le x₁ x₂) le_rfl
      _ = ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by simp [Real.norm_eq_abs]
  calc |α₁| * |Real.sin (1 / exampleDenom s)| * |(Real.sin x₁ - Real.sin x₂) + (y₁ - y₂)|
      ≤ |α₁| * 1 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by gcongr
    _ = |α₁| * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by rw [mul_one]

/-- `exampleF 𝕋 α α₁ α₂ s₀` satisfies `(H1')` with `L_F ≡ |α₁|` whenever `s₀ ∈ 𝕋` and
`0 < α`. -/
theorem exampleF_hasH1' {𝕋 : TimeScale} {α : ℝ} (hα : 0 < α) (α₁ α₂ : ℝ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ 𝕋) :
    HasH1' 𝕋 (exampleF 𝕋 α α₁ α₂ s₀) (fun _ ↦ |α₁|) := by
  rw [hasH1'_iff]
  exact ⟨exampleF_isAsymptoticallyAlmostAutomorphic3 hα α₁ α₂ hs₀,
    isAlmostAutomorphic_const 𝕋 |α₁|, fun _ _ ↦ abs_nonneg α₁,
    (hasH1_iff.mp (exampleF_hasH1 hα.le α₁ α₂ hs₀)).2.2.2⟩

/-- `exampleH` is jointly `rd`-continuous on any time scale `𝕋`. -/
theorem exampleH_isRdContinuous2_3 (𝕋 : TimeScale) :
    IsRdContinuous2_3 𝕋 exampleH := by
  rw [isRdContinuous2_3_iff]
  refine ⟨fun s _ t _ ↦ ?_, fun y ↦ continuous_isRdContinuous2 𝕋 ?_⟩
  · have hc : Continuous (fun u : ℝ ↦ Real.sin s * Real.cos t + Real.sin u + Real.cos u) :=
      (continuous_const.add Real.continuous_sin).add Real.continuous_cos
    have heq : exampleH s t = fun u : ℝ ↦ Real.sin s * Real.cos t + Real.sin u + Real.cos u := by
      ext u
      simp [exampleH_apply]
    rwa [heq]
  · have hc : Continuous (fun p : ℝ × ℝ ↦
        Real.sin p.1 * Real.cos p.2 + (Real.sin y + Real.cos y)) :=
      ((Real.continuous_sin.comp continuous_fst).mul
        (Real.continuous_cos.comp continuous_snd)).add continuous_const
    have heq : Function.uncurry (fun s t ↦ exampleH s t y) =
        fun p : ℝ × ℝ ↦ Real.sin p.1 * Real.cos p.2 + (Real.sin y + Real.cos y) := by
      ext p
      simp [Function.uncurry, exampleH_apply, add_assoc]
    rwa [heq]

/-- `exampleH` is bi-almost automorphic uniformly in `y` (`IsBiAlmostAutomorphic3 𝕋 exampleH`)
on every time scale `𝕋` (`main.tex:816`). -/
theorem exampleH_isBiAlmostAutomorphic3 (𝕋 : TimeScale) :
    IsBiAlmostAutomorphic3 𝕋 exampleH := by
  rw [isBiAlmostAutomorphic3_iff]
  refine ⟨exampleH_isRdContinuous2_3 𝕋, fun s _ ↦ ?_⟩
  let r : ℕ → ℝ := fun n ↦ 2 * Real.pi * Int.fract (s n / (2 * Real.pi))
  obtain ⟨r₀, _, φ, hφ, hlim⟩ :=
    (CompactIccSpace.isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).tendsto_subseq (x := r)
      fun n ↦ ⟨mul_nonneg (by positivity) (Int.fract_nonneg _),
        mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le⟩
  have hdecomp : ∀ n, s (φ n) = (⌊s (φ n) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) + r (φ n) := by
    intro n
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    calc s (φ n) = (s (φ n) / (2 * Real.pi)) * (2 * Real.pi) := (div_mul_cancel₀ _ h2pi).symm
      _ = ((⌊s (φ n) / (2 * Real.pi)⌋ : ℝ) + Int.fract (s (φ n) / (2 * Real.pi))) *
          (2 * Real.pi) := by rw [Int.floor_add_fract]
      _ = (⌊s (φ n) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) + r (φ n) := by dsimp [r]; ring
  let Htilde : ℝ → ℝ → ℝ → ℝ :=
    fun u v y ↦ Real.sin (u + r₀) * Real.cos (v + r₀) + Real.sin y + Real.cos y
  refine ⟨φ, Htilde, hφ, fun u _ v _ ↦ ?_, fun u _ v _ ↦ ?_⟩
  · have hlim_sc : Tendsto (fun n ↦ Real.sin (u + s (φ n)) * Real.cos (v + s (φ n)))
        atTop (𝓝 (Real.sin (u + r₀) * Real.cos (v + r₀))) := by
      have hcongr : (fun n ↦ Real.sin (u + s (φ n)) * Real.cos (v + s (φ n))) =
          fun n ↦ Real.sin (u + r (φ n)) * Real.cos (v + r (φ n)) := by
        ext n
        rw [hdecomp n, show u + ((⌊s (φ n) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) + r (φ n)) =
            (u + r (φ n)) + (⌊s (φ n) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) by ring,
          show v + ((⌊s (φ n) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) + r (φ n)) =
            (v + r (φ n)) + (⌊s (φ n) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
      rw [hcongr]
      have hmap : Continuous (fun x : ℝ ↦ Real.sin (u + x) * Real.cos (v + x)) :=
        (Real.continuous_sin.comp (continuous_const.add continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.add continuous_id))
      exact hmap.continuousAt.tendsto.comp hlim
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hev : ∀ᶠ n in atTop,
        dist (Real.sin (u + s (φ n)) * Real.cos (v + s (φ n)))
          (Real.sin (u + r₀) * Real.cos (v + r₀)) < ε :=
      hlim_sc.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hev] with n hn y
    have hdiff : dist (Htilde u v y) (exampleH (u + s (φ n)) (v + s (φ n)) y) =
        dist (Real.sin (u + r₀) * Real.cos (v + r₀))
          (Real.sin (u + s (φ n)) * Real.cos (v + s (φ n))) := by
      rw [Real.dist_eq, Real.dist_eq]
      congr 1
      simp only [Htilde, exampleH_apply]
      ring
    rw [hdiff, dist_comm]
    exact hn
  · have hlim_sc : Tendsto (fun n ↦ Real.sin (u - s (φ n) + r₀) * Real.cos (v - s (φ n) + r₀))
        atTop (𝓝 (Real.sin u * Real.cos v)) := by
      have hcongr : (fun n ↦ Real.sin (u - s (φ n) + r₀) * Real.cos (v - s (φ n) + r₀)) =
          fun n ↦ Real.sin (u - r (φ n) + r₀) * Real.cos (v - r (φ n) + r₀) := by
        ext n
        rw [hdecomp n, show u - ((⌊s (φ n) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) + r (φ n)) + r₀ =
            (u - r (φ n) + r₀) + ((-⌊s (φ n) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) by
            push_cast; ring,
          show v - ((⌊s (φ n) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) + r (φ n)) + r₀ =
            (v - r (φ n) + r₀) + ((-⌊s (φ n) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) by
            push_cast; ring,
          Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
      rw [hcongr]
      have hmap : Continuous (fun x : ℝ ↦ Real.sin (u - x + r₀) * Real.cos (v - x + r₀)) :=
        (Real.continuous_sin.comp ((continuous_const.sub continuous_id).add continuous_const)).mul
          (Real.continuous_cos.comp ((continuous_const.sub continuous_id).add continuous_const))
      have hlim_sub : Tendsto (fun n ↦ Real.sin (u - r (φ n) + r₀) * Real.cos (v - r (φ n) + r₀))
          atTop (𝓝 (Real.sin (u - r₀ + r₀) * Real.cos (v - r₀ + r₀))) :=
        hmap.continuousAt.tendsto.comp hlim
      rwa [sub_add_cancel, sub_add_cancel] at hlim_sub
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hev : ∀ᶠ n in atTop,
        dist (Real.sin (u - s (φ n) + r₀) * Real.cos (v - s (φ n) + r₀))
          (Real.sin u * Real.cos v) < ε :=
      hlim_sc.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hev] with n hn y
    have hdiff : dist (exampleH u v y) (Htilde (u - s (φ n)) (v - s (φ n)) y) =
        dist (Real.sin u * Real.cos v)
          (Real.sin (u - s (φ n) + r₀) * Real.cos (v - s (φ n) + r₀)) := by
      rw [Real.dist_eq, Real.dist_eq]
      congr 1
      simp only [Htilde, exampleH_apply]
      ring
    rw [hdiff, dist_comm]
    exact hn

/-- `exampleH` satisfies `(H2)` with constant Lipschitz bound `L_H ≡ 2` on any time scale `𝕋`
(`main.tex:821–823`). -/
theorem exampleH_hasH2 (𝕋 : TimeScale) : HasH2 𝕋 exampleH (fun _ ↦ 2) := by
  rw [hasH2_iff]
  refine ⟨exampleH_isRdContinuous2_3 𝕋, isPosRegressive_const_nonneg 𝕋 zero_le_two,
    fun _ _ ↦ zero_le_two, fun t _ s _ y₁ y₂ ↦ ?_⟩
  have hsub : exampleH t s y₁ - exampleH t s y₂ =
      (Real.sin y₁ - Real.sin y₂) + (Real.cos y₁ - Real.cos y₂) := by
    simp only [exampleH_apply]
    ring
  rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |(Real.sin y₁ - Real.sin y₂) + (Real.cos y₁ - Real.cos y₂)|
      ≤ |Real.sin y₁ - Real.sin y₂| + |Real.cos y₁ - Real.cos y₂| := abs_add_le _ _
    _ ≤ |y₁ - y₂| + |y₁ - y₂| :=
        add_le_add (Real.abs_sin_sub_sin_le y₁ y₂) (Real.abs_cos_sub_cos_le y₁ y₂)
    _ = 2 * |y₁ - y₂| := by ring

/-- **Disproof of `main.tex:823`**: `exampleH` does NOT satisfy `(H2')` on
`TimeScale.real` for any Lipschitz bound `L_H : ℝ → ℝ`, because `eq_zero_of_hasH2'_real` forces
`L_H 0 = 0`, contradicting `|exampleH 0 0 π - exampleH 0 0 0| = 2`. -/
theorem hasH2'_exampleH_real_false (L_H : ℝ → ℝ) :
    ¬ HasH2' TimeScale.real exampleH L_H := by
  intro hH2
  have h0 : L_H 0 = 0 := eq_zero_of_hasH2'_real hH2 0
  have hLip := (hasH2'_iff.mp hH2).2.2.2.2 0 (TimeScale.mem_real 0) 0 (TimeScale.mem_real 0)
    Real.pi 0
  rw [h0, zero_mul] at hLip
  simp only [exampleH_apply, Real.sin_zero, zero_mul, zero_add, Real.sin_pi, Real.cos_pi,
    Real.cos_zero] at hLip
  norm_num at hLip

private lemma supOnIcc_const {𝕋 : TimeScale} {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hs₀S : s₀ ≤ S) (c : ℝ) :
    supOnIcc 𝕋 (fun _ ↦ c) s₀ S = c := by
  have hne : (𝕋.Icc s₀ S).Nonempty := nonempty_Icc_of_le hs₀ hs₀S
  rw [supOnIcc_def, hne.image_const c, csSup_singleton]

/-- Verification of `(H4)` for the Section 3 example (`main.tex:825`). -/
theorem example_hasH4 {𝕋 : TimeScale} {M s₀ S α₁ : ℝ}
    (hs₀ : s₀ ∈ 𝕋) (hs₀S : s₀ ≤ S)
    (hcond : M * (S - s₀) * |α₁| * (1 + 2 * (S - s₀)) < 1) :
    HasH4 𝕋 M s₀ S (fun _ ↦ |α₁|) (fun _ ↦ 2) := by
  rw [hasH4_iff, supOnIcc_const hs₀ hs₀S |α₁|, supOnIcc_const hs₀ hs₀S 2]
  exact hcond

/-- **Local existence and uniqueness for the Section 3 example (`main.tex:826`)**: for any time
scale `𝕋` and exponentially stable semigroup `T : TimeScaleSemigroup 𝕋 ℝ` with stability constant
`M` and `s₀ ≤ S` in `𝕋`, if `M * (S - s₀) * |α₁| * (1 + 2 * (S - s₀)) < 1`, the IVP with
`(exampleF, exampleH)` has a unique mild solution on `[s₀, S]_𝕋`. -/
theorem example_localExistence {𝕋 : TimeScale} {T : TimeScaleSemigroup 𝕋 ℝ} {M α : ℝ}
    (hT : T.HasExpStability M α) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S)
    {α₁ : ℝ} (hcond : M * (S - s₀) * |α₁| * (1 + 2 * (S - s₀)) < 1)
    (α₂ y₀ : ℝ) :
    ∃! y : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) ℝ,
      IsMildSolutionOnInterval T (exampleF 𝕋 α α₁ α₂ s₀) exampleH
        (nonempty_Icc_of_le hs₀ hs₀S) y₀ y :=
  thm_3_1_sharp hT (exampleF_hasH1 (TimeScaleSemigroup.hasExpStability_iff.mp hT).2.1.le α₁ α₂ hs₀)
    (exampleH_hasH2 𝕋) hs₀ hS hs₀S (example_hasH4 hs₀ hs₀S hcond) y₀

/-- Concrete non-vacuous instantiation of the Section 3 example on `TimeScale.real` with the
paper's `s₀ = 0`, `S = 2 * m + 1`, `α > 0`, `α₁ ∈ (0, 1 / (2 M (2 m + 1) (1 + 2 (2 m + 1))))`,
and `T(t) = e^{-α t}` (`M = 1`). -/
theorem example_localExistence_real {α : ℝ} (hα : 0 < α) (m : ℕ) {α₁ : ℝ}
    (hα₁_pos : 0 < α₁)
    (hα₁_lt : α₁ < 1 / (2 * 1 * (2 * (m : ℝ) + 1) * (1 + 2 * (2 * (m : ℝ) + 1))))
    (α₂ y₀ : ℝ) :
    ∃! y : BoundedRdContinuous (TimeScale.real.restrictIcc 0 (2 * (m : ℝ) + 1)
        (nonempty_Icc_of_le (TimeScale.mem_real 0) (by positivity))) ℝ,
      IsMildSolutionOnInterval (TimeScaleSemigroup.expShiftRealSemigroup ℝ α)
        (exampleF TimeScale.real α α₁ α₂ 0) exampleH
        (nonempty_Icc_of_le (TimeScale.mem_real 0) (by positivity)) y₀ y := by
  have hs₀ : (0 : ℝ) ∈ TimeScale.real := TimeScale.mem_real 0
  have hS : 2 * (m : ℝ) + 1 ∈ TimeScale.real := TimeScale.mem_real _
  have hs₀S : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by positivity
  have hS_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hdenom_pos : 0 < (2 * (m : ℝ) + 1) * (1 + 2 * (2 * (m : ℝ) + 1)) := by positivity
  have hcond : 1 * (2 * (m : ℝ) + 1 - 0) * |α₁| * (1 + 2 * (2 * (m : ℝ) + 1 - 0)) < 1 := by
    rw [sub_zero, one_mul, abs_of_pos hα₁_pos, mul_assoc _ α₁ _, mul_comm α₁ _, ← mul_assoc]
    have hlt_half : α₁ * ((2 * (m : ℝ) + 1) * (1 + 2 * (2 * (m : ℝ) + 1))) < 1 / 2 := by
      have hden2 : 0 < 2 * 1 * (2 * (m : ℝ) + 1) * (1 + 2 * (2 * (m : ℝ) + 1)) := by positivity
      have h1 := (lt_div_iff₀ hden2).mp hα₁_lt
      nlinarith
    linarith
  exact example_localExistence (TimeScaleSemigroup.expShiftRealSemigroup_hasExpStability ℝ hα)
    hs₀ hS hs₀S hcond α₂ y₀

end WorkedExample

end Papers.arxiv_2404_11616
