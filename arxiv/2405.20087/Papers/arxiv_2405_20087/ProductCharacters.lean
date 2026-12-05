module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "Characterization of
   probability distributions on some locally compact Abelian groups containing an element of
   order 2", arXiv:2405.20087, https://arxiv.org/abs/2405.20087, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128579. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20087/README.md.
-/

public import PaperLib.Analysis.Bochner.PontryaginSeparation
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Continuous Characters on `ℝ`, `ZMod 2`, and Product Groups

Complete classification and algebraic API for continuous Pontryagin characters on the additive
groups `ℝ`, `ZMod 2`, `ℝ × ZMod 2`, `ℝ × K`, and `ℝ × ZMod 2 × G` (for arbitrary topological
Abelian groups `K` and `G`), supporting the harmonic-analytic arguments in Gennadiy Feldman,
*Characterization of probability distributions on some locally compact Abelian groups containing
an element of order 2* (`arXiv:2405.20087`, `main.tex`):

1. **Real characters (`ℝ`)**: group homomorphism laws, injectivity, and complete classification
   of `PontryaginDual (Multiplicative ℝ)` via `PontryaginDual.realChar`
   (`realChar_zero`, `realChar_add`, `realChar_neg`, `realChar_injective`,
   `existsUnique_realChar`).
2. **Order-2 cyclic characters (`ZMod 2`)**: explicit parameterization `zmodTwoChar` with
   multiplication, self-inversion, injectivity, and complete classification
   (`existsUnique_zmodTwoChar`).
3. **Product characters on `ℝ × ZMod 2`**: explicit parameterization `realZModTwoChar`,
   algebraic operations, injectivity, and complete classification
   (`existsUnique_realZModTwoChar`).
4. **Product characters on `ℝ × K`**: explicit parameterization `realGroupChar` for a general
   topological Abelian group `K`, with algebraic operations, injectivity, and complete
   classification (`existsUnique_realGroupChar`).
5. **Product characters on `ℝ × ZMod 2 × G`**: explicit parameterization `realZModTwoGroupChar`,
   algebraic operations, injectivity, and complete classification
   (`existsUnique_realZModTwoGroupChar`).

## Main declarations

* `Papers.«arxiv-2405.20087».realChar_zero`, `Papers.«arxiv-2405.20087».realChar_add`,
  `Papers.«arxiv-2405.20087».realChar_neg`, `Papers.«arxiv-2405.20087».realChar_injective`,
  `Papers.«arxiv-2405.20087».existsUnique_realChar`.
* `Papers.«arxiv-2405.20087».zmodTwoChar`, `Papers.«arxiv-2405.20087».zmodTwoChar_def`,
  `Papers.«arxiv-2405.20087».zmodTwoChar_apply`, `Papers.«arxiv-2405.20087».zmodTwoChar_coe_apply`,
  `Papers.«arxiv-2405.20087».zmodTwoChar_zero`, `Papers.«arxiv-2405.20087».zmodTwoChar_add`,
  `Papers.«arxiv-2405.20087».zmodTwoChar_inv`, `Papers.«arxiv-2405.20087».zmodTwoChar_injective`,
  `Papers.«arxiv-2405.20087».existsUnique_zmodTwoChar`.
* `Papers.«arxiv-2405.20087».realZModTwoChar`, `Papers.«arxiv-2405.20087».realZModTwoChar_apply`,
  `Papers.«arxiv-2405.20087».realZModTwoChar_coe_apply`,
  `Papers.«arxiv-2405.20087».realZModTwoChar_zero`,
  `Papers.«arxiv-2405.20087».realZModTwoChar_add`,
  `Papers.«arxiv-2405.20087».realZModTwoChar_inv`,
  `Papers.«arxiv-2405.20087».realZModTwoChar_injective`,
  `Papers.«arxiv-2405.20087».existsUnique_realZModTwoChar`.
* `Papers.«arxiv-2405.20087».realGroupChar`, `Papers.«arxiv-2405.20087».realGroupChar_apply`,
  `Papers.«arxiv-2405.20087».realGroupChar_coe_apply`,
  `Papers.«arxiv-2405.20087».realGroupChar_zero`,
  `Papers.«arxiv-2405.20087».realGroupChar_mul`,
  `Papers.«arxiv-2405.20087».realGroupChar_inv`,
  `Papers.«arxiv-2405.20087».realGroupChar_injective`,
  `Papers.«arxiv-2405.20087».existsUnique_realGroupChar`.
* `Papers.«arxiv-2405.20087».realZModTwoGroupChar`,
  `Papers.«arxiv-2405.20087».realZModTwoGroupChar_apply`,
  `Papers.«arxiv-2405.20087».realZModTwoGroupChar_coe_apply`,
  `Papers.«arxiv-2405.20087».realZModTwoGroupChar_zero`,
  `Papers.«arxiv-2405.20087».realZModTwoGroupChar_mul`,
  `Papers.«arxiv-2405.20087».realZModTwoGroupChar_inv`,
  `Papers.«arxiv-2405.20087».realZModTwoGroupChar_injective`,
  `Papers.«arxiv-2405.20087».existsUnique_realZModTwoGroupChar`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.20087`):
* Section 2 character group of `ℝ × ℤ(2)` (`main.tex:235-244`, preceding `\label{le19.01.1}`):
  `realZModTwoChar`, `existsUnique_realZModTwoChar`.
* Section 2 character group of `ℝ × K` (`main.tex:422-426`, preceding `\label{le4}`):
  `realGroupChar`, `existsUnique_realGroupChar`.
* Section 3 character group of `ℝ × ℤ(2) × G` (`main.tex:492-496`, preceding `\label{th1}`):
  `realZModTwoGroupChar`, `existsUnique_realZModTwoGroupChar`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2405_20087

/-! ### Real Characters on `ℝ` -/

section RealChars

/-- The real character at frequency `0` is the trivial character `1`. -/
theorem realChar_zero : PontryaginDual.realChar 0 = 1 := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x, PontryaginDual.realChar_apply]
  simp

/-- Real characters turn frequency addition into pointwise character multiplication. -/
theorem realChar_add (s₁ s₂ : ℝ) :
    PontryaginDual.realChar (s₁ + s₂) =
      PontryaginDual.realChar s₁ * PontryaginDual.realChar s₂ := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x, PontryaginDual.mul_apply, PontryaginDual.realChar_apply,
    PontryaginDual.realChar_apply, PontryaginDual.realChar_apply, add_mul, Circle.exp_add]

/-- Negating the frequency inverts a real character. -/
theorem realChar_neg (s : ℝ) : PontryaginDual.realChar (-s) = (PontryaginDual.realChar s)⁻¹ := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x, PontryaginDual.inv_apply, PontryaginDual.realChar_apply,
    PontryaginDual.realChar_apply, neg_mul, Circle.exp_neg]

/-- Distinct frequencies determine distinct characters on `ℝ`. -/
theorem realChar_injective : Function.Injective PontryaginDual.realChar := by
  intro s₁ s₂ h
  by_contra hne
  have hsub : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne
  have heval := congrArg (fun χ : PontryaginDual (Multiplicative ℝ) ↦
    χ (Multiplicative.ofAdd (Real.pi / (s₁ - s₂)))) h
  rw [PontryaginDual.realChar_apply, PontryaginDual.realChar_apply] at heval
  have h1 : Circle.exp Real.pi = 1 := by
    have hdiv : Circle.exp (s₁ * (Real.pi / (s₁ - s₂))) *
        (Circle.exp (s₂ * (Real.pi / (s₁ - s₂))))⁻¹ = 1 := by
      rw [heval, mul_inv_cancel]
    rw [← Circle.exp_neg, ← Circle.exp_add, ← sub_eq_add_neg, ← sub_mul,
      mul_div_cancel₀ _ hsub] at hdiv
    exact hdiv
  have hcoe : (Circle.exp Real.pi : ℂ) = 1 := congrArg Subtype.val h1
  rw [Circle.coe_exp, Complex.exp_pi_mul_I] at hcoe
  norm_num at hcoe

private lemma realChar_arg_linear_on_Icc {f : ℝ → Circle} (hf_cont : Continuous f)
    (hf_zero : f 0 = 1) (hf_add : ∀ x y : ℝ, f (x + y) = f x * f y) {δ : ℝ} (hδ_pos : 0 < δ)
    (hθ_lt : ∀ t : ℝ, |t| < δ → |Complex.arg (f t : ℂ)| < Real.pi / 2) :
    ∀ t ∈ Set.Icc (0 : ℝ) (δ / 4),
      Complex.arg (f t : ℂ) = (Complex.arg (f (δ / 4) : ℂ) / (δ / 4)) * t := by
  let θ : ℝ → ℝ := fun t ↦ Complex.arg (f t : ℂ)
  set a : ℝ := δ / 4 with ha_def
  let s : ℝ := θ a / a
  have ha_pos : 0 < a := by positivity
  have ha_lt_half : a < δ / 2 := by linarith
  have hθ_add : ∀ x y : ℝ, |x| < δ / 2 → |y| < δ / 2 → θ (x + y) = θ x + θ y := by
    intro x y hx hy
    have hxy : |x + y| < δ := by
      calc |x + y| ≤ |x| + |y| := abs_add_le x y
        _ < δ / 2 + δ / 2 := add_lt_add hx hy
        _ = δ := add_halves δ
    have h1 : |θ x| < Real.pi / 2 := hθ_lt x (by linarith)
    have h2 : |θ y| < Real.pi / 2 := hθ_lt y (by linarith)
    have h3 : |θ (x + y)| < Real.pi / 2 := hθ_lt (x + y) hxy
    have hexp : Circle.exp (θ (x + y)) = Circle.exp (θ x + θ y) := by
      rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, Circle.exp_arg, hf_add]
    have h_inj : Set.InjOn Circle.exp (Set.Ioo (-Real.pi) Real.pi) :=
      (Circle.exp_injOn_Ico (by linarith [Real.pi_pos])).mono Set.Ioo_subset_Ico_self
    refine h_inj ?_ ?_ hexp
    · rw [Set.mem_Ioo, ← abs_lt]; linarith [Real.pi_pos]
    · rw [Set.mem_Ioo, ← abs_lt]
      exact (abs_add_le _ _).trans_lt (by linarith)
  have hθ_cont : ∀ t ∈ Set.Icc (0 : ℝ) a, ContinuousAt θ t := by
    intro t ht
    have htδ : |t| < δ := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
    have harg : |θ t| < Real.pi / 2 := hθ_lt t htδ
    have hslit : (f t : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have hre : (f t : ℂ).re = Real.cos (θ t) := by
        have h := congrArg (fun z : Circle ↦ (z : ℂ).re) (Circle.exp_arg (f t))
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h
        exact h.symm
      rw [hre]
      exact Real.cos_pos_of_mem_Ioo (abs_lt.mp harg)
    exact ContinuousAt.comp (g := Complex.arg) (f := fun u ↦ (f u : ℂ))
      (Complex.continuousAt_arg hslit) (continuous_subtype_val.comp hf_cont).continuousAt
  have hθ_mul_nat : ∀ (n : ℕ), 0 < n → ∀ (k : ℕ), k ≤ n →
      θ ((k : ℝ) * (a / n)) = (k : ℝ) * θ (a / n) := by
    intro n hn k hk
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, θ, hf_zero, Circle.coe_one, Complex.arg_one]
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hx : |(k : ℝ) * (a / n)| < δ / 2 := by
        rw [abs_of_nonneg (by positivity)]
        have hle : (k : ℝ) * (a / n) ≤ (n : ℝ) * (a / n) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) (by positivity)
        rw [mul_div_cancel₀ _ hn_pos.ne'] at hle
        linarith
      have hy : |a / n| < δ / 2 := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        have hle : a / n ≤ a := div_le_self ha_pos.le h1
        linarith
      rw [Nat.cast_succ, add_mul, one_mul, hθ_add _ _ hx hy, ih hk_le, add_mul, one_mul]
  have hθ_rat : ∀ (n : ℕ), 0 < n → ∀ (k : ℕ), k ≤ n →
      θ ((k : ℝ) / n * a) = s * ((k : ℝ) / n * a) := by
    intro n hn k hk
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfull := hθ_mul_nat n hn n le_rfl
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hfull
    have hstep : θ (a / n) = θ a / n := by
      rw [eq_div_iff hn_pos.ne', mul_comm, hfull]
    have hkn := hθ_mul_nat n hn k hk
    rw [show (k : ℝ) * (a / n) = (k : ℝ) / n * a by ring, hstep] at hkn
    rw [hkn]
    dsimp only [s]
    field_simp [ha_pos.ne', hn_pos.ne']
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  let u : ℕ → ℝ := fun n ↦ (Nat.floor (((n + 1 : ℕ) : ℝ) * (t / a)) : ℝ) / (n + 1 : ℕ) * a
  have hu_tendsto : Tendsto u atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (a / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hfl_le : (Nat.floor (((n + 1 : ℕ) : ℝ) * (t / a)) : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) * (t / a) :=
      Nat.floor_le (by positivity)
    have hlt_fl : ((n + 1 : ℕ) : ℝ) * (t / a) <
        (Nat.floor (((n + 1 : ℕ) : ℝ) * (t / a)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hu_le_t : u n ≤ t := by
      dsimp only [u]
      have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfl_le hn1_pos.le)
        ha_pos.le
      rw [mul_div_cancel_left₀ _ hn1_pos.ne', div_mul_cancel₀ _ ha_pos.ne'] at h1
      exact h1
    have ht_sub_lt : t - u n < a / (n + 1 : ℕ) := by
      dsimp only [u]
      have h1 : ((n + 1 : ℕ) : ℝ) * (t / a) -
          (Nat.floor (((n + 1 : ℕ) : ℝ) * (t / a)) : ℝ) < 1 := by linarith
      have h2 := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right h1 hn1_pos) ha_pos
      have h3 : (((n + 1 : ℕ) : ℝ) * (t / a) -
          (Nat.floor (((n + 1 : ℕ) : ℝ) * (t / a)) : ℝ)) / ((n + 1 : ℕ) : ℝ) * a =
          t - (Nat.floor (((n + 1 : ℕ) : ℝ) * (t / a)) : ℝ) / ((n + 1 : ℕ) : ℝ) * a := by
        field_simp [hn1_pos.ne', ha_pos.ne']
      rw [h3] at h2
      simpa [one_div, mul_comm, div_eq_mul_inv] using h2
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu_le_t)]
    have hNlt : a / ((n + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hn1_pos, ← div_lt_iff₀' hε]
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast
      linarith
    exact ht_sub_lt.trans hNlt
  have hθu : ∀ n : ℕ, θ (u n) = s * u n := fun n ↦ by
    refine hθ_rat (n + 1) (Nat.succ_pos n) _ ?_
    refine Nat.floor_le_of_le ?_
    have hta : t / a ≤ 1 := (div_le_one ha_pos).mpr ht.2
    nlinarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity]
  have h1 : Tendsto (fun n ↦ θ (u n)) atTop (𝓝 (θ t)) :=
    (hθ_cont t ht).tendsto.comp hu_tendsto
  have h2 : Tendsto (fun n ↦ s * u n) atTop (𝓝 (s * t)) :=
    tendsto_const_nhds.mul hu_tendsto
  simp_rw [hθu] at h1
  exact tendsto_nhds_unique h1 h2

private lemma realChar_surjective (χ : PontryaginDual (Multiplicative ℝ)) :
    ∃ s : ℝ, χ = PontryaginDual.realChar s := by
  let f : ℝ → Circle := fun t ↦ χ (Multiplicative.ofAdd t)
  have hf_cont : Continuous f := (map_continuous χ).comp continuous_ofAdd
  have hf_zero : f 0 = 1 := by simp [f]
  have hf_add : ∀ x y : ℝ, f (x + y) = f x * f y := fun x y ↦ by
    simp [f, ofAdd_add, map_mul]
  have hf_neg : ∀ x : ℝ, f (-x) = (f x)⁻¹ := fun x ↦ by
    simp [f, ofAdd_neg, map_inv]
  have h1_mem : (1 : Circle) ∈ Circle.centeredArc (Real.pi / 2) := by
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  have hopen : IsOpen (f ⁻¹' Circle.centeredArc (Real.pi / 2)) :=
    (Circle.isOpen_centeredArc (Real.pi / 2)).preimage hf_cont
  have hnhds : f ⁻¹' Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (0 : ℝ) :=
    hopen.mem_nhds (by simpa [hf_zero] using h1_mem)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hθ_lt : ∀ t : ℝ, |t| < δ → |Complex.arg (f t : ℂ)| < Real.pi / 2 := fun t ht ↦ by
    have hmem : f t ∈ Circle.centeredArc (Real.pi / 2) :=
      hδ_sub (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    exact (Circle.mem_centeredArc (by linarith [Real.pi_pos])).mp hmem
  let a : ℝ := δ / 4
  have ha_pos : 0 < a := by positivity
  let s : ℝ := Complex.arg (f a : ℂ) / a
  have hθ_eq : ∀ t ∈ Set.Icc (0 : ℝ) a, Complex.arg (f t : ℂ) = s * t :=
    realChar_arg_linear_on_Icc hf_cont hf_zero hf_add hδ_pos hθ_lt
  have hf_nonneg : ∀ t : ℝ, 0 ≤ t → f t = Circle.exp (s * t) := by
    intro t ht
    let n : ℕ := Nat.ceil (t / a) + 1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hta_le : t / n ≤ a := by
      rw [div_le_iff₀ hn_pos]
      have hceil : t / a ≤ (Nat.ceil (t / a) : ℝ) := Nat.le_ceil _
      have hle : t / a ≤ (n : ℝ) := by dsimp [n]; push_cast; linarith
      exact (div_le_iff₀ ha_pos).mp hle |>.trans (by rw [mul_comm])
    have hmem : t / n ∈ Set.Icc (0 : ℝ) a := ⟨by positivity, hta_le⟩
    have hstep : f (t / n) = Circle.exp (s * (t / n)) := by
      rw [← hθ_eq (t / n) hmem]
      exact (Circle.exp_arg (f (t / n))).symm
    have hpow : f ((n : ℝ) * (t / n)) = (f (t / n)) ^ n := by
      dsimp only [f]
      rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]
    rw [← mul_div_cancel₀ t hn_pos.ne', hpow, hstep, ← Circle.exp_nsmul, nsmul_eq_mul]
    congr 1
    field_simp [hn_pos.ne']
  refine ⟨s, PontryaginDual.ext fun x ↦ ?_⟩
  rw [← ofAdd_toAdd x, PontryaginDual.realChar_apply]
  change f x.toAdd = Circle.exp (s * x.toAdd)
  rcases le_total 0 x.toAdd with hx | hx
  · exact hf_nonneg x.toAdd hx
  · have hneg := hf_nonneg (-x.toAdd) (neg_nonneg.mpr hx)
    rw [hf_neg, mul_neg, Circle.exp_neg] at hneg
    exact inv_injective hneg

/-- Every continuous character on `ℝ` is of the form `PontryaginDual.realChar s` for a unique
`s : ℝ`. -/
theorem existsUnique_realChar (χ : PontryaginDual (Multiplicative ℝ)) :
    ∃! s : ℝ, χ = PontryaginDual.realChar s := by
  obtain ⟨s, rfl⟩ := realChar_surjective χ
  exact ⟨s, rfl, fun s' hs' ↦ (realChar_injective hs').symm⟩

end RealChars

/-! ### Characters on `ZMod 2` -/

section ZModTwoChars

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma circle_neg_one_inv : (-1 : Circle)⁻¹ = -1 := by
  apply Subtype.ext
  simp

private lemma circle_neg_one_pow_zmod_add (a b n : ZMod 2) :
    (-1 : Circle) ^ ((a + b).val * n.val) =
      (-1 : Circle) ^ (a.val * n.val) * (-1 : Circle) ^ (b.val * n.val) := by
  apply Subtype.ext
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one n with rfl | rfl <;>
    simp [h11, ZMod.val_one]

/-- The character on `ZMod 2` indexed by `n : ZMod 2`, mapping `m ↦ (-1)^(m.val * n.val)`. -/
def zmodTwoChar (n : ZMod 2) : PontryaginDual (Multiplicative (ZMod 2)) where
  toFun x := (-1 : Circle) ^ (x.toAdd.val * n.val)
  map_one' := by simp
  map_mul' x y := circle_neg_one_pow_zmod_add x.toAdd y.toAdd n
  continuous_toFun := continuous_of_discreteTopology

/-- Definitional expansion of `zmodTwoChar`. -/
theorem zmodTwoChar_def (n : ZMod 2) :
    (zmodTwoChar n : Multiplicative (ZMod 2) → Circle) =
      fun x ↦ (-1 : Circle) ^ (x.toAdd.val * n.val) := by rfl

/-- Evaluation of `zmodTwoChar` at `m : ZMod 2`. -/
@[simp]
theorem zmodTwoChar_apply (n m : ZMod 2) :
    zmodTwoChar n (Multiplicative.ofAdd m) = (-1 : Circle) ^ (m.val * n.val) := by rfl

/-- Complex evaluation of `zmodTwoChar` at `m : ZMod 2`. -/
theorem zmodTwoChar_coe_apply (n m : ZMod 2) :
    (zmodTwoChar n (Multiplicative.ofAdd m) : ℂ) = (-1 : ℂ) ^ (m.val * n.val) := by
  simp [zmodTwoChar_apply]

/-- The character `zmodTwoChar 0` is trivial. -/
@[simp]
theorem zmodTwoChar_zero : zmodTwoChar 0 = 1 := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x, zmodTwoChar_apply, PontryaginDual.one_apply]
  simp

/-- Addition in `ZMod 2` corresponds to multiplication of `zmodTwoChar`. -/
theorem zmodTwoChar_add (n₁ n₂ : ZMod 2) :
    zmodTwoChar (n₁ + n₂) = zmodTwoChar n₁ * zmodTwoChar n₂ := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x, PontryaginDual.mul_apply, zmodTwoChar_apply, zmodTwoChar_apply,
    zmodTwoChar_apply, mul_comm x.toAdd.val, mul_comm x.toAdd.val, mul_comm x.toAdd.val]
  exact circle_neg_one_pow_zmod_add n₁ n₂ x.toAdd

/-- Every `zmodTwoChar n` is self-inverse. -/
@[simp]
theorem zmodTwoChar_inv (n : ZMod 2) : (zmodTwoChar n)⁻¹ = zmodTwoChar n := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x, PontryaginDual.inv_apply, zmodTwoChar_apply, ← inv_pow, circle_neg_one_inv]

/-- `zmodTwoChar` is injective. -/
theorem zmodTwoChar_injective : Function.Injective zmodTwoChar := by
  intro n₁ n₂ h
  have h1 := congrArg (fun χ : PontryaginDual (Multiplicative (ZMod 2)) ↦
    (χ (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ)) h
  rw [zmodTwoChar_coe_apply, zmodTwoChar_coe_apply] at h1
  rcases zmod_two_eq_zero_or_one n₁ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one n₂ with rfl | rfl
  · rfl
  · norm_num [ZMod.val_zero, ZMod.val_one] at h1
  · norm_num [ZMod.val_zero, ZMod.val_one] at h1
  · rfl

/-- Every continuous character on `ZMod 2` equals `zmodTwoChar n` for a unique `n : ZMod 2`. -/
theorem existsUnique_zmodTwoChar (χ : PontryaginDual (Multiplicative (ZMod 2))) :
    ∃! n : ZMod 2, χ = zmodTwoChar n := by
  have hsq : (χ (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ) ^ 2 = 1 := by
    have h2 : χ (Multiplicative.ofAdd (1 : ZMod 2)) *
        χ (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
      rw [← map_mul, ← ofAdd_add]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, ofAdd_zero, map_one]
    have hc := congrArg Subtype.val h2
    simpa [sq] using hc
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · have hχ : χ = zmodTwoChar 0 := PontryaginDual.ext fun x ↦ by
      rw [← ofAdd_toAdd x]
      rcases zmod_two_eq_zero_or_one x.toAdd with hm0 | hm1'
      · rw [hm0, ofAdd_zero, map_one, map_one]
      · apply Subtype.ext
        rw [hm1', zmodTwoChar_coe_apply]
        simpa [ZMod.val_zero] using h1
    exact ⟨0, hχ, fun n hn ↦ zmodTwoChar_injective (hn.symm.trans hχ)⟩
  · have hχ : χ = zmodTwoChar 1 := PontryaginDual.ext fun x ↦ by
      rw [← ofAdd_toAdd x]
      rcases zmod_two_eq_zero_or_one x.toAdd with hm0 | hm1'
      · rw [hm0, ofAdd_zero, map_one, map_one]
      · apply Subtype.ext
        rw [hm1', zmodTwoChar_coe_apply]
        simpa [ZMod.val_one] using hm1
    exact ⟨1, hχ, fun n hn ↦ zmodTwoChar_injective (hn.symm.trans hχ)⟩

end ZModTwoChars

/-! ### Product Characters on `ℝ × ZMod 2` -/

section RealZModTwoChars

/-- Product character `(t, m) ↦ exp(i s t) * (-1)^(m n)` on `ℝ × ZMod 2`. -/
def realZModTwoChar (s : ℝ) (n : ZMod 2) : PontryaginDual (Multiplicative (ℝ × ZMod 2)) where
  toFun x :=
    PontryaginDual.realChar s (Multiplicative.ofAdd x.toAdd.1) *
      zmodTwoChar n (Multiplicative.ofAdd x.toAdd.2)
  map_one' := by simp
  map_mul' x y := by
    change PontryaginDual.realChar s (Multiplicative.ofAdd (x.toAdd.1 + y.toAdd.1)) *
        zmodTwoChar n (Multiplicative.ofAdd (x.toAdd.2 + y.toAdd.2)) =
      (PontryaginDual.realChar s (Multiplicative.ofAdd x.toAdd.1) *
          zmodTwoChar n (Multiplicative.ofAdd x.toAdd.2)) *
        (PontryaginDual.realChar s (Multiplicative.ofAdd y.toAdd.1) *
          zmodTwoChar n (Multiplicative.ofAdd y.toAdd.2))
    rw [ofAdd_add, ofAdd_add, map_mul, map_mul]
    ac_rfl
  continuous_toFun :=
    ((map_continuous (PontryaginDual.realChar s)).comp
      (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd))).mul
    ((map_continuous (zmodTwoChar n)).comp
      (continuous_ofAdd.comp (continuous_snd.comp continuous_toAdd)))

/-- Evaluation of `realZModTwoChar` at `(t, m)`. -/
@[simp]
theorem realZModTwoChar_apply (s : ℝ) (n : ZMod 2) (t : ℝ) (m : ZMod 2) :
    realZModTwoChar s n (Multiplicative.ofAdd (t, m)) =
      Circle.exp (s * t) * (-1 : Circle) ^ (m.val * n.val) := by
  change PontryaginDual.realChar s (Multiplicative.ofAdd t) *
      zmodTwoChar n (Multiplicative.ofAdd m) = _
  rw [PontryaginDual.realChar_apply, zmodTwoChar_apply]

/-- Complex evaluation of `realZModTwoChar` at `(t, m)`. -/
theorem realZModTwoChar_coe_apply (s : ℝ) (n : ZMod 2) (t : ℝ) (m : ZMod 2) :
    (realZModTwoChar s n (Multiplicative.ofAdd (t, m)) : ℂ) =
      Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) * (-1 : ℂ) ^ (m.val * n.val) := by
  rw [realZModTwoChar_apply, Circle.coe_mul, Circle.coe_exp, Circle.coe_pow]
  congr 2
  push_cast
  ring

/-- `realZModTwoChar 0 0` is the trivial character. -/
@[simp]
theorem realZModTwoChar_zero : realZModTwoChar 0 0 = 1 := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x]
  rcases x.toAdd with ⟨t, m⟩
  simp

/-- Componentwise addition of parameters corresponds to multiplication of `realZModTwoChar`. -/
theorem realZModTwoChar_add (s₁ s₂ : ℝ) (n₁ n₂ : ZMod 2) :
    realZModTwoChar (s₁ + s₂) (n₁ + n₂) = realZModTwoChar s₁ n₁ * realZModTwoChar s₂ n₂ := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x]
  rcases x.toAdd with ⟨t, m⟩
  rw [PontryaginDual.mul_apply, realZModTwoChar_apply, realZModTwoChar_apply,
    realZModTwoChar_apply, add_mul, Circle.exp_add, mul_comm m.val, mul_comm m.val, mul_comm m.val,
    circle_neg_one_pow_zmod_add]
  ac_rfl

/-- Inverting `realZModTwoChar s n` negates the real frequency and preserves `n`. -/
@[simp]
theorem realZModTwoChar_inv (s : ℝ) (n : ZMod 2) :
    (realZModTwoChar s n)⁻¹ = realZModTwoChar (-s) n := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x]
  rcases x.toAdd with ⟨t, m⟩
  rw [PontryaginDual.inv_apply, realZModTwoChar_apply, realZModTwoChar_apply, mul_inv,
    neg_mul, Circle.exp_neg, ← inv_pow, circle_neg_one_inv]

/-- Distinct parameters determine distinct characters on `ℝ × ZMod 2`. -/
theorem realZModTwoChar_injective {s₁ s₂ : ℝ} {n₁ n₂ : ZMod 2}
    (h : realZModTwoChar s₁ n₁ = realZModTwoChar s₂ n₂) : s₁ = s₂ ∧ n₁ = n₂ := by
  refine ⟨realChar_injective (PontryaginDual.ext fun t ↦ ?_),
    zmodTwoChar_injective (PontryaginDual.ext fun m ↦ ?_)⟩
  · have ht := congrArg (fun ψ : PontryaginDual (Multiplicative (ℝ × ZMod 2)) ↦
      ψ (Multiplicative.ofAdd (t.toAdd, (0 : ZMod 2)))) h
    rw [← ofAdd_toAdd t, PontryaginDual.realChar_apply, PontryaginDual.realChar_apply]
    simpa [realZModTwoChar_apply] using ht
  · have hm := congrArg (fun ψ : PontryaginDual (Multiplicative (ℝ × ZMod 2)) ↦
      ψ (Multiplicative.ofAdd ((0 : ℝ), m.toAdd))) h
    rw [← ofAdd_toAdd m, zmodTwoChar_apply, zmodTwoChar_apply]
    simpa [realZModTwoChar_apply] using hm

/-- Every continuous character on `ℝ × ZMod 2` equals `realZModTwoChar s n` for a unique
`(s, n) : ℝ × ZMod 2`. -/
theorem existsUnique_realZModTwoChar (χ : PontryaginDual (Multiplicative (ℝ × ZMod 2))) :
    ∃! p : ℝ × ZMod 2, χ = realZModTwoChar p.1 p.2 := by
  let χ₁ : PontryaginDual (Multiplicative ℝ) :=
    PontryaginDual.map (ContinuousAddMonoidHom.inl ℝ (ZMod 2)).toMultiplicative χ
  let χ₂ : PontryaginDual (Multiplicative (ZMod 2)) :=
    PontryaginDual.map (ContinuousAddMonoidHom.inr ℝ (ZMod 2)).toMultiplicative χ
  obtain ⟨s, hs, -⟩ := existsUnique_realChar χ₁
  obtain ⟨n, hn, -⟩ := existsUnique_zmodTwoChar χ₂
  have hχ : χ = realZModTwoChar s n := PontryaginDual.ext fun x ↦ by
    rw [← ofAdd_toAdd x]
    rcases x.toAdd with ⟨t, m⟩
    have hsplit : (t, m) = (t, (0 : ZMod 2)) + ((0 : ℝ), m) := by simp
    rw [realZModTwoChar_apply, hsplit, ofAdd_add, map_mul]
    have h1 : χ (Multiplicative.ofAdd (t, (0 : ZMod 2))) =
        PontryaginDual.realChar s (Multiplicative.ofAdd t) := by
      simpa [χ₁] using congrArg (fun ψ : PontryaginDual (Multiplicative ℝ) ↦
        ψ (Multiplicative.ofAdd t)) hs
    have h2 : χ (Multiplicative.ofAdd ((0 : ℝ), m)) =
        zmodTwoChar n (Multiplicative.ofAdd m) := by
      simpa [χ₂] using congrArg (fun ψ : PontryaginDual (Multiplicative (ZMod 2)) ↦
        ψ (Multiplicative.ofAdd m)) hn
    rw [h1, h2, PontryaginDual.realChar_apply, zmodTwoChar_apply]
  refine ⟨(s, n), hχ, ?_⟩
  rintro ⟨s', n'⟩ hsn'
  obtain ⟨hs', hn'⟩ := realZModTwoChar_injective (hsn'.symm.trans hχ)
  exact Prod.ext hs' hn'

end RealZModTwoChars

/-! ### Product Characters on `ℝ × K` -/

section RealGroupChars

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K]

/-- Product character `(t, k) ↦ exp(i s t) * l(k)` on `ℝ × K`. -/
def realGroupChar (s : ℝ) (l : PontryaginDual (Multiplicative K)) :
    PontryaginDual (Multiplicative (ℝ × K)) where
  toFun x :=
    PontryaginDual.realChar s (Multiplicative.ofAdd x.toAdd.1) *
      l (Multiplicative.ofAdd x.toAdd.2)
  map_one' := by simp
  map_mul' x y := by
    change PontryaginDual.realChar s (Multiplicative.ofAdd (x.toAdd.1 + y.toAdd.1)) *
        l (Multiplicative.ofAdd (x.toAdd.2 + y.toAdd.2)) =
      (PontryaginDual.realChar s (Multiplicative.ofAdd x.toAdd.1) *
          l (Multiplicative.ofAdd x.toAdd.2)) *
        (PontryaginDual.realChar s (Multiplicative.ofAdd y.toAdd.1) *
          l (Multiplicative.ofAdd y.toAdd.2))
    rw [ofAdd_add, ofAdd_add, map_mul, map_mul]
    ac_rfl
  continuous_toFun :=
    ((map_continuous (PontryaginDual.realChar s)).comp
      (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd))).mul
    ((map_continuous l).comp
      (continuous_ofAdd.comp (continuous_snd.comp continuous_toAdd)))

/-- Evaluation of `realGroupChar` at `(t, k)`. -/
@[simp]
theorem realGroupChar_apply (s : ℝ) (l : PontryaginDual (Multiplicative K)) (t : ℝ) (k : K) :
    realGroupChar s l (Multiplicative.ofAdd (t, k)) =
      Circle.exp (s * t) * l (Multiplicative.ofAdd k) := by
  change PontryaginDual.realChar s (Multiplicative.ofAdd t) * l (Multiplicative.ofAdd k) = _
  rw [PontryaginDual.realChar_apply]

/-- Complex evaluation of `realGroupChar` at `(t, k)`. -/
theorem realGroupChar_coe_apply (s : ℝ) (l : PontryaginDual (Multiplicative K)) (t : ℝ) (k : K) :
    (realGroupChar s l (Multiplicative.ofAdd (t, k)) : ℂ) =
      Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) * (l (Multiplicative.ofAdd k) : ℂ) := by
  rw [realGroupChar_apply, Circle.coe_mul, Circle.coe_exp]
  congr 2
  push_cast
  ring

/-- `realGroupChar 0 1` is the trivial character. -/
@[simp]
theorem realGroupChar_zero : realGroupChar (K := K) 0 1 = 1 := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x]
  rcases x.toAdd with ⟨t, k⟩
  simp

/-- Componentwise operations correspond to multiplication of `realGroupChar`. -/
theorem realGroupChar_mul (s₁ s₂ : ℝ) (l₁ l₂ : PontryaginDual (Multiplicative K)) :
    realGroupChar (s₁ + s₂) (l₁ * l₂) = realGroupChar s₁ l₁ * realGroupChar s₂ l₂ := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x]
  rcases x.toAdd with ⟨t, k⟩
  rw [PontryaginDual.mul_apply, realGroupChar_apply, realGroupChar_apply, realGroupChar_apply,
    PontryaginDual.mul_apply, add_mul, Circle.exp_add]
  ac_rfl

/-- Inverting `realGroupChar s l` negates the real frequency and inverts `l`. -/
@[simp]
theorem realGroupChar_inv (s : ℝ) (l : PontryaginDual (Multiplicative K)) :
    (realGroupChar s l)⁻¹ = realGroupChar (-s) l⁻¹ := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x]
  rcases x.toAdd with ⟨t, k⟩
  rw [PontryaginDual.inv_apply, realGroupChar_apply, realGroupChar_apply,
    PontryaginDual.inv_apply, mul_inv, neg_mul, Circle.exp_neg]

/-- Distinct parameters determine distinct characters on `ℝ × K`. -/
theorem realGroupChar_injective {s₁ s₂ : ℝ} {l₁ l₂ : PontryaginDual (Multiplicative K)}
    (h : realGroupChar s₁ l₁ = realGroupChar s₂ l₂) : s₁ = s₂ ∧ l₁ = l₂ := by
  refine ⟨realChar_injective (PontryaginDual.ext fun t ↦ ?_), PontryaginDual.ext fun k ↦ ?_⟩
  · have ht := congrArg (fun ψ : PontryaginDual (Multiplicative (ℝ × K)) ↦
      ψ (Multiplicative.ofAdd (t.toAdd, (0 : K)))) h
    rw [← ofAdd_toAdd t, PontryaginDual.realChar_apply, PontryaginDual.realChar_apply]
    simpa [realGroupChar_apply] using ht
  · have hk := congrArg (fun ψ : PontryaginDual (Multiplicative (ℝ × K)) ↦
      ψ (Multiplicative.ofAdd ((0 : ℝ), k.toAdd))) h
    rw [← ofAdd_toAdd k]
    simpa [realGroupChar_apply] using hk

/-- Every continuous character on `ℝ × K` equals `realGroupChar s l` for a unique pair `(s, l)`. -/
theorem existsUnique_realGroupChar (χ : PontryaginDual (Multiplicative (ℝ × K))) :
    ∃! p : ℝ × PontryaginDual (Multiplicative K), χ = realGroupChar p.1 p.2 := by
  let χR : PontryaginDual (Multiplicative ℝ) :=
    PontryaginDual.map (ContinuousAddMonoidHom.inl ℝ K).toMultiplicative χ
  let χK : PontryaginDual (Multiplicative K) :=
    PontryaginDual.map (ContinuousAddMonoidHom.inr ℝ K).toMultiplicative χ
  obtain ⟨s, hs, -⟩ := existsUnique_realChar χR
  have hχ : χ = realGroupChar s χK := PontryaginDual.ext fun x ↦ by
    rw [← ofAdd_toAdd x]
    rcases x.toAdd with ⟨t, k⟩
    have hsplit : (t, k) = (t, (0 : K)) + ((0 : ℝ), k) := by simp
    rw [realGroupChar_apply, hsplit, ofAdd_add, map_mul]
    have h1 : χ (Multiplicative.ofAdd (t, (0 : K))) =
        PontryaginDual.realChar s (Multiplicative.ofAdd t) := by
      simpa [χR] using congrArg (fun ψ : PontryaginDual (Multiplicative ℝ) ↦
        ψ (Multiplicative.ofAdd t)) hs
    have h2 : χ (Multiplicative.ofAdd ((0 : ℝ), k)) = χK (Multiplicative.ofAdd k) := by
      simp [χK]
    rw [h1, h2, PontryaginDual.realChar_apply]
  refine ⟨(s, χK), hχ, ?_⟩
  rintro ⟨s', l'⟩ h'
  obtain ⟨hs', hl'⟩ := realGroupChar_injective (h'.symm.trans hχ)
  exact Prod.ext hs' hl'

end RealGroupChars

/-! ### Product Characters on `ℝ × ZMod 2 × G` -/

section RealZModTwoGroupChars

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Product character `(t, m, g) ↦ exp(i s t) * (-1)^(m n) * h(g)` on `ℝ × ZMod 2 × G`. -/
def realZModTwoGroupChar (s : ℝ) (n : ZMod 2) (h : PontryaginDual (Multiplicative G)) :
    PontryaginDual (Multiplicative (ℝ × ZMod 2 × G)) where
  toFun x :=
    PontryaginDual.realChar s (Multiplicative.ofAdd x.toAdd.1) *
      zmodTwoChar n (Multiplicative.ofAdd x.toAdd.2.1) *
      h (Multiplicative.ofAdd x.toAdd.2.2)
  map_one' := by simp
  map_mul' x y := by
    change PontryaginDual.realChar s (Multiplicative.ofAdd (x.toAdd.1 + y.toAdd.1)) *
        zmodTwoChar n (Multiplicative.ofAdd (x.toAdd.2.1 + y.toAdd.2.1)) *
        h (Multiplicative.ofAdd (x.toAdd.2.2 + y.toAdd.2.2)) =
      (PontryaginDual.realChar s (Multiplicative.ofAdd x.toAdd.1) *
          zmodTwoChar n (Multiplicative.ofAdd x.toAdd.2.1) *
          h (Multiplicative.ofAdd x.toAdd.2.2)) *
        (PontryaginDual.realChar s (Multiplicative.ofAdd y.toAdd.1) *
          zmodTwoChar n (Multiplicative.ofAdd y.toAdd.2.1) *
          h (Multiplicative.ofAdd y.toAdd.2.2))
    rw [ofAdd_add, ofAdd_add, ofAdd_add, map_mul, map_mul, map_mul]
    ac_rfl
  continuous_toFun :=
    (((map_continuous (PontryaginDual.realChar s)).comp
        (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd))).mul
      ((map_continuous (zmodTwoChar n)).comp
        (continuous_ofAdd.comp (continuous_fst.comp (continuous_snd.comp continuous_toAdd))))).mul
    ((map_continuous h).comp
      (continuous_ofAdd.comp (continuous_snd.comp (continuous_snd.comp continuous_toAdd))))

/-- Evaluation of `realZModTwoGroupChar` at `(t, m, g)`. -/
@[simp]
theorem realZModTwoGroupChar_apply (s : ℝ) (n : ZMod 2) (h : PontryaginDual (Multiplicative G))
    (t : ℝ) (m : ZMod 2) (g : G) :
    realZModTwoGroupChar s n h (Multiplicative.ofAdd (t, m, g)) =
      Circle.exp (s * t) * (-1 : Circle) ^ (m.val * n.val) * h (Multiplicative.ofAdd g) := by
  change PontryaginDual.realChar s (Multiplicative.ofAdd t) *
      zmodTwoChar n (Multiplicative.ofAdd m) * h (Multiplicative.ofAdd g) = _
  rw [PontryaginDual.realChar_apply, zmodTwoChar_apply]

/-- Complex evaluation of `realZModTwoGroupChar` at `(t, m, g)`. -/
theorem realZModTwoGroupChar_coe_apply (s : ℝ) (n : ZMod 2)
    (h : PontryaginDual (Multiplicative G)) (t : ℝ) (m : ZMod 2) (g : G) :
    (realZModTwoGroupChar s n h (Multiplicative.ofAdd (t, m, g)) : ℂ) =
      Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) * (-1 : ℂ) ^ (m.val * n.val) *
        (h (Multiplicative.ofAdd g) : ℂ) := by
  rw [realZModTwoGroupChar_apply, Circle.coe_mul, Circle.coe_mul, Circle.coe_exp, Circle.coe_pow]
  congr 3
  push_cast
  ring

/-- `realZModTwoGroupChar 0 0 1` is the trivial character. -/
@[simp]
theorem realZModTwoGroupChar_zero : realZModTwoGroupChar (G := G) 0 0 1 = 1 := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x]
  rcases x.toAdd with ⟨t, m, g⟩
  simp

/-- Componentwise operations correspond to multiplication of `realZModTwoGroupChar`. -/
theorem realZModTwoGroupChar_mul (s₁ s₂ : ℝ) (n₁ n₂ : ZMod 2)
    (h₁ h₂ : PontryaginDual (Multiplicative G)) :
    realZModTwoGroupChar (s₁ + s₂) (n₁ + n₂) (h₁ * h₂) =
      realZModTwoGroupChar s₁ n₁ h₁ * realZModTwoGroupChar s₂ n₂ h₂ := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x]
  rcases x.toAdd with ⟨t, m, g⟩
  rw [PontryaginDual.mul_apply, realZModTwoGroupChar_apply, realZModTwoGroupChar_apply,
    realZModTwoGroupChar_apply, PontryaginDual.mul_apply, add_mul, Circle.exp_add,
    mul_comm m.val, mul_comm m.val, mul_comm m.val, circle_neg_one_pow_zmod_add]
  ac_rfl

/-- Inverting `realZModTwoGroupChar s n h` negates `s`, preserves `n`, and inverts `h`. -/
@[simp]
theorem realZModTwoGroupChar_inv (s : ℝ) (n : ZMod 2) (h : PontryaginDual (Multiplicative G)) :
    (realZModTwoGroupChar s n h)⁻¹ = realZModTwoGroupChar (-s) n h⁻¹ := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x]
  rcases x.toAdd with ⟨t, m, g⟩
  rw [PontryaginDual.inv_apply, realZModTwoGroupChar_apply, realZModTwoGroupChar_apply,
    PontryaginDual.inv_apply, mul_inv, mul_inv, neg_mul, Circle.exp_neg, ← inv_pow,
    circle_neg_one_inv]

/-- Distinct parameters determine distinct characters on `ℝ × ZMod 2 × G`. -/
theorem realZModTwoGroupChar_injective {s₁ s₂ : ℝ} {n₁ n₂ : ZMod 2}
    {h₁ h₂ : PontryaginDual (Multiplicative G)}
    (h : realZModTwoGroupChar s₁ n₁ h₁ = realZModTwoGroupChar s₂ n₂ h₂) :
    s₁ = s₂ ∧ n₁ = n₂ ∧ h₁ = h₂ := by
  refine ⟨realChar_injective (PontryaginDual.ext fun t ↦ ?_),
    zmodTwoChar_injective (PontryaginDual.ext fun m ↦ ?_), PontryaginDual.ext fun g ↦ ?_⟩
  · have ht := congrArg (fun ψ : PontryaginDual (Multiplicative (ℝ × ZMod 2 × G)) ↦
      ψ (Multiplicative.ofAdd (t.toAdd, (0 : ZMod 2), (0 : G)))) h
    rw [← ofAdd_toAdd t, PontryaginDual.realChar_apply, PontryaginDual.realChar_apply]
    simpa [realZModTwoGroupChar_apply] using ht
  · have hm := congrArg (fun ψ : PontryaginDual (Multiplicative (ℝ × ZMod 2 × G)) ↦
      ψ (Multiplicative.ofAdd ((0 : ℝ), m.toAdd, (0 : G)))) h
    rw [← ofAdd_toAdd m, zmodTwoChar_apply, zmodTwoChar_apply]
    simpa [realZModTwoGroupChar_apply] using hm
  · have hg := congrArg (fun ψ : PontryaginDual (Multiplicative (ℝ × ZMod 2 × G)) ↦
      ψ (Multiplicative.ofAdd ((0 : ℝ), (0 : ZMod 2), g.toAdd))) h
    rw [← ofAdd_toAdd g]
    simpa [realZModTwoGroupChar_apply] using hg

/-- Every continuous character on `ℝ × ZMod 2 × G` equals `realZModTwoGroupChar s n h` for a
unique triple `(s, n, h)`. -/
theorem existsUnique_realZModTwoGroupChar (χ : PontryaginDual (Multiplicative (ℝ × ZMod 2 × G))) :
    ∃! p : ℝ × ZMod 2 × PontryaginDual (Multiplicative G),
      χ = realZModTwoGroupChar p.1 p.2.1 p.2.2 := by
  let inlR : ℝ →ₜ+ ℝ × ZMod 2 × G :=
    ContinuousAddMonoidHom.inl ℝ (ZMod 2 × G)
  let inlZ : ZMod 2 →ₜ+ ℝ × ZMod 2 × G :=
    (ContinuousAddMonoidHom.inr ℝ (ZMod 2 × G)).comp (ContinuousAddMonoidHom.inl (ZMod 2) G)
  let inlG : G →ₜ+ ℝ × ZMod 2 × G :=
    (ContinuousAddMonoidHom.inr ℝ (ZMod 2 × G)).comp (ContinuousAddMonoidHom.inr (ZMod 2) G)
  let χR : PontryaginDual (Multiplicative ℝ) := PontryaginDual.map inlR.toMultiplicative χ
  let χZ : PontryaginDual (Multiplicative (ZMod 2)) := PontryaginDual.map inlZ.toMultiplicative χ
  let χG : PontryaginDual (Multiplicative G) := PontryaginDual.map inlG.toMultiplicative χ
  obtain ⟨s, hs, -⟩ := existsUnique_realChar χR
  obtain ⟨n, hn, -⟩ := existsUnique_zmodTwoChar χZ
  have hχ : χ = realZModTwoGroupChar s n χG := PontryaginDual.ext fun x ↦ by
    rw [← ofAdd_toAdd x]
    rcases x.toAdd with ⟨t, m, g⟩
    have hsplit : (t, m, g) = ((t, (0 : ZMod 2), (0 : G)) + ((0 : ℝ), m, (0 : G))) +
        ((0 : ℝ), (0 : ZMod 2), g) := by simp
    rw [realZModTwoGroupChar_apply, hsplit, ofAdd_add, ofAdd_add, map_mul, map_mul]
    have h1 : χ (Multiplicative.ofAdd (t, (0 : ZMod 2), (0 : G))) =
        PontryaginDual.realChar s (Multiplicative.ofAdd t) := by
      simpa [χR, inlR, Prod.zero_eq_mk] using congrArg (fun ψ : PontryaginDual (Multiplicative ℝ) ↦
        ψ (Multiplicative.ofAdd t)) hs
    have h2 : χ (Multiplicative.ofAdd ((0 : ℝ), m, (0 : G))) =
        zmodTwoChar n (Multiplicative.ofAdd m) := by
      simpa [χZ, inlZ] using congrArg (fun ψ : PontryaginDual (Multiplicative (ZMod 2)) ↦
        ψ (Multiplicative.ofAdd m)) hn
    have h3 : χ (Multiplicative.ofAdd ((0 : ℝ), (0 : ZMod 2), g)) =
        χG (Multiplicative.ofAdd g) := by
      simp [χG, inlG]
    rw [h1, h2, h3, PontryaginDual.realChar_apply, zmodTwoChar_apply]
  refine ⟨(s, n, χG), hχ, ?_⟩
  rintro ⟨s', n', h'⟩ hp'
  obtain ⟨hs', hn', hh'⟩ := realZModTwoGroupChar_injective (hp'.symm.trans hχ)
  exact Prod.ext hs' (Prod.ext hn' hh')

end RealZModTwoGroupChars

end Papers.arxiv_2405_20087

end
