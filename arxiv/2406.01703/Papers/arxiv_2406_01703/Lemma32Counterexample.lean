module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Carty, Young-Pil Choi, Chiara
   Cicolani, Cristina Pignotti, "Asymptotic synchronization of Kuramoto oscillators with time
   delay and non-universal interaction", arXiv:2406.01703v1, https://arxiv.org/abs/2406.01703.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2406_01703.DigraphDepth
public import Papers.arxiv_2406_01703.EnsembleAlg
public import Papers.arxiv_2406_01703.PhaseBoundVel
public import Papers.arxiv_2406_01703.System
public import Papers.arxiv_2406_01703.VelTrapping

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Counterexample to Unconstrained Single-Step Velocity Contraction (`t_* ≤ 2 τ`)

This module constructs an explicit 2-oscillator counterexample showing that the single-cycle
velocity contraction inequality in Lemma 3.2 (`\label{lemma 3}`) of Carty, Choi, Cicolani, and
Pignotti (`arXiv:2406.01703v1`, Section 3) fails on
$[t_* + (2 \gamma - 1) \tau, t_* + 2 \gamma \tau]$ under the literal assumption $t_* > \tau$
(`Kura_CCCP_24_06_03.tex:610`) when neither $t_* > 2 \tau$ nor the initial-history velocity bound
$|\dot{\theta}_k^0(s)| \le R_\omega$ on $(-\tau, 0)$ is imposed, even when all standing and local
hypotheses of Lemma 2.3 and $d_\theta(t) \le d_\infty$ for $t \ge t_*$ hold.

## Main declarations

* `Papers.«arxiv-2406.01703».exists_counterexample_lemma32_of_lt_two_tau`: explicit 2-oscillator
  witness on the complete digraph `Fin 2` with $\tau = 1$ and $t_* = 3 / 2 > \tau$ refuting the
  conclusion of Lemma 3.2 at $t = 5 / 2 \in [t_* + (2 \gamma - 1) \tau, t_* + 2 \gamma \tau]$.

## Source correspondence

* Section 3, Lemma 3.2 (`\label{lemma 3}`): counterexample motivating why the second-order
  Lipschitz step $|\dot{\omega}_L(t)| \le 2 \kappa R_\omega$ on $[t_* - \tau_L, t_*]$ requires
  either $t_* > 2 \tau$ (as supplied by `diam_phase_small`) or an initial velocity bound on
  $(-\tau, 0)$; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2406_01703

open Filter Finset Metric Real Set
open scoped Topology

/-! ### Smooth Polynomial Bump Function -/

/-- $C^1$ quartic bump function on $\mathbb{R}$ supported on $[a, b]$: equals
$16 ((s - a) / (b - a))^2 (1 - (s - a) / (b - a))^2$ for $s \in (a, b)$ and $0$ otherwise. -/
private noncomputable def smoothBump (a b s : ℝ) : ℝ :=
  if a < s ∧ s < b then
    16 * ((s - a) / (b - a)) ^ 2 * (1 - (s - a) / (b - a)) ^ 2
  else 0

/-- Definitional unfolding lemma for `smoothBump`. -/
private theorem smoothBump_def (a b s : ℝ) :
    smoothBump a b s =
      if a < s ∧ s < b then
        16 * ((s - a) / (b - a)) ^ 2 * (1 - (s - a) / (b - a)) ^ 2
      else 0 := rfl

/-- `smoothBump a b s` vanishes for `s ≤ a`. -/
private theorem smoothBump_eq_zero_of_le {a b s : ℝ} (hs : s ≤ a) : smoothBump a b s = 0 := by
  rw [smoothBump_def, ite_eq_right_iff]; rintro ⟨has, -⟩; linarith

/-- `smoothBump a b s` vanishes for `b ≤ s`. -/
private theorem smoothBump_eq_zero_of_ge {a b s : ℝ} (hs : b ≤ s) : smoothBump a b s = 0 := by
  rw [smoothBump_def, ite_eq_right_iff]; rintro ⟨-, hsb⟩; linarith

private lemma smoothBump_symm (a b s : ℝ) : smoothBump a b (a + b - s) = smoothBump a b s := by
  rw [smoothBump_def, smoothBump_def]
  by_cases h : a < s ∧ s < b
  · have h' : a < a + b - s ∧ a + b - s < b := ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [ite_eq_left h', ite_eq_left h]
    have hba : b - a ≠ 0 := by linarith [h.1, h.2]
    rw [show (a + b - s - a) / (b - a) = 1 - (s - a) / (b - a) by field_simp; ring]; ring
  · have h' : ¬ (a < a + b - s ∧ a + b - s < b) := fun ⟨h1, h2⟩ => h ⟨by linarith, by linarith⟩
    rw [ite_eq_right h', ite_eq_right h]

/-- Nonnegativity `0 ≤ smoothBump a b s` for all `a, b, s : ℝ`. -/
private theorem smoothBump_nonneg (a b s : ℝ) : 0 ≤ smoothBump a b s := by
  rw [smoothBump_def]; split_ifs
  · positivity
  · exact le_rfl

/-- Upper bound `smoothBump a b s ≤ 1` for all `a, b, s : ℝ`. -/
private theorem smoothBump_le_one (a b s : ℝ) : smoothBump a b s ≤ 1 := by
  rw [smoothBump_def]; split_ifs with h
  · let u : ℝ := (s - a) / (b - a)
    have h1 : 4 * u * (1 - u) ≤ 1 := by nlinarith [sq_nonneg (2 * u - 1)]
    have h2 : 0 ≤ u := div_nonneg (by linarith [h.1]) (by linarith [h.1, h.2])
    have h3 : 0 ≤ 1 - u :=
      sub_nonneg.mpr ((div_le_one (by linarith [h.1, h.2])).mpr (by linarith [h.2]))
    have h4 : 0 ≤ 4 * u * (1 - u) := by positivity
    change 16 * u ^ 2 * (1 - u) ^ 2 ≤ 1; nlinarith
  · norm_num

private lemma smoothBump_midpoint {a b : ℝ} (hab : a < b) : smoothBump a b ((a + b) / 2) = 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [smoothBump_def, ite_eq_left ⟨by linarith, by linarith⟩,
    show ((a + b) / 2 - a) / (b - a) = 1 / 2 by field_simp; ring]
  norm_num

private lemma hasDerivAt_quartic_poly (a b s : ℝ) :
    HasDerivAt
      (fun x => 16 * ((x - a) / (b - a)) ^ 2 * (1 - (x - a) / (b - a)) ^ 2)
      (32 * ((s - a) / (b - a)) * (1 - (s - a) / (b - a)) *
        (1 - 2 * ((s - a) / (b - a))) / (b - a)) s := by
  by_cases hba : b - a = 0
  · simp [hba, hasDerivAt_const]
  · have hu : HasDerivAt (fun x => (x - a) / (b - a)) (1 / (b - a)) s := by
      simpa using ((hasDerivAt_id s).sub_const a).div_const (b - a)
    have hv : HasDerivAt (fun x => 1 - (x - a) / (b - a)) (0 - 1 / (b - a)) s :=
      (hasDerivAt_const s (1 : ℝ)).fun_sub hu
    have hprod := ((hu.fun_mul hu).const_mul 16).fun_mul (hv.fun_mul hv)
    have hfn :
        (fun x => 16 * ((x - a) / (b - a) * ((x - a) / (b - a))) *
          ((1 - (x - a) / (b - a)) * (1 - (x - a) / (b - a)))) =
        (fun x => 16 * ((x - a) / (b - a)) ^ 2 * (1 - (x - a) / (b - a)) ^ 2) :=
      funext fun x => by ring
    rw [hfn] at hprod
    refine hprod.congr_deriv ?_; field_simp; ring

private lemma hasDerivAt_smoothBump_left {a b : ℝ} (hab : a < b) :
    HasDerivAt (smoothBump a b) 0 a := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds 0 (lt_min hba_pos (by positivity) :
    0 < min (b - a) (c * (b - a) ^ 2 / 16))] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  rw [smoothBump_eq_zero_of_le le_rfl, sub_zero, smul_eq_mul, mul_zero, sub_zero,
    Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_or_gt h 0 with hh_le | hh_pos
  · rw [smoothBump_eq_zero_of_le (by linarith), abs_zero]; positivity
  · have hlt_b : a + h < b := by linarith [lt_of_lt_of_le hh (min_le_left _ _), abs_of_pos hh_pos]
    rw [smoothBump_def, ite_eq_left ⟨by linarith, hlt_b⟩,
      show (a + h - a) / (b - a) = h / (b - a) by ring]
    have hu_pos : 0 < h / (b - a) := div_pos hh_pos hba_pos
    have hu_lt1 : h / (b - a) < 1 := (div_lt_one hba_pos).mpr (by linarith)
    have h1mu : (1 - h / (b - a)) ^ 2 ≤ 1 := by nlinarith
    rw [abs_of_nonneg (by positivity), abs_of_pos hh_pos]
    have hh_c : h < c * (b - a) ^ 2 / 16 := by
      linarith [lt_of_lt_of_le hh (min_le_right _ _), abs_of_pos hh_pos]
    have h16_le : 16 * h / (b - a) ^ 2 ≤ c := by rw [div_le_iff₀ (sq_pos_of_pos hba_pos)]; linarith
    calc
      16 * (h / (b - a)) ^ 2 * (1 - h / (b - a)) ^ 2
          ≤ 16 * (h / (b - a)) ^ 2 * 1 := by gcongr
      _ = (16 * h / (b - a) ^ 2) * h := by field_simp
      _ ≤ c * h := mul_le_mul_of_nonneg_right h16_le hh_pos.le

/-- Global differentiability of `smoothBump a b` on `ℝ`: `smoothBump a b` has derivative
`0` outside `(a, b)` and matches the quartic derivative inside `(a, b)` whenever `a < b`. -/
private theorem hasDerivAt_smoothBump {a b : ℝ} (hab : a < b) (s : ℝ) :
    HasDerivAt (smoothBump a b)
      (if a < s ∧ s < b then
        32 * ((s - a) / (b - a)) * (1 - (s - a) / (b - a)) *
          (1 - 2 * ((s - a) / (b - a))) / (b - a)
      else 0) s := by
  rcases lt_trichotomy s a with hsa | h_eq_a | has
  · rw [ite_eq_right fun ⟨h, _⟩ => not_lt.mpr hsa.le h]
    exact (hasDerivAt_const s 0).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hsa) fun _ hx =>
        smoothBump_eq_zero_of_le (le_of_lt hx))
  · subst h_eq_a
    rw [ite_eq_right fun ⟨h, _⟩ => lt_irrefl _ h]; exact hasDerivAt_smoothBump_left hab
  · rcases lt_trichotomy s b with hsb | h_eq_b | hbs
    · rw [ite_eq_left ⟨has, hsb⟩]
      exact (hasDerivAt_quartic_poly a b s).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds has hsb) fun x hx => by
          rw [smoothBump_def, ite_eq_left ⟨hx.1, hx.2⟩])
    · subst h_eq_b; rw [ite_eq_right fun ⟨_, h⟩ => lt_irrefl _ h]
      have hcomp := HasDerivAt.comp s
        (by simpa [add_sub_cancel_right] using hasDerivAt_smoothBump_left has)
        ((hasDerivAt_const s (a + s)).fun_sub (hasDerivAt_id s))
      have hfn : (smoothBump a s ∘ fun i => a + s - id i) = smoothBump a s :=
        funext fun x => smoothBump_symm a s x
      rwa [hfn, zero_mul] at hcomp
    · rw [ite_eq_right fun ⟨_, h⟩ => not_lt.mpr hbs.le h]
      exact (hasDerivAt_const s 0).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hbs) fun _ hx =>
          smoothBump_eq_zero_of_ge (le_of_lt hx))

private noncomputable def smoothBumpDeriv (a b s : ℝ) : ℝ :=
  if a < s ∧ s < b then
    32 * ((s - a) / (b - a)) * (1 - (s - a) / (b - a)) *
      (1 - 2 * ((s - a) / (b - a))) / (b - a)
  else 0

private lemma abs_smoothBumpDeriv_le {a b : ℝ} (hab : a < b) (s : ℝ) :
    |smoothBumpDeriv a b s| ≤ 8 / (b - a) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  dsimp only [smoothBumpDeriv]; split_ifs with h
  · let u : ℝ := (s - a) / (b - a)
    have hu0 : 0 ≤ u := div_nonneg (by linarith [h.1]) hba_pos.le
    have hu1 : u ≤ 1 := (div_le_one hba_pos).mpr (by linarith [h.2])
    have hprod_le : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * u - 1)]
    have hprod_nn : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
    have hmid_abs : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    change |32 * u * (1 - u) * (1 - 2 * u) / (b - a)| ≤ 8 / (b - a)
    rw [abs_div, abs_of_pos hba_pos, div_le_div_iff_of_pos_right hba_pos,
      show 32 * u * (1 - u) * (1 - 2 * u) = (32 * (u * (1 - u))) * (1 - 2 * u) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    calc
      32 * (u * (1 - u)) * |1 - 2 * u| ≤ 32 * (1 / 4) * 1 :=
        mul_le_mul (by linarith) hmid_abs (abs_nonneg _) (by positivity)
      _ = 8 := by norm_num
  · rw [abs_zero]; positivity

private lemma tendsto_smoothBumpDeriv_zero {a b : ℝ} (hab : a < b) {s : ℝ} (hs : s = a ∨ s = b) :
    Tendsto (smoothBumpDeriv a b) (𝓝 s) (𝓝 0) := by
  let p : ℝ → ℝ := fun x =>
    32 * ((x - a) / (b - a)) * (1 - (x - a) / (b - a)) * (1 - 2 * ((x - a) / (b - a))) / (b - a)
  have hp_cont : Continuous p := by fun_prop
  have hp_s : p s = 0 := by
    rcases hs with rfl | rfl
    · simp [p]
    · have hba : s - a ≠ 0 := sub_ne_zero.mpr hab.ne'; dsimp only [p]; rw [div_self hba]; ring
  have h_abs : Tendsto (fun x => |p x|) (𝓝 s) (𝓝 0) := by
    simpa [hp_s] using (hp_cont.continuousAt (x := s)).abs.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h_abs.neg) h_abs
    (fun _ => by
      dsimp only [smoothBumpDeriv]
      split_ifs <;> [exact neg_abs_le _; exact neg_nonpos.mpr (abs_nonneg _)])
    (fun _ => by
      dsimp only [smoothBumpDeriv]
      split_ifs <;> [exact le_abs_self _; exact abs_nonneg _])

private noncomputable def smoothBumpPrim (a b s : ℝ) : ℝ :=
  if s ≤ a then 0
  else if s < b then
    let u := (s - a) / (b - a)
    (b - a) * (16 / 3 * u ^ 3 - 8 * u ^ 4 + 16 / 5 * u ^ 5)
  else (8 / 15) * (b - a)

private lemma hasDerivAt_smoothBumpPrim_poly {a b : ℝ} (hab : a < b) (s : ℝ) :
    HasDerivAt
      (fun x =>
        (b - a) * (16 / 3 * ((x - a) / (b - a)) ^ 3 - 8 * ((x - a) / (b - a)) ^ 4 +
          16 / 5 * ((x - a) / (b - a)) ^ 5))
      (16 * ((s - a) / (b - a)) ^ 2 * (1 - (s - a) / (b - a)) ^ 2) s := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  let u : ℝ → ℝ := fun x => (x - a) / (b - a)
  have hu : HasDerivAt u (1 / (b - a)) s := by
    simpa [u] using ((hasDerivAt_id s).sub_const a).div_const (b - a)
  have hu2 := hu.fun_mul hu
  have hu3 := hu2.fun_mul hu
  have hu4 := hu3.fun_mul hu
  have hu5 := hu4.fun_mul hu
  have hcomb :=
    (((hu3.const_mul (16 / 3)).fun_sub (hu4.const_mul 8)).fun_add
      (hu5.const_mul (16 / 5))).const_mul (b - a)
  have hfn :
      (fun x => (b - a) *
        (16 / 3 * (u x * u x * u x) - 8 * (u x * u x * u x * u x) +
          16 / 5 * (u x * u x * u x * u x * u x))) =
      (fun x => (b - a) * (16 / 3 * (u x) ^ 3 - 8 * (u x) ^ 4 + 16 / 5 * (u x) ^ 5)) :=
    funext fun x => by ring
  rw [hfn] at hcomb; refine hcomb.congr_deriv ?_; dsimp only [u]; field_simp; ring

private lemma continuousOn_smoothBumpPrim {a b : ℝ} (hab : a < b) :
    ContinuousOn (smoothBumpPrim a b) (Set.Icc a b) := by
  have hpoly_cont : Continuous fun x =>
      (b - a) * (16 / 3 * ((x - a) / (b - a)) ^ 3 - 8 * ((x - a) / (b - a)) ^ 4 +
        16 / 5 * ((x - a) / (b - a)) ^ 5) := by fun_prop
  refine hpoly_cont.continuousOn.congr fun s hs => ?_
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  dsimp only; rw [smoothBumpPrim]
  rcases eq_or_lt_of_le hs.1 with rfl | has
  · rw [ite_eq_left le_rfl]; simp
  · rw [ite_eq_right (not_le.mpr has)]
    rcases eq_or_lt_of_le hs.2 with rfl | hsb
    · rw [ite_eq_right (lt_irrefl _), div_self hba]; ring
    · rw [ite_eq_left hsb]

private lemma hasDerivAt_smoothBumpPrim_Ioo {a b : ℝ} (hab : a < b) {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    HasDerivAt (smoothBumpPrim a b) (smoothBump a b s) s := by
  have hev : smoothBumpPrim a b =ᶠ[𝓝 s] fun x =>
      (b - a) * (16 / 3 * ((x - a) / (b - a)) ^ 3 - 8 * ((x - a) / (b - a)) ^ 4 +
        16 / 5 * ((x - a) / (b - a)) ^ 5) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun x hx => by
      rw [smoothBumpPrim, ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2]
  rw [show smoothBump a b s = 16 * ((s - a) / (b - a)) ^ 2 * (1 - (s - a) / (b - a)) ^ 2 by
    rw [smoothBump_def, ite_eq_left ⟨hs.1, hs.2⟩]]
  exact (hasDerivAt_smoothBumpPrim_poly hab s).congr_of_eventuallyEq hev

private lemma smoothBumpPrim_le {a b : ℝ} (hab : a < b) (s : ℝ) :
    smoothBumpPrim a b s ≤ (8 / 15) * (b - a) := by
  rcases le_or_gt s a with hsa | has
  · rw [smoothBumpPrim, ite_eq_left hsa]; have hba : 0 < b - a := sub_pos.mpr hab; positivity
  · rcases lt_or_ge s b with hsb | hbs
    · have hb_val : smoothBumpPrim a b b = (8 / 15) * (b - a) := by
        rw [smoothBumpPrim, ite_eq_right (not_le.mpr hab), ite_eq_right (lt_irrefl _)]
      have hmono : MonotoneOn (smoothBumpPrim a b) (Set.Icc s b) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s b)
          ((continuousOn_smoothBumpPrim hab).mono (Icc_subset_Icc_left has.le))
          (fun x hx => by
            rw [interior_Icc] at hx
            exact (hasDerivAt_smoothBumpPrim_Ioo hab ⟨has.trans hx.1, hx.2⟩).hasDerivWithinAt)
          (fun x _ => smoothBump_nonneg a b x)
      have hle := hmono ⟨le_rfl, hsb.le⟩ ⟨hsb.le, le_rfl⟩ hsb.le
      rwa [hb_val] at hle
    · rw [smoothBumpPrim, ite_eq_right (not_le.mpr has), ite_eq_right (not_lt.mpr hbs)]

/-! ### Elementary Calculus and Trigonometric Helpers -/

private lemma diff_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hd : ∀ s ∈ Set.Ioo a b, HasDerivAt f (f' s) s)
    (hub : ∀ s ∈ Set.Ioo a b, f' s ≤ C) : f b - f a ≤ C * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hd
    have hba : 0 < b - a := sub_pos.mpr hlt
    rw [show f b - f a = f' c * (b - a) by rw [hslope, div_mul_cancel₀ _ hba.ne']]
    exact mul_le_mul_of_nonneg_right (hub c hc) hba.le

private lemma diff_ge_of_hasDerivAt_ge {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hd : ∀ s ∈ Set.Ioo a b, HasDerivAt f (f' s) s)
    (hlb : ∀ s ∈ Set.Ioo a b, C ≤ f' s) : C * (b - a) ≤ f b - f a := by
  have h := diff_le_of_hasDerivAt_le (f := fun x => -f x) (f' := fun x => -f' x)
    hab hcont.neg (fun s hs => (hd s hs).neg) (fun s hs => neg_le_neg (hlb s hs))
  linarith

private lemma one_sub_exp_neg_ge_quad {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
  let g : ℝ → ℝ := fun t => (1 - Real.exp (-t)) - (t - t ^ 2 / 2)
  have hg_cont : ContinuousOn g (Set.Icc 0 x) := by fun_prop
  have hg_deriv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt g (Real.exp (-t) - (1 - t)) t := by
    intro t _
    have hexp : HasDerivAt (fun u => Real.exp (-u)) (Real.exp (-t) * -1) t :=
      (hasDerivAt_id t).neg.exp
    have hpoly : HasDerivAt (fun u => u - u ^ 2 / 2) (1 - t) t := by
      have h1 :=
        (hasDerivAt_id t).fun_sub (((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).div_const 2)
      rw [show (fun u : ℝ => id u - id u * id u / 2) = fun u => u - u ^ 2 / 2 by
        funext u; dsimp only [id]; ring] at h1
      exact h1.congr_deriv (by dsimp only [id]; ring)
    exact ((hasDerivAt_const t (1 : ℝ)).fun_sub hexp).fun_sub hpoly |>.congr_deriv (by ring)
  have hdiff := diff_ge_of_hasDerivAt_ge (C := 0) hx hg_cont hg_deriv
    (fun t _ => by linarith only [Real.add_one_le_exp (-t)])
  have hg0 : g 0 = 0 := by simp [g]
  dsimp only [g] at hdiff hg0; linarith only [hdiff, hg0]

/-! ### Parameter Verification for Lemma 2.3 Hypotheses -/

private lemma ce32_sin_five_halves : 1 / 2 ≤ Real.sin (5 / 2) := by
  have hpi3 : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
  have hle : Real.sin (5 * Real.pi / 6) ≤ Real.sin (5 / 2) := by
    rw [← Real.sin_pi_sub (5 * Real.pi / 6), ← Real.sin_pi_sub (5 / 2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [hpi3]) (by linarith only [hpi4]) (by linarith only [hpi3])
  have hval : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [← Real.sin_pi_sub, show Real.pi - 5 * Real.pi / 6 = Real.pi / 6 by ring,
      Real.sin_pi_div_six]
  linarith only [hle, hval]

private lemma ce32_lemma23_numeric_bounds {κ dInf D0 C2 : ℝ}
    (hκ_eq : κ = (10 : ℝ)⁻¹ ^ 8) (hdInf_eq : dInf = 1 / 200 - κ / 20)
    (hD0_le : D0 ≤ 3 / 2 + 1 / 200) (hc2_pos : 0 < C2) (hc2_ub : C2 ≤ 305) :
    max (1 / Real.sin (5 / 2)) (max (1 / Real.cos (κ * 1)) (2 / (1 - (2 : ℝ) / (5 / 2)))) < 15 ∧
      Real.tan (κ * 1) <
        (1 - 2 / (15 : ℝ)) * dInf /
          ((1 + 2 / (2 - D0)) * 2 * ((2 - 1 : ℕ) : ℝ) * C2) ∧
      dInf + κ * 1 < Real.pi / 2 ∧
      (1 + 2 / (2 - D0)) *
        ((0 + 2 * κ * Real.sin (κ * 1)) * ((2 - 1 : ℕ) : ℝ) * C2 /
          (2 * Real.cos (κ * 1))) *
        (1 / ((1 - 2 / (15 : ℝ)) * dInf)) < κ := by
  have hκ_pos : 0 < κ := by rw [hκ_eq]; positivity
  have hsin_xi : 1 / 2 ≤ Real.sin (5 / 2) := ce32_sin_five_halves
  have hcos_κ : 1 / 2 ≤ Real.cos κ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := κ)
    have hnum : (1 / 2 : ℝ) ≤ 1 - κ ^ 2 / 2 := by rw [hκ_eq]; norm_num
    exact hnum.trans h1
  have hsin_κ_nn : 0 ≤ Real.sin κ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hκ_pos.le (by rw [hκ_eq]; linarith [Real.pi_gt_three])
  have hsin_κ_le : Real.sin κ ≤ κ := Real.sin_le hκ_pos.le
  have hη1 : 1 / Real.sin (5 / 2) < 15 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hη2 : 1 / Real.cos (κ * 1) < 15 := by rw [mul_one, div_lt_iff₀ (by linarith)]; linarith
  have hη : max (1 / Real.sin (5 / 2))
      (max (1 / Real.cos (κ * 1)) (2 / (1 - (2 : ℝ) / (5 / 2)))) < 15 :=
    max_lt hη1 (max_lt hη2 (by norm_num))
  have hfrac_D0 : 1 + 2 / (2 - D0) ≤ 6 := by
    have hdiv : 2 / (2 - D0) ≤ 5 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hdInf_lb : 4 / 1000 ≤ dInf := by rw [hdInf_eq, hκ_eq]; norm_num
  have hβdInf_lb : (13 / 15 : ℝ) * (4 / 1000) ≤ (1 - 2 / (15 : ℝ)) * dInf := by linarith
  have htan :
      Real.tan (κ * 1) <
        (1 - 2 / (15 : ℝ)) * dInf / ((1 + 2 / (2 - D0)) * 2 * ((2 - 1 : ℕ) : ℝ) * C2) := by
    rw [mul_one, show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one]
    have htan_le : Real.tan κ ≤ 2 * κ := by
      rw [Real.tan_eq_sin_div_cos]
      have hdiv : Real.sin κ / Real.cos κ ≤ Real.sin κ / (1 / 2) :=
        div_le_div_of_nonneg_left hsin_κ_nn (by norm_num) hcos_κ
      linarith
    have hden_pos : 0 < (1 + 2 / (2 - D0)) * 2 * C2 := by
      have h1p_pos : 0 < 1 + 2 / (2 - D0) := by
        have : 0 ≤ 2 / (2 - D0) := div_nonneg zero_le_two (by linarith)
        linarith
      positivity
    have hden_le : (1 + 2 / (2 - D0)) * 2 * C2 ≤ 6 * 2 * 305 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfrac_D0 zero_le_two) hc2_ub hc2_pos.le (by norm_num)
    have hrhs_ge :
        ((13 / 15 : ℝ) * (4 / 1000)) / (6 * 2 * 305) ≤
          (1 - 2 / (15 : ℝ)) * dInf / ((1 + 2 / (2 - D0)) * 2 * C2) :=
      (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le).trans
        (div_le_div_of_nonneg_right hβdInf_lb hden_pos.le)
    have h2k_lt : 2 * κ < ((13 / 15 : ℝ) * (4 / 1000)) / (6 * 2 * 305) := by
      rw [hκ_eq]; norm_num
    linarith
  have hdelay : dInf + κ * 1 < Real.pi / 2 := by
    have h1 : dInf + κ * 1 < 1 := by rw [hdInf_eq, hκ_eq]; norm_num
    linarith [Real.pi_gt_three]
  have hκ_bound :
      (1 + 2 / (2 - D0)) *
        ((0 + 2 * κ * Real.sin (κ * 1)) * ((2 - 1 : ℕ) : ℝ) * C2 / (2 * Real.cos (κ * 1))) *
        (1 / ((1 - 2 / (15 : ℝ)) * dInf)) < κ := by
    rw [mul_one, zero_add, show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one]
    have hmid_le : 2 * κ * Real.sin κ * C2 / (2 * Real.cos κ) ≤ 2 * κ ^ 2 * 305 := by
      have hnum : 2 * κ * Real.sin κ * C2 ≤ 2 * κ ^ 2 * 305 := by
        have h1 : Real.sin κ * C2 ≤ κ * 305 :=
          mul_le_mul hsin_κ_le hc2_ub hc2_pos.le hκ_pos.le
        nlinarith
      exact (div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by linarith : (1 : ℝ) ≤ 2 * Real.cos κ)).trans (by simpa using hnum)
    have hmid_nn : 0 ≤ 2 * κ * Real.sin κ * C2 / (2 * Real.cos κ) := by
      have : 0 < Real.cos κ := by linarith
      positivity
    have htail_le : 1 / ((1 - 2 / (15 : ℝ)) * dInf) ≤ 300 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hprod1 :
        (1 + 2 / (2 - D0)) * (2 * κ * Real.sin κ * C2 / (2 * Real.cos κ)) ≤
          6 * (2 * κ ^ 2 * 305) :=
      mul_le_mul hfrac_D0 hmid_le hmid_nn (by norm_num)
    have hprod2 :
        (1 + 2 / (2 - D0)) * (2 * κ * Real.sin κ * C2 / (2 * Real.cos κ)) *
            (1 / ((1 - 2 / (15 : ℝ)) * dInf)) ≤
          6 * (2 * κ ^ 2 * 305) * 300 :=
      mul_le_mul hprod1 htail_le (by positivity) (by positivity)
    have hsmall : 6 * (2 * κ ^ 2 * 305) * 300 < κ := by rw [hκ_eq]; norm_num
    linarith
  exact ⟨hη, htan, hdelay, hκ_bound⟩

/-! ### Phase Trajectory and Velocity Window Estimates for the 2-Oscillator Witness -/

section WitnessTrajectory

private lemma ce32_vel_eq {G : Digraph (Fin 2)} {Ω : Fin 2 → ℝ} {κ : ℝ}
    {τMat : Fin 2 → Fin 2 → ℝ} {θ₀ θ : Fin 2 → ℝ → ℝ}
    (hG : G = ⟨fun i j => i ≠ j⟩) (hΩ : Ω = fun _ => 0)
    (hτMat : τMat = fun i j => if i = j then 0 else 1)
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {t : ℝ} (ht : 0 < t) :
    kuramotoVel θ 0 t = κ * Real.sin (θ 1 (t - 1) - θ 0 t) ∧
      kuramotoVel θ 1 t = κ * Real.sin (θ 0 (t - 1) - θ 1 t) := by
  have hadj01 : adjIndicator G 0 1 = 1 := by
    classical
    have h01 : G.Adj 0 1 := by rw [hG]; decide
    rw [adjIndicator_def, ite_eq_left h01]
  have hadj10 : adjIndicator G 1 0 = 1 := by
    classical
    have h10 : G.Adj 1 0 := by rw [hG]; decide
    rw [adjIndicator_def, ite_eq_left h10]
  have hτ01 : τMat 0 1 = 1 := by rw [hτMat]; simp
  have hτ10 : τMat 1 0 = 1 := by rw [hτMat]; simp
  exact ⟨by rw [kuramotoVel_of_pos hsol 0 ht, Fin.sum_univ_two, hΩ, hadj01, hτ01]; norm_num,
    by rw [kuramotoVel_of_pos hsol 1 ht, Fin.sum_univ_two, hΩ, hadj10, hτ10]; norm_num⟩

private lemma ce32_fin2_cases (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i <;> assumption

private lemma ce32_phaseDiam_two (θ : Fin 2 → ℝ → ℝ) (t : ℝ) :
    phaseDiam θ t = |θ 0 t - θ 1 t| := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  apply le_antisymm
  · rw [phaseDiam_def, vecDiam_def]
    refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ => ?_
    dsimp only
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;> simp [abs_sub_comm]
  · exact abs_sub_le_phaseDiam θ t 0 1

private lemma ce32_trajectory_basics {G : Digraph (Fin 2)} {Ω : Fin 2 → ℝ} {κ : ℝ}
    {τMat : Fin 2 → Fin 2 → ℝ} {θ₀ θ : Fin 2 → ℝ → ℝ}
    (hΩ_eq : Ω = fun _ => 0) (hκ_eq : κ = (10 : ℝ)⁻¹ ^ 8)
    (hmax : maxDelay τMat = 1) (hτ_nn : IsNonnegDelayMatrix τMat)
    (hθ₀_0 : θ₀ 0 = fun s => 1 / 200 - (3 / 2) * smoothBump (-1 / 16) 0 s)
    (hθ₀_1 : θ₀ 1 = fun s => -smoothBump (-1) (-1 / 2) s)
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) :
    (∀ i, ContinuousOn (θ i) (Set.Ici 0)) ∧
      θ 0 0 = 1 / 200 ∧
      θ 1 0 = 0 ∧
      (∀ t ≥ 0, |θ 0 t - 1 / 200| ≤ κ * t) ∧
      (∀ t ≥ 0, |θ 1 t| ≤ κ * t) := by
  have hκ_pos : 0 < κ := by rw [hκ_eq]; positivity
  have hRω : velBound Ω κ = κ := by simp [velBound_def, hΩ_eq]
  have hθ_cont : ∀ i, ContinuousOn (θ i) (Set.Ici 0) := fun i =>
    (hsol.continuousOn i).mono (Set.Ici_subset_Ici.mpr (by rw [hmax]; norm_num))
  have hθ0_zero : θ 0 0 = 1 / 200 := by
    rw [hsol.eqOn 0 ⟨by rw [hmax]; norm_num, le_rfl⟩, hθ₀_0]
    dsimp only; rw [smoothBump_eq_zero_of_ge le_rfl]; norm_num
  have hθ1_zero : θ 1 0 = 0 := by
    rw [hsol.eqOn 1 ⟨by rw [hmax]; norm_num, le_rfl⟩, hθ₀_1]
    dsimp only; rw [smoothBump_eq_zero_of_ge (by norm_num)]; norm_num
  have hdrift0 : ∀ t ≥ 0, |θ 0 t - 1 / 200| ≤ κ * t := fun t ht => by
    have h := abs_phase_sub_le hτ_nn hsol hκ_pos.le 0 le_rfl ht
    rwa [hθ0_zero, hRω, sub_zero, abs_of_nonneg ht] at h
  have hdrift1 : ∀ t ≥ 0, |θ 1 t| ≤ κ * t := fun t ht => by
    have h := abs_phase_sub_le hτ_nn hsol hκ_pos.le 1 le_rfl ht
    rwa [hθ1_zero, hRω, sub_zero, sub_zero, abs_of_nonneg ht] at h
  exact ⟨hθ_cont, hθ0_zero, hθ1_zero, hdrift0, hdrift1⟩

private lemma ce32_phase_bounds {G : Digraph (Fin 2)} {Ω : Fin 2 → ℝ} {κ dInf : ℝ}
    {τMat : Fin 2 → Fin 2 → ℝ} {θ₀ θ : Fin 2 → ℝ → ℝ}
    (hG_eq : G = ⟨fun i j => i ≠ j⟩) (hΩ_eq : Ω = fun _ => 0)
    (hκ_eq : κ = (10 : ℝ)⁻¹ ^ 8) (hdInf_eq : dInf = 1 / 200 - κ / 20)
    (hτMat_eq : τMat = fun i j => if i = j then 0 else 1)
    (hmax : maxDelay τMat = 1) (hτ_nn : IsNonnegDelayMatrix τMat)
    (hθ₀_0 : θ₀ 0 = fun s => 1 / 200 - (3 / 2) * smoothBump (-1 / 16) 0 s)
    (hθ₀_1 : θ₀ 1 = fun s => -smoothBump (-1) (-1 / 2) s)
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) :
    (∀ t ∈ Set.Icc (0 : ℝ) (3 / 2), θ 0 t ≤ 1 / 200) ∧
      θ 0 (3 / 2) ≤ 1 / 200 - (53 / 400) * κ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (5 / 2), -(1 / 20) * κ ≤ θ 1 t) ∧
      phaseDiam θ (3 / 2) ≤ dInf := by
  have hκ_pos : 0 < κ := by rw [hκ_eq]; positivity
  obtain ⟨hθ_cont, hθ0_zero, hθ1_zero, hdrift0, hdrift1⟩ :=
    ce32_trajectory_basics hΩ_eq hκ_eq hmax hτ_nn hθ₀_0 hθ₀_1 hsol
  have hθ₀1_le : ∀ s, θ₀ 1 s ≤ 0 := fun s => by
    rw [hθ₀_1]; dsimp only; linarith only [smoothBump_nonneg (-1) (-1 / 2) s]
  have hθ₀1_ge : ∀ s, -1 ≤ θ₀ 1 s := fun s => by
    rw [hθ₀_1]; dsimp only; linarith only [smoothBump_le_one (-1) (-1 / 2) s]
  have hvel0_nonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (3 / 2), kuramotoVel θ 0 t ≤ 0 := by
    intro t ⟨ht0, ht32⟩
    rw [(ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol ht0).1]
    have h1_ub : θ 1 (t - 1) ≤ (1 / 2) * κ := by
      rcases le_or_gt (t - 1) 0 with hle | hgt
      · rw [hsol.eqOn 1 ⟨by rw [hmax]; linarith only [ht0], hle⟩]
        linarith only [hκ_pos, hθ₀1_le (t - 1)]
      · have hd := (abs_le.mp (hdrift1 (t - 1) hgt.le)).2; nlinarith only [hκ_pos, ht32, hd]
    have h0_lb : 1 / 200 - (3 / 2) * κ ≤ θ 0 t := by
      have hd := (abs_le.mp (hdrift0 t ht0.le)).1; nlinarith only [hκ_pos, ht32, hd]
    have harg_neg : θ 1 (t - 1) - θ 0 t ≤ 0 := by
      have hk : 2 * κ < 1 / 200 := by rw [hκ_eq]; norm_num
      linarith only [h1_ub, h0_lb, hk]
    have harg_gt_neg_pi : -Real.pi ≤ θ 1 (t - 1) - θ 0 t := by
      have h1_lb : -1 ≤ θ 1 (t - 1) := by
        rcases le_or_gt (t - 1) 0 with hle | hgt
        · rw [hsol.eqOn 1 ⟨by rw [hmax]; linarith only [ht0], hle⟩]; exact hθ₀1_ge (t - 1)
        · have hd := (abs_le.mp (hdrift1 (t - 1) hgt.le)).1
          have hk : κ * (t - 1) ≤ 1 := by rw [hκ_eq]; linarith only [hgt, ht32]
          linarith only [hd, hk]
      have h0_ub : θ 0 t ≤ 1 / 200 + (3 / 2) * κ := by
        have hd := (abs_le.mp (hdrift0 t ht0.le)).2; nlinarith only [hκ_pos, ht32, hd]
      have hk_small : (3 / 2) * κ < 1 / 10 := by rw [hκ_eq]; norm_num
      linarith only [h1_lb, h0_ub, hk_small, Real.pi_gt_three]
    have hsin_le : Real.sin (θ 1 (t - 1) - θ 0 t) ≤ 0 := by
      rw [show θ 1 (t - 1) - θ 0 t = -(θ 0 t - θ 1 (t - 1)) by ring, Real.sin_neg]
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ 0 t - θ 1 (t - 1))
        (by linarith only [harg_neg]) (by linarith only [harg_gt_neg_pi])
      linarith only [hsin_nn]
    exact mul_nonpos_of_nonneg_of_nonpos hκ_pos.le hsin_le
  have hθ0_anti : AntitoneOn (θ 0) (Set.Icc 0 (3 / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := kuramotoVel θ 0) (convex_Icc 0 (3 / 2))
      ((hθ_cont 0).mono Icc_subset_Ici_self)
      (fun t ht => by
        rw [interior_Icc] at ht; exact (hasDerivAt_kuramotoVel hsol 0 ht.1).hasDerivWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; exact hvel0_nonpos t ⟨ht.1, ht.2.le⟩)
  have hθ0_le_half : ∀ t ∈ Set.Icc (0 : ℝ) (3 / 2), θ 0 t ≤ 1 / 200 := fun t ht =>
    (hθ0_anti ⟨le_rfl, by norm_num⟩ ht ht.1).trans_eq hθ0_zero
  have hθ0_32_ub : θ 0 (3 / 2) ≤ 1 / 200 - (53 / 400) * κ := by
    have h0_18 : θ 0 (1 / 8) ≤ 1 / 200 := hθ0_le_half (1 / 8) ⟨by norm_num, by norm_num⟩
    have h_38_32 : θ 0 (3 / 2) ≤ θ 0 (3 / 8) :=
      hθ0_anti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hdrop : θ 0 (3 / 8) - θ 0 (1 / 8) ≤ (-(53 / 100) * κ) * (3 / 8 - 1 / 8) := by
      refine diff_le_of_hasDerivAt_le (by norm_num)
        ((hθ_cont 0).mono fun x hx => by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith)
        (fun s hs => hasDerivAt_kuramotoVel hsol 0 (by linarith only [hs.1])) (fun s hs => ?_)
      rw [(ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol (by linarith only [hs.1])).1]
      have hs_mem : s - 1 ∈ Set.Icc (-maxDelay τMat) 0 := by
        rw [hmax]; exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      have h1_val : θ 1 (s - 1) = -smoothBump (-1) (-1 / 2) (s - 1) := by
        rw [hsol.eqOn 1 hs_mem, hθ₀_1]
      have hb_lb : 9 / 16 ≤ smoothBump (-1) (-1 / 2) (s - 1) := by
        rw [smoothBump_def, ite_eq_left ⟨by linarith only [hs.1], by linarith only [hs.2]⟩]
        let u : ℝ := (s - 1 - (-1)) / (-1 / 2 - (-1))
        have hu_eq : u = 2 * s := by dsimp only [u]; ring
        have hu_lo : 1 / 4 < u := by rw [hu_eq]; linarith only [hs.1]
        have hu_hi : u < 3 / 4 := by rw [hu_eq]; linarith only [hs.2]
        have hprod : 3 / 16 ≤ u * (1 - u) := by
          have : 0 ≤ (u - 1 / 4) * (3 / 4 - u) :=
            mul_nonneg (by linarith only [hu_lo]) (by linarith only [hu_hi])
          nlinarith only [this]
        change 9 / 16 ≤ 16 * u ^ 2 * (1 - u) ^ 2
        nlinarith only [hprod]
      have hs_nn : 0 ≤ s := by linarith only [hs.1]
      have h0_pos : 0 ≤ θ 0 s := by
        have hd := (abs_le.mp (hdrift0 s hs_nn)).1
        have hk : κ * s < 1 / 200 := by rw [hκ_eq]; linarith only [hs.2]
        linarith only [hd, hk]
      have h0_small : θ 0 s ≤ 1 / 100 := by
        have hd := (abs_le.mp (hdrift0 s hs_nn)).2
        have hk : κ * s < 1 / 200 := by rw [hκ_eq]; linarith only [hs.2]
        linarith only [hd, hk]
      let w : ℝ := smoothBump (-1) (-1 / 2) (s - 1) + θ 0 s
      have hw_lo : 9 / 16 ≤ w := by dsimp only [w]; linarith only [hb_lb, h0_pos]
      have hw_hi : w ≤ 1 + 1 / 100 := by
        dsimp only [w]; linarith only [smoothBump_le_one (-1) (-1 / 2) (s - 1), h0_small]
      have hsin_w : 53 / 100 ≤ Real.sin w := by
        have hsub := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 9 / 16)
        have hnum : (53 / 100 : ℝ) ≤ 9 / 16 - (9 / 16) ^ 3 / 6 := by norm_num
        have hw_pi2 : w ≤ Real.pi / 2 := by linarith only [hw_hi, Real.pi_gt_three]
        have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [Real.pi_gt_three]) hw_pi2 hw_lo
        linarith only [hsub, hnum, hmono]
      have hsin_neg : Real.sin (θ 1 (s - 1) - θ 0 s) = -Real.sin w := by
        rw [h1_val, show -smoothBump (-1) (-1 / 2) (s - 1) - θ 0 s = -w by dsimp only [w]; ring,
          Real.sin_neg]
      rw [hsin_neg]; nlinarith only [hκ_pos, hsin_w]
    linarith only [h0_18, h_38_32, hdrop]
  have hvel1_nonneg_pre : ∀ t ∈ Set.Ioo (0 : ℝ) (15 / 16), 0 ≤ kuramotoVel θ 1 t := by
    intro t ⟨ht0, ht15⟩
    rw [(ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol ht0).2]
    have hmem : t - 1 ∈ Set.Icc (-maxDelay τMat) 0 := by
      rw [hmax]; exact ⟨by linarith only [ht0], by linarith only [ht15]⟩
    have h0_val : θ 0 (t - 1) = 1 / 200 := by
      rw [hsol.eqOn 0 hmem, hθ₀_0]; dsimp only
      rw [smoothBump_eq_zero_of_le (by linarith only [ht15])]; norm_num
    have h1_ub : θ 1 t ≤ κ := by
      have hd := (abs_le.mp (hdrift1 t ht0.le)).2; nlinarith only [hκ_pos, ht15, hd]
    rw [h0_val]
    have harg_nn : 0 ≤ 1 / 200 - θ 1 t := by rw [hκ_eq] at h1_ub; linarith only [h1_ub]
    have harg_pi : 1 / 200 - θ 1 t ≤ Real.pi := by
      have hd := (abs_le.mp (hdrift1 t ht0.le)).1
      have h1_lb : -κ ≤ θ 1 t := by nlinarith only [hκ_pos, ht15, hd]
      rw [hκ_eq] at h1_lb; linarith only [h1_lb, Real.pi_gt_three]
    exact mul_nonneg hκ_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi harg_nn harg_pi)
  have hθ1_mono_pre : MonotoneOn (θ 1) (Set.Icc 0 (15 / 16)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := kuramotoVel θ 1) (convex_Icc 0 (15 / 16))
      ((hθ_cont 1).mono Icc_subset_Ici_self)
      (fun t ht => by
        rw [interior_Icc] at ht; exact (hasDerivAt_kuramotoVel hsol 1 ht.1).hasDerivWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; exact hvel1_nonneg_pre t ht)
  have hθ1_15_16_nn : 0 ≤ θ 1 (15 / 16) := by
    have h := hθ1_mono_pre ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    rwa [hθ1_zero] at h
  have hθ1_spike_lb : ∀ t ∈ Set.Icc (15 / 16 : ℝ) 1, -(1 / 20) * κ ≤ θ 1 t := by
    let F : ℝ → ℝ := fun s => θ 1 s + (3 / 2) * κ * smoothBumpPrim (-1 / 16) 0 (s - 1)
    have hsub_cont : ContinuousOn (fun s : ℝ => s - 1) (Set.Icc (15 / 16) 1) :=
      continuousOn_id.sub continuousOn_const
    have hF_cont : ContinuousOn F (Set.Icc (15 / 16) 1) :=
      ((hθ_cont 1).mono fun s hs => by
        simp only [Set.mem_Icc, Set.mem_Ici] at hs ⊢; linarith only [hs.1]).add
        (continuousOn_const.mul ((continuousOn_smoothBumpPrim (by norm_num)).comp
          hsub_cont fun s hs => ⟨by linarith only [hs.1], by linarith only [hs.2]⟩))
    have hF_mono : MonotoneOn F (Set.Icc (15 / 16) 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun s => kuramotoVel θ 1 s + (3 / 2) * κ * smoothBump (-1 / 16) 0 (s - 1))
        (convex_Icc (15 / 16) 1) hF_cont (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Icc] at hs
        have hd1 := hasDerivAt_kuramotoVel hsol 1 (by linarith only [hs.1] : 0 < s)
        have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 s := by
          simpa using (hasDerivAt_id s).sub_const 1
        have hdp := ((hasDerivAt_smoothBumpPrim_Ioo (by norm_num : (-1 / 16 : ℝ) < 0)
          ⟨by linarith only [hs.1], by linarith only [hs.2]⟩).comp s hsub).const_mul ((3 / 2) * κ)
        exact (hd1.fun_add hdp).congr_deriv (by ring) |>.hasDerivWithinAt
      · rw [interior_Icc] at hs
        rw [(ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol (by linarith only [hs.1])).2]
        have hmem : s - 1 ∈ Set.Icc (-maxDelay τMat) 0 := by
          rw [hmax]; exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
        have h0_val : θ 0 (s - 1) = 1 / 200 - (3 / 2) * smoothBump (-1 / 16) 0 (s - 1) := by
          rw [hsol.eqOn 0 hmem, hθ₀_0]
        have hs_nn : 0 ≤ s := by linarith only [hs.1]
        have h1_ub : θ 1 s ≤ κ := by
          have hd := (abs_le.mp (hdrift1 s hs_nn)).2; nlinarith only [hκ_pos, hs.2, hd]
        let bval := (3 / 2) * smoothBump (-1 / 16) 0 (s - 1)
        have hbval_nn : 0 ≤ bval := mul_nonneg (by norm_num) (smoothBump_nonneg _ _ _)
        have hsin_ge : -bval ≤ Real.sin (θ 0 (s - 1) - θ 1 s) := by
          rw [h0_val]
          change -bval ≤ Real.sin (1 / 200 - bval - θ 1 s)
          rcases le_or_gt (1 / 200 - bval - θ 1 s) 0 with hneg | hpos
          · have hle_sin := Real.le_sin hneg
            have hexcess : 0 ≤ 1 / 200 - θ 1 s := by rw [hκ_eq] at h1_ub; linarith only [h1_ub]
            linarith only [hle_sin, hexcess]
          · have hsin_nn : 0 ≤ Real.sin (1 / 200 - bval - θ 1 s) :=
              Real.sin_nonneg_of_nonneg_of_le_pi hpos.le (by
                have hd := (abs_le.mp (hdrift1 s hs_nn)).1
                have h1_lb : -κ ≤ θ 1 s := by nlinarith only [hκ_pos, hs.2, hd]
                rw [hκ_eq] at h1_lb; linarith only [hbval_nn, h1_lb, Real.pi_gt_three])
            linarith only [hbval_nn, hsin_nn]
        dsimp only [bval] at hsin_ge
        nlinarith only [hκ_pos, hsin_ge]
    intro t ht
    have hF_le := hF_mono ⟨le_rfl, by norm_num⟩ ht ht.1
    have hp0 : smoothBumpPrim (-1 / 16) 0 (15 / 16 - 1) = 0 := by
      rw [smoothBumpPrim, ite_eq_left (by norm_num)]
    have hpt : smoothBumpPrim (-1 / 16) 0 (t - 1) ≤ 1 / 30 := by
      have h := smoothBumpPrim_le (by norm_num : (-1 / 16 : ℝ) < 0) (t - 1)
      linarith only [h]
    dsimp only [F] at hF_le; rw [hp0, mul_zero, add_zero] at hF_le
    nlinarith only [hκ_pos, hθ1_15_16_nn, hF_le, hpt]
  have hvel1_nonneg_post : ∀ t ∈ Set.Ioo (1 : ℝ) (5 / 2), 0 ≤ kuramotoVel θ 1 t := by
    intro t ⟨ht1, ht25⟩
    rw [(ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol (by linarith only [ht1])).2]
    have ht_sub_nn : 0 ≤ t - 1 := by linarith only [ht1]
    have ht_nn : 0 ≤ t := by linarith only [ht1]
    have h0_lb : 1 / 200 - (3 / 2) * κ ≤ θ 0 (t - 1) := by
      have hd := (abs_le.mp (hdrift0 (t - 1) ht_sub_nn)).1; nlinarith only [hκ_pos, ht25, hd]
    have h1_ub : θ 1 t ≤ (5 / 2) * κ := by
      have hd := (abs_le.mp (hdrift1 t ht_nn)).2; nlinarith only [hκ_pos, ht25, hd]
    have harg_nn : 0 ≤ θ 0 (t - 1) - θ 1 t := by
      have hk : 4 * κ < 1 / 200 := by rw [hκ_eq]; norm_num
      linarith only [h0_lb, h1_ub, hk]
    have harg_pi : θ 0 (t - 1) - θ 1 t ≤ Real.pi := by
      have h0_ub : θ 0 (t - 1) ≤ 1 / 200 + (3 / 2) * κ := by
        have hd := (abs_le.mp (hdrift0 (t - 1) ht_sub_nn)).2; nlinarith only [hκ_pos, ht25, hd]
      have h1_lb : -(5 / 2) * κ ≤ θ 1 t := by
        have hd := (abs_le.mp (hdrift1 t ht_nn)).1; nlinarith only [hκ_pos, ht25, hd]
      have hk : 4 * κ < 1 / 10 := by rw [hκ_eq]; norm_num
      linarith only [h0_ub, h1_lb, hk, Real.pi_gt_three]
    exact mul_nonneg hκ_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi harg_nn harg_pi)
  have hθ1_mono_post : MonotoneOn (θ 1) (Set.Icc 1 (5 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := kuramotoVel θ 1) (convex_Icc 1 (5 / 2))
      ((hθ_cont 1).mono fun x hx => by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hasDerivAt_kuramotoVel hsol 1 (by linarith only [ht.1])).hasDerivWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; exact hvel1_nonneg_post t ht)
  have hθ1_lb_all : ∀ t ∈ Set.Icc (0 : ℝ) (5 / 2), -(1 / 20) * κ ≤ θ 1 t := by
    intro t ⟨ht0, ht25⟩
    rcases le_or_gt t (15 / 16) with h1 | h1
    · have hnn : 0 ≤ θ 1 t := by
        have h := hθ1_mono_pre ⟨le_rfl, by norm_num⟩ ⟨ht0, h1⟩ ht0
        rwa [hθ1_zero] at h
      linarith only [hκ_pos, hnn]
    · rcases le_or_gt t 1 with h2 | h2
      · exact hθ1_spike_lb t ⟨h1.le, h2⟩
      · exact (hθ1_spike_lb 1 ⟨by norm_num, le_rfl⟩).trans
          (hθ1_mono_post ⟨le_rfl, by norm_num⟩ ⟨h2.le, ht25⟩ h2.le)
  have hd_32 : phaseDiam θ (3 / 2) ≤ dInf := by
    rw [ce32_phaseDiam_two]
    have h0_lb : 1 / 200 - (3 / 2) * κ ≤ θ 0 (3 / 2) := by
      have hd := (abs_le.mp (hdrift0 (3 / 2) (by norm_num))).1; nlinarith only [hκ_pos, hd]
    have h1_ub : θ 1 (3 / 2) ≤ (3 / 2) * κ := by
      have hd := (abs_le.mp (hdrift1 (3 / 2) (by norm_num))).2; nlinarith only [hκ_pos, hd]
    have h1_lb : -(1 / 20) * κ ≤ θ 1 (3 / 2) := hθ1_lb_all (3 / 2) ⟨by norm_num, by norm_num⟩
    have hdiff_nn : 0 ≤ θ 0 (3 / 2) - θ 1 (3 / 2) := by
      have hk : 3 * κ ≤ 1 / 200 := by rw [hκ_eq]; norm_num
      linarith only [h0_lb, h1_ub, hk]
    rw [abs_of_nonneg hdiff_nn, hdInf_eq]; linarith only [hκ_pos, hθ0_32_ub, h1_lb]
  exact ⟨hθ0_le_half, hθ0_32_ub, hθ1_lb_all, hd_32⟩

private lemma ce32_phase_barrier {G : Digraph (Fin 2)} {Ω : Fin 2 → ℝ} {κ dInf : ℝ}
    {τMat : Fin 2 → Fin 2 → ℝ} {θ₀ θ : Fin 2 → ℝ → ℝ}
    (hG_eq : G = ⟨fun i j => i ≠ j⟩) (hΩ_eq : Ω = fun _ => 0)
    (hκ_eq : κ = (10 : ℝ)⁻¹ ^ 8) (hdInf_eq : dInf = 1 / 200 - κ / 20)
    (hτMat_eq : τMat = fun i j => if i = j then 0 else 1)
    (hmax : maxDelay τMat = 1) (hτ_nn : IsNonnegDelayMatrix τMat)
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    (hd_32 : phaseDiam θ (3 / 2) ≤ dInf) :
    ∀ t ≥ 3 / 2, phaseDiam θ t ≤ dInf := by
  have hκ_pos : 0 < κ := by rw [hκ_eq]; positivity
  have hRω : velBound Ω κ = κ := by simp [velBound_def, hΩ_eq]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hθ_cont : ∀ i, ContinuousOn (θ i) (Set.Ici (3 / 2)) := fun i =>
    (hsol.continuousOn i).mono (Set.Ici_subset_Ici.mpr (by rw [hmax]; norm_num))
  have hcont_abs : ContinuousOn (fun t => |θ 0 t - θ 1 t|) (Set.Ici (3 / 2)) :=
    ((hθ_cont 0).sub (hθ_cont 1)).abs
  have hlag : ∀ i, ∀ {s : ℝ}, 1 ≤ s → |θ i (s - 1) - θ i s| ≤ κ := by
    intro i s hs
    have h :=
      abs_phase_sub_le hτ_nn hsol hκ_pos.le i (by linarith : 0 ≤ s - 1) (by linarith : 0 ≤ s)
    rwa [hRω, show s - (s - 1) = 1 by ring, abs_one, mul_one, abs_sub_comm] at h
  have hderiv_sign : ∀ {a b : Fin 2} {s B : ℝ}, a ≠ b → 3 / 2 < s →
      dInf ≤ B → B ≤ 1 / 50 → θ a s - θ b s = B →
      HasDerivAt (fun x => θ a x - θ b x) (kuramotoVel θ a s - kuramotoVel θ b s) s ∧
        kuramotoVel θ a s - kuramotoVel θ b s < 0 := by
    intro a b s B hab hs hB_lo hB_hi hdiff
    have hs_pos : 0 < s := by linarith
    have hs1 : 1 ≤ s := by linarith
    refine ⟨(hasDerivAt_kuramotoVel hsol a hs_pos).fun_sub
      (hasDerivAt_kuramotoVel hsol b hs_pos), ?_⟩
    have hlag_b := abs_le.mp (hlag b hs1)
    have hlag_a := abs_le.mp (hlag a hs1)
    have hk_lt_B : 2 * κ < B := by
      have : 2 * κ < dInf := by rw [hdInf_eq, hκ_eq]; norm_num
      linarith
    have hB_k_pi : B + κ < Real.pi := by
      have : (1 / 50 : ℝ) + κ < 1 := by rw [hκ_eq]; norm_num
      linarith [Real.pi_gt_three]
    have hsin_b_neg : Real.sin (θ b (s - 1) - θ a s) < 0 := by
      have hub : θ b (s - 1) - θ a s < 0 := by linarith [hlag_b.2]
      have hlb : -Real.pi < θ b (s - 1) - θ a s := by linarith [hlag_b.1]
      rw [show θ b (s - 1) - θ a s = -(θ a s - θ b (s - 1)) by ring, Real.sin_neg]
      exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hsin_a_pos : 0 < Real.sin (θ a (s - 1) - θ b s) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hlag_a.1]) (by linarith [hlag_a.2])
    have hv := ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol hs_pos
    rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
    · exact absurd rfl hab
    · rw [hv.1, hv.2]; nlinarith
    · rw [hv.2, hv.1]; nlinarith
    · exact absurd rfl hab
  have heps : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 100), ∀ t ≥ 3 / 2, |θ 0 t - θ 1 t| < dInf + ε := by
    intro ε ⟨hε_pos, hε_ub⟩
    let B : ℝ := dInf + ε
    let S : Set ℝ := {t : ℝ | 3 / 2 ≤ t ∧ B ≤ |θ 0 t - θ 1 t|}
    by_cases hS : S.Nonempty
    · exfalso
      let s : ℝ := sInf S
      have hs_ge : 3 / 2 ≤ s := le_csInf hS fun t ht => ht.1
      have h32_lt : |θ 0 (3 / 2) - θ 1 (3 / 2)| < B := by
        rw [← ce32_phaseDiam_two]
        exact lt_of_le_of_lt hd_32 (lt_add_of_pos_right dInf hε_pos)
      have hev_nhds : ∀ᶠ t in 𝓝[Set.Ici (3 / 2)] (3 / 2), |θ 0 t - θ 1 t| < B :=
        (hcont_abs (3 / 2) le_rfl).tendsto.eventually (Iio_mem_nhds h32_lt)
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_nhds
      have hs_gt : 3 / 2 < s := by
        have hle : 3 / 2 + δ / 2 ≤ s := le_csInf hS fun t ⟨ht_ge, ht_B⟩ => by
          by_contra! hlt
          have hmem : t ∈ Metric.ball (3 / 2) δ ∩ Set.Ici (3 / 2) := by
            refine ⟨?_, ht_ge⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
            linarith
          exact not_lt.mpr ht_B (hball hmem)
        linarith
      have hB_at_s : B ≤ |θ 0 s - θ 1 s| := by
        have hex_seq : ∀ n : ℕ, ∃ t ∈ S, t < s + 1 / ((n : ℝ) + 1) := fun n =>
          Real.lt_sInf_add_pos hS (div_pos zero_lt_one (by positivity))
        choose seq hseq_mem hseq_lt using hex_seq
        have hseq_tend : Tendsto seq atTop (𝓝[Set.Ici (3 / 2)] s) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun n => (hseq_mem n).1)
          have hzero : Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1)) atTop (𝓝 (s + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          rw [add_zero] at hzero
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
            (fun n => csInf_le ⟨3 / 2, fun x hx => hx.1⟩ (hseq_mem n))
            (fun n => (hseq_lt n).le)
        exact ge_of_tendsto ((hcont_abs s hs_ge).tendsto.comp hseq_tend)
          (Eventually.of_forall fun n => (hseq_mem n).2)
      have hlt_Ico : ∀ t ∈ Set.Ico (3 / 2) s, |θ 0 t - θ 1 t| < B := by
        intro t ht
        by_contra! hge
        exact not_le.mpr ht.2 (csInf_le ⟨3 / 2, fun x hx => hx.1⟩ ⟨ht.1, hge⟩)
      have hB_eq : |θ 0 s - θ 1 s| = B := by
        apply le_antisymm _ hB_at_s
        have hsub : Set.Ico (3 / 2) s ∈ 𝓝[<] s := Ico_mem_nhdsLT hs_gt
        have hlim : Tendsto (fun x => |θ 0 x - θ 1 x|) (𝓝[<] s) (𝓝 |θ 0 s - θ 1 s|) :=
          ((hcont_abs s hs_ge).mono Set.Ico_subset_Ici_self).tendsto.mono_left
            (nhdsWithin_le_of_mem hsub)
        exact le_of_tendsto hlim (eventually_of_mem hsub fun x hx => (hlt_Ico x hx).le)
      have hB_lo : dInf ≤ B := by dsimp only [B]; linarith
      have hB_hi : B ≤ 1 / 50 := by dsimp only [B]; rw [hdInf_eq, hκ_eq]; linarith
      have hex_pair : ∃ a b : Fin 2, a ≠ b ∧ θ a s - θ b s = B := by
        rcases le_or_gt 0 (θ 0 s - θ 1 s) with hsign | hsign
        · exact ⟨0, 1, by decide, (abs_of_nonneg hsign).symm.trans hB_eq⟩
        · refine ⟨1, 0, by decide, ?_⟩
          have : -(θ 0 s - θ 1 s) = B := (abs_of_neg hsign).symm.trans hB_eq; linarith
      obtain ⟨a, b, hab, hdiff_ab⟩ := hex_pair
      obtain ⟨hd_ab, hneg_ab⟩ := hderiv_sign hab hs_gt hB_lo hB_hi hdiff_ab
      let D : ℝ := kuramotoVel θ a s - kuramotoVel θ b s
      change HasDerivAt (fun x => θ a x - θ b x) D s at hd_ab
      change D < 0 at hneg_ab
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hd_ab
      have hhalf_pos : 0 < (-D) / 2 := by linarith
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (hd_ab hhalf_pos)
      let h : ℝ := -(min (r / 2) ((s - 3 / 2) / 2))
      have hh_neg : h < 0 := neg_lt_zero.mpr (lt_min (by linarith) (by linarith))
      have hh_mem : h ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hh_neg]
        linarith [min_le_left (r / 2) ((s - 3 / 2) / 2)]
      have hineq : |θ a (s + h) - θ b (s + h) - (θ a s - θ b s) - h * D| ≤ (-D / 2) * |h| := by
        simpa [smul_eq_mul, Real.norm_eq_abs] using hr_ball hh_mem
      rw [abs_of_neg hh_neg] at hineq
      have hs_add_mem : s + h ∈ Set.Ico (3 / 2) s := by
        refine ⟨?_, by linarith⟩
        dsimp only [h]; linarith [min_le_right (r / 2) ((s - 3 / 2) / 2)]
      have hab_le_abs : θ a (s + h) - θ b (s + h) ≤ |θ 0 (s + h) - θ 1 (s + h)| := by
        rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
        · exact absurd rfl hab
        · exact le_abs_self _
        · rw [abs_sub_comm]; exact le_abs_self _
        · exact absurd rfl hab
      have hab_lt_B : θ a (s + h) - θ b (s + h) < B :=
        hab_le_abs.trans_lt (hlt_Ico (s + h) hs_add_mem)
      have herr := (abs_le.mp hineq).1
      rw [hdiff_ab] at herr; nlinarith
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      intro t ht; by_contra! hge
      have hmem : t ∈ S := ⟨ht, hge⟩
      rw [hS] at hmem; exact Set.notMem_empty t hmem
  intro t ht; rw [ce32_phaseDiam_two]; by_contra! hgt
  let ε : ℝ := min (1 / 200) ((|θ 0 t - θ 1 t| - dInf) / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_lt : ε < 1 / 100 := (min_le_left _ _).trans_lt (by norm_num)
  have hlt := heps ε ⟨hε_pos, hε_lt⟩ t ht
  have hle : dInf + ε ≤ |θ 0 t - θ 1 t| := by
    linarith [min_le_right (1 / 200) ((|θ 0 t - θ 1 t| - dInf) / 2)]
  linarith

private lemma ce32_window_vel_bounds {G : Digraph (Fin 2)} {Ω : Fin 2 → ℝ} {κ : ℝ}
    {τMat : Fin 2 → Fin 2 → ℝ} {θ₀ θ : Fin 2 → ℝ → ℝ}
    (hG_eq : G = ⟨fun i j => i ≠ j⟩) (hΩ_eq : Ω = fun _ => 0)
    (hκ_eq : κ = (10 : ℝ)⁻¹ ^ 8)
    (hτMat_eq : τMat = fun i j => if i = j then 0 else 1)
    (hmax : maxDelay τMat = 1) (hτ_nn : IsNonnegDelayMatrix τMat)
    (htauOut : ∀ i, tauOut G τMat i = 1)
    (hθ₀_0 : θ₀ 0 = fun s => 1 / 200 - (3 / 2) * smoothBump (-1 / 16) 0 s)
    (hθ₀_1 : θ₀ 1 = fun s => -smoothBump (-1) (-1 / 2) s)
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    (hθ0_le_half : ∀ t ∈ Set.Icc (0 : ℝ) (3 / 2), θ 0 t ≤ 1 / 200)
    (hθ1_lb_all : ∀ t ∈ Set.Icc (0 : ℝ) (5 / 2), -(1 / 20) * κ ≤ θ 1 t) :
    windowMaxVel θ (tauOut G τMat) (3 / 2) ≤ κ * Real.sin (1 / 200) + (1 / 20) * κ ^ 2 ∧
      (4 / 1000) * κ ≤ windowMaxVel θ (tauOut G τMat) (3 / 2) ∧
      windowMinVel θ (tauOut G τMat) (3 / 2) ≤ -(99 / 100) * κ := by
  have hκ_pos : 0 < κ := by rw [hκ_eq]; positivity
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hT_gt : maxDelay τMat < 3 / 2 := by rw [hmax]; norm_num
  have hrad_nn : ∀ j, 0 ≤ tauOut G τMat j := fun j => by rw [htauOut j]; norm_num
  have hrad_le : ∀ j, tauOut G τMat j ≤ maxDelay τMat := fun j => by rw [htauOut j, hmax]
  obtain ⟨-, hθ0_zero, -, hdrift0, hdrift1⟩ :=
    ce32_trajectory_basics hΩ_eq hκ_eq hmax hτ_nn hθ₀_0 hθ₀_1 hsol
  have hθ0_le_all : ∀ s ∈ Set.Icc (-1 : ℝ) (3 / 2), θ 0 s ≤ 1 / 200 := by
    intro s ⟨hs_lo, hs_hi⟩
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [hsol.eqOn 0 ⟨by rw [hmax]; linarith, hs0⟩, hθ₀_0]; dsimp only
      linarith [smoothBump_nonneg (-1 / 16) 0 s]
    · exact hθ0_le_half s ⟨hs0.le, hs_hi⟩
  have hM0_ub :
      windowMaxVel θ (tauOut G τMat) (3 / 2) ≤ κ * Real.sin (1 / 200) + (1 / 20) * κ ^ 2 := by
    obtain ⟨i, s, hs, hmax_eq⟩ := exists_eq_windowMaxVel hτ_nn hsol hT_gt hrad_nn hrad_le
    rw [← hmax_eq]; rw [htauOut i] at hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hsin_half_nn : 0 ≤ Real.sin (1 / 200) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
    rcases hfin2 i with rfl | rfl
    · rw [(ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol hs_pos).1]
      have h1_ub : θ 1 (s - 1) ≤ (1 / 2) * κ := by
        rcases le_or_gt (s - 1) 0 with hle | hgt
        · rw [hsol.eqOn 1 ⟨by rw [hmax]; linarith [hs.1], hle⟩, hθ₀_1]; dsimp only
          linarith [smoothBump_nonneg (-1) (-1 / 2) (s - 1)]
        · have hd := (abs_le.mp (hdrift1 (s - 1) hgt.le)).2; nlinarith [hs.2]
      have h0_lb : 1 / 200 - (3 / 2) * κ ≤ θ 0 s := by
        have hd := (abs_le.mp (hdrift0 s hs_pos.le)).1; nlinarith [hs.2]
      have harg_neg : θ 1 (s - 1) - θ 0 s ≤ 0 := by
        have : 2 * κ < 1 / 200 := by rw [hκ_eq]; norm_num
        linarith
      have harg_gt : -Real.pi ≤ θ 1 (s - 1) - θ 0 s := by
        have h1_lb : -1 ≤ θ 1 (s - 1) := by
          rcases le_or_gt (s - 1) 0 with hle | hgt
          · rw [hsol.eqOn 1 ⟨by rw [hmax]; linarith [hs.1], hle⟩, hθ₀_1]; dsimp only
            linarith [smoothBump_le_one (-1) (-1 / 2) (s - 1)]
          · have hd := (abs_le.mp (hdrift1 (s - 1) hgt.le)).1
            have : κ * (s - 1) ≤ 1 := by rw [hκ_eq]; linarith [hs.2]
            linarith
        have h0_ub := hθ0_le_half s ⟨hs_pos.le, hs.2⟩
        linarith [Real.pi_gt_three]
      have hsin_np : Real.sin (θ 1 (s - 1) - θ 0 s) ≤ 0 := by
        rw [show θ 1 (s - 1) - θ 0 s = -(θ 0 s - θ 1 (s - 1)) by ring, Real.sin_neg]
        have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ 0 s - θ 1 (s - 1))
          (by linarith) (by linarith)
        linarith
      exact (mul_nonpos_of_nonneg_of_nonpos hκ_pos.le hsin_np).trans (by positivity)
    · rw [(ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol hs_pos).2]
      have h0_le : θ 0 (s - 1) ≤ 1 / 200 :=
        hθ0_le_all (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h1_ge : -(1 / 20) * κ ≤ θ 1 s := hθ1_lb_all s ⟨hs_pos.le, by linarith [hs.2]⟩
      let u : ℝ := θ 0 (s - 1) - θ 1 s
      have hu_ub : u ≤ 1 / 200 + (1 / 20) * κ := by dsimp only [u]; linarith
      have hsin_ub : Real.sin u ≤ Real.sin (1 / 200) + (1 / 20) * κ := by
        rcases le_or_gt u (1 / 200) with hle | hgt
        · rcases le_or_gt 0 u with hu0 | hu0
          · have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]) hle
            linarith
          · have h0_lb : -2 ≤ θ 0 (s - 1) := by
              rcases le_or_gt (s - 1) 0 with hs0 | hs0
              · rw [hsol.eqOn 0 ⟨by rw [hmax]; linarith [hs.1], hs0⟩, hθ₀_0]; dsimp only
                linarith [smoothBump_le_one (-1 / 16) 0 (s - 1)]
              · have hd := (abs_le.mp (hdrift0 (s - 1) hs0.le)).1
                have : κ * (s - 1) ≤ 1 := by rw [hκ_eq]; linarith [hs.2]
                linarith
            have h1_ub : θ 1 s ≤ 2 * κ := by
              have hd := (abs_le.mp (hdrift1 s hs_pos.le)).2; nlinarith [hs.2]
            have hu_gt_pi : -Real.pi ≤ u := by
              dsimp only [u]; rw [hκ_eq] at h1_ub; linarith [Real.pi_gt_three]
            have hsin_np : Real.sin u ≤ 0 := by
              rw [show u = -(-u) by ring, Real.sin_neg]
              have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -u) (by linarith) (by linarith)
              linarith
            linarith
        · have hlip := (abs_le.mp (Real.abs_sin_sub_sin_le u (1 / 200))).2
          rw [abs_of_pos (by linarith)] at hlip; linarith
      change κ * Real.sin u ≤ κ * Real.sin (1 / 200) + (1 / 20) * κ ^ 2; nlinarith
  have hM0_lb : (4 / 1000) * κ ≤ windowMaxVel θ (tauOut G τMat) (3 / 2) := by
    have hmem : (1 : ℝ) ∈ Set.Icc (3 / 2 - tauOut G τMat 1) (3 / 2) := by rw [htauOut 1]; norm_num
    have hle := kuramotoVel_le_windowMaxVel hτ_nn hsol hT_gt hrad_le 1 hmem
    rw [(ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol zero_lt_one).2, sub_self, hθ0_zero] at hle
    have h1_ub : θ 1 1 ≤ κ := by have hd := (abs_le.mp (hdrift1 1 zero_le_one)).2; linarith
    have h1_lb : -κ ≤ θ 1 1 := by have hd := (abs_le.mp (hdrift1 1 zero_le_one)).1; linarith
    have harg_lb : 49 / 10000 ≤ 1 / 200 - θ 1 1 := by rw [hκ_eq] at h1_ub; linarith
    have harg_pi2 : 1 / 200 - θ 1 1 ≤ Real.pi / 2 := by
      rw [hκ_eq] at h1_lb; linarith [Real.pi_gt_three]
    have hsin_ge : 4 / 1000 ≤ Real.sin (1 / 200 - θ 1 1) := by
      have hcube := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 49 / 10000)
      have hnum : (4 / 1000 : ℝ) ≤ 49 / 10000 - (49 / 10000) ^ 3 / 6 := by norm_num
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_gt_three]) harg_pi2 harg_lb
      linarith
    nlinarith
  have hm0_ub : windowMinVel θ (tauOut G τMat) (3 / 2) ≤ -(99 / 100) * κ := by
    have hmem : (31 / 32 : ℝ) ∈ Set.Icc (3 / 2 - tauOut G τMat 1) (3 / 2) := by
      rw [htauOut 1]; norm_num
    have hge := windowMinVel_le_kuramotoVel hτ_nn hsol hT_gt hrad_le 1 hmem
    rw [(ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol (by norm_num)).2] at hge
    have h0_spike : θ 0 (31 / 32 - 1) = -299 / 200 := by
      have hmem0 : (31 / 32 - 1 : ℝ) ∈ Set.Icc (-maxDelay τMat) 0 := by rw [hmax]; norm_num
      rw [hsol.eqOn 0 hmem0, hθ₀_0]; dsimp only
      rw [show (31 / 32 - 1 : ℝ) = (-1 / 16 + 0) / 2 by norm_num, smoothBump_midpoint (by norm_num)]
      norm_num
    rw [h0_spike] at hge
    have h1_abs := abs_le.mp (hdrift1 (31 / 32) (by norm_num))
    let w : ℝ := 299 / 200 + θ 1 (31 / 32)
    have hw_lb : 149 / 100 ≤ w := by dsimp only [w]; rw [hκ_eq] at h1_abs; linarith [h1_abs.1]
    have hw_ub : w ≤ 301 / 200 := by dsimp only [w]; rw [hκ_eq] at h1_abs; linarith [h1_abs.2]
    have hsin_w : 99 / 100 ≤ Real.sin w := by
      rw [← Real.cos_pi_div_two_sub w]
      have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 2 - w)
      have hd_nn : 0 ≤ Real.pi / 2 - w := by linarith [Real.pi_gt_d2]
      have hd_ub : Real.pi / 2 - w ≤ 85 / 1000 := by linarith [Real.pi_lt_d2]
      have hsq : (Real.pi / 2 - w) ^ 2 ≤ (85 / 1000) ^ 2 := by nlinarith
      have hnum : (99 / 100 : ℝ) ≤ 1 - (85 / 1000) ^ 2 / 2 := by norm_num
      linarith
    have hsin_eq : Real.sin (-299 / 200 - θ 1 (31 / 32)) = -Real.sin w := by
      rw [show -299 / 200 - θ 1 (31 / 32) = -w by dsimp only [w]; ring, Real.sin_neg]
    rw [hsin_eq] at hge
    nlinarith
  exact ⟨hM0_ub, hM0_lb, hm0_ub⟩

private lemma ce32_vel1_five_halves_lb {G : Digraph (Fin 2)} {Ω : Fin 2 → ℝ} {κ : ℝ}
    {τMat : Fin 2 → Fin 2 → ℝ} {θ₀ θ : Fin 2 → ℝ → ℝ}
    (hG_eq : G = ⟨fun i j => i ≠ j⟩) (hΩ_eq : Ω = fun _ => 0)
    (hκ_eq : κ = (10 : ℝ)⁻¹ ^ 8)
    (hτMat_eq : τMat = fun i j => if i = j then 0 else 1)
    (hmax : maxDelay τMat = 1) (hτ_nn : IsNonnegDelayMatrix τMat)
    (hθ₀_0 : θ₀ 0 = fun s => 1 / 200 - (3 / 2) * smoothBump (-1 / 16) 0 s)
    (hθ₀_1 : θ₀ 1 = fun s => -smoothBump (-1) (-1 / 2) s)
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    (hθ0_le_half : ∀ t ∈ Set.Icc (0 : ℝ) (3 / 2), θ 0 t ≤ 1 / 200)
    (hθ1_lb_all : ∀ t ∈ Set.Icc (0 : ℝ) (5 / 2), -(1 / 20) * κ ≤ θ 1 t) :
    κ * Real.sin (1 / 200) - (872 / 3000) * κ ^ 2 ≤ kuramotoVel θ 1 (5 / 2) := by
  have hκ_pos : 0 < κ := by rw [hκ_eq]; positivity
  obtain ⟨hθ_cont, hθ0_zero, hθ1_zero, hdrift0, hdrift1⟩ :=
    ce32_trajectory_basics hΩ_eq hκ_eq hmax hτ_nn hθ₀_0 hθ₀_1 hsol
  have hθ0_le_all : ∀ s ∈ Set.Icc (-1 : ℝ) (3 / 2), θ 0 s ≤ 1 / 200 := by
    intro s ⟨hs_lo, hs_hi⟩
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [hsol.eqOn 0 ⟨by rw [hmax]; linarith, hs0⟩, hθ₀_0]; dsimp only
      linarith [smoothBump_nonneg (-1 / 16) 0 s]
    · exact hθ0_le_half s ⟨hs0.le, hs_hi⟩
  have hθ0_half_lb : 1 / 200 - (4 / 15 + 3 / 1000) * κ ≤ θ 0 (1 / 2) := by
    let G0 : ℝ → ℝ :=
      fun s => θ 0 s + κ * smoothBumpPrim (-1) (-1 / 2) (s - 1) + (6 / 1000) * κ * s
    have hsub_cont : ContinuousOn (fun s : ℝ => s - 1) (Set.Icc 0 (1 / 2)) :=
      continuousOn_id.sub continuousOn_const
    have hG0_cont : ContinuousOn G0 (Set.Icc 0 (1 / 2)) :=
      (((hθ_cont 0).mono Icc_subset_Ici_self).add
        (continuousOn_const.mul ((continuousOn_smoothBumpPrim (by norm_num)).comp
          hsub_cont fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩))).add
        (continuousOn_const.mul continuousOn_id)
    have hG0_mono : MonotoneOn G0 (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun s => kuramotoVel θ 0 s + κ * smoothBump (-1) (-1 / 2) (s - 1) +
          (6 / 1000) * κ)
        (convex_Icc 0 (1 / 2)) hG0_cont (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Icc] at hs
        have hd0 := hasDerivAt_kuramotoVel hsol 0 hs.1
        have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 s := by
          simpa using (hasDerivAt_id s).sub_const 1
        have hdp := ((hasDerivAt_smoothBumpPrim_Ioo (by norm_num : (-1 : ℝ) < -1 / 2)
          ⟨by linarith only [hs.1], by linarith only [hs.2]⟩).comp s hsub).const_mul κ
        have hdlin : HasDerivAt (fun x : ℝ => (6 / 1000) * κ * x) ((6 / 1000) * κ * 1) s := by
          simpa using (hasDerivAt_id s).const_mul ((6 / 1000) * κ)
        exact ((hd0.fun_add hdp).fun_add hdlin).congr_deriv (by ring) |>.hasDerivWithinAt
      · rw [interior_Icc] at hs
        rw [(ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol hs.1).1]
        have hmem : s - 1 ∈ Set.Icc (-maxDelay τMat) 0 := by
          rw [hmax]; exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
        have h1_val : θ 1 (s - 1) = -smoothBump (-1) (-1 / 2) (s - 1) := by
          rw [hsol.eqOn 1 hmem, hθ₀_1]
        have h0_ub : θ 0 s ≤ 1 / 200 := hθ0_le_half s ⟨hs.1.le, by linarith only [hs.2]⟩
        have h0_nn : 0 ≤ θ 0 s := by
          have hd := (abs_le.mp (hdrift0 s hs.1.le)).1
          have hk : κ * s < 1 / 200 := by rw [hκ_eq]; linarith only [hs.2]
          linarith only [hd, hk]
        let bval := smoothBump (-1) (-1 / 2) (s - 1)
        have hneg_arg : -bval - θ 0 s ≤ 0 := by
          dsimp only [bval]; linarith only [smoothBump_nonneg (-1) (-1 / 2) (s - 1), h0_nn]
        have hsin_ge : -bval - 6 / 1000 ≤ Real.sin (θ 1 (s - 1) - θ 0 s) := by
          rw [h1_val]
          change -bval - 6 / 1000 ≤ Real.sin (-bval - θ 0 s)
          linarith only [Real.le_sin hneg_arg, h0_ub]
        dsimp only [bval] at hsin_ge
        nlinarith only [hκ_pos, hsin_ge]
    have hle := hG0_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hp0 : smoothBumpPrim (-1) (-1 / 2) (0 - 1) = 0 := by
      rw [smoothBumpPrim, ite_eq_left (by norm_num)]
    have hp1 : smoothBumpPrim (-1) (-1 / 2) (1 / 2 - 1) ≤ 4 / 15 := by
      have h := smoothBumpPrim_le (by norm_num : (-1 : ℝ) < -1 / 2) (1 / 2 - 1); linarith
    dsimp only [G0] at hle; rw [hθ0_zero, hp0] at hle
    nlinarith
  have hθ0_32_lb : 1 / 200 - (4 / 15 + 9 / 1000) * κ ≤ θ 0 (3 / 2) := by
    have hdiff : (-(6 / 1000) * κ) * (3 / 2 - 1 / 2) ≤ θ 0 (3 / 2) - θ 0 (1 / 2) := by
      refine diff_ge_of_hasDerivAt_ge (by norm_num)
        ((hθ_cont 0).mono fun x hx => by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith)
        (fun s hs => hasDerivAt_kuramotoVel hsol 0 (by linarith [hs.1])) (fun s hs => ?_)
      rw [(ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol (by linarith [hs.1])).1]
      have h1_ge : -(1 / 20) * κ ≤ θ 1 (s - 1) := by
        rcases le_or_gt (s - 1) 0 with hle | hgt
        · rw [hsol.eqOn 1 ⟨by rw [hmax]; linarith [hs.1], hle⟩, hθ₀_1]; dsimp only
          rw [smoothBump_eq_zero_of_ge (by linarith [hs.1])]; norm_num; positivity
        · exact hθ1_lb_all (s - 1) ⟨hgt.le, by linarith [hs.2]⟩
      have h0_le : θ 0 s ≤ 1 / 200 := hθ0_le_half s ⟨by linarith [hs.1], hs.2.le⟩
      have harg_ge : -(6 / 1000) ≤ θ 1 (s - 1) - θ 0 s := by rw [hκ_eq] at h1_ge; linarith
      rcases le_or_gt (θ 1 (s - 1) - θ 0 s) 0 with hneg | hpos
      · have hsin_ge := Real.le_sin hneg; nlinarith
      · have h1_ub : θ 1 (s - 1) ≤ κ := by
          rcases le_or_gt (s - 1) 0 with hle | hgt
          · rw [hsol.eqOn 1 ⟨by rw [hmax]; linarith [hs.1], hle⟩, hθ₀_1]; dsimp only
            linarith [smoothBump_nonneg (-1) (-1 / 2) (s - 1)]
          · have hd := (abs_le.mp (hdrift1 (s - 1) hgt.le)).2; nlinarith [hs.2]
        have hs_nn : 0 ≤ s := by linarith [hs.1]
        have h0_lb : 0 ≤ θ 0 s := by
          have hd := (abs_le.mp (hdrift0 s hs_nn)).1; rw [hκ_eq] at hd; linarith [hs.2]
        have harg_pi : θ 1 (s - 1) - θ 0 s ≤ Real.pi := by
          rw [hκ_eq] at h1_ub; linarith [Real.pi_gt_three]
        have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hpos.le harg_pi
        nlinarith
    linarith
  have hθ1_25_ub : θ 1 (5 / 2) ≤ (15 / 1000) * κ := by
    have hdiff : θ 1 (5 / 2) - θ 1 0 ≤ ((6 / 1000) * κ) * (5 / 2 - 0) := by
      refine diff_le_of_hasDerivAt_le (by norm_num)
        ((hθ_cont 1).mono fun x hx => by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith)
        (fun s hs => hasDerivAt_kuramotoVel hsol 1 hs.1) (fun s hs => ?_)
      rw [(ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol hs.1).2]
      have h0_le : θ 0 (s - 1) ≤ 1 / 200 :=
        hθ0_le_all (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h1_ge : -(1 / 20) * κ ≤ θ 1 s := hθ1_lb_all s ⟨hs.1.le, hs.2.le⟩
      have harg_le : θ 0 (s - 1) - θ 1 s ≤ 6 / 1000 := by rw [hκ_eq] at h1_ge; linarith
      rcases le_or_gt 0 (θ 0 (s - 1) - θ 1 s) with hnn | hneg
      · have hsin_le := Real.sin_le hnn; nlinarith
      · have h0_lb : -2 ≤ θ 0 (s - 1) := by
          rcases le_or_gt (s - 1) 0 with hs0 | hs0
          · rw [hsol.eqOn 0 ⟨by rw [hmax]; linarith [hs.1], hs0⟩, hθ₀_0]; dsimp only
            linarith [smoothBump_le_one (-1 / 16) 0 (s - 1)]
          · have hd := (abs_le.mp (hdrift0 (s - 1) hs0.le)).1; rw [hκ_eq] at hd; linarith [hs.2]
        have h1_ub : θ 1 s ≤ 3 * κ := by
          have hd := (abs_le.mp (hdrift1 s hs.1.le)).2; nlinarith [hs.2]
        have hsin_np : Real.sin (θ 0 (s - 1) - θ 1 s) ≤ 0 := by
          rw [show θ 0 (s - 1) - θ 1 s = -(θ 1 s - θ 0 (s - 1)) by ring, Real.sin_neg]
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ 1 s - θ 0 (s - 1))
            (by linarith) (by rw [hκ_eq] at h1_ub; linarith [Real.pi_gt_three])
          linarith
        nlinarith
    rw [hθ1_zero] at hdiff; linarith
  rw [(ce32_vel_eq hG_eq hΩ_eq hτMat_eq hsol (by norm_num)).2,
    show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
  let u : ℝ := θ 0 (3 / 2) - θ 1 (5 / 2)
  have hu_lb : 1 / 200 - (872 / 3000) * κ ≤ u := by dsimp only [u]; linarith
  have hsin_lb : Real.sin (1 / 200) - (872 / 3000) * κ ≤ Real.sin u := by
    rcases le_or_gt u (1 / 200) with hle | hgt
    · have hlip := (abs_le.mp (Real.abs_sin_sub_sin_le (1 / 200) u)).2
      rw [abs_of_nonneg (by linarith)] at hlip; linarith
    · have hu_pi2 : u ≤ Real.pi / 2 := by
        have h0_ub := hθ0_le_half (3 / 2) ⟨by norm_num, le_rfl⟩
        have h1_lb := hθ1_lb_all (5 / 2) ⟨by norm_num, le_rfl⟩
        dsimp only [u]; rw [hκ_eq] at h1_lb; linarith [Real.pi_gt_three]
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_gt_three]) hu_pi2 hgt.le
      linarith
  change κ * Real.sin (1 / 200) - (872 / 3000) * κ ^ 2 ≤ κ * Real.sin u
  nlinarith

private lemma ce32_final_contradiction {κ dInf M₀ m₀ Γ w1 : ℝ}
    (hκ_eq : κ = (10 : ℝ)⁻¹ ^ 8) (hdInf_eq : dInf = 1 / 200 - κ / 20)
    (hM0_ub : M₀ ≤ κ * Real.sin (1 / 200) + (1 / 20) * κ ^ 2)
    (hM0_lb : (4 / 1000) * κ ≤ M₀) (hm0_ub : m₀ ≤ -(99 / 100) * κ)
    (hw1_lb : κ * Real.sin (1 / 200) - (872 / 3000) * κ ^ 2 ≤ w1)
    (hΓ_eq :
      Γ = Real.cos (κ + dInf) * Real.exp (-2 * κ) *
        (1 - Real.exp (-κ * min 1 ((M₀ - m₀) / (4 * κ * κ)))))
    (hw1_ub : w1 ≤ M₀ - (Γ / 2) * (M₀ - m₀)) : False := by
  have hκ_pos : 0 < κ := by rw [hκ_eq]; positivity
  have hdiff_M0_m0 : (994 / 1000) * κ ≤ M₀ - m₀ := by linarith
  have hmin_eq : min 1 ((M₀ - m₀) / (4 * κ * κ)) = 1 := by
    rw [min_eq_left_iff, le_div_iff₀ (by positivity)]
    have h4k : 4 * κ ≤ 994 / 1000 := by rw [hκ_eq]; norm_num
    have h4k2 : 4 * κ * κ ≤ (994 / 1000) * κ := by nlinarith
    linarith
  have hcos_lb : 999 / 1000 ≤ Real.cos (κ + dInf) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := κ + dInf)
    have hnum : (999 / 1000 : ℝ) ≤ 1 - (κ + dInf) ^ 2 / 2 := by rw [hdInf_eq, hκ_eq]; norm_num
    linarith
  have hexp_lb : 999 / 1000 ≤ Real.exp (-2 * κ) := by
    have h1 := Real.add_one_le_exp (-2 * κ)
    have hnum : (999 / 1000 : ℝ) ≤ -2 * κ + 1 := by rw [hκ_eq]; norm_num
    linarith
  have h1mexp_lb : (999 / 1000) * κ ≤ 1 - Real.exp (-κ) := by
    have h1 := one_sub_exp_neg_ge_quad hκ_pos.le
    have hnum : (999 / 1000) * κ ≤ κ - κ ^ 2 / 2 := by
      have hk2 : κ / 2 ≤ 1 / 1000 := by rw [hκ_eq]; norm_num
      nlinarith
    linarith
  have hΓ_lb : (99 / 100) * κ ≤ Γ := by
    rw [hΓ_eq, hmin_eq, mul_one]
    have hp1 : (999 / 1000 : ℝ) * (999 / 1000) ≤ Real.cos (κ + dInf) * Real.exp (-2 * κ) :=
      mul_le_mul hcos_lb hexp_lb (by norm_num) (by linarith)
    have hp2 : ((999 / 1000 : ℝ) * (999 / 1000)) * ((999 / 1000) * κ) ≤
        (Real.cos (κ + dInf) * Real.exp (-2 * κ)) * (1 - Real.exp (-κ)) :=
      mul_le_mul hp1 h1mexp_lb (by positivity) (by positivity)
    have hnum : (99 / 100 : ℝ) ≤ (999 / 1000) * (999 / 1000) * (999 / 1000) := by norm_num
    nlinarith
  have hdrop_lb : (9 / 20) * κ ^ 2 ≤ (Γ / 2) * (M₀ - m₀) := by
    have hp : ((99 / 100) * κ / 2) * ((994 / 1000) * κ) ≤ (Γ / 2) * (M₀ - m₀) :=
      mul_le_mul (by linarith) hdiff_M0_m0 (by positivity) (by linarith)
    nlinarith
  have hgap_ub : M₀ - w1 ≤ (1022 / 3000) * κ ^ 2 := by linarith
  have hstrict : (1022 / 3000 : ℝ) * κ ^ 2 < (9 / 20) * κ ^ 2 := by
    have hsq : 0 < κ ^ 2 := sq_pos_of_pos hκ_pos; linarith
  linarith

private lemma ce32_witness_initialData {τMat : Fin 2 → Fin 2 → ℝ}
    {θ₀ : Fin 2 → ℝ → ℝ} (hmax : maxDelay τMat = 1)
    (hθ₀_0 : θ₀ 0 = fun s => 1 / 200 - (3 / 2) * smoothBump (-1 / 16) 0 s)
    (hθ₀_1 : θ₀ 1 = fun s => -smoothBump (-1) (-1 / 2) s) :
    IsKuramotoInitialData (maxDelay τMat) θ₀ ∧
      initPhaseDiam θ₀ (maxDelay τMat) ≤ 3 / 2 + 1 / 200 := by
  have hd0 : ∀ s, HasDerivAt (θ₀ 0) (-(3 / 2) * smoothBumpDeriv (-1 / 16) 0 s) s := fun s => by
    rw [hθ₀_0]
    have hb := (hasDerivAt_smoothBump (by norm_num : (-1 / 16 : ℝ) < 0) s).const_mul (3 / 2)
    exact ((hasDerivAt_const s (1 / 200 : ℝ)).fun_sub hb).congr_deriv (by
      dsimp only [smoothBumpDeriv]; ring)
  have hd1 : ∀ s, HasDerivAt (θ₀ 1) (-smoothBumpDeriv (-1) (-1 / 2) s) s := fun s => by
    rw [hθ₀_1]; exact (hasDerivAt_smoothBump (by norm_num : (-1 : ℝ) < -1 / 2) s).neg
  refine ⟨?_, ?_⟩
  · rw [isKuramotoInitialData_iff, hmax]
    refine ⟨ce32_fin2_cases _ (fun s _ => (hd0 s).continuousAt.continuousWithinAt)
        (fun s _ => (hd1 s).continuousAt.continuousWithinAt),
      ce32_fin2_cases _ (fun s _ => (hd0 s).differentiableAt.differentiableWithinAt)
        (fun s _ => (hd1 s).differentiableAt.differentiableWithinAt),
      ce32_fin2_cases _ ?_ ?_, ce32_fin2_cases _ ?_ ?_⟩
    · refine ⟨(3 / 2) * (8 / (0 - (-1 / 16))), fun y ⟨s, hs⟩ => ?_⟩
      dsimp only at hs ⊢
      rw [← hs, (hd0 s.1).deriv, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      exact mul_le_mul_of_nonneg_left (abs_smoothBumpDeriv_le (by norm_num) s.1) (by norm_num)
    · refine ⟨8 / (-1 / 2 - (-1)), fun y ⟨s, hs⟩ => ?_⟩
      dsimp only at hs ⊢
      rw [← hs, (hd1 s.1).deriv, abs_neg]
      exact abs_smoothBumpDeriv_le (by norm_num) s.1
    · refine ⟨0, ?_⟩
      rw [show deriv (θ₀ 0) = fun s => -(3 / 2) * smoothBumpDeriv (-1 / 16) 0 s from
        funext fun s => (hd0 s).deriv]
      have ht0 := (tendsto_smoothBumpDeriv_zero (by norm_num : (-1 / 16 : ℝ) < 0)
        (Or.inr rfl)).const_mul (-(3 / 2))
      rw [mul_zero] at ht0
      exact ht0.mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
    · refine ⟨0, ?_⟩
      rw [show deriv (θ₀ 1) = fun s => -smoothBumpDeriv (-1) (-1 / 2) s from
        funext fun s => (hd1 s).deriv]
      have hev : (fun s => -smoothBumpDeriv (-1) (-1 / 2) s) =ᶠ[𝓝 0] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)) fun s hs => by
          dsimp only [Set.mem_Ioi, smoothBumpDeriv] at hs ⊢
          rw [ite_eq_right fun ⟨_, h2⟩ => not_lt.mpr hs.le h2, neg_zero]
      exact (tendsto_const_nhds.congr' hev.symm).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
  · rw [initPhaseDiam_def]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    refine Finset.sup'_le _ _ fun q _ => csSup_le
      (Set.Nonempty.image _ ⟨(0, 0), ⟨by rw [hmax]; norm_num, le_rfl⟩,
        ⟨by rw [hmax]; norm_num, le_rfl⟩⟩) ?_
    rintro _ ⟨⟨s, t⟩, -, rfl⟩
    have hb0 : ∀ u, 1 / 200 - 3 / 2 ≤ θ₀ 0 u ∧ θ₀ 0 u ≤ 1 / 200 := fun u => by
      rw [hθ₀_0]; dsimp only
      exact ⟨by linarith [smoothBump_le_one (-1 / 16) 0 u],
        by linarith [smoothBump_nonneg (-1 / 16) 0 u]⟩
    have hb1 : ∀ u, -1 ≤ θ₀ 1 u ∧ θ₀ 1 u ≤ 0 := fun u => by
      rw [hθ₀_1]; dsimp only
      exact ⟨by linarith [smoothBump_le_one (-1) (-1 / 2) u],
        by linarith [smoothBump_nonneg (-1) (-1 / 2) u]⟩
    rcases q with ⟨i, j⟩
    dsimp only
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
      · rw [abs_le]
        constructor <;> linarith [(hb0 s).1, (hb0 s).2, (hb0 t).1, (hb0 t).2,
          (hb1 s).1, (hb1 s).2, (hb1 t).1, (hb1 t).2]

end WitnessTrajectory

/-! ### Main Counterexample Theorem for `τ < t_* ≤ 2 τ` -/

/-- Explicit 2-oscillator counterexample on a strongly connected digraph showing that the
single-block velocity contraction bound on
`[tStar + (2 * G.diam - 1) * maxDelay τMat, tStar + 2 * G.diam * maxDelay τMat]` fails under
`maxDelay τMat < tStar` and `∀ t ≥ tStar, phaseDiam θ t ≤ dInf` when neither
`2 * maxDelay τMat < tStar` nor the initial-history derivative bound
`|deriv (θ₀ k) s| ≤ velBound Ω κ` on `(-maxDelay τMat, 0)` holds, even though
`IsKuramotoDelayMatrix`, `IsKuramotoInitialData`, `IsKuramotoSolution`, and all phase-confinement
and coupling-strength parameter inequalities hold. -/
theorem exists_counterexample_lemma32_of_lt_two_tau :
    ∃ (G : Digraph (Fin 2)) (Ω : Fin 2 → ℝ) (κ : ℝ) (τMat : Fin 2 → Fin 2 → ℝ)
      (θ₀ θ : Fin 2 → ℝ → ℝ) (tStar ζ ξ dInf η : ℝ),
      G.IsStronglyConnected ∧
        IsKuramotoDelayMatrix G τMat ∧
        0 < κ ∧
        IsKuramotoInitialData (maxDelay τMat) θ₀ ∧
        IsKuramotoSolution G Ω κ τMat θ₀ θ ∧
        initPhaseDiam θ₀ (maxDelay τMat) < ζ ∧
        ζ < ξ ∧
        ξ < Real.pi ∧
        0 < dInf ∧
        dInf < min (Real.pi / 2) (phaseDiam θ 0) ∧
        max (1 / Real.sin ξ)
          (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η ∧
        Real.tan (velBound Ω κ * maxDelay τMat) <
          (1 - 2 / η) * dInf /
            ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
              ((2 - 1 : ℕ) : ℝ) * kuramotoC 2 η ξ) ∧
        dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2 ∧
        (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
          ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
            ((2 - 1 : ℕ) : ℝ) * kuramotoC 2 η ξ /
            (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
          (1 / ((1 - 2 / η) * dInf)) < κ ∧
        maxDelay τMat < tStar ∧
        (∀ t ≥ tStar, phaseDiam θ t ≤ dInf) ∧
        ¬ (∀ i : Fin 2,
          ∀ t ∈ Set.Icc (tStar + (2 * (G.diam : ℝ) - 1) * maxDelay τMat)
              (tStar + 2 * (G.diam : ℝ) * maxDelay τMat),
            let τ := maxDelay τMat
            let M₀ := windowMaxVel θ (tauOut G τMat) tStar
            let m₀ := windowMinVel θ (tauOut G τMat) tStar
            let σ := min (tauMin G τMat) ((M₀ - m₀) / (4 * κ * velBound Ω κ))
            let Γ :=
              (xiStar Ω κ τMat dInf / ((2 - 1 : ℕ) : ℝ)) ^ G.diam *
                Real.exp (-2 * κ * (G.diam : ℝ) * τ) *
                (1 - Real.exp (-κ * τ / ((2 - 1 : ℕ) : ℝ))) ^ (G.diam - 1) *
                (1 - Real.exp (-κ * σ / ((2 - 1 : ℕ) : ℝ)))
            m₀ + (Γ / 2) * (M₀ - m₀) ≤ kuramotoVel θ i t ∧
              kuramotoVel θ i t ≤ M₀ - (Γ / 2) * (M₀ - m₀)) := by
  let G : Digraph (Fin 2) := ⟨fun i j => i ≠ j⟩
  let Ω : Fin 2 → ℝ := fun _ => 0
  let κ : ℝ := (10 : ℝ)⁻¹ ^ 8
  let τMat : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
  let θ₀ : Fin 2 → ℝ → ℝ := fun i s =>
    if i = 0 then 1 / 200 - (3 / 2) * smoothBump (-1 / 16) 0 s
    else -smoothBump (-1) (-1 / 2) s
  let tStar : ℝ := 3 / 2
  let ζ : ℝ := 2
  let ξ : ℝ := 5 / 2
  let dInf : ℝ := 1 / 200 - κ / 20
  let η : ℝ := 15
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hG_all : IsAllToAll G := fun i j hij => hij
  have hG_sc : G.IsStronglyConnected := hG_all.isStronglyConnected
  have hdepth : G.diam = 1 := hG_all.diam_eq_one (by decide)
  have hτ_nn : IsNonnegDelayMatrix τMat := by
    rw [isNonnegDelayMatrix_iff]
    refine ⟨fun i => by simp [τMat], fun i j => ?_⟩
    dsimp only [τMat]; split_ifs <;> norm_num
  have hτ_kur : IsKuramotoDelayMatrix G τMat := by
    rw [isKuramotoDelayMatrix_iff]
    exact ⟨hτ_nn, fun i j hadj => by have hij : i ≠ j := hadj; simp [τMat, hij]⟩
  have hmax : maxDelay τMat = 1 := by
    apply le_antisymm
    · refine maxDelay_le zero_le_one fun i j => ?_; dsimp only [τMat]; split_ifs <;> norm_num
    · simpa [τMat] using le_maxDelay τMat 0 1
  have htauOut : ∀ i : Fin 2, tauOut G τMat i = 1 :=
    ce32_fin2_cases _
      (le_antisymm (by rw [← hmax]; exact tauOut_le_maxDelay G hτ_nn 0)
        (by simpa [τMat] using le_tauOut_of_adj G τMat (i := 0) (j := 1) (by decide) (by decide)))
      (le_antisymm (by rw [← hmax]; exact tauOut_le_maxDelay G hτ_nn 1)
        (by simpa [τMat] using le_tauOut_of_adj G τMat (i := 1) (j := 0) (by decide) (by decide)))
  have htauMin : tauMin G τMat = 1 := by rw [tauMin_def]; simp [htauOut]
  have hθ₀_0 : θ₀ 0 = fun s => 1 / 200 - (3 / 2) * smoothBump (-1 / 16) 0 s :=
    funext fun s => by simp [θ₀]
  have hθ₀_1 : θ₀ 1 = fun s => -smoothBump (-1) (-1 / 2) s := funext fun s => by simp [θ₀]
  obtain ⟨hinit, hD0_ub⟩ := ce32_witness_initialData hmax hθ₀_0 hθ₀_1
  obtain ⟨θ, hsol, _⟩ :=
    existsUnique_kuramotoSolution (by decide : 2 ≤ 2) G Ω κ hτ_nn hinit.1
  have hp0 : phaseDiam θ 0 = 1 / 200 := by
    rw [ce32_phaseDiam_two, hsol.eqOn 0 ⟨by rw [hmax]; norm_num, le_rfl⟩,
      hsol.eqOn 1 ⟨by rw [hmax]; norm_num, le_rfl⟩, hθ₀_0, hθ₀_1]
    dsimp only; rw [smoothBump_eq_zero_of_ge le_rfl, smoothBump_eq_zero_of_ge (by norm_num)]
    norm_num
  have hRω : velBound Ω κ = κ := by simp [velBound_def, Ω]
  have hDΩ : natFreqDiam Ω = 0 := by simp [natFreqDiam_def, vecDiam_def, Ω]
  have hc2 : 0 < kuramotoC 2 η ξ ∧ kuramotoC 2 η ξ ≤ 305 := by
    have huc : upperCoeff 2 η 0 = 60 := by
      rw [upperCoeff_of_lt (by omega), upperCoeff_of_le (by omega)]; norm_num [η]
    rw [kuramotoC_def, huc]; dsimp only [ξ]
    have hsin_xi := ce32_sin_five_halves
    have hden_pos : (0 : ℝ) < Real.sin (5 / 2) := by linarith only [hsin_xi]
    refine ⟨div_pos (by norm_num) hden_pos, ?_⟩
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (60 + 1) * (5 / 2))
      (by norm_num) hsin_xi
    linarith only [hdiv]
  obtain ⟨hη_cond, htan_cond, hdelay_cond, hκ_cond⟩ :=
    ce32_lemma23_numeric_bounds (κ := κ) (dInf := dInf)
      (D0 := initPhaseDiam θ₀ (maxDelay τMat)) (C2 := kuramotoC 2 η ξ)
      rfl rfl hD0_ub hc2.1 hc2.2
  obtain ⟨hθ0_le_half, -, hθ1_lb_all, hd_32⟩ :=
    ce32_phase_bounds rfl rfl rfl rfl rfl hmax hτ_nn hθ₀_0 hθ₀_1 hsol
  have hphase_Ici := ce32_phase_barrier rfl rfl rfl rfl rfl hmax hτ_nn hsol hd_32
  obtain ⟨hM0_ub, hM0_lb, hm0_ub⟩ :=
    ce32_window_vel_bounds rfl rfl rfl rfl hmax hτ_nn htauOut hθ₀_0 hθ₀_1 hsol
      hθ0_le_half hθ1_lb_all
  have hvel1_25_lb :=
    ce32_vel1_five_halves_lb rfl rfl rfl rfl hmax hτ_nn hθ₀_0 hθ₀_1 hsol
      hθ0_le_half hθ1_lb_all
  refine ⟨G, Ω, κ, τMat, θ₀, θ, tStar, ζ, ξ, dInf, η,
    hG_sc, hτ_kur, hκ_pos, hinit, hsol,
    hD0_ub.trans_lt (by norm_num [ζ]), by norm_num [ζ, ξ],
    by have hpi := Real.pi_gt_three; dsimp only [ξ]; linarith only [hpi],
    by dsimp only [dInf, κ]; norm_num, ?_, ?_, ?_, ?_, ?_,
    by rw [hmax]; norm_num [tStar], hphase_Ici, ?_⟩
  · rw [hp0]
    have hpi := Real.pi_gt_three
    have hd0 : dInf < 1 / 200 := by dsimp only [dInf, κ]; norm_num
    exact lt_min (by linarith only [hd0, hpi]) hd0
  · simpa only [ξ, ζ, η, hRω, hmax] using hη_cond
  · simpa only [ξ, ζ, η, hRω, hmax] using htan_cond
  · simpa only [hRω, hmax] using hdelay_cond
  · simpa only [ξ, ζ, η, hRω, hmax, hDΩ] using hκ_cond
  · intro hcontr
    have hmem_25 : (5 / 2 : ℝ) ∈
        Set.Icc (tStar + (2 * (G.diam : ℝ) - 1) * maxDelay τMat)
          (tStar + 2 * (G.diam : ℝ) * maxDelay τMat) := by
      rw [hdepth, hmax]; norm_num [tStar]
    have h52 := (hcontr 1 (5 / 2) hmem_25).2
    let M₀ := windowMaxVel θ (tauOut G τMat) tStar
    let m₀ := windowMinVel θ (tauOut G τMat) tStar
    let σ := min (tauMin G τMat) ((M₀ - m₀) / (4 * κ * velBound Ω κ))
    let Γ :=
      (xiStar Ω κ τMat dInf / ((2 - 1 : ℕ) : ℝ)) ^ G.diam *
        Real.exp (-2 * κ * (G.diam : ℝ) * maxDelay τMat) *
        (1 - Real.exp (-κ * maxDelay τMat / ((2 - 1 : ℕ) : ℝ))) ^ (G.diam - 1) *
        (1 - Real.exp (-κ * σ / ((2 - 1 : ℕ) : ℝ)))
    change kuramotoVel θ 1 (5 / 2) ≤ M₀ - (Γ / 2) * (M₀ - m₀) at h52
    have hΓ_eq : Γ = Real.cos (κ + dInf) * Real.exp (-2 * κ) *
        (1 - Real.exp (-κ * min 1 ((M₀ - m₀) / (4 * κ * κ)))) := by
      dsimp only [Γ, σ]
      rw [xiStar_def, hdepth, hmax, htauMin, hRω, show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num]
      simp [div_one, mul_one]
    exact ce32_final_contradiction rfl rfl hM0_ub hM0_lb hm0_ub hvel1_25_lb hΓ_eq h52

end Papers.arxiv_2406_01703
