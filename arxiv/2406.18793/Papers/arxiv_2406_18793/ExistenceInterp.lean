module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.ExistenceEstimates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-Linear Temporal Interpolation and Grid Hölder Estimates (`arXiv:2406.18793`)

Piecewise-linear temporal interpolation `linInterp` on uniform grids `0..N` in `[0, S]`, spatial
and temporal `C^{0,1/2}` Hölder bounds for `rotheU`, `∂_x rotheU`, `∂_x² rotheU`, and `rotheD`,
and the integral consistency estimate comparing `linInterp` with `∫ linInterp D`, verified under
standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral

section InterpHelpers

/-- Piecewise-linear temporal interpolant of a discrete sequence `f : ℕ → ℝ → ℂ` on `[0, S]`. -/
noncomputable def linInterp (S : ℝ) (N : ℕ) (f : ℕ → ℝ → ℂ) (x s : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), ((max (0 : ℝ) (1 - |s / (S / N) - k|) : ℝ) : ℂ) * f k x

theorem linInterp_def (S : ℝ) (N : ℕ) (f : ℕ → ℝ → ℂ) (x s : ℝ) :
    linInterp S N f x s =
      ∑ k ∈ Finset.range (N + 1),
        ((max (0 : ℝ) (1 - |s / (S / N) - k|) : ℝ) : ℂ) * f k x := by
  rfl

@[simp, grind =] theorem linInterp_apply (S : ℝ) (N : ℕ) (f : ℕ → ℝ → ℂ) (x s : ℝ) :
    linInterp S N f x s =
      ∑ k ∈ Finset.range (N + 1),
        ((max (0 : ℝ) (1 - |s / (S / N) - k|) : ℝ) : ℂ) * f k x := by
  rfl

private lemma continuousOn_finset_sum_prod {ι : Type*} {A : Set (ℝ × ℝ)} (s : Finset ι)
    (f : ι → ℝ × ℝ → ℂ) (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun p ↦ ∑ i ∈ s, f i p) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℂ)) A)
  | @insert a s has ih =>
    have heq : (fun p ↦ ∑ i ∈ insert a s, f i p) = fun p ↦ f a p + ∑ i ∈ s, f i p :=
      funext fun p ↦ Finset.sum_insert has
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem continuousOn_linInterp (S : ℝ) (N : ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ k ≤ N, ContinuousOn (f k) (Icc 0 1)) :
    ContinuousOn (Function.uncurry (linInterp S N f)) (Icc 0 1 ×ˢ Icc 0 S) := by
  simp only [Function.uncurry_def, linInterp_apply]
  refine continuousOn_finset_sum_prod _ _ fun k hk ↦ ?_
  have hw : ContinuousOn (fun p : ℝ × ℝ ↦ ((max (0 : ℝ) (1 - |p.2 / (S / N) - k|) : ℝ) : ℂ))
      (Icc 0 1 ×ˢ Icc 0 S) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((continuous_const.max (continuous_const.sub
        ((continuous_snd.div_const (S / N)).sub continuous_const).abs)).continuousOn)
  have hf' : ContinuousOn (fun p : ℝ × ℝ ↦ f k p.1) (Icc 0 1 ×ˢ Icc 0 S) :=
    (hf k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).comp continuousOn_fst fun _ hp ↦ hp.1
  exact hw.mul hf'

private noncomputable def gridIdx (S : ℝ) (N : ℕ) (s : ℝ) : ℕ :=
  min (Nat.floor (s / (S / N))) (N - 1)

private lemma gridIdx_mono {S : ℝ} (hS : 0 < S) {N : ℕ} (hN : 0 < N) {s₁ s₂ : ℝ}
    (h12 : s₁ ≤ s₂) : gridIdx S N s₁ ≤ gridIdx S N s₂ :=
  min_le_min (Nat.floor_mono (div_le_div_of_nonneg_right h12 (div_pos hS (Nat.cast_pos.2 hN)).le))
    le_rfl

private lemma gridIdx_mem {S : ℝ} (hS : 0 < S) {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs : s ∈ Icc 0 S) :
    let τ := S / N; let j := gridIdx S N s
    j < N ∧ s ∈ Icc ((j : ℝ) * τ) (((j + 1 : ℕ) : ℝ) * τ) := by
  intro τ j
  have hτ : 0 < τ := div_pos hS (Nat.cast_pos.2 hN)
  have hjN : j < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN Nat.one_pos)
  refine ⟨hjN, ?_⟩
  rcases le_or_gt (Nat.floor (s / τ)) (N - 1) with hfl | hfl
  · have hj_eq : j = Nat.floor (s / τ) := min_eq_left hfl
    have hlo : (j : ℝ) ≤ s / τ := hj_eq ▸ Nat.floor_le (div_nonneg hs.1 hτ.le)
    have hhi : s / τ < (j : ℝ) + 1 := hj_eq ▸ Nat.lt_floor_add_one (s / τ)
    refine ⟨(le_div_iff₀ hτ).1 hlo, ?_⟩
    push_cast; exact (div_le_iff₀ hτ).1 hhi.le
  · have hj_eq : j = N - 1 := min_eq_right hfl.le
    have hs_div : s / τ ≤ N := (div_le_iff₀ hτ).2
      (hs.2.trans_eq (mul_div_cancel₀ S (Nat.cast_ne_zero.2 hN.ne')).symm)
    have hflN : Nat.floor (s / τ) ≤ N := Nat.floor_le_of_le hs_div
    have hfl_eq : Nat.floor (s / τ) = N := by omega
    have hgeN : (N : ℝ) ≤ s / τ := hfl_eq ▸ Nat.floor_le (div_nonneg hs.1 hτ.le)
    have hS_eq : s = (N : ℝ) * τ := by
      have hs1 : (N : ℝ) * τ ≤ s := (le_div_iff₀ hτ).1 hgeN
      have hs2 : s ≤ (N : ℝ) * τ :=
        hs.2.trans_eq (mul_div_cancel₀ S (Nat.cast_ne_zero.2 hN.ne')).symm
      linarith
    rw [hj_eq, hS_eq, show (N - 1 + 1 : ℕ) = N by omega]
    exact ⟨mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le N 1)) hτ.le, le_rfl⟩

theorem exists_grid_interval_mem {S : ℝ} (hS : 0 < S) {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs : s ∈ Icc 0 S) :
    ∃ j < N, s ∈ Icc ((j : ℝ) * (S / N)) (((j + 1 : ℕ) : ℝ) * (S / N)) :=
  ⟨gridIdx S N s, gridIdx_mem hS hN hs⟩

theorem linInterp_interval {S : ℝ} (hS : 0 < S) {N j : ℕ} (hN : 0 < N) (hj : j < N)
    (f : ℕ → ℝ → ℂ) (x : ℝ) {s : ℝ}
    (hs : s ∈ Icc ((j : ℝ) * (S / N)) (((j + 1 : ℕ) : ℝ) * (S / N))) :
    let τ := S / N; let θ := s / τ - j
    0 ≤ θ ∧ θ ≤ 1 ∧ linInterp S N f x s = ((1 - θ : ℝ) : ℂ) * f j x + (θ : ℂ) * f (j + 1) x := by
  intro τ θ
  have hτ : 0 < τ := div_pos hS (Nat.cast_pos.2 hN)
  have hlo : (j : ℝ) ≤ s / τ := (le_div_iff₀ hτ).2 hs.1
  have hhi : s / τ ≤ (j : ℝ) + 1 := by
    have hs2 : s ≤ ((j : ℝ) + 1) * τ := by simpa [Nat.cast_add, Nat.cast_one] using hs.2
    exact (div_le_iff₀ hτ).2 hs2
  have hθ0 : 0 ≤ θ := sub_nonneg.2 hlo
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  have hwj : max (0 : ℝ) (1 - |s / τ - j|) = 1 - θ := by
    rw [show s / τ - j = θ from rfl, abs_of_nonneg hθ0, max_eq_right (by linarith)]
  have hwj1 : max (0 : ℝ) (1 - |s / τ - ((j + 1 : ℕ) : ℝ)|) = θ := by
    have hsub : s / τ - ((j + 1 : ℕ) : ℝ) = -(1 - θ) := by dsimp [θ]; push_cast; ring
    rw [hsub, abs_neg, abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  have hw0 : ∀ k : ℕ, k ≠ j → k ≠ j + 1 → max (0 : ℝ) (1 - |s / τ - k|) = 0 := fun k hkj hkj1 ↦ by
    rw [max_eq_left]
    rcases lt_or_gt_of_ne hkj with hk_lt | hk_gt
    · have : (k : ℝ) + 1 ≤ s / τ := le_trans (by exact_mod_cast hk_lt) hlo
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk2 : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ k)
      have : s / τ + 1 ≤ (k : ℝ) := le_trans (by linarith) hk2
      rw [abs_of_neg (by linarith)]; linarith
  have hj_mem : j ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
  have hj1_mem : j + 1 ∈ (Finset.range (N + 1)).erase j :=
    Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
  refine ⟨hθ0, hθ1, ?_⟩
  rw [linInterp_apply, ← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hj1_mem,
    hwj, hwj1]
  have hz : ∑ k ∈ ((Finset.range (N + 1)).erase j).erase (j + 1),
      ((max (0 : ℝ) (1 - |s / τ - k|) : ℝ) : ℂ) * f k x = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hk1 := Finset.mem_erase.1 hk; have hk2 := Finset.mem_erase.1 hk1.2
    rw [hw0 k hk2.1 hk1.1, Complex.ofReal_zero, zero_mul]
  rw [hz, add_zero]

theorem linInterp_grid {S : ℝ} (hS : 0 < S) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (f : ℕ → ℝ → ℂ) (x : ℝ) : linInterp S N f x (gridTime S N k) = f k x := by
  rw [gridTime_eq_mul hS.le hN hk]
  rcases eq_or_lt_of_le hk with hk_eq | hlt
  · subst hk_eq
    have hmem : (k : ℝ) * (S / k) ∈
        Icc (((k - 1 : ℕ) : ℝ) * (S / k)) (((k - 1 + 1 : ℕ) : ℝ) * (S / k)) := by
      have hτ : 0 < S / k := div_pos hS (Nat.cast_pos.2 hN)
      rw [show k - 1 + 1 = k by omega]
      exact ⟨mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le k 1)) hτ.le, le_rfl⟩
    have hi := linInterp_interval hS hN (Nat.sub_lt hN Nat.one_pos) f x hmem
    have hθ : (k : ℝ) * (S / k) / (S / k) - ((k - 1 : ℕ) : ℝ) = 1 := by
      have hτ : S / k ≠ 0 := (div_pos hS (Nat.cast_pos.2 hN)).ne'
      rw [mul_div_cancel_right₀ _ hτ, Nat.cast_sub hN]; ring
    rw [hi.2.2, hθ]; simp [show k - 1 + 1 = k by omega]
  · have hτ : 0 < S / N := div_pos hS (Nat.cast_pos.2 hN)
    have hmem : (k : ℝ) * (S / N) ∈ Icc ((k : ℝ) * (S / N)) (((k + 1 : ℕ) : ℝ) * (S / N)) :=
      ⟨le_rfl, mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ.le⟩
    have hi := linInterp_interval hS hN hlt f x hmem
    have hθ : (k : ℝ) * (S / N) / (S / N) - (k : ℝ) = 0 := by
      rw [mul_div_cancel_right₀ _ hτ.ne', sub_self]
    rw [hi.2.2, hθ]; simp

theorem linInterp_eq_zero {S : ℝ} {N : ℕ} {f : ℕ → ℝ → ℂ} {x s : ℝ}
    (hz : ∀ k ≤ N, f k x = 0) : linInterp S N f x s = 0 := by
  rw [linInterp_apply]
  exact Finset.sum_eq_zero fun k hk ↦ by
    rw [hz k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), mul_zero]

theorem hasDerivAt_linInterp_x {S : ℝ} (N : ℕ) {f f' : ℕ → ℝ → ℂ} {x s : ℝ}
    (hd : ∀ k ≤ N, HasDerivAt (f k) (f' k x) x) :
    HasDerivAt (fun y ↦ linInterp S N f y s) (linInterp S N f' x s) x := by
  simp only [linInterp_apply]
  exact HasDerivAt.fun_sum fun k hk ↦
    (hd k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).const_mul _

theorem linInterp_norm_le {S M : ℝ} (hS : 0 < S) {N : ℕ} (hN : 0 < N)
    {f : ℕ → ℝ → ℂ} {x s : ℝ} (hs : s ∈ Icc 0 S) (hbd : ∀ k ≤ N, ‖f k x‖ ≤ M) :
    ‖linInterp S N f x s‖ ≤ M := by
  obtain ⟨hj, hmem⟩ := gridIdx_mem hS hN hs
  obtain ⟨hθ0, hθ1, heq⟩ := linInterp_interval hS hN hj f x hmem
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hθ1), abs_of_nonneg hθ0]
  have h1 := mul_le_mul_of_nonneg_left (hbd (gridIdx S N s) hj.le) (sub_nonneg.2 hθ1)
  have h2 := mul_le_mul_of_nonneg_left (hbd (gridIdx S N s + 1) (by omega)) hθ0
  linarith

theorem linInterp_sub_norm_x {S ω : ℝ} (hS : 0 < S) {N : ℕ} (hN : 0 < N)
    {f : ℕ → ℝ → ℂ} {x₁ x₂ s : ℝ} (hs : s ∈ Icc 0 S)
    (hdiff : ∀ k ≤ N, ‖f k x₂ - f k x₁‖ ≤ ω) :
    ‖linInterp S N f x₂ s - linInterp S N f x₁ s‖ ≤ ω := by
  obtain ⟨hj, hmem⟩ := gridIdx_mem hS hN hs
  obtain ⟨hθ0, hθ1, heq2⟩ := linInterp_interval hS hN hj f x₂ hmem
  obtain ⟨_, _, heq1⟩ := linInterp_interval hS hN hj f x₁ hmem
  rw [heq2, heq1]
  have hsub : ((1 - (s / (S / N) - (gridIdx S N s : ℝ)) : ℝ) : ℂ) * f (gridIdx S N s) x₂ +
      ((s / (S / N) - (gridIdx S N s : ℝ) : ℝ) : ℂ) * f (gridIdx S N s + 1) x₂ -
      (((1 - (s / (S / N) - (gridIdx S N s : ℝ)) : ℝ) : ℂ) * f (gridIdx S N s) x₁ +
      ((s / (S / N) - (gridIdx S N s : ℝ) : ℝ) : ℂ) * f (gridIdx S N s + 1) x₁) =
      ((1 - (s / (S / N) - (gridIdx S N s : ℝ)) : ℝ) : ℂ) *
        (f (gridIdx S N s) x₂ - f (gridIdx S N s) x₁) +
      ((s / (S / N) - (gridIdx S N s : ℝ) : ℝ) : ℂ) *
        (f (gridIdx S N s + 1) x₂ - f (gridIdx S N s + 1) x₁) := by ring
  rw [hsub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hθ1), abs_of_nonneg hθ0]
  have h1 := mul_le_mul_of_nonneg_left (hdiff (gridIdx S N s) hj.le) (sub_nonneg.2 hθ1)
  have h2 := mul_le_mul_of_nonneg_left (hdiff (gridIdx S N s + 1) (by omega)) hθ0
  linarith

private lemma div_mul_sqrt_le_sqrt {a τ : ℝ} (ha0 : 0 ≤ a) (haτ : a ≤ τ) (hτ : 0 < τ) :
    (a / τ) * √τ ≤ √a := by
  refine Real.le_sqrt_of_sq_le ?_
  calc ((a / τ) * √τ) ^ 2 = (a / τ) * a := by
        rw [mul_pow, Real.sq_sqrt hτ.le]; field_simp [hτ.ne']
    _ ≤ 1 * a := mul_le_mul_of_nonneg_right ((div_le_one hτ).2 haτ) ha0
    _ = a := one_mul a

theorem linInterp_sub_norm_s {S M_t : ℝ} (hS : 0 < S) (hMt : 0 ≤ M_t) {N : ℕ} (hN : 0 < N)
    {f : ℕ → ℝ → ℂ} {x s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 S) (hs₂ : s₂ ∈ Icc 0 S)
    (hdiff : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ N →
      ‖f k₂ x - f k₁ x‖ ≤ M_t * √(((k₂ - k₁ : ℕ) : ℝ) * (S / N))) :
    ‖linInterp S N f x s₂ - linInterp S N f x s₁‖ ≤ 3 * M_t * √|s₂ - s₁| := by
  let τ := S / N
  have hτ : 0 < τ := div_pos hS (Nat.cast_pos.2 hN)
  have hle : ∀ a b : ℝ, a ∈ Icc 0 S → b ∈ Icc 0 S → a ≤ b →
      ‖linInterp S N f x b - linInterp S N f x a‖ ≤ 3 * M_t * √(b - a) := by
    intro a b ha hb hab
    obtain ⟨hj1, hm1⟩ := gridIdx_mem hS hN ha
    obtain ⟨hj2, hm2⟩ := gridIdx_mem hS hN hb
    have hj12 : gridIdx S N a ≤ gridIdx S N b := gridIdx_mono hS hN hab
    obtain ⟨hθ10, hθ11, heq1⟩ := linInterp_interval hS hN hj1 f x hm1
    obtain ⟨hθ20, hθ21, heq2⟩ := linInterp_interval hS hN hj2 f x hm2
    let θ₁ := a / τ - gridIdx S N a; let θ₂ := b / τ - gridIdx S N b
    have hstep : ∀ k < N, ‖f (k + 1) x - f k x‖ ≤ M_t * √τ := fun k hk ↦ by
      simpa only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul] using
        hdiff k (k + 1) (Nat.le_succ k) hk
    rcases eq_or_lt_of_le hj12 with heqj | hltj
    · have hsub : linInterp S N f x b - linInterp S N f x a =
          ((θ₂ - θ₁ : ℝ) : ℂ) * (f (gridIdx S N a + 1) x - f (gridIdx S N a) x) := by
        rw [heq2, heq1]; dsimp only [θ₁, θ₂, τ]; rw [heqj]; push_cast; ring
      have hθ_eq : θ₂ - θ₁ = (b - a) / τ := by dsimp [θ₁, θ₂]; rw [heqj]; ring
      have hba : b - a ≤ τ := by
        have h1 : (gridIdx S N a : ℝ) * τ ≤ a := hm1.1
        have h2 : b ≤ ((gridIdx S N a + 1 : ℕ) : ℝ) * τ := by
          simpa [heqj, Nat.cast_add, Nat.cast_one] using hm2.2
        dsimp only [τ] at h1 h2 ⊢; push_cast at h2
        linarith [(show ((gridIdx S N a : ℝ) + 1) * (S / N) =
          (gridIdx S N a : ℝ) * (S / N) + S / N by ring)]
      rw [hsub, hθ_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sub_nonneg.2 hab) hτ.le)]
      calc ((b - a) / τ) * ‖f (gridIdx S N a + 1) x - f (gridIdx S N a) x‖
          ≤ ((b - a) / τ) * (M_t * √τ) :=
            mul_le_mul_of_nonneg_left (hstep _ hj1) (div_nonneg (sub_nonneg.2 hab) hτ.le)
        _ = M_t * (((b - a) / τ) * √τ) := by ring
        _ ≤ M_t * √(b - a) := mul_le_mul_of_nonneg_left
            (div_mul_sqrt_le_sqrt (sub_nonneg.2 hab) hba hτ) hMt
        _ ≤ 3 * M_t * √(b - a) := by
            linarith [mul_nonneg hMt (Real.sqrt_nonneg (b - a))]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hltj) with hidx_eq | hlt2
      · rw [Nat.succ_eq_add_one] at hidx_eq
        let m : ℝ := ((gridIdx S N a + 1 : ℕ) : ℝ) * τ
        have hm_ge : a ≤ m := hm1.2
        have hm_le : m ≤ b := by dsimp only [m, τ]; rw [hidx_eq]; exact hm2.1
        have hma : m - a ≤ τ := by
          dsimp only [m, τ]
          linarith [hm1.1, (show ((gridIdx S N a + 1 : ℕ) : ℝ) * (S / N) =
            (gridIdx S N a : ℝ) * (S / N) + S / N by push_cast; ring)]
        have hbm : b - m ≤ τ := by
          dsimp only [m, τ]; rw [hidx_eq]
          linarith [hm2.2, (show ((gridIdx S N b + 1 : ℕ) : ℝ) * (S / N) =
            (gridIdx S N b : ℝ) * (S / N) + S / N by push_cast; ring)]
        have h1_eq : m - a = (1 - θ₁) * τ := by
          dsimp only [m, θ₁]; push_cast; field_simp [hτ.ne']; ring
        have h2_eq : b - m = θ₂ * τ := by
          dsimp only [m, θ₂]; rw [hidx_eq]; field_simp [hτ.ne']
        have hd1 : ‖f (gridIdx S N a + 1) x - linInterp S N f x a‖ ≤ M_t * √(b - a) := by
          have hsub : f (gridIdx S N a + 1) x - linInterp S N f x a =
              ((1 - θ₁ : ℝ) : ℂ) * (f (gridIdx S N a + 1) x - f (gridIdx S N a) x) := by
            rw [heq1]; dsimp only [θ₁, τ]; push_cast; ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.2 hθ11)]
          have hθ1_eq : 1 - θ₁ = (m - a) / τ := by rw [h1_eq]; field_simp [hτ.ne']
          rw [hθ1_eq]
          calc ((m - a) / τ) * ‖f (gridIdx S N a + 1) x - f (gridIdx S N a) x‖
              ≤ ((m - a) / τ) * (M_t * √τ) := mul_le_mul_of_nonneg_left (hstep _ hj1)
                  (div_nonneg (sub_nonneg.2 hm_ge) hτ.le)
            _ = M_t * (((m - a) / τ) * √τ) := by ring
            _ ≤ M_t * √(m - a) := mul_le_mul_of_nonneg_left
                (div_mul_sqrt_le_sqrt (sub_nonneg.2 hm_ge) hma hτ) hMt
            _ ≤ M_t * √(b - a) := mul_le_mul_of_nonneg_left
                (Real.sqrt_le_sqrt (by linarith)) hMt
        have hd2 : ‖linInterp S N f x b - f (gridIdx S N a + 1) x‖ ≤ M_t * √(b - a) := by
          have hsub : linInterp S N f x b - f (gridIdx S N a + 1) x =
              (θ₂ : ℂ) * (f (gridIdx S N b + 1) x - f (gridIdx S N b) x) := by
            rw [heq2]; dsimp only [θ₂, τ]; rw [hidx_eq]; push_cast; ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ20]
          rw [show b / (S / ↑N) - ↑(gridIdx S N b) = (b - m) / τ by
            change θ₂ = (b - m) / τ; rw [h2_eq]; field_simp [hτ.ne']]
          calc ((b - m) / τ) * ‖f (gridIdx S N b + 1) x - f (gridIdx S N b) x‖
              ≤ ((b - m) / τ) * (M_t * √τ) := mul_le_mul_of_nonneg_left (hstep _ hj2)
                  (div_nonneg (sub_nonneg.2 hm_le) hτ.le)
            _ = M_t * (((b - m) / τ) * √τ) := by ring
            _ ≤ M_t * √(b - m) := mul_le_mul_of_nonneg_left
                (div_mul_sqrt_le_sqrt (sub_nonneg.2 hm_le) hbm hτ) hMt
            _ ≤ M_t * √(b - a) := mul_le_mul_of_nonneg_left
                (Real.sqrt_le_sqrt (by linarith)) hMt
        have htri := norm_add_le (linInterp S N f x b - f (gridIdx S N a + 1) x)
          (f (gridIdx S N a + 1) x - linInterp S N f x a)
        rw [show linInterp S N f x b - f (gridIdx S N a + 1) x +
            (f (gridIdx S N a + 1) x - linInterp S N f x a) =
            linInterp S N f x b - linInterp S N f x a by ring] at htri
        exact htri.trans (by linarith [mul_nonneg hMt (Real.sqrt_nonneg (b - a))])
      · have hτ_le : τ ≤ b - a := by
          have hcast : (((gridIdx S N a + 1 : ℕ) : ℝ) + 1) ≤ (gridIdx S N b : ℝ) := by
            exact_mod_cast (hlt2 : (gridIdx S N a + 1 : ℕ) + 1 ≤ gridIdx S N b)
          dsimp only [τ] at *; linarith [hm1.2, hm2.1, mul_le_mul_of_nonneg_right hcast hτ.le]
        have hgap_le : ((gridIdx S N b - (gridIdx S N a + 1) : ℕ) : ℝ) * τ ≤ b - a := by
          rw [Nat.cast_sub hltj]; dsimp only [τ] at *; linarith [hm1.2, hm2.1]
        have hd1 : ‖f (gridIdx S N a + 1) x - linInterp S N f x a‖ ≤ M_t * √(b - a) := by
          have hsub : f (gridIdx S N a + 1) x - linInterp S N f x a =
              ((1 - θ₁ : ℝ) : ℂ) * (f (gridIdx S N a + 1) x - f (gridIdx S N a) x) := by
            rw [heq1]; dsimp only [θ₁, τ]; push_cast; ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.2 hθ11)]
          exact (mul_le_mul (sub_le_self _ hθ10) ((hstep _ hj1).trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hτ_le) hMt))
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hd2 : ‖f (gridIdx S N b) x - f (gridIdx S N a + 1) x‖ ≤ M_t * √(b - a) :=
          (hdiff _ _ hltj hj2.le).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgap_le) hMt)
        have hd3 : ‖linInterp S N f x b - f (gridIdx S N b) x‖ ≤ M_t * √(b - a) := by
          have hsub : linInterp S N f x b - f (gridIdx S N b) x =
              (θ₂ : ℂ) * (f (gridIdx S N b + 1) x - f (gridIdx S N b) x) := by
            rw [heq2]; dsimp only [θ₂, τ]; push_cast; ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ20]
          exact (mul_le_mul hθ21 ((hstep _ hj2).trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hτ_le) hMt))
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have ht1 := norm_add_le (linInterp S N f x b - f (gridIdx S N b) x)
          (f (gridIdx S N b) x - linInterp S N f x a)
        have ht2 := norm_add_le (f (gridIdx S N b) x - f (gridIdx S N a + 1) x)
          (f (gridIdx S N a + 1) x - linInterp S N f x a)
        rw [show linInterp S N f x b - f (gridIdx S N b) x +
            (f (gridIdx S N b) x - linInterp S N f x a) =
            linInterp S N f x b - linInterp S N f x a by ring] at ht1
        rw [show f (gridIdx S N b) x - f (gridIdx S N a + 1) x +
            (f (gridIdx S N a + 1) x - linInterp S N f x a) =
            f (gridIdx S N b) x - linInterp S N f x a by ring] at ht2
        linarith
  rcases le_total s₁ s₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.2 h12)]; exact hle s₁ s₂ hs₁ hs₂ h12
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h21)]
    exact hle s₂ s₁ hs₂ hs₁ h21

theorem norm_integral_le_sqrt_sub_mul_l2 {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc 0 1) (hx₂ : x₂ ∈ Icc 0 1) :
    ‖∫ y in x₁..x₂, f y‖ ≤ √|x₂ - x₁| * √(l2SqNorm f) := by
  have hle : ∀ a b : ℝ, a ∈ Icc 0 1 → b ∈ Icc 0 1 → a ≤ b →
      ‖∫ y in a..b, f y‖ ≤ √(b - a) * √(l2SqNorm f) := fun a b ha hb hab ↦ by
    have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb.2
    have hfn : ContinuousOn (fun y ↦ ‖f y‖) (Icc a b) := hf.norm.mono hsub
    have hfn2 : ContinuousOn (fun y ↦ ‖f y‖ ^ 2) (Icc 0 1) := hf.norm.pow 2
    have hnorm : ‖∫ y in a..b, f y‖ ≤ ∫ y in a..b, ‖f y‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have hsq_int : (∫ y in a..b, ‖f y‖) ^ 2 ≤ (b - a) * ∫ y in a..b, ‖f y‖ ^ 2 := by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · let L := b - a; let J := ∫ y in a..b, ‖f y‖; let t := J / L
        have hL : 0 < L := sub_pos.2 hlt
        have hi1 : IntervalIntegrable (fun y ↦ ‖f y‖ ^ 2) volume a b :=
          (hfn2.mono hsub).intervalIntegrable_of_Icc hab
        have hi2 : IntervalIntegrable (fun y ↦ 2 * t * ‖f y‖) volume a b :=
          (hfn.intervalIntegrable_of_Icc hab).const_mul (2 * t)
        have hnn : 0 ≤ ∫ y in a..b, (‖f y‖ ^ 2 - 2 * t * ‖f y‖ + t ^ 2) :=
          intervalIntegral.integral_nonneg hab fun y _ ↦ by
            have : (‖f y‖ - t) ^ 2 = ‖f y‖ ^ 2 - 2 * t * ‖f y‖ + t ^ 2 := by ring
            linarith [sq_nonneg (‖f y‖ - t)]
        rw [intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
          intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul] at hnn
        have ht_eq : 2 * t * J = 2 * (J ^ 2 / L) := by dsimp [t]; ring
        have ht2_eq : (b - a) * t ^ 2 = J ^ 2 / L := by dsimp [t, L]; field_simp [hL.ne']
        have hdiv : J ^ 2 / L ≤ ∫ y in a..b, ‖f y‖ ^ 2 := by linarith
        exact (div_le_iff₀' hL).1 hdiv
    have hmono : ∫ y in a..b, ‖f y‖ ^ 2 ≤ l2SqNorm f := by
      rw [l2SqNorm_apply]
      exact intervalIntegral.integral_mono_interval ha.1 hab hb.2
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hfn2.intervalIntegrable_of_Icc zero_le_one)
    have hsq_le : (∫ y in a..b, ‖f y‖) ^ 2 ≤ (√(b - a) * √(l2SqNorm f)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 hab), Real.sq_sqrt (l2SqNorm_nonneg f)]
      exact hsq_int.trans (mul_le_mul_of_nonneg_left hmono (sub_nonneg.2 hab))
    have hrt := (Real.sqrt_le_sqrt hsq_le).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    rw [Real.sqrt_sq (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)] at hrt
    exact hnorm.trans hrt
  rcases le_total x₁ x₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.2 h12)]; exact hle x₁ x₂ hx₁ hx₂ h12
  · rw [intervalIntegral.integral_symm, norm_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h21)]
    exact hle x₂ x₁ hx₂ hx₁ h21

private lemma sub_norm_le_sqrt_of_l2 {f f' : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hf' : ContinuousOn f' (Icc 0 1)) (hd : ∀ x ∈ Ioo 0 1, HasDerivAt f (f' x) x)
    {M : ℝ} (hM : √(l2SqNorm f') ≤ M) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc 0 1) (hx₂ : x₂ ∈ Icc 0 1) :
    ‖f x₂ - f x₁‖ ≤ M * √|x₂ - x₁| := by
  have heq : f x₂ - f x₁ = ∫ y in x₁..x₂, f' y := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (min_le_max : min x₁ x₂ ≤ max x₁ x₂)
      (hf.mono (Icc_subset_Icc (le_min hx₁.1 hx₂.1) (max_le hx₁.2 hx₂.2)))
      (fun y hy ↦ hd y ⟨lt_of_le_of_lt (le_min hx₁.1 hx₂.1) hy.1,
        lt_of_lt_of_le hy.2 (max_le hx₁.2 hx₂.2)⟩)
      ((hf'.mono (Icc_subset_Icc (le_min hx₁.1 hx₂.1)
        (max_le hx₁.2 hx₂.2))).intervalIntegrable_of_Icc min_le_max)
    rcases le_total x₁ x₂ with h12 | h21
    · simp only [min_eq_left h12, max_eq_right h12] at hftc; exact hftc.symm
    · simp only [min_eq_right h21, max_eq_left h21] at hftc
      rw [intervalIntegral.integral_symm, hftc]; ring
  rw [heq]
  exact (norm_integral_le_sqrt_sub_mul_l2 hf' hx₁ hx₂).trans
    ((mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))

end InterpHelpers

section RotheGridBounds

theorem rotheU_grid_sub_holder {α₀ β₀ γ χ T Mγ ML Mη C_U C_D : ℝ} {α β : ℝ → ℝ}
    {N : ℕ} {u₀ : ℝ → ℂ} {B₀ : ℝ} (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML) (hCU0 : 0 ≤ C_U) (hCD0 : 0 ≤ C_D)
    (hB₀ : 0 ≤ B₀) (hu₀ : ContDiff ℝ 6 u₀)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ |reparamEta α β T s| ≤ Mη ∧
        ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2)
    (hU_bd : ∀ k ≤ N,
      (∀ x ∈ Icc 0 1, ‖rotheU α β γ χ T u₀ N k x‖ ≤ C_U * B₀) ∧
      (∀ x ∈ Icc 0 1, ‖deriv (rotheU α β γ χ T u₀ N k) x‖ ≤ C_U * B₀) ∧
      (∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 (rotheU α β γ χ T u₀ N k) x‖ ≤ C_U * B₀) ∧
      √(l2SqNorm (iteratedDeriv 2 (rotheU α β γ χ T u₀ N k))) ≤ C_U * B₀ ∧
      √(l2SqNorm (iteratedDeriv 3 (rotheU α β γ χ T u₀ N k))) ≤ C_U * B₀)
    (hD_bd : ∀ k ≤ N,
      √(l2SqNorm (rotheD α β γ χ T u₀ N k)) ≤ C_D * B₀ ∧
      (∀ x ∈ Icc 0 1, ‖rotheD α β γ χ T u₀ N k x‖ ≤ C_D * B₀) ∧
      (∀ x ∈ Icc 0 1, ‖deriv (rotheD α β γ χ T u₀ N k) x‖ ≤ C_D * B₀) ∧
      (∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 (rotheD α β γ χ T u₀ N k) x‖ ≤ C_D * B₀) ∧
      √(l2SqNorm (deriv (rotheD α β γ χ T u₀ N k))) ≤ C_D * B₀ ∧
      √(l2SqNorm (iteratedDeriv 2 (rotheD α β γ χ T u₀ N k))) ≤ C_D * B₀ ∧
      √(l2SqNorm (iteratedDeriv 3 (rotheD α β γ χ T u₀ N k))) ≤ C_D * B₀) :
    let S := reparamHorizon α β T; let τ := S / N
    (∀ k ≤ N, ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ Icc (0 : ℝ) 1,
      ‖rotheU α β γ χ T u₀ N k x₂ - rotheU α β γ χ T u₀ N k x₁‖ ≤ C_U * B₀ * √|x₂ - x₁| ∧
      ‖deriv (rotheU α β γ χ T u₀ N k) x₂ - deriv (rotheU α β γ χ T u₀ N k) x₁‖ ≤
        C_U * B₀ * √|x₂ - x₁| ∧
      ‖iteratedDeriv 2 (rotheU α β γ χ T u₀ N k) x₂ -
          iteratedDeriv 2 (rotheU α β γ χ T u₀ N k) x₁‖ ≤ C_U * B₀ * √|x₂ - x₁| ∧
      ‖rotheD α β γ χ T u₀ N k x₂ - rotheD α β γ χ T u₀ N k x₁‖ ≤ C_D * B₀ * √|x₂ - x₁|) ∧
    (∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ N → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖rotheU α β γ χ T u₀ N k₂ x - rotheU α β γ χ T u₀ N k₁ x‖ ≤
        (C_D * B₀ * √S) * √(((k₂ - k₁ : ℕ) : ℝ) * τ) ∧
      ‖deriv (rotheU α β γ χ T u₀ N k₂) x - deriv (rotheU α β γ χ T u₀ N k₁) x‖ ≤
        (C_D * B₀ * √S) * √(((k₂ - k₁ : ℕ) : ℝ) * τ) ∧
      ‖iteratedDeriv 2 (rotheU α β γ χ T u₀ N k₂) x -
          iteratedDeriv 2 (rotheU α β γ χ T u₀ N k₁) x‖ ≤
        (C_D * B₀ * √S) * √(((k₂ - k₁ : ℕ) : ℝ) * τ)) := by
  intro S τ
  have hbd_UL : ∀ s ∈ Icc 0 S,
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML :=
    fun s hs ↦ ⟨(hbd s hs).1, (hbd s hs).2.2⟩
  have hS := reparamHorizon_pos hT hw hα hβ
  have hτ : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_pos hS (Nat.cast_pos.2 hN)).ne'
  refine ⟨fun k hk x₁ hx₁ x₂ hx₂ ↦ ?_, fun k₁ k₂ hk₁₂ hk₂N x hx ↦ ?_⟩
  · have hU := c3_reg_of_contDiffOn_Ioo
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall k)
    have hD := c3_reg_of_contDiffOn_Ioo
      (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall k)
    have hU1 := sqrt_l2SqNorm_le_of_pointwise (mul_nonneg hCU0 hB₀) hU.2.1 (hU_bd k hk).2.1
    have hU2 := sqrt_l2SqNorm_le_of_pointwise (mul_nonneg hCU0 hB₀) hU.2.2.1 (hU_bd k hk).2.2.1
    have hD1 := sqrt_l2SqNorm_le_of_pointwise (mul_nonneg hCD0 hB₀) hD.2.1 (hD_bd k hk).2.2.1
    refine ⟨sub_norm_le_sqrt_of_l2 hU.1 hU.2.1
        (fun z hz ↦ (hU.2.2.2.2 z (Ioo_subset_Icc_self hz)).1) hU1 hx₁ hx₂,
      sub_norm_le_sqrt_of_l2 hU.2.1 hU.2.2.1
        (fun z hz ↦ (hU.2.2.2.2 z (Ioo_subset_Icc_self hz)).2.1) hU2 hx₁ hx₂,
      sub_norm_le_sqrt_of_l2 hU.2.2.1 hU.2.2.2.1
        (fun z hz ↦ (hU.2.2.2.2 z (Ioo_subset_Icc_self hz)).2.2) (hU_bd k hk).2.2.2.2 hx₁ hx₂,
      sub_norm_le_sqrt_of_l2 hD.1 hD.2.1 (fun z hz ↦ (hD.2.2.2.2 z (Ioo_subset_Icc_self hz)).1)
        hD1 hx₁ hx₂⟩
  · have hstep : ∀ m < N,
        ‖rotheU α β γ χ T u₀ N (m + 1) x - rotheU α β γ χ T u₀ N m x‖ ≤ τ * (C_D * B₀) ∧
        ‖deriv (rotheU α β γ χ T u₀ N (m + 1)) x - deriv (rotheU α β γ χ T u₀ N m) x‖ ≤
          τ * (C_D * B₀) ∧
        ‖iteratedDeriv 2 (rotheU α β γ χ T u₀ N (m + 1)) x -
            iteratedDeriv 2 (rotheU α β γ χ T u₀ N m) x‖ ≤ τ * (C_D * B₀) := fun m hm ↦ by
      have hd := sub_div_derivs_on_Icc (c := (τ : ℂ))
        (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (m + 1))
        (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall m) hx
      have hfn : rotheD α β γ χ T u₀ N (m + 1) = fun y ↦
          (rotheU α β γ χ T u₀ N (m + 1) y - rotheU α β γ χ T u₀ N m y) / (τ : ℂ) :=
        funext (rotheD_succ α β γ χ T u₀ N m)
      have h0 : rotheU α β γ χ T u₀ N (m + 1) x - rotheU α β γ χ T u₀ N m x =
          (τ : ℂ) * rotheD α β γ χ T u₀ N (m + 1) x := by
        rw [hfn, mul_div_cancel₀ _ hτ]
      have h1 : deriv (rotheU α β γ χ T u₀ N (m + 1)) x - deriv (rotheU α β γ χ T u₀ N m) x =
          (τ : ℂ) * deriv (rotheD α β γ χ T u₀ N (m + 1)) x := by
        rw [hfn, hd.1, mul_div_cancel₀ _ hτ]
      have h2 : iteratedDeriv 2 (rotheU α β γ χ T u₀ N (m + 1)) x -
            iteratedDeriv 2 (rotheU α β γ χ T u₀ N m) x =
          (τ : ℂ) * iteratedDeriv 2 (rotheD α β γ χ T u₀ N (m + 1)) x := by
        rw [hfn, hd.2.1, mul_div_cancel₀ _ hτ]
      have hbd_m := hD_bd (m + 1) hm
      have hτnn : 0 ≤ τ := div_nonneg hS.le (Nat.cast_nonneg N)
      rw [h0, h1, h2, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hτnn]
      exact ⟨mul_le_mul_of_nonneg_left (hbd_m.2.1 x hx) hτnn,
        mul_le_mul_of_nonneg_left (hbd_m.2.2.1 x hx) hτnn,
        mul_le_mul_of_nonneg_left (hbd_m.2.2.2.1 x hx) hτnn⟩
    have htele : ∀ (g : ℕ → ℂ) (C : ℝ), (∀ m ∈ Finset.Ico k₁ k₂, ‖g (m + 1) - g m‖ ≤ C) →
        ‖g k₂ - g k₁‖ ≤ ((k₂ - k₁ : ℕ) : ℝ) * C := fun g C hg ↦ by
      have hsum : ∀ {b : ℕ}, k₁ ≤ b → g b - g k₁ = ∑ m ∈ Finset.Ico k₁ b, (g (m + 1) - g m) :=
        fun {b} hb ↦ by
          induction hb with
          | refl => simp
          | step hm ih => rw [Finset.sum_Ico_succ_top (by assumption), ← ih]; ring
      rw [hsum hk₁₂]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m ∈ Finset.Ico k₁ k₂, ‖g (m + 1) - g m‖ ≤ ∑ _ ∈ Finset.Ico k₁ k₂, C :=
            Finset.sum_le_sum hg
        _ = ((k₂ - k₁ : ℕ) : ℝ) * C := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hgap : ((k₂ - k₁ : ℕ) : ℝ) * τ ≤ S := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
      calc ((k₂ - k₁ : ℕ) : ℝ) * τ ≤ (N : ℝ) * (S / N) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (div_pos hS hNpos).le
        _ = S := mul_div_cancel₀ S hNpos.ne'
    have hΔ_le : ((k₂ - k₁ : ℕ) : ℝ) * τ ≤ √S * √(((k₂ - k₁ : ℕ) : ℝ) * τ) := by
      have hnn : 0 ≤ ((k₂ - k₁ : ℕ) : ℝ) * τ :=
        mul_nonneg (Nat.cast_nonneg _) (div_pos hS (Nat.cast_pos.2 hN)).le
      calc ((k₂ - k₁ : ℕ) : ℝ) * τ = √(((k₂ - k₁ : ℕ) : ℝ) * τ) * √(((k₂ - k₁ : ℕ) : ℝ) * τ) :=
            (Real.mul_self_sqrt hnn).symm
        _ ≤ √S * √(((k₂ - k₁ : ℕ) : ℝ) * τ) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hgap) (Real.sqrt_nonneg _)
    have hfin : ((k₂ - k₁ : ℕ) : ℝ) * (τ * (C_D * B₀)) ≤
        (C_D * B₀ * √S) * √(((k₂ - k₁ : ℕ) : ℝ) * τ) := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hΔ_le (mul_nonneg hCD0 hB₀)).trans_eq (by ring)
    exact ⟨(htele (fun m ↦ rotheU α β γ χ T u₀ N m x) _
        (fun m hm ↦ (hstep m (lt_of_lt_of_le (Finset.mem_Ico.1 hm).2 hk₂N)).1)).trans hfin,
      (htele (fun m ↦ deriv (rotheU α β γ χ T u₀ N m) x) _
        (fun m hm ↦ (hstep m (lt_of_lt_of_le (Finset.mem_Ico.1 hm).2 hk₂N)).2.1)).trans hfin,
      (htele (fun m ↦ iteratedDeriv 2 (rotheU α β γ χ T u₀ N m) x) _
        (fun m hm ↦ (hstep m (lt_of_lt_of_le (Finset.mem_Ico.1 hm).2 hk₂N)).2.2)).trans hfin⟩

theorem rotheD_grid_sub_holder {α₀ β₀ γ χ T Mγ ML C_D C_W : ℝ} {α β : ℝ → ℝ}
    {N : ℕ} {u₀ : ℝ → ℂ} {B₀ : ℝ} (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML) (hCD0 : 0 ≤ C_D) (hCW0 : 0 ≤ C_W) (hB₀ : 0 ≤ B₀)
    (hu₀ : ContDiff ℝ 6 u₀)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2)
    (hD_bd : ∀ k ≤ N, √(l2SqNorm (deriv (rotheD α β γ χ T u₀ N k))) ≤ C_D * B₀)
    (hW_bd : ∀ k, 1 ≤ k → k ≤ N → √(l2SqNorm (rotheW α β γ χ T u₀ N k)) ≤ C_W * B₀)
    {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂N : k₂ ≤ N) {x : ℝ} (hx : x ∈ Icc 0 1) :
    let S := reparamHorizon α β T
    ‖rotheD α β γ χ T u₀ N k₂ x - rotheD α β γ χ T u₀ N k₁ x‖ ≤
      (√(C_W ^ 2 * S + 4 * C_W * C_D) * B₀) * √(((k₂ - k₁ : ℕ) : ℝ) * (S / N)) := by
  intro S
  have hS := reparamHorizon_pos hT hw hα hβ
  let τ := S / N
  have hτpos : 0 < τ := div_pos hS (Nat.cast_pos.2 hN)
  have hτ : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτpos.ne'
  have hD2 := c3_reg_of_contDiffOn_Ioo
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall k₂)
  have hD1 := c3_reg_of_contDiffOn_Ioo
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall k₁)
  let f : ℝ → ℂ := fun y ↦ rotheD α β γ χ T u₀ N k₂ y - rotheD α β γ χ T u₀ N k₁ y
  let f' : ℝ → ℂ := fun y ↦ deriv (rotheD α β γ χ T u₀ N k₂) y - deriv (rotheD α β γ χ T u₀ N k₁) y
  have hf_sum : f = fun y ↦ ∑ m ∈ Finset.Ico k₁ k₂, (τ : ℂ) * rotheW α β γ χ T u₀ N (m + 1) y := by
    ext y
    have hstep : ∀ m, rotheD α β γ χ T u₀ N (m + 1) y - rotheD α β γ χ T u₀ N m y =
        (τ : ℂ) * rotheW α β γ χ T u₀ N (m + 1) y := fun m ↦ by
      rw [rotheW_apply, Nat.add_sub_cancel]; exact (mul_div_cancel₀ _ hτ).symm
    have hsum : ∀ {b : ℕ}, k₁ ≤ b →
        rotheD α β γ χ T u₀ N b y - rotheD α β γ χ T u₀ N k₁ y =
          ∑ m ∈ Finset.Ico k₁ b,
            (rotheD α β γ χ T u₀ N (m + 1) y - rotheD α β γ χ T u₀ N m y) := fun {b} hb ↦ by
      induction hb with
      | refl => simp
      | step hm ih => rw [Finset.sum_Ico_succ_top (by assumption), ← ih]; ring
    exact (hsum hk₁₂).trans (Finset.sum_congr rfl fun m _ ↦ hstep m)
  have hl2_f : √(l2SqNorm f) ≤ C_W * B₀ * (((k₂ - k₁ : ℕ) : ℝ) * τ) := by
    rw [hf_sum]
    have hterm : ∀ m ∈ Finset.Ico k₁ k₂,
        ContinuousOn (fun y ↦ (τ : ℂ) * rotheW α β γ χ T u₀ N (m + 1) y) (Icc 0 1) := fun m _ ↦
      continuousOn_const.mul (c3_reg_of_contDiffOn_Ioo
        (rotheW_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall (m + 1))).1
    have hsum := sqrt_l2SqNorm_sum_le (Finset.Ico k₁ k₂) _ hterm
    have hbd_m : ∀ m ∈ Finset.Ico k₁ k₂,
        √(l2SqNorm (fun y ↦ (τ : ℂ) * rotheW α β γ χ T u₀ N (m + 1) y)) ≤ τ * (C_W * B₀) :=
      fun m hm ↦ by
        rw [sqrt_l2SqNorm_const_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτpos]
        exact mul_le_mul_of_nonneg_left
          (hW_bd (m + 1) (Nat.succ_pos m) (lt_of_lt_of_le (Finset.mem_Ico.1 hm).2 hk₂N)) hτpos.le
    calc √(l2SqNorm fun y ↦ ∑ m ∈ Finset.Ico k₁ k₂, (τ : ℂ) * rotheW α β γ χ T u₀ N (m + 1) y)
        ≤ ∑ m ∈ Finset.Ico k₁ k₂, √(l2SqNorm fun y ↦ (τ : ℂ) * rotheW α β γ χ T u₀ N (m + 1) y) :=
          hsum
      _ ≤ ∑ _ ∈ Finset.Ico k₁ k₂, τ * (C_W * B₀) := Finset.sum_le_sum hbd_m
      _ = C_W * B₀ * (((k₂ - k₁ : ℕ) : ℝ) * τ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
  have hl2_f' : √(l2SqNorm f') ≤ 2 * C_D * B₀ := by
    have hadd := sqrt_l2SqNorm_sub_le hD2.2.1 hD1.2.1
    have h1 := hD_bd k₁ (hk₁₂.trans hk₂N)
    have h2 := hD_bd k₂ hk₂N
    exact hadd.trans (by linarith)
  have hag := agmon_no_bc (hD2.1.sub hD1.1) (hD2.2.1.sub hD1.2.1)
    (fun y hy ↦ (hD2.2.2.2.2 y (Ioo_subset_Icc_self hy)).1.sub
      (hD1.2.2.2.2 y (Ioo_subset_Icc_self hy)).1) hx
  let Δ := ((k₂ - k₁ : ℕ) : ℝ) * τ
  have hΔ_nn : 0 ≤ Δ := mul_nonneg (Nat.cast_nonneg _) hτpos.le
  have hΔ_le : Δ ≤ S := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    calc Δ ≤ (N : ℝ) * (S / N) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hτpos.le
      _ = S := mul_div_cancel₀ S hNpos.ne'
  have hl2_sq : l2SqNorm f ≤ (C_W * B₀ * Δ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl2_f 2
    rwa [Real.sq_sqrt (l2SqNorm_nonneg f)] at hsq
  have hsq_le : ‖f x‖ ^ 2 ≤ ((√(C_W ^ 2 * S + 4 * C_W * C_D) * B₀) * √Δ) ^ 2 := by
    calc ‖f x‖ ^ 2 ≤ l2SqNorm f + 2 * √(l2SqNorm f) * √(l2SqNorm f') := hag
      _ ≤ (C_W * B₀ * Δ) ^ 2 + 2 * (C_W * B₀ * Δ) * (2 * C_D * B₀) :=
          add_le_add hl2_sq (mul_le_mul (mul_le_mul_of_nonneg_left hl2_f (by norm_num)) hl2_f'
            (Real.sqrt_nonneg _) (by positivity))
      _ = (C_W ^ 2 * Δ + 4 * C_W * C_D) * B₀ ^ 2 * Δ := by ring
      _ ≤ (C_W ^ 2 * S + 4 * C_W * C_D) * B₀ ^ 2 * Δ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg B₀)) hΔ_nn
          linarith [mul_le_mul_of_nonneg_left hΔ_le (sq_nonneg C_W)]
      _ = ((√(C_W ^ 2 * S + 4 * C_W * C_D) * B₀) * √Δ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hΔ_nn]
  exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq (Real.sqrt_sq (by positivity))

theorem linInterp_U_sub_integral_D_le {S C_D M_Dt B₀ : ℝ} (hS : 0 < S) (hCD0 : 0 ≤ C_D)
    (hMDt : 0 ≤ M_Dt) (hB₀ : 0 ≤ B₀) {N : ℕ} (hN : 0 < N)
    {U D : ℕ → ℝ → ℂ} {x s : ℝ} (hs : s ∈ Icc 0 S)
    (hstep : ∀ m < N, U (m + 1) x - U m x = ((S / N : ℝ) : ℂ) * D (m + 1) x)
    (hD_pt : ∀ k ≤ N, ‖D k x‖ ≤ C_D * B₀)
    (hD_diff : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ N →
      ‖D k₂ x - D k₁ x‖ ≤ M_Dt * √(((k₂ - k₁ : ℕ) : ℝ) * (S / N))) :
    let τ := S / N
    ‖(linInterp S N U x s - U 0 x) - ∫ u in (0 : ℝ)..s, linInterp S N D x u‖ ≤
      2 * τ * C_D * B₀ + 3 * S * M_Dt * √τ := by
  intro τ
  have hτ : 0 < τ := div_pos hS (Nat.cast_pos.2 hN)
  obtain ⟨hjN, hmem⟩ := gridIdx_mem hS hN hs
  let j := gridIdx S N s; let sj := (j : ℝ) * τ
  have hsj_mem : sj ∈ Icc 0 S :=
    ⟨mul_nonneg (Nat.cast_nonneg j) hτ.le, hmem.1.trans hs.2⟩
  obtain ⟨hθ0, hθ1, hU_eq⟩ := linInterp_interval hS hN hjN U x hmem
  let θ := s / τ - j
  have hU_sum : linInterp S N U x s - U 0 x =
      (∑ m ∈ Finset.range j, (τ : ℂ) * D (m + 1) x) +
        (θ : ℂ) * ((τ : ℂ) * D (j + 1) x) := by
    have htele : U j x - U 0 x = ∑ m ∈ Finset.range j, (τ : ℂ) * D (m + 1) x := by
      rw [← Finset.sum_range_sub (fun m ↦ U m x) j]
      exact Finset.sum_congr rfl fun m hm ↦ by
        dsimp only [τ]
        exact hstep m (lt_of_lt_of_le (Finset.mem_range.1 hm) hjN.le)
    have heqj : U (j + 1) x - U j x = (τ : ℂ) * D (j + 1) x := hstep j hjN
    calc linInterp S N U x s - U 0 x
        = (U j x - U 0 x) + (θ : ℂ) * (U (j + 1) x - U j x) := by
            rw [hU_eq]; dsimp only [θ, τ]; push_cast; ring
      _ = (∑ m ∈ Finset.range j, (τ : ℂ) * D (m + 1) x) +
          (θ : ℂ) * ((τ : ℂ) * D (j + 1) x) := by rw [htele, heqj]
  have hD_cont : Continuous (fun u ↦ linInterp S N D x u) := by
    simp only [linInterp_apply]
    induction Finset.range (N + 1) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert k s hks ih =>
      have heq : (fun u ↦ ∑ i ∈ insert k s,
          ((max (0 : ℝ) (1 - |u / (S / N) - i|) : ℝ) : ℂ) * D i x) =
          fun u ↦ ((max (0 : ℝ) (1 - |u / (S / N) - k|) : ℝ) : ℂ) * D k x +
            ∑ i ∈ s, ((max (0 : ℝ) (1 - |u / (S / N) - i|) : ℝ) : ℂ) * D i x :=
        funext fun u ↦ Finset.sum_insert hks
      rw [heq]
      exact ((Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub
        ((continuous_id.div_const (S / N)).sub continuous_const).abs))).mul
        continuous_const).add ih
  have hint_split : ∫ u in (0 : ℝ)..s, linInterp S N D x u =
      (∑ m ∈ Finset.range j, ∫ u in ((m : ℝ) * τ)..(((m + 1 : ℕ) : ℝ) * τ),
        linInterp S N D x u) + ∫ u in sj..s, linInterp S N D x u := by
    have hpart : ∀ p : ℕ, ∫ u in (0 : ℝ)..((p : ℝ) * τ), linInterp S N D x u =
        ∑ m ∈ Finset.range p, ∫ u in ((m : ℝ) * τ)..(((m + 1 : ℕ) : ℝ) * τ),
          linInterp S N D x u := fun p ↦ by
      induction p with
      | zero => simp
      | succ p ih =>
        rw [Finset.sum_range_succ, ← ih, Nat.cast_succ]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hD_cont.intervalIntegrable _ _) (hD_cont.intervalIntegrable _ _)).symm
    rw [← hpart j]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hD_cont.intervalIntegrable _ _) (hD_cont.intervalIntegrable _ _)).symm
  have hblock : ∀ m ∈ Finset.range j,
      ‖(τ : ℂ) * D (m + 1) x - ∫ u in ((m : ℝ) * τ)..(((m + 1 : ℕ) : ℝ) * τ),
        linInterp S N D x u‖ ≤ τ * (3 * M_Dt * √τ) := fun m hm ↦ by
    have hmN : m < N := lt_of_lt_of_le (Finset.mem_range.1 hm) hjN.le
    have hcm : (τ : ℂ) * D (m + 1) x =
        ∫ _ in ((m : ℝ) * τ)..(((m + 1 : ℕ) : ℝ) * τ), D (m + 1) x := by
      rw [intervalIntegral.integral_const, Complex.real_smul]; congr 1; push_cast; ring
    have heqm : D (m + 1) x = linInterp S N D x (gridTime S N (m + 1)) :=
      (linInterp_grid hS hN (by omega) D x).symm
    rw [hcm, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hD_cont.intervalIntegrable _ _)]
    have hle : (m : ℝ) * τ ≤ ((m + 1 : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ.le
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * M_Dt * √τ)
      fun u hu ↦ ?_).trans_eq ?_
    · rw [uIoc_of_le hle] at hu
      have hu_mem : u ∈ Icc 0 S := ⟨le_trans (mul_nonneg (Nat.cast_nonneg m) hτ.le) hu.1.le,
        hu.2.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hτ.le).trans_eq
          (mul_div_cancel₀ S (Nat.cast_ne_zero.2 hN.ne')))⟩
      have hdiff_u : |u - gridTime S N (m + 1)| ≤ τ := by
        rw [gridTime_eq_mul hS.le hN (by omega), abs_le]
        exact ⟨by linarith [hu.1, (show ((m + 1 : ℕ) : ℝ) * τ = (m : ℝ) * τ + τ by
          push_cast; ring)], by linarith [hu.2]⟩
      rw [heqm, norm_sub_rev]
      exact (linInterp_sub_norm_s hS hMDt hN (gridTime_mem hS.le N (m + 1)) hu_mem hD_diff).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiff_u) (by positivity))
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]; push_cast; ring
  have hsum_err : ‖(∑ m ∈ Finset.range j, (τ : ℂ) * D (m + 1) x) -
      ∑ m ∈ Finset.range j, ∫ u in ((m : ℝ) * τ)..(((m + 1 : ℕ) : ℝ) * τ),
        linInterp S N D x u‖ ≤ 3 * S * M_Dt * √τ := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hblock).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hjS : (j : ℝ) * τ ≤ S :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hjN.le) hτ.le).trans_eq
        (mul_div_cancel₀ S (Nat.cast_ne_zero.2 hN.ne'))
    calc (j : ℝ) * (τ * (3 * M_Dt * √τ)) = ((j : ℝ) * τ) * (3 * M_Dt * √τ) := by ring
      _ ≤ S * (3 * M_Dt * √τ) := mul_le_mul_of_nonneg_right hjS (by positivity)
      _ = 3 * S * M_Dt * √τ := by ring
  have htail1 : ‖(θ : ℂ) * ((τ : ℂ) * D (j + 1) x)‖ ≤ τ * C_D * B₀ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hθ0, abs_of_pos hτ]
    calc θ * (τ * ‖D (j + 1) x‖) ≤ 1 * (τ * (C_D * B₀)) :=
          mul_le_mul hθ1 (mul_le_mul_of_nonneg_left (hD_pt (j + 1) (by omega)) hτ.le)
            (mul_nonneg hτ.le (norm_nonneg _)) zero_le_one
      _ = τ * C_D * B₀ := by ring
  have htail2 : ‖∫ u in sj..s, linInterp S N D x u‖ ≤ τ * C_D * B₀ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_D * B₀) fun u hu ↦ ?_).trans
      ?_
    · rw [uIoc_of_le hmem.1] at hu
      exact linInterp_norm_le hS hN
        ⟨hsj_mem.1.trans hu.1.le, hu.2.trans hs.2⟩ hD_pt
    · have hsj_s : s - sj ≤ τ := by
        dsimp only [sj, τ]
        linarith [hmem.2, (show ((j + 1 : ℕ) : ℝ) * (S / N) = (j : ℝ) * (S / N) + S / N by
          push_cast; ring)]
      rw [abs_of_nonneg (sub_nonneg.2 hmem.1)]
      exact (mul_le_mul_of_nonneg_left hsj_s (mul_nonneg hCD0 hB₀)).trans_eq (by ring)
  rw [hU_sum, hint_split]
  have hre : (∑ m ∈ Finset.range j, (τ : ℂ) * D (m + 1) x) +
      (θ : ℂ) * ((τ : ℂ) * D (j + 1) x) -
      ((∑ m ∈ Finset.range j, ∫ u in ((m : ℝ) * τ)..(((m + 1 : ℕ) : ℝ) * τ),
        linInterp S N D x u) + ∫ u in sj..s, linInterp S N D x u) =
      ((∑ m ∈ Finset.range j, (τ : ℂ) * D (m + 1) x) -
      ∑ m ∈ Finset.range j, ∫ u in ((m : ℝ) * τ)..(((m + 1 : ℕ) : ℝ) * τ),
        linInterp S N D x u) +
      ((θ : ℂ) * ((τ : ℂ) * D (j + 1) x) - ∫ u in sj..s, linInterp S N D x u) := by ring
  rw [hre]
  exact ((norm_add_le _ _).trans
    (add_le_add hsum_err ((norm_sub_le _ _).trans (add_le_add htail1 htail2)))).trans_eq (by ring)

end RotheGridBounds
end Papers.arxiv_2406_18793
