module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Asymptotic Comparison Relations (`arXiv:2409.19129`)

This module formalizes the asymptotic comparison relations `≾`, `≍`, and `o(·)` on real sequences
from Yu Zheng, Leo L. Duan, and Arkaprava Roy, *"Consistency of Graphical Model-based Clustering:
Robust Clustering using Bayesian Spanning Forest"* (`arXiv:2409.19129`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2409_19129.AsympLe`: asymptotic upper bound `a_n ≾ b_n`.
* `Papers.arxiv_2409_19129.AsympEquiv`: asymptotic equivalence `a_n ≍ b_n`.
* `Papers.arxiv_2409_19129.LittleO`: little-o relation `a_n = o(b_n)`.
* Order, algebraic, composition, and squeeze lemmas for `AsympLe`, `AsympEquiv`, and `LittleO`.

## Source correspondence

* Section 2.1 (`main_bj.tex` line 121): `AsympLe`, `AsympEquiv`, `LittleO`.
-/

@[expose] public section

namespace Papers.arxiv_2409_19129

section Asymptotics

/-- Asymptotic upper bound `a_n ≾ b_n`: there exists `C > 0` such that `a n ≤ C * b n`
eventually. -/
def AsympLe (a b : ℕ → ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ n in Filter.atTop, a n ≤ C * b n

lemma asympLe_def (a b : ℕ → ℝ) :
    AsympLe a b = (∃ C > 0, ∀ᶠ n in Filter.atTop, a n ≤ C * b n) := rfl

lemma asympLe_iff {a b : ℕ → ℝ} :
    AsympLe a b ↔ ∃ C > 0, ∀ᶠ n in Filter.atTop, a n ≤ C * b n := Iff.rfl

/-- Asymptotic equivalence `a_n ≍ b_n`: there exist `C₁, C₂ > 0` such that
`C₁ * b n ≤ a n ≤ C₂ * b n` eventually. -/
def AsympEquiv (a b : ℕ → ℝ) : Prop :=
  ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in Filter.atTop, C₁ * b n ≤ a n ∧ a n ≤ C₂ * b n

lemma asympEquiv_def (a b : ℕ → ℝ) :
    AsympEquiv a b =
      (∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in Filter.atTop, C₁ * b n ≤ a n ∧ a n ≤ C₂ * b n) := rfl

lemma asympEquiv_iff {a b : ℕ → ℝ} :
    AsympEquiv a b ↔
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in Filter.atTop, C₁ * b n ≤ a n ∧ a n ≤ C₂ * b n := Iff.rfl

/-- Little-o notation `a_n = o(b_n)` defined as `a n / b n → 0` as `n → ∞`. -/
def LittleO (a b : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun n ↦ a n / b n) Filter.atTop (nhds 0)

lemma littleO_def (a b : ℕ → ℝ) :
    LittleO a b = Filter.Tendsto (fun n ↦ a n / b n) Filter.atTop (nhds 0) := rfl

lemma littleO_iff {a b : ℕ → ℝ} :
    LittleO a b ↔ Filter.Tendsto (fun n ↦ a n / b n) Filter.atTop (nhds 0) := Iff.rfl

/-- `AsympLe` is reflexive. -/
theorem AsympLe.refl (a : ℕ → ℝ) : AsympLe a a :=
  ⟨1, zero_lt_one, Filter.Eventually.of_forall fun n ↦ by rw [one_mul]⟩

/-- Eventual pointwise inequality `a n ≤ b n` implies `AsympLe a b`. -/
theorem AsympLe.of_eventually_le {a b : ℕ → ℝ} (h : ∀ᶠ n in Filter.atTop, a n ≤ b n) :
    AsympLe a b :=
  ⟨1, zero_lt_one, h.mono fun _ hn ↦ by simpa only [one_mul] using hn⟩

/-- `AsympLe` is transitive. -/
theorem AsympLe.trans {a b c : ℕ → ℝ} (hab : AsympLe a b) (hbc : AsympLe b c) :
    AsympLe a c := by
  rcases hab with ⟨C₁, hC₁, h₁⟩; rcases hbc with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  exact hn₁.trans ((mul_le_mul_of_nonneg_left hn₂ hC₁.le).trans_eq (mul_assoc _ _ _).symm)

/-- `AsympLe` is preserved under replacing sequences by eventually equal ones. -/
theorem AsympLe.congr {a₁ a₂ b₁ b₂ : ℕ → ℝ} (h : AsympLe a₁ b₁)
    (ha : a₁ =ᶠ[Filter.atTop] a₂) (hb : b₁ =ᶠ[Filter.atTop] b₂) : AsympLe a₂ b₂ := by
  rcases h with ⟨C, hC, hle⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [hle, ha, hb] with n hn hna hnb; rwa [← hna, ← hnb]

/-- Addition of two sequences bounded by the same majorant `b` preserves `AsympLe`. -/
theorem AsympLe.add_same {a₁ a₂ b : ℕ → ℝ} (h₁ : AsympLe a₁ b) (h₂ : AsympLe a₂ b) :
    AsympLe (fun n ↦ a₁ n + a₂ n) b := by
  rcases h₁ with ⟨C₁, hC₁, ha₁⟩; rcases h₂ with ⟨C₂, hC₂, ha₂⟩
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  filter_upwards [ha₁, ha₂] with n hn₁ hn₂; linarith

/-- Addition preserves `AsympLe` when the right-hand sequences are eventually nonnegative. -/
theorem AsympLe.add {a₁ a₂ b₁ b₂ : ℕ → ℝ} (h₁ : AsympLe a₁ b₁) (h₂ : AsympLe a₂ b₂)
    (hb₁ : ∀ᶠ n in Filter.atTop, 0 ≤ b₁ n) (hb₂ : ∀ᶠ n in Filter.atTop, 0 ≤ b₂ n) :
    AsympLe (fun n ↦ a₁ n + a₂ n) (fun n ↦ b₁ n + b₂ n) := by
  rcases h₁ with ⟨C₁, hC₁, ha₁⟩; rcases h₂ with ⟨C₂, hC₂, ha₂⟩
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  filter_upwards [ha₁, ha₂, hb₁, hb₂] with n hn₁ hn₂ hbn₁ hbn₂
  have hle₁ := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hbn₁
  have hle₂ := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hbn₂
  linarith

/-- Multiplication preserves `AsympLe` when `a₁` and `b₂` are eventually nonnegative. -/
theorem AsympLe.mul {a₁ a₂ b₁ b₂ : ℕ → ℝ} (h₁ : AsympLe a₁ b₁) (h₂ : AsympLe a₂ b₂)
    (ha₁ : ∀ᶠ n in Filter.atTop, 0 ≤ a₁ n) (hb₂ : ∀ᶠ n in Filter.atTop, 0 ≤ b₂ n) :
    AsympLe (fun n ↦ a₁ n * a₂ n) (fun n ↦ b₁ n * b₂ n) := by
  rcases h₁ with ⟨C₁, hC₁, hle₁⟩; rcases h₂ with ⟨C₂, hC₂, hle₂⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [hle₁, hle₂, ha₁, hb₂] with n hn₁ hn₂ han₁ hbn₂
  have hC₂b₂ : 0 ≤ C₂ * b₂ n := mul_nonneg hC₂.le hbn₂
  exact (mul_le_mul_of_nonneg_left hn₂ han₁).trans
    ((mul_le_mul_of_nonneg_right hn₁ hC₂b₂).trans_eq (by ring))

/-- Scaling the left sequence by a positive constant preserves `AsympLe`. -/
theorem AsympLe.const_mul_left {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (h : AsympLe a b) :
    AsympLe (fun n ↦ c * a n) b := by
  rcases h with ⟨C, hC, hle⟩
  refine ⟨c * C, mul_pos hc hC, ?_⟩
  filter_upwards [hle] with n hn
  exact (mul_le_mul_of_nonneg_left hn hc.le).trans_eq (mul_assoc _ _ _).symm

/-- Scaling the right sequence by a positive constant preserves `AsympLe`. -/
theorem AsympLe.const_mul_right {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (h : AsympLe a b) :
    AsympLe a (fun n ↦ c * b n) := by
  rcases h with ⟨C, hC, hle⟩
  refine ⟨C / c, div_pos hC hc, ?_⟩
  filter_upwards [hle] with n hn
  exact hn.trans_eq (by field_simp [hc.ne'])

/-- Squeeze theorem for `AsympLe`: if `0 ≤ a n` eventually, `AsympLe a b`, and `b n → 0`, then
`a n → 0`. -/
theorem AsympLe.tendsto_zero {a b : ℕ → ℝ} (h : AsympLe a b)
    (ha : ∀ᶠ n in Filter.atTop, 0 ≤ a n) (hb : Filter.Tendsto b Filter.atTop (nhds 0)) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  rcases h with ⟨C, _, hle⟩
  have hCb : Filter.Tendsto (fun n ↦ C * b n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hb.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCb ha hle

/-- `AsympEquiv a b` holds if and only if both `AsympLe b a` and `AsympLe a b` hold. -/
theorem asympEquiv_iff_asympLe {a b : ℕ → ℝ} :
    AsympEquiv a b ↔ AsympLe b a ∧ AsympLe a b := by
  constructor
  · rintro ⟨C₁, hC₁, C₂, hC₂, h⟩
    refine ⟨⟨C₁⁻¹, inv_pos.2 hC₁, h.mono fun n hn ↦ ?_⟩,
      ⟨C₂, hC₂, h.mono fun n hn ↦ hn.2⟩⟩
    calc
      b n = C₁⁻¹ * (C₁ * b n) := by field_simp [hC₁.ne']
      _ ≤ C₁⁻¹ * a n := mul_le_mul_of_nonneg_left hn.1 (inv_nonneg.2 hC₁.le)
  · rintro ⟨⟨C₁, hC₁, hba⟩, ⟨C₂, hC₂, hab⟩⟩
    refine ⟨C₁⁻¹, inv_pos.2 hC₁, C₂, hC₂, ?_⟩
    filter_upwards [hba, hab] with n hn₁ hn₂
    refine ⟨?_, hn₂⟩
    calc
      C₁⁻¹ * b n ≤ C₁⁻¹ * (C₁ * a n) := mul_le_mul_of_nonneg_left hn₁ (inv_nonneg.2 hC₁.le)
      _ = a n := by field_simp [hC₁.ne']

/-- `AsympEquiv` is reflexive. -/
theorem AsympEquiv.refl (a : ℕ → ℝ) : AsympEquiv a a :=
  asympEquiv_iff_asympLe.2 ⟨AsympLe.refl a, AsympLe.refl a⟩

/-- `AsympEquiv a b` implies `AsympLe a b`. -/
theorem AsympEquiv.asympLe {a b : ℕ → ℝ} (h : AsympEquiv a b) : AsympLe a b :=
  (asympEquiv_iff_asympLe.1 h).2

/-- `AsympEquiv` is symmetric. -/
theorem AsympEquiv.symm {a b : ℕ → ℝ} (h : AsympEquiv a b) : AsympEquiv b a :=
  asympEquiv_iff_asympLe.2 (asympEquiv_iff_asympLe.1 h).symm

/-- `AsympEquiv` is transitive. -/
theorem AsympEquiv.trans {a b c : ℕ → ℝ} (hab : AsympEquiv a b) (hbc : AsympEquiv b c) :
    AsympEquiv a c := by
  obtain ⟨hba, hab'⟩ := asympEquiv_iff_asympLe.1 hab
  obtain ⟨hcb, hbc'⟩ := asympEquiv_iff_asympLe.1 hbc
  exact asympEquiv_iff_asympLe.2 ⟨hcb.trans hba, hab'.trans hbc'⟩

/-- If `a = o(b)` and `b n ≠ 0` eventually, then `|a n| ≤ ε * |b n|` eventually for every
`ε > 0`. -/
theorem LittleO.eventually_abs_le {a b : ℕ → ℝ} (h : LittleO a b)
    (hb : ∀ᶠ n in Filter.atTop, b n ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, |a n| ≤ ε * |b n| := by
  have hnorm : ∀ᶠ n in Filter.atTop, |a n / b n| < ε := by
    have ht : Filter.Tendsto (fun n ↦ |a n / b n|) Filter.atTop (nhds 0) := by
      simpa only [Real.norm_eq_abs, abs_zero] using (littleO_iff.1 h).norm
    exact ht.eventually (gt_mem_nhds hε)
  filter_upwards [hnorm, hb] with n hn hbn
  calc
    |a n| = |a n / b n| * |b n| := by rw [← abs_mul, div_mul_cancel₀ _ hbn]
    _ ≤ ε * |b n| := mul_le_mul_of_nonneg_right hn.le (abs_nonneg _)

/-- If `a = o(b)` and `0 < b n` eventually, then `a n ≤ ε * b n` eventually for every `ε > 0`. -/
theorem LittleO.eventually_le {a b : ℕ → ℝ} (h : LittleO a b)
    (hb : ∀ᶠ n in Filter.atTop, 0 < b n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, a n ≤ ε * b n := by
  have h_abs := h.eventually_abs_le (hb.mono fun _ hn ↦ hn.ne') hε
  filter_upwards [h_abs, hb] with n hn hbn
  calc
    a n ≤ |a n| := le_abs_self _
    _ ≤ ε * |b n| := hn
    _ = ε * b n := by rw [abs_of_pos hbn]

/-- Domination by a `LittleO` sequence yields `LittleO`. -/
theorem LittleO.of_eventually_abs_le {a b c : ℕ → ℝ}
    (hac : ∀ᶠ n in Filter.atTop, |a n| ≤ |c n|) (hc : LittleO c b) :
    LittleO a b := by
  have hnorm : Filter.Tendsto (fun n ↦ |c n / b n|) Filter.atTop (nhds 0) := by
    simpa only [Real.norm_eq_abs, abs_zero] using (littleO_iff.1 hc).norm
  have hle : ∀ᶠ n in Filter.atTop, |a n / b n| ≤ |c n / b n| := by
    filter_upwards [hac] with n hn
    by_cases hbn : b n = 0
    · simp only [hbn, div_zero, abs_zero, le_refl]
    · rw [abs_div, abs_div]
      exact div_le_div_of_nonneg_right hn (abs_nonneg _)
  have ha_abs : Filter.Tendsto (fun n ↦ |a n / b n|) Filter.atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hle hnorm
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [Real.norm_eq_abs] using ha_abs)

/-- If `a = o(b)`, `b n ≠ 0` eventually, and `|b n| ≤ M` eventually, then `a n → 0`. -/
theorem LittleO.tendsto_zero_of_eventually_le {a b : ℕ → ℝ} (h : LittleO a b)
    (hb : ∀ᶠ n in Filter.atTop, b n ≠ 0) {M : ℝ} (hM : ∀ᶠ n in Filter.atTop, |b n| ≤ M) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  have hprod : Filter.Tendsto (fun n ↦ (a n / b n) * b n) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : Filter.Tendsto (fun n ↦ |a n / b n|) Filter.atTop (nhds 0) := by
      simpa only [Real.norm_eq_abs, abs_zero] using (littleO_iff.1 h).norm
    have hM' : Filter.Tendsto (fun n ↦ |a n / b n| * M) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using hnorm.mul_const M
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hM'
    filter_upwards [hM] with n hn
    simpa only [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_left hn (abs_nonneg _)
  refine hprod.congr' ?_
  filter_upwards [hb] with n hbn
  exact div_mul_cancel₀ _ hbn

/-- If `a = o(b)`, `b n ≠ 0` eventually, and `b n → 0`, then `a n → 0`. -/
theorem LittleO.tendsto_zero_of_tendsto_zero {a b : ℕ → ℝ} (h : LittleO a b)
    (hb : ∀ᶠ n in Filter.atTop, b n ≠ 0) (hb0 : Filter.Tendsto b Filter.atTop (nhds 0)) :
    Filter.Tendsto a Filter.atTop (nhds 0) :=
  h.tendsto_zero_of_eventually_le hb
    (by
      have habs : Filter.Tendsto (fun n ↦ |b n|) Filter.atTop (nhds 0) := by
        simpa only [Real.norm_eq_abs, abs_zero] using hb0.norm
      exact (habs.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le)

/-- `LittleO a (fun _ ↦ 1)` holds if and only if `a n → 0`. -/
theorem littleO_const_one_iff {a : ℕ → ℝ} :
    LittleO a (fun _ ↦ 1) ↔ Filter.Tendsto a Filter.atTop (nhds 0) := by
  simp only [littleO_iff, div_one]

/-- `a = o(b)` with `0 < b n` eventually implies `AsympLe a b`. -/
theorem LittleO.asympLe {a b : ℕ → ℝ} (h : LittleO a b)
    (hb : ∀ᶠ n in Filter.atTop, 0 < b n) : AsympLe a b :=
  AsympLe.of_eventually_le <|
    (h.eventually_le hb zero_lt_one).mono fun _ hn ↦ by simpa only [one_mul] using hn

/-- Sums of `o(b)` sequences are `o(b)`. -/
theorem LittleO.add {a₁ a₂ b : ℕ → ℝ} (h₁ : LittleO a₁ b) (h₂ : LittleO a₂ b) :
    LittleO (fun n ↦ a₁ n + a₂ n) b :=
  Filter.Tendsto.congr (fun n ↦ (add_div (a₁ n) (a₂ n) (b n)).symm)
    (by simpa only [add_zero] using Filter.Tendsto.add (littleO_iff.1 h₁) (littleO_iff.1 h₂))

/-- Differences of `o(b)` sequences are `o(b)`. -/
theorem LittleO.sub {a₁ a₂ b : ℕ → ℝ} (h₁ : LittleO a₁ b) (h₂ : LittleO a₂ b) :
    LittleO (fun n ↦ a₁ n - a₂ n) b :=
  Filter.Tendsto.congr (fun n ↦ (sub_div (a₁ n) (a₂ n) (b n)).symm)
    (by simpa only [sub_zero] using Filter.Tendsto.sub (littleO_iff.1 h₁) (littleO_iff.1 h₂))

/-- Products of `o(b₁)` and `o(b₂)` are `o(b₁ * b₂)`. -/
theorem LittleO.mul {a₁ a₂ b₁ b₂ : ℕ → ℝ} (h₁ : LittleO a₁ b₁) (h₂ : LittleO a₂ b₂) :
    LittleO (fun n ↦ a₁ n * a₂ n) (fun n ↦ b₁ n * b₂ n) :=
  Filter.Tendsto.congr (fun n ↦ div_mul_div_comm (a₁ n) (b₁ n) (a₂ n) (b₂ n))
    (by simpa only [mul_zero] using Filter.Tendsto.mul (littleO_iff.1 h₁) (littleO_iff.1 h₂))

/-- Scaling the numerator by a constant preserves `LittleO`. -/
theorem LittleO.const_mul {a b : ℕ → ℝ} (h : LittleO a b) (c : ℝ) :
    LittleO (fun n ↦ c * a n) b :=
  Filter.Tendsto.congr (fun n ↦ mul_div_assoc' c (a n) (b n))
    (by simpa only [mul_zero] using Filter.Tendsto.const_mul c (littleO_iff.1 h))

/-- `LittleO` composes with sequences diverging to `Filter.atTop`. -/
theorem LittleO.comp_tendsto {a b : ℕ → ℝ} (h : LittleO a b) {φ : ℕ → ℕ}
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) : LittleO (a ∘ φ) (b ∘ φ) :=
  (littleO_iff.1 h).comp hφ

/-- `AsympLe` composes with sequences diverging to `Filter.atTop`. -/
theorem AsympLe.comp_tendsto {a b : ℕ → ℝ} (h : AsympLe a b) {φ : ℕ → ℕ}
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) : AsympLe (a ∘ φ) (b ∘ φ) :=
  let ⟨C, hC, hle⟩ := h; ⟨C, hC, hφ.eventually hle⟩

/-- `AsympEquiv` composes with sequences diverging to `Filter.atTop`. -/
theorem AsympEquiv.comp_tendsto {a b : ℕ → ℝ} (h : AsympEquiv a b) {φ : ℕ → ℕ}
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) : AsympEquiv (a ∘ φ) (b ∘ φ) :=
  let ⟨C₁, hC₁, C₂, hC₂, hle⟩ := h; ⟨C₁, hC₁, C₂, hC₂, hφ.eventually hle⟩

/-- If `0 ≤ a n` eventually, `a ≾ b`, and `b = o(c)`, then `a = o(c)`. -/
theorem AsympLe.trans_littleO {a b c : ℕ → ℝ} (hab : AsympLe a b) (hbc : LittleO b c)
    (ha : ∀ᶠ n in Filter.atTop, 0 ≤ a n) : LittleO a c := by
  rcases hab with ⟨C, hC, hle⟩
  have hnorm : Filter.Tendsto (fun n ↦ C * |b n / c n|) Filter.atTop (nhds 0) := by
    have hbabs : Filter.Tendsto (fun n ↦ |b n / c n|) Filter.atTop (nhds 0) := by
      simpa only [Real.norm_eq_abs, abs_zero] using (littleO_iff.1 hbc).norm
    simpa only [mul_zero] using hbabs.const_mul C
  have hsq : ∀ᶠ n in Filter.atTop, |a n / c n| ≤ C * |b n / c n| := by
    filter_upwards [hle, ha] with n hn han
    by_cases hcn : c n = 0
    · simp only [hcn, div_zero, abs_zero, mul_zero, le_refl]
    · rw [abs_div, abs_div, abs_of_nonneg han, mul_div_assoc',
        div_le_div_iff_of_pos_right (abs_pos.2 hcn)]
      exact hn.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)
  exact tendsto_zero_iff_norm_tendsto_zero.2
    (by simpa only [Real.norm_eq_abs] using
      squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hsq hnorm)

/-- If `a = o(b)` and `b ≾ c` with `0 < b n` and `0 < c n` eventually, then `a = o(c)`. -/
theorem LittleO.trans_asympLe {a b c : ℕ → ℝ} (hab : LittleO a b) (hbc : AsympLe b c)
    (hb : ∀ᶠ n in Filter.atTop, 0 < b n) (hc : ∀ᶠ n in Filter.atTop, 0 < c n) :
    LittleO a c := by
  rcases hbc with ⟨C, _, hle⟩
  have hnorm : Filter.Tendsto (fun n ↦ C * |a n / b n|) Filter.atTop (nhds 0) := by
    have habs : Filter.Tendsto (fun n ↦ |a n / b n|) Filter.atTop (nhds 0) := by
      simpa only [Real.norm_eq_abs, abs_zero] using (littleO_iff.1 hab).norm
    simpa only [mul_zero] using habs.const_mul C
  have hsq : ∀ᶠ n in Filter.atTop, |a n / c n| ≤ C * |a n / b n| := by
    filter_upwards [hle, hb, hc] with n hn hbn hcn
    rw [abs_div, abs_div, abs_of_pos hbn, abs_of_pos hcn]
    have hinv : (c n)⁻¹ ≤ C * (b n)⁻¹ := by
      rw [← one_div, ← one_div, mul_div_assoc', mul_one, div_le_div_iff₀ hcn hbn]
      simpa only [one_mul] using hn
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.2
    (by simpa only [Real.norm_eq_abs] using
      squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hsq hnorm)

end Asymptotics

end Papers.arxiv_2409_19129
