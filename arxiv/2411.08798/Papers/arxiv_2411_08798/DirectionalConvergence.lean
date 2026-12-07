module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berfin Şimşek, Amire Bendjeddou, Daniel
   Hsu, "Learning Gaussian Multi-Index Models with Gradient Flow: Time Complexity and
   Directional Convergence", arXiv:2411.08798 (v2), https://arxiv.org/abs/2411.08798v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2411_08798.TensorFixedPoints

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Directional Convergence for Orthonormal Multi-Index Models

Formalizes the dynamical symmetry breaking and directional convergence analysis of Section 2.2
and Appendix B.2 of
Şimşek–Bendjeddou–Hsu (`arXiv:2411.08798v2`):

* Symmetry breaking and coordinate sign invariance (`eq:ODE-orth`, `eq:ODE-diff`,
  `eq:invariance`, `lem:sym-breaking-app`).
* Global directional convergence (`eq:ineq-fixed-point`, `prop:dir-converge-app`,
  `prop:dir-converge`, `eq:ordering`) under both $p^* \ge 3$ and $p^* = 2$ with a higher-order
  symmetry-breaking mode (`AssumpInfExp`).
* Boundary remarks $p^* = 2$ (`rmk:rotational-sym`) and $p^* = 1$ (`rmk:linear-comp`).
-/

public section

namespace Papers.arxiv_2411_08798

open MeasureTheory ProbabilityTheory Matrix Filter ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Orthogonal Projected ODE and Symmetry Breaking (`eq:ODE-orth`, `lem:sym-breaking-app`) -/

section SymmetryBreaking

/-- Orthogonal projected ODE force (`eq:ODE-orth`) when $A = I_k$. -/
theorem corrForce_orth_apply {k : ℕ} (c : ℕ → ℝ) (p_star : ℕ) (u : Fin k → ℝ) (j : Fin k) :
    corrForce 1 c p_star u j = ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
      (u j ^ (r + p_star - 1) - u j * ∑ j' : Fin k, u j' ^ (r + p_star)) := by
  rw [corrForce_apply]; refine tsum_congr fun r ↦ ?_
  rw [Finset.sum_eq_zero fun j' hj' ↦ by simp [(Finset.mem_erase.mp hj').1.symm], add_zero]
private lemma corrForce_orth_eq_mul {k : ℕ} {c : ℕ → ℝ} {p_star : ℕ} (hp : 2 ≤ p_star)
    (u : Fin k → ℝ) (j : Fin k) :
    corrForce 1 c p_star u j = u j * ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
      (u j ^ (r + p_star - 2) - ∑ j' : Fin k, u j' ^ (r + p_star)) := by
  rw [corrForce_orth_apply, ← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
  conv_lhs => rw [show r + p_star - 1 = (r + p_star - 2) + 1 by omega, pow_succ']
  ring
private lemma abs_coord_le_one_of_sum_sq_le_one {k : ℕ} {u : Fin k → ℝ}
    (hu : ∑ j : Fin k, u j ^ 2 ≤ 1) (j : Fin k) : |u j| ≤ 1 := by
  have hsq : |u j| ^ 2 ≤ 1 := (sq_abs (u j)).trans_le <|
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i)) (Finset.mem_univ j)).trans hu
  nlinarith [abs_nonneg (u j)]
private lemma abs_sum_pow_le_card {k : ℕ} {u : Fin k → ℝ} (hu : ∀ j : Fin k, |u j| ≤ 1) (p : ℕ) :
    |∑ j' : Fin k, u j' ^ p| ≤ (k : ℝ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j' _ ↦
    (abs_pow (u j') p).trans_le (pow_le_one₀ (abs_nonneg _) (hu j'))).trans_eq (by simp)
private lemma summable_orth_term {k : ℕ} {c : ℕ → ℝ} {p_star : ℕ}
    (hconv : Summable fun r : ℕ ↦ |c (r + p_star)| * ((r + p_star : ℕ) : ℝ))
    {u : Fin k → ℝ} (hu : ∀ j : Fin k, |u j| ≤ 1) (j : Fin k) :
    Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
      (u j ^ (r + p_star - 1) - u j * ∑ j' : Fin k, u j' ^ (r + p_star)) := by
  refine Summable.of_norm_bounded (hconv.mul_right (1 + (k : ℝ))) fun r ↦ ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (by positivity)
  · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hu j)
  · rw [abs_mul]; nlinarith [hu j, abs_sum_pow_le_card hu (r + p_star),
      abs_nonneg (∑ j' : Fin k, u j' ^ (r + p_star))]
private lemma orth_factor_summable_and_bound {k : ℕ} {c : ℕ → ℝ} {p_star : ℕ}
    (hconv : Summable fun r : ℕ ↦ |c (r + p_star)| * ((r + p_star : ℕ) : ℝ))
    {u : Fin k → ℝ} (hu : ∀ j : Fin k, |u j| ≤ 1) (j : Fin k) :
    (Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
      (u j ^ (r + p_star - 2) - ∑ j' : Fin k, u j' ^ (r + p_star))) ∧
    |∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
      (u j ^ (r + p_star - 2) - ∑ j' : Fin k, u j' ^ (r + p_star))| ≤
      (1 + (k : ℝ)) * ∑' r : ℕ, |c (r + p_star)| * ((r + p_star : ℕ) : ℝ) := by
  have hterm : ∀ r : ℕ, ‖c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
      (u j ^ (r + p_star - 2) - ∑ j' : Fin k, u j' ^ (r + p_star))‖ ≤
      (|c (r + p_star)| * ((r + p_star : ℕ) : ℝ)) * (1 + (k : ℝ)) := fun r ↦ by
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hu j))
      (abs_sum_pow_le_card hu (r + p_star)))) (by positivity)
  have hsum := Summable.of_norm_bounded (hconv.mul_right (1 + (k : ℝ))) hterm
  have hns := norm_tsum_le_tsum_norm hsum.norm; rw [Real.norm_eq_abs] at hns
  exact ⟨hsum, (hns.trans (Summable.tsum_le_tsum hterm hsum.norm
    (hconv.mul_right (1 + (k : ℝ))))).trans_eq (by rw [tsum_mul_right]; ring)⟩
/-- Coordinate difference formula (`eq:ODE-diff`) for orthogonal index vectors. -/
theorem corrForce_orth_sub_eq {k : ℕ} {c : ℕ → ℝ} {p_star : ℕ}
    (hconv : Summable fun r : ℕ ↦ |c (r + p_star)| * ((r + p_star : ℕ) : ℝ))
    {u : Fin k → ℝ} (hu : ∀ m : Fin k, |u m| ≤ 1) (i j : Fin k) :
    corrForce 1 c p_star u i - corrForce 1 c p_star u j =
      ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        ((u i ^ (r + p_star - 1) - u j ^ (r + p_star - 1)) -
          (u i - u j) * ∑ j' : Fin k, u j' ^ (r + p_star)) := by
  rw [corrForce_orth_apply, corrForce_orth_apply,
    ← (summable_orth_term hconv hu i).tsum_sub (summable_orth_term hconv hu j)]
  exact tsum_congr fun _ ↦ by ring
private lemma gronwall_sq_eq_zero_forward {a b L : ℝ} {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Ioo a b, |f' t| ≤ L * |f t|) (hfa : f a = 0) :
    ∀ t ∈ Set.Icc a b, f t = 0 := fun t₁ ht₁ ↦ by
  rcases eq_or_lt_of_le ht₁.1 with rfl | hlt
  · exact hfa
  let M : ℝ := L + 1; let g : ℝ → ℝ := fun s ↦ Real.exp (-2 * M * s) * (f s * f s)
  have hf_sub := hcont.mono (Set.Icc_subset_Icc_right ht₁.2)
  have hexp : ∀ s : ℝ, HasDerivAt (fun x ↦ Real.exp (-2 * M * x))
      (Real.exp (-2 * M * s) * (-2 * M)) s := fun s ↦
    (((hasDerivAt_const s (-2 * M)).mul (hasDerivAt_id s)).exp).congr_deriv (by simp [mul_comm])
  have hg_anti : AntitoneOn g (Set.Icc a t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a t₁)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hf_sub.mul hf_sub)) ?_ ?_
    · intro s hs; rw [interior_Icc] at hs; have hds := hderiv s ⟨hs.1, hs.2.trans_le ht₁.2⟩
      exact ((hexp s).mul (hds.mul hds)).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      have hs_ioo : s ∈ Set.Ioo a b := ⟨hs.1, hs.2.trans_le ht₁.2⟩; have hds := hderiv s hs_ioo
      rw [show g = (fun x ↦ Real.exp (-2 * M * x)) * (f * f) from rfl,
        ((hexp s).mul (hds.mul hds)).deriv, Pi.mul_apply,
        show Real.exp (-2 * M * s) * (-2 * M) * (f s * f s) +
            Real.exp (-2 * M * s) * (f' s * f s + f s * f' s) =
          2 * Real.exp (-2 * M * s) * (f s * f' s - M * (f s * f s)) by ring]
      have hfs : f s * f' s ≤ L * (f s * f s) :=
        (le_abs_self _).trans <| (abs_mul (f s) (f' s)).trans_le <|
          (mul_le_mul_of_nonneg_left (hbound s hs_ioo) (abs_nonneg _)).trans_eq
            (by rw [← mul_assoc, mul_comm |f s| L, mul_assoc, ← sq, sq_abs, sq])
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by dsimp only [M]; nlinarith [mul_self_nonneg (f s)])
  have hle := hg_anti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  simp only [g, hfa, mul_zero] at hle
  nlinarith [nonpos_of_mul_nonpos_right hle (Real.exp_pos _), mul_self_nonneg (f t₁)]
private lemma eq_zero_on_Icc_of_local_gronwall {b : ℝ} {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 b)) (hf0 : f 0 = 0)
    (hloc : ∀ t₀ ∈ Set.Icc 0 b, f t₀ = 0 → ∃ δ > (0 : ℝ), ∃ L : ℝ,
      ∀ s ∈ Set.Ioo t₀ (min b (t₀ + δ)), HasDerivAt f (f' s) s ∧ |f' s| ≤ L * |f s|) :
    ∀ t ∈ Set.Icc 0 b, f t = 0 := fun S hS ↦ by
  let Z : Set ℝ := {t ∈ Set.Icc 0 S | f t = 0}
  have hZ_closed : IsClosed Z :=
    isClosed_Icc.isClosed_eq (hcont.mono (Set.Icc_subset_Icc_right hS.2)) continuousOn_const
  by_contra hneS; have hZ_bdd : BddAbove Z := ⟨S, fun _ ht ↦ ht.1.2⟩; let t₀ : ℝ := sSup Z
  have ht₀_Z : t₀ ∈ Z := hZ_closed.csSup_mem ⟨0, ⟨le_rfl, hS.1⟩, hf0⟩ hZ_bdd
  have ht₀_lt : t₀ < S := lt_of_le_of_ne ht₀_Z.1.2 (fun h ↦ hneS (h ▸ ht₀_Z.2))
  obtain ⟨δ, hδ_pos, L, hδ⟩ := hloc t₀ ⟨ht₀_Z.1.1, ht₀_Z.1.2.trans hS.2⟩ ht₀_Z.2
  let t₁ : ℝ := min S (t₀ + δ); have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt (by linarith)
  have hsub : t₁ ≤ min b (t₀ + δ) := le_min ((min_le_left _ _).trans hS.2) (min_le_right _ _)
  have hf_t₁ := gronwall_sq_eq_zero_forward
    (hcont.mono (Set.Icc_subset_Icc ht₀_Z.1.1 ((min_le_left _ _).trans hS.2)))
    (fun s hs ↦ (hδ s ⟨hs.1, hs.2.trans_le hsub⟩).1)
    (fun s hs ↦ (hδ s ⟨hs.1, hs.2.trans_le hsub⟩).2) ht₀_Z.2 t₁ ⟨ht₀_lt_t₁.le, le_rfl⟩
  exact not_lt.mpr (le_csSup hZ_bdd ⟨⟨ht₀_Z.1.1.trans ht₀_lt_t₁.le, min_le_left _ _⟩, hf_t₁⟩)
    ht₀_lt_t₁
private lemma sign_of_local_gronwall {T : ℝ} (hT : 0 ≤ T) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 T))
    (hloc : ∀ t₀ ∈ Set.Icc 0 T, f t₀ = 0 → ∃ δ > (0 : ℝ), ∃ L : ℝ,
      ∀ s ∈ Set.Ioo 0 T, |s - t₀| < δ → HasDerivAt f (f' s) s ∧ |f' s| ≤ L * |f s|) :
    (f 0 = 0 ↔ f T = 0) ∧ (0 < f 0 → 0 < f T) ∧ (f 0 < 0 → f T < 0) := by
  have hzero_iff : ∀ S ∈ Set.Icc 0 T, f 0 = 0 ↔ f S = 0 := fun S hS ↦ by
    have hcont_S := hcont.mono (Set.Icc_subset_Icc_right hS.2)
    refine ⟨fun hf0 ↦ eq_zero_on_Icc_of_local_gronwall (f' := f') hcont_S hf0
      (fun t₀ ht₀ h0 ↦ ?_) S ⟨hS.1, le_rfl⟩, fun hfS ↦ ?_⟩
    · obtain ⟨δ, hδ_pos, L, hδ⟩ := hloc t₀ ⟨ht₀.1, ht₀.2.trans hS.2⟩ h0
      refine ⟨δ, hδ_pos, L, fun s hs ↦ hδ s ⟨ht₀.1.trans_lt hs.1,
        (hs.2.trans_le (min_le_left _ _)).trans_le hS.2⟩ ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]; linarith [hs.2, min_le_right S (t₀ + δ)]
    · simpa using eq_zero_on_Icc_of_local_gronwall (b := S)
        (f := fun x ↦ f (S - x)) (f' := fun x ↦ -(f' (S - x)))
        (hcont_S.comp (continuous_const.sub continuous_id).continuousOn
          fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
        (by simp [hfS]) (fun x₀ hx₀ h0 ↦ by
          obtain ⟨δ, hδ_pos, L, hδ⟩ :=
            hloc (S - x₀) ⟨by linarith [hx₀.2], (sub_le_self S hx₀.1).trans hS.2⟩ h0
          refine ⟨δ, hδ_pos, L, fun x hx ↦ ?_⟩
          have hd := hδ (S - x)
            ⟨by linarith [hx.2, min_le_left S (x₀ + δ)], by linarith [hx₀.1, hx.1, hS.2]⟩
            (by rw [show S - x - (S - x₀) = -(x - x₀) by ring, abs_neg,
                  abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2, min_le_right S (x₀ + δ)])
          exact ⟨(hd.1.comp x ((hasDerivAt_const x S).sub (hasDerivAt_id x))).congr_deriv
            (by ring), by rw [abs_neg]; exact hd.2⟩) S ⟨hS.1, le_rfl⟩
  refine ⟨hzero_iff T ⟨hT, le_rfl⟩, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hT hcont ⟨hle, hpos.le⟩
    linarith [(hzero_iff s hs).mpr hs0]
  · by_contra hge; push Not at hge
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hT hcont ⟨hneg.le, hge⟩
    linarith [(hzero_iff s hs).mpr hs0]
private lemma hasDerivAt_coord_of_ode {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {c : ℕ → ℝ}
    {p_star : ℕ} {u₀ : Fin k → ℝ} {u : ℝ → Fin k → ℝ}
    (hode : IsProjectedCorrODE A c p_star u₀ u) {t : ℝ} (ht : 0 < t) (j : Fin k) :
    HasDerivAt (fun s ↦ u s j) (corrForce A c p_star (u t) j) t :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).hasFDerivAt.comp_hasDerivWithinAt
    t (hode.2 t ht.le)).hasDerivAt (Ici_mem_nhds ht)
/-- Coordinate sign invariance for the orthogonal ODE (`p_star ≥ 2`): each coordinate preserves
strict positivity, zero, strict negativity, and `Real.sign` for all $t \ge 0$. -/
theorem orth_ode_sign_invariant {k : ℕ} {c : ℕ → ℝ} {p_star : ℕ} (hp : 2 ≤ p_star)
    (hconv : Summable fun r : ℕ ↦ |c (r + p_star)| * ((r + p_star : ℕ) : ℝ))
    {u₀ : Fin k → ℝ} {u : ℝ → Fin k → ℝ} (hode : IsProjectedCorrODE 1 c p_star u₀ u)
    (hu_norm : ∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1) (j : Fin k) {t : ℝ} (ht : 0 ≤ t) :
    (u₀ j = 0 ↔ u t j = 0) ∧ (0 < u₀ j → 0 < u t j) ∧ (u₀ j < 0 → u t j < 0) ∧
    Real.sign (u t j) = Real.sign (u₀ j) := by
  let L : ℝ := (1 + (k : ℝ)) * ∑' r : ℕ, |c (r + p_star)| * ((r + p_star : ℕ) : ℝ)
  have hsg := sign_of_local_gronwall (f := fun s ↦ u s j)
    (f' := fun s ↦ corrForce 1 c p_star (u s) j) ht
    (fun s hs ↦ ((continuous_apply j).continuousAt.comp_continuousWithinAt
      (hode.2 s hs.1).continuousWithinAt).mono Set.Icc_subset_Ici_self)
    fun _ _ _ ↦ ⟨1, zero_lt_one, L, fun s hs _ ↦ ⟨hasDerivAt_coord_of_ode hode hs.1 j, by
      rw [corrForce_orth_eq_mul hp, abs_mul, mul_comm |u s j|]
      exact mul_le_mul_of_nonneg_right (orth_factor_summable_and_bound hconv
        (abs_coord_le_one_of_sum_sq_le_one (hu_norm s hs.1.le)) j).2 (abs_nonneg _)⟩⟩
  rw [hode.1] at hsg; refine ⟨hsg.1, hsg.2.1, hsg.2.2, ?_⟩
  rcases lt_trichotomy (u₀ j) 0 with hlt | h0 | hgt
  · rw [Real.sign_of_neg hlt, Real.sign_of_neg (hsg.2.2 hlt)]
  · rw [hsg.1.mp h0, h0]
  · rw [Real.sign_of_pos hgt, Real.sign_of_pos (hsg.2.1 hgt)]
private lemma abs_pow_sub_pow_le_four_mul {a b : ℝ} (ha : |a| ≤ 4 / 5) (hb : |b| ≤ 4 / 5)
    (m : ℕ) : |a ^ m - b ^ m| ≤ 4 * |a - b| := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [abs_nonneg]
  · rw [← geom_sum₂_mul a b m, abs_mul]
    refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    have hterm : ∀ q ∈ Finset.range m, |a ^ q * b ^ (m - 1 - q)| ≤ (4 / 5 : ℝ) ^ (m - 1) :=
      fun q hq ↦ by
        have hq_lt := Finset.mem_range.mp hq
        rw [abs_mul, abs_pow, abs_pow, show (4 / 5 : ℝ) ^ (m - 1) =
          (4 / 5 : ℝ) ^ q * (4 / 5 : ℝ) ^ (m - 1 - q) by rw [← pow_add]; congr 1; omega]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha q)
          (pow_le_pow_left₀ (abs_nonneg _) hb _) (by positivity) (by positivity)
    have hsum_le : ∑ q ∈ Finset.range m, |a ^ q * b ^ (m - 1 - q)| ≤
        (m : ℝ) * (4 / 5 : ℝ) ^ (m - 1) :=
      (Finset.sum_le_sum hterm).trans_eq (by simp)
    have hmul_le : (4 / 5 : ℝ) ^ (m - 1) * (1 + ((m : ℝ) - 1) * (1 / 4 : ℝ)) ≤ 1 := by
      rw [← show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by rw [Nat.cast_sub hm, Nat.cast_one]]
      exact (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (a := (1 / 4 : ℝ)) (by norm_num) (m - 1))
        (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
    exact hsum_le.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
private lemma orth_ode_pairwise_order {k : ℕ} {c : ℕ → ℝ} {p_star : ℕ}
    (hconv : Summable fun r : ℕ ↦ |c (r + p_star)| * ((r + p_star : ℕ) : ℝ))
    {u₀ : Fin k → ℝ} {u : ℝ → Fin k → ℝ} (hode : IsProjectedCorrODE 1 c p_star u₀ u)
    (hu_norm : ∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1) (i j : Fin k) {T : ℝ} (hT : 0 ≤ T) :
    (u₀ i = u₀ j ↔ u T i = u T j) ∧ (u₀ j < u₀ i → u T j < u T i) := by
  by_cases hij : i = j
  · subst hij; simp
  let Δ : ℝ → ℝ := fun t ↦ u t i - u t j
  have hcont_u : ContinuousOn u (Set.Ici 0) := fun t ht ↦ (hode.2 t ht).continuousWithinAt
  have hcont_i := (continuous_apply i).comp_continuousOn hcont_u
  have hcont_j := (continuous_apply j).comp_continuousOn hcont_u
  let L : ℝ := (4 + (k : ℝ)) * ∑' r : ℕ, |c (r + p_star)| * ((r + p_star : ℕ) : ℝ)
  have hsg := sign_of_local_gronwall (f := Δ)
    (f' := fun t ↦ corrForce 1 c p_star (u t) i - corrForce 1 c p_star (u t) j) hT
    ((hcont_i.sub hcont_j).mono Set.Icc_subset_Ici_self) fun t₀ ht₀ hΔ0 ↦ by
      have heq : u t₀ i = u t₀ j := sub_eq_zero.mp hΔ0
      have hpair : u t₀ i ^ 2 + u t₀ j ^ 2 ≤ 1 := by
        simpa [Finset.sum_pair hij] using (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i, j} : Finset _)) fun m _ _ ↦ sq_nonneg (u t₀ m)).trans
          (hu_norm t₀ ht₀.1)
      rw [← heq] at hpair
      have hi45 : |u t₀ i| < 4 / 5 := by
        have : 2 * |u t₀ i| ^ 2 ≤ 1 := by rwa [sq_abs, two_mul]
        nlinarith [abs_nonneg (u t₀ i)]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
        (((hcont_i.norm t₀ ht₀.1).eventually (Iio_mem_nhds hi45)).and
          ((hcont_j.norm t₀ ht₀.1).eventually (Iio_mem_nhds (heq ▸ hi45))))
      refine ⟨δ, hδ_pos, L, fun s hs hd ↦ ⟨(hasDerivAt_coord_of_ode hode hs.1 i).sub
        (hasDerivAt_coord_of_ode hode hs.1 j), ?_⟩⟩
      have hu_le := abs_coord_le_one_of_sum_sq_le_one (hu_norm s hs.1.le)
      have hsm := hδ ⟨hd, hs.1.le⟩; rw [corrForce_orth_sub_eq hconv hu_le i j]
      have hcs : Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          ((u s i ^ (r + p_star - 1) - u s j ^ (r + p_star - 1)) -
            (u s i - u s j) * ∑ j' : Fin k, u s j' ^ (r + p_star)) :=
        ((summable_orth_term hconv hu_le i).sub (summable_orth_term hconv hu_le j)).congr
          fun _ ↦ by ring
      have hns := norm_tsum_le_tsum_norm hcs.norm; rw [Real.norm_eq_abs] at hns
      refine (hns.trans (Summable.tsum_le_tsum (fun r ↦ ?_) hcs.norm
        (hconv.mul_right ((4 + (k : ℝ)) * |Δ s|)))).trans_eq
        (by rw [tsum_mul_right]; dsimp [L]; ring)
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
      have h1 := abs_pow_sub_pow_le_four_mul (a := u s i) (b := u s j) hsm.1.le hsm.2.le
        (r + p_star - 1)
      have h2 : |(u s i - u s j) * ∑ j' : Fin k, u s j' ^ (r + p_star)| ≤ (k : ℝ) * |Δ s| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_sum_pow_le_card hu_le _) (abs_nonneg _)
      dsimp only [Δ] at h2 ⊢; linarith [add_mul (4 : ℝ) (k : ℝ) |u s i - u s j|]
  exact ⟨by simpa [Δ, hode.1, sub_eq_zero] using hsg.1,
    fun hlt ↦ sub_pos.mp (hsg.2.1 (by dsimp [Δ]; rw [hode.1]; exact sub_pos.mpr hlt))⟩
/-- Sign-flip equivariance of `corrForce 1 c p_star` when odd modes vanish. -/
theorem corrForce_orth_sign_flip {k : ℕ} {c : ℕ → ℝ} {p_star : ℕ} (hp : 1 ≤ p_star)
    (hc_odd : ∀ p ≥ p_star, Odd p → c p = 0) {ξ : Fin k → ℝ}
    (hξ : ∀ j : Fin k, ξ j = 1 ∨ ξ j = -1) (u : Fin k → ℝ) (j : Fin k) :
    corrForce 1 c p_star (fun i ↦ ξ i * u i) j = ξ j * corrForce 1 c p_star u j := by
  rw [corrForce_orth_apply, corrForce_orth_apply, ← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
  rcases Nat.even_or_odd (r + p_star) with ⟨m, hm⟩ | hodd
  · have hpow_even : ∀ i : Fin k, (ξ i * u i) ^ (r + p_star) = u i ^ (r + p_star) := fun i ↦ by
      rw [mul_pow, hm, show m + m = 2 * m by ring, pow_mul, sq_eq_one_iff.mpr (hξ i), one_pow,
        one_mul]
    have hpow_odd : (ξ j * u j) ^ (r + p_star - 1) = ξ j * u j ^ (r + p_star - 1) := by
      rw [mul_pow, show r + p_star - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul,
        sq_eq_one_iff.mpr (hξ j), one_pow, one_mul]
    simp_rw [hpow_even, hpow_odd]; ring
  · rw [hc_odd (r + p_star) (by omega) hodd]; ring
/-- Coordinate sign-flip invariance of `IsProjectedCorrODE 1 c p_star` when odd modes vanish. -/
theorem isProjectedCorrODE_orth_sign_flip {k : ℕ} {c : ℕ → ℝ} {p_star : ℕ} (hp : 1 ≤ p_star)
    (hc_odd : ∀ p ≥ p_star, Odd p → c p = 0) {ξ : Fin k → ℝ}
    (hξ : ∀ j : Fin k, ξ j = 1 ∨ ξ j = -1) {u₀ : Fin k → ℝ} {u : ℝ → Fin k → ℝ}
    (hode : IsProjectedCorrODE 1 c p_star u₀ u) :
    IsProjectedCorrODE 1 c p_star (fun j ↦ ξ j * u₀ j) (fun t j ↦ ξ j * u t j) := by
  let Lξ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi fun j ↦
    (ξ j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j
  refine ⟨by ext j; simp [hode.1], fun t ht ↦
    ((Lξ.hasFDerivAt.comp_hasDerivWithinAt t (hode.2 t ht)).congr
      (fun s _ ↦ by ext j; simp [Lξ]) (by ext j; simp [Lξ])).congr_deriv ?_⟩
  ext j; simp [Lξ, corrForce_orth_sign_flip hp hc_odd hξ (u t) j]
private lemma even_orth_sign_flip_data {k p_star : ℕ} (hp : 2 ≤ p_star) {σ σ_star : ℝ → ℝ}
    (heven : Function.Even σ_star) (hconv : AssumpSeriesConvergence σ σ_star p_star 1)
    {u₀ : Fin k → ℝ} {u : ℝ → Fin k → ℝ}
    (hode : IsProjectedCorrODE 1 (corrCoeff σ σ_star) p_star u₀ u)
    (hu_norm : ∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1) :
    (∀ p : ℕ, Odd p → corrCoeff σ σ_star p = 0) ∧
    (Summable fun r : ℕ ↦ |corrCoeff σ σ_star (r + p_star)| * ((r + p_star : ℕ) : ℝ)) ∧
    (∀ j : Fin k, ∀ t ≥ (0 : ℝ), Real.sign (u t j) = Real.sign (u₀ j)) ∧
    ∃ ξ : Fin k → ℝ, (∀ j : Fin k, ξ j = 1 ∨ ξ j = -1) ∧
      (∀ j : Fin k, ξ j * u₀ j = |u₀ j|) ∧ (∀ j : Fin k, u₀ j ≠ 0 → ξ j = Real.sign (u₀ j)) ∧
      (∀ t ≥ (0 : ℝ), ∀ j : Fin k, ξ j * u t j = |u t j|) ∧
      IsProjectedCorrODE 1 (corrCoeff σ σ_star) p_star (fun j ↦ ξ j * u₀ j)
        (fun t j ↦ ξ j * u t j) ∧
      (∀ t ≥ (0 : ℝ), ∑ j : Fin k, (ξ j * u t j) ^ 2 ≤ 1) := by
  have hc_odd : ∀ p : ℕ, Odd p → corrCoeff σ σ_star p = 0 := fun p hodd ↦ by
    rw [corrCoeff_apply, normHermiteCoeff_eq_zero_of_even_odd heven hodd, mul_zero]
  have hconv_abs : Summable fun r : ℕ ↦
      |corrCoeff σ σ_star (r + p_star)| * ((r + p_star : ℕ) : ℝ) := by
    rw [assumpSeriesConvergence_iff] at hconv; exact hconv.congr fun r ↦ by
      rw [Real.one_rpow, mul_one, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (r + p_star))]
  let ξ : Fin k → ℝ := fun j ↦ if 0 ≤ u₀ j then 1 else -1
  have hξ : ∀ j : Fin k, ξ j = 1 ∨ ξ j = -1 := fun j ↦ by dsimp only [ξ]; split_ifs <;> simp
  refine ⟨hc_odd, hconv_abs,
    fun j t ht ↦ (orth_ode_sign_invariant hp hconv_abs hode hu_norm j ht).2.2.2,
    ξ, hξ, fun j ↦ ?_, fun j hj_ne ↦ ?_, fun t ht j ↦ ?_,
    isProjectedCorrODE_orth_sign_flip (by omega) (fun p _ ↦ hc_odd p) hξ hode, fun t ht ↦ ?_⟩
  · dsimp only [ξ]; split_ifs with h <;>
      [rw [one_mul, abs_of_nonneg h]; rw [neg_one_mul, abs_of_neg (not_le.mp h)]]
  · dsimp only [ξ]; rcases lt_trichotomy (u₀ j) 0 with hlt | h0 | hgt
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt)), Real.sign_of_neg hlt]
    · exact absurd h0 hj_ne
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgt.le h), Real.sign_of_pos hgt]
  · have hinv := orth_ode_sign_invariant hp hconv_abs hode hu_norm j ht
    dsimp only [ξ]; split_ifs with h
    · rw [one_mul]; rcases eq_or_lt_of_le h with h0 | hpos <;>
        [rw [hinv.1.mp h0.symm, abs_zero]; exact (abs_of_pos (hinv.2.1 hpos)).symm]
    · rw [neg_one_mul, abs_of_neg (hinv.2.2.1 (not_le.mp h))]
  · rw [Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, sq_eq_one_iff.mpr (hξ j), one_mul]]
    exact hu_norm t ht
private lemma pow_mul_sub_le_pow_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    b ^ (m - 1) * (b - a) ≤ b ^ m - a ^ m := by
  rw [← geom_sum₂_mul b a m]; refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hab)
  have h1 := Finset.single_le_sum (f := fun q ↦ b ^ q * a ^ (m - 1 - q))
    (fun q _ ↦ mul_nonneg (pow_nonneg (ha.trans hab) q) (pow_nonneg ha _))
    (Finset.mem_range.mpr (by omega : m - 1 < m))
  rwa [Nat.sub_self, pow_zero, mul_one] at h1
/-- **Lemma (`lem:sym-breaking-app`, `eq:invariance`)**: symmetry breaking at initialization for
the orthogonal projected ODE ($p^* \ge 2$, $\|u(t)\|_2 \le 1$) for both non-negative
initializations ($c_p \ge 0$) and general initializations under even $\sigma^*$. -/
theorem lem_sym_breaking {k : ℕ} {p_star : ℕ} (hp : 2 ≤ p_star) :
    (∀ {c : ℕ → ℝ} (_hc : ∀ p ≥ p_star, 0 ≤ c p)
        (_hconv : Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ))
        {u₀ : Fin k → ℝ} (_hu₀ : ∀ j : Fin k, 0 ≤ u₀ j) {u : ℝ → Fin k → ℝ}
        (_hode : IsProjectedCorrODE 1 c p_star u₀ u)
        (_hu_norm : ∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1),
      (∀ i j : Fin k, u₀ i = u₀ j → ∀ t ≥ (0 : ℝ), u t i = u t j) ∧
      (∀ i j : Fin k, u₀ j < u₀ i → ∀ t ≥ (0 : ℝ), u t j < u t i) ∧
      (∀ j₁ : Fin k, (∀ j' : Fin k, u₀ j' ≤ u₀ j₁) →
        (∀ t ≥ (0 : ℝ), ∀ j' : Fin k, u t j' ≤ u t j₁) ∧
        ∀ j : Fin k, ∀ t ≥ (0 : ℝ),
          0 ≤ corrForce 1 c p_star (u t) j₁ - corrForce 1 c p_star (u t) j ∧
          u₀ j₁ - u₀ j ≤ u t j₁ - u t j)) ∧
    (∀ {σ σ_star : ℝ → ℝ} (_heven : Function.Even σ_star)
        (_hc : AssumpHermiteCoeff σ σ_star p_star)
        (_hconv : AssumpSeriesConvergence σ σ_star p_star 1)
        {u₀ : Fin k → ℝ} {u : ℝ → Fin k → ℝ}
        (_hode : IsProjectedCorrODE 1 (corrCoeff σ σ_star) p_star u₀ u)
        (_hu_norm : ∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1),
      (∀ p : ℕ, Odd p → corrCoeff σ σ_star p = 0) ∧
      (∀ j : Fin k, ∀ t ≥ (0 : ℝ), Real.sign (u t j) = Real.sign (u₀ j)) ∧
      (∀ j₁ : Fin k, (∀ j' : Fin k, |u₀ j'| ≤ |u₀ j₁|) →
        ∀ t ≥ (0 : ℝ), ∀ j' : Fin k, |u t j'| ≤ |u t j₁|)) := by
  refine ⟨?_, ?_⟩
  · intro c hc hconv u₀ hu₀ u hode hu_norm
    have hconv_abs : Summable fun r : ℕ ↦ |c (r + p_star)| * ((r + p_star : ℕ) : ℝ) :=
      hconv.congr fun r ↦ by rw [abs_of_nonneg (hc _ (by omega))]
    have h_eq : ∀ i j : Fin k, u₀ i = u₀ j → ∀ t ≥ (0 : ℝ), u t i = u t j :=
      fun i j hij t ht ↦ (orth_ode_pairwise_order hconv_abs hode hu_norm i j ht).1.mp hij
    have h_lt : ∀ i j : Fin k, u₀ j < u₀ i → ∀ t ≥ (0 : ℝ), u t j < u t i :=
      fun i j hlt t ht ↦ (orth_ode_pairwise_order hconv_abs hode hu_norm i j ht).2 hlt
    have hu_nn : ∀ t ≥ (0 : ℝ), ∀ j : Fin k, 0 ≤ u t j := fun t ht j ↦ by
      rcases eq_or_lt_of_le (hu₀ j) with h0 | hpos <;>
        [exact ((orth_ode_sign_invariant hp hconv_abs hode hu_norm j ht).1.mp h0.symm).ge;
         exact ((orth_ode_sign_invariant hp hconv_abs hode hu_norm j ht).2.1 hpos).le]
    refine ⟨h_eq, h_lt, fun j₁ hj₁_max ↦ ?_⟩
    have hj₁_max_t : ∀ t ≥ (0 : ℝ), ∀ j' : Fin k, u t j' ≤ u t j₁ := fun t ht j' ↦ by
      rcases eq_or_lt_of_le (hj₁_max j') with heq | hlt <;>
        [exact (h_eq j' j₁ heq t ht).le; exact (h_lt j₁ j' hlt t ht).le]
    have hforce_diff_nn : ∀ j : Fin k, ∀ t ≥ (0 : ℝ),
        0 ≤ corrForce 1 c p_star (u t) j₁ - corrForce 1 c p_star (u t) j := fun j t ht ↦ by
      rw [corrForce_orth_sub_eq hconv_abs (abs_coord_le_one_of_sum_sq_le_one (hu_norm t ht)) j₁ j]
      refine tsum_nonneg fun r ↦ mul_nonneg (mul_nonneg (hc _ (by omega)) (Nat.cast_nonneg _)) ?_
      let p : ℕ := r + p_star; have hp2 : 2 ≤ p := by dsimp [p]; omega
      have h1_ge_j : u t j ≤ u t j₁ := hj₁_max_t t ht j
      have step1 : (u t j₁ ^ (p - 1) - u t j ^ (p - 1)) * ∑ j' : Fin k, u t j' ^ 2 ≤
          u t j₁ ^ (p - 1) - u t j ^ (p - 1) :=
        mul_le_of_le_one_right
          (sub_nonneg.mpr (pow_le_pow_left₀ (hu_nn t ht j) h1_ge_j _)) (hu_norm t ht)
      have step2 : (u t j₁ - u t j) * u t j₁ ^ (p - 2) ≤ u t j₁ ^ (p - 1) - u t j ^ (p - 1) := by
        simpa [show p - 1 - 1 = p - 2 by omega, mul_comm] using
          pow_mul_sub_le_pow_sub (m := p - 1) (hu_nn t ht j) h1_ge_j (by omega)
      have step3 : (u t j₁ - u t j) * ∑ j' : Fin k, u t j' ^ p ≤
          (u t j₁ - u t j) * (u t j₁ ^ (p - 2) * ∑ j' : Fin k, u t j' ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h1_ge_j)
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j' _ ↦ ?_
        conv_lhs => rw [show p = (p - 2) + 2 by omega, pow_add]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hu_nn t ht j') (hj₁_max_t t ht j') _) (sq_nonneg _)
      have step23 : (u t j₁ - u t j) * ∑ j' : Fin k, u t j' ^ p ≤
          (u t j₁ ^ (p - 1) - u t j ^ (p - 1)) * ∑ j' : Fin k, u t j' ^ 2 :=
        step3.trans <| by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right step2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      dsimp only [p] at step1 step23; linarith
    refine ⟨hj₁_max_t, fun j t ht ↦ ⟨hforce_diff_nn j t ht, ?_⟩⟩
    have hcont_u : ContinuousOn u (Set.Icc 0 t) :=
      fun s hs ↦ (hode.2 s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hmono : MonotoneOn (fun s ↦ u s j₁ - u s j) (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (((continuous_apply j₁).comp_continuousOn hcont_u).sub
          ((continuous_apply j).comp_continuousOn hcont_u)) ?_ ?_
      · intro s hs; rw [interior_Icc] at hs
        exact ((hasDerivAt_coord_of_ode hode hs.1 j₁).sub
          (hasDerivAt_coord_of_ode hode hs.1 j)).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        have hd := (hasDerivAt_coord_of_ode hode hs.1 j₁).sub (hasDerivAt_coord_of_ode hode hs.1 j)
        rw [show (fun x ↦ u x j₁ - u x j) = (fun x ↦ u x j₁) - (fun x ↦ u x j) from rfl, hd.deriv]
        exact hforce_diff_nn j s hs.1.le
    simpa [hode.1] using hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  · intro σ σ_star heven _ hconv u₀ u hode hu_norm
    obtain ⟨hc_odd, hconv_abs, hsgn, ξ, _, hξ_init, _, hξ_traj, hode_flip, hnorm_flip⟩ :=
      even_orth_sign_flip_data hp heven hconv hode hu_norm
    refine ⟨hc_odd, hsgn, fun j₁ hj₁_max t ht j' ↦ ?_⟩
    rw [← hξ_traj t ht j', ← hξ_traj t ht j₁]
    rcases eq_or_lt_of_le (show ξ j' * u₀ j' ≤ ξ j₁ * u₀ j₁ by
        rw [hξ_init, hξ_init]; exact hj₁_max j') with heq | hlt <;>
      [exact ((orth_ode_pairwise_order hconv_abs hode_flip hnorm_flip j' j₁ ht).1.mp heq).le;
       exact ((orth_ode_pairwise_order hconv_abs hode_flip hnorm_flip j₁ j' ht).2 hlt).le]
end SymmetryBreaking
/-! ### Global Directional Convergence (`prop:dir-converge`, `prop:dir-converge-app`) -/

section DirectionalConvergence

/-- Tightness inequality (`eq:ineq-fixed-point`, `≤` bounds) for all $p \ge 2$ and
$0 \le u_{j'} \le u_j$ on the unit ball $\|u\|_2 \le 1$. -/
theorem orth_ineq_fixed_point_le {k p : ℕ} (hp : 2 ≤ p) {u : Fin k → ℝ} {j : Fin k}
    (huj : 0 < u j) (hu_nn : ∀ j' : Fin k, 0 ≤ u j') (hu_le : ∀ j' : Fin k, u j' ≤ u j)
    (hu_norm : ∑ j' : Fin k, u j' ^ 2 ≤ 1) :
    (u j * ∑ j' : Fin k, u j' ^ p ≤ u j ^ (p - 1) * ∑ j' : Fin k, u j' ^ 2) ∧
    (u j ^ (p - 1) * ∑ j' : Fin k, u j' ^ 2 ≤ u j ^ (p - 1)) := by
  have hsplit_p : ∀ x : ℝ, x ^ p = x ^ (p - 2) * x ^ 2 := fun x ↦ by
    rw [← pow_add, show p - 2 + 2 = p by omega]
  have hsplit_p1 : u j ^ (p - 1) = u j * u j ^ (p - 2) := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
  have hterm : ∀ j' : Fin k, u j * u j' ^ p ≤ u j ^ (p - 1) * u j' ^ 2 := fun j' ↦ by
    rw [hsplit_p, hsplit_p1, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu_nn j') (hu_le j') _) (sq_nonneg _))
      huj.le
  have hle1 : u j * ∑ j' : Fin k, u j' ^ p ≤ u j ^ (p - 1) * ∑ j' : Fin k, u j' ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j' _ ↦ hterm j'
  have hle2 : u j ^ (p - 1) * ∑ j' : Fin k, u j' ^ 2 ≤ u j ^ (p - 1) :=
    mul_le_of_le_one_right (pow_nonneg huj.le _) hu_norm
  exact ⟨hle1, hle2⟩

/-- Fixed-point tightness inequality (`eq:ineq-fixed-point`) for $p \ge 3$ and
$0 \le u_{j'} \le u_j$ on the unit ball, with equality iff $\|u\|_2 = 1$ and all strictly
smaller coordinates vanish. -/
theorem orth_ineq_fixed_point {k p : ℕ} (hp : 3 ≤ p) {u : Fin k → ℝ} {j : Fin k}
    (huj : 0 < u j) (hu_nn : ∀ j' : Fin k, 0 ≤ u j') (hu_le : ∀ j' : Fin k, u j' ≤ u j)
    (hu_norm : ∑ j' : Fin k, u j' ^ 2 ≤ 1) :
    (u j * ∑ j' : Fin k, u j' ^ p ≤ u j ^ (p - 1) * ∑ j' : Fin k, u j' ^ 2) ∧
    (u j ^ (p - 1) * ∑ j' : Fin k, u j' ^ 2 ≤ u j ^ (p - 1)) ∧
    (u j * ∑ j' : Fin k, u j' ^ p = u j ^ (p - 1) ↔
      (∑ j' : Fin k, u j' ^ 2 = 1) ∧ ∀ j' : Fin k, u j' < u j → u j' = 0) := by
  obtain ⟨hle1, hle2⟩ := orth_ineq_fixed_point_le (p := p) (by omega) huj hu_nn hu_le hu_norm
  have hsplit_p : ∀ x : ℝ, x ^ p = x ^ (p - 2) * x ^ 2 := fun x ↦ by
    rw [← pow_add, show p - 2 + 2 = p by omega]
  have hsplit_p1 : u j ^ (p - 1) = u j * u j ^ (p - 2) := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
  have hterm : ∀ j' : Fin k, u j * u j' ^ p ≤ u j ^ (p - 1) * u j' ^ 2 := fun j' ↦ by
    rw [hsplit_p, hsplit_p1, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu_nn j') (hu_le j') _) (sq_nonneg _))
      huj.le
  refine ⟨hle1, hle2, ⟨fun heq ↦ ?_, fun ⟨hnorm1, hzero⟩ ↦ ?_⟩⟩
  · have heq2 : u j ^ (p - 1) * ∑ j' : Fin k, u j' ^ 2 = u j ^ (p - 1) :=
      le_antisymm hle2 (heq ▸ hle1)
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun j' _ ↦ hterm j').mp
      (by rw [← Finset.mul_sum, ← Finset.mul_sum, heq, heq2])
    refine ⟨mul_left_cancel₀ (pow_pos huj _).ne' (heq2.trans (mul_one _).symm), fun j' hlt ↦ ?_⟩
    by_contra hne
    have hstrict : u j * u j' ^ p < u j ^ (p - 1) * u j' ^ 2 := by
      rw [hsplit_p, hsplit_p1, mul_assoc]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ hlt (hu_nn j') (by omega))
        (sq_pos_of_pos (lt_of_le_of_ne (hu_nn j') (Ne.symm hne)))) huj
    exact hstrict.ne (hterm_eq j' (Finset.mem_univ j'))
  · rw [Finset.mul_sum, ← mul_one (u j ^ (p - 1)), ← hnorm1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rcases lt_or_eq_of_le (hu_le j') with hlt | heq'
    · rw [hzero j' hlt, zero_pow (by omega), zero_pow (by norm_num), mul_zero, mul_zero]
    · rw [heq', hsplit_p, hsplit_p1, mul_assoc]

private lemma tendsto_zero_of_exp_decay {f f' : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hcont : ContinuousOn f (Set.Ici 0)) (hnn : ∀ t ≥ (0 : ℝ), 0 ≤ f t)
    (hderiv : ∀ t > (0 : ℝ), HasDerivAt f (f' t) t) (hle : ∀ t > (0 : ℝ), f' t ≤ -κ * f t) :
    Tendsto f atTop (𝓝 0) := by
  have hexp : ∀ s : ℝ, HasDerivAt (fun x ↦ Real.exp (κ * x)) (Real.exp (κ * s) * κ) s := fun s ↦
    (((hasDerivAt_const s κ).mul (hasDerivAt_id s)).exp).congr_deriv (by simp [mul_comm])
  have hbound : ∀ t ≥ (0 : ℝ), f t ≤ f 0 * Real.exp (-κ * t) := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ Real.exp (κ * s) * f s
    have hg_anti : AntitoneOn g (Set.Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hcont.mono Set.Icc_subset_Ici_self)) ?_ ?_
      · intro s hs; rw [interior_Icc] at hs
        exact ((hexp s).mul (hderiv s hs.1)).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        rw [show g = (fun x ↦ Real.exp (κ * x)) * f from rfl, ((hexp s).mul (hderiv s hs.1)).deriv,
          show Real.exp (κ * s) * κ * f s + Real.exp (κ * s) * f' s =
            Real.exp (κ * s) * (f' s + κ * f s) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hle s hs.1])
    have hm := mul_le_mul_of_nonneg_right (hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
      (Real.exp_pos (-κ * t)).le
    simp only [g, mul_zero, Real.exp_zero, one_mul] at hm
    rwa [mul_comm (Real.exp (κ * t)), mul_assoc, ← Real.exp_add,
      show κ * t + -κ * t = 0 by ring, Real.exp_zero, mul_one] at hm
  have hexp0 : Tendsto (fun t ↦ f 0 * Real.exp (-κ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))).const_mul (f 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
    (eventually_atTop.mpr ⟨0, hnn⟩) (eventually_atTop.mpr ⟨0, hbound⟩)

private lemma first_le_tsum_of_nonneg {f : ℕ → ℝ} (hf : Summable f) (hnn : ∀ r, 0 ≤ f r) :
    f 0 ≤ ∑' r, f r := by
  rw [← hf.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  linarith [show 0 ≤ ∑' r : ℕ, f (r + 1) from tsum_nonneg fun r ↦ hnn (r + 1)]

private lemma card_filter_val_lt {k ℓ : ℕ} (hℓk : ℓ ≤ k) :
    (Finset.univ.filter (fun j : Fin k ↦ j.val < ℓ)).card = ℓ := by
  simpa using Finset.card_bij (fun (j : Fin k) (_ : j ∈ _) ↦ j.val)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hℓk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)

/-- **Generalized Proposition (`prop:dir-converge-app`, `rmk:rotational-sym`)**: global
coordinate directional convergence for the orthogonal projected ODE when $p^* \ge 2$ and there
exists a higher-order symmetry-breaking mode $q \ge 3$ ($q \ge p^*$) with $c_q > 0$, covering
both $p^* \ge 3$ ($q = p^*$) and $p^* = 2$ with $c_q > 0$ for some $q \ge 3$. -/
theorem prop_dir_converge_app_of_higher_mode {k ℓ p_star : ℕ} (hp : 2 ≤ p_star)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    (∀ {q : ℕ} (_hq3 : 3 ≤ q) (_hpq : p_star ≤ q) {c : ℕ → ℝ}
        (_hc : ∀ p ≥ p_star, 0 ≤ c p) (_hc_pos : 0 < c p_star) (_hq_pos : 0 < c q)
        (_hconv : Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ))
        {u₀ : Fin k → ℝ} (_hu₀_nn : ∀ j : Fin k, 0 ≤ u₀ j) (_hu₀_pos : 0 < u₀ ⟨0, by omega⟩)
        (_hu₀_tie : ∀ j : Fin k, j.val < ℓ → u₀ j = u₀ ⟨0, by omega⟩)
        (_hu₀_lt : ∀ j : Fin k, ℓ ≤ j.val → u₀ j < u₀ ⟨0, by omega⟩) {u : ℝ → Fin k → ℝ}
        (_hode : IsProjectedCorrODE 1 c p_star u₀ u)
        (_hu_norm : ∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1),
      (∀ t ≥ (0 : ℝ), (∀ j : Fin k, j.val < ℓ → u t j = u t ⟨0, by omega⟩) ∧
        (∀ j : Fin k, ℓ ≤ j.val → 0 ≤ u t j ∧ u t j < u t ⟨0, by omega⟩)) ∧
      (∀ j : Fin k, j.val < ℓ → Tendsto (fun t ↦ u t j) atTop (𝓝 (1 / Real.sqrt (ℓ : ℝ)))) ∧
      (∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ u t j) atTop (𝓝 0))) ∧
    (∀ {q : ℕ} (_hq3 : 3 ≤ q) (_hpq : p_star ≤ q) {σ σ_star : ℝ → ℝ}
        (_heven : Function.Even σ_star) (_hc : AssumpHermiteCoeff σ σ_star p_star)
        (_hc_pos : AssumpPosInitCoeff σ σ_star p_star) (_hq_pos : 0 < corrCoeff σ σ_star q)
        (_hconv : AssumpSeriesConvergence σ σ_star p_star 1)
        {u₀ : Fin k → ℝ} (_hu₀_ne : u₀ ⟨0, by omega⟩ ≠ 0)
        (_hu₀_tie : ∀ j : Fin k, j.val < ℓ → |u₀ j| = |u₀ ⟨0, by omega⟩|)
        (_hu₀_lt : ∀ j : Fin k, ℓ ≤ j.val → |u₀ j| < |u₀ ⟨0, by omega⟩|) {u : ℝ → Fin k → ℝ}
        (_hode : IsProjectedCorrODE 1 (corrCoeff σ σ_star) p_star u₀ u)
        (_hu_norm : ∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1),
      (∀ j : Fin k, j.val < ℓ →
        Tendsto (fun t ↦ u t j) atTop (𝓝 (Real.sign (u₀ j) / Real.sqrt (ℓ : ℝ)))) ∧
      (∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ u t j) atTop (𝓝 0))) := by
  have hpos := fun {q : ℕ} (hq3 : 3 ≤ q) (hpq : p_star ≤ q) {c : ℕ → ℝ}
      (hc : ∀ p ≥ p_star, 0 ≤ c p) (hc_pos : 0 < c p_star) (hq_pos : 0 < c q)
      (hconv : Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ))
      {u₀ : Fin k → ℝ} (hu₀_nn : ∀ j : Fin k, 0 ≤ u₀ j) (hu₀_pos : 0 < u₀ ⟨0, by omega⟩)
      (hu₀_tie : ∀ j : Fin k, j.val < ℓ → u₀ j = u₀ ⟨0, by omega⟩)
      (hu₀_lt : ∀ j : Fin k, ℓ ≤ j.val → u₀ j < u₀ ⟨0, by omega⟩) {u : ℝ → Fin k → ℝ}
      (hode : IsProjectedCorrODE 1 c p_star u₀ u)
      (hu_norm : ∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1) ↦ show
        (∀ t ≥ (0 : ℝ), (∀ j : Fin k, j.val < ℓ → u t j = u t ⟨0, by omega⟩) ∧
          (∀ j : Fin k, ℓ ≤ j.val → 0 ≤ u t j ∧ u t j < u t ⟨0, by omega⟩)) ∧
        (∀ j : Fin k, j.val < ℓ → Tendsto (fun t ↦ u t j) atTop (𝓝 (1 / Real.sqrt (ℓ : ℝ)))) ∧
        (∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ u t j) atTop (𝓝 0)) by
    let j₀ : Fin k := ⟨0, by omega⟩
    have hconv_abs : Summable fun r : ℕ ↦ |c (r + p_star)| * ((r + p_star : ℕ) : ℝ) :=
      hconv.congr fun r ↦ by rw [abs_of_nonneg (hc _ (by omega))]
    have hsym := (lem_sym_breaking hp).1 hc hconv hu₀_nn hode hu_norm
    have hmax := hsym.2.2 j₀ fun j' ↦
      if hj' : j'.val < ℓ then (hu₀_tie j' hj').le else (hu₀_lt j' (Nat.le_of_not_lt hj')).le
    have hu_nn : ∀ t ≥ (0 : ℝ), ∀ j : Fin k, 0 ≤ u t j := fun t ht j ↦ by
      rcases eq_or_lt_of_le (hu₀_nn j) with h0 | hpos' <;>
        [exact ((orth_ode_sign_invariant hp hconv_abs hode hu_norm j ht).1.mp h0.symm).ge;
         exact ((orth_ode_sign_invariant hp hconv_abs hode hu_norm j ht).2.1 hpos').le]
    have hu_j₀_pos : ∀ t ≥ (0 : ℝ), 0 < u t j₀ := fun t ht ↦
      (orth_ode_sign_invariant hp hconv_abs hode hu_norm j₀ ht).2.1 hu₀_pos
    have hcont_u : ContinuousOn u (Set.Ici 0) := fun t ht ↦ (hode.2 t ht).continuousWithinAt
    have hu_j₀_ge : ∀ t ≥ (0 : ℝ), u₀ j₀ ≤ u t j₀ := fun t ht ↦ by
      have hmono : MonotoneOn (fun s ↦ u s j₀) (Set.Icc 0 t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (((continuous_apply j₀).comp_continuousOn hcont_u).mono Set.Icc_subset_Ici_self) ?_ ?_
        · intro s hs; rw [interior_Icc] at hs
          exact (hasDerivAt_coord_of_ode hode hs.1 j₀).differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Icc] at hs
          rw [(hasDerivAt_coord_of_ode hode hs.1 j₀).deriv, corrForce_orth_apply]
          refine tsum_nonneg fun r ↦
            mul_nonneg (mul_nonneg (hc _ (by omega)) (Nat.cast_nonneg _)) ?_
          have hi := orth_ineq_fixed_point_le (p := r + p_star) (by omega)
            (hu_j₀_pos s hs.1.le) (hu_nn s hs.1.le) (hmax.1 s hs.1.le) (hu_norm s hs.1.le)
          linarith [hi.1, hi.2]
      simpa [hode.1] using hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    let s₂ : ℝ → ℝ := fun t ↦ ∑ j : Fin k, u t j ^ 2
    have hs₂_tendsto : Tendsto s₂ atTop (𝓝 1) := by
      let κ : ℝ := 2 * c p_star * (p_star : ℝ) * u₀ j₀ ^ p_star
      have hκ_pos : 0 < κ := by
        have : (0 : ℝ) < (p_star : ℝ) := Nat.cast_pos.mpr (by omega); positivity
      have hd_1ms₂ : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ 1 - s₂ s)
          (-(∑ j : Fin k, 2 * (u t j * corrForce 1 c p_star (u t) j))) t := fun t ht ↦ by
        have hd_sq : ∀ j : Fin k,
            HasDerivAt (fun s ↦ u s j ^ 2) (2 * (u t j * corrForce 1 c p_star (u t) j)) t :=
          fun j ↦ (((hasDerivAt_coord_of_ode hode ht j).mul
            (hasDerivAt_coord_of_ode hode ht j)).congr_of_eventuallyEq
              (Eventually.of_forall fun s ↦ sq (u s j))).congr_deriv (by ring)
        have hd_sum := (HasDerivAt.sum fun j _ ↦ hd_sq j).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦
            (Finset.sum_apply s Finset.univ (fun j x ↦ u x j ^ 2)).symm)
        exact ((hasDerivAt_const t (1 : ℝ)).sub hd_sum).congr_deriv (zero_sub _)
      have hdecay : Tendsto (fun t ↦ 1 - s₂ t) atTop (𝓝 0) := by
        refine tendsto_zero_of_exp_decay hκ_pos
          (continuousOn_const.sub (continuousOn_finsetSum Finset.univ fun j _ ↦
            ((continuous_apply j).comp_continuousOn hcont_u).pow 2))
          (fun t ht ↦ sub_nonneg.mpr (hu_norm t ht)) hd_1ms₂ fun t ht ↦ ?_
        have hu_le := abs_coord_le_one_of_sum_sq_le_one (hu_norm t ht.le)
        have hsumm_p : Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
            ∑ j : Fin k, u t j ^ (r + p_star) :=
          Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (mul_nonneg (hc _ (by omega))
            (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ ↦ pow_nonneg (hu_nn t ht.le j) _))
            (fun r ↦ mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans (abs_sum_pow_le_card hu_le _))
              (mul_nonneg (hc _ (by omega)) (Nat.cast_nonneg _))) (hconv.mul_right (k : ℝ))
        have hsum_eq : ∑ j : Fin k, u t j * corrForce 1 c p_star (u t) j =
            (∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
              ∑ j : Fin k, u t j ^ (r + p_star)) * (1 - s₂ t) := by
          simp_rw [corrForce_orth_apply, ← tsum_mul_left]
          rw [← Summable.tsum_finsetSum
            (fun j _ ↦ (summable_orth_term hconv_abs hu_le j).mul_left (u t j)), ← tsum_mul_right]
          refine tsum_congr fun r ↦ ?_
          have hterm_j : ∀ j : Fin k, u t j * (c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
                (u t j ^ (r + p_star - 1) - u t j * ∑ j' : Fin k, u t j' ^ (r + p_star))) =
              c (r + p_star) * ((r + p_star : ℕ) : ℝ) * u t j ^ (r + p_star) -
                c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
                  (∑ j' : Fin k, u t j' ^ (r + p_star)) * u t j ^ 2 := fun j ↦ by
            have hp_succ : u t j * u t j ^ (r + p_star - 1) = u t j ^ (r + p_star) := by
              conv_rhs => rw [show r + p_star = (r + p_star - 1) + 1 by omega, pow_succ']
            linear_combination c (r + p_star) * ((r + p_star : ℕ) : ℝ) * hp_succ
          simp_rw [hterm_j]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; dsimp [s₂]; ring
        have hj₀_pow : u₀ j₀ ^ p_star ≤ ∑ j : Fin k, u t j ^ p_star :=
          (pow_le_pow_left₀ hu₀_pos.le (hu_j₀_ge t ht.le) p_star).trans
            (Finset.single_le_sum (fun j _ ↦ pow_nonneg (hu_nn t ht.le j) _) (Finset.mem_univ j₀))
        have hr0_le : c p_star * (p_star : ℝ) * u₀ j₀ ^ p_star ≤ ∑' r : ℕ,
            c (r + p_star) * ((r + p_star : ℕ) : ℝ) * ∑ j : Fin k, u t j ^ (r + p_star) :=
          (mul_le_mul_of_nonneg_left hj₀_pow (by positivity)).trans (by
            simpa only [zero_add] using first_le_tsum_of_nonneg hsumm_p fun r ↦
              mul_nonneg (mul_nonneg (hc _ (by omega)) (Nat.cast_nonneg _))
                (Finset.sum_nonneg fun j _ ↦ pow_nonneg (hu_nn t ht.le j) _))
        have hmul_le := mul_le_mul_of_nonneg_right hr0_le (sub_nonneg.mpr (hu_norm t ht.le))
        rw [← Finset.mul_sum, hsum_eq]; dsimp only [κ]; linarith
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hdecay)
    have htail_zero : ∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ u t j) atTop (𝓝 0) := by
      intro j hj_ge
      let r₀ : ℕ := q - p_star
      have hr₀_eq : r₀ + p_star = q := Nat.sub_add_cancel hpq
      let δ : ℝ := c q * (q : ℝ) * u₀ j₀ ^ (q - 3) * (u₀ j₀ - u₀ j)
      have hδ_pos : 0 < δ := by
        have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
        have : 0 < u₀ j₀ - u₀ j := sub_pos.mpr (hu₀_lt j hj_ge); positivity
      let qf : ℝ → ℝ := fun t ↦ u t j / u t j₀
      let H : ℝ → Fin k → ℝ := fun t m ↦ ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        (u t m ^ (r + p_star - 2) - ∑ j' : Fin k, u t j' ^ (r + p_star))
      have hH_sum : ∀ t ≥ (0 : ℝ), ∀ m : Fin k, Summable fun r : ℕ ↦ c (r + p_star) *
          ((r + p_star : ℕ) : ℝ) *
            (u t m ^ (r + p_star - 2) - ∑ j' : Fin k, u t j' ^ (r + p_star)) :=
        fun t ht m ↦ (orth_factor_summable_and_bound hconv_abs
          (abs_coord_le_one_of_sum_sq_le_one (hu_norm t ht)) m).1
      have hd_qf : ∀ t > (0 : ℝ), HasDerivAt qf (qf t * (H t j - H t j₀)) t := fun t ht ↦ by
        refine ((hasDerivAt_coord_of_ode hode ht j).div
          (hasDerivAt_coord_of_ode hode ht j₀) (hu_j₀_pos t ht.le).ne').congr_deriv ?_
        rw [corrForce_orth_eq_mul hp (u t) j, corrForce_orth_eq_mul hp (u t) j₀]
        dsimp only [qf, H]; have hne := (hu_j₀_pos t ht.le).ne'; field_simp [hne]
      have hqf_zero : Tendsto qf atTop (𝓝 0) := by
        refine tendsto_zero_of_exp_decay hδ_pos
          (((continuous_apply j).comp_continuousOn hcont_u).div
            ((continuous_apply j₀).comp_continuousOn hcont_u) fun t ht ↦ (hu_j₀_pos t ht).ne')
          (fun t ht ↦ div_nonneg (hu_nn t ht j) (hu_j₀_pos t ht).le) hd_qf fun t ht ↦ ?_
        have hdiff_H : H t j₀ - H t j = ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
            (u t j₀ ^ (r + p_star - 2) - u t j ^ (r + p_star - 2)) := by
          dsimp only [H]; rw [← (hH_sum t ht.le j₀).tsum_sub (hH_sum t ht.le j)]
          exact tsum_congr fun _ ↦ by ring
        have hdiff_sum : Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
            (u t j₀ ^ (r + p_star - 2) - u t j ^ (r + p_star - 2)) :=
          ((hH_sum t ht.le j₀).sub (hH_sum t ht.le j)).congr fun _ ↦ by ring
        have hgeom : u₀ j₀ ^ (q - 3) * (u₀ j₀ - u₀ j) ≤ u t j₀ ^ (q - 2) - u t j ^ (q - 2) :=
          (mul_le_mul (pow_le_pow_left₀ hu₀_pos.le (hu_j₀_ge t ht.le) _) (hmax.2 j t ht.le).2
            (sub_nonneg.mpr (hu₀_lt j hj_ge).le) (pow_nonneg (hu_j₀_pos t ht.le).le _)).trans <| by
            simpa [show q - 2 - 1 = q - 3 by omega] using
              pow_mul_sub_le_pow_sub (m := q - 2) (hu_nn t ht.le j)
                (hmax.1 t ht.le j) (by omega)
        have hH_ge : δ ≤ H t j₀ - H t j := by
          rw [hdiff_H]
          have hδ_le : δ ≤ c (r₀ + p_star) * ((r₀ + p_star : ℕ) : ℝ) *
              (u t j₀ ^ (r₀ + p_star - 2) - u t j ^ (r₀ + p_star - 2)) := by
            rw [hr₀_eq]; dsimp only [δ]; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hgeom (by positivity)
          refine hδ_le.trans (hdiff_sum.le_tsum r₀ fun r _ ↦ ?_)
          exact mul_nonneg (mul_nonneg (hc _ (by omega)) (Nat.cast_nonneg _))
            (sub_nonneg.mpr (pow_le_pow_left₀ (hu_nn t ht.le j) (hmax.1 t ht.le j) _))
        exact (mul_le_mul_of_nonneg_left (show H t j - H t j₀ ≤ -δ by linarith)
          (div_nonneg (hu_nn t ht.le j) (hu_j₀_pos t ht.le).le)).trans_eq (by ring)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hqf_zero
        (eventually_atTop.mpr ⟨0, fun t ht ↦ hu_nn t ht j⟩) (eventually_atTop.mpr ⟨0, fun t ht ↦
          (div_mul_cancel₀ (u t j) (hu_j₀_pos t ht).ne').symm.trans_le
            (mul_le_of_le_one_right (div_nonneg (hu_nn t ht j) (hu_j₀_pos t ht).le)
              ((le_abs_self _).trans (abs_coord_le_one_of_sum_sq_le_one (hu_norm t ht) j₀)))⟩)
    let S_lead : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ j.val < ℓ)
    let S_tail : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ ¬ j.val < ℓ)
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have htail_sq_zero : Tendsto (fun t ↦ ∑ j ∈ S_tail, u t j ^ 2) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _j ∈ S_tail, (0 : ℝ) by simp]
      exact tendsto_finsetSum S_tail fun j hj ↦ by
        simpa using (htail_zero j (Nat.le_of_not_lt (Finset.mem_filter.mp hj).2)).pow 2
    have hsq_j₀ : Tendsto (fun t ↦ u t j₀ ^ 2) atTop (𝓝 (1 / (ℓ : ℝ))) := by
      have hlim := (hs₂_tendsto.sub htail_sq_zero).div_const (ℓ : ℝ); rw [sub_zero] at hlim
      refine hlim.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin k ↦ j.val < ℓ) (fun j ↦ u t j ^ 2)
      have hlead_sum : ∑ j ∈ S_lead, u t j ^ 2 = (ℓ : ℝ) * u t j₀ ^ 2 := by
        rw [Finset.sum_congr rfl fun j hj ↦ by
          rw [hsym.1 j j₀ (hu₀_tie j (Finset.mem_filter.mp hj).2) t ht]]
        simp [S_lead, card_filter_val_lt hℓk]
      dsimp only [S_lead, S_tail, s₂] at hlead_sum ⊢
      rw [← hpart, hlead_sum, add_sub_cancel_right, mul_div_cancel_left₀ _ hℓ_pos.ne']
    have hj₀_lim : Tendsto (fun t ↦ u t j₀) atTop (𝓝 (1 / Real.sqrt (ℓ : ℝ))) := by
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_j₀
      rw [Function.comp_def, Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
      exact hsqrt.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ Real.sqrt_sq (hu_nn t ht j₀)⟩)
    exact ⟨fun t ht ↦ ⟨fun j hj ↦ hsym.1 j j₀ (hu₀_tie j hj) t ht,
        fun j hj ↦ ⟨hu_nn t ht j, hsym.2.1 j₀ j (hu₀_lt j hj) t ht⟩⟩,
      fun j hj ↦ hj₀_lim.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦
        (hsym.1 j j₀ (hu₀_tie j hj) t ht).symm⟩), htail_zero⟩
  refine ⟨hpos, fun {q} hq3 hpq {σ σ_star} heven hc hc_pos hq_pos hconv {u₀} hu₀_ne
    hu₀_tie hu₀_lt {u} hode hu_norm ↦ ?_⟩
  obtain ⟨_, hconv_abs, _, ξ, hξ, hξ_init, hξ_sgn, _, hode_flip, hnorm_flip⟩ :=
    even_orth_sign_flip_data hp heven hconv hode hu_norm
  have hconv_pos : Summable fun r : ℕ ↦
      corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) :=
    hconv_abs.congr fun r ↦ by rw [abs_of_nonneg (hc _ (by omega))]
  have hres := hpos hq3 hpq hc hc_pos hq_pos hconv_pos
    (fun j ↦ by rw [hξ_init]; exact abs_nonneg _) (by rw [hξ_init]; exact abs_pos.mpr hu₀_ne)
    (fun j hj ↦ by rw [hξ_init, hξ_init]; exact hu₀_tie j hj)
    (fun j hj ↦ by rw [hξ_init, hξ_init]; exact hu₀_lt j hj) hode_flip hnorm_flip
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hj_ne : u₀ j ≠ 0 :=
      fun h0 ↦ hu₀_ne (abs_eq_zero.mp (by rw [← hu₀_tie j hj, h0, abs_zero]))
    have hmul' : Tendsto (fun t ↦ u t j) atTop (𝓝 (ξ j * (1 / Real.sqrt (ℓ : ℝ)))) :=
      ((hres.2.1 j hj).const_mul (ξ j)).congr fun t ↦ by
        rw [← mul_assoc, ← sq, sq_eq_one_iff.mpr (hξ j), one_mul]
    rwa [hξ_sgn j hj_ne, mul_one_div] at hmul'
  · have hmul := (hres.2.2 j hj).const_mul (ξ j); rw [mul_zero] at hmul
    exact hmul.congr fun t ↦ by rw [← mul_assoc, ← sq, sq_eq_one_iff.mpr (hξ j), one_mul]

private lemma higher_mode_of_assumpInfExp {σ σ_star : ℝ → ℝ} {p_star : ℕ}
    (hinf : AssumpInfExp σ σ_star p_star) (hc : AssumpHermiteCoeff σ σ_star p_star)
    (hc_pos : AssumpPosInitCoeff σ σ_star p_star) :
    2 ≤ p_star ∧ ∃ q : ℕ, 3 ≤ q ∧ p_star ≤ q ∧ 0 < corrCoeff σ σ_star q := by
  rcases hinf.2 with hp3 | ⟨hp2, p, hp3, hp_ne⟩
  · exact ⟨by omega, p_star, hp3, le_rfl, hc_pos⟩
  · have hp_ge : p_star ≤ p := by
      by_contra hlt; push Not at hlt
      exact hp_ne (by simp [corrCoeff_apply, hinf.1.2.1 p (by omega) hlt])
    exact ⟨hp2, p, hp3, hp_ge, lt_of_le_of_ne (hc p hp_ge) hp_ne.symm⟩

private lemma summable_corr_of_assumpSeriesConvergence {σ σ_star : ℝ → ℝ} {p_star : ℕ}
    (hc : AssumpHermiteCoeff σ σ_star p_star) (hconv : AssumpSeriesConvergence σ σ_star p_star 1) :
    Summable fun r : ℕ ↦ corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) := by
  rw [assumpSeriesConvergence_iff] at hconv
  refine hconv.congr fun r ↦ ?_
  rw [Real.one_rpow, mul_one,
    abs_of_nonneg (mul_nonneg (hc _ (by omega)) (Nat.cast_nonneg (r + p_star)))]

/-- Coordinate directional convergence (`prop:dir-converge-app`, `rmk:rotational-sym`) directly
under `AssumpInfExp` (covering both $p^* \ge 3$ and $p^* = 2$ with a higher-order component). -/
theorem prop_dir_converge_app_of_assumpInfExp {k ℓ p_star : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    (∀ {σ σ_star : ℝ → ℝ} (_hinf : AssumpInfExp σ σ_star p_star)
        (_hc : AssumpHermiteCoeff σ σ_star p_star) (_hc_pos : AssumpPosInitCoeff σ σ_star p_star)
        (_hconv : AssumpSeriesConvergence σ σ_star p_star 1)
        {u₀ : Fin k → ℝ} (_hu₀_nn : ∀ j : Fin k, 0 ≤ u₀ j) (_hu₀_pos : 0 < u₀ ⟨0, by omega⟩)
        (_hu₀_tie : ∀ j : Fin k, j.val < ℓ → u₀ j = u₀ ⟨0, by omega⟩)
        (_hu₀_lt : ∀ j : Fin k, ℓ ≤ j.val → u₀ j < u₀ ⟨0, by omega⟩) {u : ℝ → Fin k → ℝ}
        (_hode : IsProjectedCorrODE 1 (corrCoeff σ σ_star) p_star u₀ u)
        (_hu_norm : ∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1),
      (∀ t ≥ (0 : ℝ), (∀ j : Fin k, j.val < ℓ → u t j = u t ⟨0, by omega⟩) ∧
        (∀ j : Fin k, ℓ ≤ j.val → 0 ≤ u t j ∧ u t j < u t ⟨0, by omega⟩)) ∧
      (∀ j : Fin k, j.val < ℓ → Tendsto (fun t ↦ u t j) atTop (𝓝 (1 / Real.sqrt (ℓ : ℝ)))) ∧
      (∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ u t j) atTop (𝓝 0))) ∧
    (∀ {σ σ_star : ℝ → ℝ} (_hinf : AssumpInfExp σ σ_star p_star)
        (_heven : Function.Even σ_star) (_hc : AssumpHermiteCoeff σ σ_star p_star)
        (_hc_pos : AssumpPosInitCoeff σ σ_star p_star)
        (_hconv : AssumpSeriesConvergence σ σ_star p_star 1)
        {u₀ : Fin k → ℝ} (_hu₀_ne : u₀ ⟨0, by omega⟩ ≠ 0)
        (_hu₀_tie : ∀ j : Fin k, j.val < ℓ → |u₀ j| = |u₀ ⟨0, by omega⟩|)
        (_hu₀_lt : ∀ j : Fin k, ℓ ≤ j.val → |u₀ j| < |u₀ ⟨0, by omega⟩|) {u : ℝ → Fin k → ℝ}
        (_hode : IsProjectedCorrODE 1 (corrCoeff σ σ_star) p_star u₀ u)
        (_hu_norm : ∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1),
      (∀ j : Fin k, j.val < ℓ →
        Tendsto (fun t ↦ u t j) atTop (𝓝 (Real.sign (u₀ j) / Real.sqrt (ℓ : ℝ)))) ∧
      (∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ u t j) atTop (𝓝 0))) := by
  refine ⟨?_, ?_⟩
  · intro σ σ_star hinf hc hc_pos hconv u₀ hu₀_nn hu₀_pos hu₀_tie hu₀_lt u hode hu_norm
    obtain ⟨hp2, q, hq3, hpq, hq_pos⟩ := higher_mode_of_assumpInfExp hinf hc hc_pos
    exact (prop_dir_converge_app_of_higher_mode hp2 hℓ1 hℓk).1 hq3 hpq hc hc_pos hq_pos
      (summable_corr_of_assumpSeriesConvergence hc hconv) hu₀_nn hu₀_pos hu₀_tie hu₀_lt hode
      hu_norm
  · intro σ σ_star hinf heven hc hc_pos hconv u₀ hu₀_ne hu₀_tie hu₀_lt u hode hu_norm
    obtain ⟨hp2, q, hq3, hpq, hq_pos⟩ := higher_mode_of_assumpInfExp hinf hc hc_pos
    exact (prop_dir_converge_app_of_higher_mode hp2 hℓ1 hℓk).2 hq3 hpq heven hc hc_pos hq_pos
      hconv hu₀_ne hu₀_tie hu₀_lt hode hu_norm

/-- **Proposition (`prop:dir-converge-app`, `eq:ordering`)**: global coordinate directional
convergence for the orthogonal projected ODE ($p^* \ge 3$) for both ordered non-negative
initializations ($u_j(t) \to 1 / \sqrt{\ell}$ or $0$) and general initializations under even
$\sigma^*$ ($u_j(t) \to \mathrm{sgn}(u_j(0)) / \sqrt{\ell}$ or $0$). -/
theorem prop_dir_converge_app {k ℓ p_star : ℕ} (hp : 3 ≤ p_star) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    (∀ {c : ℕ → ℝ} (_hc : ∀ p ≥ p_star, 0 ≤ c p) (_hc_pos : 0 < c p_star)
        (_hconv : Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ))
        {u₀ : Fin k → ℝ} (_hu₀_nn : ∀ j : Fin k, 0 ≤ u₀ j) (_hu₀_pos : 0 < u₀ ⟨0, by omega⟩)
        (_hu₀_tie : ∀ j : Fin k, j.val < ℓ → u₀ j = u₀ ⟨0, by omega⟩)
        (_hu₀_lt : ∀ j : Fin k, ℓ ≤ j.val → u₀ j < u₀ ⟨0, by omega⟩) {u : ℝ → Fin k → ℝ}
        (_hode : IsProjectedCorrODE 1 c p_star u₀ u)
        (_hu_norm : ∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1),
      (∀ t ≥ (0 : ℝ), (∀ j : Fin k, j.val < ℓ → u t j = u t ⟨0, by omega⟩) ∧
        (∀ j : Fin k, ℓ ≤ j.val → 0 ≤ u t j ∧ u t j < u t ⟨0, by omega⟩)) ∧
      (∀ j : Fin k, j.val < ℓ → Tendsto (fun t ↦ u t j) atTop (𝓝 (1 / Real.sqrt (ℓ : ℝ)))) ∧
      (∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ u t j) atTop (𝓝 0))) ∧
    (∀ {σ σ_star : ℝ → ℝ} (_heven : Function.Even σ_star) (_hc : AssumpHermiteCoeff σ σ_star p_star)
        (_hc_pos : AssumpPosInitCoeff σ σ_star p_star)
        (_hconv : AssumpSeriesConvergence σ σ_star p_star 1)
        {u₀ : Fin k → ℝ} (_hu₀_ne : u₀ ⟨0, by omega⟩ ≠ 0)
        (_hu₀_tie : ∀ j : Fin k, j.val < ℓ → |u₀ j| = |u₀ ⟨0, by omega⟩|)
        (_hu₀_lt : ∀ j : Fin k, ℓ ≤ j.val → |u₀ j| < |u₀ ⟨0, by omega⟩|) {u : ℝ → Fin k → ℝ}
        (_hode : IsProjectedCorrODE 1 (corrCoeff σ σ_star) p_star u₀ u)
        (_hu_norm : ∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1),
      (∀ j : Fin k, j.val < ℓ →
        Tendsto (fun t ↦ u t j) atTop (𝓝 (Real.sign (u₀ j) / Real.sqrt (ℓ : ℝ)))) ∧
      (∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ u t j) atTop (𝓝 0))) := by
  refine ⟨?_, ?_⟩
  · intro c hc hc_pos hconv u₀ hu₀_nn hu₀_pos hu₀_tie hu₀_lt u hode hu_norm
    exact (prop_dir_converge_app_of_higher_mode (by omega) hℓ1 hℓk).1 hp le_rfl hc hc_pos hc_pos
      hconv hu₀_nn hu₀_pos hu₀_tie hu₀_lt hode hu_norm
  · intro σ σ_star heven hc hc_pos hconv u₀ hu₀_ne hu₀_tie hu₀_lt u hode hu_norm
    exact (prop_dir_converge_app_of_higher_mode (by omega) hℓ1 hℓk).2 hp le_rfl heven hc hc_pos
      hc_pos hconv hu₀_ne hu₀_tie hu₀_lt hode hu_norm

section HilbertDirectional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_sq_projVec_le_norm_sq {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v) (w : E) :
    ∑ j : Fin k, ⟪v j, w⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 := by
  have h0 : 0 ≤ ‖w - ∑ j : Fin k, ⟪v j, w⟫_ℝ • v j‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_sq_sum_smul_orthonormal hv Finset.univ (fun j ↦ ⟪v j, w⟫_ℝ),
    inner_sum, Finset.sum_congr rfl fun j _ ↦ show ⟪w, ⟪v j, w⟫_ℝ • v j⟫_ℝ = ⟪v j, w⟫_ℝ ^ 2 by
      rw [real_inner_smul_right, real_inner_comm w, sq]] at h0; linarith

private lemma tendsto_of_norm_eq_one_of_tendsto_inner {k : ℕ} {v : Fin k → E}
    (hv : Orthonormal ℝ v) {I : Finset (Fin k)} (hI : I.Nonempty) {ξ : Fin k → ℝ}
    (hξ : ∀ j ∈ I, ξ j = 1 ∨ ξ j = -1) {w : ℝ → E} (hw : ∀ t ≥ (0 : ℝ), ‖w t‖ = 1)
    (hinner : ∀ j ∈ I, Tendsto (fun t ↦ ⟪v j, w t⟫_ℝ) atTop (𝓝 (ξ j / Real.sqrt (I.card : ℝ)))) :
    Tendsto w atTop (𝓝 ((Real.sqrt (I.card : ℝ))⁻¹ • ∑ j ∈ I, ξ j • v j)) := by
  let w_star : E := (Real.sqrt (I.card : ℝ))⁻¹ • ∑ j ∈ I, ξ j • v j
  have hw_star : ‖w_star‖ = 1 := norm_signed_subset_eq_one hv hI hξ
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  have hinner_tendsto : Tendsto (fun t ↦ ⟪w t, w_star⟫_ℝ) atTop (𝓝 1) := by
    have hm := (tendsto_finsetSum I fun j hj ↦ (by
      have hm := (hinner j hj).const_mul (ξ j)
      rwa [← mul_div_assoc, ← sq, sq_eq_one_iff.mpr (hξ j hj)] at hm :
        Tendsto (fun t ↦ ξ j * ⟪v j, w t⟫_ℝ) atTop
          (𝓝 (1 / Real.sqrt (I.card : ℝ))))).const_mul (Real.sqrt (I.card : ℝ))⁻¹
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, inv_mul_eq_div, div_div,
      ← sq, Real.sq_sqrt hcard_pos.le, div_self hcard_pos.ne'] at hm
    refine hm.congr fun t ↦ ?_; dsimp only [w_star]; rw [real_inner_smul_right, inner_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, real_inner_comm])
  have hsq_zero : Tendsto (fun t ↦ ‖w t - w_star‖ ^ 2) atTop (𝓝 0) := by
    have hlim := tendsto_const_nhds (x := (2 : ℝ)).sub (hinner_tendsto.const_mul 2)
    rw [mul_one, sub_self] at hlim
    exact hlim.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ by
      dsimp only; rw [norm_sub_sq_real, hw t ht, hw_star]; ring⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero
  rw [Function.comp_def, Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

private lemma hasGradientAt_dualSphereLoss_hilbert [CompleteSpace E] {k p_star : ℕ}
    {σ σ_star : ℝ → ℝ} {lam_max : ℝ} (hlam : 0 < lam_max)
    (hp : HasInformationExponent σ_star p_star)
    (hconv : AssumpSeriesConvergence σ σ_star p_star lam_max) (v : Fin k → E) (C : ℝ) {w : E}
    (hu : ∀ j : Fin k, |⟪v j, w⟫_ℝ| < Real.sqrt lam_max) :
    HasGradientAt (dualSphereLoss σ σ_star v C)
      (- ∑ j : Fin k, (∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        ⟪v j, w⟫_ℝ ^ (r + p_star - 1)) • v j) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g' : Fin k → ℝ := fun j ↦ ∑' r : ℕ,
    corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) * ⟪v j, w⟫_ℝ ^ (r + p_star - 1)
  have hterm : ∀ j : Fin k, HasFDerivAt (fun x : E ↦ dualActivation σ σ_star ⟪v j, x⟫_ℝ)
      ((g' j) • innerSL ℝ (v j)) w := fun j ↦
    ((hasDerivAt_dualActivation_shifted hlam hp hconv (hu j)).hasFDerivAt.comp w
      (innerSL ℝ (v j)).hasFDerivAt).congr_fderiv (by
        ext dx; simp only [ContinuousLinearMap.comp_apply, toSpanSingleton_apply, smul_apply,
          innerSL_apply_apply, smul_eq_mul]; dsimp only [g']; ring)
  have hsum : HasFDerivAt (fun x : E ↦ ∑ j : Fin k, dualActivation σ σ_star ⟪v j, x⟫_ℝ)
      (∑ j : Fin k, (g' j) • innerSL ℝ (v j)) w :=
    (HasFDerivAt.sum fun j _ ↦ hterm j).congr_of_eventuallyEq (Eventually.of_forall fun x ↦
      (Finset.sum_apply x Finset.univ (fun j y ↦ dualActivation σ σ_star ⟪v j, y⟫_ℝ)).symm)
  refine (((hasFDerivAt_const C w).sub hsum).congr_fderiv (zero_sub _)).congr_fderiv ?_
  ext dx; simp only [neg_apply, sum_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_neg_left, sum_inner, real_inner_smul_left,
    innerSL_apply_apply]; rfl

/-- Projection of `IsSphericalGradientFlow (dualSphereLoss σ σ_star v C)` onto `IsProjectedCorrODE`
on any real Hilbert space for orthonormal index vectors when `1 < lam_max`. -/
theorem isProjectedCorrODE_of_isSphericalGradientFlow_orthonormal [CompleteSpace E] {k p_star : ℕ}
    {σ σ_star : ℝ → ℝ} {lam_max : ℝ} (hlam : 1 < lam_max)
    (hp : HasInformationExponent σ_star p_star)
    (hconv : AssumpSeriesConvergence σ σ_star p_star lam_max) {v : Fin k → E}
    (hv : Orthonormal ℝ v) (C : ℝ) {w₀ : E} (hw₀ : ‖w₀‖ = 1) {w : ℝ → E}
    (hflow : IsSphericalGradientFlow (dualSphereLoss σ σ_star v C) w₀ w) :
    (∀ t ≥ (0 : ℝ), ‖w t‖ = 1) ∧ (∀ t ≥ (0 : ℝ), ∑ j : Fin k, projVec v (w t) j ^ 2 ≤ 1) ∧
    IsProjectedCorrODE 1 (corrCoeff σ σ_star) p_star (projVec v w₀) (fun t ↦ projVec v (w t)) := by
  have hp1 : 1 ≤ p_star := hp.1; have hlam0 : 0 < lam_max := by linarith
  have hsqrt1 : 1 < Real.sqrt lam_max := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hlam
  let R : ℝ := (1 + Real.sqrt lam_max) / 2
  have h1R : 1 < R := by dsimp [R]; linarith
  have hR_lt : R < Real.sqrt lam_max := by dsimp [R]; linarith
  have hsum_shift : Summable fun r : ℕ ↦ ‖corrCoeff σ σ_star (r + p_star) *
      ((r + p_star : ℕ) : ℝ)‖ * (Real.sqrt lam_max) ^ (r + p_star - 1) :=
    ((summable_deriv_of_assumpSeriesConvergence hlam0 hp hconv).comp_injective
      (add_left_injective p_star)).congr fun _ ↦ rfl
  have hsumm_pow1 : ∀ {x : ℝ}, |x| ≤ R → Summable fun r : ℕ ↦
      corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) * x ^ (r + p_star - 1) :=
    fun hx ↦ Summable.of_norm_bounded hsum_shift fun r ↦ by
      rw [norm_mul, norm_pow, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hx.trans hR_lt.le) _) (abs_nonneg _)
  let S_grad : ℝ := ∑' r : ℕ, ‖corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ)‖ *
    (Real.sqrt lam_max) ^ (r + p_star - 1)
  have hcont_w : ContinuousOn w (Set.Ici 0) := fun t ht ↦ (hflow.2 t ht).continuousWithinAt
  let f : ℝ → ℝ := fun t ↦ ⟪w t, w t⟫_ℝ - 1
  let f' : ℝ → ℝ := fun t ↦ 2 * ⟪w t, gradient (dualSphereLoss σ σ_star v C) (w t)⟫_ℝ * f t
  have hf_iff : ∀ t, f t = 0 ↔ ‖w t‖ = 1 := fun t ↦ by
    dsimp only [f]; rw [real_inner_self_eq_norm_sq, sub_eq_zero]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (w t)], fun h ↦ by rw [h, one_pow]⟩
  have hw_unit : ∀ T ≥ (0 : ℝ), ‖w T‖ = 1 := fun T hT ↦
    (hf_iff T).mp <| (sign_of_local_gronwall (f := f) (f' := f') hT
      (((hcont_w.inner hcont_w).sub continuousOn_const).mono Set.Icc_subset_Ici_self)
      fun t₀ ht₀ ht₀_0 ↦ by
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
          ((hcont_w.norm t₀ ht₀.1).eventually (Iio_mem_nhds (((hf_iff t₀).mp ht₀_0).symm ▸ h1R)))
        refine ⟨δ, hδ_pos, 2 * R * ((k : ℝ) * S_grad), fun s hs hd ↦ ?_⟩
        have hw_d := (hflow.2 s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        have hws_R : ‖w s‖ ≤ R := (hδ ⟨hd, hs.1.le⟩).le
        have hu_R : ∀ j : Fin k, |⟪v j, w s⟫_ℝ| ≤ R := fun j ↦
          (abs_real_inner_le_norm (v j) (w s)).trans (by rw [hv.1 j, one_mul]; exact hws_R)
        have hgrad_le : ‖gradient (dualSphereLoss σ σ_star v C) (w s)‖ ≤ (k : ℝ) * S_grad := by
          rw [(hasGradientAt_dualSphereLoss_hilbert hlam0 hp hconv v C
            (fun j ↦ (hu_R j).trans_lt hR_lt)).gradient, norm_neg]
          refine (norm_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
          rw [norm_smul, hv.1 j, mul_one]
          refine (norm_tsum_le_tsum_norm (hsumm_pow1 (hu_R j)).norm).trans
            (Summable.tsum_le_tsum (fun r ↦ ?_) (hsumm_pow1 (hu_R j)).norm hsum_shift)
          rw [norm_mul, norm_pow, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) ((hu_R j).trans hR_lt.le) _) (abs_nonneg _)
        refine ⟨((hw_d.inner (𝕜 := ℝ) hw_d).sub_const 1).congr_deriv (by
          dsimp only [f, f']
          rw [real_inner_comm (-(sphereProj (w s) _)) (w s), inner_neg_left, sphereProj_apply,
            inner_sub_left, real_inner_smul_left]
          simp_rw [real_inner_comm (gradient (dualSphereLoss σ σ_star v C) (w s)) (w s)]; ring),
          ?_⟩
        dsimp only [f']; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        linarith [abs_real_inner_le_norm (w s) (gradient (dualSphereLoss σ σ_star v C) (w s)),
          mul_le_mul hws_R hgrad_le (norm_nonneg _) (by positivity)]).1.mp
      ((hf_iff 0).mpr (by rw [hflow.1, hw₀]))
  have hu_norm : ∀ t ≥ (0 : ℝ), ∑ j : Fin k, projVec v (w t) j ^ 2 ≤ 1 := fun t ht ↦ by
    simpa [projVec_apply, hw_unit t ht] using sum_sq_projVec_le_norm_sq hv (w t)
  refine ⟨hw_unit, hu_norm, ⟨by ext j; simp [hflow.1], fun t ht ↦ ?_⟩⟩
  have hu_le1 : ∀ j' : Fin k, |⟪v j', w t⟫_ℝ| ≤ 1 := fun j' ↦
    (abs_real_inner_le_norm (v j') (w t)).trans_eq (by rw [hv.1 j', hw_unit t ht, mul_one])
  have hgrad := (hasGradientAt_dualSphereLoss_hilbert hlam0 hp hconv v C
    (fun j' ↦ (hu_le1 j').trans_lt hsqrt1)).gradient
  have hsumm_j' : ∀ j' : Fin k, Summable fun r : ℕ ↦ corrCoeff σ σ_star (r + p_star) *
      ((r + p_star : ℕ) : ℝ) * ⟪v j', w t⟫_ℝ ^ (r + p_star - 1) :=
    fun j' ↦ hsumm_pow1 ((hu_le1 j').trans h1R.le)
  have hsumm_pow : ∀ i : Fin k, Summable fun r : ℕ ↦ corrCoeff σ σ_star (r + p_star) *
      ((r + p_star : ℕ) : ℝ) * ⟪v i, w t⟫_ℝ ^ (r + p_star) := fun i ↦
    ((hsumm_j' i).mul_right ⟪v i, w t⟫_ℝ).congr fun r ↦ by
      rw [mul_assoc]; congr 1
      conv_rhs => rw [show r + p_star = (r + p_star - 1) + 1 by omega, pow_succ]
  have hcoord : ∀ j : Fin k, HasDerivWithinAt (fun s ↦ projVec v (w s) j)
      (corrForce 1 (corrCoeff σ σ_star) p_star (projVec v (w t)) j) (Set.Ici 0) t := fun j ↦ by
    refine ((innerSL ℝ (v j)).hasFDerivAt.comp_hasDerivWithinAt t (hflow.2 t ht)).congr_deriv ?_
    rw [innerSL_apply_apply, hgrad, sphereProj_apply, inner_neg_right, inner_sub_right,
      inner_neg_right, inner_neg_right, real_inner_smul_right,
      inner_sum_smul_orthonormal hv Finset.univ _ j,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ j) h), inner_sum]
    have hterm_i : ∀ i : Fin k, ⟪w t, (∑' r : ℕ, corrCoeff σ σ_star (r + p_star) *
          ((r + p_star : ℕ) : ℝ) * ⟪v i, w t⟫_ℝ ^ (r + p_star - 1)) • v i⟫_ℝ =
        ∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          ⟪v i, w t⟫_ℝ ^ (r + p_star) := fun i ↦ by
      rw [real_inner_smul_right, real_inner_comm (v i) (w t), ← tsum_mul_right]
      refine tsum_congr fun r ↦ ?_; rw [mul_assoc]; congr 1
      conv_rhs => rw [show r + p_star = (r + p_star - 1) + 1 by omega, pow_succ]
    have hsumm_w : Summable fun r : ℕ ↦ corrCoeff σ σ_star (r + p_star) *
        ((r + p_star : ℕ) : ℝ) * ∑ i : Fin k, ⟪v i, w t⟫_ℝ ^ (r + p_star) :=
      (summable_sum fun i (_ : i ∈ Finset.univ) ↦ hsumm_pow i).congr
        fun _ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [hterm_i]; rw [← Summable.tsum_finsetSum fun i _ ↦ hsumm_pow i,
      show (∑' r : ℕ, ∑ i : Fin k, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          ⟪v i, w t⟫_ℝ ^ (r + p_star)) =
        ∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          ∑ i : Fin k, ⟪v i, w t⟫_ℝ ^ (r + p_star) from
        tsum_congr fun _ ↦ (Finset.mul_sum _ _ _).symm, corrForce_orth_apply]
    set A_j := ∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
      ⟪v j, w t⟫_ℝ ^ (r + p_star - 1)
    set B := ∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
      ∑ i : Fin k, ⟪v i, w t⟫_ℝ ^ (r + p_star)
    rw [show -(-A_j - (-B) * ⟪v j, w t⟫_ℝ) = A_j - ⟪v j, w t⟫_ℝ * B by ring,
      ← tsum_mul_left, ← (hsumm_j' j).tsum_sub (hsumm_w.mul_left ⟪v j, w t⟫_ℝ)]
    exact tsum_congr fun _ ↦ by simp only [projVec_apply]; ring
  exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
    (hasFDerivWithinAt_pi.mpr fun j ↦ (hcoord j).hasFDerivWithinAt)

private lemma assumpSeriesConvergence_one_of_gt {σ σ_star : ℝ → ℝ} {p_star : ℕ} {lam_max : ℝ}
    (hlam : 1 < lam_max) (hconv : AssumpSeriesConvergence σ σ_star p_star lam_max) :
    AssumpSeriesConvergence σ σ_star p_star 1 := by
  rw [assumpSeriesConvergence_iff] at hconv ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) hconv
  rw [Real.one_rpow, mul_one]
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_rpow hlam.le (div_nonneg (by positivity) (by norm_num)))

/-- **Ambient Proposition (`prop:dir-converge`, `rmk:rotational-sym`) under `AssumpInfExp`**:
ambient unit-sphere directional convergence for orthonormal index vectors $v_1, \dots, v_k$
whenever `AssumpInfExp σ σ_star p_star` holds ($p^* \ge 3$, or $p^* = 2$ with a higher-order
mode $c_p \neq 0$ for some $p \ge 3$), covering both non-negative initializations for arbitrary
$\sigma^*$ and general initializations for even $\sigma^*$. -/
theorem prop_dir_converge_of_assumpInfExp [CompleteSpace E] {k ℓ p_star : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) (C : ℝ) {w₀ : E} (hw₀ : ‖w₀‖ = 1) :
    (∀ {σ σ_star : ℝ → ℝ} {lam_max : ℝ} (_hlam : 1 < lam_max)
        (_hinf : AssumpInfExp σ σ_star p_star) (_hc : AssumpHermiteCoeff σ σ_star p_star)
        (_hc_pos : AssumpPosInitCoeff σ σ_star p_star)
        (_hconv : AssumpSeriesConvergence σ σ_star p_star lam_max)
        (_hu₀_nn : ∀ j : Fin k, 0 ≤ ⟪v j, w₀⟫_ℝ) (_hu₀_pos : 0 < ⟪v ⟨0, by omega⟩, w₀⟫_ℝ)
        (_hu₀_tie : ∀ j : Fin k, j.val < ℓ → ⟪v j, w₀⟫_ℝ = ⟪v ⟨0, by omega⟩, w₀⟫_ℝ)
        (_hu₀_lt : ∀ j : Fin k, ℓ ≤ j.val → ⟪v j, w₀⟫_ℝ < ⟪v ⟨0, by omega⟩, w₀⟫_ℝ)
        {w : ℝ → E} (_hflow : IsSphericalGradientFlow (dualSphereLoss σ σ_star v C) w₀ w),
      (∀ j : Fin k, j.val < ℓ →
        Tendsto (fun t ↦ ⟪v j, w t⟫_ℝ) atTop (𝓝 (1 / Real.sqrt (ℓ : ℝ)))) ∧
      (∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ ⟪v j, w t⟫_ℝ) atTop (𝓝 0)) ∧
      Tendsto w atTop (𝓝 ((Real.sqrt (ℓ : ℝ))⁻¹ • ∑ j ∈ Finset.univ.filter (·.val < ℓ), v j))) ∧
    (∀ {σ σ_star : ℝ → ℝ} {lam_max : ℝ} (_hlam : 1 < lam_max)
        (_hinf : AssumpInfExp σ σ_star p_star) (_heven : Function.Even σ_star)
        (_hc : AssumpHermiteCoeff σ σ_star p_star) (_hc_pos : AssumpPosInitCoeff σ σ_star p_star)
        (_hconv : AssumpSeriesConvergence σ σ_star p_star lam_max)
        (_hu₀_ne : ⟪v ⟨0, by omega⟩, w₀⟫_ℝ ≠ 0)
        (_hu₀_tie : ∀ j : Fin k, j.val < ℓ → |⟪v j, w₀⟫_ℝ| = |⟪v ⟨0, by omega⟩, w₀⟫_ℝ|)
        (_hu₀_lt : ∀ j : Fin k, ℓ ≤ j.val → |⟪v j, w₀⟫_ℝ| < |⟪v ⟨0, by omega⟩, w₀⟫_ℝ|)
        {w : ℝ → E} (_hflow : IsSphericalGradientFlow (dualSphereLoss σ σ_star v C) w₀ w),
      (∀ j : Fin k, j.val < ℓ → Tendsto (fun t ↦ ⟪v j, w t⟫_ℝ) atTop
        (𝓝 (Real.sign ⟪v j, w₀⟫_ℝ / Real.sqrt (ℓ : ℝ)))) ∧
      (∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ ⟪v j, w t⟫_ℝ) atTop (𝓝 0)) ∧
      Tendsto w atTop (𝓝 ((Real.sqrt (ℓ : ℝ))⁻¹ •
        ∑ j ∈ Finset.univ.filter (·.val < ℓ), Real.sign ⟪v j, w₀⟫_ℝ • v j))) := by
  let S_lead : Finset (Fin k) := Finset.univ.filter (·.val < ℓ)
  have hS_ne : S_lead.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ1⟩⟩
  have hS_card : S_lead.card = ℓ := card_filter_val_lt hℓk
  refine ⟨?_, ?_⟩
  · intro σ σ_star lam_max hlam hinf hc hc_pos hconv hu₀_nn hu₀_pos hu₀_tie hu₀_lt w hflow
    have hproj := isProjectedCorrODE_of_isSphericalGradientFlow_orthonormal hlam hinf.1 hconv
      hv C hw₀ hflow
    have happ := (prop_dir_converge_app_of_assumpInfExp hℓ1 hℓk).1 hinf hc hc_pos
      (assumpSeriesConvergence_one_of_gt hlam hconv) hu₀_nn hu₀_pos hu₀_tie hu₀_lt
      hproj.2.2 hproj.2.1
    refine ⟨happ.2.1, happ.2.2, ?_⟩
    simpa [S_lead, hS_card] using tendsto_of_norm_eq_one_of_tendsto_inner hv hS_ne
      (ξ := fun _ ↦ 1) (fun _ _ ↦ Or.inl rfl) hproj.1
      (fun j hj ↦ by simpa [hS_card] using happ.2.1 j (Finset.mem_filter.mp hj).2)
  · intro σ σ_star lam_max hlam hinf heven hc hc_pos hconv hu₀_ne hu₀_tie hu₀_lt w hflow
    have hproj := isProjectedCorrODE_of_isSphericalGradientFlow_orthonormal hlam hinf.1 hconv
      hv C hw₀ hflow
    have happ := (prop_dir_converge_app_of_assumpInfExp hℓ1 hℓk).2 hinf heven hc hc_pos
      (assumpSeriesConvergence_one_of_gt hlam hconv) hu₀_ne hu₀_tie hu₀_lt hproj.2.2 hproj.2.1
    have hsgn_pm : ∀ j ∈ S_lead, Real.sign ⟪v j, w₀⟫_ℝ = 1 ∨ Real.sign ⟪v j, w₀⟫_ℝ = -1 :=
      fun j hj ↦ by
        have hj_ne : ⟪v j, w₀⟫_ℝ ≠ 0 := fun h0 ↦ hu₀_ne (abs_eq_zero.mp
          (by rw [← hu₀_tie j (Finset.mem_filter.mp hj).2, h0, abs_zero]))
        rcases lt_trichotomy ⟪v j, w₀⟫_ℝ 0 with hlt | h0 | hgt
        · exact Or.inr (Real.sign_of_neg hlt)
        · exact absurd h0 hj_ne
        · exact Or.inl (Real.sign_of_pos hgt)
    refine ⟨happ.1, happ.2, ?_⟩
    simpa [S_lead, hS_card] using tendsto_of_norm_eq_one_of_tendsto_inner hv hS_ne hsgn_pm hproj.1
      (fun j hj ↦ by simpa [hS_card] using happ.1 j (Finset.mem_filter.mp hj).2)

/-- **Proposition (`prop:dir-converge`)**: ambient directional convergence on the unit sphere for
orthonormal index vectors $v_1, \dots, v_k$ ($1 \le \ell \le k$, $p^* \ge 3$) in both the
single-Hermite case $\sigma^* = h_{p^*}$ and the general even-$\sigma^*$ case. -/
theorem prop_dir_converge [CompleteSpace E] {k ℓ p_star : ℕ} (hp : 3 ≤ p_star) (hℓ1 : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) (C : ℝ) {w₀ : E} (hw₀ : ‖w₀‖ = 1) :
    (∀ {σ : ℝ → ℝ} (_hc_pos : 0 < corrCoeff σ (normHermite p_star) p_star)
        (_hu₀_nn : ∀ j : Fin k, 0 ≤ ⟪v j, w₀⟫_ℝ) (_hu₀_pos : 0 < ⟪v ⟨0, by omega⟩, w₀⟫_ℝ)
        (_hu₀_tie : ∀ j : Fin k, j.val < ℓ → ⟪v j, w₀⟫_ℝ = ⟪v ⟨0, by omega⟩, w₀⟫_ℝ)
        (_hu₀_lt : ∀ j : Fin k, ℓ ≤ j.val → ⟪v j, w₀⟫_ℝ < ⟪v ⟨0, by omega⟩, w₀⟫_ℝ) {w : ℝ → E}
        (_hflow : IsSphericalGradientFlow (dualSphereLoss σ (normHermite p_star) v C) w₀ w),
      (∀ j : Fin k, j.val < ℓ →
        Tendsto (fun t ↦ ⟪v j, w t⟫_ℝ) atTop (𝓝 (1 / Real.sqrt (ℓ : ℝ)))) ∧
      (∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ ⟪v j, w t⟫_ℝ) atTop (𝓝 0)) ∧
      Tendsto w atTop (𝓝 ((Real.sqrt (ℓ : ℝ))⁻¹ • ∑ j ∈ Finset.univ.filter (·.val < ℓ), v j))) ∧
    (∀ {σ σ_star : ℝ → ℝ} {lam_max : ℝ} (_hlam : 1 < lam_max)
        (_hp_exp : HasInformationExponent σ_star p_star) (_heven : Function.Even σ_star)
        (_hc : AssumpHermiteCoeff σ σ_star p_star) (_hc_pos : AssumpPosInitCoeff σ σ_star p_star)
        (_hconv : AssumpSeriesConvergence σ σ_star p_star lam_max)
        (_hu₀_ne : ⟪v ⟨0, by omega⟩, w₀⟫_ℝ ≠ 0)
        (_hu₀_tie : ∀ j : Fin k, j.val < ℓ → |⟪v j, w₀⟫_ℝ| = |⟪v ⟨0, by omega⟩, w₀⟫_ℝ|)
        (_hu₀_lt : ∀ j : Fin k, ℓ ≤ j.val → |⟪v j, w₀⟫_ℝ| < |⟪v ⟨0, by omega⟩, w₀⟫_ℝ|)
        {w : ℝ → E} (_hflow : IsSphericalGradientFlow (dualSphereLoss σ σ_star v C) w₀ w),
      (∀ j : Fin k, j.val < ℓ → Tendsto (fun t ↦ ⟪v j, w t⟫_ℝ) atTop
        (𝓝 (Real.sign ⟪v j, w₀⟫_ℝ / Real.sqrt (ℓ : ℝ)))) ∧
      (∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ ⟪v j, w t⟫_ℝ) atTop (𝓝 0)) ∧
      Tendsto w atTop (𝓝 ((Real.sqrt (ℓ : ℝ))⁻¹ •
        ∑ j ∈ Finset.univ.filter (·.val < ℓ), Real.sign ⟪v j, w₀⟫_ℝ • v j))) := by
  refine ⟨fun {σ} hc_pos hu₀_nn hu₀_pos hu₀_tie hu₀_lt w hflow ↦ ?_,
    fun {σ σ_star lam_max} hlam hp_exp heven hc hc_pos hconv hu₀_ne hu₀_tie hu₀_lt w hflow ↦ ?_⟩
  · have hinf : AssumpInfExp σ (normHermite p_star) p_star :=
      ⟨hasInformationExponent_normHermite (by omega), Or.inl hp⟩
    have hc_nn : AssumpHermiteCoeff σ (normHermite p_star) p_star := fun p _ ↦ by
      by_cases heq : p = p_star <;>
        [exact heq ▸ hc_pos.le; simp [corrCoeff_apply, normHermiteCoeff_normHermite, Ne.symm heq]]
    have hconv2 : AssumpSeriesConvergence σ (normHermite p_star) p_star 2 := by
      rw [assumpSeriesConvergence_iff]
      exact summable_of_ne_finset_zero (s := {0}) fun r hr ↦ by simp [Finset.notMem_singleton.mp hr]
    exact (prop_dir_converge_of_assumpInfExp hℓ1 hℓk hv C hw₀).1 (by norm_num : (1 : ℝ) < 2)
      hinf hc_nn hc_pos hconv2 hu₀_nn hu₀_pos hu₀_tie hu₀_lt hflow
  · exact (prop_dir_converge_of_assumpInfExp hℓ1 hℓk hv C hw₀).2 hlam ⟨hp_exp, Or.inl hp⟩
      heven hc hc_pos hconv hu₀_ne hu₀_tie hu₀_lt hflow

end HilbertDirectional

end DirectionalConvergence

/-! ### Boundary Exponents $p^* = 2$ and $p^* = 1$ (`rmk:rotational-sym`, `rmk:linear-comp`) -/

section Remarks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Remark (`rmk:rotational-sym`)**:
1. When $p^* = 2$ and there is a higher-order symmetry-breaking component ($c_p > 0$ for some
   $p \ge 3$, yielding `AssumpInfExp σ σ_star 2`), directional convergence holds identically to
   `prop:dir-converge-app` and `prop:dir-converge` (for both non-negative initializations and even
   $\sigma^*$).
2. In the pure quadratic case $\sigma^* = h_2$, $L_{\mathrm{dual}}(w) = C - c_2 \|V^T w\|_2^2$,
   and every $w = \sum_{j=1}^k u_j v_j$ with $\|u\|_2 = 1$ is a unit spherical fixed point
   globally minimizing `dualSphereLoss` on the unit ball when $c_2 \ge 0$. -/
theorem rmk_rotational_sym {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v) (C : ℝ) :
    (∀ {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) {σ σ_star : ℝ → ℝ},
        HasInformationExponent σ_star 2 → AssumpPosInitCoeff σ σ_star 2 →
        AssumpHermiteCoeff σ σ_star 2 → (∃ p ≥ 3, corrCoeff σ σ_star p ≠ 0) →
        AssumpInfExp σ σ_star 2 ∧
        (AssumpSeriesConvergence σ σ_star 2 1 →
          (∀ {u₀ : Fin k → ℝ}, (∀ j : Fin k, 0 ≤ u₀ j) → 0 < u₀ ⟨0, by omega⟩ →
              (∀ j : Fin k, j.val < ℓ → u₀ j = u₀ ⟨0, by omega⟩) →
              (∀ j : Fin k, ℓ ≤ j.val → u₀ j < u₀ ⟨0, by omega⟩) →
              ∀ {u : ℝ → Fin k → ℝ}, IsProjectedCorrODE 1 (corrCoeff σ σ_star) 2 u₀ u →
              (∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1) →
            (∀ j : Fin k, j.val < ℓ → Tendsto (fun t ↦ u t j) atTop (𝓝 (1 / Real.sqrt (ℓ : ℝ)))) ∧
            (∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ u t j) atTop (𝓝 0))) ∧
          (Function.Even σ_star →
            ∀ {u₀ : Fin k → ℝ}, u₀ ⟨0, by omega⟩ ≠ 0 →
              (∀ j : Fin k, j.val < ℓ → |u₀ j| = |u₀ ⟨0, by omega⟩|) →
              (∀ j : Fin k, ℓ ≤ j.val → |u₀ j| < |u₀ ⟨0, by omega⟩|) →
              ∀ {u : ℝ → Fin k → ℝ}, IsProjectedCorrODE 1 (corrCoeff σ σ_star) 2 u₀ u →
              (∀ t ≥ (0 : ℝ), ∑ j : Fin k, u t j ^ 2 ≤ 1) →
            (∀ j : Fin k, j.val < ℓ → Tendsto (fun t ↦ u t j) atTop
              (𝓝 (Real.sign (u₀ j) / Real.sqrt (ℓ : ℝ)))) ∧
            (∀ j : Fin k, ℓ ≤ j.val → Tendsto (fun t ↦ u t j) atTop (𝓝 0)))) ∧
        (∀ {lam_max : ℝ}, 1 < lam_max → AssumpSeriesConvergence σ σ_star 2 lam_max →
          ∀ {w₀ : E}, ‖w₀‖ = 1 →
          ((∀ j : Fin k, 0 ≤ ⟪v j, w₀⟫_ℝ) → 0 < ⟪v ⟨0, by omega⟩, w₀⟫_ℝ →
              (∀ j : Fin k, j.val < ℓ → ⟪v j, w₀⟫_ℝ = ⟪v ⟨0, by omega⟩, w₀⟫_ℝ) →
              (∀ j : Fin k, ℓ ≤ j.val → ⟪v j, w₀⟫_ℝ < ⟪v ⟨0, by omega⟩, w₀⟫_ℝ) →
              ∀ {w : ℝ → E}, IsSphericalGradientFlow (dualSphereLoss σ σ_star v C) w₀ w →
            Tendsto w atTop
              (𝓝 ((Real.sqrt (ℓ : ℝ))⁻¹ • ∑ j ∈ Finset.univ.filter (·.val < ℓ), v j))) ∧
          (Function.Even σ_star → ⟪v ⟨0, by omega⟩, w₀⟫_ℝ ≠ 0 →
              (∀ j : Fin k, j.val < ℓ → |⟪v j, w₀⟫_ℝ| = |⟪v ⟨0, by omega⟩, w₀⟫_ℝ|) →
              (∀ j : Fin k, ℓ ≤ j.val → |⟪v j, w₀⟫_ℝ| < |⟪v ⟨0, by omega⟩, w₀⟫_ℝ|) →
              ∀ {w : ℝ → E}, IsSphericalGradientFlow (dualSphereLoss σ σ_star v C) w₀ w →
            Tendsto w atTop (𝓝 ((Real.sqrt (ℓ : ℝ))⁻¹ •
              ∑ j ∈ Finset.univ.filter (·.val < ℓ), Real.sign ⟪v j, w₀⟫_ℝ • v j))))) ∧
    (∀ (σ : ℝ → ℝ) (w : E), dualSphereLoss σ (normHermite 2) v C w =
      C - corrCoeff σ (normHermite 2) 2 * ∑ j : Fin k, projVec v w j ^ 2) ∧
    (∀ (σ : ℝ → ℝ) {u : Fin k → ℝ}, ∑ j : Fin k, u j ^ 2 = 1 →
      let w := ∑ j : Fin k, u j • v j
      ‖w‖ = 1 ∧ IsSphericalFixedPoint (dualSphereLoss σ (normHermite 2) v C) w ∧
      dualSphereLoss σ (normHermite 2) v C w = C - corrCoeff σ (normHermite 2) 2 ∧
      (0 ≤ corrCoeff σ (normHermite 2) 2 → ∀ w' : E, ‖w'‖ ≤ 1 →
        dualSphereLoss σ (normHermite 2) v C w ≤ dualSphereLoss σ (normHermite 2) v C w')) := by
  refine ⟨?_, fun σ w ↦ dualSphereLoss_normHermite_apply σ 2 v C w, fun σ {u} hu ↦ ?_⟩
  · intro ℓ hℓ1 hℓk σ σ_star hp2 hc_pos hc_nn hhigher
    have hinf : AssumpInfExp σ σ_star 2 := ⟨hp2, Or.inr ⟨le_rfl, hhigher⟩⟩
    refine ⟨hinf, fun hconv1 ↦ ⟨?_, ?_⟩, fun hlam hconv w₀ hw₀ ↦ ⟨?_, ?_⟩⟩
    · intro u₀ hu₀_nn hu₀_pos hu₀_tie hu₀_lt u hode hu_norm
      have happ := (prop_dir_converge_app_of_assumpInfExp hℓ1 hℓk).1 hinf hc_nn hc_pos hconv1
        hu₀_nn hu₀_pos hu₀_tie hu₀_lt hode hu_norm
      exact ⟨happ.2.1, happ.2.2⟩
    · intro heven u₀ hu₀_ne hu₀_tie hu₀_lt u hode hu_norm
      exact (prop_dir_converge_app_of_assumpInfExp hℓ1 hℓk).2 hinf heven hc_nn hc_pos hconv1
        hu₀_ne hu₀_tie hu₀_lt hode hu_norm
    · intro hu₀_nn hu₀_pos hu₀_tie hu₀_lt w hflow
      exact ((prop_dir_converge_of_assumpInfExp hℓ1 hℓk hv C hw₀).1 hlam hinf hc_nn hc_pos
        hconv hu₀_nn hu₀_pos hu₀_tie hu₀_lt hflow).2.2
    · intro heven hu₀_ne hu₀_tie hu₀_lt w hflow
      exact ((prop_dir_converge_of_assumpInfExp hℓ1 hℓk hv C hw₀).2 hlam hinf heven hc_nn hc_pos
        hconv hu₀_ne hu₀_tie hu₀_lt hflow).2.2
  · let w : E := ∑ j : Fin k, u j • v j
    have hw_norm : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 := by rw [norm_sq_sum_smul_orthonormal hv Finset.univ u, hu]
      nlinarith [norm_nonneg w]
    have hinner : ∀ j : Fin k, ⟪v j, w⟫_ℝ = u j :=
      fun j ↦ by simpa using inner_sum_smul_orthonormal hv Finset.univ u j
    have hfp : IsSphericalFixedPoint (dualSphereLoss σ (normHermite 2) v C) w := by
      rw [isSphericalFixedPoint_iff, gradient_dualSphereLoss_normHermite]; refine ⟨hw_norm, ?_⟩
      rw [show (∑ j : Fin k, ⟪v j, w⟫_ℝ ^ (2 - 1) • v j) = w from
        Finset.sum_congr rfl fun j _ ↦ by rw [show 2 - 1 = 1 by rfl, pow_one, hinner j],
        sphereProj_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hw_norm, one_pow,
        mul_one, sub_self]
    have hval : dualSphereLoss σ (normHermite 2) v C w = C - corrCoeff σ (normHermite 2) 2 := by
      rw [dualSphereLoss_normHermite_apply]; simp_rw [hinner]; rw [hu, mul_one]
    refine ⟨hw_norm, hfp, hval, fun hc₂ w' hw' ↦ ?_⟩
    rw [hval, dualSphereLoss_normHermite_apply]
    linarith [mul_le_of_le_one_right hc₂
      ((sum_sq_projVec_le_norm_sq hv w').trans (by nlinarith [norm_nonneg w']))]

/-- **Remark (`rmk:linear-comp`)**: for $p^* = 1$ ($\sigma^* = h_1$, $c_1 \neq 0$) and $k \ge 1$
linearly independent index vectors, any unit $w^\perp \in V^\perp$ has nonzero tangent gradient
$-c_1 \sum_{j=1}^k v_j$ (orthogonal to $w^\perp$) and is **not** a spherical fixed point. -/
theorem rmk_linear_comp {k : ℕ} (hk : 1 ≤ k) {σ : ℝ → ℝ}
    (hc₁ : corrCoeff σ (normHermite 1) 1 ≠ 0) {v : Fin k → E} (hv : LinearIndependent ℝ v)
    (C : ℝ) {w_perp : E} (hw : ‖w_perp‖ = 1) (horth : ∀ j : Fin k, ⟪v j, w_perp⟫_ℝ = 0) :
    gradient (dualSphereLoss σ (normHermite 1) v C) w_perp =
      (-corrCoeff σ (normHermite 1) 1) • ∑ j : Fin k, v j ∧
    gradient (dualSphereLoss σ (normHermite 1) v C) w_perp ≠ 0 ∧
    ⟪w_perp, gradient (dualSphereLoss σ (normHermite 1) v C) w_perp⟫_ℝ = 0 ∧
    ⟪w_perp, sphereProj w_perp (gradient (dualSphereLoss σ (normHermite 1) v C) w_perp)⟫_ℝ = 0 ∧
    sphereProj w_perp (gradient (dualSphereLoss σ (normHermite 1) v C) w_perp) ≠ 0 ∧
    ¬ IsSphericalFixedPoint (dualSphereLoss σ (normHermite 1) v C) w_perp := by
  let L := dualSphereLoss σ (normHermite 1) v C
  have hgrad : gradient L w_perp = (-corrCoeff σ (normHermite 1) 1) • ∑ j : Fin k, v j := by
    dsimp only [L]; rw [gradient_dualSphereLoss_normHermite, Nat.cast_one, mul_one]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by simp)
  have hgrad_ne : gradient L w_perp ≠ 0 := fun h0 ↦ by
    rw [hgrad] at h0
    have hsum0 : ∑ j : Fin k, (1 : ℝ) • v j = 0 := by
      simpa using (smul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hc₁)
    have h10 := Fintype.linearIndependent_iff.mp hv (fun _ ↦ (1 : ℝ)) hsum0 ⟨0, by omega⟩
    norm_num at h10
  have hinner0 : ⟪w_perp, gradient L w_perp⟫_ℝ = 0 := by
    rw [hgrad, real_inner_smul_right, inner_sum,
      Finset.sum_eq_zero fun j _ ↦ by rw [real_inner_comm, horth j], mul_zero]
  have hproj_orth : ⟪w_perp, sphereProj w_perp (gradient L w_perp)⟫_ℝ = 0 :=
    inner_self_sphereProj hw _
  have hproj_ne : sphereProj w_perp (gradient L w_perp) ≠ 0 := by
    rwa [sphereProj_apply, hinner0, zero_smul, sub_zero]
  exact ⟨hgrad, hgrad_ne, hinner0, hproj_orth, hproj_ne,
    fun hfp ↦ hproj_ne (isSphericalFixedPoint_iff.mp hfp).2⟩

end Remarks

end Papers.arxiv_2411_08798
