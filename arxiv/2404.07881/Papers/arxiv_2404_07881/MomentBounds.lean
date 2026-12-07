module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.NonAsymptoticFourier

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# General Moment Bounds for Improper Diagrams (`lem:improper-magnitude`)

Formalizes Appendix A.2 (`app-omitted-proofs.tex:64-102`) and Appendix A.3
(`app-scalars.tex:43-57`) of Jones and Pesenti, *"Fourier Analysis of Iterative Algorithms"*
(`arXiv:2404.07881v2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 2: General Moment Bounds (`lem:improper-magnitude`,
`lem:improper-magnitude-scalar`) -/

/-- Entry moment bound $M_k = \max(\mathbb{E}_\mu[|X|^k], \mathbb{E}_{\mu_0}[|X|^k])$ from
Lemma `lem:improper-magnitude` (`app-omitted-proofs.tex:70-74`). -/
@[expose] def wignerMomentBound (μ μ₀ : Measure ℝ) (k : ℕ) : ℝ :=
  max (∫ x : ℝ, |x| ^ k ∂μ) (∫ x : ℝ, |x| ^ k ∂μ₀)

theorem wignerMomentBound_eq (μ μ₀ : Measure ℝ) (k : ℕ) :
    wignerMomentBound μ μ₀ k = max (∫ x : ℝ, |x| ^ k ∂μ) (∫ x : ℝ, |x| ^ k ∂μ₀) := rfl

theorem wignerMomentBound_nonneg (μ μ₀ : Measure ℝ) (k : ℕ) :
    0 ≤ wignerMomentBound μ μ₀ k := by
  exact le_trans (integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) k) (le_max_left _ _)

private theorem integral_abs_pow_ge_one_of_sq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsub : IsSubgaussianDist μ) (hsq : ∫ x : ℝ, x ^ 2 ∂μ = 1) {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ ∫ x : ℝ, |x| ^ k ∂μ := by
  have h1 : ∀ x : ℝ, x ^ 2 ≤ (1 - 2 / (k : ℝ)) + (2 / (k : ℝ)) * |x| ^ k := by
    intro x
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hθ_nn : 0 ≤ 2 / (k : ℝ) := by positivity
    have h1θ_nn : 0 ≤ 1 - 2 / (k : ℝ) := by
      rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast hk
    have hsum : (1 - 2 / (k : ℝ)) + 2 / (k : ℝ) = 1 := by ring
    have ham := Real.geom_mean_le_arith_mean2_weighted h1θ_nn hθ_nn
      (zero_le_one : (0 : ℝ) ≤ 1) (pow_nonneg (abs_nonneg x) k) hsum
    have hlhs : (1 : ℝ) ^ (1 - 2 / (k : ℝ)) * (|x| ^ k) ^ (2 / (k : ℝ)) = x ^ 2 := by
      rw [Real.one_rpow, one_mul, ← Real.rpow_natCast |x| k, ← Real.rpow_mul (abs_nonneg x)]
      have hmul : (k : ℝ) * (2 / (k : ℝ)) = ((2 : ℕ) : ℝ) := by
        push_cast; field_simp [hk_pos.ne']
      rw [hmul, Real.rpow_natCast, sq_abs]
    linarith [ham]
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    simpa [sq_abs] using (hsub.2.choose_spec.2 2).1
  have hintk : Integrable (fun x : ℝ ↦ |x| ^ k) μ := (hsub.2.choose_spec.2 k).1
  have hint_rhs : Integrable (fun x : ℝ ↦ (1 - 2 / (k : ℝ)) + (2 / (k : ℝ)) * |x| ^ k) μ :=
    (integrable_const _).add (hintk.const_mul _)
  have hint_le := integral_mono hint2 hint_rhs h1
  rw [hsq, integral_add (integrable_const _) (hintk.const_mul _), integral_const,
    integral_const_mul, probReal_univ, one_smul] at hint_le
  have hθ_pos : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  nlinarith

private theorem wignerMomentBound_ge_one {μ μ₀ : Measure ℝ}
    (hsub : IsSubgaussianDist μ) (hsq : ∫ x : ℝ, x ^ 2 ∂μ = 1) {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ wignerMomentBound μ μ₀ k := by
  have : IsProbabilityMeasure μ := hsub.1
  exact (integral_abs_pow_ge_one_of_sq_one hsub hsq hk).trans (le_max_left _ _)

private theorem integral_abs_pow_le_wignerMomentBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ μ₀ : Measure ℝ} {n : ℕ} (_hn : 0 < n)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerMatrix P μ μ₀ n A)
    (e : Sym2 (Fin n)) (k : ℕ) :
    Integrable (fun ω ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k) P ∧
      ∫ ω, |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k ∂P ≤ wignerMomentBound μ μ₀ k := by
  have hmeas_e : Measurable (fun ω ↦ Real.sqrt (n : ℝ) * sym2Entry (A ω) e) := by
    induction e using Sym2.ind with | _ a b =>
    refine measurable_const.mul ?_
    have hfun : (fun ω ↦ sym2Entry (A ω) s(a, b)) = fun ω ↦ A ω a b := by
      ext ω; exact sym2Entry_eq_of_symm (hA.2.2.2.2.2.1 ω) a b
    rw [hfun]; exact hA.2.2.2.2.2.2.1 a b
  have hmap : Measure.map (fun ω ↦ Real.sqrt (n : ℝ) * sym2Entry (A ω) e) P = μ ∨
      Measure.map (fun ω ↦ Real.sqrt (n : ℝ) * sym2Entry (A ω) e) P = μ₀ := by
    induction e using Sym2.ind with | _ a b =>
    have hfun : (fun ω ↦ Real.sqrt (n : ℝ) * sym2Entry (A ω) s(a, b)) =
        fun ω ↦ Real.sqrt (n : ℝ) * A ω a b := by
      ext ω; rw [sym2Entry_eq_of_symm (hA.2.2.2.2.2.1 ω) a b]
    rw [hfun]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact Or.inl (hA.2.2.2.2.2.2.2.2.2 a b hlt)
    · exact Or.inr (hA.2.2.2.2.2.2.2.2.1 a)
    · have hsym : (fun ω ↦ Real.sqrt (n : ℝ) * A ω a b) =
          fun ω ↦ Real.sqrt (n : ℝ) * A ω b a := by
        ext ω; rw [hA.2.2.2.2.2.1 ω a b]
      rw [hsym]; exact Or.inl (hA.2.2.2.2.2.2.2.2.2 b a hgt)
  have hsub_or : ∀ ν, Measure.map (fun ω ↦ Real.sqrt (n : ℝ) * sym2Entry (A ω) e) P = ν →
      IsSubgaussianDist ν →
      Integrable (fun ω ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k) P ∧
        ∫ ω, |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k ∂P = ∫ x : ℝ, |x| ^ k ∂ν := by
    intro ν hν hsubν
    have hintν : Integrable (fun x : ℝ ↦ |x| ^ k) ν := (hsubν.2.choose_spec.2 k).1
    have hcomp : Integrable (fun ω ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k) P := by
      rw [← hν] at hintν
      exact hintν.comp_measurable hmeas_e
    have heq : ∫ ω, |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k ∂P = ∫ x : ℝ, |x| ^ k ∂ν := by
      rw [← hν, integral_map hmeas_e.aemeasurable (by fun_prop)]
    exact ⟨hcomp, heq⟩
  rcases hmap with hμ | hμ₀
  · obtain ⟨hint, heq⟩ := hsub_or μ hμ hA.2.1
    exact ⟨hint, heq ▸ le_max_left _ _⟩
  · obtain ⟨hint, heq⟩ := hsub_or μ₀ hμ₀ hA.2.2.1
    exact ⟨hint, heq ▸ le_max_right _ _⟩

/-- Bounding the expectation of a single monomial of $D$ scaled Wigner entries via AM–GM. -/
private theorem wigner_integral_prod_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerMatrix P μ μ₀ n A)
    (E : Multiset (Sym2 (Fin n))) :
    |∫ ω, (E.map (fun e ↦ sym2Entry (A ω) e)).prod ∂P| ≤
      wignerMomentBound μ μ₀ E.card * (n : ℝ) ^ (-(E.card : ℝ) / 2) := by
  have : IsProbabilityMeasure P := hA.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rcases Nat.eq_zero_or_pos E.card with h0 | hpos
  · have hE0 : E = 0 := Multiset.card_eq_zero.mp h0
    subst hE0
    simp only [Multiset.map_zero, Multiset.prod_zero, integral_const, probReal_univ, one_smul,
      abs_one, Multiset.card_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
    dsimp only [wignerMomentBound]
    have : IsProbabilityMeasure μ := hA.2.1.1
    simp only [pow_zero, integral_const, probReal_univ, one_smul, le_max_left]
  · let D := E.card
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hpos
    have hpt : ∀ ω, |(E.map (fun e ↦ sym2Entry (A ω) e)).prod| ≤
        (n : ℝ) ^ (-(D : ℝ) / 2) *
          ((D : ℝ)⁻¹ * (E.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)).sum) := by
      intro ω
      have hscale :
          |(E.map (fun e ↦ sym2Entry (A ω) e)).prod| =
            (n : ℝ) ^ (-(D : ℝ) / 2) *
              (E.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e|)).prod := by
        have h1 : (E.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e|)).prod =
            (Real.sqrt (n : ℝ)) ^ D * |(E.map (fun e ↦ sym2Entry (A ω) e)).prod| := by
          have habs : ∀ F : Multiset (Sym2 (Fin n)),
              |(F.map (fun e ↦ sym2Entry (A ω) e)).prod| =
              (F.map (fun e ↦ |sym2Entry (A ω) e|)).prod := fun F ↦ by
            induction F using Multiset.induction_on with
            | empty => simp
            | cons a s ih' => simp only [Multiset.map_cons, Multiset.prod_cons, abs_mul, ih']
          rw [habs E]
          have hmul : ∀ F : Multiset (Sym2 (Fin n)),
              (F.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e|)).prod =
              (F.map (fun _ ↦ Real.sqrt (n : ℝ))).prod *
                (F.map (fun e ↦ |sym2Entry (A ω) e|)).prod := fun F ↦ by
            induction F using Multiset.induction_on with
            | empty => simp
            | cons a s ih' =>
              rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
                Multiset.map_cons, Multiset.prod_cons, abs_mul, abs_of_pos hsq_pos, ih']
              ring
          rw [hmul E, Multiset.map_const', Multiset.prod_replicate]
        have hinv : (n : ℝ) ^ (-(D : ℝ) / 2) * (Real.sqrt (n : ℝ)) ^ D = 1 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_add hn_pos]
          have : -(D : ℝ) / 2 + 1 / 2 * (D : ℝ) = 0 := by ring
          rw [this, Real.rpow_zero]
        rw [h1, ← mul_assoc, hinv, one_mul]
      rw [hscale]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn_pos.le _)
      obtain ⟨L, rfl⟩ := Quotient.exists_rep E
      have hlen : L.length = D := rfl
      have hsum_w : ∑ j : Fin L.length, ((D : ℝ)⁻¹ : ℝ) = 1 := by
        simp [hlen, mul_inv_cancel₀ hD_pos.ne']
      have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin L.length ↦ (D : ℝ)⁻¹)
        (fun j : Fin L.length ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) (L.get j)| ^ D)
        (fun _ _ ↦ inv_nonneg.mpr hD_pos.le) hsum_w
        (fun j _ ↦ pow_nonneg (abs_nonneg _) D)
      have hlist_prod : ∀ (L' : List (Sym2 (Fin n))) (f : Sym2 (Fin n) → ℝ),
          (∏ j : Fin L'.length, f (L'.get j)) = (L'.map f).prod := fun L' f ↦ by
        induction L' with
        | nil => simp
        | cons a l ih' =>
          change (∏ j : Fin (l.length + 1), f ((a :: l).get j)) = _
          rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons, ← ih']
          rfl
      have hlist_sum : ∀ (L' : List (Sym2 (Fin n))) (f : Sym2 (Fin n) → ℝ),
          (∑ j : Fin L'.length, f (L'.get j)) = (L'.map f).sum := fun L' f ↦ by
        induction L' with
        | nil => simp
        | cons a l ih' =>
          change (∑ j : Fin (l.length + 1), f ((a :: l).get j)) = _
          rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih']
          rfl
      have hlhs : (∏ j : Fin L.length,
          (|Real.sqrt (n : ℝ) * sym2Entry (A ω) (L.get j)| ^ D) ^ (D : ℝ)⁻¹) =
          ((Multiset.ofList L).map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e|)).prod := by
        have hterm : ∀ j : Fin L.length,
            (|Real.sqrt (n : ℝ) * sym2Entry (A ω) (L.get j)| ^ D) ^ (D : ℝ)⁻¹ =
              |Real.sqrt (n : ℝ) * sym2Entry (A ω) (L.get j)| := fun j ↦ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hD_pos.ne',
            Real.rpow_one]
        simp_rw [hterm]
        exact hlist_prod L (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e|)
      have hrhs : (∑ j : Fin L.length,
          (D : ℝ)⁻¹ * |Real.sqrt (n : ℝ) * sym2Entry (A ω) (L.get j)| ^ D) =
          (D : ℝ)⁻¹ *
            ((Multiset.ofList L).map
              (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)).sum := by
        rw [← Finset.mul_sum]
        congr 1
        exact hlist_sum L (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)
      rw [hlhs, hrhs] at ham
      exact ham
    have hint_ms : ∀ F : Multiset (Sym2 (Fin n)),
        Integrable (fun ω ↦ (F.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)).sum) P ∧
        ∫ ω, (F.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)).sum ∂P =
          (F.map (fun e ↦ ∫ ω, |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D ∂P)).sum := by
      intro F
      induction F using Multiset.induction_on with
      | empty => exact ⟨by simp, by simp⟩
      | cons a s ih' =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have ha := (integral_abs_pow_le_wignerMomentBound hn hA a D).1
        refine ⟨ha.add ih'.1, ?_⟩
        rw [integral_add ha ih'.1, ih'.2]
    have hint_rhs : Integrable (fun ω ↦ (n : ℝ) ^ (-(D : ℝ) / 2) *
        ((D : ℝ)⁻¹ * (E.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)).sum)) P :=
      ((hint_ms E).1.const_mul _).const_mul _
    have hint_lhs : Integrable (fun ω ↦ |(E.map (fun e ↦ sym2Entry (A ω) e)).prod|) P := by
      have hmeas : AEStronglyMeasurable
          (fun ω ↦ (E.map (fun e ↦ sym2Entry (A ω) e)).prod) P := by
        clear hint_ms hint_rhs hpt hpos hD_pos D
        induction E using Multiset.induction_on with
        | empty =>
          simp only [Multiset.map_zero, Multiset.prod_zero]
          exact aestronglyMeasurable_const
        | cons a s ih' =>
          simp only [Multiset.map_cons, Multiset.prod_cons]
          have hma : Measurable (fun ω ↦ sym2Entry (A ω) a) := by
            induction a using Sym2.ind with | _ u v =>
            have hf : (fun ω ↦ sym2Entry (A ω) s(u, v)) = fun ω ↦ A ω u v := by
              ext ω; exact sym2Entry_eq_of_symm (hA.2.2.2.2.2.1 ω) u v
            rw [hf]; exact hA.2.2.2.2.2.2.1 u v
          exact hma.aestronglyMeasurable.mul ih'
      exact hint_rhs.mono' hmeas.norm (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt ω)
    calc |∫ ω, (E.map (fun e ↦ sym2Entry (A ω) e)).prod ∂P|
      _ ≤ ∫ ω, |(E.map (fun e ↦ sym2Entry (A ω) e)).prod| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (n : ℝ) ^ (-(D : ℝ) / 2) *
            ((D : ℝ)⁻¹ * (E.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)).sum) ∂P :=
          integral_mono hint_lhs hint_rhs hpt
      _ = (n : ℝ) ^ (-(D : ℝ) / 2) * ((D : ℝ)⁻¹ *
            (E.map (fun e ↦ ∫ ω, |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D ∂P)).sum) := by
          rw [integral_const_mul, integral_const_mul, (hint_ms E).2]
      _ ≤ (n : ℝ) ^ (-(D : ℝ) / 2) * ((D : ℝ)⁻¹ * ((D : ℝ) * wignerMomentBound μ μ₀ D)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hD_pos.le))
            (Real.rpow_nonneg hn_pos.le _)
          have hsum_le : ∀ F : Multiset (Sym2 (Fin n)),
              (F.map (fun e ↦ ∫ ω, |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D ∂P)).sum ≤
                (F.card : ℝ) * wignerMomentBound μ μ₀ D := fun F ↦ by
            induction F using Multiset.induction_on with
            | empty => simp
            | cons a s ih' =>
              simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
                Nat.cast_one]
              linarith [(integral_abs_pow_le_wignerMomentBound hn hA a D).2, ih']
          exact hsum_le E
      _ = wignerMomentBound μ μ₀ D * (n : ℝ) ^ (-(D : ℝ) / 2) := by
          rw [← mul_assoc ((D : ℝ)⁻¹) (D : ℝ) _, inv_mul_cancel₀ hD_pos.ne',
            one_mul, mul_comm]

/-- Monotonicity of $M_k$ when $M_K \ge 1$ ($0 \le D \le K$, $K \ge 2$). -/
private theorem wignerMomentBound_mono_of_le {μ μ₀ : Measure ℝ}
    (hsub : IsSubgaussianDist μ) (hsub₀ : IsSubgaussianDist μ₀)
    (hsq : ∫ x : ℝ, x ^ 2 ∂μ = 1) {D K : ℕ} (hDK : D ≤ K) (hK2 : 2 ≤ K) :
    wignerMomentBound μ μ₀ D ≤ wignerMomentBound μ μ₀ K := by
  have hMK : 1 ≤ wignerMomentBound μ μ₀ K := wignerMomentBound_ge_one hsub hsq hK2
  have hsingle : ∀ ν, IsSubgaussianDist ν →
      ∫ x : ℝ, |x| ^ D ∂ν ≤ max 1 (∫ x : ℝ, |x| ^ K ∂ν) := by
    intro ν hsubν
    have : IsProbabilityMeasure ν := hsubν.1
    rcases eq_or_ne D 0 with rfl | hD0
    · simp only [pow_zero, integral_const, probReal_univ, one_smul, le_max_left]
    · have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hθ_nn : 0 ≤ (D : ℝ) / (K : ℝ) := by positivity
      have h1θ_nn : 0 ≤ 1 - (D : ℝ) / (K : ℝ) := by
        rw [sub_nonneg, div_le_one hK_pos]; exact_mod_cast hDK
      have hpt : ∀ x : ℝ, |x| ^ D ≤ (1 - (D : ℝ) / (K : ℝ)) + ((D : ℝ) / (K : ℝ)) * |x| ^ K := by
        intro x
        have ham := Real.geom_mean_le_arith_mean2_weighted h1θ_nn hθ_nn
          (zero_le_one : (0 : ℝ) ≤ 1) (pow_nonneg (abs_nonneg x) K) (by ring)
        have hlhs : (1 : ℝ) ^ (1 - (D : ℝ) / (K : ℝ)) * (|x| ^ K) ^ ((D : ℝ) / (K : ℝ)) =
            |x| ^ D := by
          rw [Real.one_rpow, one_mul, ← Real.rpow_natCast |x| K, ← Real.rpow_mul (abs_nonneg x)]
          have hmul : (K : ℝ) * ((D : ℝ) / (K : ℝ)) = (D : ℝ) := by field_simp [hK_pos.ne']
          rw [hmul, Real.rpow_natCast]
        linarith [ham]
      have hintD : Integrable (fun x : ℝ ↦ |x| ^ D) ν := (hsubν.2.choose_spec.2 D).1
      have hintK : Integrable (fun x : ℝ ↦ |x| ^ K) ν := (hsubν.2.choose_spec.2 K).1
      have hint_rhs : Integrable (fun x : ℝ ↦
          (1 - (D : ℝ) / (K : ℝ)) + ((D : ℝ) / (K : ℝ)) * |x| ^ K) ν :=
        (integrable_const _).add (hintK.const_mul _)
      have hle := integral_mono hintD hint_rhs hpt
      rw [integral_add (integrable_const _) (hintK.const_mul _), integral_const,
        integral_const_mul, probReal_univ, one_smul] at hle
      have hmax : (1 - (D : ℝ) / (K : ℝ)) + (D : ℝ) / (K : ℝ) * ∫ x : ℝ, |x| ^ K ∂ν ≤
          (1 - (D : ℝ) / (K : ℝ)) * max 1 (∫ x : ℝ, |x| ^ K ∂ν) +
            (D : ℝ) / (K : ℝ) * max 1 (∫ x : ℝ, |x| ^ K ∂ν) := by
        have h1 := mul_le_mul_of_nonneg_left (le_max_left 1 (∫ x : ℝ, |x| ^ K ∂ν)) h1θ_nn
        have h2 := mul_le_mul_of_nonneg_left (le_max_right 1 (∫ x : ℝ, |x| ^ K ∂ν)) hθ_nn
        linarith
      linarith
  dsimp only [wignerMomentBound]
  refine max_le ?_ ?_
  · exact (hsingle μ hsub).trans (max_le hMK (le_max_left _ _))
  · exact (hsingle μ₀ hsub₀).trans (max_le hMK (le_max_right _ _))

/-- Bounding the expectation of a single mixed edge-multiset product (with `edges1` and `edges2`)
by $2^{|E_2|} M_{|E_1| + 2|E_2|} n^{-(|E_1| + 2|E_2|)/2}$. -/
theorem wigner_integral_mixed_multiset_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerMatrix P μ μ₀ n A)
    (E₁ E₂ : Multiset (Sym2 (Fin n))) :
    |∫ ω, (E₁.map (fun e ↦ sym2Entry (A ω) e)).prod *
      (E₂.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod ∂P| ≤
      2 ^ E₂.card * wignerMomentBound μ μ₀ (E₁.card + 2 * E₂.card) *
        (n : ℝ) ^ (-((E₁.card + 2 * E₂.card : ℕ) : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  suffices hgen : ∀ (F₁ F₂ : Multiset (Sym2 (Fin n))) (K : ℕ),
      F₁.card + 2 * F₂.card ≤ K → (F₁.card + 2 * F₂.card = K ∨ 2 ≤ K) →
      |∫ ω, (F₁.map (fun e ↦ sym2Entry (A ω) e)).prod *
        (F₂.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod ∂P| ≤
        2 ^ F₂.card * wignerMomentBound μ μ₀ K *
          (n : ℝ) ^ (-((F₁.card + 2 * F₂.card : ℕ) : ℝ) / 2) from
    hgen E₁ E₂ (E₁.card + 2 * E₂.card) le_rfl (Or.inl rfl)
  intro F₁ F₂
  induction F₂ using Multiset.induction_on generalizing F₁ with
  | empty =>
    intro K hle hK
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.card_zero, mul_zero,
      add_zero, pow_zero, one_mul]
    have h1 := wigner_integral_prod_abs_le hn hA F₁
    rcases hK with hEq | hK2
    · rw [Multiset.card_zero, mul_zero, add_zero] at hEq
      subst hEq
      exact h1
    · exact h1.trans (mul_le_mul_of_nonneg_right
        (wignerMomentBound_mono_of_le hA.2.1 hA.2.2.1 hA.2.2.2.2.1 hle hK2)
        (Real.rpow_nonneg hn_pos.le _))
  | cons a s ih =>
    intro K hle _hK
    have hK2 : 2 ≤ K := by
      have hc : 1 ≤ (a ::ₘ s).card := by simp
      omega
    have hsplit_fun :
        (fun ω ↦ (F₁.map (fun e ↦ sym2Entry (A ω) e)).prod *
          ((a ::ₘ s).map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod) =
        fun ω ↦
          ((a ::ₘ a ::ₘ F₁).map (fun e ↦ sym2Entry (A ω) e)).prod *
            (s.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod -
          (n : ℝ)⁻¹ * ((F₁.map (fun e ↦ sym2Entry (A ω) e)).prod *
            (s.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod) := by
      ext ω
      simp only [Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [hsplit_fun]
    have hint_a : Integrable (fun ω ↦
        ((a ::ₘ a ::ₘ F₁).map (fun e ↦ sym2Entry (A ω) e)).prod *
          (s.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod) P :=
      wigner_integrable_multiset_prod hn hA (a ::ₘ a ::ₘ F₁) s
    have hint_b : Integrable (fun ω ↦
        (F₁.map (fun e ↦ sym2Entry (A ω) e)).prod *
          (s.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod) P :=
      wigner_integrable_multiset_prod hn hA F₁ s
    rw [integral_sub hint_a (hint_b.const_mul _), integral_const_mul]
    have htri := abs_sub
      (∫ ω, ((a ::ₘ a ::ₘ F₁).map (fun e ↦ sym2Entry (A ω) e)).prod *
        (s.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod ∂P)
      ((n : ℝ)⁻¹ * ∫ ω, (F₁.map (fun e ↦ sym2Entry (A ω) e)).prod *
        (s.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod ∂P)
    have hdeg1 : (a ::ₘ a ::ₘ F₁).card + 2 * s.card = F₁.card + 2 * (a ::ₘ s).card := by
      simp only [Multiset.card_cons]; omega
    have hdeg2 : (F₁.card + 2 * s.card : ℕ) + 2 = F₁.card + 2 * (a ::ₘ s).card := by
      simp only [Multiset.card_cons]; omega
    have hih1 := ih (a ::ₘ a ::ₘ F₁) K (by omega) (Or.inr hK2)
    have hih2 := ih F₁ K (by omega) (Or.inr hK2)
    rw [hdeg1] at hih1
    have hinv_pow : (n : ℝ)⁻¹ * (n : ℝ) ^ (-((F₁.card + 2 * s.card : ℕ) : ℝ) / 2) =
        (n : ℝ) ^ (-((F₁.card + 2 * (a ::ₘ s).card : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
      congr 1
      have : ((F₁.card + 2 * (a ::ₘ s).card : ℕ) : ℝ) =
          ((F₁.card + 2 * s.card : ℕ) : ℝ) + 2 := by exact_mod_cast hdeg2.symm
      linarith
    have hterm2 : |(n : ℝ)⁻¹ * ∫ ω, (F₁.map (fun e ↦ sym2Entry (A ω) e)).prod *
        (s.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod ∂P| ≤
        2 ^ s.card * wignerMomentBound μ μ₀ K *
          (n : ℝ) ^ (-((F₁.card + 2 * (a ::ₘ s).card : ℕ) : ℝ) / 2) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      calc (n : ℝ)⁻¹ * |∫ ω, (F₁.map (fun e ↦ sym2Entry (A ω) e)).prod *
              (s.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod ∂P|
        _ ≤ (n : ℝ)⁻¹ * (2 ^ s.card * wignerMomentBound μ μ₀ K *
              (n : ℝ) ^ (-((F₁.card + 2 * s.card : ℕ) : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hih2 (inv_nonneg.mpr hn_pos.le)
        _ = 2 ^ s.card * wignerMomentBound μ μ₀ K *
              ((n : ℝ)⁻¹ * (n : ℝ) ^ (-((F₁.card + 2 * s.card : ℕ) : ℝ) / 2)) := by ring
        _ = 2 ^ s.card * wignerMomentBound μ μ₀ K *
              (n : ℝ) ^ (-((F₁.card + 2 * (a ::ₘ s).card : ℕ) : ℝ) / 2) := by rw [hinv_pow]
    have hpow2 : (2 : ℝ) ^ (a ::ₘ s).card = 2 ^ s.card + 2 ^ s.card := by
      simp only [Multiset.card_cons, pow_succ]; ring
    rw [hpow2]; linarith [htri, hih1, hterm2]

/-- **General moment bound for improper/edge-labeled vector diagrams** (`app-omitted-proofs.tex`,
Lemma `lem:improper-magnitude`):
$$|\mathbb{E}[Z_{\alpha, i}^q]| \le M_{q |E(\alpha)|} 2^{q |E(\alpha)|}
(q |V(\alpha)|)^{q |V(\alpha)|} n^{\frac{q}{2}(|V(\alpha)| - 1 - |E(\alpha)| + |I(\alpha)|)}\,.$$
-/
theorem vectorDiagram_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (α : VectorDiagram) (q : ℕ) (i : Fin n) :
    |∫ ω, (α.evalVector (A ω) i) ^ q ∂P| ≤
      wignerMomentBound μ μ₀ (q * α.edgeWeight) *
        (2 : ℝ) ^ (q * α.edgeWeight) *
        ((q * (α.numNonRoot + 1) : ℕ) : ℝ) ^ (q * (α.numNonRoot + 1)) *
        (n : ℝ) ^ ((q : ℝ) / 2 *
          ((α.numNonRoot : ℝ) - (α.edgeWeight : ℝ) + (α.isolatedSet.card : ℝ))) := by
  classical
  have : IsProbabilityMeasure P := hA.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [pow_zero, integral_const, probReal_univ, one_smul, abs_one, zero_mul, Nat.cast_zero,
      zero_div, Real.rpow_zero, mul_one]
    dsimp only [wignerMomentBound]
    have : IsProbabilityMeasure μ := hA.2.1.1
    simp only [pow_zero, integral_const, probReal_univ, one_smul, le_max_left]
  -- Expand Z_{α, i}^q as a sum over q-tuples of root-fixing embeddings
  let Emb := { φ : Fin (α.numNonRoot + 1) ↪ Fin n // φ 0 = i }
  let E1Of (Φ : Fin q → Emb) : Multiset (Sym2 (Fin n)) :=
    ∑ p : Fin q, α.edges1.map (Sym2.map (Φ p).1)
  let E2Of (Φ : Fin q → Emb) : Multiset (Sym2 (Fin n)) :=
    ∑ p : Fin q, α.edges2.map (Sym2.map (Φ p).1)
  let term (Φ : Fin q → Emb) (ω : Ω) : ℝ :=
    ((E1Of Φ).map (fun e ↦ sym2Entry (A ω) e)).prod *
    ((E2Of Φ).map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod
  have hrew_pow : ∀ ω, (α.evalVector (A ω) i) ^ q = ∑ Φ : Fin q → Emb, term Φ ω := by
    intro ω
    simp only [VectorDiagram.evalVector_eq]
    have hcoe : (∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i),
        (α.edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry (A ω) (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod) =
      ∑ φ : Emb,
        (α.edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ.1))).prod *
        (α.edges2.map (fun e ↦ sym2Entry (A ω) (e.map φ.1) ^ 2 - (n : ℝ)⁻¹)).prod := by
      rw [← Finset.sum_coe_sort]
      refine Fintype.sum_equiv
        { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, (Finset.mem_filter.mp hφ).2⟩
          invFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ fun _ ↦ rfl
    rw [hcoe]
    conv_lhs => rw [← Finset.card_fin q, ← Finset.prod_const (s := (Finset.univ : Finset (Fin q)))]
    change (∏ _ : Fin q, _) = ∑ Φ : Fin q → Emb, term Φ ω
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    dsimp only [term, E1Of, E2Of]
    have hms_map : ∀ (f : Fin q → Multiset (Sym2 (Fin n))) (g : Sym2 (Fin n) → ℝ),
        ((∑ p : Fin q, f p).map g).prod = ∏ p : Fin q, ((f p).map g).prod := fun f g ↦ by
      have h : ∀ s : Finset (Fin q),
          ((∑ p ∈ s, f p).map g).prod = ∏ p ∈ s, ((f p).map g).prod := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add,
            Multiset.prod_add, ih]
      exact h Finset.univ
    rw [hms_map, hms_map]
    congr 1
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Multiset.map_map]; rfl
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Multiset.map_map]; rfl
  have hint_term : ∀ Φ : Fin q → Emb, Integrable (term Φ) P := by
    intro Φ
    exact wigner_integrable_multiset_prod hn hA (E1Of Φ) (E2Of Φ)
  simp_rw [hrew_pow]
  rw [integral_finsetSum Finset.univ (fun Φ _ ↦ hint_term Φ)]
  -- Restrict sum to tuples with nonzero expectation
  let NZ := Finset.univ.filter (fun Φ : Fin q → Emb ↦ ∫ ω, term Φ ω ∂P ≠ 0)
  have hsum_nz : ∑ Φ : Fin q → Emb, ∫ ω, term Φ ω ∂P = ∑ Φ ∈ NZ, ∫ ω, term Φ ω ∂P := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun Φ _ hnot ↦ ?_
    simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    exact hnot
  rw [hsum_nz]
  -- Bound each nonzero term's expectation
  have hterm_le : ∀ Φ ∈ NZ, |∫ ω, term Φ ω ∂P| ≤
      wignerMomentBound μ μ₀ (q * α.edgeWeight) * (2 : ℝ) ^ (q * α.edgeWeight) *
        (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) := by
    intro Φ _
    have h1 := wigner_integral_mixed_multiset_le hn hA (E1Of Φ) (E2Of Φ)
    have hc1 : (E1Of Φ).card = q * α.edges1.card := by
      dsimp only [E1Of]
      have : ∀ s : Finset (Fin q),
          (∑ p ∈ s, α.edges1.map (Sym2.map (Φ p).1)).card = s.card * α.edges1.card := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Multiset.card_add, Multiset.card_map, ih,
            Finset.card_insert_of_notMem ha]; ring
      simp [this Finset.univ]
    have hc2 : (E2Of Φ).card = q * α.edges2.card := by
      dsimp only [E2Of]
      have : ∀ s : Finset (Fin q),
          (∑ p ∈ s, α.edges2.map (Sym2.map (Φ p).1)).card = s.card * α.edges2.card := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Multiset.card_add, Multiset.card_map, ih,
            Finset.card_insert_of_notMem ha]; ring
      simp [this Finset.univ]
    have hdeg : (E1Of Φ).card + 2 * (E2Of Φ).card = q * α.edgeWeight := by
      rw [hc1, hc2]; dsimp only [VectorDiagram.edgeWeight_eq]; ring
    have h2le : (2 : ℝ) ^ (E2Of Φ).card ≤ (2 : ℝ) ^ (q * α.edgeWeight) := by
      have : (E2Of Φ).card ≤ q * α.edgeWeight := by
        rw [hc2]; dsimp only [VectorDiagram.edgeWeight_eq]; nlinarith
      exact pow_le_pow_right₀ (by norm_num) this
    rw [hdeg] at h1
    have hexp : -((q * α.edgeWeight : ℕ) : ℝ) / 2 = -(q : ℝ) / 2 * (α.edgeWeight : ℝ) := by
      push_cast; ring
    rw [hexp] at h1
    calc |∫ ω, term Φ ω ∂P|
      _ ≤ 2 ^ (E2Of Φ).card * wignerMomentBound μ μ₀ (q * α.edgeWeight) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) := h1
      _ ≤ 2 ^ (q * α.edgeWeight) * wignerMomentBound μ μ₀ (q * α.edgeWeight) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2le (wignerMomentBound_nonneg _ _ _))
            (Real.rpow_nonneg hn_pos.le _)
      _ = wignerMomentBound μ μ₀ (q * α.edgeWeight) * (2 : ℝ) ^ (q * α.edgeWeight) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) := by ring
  -- Bound the cardinality of NZ by counting distinct non-root image vertices
  let M : ℕ := (q * (α.numNonRoot + α.isolatedSet.card)) / 2
  have hM_le : M ≤ q * (α.numNonRoot + 1) := by
    have hiso_le : α.isolatedSet.card ≤ α.numNonRoot := by
      have hsub : α.isolatedSet ⊆ Finset.univ.erase 0 := fun v hv ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.1, Finset.mem_univ v⟩
      calc α.isolatedSet.card ≤ (Finset.univ.erase (0 : Fin (α.numNonRoot + 1))).card :=
            Finset.card_le_card hsub
        _ = α.numNonRoot := by simp
    have hmul : q * (α.numNonRoot + α.isolatedSet.card) ≤ 2 * (q * (α.numNonRoot + 1)) := by
      nlinarith
    exact (Nat.div_le_div_right hmul).trans_eq (by simp)
  have himg_le : ∀ Φ ∈ NZ,
      (Finset.univ.filter (fun x : Fin n ↦ x ≠ i ∧ ∃ p : Fin q, ∃ u : Fin (α.numNonRoot + 1),
        u ≠ 0 ∧ (Φ p).1 u = x)).card ≤ M := by
    intro Φ hΦ
    have hne0 : ∫ ω, term Φ ω ∂P ≠ 0 := (Finset.mem_filter.mp hΦ).2
    -- Every off-diagonal edge in E1Of + E2Of has count ≥ 2
    have hedge_ge2 : ∀ e : Sym2 (Fin n), ¬ e.IsDiag → e ∈ E1Of Φ + E2Of Φ →
        2 ≤ (E1Of Φ + E2Of Φ).count e := by
      intro e hnd hmem
      by_contra hlt
      have hcnt1 : (E1Of Φ + E2Of Φ).count e = 1 := by
        have hpos : 0 < (E1Of Φ + E2Of Φ).count e := Multiset.count_pos.mpr hmem
        omega
      rw [Multiset.count_add] at hcnt1
      have hzero : ∫ ω, term Φ ω ∂P = 0 := by
        dsimp only [term]
        exact wigner_integral_multiset_eq_zero_of_lone_edge hn hA (E1Of Φ) (E2Of Φ)
          ⟨e, hnd, by omega⟩
      exact hne0 hzero
    let U := Finset.univ.filter (fun x : Fin n ↦ x ≠ i ∧ ∃ p : Fin q, ∃ u : Fin (α.numNonRoot + 1),
      u ≠ 0 ∧ (Φ p).1 u = x)
    let Pairs := Finset.univ.filter (fun pu : Fin q × Fin (α.numNonRoot + 1) ↦ pu.2 ≠ 0)
    have hPairs_card : Pairs.card = q * α.numNonRoot := by
      have heq : Pairs = (Finset.univ : Finset (Fin q)) ×ˢ
          (Finset.univ.erase (0 : Fin (α.numNonRoot + 1))) := by
        ext ⟨p, u⟩; simp [Pairs]
      rw [heq, Finset.card_product, Finset.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin, Nat.add_sub_cancel]
    let fiber (x : Fin n) := Pairs.filter (fun pu ↦ (Φ pu.1).1 pu.2 = x)
    have hsum_fib : ∑ x ∈ U, (fiber x).card = q * α.numNonRoot := by
      rw [← hPairs_card]
      have hsf := Finset.sum_card_fiberwise_eq_card_filter (s := Pairs) (t := U)
        (g := fun pu ↦ (Φ pu.1).1 pu.2)
      have hall : Pairs.filter (fun pu ↦ (Φ pu.1).1 pu.2 ∈ U) = Pairs := by
        refine Finset.filter_true_of_mem fun ⟨p, u⟩ hpu ↦ ?_
        have hu0 : u ≠ 0 := (Finset.mem_filter.mp hpu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, p, u, hu0, rfl⟩
        intro hEq
        exact hu0 ((Φ p).1.injective (hEq.trans (Φ p).2.symm))
      rw [hall] at hsf
      exact hsf
    -- Every x ∈ U with (fiber x).card = 1 must have its unique preimage u ∈ α.isolatedSet
    let U1 := U.filter (fun x ↦ (fiber x).card = 1)
    let U2 := U.filter (fun x ↦ 2 ≤ (fiber x).card)
    have hU_card : U.card = U1.card + U2.card := by
      have hdisj : Disjoint U1 U2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hunion : U1 ∪ U2 = U := by
        ext x; simp only [U1, U2, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
        obtain ⟨_, p, u, hu0, hEq⟩ := (Finset.mem_filter.mp hx).2
        have hpos : 0 < (fiber x).card :=
          Finset.card_pos.mpr ⟨(p, u), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩, hEq⟩⟩
        by_cases h1 : (fiber x).card = 1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, by omega⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hU1_le : U1.card ≤ q * α.isolatedSet.card := by
      have hcard_iso : ((Finset.univ : Finset (Fin q)) ×ˢ α.isolatedSet).card =
          q * α.isolatedSet.card := by
        rw [Finset.card_product, Finset.card_fin]
      rw [← hcard_iso]
      have hmap_sub : U1 ⊆ ((Finset.univ : Finset (Fin q)) ×ˢ α.isolatedSet).image
          (fun pu : Fin q × Fin (α.numNonRoot + 1) ↦ (Φ pu.1).1 pu.2) := by
        intro x hx
        obtain ⟨hxU, hfib1⟩ := Finset.mem_filter.mp hx
        obtain ⟨⟨p, u⟩, hpu_mem⟩ := Finset.card_pos.mp (by omega : 0 < (fiber x).card)
        have hu0 : u ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpu_mem).1).2
        have hpu_eq : (Φ p).1 u = x := (Finset.mem_filter.mp hpu_mem).2
        refine Finset.mem_image.mpr ⟨(p, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, hpu_eq⟩
        simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hu0, fun e he hume ↦ ?_⟩
        by_cases hdiag : e.IsDiag
        · exact Or.inl hdiag
        · right
          by_contra hlt2
          have hcnt_a : α.allEdges.count e = 1 := by
            have := Multiset.count_pos.mpr he; omega
          have hnd_img : ¬ (e.map (Φ p).1).IsDiag := by
            rw [sym2_isDiag_map_iff (Φ p).1.injective]; exact hdiag
          have hmem_img : e.map (Φ p).1 ∈ E1Of Φ + E2Of Φ := by
            have hall_eq : E1Of Φ + E2Of Φ = ∑ r : Fin q, α.allEdges.map (Sym2.map (Φ r).1) := by
              dsimp only [E1Of, E2Of, VectorDiagram.allEdges_eq]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ (Multiset.map_add _ _ _).symm
            rw [hall_eq]
            have hle_s : α.allEdges.map (Sym2.map (Φ p).1) ≤
                ∑ r : Fin q, α.allEdges.map (Sym2.map (Φ r).1) :=
              Finset.single_le_sum (f := fun r ↦ α.allEdges.map (Sym2.map (Φ r).1))
                (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ p)
            exact Multiset.subset_of_le hle_s (Multiset.mem_map_of_mem _ he)
          have hge2 := hedge_ge2 (e.map (Φ p).1) hnd_img hmem_img
          -- Count in p-th summand is 1, so there must be p' ≠ p containing e.map (Φ p)
          have hsum_cnt : (E1Of Φ + E2Of Φ).count (e.map (Φ p).1) =
              ∑ r : Fin q, (α.allEdges.map (Sym2.map (Φ r).1)).count (e.map (Φ p).1) := by
            have hall_eq : E1Of Φ + E2Of Φ = ∑ r : Fin q, α.allEdges.map (Sym2.map (Φ r).1) := by
              dsimp only [E1Of, E2Of, VectorDiagram.allEdges_eq]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ (Multiset.map_add _ _ _).symm
            rw [hall_eq]
            have : ∀ s : Finset (Fin q),
                (∑ r ∈ s, α.allEdges.map (Sym2.map (Φ r).1)).count (e.map (Φ p).1) =
                  ∑ r ∈ s, (α.allEdges.map (Sym2.map (Φ r).1)).count (e.map (Φ p).1) := fun s ↦ by
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.count_add, ih]
            exact this Finset.univ
          have hp_cnt : (α.allEdges.map (Sym2.map (Φ p).1)).count (e.map (Φ p).1) = 1 := by
            rw [Multiset.count_map_eq_count' _ _ (Sym2.map.injective (Φ p).1.injective), hcnt_a]
          rw [hsum_cnt, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), hp_cnt] at hge2
          have hex_other : ∃ r ∈ Finset.univ.erase p,
              0 < (α.allEdges.map (Sym2.map (Φ r).1)).count (e.map (Φ p).1) := by
            by_contra hall0
            push Not at hall0
            have h0 : ∑ r ∈ Finset.univ.erase p,
                (α.allEdges.map (Sym2.map (Φ r).1)).count (e.map (Φ p).1) = 0 :=
              Finset.sum_eq_zero fun r hr ↦ Nat.le_zero.mp (hall0 r hr)
            omega
          obtain ⟨p', hp'_mem, hpos'⟩ := hex_other
          have hp'_ne : p' ≠ p := (Finset.mem_erase.mp hp'_mem).1
          obtain ⟨e', _, he'_eq⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hpos')
          have hx_in_img : x ∈ e'.map (Φ p').1 := by
            rw [he'_eq]; exact Sym2.mem_map.mpr ⟨u, hume, hpu_eq⟩
          obtain ⟨u', _, hu'_eq⟩ := Sym2.mem_map.mp hx_in_img
          have hu'0 : u' ≠ 0 := by
            intro h0; subst h0
            have hxi : x = i := hu'_eq.symm.trans (Φ p').2
            exact (Finset.mem_filter.mp hxU).2.1 hxi
          have hmem2 : (p', u') ∈ fiber x :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'0⟩, hu'_eq⟩
          have hne_pair : (p', u') ≠ (p, u) := fun hEq ↦ hp'_ne (congrArg Prod.fst hEq)
          have h2le : 2 ≤ (fiber x).card :=
            Finset.one_lt_card.mpr ⟨(p', u'), hmem2, (p, u), hpu_mem, hne_pair⟩
          omega
      exact (Finset.card_le_card hmap_sub).trans Finset.card_image_le
    have hsum_ge : U1.card + 2 * U2.card ≤ ∑ x ∈ U, (fiber x).card := by
      have hdisj : Disjoint U1 U2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hunion : U1 ∪ U2 = U := by
        ext x; simp only [U1, U2, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
        obtain ⟨_, p, u, hu0, hEq⟩ := (Finset.mem_filter.mp hx).2
        have hpos : 0 < (fiber x).card :=
          Finset.card_pos.mpr ⟨(p, u), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩, hEq⟩⟩
        by_cases h1 : (fiber x).card = 1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, by omega⟩
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : U1.card ≤ ∑ x ∈ U1, (fiber x).card := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      have h2 : 2 * U2.card ≤ ∑ x ∈ U2, (fiber x).card := by
        calc 2 * U2.card = ∑ _x ∈ U2, 2 := by simp [mul_comm]
          _ ≤ ∑ x ∈ U2, (fiber x).card := Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
      omega
    have hU2 : 2 * U.card ≤ q * (α.numNonRoot + α.isolatedSet.card) := by
      have hmul : q * (α.numNonRoot + α.isolatedSet.card) =
          q * α.numNonRoot + q * α.isolatedSet.card := Nat.mul_add _ _ _
      omega
    exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
  -- Inject NZ into a finite code space of size `n ^ M * (q * (α.numNonRoot + 1)) ^ (...)`
  have hNZ_card : NZ.card ≤ n ^ M * (q * (α.numNonRoot + 1)) ^ (q * (α.numNonRoot + 1)) := by
    let Code := (Fin M → Fin n) ×
      (Fin q × Fin (α.numNonRoot + 1) → Fin (q * (α.numNonRoot + 1)))
    have hCode_card : Fintype.card Code =
        n ^ M * (q * (α.numNonRoot + 1)) ^ (q * (α.numNonRoot + 1)) := by
      simp [Code, Fintype.card_prod, Fintype.card_fin]
    rw [← hCode_card, ← Fintype.card_coe]
    have hqV_pos : 0 < q * (α.numNonRoot + 1) := Nat.mul_pos hq (Nat.succ_pos _)
    let encode : { Φ // Φ ∈ NZ } → Code := fun ⟨Φ, hΦ⟩ ↦
      let U := Finset.univ.filter (fun x : Fin n ↦ x ≠ i ∧ ∃ p : Fin q,
        ∃ u : Fin (α.numNonRoot + 1), u ≠ 0 ∧ (Φ p).1 u = x)
      have hU_le : U.card ≤ M := himg_le Φ hΦ
      let eU : U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
      (fun j : Fin M ↦ if hj : j.1 < U.card then (eU.symm ⟨j.1, hj⟩).1 else i,
       fun pu : Fin q × Fin (α.numNonRoot + 1) ↦
         if hu : pu.2 = 0 then ⟨0, hqV_pos⟩
         else
           have hmem : (Φ pu.1).1 pu.2 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
             fun hEq ↦ hu ((Φ pu.1).1.injective (hEq.trans (Φ pu.1).2.symm)), pu.1, pu.2, hu, rfl⟩
           let idx := (eU ⟨(Φ pu.1).1 pu.2, hmem⟩).1
           have hidx : idx < q * (α.numNonRoot + 1) :=
             lt_of_lt_of_le (eU ⟨_, hmem⟩).2 (hU_le.trans hM_le)
           ⟨idx, hidx⟩)
    refine Fintype.card_le_of_injective encode ?_
    intro ⟨Φ₁, hΦ₁⟩ ⟨Φ₂, hΦ₂⟩ heq
    apply Subtype.ext; funext p; apply Subtype.ext; apply Function.Embedding.ext; intro u
    by_cases hu : u = 0
    · subst hu; exact (Φ₁ p).2.trans (Φ₂ p).2.symm
    · have h1 := congrFun (congrArg Prod.fst heq)
      have h2 := congrFun (congrArg Prod.snd heq) (p, u)
      dsimp only [encode] at h1 h2
      rw [dite_eq_right hu, dite_eq_right hu] at h2
      set U₁ := Finset.univ.filter (fun x : Fin n ↦ x ≠ i ∧ ∃ r : Fin q,
        ∃ v : Fin (α.numNonRoot + 1), v ≠ 0 ∧ (Φ₁ r).1 v = x)
      set U₂ := Finset.univ.filter (fun x : Fin n ↦ x ≠ i ∧ ∃ r : Fin q,
        ∃ v : Fin (α.numNonRoot + 1), v ≠ 0 ∧ (Φ₂ r).1 v = x)
      have hU₁ : U₁.card ≤ M := himg_le Φ₁ hΦ₁
      have hU₂ : U₂.card ≤ M := himg_le Φ₂ hΦ₂
      let eU₁ : U₁ ≃ Fin U₁.card := Fintype.equivFinOfCardEq (Fintype.card_coe U₁)
      let eU₂ : U₂ ≃ Fin U₂.card := Fintype.equivFinOfCardEq (Fintype.card_coe U₂)
      have hm1 : (Φ₁ p).1 u ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hEq ↦ hu ((Φ₁ p).1.injective (hEq.trans (Φ₁ p).2.symm)), p, u, hu, rfl⟩
      have hm2 : (Φ₂ p).1 u ∈ U₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hEq ↦ hu ((Φ₂ p).1.injective (hEq.trans (Φ₂ p).2.symm)), p, u, hu, rfl⟩
      have hidx_eq : (eU₁ ⟨(Φ₁ p).1 u, hm1⟩).1 = (eU₂ ⟨(Φ₂ p).1 u, hm2⟩).1 :=
        congrArg Fin.val h2
      have hlt1 : (eU₁ ⟨(Φ₁ p).1 u, hm1⟩).1 < U₁.card := (eU₁ ⟨_, hm1⟩).2
      have hlt2 : (eU₁ ⟨(Φ₁ p).1 u, hm1⟩).1 < U₂.card := hidx_eq ▸ (eU₂ ⟨_, hm2⟩).2
      have hj : (eU₁ ⟨(Φ₁ p).1 u, hm1⟩).1 < M := lt_of_lt_of_le hlt1 hU₁
      have h1' := h1 ⟨(eU₁ ⟨(Φ₁ p).1 u, hm1⟩).1, hj⟩
      rw [dite_eq_left hlt1, dite_eq_left hlt2] at h1'
      have hlhs : (eU₁.symm ⟨(eU₁ ⟨(Φ₁ p).1 u, hm1⟩).1, hlt1⟩).1 = (Φ₁ p).1 u := by
        have : (⟨(eU₁ ⟨(Φ₁ p).1 u, hm1⟩).1, hlt1⟩ : Fin U₁.card) = eU₁ ⟨(Φ₁ p).1 u, hm1⟩ := rfl
        rw [this, eU₁.symm_apply_apply]
      have hrhs : (eU₂.symm ⟨(eU₁ ⟨(Φ₁ p).1 u, hm1⟩).1, hlt2⟩).1 = (Φ₂ p).1 u := by
        have : (⟨(eU₁ ⟨(Φ₁ p).1 u, hm1⟩).1, hlt2⟩ : Fin U₂.card) = eU₂ ⟨(Φ₂ p).1 u, hm2⟩ :=
          Fin.ext hidx_eq
        rw [this, eU₂.symm_apply_apply]
      rw [hlhs, hrhs] at h1'
      exact h1'
  -- Combine count bound and per-term bound
  have hM_real : (n : ℝ) ^ M ≤
      (n : ℝ) ^ ((q : ℝ) / 2 * ((α.numNonRoot : ℝ) + (α.isolatedSet.card : ℝ))) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) ?_
    have hle_nat : 2 * M ≤ q * (α.numNonRoot + α.isolatedSet.card) := Nat.mul_div_le _ 2
    have hle_r : (2 : ℝ) * (M : ℝ) ≤ (q : ℝ) * ((α.numNonRoot : ℝ) + (α.isolatedSet.card : ℝ)) := by
      exact_mod_cast hle_nat
    linarith
  have hsum_abs : |∑ Φ ∈ NZ, ∫ ω, term Φ ω ∂P| ≤
      (NZ.card : ℝ) * (wignerMomentBound μ μ₀ (q * α.edgeWeight) *
        (2 : ℝ) ^ (q * α.edgeWeight) *
        (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) := by
    calc |∑ Φ ∈ NZ, ∫ ω, term Φ ω ∂P|
      _ ≤ ∑ Φ ∈ NZ, |∫ ω, term Φ ω ∂P| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _Φ ∈ NZ, (wignerMomentBound μ μ₀ (q * α.edgeWeight) *
            (2 : ℝ) ^ (q * α.edgeWeight) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) :=
          Finset.sum_le_sum fun Φ hΦ ↦ hterm_le Φ hΦ
      _ = _ := by simp
  have hNZ_real : (NZ.card : ℝ) ≤
      (n : ℝ) ^ ((q : ℝ) / 2 * ((α.numNonRoot : ℝ) + (α.isolatedSet.card : ℝ))) *
        ((q * (α.numNonRoot + 1) : ℕ) : ℝ) ^ (q * (α.numNonRoot + 1)) := by
    have h1 : (NZ.card : ℝ) ≤
        (n : ℝ) ^ M * ((q * (α.numNonRoot + 1) : ℕ) : ℝ) ^ (q * (α.numNonRoot + 1)) := by
      exact_mod_cast hNZ_card
    exact h1.trans (mul_le_mul_of_nonneg_right hM_real (by positivity))
  have hcoef_nn : 0 ≤ wignerMomentBound μ μ₀ (q * α.edgeWeight) *
      (2 : ℝ) ^ (q * α.edgeWeight) *
      (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) :=
    mul_nonneg (mul_nonneg (wignerMomentBound_nonneg _ _ _) (by positivity))
      (Real.rpow_nonneg hn_pos.le _)
  calc |∑ Φ ∈ NZ, ∫ ω, term Φ ω ∂P|
    _ ≤ (NZ.card : ℝ) * (wignerMomentBound μ μ₀ (q * α.edgeWeight) *
          (2 : ℝ) ^ (q * α.edgeWeight) *
          (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) := hsum_abs
    _ ≤ ((n : ℝ) ^ ((q : ℝ) / 2 * ((α.numNonRoot : ℝ) + (α.isolatedSet.card : ℝ))) *
          ((q * (α.numNonRoot + 1) : ℕ) : ℝ) ^ (q * (α.numNonRoot + 1))) *
        (wignerMomentBound μ μ₀ (q * α.edgeWeight) *
          (2 : ℝ) ^ (q * α.edgeWeight) *
          (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) :=
        mul_le_mul_of_nonneg_right hNZ_real hcoef_nn
    _ = wignerMomentBound μ μ₀ (q * α.edgeWeight) *
          (2 : ℝ) ^ (q * α.edgeWeight) *
          ((q * (α.numNonRoot + 1) : ℕ) : ℝ) ^ (q * (α.numNonRoot + 1)) *
          ((n : ℝ) ^ ((q : ℝ) / 2 * ((α.numNonRoot : ℝ) + (α.isolatedSet.card : ℝ))) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) := by ring
    _ = wignerMomentBound μ μ₀ (q * α.edgeWeight) *
          (2 : ℝ) ^ (q * α.edgeWeight) *
          ((q * (α.numNonRoot + 1) : ℕ) : ℝ) ^ (q * (α.numNonRoot + 1)) *
          (n : ℝ) ^ ((q : ℝ) / 2 *
            ((α.numNonRoot : ℝ) - (α.edgeWeight : ℝ) + (α.isolatedSet.card : ℝ))) := by
        rw [← Real.rpow_add hn_pos]; congr 2; ring

/-- **Simplified moment bound** (`results-statement.tex`,
Lemma `lem:improper-magnitude-simplified`):
for fixed $q \in \mathbb{N}$ and $\alpha \in \mathcal{A}$, there exists
$C = C(\mu, \mu_0, \alpha, q)$ such that
$|\mathbb{E}[Z_{\alpha, i}^q]| \le C n^{\frac{q}{2}(|V(\alpha)| - 1 - |E(\alpha)| +
|I(\alpha)|)}$ for all $n \ge 1$ and $i \in [n]$. -/
theorem vectorDiagram_moment_bound_O {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerSequence P μ μ₀ A) (α : VectorDiagram) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ i : Fin n,
      |∫ ω, (α.evalVector (A n ω) i) ^ q ∂P| ≤
        C * (n : ℝ) ^ ((q : ℝ) / 2 *
          ((α.numNonRoot : ℝ) - (α.edgeWeight : ℝ) + (α.isolatedSet.card : ℝ))) :=
  ⟨wignerMomentBound μ μ₀ (q * α.edgeWeight) * (2 : ℝ) ^ (q * α.edgeWeight) *
      ((q * (α.numNonRoot + 1) : ℕ) : ℝ) ^ (q * (α.numNonRoot + 1)),
    mul_nonneg (mul_nonneg (wignerMomentBound_nonneg _ _ _) (by positivity)) (by positivity),
    fun n hn i ↦ vectorDiagram_moment_bound hn (hA n) α q i⟩

/-- **General moment bound for scalar diagrams** (`app-scalars.tex`,
Lemma `lem:improper-magnitude-scalar`):
$$|\mathbb{E}[Z_\alpha^q]| \le M_{q |E(\alpha)|} 2^{q |E(\alpha)|}
(q |V(\alpha)|)^{q |V(\alpha)|} n^{\frac{q}{2}(|V(\alpha)| - |E(\alpha)| + |I(\alpha)|)}\,.$$ -/
theorem scalarDiagram_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (α : ScalarDiagram) (q : ℕ) :
    |∫ ω, (α.evalScalar (A ω)) ^ q ∂P| ≤
      wignerMomentBound μ μ₀ (q * α.edgeWeight) *
        (2 : ℝ) ^ (q * α.edgeWeight) *
        ((q * α.numVerts : ℕ) : ℝ) ^ (q * α.numVerts) *
        (n : ℝ) ^ ((q : ℝ) / 2 *
          ((α.numVerts : ℝ) - (α.edgeWeight : ℝ) + (α.isolatedSet.card : ℝ))) := by
  classical
  have : IsProbabilityMeasure P := hA.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [pow_zero, integral_const, probReal_univ, one_smul, abs_one, zero_mul, Nat.cast_zero,
      zero_div, Real.rpow_zero, mul_one]
    dsimp only [wignerMomentBound]
    have : IsProbabilityMeasure μ := hA.2.1.1
    simp only [pow_zero, integral_const, probReal_univ, one_smul, le_max_left]
  rcases Nat.eq_zero_or_pos α.numVerts with hV0 | hVpos
  · -- Empty scalar diagram: evalScalar = 1
    have he1 : α.edges1 = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun e _ ↦ by
      induction e using Sym2.ind with | _ a _ => exact Fin.elim0 (hV0 ▸ a)
    have he2 : α.edges2 = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun e _ ↦ by
      induction e using Sym2.ind with | _ a _ => exact Fin.elim0 (hV0 ▸ a)
    have hiso : α.isolatedSet.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v; exact Fin.elim0 (hV0 ▸ v)
    have hdeg : α.edgeWeight = 0 := by simp [ScalarDiagram.edgeWeight_eq, he1, he2]
    have heval : ∀ M : Matrix (Fin n) (Fin n) ℝ, α.evalScalar M = 1 := fun M ↦ by
      simp only [ScalarDiagram.evalScalar_eq]
      simp only [he1, he2, Multiset.map_zero, Multiset.prod_zero, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, hV0, Nat.descFactorial_zero,
        nsmul_eq_mul, Nat.cast_one]
    simp only [heval, one_pow, integral_const, probReal_univ, one_smul, abs_one, hV0, hdeg, hiso,
      mul_zero, pow_zero, Nat.cast_zero, sub_self, add_zero, Real.rpow_zero, mul_one]
    dsimp only [wignerMomentBound]
    have : IsProbabilityMeasure μ := hA.2.1.1
    simp only [pow_zero, integral_const, probReal_univ, one_smul, le_max_left]
  let Emb := Fin α.numVerts ↪ Fin n
  let E1Of (Φ : Fin q → Emb) : Multiset (Sym2 (Fin n)) :=
    ∑ p : Fin q, α.edges1.map (Sym2.map (Φ p))
  let E2Of (Φ : Fin q → Emb) : Multiset (Sym2 (Fin n)) :=
    ∑ p : Fin q, α.edges2.map (Sym2.map (Φ p))
  let term (Φ : Fin q → Emb) (ω : Ω) : ℝ :=
    ((E1Of Φ).map (fun e ↦ sym2Entry (A ω) e)).prod *
    ((E2Of Φ).map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod
  have hrew_pow : ∀ ω, (α.evalScalar (A ω)) ^ q = ∑ Φ : Fin q → Emb, term Φ ω := by
    intro ω
    simp only [ScalarDiagram.evalScalar_eq]
    conv_lhs => rw [← Finset.card_fin q, ← Finset.prod_const (s := (Finset.univ : Finset (Fin q)))]
    change (∏ _ : Fin q, _) = ∑ Φ : Fin q → Emb, term Φ ω
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    dsimp only [term, E1Of, E2Of]
    have hms_map : ∀ (f : Fin q → Multiset (Sym2 (Fin n))) (g : Sym2 (Fin n) → ℝ),
        ((∑ p : Fin q, f p).map g).prod = ∏ p : Fin q, ((f p).map g).prod := fun f g ↦ by
      have h : ∀ s : Finset (Fin q),
          ((∑ p ∈ s, f p).map g).prod = ∏ p ∈ s, ((f p).map g).prod := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add,
            Multiset.prod_add, ih]
      exact h Finset.univ
    rw [hms_map, hms_map]
    congr 1
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Multiset.map_map]; rfl
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Multiset.map_map]; rfl
  have hint_term : ∀ Φ : Fin q → Emb, Integrable (term Φ) P := by
    intro Φ
    exact wigner_integrable_multiset_prod hn hA (E1Of Φ) (E2Of Φ)
  simp_rw [hrew_pow]
  rw [integral_finsetSum Finset.univ (fun Φ _ ↦ hint_term Φ)]
  let NZ := Finset.univ.filter (fun Φ : Fin q → Emb ↦ ∫ ω, term Φ ω ∂P ≠ 0)
  have hsum_nz : ∑ Φ : Fin q → Emb, ∫ ω, term Φ ω ∂P = ∑ Φ ∈ NZ, ∫ ω, term Φ ω ∂P := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun Φ _ hnot ↦ ?_
    simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    exact hnot
  rw [hsum_nz]
  have hterm_le : ∀ Φ ∈ NZ, |∫ ω, term Φ ω ∂P| ≤
      wignerMomentBound μ μ₀ (q * α.edgeWeight) * (2 : ℝ) ^ (q * α.edgeWeight) *
        (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) := by
    intro Φ _
    have h1 := wigner_integral_mixed_multiset_le hn hA (E1Of Φ) (E2Of Φ)
    have hc1 : (E1Of Φ).card = q * α.edges1.card := by
      dsimp only [E1Of]
      have : ∀ s : Finset (Fin q),
          (∑ p ∈ s, α.edges1.map (Sym2.map (Φ p))).card = s.card * α.edges1.card := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Multiset.card_add, Multiset.card_map, ih,
            Finset.card_insert_of_notMem ha]; ring
      simp [this Finset.univ]
    have hc2 : (E2Of Φ).card = q * α.edges2.card := by
      dsimp only [E2Of]
      have : ∀ s : Finset (Fin q),
          (∑ p ∈ s, α.edges2.map (Sym2.map (Φ p))).card = s.card * α.edges2.card := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Multiset.card_add, Multiset.card_map, ih,
            Finset.card_insert_of_notMem ha]; ring
      simp [this Finset.univ]
    have hdeg : (E1Of Φ).card + 2 * (E2Of Φ).card = q * α.edgeWeight := by
      rw [hc1, hc2]; dsimp only [ScalarDiagram.edgeWeight_eq]; ring
    have h2le : (2 : ℝ) ^ (E2Of Φ).card ≤ (2 : ℝ) ^ (q * α.edgeWeight) := by
      have : (E2Of Φ).card ≤ q * α.edgeWeight := by
        rw [hc2]; dsimp only [ScalarDiagram.edgeWeight_eq]; nlinarith
      exact pow_le_pow_right₀ (by norm_num) this
    rw [hdeg] at h1
    have hexp : -((q * α.edgeWeight : ℕ) : ℝ) / 2 = -(q : ℝ) / 2 * (α.edgeWeight : ℝ) := by
      push_cast; ring
    rw [hexp] at h1
    calc |∫ ω, term Φ ω ∂P|
      _ ≤ 2 ^ (E2Of Φ).card * wignerMomentBound μ μ₀ (q * α.edgeWeight) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) := h1
      _ ≤ 2 ^ (q * α.edgeWeight) * wignerMomentBound μ μ₀ (q * α.edgeWeight) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2le (wignerMomentBound_nonneg _ _ _))
            (Real.rpow_nonneg hn_pos.le _)
      _ = wignerMomentBound μ μ₀ (q * α.edgeWeight) * (2 : ℝ) ^ (q * α.edgeWeight) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) := by ring
  let M : ℕ := (q * (α.numVerts + α.isolatedSet.card)) / 2
  have hM_le : M ≤ q * α.numVerts := by
    have hiso_le : α.isolatedSet.card ≤ α.numVerts := by
      calc α.isolatedSet.card ≤ (Finset.univ : Finset (Fin α.numVerts)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = α.numVerts := Finset.card_fin _
    have hmul : q * (α.numVerts + α.isolatedSet.card) ≤ 2 * (q * α.numVerts) := by nlinarith
    exact (Nat.div_le_div_right hmul).trans_eq (by simp)
  have himg_le : ∀ Φ ∈ NZ,
      (Finset.univ.filter (fun x : Fin n ↦ ∃ p : Fin q, ∃ u : Fin α.numVerts,
        Φ p u = x)).card ≤ M := by
    intro Φ hΦ
    have hne0 : ∫ ω, term Φ ω ∂P ≠ 0 := (Finset.mem_filter.mp hΦ).2
    have hedge_ge2 : ∀ e : Sym2 (Fin n), ¬ e.IsDiag → e ∈ E1Of Φ + E2Of Φ →
        2 ≤ (E1Of Φ + E2Of Φ).count e := by
      intro e hnd hmem
      by_contra hlt
      have hcnt1 : (E1Of Φ + E2Of Φ).count e = 1 := by
        have hpos := Multiset.count_pos.mpr hmem; omega
      rw [Multiset.count_add] at hcnt1
      exact hne0 (wigner_integral_multiset_eq_zero_of_lone_edge hn hA (E1Of Φ) (E2Of Φ)
        ⟨e, hnd, by omega⟩)
    let U := Finset.univ.filter (fun x : Fin n ↦ ∃ p : Fin q, ∃ u : Fin α.numVerts, Φ p u = x)
    let fiber (x : Fin n) := (Finset.univ : Finset (Fin q × Fin α.numVerts)).filter
      (fun pu ↦ Φ pu.1 pu.2 = x)
    have hsum_fib : ∑ x ∈ U, (fiber x).card = q * α.numVerts := by
      have hcardP : (Finset.univ : Finset (Fin q × Fin α.numVerts)).card = q * α.numVerts := by
        simp [Fintype.card_prod, Fintype.card_fin]
      rw [← hcardP]
      have hsf := Finset.sum_card_fiberwise_eq_card_filter
        (s := (Finset.univ : Finset (Fin q × Fin α.numVerts))) (t := U)
        (g := fun pu ↦ Φ pu.1 pu.2)
      have hall : (Finset.univ : Finset (Fin q × Fin α.numVerts)).filter
          (fun pu ↦ Φ pu.1 pu.2 ∈ U) = Finset.univ :=
        Finset.filter_true_of_mem fun ⟨p, u⟩ _ ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, u, rfl⟩
      rw [hall] at hsf
      exact hsf
    let U1 := U.filter (fun x ↦ (fiber x).card = 1)
    let U2 := U.filter (fun x ↦ 2 ≤ (fiber x).card)
    have hdisj : Disjoint U1 U2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : U1 ∪ U2 = U := by
      ext x; simp only [U1, U2, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
      obtain ⟨p, u, hEq⟩ := (Finset.mem_filter.mp hx).2
      have hpos : 0 < (fiber x).card :=
        Finset.card_pos.mpr ⟨(p, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩⟩
      by_cases h1 : (fiber x).card = 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, by omega⟩
    have hU_card : U.card = U1.card + U2.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hU1_le : U1.card ≤ q * α.isolatedSet.card := by
      have hcard_iso : ((Finset.univ : Finset (Fin q)) ×ˢ α.isolatedSet).card =
          q * α.isolatedSet.card := by
        rw [Finset.card_product, Finset.card_fin]
      rw [← hcard_iso]
      have hmap_sub : U1 ⊆ ((Finset.univ : Finset (Fin q)) ×ˢ α.isolatedSet).image
          (fun pu : Fin q × Fin α.numVerts ↦ Φ pu.1 pu.2) := by
        intro x hx
        obtain ⟨_, hfib1⟩ := Finset.mem_filter.mp hx
        obtain ⟨⟨p, u⟩, hpu_mem⟩ := Finset.card_pos.mp (by omega : 0 < (fiber x).card)
        have hpu_eq : Φ p u = x := (Finset.mem_filter.mp hpu_mem).2
        refine Finset.mem_image.mpr ⟨(p, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, hpu_eq⟩
        simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        intro e he hume
        by_cases hdiag : e.IsDiag
        · exact Or.inl hdiag
        · right
          by_contra hlt2
          have hcnt_a : α.allEdges.count e = 1 := by
            have := Multiset.count_pos.mpr he; omega
          have hnd_img : ¬ (e.map (Φ p)).IsDiag := by
            rw [sym2_isDiag_map_iff (Φ p).injective]; exact hdiag
          have hall_eq : E1Of Φ + E2Of Φ = ∑ r : Fin q, α.allEdges.map (Sym2.map (Φ r)) := by
            dsimp only [E1Of, E2Of, ScalarDiagram.allEdges_eq]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ (Multiset.map_add _ _ _).symm
          have hmem_img : e.map (Φ p) ∈ E1Of Φ + E2Of Φ := by
            rw [hall_eq]
            have hle_s : α.allEdges.map (Sym2.map (Φ p)) ≤
                ∑ r : Fin q, α.allEdges.map (Sym2.map (Φ r)) :=
              Finset.single_le_sum (f := fun r ↦ α.allEdges.map (Sym2.map (Φ r)))
                (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ p)
            exact Multiset.subset_of_le hle_s (Multiset.mem_map_of_mem _ he)
          have hge2 := hedge_ge2 (e.map (Φ p)) hnd_img hmem_img
          have hsum_cnt : (E1Of Φ + E2Of Φ).count (e.map (Φ p)) =
              ∑ r : Fin q, (α.allEdges.map (Sym2.map (Φ r))).count (e.map (Φ p)) := by
            rw [hall_eq]
            have : ∀ s : Finset (Fin q),
                (∑ r ∈ s, α.allEdges.map (Sym2.map (Φ r))).count (e.map (Φ p)) =
                  ∑ r ∈ s, (α.allEdges.map (Sym2.map (Φ r))).count (e.map (Φ p)) := fun s ↦ by
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.count_add, ih]
            exact this Finset.univ
          have hp_cnt : (α.allEdges.map (Sym2.map (Φ p))).count (e.map (Φ p)) = 1 := by
            rw [Multiset.count_map_eq_count' _ _ (Sym2.map.injective (Φ p).injective), hcnt_a]
          rw [hsum_cnt, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), hp_cnt] at hge2
          have hex_other : ∃ r ∈ Finset.univ.erase p,
              0 < (α.allEdges.map (Sym2.map (Φ r))).count (e.map (Φ p)) := by
            by_contra hall0; push Not at hall0
            have h0 : ∑ r ∈ Finset.univ.erase p,
                (α.allEdges.map (Sym2.map (Φ r))).count (e.map (Φ p)) = 0 :=
              Finset.sum_eq_zero fun r hr ↦ Nat.le_zero.mp (hall0 r hr)
            omega
          obtain ⟨p', hp'_mem, hpos'⟩ := hex_other
          have hp'_ne : p' ≠ p := (Finset.mem_erase.mp hp'_mem).1
          obtain ⟨e', _, he'_eq⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hpos')
          have hx_in_img : x ∈ e'.map (Φ p') := by
            rw [he'_eq]; exact Sym2.mem_map.mpr ⟨u, hume, hpu_eq⟩
          obtain ⟨u', _, hu'_eq⟩ := Sym2.mem_map.mp hx_in_img
          have hmem2 : (p', u') ∈ fiber x :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'_eq⟩
          have hne_pair : (p', u') ≠ (p, u) := fun hEq ↦ hp'_ne (congrArg Prod.fst hEq)
          have h2le : 2 ≤ (fiber x).card :=
            Finset.one_lt_card.mpr ⟨(p', u'), hmem2, (p, u), hpu_mem, hne_pair⟩
          omega
      exact (Finset.card_le_card hmap_sub).trans Finset.card_image_le
    have hsum_ge : U1.card + 2 * U2.card ≤ ∑ x ∈ U, (fiber x).card := by
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : U1.card ≤ ∑ x ∈ U1, (fiber x).card := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      have h2 : 2 * U2.card ≤ ∑ x ∈ U2, (fiber x).card := by
        calc 2 * U2.card = ∑ _x ∈ U2, 2 := by simp [mul_comm]
          _ ≤ ∑ x ∈ U2, (fiber x).card := Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
      omega
    have hU2 : 2 * U.card ≤ q * (α.numVerts + α.isolatedSet.card) := by
      have hmul : q * (α.numVerts + α.isolatedSet.card) =
          q * α.numVerts + q * α.isolatedSet.card := Nat.mul_add _ _ _
      omega
    exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
  have hNZ_card : NZ.card ≤ n ^ M * (q * α.numVerts) ^ (q * α.numVerts) := by
    let Code := (Fin M → Fin n) × (Fin q × Fin α.numVerts → Fin (q * α.numVerts))
    have hCode_card : Fintype.card Code = n ^ M * (q * α.numVerts) ^ (q * α.numVerts) := by
      simp [Code, Fintype.card_prod, Fintype.card_fin]
    rw [← hCode_card, ← Fintype.card_coe]
    let i0 : Fin n := ⟨0, hn⟩
    let encode : { Φ // Φ ∈ NZ } → Code := fun ⟨Φ, hΦ⟩ ↦
      let U := Finset.univ.filter (fun x : Fin n ↦ ∃ p : Fin q, ∃ u : Fin α.numVerts, Φ p u = x)
      have hU_le : U.card ≤ M := himg_le Φ hΦ
      let eU : U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
      (fun j : Fin M ↦ if hj : j.1 < U.card then (eU.symm ⟨j.1, hj⟩).1 else i0,
       fun pu : Fin q × Fin α.numVerts ↦
         have hmem : Φ pu.1 pu.2 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, pu.1, pu.2, rfl⟩
         ⟨(eU ⟨Φ pu.1 pu.2, hmem⟩).1,
           lt_of_lt_of_le (eU ⟨_, hmem⟩).2 (hU_le.trans hM_le)⟩)
    refine Fintype.card_le_of_injective encode ?_
    intro ⟨Φ₁, hΦ₁⟩ ⟨Φ₂, hΦ₂⟩ heq
    apply Subtype.ext; funext p; apply Function.Embedding.ext; intro u
    have h1 := congrFun (congrArg Prod.fst heq)
    have h2 := congrFun (congrArg Prod.snd heq) (p, u)
    dsimp only [encode] at h1 h2
    set U₁ := Finset.univ.filter (fun x : Fin n ↦ ∃ r : Fin q, ∃ v : Fin α.numVerts, Φ₁ r v = x)
    set U₂ := Finset.univ.filter (fun x : Fin n ↦ ∃ r : Fin q, ∃ v : Fin α.numVerts, Φ₂ r v = x)
    have hU₁ : U₁.card ≤ M := himg_le Φ₁ hΦ₁
    have hU₂ : U₂.card ≤ M := himg_le Φ₂ hΦ₂
    let eU₁ : U₁ ≃ Fin U₁.card := Fintype.equivFinOfCardEq (Fintype.card_coe U₁)
    let eU₂ : U₂ ≃ Fin U₂.card := Fintype.equivFinOfCardEq (Fintype.card_coe U₂)
    have hm1 : Φ₁ p u ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, u, rfl⟩
    have hm2 : Φ₂ p u ∈ U₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, u, rfl⟩
    have hidx_eq : (eU₁ ⟨Φ₁ p u, hm1⟩).1 = (eU₂ ⟨Φ₂ p u, hm2⟩).1 := congrArg Fin.val h2
    have hlt1 : (eU₁ ⟨Φ₁ p u, hm1⟩).1 < U₁.card := (eU₁ ⟨_, hm1⟩).2
    have hlt2 : (eU₁ ⟨Φ₁ p u, hm1⟩).1 < U₂.card := hidx_eq ▸ (eU₂ ⟨_, hm2⟩).2
    have hj : (eU₁ ⟨Φ₁ p u, hm1⟩).1 < M := lt_of_lt_of_le hlt1 hU₁
    have h1' := h1 ⟨(eU₁ ⟨Φ₁ p u, hm1⟩).1, hj⟩
    rw [dite_eq_left hlt1, dite_eq_left hlt2] at h1'
    have hlhs : (eU₁.symm ⟨(eU₁ ⟨Φ₁ p u, hm1⟩).1, hlt1⟩).1 = Φ₁ p u := by
      have : (⟨(eU₁ ⟨Φ₁ p u, hm1⟩).1, hlt1⟩ : Fin U₁.card) = eU₁ ⟨Φ₁ p u, hm1⟩ := rfl
      rw [this, eU₁.symm_apply_apply]
    have hrhs : (eU₂.symm ⟨(eU₁ ⟨Φ₁ p u, hm1⟩).1, hlt2⟩).1 = Φ₂ p u := by
      have : (⟨(eU₁ ⟨Φ₁ p u, hm1⟩).1, hlt2⟩ : Fin U₂.card) = eU₂ ⟨Φ₂ p u, hm2⟩ := Fin.ext hidx_eq
      rw [this, eU₂.symm_apply_apply]
    rw [hlhs, hrhs] at h1'
    exact h1'
  have hM_real : (n : ℝ) ^ M ≤
      (n : ℝ) ^ ((q : ℝ) / 2 * ((α.numVerts : ℝ) + (α.isolatedSet.card : ℝ))) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) ?_
    have hle_nat : 2 * M ≤ q * (α.numVerts + α.isolatedSet.card) := Nat.mul_div_le _ 2
    have hle_r : (2 : ℝ) * (M : ℝ) ≤ (q : ℝ) * ((α.numVerts : ℝ) + (α.isolatedSet.card : ℝ)) := by
      exact_mod_cast hle_nat
    linarith
  have hsum_abs : |∑ Φ ∈ NZ, ∫ ω, term Φ ω ∂P| ≤
      (NZ.card : ℝ) * (wignerMomentBound μ μ₀ (q * α.edgeWeight) *
        (2 : ℝ) ^ (q * α.edgeWeight) *
        (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) := by
    calc |∑ Φ ∈ NZ, ∫ ω, term Φ ω ∂P|
      _ ≤ ∑ Φ ∈ NZ, |∫ ω, term Φ ω ∂P| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _Φ ∈ NZ, (wignerMomentBound μ μ₀ (q * α.edgeWeight) *
            (2 : ℝ) ^ (q * α.edgeWeight) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) :=
          Finset.sum_le_sum fun Φ hΦ ↦ hterm_le Φ hΦ
      _ = _ := by simp
  have hNZ_real : (NZ.card : ℝ) ≤
      (n : ℝ) ^ ((q : ℝ) / 2 * ((α.numVerts : ℝ) + (α.isolatedSet.card : ℝ))) *
        ((q * α.numVerts : ℕ) : ℝ) ^ (q * α.numVerts) := by
    have h1 : (NZ.card : ℝ) ≤
        (n : ℝ) ^ M * ((q * α.numVerts : ℕ) : ℝ) ^ (q * α.numVerts) := by
      exact_mod_cast hNZ_card
    exact h1.trans (mul_le_mul_of_nonneg_right hM_real (by positivity))
  have hcoef_nn : 0 ≤ wignerMomentBound μ μ₀ (q * α.edgeWeight) *
      (2 : ℝ) ^ (q * α.edgeWeight) *
      (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) :=
    mul_nonneg (mul_nonneg (wignerMomentBound_nonneg _ _ _) (by positivity))
      (Real.rpow_nonneg hn_pos.le _)
  calc |∑ Φ ∈ NZ, ∫ ω, term Φ ω ∂P|
    _ ≤ (NZ.card : ℝ) * (wignerMomentBound μ μ₀ (q * α.edgeWeight) *
          (2 : ℝ) ^ (q * α.edgeWeight) *
          (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) := hsum_abs
    _ ≤ ((n : ℝ) ^ ((q : ℝ) / 2 * ((α.numVerts : ℝ) + (α.isolatedSet.card : ℝ))) *
          ((q * α.numVerts : ℕ) : ℝ) ^ (q * α.numVerts)) *
        (wignerMomentBound μ μ₀ (q * α.edgeWeight) *
          (2 : ℝ) ^ (q * α.edgeWeight) *
          (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) :=
        mul_le_mul_of_nonneg_right hNZ_real hcoef_nn
    _ = wignerMomentBound μ μ₀ (q * α.edgeWeight) *
          (2 : ℝ) ^ (q * α.edgeWeight) *
          ((q * α.numVerts : ℕ) : ℝ) ^ (q * α.numVerts) *
          ((n : ℝ) ^ ((q : ℝ) / 2 * ((α.numVerts : ℝ) + (α.isolatedSet.card : ℝ))) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) := by ring
    _ = wignerMomentBound μ μ₀ (q * α.edgeWeight) *
          (2 : ℝ) ^ (q * α.edgeWeight) *
          ((q * α.numVerts : ℕ) : ℝ) ^ (q * α.numVerts) *
          (n : ℝ) ^ ((q : ℝ) / 2 *
            ((α.numVerts : ℝ) - (α.edgeWeight : ℝ) + (α.isolatedSet.card : ℝ))) := by
        rw [← Real.rpow_add hn_pos]; congr 2; ring

/-! ### Section 3: Combinatorial Order, Negligibility, and $\eqinf$ -/


end Papers.arxiv_2404_07881
