module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Luner, Benjamin Grimmer, "Performance
   Estimation for Smooth and Strongly Convex Sets", arXiv:2410.14811,
   https://arxiv.org/abs/2410.14811, DOI: https://doi.org/10.1007/s10107-026-02373-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14811.EpiSmoothPEP
public import Papers.arxiv_2410_14811.SeparatingHyperplane

import Mathlib.Topology.MetricSpace.Sequences
import Papers.arxiv_2410_14811.EpiSmoothSDP
import Papers.arxiv_2410_14811.FrankWolfe

/-!
# Asymptotic Convergence of Epismooth and Smooth PEPs

Formalization of the second half of Section 6.1 and Appendix E.3 of `arXiv:2410.14811`:

1. **Boundedness and nonnegativity of `pSmoothPEP`**:
   `pSmoothPEP_nonneg`, `isSmoothPEPFiniteFeasible_bounds`, `pSmoothPEP_ne_top`.
2. **Eventual epismooth stability (`EpiSmooth.tex`, line 80)**:
   `IsEventuallyEpiSmoothStable`.
3. **Asymptotic convergence (`Thm:Epi-Smooth-PEP-Convergence`, `EpiSmooth.tex:82-86`,
   `Appendix.tex:249-295`)**:
   `thm_epiSmooth_pep_convergence` proving
   `lim_{η → 0+} η⁻² p_ES(L, η R) = lim_{η → 0+} η⁻² p_S(L, η R) = p_S(L, R)` on every
   finite-dimensional real inner product space `E` for any `0 < L`, `0 < R`, and
   eventually-epismooth-stable stepsize matrix `H`.
4. **Diagonal constant-step stability (`EpiSmooth.tex`, lines 88–89)**:
   `diag_constStepMatrix_isEventuallyEpiSmoothStable` proving every `H = constStepMatrix N h` with
   `0 < h < 2` is eventually-epismooth-stable in any real inner product space `E`, and hence
   `diag_constStepMatrix_pep_convergence` (alongside a nontrivial `pSmoothPEP` witness).

## Source correspondence

- `EpiSmooth.tex`: lines 78–89 and
  `\label{Thm:Epi-Smooth-PEP-Convergence}`.
- `Appendix.tex`:
  lines 249–295.

## Formalization Notes

None in this module (see `Papers/arxiv_2410_14811/EpiSmoothSDP.lean` and
`README.md#formalization-notes` for the `Eqn:SDP_EpiSmooth_FullVersion` sign-constraint
erratum).
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal InnerProductSpace Matrix BigOperators Pointwise Topology

namespace Papers.arxiv_2410_14811

section SmoothPEPBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nonnegativity of `pSmoothPEP`: for `0 < L` and `0 ≤ R`, `0 ≤ pSmoothPEP E N H L R`. -/
theorem pSmoothPEP_nonneg [CompleteSpace E] {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) :
    0 ≤ pSmoothPEP E N H L R := by
  rw [pSmoothPEP_eq_finite H hL R]
  refine le_sSup ⟨fun _ ↦ (0 : E), fun _ ↦ (0 : E), fun _ ↦ (0 : ℝ), ?_, by simp⟩
  rw [isSmoothPEPFiniteFeasible_def]
  refine ⟨by simpa using hR, rfl, ?_, fun _ _ ↦ by simp⟩
  rw [isGMTrajectory_def]; intro i; rw [gmNext_def]; simp

private lemma tendsto_finset_sum_nhds {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {l : Filter α} {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private noncomputable def smoothIterBound {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    let cur := smoothIterBound H n
    let rowSum := if h : n < N then
        ∑ j ∈ Finset.Iic (⟨n, h⟩ : Fin N), |H ⟨n, h⟩ j|
      else 0
    max 1 (cur + 2 * rowSum * cur)

private lemma smoothIterBound_mono {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    Monotone (smoothIterBound H) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    dsimp only [smoothIterBound]
    refine le_trans ?_ (le_max_right _ _)
    have hnn :
        0 ≤ (if h : k < N then ∑ j ∈ Finset.Iic (⟨k, h⟩ : Fin N), |H ⟨k, h⟩ j| else 0) := by
      split_ifs
      · exact Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      · exact le_rfl
    have h1 : 0 ≤ smoothIterBound H k := by
      clear ih hnn
      induction k with
      | zero => simp [smoothIterBound]
      | succ a _ => exact le_trans zero_le_one (le_max_left _ _)
    nlinarith

private lemma one_le_smoothIterBound {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (n : ℕ) :
    1 ≤ smoothIterBound H n := by
  cases n with
  | zero => simp [smoothIterBound]
  | succ m => exact le_max_left _ _

private lemma smoothPEP_point_grad_bound {N : ℕ} {L : ℝ} (hL : 0 < L)
    {x g : Option (Fin (N + 1)) → E} {f : Option (Fin (N + 1)) → ℝ}
    (hgStar : g none = 0)
    (hq : ∀ k l, 0 ≤ qHatFunc 0 L (x k) (g k) (f k) (x l) (g l) (f l))
    (k : Fin (N + 1)) :
    ‖g (some k)‖ ≤ 2 * L * ‖x (some k) - x none‖ ∧
      0 ≤ f (some k) - f none ∧ f (some k) - f none ≤ 2 * L * ‖x (some k) - x none‖ ^ 2 := by
  have hsk := hq none (some k)
  have hks := hq (some k) none
  rw [qHatFunc_zero, hgStar, zero_sub, inner_zero_left, norm_neg] at hsk
  rw [qHatFunc_zero, hgStar, sub_zero] at hks
  have h01 : 0 ≤ f (some k) - f none := by
    have hnn : 0 ≤ 1 / (2 * L) * ‖g (some k)‖ ^ 2 := by positivity
    linarith
  have h_quad : 1 / (2 * L) * ‖g (some k)‖ ^ 2 ≤ ⟪g (some k), x (some k) - x none⟫_ℝ := by
    have hneg : ⟪g (some k), x none - x (some k)⟫_ℝ = -⟪g (some k), x (some k) - x none⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have h_cs : 1 / (2 * L) * ‖g (some k)‖ ^ 2 ≤ ‖g (some k)‖ * ‖x (some k) - x none‖ :=
    h_quad.trans (real_inner_le_norm _ _)
  have hg_le : ‖g (some k)‖ ≤ 2 * L * ‖x (some k) - x none‖ := by
    by_cases hg0 : ‖g (some k)‖ = 0
    · rw [hg0]; positivity
    · have hg_pos : 0 < ‖g (some k)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
      have hdiv : 1 / (2 * L) * ‖g (some k)‖ ≤ ‖x (some k) - x none‖ := by
        have hmul : ‖g (some k)‖ * (1 / (2 * L) * ‖g (some k)‖) ≤
            ‖g (some k)‖ * ‖x (some k) - x none‖ := by linarith
        exact le_of_mul_le_mul_left hmul hg_pos
      have hmul2 := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * L)
      have hlhs : 2 * L * (1 / (2 * L) * ‖g (some k)‖) = ‖g (some k)‖ := by
        field_simp [hL.ne']
      linarith [hlhs]
  have hf_le : f (some k) - f none ≤ 2 * L * ‖x (some k) - x none‖ ^ 2 := by
    have hle1 : f (some k) - f none ≤ ⟪g (some k), x (some k) - x none⟫_ℝ := by
      have hneg : ⟪g (some k), x none - x (some k)⟫_ℝ = -⟪g (some k), x (some k) - x none⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      have hnn : 0 ≤ 1 / (2 * L) * ‖g (some k)‖ ^ 2 := by positivity
      linarith
    calc f (some k) - f none ≤ ⟪g (some k), x (some k) - x none⟫_ℝ := hle1
      _ ≤ ‖g (some k)‖ * ‖x (some k) - x none‖ := real_inner_le_norm _ _
      _ ≤ (2 * L * ‖x (some k) - x none‖) * ‖x (some k) - x none‖ :=
          mul_le_mul_of_nonneg_right hg_le (norm_nonneg _)
      _ = 2 * L * ‖x (some k) - x none‖ ^ 2 := by ring
  exact ⟨hg_le, h01, hf_le⟩

/-- Inductive norm and objective bounds for any `IsSmoothPEPFiniteFeasible` trajectory when
`0 < L` and `0 ≤ R`. -/
theorem isSmoothPEPFiniteFeasible_bounds {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) {L : ℝ}
    (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℝ}, 0 ≤ R →
      ∀ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ),
        IsSmoothPEPFiniteFeasible H L R x g f →
        (∀ i : Fin (N + 1), ‖x (some i) - x none‖ ≤ K * R ∧
          ‖g (some i)‖ ≤ 2 * L * K * R ∧
          0 ≤ f (some i) - f none ∧ f (some i) - f none ≤ 2 * L * (K * R) ^ 2) := by
  refine ⟨smoothIterBound H N, lt_of_lt_of_le zero_lt_one (one_le_smoothIterBound H N),
    fun {R} hR x g f hFeas ↦ ?_⟩
  rw [isSmoothPEPFiniteFeasible_def] at hFeas
  rcases hFeas with ⟨hx0, hgStar, htraj, hq⟩
  rw [isGMTrajectory_def] at htraj
  have hx_bound : ∀ n : ℕ, (hn : n < N + 1) →
      ‖x (some ⟨n, hn⟩) - x none‖ ≤ smoothIterBound H n * R := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      cases n with
      | zero =>
        change ‖x (some 0) - x none‖ ≤ smoothIterBound H 0 * R
        simpa [smoothIterBound] using hx0
      | succ m =>
        have hm : m < N := by omega
        have hm1 : m < N + 1 := by omega
        let i : Fin N := ⟨m, hm⟩
        have hx_succ : x (some ⟨m + 1, hn⟩) - x none =
            (x (some i.castSucc) - x none) -
              L⁻¹ • ∑ j ∈ Finset.Iic i, H i j • g (some j.castSucc) := by
          have hs := htraj i
          rw [gmNext_def] at hs
          change x (some i.succ) - x none = _
          rw [hs]; abel
        have hsum_le : ‖L⁻¹ • ∑ j ∈ Finset.Iic i, H i j • g (some j.castSucc)‖ ≤
            2 * (∑ j ∈ Finset.Iic i, |H i j|) * smoothIterBound H m * R := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le)]
          have htri : ‖∑ j ∈ Finset.Iic i, H i j • g (some j.castSucc)‖ ≤
              ∑ j ∈ Finset.Iic i, |H i j| * (2 * L * smoothIterBound H m * R) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs]
            have hj_le : j.val ≤ m := Fin.le_def.1 (Finset.mem_Iic.1 hj)
            have hj_lt : j.val < m + 1 := Nat.lt_succ_of_le hj_le
            have hj1 : j.val < N + 1 := by omega
            have hxj := ih j.val hj_lt hj1
            have hgj := (smoothPEP_point_grad_bound hL hgStar hq j.castSucc).1
            have hmono := smoothIterBound_mono H hj_le
            have hgj_le : ‖g (some j.castSucc)‖ ≤ 2 * L * smoothIterBound H m * R := by
              calc ‖g (some j.castSucc)‖ ≤ 2 * L * ‖x (some j.castSucc) - x none‖ := hgj
                _ ≤ 2 * L * (smoothIterBound H j.val * R) :=
                    mul_le_mul_of_nonneg_left hxj (by positivity)
                _ ≤ 2 * L * (smoothIterBound H m * R) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmono hR) (by positivity)
                _ = 2 * L * smoothIterBound H m * R := by ring
            exact mul_le_mul_of_nonneg_left hgj_le (abs_nonneg _)
          calc L⁻¹ * ‖∑ j ∈ Finset.Iic i, H i j • g (some j.castSucc)‖
              ≤ L⁻¹ * ∑ j ∈ Finset.Iic i, |H i j| * (2 * L * smoothIterBound H m * R) :=
                  mul_le_mul_of_nonneg_left htri (inv_nonneg.2 hL.le)
            _ = (L⁻¹ * (2 * L * smoothIterBound H m * R)) * ∑ j ∈ Finset.Iic i, |H i j| := by
                  rw [← Finset.sum_mul]; ring
            _ = 2 * (∑ j ∈ Finset.Iic i, |H i j|) * smoothIterBound H m * R := by
                  field_simp [hL.ne']
        have hi_bound : ‖x (some i.castSucc) - x none‖ ≤ smoothIterBound H m * R :=
          ih m (Nat.lt_succ_self m) hm1
        have hstep_le : ‖x (some ⟨m + 1, hn⟩) - x none‖ ≤
            (smoothIterBound H m +
              2 * (∑ j ∈ Finset.Iic i, |H i j|) * smoothIterBound H m) * R := by
          rw [hx_succ]
          refine (norm_sub_le _ _).trans ?_
          linarith
        refine hstep_le.trans (mul_le_mul_of_nonneg_right ?_ hR)
        dsimp only [smoothIterBound]
        rw [dite_eq_left hm]
        exact le_max_right _ _
  intro k
  have hxk : ‖x (some k) - x none‖ ≤ smoothIterBound H N * R := by
    have hk := hx_bound k.val k.isLt
    have hmono := smoothIterBound_mono H (Nat.le_of_lt_succ k.isLt)
    exact hk.trans (mul_le_mul_of_nonneg_right hmono hR)
  have hpt := smoothPEP_point_grad_bound hL hgStar hq k
  refine ⟨hxk, ?_, hpt.2.1, ?_⟩
  · calc ‖g (some k)‖ ≤ 2 * L * ‖x (some k) - x none‖ := hpt.1
      _ ≤ 2 * L * (smoothIterBound H N * R) := mul_le_mul_of_nonneg_left hxk (by positivity)
      _ = 2 * L * smoothIterBound H N * R := by ring
  · calc f (some k) - f none ≤ 2 * L * ‖x (some k) - x none‖ ^ 2 := hpt.2.2
      _ ≤ 2 * L * (smoothIterBound H N * R) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxk 2) (by positivity)

/-- Finiteness of `pSmoothPEP`: for `0 < L` and `0 ≤ R`, `pSmoothPEP E N H L R ≠ ⊤` and
`pSmoothPEP E N H L R ≠ ⊥`. -/
theorem pSmoothPEP_ne_top [CompleteSpace E] {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) :
    pSmoothPEP E N H L R ≠ ⊤ ∧ pSmoothPEP E N H L R ≠ ⊥ := by
  obtain ⟨K, _, hK⟩ := isSmoothPEPFiniteFeasible_bounds (E := E) H hL
  have hle : pSmoothPEP E N H L R ≤ ((2 * L * (K * R) ^ 2 : ℝ) : EReal) := by
    rw [pSmoothPEP_eq_finite H hL R]
    refine sSup_le ?_
    rintro _ ⟨x, g, f, hFeas, rfl⟩
    rw [EReal.coe_le_coe_iff]
    exact (hK hR x g f hFeas (Fin.last N)).2.2.2
  have hnn : 0 ≤ pSmoothPEP E N H L R := pSmoothPEP_nonneg H hL hR
  exact ⟨ne_of_lt (lt_of_le_of_lt hle (EReal.coe_lt_top _)),
    ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hnn)⟩

end SmoothPEPBounds

section ConvergenceTheorem

/-- **Eventual epismooth stability (`EpiSmooth.tex`, line 80)**:
a gradient method defined by `H` is eventually-epismooth-stable in `E` if for every `L > 0`,
there exist `Rbar > 0` and `C > 0` such that any `L`-epismooth trajectory with
`‖x₀ - x_★‖ ≤ R < Rbar` satisfies `‖x_i - x_★‖ ≤ C R`, `‖g_i‖ ≤ C L R`, and
`|f_i - f_★| ≤ C L R^2` for all `i`. -/
def IsEventuallyEpiSmoothStable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (H : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ Rbar C : ℝ, 0 < Rbar ∧ 0 < C ∧
    ∀ R : ℝ, 0 ≤ R → R < Rbar →
      ∀ (φ : E → EReal) (x : Fin (N + 1) → E) (xStar : E) (g : Fin (N + 1) → E),
        IsEpiSmooth (ENNReal.ofReal L) φ →
        ‖x 0 - xStar‖ ≤ R →
        φ xStar ≠ ⊥ → φ xStar ≠ ⊤ → (0 : E) ∈ Optimization.erealSubdifferential φ xStar →
        (∀ k : Fin (N + 1), φ (x k) ≠ ⊥ ∧ φ (x k) ≠ ⊤ ∧
          g k ∈ Optimization.erealSubdifferential φ (x k)) →
        IsEpiGMTrajectory x g H L →
        ∀ i : Fin (N + 1),
          ‖x i - xStar‖ ≤ C * R ∧
          ‖g i‖ ≤ C * L * R ∧
          |(φ (x i)).toReal - (φ xStar).toReal| ≤ C * L * R ^ 2

/-- Definitional unfolding of `IsEventuallyEpiSmoothStable`. -/
theorem isEventuallyEpiSmoothStable_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (H : Matrix (Fin N) (Fin N) ℝ) :
    IsEventuallyEpiSmoothStable E N H =
      (∀ L : ℝ, 0 < L → ∃ Rbar C : ℝ, 0 < Rbar ∧ 0 < C ∧
        ∀ R : ℝ, 0 ≤ R → R < Rbar →
          ∀ (φ : E → EReal) (x : Fin (N + 1) → E) (xStar : E) (g : Fin (N + 1) → E),
            IsEpiSmooth (ENNReal.ofReal L) φ →
            ‖x 0 - xStar‖ ≤ R →
            φ xStar ≠ ⊥ → φ xStar ≠ ⊤ → (0 : E) ∈ Optimization.erealSubdifferential φ xStar →
            (∀ k : Fin (N + 1), φ (x k) ≠ ⊥ ∧ φ (x k) ≠ ⊤ ∧
              g k ∈ Optimization.erealSubdifferential φ (x k)) →
            IsEpiGMTrajectory x g H L →
            ∀ i : Fin (N + 1),
              ‖x i - xStar‖ ≤ C * R ∧
              ‖g i‖ ≤ C * L * R ∧
              |(φ (x i)).toReal - (φ xStar).toReal| ≤ C * L * R ^ 2) := by rfl

private lemma pEpiSmoothPEP_rescale_double {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (R : ℝ) :
    pEpiSmoothPEP E N H L (η * R) =
      ((η ^ 2 : ℝ) : EReal) * pEpiSmoothPEP E N H (η ^ 2 * L) (R / η) := by
  have h1 := pEpiSmoothPEP_rescale (E := E) H hL hη R
  have h2 := pEpiSmoothPEP_rescale (E := E) H (mul_pos hη hL) hη (R / η)
  rw [show η * (R / η) = R by field_simp [hη.ne'],
    show η * (η * L) = η ^ 2 * L by ring] at h2
  rw [h1, h2, ← mul_assoc, ← EReal.coe_mul, show η * η = η ^ 2 by ring]

private lemma pEpiSmoothPEP_rescale_inv_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (R : ℝ) :
    pEpiSmoothPEP E N H (η ^ 2 * L) (R / η) =
      ((η⁻¹ ^ 2 : ℝ) : EReal) * pEpiSmoothPEP E N H L (η * R) := by
  rw [pEpiSmoothPEP_rescale_double H hL hη R, ← mul_assoc, ← EReal.coe_mul,
    show η⁻¹ ^ 2 * η ^ 2 = 1 by field_simp [hη.ne'], EReal.coe_one, one_mul]

private lemma pEpiSmoothPEP_toReal_rescale {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (R : ℝ) :
    η⁻¹ ^ 2 * (pEpiSmoothPEP E N H L (η * R)).toReal =
      (pEpiSmoothPEP E N H (η ^ 2 * L) (R / η)).toReal := by
  rw [pEpiSmoothPEP_rescale_double H hL hη R, EReal.toReal_mul, EReal.toReal_coe]
  rw [← mul_assoc, show η⁻¹ ^ 2 * η ^ 2 = 1 by field_simp [hη.ne'], one_mul]

private lemma epiGM_rescaled_tendsto_gm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (L : ℝ)
    {g₀ : E → E} (hg_cont : Continuous g₀)
    {x_gm : Fin (N + 1) → E} (h_gm : IsGMTrajectory x_gm (fun k ↦ g₀ (x_gm k)) H L)
    (u : ℝ → Fin (N + 1) → E)
    (hu0 : ∀ η : ℝ, u η 0 = x_gm 0)
    (hustep : ∀ (η : ℝ) (i : Fin N),
      u η i.succ = u η i.castSucc - L⁻¹ • ∑ j ∈ Finset.Iic i,
        (H i j / Real.sqrt (η ^ 2 * ‖g₀ (u η j.castSucc)‖ ^ 2 + 1)) • g₀ (u η j.castSucc)) :
    ∀ n : ℕ, (hn : n < N + 1) →
      Tendsto (fun η : ℝ ↦ u η ⟨n, hn⟩) (𝓝[>] 0) (𝓝 (x_gm ⟨n, hn⟩)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases n with
    | zero =>
      change Tendsto (fun η : ℝ ↦ u η 0) (𝓝[>] 0) (𝓝 (x_gm 0))
      simp only [hu0]
      exact tendsto_const_nhds
    | succ m =>
      have hm : m < N := by omega
      have hm1 : m < N + 1 := by omega
      let i : Fin N := ⟨m, hm⟩
      have hi_tend : Tendsto (fun η : ℝ ↦ u η i.castSucc) (𝓝[>] 0) (𝓝 (x_gm i.castSucc)) :=
        ih m (Nat.lt_succ_self m) hm1
      have hterm : ∀ j ∈ Finset.Iic i,
          Tendsto (fun η : ℝ ↦
            (H i j / Real.sqrt (η ^ 2 * ‖g₀ (u η j.castSucc)‖ ^ 2 + 1)) • g₀ (u η j.castSucc))
            (𝓝[>] 0) (𝓝 (H i j • g₀ (x_gm j.castSucc))) := by
        intro j hj
        have hj_lt : j.val < m + 1 := Nat.lt_succ_of_le (Fin.le_def.1 (Finset.mem_Iic.1 hj))
        have hj1 : j.val < N + 1 := by omega
        have hj_tend : Tendsto (fun η : ℝ ↦ u η j.castSucc) (𝓝[>] 0) (𝓝 (x_gm j.castSucc)) :=
          ih j.val hj_lt hj1
        have hgj :
            Tendsto (fun η : ℝ ↦ g₀ (u η j.castSucc)) (𝓝[>] 0) (𝓝 (g₀ (x_gm j.castSucc))) :=
          (hg_cont.continuousAt.tendsto).comp hj_tend
        have hnorm2 : Tendsto (fun η : ℝ ↦ η ^ 2 * ‖g₀ (u η j.castSucc)‖ ^ 2 + 1) (𝓝[>] 0)
            (𝓝 ((0 : ℝ) ^ 2 * ‖g₀ (x_gm j.castSucc)‖ ^ 2 + 1)) :=
          ((((continuous_id.pow 2).tendsto' 0 (0 ^ 2) rfl).mono_left nhdsWithin_le_nhds).mul
            (hgj.norm.pow 2)).add tendsto_const_nhds
        have hsqrt : Tendsto (fun η : ℝ ↦ Real.sqrt (η ^ 2 * ‖g₀ (u η j.castSucc)‖ ^ 2 + 1))
            (𝓝[>] 0) (𝓝 1) := by
          have h0 : Real.sqrt ((0 : ℝ) ^ 2 * ‖g₀ (x_gm j.castSucc)‖ ^ 2 + 1) = 1 := by norm_num
          simpa only [h0] using hnorm2.sqrt
        have hcoef : Tendsto
            (fun η : ℝ ↦ H i j / Real.sqrt (η ^ 2 * ‖g₀ (u η j.castSucc)‖ ^ 2 + 1))
            (𝓝[>] 0) (𝓝 (H i j)) := by
          simp_rw [div_eq_mul_inv]
          simpa only [mul_one, inv_one] using
            (tendsto_const_nhds (x := H i j)).mul (hsqrt.inv₀ one_ne_zero)
        exact hcoef.smul hgj
      have hsum : Tendsto (fun η : ℝ ↦ ∑ j ∈ Finset.Iic i,
            (H i j / Real.sqrt (η ^ 2 * ‖g₀ (u η j.castSucc)‖ ^ 2 + 1)) • g₀ (u η j.castSucc))
          (𝓝[>] 0) (𝓝 (∑ j ∈ Finset.Iic i, H i j • g₀ (x_gm j.castSucc))) :=
        tendsto_finset_sum_nhds _ hterm
      have htotal : Tendsto (fun η : ℝ ↦ u η i.castSucc - L⁻¹ • ∑ j ∈ Finset.Iic i,
            (H i j / Real.sqrt (η ^ 2 * ‖g₀ (u η j.castSucc)‖ ^ 2 + 1)) • g₀ (u η j.castSucc))
          (𝓝[>] 0)
          (𝓝 (x_gm i.castSucc - L⁻¹ • ∑ j ∈ Finset.Iic i, H i j • g₀ (x_gm j.castSucc))) :=
        hi_tend.sub (hsum.const_smul L⁻¹)
      have hgm_i : x_gm i.succ =
          x_gm i.castSucc - L⁻¹ • ∑ j ∈ Finset.Iic i, H i j • g₀ (x_gm j.castSucc) := by
        have h_gm' := h_gm
        rw [isGMTrajectory_def] at h_gm'
        have := h_gm' i
        rwa [gmNext_def] at this
      have hsucc_eq : (fun η : ℝ ↦ u η ⟨m + 1, hn⟩) = fun η : ℝ ↦ u η i.castSucc - L⁻¹ •
          ∑ j ∈ Finset.Iic i,
            (H i j / Real.sqrt (η ^ 2 * ‖g₀ (u η j.castSucc)‖ ^ 2 + 1)) •
              g₀ (u η j.castSucc) :=
        funext fun η ↦ hustep η i
      rw [hsucc_eq]
      change Tendsto _ (𝓝[>] 0) (𝓝 (x_gm i.succ))
      rwa [hgm_i]

private noncomputable def scaledEpiStage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L : ℝ) (g₀ : E → E) (x₀ : E) (η : ℝ) :
    ℕ → ℕ → E
  | 0, _ => x₀
  | m + 1, k =>
    let prev := scaledEpiStage H L g₀ x₀ η m
    if k ≤ m then prev k
    else if hm : m < N then
      prev m - L⁻¹ • ∑ j ∈ Finset.Iic (⟨m, hm⟩ : Fin N),
        (H ⟨m, hm⟩ j / Real.sqrt (η ^ 2 * ‖g₀ (prev j.val)‖ ^ 2 + 1)) • g₀ (prev j.val)
    else prev m

private lemma scaledEpiStage_succ_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L : ℝ) (g₀ : E → E) (x₀ : E) (η : ℝ)
    {k m : ℕ} (hkm : k ≤ m) :
    scaledEpiStage H L g₀ x₀ η (m + 1) k = scaledEpiStage H L g₀ x₀ η m k := by
  dsimp only [scaledEpiStage]
  split_ifs
  rfl

private lemma scaledEpiStage_stable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L : ℝ) (g₀ : E → E) (x₀ : E) (η : ℝ) :
    ∀ {k m : ℕ}, k ≤ m → scaledEpiStage H L g₀ x₀ η m k = scaledEpiStage H L g₀ x₀ η k k := by
  intro k m hkm
  induction hkm with
  | refl => rfl
  | @step m' hk ih => exact (scaledEpiStage_succ_of_le H L g₀ x₀ η hk).trans ih

private lemma scaledEpiStage_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L : ℝ) (g₀ : E → E) (x₀ : E) (η : ℝ) :
    scaledEpiStage H L g₀ x₀ η N 0 = x₀ := by
  rw [scaledEpiStage_stable H L g₀ x₀ η (Nat.zero_le N)]
  rfl

private lemma scaledEpiStage_succ_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L : ℝ) (g₀ : E → E) (x₀ : E) (η : ℝ) (i : Fin N) :
    scaledEpiStage H L g₀ x₀ η N (i.val + 1) =
      scaledEpiStage H L g₀ x₀ η N i.val - L⁻¹ • ∑ j ∈ Finset.Iic i,
        (H i j / Real.sqrt (η ^ 2 * ‖g₀ (scaledEpiStage H L g₀ x₀ η N j.val)‖ ^ 2 + 1)) •
          g₀ (scaledEpiStage H L g₀ x₀ η N j.val) := by
  rw [scaledEpiStage_stable H L g₀ x₀ η i.isLt]
  have hstep : scaledEpiStage H L g₀ x₀ η (i.val + 1) (i.val + 1) =
      scaledEpiStage H L g₀ x₀ η i.val i.val - L⁻¹ • ∑ j ∈ Finset.Iic i,
        (H i j / Real.sqrt (η ^ 2 * ‖g₀ (scaledEpiStage H L g₀ x₀ η i.val j.val)‖ ^ 2 + 1)) •
          g₀ (scaledEpiStage H L g₀ x₀ η i.val j.val) := by
    dsimp only [scaledEpiStage]
    rw [ite_eq_right (Nat.not_succ_le_self i.val), dite_eq_left i.isLt]
  rw [hstep, ← scaledEpiStage_stable H L g₀ x₀ η (Nat.le_of_lt i.isLt)]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le_i : j.val ≤ i.val := Fin.le_def.1 (Finset.mem_Iic.1 hj)
  have hj1 := scaledEpiStage_stable H L g₀ x₀ η hj_le_i
  have hj2 := scaledEpiStage_stable H L g₀ x₀ η (hj_le_i.trans (Nat.le_of_lt i.isLt))
  rw [hj1, ← hj2]

private lemma epiSmoothPEP_eventually_ge_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ((pSmoothPEP E N H L R).toReal - ε : EReal) ≤
        pEpiSmoothPEP E N H (η ^ 2 * L) (R / η) := by
  have hS_ne := pSmoothPEP_ne_top (E := E) H hL hR
  have hS_coe : pSmoothPEP E N H L R = ((pSmoothPEP E N H L R).toReal : EReal) :=
    (EReal.coe_toReal hS_ne.1 hS_ne.2).symm
  have hlt : ((pSmoothPEP E N H L R).toReal - ε / 2 : ℝ) < (pSmoothPEP E N H L R).toReal := by
    linarith
  have hltE : (((pSmoothPEP E N H L R).toReal - ε / 2 : ℝ) : EReal) <
      sSup {v : EReal | ∃ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ),
        IsSmoothPEPFiniteFeasible H L R x g f ∧
        v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)} := by
    rw [← pSmoothPEP_eq_finite H hL R, hS_coe, EReal.coe_lt_coe_iff]; exact hlt
  rw [lt_sSup_iff] at hltE
  rcases hltE with ⟨v, ⟨x_f, g_f, f_f, hFeas_f, rfl⟩, hv_gt⟩
  have hgt_sub : (pSmoothPEP E N H L R).toReal - ε / 2 <
      f_f (some (Fin.last N)) - f_f none := EReal.coe_lt_coe_iff.1 hv_gt
  rw [isSmoothPEPFiniteFeasible_def] at hFeas_f
  rcases hFeas_f with ⟨hx0_f, hgStar_f, htraj_f, hq_f⟩
  have hFunc : IsFuncInterpolable 0 (ENNReal.ofReal L) x_f g_f f_f := by
    rw [funcInterp_zero_lt_iff hL]
    intro k l
    have hkl := hq_f k l
    rw [qHatFunc_zero] at hkl
    linarith
  rw [isFuncInterpolable_iff] at hFunc
  obtain ⟨φ₀, hφ₀, hmatch⟩ := hFunc
  obtain ⟨hcoe₀, hcv₀, hLip₀, _, hsub₀⟩ := inFuncClass_real_regularity ENNReal.ofReal_ne_top hφ₀
  let f₀ : E → ℝ := fun z ↦ (φ₀ z).toReal
  let g₀ : E → E := gradient f₀
  have hLip₀' : TauCeti.HasLipschitzGrad L f₀ g₀ := by
    simpa [ENNReal.toReal_ofReal hL.le] using hLip₀
  have hfi : ∀ k, f₀ (x_f k) = f_f k := fun k ↦ by
    have h1 := (hmatch k).1
    rw [hcoe₀ (x_f k), EReal.coe_eq_coe_iff] at h1
    exact h1
  have hgi : ∀ k, g₀ (x_f k) = g_f k := fun k ↦ (hsub₀ (x_f k) (g_f k)).1 (hmatch k).2
  have h_gm : IsGMTrajectory (fun k ↦ x_f (some k)) (fun k ↦ g₀ (x_f (some k))) H L := by
    rw [isGMTrajectory_def]
    intro i
    have htraj_f' := htraj_f
    rw [isGMTrajectory_def] at htraj_f'
    have hi := htraj_f' i
    rw [gmNext_def] at hi ⊢
    convert hi using 2
    congr 1; apply Finset.sum_congr rfl; intro j _
    rw [hgi (some j.castSucc)]
  let u : ℝ → Fin (N + 1) → E := fun η k ↦ scaledEpiStage H L g₀ (x_f (some 0)) η N k.val
  have hu0 : ∀ η : ℝ, u η 0 = x_f (some 0) := fun η ↦ scaledEpiStage_zero H L g₀ (x_f (some 0)) η
  have hustep : ∀ (η : ℝ) (i : Fin N),
      u η i.succ = u η i.castSucc - L⁻¹ • ∑ j ∈ Finset.Iic i,
        (H i j / Real.sqrt (η ^ 2 * ‖g₀ (u η j.castSucc)‖ ^ 2 + 1)) • g₀ (u η j.castSucc) :=
    fun η i ↦ scaledEpiStage_succ_eq H L g₀ (x_f (some 0)) η i
  have hu_lim : Tendsto (fun η : ℝ ↦ u η (Fin.last N)) (𝓝[>] 0) (𝓝 (x_f (some (Fin.last N)))) :=
    epiGM_rescaled_tendsto_gm L hLip₀'.continuous_grad h_gm u hu0 hustep N (Nat.lt_succ_self N)
  have hf_lim : Tendsto (fun η : ℝ ↦ f₀ (u η (Fin.last N)) - f₀ (x_f none)) (𝓝[>] 0)
      (𝓝 (f_f (some (Fin.last N)) - f_f none)) := by
    have hcont : Continuous f₀ := hLip₀'.continuous
    have h1 : Tendsto (fun η : ℝ ↦ f₀ (u η (Fin.last N)) - f₀ (x_f none)) (𝓝[>] 0)
        (𝓝 (f₀ (x_f (some (Fin.last N))) - f₀ (x_f none))) :=
      ((hcont.continuousAt.tendsto).comp hu_lim).sub (tendsto_const_nhds (x := f₀ (x_f none)))
    have h2 : f₀ (x_f (some (Fin.last N))) - f₀ (x_f none) =
        f_f (some (Fin.last N)) - f_f none := by
      rw [hfi (some (Fin.last N)), hfi none]
    exact h2 ▸ h1
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (pSmoothPEP E N H L R).toReal - ε ≤ f₀ (u η (Fin.last N)) - f₀ (x_f none) := by
    have hlt2 : (pSmoothPEP E N H L R).toReal - ε < f_f (some (Fin.last N)) - f_f none := by
      linarith
    exact hf_lim.eventually (Ici_mem_nhds hlt2)
  filter_upwards [self_mem_nhdsWithin, hev] with η (hη : 0 < η) hfη
  let φη : E → EReal := fun z ↦ (f₀ (η • z) : EReal)
  let xη : Fin (N + 1) → E := fun k ↦ η⁻¹ • u η k
  let xStarη : E := η⁻¹ • x_f none
  let gη : Fin (N + 1) → E := fun k ↦ η • g₀ (u η k)
  have hfη_cv : ConvexOn ℝ univ (fun z ↦ f₀ (η • z)) :=
    ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ by
      change f₀ (η • (s • a + t • b)) ≤ s * f₀ (η • a) + t * f₀ (η • b)
      rw [show η • (s • a + t • b) = s • (η • a) + t • (η • b) by module]
      exact hcv₀.2 trivial trivial hs ht hst⟩
  have hfη_deriv : ∀ z : E, HasFDerivAt (fun w ↦ f₀ (η • w)) (innerSL ℝ (η • g₀ (η • z))) z :=
    fun z ↦ (((hLip₀'.hasFDerivAt (η • z)).comp z
      ((hasFDerivAt_id z).const_smul η)).congr_fderiv <| by ext w; simp)
  have hη2L : 0 < η ^ 2 * L := by positivity
  have hfη_Lip : TauCeti.HasLipschitzGrad (η ^ 2 * L) (fun w ↦ f₀ (η • w))
      (fun w ↦ η • g₀ (η • w)) :=
    ⟨hη2L.le, hfη_deriv, fun a b ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hη.le]
      calc η * ‖g₀ (η • a) - g₀ (η • b)‖
          ≤ η * (L * ‖η • a - η • b‖) := mul_le_mul_of_nonneg_left (hLip₀'.lipschitz _ _) hη.le
        _ = (η ^ 2 * L) * ‖a - b‖ := by
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg hη.le]; ring⟩
  have hφ_sm : IsEpiSmooth (ENNReal.ofReal (η ^ 2 * L)) φη :=
    isEpiSmooth_of_hasLipschitzGrad hη2L hfη_cv hfη_Lip
  have hx0η : ‖xη 0 - xStarη‖ ≤ R / η := by
    dsimp only [xη, xStarη]
    rw [hu0 η, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hx0_f (inv_nonneg.2 hη.le)
  have hsubη : ∀ z : E, η • g₀ (η • z) ∈ Optimization.erealSubdifferential φη z := fun z ↦ by
    rw [Optimization.erealSubdifferential_def]
    exact (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      (g := fun w ↦ η • g₀ (η • w)) hfη_cv (hfη_deriv z)).2 rfl
  have hgStarη : (0 : E) ∈ Optimization.erealSubdifferential φη xStarη := by
    have h0 : η • g₀ (η • xStarη) = 0 := by
      dsimp only [xStarη]; rw [smul_inv_smul₀ hη.ne', hgi none, hgStar_f, smul_zero]
    rw [← h0]; exact hsubη xStarη
  have hgkη : ∀ k : Fin (N + 1), φη (xη k) ≠ ⊥ ∧ φη (xη k) ≠ ⊤ ∧
      gη k ∈ Optimization.erealSubdifferential φη (xη k) := fun k ↦ by
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
    have h1 : gη k = η • g₀ (η • xη k) := by
      dsimp only [gη, xη]; rw [smul_inv_smul₀ hη.ne']
    rw [h1]; exact hsubη (xη k)
  have htrajη : IsEpiGMTrajectory xη gη H (η ^ 2 * L) := by
    rw [isEpiGMTrajectory_def]; intro i; rw [epiGMNext_def]
    dsimp only [xη, gη]
    rw [hustep η i, smul_sub, smul_smul]
    congr 1
    have hscale_inv : η⁻¹ * L⁻¹ = (η ^ 2 * L)⁻¹ * η := by
      field_simp [hη.ne', hL.ne']
    rw [hscale_inv, ← smul_smul]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnorm : ‖η • g₀ (u η j.castSucc)‖ ^ 2 = η ^ 2 * ‖g₀ (u η j.castSucc)‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hnorm, smul_smul, smul_smul]
    congr 1; ring
  have hInst : IsEpiSmoothPEPInstance H (η ^ 2 * L) (R / η) φη xη xStarη := by
    rw [isEpiSmoothPEPInstance_def]
    exact ⟨hφ_sm, hx0η, EReal.coe_ne_bot _, EReal.coe_ne_top _, hgStarη, gη, hgkη, htrajη⟩
  have hval : ((f₀ (u η (Fin.last N)) - f₀ (x_f none) : ℝ) : EReal) =
      (((φη (xη (Fin.last N))).toReal - (φη xStarη).toReal : ℝ) : EReal) := by
    dsimp only [φη, xη, xStarη]
    rw [smul_inv_smul₀ hη.ne', smul_inv_smul₀ hη.ne', EReal.toReal_coe, EReal.toReal_coe]
  refine (EReal.coe_le_coe_iff.2 hfη).trans ?_
  rw [hval, pEpiSmoothPEP_def]
  exact le_sSup ⟨φη, xη, xStarη, hInst, rfl⟩

private lemma pEpiSmoothPEP_eventually_le_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hStab : IsEventuallyEpiSmoothStable E N H) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    ∃ C > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (pEpiSmoothPEP E N H (η ^ 2 * L) (R / η)).toReal ≤ C * L * R ^ 2 ∧
      pEpiSmoothPEP E N H (η ^ 2 * L) (R / η) ≠ ⊤ ∧
      pEpiSmoothPEP E N H (η ^ 2 * L) (R / η) ≠ ⊥ := by
  obtain ⟨Rbar, C, hRbar, hC, hBound⟩ := hStab L hL
  have hmem : ∀ᶠ η in 𝓝[>] (0 : ℝ), η * R < Rbar := by
    have hlt : ∀ᶠ η in 𝓝 (0 : ℝ), η * R < Rbar :=
      ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually
        (Iio_mem_nhds hRbar)
    exact hlt.filter_mono nhdsWithin_le_nhds
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hmem] with η (hη : 0 < η) hηR_lt
  have hηL : 0 < η ^ 2 * L := by positivity
  have hηR_nn : 0 ≤ η * R := by positivity
  have hLE_top : pEpiSmoothPEP E N H L (η * R) ≤ ((C * L * (η * R) ^ 2 : ℝ) : EReal) := by
    rw [pEpiSmoothPEP_def]
    refine sSup_le ?_
    rintro _ ⟨φ, x, xStar, hInst, rfl⟩
    rw [isEpiSmoothPEPInstance_def] at hInst
    rcases hInst with ⟨hφ, hx0, hbotS, htopS, hgStar, g, hg, htraj⟩
    rw [EReal.coe_le_coe_iff]
    have hbd := hBound (η * R) hηR_nn hηR_lt φ x xStar g hφ hx0 hbotS htopS hgStar hg htraj
      (Fin.last N)
    exact (le_abs_self _).trans hbd.2.2
  have hresc_le : pEpiSmoothPEP E N H (η ^ 2 * L) (R / η) ≤ ((C * L * R ^ 2 : ℝ) : EReal) := by
    rw [pEpiSmoothPEP_rescale_inv_sq H hL hη R]
    calc ((η⁻¹ ^ 2 : ℝ) : EReal) * pEpiSmoothPEP E N H L (η * R)
        ≤ ((η⁻¹ ^ 2 : ℝ) : EReal) * ((C * L * (η * R) ^ 2 : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left hLE_top (EReal.coe_nonneg.2 (by positivity))
      _ = ((C * L * R ^ 2 : ℝ) : EReal) := by
          rw [← EReal.coe_mul]; congr 1; field_simp [hη.ne']
  have hnn : 0 ≤ pEpiSmoothPEP E N H (η ^ 2 * L) (R / η) :=
    (pEpiSmoothRepairedSDP_bounds (E := E) H hηL (by positivity : 0 ≤ R / η)).1
  have hne_top : pEpiSmoothPEP E N H (η ^ 2 * L) (R / η) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hresc_le (EReal.coe_lt_top _))
  have hne_bot : pEpiSmoothPEP E N H (η ^ 2 * L) (R / η) ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hnn)
  have hcoe : pEpiSmoothPEP E N H (η ^ 2 * L) (R / η) =
      ((pEpiSmoothPEP E N H (η ^ 2 * L) (R / η)).toReal : EReal) :=
    (EReal.coe_toReal hne_top hne_bot).symm
  refine ⟨?_, hne_top, hne_bot⟩
  rw [hcoe, EReal.coe_le_coe_iff] at hresc_le
  exact hresc_le

private lemma exists_seq_tendsto_of_eventually_not {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hStab : IsEventuallyEpiSmoothStable E N H)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ¬ (∃ᶠ η in 𝓝[>] (0 : ℝ),
        (pSmoothPEP E N H L R).toReal + ε ≤
          (pEpiSmoothPEP E N H (η ^ 2 * L) (R / η)).toReal) := by
  intro hfreq
  obtain ⟨Rbar, C, hRbar, hC, hBound⟩ := hStab L hL
  have hev_small : ∀ᶠ η in 𝓝[>] (0 : ℝ), η * R < Rbar := by
    have hlt : ∀ᶠ η in 𝓝 (0 : ℝ), η * R < Rbar :=
      ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually
        (Iio_mem_nhds hRbar)
    exact hlt.filter_mono nhdsWithin_le_nhds
  have hmem_pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hfreq' : ∃ᶠ η in 𝓝[>] (0 : ℝ),
      0 < η ∧ η * R < Rbar ∧
      (pSmoothPEP E N H L R).toReal + ε ≤
        (pEpiSmoothPEP E N H (η ^ 2 * L) (R / η)).toReal :=
    (hfreq.and_eventually (hmem_pos.and hev_small)).mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩
  obtain ⟨η, hη_lim, hη_prop⟩ := exists_seq_forall_of_frequently hfreq'
  have hη_pos : ∀ m : ℕ, 0 < η m := fun m ↦ (hη_prop m).1
  have hηR_lt : ∀ m : ℕ, η m * R < Rbar := fun m ↦ (hη_prop m).2.1
  have hgap_ge : ∀ m : ℕ,
      (pSmoothPEP E N H L R).toReal + ε ≤
        (pEpiSmoothPEP E N H (η m ^ 2 * L) (R / η m)).toReal :=
    fun m ↦ (hη_prop m).2.2
  have hpick : ∀ m : ℕ, ∃ (φ : E → EReal) (x : Fin (N + 1) → E) (xStar : E) (g : Fin (N + 1) → E),
      IsEpiSmooth (ENNReal.ofReal L) φ ∧
      ‖x 0 - xStar‖ ≤ η m * R ∧
      φ xStar ≠ ⊥ ∧ φ xStar ≠ ⊤ ∧ (0 : E) ∈ Optimization.erealSubdifferential φ xStar ∧
      (∀ k : Fin (N + 1), φ (x k) ≠ ⊥ ∧ φ (x k) ≠ ⊤ ∧
        g k ∈ Optimization.erealSubdifferential φ (x k)) ∧
      IsEpiGMTrajectory x g H L ∧
      (pSmoothPEP E N H L R).toReal + ε / 2 ≤
        (η m)⁻¹ ^ 2 * ((φ (x (Fin.last N))).toReal - (φ xStar).toReal) := by
    intro m
    have hηm := hη_pos m
    have hηm2_pos : 0 < η m ^ 2 := sq_pos_of_pos hηm
    have hresc_eq := pEpiSmoothPEP_toReal_rescale (E := E) H hL hηm R
    have hLE_top : pEpiSmoothPEP E N H L (η m * R) ≤
        ((C * L * (η m * R) ^ 2 : ℝ) : EReal) := by
      rw [pEpiSmoothPEP_def]
      refine sSup_le ?_
      rintro _ ⟨φ, x, xStar, hInst, rfl⟩
      rw [isEpiSmoothPEPInstance_def] at hInst
      rcases hInst with ⟨hφ, hx0, hbotS, htopS, hgStar, g, hg, htraj⟩
      rw [EReal.coe_le_coe_iff]
      exact (le_abs_self _).trans
        (hBound (η m * R) (by positivity) (hηR_lt m) φ x xStar g hφ hx0 hbotS htopS
          hgStar hg htraj (Fin.last N)).2.2
    have hnn_L : 0 ≤ pEpiSmoothPEP E N H L (η m * R) :=
      (pEpiSmoothRepairedSDP_bounds (E := E) H hL (by positivity : 0 ≤ η m * R)).1
    have hne_top_L : pEpiSmoothPEP E N H L (η m * R) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hLE_top (EReal.coe_lt_top _))
    have hne_bot_L : pEpiSmoothPEP E N H L (η m * R) ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hnn_L)
    have hcoe_L : pEpiSmoothPEP E N H L (η m * R) =
        ((pEpiSmoothPEP E N H L (η m * R)).toReal : EReal) :=
      (EReal.coe_toReal hne_top_L hne_bot_L).symm
    have hlt_real : η m ^ 2 * ((pSmoothPEP E N H L R).toReal + ε / 2) <
        (pEpiSmoothPEP E N H L (η m * R)).toReal := by
      have h1 : (pSmoothPEP E N H L R).toReal + ε / 2 <
          (η m)⁻¹ ^ 2 * (pEpiSmoothPEP E N H L (η m * R)).toReal := by
        rw [hresc_eq]; linarith [hgap_ge m]
      have hmul := mul_lt_mul_of_pos_left h1 hηm2_pos
      have hlhs : η m ^ 2 * ((η m)⁻¹ ^ 2 * (pEpiSmoothPEP E N H L (η m * R)).toReal) =
          (pEpiSmoothPEP E N H L (η m * R)).toReal := by
        field_simp [hηm.ne']
      linarith
    have hltE : ((η m ^ 2 * ((pSmoothPEP E N H L R).toReal + ε / 2) : ℝ) : EReal) <
        pEpiSmoothPEP E N H L (η m * R) := by
      rw [hcoe_L, EReal.coe_lt_coe_iff]; exact hlt_real
    rw [pEpiSmoothPEP_def, lt_sSup_iff] at hltE
    rcases hltE with ⟨_, ⟨φ, x, xStar, hInst, rfl⟩, hv⟩
    rw [isEpiSmoothPEPInstance_def] at hInst
    rcases hInst with ⟨hφ, hx0, hbotS, htopS, hgStar, g, hg, htraj⟩
    rw [EReal.coe_lt_coe_iff] at hv
    refine ⟨φ, x, xStar, g, hφ, hx0, hbotS, htopS, hgStar, hg, htraj, ?_⟩
    have hmul := mul_lt_mul_of_pos_left hv (by positivity : 0 < (η m)⁻¹ ^ 2)
    have hrhs : (η m)⁻¹ ^ 2 * (η m ^ 2 * ((pSmoothPEP E N H L R).toReal + ε / 2)) =
        (pSmoothPEP E N H L R).toReal + ε / 2 := by
      field_simp [hηm.ne']
    linarith
  choose φm xm xStarm gm hφm hx0m hbotSm htopSm hgStarm hgm htrajm hvalm using hpick
  let xTil : ℕ → Option (Fin (N + 1)) → E := fun m k ↦ match k with
    | none => 0
    | some j => (η m)⁻¹ • (xm m j - xStarm m)
  let gTil : ℕ → Option (Fin (N + 1)) → E := fun m k ↦ match k with
    | none => 0
    | some j => (η m)⁻¹ • gm m j
  let fTil : ℕ → Option (Fin (N + 1)) → ℝ := fun m k ↦ match k with
    | none => 0
    | some j => (η m)⁻¹ ^ 2 * ((φm m (xm m j)).toReal - (φm m (xStarm m)).toReal)
  have hBds : ∀ m : ℕ, ∀ j : Fin (N + 1),
      ‖xTil m (some j)‖ ≤ C * R ∧
      ‖gTil m (some j)‖ ≤ C * L * R ∧
      |fTil m (some j)| ≤ C * L * R ^ 2 := fun m j ↦ by
    have hηm := hη_pos m
    have hbd := hBound (η m * R) (by positivity) (hηR_lt m) (φm m) (xm m) (xStarm m) (gm m)
      (hφm m) (hx0m m) (hbotSm m) (htopSm m) (hgStarm m) (hgm m) (htrajm m) j
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [xTil]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hηm.le)]
      calc (η m)⁻¹ * ‖xm m j - xStarm m‖ ≤ (η m)⁻¹ * (C * (η m * R)) :=
            mul_le_mul_of_nonneg_left hbd.1 (inv_nonneg.2 hηm.le)
        _ = C * R := by field_simp [hηm.ne']
    · dsimp only [gTil]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hηm.le)]
      calc (η m)⁻¹ * ‖gm m j‖ ≤ (η m)⁻¹ * (C * L * (η m * R)) :=
            mul_le_mul_of_nonneg_left hbd.2.1 (inv_nonneg.2 hηm.le)
        _ = C * L * R := by field_simp [hηm.ne']
    · dsimp only [fTil]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (η m)⁻¹ ^ 2)]
      calc (η m)⁻¹ ^ 2 * |(φm m (xm m j)).toReal - (φm m (xStarm m)).toReal|
          ≤ (η m)⁻¹ ^ 2 * (C * L * (η m * R) ^ 2) :=
            mul_le_mul_of_nonneg_left hbd.2.2 (by positivity)
        _ = C * L * R ^ 2 := by field_simp [hηm.ne']
  let Kbox : Set ((Fin (N + 1) → E) × (Fin (N + 1) → E) × (Fin (N + 1) → ℝ)) :=
    (Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : E) (C * R)) ×ˢ
    (Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : E) (C * L * R)) ×ˢ
    (Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℝ) (C * L * R ^ 2))
  have hKbox_comp : IsCompact Kbox :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 (C * R)).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 (C * L * R)).prod
        (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 (C * L * R ^ 2)))
  let seq : ℕ → (Fin (N + 1) → E) × (Fin (N + 1) → E) × (Fin (N + 1) → ℝ) :=
    fun m ↦ (fun j ↦ xTil m (some j), fun j ↦ gTil m (some j), fun j ↦ fTil m (some j))
  have hseq_mem : ∀ m : ℕ, seq m ∈ Kbox := fun m ↦ by
    refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_, fun j _ ↦ ?_⟩
    · simpa [mem_closedBall_zero_iff] using (hBds m j).1
    · simpa [mem_closedBall_zero_iff] using (hBds m j).2.1
    · simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using (hBds m j).2.2
  obtain ⟨⟨xLimS, gLimS, fLimS⟩, -, ψ, hψ_mono, hψ_lim⟩ := hKbox_comp.tendsto_subseq hseq_mem
  have hx_lim : ∀ j : Fin (N + 1),
      Tendsto (fun m ↦ xTil (ψ m) (some j)) atTop (𝓝 (xLimS j)) := fun j ↦
    (continuous_apply j).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hψ_lim)
  have hg_lim : ∀ j : Fin (N + 1),
      Tendsto (fun m ↦ gTil (ψ m) (some j)) atTop (𝓝 (gLimS j)) := fun j ↦
    (continuous_apply j).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hψ_lim))
  have hf_lim : ∀ j : Fin (N + 1),
      Tendsto (fun m ↦ fTil (ψ m) (some j)) atTop (𝓝 (fLimS j)) := fun j ↦
    (continuous_apply j).continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hψ_lim))
  let xLim : Option (Fin (N + 1)) → E | none => 0 | some j => xLimS j
  let gLim : Option (Fin (N + 1)) → E | none => 0 | some j => gLimS j
  let fLim : Option (Fin (N + 1)) → ℝ | none => 0 | some j => fLimS j
  have hx_lim_opt : ∀ k : Option (Fin (N + 1)),
      Tendsto (fun m ↦ xTil (ψ m) k) atTop (𝓝 (xLim k)) := fun k ↦ by
    cases k with | none => exact tendsto_const_nhds | some j => exact hx_lim j
  have hg_lim_opt : ∀ k : Option (Fin (N + 1)),
      Tendsto (fun m ↦ gTil (ψ m) k) atTop (𝓝 (gLim k)) := fun k ↦ by
    cases k with | none => exact tendsto_const_nhds | some j => exact hg_lim j
  have hf_lim_opt : ∀ k : Option (Fin (N + 1)),
      Tendsto (fun m ↦ fTil (ψ m) k) atTop (𝓝 (fLim k)) := fun k ↦ by
    cases k with | none => exact tendsto_const_nhds | some j => exact hf_lim j
  have hηψ_lim : Tendsto (fun m ↦ η (ψ m)) atTop (𝓝[>] 0) :=
    hη_lim.comp hψ_mono.tendsto_atTop
  have hηψ_zero : Tendsto (fun m ↦ η (ψ m)) atTop (𝓝 0) :=
    hηψ_lim.mono_right nhdsWithin_le_nhds
  have hx0_lim : ‖xLim (some 0) - xLim none‖ ≤ R := by
    have hnorm : Tendsto (fun m ↦ ‖xTil (ψ m) (some 0) - xTil (ψ m) none‖) atTop
        (𝓝 ‖xLim (some 0) - xLim none‖) :=
      ((hx_lim_opt (some 0)).sub (hx_lim_opt none)).norm
    refine le_of_tendsto hnorm (Eventually.of_forall fun m ↦ ?_)
    have hηm := hη_pos (ψ m)
    dsimp only [xTil]
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hηm.le)]
    calc (η (ψ m))⁻¹ * ‖xm (ψ m) 0 - xStarm (ψ m)‖ ≤ (η (ψ m))⁻¹ * (η (ψ m) * R) :=
          mul_le_mul_of_nonneg_left (hx0m (ψ m)) (inv_nonneg.2 hηm.le)
      _ = R := by field_simp [hηm.ne']
  have htraj_lim : IsGMTrajectory (fun k ↦ xLim (some k)) (fun k ↦ gLim (some k)) H L := by
    rw [isGMTrajectory_def]; intro i; rw [gmNext_def]
    have hterm : ∀ j ∈ Finset.Iic i,
        Tendsto (fun m ↦
          (H i j / Real.sqrt (η (ψ m) ^ 2 * ‖gTil (ψ m) (some j.castSucc)‖ ^ 2 + 1)) •
            gTil (ψ m) (some j.castSucc))
          atTop (𝓝 (H i j • gLim (some j.castSucc))) := by
      intro j _
      have hnorm2 : Tendsto
          (fun m ↦ η (ψ m) ^ 2 * ‖gTil (ψ m) (some j.castSucc)‖ ^ 2 + 1) atTop
          (𝓝 ((0 : ℝ) ^ 2 * ‖gLim (some j.castSucc)‖ ^ 2 + 1)) :=
        (((hηψ_zero.pow 2).mul ((hg_lim j.castSucc).norm.pow 2)).add tendsto_const_nhds)
      have hsqrt : Tendsto
          (fun m ↦ Real.sqrt (η (ψ m) ^ 2 * ‖gTil (ψ m) (some j.castSucc)‖ ^ 2 + 1)) atTop
          (𝓝 1) := by
        have h0 : Real.sqrt ((0 : ℝ) ^ 2 * ‖gLim (some j.castSucc)‖ ^ 2 + 1) = 1 := by norm_num
        simpa only [h0] using hnorm2.sqrt
      have hcoef : Tendsto
          (fun m ↦ H i j / Real.sqrt (η (ψ m) ^ 2 * ‖gTil (ψ m) (some j.castSucc)‖ ^ 2 + 1))
          atTop (𝓝 (H i j)) := by
        simp_rw [div_eq_mul_inv]
        simpa only [mul_one, inv_one] using
          (tendsto_const_nhds (x := H i j)).mul (hsqrt.inv₀ one_ne_zero)
      exact hcoef.smul (hg_lim j.castSucc)
    have hrhs : Tendsto (fun m ↦ xTil (ψ m) (some i.castSucc) - L⁻¹ • ∑ j ∈ Finset.Iic i,
          (H i j / Real.sqrt (η (ψ m) ^ 2 * ‖gTil (ψ m) (some j.castSucc)‖ ^ 2 + 1)) •
            gTil (ψ m) (some j.castSucc))
        atTop (𝓝 (xLim (some i.castSucc) - L⁻¹ • ∑ j ∈ Finset.Iic i,
          H i j • gLim (some j.castSucc))) :=
      (hx_lim i.castSucc).sub ((tendsto_finset_sum_nhds _ hterm).const_smul L⁻¹)
    have heq_step : (fun m ↦ xTil (ψ m) (some i.succ)) = fun m ↦
        xTil (ψ m) (some i.castSucc) - L⁻¹ • ∑ j ∈ Finset.Iic i,
          (H i j / Real.sqrt (η (ψ m) ^ 2 * ‖gTil (ψ m) (some j.castSucc)‖ ^ 2 + 1)) •
            gTil (ψ m) (some j.castSucc) := by
      ext m
      have hηm := hη_pos (ψ m)
      have htrajm' := htrajm (ψ m)
      rw [isEpiGMTrajectory_def] at htrajm'
      have hi := htrajm' i
      rw [epiGMNext_def] at hi
      dsimp only [xTil, gTil]
      rw [show xm (ψ m) i.succ - xStarm (ψ m) =
          (xm (ψ m) i.castSucc - xStarm (ψ m)) - L⁻¹ • ∑ j ∈ Finset.Iic i,
            (H i j / Real.sqrt (‖gm (ψ m) j.castSucc‖ ^ 2 + 1)) • gm (ψ m) j.castSucc by
        rw [hi]; abel]
      rw [smul_sub, smul_smul, show (η (ψ m))⁻¹ * L⁻¹ = L⁻¹ * (η (ψ m))⁻¹ by ring, ← smul_smul]
      congr 2
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnorm : ‖gm (ψ m) j.castSucc‖ ^ 2 =
          η (ψ m) ^ 2 * ‖(η (ψ m))⁻¹ • gm (ψ m) j.castSucc‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hηm.le), mul_pow]
        field_simp [hηm.ne']
      rw [hnorm, smul_smul, smul_smul]
      congr 1; ring
    have hlhs : Tendsto (fun m ↦ xTil (ψ m) (some i.succ)) atTop (𝓝 (xLim (some i.succ))) :=
      hx_lim i.succ
    rw [heq_step] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hq_lim : ∀ k l : Option (Fin (N + 1)),
      0 ≤ qHatFunc 0 L (xLim k) (gLim k) (fLim k) (xLim l) (gLim l) (fLim l) := by
    intro k l
    have hq_m : ∀ m : ℕ, 0 ≤ qHatSet (0 : ℝ) (η (ψ m) ^ 2 * L)
        ((η (ψ m))⁻¹ • xTil (ψ m) k) (η (ψ m) • gTil (ψ m) k) (fTil (ψ m) k)
        ((η (ψ m))⁻¹ • xTil (ψ m) l) (η (ψ m) • gTil (ψ m) l) (fTil (ψ m) l) := by
      intro m
      have hηm := hη_pos (ψ m)
      have hhom := qHatSet_homothety_eq (le_refl 0) hL hηm.ne'
        (xTil (ψ m) k) (gTil (ψ m) k) (fTil (ψ m) k)
        (xTil (ψ m) l) (gTil (ψ m) l) (fTil (ψ m) l)
      simp only [mul_zero] at hhom
      rw [← hhom]
      refine mul_nonneg (by positivity) ?_
      let xObs : Option (Fin (N + 1)) → E | none => xStarm (ψ m) | some j => xm (ψ m) j
      let gObs : Option (Fin (N + 1)) → E | none => 0 | some j => gm (ψ m) j
      let fObs : Option (Fin (N + 1)) → ℝ
        | none => (φm (ψ m) (xStarm (ψ m))).toReal
        | some j => (φm (ψ m) (xm (ψ m) j)).toReal
      have hSetObs : IsSetInterpolable 0 (ENNReal.ofReal L) ⊤
          (fun p ↦ WithLp.toLp 2 (xObs p, fObs p))
          (fun p ↦ WithLp.toLp 2 (gObs p, -1))
          Empty.elim Empty.elim := by
        rw [isSetInterpolable_iff]
        refine ⟨epiSet (φm (ψ m)),
          (isEpiSmooth_iff_inSetClass_epiSet (ENNReal.ofReal L) (φm (ψ m))).1 (hφm (ψ m)),
          fun p ↦ ?_, fun e ↦ Empty.elim e⟩
        cases p with
        | none =>
          have hcoe : φm (ψ m) (xStarm (ψ m)) = (fObs none : EReal) :=
            (EReal.coe_toReal (htopSm (ψ m)) (hbotSm (ψ m))).symm
          exact ⟨mem_epiSet_iff.2 hcoe.le,
            epigraphNormal_mem_normalCone_epiSet hcoe (hgStarm (ψ m))⟩
        | some j =>
          have hcoe : φm (ψ m) (xm (ψ m) j) = (fObs (some j) : EReal) :=
            (EReal.coe_toReal (hgm (ψ m) j).2.1 (hgm (ψ m) j).1).symm
          exact ⟨mem_epiSet_iff.2 hcoe.le,
            epigraphNormal_mem_normalCone_epiSet hcoe (hgm (ψ m) j).2.2⟩
      have hqObs := qHatSet_zero_nonneg_of_isSetInterpolable hL hSetObs k l
      have hshift_eq :
          qHatSet 0 L (η (ψ m) • xTil (ψ m) k) (η (ψ m) • gTil (ψ m) k)
            (η (ψ m) ^ 2 * fTil (ψ m) k)
            (η (ψ m) • xTil (ψ m) l) (η (ψ m) • gTil (ψ m) l)
            (η (ψ m) ^ 2 * fTil (ψ m) l) =
          qHatSet 0 L (xObs k) (gObs k) (fObs k) (xObs l) (gObs l) (fObs l) := by
        have hx_eq : ∀ p : Option (Fin (N + 1)),
            η (ψ m) • xTil (ψ m) p = xObs p - xStarm (ψ m) := fun p ↦ by
          cases p with
          | none => simp [xTil, xObs]
          | some j => dsimp only [xTil, xObs]; rw [smul_inv_smul₀ hηm.ne']
        have hg_eq : ∀ p : Option (Fin (N + 1)),
            η (ψ m) • gTil (ψ m) p = gObs p := fun p ↦ by
          cases p with
          | none => simp [gTil, gObs]
          | some j => dsimp only [gTil, gObs]; rw [smul_inv_smul₀ hηm.ne']
        have hf_eq : ∀ p : Option (Fin (N + 1)),
            η (ψ m) ^ 2 * fTil (ψ m) p = fObs p - fObs none := fun p ↦ by
          cases p with
          | none => simp [fTil]
          | some j =>
            dsimp only [fTil, fObs]
            rw [← mul_assoc]
            have hinv2 : η (ψ m) ^ 2 * (η (ψ m))⁻¹ ^ 2 = 1 := by field_simp [hηm.ne']
            rw [hinv2, one_mul]
        rw [hx_eq k, hx_eq l, hg_eq k, hg_eq l, hf_eq k, hf_eq l]
        rw [qHatSet_def, qHatSet_def]; simp only [↓reduceIte]
        have hdiff_eq :
            WithLp.toLp 2 (xObs k - xStarm (ψ m), fObs k - fObs none) -
              WithLp.toLp 2 (xObs l - xStarm (ψ m), fObs l - fObs none) =
            WithLp.toLp 2 (xObs k, fObs k) - WithLp.toLp 2 (xObs l, fObs l) := by
          apply WithLp.ofLp_injective 2
          ext <;> simp [sub_sub_sub_cancel_right]
        congr 1
        calc (WithLp.toLp 2 (xObs k - xStarm (ψ m), fObs k - fObs none) -
                (1 / L) • WithLp.toLp 2 ((1 / Real.sqrt (‖gObs k‖ ^ 2 + 1)) • gObs k,
                  -1 / Real.sqrt (‖gObs k‖ ^ 2 + 1))) -
              (WithLp.toLp 2 (xObs l - xStarm (ψ m), fObs l - fObs none) -
                (1 / L) • WithLp.toLp 2 ((1 / Real.sqrt (‖gObs l‖ ^ 2 + 1)) • gObs l,
                  -1 / Real.sqrt (‖gObs l‖ ^ 2 + 1)))
            = (WithLp.toLp 2 (xObs k - xStarm (ψ m), fObs k - fObs none) -
                WithLp.toLp 2 (xObs l - xStarm (ψ m), fObs l - fObs none)) -
                ((1 / L) • WithLp.toLp 2 ((1 / Real.sqrt (‖gObs k‖ ^ 2 + 1)) • gObs k,
                  -1 / Real.sqrt (‖gObs k‖ ^ 2 + 1)) -
                (1 / L) • WithLp.toLp 2 ((1 / Real.sqrt (‖gObs l‖ ^ 2 + 1)) • gObs l,
                  -1 / Real.sqrt (‖gObs l‖ ^ 2 + 1))) := by abel
          _ = (WithLp.toLp 2 (xObs k, fObs k) - WithLp.toLp 2 (xObs l, fObs l)) -
                ((1 / L) • WithLp.toLp 2 ((1 / Real.sqrt (‖gObs k‖ ^ 2 + 1)) • gObs k,
                  -1 / Real.sqrt (‖gObs k‖ ^ 2 + 1)) -
                (1 / L) • WithLp.toLp 2 ((1 / Real.sqrt (‖gObs l‖ ^ 2 + 1)) • gObs l,
                  -1 / Real.sqrt (‖gObs l‖ ^ 2 + 1))) := by rw [hdiff_eq]
          _ = (WithLp.toLp 2 (xObs k, fObs k) -
                (1 / L) • WithLp.toLp 2 ((1 / Real.sqrt (‖gObs k‖ ^ 2 + 1)) • gObs k,
                  -1 / Real.sqrt (‖gObs k‖ ^ 2 + 1))) -
              (WithLp.toLp 2 (xObs l, fObs l) -
                (1 / L) • WithLp.toLp 2 ((1 / Real.sqrt (‖gObs l‖ ^ 2 + 1)) • gObs l,
                  -1 / Real.sqrt (‖gObs l‖ ^ 2 + 1))) := by abel
      rw [hshift_eq]; exact hqObs
    have hq_expand : ∀ m : ℕ,
        qHatSet (0 : ℝ) (η (ψ m) ^ 2 * L)
          ((η (ψ m))⁻¹ • xTil (ψ m) k) (η (ψ m) • gTil (ψ m) k) (fTil (ψ m) k)
          ((η (ψ m))⁻¹ • xTil (ψ m) l) (η (ψ m) • gTil (ψ m) l) (fTil (ψ m) l) =
        qHatFunc 0 L (xTil (ψ m) k) (gTil (ψ m) k) (fTil (ψ m) k)
          (xTil (ψ m) l) (gTil (ψ m) l) (fTil (ψ m) l) +
        η (ψ m) ^ 2 * qHatSetRescaledRem 0 L
          (xTil (ψ m) k) (gTil (ψ m) k) (fTil (ψ m) k)
          (xTil (ψ m) l) (gTil (ψ m) l) (fTil (ψ m) l) (η (ψ m)) := fun m ↦ by
      have h1 := qHatSet_rescaled_eq_qHatFunc_add_sq_mul (le_refl 0) hL (hη_pos (ψ m)).ne'
        (xTil (ψ m) k) (gTil (ψ m) k) (fTil (ψ m) k)
        (xTil (ψ m) l) (gTil (ψ m) l) (fTil (ψ m) l)
      simpa only [mul_zero] using h1
    have hq_func_lim : Tendsto
        (fun m ↦ qHatFunc 0 L (xTil (ψ m) k) (gTil (ψ m) k) (fTil (ψ m) k)
          (xTil (ψ m) l) (gTil (ψ m) l) (fTil (ψ m) l))
        atTop (𝓝 (qHatFunc 0 L (xLim k) (gLim k) (fLim k) (xLim l) (gLim l) (fLim l))) := by
      simp_rw [qHatFunc_zero]
      exact ((((hf_lim_opt l).sub (hf_lim_opt k)).sub
        ((hg_lim_opt k).inner ((hx_lim_opt l).sub (hx_lim_opt k)))).sub
        (tendsto_const_nhds.mul (((hg_lim_opt k).sub (hg_lim_opt l)).norm.pow 2)))
    have hrem_bdd : ∃ M : ℝ, ∀ m : ℕ,
        |qHatSetRescaledRem 0 L (xTil (ψ m) k) (gTil (ψ m) k) (fTil (ψ m) k)
          (xTil (ψ m) l) (gTil (ψ m) l) (fTil (ψ m) l) (η (ψ m))| ≤ M := by
      have hrem_cont :
          Continuous (fun p : (E × E × ℝ) × (E × E × ℝ) × ℝ ↦
            qHatSetRescaledRem 0 L p.1.1 p.1.2.1 p.1.2.2
              p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2) := by
        simp_rw [qHatSetRescaledRem_def]
        fun_prop (disch := intro p; positivity)
      have harg_lim : Tendsto
          (fun m ↦ ((xTil (ψ m) k, gTil (ψ m) k, fTil (ψ m) k),
            (xTil (ψ m) l, gTil (ψ m) l, fTil (ψ m) l), η (ψ m)))
          atTop (𝓝 ((xLim k, gLim k, fLim k), (xLim l, gLim l, fLim l), 0)) := by
        rw [nhds_prod_eq, nhds_prod_eq, nhds_prod_eq, nhds_prod_eq, nhds_prod_eq, nhds_prod_eq]
        exact (((hx_lim_opt k).prodMk ((hg_lim_opt k).prodMk (hf_lim_opt k))).prodMk
          (((hx_lim_opt l).prodMk ((hg_lim_opt l).prodMk (hf_lim_opt l))).prodMk hηψ_zero))
      have hlim_r := (hrem_cont.continuousAt.tendsto).comp harg_lim
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim_r.abs.eventually
        (Iio_mem_nhds (lt_add_one _)))
      let Mmax : ℝ := Finset.sup' (Finset.range (N₀ + 1)) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
        fun m ↦ |qHatSetRescaledRem 0 L (xTil (ψ m) k) (gTil (ψ m) k) (fTil (ψ m) k)
          (xTil (ψ m) l) (gTil (ψ m) l) (fTil (ψ m) l) (η (ψ m))|
      refine ⟨max Mmax (|qHatSetRescaledRem 0 L (xLim k) (gLim k) (fLim k)
          (xLim l) (gLim l) (fLim l) 0| + 1), fun m ↦ ?_⟩
      by_cases hm : m < N₀
      · refine le_trans ?_ (le_max_left _ _)
        exact Finset.le_sup' (fun m ↦ |qHatSetRescaledRem 0 L (xTil (ψ m) k) (gTil (ψ m) k)
          (fTil (ψ m) k) (xTil (ψ m) l) (gTil (ψ m) l) (fTil (ψ m) l) (η (ψ m))|)
          (Finset.mem_range.2 (by omega))
      · exact (hN₀ m (not_lt.1 hm)).le.trans (le_max_right _ _)
    have hlim_zero : Tendsto (fun m ↦ η (ψ m) ^ 2 * qHatSetRescaledRem 0 L
          (xTil (ψ m) k) (gTil (ψ m) k) (fTil (ψ m) k)
          (xTil (ψ m) l) (gTil (ψ m) l) (fTil (ψ m) l) (η (ψ m))) atTop (𝓝 0) := by
      rcases hrem_bdd with ⟨M, hM⟩
      refine squeeze_zero_norm (a := fun m ↦ η (ψ m) ^ 2 * M) (fun m ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hM m) (sq_nonneg _)
      · simpa using (hηψ_zero.pow 2).mul tendsto_const_nhds
    have hsum_lim := hq_func_lim.add hlim_zero
    simp only [add_zero] at hsum_lim
    refine ge_of_tendsto hsum_lim (Eventually.of_forall fun m ↦ ?_)
    rw [← hq_expand m]
    exact hq_m m
  have hFeasLim : IsSmoothPEPFiniteFeasible H L R xLim gLim fLim := by
    rw [isSmoothPEPFiniteFeasible_def]
    exact ⟨hx0_lim, rfl, htraj_lim, hq_lim⟩
  have hle_S : fLim (some (Fin.last N)) - fLim none ≤ (pSmoothPEP E N H L R).toReal := by
    have hS_ne := pSmoothPEP_ne_top (E := E) H hL hR.le
    have hS_coe : pSmoothPEP E N H L R = ((pSmoothPEP E N H L R).toReal : EReal) :=
      (EReal.coe_toReal hS_ne.1 hS_ne.2).symm
    rw [← EReal.coe_le_coe_iff, ← hS_coe, pSmoothPEP_eq_finite H hL R]
    exact le_sSup ⟨xLim, gLim, fLim, hFeasLim, rfl⟩
  have hge_S : (pSmoothPEP E N H L R).toReal + ε / 2 ≤ fLim (some (Fin.last N)) - fLim none := by
    have htend : Tendsto (fun m ↦ fTil (ψ m) (some (Fin.last N)) - fTil (ψ m) none) atTop
        (𝓝 (fLim (some (Fin.last N)) - fLim none)) :=
      (hf_lim (Fin.last N)).sub (hf_lim_opt none)
    refine ge_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
    simpa only [fTil, sub_zero] using hvalm (ψ m)
  linarith

/-- **Asymptotic convergence of epismooth and smooth PEPs (`Thm:Epi-Smooth-PEP-Convergence`,
`EpiSmooth.tex:82-86`, `Appendix.tex:249-295`)**:
on any finite-dimensional real inner product space `E`, for `0 < L`, `0 < R`, and any
eventually-epismooth-stable stepsize matrix `H`:
1. `η⁻² p_ES(L, η R) → p_S(L, R)` as `η → 0+` (and `p_ES(L, η R)` is finite for small `η > 0`);
2. `η⁻² p_S(L, η R) = p_S(L, R)` for every `η > 0` (so `η⁻² p_S(L, η R) → p_S(L, R)` as `η → 0+`).
-/
theorem thm_epiSmooth_pep_convergence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hStab : IsEventuallyEpiSmoothStable E N H) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    Tendsto (fun η : ℝ ↦ (η⁻¹ ^ 2) * (pEpiSmoothPEP E N H L (η * R)).toReal)
      (𝓝[>] 0) (𝓝 (pSmoothPEP E N H L R).toReal) ∧
    (∀ᶠ η in 𝓝[>] (0 : ℝ), pEpiSmoothPEP E N H L (η * R) ≠ ⊤) ∧
    (∀ η : ℝ, 0 < η →
      (η⁻¹ ^ 2) * (pSmoothPEP E N H L (η * R)).toReal = (pSmoothPEP E N H L R).toReal) ∧
    Tendsto (fun η : ℝ ↦ (η⁻¹ ^ 2) * (pSmoothPEP E N H L (η * R)).toReal)
      (𝓝[>] 0) (𝓝 (pSmoothPEP E N H L R).toReal) := by
  have hS_const : ∀ η : ℝ, 0 < η →
      (η⁻¹ ^ 2) * (pSmoothPEP E N H L (η * R)).toReal = (pSmoothPEP E N H L R).toReal := by
    intro η hη
    rw [pSmoothPEP_rescale_R H hL hη R, EReal.toReal_mul, EReal.toReal_coe, ← mul_assoc,
      show η⁻¹ ^ 2 * η ^ 2 = 1 by field_simp [hη.ne'], one_mul]
  have hS_lim : Tendsto (fun η : ℝ ↦ (η⁻¹ ^ 2) * (pSmoothPEP E N H L (η * R)).toReal)
      (𝓝[>] 0) (𝓝 (pSmoothPEP E N H L R).toReal) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact (hS_const η hη).symm
  obtain ⟨C, _, hC_ev⟩ := pEpiSmoothPEP_eventually_le_mul hStab hL hR
  have hES_ne_top : ∀ᶠ η in 𝓝[>] (0 : ℝ), pEpiSmoothPEP E N H L (η * R) ≠ ⊤ := by
    filter_upwards [self_mem_nhdsWithin, hC_ev] with η (hη : 0 < η) hη_bd
    rw [pEpiSmoothPEP_rescale_double H hL hη R]
    intro htop
    have hnn : 0 ≤ pEpiSmoothPEP E N H (η ^ 2 * L) (R / η) :=
      (pEpiSmoothRepairedSDP_bounds (E := E) H (by positivity) (by positivity : 0 ≤ R / η)).1
    have hcoe_fin : pEpiSmoothPEP E N H (η ^ 2 * L) (R / η) =
        ((pEpiSmoothPEP E N H (η ^ 2 * L) (R / η)).toReal : EReal) :=
      (EReal.coe_toReal hη_bd.2.1 hη_bd.2.2).symm
    rw [hcoe_fin, ← EReal.coe_mul] at htop
    exact EReal.coe_ne_top _ htop
  have hES_lim : Tendsto (fun η : ℝ ↦ (η⁻¹ ^ 2) * (pEpiSmoothPEP E N H L (η * R)).toReal)
      (𝓝[>] 0) (𝓝 (pSmoothPEP E N H L R).toReal) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev_lo : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        (pSmoothPEP E N H L R).toReal - ε / 2 ≤
          (pEpiSmoothPEP E N H (η ^ 2 * L) (R / η)).toReal := by
      have h1 := epiSmoothPEP_eventually_ge_sub (E := E) (H := H) hL hR.le (half_pos hε)
      filter_upwards [self_mem_nhdsWithin, h1, hC_ev] with η (hη : 0 < η) hlo hbd
      have hcoe : pEpiSmoothPEP E N H (η ^ 2 * L) (R / η) =
          ((pEpiSmoothPEP E N H (η ^ 2 * L) (R / η)).toReal : EReal) :=
        (EReal.coe_toReal hbd.2.1 hbd.2.2).symm
      rw [hcoe, ← EReal.coe_sub] at hlo
      exact EReal.coe_le_coe_iff.1 hlo
    have hev_hi : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        (pEpiSmoothPEP E N H (η ^ 2 * L) (R / η)).toReal <
          (pSmoothPEP E N H L R).toReal + ε / 2 := by
      by_contra hnot_ev
      have hnot := exists_seq_tendsto_of_eventually_not hStab hL hR (half_pos hε)
      apply hnot
      rw [Filter.Frequently]
      intro hev_not
      apply hnot_ev
      exact hev_not.mono fun _ h ↦ not_le.1 h
    filter_upwards [self_mem_nhdsWithin, hev_lo, hev_hi] with η (hη : 0 < η) hlo hhi
    rw [pEpiSmoothPEP_toReal_rescale H hL hη R, Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ⟨hES_lim, hES_ne_top, hS_const, hS_lim⟩

end ConvergenceTheorem

section DiagonalStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Diagonal constant-stepsize stability (`EpiSmooth.tex`, lines 88–89)**:
in any real inner product space `E`, the constant-step diagonal epismooth gradient method
`H = constStepMatrix N h` with `0 < h < 2` is eventually-epismooth-stable (explicitly with
`Rbar = (2 * L)⁻¹` and `C = 2`). -/
theorem diag_constStepMatrix_isEventuallyEpiSmoothStable (N : ℕ) {h : ℝ} (hh0 : 0 < h)
    (hh2 : h < 2) :
    IsEventuallyEpiSmoothStable E N (constStepMatrix N h) := by
  intro L hL
  refine ⟨(2 * L)⁻¹, 2, by positivity, by norm_num,
    fun R hR hR_lt φ x xStar g hφ hx0 hbotS htopS hgStar hg htraj ↦ ?_⟩
  let b : Fin (N + 1) → E := fun k ↦ (1 / Real.sqrt (‖g k‖ ^ 2 + 1)) • g k
  let t : Fin (N + 1) → ℝ := fun k ↦ -1 / Real.sqrt (‖g k‖ ^ 2 + 1)
  have hunit : ∀ k : Fin (N + 1), ‖b k‖ ^ 2 + t k ^ 2 = 1 ∧ t k < 0 := fun k ↦ by
    set s := Real.sqrt (‖g k‖ ^ 2 + 1)
    have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs_sq : s ^ 2 = ‖g k‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) hs_pos⟩
    dsimp only [b, t]
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hs_pos.le), mul_pow, one_div_pow,
      neg_div, neg_sq, one_div_pow]
    have hnorm_eq : (Real.sqrt (‖g k‖ ^ 2 + 1)) ^ 2 = s ^ 2 := rfl
    rw [hnorm_eq, ← mul_add_one]
    field_simp [hs_pos.ne']
    rw [← hs_sq]
  have hpt_pair : ∀ k : Fin (N + 1),
      0 ≤ (φ (x k)).toReal - (φ xStar).toReal ∧
      (φ (x k)).toReal - (φ xStar).toReal ≤ ⟪g k, x k - xStar⟫_ℝ ∧
      (1 / L) * ‖b k‖ ^ 2 ≤ ⟪b k, x k - xStar⟫_ℝ := by
    intro k
    let x' : Option (Fin (N + 1)) → E | none => xStar | some j => x j
    let g' : Option (Fin (N + 1)) → E | none => 0 | some j => g j
    let f' : Option (Fin (N + 1)) → ℝ | none => (φ xStar).toReal | some j => (φ (x j)).toReal
    have hSet : IsSetInterpolable 0 (ENNReal.ofReal L) ⊤
        (fun p ↦ WithLp.toLp 2 (x' p, f' p))
        (fun p ↦ WithLp.toLp 2 (g' p, -1)) Empty.elim Empty.elim := by
      rw [isSetInterpolable_iff]
      refine ⟨epiSet φ, (isEpiSmooth_iff_inSetClass_epiSet (ENNReal.ofReal L) φ).1 hφ,
        fun p ↦ ?_, fun e ↦ Empty.elim e⟩
      cases p with
      | none =>
        have hcoe : φ xStar = (f' none : EReal) := (EReal.coe_toReal htopS hbotS).symm
        exact ⟨mem_epiSet_iff.2 hcoe.le, epigraphNormal_mem_normalCone_epiSet hcoe hgStar⟩
      | some j =>
        have hcoe : φ (x j) = (f' (some j) : EReal) :=
          (EReal.coe_toReal (hg j).2.1 (hg j).1).symm
        exact ⟨mem_epiSet_iff.2 hcoe.le, epigraphNormal_mem_normalCone_epiSet hcoe (hg j).2.2⟩
    have hq_all := qHatSet_zero_nonneg_of_isSetInterpolable hL hSet
    have hsk := (epigraph_qHatSet_iff_unit (L := L) (x' none) (g' none) (f' none)
      (x' (some k)) (g' (some k)) (f' (some k))).1 (hq_all none (some k))
    have hks := (epigraph_qHatSet_iff_unit (L := L) (x' (some k)) (g' (some k)) (f' (some k))
      (x' none) (g' none) (f' none)).1 (hq_all (some k) none)
    simp only [x', g', f', norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_one,
      one_div, neg_div, smul_zero, sub_zero, inner_zero_left, zero_add] at hsk hks
    have hsk' : -((φ (x k)).toReal - L⁻¹ * t k - ((φ xStar).toReal - L⁻¹ * (-1))) ≤ 0 := by
      simpa only [t, neg_one_mul, inv_one, neg_mul, one_mul, one_div, neg_div] using hsk
    have htk_le : -1 ≤ t k := by nlinarith [(hunit k).1, sq_nonneg ‖b k‖]
    have h0_diff : 0 ≤ (φ (x k)).toReal - (φ xStar).toReal := by
      have h1 : L⁻¹ * (1 + t k) ≤ (φ (x k)).toReal - (φ xStar).toReal := by linarith
      exact (mul_nonneg (inv_nonneg.2 hL.le) (by linarith)).trans h1
    have hconv_sub : (φ (x k)).toReal - (φ xStar).toReal ≤ ⟪g k, x k - xStar⟫_ℝ := by
      have hsub := (hg k).2.2
      rw [Optimization.erealSubdifferential_def, TauCeti.mem_subdifferential_iff] at hsub
      have hy := hsub.2.2 xStar
      have hcoe_k : φ (x k) = ((φ (x k)).toReal : EReal) :=
        (EReal.coe_toReal (hg k).2.1 (hg k).1).symm
      have hcoe_s : φ xStar = ((φ xStar).toReal : EReal) :=
        (EReal.coe_toReal htopS hbotS).symm
      rw [hcoe_k, hcoe_s, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hy
      have hneg : ⟪g k, xStar - x k⟫_ℝ = -⟪g k, x k - xStar⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hks' : ‖b k‖ ^ 2 * (1 / L) - ⟪b k, x k - xStar⟫_ℝ +
        t k * (1 / L * (1 + t k) - ((φ (x k)).toReal - (φ xStar).toReal)) ≤ 0 := by
      have h1 : ⟪b k, (xStar - L⁻¹ • (0 : E)) - (x k - L⁻¹ • b k)⟫_ℝ =
          ‖b k‖ ^ 2 * (1 / L) - ⟪b k, x k - xStar⟫_ℝ := by
        rw [smul_zero, sub_zero,
          show xStar - (x k - L⁻¹ • b k) = (1 / L) • b k - (x k - xStar) by
            rw [one_div]; abel,
          inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      have hks_rw : ⟪b k, (xStar - L⁻¹ • (0 : E)) - (x k - L⁻¹ • b k)⟫_ℝ +
          t k * ((φ xStar).toReal - L⁻¹ * -1 - ((φ (x k)).toReal - L⁻¹ * t k)) ≤ 0 := by
        simpa only [b, t, one_div, inv_one, neg_div, smul_zero, sub_zero] using hks
      rw [h1] at hks_rw
      have heq2 : t k * ((φ xStar).toReal - L⁻¹ * -1 - ((φ (x k)).toReal - L⁻¹ * t k)) =
          t k * (1 / L * (1 + t k) - ((φ (x k)).toReal - (φ xStar).toReal)) := by
        rw [one_div]; ring
      linarith [hks_rw, heq2]
    have hterm_ge : 0 ≤ t k * (1 / L * (1 + t k) - ((φ (x k)).toReal - (φ xStar).toReal)) :=
      mul_nonneg_of_nonpos_of_nonpos (hunit k).2.le (by
        have h1 : 1 / L * (1 + t k) ≤ (φ (x k)).toReal - (φ xStar).toReal := by
          rw [one_div]; linarith
        linarith)
    have hquad : (1 / L) * ‖b k‖ ^ 2 ≤ ⟪b k, x k - xStar⟫_ℝ := by linarith
    exact ⟨h0_diff, hconv_sub, hquad⟩
  have hstep_diag : ∀ i : Fin N,
      x i.succ - xStar = (x i.castSucc - xStar) - (h / L) • b i.castSucc := fun i ↦ by
    have hii := htraj
    rw [isEpiGMTrajectory_def] at hii
    have hi := hii i
    rw [epiGMNext_def] at hi
    have hsum : ∑ j ∈ Finset.Iic i,
        (constStepMatrix N h i j / Real.sqrt (‖g j.castSucc‖ ^ 2 + 1)) • g j.castSucc =
        h • b i.castSucc := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_Iic.2 le_rfl)]
      have hrest : ∑ j ∈ (Finset.Iic i).erase i,
          (constStepMatrix N h i j / Real.sqrt (‖g j.castSucc‖ ^ 2 + 1)) • g j.castSucc = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hne : i ≠ j := (Finset.mem_erase.1 hj).1.symm
          simp [constStepMatrix_apply, hne]
      rw [hrest, add_zero, constStepMatrix_apply, ite_eq_left (rfl : i = i),
        show h / Real.sqrt (‖g i.castSucc‖ ^ 2 + 1) =
          h * (1 / Real.sqrt (‖g i.castSucc‖ ^ 2 + 1)) by ring, ← smul_smul]
    rw [hi, hsum, smul_smul, show L⁻¹ * h = h / L by ring]; abel
  have hx_noninc : ∀ n : ℕ, (hn : n < N + 1) →
      ‖x ⟨n, hn⟩ - xStar‖ ≤ R := fun n hn ↦ by
    induction n with
    | zero => exact hx0
    | succ m ih =>
      have hm : m < N := by omega
      have hm1 : m < N + 1 := by omega
      let i : Fin N := ⟨m, hm⟩
      have hxm_sq : ‖x i.castSucc - xStar‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ih hm1) 2
      have hsucc_sq : ‖x i.succ - xStar‖ ^ 2 ≤ ‖x i.castSucc - xStar‖ ^ 2 := by
        rw [hstep_diag i, norm_sub_sq_real, norm_smul,
          Real.norm_of_nonneg (div_nonneg hh0.le hL.le), real_inner_smul_right]
        have hco : (1 / L) * ‖b i.castSucc‖ ^ 2 ≤ ⟪x i.castSucc - xStar, b i.castSucc⟫_ℝ := by
          rw [real_inner_comm]; exact (hpt_pair i.castSucc).2.2
        have hdrop : (h / L) ^ 2 * ‖b i.castSucc‖ ^ 2 -
            2 * ((h / L) * ⟪x i.castSucc - xStar, b i.castSucc⟫_ℝ) ≤ 0 := by
          have h1 : 2 * ((h / L) * ((1 / L) * ‖b i.castSucc‖ ^ 2)) ≤
              2 * ((h / L) * ⟪x i.castSucc - xStar, b i.castSucc⟫_ℝ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hco (by positivity)) zero_le_two
          have h2 : (h / L) ^ 2 * ‖b i.castSucc‖ ^ 2 -
              2 * ((h / L) * ((1 / L) * ‖b i.castSucc‖ ^ 2)) =
              -(h * (2 - h) / L ^ 2) * ‖b i.castSucc‖ ^ 2 := by ring
          have h3 : 0 ≤ h * (2 - h) / L ^ 2 * ‖b i.castSucc‖ ^ 2 := by
            have : 0 < 2 - h := sub_pos.2 hh2
            positivity
          linarith
        linarith
      have hsq : ‖x ⟨m + 1, hn⟩ - xStar‖ ^ 2 ≤ R ^ 2 := hsucc_sq.trans hxm_sq
      nlinarith [norm_nonneg (x ⟨m + 1, hn⟩ - xStar), hR]
  intro i
  have hxi : ‖x i - xStar‖ ≤ R := hx_noninc i.val i.isLt
  have hbi_le : ‖b i‖ ≤ L * R := by
    have hquad : (1 / L) * ‖b i‖ ^ 2 ≤ ‖b i‖ * R :=
      (hpt_pair i).2.2.trans ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hxi (norm_nonneg _)))
    by_cases hb0 : ‖b i‖ = 0
    · rw [hb0]; positivity
    · have hb_pos : 0 < ‖b i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb0)
      have h1 : (1 / L) * ‖b i‖ ≤ R := le_of_mul_le_mul_left (by linarith) hb_pos
      have h2 := mul_le_mul_of_nonneg_left h1 hL.le
      rwa [← mul_assoc, mul_one_div_cancel hL.ne', one_mul] at h2
  have hLR_lt : L * R < 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_left hR_lt hL
    have heq : L * (2 * L)⁻¹ = 1 / 2 := by field_simp [hL.ne']
    linarith [hmul, heq]
  have hLR_le : L * R ≤ 1 / 2 := hLR_lt.le
  have hgi_norm : ‖g i‖ ≤ 2 * L * R := by
    have hb_sq : ‖b i‖ ^ 2 = ‖g i‖ ^ 2 / (‖g i‖ ^ 2 + 1) := by
      set s := Real.sqrt (‖g i‖ ^ 2 + 1)
      have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
      have hs_sq : s ^ 2 = ‖g i‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
      dsimp only [b]
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hs_pos.le), mul_pow, one_div_pow,
        hs_sq, one_div, inv_mul_eq_div]
    have hb_sq_le : ‖g i‖ ^ 2 / (‖g i‖ ^ 2 + 1) ≤ (L * R) ^ 2 := by
      rw [← hb_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hbi_le 2
    have hdiv_pos : 0 < ‖g i‖ ^ 2 + 1 := by positivity
    have hmul : ‖g i‖ ^ 2 ≤ (L * R) ^ 2 * (‖g i‖ ^ 2 + 1) := (div_le_iff₀ hdiv_pos).1 hb_sq_le
    have hLR2 : (L * R) ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg hL.le hR, hLR_le]
    have h34 : (3 / 4 : ℝ) * ‖g i‖ ^ 2 ≤ (L * R) ^ 2 := by
      have h1 : (L * R) ^ 2 * ‖g i‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖g i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hLR2 (sq_nonneg _)
      linarith
    have hgsq : ‖g i‖ ^ 2 ≤ 4 / 3 * (L * R) ^ 2 := by linarith
    have h4 : ‖g i‖ ^ 2 ≤ (2 * L * R) ^ 2 := by
      have hnn_lr : 0 ≤ (L * R) ^ 2 := sq_nonneg _
      nlinarith
    nlinarith [norm_nonneg (g i), mul_nonneg hL.le hR]
  have hfi_abs : |(φ (x i)).toReal - (φ xStar).toReal| ≤ 2 * L * R ^ 2 := by
    have h0 := (hpt_pair i).1
    have h1 := (hpt_pair i).2.1
    have h2 : (φ (x i)).toReal - (φ xStar).toReal ≤ ‖g i‖ * ‖x i - xStar‖ :=
      h1.trans (real_inner_le_norm _ _)
    have h3 : ‖g i‖ * ‖x i - xStar‖ ≤ (2 * L * R) * R :=
      mul_le_mul hgi_norm hxi (norm_nonneg _) (by positivity)
    rw [abs_of_nonneg h0]
    linarith
  exact ⟨by linarith [hxi, hR], hgi_norm, hfi_abs⟩

/-- **Diagonal constant-step asymptotic convergence (`EpiSmooth.tex`, lines 88–89)**:
on any finite-dimensional real inner product space `E`, for `0 < h < 2`, `0 < L`, and `0 < R`,
`η⁻² p_ES(L, η R) → p_S(L, R)` as `η → 0+` for `H = constStepMatrix N h`. -/
theorem diag_constStepMatrix_pep_convergence [FiniteDimensional ℝ E] (N : ℕ) {h : ℝ} (hh0 : 0 < h)
    (hh2 : h < 2) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    Tendsto (fun η : ℝ ↦ (η⁻¹ ^ 2) * (pEpiSmoothPEP E N (constStepMatrix N h) L (η * R)).toReal)
      (𝓝[>] 0) (𝓝 (pSmoothPEP E N (constStepMatrix N h) L R).toReal) :=
  (thm_epiSmooth_pep_convergence (constStepMatrix N h)
    (diag_constStepMatrix_isEventuallyEpiSmoothStable N hh0 hh2) hL hR).1

/-- Non-vacuous quadratic witness for `pSmoothPEP`: for `N = 1`, `H = constStepMatrix 1 (1 / 2)`,
`L > 0`, and `R > 0` on any nontrivial complete space `E`, choosing `x₀` with `‖x₀‖ = R`,
`x₁ = (1 / 2) • x₀`, and the `L`-smooth quadratic observations `f(u) = (L / 2) * ‖u‖^2` shows
`pSmoothPEP E 1 (constStepMatrix 1 (1 / 2)) L R ≥ (L / 8) * R^2 > 0`. -/
theorem diag_constStepMatrix_pSmoothPEP_pos [CompleteSpace E] [Nontrivial E]
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    0 < (pSmoothPEP E 1 (constStepMatrix 1 (1 / 2)) L R).toReal ∧
    ((L / 8 * R ^ 2 : ℝ) : EReal) ≤ pSmoothPEP E 1 (constStepMatrix 1 (1 / 2)) L R := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have he_pos : 0 < ‖e‖ := norm_pos_iff.2 he
  let x₀ : E := (R / ‖e‖) • e
  have hx0_norm : ‖x₀‖ = R := by
    dsimp only [x₀]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le he_pos.le),
      div_mul_cancel₀ _ he_pos.ne']
  let x : Option (Fin 2) → E
    | none => 0
    | some 0 => x₀
    | some 1 => (1 / 2 : ℝ) • x₀
  let g : Option (Fin 2) → E
    | none => 0
    | some 0 => L • x₀
    | some 1 => (L / 2 : ℝ) • x₀
  let f : Option (Fin 2) → ℝ
    | none => 0
    | some 0 => (L / 2) * R ^ 2
    | some 1 => (L / 8) * R ^ 2
  have hgx : ∀ k : Option (Fin 2), g k = L • x k := fun k ↦ by
    cases k with
    | none => simp [g, x]
    | some i =>
      fin_cases i
      · rfl
      · simp [g, x, smul_smul]; ring_nf
  have hfx : ∀ k : Option (Fin 2), f k = (L / 2) * ‖x k‖ ^ 2 := fun k ↦ by
    cases k with
    | none => simp [f, x]
    | some i =>
      fin_cases i
      · simp [f, x, hx0_norm]
      · simp [f, x, norm_smul, hx0_norm, mul_pow]
        ring
  have hFeas : IsSmoothPEPFiniteFeasible (constStepMatrix 1 (1 / 2)) L R x g f := by
    rw [isSmoothPEPFiniteFeasible_def]
    refine ⟨by simp [x, hx0_norm], rfl, ?_, fun k l ↦ ?_⟩
    · rw [isGMTrajectory_def]; intro i; fin_cases i; rw [gmNext_def]
      have hsum : ∑ j ∈ Finset.Iic (0 : Fin 1),
          constStepMatrix 1 (1 / 2) 0 j • g (some j.castSucc) =
          (1 / 2 : ℝ) • (L • x₀) := by
        rw [show (Finset.Iic (0 : Fin 1)) = {0} by ext j; fin_cases j; simp]
        rw [Finset.sum_singleton, constStepMatrix_apply, ite_eq_left rfl]
        rfl
      change x (some (0 : Fin 1).succ) = x (some (0 : Fin 1).castSucc) -
        L⁻¹ • ∑ j ∈ Finset.Iic (0 : Fin 1),
          constStepMatrix 1 (1 / 2) (0 : Fin 1) j • g (some j.castSucc)
      rw [hsum, smul_smul, show (L⁻¹ * (1 / 2 : ℝ)) • (L • x₀) = (1 / 2 : ℝ) • x₀ by
        rw [smul_smul, show L⁻¹ * (1 / 2 : ℝ) * L = 1 / 2 by field_simp [hL.ne']]]
      change (1 / 2 : ℝ) • x₀ = x₀ - (1 / 2 : ℝ) • x₀
      module
    · rw [qHatFunc_zero, hfx k, hfx l, hgx k, hgx l]
      have hq_eq :
          (L / 2) * ‖x l‖ ^ 2 - (L / 2) * ‖x k‖ ^ 2 - ⟪L • x k, x l - x k⟫_ℝ -
            1 / (2 * L) * ‖L • x k - L • x l‖ ^ 2 =
          0 := by
        have h1 : ⟪L • x k, x l - x k⟫_ℝ = L * ⟪x k, x l⟫_ℝ - L * ‖x k‖ ^ 2 := by
          rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq]
        have h2 : ‖L • x k - L • x l‖ ^ 2 = L ^ 2 * (‖x k‖ ^ 2 - 2 * ⟪x k, x l⟫_ℝ + ‖x l‖ ^ 2) := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hL.le, mul_pow, norm_sub_sq_real]
        rw [h1, h2]
        field_simp [hL.ne']
        ring
      exact hq_eq.ge
  have hle : ((L / 8 * R ^ 2 : ℝ) : EReal) ≤
      pSmoothPEP E 1 (constStepMatrix 1 (1 / 2)) L R := by
    rw [pSmoothPEP_eq_finite (constStepMatrix 1 (1 / 2)) hL R]
    have hf_val : f (some (Fin.last 1)) - f none = L / 8 * R ^ 2 := by
      simp [f, Fin.last]
    exact hf_val ▸ le_sSup ⟨x, g, f, hFeas, rfl⟩
  have hne := pSmoothPEP_ne_top (E := E) (constStepMatrix 1 (1 / 2)) hL hR.le
  have hcoe : pSmoothPEP E 1 (constStepMatrix 1 (1 / 2)) L R =
      ((pSmoothPEP E 1 (constStepMatrix 1 (1 / 2)) L R).toReal : EReal) :=
    (EReal.coe_toReal hne.1 hne.2).symm
  have hle_real : L / 8 * R ^ 2 ≤ (pSmoothPEP E 1 (constStepMatrix 1 (1 / 2)) L R).toReal := by
    rwa [hcoe, EReal.coe_le_coe_iff] at hle
  refine ⟨lt_of_lt_of_le ?_ hle_real, hle⟩
  positivity

end DiagonalStability

end Papers.arxiv_2410_14811
