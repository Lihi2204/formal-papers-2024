module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, "Nonsmooth Implicit Differentiation:
Deterministic and Stochastic Convergence Rates", arXiv:2403.11687 (v1),
https://arxiv.org/abs/2403.11687v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2403_11687.ParametricFixedPoint

/-!
# Deterministic Iterative and Approximate Implicit Differentiation Rates

Formalizes the deterministic Iterative Differentiation (ITD, \eqref{eq:ITD}) and Approximate
Implicit Differentiation with Fixed Point (AID-FP, \eqref{eq:aidfp}) set-valued iterations,
together with their non-asymptotic linear convergence rates and support-identification indicator
properties (`th:itdaidrates`) for `arXiv:2403.11687v1` (Section 4 and Appendix C).

## Main declarations

- `Papers.arxiv_2403_11687.AssLipsel.itdIterate`,
  `Papers.arxiv_2403_11687.AssLipsel.itdDeriv`: deterministic ITD fixed-point iterates
  $w_t(\lambda)$ and conservative derivative sets $\D{w_t}(\lambda)$ \eqref{eq:ITD}.
- `Papers.arxiv_2403_11687.AssLipsel.aidfpDeriv`: deterministic AID-FP conservative derivative
  sets $\D{w_t}^k(\lambda)$ \eqref{eq:aidfp}.
- `Papers.arxiv_2403_11687.AssLipsel.itd_rate_of_glolip`,
  `Papers.arxiv_2403_11687.AssLipsel.aidfp_rate_of_glolip`: explicit excess bounds
  \eqref{eq:itdbound} and \eqref{eq:aidfpbound} parameterized by an active-index radius
  $R_\lambda > 0$.
- `Papers.arxiv_2403_11687.AssLipsel.itd_and_aidfp_rates`: Theorem `th:itdaidrates`, giving both
  \eqref{eq:itdbound} and \eqref{eq:aidfpbound} together with the contraction decay
  $\Delta_t \le q \Delta_{t-1} \le q^t \Delta_0$ and threshold representation
  $\delta_\lambda(t) = \mathbf{1}\{t < \tau_\lambda\}$ with
  $\delta_\lambda(t) \le \bar{\delta}_\lambda(t) \le 1$.

## Source correspondence

- `main.tex` (`arXiv:2403.11687v1`):
  - Equations \eqref{eq:ITD}--\eqref{eq:aidfp} (lines 399–428):
    `Papers.arxiv_2403_11687.AssLipsel.itdIterate`,
    `Papers.arxiv_2403_11687.AssLipsel.itdDeriv`, and
    `Papers.arxiv_2403_11687.AssLipsel.aidfpDeriv`.
  - Theorem `th:itdaidrates` (lines 437–457, proof lines 1104–1158):
    `Papers.arxiv_2403_11687.AssLipsel.itd_rate_of_glolip`,
    `Papers.arxiv_2403_11687.AssLipsel.aidfp_rate_of_glolip`, and
    `Papers.arxiv_2403_11687.AssLipsel.itd_and_aidfp_rates`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_11687

open Set Filter Metric Topology

section ExcessHelpers

/-- For a nonempty bounded set `B`, the excess `excess {0} B` is at most `setSupNorm B`. -/
lemma excess_singleton_zero_left {α : Type*} [SeminormedAddCommGroup α] {B : Set α}
    (hBne : B.Nonempty) (hBb : Bornology.IsBounded B) :
    excess {(0 : α)} B ≤ setSupNorm B := by
  obtain ⟨b, hb⟩ := hBne
  rw [excess_singleton_left]
  exact (Metric.infDist_le_dist_of_mem hb).trans
    ((dist_zero_left b).le.trans (norm_le_setSupNorm hBb hb))

end ExcessHelpers

namespace AssLipsel

variable {D : Real.OMinimalStructure} {d m r : ℕ} (P : AssLipsel D d m r)

/-! ### ITD and AID-FP Iterations (`eq:ITD` and `eq:aidfp`) -/

/-- Fixed-point iteration $w_t(\lambda) = \Phi(w_{t-1}(\lambda), \lambda)$ starting from $w_0$. -/
def itdIterate (w₀ : Euc d) (l : Euc m) : ℕ → Euc d
  | 0 => w₀
  | t + 1 => P.phi (pair2 (itdIterate w₀ l t) l)

lemma itdIterate_def (w₀ : Euc d) (l : Euc m) (t : ℕ) :
    P.itdIterate w₀ l t = Nat.rec w₀ (fun _ w ↦ P.phi (pair2 w l)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change P.phi (pair2 (P.itdIterate w₀ l t) l) = _
    rw [ih]

@[simp] lemma itdIterate_zero (w₀ : Euc d) (l : Euc m) :
    P.itdIterate w₀ l 0 = w₀ := rfl

@[simp] lemma itdIterate_succ (w₀ : Euc d) (l : Euc m) (t : ℕ) :
    P.itdIterate w₀ l (t + 1) = P.phi (pair2 (P.itdIterate w₀ l t) l) := rfl

/-- Iterative Differentiation (ITD) set-valued derivative sequence $\D{w_t}(\lambda)$ of
\eqref{eq:ITD}, starting from $\D{w_0}(\lambda) = \{0\}$. -/
noncomputable def itdDeriv (w₀ : Euc d) (l : Euc m) : ℕ → Set (Euc m →L[ℝ] Euc d)
  | 0 => {(0 : Euc m →L[ℝ] Euc d)}
  | t + 1 => affineSetMap (P.DPhi (P.itdIterate w₀ l t) l) (itdDeriv w₀ l t)

lemma itdDeriv_def (w₀ : Euc d) (l : Euc m) (t : ℕ) :
    P.itdDeriv w₀ l t =
      Nat.rec {(0 : Euc m →L[ℝ] Euc d)}
        (fun k S ↦ affineSetMap (P.DPhi (P.itdIterate w₀ l k) l) S) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change affineSetMap (P.DPhi (P.itdIterate w₀ l t) l) (P.itdDeriv w₀ l t) = _
    rw [ih]

@[simp] lemma itdDeriv_zero (w₀ : Euc d) (l : Euc m) :
    P.itdDeriv w₀ l 0 = {(0 : Euc m →L[ℝ] Euc d)} := rfl

@[simp] lemma itdDeriv_succ (w₀ : Euc d) (l : Euc m) (t : ℕ) :
    P.itdDeriv w₀ l (t + 1) =
      affineSetMap (P.DPhi (P.itdIterate w₀ l t) l) (P.itdDeriv w₀ l t) := rfl

lemma nonempty_itdDeriv (w₀ : Euc d) {l : Euc m} (hl : l ∈ P.openLambda) (t : ℕ) :
    (P.itdDeriv w₀ l t).Nonempty := by
  induction t with
  | zero => exact Set.singleton_nonempty 0
  | succ t ih => exact nonempty_affineSetMap (P.nonempty_DPhi _ hl) ih

lemma isCompact_itdDeriv (w₀ : Euc d) (l : Euc m) (t : ℕ) :
    IsCompact (P.itdDeriv w₀ l t) := by
  induction t with
  | zero => exact isCompact_singleton
  | succ t ih => exact isCompact_affineSetMap (P.isCompact_DPhi _ _) ih

lemma isBounded_itdDeriv (w₀ : Euc d) (l : Euc m) (t : ℕ) :
    Bornology.IsBounded (P.itdDeriv w₀ l t) :=
  (P.isCompact_itdDeriv w₀ l t).isBounded

/-- Approximate Implicit Differentiation with Fixed Point (AID-FP) set-valued derivative sequence
$\D{w_t}^k(\lambda)$ of \eqref{eq:aidfp} evaluated at $u \in \mathbb{R}^d$, starting from
$\D{w_t}^0(\lambda) = \{0\}$. -/
noncomputable def aidfpDeriv (u : Euc d) (l : Euc m) : ℕ → Set (Euc m →L[ℝ] Euc d)
  | 0 => {(0 : Euc m →L[ℝ] Euc d)}
  | k + 1 => affineSetMap (P.DPhi u l) (aidfpDeriv u l k)

lemma aidfpDeriv_def (u : Euc d) (l : Euc m) (k : ℕ) :
    P.aidfpDeriv u l k =
      Nat.rec {(0 : Euc m →L[ℝ] Euc d)} (fun _ S ↦ affineSetMap (P.DPhi u l) S) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change affineSetMap (P.DPhi u l) (P.aidfpDeriv u l k) = _
    rw [ih]

@[simp] lemma aidfpDeriv_zero (u : Euc d) (l : Euc m) :
    P.aidfpDeriv u l 0 = {(0 : Euc m →L[ℝ] Euc d)} := rfl

@[simp] lemma aidfpDeriv_succ (u : Euc d) (l : Euc m) (k : ℕ) :
    P.aidfpDeriv u l (k + 1) = affineSetMap (P.DPhi u l) (P.aidfpDeriv u l k) := rfl

lemma nonempty_aidfpDeriv (u : Euc d) {l : Euc m} (hl : l ∈ P.openLambda) (k : ℕ) :
    (P.aidfpDeriv u l k).Nonempty := by
  induction k with
  | zero => exact Set.singleton_nonempty 0
  | succ k ih => exact nonempty_affineSetMap (P.nonempty_DPhi _ hl) ih

lemma isCompact_aidfpDeriv (u : Euc d) (l : Euc m) (k : ℕ) :
    IsCompact (P.aidfpDeriv u l k) := by
  induction k with
  | zero => exact isCompact_singleton
  | succ k ih => exact isCompact_affineSetMap (P.isCompact_DPhi _ _) ih

lemma isBounded_aidfpDeriv (u : Euc d) (l : Euc m) (k : ℕ) :
    Bornology.IsBounded (P.aidfpDeriv u l k) :=
  (P.isCompact_aidfpDeriv u l k).isBounded

/-! ### Convergence Rate Proofs (`th:itdaidrates`) -/

private lemma excess_singleton_zero_fixConservativeDeriv {l : Euc m} (hl : l ∈ P.openLambda) :
    excess {(0 : Euc m →L[ℝ] Euc d)} (P.fixConservativeDeriv l) ≤
      setSupNorm (P.DPhi₂ (P.fixedPointSol l) l) / (1 - P.q) :=
  (excess_singleton_zero_left (P.nonempty_fixConservativeDeriv l)
    (P.isBounded_fixConservativeDeriv l)).trans (P.setSupNorm_fixConservativeDeriv_le hl)

private lemma excess_affineSetMap_fix_le {l : Euc m} (hl : l ∈ P.openLambda) (u : Euc d)
    {X : Set (Euc m →L[ℝ] Euc d)} (hXb : Bornology.IsBounded X) :
    excess (affineSetMap (P.DPhi u l) X) (P.fixConservativeDeriv l) ≤
      P.q * excess X (P.fixConservativeDeriv l) +
        (1 + setSupNorm (P.fixConservativeDeriv l)) *
          excess (P.DPhi u l) (P.DPhi (P.fixedPointSol l) l) := by
  set F_l := P.fixConservativeDeriv l
  set A_u := P.DPhi u l
  set B_l := P.DPhi (P.fixedPointSol l) l
  have htri : excess (affineSetMap A_u X) (affineSetMap B_l F_l) ≤
      excess (affineSetMap A_u X) (affineSetMap A_u F_l) +
        excess (affineSetMap A_u F_l) (affineSetMap B_l F_l) :=
    excess_triangle
      (isBounded_affineSetMap (P.isBounded_DPhi u l) hXb)
      (nonempty_affineSetMap (P.nonempty_DPhi u hl) (P.nonempty_fixConservativeDeriv l))
      (isCompact_affineSetMap (P.isCompact_DPhi u l)
        (P.isCompact_fixConservativeDeriv l)).isBounded
  have hleft : excess (affineSetMap A_u X) (affineSetMap A_u F_l) ≤ P.q * excess X F_l :=
    (excess_affineSetMap_left_le (P.isBounded_DPhi u l) hXb
      (P.nonempty_fixConservativeDeriv l)).trans
      (mul_le_mul_of_nonneg_right (P.setSupNorm_DPhi₁_le u hl) (excess_nonneg _ _))
  have hright : excess (affineSetMap A_u F_l) (affineSetMap B_l F_l) ≤
      (1 + setSupNorm F_l) * excess A_u B_l :=
    excess_affineSetMap_right_le (P.isBounded_DPhi u l) (P.nonempty_DPhi (P.fixedPointSol l) hl)
      (P.isBounded_fixConservativeDeriv l)
  have hfix : affineSetMap B_l F_l = F_l := P.fixConservativeDeriv_eq_affineSetMap hl
  conv_lhs => rw [← hfix]
  exact htri.trans (add_le_add hleft hright)

private lemma one_add_setSupNorm_fix_le {l : Euc m} (hl : l ∈ P.openLambda) :
    1 + setSupNorm (P.fixConservativeDeriv l) ≤
      (setSupNorm (P.DPhi₂ (P.fixedPointSol l) l) + 1) / (1 - P.q) := by
  have h1q : 0 < 1 - P.q := sub_pos.mpr P.q_lt_one
  have hfix := P.setSupNorm_fixConservativeDeriv_le hl
  calc 1 + setSupNorm (P.fixConservativeDeriv l)
      ≤ 1 + setSupNorm (P.DPhi₂ (P.fixedPointSol l) l) / (1 - P.q) :=
          add_le_add le_rfl hfix
    _ = (setSupNorm (P.DPhi₂ (P.fixedPointSol l) l) + (1 - P.q)) / (1 - P.q) := by
          field_simp [h1q.ne']
          ring
    _ ≤ (setSupNorm (P.DPhi₂ (P.fixedPointSol l) l) + 1) / (1 - P.q) := by
          gcongr
          linarith [P.q_nonneg]

private lemma linear_recurrence_unroll {q : ℝ} (hq0 : 0 ≤ q) (a c : ℕ → ℝ) (_ha0 : 0 ≤ a 0)
    (hstep : ∀ i : ℕ, a (i + 1) ≤ q * a i + c i) (t : ℕ) :
    a t ≤ q ^ t * a 0 + ∑ i ∈ Finset.range t, q ^ (t - 1 - i) * c i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have h1 := hstep t
    have hmul : q * a t ≤ q * (q ^ t * a 0 + ∑ i ∈ Finset.range t, q ^ (t - 1 - i) * c i) :=
      mul_le_mul_of_nonneg_left ih hq0
    have hsum : q * (∑ i ∈ Finset.range t, q ^ (t - 1 - i) * c i) =
        ∑ i ∈ Finset.range t, q ^ (t - i) * c i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hit : i < t := Finset.mem_range.mp hi
      have hexp : t - i = (t - 1 - i) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    calc a (t + 1)
        ≤ q * a t + c t := h1
      _ ≤ q * (q ^ t * a 0 + ∑ i ∈ Finset.range t, q ^ (t - 1 - i) * c i) + c t :=
          add_le_add hmul le_rfl
      _ = q ^ (t + 1) * a 0 + (∑ i ∈ Finset.range t, q ^ (t - i) * c i) + c t := by
          rw [mul_add, hsum, pow_succ']
          ring
      _ = q ^ (t + 1) * a 0 + ((∑ i ∈ Finset.range t, q ^ (t - i) * c i) + c t) :=
          add_assoc _ _ _

/-- **Theorem `th:itdaidrates` (i) — ITD rate for a given stability radius**: Given
$\lambda \in O_\Lambda$ and $R_\lambda > 0$ satisfying the piecewise Lipschitz excess bound of Lemma
`lm:glolipphi`, the ITD iteration \eqref{eq:ITD} satisfies \eqref{eq:itdbound} for all
$t \in \mathbb{N}$ and $w_0 \in \mathbb{R}^d$. -/
theorem itd_rate_of_glolip {l : Euc m} (hl : l ∈ P.openLambda) {R_l : ℝ} (hR_pos : 0 < R_l)
    (hglolip : ∀ u : Euc d,
      excess (P.DPhi u l) (P.DPhi (P.fixedPointSol l) l) ≤
        (if ‖u - P.fixedPointSol l‖ ≤ R_l then P.L
          else P.L + localJumpConstant P.phiSeq P.phiDerivSeq P.phi
            (pair2 (P.fixedPointSol l) l) / R_l) *
          ‖u - P.fixedPointSol l‖)
    (w₀ : Euc d) (t : ℕ) :
    let wStar := P.fixedPointSol l
    let B_l := setSupNorm (P.DPhi₂ wStar l)
    let M_l := localJumpConstant P.phiSeq P.phiDerivSeq P.phi (pair2 wStar l)
    let Δ : ℕ → ℝ := fun i ↦ ‖P.itdIterate w₀ l i - wStar‖
    let δ : ℕ → ℝ := fun i ↦ if R_l < Δ i then 1 else 0
    let δBar : ℝ := (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t, δ i
    excess (P.itdDeriv w₀ l t) (P.fixConservativeDeriv l) ≤
      (B_l / (1 - P.q)) * P.q ^ t +
        ((B_l + 1) / (1 - P.q)) * (P.L + (M_l / R_l) * δBar) * Δ 0 * (t : ℝ) * P.q ^ (t - 1) := by
  dsimp only
  set wStar : Euc d := P.fixedPointSol l
  set B_l : ℝ := setSupNorm (P.DPhi₂ wStar l)
  set M_l : ℝ := localJumpConstant P.phiSeq P.phiDerivSeq P.phi (pair2 wStar l)
  set Δ : ℕ → ℝ := fun i ↦ ‖P.itdIterate w₀ l i - wStar‖
  set δ : ℕ → ℝ := fun i ↦ if R_l < Δ i then 1 else 0
  set δBar : ℝ := (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t, δ i
  have hM0 : 0 ≤ M_l := localJumpConstant_nonneg _ _ _ _
  have h1q_pos : 0 < 1 - P.q := sub_pos.mpr P.q_lt_one
  have hΔ_step : ∀ i : ℕ, Δ (i + 1) ≤ P.q * Δ i := fun i ↦ by
    have hc := (P.contractingWith_slice hl).2.dist_le_mul (P.itdIterate w₀ l i) wStar
    rw [dist_eq_norm, dist_eq_norm, P.fixedPointSol_eq hl] at hc
    dsimp only [Δ, pair2_def]
    exact hc
  have hΔ_pow : ∀ i : ℕ, Δ i ≤ P.q ^ i * Δ 0 := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      calc Δ (i + 1)
          ≤ P.q * Δ i := hΔ_step i
        _ ≤ P.q * (P.q ^ i * Δ 0) := mul_le_mul_of_nonneg_left ih P.q_nonneg
        _ = P.q ^ (i + 1) * Δ 0 := by rw [pow_succ']; ring
  set C_l : ℕ → ℝ := fun i ↦ P.L + (M_l / R_l) * δ i
  have hC_nonneg : ∀ i : ℕ, 0 ≤ C_l i := fun i ↦ by
    have hδ0 : 0 ≤ δ i := by
      dsimp only [δ]
      split_ifs <;> norm_num
    exact add_nonneg P.L_nonneg (mul_nonneg (div_nonneg hM0 hR_pos.le) hδ0)
  have hglolip_i : ∀ i : ℕ,
      excess (P.DPhi (P.itdIterate w₀ l i) l) (P.DPhi wStar l) ≤ C_l i * Δ i := by
    intro i
    have h1 := hglolip (P.itdIterate w₀ l i)
    by_cases hle : Δ i ≤ R_l
    · have hnot : ¬ (R_l < Δ i) := not_lt_of_ge hle
      have hite1 : (if Δ i ≤ R_l then P.L else P.L + M_l / R_l) = P.L := ite_eq_left hle
      have hite2 : δ i = 0 := by dsimp only [δ]; exact ite_eq_right hnot
      rw [hite1] at h1
      dsimp only [C_l]
      rw [hite2, mul_zero, add_zero]
      exact h1
    · have hgt : R_l < Δ i := lt_of_not_ge hle
      have hite1 : (if Δ i ≤ R_l then P.L else P.L + M_l / R_l) = P.L + M_l / R_l :=
        ite_eq_right hle
      have hite2 : δ i = 1 := by dsimp only [δ]; exact ite_eq_left hgt
      rw [hite1] at h1
      dsimp only [C_l]
      rw [hite2, mul_one]
      exact h1
  set a : ℕ → ℝ := fun i ↦ excess (P.itdDeriv w₀ l i) (P.fixConservativeDeriv l)
  set K_fix : ℝ := 1 + setSupNorm (P.fixConservativeDeriv l)
  have hK_fix0 : 0 ≤ K_fix := add_nonneg zero_le_one (setSupNorm_nonneg _)
  set c : ℕ → ℝ := fun i ↦ K_fix * (C_l i * Δ i)
  have hstep : ∀ i : ℕ, a (i + 1) ≤ P.q * a i + c i := fun i ↦ by
    have h1 := P.excess_affineSetMap_fix_le hl (P.itdIterate w₀ l i)
      (P.isBounded_itdDeriv w₀ l i)
    have h2 : K_fix * excess (P.DPhi (P.itdIterate w₀ l i) l) (P.DPhi wStar l) ≤ c i :=
      mul_le_mul_of_nonneg_left (hglolip_i i) hK_fix0
    dsimp only [a]
    rw [itdDeriv_succ]
    exact h1.trans (add_le_add le_rfl h2)
  have hunroll := linear_recurrence_unroll P.q_nonneg a c (excess_nonneg _ _) hstep t
  have hfirst : P.q ^ t * a 0 ≤ (B_l / (1 - P.q)) * P.q ^ t := by
    rw [mul_comm (P.q ^ t) (a 0)]
    exact mul_le_mul_of_nonneg_right (P.excess_singleton_zero_fixConservativeDeriv hl)
      (pow_nonneg P.q_nonneg t)
  have hterm : ∀ i ∈ Finset.range t,
      P.q ^ (t - 1 - i) * c i ≤ K_fix * Δ 0 * P.q ^ (t - 1) * C_l i := by
    intro i hi
    have hit : i < t := Finset.mem_range.mp hi
    have hexp : (t - 1 - i) + i = t - 1 := by omega
    have hpow_eq : P.q ^ (t - 1 - i) * P.q ^ i = P.q ^ (t - 1) := by
      rw [← pow_add, hexp]
    have hmul1 : K_fix * (C_l i * Δ i) ≤ K_fix * (C_l i * (P.q ^ i * Δ 0)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hΔ_pow i) (hC_nonneg i)) hK_fix0
    calc P.q ^ (t - 1 - i) * (K_fix * (C_l i * Δ i))
        ≤ P.q ^ (t - 1 - i) * (K_fix * (C_l i * (P.q ^ i * Δ 0))) :=
            mul_le_mul_of_nonneg_left hmul1 (pow_nonneg P.q_nonneg _)
      _ = K_fix * Δ 0 * (P.q ^ (t - 1 - i) * P.q ^ i) * C_l i := by ring
      _ = K_fix * Δ 0 * P.q ^ (t - 1) * C_l i := by rw [hpow_eq]
  have hsum_C : ∑ i ∈ Finset.range t, C_l i = (t : ℝ) * (P.L + (M_l / R_l) * δBar) := by
    dsimp only [C_l, δBar]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp
    · have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
      field_simp [ht_ne]
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range t, C_l i :=
    Finset.sum_nonneg fun i _ ↦ hC_nonneg i
  have hsecond : ∑ i ∈ Finset.range t, P.q ^ (t - 1 - i) * c i ≤
      ((B_l + 1) / (1 - P.q)) * (P.L + (M_l / R_l) * δBar) * Δ 0 * (t : ℝ) * P.q ^ (t - 1) := by
    have h1 : K_fix * Δ 0 * P.q ^ (t - 1) ≤ ((B_l + 1) / (1 - P.q)) * Δ 0 * P.q ^ (t - 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (P.one_add_setSupNorm_fix_le hl) (norm_nonneg _))
        (pow_nonneg P.q_nonneg _)
    calc ∑ i ∈ Finset.range t, P.q ^ (t - 1 - i) * c i
        ≤ ∑ i ∈ Finset.range t, K_fix * Δ 0 * P.q ^ (t - 1) * C_l i :=
            Finset.sum_le_sum hterm
      _ = K_fix * Δ 0 * P.q ^ (t - 1) * ∑ i ∈ Finset.range t, C_l i :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((B_l + 1) / (1 - P.q)) * Δ 0 * P.q ^ (t - 1) * ∑ i ∈ Finset.range t, C_l i :=
            mul_le_mul_of_nonneg_right h1 hsum_nonneg
      _ = ((B_l + 1) / (1 - P.q)) * (P.L + (M_l / R_l) * δBar) * Δ 0 * (t : ℝ) * P.q ^ (t - 1) :=
          by rw [hsum_C]; ring
  exact hunroll.trans (add_le_add hfirst hsecond)

/-- **Theorem `th:itdaidrates` (ii) — AID-FP rate for a given stability radius**: Given
$\lambda \in O_\Lambda$ and $R_\lambda > 0$ satisfying the piecewise Lipschitz excess bound of Lemma
`lm:glolipphi`, for any sequence $(w_t)_{t \in \mathbb{N}}$ in $\mathbb{R}^d$ and any
$t, k \in \mathbb{N}$, the AID-FP iteration \eqref{eq:aidfp} satisfies \eqref{eq:aidfpbound}. -/
theorem aidfp_rate_of_glolip {l : Euc m} (hl : l ∈ P.openLambda) {R_l : ℝ} (hR_pos : 0 < R_l)
    (hglolip : ∀ u : Euc d,
      excess (P.DPhi u l) (P.DPhi (P.fixedPointSol l) l) ≤
        (if ‖u - P.fixedPointSol l‖ ≤ R_l then P.L
          else P.L + localJumpConstant P.phiSeq P.phiDerivSeq P.phi
            (pair2 (P.fixedPointSol l) l) / R_l) *
          ‖u - P.fixedPointSol l‖)
    (wSeq : ℕ → Euc d) (t k : ℕ) :
    let wStar := P.fixedPointSol l
    let B_l := setSupNorm (P.DPhi₂ wStar l)
    let M_l := localJumpConstant P.phiSeq P.phiDerivSeq P.phi (pair2 wStar l)
    let Δ_t := ‖wSeq t - wStar‖
    let δ_t : ℝ := if R_l < Δ_t then 1 else 0
    excess (P.aidfpDeriv (wSeq t) l k) (P.fixConservativeDeriv l) ≤
      (B_l / (1 - P.q)) * P.q ^ k +
        ((B_l + 1) / (1 - P.q)) * (P.L + (M_l / R_l) * δ_t) *
          ((1 - P.q ^ k) / (1 - P.q)) * Δ_t := by
  dsimp only
  set wStar : Euc d := P.fixedPointSol l
  set B_l : ℝ := setSupNorm (P.DPhi₂ wStar l)
  set M_l : ℝ := localJumpConstant P.phiSeq P.phiDerivSeq P.phi (pair2 wStar l)
  set Δ_t : ℝ := ‖wSeq t - wStar‖
  set δ_t : ℝ := if R_l < Δ_t then 1 else 0
  have hM0 : 0 ≤ M_l := localJumpConstant_nonneg _ _ _ _
  have h1q_pos : 0 < 1 - P.q := sub_pos.mpr P.q_lt_one
  set C_t : ℝ := P.L + (M_l / R_l) * δ_t
  have hC0 : 0 ≤ C_t := by
    have hδ0 : 0 ≤ δ_t := by
      dsimp only [δ_t]
      split_ifs <;> norm_num
    exact add_nonneg P.L_nonneg (mul_nonneg (div_nonneg hM0 hR_pos.le) hδ0)
  have hglolip_t : excess (P.DPhi (wSeq t) l) (P.DPhi wStar l) ≤ C_t * Δ_t := by
    have h1 := hglolip (wSeq t)
    by_cases hle : Δ_t ≤ R_l
    · have hnot : ¬ (R_l < Δ_t) := not_lt_of_ge hle
      rw [ite_eq_left hle] at h1
      dsimp only [C_t, δ_t]
      rw [ite_eq_right hnot, mul_zero, add_zero]
      exact h1
    · have hgt : R_l < Δ_t := lt_of_not_ge hle
      rw [ite_eq_right hle] at h1
      dsimp only [C_t, δ_t]
      rw [ite_eq_left hgt, mul_one]
      exact h1
  set K_fix : ℝ := 1 + setSupNorm (P.fixConservativeDeriv l)
  have hK_fix0 : 0 ≤ K_fix := add_nonneg zero_le_one (setSupNorm_nonneg _)
  set b_t : ℝ := K_fix * (C_t * Δ_t)
  have hb_t0 : 0 ≤ b_t := mul_nonneg hK_fix0 (mul_nonneg hC0 (norm_nonneg _))
  set a : ℕ → ℝ := fun j ↦ excess (P.aidfpDeriv (wSeq t) l j) (P.fixConservativeDeriv l)
  have hstep : ∀ j : ℕ, a (j + 1) ≤ P.q * a j + b_t := fun j ↦ by
    have h1 := P.excess_affineSetMap_fix_le hl (wSeq t) (P.isBounded_aidfpDeriv (wSeq t) l j)
    have h2 : K_fix * excess (P.DPhi (wSeq t) l) (P.DPhi wStar l) ≤ b_t :=
      mul_le_mul_of_nonneg_left hglolip_t hK_fix0
    dsimp only [a]
    rw [aidfpDeriv_succ]
    exact h1.trans (add_le_add le_rfl h2)
  have hunroll := linear_recurrence_unroll P.q_nonneg a (fun _ ↦ b_t) (excess_nonneg _ _) hstep k
  have hgeom : ∑ i ∈ Finset.range k, P.q ^ (k - 1 - i) = (1 - P.q ^ k) / (1 - P.q) := by
    have hrev : ∑ i ∈ Finset.range k, P.q ^ (k - 1 - i) = ∑ i ∈ Finset.range k, P.q ^ i := by
      rw [← Finset.sum_range_reflect (fun i ↦ P.q ^ i) k]
    rw [hrev, geom_sum_eq P.q_lt_one.ne k, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hfirst : P.q ^ k * a 0 ≤ (B_l / (1 - P.q)) * P.q ^ k := by
    rw [mul_comm (P.q ^ k) (a 0)]
    exact mul_le_mul_of_nonneg_right (P.excess_singleton_zero_fixConservativeDeriv hl)
      (pow_nonneg P.q_nonneg k)
  have hsecond : ∑ i ∈ Finset.range k, P.q ^ (k - 1 - i) * b_t ≤
      ((B_l + 1) / (1 - P.q)) * C_t * ((1 - P.q ^ k) / (1 - P.q)) * Δ_t := by
    have h01 : 0 ≤ (1 - P.q ^ k) / (1 - P.q) :=
      div_nonneg (sub_nonneg.mpr (pow_le_one₀ P.q_nonneg P.q_lt_one.le)) h1q_pos.le
    calc ∑ i ∈ Finset.range k, P.q ^ (k - 1 - i) * b_t
        = (∑ i ∈ Finset.range k, P.q ^ (k - 1 - i)) * b_t :=
            (Finset.sum_mul _ _ _).symm
      _ = ((1 - P.q ^ k) / (1 - P.q)) * (K_fix * (C_t * Δ_t)) := by rw [hgeom]
      _ = K_fix * C_t * ((1 - P.q ^ k) / (1 - P.q)) * Δ_t := by ring
      _ ≤ ((B_l + 1) / (1 - P.q)) * C_t * ((1 - P.q ^ k) / (1 - P.q)) * Δ_t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (P.one_add_setSupNorm_fix_le hl) hC0) h01)
              (norm_nonneg _)
  exact hunroll.trans (add_le_add hfirst hsecond)

/-- **Theorem `th:itdaidrates` (Nonsmooth ITD and AID-FP Rates)**: Under Assumption `ass:lipsel`,
for every $\lambda \in \Lambda$ (and in fact every $\lambda \in O_\Lambda$), there exists
$R_\lambda > 0$ such that:
1. The ITD iteration \eqref{eq:ITD} satisfies \eqref{eq:itdbound} for all $t \in \mathbb{N}$ and
   $w_0 \in \mathbb{R}^d$.
2. The AID-FP iteration \eqref{eq:aidfp} satisfies \eqref{eq:aidfpbound} for any sequence
   $(w_t)_{t \in \mathbb{N}}$ and all $t, k \in \mathbb{N}$.
3. For the fixed-point iteration $w_t(\lambda) = \Phi(w_{t-1}(\lambda), \lambda)$, we have
   $\Delta_t \le q \Delta_{t-1} \le q^t \Delta_0$, and there exists $\tau_\lambda \in \mathbb{N}$
   such that $\delta_\lambda(t) = \mathbf{1}\{t < \tau_\lambda\}$ for all $t \in \mathbb{N}$, with
   $\bar{\delta}_\lambda(t) \le 1$ for all $t \in \mathbb{N}$ and
   $\delta_\lambda(t) \le \bar{\delta}_\lambda(t)$ for all $t \ge 1$. -/
theorem itd_and_aidfp_rates {l : Euc m} (hl : l ∈ P.openLambda) :
    ∃ R_l > 0,
      (∀ (w₀ : Euc d) (t : ℕ),
        let wStar := P.fixedPointSol l
        let B_l := setSupNorm (P.DPhi₂ wStar l)
        let M_l := localJumpConstant P.phiSeq P.phiDerivSeq P.phi (pair2 wStar l)
        let Δ : ℕ → ℝ := fun i ↦ ‖P.itdIterate w₀ l i - wStar‖
        let δ : ℕ → ℝ := fun i ↦ if R_l < Δ i then 1 else 0
        let δBar : ℝ := (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t, δ i
        excess (P.itdDeriv w₀ l t) (P.fixConservativeDeriv l) ≤
          (B_l / (1 - P.q)) * P.q ^ t +
            ((B_l + 1) / (1 - P.q)) * (P.L + (M_l / R_l) * δBar) * Δ 0 * (t : ℝ) *
              P.q ^ (t - 1)) ∧
      (∀ (wSeq : ℕ → Euc d) (t k : ℕ),
        let wStar := P.fixedPointSol l
        let B_l := setSupNorm (P.DPhi₂ wStar l)
        let M_l := localJumpConstant P.phiSeq P.phiDerivSeq P.phi (pair2 wStar l)
        let Δ_t := ‖wSeq t - wStar‖
        let δ_t : ℝ := if R_l < Δ_t then 1 else 0
        excess (P.aidfpDeriv (wSeq t) l k) (P.fixConservativeDeriv l) ≤
          (B_l / (1 - P.q)) * P.q ^ k +
            ((B_l + 1) / (1 - P.q)) * (P.L + (M_l / R_l) * δ_t) * ((1 - P.q ^ k) / (1 - P.q)) *
              Δ_t) ∧
      (∀ w₀ : Euc d,
        let wStar := P.fixedPointSol l
        let Δ : ℕ → ℝ := fun i ↦ ‖P.itdIterate w₀ l i - wStar‖
        let δ : ℕ → ℝ := fun i ↦ if R_l < Δ i then 1 else 0
        let δBar : ℕ → ℝ := fun t ↦ (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t, δ i
        (∀ t : ℕ, Δ (t + 1) ≤ P.q * Δ t) ∧
        (∀ t : ℕ, Δ t ≤ P.q ^ t * Δ 0) ∧
        ∃ τ : ℕ, (∀ t : ℕ, δ t = if t < τ then 1 else 0) ∧
          (∀ t : ℕ, δBar t ≤ 1) ∧
          (∀ t ≥ 1, δ t ≤ δBar t)) := by
  obtain ⟨R_l, hR_pos, hglolip⟩ := P.glolip_fixedPoint hl
  refine ⟨R_l, hR_pos,
    fun w₀ t ↦ P.itd_rate_of_glolip hl hR_pos hglolip w₀ t,
    fun wSeq t k ↦ P.aidfp_rate_of_glolip hl hR_pos hglolip wSeq t k,
    fun w₀ ↦ ?_⟩
  dsimp only
  set wStar : Euc d := P.fixedPointSol l
  set Δ : ℕ → ℝ := fun i ↦ ‖P.itdIterate w₀ l i - wStar‖
  set δ : ℕ → ℝ := fun i ↦ if R_l < Δ i then 1 else 0
  set δBar : ℕ → ℝ := fun t ↦ (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t, δ i
  have hstep : ∀ t : ℕ, Δ (t + 1) ≤ P.q * Δ t := fun t ↦ by
    have hc := (P.contractingWith_slice hl).2.dist_le_mul (P.itdIterate w₀ l t) wStar
    rw [dist_eq_norm, dist_eq_norm, P.fixedPointSol_eq hl] at hc
    dsimp only [Δ, pair2_def]
    exact hc
  have hpow : ∀ t : ℕ, Δ t ≤ P.q ^ t * Δ 0 := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      calc Δ (t + 1)
          ≤ P.q * Δ t := hstep t
        _ ≤ P.q * (P.q ^ t * Δ 0) := mul_le_mul_of_nonneg_left ih P.q_nonneg
        _ = P.q ^ (t + 1) * Δ 0 := by rw [pow_succ']; ring
  have hanti : Antitone Δ := antitone_nat_of_succ_le fun t ↦
    (hstep t).trans (mul_le_of_le_one_left (norm_nonneg _) P.q_lt_one.le)
  have hlim0 : Tendsto (fun t : ℕ ↦ P.q ^ t * Δ 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one P.q_nonneg P.q_lt_one).mul_const (Δ 0)
  have hN_ev := (tendsto_order.1 hlim0).2 R_l hR_pos
  rw [eventually_atTop] at hN_ev
  obtain ⟨N, hN⟩ := hN_ev
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun t ↦ Δ t ≤ R_l
  have hN_mem : N ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self N),
      (hpow N).trans (hN N le_rfl).le⟩
  set τ : ℕ := S.min' ⟨N, hN_mem⟩
  have hτ_mem : τ ∈ S := Finset.min'_mem S ⟨N, hN_mem⟩
  have hτ_le_N : τ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hτ_mem).1)
  have hΔτ_le : Δ τ ≤ R_l := (Finset.mem_filter.mp hτ_mem).2
  have hδ_eq : ∀ t : ℕ, δ t = if t < τ then 1 else 0 := by
    intro t
    by_cases ht : t < τ
    · have ht_not_S : t ∉ S := fun htS ↦ not_lt_of_ge (Finset.min'_le S t htS) ht
      have hnot_le : ¬ (Δ t ≤ R_l) := fun hle ↦
        ht_not_S (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (ht.le.trans hτ_le_N)), hle⟩)
      have hgt : R_l < Δ t := lt_of_not_ge hnot_le
      rw [ite_eq_left ht]
      exact ite_eq_left hgt
    · have hτ_le : τ ≤ t := le_of_not_gt ht
      have hle : Δ t ≤ R_l := (hanti hτ_le).trans hΔτ_le
      have hnot_gt : ¬ (R_l < Δ t) := not_lt_of_ge hle
      rw [ite_eq_right ht]
      exact ite_eq_right hnot_gt
  have hδ_le_one : ∀ t : ℕ, δ t ≤ 1 := fun t ↦ by
    dsimp only [δ]
    split_ifs <;> norm_num
  have hδBar_le : ∀ t : ℕ, δBar t ≤ 1 := by
    intro t
    dsimp only [δBar]
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp
    · have ht_pos' : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      have hsum : ∑ i ∈ Finset.range t, δ i ≤ (t : ℝ) := by
        calc ∑ i ∈ Finset.range t, δ i
            ≤ ∑ _i ∈ Finset.range t, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hδ_le_one i
          _ = (t : ℝ) := by simp
      rw [inv_mul_eq_div]
      exact (div_le_one ht_pos').mpr hsum
  have hδ_le_δBar : ∀ t ≥ 1, δ t ≤ δBar t := by
    intro t ht1
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp ht1)
    by_cases ht : t < τ
    · rw [hδ_eq t, ite_eq_left ht]
      have hsum : ∑ i ∈ Finset.range t, δ i = (t : ℝ) := by
        have hcongr : ∀ i ∈ Finset.range t, δ i = 1 := fun i hi ↦ by
          rw [hδ_eq i, ite_eq_left ((Finset.mem_range.mp hi).trans ht)]
        rw [Finset.sum_congr rfl hcongr]
        simp
      dsimp only [δBar]
      rw [hsum, inv_mul_cancel₀ ht_pos.ne']
    · rw [hδ_eq t, ite_eq_right ht]
      dsimp only [δBar]
      refine mul_nonneg (inv_nonneg.mpr ht_pos.le) (Finset.sum_nonneg fun i _ ↦ ?_)
      dsimp only [δ]
      split_ifs <;> norm_num
  exact ⟨hstep, hpow, τ, hδ_eq, hδBar_le, hδ_le_δBar⟩

end AssLipsel

end Papers.arxiv_2403_11687
