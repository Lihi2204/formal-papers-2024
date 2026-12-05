module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2407_13564.Algorithms

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Topology.Order.Compact

/-!
# Fixed-Point Existence, Uniform Bound, and Aggregate Minimizer Existence

Formalizes Theorem 2.4 and the strong-convexity minimizer existence theorem
from Sections 1–3 of `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):

- **Theorem 2.4**: whenever `T_α` is a `(1 - C α)`-contraction in
  `‖·‖_{π ⊗ 1_d}` (`0 < C`, `0 < α`, `C α ≤ 1`), `T_α` has a unique fixed point `w^α` satisfying
  `‖w^α‖_{π ⊗ 1_d} ≤ (1 / C) ‖J(∇F(0))‖_{π ⊗ 1_d}` (`existsUnique_fixedPoint_and_norm_le`).
- Named canonical fixed point selector `fixedPointOp` with specification and uniqueness lemmas
  (`fixedPointOp_eq_self`, `piVecNorm_fixedPointOp_le`, `eq_fixedPointOp`).
- Existence and uniqueness of the global minimizer `x_*` of any `μ`-strongly convex smooth
  objective on `EuclideanSpace ℝ (Fin d)` (`existsUnique_isMinOn_of_strongConvexOn`).

## Main declarations

- `Papers.arxiv_2407_13564.existsUnique_fixedPoint_and_norm_le` (Theorem `\label{thm-2-4}`)
- `Papers.arxiv_2407_13564.fixedPointOp`, `Papers.arxiv_2407_13564.fixedPointOp_eq_self`,
  `Papers.arxiv_2407_13564.piVecNorm_fixedPointOp_le`, `Papers.arxiv_2407_13564.eq_fixedPointOp`
- `Papers.arxiv_2407_13564.existsUnique_isMinOn_of_strongConvexOn`

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 1 (line 130, existence and uniqueness of $x_*$):
  `existsUnique_isMinOn_of_strongConvexOn`.
- Section 2 and Section 3 (proof of `\label{thm-2-4}`):
  `existsUnique_fixedPoint_and_norm_le`, `fixedPointOp`.

## Formalization Notes

In the proof of Theorem `\label{thm-2-4}` (line 830), $u(1)$ is printed as
$\alpha J(\nabla F(0))$ rather than $-\alpha J(\nabla F(0))$; the sign does not affect
$\|u(1) - u(0)\|_{\pi \otimes \mathbf{1}_d}$.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace InnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section FixedPointTheorem

variable {n d : ℕ}

/-- Auxiliary Picard sequence `u(0) = 0`, `u(t+1) = T_α(u(t))`. -/
private noncomputable def picardSeq (W : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    ℕ → (Fin n → EuclideanSpace ℝ (Fin d))
  | 0 => 0
  | t + 1 => gradPushOp W π g α (picardSeq W π g α t)

/-- Let $\pi \in \mathbb{R}_{>0}^n$, $C > 0$, and $\alpha > 0$ satisfy $C \alpha \le 1$ (so
$0 \le 1 - C \alpha < 1$). If $T_\alpha$ is a $(1 - C \alpha)$-contraction with respect to
$\|\cdot\|_{\pi \otimes \mathbf{1}_d}$, then:
1. $T_\alpha$ has a unique fixed point $w^\alpha$ satisfying $T_\alpha(w^\alpha) = w^\alpha$;
2. $\|w^\alpha\|_{\pi \otimes \mathbf{1}_d} \le
   \frac{1}{C} \|J(\nabla F(0))\|_{\pi \otimes \mathbf{1}_d}$,
   where $J(\nabla F(0)) = \mathrm{mixOp}\,W\,(\lambda j.\, g_j(0))$. -/
theorem existsUnique_fixedPoint_and_norm_le {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α) (hCα : C * α ≤ 1)
    (hT : ∀ w v : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
        (1 - C * α) * piVecNorm π (w - v)) :
    ∃! wStar : Fin n → EuclideanSpace ℝ (Fin d),
      gradPushOp W π g α wStar = wStar ∧
        piVecNorm π wStar ≤ (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0)) := by
  let u := picardSeq W π g α
  have hu0 : u 0 = 0 := rfl
  let r : ℝ := 1 - C * α
  have hr_nn : 0 ≤ r := sub_nonneg.mpr hCα
  have hr_lt : r < 1 := by linarith [mul_pos hC hα]
  have hdiff_pow : ∀ t : ℕ, piVecNorm π (u (t + 1) - u t) ≤ r ^ t * piVecNorm π (u 1 - u 0) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc piVecNorm π (u (t + 2) - u (t + 1))
          = piVecNorm π (gradPushOp W π g α (u (t + 1)) - gradPushOp W π g α (u t)) := rfl
        _ ≤ r * piVecNorm π (u (t + 1) - u t) := hT (u (t + 1)) (u t)
        _ ≤ r * (r ^ t * piVecNorm π (u 1 - u 0)) := mul_le_mul_of_nonneg_left ih hr_nn
        _ = r ^ (t + 1) * piVecNorm π (u 1 - u 0) := by rw [pow_succ', mul_assoc]
  let πmin : ℝ := if hn : 0 < n then
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ π else 1
  let πmax : ℝ := if hn : 0 < n then
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ π else 1
  have hπmin_pos : 0 < πmin := by
    dsimp only [πmin]
    split_ifs with hn
    · exact (Finset.lt_inf'_iff _).mpr fun k _ ↦ hπ k
    · exact one_pos
  have hπ_le_max : ∀ k : Fin n, π k ≤ πmax := fun k ↦ by
    dsimp only [πmax]
    split_ifs with hn
    · exact Finset.le_sup' π (Finset.mem_univ k)
    · exact absurd (Fin.pos k) hn
  have hmin_le_π : ∀ k : Fin n, πmin ≤ π k := fun k ↦ by
    dsimp only [πmin]
    split_ifs with hn
    · exact Finset.inf'_le π (Finset.mem_univ k)
    · exact absurd (Fin.pos k) hn
  have hnorm_le_piVec : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      ‖x‖ ≤ Real.sqrt πmax * piVecNorm π x := by
    intro x
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (piVecNorm_nonneg _ _))]
    intro k
    have hkx : (1 / π k) * ‖x k‖ ^ 2 ≤ (piVecNorm π x) ^ 2 := by
      rw [piVecNorm_sq hπ]
      exact Finset.single_le_sum (f := fun j ↦ (1 / π j) * ‖x j‖ ^ 2)
        (fun j _ ↦ mul_nonneg (div_nonneg zero_le_one (hπ j).le) (sq_nonneg _))
        (Finset.mem_univ k)
    have hsq : ‖x k‖ ^ 2 ≤ πmax * (piVecNorm π x) ^ 2 := by
      have h1 : ‖x k‖ ^ 2 ≤ π k * (piVecNorm π x) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hkx (hπ k).le
        have hcancel : π k * ((1 / π k) * ‖x k‖ ^ 2) = ‖x k‖ ^ 2 := by
          have hπ0 : π k ≠ 0 := (hπ k).ne'
          field_simp
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (hπ_le_max k) (sq_nonneg _))
    rw [← Real.sqrt_sq (norm_nonneg (x k)), ← Real.sqrt_sq (piVecNorm_nonneg π x),
      ← Real.sqrt_mul ((hπ k).le.trans (hπ_le_max k))]
    exact Real.sqrt_le_sqrt (by simpa [Real.sq_sqrt (piVecNorm_nonneg π x)] using hsq)
  have h_cauchy_piVec : ∀ s t : ℕ, s ≤ t →
      piVecNorm π (u t - u s) ≤ (r ^ s / (1 - r)) * piVecNorm π (u 1 - u 0) := by
    intro s t hst
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hst
    have htri : ∀ k : ℕ, piVecNorm π (u (s + k) - u s) ≤
        (∑ j ∈ Finset.range k, r ^ (s + j)) * piVecNorm π (u 1 - u 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        calc piVecNorm π (u (s + (k + 1)) - u s)
            ≤ piVecNorm π (u (s + k + 1) - u (s + k)) + piVecNorm π (u (s + k) - u s) :=
              piVecNorm_sub_le_add hπ _ _ _
          _ ≤ r ^ (s + k) * piVecNorm π (u 1 - u 0) +
                (∑ j ∈ Finset.range k, r ^ (s + j)) * piVecNorm π (u 1 - u 0) :=
              add_le_add (hdiff_pow (s + k)) ihk
          _ = (∑ j ∈ Finset.range (k + 1), r ^ (s + j)) * piVecNorm π (u 1 - u 0) := by
              rw [Finset.sum_range_succ]; ring
    have hgeom : ∑ j ∈ Finset.range m, r ^ (s + j) ≤ r ^ s / (1 - r) := by
      have hfactor : ∑ j ∈ Finset.range m, r ^ (s + j) = r ^ s * ∑ j ∈ Finset.range m, r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]
      rw [hfactor]
      have hsum_le : ∑ j ∈ Finset.range m, r ^ j ≤ 1 / (1 - r) := by
        rw [geom_sum_eq hr_lt.ne]
        have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
        have hrew : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
          have hne1 : 1 - r ≠ 0 := h1mr.ne'
          have hne2 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt.ne
          field_simp
          ring
        rw [hrew, div_le_div_iff_of_pos_right h1mr]
        linarith [pow_nonneg hr_nn m]
      calc r ^ s * ∑ j ∈ Finset.range m, r ^ j
          ≤ r ^ s * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hr_nn s)
        _ = r ^ s / (1 - r) := by ring
    exact (htri m).trans (mul_le_mul_of_nonneg_right hgeom (piVecNorm_nonneg _ _))
  have hCauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    let M : ℝ := Real.sqrt πmax * (piVecNorm π (u 1 - u 0) / (1 - r)) + 1
    have hlim : Filter.Tendsto (fun s : ℕ ↦ r ^ s * M) Filter.atTop (nhds 0) := by
      simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const M
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨N, fun s hs t ht ↦ ?_⟩
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm]
      exact this t ht s hs (le_of_not_ge hst)
    have hlt := hN s hs
    have hbound : dist (u s) (u t) ≤ Real.sqrt πmax * piVecNorm π (u t - u s) := by
      rw [dist_comm, dist_eq_norm]
      exact hnorm_le_piVec (u t - u s)
    have hbound2 : Real.sqrt πmax * piVecNorm π (u t - u s) ≤ r ^ s * M := by
      have h1 := mul_le_mul_of_nonneg_left (h_cauchy_piVec s t hst) (Real.sqrt_nonneg πmax)
      have h2 : Real.sqrt πmax * (r ^ s / (1 - r) * piVecNorm π (u 1 - u 0)) =
          r ^ s * (Real.sqrt πmax * (piVecNorm π (u 1 - u 0) / (1 - r))) := by ring
      rw [h2] at h1
      have h3 : r ^ s * (Real.sqrt πmax * (piVecNorm π (u 1 - u 0) / (1 - r))) ≤ r ^ s * M :=
        mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (pow_nonneg hr_nn s)
      exact h1.trans h3
    exact (hbound.trans hbound2).trans_lt hlt
  obtain ⟨wStar, hwStar⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hpiVec_cont : Continuous (piVecNorm (d := d) π) := continuous_piVecNorm π
  have hT_cont : Continuous (gradPushOp W π g α) := by
    rw [Metric.continuous_iff]
    intro w ε hε
    have hpi_le : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        piVecNorm π x ≤ Real.sqrt ((n : ℝ) / πmin) * ‖x‖ := by
      intro x
      rw [← Real.sqrt_sq (piVecNorm_nonneg π x), piVecNorm_sq hπ]
      have hsum_le : ∑ j : Fin n, (1 / π j) * ‖x j‖ ^ 2 ≤ ((n : ℝ) / πmin) * ‖x‖ ^ 2 := by
        calc ∑ j : Fin n, (1 / π j) * ‖x j‖ ^ 2
            ≤ ∑ _j : Fin n, (1 / πmin) * ‖x‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              refine mul_le_mul ?_ ?_ (sq_nonneg _) (div_nonneg zero_le_one hπmin_pos.le)
              · exact one_div_le_one_div_of_le hπmin_pos (hmin_le_π j)
              · exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x j) 2
          _ = ((n : ℝ) / πmin) * ‖x‖ ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hsqrt := Real.sqrt_le_sqrt hsum_le
      rwa [Real.sqrt_mul (div_nonneg (Nat.cast_nonneg n) hπmin_pos.le),
        Real.sqrt_sq (norm_nonneg x)] at hsqrt
    let K : ℝ := Real.sqrt πmax * (r * Real.sqrt ((n : ℝ) / πmin)) + 1
    have hK_pos : 0 < K := by
      have : 0 ≤ Real.sqrt πmax * (r * Real.sqrt ((n : ℝ) / πmin)) :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hr_nn (Real.sqrt_nonneg _))
      linarith
    refine ⟨ε / K, div_pos hε hK_pos, fun v hv ↦ ?_⟩
    rw [dist_eq_norm] at hv ⊢
    calc ‖gradPushOp W π g α v - gradPushOp W π g α w‖
        ≤ Real.sqrt πmax * piVecNorm π (gradPushOp W π g α v - gradPushOp W π g α w) :=
          hnorm_le_piVec _
      _ ≤ Real.sqrt πmax * (r * piVecNorm π (v - w)) :=
          mul_le_mul_of_nonneg_left (hT v w) (Real.sqrt_nonneg πmax)
      _ ≤ Real.sqrt πmax * (r * (Real.sqrt ((n : ℝ) / πmin) * ‖v - w‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpi_le (v - w)) hr_nn)
            (Real.sqrt_nonneg πmax)
      _ < K * (ε / K) := by
          have hle : Real.sqrt πmax * (r * (Real.sqrt ((n : ℝ) / πmin) * ‖v - w‖)) ≤
              K * ‖v - w‖ := by
            have hnn : 0 ≤ ‖v - w‖ := norm_nonneg _
            have hsub : Real.sqrt πmax * (r * (Real.sqrt ((n : ℝ) / πmin) * ‖v - w‖)) =
                (K - 1) * ‖v - w‖ := by dsimp [K]; ring
            linarith
          exact hle.trans_lt (mul_lt_mul_of_pos_left hv hK_pos)
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hwStar_fp : gradPushOp W π g α wStar = wStar := by
    have h1 : Filter.Tendsto (fun t ↦ u (t + 1)) Filter.atTop (nhds wStar) :=
      hwStar.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun t ↦ gradPushOp W π g α (u t)) Filter.atTop
        (nhds (gradPushOp W π g α wStar)) :=
      (hT_cont.tendsto wStar).comp hwStar
    exact tendsto_nhds_unique h2 h1
  have hwStar_norm : piVecNorm π wStar ≤ (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0)) := by
    have h0_le : ∀ t : ℕ, piVecNorm π (u t) ≤ (1 / (1 - r)) * piVecNorm π (u 1 - u 0) := by
      intro t
      simpa [hu0, sub_zero, pow_zero] using h_cauchy_piVec 0 t (Nat.zero_le t)
    have hlim_norm : Filter.Tendsto (fun t ↦ piVecNorm π (u t)) Filter.atTop
        (nhds (piVecNorm π wStar)) :=
      (hpiVec_cont.tendsto wStar).comp hwStar
    have hbound_lim : piVecNorm π wStar ≤ (1 / (1 - r)) * piVecNorm π (u 1 - u 0) :=
      le_of_tendsto hlim_norm (Filter.Eventually.of_forall h0_le)
    have hu1_eq : u 1 - u 0 = (-α) • mixOp W (fun j ↦ g j 0) := by
      ext i l
      have hi : u 1 i = ∑ j : Fin n, W i j • (-(α • g j 0)) := by
        simp [u, picardSeq, gradPushOp_apply]
      have h0i : u 0 i = 0 := rfl
      have hsum : (∑ j : Fin n, W i j • (-(α • g j 0))) =
          (-α) • ∑ j : Fin n, W i j • g j 0 := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ext m
        simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        ring
      simp only [Pi.sub_apply, h0i, sub_zero, hi, hsum, Pi.smul_apply, mixOp_apply]
    rw [hu1_eq, piVecNorm_smul, abs_neg, abs_of_pos hα] at hbound_lim
    have hden : 1 - r = C * α := by dsimp [r]; ring
    rw [hden] at hbound_lim
    refine hbound_lim.trans_eq ?_
    field_simp [hC.ne', hα.ne']
  refine ⟨wStar, ⟨hwStar_fp, hwStar_norm⟩, ?_⟩
  rintro w' ⟨hw'_fp, _⟩
  have hcontr := hT w' wStar
  rw [hw'_fp, hwStar_fp] at hcontr
  have hnorm0 : piVecNorm π (w' - wStar) = 0 := by
    nlinarith [piVecNorm_nonneg π (w' - wStar), mul_pos hC hα]
  exact sub_eq_zero.mp ((piVecNorm_eq_zero_iff hπ).mp hnorm0)

/-- The canonical fixed point $w^\alpha$ of `gradPushOp W π g α` selected from
`existsUnique_fixedPoint_and_norm_le`. -/
noncomputable def fixedPointOp {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α) (hCα : C * α ≤ 1)
    (hT : ∀ w v : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
        (1 - C * α) * piVecNorm π (w - v)) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  (existsUnique_fixedPoint_and_norm_le hπ hC hα hCα hT).choose

/-- Fixed-point equation $T_\alpha(w^\alpha) = w^\alpha$ for `fixedPointOp`. -/
theorem fixedPointOp_eq_self {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α) (hCα : C * α ≤ 1)
    (hT : ∀ w v : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
        (1 - C * α) * piVecNorm π (w - v)) :
    gradPushOp W π g α (fixedPointOp hπ W g hC hα hCα hT) =
      fixedPointOp hπ W g hC hα hCα hT :=
  (existsUnique_fixedPoint_and_norm_le hπ hC hα hCα hT).choose_spec.1.1

/-- Uniform norm bound $\|w^\alpha\|_{\pi \otimes \mathbf{1}_d} \le
\frac{1}{C} \|J(\nabla F(0))\|_{\pi \otimes \mathbf{1}_d}$ for `fixedPointOp`. -/
theorem piVecNorm_fixedPointOp_le {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α) (hCα : C * α ≤ 1)
    (hT : ∀ w v : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
        (1 - C * α) * piVecNorm π (w - v)) :
    piVecNorm π (fixedPointOp hπ W g hC hα hCα hT) ≤
      (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0)) :=
  (existsUnique_fixedPoint_and_norm_le hπ hC hα hCα hT).choose_spec.1.2

/-- Uniqueness characterization of `fixedPointOp`. -/
theorem eq_fixedPointOp {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α) (hCα : C * α ≤ 1)
    (hT : ∀ w v : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
        (1 - C * α) * piVecNorm π (w - v))
    {w : Fin n → EuclideanSpace ℝ (Fin d)} (hw : gradPushOp W π g α w = w) :
    w = fixedPointOp hπ W g hC hα hCα hT := by
  have hcontr := hT w (fixedPointOp hπ W g hC hα hCα hT)
  rw [hw, fixedPointOp_eq_self hπ hC hα hCα hT] at hcontr
  have hnorm0 : piVecNorm π (w - fixedPointOp hπ W g hC hα hCα hT) = 0 := by
    nlinarith [piVecNorm_nonneg π (w - fixedPointOp hπ W g hC hα hCα hT), mul_pos hC hα]
  exact sub_eq_zero.mp ((piVecNorm_eq_zero_iff hπ).mp hnorm0)

end FixedPointTheorem

section MinimizerExistence

/-- Existence and uniqueness of the global minimizer $x_*$ of a `μ`-strongly convex smooth
objective function on `EuclideanSpace ℝ (Fin d)` (`μ > 0`). -/
theorem existsUnique_isMinOn_of_strongConvexOn {d : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hf_sc : StrongConvexOn Set.univ μ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f g) :
    ∃! xStar : EuclideanSpace ℝ (Fin d), IsMinOn f Set.univ xStar := by
  let R : ℝ := 2 * ‖g 0‖ / μ + 1
  have hR_pos : 0 < R := by positivity
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨xStar, _, hxStar_ball⟩ :=
    hcomp.exists_isMinOn hne hf_sm.continuous.continuousOn
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall_self hR_pos.le
  have hxStar_le_zero : f xStar ≤ f 0 := hxStar_ball h0_mem
  have hxStar_min : IsMinOn f Set.univ xStar := by
    intro x _
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact hxStar_ball hx
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hsc_lb := hf_sc.add_inner_add_half_le_of_hasFDerivAt (hf_sm.hasFDerivAt 0) x
      have hcs : - (‖g 0‖ * ‖x‖) ≤ ⟪g 0, x⟫_ℝ := by
        have habs := abs_real_inner_le_norm (g 0) x
        linarith [(abs_le.mp habs).1]
      have hquad : f 0 < f x := by
        rw [sub_zero] at hsc_lb
        have h1 : f 0 - ‖g 0‖ * ‖x‖ + μ / 2 * ‖x‖ ^ 2 ≤ f x := by linarith
        have h2 : 0 < (μ / 2 * ‖x‖ - ‖g 0‖) * ‖x‖ := by
          have hR_le : ‖g 0‖ < μ / 2 * ‖x‖ := by
            have h1' : 2 * ‖g 0‖ / μ < ‖x‖ := by linarith
            have h2' : 2 * ‖g 0‖ < ‖x‖ * μ := (div_lt_iff₀ hμ).mp h1'
            linarith
          exact mul_pos (sub_pos.mpr hR_le) (hR_pos.trans hx)
        linarith [show f 0 - ‖g 0‖ * ‖x‖ + μ / 2 * ‖x‖ ^ 2 =
          f 0 + (μ / 2 * ‖x‖ - ‖g 0‖) * ‖x‖ by ring]
      exact hxStar_le_zero.trans hquad.le
  refine ⟨xStar, hxStar_min, fun y hy_min ↦ ?_⟩
  have h1 := hf_sc.half_mul_norm_sub_sq_le_of_isMin hxStar_min y
  have h2 : f y ≤ f xStar := hy_min (Set.mem_univ xStar)
  have hsq0 : ‖y - xStar‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y - xStar‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

end MinimizerExistence

end Papers.arxiv_2407_13564
