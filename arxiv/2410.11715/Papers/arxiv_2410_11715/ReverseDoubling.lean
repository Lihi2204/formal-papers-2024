module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11715.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Ball Volume Comparison, Eigenvalue Lower Bounds, and Reverse Volume Doubling

This module formalizes the first half of Section 7 of Christian Rose's characterization of
Gaussian upper heat kernel bounds and relative Faber-Krahn inequalities on weighted graphs
(`arXiv:2410.11715v1`), under standard Lean axioms.

From large-scale volume doubling along intrinsic geodesic paths we establish uniform volume
comparison between balls of equal radius centered inside a common ball, deduce an a priori lower
bound on first Dirichlet eigenvalues from on-diagonal heat kernel bounds and volume doubling
(together with a three-vertex path counterexample refuting the un-repaired statement when the
jump-size and quarter-radius scale conditions are omitted), and prove large-scale reverse volume
doubling with explicit exponent $\eta = 2^{-21 n} \alpha^{-10} \Phi^{-10}$ for all $n > 0$.

## Main declarations

- **Geodesic ball volume comparison**:
  `Papers.arxiv_2410_11715.subsetMeasure_ball_le_six_hops`,
  `Papers.arxiv_2410_11715.subsetMeasure_ball_le_of_volumeDoubling`.
- **A priori Dirichlet eigenvalue lower bound and counterexample**:
  `Papers.arxiv_2410_11715.dirichletEigenvalue_ge_of_onDiagonal_volumeDoubling`,
  `Papers.arxiv_2410_11715.dirichletEigenvalue_ge_sSup_log_of_onDiagonal_volumeDoubling`,
  `Papers.arxiv_2410_11715.exists_counterexample_lem_FKapriori_unrepaired_fin3`.
- **Large-scale reverse volume doubling**:
  `Papers.arxiv_2410_11715.reverse_volumeDoubling`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.11715v1`), Section 7
(`main.tex:2258–2402`):
- Proposition 7.1 (`\label{lem:ballcomparison}`, `main.tex:2278–2287`).
- Lemma 7.2 (`\label{lem:FKapriori}`, `main.tex:2291–2317`).
- Lemma 7.3 (`\label{lem:reversedoubling}`, `main.tex:2324–2401`).

## Formalization Notes

In `main.tex:2291–2308`, the statement assumes only
$0 \le \hat r \le r$, $O(\hat r, r, \alpha \Psi)$, and $V(\hat r, r, \alpha \Phi, n)$ in $B_o(r)$,
while its proof invokes Proposition 7.1 on $B_o(r)$, which requires
$8 S \le r$ and $V(r / 4, r, \alpha \Phi, n)$ in $B_o(r)$ (guaranteed when $4 \hat r \le r$).
Every downstream call site in Section 7 satisfies $32 S \le 8 \hat r \le r$. Without $8 S \le r$
and $4 \hat r \le r$, the conclusion fails on a three-vertex weighted path (`Fin 3`), witnessed in
`exists_counterexample_lem_FKapriori_unrepaired_fin3`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2410_11715

open WeightedGraph

/-! ### Geodesic Walk Stepping and Ball Volume Comparison -/

section BallComparison

variable {X : Type*}

/-- Along any walk whose edges have $\rho$-length at most $S \ge 0$, any threshold $c$ between the
distances $\rho(o, u) \le c$ and $c \le \rho(o, z)$ is realized within $[c, c + S]$ at some vertex
on the walk. -/
private lemma exists_mem_support_dist_window {G : SimpleGraph X} {ρ : X → X → ℝ}
    (hρ : IsPseudometric ρ) {S : ℝ} (hS : 0 ≤ S)
    (hadj_le : ∀ ⦃a b : X⦄, G.Adj a b → ρ a b ≤ S) {o u z : X} (p : G.Walk u z) {c : ℝ}
    (hu : ρ o u ≤ c) (hz : c ≤ ρ o z) :
    ∃ w ∈ p.support, c ≤ ρ o w ∧ ρ o w ≤ c + S := by
  induction p with
  | nil =>
    exact ⟨_, SimpleGraph.Walk.start_mem_support _, hz, hu.trans (by linarith)⟩
  | @cons u v z hadj q ih =>
    by_cases hv : c ≤ ρ o v
    · refine ⟨v, ?_, hv, by linarith [hρ.triangle o u v, hadj_le hadj]⟩
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem u q.start_mem_support
    · obtain ⟨w, hw, hcw, hwS⟩ := ih (le_of_not_ge hv) hz
      exact ⟨w, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem u hw, hcw, hwS⟩

/-- Stepping from $z$ toward $o$ along a shortest walk by at most $\delta > 0$: there exists $w$
with $\rho(w, z) \le \delta$ and $\rho(o, w) \le \max(0, \rho(o, z) - (\delta - S))$ as well as
$\rho(o, w) \le \rho(o, z)$. -/
private lemma exists_hop_toward_center {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o z : X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : X, ρ w z ≤ δ ∧ ρ o w ≤ max 0 (ρ o z - (δ - jumpSize b ρ)) ∧ ρ o w ≤ ρ o z := by
  by_cases hle : ρ o z ≤ δ
  · refine ⟨o, hle, ?_, ?_⟩
    · rw [hG.isPseudometric.self o]; exact le_max_left _ _
    · rw [hG.isPseudometric.self o]; exact hG.isPseudometric.nonneg o z
  · push Not at hle
    obtain ⟨p, -, hgeo, hadj⟩ := exists_geodesic_walk hG o z
    have hS : 0 ≤ jumpSize b ρ := jumpSize_nonneg b ρ
    obtain ⟨w, hw, hlow, hhigh⟩ := exists_mem_support_dist_window hG.isPseudometric hS hadj p
      (c := ρ o z - δ) (by rw [hG.isPseudometric.self o]; linarith) (by linarith)
    have hadd : ρ o z = ρ o w + ρ w z := hgeo w hw
    have hwz_nonneg : 0 ≤ ρ w z := hG.isPseudometric.nonneg w z
    exact ⟨w, by linarith,
      (by linarith : ρ o w ≤ ρ o z - (δ - jumpSize b ρ)).trans (le_max_right _ _), by linarith⟩

/-- One-hop ball measure comparison: if $u \in B_o(r)$ and $\rho(u, v) \le s / 2$ for some scale
$s > 0$ satisfying $r_{\mathrm{min}} \le s / 2$ and $s \le r_{\mathrm{max}}$, then volume doubling
in $B_o(r)$ bounds $m(B_u(s))$ by $2^n \alpha \Phi \, m(B_v(s))$. -/
private lemma subsetMeasure_ball_le_one_hop {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) {o : X} {r r_min r_max s n α Φ : ℝ}
    (hs : 0 < s) (hr_min : r_min ≤ s / 2) (hr_max : s ≤ r_max)
    (hVD : VolumeDoubling m ρ r_min r_max (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n) (intrinsicBall ρ o r))
    {u v : X} (hu : u ∈ intrinsicBall ρ o r) (huv : ρ u v ≤ s / 2) :
    subsetMeasure m (intrinsicBall ρ u s) ≤
      ((2 : ℝ) ^ n * α * Φ) * subsetMeasure m (intrinsicBall ρ v s) := by
  have hsub : intrinsicBall ρ u (s / 2) ⊆ intrinsicBall ρ v s :=
    intrinsicBall_subset_of_le hG.isPseudometric (by linarith)
  have hmono : subsetMeasure m (intrinsicBall ρ u (s / 2)) ≤
      subsetMeasure m (intrinsicBall ρ v s) :=
    subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs v s) hsub
  have hpos : 0 < subsetMeasure m (intrinsicBall ρ u (s / 2)) :=
    subsetMeasure_intrinsicBall_pos hG u (by linarith)
  have hd := hVD u hu (s / 2) s hr_min (by linarith) hr_max
  have hdiv : s / (s / 2) = 2 := by field_simp [hs.ne']
  rw [hdiv, div_le_iff₀ hpos] at hd
  have hfac_nonneg : 0 ≤ (2 : ℝ) ^ n * α * Φ := by
    have hvd_nonneg : 0 ≤ α * Φ * (2 : ℝ) ^ n :=
      nonneg_of_mul_nonneg_left
        ((subsetMeasure_intrinsicBall_pos hG u hs.le).le.trans hd) hpos
    linarith [show (2 : ℝ) ^ n * α * Φ = α * Φ * (2 : ℝ) ^ n by ring]
  calc subsetMeasure m (intrinsicBall ρ u s)
      ≤ ((2 : ℝ) ^ n * α * Φ) * subsetMeasure m (intrinsicBall ρ u (s / 2)) := by linarith
    _ ≤ ((2 : ℝ) ^ n * α * Φ) * subsetMeasure m (intrinsicBall ρ v s) :=
        mul_le_mul_of_nonneg_left hmono hfac_nonneg

/-- Six-hop geodesic volume comparison across a common intrinsic ball $B_o(r)$: under $8 S \le r$
and $V(r / 4, r, \alpha \Phi, n)$ in $B_o(r)$, any $x, y \in B_o(r)$ satisfy
$m(B_x(r)) \le 2^{6 n} \alpha^6 \Phi^6 \, m(B_y(r))$. -/
theorem subsetMeasure_ball_le_six_hops {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {r n α Φ : ℝ}
    (hS : 8 * jumpSize b ρ ≤ r) (hn : 0 < n) (hα : 1 ≤ α) (hΦ : 1 ≤ Φ)
    (hVD : VolumeDoubling m ρ (r / 4) r (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n) (intrinsicBall ρ o r))
    {x y : X} (hx : x ∈ intrinsicBall ρ o r) (hy : y ∈ intrinsicBall ρ o r) :
    subsetMeasure m (intrinsicBall ρ x r) ≤
      (2 : ℝ) ^ (6 * n) * α ^ 6 * Φ ^ 6 * subsetMeasure m (intrinsicBall ρ y r) := by
  have hr_nonneg : 0 ≤ r := by linarith [jumpSize_nonneg b ρ]
  rcases eq_or_lt_of_le hr_nonneg with rfl | hr_pos
  · have hxo : x = o :=
      ((ρ_eq_zero_iff hG).mp (le_antisymm hx (hG.isPseudometric.nonneg o x))).symm
    have hyo : y = o :=
      ((ρ_eq_zero_iff hG).mp (le_antisymm hy (hG.isPseudometric.nonneg o y))).symm
    subst hxo; subst hyo
    have h1 : 1 ≤ (2 : ℝ) ^ (6 * n) * α ^ 6 * Φ ^ 6 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by linarith))
          (one_le_pow₀ hα))
        (one_le_pow₀ hΦ)
    exact le_mul_of_one_le_left (subsetMeasure_nonneg hG.hm.nonneg _) h1
  · let C : ℝ := (2 : ℝ) ^ n * α * Φ
    have hC_pos : 0 < C := mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos n)
      (lt_of_lt_of_le zero_lt_one hα)) (lt_of_lt_of_le zero_lt_one hΦ)
    have h3hops : ∀ z ∈ intrinsicBall ρ o r,
        subsetMeasure m (intrinsicBall ρ z r) ≤ C ^ 3 * subsetMeasure m (intrinsicBall ρ o r) ∧
        subsetMeasure m (intrinsicBall ρ o r) ≤ C ^ 3 * subsetMeasure m (intrinsicBall ρ z r) := by
      intro z hz
      obtain ⟨w₂, hw₂z, how₂_step, how₂_le⟩ := exists_hop_toward_center hG o z (half_pos hr_pos)
      have how₂ : ρ o w₂ ≤ 5 * r / 8 :=
        how₂_step.trans (max_le (by linarith) (by linarith [mem_intrinsicBall.mp hz]))
      obtain ⟨w₁, hw₁₂, how₁_step, _⟩ := exists_hop_toward_center hG o w₂ (half_pos hr_pos)
      have how₁ : ρ o w₁ ≤ r / 2 :=
        how₁_step.trans (max_le (by linarith) (by linarith))
      have hw₂_mem : w₂ ∈ intrinsicBall ρ o r := by rw [mem_intrinsicBall]; linarith
      have hw₁_mem : w₁ ∈ intrinsicBall ρ o r := by rw [mem_intrinsicBall]; linarith
      have ho_mem : o ∈ intrinsicBall ρ o r := self_mem_intrinsicBall hG.isPseudometric o hr_pos.le
      have hzw₂ := subsetMeasure_ball_le_one_hop hG hr_pos (by linarith) le_rfl hVD hz
        (by rwa [hG.isPseudometric.symm z w₂])
      have hw₂w₁ := subsetMeasure_ball_le_one_hop hG hr_pos (by linarith) le_rfl hVD hw₂_mem
        (by rwa [hG.isPseudometric.symm w₂ w₁])
      have hw₁o := subsetMeasure_ball_le_one_hop hG hr_pos (by linarith) le_rfl hVD hw₁_mem
        (by rwa [hG.isPseudometric.symm w₁ o])
      have how₁_m := subsetMeasure_ball_le_one_hop hG hr_pos (by linarith) le_rfl hVD ho_mem how₁
      have hw₁w₂_m := subsetMeasure_ball_le_one_hop hG hr_pos (by linarith) le_rfl hVD hw₁_mem hw₁₂
      have hw₂z_m := subsetMeasure_ball_le_one_hop hG hr_pos (by linarith) le_rfl hVD hw₂_mem hw₂z
      refine ⟨?_, ?_⟩
      · calc subsetMeasure m (intrinsicBall ρ z r)
            ≤ C * subsetMeasure m (intrinsicBall ρ w₂ r) := hzw₂
          _ ≤ C * (C * subsetMeasure m (intrinsicBall ρ w₁ r)) :=
              mul_le_mul_of_nonneg_left hw₂w₁ hC_pos.le
          _ ≤ C * (C * (C * subsetMeasure m (intrinsicBall ρ o r))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw₁o hC_pos.le) hC_pos.le
          _ = C ^ 3 * subsetMeasure m (intrinsicBall ρ o r) := by ring
      · calc subsetMeasure m (intrinsicBall ρ o r)
            ≤ C * subsetMeasure m (intrinsicBall ρ w₁ r) := how₁_m
          _ ≤ C * (C * subsetMeasure m (intrinsicBall ρ w₂ r)) :=
              mul_le_mul_of_nonneg_left hw₁w₂_m hC_pos.le
          _ ≤ C * (C * (C * subsetMeasure m (intrinsicBall ρ z r))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw₂z_m hC_pos.le) hC_pos.le
          _ = C ^ 3 * subsetMeasure m (intrinsicBall ρ z r) := by ring
    have hpow : C ^ 6 = (2 : ℝ) ^ (6 * n) * α ^ 6 * Φ ^ 6 := by
      dsimp only [C]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ n) 6, ← Real.rpow_mul two_pos.le]
      push_cast; ring_nf
    calc subsetMeasure m (intrinsicBall ρ x r)
        ≤ C ^ 3 * subsetMeasure m (intrinsicBall ρ o r) := (h3hops x hx).1
      _ ≤ C ^ 3 * (C ^ 3 * subsetMeasure m (intrinsicBall ρ y r)) :=
          mul_le_mul_of_nonneg_left (h3hops y hy).2 (pow_nonneg hC_pos.le 3)
      _ = C ^ 6 * subsetMeasure m (intrinsicBall ρ y r) := by ring
      _ = (2 : ℝ) ^ (6 * n) * α ^ 6 * Φ ^ 6 * subsetMeasure m (intrinsicBall ρ y r) := by
          rw [hpow]

/-- Volume comparison for balls of radius $r$ centered inside $B_o(r)$: under $8 S \le r$,
$n > 0$, $\alpha, \Phi \ge 1$, and $V(r / 4, r, \alpha \Phi, n)$ in $B_o(r)$, every pair
$x, y \in B_o(r)$ satisfies $m(B_x(r)) \le 2^{18 n} \alpha^9 \Phi^9 \, m(B_y(r))$. -/
theorem subsetMeasure_ball_le_of_volumeDoubling {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {r n α Φ : ℝ}
    (hS : 8 * jumpSize b ρ ≤ r) (hn : 0 < n) (hα : 1 ≤ α) (hΦ : 1 ≤ Φ)
    (hVD : VolumeDoubling m ρ (r / 4) r (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n) (intrinsicBall ρ o r))
    {x y : X} (hx : x ∈ intrinsicBall ρ o r) (hy : y ∈ intrinsicBall ρ o r) :
    subsetMeasure m (intrinsicBall ρ x r) ≤
      (2 : ℝ) ^ (18 * n) * α ^ 9 * Φ ^ 9 * subsetMeasure m (intrinsicBall ρ y r) := by
  refine (subsetMeasure_ball_le_six_hops hG o hS hn hα hΦ hVD hx hy).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (subsetMeasure_nonneg hG.hm.nonneg _)
  have h2 : (2 : ℝ) ^ (6 * n) ≤ (2 : ℝ) ^ (18 * n) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have ha : α ^ 6 ≤ α ^ 9 := pow_le_pow_right₀ hα (by omega)
  have hp : Φ ^ 6 ≤ Φ ^ 9 := pow_le_pow_right₀ hΦ (by omega)
  have ha0 : 0 ≤ α ^ 6 := pow_nonneg (zero_le_one.trans hα) 6
  have hp0 : 0 ≤ Φ ^ 6 := pow_nonneg (zero_le_one.trans hΦ) 6
  have h20 : 0 ≤ (2 : ℝ) ^ (6 * n) := (Real.rpow_pos_of_pos two_pos _).le
  exact mul_le_mul (mul_le_mul h2 ha ha0 (h20.trans h2)) hp hp0
    (mul_nonneg (h20.trans h2) (ha0.trans ha))

end BallComparison

/-! ### A Priori Dirichlet Eigenvalue Lower Bound and Three-Vertex Counterexample -/

section EigenvalueLowerBound

variable {X : Type*}

/-- Pointwise a priori lower bound on the first Dirichlet eigenvalue $\lambda(U)$ of a nonempty
subset $U \subseteq B_o(r)$ from $O(\hat r, r, \alpha \Psi)$ and $V(\hat r, r, \alpha \Phi, n)$
in $B_o(r)$ when $0 \le \hat r$, $4 \hat r \le r$, and $8 S \le r$. -/
theorem dirichletEigenvalue_ge_of_onDiagonal_volumeDoubling {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {r_hat r n α Φ Ψ : ℝ}
    (hr_hat0 : 0 ≤ r_hat) (hr_hat : 4 * r_hat ≤ r) (hS : 8 * jumpSize b ρ ≤ r)
    (hn : 0 < n) (hα : 1 ≤ α) (hΦ : 1 ≤ Φ) (hΨ : 1 ≤ Ψ)
    (hOD : OnDiagonalBound b m ρ r_hat r (fun _ _ ↦ α * Ψ) (intrinsicBall ρ o r))
    (hVD : VolumeDoubling m ρ r_hat r (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n) (intrinsicBall ρ o r))
    {U : Set X} (hU : U.Nonempty) (hUsub : U ⊆ intrinsicBall ρ o r)
    {t : ℝ} (htIcc : t ∈ Set.Icc (r_hat ^ 2) (r ^ 2)) :
    (1 / t) * Real.log
      ((1 / ((2 : ℝ) ^ (18 * n) * α ^ 11 * Φ ^ 10 * Ψ)) *
        (subsetMeasure m (intrinsicBall ρ o r) / subsetMeasure m U) *
        (Real.sqrt t / r) ^ n) ≤
      dirichletEigenvalue b m U := by
  have ht_nonneg : 0 ≤ t := (sq_nonneg r_hat).trans htIcc.1
  rcases eq_or_lt_of_le ht_nonneg with rfl | ht_pos
  · simp only [div_zero, zero_mul]
    exact dirichletEigenvalue_nonneg hG.hb hG.hm U
  · have hr_pos : 0 < r := by
      have hr0 : 0 ≤ r := by linarith
      nlinarith [htIcc.2]
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hst_ge : r_hat ≤ Real.sqrt t :=
      (Real.sqrt_sq hr_hat0).symm.trans_le (Real.sqrt_le_sqrt htIcc.1)
    have hst_le : Real.sqrt t ≤ r :=
      (Real.sqrt_le_sqrt htIcc.2).trans_eq (Real.sqrt_sq hr_pos.le)
    have hVD_quarter : VolumeDoubling m ρ (r / 4) r (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n)
        (intrinsicBall ρ o r) :=
      fun x hx s R hs hR hRr ↦ hVD x hx s R (by linarith) hR hRr
    have hUfin : U.Finite := (hG.hballs o r).subset hUsub
    let U₀ : Finset X := hUfin.toFinset
    have hU₀_coe : (U₀ : Set X) = U := hUfin.coe_toFinset
    have hU₀_ne : U₀.Nonempty := Finset.coe_nonempty.mp (hU₀_coe.symm ▸ hU)
    have hmU_pos : 0 < subsetMeasure m U := subsetMeasure_pos_of_nonempty_finite hG.hm hU hUfin
    have hmBr_pos : 0 < subsetMeasure m (intrinsicBall ρ o r) :=
      subsetMeasure_intrinsicBall_pos hG o hr_pos.le
    have ho_mem : o ∈ intrinsicBall ρ o r := self_mem_intrinsicBall hG.isPseudometric o hr_pos.le
    have hptwise : ∀ x ∈ U₀,
        m x * dirichletHeatKernel b m U₀ t x x ≤
          m x * (((2 : ℝ) ^ (18 * n) * α ^ 11 * Φ ^ 10 * Ψ /
            subsetMeasure m (intrinsicBall ρ o r)) * (r / Real.sqrt t) ^ n) := by
      intro x hx₀
      have hxU : x ∈ U := hU₀_coe ▸ Finset.mem_coe.mpr hx₀
      have hxB : x ∈ intrinsicBall ρ o r := hUsub hxU
      have hmBt_pos : 0 < subsetMeasure m (intrinsicBall ρ x (Real.sqrt t)) :=
        subsetMeasure_intrinsicBall_pos hG x hst_pos.le
      have hcmp := subsetMeasure_ball_le_of_volumeDoubling hG o hS hn hα hΦ hVD_quarter ho_mem hxB
      have hdbl := (div_le_iff₀ hmBt_pos).mp (hVD x hxB (Real.sqrt t) r hst_ge hst_le le_rfl)
      have hvol : subsetMeasure m (intrinsicBall ρ o r) ≤
          (2 : ℝ) ^ (18 * n) * α ^ 10 * Φ ^ 10 * (r / Real.sqrt t) ^ n *
            subsetMeasure m (intrinsicBall ρ x (Real.sqrt t)) := by
        have hfac0 : 0 ≤ (2 : ℝ) ^ (18 * n) * α ^ 9 * Φ ^ 9 :=
          mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
            (pow_nonneg (zero_le_one.trans hα) 9)) (pow_nonneg (zero_le_one.trans hΦ) 9)
        calc subsetMeasure m (intrinsicBall ρ o r)
            ≤ (2 : ℝ) ^ (18 * n) * α ^ 9 * Φ ^ 9 * subsetMeasure m (intrinsicBall ρ x r) := hcmp
          _ ≤ (2 : ℝ) ^ (18 * n) * α ^ 9 * Φ ^ 9 *
              (α * Φ * (r / Real.sqrt t) ^ n *
                subsetMeasure m (intrinsicBall ρ x (Real.sqrt t))) :=
              mul_le_mul_of_nonneg_left hdbl hfac0
          _ = (2 : ℝ) ^ (18 * n) * α ^ 10 * Φ ^ 10 * (r / Real.sqrt t) ^ n *
              subsetMeasure m (intrinsicBall ρ x (Real.sqrt t)) := by ring
      have hinv : 1 / subsetMeasure m (intrinsicBall ρ x (Real.sqrt t)) ≤
          ((2 : ℝ) ^ (18 * n) * α ^ 10 * Φ ^ 10 / subsetMeasure m (intrinsicBall ρ o r)) *
            (r / Real.sqrt t) ^ n := by
        rw [div_le_iff₀ hmBt_pos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmBr_pos]
        linarith
      have hp_le : dirichletHeatKernel b m U₀ t x x ≤
          (α * Ψ) * (1 / subsetMeasure m (intrinsicBall ρ x (Real.sqrt t))) := by
        rw [mul_one_div]
        exact (dirichletHeatKernel_le_minimalHeatKernel hG.hb hG.hm U₀ ht_pos.le x x).trans
          (hOD x hxB t ht_pos htIcc)
      refine mul_le_mul_of_nonneg_left ?_ (hG.hm.nonneg x)
      calc dirichletHeatKernel b m U₀ t x x
          ≤ (α * Ψ) * (1 / subsetMeasure m (intrinsicBall ρ x (Real.sqrt t))) := hp_le
        _ ≤ (α * Ψ) * (((2 : ℝ) ^ (18 * n) * α ^ 10 * Φ ^ 10 /
              subsetMeasure m (intrinsicBall ρ o r)) * (r / Real.sqrt t) ^ n) :=
            mul_le_mul_of_nonneg_left hinv (mul_nonneg (zero_le_one.trans hα)
              (zero_le_one.trans hΨ))
        _ = ((2 : ℝ) ^ (18 * n) * α ^ 11 * Φ ^ 10 * Ψ /
              subsetMeasure m (intrinsicBall ρ o r)) * (r / Real.sqrt t) ^ n := by ring
    have htrace := exp_neg_dirichletEigenvalue_le_trace hG.hb hG.hm hU₀_ne t
    rw [hU₀_coe] at htrace
    have hsum_m : ∑ x ∈ U₀, m x = subsetMeasure m U := by
      rw [← hU₀_coe, subsetMeasure_coe_finset]
    let K : ℝ := (2 : ℝ) ^ (18 * n) * α ^ 11 * Φ ^ 10 * Ψ
    have hK_pos : 0 < K := mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
      (pow_pos (lt_of_lt_of_le zero_lt_one hα) 11))
      (pow_pos (lt_of_lt_of_le zero_lt_one hΦ) 10)) (lt_of_lt_of_le zero_lt_one hΨ)
    have hexp_le : Real.exp (-(dirichletEigenvalue b m U * t)) ≤
        K * (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o r)) *
          (r / Real.sqrt t) ^ n := by
      calc Real.exp (-(dirichletEigenvalue b m U * t))
          ≤ ∑ x ∈ U₀, m x * dirichletHeatKernel b m U₀ t x x := htrace
        _ ≤ ∑ x ∈ U₀, m x * ((K / subsetMeasure m (intrinsicBall ρ o r)) *
              (r / Real.sqrt t) ^ n) := Finset.sum_le_sum hptwise
        _ = (∑ x ∈ U₀, m x) * ((K / subsetMeasure m (intrinsicBall ρ o r)) *
              (r / Real.sqrt t) ^ n) := (Finset.sum_mul _ _ _).symm
        _ = K * (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o r)) *
              (r / Real.sqrt t) ^ n := by rw [hsum_m]; ring
    let Q : ℝ := (1 / K) * (subsetMeasure m (intrinsicBall ρ o r) / subsetMeasure m U) *
      (Real.sqrt t / r) ^ n
    have hQ_pos : 0 < Q := mul_pos (mul_pos (one_div_pos.mpr hK_pos) (div_pos hmBr_pos hmU_pos))
      (Real.rpow_pos_of_pos (div_pos hst_pos hr_pos) n)
    have hrpow_mul : (Real.sqrt t / r) ^ n * (r / Real.sqrt t) ^ n = 1 := by
      have hmul1 : (Real.sqrt t / r) * (r / Real.sqrt t) = 1 := by
        field_simp [hst_pos.ne', hr_pos.ne']
      rw [← Real.mul_rpow (div_nonneg hst_pos.le hr_pos.le) (div_nonneg hr_pos.le hst_pos.le),
        hmul1, Real.one_rpow]
    have hQ_mul : Q * (K * (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o r)) *
        (r / Real.sqrt t) ^ n) = 1 := by
      dsimp only [Q]
      have hsub1 : (subsetMeasure m (intrinsicBall ρ o r) / subsetMeasure m U) *
          (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o r)) = 1 := by
        field_simp [hmU_pos.ne', hmBr_pos.ne']
      calc (1 / K) * (subsetMeasure m (intrinsicBall ρ o r) / subsetMeasure m U) *
            (Real.sqrt t / r) ^ n *
            (K * (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o r)) *
              (r / Real.sqrt t) ^ n)
          = ((1 / K) * K) *
              ((subsetMeasure m (intrinsicBall ρ o r) / subsetMeasure m U) *
                (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o r))) *
              ((Real.sqrt t / r) ^ n * (r / Real.sqrt t) ^ n) := by ring
        _ = 1 := by rw [one_div_mul_cancel hK_pos.ne', hsub1, hrpow_mul, mul_one, mul_one]
    have hQ_le_exp : Q ≤ Real.exp (dirichletEigenvalue b m U * t) := by
      have hmul : Q * Real.exp (-(dirichletEigenvalue b m U * t)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hexp_le hQ_pos.le).trans_eq hQ_mul
      calc Q
          = Q * (Real.exp (-(dirichletEigenvalue b m U * t)) *
              Real.exp (dirichletEigenvalue b m U * t)) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = (Q * Real.exp (-(dirichletEigenvalue b m U * t))) *
              Real.exp (dirichletEigenvalue b m U * t) := by ring
        _ ≤ 1 * Real.exp (dirichletEigenvalue b m U * t) :=
              mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = Real.exp (dirichletEigenvalue b m U * t) := one_mul _
    have hlog := Real.log_le_log hQ_pos hQ_le_exp
    rw [Real.log_exp] at hlog
    rw [one_div_mul_eq_div, div_le_iff₀ ht_pos]
    dsimp only [Q, K] at hlog
    linarith

/-- Supremum form of the a priori Dirichlet eigenvalue lower bound over $t \in [\hat r^2, r^2]$
under $0 \le \hat r$, $4 \hat r \le r$, $8 S \le r$, $O(\hat r, r, \alpha \Psi)$, and
$V(\hat r, r, \alpha \Phi, n)$ in $B_o(r)$. -/
theorem dirichletEigenvalue_ge_sSup_log_of_onDiagonal_volumeDoubling {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {r_hat r n α Φ Ψ : ℝ}
    (hr_hat0 : 0 ≤ r_hat) (hr_hat : 4 * r_hat ≤ r) (hS : 8 * jumpSize b ρ ≤ r)
    (hn : 0 < n) (hα : 1 ≤ α) (hΦ : 1 ≤ Φ) (hΨ : 1 ≤ Ψ)
    (hOD : OnDiagonalBound b m ρ r_hat r (fun _ _ ↦ α * Ψ) (intrinsicBall ρ o r))
    (hVD : VolumeDoubling m ρ r_hat r (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n) (intrinsicBall ρ o r))
    {U : Set X} (hU : U.Nonempty) (hUsub : U ⊆ intrinsicBall ρ o r) :
    sSup ((fun t ↦ (1 / t) * Real.log
      ((1 / ((2 : ℝ) ^ (18 * n) * α ^ 11 * Φ ^ 10 * Ψ)) *
        (subsetMeasure m (intrinsicBall ρ o r) / subsetMeasure m U) *
        (Real.sqrt t / r) ^ n)) '' Set.Icc (r_hat ^ 2) (r ^ 2)) ≤
      dirichletEigenvalue b m U := by
  have hr_le : r_hat ≤ r := by linarith
  have hne : (Set.Icc (r_hat ^ 2) (r ^ 2)).Nonempty :=
    Set.nonempty_Icc.mpr (pow_le_pow_left₀ hr_hat0 hr_le 2)
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact dirichletEigenvalue_ge_of_onDiagonal_volumeDoubling hG o hr_hat0 hr_hat hS hn hα hΦ hΨ
    hOD hVD hU hUsub ht

/-! #### Three-Vertex Path Counterexample to the Un-Repaired Eigenvalue Bound -/

private def fin3M : ℝ := (2 : ℝ) ^ 25

private noncomputable def fin3Weight (x y : Fin 3) : ℝ :=
  if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then fin3M / 2
  else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then 1 / 2
  else 0

private def fin3Measure (x : Fin 3) : ℝ :=
  if x = 0 then fin3M else 1

private noncomputable def fin3EdgeLen (x y : Fin 3) : ℝ :=
  if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 / fin3M else 1

private noncomputable def fin3ExplicitDist (x y : Fin 3) : ℝ :=
  if x = y then 0
  else if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 / fin3M
  else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then 1
  else 1 + 1 / fin3M

private lemma fin3M_pos : 0 < fin3M := by unfold fin3M; positivity

private lemma isGraphWeight_fin3Weight : IsGraphWeight fin3Weight := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ hasSum_fintype _ |>.summable⟩
  · fin_cases x <;> fin_cases y <;> simp [fin3Weight, fin3M] <;> norm_num
  · fin_cases x <;> fin_cases y <;> simp [fin3Weight]
  · fin_cases x <;> simp [fin3Weight]

private lemma connected_fin3 :
    (supportGraph fin3Weight isGraphWeight_fin3Weight).Connected := by
  have hadj01 : (supportGraph fin3Weight isGraphWeight_fin3Weight).Adj 0 1 := by
    rw [supportGraph_adj]; simp [fin3Weight, fin3M]
  have hadj12 : (supportGraph fin3Weight isGraphWeight_fin3Weight).Adj 1 2 := by
    rw [supportGraph_adj]; simp [fin3Weight]
  refine ⟨fun x y ↦ ?_⟩
  fin_cases x <;> fin_cases y
  · exact ⟨SimpleGraph.Walk.nil⟩
  · exact ⟨hadj01.toWalk⟩
  · exact ⟨SimpleGraph.Walk.cons hadj01 hadj12.toWalk⟩
  · exact ⟨hadj01.symm.toWalk⟩
  · exact ⟨SimpleGraph.Walk.nil⟩
  · exact ⟨hadj12.toWalk⟩
  · exact ⟨(SimpleGraph.Walk.cons hadj01 hadj12.toWalk).reverse⟩
  · exact ⟨hadj12.symm.toWalk⟩
  · exact ⟨SimpleGraph.Walk.nil⟩

private lemma weightedDist_fin3_eq :
    (supportGraph fin3Weight isGraphWeight_fin3Weight).weightedDist fin3EdgeLen =
      fin3ExplicitDist := by
  let G := supportGraph fin3Weight isGraphWeight_fin3Weight
  have hadj01 : G.Adj 0 1 := by rw [supportGraph_adj]; simp [fin3Weight, fin3M]
  have hadj12 : G.Adj 1 2 := by rw [supportGraph_adj]; simp [fin3Weight]
  have hw_nonneg : ∀ u v, G.Adj u v → 0 ≤ fin3EdgeLen u v := by
    intro u v _; fin_cases u <;> fin_cases v <;> simp [fin3EdgeLen, fin3M]
  have hlow : ∀ {u v : Fin 3} (p : G.Walk u v), fin3ExplicitDist u v ≤ p.weight fin3EdgeLen := by
    intro u v p
    induction p with
    | nil => fin_cases u <;> simp [fin3ExplicitDist]
    | @cons a b c hadj q ih =>
      rw [SimpleGraph.Walk.weight_cons]
      have hab : G.Adj a b := hadj
      rw [supportGraph_adj] at hab
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [fin3Weight, fin3EdgeLen, fin3ExplicitDist, fin3M] at hab ih ⊢ <;> linarith
  ext x y
  refine le_antisymm ?_ ?_
  · fin_cases x <;> fin_cases y
    · rw [G.weightedDist_self hw_nonneg]; simp [fin3ExplicitDist]
    · simpa [fin3EdgeLen, fin3ExplicitDist] using G.weightedDist_adj_le hw_nonneg hadj01
    · refine (G.weightedDist_le_weight hw_nonneg (SimpleGraph.Walk.cons hadj01 hadj12.toWalk)).trans
        ?_
      simp [fin3EdgeLen, fin3ExplicitDist]; linarith
    · simpa [fin3EdgeLen, fin3ExplicitDist] using G.weightedDist_adj_le hw_nonneg hadj01.symm
    · rw [G.weightedDist_self hw_nonneg]; simp [fin3ExplicitDist]
    · simpa [fin3EdgeLen, fin3ExplicitDist] using G.weightedDist_adj_le hw_nonneg hadj12
    · refine (G.weightedDist_le_weight hw_nonneg
        (SimpleGraph.Walk.cons hadj12.symm hadj01.symm.toWalk)).trans ?_
      simp [fin3EdgeLen, fin3ExplicitDist, add_comm]
    · simpa [fin3EdgeLen, fin3ExplicitDist] using G.weightedDist_adj_le hw_nonneg hadj12.symm
    · rw [G.weightedDist_self hw_nonneg]; simp [fin3ExplicitDist]
  · obtain ⟨p⟩ := connected_fin3 x y
    rw [SimpleGraph.weightedDist_def]
    exact le_csInf ⟨p.weight fin3EdgeLen, p, rfl⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ hlow q

/-- Genuine three-vertex weighted path counterexample refuting the un-repaired a priori Dirichlet
eigenvalue bound when the scale conditions $4 \hat r \le r$ and $8 S \le r$ are omitted: all
hypotheses $0 \le \hat r \le r$, $O(\hat r, r, \alpha \Psi)$, and $V(\hat r, r, \alpha \Phi, n)$
hold in $B_o(r)$ on an `IsIntrinsicPathMetric` graph, yet $\lambda(U)$ is strictly smaller than the
claimed supremum. -/
theorem exists_counterexample_lem_FKapriori_unrepaired_fin3 :
    ∃ (b : Fin 3 → Fin 3 → ℝ) (m : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ)
      (o : Fin 3) (r_hat r n α Φ Ψ : ℝ) (U : Set (Fin 3)),
      IsIntrinsicPathMetric b m ρ ∧
      0 ≤ r_hat ∧ r_hat ≤ r ∧ 0 < n ∧ 1 ≤ α ∧ 1 ≤ Φ ∧ 1 ≤ Ψ ∧
      OnDiagonalBound b m ρ r_hat r (fun _ _ ↦ α * Ψ) (intrinsicBall ρ o r) ∧
      VolumeDoubling m ρ r_hat r (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n) (intrinsicBall ρ o r) ∧
      U.Nonempty ∧ U ⊆ intrinsicBall ρ o r ∧
      dirichletEigenvalue b m U <
        sSup ((fun t ↦ (1 / t) * Real.log
          ((1 / ((2 : ℝ) ^ (18 * n) * α ^ 11 * Φ ^ 10 * Ψ)) *
            (subsetMeasure m (intrinsicBall ρ o r) / subsetMeasure m U) *
            (Real.sqrt t / r) ^ n)) '' Set.Icc (r_hat ^ 2) (r ^ 2)) := by
  let G := supportGraph fin3Weight isGraphWeight_fin3Weight
  let ρ := G.weightedDist fin3EdgeLen
  have hρ_eq : ρ = fin3ExplicitDist := weightedDist_fin3_eq
  have hfin : IsLocallyFiniteWeight fin3Weight := fun x ↦ Set.toFinite _
  have hm : IsVertexMeasure fin3Measure := fun x ↦ by
    fin_cases x <;> simp [fin3Measure, fin3M]
  have hw : G.IsPosEdgeWeight fin3EdgeLen := by
    refine ⟨fun x y _ ↦ ?_, fun x y ↦ ?_⟩
    · fin_cases x <;> fin_cases y <;> simp [fin3EdgeLen, fin3M]
    · fin_cases x <;> fin_cases y <;> simp [fin3EdgeLen]
  have hintr : IsIntrinsicPseudometric fin3Weight fin3Measure ρ := by
    refine isIntrinsicPseudometric_weightedDist_of_locallyFinite isGraphWeight_fin3Weight hfin
      connected_fin3 hw fun x ↦ ?_
    rw [tsum_fintype, Fin.sum_univ_three]
    fin_cases x <;> simp [fin3Weight, fin3EdgeLen, fin3Measure, fin3M] <;> norm_num
  have hjump : HasFiniteJumpSize fin3Weight ρ := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, y, _, rfl⟩
    rw [hρ_eq]
    fin_cases x <;> fin_cases y <;> simp [fin3ExplicitDist, fin3M] <;> norm_num
  have hG : IsIntrinsicPathMetric fin3Weight fin3Measure ρ :=
    { hb := isGraphWeight_fin3Weight
      hfin := hfin
      hm := hm
      hintr := hintr
      hballs := fun _ _ ↦ Set.toFinite _
      hjump := hjump
      hpath := ⟨connected_fin3, fin3EdgeLen, hw, rfl⟩ }
  have hB0 : intrinsicBall ρ 0 1 = ({0, 1} : Finset (Fin 3)) := by
    ext z; rw [mem_intrinsicBall, hρ_eq]
    fin_cases z <;> simp [fin3ExplicitDist, fin3M]; norm_num
  have hB1 : intrinsicBall ρ 1 1 = (Finset.univ : Finset (Fin 3)) := by
    ext z; rw [mem_intrinsicBall, hρ_eq]
    fin_cases z <;> simp [fin3ExplicitDist, fin3M]; norm_num
  have hB2 : intrinsicBall ρ 2 1 = ({1, 2} : Finset (Fin 3)) := by
    ext z; rw [mem_intrinsicBall, hρ_eq]
    fin_cases z <;> simp [fin3ExplicitDist, fin3M]
  have hmB0 : subsetMeasure fin3Measure (intrinsicBall ρ 0 1) = fin3M + 1 := by
    rw [hB0, subsetMeasure_coe_finset]; simp [fin3Measure]
  have hmB1 : subsetMeasure fin3Measure (intrinsicBall ρ 1 1) = fin3M + 2 := by
    rw [hB1, subsetMeasure_coe_finset, Fin.sum_univ_three]; simp [fin3Measure]; ring
  have hmB2 : subsetMeasure fin3Measure (intrinsicBall ρ 2 1) = 2 := by
    rw [hB2, subsetMeasure_coe_finset]; simp [fin3Measure]; norm_num
  -- Supersolution comparison bounding p_1(1, 1) ≤ 5 / fin3M
  have hp11 : minimalHeatKernel fin3Weight fin3Measure 1 1 1 ≤ 5 / fin3M := by
    rw [minimalHeatKernel_eq_dirichletHeatKernel_univ isGraphWeight_fin3Weight hm zero_le_one]
    let v : ℝ → Fin 3 → ℝ := fun t y ↦
      if y = 1 then 3 / fin3M + Real.exp (-(fin3M / 2) * t)
      else 3 / fin3M - (2 / fin3M) * Real.exp (-(fin3M / 2) * t)
    let v' : ℝ → Fin 3 → ℝ := fun t y ↦
      if y = 1 then -(fin3M / 2) * Real.exp (-(fin3M / 2) * t)
      else Real.exp (-(fin3M / 2) * t)
    let w : ℝ → Fin 3 → ℝ := fun t y ↦
      v t y - dirichletHeatKernel fin3Weight fin3Measure Finset.univ t 1 y
    let g : ℝ → Fin 3 → ℝ := fun t y ↦
      v' t y - (-(fin3Measure y)⁻¹ *
        formalLaplacian fin3Weight
          (dirichletHeatKernel fin3Weight fin3Measure Finset.univ t 1) y)
    have hv_deriv : ∀ t : ℝ, ∀ y : Fin 3, HasDerivAt (fun s ↦ v s y) (v' t y) t := by
      intro t y
      have hexp : HasDerivAt (fun s ↦ Real.exp (-(fin3M / 2) * s))
          (-(fin3M / 2) * Real.exp (-(fin3M / 2) * t)) t :=
        (((hasDerivAt_id t).const_mul (-(fin3M / 2))).exp).congr_deriv (by dsimp only [id_eq]; ring)
      by_cases hy1 : y = 1
      · simp only [v, v', hy1, ↓reduceIte]
        exact hexp.const_add (3 / fin3M)
      · simp only [v, v', hy1, ↓reduceIte]
        exact ((hexp.const_mul (2 / fin3M)).const_sub (3 / fin3M)).congr_deriv
          (by unfold fin3M; ring)
    have hw_cont : ∀ y ∈ (Finset.univ : Finset (Fin 3)),
        ContinuousOn (fun t ↦ w t y) (Set.Icc 0 1) := by
      intro y hy
      have hv_c : Continuous (fun t ↦ v t y) :=
        continuous_iff_continuousAt.mpr fun t ↦ (hv_deriv t y).continuousAt
      have hu_c : Continuous (fun t ↦
          dirichletHeatKernel fin3Weight fin3Measure Finset.univ t 1 y) :=
        continuous_iff_continuousAt.mpr fun t ↦
          (hasDerivAt_dirichletHeatKernel isGraphWeight_fin3Weight hm 1 hy t).continuousAt
      exact (hv_c.sub hu_c).continuousOn
    have hw_init : ∀ y ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w 0 y := by
      intro y _
      fin_cases y
      · have hu0 := dirichletHeatKernel_zero_of_ne fin3Weight fin3Measure Finset.univ
          (by decide : (1 : Fin 3) ≠ 0)
        simp [w, v, hu0, fin3M]; norm_num
      · have hu1 := dirichletHeatKernel_zero_self fin3Weight hm (Finset.mem_univ (1 : Fin 3))
        simp [w, v, hu1, fin3Measure, fin3M]; norm_num
      · have hu2 := dirichletHeatKernel_zero_of_ne fin3Weight fin3Measure Finset.univ
          (by decide : (1 : Fin 3) ≠ 2)
        simp [w, v, hu2, fin3M]; norm_num
    have hw_deriv : ∀ t ∈ Set.Ioo 0 1, ∀ y ∈ (Finset.univ : Finset (Fin 3)),
        HasDerivAt (fun s ↦ w s y) (g t y) t := fun t _ y hy ↦ by
      have hd := (hv_deriv t y).sub
        (hasDerivAt_dirichletHeatKernel isGraphWeight_fin3Weight hm 1 hy t)
      exact hd.congr_deriv (by dsimp only [g]; ring)
    have hw_sub : ∀ t ∈ Set.Ioo 0 1, ∀ y ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ g t y + (fin3Measure y)⁻¹ * formalLaplacian fin3Weight (w t) y := by
      intro t _ y _
      have hdom_v : InFormalDomain fin3Weight (v t) := fun _ ↦ (hasSum_fintype _).summable
      have hdom_u : InFormalDomain fin3Weight
          (dirichletHeatKernel fin3Weight fin3Measure Finset.univ t 1) :=
        fun _ ↦ (hasSum_fintype _).summable
      have hlap_sub : formalLaplacian fin3Weight (w t) y =
          formalLaplacian fin3Weight (v t) y -
            formalLaplacian fin3Weight
              (dirichletHeatKernel fin3Weight fin3Measure Finset.univ t 1) y :=
        formalLaplacian_sub isGraphWeight_fin3Weight hdom_v hdom_u y
      have hexp_pos : 0 < Real.exp (-(fin3M / 2) * t) := Real.exp_pos _
      unfold fin3M at hexp_pos
      ring_nf at hexp_pos
      rw [hlap_sub]
      have hcancel : g t y + (fin3Measure y)⁻¹ * (formalLaplacian fin3Weight (v t) y -
          formalLaplacian fin3Weight
            (dirichletHeatKernel fin3Weight fin3Measure Finset.univ t 1) y) =
          v' t y + (fin3Measure y)⁻¹ * formalLaplacian fin3Weight (v t) y := by
        dsimp only [g]; ring
      rw [hcancel, formalLaplacian_def, tsum_fintype, Fin.sum_univ_three]
      fin_cases y <;> dsimp only [v, v', fin3Measure, fin3Weight, fin3M] <;>
        norm_num <;> ring_nf <;> linarith [hexp_pos]
    have hcmp := parabolic_comparison_finset isGraphWeight_fin3Weight hm Finset.univ zero_le_one
      hw_cont (fun _ _ _ ↦ (hasSum_fintype _).summable)
      (fun _ _ z hz ↦ False.elim (hz (Finset.mem_univ z))) hw_init hw_deriv hw_sub
      1 ⟨zero_le_one, le_rfl⟩ 1 (Finset.mem_univ 1)
    have hexp_le : Real.exp (-(fin3M / 2) * 1) ≤ 2 / fin3M := by
      rw [mul_one, Real.exp_neg, ← one_div, show 2 / fin3M = 1 / (fin3M / 2) by ring]
      refine one_div_le_one_div_of_le (half_pos fin3M_pos) ?_
      linarith [Real.add_one_le_exp (fin3M / 2)]
    dsimp only [w, v] at hcmp
    simp only [Fin.isValue, ↓reduceIte] at hcmp
    linarith [show 3 / fin3M + 2 / fin3M = 5 / fin3M by ring]
  refine ⟨fin3Weight, fin3Measure, ρ, 1, 1, 1, 1, 1, 1, 10, {2}, hG, zero_le_one, le_rfl,
    zero_lt_one, le_rfl, le_rfl, by norm_num, ?_, ?_, Set.singleton_nonempty 2,
    fun z hz ↦ by rw [hB1]; exact Finset.mem_univ z, ?_⟩
  · -- OnDiagonalBound 1 1 (1 * 10)
    intro x _ t ht htIcc
    have ht1 : t = 1 := le_antisymm (by simpa using htIcc.2) (by simpa using htIcc.1)
    subst ht1
    rw [Real.sqrt_one, one_mul]
    fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · have hp00 := minimalHeatKernel_diag_le_inv isGraphWeight_fin3Weight hm zero_le_one 0
      rw [hmB0]; simp only [fin3Measure, ↓reduceIte] at hp00
      exact hp00.trans (by unfold fin3M; norm_num)
    · rw [hmB1]
      exact hp11.trans (by unfold fin3M; norm_num)
    · have hp22 := minimalHeatKernel_diag_le_inv isGraphWeight_fin3Weight hm zero_le_one 2
      have hm2 : fin3Measure 2 = 1 := rfl
      rw [hmB2]; rw [hm2] at hp22
      norm_num at hp22 ⊢
      linarith
  · -- VolumeDoubling 1 1 (1 * 1) 1
    intro x _ s R hs1 hsR hR1
    have hs_eq : s = 1 := le_antisymm (hsR.trans hR1) hs1
    have hR_eq : R = 1 := le_antisymm hR1 (hs1.trans hsR)
    subst hs_eq; subst hR_eq
    have hpos : 0 < subsetMeasure fin3Measure (intrinsicBall ρ x 1) :=
      subsetMeasure_intrinsicBall_pos hG x zero_le_one
    rw [div_self hpos.ne', div_self one_ne_zero, Real.one_rpow]; norm_num
  · -- Violation of eigenvalue lower bound for U = {2}
    have heig : dirichletEigenvalue fin3Weight fin3Measure ({2} : Set (Fin 3)) = 1 / 2 := by
      rw [dirichletEigenvalue_singleton isGraphWeight_fin3Weight hm 2, weightedDegree_def,
        tsum_fintype, Fin.sum_univ_three]
      simp [fin3Weight, fin3Measure]
    have hIcc : Set.Icc ((1 : ℝ) ^ 2) ((1 : ℝ) ^ 2) = {1} := by norm_num
    have hm2 : fin3Measure 2 = 1 := rfl
    rw [heig, hIcc, Set.image_singleton, csSup_singleton, Real.sqrt_one,
      div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.one_rpow, mul_one, one_mul, hmB1,
      subsetMeasure_singleton, hm2]
    have hgt : Real.exp 1 < (1 / ((2 : ℝ) ^ (18 * (1 : ℝ)) * 1 ^ 11 * 1 ^ 10 * 10)) *
        ((fin3M + 2) / 1) := by
      have hexp1 : Real.exp 1 ≤ 4 := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have hmul : (1 / 4 : ℝ) * Real.exp 1 ≤ 1 := by
          calc (1 / 4 : ℝ) * Real.exp 1
              = ((1 / 2) * (1 / 2)) * Real.exp 1 := by ring
            _ ≤ (Real.exp (-1 / 2) * Real.exp (-1 / 2)) * Real.exp 1 :=
                mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by norm_num) hhalf)
                  (Real.exp_pos 1).le
            _ = Real.exp (-1 / 2 + -1 / 2 + 1) := by rw [← Real.exp_add, ← Real.exp_add]
            _ = 1 := by norm_num
        linarith
      unfold fin3M
      norm_num
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 1) hgt
    rw [Real.log_exp] at hlog
    linarith

end EigenvalueLowerBound

/-! ### Large-Scale Reverse Volume Doubling -/

section ReverseDoubling

variable {X : Type*}

/-- Concavity lower bound $u \ln 2 \le \ln(1 + u)$ for all $u \in [0, 1]$. -/
private lemma mul_log_two_le_log_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u * Real.log 2 ≤ Real.log (1 + u) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log two_pos] at hconv
  have hexp : Real.exp (u * Real.log 2) ≤ 1 + u := by linarith
  exact (Real.log_exp (u * Real.log 2)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexp)

/-- Four-hop geodesic volume comparison at scale $s > 0$ from $o$ to any vertex $z$ with
$\rho(o, z) \le 25 s / 16 \le r$ when $16 S \le s$ and $4 \hat r \le s$. -/
private lemma subsetMeasure_ball_le_four_hops_of_dist_le {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {r_hat r s n α Φ : ℝ}
    (hs_pos : 0 < s) (hS : 16 * jumpSize b ρ ≤ s) (hr_hat : 4 * r_hat ≤ s) (hsr : 2 * s ≤ r)
    (hα : 1 ≤ α) (hΦ : 1 ≤ Φ)
    (hVD : VolumeDoubling m ρ r_hat r (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n) (intrinsicBall ρ o r))
    {z : X} (hz : ρ o z ≤ 25 * s / 16) :
    subsetMeasure m (intrinsicBall ρ o s) ≤
      ((2 : ℝ) ^ n * α * Φ) ^ 4 * subsetMeasure m (intrinsicBall ρ z s) := by
  let C : ℝ := (2 : ℝ) ^ n * α * Φ
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos two_pos n).le
    (zero_le_one.trans hα)) (zero_le_one.trans hΦ)
  obtain ⟨w₃, hw₃z, how₃_step, _⟩ := exists_hop_toward_center hG o z (half_pos hs_pos)
  have how₃ : ρ o w₃ ≤ 18 * s / 16 := how₃_step.trans (max_le (by linarith) (by linarith))
  obtain ⟨w₂, hw₂₃, how₂_step, _⟩ := exists_hop_toward_center hG o w₃ (half_pos hs_pos)
  have how₂ : ρ o w₂ ≤ 11 * s / 16 := how₂_step.trans (max_le (by linarith) (by linarith))
  obtain ⟨w₁, hw₁₂, how₁_step, _⟩ := exists_hop_toward_center hG o w₂ (half_pos hs_pos)
  have how₁ : ρ o w₁ ≤ s / 2 := how₁_step.trans (max_le (by linarith) (by linarith))
  have ho_mem : o ∈ intrinsicBall ρ o r :=
    self_mem_intrinsicBall hG.isPseudometric o (by linarith)
  have hw₁_mem : w₁ ∈ intrinsicBall ρ o r := by rw [mem_intrinsicBall]; linarith
  have hw₂_mem : w₂ ∈ intrinsicBall ρ o r := by rw [mem_intrinsicBall]; linarith
  have hw₃_mem : w₃ ∈ intrinsicBall ρ o r := by rw [mem_intrinsicBall]; linarith
  have h1 := subsetMeasure_ball_le_one_hop hG hs_pos (by linarith) (by linarith) hVD ho_mem how₁
  have h2 := subsetMeasure_ball_le_one_hop hG hs_pos (by linarith) (by linarith) hVD hw₁_mem hw₁₂
  have h3 := subsetMeasure_ball_le_one_hop hG hs_pos (by linarith) (by linarith) hVD hw₂_mem hw₂₃
  have h4 := subsetMeasure_ball_le_one_hop hG hs_pos (by linarith) (by linarith) hVD hw₃_mem hw₃z
  calc subsetMeasure m (intrinsicBall ρ o s)
      ≤ C * subsetMeasure m (intrinsicBall ρ w₁ s) := h1
    _ ≤ C * (C * subsetMeasure m (intrinsicBall ρ w₂ s)) := mul_le_mul_of_nonneg_left h2 hC0
    _ ≤ C * (C * (C * subsetMeasure m (intrinsicBall ρ w₃ s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC0) hC0
    _ ≤ C * (C * (C * (C * subsetMeasure m (intrinsicBall ρ z s)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hC0) hC0) hC0
    _ = C ^ 4 * subsetMeasure m (intrinsicBall ρ z s) := by ring

/-- Single-scale reverse volume growth on a nontrivial intrinsic path metric graph: for every scale
$s$ satisfying $4 \hat r \le s \le r / 2$, $m(B_o(2 s)) \ge (1 + K^{-1})\, m(B_o(s))$ with
$K = 2^{6 n} \alpha^5 \Phi^5$. -/
private lemma reverse_volumeDoubling_step [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {r_hat r s n α Φ : ℝ}
    (hS : 32 * jumpSize b ρ ≤ 8 * r_hat) (hr_hat : 8 * r_hat ≤ r)
    (hdiam : ENNReal.ofReal (2 * r) ≤ intrinsicDiam ρ)
    (hn : 0 < n) (hα : 1 ≤ α) (hΦ : 1 ≤ Φ)
    (hVD : VolumeDoubling m ρ r_hat r (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n) (intrinsicBall ρ o r))
    (hs_low : 4 * r_hat ≤ s) (hs_high : s ≤ r / 2) :
    (1 + 1 / ((2 : ℝ) ^ (6 * n) * α ^ 5 * Φ ^ 5)) * subsetMeasure m (intrinsicBall ρ o s) ≤
      subsetMeasure m (intrinsicBall ρ o (2 * s)) := by
  classical
  have hS_pos : 0 < jumpSize b ρ := jumpSize_pos_of_nontrivial hG
  have hs_pos : 0 < s := by linarith
  have hr_pos : 0 < r := by linarith
  have hS_s : 16 * jumpSize b ρ ≤ s := by linarith
  have hlt_diam : ENNReal.ofReal (7 * r / 4) < intrinsicDiam ρ :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hdiam
  obtain ⟨u, v, huv⟩ := exists_gt_of_lt_intrinsicDiam hlt_diam
  have hex_far : ∃ y : X, 7 * r / 8 < ρ o y := by
    by_contra hno; push Not at hno
    linarith [hG.isPseudometric.triangle u o v, hG.isPseudometric.symm u o, hno u, hno v]
  obtain ⟨y, hy⟩ := hex_far
  obtain ⟨p, -, -, hadj⟩ := exists_geodesic_walk hG o y
  obtain ⟨xN, -, hxN_low, hxN_high⟩ := exists_mem_support_dist_window hG.isPseudometric
    hS_pos.le hadj p (c := 3 * s / 2) (by rw [hG.isPseudometric.self o]; linarith) (by linarith)
  have hsub_union : ballFinset hG o s ∪ ballFinset hG xN (s / 2 - jumpSize b ρ) ⊆
      ballFinset hG o (2 * s) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzs | hzxN
    · exact ballFinset_mono hG o (by linarith) hzs
    · rw [mem_ballFinset] at hzxN ⊢
      linarith [hG.isPseudometric.triangle o xN z]
  have hdisj : Disjoint (ballFinset hG o s) (ballFinset hG xN (s / 2 - jumpSize b ρ)) := by
    rw [Finset.disjoint_left]
    intro z hzs hzxN
    rw [mem_ballFinset] at hzs hzxN
    linarith [hG.isPseudometric.triangle o z xN, hG.isPseudometric.symm z xN]
  have hmeas_add : subsetMeasure m (intrinsicBall ρ o s) +
      subsetMeasure m (intrinsicBall ρ xN (s / 2 - jumpSize b ρ)) ≤
      subsetMeasure m (intrinsicBall ρ o (2 * s)) := by
    rw [subsetMeasure_intrinsicBall_eq_sum hG o s,
      subsetMeasure_intrinsicBall_eq_sum hG xN (s / 2 - jumpSize b ρ),
      subsetMeasure_intrinsicBall_eq_sum hG o (2 * s), ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun z _ _ ↦ hG.hm.nonneg z
  have hxN_25 : ρ o xN ≤ 25 * s / 16 := by linarith
  have hxN_mem : xN ∈ intrinsicBall ρ o r := by rw [mem_intrinsicBall]; linarith
  have h4hops := subsetMeasure_ball_le_four_hops_of_dist_le hG o hs_pos hS_s hs_low
    (by linarith) hα hΦ hVD hxN_25
  have hinner_pos : 0 < s / 2 - jumpSize b ρ := by linarith
  have hm_inner_pos : 0 < subsetMeasure m (intrinsicBall ρ xN (s / 2 - jumpSize b ρ)) :=
    subsetMeasure_intrinsicBall_pos hG xN hinner_pos.le
  have hdbl := (div_le_iff₀ hm_inner_pos).mp
    (hVD xN hxN_mem (s / 2 - jumpSize b ρ) s (by linarith) (by linarith) (by linarith))
  have hrat_le : (s / (s / 2 - jumpSize b ρ)) ^ n ≤ (2 : ℝ) ^ (2 * n) := by
    have h4 : s / (s / 2 - jumpSize b ρ) ≤ 4 := by
      rw [div_le_iff₀ hinner_pos]; linarith
    calc (s / (s / 2 - jumpSize b ρ)) ^ n
        ≤ (4 : ℝ) ^ n := Real.rpow_le_rpow (div_nonneg hs_pos.le hinner_pos.le) h4 hn.le
      _ = ((2 : ℝ) ^ (2 : ℝ)) ^ n := by norm_num
      _ = (2 : ℝ) ^ (2 * n) := (Real.rpow_mul two_pos.le 2 n).symm
  let K : ℝ := (2 : ℝ) ^ (6 * n) * α ^ 5 * Φ ^ 5
  have hK_pos : 0 < K := mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
    (pow_pos (lt_of_lt_of_le zero_lt_one hα) 5)) (pow_pos (lt_of_lt_of_le zero_lt_one hΦ) 5)
  have hpow4 : ((2 : ℝ) ^ n * α * Φ) ^ 4 * (α * Φ * (2 : ℝ) ^ (2 * n)) = K := by
    dsimp only [K]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ n) 4, ← Real.rpow_mul two_pos.le]
    have h2 : (2 : ℝ) ^ (n * (4 : ℕ) + 2 * n) = (2 : ℝ) ^ (n * (4 : ℕ)) * (2 : ℝ) ^ (2 * n) :=
      Real.rpow_add two_pos _ _
    push_cast at h2 ⊢
    calc (2 : ℝ) ^ (n * 4) * α ^ 4 * Φ ^ 4 * (α * Φ * (2 : ℝ) ^ (2 * n))
        = ((2 : ℝ) ^ (n * 4) * (2 : ℝ) ^ (2 * n)) * α ^ 5 * Φ ^ 5 := by ring
      _ = (2 : ℝ) ^ (6 * n) * α ^ 5 * Φ ^ 5 := by rw [← h2]; ring_nf
  have hcomp : subsetMeasure m (intrinsicBall ρ o s) ≤
      K * subsetMeasure m (intrinsicBall ρ xN (s / 2 - jumpSize b ρ)) := by
    have hfac4_0 : 0 ≤ ((2 : ℝ) ^ n * α * Φ) ^ 4 :=
      pow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos two_pos n).le
        (zero_le_one.trans hα)) (zero_le_one.trans hΦ)) 4
    calc subsetMeasure m (intrinsicBall ρ o s)
        ≤ ((2 : ℝ) ^ n * α * Φ) ^ 4 * subsetMeasure m (intrinsicBall ρ xN s) := h4hops
      _ ≤ ((2 : ℝ) ^ n * α * Φ) ^ 4 *
          (α * Φ * (s / (s / 2 - jumpSize b ρ)) ^ n *
            subsetMeasure m (intrinsicBall ρ xN (s / 2 - jumpSize b ρ))) :=
          mul_le_mul_of_nonneg_left hdbl hfac4_0
      _ ≤ ((2 : ℝ) ^ n * α * Φ) ^ 4 *
          (α * Φ * (2 : ℝ) ^ (2 * n) *
            subsetMeasure m (intrinsicBall ρ xN (s / 2 - jumpSize b ρ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrat_le
              (mul_nonneg (zero_le_one.trans hα) (zero_le_one.trans hΦ))) hm_inner_pos.le) hfac4_0
      _ = K * subsetMeasure m (intrinsicBall ρ xN (s / 2 - jumpSize b ρ)) := by
          rw [← mul_assoc, hpow4]
  have hdiv_K : (1 / K) * subsetMeasure m (intrinsicBall ρ o s) ≤
      subsetMeasure m (intrinsicBall ρ xN (s / 2 - jumpSize b ρ)) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hK_pos]; linarith
  linarith

/-- Large-scale reverse volume doubling: under $32 S \le 8 \hat r \le r \le \mathrm{diam}(X) / 2$,
$n > 0$, $\alpha, \Phi \ge 1$, and $V(\hat r, r, \alpha \Phi, n)$ in $B_o(r)$, every pair of radii
$4 \hat r \le r_1 \le r_2 \le r / 2$ satisfies
$\frac{1}{2} (r_2 / r_1)^\eta m(B_o(r_1)) \le m(B_o(r_2))$ with
$\eta = 2^{-21 n} \alpha^{-10} \Phi^{-10}$. -/
theorem reverse_volumeDoubling {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {r_hat r : ℝ}
    (hS : 32 * jumpSize b ρ ≤ 8 * r_hat) (hr_hat : 8 * r_hat ≤ r)
    (hdiam : ENNReal.ofReal (2 * r) ≤ intrinsicDiam ρ)
    {n α Φ : ℝ} (hn : 0 < n) (hα : 1 ≤ α) (hΦ : 1 ≤ Φ)
    (hVD : VolumeDoubling m ρ r_hat r (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n) (intrinsicBall ρ o r))
    {r₁ r₂ : ℝ} (hr₁ : 4 * r_hat ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ r / 2) :
    (1 / 2) * (r₂ / r₁) ^ ((2 : ℝ) ^ (-(21 * n)) * α ^ (-10 : ℝ) * Φ ^ (-10 : ℝ)) *
      subsetMeasure m (intrinsicBall ρ o r₁) ≤
      subsetMeasure m (intrinsicBall ρ o r₂) := by
  let η : ℝ := (2 : ℝ) ^ (-(21 * n)) * α ^ (-10 : ℝ) * Φ ^ (-10 : ℝ)
  have hη_pos : 0 < η := mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hα) _))
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hΦ) _)
  have hr₁_nonneg : 0 ≤ r₁ := by linarith [jumpSize_nonneg b ρ]
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · rcases eq_or_lt_of_le hr₁_nonneg with rfl | hr₁_pos
    · rw [div_zero, Real.zero_rpow hη_pos.ne', mul_zero, zero_mul]
      exact subsetMeasure_nonneg hG.hm.nonneg _
    · exfalso
      have h0_lt : ENNReal.ofReal 0 < ENNReal.ofReal (2 * r) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      obtain ⟨u, v, huv⟩ := exists_gt_of_lt_intrinsicDiam (lt_of_lt_of_le h0_lt hdiam)
      rw [Subsingleton.elim u v, hG.isPseudometric.self v] at huv
      exact lt_irrefl 0 huv
  · have hS_pos : 0 < jumpSize b ρ := jumpSize_pos_of_nontrivial hG
    have hr₁_pos : 0 < r₁ := by linarith
    let K : ℝ := (2 : ℝ) ^ (6 * n) * α ^ 5 * Φ ^ 5
    have hK_ge : 1 ≤ K :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by linarith))
          (one_le_pow₀ hα))
        (one_le_pow₀ hΦ)
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge
    let γ_step : ℝ := 1 + 1 / K
    have hγ_gt : 1 < γ_step := by dsimp only [γ_step]; linarith [one_div_pos.mpr hK_pos]
    let q : ℝ := r₂ / r₁
    have hq_ge : 1 ≤ q := (one_le_div hr₁_pos).mpr hr₁₂
    let L : ℝ := Real.log q / Real.log 2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hL_nonneg : 0 ≤ L := div_nonneg (Real.log_nonneg hq_ge) hlog2_pos.le
    let k : ℕ := Nat.floor L
    have hk_le_L : (k : ℝ) ≤ L := Nat.floor_le hL_nonneg
    have hL_lt_k1 : L - 1 < (k : ℝ) := by linarith [Nat.lt_floor_add_one L]
    have h2k_le_q : (2 : ℝ) ^ k ≤ q := by
      rw [← Real.rpow_natCast]
      have hmul : (k : ℝ) * Real.log 2 ≤ Real.log q := (le_div_iff₀ hlog2_pos).mp hk_le_L
      calc (2 : ℝ) ^ (k : ℝ)
          = Real.exp (Real.log 2 * (k : ℝ)) := Real.rpow_def_of_pos two_pos (k : ℝ)
        _ ≤ Real.exp (Real.log q) := Real.exp_le_exp.mpr (by linarith)
        _ = q := Real.exp_log (lt_of_lt_of_le zero_lt_one hq_ge)
    have h2k_r₁ : (2 : ℝ) ^ k * r₁ ≤ r₂ := (le_div_iff₀ hr₁_pos).mp h2k_le_q
    have hiter : ∀ j : ℕ, j ≤ k →
        γ_step ^ j * subsetMeasure m (intrinsicBall ρ o r₁) ≤
          subsetMeasure m (intrinsicBall ρ o ((2 : ℝ) ^ j * r₁)) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_le : j ≤ k := Nat.le_of_succ_le hj
        have h2j_ge : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
        have h2j1_le : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hj
        have hs_low : 4 * r_hat ≤ (2 : ℝ) ^ j * r₁ :=
          hr₁.trans (le_mul_of_one_le_left hr₁_pos.le h2j_ge)
        have hs_high : (2 : ℝ) ^ j * r₁ ≤ r / 2 := by
          have hmul := mul_le_mul_of_nonneg_right h2j1_le hr₁_pos.le
          rw [pow_succ] at hmul
          linarith
        have hstep := reverse_volumeDoubling_step hG o hS hr_hat hdiam hn hα hΦ hVD hs_low hs_high
        rw [show 2 * ((2 : ℝ) ^ j * r₁) = (2 : ℝ) ^ (j + 1) * r₁ by rw [pow_succ]; ring] at hstep
        calc γ_step ^ (j + 1) * subsetMeasure m (intrinsicBall ρ o r₁)
            = γ_step * (γ_step ^ j * subsetMeasure m (intrinsicBall ρ o r₁)) := by
                rw [pow_succ]; ring
          _ ≤ γ_step * subsetMeasure m (intrinsicBall ρ o ((2 : ℝ) ^ j * r₁)) :=
              mul_le_mul_of_nonneg_left (ih hj_le) (zero_le_one.trans hγ_gt.le)
          _ ≤ subsetMeasure m (intrinsicBall ρ o ((2 : ℝ) ^ (j + 1) * r₁)) := hstep
    have hmeas_k : γ_step ^ k * subsetMeasure m (intrinsicBall ρ o r₁) ≤
        subsetMeasure m (intrinsicBall ρ o r₂) :=
      (hiter k le_rfl).trans (subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs o r₂)
        (intrinsicBall_mono h2k_r₁))
    have hη_le_log : η ≤ Real.log γ_step / Real.log 2 := by
      have hu_le : (1 / K) * Real.log 2 ≤ Real.log γ_step :=
        mul_log_two_le_log_one_add (one_div_nonneg.mpr hK_pos.le) (one_div_le_one_div_of_le
          zero_lt_one hK_ge |> fun h ↦ by simpa using h)
      have hK_inv_le : η ≤ 1 / K := by
        have h2 : (2 : ℝ) ^ (-(21 * n)) ≤ (2 : ℝ) ^ (-(6 * n)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        have ha : α ^ (-10 : ℝ) ≤ α ^ (-5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hα (by norm_num)
        have hp : Φ ^ (-10 : ℝ) ≤ Φ ^ (-5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hΦ (by norm_num)
        have heq : 1 / K = (2 : ℝ) ^ (-(6 * n)) * α ^ (-5 : ℝ) * Φ ^ (-5 : ℝ) := by
          dsimp only [K]
          rw [one_div, mul_inv_rev, mul_inv_rev, ← Real.rpow_neg two_pos.le,
            ← Real.rpow_natCast α 5, ← Real.rpow_neg (zero_le_one.trans hα),
            ← Real.rpow_natCast Φ 5, ← Real.rpow_neg (zero_le_one.trans hΦ)]
          push_cast; ring
        rw [heq]
        have ha0 : 0 ≤ α ^ (-10 : ℝ) := (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hα) _).le
        have hp0 : 0 ≤ Φ ^ (-10 : ℝ) := (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hΦ) _).le
        have h20 : 0 ≤ (2 : ℝ) ^ (-(21 * n)) := (Real.rpow_pos_of_pos two_pos _).le
        exact mul_le_mul (mul_le_mul h2 ha ha0 (h20.trans h2)) hp hp0
          (mul_nonneg (h20.trans h2) (ha0.trans ha))
      exact hK_inv_le.trans ((le_div_iff₀ hlog2_pos).mpr hu_le)
    have hγ_inv_ge : (1 / 2 : ℝ) ≤ γ_step⁻¹ := by
      have hγ_le_2 : γ_step ≤ 2 := by
        dsimp only [γ_step]
        have h1K : 1 / K ≤ 1 := by rw [div_le_one hK_pos]; exact hK_ge
        linarith
      rw [one_div]
      exact inv_anti₀ (zero_lt_one.trans hγ_gt) hγ_le_2
    have hγL_eq : γ_step ^ L = q ^ (Real.log γ_step / Real.log 2) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hγ_gt),
        Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hq_ge)]
      congr 1; dsimp only [L]; ring
    have hcoeff : (1 / 2 : ℝ) * q ^ η ≤ γ_step ^ k := by
      calc (1 / 2 : ℝ) * q ^ η
          ≤ γ_step⁻¹ * q ^ (Real.log γ_step / Real.log 2) :=
            mul_le_mul hγ_inv_ge (Real.rpow_le_rpow_of_exponent_le hq_ge hη_le_log)
              (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hq_ge) _).le
              (inv_nonneg.mpr (zero_lt_one.trans hγ_gt).le)
        _ = γ_step ^ (L - 1) := by
            rw [← hγL_eq, sub_eq_add_neg, Real.rpow_add (zero_lt_one.trans hγ_gt),
              Real.rpow_neg_one, mul_comm]
        _ ≤ γ_step ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hγ_gt.le hL_lt_k1.le
        _ = γ_step ^ k := Real.rpow_natCast γ_step k
    calc (1 / 2) * q ^ η * subsetMeasure m (intrinsicBall ρ o r₁)
        ≤ γ_step ^ k * subsetMeasure m (intrinsicBall ρ o r₁) :=
          mul_le_mul_of_nonneg_right hcoeff (subsetMeasure_nonneg hG.hm.nonneg _)
      _ ≤ subsetMeasure m (intrinsicBall ρ o r₂) := hmeas_k

end ReverseDoubling

end Papers.arxiv_2410_11715
