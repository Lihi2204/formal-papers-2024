module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.MainEquationUnscaled

/-!
# The Main Equation (Theorem 3.2), Eq. (3.6), and Unique Solvability in `BoundedSeqV`

This module derives:
- `theorem_3_2`: absolute convergence and the main equation `(3.5)` for `scaledFLeft` on `[0, b]`;
- `mainEq_identity_3_6`: the bilinear kernel identity `(3.6)` in both operator orders
  `A - A~ + A~ A = 0` and `A - A~ + A A~ = 0`;
- `mainEqVecFLeft`, `mainEqOpLeft`, `mainEqOpInvLeft`, and
  `mainEq_clm_inverse_and_unique_solution`: unique solvability of `(I + A~(x)) f(x) = f~(x)` in
  `BoundedSeqV` with explicit continuous linear inverse `I - A(x)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2402_05697

open Complex Filter MeasureTheory Metric Set
open scoped Topology

public section
noncomputable section

private lemma unscaled_mainEq_3_6_swap {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (P : SpectralPairing L Ltilde) (n : ℕ) (i : Fin 2) (m : ℕ) (s : Fin 2)
    {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i m s x -
        kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i m s x +
      ∑' k : ℕ,
        (kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
            kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
          kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
            kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 1 m s x) = 0 := by
  set lam₀ := zPair P.lam P.lamt n i
  set nu₀ := zPair P.lam P.lamt m s
  have hx' : x ∈ Icc 0 Ltilde.b := hb ▸ hx
  have hsum := summable_unscaled_kernelB_product (L₁ := L) (L₂ := Ltilde)
    hT hb ha₁ ha₂ hd₁ rfl rfl hb.symm ha₁.symm P n i m s hx
  let err : ℕ → ℂ := fun N ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ μ in C(0, P.rSeq N ^ 2),
    (-L.phiLeft lam₀ x * Ltilde.phiDerivLeft nu₀ x * mapP1Left Ltilde L μ x -
      L.phiDerivLeft lam₀ x * Ltilde.phiDerivLeft nu₀ x * mapP0Left Ltilde L μ x +
      L.phiLeft lam₀ x * Ltilde.phiLeft nu₀ x * mapQ1Left Ltilde L μ x +
      L.phiDerivLeft lam₀ x * Ltilde.phiLeft nu₀ x * mapQ0Left Ltilde L μ x) /
        ((lam₀ - μ) * (μ - nu₀))
  have hrem : Tendsto err atTop (𝓝 0) := tendsto_greenKernelD_circle_rem_zero (L₁ := Ltilde)
    (L₂ := L) hT.symm hb.symm ha₁.symm ha₂.symm hd₁.symm P
    (fun N ρ hρ ↦ ⟨(P.rSeq_offSpectrum N ρ hρ).2, (P.rSeq_offSpectrum N ρ hρ).1⟩) lam₀ nu₀ hx'
  have herr : Tendsto (fun N : ℕ ↦ -(betaPair P.Mseq P.Mtseq m s * err N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hrem).neg
  have heq : ∀ᶠ N in atTop,
      kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i m s x -
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i m s x +
        ∑ k ∈ P.pairFinset N,
          (kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
              kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
            kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
              kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 1 m s x) =
        -(betaPair P.Mseq P.Mtseq m s * err N) := by
    filter_upwards [eventually_ge_atTop P.N₀,
      P.rSeq_tendsto.eventually_ge_atTop (max ‖lam₀‖ ‖nu₀‖ + 1)] with N hN hN2
    rcases rSeq_circle_hyps hsimple hsimple_tilde P N with
      ⟨hR, hsph, hspht, hS, hSt, hs1, hs2⟩
    have hsq : P.rSeq N ≤ P.rSeq N ^ 2 := le_self_pow₀ (P.rSeq_ge_one N) (by norm_num)
    have hlam : lam₀ ∈ ball (0 : ℂ) (P.rSeq N ^ 2) := by
      rw [mem_ball_zero_iff]; linarith [le_max_left ‖lam₀‖ ‖nu₀‖]
    have hnu : nu₀ ∈ ball (0 : ℂ) (P.rSeq N ^ 2) := by
      rw [mem_ball_zero_iff]; linarith [le_max_right ‖lam₀‖ ‖nu₀‖]
    have hmap := congrArg (fun t ↦ -(betaPair P.Mseq P.Mtseq m s * t))
      (spectralMapping_greenKernelD_circle_left Ltilde L hR hspht hsph
        (charDeltaZeroFinset Ltilde (P.rSeq N ^ 2)) (charDeltaZeroFinset L (P.rSeq N ^ 2))
        hSt hS hs2 hs1 hlam hnu hx' hx)
    have hsum1 :
        betaPair P.Mseq P.Mtseq m s *
          (∑ z ∈ charDeltaZeroFinset Ltilde (P.rSeq N ^ 2),
            weylRes Ltilde z * greenKernelDEvalLeft L lam₀ z x *
              greenKernelDEvalLeft Ltilde z nu₀ x) =
        ∑ k ∈ P.pairFinset N,
          kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
            kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 1 m s x := by
      rw [Finset.mul_sum, ← P.pairFinset_image_lamt N hN,
        Finset.sum_image (fun a _ b _ hab ↦ P.lamt_inj hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [kernelBLeft_apply, zPair_one, betaPair_one, P.Mtseq_eq k, lam₀, nu₀]; ring
    have hsum2 :
        betaPair P.Mseq P.Mtseq m s *
          (∑ w ∈ charDeltaZeroFinset L (P.rSeq N ^ 2),
            weylRes L w * greenKernelDEvalLeft L lam₀ w x *
              greenKernelDEvalLeft Ltilde w nu₀ x) =
        ∑ k ∈ P.pairFinset N,
          kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
            kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 0 m s x := by
      rw [Finset.mul_sum, ← P.pairFinset_image_lam N hN,
        Finset.sum_image (fun a _ b _ hab ↦ P.lam_inj hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [kernelBLeft_apply, zPair_zero, betaPair_zero, P.Mseq_eq k, lam₀, nu₀]; ring
    rw [mul_add, mul_sub, mul_sub, hsum1, hsum2, neg_add, neg_sub, ← Finset.sum_sub_distrib]
      at hmap
    have hsum_neg :
        -(∑ k ∈ P.pairFinset N,
            (kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
                kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 1 m s x -
              kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
                kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 0 m s x)) =
          ∑ k ∈ P.pairFinset N,
            (kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
                kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
              kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
                kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 1 m s x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_neg] at hmap
    change _ = -(betaPair P.Mseq P.Mtseq m s * err N) at hmap
    rw [mul_comm (betaPair P.Mseq P.Mtseq m s) (greenKernelDEvalLeft L lam₀ nu₀ x),
      mul_comm (betaPair P.Mseq P.Mtseq m s) (greenKernelDEvalLeft Ltilde lam₀ nu₀ x)] at hmap
    exact hmap
  have htend_sum : Tendsto
      (fun N : ℕ ↦
        kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i m s x -
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i m s x +
        ∑ k ∈ P.pairFinset N,
          (kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
              kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
            kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
              kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 1 m s x))
      atTop
      (𝓝 (kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i m s x -
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i m s x +
        ∑' k : ℕ,
          (kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
              kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
            kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
              kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq k 1 m s x))) :=
    tendsto_const_nhds.add (hsum.hasSum.comp (tendsto_pairFinset_atTop P))
  exact tendsto_nhds_unique htend_sum (herr.congr' (heq.mono fun _ h ↦ h.symm))

private lemma mainEq_3_6_swap_of_unscaled (L Ltilde : JumpSturmLiouville)
    (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (htheta : ∀ k, 0 < theta k) (x : ℝ)
    (hunscaled : ∀ n : ℕ, ∀ i : Fin 2, ∀ m : ℕ, ∀ s : Fin 2,
      kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i m s x -
        kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i m s x +
      ∑' k : ℕ,
        (kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i k 0 x *
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m s x -
          kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i k 1 x *
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m s x) = 0)
    (hsummable_unscaled : ∀ n : ℕ, ∀ i : Fin 2, ∀ m : ℕ, ∀ s : Fin 2,
      Summable (fun k : ℕ ↦
        kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i k 0 x *
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m s x -
          kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i k 1 x *
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m s x))
    (hsummable_scaled : ∀ u w : SpectralMapIdx,
      Summable (fun v : SpectralMapIdx ↦
        scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta u v x *
          scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta v w x))
    (u w : SpectralMapIdx) :
    scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
        (xiSeq rho rhot Mseq Mtseq theta) theta u w x -
      scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
        (xiSeq rho rhot Mseq Mtseq theta) theta u w x +
      ∑' v : SpectralMapIdx,
        scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta u v x *
          scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta v w x = 0 := by
  rcases u with ⟨n, i⟩
  rcases w with ⟨m, s⟩
  let lam := fun j ↦ rho j ^ 2
  let lamt := fun j ↦ rhot j ^ 2
  let xi := xiSeq rho rhot Mseq Mtseq theta
  let B := kernelBLeft L lam lamt Mseq Mtseq
  let Bt := kernelBLeft Ltilde lam lamt Mseq Mtseq
  let A := scaledALeft L lam lamt Mseq Mtseq xi theta
  let At := scaledALeft Ltilde lam lamt Mseq Mtseq xi theta
  have hS : ∀ n' i' m' s',
      (∑' k : ℕ, (B n' i' k 0 x * Bt k 0 m' s' x - B n' i' k 1 x * Bt k 1 m' s' x)) =
        Bt n' i' m' s' x - B n' i' m' s' x := by
    intro n' i' m' s'
    have h0 := hunscaled n' i' m' s'
    exact eq_sub_of_add_eq' (by linear_combination h0)
  have hprod_tsum :
      (∑' v : SpectralMapIdx, A (n, i) v x * At v (m, s) x) =
        ∑' k : ℕ, (A (n, i) (k, 0) x * At (k, 0) (m, s) x +
          A (n, i) (k, 1) x * At (k, 1) (m, s) x) := by
    rw [(hsummable_scaled (n, i) (m, s)).tsum_prod]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype, Fin.sum_univ_two]
  rw [hprod_tsum]
  have hpair : ∀ k : ℕ, A (n, i) (k, 0) x * At (k, 0) (m, s) x +
      A (n, i) (k, 1) x * At (k, 1) (m, s) x = _ :=
    fun k ↦ scaledALeft_matrix_pair_sum L Ltilde rho rhot Mseq Mtseq theta htheta n i k m s x
  simp_rw [hpair]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · simp only [↓reduceIte]
      simp_rw [mul_div_assoc]
      rw [tsum_mul_right, (hsummable_unscaled n 0 m 0).tsum_sub (hsummable_unscaled n 1 m 0),
        hS, hS]
      dsimp only [B, Bt]
      simp only [scaledALeft_zero_zero, lam, lamt]; ring
    · simp only [Fin.reduceEq, ↓reduceIte]
      simp_rw [mul_div_assoc]
      rw [tsum_mul_right,
        ((hsummable_unscaled n 0 m 0).sub (hsummable_unscaled n 1 m 0)).tsum_sub
          ((hsummable_unscaled n 0 m 1).sub (hsummable_unscaled n 1 m 1)),
        (hsummable_unscaled n 0 m 0).tsum_sub (hsummable_unscaled n 1 m 0),
        (hsummable_unscaled n 0 m 1).tsum_sub (hsummable_unscaled n 1 m 1), hS, hS, hS, hS]
      dsimp only [B, Bt]
      simp only [scaledALeft_zero_one, lam, lamt]; ring
  · obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · simp only [Fin.reduceEq, ↓reduceIte]
      simp_rw [mul_div_assoc]
      rw [tsum_mul_right, hS]
      dsimp only [B, Bt]
      simp only [scaledALeft_one_zero, lam, lamt]; ring
    · simp only [Fin.reduceEq, ↓reduceIte]
      simp_rw [mul_div_assoc]
      rw [tsum_mul_right, (hsummable_unscaled n 1 m 0).tsum_sub (hsummable_unscaled n 1 m 1),
        hS, hS]
      dsimp only [B, Bt]
      simp only [scaledALeft_one_one, lam, lamt]; ring

/-- **Theorem 3.2** (Eq. `(3.5)`): on `x ∈ [0, b]`, the scaled main equation series converges
absolutely for every index `u : SpectralMapIdx` and satisfies
`f~(u, x) = f(u, x) + ∑' v, A~(u, v, x) f(v, x)`. -/
theorem theorem_3_2 {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (P : SpectralPairing L Ltilde) (u : SpectralMapIdx) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    Summable (fun v : SpectralMapIdx ↦
      ‖scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq
          (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x *
        scaledFLeft L P.lam P.lamt
          (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta v x‖) ∧
    scaledFLeft Ltilde P.lam P.lamt
        (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u x =
      scaledFLeft L P.lam P.lamt
          (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u x +
        ∑' v : SpectralMapIdx,
          scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq
              (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x *
            scaledFLeft L P.lam P.lamt
              (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta v x := by
  refine ⟨summable_norm_scaledALeft_mul_scaledFLeft hT hb ha₁ ha₂ hd₁ P u hx, ?_⟩
  have hlam_eq : (fun k ↦ P.rho k ^ 2) = P.lam := funext P.rho_sq
  have hlamt_eq : (fun k ↦ P.rhot k ^ 2) = P.lamt := funext P.rhot_sq
  have hglobal := (unscaled_mainEq_phi_global hT hb ha₁ ha₂ hd₁ hsimple hsimple_tilde P).1
  have h1 : ∀ n : ℕ, ∀ i : Fin 2,
      phiPairLeft Ltilde (fun k ↦ P.rho k ^ 2) (fun k ↦ P.rhot k ^ 2) n i x =
        phiPairLeft L (fun k ↦ P.rho k ^ 2) (fun k ↦ P.rhot k ^ 2) n i x +
          ∑' k : ℕ,
            (kernelBLeft Ltilde (fun k ↦ P.rho k ^ 2) (fun k ↦ P.rhot k ^ 2)
                P.Mseq P.Mtseq n i k 0 x *
                phiPairLeft L (fun k ↦ P.rho k ^ 2) (fun k ↦ P.rhot k ^ 2) k 0 x -
              kernelBLeft Ltilde (fun k ↦ P.rho k ^ 2) (fun k ↦ P.rhot k ^ 2)
                P.Mseq P.Mtseq n i k 1 x *
                phiPairLeft L (fun k ↦ P.rho k ^ 2) (fun k ↦ P.rhot k ^ 2) k 1 x) := by
    intro n i; rw [hlam_eq, hlamt_eq]; exact (hglobal n i x hx).2.1
  have h2 : ∀ n : ℕ, ∀ i : Fin 2, Summable (fun k : ℕ ↦
      kernelBLeft Ltilde (fun k ↦ P.rho k ^ 2) (fun k ↦ P.rhot k ^ 2) P.Mseq P.Mtseq n i k 0 x *
          phiPairLeft L (fun k ↦ P.rho k ^ 2) (fun k ↦ P.rhot k ^ 2) k 0 x -
        kernelBLeft Ltilde (fun k ↦ P.rho k ^ 2) (fun k ↦ P.rhot k ^ 2)
          P.Mseq P.Mtseq n i k 1 x *
          phiPairLeft L (fun k ↦ P.rho k ^ 2) (fun k ↦ P.rhot k ^ 2) k 1 x) := by
    intro n i; rw [hlam_eq, hlamt_eq]; exact (hglobal n i x hx).1
  have h3 : ∀ v : SpectralMapIdx, Summable (fun w : SpectralMapIdx ↦
      scaledALeft Ltilde (fun k ↦ P.rho k ^ 2) (fun k ↦ P.rhot k ^ 2) P.Mseq P.Mtseq
          (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta v w x *
        scaledFLeft L (fun k ↦ P.rho k ^ 2) (fun k ↦ P.rhot k ^ 2)
          (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta w x) := by
    intro v; rw [hlam_eq, hlamt_eq]
    exact (summable_norm_scaledALeft_mul_scaledFLeft hT hb ha₁ ha₂ hd₁ P v hx).of_norm
  have hscaled := mainEq_3_5_of_unscaled Ltilde L P.rho P.rhot P.Mseq P.Mtseq P.theta
    P.theta_pos x h1 h2 h3 u
  rwa [hlam_eq, hlamt_eq] at hscaled

/-- Kernel identity `(3.6)` on `x ∈ [0, b]` in both operator orders:
`A(u, w, x) - A~(u, w, x) + ∑' v, A~(u, v, x) A(v, w, x) = 0` and
`A(u, w, x) - A~(u, w, x) + ∑' v, A(u, v, x) A~(v, w, x) = 0`. -/
theorem mainEq_identity_3_6 {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (P : SpectralPairing L Ltilde) {x : ℝ} (hx : x ∈ Icc 0 L.b)
    (u w : SpectralMapIdx) :
    (scaledALeft L P.lam P.lamt P.Mseq P.Mtseq
        (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u w x -
      scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq
        (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u w x +
      ∑' v : SpectralMapIdx,
        scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq
            (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x *
          scaledALeft L P.lam P.lamt P.Mseq P.Mtseq
            (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta v w x = 0) ∧
    (scaledALeft L P.lam P.lamt P.Mseq P.Mtseq
        (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u w x -
      scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq
        (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u w x +
      ∑' v : SpectralMapIdx,
        scaledALeft L P.lam P.lamt P.Mseq P.Mtseq
            (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x *
          scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq
            (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta v w x = 0) := by
  have hx' : x ∈ Icc 0 Ltilde.b := hb ▸ hx
  have hlam_eq : (fun j ↦ P.rho j ^ 2) = P.lam := funext P.rho_sq
  have hlamt_eq : (fun j ↦ P.rhot j ^ 2) = P.lamt := funext P.rhot_sq
  have hK : ∃ ξ, HasMainEqKernelBound ξ (fun u v ↦ scaledALeft L P.lam P.lamt P.Mseq P.Mtseq
      (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x) :=
    ⟨_, hasMainEqKernelBound_scaledALeft hT hb ha₁ ha₂ hd₁ rfl rfl P x hx⟩
  have hKt : ∃ ξ, HasMainEqKernelBound ξ (fun u v ↦ scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq
      (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x) :=
    ⟨_, hasMainEqKernelBound_scaledALeft hT hb ha₁ ha₂ hd₁ hb.symm ha₁.symm P x hx'⟩
  have hleft := mainEq_3_6_of_unscaled Ltilde L P.rho P.rhot P.Mseq P.Mtseq P.theta P.theta_pos x
    (fun n' i' m' s' ↦ by
      rw [hlam_eq, hlamt_eq]
      exact unscaled_mainEq_3_6_left hT hb ha₁ ha₂ hd₁ hsimple hsimple_tilde P n' i' m' s' hx)
    (fun n' i' m' s' ↦ by
      rw [hlam_eq, hlamt_eq]
      exact summable_unscaled_kernelB_product (L₁ := Ltilde) (L₂ := L)
        hT hb ha₁ ha₂ hd₁ hb.symm ha₁.symm rfl rfl P n' i' m' s' hx)
    (fun a b ↦ by
      rw [hlam_eq, hlamt_eq]
      exact (summable_norm_matrix_mul hKt hK a b).of_norm)
    u w
  have hright := mainEq_3_6_swap_of_unscaled L Ltilde P.rho P.rhot P.Mseq P.Mtseq P.theta
    P.theta_pos x
    (fun n' i' m' s' ↦ by
      rw [hlam_eq, hlamt_eq]
      exact unscaled_mainEq_3_6_swap hT hb ha₁ ha₂ hd₁ hsimple hsimple_tilde P n' i' m' s' hx)
    (fun n' i' m' s' ↦ by
      rw [hlam_eq, hlamt_eq]
      exact summable_unscaled_kernelB_product (L₁ := L) (L₂ := Ltilde)
        hT hb ha₁ ha₂ hd₁ rfl rfl hb.symm ha₁.symm P n' i' m' s' hx)
    (fun a b ↦ by
      rw [hlam_eq, hlamt_eq]
      exact (summable_norm_matrix_mul hK hKt a b).of_norm)
    u w
  rw [hlam_eq, hlamt_eq] at hleft hright
  exact ⟨hleft, hright⟩

/-- The bounded sequence vector `f(·, x) ∈ BoundedSeqV` for `L₀ ∈ {L, Ltilde}` on `[0, L₀.b]`. -/
def mainEqVecFLeft {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (L₀ : JumpSturmLiouville) [IsRegularJumpSL L₀]
    (hb₀ : L₀.b = L.b) (ha₁₀ : L₀.a₁ = L.a₁)
    (P : SpectralPairing L Ltilde) {x : ℝ} (hx : x ∈ Icc 0 L₀.b) : BoundedSeqV :=
  ⟨fun u ↦ scaledFLeft L₀ P.lam P.lamt (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u x,
   show Memℓp (fun u ↦ scaledFLeft L₀ P.lam P.lamt
      (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u x) ⊤ by
     rw [memℓp_infty_iff]
     rcases scaledFLeft_uniform_bound (L := L) (Ltilde := Ltilde) (L₀ := L₀)
       hT hb ha₁ ha₂ hd₁ hb₀ ha₁₀ P with ⟨C, _, hC⟩
     refine ⟨C, ?_⟩
     rintro _ ⟨u, rfl⟩
     exact hC u x hx⟩

@[simp] theorem mainEqVecFLeft_apply {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (L₀ : JumpSturmLiouville) [IsRegularJumpSL L₀]
    (hb₀ : L₀.b = L.b) (ha₁₀ : L₀.a₁ = L.a₁)
    (P : SpectralPairing L Ltilde) {x : ℝ} (hx : x ∈ Icc 0 L₀.b) (u : SpectralMapIdx) :
    (mainEqVecFLeft hT hb ha₁ ha₂ hd₁ L₀ hb₀ ha₁₀ P hx) u =
      scaledFLeft L₀ P.lam P.lamt
        (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u x := by
  unfold mainEqVecFLeft; rfl

/-- The continuous linear operator `I + A~(x)` on `BoundedSeqV` for `x ∈ [0, Ltilde.b]`. -/
def mainEqOpLeft {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) {x : ℝ} (hx : x ∈ Icc 0 Ltilde.b) :
    BoundedSeqV →L[ℂ] BoundedSeqV :=
  ContinuousLinearMap.id ℂ BoundedSeqV +
    seqMatrixCLM (fun u v ↦ scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq
      (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x)
      ⟨_, hasMainEqKernelBound_scaledALeft hT hb ha₁ ha₂ hd₁ hb.symm ha₁.symm P x hx⟩

theorem mainEqOpLeft_def {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) {x : ℝ} (hx : x ∈ Icc 0 Ltilde.b) :
    mainEqOpLeft hT hb ha₁ ha₂ hd₁ P hx =
      ContinuousLinearMap.id ℂ BoundedSeqV +
        seqMatrixCLM (fun u v ↦ scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq
          (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x)
          ⟨_, hasMainEqKernelBound_scaledALeft hT hb ha₁ ha₂ hd₁ hb.symm ha₁.symm P x hx⟩ := by
  unfold mainEqOpLeft; rfl

@[simp] theorem mainEqOpLeft_apply {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) {x : ℝ} (hx : x ∈ Icc 0 Ltilde.b)
    (χ : BoundedSeqV) (u : SpectralMapIdx) :
    (mainEqOpLeft hT hb ha₁ ha₂ hd₁ P hx χ) u =
      χ u + ∑' v : SpectralMapIdx, scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq
        (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x * χ v := by
  simp [mainEqOpLeft, seqMatrixCLM_apply]

/-- The inverse continuous linear operator `I - A(x)` on `BoundedSeqV` for `x ∈ [0, L.b]`. -/
def mainEqOpInvLeft {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    BoundedSeqV →L[ℂ] BoundedSeqV :=
  ContinuousLinearMap.id ℂ BoundedSeqV -
    seqMatrixCLM (fun u v ↦ scaledALeft L P.lam P.lamt P.Mseq P.Mtseq
      (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x)
      ⟨_, hasMainEqKernelBound_scaledALeft hT hb ha₁ ha₂ hd₁ rfl rfl P x hx⟩

theorem mainEqOpInvLeft_def {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    mainEqOpInvLeft hT hb ha₁ ha₂ hd₁ P hx =
      ContinuousLinearMap.id ℂ BoundedSeqV -
        seqMatrixCLM (fun u v ↦ scaledALeft L P.lam P.lamt P.Mseq P.Mtseq
          (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x)
          ⟨_, hasMainEqKernelBound_scaledALeft hT hb ha₁ ha₂ hd₁ rfl rfl P x hx⟩ := by
  unfold mainEqOpInvLeft; rfl

@[simp] theorem mainEqOpInvLeft_apply {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) {x : ℝ} (hx : x ∈ Icc 0 L.b)
    (χ : BoundedSeqV) (u : SpectralMapIdx) :
    (mainEqOpInvLeft hT hb ha₁ ha₂ hd₁ P hx χ) u =
      χ u - ∑' v : SpectralMapIdx, scaledALeft L P.lam P.lamt P.Mseq P.Mtseq
        (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x * χ v := by
  simp [mainEqOpInvLeft, seqMatrixCLM_apply]

/-- For each `x ∈ [0, b]`, `I + A~(x)` and `I - A(x)` are mutual continuous linear inverses on
`BoundedSeqV`, and `(I + A~(x)) f = f~(x)` has a unique solution in `BoundedSeqV`, equal to
`mainEqVecFLeft ... L ... P hx`. -/
theorem mainEq_clm_inverse_and_unique_solution {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (P : SpectralPairing L Ltilde) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    have hx' : x ∈ Icc 0 Ltilde.b := hb ▸ hx
    (mainEqOpLeft hT hb ha₁ ha₂ hd₁ P hx').comp (mainEqOpInvLeft hT hb ha₁ ha₂ hd₁ P hx) =
        ContinuousLinearMap.id ℂ BoundedSeqV ∧
      (mainEqOpInvLeft hT hb ha₁ ha₂ hd₁ P hx).comp (mainEqOpLeft hT hb ha₁ ha₂ hd₁ P hx') =
        ContinuousLinearMap.id ℂ BoundedSeqV ∧
      (∃! f : BoundedSeqV,
        mainEqOpLeft hT hb ha₁ ha₂ hd₁ P hx' f =
          mainEqVecFLeft hT hb ha₁ ha₂ hd₁ Ltilde hb.symm ha₁.symm P hx') ∧
      mainEqOpLeft hT hb ha₁ ha₂ hd₁ P hx'
          (mainEqVecFLeft hT hb ha₁ ha₂ hd₁ L rfl rfl P hx) =
        mainEqVecFLeft hT hb ha₁ ha₂ hd₁ Ltilde hb.symm ha₁.symm P hx' ∧
      (∀ f : BoundedSeqV,
        mainEqOpLeft hT hb ha₁ ha₂ hd₁ P hx' f =
          mainEqVecFLeft hT hb ha₁ ha₂ hd₁ Ltilde hb.symm ha₁.symm P hx' →
        f = mainEqVecFLeft hT hb ha₁ ha₂ hd₁ L rfl rfl P hx) := by
  intro hx'
  have hK : ∃ ξ, HasMainEqKernelBound ξ (fun u v ↦ scaledALeft L P.lam P.lamt P.Mseq P.Mtseq
      (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x) :=
    ⟨_, hasMainEqKernelBound_scaledALeft hT hb ha₁ ha₂ hd₁ rfl rfl P x hx⟩
  have hKt : ∃ ξ, HasMainEqKernelBound ξ (fun u v ↦ scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq
      (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x) :=
    ⟨_, hasMainEqKernelBound_scaledALeft hT hb ha₁ ha₂ hd₁ hb.symm ha₁.symm P x hx'⟩
  have h36 := mainEq_identity_3_6 hT hb ha₁ ha₂ hd₁ hsimple hsimple_tilde P hx
  have hinv := id_add_seqMatrixCLM_comp_id_sub hKt hK
    (fun u w ↦ (h36 u w).1) (fun u w ↦ (h36 u w).2)
  have huniq := existsUnique_mainEq_solution hKt hK
    (fun u w ↦ (h36 u w).1) (fun u w ↦ (h36 u w).2)
    (mainEqVecFLeft hT hb ha₁ ha₂ hd₁ Ltilde hb.symm ha₁.symm P hx')
  have hsol :
      mainEqOpLeft hT hb ha₁ ha₂ hd₁ P hx'
          (mainEqVecFLeft hT hb ha₁ ha₂ hd₁ L rfl rfl P hx) =
        mainEqVecFLeft hT hb ha₁ ha₂ hd₁ Ltilde hb.symm ha₁.symm P hx' := by
    ext u
    rw [mainEqOpLeft_apply, mainEqVecFLeft_apply, mainEqVecFLeft_apply]
    exact (theorem_3_2 hT hb ha₁ ha₂ hd₁ hsimple hsimple_tilde P u hx).2.symm
  refine ⟨hinv.1, hinv.2, ?_, hsol, fun f hf ↦ ?_⟩
  · simpa [mainEqOpLeft] using huniq
  · rcases huniq with ⟨f₀, _, hf₀⟩
    exact (hf₀ f (by simpa [mainEqOpLeft] using hf)).trans
      (hf₀ _ (by simpa [mainEqOpLeft] using hsol)).symm

end
end

end Papers.arxiv_2402_05697
