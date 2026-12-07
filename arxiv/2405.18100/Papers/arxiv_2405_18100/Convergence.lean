module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onno Eberhard, Claire Vernade, Michael
   Muehlebach, "A Pontryagin Perspective on Reinforcement Learning", arXiv:2405.18100 (v3),
   https://arxiv.org/abs/2405.18100v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18100.Defs

/-!
# Convergence Analysis of Open-Loop Reinforcement Learning

Formalization of the convergence theorem for open-loop reinforcement learning with approximate
backward passes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_18100.abs_inner_le_of_norm_le`: Cauchy-Schwarz inner product bound
  $|\langle x, y \rangle| \le \alpha \|y\|^2$ from $\|x\| \le \alpha \|y\|$.
- `Papers.arxiv_2405_18100.norm_toEuclideanLin_le_smax_mul`,
  `Papers.arxiv_2405_18100.smin_mul_norm_le_norm_toEuclideanLin`,
  `Papers.arxiv_2405_18100.norm_toEuclideanLin_le_of_smax_mul_le_smin_mul`: singular-value
  operator norm bounds $\|Ax\| \le \bar\sigma(A)\|x\|$, $\underaccent{\bar}{\sigma}(A)\|x\| \le
  \|Ax\|$, and $\|Ax\| \le \|By\|$.
- `Papers.arxiv_2405_18100.costate_error_bound`,
  `Papers.arxiv_2405_18100.costate_succ_error_bound`: backward-pass costate error recursion
  and its $s = 1$ specialization.
- `Papers.arxiv_2405_18100.approxGrad_inner_ge_and_norm_le`: alignment and norm bounds
  $\langle g_t, \nabla J_t \rangle \ge \mu \|\nabla J_t\|^2$ and $\|g_t\| \le \nu \|\nabla J_t\|$.
- `Papers.arxiv_2405_18100.smoothObjective_ascent_step`,
  `Papers.arxiv_2405_18100.cesaro_sum_grad_norm_sq_le`,
  `Papers.arxiv_2405_18100.cesaro_grad_norm_sq_le`: one-step ascent bound and $O(1/N)$
  Cesaro stationarity convergence of approximate Pontryagin gradient ascent.
- `Papers.arxiv_2405_18100.pendulumRunningReward`,
  `Papers.arxiv_2405_18100.pendulumTerminalReward`: inverted pendulum swing-up task reward
  specification.

## Source correspondence

- `main.tex` (`arXiv:2405.18100v3`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18100

open scoped InnerProductSpace
open Matrix

/-- Lemma 1: if $\|x\| \le \alpha \|y\|$ in a real inner product space,
then $|\langle x, y \rangle| \le \alpha \|y\|^2$. -/
theorem abs_inner_le_of_norm_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} {α : ℝ} (h : ‖x‖ ≤ α * ‖y‖) :
    |⟪x, y⟫_ℝ| ≤ α * ‖y‖ ^ 2 := by
  calc |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
    _ ≤ (α * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right h (norm_nonneg y)
    _ = α * ‖y‖ ^ 2 := by ring

/-- Upper singular-value bound: $\|A x\| \le \bar\sigma(A) \|x\|$. -/
theorem norm_toEuclideanLin_le_smax_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ≤ smax A * ‖x‖ := by
  rw [smax_eq_spectralNorm]
  exact Matrix.norm_toEuclideanLin_le_spectralNorm A x

/-- Lower singular-value bound:
$\underaccent{\bar}{\sigma}(A) \|x\| \le \|A x\|$. -/
theorem smin_mul_norm_le_norm_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    smin A * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  rw [smin_def]
  exact Matrix.minSingularValue_mul_norm_le A x

/-- Lemma 2: if $\bar\sigma(A) \|x\| \le \underaccent{\bar}{\sigma}(B) \|y\|$
for real $m \times n$ matrices $A, B$, then $\|A x\| \le \|B y\|$. -/
theorem norm_toEuclideanLin_le_of_smax_mul_le_smin_mul {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : smax A * ‖x‖ ≤ smin B * ‖y‖) :
    ‖A.toEuclideanLin x‖ ≤ ‖B.toEuclideanLin y‖ :=
  (norm_toEuclideanLin_le_smax_mul A x).trans
    (h.trans (smin_mul_norm_le_norm_toEuclideanLin B y))

private theorem gradMap_const_zero {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    gradMap (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) y = 0 := by
  simp [gradMap_def, gradient]

private theorem exactCostate_castSucc_of_zeroRunningReward {T D K : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D)}
    {r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ}
    {rT : EuclideanSpace ℝ (Fin D) → ℝ}
    (hr : ZeroRunningReward r) (u : ActionTraj T K) (t : Fin T) :
    exactCostate x₀ f r rT u t.castSucc =
      (jacobianTranspose (fun z ↦ f z (u t)) (rollout x₀ f u t.castSucc)).toEuclideanLin
        (exactCostate x₀ f r rT u t.succ) := by
  have hr0 : (fun z ↦ r z (u t)) = fun _ ↦ (0 : ℝ) :=
    funext fun z ↦ (zeroRunningReward_iff r).mp hr z (u t)
  rw [exactCostate_castSucc, hr0, gradMap_const_zero, zero_add]

private theorem approxCostate_castSucc_of_zeroRunningReward {T D K : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D)}
    {r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ}
    {rT : EuclideanSpace ℝ (Fin D) → ℝ}
    (hr : ZeroRunningReward r) (A : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (u : ActionTraj T K) (t : Fin T) :
    approxCostate x₀ f r rT A u t.castSucc =
      (A t).toEuclideanLin (approxCostate x₀ f r rT A u t.succ) := by
  have hr0 : (fun z ↦ r z (u t)) = fun _ ↦ (0 : ℝ) :=
    funext fun z ↦ (zeroRunningReward_iff r).mp hr z (u t)
  rw [approxCostate_castSucc, hr0, gradMap_const_zero, zero_add]

private theorem pontryaginActionGrad_of_zeroRunningReward {T D K : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D)}
    {r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ}
    {rT : EuclideanSpace ℝ (Fin D) → ℝ}
    (hr : ZeroRunningReward r) (u : ActionTraj T K) (t : Fin T) :
    pontryaginActionGrad x₀ f r rT u t =
      (jacobianTranspose (fun v ↦ f (rollout x₀ f u t.castSucc) v) (u t)).toEuclideanLin
        (exactCostate x₀ f r rT u t.succ) := by
  have hr0 : (fun v ↦ r (rollout x₀ f u t.castSucc) v) = fun _ ↦ (0 : ℝ) :=
    funext fun v ↦ (zeroRunningReward_iff r).mp hr _ v
  rw [pontryaginActionGrad_def, hr0, gradMap_const_zero, zero_add]

private theorem approxGrad_of_zeroRunningReward {T D K : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D)}
    {r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ}
    {rT : EuclideanSpace ℝ (Fin D) → ℝ}
    (hr : ZeroRunningReward r) (A : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (B : Fin T → Matrix (Fin K) (Fin D) ℝ) (u : ActionTraj T K) (t : Fin T) :
    approxGrad x₀ f r rT A B u t =
      (B t).toEuclideanLin (approxCostate x₀ f r rT A u t.succ) := by
  have hr0 : (fun v ↦ r (rollout x₀ f u t.castSucc) v) = fun _ ↦ (0 : ℝ) :=
    funext fun v ↦ (zeroRunningReward_iff r).mp hr _ v
  rw [approxGrad_def, hr0, gradMap_const_zero, zero_add]

/-- Costate error recursion (`\label{eq:delta}`, Eq. 10): for all $t \in [T-1]_0$ and
$1 \le s \le T - t$,
$$\|\tilde\lambda_{t+s} - \lambda_{t+s}\| \le \frac{\gamma}{3^{s-1}} \kappa^{-1}(\nabla_u f_t)
\left(\prod_{i=1}^{s-1} \kappa^{-1}(\nabla_x f_{t+i})\right) \|\lambda_{t+s}\|.$$ -/
theorem costate_error_bound {T D K : ℕ} {x₀ : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D)}
    {r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ}
    {rT : EuclideanSpace ℝ (Fin D) → ℝ}
    {A : Fin T → Matrix (Fin D) (Fin D) ℝ}
    {B : Fin T → Matrix (Fin K) (Fin D) ℝ}
    {u : ActionTraj T K} {γ ζ : ℝ}
    (hr : ZeroRunningReward r) (herr : JacobianErrorBound x₀ f A B u γ ζ)
    (t : Fin T) (s : ℕ) (hs1 : 1 ≤ s) (hts : t.val + s ≤ T) :
    ‖approxCostate x₀ f r rT A u ⟨t.val + s, Nat.lt_succ_of_le hts⟩ -
      exactCostate x₀ f r rT u ⟨t.val + s, Nat.lt_succ_of_le hts⟩‖ ≤
      (γ / (3 : ℝ) ^ (s - 1)) *
        invCond (jacobianTranspose (fun v ↦ f (rollout x₀ f u t.castSucc) v) (u t)) *
        (∏ i ∈ (Finset.Ico 1 s).attach,
          invCond (jacobianTranspose
            (fun z ↦ f z (u ⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩))
            (rollout x₀ f u
              (⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩ : Fin T).castSucc))) *
        ‖exactCostate x₀ f r rT u ⟨t.val + s, Nat.lt_succ_of_le hts⟩‖ := by
  obtain ⟨hγ, hζ, hγζ, hAx, _⟩ := (jacobianErrorBound_iff x₀ f A B u γ ζ).mp herr
  have hγ_lt_one : γ < 1 := by nlinarith
  set dfx : Fin T → Matrix (Fin D) (Fin D) ℝ := fun τ ↦
    jacobianTranspose (fun z ↦ f z (u τ)) (rollout x₀ f u τ.castSucc)
  set dfu : Matrix (Fin K) (Fin D) ℝ :=
    jacobianTranspose (fun v ↦ f (rollout x₀ f u t.castSucc) v) (u t)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, T - t.val - s = m := ⟨_, rfl⟩
  induction m generalizing s with
  | zero =>
    have hlast : (⟨t.val + s, Nat.lt_succ_of_le hts⟩ : Fin (T + 1)) = Fin.last T :=
      Fin.ext (by simp [Fin.last]; omega)
    rw [hlast, approxCostate_last, exactCostate_last, sub_self, norm_zero]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (invCond_nonneg dfu))
        (Finset.prod_nonneg fun i _ ↦ invCond_nonneg _))
      (norm_nonneg _)
  | succ m ih =>
    have hts_lt : t.val + s < T := by omega
    have hih := ih (s + 1) (by omega) (by omega) (by omega)
    let ts : Fin T := ⟨t.val + s, hts_lt⟩
    have hsucc : (⟨t.val + (s + 1), by omega⟩ : Fin (T + 1)) = ts.succ := by
      ext; simp [ts]; omega
    rw [hsucc] at hih
    change ‖approxCostate x₀ f r rT A u ts.castSucc - exactCostate x₀ f r rT u ts.castSucc‖ ≤ _
    set lamSucc := exactCostate x₀ f r rT u ts.succ
    set deltaSucc := approxCostate x₀ f r rT A u ts.succ - lamSucc
    set eps := A ts - dfx ts
    have hlam : exactCostate x₀ f r rT u ts.castSucc = (dfx ts).toEuclideanLin lamSucc :=
      exactCostate_castSucc_of_zeroRunningReward hr u ts
    have htilde : approxCostate x₀ f r rT A u ts.castSucc =
        (A ts).toEuclideanLin (approxCostate x₀ f r rT A u ts.succ) :=
      approxCostate_castSucc_of_zeroRunningReward hr A u ts
    have hdecomp :
        approxCostate x₀ f r rT A u ts.castSucc - exactCostate x₀ f r rT u ts.castSucc =
          eps.toEuclideanLin lamSucc + (dfx ts).toEuclideanLin deltaSucc +
            eps.toEuclideanLin deltaSucc := by
      rw [htilde, hlam]
      have hA : A ts = dfx ts + eps := by simp [eps]
      have hT : approxCostate x₀ f r rT A u ts.succ = lamSucc + deltaSucc := by simp [deltaSucc]
      rw [hA, hT, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
      abel
    set C : ℝ :=
      (γ / (3 : ℝ) ^ s) * invCond dfu *
        (∏ i ∈ (Finset.Ico 1 s).attach,
          invCond (dfx ⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩))
    have hC_nonneg : 0 ≤ C :=
      mul_nonneg (mul_nonneg (by positivity) (invCond_nonneg dfu))
        (Finset.prod_nonneg fun i _ ↦ invCond_nonneg _)
    have hC_le_one : C ≤ 1 := by
      have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      have hγ3 : γ / (3 : ℝ) ^ s ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hprod :
          0 ≤ (∏ i ∈ (Finset.Ico 1 s).attach,
            invCond (dfx ⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩)) ∧
          (∏ i ∈ (Finset.Ico 1 s).attach,
            invCond (dfx ⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩)) ≤ 1 := by
        refine Finset.prod_induction _ (fun x ↦ 0 ≤ x ∧ x ≤ 1) ?_ ⟨zero_le_one, le_rfl⟩ ?_
        · rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
          refine ⟨mul_nonneg ha0 hb0, ?_⟩
          calc a * b ≤ 1 * 1 := mul_le_mul ha1 hb1 hb0 zero_le_one
            _ = 1 := one_mul 1
        · intro i _
          exact ⟨invCond_nonneg _, invCond_le_one _⟩
      calc C ≤ (1 * 1) * 1 :=
            mul_le_mul (mul_le_mul hγ3 (invCond_le_one dfu) (invCond_nonneg dfu) zero_le_one)
              hprod.2 hprod.1 (mul_nonneg zero_le_one zero_le_one)
        _ = 1 := by ring
    have hAx_ts : smax eps ≤ C * smin (dfx ts) := hAx t s hs1 hts_lt
    have ha_prime : ‖eps.toEuclideanLin lamSucc‖ ≤ C * ‖exactCostate x₀ f r rT u ts.castSucc‖ := by
      have h1 : smax eps * ‖lamSucc‖ ≤ smin (dfx ts) * ‖C • lamSucc‖ := by
        rw [norm_smul, Real.norm_of_nonneg hC_nonneg]
        calc smax eps * ‖lamSucc‖ ≤ (C * smin (dfx ts)) * ‖lamSucc‖ :=
              mul_le_mul_of_nonneg_right hAx_ts (norm_nonneg _)
          _ = smin (dfx ts) * (C * ‖lamSucc‖) := by ring
      have h2 := norm_toEuclideanLin_le_of_smax_mul_le_smin_mul h1
      rwa [map_smul, norm_smul, Real.norm_of_nonneg hC_nonneg, ← hlam] at h2
    have hprod_succ :
        (∏ i ∈ (Finset.Ico 1 (s + 1)).attach,
          invCond (dfx ⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩)) =
        invCond (dfx ts) *
          (∏ i ∈ (Finset.Ico 1 s).attach,
            invCond (dfx ⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩)) := by
      have hIco : Finset.Ico 1 (s + 1) = insert s (Finset.Ico 1 s) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      calc (∏ i ∈ (Finset.Ico 1 (s + 1)).attach,
              invCond (dfx ⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩))
          = ∏ i ∈ Finset.Ico 1 (s + 1),
              if hi : t.val + i < T then invCond (dfx ⟨t.val + i, hi⟩) else 0 := by
            rw [← Finset.prod_attach (Finset.Ico 1 (s + 1))]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hi : t.val + i.1 < T := by have := (Finset.mem_Ico.mp i.2).2; omega
            simp [hi]
        _ = (if hi : t.val + s < T then invCond (dfx ⟨t.val + s, hi⟩) else 0) *
              ∏ i ∈ Finset.Ico 1 s,
                if hi : t.val + i < T then invCond (dfx ⟨t.val + i, hi⟩) else 0 := by
            rw [hIco, Finset.prod_insert (by simp)]
        _ = invCond (dfx ts) *
              (∏ i ∈ (Finset.Ico 1 s).attach,
                invCond (dfx ⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩)) := by
            simp only [hts_lt, ↓reduceDIte, ts]
            congr 1
            rw [← Finset.prod_attach (Finset.Ico 1 s)]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hi : t.val + i.1 < T := by have := (Finset.mem_Ico.mp i.2).2; omega
            simp [hi]
    have hdelta_bound : ‖deltaSucc‖ ≤ C * invCond (dfx ts) * ‖lamSucc‖ := by
      have hih' := hih
      simp only [Nat.add_sub_cancel] at hih'
      rw [hprod_succ] at hih'
      calc ‖deltaSucc‖ ≤ (γ / (3 : ℝ) ^ s) * invCond dfu *
              (invCond (dfx ts) *
                (∏ i ∈ (Finset.Ico 1 s).attach,
                  invCond (dfx ⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩))) *
              ‖lamSucc‖ := hih'
        _ = C * invCond (dfx ts) * ‖lamSucc‖ := by dsimp [C]; ring
    have hsmax_delta : smax (dfx ts) * ‖deltaSucc‖ ≤ smin (dfx ts) * ‖C • lamSucc‖ := by
      rw [norm_smul, Real.norm_of_nonneg hC_nonneg]
      calc smax (dfx ts) * ‖deltaSucc‖
          ≤ smax (dfx ts) * (C * invCond (dfx ts) * ‖lamSucc‖) :=
            mul_le_mul_of_nonneg_left hdelta_bound (smax_nonneg _)
        _ = C * (invCond (dfx ts) * smax (dfx ts)) * ‖lamSucc‖ := by ring
        _ = smin (dfx ts) * (C * ‖lamSucc‖) := by rw [invCond_mul_smax]; ring
    have hb_prime :
        ‖(dfx ts).toEuclideanLin deltaSucc‖ ≤ C * ‖exactCostate x₀ f r rT u ts.castSucc‖ := by
      have h2 := norm_toEuclideanLin_le_of_smax_mul_le_smin_mul hsmax_delta
      rwa [map_smul, norm_smul, Real.norm_of_nonneg hC_nonneg, ← hlam] at h2
    have hc_prime :
        ‖eps.toEuclideanLin deltaSucc‖ ≤ C * ‖exactCostate x₀ f r rT u ts.castSucc‖ := by
      have heps_le : smax eps ≤ smax (dfx ts) := by
        calc smax eps ≤ C * smin (dfx ts) := hAx_ts
          _ ≤ 1 * smin (dfx ts) := mul_le_mul_of_nonneg_right hC_le_one (smin_nonneg _)
          _ = smin (dfx ts) := one_mul _
          _ ≤ smax (dfx ts) := smin_le_smax _
      have h1 : smax eps * ‖deltaSucc‖ ≤ smin (dfx ts) * ‖C • lamSucc‖ :=
        (mul_le_mul_of_nonneg_right heps_le (norm_nonneg _)).trans hsmax_delta
      have h2 := norm_toEuclideanLin_le_of_smax_mul_le_smin_mul h1
      rwa [map_smul, norm_smul, Real.norm_of_nonneg hC_nonneg, ← hlam] at h2
    have h3C : 3 * C =
        (γ / (3 : ℝ) ^ (s - 1)) * invCond dfu *
          (∏ i ∈ (Finset.Ico 1 s).attach,
            invCond (dfx ⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩)) := by
      dsimp [C]
      have hpow_s : (3 : ℝ) ^ s = (3 : ℝ) ^ (s - 1) * 3 := by
        conv_lhs => rw [← Nat.sub_add_cancel hs1, pow_succ]
      rw [hpow_s]; field_simp
    rw [hdecomp]
    calc ‖eps.toEuclideanLin lamSucc + (dfx ts).toEuclideanLin deltaSucc +
            eps.toEuclideanLin deltaSucc‖
        ≤ ‖eps.toEuclideanLin lamSucc + (dfx ts).toEuclideanLin deltaSucc‖ +
            ‖eps.toEuclideanLin deltaSucc‖ := norm_add_le _ _
      _ ≤ ‖eps.toEuclideanLin lamSucc‖ + ‖(dfx ts).toEuclideanLin deltaSucc‖ +
            ‖eps.toEuclideanLin deltaSucc‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 3 * C * ‖exactCostate x₀ f r rT u ts.castSucc‖ := by linarith
      _ = (γ / (3 : ℝ) ^ (s - 1)) * invCond dfu *
            (∏ i ∈ (Finset.Ico 1 s).attach,
              invCond (dfx ⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩)) *
            ‖exactCostate x₀ f r rT u ts.castSucc‖ := by rw [h3C]

/-- Specialization of the costate error recursion at $s = 1$:
$\|\tilde\lambda_{t+1} - \lambda_{t+1}\| \le \gamma \kappa^{-1}(\nabla_u f_t) \|\lambda_{t+1}\|$.
-/
theorem costate_succ_error_bound {T D K : ℕ} {x₀ : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D)}
    {r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ}
    {rT : EuclideanSpace ℝ (Fin D) → ℝ}
    {A : Fin T → Matrix (Fin D) (Fin D) ℝ}
    {B : Fin T → Matrix (Fin K) (Fin D) ℝ}
    {u : ActionTraj T K} {γ ζ : ℝ}
    (hr : ZeroRunningReward r) (herr : JacobianErrorBound x₀ f A B u γ ζ) (t : Fin T) :
    ‖approxCostate x₀ f r rT A u t.succ - exactCostate x₀ f r rT u t.succ‖ ≤
      γ * invCond (jacobianTranspose (fun v ↦ f (rollout x₀ f u t.castSucc) v) (u t)) *
        ‖exactCostate x₀ f r rT u t.succ‖ := by
  have h := costate_error_bound (rT := rT) hr herr t 1 le_rfl (Nat.succ_le_of_lt t.isLt)
  have hIco : (Finset.Ico 1 1).attach = ∅ := by simp
  simp only [Nat.sub_self, pow_zero, div_one, hIco, Finset.prod_empty, mul_one] at h
  exact h

/-- Approximate gradient alignment and norm bounds: under
`ZeroRunningReward` and `JacobianErrorBound`, the approximate gradient $g_t$ satisfies
$\langle g_t, \nabla J_t \rangle \ge \mu \|\nabla J_t\|^2$ and $\|g_t\| \le \nu \|\nabla J_t\|$
with $\mu = 1 - \gamma - \zeta - \gamma\zeta$ and $\nu = 1 + \gamma + \zeta + \gamma\zeta$. -/
theorem approxGrad_inner_ge_and_norm_le {T D K : ℕ} {x₀ : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D)}
    {r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ}
    {rT : EuclideanSpace ℝ (Fin D) → ℝ}
    {A : Fin T → Matrix (Fin D) (Fin D) ℝ}
    {B : Fin T → Matrix (Fin K) (Fin D) ℝ}
    {u : ActionTraj T K} {γ ζ : ℝ}
    (hr : ZeroRunningReward r) (herr : JacobianErrorBound x₀ f A B u γ ζ) (t : Fin T) :
    let μ := 1 - γ - ζ - γ * ζ
    let ν := 1 + γ + ζ + γ * ζ
    μ * ‖pontryaginActionGrad x₀ f r rT u t‖ ^ 2 ≤
      ⟪approxGrad x₀ f r rT A B u t, pontryaginActionGrad x₀ f r rT u t⟫_ℝ ∧
    ‖approxGrad x₀ f r rT A B u t‖ ≤ ν * ‖pontryaginActionGrad x₀ f r rT u t‖ := by
  obtain ⟨hγ, hζ, _, _, hBu⟩ := (jacobianErrorBound_iff x₀ f A B u γ ζ).mp herr
  set dfu : Matrix (Fin K) (Fin D) ℝ :=
    jacobianTranspose (fun v ↦ f (rollout x₀ f u t.castSucc) v) (u t)
  set eps' : Matrix (Fin K) (Fin D) ℝ := B t - dfu
  set lam : EuclideanSpace ℝ (Fin D) := exactCostate x₀ f r rT u t.succ
  set delta : EuclideanSpace ℝ (Fin D) := approxCostate x₀ f r rT A u t.succ - lam
  have hgrad : pontryaginActionGrad x₀ f r rT u t = dfu.toEuclideanLin lam :=
    pontryaginActionGrad_of_zeroRunningReward hr u t
  have happrox : approxGrad x₀ f r rT A B u t =
      (B t).toEuclideanLin (approxCostate x₀ f r rT A u t.succ) :=
    approxGrad_of_zeroRunningReward hr A B u t
  set gradJ := pontryaginActionGrad x₀ f r rT u t
  set v₁ := eps'.toEuclideanLin lam
  set v₂ := dfu.toEuclideanLin delta
  set v₃ := eps'.toEuclideanLin delta
  have hg_decomp : approxGrad x₀ f r rT A B u t = gradJ + v₁ + v₂ + v₃ := by
    rw [happrox, hgrad]
    have hB : B t = dfu + eps' := by simp [eps']
    have hL : approxCostate x₀ f r rT A u t.succ = lam + delta := by simp [delta]
    rw [hB, hL, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    abel
  have hv₁ : ‖v₁‖ ≤ ζ * ‖gradJ‖ := by
    have h1 : smax eps' * ‖lam‖ ≤ smin dfu * ‖ζ • lam‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hζ)]
      calc smax eps' * ‖lam‖ ≤ (ζ * smin dfu) * ‖lam‖ :=
            mul_le_mul_of_nonneg_right (hBu t) (norm_nonneg _)
        _ = smin dfu * (ζ * ‖lam‖) := by ring
    have h2 := norm_toEuclideanLin_le_of_smax_mul_le_smin_mul h1
    rwa [map_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hζ), ← hgrad] at h2
  have hdelta : ‖delta‖ ≤ γ * invCond dfu * ‖lam‖ :=
    costate_succ_error_bound hr herr t
  have hsmax_delta : smax dfu * ‖delta‖ ≤ smin dfu * ‖γ • lam‖ := by
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hγ)]
    calc smax dfu * ‖delta‖ ≤ smax dfu * (γ * invCond dfu * ‖lam‖) :=
          mul_le_mul_of_nonneg_left hdelta (smax_nonneg _)
      _ = γ * (invCond dfu * smax dfu) * ‖lam‖ := by ring
      _ = smin dfu * (γ * ‖lam‖) := by rw [invCond_mul_smax]; ring
  have hv₂ : ‖v₂‖ ≤ γ * ‖gradJ‖ := by
    have h2 := norm_toEuclideanLin_le_of_smax_mul_le_smin_mul hsmax_delta
    rwa [map_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hγ), ← hgrad] at h2
  have hv₃ : ‖v₃‖ ≤ (γ * ζ) * ‖gradJ‖ := by
    have heps'_le : smax eps' ≤ ζ * smax dfu :=
      (hBu t).trans (mul_le_mul_of_nonneg_left (smin_le_smax dfu) (le_of_lt hζ))
    have h1 : smax eps' * ‖delta‖ ≤ smin dfu * ‖(γ * ζ) • lam‖ := by
      have hmul : (γ * ζ) • lam = ζ • (γ • lam) := by rw [mul_comm, mul_smul]
      rw [hmul, norm_smul, Real.norm_of_nonneg (le_of_lt hζ)]
      calc smax eps' * ‖delta‖ ≤ (ζ * smax dfu) * ‖delta‖ :=
            mul_le_mul_of_nonneg_right heps'_le (norm_nonneg _)
        _ = ζ * (smax dfu * ‖delta‖) := by ring
        _ ≤ ζ * (smin dfu * ‖γ • lam‖) :=
            mul_le_mul_of_nonneg_left hsmax_delta (le_of_lt hζ)
        _ = smin dfu * (ζ * ‖γ • lam‖) := by ring
    have h2 := norm_toEuclideanLin_le_of_smax_mul_le_smin_mul h1
    rwa [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), ← hgrad] at h2
  refine ⟨?_, ?_⟩
  · have ha' : -(ζ * ‖gradJ‖ ^ 2) ≤ ⟪v₁, gradJ⟫_ℝ :=
      (neg_le_neg (abs_inner_le_of_norm_le hv₁)).trans (neg_abs_le _)
    have hb' : -(γ * ‖gradJ‖ ^ 2) ≤ ⟪v₂, gradJ⟫_ℝ :=
      (neg_le_neg (abs_inner_le_of_norm_le hv₂)).trans (neg_abs_le _)
    have hc' : -((γ * ζ) * ‖gradJ‖ ^ 2) ≤ ⟪v₃, gradJ⟫_ℝ :=
      (neg_le_neg (abs_inner_le_of_norm_le hv₃)).trans (neg_abs_le _)
    rw [hg_decomp, inner_add_left, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq]
    linarith
  · rw [hg_decomp]
    calc ‖gradJ + v₁ + v₂ + v₃‖ ≤ ‖gradJ + v₁ + v₂‖ + ‖v₃‖ := norm_add_le _ _
      _ ≤ ‖gradJ + v₁‖ + ‖v₂‖ + ‖v₃‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖gradJ‖ + ‖v₁‖ + ‖v₂‖ + ‖v₃‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (1 + γ + ζ + γ * ζ) * ‖gradJ‖ := by linarith

/-- One-step ascent inequality for an $L$-smooth total return objective:
$$J(u + \eta g) \ge J(u) + \eta \sum_{t=0}^{T-1} \langle g_t, \nabla_{u_t} J(u) \rangle
- \frac{1}{2} \eta^2 L \sum_{t=0}^{T-1} \|g_t\|^2.$$ -/
theorem smoothObjective_ascent_step {T D K : ℕ} {x₀ : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D)}
    {r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ}
    {rT : EuclideanSpace ℝ (Fin D) → ℝ} {L : ℝ}
    (hsmooth : SmoothObjective (T := T) x₀ f r rT L)
    (u g : ActionTraj T K) (η : ℝ) :
    totalReturn x₀ f r rT u +
      η * ∑ t : Fin T, ⟪g t, pontryaginActionGrad x₀ f r rT u t⟫_ℝ -
      (1 / 2) * η ^ 2 * L * ∑ t : Fin T, ‖g t‖ ^ 2 ≤
      totalReturn x₀ f r rT (fun t ↦ u t + η • g t) := by
  let uH : ActionTrajHilbert T K := WithLp.toLp 2 u
  let uNextH : ActionTrajHilbert T K := WithLp.toLp 2 (fun t ↦ u t + η • g t)
  have hlip :=
    ((smoothObjective_iff x₀ f r rT L).mp hsmooth).2.apply_le_add_inner_add_div_norm_sq uH uNextH
  have hdiff : uNextH - uH = WithLp.toLp 2 (fun t ↦ η • g t) := by
    ext t; simp [uH, uNextH]
  have hinner :
      ⟪WithLp.toLp 2 (fun t ↦ -pontryaginActionGrad x₀ f r rT (fun τ ↦ uH.ofLp τ) t),
        uNextH - uH⟫_ℝ =
      -(η * ∑ t : Fin T, ⟪g t, pontryaginActionGrad x₀ f r rT u t⟫_ℝ) := by
    rw [hdiff, PiLp.inner_apply]
    simp only [uH, inner_smul_right, inner_neg_left, real_inner_comm, mul_neg,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hnorm : ‖uNextH - uH‖ ^ 2 = η ^ 2 * ∑ t : Fin T, ‖g t‖ ^ 2 := by
    rw [hdiff, PiLp.norm_sq_eq_of_L2]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← Finset.mul_sum]
  simp only [uH, uNextH] at hlip
  rw [hinner, hnorm] at hlip
  linarith

/-- Telescoping sum bound for open-loop Pontryagin gradient ascent:
$$\sum_{k=0}^{N-1} \|\nabla_{u_t} J(u^{(k)})\|^2 \le
\frac{J^\star - J(u^{(0)})}{\alpha \eta}.$$ -/
theorem cesaro_sum_grad_norm_sq_le {T D K : ℕ} {x₀ : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D)}
    {r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ}
    {rT : EuclideanSpace ℝ (Fin D) → ℝ}
    {AEst : ℕ → Fin T → Matrix (Fin D) (Fin D) ℝ}
    {BEst : ℕ → Fin T → Matrix (Fin K) (Fin D) ℝ}
    {η : ℝ} {u₀ : ActionTraj T K} {γ ζ L : ℝ}
    (hr : ZeroRunningReward r)
    (herr : ∀ k : ℕ, JacobianErrorBound x₀ f (AEst k) (BEst k)
      (pontryaginIterates x₀ f r rT AEst BEst η u₀ k) γ ζ)
    (hsmooth : SmoothObjective (T := T) x₀ f r rT L)
    (hbdd : BddAbove (Set.range (totalReturn (T := T) x₀ f r rT)))
    (hη : 0 < η)
    (hα : 0 < (1 - γ - ζ - γ * ζ) - (1 / 2) * η * L * (1 + γ + ζ + γ * ζ) ^ 2)
    (N : ℕ) (t : Fin T) :
    let μ := 1 - γ - ζ - γ * ζ
    let ν := 1 + γ + ζ + γ * ζ
    let α := μ - (1 / 2) * η * L * ν ^ 2
    ∑ k ∈ Finset.range N,
      ‖pontryaginActionGrad x₀ f r rT
        (pontryaginIterates x₀ f r rT AEst BEst η u₀ k) t‖ ^ 2 ≤
      (sSup (Set.range (totalReturn (T := T) x₀ f r rT)) - totalReturn x₀ f r rT u₀) /
        (α * η) := by
  dsimp only
  set μ := 1 - γ - ζ - γ * ζ
  set ν := 1 + γ + ζ + γ * ζ
  set α := μ - (1 / 2) * η * L * ν ^ 2
  set uSeq := pontryaginIterates x₀ f r rT AEst BEst η u₀
  have hstep : ∀ k : ℕ,
      α * η * ‖pontryaginActionGrad x₀ f r rT (uSeq k) t‖ ^ 2 ≤
        totalReturn x₀ f r rT (uSeq (k + 1)) - totalReturn x₀ f r rT (uSeq k) := by
    intro k
    have hbig := fun τ : Fin T ↦ approxGrad_inner_ge_and_norm_le (rT := rT) hr (herr k) τ
    have hascent := smoothObjective_ascent_step hsmooth (uSeq k)
      (approxGrad x₀ f r rT (AEst k) (BEst k) (uSeq k)) η
    have hsum_inner :
        μ * ∑ τ : Fin T, ‖pontryaginActionGrad x₀ f r rT (uSeq k) τ‖ ^ 2 ≤
          ∑ τ : Fin T, ⟪approxGrad x₀ f r rT (AEst k) (BEst k) (uSeq k) τ,
            pontryaginActionGrad x₀ f r rT (uSeq k) τ⟫_ℝ := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun τ _ ↦ (hbig τ).1
    have hsum_norm :
        ∑ τ : Fin T, ‖approxGrad x₀ f r rT (AEst k) (BEst k) (uSeq k) τ‖ ^ 2 ≤
          ν ^ 2 * ∑ τ : Fin T, ‖pontryaginActionGrad x₀ f r rT (uSeq k) τ‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hbig τ).2 2
      linarith [show (ν * ‖pontryaginActionGrad x₀ f r rT (uSeq k) τ‖) ^ 2 =
        ν ^ 2 * ‖pontryaginActionGrad x₀ f r rT (uSeq k) τ‖ ^ 2 by ring]
    have hsingle :
        ‖pontryaginActionGrad x₀ f r rT (uSeq k) t‖ ^ 2 ≤
          ∑ τ : Fin T, ‖pontryaginActionGrad x₀ f r rT (uSeq k) τ‖ ^ 2 :=
      Finset.single_le_sum (f := fun τ : Fin T ↦ ‖pontryaginActionGrad x₀ f r rT (uSeq k) τ‖ ^ 2)
        (fun τ _ ↦ sq_nonneg _) (Finset.mem_univ t)
    have hL : 0 < L := ((smoothObjective_iff x₀ f r rT L).mp hsmooth).1
    have hcoeff : 0 ≤ (1 / 2) * η ^ 2 * L := by positivity
    have hsub1 := mul_le_mul_of_nonneg_left hsum_inner (le_of_lt hη)
    have hsub2 := mul_le_mul_of_nonneg_left hsum_norm hcoeff
    have h2 : α * η * ‖pontryaginActionGrad x₀ f r rT (uSeq k) t‖ ^ 2 ≤
        α * η * ∑ τ : Fin T, ‖pontryaginActionGrad x₀ f r rT (uSeq k) τ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsingle (by positivity)
    have h3 : α * η * ∑ τ : Fin T, ‖pontryaginActionGrad x₀ f r rT (uSeq k) τ‖ ^ 2 =
        η * (μ * ∑ τ : Fin T, ‖pontryaginActionGrad x₀ f r rT (uSeq k) τ‖ ^ 2) -
          (1 / 2) * η ^ 2 * L *
            (ν ^ 2 * ∑ τ : Fin T, ‖pontryaginActionGrad x₀ f r rT (uSeq k) τ‖ ^ 2) := by
      dsimp [α]; ring
    change _ ≤ totalReturn x₀ f r rT
      (fun τ ↦ uSeq k τ + η • approxGrad x₀ f r rT (AEst k) (BEst k) (uSeq k) τ) -
      totalReturn x₀ f r rT (uSeq k)
    linarith
  have hsum_step :
      (α * η) * ∑ k ∈ Finset.range N, ‖pontryaginActionGrad x₀ f r rT (uSeq k) t‖ ^ 2 ≤
        totalReturn x₀ f r rT (uSeq N) - totalReturn x₀ f r rT u₀ := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range N, α * η * ‖pontryaginActionGrad x₀ f r rT (uSeq k) t‖ ^ 2
        ≤ ∑ k ∈ Finset.range N,
            (totalReturn x₀ f r rT (uSeq (k + 1)) - totalReturn x₀ f r rT (uSeq k)) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = totalReturn x₀ f r rT (uSeq N) - totalReturn x₀ f r rT u₀ := by
          rw [Finset.sum_range_sub (fun k ↦ totalReturn x₀ f r rT (uSeq k)) N]; simp [uSeq]
  have hsup : totalReturn x₀ f r rT (uSeq N) ≤ sSup (Set.range (totalReturn (T := T) x₀ f r rT)) :=
    le_csSup hbdd (Set.mem_range_self _)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Cesàro stationarity bound: for all $N \in \mathbb N$ and $t \in [T-1]_0$,
$$\frac{1}{N}\sum_{k=0}^{N-1} \|\nabla_{u_t} J(u^{(k)})\|^2 \le
\frac{J^\star - J(u^{(0)})}{\alpha \eta N}.$$ -/
theorem cesaro_grad_norm_sq_le {T D K : ℕ} {x₀ : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D)}
    {r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ}
    {rT : EuclideanSpace ℝ (Fin D) → ℝ}
    {AEst : ℕ → Fin T → Matrix (Fin D) (Fin D) ℝ}
    {BEst : ℕ → Fin T → Matrix (Fin K) (Fin D) ℝ}
    {η : ℝ} {u₀ : ActionTraj T K} {γ ζ L : ℝ}
    (hr : ZeroRunningReward r)
    (herr : ∀ k : ℕ, JacobianErrorBound x₀ f (AEst k) (BEst k)
      (pontryaginIterates x₀ f r rT AEst BEst η u₀ k) γ ζ)
    (hsmooth : SmoothObjective (T := T) x₀ f r rT L)
    (hbdd : BddAbove (Set.range (totalReturn (T := T) x₀ f r rT)))
    (hη : 0 < η)
    (hα : 0 < (1 - γ - ζ - γ * ζ) - (1 / 2) * η * L * (1 + γ + ζ + γ * ζ) ^ 2)
    (N : ℕ) (t : Fin T) :
    let μ := 1 - γ - ζ - γ * ζ
    let ν := 1 + γ + ζ + γ * ζ
    let α := μ - (1 / 2) * η * L * ν ^ 2
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
      ‖pontryaginActionGrad x₀ f r rT
        (pontryaginIterates x₀ f r rT AEst BEst η u₀ k) t‖ ^ 2 ≤
      (sSup (Set.range (totalReturn (T := T) x₀ f r rT)) - totalReturn x₀ f r rT u₀) /
        (α * η * (N : ℝ)) := by
  dsimp only
  have hsum := cesaro_sum_grad_norm_sq_le hr herr hsmooth hbdd hη hα N t
  by_cases hN : N = 0
  · subst hN; simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [one_div, inv_mul_eq_div, ← div_div]
    exact div_le_div_of_nonneg_right hsum (le_of_lt hN_pos)

/-! ### Concrete Non-Vacuity Witness and Inverted Pendulum Reward Setup -/

private theorem smax_one_fin_one : smax (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  rw [smax_eq_spectralNorm, Matrix.spectralNorm_def]
  have hlin : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin = LinearMap.id := by
    ext x i; simp
  have hclm : LinearMap.toContinuousLinearMap (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext x i; simp [hlin]
  rw [hclm, ContinuousLinearMap.norm_id]

private theorem smin_one_fin_one : smin (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  rw [smin_def, Matrix.minSingularValue_def, Fintype.card_fin, Nat.sub_self,
    ← Matrix.singularValue_def, ← smax_def]
  exact smax_one_fin_one

/-- Concrete non-vacuity witness for `cesaro_grad_norm_sq_le`: on the
non-degenerate 1D linear-quadratic system $T = D = K = 1$, $f(x, u) = x + u$, $r = 0$,
$r_T(x) = -\frac{1}{2}\|x\|^2$, with strictly inexact Jacobian estimate
$B_0^{(k)} = \frac{9}{8} I \ne \nabla_u f$, all hypotheses of `cesaro_grad_norm_sq_le` hold
jointly for $L = 1$, $\gamma = \zeta = \frac{1}{8}$, and $\eta = \frac{1}{4}$. -/
theorem nonvacuity_witness_cesaro_grad_norm_sq_le :
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x u ↦ x + u
    let r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let rT : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(1 / 2) * ‖x‖ ^ 2
    let AEst : ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let BEst : ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ _ ↦ (9 / 8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let u₀ : ActionTraj 1 1 := 0
    let γ : ℝ := 1 / 8
    let ζ : ℝ := 1 / 8
    let L : ℝ := 1
    let η : ℝ := 1 / 4
    (∀ (k : ℕ) (u : ActionTraj 1 1),
      BEst k 0 ≠ jacobianTranspose (fun v ↦ f (rollout x₀ f u (0 : Fin 1).castSucc) v) (u 0)) ∧
    ZeroRunningReward r ∧
    (∀ k : ℕ, JacobianErrorBound x₀ f (AEst k) (BEst k)
      (pontryaginIterates x₀ f r rT AEst BEst η u₀ k) γ ζ) ∧
    SmoothObjective (T := 1) x₀ f r rT L ∧
    BddAbove (Set.range (totalReturn (T := 1) x₀ f r rT)) ∧
    0 < η ∧
    0 < (1 - γ - ζ - γ * ζ) - (1 / 2) * η * L * (1 + γ + ζ + γ * ζ) ^ 2 := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 1) := 0
  set f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x u ↦ x + u
  set r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  set rT : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(1 / 2) * ‖x‖ ^ 2
  set AEst : ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  set BEst : ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ ↦ (9 / 8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  set u₀ : ActionTraj 1 1 := 0
  have hdfu : ∀ (x u : EuclideanSpace ℝ (Fin 1)),
      jacobianTranspose (fun v ↦ f x v) u = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro x u
    have hfd : fderiv ℝ (fun v ↦ f x v) u =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      ((hasFDerivAt_id u).const_add x).fderiv
    ext i j
    fin_cases i; fin_cases j
    simp [jacobianTranspose_apply, hfd]
  have hinexact : ∀ (k : ℕ) (u : ActionTraj 1 1),
      BEst k 0 ≠ jacobianTranspose (fun v ↦ f (rollout x₀ f u (0 : Fin 1).castSucc) v) (u 0) := by
    intro k u h
    rw [hdfu] at h
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num [BEst] at h00
  have hr : ZeroRunningReward r := (zeroRunningReward_iff r).mpr fun _ _ ↦ rfl
  have herr : ∀ k : ℕ, JacobianErrorBound x₀ f (AEst k) (BEst k)
      (pontryaginIterates x₀ f r rT AEst BEst (1 / 4) u₀ k) (1 / 8) (1 / 8) := by
    intro k
    rw [jacobianErrorBound_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro t s hs1 hts
      omega
    · intro t
      fin_cases t
      dsimp only
      rw [hdfu]
      have hdiff : BEst k 0 - (1 : Matrix (Fin 1) (Fin 1) ℝ) =
          (1 / 8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; fin_cases i; fin_cases j; norm_num [BEst]
      rw [hdiff, smax_eq_spectralNorm, Matrix.spectralNorm_smul, ← smax_eq_spectralNorm,
        smax_one_fin_one, smin_one_fin_one]
      norm_num
  have hrT_lip : TauCeti.HasLipschitzGrad 1 rT (fun x ↦ -x) := by
    have h1 : rT = -(fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2) := by
      ext x; dsimp [rT]; ring
    rw [h1]
    exact TauCeti.hasLipschitzGrad_half_norm_sq.neg
  have hgrad_rT : ∀ x : EuclideanSpace ℝ (Fin 1), gradMap rT x = -x := by
    intro x
    rw [gradMap_def, gradient, (hrT_lip.hasFDerivAt x).fderiv]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm_apply_apply (-x)
  have hlast : ∀ u : ActionTraj 1 1, rollout x₀ f u (Fin.last 1) = u 0 := by
    intro u
    have h0 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [h0, rollout_succ, Fin.castSucc_zero, rollout_zero]
    simp [x₀, f]
  have hret : ∀ u : ActionTraj 1 1, totalReturn x₀ f r rT u = -(1 / 2) * ‖u 0‖ ^ 2 := by
    intro u
    rw [totalReturn_def, hlast]
    simp [r, rT]
  have hgradJ : ∀ u : ActionTraj 1 1, pontryaginActionGrad x₀ f r rT u 0 = -u 0 := by
    intro u
    rw [pontryaginActionGrad_of_zeroRunningReward hr u 0, hdfu]
    have hsucc : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [hsucc, exactCostate_last, hlast, hgrad_rT]
    ext i; fin_cases i; simp
  have hsmooth : SmoothObjective (T := 1) x₀ f r rT 1 := by
    rw [smoothObjective_iff]
    refine ⟨by norm_num, ?_⟩
    have hf_eq :
        (fun u : ActionTrajHilbert 1 1 ↦ -totalReturn x₀ f r rT (fun t ↦ u.ofLp t)) =
          (fun u : ActionTrajHilbert 1 1 ↦ ‖u‖ ^ 2 / 2) := by
      ext u
      rw [hret]
      have hnorm_sq : ‖u‖ ^ 2 = ‖u.ofLp 0‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp
      linarith
    have hg_eq :
        (fun u : ActionTrajHilbert 1 1 ↦
          WithLp.toLp 2 (fun t ↦ -pontryaginActionGrad x₀ f r rT (fun τ ↦ u.ofLp τ) t)) = id := by
      ext u t
      fin_cases t
      simp [hgradJ]
    rw [hf_eq, hg_eq]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hbdd : BddAbove (Set.range (totalReturn (T := 1) x₀ f r rT)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    rw [hret]
    nlinarith [sq_nonneg ‖u 0‖]
  exact ⟨hinexact, hr, herr, hsmooth, hbdd, by norm_num, by norm_num⟩

/-- State dimension $D = 4$ of the inverted pendulum swing-up task. -/
abbrev pendulumStateDim : ℕ := 4

/-- Action dimension $K = 1$ of the inverted pendulum swing-up task. -/
abbrev pendulumActionDim : ℕ := 1

/-- Episode horizon $T = 100$ of the inverted pendulum swing-up task. -/
abbrev pendulumHorizon : ℕ := 100

/-- Running reward $r(x, u) = -0.001 u_0^2$ of the inverted pendulum swing-up task. -/
@[expose]
def pendulumRunningReward (_x : EuclideanSpace ℝ (Fin pendulumStateDim))
    (u : EuclideanSpace ℝ (Fin pendulumActionDim)) : ℝ :=
  -(0.001 : ℝ) * (u.ofLp 0) ^ 2

@[simp]
theorem pendulumRunningReward_apply (x : EuclideanSpace ℝ (Fin pendulumStateDim))
    (u : EuclideanSpace ℝ (Fin pendulumActionDim)) :
    pendulumRunningReward x u = -(0.001 : ℝ) * (u.ofLp 0) ^ 2 := rfl

theorem pendulumRunningReward_nonpos (x : EuclideanSpace ℝ (Fin pendulumStateDim))
    (u : EuclideanSpace ℝ (Fin pendulumActionDim)) :
    pendulumRunningReward x u ≤ 0 := by
  rw [pendulumRunningReward_apply]
  nlinarith [sq_nonneg (u.ofLp 0)]

/-- Terminal reward $r_T(x) = -\|x\|_1 = -\sum_{i=0}^{3} |x_i|$ of the inverted pendulum
swing-up task. -/
@[expose]
def pendulumTerminalReward (x : EuclideanSpace ℝ (Fin pendulumStateDim)) : ℝ :=
  -∑ i : Fin pendulumStateDim, |x.ofLp i|

@[simp]
theorem pendulumTerminalReward_apply (x : EuclideanSpace ℝ (Fin pendulumStateDim)) :
    pendulumTerminalReward x = -∑ i : Fin pendulumStateDim, |x.ofLp i| := rfl

theorem pendulumTerminalReward_nonpos (x : EuclideanSpace ℝ (Fin pendulumStateDim)) :
    pendulumTerminalReward x ≤ 0 := by
  rw [pendulumTerminalReward_apply, neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _

/-- The inverted pendulum total return is bounded above by $0$ on all action trajectories. -/
theorem bddAbove_pendulum_totalReturn (x₀ : EuclideanSpace ℝ (Fin pendulumStateDim))
    (f : EuclideanSpace ℝ (Fin pendulumStateDim) →
      EuclideanSpace ℝ (Fin pendulumActionDim) → EuclideanSpace ℝ (Fin pendulumStateDim)) :
    BddAbove (Set.range (totalReturn (T := pendulumHorizon) x₀ f
      pendulumRunningReward pendulumTerminalReward)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, rfl⟩
  rw [totalReturn_def]
  have hrun : ∑ t : Fin pendulumHorizon,
      pendulumRunningReward (rollout x₀ f u t.castSucc) (u t) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ pendulumRunningReward_nonpos _ _
  have hterm := pendulumTerminalReward_nonpos (rollout x₀ f u (Fin.last pendulumHorizon))
  linarith

end Papers.arxiv_2405_18100
