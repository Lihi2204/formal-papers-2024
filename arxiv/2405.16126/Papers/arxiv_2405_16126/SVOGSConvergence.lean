module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.OptimalityCriteria
public import Papers.arxiv_2405_16126.SVOGSConvergenceAux

/-!
# Convex-Concave Convergence Theorem (Theorem 1)

Complete formalization of Theorem `\label{thm:convergenceSVOGScc}` (Convex-Concave Convergence of
SVOGS), establishing the ergodic duality gap bound
$$\mathbb{E}\bigl[\mathrm{Gap}(u_{\mathrm{avg}}^K)\bigr]
  \le \frac{10 D^2}{\eta K} + \frac{\varepsilon}{2}$$
from the auxiliary martingale supremum and pathwise potential bounds of
`Papers.arxiv_2405_16126.SVOGSConvergenceAux`.

## Main declarations

- `svogs_cc_martingale_variance_bounds`: **Lemma 8** — summed conditional variance bounds for
  the martingale-difference
  sequences $r_1^k$ and $r_2^k$.
- `Papers.arxiv_2405_16126.svogs_convergence_cc`,
  `Papers.arxiv_2405_16126.svogs_convergence_cc_of_min_tol`,
  `Papers.arxiv_2405_16126.svogs_convergence_cc_of_secondOrderSimilar`: **Theorem 1** —
  $$\mathbb{E}\Bigl[\sup_{z \in \mathcal{Z}} \frac{1}{K} \sum_{k=0}^{K-1}
    \langle F(u^k), u^k - z \rangle\Bigr] \le \frac{10 D^2}{\eta K} + \frac{\varepsilon}{2}$$
  and ergodic duality gap bound (both under uniform $\zeta_{\mathrm{tot}}$, combined
  $\min\{\zeta_{\mathrm{tot}}, \hat{c}^{-1}\min\{\|\hat{u}^k - z^k\|, \|\hat{u}^k - z^k\|^2\}\}$,
  and directly under `IsSecondOrderSimilar f_i δ`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Section 4.1 (`\label{thm:convergenceSVOGScc}`, lines 470–482).
- Appendix C.2 (Lemma `\label{lem:thm1prooflem2}` and proof of Theorem
  `\label{thm:convergenceSVOGScc}`, lines 1138–1360).

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Notes 1–2) for snapshot alignment
in $e_2(z, k)$ and the convex-concave subproblem tolerance (using the uniform absolute threshold
`ccTotalZeta` achievable by fixed-iteration Extragradient). Proof note for Lemma
`\label{lem:thm1prooflem2}`: splitting $\hat{u}^k - z = (\hat{u}^k - z^k) + (z^k - z)$ in
$e_{11}, e_{12}$ keeps the martingale difference paired with $\mathcal{F}_k$-measurable $z^k - z$
while bounding the correlated $\hat{u}^k - z^k$ term via Young's inequality.
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Finite-Horizon Conditioning Helpers -/

section TrajectoryHelpers

private lemma svogs_traj_prefix_eq {X Y : Type*} {n b K : ℕ} (z₀ : SaddleSpace X Y)
    (solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (k : ℕ) (hk : k ≤ K) (ω₁ ω₂ : SVOGSOutcome n b K)
    (hpre : ∀ j : Fin K, j.val < k → ω₁ j = ω₂ j) :
    svogsTraj z₀ solver ω₁ k hk = svogsTraj z₀ solver ω₂ k hk := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [svogsTraj_succ]
    rw [ih (Nat.le_of_succ_le hk) (fun i hi ↦ hpre i (Nat.lt_succ_of_lt hi))]
    rw [hpre ⟨j, hk⟩ (Nat.lt_succ_self j)]

private lemma svogsTraj_update_prefix {X Y : Type*} {n b K : ℕ} (z₀ : SaddleSpace X Y)
    (solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (k : Fin K) (ω : SVOGSOutcome n b K) (S : Fin b → Fin n) (upd : Bool) :
    svogsTraj z₀ solver (Function.update ω k (S, upd)) k.val k.isLt.le =
      svogsTraj z₀ solver ω k.val k.isLt.le := by
  refine svogs_traj_prefix_eq z₀ solver k.val k.isLt.le _ _ fun j hj ↦ ?_
  have hne : j ≠ k := fun h ↦ by subst h; omega
  simp [hne]

private lemma svogs_exp_cond_step {n b K : ℕ} (hn : 0 < n) (p : ℝ)
    (k : Fin K) (g : SVOGSOutcome n b K → ℝ) :
    svogsExp p g = svogsExp p (fun ω : SVOGSOutcome n b K ↦
      uniformBatchExp (fun S : Fin b → Fin n ↦
        p * g (Function.update ω k (S, true)) +
        (1 - p) * g (Function.update ω k (S, false)))) := by
  have hnb : ((n : ℝ) ^ b) ≠ 0 := pow_ne_zero b (Nat.cast_pos.mpr hn).ne'
  let e : SVOGSOutcome n b K ≃
      ({j : Fin K // j ≠ k} → (Fin b → Fin n) × Bool) × ((Fin b → Fin n) × Bool) :=
    { toFun := fun ω ↦ (fun ⟨j, _⟩ ↦ ω j, ω k)
      invFun := fun ⟨f, s⟩ j ↦ if hj : j = k then s else f ⟨j, hj⟩
      left_inv := fun ω ↦ by
        funext j; by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      right_inv := fun ⟨f, s⟩ ↦ by
        apply Prod.ext
        · funext ⟨j, hj⟩; simp [hj]
        · simp }
  rw [svogsExp_def, svogsExp_def]
  have hL : ∑ ω : SVOGSOutcome n b K, svogsOutcomeProb p ω * g ω =
      ∑ q : ({j : Fin K // j ≠ k} → (Fin b → Fin n) × Bool) × ((Fin b → Fin n) × Bool),
        svogsOutcomeProb p (e.symm q) * g (e.symm q) :=
    Fintype.sum_equiv e _ _ (fun _ ↦ by simp [e.symm_apply_apply])
  have hR : ∑ ω : SVOGSOutcome n b K, svogsOutcomeProb p ω *
        uniformBatchExp (fun S : Fin b → Fin n ↦
          p * g (Function.update ω k (S, true)) +
          (1 - p) * g (Function.update ω k (S, false))) =
      ∑ q : ({j : Fin K // j ≠ k} → (Fin b → Fin n) × Bool) × ((Fin b → Fin n) × Bool),
        svogsOutcomeProb p (e.symm q) *
          uniformBatchExp (fun S : Fin b → Fin n ↦
            p * g (Function.update (e.symm q) k (S, true)) +
            (1 - p) * g (Function.update (e.symm q) k (S, false))) :=
    Fintype.sum_equiv e _ _ (fun _ ↦ by simp [e.symm_apply_apply])
  rw [hL, hR, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  let s₀ : (Fin b → Fin n) × Bool := (fun _ ↦ ⟨0, hn⟩, true)
  set base : SVOGSOutcome n b K := e.symm (f, s₀)
  have hupd_indep : ∀ (s s' : (Fin b → Fin n) × Bool),
      Function.update (e.symm (f, s)) k s' = e.symm (f, s') := by
    intro s s'
    funext j; by_cases hj : j = k
    · subst hj; simp [e]
    · simp [e, hj]
  let restProb : ℝ :=
    ∏ j ∈ Finset.univ.erase k, ((n : ℝ) ^ b)⁻¹ * (if (base j).2 then p else 1 - p)
  have hprob_split : ∀ s : (Fin b → Fin n) × Bool,
      svogsOutcomeProb p (e.symm (f, s)) =
        restProb * (((n : ℝ) ^ b)⁻¹ * (if s.2 then p else 1 - p)) := by
    intro s
    rw [svogsOutcomeProb_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ k := Finset.ne_of_mem_erase hj
      simp [e, base, hne]
    · simp [e]
  simp_rw [hupd_indep, hprob_split]
  set val := uniformBatchExp (fun S : Fin b → Fin n ↦
    p * g (e.symm (f, (S, true))) + (1 - p) * g (e.symm (f, (S, false))))
  have hRHS_sum : ∑ s : (Fin b → Fin n) × Bool,
      restProb * (((n : ℝ) ^ b)⁻¹ * (if s.2 then p else 1 - p)) * val = restProb * val := by
    rw [Fintype.sum_prod_type]
    have hb_sum : ∀ S : Fin b → Fin n,
        ∑ upd : Bool, restProb * (((n : ℝ) ^ b)⁻¹ * (if (S, upd).2 then p else 1 - p)) * val =
        restProb * ((n : ℝ) ^ b)⁻¹ * val := by
      intro _
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]; ring
    rw [Finset.sum_congr rfl fun S _ ↦ hb_sum S]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp [hnb]
  rw [hRHS_sum, Fintype.sum_prod_type]
  simp only [val, uniformBatchExp_def, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

private lemma svogs_cc_err_step_le {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {L δ η D F0max ε : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hD : 0 ≤ D) (hF0 : 0 ≤ F0max)
    (hε : 0 < ε) (uHat u : SaddleSpace X Y)
    (herr : ‖u - uHat‖ ^ 2 ≤ ccZeta η L δ D F0max ε) :
    (12 * η * L * D + 6 * η * (L * D + F0max) + 2 * D) * ‖uHat - u‖ +
      (16 * η ^ 2 * δ ^ 2 + 1) * ‖uHat - u‖ ^ 2 ≤ (3 / 4 : ℝ) * (η * ε) := by
  set ζ := ccZeta η L δ D F0max ε
  have hnorm_le : ‖uHat - u‖ ≤ Real.sqrt ζ := by
    rw [norm_sub_rev]
    have h1 := Real.sqrt_le_sqrt herr
    rwa [Real.sqrt_sq (norm_nonneg _)] at h1
  have hsq_le : ‖uHat - u‖ ^ 2 ≤ ζ := by
    rw [norm_sub_rev]; exact herr
  set C1 : ℝ := 9 * η * L * D + 3 * η * F0max + D + 1
  have hC1_pos : 0 < C1 := by positivity
  have hcoeff1 : 12 * η * L * D + 6 * η * (L * D + F0max) + 2 * D ≤ 2 * C1 := by
    simp only [C1]; linarith
  have hζ1 : ζ ≤ (η * ε) ^ 2 / (16 * C1 ^ 2) := min_le_left _ _
  have hsqrt_ζ : Real.sqrt ζ ≤ η * ε / (4 * C1) := by
    have h1 := Real.sqrt_le_sqrt hζ1
    have h2 : Real.sqrt ((η * ε) ^ 2 / (16 * C1 ^ 2)) = η * ε / (4 * C1) := by
      have hsq_eq : (η * ε) ^ 2 / (16 * C1 ^ 2) = (η * ε / (4 * C1)) ^ 2 := by
        rw [div_pow]; ring
      rw [hsq_eq, Real.sqrt_sq (by positivity)]
    rwa [h2] at h1
  have hpart1 : (12 * η * L * D + 6 * η * (L * D + F0max) + 2 * D) * ‖uHat - u‖ ≤ η * ε / 2 := by
    calc (12 * η * L * D + 6 * η * (L * D + F0max) + 2 * D) * ‖uHat - u‖
        ≤ (2 * C1) * (η * ε / (4 * C1)) :=
          mul_le_mul hcoeff1 (le_trans hnorm_le hsqrt_ζ) (norm_nonneg _) (by positivity)
      _ = η * ε / 2 := by field_simp [hC1_pos.ne']; ring
  set C2 : ℝ := 16 * η ^ 2 * δ ^ 2 + 2
  have hC2_pos : 0 < C2 := by positivity
  have hζ2 : ζ ≤ η * ε / (8 * C2) := min_le_right _ _
  have hpart2 : (16 * η ^ 2 * δ ^ 2 + 1) * ‖uHat - u‖ ^ 2 ≤ η * ε / 4 := by
    calc (16 * η ^ 2 * δ ^ 2 + 1) * ‖uHat - u‖ ^ 2
        ≤ C2 * (η * ε / (8 * C2)) :=
          mul_le_mul (by linarith [show C2 = 16 * η ^ 2 * δ ^ 2 + 2 from rfl])
            (le_trans hsq_le hζ2) (sq_nonneg _) hC2_pos.le
      _ = η * ε / 8 := by field_simp [hC2_pos.ne']
      _ ≤ η * ε / 4 := by linarith [mul_pos hη hε]
  linarith

private lemma svogs_cc_lag_sums {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {n b K : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (z₀ : SaddleSpace X Y)
    (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y) :
    (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      ‖st.zCurr - st.wPrev‖ ^ 2)) ≤
      2 * (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        ‖st.wCurr - exactSol st (ω k).1‖ ^ 2)) +
      2 * (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        ‖solver st (ω k).1 - exactSol st (ω k).1‖ ^ 2)) ∧
    (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      ‖st.zCurr - st.zPrev‖ ^ 2)) ≤
      2 * (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        ‖st.zCurr - exactSol st (ω k).1‖ ^ 2)) +
      2 * (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        ‖solver st (ω k).1 - exactSol st (ω k).1‖ ^ 2)) := by
  have hshift_bound : ∀ g : Fin K → ℝ, (∀ j, 0 ≤ g j) →
      (∑ k : Fin K, if hk0 : k.val = 0 then (0 : ℝ) else g ⟨k.val - 1, by omega⟩) ≤
      ∑ j : Fin K, g j := by
    intro g hg
    let f : Fin K → Fin K := fun k ↦ if hk : 0 < k.val then ⟨k.val - 1, by omega⟩ else k
    set Spos := Finset.univ.filter (fun k : Fin K ↦ 0 < k.val)
    have hsum_eq : (∑ k : Fin K, if hk0 : k.val = 0 then (0 : ℝ) else g ⟨k.val - 1, by omega⟩) =
        ∑ k ∈ Spos, g (f k) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin K ↦ 0 < k.val)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ ¬0 < k.val),
          (if hk0 : k.val = 0 then (0 : ℝ) else g ⟨k.val - 1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk0 : k.val = 0 := by have := (Finset.mem_filter.mp hk).2; omega
        simp [hk0]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hpos : 0 < k.val := (Finset.mem_filter.mp hk).2
      have hne : k.val ≠ 0 := by omega
      simp [hne, f, hpos]
    have hinj : Set.InjOn f (Spos : Set (Fin K)) := by
      intro a ha b hb hab
      have ha' : 0 < a.val := (Finset.mem_filter.mp ha).2
      have hb' : 0 < b.val := (Finset.mem_filter.mp hb).2
      simp only [f, ha', hb', ↓reduceDIte, Fin.mk.injEq] at hab
      exact Fin.ext (by omega)
    rw [hsum_eq, ← Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
    exact Finset.sum_le_univ_sum_of_nonneg hg
  have hpt_lag : ∀ ω : SVOGSOutcome n b K,
      (∑ k : Fin K, ‖(svogsTraj z₀ solver ω k.val k.isLt.le).zCurr -
          (svogsTraj z₀ solver ω k.val k.isLt.le).wPrev‖ ^ 2) ≤
      2 * ∑ k : Fin K, ‖(svogsTraj z₀ solver ω k.val k.isLt.le).wCurr -
          exactSol (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1‖ ^ 2 +
      2 * ∑ k : Fin K, ‖solver (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1 -
          exactSol (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1‖ ^ 2 ∧
      (∑ k : Fin K, ‖(svogsTraj z₀ solver ω k.val k.isLt.le).zCurr -
          (svogsTraj z₀ solver ω k.val k.isLt.le).zPrev‖ ^ 2) ≤
      2 * ∑ k : Fin K, ‖(svogsTraj z₀ solver ω k.val k.isLt.le).zCurr -
          exactSol (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1‖ ^ 2 +
      2 * ∑ k : Fin K, ‖solver (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1 -
          exactSol (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1‖ ^ 2 := by
    intro ω
    have hterm_w : ∀ k : Fin K,
        ‖(svogsTraj z₀ solver ω k.val k.isLt.le).zCurr -
            (svogsTraj z₀ solver ω k.val k.isLt.le).wPrev‖ ^ 2 ≤
        if hk0 : k.val = 0 then 0 else
          let j : Fin K := ⟨k.val - 1, by omega⟩
          let stj := svogsTraj z₀ solver ω j.val j.isLt.le
          2 * ‖stj.wCurr - exactSol stj (ω j).1‖ ^ 2 +
          2 * ‖solver stj (ω j).1 - exactSol stj (ω j).1‖ ^ 2 := by
      intro k
      by_cases hk0 : k.val = 0
      · simp [hk0, SVOGSState.init_zCurr, SVOGSState.init_wPrev]
      · simp only [hk0, ↓reduceDIte]
        cases k with
        | mk v hv =>
          cases v with
          | zero => contradiction
          | succ j =>
            rw [svogsTraj_succ]
            simp only [SVOGSState.step_zCurr, SVOGSState.step_wPrev, Nat.add_sub_cancel]
            set stj := svogsTraj z₀ solver ω j (Nat.le_of_succ_le hv.le)
            set Sj := (ω ⟨j, Nat.lt_of_succ_lt hv⟩).1
            have htri : ‖solver stj Sj - stj.wCurr‖ ≤
                ‖stj.wCurr - exactSol stj Sj‖ + ‖solver stj Sj - exactSol stj Sj‖ := by
              have heq : solver stj Sj - stj.wCurr =
                  (solver stj Sj - exactSol stj Sj) - (stj.wCurr - exactSol stj Sj) := by abel
              rw [heq, add_comm]; exact norm_sub_le _ _
            nlinarith [norm_nonneg (solver stj Sj - stj.wCurr),
              sq_nonneg (‖stj.wCurr - exactSol stj Sj‖ - ‖solver stj Sj - exactSol stj Sj‖)]
    have hterm_z : ∀ k : Fin K,
        ‖(svogsTraj z₀ solver ω k.val k.isLt.le).zCurr -
            (svogsTraj z₀ solver ω k.val k.isLt.le).zPrev‖ ^ 2 ≤
        if hk0 : k.val = 0 then 0 else
          let j : Fin K := ⟨k.val - 1, by omega⟩
          let stj := svogsTraj z₀ solver ω j.val j.isLt.le
          2 * ‖stj.zCurr - exactSol stj (ω j).1‖ ^ 2 +
          2 * ‖solver stj (ω j).1 - exactSol stj (ω j).1‖ ^ 2 := by
      intro k
      by_cases hk0 : k.val = 0
      · simp [hk0, SVOGSState.init_zCurr, SVOGSState.init_zPrev]
      · simp only [hk0, ↓reduceDIte]
        cases k with
        | mk v hv =>
          cases v with
          | zero => contradiction
          | succ j =>
            rw [svogsTraj_succ]
            simp only [SVOGSState.step_zCurr, SVOGSState.step_zPrev, Nat.add_sub_cancel]
            set stj := svogsTraj z₀ solver ω j (Nat.le_of_succ_le hv.le)
            set Sj := (ω ⟨j, Nat.lt_of_succ_lt hv⟩).1
            have htri : ‖solver stj Sj - stj.zCurr‖ ≤
                ‖stj.zCurr - exactSol stj Sj‖ + ‖solver stj Sj - exactSol stj Sj‖ := by
              have heq : solver stj Sj - stj.zCurr =
                  (solver stj Sj - exactSol stj Sj) - (stj.zCurr - exactSol stj Sj) := by abel
              rw [heq, add_comm]; exact norm_sub_le _ _
            nlinarith [norm_nonneg (solver stj Sj - stj.zCurr),
              sq_nonneg (‖stj.zCurr - exactSol stj Sj‖ - ‖solver stj Sj - exactSol stj Sj‖)]
    constructor
    · let gw : Fin K → ℝ := fun j ↦
        let stj := svogsTraj z₀ solver ω j.val j.isLt.le
        2 * ‖stj.wCurr - exactSol stj (ω j).1‖ ^ 2 +
        2 * ‖solver stj (ω j).1 - exactSol stj (ω j).1‖ ^ 2
      calc ∑ k : Fin K, ‖(svogsTraj z₀ solver ω k.val k.isLt.le).zCurr -
              (svogsTraj z₀ solver ω k.val k.isLt.le).wPrev‖ ^ 2
          ≤ ∑ k : Fin K, if hk0 : k.val = 0 then (0 : ℝ) else gw ⟨k.val - 1, by omega⟩ :=
            Finset.sum_le_sum fun k _ ↦ hterm_w k
        _ ≤ ∑ j : Fin K, gw j := hshift_bound gw (fun _ ↦ by dsimp [gw]; positivity)
        _ = _ := by
            dsimp [gw]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    · let gz : Fin K → ℝ := fun j ↦
        let stj := svogsTraj z₀ solver ω j.val j.isLt.le
        2 * ‖stj.zCurr - exactSol stj (ω j).1‖ ^ 2 +
        2 * ‖solver stj (ω j).1 - exactSol stj (ω j).1‖ ^ 2
      calc ∑ k : Fin K, ‖(svogsTraj z₀ solver ω k.val k.isLt.le).zCurr -
              (svogsTraj z₀ solver ω k.val k.isLt.le).zPrev‖ ^ 2
          ≤ ∑ k : Fin K, if hk0 : k.val = 0 then (0 : ℝ) else gz ⟨k.val - 1, by omega⟩ :=
            Finset.sum_le_sum fun k _ ↦ hterm_z k
        _ ≤ ∑ j : Fin K, gz j := hshift_bound gz (fun _ ↦ by dsimp [gz]; positivity)
        _ = _ := by
            dsimp [gz]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hfubini : ∀ (a b1 b2 : SVOGSOutcome n b K → Fin K → ℝ),
      (∀ ω, (∑ k : Fin K, a ω k) ≤ 2 * (∑ k : Fin K, b1 ω k) + 2 * (∑ k : Fin K, b2 ω k)) →
      (∑ k : Fin K, svogsExp p (fun ω ↦ a ω k)) ≤
        2 * (∑ k : Fin K, svogsExp p (fun ω ↦ b1 ω k)) +
        2 * (∑ k : Fin K, svogsExp p (fun ω ↦ b2 ω k)) := by
    intro a b1 b2 hpt
    simp only [svogsExp_def]
    rw [Finset.sum_comm]
    have hle := Finset.sum_le_sum (s := Finset.univ) fun ω _ ↦
      mul_le_mul_of_nonneg_left (hpt ω) (svogsOutcomeProb_nonneg hp0 hp1 ω)
    have heq1 : ∑ ω : SVOGSOutcome n b K, svogsOutcomeProb p ω * (∑ k : Fin K, a ω k) =
        ∑ ω : SVOGSOutcome n b K, ∑ k : Fin K, svogsOutcomeProb p ω * a ω k :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    have heq2 : ∑ ω : SVOGSOutcome n b K, svogsOutcomeProb p ω *
        (2 * ∑ k : Fin K, b1 ω k + 2 * ∑ k : Fin K, b2 ω k) =
        2 * ∑ k : Fin K, ∑ ω : SVOGSOutcome n b K, svogsOutcomeProb p ω * b1 ω k +
        2 * ∑ k : Fin K, ∑ ω : SVOGSOutcome n b K, svogsOutcomeProb p ω * b2 ω k := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;>
        (rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring)
    linarith
  exact ⟨hfubini _ _ _ fun ω ↦ (hpt_lag ω).1, hfubini _ _ _ fun ω ↦ (hpt_lag ω).2⟩

end TrajectoryHelpers

/-! ### Lemma 8 (`lem:thm1prooflem2`) and Theorem 1 (`thm:convergenceSVOGScc`) -/

section MainTheorem1

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma svogs_cc_snap_inner
    (p : ℝ) (u wCurr z₀ z : SaddleSpace X Y) (upd : Bool) :
    let wNext := if upd then u else wCurr
    ‖wNext - z‖ ^ 2 - p * ‖u - z‖ ^ 2 - (1 - p) * ‖wCurr - z‖ ^ 2 =
      (‖wNext - z₀‖ ^ 2 - p * ‖u - z₀‖ ^ 2 - (1 - p) * ‖wCurr - z₀‖ ^ 2) +
      inner ℝ ((2 : ℝ) • (p • u + (1 - p) • wCurr - wNext)) z -
      inner ℝ ((2 : ℝ) • (p • u + (1 - p) • wCurr - wNext)) z₀ := by
  intro wNext
  have hexp : ∀ a : SaddleSpace X Y,
      ‖a - z‖ ^ 2 = ‖a - z₀‖ ^ 2 - 2 * inner ℝ (a - z₀) (z - z₀) + ‖z - z₀‖ ^ 2 := by
    intro a
    have heq : a - z = (a - z₀) - (z - z₀) := by abel
    rw [heq, norm_sub_sq_real]
  rw [hexp wNext, hexp u, hexp wCurr]
  have hvec_id : (2 : ℝ) • (p • u + (1 - p) • wCurr - wNext) =
      (2 : ℝ) • (p • (u - z₀) + (1 - p) • (wCurr - z₀) - (wNext - z₀)) := by
    congr 1; module
  have hsub_z : inner ℝ ((2 : ℝ) • (p • u + (1 - p) • wCurr - wNext)) z -
      inner ℝ ((2 : ℝ) • (p • u + (1 - p) • wCurr - wNext)) z₀ =
      inner ℝ ((2 : ℝ) • (p • u + (1 - p) • wCurr - wNext)) (z - z₀) :=
    (inner_sub_right _ z z₀).symm
  conv_rhs =>
    rw [add_sub_assoc, hsub_z, hvec_id, inner_smul_left, inner_sub_left, inner_add_left,
      inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  ring

private lemma svogs_cc_sum_var_delta
    {n b K : ℕ} (hn : 0 < n) (hb : 0 < b) {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {δ η γ p : ℝ} (hγ0 : 0 ≤ γ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h4η2 : 4 * η ^ 2 * δ ^ 2 / (b : ℝ) ≤ γ / 4)
    (hsim : IsMeanSquaredSimilar F δ)
    (z₀ : SaddleSpace X Y)
    (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y) :
    ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      let S := (ω k).1
      η ^ 2 * ‖svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S -
        svogsDeltaMean hn F 1 st.zCurr st.zPrev‖ ^ 2) ≤
      (γ / 4) * (
        (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          ‖st.wCurr - exactSol st (ω k).1‖ ^ 2)) +
        (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          ‖st.zCurr - exactSol st (ω k).1‖ ^ 2)) +
        2 * (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          ‖solver st (ω k).1 - exactSol st (ω k).1‖ ^ 2))) := by
  have hlag := svogs_cc_lag_sums (K := K) hp0 hp1 z₀ exactSol solver
  have hstep_v : ∀ k : Fin K,
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        let S := (ω k).1
        η ^ 2 * ‖svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S -
          svogsDeltaMean hn F 1 st.zCurr st.zPrev‖ ^ 2) ≤
      (2 * η ^ 2 * δ ^ 2 / (b : ℝ)) * svogsExp p (fun ω : SVOGSOutcome n b K ↦
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        ‖st.zCurr - st.wPrev‖ ^ 2) +
      (2 * η ^ 2 * δ ^ 2 / (b : ℝ)) * svogsExp p (fun ω : SVOGSOutcome n b K ↦
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        ‖st.zCurr - st.zPrev‖ ^ 2) := by
    intro k
    rw [svogs_exp_cond_step hn p k]
    have hpt_ω : ∀ ω : SVOGSOutcome n b K,
        uniformBatchExp (fun S : Fin b → Fin n ↦
          p * (let st := svogsTraj z₀ solver (Function.update ω k (S, true)) k.val k.isLt.le
               let S' := (Function.update ω k (S, true) k).1
               η ^ 2 * ‖svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S' -
                 svogsDeltaMean hn F 1 st.zCurr st.zPrev‖ ^ 2) +
          (1 - p) *
              (let st := svogsTraj z₀ solver (Function.update ω k (S, false)) k.val k.isLt.le
               let S' := (Function.update ω k (S, false) k).1
               η ^ 2 * ‖svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S' -
                 svogsDeltaMean hn F 1 st.zCurr st.zPrev‖ ^ 2)) ≤
        (2 * η ^ 2 * δ ^ 2 / (b : ℝ)) *
          ‖(svogsTraj z₀ solver ω k.val k.isLt.le).zCurr -
            (svogsTraj z₀ solver ω k.val k.isLt.le).wPrev‖ ^ 2 +
        (2 * η ^ 2 * δ ^ 2 / (b : ℝ)) *
          ‖(svogsTraj z₀ solver ω k.val k.isLt.le).zCurr -
            (svogsTraj z₀ solver ω k.val k.isLt.le).zPrev‖ ^ 2 := by
      intro ω
      set st := svogsTraj z₀ solver ω k.val k.isLt.le
      have hsimp_S : ∀ S : Fin b → Fin n,
          p * (let st' := svogsTraj z₀ solver (Function.update ω k (S, true)) k.val k.isLt.le
               let S' := (Function.update ω k (S, true) k).1
               η ^ 2 * ‖svogsDelta hn F 1 st'.zCurr st'.zPrev st'.wPrev S' -
                 svogsDeltaMean hn F 1 st'.zCurr st'.zPrev‖ ^ 2) +
          (1 - p) *
              (let st' := svogsTraj z₀ solver (Function.update ω k (S, false)) k.val k.isLt.le
               let S' := (Function.update ω k (S, false) k).1
               η ^ 2 * ‖svogsDelta hn F 1 st'.zCurr st'.zPrev st'.wPrev S' -
                 svogsDeltaMean hn F 1 st'.zCurr st'.zPrev‖ ^ 2) =
          η ^ 2 * ‖svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S -
            svogsDeltaMean hn F 1 st.zCurr st.zPrev‖ ^ 2 := by
        intro S; simp only [svogsTraj_update_prefix, Function.update_self, st]; ring
      simp_rw [hsimp_S]
      have hpull : uniformBatchExp (fun S : Fin b → Fin n ↦
          η ^ 2 * ‖svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S -
            svogsDeltaMean hn F 1 st.zCurr st.zPrev‖ ^ 2) =
          η ^ 2 * uniformBatchExp (fun S : Fin b → Fin n ↦
            ‖svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S -
              svogsDeltaMean hn F 1 st.zCurr st.zPrev‖ ^ 2) := by
        simp only [uniformBatchExp_def, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull]
      have hv := uniformBatchExp_svogsDelta_var_le hn hb hsim 1 st.zCurr st.zPrev st.wPrev
      simp only [one_pow, mul_one] at hv
      have hmul := mul_le_mul_of_nonneg_left hv (sq_nonneg η)
      have hrhs_eq :
          η ^ 2 * (2 * δ ^ 2 / (b : ℝ) * ‖st.zCurr - st.wPrev‖ ^ 2 +
            2 * δ ^ 2 / (b : ℝ) * ‖st.zCurr - st.zPrev‖ ^ 2) =
          2 * η ^ 2 * δ ^ 2 / (b : ℝ) * ‖st.zCurr - st.wPrev‖ ^ 2 +
            2 * η ^ 2 * δ ^ 2 / (b : ℝ) * ‖st.zCurr - st.zPrev‖ ^ 2 := by ring
      linarith
    simp only [svogsExp_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hpt_ω ω) (svogsOutcomeProb_nonneg hp0 hp1 ω)
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hstep_v k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hcoeff_le : 2 * η ^ 2 * δ ^ 2 / (b : ℝ) ≤ γ / 8 := by
    have hhalf : 2 * η ^ 2 * δ ^ 2 / (b : ℝ) = (4 * η ^ 2 * δ ^ 2 / (b : ℝ)) / 2 := by ring
    linarith
  have hnn_w : 0 ≤ ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      ‖(svogsTraj z₀ solver ω k.val k.isLt.le).zCurr -
        (svogsTraj z₀ solver ω k.val k.isLt.le).wPrev‖ ^ 2) :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun ω _ ↦
      mul_nonneg (svogsOutcomeProb_nonneg hp0 hp1 ω) (sq_nonneg _)
  have hnn_z : 0 ≤ ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      ‖(svogsTraj z₀ solver ω k.val k.isLt.le).zCurr -
        (svogsTraj z₀ solver ω k.val k.isLt.le).zPrev‖ ^ 2) :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun ω _ ↦
      mul_nonneg (svogsOutcomeProb_nonneg hp0 hp1 ω) (sq_nonneg _)
  nlinarith [hlag.1, hlag.2, hγ0]

private lemma svogs_cc_sum_r2_sq
    {n b K : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (z₀ : SaddleSpace X Y)
    (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y) :
    ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      ‖let st := svogsTraj z₀ solver ω k.val k.isLt.le
       let u := solver st (ω k).1
       let wNext := if (ω k).2 then u else st.wCurr
       (2 : ℝ) • (p • u + (1 - p) • st.wCurr - wNext)‖ ^ 2) ≤
      8 * p * (
        (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          ‖st.wCurr - exactSol st (ω k).1‖ ^ 2)) +
        (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          ‖solver st (ω k).1 - exactSol st (ω k).1‖ ^ 2))) := by
  let r₂ : Fin K → SVOGSOutcome n b K → SaddleSpace X Y := fun k ω ↦
    let st := svogsTraj z₀ solver ω k.val k.isLt.le
    let u := solver st (ω k).1
    let wNext := if (ω k).2 then u else st.wCurr
    (2 : ℝ) • (p • u + (1 - p) • st.wCurr - wNext)
  have hstep_r2 : ∀ k : Fin K,
      svogsExp p (fun ω : SVOGSOutcome n b K ↦ ‖r₂ k ω‖ ^ 2) ≤
      8 * p * svogsExp p (fun ω : SVOGSOutcome n b K ↦
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        ‖st.wCurr - exactSol st (ω k).1‖ ^ 2) +
      8 * p * svogsExp p (fun ω : SVOGSOutcome n b K ↦
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        ‖solver st (ω k).1 - exactSol st (ω k).1‖ ^ 2) := by
    intro k
    rw [svogs_exp_cond_step hn p k]
    have hpt_ω : ∀ ω : SVOGSOutcome n b K,
        uniformBatchExp (fun S : Fin b → Fin n ↦
          p * ‖r₂ k (Function.update ω k (S, true))‖ ^ 2 +
          (1 - p) * ‖r₂ k (Function.update ω k (S, false))‖ ^ 2) ≤
        uniformBatchExp (fun S : Fin b → Fin n ↦
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          8 * p * ‖st.wCurr - exactSol st S‖ ^ 2 +
          8 * p * ‖solver st S - exactSol st S‖ ^ 2) := by
      intro ω
      set st := svogsTraj z₀ solver ω k.val k.isLt.le
      rw [uniformBatchExp_def, uniformBatchExp_def, smul_eq_mul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ ↦ ?_) (by positivity)
      simp only [r₂, svogsTraj_update_prefix, Function.update_self, ↓reduceIte, Bool.false_eq_true,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, st]
      have hbern := bernoulli_centered_norm_sq p (solver st S) st.wCurr
      have h1mp : 1 - p ≤ 1 := by linarith
      have huw : ‖solver st S - st.wCurr‖ ^ 2 ≤
          2 * ‖st.wCurr - exactSol st S‖ ^ 2 + 2 * ‖solver st S - exactSol st S‖ ^ 2 := by
        have heq : solver st S - st.wCurr =
            (solver st S - exactSol st S) - (st.wCurr - exactSol st S) := by abel
        have htri : ‖solver st S - st.wCurr‖ ≤
            ‖solver st S - exactSol st S‖ + ‖st.wCurr - exactSol st S‖ := by
          rw [heq]; exact norm_sub_le _ _
        nlinarith [norm_nonneg (solver st S - st.wCurr),
          sq_nonneg (‖solver st S - exactSol st S‖ - ‖st.wCurr - exactSol st S‖)]
      have hp_nn : 0 ≤ p * ‖solver st S - st.wCurr‖ ^ 2 := by positivity
      nlinarith
    have hRHS_eq : ∀ g₀ : SVOGSState X Y → (Fin b → Fin n) → ℝ,
        svogsExp p (fun ω : SVOGSOutcome n b K ↦
          uniformBatchExp (fun S : Fin b → Fin n ↦
            g₀ (svogsTraj z₀ solver ω k.val k.isLt.le) S)) =
        svogsExp p (fun ω : SVOGSOutcome n b K ↦
          g₀ (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1) := by
      intro g₀
      rw [svogs_exp_cond_step hn p k (fun ω ↦ g₀ (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1)]
      refine congrArg (svogsExp p) (funext fun ω ↦ ?_)
      congr 1; ext S
      simp only [svogsTraj_update_prefix, Function.update_self]
      ring
    have hle_exp : svogsExp p (fun ω : SVOGSOutcome n b K ↦
          uniformBatchExp (fun S : Fin b → Fin n ↦
            p * ‖r₂ k (Function.update ω k (S, true))‖ ^ 2 +
            (1 - p) * ‖r₂ k (Function.update ω k (S, false))‖ ^ 2)) ≤
        svogsExp p (fun ω : SVOGSOutcome n b K ↦
          uniformBatchExp (fun S : Fin b → Fin n ↦
            let st := svogsTraj z₀ solver ω k.val k.isLt.le
            8 * p * ‖st.wCurr - exactSol st S‖ ^ 2 +
            8 * p * ‖solver st S - exactSol st S‖ ^ 2)) := by
      rw [svogsExp_def, svogsExp_def]
      exact Finset.sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left (hpt_ω ω) (svogsOutcomeProb_nonneg hp0 hp1 ω)
    have hsplit_rhs : svogsExp p (fun ω : SVOGSOutcome n b K ↦
          uniformBatchExp (fun S : Fin b → Fin n ↦
            let st := svogsTraj z₀ solver ω k.val k.isLt.le
            8 * p * ‖st.wCurr - exactSol st S‖ ^ 2 +
            8 * p * ‖solver st S - exactSol st S‖ ^ 2)) =
        8 * p * svogsExp p (fun ω : SVOGSOutcome n b K ↦
          ‖(svogsTraj z₀ solver ω k.val k.isLt.le).wCurr -
            exactSol (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1‖ ^ 2) +
        8 * p * svogsExp p (fun ω : SVOGSOutcome n b K ↦
          ‖solver (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1 -
            exactSol (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1‖ ^ 2) := by
      rw [hRHS_eq (fun st S ↦ 8 * p * ‖st.wCurr - exactSol st S‖ ^ 2 +
            8 * p * ‖solver st S - exactSol st S‖ ^ 2)]
      simp only [svogsExp_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hstep_r2 k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

/-- **Lemma 8** — Summed conditional variance bounds for the two
martingale-difference sequences
$r_1^k = 2\eta(\delta^k - \mathbb{E}_k[\delta^k])$ and
$r_2^k = 2(p u^k + (1 - p) w^k - w^{k+1})$ in Theorem 1. -/
theorem svogs_cc_martingale_variance_bounds
    {n b K : ℕ} (hn : 0 < n) (hb : 0 < b) {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {δ η γ p : ℝ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h4η2 : 4 * η ^ 2 * δ ^ 2 / (b : ℝ) ≤ γ / 4)
    (hsim : IsMeanSquaredSimilar F δ)
    (z₀ : SaddleSpace X Y)
    (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y) :
    (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      ‖(2 * η) • (svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev (ω k).1 -
        svogsDeltaMean hn F 1 st.zCurr st.zPrev)‖ ^ 2)) ≤
      γ * (
        (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          ‖st.wCurr - exactSol st (ω k).1‖ ^ 2)) +
        (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          ‖st.zCurr - exactSol st (ω k).1‖ ^ 2)) +
        2 * (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          ‖solver st (ω k).1 - exactSol st (ω k).1‖ ^ 2))) ∧
    (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      let u := solver st (ω k).1
      let wNext := if (ω k).2 then u else st.wCurr
      ‖(2 : ℝ) • (p • u + (1 - p) • st.wCurr - wNext)‖ ^ 2)) ≤
      8 * p * (
        (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          ‖st.wCurr - exactSol st (ω k).1‖ ^ 2)) +
        (∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          ‖solver st (ω k).1 - exactSol st (ω k).1‖ ^ 2))) := by
  refine ⟨?_, svogs_cc_sum_r2_sq hn hp0 hp1 z₀ exactSol solver⟩
  have hv := svogs_cc_sum_var_delta (K := K) hn hb hγ0 hp0 hp1 h4η2 hsim z₀ exactSol solver
  have heq4 : ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      ‖(2 * η) • (svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev (ω k).1 -
        svogsDeltaMean hn F 1 st.zCurr st.zPrev)‖ ^ 2) =
      4 * ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        η ^ 2 * ‖svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev (ω k).1 -
          svogsDeltaMean hn F 1 st.zCurr st.zPrev‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [svogsExp_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * η), mul_pow]
    ring
  linarith

private lemma svogs_cc_pointwise_sup_bound
    {n b K : ℕ} (hn : 0 < n) (hK : 0 < K)
    {Z : Set (SaddleSpace X Y)}
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {L δ η γ p D F0max ε : ℝ}
    (hL : 0 ≤ L) (hδ : 0 < δ) (hη : 0 < η) (hη32 : η ≤ (32 * δ)⁻¹)
    (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (hp0 : 0 < p) (hγp : γ / p = 1)
    (hD : 0 ≤ D) (hF0 : 0 ≤ F0max) (hε : 0 < ε)
    (hdiam : HasDiameterBound Z D)
    (hF_smooth : IsSmoothOp (avgOp F) L)
    (hF0_smooth : IsSmoothOp (F ⟨0, hn⟩) L)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (hFavg_bound : ∀ z ∈ Z, ‖avgOp F z‖ ≤ L * D + F0max)
    (z₀ : SaddleSpace X Y) (hz₀_mem : z₀ ∈ Z)
    (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (hexact_mem : ∀ st S, exactSol st S ∈ Z)
    (hsol_mem : ∀ st S, solver st S ∈ Z)
    (hopt : ∀ st S, ∀ z ∈ Z, 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
        (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S))
      (z - exactSol st S))
    (herr_zeta : ∀ st S, ‖solver st S - exactSol st S‖ ^ 2 ≤ ccZeta η L δ D F0max ε)
    (ω : SVOGSOutcome n b K) :
    let r₁ : Fin K → SaddleSpace X Y := fun k ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      (2 * η) • (svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev (ω k).1 -
        svogsDeltaMean hn F 1 st.zCurr st.zPrev)
    let r₂ : Fin K → SaddleSpace X Y := fun k ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      let u := solver st (ω k).1
      let wNext := if (ω k).2 then u else st.wCurr
      (2 : ℝ) • (p • u + (1 - p) • st.wCurr - wNext)
    let noiseZ0 : ℝ := ∑ k : Fin K,
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      let S := (ω k).1
      let u := solver st S
      let wNext := if (ω k).2 then u else st.wCurr
      8 * η ^ 2 * ‖svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S -
          svogsDeltaMean hn F 1 st.zCurr st.zPrev‖ ^ 2 -
      inner ℝ (r₁ k) st.zCurr +
      (‖wNext - z₀‖ ^ 2 - p * ‖u - z₀‖ ^ 2 - (1 - p) * ‖st.wCurr - z₀‖ ^ 2) -
      inner ℝ (r₂ k) z₀ + (3 / 4 : ℝ) * (η * ε)
    (2 * η * (K : ℝ)) * sSup ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      let u := solver st (ω k).1
      inner ℝ (avgOp F u) (u - z)) '' Z) ≤
      2 * D ^ 2 + noiseZ0 +
      sSup ((fun z ↦ ∑ k : Fin K, inner ℝ (r₁ k) z) '' Z) +
      sSup ((fun z ↦ ∑ k : Fin K, inner ℝ (r₂ k) z) '' Z) := by
  intro r₁ r₂ noiseZ0
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h2ηK_pos : 0 < 2 * η * (K : ℝ) := by positivity
  have hZ_ne : Z.Nonempty := ⟨z₀, hz₀_mem⟩
  have hDF_nn : 0 ≤ L * D + F0max := by positivity
  have hz_norm_le : ∀ z ∈ Z, ‖z‖ ≤ ‖z₀‖ + D := fun z hz ↦ by
    have htri : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
      simpa [add_sub_cancel] using norm_add_le z₀ (z - z₀)
    linarith [hdiam z hz z₀ hz₀_mem]
  have hbdd1 : BddAbove ((fun z ↦ ∑ k : Fin K, inner ℝ (r₁ k) z) '' Z) := by
    refine ⟨∑ k : Fin K, (‖r₁ k‖ * (‖z₀‖ + D)), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 := le_trans (le_abs_self _) (abs_real_inner_le_norm (r₁ k) z)
    exact le_trans h1 (mul_le_mul_of_nonneg_left (hz_norm_le z hz) (norm_nonneg _))
  have hbdd2 : BddAbove ((fun z ↦ ∑ k : Fin K, inner ℝ (r₂ k) z) '' Z) := by
    refine ⟨∑ k : Fin K, (‖r₂ k‖ * (‖z₀‖ + D)), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 := le_trans (le_abs_self _) (abs_real_inner_le_norm (r₂ k) z)
    exact le_trans h1 (mul_le_mul_of_nonneg_left (hz_norm_le z hz) (norm_nonneg _))
  suffices hbound_all : ∀ z ∈ Z,
      (2 * η * (K : ℝ)) * ((K : ℝ)⁻¹ * ∑ k : Fin K,
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        let u := solver st (ω k).1
        inner ℝ (avgOp F u) (u - z)) ≤
      2 * D ^ 2 + noiseZ0 +
      sSup ((fun z' ↦ ∑ k : Fin K, inner ℝ (r₁ k) z') '' Z) +
      sSup ((fun z' ↦ ∑ k : Fin K, inner ℝ (r₂ k) z') '' Z) by
    set B := 2 * D ^ 2 + noiseZ0 +
      sSup ((fun z' ↦ ∑ k : Fin K, inner ℝ (r₁ k) z') '' Z) +
      sSup ((fun z' ↦ ∑ k : Fin K, inner ℝ (r₂ k) z') '' Z)
    have hsSup_le : sSup ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        let u := solver st (ω k).1
        inner ℝ (avgOp F u) (u - z)) '' Z) ≤ B / (2 * η * (K : ℝ)) := by
      refine csSup_le (hZ_ne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [le_div_iff₀ h2ηK_pos, mul_comm]
      exact hbound_all z hz
    have hmul := mul_le_mul_of_nonneg_left hsSup_le h2ηK_pos.le
    rwa [mul_div_cancel₀ _ h2ηK_pos.ne'] at hmul
  intro z hz
  have hcancel_K : (2 * η * (K : ℝ)) * ((K : ℝ)⁻¹ * ∑ k : Fin K,
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      let u := solver st (ω k).1
      inner ℝ (avgOp F u) (u - z)) =
      ∑ k : Fin K, 2 * η * inner ℝ
        (avgOp F (solver (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1))
        (solver (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1 - z) := by
    rw [← mul_assoc, mul_assoc (2 * η), mul_inv_cancel₀ hKR.ne', mul_one, Finset.mul_sum]
  rw [hcancel_K]
  let noiseTerm : Fin K → ℝ := fun k ↦
    let st := svogsTraj z₀ solver ω k.val k.isLt.le
    let S := (ω k).1
    let u := solver st S
    let wNext := if (ω k).2 then u else st.wCurr
    8 * η ^ 2 * ‖svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S -
        svogsDeltaMean hn F 1 st.zCurr st.zPrev‖ ^ 2 -
    inner ℝ (r₁ k) st.zCurr +
    (‖wNext - z₀‖ ^ 2 - p * ‖u - z₀‖ ^ 2 - (1 - p) * ‖st.wCurr - z₀‖ ^ 2) -
    inner ℝ (r₂ k) z₀ + (3 / 4 : ℝ) * (η * ε)
  have hstep_k : ∀ k : Fin K,
      2 * η * inner ℝ
        (avgOp F (solver (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1))
        (solver (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1 - z) ≤
      (ccPointwisePotential (avgDiffOp hn F) η γ p z (svogsTraj z₀ solver ω k.val k.isLt.le) -
        ccPointwisePotential (avgDiffOp hn F) η γ p z (svogsTraj z₀ solver ω (k.val + 1) k.isLt)) +
      noiseTerm k + inner ℝ (r₁ k) z + inner ℝ (r₂ k) z := by
    intro k
    set st := svogsTraj z₀ solver ω k.val k.isLt.le
    set S := (ω k).1
    set uHat := exactSol st S
    set u := solver st S
    set wNext := if (ω k).2 then u else st.wCurr
    have hp_step := svogs_cc_pathwise_step hn hL hδ hη hη32 hγ0 hγ8 hp0
      hD hDF_nn hF_smooth hF0_smooth hG st
      (svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S) uHat u wNext z
      (hopt st S z hz)
      (hdiam uHat (hexact_mem st S) z hz)
      (hdiam u (hsol_mem st S) z hz)
      (hFavg_bound u (hsol_mem st S))
    have herr_k := svogs_cc_err_step_le hL hη hD hF0 hε uHat u (herr_zeta st S)
    have hstNext_eq : svogsTraj z₀ solver ω (k.val + 1) k.isLt = ⟨u, st.zCurr, st.wCurr, wNext⟩ :=
      rfl
    have hr1_split : inner ℝ ((2 * η) • (svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S -
        svogsDeltaMean hn F 1 st.zCurr st.zPrev)) (z - st.zCurr) =
        inner ℝ (r₁ k) z - inner ℝ (r₁ k) st.zCurr :=
      inner_sub_right _ z st.zCurr
    have hsnap_k := svogs_cc_snap_inner p u st.wCurr z₀ z (ω k).2
    dsimp only at hsnap_k hp_step
    rw [hγp, one_mul] at hp_step
    rw [hstNext_eq]
    dsimp only [noiseTerm]
    linarith [hp_step, herr_k, hr1_split, hsnap_k]
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hstep_k k
  have htele_pot : ∑ k : Fin K,
      (ccPointwisePotential (avgDiffOp hn F) η γ p z (svogsTraj z₀ solver ω k.val k.isLt.le) -
       ccPointwisePotential (avgDiffOp hn F) η γ p z (svogsTraj z₀ solver ω (k.val + 1) k.isLt)) =
      ccPointwisePotential (avgDiffOp hn F) η γ p z (SVOGSState.init z₀) -
      ccPointwisePotential (avgDiffOp hn F) η γ p z (svogsTraj z₀ solver ω K le_rfl) := by
    let φ : ℕ → ℝ := fun m ↦
      if hm : m ≤ K then
        ccPointwisePotential (avgDiffOp hn F) η γ p z (svogsTraj z₀ solver ω m hm)
      else 0
    have hfin := Fin.sum_univ_eq_sum_range (fun j ↦ φ j - φ (j + 1)) K
    have hcongr : ∑ k : Fin K,
        (ccPointwisePotential (avgDiffOp hn F) η γ p z (svogsTraj z₀ solver ω k.val k.isLt.le) -
         ccPointwisePotential (avgDiffOp hn F) η γ p z
           (svogsTraj z₀ solver ω (k.val + 1) k.isLt)) =
        ∑ k : Fin K, (φ k.val - φ (k.val + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp only [φ, k.isLt.le, Nat.succ_le_of_lt k.isLt, ↓reduceDIte]
    rw [hcongr, hfin, Finset.sum_range_sub' φ K]
    simp only [φ, Nat.zero_le, le_rfl, ↓reduceDIte, svogsTraj_zero]
  have hpot_init : ccPointwisePotential (avgDiffOp hn F) η γ p z (SVOGSState.init z₀) ≤
      2 * D ^ 2 := by
    rw [ccPointwisePotential_init, hγp]
    have h1 : 1 - γ + 1 ≤ 2 := by linarith
    have h2 : ‖z₀ - z‖ ^ 2 ≤ D ^ 2 := by
      have hd := hdiam z₀ hz₀_mem z hz
      nlinarith [norm_nonneg (z₀ - z)]
    nlinarith [sq_nonneg ‖z₀ - z‖]
  have hpot_K_nn := ccPointwisePotential_nonneg hδ hη hη32 hγ0 hγ8 hp0 hG z
    (svogsTraj z₀ solver ω K le_rfl)
  have hsup1 : ∑ k : Fin K, inner ℝ (r₁ k) z ≤
      sSup ((fun z' ↦ ∑ k : Fin K, inner ℝ (r₁ k) z') '' Z) :=
    le_csSup hbdd1 ⟨z, hz, rfl⟩
  have hsup2 : ∑ k : Fin K, inner ℝ (r₂ k) z ≤
      sSup ((fun z' ↦ ∑ k : Fin K, inner ℝ (r₂ k) z') '' Z) :=
    le_csSup hbdd2 ⟨z, hz, rfl⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, htele_pot] at hsum_le
  have hnoise_eq : ∑ k : Fin K, noiseTerm k = noiseZ0 := rfl
  rw [hnoise_eq] at hsum_le
  linarith

private lemma svogs_cc_martingale_and_noise_bounds
    {n b K : ℕ} (hn : 0 < n) (hb : 0 < b)
    {Z : Set (SaddleSpace X Y)} (hZ_ne : Z.Nonempty)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {δ η γ p D ε : ℝ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h4η2 : 4 * η ^ 2 * δ ^ 2 / (b : ℝ) ≤ γ / 4)
    (hsim : IsMeanSquaredSimilar F δ)
    (z₀ : SaddleSpace X Y)
    (hRsq : ∀ z ∈ Z, ‖z₀ - z‖ ^ 2 ≤ D ^ 2)
    (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y) :
    let r₁ : Fin K → SVOGSOutcome n b K → SaddleSpace X Y := fun k ω ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      (2 * η) • (svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev (ω k).1 -
        svogsDeltaMean hn F 1 st.zCurr st.zPrev)
    let r₂ : Fin K → SVOGSOutcome n b K → SaddleSpace X Y := fun k ω ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      let u := solver st (ω k).1
      let wNext := if (ω k).2 then u else st.wCurr
      (2 : ℝ) • (p • u + (1 - p) • st.wCurr - wNext)
    let noiseZ0 : SVOGSOutcome n b K → ℝ := fun ω ↦
      ∑ k : Fin K,
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        let S := (ω k).1
        let u := solver st S
        let wNext := if (ω k).2 then u else st.wCurr
        8 * η ^ 2 * ‖svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S -
            svogsDeltaMean hn F 1 st.zCurr st.zPrev‖ ^ 2 -
        inner ℝ (r₁ k ω) st.zCurr +
        (‖wNext - z₀‖ ^ 2 - p * ‖u - z₀‖ ^ 2 - (1 - p) * ‖st.wCurr - z₀‖ ^ 2) -
        inner ℝ (r₂ k ω) z₀ + (3 / 4 : ℝ) * (η * ε)
    let S_z : ℝ := ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      ‖st.zCurr - exactSol st (ω k).1‖ ^ 2)
    let S_w : ℝ := ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      ‖st.wCurr - exactSol st (ω k).1‖ ^ 2)
    let S_err : ℝ := ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      ‖solver st (ω k).1 - exactSol st (ω k).1‖ ^ 2)
    svogsExp p (fun ω ↦ sSup ((fun z ↦ ∑ k : Fin K, inner ℝ (r₁ k ω) z) '' Z)) ≤
      D ^ 2 + (1 / 4 : ℝ) * (γ * (S_w + S_z + 2 * S_err)) ∧
    svogsExp p (fun ω ↦ sSup ((fun z ↦ ∑ k : Fin K, inner ℝ (r₂ k ω) z) '' Z)) ≤
      2 * D ^ 2 + (1 / 8 : ℝ) * (8 * p * (S_w + S_err)) ∧
    svogsExp p noiseZ0 ≤
      2 * γ * (S_w + S_z + 2 * S_err) + (3 / 4 : ℝ) * (K : ℝ) * (η * ε) := by
  intro r₁ r₂ noiseZ0 S_z S_w S_err
  have hprob1 := svogsExp_const_one (n := n) (b := b) (K := K) hn p
  have hr1_cond : ∀ (k : Fin K) (ω : SVOGSOutcome n b K),
      uniformBatchExp (fun S : Fin b → Fin n ↦
        p • r₁ k (Function.update ω k (S, true)) +
        (1 - p) • r₁ k (Function.update ω k (S, false))) = 0 := by
    intro k ω
    set st := svogsTraj z₀ solver ω k.val k.isLt.le
    have hpt_r1 : ∀ S : Fin b → Fin n,
        p • r₁ k (Function.update ω k (S, true)) +
        (1 - p) • r₁ k (Function.update ω k (S, false)) =
        (2 * η) • (svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S -
          svogsDeltaMean hn F 1 st.zCurr st.zPrev) := by
      intro S
      simp only [r₁, svogsTraj_update_prefix, Function.update_self, st]
      module
    simp_rw [hpt_r1]
    rw [uniformBatchExp_def, ← Finset.smul_sum, smul_comm, ← uniformBatchExp_def]
    have hnb : ((n : ℝ) ^ b) ≠ 0 := pow_ne_zero b (Nat.cast_pos.mpr hn).ne'
    have hzero : uniformBatchExp (fun S : Fin b → Fin n ↦
        svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S -
        svogsDeltaMean hn F 1 st.zCurr st.zPrev) = 0 := by
      rw [uniformBatchExp_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_smul, inv_mul_cancel₀ hnb, one_smul]
      have hu := uniformBatchExp_svogsDelta (b := b) hn hb F 1 st.zCurr st.zPrev st.wPrev
      rw [uniformBatchExp_def] at hu
      rw [hu, sub_self]
    rw [hzero, smul_zero]
  have hr2_cond : ∀ (k : Fin K) (ω : SVOGSOutcome n b K),
      uniformBatchExp (fun S : Fin b → Fin n ↦
        p • r₂ k (Function.update ω k (S, true)) +
        (1 - p) • r₂ k (Function.update ω k (S, false))) = 0 := by
    intro k ω
    have hpt_r2 : ∀ S : Fin b → Fin n,
        p • r₂ k (Function.update ω k (S, true)) +
        (1 - p) • r₂ k (Function.update ω k (S, false)) = 0 := by
      intro S
      simp only [r₂, svogsTraj_update_prefix, Function.update_self, ↓reduceIte, Bool.false_eq_true]
      module
    simp_rw [hpt_r2]
    simp [uniformBatchExp_def]
  have haux_prefix : ∀ (r : Fin K → SVOGSOutcome n b K → SaddleSpace X Y)
      (hr_pre : ∀ (j : Fin K) (ω₁ ω₂ : SVOGSOutcome n b K),
        (∀ i : Fin K, i.val ≤ j.val → ω₁ i = ω₂ i) → r j ω₁ = r j ω₂)
      (β : ℝ) (m : ℕ) (ω₁ ω₂ : SVOGSOutcome n b K),
      (∀ i : Fin K, i.val < m → ω₁ i = ω₂ i) →
      auxMirrorSeq z₀ β (fun j ↦ if hj : j < K then r ⟨j, hj⟩ ω₁ else 0) m =
      auxMirrorSeq z₀ β (fun j ↦ if hj : j < K then r ⟨j, hj⟩ ω₂ else 0) m := by
    intro r hr_pre β m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro ω₁ ω₂ hlt
      simp only [auxMirrorSeq_succ]
      rw [ih ω₁ ω₂ (fun i hi ↦ hlt i (Nat.lt_succ_of_lt hi))]
      congr 2
      by_cases hmK : m < K
      · simp only [hmK, ↓reduceDIte]
        exact hr_pre ⟨m, hmK⟩ ω₁ ω₂ fun i hi ↦ hlt i (Nat.lt_succ_of_le hi)
      · simp [hmK]
  have hr1_pre : ∀ (j : Fin K) (ω₁ ω₂ : SVOGSOutcome n b K),
      (∀ i : Fin K, i.val ≤ j.val → ω₁ i = ω₂ i) → r₁ j ω₁ = r₁ j ω₂ := by
    intro j ω₁ ω₂ hle
    simp only [r₁]
    rw [svogs_traj_prefix_eq z₀ solver j.val j.isLt.le ω₁ ω₂ (fun i hi ↦ hle i hi.le), hle j le_rfl]
  have hr2_pre : ∀ (j : Fin K) (ω₁ ω₂ : SVOGSOutcome n b K),
      (∀ i : Fin K, i.val ≤ j.val → ω₁ i = ω₂ i) → r₂ j ω₁ = r₂ j ω₂ := by
    intro j ω₁ ω₂ hle
    simp only [r₂]
    rw [svogs_traj_prefix_eq z₀ solver j.val j.isLt.le ω₁ ω₂ (fun i hi ↦ hle i hi.le), hle j le_rfl]
  have hmart1 := svogsExp_sSup_sum_inner_le hp0 hp1 r₁ z₀ hZ_ne hRsq
    (β := 2) (by norm_num) hprob1 (fun k ↦
      svogsExp_inner_zero_of_prefix_mean_zero hn p k (r₁ k) _
        (fun ω₁ ω₂ hlt ↦ haux_prefix r₁ hr1_pre 2 k.val ω₁ ω₂ hlt) (hr1_cond k))
  have hmart2 := svogsExp_sSup_sum_inner_le hp0 hp1 r₂ z₀ hZ_ne hRsq
    (β := 4) (by norm_num) hprob1 (fun k ↦
      svogsExp_inner_zero_of_prefix_mean_zero hn p k (r₂ k) _
        (fun ω₁ ω₂ hlt ↦ haux_prefix r₂ hr2_pre 4 k.val ω₁ ω₂ hlt) (hr2_cond k))
  have hvar := svogs_cc_martingale_variance_bounds (K := K) hn hb hη hγ0 hp0 hp1 h4η2 hsim z₀
    exactSol solver
  have hsum_var_delta := svogs_cc_sum_var_delta (K := K) hn hb hγ0 hp0 hp1 h4η2 hsim z₀ exactSol
    solver
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hvar.1
    linarith [hmart1]
  · have h2 := hvar.2
    linarith [hmart2]
  · have hlin_sum : svogsExp p noiseZ0 =
        ∑ k : Fin K,
          (8 * svogsExp p (fun ω : SVOGSOutcome n b K ↦
              let st := svogsTraj z₀ solver ω k.val k.isLt.le
              let S := (ω k).1
              η ^ 2 * ‖svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S -
                svogsDeltaMean hn F 1 st.zCurr st.zPrev‖ ^ 2) -
           svogsExp p (fun ω : SVOGSOutcome n b K ↦
              inner ℝ (r₁ k ω) (svogsTraj z₀ solver ω k.val k.isLt.le).zCurr) +
           svogsExp p (fun ω : SVOGSOutcome n b K ↦
              let st := svogsTraj z₀ solver ω k.val k.isLt.le
              let u := solver st (ω k).1
              let wNext := if (ω k).2 then u else st.wCurr
              ‖wNext - z₀‖ ^ 2 - p * ‖u - z₀‖ ^ 2 - (1 - p) * ‖st.wCurr - z₀‖ ^ 2) -
           svogsExp p (fun ω : SVOGSOutcome n b K ↦ inner ℝ (r₂ k ω) z₀) +
           (3 / 4 : ℝ) * (η * ε) * svogsExp p (fun _ : SVOGSOutcome n b K ↦ (1 : ℝ))) := by
      simp only [noiseZ0, svogsExp_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ by ring
    have hz1 : ∀ k : Fin K,
        svogsExp p (fun ω : SVOGSOutcome n b K ↦
          inner ℝ (r₁ k ω) (svogsTraj z₀ solver ω k.val k.isLt.le).zCurr) = 0 := fun k ↦
      svogsExp_inner_zero_of_prefix_mean_zero hn p k (r₁ k) _
        (fun ω₁ ω₂ hlt ↦ by rw [svogs_traj_prefix_eq z₀ solver k.val k.isLt.le ω₁ ω₂ hlt])
        (hr1_cond k)
    have hz2 : ∀ k : Fin K,
        svogsExp p (fun ω : SVOGSOutcome n b K ↦ inner ℝ (r₂ k ω) z₀) = 0 := fun k ↦
      svogsExp_inner_zero_of_prefix_mean_zero hn p k (r₂ k) _
        (fun _ _ _ ↦ rfl) (hr2_cond k)
    have hz3 : ∀ k : Fin K,
        svogsExp p (fun ω : SVOGSOutcome n b K ↦
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          let u := solver st (ω k).1
          let wNext := if (ω k).2 then u else st.wCurr
          ‖wNext - z₀‖ ^ 2 - p * ‖u - z₀‖ ^ 2 - (1 - p) * ‖st.wCurr - z₀‖ ^ 2) = 0 := by
      intro k
      rw [svogs_exp_cond_step hn p k]
      have h0_ω : ∀ ω : SVOGSOutcome n b K,
          uniformBatchExp (fun S : Fin b → Fin n ↦
            p * (let st := svogsTraj z₀ solver (Function.update ω k (S, true)) k.val k.isLt.le
                 let u := solver st (Function.update ω k (S, true) k).1
                 let wNext := if (Function.update ω k (S, true) k).2 then u else st.wCurr
                 ‖wNext - z₀‖ ^ 2 - p * ‖u - z₀‖ ^ 2 - (1 - p) * ‖st.wCurr - z₀‖ ^ 2) +
            (1 - p) *
                (let st := svogsTraj z₀ solver (Function.update ω k (S, false)) k.val k.isLt.le
                 let u := solver st (Function.update ω k (S, false) k).1
                 let wNext := if (Function.update ω k (S, false) k).2 then u else st.wCurr
                 ‖wNext - z₀‖ ^ 2 - p * ‖u - z₀‖ ^ 2 - (1 - p) * ‖st.wCurr - z₀‖ ^ 2)) = 0 := by
        intro ω
        have h0_S : ∀ S : Fin b → Fin n,
            p * (let st' := svogsTraj z₀ solver (Function.update ω k (S, true)) k.val k.isLt.le
                 let u := solver st' (Function.update ω k (S, true) k).1
                 let wNext := if (Function.update ω k (S, true) k).2 then u else st'.wCurr
                 ‖wNext - z₀‖ ^ 2 - p * ‖u - z₀‖ ^ 2 - (1 - p) * ‖st'.wCurr - z₀‖ ^ 2) +
            (1 - p) *
                (let st' := svogsTraj z₀ solver (Function.update ω k (S, false)) k.val k.isLt.le
                 let u := solver st' (Function.update ω k (S, false) k).1
                 let wNext := if (Function.update ω k (S, false) k).2 then u else st'.wCurr
                 ‖wNext - z₀‖ ^ 2 - p * ‖u - z₀‖ ^ 2 - (1 - p) * ‖st'.wCurr - z₀‖ ^ 2) = 0 := by
          intro S
          simp only [svogsTraj_update_prefix, Function.update_self, ↓reduceIte, Bool.false_eq_true]
          ring
        simp_rw [h0_S]
        simp [uniformBatchExp_def]
      simp_rw [h0_ω]
      simp [svogsExp_def]
    rw [hlin_sum]
    simp_rw [hz1, hz2, hz3, hprob1, mul_one, sub_zero, add_zero]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith [hsum_var_delta]

private lemma cc_final_combine {γ K η ε D ζ S_z S_w S_err A B₁ B₂ B₃ : ℝ}
    (hγ_pos : 0 < γ) (hγ9 : γ ≤ 1 / 9) (hKR : 0 ≤ K)
    (hSz_nn : 0 ≤ S_z) (hSw_nn : 0 ≤ S_w) (hSerr_nn : 0 ≤ S_err)
    (hζ_small : ζ ≤ η * ε / 16) (hS_err_le : S_err ≤ K * ζ)
    (henergy : (1 / 16 : ℝ) * S_z + (γ / 2) * S_w ≤ 2 * D ^ 2 + K * (η * (ε / 40)))
    (hmono : A ≤ 2 * D ^ 2 + B₁ + B₂ + B₃)
    (hm1 : B₁ ≤ 2 * γ * (S_w + S_z + 2 * S_err) + (3 / 4 : ℝ) * K * (η * ε))
    (hm2 : B₂ ≤ D ^ 2 + (1 / 4 : ℝ) * (γ * (S_w + S_z + 2 * S_err)))
    (hnoise : B₃ ≤ 2 * D ^ 2 + (1 / 8 : ℝ) * (8 * γ * (S_w + S_err))) :
    A ≤ 20 * D ^ 2 + K * (η * ε) := by
  have h5γ_Serr : (4 * γ + (1 / 2 : ℝ) * γ + γ) * S_err ≤ (1 / 16 : ℝ) * K * (η * ε) := by
    have hγ_coeff : 4 * γ + (1 / 2 : ℝ) * γ + γ ≤ 1 := by linarith only [hγ9]
    have hstep1 : (4 * γ + (1 / 2 : ℝ) * γ + γ) * S_err ≤ 1 * (K * (η * ε / 16)) :=
      mul_le_mul hγ_coeff (le_trans hS_err_le (mul_le_mul_of_nonneg_left hζ_small hKR))
        hSerr_nn zero_le_one
    linarith only [hstep1, show 1 * (K * (η * ε / 16)) = (1 / 16 : ℝ) * K * (η * ε) by ring]
  have hSw_Sz_bound :
      2 * γ * (S_w + S_z) + (1 / 4 : ℝ) * (γ * (S_w + S_z)) + (1 / 8 : ℝ) * (8 * γ * S_w) ≤
      15 * D ^ 2 + (3 / 16 : ℝ) * K * (η * ε) := by
    have h1 := mul_le_mul_of_nonneg_right
      (show (9 / 4 : ℝ) * γ ≤ (15 / 2 : ℝ) * (1 / 16 : ℝ) by linarith only [hγ9]) hSz_nn
    have h2 := mul_le_mul_of_nonneg_right
      (show (13 / 4 : ℝ) * γ ≤ (15 / 2 : ℝ) * (γ / 2) by linarith only [hγ_pos]) hSw_nn
    have h3 := mul_le_mul_of_nonneg_left henergy (by norm_num : (0 : ℝ) ≤ 15 / 2)
    have hlin : 2 * γ * (S_w + S_z) + (1 / 4 : ℝ) * (γ * (S_w + S_z)) +
        (1 / 8 : ℝ) * (8 * γ * S_w) = (9 / 4 : ℝ) * γ * S_z + (13 / 4 : ℝ) * γ * S_w := by ring
    have hrhs : (15 / 2 : ℝ) * ((1 / 16 : ℝ) * S_z + (γ / 2) * S_w) =
        (15 / 2 : ℝ) * (1 / 16 : ℝ) * S_z + (15 / 2 : ℝ) * (γ / 2) * S_w := by ring
    have h3rhs : (15 / 2 : ℝ) * (2 * D ^ 2 + K * (η * (ε / 40))) =
        15 * D ^ 2 + (3 / 16 : ℝ) * K * (η * ε) := by ring
    linarith only [h1, h2, h3, hlin, hrhs, h3rhs]
  have hsum_alg :
      2 * D ^ 2 +
        (2 * γ * (S_w + S_z + 2 * S_err) + (3 / 4 : ℝ) * K * (η * ε)) +
        (D ^ 2 + (1 / 4 : ℝ) * (γ * (S_w + S_z + 2 * S_err))) +
        (2 * D ^ 2 + (1 / 8 : ℝ) * (8 * γ * (S_w + S_err))) =
      5 * D ^ 2 +
        (2 * γ * (S_w + S_z) + (1 / 4 : ℝ) * (γ * (S_w + S_z)) + (1 / 8 : ℝ) * (8 * γ * S_w)) +
        (4 * γ + (1 / 2 : ℝ) * γ + γ) * S_err + (3 / 4 : ℝ) * K * (η * ε) := by ring
  linarith only [hmono, hm1, hm2, hnoise, hSw_Sz_bound, h5γ_Serr, hsum_alg]

/-- **Theorem 1** — Convex-Concave Convergence of SVOGS:
under Assumptions 1, 2, 3, 4, and 6 (or mean-squared $\delta$-similarity + server
$\delta$-similarity) with $0 < \delta \le L$, $D > 0$, $\varepsilon > 0$, $K \ge 1$, and the exact
SVOGS parameter schedule $b = \lceil\sqrt{n}\rceil$, $\gamma = p = (\sqrt{n} + 8)^{-1}$,
$\eta = \min\{\sqrt{\gamma b}/(4\delta), 1/(32\delta)\}$, $\alpha = 1$, and uniform subproblem
accuracy $\|u^k - \hat{u}^k\|^2 \le \zeta_{\mathrm{tot}} = \mathrm{ccTotalZeta}(\eta, L, \delta,
\gamma, D, F_{0,\max}, \varepsilon)$ (achievable by a fixed number of Extragradient steps),
$$\mathbb{E}\Bigl[\sup_{z \in \mathcal{Z}} \frac{1}{K} \sum_{k=0}^{K-1}
  \langle F(u^k), u^k - z \rangle\Bigr] \le \frac{10 D^2}{\eta K} + \frac{\varepsilon}{2},$$
and consequently for the ergodic average $u_{\mathrm{avg}}^K = \frac{1}{K}\sum_{k=0}^{K-1} u^k$,
$$\mathbb{E}\bigl[\mathrm{Gap}(u_{\mathrm{avg}}^K)\bigr]
  \le \frac{10 D^2}{\eta K} + \frac{\varepsilon}{2}.$$
-/
theorem svogs_convergence_cc
    {n : ℕ} (hn : 0 < n)
    {Xset : Set X} {Yset : Set Y}
    (hX_ne : Xset.Nonempty) (hY_ne : Yset.Nonempty)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {L δ D ε : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) (hD : 0 < D) (hε : 0 < ε)
    (hdiam : HasDiameterBound (prodConstraint Xset Yset) D)
    (hsmooth : ∀ i, IsSmoothOp (F i) L)
    (hcc : IsConvexConcave f (avgOp F))
    (hX_conv : Convex ℝ Xset) (hY_conv : Convex ℝ Yset)
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar z₀ : SaddleSpace X Y)
    (hzStar_mem : zStar ∈ prodConstraint Xset Yset)
    (hz₀_mem : z₀ ∈ prodConstraint Xset Yset)
    (hvi : ∀ z ∈ prodConstraint Xset Yset, 0 ≤ inner ℝ (avgOp F zStar) (z - zStar))
    {K : ℕ} (hK : 0 < K) :
    let Z := prodConstraint Xset Yset
    let b : ℕ := Nat.ceil (Real.sqrt n)
    let γ : ℝ := (Real.sqrt n + 8)⁻¹
    let p : ℝ := γ
    let η : ℝ := min (Real.sqrt (γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let F0max : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖F i z₀‖)
    let ζ : ℝ := ccTotalZeta η L δ γ D F0max ε
    ∀ (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y),
      (∀ st S, exactSol st S ∈ Z) →
      (∀ st S, solver st S ∈ Z) →
      (∀ st S, ∀ z ∈ Z, 0 ≤ inner ℝ
        (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
          (((1 - γ) • st.zCurr + γ • st.wCurr) -
            η • svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S))
        (z - exactSol st S)) →
      (∀ st S, ‖solver st S - exactSol st S‖ ^ 2 ≤ ζ) →
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        sSup ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          let u := solver st (ω k).1
          inner ℝ (avgOp F u) (u - z)) '' Z)) ≤
        10 * D ^ 2 / (η * (K : ℝ)) + ε / 2 ∧
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        dualityGap Xset Yset f (((K : ℝ)⁻¹) • ∑ k : Fin K,
          solver (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1)) ≤
        10 * D ^ 2 / (η * (K : ℝ)) + ε / 2 := by
  intro Z b γ p η F0max ζ exactSol solver hexact_mem hsol_mem hopt herr_zeta
  have hL_pos : 0 < L := lt_of_lt_of_le hδ hδL
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hZ_ne : Z.Nonempty := ⟨z₀, hz₀_mem⟩
  obtain ⟨hb_pos, hγ_pos, hγ9, hγ8, hp0, hp1, hη_pos, hη32, hcond1, hcond2, h4η2⟩ :=
    svogs_cc_params_valid hn hδ
  have hF_smooth : IsSmoothOp (avgOp F) L := isSmoothOp_avgOp hn hsmooth
  have hF0_smooth : IsSmoothOp (F ⟨0, hn⟩) L := hsmooth ⟨0, hn⟩
  have hF0_nn : 0 ≤ F0max := le_trans (norm_nonneg (F ⟨0, hn⟩ z₀))
    (Finset.le_sup' (fun i ↦ ‖F i z₀‖) (Finset.mem_univ ⟨0, hn⟩))
  have hζ_le_cc : ζ ≤ ccZeta η L δ D F0max ε := min_le_left _ _
  have hζ_le_en : ζ ≤ ccEnergyZeta η δ γ D ε := min_le_right _ _
  set D_F : ℝ := L * D + F0max
  have hDF_nn : 0 ≤ D_F := by positivity
  have hFi_bound : ∀ i : Fin n, ∀ z ∈ Z, ‖F i z‖ ≤ D_F := by
    intro i z hz
    have htri : ‖F i z‖ ≤ ‖F i z - F i z₀‖ + ‖F i z₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (F i z - F i z₀) (F i z₀)
    have h1 : ‖F i z - F i z₀‖ ≤ L * D :=
      le_trans (hsmooth i z z₀) (mul_le_mul_of_nonneg_left (hdiam z hz z₀ hz₀_mem) hL_pos.le)
    have h2 : ‖F i z₀‖ ≤ F0max := Finset.le_sup' (fun j ↦ ‖F j z₀‖) (Finset.mem_univ i)
    linarith
  have hFavg_bound : ∀ z ∈ Z, ‖avgOp F z‖ ≤ D_F := by
    intro z hz
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [avgOp_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnR.le)]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, F i z‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖F i z‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hnR.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, D_F :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hFi_bound i z hz)
            (inv_nonneg.mpr hnR.le)
      _ = D_F := by
          simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hnR.ne']
  suffices hmain :
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        sSup ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          let u := solver st (ω k).1
          inner ℝ (avgOp F u) (u - z)) '' Z)) ≤
        10 * D ^ 2 / (η * (K : ℝ)) + ε / 2 by
    refine ⟨hmain, ?_⟩
    have hgap_pt : ∀ ω : SVOGSOutcome n b K,
        dualityGap Xset Yset f (((K : ℝ)⁻¹) • ∑ k : Fin K,
          solver (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1) ≤
        sSup ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          let u := solver st (ω k).1
          inner ℝ (avgOp F u) (u - z)) '' Z) := by
      intro ω
      set uSeq : Fin K → SaddleSpace X Y := fun k ↦
        solver (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1
      have hbdd_sup : BddAbove ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
          inner ℝ (avgOp F (uSeq k)) (uSeq k - z)) '' Z) := by
        refine ⟨D_F * D, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        dsimp only
        have hterm : ∀ k : Fin K, inner ℝ (avgOp F (uSeq k)) (uSeq k - z) ≤ D_F * D := by
          intro k
          have hu_mem : uSeq k ∈ Z := hsol_mem _ _
          have h1 := le_trans (le_abs_self _)
            (abs_real_inner_le_norm (avgOp F (uSeq k)) (uSeq k - z))
          have h2 := mul_le_mul (hFavg_bound (uSeq k) hu_mem) (hdiam (uSeq k) hu_mem z hz)
            (norm_nonneg _) hDF_nn
          linarith
        calc (K : ℝ)⁻¹ * ∑ k : Fin K, inner ℝ (avgOp F (uSeq k)) (uSeq k - z)
            ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, (D_F * D) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k)
                (inv_nonneg.mpr hKR.le)
          _ = D_F * D := by
              simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hKR.ne']
      exact dualityGap_avg_le_of_convexConcave hcc hX_ne hY_ne hK uSeq
        hX_conv hY_conv
        (fun k ↦ hsol_mem _ _) (fun z hz ↦ le_csSup hbdd_sup ⟨z, hz, rfl⟩)
    refine le_trans ?_ hmain
    rw [svogsExp_def, svogsExp_def]
    exact Finset.sum_le_sum fun ω _ ↦
      mul_le_mul_of_nonneg_left (hgap_pt ω) (svogsOutcomeProb_nonneg hp0.le hp1 ω)
  have h2ηK_pos : 0 < 2 * η * (K : ℝ) := by positivity
  have hγ_div_p : γ / p = 1 := div_self hp0.ne'
  have hprob1 := svogsExp_const_one (n := n) (b := b) (K := K) hn p
  have hRsq : ∀ z ∈ Z, ‖z₀ - z‖ ^ 2 ≤ D ^ 2 := fun z hz ↦ by
    have hd := hdiam z₀ hz₀_mem z hz
    nlinarith [norm_nonneg (z₀ - z)]
  have hpt_sup := fun ω ↦ svogs_cc_pointwise_sup_bound hn hK hL_pos.le hδ hη_pos hη32 hγ_pos.le hγ8
    hp0 hγ_div_p hD.le hF0_nn hε hdiam hF_smooth hF0_smooth hG hFavg_bound z₀ hz₀_mem exactSol
    solver hexact_mem hsol_mem hopt (fun st S ↦ le_trans (herr_zeta st S) hζ_le_cc) ω
  obtain ⟨hm1_val, hm2_val, hexp_noise⟩ := svogs_cc_martingale_and_noise_bounds (K := K) hn hb_pos
    hZ_ne hη_pos hγ_pos.le hp0.le hp1 h4η2 hsim z₀ hRsq exactSol solver (ε := ε)
  set S_z : ℝ := ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
    let st := svogsTraj z₀ solver ω k.val k.isLt.le
    ‖st.zCurr - exactSol st (ω k).1‖ ^ 2)
  set S_w : ℝ := ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
    let st := svogsTraj z₀ solver ω k.val k.isLt.le
    ‖st.wCurr - exactSol st (ω k).1‖ ^ 2)
  set S_err : ℝ := ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
    let st := svogsTraj z₀ solver ω k.val k.isLt.le
    ‖solver st (ω k).1 - exactSol st (ω k).1‖ ^ 2)
  have henergy : (1 / 16 : ℝ) * S_z + (γ / 2) * S_w ≤ 2 * D ^ 2 + (K : ℝ) * (η * (ε / 40)) := by
    have he := svogs_cc_energy_sum_abs hn hb_pos hδ hη_pos hη32 hγ_pos.le hγ8 hp0 hp1 hD.le
      hcond1 hcond2 hcc hsim hG zStar z₀ exactSol solver
      (fun st S ↦ hopt st S zStar hzStar_mem)
      (fun st S ↦ hvi _ (hexact_mem st S))
      (fun st S ↦ hdiam _ (hexact_mem st S) zStar hzStar_mem)
      herr_zeta K
    have heq_lhs : ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        let S := (ω k).1
        (1 / 16 : ℝ) * ‖st.zCurr - exactSol st S‖ ^ 2 +
        (γ / 2) * ‖st.wCurr - exactSol st S‖ ^ 2) =
        (1 / 16 : ℝ) * S_z + (γ / 2) * S_w := by
      simp only [S_z, S_w, svogsExp_def, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [heq_lhs, hγ_div_p] at he
    have hz0_star := hRsq zStar hzStar_mem
    have h2γ : (1 - γ + 1) * ‖z₀ - zStar‖ ^ 2 ≤ 2 * D ^ 2 := by
      nlinarith [sq_nonneg ‖z₀ - zStar‖]
    have hadd_le := ccEnergyZeta_add_le hη_pos hδ hγ_pos.le hD hε hζ_le_en
    have hKadd : (K : ℝ) * (η * ((2 * δ * D + 2 * D / η) * Real.sqrt ζ +
        (128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η)) * ζ)) ≤
        (K : ℝ) * (η * (ε / 40)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadd_le hη_pos.le) hKR.le
    linarith only [he, h2γ, hKadd]
  have hS_err_le : S_err ≤ (K : ℝ) * ζ := by
    calc S_err ≤ ∑ _k : Fin K, svogsExp p (fun _ : SVOGSOutcome n b K ↦ ζ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [svogsExp_def, svogsExp_def]
          exact Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (herr_zeta _ _) (svogsOutcomeProb_nonneg hp0.le hp1 ω)
      _ = ∑ _k : Fin K, ζ := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          have h : svogsExp p (fun _ : SVOGSOutcome n b K ↦ ζ) =
              ζ * svogsExp p (fun _ : SVOGSOutcome n b K ↦ (1 : ℝ)) := by
            simp only [svogsExp_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_one, mul_comm]
          rw [h, hprob1, mul_one]
      _ = (K : ℝ) * ζ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hζ_small : ζ ≤ η * ε / 16 := by
    have h1 : ζ ≤ η * ε / (8 * (16 * η ^ 2 * δ ^ 2 + 2)) := le_trans hζ_le_cc (min_le_right _ _)
    have hden : (16 : ℝ) ≤ 8 * (16 * η ^ 2 * δ ^ 2 + 2) := by
      have hsq : 0 ≤ η ^ 2 * δ ^ 2 := by positivity
      linarith only [hsq]
    exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden)
  have hSz_nn : 0 ≤ S_z := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun ω _ ↦
    mul_nonneg (svogsOutcomeProb_nonneg hp0.le hp1 ω) (sq_nonneg _)
  have hSw_nn : 0 ≤ S_w := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun ω _ ↦
    mul_nonneg (svogsOutcomeProb_nonneg hp0.le hp1 ω) (sq_nonneg _)
  have hSerr_nn : 0 ≤ S_err := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun ω _ ↦
    mul_nonneg (svogsOutcomeProb_nonneg hp0.le hp1 ω) (sq_nonneg _)
  have hexp_sup :
      (2 * η * (K : ℝ)) * svogsExp p (fun ω : SVOGSOutcome n b K ↦
        sSup ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          let u := solver st (ω k).1
          inner ℝ (avgOp F u) (u - z)) '' Z)) ≤
      20 * D ^ 2 + (K : ℝ) * (η * ε) := by
    have hmono := Finset.sum_le_sum (s := Finset.univ) fun ω _ ↦
      mul_le_mul_of_nonneg_left (hpt_sup ω) (svogsOutcomeProb_nonneg hp0.le hp1 ω)
    have hL_pull : ∑ ω : SVOGSOutcome n b K, svogsOutcomeProb p ω *
        ((2 * η * (K : ℝ)) * sSup ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          let u := solver st (ω k).1
          inner ℝ (avgOp F u) (u - z)) '' Z)) =
        (2 * η * (K : ℝ)) * svogsExp p (fun ω : SVOGSOutcome n b K ↦
          sSup ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
            let st := svogsTraj z₀ solver ω k.val k.isLt.le
            let u := solver st (ω k).1
            inner ℝ (avgOp F u) (u - z)) '' Z)) := by
      simp only [svogsExp_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    have hsplit4 : ∀ (f₁ f₂ f₃ f₄ : SVOGSOutcome n b K → ℝ),
        ∑ ω : SVOGSOutcome n b K, svogsOutcomeProb p ω * (f₁ ω + f₂ ω + f₃ ω + f₄ ω) =
        (∑ ω, svogsOutcomeProb p ω * f₁ ω) + (∑ ω, svogsOutcomeProb p ω * f₂ ω) +
        (∑ ω, svogsOutcomeProb p ω * f₃ ω) + (∑ ω, svogsOutcomeProb p ω * f₄ ω) :=
      fun f₁ f₂ f₃ f₄ ↦ by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_add]
    have h2D2 : ∑ ω : SVOGSOutcome n b K, svogsOutcomeProb p ω * (2 * D ^ 2) = 2 * D ^ 2 := by
      have h : ∑ ω : SVOGSOutcome n b K, svogsOutcomeProb p ω * (2 * D ^ 2) =
          (2 * D ^ 2) * svogsExp p (fun _ : SVOGSOutcome n b K ↦ (1 : ℝ)) := by
        simp only [svogsExp_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_one, mul_comm]
      rw [h, hprob1, mul_one]
    rw [hL_pull, hsplit4, h2D2] at hmono
    rw [svogsExp_def] at hm1_val hm2_val hexp_noise
    exact cc_final_combine hγ_pos hγ9 hKR.le hSz_nn hSw_nn hSerr_nn hζ_small hS_err_le henergy
      hmono hexp_noise hm1_val hm2_val
  have hη_ne : η ≠ 0 := hη_pos.ne'
  calc svogsExp p (fun ω : SVOGSOutcome n b K ↦
        sSup ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          let u := solver st (ω k).1
          inner ℝ (avgOp F u) (u - z)) '' Z))
      = (2 * η * (K : ℝ))⁻¹ * ((2 * η * (K : ℝ)) *
          svogsExp p (fun ω : SVOGSOutcome n b K ↦
            sSup ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
              let st := svogsTraj z₀ solver ω k.val k.isLt.le
              let u := solver st (ω k).1
              inner ℝ (avgOp F u) (u - z)) '' Z))) := by
          field_simp [h2ηK_pos.ne', hη_ne, hKR.ne']
    _ ≤ (2 * η * (K : ℝ))⁻¹ * (20 * D ^ 2 + (K : ℝ) * (η * ε)) :=
          mul_le_mul_of_nonneg_left hexp_sup (inv_nonneg.mpr h2ηK_pos.le)
    _ = 10 * D ^ 2 / (η * (K : ℝ)) + ε / 2 := by
          field_simp [h2ηK_pos.ne', hη_ne, hKR.ne']; ring

/-- **Theorem 1** under the combined subproblem tolerance
$\|u^k - \hat{u}^k\|^2 \le \min\{\zeta, \hat{c}^{-1}\min\{\|\hat{u}^k - z^k\|,
\|\hat{u}^k - z^k\|^2\}\}$, reducing directly via `min_le_left` to `svogs_convergence_cc`. -/
theorem svogs_convergence_cc_of_min_tol
    {n : ℕ} (hn : 0 < n)
    {Xset : Set X} {Yset : Set Y}
    (hX_ne : Xset.Nonempty) (hY_ne : Yset.Nonempty)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {L δ D ε cHat : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) (hD : 0 < D) (hε : 0 < ε)
    (hdiam : HasDiameterBound (prodConstraint Xset Yset) D)
    (hsmooth : ∀ i, IsSmoothOp (F i) L)
    (hcc : IsConvexConcave f (avgOp F))
    (hX_conv : Convex ℝ Xset) (hY_conv : Convex ℝ Yset)
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar z₀ : SaddleSpace X Y)
    (hzStar_mem : zStar ∈ prodConstraint Xset Yset)
    (hz₀_mem : z₀ ∈ prodConstraint Xset Yset)
    (hvi : ∀ z ∈ prodConstraint Xset Yset, 0 ≤ inner ℝ (avgOp F zStar) (z - zStar))
    {K : ℕ} (hK : 0 < K) :
    let Z := prodConstraint Xset Yset; let b : ℕ := Nat.ceil (Real.sqrt n)
    let γ : ℝ := (Real.sqrt n + 8)⁻¹; let p : ℝ := γ
    let η : ℝ := min (Real.sqrt (γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let F0max : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖F i z₀‖)
    let ζ : ℝ := ccTotalZeta η L δ γ D F0max ε
    ∀ (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y),
      (∀ st S, exactSol st S ∈ Z) → (∀ st S, solver st S ∈ Z) →
      (∀ st S, ∀ z ∈ Z, 0 ≤ inner ℝ (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
          (((1 - γ) • st.zCurr +
            γ • st.wCurr) - η • svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S))
        (z - exactSol st S)) →
      (∀ st S, ‖solver st S - exactSol st S‖ ^ 2 ≤
        min ζ (cHat⁻¹ * min ‖exactSol st S - st.zCurr‖ (‖exactSol st S - st.zCurr‖ ^ 2))) →
      svogsExp p (fun ω : SVOGSOutcome n b K ↦ sSup ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
        let st := svogsTraj z₀ solver ω k.val k.isLt.le; let u := solver st (ω k).1
        inner ℝ (avgOp F u) (u - z)) '' Z)) ≤ 10 * D ^ 2 / (η * (K : ℝ)) + ε / 2 ∧
      svogsExp p (fun ω : SVOGSOutcome n b K ↦ dualityGap Xset Yset f (((K : ℝ)⁻¹) • ∑ k : Fin K,
        solver (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1)) ≤
        10 * D ^ 2 / (η * (K : ℝ)) + ε / 2 :=
  fun exactSol solver hexact_mem hsol_mem hopt herr ↦
    svogs_convergence_cc hn hX_ne hY_ne hδ hδL hD hε hdiam hsmooth hcc hX_conv hY_conv
      hsim hG zStar z₀ hzStar_mem hz₀_mem hvi hK exactSol solver hexact_mem hsol_mem hopt
      (fun st S ↦ le_trans (herr st S) (min_le_left _ _))

/-- **Theorem 1** directly under componentwise
$\delta$-second-order similarity (`IsSecondOrderSimilar f_i δ`, Assumption 6) and componentwise
convexity-concavity of the local objectives `f_i`. -/
theorem svogs_convergence_cc_of_secondOrderSimilar [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n)
    {Xset : Set X} {Yset : Set Y}
    (hX_ne : Xset.Nonempty) (hY_ne : Yset.Nonempty)
    {f_i : Fin n → SaddleSpace X Y → ℝ}
    {L δ D ε : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) (hD : 0 < D) (hε : 0 < ε)
    (hdiam : HasDiameterBound (prodConstraint Xset Yset) D)
    (hsmooth : ∀ i, IsSmoothOp (canonicalSaddleOp (f_i i)) L)
    (h_cc : ∀ i, IsConvexConcave (f_i i) (canonicalSaddleOp (f_i i)))
    (hX_conv : Convex ℝ Xset) (hY_conv : Convex ℝ Yset)
    (hss : IsSecondOrderSimilar f_i δ)
    (zStar z₀ : SaddleSpace X Y)
    (hzStar_mem : zStar ∈ prodConstraint Xset Yset)
    (hz₀_mem : z₀ ∈ prodConstraint Xset Yset)
    (hvi : ∀ z ∈ prodConstraint Xset Yset,
      0 ≤ inner ℝ (avgOp (fun i ↦ canonicalSaddleOp (f_i i)) zStar) (z - zStar))
    {K : ℕ} (hK : 0 < K) :
    let F := fun i ↦ canonicalSaddleOp (f_i i); let Z := prodConstraint Xset Yset
    let b : ℕ := Nat.ceil (Real.sqrt n); let γ : ℝ := (Real.sqrt n + 8)⁻¹; let p : ℝ := γ
    let η : ℝ := min (Real.sqrt (γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let F0max : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖F i z₀‖)
    let ζ : ℝ := ccTotalZeta η L δ γ D F0max ε
    ∀ (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y),
      (∀ st S, exactSol st S ∈ Z) → (∀ st S, solver st S ∈ Z) →
      (∀ st S, ∀ z ∈ Z, 0 ≤ inner ℝ (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
          (((1 - γ) • st.zCurr +
            γ • st.wCurr) - η • svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S))
        (z - exactSol st S)) →
      (∀ st S, ‖solver st S - exactSol st S‖ ^ 2 ≤ ζ) →
      svogsExp p (fun ω : SVOGSOutcome n b K ↦ sSup ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
        let st := svogsTraj z₀ solver ω k.val k.isLt.le; let u := solver st (ω k).1
        inner ℝ (avgOp F u) (u - z)) '' Z)) ≤ 10 * D ^ 2 / (η * (K : ℝ)) + ε / 2 ∧
      svogsExp p (fun ω : SVOGSOutcome n b K ↦ dualityGap Xset Yset (avgObjective f_i)
        (((K : ℝ)⁻¹) • ∑ k : Fin K, solver (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1)) ≤
        10 * D ^ 2 / (η * (K : ℝ)) + ε / 2 :=
  svogs_convergence_cc hn hX_ne hY_ne hδ hδL hD hε hdiam hsmooth
    (isConvexConcave_avgObjective h_cc) hX_conv hY_conv
    (isMeanSquaredSimilar_of_secondOrderSimilar hn hss)
    (fun z₁ z₂ ↦ by
      have havg : ∀ z, avgOp (fun i ↦ canonicalSaddleOp (f_i i)) z =
          canonicalSaddleOp (avgObjective f_i) z :=
        fun z ↦ (canonicalSaddleOp_avgObjective hss.1 z).symm
      rw [show avgDiffOp hn (fun i ↦ canonicalSaddleOp (f_i i)) z₁ -
            avgDiffOp hn (fun i ↦ canonicalSaddleOp (f_i i)) z₂ =
          -((canonicalSaddleOp (f_i ⟨0, hn⟩) z₁ - canonicalSaddleOp (avgObjective f_i) z₁) -
            (canonicalSaddleOp (f_i ⟨0, hn⟩) z₂ - canonicalSaddleOp (avgObjective f_i) z₂)) by
          simp only [avgDiffOp_def, havg]; abel, norm_neg]
      exact lipschitz_sub_avgSaddleOp_of_secondOrderSimilar hss ⟨0, hn⟩ z₁ z₂)
    zStar z₀ hzStar_mem hz₀_mem hvi hK

end MainTheorem1

end Papers.arxiv_2405_16126
