module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "Symplectic
   Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem",
   arXiv:2406.10793, https://arxiv.org/abs/2406.10793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10793.Defs

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Line Search Framework for SEG+ (`arxiv-2406.10793`)

Formalizes Section 5 (`al:linesearchseg+`, `thm:linesearchseg+`, `coro:linesearchseg+`, and
`coro:linesearchseg+constant`) of Ya-xiang Yuan and Yi Zhang, *Symplectic Extra-gradient Type
Method for Solving General Non-monotone Inclusion Problem* (`arXiv:2406.10793`), under standard
Lean axioms.

## Main declarations & source correspondence

- `Manuscript.tex:842-857` (`al:linesearchseg+`): `lineSearchSEG_literal_resolvent_counterexample`
  refutes literal `J_{L_k G}` (`L852`; `Defs.lean` uses `resolvent G (1 / L k)`).
- `Manuscript.tex:860-963` (`thm:linesearchseg+`, `coro:linesearchseg+`):
  `lineSearchSEG_lyap_diff_sharp_le`, `lineSearchSEG_lyap_diff_le`,
  `lineSearchSEGLyap_decomp_succ`, `lineSearchSEG_star_rate`.
- `Manuscript.tex:966-1002` (`coro:linesearchseg+constant`): `lineSearchSEG_slack_rate`
  (time-varying `E_k ∈ [0, 1]` pairing `ρ_k` with `z_{k+1}`), `lineSearchSEG_shifted_slack_rate`
  (`z_k`-indexed `ρ̃_k` with shifted slack `ρ_k - ρ̃_{k+1}`), `lineSearchSEG_constant_slack_rate`
  (uniform `E ∈ [0, 1)` specialization), plus `lineSearchSEG_forall_z_trivializes` and
  `lineSearchSEG_nonmonotone_Ek_counterexample` refuting literal `L970-978`.
-/

public section

namespace Papers.arxiv_2406_10793

open Filter Metric MonotoneOperator Optimization Topology VariationalAnalysis
open scoped InnerProductSpace

section Helpers

private lemma le_mul_infDist_sq_of_forall_mem {H : Type*} [NormedAddCommGroup H] {S : Set H}
    (hS : S.Nonempty) {z₀ : H} {c K : ℝ} (hK : 0 ≤ K) (h : ∀ y ∈ S, c ≤ K * ‖z₀ - y‖ ^ 2) :
    c ≤ K * infDist z₀ S ^ 2 := by
  have hcont : Continuous fun ε : ℝ ↦ K * (infDist z₀ S + ε) ^ 2 := by fun_prop
  have htend : Tendsto (fun ε : ℝ ↦ K * (infDist z₀ S + ε) ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (K * infDist z₀ S ^ 2)) := by
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine ge_of_tendsto htend ?_; filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨y, hy, hdist⟩ := (infDist_lt_iff hS).mp (lt_add_of_pos_right _ hε)
  rw [dist_eq_norm] at hdist
  exact (h y hy).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist.le 2) hK)

private lemma summable_and_tsum_le_of_lyap {E f : ℕ → ℝ} (hE : ∀ k, 0 ≤ E k) (hf : ∀ k, 0 ≤ f k)
    (hstep : ∀ k, E (k + 1) - E k ≤ -f k) : Summable f ∧ ∑' k, f k ≤ E 0 := by
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, f k ≤ E 0 := fun N ↦ by
    have h1 : ∑ k ∈ Finset.range N, f k ≤ ∑ k ∈ Finset.range N, (E k - E (k + 1)) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [hstep k]
    have := Finset.sum_range_sub' E N; linarith [hE N]
  exact ⟨summable_of_sum_range_le hf hsum, Real.tsum_le_of_sum_range_le hf hsum⟩

end Helpers

/-! ## Counterexample to Literal Resolvent Parameter in Line-Search SEG+ -/

section ResolventCounterexample

private lemma isMaximalMonotone_ofFun_id_real : IsMaximalMonotone (ofFun (id : ℝ → ℝ)) := by
  refine isMaximalMonotone_ofFun_of_continuous ?_ continuous_id
  rw [isMonotoneOperator_iff]; intro x y
  simp only [id_eq, RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (x - y)]

private lemma resolvent_ofFun_id_eq {γ : ℝ} (hγ : 0 < γ) (y : ℝ) :
    resolvent (ofFun (id : ℝ → ℝ)) γ y = y / (1 + γ) := by
  symm; rw [isMaximalMonotone_ofFun_id_real.eq_resolvent_iff_mem hγ, mem_ofFun_iff, id_eq,
    smul_eq_mul]; have h1 : 1 + γ ≠ 0 := by linarith
  field_simp [h1, hγ.ne']; ring

/-- Counterexample showing `resolvent G (L k)` instead of `resolvent G (1 / L k)` in line-search
SEG+ violates `\tilde{G}_{k+1} ∈ G(z_{k+1})`: on `H = ℝ`, `F = 0`, `G = ofFun id`, `L_0 = 2`,
`ρ_0 = 0`, `r = 2`, `D = 1`, `z_0 = 1`, literal `J_{L_0 G}(1) = 1 / 3` gives `4 / 3 ∉ G(1 / 3)`,
while `lineSearchSEGGtilde` satisfies `\tilde{G}_{k+1} ∈ G(z_{k+1})` for all `k`. -/
theorem lineSearchSEG_literal_resolvent_counterexample :
    let F : ℝ → ℝ := 0; let G : ℝ → Set ℝ := ofFun id
    let L : ℕ → ℝ := fun _ ↦ 2; let ρ : ℕ → ℝ := fun _ ↦ 0
    let r : ℝ := 2; let D : ℝ := 1; let z₀ : ℝ := 1
    let α : ℕ → ℝ := fun k ↦
      r * (1 / (2 * L k) + ρ k) / (lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k))
    let arg₀ : ℝ := lineSearchSEGZTilde F G α L ρ r D z₀ 0 -
      (1 / L 0) • F (lineSearchSEGZHalf F G α L ρ r D z₀ 0) - ((1 - α 0) * (2 * ρ 0)) •
        (F (lineSearchSEGZ F G α L ρ r D z₀ 0) + lineSearchSEGGtilde F G α L ρ r D z₀ 0)
    let z₁_lit : ℝ := resolvent G (L 0) arg₀; let g₁_lit : ℝ := L 0 • (arg₀ - z₁_lit)
    IsMaximalMonotone G ∧ α 0 = 1 ∧ lineSearchSEGZHalf F G α L ρ r D z₀ 0 = 1 ∧ arg₀ = 1 ∧
      z₁_lit = 1 / 3 ∧ g₁_lit = 4 / 3 ∧ g₁_lit ∉ G z₁_lit ∧
      lineSearchSEGZ F G α L ρ r D z₀ 1 = 2 / 3 ∧ lineSearchSEGGtilde F G α L ρ r D z₀ 1 = 2 / 3 ∧
      ∀ k : ℕ, lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1) ∈
        G (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) := by
  intro F G L ρ r D z₀ α arg₀ z₁_lit g₁_lit
  have hG : IsMaximalMonotone G := isMaximalMonotone_ofFun_id_real
  have hα0 : α 0 = 1 := by dsimp [α, L, ρ, r]; rw [lineSearchSEGSum_zero]; norm_num
  have hzT0 : lineSearchSEGZTilde F G α L ρ r D z₀ 0 = 1 := by
    rw [lineSearchSEGZTilde_def, lineSearchSEGU_zero, lineSearchSEGZ_zero, hα0]; norm_num [z₀]
  have hzH0 : lineSearchSEGZHalf F G α L ρ r D z₀ 0 = 1 := by
    rw [lineSearchSEGZHalf_def, hzT0, hα0]; norm_num
  have harg0 : arg₀ = 1 := by dsimp [arg₀]; rw [hzT0, hzH0, hα0]; norm_num [F]
  have hz1_lit : z₁_lit = 1 / 3 := by
    dsimp [z₁_lit, G, L]; rw [harg0, resolvent_ofFun_id_eq (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hg1_lit : g₁_lit = 4 / 3 := by dsimp [g₁_lit, L]; rw [harg0, hz1_lit]; norm_num
  have hnot_mem : g₁_lit ∉ G z₁_lit := by
    dsimp [G]; rw [mem_ofFun_iff, id_eq, hg1_lit, hz1_lit]; norm_num
  have hz1_rep : lineSearchSEGZ F G α L ρ r D z₀ 1 = 2 / 3 := by
    rw [lineSearchSEGZ_succ]; change resolvent G (1 / L 0) arg₀ = 2 / 3
    dsimp [G, L]; rw [harg0, resolvent_ofFun_id_eq (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  have hg1_rep : lineSearchSEGGtilde F G α L ρ r D z₀ 1 = 2 / 3 := by
    rw [lineSearchSEGGtilde_succ, hzT0, hz1_rep, hzH0, hα0]; norm_num [F, L]
  exact ⟨hG, hα0, hzH0, harg0, hz1_lit, hg1_lit, hnot_mem, hz1_rep, hg1_rep,
    fun k ↦ lineSearchSEGGtilde_mem_succ hG α (fun _ ↦ by norm_num [L]) ρ r D z₀ k⟩

end ResolventCounterexample

/-! ## Line-Search SEG+ Lyapunov Descent and Star-Comonotone Rate -/

section LineSearchSEGLyapunov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma lineSearchSEG_step_pos {L ρ : ℕ → ℝ} (hρ : ∀ k, -(1 / (2 * L k)) < ρ k) (k : ℕ) :
    0 < 1 / (2 * L k) + ρ k := by linarith [hρ k]

/-- Cumulative step-size sum `lineSearchSEGSum L ρ k` is nonnegative for all `k`. -/
theorem lineSearchSEGSum_nonneg {L ρ : ℕ → ℝ} (hρ : ∀ k, -(1 / (2 * L k)) < ρ k) (k : ℕ) :
    0 ≤ lineSearchSEGSum L ρ k := by
  rw [lineSearchSEGSum_def]; exact Finset.sum_nonneg fun i _ ↦ (lineSearchSEG_step_pos hρ i).le

/-- Cumulative step-size sum `lineSearchSEGSum L ρ k` is strictly positive for `1 ≤ k`. -/
theorem lineSearchSEGSum_pos {L ρ : ℕ → ℝ} (hρ : ∀ k, -(1 / (2 * L k)) < ρ k) {k : ℕ}
    (hk : 1 ≤ k) : 0 < lineSearchSEGSum L ρ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm 1 m, lineSearchSEGSum_succ]
  linarith [lineSearchSEGSum_nonneg hρ m, lineSearchSEG_step_pos hρ m]

/-- Explicit expansion of `lineSearchSEGZ ... (k + 1)` via `F(z_{k+1/2}) + \tilde{G}_{k+1}`. -/
theorem lineSearchSEGZ_eq_zTilde_sub (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) {k : ℕ} (hLk : L k ≠ 0) :
    lineSearchSEGZ F G α L ρ r D z₀ (k + 1) = lineSearchSEGZTilde F G α L ρ r D z₀ k -
      (1 / L k) • (F (lineSearchSEGZHalf F G α L ρ r D z₀ k) +
        lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) - ((1 - α k) * (2 * ρ k)) •
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k) := by
  have hg := congrArg ((1 / L k) • ·) (lineSearchSEGGtilde_succ F G α L ρ r D z₀ k)
  rw [smul_smul, one_div_mul_cancel hLk, one_smul] at hg; rw [smul_add, hg]; abel

/-- Difference `z_{k+1} - z_{k+1/2}` via `F(z_{k+1/2}) + \tilde{G}_{k+1}` and
`F(z_k) + \tilde{G}_k`. -/
theorem lineSearchSEGZ_sub_zHalf (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) {k : ℕ} (hLk : L k ≠ 0) :
    lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZHalf F G α L ρ r D z₀ k =
      -(1 / L k) • ((F (lineSearchSEGZHalf F G α L ρ r D z₀ k) +
        lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) - (1 - α k) •
          (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k)) := by
  rw [lineSearchSEGZ_eq_zTilde_sub F G α L ρ r D z₀ hLk, lineSearchSEGZHalf_def,
    show (1 - α k) * (1 / L k + 2 * ρ k) = (1 / L k) * (1 - α k) + (1 - α k) * (2 * ρ k) by ring,
    add_smul, ← smul_smul, neg_smul, smul_sub]; abel

private lemma lineSearchSEG_rel_a (F : H → H) (G : H → Set H) {α L ρ : ℕ → ℝ} {r D : ℝ} (z₀ : H)
    {k : ℕ} (hLk : L k ≠ 0) (hQ_ne : lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k) ≠ 0)
    (hαk : α k = r * (1 / (2 * L k) + ρ k) /
      (lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k))) :
    let s := 1 / (2 * L k) + ρ k; let sigK := lineSearchSEGSum L ρ k; let Q := sigK + r * s
    sigK • (lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZ F G α L ρ r D z₀ k) =
      (r * s) • (lineSearchSEGU F G α L ρ r D z₀ k - lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) -
        (2 * ρ k * sigK) •
          (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k) -
        (Q / L k) • (F (lineSearchSEGZHalf F G α L ρ r D z₀ k) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) := by
  intro s sigK Q
  set z := lineSearchSEGZ F G α L ρ r D z₀; set u := lineSearchSEGU F G α L ρ r D z₀
  set g := lineSearchSEGGtilde F G α L ρ r D z₀; set zH := lineSearchSEGZHalf F G α L ρ r D z₀
  have hQ0 : Q ≠ 0 := hQ_ne
  have h1mα : 1 - α k = sigK / Q := by
    rw [hαk]; change 1 - r * s / Q = sigK / Q; field_simp [hQ0]; dsimp [Q]; ring
  have hz := congrArg (Q • ·) (lineSearchSEGZ_eq_zTilde_sub F G α L ρ r D z₀ hLk)
  rw [lineSearchSEGZTilde_def] at hz
  have hQa : Q * α k = r * s := by rw [hαk]; exact mul_div_cancel₀ _ hQ_ne
  have hQ1a : Q * (1 - α k) = sigK := by rw [h1mα]; exact mul_div_cancel₀ _ hQ_ne
  have hQrho : Q * ((1 - α k) * (2 * ρ k)) = 2 * ρ k * sigK := by rw [← mul_assoc, hQ1a]; ring
  simp only [smul_sub, smul_add, smul_smul, hQa, hQ1a, hQrho, mul_one_div] at hz
  rw [show Q • z (k + 1) = sigK • z (k + 1) + (r * s) • z (k + 1) by dsimp [Q]; rw [add_smul]]
    at hz
  rw [show sigK • (z (k + 1) - z k) = (sigK • z (k + 1) + (r * s) • z (k + 1)) -
      (r * s) • z (k + 1) - sigK • z k by rw [smul_sub]; abel, hz, smul_sub, smul_add, smul_add]
  abel

private lemma lineSearchSEG_rel_b (F : H → H) (G : H → Set H) {α L ρ : ℕ → ℝ} {r D : ℝ} (z₀ : H)
    {k : ℕ} (hLk : L k ≠ 0) (hQ_ne : lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k) ≠ 0)
    (hαk : α k = r * (1 / (2 * L k) + ρ k) /
      (lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k))) :
    let s := 1 / (2 * L k) + ρ k; let sigK := lineSearchSEGSum L ρ k; let Q := sigK + r * s
    (r * s) • (lineSearchSEGZ F G α L ρ r D z₀ k - lineSearchSEGU F G α L ρ r D z₀ k) =
      -(Q • (lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZ F G α L ρ r D z₀ k)) -
        (2 * ρ k * sigK) •
          (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k) -
        (Q / L k) • (F (lineSearchSEGZHalf F G α L ρ r D z₀ k) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) := by
  intro s sigK Q
  set z := lineSearchSEGZ F G α L ρ r D z₀; set u := lineSearchSEGU F G α L ρ r D z₀
  set g := lineSearchSEGGtilde F G α L ρ r D z₀; set zH := lineSearchSEGZHalf F G α L ρ r D z₀
  have ha := lineSearchSEG_rel_a F G (D := D) z₀ hLk hQ_ne hαk; dsimp only at ha
  rw [show (r * s) • (z k - u k) = -((r * s) • (u k - z (k + 1))) - (r * s) • (z (k + 1) - z k) by
      rw [smul_sub, smul_sub, smul_sub]; abel,
    show (r * s) • (u k - z (k + 1)) = sigK • (z (k + 1) - z k) +
      (2 * ρ k * sigK) • (F (z k) + g k) + (Q / L k) • (F (zH k) + g (k + 1)) by rw [ha]; abel]
  dsimp [Q]; rw [add_smul]; abel

private lemma lineSearchSEG_lyap_diff_alg (z₀ z₁ u₀ u₁ T₀ T₁ M z_star : H)
    {lk rhop rhok Sig r D : ℝ} (hlk : lk ≠ 0) (hr : r ≠ 0)
    (hs_ne : 1 / (2 * lk) + rhok ≠ 0) (hQ_ne : Sig + r * (1 / (2 * lk) + rhok) ≠ 0)
    (hu₁ : u₁ = u₀ - ((D / r) * (1 / (2 * lk) + rhok)) • T₁)
    (hrel_a : Sig • (z₁ - z₀) = (r * (1 / (2 * lk) + rhok)) • (u₀ - z₁) - (2 * rhok * Sig) • T₀ -
      ((Sig + r * (1 / (2 * lk) + rhok)) / lk) • M)
    (hrel_b : (r * (1 / (2 * lk) + rhok)) • (z₀ - u₀) =
      -((Sig + r * (1 / (2 * lk) + rhok)) • (z₁ - z₀)) - (2 * rhok * Sig) • T₀ -
        ((Sig + r * (1 / (2 * lk) + rhok)) / lk) • M) :
    let s := 1 / (2 * lk) + rhok; let Sig1 := Sig + s; let Q := Sig + r * s
    (D * (Sig1 ^ 2 - r * rhok * Sig1) * ‖T₁‖ ^ 2 + D * r * Sig1 * ⟪T₁, z₁ - u₁⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u₁ - z_star‖ ^ 2) -
      (D * (Sig ^ 2 - r * rhop * Sig) * ‖T₀‖ ^ 2 + D * r * Sig * ⟪T₀, z₀ - u₀⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u₀ - z_star‖ ^ 2) =
      D * r * (rhop - rhok) * Sig * ‖T₀‖ ^ 2 +
        (D * Q ^ 2 / (2 * lk * s)) * (‖T₁ - M‖ ^ 2 - ‖M - (Sig / Q) • T₀‖ ^ 2) -
        (D * Sig * Q / s) * (⟪T₁ - T₀, z₁ - z₀⟫_ℝ - rhok * ‖T₁ - T₀‖ ^ 2) -
        D * s * (r - 1 - D / 2) * ((r - 1) * s + 2 * Sig1) * ‖T₁‖ ^ 2 +
        D * (r ^ 2 - r) * s * (rhok * ‖T₁‖ ^ 2 - ⟪T₁, z₁ - z_star⟫_ℝ) := by
  intro s Sig1 Q
  have hinv_lk : 1 / lk = 2 * (s - rhok) := by dsimp [s]; field_simp [hlk]; ring
  have hz₁u₀ : (r * s) * ⟪T₁, z₁ - u₀⟫_ℝ =
      -Sig * ⟪T₁, z₁ - z₀⟫_ℝ - (2 * rhok * Sig) * ⟪T₁, T₀⟫_ℝ - (Q / lk) * ⟪T₁, M⟫_ℝ := by
    have hr_mul : (r * s) • (z₁ - u₀) =
        -(Sig • (z₁ - z₀)) - (2 * rhok * Sig) • T₀ - (Q / lk) • M := by
      dsimp [s, Q] at hrel_a ⊢
      rw [show (r * (1 / (2 * lk) + rhok)) • (z₁ - u₀) =
        -((r * (1 / (2 * lk) + rhok)) • (u₀ - z₁)) by rw [← smul_neg, neg_sub], hrel_a]; abel
    have h := congrArg (⟪T₁, ·⟫_ℝ) hr_mul
    simp only [inner_sub_right, real_inner_smul_right, inner_neg_right] at h ⊢; linarith
  have hz₀u₀ : (r * s) * ⟪T₀, z₀ - u₀⟫_ℝ =
      -Q * ⟪T₀, z₁ - z₀⟫_ℝ - (2 * rhok * Sig) * ‖T₀‖ ^ 2 - (Q / lk) * ⟪T₀, M⟫_ℝ := by
    dsimp [s, Q] at hrel_b ⊢; have h := congrArg (⟪T₀, ·⟫_ℝ) hrel_b
    simp only [inner_sub_right, real_inner_smul_right, inner_neg_right,
      real_inner_self_eq_norm_sq] at h ⊢; linarith
  rw [show (D * (Sig1 ^ 2 - r * rhok * Sig1) * ‖T₁‖ ^ 2 + D * r * Sig1 * ⟪T₁, z₁ - u₁⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u₁ - z_star‖ ^ 2) -
      (D * (Sig ^ 2 - r * rhop * Sig) * ‖T₀‖ ^ 2 + D * r * Sig * ⟪T₀, z₀ - u₀⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u₀ - z_star‖ ^ 2) =
      D * (Sig1 ^ 2 - r * rhok * Sig1) * ‖T₁‖ ^ 2 - D * (Sig ^ 2 - r * rhop * Sig) * ‖T₀‖ ^ 2 +
        D * r * Sig1 * ⟪T₁, z₁ - u₁⟫_ℝ - D * r * Sig * ⟪T₀, z₀ - u₀⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * (‖u₁ - z_star‖ ^ 2 - ‖u₀ - z_star‖ ^ 2) by ring,
    show ⟪T₁, z₁ - u₁⟫_ℝ = ⟪T₁, z₁ - u₀⟫_ℝ + ((D / r) * s) * ‖T₁‖ ^ 2 by
      rw [show z₁ - u₁ = (z₁ - u₀) + ((D / r) * s) • T₁ by rw [hu₁]; dsimp [s]; abel,
        inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq],
    show ‖u₁ - z_star‖ ^ 2 - ‖u₀ - z_star‖ ^ 2 =
        -2 * ((D / r) * s) * ⟪T₁, u₀ - z_star⟫_ℝ + ((D / r) * s) ^ 2 * ‖T₁‖ ^ 2 by
      rw [show u₁ - z_star = (u₀ - z_star) - ((D / r) * s) • T₁ by rw [hu₁]; dsimp [s]; abel,
        norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
        real_inner_comm (u₀ - z_star) T₁]; ring,
    show ⟪T₁, u₀ - z_star⟫_ℝ = ⟪T₁, z₁ - z_star⟫_ℝ - ⟪T₁, z₁ - u₀⟫_ℝ by
      rw [show u₀ - z_star = (z₁ - z_star) - (z₁ - u₀) by abel, inner_sub_right],
    show ⟪T₁, z₁ - u₀⟫_ℝ =
        (-Sig * ⟪T₁, z₁ - z₀⟫_ℝ - (2 * rhok * Sig) * ⟪T₁, T₀⟫_ℝ - (Q / lk) * ⟪T₁, M⟫_ℝ) /
          (r * s) from (eq_div_iff (mul_ne_zero hr hs_ne)).mpr (by rw [mul_comm, hz₁u₀]),
    show ⟪T₀, z₀ - u₀⟫_ℝ =
        (-Q * ⟪T₀, z₁ - z₀⟫_ℝ - (2 * rhok * Sig) * ‖T₀‖ ^ 2 - (Q / lk) * ⟪T₀, M⟫_ℝ) /
          (r * s) from (eq_div_iff (mul_ne_zero hr hs_ne)).mpr (by rw [mul_comm, hz₀u₀]),
    show ‖T₁ - M‖ ^ 2 - ‖M - (Sig / Q) • T₀‖ ^ 2 =
        ‖T₁‖ ^ 2 - 2 * ⟪T₁, M⟫_ℝ + 2 * (Sig / Q) * ⟪T₀, M⟫_ℝ - (Sig / Q) ^ 2 * ‖T₀‖ ^ 2 by
      rw [norm_sub_sq_real T₁ M, norm_sub_sq_real M ((Sig / Q) • T₀), norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, real_inner_smul_right, real_inner_comm M T₀]; ring,
    inner_sub_left, norm_sub_sq_real, div_eq_mul_one_div Q lk,
    show D * Q ^ 2 / (2 * lk * s) = (D * Q ^ 2 / (2 * s)) * (1 / lk) by
      field_simp [hlk, hs_ne], hinv_lk]
  have hs0 : s ≠ 0 := hs_ne; have hQ0 : Q ≠ 0 := hQ_ne
  field_simp [hr, hs0, hQ0]; dsimp [Q, Sig1]; ring

/-- Sharp one-step Lyapunov descent inequality for line-search SEG+, retaining `-D`. -/
theorem lineSearchSEG_lyap_diff_sharp_le {F : H → H} {G : H → Set H} {α L ρ : ℕ → ℝ}
    {r D : ℝ} {z₀ : H} (hr : 1 < r) (hD_pos : 0 < D) (hL : ∀ k, 0 < L k)
    (hρ : ∀ k, -(1 / (2 * L k)) < ρ k) (hρ_mono : Monotone ρ)
    (hα : ∀ k, α k = r * (1 / (2 * L k) + ρ k) /
      (lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k)))
    (hcom : ∀ k, ρ k * ‖(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k)‖ ^ 2 ≤
      ⟪(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k),
        lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZ F G α L ρ r D z₀ k⟫_ℝ)
    (hlip : ∀ k, ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) -
        F (lineSearchSEGZHalf F G α L ρ r D z₀ k)‖ ≤
      L k * ‖lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZHalf F G α L ρ r D z₀ k‖)
    (z_star : H) (k : ℕ) :
    lineSearchSEGLyap F G α L ρ r D z₀ z_star (k + 1) -
        lineSearchSEGLyap F G α L ρ r D z₀ z_star k ≤
      -D * (1 / (2 * L k) + ρ k) * (r - 1 - D / 2) *
          ((r - 1) * (1 / (2 * L k) + ρ k) + 2 * lineSearchSEGSum L ρ (k + 1)) *
          ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
            lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)‖ ^ 2 +
        D * (r ^ 2 - r) * (1 / (2 * L k) + ρ k) *
          (ρ k * ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
              lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)‖ ^ 2 -
            ⟪F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
                lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1),
              lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - z_star⟫_ℝ) := by
  set z := lineSearchSEGZ F G α L ρ r D z₀; set g := lineSearchSEGGtilde F G α L ρ r D z₀
  set zH := lineSearchSEGZHalf F G α L ρ r D z₀
  let s := 1 / (2 * L k) + ρ k; let sigK := lineSearchSEGSum L ρ k; let Q := sigK + r * s
  have hs_pos : 0 < s := lineSearchSEG_step_pos hρ k
  have hsig_nonneg : 0 ≤ sigK := lineSearchSEGSum_nonneg hρ k; have hr_pos : 0 < r := by linarith
  have hLk_pos : 0 < L k := hL k; have hQ_pos : 0 < Q := by dsimp [Q]; nlinarith
  have halg := lineSearchSEG_lyap_diff_alg (z k) (z (k + 1)) (lineSearchSEGU F G α L ρ r D z₀ k)
    (lineSearchSEGU F G α L ρ r D z₀ (k + 1)) (F (z k) + g k) (F (z (k + 1)) + g (k + 1))
    (F (zH k) + g (k + 1)) z_star (rhop := ρ (k - 1)) hLk_pos.ne' hr_pos.ne' hs_pos.ne'
    hQ_pos.ne' (lineSearchSEGU_succ F G α L ρ r D z₀ k)
    (lineSearchSEG_rel_a F G z₀ hLk_pos.ne' hQ_pos.ne' (hα k))
    (lineSearchSEG_rel_b F G z₀ hLk_pos.ne' hQ_pos.ne' (hα k))
  dsimp only at halg
  rw [lineSearchSEGLyap_def, lineSearchSEGLyap_def, Nat.add_sub_cancel, lineSearchSEGSum_succ,
    halg]
  have ht_mono : D * r * (ρ (k - 1) - ρ k) * sigK * ‖F (z k) + g k‖ ^ 2 ≤ 0 := by
    have := sub_nonpos.mpr (hρ_mono (Nat.sub_le k 1))
    have : 0 ≤ D * r * sigK * ‖F (z k) + g k‖ ^ 2 := by positivity
    nlinarith
  have ht_lip : (D * Q ^ 2 / (2 * L k * s)) *
      (‖(F (z (k + 1)) + g (k + 1)) - (F (zH k) + g (k + 1))‖ ^ 2 -
        ‖(F (zH k) + g (k + 1)) - (sigK / Q) • (F (z k) + g k)‖ ^ 2) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ?_)
    have hQ0 : Q ≠ 0 := hQ_pos.ne'
    have h1mα : 1 - α k = sigK / Q := by
      rw [hα k]; change 1 - r * s / Q = sigK / Q; field_simp [hQ0]; dsimp [Q]; ring
    have hnorm_rhs : L k * ‖z (k + 1) - zH k‖ =
        ‖(F (zH k) + g (k + 1)) - (sigK / Q) • (F (z k) + g k)‖ := by
      rw [lineSearchSEGZ_sub_zHalf F G α L ρ r D z₀ hLk_pos.ne', h1mα, neg_smul, norm_neg,
        norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hLk_pos.le), ← mul_assoc,
        mul_one_div_cancel hLk_pos.ne', one_mul]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hlip k) 2
    rw [congrArg (· ^ 2) hnorm_rhs] at hsq; rwa [add_sub_add_right_eq_sub]
  have ht_com : -(D * sigK * Q / s) *
      (⟪(F (z (k + 1)) + g (k + 1)) - (F (z k) + g k), z (k + 1) - z k⟫_ℝ -
        ρ k * ‖(F (z (k + 1)) + g (k + 1)) - (F (z k) + g k)‖ ^ 2) ≤ 0 := by
    have : 0 ≤ D * sigK * Q / s := by positivity
    have := sub_nonneg.mpr (hcom k); nlinarith
  dsimp [sigK, s] at ht_mono ht_lip ht_com ⊢; linarith

/-- One-step Lyapunov difference upper bound for line-search SEG+. -/
theorem lineSearchSEG_lyap_diff_le {F : H → H} {G : H → Set H} {α L ρ : ℕ → ℝ}
    {r D : ℝ} {z₀ : H} (hr : 1 < r) (hD_pos : 0 < D) (hD_lt : D < 2 * (r - 1))
    (hL : ∀ k, 0 < L k) (hρ : ∀ k, -(1 / (2 * L k)) < ρ k) (hρ_mono : Monotone ρ)
    (hα : ∀ k, α k = r * (1 / (2 * L k) + ρ k) /
      (lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k)))
    (hcom : ∀ k, ρ k * ‖(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k)‖ ^ 2 ≤
      ⟪(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k),
        lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZ F G α L ρ r D z₀ k⟫_ℝ)
    (hlip : ∀ k, ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) -
        F (lineSearchSEGZHalf F G α L ρ r D z₀ k)‖ ≤
      L k * ‖lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZHalf F G α L ρ r D z₀ k‖)
    (z_star : H) (k : ℕ) :
    lineSearchSEGLyap F G α L ρ r D z₀ z_star (k + 1) -
        lineSearchSEGLyap F G α L ρ r D z₀ z_star k ≤
      -(D / 2) * (1 / (2 * L k) + ρ k) * (r - 1 - D / 2) *
          ((r - 1) * (1 / (2 * L k) + ρ k) + 2 * lineSearchSEGSum L ρ (k + 1)) *
          ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
            lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)‖ ^ 2 +
        D * (r ^ 2 - r) * (1 / (2 * L k) + ρ k) *
          (ρ k * ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
              lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)‖ ^ 2 -
            ⟪F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
                lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1),
              lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - z_star⟫_ℝ) := by
  have hsharp := lineSearchSEG_lyap_diff_sharp_le hr hD_pos hL hρ hρ_mono hα hcom hlip z_star k
  have := lineSearchSEG_step_pos hρ k
  have := lineSearchSEGSum_pos hρ (Nat.succ_le_succ (Nat.zero_le k))
  have : 0 < r - 1 := sub_pos.mpr hr; have : 0 < r - 1 - D / 2 := by linarith
  have : 0 ≤ (D / 2) * (1 / (2 * L k) + ρ k) * (r - 1 - D / 2) *
      ((r - 1) * (1 / (2 * L k) + ρ k) + 2 * lineSearchSEGSum L ρ (k + 1)) *
      ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
        lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)‖ ^ 2 := by positivity
  linarith

/-- Exact quadratic-completion decomposition of `lineSearchSEGLyap` at index `k + 1`. -/
theorem lineSearchSEGLyap_decomp_succ (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ)
    {r : ℝ} (hr : 1 < r) (D : ℝ) (z₀ z_star : H) (k : ℕ) :
    lineSearchSEGLyap F G α L ρ r D z₀ z_star (k + 1) =
      (D - D ^ 2 / (2 * (r - 1))) * (lineSearchSEGSum L ρ (k + 1)) ^ 2 *
          ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
            lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)‖ ^ 2 +
        D * r * lineSearchSEGSum L ρ (k + 1) *
          (⟪F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
              lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1),
              lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - z_star⟫_ℝ -
            ρ k * ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
              lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)‖ ^ 2) +
        (1 / 2 : ℝ) * ‖(D / Real.sqrt (r - 1) * lineSearchSEGSum L ρ (k + 1)) •
          (F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
            lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) - Real.sqrt (r ^ 3 - r ^ 2) •
            (lineSearchSEGU F G α L ρ r D z₀ (k + 1) - z_star)‖ ^ 2 := by
  set z := lineSearchSEGZ F G α L ρ r D z₀; set g := lineSearchSEGGtilde F G α L ρ r D z₀
  set u := lineSearchSEGU F G α L ρ r D z₀
  have hr1 : 0 < r - 1 := sub_pos.mpr hr; have hr3 : 0 ≤ r ^ 3 - r ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (r ^ 3 - r ^ 2) = r * Real.sqrt (r - 1) := by
    rw [show r ^ 3 - r ^ 2 = r ^ 2 * (r - 1) by ring, Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq (by linarith)]
  rw [lineSearchSEGLyap_def, Nat.add_sub_cancel,
    norm_sub_sq_real ((D / Real.sqrt (r - 1) * lineSearchSEGSum L ρ (k + 1)) • _)
      (Real.sqrt (r ^ 3 - r ^ 2) • _),
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    mul_pow, sq_abs, Real.sq_sqrt hr3, real_inner_smul_left, real_inner_smul_right, mul_pow,
    div_pow, Real.sq_sqrt hr1.le, hsqrt,
    show ⟪F (z (k + 1)) + g (k + 1), z (k + 1) - u (k + 1)⟫_ℝ =
      ⟪F (z (k + 1)) + g (k + 1), z (k + 1) - z_star⟫_ℝ -
        ⟪F (z (k + 1)) + g (k + 1), u (k + 1) - z_star⟫_ℝ by
      rw [show z (k + 1) - u (k + 1) = (z (k + 1) - z_star) - (u (k + 1) - z_star) by abel,
        inner_sub_right]]
  field_simp [hr1.ne', (Real.sqrt_pos.mpr hr1).ne']; ring

/-- Convergence rate of line-search SEG+ under iterate-wise star-comonotonicity at `z_star`. -/
theorem lineSearchSEG_star_rate [CompleteSpace H] {F : H → H} {G : H → Set H}
    (hG : IsMaximalMonotone G) {α L ρ : ℕ → ℝ} {r D : ℝ} {z₀ z_star : H}
    (hr : 1 < r) (hD_pos : 0 < D) (hD_lt : D < 2 * (r - 1))
    (hL : ∀ k, 0 < L k) (hρ : ∀ k, -(1 / (2 * L k)) < ρ k) (hρ_mono : Monotone ρ)
    (hα : ∀ k, α k = r * (1 / (2 * L k) + ρ k) /
      (lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k)))
    (hcom : ∀ k, ρ k * ‖(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k)‖ ^ 2 ≤
      ⟪(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k),
        lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZ F G α L ρ r D z₀ k⟫_ℝ)
    (hlip : ∀ k, ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) -
        F (lineSearchSEGZHalf F G α L ρ r D z₀ k)‖ ≤
      L k * ‖lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZHalf F G α L ρ r D z₀ k‖)
    (hstar : ∀ k, ρ k * ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)‖ ^ 2 ≤
        ⟪F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
            lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1),
          lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - z_star⟫_ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 < lineSearchSEGSum L ρ k ∧
      infDist 0 (opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ k)) ^ 2 ≤
        (r ^ 2 * (r - 1) ^ 2 /
          ((2 * (r - 1) * D - D ^ 2) * (lineSearchSEGSum L ρ k) ^ 2)) * ‖z₀ - z_star‖ ^ 2 := by
  set z := lineSearchSEGZ F G α L ρ r D z₀; set g := lineSearchSEGGtilde F G α L ρ r D z₀
  set u := lineSearchSEGU F G α L ρ r D z₀
  have hsig_pos : 0 < lineSearchSEGSum L ρ k := lineSearchSEGSum_pos hρ hk
  have hr1 : 0 < r - 1 := sub_pos.mpr hr; have hr_pos : 0 < r := by linarith
  have hD_gap : 0 < r - 1 - D / 2 := by linarith
  refine ⟨hsig_pos, ?_⟩
  have hanti : Antitone (lineSearchSEGLyap F G α L ρ r D z₀ z_star) :=
      antitone_nat_of_succ_le fun j ↦ by
    have hdiff := lineSearchSEG_lyap_diff_le hr hD_pos hD_lt hL hρ hρ_mono hα hcom hlip z_star j
    have := lineSearchSEG_step_pos hρ j
    have := lineSearchSEGSum_pos hρ (Nat.succ_le_succ (Nat.zero_le j))
    have ht1 : 0 ≤ (D / 2) * (1 / (2 * L j) + ρ j) * (r - 1 - D / 2) *
        ((r - 1) * (1 / (2 * L j) + ρ j) + 2 * lineSearchSEGSum L ρ (j + 1)) *
        ‖F (z (j + 1)) + g (j + 1)‖ ^ 2 := by positivity
    have ht2 : D * (r ^ 2 - r) * (1 / (2 * L j) + ρ j) *
        (ρ j * ‖F (z (j + 1)) + g (j + 1)‖ ^ 2 -
          ⟪F (z (j + 1)) + g (j + 1), z (j + 1) - z_star⟫_ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (by have : 0 ≤ r ^ 2 - r := by { nlinarith }; positivity) (sub_nonpos.mpr (hstar j))
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm 1 m] at hsig_pos ⊢
  have hle0 : lineSearchSEGLyap F G α L ρ r D z₀ z_star (m + 1) ≤
      ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
    simpa [lineSearchSEGLyap_zero] using hanti (Nat.zero_le (m + 1))
  have hdecomp := lineSearchSEGLyap_decomp_succ F G α L ρ hr D z₀ z_star m
  have hcoef_eq : D - D ^ 2 / (2 * (r - 1)) = (2 * (r - 1) * D - D ^ 2) / (2 * (r - 1)) := by
    field_simp [hr1.ne']
  have hnum_pos : 0 < 2 * (r - 1) * D - D ^ 2 := by nlinarith
  have hrem_nonneg := mul_nonneg
    (show 0 ≤ D * r * lineSearchSEGSum L ρ (m + 1) by positivity) (sub_nonneg.mpr (hstar m))
  have hsq_nonneg : 0 ≤ (1 / 2 : ℝ) *
      ‖(D / Real.sqrt (r - 1) * lineSearchSEGSum L ρ (m + 1)) • (F (z (m + 1)) + g (m + 1)) -
        Real.sqrt (r ^ 3 - r ^ 2) • (u (m + 1) - z_star)‖ ^ 2 := by positivity
  have hnorm_le : ((2 * (r - 1) * D - D ^ 2) * (lineSearchSEGSum L ρ (m + 1)) ^ 2 /
      (2 * (r - 1))) * ‖F (z (m + 1)) + g (m + 1)‖ ^ 2 ≤
      ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
    have h1 : (D - D ^ 2 / (2 * (r - 1))) * (lineSearchSEGSum L ρ (m + 1)) ^ 2 *
        ‖F (z (m + 1)) + g (m + 1)‖ ^ 2 ≤ ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
      linarith [hle0, hdecomp]
    rwa [show D - D ^ 2 / (2 * (r - 1)) = (2 * (r - 1) * D - D ^ 2) / (2 * (r - 1)) by
      field_simp [hr1.ne'], div_mul_eq_mul_div] at h1
  have hdenom_pos : 0 < (2 * (r - 1) * D - D ^ 2) * (lineSearchSEGSum L ρ (m + 1)) ^ 2 := by
    positivity
  have hscaled := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ infDist_nonneg
    (infDist_zero_opAdd_le_norm (lineSearchSEGGtilde_mem_succ (F := F) hG α hL ρ r D z₀ m)) 2)
    (div_nonneg hdenom_pos.le (by positivity))).trans hnorm_le
  rw [← le_div_iff₀' (div_pos hdenom_pos (by positivity))] at hscaled
  refine hscaled.trans_eq ?_; field_simp [hdenom_pos.ne', hr1.ne']

end LineSearchSEGLyapunov

/-! ## Slack-Bounded Line-Search SEG+ Rate and Counterexamples -/

section LineSearchSEGConstantSlack

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Ergodic and last-iterate convergence rates for line-search SEG+ (`coro:linesearchseg+constant`,
`Manuscript.tex:966-981`) under a time-varying slack sequence `E k ∈ [0, 1]` on `ρ k - ρTilde k`
at step `k`'s output iterate `z_{k+1}` (retaining `E k = 1` in the ergodic and un-divided
last-iterate bounds, and yielding the explicit `1 / (1 - E k)` rate whenever `E k < 1`). -/
theorem lineSearchSEG_slack_rate [CompleteSpace H] {F : H → H} {G : H → Set H}
    (hG : IsMaximalMonotone G) {α L ρ ρTilde E : ℕ → ℝ} {r D : ℝ} {z₀ z_star : H}
    (hr : 1 < r) (hD_pos : 0 < D) (hD_lt : D < 2 * (r - 1)) (hE : ∀ k, E k ∈ Set.Icc (0 : ℝ) 1)
    (hL : ∀ k, 0 < L k) (hρ : ∀ k, -(1 / (2 * L k)) < ρ k) (hρ_mono : Monotone ρ)
    (hα : ∀ k, α k = r * (1 / (2 * L k) + ρ k) /
      (lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k)))
    (hcom : ∀ k, ρ k * ‖(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k)‖ ^ 2 ≤
      ⟪(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k),
        lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZ F G α L ρ r D z₀ k⟫_ℝ)
    (hlip : ∀ k, ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) -
        F (lineSearchSEGZHalf F G α L ρ r D z₀ k)‖ ≤
      L k * ‖lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZHalf F G α L ρ r D z₀ k‖)
    (hstar : ∀ k, ρTilde k * ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)‖ ^ 2 ≤
        ⟪F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
            lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1),
          lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - z_star⟫_ℝ)
    (hslack : ∀ k,
      ρ k - ρTilde k ≤ (E k / r) * (1 - D / (2 * (r - 1))) * lineSearchSEGSum L ρ (k + 1)) :
    let term : ℕ → ℝ := fun k ↦ (D / 2) * (1 / (2 * L k) + ρ k) * (r - 1 - D / 2) *
      ((r - 1) * (1 / (2 * L k) + ρ k) + 2 * (1 - E k) * lineSearchSEGSum L ρ (k + 1)) *
      infDist 0 (opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ (k + 1))) ^ 2
    Summable term ∧ ∑' k, term k ≤ ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 ∧
      (∀ k : ℕ, (1 - E k) * (1 - D / (2 * r - 2)) * (lineSearchSEGSum L ρ (k + 1)) ^ 2 *
          infDist 0 (opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ (k + 1))) ^ 2 ≤
        ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2) ∧
      ∀ {k : ℕ}, E k < 1 →
        infDist 0 (opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ (k + 1))) ^ 2 ≤
          (r ^ 2 * (r - 1) ^ 2 /
            ((1 - E k) * (2 * (r - 1) * D - D ^ 2) * (lineSearchSEGSum L ρ (k + 1)) ^ 2)) *
            ‖z₀ - z_star‖ ^ 2 := by
  intro term
  set z := lineSearchSEGZ F G α L ρ r D z₀; set g := lineSearchSEGGtilde F G α L ρ r D z₀
  set u := lineSearchSEGU F G α L ρ r D z₀
  have hr1 : 0 < r - 1 := sub_pos.mpr hr; have hr_pos : 0 < r := by linarith
  have hD_gap : 0 < r - 1 - D / 2 := by linarith
  have h1d : 0 < 1 - D / (2 * (r - 1)) := by rw [sub_pos, div_lt_one (by positivity)]; exact hD_lt
  have hstep_lyap : ∀ k : ℕ, lineSearchSEGLyap F G α L ρ r D z₀ z_star (k + 1) -
      lineSearchSEGLyap F G α L ρ r D z₀ z_star k ≤ -term k := fun k ↦ by
    rcases hE k with ⟨_, hEk1⟩; have h1mEk : 0 ≤ 1 - E k := sub_nonneg.mpr hEk1
    have hsharp := lineSearchSEG_lyap_diff_sharp_le hr hD_pos hL hρ hρ_mono hα hcom hlip z_star k
    let s := 1 / (2 * L k) + ρ k; let sig1 := lineSearchSEGSum L ρ (k + 1)
    let T1 := F (z (k + 1)) + g (k + 1); have hs_pos : 0 < s := lineSearchSEG_step_pos hρ k
    have hsig1_pos : 0 < sig1 := lineSearchSEGSum_pos hρ (Nat.succ_le_succ (Nat.zero_le k))
    have hrem : D * (r ^ 2 - r) * s * (ρ k * ‖T1‖ ^ 2 - ⟪T1, z (k + 1) - z_star⟫_ℝ) ≤
        D * s * (r - 1 - D / 2) * E k * sig1 * ‖T1‖ ^ 2 := by
      have h1 : ρ k * ‖T1‖ ^ 2 - ⟪T1, z (k + 1) - z_star⟫_ℝ ≤ (ρ k - ρTilde k) * ‖T1‖ ^ 2 := by
        have hs' := hstar k; dsimp [T1, z, g] at hs' ⊢; linarith
      have hc : 0 ≤ D * (r ^ 2 - r) * s := by
        have : 0 ≤ r ^ 2 - r := by { nlinarith }; positivity
      have hmul := mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_right (hslack k) (sq_nonneg ‖T1‖))) hc
      rwa [show (D * (r ^ 2 - r) * s) *
          (((E k / r) * (1 - D / (2 * (r - 1))) * sig1) * ‖T1‖ ^ 2) =
        D * s * (r - 1 - D / 2) * E k * sig1 * ‖T1‖ ^ 2 by
        field_simp [hr_pos.ne', hr1.ne']] at hmul
    have hcomb : 0 ≤ (D / 2) * s * (r - 1 - D / 2) * ((r - 1) * s + 2 * sig1) * ‖T1‖ ^ 2 := by
      positivity
    have hterm_le : term k ≤
        (D / 2) * s * (r - 1 - D / 2) * ((r - 1) * s + 2 * (1 - E k) * sig1) * ‖T1‖ ^ 2 := by
      dsimp [term, s, sig1, T1, z]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ infDist_nonneg
        (infDist_zero_opAdd_le_norm (lineSearchSEGGtilde_mem_succ (F := F) hG α hL ρ r D z₀ k))
        2) (by positivity)
    dsimp [s, sig1, T1] at hrem hcomb hterm_le; linarith
  have hterm_nonneg : ∀ k, 0 ≤ term k := fun k ↦ by
    have := lineSearchSEG_step_pos hρ k
    have := lineSearchSEGSum_pos hρ (Nat.succ_le_succ (Nat.zero_le k))
    have h1mEk : 0 ≤ 1 - E k := sub_nonneg.mpr (hE k).2; dsimp [term]; positivity
  have hLyap_lb : ∀ m : ℕ, (1 - E m) * D * (1 - D / (2 * (r - 1))) *
        (lineSearchSEGSum L ρ (m + 1)) ^ 2 *
        infDist 0 (opAdd (ofFun F) G (z (m + 1))) ^ 2 ≤
      lineSearchSEGLyap F G α L ρ r D z₀ z_star (m + 1) := fun m ↦ by
    have h1mEm : 0 ≤ 1 - E m := sub_nonneg.mpr (hE m).2
    have hdecomp := lineSearchSEGLyap_decomp_succ F G α L ρ hr D z₀ z_star m
    let sig1 := lineSearchSEGSum L ρ (m + 1); let T1 := F (z (m + 1)) + g (m + 1)
    have hsig1_pos := lineSearchSEGSum_pos hρ (Nat.succ_le_succ (Nat.zero_le m))
    have hinner_lb : -E m * D * (1 - D / (2 * (r - 1))) * sig1 ^ 2 * ‖T1‖ ^ 2 ≤
        D * r * sig1 * (⟪T1, z (m + 1) - z_star⟫_ℝ - ρ m * ‖T1‖ ^ 2) := by
      have h1 : -(ρ m - ρTilde m) * ‖T1‖ ^ 2 ≤ ⟪T1, z (m + 1) - z_star⟫_ℝ - ρ m * ‖T1‖ ^ 2 := by
        have hs' := hstar m; dsimp [T1, z, g] at hs' ⊢; linarith
      have h2 : -(((E m / r) * (1 - D / (2 * (r - 1))) * sig1) * ‖T1‖ ^ 2) ≤
          -(ρ m - ρTilde m) * ‖T1‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right (hslack m) (sq_nonneg ‖T1‖); linarith
      have hmul := mul_le_mul_of_nonneg_left (h2.trans h1) (show 0 ≤ D * r * sig1 by positivity)
      rwa [show (D * r * sig1) * (-(((E m / r) * (1 - D / (2 * (r - 1))) * sig1) * ‖T1‖ ^ 2)) =
        -E m * D * (1 - D / (2 * (r - 1))) * sig1 ^ 2 * ‖T1‖ ^ 2 by
        field_simp [hr_pos.ne']] at hmul
    have hsq_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖(D / Real.sqrt (r - 1) * sig1) • T1 -
        Real.sqrt (r ^ 3 - r ^ 2) • (u (m + 1) - z_star)‖ ^ 2 := by positivity
    have hnorm_lb : (1 - E m) * D * (1 - D / (2 * (r - 1))) * sig1 ^ 2 * ‖T1‖ ^ 2 ≤
        lineSearchSEGLyap F G α L ρ r D z₀ z_star (m + 1) := by
      dsimp [sig1, T1] at hinner_lb hsq_nonneg ⊢
      rw [hdecomp, show D - D ^ 2 / (2 * (r - 1)) = D * (1 - D / (2 * (r - 1))) by
        field_simp [hr1.ne']]
      linarith
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ infDist_nonneg
      (infDist_zero_opAdd_le_norm (lineSearchSEGGtilde_mem_succ (F := F) hG α hL ρ r D z₀ m))
      2) (by positivity)).trans hnorm_lb
  have hLyap_nonneg : ∀ k : ℕ, 0 ≤ lineSearchSEGLyap F G α L ρ r D z₀ z_star k := fun k ↦ by
    cases k with
    | zero =>
      rw [lineSearchSEGLyap_zero]
      have : 0 ≤ r ^ 3 - r ^ 2 := by nlinarith
      positivity
    | succ m =>
      have h1mEm : 0 ≤ 1 - E m := sub_nonneg.mpr (hE m).2
      exact (show 0 ≤ (1 - E m) * D * (1 - D / (2 * (r - 1))) *
        (lineSearchSEGSum L ρ (m + 1)) ^ 2 * infDist 0 (opAdd (ofFun F) G (z (m + 1))) ^ 2 by
        positivity).trans (hLyap_lb m)
  have hsum_pair := summable_and_tsum_le_of_lyap hLyap_nonneg hterm_nonneg hstep_lyap
  rw [lineSearchSEGLyap_zero] at hsum_pair
  have hanti : Antitone (lineSearchSEGLyap F G α L ρ r D z₀ z_star) :=
    antitone_nat_of_succ_le fun k ↦ by linarith [hstep_lyap k, hterm_nonneg k]
  have hlast_bound : ∀ k : ℕ, (1 - E k) * (1 - D / (2 * r - 2)) *
        (lineSearchSEGSum L ρ (k + 1)) ^ 2 * infDist 0 (opAdd (ofFun F) G (z (k + 1))) ^ 2 ≤
      ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2 := fun k ↦ by
    have hlb := (hLyap_lb k).trans (show lineSearchSEGLyap F G α L ρ r D z₀ z_star (k + 1) ≤
        ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 by
      simpa [lineSearchSEGLyap_zero] using hanti (Nat.zero_le (k + 1)))
    rw [show 2 * (r - 1) = 2 * r - 2 by ring] at hlb
    rw [show ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2 =
        (((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2) / D by ring, le_div_iff₀' hD_pos]
    linarith
  refine ⟨hsum_pair.1, hsum_pair.2, hlast_bound, fun {k} hk ↦ ?_⟩
  have h1mEk : 0 < 1 - E k := sub_pos.mpr hk
  have hsig_pos : 0 < lineSearchSEGSum L ρ (k + 1) :=
    lineSearchSEGSum_pos hρ (Nat.succ_le_succ (Nat.zero_le k))
  have hlb := hlast_bound k; have hnum_pos : 0 < 2 * (r - 1) * D - D ^ 2 := by nlinarith
  rw [show 2 * r - 2 = 2 * (r - 1) by ring,
    show (1 - E k) * (1 - D / (2 * (r - 1))) * (lineSearchSEGSum L ρ (k + 1)) ^ 2 =
      (1 - E k) * (2 * (r - 1) * D - D ^ 2) * (lineSearchSEGSum L ρ (k + 1)) ^ 2 /
        (2 * (r - 1) * D) by field_simp [hr1.ne', hD_pos.ne']] at hlb
  have hden_pos : 0 < (1 - E k) * (2 * (r - 1) * D - D ^ 2) *
      (lineSearchSEGSum L ρ (k + 1)) ^ 2 := by positivity
  rw [← le_div_iff₀' (div_pos hden_pos (by positivity))] at hlb
  refine hlb.trans_eq ?_; field_simp [hden_pos.ne', hr1.ne', hD_pos.ne']

/-- Shifted-index variant of `lineSearchSEG_slack_rate` (`coro:linesearchseg+constant`,
`Manuscript.tex:966-981`) keeping `ρTilde k` at `z_k` (`L970`) and pairing `ρ k - ρTilde (k + 1)`
with `E (k + 1) ∈ [0, 1]`, yielding the exact `k`-indexed last-iterate bound (`L978`) for all
`k : ℕ` alongside the ergodic bound with `1 - E (k + 1)`. -/
theorem lineSearchSEG_shifted_slack_rate [CompleteSpace H] {F : H → H} {G : H → Set H}
    (hG : IsMaximalMonotone G) {α L ρ ρTilde E : ℕ → ℝ} {r D : ℝ} {z₀ z_star : H}
    (hr : 1 < r) (hD_pos : 0 < D) (hD_lt : D < 2 * (r - 1)) (hE : ∀ k, E k ∈ Set.Icc (0 : ℝ) 1)
    (hL : ∀ k, 0 < L k) (hρ : ∀ k, -(1 / (2 * L k)) < ρ k) (hρ_mono : Monotone ρ)
    (hα : ∀ k, α k = r * (1 / (2 * L k) + ρ k) /
      (lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k)))
    (hcom : ∀ k, ρ k * ‖(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k)‖ ^ 2 ≤
      ⟪(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k),
        lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZ F G α L ρ r D z₀ k⟫_ℝ)
    (hlip : ∀ k, ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) -
        F (lineSearchSEGZHalf F G α L ρ r D z₀ k)‖ ≤
      L k * ‖lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZHalf F G α L ρ r D z₀ k‖)
    (hstar : ∀ k, ρTilde k * ‖F (lineSearchSEGZ F G α L ρ r D z₀ k) +
          lineSearchSEGGtilde F G α L ρ r D z₀ k‖ ^ 2 ≤
        ⟪F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k,
          lineSearchSEGZ F G α L ρ r D z₀ k - z_star⟫_ℝ)
    (hslack : ∀ k, ρ k - ρTilde (k + 1) ≤
      (E (k + 1) / r) * (1 - D / (2 * (r - 1))) * lineSearchSEGSum L ρ (k + 1)) :
    let term : ℕ → ℝ := fun k ↦ (D / 2) * (1 / (2 * L k) + ρ k) * (r - 1 - D / 2) *
      ((r - 1) * (1 / (2 * L k) + ρ k) + 2 * (1 - E (k + 1)) * lineSearchSEGSum L ρ (k + 1)) *
      infDist 0 (opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ (k + 1))) ^ 2
    Summable term ∧ ∑' k, term k ≤ ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 ∧
      (∀ k : ℕ, (1 - E k) * (1 - D / (2 * r - 2)) * (lineSearchSEGSum L ρ k) ^ 2 *
          infDist 0 (opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ k)) ^ 2 ≤
        ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2) ∧
      ∀ {k : ℕ}, 1 ≤ k → E k < 1 →
        infDist 0 (opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ k)) ^ 2 ≤
          (r ^ 2 * (r - 1) ^ 2 /
            ((1 - E k) * (2 * (r - 1) * D - D ^ 2) * (lineSearchSEGSum L ρ k) ^ 2)) *
            ‖z₀ - z_star‖ ^ 2 := by
  intro term
  obtain ⟨hs, hts, hlast, hdiv⟩ := lineSearchSEG_slack_rate (ρTilde := fun k ↦ ρTilde (k + 1))
    (E := fun k ↦ E (k + 1)) hG hr hD_pos hD_lt (fun k ↦ hE (k + 1)) hL hρ hρ_mono hα hcom hlip
    (fun k ↦ hstar (k + 1)) hslack
  refine ⟨hs, hts, fun k ↦ ?_, fun {k} hk hEk ↦ ?_⟩
  · cases k with
    | zero =>
      rw [lineSearchSEGSum_zero, zero_pow two_ne_zero, mul_zero, zero_mul]
      have : 0 ≤ r ^ 3 - r ^ 2 := by nlinarith
      positivity
    | succ m => exact hlast m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 1 m] at hEk ⊢
    exact hdiv hEk

/-- Uniform-slack specialization (`E ∈ [0, 1)`) of `lineSearchSEG_slack_rate`
(`coro:linesearchseg+constant`, `Manuscript.tex:966-981`). -/
theorem lineSearchSEG_constant_slack_rate [CompleteSpace H] {F : H → H} {G : H → Set H}
    (hG : IsMaximalMonotone G) {α L ρ ρTilde : ℕ → ℝ} {r D E : ℝ} {z₀ z_star : H}
    (hr : 1 < r) (hD_pos : 0 < D) (hD_lt : D < 2 * (r - 1)) (hE : E ∈ Set.Ico (0 : ℝ) 1)
    (hL : ∀ k, 0 < L k) (hρ : ∀ k, -(1 / (2 * L k)) < ρ k) (hρ_mono : Monotone ρ)
    (hα : ∀ k, α k = r * (1 / (2 * L k) + ρ k) /
      (lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k)))
    (hcom : ∀ k, ρ k * ‖(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k)‖ ^ 2 ≤
      ⟪(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k),
        lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZ F G α L ρ r D z₀ k⟫_ℝ)
    (hlip : ∀ k, ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) -
        F (lineSearchSEGZHalf F G α L ρ r D z₀ k)‖ ≤
      L k * ‖lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZHalf F G α L ρ r D z₀ k‖)
    (hstar : ∀ k, ρTilde k * ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
          lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)‖ ^ 2 ≤
        ⟪F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
            lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1),
          lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - z_star⟫_ℝ)
    (hslack : ∀ k,
      ρ k - ρTilde k ≤ (E / r) * (1 - D / (2 * (r - 1))) * lineSearchSEGSum L ρ (k + 1)) :
    let term : ℕ → ℝ := fun k ↦ (D / 2) * (1 / (2 * L k) + ρ k) * (r - 1 - D / 2) *
      ((r - 1) * (1 / (2 * L k) + ρ k) + 2 * (1 - E) * lineSearchSEGSum L ρ (k + 1)) *
      infDist 0 (opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ (k + 1))) ^ 2
    Summable term ∧ ∑' k, term k ≤ ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 ∧
      (∀ k : ℕ, (1 - E) * (1 - D / (2 * r - 2)) * (lineSearchSEGSum L ρ k) ^ 2 *
          infDist 0 (opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ k)) ^ 2 ≤
        ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2) ∧
      ∀ {k : ℕ}, 1 ≤ k →
        infDist 0 (opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ k)) ^ 2 ≤
          (r ^ 2 * (r - 1) ^ 2 /
            ((1 - E) * (2 * (r - 1) * D - D ^ 2) * (lineSearchSEGSum L ρ k) ^ 2)) *
            ‖z₀ - z_star‖ ^ 2 := by
  intro term
  obtain ⟨hs, hts, hlast, hdiv⟩ := lineSearchSEG_slack_rate hG (E := fun _ ↦ E) hr hD_pos hD_lt
    (fun _ ↦ Set.Ico_subset_Icc_self hE) hL hρ hρ_mono hα hcom hlip hstar hslack
  refine ⟨hs, hts, fun k ↦ ?_, fun {k} hk ↦ ?_⟩
  · cases k with
    | zero =>
      rw [lineSearchSEGSum_zero, zero_pow two_ne_zero, mul_zero, zero_mul]
      have : 0 ≤ r ^ 3 - r ^ 2 := by nlinarith
      positivity
    | succ m => exact hlast m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 1 m]
    exact hdiv hE.2

/-- Universally quantifying `z : H` in `c * ‖v‖^2 ≤ ⟪v, z - z_star⟫_ℝ` forces `v = 0`; in
particular, requiring `∀ z, \tilde{\rho}_k ‖F(z_k) + \tilde{G}_k‖^2 ≤ ⟪F(z_k) + \tilde{G}_k,
z - z_star⟫_ℝ` forces `F(z_k) + \tilde{G}_k = 0`. -/
theorem lineSearchSEG_forall_z_trivializes {v z_star : H} {c : ℝ}
    (h : ∀ z : H, c * ‖v‖ ^ 2 ≤ ⟪v, z - z_star⟫_ℝ) : v = 0 := by
  have h1 := h (z_star + (c - 1) • v)
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

private noncomputable def tentBump (c v x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  max 0 (1 - 2 * ‖x - c‖) • v
private lemma norm_tentBump_sub_le (c v x y : EuclideanSpace ℝ (Fin 2)) :
    ‖tentBump c v x - tentBump c v y‖ ≤ (2 * ‖v‖) * ‖x - y‖ := by
  dsimp [tentBump]; rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have hmax := abs_max_sub_max_le_abs (1 - 2 * ‖x - c‖) (1 - 2 * ‖y - c‖) 0
  rw [max_comm (0 : ℝ), max_comm (0 : ℝ)] at *
  have hsub : |(1 - 2 * ‖x - c‖) - (1 - 2 * ‖y - c‖)| = 2 * |‖x - c‖ - ‖y - c‖| := by
    rw [show (1 - 2 * ‖x - c‖) - (1 - 2 * ‖y - c‖) = -2 * (‖x - c‖ - ‖y - c‖) by ring, abs_mul]
    norm_num
  have htri : |‖x - c‖ - ‖y - c‖| ≤ ‖x - y‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - c) (y - c)
  have hv := norm_nonneg v; nlinarith
private lemma tentBump_eq_zero_of_coord (c v x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2)
    (hi : (1 / 2 : ℝ) ≤ |x i - c i|) : tentBump c v x = 0 := by
  have hsq : (x i - c i) ^ 2 ≤ ‖x - c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [sq] <;> nlinarith [sq_nonneg ((x - c) 0), sq_nonneg ((x - c) 1)]
  have habs : |x i - c i| ≤ ‖x - c‖ := (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg _))
  dsimp [tentBump]; rw [max_eq_left (by linarith), zero_smul]
private lemma toLp2_add (a₁ b₁ a₂ b₂ : ℝ) :
    (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) + WithLp.toLp 2 ![a₂, b₂] =
      WithLp.toLp 2 ![a₁ + a₂, b₁ + b₂] := by ext i; fin_cases i <;> simp
private lemma toLp2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![a₂, b₂] =
      WithLp.toLp 2 ![a₁ - a₂, b₁ - b₂] := by ext i; fin_cases i <;> simp
private lemma toLp2_smul (t a b : ℝ) :
    t • (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![t * a, t * b] := by
  ext i; fin_cases i <;> simp
private lemma toLp2_eq_of_coords {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![a₂, b₂] := by
  subst ha; subst hb; rfl
private lemma toLp2_inner (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 ![a₂, b₂]⟫_ℝ =
      a₁ * a₂ + b₁ * b₂ := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma toLp2_norm_sq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, toLp2_inner]; ring

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that even after replacing `∀ z` with
`z_k - z_star`, pairing `ρ k` with `ρTilde k` at `z_k` under `E_k ∈ [0, 1]` (`E_0 = 0`,
`E_1 = 1 / 2`, `E_{k≥2} = 0`, `G = ofFun 0`, `r = 2`, `D = 3 / 2`, `z_star = 0`, `z_0 = (1, 0)`)
admits a globally Lipschitz map `F` with `F 0 = 0` satisfying all unshifted-slack hypotheses while
violating both the ergodic `tsum` bound (`> 2`) and the `k = 1` bound (`> 4 / 3`). -/
theorem lineSearchSEG_nonmonotone_Ek_counterexample :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L ρ ρTilde E α : ℕ → ℝ)
      (LipConst : ℝ),
      let G : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun 0
      let r : ℝ := 2; let D : ℝ := 3 / 2
      let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      let z_star : EuclideanSpace ℝ (Fin 2) := 0
      0 < LipConst ∧ (∀ x y, ‖F x - F y‖ ≤ LipConst * ‖x - y‖) ∧
      z_star ∈ zeroSet (opAdd (ofFun F) G) ∧ IsMaximalMonotone G ∧
      (∀ k, 0 < L k) ∧ (∀ k, -(1 / (2 * L k)) < ρ k) ∧ Monotone ρ ∧
      E 0 = 0 ∧ E 1 = 1 / 2 ∧ (∀ k, 2 ≤ k → E k = 0) ∧ (∀ k, E k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k, α k = r * (1 / (2 * L k) + ρ k) /
        (lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k))) ∧
      (∀ k, ρ k * ‖(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
            lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
          (F (lineSearchSEGZ F G α L ρ r D z₀ k) +
            lineSearchSEGGtilde F G α L ρ r D z₀ k)‖ ^ 2 ≤
        ⟪(F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
            lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) -
          (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k),
          lineSearchSEGZ F G α L ρ r D z₀ (k + 1) - lineSearchSEGZ F G α L ρ r D z₀ k⟫_ℝ) ∧
      (∀ k, ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) -
          F (lineSearchSEGZHalf F G α L ρ r D z₀ k)‖ ≤
        L k * ‖lineSearchSEGZ F G α L ρ r D z₀ (k + 1) -
          lineSearchSEGZHalf F G α L ρ r D z₀ k‖) ∧
      (∀ k, ρTilde k * ‖F (lineSearchSEGZ F G α L ρ r D z₀ k) +
            lineSearchSEGGtilde F G α L ρ r D z₀ k‖ ^ 2 ≤
          ⟪F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k,
            lineSearchSEGZ F G α L ρ r D z₀ k - z_star⟫_ℝ) ∧
      (∀ k, ρ k - ρTilde k ≤
        (E k / r) * (1 - D / (2 * (r - 1))) * lineSearchSEGSum L ρ (k + 1)) ∧
      ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 <
        ∑' k, (D / 2) * (1 / (2 * L k) + ρ k) * (r - 1 - D / 2) *
          ((r - 1) * (1 / (2 * L k) + ρ k) + 2 * (1 - E k) * lineSearchSEGSum L ρ (k + 1)) *
          infDist 0 (opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ (k + 1))) ^ 2 ∧
      ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2 <
        (1 - E 1) * (1 - D / (2 * r - 2)) * (lineSearchSEGSum L ρ 1) ^ 2 *
          infDist 0 (opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ 1)) ^ 2 := by
  let H2 := EuclideanSpace ℝ (Fin 2); let G : H2 → Set H2 := ofFun 0
  let r : ℝ := 2; let D : ℝ := 3 / 2
  let z₀ : H2 := WithLp.toLp 2 ![1, 0]; let c₁ : H2 := WithLp.toLp 2 ![-10, 0]
  let c_half : H2 := WithLp.toLp 2 ![-2607 / 695, -18382 / 2085]
  let v₀ : H2 := WithLp.toLp 2 ![1, 0]; let v₁ : H2 := WithLp.toLp 2 ![2 / 5, 4 / 5]
  let v_half : H2 := WithLp.toLp 2 ![13 / 2085, 26 / 2085]
  let F : H2 → H2 := fun x ↦ tentBump z₀ v₀ x + tentBump c₁ v₁ x + tentBump c_half v_half x
  let L : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 11 else if k = 1 then 1 / 200 else 1
  let ρ : ℕ → ℝ := fun _ ↦ 1; let ρTilde : ℕ → ℝ := fun k ↦ if k = 1 then -5 else 1
  let E : ℕ → ℝ := fun k ↦ if k = 1 then 1 / 2 else 0
  let α : ℕ → ℝ := fun k ↦
    r * (1 / (2 * L k) + ρ k) / (lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k))
  let LipConst : ℝ := 2 * ‖v₀‖ + 2 * ‖v₁‖ + 2 * ‖v_half‖ + 1
  set z := lineSearchSEGZ F G α L ρ r D z₀; set u := lineSearchSEGU F G α L ρ r D z₀
  set g := lineSearchSEGGtilde F G α L ρ r D z₀; set zT := lineSearchSEGZTilde F G α L ρ r D z₀
  set zH := lineSearchSEGZHalf F G α L ρ r D z₀
  have hFz0 : F z₀ = v₀ := by
    dsimp only [F]; rw [tentBump_eq_zero_of_coord c₁ v₁ z₀ 0 (by simp [z₀, c₁]; norm_num),
      tentBump_eq_zero_of_coord c_half v_half z₀ 1 (by simp [z₀, c_half]; norm_num),
      add_zero, add_zero]
    dsimp only [tentBump]
    rw [sub_self, norm_zero, mul_zero, sub_zero, max_eq_right zero_le_one, one_smul]
  have hFc1 : F c₁ = v₁ := by
    dsimp only [F]; rw [tentBump_eq_zero_of_coord z₀ v₀ c₁ 0 (by simp [z₀, c₁]; norm_num),
      tentBump_eq_zero_of_coord c_half v_half c₁ 1 (by simp [c₁, c_half]; norm_num),
      zero_add, add_zero]
    dsimp only [tentBump]
    rw [sub_self, norm_zero, mul_zero, sub_zero, max_eq_right zero_le_one, one_smul]
  have hFch : F c_half = v_half := by
    dsimp only [F]; rw [tentBump_eq_zero_of_coord z₀ v₀ c_half 1 (by simp [z₀, c_half]; norm_num),
      tentBump_eq_zero_of_coord c₁ v₁ c_half 1 (by simp [c₁, c_half]; norm_num),
      add_zero, zero_add]
    dsimp only [tentBump]
    rw [sub_self, norm_zero, mul_zero, sub_zero, max_eq_right zero_le_one, one_smul]
  have hF_strip : ∀ p : H2, p 1 ∈ Set.Icc (-7 : ℝ) (-3) → F p = 0 := fun p ⟨hlo, hhi⟩ ↦ by
    dsimp [F]; rw [tentBump_eq_zero_of_coord z₀ v₀ p 1
        (by have h : z₀ 1 = 0 := rfl; rw [h, sub_zero, abs_of_neg (by linarith)]; linarith),
      tentBump_eq_zero_of_coord c₁ v₁ p 1
        (by have h : c₁ 1 = 0 := rfl; rw [h, sub_zero, abs_of_neg (by linarith)]; linarith),
      tentBump_eq_zero_of_coord c_half v_half p 1
        (by have h : c_half 1 = -18382 / 2085 := rfl; rw [h, abs_of_pos (by linarith)]; linarith),
      add_zero, add_zero]
  have hG_max : IsMaximalMonotone G := isMaximalMonotone_zero
  have hres_G : ∀ {γ : ℝ}, 0 < γ → ∀ y : H2, resolvent G γ y = y := fun hγ y ↦ by
    symm; rw [hG_max.eq_resolvent_iff_mem hγ, mem_ofFun_iff]; simp
  have hL_pos : ∀ k, 0 < L k := fun k ↦ by dsimp [L]; split_ifs <;> norm_num
  have hρ_gt : ∀ k, -(1 / (2 * L k)) < ρ k := fun k ↦ by
    have := neg_neg_of_pos (show 0 < 1 / (2 * L k) by have := hL_pos k; positivity)
    dsimp [ρ]; linarith
  have hg0 : ∀ k, g k = 0 := fun k ↦ match k with
    | 0 => lineSearchSEGGtilde_zero F G α L ρ r D z₀
    | m + 1 => mem_ofFun_iff.mp (lineSearchSEGGtilde_mem_succ (F := F) hG_max α hL_pos ρ r D z₀ m)
  have hSig1 : lineSearchSEGSum L ρ 1 = 13 / 2 := by
    rw [lineSearchSEGSum_succ, lineSearchSEGSum_zero]; dsimp [L, ρ]; norm_num
  have hSig2 : lineSearchSEGSum L ρ 2 = 215 / 2 := by
    change lineSearchSEGSum L ρ (1 + 1) = 215 / 2
    rw [lineSearchSEGSum_succ, hSig1]; dsimp [L, ρ]; norm_num
  have hα0 : α 0 = 1 := by dsimp [α, L, ρ, r]; rw [lineSearchSEGSum_zero]; norm_num
  have hα1 : α 1 = 404 / 417 := by dsimp [α, L, ρ, r]; rw [hSig1]; norm_num
  have hzT0 : zT 0 = z₀ := by
    dsimp [zT, z, u]; rw [lineSearchSEGZTilde_def, lineSearchSEGU_zero, lineSearchSEGZ_zero, hα0]
    simp
  have hzH0 : zH 0 = z₀ := by
    dsimp [zH]; rw [lineSearchSEGZHalf_def]; change zT 0 - _ = z₀; rw [hzT0, hα0]; simp
  have hz1 : z 1 = c₁ := by
    dsimp [z]; rw [lineSearchSEGZ_succ, hres_G (one_div_pos.mpr (hL_pos 0))]
    change zT 0 - (1 / L 0) • F (zH 0) - _ • (F (z 0) + g 0) = c₁
    rw [hzT0, hzH0, hFz0, hα0, sub_self, zero_mul, zero_smul, sub_zero]; dsimp [L, z₀, v₀, c₁]
    rw [toLp2_smul, toLp2_sub]; exact toLp2_eq_of_coords (by norm_num) (by norm_num)
  have hu1 : u 1 = WithLp.toLp 2 ![-19 / 20, -39 / 10] := by
    dsimp [u]; rw [lineSearchSEGU_succ, lineSearchSEGU_zero]; change z₀ - _ • (F (z 1) + g 1) = _
    rw [hz1, hg0, add_zero, hFc1]; dsimp [D, r, L, ρ, z₀, v₁]
    rw [toLp2_smul, toLp2_sub]; exact toLp2_eq_of_coords (by norm_num) (by norm_num)
  have hzT1 : zT 1 = WithLp.toLp 2 ![-2569 / 2085, -2626 / 695] := by
    dsimp [zT]; rw [lineSearchSEGZTilde_def]; change α 1 • u 1 + (1 - α 1) • z 1 = _
    rw [hu1, hz1, hα1]; dsimp [c₁]; rw [toLp2_smul, toLp2_smul, toLp2_add]
    exact toLp2_eq_of_coords (by norm_num) (by norm_num)
  have hzH1 : zH 1 = c_half := by
    dsimp [zH]; rw [lineSearchSEGZHalf_def]; change zT 1 - _ • (F (z 1) + g 1) = c_half
    rw [hzT1, hz1, hg0, add_zero, hFc1, hα1]; dsimp [L, ρ, v₁, c_half]
    rw [toLp2_smul, toLp2_sub]; exact toLp2_eq_of_coords (by norm_num) (by norm_num)
  have hz2 : z 2 = WithLp.toLp 2 ![-5221 / 2085, -4394 / 695] := by
    change lineSearchSEGZ F G α L ρ r D z₀ (1 + 1) = _
    rw [lineSearchSEGZ_succ, hres_G (one_div_pos.mpr (hL_pos 1))]
    change zT 1 - (1 / L 1) • F (zH 1) - _ • (F (z 1) + g 1) = _
    rw [hzT1, hzH1, hFch, hz1, hg0, add_zero, hFc1, hα1]; dsimp [L, ρ, v_half, v₁]
    rw [toLp2_smul, toLp2_smul, toLp2_sub, toLp2_sub]
    exact toLp2_eq_of_coords (by norm_num) (by norm_num)
  have hu2 : u 2 = WithLp.toLp 2 ![-19 / 20, -39 / 10] := by
    change lineSearchSEGU F G α L ρ r D z₀ (1 + 1) = _; rw [lineSearchSEGU_succ]
    change u 1 - _ • (F (z 2) + g 2) = _
    rw [hF_strip _ (by rw [hz2]; exact ⟨by norm_num, by norm_num⟩), hg0, add_zero, smul_zero,
      sub_zero, hu1]
  have hα_in_Ioo : ∀ m : ℕ, α (m + 1) ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦ by
    have := lineSearchSEG_step_pos hρ_gt (m + 1)
    have := lineSearchSEGSum_pos hρ_gt (Nat.succ_le_succ (Nat.zero_le m))
    have : 0 < r := by norm_num [r]
    dsimp [α]; exact ⟨div_pos (by positivity) (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith)⟩
  have htail : ∀ m : ℕ, z (m + 2) 1 ∈ Set.Icc (-7 : ℝ) (-3) ∧
      u (m + 2) 1 ∈ Set.Icc (-7 : ℝ) (-3) ∧ F (z (m + 2)) = 0 := fun m ↦ by
    induction m with
    | zero =>
      have hz2_y : z 2 1 ∈ Set.Icc (-7 : ℝ) (-3) := by rw [hz2]; exact ⟨by norm_num, by norm_num⟩
      exact ⟨hz2_y, by rw [hu2]; exact ⟨by norm_num, by norm_num⟩, hF_strip _ hz2_y⟩
    | succ j ih =>
      rcases ih with ⟨⟨hz_lo, hz_hi⟩, ⟨hu_lo, hu_hi⟩, hFzj⟩
      obtain ⟨_, hα1'⟩ := hα_in_Ioo (j + 1); have h1mα : 0 < 1 - α (j + 2) := sub_pos.mpr hα1'
      have hzTj_strip : zT (j + 2) 1 ∈ Set.Icc (-7 : ℝ) (-3) := by
        rw [show zT (j + 2) 1 = α (j + 2) * u (j + 2) 1 + (1 - α (j + 2)) * z (j + 2) 1 by
          dsimp [zT]; rw [lineSearchSEGZTilde_def]; rfl]
        exact ⟨by nlinarith, by nlinarith⟩
      have hz_succ : z (j + 3) = zT (j + 2) := by
        dsimp [z]; rw [lineSearchSEGZ_succ, hres_G (one_div_pos.mpr (hL_pos (j + 2)))]
        change zT (j + 2) - (1 / L (j + 2)) • F (zH (j + 2)) - _ • (F (z (j + 2)) + g (j + 2)) = _
        have hzHj : zH (j + 2) = zT (j + 2) := by
          dsimp [zH]; rw [lineSearchSEGZHalf_def]
          change zT (j + 2) - _ • (F (z (j + 2)) + g (j + 2)) = _
          rw [hFzj, hg0, add_zero, smul_zero, sub_zero]
        rw [hzHj, hF_strip _ hzTj_strip, hFzj, hg0, add_zero, smul_zero, smul_zero, sub_zero,
          sub_zero]
      have hFz_succ : F (z (j + 3)) = 0 := hF_strip _ (hz_succ ▸ hzTj_strip)
      have hu_succ : u (j + 3) = u (j + 2) := by
        dsimp [u]; rw [lineSearchSEGU_succ]
        change u (j + 2) - _ • (F (z (j + 3)) + g (j + 3)) = _
        rw [hFz_succ, hg0, add_zero, smul_zero, sub_zero]
      exact ⟨hz_succ ▸ hzTj_strip, hu_succ ▸ ⟨hu_lo, hu_hi⟩, hFz_succ⟩
  have hFz_ge2 : ∀ k : ℕ, 2 ≤ k → F (z k) = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm 2 m]; exact (htail m).2.2
  have hinner_v0 : ⟪v₀, v₀⟫_ℝ = 1 := by dsimp [v₀]; rw [toLp2_inner]; norm_num
  have hinner_v1 : ⟪v₁, v₁⟫_ℝ = 4 / 5 := by dsimp [v₁]; rw [toLp2_inner]; norm_num
  have hinf1 : infDist 0 (opAdd (ofFun F) G (z 1)) ^ 2 = 4 / 5 := by
    rw [show opAdd (ofFun F) G (z 1) = {v₁} by ext w; simp [G, hz1, hFc1, mem_ofFun_iff],
      infDist_singleton, dist_zero_left, ← real_inner_self_eq_norm_sq, hinner_v1]
  have hz0_norm : ‖z₀ - (0 : H2)‖ ^ 2 = 1 := by
    rw [sub_zero, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [z₀]
  let term : ℕ → ℝ := fun k ↦ (D / 2) * (1 / (2 * L k) + ρ k) * (r - 1 - D / 2) *
    ((r - 1) * (1 / (2 * L k) + ρ k) + 2 * (1 - E k) * lineSearchSEGSum L ρ (k + 1)) *
    infDist 0 (opAdd (ofFun F) G (z (k + 1))) ^ 2
  have htsum_eq : ∑' k, term k = 1521 / 80 := by
    have hterm_succ : ∀ m : ℕ, term (m + 1) = 0 := fun m ↦ by
      dsimp [term]
      rw [show opAdd (ofFun F) G (z (m + 2)) = {0} by
          ext w; simp [G, hFz_ge2 (m + 2) (by omega), mem_ofFun_iff],
        infDist_singleton, dist_zero_left, norm_zero]; ring
    have hsum : Summable term := (summable_nat_add_iff 1).mp (by simp [hterm_succ, summable_zero])
    rw [hsum.tsum_eq_zero_add]; simp [show term 0 = 1521 / 80 by
      dsimp [term]; rw [hSig1, hinf1]; dsimp [D, L, ρ, r, E]; norm_num, hterm_succ]
  refine ⟨F, L, ρ, ρTilde, E, α, LipConst, by dsimp [LipConst]; positivity, fun x y ↦ by
    rw [show F x - F y = (tentBump z₀ v₀ x - tentBump z₀ v₀ y) +
      (tentBump c₁ v₁ x - tentBump c₁ v₁ y) +
      (tentBump c_half v_half x - tentBump c_half v_half y) by dsimp [F]; abel]
    have h1 := norm_add_le ((tentBump z₀ v₀ x - tentBump z₀ v₀ y) +
      (tentBump c₁ v₁ x - tentBump c₁ v₁ y)) (tentBump c_half v_half x - tentBump c_half v_half y)
    have h2 := norm_add_le (tentBump z₀ v₀ x - tentBump z₀ v₀ y)
      (tentBump c₁ v₁ x - tentBump c₁ v₁ y)
    have := norm_tentBump_sub_le z₀ v₀ x y; have := norm_tentBump_sub_le c₁ v₁ x y
    have := norm_tentBump_sub_le c_half v_half x y; have := norm_nonneg (x - y)
    dsimp [LipConst]; linarith,
    by rw [mem_zeroSet_iff, mem_opAdd_iff]; refine ⟨F 0, rfl, 0, rfl, ?_⟩
       dsimp [F]; simp [tentBump_eq_zero_of_coord z₀ v₀ 0 0 (by simp [z₀]; norm_num),
         tentBump_eq_zero_of_coord c₁ v₁ 0 0 (by simp [c₁]; norm_num),
         tentBump_eq_zero_of_coord c_half v_half 0 1 (by simp [c_half]; norm_num)],
    hG_max, hL_pos, hρ_gt, monotone_const, by simp [E], by simp [E],
    fun k hk ↦ by dsimp [E]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    fun k ↦ by dsimp [E]; split_ifs <;> constructor <;> norm_num, fun _ ↦ rfl,
    fun k ↦ by
      change ρ k * ‖(F (z (k + 1)) + g (k + 1)) - (F (z k) + g k)‖ ^ 2 ≤
        ⟪(F (z (k + 1)) + g (k + 1)) - (F (z k) + g k), z (k + 1) - z k⟫_ℝ
      rw [hg0, hg0, add_zero, add_zero]; rcases k with _ | _ | m
      · rw [show z 0 = z₀ from lineSearchSEGZ_zero _ _ _ _ _ _ _ _, hz1, hFz0, hFc1]
        dsimp [ρ, v₁, v₀, c₁, z₀]; rw [toLp2_sub, toLp2_sub, toLp2_norm_sq, toLp2_inner]; norm_num
      · rw [hFz_ge2 2 (le_refl 2), hz1, hz2, hFc1, zero_sub, norm_neg,
          show -(v₁ : H2) = WithLp.toLp 2 ![-2 / 5, -4 / 5] from
            neg_eq_iff_add_eq_zero.mpr
              (by dsimp [v₁]; rw [toLp2_add]; ext i; fin_cases i <;> simp <;> norm_num)]
        dsimp [ρ, v₁, c₁]; rw [toLp2_sub, toLp2_norm_sq, toLp2_inner]; norm_num
      · rw [hFz_ge2 (m + 3) (by omega), hFz_ge2 (m + 2) (by omega)]; simp,
    fun k ↦ by
      change ‖F (z (k + 1)) - F (zH k)‖ ≤ L k * ‖z (k + 1) - zH k‖; rcases k with _ | _ | m
      · rw [hz1, hzH0, hFc1, hFz0]; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [mul_pow]; dsimp [L, v₁, v₀, c₁, z₀]
        rw [toLp2_sub, toLp2_sub, toLp2_norm_sq, toLp2_norm_sq]; norm_num
      · rw [hFz_ge2 2 (le_refl 2), hz2, hzH1, hFch, zero_sub, norm_neg]
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [mul_pow]
        dsimp [L, v_half, c_half]; rw [toLp2_sub, toLp2_norm_sq, toLp2_norm_sq]; norm_num
      · have hFzH : F (zH (m + 2)) = 0 := by
          dsimp [zH]; rw [lineSearchSEGZHalf_def]
          change F (zT (m + 2) - _ • (F (z (m + 2)) + g (m + 2))) = 0
          rw [hFz_ge2 (m + 2) (by omega), hg0, add_zero, smul_zero, sub_zero]
          refine hF_strip _ ?_
          obtain ⟨⟨hz_lo, hz_hi⟩, ⟨hu_lo, hu_hi⟩, _⟩ := htail m
          obtain ⟨_, hα1'⟩ := hα_in_Ioo (m + 1); have h1mα : 0 < 1 - α (m + 2) := sub_pos.mpr hα1'
          rw [show zT (m + 2) 1 = α (m + 2) * u (m + 2) 1 + (1 - α (m + 2)) * z (m + 2) 1 by
            dsimp [zT]; rw [lineSearchSEGZTilde_def]; rfl]
          exact ⟨by nlinarith, by nlinarith⟩
        rw [hFz_ge2 (m + 3) (by omega), hFzH, sub_self, norm_zero]; positivity,
    fun k ↦ by
      change ρTilde k * ‖F (z k) + g k‖ ^ 2 ≤ ⟪F (z k) + g k, z k - 0⟫_ℝ
      rw [hg0, add_zero, sub_zero]; rcases k with _ | _ | m
      · rw [show z 0 = z₀ from lineSearchSEGZ_zero _ _ _ _ _ _ _ _, hFz0,
          ← real_inner_self_eq_norm_sq, hinner_v0]; dsimp [ρTilde, v₀, z₀]; norm_num
      · rw [hz1, hFc1, ← real_inner_self_eq_norm_sq, hinner_v1, PiLp.inner_apply,
          Fin.sum_univ_two]; simp [ρTilde, v₁, c₁]; norm_num
      · rw [hFz_ge2 (m + 2) (by omega)]; simp,
    fun k ↦ by
      rcases k with _ | _ | m
      · dsimp [ρ, ρTilde, E]; norm_num
      · rw [hSig2]; dsimp [ρ, ρTilde, E, r, D]; norm_num
      · have := lineSearchSEGSum_nonneg hρ_gt (m + 3); dsimp [ρ, ρTilde, E, r, D]; norm_num,
    by change ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - (0 : H2)‖ ^ 2 < ∑' k, term k
       rw [hz0_norm, htsum_eq]; norm_num [r],
    by rw [hz0_norm, hSig1, hinf1]; dsimp [r, D, E]; norm_num⟩

end LineSearchSEGConstantSlack

end Papers.arxiv_2406_10793

end
