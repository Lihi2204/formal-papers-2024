module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "On Generalization Error
   Bounds for Transformers" ("On Generalisation Error Bounds for Transformers"),
   arXiv:2410.11500 (IT2026_Transformerv6.tex; metadata v1),
   https://arxiv.org/abs/2410.11500. Original paper copyright (c) 2026 Lan V. Truong,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2410_11500.Defs

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2410.11500`

Compiling Lean 4 counterexamples on genuine carriers (satisfying every standing and local
assumption of the source preprint) for all four literal statement discrepancies in Lan V. Truong,
*"On Generalization Error Bounds for Transformers"* (`arXiv:2410.11500v1`,
`IT2026_Transformerv6.tex`), under standard Lean axioms:

1. **Discrepancy 1 (Reversed covering quantifier order in Dudley's bound)**:
   On $\mathrm{Fin}\,100$ with $x = \mathrm{id}$ and the Rademacher sign class
   $\mathcal{F} = \{f : \mathrm{Fin}\,100 \to \mathbb{R} \mid \forall i,\; f(i) \in \{1, -1\}\}$,
   the reversed-quantifier functional `literalMaxMinCoveringNumber ℱ (1 / 2) x` is at most `3`
   (covered by the three constant functions $-2/3$, $0$, $2/3$), whereas
   `paperEmpiricalRademacher ℱ x = 1`, strictly exceeding the discrete Dudley entropy sum at
   $c_x = 1, m = 1$.
2. **Discrepancy 2 (Missing linear $r_w$ or $k$ factor in $(2,1)$-norm covering bounds)**:
   On $d = 1$, $k = r_w \ge 1$, $V = \top \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;
   (\mathrm{Fin}\,k)$, $B_w = 1$, $B_x = 1$, $N = 1$, and $\varepsilon = 1/2$,
   `subspaceL21LinearClass k 1 ⊤ 1` maps onto the unit Euclidean ball in $\mathbb{R}^k$ on
   $x_0 = (1)$, yielding log-covering number (and worst-case $\ell_1$-ball log-covering number) at
   least $k \log 2$ and refuting $C \frac{B_w^2 B_x^2}{\varepsilon^2} \log(r_w d)$ and the
   `lem:aux2` minimum bound at $k = r_w = 1$ (where $\log 1 = 0$) and for all $C > 0$ at
   sufficiently large $k \ge 2$. Analogously, on $d = k \ge 1$ and $1 \le r_w \le k$ (satisfying
   the Section III-B standing hypothesis $1 \le r_w \le \min(d, k)$), `rankL21LinearClass k k r_w 1`
   on $x_0 = e_1$ maps onto the closed Euclidean unit ball in $\mathbb{R}^k$, refuting
   $C \frac{B_w^2 B_x^2}{\varepsilon^2} \log(k d)$ and the `lem:aux2b` minimum at $k = d = r_w = 1$
   and for all $C > 0$ at sufficiently large $k = d \ge 2$. Moreover, under the unrestricted
   $\varepsilon > 0$ hypothesis of Lemma `lem:aux2b`, $\varepsilon = \max(2C, 2)$ yields
   log-covering number $0$ while $\frac{1}{2} \log(C^2 / \varepsilon^2) < 0$.
3. **Discrepancy 3 (Stiefel covering exponent vanishing on the diagonal $m = r_w = 1$)**:
   At $m = r_w = 1$ and $\eta = 1/2 \in (0, 1)$, the exponent $m r_w - r_w(r_w + 1)/2$ equals $0$,
   so $(C_0 / \eta)^{m r_w - r_w(r_w + 1)/2} = 1$ for every $C_0 \in \mathbb{R}$, whereas
   $\mathrm{St}(1, 1) = \{[-1], [+1]\}$ has $(1/2)$-covering number $2$.
4. **Discrepancy 4 (Omitted $\log(2d)$ term, double $B_{W_c}$, unnormalized Rademacher
   expectation, and $(1,\infty)$ matrix norm index transposition)**:
   For $d = 2, k = 1, T = 1, n = 1$, $\mathcal{W}_{QK} = \{0\}$, unit norm bounds,
   $\sigma = \mathrm{id}$, $x_{\mathrm{[CLS]}} = (1, 0)$, and $X_0 = \begin{pmatrix} 1 & 0
   \end{pmatrix}$, the query-key class $\mathcal{H}$ has zero log-covering number (so the covering
   hypothesis holds with $a = 0, b = 1, q = 0, \varepsilon_0 = 1/2$), yet
   `paperEmpiricalRademacher` equals $1$ while the claimed upper bound evaluates to $0$.
   At $B_{W_c} = 1/100, B_{W_v} = 100$, the literal double-$B_{W_c}$ coefficient
   $B_w B_{W_c} L_\sigma B_{W_c}$ fails even with the $+\,12\dots\sqrt{\log(2d)}/\sqrt{n}$ term
   and $1/n$ factor restored; and at $n = 2$, omitting the $1/n$ factor yields unnormalized
   expectation $1 > 1/2 =$ `paperEmpiricalRademacher`.
   Separately, $A = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ has column-sum maximum $1$ but
   `rowL1LInfNorm A = 2` and $\|A (1, 1)^\top\|_\infty = 2$.

## Main declarations

- `Papers.«arxiv-2410.11500».erratum1_reversed_covering_le_three`
- `Papers.«arxiv-2410.11500».erratum1_dudley_counterexample`
- `Papers.«arxiv-2410.11500».erratum2_l21_covering_ge`
- `Papers.«arxiv-2410.11500».erratum2_l21_covering_counterexample`
- `Papers.«arxiv-2410.11500».erratum2_subspace_worstCase_l21_covering_counterexample`
- `Papers.«arxiv-2410.11500».erratum2_rank_l21_covering_counterexample`
- `Papers.«arxiv-2410.11500».erratum2_lem_aux2b_unrestricted_counterexample`
- `Papers.«arxiv-2410.11500».erratum3_stiefel_diagonal_counterexample`
- `Papers.«arxiv-2410.11500».erratum4_missing_log2d_counterexample`
- `Papers.«arxiv-2410.11500».erratum4_eq2_norm_transposition`
- `Papers.«arxiv-2410.11500».erratum4_double_BWc_and_unnormalized_counterexample`

## Source correspondence

- `IT2026_Transformerv6.tex`:
  - Section II-C, unnumbered display (lines 203–213) and Section V-A, Lemma `lem:dudley`
    (Eq. 41, lines 1426–1431):
    `erratum1_reversed_covering_le_three`, `erratum1_dudley_counterexample`.
  - Section III-A, Theorem `thm:main1` (unnumbered display, lines 579–588) and Lemma `lem:aux2`
    (Eq. 8, `\label{askme}`, line 604), and Section III-B, Lemma `lem:aux2b`
    (line 1158, Eq. 29, `\label{askmeb}`, line 1171, and Eq. 34, line 1233):
    `erratum2_l21_covering_ge`, `erratum2_l21_covering_counterexample`,
    `erratum2_subspace_worstCase_l21_covering_counterexample`,
    `erratum2_rank_l21_covering_counterexample`,
    `erratum2_lem_aux2b_unrestricted_counterexample`.
  - Section III-B, proof of Theorem `thm:main0b`, Eq. (15) (`\label{eq:stiefel-cover}`,
    lines 826–840): `erratum3_stiefel_diagonal_counterexample`.
  - Section V-A, Theorem `thm:main` (Eq. 42, lines 1437–1443; Eq. 43, line 1448), Proof Eq. (46)
    (`\label{tfact2}`, line 1479), Corollaries `cor:18` and `cor:18b` (Eqs. 54, 56, lines 1554,
    1561, 1572), and Section II-A, unnumbered display (lines 150–153):
    `erratum4_missing_log2d_counterexample`, `erratum4_eq2_norm_transposition`,
    `erratum4_double_BWc_and_unnormalized_counterexample`.

## Statement Discrepancies

See `Papers/arxiv-2410.11500/README.md` (`## Formalization Notes`) for full discussion and sharp
repaired statements.
-/

public section

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_11500

/-! ### 1. Discrepancy 1: Reversed Covering Quantifier Order in Dudley's Bound -/

section Erratum1

private lemma paperEmpiricalRademacher_signClass {n : ℕ} (hn : 0 < n) :
    paperEmpiricalRademacher {f : Fin n → ℝ | ∀ i : Fin n, f i = 1 ∨ f i = -1} id = 1 := by
  let ℱ : Set (Fin n → ℝ) := {f | ∀ i : Fin n, f i = 1 ∨ f i = -1}
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1_mem : (fun _ : Fin n ↦ (1 : ℝ)) ∈ ℱ := fun _ ↦ Or.inl rfl
  rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_def]
  have hexp : (let _ := Classical.decEq (Fin n); 𝔼 _ε : Fin n → ℤˣ, (1 : ℝ)) = 1 :=
    Finset.expect_const
      (@Finset.univ_nonempty (Fin n → ℤˣ)
        (@Pi.instFintype (Fin n) (fun _ ↦ ℤˣ) (Classical.decEq (Fin n)) _ _) _) (1 : ℝ)
  refine (Finset.expect_congr rfl fun ε _ ↦ ?_).trans hexp
  simp_rw [Fintype.card_fin]
  have hub : ∀ y ∈ (fun f : Fin n → ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (id i)) '' ℱ, y ≤ 1 := by
    rintro _ ⟨f, hf, rfl⟩
    have hterm : ∀ i : Fin n, ((ε i : ℤ) : ℝ) * f (id i) ≤ 1 := by
      intro i
      rcases hf i with h1 | hm1 <;> rcases Int.units_eq_one_or (ε i) with hε | hε
      · simp [h1, hε]
      · simp [h1, hε]
      · simp [hm1, hε]
      · simp [hm1, hε]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (id i)
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
            (inv_nonneg.mpr hn_pos.le)
      _ = (n : ℝ)⁻¹ * (n : ℝ) := by simp
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  have hle : sSup ((fun f : Fin n → ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (id i)) '' ℱ) ≤ 1 :=
    csSup_le ⟨_, ⟨fun _ ↦ 1, h1_mem, rfl⟩⟩ hub
  let f_ε : Fin n → ℝ := fun i ↦ ((ε i : ℤ) : ℝ)
  have hf_ε : f_ε ∈ ℱ := by
    intro i
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [f_ε, h]
  have hval_ε : (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f_ε (id i) = 1 := by
    have hsum : ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f_ε (id i) = (n : ℝ) := by
      have hpt : ∀ i : Fin n, ((ε i : ℤ) : ℝ) * f_ε (id i) = 1 := by
        intro i
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [f_ε, h]
      simp_rw [hpt]
      simp
    rw [hsum, inv_mul_cancel₀ hn_pos.ne']
  have hge : 1 ≤ sSup ((fun f : Fin n → ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (id i)) '' ℱ) :=
    le_csSup ⟨1, hub⟩ ⟨f_ε, hf_ε, hval_ε⟩
  exact le_antisymm hle hge

/-- Reversed-quantifier covering bound on `Fin 100`: for the sign class
$\mathcal{F} = \{f : \mathrm{Fin}\,100 \to \mathbb{R} \mid \forall i,\; f(i) \in \{1, -1\}\}$ and
sample $x = \mathrm{id}$, `literalMaxMinCoveringNumber ℱ (1 / 2) x ≤ 3` via the three constant
functions $-2/3$, $0$, and $2/3$. -/
theorem erratum1_reversed_covering_le_three :
    let ℱ : Set (Fin 100 → ℝ) := {f | ∀ i : Fin 100, f i = 1 ∨ f i = -1}
    let x : Fin 100 → Fin 100 := id
    literalMaxMinCoveringNumber ℱ (1 / 2) x ≤ 3 := by
  classical
  dsimp only
  let ℱ : Set (Fin 100 → ℝ) := {f | ∀ i : Fin 100, f i = 1 ∨ f i = -1}
  let x : Fin 100 → Fin 100 := id
  let g₁ : Fin 100 → ℝ := fun _ ↦ -2 / 3
  let g₂ : Fin 100 → ℝ := fun _ ↦ 0
  let g₃ : Fin 100 → ℝ := fun _ ↦ 2 / 3
  let C : Finset (Fin 100 → ℝ) := {g₁, g₂, g₃}
  have hC_ne : C.Nonempty := ⟨g₁, Finset.mem_insert_self _ _⟩
  have hC_card : C.card ≤ 3 := by
    calc C.card
        ≤ ({g₂, g₃} : Finset (Fin 100 → ℝ)).card + 1 := Finset.card_insert_le g₁ _
      _ ≤ (({g₃} : Finset (Fin 100 → ℝ)).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le g₂ _) 1
      _ = 3 := by simp
  have hC_cov : ∀ f ∈ ℱ, ∀ i : Fin 100, ∃ g ∈ C, |f (x i) - g (x i)| ≤ (1 / 2 : ℝ) := by
    intro f hf i
    rcases hf i with h1 | hm1
    · refine ⟨g₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)), ?_⟩
      simp only [x, id_eq, g₃, h1]
      norm_num
    · refine ⟨g₁, Finset.mem_insert_self _ _, ?_⟩
      simp only [x, id_eq, g₁, hm1]
      norm_num
  rw [literalMaxMinCoveringNumber_def]
  refine (sInf_le ?_).trans (ENat.natCast_le_natCast.mpr hC_card)
  exact ⟨C, hC_ne, hC_cov, rfl⟩

/-- Counterexample showing that reversing the covering quantifier order invalidates the discrete
dyadic Dudley entropy bound: on $\mathrm{Fin}\,100$ with $x = \mathrm{id}$, $c_x = 1$, $m = 1$, and
$\mathcal{F} = \{f : \mathrm{Fin}\,100 \to \mathbb{R} \mid \forall i,\; f(i) \in \{1, -1\}\}$,
every $f \in \mathcal{F}$ satisfies $|f(x_i)| \le 1$ and `paperEmpiricalRademacher ℱ x = 1`,
strictly exceeding the Dudley sum evaluated with `literalMaxMinCoveringNumber`. -/
theorem erratum1_dudley_counterexample :
    let ℱ : Set (Fin 100 → ℝ) := {f | ∀ i : Fin 100, f i = 1 ∨ f i = -1}
    let x : Fin 100 → Fin 100 := id
    (∀ f ∈ ℱ, ∀ i : Fin 100, |f (x i)| ≤ 1) ∧
      paperEmpiricalRademacher ℱ x = 1 ∧
      2 * (1 / 4 : ℝ) + (12 / Real.sqrt 100) * ((1 / 2 : ℝ) - (1 / 4 : ℝ)) *
        Real.sqrt (Real.log (literalMaxMinCoveringNumber ℱ (1 / 2) x : ℝ≥0∞).toReal) <
        paperEmpiricalRademacher ℱ x := by
  dsimp only
  let ℱ : Set (Fin 100 → ℝ) := {f | ∀ i : Fin 100, f i = 1 ∨ f i = -1}
  let x : Fin 100 → Fin 100 := id
  have hbdd : ∀ f ∈ ℱ, ∀ i : Fin 100, |f (x i)| ≤ 1 := by
    intro f hf i
    rcases hf i with h1 | hm1
    · simp [x, h1]
    · simp [x, hm1]
  have hrad : paperEmpiricalRademacher ℱ x = 1 :=
    paperEmpiricalRademacher_signClass (by decide : 0 < 100)
  have hcov : literalMaxMinCoveringNumber ℱ (1 / 2) x ≤ 3 :=
    erratum1_reversed_covering_le_three
  set u : ℝ := (literalMaxMinCoveringNumber ℱ (1 / 2) x : ℝ≥0∞).toReal
  have hu_le : u ≤ 3 := by
    have hle' : (literalMaxMinCoveringNumber ℱ (1 / 2) x : ℝ≥0∞) ≤ (3 : ℝ≥0∞) := by
      exact_mod_cast hcov
    simpa [u] using ENNReal.toReal_mono (by norm_num) hle'
  have hlog_le : Real.log u ≤ Real.log 3 := by
    have hu_nn : 0 ≤ u := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · rw [← hu0, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log hu_pos hu_le
  have hlog3 : Real.log 3 < 2 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
  have hsqrt_log : Real.sqrt (Real.log u) ≤ 3 / 2 := by
    calc Real.sqrt (Real.log u)
        ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (hlog_le.trans hlog3.le)
      _ ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hbdd, hrad, ?_⟩
  rw [hrad, hsqrt100]
  nlinarith

end Erratum1

/-! ### 2. Discrepancy 2: Missing Linear `r_w` / `k` Factor in `(2,1)`-Norm Covering Bounds -/

section Erratum2

private def radialProjUnitBall {k : ℕ} (c : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  if ‖c‖ ≤ 1 then c else ‖c‖⁻¹ • c

private lemma radialProjUnitBall_mem_closedBall {k : ℕ} (c : EuclideanSpace ℝ (Fin k)) :
    radialProjUnitBall c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
  dsimp only [radialProjUnitBall]
  split_ifs with hc
  · rwa [Metric.mem_closedBall, dist_zero_right]
  · have hc_pos : 0 < ‖c‖ := lt_trans zero_lt_one (not_le.mp hc)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc_pos), inv_mul_cancel₀ hc_pos.ne']

private lemma norm_sub_radialProjUnitBall_le {k : ℕ} {y c : EuclideanSpace ℝ (Fin k)}
    (hy : ‖y‖ ≤ 1) : ‖y - radialProjUnitBall c‖ ≤ ‖y - c‖ := by
  dsimp only [radialProjUnitBall]
  split_ifs with hc
  · exact le_rfl
  · have hr1 : 1 < ‖c‖ := not_le.mp hc
    have hr0 : 0 < ‖c‖ := zero_lt_one.trans hr1
    let r : ℝ := ‖c‖
    let u : EuclideanSpace ℝ (Fin k) := r⁻¹ • c
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), inv_mul_cancel₀ hr0.ne']
    have hc_eq : c = r • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have hinner : ⟪y, u⟫_ℝ ≤ 1 :=
      (real_inner_le_norm y u).trans (by rw [hu_norm, mul_one]; exact hy)
    have hdiff : ‖y - c‖ ^ 2 - ‖y - u‖ ^ 2 = (r - 1) * (r + 1 - 2 * ⟪y, u⟫_ℝ) := by
      conv_lhs => rw [hc_eq]
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hr0,
        hu_norm, real_inner_smul_right]
      ring
    have hsq_le : ‖y - u‖ ^ 2 ≤ ‖y - c‖ ^ 2 := by nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le

private lemma empSupCoveringNumber_half_ge_and_lt_top {d k : ℕ} (hk : 1 ≤ k)
    (ℱ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)))
    (x : Fin 1 → (Fin d → ℝ))
    (hsurj : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
      ∃ f ∈ ℱ, f (x 0) = y)
    (hbdd : ∀ f ∈ ℱ, ‖f (x 0)‖ ≤ 1) :
    ((2 : ℕ) ^ k : ℕ∞) ≤ empSupCoveringNumber ℱ (1 / 2) x ∧
      empSupCoveringNumber ℱ (1 / 2) x < ⊤ := by
  classical
  have hlt : empSupCoveringNumber ℱ (1 / 2) x < ⊤ := by
    have hr_ne : Real.toNNReal (1 / 2 : ℝ) ≠ 0 := by
      intro h0
      have := congrArg NNReal.toReal h0
      norm_num at this
    have hsub : (fun f i ↦ f (x i)) '' ℱ ⊆
        Metric.closedBall (0 : Fin 1 → EuclideanSpace ℝ (Fin k)) 1 := by
      rintro _ ⟨f, hf, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i
      exact hbdd f hf
    have htb : TotallyBounded ((fun f i ↦ f (x i)) '' ℱ) :=
      (isCompact_closedBall (0 : Fin 1 → EuclideanSpace ℝ (Fin k)) 1).totallyBounded.subset hsub
    obtain ⟨N, _, hN_fin, hN_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hr_ne htb
    rw [empSupCoveringNumber_def, ProbabilityTheory.empSupCoveringNumber_def]
    exact hN_cov.externalCoveringNumber_le_encard.trans_lt (Set.encard_lt_top_iff.mpr hN_fin)
  let m : ℕ := (empSupCoveringNumber ℱ (1 / 2) x).toNat
  have hm_eq : (m : ℕ∞) = empSupCoveringNumber ℱ (1 / 2) x := ENat.natCast_toNat hlt.ne
  have hm_le : ProbabilityTheory.empSupCoveringNumber ℱ (1 / 2) x ≤ m := by
    rw [← empSupCoveringNumber_def]
    exact hm_eq.ge
  obtain ⟨C, hC_card, hC_net⟩ :=
    (ProbabilityTheory.empSupCoveringNumber_le_iff ℱ (1 / 2) x m).mp hm_le
  let C₀ : Finset (EuclideanSpace ℝ (Fin k)) := C.image (fun c ↦ radialProjUnitBall (c 0))
  have hC₀_sub : (C₀ : Set (EuclideanSpace ℝ (Fin k))) ⊆ Metric.closedBall 0 1 := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    rcases hz with ⟨c, _, rfl⟩
    exact radialProjUnitBall_mem_closedBall (c 0)
  have hC₀_cov : Metric.IsCover (1 / 2 : ℝ≥0)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)
      (C₀ : Set (EuclideanSpace ℝ (Fin k))) := by
    intro y hy
    obtain ⟨f, hf, hfx⟩ := hsurj y hy
    obtain ⟨c, hcC, hfc⟩ := hC_net f hf
    refine ⟨radialProjUnitBall (c 0), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hcC), ?_⟩
    change edist y (radialProjUnitBall (c 0)) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _), dist_eq_norm]
    have hy_norm : ‖y‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hy
    have h1 : ‖y - c 0‖ ≤ 1 / 2 := by
      have := hfc 0
      rw [hfx, max_eq_left (by norm_num)] at this
      exact this
    exact (norm_sub_radialProjUnitBall_le hy_norm).trans h1
  have hge : ((2 : ℕ) ^ k : ℕ∞) ≤ empSupCoveringNumber ℱ (1 / 2) x := by
    calc ((2 : ℕ) ^ k : ℕ∞)
        ≤ Metric.coveringNumber (1 / 2) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
          Matrix.closedBall_euclideanSpace_coveringNumber_ge hk
      _ ≤ (C₀ : Set (EuclideanSpace ℝ (Fin k))).encard :=
          hC₀_cov.coveringNumber_le_encard hC₀_sub
      _ = (C₀.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard C₀
      _ ≤ (C.card : ℕ∞) := ENat.natCast_le_natCast.mpr Finset.card_image_le
      _ ≤ (m : ℕ∞) := ENat.natCast_le_natCast.mpr hC_card
      _ = empSupCoveringNumber ℱ (1 / 2) x := hm_eq
  exact ⟨hge, hlt⟩

private lemma log_toReal_ge_mul_log_two {k : ℕ} {N : ℕ∞}
    (hge : ((2 : ℕ) ^ k : ℕ∞) ≤ N) (hlt : N < ⊤) :
    (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ≥0∞).toReal := by
  have hne : (N : ℝ≥0∞) ≠ ⊤ := ENat.toENNReal_ne_top.mpr hlt.ne
  have hle : (((2 : ℕ) ^ k : ℕ∞) : ℝ≥0∞) ≤ (N : ℝ≥0∞) := ENat.toENNReal_mono hge
  have hreal : (2 : ℝ) ^ k ≤ (N : ℝ≥0∞).toReal := by
    simpa using ENNReal.toReal_mono hne hle
  calc (k : ℝ) * Real.log 2
      = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
    _ ≤ Real.log (N : ℝ≥0∞).toReal := Real.log_le_log (by positivity) hreal

private lemma worstCaseEmpSupL1CoveringNumber_half_ge_and_lt_top {d k : ℕ}
    (ℱ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)))
    (x : Fin 1 → (Fin d → ℝ))
    (hx : ∀ i : Fin 1, vecL1Norm (x i) ≤ 1)
    (hge : ((2 : ℕ) ^ k : ℕ∞) ≤ empSupCoveringNumber ℱ (1 / 2) x)
    (hbdd_all : ∀ (x' : Fin 1 → (Fin d → ℝ)), (∀ i : Fin 1, vecL1Norm (x' i) ≤ 1) →
      ∀ f ∈ ℱ, ‖f (x' 0)‖ ≤ 1) :
    ((2 : ℕ) ^ k : ℕ∞) ≤ worstCaseEmpSupL1CoveringNumber ℱ (1 / 2) 1 1 ∧
      worstCaseEmpSupL1CoveringNumber ℱ (1 / 2) 1 1 < ⊤ := by
  classical
  have hr_ne : Real.toNNReal (1 / 2 : ℝ) ≠ 0 := by
    intro h0
    have := congrArg NNReal.toReal h0
    norm_num at this
  have htb : TotallyBounded (Metric.closedBall (0 : Fin 1 → EuclideanSpace ℝ (Fin k)) 1) :=
    (isCompact_closedBall (0 : Fin 1 → EuclideanSpace ℝ (Fin k)) 1).totallyBounded
  obtain ⟨C, _, hC_fin, hC_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hr_ne htb
  have hlt : worstCaseEmpSupL1CoveringNumber ℱ (1 / 2) 1 1 < ⊤ := by
    rw [worstCaseEmpSupL1CoveringNumber_def]
    refine (iSup₂_le fun x' hx' ↦ ?_).trans_lt (Set.encard_lt_top_iff.mpr hC_fin)
    have hsub : (fun f i ↦ f (x' i)) '' ℱ ⊆
        Metric.closedBall (0 : Fin 1 → EuclideanSpace ℝ (Fin k)) 1 := by
      rintro _ ⟨f, hf, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i
      exact hbdd_all x' hx' f hf
    have hcov' : Metric.IsCover (Real.toNNReal (1 / 2 : ℝ))
        ((fun f i ↦ f (x' i)) '' ℱ) C := fun y hy ↦ hC_cov (hsub hy)
    rw [empSupCoveringNumber_def, ProbabilityTheory.empSupCoveringNumber_def]
    exact hcov'.externalCoveringNumber_le_encard
  have hge_wc : ((2 : ℕ) ^ k : ℕ∞) ≤ worstCaseEmpSupL1CoveringNumber ℱ (1 / 2) 1 1 := by
    rw [worstCaseEmpSupL1CoveringNumber_def]
    exact le_iSup₂_of_le x hx hge
  exact ⟨hge_wc, hlt⟩

/-- Volumetric metric-entropy lower bound for $(2,1)$-norm linear classes on $d = 1$, $k \ge 1$,
$B_w = 1$, $B_x = 1$, $N = 1$, and $\varepsilon = 1/2$: on the unit-norm sample $x_0 = (1)$,
both `subspaceL21LinearClass k 1 ⊤ 1` and `rankL21LinearClass k 1 k 1` (as well as their worst-case
$\ell_1$-ball covering numbers) have log-covering number at least $k \log 2$. -/
theorem erratum2_l21_covering_ge {k : ℕ} (hk : 1 ≤ k) :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := ⊤
    let x : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 1
    Module.finrank ℝ V = k ∧
      (∀ i : Fin 1, vecL1Norm (x i) ≤ 1) ∧
      (k : ℝ) * Real.log 2 ≤
        Real.log (empSupCoveringNumber (subspaceL21LinearClass k 1 V 1) (1 / 2) x : ℝ≥0∞).toReal ∧
      (k : ℝ) * Real.log 2 ≤
        Real.log (empSupCoveringNumber (rankL21LinearClass k 1 k 1) (1 / 2) x : ℝ≥0∞).toReal ∧
      (k : ℝ) * Real.log 2 ≤
        Real.log (worstCaseEmpSupL1CoveringNumber
          (subspaceL21LinearClass k 1 V 1) (1 / 2) 1 1 : ℝ≥0∞).toReal ∧
      (k : ℝ) * Real.log 2 ≤
        Real.log (worstCaseEmpSupL1CoveringNumber
          (rankL21LinearClass k 1 k 1) (1 / 2) 1 1 : ℝ≥0∞).toReal := by
  dsimp only
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := ⊤
  let x : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 1
  have hfinrank : Module.finrank ℝ V = k := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  have hx_l1 : ∀ i : Fin 1, vecL1Norm (x i) ≤ 1 := by
    intro i
    fin_cases i
    rw [vecL1Norm_def]
    simp [x]
  have hW_col : ∀ y : EuclideanSpace ℝ (Fin k),
      colL2L1Norm (Matrix.of (fun (i : Fin k) (_ : Fin 1) ↦ y.ofLp i)) = ‖y‖ := by
    intro y
    rw [colL2L1Norm_def, Matrix.colL2L1Norm_eq_sum_norm_toLp]
    simp
  have hW_eval : ∀ y : EuclideanSpace ℝ (Fin k),
      linearMapOfMatrix (Matrix.of (fun (i : Fin k) (_ : Fin 1) ↦ y.ofLp i)) (x 0) = y := by
    intro y
    ext i
    simp [linearMapOfMatrix_apply, x, Matrix.mulVec, dotProduct]
  have hsub_surj : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
      ∃ f ∈ subspaceL21LinearClass k 1 V 1, f (x 0) = y := by
    intro y hy
    let W : Matrix (Fin k) (Fin 1) ℝ := Matrix.of (fun i _ ↦ y.ofLp i)
    have hy_norm : ‖y‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hy
    refine ⟨linearMapOfMatrix W, ?_, hW_eval y⟩
    rw [subspaceL21LinearClass_def]
    refine ⟨W, ?_, rfl⟩
    rw [subspaceL21MatrixClass_def]
    exact ⟨fun _ ↦ Submodule.mem_top, (hW_col y).trans_le hy_norm⟩
  have hrank_surj : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
      ∃ f ∈ rankL21LinearClass k 1 k 1, f (x 0) = y := by
    intro y hy
    let W : Matrix (Fin k) (Fin 1) ℝ := Matrix.of (fun i _ ↦ y.ofLp i)
    have hy_norm : ‖y‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hy
    refine ⟨linearMapOfMatrix W, ?_, hW_eval y⟩
    rw [rankL21LinearClass_def]
    refine ⟨W, ?_, rfl⟩
    rw [rankL21MatrixClass_def]
    exact ⟨Matrix.rank_le_height W, (hW_col y).trans_le hy_norm⟩
  have hsub_bdd_all : ∀ (x' : Fin 1 → (Fin 1 → ℝ)), (∀ i : Fin 1, vecL1Norm (x' i) ≤ 1) →
      ∀ f ∈ subspaceL21LinearClass k 1 V 1, ‖f (x' 0)‖ ≤ 1 := by
    intro x' hx' f hf
    rw [subspaceL21LinearClass_def] at hf
    obtain ⟨W, hW, rfl⟩ := hf
    rw [subspaceL21MatrixClass_def] at hW
    calc ‖linearMapOfMatrix W (x' 0)‖
        = vecL2Norm (W *ᵥ x' 0) := by rw [linearMapOfMatrix_def, vecL2Norm_def]
      _ ≤ colL2L1Norm W * vecL1Norm (x' 0) :=
          vecL2Norm_mulVec_le_colL2L1Norm_mul_vecL1Norm W (x' 0)
      _ ≤ 1 * 1 := mul_le_mul hW.2 (hx' 0) (vecL1Norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hrank_bdd_all : ∀ (x' : Fin 1 → (Fin 1 → ℝ)), (∀ i : Fin 1, vecL1Norm (x' i) ≤ 1) →
      ∀ f ∈ rankL21LinearClass k 1 k 1, ‖f (x' 0)‖ ≤ 1 := by
    intro x' hx' f hf
    rw [rankL21LinearClass_def] at hf
    obtain ⟨W, hW, rfl⟩ := hf
    rw [rankL21MatrixClass_def] at hW
    calc ‖linearMapOfMatrix W (x' 0)‖
        = vecL2Norm (W *ᵥ x' 0) := by rw [linearMapOfMatrix_def, vecL2Norm_def]
      _ ≤ colL2L1Norm W * vecL1Norm (x' 0) :=
          vecL2Norm_mulVec_le_colL2L1Norm_mul_vecL1Norm W (x' 0)
      _ ≤ 1 * 1 := mul_le_mul hW.2 (hx' 0) (vecL1Norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨hsub_ge, hsub_lt⟩ := empSupCoveringNumber_half_ge_and_lt_top hk
    (subspaceL21LinearClass k 1 V 1) x hsub_surj (hsub_bdd_all x hx_l1)
  obtain ⟨hrank_ge, hrank_lt⟩ := empSupCoveringNumber_half_ge_and_lt_top hk
    (rankL21LinearClass k 1 k 1) x hrank_surj (hrank_bdd_all x hx_l1)
  obtain ⟨hsub_wc_ge, hsub_wc_lt⟩ := worstCaseEmpSupL1CoveringNumber_half_ge_and_lt_top
    (subspaceL21LinearClass k 1 V 1) x hx_l1 hsub_ge hsub_bdd_all
  obtain ⟨hrank_wc_ge, hrank_wc_lt⟩ := worstCaseEmpSupL1CoveringNumber_half_ge_and_lt_top
    (rankL21LinearClass k 1 k 1) x hx_l1 hrank_ge hrank_bdd_all
  exact ⟨hfinrank, hx_l1,
    log_toReal_ge_mul_log_two hsub_ge hsub_lt,
    log_toReal_ge_mul_log_two hrank_ge hrank_lt,
    log_toReal_ge_mul_log_two hsub_wc_ge hsub_wc_lt,
    log_toReal_ge_mul_log_two hrank_wc_ge hrank_wc_lt⟩

private lemma erratum2_exists_k_lt_mul_log2 {C : ℝ} (hC : 0 < C) :
    ∃ k : ℕ, 2 ≤ k ∧
      C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((k : ℝ) * 1) <
        (k : ℝ) * Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let m : ℕ := Nat.ceil (8 * C / Real.log 2) + 2
  let k : ℕ := m ^ 2
  have hm2 : 2 ≤ m := by omega
  have hk2 : 2 ≤ k := by
    have : 4 ≤ k := by
      dsimp [k]
      nlinarith
    omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlogm_lt : Real.log (m : ℝ) < (m : ℝ) := by
    have hexp : (m : ℝ) < Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
    exact (Real.log_lt_iff_lt_exp hm_pos).mpr hexp
  have hceil_lt : 8 * C / Real.log 2 < (m : ℝ) := by
    have h1 : 8 * C / Real.log 2 ≤ (Nat.ceil (8 * C / Real.log 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 * C / Real.log 2) : ℝ) < (m : ℝ) := by
      dsimp [m]
      push_cast
      linarith
    exact h1.trans_lt h2
  have h8C : 8 * C < (m : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hceil_lt
  refine ⟨k, hk2, ?_⟩
  have hlhs : C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((k : ℝ) * 1) =
      8 * C * Real.log (m : ℝ) := by
    have hk_cast : (k : ℝ) * 1 = (m : ℝ) ^ 2 := by
      dsimp [k]
      push_cast
      ring
    rw [hk_cast, Real.log_pow]
    ring
  rw [hlhs]
  calc 8 * C * Real.log (m : ℝ)
      < 8 * C * (m : ℝ) := mul_lt_mul_of_pos_left hlogm_lt (by positivity)
    _ < ((m : ℝ) * Real.log 2) * (m : ℝ) := mul_lt_mul_of_pos_right h8C hm_pos
    _ = (k : ℝ) * Real.log 2 := by
        dsimp [k]
        push_cast
        ring

/-- Counterexample refuting the $\log(r_w d)$ and $\log(k d)$ metric-entropy upper bounds for
$(2,1)$-norm linear classes: at $k = r_w = 1, d = 1$, the claimed bound vanishes for every
$C \in \mathbb{R}$ while the actual log-covering number is at least $\log 2 > 0$; and for every
$C > 0$, choosing $k \ge 2$ sufficiently large makes the actual log-covering number strictly
exceed $C \frac{B_w^2 B_x^2}{\varepsilon^2} \log(k d)$. -/
theorem erratum2_l21_covering_counterexample :
    let x1 : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 1
    (∀ C : ℝ,
      C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((1 : ℝ) * 1) <
        Real.log (empSupCoveringNumber
          (subspaceL21LinearClass 1 1 ⊤ 1) (1 / 2) x1 : ℝ≥0∞).toReal) ∧
    (∀ C : ℝ, 0 < C → ∃ k : ℕ, 2 ≤ k ∧
      let xk : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 1
      C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((k : ℝ) * 1) <
        Real.log (empSupCoveringNumber
          (subspaceL21LinearClass k 1 ⊤ 1) (1 / 2) xk : ℝ≥0∞).toReal) := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun C ↦ ?_, fun C hC ↦ ?_⟩
  · have hge := (erratum2_l21_covering_ge (k := 1) le_rfl).2.2.1
    rw [mul_one, Real.log_one, mul_zero]
    rw [Nat.cast_one, one_mul] at hge
    exact hlog2.trans_le hge
  · obtain ⟨k, hk2, hk_lt⟩ := erratum2_exists_k_lt_mul_log2 hC
    exact ⟨k, hk2, hk_lt.trans_le (erratum2_l21_covering_ge (k := k) (by omega)).2.2.1⟩

/-- Counterexample refuting both the $\log(r_w d)$ bound in Theorem `thm:main1`
(`IT2026_Transformerv6.tex`, lines 579–588) and the combined minimum bound in Lemma `lem:aux2`
(`IT2026_Transformerv6.tex`, Eq. 8 `\label{askme}`, line 604) on
`worstCaseEmpSupL1CoveringNumber (subspaceL21LinearClass k 1 ⊤ 1) (1 / 2) 1 1`: at
$k = r_w = 1, d = 1, B_w = B_x = 1, N = 1, \varepsilon = 1/2$, the $\log(r_w d)$ term vanishes
for every $C \in \mathbb{R}$ while the actual log-covering number is at least $\log 2 > 0$; and
for every $C > 0$, choosing $k = (\lceil 8 C / \log 2 \rceil + 2)^2 \ge 2$ ($r_w = k$) makes the
actual log-covering number strictly exceed both the $\log(r_w d)$ bound and the `lem:aux2`
minimum. -/
theorem erratum2_subspace_worstCase_l21_covering_counterexample :
    (∀ C : ℝ,
      C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((1 : ℝ) * 1) <
        Real.log (worstCaseEmpSupL1CoveringNumber
          (subspaceL21LinearClass 1 1 ⊤ 1) (1 / 2) 1 1 : ℝ≥0∞).toReal ∧
      min ((((1 : ℝ) * 1 : ℝ) / 2) * Real.log (16 * 1 ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2))
        (C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((1 : ℝ) * 1)) <
        Real.log (worstCaseEmpSupL1CoveringNumber
          (subspaceL21LinearClass 1 1 ⊤ 1) (1 / 2) 1 1 : ℝ≥0∞).toReal) ∧
    (∀ C : ℝ, 0 < C → ∃ k : ℕ, 2 ≤ k ∧
      Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) = k ∧
      C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((k : ℝ) * 1) <
        Real.log (worstCaseEmpSupL1CoveringNumber
          (subspaceL21LinearClass k 1 ⊤ 1) (1 / 2) 1 1 : ℝ≥0∞).toReal ∧
      min ((((k : ℝ) * 1 : ℝ) / 2) * Real.log (16 * 1 ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2))
        (C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((k : ℝ) * 1)) <
        Real.log (worstCaseEmpSupL1CoveringNumber
          (subspaceL21LinearClass k 1 ⊤ 1) (1 / 2) 1 1 : ℝ≥0∞).toReal) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun C ↦ ?_, fun C hC ↦ ?_⟩
  · have hge := (erratum2_l21_covering_ge (k := 1) le_rfl).2.2.2.2.1
    rw [Nat.cast_one, one_mul] at hge
    have hlt : C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((1 : ℝ) * 1) <
        Real.log (worstCaseEmpSupL1CoveringNumber
          (subspaceL21LinearClass 1 1 ⊤ 1) (1 / 2) 1 1 : ℝ≥0∞).toReal := by
      rw [mul_one, Real.log_one, mul_zero]
      exact hlog2.trans_le hge
    exact ⟨hlt, (min_le_right _ _).trans_lt hlt⟩
  · obtain ⟨k, hk2, hk_lt⟩ := erratum2_exists_k_lt_mul_log2 hC
    have hcov := erratum2_l21_covering_ge (k := k) (by omega)
    have hlt : C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((k : ℝ) * 1) <
        Real.log (worstCaseEmpSupL1CoveringNumber
          (subspaceL21LinearClass k 1 ⊤ 1) (1 / 2) 1 1 : ℝ≥0∞).toReal :=
      hk_lt.trans_le hcov.2.2.2.2.1
    exact ⟨k, hk2, hcov.1, hlt, (min_le_right _ _).trans_lt hlt⟩

private lemma erratum2_rank_square_l21_covering_ge {k r_w : ℕ} (hk : 1 ≤ k) (hrw : 1 ≤ r_w) :
    (k : ℝ) * Real.log 2 ≤
      Real.log (worstCaseEmpSupL1CoveringNumber
        (rankL21LinearClass k k r_w 1) (1 / 2) 1 1 : ℝ≥0∞).toReal := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  let j₀ : Fin k := ⟨0, hk0⟩
  let x : Fin 1 → (Fin k → ℝ) := fun _ j ↦ if j = j₀ then 1 else 0
  have hx_l1 : ∀ i : Fin 1, vecL1Norm (x i) ≤ 1 := by
    intro i
    fin_cases i
    rw [vecL1Norm_def]
    have hpt : ∀ j : Fin k, |x 0 j| = if j = j₀ then (1 : ℝ) else 0 := fun j ↦ by
      by_cases hj : j = j₀ <;> simp [x, hj]
    simp [hpt]
  have hsurj : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
      ∃ f ∈ rankL21LinearClass k k r_w 1, f (x 0) = y := by
    intro y hy
    let W : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun i j ↦ if j = j₀ then y.ofLp i else 0)
    have hW_rank : W.rank ≤ r_w := by
      rw [← Matrix.rank_transpose]
      refine Wᵀ.rank_le_card_nonzeroRowFinset.trans
        ((Finset.card_le_card (t := ({j₀} : Finset (Fin k))) fun r hr ↦ ?_).trans
          (by simpa using hrw))
      rw [Matrix.mem_nonzeroRowFinset_iff] at hr
      rcases hr with ⟨j, hj⟩
      rw [Matrix.transpose_apply] at hj
      dsimp only [W] at hj
      rw [Matrix.of_apply] at hj
      by_cases hr0 : r = j₀
      · exact Finset.mem_singleton.mpr hr0
      · simp [hr0] at hj
    have hW_col : colL2L1Norm W ≤ 1 := by
      rw [colL2L1Norm_def, Matrix.colL2L1Norm_eq_sum_norm_toLp]
      have hterm : ∀ j : Fin k,
          ‖WithLp.toLp 2 (fun i : Fin k ↦ W i j)‖ = if j = j₀ then ‖y‖ else 0 := fun j ↦ by
        by_cases hj : j = j₀
        · subst hj
          have heq : WithLp.toLp 2 (fun i : Fin k ↦ W i j₀) = y := by
            ext i
            simp [W]
          simp [heq]
        · have heq : WithLp.toLp 2 (fun i : Fin k ↦ W i j) = 0 := by
            ext i
            simp [W, hj]
          simp [heq, hj]
      have hsum_eq : (∑ j : Fin k, ‖WithLp.toLp 2 (fun i : Fin k ↦ W i j)‖) = ‖y‖ := by
        simp [hterm]
      rw [hsum_eq]
      rwa [Metric.mem_closedBall, dist_zero_right] at hy
    have hW_eval : linearMapOfMatrix W (x 0) = y := by
      ext i
      simp only [linearMapOfMatrix_apply, Matrix.mulVec, dotProduct, W, x, Matrix.of_apply]
      have hpt : ∀ j : Fin k,
          (if j = j₀ then y.ofLp i else 0) * (if j = j₀ then (1 : ℝ) else 0) =
            if j = j₀ then y.ofLp i else 0 := fun j ↦ by
        by_cases hj : j = j₀ <;> simp [hj]
      simp [hpt]
    refine ⟨linearMapOfMatrix W, ?_, hW_eval⟩
    rw [rankL21LinearClass_def]
    refine ⟨W, ?_, rfl⟩
    rw [rankL21MatrixClass_def]
    exact ⟨hW_rank, hW_col⟩
  have hbdd_all : ∀ (x' : Fin 1 → (Fin k → ℝ)), (∀ i : Fin 1, vecL1Norm (x' i) ≤ 1) →
      ∀ f ∈ rankL21LinearClass k k r_w 1, ‖f (x' 0)‖ ≤ 1 := by
    intro x' hx' f hf
    rw [rankL21LinearClass_def] at hf
    obtain ⟨W, hW, rfl⟩ := hf
    rw [rankL21MatrixClass_def] at hW
    calc ‖linearMapOfMatrix W (x' 0)‖
        = vecL2Norm (W *ᵥ x' 0) := by rw [linearMapOfMatrix_def, vecL2Norm_def]
      _ ≤ colL2L1Norm W * vecL1Norm (x' 0) :=
          vecL2Norm_mulVec_le_colL2L1Norm_mul_vecL1Norm W (x' 0)
      _ ≤ 1 * 1 := mul_le_mul hW.2 (hx' 0) (vecL1Norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨hge, _⟩ := empSupCoveringNumber_half_ge_and_lt_top hk
    (rankL21LinearClass k k r_w 1) x hsurj (hbdd_all x hx_l1)
  obtain ⟨hwc_ge, hwc_lt⟩ := worstCaseEmpSupL1CoveringNumber_half_ge_and_lt_top
    (rankL21LinearClass k k r_w 1) x hx_l1 hge hbdd_all
  exact log_toReal_ge_mul_log_two hwc_ge hwc_lt

/-- Counterexample refuting the $\log(k d)$ metric-entropy upper bound in Lemma `lem:aux2b`
(`IT2026_Transformerv6.tex`, Eq. 29 `\label{askmeb}`, line 1171) on
`worstCaseEmpSupL1CoveringNumber` while satisfying every Section III-B standing hypothesis
($1 \le r_w \le \min(d, k)$, $0 < \varepsilon \le B_x B_w$):
- at $k = d = r_w = 1, B_w = B_x = 1, n = 1, \varepsilon = 1/2$, the claimed $\log(k d)$ bound
  vanishes for every $C \in \mathbb{R}$ while the actual log-covering number is at least
  $\log 2 > 0$;
- for every $C > 0$, choosing $d = k = (\lceil 16 C / \log 2 \rceil + 2)^2 \ge 4$ ($k d > 1$) and
  any $1 \le r_w \le k$ (including $r_w = 1$ and $r_w = k$) makes the actual log-covering number
  strictly exceed both $C \frac{B_w^2 B_x^2}{\varepsilon^2} \log(k d)$ and the `lem:aux2b`
  minimum for every $C_0 \in \mathbb{R}$. -/
theorem erratum2_rank_l21_covering_counterexample :
    (∀ C C₀ : ℝ,
      C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((1 : ℝ) * 1) <
        Real.log (worstCaseEmpSupL1CoveringNumber
          (rankL21LinearClass 1 1 1 1) (1 / 2) 1 1 : ℝ≥0∞).toReal ∧
      min (((1 * (1 + 1 - 1) : ℝ) / 2) * Real.log (C₀ ^ 2 * 1 ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2))
        (C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((1 : ℝ) * 1)) <
        Real.log (worstCaseEmpSupL1CoveringNumber
          (rankL21LinearClass 1 1 1 1) (1 / 2) 1 1 : ℝ≥0∞).toReal) ∧
    (∀ C : ℝ, 0 < C → ∃ k : ℕ, 2 ≤ k ∧ ∀ r_w : ℕ, 1 ≤ r_w → r_w ≤ k → ∀ C₀ : ℝ,
      C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((k : ℝ) * (k : ℝ)) <
        Real.log (worstCaseEmpSupL1CoveringNumber
          (rankL21LinearClass k k r_w 1) (1 / 2) 1 1 : ℝ≥0∞).toReal ∧
      min (((r_w * (k + k - r_w) : ℝ) / 2) *
          Real.log (C₀ ^ 2 * 1 ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2))
        (C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((k : ℝ) * (k : ℝ))) <
        Real.log (worstCaseEmpSupL1CoveringNumber
          (rankL21LinearClass k k r_w 1) (1 / 2) 1 1 : ℝ≥0∞).toReal) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun C C₀ ↦ ?_, fun C hC ↦ ?_⟩
  · have hge := erratum2_rank_square_l21_covering_ge (k := 1) (r_w := 1) le_rfl le_rfl
    rw [Nat.cast_one, one_mul] at hge
    have hlt : C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((1 : ℝ) * 1) <
        Real.log (worstCaseEmpSupL1CoveringNumber
          (rankL21LinearClass 1 1 1 1) (1 / 2) 1 1 : ℝ≥0∞).toReal := by
      rw [mul_one, Real.log_one, mul_zero]
      exact hlog2.trans_le hge
    exact ⟨hlt, (min_le_right _ _).trans_lt hlt⟩
  · obtain ⟨k, hk2, hk_lt⟩ := erratum2_exists_k_lt_mul_log2 (by positivity : 0 < 2 * C)
    refine ⟨k, hk2, fun r_w hrw _ C₀ ↦ ?_⟩
    have hlog_kk : Real.log ((k : ℝ) * (k : ℝ)) = 2 * Real.log ((k : ℝ) * 1) := by
      rw [mul_one, ← sq, Real.log_pow, Nat.cast_ofNat]
    have hlt_log :
        C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((k : ℝ) * (k : ℝ)) <
          (k : ℝ) * Real.log 2 := by
      calc C * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((k : ℝ) * (k : ℝ))
          = (2 * C) * ((1 : ℝ) ^ 2 * 1 ^ 2 / (1 / 2 : ℝ) ^ 2) * Real.log ((k : ℝ) * 1) := by
              rw [hlog_kk]; ring
        _ < (k : ℝ) * Real.log 2 := hk_lt
    have hge := erratum2_rank_square_l21_covering_ge (k := k) (r_w := r_w) (by omega) hrw
    have hlt := hlt_log.trans_le hge
    exact ⟨hlt, (min_le_right _ _).trans_lt hlt⟩

/-- Counterexample refuting the unrestricted $\varepsilon > 0$ hypothesis in Lemma `lem:aux2b`
(`IT2026_Transformerv6.tex`, line 1158): at $d = k = r_w = n = 1$ and $B_w = B_x = 1$, for
every constant $C > 0$ and every $M \in \mathbb{R}$, choosing $\varepsilon = \max(2 C, 2) > 0$
yields `worstCaseEmpSupL1CoveringNumber (rankL21LinearClass 1 1 1 1) ε 1 1 = 1` (hence
log-covering number $0$) while $\frac{1}{2} \log(C^2 / \varepsilon^2) < 0$. -/
theorem erratum2_lem_aux2b_unrestricted_counterexample (C : ℝ) (hC : 0 < C) (M : ℝ) :
    let ε : ℝ := max (2 * C) 2
    0 < ε ∧
      worstCaseEmpSupL1CoveringNumber (rankL21LinearClass 1 1 1 1) ε 1 1 = 1 ∧
      min (((1 * (1 + 1 - 1) : ℝ) / 2) * Real.log (C ^ 2 * 1 ^ 2 * 1 ^ 2 / ε ^ 2)) M <
        Real.log (worstCaseEmpSupL1CoveringNumber
          (rankL21LinearClass 1 1 1 1) ε 1 1 : ℝ≥0∞).toReal := by
  dsimp only
  let ε : ℝ := max (2 * C) 2
  have hε_ge2 : 2 ≤ ε := le_max_right _ _
  have hε_pos : 0 < ε := by linarith
  have hε_ge_2C : 2 * C ≤ ε := le_max_left _ _
  have h0f : (0 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) ∈ rankL21LinearClass 1 1 1 1 := by
    rw [rankL21LinearClass_def]
    refine ⟨0, ?_, by ext x r; simp [linearMapOfMatrix_apply]⟩
    rw [rankL21MatrixClass_def]
    exact ⟨by simp, by rw [colL2L1Norm_def, Matrix.colL2L1Norm_zero]; exact zero_le_one⟩
  have h1_le : (1 : ℕ∞) ≤ worstCaseEmpSupL1CoveringNumber (rankL21LinearClass 1 1 1 1) ε 1 1 := by
    rw [worstCaseEmpSupL1CoveringNumber_def]
    have hx0 : ∀ i : Fin 1, vecL1Norm ((0 : Fin 1 → (Fin 1 → ℝ)) i) ≤ 1 := fun _ ↦ by
      rw [Pi.zero_apply, vecL1Norm_def]; simp
    have hpos : 0 < empSupCoveringNumber (rankL21LinearClass 1 1 1 1) ε
        (0 : Fin 1 → (Fin 1 → ℝ)) := by
      rw [empSupCoveringNumber_def, ProbabilityTheory.empSupCoveringNumber_pos_iff]
      exact ⟨0, h0f⟩
    exact (Order.one_le_iff_pos.mpr hpos).trans (le_iSup₂
      (f := fun (x : Fin 1 → (Fin 1 → ℝ)) (_ : ∀ i, vecL1Norm (x i) ≤ 1) ↦
        empSupCoveringNumber (rankL21LinearClass 1 1 1 1) ε x) 0 hx0)
  have h_le1 : worstCaseEmpSupL1CoveringNumber (rankL21LinearClass 1 1 1 1) ε 1 1 ≤ 1 := by
    rw [worstCaseEmpSupL1CoveringNumber_def]
    refine iSup₂_le fun x hx ↦ ?_
    rw [empSupCoveringNumber_def]
    refine (ProbabilityTheory.empSupCoveringNumber_le_of_net
      ({0} : Finset (Fin 1 → EuclideanSpace ℝ (Fin 1))) ?_).trans_eq (by simp)
    intro f hf
    rw [rankL21LinearClass_def] at hf
    rcases hf with ⟨W, hW, rfl⟩
    rw [rankL21MatrixClass_def] at hW
    refine ⟨0, Finset.mem_singleton_self 0, fun i ↦ ?_⟩
    rw [Pi.zero_apply, sub_zero, linearMapOfMatrix_def]
    have hnorm : vecL2Norm (W *ᵥ x i) ≤ 1 := by
      calc vecL2Norm (W *ᵥ x i) ≤ colL2L1Norm W * vecL1Norm (x i) :=
            vecL2Norm_mulVec_le_colL2L1Norm_mul_vecL1Norm W (x i)
        _ ≤ 1 * 1 := mul_le_mul hW.2 (hx i) (vecL1Norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [vecL2Norm_def] at hnorm
    exact hnorm.trans (by linarith [le_max_left ε (0 : ℝ)])
  have hcov_eq : worstCaseEmpSupL1CoveringNumber (rankL21LinearClass 1 1 1 1) ε 1 1 = 1 :=
    le_antisymm h_le1 h1_le
  have hlog_eq : Real.log (worstCaseEmpSupL1CoveringNumber
      (rankL21LinearClass 1 1 1 1) ε 1 1 : ℝ≥0∞).toReal = 0 := by
    rw [hcov_eq, ENat.toENNReal_one, ENNReal.toReal_one, Real.log_one]
  have hratio_pos : 0 < C ^ 2 * 1 ^ 2 * 1 ^ 2 / ε ^ 2 := by positivity
  have hratio_lt : C ^ 2 * 1 ^ 2 * 1 ^ 2 / ε ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hε_pos)]
    nlinarith
  have hlog_neg : ((1 * (1 + 1 - 1) : ℝ) / 2) *
      Real.log (C ^ 2 * 1 ^ 2 * 1 ^ 2 / ε ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg hratio_pos hratio_lt)
  exact ⟨hε_pos, hcov_eq, by rw [hlog_eq]; exact (min_le_left _ _).trans_lt hlog_neg⟩

end Erratum2

/-! ### 3. Discrepancy 3: Stiefel Covering Exponent Vanishing on the Diagonal `m = r_w = 1` -/

section Erratum3

open scoped Matrix.Norms.L2Operator in
/-- Counterexample refuting the Stiefel covering bound $(C_0 / \eta)^{m r_w - r_w(r_w+1)/2}$ on
the diagonal $m = r_w = 1$: at $m = 1, r_w = 1, \eta = 1/2$, the exponent vanishes so the claimed
upper bound equals $1$ for every $C_0 \in \mathbb{R}$, whereas the $(1/2)$-covering number of
$\mathrm{St}(1, 1) = \{[-1], [+1]\}$ equals $2$. -/
theorem erratum3_stiefel_diagonal_counterexample :
    (1 : ℕ∞) < Metric.coveringNumber (1 / 2) {Q : Matrix (Fin 1) (Fin 1) ℝ | Qᵀ * Q = 1} ∧
      ∀ C₀ : ℝ,
        ((C₀ / (1 / 2 : ℝ)) ^ ((1 : ℤ) * 1 - 1 * (1 + 1) / 2) : ℝ) <
          (Metric.coveringNumber (1 / 2)
            {Q : Matrix (Fin 1) (Fin 1) ℝ | Qᵀ * Q = 1} : ℝ≥0∞).toReal := by
  rw [Matrix.stiefel_one_one_coveringNumber]
  refine ⟨by norm_num, fun C₀ ↦ ?_⟩
  have hexp : ((1 : ℤ) * 1 - 1 * (1 + 1) / 2 : ℤ) = 0 := by norm_num
  rw [hexp, zpow_zero]
  simp

end Erratum3

/-! ### 4. Discrepancy 4: Omitted `log(2d)` Term and `(1, ∞)` Matrix Norm Transposition -/

section Erratum4

/-- Counterexample refuting the single-head `[CLS]` Transformer Rademacher bound when the $\log(2d)$
term from the $2d$ sign-and-coordinate choices is omitted: for $d = 2, k = 1, T = 1, n = 1$,
$\mathcal{W}_{QK} = \{0\}$, unit norm bounds, $\sigma = \mathrm{id}$,
$x_{\mathrm{[CLS]}} = (1, 0)$, and $X_0 = \begin{pmatrix} 1 & 0 \end{pmatrix}$, the query-key class
$\mathcal{H}$ has zero log-covering number (so the covering assumption holds with
$a = 0, b = 1, q = 0, \varepsilon_0 = 1/2$), yet the empirical Rademacher complexity equals $1$
while the claimed bound evaluates to $0$. -/
theorem erratum4_missing_log2d_counterexample :
    let x_cls : Fin 2 → ℝ := ![1, 0]
    let X : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0]]
    let ℋ : Set ((Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
      {f | ∃ W ∈ ({0} : Set (Matrix (Fin 2) (Fin 2) ℝ)), f = linearMapOfMatrix Wᵀ}
    let a : ℝ := 0
    let b : ℝ := 1
    let q : ℝ := 0
    let ε₀ : ℝ := 1 / 2
    rowL1LInfNorm (X 0) ≤ 1 ∧
      ε₀ ≤ (1 : ℝ) / 2 ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        Real.log (empSupCoveringNumber ℋ (ε / (2 * 1 ^ 2))
          (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal = 0 ∧
        Real.log (worstCaseEmpSupCoveringNumber ℋ (ε / (2 * 1 ^ 2)) 1 1 : ℝ≥0∞).toReal = 0 ∧
        Real.log (empSupCoveringNumber ℋ (ε / (2 * 1 ^ 2))
          (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal ≤
          min (a * Real.log (b / ε ^ 2)) (q ^ 2 / ε ^ 2) ∧
        a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) ∧
      paperEmpiricalRademacher (singleHeadTransformerClass 1 2 1 id 1 1 1 {0} x_cls) X = 1 ∧
      (24 * 1 * 1 * 1 * 1 / Real.sqrt 1) *
        (ε₀ * (Real.sqrt (a * Real.log (b / 1 ^ 2)) +
          Real.sqrt (a * Real.log 4) *
            ((Nat.ceil (Real.log (1 / ε₀) / Real.log 2) : ℝ) + 1)) +
          q * Real.log (1 / ε₀)) <
        paperEmpiricalRademacher (singleHeadTransformerClass 1 2 1 id 1 1 1 {0} x_cls) X := by
  classical
  dsimp only
  let x_cls : Fin 2 → ℝ := ![1, 0]
  let X : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0]]
  let ℋ : Set ((Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    {f | ∃ W ∈ ({0} : Set (Matrix (Fin 2) (Fin 2) ℝ)), f = linearMapOfMatrix Wᵀ}
  have hX_norm : rowL1LInfNorm (X 0) ≤ 1 := by
    refine (rowL1LInfNorm_le_iff (X 0) zero_le_one).mpr fun t ↦ ?_
    fin_cases t
    simp [X, Fin.sum_univ_two]
  have hℋ_eq : ∀ f ∈ ℋ, f = linearMapOfMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rintro f ⟨W, hW, rfl⟩
    rw [Set.mem_singleton_iff.mp hW, Matrix.transpose_zero]
  have hℋ_ne : ℋ.Nonempty :=
    ⟨linearMapOfMatrix 0, ⟨0, Set.mem_singleton 0, by simp⟩⟩
  have hcov_one : ∀ (δ : ℝ) (z : Fin 1 → (Fin 2 → ℝ)),
      0 < δ → empSupCoveringNumber ℋ δ z = 1 := by
    intro δ z hδ
    refine le_antisymm ?_ ?_
    · have hnet : ∀ f ∈ ℋ, ∃ c ∈ ({0} : Finset (Fin 1 → EuclideanSpace ℝ (Fin 2))),
          ∀ i : Fin 1, ‖f (z i) - c i‖ ≤ max δ 0 := by
        intro f hf
        refine ⟨0, Finset.mem_singleton_self 0, fun i ↦ ?_⟩
        rw [hℋ_eq f hf]
        have hf0 : linearMapOfMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) (z i) = 0 := by
          ext j
          simp [linearMapOfMatrix_apply]
        rw [hf0]
        simp [hδ.le]
      rw [empSupCoveringNumber_def]
      exact (ProbabilityTheory.empSupCoveringNumber_le_of_net
        ({0} : Finset (Fin 1 → EuclideanSpace ℝ (Fin 2))) hnet).trans_eq (by simp)
    · rw [empSupCoveringNumber_def]
      have hpos : 0 < ProbabilityTheory.empSupCoveringNumber ℋ δ z :=
        (ProbabilityTheory.empSupCoveringNumber_pos_iff ℋ δ z).mpr hℋ_ne
      exact Order.one_le_iff_ne_zero.mpr hpos.ne'
  have hcov_hyp : ∀ ε : ℝ, 0 < ε → ε ≤ (1 / 2 : ℝ) →
      Real.log (empSupCoveringNumber ℋ (ε / (2 * 1 ^ 2))
        (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal = 0 ∧
      Real.log (worstCaseEmpSupCoveringNumber ℋ (ε / (2 * 1 ^ 2)) 1 1 : ℝ≥0∞).toReal = 0 ∧
      Real.log (empSupCoveringNumber ℋ (ε / (2 * 1 ^ 2))
        (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal ≤
        min ((0 : ℝ) * Real.log (1 / ε ^ 2)) ((0 : ℝ) ^ 2 / ε ^ 2) ∧
      (0 : ℝ) * Real.log (1 / ε ^ 2) ≤ (0 : ℝ) ^ 2 / ε ^ 2 := by
    intro ε hε _
    have hδ : 0 < ε / (2 * 1 ^ 2) := by positivity
    have h1 : empSupCoveringNumber ℋ (ε / (2 * 1 ^ 2)) (fun _ : Fin 1 ↦ x_cls) = 1 :=
      hcov_one _ (fun _ ↦ x_cls) hδ
    have hwc : worstCaseEmpSupCoveringNumber ℋ (ε / (2 * 1 ^ 2)) 1 1 = 1 := by
      rw [worstCaseEmpSupCoveringNumber_def]
      refine le_antisymm ?_ ?_
      · exact iSup₂_le fun z _ ↦ (hcov_one _ z hδ).le
      · exact le_iSup₂_of_le (fun _ ↦ 0) (fun i ↦ by simp [vecL2Norm_def]) (hcov_one _ _ hδ).ge
    have hlog1 :
        Real.log (empSupCoveringNumber ℋ (ε / (2 * 1 ^ 2))
          (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal = 0 := by
      rw [h1]
      simp
    have hlogwc :
        Real.log (worstCaseEmpSupCoveringNumber ℋ (ε / (2 * 1 ^ 2)) 1 1 : ℝ≥0∞).toReal = 0 := by
      rw [hwc]
      simp
    refine ⟨hlog1, hlogwc, ?_, ?_⟩
    · rw [hlog1]
      simp
    · simp
  let ℱ : Set (Matrix (Fin 1) (Fin 2) ℝ → ℝ) :=
    singleHeadTransformerClass 1 2 1 id 1 1 1 {0} x_cls
  let W_c₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let W_v₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  have hWc₀_norm : rowL1LInfNorm W_c₀ᵀ ≤ 1 := by
    refine (rowL1LInfNorm_le_iff W_c₀ᵀ zero_le_one).mpr fun j ↦ ?_
    fin_cases j <;> simp [W_c₀]
  have hWv₀_norm : rowL1LInfNorm W_v₀ᵀ ≤ 1 := by
    refine (rowL1LInfNorm_le_iff W_v₀ᵀ zero_le_one).mpr fun r ↦ ?_
    fin_cases r
    simp [W_v₀, Fin.sum_univ_two]
  have hcls_rep : clsRepresentation id W_c₀ W_v₀ 0 x_cls (X 0) = ![1, 0] := by
    rw [clsRepresentation_def]
    have hsoft : Finset.univ.softmax
        (X 0 *ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x_cls)) 0 = 1 := by
      have hsum := Finset.sum_softmax (Finset.univ_nonempty (α := Fin 1))
        (X 0 *ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x_cls))
      rwa [Fin.sum_univ_one] at hsum
    ext j
    fin_cases j <;>
      simp [W_c₀, W_v₀, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hw_pos : ∀ s : ℝ, |s| ≤ 1 →
      clsScalarOutput id ![s, 0] W_c₀ W_v₀ 0 x_cls (X 0) = s ∧
        clsScalarOutput id ![s, 0] W_c₀ W_v₀ 0 x_cls ∈ ℱ := by
    intro s hs
    have hval : clsScalarOutput id ![s, 0] W_c₀ W_v₀ 0 x_cls (X 0) = s := by
      rw [clsScalarOutput_def, hcls_rep, dotProduct, Fin.sum_univ_two]
      simp
    have hmem : clsScalarOutput id ![s, 0] W_c₀ W_v₀ 0 x_cls ∈ ℱ := by
      dsimp only [ℱ]
      rw [singleHeadTransformerClass_def]
      refine ⟨![s, 0], W_c₀, W_v₀, 0, ?_, hWc₀_norm, hWv₀_norm, Set.mem_singleton 0, rfl⟩
      rw [vecL1Norm_def, Fin.sum_univ_two]
      simpa using hs
    exact ⟨hval, hmem⟩
  have hℱ_bdd : ∀ f ∈ ℱ, |f (X 0)| ≤ 1 := by
    intro f hf
    dsimp only [ℱ] at hf
    rw [singleHeadTransformerClass_def] at hf
    obtain ⟨w, W_c, W_v, W_qk, hw, hWc, hWv, _, rfl⟩ := hf
    rw [clsScalarOutput_def, clsRepresentation_def]
    let p : Fin 1 → ℝ := Finset.univ.softmax (X 0 *ᵥ (W_qkᵀ *ᵥ x_cls))
    have hp0 : p 0 = 1 := by
      have hsum := Finset.sum_softmax (Finset.univ_nonempty (α := Fin 1))
        (X 0 *ᵥ (W_qkᵀ *ᵥ x_cls))
      rwa [Fin.sum_univ_one] at hsum
    let u : Fin 2 → ℝ := (X 0)ᵀ *ᵥ p
    have hu : ∀ j : Fin 2, |u j| ≤ 1 := by
      intro j
      fin_cases j <;> simp [u, X, Matrix.mulVec, dotProduct, hp0]
    let v : Fin 1 → ℝ := fun r ↦ id ((W_vᵀ *ᵥ u) r)
    have hv : ∀ r : Fin 1, |v r| ≤ 1 := by
      intro r
      dsimp only [v, id_eq]
      calc |(W_vᵀ *ᵥ u) r|
          = |∑ j : Fin 2, W_vᵀ r j * u j| := rfl
        _ ≤ ∑ j : Fin 2, |W_vᵀ r j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin 2, |W_vᵀ r j| * |u j| := by simp [abs_mul]
        _ ≤ ∑ j : Fin 2, |W_vᵀ r j| * 1 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
        _ = ∑ j : Fin 2, |W_vᵀ r j| := by simp
        _ ≤ rowL1LInfNorm W_vᵀ := row_sum_abs_le_rowL1LInfNorm W_vᵀ r
        _ ≤ 1 := hWv
    let y : Fin 2 → ℝ := W_cᵀ *ᵥ v
    have hy : ∀ j : Fin 2, |y j| ≤ 1 := by
      intro j
      calc |(W_cᵀ *ᵥ v) j|
          = |∑ r : Fin 1, W_cᵀ j r * v r| := rfl
        _ ≤ ∑ r : Fin 1, |W_cᵀ j r * v r| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin 1, |W_cᵀ j r| * |v r| := by simp [abs_mul]
        _ ≤ ∑ r : Fin 1, |W_cᵀ j r| * 1 :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hv r) (abs_nonneg _)
        _ = ∑ r : Fin 1, |W_cᵀ j r| := by simp
        _ ≤ rowL1LInfNorm W_cᵀ := row_sum_abs_le_rowL1LInfNorm W_cᵀ j
        _ ≤ 1 := hWc
    calc |dotProduct w y|
        = |∑ j : Fin 2, w j * y j| := rfl
      _ ≤ ∑ j : Fin 2, |w j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 2, |w j| * |y j| := by simp [abs_mul]
      _ ≤ ∑ j : Fin 2, |w j| * 1 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
      _ = vecL1Norm w := by simp [vecL1Norm_def]
      _ ≤ 1 := hw
  have hrad : paperEmpiricalRademacher ℱ X = 1 := by
    rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_def]
    have hexp : (let _ := Classical.decEq (Fin 1); 𝔼 _ε : Fin 1 → ℤˣ, (1 : ℝ)) = 1 :=
      Finset.expect_const
        (@Finset.univ_nonempty (Fin 1 → ℤˣ)
          (@Pi.instFintype (Fin 1) (fun _ ↦ ℤˣ) (Classical.decEq (Fin 1)) _ _) _) (1 : ℝ)
    refine (Finset.expect_congr rfl fun ε _ ↦ ?_).trans hexp
    simp_rw [Fintype.card_fin, Fin.sum_univ_one]
    have hub : ∀ z ∈ (fun f : Matrix (Fin 1) (Fin 2) ℝ → ℝ ↦
        ((1 : ℕ) : ℝ)⁻¹ * (((ε 0 : ℤ) : ℝ) * f (X 0))) '' ℱ, z ≤ 1 := by
      rintro _ ⟨f, hf, rfl⟩
      rcases Int.units_eq_one_or (ε 0) with hε | hε
      · simp only [Nat.cast_one, inv_one, one_mul, hε, Units.val_one, Int.cast_one]
        exact (le_abs_self _).trans (hℱ_bdd f hf)
      · simp only [Nat.cast_one, inv_one, one_mul, hε, Units.val_neg, Units.val_one,
          Int.cast_neg, Int.cast_one, neg_mul]
        exact (neg_le_abs _).trans (hℱ_bdd f hf)
    obtain ⟨hval1, hmem1⟩ := hw_pos 1 (by norm_num)
    obtain ⟨hvalm1, hmemm1⟩ := hw_pos (-1) (by norm_num)
    have hne_img : ((fun f : Matrix (Fin 1) (Fin 2) ℝ → ℝ ↦
        ((1 : ℕ) : ℝ)⁻¹ * (((ε 0 : ℤ) : ℝ) * f (X 0))) '' ℱ).Nonempty :=
      ⟨_, ⟨_, hmem1, rfl⟩⟩
    refine le_antisymm (csSup_le hne_img hub) ?_
    rcases Int.units_eq_one_or (ε 0) with hε | hε
    · refine le_csSup ⟨1, hub⟩ ⟨_, hmem1, ?_⟩
      simp [hε, hval1]
    · refine le_csSup ⟨1, hub⟩ ⟨_, hmemm1, ?_⟩
      simp [hε, hvalm1]
  refine ⟨hX_norm, le_rfl, hcov_hyp, hrad, ?_⟩
  rw [hrad]
  simp

/-- Counterexample showing the index-transposition discrepancy between the column-sum maximum
formula $\max_j \sum_i |A_{ij}|$ and the row-wise $(1, \infty)$ norm `rowL1LInfNorm`: for
$A = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ and $z = (1, 1)^\top$, the column-sum
maximum equals $1$, whereas `rowL1LInfNorm A = 2` and
$\|A z\|_\infty = 2 > 1 \cdot \|z\|_\infty$. -/
theorem erratum4_eq2_norm_transposition :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    let z : Fin 2 → ℝ := ![1, 1]
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ ∑ i : Fin 2, |A i j|) = 1 ∧
      rowL1LInfNorm A = 2 ∧
      ‖WithLp.toLp ∞ (A *ᵥ z)‖ = 2 ∧
      1 * ‖WithLp.toLp ∞ z‖ < ‖WithLp.toLp ∞ (A *ᵥ z)‖ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
  let z : Fin 2 → ℝ := ![1, 1]
  have hcol : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ ∑ i : Fin 2, |A i j|) = 1 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j <;> simp [A, Fin.sum_univ_two]
    · have h0 := Finset.le_sup' (f := fun j : Fin 2 ↦ ∑ i : Fin 2, |A i j|)
        (Finset.mem_univ (0 : Fin 2))
      have h0_eq : (∑ i : Fin 2, |A i 0|) = 1 := by
        simp [A, Fin.sum_univ_two]
      exact h0_eq.symm.trans_le h0
  have hrow : rowL1LInfNorm A = 2 := by
    refine le_antisymm ?_ ?_
    · refine (rowL1LInfNorm_le_iff A (by norm_num)).mpr fun i ↦ ?_
      fin_cases i
      · simp [A, Fin.sum_univ_two]
        norm_num
      · simp [A, Fin.sum_univ_two]
    · have h0 := row_sum_abs_le_rowL1LInfNorm A 0
      have h0_eq : (∑ j : Fin 2, |A 0 j|) = 2 := by
        simp only [A, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_one]
        norm_num
      exact h0_eq.symm.trans_le h0
  have hz : ‖WithLp.toLp ∞ z‖ = 1 := by
    rw [PiLp.norm_toLp]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp [z]
    · have h0 := norm_le_pi_norm z 0
      have h0_eq : ‖z 0‖ = 1 := by simp [z]
      exact h0_eq.symm.trans_le h0
  have hAz : ‖WithLp.toLp ∞ (A *ᵥ z)‖ = 2 := by
    rw [PiLp.norm_toLp]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      fin_cases i
      · simp [A, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
      · simp [A, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have h0 := norm_le_pi_norm (A *ᵥ z) 0
      have h0_eq : ‖(A *ᵥ z) 0‖ = 2 := by
        simp only [A, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
          Real.norm_eq_abs]
        norm_num
      exact h0_eq.symm.trans_le h0
  refine ⟨hcol, hrow, hAz, ?_⟩
  rw [hAz, hz]
  norm_num

private lemma erratum4_singleHead_eval_mem_and_bdd {BWc BWv : ℝ}
    (hBWc : 0 ≤ BWc) (hBWv : 0 ≤ BWv) (hprod : BWc * BWv = 1) :
    let x_cls : Fin 2 → ℝ := ![1, 0]
    let X₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let ℱ : Set (Matrix (Fin 1) (Fin 2) ℝ → ℝ) :=
      singleHeadTransformerClass 1 2 1 id 1 BWc BWv {0} x_cls
    (∀ f ∈ ℱ, |f X₀| ≤ 1) ∧
      (∀ s : ℝ, |s| ≤ 1 → ∃ f ∈ ℱ, f X₀ = s) := by
  dsimp only
  let x_cls : Fin 2 → ℝ := ![1, 0]
  let X₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let ℱ : Set (Matrix (Fin 1) (Fin 2) ℝ → ℝ) :=
    singleHeadTransformerClass 1 2 1 id 1 BWc BWv {0} x_cls
  let W_c₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![BWc, 0]]
  let W_v₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![BWv], ![0]]
  have hWc₀_norm : rowL1LInfNorm W_c₀ᵀ ≤ BWc := by
    refine (rowL1LInfNorm_le_iff W_c₀ᵀ hBWc).mpr fun j ↦ ?_
    fin_cases j <;> simp [W_c₀, abs_of_nonneg hBWc, hBWc]
  have hWv₀_norm : rowL1LInfNorm W_v₀ᵀ ≤ BWv := by
    refine (rowL1LInfNorm_le_iff W_v₀ᵀ hBWv).mpr fun r ↦ ?_
    fin_cases r
    simp [W_v₀, Fin.sum_univ_two, abs_of_nonneg hBWv]
  have hcls_rep : clsRepresentation id W_c₀ W_v₀ 0 x_cls X₀ = ![1, 0] := by
    rw [clsRepresentation_def]
    ext j
    fin_cases j <;>
      simp [W_c₀, W_v₀, X₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hprod]
  have hℱ_bdd : ∀ f ∈ ℱ, |f X₀| ≤ 1 := by
    intro f hf
    dsimp only [ℱ] at hf
    rw [singleHeadTransformerClass_def] at hf
    obtain ⟨w, W_c, W_v, W_qk, hw, hWc, hWv, _, rfl⟩ := hf
    rw [clsScalarOutput_def, clsRepresentation_def]
    let p : Fin 1 → ℝ := Finset.univ.softmax (X₀ *ᵥ (W_qkᵀ *ᵥ x_cls))
    have hp0 : p 0 = 1 := by
      have hsum := Finset.sum_softmax (Finset.univ_nonempty (α := Fin 1))
        (X₀ *ᵥ (W_qkᵀ *ᵥ x_cls))
      rwa [Fin.sum_univ_one] at hsum
    let u : Fin 2 → ℝ := X₀ᵀ *ᵥ p
    have hu : ∀ j : Fin 2, |u j| ≤ 1 := by
      intro j
      fin_cases j <;> simp [u, X₀, Matrix.mulVec, dotProduct, hp0]
    let v : Fin 1 → ℝ := fun r ↦ id ((W_vᵀ *ᵥ u) r)
    have hv : ∀ r : Fin 1, |v r| ≤ BWv := by
      intro r
      dsimp only [v, id_eq]
      calc |(W_vᵀ *ᵥ u) r|
          = |∑ j : Fin 2, W_vᵀ r j * u j| := rfl
        _ ≤ ∑ j : Fin 2, |W_vᵀ r j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin 2, |W_vᵀ r j| * |u j| := by simp [abs_mul]
        _ ≤ ∑ j : Fin 2, |W_vᵀ r j| * 1 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
        _ = ∑ j : Fin 2, |W_vᵀ r j| := by simp
        _ ≤ rowL1LInfNorm W_vᵀ := row_sum_abs_le_rowL1LInfNorm W_vᵀ r
        _ ≤ BWv := hWv
    let y : Fin 2 → ℝ := W_cᵀ *ᵥ v
    have hy : ∀ j : Fin 2, |y j| ≤ 1 := by
      intro j
      calc |(W_cᵀ *ᵥ v) j|
          = |∑ r : Fin 1, W_cᵀ j r * v r| := rfl
        _ ≤ ∑ r : Fin 1, |W_cᵀ j r * v r| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin 1, |W_cᵀ j r| * |v r| := by simp [abs_mul]
        _ ≤ ∑ r : Fin 1, |W_cᵀ j r| * BWv :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hv r) (abs_nonneg _)
        _ = (∑ r : Fin 1, |W_cᵀ j r|) * BWv := by rw [Finset.sum_mul]
        _ ≤ rowL1LInfNorm W_cᵀ * BWv :=
            mul_le_mul_of_nonneg_right (row_sum_abs_le_rowL1LInfNorm W_cᵀ j) hBWv
        _ ≤ BWc * BWv := mul_le_mul_of_nonneg_right hWc hBWv
        _ = 1 := hprod
    calc |dotProduct w y|
        = |∑ j : Fin 2, w j * y j| := rfl
      _ ≤ ∑ j : Fin 2, |w j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 2, |w j| * |y j| := by simp [abs_mul]
      _ ≤ ∑ j : Fin 2, |w j| * 1 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
      _ = vecL1Norm w := by simp [vecL1Norm_def]
      _ ≤ 1 := hw
  have hℱ_surj : ∀ s : ℝ, |s| ≤ 1 → ∃ f ∈ ℱ, f X₀ = s := by
    intro s hs
    refine ⟨clsScalarOutput id ![s, 0] W_c₀ W_v₀ 0 x_cls, ?_, ?_⟩
    · dsimp only [ℱ]
      rw [singleHeadTransformerClass_def]
      refine ⟨![s, 0], W_c₀, W_v₀, 0, ?_, hWc₀_norm, hWv₀_norm, Set.mem_singleton 0, rfl⟩
      rw [vecL1Norm_def, Fin.sum_univ_two]
      simpa using hs
    · rw [clsScalarOutput_def, hcls_rep, dotProduct, Fin.sum_univ_two]
      simp
  exact ⟨hℱ_bdd, hℱ_surj⟩

private lemma erratum4_expect_abs_sum_fin2 {inst : Fintype (Fin 2 → ℤˣ)} :
    (𝔼 ε : Fin 2 → ℤˣ, |((ε 0 : ℤ) : ℝ) + ((ε 1 : ℤ) : ℝ)|) = 1 := by
  let e : (Fin 2 → ℤˣ) ≃ ℤˣ × ℤˣ :=
    ⟨fun ε ↦ (ε 0, ε 1), fun p ↦ ![p.1, p.2],
      fun ε ↦ by ext i; fin_cases i <;> rfl, fun p ↦ by ext <;> rfl⟩
  have hcard : Fintype.card (Fin 2 → ℤˣ) = 4 := (Fintype.card_congr e).trans (by decide)
  have hsum : (∑ ε : Fin 2 → ℤˣ, |((ε 0 : ℤ) : ℝ) + ((ε 1 : ℤ) : ℝ)|) = 4 := by
    refine (Fintype.sum_equiv e _
      (fun p : ℤˣ × ℤˣ ↦ |((p.1 : ℤ) : ℝ) + ((p.2 : ℤ) : ℝ)|) fun _ ↦ rfl).trans ?_
    rw [Fintype.sum_prod_type]
    have hU : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
    simp [hU]
    norm_num
  rw [Finset.expect_univ, hcard, hsum, NNRat.smul_def]
  norm_num

/-- Counterexample refuting both the literal double-$B_{W_c}$ coefficient
($B_w B_{W_c} L_\sigma B_{W_c}$ in Eqs. 42, 43, 54, and 56, `IT2026_Transformerv6.tex`,
lines 1441, 1448, 1554, 1561, 1572) and the unnormalized Rademacher expectation omitting $1/n$
in Eq. (42) (`IT2026_Transformerv6.tex`, line 1439):
(a) At $d = 2, k = 1, T = 1, n = 1$, $B_w = 1, B_{W_c} = 1/100, B_{W_v} = 100, L_\sigma = 1,
B_x = 1$, $\sigma = \mathrm{id}$, $x_{\mathrm{[CLS]}} = (1, 0)$, $X_0 = \begin{pmatrix} 1 & 0
\end{pmatrix}$, and $\mathcal{W}_{QK} = \{0\}$, `paperEmpiricalRademacher` equals $1$, strictly
exceeding the literal double-$B_{W_c}$ bound even with the $+\,12 \cdots \sqrt{\log(2d)} / \sqrt{n}$
term and $1/n$ factor restored.
(b) At $n = 2$ with $X_0 = X_1 = \begin{pmatrix} 1 & 0 \end{pmatrix}$ and unit norm bounds,
`paperEmpiricalRademacher` equals $1/2$ whereas the unnormalized Rademacher expectation without
$1/n$ equals $1$. -/
theorem erratum4_double_BWc_and_unnormalized_counterexample :
    let x_cls : Fin 2 → ℝ := ![1, 0]
    let X₁ : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0]]
    let X₂ : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0]]
    let ℋ : Set ((Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
      {f | ∃ W ∈ ({0} : Set (Matrix (Fin 2) (Fin 2) ℝ)), f = linearMapOfMatrix Wᵀ}
    let a : ℝ := 0
    let b : ℝ := 1
    let q : ℝ := 0
    let ε₀ : ℝ := 1 / 2
    let ℱ₁ := singleHeadTransformerClass 1 2 1 id 1 (1 / 100) 100 {0} x_cls
    let ℱ₂ := singleHeadTransformerClass 1 2 1 id 1 1 1 {0} x_cls
    (rowL1LInfNorm (X₁ 0) ≤ 1 ∧
      ε₀ ≤ (1 : ℝ) / 2 ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        Real.log (empSupCoveringNumber ℋ (ε / (2 * 1 ^ 2))
          (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal = 0 ∧
        Real.log (worstCaseEmpSupCoveringNumber ℋ (ε / (2 * 1 ^ 2)) 1 1 : ℝ≥0∞).toReal = 0 ∧
        Real.log (empSupCoveringNumber ℋ (ε / (2 * 1 ^ 2))
          (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal ≤
          min (a * Real.log (b / ε ^ 2)) (q ^ 2 / ε ^ 2) ∧
        a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) ∧
      paperEmpiricalRademacher ℱ₁ X₁ = 1 ∧
      (24 * 1 * (1 / 100) * 1 * (1 / 100) / Real.sqrt 1) *
        (ε₀ * (Real.sqrt (a * Real.log (b / 1 ^ 2)) +
          Real.sqrt (a * Real.log 4) *
            ((Nat.ceil (Real.log (1 / ε₀) / Real.log 2) : ℝ) + 1)) +
          q * Real.log (1 / ε₀)) +
        12 * 1 * (1 / 100) * 1 * (1 / 100) * 1 * Real.sqrt (Real.log (2 * 2)) / Real.sqrt 1 <
        paperEmpiricalRademacher ℱ₁ X₁) ∧
    ((∀ i : Fin 2, rowL1LInfNorm (X₂ i) ≤ 1) ∧
      paperEmpiricalRademacher ℱ₂ X₂ = 1 / 2 ∧
      (𝔼 ε : Fin 2 → ℤˣ, sSup ((fun f : Matrix (Fin 1) (Fin 2) ℝ → ℝ ↦
        ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (X₂ i)) '' ℱ₂)) = 1 ∧
      paperEmpiricalRademacher ℱ₂ X₂ <
        (𝔼 ε : Fin 2 → ℤˣ, sSup ((fun f : Matrix (Fin 1) (Fin 2) ℝ → ℝ ↦
          ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (X₂ i)) '' ℱ₂))) := by
  dsimp only
  let x_cls : Fin 2 → ℝ := ![1, 0]
  let X₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let X₁ : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ X₀
  let X₂ : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ X₀
  let ℱ₁ := singleHeadTransformerClass 1 2 1 id 1 (1 / 100) 100 {0} x_cls
  let ℱ₂ := singleHeadTransformerClass 1 2 1 id 1 1 1 {0} x_cls
  have hX₀_norm : rowL1LInfNorm X₀ ≤ 1 := erratum4_missing_log2d_counterexample.1
  have hcov_hyp := erratum4_missing_log2d_counterexample.2.2.1
  obtain ⟨hℱ₁_bdd, hℱ₁_surj⟩ :=
    erratum4_singleHead_eval_mem_and_bdd (BWc := 1 / 100) (BWv := 100)
      (by norm_num) (by norm_num) (by norm_num)
  have hrad₁ : paperEmpiricalRademacher ℱ₁ X₁ = 1 := by
    rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_def]
    have hexp : (let _ := Classical.decEq (Fin 1); 𝔼 _ε : Fin 1 → ℤˣ, (1 : ℝ)) = 1 :=
      Finset.expect_const
        (@Finset.univ_nonempty (Fin 1 → ℤˣ)
          (@Pi.instFintype (Fin 1) (fun _ ↦ ℤˣ) (Classical.decEq (Fin 1)) _ _) _) (1 : ℝ)
    refine (Finset.expect_congr rfl fun ε _ ↦ ?_).trans hexp
    simp_rw [Fintype.card_fin, Fin.sum_univ_one]
    have hub : ∀ z ∈ (fun f : Matrix (Fin 1) (Fin 2) ℝ → ℝ ↦
        ((1 : ℕ) : ℝ)⁻¹ * (((ε 0 : ℤ) : ℝ) * f (X₁ 0))) '' ℱ₁, z ≤ 1 := by
      rintro _ ⟨f, hf, rfl⟩
      rcases Int.units_eq_one_or (ε 0) with hε | hε
      · simp only [Nat.cast_one, inv_one, one_mul, hε, Units.val_one, Int.cast_one]
        exact (le_abs_self _).trans (hℱ₁_bdd f hf)
      · simp only [Nat.cast_one, inv_one, one_mul, hε, Units.val_neg, Units.val_one,
          Int.cast_neg, Int.cast_one, neg_mul]
        exact (neg_le_abs _).trans (hℱ₁_bdd f hf)
    obtain ⟨f₁, hf₁, hval₁⟩ := hℱ₁_surj 1 (by norm_num)
    obtain ⟨fm₁, hfm₁, hvalm₁⟩ := hℱ₁_surj (-1) (by norm_num)
    have hne_img : ((fun f : Matrix (Fin 1) (Fin 2) ℝ → ℝ ↦
        ((1 : ℕ) : ℝ)⁻¹ * (((ε 0 : ℤ) : ℝ) * f (X₁ 0))) '' ℱ₁).Nonempty :=
      ⟨_, ⟨f₁, hf₁, rfl⟩⟩
    refine le_antisymm (csSup_le hne_img hub) ?_
    rcases Int.units_eq_one_or (ε 0) with hε | hε
    · refine le_csSup ⟨1, hub⟩ ⟨f₁, hf₁, ?_⟩
      simp only [X₁, Nat.cast_one, inv_one, one_mul, hε, Units.val_one, Int.cast_one]
      exact hval₁
    · refine le_csSup ⟨1, hub⟩ ⟨fm₁, hfm₁, ?_⟩
      simp only [X₁, Nat.cast_one, inv_one, one_mul, hε, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_mul]
      rw [show fm₁ X₀ = -1 from hvalm₁]
      norm_num
  have hlt₁ :
      (24 * 1 * (1 / 100) * 1 * (1 / 100) / Real.sqrt 1) *
        ((1 / 2 : ℝ) * (Real.sqrt (0 * Real.log (1 / 1 ^ 2)) +
          Real.sqrt (0 * Real.log 4) *
            ((Nat.ceil (Real.log (1 / (1 / 2 : ℝ)) / Real.log 2) : ℝ) + 1)) +
          0 * Real.log (1 / (1 / 2 : ℝ))) +
        12 * 1 * (1 / 100) * 1 * (1 / 100) * 1 * Real.sqrt (Real.log (2 * 2)) / Real.sqrt 1 <
        paperEmpiricalRademacher ℱ₁ X₁ := by
    have hlog4 : Real.log (2 * 2 : ℝ) ≤ 4 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hsqrt_log4 : Real.sqrt (Real.log (2 * 2 : ℝ)) ≤ 2 := by
      calc Real.sqrt (Real.log (2 * 2 : ℝ))
          ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hlog4
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrad₁]
    calc (24 * 1 * (1 / 100) * 1 * (1 / 100) / Real.sqrt 1) *
          ((1 / 2 : ℝ) * (Real.sqrt (0 * Real.log (1 / 1 ^ 2)) +
            Real.sqrt (0 * Real.log 4) *
              ((Nat.ceil (Real.log (1 / (1 / 2 : ℝ)) / Real.log 2) : ℝ) + 1)) +
            0 * Real.log (1 / (1 / 2 : ℝ))) +
          12 * 1 * (1 / 100) * 1 * (1 / 100) * 1 * Real.sqrt (Real.log (2 * 2)) / Real.sqrt 1
        = (12 / 10000 : ℝ) * Real.sqrt (Real.log (2 * 2)) := by
            simp only [zero_mul, Real.sqrt_zero, add_zero, mul_zero, zero_add, Real.sqrt_one,
              div_one]
            ring
      _ ≤ (12 / 10000 : ℝ) * 2 := by gcongr
      _ < 1 := by norm_num
  obtain ⟨hℱ₂_bdd, hℱ₂_surj⟩ :=
    erratum4_singleHead_eval_mem_and_bdd (BWc := 1) (BWv := 1)
      zero_le_one zero_le_one (one_mul 1)
  have hsup_scaled : ∀ (α : ℝ), 0 ≤ α → ∀ ε : Fin 2 → ℤˣ,
      sSup ((fun f : Matrix (Fin 1) (Fin 2) ℝ → ℝ ↦
        α * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (X₂ i)) '' ℱ₂) =
        α * |((ε 0 : ℤ) : ℝ) + ((ε 1 : ℤ) : ℝ)| := by
    intro α hα ε
    let c : ℝ := ((ε 0 : ℤ) : ℝ) + ((ε 1 : ℤ) : ℝ)
    have hsum_eq : ∀ f : Matrix (Fin 1) (Fin 2) ℝ → ℝ,
        (α * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (X₂ i)) = α * (c * f X₀) := by
      intro f
      simp only [Fin.sum_univ_two, X₂, c]
      ring
    have hub : ∀ z ∈ (fun f : Matrix (Fin 1) (Fin 2) ℝ → ℝ ↦
        α * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (X₂ i)) '' ℱ₂, z ≤ α * |c| := by
      rintro _ ⟨f, hf, rfl⟩
      dsimp only
      rw [hsum_eq f]
      refine mul_le_mul_of_nonneg_left ?_ hα
      calc c * f X₀ ≤ |c * f X₀| := le_abs_self _
        _ = |c| * |f X₀| := abs_mul c (f X₀)
        _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left (hℱ₂_bdd f hf) (abs_nonneg c)
        _ = |c| := mul_one |c|
    obtain ⟨f₁, hf₁, hval₁⟩ := hℱ₂_surj 1 (by norm_num)
    obtain ⟨fm₁, hfm₁, hvalm₁⟩ := hℱ₂_surj (-1) (by norm_num)
    have hne_img : ((fun f : Matrix (Fin 1) (Fin 2) ℝ → ℝ ↦
        α * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (X₂ i)) '' ℱ₂).Nonempty :=
      ⟨_, ⟨f₁, hf₁, rfl⟩⟩
    refine le_antisymm (csSup_le hne_img hub) ?_
    rcases le_total 0 c with hc | hc
    · refine le_csSup ⟨α * |c|, hub⟩ ⟨f₁, hf₁, ?_⟩
      dsimp only
      rw [hsum_eq f₁, show f₁ X₀ = 1 from hval₁, mul_one, abs_of_nonneg hc]
    · refine le_csSup ⟨α * |c|, hub⟩ ⟨fm₁, hfm₁, ?_⟩
      dsimp only
      rw [hsum_eq fm₁, show fm₁ X₀ = -1 from hvalm₁, mul_neg_one, abs_of_nonpos hc]
  have hunnorm : (𝔼 ε : Fin 2 → ℤˣ, sSup ((fun f : Matrix (Fin 1) (Fin 2) ℝ → ℝ ↦
      ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (X₂ i)) '' ℱ₂)) = 1 := by
    refine (Finset.expect_congr rfl fun ε _ ↦ ?_).trans erratum4_expect_abs_sum_fin2
    simpa only [one_mul] using hsup_scaled 1 zero_le_one ε
  have hrad₂ : paperEmpiricalRademacher ℱ₂ X₂ = 1 / 2 := by
    rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_def]
    have hterm : ∀ ε : Fin 2 → ℤˣ,
        sSup ((fun f : Matrix (Fin 1) (Fin 2) ℝ → ℝ ↦
          ((@Fintype.card (Fin 2) _ : ℝ)⁻¹ *
            ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (X₂ i))) '' ℱ₂) =
          (1 / 2 : ℝ) * |((ε 0 : ℤ) : ℝ) + ((ε 1 : ℤ) : ℝ)| := by
      intro ε
      have hcard2 : (@Fintype.card (Fin 2) _ : ℝ)⁻¹ = (1 / 2 : ℝ) := by
        simp only [Fintype.card_fin, Nat.cast_ofNat]
        norm_num
      simp_rw [hcard2]
      exact hsup_scaled (1 / 2) (by norm_num) ε
    have hexp_eq :
        (let _ := Classical.decEq (Fin 2);
          𝔼 ε : Fin 2 → ℤˣ, sSup ((fun f : Matrix (Fin 1) (Fin 2) ℝ → ℝ ↦
            ((Fintype.card (Fin 2) : ℝ)⁻¹ *
              ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (X₂ i))) '' ℱ₂)) =
        (let _ := Classical.decEq (Fin 2);
          𝔼 ε : Fin 2 → ℤˣ, (1 / 2 : ℝ) * |((ε 0 : ℤ) : ℝ) + ((ε 1 : ℤ) : ℝ)|) := by
      let _ := Classical.decEq (Fin 2)
      exact Finset.expect_congr rfl fun ε _ ↦ hterm ε
    rw [hexp_eq]
    have hpull :
        (let _ := Classical.decEq (Fin 2);
          𝔼 ε : Fin 2 → ℤˣ, (1 / 2 : ℝ) * |((ε 0 : ℤ) : ℝ) + ((ε 1 : ℤ) : ℝ)|) =
        (1 / 2 : ℝ) * (let _ := Classical.decEq (Fin 2);
          𝔼 ε : Fin 2 → ℤˣ, |((ε 0 : ℤ) : ℝ) + ((ε 1 : ℤ) : ℝ)|) := by
      let _ := Classical.decEq (Fin 2)
      simp_rw [← smul_eq_mul]
      exact (Finset.smul_expect (a := (1 / 2 : ℝ)) _ _).symm
    rw [hpull, erratum4_expect_abs_sum_fin2]
    norm_num
  refine ⟨⟨hX₀_norm, le_rfl, hcov_hyp, hrad₁, hlt₁⟩, ?_⟩
  refine ⟨fun _ ↦ hX₀_norm, hrad₂, hunnorm, ?_⟩
  rw [hrad₂, hunnorm]
  norm_num

end Erratum4

end Papers.arxiv_2410_11500
