module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jan
Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt, "Mixed-Integer Linear Optimization for
Semi-Supervised Optimal Classification Trees", arXiv:2401.09848, https://arxiv.org/abs/2401.09848.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.09848/README.md. -/

public import Papers.arxiv_2401_09848.MILPModel

/-!
# Counterexamples and Non-Vacuity Witnesses for Semi-Supervised OCT (`arXiv:2401.09848`)

Constructs compiling Euclidean counterexamples for the unguarded literal statements of
Proposition 1 (`\label{boundhiperprop}`) and Proposition 2 (`\label{prop:BIGM}`) in Section 3
(`MILP-model.tex`, `\label{sec:chapter-2}`) of Jan Pablo Burgard, Maria Eduarda Pinheiro, and Martin
Schmidt, *Mixed-Integer Linear Optimization for Semi-Supervised Optimal Classification Trees*
(`arXiv:2401.09848`), together with a non-degenerate depth-$2$, $\mathbb{R}^2$ joint non-vacuity
witness instantiating `(P1)`, `(P2)`, repaired Proposition 1, repaired Proposition 2, and the
bidirectional `(P1)`–`(P2)` optimality bridges.

## Main declarations

- `Papers.arxiv_2401_09848.pt1`, `Papers.arxiv_2401_09848.pt2`: coordinate constructors on
  `EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2401_09848.counterexample_prop1_unbounded_intercept`: globally `(P1)`-optimal
  solution whose unconstrained intercept violates $|\langle \omega^b, x^i \rangle - \gamma_b| \le
  \eta s \sqrt{p}$ and $(y_b^R)_i \le \eta s \sqrt{p} + 1$.
- `Papers.arxiv_2401_09848.counterexample_prop1_slack_y`: globally `(P1)`-optimal solution with a
  separating hyperplane whose inactive branch slack violates $(y_b^R)_i \le \eta s \sqrt{p} + 1$
  and $\mathrm{LE}(x^i, t) \le B(s)$.
- `Papers.arxiv_2401_09848.counterexample_theo2_arbitrary_feasible`: globally `(P2)`-optimal
  solution at $M' = 10$ and $B = B(1) = 2$ violating `\eqref{BIGM2}` at $M = \eta s \sqrt{p} + 1
  = 2$.
- `Papers.arxiv_2401_09848.p1_p2_joint_nontrivial_witness`: concrete depth-$2$, $\mathbb{R}^2$
  instance jointly inhabiting all hypotheses of `(P1)`, `(P2)`, repaired Proposition 1, repaired
  Proposition 2, and the `(P1)`–`(P2)` optimality bridges with $B(1) = 10$ and $M = 5$.

## Source correspondence

Corresponds to Section 3 (`MILP-model.tex`,
`\label{boundhiperprop}`, `\label{prop:BIGM}`, `\label{eq:MIO}`) and supports Sections 1–2 of
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2401_09848

section Witnesses

/-- Constructs a 1D point in `EuclideanSpace ℝ (Fin 1)` from its scalar coordinate. -/
noncomputable def pt1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![a]

/-- Definitional equality for `pt1`. -/
lemma pt1_def (a : ℝ) : pt1 a = (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![a] := rfl

private lemma margin_pt1 (w g a : ℝ) :
    margin (pt1 w) g (pt1 a) = w * a - g := by
  rw [margin_eq_sum, Fin.sum_univ_one]
  simp [pt1]

private lemma norm_pt1_sub (a b : ℝ) :
    ‖pt1 a - pt1 b‖ = |a - b| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [pt1, Real.sqrt_sq_eq_abs]

private lemma dataDiameter_pair_pt1 (a b : ℝ) :
    dataDiameter (![pt1 a, pt1 b] : Fin 2 → EuclideanSpace ℝ (Fin 1)) = |a - b| := by
  rw [dataDiameter_def]
  apply le_antisymm
  · refine (Finset.sup'_le_iff _ _).mpr fun ik _ ↦ ?_
    rcases ik with ⟨i, k⟩
    fin_cases i <;> fin_cases k <;> simp [norm_pt1_sub, abs_sub_comm]
  · have h01 : ‖(![pt1 a, pt1 b] : Fin 2 → EuclideanSpace ℝ (Fin 1)) 0 -
        (![pt1 a, pt1 b] : Fin 2 → EuclideanSpace ℝ (Fin 1)) 1‖ ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun ik : Fin 2 × Fin 2 ↦
            ‖(![pt1 a, pt1 b] : Fin 2 → EuclideanSpace ℝ (Fin 1)) ik.1 -
              (![pt1 a, pt1 b] : Fin 2 → EuclideanSpace ℝ (Fin 1)) ik.2‖) :=
      Finset.le_sup' (f := fun ik : Fin 2 × Fin 2 ↦
        ‖(![pt1 a, pt1 b] : Fin 2 → EuclideanSpace ℝ (Fin 1)) ik.1 -
          (![pt1 a, pt1 b] : Fin 2 → EuclideanSpace ℝ (Fin 1)) ik.2‖)
        (Finset.mem_univ (0, 1))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_pt1_sub] at h01
    exact h01

private lemma fin_append_pt1 (a b : ℝ) :
    Fin.append (![pt1 a] : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (![pt1 b] : Fin 1 → EuclideanSpace ℝ (Fin 1)) = ![pt1 a, pt1 b] := by
  ext i j
  fin_cases i <;> rfl

private lemma isP1Optimal_of_obj_eq_zero {D p n m : ℕ} (hD : 1 ≤ D)
    {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {lam : ℕ} {sR CR : ℝ} (hsC : 0 ≤ CR)
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    (hf : IsP1Feasible D xL xU sR lam ω γ yR yL ξ)
    (hobj : p1Objective hD c CR yR yL ξ = 0) :
    IsP1Optimal hD xL c xU sR CR lam ω γ yR yL ξ := by
  refine ⟨hf, fun ω' γ' yR' yL' ξ' hf' ↦ ?_⟩
  rw [hobj, p1Objective_def]
  have hnn1 : 0 ≤ ∑ i : Fin n, (classLeafNodes D (c i)).inf'
      (classLeafNodes_nonempty hD (c i))
      (fun t ↦ leafErrorOfVars (fun b ↦ yR' b i) (fun b ↦ yL' b i) t) := by
    refine Finset.sum_nonneg fun i _ ↦ (Finset.le_inf'_iff _ _).mpr fun t ht ↦ ?_
    rw [leafErrorOfVars_def]
    have htL := classLeafNodes_subset D (c i) ht
    exact add_nonneg
      (Finset.sum_nonneg fun b hb ↦ (hf'.2.2.2.1 b (rightAncestors_subset_branchNodes1 htL hb) i).1)
      (Finset.sum_nonneg fun b hb ↦ (hf'.2.2.2.1 b (leftAncestors_subset_branchNodes1 htL hb) i).2)
  have hnn2 : 0 ≤ CR * ξ' := mul_nonneg hsC hf'.2.2.2.2.2
  linarith

/-- **Counterexample via unbounded intercept**:
On a depth-$1$, $1$-dimensional dataset with two distinct points $x^1 = 0$ (labeled $\mathcal{A}$)
and $x^2 = 1$ (unlabeled), $s = 1$, $C = 1$, and $\lambda = 1$, we have $\eta = 1$ and
$\eta s \sqrt{p} = 1$. Taking $\omega^1 = 0$, $\gamma_1 = 10$, $y^R_1 = 11$, $y^L_1 = 0$, and
$\xi = 0$ yields a global optimal solution of `(P1)` (objective $0$), yet
$|(\omega^1)^\top x^1 - \gamma_1| = 10 > 1 = \eta s \sqrt{p}$ and
$(y_1^R)_1 = 11 > 2 = \eta s \sqrt{p} + 1$. -/
theorem counterexample_prop1_unbounded_intercept :
    let xL : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![pt1 0]
    let c : Fin 1 → ClassLabel := ![.A]
    let xU : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![pt1 1]
    let xAll : Fin 2 → EuclideanSpace ℝ (Fin 1) := Fin.append xL xU
    let ω : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt1 0
    let γ : ℕ → ℝ := fun _ ↦ 10
    let yR : ℕ → Fin 1 → ℝ := fun _ _ ↦ 11
    let yL : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    IsP1Optimal (D := 1) (by omega) xL c xU 1 1 1 ω γ yR yL 0 ∧
      dataDiameter xAll * 1 * Real.sqrt (1 : ℝ) = 1 ∧
      |margin (ω 1) (γ 1) (xL 0)| > dataDiameter xAll * 1 * Real.sqrt (1 : ℝ) ∧
      yR 1 0 > dataDiameter xAll * 1 * Real.sqrt (1 : ℝ) + 1 := by
  intro xL c xU xAll ω γ yR yL
  have hdiam : dataDiameter xAll = 1 := by
    change dataDiameter (Fin.append (![pt1 0]) (![pt1 1])) = 1
    rw [fin_append_pt1, dataDiameter_pair_pt1]; norm_num
  have hbound : dataDiameter xAll * 1 * Real.sqrt (1 : ℝ) = 1 := by
    rw [hdiam]; norm_num
  obtain ⟨_, hleafA, _⟩ := depth1_node_sets
  obtain ⟨hancL2, hancR2⟩ := ancestors_two
  have hpathU : SatisfiesLeafPath ω γ (xU 0) 2 := by
    rw [satisfiesLeafPath_def, hancR2, hancL2]
    refine ⟨by simp, fun b hb ↦ ?_⟩
    simp only [Finset.mem_singleton] at hb; subst hb
    dsimp only [ω, γ, xU, Matrix.cons_val_zero]
    rw [margin_pt1]; norm_num
  have hfeas : IsP1Feasible 1 xL xU 1 1 ω γ yR yL 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, le_rfl⟩
    · intro b _ i; fin_cases i
      dsimp only [ω, γ, xL, yR, Fin.zero_eta, Matrix.cons_val_zero]; rw [margin_pt1]; norm_num
    · intro b _ i; fin_cases i
      dsimp only [ω, γ, xL, yL, Fin.zero_eta, Matrix.cons_val_zero]; rw [margin_pt1]; norm_num
    · intro b _ j; fin_cases j; simp [ω, pt1]
    · intro b _ i; fin_cases i; simp [yR, yL]
    · have hsum : ∑ i : Fin 1, ∑ t ∈ classLeafNodes 1 .A, leafIndicator ω γ (xU i) t = 1 := by
        simp [hleafA, leafIndicator_eq_one_of hpathU]
      rw [hsum]; norm_num
  have hobj0 : p1Objective (D := 1) (by omega) c 1 yR yL 0 = 0 := by
    rw [p1Objective_def]
    simp [c, hleafA, leafErrorOfVars_def, hancR2, yL]
  refine ⟨isP1Optimal_of_obj_eq_zero (by omega) (by norm_num) hfeas hobj0, hbound, ?_, ?_⟩
  · rw [hbound]
    dsimp only [ω, γ, xL, Matrix.cons_val_zero]
    rw [margin_pt1]; norm_num
  · rw [hbound]; simp [yR]; norm_num

/-- **Counterexample via loose inactive branch variable `yR`**:
Even when the hyperplane $(\omega^1, \gamma_1) = (1, 0)$ genuinely separates $x^1 = -1$ (labeled
$\mathcal{A}$) and $x^2 = 1$ (unlabeled) and satisfies $|(\omega^1)^\top x^i - \gamma_1| = 1 \le
2 = \eta s \sqrt{p}$, the epigraph variable $(y_1^R)_1$ does not appear in $\mathrm{LE}(x^1, 2) =
(y_1^L)_1 = 0$, so setting $(y_1^R)_1 = 100$ remains globally optimal for `(P1)` (objective $0$)
while violating $(y_1^R)_1 \le \eta s \sqrt{p} + 1 = 3$ and
$\mathrm{LE}(x^1, 3) = 100 > B(s) = 3$. -/
theorem counterexample_prop1_slack_y :
    let xL : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![pt1 (-1)]
    let c : Fin 1 → ClassLabel := ![.A]
    let xU : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![pt1 1]
    let xAll : Fin 2 → EuclideanSpace ℝ (Fin 1) := Fin.append xL xU
    let ω : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt1 1
    let γ : ℕ → ℝ := fun _ ↦ 0
    let yR : ℕ → Fin 1 → ℝ := fun _ _ ↦ 100
    let yL : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    IsP1Optimal (D := 1) (by omega) xL c xU 1 1 0 ω γ yR yL 0 ∧
      dataDiameter xAll * 1 * Real.sqrt (1 : ℝ) + 1 = 3 ∧
      yR 1 0 > dataDiameter xAll * 1 * Real.sqrt (1 : ℝ) + 1 ∧
      leafErrorOfVars (fun b ↦ yR b 0) (fun b ↦ yL b 0) 3 >
        leafErrorBound 1 1 (dataDiameter xAll) 1 := by
  intro xL c xU xAll ω γ yR yL
  have hdiam : dataDiameter xAll = 2 := by
    change dataDiameter (Fin.append (![pt1 (-1)]) (![pt1 1])) = 2
    rw [fin_append_pt1, dataDiameter_pair_pt1]; norm_num
  have hbound : dataDiameter xAll * 1 * Real.sqrt (1 : ℝ) + 1 = 3 := by
    rw [hdiam]; norm_num
  obtain ⟨_, hleafA, _⟩ := depth1_node_sets
  obtain ⟨hancL2, hancR2⟩ := ancestors_two
  obtain ⟨hancL3, hancR3⟩ := ancestors_three
  have hnotPathU : ¬ SatisfiesLeafPath ω γ (xU 0) 2 := by
    intro h
    have h1 := h.2 1 (by rw [hancL2]; exact Finset.mem_singleton_self 1)
    dsimp only [ω, γ, xU, Matrix.cons_val_zero] at h1
    rw [margin_pt1] at h1
    linarith
  have hfeas : IsP1Feasible 1 xL xU 1 0 ω γ yR yL 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, le_rfl⟩
    · intro b _ i; fin_cases i
      dsimp only [ω, γ, xL, yR, Fin.zero_eta, Matrix.cons_val_zero]; rw [margin_pt1]; norm_num
    · intro b _ i; fin_cases i
      dsimp only [ω, γ, xL, yL, Fin.zero_eta, Matrix.cons_val_zero]; rw [margin_pt1]; norm_num
    · intro b _ j; fin_cases j; simp [ω, pt1]
    · intro b _ i; fin_cases i; simp [yR, yL]
    · have hsum : ∑ i : Fin 1, ∑ t ∈ classLeafNodes 1 .A, leafIndicator ω γ (xU i) t = 0 := by
        simp [hleafA, leafIndicator_eq_zero_of hnotPathU]
      rw [hsum]; norm_num
  have hobj0 : p1Objective (D := 1) (by omega) c 1 yR yL 0 = 0 := by
    rw [p1Objective_def]
    simp [c, hleafA, leafErrorOfVars_def, hancR2, yL]
  refine ⟨isP1Optimal_of_obj_eq_zero (by omega) (by norm_num) hfeas hobj0, hbound, ?_, ?_⟩
  · rw [hbound]; simp [yR]; norm_num
  · rw [leafErrorBound_def, hdiam, leafErrorOfVars_def, hancR3, hancL3]
    simp [yR]
    norm_num

/-- **Counterexample to unguarded big-$M$ validity**:
On the depth-$1$, $1$-dimensional dataset $x^1 = 0$ (labeled $\mathcal{A}$), $x^2 = 1$ (unlabeled)
with $s = 1$, $C = 1$, $\lambda = 1$, $\eta = 1$, $B = B(1) = 2$, and $M = \eta s \sqrt{p} + 1 = 2$,
taking $\omega^1 = 0$, $\gamma_1 = 5$, $y^R_1 = 6$, $y^L_1 = 0$, $\alpha = 1$, $\beta = 0$,
$z_1^1 = 0$, $\delta_1^2 = 1$, and $\xi = 0$ is **globally optimal** for `(P2)` at $M' = 10$
(achieving objective $0$), yet violates the lower big-$M$ branching constraint at
$M = \eta s \sqrt{p} + 1 = 2$ since
$-(1 - 0) \cdot 2 + 1 = -1 \not\le -5 = (\omega^1)^\top x^2 - \gamma_1$. -/
theorem counterexample_theo2_arbitrary_feasible :
    let xL : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![pt1 0]
    let c : Fin 1 → ClassLabel := ![.A]
    let xU : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![pt1 1]
    let xAll : Fin 2 → EuclideanSpace ℝ (Fin 1) := Fin.append xL xU
    let B := leafErrorBound 1 1 (dataDiameter xAll) 1
    let M := bigMValue 1 (dataDiameter xAll) 1
    let ω : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt1 0
    let γ : ℕ → ℝ := fun _ ↦ 5
    let yR : ℕ → Fin 1 → ℝ := fun _ _ ↦ 6
    let yL : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let α : Fin 1 → ℕ → ℝ := fun _ _ ↦ 1
    let β : Fin 1 → ℕ → ℝ := fun _ _ ↦ 0
    let z : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let δ : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    B = 2 ∧ M = 2 ∧
      IsP2Optimal 1 xL c xU 1 B 10 1 1 ω γ yR yL 0 α β z δ ∧
      ¬ IsP2Feasible 1 xL c xU 1 B M 1 ω γ yR yL 0 α β z δ := by
  intro xL c xU xAll B M ω γ yR yL α β z δ
  have hdiam : dataDiameter xAll = 1 := by
    change dataDiameter (Fin.append (![pt1 0]) (![pt1 1])) = 1
    rw [fin_append_pt1, dataDiameter_pair_pt1]; norm_num
  have hB : B = 2 := by
    change leafErrorBound 1 1 (dataDiameter xAll) 1 = 2
    rw [leafErrorBound_def, hdiam]; norm_num
  have hM : M = 2 := by
    change bigMValue 1 (dataDiameter xAll) 1 = 2
    rw [bigMValue_def, hdiam]; norm_num
  obtain ⟨hbranch1, hleafA, _⟩ := depth1_node_sets
  obtain ⟨hancL2, hancR2⟩ := ancestors_two
  have hfeas10 : IsP2Feasible 1 xL c xU 1 B 10 1 ω γ yR yL 0 α β z δ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl⟩
    · intro b _ i; fin_cases i
      dsimp only [ω, γ, xL, yR, Fin.zero_eta, Matrix.cons_val_zero]; rw [margin_pt1]; norm_num
    · intro b _ i; fin_cases i
      dsimp only [ω, γ, xL, yL, Fin.zero_eta, Matrix.cons_val_zero]; rw [margin_pt1]; norm_num
    · intro b _ j; fin_cases j; simp [ω, pt1]
    · intro b _ i; fin_cases i; simp [yR, yL]
    · intro i; fin_cases i; simp [c, hleafA, α]
    · intro i t _; fin_cases i; exact Optimization.isBinary_one
    · intro i t ht
      fin_cases i
      dsimp only [c, Fin.zero_eta, Matrix.cons_val_zero] at ht
      rw [hleafA, Finset.mem_singleton] at ht; subst ht
      simp [β, leafErrorOfVars_def, hancR2, hancL2, yL]
    · intro i t ht
      fin_cases i
      dsimp only [c, Fin.zero_eta, Matrix.cons_val_zero] at ht
      rw [hleafA, Finset.mem_singleton] at ht; subst ht
      simp [α, β, leafErrorOfVars_def, hancR2, hancL2, yL]
    · intro i t ht
      fin_cases i
      dsimp only [c, Fin.zero_eta, Matrix.cons_val_zero] at ht
      rw [hleafA, Finset.mem_singleton] at ht; subst ht
      simp [α, β, hB]
    · intro b _ i; fin_cases i
      dsimp only [ω, γ, xU, z, Fin.zero_eta, Matrix.cons_val_zero]; rw [margin_pt1]; norm_num
    · intro b _ i; fin_cases i
      dsimp only [ω, γ, xU, z, Fin.zero_eta, Matrix.cons_val_zero]; rw [margin_pt1]; norm_num
    · intro b _ i; fin_cases i; exact Optimization.isBinary_zero
    · intro t ht b hb i
      rw [hleafA, Finset.mem_singleton] at ht; subst ht
      simp [hancR2] at hb
    · intro t ht b hb i
      rw [hleafA, Finset.mem_singleton] at ht; subst ht
      rw [hancL2, Finset.mem_singleton] at hb; subst hb
      simp [z, δ]
    · intro t ht i
      rw [hleafA, Finset.mem_singleton] at ht; subst ht
      simp [hancR2, hancL2, z, δ]
    · intro t ht i
      rw [hleafA, Finset.mem_singleton] at ht; subst ht
      exact Optimization.isBinary_one
    · simp [hleafA, δ]
  have hopt10 : IsP2Optimal 1 xL c xU 1 B 10 1 1 ω γ yR yL 0 α β z δ := by
    refine ⟨hfeas10, fun ω' γ' yR' yL' ξ' α' β' z' δ' hf' ↦ ?_⟩
    rw [p2Objective_def, p2Objective_def]
    have h0 : ∑ i : Fin 1, ∑ t ∈ classLeafNodes 1 (c i), β i t + 1 * 0 = 0 := by simp [β]
    rw [h0]
    have hnn : 0 ≤ ∑ i : Fin 1, ∑ t ∈ classLeafNodes 1 (c i), β' i t :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t ht ↦
        (hf'.2.2.2.2.2.2.2.2.1 i t ht).1
    linarith [hf'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  refine ⟨hB, hM, hopt10, ?_⟩
  intro hfeas2
  have hb1 : (1 : ℕ) ∈ branchNodes1 1 := hbranch1 ▸ Finset.mem_singleton_self 1
  have h2 := hfeas2.2.2.2.2.2.2.2.2.2.2.1 1 hb1 0
  rw [hM] at h2
  dsimp only [ω, γ, xU, z, Matrix.cons_val_zero] at h2
  rw [margin_pt1] at h2
  linarith

/-- Constructs a 2D point in `EuclideanSpace ℝ (Fin 2)` from its coordinates. -/
noncomputable def pt2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

/-- Definitional equality for `pt2`. -/
lemma pt2_def (a b : ℝ) : pt2 a b = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b] := rfl

private lemma margin_pt2 (w1 w2 g a b : ℝ) :
    margin (pt2 w1 w2) g (pt2 a b) = w1 * a + w2 * b - g := by
  rw [margin_eq_sum, Fin.sum_univ_two]
  simp [pt2]

private lemma norm_pt2_sub_eq (a1 b1 a2 b2 : ℝ) :
    ‖pt2 a1 b1 - pt2 a2 b2‖ = Real.sqrt ((a1 - a2) ^ 2 + (b1 - b2) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [pt2, sq_abs]

private lemma dataDiameter_witness4 :
    let xL : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 (-1) (-1), pt2 1 1]
    let xU : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 (-1) (-1), pt2 1 1]
    dataDiameter (Fin.append xL xU) = Real.sqrt 8 := by
  intro xL xU
  have hx : ∀ i : Fin 4, Fin.append xL xU i =
      if i = 0 ∨ i = 2 then pt2 (-1) (-1) else pt2 1 1 := by
    intro i
    fin_cases i <;> rfl
  have hnorm01 : ‖Fin.append xL xU 0 - Fin.append xL xU 1‖ = Real.sqrt 8 := by
    have h0 : Fin.append xL xU 0 = pt2 (-1) (-1) := rfl
    have h1 : Fin.append xL xU 1 = pt2 1 1 := rfl
    rw [h0, h1, norm_pt2_sub_eq]
    norm_num
  rw [dataDiameter_def]
  apply le_antisymm
  · refine (Finset.sup'_le_iff _ _).mpr fun ik _ ↦ ?_
    rcases ik with ⟨i, k⟩
    fin_cases i <;> fin_cases k <;> simp [hx, norm_pt2_sub_eq] <;> norm_num
  · have hle : ‖Fin.append xL xU 0 - Fin.append xL xU 1‖ ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun ik : Fin 4 × Fin 4 ↦ ‖Fin.append xL xU ik.1 - Fin.append xL xU ik.2‖) :=
      Finset.le_sup'
        (f := fun ik : Fin 4 × Fin 4 ↦ ‖Fin.append xL xU ik.1 - Fin.append xL xU ik.2‖)
        (Finset.mem_univ (0, 1))
    linarith [hnorm01]

/-- **Intended-domain joint non-vacuity witness (`D = 2, p = 2, n = 2, m = 2`)**:
A genuine multivariate depth-$2$ tree in $\mathbb{R}^2$ with labeled points
$x^1 = (-1, -1)$ (class $\mathcal{A}$), $x^2 = (1, 1)$ (class $\mathcal{B}$) and unlabeled points
$x^3 = (-1, -1)$, $x^4 = (1, 1)$ with $\lambda = 1$, $s = 1$, $C = 1$, and separating
splits $\omega^1 = (1, 0), \gamma_1 = 0$, $\omega^2 = (0, 1), \gamma_2 = 0$,
$\omega^3 = (0, 1), \gamma_3 = 0$. Here $\eta = \|(-1, -1) - (1, 1)\| = 2\sqrt{2}$, so
$M = \eta s \sqrt{p} + 1 = (2\sqrt{2}) \cdot 1 \cdot \sqrt{2} + 1 = 5$ and
$B(1) = D(\eta s \sqrt{p} + 1) = 10$. All hypotheses of the separating-hyperplane margin/error
bounds, big-$M$ validity, and both `(P1)`–`(P2)` optimality bridges hold jointly, and the explicit
parameters achieve global optimum $0$ in both `(P1)` and `(P2)`. -/
theorem p1_p2_joint_nontrivial_witness :
    let xL : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 (-1) (-1), pt2 1 1]
    let c : Fin 2 → ClassLabel := ![.A, .B]
    let xU : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 (-1) (-1), pt2 1 1]
    let xAll : Fin 4 → EuclideanSpace ℝ (Fin 2) := Fin.append xL xU
    let ω : ℕ → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b = 1 then pt2 1 0 else pt2 0 1
    let γ : ℕ → ℝ := fun _ ↦ 0
    let yR : ℕ → Fin 2 → ℝ := fun b i ↦ branchErrorR (ω b) (γ b) (xL i)
    let yL : ℕ → Fin 2 → ℝ := fun b i ↦ branchErrorL (ω b) (γ b) (xL i)
    let α : Fin 2 → ℕ → ℝ := fun i t ↦
      if i = 0 then (if t = 4 then 1 else 0) else (if t = 7 then 1 else 0)
    let β : Fin 2 → ℕ → ℝ := fun _ _ ↦ 0
    let z : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 0 else 1
    let δ : ℕ → Fin 2 → ℝ := fun t i ↦ if t = 4 ∧ i = 0 then 1 else 0
    let B := leafErrorBound 2 2 (dataDiameter xAll) 1
    let M := bigMValue 2 (dataDiameter xAll) 1
    B = 10 ∧ M = 5 ∧
      IsP1Optimal (D := 2) (by omega) xL c xU 1 1 1 ω γ yR yL 0 ∧
      IsP2Optimal 2 xL c xU 1 B M 1 1 ω γ yR yL 0 α β z δ ∧
      (∀ b ∈ branchNodes1 2,
        (∃ iLo : Fin 4, margin (ω b) (γ b) (xAll iLo) ≤ 0) ∧
        (∃ iHi : Fin 4, 0 ≤ margin (ω b) (γ b) (xAll iHi))) ∧
      (∀ b ∈ branchNodes1 2, ∀ i : Fin 2, 1 ≤ |margin (ω b) (γ b) (xU i)|) := by
  intro xL c xU xAll ω γ yR yL α β z δ B M
  obtain ⟨hbranch, hleafA, hleafB⟩ := depth2_node_sets
  obtain ⟨hL4, _, hL6, hL7⟩ := leftAncestors_depth2
  obtain ⟨hR4, _, hR6, hR7⟩ := rightAncestors_depth2
  have hdiam : dataDiameter xAll = Real.sqrt 8 := dataDiameter_witness4
  have hsqrt82 : Real.sqrt 8 * Real.sqrt 2 = 4 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    rw [show (8 * 2 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hM_val : M = 5 := by
    change bigMValue 2 (dataDiameter xAll) 1 = 5
    rw [bigMValue_def, hdiam]
    push_cast
    linarith [hsqrt82]
  have hB_val : B = 10 := by
    change leafErrorBound 2 2 (dataDiameter xAll) 1 = 10
    rw [leafErrorBound_def, hdiam]
    push_cast
    linarith [hsqrt82]
  have hmargin_vals :
      (∀ b ∈ branchNodes1 2, margin (ω b) (γ b) (xL 0) = -1) ∧
      (∀ b ∈ branchNodes1 2, margin (ω b) (γ b) (xL 1) = 1) ∧
      (∀ b ∈ branchNodes1 2, margin (ω b) (γ b) (xU 0) = -1) ∧
      (∀ b ∈ branchNodes1 2, margin (ω b) (γ b) (xU 1) = 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro b hb <;>
      rw [hbranch] at hb <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hb <;>
      rcases hb with rfl | rfl | rfl <;>
      · dsimp only [ω, γ, xL, xU, Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 1 by omega]
        rw [margin_pt2]
        norm_num
  have hsep : ∀ b ∈ branchNodes1 2,
      (∃ iLo : Fin 4, margin (ω b) (γ b) (xAll iLo) ≤ 0) ∧
      (∃ iHi : Fin 4, 0 ≤ margin (ω b) (γ b) (xAll iHi)) := by
    intro b hb
    refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩
    · change margin (ω b) (γ b) (xL 0) ≤ 0
      linarith [hmargin_vals.1 b hb]
    · change 0 ≤ margin (ω b) (γ b) (xL 1)
      linarith [hmargin_vals.2.1 b hb]
  have hgapU : ∀ b ∈ branchNodes1 2, ∀ i : Fin 2, 1 ≤ |margin (ω b) (γ b) (xU i)| := by
    intro b hb i
    fin_cases i
    · change 1 ≤ |margin (ω b) (γ b) (xU 0)|; rw [hmargin_vals.2.2.1 b hb]; norm_num
    · change 1 ≤ |margin (ω b) (γ b) (xU 1)|; rw [hmargin_vals.2.2.2 b hb]; norm_num
  have hbox : ∀ b ∈ branchNodes1 2, ∀ j : Fin 2, -1 ≤ ω b j ∧ ω b j ≤ 1 := by
    intro b hb j
    rw [hbranch] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> fin_cases j <;> simp [ω, pt2]
  have hB_ge : ∀ i : Fin 2, ∀ t ∈ leafNodes1 2,
      leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t ≤ B := by
    intro i t ht
    have hprop := prop1_repaired_separating_bounds (D := 2) (x := xAll) (s := 1) (by norm_num)
      hbox hsep
    have hi : ∃ k : Fin 4, xAll k = xL i := ⟨Fin.castAdd 2 i, Fin.append_left xL xU i⟩
    obtain ⟨k, hk⟩ := hi
    have hle := (hprop.2.2 t ht k).2
    rw [hk] at hle
    simpa [yR, yL, B, leafErrorOfVars_branchError] using hle
  have hLE_0_4 : leafErrorOfVars (fun b ↦ yR b 0) (fun b ↦ yL b 0) 4 = 0 := by
    rw [leafErrorOfVars_def, hR4, hL4]
    have h1 : yL 1 0 = 0 := (branchErrorL_eq_zero_iff _ _ _).mpr
      (by linarith [hmargin_vals.1 1 (by rw [hbranch]; simp)])
    have h2 : yL 2 0 = 0 := (branchErrorL_eq_zero_iff _ _ _).mpr
      (by linarith [hmargin_vals.1 2 (by rw [hbranch]; simp)])
    simp [h1, h2]
  have hLE_1_7 : leafErrorOfVars (fun b ↦ yR b 1) (fun b ↦ yL b 1) 7 = 0 := by
    rw [leafErrorOfVars_def, hR7, hL7]
    have h1 : yR 1 1 = 0 := (branchErrorR_eq_zero_iff _ _ _).mpr
      (by linarith [hmargin_vals.2.1 1 (by rw [hbranch]; simp)])
    have h3 : yR 3 1 = 0 := (branchErrorR_eq_zero_iff _ _ _).mpr
      (by linarith [hmargin_vals.2.1 3 (by rw [hbranch]; simp)])
    simp [h1, h3]
  have hpathU0_4 : SatisfiesLeafPath ω γ (xU 0) 4 := by
    rw [satisfiesLeafPath_def, hR4, hL4]
    refine ⟨by simp, fun b hb ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · linarith [hmargin_vals.2.2.1 1 (by rw [hbranch]; simp)]
    · linarith [hmargin_vals.2.2.1 2 (by rw [hbranch]; simp)]
  have hnotPathU0_6 : ¬ SatisfiesLeafPath ω γ (xU 0) 6 := by
    intro h
    have h1 := h.1 1 (by rw [hR6]; simp)
    linarith [hmargin_vals.2.2.1 1 (by rw [hbranch]; simp)]
  have hnotPathU1_4 : ¬ SatisfiesLeafPath ω γ (xU 1) 4 := by
    intro h
    have h1 := h.2 1 (by rw [hL4]; simp)
    linarith [hmargin_vals.2.2.2 1 (by rw [hbranch]; simp)]
  have hnotPathU1_6 : ¬ SatisfiesLeafPath ω γ (xU 1) 6 := by
    intro h
    have h3 := h.2 3 (by rw [hL6]; simp)
    linarith [hmargin_vals.2.2.2 3 (by rw [hbranch]; simp)]
  have hp1Feas : IsP1Feasible 2 xL xU 1 1 ω γ yR yL 0 := by
    refine ⟨fun b _ i ↦ le_max_right 0 _, fun b _ i ↦ le_max_right 0 _, hbox,
      fun b _ i ↦ ⟨branchErrorR_nonneg _ _ _, branchErrorL_nonneg _ _ _⟩, ?_, le_rfl⟩
    have hsum : ∑ i : Fin 2, ∑ t ∈ classLeafNodes 2 .A, leafIndicator ω γ (xU i) t = 1 := by
      rw [Fin.sum_univ_two, hleafA]
      simp [leafIndicator_eq_one_of hpathU0_4, leafIndicator_eq_zero_of hnotPathU0_6,
        leafIndicator_eq_zero_of hnotPathU1_4, leafIndicator_eq_zero_of hnotPathU1_6]
    rw [hsum]; norm_num
  have hp1Obj0 : p1Objective (D := 2) (by omega) c 1 yR yL 0 = 0 := by
    rw [p1Objective_def, Fin.sum_univ_two]
    have hinf0 : (classLeafNodes 2 (c 0)).inf' (classLeafNodes_nonempty (by omega) (c 0))
        (fun t ↦ leafErrorOfVars (fun b ↦ yR b 0) (fun b ↦ yL b 0) t) = 0 := by
      apply le_antisymm
      · exact hLE_0_4 ▸ Finset.inf'_le
          (fun t ↦ leafErrorOfVars (fun b ↦ yR b 0) (fun b ↦ yL b 0) t)
          (by simp [c, hleafA])
      · exact (Finset.le_inf'_iff _ _).mpr fun t _ ↦ leafError_nonneg ω γ (xL 0) t
    have hinf1 : (classLeafNodes 2 (c 1)).inf' (classLeafNodes_nonempty (by omega) (c 1))
        (fun t ↦ leafErrorOfVars (fun b ↦ yR b 1) (fun b ↦ yL b 1) t) = 0 := by
      apply le_antisymm
      · exact hLE_1_7 ▸ Finset.inf'_le
          (fun t ↦ leafErrorOfVars (fun b ↦ yR b 1) (fun b ↦ yL b 1) t)
          (by simp [c, hleafB])
      · exact (Finset.le_inf'_iff _ _).mpr fun t _ ↦ leafError_nonneg ω γ (xL 1) t
    linarith
  have hp1Opt : IsP1Optimal (D := 2) (by omega) xL c xU 1 1 1 ω γ yR yL 0 :=
    isP1Optimal_of_obj_eq_zero (by omega) (by norm_num) hp1Feas hp1Obj0
  have hp2Feas : IsP2Feasible 2 xL c xU 1 B M 1 ω γ yR yL 0 α β z δ := by
    refine ⟨fun b _ i ↦ le_max_right 0 _, fun b _ i ↦ le_max_right 0 _, hbox,
      fun b _ i ↦ ⟨branchErrorR_nonneg _ _ _, branchErrorL_nonneg _ _ _⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl⟩
    · intro i; fin_cases i
      · simp [c, hleafA, α]
      · simp [c, hleafB, α]
    · intro i t ht; fin_cases i
      · dsimp only [c, Fin.zero_eta, Matrix.cons_val_zero] at ht
        rw [hleafA, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [α]
      · dsimp only [c, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at ht
        rw [hleafB, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [α]
    · intro i t _
      exact leafError_nonneg ω γ (xL i) t
    · intro i t ht
      fin_cases i
      · have hleB := hB_ge 0 t (classLeafNodes_subset 2 .A ht)
        dsimp only [c, Fin.zero_eta, Matrix.cons_val_zero] at ht
        rw [hleafA, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · simp [α, β, hLE_0_4]
        · dsimp only [Fin.zero_eta]; simp only [α, β]; norm_num; linarith
      · have hleB := hB_ge 1 t (classLeafNodes_subset 2 .B ht)
        dsimp only [c, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at ht
        rw [hleafB, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · dsimp only [Fin.mk_one]; simp only [α, β]; norm_num; linarith
        · simp [α, β, hLE_1_7]
    · intro i t ht
      refine ⟨le_rfl, ?_⟩
      fin_cases i
      · dsimp only [c, Fin.zero_eta, Matrix.cons_val_zero] at ht
        rw [hleafA, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [α, β, hB_val]
      · dsimp only [c, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at ht
        rw [hleafB, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [α, β, hB_val]
    · intro b hb i
      fin_cases i
      · dsimp only [z, Fin.zero_eta]; simp only [↓reduceIte]
        linarith [hmargin_vals.2.2.1 b hb]
      · dsimp only [z, Fin.mk_one]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        linarith [hmargin_vals.2.2.2 b hb, hM_val]
    · intro b hb i
      fin_cases i
      · dsimp only [z, Fin.zero_eta]; simp only [↓reduceIte]
        linarith [hmargin_vals.2.2.1 b hb, hM_val]
      · dsimp only [z, Fin.mk_one]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        linarith [hmargin_vals.2.2.2 b hb]
    · intro b _ i
      fin_cases i <;> simp [z]
    · intro t ht b hb i
      rw [hleafA, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · simp [hR4] at hb
      · fin_cases i <;> simp [δ, z]
    · intro t ht b hb i
      rw [hleafA, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> fin_cases i <;> simp [δ, z]
    · intro t ht i
      rw [hleafA, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> fin_cases i
      · simp [hR4, hL4, z, δ]
      · simp [hR4, hL4, z, δ]
      · simp [hR6, hL6, z, δ]; norm_num
      · simp [hR6, hL6, z, δ]; norm_num
    · intro t ht i
      rw [hleafA, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> fin_cases i <;> simp [δ]
    · have hsum : ∑ i : Fin 2, ∑ t ∈ classLeafNodes 2 .A, δ t i = 1 := by
        rw [Fin.sum_univ_two, hleafA]
        simp [δ]
      rw [hsum]; norm_num
  have hp2Opt : IsP2Optimal 2 xL c xU 1 B M 1 1 ω γ yR yL 0 α β z δ := by
    refine ⟨hp2Feas, fun ω' γ' yR' yL' ξ' α' β' z' δ' hf' ↦ ?_⟩
    rw [p2Objective_def, p2Objective_def]
    have h0 : ∑ i : Fin 2, ∑ t ∈ classLeafNodes 2 (c i), β i t + 1 * 0 = 0 := by simp [β]
    rw [h0]
    have hnn : 0 ≤ ∑ i : Fin 2, ∑ t ∈ classLeafNodes 2 (c i), β' i t :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t ht ↦
        (hf'.2.2.2.2.2.2.2.2.1 i t ht).1
    linarith [hf'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  exact ⟨hB_val, hM_val, hp1Opt, hp2Opt, hsep, hgapU⟩

/-- Direct instantiation of the bidirectional `(P1)`–`(P2)` separating-hyperplane bridges
(`IsP1Optimal.exists_p2Optimal_of_separating`,
`IsP2Optimal.toP1Optimal_of_exists_p1Optimal_separating`, and
`theo2_bigM_repaired_separating_all`) on the depth-$2$, $\mathbb{R}^2$ joint witness. -/
theorem p1_p2_joint_witness_bridges :
    let xL : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 (-1) (-1), pt2 1 1]
    let c : Fin 2 → ClassLabel := ![.A, .B]
    let xU : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 (-1) (-1), pt2 1 1]
    let xAll : Fin 4 → EuclideanSpace ℝ (Fin 2) := Fin.append xL xU
    let ω : ℕ → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b = 1 then pt2 1 0 else pt2 0 1
    let γ : ℕ → ℝ := fun _ ↦ 0
    let yR : ℕ → Fin 2 → ℝ := fun b i ↦ branchErrorR (ω b) (γ b) (xL i)
    let yL : ℕ → Fin 2 → ℝ := fun b i ↦ branchErrorL (ω b) (γ b) (xL i)
    let B := leafErrorBound 2 2 (dataDiameter xAll) 1
    let M := bigMValue 2 (dataDiameter xAll) 1
    (∃ α' β' z' δ', IsP2Optimal 2 xL c xU 1 B M 1 1 ω γ yR yL 0 α' β' z' δ') ∧
      IsP1Optimal (D := 2) (by omega) xL c xU 1 1 1 ω γ yR yL 0 := by
  intro xL c xU xAll ω γ yR yL B M
  obtain ⟨_, _, hp1Opt, hp2Opt, hsep, hgapU⟩ := p1_p2_joint_nontrivial_witness
  have hlifted := hp1Opt.exists_p2Optimal_of_separating (by omega) (by norm_num)
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) hsep hgapU
  have hproj := hp2Opt.toP1Optimal_of_exists_p1Optimal_separating (by omega) (by norm_num)
    ⟨ω, γ, yR, yL, 0, hp1Opt, hsep, hgapU⟩
  exact ⟨hlifted, hproj⟩

end Witnesses

end Papers.arxiv_2401_09848
