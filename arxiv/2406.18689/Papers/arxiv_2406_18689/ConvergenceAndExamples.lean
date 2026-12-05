module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlene Kalle, Fanni Sélley, Jörg
   Thuswaldner, "A finiteness condition for complex continued fraction algorithms",
   arXiv:2406.18689, https://arxiv.org/abs/2406.18689, DOI: https://doi.org/10.1090/proc/17380.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18689.MainTheorem
public import PaperLib.Algebra.ContinuedFractions.AlphaHurwitz.Convergent

/-!
# Convergence of $\boldsymbol{\alpha}$-Hurwitz Continued Fractions and Explicit Examples

Formalization of the continued fraction convergent machinery (Section 4),
the sharp convergence theorem on $\mathcal{D} \setminus \{(1 - \sqrt{3}/2, 1/2)\}$ together with
boundary/exterior witnesses for Lemma 4.1, and explicit instantiations of the
Main Theorem at concrete rational parameters from C. Kalle, F. M. Sélley, and
J. M. Thuswaldner, *A finiteness condition for complex continued fraction algorithms*
(`arXiv:2406.18689`):

1. **Digits, remainders, and convergents**:
   `alphaDigit`, `alphaRem`, `alphaConvNum`, `alphaConvDen`, `alphaConvergent`.
2. **Convergence on $\mathcal{D} \setminus \{(1 - \sqrt{3}/2, 1/2)\}$ and $\mathcal{D} \cap
   \mathbb{Q}^2$**:
   `tendsto_alphaConvergent_of_mem_admissibleSet_ne_corner`,
   `tendsto_alphaConvergent_of_rat_mem_admissibleSet`,
   `eq_alphaConvergent_of_mem_admissibleSet_of_isGaussianRational`.
3. **Boundary and exterior sharpness witnesses for Lemma `\label{lem:D}`**:
   `lem_D_counterexample_at_excludedCorner` (showing divergence at
   $\boldsymbol{\alpha} = (1 - \sqrt{3}/2, 1/2) \in \mathcal{D}$) and
   `lem_D_exterior_convergent_witness` (showing universal convergence at
   $\boldsymbol{\alpha} = (3/5, 4/5) \notin \mathcal{D}$).
4. **Explicit rational parameter examples of Theorem `\label{t:mp}`**:
   finite-partition and finite-range witnesses at $(1/2, 1/2)$, $(2/3, 1/2)$, $(2/3, 2/3)$,
   $(1/5, 3/5)$, and $(2/5, 1/5)$.

## Main declarations

- `Papers.arxiv_2406_18689.alphaDigit`, `Papers.arxiv_2406_18689.alphaRem`,
  `Papers.arxiv_2406_18689.alphaConvergent`.
- `Papers.arxiv_2406_18689.tendsto_alphaConvergent_of_mem_admissibleSet_ne_corner`,
  `Papers.arxiv_2406_18689.tendsto_alphaConvergent_of_rat_mem_admissibleSet`.
- `Papers.arxiv_2406_18689.lem_D_counterexample_at_excludedCorner`,
  `Papers.arxiv_2406_18689.lem_D_exterior_convergent_witness`.
- `Papers.arxiv_2406_18689.example_finitePartition_half_half`,
  `Papers.arxiv_2406_18689.example_finitePartition_two_thirds_half`,
  `Papers.arxiv_2406_18689.example_finitePartition_two_thirds_two_thirds`,
  `Papers.arxiv_2406_18689.example_finitePartition_one_fifth_three_fifths`,
  `Papers.arxiv_2406_18689.example_finitePartition_two_fifths_one_fifth`.

## Source correspondence

- `alphahurwitz_markov.tex`:
  - Section 4 (`\label{sec:alpha}`, Lemma `\label{lem:D}`): `alphaDigit`, `alphaRem`,
    `alphaConvergent`, `tendsto_alphaConvergent_of_mem_admissibleSet_ne_corner`,
    `lem_D_counterexample_at_excludedCorner`, `lem_D_exterior_convergent_witness`.
  - Section 5 (`\label{sec:markov}`, Theorem `\label{t:mp}`, Examples 5.1–5.2):
    `example_finitePartition_half_half`, `example_finitePartition_two_thirds_half`,
    `example_finitePartition_two_thirds_two_thirds`,
    `example_finitePartition_one_fifth_three_fifths`,
    `example_finitePartition_two_fifths_one_fifth`.

## Formalization Notes

See `README.md#formalization-notes` for the boundary behavior of Lemma 4.1
formalized in `lem_D_counterexample_at_excludedCorner` and `lem_D_exterior_convergent_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2406_18689

open AlphaHurwitzContFract Complex Filter Set

/-! ### $\boldsymbol{\alpha}$-Hurwitz digits, remainders, and convergents -/

/-- The $n$-th $\boldsymbol{\alpha}$-Hurwitz continued fraction digit $a_n \in \mathbb{Z}[i]$
(`a_0 = \lfloor z \rfloor_{\boldsymbol{\alpha}}`,
`a_n = \lfloor (T_{\boldsymbol{\alpha}}^{n-1}(z - a_0))^{-1} \rfloor_{\boldsymbol{\alpha}}`). -/
noncomputable def alphaDigit (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : GaussianInt :=
  AlphaHurwitzContFract.digit α z n

/-- The $n$-th $\boldsymbol{\alpha}$-Hurwitz remainder
$r_n = T_{\boldsymbol{\alpha}}^n(z - a_0)$. -/
noncomputable def alphaRem (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  AlphaHurwitzContFract.rem α z n

/-- The $n$-th convergent numerator $p_n \in \mathbb{Z}[i]$. -/
noncomputable def alphaConvNum (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : GaussianInt :=
  AlphaHurwitzContFract.convNum α z n

/-- The $n$-th convergent denominator $q_n \in \mathbb{Z}[i]$. -/
noncomputable def alphaConvDen (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : GaussianInt :=
  AlphaHurwitzContFract.convDen α z n

/-- The $n$-th convergent $p_n / q_n \in \mathbb{C}$ of the $\boldsymbol{\alpha}$-Hurwitz
continued fraction expansion of $z$. -/
noncomputable def alphaConvergent (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  AlphaHurwitzContFract.convergent α z n

theorem alphaDigit_def (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    alphaDigit α z n = AlphaHurwitzContFract.digit α z n := rfl

theorem alphaRem_def (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    alphaRem α z n = AlphaHurwitzContFract.rem α z n := rfl

theorem alphaConvergent_def (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    alphaConvergent α z n =
      ((alphaConvNum α z n : GaussianInt) : ℂ) / ((alphaConvDen α z n : GaussianInt) : ℂ) := rfl

/-! ### Convergence on $\mathcal{D} \setminus \{(1 - \sqrt{3}/2, 1/2)\}$ and
$\mathcal{D} \cap \mathbb{Q}^2$ -/

/-- **Sharp convergence theorem (`\label{lem:D}`, repaired)**: for every
$\boldsymbol{\alpha} \in \mathcal{D} \setminus \{(1 - \sqrt{3}/2, 1/2)\}$ and every
$z \in \mathbb{C}$ with infinite $\boldsymbol{\alpha}$-Hurwitz expansion
($r_n(\boldsymbol{\alpha}, z) \neq 0$ for all $n \in \mathbb{N}$), the convergents $p_n / q_n$
converge to $z$. -/
theorem tendsto_alphaConvergent_of_mem_admissibleSet_ne_corner {α : ℝ × ℝ}
    (hα : α ∈ admissibleDomain) (hne : α ≠ AlphaHurwitzContFract.excludedCorner)
    {z : ℂ} (hrem : ∀ n : ℕ, alphaRem α z n ≠ 0) :
    Tendsto (alphaConvergent α z) atTop (nhds z) := by
  have hnot_rat : ¬ GaussianInt.IsGaussianRational z := fun hrat ↦ by
    obtain ⟨n, hn⟩ := (AlphaHurwitzContFract.isGaussianRational_iff_exists_rem_eq_zero hα).mp hrat
    exact hrem n hn
  exact AlphaHurwitzContFract.tendsto_convergent_of_mem_admissibleSet hα hne hnot_rat

/-- **Convergence for all rational admissible parameters
$\boldsymbol{\alpha} \in \mathcal{D} \cap \mathbb{Q}^2$**:
since $1 - \sqrt{3}/2 \notin \mathbb{Q}$, every $\boldsymbol{\alpha} = (p/q, r/s) \in \mathcal{D}$
satisfies $\boldsymbol{\alpha} \neq (1 - \sqrt{3}/2, 1/2)$, so $p_n/q_n \to z$ for every $z$ with
non-terminating orbit. -/
theorem tendsto_alphaConvergent_of_rat_mem_admissibleSet {p q r s : ℕ}
    (hα : ((p : ℝ) / q, (r : ℝ) / s) ∈ admissibleDomain)
    {z : ℂ} (hrem : ∀ n : ℕ, alphaRem ((p : ℝ) / q, (r : ℝ) / s) z n ≠ 0) :
    Tendsto (alphaConvergent ((p : ℝ) / q, (r : ℝ) / s) z) atTop (nhds z) := by
  have hne : ((p : ℝ) / q, (r : ℝ) / s) ≠ AlphaHurwitzContFract.excludedCorner := by
    intro heq
    have hfst := congrArg Prod.fst heq
    rw [AlphaHurwitzContFract.excludedCorner_def] at hfst
    dsimp only at hfst
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hratR : ((2 - 2 * ((p : ℚ) / (q : ℚ)) : ℚ) : ℝ) ^ 2 = (3 : ℝ) := by
      push_cast; rw [hfst]; linarith
    have hrat : (2 - 2 * ((p : ℚ) / (q : ℚ)) : ℚ) ^ 2 = ((3 : ℕ) : ℚ) :=
      Rat.cast_injective (α := ℝ) (by push_cast; simpa using hratR)
    exact (Nat.prime_three.irrational_sqrt).ne_rat |2 - 2 * ((p : ℚ) / (q : ℚ))|
      (by
        have h3 : ((3 : ℕ) : ℝ) = ((2 - 2 * ((p : ℚ) / (q : ℚ)) : ℚ) : ℝ) ^ 2 := by
          simpa using hratR.symm
        rw [h3, Real.sqrt_sq_eq_abs, Rat.cast_abs])
  exact tendsto_alphaConvergent_of_mem_admissibleSet_ne_corner hα hne hrem

/-- **Finite exact evaluation across all of $\mathcal{D}$ (including `excludedCorner`)**:
for every $\boldsymbol{\alpha} \in \mathcal{D}$ and every Gaussian rational $z \in \mathbb{Q}(i)$,
the $\boldsymbol{\alpha}$-Hurwitz algorithm terminates at a minimal step $n_0$ with
$q_{n_0} \neq 0$ and $z = p_{n_0}/q_{n_0}$. -/
theorem eq_alphaConvergent_of_mem_admissibleSet_of_isGaussianRational {α : ℝ × ℝ}
    (hα : α ∈ admissibleDomain) {z : ℂ} (hz : GaussianInt.IsGaussianRational z) :
    ∃ n₀ : ℕ, (∀ k < n₀, alphaRem α z k ≠ 0) ∧ alphaRem α z n₀ = 0 ∧
      alphaConvDen α z n₀ ≠ 0 ∧ z = alphaConvergent α z n₀ :=
  AlphaHurwitzContFract.eq_convergent_of_mem_admissibleSet hα hz

/-! ### Boundary and exterior counterexamples for Lemma 4.1 -/

/-- **Boundary counterexample to the forward implication of Lemma `\label{lem:D}`**:
at $\boldsymbol{\alpha} = (1 - \sqrt{3}/2, 1/2) \in \mathcal{D}$, the point
$z_0 = -\sqrt{3}/2 - i/2 \in U_{\boldsymbol{\alpha}}$ has a non-terminating periodic orbit
($T_{\boldsymbol{\alpha}}^n(z_0) = z_0 \neq 0$ for all $n$), yet $q_{3k+2}(z_0) = 0$ for every
$k \in \mathbb{N}$ and neither the convergents $p_n/q_n$ nor the continued fraction evaluations
converge to $z_0$. -/
theorem lem_D_counterexample_at_excludedCorner :
    let α : ℝ × ℝ := AlphaHurwitzContFract.excludedCorner
    let z₀ : ℂ := ⟨-Real.sqrt 3 / 2, -1 / 2⟩
    α ∈ admissibleDomain ∧ z₀ ∈ alphaSquare α ∧
      (∀ n : ℕ, (alphaGaussMap α)^[n] z₀ ≠ 0) ∧
      (∀ k : ℕ, alphaConvDen α z₀ (3 * k + 2) = 0) ∧
      ¬ Tendsto (alphaConvergent α z₀) atTop (nhds z₀) := by
  intro α z₀
  obtain ⟨hz₀_mem, hrem, _, _, hq3, hnot_conv, _⟩ :=
    AlphaHurwitzContFract.excludedCorner_divergent_witness
  have hα_mem : α ∈ admissibleDomain := by
    dsimp only [α]
    rw [admissibleDomain_def, AlphaHurwitzContFract.mem_admissibleSet_iff,
      AlphaHurwitzContFract.excludedCorner_def]
    dsimp only
    have h1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  refine ⟨hα_mem, hz₀_mem.1, fun n ↦ ?_, hq3, hnot_conv⟩
  have hiter : (alphaGaussMap α)^[n] z₀ = z₀ := by
    rw [alphaGaussMap_def, ← AlphaHurwitzContFract.rem_of_mem_square hz₀_mem.1, hrem n]
  rw [hiter]
  exact AlphaHurwitzContFract.ne_zero_of_mem_irrationalSquare hz₀_mem

/-- **Exterior counterexample to the converse implication of Lemma `\label{lem:D}`**:
at $\boldsymbol{\alpha} = (3/5, 4/5) \notin \mathcal{D}$, every non-terminating orbit still
converges (`alphaConvergent α z n → z`). -/
theorem lem_D_exterior_convergent_witness :
    let α : ℝ × ℝ := (3 / 5, 4 / 5)
    α ∉ admissibleDomain ∧
      ∀ z : ℂ, (∀ n : ℕ, alphaRem α z n ≠ 0) →
        Tendsto (alphaConvergent α z) atTop (nhds z) := by
  intro α
  obtain ⟨hnot, _, _, hconv⟩ :=
    AlphaHurwitzContFract.three_fifths_four_fifths_contraction_witness
  exact ⟨hnot, fun z hrem ↦ (hconv z hrem).1⟩

/-! ### Explicit rational parameter examples of Theorem `\label{t:mp}` -/

/-- **Classical Hurwitz case $\boldsymbol{\alpha} = (1/2, 1/2)$**: $T_{(1/2, 1/2)}$ admits a
finite partition and satisfies the finite range condition. -/
theorem example_finitePartition_half_half :
    ∃ Ps : Finset (Set ℂ),
      AlphaHurwitzContFract.IsFinitePartition (1 / 2, 1 / 2) Ps ∧
        SatisfiesFiniteRangeCondition (1 / 2, 1 / 2) := by
  have hα : (((1 : ℕ) : ℝ) / (2 : ℕ), ((1 : ℕ) : ℝ) / (2 : ℕ)) ∈ admissibleDomain := by
    rw [mem_admissibleDomain_iff]; norm_num
  have heq : (((1 : ℕ) : ℝ) / (2 : ℕ), ((1 : ℕ) : ℝ) / (2 : ℕ)) = (1 / 2, 1 / 2) := by
    norm_num
  obtain ⟨Ps, hPs⟩ :=
    exists_isFinitePartition_of_rat_mem_admissibleSet (p := 1) (q := 2) (r := 1) (s := 2)
      (by norm_num) (by norm_num) hα
  have hfr :=
    satisfiesFiniteRangeCondition_of_rat_mem_admissibleSet (p := 1) (q := 2) (r := 1) (s := 2)
      (by norm_num) (by norm_num) hα
  rw [heq] at hPs hfr
  exact ⟨Ps, hPs, hfr⟩

/-- **Example $\boldsymbol{\alpha} = (2/3, 1/2)$**: $T_{(2/3, 1/2)}$ admits a finite partition and
satisfies the finite range condition. -/
theorem example_finitePartition_two_thirds_half :
    ∃ Ps : Finset (Set ℂ),
      AlphaHurwitzContFract.IsFinitePartition (2 / 3, 1 / 2) Ps ∧
        SatisfiesFiniteRangeCondition (2 / 3, 1 / 2) := by
  have hα : (((2 : ℕ) : ℝ) / (3 : ℕ), ((1 : ℕ) : ℝ) / (2 : ℕ)) ∈ admissibleDomain := by
    rw [mem_admissibleDomain_iff]; norm_num
  have heq : (((2 : ℕ) : ℝ) / (3 : ℕ), ((1 : ℕ) : ℝ) / (2 : ℕ)) = (2 / 3, 1 / 2) := by
    norm_num
  obtain ⟨Ps, hPs⟩ :=
    exists_isFinitePartition_of_rat_mem_admissibleSet (p := 2) (q := 3) (r := 1) (s := 2)
      (by norm_num) (by norm_num) hα
  have hfr :=
    satisfiesFiniteRangeCondition_of_rat_mem_admissibleSet (p := 2) (q := 3) (r := 1) (s := 2)
      (by norm_num) (by norm_num) hα
  rw [heq] at hPs hfr
  exact ⟨Ps, hPs, hfr⟩

/-- **Example $\boldsymbol{\alpha} = (2/3, 2/3)$**: $T_{(2/3, 2/3)}$ admits a finite partition and
satisfies the finite range condition. -/
theorem example_finitePartition_two_thirds_two_thirds :
    ∃ Ps : Finset (Set ℂ),
      AlphaHurwitzContFract.IsFinitePartition (2 / 3, 2 / 3) Ps ∧
        SatisfiesFiniteRangeCondition (2 / 3, 2 / 3) := by
  have hα : (((2 : ℕ) : ℝ) / (3 : ℕ), ((2 : ℕ) : ℝ) / (3 : ℕ)) ∈ admissibleDomain := by
    rw [mem_admissibleDomain_iff]; norm_num
  have heq : (((2 : ℕ) : ℝ) / (3 : ℕ), ((2 : ℕ) : ℝ) / (3 : ℕ)) = (2 / 3, 2 / 3) := by
    norm_num
  obtain ⟨Ps, hPs⟩ :=
    exists_isFinitePartition_of_rat_mem_admissibleSet (p := 2) (q := 3) (r := 2) (s := 3)
      (by norm_num) (by norm_num) hα
  have hfr :=
    satisfiesFiniteRangeCondition_of_rat_mem_admissibleSet (p := 2) (q := 3) (r := 2) (s := 3)
      (by norm_num) (by norm_num) hα
  rw [heq] at hPs hfr
  exact ⟨Ps, hPs, hfr⟩

/-- **Example $\boldsymbol{\alpha} = (1/5, 3/5)$**: $T_{(1/5, 3/5)}$ admits a finite partition and
satisfies the finite range condition. -/
theorem example_finitePartition_one_fifth_three_fifths :
    ∃ Ps : Finset (Set ℂ),
      AlphaHurwitzContFract.IsFinitePartition (1 / 5, 3 / 5) Ps ∧
        SatisfiesFiniteRangeCondition (1 / 5, 3 / 5) := by
  have hα : (((1 : ℕ) : ℝ) / (5 : ℕ), ((3 : ℕ) : ℝ) / (5 : ℕ)) ∈ admissibleDomain := by
    rw [mem_admissibleDomain_iff]; norm_num
  have heq : (((1 : ℕ) : ℝ) / (5 : ℕ), ((3 : ℕ) : ℝ) / (5 : ℕ)) = (1 / 5, 3 / 5) := by
    norm_num
  obtain ⟨Ps, hPs⟩ :=
    exists_isFinitePartition_of_rat_mem_admissibleSet (p := 1) (q := 5) (r := 3) (s := 5)
      (by norm_num) (by norm_num) hα
  have hfr :=
    satisfiesFiniteRangeCondition_of_rat_mem_admissibleSet (p := 1) (q := 5) (r := 3) (s := 5)
      (by norm_num) (by norm_num) hα
  rw [heq] at hPs hfr
  exact ⟨Ps, hPs, hfr⟩

/-- **Example $\boldsymbol{\alpha} = (2/5, 1/5)$ (Theorem 1.2 / Example 5.1)**: even though
$v = -3/5 - 4i/5 \in \partial U_{(2/5, 1/5)}$ satisfies $\|q_0\| = \|q_1\| = \|q_2\| = 1$ (violating
strict denominator growth), $\boldsymbol{\alpha} = (2/5, 1/5) \in \mathcal{D} \cap \mathbb{Q}^2$
nevertheless admits a finite partition and satisfies the finite range condition. -/
theorem example_finitePartition_two_fifths_one_fifth :
    ∃ Ps : Finset (Set ℂ),
      AlphaHurwitzContFract.IsFinitePartition (2 / 5, 1 / 5) Ps ∧
        SatisfiesFiniteRangeCondition (2 / 5, 1 / 5) := by
  have hα : (((2 : ℕ) : ℝ) / (5 : ℕ), ((1 : ℕ) : ℝ) / (5 : ℕ)) ∈ admissibleDomain := by
    rw [mem_admissibleDomain_iff]; norm_num
  have heq : (((2 : ℕ) : ℝ) / (5 : ℕ), ((1 : ℕ) : ℝ) / (5 : ℕ)) = (2 / 5, 1 / 5) := by
    norm_num
  obtain ⟨Ps, hPs⟩ :=
    exists_isFinitePartition_of_rat_mem_admissibleSet (p := 2) (q := 5) (r := 1) (s := 5)
      (by norm_num) (by norm_num) hα
  have hfr :=
    satisfiesFiniteRangeCondition_of_rat_mem_admissibleSet (p := 2) (q := 5) (r := 1) (s := 5)
      (by norm_num) (by norm_num) hα
  rw [heq] at hPs hfr
  exact ⟨Ps, hPs, hfr⟩

end Papers.arxiv_2406_18689
