module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "On the restriction to
   unitarity for rational approximations to the exponential function", arXiv:2410.06903v1,
   https://arxiv.org/abs/2410.06903v1. Original paper copyright (c) 2024 Tobias Jawecki, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06903.Asymptotics
public import Papers.arxiv_2410_06903.UnitaryEquioscillation
public import Papers.arxiv_2410_06903.ValleePoussin

/-!
# Main Results on Unitary Restriction for Rational Approximations to the Exponential

Main theorems and corollaries of Tobias Jawecki, *On the restriction to unitarity for rational
approximations to the exponential function* (`arXiv:2410.06903v1`), formalized under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2410_06903.unitaryError_div_two_le_chebyshevError_of_lt`: sub-threshold lower
  bound $E_{n,\omega}^u / 2 \le E_{n,\omega}^c$ for $\omega \in (0, (n + 1)\pi)$ via unitary phase
  equioscillation and the de la Vallée Poussin-type bound.
* `Papers.arxiv_2410_06903.unitaryError_div_two_le_chebyshevError_lt`: two-sided uniform error
  inequality $E_{n,\omega}^u / 2 \le E_{n,\omega}^c < E_{n,\omega}^u$ for all $\omega > 0$.
* `Papers.arxiv_2410_06903.theorem_one_error_inequalities`: full two-sided error bounds,
  large-frequency characterization ($\omega \ge (n + 1)\pi$), and zero-frequency exactness
  ($\omega = 0$).
* `Papers.arxiv_2410_06903.not_mem_unitaryApproxClass_of_isChebyshevApproximant`,
  `Papers.arxiv_2410_06903.not_isChebyshevApproximant_of_mem_unitaryApproxClass`,
  `Papers.arxiv_2410_06903.disjoint_isChebyshevApproximant_isUnitaryBestApproximant`:
  non-unitarity of Chebyshev approximants and disjointness from unitary best approximants for
  every $\omega > 0$.
* `Papers.arxiv_2410_06903.proposition_two_asymptotic_error`: small-frequency $\omega \to 0^+$
  (and $\omega \to 0$ on $\omega \ge 0$) asymptotic error
  $E_{n,\omega}^u, E_{n,\omega}^c = \frac{2^{-2n}(n!)^2}{(2n)!(2n+1)!}\omega^{2n+1} +
  \mathcal{O}(\omega^{2n+2})$.
* `Papers.arxiv_2410_06903.nonvacuity_higher_degree_rational_and_unitary`: concrete higher-degree
  ($n = 1$) joint satisfiability and non-degeneracy witness.

## Source correspondence

`unitarityrestriction.tex`:
* Section 1 (abstract & lines 29–84): non-unitarity of Chebyshev approximants
  (`not_mem_unitaryApproxClass_of_isChebyshevApproximant`,
  `not_isChebyshevApproximant_of_mem_unitaryApproxClass`,
  `disjoint_isChebyshevApproximant_isUnitaryBestApproximant`).
* Section 2, Theorem 1 (`\label{thm:errinequals}`, `\label{eq:inequalityerrors}`, lines 90–100)
  and Section 3, Proof of Theorem 1 (lines 359–374):
  `unitaryError_div_two_le_chebyshevError_of_lt`, `unitaryError_div_two_le_chebyshevError_lt_of_lt`,
  `unitaryError_div_two_le_chebyshevError_lt_of_ge`, `unitaryError_div_two_le_chebyshevError_lt`,
  `theorem_one_error_inequalities`.
* Section 2, Proposition 2 (`\label{prop:asymerr}`, `\label{eq:asymerr}`, lines 105–126):
  `proposition_two_asymptotic_error`.
-/

public section

open scoped Polynomial Topology

namespace Papers.arxiv_2410_06903

/-! ### Theorem 1: Two-sided error inequality -/

/-- Sub-threshold lower bound $E_{n,\omega}^u / 2 \le E_{n,\omega}^c$ for
$\omega \in (0, (n + 1)\pi)$, deduced from the equioscillation and interpolation properties of the
unitary best approximant together with the de la Vallée Poussin-type lower bound. -/
theorem unitaryError_div_two_le_chebyshevError_of_lt (n : ℕ) {ω : ℝ}
    (hω0 : 0 < ω) (hω : ω < ((n : ℝ) + 1) * Real.pi) :
    unitaryError n ω / 2 ≤ chebyshevError n ω := by
  obtain ⟨r, hr⟩ := exists_isUnitaryBestApproximant n ω
  obtain ⟨hr_mem, hr_opt⟩ := isUnitaryBestApproximant_iff.mp hr
  obtain ⟨_, _, _, η, x, _, _, _, _, _, _, _, _, _, _, _, hη0, hηlast, _, hη_err,
    _, _, hx_ioo, _, hx_interp, _⟩ :=
    exists_equioscillation_of_isUnitaryBestApproximant n hω0 hω hr
  have hle := half_mul_le_chebyshevError_of_imag_equioscillation (Nat.zero_le n)
    (unitaryApproxClass_subset_ratApproxClass n hr_mem)
    (isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass hr_mem)
    hx_interp hη0.symm.le hηlast.le hx_ioo
    (fun j ↦ (hη_err j).trans hr_opt.symm)
  rw [hr_opt] at hle
  linarith

/-- Two-sided uniform error inequality $E_{n,\omega}^u / 2 \le E_{n,\omega}^c < E_{n,\omega}^u$ in
the sub-threshold regime $\omega \in (0, (n + 1)\pi)$. -/
theorem unitaryError_div_two_le_chebyshevError_lt_of_lt (n : ℕ) {ω : ℝ}
    (hω0 : 0 < ω) (hω : ω < ((n : ℝ) + 1) * Real.pi) :
    unitaryError n ω / 2 ≤ chebyshevError n ω ∧ chebyshevError n ω < unitaryError n ω :=
  ⟨unitaryError_div_two_le_chebyshevError_of_lt n hω0 hω,
    chebyshevError_lt_unitaryError_of_lt n hω0 hω⟩

/-- Two-sided uniform error inequality $E_{n,\omega}^u / 2 \le E_{n,\omega}^c < E_{n,\omega}^u$ in
the large-frequency regime $\omega \ge (n + 1)\pi$, where $E_{n,\omega}^c = 1$ and
$E_{n,\omega}^u = 2$. -/
theorem unitaryError_div_two_le_chebyshevError_lt_of_ge (n : ℕ) {ω : ℝ}
    (hω : ((n : ℝ) + 1) * Real.pi ≤ ω) :
    unitaryError n ω / 2 ≤ chebyshevError n ω ∧ chebyshevError n ω < unitaryError n ω := by
  rw [chebyshevError_eq_one_of_ge n hω, unitaryError_eq_two_of_ge n hω]
  norm_num

/-- Two-sided uniform error inequality $E_{n,\omega}^u / 2 \le E_{n,\omega}^c < E_{n,\omega}^u$ for
every degree $n \in \mathbb{N}$ and every frequency $\omega > 0$. -/
theorem unitaryError_div_two_le_chebyshevError_lt (n : ℕ) {ω : ℝ} (hω : 0 < ω) :
    unitaryError n ω / 2 ≤ chebyshevError n ω ∧ chebyshevError n ω < unitaryError n ω := by
  rcases lt_or_ge ω (((n : ℝ) + 1) * Real.pi) with hlt | hge
  · exact unitaryError_div_two_le_chebyshevError_lt_of_lt n hω hlt
  · exact unitaryError_div_two_le_chebyshevError_lt_of_ge n hge

/-- Complete characterization of Chebyshev and unitary rational best approximation errors across all
three frequency regimes ($\omega > 0$, $\omega \ge (n + 1)\pi$, and $\omega = 0$). -/
theorem theorem_one_error_inequalities (n : ℕ) :
    (∀ {ω : ℝ}, 0 < ω →
      unitaryError n ω / 2 ≤ chebyshevError n ω ∧ chebyshevError n ω < unitaryError n ω) ∧
    (∀ {ω : ℝ}, ((n : ℝ) + 1) * Real.pi ≤ ω →
      chebyshevError n ω = 1 ∧ IsChebyshevApproximant n ω 0 ∧
      unitaryError n ω = 2 ∧
      ∀ r : RatFunc ℂ, IsUnitaryBestApproximant n ω r ↔ r ∈ unitaryApproxClass n) ∧
    (chebyshevError n 0 = 0 ∧ unitaryError n 0 = 0 ∧
      (∀ r : RatFunc ℂ, IsChebyshevApproximant n 0 r ↔ r = 1) ∧
      (∀ r : RatFunc ℂ, IsUnitaryBestApproximant n 0 r ↔ r = 1)) :=
  ⟨fun hω ↦ unitaryError_div_two_le_chebyshevError_lt n hω,
   fun hω ↦ ⟨chebyshevError_eq_one_of_ge n hω, isChebyshevApproximant_zero_of_ge n hω,
     unitaryError_eq_two_of_ge n hω, fun _ ↦ isUnitaryBestApproximant_iff_mem_of_ge hω⟩,
   ⟨chebyshevError_zero n, unitaryError_zero n,
     fun _ ↦ isChebyshevApproximant_zero_iff, fun _ ↦ isUnitaryBestApproximant_zero_iff⟩⟩

/-! ### Non-unitarity of Chebyshev approximants for all $\omega > 0$ -/

/-- For every degree $n \in \mathbb{N}$ and every frequency $\omega > 0$, no unitary rational
function $r \in \mathcal{U}_n$ is a Chebyshev best approximant to $\mathrm{e}^{\omega z}$ on
$\mathrm{i}[-1, 1]$. -/
theorem not_isChebyshevApproximant_of_mem_unitaryApproxClass {n : ℕ} {ω : ℝ}
    (hω : 0 < ω) {r : RatFunc ℂ} (hr : r ∈ unitaryApproxClass n) :
    ¬ IsChebyshevApproximant n ω r := by
  intro hc
  have hlt := (unitaryError_div_two_le_chebyshevError_lt n hω).2
  have hle : unitaryError n ω ≤ chebyshevError n ω := by
    rw [← (isChebyshevApproximant_iff.mp hc).2.2]
    exact unitaryError_le_of_mem hr
  linarith

/-- For every degree $n \in \mathbb{N}$ and every frequency $\omega > 0$, no Chebyshev best
approximant to $\mathrm{e}^{\omega z}$ on $\mathrm{i}[-1, 1]$ is unitary. -/
theorem not_mem_unitaryApproxClass_of_isChebyshevApproximant {n : ℕ} {ω : ℝ}
    (hω : 0 < ω) {r : RatFunc ℂ} (hc : IsChebyshevApproximant n ω r) :
    r ∉ unitaryApproxClass n :=
  fun hr ↦ not_isChebyshevApproximant_of_mem_unitaryApproxClass hω hr hc

/-- For every degree $n \in \mathbb{N}$ and every frequency $\omega > 0$, the sets of Chebyshev
best approximants and unitary best approximants are disjoint. -/
theorem disjoint_isChebyshevApproximant_isUnitaryBestApproximant {n : ℕ} {ω : ℝ}
    (hω : 0 < ω) (r : RatFunc ℂ) :
    ¬ (IsChebyshevApproximant n ω r ∧ IsUnitaryBestApproximant n ω r) := by
  rintro ⟨hc, hu⟩
  exact not_mem_unitaryApproxClass_of_isChebyshevApproximant hω hc
    (isUnitaryBestApproximant_iff.mp hu).1

/-! ### Proposition 2: Small-frequency $\omega \to 0$ asymptotic error -/

private lemma chebyshevError_sub_asymp_isBigO_nhdsGE (n : ℕ) :
    (fun ω : ℝ ↦ chebyshevError n ω - asympErrorCoeff n * ω ^ (2 * n + 1))
      =O[𝓝[≥] (0 : ℝ)] (fun ω : ℝ ↦ ω ^ (2 * n + 2)) := by
  rw [Asymptotics.isBigO_iff]
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (chebyshevError_sub_asymp_isBigO n)
  refine ⟨C, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hC),
    self_mem_nhdsWithin] with ω hω_gt hω_ge
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ ω from hω_ge) with rfl | hω_pos
  · simp [chebyshevError_zero]
  · exact hω_gt hω_pos

private lemma unitaryError_sub_asymp_isBigO_nhdsGE (n : ℕ) :
    (fun ω : ℝ ↦ unitaryError n ω - asympErrorCoeff n * ω ^ (2 * n + 1))
      =O[𝓝[≥] (0 : ℝ)] (fun ω : ℝ ↦ ω ^ (2 * n + 2)) := by
  rw [Asymptotics.isBigO_iff]
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (unitaryError_sub_asymp_isBigO n)
  refine ⟨C, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hC),
    self_mem_nhdsWithin] with ω hω_gt hω_ge
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ ω from hω_ge) with rfl | hω_pos
  · simp [unitaryError_zero]
  · exact hω_gt hω_pos

/-- Small-frequency asymptotic behavior ($\omega \to 0$ with $\omega \ge 0$, and $\omega \to 0^+$)
of both $E_{n,\omega}^u$ and $E_{n,\omega}^c$, together with the closed-form leading coefficient
$\frac{2^{-2n}(n!)^2}{(2n)!(2n+1)!}$. -/
theorem proposition_two_asymptotic_error (n : ℕ) :
    asympErrorCoeff n =
      (2 : ℝ) ^ (-(2 * (n : ℤ))) * ((n.factorial : ℝ) ^ 2) /
        (((2 * n).factorial : ℝ) * ((2 * n + 1).factorial : ℝ)) ∧
    ((fun ω : ℝ ↦ unitaryError n ω - asympErrorCoeff n * ω ^ (2 * n + 1))
      =O[𝓝[≥] (0 : ℝ)] (fun ω : ℝ ↦ ω ^ (2 * n + 2))) ∧
    ((fun ω : ℝ ↦ chebyshevError n ω - asympErrorCoeff n * ω ^ (2 * n + 1))
      =O[𝓝[≥] (0 : ℝ)] (fun ω : ℝ ↦ ω ^ (2 * n + 2))) ∧
    Filter.Tendsto (fun ω : ℝ ↦ unitaryError n ω / ω ^ (2 * n + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (asympErrorCoeff n)) ∧
    Filter.Tendsto (fun ω : ℝ ↦ chebyshevError n ω / ω ^ (2 * n + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (asympErrorCoeff n)) :=
  ⟨asympErrorCoeff_eq_zpow n,
   unitaryError_sub_asymp_isBigO_nhdsGE n,
   chebyshevError_sub_asymp_isBigO_nhdsGE n,
   tendsto_unitaryError_div_pow n,
   tendsto_chebyshevError_div_pow n⟩

/-! ### Higher-degree non-vacuity and non-degeneracy witness -/

/-- Non-vacuity and non-degeneracy check at degree $n = 1$ and frequency $\omega = 1 \in (0, 2\pi)$:
exhibits an explicit non-constant unitary rational function in
$\mathcal{U}_1 \setminus \mathcal{R}_0$, jointly satisfies all hypotheses of the main error
inequality and uniqueness theorems, and verifies
$0 < E_{1,1}^u / 2 \le E_{1,1}^c < E_{1,1}^u < 2$. -/
theorem nonvacuity_higher_degree_rational_and_unitary :
    let p : ℂ[X] := 1 - Polynomial.C ((1 / 2 : ℝ) : ℂ) * Polynomial.X
    let r : RatFunc ℂ :=
      algebraMap ℂ[X] (RatFunc ℂ) (paraConj p) / algebraMap ℂ[X] (RatFunc ℂ) p
    r ∈ unitaryApproxClass 1 ∧
      r ∈ ratApproxClass 1 ∧
      r ∉ ratApproxClass 0 ∧
      0 < unitaryError 1 1 / 2 ∧
      unitaryError 1 1 / 2 ≤ chebyshevError 1 1 ∧
      chebyshevError 1 1 < unitaryError 1 1 ∧
      unitaryError 1 1 < 2 ∧
      (∃! ru : RatFunc ℂ, IsUnitaryBestApproximant 1 1 ru) ∧
      (∃ rc : RatFunc ℂ, IsChebyshevApproximant 1 1 rc) := by
  dsimp only
  set p : ℂ[X] := 1 - Polynomial.C ((1 / 2 : ℝ) : ℂ) * Polynomial.X
  set r : RatFunc ℂ :=
    algebraMap ℂ[X] (RatFunc ℂ) (paraConj p) / algebraMap ℂ[X] (RatFunc ℂ) p
  have hp_deg : p.natDegree = 1 := by
    dsimp only [p]
    have h1 : (Polynomial.C ((1 / 2 : ℝ) : ℂ) * Polynomial.X).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
    have hlt : (1 : ℂ[X]).natDegree <
        (-(Polynomial.C ((1 / 2 : ℝ) : ℂ) * Polynomial.X)).natDegree := by
      rw [Polynomial.natDegree_neg, h1, Polynomial.natDegree_one]
      exact Nat.zero_lt_one
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
      Polynomial.natDegree_neg, h1]
  have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  have hr_u : r ∈ unitaryApproxClass 1 :=
    paraConj_div_mem_unitaryApproxClass (by omega) hp0
  have hr_not0 : r ∉ ratApproxClass 0 := by
    intro hr0
    obtain ⟨c, hc⟩ := mem_ratApproxClass_zero_iff.mp hr0
    have hev0 := congrArg (ratEval · 0) hc
    have hev1 := congrArg (ratEval · 1) hc
    have hp_eval0 : p.eval 0 = 1 := by simp [p]
    have hp_eval1 : p.eval 1 = (1 / 2 : ℂ) := by simp [p]; norm_num
    have hpd_eval0 : (paraConj p).eval 0 = 1 := by simp [p]
    have hpd_eval1 : (paraConj p).eval 1 = (3 / 2 : ℂ) := by simp [p]; norm_num
    rw [ratEval_div_algebraMap_of_eval_ne_zero (by rw [hp_eval0]; norm_num),
      hpd_eval0, hp_eval0, div_one, ratEval_C] at hev0
    rw [ratEval_div_algebraMap_of_eval_ne_zero (by rw [hp_eval1]; norm_num),
      hpd_eval1, hp_eval1, ratEval_C] at hev1
    rw [← hev0] at hev1
    norm_num at hev1
  have hω0 : (0 : ℝ) < 1 := zero_lt_one
  have hωlt : (1 : ℝ) < (((1 : ℕ) : ℝ) + 1) * Real.pi := by
    have := Real.two_le_pi
    push_cast
    linarith
  have hineq := unitaryError_div_two_le_chebyshevError_lt 1 hω0
  exact ⟨hr_u, unitaryApproxClass_subset_ratApproxClass 1 hr_u, hr_not0,
    half_pos (unitaryError_pos_of_pos 1 hω0), hineq.1, hineq.2,
    unitaryError_lt_two_of_lt 1 hω0 hωlt,
    existsUnique_isUnitaryBestApproximant_of_lt 1 hω0 hωlt,
    exists_isChebyshevApproximant 1 1⟩

end Papers.arxiv_2410_06903
