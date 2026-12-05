module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Götz, Tyll Krüger, Karol
   Niedzielewski, Radomir Pestow, Moritz Schäfer, Jan Schneider, "Chaos in opinion-driven
   disease dynamics", arXiv:2410.08030 (v1), https://arxiv.org/abs/2410.08030, DOI:
   https://doi.org/10.3390/e26040298. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2410_08030.Models
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-!
# Equilibria and Linear Stability in Opinion and Coupled Opinion–Epidemic Systems

Formalizes the equilibrium and stability analyses from Sections 2.2 and 2.5 of
Götz et al., *Chaos in opinion-driven disease dynamics* (`arXiv:2410.08030v1`).

## Main declarations

- `Papers.«arxiv-2410.08030».twoStateQVoterRhs_zero`, `twoStateQVoterRhs_one`,
  `twoStateQVoterRhs_half`: the three equilibria $v = 0$, $v = 1$, $v = 1/2$ of the
  two-state $q$-voter ODE `\eqref{eq:qvotersimple}`.
- `Papers.«arxiv-2410.08030».deriv_twoStateQVoterRhs_zero`,
  `deriv_twoStateQVoterRhs_one`, `deriv_twoStateQVoterRhs_half`: exact linearization
  derivatives $f'(0) = f'(1) = -\alpha < 0$ and $f'(1/2) = (q - 1)\alpha (1/2)^{q-1} > 0$.
- `Papers.«arxiv-2410.08030».IsDiscEquilibrium`: stationary states of the discretized
  coupled opinion–epidemic ODE system `\eqref{eq:epi-opi-disc}`.
- `Papers.«arxiv-2410.08030».discInfectedRhs_eq_zero_iff`: infected equilibrium relation
  $z_i = \frac{\beta_i u_i Z}{\beta_i Z + \gamma}$.
- `Papers.«arxiv-2410.08030».discEquilibrium_beta_const_of_two_opinions`: proof that in the
  simplified setting ($\rho_h \equiv 1$, $\epsilon = 0$), any non-trivial equilibrium supported
  on at least two opinions forces $\beta_0 = \beta_1$ (opinion-independent transmission).
- `Papers.«arxiv-2410.08030».discEquilibrium_endemic_Z`,
  `discEquilibrium_endemic_of_eps_zero`: characterization of the endemic equilibrium
  $Z = 1 - \gamma / \beta$ and threshold condition $\mathcal{R}_0 = \beta / \gamma > 1$.
- `Papers.«arxiv-2410.08030».polarizedEquilibrium_counterexample`: counterexample showing
  that single-opinion concentrated equilibria ($u = \delta_{i_0}$) exist even when
  $\beta_0 \neq \beta_1$.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2410.08030v1`), Section 2.2
  (`\label{eq:qvotersimple}`) and Section 2.5 (stationary solution analysis for $\rho_h \equiv 1$,
  $\epsilon = 0$).

## Formalization notes

In Section 2.5 (`main_arxiv.tex`), dividing $u_i^2 \sum_k z_k u_k = u_i z_i \sum_k u_k^2$
by $u_i^2$ requires $u_i \neq 0$, and concluding $\beta_0 = \beta_1$ requires at least two
distinct opinions $i \neq j$ with $u_i > 0$ and $u_j > 0$. Single-opinion Dirac states
$u = \delta_{i_0}$ yield valid stationary solutions even when $\beta_0 \neq \beta_1$; see
`polarizedEquilibrium_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2410_08030

/-! ### Section 2.2: Equilibria and Stability of the Two-State $q$-Voter Model -/

/-- $v = 0$ is an equilibrium of `\eqref{eq:qvotersimple}` for every $q \ge 1$. -/
@[simp]
theorem twoStateQVoterRhs_zero (α : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    twoStateQVoterRhs α q 0 = 0 := by
  have hq0 : q ≠ 0 := by omega
  simp [twoStateQVoterRhs, zero_pow hq0]

/-- $v = 1$ is an equilibrium of `\eqref{eq:qvotersimple}` for every $q \ge 1$. -/
@[simp]
theorem twoStateQVoterRhs_one (α : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    twoStateQVoterRhs α q 1 = 0 := by
  have hq0 : q ≠ 0 := by omega
  simp [twoStateQVoterRhs, zero_pow hq0]

/-- $v = 1/2$ is an equilibrium of `\eqref{eq:qvotersimple}` for every $q$. -/
theorem twoStateQVoterRhs_half (α : ℝ) (q : ℕ) :
    twoStateQVoterRhs α q (1 / 2) = 0 := by
  simp only [twoStateQVoterRhs]
  norm_num

@[simp]
theorem twoStateQVoterRhs_inv_two (α : ℝ) (q : ℕ) :
    twoStateQVoterRhs α q 2⁻¹ = 0 := by
  simpa using twoStateQVoterRhs_half α q

/-- Exact derivative formula for the two-state $q$-voter right-hand side
$f(v) = \alpha[(1 - v) v^q - v (1 - v)^q]$. -/
theorem hasDerivAt_twoStateQVoterRhs (α : ℝ) (q : ℕ) (v : ℝ) :
    HasDerivAt (twoStateQVoterRhs α q)
      (α * (-v ^ q + (q : ℝ) * (1 - v) * v ^ (q - 1) -
        (1 - v) ^ q + (q : ℝ) * v * (1 - v) ^ (q - 1))) v := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) v := by
    simpa using (hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id v)
  have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ q) ((q : ℝ) * v ^ (q - 1)) v := by
    convert (hasDerivAt_id v).fun_pow q using 1 <;> simp
  have hd3 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ q)
      ((q : ℝ) * (1 - v) ^ (q - 1) * (-1)) v := by
    convert hd1.fun_pow q using 1
  have hterm1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * x ^ q)
      ((-1) * v ^ q + (1 - v) * ((q : ℝ) * v ^ (q - 1))) v :=
    hd1.fun_mul hd2
  have hterm2 : HasDerivAt (fun x : ℝ ↦ x * (1 - x) ^ q)
      (1 * (1 - v) ^ q + v * ((q : ℝ) * (1 - v) ^ (q - 1) * (-1))) v :=
    (hasDerivAt_id v).fun_mul hd3
  have hdiff := (hterm1.fun_sub hterm2).const_mul α
  unfold twoStateQVoterRhs
  convert hdiff using 1
  ring

/-- At the polarized equilibrium $v = 0$, $f'(0) = -\alpha$ for $q \ge 2$ (Section 2.2). -/
theorem deriv_twoStateQVoterRhs_zero (α : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    deriv (twoStateQVoterRhs α q) 0 = -α := by
  have hq0 : q ≠ 0 := by omega
  have hqm1 : q - 1 ≠ 0 := by omega
  rw [(hasDerivAt_twoStateQVoterRhs α q 0).deriv]
  simp [zero_pow hq0, zero_pow hqm1]

/-- For $\alpha > 0$ and $q \ge 2$, $f'(0) < 0$ (local asymptotic stability of $v = 0$). -/
theorem deriv_twoStateQVoterRhs_zero_neg {α : ℝ} (hα : 0 < α) {q : ℕ} (hq : 2 ≤ q) :
    deriv (twoStateQVoterRhs α q) 0 < 0 := by
  rw [deriv_twoStateQVoterRhs_zero α hq]
  linarith

/-- At the polarized equilibrium $v = 1$, $f'(1) = -\alpha$ for $q \ge 2$ (Section 2.2). -/
theorem deriv_twoStateQVoterRhs_one (α : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    deriv (twoStateQVoterRhs α q) 1 = -α := by
  have hq0 : q ≠ 0 := by omega
  have hqm1 : q - 1 ≠ 0 := by omega
  rw [(hasDerivAt_twoStateQVoterRhs α q 1).deriv]
  simp [zero_pow hq0, zero_pow hqm1]

/-- For $\alpha > 0$ and $q \ge 2$, $f'(1) < 0$ (local asymptotic stability of $v = 1$). -/
theorem deriv_twoStateQVoterRhs_one_neg {α : ℝ} (hα : 0 < α) {q : ℕ} (hq : 2 ≤ q) :
    deriv (twoStateQVoterRhs α q) 1 < 0 := by
  rw [deriv_twoStateQVoterRhs_one α hq]
  linarith

/-- At the balanced equilibrium $v = 1/2$, $f'(1/2) = (q - 1)\alpha (1/2)^{q-1}$ for
$q \ge 1$ (Section 2.2). -/
theorem deriv_twoStateQVoterRhs_half (α : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    deriv (twoStateQVoterRhs α q) (1 / 2) = ((q : ℝ) - 1) * α * (1 / 2 : ℝ) ^ (q - 1) := by
  rcases q with _ | m
  · omega
  · rw [(hasDerivAt_twoStateQVoterRhs α (m + 1) (1 / 2)).deriv]
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, pow_succ]
    norm_num
    ring

/-- For $\alpha > 0$ and $q \ge 2$, $f'(1/2) > 0$ (local instability of the balanced
equilibrium $v = 1/2$). -/
theorem deriv_twoStateQVoterRhs_half_pos {α : ℝ} (hα : 0 < α) {q : ℕ} (hq : 2 ≤ q) :
    0 < deriv (twoStateQVoterRhs α q) (1 / 2) := by
  rw [deriv_twoStateQVoterRhs_half α (by omega)]
  have hq2 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (q - 1) := pow_pos (by norm_num) _
  exact mul_pos (mul_pos (sub_pos.mpr hq2) hα) hpow

/-! ### Section 2.5: Stationary Solutions of the Simplified Discretized Coupled System -/

/-- A pair $(z, u) \in (\mathbb{R}^n)^2$ is a stationary solution (equilibrium) of the
discretized coupled opinion–epidemic system `\eqref{eq:epi-opi-disc}` if both right-hand
sides vanish for all $i \in \mathrm{Fin}\, n$. -/
def IsDiscEquilibrium {n : ℕ} (a ε β₀ β₁ γ : ℝ) (ρ : ℝ → ℝ) (z u : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, discInfectedRhs β₀ β₁ γ z u i = 0) ∧
  (∀ i : Fin n, discOpinionRhs a ε ρ z u i = 0)

/-- Characterization of infected equilibria in Section 2.5:
when $\beta_i Z + \gamma \neq 0$, $z_i' = 0$ holds if and only if
$z_i = \frac{\beta_i u_i Z}{\beta_i Z + \gamma}$. -/
theorem discInfectedRhs_eq_zero_iff {n : ℕ} {β₀ β₁ γ : ℝ} {z u : Fin n → ℝ} (i : Fin n)
    (hdenom : linearTransmission β₀ β₁ (gridOpinion n i) * discTotalInfected z + γ ≠ 0) :
    discInfectedRhs β₀ β₁ γ z u i = 0 ↔
      z i = linearTransmission β₀ β₁ (gridOpinion n i) * u i * discTotalInfected z /
        (linearTransmission β₀ β₁ (gridOpinion n i) * discTotalInfected z + γ) := by
  simp only [discInfectedRhs]
  rw [eq_div_iff hdenom]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Equilibrium balance equation for opinion groups $u_i$ in the simplified setting
$\rho_h \equiv 1$ and $\epsilon = 0$ (Section 2.5):
when $a \neq 0$ and $Z \neq 0$, $u_i' = 0$ yields
$u_i^2 \sum_k z_k u_k = u_i z_i \sum_k u_k^2$. -/
theorem discOpinionRhs_eq_zero_balance {n : ℕ} {a : ℝ} (ha : a ≠ 0)
    {z u : Fin n → ℝ} (hZ : discTotalInfected z ≠ 0) (i : Fin n)
    (h : discOpinionRhs a 0 (fun _ ↦ 1) z u i = 0) :
    (u i) ^ 2 * (∑ k, z k * u k) = u i * z i * (∑ k, (u k) ^ 2) := by
  simp only [discOpinionRhs, scaledBCKernel, mul_one, add_zero, one_div] at h
  rw [mul_eq_zero, inv_eq_zero] at h
  rcases h with hZ0 | h0
  · exact absurd hZ0 hZ
  · rw [sub_eq_zero] at h0
    have h1 : a * ((u i) ^ 2 * ∑ k, z k * u k) = a * (u i * z i * ∑ k, (u k) ^ 2) := by
      calc
        a * ((u i) ^ 2 * ∑ k, z k * u k) = (a * (u i) ^ 2) * ∑ k, z k * u k := by ring
        _ = u i * z i * ∑ k, a * (u k) ^ 2 := h0
        _ = a * (u i * z i * ∑ k, (u k) ^ 2) := by
          rw [← Finset.mul_sum]
          ring
    exact mul_left_cancel₀ ha h1

/-- Substituting $z_k = \frac{\beta_k u_k Z}{\beta_k Z + \gamma}$ into the opinion equilibrium
balance equation shows that for every active opinion $i$ ($u_i \neq 0$), the ratio
$\frac{\beta_i}{\beta_i Z + \gamma}$ equals the $u^2$-weighted average of
$\frac{\beta_k}{\beta_k Z + \gamma}$ (Section 2.5). -/
theorem discEquilibrium_beta_ratio_const {n : ℕ} {a β₀ β₁ γ : ℝ} (ha : a ≠ 0)
    (hγ : 0 < γ) (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    {z u : Fin n → ℝ} (hZ : 0 < discTotalInfected z)
    (heq : IsDiscEquilibrium a 0 β₀ β₁ γ (fun _ ↦ 1) z u)
    {i : Fin n} (hui : u i ≠ 0) :
    let β := fun k : Fin n ↦ linearTransmission β₀ β₁ (gridOpinion n k)
    let Z := discTotalInfected z
    β i / (β i * Z + γ) =
      (∑ k, β k * (u k) ^ 2 / (β k * Z + γ)) / (∑ k, (u k) ^ 2) := by
  intro β Z
  have hn_pos : 0 < n := Fin.pos i
  have hβ_nonneg : ∀ k : Fin n, 0 ≤ β k := by
    intro k
    have hk := gridOpinion_mem_Ioo hn_pos k
    have h1 : β k = (1 - gridOpinion n k) * β₀ + gridOpinion n k * β₁ := by
      simp only [β, linearTransmission]
      ring
    rw [h1]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hk.2.le) hβ₀) (mul_nonneg hk.1.le hβ₁)
  have hdenom_pos : ∀ k : Fin n, 0 < β k * Z + γ :=
    fun k ↦ add_pos_of_nonneg_of_pos (mul_nonneg (hβ_nonneg k) hZ.le) hγ
  have hz_eq : ∀ k : Fin n, z k = β k * u k * Z / (β k * Z + γ) :=
    fun k ↦ (discInfectedRhs_eq_zero_iff k (hdenom_pos k).ne').mp (heq.1 k)
  have hbal := discOpinionRhs_eq_zero_balance ha hZ.ne' i (heq.2 i)
  have hsum_u2_pos : 0 < ∑ k, (u k) ^ 2 := by
    refine Finset.sum_pos' (fun k _ ↦ sq_nonneg (u k)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hui⟩
  have h_lhs : ∑ k, z k * u k = Z * ∑ k, β k * (u k) ^ 2 / (β k * Z + γ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hz_eq k]
    ring
  have h_rhs : u i * z i = (u i) ^ 2 * Z * (β i / (β i * Z + γ)) := by
    rw [hz_eq i]
    ring
  rw [h_lhs, h_rhs] at hbal
  have hui2_ne : (u i) ^ 2 ≠ 0 := pow_ne_zero 2 hui
  have hZ_ne : Z ≠ 0 := hZ.ne'
  have hcancel : ∑ k, β k * (u k) ^ 2 / (β k * Z + γ) =
      (β i / (β i * Z + γ)) * ∑ k, (u k) ^ 2 := by
    apply mul_left_cancel₀ hui2_ne
    apply mul_left_cancel₀ hZ_ne
    linarith
  rw [eq_div_iff hsum_u2_pos.ne']
  exact hcancel.symm

/-- For $Z > 0$ and $\gamma > 0$, the map $\beta \mapsto \frac{\beta}{\beta Z + \gamma}$ is
strictly increasing on $[0, \infty)$, so equality of ratios implies equality of transmission
rates $\beta_i = \beta_j$ on the active opinion support $\{k \mid u_k \neq 0\}$. -/
theorem discEquilibrium_beta_eq_of_supp {n : ℕ} {a β₀ β₁ γ : ℝ} (ha : a ≠ 0)
    (hγ : 0 < γ) (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    {z u : Fin n → ℝ} (hZ : 0 < discTotalInfected z)
    (heq : IsDiscEquilibrium a 0 β₀ β₁ γ (fun _ ↦ 1) z u)
    {i j : Fin n} (hui : u i ≠ 0) (huj : u j ≠ 0) :
    linearTransmission β₀ β₁ (gridOpinion n i) =
      linearTransmission β₀ β₁ (gridOpinion n j) := by
  let β := fun k : Fin n ↦ linearTransmission β₀ β₁ (gridOpinion n k)
  let Z := discTotalInfected z
  have hn_pos : 0 < n := Fin.pos i
  have hβ_nonneg : ∀ k : Fin n, 0 ≤ β k := by
    intro k
    have hk := gridOpinion_mem_Ioo hn_pos k
    have h1 : β k = (1 - gridOpinion n k) * β₀ + gridOpinion n k * β₁ := by
      simp only [β, linearTransmission]
      ring
    rw [h1]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hk.2.le) hβ₀) (mul_nonneg hk.1.le hβ₁)
  have hdi : 0 < β i * Z + γ := add_pos_of_nonneg_of_pos (mul_nonneg (hβ_nonneg i) hZ.le) hγ
  have hdj : 0 < β j * Z + γ := add_pos_of_nonneg_of_pos (mul_nonneg (hβ_nonneg j) hZ.le) hγ
  have hri := discEquilibrium_beta_ratio_const ha hγ hβ₀ hβ₁ hZ heq hui
  have hrj := discEquilibrium_beta_ratio_const ha hγ hβ₀ hβ₁ hZ heq huj
  have hrat : β i / (β i * Z + γ) = β j / (β j * Z + γ) := hri.trans hrj.symm
  rw [div_eq_div_iff hdi.ne' hdj.ne'] at hrat
  have hmul : (β i - β j) * γ = 0 := by linear_combination hrat
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hγ.ne')

/-- Main non-existence of heterogeneous stationary states in Section 2.5:
in the simplified discretized coupled system ($\rho_h \equiv 1$, $\epsilon = 0$), if a
non-trivial stationary solution ($Z > 0$) is supported on at least two distinct opinions
($u_i \neq 0$ and $u_j \neq 0$ for some $i \neq j$), then $\beta_0 = \beta_1$, so
$\beta_k = \beta_0$ is independent of the opinion $k$. -/
theorem discEquilibrium_beta_const_of_two_opinions {n : ℕ} {a β₀ β₁ γ : ℝ} (ha : a ≠ 0)
    (hγ : 0 < γ) (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    {z u : Fin n → ℝ} (hZ : 0 < discTotalInfected z)
    (heq : IsDiscEquilibrium a 0 β₀ β₁ γ (fun _ ↦ 1) z u)
    {i j : Fin n} (hij : i ≠ j) (hui : u i ≠ 0) (huj : u j ≠ 0) :
    β₀ = β₁ ∧ ∀ k : Fin n, linearTransmission β₀ β₁ (gridOpinion n k) = β₀ := by
  have hβij := discEquilibrium_beta_eq_of_supp ha hγ hβ₀ hβ₁ hZ heq hui huj
  simp only [linearTransmission] at hβij
  have hx_ne : gridOpinion n i ≠ gridOpinion n j :=
    (gridOpinion_strictMono n).injective.ne hij
  have hdiff : (β₁ - β₀) * (gridOpinion n i - gridOpinion n j) = 0 := by
    linear_combination hβij
  have hβ_eq : β₀ = β₁ := by
    have := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hx_ne)
    linarith
  refine ⟨hβ_eq, fun k ↦ ?_⟩
  subst hβ_eq
  exact linearTransmission_const β₀ (gridOpinion n k)

/-- Endemic equilibrium prevalence and epidemiological threshold condition (Section 2.5):
when transmission is opinion-independent ($\beta_0 = \beta_1 = \beta$), $\gamma > 0$,
and $(z, u)$ is a non-trivial equilibrium ($Z > 0$, $\sum_i u_i = 1$), the total infected
fraction is $Z = 1 - \gamma / \beta$ with $z_i = \frac{\beta Z}{\beta Z + \gamma} u_i$,
which satisfies $0 < Z < 1$ if and only if $\mathcal{R}_0 = \beta / \gamma > 1$
($\beta > \gamma$). -/
theorem discEquilibrium_endemic_Z {n : ℕ} {a ε β γ : ℝ} {ρ : ℝ → ℝ}
    (hγ : 0 < γ) (hβ : 0 ≤ β) {z u : Fin n → ℝ}
    (hZ : 0 < discTotalInfected z) (hu_sum : ∑ i, u i = 1)
    (heq : IsDiscEquilibrium a ε β β γ ρ z u) :
    (∀ i : Fin n, z i = (β * discTotalInfected z / (β * discTotalInfected z + γ)) * u i) ∧
      discTotalInfected z = 1 - γ / β ∧
      γ < β ∧
      discTotalInfected z < 1 := by
  let Z := discTotalInfected z
  have hdenom : 0 < β * Z + γ := add_pos_of_nonneg_of_pos (mul_nonneg hβ hZ.le) hγ
  have hz_eq : ∀ i : Fin n, z i = (β * Z / (β * Z + γ)) * u i := by
    intro i
    have h1 := (discInfectedRhs_eq_zero_iff i (by simpa using hdenom.ne')).mp (heq.1 i)
    simp only [linearTransmission_const] at h1
    rw [h1]
    ring
  have hZ_eq : Z = β * Z / (β * Z + γ) := by
    calc
      Z = ∑ i, z i := rfl
      _ = ∑ i, (β * Z / (β * Z + γ)) * u i := Finset.sum_congr rfl fun i _ ↦ hz_eq i
      _ = (β * Z / (β * Z + γ)) * ∑ i, u i := (Finset.mul_sum _ _ _).symm
      _ = β * Z / (β * Z + γ) := by rw [hu_sum, mul_one]
  have h1 : β * Z + γ = β := by
    rw [eq_div_iff hdenom.ne'] at hZ_eq
    apply mul_left_cancel₀ hZ.ne'
    linear_combination hZ_eq
  have hβ_gt : γ < β := by linarith [mul_pos (show 0 < β by linarith) hZ]
  have hβ_pos : 0 < β := lt_trans hγ hβ_gt
  have hZ_val : Z = 1 - γ / β := by
    rw [eq_sub_iff_add_eq]
    field_simp [hβ_pos.ne']
    linarith
  have hZ_lt : Z < 1 := by
    rw [hZ_val]
    linarith [div_pos hγ hβ_pos]
  exact ⟨hz_eq, hZ_val, hβ_gt, hZ_lt⟩

/-- Existence of the endemic equilibrium in the simplified setting $\epsilon = 0$ with
homogeneous transmission $\beta_0 = \beta_1 = \beta > \gamma > 0$ for any opinion distribution $u$
satisfying $\sum_i u_i = 1$ and any kernel $\rho$ (Section 2.5). -/
theorem discEquilibrium_endemic_of_eps_zero {n : ℕ} (a : ℝ) {β γ : ℝ} (hγ : 0 < γ) (hβ : γ < β)
    (ρ : ℝ → ℝ) {u : Fin n → ℝ} (hu_sum : ∑ i, u i = 1) :
    let z : Fin n → ℝ := fun i ↦ (1 - γ / β) * u i
    IsDiscEquilibrium a 0 β β γ ρ z u ∧
      discTotalInfected z = 1 - γ / β ∧
      0 < discTotalInfected z ∧
      discTotalInfected z < 1 := by
  intro z
  have hβ_pos : 0 < β := lt_trans hγ hβ
  have hZ_val : discTotalInfected z = 1 - γ / β := by
    simp only [discTotalInfected, z, ← Finset.mul_sum, hu_sum, mul_one]
  have hZ_pos : 0 < discTotalInfected z := by
    rw [hZ_val, sub_pos, div_lt_one hβ_pos]
    exact hβ
  have hZ_lt : discTotalInfected z < 1 := by
    rw [hZ_val]
    linarith [div_pos hγ hβ_pos]
  refine ⟨⟨?_, ?_⟩, hZ_val, hZ_pos, hZ_lt⟩
  · intro i
    simp only [discInfectedRhs, linearTransmission_const, hZ_val, z]
    field_simp [hβ_pos.ne']
    ring
  · intro i
    have hsum_eq : (∑ k, z k * u k * scaledBCKernel n ρ i k) =
        (1 - γ / β) * ∑ k, (u k) ^ 2 * scaledBCKernel n ρ i k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [z]
      ring
    have hsum2 : (∑ x, a * (u x) ^ 2 * scaledBCKernel n ρ i x) =
        a * ∑ x, (u x) ^ 2 * scaledBCKernel n ρ i x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    simp only [discOpinionRhs, add_zero, hsum_eq, hsum2]
    dsimp [z]
    ring

/-- For general $\epsilon \in \mathbb{R}$ and any kernel $\rho$, the uniform opinion profile
$u_i = 1/n$ paired with $z_i = (1 - \gamma/\beta)/n$ is a stationary solution whenever
$\beta_0 = \beta_1 = \beta > \gamma > 0$ and $n > 0$. -/
theorem discEquilibrium_uniform_endemic {n : ℕ} (hn : 0 < n) (a ε : ℝ) {β γ : ℝ}
    (hγ : 0 < γ) (hβ : γ < β) (ρ : ℝ → ℝ) :
    let u : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
    let z : Fin n → ℝ := fun _ ↦ (1 - γ / β) * (1 / (n : ℝ))
    IsDiscEquilibrium a ε β β γ ρ z u ∧
      discTotalInfected z = 1 - γ / β ∧
      0 < discTotalInfected z ∧
      discTotalInfected z < 1 ∧
      ∑ i, u i = 1 := by
  intro u z
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hβ_pos : 0 < β := lt_trans hγ hβ
  have hu_sum : ∑ i, u i = 1 := by
    simp [u, hn_pos.ne']
  have hZ_val : discTotalInfected z = 1 - γ / β := by
    simp only [discTotalInfected, z, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hZ_pos : 0 < discTotalInfected z := by
    rw [hZ_val, sub_pos, div_lt_one hβ_pos]
    exact hβ
  have hZ_lt : discTotalInfected z < 1 := by
    rw [hZ_val]
    linarith [div_pos hγ hβ_pos]
  refine ⟨⟨?_, ?_⟩, hZ_val, hZ_pos, hZ_lt, hu_sum⟩
  · intro i
    simp only [discInfectedRhs, linearTransmission_const, hZ_val, z, u]
    field_simp [hβ_pos.ne', hn_pos.ne']
    ring
  · intro i
    simp only [discOpinionRhs, z, u, ← Finset.mul_sum]
    ring

/-! ### Polarized Single-Opinion Equilibrium & Intended-Domain Non-Vacuity -/

/-- Any single-opinion Dirac state $u = \delta_{i_0}$ with $\beta_{i_0} > \gamma > 0$ yields a
non-trivial stationary solution $z = (1 - \gamma/\beta_{i_0}) \delta_{i_0}$ of the simplified
discretized system ($\rho_h \equiv 1$, $\epsilon = 0$) even when $\beta_0 \neq \beta_1$. -/
theorem polarizedEquilibrium_exists {n : ℕ} (a β₀ β₁ γ : ℝ) (hγ : 0 < γ)
    (i₀ : Fin n) (hβi₀ : γ < linearTransmission β₀ β₁ (gridOpinion n i₀)) :
    let βi₀ := linearTransmission β₀ β₁ (gridOpinion n i₀)
    let u : Fin n → ℝ := fun i ↦ if i = i₀ then 1 else 0
    let z : Fin n → ℝ := fun i ↦ if i = i₀ then 1 - γ / βi₀ else 0
    IsDiscEquilibrium a 0 β₀ β₁ γ (fun _ ↦ 1) z u ∧
      discTotalInfected z = 1 - γ / βi₀ ∧
      0 < discTotalInfected z ∧
      discTotalInfected z < 1 ∧
      ∑ i, u i = 1 := by
  intro βi₀ u z
  have hβ_pos : 0 < βi₀ := lt_trans hγ hβi₀
  have hZ_val : discTotalInfected z = 1 - γ / βi₀ := by
    simp [discTotalInfected, z]
  have hu_sum : ∑ i, u i = 1 := by
    simp [u]
  have hZ_pos : 0 < discTotalInfected z := by
    rw [hZ_val, sub_pos, div_lt_one hβ_pos]
    exact hβi₀
  have hZ_lt : discTotalInfected z < 1 := by
    rw [hZ_val]
    linarith [div_pos hγ hβ_pos]
  refine ⟨⟨?_, ?_⟩, hZ_val, hZ_pos, hZ_lt, hu_sum⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [discInfectedRhs, hZ_val, u, z, ↓reduceIte]
      dsimp [βi₀] at hβ_pos ⊢
      field_simp [hβ_pos.ne']
      ring
    · simp [discInfectedRhs, u, z, hi]
  · intro i
    by_cases hi : i = i₀
    · subst hi
      have hsum_sq :
          (∑ x, a * (if x = i then (1 : ℝ) else 0) ^ 2 * scaledBCKernel n (fun _ ↦ 1) i x) =
            a * scaledBCKernel n (fun _ ↦ 1) i i := by
        have hterm : ∀ x : Fin n,
            a * (if x = i then (1 : ℝ) else 0) ^ 2 * scaledBCKernel n (fun _ ↦ 1) i x =
              if x = i then a * scaledBCKernel n (fun _ ↦ 1) i i else 0 := by
          intro x
          by_cases hx : x = i
          · subst hx
            simp
          · simp [hx]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      simp only [discOpinionRhs, u, z, ↓reduceIte, add_zero, one_pow, mul_one, one_mul,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
      rw [hsum_sq, mul_eq_zero]
      right
      ring
    · simp [discOpinionRhs, u, z, hi]

/-- Concrete counterexample to the unrestricted claim in Section 2.5 (`main_arxiv.tex`) that
every non-trivial stationary solution with $\rho_h \equiv 1$ and $\epsilon = 0$ forces
$\beta_0 = \beta_1$: for the paper's benchmark parameters ($n = 5$, $a = 0.6$, $\gamma = 0.1$,
$\beta_0 = 0.11$, $\beta_1 = 0.225$), the polarized state concentrated at $i_0 = 0$ is a valid
stationary solution with $0 < Z < 1$ and $\sum_i u_i = 1$ even though $\beta_0 \neq \beta_1$. -/
theorem polarizedEquilibrium_counterexample :
    ∃ (z u : Fin 5 → ℝ),
      IsDiscEquilibrium (3 / 5) 0 (11 / 100) (9 / 40) (1 / 10) (fun _ ↦ 1) z u ∧
      0 < discTotalInfected z ∧
      discTotalInfected z < 1 ∧
      ∑ i, u i = 1 ∧
      (11 / 100 : ℝ) ≠ (9 / 40 : ℝ) := by
  have hβ0 : (1 / 10 : ℝ) <
      linearTransmission (11 / 100) (9 / 40) (gridOpinion 5 ⟨0, by omega⟩) := by
    simp only [linearTransmission, gridOpinion]
    norm_num
  obtain ⟨heq, _, hZ_pos, hZ_lt, hu_sum⟩ :=
    polarizedEquilibrium_exists (3 / 5) (11 / 100) (9 / 40) (1 / 10)
      (by norm_num) ⟨0, by omega⟩ hβ0
  exact ⟨_, _, heq, hZ_pos, hZ_lt, hu_sum, by norm_num⟩

/-- Intended-domain non-vacuity check for `discEquilibrium_beta_const_of_two_opinions`:
at $n = 5$, $a = 0.6$, $\gamma = 0.1$, $\beta_0 = \beta_1 = 0.2$, the uniform interior state
$u_i = 1/5$, $z_i = 1/10$ satisfies every hypothesis of Section 2.5 with $u_i > 0$ for all $i$. -/
theorem nonvacuity_interior_endemic_equilibrium :
    ∃ (z u : Fin 5 → ℝ),
      IsDiscEquilibrium (3 / 5) 0 (1 / 5) (1 / 5) (1 / 10) (fun _ ↦ 1) z u ∧
      0 < discTotalInfected z ∧
      discTotalInfected z < 1 ∧
      ∑ i, u i = 1 ∧
      ∀ i : Fin 5, 0 < u i := by
  obtain ⟨heq, _, hZ_pos, hZ_lt, hu_sum⟩ :=
    discEquilibrium_uniform_endemic (n := 5) (by omega) (3 / 5) 0
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1 / 5) (fun _ ↦ 1)
  refine ⟨_, _, heq, hZ_pos, hZ_lt, hu_sum, fun _ ↦ by norm_num⟩

end Papers.arxiv_2410_08030
