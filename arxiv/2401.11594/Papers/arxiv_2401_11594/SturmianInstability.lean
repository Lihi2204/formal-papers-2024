module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Jacek Miȩkisz, "On
   non-stability of one-dimensional non-periodic ground states", arXiv:2401.11594 (v1),
   https://arxiv.org/abs/2401.11594. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11594.Sturmian
public import Papers.arxiv_2401_11594.StrictBoundary
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Instability of Sturmian Ground States for $\alpha > 3$ (Theorem 5.6)

This module completes the formalization of Section 5 (`main.tex:359, 375, 393–430`, equations
(5.1)–(5.2), and Theorem 5.6 `\label{sturmian_unstable}`) of Głodkowski and Miękisz
(`arXiv:2401.11594v1`) under standard Lean axioms:

* the unified, non-degenerate Sturmian forbidden-pair interaction on the entire interval
  $\varphi \in (0, 1) \setminus \{1 / 2\}$ (`sturmianActiveSymbol`,
  `sturmianForbiddenPairDistances`, `sturmianSitePairEnergy`, `sturmianWindowPairEnergy`),
  penalizing `1`-pairs at $\mathrm{fract}(r\varphi) \in [1 - \varphi, \varphi]$ for
  $\varphi \in (1/2, 1)$ and `0`-pairs at $\mathrm{fract}(r\varphi) \in [\varphi, 1 - \varphi]$
  for $\varphi \in (0, 1/2)$ (`main.tex:359`), with non-degeneracy witness
  `sturmianSitePairEnergy_const_active_pos` on both halves of $(0, 1)$,
* periodic candidate configurations `periodicWord w`, pair avoidance up to the period length
  (`periodicWord_notMem_sturmianForbiddenPairDistances`), and the equation (5.1) window pair-energy
  bound (`sturmianWindowPairEnergy_periodicWord_le`),
* exact particle frequency proofs `hasWordFrequency_sturmianConfig_singleton_true` (yielding
  `HasWordFrequency X [true] (1 - φ)` and `HasParticleStrictBoundaryCondition X` via telescoping
  floors) and `hasWordFrequency_periodicWord_singleton_true`,
* finite-window chemical potential energy `sturmianWindowChemEnergy`, finite-window equation (5.2)
  (`eventually_sturmianWindowChemEnergy_sub_le`), and $l \to \infty$ convergence of finite-window
  total energy densities `sturmianWindowTotalEnergy` to `sturmianGroundStateEnergyDensity` and
  `periodicCandidateEnergyDensity` (`tendsto_sturmianWindowTotalEnergy_sturmian_div`,
  `tendsto_sturmianWindowTotalEnergy_periodicWord_div`),
* Theorem 5.6 (`sturmian_ground_state_unstable`): for every badly approximable $\varphi \in (0, 1)$,
  decay exponent $\alpha > 3$, and nonzero chemical potential amplitude $\mu \neq 0$, arbitrarily
  long doubled Sturmian subwords $w_m$ yield periodic configurations
  $Y_m = \mathrm{periodicWord}\ w_m$ with strictly lower thermodynamic energy density
  $\rho(Y_m) < \rho(X)$.

## Main declarations

* `Papers.arxiv_2401_11594.sturmianActiveSymbol`
* `Papers.arxiv_2401_11594.sturmianForbiddenPairDistances`
* `Papers.arxiv_2401_11594.notMem_sturmianForbiddenPairDistances_of_active_pair`
* `Papers.arxiv_2401_11594.one_mem_sturmianForbiddenPairDistances`
* `Papers.arxiv_2401_11594.periodicWord`
* `Papers.arxiv_2401_11594.periodicWord_notMem_sturmianForbiddenPairDistances`
* `Papers.arxiv_2401_11594.tsum_rpow_tail_le`
* `Papers.arxiv_2401_11594.sturmianSitePairEnergy`
* `Papers.arxiv_2401_11594.sturmianSitePairEnergy_const_active_pos`
* `Papers.arxiv_2401_11594.sturmianWindowPairEnergy`
* `Papers.arxiv_2401_11594.sturmianWindowPairEnergy_periodicWord_le`
* `Papers.arxiv_2401_11594.hasWordFrequency_sturmianConfig_singleton_true`
* `Papers.arxiv_2401_11594.hasParticleStrictBoundaryCondition_sturmianConfig`
* `Papers.arxiv_2401_11594.hasWordFrequency_periodicWord_singleton_true`
* `Papers.arxiv_2401_11594.badlyApproximable_periodicOneFrequency_sub_gt`
* `Papers.arxiv_2401_11594.sturmianWindowChemEnergy`
* `Papers.arxiv_2401_11594.sturmianWindowTotalEnergy`
* `Papers.arxiv_2401_11594.tendsto_sturmianWindowTotalEnergy_sturmian_div`
* `Papers.arxiv_2401_11594.tendsto_sturmianWindowTotalEnergy_periodicWord_div`
* `Papers.arxiv_2401_11594.eventually_sturmianWindowChemEnergy_sub_le`
* `Papers.arxiv_2401_11594.sturmian_ground_state_unstable`

## Source correspondence

* `main.tex`, lines 359, 375, and 393–430 (role swap for
  $\varphi \in (0, 1/2)$, equations (5.1)–(5.2), and Theorem 5.6 `\label{sturmian_unstable}`).
-/

public section

namespace Papers.arxiv_2401_11594

open Filter Topology Set InfiniteWord SymbolicDynamics.FullShift

/-! ### 1. Unified Non-Degenerate Forbidden-Pair Set on $(0, 1)$ -/

/-- The minority symbol whose pairs at forbidden distances are penalized in the Sturmian
Hamiltonian (`main.tex:355–366, 359`): `true` ($1$) when $\varphi > 1/2$ and `false` ($0$) when
$\varphi \le 1/2$. -/
noncomputable def sturmianActiveSymbol (φ : ℝ) : Bool :=
  decide (1 / 2 < φ)

theorem sturmianActiveSymbol_def (φ : ℝ) :
    sturmianActiveSymbol φ = decide (1 / 2 < φ) := by
  rfl

theorem sturmianActiveSymbol_of_gt_half {φ : ℝ} (hφ : 1 / 2 < φ) :
    sturmianActiveSymbol φ = true := by
  rw [sturmianActiveSymbol_def, decide_eq_true_eq]
  exact hφ

theorem sturmianActiveSymbol_of_lt_half {φ : ℝ} (hφ : φ < 1 / 2) :
    sturmianActiveSymbol φ = false := by
  rw [sturmianActiveSymbol_def, decide_eq_false_iff_not]
  exact not_lt.mpr hφ.le

/-- Unified set of forbidden pair distances for a Sturmian system with slope $\varphi \in (0, 1)$
(`main.tex:359–366`):
* for $\varphi > 1/2$, `sturmianForbiddenDistances φ = {k > 0 | fract(kφ) ∈ [1 - φ, φ]}`
  (forbidden distances between two $1$'s),
* for $\varphi \le 1/2$, `{k > 0 | fract(kφ) ∈ [φ, 1 - φ]}` (forbidden distances between two $0$'s,
  interchanging the roles of $0$ and $1$). -/
noncomputable def sturmianForbiddenPairDistances (φ : ℝ) : Set ℕ :=
  if 1 / 2 < φ then
    sturmianForbiddenDistances φ
  else
    {k : ℕ | 0 < k ∧ Int.fract ((k : ℝ) * φ) ∈ Icc φ (1 - φ)}

theorem sturmianForbiddenPairDistances_def (φ : ℝ) :
    sturmianForbiddenPairDistances φ =
      if 1 / 2 < φ then
        sturmianForbiddenDistances φ
      else
        {k : ℕ | 0 < k ∧ Int.fract ((k : ℝ) * φ) ∈ Icc φ (1 - φ)} := by
  rfl

/-- Classical decidability of membership in `sturmianForbiddenPairDistances φ`. -/
noncomputable local instance instDecidableMemSturmianForbiddenPairDistances (φ : ℝ) (k : ℕ) :
    Decidable (k ∈ sturmianForbiddenPairDistances φ) :=
  Classical.propDecidable _

theorem sturmianForbiddenPairDistances_of_gt_half {φ : ℝ} (hφ : 1 / 2 < φ) :
    sturmianForbiddenPairDistances φ = sturmianForbiddenDistances φ := by
  rw [sturmianForbiddenPairDistances_def, ite_eq_left hφ]

theorem mem_sturmianForbiddenPairDistances_of_lt_half {φ : ℝ} (hφ : φ < 1 / 2) {k : ℕ} :
    k ∈ sturmianForbiddenPairDistances φ ↔
      0 < k ∧ Int.fract ((k : ℝ) * φ) ∈ Icc φ (1 - φ) := by
  rw [sturmianForbiddenPairDistances_def, ite_eq_right (not_lt.mpr hφ.le)]
  rfl

/-- Non-emptiness / non-degeneracy: for every $\varphi \in (0, 1)$ (on both $(0, 1/2)$ and
$(1/2, 1)$), distance $1$ is always a forbidden pair distance ($11$ is forbidden when
$\varphi > 1/2$ and $00$ is forbidden when $\varphi < 1/2$). -/
theorem one_mem_sturmianForbiddenPairDistances {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1) :
    1 ∈ sturmianForbiddenPairDistances φ := by
  have hfr : Int.fract (((1 : ℕ) : ℝ) * φ) = φ := by
    rw [Nat.cast_one, one_mul]
    exact Int.fract_eq_iff.mpr ⟨hφ.1.le, hφ.2, ⟨0, by simp⟩⟩
  by_cases hhalf : 1 / 2 < φ
  · rw [sturmianForbiddenPairDistances_of_gt_half hhalf, mem_sturmianForbiddenDistances_iff, hfr]
    exact ⟨Nat.one_pos, by linarith, le_rfl⟩
  · push Not at hhalf
    rw [sturmianForbiddenPairDistances_def, ite_eq_right (not_lt.mpr hhalf)]
    exact ⟨Nat.one_pos, by rw [hfr]; exact ⟨le_rfl, by linarith⟩⟩

/-- Dual avoidance on $(0, 1/2)$: in any Sturmian configuration $X$ generated by
$\varphi \in (0, 1)$, if $X(n) = X(n + k) = 0$ (`false`) for $k > 0$, then
$\mathrm{fract}(k\varphi) \notin [\varphi, 1 - \varphi]$. -/
theorem notMem_zeroForbiddenDistances_of_false_pair {φ : ℝ} (hφ : 0 < φ) {X : ℤ → Bool}
    (hX : IsSturmianGeneratedBy φ X) {n : ℤ} {k : ℕ}
    (hn : X n = false) (hnk : X (n + (k : ℤ)) = false) :
    Int.fract ((k : ℝ) * φ) ∉ Icc φ (1 - φ) := by
  rcases isSturmianGeneratedBy_iff.mp hX with ⟨x, rfl⟩
  have h1 : Int.fract (x + (n : ℝ) * φ) < φ := sturmianConfig_eq_false_iff.mp hn
  have h2 : Int.fract (x + ((n + (k : ℤ) : ℤ) : ℝ) * φ) < φ := sturmianConfig_eq_false_iff.mp hnk
  set y : ℝ := Int.fract (x + (n : ℝ) * φ)
  set z : ℝ := Int.fract ((k : ℝ) * φ)
  have hy0 : 0 ≤ y := Int.fract_nonneg _
  have hz0 : 0 ≤ z := Int.fract_nonneg _
  have hz1 : z < 1 := Int.fract_lt_one _
  have hsum : Int.fract (y + z) = Int.fract (x + ((n + (k : ℤ) : ℤ) : ℝ) * φ) := by
    have hfl1 := Int.fract_add_floor (x + (n : ℝ) * φ)
    have hfl2 := Int.fract_add_floor ((k : ℝ) * φ)
    have hrew : x + ((n + (k : ℤ) : ℤ) : ℝ) * φ =
        (y + z) + ((⌊x + (n : ℝ) * φ⌋ + ⌊(k : ℝ) * φ⌋ : ℤ) : ℝ) := by
      push_cast
      dsimp [y, z]
      linarith
    rw [hrew, Int.fract_add_intCast]
  rintro ⟨hz_lo, hz_hi⟩
  have hlt1 : y + z < 1 := by linarith
  have hge0 : 0 ≤ y + z := by linarith
  have hfr : Int.fract (y + z) = y + z := Int.fract_eq_iff.mpr ⟨hge0, hlt1, ⟨0, by simp⟩⟩
  rw [hsum] at hfr
  linarith

/-- Unified pair avoidance across ALL of $\varphi \in (0, 1) \setminus \{1/2\}$: if $X$ is a
Sturmian configuration generated by $\varphi$ and
$X(n) = X(n + k) = \mathrm{sturmianActiveSymbol}\ \varphi$ for $k > 0$, then
$k \notin \mathrm{sturmianForbiddenPairDistances}\ \varphi$. -/
theorem notMem_sturmianForbiddenPairDistances_of_active_pair {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1)
    {X : ℤ → Bool} (hX : IsSturmianGeneratedBy φ X) {n : ℤ} {k : ℕ} (hk : 0 < k)
    (hn : X n = sturmianActiveSymbol φ) (hnk : X (n + (k : ℤ)) = sturmianActiveSymbol φ) :
    k ∉ sturmianForbiddenPairDistances φ := by
  by_cases hhalf : 1 / 2 < φ
  · rw [sturmianForbiddenPairDistances_of_gt_half hhalf]
    rw [sturmianActiveSymbol_of_gt_half hhalf] at hn hnk
    exact notMem_sturmianForbiddenDistances_of_true_pair hφ.2 hX hk hn hnk
  · push Not at hhalf
    rw [sturmianForbiddenPairDistances_def, ite_eq_right (not_lt.mpr hhalf)]
    have hact : sturmianActiveSymbol φ = false := by
      rw [sturmianActiveSymbol_def, decide_eq_false_iff_not]
      exact not_lt.mpr hhalf
    rw [hact] at hn hnk
    rintro ⟨_, hmem⟩
    exact notMem_zeroForbiddenDistances_of_false_pair hφ.1 hX hn hnk hmem

/-! ### 2. Periodic Candidate Configurations and Pair Avoidance -/

/-- The bi-infinite periodic configuration $Y_w : \mathbb{Z} \to \mathrm{Bool}$ with fundamental
period word $w$ (`main.tex:398`), totalized to `false` when $w = []$. -/
def periodicWord (w : List Bool) (n : ℤ) : Bool :=
  if h : 0 < w.length then
    w[(n % (w.length : ℤ)).toNat]'(by
      have hpos : (0 : ℤ) < (w.length : ℤ) := Nat.cast_pos.mpr h
      have hlt : n % (w.length : ℤ) < (w.length : ℤ) := Int.emod_lt_of_pos n hpos
      have hnn : 0 ≤ n % (w.length : ℤ) := Int.emod_nonneg n hpos.ne'
      omega)
  else
    false

theorem periodicWord_def (w : List Bool) (n : ℤ) :
    periodicWord w n =
      if h : 0 < w.length then
        w[(n % (w.length : ℤ)).toNat]'(by
          have hpos : (0 : ℤ) < (w.length : ℤ) := Nat.cast_pos.mpr h
          have hlt : n % (w.length : ℤ) < (w.length : ℤ) := Int.emod_lt_of_pos n hpos
          have hnn : 0 ≤ n % (w.length : ℤ) := Int.emod_nonneg n hpos.ne'
          omega)
      else
        false := by
  rfl

@[simp]
theorem periodicWord_add_length (w : List Bool) (n : ℤ) :
    periodicWord w (n + (w.length : ℤ)) = periodicWord w n := by
  by_cases h : 0 < w.length
  · simp [periodicWord, h, Int.add_emod_right]
  · simp [periodicWord, h]

theorem isPeriodicBiInfinite_periodicWord {w : List Bool} (hw : 0 < w.length) :
    IsPeriodicBiInfinite (periodicWord w) :=
  ⟨w.length, hw, periodicWord_add_length w⟩

@[simp]
theorem periodicWord_natCast_of_lt {w : List Bool} {i : ℕ} (hi : i < w.length) :
    periodicWord w (i : ℤ) = w[i] := by
  have hw : 0 < w.length := Nat.zero_lt_of_lt hi
  have hmod : (i : ℤ) % (w.length : ℤ) = (i : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg i) (by exact_mod_cast hi)
  simp [periodicWord, hw, hmod]

theorem periodicWord_natCast_of_lt_two_mul {w : List Bool} {j : ℕ} (hj : j < 2 * w.length) :
    periodicWord w (j : ℤ) = (w ++ w)[j]'(by simp; omega) := by
  by_cases hlt : j < w.length
  · rw [periodicWord_natCast_of_lt hlt, List.getElem_append_left hlt]
  · push Not at hlt
    have hsub : j - w.length < w.length := by omega
    have hsplit : (j : ℤ) = ((j - w.length : ℕ) : ℤ) + (w.length : ℤ) := by omega
    rw [hsplit, periodicWord_add_length, periodicWord_natCast_of_lt hsub,
      List.getElem_append_right hlt]

/-- If the doubled word $w \mathbin{++} w$ of length $2k$ ($k = \lvert w\rvert > 0$) occurs as the
initial subword `biSlice X 0 (2 * k)` of a configuration $X$, then every pair of sites $n$ and
$n + r$ in `periodicWord w` at distance $r \le k$ matches a pair of sites $i$ and $i + r$ in $X$
with $0 \le i < k$. -/
theorem periodicWord_pair_eq_of_biSlice_two_mul {X : ℤ → Bool} {w : List Bool}
    (hw : 0 < w.length) (hX : biSlice X 0 (2 * w.length) = w ++ w) (n : ℤ)
    {r : ℕ} (hr : r ≤ w.length) :
    ∃ i < w.length,
      periodicWord w n = X (i : ℤ) ∧
        periodicWord w (n + (r : ℤ)) = X ((i : ℤ) + (r : ℤ)) := by
  have hpos : (0 : ℤ) < (w.length : ℤ) := Nat.cast_pos.mpr hw
  set i : ℕ := (n % (w.length : ℤ)).toNat
  have hi_eq : (i : ℤ) = n % (w.length : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg n hpos.ne')
  have hi_lt : i < w.length := by
    have hlt : n % (w.length : ℤ) < (w.length : ℤ) := Int.emod_lt_of_pos n hpos
    omega
  refine ⟨i, hi_lt, ?_, ?_⟩
  · have hmod : n % (w.length : ℤ) = (i : ℤ) % (w.length : ℤ) := by
      rw [hi_eq, Int.emod_emod]
    have hp : periodicWord w n = periodicWord w (i : ℤ) := by
      simp only [periodicWord, hw, ↓reduceDIte, hmod]
    rw [hp, periodicWord_natCast_of_lt_two_mul (by omega)]
    have hget := congrArg (fun l : List Bool ↦ l[i]?) hX
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      Option.some.injEq, getElem_biSlice, zero_add] at hget
    exact hget.symm
  · have hmod : (n + (r : ℤ)) % (w.length : ℤ) = ((i + r : ℕ) : ℤ) % (w.length : ℤ) := by
      rw [Nat.cast_add, hi_eq, Int.emod_add_emod]
    have hp : periodicWord w (n + (r : ℤ)) = periodicWord w ((i + r : ℕ) : ℤ) := by
      simp only [periodicWord, hw, ↓reduceDIte, hmod]
    rw [hp, periodicWord_natCast_of_lt_two_mul (by omega)]
    have hget := congrArg (fun l : List Bool ↦ l[i + r]?) hX
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      Option.some.injEq, getElem_biSlice, zero_add, Nat.cast_add] at hget
    exact hget.symm

/-- Unified pair avoidance for `periodicWord w` across ALL $\varphi \in (0, 1)$ (`main.tex:400`):
if $w \mathbin{++} w$ is a subword of a Sturmian configuration generated by $\varphi \in (0, 1)$,
then `periodicWord w` contains no forbidden active-symbol pairs at distance $1 \le r \le |w|$. -/
theorem periodicWord_notMem_sturmianForbiddenPairDistances {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1)
    {X : ℤ → Bool} (hX : IsSturmianGeneratedBy φ X) {w : List Bool} (hw : 0 < w.length)
    (hdoub : biSlice X 0 (2 * w.length) = w ++ w) {n : ℤ} {r : ℕ}
    (hr_pos : 0 < r) (hr_le : r ≤ w.length)
    (hn : periodicWord w n = sturmianActiveSymbol φ)
    (hnr : periodicWord w (n + (r : ℤ)) = sturmianActiveSymbol φ) :
    r ∉ sturmianForbiddenPairDistances φ := by
  obtain ⟨i, _, hi, hir⟩ := periodicWord_pair_eq_of_biSlice_two_mul hw hdoub n hr_le
  exact notMem_sturmianForbiddenPairDistances_of_active_pair hφ hX hr_pos
    (hi.symm.trans hn) (hir.symm.trans hnr)

/-! ### 3. Power-Law Tail Bound and Unified Sturmian Pair Energy (Equation (5.1)) -/

private theorem sum_range_rpow_tail_le {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 0 < k) (N : ℕ) :
    (∑ j ∈ Finset.range N, 1 / ((k + 1 + j : ℕ) : ℝ) ^ α) ≤
      1 / (α - 1) * (k : ℝ) ^ (-α + 1) := by
  let g : ℝ → ℝ := fun x ↦ 1 / (α - 1) * x ^ (-α + 1)
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  have hterm : ∀ j : ℕ,
      1 / ((k + 1 + j : ℕ) : ℝ) ^ α ≤ g ((k + j : ℕ) : ℝ) - g ((k + j + 1 : ℕ) : ℝ) := by
    intro j
    set a : ℝ := ((k + j : ℕ) : ℝ)
    have ha_pos : 0 < a := by
      dsimp [a]
      exact_mod_cast Nat.add_pos_left hk j
    have ha_lt : a < a + 1 := lt_add_one a
    have hderiv : ∀ x ∈ Icc a (a + 1),
        HasDerivAt g (-(1 / x ^ α)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (-α + 1)) ((-α + 1) * x ^ (-α + 1 - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
      have hd2 := hd1.const_mul (1 / (α - 1))
      convert hd2 using 1
      have hexp : -α + 1 - 1 = -α := by ring
      rw [hexp, Real.rpow_neg hx_pos.le, one_div]
      field_simp [hα1_pos.ne']
      ring
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ -(1 / x ^ α)) ha_lt
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
    rw [add_sub_cancel_left, div_one] at hc_eq
    have hdiff : g a - g (a + 1) = 1 / c ^ α := by linarith
    have hc_pos : 0 < c := ha_pos.trans hc_mem.1
    have hpow_le : c ^ α ≤ (a + 1) ^ α :=
      Real.rpow_le_rpow hc_pos.le hc_mem.2.le hα_pos.le
    have hdiv_le : 1 / (a + 1) ^ α ≤ 1 / c ^ α :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hc_pos α) hpow_le
    have ha1_eq : ((k + 1 + j : ℕ) : ℝ) = a + 1 := by
      dsimp [a]
      push_cast
      ring
    have ha2_eq : ((k + j + 1 : ℕ) : ℝ) = a + 1 := by
      dsimp [a]
      push_cast
      ring
    rw [ha1_eq, ha2_eq, hdiff]
    exact hdiv_le
  calc ∑ j ∈ Finset.range N, 1 / ((k + 1 + j : ℕ) : ℝ) ^ α
      ≤ ∑ j ∈ Finset.range N, (g ((k + j : ℕ) : ℝ) - g ((k + j + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = g (k : ℝ) - g ((k + N : ℕ) : ℝ) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]
          ring
    _ ≤ g (k : ℝ) := by
        have hpos : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_pos_left hk N
        have hg_nn : 0 ≤ g ((k + N : ℕ) : ℝ) := by
          dsimp [g]
          positivity
        linarith

/-- Power-law tail integral bound (`main.tex:399`): for $\alpha > 1$ and $k \ge 1$,
$\sum_{j=0}^\infty \frac{1}{(k + 1 + j)^\alpha} \le \frac{1}{\alpha - 1} k^{-\alpha + 1}$. -/
theorem tsum_rpow_tail_le {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 0 < k) :
    (∑' j : ℕ, 1 / ((k + 1 + j : ℕ) : ℝ) ^ α) ≤
      1 / (α - 1) * (k : ℝ) ^ (-α + 1) :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (sum_range_rpow_tail_le hα hk)

private theorem summable_rpow_tail {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 0 < k) :
    Summable (fun j : ℕ ↦ 1 / ((k + 1 + j : ℕ) : ℝ) ^ α) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_rpow_tail_le hα hk)

/-- Per-site two-body interaction energy from pairs of the minority symbol
`sturmianActiveSymbol φ` (`1` when $\varphi > 1/2$, `0` when $\varphi \le 1/2$) at forbidden
distances `r ∈ sturmianForbiddenPairDistances φ` containing site $n$
(`main.tex:359, 375, 398–404`). -/
noncomputable def sturmianSitePairEnergy (φ α : ℝ) (Z : ℤ → Bool) (n : ℤ) : ℝ :=
  let b := sturmianActiveSymbol φ
  ∑' r : ℕ,
    if r ∈ sturmianForbiddenPairDistances φ then
      ((if Z n = b ∧ Z (n + (r : ℤ)) = b then (1 : ℝ) else 0) +
        (if Z n = b ∧ Z (n - (r : ℤ)) = b then (1 : ℝ) else 0)) * powerLawDecay α r
    else
      0

theorem sturmianSitePairEnergy_def (φ α : ℝ) (Z : ℤ → Bool) (n : ℤ) :
    sturmianSitePairEnergy φ α Z n =
      ∑' r : ℕ,
        if r ∈ sturmianForbiddenPairDistances φ then
          ((if Z n = sturmianActiveSymbol φ ∧ Z (n + (r : ℤ)) = sturmianActiveSymbol φ
              then (1 : ℝ) else 0) +
            (if Z n = sturmianActiveSymbol φ ∧ Z (n - (r : ℤ)) = sturmianActiveSymbol φ
              then (1 : ℝ) else 0)) * powerLawDecay α r
        else
          0 := by
  rfl

theorem sturmianSitePairEnergy_nonneg (φ α : ℝ) (Z : ℤ → Bool) (n : ℤ) :
    0 ≤ sturmianSitePairEnergy φ α Z n := by
  rw [sturmianSitePairEnergy_def]
  refine tsum_nonneg fun r ↦ ?_
  by_cases hr : r ∈ sturmianForbiddenPairDistances φ
  · rw [ite_eq_left hr]
    exact mul_nonneg (by split_ifs <;> norm_num) (powerLawDecay_nonneg α r)
  · rw [ite_eq_right hr]

/-- Non-degeneracy across the entire interval $\varphi \in (0, 1)$: for every $\varphi \in (0, 1)$
(both $\varphi \in (0, 1/2)$ and $\varphi \in (1/2, 1)$) and every $\alpha > 1$, the constant
active-symbol configuration has strictly positive site pair energy (at least $2$ from nearest
neighbors at forbidden distance $r = 1$). -/
theorem sturmianSitePairEnergy_const_active_pos {φ α : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1) (hα : 1 < α)
    (n : ℤ) :
    2 ≤ sturmianSitePairEnergy φ α (fun _ ↦ sturmianActiveSymbol φ) n := by
  set Z : ℤ → Bool := fun _ ↦ sturmianActiveSymbol φ
  set f : ℕ → ℝ := fun r ↦
    if r ∈ sturmianForbiddenPairDistances φ then
      ((if Z n = sturmianActiveSymbol φ ∧ Z (n + (r : ℤ)) = sturmianActiveSymbol φ
          then (1 : ℝ) else 0) +
        (if Z n = sturmianActiveSymbol φ ∧ Z (n - (r : ℤ)) = sturmianActiveSymbol φ
          then (1 : ℝ) else 0)) * powerLawDecay α r
    else
      0
  have hf_nn : ∀ r : ℕ, 0 ≤ f r := by
    intro r; dsimp [f]
    by_cases hr : r ∈ sturmianForbiddenPairDistances φ
    · rw [ite_eq_left hr]
      exact mul_nonneg (by split_ifs <;> norm_num) (powerLawDecay_nonneg α r)
    · rw [ite_eq_right hr]
  have hf_le : ∀ r : ℕ, f r ≤ 2 * powerLawDecay α r := by
    intro r; dsimp [f]
    by_cases hr : r ∈ sturmianForbiddenPairDistances φ
    · simp only [hr, ↓reduceIte]
      have h1 : (if Z n = sturmianActiveSymbol φ ∧ Z (n + (r : ℤ)) = sturmianActiveSymbol φ
            then (1 : ℝ) else 0) +
          (if Z n = sturmianActiveSymbol φ ∧ Z (n - (r : ℤ)) = sturmianActiveSymbol φ
            then (1 : ℝ) else 0) ≤ 2 := by
        split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_right h1 (powerLawDecay_nonneg α r)
    · simp only [hr, ↓reduceIte]
      exact mul_nonneg (by norm_num) (powerLawDecay_nonneg α r)
  have hsum_dom : Summable (fun r : ℕ ↦ 2 * powerLawDecay α r) := by
    have htail : Summable (fun j : ℕ ↦ 2 * (1 / ((1 + 1 + j : ℕ) : ℝ) ^ α)) :=
      (summable_rpow_tail hα Nat.one_pos).mul_left 2
    rw [← summable_nat_add_iff 2]
    refine htail.congr fun j ↦ ?_
    rw [powerLawDecay_of_pos α (by omega), show j + 2 = 1 + 1 + j by omega]
  have hsum_f : Summable f := Summable.of_nonneg_of_le hf_nn hf_le hsum_dom
  have h1 : f 1 ≤ ∑' r : ℕ, f r := hsum_f.le_tsum 1 (fun r _ ↦ hf_nn r)
  have hf1 : f 1 = 2 := by
    dsimp [f, Z]
    rw [ite_eq_left (one_mem_sturmianForbiddenPairDistances hφ), powerLawDecay_of_pos α Nat.one_pos]
    simp
    norm_num
  rw [sturmianSitePairEnergy_def]
  linarith

/-- Total two-body interaction energy $E_1(Z([-l, l]))$ from forbidden pairs involving sites in the
symmetric window $[-l, l]$ (`main.tex:401–404`, equation (5.1)). -/
noncomputable def sturmianWindowPairEnergy (φ α : ℝ) (Z : ℤ → Bool) (l : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), sturmianSitePairEnergy φ α Z n

theorem sturmianWindowPairEnergy_def (φ α : ℝ) (Z : ℤ → Bool) (l : ℕ) :
    sturmianWindowPairEnergy φ α Z l =
      ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), sturmianSitePairEnergy φ α Z n := by
  rfl

/-- For any Sturmian configuration $X$ generated by $\varphi \in (0, 1)$, the forbidden-pair
interaction energy vanishes at every site (`main.tex:375, 403`). -/
theorem sturmianSitePairEnergy_eq_zero_of_isSturmianGeneratedBy {φ : ℝ}
    (hφ : φ ∈ Ioo (0 : ℝ) 1) (α : ℝ) {X : ℤ → Bool} (hX : IsSturmianGeneratedBy φ X) (n : ℤ) :
    sturmianSitePairEnergy φ α X n = 0 := by
  rw [sturmianSitePairEnergy_def]
  convert tsum_zero with r
  by_cases hr : r ∈ sturmianForbiddenPairDistances φ
  · have hr_pos : 0 < r := by
      by_cases hhalf : 1 / 2 < φ
      · rw [sturmianForbiddenPairDistances_of_gt_half hhalf] at hr
        exact (mem_sturmianForbiddenDistances_iff.mp hr).1
      · rw [sturmianForbiddenPairDistances_def, ite_eq_right hhalf] at hr
        exact hr.1
    have h1 : ¬ (X n = sturmianActiveSymbol φ ∧ X (n + (r : ℤ)) = sturmianActiveSymbol φ) :=
      fun ⟨hn, hnr⟩ ↦
        notMem_sturmianForbiddenPairDistances_of_active_pair hφ hX hr_pos hn hnr hr
    have h2 : ¬ (X n = sturmianActiveSymbol φ ∧ X (n - (r : ℤ)) = sturmianActiveSymbol φ) :=
      fun ⟨hn, hnr⟩ ↦ by
        have hadd : X ((n - (r : ℤ)) + (r : ℤ)) = sturmianActiveSymbol φ := by simpa using hn
        exact notMem_sturmianForbiddenPairDistances_of_active_pair hφ hX hr_pos hnr hadd hr
    simp [hr, h1, h2]
  · simp [hr]

theorem sturmianWindowPairEnergy_eq_zero_of_isSturmianGeneratedBy {φ : ℝ}
    (hφ : φ ∈ Ioo (0 : ℝ) 1) (α : ℝ) {X : ℤ → Bool} (hX : IsSturmianGeneratedBy φ X) (l : ℕ) :
    sturmianWindowPairEnergy φ α X l = 0 := by
  simp [sturmianWindowPairEnergy_def,
    sturmianSitePairEnergy_eq_zero_of_isSturmianGeneratedBy hφ α hX]

/-- Periodicity of `sturmianSitePairEnergy` on `periodicWord w`. -/
theorem sturmianSitePairEnergy_periodicWord_add_length (φ α : ℝ) (w : List Bool) (n : ℤ) :
    sturmianSitePairEnergy φ α (periodicWord w) (n + (w.length : ℤ)) =
      sturmianSitePairEnergy φ α (periodicWord w) n := by
  rw [sturmianSitePairEnergy_def, sturmianSitePairEnergy_def]
  refine tsum_congr fun r ↦ ?_
  have h1 : n + (w.length : ℤ) + (r : ℤ) = (n + (r : ℤ)) + (w.length : ℤ) := by ring
  have h2 : n + (w.length : ℤ) - (r : ℤ) = (n - (r : ℤ)) + (w.length : ℤ) := by ring
  rw [h1, h2, periodicWord_add_length, periodicWord_add_length, periodicWord_add_length]

/-- Per-site pair interaction energy bound (`main.tex:398–400`) on ALL of $\varphi \in (0, 1)$:
if $w$ has length $k > 0$ and $w \mathbin{++} w$ is a subword at $0$ of a Sturmian configuration
$X$ generated by $\varphi \in (0, 1)$, then for $\alpha > 1$ and every site $n \in \mathbb{Z}$,
`sturmianSitePairEnergy φ α (periodicWord w) n ≤ 2 / (α - 1) * (w.length : ℝ) ^ (-α + 1)`. -/
theorem sturmianSitePairEnergy_periodicWord_le {φ α : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1) (hα : 1 < α)
    {X : ℤ → Bool} (hX : IsSturmianGeneratedBy φ X) {w : List Bool} (hw : 0 < w.length)
    (hdoub : biSlice X 0 (2 * w.length) = w ++ w) (n : ℤ) :
    sturmianSitePairEnergy φ α (periodicWord w) n ≤
      2 / (α - 1) * (w.length : ℝ) ^ (-α + 1) := by
  set k : ℕ := w.length
  set b : Bool := sturmianActiveSymbol φ
  set c_ind : ℕ → ℝ := fun r ↦
    (if periodicWord w n = b ∧ periodicWord w (n + (r : ℤ)) = b then (1 : ℝ) else 0) +
      (if periodicWord w n = b ∧ periodicWord w (n - (r : ℤ)) = b then (1 : ℝ) else 0)
  have hc_le : ∀ r : ℕ, c_ind r ≤ 2 := fun r ↦ by
    dsimp [c_ind]
    split_ifs <;> norm_num
  have hc_nn : ∀ r : ℕ, 0 ≤ c_ind r := fun r ↦ by
    dsimp [c_ind]
    split_ifs <;> norm_num
  set f : ℕ → ℝ := fun r ↦
    if r ∈ sturmianForbiddenPairDistances φ then c_ind r * powerLawDecay α r else 0
  have hf_zero : ∀ r < k + 1, f r = 0 := by
    intro r hr
    dsimp [f]
    by_cases hrF : r ∈ sturmianForbiddenPairDistances φ
    · have hr_pos : 0 < r := by
        by_cases hhalf : 1 / 2 < φ
        · rw [sturmianForbiddenPairDistances_of_gt_half hhalf] at hrF
          exact (mem_sturmianForbiddenDistances_iff.mp hrF).1
        · rw [sturmianForbiddenPairDistances_def, ite_eq_right hhalf] at hrF
          exact hrF.1
      have hr_le : r ≤ w.length := by omega
      have h1 : ¬ (periodicWord w n = b ∧ periodicWord w (n + (r : ℤ)) = b) := fun ⟨hn, hnr⟩ ↦
        periodicWord_notMem_sturmianForbiddenPairDistances hφ hX hw hdoub hr_pos hr_le hn hnr hrF
      have h2 : ¬ (periodicWord w n = b ∧ periodicWord w (n - (r : ℤ)) = b) := fun ⟨hn, hnr⟩ ↦ by
        have hadd : periodicWord w ((n - (r : ℤ)) + (r : ℤ)) = b := by simpa using hn
        exact periodicWord_notMem_sturmianForbiddenPairDistances hφ hX hw hdoub hr_pos hr_le
          hnr hadd hrF
      simp [c_ind, hrF, h1, h2]
    · simp [hrF]
  have hf_nn : ∀ r : ℕ, 0 ≤ f r := fun r ↦ by
    dsimp [f]
    by_cases hr : r ∈ sturmianForbiddenPairDistances φ
    · simp only [hr, ↓reduceIte]
      exact mul_nonneg (hc_nn r) (powerLawDecay_nonneg α r)
    · simp [hr]
  have hsum_dom : Summable (fun j : ℕ ↦ 2 * (1 / ((k + 1 + j : ℕ) : ℝ) ^ α)) :=
    (summable_rpow_tail hα hw).mul_left 2
  have hterm_le : ∀ j : ℕ, f (j + (k + 1)) ≤ 2 * (1 / ((k + 1 + j : ℕ) : ℝ) ^ α) := by
    intro j
    dsimp [f]
    by_cases hr : j + (k + 1) ∈ sturmianForbiddenPairDistances φ
    · simp only [hr, ↓reduceIte]
      rw [powerLawDecay_of_pos α (by omega), show j + (k + 1) = k + 1 + j by omega]
      exact mul_le_mul_of_nonneg_right (hc_le _) (by positivity)
    · simp only [hr, ↓reduceIte]
      positivity
  have hsum_shift : Summable (fun j : ℕ ↦ f (j + (k + 1))) :=
    Summable.of_nonneg_of_le (fun j ↦ hf_nn _) hterm_le hsum_dom
  have hsum_f : Summable f := (summable_nat_add_iff (k + 1)).mp hsum_shift
  have hsplit := hsum_f.sum_add_tsum_nat_add (k + 1)
  have hfin_zero : ∑ r ∈ Finset.range (k + 1), f r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ hf_zero r (Finset.mem_range.mp hr)
  rw [hfin_zero, zero_add] at hsplit
  have heq_f : sturmianSitePairEnergy φ α (periodicWord w) n = ∑' r : ℕ, f r := rfl
  rw [heq_f, ← hsplit]
  calc ∑' j : ℕ, f (j + (k + 1))
      ≤ ∑' j : ℕ, 2 * (1 / ((k + 1 + j : ℕ) : ℝ) ^ α) :=
        hsum_shift.tsum_le_tsum hterm_le hsum_dom
    _ = 2 * ∑' j : ℕ, 1 / ((k + 1 + j : ℕ) : ℝ) ^ α := tsum_mul_left
    _ ≤ 2 * (1 / (α - 1) * (k : ℝ) ^ (-α + 1)) :=
        mul_le_mul_of_nonneg_left (tsum_rpow_tail_le hα hw) (by norm_num)
    _ = 2 / (α - 1) * (k : ℝ) ^ (-α + 1) := by ring

/-- Equation (5.1) (`main.tex:402–404`): for any Sturmian configuration $X$
generated by $\varphi \in (0, 1)$, word $w$ of length $k > 0$ whose doubling $w \mathbin{++} w$ is
`biSlice X 0 (2 * k)`, $\alpha > 1$, and symmetric window $[-l, l]$:
$E_1(Y_w([-l, l])) - E_1(X([-l, l])) = E_1(Y_w([-l, l])) \le (2l + 1) \frac{2}{\alpha - 1}
k^{-\alpha + 1}$. -/
theorem sturmianWindowPairEnergy_periodicWord_le {φ α : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1) (hα : 1 < α)
    {X : ℤ → Bool} (hX : IsSturmianGeneratedBy φ X) {w : List Bool} (hw : 0 < w.length)
    (hdoub : biSlice X 0 (2 * w.length) = w ++ w) (l : ℕ) :
    sturmianWindowPairEnergy φ α (periodicWord w) l - sturmianWindowPairEnergy φ α X l =
        sturmianWindowPairEnergy φ α (periodicWord w) l ∧
      sturmianWindowPairEnergy φ α (periodicWord w) l ≤
        (2 * (l : ℝ) + 1) * (2 / (α - 1) * (w.length : ℝ) ^ (-α + 1)) := by
  refine ⟨by rw [sturmianWindowPairEnergy_eq_zero_of_isSturmianGeneratedBy hφ α hX l, sub_zero], ?_⟩
  rw [sturmianWindowPairEnergy_def]
  calc ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), sturmianSitePairEnergy φ α (periodicWord w) n
      ≤ ∑ _n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
          (2 / (α - 1) * (w.length : ℝ) ^ (-α + 1)) :=
        Finset.sum_le_sum fun n _ ↦
          sturmianSitePairEnergy_periodicWord_le hφ hα hX hw hdoub n
    _ = ((Finset.Icc (-(l : ℤ)) (l : ℤ)).card : ℝ) *
          (2 / (α - 1) * (w.length : ℝ) ^ (-α + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * (l : ℝ) + 1) * (2 / (α - 1) * (w.length : ℝ) ^ (-α + 1)) := by
        have hcard : (Finset.Icc (-(l : ℤ)) (l : ℤ)).card = 2 * l + 1 := by
          rw [Int.card_Icc]; omega
        rw [hcard]; push_cast; ring

/-! ### 4. Word Frequencies for Sturmian and Periodic Configurations -/

/-- Exact indicator identity via consecutive floors for $\varphi \in (0, 1)$:
$1 - (\lfloor x + n\varphi\rfloor - \lfloor x + (n - 1)\varphi\rfloor) = 1$ iff
`sturmianConfig φ x n = true`, and $0$ otherwise. -/
private theorem sturmianConfig_indicator_eq_floor_sub {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1)
    (x : ℝ) (n : ℤ) :
    (if sturmianConfig φ x n = true then (1 : ℤ) else 0) =
      1 - (⌊x + (n : ℝ) * φ⌋ - ⌊x + ((n - 1 : ℤ) : ℝ) * φ⌋) := by
  set u : ℝ := x + (n : ℝ) * φ
  have hu_prev : x + ((n - 1 : ℤ) : ℝ) * φ = u - φ := by
    dsimp [u]; push_cast; ring
  rw [hu_prev]
  have hfl := Int.fract_add_floor u
  have hf0 : 0 ≤ Int.fract u := Int.fract_nonneg u
  have hf1 : Int.fract u < 1 := Int.fract_lt_one u
  by_cases h : sturmianConfig φ x n = true
  · have hge : φ ≤ Int.fract u := sturmianConfig_eq_true_iff.mp h
    have hfl_prev : ⌊u - φ⌋ = ⌊u⌋ := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith [hφ.1, hφ.2]
    rw [ite_eq_left h, hfl_prev]
    ring
  · have hfalse : sturmianConfig φ x n = false := Bool.eq_false_iff.mpr h
    have hlt : Int.fract u < φ := sturmianConfig_eq_false_iff.mp hfalse
    have hfl_prev : ⌊u - φ⌋ = ⌊u⌋ - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hφ.1, hφ.2]
    rw [ite_eq_right h, hfl_prev]
    ring

/-- Exact telescoping formula for the particle count of `sturmianConfig φ x` on any segment
$[a, a + L) \subset \mathbb{Z}$. -/
theorem segmentParticleCount_sturmianConfig_eq {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1)
    (x : ℝ) (a : ℤ) (L : ℕ) :
    (segmentParticleCount (sturmianConfig φ x) a L : ℤ) =
      (L : ℤ) - (⌊x + (a + (L : ℤ) - 1 : ℝ) * φ⌋ - ⌊x + (a - 1 : ℝ) * φ⌋) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [segmentParticleCount_succ, Nat.cast_add, ih]
    have hind := sturmianConfig_indicator_eq_floor_sub hφ x (a + (L : ℤ))
    rw [apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, hind]
    have heq1 : ((a + (L : ℤ) : ℤ) : ℝ) = (a : ℝ) + ((L + 1 : ℕ) : ℝ) - 1 := by
      push_cast; ring
    have heq2 : ((a + (L : ℤ) - 1 : ℤ) : ℝ) = (a : ℝ) + (L : ℝ) - 1 := by
      push_cast; ring
    rw [heq1, heq2]
    push_cast
    ring

/-- Uniform fluctuation bound $< 1$ for the particle count of `sturmianConfig φ x` on every segment
$[a, a + L) \subset \mathbb{Z}$ (`main.tex:112, 405`). -/
theorem segmentParticleCount_sturmianConfig_abs_lt {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1)
    (x : ℝ) (a : ℤ) (L : ℕ) :
    |(segmentParticleCount (sturmianConfig φ x) a L : ℝ) - (1 - φ) * (L : ℝ)| < 1 := by
  have heq : (segmentParticleCount (sturmianConfig φ x) a L : ℝ) =
      (L : ℝ) - ((⌊x + (a + (L : ℤ) - 1 : ℝ) * φ⌋ : ℝ) - (⌊x + (a - 1 : ℝ) * φ⌋ : ℝ)) := by
    exact_mod_cast segmentParticleCount_sturmianConfig_eq hφ x a L
  set u := x + (a + (L : ℤ) - 1 : ℝ) * φ
  set v := x + (a - 1 : ℝ) * φ
  have huv : u - v = (L : ℝ) * φ := by dsimp [u, v]; push_cast; ring
  have hu1 : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have hu2 : u - 1 < (⌊u⌋ : ℝ) := Int.sub_one_lt_floor u
  have hv1 : (⌊v⌋ : ℝ) ≤ v := Int.floor_le v
  have hv2 : v - 1 < (⌊v⌋ : ℝ) := Int.sub_one_lt_floor v
  rw [heq, abs_lt]
  constructor <;> linarith

/-- Frequency $\xi(X) = 1 - \varphi$ of $1$'s in a Sturmian configuration generated by $\varphi$
(`main.tex:405`). -/
def sturmianOneFrequency (φ : ℝ) : ℝ :=
  1 - φ

theorem sturmianOneFrequency_def (φ : ℝ) :
    sturmianOneFrequency φ = 1 - φ := by
  rfl

/-- Every Sturmian configuration `sturmianConfig φ x` with $\varphi \in (0, 1)$ has asymptotic
particle frequency `HasWordFrequency (sturmianConfig φ x) [true] (1 - φ)` (`main.tex:405`). -/
theorem hasWordFrequency_sturmianConfig_singleton_true {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasWordFrequency (sturmianConfig φ x) [true] (sturmianOneFrequency φ) := by
  rw [hasWordFrequency_iff_two_mul_add_one, sturmianOneFrequency_def]
  have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (2 * (N : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
          tendsto_const_nhds)
    simpa [one_div] using h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, symmWordCount_singleton_true]
  have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have habs := segmentParticleCount_sturmianConfig_abs_lt hφ x (-(N : ℤ)) (2 * N + 1)
  have hrew :
      (segmentParticleCount (sturmianConfig φ x) (-(N : ℤ)) (2 * N + 1) : ℝ) /
          (2 * (N : ℝ) + 1) - (1 - φ) =
        ((segmentParticleCount (sturmianConfig φ x) (-(N : ℤ)) (2 * N + 1) : ℝ) -
          (1 - φ) * ((2 * N + 1 : ℕ) : ℝ)) / (2 * (N : ℝ) + 1) := by
    push_cast
    field_simp [hpos.ne']
  rw [hrew, abs_div, abs_of_pos hpos]
  have hlt : |(segmentParticleCount (sturmianConfig φ x) (-(N : ℤ)) (2 * N + 1) : ℝ) -
      (1 - φ) * ((2 * N + 1 : ℕ) : ℝ)| / (2 * (N : ℝ) + 1) <
      1 / (2 * (N : ℝ) + 1) :=
    div_lt_div_of_pos_right habs hpos
  have hN_est := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hpos)] at hN_est
  exact hlt.trans hN_est

/-- Every Sturmian configuration `sturmianConfig φ x` with $\varphi \in (0, 1)$ satisfies the
particle strict boundary condition (`main.tex:112`). -/
theorem hasParticleStrictBoundaryCondition_sturmianConfig {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1)
    (x : ℝ) :
    HasParticleStrictBoundaryCondition (sturmianConfig φ x) := by
  rw [hasParticleStrictBoundaryCondition_iff]
  exact ⟨1 - φ, hasWordFrequency_sturmianConfig_singleton_true hφ x, 1, one_pos,
    segmentParticleCount_sturmianConfig_abs_lt hφ x⟩

/-- Frequency $\xi(Y_w) = n(w) / \lvert w\rvert$ of $1$'s in the periodic configuration
`periodicWord w` (`main.tex:405`). -/
noncomputable def periodicOneFrequency (w : List Bool) : ℝ :=
  (w.count true : ℝ) / (w.length : ℝ)

theorem periodicOneFrequency_def (w : List Bool) :
    periodicOneFrequency w = (w.count true : ℝ) / (w.length : ℝ) := by
  rfl

/-- Any periodic real-valued function `f : ℤ → ℝ` with period `k > 0` has the same sum over every
block `[a, a + k)` of length `k` as over `[0, k)`. -/
private theorem sum_range_periodic {f : ℤ → ℝ} {k : ℕ} (hk : 0 < k)
    (hper : ∀ n : ℤ, f (n + (k : ℤ)) = f n) (a : ℤ) :
    ∑ j ∈ Finset.range k, f (a + (j : ℤ)) = ∑ j ∈ Finset.range k, f (j : ℤ) := by
  have hmod_eq : ∀ n : ℤ, f n = f (n % (k : ℤ)) := by
    intro n
    have hk_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
    have hdiv := Int.mul_ediv_add_emod n (k : ℤ)
    have hshift : ∀ (m : ℤ) (x : ℤ), f (x + m * (k : ℤ)) = f x := by
      intro m
      induction m using Int.induction_on with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        rw [show x + ((m : ℤ) + 1) * (k : ℤ) = (x + (m : ℤ) * (k : ℤ)) + (k : ℤ) by ring,
          hper, ih]
      | pred m ih =>
        intro x
        have hback : ∀ y : ℤ, f (y - (k : ℤ)) = f y := fun y ↦ by
          have := hper (y - (k : ℤ))
          simpa using this.symm
        rw [show x + (-(m : ℤ) - 1) * (k : ℤ) = (x + (-(m : ℤ)) * (k : ℤ)) - (k : ℤ) by ring,
          hback, ih]
    have hn : n = n % (k : ℤ) + (n / (k : ℤ)) * (k : ℤ) := by linarith
    conv_lhs => rw [hn]
    exact hshift (n / (k : ℤ)) (n % (k : ℤ))
  have hk_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
  refine Finset.sum_bij (fun (j : ℕ) _ ↦ ((a + (j : ℤ)) % (k : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_range]
    have hlt : (a + (j : ℤ)) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ hk_pos
    have hnn : 0 ≤ (a + (j : ℤ)) % (k : ℤ) := Int.emod_nonneg _ hk_pos.ne'
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    have hnn1 : 0 ≤ (a + (j₁ : ℤ)) % (k : ℤ) := Int.emod_nonneg _ hk_pos.ne'
    have hnn2 : 0 ≤ (a + (j₂ : ℤ)) % (k : ℤ) := Int.emod_nonneg _ hk_pos.ne'
    have hmod : (a + (j₁ : ℤ)) % (k : ℤ) = (a + (j₂ : ℤ)) % (k : ℤ) := by
      have h1 : (((a + (j₁ : ℤ)) % (k : ℤ)).toNat : ℤ) = (a + (j₁ : ℤ)) % (k : ℤ) :=
        Int.toNat_of_nonneg hnn1
      have h2 : (((a + (j₂ : ℤ)) % (k : ℤ)).toNat : ℤ) = (a + (j₂ : ℤ)) % (k : ℤ) :=
        Int.toNat_of_nonneg hnn2
      omega
    have hdvd : (k : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := by
      have hsub : ((a + (j₁ : ℤ)) - (a + (j₂ : ℤ))) % (k : ℤ) = 0 := by
        rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
      have hd := Int.dvd_of_emod_eq_zero hsub
      simpa using hd
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : q ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ q := by omega
        nlinarith
    subst hq0
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    set j : ℕ := (((r : ℤ) - a) % (k : ℤ)).toNat
    have hnn : 0 ≤ ((r : ℤ) - a) % (k : ℤ) := Int.emod_nonneg _ hk_pos.ne'
    have hlt : ((r : ℤ) - a) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ hk_pos
    have hj_lt : j < k := by omega
    refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    have hj_eq : (j : ℤ) = ((r : ℤ) - a) % (k : ℤ) := Int.toNat_of_nonneg hnn
    have hmod : (a + (j : ℤ)) % (k : ℤ) = (r : ℤ) := by
      rw [hj_eq, Int.add_emod, Int.emod_emod, ← Int.add_emod,
        show a + ((r : ℤ) - a) = (r : ℤ) by ring]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg r) (by exact_mod_cast hr)
    rw [hmod, Int.toNat_natCast]
  · intro j _
    have hnn : 0 ≤ (a + (j : ℤ)) % (k : ℤ) := Int.emod_nonneg _ hk_pos.ne'
    have hcast : (((a + (j : ℤ)) % (k : ℤ)).toNat : ℤ) = (a + (j : ℤ)) % (k : ℤ) :=
      Int.toNat_of_nonneg hnn
    rw [hcast]
    exact hmod_eq (a + (j : ℤ))

/-- Average-value convergence for any nonnegative bounded $k$-periodic function $f : \mathbb{Z} \to
\mathbb{R}$ over symmetric windows $[-l, l]$ as $l \to \infty$. -/
private theorem tendsto_Icc_avg_periodic {f : ℤ → ℝ} {k : ℕ} (hk : 0 < k)
    (hper : ∀ n : ℤ, f (n + (k : ℤ)) = f n)
    (hnn : ∀ n : ℤ, 0 ≤ f n) {M : ℝ} (hM : ∀ n : ℤ, f n ≤ M) :
    Tendsto
      (fun l : ℕ ↦ (∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), f n) / (2 * (l : ℝ) + 1))
      atTop (𝓝 ((∑ j ∈ Finset.range k, f (j : ℤ)) / (k : ℝ))) := by
  set S₀ : ℝ := ∑ j ∈ Finset.range k, f (j : ℤ)
  set μ : ℝ := S₀ / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun j _ ↦ hnn _
  have hS₀_le : S₀ ≤ (k : ℝ) * M := by
    calc S₀ ≤ ∑ _j ∈ Finset.range k, M := Finset.sum_le_sum fun j _ ↦ hM _
      _ = (k : ℝ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hμ_nn : 0 ≤ μ := div_nonneg hS₀_nn hk_pos.le
  have hμ_le : μ ≤ M := by
    rw [div_le_iff₀ hk_pos]; linarith
  have hM_nn : 0 ≤ M := (hnn 0).trans (hM 0)
  have hblock : ∀ (a : ℤ) (q : ℕ),
      ∑ j ∈ Finset.range (q * k), f (a + (j : ℤ)) = (q : ℝ) * S₀ := by
    intro a q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have htail : ∑ x ∈ Finset.range k, f (a + ((q * k + x : ℕ) : ℤ)) = S₀ := by
        have hrew : ∀ x : ℕ, a + ((q * k + x : ℕ) : ℤ) = (a + ((q * k : ℕ) : ℤ)) + (x : ℤ) := by
          intro x; push_cast; ring
        simp_rw [hrew]
        exact sum_range_periodic hk hper (a + ((q * k : ℕ) : ℤ))
      rw [htail]
      push_cast
      ring
  have hseg_bound : ∀ (a : ℤ) (L : ℕ),
      |(∑ j ∈ Finset.range L, f (a + (j : ℤ))) - μ * (L : ℝ)| ≤ (k : ℝ) * M := by
    intro a L
    set q : ℕ := L / k
    set r : ℕ := L % k
    have hL : L = q * k + r := by
      dsimp [q, r]
      rw [mul_comm, Nat.div_add_mod]
    have hr_lt : r < k := Nat.mod_lt L hk
    have hsum_split : ∑ j ∈ Finset.range L, f (a + (j : ℤ)) =
        (q : ℝ) * S₀ + ∑ x ∈ Finset.range r, f (a + ((q * k : ℕ) : ℤ) + (x : ℤ)) := by
      conv_lhs => rw [hL]
      rw [Finset.sum_range_add, hblock a q]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1; push_cast; ring
    have hrem_nn : 0 ≤ ∑ x ∈ Finset.range r, f (a + ((q * k : ℕ) : ℤ) + (x : ℤ)) :=
      Finset.sum_nonneg fun x _ ↦ hnn _
    have hrem_le : ∑ x ∈ Finset.range r, f (a + ((q * k : ℕ) : ℤ) + (x : ℤ)) ≤ (r : ℝ) * M := by
      calc _ ≤ ∑ _x ∈ Finset.range r, M := Finset.sum_le_sum fun x _ ↦ hM _
        _ = (r : ℝ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hμL : μ * (L : ℝ) = (q : ℝ) * S₀ + μ * (r : ℝ) := by
      have hLcast : (L : ℝ) = (q : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast hL
      rw [hLcast]
      dsimp [μ]
      field_simp [hk_pos.ne']
    rw [hsum_split, hμL]
    have hr_le : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_lt.le
    rw [abs_le]
    constructor <;> nlinarith
  have hlim : Tendsto (fun l : ℕ ↦ ((k : ℝ) * M + 1) / (2 * (l : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun l : ℕ ↦ (2 * (l : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
          tendsto_const_nhds)
    simpa [div_eq_mul_inv] using h1.const_mul ((k : ℝ) * M + 1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨N₀, fun l hl ↦ ?_⟩
  rw [Real.dist_eq]
  have hpos : (0 : ℝ) < 2 * (l : ℝ) + 1 := by positivity
  have hIcc_eq : ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), f n =
      ∑ j ∈ Finset.range (2 * l + 1), f (-(l : ℤ) + (j : ℤ)) := by
    symm
    refine Finset.sum_bij (fun (j : ℕ) _ ↦ -(l : ℤ) + (j : ℤ)) ?_ (fun _ _ _ _ h ↦ by omega) ?_
      (fun _ _ ↦ rfl)
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact ⟨(n + (l : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hIcc_eq]
  have hrew :
      (∑ j ∈ Finset.range (2 * l + 1), f (-(l : ℤ) + (j : ℤ))) / (2 * (l : ℝ) + 1) - μ =
        ((∑ j ∈ Finset.range (2 * l + 1), f (-(l : ℤ) + (j : ℤ))) -
          μ * ((2 * l + 1 : ℕ) : ℝ)) / (2 * (l : ℝ) + 1) := by
    push_cast
    field_simp [hpos.ne']
  rw [hrew, abs_div, abs_of_pos hpos]
  have hb := hseg_bound (-(l : ℤ)) (2 * l + 1)
  have hlt : |(∑ j ∈ Finset.range (2 * l + 1), f (-(l : ℤ) + (j : ℤ))) -
      μ * ((2 * l + 1 : ℕ) : ℝ)| / (2 * (l : ℝ) + 1) <
      ((k : ℝ) * M + 1) / (2 * (l : ℝ) + 1) :=
    div_lt_div_of_pos_right (by linarith) hpos
  have hN_est := hN₀ l hl
  have hnum_pos : 0 < (k : ℝ) * M + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hnum_pos hpos)] at hN_est
  exact hlt.trans hN_est

/-- Particle count of `periodicWord w` over any full period `[a, a + w.length)` equals
`w.count true`. -/
theorem segmentParticleCount_periodicWord_length {w : List Bool} (hw : 0 < w.length) (a : ℤ) :
    segmentParticleCount (periodicWord w) a w.length = w.count true := by
  have hreal : (segmentParticleCount (periodicWord w) a w.length : ℝ) = (w.count true : ℝ) := by
    have hsum : ∀ x : ℤ, (segmentParticleCount (periodicWord w) x w.length : ℝ) =
        ∑ j ∈ Finset.range w.length,
          if periodicWord w (x + (j : ℤ)) = true then (1 : ℝ) else 0 := by
      intro x
      rw [segmentParticleCount_def, Finset.sum_boole]
    have hper : ∀ n : ℤ,
        (if periodicWord w (n + (w.length : ℤ)) = true then (1 : ℝ) else 0) =
          (if periodicWord w n = true then (1 : ℝ) else 0) := fun n ↦ by
      rw [periodicWord_add_length]
    rw [hsum a,
      sum_range_periodic (f := fun n : ℤ ↦ if periodicWord w n = true then (1 : ℝ) else 0)
        hw hper a]
    have h0 : ∑ j ∈ Finset.range w.length,
        (if periodicWord w (j : ℤ) = true then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.range w.length, (if w[j]? = some true then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [periodicWord_natCast_of_lt hj, List.getElem?_eq_getElem hj]
      simp
    rw [h0]
    have hcount : w.count true =
        ((Finset.range w.length).filter (fun j : ℕ ↦ w[j]? = some true)).card := by
      clear hsum hper h0 a hw
      induction w with
      | nil => simp
      | cons b t ih =>
        rw [List.length_cons, List.count_cons, ih]
        have hsplit : ((Finset.range (t.length + 1)).filter
            (fun j : ℕ ↦ (b :: t)[j]? = some true)).card =
            (if b = true then 1 else 0) +
              ((Finset.range t.length).filter (fun j : ℕ ↦ t[j]? = some true)).card := by
          have h0 : (Finset.range (t.length + 1)).filter (fun j : ℕ ↦ (b :: t)[j]? = some true) =
              (if b = true then {0} else ∅) ∪
                ((Finset.range t.length).filter
                  (fun j : ℕ ↦ t[j]? = some true)).image Nat.succ := by
            ext j
            rcases j with _ | j
            · simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
                List.getElem?_cons_zero, Option.some.injEq, Finset.mem_union, Finset.mem_image,
                Nat.succ_ne_zero, and_false, exists_false, or_false]
              split_ifs with hb <;> simp [hb]
            · simp only [Finset.mem_filter, Finset.mem_range, Nat.succ_lt_succ_iff,
                List.getElem?_cons_succ, Finset.mem_union, Finset.mem_image,
                Nat.succ_inj, exists_eq_right]
              split_ifs <;> simp
          rw [h0, Finset.card_union_of_disjoint]
          · rw [Finset.card_image_of_injective _ Nat.succ_injective]
            split_ifs <;> simp
          · split_ifs
            · simp
            · exact Finset.disjoint_empty_left _
        rw [hsplit]
        cases b <;> simp [Nat.add_comm]
    rw [hcount, Finset.sum_boole]
  exact_mod_cast hreal

/-- Uniform fluctuation bound `≤ w.length` for the particle count of `periodicWord w` on every
segment `[a, a + L)`. -/
theorem segmentParticleCount_periodicWord_abs_le {w : List Bool} (hw : 0 < w.length)
    (a : ℤ) (L : ℕ) :
    |(segmentParticleCount (periodicWord w) a L : ℝ) - periodicOneFrequency w * (L : ℝ)| ≤
      (w.length : ℝ) := by
  set k : ℕ := w.length
  set q : ℕ := L / k
  set r : ℕ := L % k
  have hL : L = q * k + r := by
    dsimp [q, r]
    rw [mul_comm, Nat.div_add_mod]
  have hr_lt : r < k := Nat.mod_lt L hw
  have hblock : ∀ m : ℕ,
      segmentParticleCount (periodicWord w) a (m * k) = m * w.count true := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, segmentParticleCount_add, ih, segmentParticleCount_periodicWord_length hw]
      ring
  have hsplit : segmentParticleCount (periodicWord w) a L =
      q * w.count true + segmentParticleCount (periodicWord w) (a + ((q * k : ℕ) : ℤ)) r := by
    conv_lhs => rw [hL]
    rw [segmentParticleCount_add, hblock q]
  have hrem_le : segmentParticleCount (periodicWord w) (a + ((q * k : ℕ) : ℤ)) r ≤ r :=
    segmentParticleCount_le _ _ _
  have hfreq_le : periodicOneFrequency w ≤ 1 := by
    rw [periodicOneFrequency_def, div_le_one (Nat.cast_pos.mpr hw)]
    exact_mod_cast List.count_le_length
  have hfreq_nn : 0 ≤ periodicOneFrequency w := by
    rw [periodicOneFrequency_def]; positivity
  have hprod : periodicOneFrequency w * (L : ℝ) =
      (q : ℝ) * (w.count true : ℝ) + periodicOneFrequency w * (r : ℝ) := by
    have hLcast : (L : ℝ) = (q : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast hL
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hw
    rw [hLcast, periodicOneFrequency_def]
    dsimp only [k] at hk_pos ⊢
    field_simp [hk_pos.ne']
  have hsplit_r : (segmentParticleCount (periodicWord w) a L : ℝ) =
      (q : ℝ) * (w.count true : ℝ) +
        (segmentParticleCount (periodicWord w) (a + ((q * k : ℕ) : ℤ)) r : ℝ) := by
    exact_mod_cast hsplit
  have hr_le : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_lt.le
  have hrem_le_r : (segmentParticleCount (periodicWord w) (a + ((q * k : ℕ) : ℤ)) r : ℝ) ≤
      (r : ℝ) := by exact_mod_cast hrem_le
  rw [hsplit_r, hprod, abs_le]
  constructor <;> nlinarith

/-- Every periodic configuration `periodicWord w` with `0 < w.length` has asymptotic particle
frequency `HasWordFrequency (periodicWord w) [true] (periodicOneFrequency w)` (`main.tex:405`). -/
theorem hasWordFrequency_periodicWord_singleton_true {w : List Bool} (hw : 0 < w.length) :
    HasWordFrequency (periodicWord w) [true] (periodicOneFrequency w) := by
  rw [hasWordFrequency_iff_two_mul_add_one]
  have hlim : Tendsto (fun N : ℕ ↦ ((w.length : ℝ) + 1) / (2 * (N : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
          tendsto_const_nhds)
    simpa [div_eq_mul_inv] using h1.const_mul ((w.length : ℝ) + 1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, symmWordCount_singleton_true]
  have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have habs := segmentParticleCount_periodicWord_abs_le hw (-(N : ℤ)) (2 * N + 1)
  have hrew :
      (segmentParticleCount (periodicWord w) (-(N : ℤ)) (2 * N + 1) : ℝ) /
          (2 * (N : ℝ) + 1) - periodicOneFrequency w =
        ((segmentParticleCount (periodicWord w) (-(N : ℤ)) (2 * N + 1) : ℝ) -
          periodicOneFrequency w * ((2 * N + 1 : ℕ) : ℝ)) / (2 * (N : ℝ) + 1) := by
    push_cast
    field_simp [hpos.ne']
  rw [hrew, abs_div, abs_of_pos hpos]
  have hlt : |(segmentParticleCount (periodicWord w) (-(N : ℤ)) (2 * N + 1) : ℝ) -
      periodicOneFrequency w * ((2 * N + 1 : ℕ) : ℝ)| / (2 * (N : ℝ) + 1) <
      ((w.length : ℝ) + 1) / (2 * (N : ℝ) + 1) :=
    div_lt_div_of_pos_right (by linarith) hpos
  have hN_est := hN₀ N hN
  have hnum_pos : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hnum_pos hpos)] at hN_est
  exact hlt.trans hN_est

/-- Badly approximable frequency gap (`main.tex:405–406`): if $\varphi$ is badly approximable,
there exists $c > 0$ such that for every nonempty word $w$ of length $k = \lvert w\rvert > 0$,
$\lvert \xi(Y_w) - \xi(X)\rvert = \left\lvert \frac{n(w) - k}{k} + \varphi\right\rvert >
\frac{c}{k^2}$. -/
theorem badlyApproximable_periodicOneFrequency_sub_gt {φ : ℝ}
    (hφ : TauCeti.BadlyApproximable φ) :
    ∃ c > (0 : ℝ), ∀ w : List Bool, 0 < w.length →
      |periodicOneFrequency w - sturmianOneFrequency φ| =
          |((w.count true : ℤ) - (w.length : ℤ) : ℝ) / (w.length : ℝ) + φ| ∧
        c / (w.length : ℝ) ^ 2 < |periodicOneFrequency w - sturmianOneFrequency φ| := by
  obtain ⟨c, hc, hbound⟩ := badlyApproximable_iff_forall_int_nat.mp hφ
  refine ⟨c, hc, fun w hw ↦ ?_⟩
  have hlen_pos : (0 : ℝ) < (w.length : ℝ) := Nat.cast_pos.mpr hw
  have hrew : periodicOneFrequency w - sturmianOneFrequency φ =
      ((w.count true : ℤ) - (w.length : ℤ) : ℝ) / (w.length : ℝ) + φ := by
    rw [periodicOneFrequency_def, sturmianOneFrequency_def]
    push_cast
    field_simp [hlen_pos.ne']
    ring
  refine ⟨congrArg abs hrew, ?_⟩
  have hneg : periodicOneFrequency w - sturmianOneFrequency φ =
      φ - (((w.length : ℤ) - (w.count true : ℤ) : ℤ) : ℝ) / (w.length : ℝ) := by
    rw [hrew]
    push_cast
    ring
  rw [hneg]
  exact hbound ((w.length : ℤ) - (w.count true : ℤ)) w.length hw

/-! ### 5. Finite-Window Equation (5.2), Energy-Density Limits, and Theorem 5.6 -/

/-- Finite-window chemical potential energy $E_2(Z([-l, l])) = -\mu \cdot n_1(Z([-l, l]))$ on the
symmetric window $[-l, l]$ (`main.tex:408–416`). -/
def sturmianWindowChemEnergy (μ : ℝ) (Z : ℤ → Bool) (l : ℕ) : ℝ :=
  -μ * (symmWordCount Z [true] l : ℝ)

theorem sturmianWindowChemEnergy_def (μ : ℝ) (Z : ℤ → Bool) (l : ℕ) :
    sturmianWindowChemEnergy μ Z l = -μ * (symmWordCount Z [true] l : ℝ) := by
  rfl

/-- Total finite-window energy $E(Z([-l, l])) = E_1(Z([-l, l])) + E_2(Z([-l, l]))$ on the
symmetric window $[-l, l]$ (`main.tex:418–425`). -/
noncomputable def sturmianWindowTotalEnergy (φ α μ : ℝ) (Z : ℤ → Bool) (l : ℕ) : ℝ :=
  sturmianWindowPairEnergy φ α Z l + sturmianWindowChemEnergy μ Z l

theorem sturmianWindowTotalEnergy_def (φ α μ : ℝ) (Z : ℤ → Bool) (l : ℕ) :
    sturmianWindowTotalEnergy φ α μ Z l =
      sturmianWindowPairEnergy φ α Z l + sturmianWindowChemEnergy μ Z l := by
  rfl

/-- Energy density $\rho(X) = -\mu (1 - \varphi)$ of a Sturmian ground state $X$ generated by
$\varphi$ under a chemical potential $\mu$ (`main.tex:421–425`). -/
def sturmianGroundStateEnergyDensity (φ μ : ℝ) : ℝ :=
  -μ * sturmianOneFrequency φ

theorem sturmianGroundStateEnergyDensity_def (φ μ : ℝ) :
    sturmianGroundStateEnergyDensity φ μ = -μ * sturmianOneFrequency φ := by
  rfl

/-- Average two-body pair interaction energy density per site of `periodicWord w` over one period
(`main.tex:421–425`). -/
noncomputable def periodicPairEnergyDensity (φ α : ℝ) (w : List Bool) : ℝ :=
  (∑ j ∈ Finset.range w.length, sturmianSitePairEnergy φ α (periodicWord w) (j : ℤ)) /
    (w.length : ℝ)

theorem periodicPairEnergyDensity_def (φ α : ℝ) (w : List Bool) :
    periodicPairEnergyDensity φ α w =
      (∑ j ∈ Finset.range w.length, sturmianSitePairEnergy φ α (periodicWord w) (j : ℤ)) /
        (w.length : ℝ) := by
  rfl

/-- Energy density $\rho(Y_w)$ of the periodic configuration `periodicWord w` under slope $\varphi$,
power-law exponent $\alpha$, and chemical potential $\mu$ (`main.tex:421–425`). -/
noncomputable def periodicCandidateEnergyDensity (φ α μ : ℝ) (w : List Bool) : ℝ :=
  periodicPairEnergyDensity φ α w - μ * periodicOneFrequency w

theorem periodicCandidateEnergyDensity_def (φ α μ : ℝ) (w : List Bool) :
    periodicCandidateEnergyDensity φ α μ w =
      periodicPairEnergyDensity φ α w - μ * periodicOneFrequency w := by
  rfl

/-- The finite-window pair interaction energy density $E_1(Y_w([-l, l])) / (2l + 1)$ converges to
`periodicPairEnergyDensity φ α w` as $l \to \infty$ (`main.tex:421–425`). -/
theorem tendsto_sturmianWindowPairEnergy_periodicWord_div {φ α : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1)
    (hα : 1 < α) {X : ℤ → Bool} (hX : IsSturmianGeneratedBy φ X) {w : List Bool}
    (hw : 0 < w.length) (hdoub : biSlice X 0 (2 * w.length) = w ++ w) :
    Tendsto
      (fun l : ℕ ↦ sturmianWindowPairEnergy φ α (periodicWord w) l / (2 * (l : ℝ) + 1))
      atTop (𝓝 (periodicPairEnergyDensity φ α w)) := by
  rw [periodicPairEnergyDensity_def]
  exact tendsto_Icc_avg_periodic hw
    (sturmianSitePairEnergy_periodicWord_add_length φ α w)
    (sturmianSitePairEnergy_nonneg φ α (periodicWord w))
    (sturmianSitePairEnergy_periodicWord_le hφ hα hX hw hdoub)

/-- The finite-window total energy density $E(X([-l, l])) / (2l + 1)$ of a Sturmian configuration
$X$ generated by $\varphi \in (0, 1)$ converges to `sturmianGroundStateEnergyDensity φ μ` as
$l \to \infty$ (`main.tex:421–425`). -/
theorem tendsto_sturmianWindowTotalEnergy_sturmian_div {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1)
    (α μ : ℝ) {X : ℤ → Bool} (hX : IsSturmianGeneratedBy φ X) :
    Tendsto
      (fun l : ℕ ↦ sturmianWindowTotalEnergy φ α μ X l / (2 * (l : ℝ) + 1))
      atTop (𝓝 (sturmianGroundStateEnergyDensity φ μ)) := by
  rcases isSturmianGeneratedBy_iff.mp hX with ⟨x, rfl⟩
  have hfreq := (hasWordFrequency_iff_two_mul_add_one (sturmianConfig φ x) [true]
    (sturmianOneFrequency φ)).mp (hasWordFrequency_sturmianConfig_singleton_true hφ x)
  have hmul := hfreq.const_mul (-μ)
  rw [← sturmianGroundStateEnergyDensity_def] at hmul
  refine hmul.congr fun l ↦ ?_
  rw [sturmianWindowTotalEnergy_def,
    sturmianWindowPairEnergy_eq_zero_of_isSturmianGeneratedBy hφ α
      (isSturmianGeneratedBy_sturmianConfig φ x) l,
    zero_add, sturmianWindowChemEnergy_def]
  ring

/-- The finite-window total energy density $E(Y_w([-l, l])) / (2l + 1)$ of `periodicWord w`
converges to `periodicCandidateEnergyDensity φ α μ w` as $l \to \infty$ (`main.tex:421–425`). -/
theorem tendsto_sturmianWindowTotalEnergy_periodicWord_div {φ α : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1)
    (hα : 1 < α) (μ : ℝ) {X : ℤ → Bool} (hX : IsSturmianGeneratedBy φ X) {w : List Bool}
    (hw : 0 < w.length) (hdoub : biSlice X 0 (2 * w.length) = w ++ w) :
    Tendsto
      (fun l : ℕ ↦ sturmianWindowTotalEnergy φ α μ (periodicWord w) l / (2 * (l : ℝ) + 1))
      atTop (𝓝 (periodicCandidateEnergyDensity φ α μ w)) := by
  have hpair := tendsto_sturmianWindowPairEnergy_periodicWord_div hφ hα hX hw hdoub
  have hfreq := (hasWordFrequency_iff_two_mul_add_one (periodicWord w) [true]
    (periodicOneFrequency w)).mp (hasWordFrequency_periodicWord_singleton_true hw)
  have hcomb := hpair.add (hfreq.const_mul (-μ))
  have hlim_eq : periodicPairEnergyDensity φ α w + -μ * periodicOneFrequency w =
      periodicCandidateEnergyDensity φ α μ w := by
    rw [periodicCandidateEnergyDensity_def]; ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr fun l ↦ ?_
  rw [sturmianWindowTotalEnergy_def, sturmianWindowChemEnergy_def]
  ring

/-- Finite-window Equation (5.2) (`main.tex:407–416`): choosing
$\mu' \in \{\mu, -\mu\}$ appropriately, for all sufficiently large $l \in \mathbb{N}$,
$E_2(Y_w([-l, l])) - E_2(X([-l, l])) \le -(2l + 1) \frac{\lvert\mu\rvert c}{2 k^2}$. -/
theorem eventually_sturmianWindowChemEnergy_sub_le {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1)
    {X : ℤ → Bool} (hX : IsSturmianGeneratedBy φ X) (μ : ℝ) {c : ℝ} (hc : 0 < c)
    {w : List Bool} (hw : 0 < w.length)
    (hgap : c / (w.length : ℝ) ^ 2 < |periodicOneFrequency w - sturmianOneFrequency φ|) :
    ∃ μ' : ℝ, (μ' = μ ∨ μ' = -μ) ∧
      ∀ᶠ l : ℕ in atTop,
        sturmianWindowChemEnergy μ' (periodicWord w) l - sturmianWindowChemEnergy μ' X l ≤
          -(2 * (l : ℝ) + 1) * (|μ| * c / (2 * (w.length : ℝ) ^ 2)) := by
  rcases isSturmianGeneratedBy_iff.mp hX with ⟨x, rfl⟩
  set Δ : ℝ := periodicOneFrequency w - sturmianOneFrequency φ
  have hsign : ∃ μ' : ℝ, (μ' = μ ∨ μ' = -μ) ∧ μ' * Δ = |μ| * |Δ| := by
    by_cases hμ : 0 ≤ μ
    · by_cases hΔ : 0 ≤ Δ
      · exact ⟨μ, Or.inl rfl, by rw [abs_of_nonneg hμ, abs_of_nonneg hΔ]⟩
      · push Not at hΔ
        refine ⟨-μ, Or.inr rfl, ?_⟩
        rw [abs_of_nonneg hμ, abs_of_neg hΔ]; ring
    · push Not at hμ
      by_cases hΔ : 0 ≤ Δ
      · refine ⟨-μ, Or.inr rfl, ?_⟩
        rw [abs_of_neg hμ, abs_of_nonneg hΔ]
      · push Not at hΔ
        refine ⟨μ, Or.inl rfl, ?_⟩
        rw [abs_of_neg hμ, abs_of_neg hΔ, neg_mul_neg]
  rcases hsign with ⟨μ', hμ'_choice, hμ'_eq⟩
  have hμ'_abs : |μ'| = |μ| := by
    rcases hμ'_choice with rfl | rfl
    · rfl
    · exact abs_neg μ
  refine ⟨μ', hμ'_choice, ?_⟩
  have hk_pos : (0 : ℝ) < (w.length : ℝ) := Nat.cast_pos.mpr hw
  have hcoeff_pos : 0 < c / (2 * (w.length : ℝ) ^ 2) := by positivity
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt (((w.length : ℝ) + 1) / (c / (2 * (w.length : ℝ) ^ 2)))
  refine Filter.eventually_atTop.mpr ⟨l₀, fun l hl ↦ ?_⟩
  have h2l1 : ((w.length : ℝ) + 1) ≤ (2 * (l : ℝ) + 1) * (c / (2 * (w.length : ℝ) ^ 2)) := by
    have hlt : ((w.length : ℝ) + 1) / (c / (2 * (w.length : ℝ) ^ 2)) < (2 * (l : ℝ) + 1) := by
      have hl_cast : (l₀ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      linarith
    exact ((div_lt_iff₀ hcoeff_pos).mp hlt).le
  have hbX := segmentParticleCount_sturmianConfig_abs_lt hφ x (-(l : ℤ)) (2 * l + 1)
  have hbY := segmentParticleCount_periodicWord_abs_le hw (-(l : ℤ)) (2 * l + 1)
  set errY : ℝ := (segmentParticleCount (periodicWord w) (-(l : ℤ)) (2 * l + 1) : ℝ) -
    periodicOneFrequency w * ((2 * l + 1 : ℕ) : ℝ)
  set errX : ℝ := (segmentParticleCount (sturmianConfig φ x) (-(l : ℤ)) (2 * l + 1) : ℝ) -
    (1 - φ) * ((2 * l + 1 : ℕ) : ℝ)
  have herr : |errY - errX| ≤ (w.length : ℝ) + 1 := by
    calc |errY - errX| ≤ |errY| + |errX| := abs_sub errY errX
      _ ≤ (w.length : ℝ) + 1 := by linarith
  have hμerr : -(μ' * (errY - errX)) ≤ |μ| * ((w.length : ℝ) + 1) := by
    calc -(μ' * (errY - errX)) ≤ |μ' * (errY - errX)| := neg_le_abs _
      _ = |μ'| * |errY - errX| := abs_mul _ _
      _ = |μ| * |errY - errX| := by rw [hμ'_abs]
      _ ≤ |μ| * ((w.length : ℝ) + 1) := mul_le_mul_of_nonneg_left herr (abs_nonneg μ)
  have hdiff_eq :
      sturmianWindowChemEnergy μ' (periodicWord w) l -
          sturmianWindowChemEnergy μ' (sturmianConfig φ x) l =
        -(2 * (l : ℝ) + 1) * (|μ| * |Δ|) - μ' * (errY - errX) := by
    rw [sturmianWindowChemEnergy_def, sturmianWindowChemEnergy_def,
      symmWordCount_singleton_true, symmWordCount_singleton_true]
    have hYeq : (segmentParticleCount (periodicWord w) (-(l : ℤ)) (2 * l + 1) : ℝ) =
        periodicOneFrequency w * (2 * (l : ℝ) + 1) + errY := by
      dsimp [errY]; push_cast; ring
    have hXeq : (segmentParticleCount (sturmianConfig φ x) (-(l : ℤ)) (2 * l + 1) : ℝ) =
        sturmianOneFrequency φ * (2 * (l : ℝ) + 1) + errX := by
      dsimp [errX]; rw [sturmianOneFrequency_def]; push_cast; ring
    rw [hYeq, hXeq]
    have hstep : -μ' * (periodicOneFrequency w * (2 * (l : ℝ) + 1) + errY) -
        -μ' * (sturmianOneFrequency φ * (2 * (l : ℝ) + 1) + errX) =
        -(2 * (l : ℝ) + 1) * (μ' * Δ) - μ' * (errY - errX) := by
      dsimp [Δ]; ring
    rw [hstep, hμ'_eq]
  rw [hdiff_eq]
  have h1 : (2 * (l : ℝ) + 1) * (|μ| * (c / (w.length : ℝ) ^ 2)) ≤
      (2 * (l : ℝ) + 1) * (|μ| * |Δ|) := by
    have hpos2l1 : 0 ≤ 2 * (l : ℝ) + 1 := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap.le (abs_nonneg μ)) hpos2l1
  have h2 : |μ| * ((w.length : ℝ) + 1) ≤
      |μ| * ((2 * (l : ℝ) + 1) * (c / (2 * (w.length : ℝ) ^ 2))) :=
    mul_le_mul_of_nonneg_left h2l1 (abs_nonneg μ)
  have halg : -(2 * (l : ℝ) + 1) * (|μ| * (c / (w.length : ℝ) ^ 2)) +
      |μ| * ((2 * (l : ℝ) + 1) * (c / (2 * (w.length : ℝ) ^ 2))) =
      -(2 * (l : ℝ) + 1) * (|μ| * c / (2 * (w.length : ℝ) ^ 2)) := by ring
  linarith

/-- Theorem 5.6 (`main.tex:393–430`): if $\varphi \in (0, 1)$ is badly
approximable and the non-degenerate Sturmian pair interaction decays as $1 / r^\alpha$ with
$\alpha > 3$, then for any nonzero chemical potential amplitude $\mu \neq 0$, there exists a
threshold $m_0 \in \mathbb{N}$ such that for every $m \ge m_0$, there exist a period $k \ge m$
($k > 0$), a word $w$ of length $k$ whose doubling $w \mathbin{++} w$ is a Sturmian subword
generated by $\varphi$, and a sign choice $\mu' \in \{\mu, -\mu\}$ such that:
1. $X$ and $Y_w = \mathrm{periodicWord}\ w$ have asymptotic particle frequencies $1 - \varphi$ and
   `periodicOneFrequency w`,
2. the finite-window total energy densities on $[-l, l]$ converge as $l \to \infty$ to
   $\rho(X) = \mathrm{sturmianGroundStateEnergyDensity}\ \varphi\ \mu'$ and
   $\rho(Y_w) = \mathrm{periodicCandidateEnergyDensity}\ \varphi\ \alpha\ \mu'\ w$,
3. for all sufficiently large $l$, the finite-window total energy difference satisfies equations
   (5.1)–(5.2):
   $E(Y_w([-l, l])) - E(X([-l, l])) \le (2l + 1) \left(\frac{2}{\alpha - 1} k^{-\alpha + 1} -
   \frac{\lvert\mu\rvert c}{2} k^{-2}\right)$, and
4. passing to the limit $l \to \infty$ yields $\rho(Y_w) < \rho(X)$. -/
theorem sturmian_ground_state_unstable {φ α : ℝ} (hφ_mem : φ ∈ Ioo (0 : ℝ) 1)
    (hφ_bad : TauCeti.BadlyApproximable φ) (hα : 3 < α) {μ : ℝ} (hμ : μ ≠ 0) :
    ∃ (c : ℝ) (m₀ : ℕ), 0 < c ∧
      ∀ m ≥ m₀, ∃ (k : ℕ) (w : List Bool) (X : ℤ → Bool) (μ' : ℝ),
        m ≤ k ∧ 0 < k ∧ w.length = k ∧
          IsSturmianGeneratedBy φ X ∧
          biSlice X 0 k = w ∧ biSlice X 0 (2 * k) = w ++ w ∧
          (μ' = μ ∨ μ' = -μ) ∧
          HasWordFrequency X [true] (sturmianOneFrequency φ) ∧
          HasWordFrequency (periodicWord w) [true] (periodicOneFrequency w) ∧
          Tendsto
            (fun l : ℕ ↦ sturmianWindowTotalEnergy φ α μ' X l / (2 * (l : ℝ) + 1))
            atTop (𝓝 (sturmianGroundStateEnergyDensity φ μ')) ∧
          Tendsto
            (fun l : ℕ ↦ sturmianWindowTotalEnergy φ α μ' (periodicWord w) l / (2 * (l : ℝ) + 1))
            atTop (𝓝 (periodicCandidateEnergyDensity φ α μ' w)) ∧
          (∀ᶠ l : ℕ in atTop,
            sturmianWindowTotalEnergy φ α μ' (periodicWord w) l -
              sturmianWindowTotalEnergy φ α μ' X l ≤
              (2 * (l : ℝ) + 1) *
                (2 / (α - 1) * (k : ℝ) ^ (-α + 1) - (|μ| * c / 2) * (k : ℝ) ^ (-2 : ℝ))) ∧
          periodicCandidateEnergyDensity φ α μ' w - sturmianGroundStateEnergyDensity φ μ' ≤
            2 / (α - 1) * (k : ℝ) ^ (-α + 1) - (|μ| * c / 2) * (k : ℝ) ^ (-2 : ℝ) ∧
          periodicCandidateEnergyDensity φ α μ' w < sturmianGroundStateEnergyDensity φ μ' := by
  obtain ⟨c, hc, hgap⟩ := badlyApproximable_periodicOneFrequency_sub_gt hφ_bad
  have hα1 : 1 < α := by linarith
  have hα3_pos : 0 < α - 3 := by linarith
  have hμ_abs_pos : 0 < |μ| := abs_pos.mpr hμ
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (α - 3)) atTop atTop :=
    (tendsto_rpow_atTop hα3_pos).comp tendsto_natCast_atTop_atTop
  have hev := hlim.eventually_gt_atTop ((2 / (α - 1)) / (|μ| * c / 2))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨m₀, hm₀⟩
  refine ⟨c, max m₀ 1, hc, fun m hm ↦ ?_⟩
  obtain ⟨k, w, hmk, hk_pos, hw_len, X, hX, hslice1, hslice2⟩ :=
    exists_sturmian_doubling_subword hφ_mem hφ_bad.irrational m
  have hk_ge_m₀ : m₀ ≤ k := (le_max_left m₀ 1).trans (hm.trans hmk)
  have hw_pos : 0 < w.length := hw_len.symm ▸ hk_pos
  have hslice2' : biSlice X 0 (2 * w.length) = w ++ w := hw_len.symm ▸ hslice2
  have hgap_w := (hgap w hw_pos).2
  obtain ⟨μ', hμ'_sign, hchem_ev⟩ :=
    eventually_sturmianWindowChemEnergy_sub_le hφ_mem hX μ hc hw_pos hgap_w
  have hfreqX : HasWordFrequency X [true] (sturmianOneFrequency φ) := by
    rcases isSturmianGeneratedBy_iff.mp hX with ⟨x, rfl⟩
    exact hasWordFrequency_sturmianConfig_singleton_true hφ_mem x
  have hfreqY : HasWordFrequency (periodicWord w) [true] (periodicOneFrequency w) :=
    hasWordFrequency_periodicWord_singleton_true hw_pos
  have hlimX := tendsto_sturmianWindowTotalEnergy_sturmian_div hφ_mem α μ' hX
  have hlimY := tendsto_sturmianWindowTotalEnergy_periodicWord_div hφ_mem hα1 μ' hX hw_pos hslice2'
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hpow2 : (k : ℝ) ^ (-2 : ℝ) = 1 / (k : ℝ) ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_real_pos.le,
      Real.rpow_natCast, one_div]
  have htotal_ev : ∀ᶠ l : ℕ in atTop,
      sturmianWindowTotalEnergy φ α μ' (periodicWord w) l -
        sturmianWindowTotalEnergy φ α μ' X l ≤
        (2 * (l : ℝ) + 1) *
          (2 / (α - 1) * (k : ℝ) ^ (-α + 1) - (|μ| * c / 2) * (k : ℝ) ^ (-2 : ℝ)) := by
    filter_upwards [hchem_ev] with l hl_chem
    have hpair := sturmianWindowPairEnergy_periodicWord_le hφ_mem hα1 hX hw_pos hslice2' l
    rw [hw_len] at hpair hl_chem
    rw [sturmianWindowTotalEnergy_def, sturmianWindowTotalEnergy_def]
    have hchem_rew : -(2 * (l : ℝ) + 1) * (|μ| * c / (2 * (k : ℝ) ^ 2)) =
        -(2 * (l : ℝ) + 1) * ((|μ| * c / 2) * (k : ℝ) ^ (-2 : ℝ)) := by
      rw [hpow2]; ring
    linarith
  have hdens_le :
      periodicCandidateEnergyDensity φ α μ' w - sturmianGroundStateEnergyDensity φ μ' ≤
        2 / (α - 1) * (k : ℝ) ^ (-α + 1) - (|μ| * c / 2) * (k : ℝ) ^ (-2 : ℝ) := by
    have hlim_diff : Tendsto
        (fun l : ℕ ↦
          (sturmianWindowTotalEnergy φ α μ' (periodicWord w) l -
            sturmianWindowTotalEnergy φ α μ' X l) / (2 * (l : ℝ) + 1))
        atTop (𝓝 (periodicCandidateEnergyDensity φ α μ' w -
          sturmianGroundStateEnergyDensity φ μ')) := by
      simpa [sub_div] using hlimY.sub hlimX
    refine le_of_tendsto hlim_diff ?_
    filter_upwards [htotal_ev] with l hl
    have hpos2l1 : (0 : ℝ) < 2 * (l : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos2l1]
    linarith
  have hneg : 2 / (α - 1) * (k : ℝ) ^ (-α + 1) - (|μ| * c / 2) * (k : ℝ) ^ (-2 : ℝ) < 0 := by
    have hgt := hm₀ k hk_ge_m₀
    have hcoeff_pos : 0 < |μ| * c / 2 := by positivity
    have h1 : 2 / (α - 1) < (|μ| * c / 2) * (k : ℝ) ^ (α - 3) :=
      (div_lt_iff₀ hcoeff_pos).mp hgt |>.trans_eq (mul_comm _ _)
    have hpow_pos : 0 < (k : ℝ) ^ (-α + 1) := Real.rpow_pos_of_pos hk_real_pos (-α + 1)
    have hmul := mul_lt_mul_of_pos_right h1 hpow_pos
    have hpow_eq : (k : ℝ) ^ (α - 3) * (k : ℝ) ^ (-α + 1) = (k : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hk_real_pos]
      congr 1
      ring
    rw [mul_assoc, hpow_eq] at hmul
    linarith
  exact ⟨k, w, X, μ', hmk, hk_pos, hw_len, hX, hslice1, hslice2, hμ'_sign, hfreqX, hfreqY,
    hlimX, hlimY, htotal_ev, hdens_le, sub_neg.mp (hdens_le.trans_lt hneg)⟩

end Papers.arxiv_2401_11594
