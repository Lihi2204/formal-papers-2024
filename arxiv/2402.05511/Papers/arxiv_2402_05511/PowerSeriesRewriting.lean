module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyrille Chenavier, Thomas Cluzeau, Adya
   Musson-Leymarie, "Topological closure of formal power series ideals and application to
   topological rewriting theory", arXiv:2402.05511, https://arxiv.org/abs/2402.05511, DOI:
   https://doi.org/10.1016/j.jsc.2024.102416. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05511.IdealClosure
public import Papers.arxiv_2402_05511.TopologicalRewriting

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Topological and Infinitary Confluence for Formal Power Series Rewriting

Formalization of Subsection 4.2 ("Confluence for rewriting on formal powers series") of Chenavier,
Cluzeau, and Musson-Leymarie (`arXiv:2402.05511`):

1. **Power-series rewriting relation (`MvPowerSeries.rewriteStep`)**: Given a monomial order `m`
   and a set `G` of formal power series, `rewriteStep m G f g` replaces a nonzero term
   `c • X^{μ + lm(s)}` (`s ∈ G \ {0}`, `c ≠ 0`) occurring in `f` by
   `(c / lc(s)) • (X^μ * r(s))`, equivalently `g = f - (coeff m₀ f / lc(s)) • (X^μ * s)`.
   Under degree compatibility, rewriting preserves adic order bounds and makes zero a normal
   form, while ideal shifts `S ↦ S + c • (X^μ * s)` are one-step joinable.
2. **Ideal membership of topological limits (`Proposition 4.2.2`, `prop:f-h-in-I-bar`)**: Every
   topological reduction `f ⇝ g` under `(X_i)`-adic `Relation.TopClosure (rewriteStep m G)`
   satisfies `f - g ∈ Ideal.span G`, proved from finite-step membership and closedness of ideals
   (`MvPowerSeries.isClosed_ideal_constructive`).
3. **Simultaneous reduction and standard-basis confluence (`[Chenavier20, Theorem 4.1.3]`)**:
   Coherent simultaneous reduction `simulFst`, `simulSnd` proves that whenever `G` is a standard
   basis of `Ideal.span G` with respect to a degree-compatible order `m`, any `g₀, h₀` with
   `g₀ - h₀ ∈ Ideal.span G` converge under `TopClosure` to a common limit; conversely, polynomial
   truncation and `IsTauConfluent` establish `IsStandardBasis m G (Ideal.span G)`.
4. **Equivalence of topological and infinitary confluence (`Theorem 4.2.3` & Corollary)**:
   For finitely many variables over a field `K` and a degree-compatible monomial order `m`,
   `Relation.IsTauConfluent (rewriteStep m G) ↔ Relation.IsInfinitaryConfluent (rewriteStep m G)`
   and `IsStandardBasis m G (Ideal.span G) ↔ Relation.IsInfinitaryConfluent (rewriteStep m G)`.
5. **Non-confluent standard basis witness (`Example 4.2.1`, `equ:inf_conf_does_not_imply_conf`)**:
   In `MvPowerSeries (Fin 3) K` under `MonomialOrder.degLex` (`X 0 > X 1 > X 2`),
   `ex421Set K = {X 2 - X 1, X 2 - X 0, X 1 - X 1 ^ 2, X 0 - X 0 ^ 2}` is a standard basis whose
   induced rewriting relation is both `τ`-confluent and infinitary confluent (`X 1 ⇝ 0 ⇜ X 0`),
   yet not confluent (`X 2 → X 1 →* X 1^(n+1)` and `X 2 → X 0 →* X 0^(m+1)`).

## Main declarations

- `MvPowerSeries.rewriteStep`, `MvPowerSeries.rewriteStep_def`,
  `MvPowerSeries.rewriteStep_iff`, `MvPowerSeries.rewriteStep_sdiff_singleton_zero`,
  `MvPowerSeries.rewriteStep_iff_exists_divisor`, `MvPowerSeries.isNormalForm_zero_rewriteStep`,
  `MvPowerSeries.le_order_of_topClosure_rewriteStep`,
  `MvPowerSeries.joinable_add_monomial_mul_of_mem`.
- `MvPowerSeries.sub_mem_ideal_of_rewriteStep`,
  `MvPowerSeries.sub_mem_ideal_of_reflTransGen`,
  `MvPowerSeries.sub_mem_ideal_of_topClosure`.
- `MvPowerSeries.simulFst`, `MvPowerSeries.simulSnd`,
  `MvPowerSeries.simul_exists_common_topClosure`.
- `MvPowerSeries.isTauConfluent_of_isStandardBasis`,
  `MvPowerSeries.isStandardBasis_of_isTauConfluent`,
  `MvPowerSeries.isStandardBasis_iff_isTauConfluent`.
- `MvPowerSeries.isInfinitaryConfluent_of_isTauConfluent`,
  `MvPowerSeries.isTauConfluent_iff_isInfinitaryConfluent`,
  `MvPowerSeries.isStandardBasis_iff_isInfinitaryConfluent`.
- `MvPowerSeries.ex421Set`, `MvPowerSeries.isStandardBasis_ex421`,
  `MvPowerSeries.isTauConfluent_ex421`, `MvPowerSeries.isInfinitaryConfluent_ex421`,
  `MvPowerSeries.not_isConfluent_ex421`.

## Source correspondence

- `source.tex` (`arXiv:2402.05511`, Subsection 4.2):
  - Rewriting relation (lines 960–976): `MvPowerSeries.rewriteStep`,
    `MvPowerSeries.rewriteStep_iff_exists_divisor`.
  - Characterization of standard bases (`[Chenavier20, Theorem 4.1.3]`, lines 976–979):
    `MvPowerSeries.isStandardBasis_iff_isTauConfluent`.
  - `\label{equ:inf_conf_does_not_imply_conf}` (Example 4.2.1, lines 983–1002):
    `MvPowerSeries.ex421Set`, `MvPowerSeries.isStandardBasis_ex421`,
    `MvPowerSeries.isTauConfluent_ex421`, `MvPowerSeries.isInfinitaryConfluent_ex421`,
    `MvPowerSeries.not_isConfluent_ex421`.
  - `\label{prop:f-h-in-I-bar}` (Proposition 4.2.2, lines 1017–1043):
    `MvPowerSeries.sub_mem_ideal_of_topClosure`.
  - `\label{thm:top_confluence_implies_inf_confluence}` (Theorem 4.2.3, lines 1049–1177):
    `MvPowerSeries.simulFst`, `MvPowerSeries.simulSnd`,
    `MvPowerSeries.simul_exists_common_topClosure`,
    `MvPowerSeries.isInfinitaryConfluent_of_isTauConfluent`,
    `MvPowerSeries.isTauConfluent_iff_isInfinitaryConfluent`.
  - Final Corollary (lines 1187–1191):
    `MvPowerSeries.isStandardBasis_iff_isInfinitaryConfluent`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped MonomialOrder

namespace MvPowerSeries

/-! ### 1. Power-series rewriting relation `MvPowerSeries.rewriteStep` -/

section RewriteRelation

variable {σ K : Type*} [Field K]

/-- Single-step power-series rewriting `f → g` induced by a monomial order `m` and a generator
set `G`: rewrites a nonzero term `c • X^{μ + lm(s)}` of `f` (with `s ∈ G`, `s ≠ 0`, and
`μ + lm(s) ∉ supp(S)`) into `(c / lc(s)) • (X^μ * r(s)) + S`. -/
def rewriteStep (m : MonomialOrder σ) (G : Set (MvPowerSeries σ K))
    (f g : MvPowerSeries σ K) : Prop :=
  ∃ (c : K) (μ : σ →₀ ℕ) (s S : MvPowerSeries σ K),
    c ≠ 0 ∧ s ∈ G ∧ s ≠ 0 ∧ coeff (μ + leadingMonomial m s) S = 0 ∧
      f = c • monomial (μ + leadingMonomial m s) (1 : K) + S ∧
      g = (c / leadingCoeff m s) • (monomial μ (1 : K) * remainder m s) + S

/-- Definitional expansion of `MvPowerSeries.rewriteStep`. -/
theorem rewriteStep_def (m : MonomialOrder σ) (G : Set (MvPowerSeries σ K))
    (f g : MvPowerSeries σ K) :
    rewriteStep m G f g =
      (∃ (c : K) (μ : σ →₀ ℕ) (s S : MvPowerSeries σ K),
        c ≠ 0 ∧ s ∈ G ∧ s ≠ 0 ∧ coeff (μ + leadingMonomial m s) S = 0 ∧
          f = c • monomial (μ + leadingMonomial m s) (1 : K) + S ∧
          g = (c / leadingCoeff m s) • (monomial μ (1 : K) * remainder m s) + S) :=
  rfl

/-- Characterization of `MvPowerSeries.rewriteStep`. -/
@[simp, grind =]
theorem rewriteStep_iff {m : MonomialOrder σ} {G : Set (MvPowerSeries σ K)}
    {f g : MvPowerSeries σ K} :
    rewriteStep m G f g ↔
      ∃ (c : K) (μ : σ →₀ ℕ) (s S : MvPowerSeries σ K),
        c ≠ 0 ∧ s ∈ G ∧ s ≠ 0 ∧ coeff (μ + leadingMonomial m s) S = 0 ∧
          f = c • monomial (μ + leadingMonomial m s) (1 : K) + S ∧
          g = (c / leadingCoeff m s) • (monomial μ (1 : K) * remainder m s) + S :=
  Iff.rfl

/-- Removing `0` from `G` does not change `MvPowerSeries.rewriteStep m G`. -/
theorem rewriteStep_sdiff_singleton_zero (m : MonomialOrder σ) (G : Set (MvPowerSeries σ K)) :
    rewriteStep m (G \ {0}) = rewriteStep m G := by
  ext f g
  simp only [rewriteStep_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, μ, s, S, hc, ⟨hsG, hs0⟩, _, hS, hf, hg⟩
    exact ⟨c, μ, s, S, hc, hsG, hs0, hS, hf, hg⟩
  · rintro ⟨c, μ, s, S, hc, hsG, hs0, hS, hf, hg⟩
    exact ⟨c, μ, s, S, hc, ⟨hsG, hs0⟩, hs0, hS, hf, hg⟩

private lemma smul_monomial_one_sub_smul_remainder {m : MonomialOrder σ}
    {s : MvPowerSeries σ K} (hs0 : s ≠ 0) (c : K) (μ : σ →₀ ℕ) :
    c • monomial (μ + leadingMonomial m s) (1 : K) -
        (c / leadingCoeff m s) • (monomial μ (1 : K) * remainder m s) =
      (c / leadingCoeff m s) • (monomial μ (1 : K) * s) := by
  have hlc : leadingCoeff m s ≠ 0 := leadingCoeff_ne_zero_iff.mpr hs0
  have hrem : monomial μ (1 : K) * s =
      monomial μ (1 : K) * monomial (leadingMonomial m s) (leadingCoeff m s) -
        monomial μ (1 : K) * remainder m s := by
    nth_rw 1 [← monomial_leadingMonomial_sub_remainder (m := m) s]
    rw [mul_sub]
  have hm_eq : monomial μ (1 : K) * monomial (leadingMonomial m s) (leadingCoeff m s) =
      leadingCoeff m s • monomial (μ + leadingMonomial m s) (1 : K) := by
    rw [monomial_mul_monomial, one_mul, smul_eq_C_mul, ← monomial_zero_eq_C_apply,
      monomial_mul_monomial, zero_add, mul_one]
  rw [hrem, hm_eq, smul_sub, smul_smul, div_mul_cancel₀ _ hlc]

/-- Algebraic divisor characterization of `MvPowerSeries.rewriteStep`: `f → g` holds if and only
if some `s ∈ G \ {0}` and monomial `μ` satisfy `coeff (μ + lm(s)) f ≠ 0` and
`g = f - (coeff (μ + lm(s)) f / lc(s)) • (X^μ * s)`. -/
theorem rewriteStep_iff_exists_divisor {m : MonomialOrder σ} {G : Set (MvPowerSeries σ K)}
    {f g : MvPowerSeries σ K} :
    rewriteStep m G f g ↔
      ∃ (μ : σ →₀ ℕ) (s : MvPowerSeries σ K),
        s ∈ G ∧ s ≠ 0 ∧ coeff (μ + leadingMonomial m s) f ≠ 0 ∧
          g = f - (coeff (μ + leadingMonomial m s) f / leadingCoeff m s) •
            (monomial μ (1 : K) * s) := by
  constructor
  · rintro ⟨c, μ, s, S, hc, hsG, hs0, hS, rfl, rfl⟩
    have hcf : coeff (μ + leadingMonomial m s)
        (c • monomial (μ + leadingMonomial m s) (1 : K) + S) = c := by
      rw [map_add, coeff_smul, coeff_monomial_same, mul_one, hS, add_zero]
    refine ⟨μ, s, hsG, hs0, hcf.symm ▸ hc, ?_⟩
    rw [hcf]
    have hid := smul_monomial_one_sub_smul_remainder (m := m) hs0 c μ
    calc
      (c / leadingCoeff m s) • (monomial μ (1 : K) * remainder m s) + S
        = (c • monomial (μ + leadingMonomial m s) (1 : K) + S) -
            (c • monomial (μ + leadingMonomial m s) (1 : K) -
              (c / leadingCoeff m s) • (monomial μ (1 : K) * remainder m s)) := by abel
      _ = (c • monomial (μ + leadingMonomial m s) (1 : K) + S) -
            (c / leadingCoeff m s) • (monomial μ (1 : K) * s) := by rw [hid]
  · rintro ⟨μ, s, hsG, hs0, hc, rfl⟩
    let c := coeff (μ + leadingMonomial m s) f
    let S := f - c • monomial (μ + leadingMonomial m s) (1 : K)
    refine ⟨c, μ, s, S, hc, hsG, hs0, ?_, ?_, ?_⟩
    · simp only [S, map_sub, coeff_smul, coeff_monomial_same, mul_one, c, sub_self]
    · dsimp only [S]
      abel
    · have hid := smul_monomial_one_sub_smul_remainder (m := m) hs0 c μ
      dsimp only [S]
      calc
        f - (c / leadingCoeff m s) • (monomial μ (1 : K) * s)
          = f - (c • monomial (μ + leadingMonomial m s) (1 : K) -
              (c / leadingCoeff m s) • (monomial μ (1 : K) * remainder m s)) := by rw [hid]
        _ = (c / leadingCoeff m s) • (monomial μ (1 : K) * remainder m s) +
              (f - c • monomial (μ + leadingMonomial m s) (1 : K)) := by abel

/-- The zero formal power series is a normal form for `MvPowerSeries.rewriteStep m G`. -/
theorem isNormalForm_zero_rewriteStep (m : MonomialOrder σ) (G : Set (MvPowerSeries σ K)) :
    Relation.IsNormalForm (rewriteStep m G) (0 : MvPowerSeries σ K) := by
  intro g hg
  obtain ⟨_, _, _, _, hc, _⟩ := rewriteStep_iff_exists_divisor.mp hg
  simp at hc

private lemma coeff_monomial_one_mul_eq_zero_of_lt {m : MonomialOrder σ}
    {s : MvPowerSeries σ K} (hs0 : s ≠ 0) {μ d : σ →₀ ℕ}
    (hd : d ≺[m] μ + leadingMonomial m s) :
    coeff d (monomial μ (1 : K) * s) = 0 := by
  refine coeff_eq_zero_of_lt_leadingMonomial (m := m) ?_
  rwa [leadingMonomial_monomial_one_mul hs0 μ]

/-- If `S` is a power series, `c ≠ 0`, and `s ∈ G \ {0}`, then `S` and
`S + c • (monomial μ 1 * s)` are one-step joinable under `rewriteStep m G`. -/
theorem joinable_add_monomial_mul_of_mem {m : MonomialOrder σ} {G : Set (MvPowerSeries σ K)}
    (S : MvPowerSeries σ K) {c : K} (hc : c ≠ 0) (μ : σ →₀ ℕ)
    {s : MvPowerSeries σ K} (hsG : s ∈ G) (hs0 : s ≠ 0) :
    Relation.Joinable (rewriteStep m G) S (S + c • (monomial μ (1 : K) * s)) := by
  let m₀ := μ + leadingMonomial m s
  let t := c • (monomial μ (1 : K) * s)
  let α := coeff m₀ S
  let lam := c * leadingCoeff m s
  have hlc : leadingCoeff m s ≠ 0 := leadingCoeff_ne_zero_iff.mpr hs0
  have hlam : lam ≠ 0 := mul_ne_zero hc hlc
  have ht_coeff : coeff m₀ t = lam := by
    simp only [t, m₀, coeff_smul, coeff_add_monomial_mul, one_mul, leadingCoeff_def, lam]
  by_cases hα : α = 0
  · refine ⟨S, .refl, Relation.ReflTransGen.single ?_⟩
    rw [rewriteStep_iff_exists_divisor]
    refine ⟨μ, s, hsG, hs0, ?_, ?_⟩
    · rw [map_add, show coeff m₀ S = 0 from hα, ht_coeff, zero_add]
      exact hlam
    · rw [map_add, show coeff m₀ S = 0 from hα, ht_coeff, zero_add]
      dsimp only [lam]
      rw [mul_div_cancel_right₀ c hlc]
      change S = S + t - t
      abel
  · by_cases hsum : α + lam = 0
    · refine ⟨S + t, Relation.ReflTransGen.single ?_, .refl⟩
      rw [rewriteStep_iff_exists_divisor]
      refine ⟨μ, s, hsG, hs0, hα, ?_⟩
      have hα_eq : α = -lam := eq_neg_of_add_eq_zero_left hsum
      have hdiv : α / leadingCoeff m s = -c := by
        rw [hα_eq]
        dsimp only [lam]
        rw [neg_div, mul_div_cancel_right₀ c hlc]
      change S + t = S - (α / leadingCoeff m s) • (monomial μ (1 : K) * s)
      rw [hdiv, neg_smul, sub_neg_eq_add]
    · let u := S - (α / leadingCoeff m s) • (monomial μ (1 : K) * s)
      refine ⟨u, Relation.ReflTransGen.single ?_, Relation.ReflTransGen.single ?_⟩
      · exact rewriteStep_iff_exists_divisor.mpr ⟨μ, s, hsG, hs0, hα, rfl⟩
      · rw [rewriteStep_iff_exists_divisor]
        refine ⟨μ, s, hsG, hs0, ?_, ?_⟩
        · rw [map_add, ht_coeff]
          exact hsum
        · rw [map_add, ht_coeff]
          dsimp only [lam]
          rw [add_div, mul_div_cancel_right₀ c hlc, add_smul]
          change u = S + t - ((α / leadingCoeff m s) • (monomial μ (1 : K) * s) + t)
          dsimp only [u]
          abel

section OrderPreservation

open scoped WithAdicMetric

/-- For a degree-compatible monomial order `m`, a single `rewriteStep m G` step preserves any
order lower bound `(N : ℕ∞) ≤ f.order`. -/
theorem le_order_of_rewriteStep {m : MonomialOrder σ} (hm : m.IsDegreeCompatible)
    {G : Set (MvPowerSeries σ K)} {N : ℕ} {f g : MvPowerSeries σ K}
    (hf : (N : ℕ∞) ≤ f.order) (hfg : rewriteStep m G f g) : (N : ℕ∞) ≤ g.order := by
  obtain ⟨μ, s, _, hs0, hcf, rfl⟩ := rewriteStep_iff_exists_divisor.mp hfg
  have hm₀ : N ≤ (μ + leadingMonomial m s).degree := by
    by_contra hlt
    push Not at hlt
    exact hcf (coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hlt) hf))
  refine nat_le_order fun d hd ↦ ?_
  have hd_lt : d ≺[m] μ + leadingMonomial m s := hm d _ (hd.trans_le hm₀)
  rw [map_sub, coeff_smul, coeff_monomial_one_mul_eq_zero_of_lt hs0 hd_lt, mul_zero, sub_zero]
  exact coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hf)

/-- For a degree-compatible monomial order `m`, finite rewriting `ReflTransGen (rewriteStep m G)`
preserves order lower bounds `(N : ℕ∞) ≤ f.order`. -/
theorem le_order_of_reflTransGen_rewriteStep {m : MonomialOrder σ} (hm : m.IsDegreeCompatible)
    {G : Set (MvPowerSeries σ K)} {N : ℕ} {f g : MvPowerSeries σ K}
    (hf : (N : ℕ∞) ≤ f.order) (hfg : Relation.ReflTransGen (rewriteStep m G) f g) :
    (N : ℕ∞) ≤ g.order := by
  induction hfg with
  | refl => exact hf
  | @tail b c _ hbc ih => exact le_order_of_rewriteStep hm ih hbc

/-- For a degree-compatible monomial order `m`, topological rewriting
`Relation.TopClosure (rewriteStep m G)` preserves order lower bounds `(N : ℕ∞) ≤ f.order`. -/
theorem le_order_of_topClosure_rewriteStep {m : MonomialOrder σ} (hm : m.IsDegreeCompatible)
    {G : Set (MvPowerSeries σ K)} {N : ℕ} {f g : MvPowerSeries σ K}
    (hf : (N : ℕ∞) ≤ f.order) (hfg : Relation.TopClosure (rewriteStep m G) f g) :
    (N : ℕ∞) ≤ g.order := by
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
  obtain ⟨v, hv, hfv⟩ := Relation.topClosure_iff_nhds.mp hfg (Metric.ball g ((2 : ℝ)⁻¹ ^ N))
    (Metric.ball_mem_nhds g hpos)
  have hv_ord : (N : ℕ∞) ≤ v.order := le_order_of_reflTransGen_rewriteStep hm hf hfv
  have hv_dist : adicDist v 0 ≤ (2 : ℝ)⁻¹ ^ N :=
    adicDist_le_inv_two_pow_iff.mpr (by simpa using hv_ord)
  have hgv_dist : adicDist g v < (2 : ℝ)⁻¹ ^ N := by
    simpa [WithAdicMetric.dist_eq_adicDist, adicDist_comm] using Metric.mem_ball.mp hv
  have hg_dist : adicDist g 0 ≤ (2 : ℝ)⁻¹ ^ N :=
    (adicDist_triangle_max g v 0).trans (max_le hgv_dist.le hv_dist)
  simpa using adicDist_le_inv_two_pow_iff.mp hg_dist

end OrderPreservation

end RewriteRelation

/-! ### 2. Ideal membership of topological reductions (`Proposition 4.2.2`) -/

section IdealMembership

variable {σ K : Type*} [Field K]

/-- If `rewriteStep m G f g`, then `f - g ∈ Ideal.span G`. -/
theorem sub_mem_ideal_of_rewriteStep {m : MonomialOrder σ} {G : Set (MvPowerSeries σ K)}
    {f g : MvPowerSeries σ K} (hfg : rewriteStep m G f g) : f - g ∈ Ideal.span G := by
  obtain ⟨μ, s, hsG, _, _, rfl⟩ := rewriteStep_iff_exists_divisor.mp hfg
  rw [sub_sub_cancel, smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span hsG))

/-- If `Relation.ReflTransGen (rewriteStep m G) f g`, then `f - g ∈ Ideal.span G`. -/
theorem sub_mem_ideal_of_reflTransGen {m : MonomialOrder σ} {G : Set (MvPowerSeries σ K)}
    {f g : MvPowerSeries σ K} (hfg : Relation.ReflTransGen (rewriteStep m G) f g) :
    f - g ∈ Ideal.span G := by
  induction hfg with
  | refl => simp
  | @tail b c _ hbc ih =>
    rw [show f - c = (f - b) + (b - c) by abel]
    exact Ideal.add_mem _ ih (sub_mem_ideal_of_rewriteStep hbc)

section TopologicalMembership

open scoped WithAdicMetric

/-- If `Relation.TopClosure (rewriteStep m G) f g`, then `f - g` lies in the `(X_i)`-adic
closure of `Ideal.span G`. -/
theorem sub_mem_closure_ideal_of_topClosure {m : MonomialOrder σ} {G : Set (MvPowerSeries σ K)}
    {f g : MvPowerSeries σ K} (hfg : Relation.TopClosure (rewriteStep m G) f g) :
    f - g ∈ closure (Ideal.span G : Set (MvPowerSeries σ K)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g', hg', hfg'⟩ :=
    Relation.topClosure_iff_nhds.mp hfg (Metric.ball g ε) (Metric.ball_mem_nhds g hε)
  refine ⟨f - g', sub_mem_ideal_of_reflTransGen hfg', ?_⟩
  simpa [WithAdicMetric.dist_eq_adicDist, adicDist_sub_zero, adicDist_comm] using
    Metric.mem_ball.mp hg'

/-- Over finitely many variables and a field `K`, every topological reduction `f ⇝ g` under
`Relation.TopClosure (rewriteStep m G)` satisfies `f - g ∈ Ideal.span G`. -/
theorem sub_mem_ideal_of_topClosure [Finite σ] {m : MonomialOrder σ}
    {G : Set (MvPowerSeries σ K)} {f g : MvPowerSeries σ K}
    (hfg : Relation.TopClosure (rewriteStep m G) f g) : f - g ∈ Ideal.span G := by
  have hcl : (Ideal.span G : Set (MvPowerSeries σ K)) =
      closure (Ideal.span G : Set (MvPowerSeries σ K)) :=
    (isClosed_ideal_constructive (Ideal.span G)).closure_eq.symm
  change f - g ∈ (Ideal.span G : Set (MvPowerSeries σ K))
  rw [hcl]
  exact sub_mem_closure_ideal_of_topClosure hfg

end TopologicalMembership

end IdealMembership

/-! ### 3. Simultaneous reduction and standard-basis confluence (`Theorem 4.2.3` core) -/

section SimultaneousReduction

variable {σ K : Type*} [Field K]

open scoped WithAdicMetric

/-- Coherent recursive step state constructing the simultaneous rewriting sequences `(g_k, h_k)`
while maintaining `g₀ →* g_k`, `h₀ →* h_k`, and `g_k - h_k ∈ Ideal.span G`. -/
noncomputable def simulStepState {m : MonomialOrder σ} {G : Set (MvPowerSeries σ K)}
    (hG : IsStandardBasis m G (Ideal.span G)) {g₀ h₀ : MvPowerSeries σ K}
    (hdiff : g₀ - h₀ ∈ Ideal.span G) :
    ℕ → {p : MvPowerSeries σ K × MvPowerSeries σ K //
      Relation.ReflTransGen (rewriteStep m G) g₀ p.1 ∧
      Relation.ReflTransGen (rewriteStep m G) h₀ p.2 ∧
      p.1 - p.2 ∈ Ideal.span G}
  | 0 => ⟨(g₀, h₀), .refl, .refl, hdiff⟩
  | k + 1 => by
    classical
    let prev := simulStepState hG hdiff k
    let gk := prev.1.1
    let hk := prev.1.2
    exact if h0 : gk - hk = 0 then prev else
      let hex := hG.exists_le_leadingMonomial prev.2.2.2 h0
      let s := Classical.choose hex
      let hspec := Classical.choose_spec hex
      let mk := leadingMonomial m (gk - hk)
      let μ := mk - leadingMonomial m s
      let t := (1 / leadingCoeff m s) • (monomial μ (1 : K) * s)
      let gk' := gk - coeff mk gk • t
      let hk' := hk - coeff mk hk • t
      ⟨(gk', hk'), by
        have hsum : μ + leadingMonomial m s = mk := tsub_add_cancel_of_le hspec.2.2
        have hstep_g : Relation.ReflTransGen (rewriteStep m G) g₀ gk' := by
          by_cases hcg : coeff mk gk = 0
          · have heq : gk' = gk := by simp [gk', hcg]
            rw [heq]
            exact prev.2.1
          · refine prev.2.1.tail (rewriteStep_iff_exists_divisor.mpr ⟨μ, s, hspec.1, hspec.2.1,
              ?_, ?_⟩)
            · rwa [hsum]
            · dsimp only [gk', t]
              rw [hsum, smul_smul, one_div, div_eq_mul_inv]
        have hstep_h : Relation.ReflTransGen (rewriteStep m G) h₀ hk' := by
          by_cases hch : coeff mk hk = 0
          · have heq : hk' = hk := by simp [hk', hch]
            rw [heq]
            exact prev.2.2.1
          · refine prev.2.2.1.tail (rewriteStep_iff_exists_divisor.mpr ⟨μ, s, hspec.1, hspec.2.1,
              ?_, ?_⟩)
            · rwa [hsum]
            · dsimp only [hk', t]
              rw [hsum, smul_smul, one_div, div_eq_mul_inv]
        have hsub_mem : gk' - hk' ∈ Ideal.span G := by
          have hid : gk' - hk' = (gk - hk) - (coeff mk gk - coeff mk hk) • t := by
            dsimp only [gk', hk']
            rw [sub_smul]
            abel
          rw [hid]
          refine Ideal.sub_mem _ prev.2.2.2 ?_
          dsimp only [t]
          rw [smul_smul, smul_eq_C_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span hspec.1))
        exact ⟨hstep_g, hstep_h, hsub_mem⟩⟩

/-- First sequence `(g_k)_{k ∈ ℕ}` in the simultaneous rewriting process starting from `g₀`. -/
noncomputable def simulFst {m : MonomialOrder σ} {G : Set (MvPowerSeries σ K)}
    (hG : IsStandardBasis m G (Ideal.span G)) {g₀ h₀ : MvPowerSeries σ K}
    (hdiff : g₀ - h₀ ∈ Ideal.span G) (k : ℕ) : MvPowerSeries σ K :=
  (simulStepState hG hdiff k).1.1

/-- Second sequence `(h_k)_{k ∈ ℕ}` in the simultaneous rewriting process starting from `h₀`. -/
noncomputable def simulSnd {m : MonomialOrder σ} {G : Set (MvPowerSeries σ K)}
    (hG : IsStandardBasis m G (Ideal.span G)) {g₀ h₀ : MvPowerSeries σ K}
    (hdiff : g₀ - h₀ ∈ Ideal.span G) (k : ℕ) : MvPowerSeries σ K :=
  (simulStepState hG hdiff k).1.2

section SimulLemmas

variable {m : MonomialOrder σ} {G : Set (MvPowerSeries σ K)}
  (hG : IsStandardBasis m G (Ideal.span G)) {g₀ h₀ : MvPowerSeries σ K}
  (hdiff : g₀ - h₀ ∈ Ideal.span G)

private lemma reflTransGen_simulFst (k : ℕ) :
    Relation.ReflTransGen (rewriteStep m G) g₀ (simulFst hG hdiff k) :=
  (simulStepState hG hdiff k).2.1

private lemma reflTransGen_simulSnd (k : ℕ) :
    Relation.ReflTransGen (rewriteStep m G) h₀ (simulSnd hG hdiff k) :=
  (simulStepState hG hdiff k).2.2.1

private lemma simulFst_succ_of_eq {k : ℕ} (hk : simulFst hG hdiff k - simulSnd hG hdiff k = 0) :
    simulFst hG hdiff (k + 1) = simulFst hG hdiff k ∧
      simulSnd hG hdiff (k + 1) = simulSnd hG hdiff k := by
  change (simulStepState hG hdiff (k + 1)).1.1 = (simulStepState hG hdiff k).1.1 ∧
    (simulStepState hG hdiff (k + 1)).1.2 = (simulStepState hG hdiff k).1.2
  have hk' : (simulStepState hG hdiff k).1.1 - (simulStepState hG hdiff k).1.2 = 0 := hk
  dsimp [simulStepState]
  rw [dite_eq_left hk']
  exact ⟨rfl, rfl⟩

private lemma simulFst_succ_ne_spec {k : ℕ}
    (hk : simulFst hG hdiff k - simulSnd hG hdiff k ≠ 0) :
    ∃ (s : MvPowerSeries σ K) (μ : σ →₀ ℕ),
      s ∈ G ∧ s ≠ 0 ∧
      μ + leadingMonomial m s = leadingMonomial m (simulFst hG hdiff k - simulSnd hG hdiff k) ∧
      simulFst hG hdiff (k + 1) =
        simulFst hG hdiff k -
          (coeff (leadingMonomial m (simulFst hG hdiff k - simulSnd hG hdiff k))
              (simulFst hG hdiff k) / leadingCoeff m s) •
            (monomial μ (1 : K) * s) ∧
      simulSnd hG hdiff (k + 1) =
        simulSnd hG hdiff k -
          (coeff (leadingMonomial m (simulFst hG hdiff k - simulSnd hG hdiff k))
              (simulSnd hG hdiff k) / leadingCoeff m s) •
            (monomial μ (1 : K) * s) := by
  let prev := simulStepState hG hdiff k
  have hk' : prev.1.1 - prev.1.2 ≠ 0 := hk
  let hex := hG.exists_le_leadingMonomial prev.2.2.2 hk'
  let s := Classical.choose hex
  have hspec := Classical.choose_spec hex
  let mk := leadingMonomial m (prev.1.1 - prev.1.2)
  let μ := mk - leadingMonomial m s
  refine ⟨s, μ, hspec.1, hspec.2.1, tsub_add_cancel_of_le hspec.2.2, ?_, ?_⟩
  · change (simulStepState hG hdiff (k + 1)).1.1 = _
    dsimp [simulStepState]
    rw [dite_eq_right hk']
    simp [prev, s, mk, μ, smul_smul, div_eq_mul_inv, simulFst, simulSnd]
  · change (simulStepState hG hdiff (k + 1)).1.2 = _
    dsimp [simulStepState]
    rw [dite_eq_right hk']
    simp [prev, s, mk, μ, smul_smul, div_eq_mul_inv, simulFst, simulSnd]

private lemma leadingMonomial_simul_sub_lt {k : ℕ}
    (hk1 : simulFst hG hdiff (k + 1) - simulSnd hG hdiff (k + 1) ≠ 0) :
    simulFst hG hdiff k - simulSnd hG hdiff k ≠ 0 ∧
      leadingMonomial m (simulFst hG hdiff k - simulSnd hG hdiff k) ≺[m]
        leadingMonomial m (simulFst hG hdiff (k + 1) - simulSnd hG hdiff (k + 1)) := by
  have hk : simulFst hG hdiff k - simulSnd hG hdiff k ≠ 0 := by
    intro h0
    obtain ⟨hf, hs⟩ := simulFst_succ_of_eq hG hdiff h0
    exact hk1 (by rw [hf, hs]; exact h0)
  refine ⟨hk, ?_⟩
  obtain ⟨s, μ, _, hs0, hsum, hfst, hsnd⟩ := simulFst_succ_ne_spec hG hdiff hk
  let mk := leadingMonomial m (simulFst hG hdiff k - simulSnd hG hdiff k)
  have hdiff_eq : simulFst hG hdiff (k + 1) - simulSnd hG hdiff (k + 1) =
      (simulFst hG hdiff k - simulSnd hG hdiff k) -
        (coeff mk (simulFst hG hdiff k - simulSnd hG hdiff k) / leadingCoeff m s) •
          (monomial μ (1 : K) * s) := by
    rw [hfst, hsnd, map_sub, sub_div, sub_smul]
    abel
  have hzero : ∀ d : σ →₀ ℕ, d ≼[m] mk →
      coeff d (simulFst hG hdiff (k + 1) - simulSnd hG hdiff (k + 1)) = 0 := by
    intro d hd
    rw [hdiff_eq, map_sub, coeff_smul]
    rcases hd.lt_or_eq with hlt | heq
    · have h1 : coeff d (simulFst hG hdiff k - simulSnd hG hdiff k) = 0 :=
        coeff_eq_zero_of_lt_leadingMonomial hlt
      have hlt' : d ≺[m] μ + leadingMonomial m s := by simpa only [mk, hsum] using hlt
      have h2 : coeff d (monomial μ (1 : K) * s) = 0 :=
        coeff_monomial_one_mul_eq_zero_of_lt hs0 hlt'
      simp [h1, h2]
    · obtain rfl : d = mk := m.toSyn.injective heq
      have hcm : coeff mk (monomial μ (1 : K) * s) = leadingCoeff m s := by
        dsimp only [mk]
        rw [← hsum, ← leadingMonomial_monomial_one_mul hs0 μ]
        exact leadingCoeff_monomial_one_mul s μ
      have hlc : leadingCoeff m s ≠ 0 := leadingCoeff_ne_zero_iff.mpr hs0
      rw [hcm, div_mul_cancel₀ _ hlc, sub_self]
  by_contra hnot
  push Not at hnot
  exact coeff_leadingMonomial_ne_zero hk1 (hzero _ hnot)

private lemma coeff_simul_succ_eq_of_lt {k : ℕ}
    (hk : simulFst hG hdiff k - simulSnd hG hdiff k ≠ 0) {d : σ →₀ ℕ}
    (hd : d ≺[m] leadingMonomial m (simulFst hG hdiff k - simulSnd hG hdiff k)) :
    coeff d (simulFst hG hdiff (k + 1)) = coeff d (simulFst hG hdiff k) ∧
      coeff d (simulSnd hG hdiff (k + 1)) = coeff d (simulSnd hG hdiff k) := by
  obtain ⟨s, μ, _, hs0, hsum, hfst, hsnd⟩ := simulFst_succ_ne_spec hG hdiff hk
  have hzero : coeff d (monomial μ (1 : K) * s) = 0 :=
    coeff_monomial_one_mul_eq_zero_of_lt hs0 (hsum.symm ▸ hd)
  rw [hfst, hsnd, map_sub, map_sub, coeff_smul, coeff_smul, hzero, mul_zero, mul_zero,
    sub_zero, sub_zero]
  exact ⟨rfl, rfl⟩

private lemma coeff_simul_eq_of_le {k j : ℕ} (hkj : k ≤ j)
    (hdiff_ne : ∀ r : ℕ, simulFst hG hdiff r - simulSnd hG hdiff r ≠ 0) {d : σ →₀ ℕ}
    (hd : d ≺[m] leadingMonomial m (simulFst hG hdiff k - simulSnd hG hdiff k)) :
    coeff d (simulFst hG hdiff j) = coeff d (simulFst hG hdiff k) ∧
      coeff d (simulSnd hG hdiff j) = coeff d (simulSnd hG hdiff k) := by
  have hmono : StrictMono
      (fun r ↦ m.toSyn (leadingMonomial m (simulFst hG hdiff r - simulSnd hG hdiff r))) :=
    strictMono_nat_of_lt_succ fun r ↦ (leadingMonomial_simul_sub_lt hG hdiff (hdiff_ne (r + 1))).2
  induction hkj with
  | refl => exact ⟨rfl, rfl⟩
  | @step n hkn ih =>
    have hlt_n : d ≺[m] leadingMonomial m (simulFst hG hdiff n - simulSnd hG hdiff n) :=
      hd.trans_le (hmono.monotone hkn)
    obtain ⟨hf_n, hs_n⟩ := coeff_simul_succ_eq_of_lt hG hdiff (hdiff_ne n) hlt_n
    exact ⟨hf_n.trans ih.1, hs_n.trans ih.2⟩

private lemma cauchySeq_of_coeff_stable {m : MonomialOrder σ} (hm : m.IsDegreeCompatible)
    {seq : ℕ → MvPowerSeries σ K} {u : ℕ → σ →₀ ℕ}
    (hpow_tend : Tendsto (fun k ↦ (2 : ℝ)⁻¹ ^ (u k).degree) atTop (𝓝 0))
    (hstab : ∀ k p : ℕ, k ≤ p → ∀ d : σ →₀ ℕ, d ≺[m] u k → coeff d (seq p) = coeff d (seq k)) :
    CauchySeq seq := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow_tend) ε hε
  have hK_lt : (2 : ℝ)⁻¹ ^ (u K).degree < ε := by
    have h1 := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  refine ⟨K, fun p hp q hq ↦ ?_⟩
  have hp_dist : dist (seq p) (seq K) ≤ (2 : ℝ)⁻¹ ^ (u K).degree := by
    rw [WithAdicMetric.dist_eq_adicDist, adicDist_comm]
    exact adicDist_le_inv_two_pow_of_forall_lt_coeff_eq hm fun d hd ↦ (hstab K p hp d hd).symm
  have hq_dist : dist (seq q) (seq K) ≤ (2 : ℝ)⁻¹ ^ (u K).degree := by
    rw [WithAdicMetric.dist_eq_adicDist, adicDist_comm]
    exact adicDist_le_inv_two_pow_of_forall_lt_coeff_eq hm fun d hd ↦ (hstab K q hq d hd).symm
  have hmax := dist_triangle_max (seq p) (seq K) (seq q)
  rw [dist_comm (seq K) (seq q)] at hmax
  exact (hmax.trans (max_le hp_dist hq_dist)).trans_lt hK_lt

/-- **Simultaneous confluence from a standard basis**: if `m` is degree-compatible, `G` is a
standard basis of `Ideal.span G`, and `g₀ - h₀ ∈ Ideal.span G`, then `g₀` and `h₀` admit a
common topological limit `ℓ` under `Relation.TopClosure (rewriteStep m G)`. -/
theorem simul_exists_common_topClosure [Finite σ] (hm : m.IsDegreeCompatible)
    {G : Set (MvPowerSeries σ K)} (hG : IsStandardBasis m G (Ideal.span G))
    {g₀ h₀ : MvPowerSeries σ K} (hdiff : g₀ - h₀ ∈ Ideal.span G) :
    ∃ l : MvPowerSeries σ K,
      Relation.TopClosure (rewriteStep m G) g₀ l ∧
      Relation.TopClosure (rewriteStep m G) h₀ l := by
  by_cases hterm : ∃ k : ℕ, simulFst hG hdiff k - simulSnd hG hdiff k = 0
  · rcases hterm with ⟨k, hk⟩
    have heq : simulFst hG hdiff k = simulSnd hG hdiff k := sub_eq_zero.mp hk
    refine ⟨simulFst hG hdiff k, (reflTransGen_simulFst hG hdiff k).topClosure, ?_⟩
    rw [heq]
    exact (reflTransGen_simulSnd hG hdiff k).topClosure
  · push Not at hterm
    let u : ℕ → σ →₀ ℕ := fun k ↦ leadingMonomial m (simulFst hG hdiff k - simulSnd hG hdiff k)
    have hstrict : StrictMono (fun k ↦ m.toSyn (u k)) :=
      strictMono_nat_of_lt_succ fun k ↦ (leadingMonomial_simul_sub_lt hG hdiff (hterm (k + 1))).2
    have hpow_tend : Tendsto (fun k ↦ (2 : ℝ)⁻¹ ^ (u k).degree) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (m.tendsto_degree_atTop_of_strictMono hstrict)
    have hcauchy_fst : CauchySeq (simulFst hG hdiff) :=
      cauchySeq_of_coeff_stable hm hpow_tend fun k p hkp d hd ↦
        (coeff_simul_eq_of_le hG hdiff hkp hterm hd).1
    have hcauchy_snd : CauchySeq (simulSnd hG hdiff) :=
      cauchySeq_of_coeff_stable hm hpow_tend fun k p hkp d hd ↦
        (coeff_simul_eq_of_le hG hdiff hkp hterm hd).2
    obtain ⟨g_inf, hg_inf⟩ := cauchySeq_tendsto_of_complete hcauchy_fst
    obtain ⟨h_inf, hh_inf⟩ := cauchySeq_tendsto_of_complete hcauchy_snd
    have hdist_lim : Tendsto (fun k ↦ adicDist (simulFst hG hdiff k) (simulSnd hG hdiff k))
        atTop (𝓝 (adicDist g_inf h_inf)) :=
      WithAdicMetric.continuous_adicDist.continuousAt.tendsto.comp (hg_inf.prodMk_nhds hh_inf)
    have hdist_zero : Tendsto (fun k ↦ adicDist (simulFst hG hdiff k) (simulSnd hG hdiff k))
        atTop (𝓝 0) := by
      have heq_pow : (fun k ↦ adicDist (simulFst hG hdiff k) (simulSnd hG hdiff k)) =
          (fun k ↦ (2 : ℝ)⁻¹ ^ (u k).degree) := by
        ext k
        rw [adicDist_sub_zero,
          adicDist_zero_eq_inv_two_pow_degree_leadingMonomial hm (hterm k)]
      rwa [heq_pow]
    have hinf_eq : g_inf = h_inf :=
      (adicDist_eq_zero_iff g_inf h_inf).mp (tendsto_nhds_unique hdist_lim hdist_zero)
    refine ⟨g_inf,
      Relation.TopClosure.of_tendsto hg_inf (.of_forall (reflTransGen_simulFst hG hdiff)), ?_⟩
    rw [hinf_eq]
    exact Relation.TopClosure.of_tendsto hh_inf (.of_forall (reflTransGen_simulSnd hG hdiff))

end SimulLemmas

end SimultaneousReduction

/-! ### 4. Equivalence of standard bases, `τ`-confluence, and infinitary confluence -/

section ConfluenceEquivalence

variable {σ K : Type*} [Field K]

open scoped WithAdicMetric

/-- If `G` is a standard basis of `Ideal.span G` with respect to a degree-compatible monomial
order `m` over finitely many variables and a field `K`, then `rewriteStep m G` is `τ`-confluent.
-/
theorem isTauConfluent_of_isStandardBasis [Finite σ] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {G : Set (MvPowerSeries σ K)}
    (hG : IsStandardBasis m G (Ideal.span G)) :
    Relation.IsTauConfluent (rewriteStep m G) := by
  intro a b c hab hac
  have hbc : b - c ∈ Ideal.span G := by
    rw [show b - c = (a - c) - (a - b) by abel]
    exact Ideal.sub_mem _ (sub_mem_ideal_of_reflTransGen hac) (sub_mem_ideal_of_reflTransGen hab)
  exact simul_exists_common_topClosure hm hG hbc

private lemma list_topClosure_of_isTauConfluent {m : MonomialOrder σ} (hm : m.IsDegreeCompatible)
    {G : Set (MvPowerSeries σ K)} (hτ : Relation.IsTauConfluent (rewriteStep m G)) (N : ℕ) :
    ∀ L : List (K × (σ →₀ ℕ) × MvPowerSeries σ K),
      (∀ t ∈ L, t.1 ≠ 0 ∧ t.2.2 ∈ G ∧ t.2.2 ≠ 0) →
      ∃ d : MvPowerSeries σ K, (N : ℕ∞) ≤ d.order ∧
        Relation.TopClosure (rewriteStep m G)
          (L.map fun t ↦ t.1 • (monomial t.2.1 (1 : K) * t.2.2)).sum d
  | [], _ => ⟨0, by simp, Relation.TopClosure.refl⟩
  | t :: L, hL => by
    have hL' : ∀ t' ∈ L, t'.1 ≠ 0 ∧ t'.2.2 ∈ G ∧ t'.2.2 ≠ 0 :=
      fun t' ht' ↦ hL t' (List.mem_cons_of_mem t ht')
    have ht : t.1 ≠ 0 ∧ t.2.2 ∈ G ∧ t.2.2 ≠ 0 := hL t List.mem_cons_self
    obtain ⟨w, hw_ord, hw_top⟩ := list_topClosure_of_isTauConfluent hm hτ N L hL'
    let S := (L.map fun x ↦ x.1 • (monomial x.2.1 (1 : K) * x.2.2)).sum
    let term := t.1 • (monomial t.2.1 (1 : K) * t.2.2)
    obtain ⟨u, hSu, hStu⟩ := joinable_add_monomial_mul_of_mem S ht.1 t.2.1 ht.2.1 ht.2.2
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
    obtain ⟨v, hv_ball, hSv⟩ :=
      Relation.topClosure_iff_nhds.mp hw_top (Metric.ball w ((2 : ℝ)⁻¹ ^ N))
        (Metric.ball_mem_nhds w hpos)
    have hv_ord : (N : ℕ∞) ≤ v.order := by
      have hw_dist : adicDist w 0 ≤ (2 : ℝ)⁻¹ ^ N :=
        adicDist_le_inv_two_pow_iff.mpr (by simpa using hw_ord)
      have hvw_dist : adicDist v w < (2 : ℝ)⁻¹ ^ N := by
        simpa [WithAdicMetric.dist_eq_adicDist] using Metric.mem_ball.mp hv_ball
      have hv0 : adicDist v 0 ≤ (2 : ℝ)⁻¹ ^ N :=
        (adicDist_triangle_max v w 0).trans (max_le hvw_dist.le hw_dist)
      simpa using adicDist_le_inv_two_pow_iff.mp hv0
    obtain ⟨d, hvd, hud⟩ := hτ S v u hSv hSu
    refine ⟨d, le_order_of_topClosure_rewriteStep hm hv_ord hvd, ?_⟩
    have hsum_eq : ((t :: L).map fun x ↦ x.1 • (monomial x.2.1 (1 : K) * x.2.2)).sum =
        S + term := by
      simp [S, term, add_comm]
    rw [hsum_eq]
    exact Relation.topClosure_iff_nhds.mpr fun V hV ↦
      let ⟨b', hb'V, hub'⟩ := Relation.topClosure_iff_nhds.mp hud V hV
      ⟨b', hb'V, hStu.trans hub'⟩

private lemma exists_divisor_of_reflTransGen_coeff_zero {m : MonomialOrder σ}
    {G : Set (MvPowerSeries σ K)} {d₀ : σ →₀ ℕ} {f v : MvPowerSeries σ K}
    (hf0 : coeff d₀ f ≠ 0) (hflt : ∀ d, d ≺[m] d₀ → coeff d f = 0)
    (hv0 : coeff d₀ v = 0) (hfv : Relation.ReflTransGen (rewriteStep m G) f v) :
    ∃ s ∈ G, s ≠ 0 ∧ leadingMonomial m s ≤ d₀ := by
  induction hfv using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hv0 hf0
  | @head a b hab _ ih =>
    obtain ⟨μ, s, hsG, hs0, hca, rfl⟩ := rewriteStep_iff_exists_divisor.mp hab
    have hle : d₀ ≼[m] μ + leadingMonomial m s := by
      by_contra hlt
      push Not at hlt
      exact hca (hflt _ hlt)
    rcases hle.lt_or_eq with hlt | heq
    · refine ih (fun hc ↦ ?_) (fun d hd ↦ ?_)
      · rw [map_sub, coeff_smul, coeff_monomial_one_mul_eq_zero_of_lt hs0 hlt, mul_zero,
          sub_zero] at hc
        exact hf0 hc
      · rw [map_sub, coeff_smul, coeff_monomial_one_mul_eq_zero_of_lt hs0 (hd.trans hlt),
          mul_zero, sub_zero]
        exact hflt d hd
    · refine ⟨s, hsG, hs0, ?_⟩
      rw [m.toSyn.injective heq]
      exact le_add_self

private lemma poly_mul_eq_list_sum {G : Set (MvPowerSeries σ K)}
    (p : MvPolynomial σ K) (s : MvPowerSeries σ K) (hsG : s ∈ G) (hs0 : s ≠ 0) :
    ∃ L : List (K × (σ →₀ ℕ) × MvPowerSeries σ K),
      (∀ t ∈ L, t.1 ≠ 0 ∧ t.2.2 ∈ G ∧ t.2.2 ≠ 0) ∧
      (p : MvPowerSeries σ K) * s =
        (L.map fun t ↦ t.1 • (monomial t.2.1 (1 : K) * t.2.2)).sum := by
  classical
  refine ⟨p.support.toList.map fun d ↦ (p.coeff d, d, s), ?_, ?_⟩
  · intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    exact ⟨MvPolynomial.mem_support_iff.mp (Finset.mem_toList.mp hd), hsG, hs0⟩
  · have hcoe : (p : MvPowerSeries σ K) =
        ∑ d ∈ p.support, (p.coeff d) • monomial d (1 : K) := by
      conv_lhs => rw [MvPolynomial.as_sum p]
      change (MvPolynomial.coeToMvPowerSeries.ringHom
        (∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      change ((MvPolynomial.monomial d (p.coeff d) : MvPolynomial σ K) : MvPowerSeries σ K) = _
      rw [MvPolynomial.coe_monomial, smul_eq_C_mul, ← monomial_zero_eq_C_apply,
        monomial_mul_monomial, zero_add, mul_one]
    rw [hcoe, Finset.sum_mul]
    simp_rw [smul_mul_assoc]
    rw [List.map_map]
    simp [Function.comp_def]

private lemma finset_trunc_mul_eq_list_sum [Finite σ] {G : Set (MvPowerSeries σ K)}
    (S : Finset (MvPowerSeries σ K)) (hSG : ↑S ⊆ G) (c : MvPowerSeries σ K → MvPowerSeries σ K)
    (N : ℕ) :
    ∃ T : List (K × (σ →₀ ℕ) × MvPowerSeries σ K),
      (∀ t ∈ T, t.1 ≠ 0 ∧ t.2.2 ∈ G ∧ t.2.2 ≠ 0) ∧
      (∑ g ∈ S, ((c g).truncTotal N : MvPowerSeries σ K) * g) =
        (T.map fun t ↦ t.1 • (monomial t.2.1 (1 : K) * t.2.2)).sum := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | @insert g S hgS ih =>
    have hSG' : ↑S ⊆ G := (Finset.coe_subset.mpr (Finset.subset_insert g S)).trans hSG
    obtain ⟨T, hTG, hTeq⟩ := ih hSG'
    have hgG : g ∈ G := hSG (Finset.mem_coe.mpr (Finset.mem_insert_self g S))
    by_cases hg0 : g = 0
    · refine ⟨T, hTG, ?_⟩
      rw [Finset.sum_insert hgS, hg0, mul_zero, zero_add, hTeq]
    · obtain ⟨Tg, hTgG, hTg_eq⟩ := poly_mul_eq_list_sum ((c g).truncTotal N) g hgG hg0
      refine ⟨Tg ++ T, fun t ht ↦ (List.mem_append.mp ht).elim (hTgG t) (hTG t), ?_⟩
      rw [Finset.sum_insert hgS, hTg_eq, hTeq, List.map_append, List.sum_append]

/-- Over finitely many variables and a field `K`, if `rewriteStep m G` is `τ`-confluent for a
degree-compatible monomial order `m`, then `G` is a standard basis of `Ideal.span G`. -/
theorem isStandardBasis_of_isTauConfluent [Finite σ] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {G : Set (MvPowerSeries σ K)}
    (hτ : Relation.IsTauConfluent (rewriteStep m G)) :
    IsStandardBasis m G (Ideal.span G) := by
  classical
  refine ⟨Ideal.subset_span, fun f hfI hf0 ↦ ?_⟩
  let d₀ := leadingMonomial m f
  let N := d₀.degree + 1
  obtain ⟨c, hcG, hcsum⟩ := Submodule.mem_span_set.mp hfI
  obtain ⟨T, hTG, hT_eq⟩ := finset_trunc_mul_eq_list_sum c.support hcG c N
  let fN := (T.map fun t ↦ t.1 • (monomial t.2.1 (1 : K) * t.2.2)).sum
  have hfN_sum : fN = ∑ g ∈ c.support, ((c g).truncTotal N : MvPowerSeries σ K) * g := hT_eq.symm
  have hsub_ord : (N : ℕ∞) ≤ (f - fN).order := by
    have hdiff_eq : f - fN =
        ∑ g ∈ c.support, (c g - ((c g).truncTotal N : MvPowerSeries σ K)) * g := by
      rw [← hcsum, hfN_sum, Finsupp.sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [smul_eq_mul, sub_mul]
    rw [hdiff_eq]
    refine Finset.induction_on c.support (by simp) fun g S hgS ih ↦ ?_
    rw [Finset.sum_insert hgS]
    have hg_ord : (N : ℕ∞) ≤ ((c g - ((c g).truncTotal N : MvPowerSeries σ K)) * g).order := by
      have ht : (N : ℕ∞) ≤ (c g - ((c g).truncTotal N : MvPowerSeries σ K)).order :=
        adicDist_le_inv_two_pow_iff.mp (adicDist_sub_truncTotal_le (c g) N)
      exact ht.trans (le_self_add.trans le_order_mul)
    exact (le_min hg_ord ih).trans min_order_le_add
  have hfN_coeff : coeff d₀ fN = coeff d₀ f := by
    have hc : coeff d₀ (f - fN) = 0 :=
      coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self d₀.degree)) hsub_ord)
    rw [map_sub, sub_eq_zero] at hc
    exact hc.symm
  have hfN_lt : ∀ d, d ≺[m] d₀ → coeff d fN = 0 := by
    intro d hd
    have hdeg : d.degree < N := Nat.lt_succ_of_le (hm.degree_le_of_le hd.le)
    have hc : coeff d (f - fN) = 0 :=
      coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hdeg) hsub_ord)
    rw [map_sub, sub_eq_zero, coeff_eq_zero_of_lt_leadingMonomial hd] at hc
    exact hc.symm
  obtain ⟨d, hd_ord, hfN_top⟩ := list_topClosure_of_isTauConfluent hm hτ N T hTG
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
  obtain ⟨v, hv_ball, hfN_v⟩ :=
    Relation.topClosure_iff_nhds.mp hfN_top (Metric.ball d ((2 : ℝ)⁻¹ ^ N))
      (Metric.ball_mem_nhds d hpos)
  have hv_ord : (N : ℕ∞) ≤ v.order := by
    have hd_dist : adicDist d 0 ≤ (2 : ℝ)⁻¹ ^ N :=
      adicDist_le_inv_two_pow_iff.mpr (by simpa using hd_ord)
    have hvd_dist : adicDist v d < (2 : ℝ)⁻¹ ^ N := by
      simpa [WithAdicMetric.dist_eq_adicDist] using Metric.mem_ball.mp hv_ball
    have hv0 : adicDist v 0 ≤ (2 : ℝ)⁻¹ ^ N :=
      (adicDist_triangle_max v d 0).trans (max_le hvd_dist.le hd_dist)
    simpa using adicDist_le_inv_two_pow_iff.mp hv0
  have hv0 : coeff d₀ v = 0 :=
    coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self d₀.degree)) hv_ord)
  exact exists_divisor_of_reflTransGen_coeff_zero
    (hfN_coeff.symm ▸ coeff_leadingMonomial_ne_zero hf0) hfN_lt hv0 hfN_v

/-- Over finitely many variables and a field `K`, for a degree-compatible monomial order `m`,
`G` is a standard basis of `Ideal.span G` if and only if `rewriteStep m G` is `τ`-confluent. -/
theorem isStandardBasis_iff_isTauConfluent [Finite σ] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) (G : Set (MvPowerSeries σ K)) :
    IsStandardBasis m G (Ideal.span G) ↔ Relation.IsTauConfluent (rewriteStep m G) :=
  ⟨isTauConfluent_of_isStandardBasis hm, isStandardBasis_of_isTauConfluent hm⟩

/-- For a degree-compatible monomial order `m` over finitely many variables and a field `K`, if
`rewriteStep m G` is `τ`-confluent, then it is infinitary confluent. -/
theorem isInfinitaryConfluent_of_isTauConfluent [Finite σ] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {G : Set (MvPowerSeries σ K)}
    (hτ : Relation.IsTauConfluent (rewriteStep m G)) :
    Relation.IsInfinitaryConfluent (rewriteStep m G) := by
  have hG : IsStandardBasis m G (Ideal.span G) := isStandardBasis_of_isTauConfluent hm hτ
  intro f g h hfg hfh
  have hgh : g - h ∈ Ideal.span G := by
    rw [show g - h = (f - h) - (f - g) by abel]
    exact Ideal.sub_mem _ (sub_mem_ideal_of_topClosure hfh) (sub_mem_ideal_of_topClosure hfg)
  exact simul_exists_common_topClosure hm hG hgh

/-- For any subset `G : Set (MvPowerSeries σ K)` and degree-compatible monomial order `m` over
finitely many variables and a field `K`, `rewriteStep m G` is `τ`-confluent in `WithAdicMetric` if
and only if it is infinitary confluent. -/
theorem isTauConfluent_iff_isInfinitaryConfluent [Finite σ] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) (G : Set (MvPowerSeries σ K)) :
    Relation.IsTauConfluent (rewriteStep m G) ↔
      Relation.IsInfinitaryConfluent (rewriteStep m G) :=
  ⟨isInfinitaryConfluent_of_isTauConfluent hm, Relation.IsInfinitaryConfluent.isTauConfluent⟩

/-- Over finitely many variables and a field `K`, a subset `G` is a standard basis of
`Ideal.span G` with respect to a degree-compatible monomial order `m` if and only if
`rewriteStep m G` is infinitary confluent in `WithAdicMetric`. -/
theorem isStandardBasis_iff_isInfinitaryConfluent [Finite σ] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) (G : Set (MvPowerSeries σ K)) :
    IsStandardBasis m G (Ideal.span G) ↔ Relation.IsInfinitaryConfluent (rewriteStep m G) :=
  (isStandardBasis_iff_isTauConfluent hm G).trans (isTauConfluent_iff_isInfinitaryConfluent hm G)

end ConfluenceEquivalence

/-! ### 5. Non-confluent standard basis witness (`Example 4.2.1`) -/

section Example421

open scoped WithAdicMetric

/-- Generator set `G = {z - y, z - x, y - y^2, x - x^2}` in `MvPowerSeries (Fin 3) K`, where
`x = X 0`, `y = X 1`, `z = X 2` satisfy `x > y > z` under `MonomialOrder.degLex`. -/
noncomputable def ex421Set (K : Type*) [CommRing K] : Set (MvPowerSeries (Fin 3) K) :=
  {X 2 - X 1, X 2 - X 0, X 1 - X 1 ^ 2, X 0 - X 0 ^ 2}

/-- Definitional formula for `MvPowerSeries.ex421Set`. -/
theorem ex421Set_def (K : Type*) [CommRing K] :
    ex421Set K = {X 2 - X 1, X 2 - X 0, X 1 - X 1 ^ 2, X 0 - X 0 ^ 2} := rfl

private lemma X_ne_zero {σ K : Type*} [Semiring K] [Nontrivial K] (i : σ) :
    (X i : MvPowerSeries σ K) ≠ 0 := by
  intro h0
  have hc := congrArg (coeff (Finsupp.single i 1)) h0
  simp at hc

private lemma X_sq_eq_monomial {σ K : Type*} [CommSemiring K] (i : σ) :
    (X i : MvPowerSeries σ K) ^ 2 = monomial (Finsupp.single i 2) 1 := by
  rw [sq, X_def, monomial_mul_monomial, mul_one, ← Finsupp.single_add]

private lemma X_pow_eq_monomial_single {σ R : Type*} [CommSemiring R] (i : σ) (n : ℕ) :
    (X i : MvPowerSeries σ R) ^ n = monomial (Finsupp.single i n) 1 :=
  X_pow_eq i n

private lemma single_two_lt_single_one_degLex :
    Finsupp.single (2 : Fin 3) 1 ≺[MonomialOrder.degLex] Finsupp.single (1 : Fin 3) 1 := by
  rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
  right
  refine ⟨by simp, ?_⟩
  rw [Finsupp.Lex.lt_iff]
  refine ⟨1, fun j hj ↦ ?_, by simp⟩
  have hj0 : j = 0 := Fin.ext (by omega)
  subst hj0
  simp

private lemma single_two_lt_single_zero_degLex :
    Finsupp.single (2 : Fin 3) 1 ≺[MonomialOrder.degLex] Finsupp.single (0 : Fin 3) 1 := by
  rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
  right
  refine ⟨by simp, ?_⟩
  rw [Finsupp.Lex.lt_iff]
  refine ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp⟩

private lemma leadingMonomial_X_two_sub_X_of_lt (K : Type*) [Field K] {j : Fin 3}
    (hlt_m : Finsupp.single (2 : Fin 3) 1 ≺[MonomialOrder.degLex] Finsupp.single j 1) :
    leadingMonomial MonomialOrder.degLex ((X 2 - X j : MvPowerSeries (Fin 3) K)) =
      Finsupp.single 2 1 := by
  rw [sub_eq_add_neg]
  have hlt : leadingMonomial MonomialOrder.degLex (X 2 : MvPowerSeries (Fin 3) K) ≺[
      MonomialOrder.degLex]
      leadingMonomial MonomialOrder.degLex (-X j : MvPowerSeries (Fin 3) K) := by
    rwa [leadingMonomial_X, leadingMonomial_neg, leadingMonomial_X]
  rw [leadingMonomial_add_eq_left_of_lt (X_ne_zero 2) hlt, leadingMonomial_X]

private lemma leadingMonomial_X_sub_sq (K : Type*) [Field K] (i : Fin 3) :
    leadingMonomial MonomialOrder.degLex ((X i - X i ^ 2 : MvPowerSeries (Fin 3) K)) =
      Finsupp.single i 1 := by
  rw [sub_eq_add_neg]
  have hlt : leadingMonomial MonomialOrder.degLex (X i : MvPowerSeries (Fin 3) K) ≺[
      MonomialOrder.degLex]
      leadingMonomial MonomialOrder.degLex (-(X i ^ 2) : MvPowerSeries (Fin 3) K) := by
    rw [leadingMonomial_X, leadingMonomial_neg, X_sq_eq_monomial,
      leadingMonomial_monomial one_ne_zero]
    exact MonomialOrder.isDegreeCompatible_degLex _ _ (by simp)
  rw [leadingMonomial_add_eq_left_of_lt (X_ne_zero i) hlt, leadingMonomial_X]

private lemma X_sub_sq_ne_zero (K : Type*) [Field K] (i : Fin 3) :
    (X i - X i ^ 2 : MvPowerSeries (Fin 3) K) ≠ 0 := by
  intro h0
  have hc := congrArg (coeff (Finsupp.single i 1)) h0
  rw [map_sub, coeff_zero, X_sq_eq_monomial, coeff_index_single_self_X, coeff_monomial] at hc
  have hne : Finsupp.single i 1 ≠ Finsupp.single i 2 := by
    intro h
    have hi := congrArg (fun d : Fin 3 →₀ ℕ ↦ d i) h
    simp at hi
  rw [ite_eq_right hne, sub_zero] at hc
  exact one_ne_zero hc

private lemma X_two_sub_ne_zero (K : Type*) [Field K] {j : Fin 3} (hj : j ≠ 2) :
    (X 2 - X j : MvPowerSeries (Fin 3) K) ≠ 0 := by
  intro h0
  have hc := congrArg (coeff (Finsupp.single (2 : Fin 3) 1)) h0
  rw [map_sub, coeff_zero, coeff_index_single_self_X, coeff_X] at hc
  have hne : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single j 1 := by
    intro h
    have hi := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 2) h
    simp [hj.symm] at hi
  rw [ite_eq_right hne, sub_zero] at hc
  exact one_ne_zero hc

private lemma leadingCoeff_X_sub_sq (K : Type*) [Field K] (i : Fin 3) :
    leadingCoeff MonomialOrder.degLex (X i - X i ^ 2 : MvPowerSeries (Fin 3) K) = 1 := by
  rw [leadingCoeff_def, leadingMonomial_X_sub_sq K i, map_sub, coeff_index_single_self_X,
    X_sq_eq_monomial, coeff_monomial]
  have hne : Finsupp.single i 1 ≠ Finsupp.single i 2 := by
    intro h
    have hi := congrArg (fun d : Fin 3 →₀ ℕ ↦ d i) h
    simp at hi
  rw [ite_eq_right hne, sub_zero]

private lemma constantCoeff_eq_zero_of_mem_span_ex421 (K : Type*) [Field K]
    {f : MvPowerSeries (Fin 3) K} (hf : f ∈ Ideal.span (ex421Set K)) :
    constantCoeff f = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => rcases hg with rfl | rfl | rfl | rfl <;> simp
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul c _ _ ha => simp [ha]

/-- `ex421Set K` is a standard basis of `Ideal.span (ex421Set K)` with respect to
`MonomialOrder.degLex`. -/
theorem isStandardBasis_ex421 (K : Type*) [Field K] :
    IsStandardBasis MonomialOrder.degLex (ex421Set K) (Ideal.span (ex421Set K)) := by
  refine ⟨Ideal.subset_span, fun f hfI hf0 ↦ ?_⟩
  have hc0 : coeff (0 : Fin 3 →₀ ℕ) f = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_eq_zero_of_mem_span_ex421 K hfI
  have hlm_ne : leadingMonomial MonomialOrder.degLex f ≠ 0 := fun h0 ↦
    coeff_leadingMonomial_ne_zero hf0 (h0 ▸ hc0)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hlm_ne
  have hle : Finsupp.single i 1 ≤ leadingMonomial MonomialOrder.degLex f := fun j ↦ by
    by_cases hj : j = i
    · subst hj
      simpa using Nat.succ_le_of_lt (Nat.pos_of_ne_zero hi)
    · simp [hj]
  fin_cases i
  · refine ⟨X 0 - X 0 ^ 2, by simp [ex421Set], X_sub_sq_ne_zero K 0, ?_⟩
    rwa [leadingMonomial_X_sub_sq K 0]
  · refine ⟨X 1 - X 1 ^ 2, by simp [ex421Set], X_sub_sq_ne_zero K 1, ?_⟩
    rwa [leadingMonomial_X_sub_sq K 1]
  · refine ⟨X 2 - X 1, by simp [ex421Set], X_two_sub_ne_zero K (by decide), ?_⟩
    rwa [leadingMonomial_X_two_sub_X_of_lt K single_two_lt_single_one_degLex]

/-- The rewriting system induced by `ex421Set K` and `MonomialOrder.degLex` is `τ`-confluent in
`WithAdicMetric`. -/
theorem isTauConfluent_ex421 (K : Type*) [Field K] :
    Relation.IsTauConfluent (rewriteStep MonomialOrder.degLex (ex421Set K)) :=
  isTauConfluent_of_isStandardBasis MonomialOrder.isDegreeCompatible_degLex
    (isStandardBasis_ex421 K)

/-- The rewriting system induced by `ex421Set K` and `MonomialOrder.degLex` is infinitary
confluent in `WithAdicMetric`. -/
theorem isInfinitaryConfluent_ex421 (K : Type*) [Field K] :
    Relation.IsInfinitaryConfluent (rewriteStep MonomialOrder.degLex (ex421Set K)) :=
  isInfinitaryConfluent_of_isTauConfluent MonomialOrder.isDegreeCompatible_degLex
    (isTauConfluent_ex421 K)

private lemma rewriteStep_X_two_to_of_lt (K : Type*) [Field K] {j : Fin 3} (hj : j ≠ 2)
    (hlt : Finsupp.single (2 : Fin 3) 1 ≺[MonomialOrder.degLex] Finsupp.single j 1)
    (hmem : (X 2 - X j : MvPowerSeries (Fin 3) K) ∈ ex421Set K) :
    rewriteStep MonomialOrder.degLex (ex421Set K) (X 2) (X j) := by
  refine rewriteStep_iff_exists_divisor.mpr
    ⟨0, X 2 - X j, hmem, X_two_sub_ne_zero K hj, ?_, ?_⟩
  · rw [leadingMonomial_X_two_sub_X_of_lt K hlt, zero_add, coeff_index_single_self_X]
    exact one_ne_zero
  · have hlc : leadingCoeff MonomialOrder.degLex (X 2 - X j : MvPowerSeries (Fin 3) K) = 1 := by
      rw [leadingCoeff_def, leadingMonomial_X_two_sub_X_of_lt K hlt, map_sub,
        coeff_index_single_self_X, coeff_X]
      have hne : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single j 1 := by
        intro h
        have hi := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 2) h
        simp [hj.symm] at hi
      rw [ite_eq_right hne, sub_zero]
    rw [leadingMonomial_X_two_sub_X_of_lt K hlt, zero_add, coeff_index_single_self_X, hlc,
      div_one, one_smul, monomial_zero_one, one_mul, sub_sub_cancel]

/-- Under `rewriteStep MonomialOrder.degLex (ex421Set K)`, `X 2` rewrites in one step to `X 1`.
-/
theorem rewriteStep_X_two_to_X_one_ex421 (K : Type*) [Field K] :
    rewriteStep MonomialOrder.degLex (ex421Set K) (X 2) (X 1) :=
  rewriteStep_X_two_to_of_lt K (by decide) single_two_lt_single_one_degLex (by simp [ex421Set])

/-- Under `rewriteStep MonomialOrder.degLex (ex421Set K)`, `X 2` rewrites in one step to `X 0`.
-/
theorem rewriteStep_X_two_to_X_zero_ex421 (K : Type*) [Field K] :
    rewriteStep MonomialOrder.degLex (ex421Set K) (X 2) (X 0) :=
  rewriteStep_X_two_to_of_lt K (by decide) single_two_lt_single_zero_degLex (by simp [ex421Set])

private lemma rewriteStep_X_pow_succ_of_ne_two (K : Type*) [Field K] {i : Fin 3} (hi : i ≠ 2)
    (n : ℕ) {u : MvPowerSeries (Fin 3) K}
    (hu : rewriteStep MonomialOrder.degLex (ex421Set K) (X i ^ (n + 1)) u) :
    u = X i ^ (n + 2) := by
  obtain ⟨μ, s, hsG, _, hcf, rfl⟩ := rewriteStep_iff_exists_divisor.mp hu
  rw [X_pow_eq_monomial_single, coeff_monomial] at hcf
  have hsum : Finsupp.single i (n + 1) = μ + leadingMonomial MonomialOrder.degLex s :=
    by_contra fun hne ↦ hcf (ite_eq_right (Ne.symm hne))
  have h_only : ∀ {j : Fin 3}, j ≠ i →
      leadingMonomial MonomialOrder.degLex s = Finsupp.single j 1 → False := by
    intro j hji hlm
    rw [hlm] at hsum
    have hj := congrArg (fun d : Fin 3 →₀ ℕ ↦ d j) hsum
    simp [hji] at hj
  rcases hsG with rfl | rfl | rfl | rfl
  · exact absurd (leadingMonomial_X_two_sub_X_of_lt K single_two_lt_single_one_degLex)
      (h_only hi.symm)
  · exact absurd (leadingMonomial_X_two_sub_X_of_lt K single_two_lt_single_zero_degLex)
      (h_only hi.symm)
  · by_cases hi1 : i = 1
    · subst hi1
      have hμ : μ = Finsupp.single 1 n := by
        ext j
        have hj := congrArg (fun d : Fin 3 →₀ ℕ ↦ d j) hsum
        rw [leadingMonomial_X_sub_sq K 1] at hj
        by_cases hj1 : j = 1
        · subst hj1; simp at hj ⊢; omega
        · simp [hj1] at hj ⊢; omega
      rw [leadingMonomial_X_sub_sq K 1, hμ, ← Finsupp.single_add, X_pow_eq_monomial_single,
        coeff_monomial_same, leadingCoeff_X_sub_sq K 1, div_one, one_smul,
        ← X_pow_eq_monomial_single, ← X_pow_eq_monomial_single]
      ring
    · exact absurd (leadingMonomial_X_sub_sq K 1) (h_only (Ne.symm hi1))
  · by_cases hi0 : i = 0
    · subst hi0
      have hμ : μ = Finsupp.single 0 n := by
        ext j
        have hj := congrArg (fun d : Fin 3 →₀ ℕ ↦ d j) hsum
        rw [leadingMonomial_X_sub_sq K 0] at hj
        by_cases hj0 : j = 0
        · subst hj0; simp at hj ⊢; omega
        · simp [hj0] at hj ⊢; omega
      rw [leadingMonomial_X_sub_sq K 0, hμ, ← Finsupp.single_add, X_pow_eq_monomial_single,
        coeff_monomial_same, leadingCoeff_X_sub_sq K 0, div_one, one_smul,
        ← X_pow_eq_monomial_single, ← X_pow_eq_monomial_single]
      ring
    · exact absurd (leadingMonomial_X_sub_sq K 0) (h_only (Ne.symm hi0))

private lemma reflTransGen_X_eq_pow_of_ne_two (K : Type*) [Field K] {i : Fin 3} (hi : i ≠ 2)
    {u : MvPowerSeries (Fin 3) K}
    (hu : Relation.ReflTransGen (rewriteStep MonomialOrder.degLex (ex421Set K)) (X i) u) :
    ∃ n : ℕ, u = X i ^ (n + 1) := by
  induction hu with
  | refl => exact ⟨0, by simp⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨n, rfl⟩
    exact ⟨n + 1, rewriteStep_X_pow_succ_of_ne_two K hi n hbc⟩

/-- Every finite reduct of `X 1` under `rewriteStep MonomialOrder.degLex (ex421Set K)` is a
positive power `X 1 ^ (n + 1)`. -/
theorem reflTransGen_X_one_eq_pow_ex421 (K : Type*) [Field K] {u : MvPowerSeries (Fin 3) K}
    (hu : Relation.ReflTransGen (rewriteStep MonomialOrder.degLex (ex421Set K)) (X 1) u) :
    ∃ n : ℕ, u = X 1 ^ (n + 1) :=
  reflTransGen_X_eq_pow_of_ne_two K (by decide) hu

/-- Every finite reduct of `X 0` under `rewriteStep MonomialOrder.degLex (ex421Set K)` is a
positive power `X 0 ^ (n + 1)`. -/
theorem reflTransGen_X_zero_eq_pow_ex421 (K : Type*) [Field K] {v : MvPowerSeries (Fin 3) K}
    (hv : Relation.ReflTransGen (rewriteStep MonomialOrder.degLex (ex421Set K)) (X 0) v) :
    ∃ n : ℕ, v = X 0 ^ (n + 1) :=
  reflTransGen_X_eq_pow_of_ne_two K (by decide) hv

private lemma topClosure_X_zero_of_mem (K : Type*) [Field K] (i : Fin 3)
    (hmem : (X i - X i ^ 2 : MvPowerSeries (Fin 3) K) ∈ ex421Set K) :
    Relation.TopClosure (rewriteStep MonomialOrder.degLex (ex421Set K)) (X i) 0 := by
  have hpath : ∀ n : ℕ, Relation.ReflTransGen (rewriteStep MonomialOrder.degLex (ex421Set K))
      (X i) (X i ^ (n + 1)) := by
    intro n
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.tail ?_
      have hsub : (X i : MvPowerSeries (Fin 3) K) ^ (k + 1) -
          (coeff (Finsupp.single i (k + 1)) (X i ^ (k + 1)) /
            leadingCoeff MonomialOrder.degLex (X i - X i ^ 2 : MvPowerSeries (Fin 3) K)) •
          (monomial (Finsupp.single i k) 1 * (X i - X i ^ 2)) = X i ^ (k + 1 + 1) := by
        rw [X_pow_eq_monomial_single, coeff_monomial_same, leadingCoeff_X_sub_sq K i, div_one,
          one_smul, ← X_pow_eq_monomial_single, ← X_pow_eq_monomial_single]
        ring
      refine rewriteStep_iff_exists_divisor.mpr
        ⟨Finsupp.single i k, X i - X i ^ 2, hmem, X_sub_sq_ne_zero K i, ?_, ?_⟩
      · rw [leadingMonomial_X_sub_sq K i, ← Finsupp.single_add, X_pow_eq_monomial_single,
          coeff_monomial_same]
        exact one_ne_zero
      · rw [leadingMonomial_X_sub_sq K i, ← Finsupp.single_add]
        exact hsub.symm
  have htend : Tendsto (fun n : ℕ ↦ (X i : MvPowerSeries (Fin 3) K) ^ (n + 1)) atTop (𝓝 0) := by
    rw [WithAdicMetric.tendsto_iff_eventually_order_le]
    intro N
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    rw [sub_zero]
    have hord : ((n + 1 : ℕ) : ℕ∞) ≤ ((X i : MvPowerSeries (Fin 3) K) ^ (n + 1)).order := by
      simpa using le_order_pow_of_constantCoeff_eq_zero (n + 1) (constantCoeff_X i)
    exact le_trans (Nat.cast_le.mpr (by omega)) hord
  exact Relation.TopClosure.of_tendsto htend (.of_forall hpath)

/-- Under `WithAdicMetric` `Relation.TopClosure` for `ex421Set K`, `X 1` reduces to `0`. -/
theorem topClosure_X_one_zero_ex421 (K : Type*) [Field K] :
    Relation.TopClosure (rewriteStep MonomialOrder.degLex (ex421Set K)) (X 1) 0 :=
  topClosure_X_zero_of_mem K 1 (by simp [ex421Set])

/-- Under `WithAdicMetric` `Relation.TopClosure` for `ex421Set K`, `X 0` reduces to `0`. -/
theorem topClosure_X_zero_zero_ex421 (K : Type*) [Field K] :
    Relation.TopClosure (rewriteStep MonomialOrder.degLex (ex421Set K)) (X 0) 0 :=
  topClosure_X_zero_of_mem K 0 (by simp [ex421Set])

/-- The rewriting relation induced by `ex421Set K` and `MonomialOrder.degLex` is not confluent,
since `X 2` rewrites to both `X 1` and `X 0`, whose finite reducts remain disjoint powers
`X 1 ^ (n + 1)` and `X 0 ^ (m + 1)`. -/
theorem not_isConfluent_ex421 (K : Type*) [Field K] :
    ¬ Relation.IsConfluent (rewriteStep MonomialOrder.degLex (ex421Set K)) := by
  intro hconf
  obtain ⟨d, hd1, hd0⟩ := hconf (X 2) (X 1) (X 0)
    (Relation.ReflTransGen.single (rewriteStep_X_two_to_X_one_ex421 K))
    (Relation.ReflTransGen.single (rewriteStep_X_two_to_X_zero_ex421 K))
  obtain ⟨n, hn⟩ := reflTransGen_X_one_eq_pow_ex421 K hd1
  obtain ⟨m, hm⟩ := reflTransGen_X_zero_eq_pow_ex421 K hd0
  have heq : (X 1 : MvPowerSeries (Fin 3) K) ^ (n + 1) = X 0 ^ (m + 1) := hn.symm.trans hm
  have hc := congrArg (coeff (Finsupp.single (1 : Fin 3) (n + 1))) heq
  rw [X_pow_eq_monomial_single, X_pow_eq_monomial_single, coeff_monomial_same, coeff_monomial]
    at hc
  have hne : Finsupp.single (1 : Fin 3) (n + 1) ≠ Finsupp.single (0 : Fin 3) (m + 1) := by
    intro h
    have h1 := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 1) h
    simp at h1
  rw [ite_eq_right hne] at hc
  exact one_ne_zero hc

end Example421

end MvPowerSeries
