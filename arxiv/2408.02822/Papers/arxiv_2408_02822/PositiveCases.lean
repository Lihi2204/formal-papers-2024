module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryce Alan Christopherson, Jack Baretz,
   "When do the Kahn-Kalai Bounds Provide Nontrivial Information?", arXiv:2408.02822,
   https://arxiv.org/abs/2408.02822, DOI: https://doi.org/10.1186/s13660-025-03272-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted from Bryce Alan Christopherson and Jack Baretz, "When do the Kahn-Kalai Bounds Provide
Nontrivial Information?", arXiv:2408.02822 (https://arxiv.org/abs/2408.02822), J. Inequal. Appl.
2025, 23 (2025), https://doi.org/10.1186/s13660-025-03272-z. Copyright (c) 2024-2025 Bryce Alan
Christopherson and Jack Baretz. Licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
Disclaimer of Warranties). Modifications: AI-generated Lean 4 formalization adapted from the
source paper; no endorsement by the original authors or licensor is implied.
-/

public import Papers.arxiv_2408_02822.Background

import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold

/-!
# Asymptotically Perfect Information, Limit Regimes, and Principal-Family Obstructions

Formalization of Sections 3 and 4 of Christopherson and Baretz (`arXiv:2408.02822`): the width
`BooleanFunction.kahnKalaiWidth` of the Kahn–Kalai interval
$[q(\mathcal{F}),\, K \, q(\mathcal{F}) \, \log_2 \ell(\mathcal{F})]$, the asymptotic predicate
`BooleanFunction.ProvidesPerfectInfo` and its characterization via
$\log_2 \ell(\mathcal{F}_n) = o(1 / q(\mathcal{F}_n))$, consequences for diverging
$\ell(\mathcal{F}_n)$ and convergent Kahn–Kalai bounds (together with a boundary witness at
$C = 1$ constructed from disjoint uniform row families), and obstructions to nontrivial
information for principal upper sets and upper sets whose minimal elements do not eventually have
empty intersection when $K \ge 2$.

## Main declarations

- `BooleanFunction.kahnKalaiWidth`, `BooleanFunction.kahnKalaiWidth_eq_mul`,
  `BooleanFunction.criticalProb_mem_Icc_kahnKalai`,
  `BooleanFunction.sub_one_mul_expectationThreshold_le_kahnKalaiWidth`
- `BooleanFunction.ProvidesPerfectInfo`,
  `BooleanFunction.providesPerfectInfo_iff_isLittleO_sub_one`,
  `BooleanFunction.tendsto_expectationThreshold_zero_of_providesPerfectInfo`,
  `BooleanFunction.tendsto_kahnKalaiBound_zero_of_providesPerfectInfo`,
  `BooleanFunction.tendsto_expectationThreshold_mul_logb_zero_of_providesPerfectInfo`,
  `BooleanFunction.tendsto_criticalProb_zero_of_providesPerfectInfo`,
  `BooleanFunction.providesNontrivialInfo_of_providesPerfectInfo`,
  `BooleanFunction.providesPerfectInfo_hittingFamily_univ`
- `BooleanFunction.providesPerfectInfo_iff_isLittleO`,
  `BooleanFunction.providesPerfectInfo_iff_isLittleO_of_one_lt`,
  `BooleanFunction.providesPerfectInfo_iff_tendsto_div_zero`,
  `BooleanFunction.exists_principalUpper_perfectInfo_at_one_not_isLittleO`
- `BooleanFunction.eventually_logb_ellParam_lt_and_tendsto_inv_expectationThreshold_of_pos`,
  `BooleanFunction.eventually_logb_ellParam_lt_and_tendsto_inv_expectationThreshold`
- `BooleanFunction.not_providesPerfectInfo_of_tendsto_kahnKalaiBound_pos`,
  `BooleanFunction.providesNontrivialInfo_and_not_providesPerfectInfo_of_tendsto_kahnKalaiBound`,
  `BooleanFunction.disjointRowFamily`, `BooleanFunction.isNontrivialUpperSet_disjointRowFamily`,
  `BooleanFunction.expectationThreshold_disjointRowFamily`,
  `BooleanFunction.ellParam_disjointRowFamily`,
  `BooleanFunction.exists_tendsto_kahnKalaiBound_one_not_providesNontrivialInfo`,
  `BooleanFunction.exists_tendsto_kahnKalaiBound_one_not_info_of_isParkPhamConstant`,
  `BooleanFunction.exists_tendsto_kahnKalaiBound_of_pos`
- `BooleanFunction.IsPrincipalUpperSet`,
  `BooleanFunction.isPrincipalUpperSet_iff_card_minimalElements_eq_one`,
  `BooleanFunction.not_providesNontrivialInfo_of_isPrincipalUpperSet`
- `BooleanFunction.minimalInter`, `BooleanFunction.coe_minimalInter_eq_biInter`,
  `BooleanFunction.not_providesNontrivialInfo_of_not_eventually_minimalInter_empty`,
  `BooleanFunction.eventually_minimalInter_eq_empty_of_providesNontrivialInfo`,
  `BooleanFunction.exists_not_isPrincipalUpperSet_minimalInter_nonempty`

## Source correspondence

- `newmain.tex`, Section 3 (Easy Positive Cases, lines 146–196):
  interval width and containment (`kahnKalaiWidth`, `kahnKalaiWidth_eq_mul`,
  `criticalProb_mem_Icc_kahnKalai`, `sub_one_mul_expectationThreshold_le_kahnKalaiWidth`,
  lines 149–159), asymptotically perfect information (`ProvidesPerfectInfo`,
  `providesPerfectInfo_iff_isLittleO_sub_one`, vanishing consequences on lines 153 & 159),
  Theorem  (`providesPerfectInfo_iff_isLittleO`,
  `providesPerfectInfo_iff_isLittleO_of_one_lt`, `providesPerfectInfo_iff_tendsto_div_zero`,
  `exists_principalUpper_perfectInfo_at_one_not_isLittleO`, lines 182–184),
  Remark
  (`eventually_logb_ellParam_lt_and_tendsto_inv_expectationThreshold`, lines 188–190), and the
  second remark of Section 3 (`not_providesPerfectInfo_of_tendsto_kahnKalaiBound_pos`,
  `providesNontrivialInfo_and_not_providesPerfectInfo_of_tendsto_kahnKalaiBound`,
  `disjointRowFamily`, `exists_tendsto_kahnKalaiBound_one_not_providesNontrivialInfo`,
  lines 192–195).
- `newmain.tex`, Section 4 (A Simple Case Where We Do Not Get New
  Information, lines 199–224): `IsPrincipalUpperSet` and
  `isPrincipalUpperSet_iff_card_minimalElements_eq_one` (lines 202, 209), Theorem

  (`not_providesNontrivialInfo_of_isPrincipalUpperSet`, lines 204–211), minimal-element
  intersection `minimalInter` and Lemma
  (`not_providesNontrivialInfo_of_not_eventually_minimalInter_empty`, lines 215–221), and its
  contrapositive `eventually_minimalInter_eq_empty_of_providesNontrivialInfo` (line 223).

## Formalization Notes

- In the second remark of Section 3 (line 193), the source states that if there is $0 < C \le 1$
  such that $\lim_{n \to \infty} K q(\mathcal{F}_n) \log_2 \ell(\mathcal{F}_n) = C$, then the
  Kahn–Kalai bounds provide new—but not perfect—information and
  $q(\mathcal{F}_n) \log_2 \ell(\mathcal{F}_n) \to C / K \le 1 / K$. Non-perfect information and
  the limit $q(\mathcal{F}_n) \log_2 \ell(\mathcal{F}_n) \to C / K \le 1 / K$ hold for all
  $0 < C \le 1$ (`BooleanFunction.not_providesPerfectInfo_of_tendsto_kahnKalaiBound_pos`), and
  strict inequality $0 < C < 1$ yields `BooleanFunction.ProvidesNontrivialInfo` as well
  (`BooleanFunction.providesNontrivialInfo_and_not_providesPerfectInfo_of_tendsto_kahnKalaiBound`).
  At the boundary value $C = 1$, however, convergence
  $K q(\mathcal{F}_n) \log_2 \ell(\mathcal{F}_n) \to 1$ from above need not imply that
  $K q(\mathcal{F}_n) \log_2 \ell(\mathcal{F}_n) < 1$ eventually holds, as witnessed for every
  $K > 0$ by `BooleanFunction.disjointRowFamily`
  (`BooleanFunction.exists_tendsto_kahnKalaiBound_one_not_providesNontrivialInfo`).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

/-! ### Kahn–Kalai Interval Width and Asymptotically Perfect Information -/

section PerfectInfo

/-- The width $K \, q(\mathcal{F}) \, \log_2 \ell(\mathcal{F}) - q(\mathcal{F})$ of the
Kahn–Kalai interval $[q(\mathcal{F}),\, K \, q(\mathcal{F}) \, \log_2 \ell(\mathcal{F})]$. -/
def kahnKalaiWidth {X : Type*} [Fintype X] (K : ℝ) (ℱ : Set (Finset X)) : ℝ :=
  kahnKalaiBound K ℱ - expectationThreshold ℱ

/-- Definitional unfolding of `BooleanFunction.kahnKalaiWidth`. -/
lemma kahnKalaiWidth_def {X : Type*} [Fintype X] (K : ℝ) (ℱ : Set (Finset X)) :
    kahnKalaiWidth K ℱ = kahnKalaiBound K ℱ - expectationThreshold ℱ := rfl

/-- Factored form of `BooleanFunction.kahnKalaiWidth`:
$K \, q(\mathcal{F}) \, \log_2 \ell(\mathcal{F}) - q(\mathcal{F}) =
(K \log_2 \ell(\mathcal{F}) - 1) \, q(\mathcal{F})$. -/
lemma kahnKalaiWidth_eq_mul {X : Type*} [Fintype X] (K : ℝ) (ℱ : Set (Finset X)) :
    kahnKalaiWidth K ℱ = (K * Real.logb 2 (ellParam ℱ : ℝ) - 1) * expectationThreshold ℱ := by
  rw [kahnKalaiWidth_def, kahnKalaiBound_def]
  ring

/-- For any universal Park–Pham constant $K$ and nontrivial upper set $\mathcal{F}$, the critical
probability $p_c(\mathcal{F})$ belongs to the closed interval
$[q(\mathcal{F}),\, K \, q(\mathcal{F}) \, \log_2 \ell(\mathcal{F})]$. -/
lemma criticalProb_mem_Icc_kahnKalai.{u} {K : ℝ} (hK : IsParkPhamConstant.{u} K)
    {X : Type u} [Fintype X] {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) :
    criticalProb ℱ ∈ Set.Icc (expectationThreshold ℱ) (kahnKalaiBound K ℱ) :=
  isParkPhamConstant_iff.mp hK ℱ hℱ

/-- Since $\log_2 \ell(\mathcal{F}) \ge 1$, for $K \ge 0$ and any nontrivial upper set
$\mathcal{F}$ the interval width satisfies
$(K - 1) \, q(\mathcal{F}) \le K \, q(\mathcal{F}) \, \log_2 \ell(\mathcal{F}) - q(\mathcal{F})$. -/
lemma sub_one_mul_expectationThreshold_le_kahnKalaiWidth {X : Type*} [Fintype X] {K : ℝ}
    {ℱ : Set (Finset X)} (hK : 0 ≤ K) (hℱ : IsNontrivialUpperSet ℱ) :
    (K - 1) * expectationThreshold ℱ ≤ kahnKalaiWidth K ℱ := by
  rw [kahnKalaiWidth_def]
  linarith [le_kahnKalaiBound_of_nonneg hK hℱ]

/-- The Kahn–Kalai bounds with constant $K$ provide asymptotically perfect information for a
sequence of set families $\mathcal{F}_n \subseteq \mathcal{P}(X_n)$ if the interval width
`BooleanFunction.kahnKalaiWidth K (ℱ n)` converges to $0$ as $n \to \infty$. -/
def ProvidesPerfectInfo.{u} (K : ℝ) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    (ℱ : ∀ n, Set (Finset (X n))) : Prop :=
  Filter.Tendsto (fun n ↦ kahnKalaiWidth K (ℱ n)) Filter.atTop (nhds 0)

/-- Definitional characterization of `BooleanFunction.ProvidesPerfectInfo`. -/
lemma providesPerfectInfo_def.{u} (K : ℝ) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    (ℱ : ∀ n, Set (Finset (X n))) :
    ProvidesPerfectInfo K ℱ ↔
      Filter.Tendsto (fun n ↦ kahnKalaiWidth K (ℱ n)) Filter.atTop (nhds 0) := Iff.rfl

/-- Simp characterization of `BooleanFunction.ProvidesPerfectInfo`. -/
@[simp, grind =] lemma providesPerfectInfo_iff.{u} {K : ℝ} {X : ℕ → Type u}
    [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))} :
    ProvidesPerfectInfo K ℱ ↔
      Filter.Tendsto (fun n ↦ kahnKalaiWidth K (ℱ n)) Filter.atTop (nhds 0) := Iff.rfl

/-- For a sequence of nontrivial upper sets, the Kahn–Kalai bounds with constant $K$ provide
asymptotically perfect information if and only if
$K \log_2 \ell(\mathcal{F}_n) - 1 = o(1 / q(\mathcal{F}_n))$ as $n \to \infty$. -/
theorem providesPerfectInfo_iff_isLittleO_sub_one.{u} (K : ℝ) {X : ℕ → Type u}
    [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) :
    ProvidesPerfectInfo K ℱ ↔
      Asymptotics.IsLittleO Filter.atTop
        (fun n ↦ K * Real.logb 2 (ellParam (ℱ n) : ℝ) - 1)
        (fun n ↦ 1 / expectationThreshold (ℱ n)) := by
  have hInvNe : ∀ n, 1 / expectationThreshold (ℱ n) ≠ 0 :=
    fun n ↦ one_div_ne_zero (expectationThreshold_pos (hℱ n)).ne'
  rw [providesPerfectInfo_def,
    Asymptotics.isLittleO_iff_tendsto fun n hZero ↦ absurd hZero (hInvNe n)]
  refine Filter.tendsto_congr fun n ↦ ?_
  rw [kahnKalaiWidth_eq_mul, one_div, div_inv_eq_mul]

/-- For $1 < K$ and a sequence of nontrivial upper sets, asymptotically perfect information forces
$q(\mathcal{F}_n) \to 0$. -/
theorem tendsto_expectationThreshold_zero_of_providesPerfectInfo_of_one_lt.{u} {K : ℝ}
    (hK : 1 < K) {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) (hPerf : ProvidesPerfectInfo K ℱ) :
    Filter.Tendsto (fun n ↦ expectationThreshold (ℱ n)) Filter.atTop (nhds 0) := by
  have hSubPos : 0 < K - 1 := sub_pos.mpr hK
  have hUpper : Filter.Tendsto (fun n ↦ kahnKalaiWidth K (ℱ n) / (K - 1))
      Filter.atTop (nhds 0) := by
    simpa only [zero_div] using (providesPerfectInfo_def K ℱ |>.mp hPerf).div_const (K - 1)
  refine squeeze_zero (fun n ↦ (expectationThreshold_pos (hℱ n)).le) (fun n ↦ ?_) hUpper
  rw [le_div_iff₀ hSubPos, mul_comm]
  exact sub_one_mul_expectationThreshold_le_kahnKalaiWidth (by linarith) (hℱ n)

/-- For any universal Park–Pham constant $K$ and sequence of nontrivial upper sets,
asymptotically perfect information forces $q(\mathcal{F}_n) \to 0$. -/
theorem tendsto_expectationThreshold_zero_of_providesPerfectInfo.{u} {K : ℝ}
    (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hPerf : ProvidesPerfectInfo K ℱ) :
    Filter.Tendsto (fun n ↦ expectationThreshold (ℱ n)) Filter.atTop (nhds 0) :=
  tendsto_expectationThreshold_zero_of_providesPerfectInfo_of_one_lt
    (one_lt_of_isParkPhamConstant hK) hℱ hPerf

/-- For $1 < K$ and a sequence of nontrivial upper sets, asymptotically perfect information forces
the Kahn–Kalai upper bound $K \, q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n)$ to converge to
$0$. -/
theorem tendsto_kahnKalaiBound_zero_of_providesPerfectInfo_of_one_lt.{u} {K : ℝ}
    (hK : 1 < K) {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) (hPerf : ProvidesPerfectInfo K ℱ) :
    Filter.Tendsto (fun n ↦ kahnKalaiBound K (ℱ n)) Filter.atTop (nhds 0) := by
  have hq := tendsto_expectationThreshold_zero_of_providesPerfectInfo_of_one_lt hK hℱ hPerf
  have hSum := (providesPerfectInfo_def K ℱ |>.mp hPerf).add hq
  rw [add_zero] at hSum
  refine hSum.congr fun n ↦ ?_
  rw [kahnKalaiWidth_def, sub_add_cancel]

/-- For any universal Park–Pham constant $K$ and sequence of nontrivial upper sets,
asymptotically perfect information forces $K \, q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) \to
0$. -/
theorem tendsto_kahnKalaiBound_zero_of_providesPerfectInfo.{u} {K : ℝ}
    (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hPerf : ProvidesPerfectInfo K ℱ) :
    Filter.Tendsto (fun n ↦ kahnKalaiBound K (ℱ n)) Filter.atTop (nhds 0) :=
  tendsto_kahnKalaiBound_zero_of_providesPerfectInfo_of_one_lt
    (one_lt_of_isParkPhamConstant hK) hℱ hPerf

/-- For $1 < K$ and a sequence of nontrivial upper sets, asymptotically perfect information forces
$q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) \to 0$. -/
theorem tendsto_expectationThreshold_mul_logb_zero_of_providesPerfectInfo_of_one_lt.{u} {K : ℝ}
    (hK : 1 < K) {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) (hPerf : ProvidesPerfectInfo K ℱ) :
    Filter.Tendsto
      (fun n ↦ expectationThreshold (ℱ n) * Real.logb 2 (ellParam (ℱ n) : ℝ))
      Filter.atTop (nhds 0) := by
  have hKK := tendsto_kahnKalaiBound_zero_of_providesPerfectInfo_of_one_lt hK hℱ hPerf
  have hDiv := hKK.div_const K
  rw [zero_div] at hDiv
  have hKNe : K ≠ 0 := (zero_lt_one.trans hK).ne'
  refine hDiv.congr fun n ↦ ?_
  rw [kahnKalaiBound_def, mul_assoc, mul_div_cancel_left₀ _ hKNe]

/-- For any universal Park–Pham constant $K$ and sequence of nontrivial upper sets,
asymptotically perfect information forces
$q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) \to 0$. -/
theorem tendsto_expectationThreshold_mul_logb_zero_of_providesPerfectInfo.{u} {K : ℝ}
    (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hPerf : ProvidesPerfectInfo K ℱ) :
    Filter.Tendsto
      (fun n ↦ expectationThreshold (ℱ n) * Real.logb 2 (ellParam (ℱ n) : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_expectationThreshold_mul_logb_zero_of_providesPerfectInfo_of_one_lt
    (one_lt_of_isParkPhamConstant hK) hℱ hPerf

/-- For any universal Park–Pham constant $K$ and sequence of nontrivial upper sets,
asymptotically perfect information forces the critical probability $p_c(\mathcal{F}_n)$ to
converge to $0$. -/
theorem tendsto_criticalProb_zero_of_providesPerfectInfo.{u} {K : ℝ}
    (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hPerf : ProvidesPerfectInfo K ℱ) :
    Filter.Tendsto (fun n ↦ criticalProb (ℱ n)) Filter.atTop (nhds 0) :=
  squeeze_zero (fun n ↦ (criticalProb_pos (hℱ n)).le)
    (fun n ↦ (criticalProb_mem_Icc_kahnKalai hK (hℱ n)).2)
    (tendsto_kahnKalaiBound_zero_of_providesPerfectInfo hK hℱ hPerf)

/-- For $1 < K$ and a sequence of nontrivial upper sets, asymptotically perfect information implies
that the Kahn–Kalai bounds provide nontrivial information. -/
theorem providesNontrivialInfo_of_providesPerfectInfo_of_one_lt.{u} {K : ℝ}
    (hK : 1 < K) {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) (hPerf : ProvidesPerfectInfo K ℱ) :
    ProvidesNontrivialInfo K ℱ := by
  rw [providesNontrivialInfo_iff_eventually]
  exact (tendsto_order.mp
    (tendsto_kahnKalaiBound_zero_of_providesPerfectInfo_of_one_lt hK hℱ hPerf)).2 1 zero_lt_one

/-- For any universal Park–Pham constant $K$ and sequence of nontrivial upper sets,
asymptotically perfect information implies that the Kahn–Kalai bounds provide nontrivial
information. -/
theorem providesNontrivialInfo_of_providesPerfectInfo.{u} {K : ℝ}
    (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hPerf : ProvidesPerfectInfo K ℱ) :
    ProvidesNontrivialInfo K ℱ :=
  providesNontrivialInfo_of_providesPerfectInfo_of_one_lt
    (one_lt_of_isParkPhamConstant hK) hℱ hPerf

/-- Positive non-vacuity witness for `BooleanFunction.ProvidesPerfectInfo`: on the full-ground
hitting families on `Fin (n + 2)`, the Kahn–Kalai bounds provide asymptotically perfect
information at every real constant $K$. -/
theorem providesPerfectInfo_hittingFamily_univ (K : ℝ) :
    ProvidesPerfectInfo K
      (fun n : ℕ ↦ hittingFamily (Finset.univ : Finset (Fin (n + 2)))) := by
  let ℱ : ∀ n, Set (Finset (Fin (n + 2))) :=
    fun n ↦ hittingFamily (Finset.univ : Finset (Fin (n + 2)))
  have hUp : ∀ n, IsNontrivialUpperSet (ℱ n) :=
    fun _ ↦ isNontrivialUpperSet_hittingFamily Finset.univ_nonempty
  have hq : Filter.Tendsto (fun n ↦ expectationThreshold (ℱ n)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ (expectationThreshold_pos (hUp n)).le)
      (fun n ↦ expectationThreshold_le_criticalProb (hUp n))
      tendsto_criticalProb_hittingFamily_univ_zero
  have hKK : Filter.Tendsto (fun n ↦ kahnKalaiBound K (ℱ n)) Filter.atTop (nhds 0) :=
    tendsto_kahnKalaiBound_zero_of_ellParam_bdd hUp hq
      ⟨2, fun _ ↦ (ellParam_hittingFamily Finset.univ_nonempty).le⟩ K
  rw [providesPerfectInfo_def]
  simpa only [sub_zero, kahnKalaiWidth_def] using hKK.sub hq

/-- For $1 < K$ and any sequence of nontrivial upper sets $\mathcal{F}_n$, the Kahn–Kalai bounds
with constant $K$ provide asymptotically perfect information if and only if
$\log_2 \ell(\mathcal{F}_n) = o(1 / q(\mathcal{F}_n))$ as $n \to \infty$. -/
theorem providesPerfectInfo_iff_isLittleO_of_one_lt.{u} {K : ℝ} (hK : 1 < K)
    {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) :
    ProvidesPerfectInfo K ℱ ↔
      Asymptotics.IsLittleO Filter.atTop
        (fun n ↦ Real.logb 2 (ellParam (ℱ n) : ℝ))
        (fun n ↦ 1 / expectationThreshold (ℱ n)) := by
  have hInvNe : ∀ n, 1 / expectationThreshold (ℱ n) ≠ 0 :=
    fun n ↦ one_div_ne_zero (expectationThreshold_pos (hℱ n)).ne'
  have hRatioEq : (fun n ↦ Real.logb 2 (ellParam (ℱ n) : ℝ) / (1 / expectationThreshold (ℱ n))) =
      fun n ↦ expectationThreshold (ℱ n) * Real.logb 2 (ellParam (ℱ n) : ℝ) := by
    ext n; rw [one_div, div_inv_eq_mul, mul_comm]
  rw [Asymptotics.isLittleO_iff_tendsto fun n hZero ↦ absurd hZero (hInvNe n), hRatioEq]
  refine ⟨tendsto_expectationThreshold_mul_logb_zero_of_providesPerfectInfo_of_one_lt hK hℱ,
    fun hMul ↦ ?_⟩
  have hq : Filter.Tendsto (fun n ↦ expectationThreshold (ℱ n)) Filter.atTop (nhds 0) :=
    squeeze_zero (fun n ↦ (expectationThreshold_pos (hℱ n)).le)
      (fun n ↦ le_mul_of_one_le_right (expectationThreshold_pos (hℱ n)).le
        (one_le_logb_two_ellParam (ℱ n))) hMul
  have hKK : Filter.Tendsto (fun n ↦ kahnKalaiBound K (ℱ n)) Filter.atTop (nhds 0) := by
    have hCMul := hMul.const_mul K
    rw [mul_zero] at hCMul
    exact hCMul.congr fun n ↦ by rw [kahnKalaiBound_def, mul_assoc]
  rw [providesPerfectInfo_def]
  simpa only [sub_zero, kahnKalaiWidth_def] using hKK.sub hq

/-- Characterization of asymptotically perfect information: for any universal Park–Pham constant
$K$ and sequence of nontrivial upper sets $\mathcal{F}_n$, `ProvidesPerfectInfo K ℱ` holds if and
only if $\log_2 \ell(\mathcal{F}_n) = o(1 / q(\mathcal{F}_n))$ as $n \to \infty$. -/
theorem providesPerfectInfo_iff_isLittleO.{u} {K : ℝ} (hK : IsParkPhamConstant.{u} K)
    {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) :
    ProvidesPerfectInfo K ℱ ↔
      Asymptotics.IsLittleO Filter.atTop
        (fun n ↦ Real.logb 2 (ellParam (ℱ n) : ℝ))
        (fun n ↦ 1 / expectationThreshold (ℱ n)) :=
  providesPerfectInfo_iff_isLittleO_of_one_lt (one_lt_of_isParkPhamConstant hK) hℱ

/-- Ratio-limit characterization of asymptotically perfect information: for any universal
Park–Pham constant $K$ and sequence of nontrivial upper sets $\mathcal{F}_n$,
`ProvidesPerfectInfo K ℱ` holds if and only if
$\log_2 \ell(\mathcal{F}_n) / (1 / q(\mathcal{F}_n)) \to 0$ as $n \to \infty$. -/
theorem providesPerfectInfo_iff_tendsto_div_zero.{u} {K : ℝ} (hK : IsParkPhamConstant.{u} K)
    {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) :
    ProvidesPerfectInfo K ℱ ↔
      Filter.Tendsto
        (fun n ↦ Real.logb 2 (ellParam (ℱ n) : ℝ) / (1 / expectationThreshold (ℱ n)))
        Filter.atTop (nhds 0) := by
  have hInvNe : ∀ n, 1 / expectationThreshold (ℱ n) ≠ 0 :=
    fun n ↦ one_div_ne_zero (expectationThreshold_pos (hℱ n)).ne'
  rw [providesPerfectInfo_iff_isLittleO hK hℱ,
    Asymptotics.isLittleO_iff_tendsto fun n hZero ↦ absurd hZero (hInvNe n)]

/-- Boundary sharpness of $1 < K$ in `BooleanFunction.providesPerfectInfo_iff_isLittleO_of_one_lt`:
for the class of principal upper sets (where $K = 1$ is a valid class-specific Park–Pham constant),
the constant dictator sequence on `Fin 2` satisfies `ProvidesPerfectInfo 1` even though
$\log_2 \ell(\mathcal{F}_n)$ is not $o(1 / q(\mathcal{F}_n))$. -/
theorem exists_principalUpper_perfectInfo_at_one_not_isLittleO :
    ProvidesPerfectInfo 1 (fun _ : ℕ ↦ principalUpper ({(0 : Fin 2)} : Finset (Fin 2))) ∧
      ¬ Asymptotics.IsLittleO Filter.atTop
        (fun n : ℕ ↦ Real.logb 2
          (ellParam ((fun _ : ℕ ↦ principalUpper ({(0 : Fin 2)} : Finset (Fin 2))) n) : ℝ))
        (fun n : ℕ ↦ 1 / expectationThreshold
          ((fun _ : ℕ ↦ principalUpper ({(0 : Fin 2)} : Finset (Fin 2))) n)) := by
  have hEll : ellParam (principalUpper ({(0 : Fin 2)} : Finset (Fin 2))) = 2 := by
    rw [ellParam_principalUpper, Finset.card_singleton]; norm_num
  have hLog : Real.logb 2
      (ellParam (principalUpper ({(0 : Fin 2)} : Finset (Fin 2))) : ℝ) = 1 := by
    rw [hEll, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
  have hq : expectationThreshold (principalUpper ({(0 : Fin 2)} : Finset (Fin 2))) = 1 / 2 :=
    expectationThreshold_dictator (0 : Fin 2)
  refine ⟨?_, fun hLittle ↦ ?_⟩
  · rw [providesPerfectInfo_def]
    have hZero : (fun _ : ℕ ↦
        kahnKalaiWidth 1 (principalUpper ({(0 : Fin 2)} : Finset (Fin 2)))) = fun _ ↦ 0 := by
      ext _; rw [kahnKalaiWidth_eq_mul, hLog, hq]; norm_num
    rw [hZero]
    exact tendsto_const_nhds
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Asymptotics.isLittleO_iff.mp hLittle (show (0 : ℝ) < 1 / 4 by norm_num))
    have hLe := hN N le_rfl
    dsimp only at hLe
    rw [hLog, hq] at hLe
    norm_num at hLe

end PerfectInfo

/-! ### Diverging Minimal-Element Width and Limit Regimes of the Kahn–Kalai Bound -/

section LimitRegimes

/-- For $0 < K$ and a sequence of nontrivial upper sets with $\ell(\mathcal{F}_n) \to \infty$, if
the Kahn–Kalai bounds provide nontrivial information then
$\log_2 \ell(\mathcal{F}_n) < 1 / (K \, q(\mathcal{F}_n))$ holds for all sufficiently large $n$
and $1 / q(\mathcal{F}_n) \to \infty$. -/
theorem eventually_logb_ellParam_lt_and_tendsto_inv_expectationThreshold_of_pos.{u} {K : ℝ}
    (hK : 0 < K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hEll : Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop)
    (hInfo : ProvidesNontrivialInfo K ℱ) :
    (∃ N : ℕ, ∀ n ≥ N,
      Real.logb 2 (ellParam (ℱ n) : ℝ) < 1 / (K * expectationThreshold (ℱ n))) ∧
      Filter.Tendsto (fun n ↦ 1 / expectationThreshold (ℱ n)) Filter.atTop Filter.atTop := by
  obtain ⟨N, hN⟩ := providesNontrivialInfo_def K ℱ |>.mp hInfo
  have hEvLt : ∀ n ≥ N,
      Real.logb 2 (ellParam (ℱ n) : ℝ) < 1 / (K * expectationThreshold (ℱ n)) := fun n hn ↦ by
    have hKqPos : 0 < K * expectationThreshold (ℱ n) :=
      mul_pos hK (expectationThreshold_pos (hℱ n))
    rw [lt_div_iff₀' hKqPos, ← kahnKalaiBound_def]
    exact hN n hn
  refine ⟨⟨N, hEvLt⟩, Filter.tendsto_atTop.mpr fun B ↦ ?_⟩
  let m : ℕ := Nat.ceil (max B 0 / K)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hEll (2 ^ m))
  refine Filter.eventually_atTop.mpr ⟨max N M, fun n hn ↦ ?_⟩
  have hPowLe : ((2 : ℝ) ^ m) ≤ (ellParam (ℱ n) : ℝ) := by
    exact_mod_cast hM n ((le_max_right N M).trans hn)
  have hLogGe : (m : ℝ) ≤ Real.logb 2 (ellParam (ℱ n) : ℝ) := by
    calc (m : ℝ) = Real.logb 2 ((2 : ℝ) ^ m) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      _ ≤ Real.logb 2 (ellParam (ℱ n) : ℝ) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) hPowLe
  have hCeil : max B 0 ≤ K * (m : ℝ) := by
    have hm : max B 0 / K ≤ (m : ℝ) := Nat.le_ceil _
    have hMul := (div_le_iff₀ hK).mp hm
    linarith
  have hKKLt : K * Real.logb 2 (ellParam (ℱ n) : ℝ) < 1 / expectationThreshold (ℱ n) := by
    have hqPos : 0 < expectationThreshold (ℱ n) := expectationThreshold_pos (hℱ n)
    rw [lt_div_iff₀ hqPos, mul_right_comm, ← kahnKalaiBound_def]
    exact hN n ((le_max_left N M).trans hn)
  exact (le_max_left B 0).trans (hCeil.trans ((mul_le_mul_of_nonneg_left hLogGe hK.le).trans
    hKKLt.le))

/-- For any universal Park–Pham constant $K$ and sequence of nontrivial upper sets with
$\ell(\mathcal{F}_n) \to \infty$, if the Kahn–Kalai bounds provide nontrivial information then
$\log_2 \ell(\mathcal{F}_n) < 1 / (K \, q(\mathcal{F}_n))$ holds for all sufficiently large $n$
and $1 / q(\mathcal{F}_n) \to \infty$. -/
theorem eventually_logb_ellParam_lt_and_tendsto_inv_expectationThreshold.{u} {K : ℝ}
    (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hEll : Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop)
    (hInfo : ProvidesNontrivialInfo K ℱ) :
    (∃ N : ℕ, ∀ n ≥ N,
      Real.logb 2 (ellParam (ℱ n) : ℝ) < 1 / (K * expectationThreshold (ℱ n))) ∧
      Filter.Tendsto (fun n ↦ 1 / expectationThreshold (ℱ n)) Filter.atTop Filter.atTop :=
  eventually_logb_ellParam_lt_and_tendsto_inv_expectationThreshold_of_pos
    (pos_of_isParkPhamConstant hK) hℱ hEll hInfo

/-- For $1 < K$, if $0 < C \le 1$ and $K \, q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) \to C$
for a sequence of nontrivial upper sets, then the Kahn–Kalai bounds do not provide asymptotically
perfect information and $q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) \to C / K \le 1 / K$. -/
theorem not_providesPerfectInfo_of_tendsto_kahnKalaiBound_pos_of_one_lt.{u} {K C : ℝ}
    (hK : 1 < K) {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) (hC0 : 0 < C) (hC1 : C ≤ 1)
    (hLim : Filter.Tendsto (fun n ↦ kahnKalaiBound K (ℱ n)) Filter.atTop (nhds C)) :
    ¬ ProvidesPerfectInfo K ℱ ∧
      Filter.Tendsto
        (fun n ↦ expectationThreshold (ℱ n) * Real.logb 2 (ellParam (ℱ n) : ℝ))
        Filter.atTop (nhds (C / K)) ∧
      C / K ≤ 1 / K := by
  have hKPos : 0 < K := zero_lt_one.trans hK
  refine ⟨fun hPerf ↦ ?_, ?_, div_le_div_of_nonneg_right hC1 hKPos.le⟩
  · have hZero := tendsto_kahnKalaiBound_zero_of_providesPerfectInfo_of_one_lt hK hℱ hPerf
    exact hC0.ne' (tendsto_nhds_unique hLim hZero)
  · refine (hLim.div_const K).congr fun n ↦ ?_
    rw [kahnKalaiBound_def, mul_assoc, mul_div_cancel_left₀ _ hKPos.ne']

/-- For any universal Park–Pham constant $K$, if $0 < C \le 1$ and
$K \, q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) \to C$ for a sequence of nontrivial upper
sets, then the Kahn–Kalai bounds do not provide asymptotically perfect information and
$q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) \to C / K \le 1 / K$. -/
theorem not_providesPerfectInfo_of_tendsto_kahnKalaiBound_pos.{u} {K C : ℝ}
    (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hC0 : 0 < C) (hC1 : C ≤ 1)
    (hLim : Filter.Tendsto (fun n ↦ kahnKalaiBound K (ℱ n)) Filter.atTop (nhds C)) :
    ¬ ProvidesPerfectInfo K ℱ ∧
      Filter.Tendsto
        (fun n ↦ expectationThreshold (ℱ n) * Real.logb 2 (ellParam (ℱ n) : ℝ))
        Filter.atTop (nhds (C / K)) ∧
      C / K ≤ 1 / K :=
  not_providesPerfectInfo_of_tendsto_kahnKalaiBound_pos_of_one_lt
    (one_lt_of_isParkPhamConstant hK) hℱ hC0 hC1 hLim

/-- For $1 < K$, if $0 < C < 1$ and $K \, q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) \to C$ for
a sequence of nontrivial upper sets, then the Kahn–Kalai bounds provide nontrivial but not perfect
information and $q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) \to C / K < 1 / K$. -/
theorem providesNontrivialInfo_and_not_providesPerfectInfo_of_tendsto_of_one_lt.{u} {K C : ℝ}
    (hK : 1 < K) {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) (hC0 : 0 < C) (hC1 : C < 1)
    (hLim : Filter.Tendsto (fun n ↦ kahnKalaiBound K (ℱ n)) Filter.atTop (nhds C)) :
    ProvidesNontrivialInfo K ℱ ∧ ¬ ProvidesPerfectInfo K ℱ ∧
      Filter.Tendsto
        (fun n ↦ expectationThreshold (ℱ n) * Real.logb 2 (ellParam (ℱ n) : ℝ))
        Filter.atTop (nhds (C / K)) ∧
      C / K < 1 / K := by
  obtain ⟨hNotPerf, hMulLim, _⟩ :=
    not_providesPerfectInfo_of_tendsto_kahnKalaiBound_pos_of_one_lt hK hℱ hC0 hC1.le hLim
  refine ⟨providesNontrivialInfo_iff_eventually.mpr ((tendsto_order.mp hLim).2 1 hC1),
    hNotPerf, hMulLim, div_lt_div_of_pos_right hC1 (zero_lt_one.trans hK)⟩

/-- For any universal Park–Pham constant $K$, if $0 < C < 1$ and
$K \, q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) \to C$ for a sequence of nontrivial upper
sets, then the Kahn–Kalai bounds provide nontrivial—but not asymptotically perfect—information and
$q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) \to C / K < 1 / K$. -/
theorem providesNontrivialInfo_and_not_providesPerfectInfo_of_tendsto_kahnKalaiBound.{u} {K C : ℝ}
    (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hC0 : 0 < C) (hC1 : C < 1)
    (hLim : Filter.Tendsto (fun n ↦ kahnKalaiBound K (ℱ n)) Filter.atTop (nhds C)) :
    ProvidesNontrivialInfo K ℱ ∧ ¬ ProvidesPerfectInfo K ℱ ∧
      Filter.Tendsto
        (fun n ↦ expectationThreshold (ℱ n) * Real.logb 2 (ellParam (ℱ n) : ℝ))
        Filter.atTop (nhds (C / K)) ∧
      C / K < 1 / K :=
  providesNontrivialInfo_and_not_providesPerfectInfo_of_tendsto_of_one_lt
    (one_lt_of_isParkPhamConstant hK) hℱ hC0 hC1 hLim

/-! ### Disjoint Uniform Row Families and the $C = 1$ Boundary Counterexample -/

/-- The disjoint $d$-row $s$-uniform upper set on $\mathrm{Fin}\ d \times \mathrm{Fin}\ s$:
subsets containing at least one complete row $\{i\} \times \mathrm{Fin}\ s$. -/
def disjointRowFamily (d s : ℕ) : Set (Finset (Fin d × Fin s)) :=
  {A | ∃ i : Fin d, ∀ j : Fin s, (i, j) ∈ A}

/-- Definitional unfolding of `BooleanFunction.disjointRowFamily`. -/
lemma disjointRowFamily_def (d s : ℕ) :
    disjointRowFamily d s = {A | ∃ i : Fin d, ∀ j : Fin s, (i, j) ∈ A} := rfl

/-- Membership characterization for `BooleanFunction.disjointRowFamily`. -/
@[simp, grind =] lemma mem_disjointRowFamily_iff {d s : ℕ} {A : Finset (Fin d × Fin s)} :
    A ∈ disjointRowFamily d s ↔ ∃ i : Fin d, ∀ j : Fin s, (i, j) ∈ A := Iff.rfl

private def rowFinset {d s : ℕ} (i : Fin d) : Finset (Fin d × Fin s) :=
  Finset.univ.image fun j : Fin s ↦ (i, j)

private lemma mem_rowFinset_iff {d s : ℕ} {i : Fin d} {x : Fin d × Fin s} :
    x ∈ rowFinset i ↔ x.1 = i := by
  simp only [rowFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hEq⟩ ↦ (Prod.mk.inj hEq).1.symm, fun hEq ↦ ⟨x.2, Prod.ext hEq.symm rfl⟩⟩

private lemma card_rowFinset {d s : ℕ} (i : Fin d) : (rowFinset (s := s) i).card = s := by
  rw [rowFinset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Finset.card_univ, Fintype.card_fin]

private lemma rowFinset_subset_iff {d s : ℕ} {i : Fin d} {A : Finset (Fin d × Fin s)} :
    rowFinset i ⊆ A ↔ ∀ j : Fin s, (i, j) ∈ A := by
  refine ⟨fun h j ↦ h (mem_rowFinset_iff.mpr rfl), ?_⟩
  rintro hi ⟨a, b⟩ hx
  rcases mem_rowFinset_iff.mp hx with rfl
  exact hi b

private lemma rowFinset_mem_disjointRowFamily {d s : ℕ} (i : Fin d) :
    rowFinset (s := s) i ∈ disjointRowFamily d s :=
  ⟨i, fun _ ↦ mem_rowFinset_iff.mpr rfl⟩

/-- For $1 \le d$ and $1 \le s$, `BooleanFunction.disjointRowFamily d s` is a nontrivial upper
set. -/
theorem isNontrivialUpperSet_disjointRowFamily {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) :
    IsNontrivialUpperSet (disjointRowFamily d s) := by
  refine (isNontrivialUpperSet_iff _).mpr ⟨fun _ _ hSub ⟨i, hi⟩ ↦ ⟨i, fun j ↦ hSub (hi j)⟩,
    fun ⟨i, hi⟩ ↦ Finset.notMem_empty _ (hi ⟨0, hs⟩),
    ⟨⟨0, hd⟩, fun _ ↦ Finset.mem_univ _⟩⟩

/-- Exact integral expectation threshold of `BooleanFunction.disjointRowFamily`:
for $1 \le d$ and $1 \le s$, $q(\mathcal{F}_{d, s}) = (2 d)^{-1/s}$. -/
theorem expectationThreshold_disjointRowFamily {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) :
    expectationThreshold (disjointRowFamily d s) = (2 * (d : ℝ)) ^ (-(1 / (s : ℝ))) := by
  set p₀ : ℝ := (2 * (d : ℝ)) ^ (-(1 / (s : ℝ)))
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsPos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have h2dGe1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by
    have hdGe1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hp₀Icc : p₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg (by positivity) _,
      Real.rpow_le_one_of_one_le_of_nonpos h2dGe1 (neg_nonpos.mpr (by positivity))⟩
  have hp₀Pow : p₀ ^ s = 1 / (2 * (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), neg_mul,
      one_div_mul_cancel hsPos.ne', Real.rpow_neg_one, one_div]
  refine le_antisymm ?_ ?_
  · have hMax := (isGreatest_expectationThreshold (isNontrivialUpperSet_disjointRowFamily hd hs)).1
    obtain ⟨𝒢, hCov, hSum⟩ := isPSmall_iff _ _ |>.mp hMax.2
    set q := expectationThreshold (disjointRowFamily d s)
    have hEmptyNot : (∅ : Finset (Fin d × Fin s)) ∉ 𝒢 := fun hE ↦ by
      have hOne : (1 : ℝ) ≤ ∑ S ∈ 𝒢, q ^ S.card := by
        simpa using Finset.single_le_sum (f := fun S : Finset (Fin d × Fin s) ↦ q ^ S.card)
          (fun S _ ↦ pow_nonneg hMax.1.1 S.card) hE
      linarith
    have hRowEx : ∀ i : Fin d, ∃ T ∈ 𝒢, T ⊆ rowFinset i := fun i ↦
      mem_upperClosureFamily_iff.mp (hCov (rowFinset_mem_disjointRowFamily i))
    choose T hT𝒢 hTSub using hRowEx
    have hTInj : Function.Injective T := fun i₁ i₂ hEq ↦ by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr fun hE ↦ hEmptyNot (hE ▸ hT𝒢 i₁)
      have hx₁ : x.1 = i₁ := mem_rowFinset_iff.mp (hTSub i₁ hx)
      have hx₂ : x.1 = i₂ := mem_rowFinset_iff.mp (hTSub i₂ (hEq ▸ hx))
      exact hx₁.symm.trans hx₂
    have hSumGe : (d : ℝ) * q ^ s ≤ 1 / 2 := calc
      (d : ℝ) * q ^ s = ∑ _i : Fin d, q ^ s := by simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin d, q ^ (T i).card := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_of_le_one hMax.1.1 hMax.1.2
            ((Finset.card_le_card (hTSub i)).trans_eq (card_rowFinset i))
      _ = ∑ S ∈ Finset.univ.image T, q ^ S.card :=
          (Finset.sum_image (f := fun S : Finset (Fin d × Fin s) ↦ q ^ S.card)
            fun _ _ _ _ h ↦ hTInj h).symm
      _ ≤ ∑ S ∈ 𝒢, q ^ S.card := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr fun i _ ↦ hT𝒢 i) fun S _ _ ↦ pow_nonneg hMax.1.1 S.card
      _ ≤ 1 / 2 := hSum
    have hPowLe : q ^ s ≤ (2 * (d : ℝ))⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      linarith
    have hRpow := Real.rpow_le_rpow (pow_nonneg hMax.1.1 s) hPowLe (by positivity :
      (0 : ℝ) ≤ 1 / (s : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMax.1.1, mul_one_div_cancel hsPos.ne',
      Real.rpow_one, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at hRpow
    exact hRpow
  · refine le_expectationThreshold_of_isPSmall hp₀Icc
      ⟨Finset.univ.image (rowFinset (d := d) (s := s)), fun A hA ↦ ?_, ?_⟩
    · obtain ⟨i, hi⟩ := mem_disjointRowFamily_iff.mp hA
      exact mem_upperClosureFamily_iff.mpr ⟨rowFinset i,
        Finset.mem_image_of_mem _ (Finset.mem_univ i), rowFinset_subset_iff.mpr hi⟩
    · have hRowInj : Function.Injective (rowFinset (d := d) (s := s)) := fun i₁ i₂ hEq ↦ by
        have hMem : (i₁, (⟨0, hs⟩ : Fin s)) ∈ rowFinset i₂ :=
          hEq ▸ mem_rowFinset_iff.mpr rfl
        exact mem_rowFinset_iff.mp hMem
      rw [Finset.sum_image (f := fun S : Finset (Fin d × Fin s) ↦ p₀ ^ S.card)
        fun _ _ _ _ h ↦ hRowInj h]
      simp only [card_rowFinset, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [hp₀Pow]
      field_simp
      norm_num

/-- Exact minimal-element width of `BooleanFunction.disjointRowFamily`:
for $1 \le d$ and $2 \le s$, $\ell(\mathcal{F}_{d, s}) = s$. -/
theorem ellParam_disjointRowFamily {d s : ℕ} (hd : 1 ≤ d) (hs : 2 ≤ s) :
    ellParam (disjointRowFamily d s) = s := by
  have hMaxMin : maxMinimalCard (disjointRowFamily d s) = s := by
    rw [maxMinimalCard_def]
    refine le_antisymm (Finset.sup_le fun A hA ↦ ?_) ?_
    · obtain ⟨hMem, hMin⟩ := mem_minimalElements_iff.mp hA
      obtain ⟨i, hi⟩ := mem_disjointRowFamily_iff.mp hMem
      have hEq : rowFinset i = A :=
        hMin (rowFinset i) (rowFinset_mem_disjointRowFamily i) (rowFinset_subset_iff.mpr hi)
      rw [← hEq, card_rowFinset]
    · let i₀ : Fin d := ⟨0, hd⟩
      have hMin : rowFinset (s := s) i₀ ∈ minimalElements (disjointRowFamily d s) := by
        rw [mem_minimalElements_iff]
        refine ⟨rowFinset_mem_disjointRowFamily i₀,
          fun T hT hSub ↦ Finset.Subset.antisymm hSub ?_⟩
        obtain ⟨i, hi⟩ := mem_disjointRowFamily_iff.mp hT
        have hiEq : i = i₀ :=
          mem_rowFinset_iff.mp (hSub (hi ⟨0, by omega⟩))
        exact rowFinset_subset_iff.mpr (hiEq ▸ hi)
      exact (card_rowFinset i₀).symm.trans_le (Finset.le_sup (f := Finset.card) hMin)
  rw [ellParam_def, hMaxMin]
  exact max_eq_left hs

private lemma tendsto_one_div_nat_add_const (M : ℕ) (hM : 1 ≤ M) :
    Filter.Tendsto (fun n : ℕ ↦ 1 / ((n + M : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ Filter.Eventually.of_forall fun _ ↦
    ha.trans_le (by positivity), fun b hb ↦ Filter.eventually_atTop.mpr ?_⟩
  refine ⟨Nat.ceil (1 / b), fun n hn ↦ ?_⟩
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hnPos : (0 : ℝ) < ((n + M : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hnPos]
  have hCeil : 1 / b ≤ (n : ℝ) := (Nat.le_ceil (1 / b)).trans (by exact_mod_cast hn)
  have hMul : 1 ≤ (n : ℝ) * b := (div_le_iff₀ hb).mp hCeil
  push_cast
  nlinarith

/-- Boundary counterexample at $C = 1$: for every $K > 0$, there exists a sequence of nontrivial
upper sets $\mathcal{F}_n \subseteq \mathcal{P}(X_n)$ with $\ell(\mathcal{F}_n) \to \infty$ such
that $\lim_{n \to \infty} K \, q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) = 1$, yet the
Kahn–Kalai bounds do not provide nontrivial information ($K \, q(\mathcal{F}_n) \, \log_2
\ell(\mathcal{F}_n) \ge 1$ for every $n$). -/
theorem exists_tendsto_kahnKalaiBound_one_not_providesNontrivialInfo {K : ℝ} (hK : 0 < K) :
    ∃ (X : ℕ → Type) (_ : ∀ n, Fintype (X n)) (ℱ : ∀ n, Set (Finset (X n))),
      (∀ n, IsNontrivialUpperSet (ℱ n)) ∧
        Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n ↦ kahnKalaiBound K (ℱ n)) Filter.atTop (nhds 1) ∧
        ¬ ProvidesNontrivialInfo K ℱ := by
  let e : ℕ := max 1 (Nat.ceil (2 / K))
  let M : ℕ := 2 ^ e
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hKLogM : 2 ≤ K * Real.logb 2 (M : ℝ) := by
    have hLogM : Real.logb 2 (M : ℝ) = (e : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    rw [hLogM]
    have hCeil : 2 / K ≤ (e : ℝ) :=
      (Nat.le_ceil (2 / K)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 / K)))
    have hMul := (div_le_iff₀ hK).mp hCeil
    linarith
  let s : ℕ → ℕ := fun n ↦ n + M
  let L : ℕ → ℝ := fun n ↦ K * Real.logb 2 (s n : ℝ)
  let d : ℕ → ℕ := fun n ↦ Nat.floor ((1 / 2 : ℝ) * (L n) ^ (s n))
  have hs2 : ∀ n, 2 ≤ s n := fun n ↦ by dsimp only [s]; omega
  have hs1 : ∀ n, 1 ≤ s n := fun n ↦ (by norm_num : 1 ≤ 2).trans (hs2 n)
  have hL2 : ∀ n, 2 ≤ L n := fun n ↦ by
    have hMLe : (M : ℝ) ≤ (s n : ℝ) := by dsimp only [s]; exact_mod_cast Nat.le_add_left M n
    have hMPos : (0 : ℝ) < (M : ℝ) := by positivity
    have hLogLe : Real.logb 2 (M : ℝ) ≤ Real.logb 2 (s n : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two hMPos hMLe
    exact hKLogM.trans (mul_le_mul_of_nonneg_left hLogLe hK.le)
  have hLPow4 : ∀ n, 4 ≤ (L n) ^ (s n) := fun n ↦ by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (s n) := pow_le_pow_right₀ one_le_two (hs2 n)
      _ ≤ (L n) ^ (s n) := pow_le_pow_left₀ zero_le_two (hL2 n) (s n)
  have hd1 : ∀ n, 1 ≤ d n := fun n ↦ by
    have h4 := hLPow4 n
    have hGe1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * (L n) ^ (s n) := by linarith
    exact (Nat.one_le_floor_iff _).mpr hGe1
  let X : ℕ → Type := fun n ↦ Fin (d n) × Fin (s n)
  let ℱ : ∀ n, Set (Finset (X n)) := fun n ↦ disjointRowFamily (d n) (s n)
  have hBounds : ∀ n, 1 ≤ kahnKalaiBound K (ℱ n) ∧
      kahnKalaiBound K (ℱ n) ≤ (2 : ℝ) ^ (1 / (s n : ℝ)) := fun n ↦ by
    have hLPos : 0 < L n := by linarith [hL2 n]
    have hsPos : (0 : ℝ) < (s n : ℝ) := by exact_mod_cast (hs1 n)
    have h2dPos : (0 : ℝ) < 2 * (d n : ℝ) := by
      have : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast hd1 n
      positivity
    have h2dUpper : 2 * (d n : ℝ) ≤ (L n) ^ (s n) := by
      have hFl : (d n : ℝ) ≤ (1 / 2 : ℝ) * (L n) ^ (s n) :=
        Nat.floor_le (by linarith [hLPow4 n])
      linarith
    have h2dLower : (1 / 2 : ℝ) * (L n) ^ (s n) ≤ 2 * (d n : ℝ) := by
      have hLt : (1 / 2 : ℝ) * (L n) ^ (s n) < (d n : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      linarith [hLPow4 n]
    have hLPowRoot : ((L n) ^ (s n)) ^ (1 / (s n : ℝ)) = L n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLPos.le,
        mul_one_div_cancel hsPos.ne', Real.rpow_one]
    have hRootUpper : (2 * (d n : ℝ)) ^ (1 / (s n : ℝ)) ≤ L n :=
      (Real.rpow_le_rpow h2dPos.le h2dUpper (by positivity)).trans_eq hLPowRoot
    have hRootLower : L n / (2 : ℝ) ^ (1 / (s n : ℝ)) ≤ (2 * (d n : ℝ)) ^ (1 / (s n : ℝ)) := by
      have hMulRpow : ((1 / 2 : ℝ) * (L n) ^ (s n)) ^ (1 / (s n : ℝ)) =
          L n / (2 : ℝ) ^ (1 / (s n : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (pow_nonneg hLPos.le _), hLPowRoot, one_div (2 : ℝ),
          Real.inv_rpow zero_le_two]
        ring
      exact hMulRpow ▸ Real.rpow_le_rpow (by positivity) h2dLower (by positivity)
    have hKKEq : kahnKalaiBound K (ℱ n) = L n / (2 * (d n : ℝ)) ^ (1 / (s n : ℝ)) := by
      dsimp only [ℱ, L]
      rw [kahnKalaiBound_def, expectationThreshold_disjointRowFamily (hd1 n) (hs1 n),
        ellParam_disjointRowFamily (hd1 n) (hs2 n), Real.rpow_neg h2dPos.le]
      ring
    have hRootPos : 0 < (2 * (d n : ℝ)) ^ (1 / (s n : ℝ)) := Real.rpow_pos_of_pos h2dPos _
    rw [hKKEq]
    refine ⟨(one_le_div hRootPos).mpr hRootUpper, (div_le_iff₀ hRootPos).mpr ?_⟩
    have h2PowPos : 0 < (2 : ℝ) ^ (1 / (s n : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    exact (div_le_iff₀' h2PowPos).mp hRootLower
  refine ⟨X, inferInstance, ℱ,
    fun n ↦ isNontrivialUpperSet_disjointRowFamily (hd1 n) (hs1 n), ?_, ?_, ?_⟩
  · refine Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨B, fun n hn ↦ ?_⟩
    rw [ellParam_disjointRowFamily (hd1 n) (hs2 n)]
    dsimp only [s]; omega
  · have hUpperTendsto : Filter.Tendsto (fun n ↦ (2 : ℝ) ^ (1 / (s n : ℝ)))
        Filter.atTop (nhds 1) := by
      have hArgZero : Filter.Tendsto (fun n ↦ Real.log 2 * (1 / (s n : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_one_div_nat_add_const M ((by norm_num : 1 ≤ 2).trans hM2)).const_mul
            (Real.log 2)
      have hExp : Filter.Tendsto (fun n ↦ Real.exp (Real.log 2 * (1 / (s n : ℝ))))
          Filter.atTop (nhds 1) := by
        simpa only [Real.exp_zero, Function.comp_def] using
          (Real.continuous_exp.tendsto 0).comp hArgZero
      exact hExp.congr fun n ↦ (Real.rpow_def_of_pos zero_lt_two _).symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpperTendsto
      (fun n ↦ (hBounds n).1) (fun n ↦ (hBounds n).2)
  · rw [providesNontrivialInfo_def]
    rintro ⟨N, hN⟩
    linarith [hN N le_rfl, (hBounds N).1]

/-- Specialization of `BooleanFunction.exists_tendsto_kahnKalaiBound_one_not_providesNontrivialInfo`
to any universal Park–Pham constant $K$ in `Type`: $K \, q(\mathcal{F}_n) \, \log_2
\ell(\mathcal{F}_n) \to 1$ with $\ell(\mathcal{F}_n) \to \infty$ does not imply
`ProvidesNontrivialInfo K ℱ`. -/
theorem exists_tendsto_kahnKalaiBound_one_not_info_of_isParkPhamConstant {K : ℝ}
    (hK : IsParkPhamConstant.{0} K) :
    ∃ (X : ℕ → Type) (_ : ∀ n, Fintype (X n)) (ℱ : ∀ n, Set (Finset (X n))),
      (∀ n, IsNontrivialUpperSet (ℱ n)) ∧
        Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n ↦ kahnKalaiBound K (ℱ n)) Filter.atTop (nhds 1) ∧
        ¬ ProvidesNontrivialInfo K ℱ :=
  exists_tendsto_kahnKalaiBound_one_not_providesNontrivialInfo (pos_of_isParkPhamConstant hK)

/-- Realizability of every positive limit $C > 0$ of the Kahn–Kalai bound on sequences with
$\ell(\mathcal{F}_n) \to \infty$ (showing in particular that the $0 < C < 1$ regime of
`BooleanFunction.providesNontrivialInfo_and_not_providesPerfectInfo_of_tendsto_kahnKalaiBound` is
inhabited for every $K > 0$). -/
theorem exists_tendsto_kahnKalaiBound_of_pos {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    ∃ (X : ℕ → Type) (_ : ∀ n, Fintype (X n)) (ℱ : ∀ n, Set (Finset (X n))),
      (∀ n, IsNontrivialUpperSet (ℱ n)) ∧
        Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n ↦ kahnKalaiBound K (ℱ n)) Filter.atTop (nhds C) := by
  obtain ⟨X, inst, ℱ, hUp, hEll, hLimOne, _⟩ :=
    exists_tendsto_kahnKalaiBound_one_not_providesNontrivialInfo (div_pos hK hC)
  refine ⟨X, inst, ℱ, hUp, hEll, ?_⟩
  have hMul := hLimOne.const_mul C
  rw [mul_one] at hMul
  refine hMul.congr fun n ↦ ?_
  rw [kahnKalaiBound_def, kahnKalaiBound_def]
  have hCNe : C ≠ 0 := hC.ne'
  field_simp

end LimitRegimes

/-! ### Principal Upper Sets and Minimal-Element Intersections -/

section PrincipalAndMinimalInter

/-- A set family $\mathcal{F} \subseteq \mathcal{P}(X)$ is a principal upper set if
$\mathcal{F} = \mathcal{U}_S$ for some generator $S \subseteq X$. -/
def IsPrincipalUpperSet {X : Type*} (ℱ : Set (Finset X)) : Prop :=
  ∃ S : Finset X, ℱ = principalUpper S

/-- Definitional characterization of `BooleanFunction.IsPrincipalUpperSet`. -/
lemma isPrincipalUpperSet_def {X : Type*} (ℱ : Set (Finset X)) :
    IsPrincipalUpperSet ℱ ↔ ∃ S : Finset X, ℱ = principalUpper S := Iff.rfl

/-- Simp characterization of `BooleanFunction.IsPrincipalUpperSet`. -/
@[simp, grind =] lemma isPrincipalUpperSet_iff {X : Type*} {ℱ : Set (Finset X)} :
    IsPrincipalUpperSet ℱ ↔ ∃ S : Finset X, ℱ = principalUpper S := Iff.rfl

/-- An upper set on a finite ground type is principal if and only if it has a unique minimal
element. -/
theorem isPrincipalUpperSet_iff_card_minimalElements_eq_one {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} (hUp : IsUpperSet ℱ) :
    IsPrincipalUpperSet ℱ ↔ (minimalElements ℱ).card = 1 := by
  refine ⟨fun ⟨S, hEq⟩ ↦ ?_, fun hCard ↦ ?_⟩
  · rw [hEq, minimalElements_principalUpper, Finset.card_singleton]
  · obtain ⟨S, hMinEq⟩ := Finset.card_eq_one.mp hCard
    refine ⟨S, ?_⟩
    rw [← upperClosureFamily_minimalElements hUp, hMinEq]
    ext A
    simp [mem_upperClosureFamily_iff, mem_principalUpper_iff]

/-- The intersection $\bigcap_{S \in \mathcal{F}_0} S$ of all minimal elements of
$\mathcal{F} \subseteq \mathcal{P}(X)$ inside the ambient ground set $X$. -/
def minimalInter {X : Type*} [Fintype X] (ℱ : Set (Finset X)) : Finset X :=
  by classical exact Finset.univ.filter fun x ↦ ∀ S ∈ minimalElements ℱ, x ∈ S

/-- Definitional unfolding of `BooleanFunction.minimalInter` under `[DecidableEq X]`. -/
lemma minimalInter_def {X : Type*} [Fintype X] [DecidableEq X] (ℱ : Set (Finset X)) :
    minimalInter ℱ = Finset.univ.filter fun x ↦ ∀ S ∈ minimalElements ℱ, x ∈ S := by
  simp only [minimalInter]
  convert rfl

/-- Membership characterization for `BooleanFunction.minimalInter`. -/
@[simp, grind =] lemma mem_minimalInter_iff {X : Type*} [Fintype X] {ℱ : Set (Finset X)}
    {x : X} :
    x ∈ minimalInter ℱ ↔ ∀ S ∈ minimalElements ℱ, x ∈ S := by
  classical
  rw [minimalInter_def]
  simp

/-- Coercing `BooleanFunction.minimalInter` to `Set X` yields the set-theoretic intersection
$\bigcap_{S \in \mathcal{F}_0} S$ inside $X$. -/
lemma coe_minimalInter_eq_biInter {X : Type*} [Fintype X] (ℱ : Set (Finset X)) :
    ((minimalInter ℱ : Finset X) : Set X) = ⋂ S ∈ minimalElements ℱ, (S : Set X) := by
  ext x
  simp

private lemma subset_principalUpper_minimalInter {X : Type*} [Fintype X] {ℱ : Set (Finset X)}
    (hUp : IsUpperSet ℱ) : ℱ ⊆ principalUpper (minimalInter ℱ) := fun A hA ↦ by
  obtain ⟨S, hSMin, hSA⟩ :=
    mem_upperClosureFamily_iff.mp ((mem_upperClosureFamily_minimalElements_iff hUp).mpr hA)
  exact mem_principalUpper_iff.mpr fun x hx ↦ hSA (mem_minimalInter_iff.mp hx S hSMin)

private lemma one_le_kahnKalaiBound_of_minimalInter_nonempty {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) (hNe : (minimalInter ℱ).Nonempty)
    {K : ℝ} (hK : 2 ≤ K) :
    1 ≤ kahnKalaiBound K ℱ := by
  have hCardGe1 : (1 : ℝ) ≤ ((minimalInter ℱ).card : ℝ) := by exact_mod_cast hNe.card_pos
  have hExpLe1 : 1 / ((minimalInter ℱ).card : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr hCardGe1
  have hHalfLe : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / ((minimalInter ℱ).card : ℝ)) := by
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ (1 / ((minimalInter ℱ).card : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hExpLe1
  have hqGeHalf : (1 / 2 : ℝ) ≤ expectationThreshold ℱ :=
    hHalfLe.trans ((expectationThreshold_principalUpper hNe).symm.trans_le
      (expectationThreshold_anti (subset_principalUpper_minimalInter hℱ.isUpperSet)))
  have hKq : K * (1 / 2 : ℝ) ≤ kahnKalaiBound K ℱ :=
    (mul_le_mul_of_nonneg_left hqGeHalf (by linarith)).trans
      (le_kahnKalaiBound_of_nonneg (by linarith) hℱ)
  linarith

/-- If $\mathcal{F}_n$ is a sequence of nontrivial principal upper sets and $K \ge 2$, then the
Kahn–Kalai bounds do not provide nontrivial information. -/
theorem not_providesNontrivialInfo_of_isPrincipalUpperSet.{u}
    {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) (hPrin : ∀ n, IsPrincipalUpperSet (ℱ n))
    {K : ℝ} (hK : 2 ≤ K) :
    ¬ ProvidesNontrivialInfo K ℱ := by
  rw [providesNontrivialInfo_def]
  rintro ⟨N, hN⟩
  obtain ⟨S, hSEq⟩ := hPrin N
  have hSNe : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hE ↦
    (hℱ N).empty_notMem (hSEq ▸ mem_principalUpper_iff.mpr (hE ▸ subset_rfl))
  have hInterEq : minimalInter (ℱ N) = S := by
    ext x
    simp [hSEq, minimalElements_principalUpper]
  have hOneLe := one_le_kahnKalaiBound_of_minimalInter_nonempty (hℱ N) (hInterEq ▸ hSNe) hK
  linarith [hN N le_rfl]

/-- If $\mathcal{F}_n$ is a sequence of nontrivial upper sets whose minimal elements do not
eventually have empty intersection (there is no $N$ such that $\bigcap_{S \in (\mathcal{F}_n)_0} S
= \emptyset$ for all $n > N$), then the Kahn–Kalai bounds do not provide nontrivial information
whenever $K \ge 2$. -/
theorem not_providesNontrivialInfo_of_not_eventually_minimalInter_empty.{u}
    {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hInter : ¬ ∃ N : ℕ, ∀ n > N, minimalInter (ℱ n) = ∅)
    {K : ℝ} (hK : 2 ≤ K) :
    ¬ ProvidesNontrivialInfo K ℱ := by
  intro hInfo
  obtain ⟨N, hN⟩ := providesNontrivialInfo_def K ℱ |>.mp hInfo
  refine hInter ⟨N, fun n hn ↦ ?_⟩
  by_contra hNeEmpty
  have hOneLe := one_le_kahnKalaiBound_of_minimalInter_nonempty (hℱ n)
    (Finset.nonempty_iff_ne_empty.mpr hNeEmpty) hK
  linarith [hN n hn.le]

/-- Contrapositive necessary condition for nontrivial information: if $K \ge 2$ and the Kahn–Kalai
bounds provide nontrivial information for a sequence of nontrivial upper sets $\mathcal{F}_n$, then
the minimal-element intersection `BooleanFunction.minimalInter (ℱ n)` is empty for all sufficiently
large $n$. -/
theorem eventually_minimalInter_eq_empty_of_providesNontrivialInfo.{u}
    {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) {K : ℝ}
    (hInfo : ProvidesNontrivialInfo K ℱ) (hK : 2 ≤ K) :
    (∃ N : ℕ, ∀ n > N, minimalInter (ℱ n) = ∅) ∧
      (∀ᶠ n in Filter.atTop, minimalInter (ℱ n) = ∅) := by
  have hEx : ∃ N : ℕ, ∀ n > N, minimalInter (ℱ n) = ∅ := by
    by_contra hNot
    exact not_providesNontrivialInfo_of_not_eventually_minimalInter_empty hℱ hNot hK hInfo
  obtain ⟨N, hN⟩ := hEx
  exact ⟨⟨N, hN⟩, Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hN n (by omega)⟩⟩

/-- Strictness witness on `Fin 3`: the upper set generated by $\{\{0, 1\}, \{0, 2\}\}$ is a
nontrivial non-principal upper set whose minimal elements have nonempty intersection $\{0\}$. -/
theorem exists_not_isPrincipalUpperSet_minimalInter_nonempty :
    ∃ ℱ : Set (Finset (Fin 3)),
      IsNontrivialUpperSet ℱ ∧ ¬ IsPrincipalUpperSet ℱ ∧ (minimalInter ℱ).Nonempty := by
  let S₁ : Finset (Fin 3) := {0, 1}
  let S₂ : Finset (Fin 3) := {0, 2}
  let 𝒢 : Finset (Finset (Fin 3)) := {S₁, S₂}
  let ℱ : Set (Finset (Fin 3)) := upperClosureFamily 𝒢
  have hUp : IsNontrivialUpperSet ℱ :=
    isNontrivialUpperSet_upperClosureFamily ⟨S₁, by simp [𝒢]⟩ (by decide)
  have hNotPrin : ¬ IsPrincipalUpperSet ℱ := by
    rintro ⟨S, hEq⟩
    have hSub₁ : S ⊆ S₁ :=
      mem_principalUpper_iff.mp (hEq ▸ mem_upperClosureFamily_iff.mpr ⟨S₁, by simp [𝒢], subset_rfl⟩)
    have hSub₂ : S ⊆ S₂ :=
      mem_principalUpper_iff.mp (hEq ▸ mem_upperClosureFamily_iff.mpr ⟨S₂, by simp [𝒢], subset_rfl⟩)
    have hSubZero : S ⊆ {(0 : Fin 3)} :=
      (Finset.subset_inter hSub₁ hSub₂).trans (by decide : S₁ ∩ S₂ ⊆ {0})
    obtain ⟨T, hT𝒢, hTZero⟩ :=
      mem_upperClosureFamily_iff.mp (hEq.symm ▸ mem_principalUpper_iff.mpr hSubZero)
    rcases Finset.mem_insert.mp hT𝒢 with rfl | hEqT
    · exact absurd hTZero (by decide)
    · exact absurd ((Finset.mem_singleton.mp hEqT) ▸ hTZero) (by decide)
  have hZeroMem : (0 : Fin 3) ∈ minimalInter ℱ := by
    rw [mem_minimalInter_iff]
    intro S hS
    obtain ⟨T, hT𝒢, hTS⟩ :=
      mem_upperClosureFamily_iff.mp (mem_minimalElements_iff.mp hS).1
    rcases Finset.mem_insert.mp hT𝒢 with rfl | hEq
    · exact hTS (by decide : (0 : Fin 3) ∈ S₁)
    · exact hTS ((Finset.mem_singleton.mp hEq) ▸ (by decide : (0 : Fin 3) ∈ S₂))
  exact ⟨ℱ, hUp, hNotPrin, ⟨0, hZeroMem⟩⟩

end PrincipalAndMinimalInter

end BooleanFunction
