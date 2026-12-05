module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, "Existence and
   approximation of fixed points of enriched contractions in quasi-Banach spaces",
   arXiv:2404.05754 (v1), https://arxiv.org/abs/2404.05754. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.Maia
public import Papers.arxiv_2404_05754.EnrichedContractions

/-!
# Asymptotic (Iterate) Enriched Contractions and Maia-Type Fixed-Point Theorems

Formalization of Section 4 (`Local and asymptotic versions of enriched contraction mapping
principle`) of Vasile Berinde, *"Existence and approximation of fixed points of enriched
contractions in quasi-Banach spaces"*, `arXiv:2404.05754v1`.

## Main declarations

* `Papers.arxiv_2404_05754.existsUnique_isFixedPt_of_contractingWith_iterate`,
  `Papers.arxiv_2404_05754.fixedPoints_eq_singleton_of_contractingWith_iterate`: asymptotic
  contraction principle in complete metric spaces (`\label{th2}`, `main.tex:447-449`; Rus 2001,
  Theorem 1.3.2).
* `Papers.arxiv_2404_05754.iterate_enriched_contraction_principle`: asymptotic enriched
  contraction principle in quasi-Banach spaces when an iterate `U^[N]` (`0 < N`) is a
  `(b, θ)`-enriched contraction (`\label{th3}`, `main.tex:453-474`).
* `Papers.arxiv_2404_05754.IsPicardOperator`,
  `Papers.arxiv_2404_05754.IsQuasiPicardOperator`,
  `Papers.arxiv_2404_05754.isQuasiPicardOperator_iff_isPicardOperator`: Picard operators in
  topological and quasi-normed spaces (`main.tex:478-485`).
* `Papers.arxiv_2404_05754.maia_two_metric_picard`: Maia's two-metric fixed-point theorem
  (`IsPicardOperator T`) derived from `IsMaiaContraction` (`\label{th4}`, `main.tex:486-498`;
  Rus 2001, Theorem 1.3.10).
* `Papers.arxiv_2404_05754.maia_quasiBanach_enriched_contraction`,
  `Papers.arxiv_2404_05754.maia_quasiBanach_enriched_contraction_norm`: Maia-type two-quasi-norm
  fixed-point theorem for `(b, θ)`-enriched contractions in quasi-Banach spaces (`\label{th5}`,
  `main.tex:502-522`, establishing that `T` has a unique fixed point and the averaged operator
  `T_λ` with `λ = 1 / (b + 1)` is a Picard operator).

## Source correspondence

* `\label{th2}` (`main.tex:447-449`): `existsUnique_isFixedPt_of_contractingWith_iterate`,
  `fixedPoints_eq_singleton_of_contractingWith_iterate`.
* `\label{th3}` (`main.tex:453-474`): `iterate_enriched_contraction_principle`.
* Picard operator definition (`main.tex:478-485`): `IsPicardOperator`, `IsQuasiPicardOperator`,
  `isQuasiPicardOperator_iff_isPicardOperator`.
* `\label{th4}` (`main.tex:486-498`): `maia_two_metric_picard`.
* `\label{th5}` (`main.tex:502-522`): `maia_quasiBanach_enriched_contraction`,
  `maia_quasiBanach_enriched_contraction_norm`.
-/

@[expose] public section

open Filter Function Set
open scoped Topology NNReal

namespace Papers.arxiv_2404_05754

/-! ### Asymptotic Contraction Principle in Complete Metric Spaces -/

section IterateMetricContraction

/-- **Theorem 4** (`\label{th2}`, `main.tex:447-449`; Rus 2001, Theorem 1.3.2): if `(X, d)` is a
nonempty complete metric space and `T^[N]` is a contraction for some `N > 0`, then `T` has a
unique fixed point `x*` in `X`. -/
theorem existsUnique_isFixedPt_of_contractingWith_iterate {X : Type*} [MetricSpace X]
    [Nonempty X] [CompleteSpace X] {T : X → X} {N : ℕ} (hN : 0 < N) {c : ℝ≥0}
    (hTN : ContractingWith c (T^[N])) :
    ∃! p : X, Function.IsFixedPt T p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let p := hTN.fixedPoint (T^[k + 1])
  have hp_N : Function.IsFixedPt (T^[k + 1]) p := hTN.fixedPoint_isFixedPt
  have hTp_N : Function.IsFixedPt (T^[k + 1]) (T p) := by
    change T^[k + 1] (T p) = T p
    rw [← Function.iterate_succ_apply T (k + 1) p, Function.iterate_succ_apply', hp_N.eq]
  have hp : Function.IsFixedPt T p := hTN.fixedPoint_unique hTp_N
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  exact hTN.fixedPoint_unique (hq.iterate (k + 1))

/-- Fixed-point set formulation `Fix(T) = {x*}` of Theorem 4. -/
theorem fixedPoints_eq_singleton_of_contractingWith_iterate {X : Type*} [MetricSpace X]
    [Nonempty X] [CompleteSpace X] {T : X → X} {N : ℕ} (hN : 0 < N) {c : ℝ≥0}
    (hTN : ContractingWith c (T^[N])) :
    ∃ p : X, Function.fixedPoints T = {p} := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_isFixedPt_of_contractingWith_iterate hN hTN
  refine ⟨p, Set.ext fun q ↦ ?_⟩
  simp only [Function.mem_fixedPoints, Set.mem_singleton_iff]
  exact ⟨fun hq ↦ huniq q hq, fun hq ↦ hq ▸ hp⟩

end IterateMetricContraction

/-! ### Asymptotic Enriched Contraction Principle in Quasi-Banach Spaces -/

section IterateEnrichedContraction

/-- **Theorem 5** (`\label{th3}`, `main.tex:453-474`): if `(X, ‖·‖)` is a quasi-Banach space and
`U^[N]` is a `(b, θ)`-enriched contraction for some `N > 0`, then:
`(i)` `Fix(U) = {p}`, and
`(ii)` there exists `λ ∈ (0, 1]` such that the Krasnoselskij iteration
`x_{n+1} = (1 - λ) • x_n + λ • U^[N] x_n` quasi-converges to `p` for every `x₀ : X`. -/
theorem iterate_enriched_contraction_principle {X : Type*} [AddCommGroup X] [Module ℝ X]
    [Norm X] {C b θ : ℝ} (hX : NormedSpace.IsQuasiNorm ℝ X C)
    (hcomp : NormedSpace.IsQuasiComplete X) {U : X → X} {N : ℕ} (hN : 0 < N)
    (hUN : IsEnrichedContractionWith b θ (U^[N])) :
    ∃ p : X, Function.fixedPoints U = {p} ∧
      ∃ lam ∈ Set.Ioc (0 : ℝ) 1,
        ∀ x₀ : X, NormedSpace.QuasiTendsto (krasnoselskijIter lam (U^[N]) x₀) p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let p := hUN.fixedPoint hX hcomp
  have hp_N : Function.IsFixedPt (U^[k + 1]) p := hUN.isFixedPt_fixedPoint hX hcomp
  have hUp_N : Function.IsFixedPt (U^[k + 1]) (U p) := by
    change U^[k + 1] (U p) = U p
    rw [← Function.iterate_succ_apply U (k + 1) p, Function.iterate_succ_apply', hp_N.eq]
  have hp : Function.IsFixedPt U p := hUN.eq_fixedPoint_of_isFixedPt hX hcomp hUp_N
  have hfix : Function.fixedPoints U = {p} := by
    ext q; simp only [Function.mem_fixedPoints, Set.mem_singleton_iff]
    exact ⟨fun hq ↦ hUN.eq_fixedPoint_of_isFixedPt hX hcomp (hq.iterate (k + 1)), fun hq ↦ hq ▸ hp⟩
  have hb1 : 0 < b + 1 := by linarith [hUN.nonneg_b]
  refine ⟨p, hfix, 1 / (b + 1),
    ⟨one_div_pos.mpr hb1, (div_le_one hb1).mpr (by linarith [hUN.nonneg_b])⟩,
    hUN.quasiTendsto_krasnoselskijIter hX hcomp⟩

end IterateEnrichedContraction

/-! ### Picard Operators and Maia's Two-Metric Theorem -/

section PicardAndMaia

/-- A self-map `T : X → X` on a topological space is a *Picard operator* (`main.tex:478-485`) if
`Fix(T) = {p}` and the Picard iterates `T^[n] x₀` converge to `p` for every `x₀ : X`. -/
def IsPicardOperator {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∃ p : X, Function.fixedPoints T = {p} ∧
    ∀ x₀ : X, Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (𝓝 p)

theorem isPicardOperator_def {X : Type*} [TopologicalSpace X] (T : X → X) :
    IsPicardOperator T =
      (∃ p : X, Function.fixedPoints T = {p} ∧
        ∀ x₀ : X, Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (𝓝 p)) := rfl

@[simp, grind =]
theorem isPicardOperator_iff {X : Type*} [TopologicalSpace X] (T : X → X) :
    IsPicardOperator T ↔
      ∃ p : X, Function.fixedPoints T = {p} ∧
        ∀ x₀ : X, Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (𝓝 p) := Iff.rfl

/-- Quasi-norm version of `IsPicardOperator`: `Fix(T) = {p}` and `T^[n] x₀` quasi-converges to
`p` for every `x₀ : X`. -/
def IsQuasiPicardOperator {X : Type*} [AddCommGroup X] [Norm X] (T : X → X) : Prop :=
  ∃ p : X, Function.fixedPoints T = {p} ∧
    ∀ x₀ : X, NormedSpace.QuasiTendsto (fun n ↦ T^[n] x₀) p

theorem isQuasiPicardOperator_def {X : Type*} [AddCommGroup X] [Norm X] (T : X → X) :
    IsQuasiPicardOperator T =
      (∃ p : X, Function.fixedPoints T = {p} ∧
        ∀ x₀ : X, NormedSpace.QuasiTendsto (fun n ↦ T^[n] x₀) p) := rfl

@[simp, grind =]
theorem isQuasiPicardOperator_iff {X : Type*} [AddCommGroup X] [Norm X] (T : X → X) :
    IsQuasiPicardOperator T ↔
      ∃ p : X, Function.fixedPoints T = {p} ∧
        ∀ x₀ : X, NormedSpace.QuasiTendsto (fun n ↦ T^[n] x₀) p := Iff.rfl

/-- On an `IsQuasiNormedSpace`, `IsQuasiPicardOperator T` coincides with `IsPicardOperator T`. -/
theorem isQuasiPicardOperator_iff_isPicardOperator {X : Type*} [AddCommGroup X] [Module ℝ X]
    [Norm X] [UniformSpace X] [Bornology X] {C : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace ℝ X C) (T : X → X) :
    IsQuasiPicardOperator T ↔ IsPicardOperator T := by
  simp only [isQuasiPicardOperator_iff, isPicardOperator_iff, hX.quasiTendsto_iff_tendsto]

/-- **Theorem 6** (`\label{th4}`, `main.tex:486-498`; Rus 2001, Theorem 1.3.10 — Maia's
two-metric fixed-point theorem): if `(X, d)` is a nonempty complete metric space, `ρ` is a metric
on `X` with `d(x, y) ≤ ρ(x, y)`, `T` is `d`-continuous, and `T` is a `c`-contraction in `ρ`
(`0 ≤ c < 1`), then `T` is a Picard operator on `(X, d)`. -/
theorem maia_two_metric_picard {X : Type*} [Nonempty X] (md mρ : MetricSpace X)
    (hcomp : @CompleteSpace X md.toUniformSpace) {c : ℝ} {T : X → X} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hle : ∀ x y : X, md.dist x y ≤ mρ.dist x y)
    (hcont :
      Continuous[md.toUniformSpace.toTopologicalSpace, md.toUniformSpace.toTopologicalSpace] T)
    (hT : ∀ x y : X, mρ.dist (T x) (T y) ≤ c * mρ.dist x y) :
    @IsPicardOperator X md.toUniformSpace.toTopologicalSpace T := by
  have hmaia : IsMaiaContraction md mρ c T := ⟨hc0, hc1, hle, hcont, hT⟩
  exact ⟨hmaia.fixedPoint hcomp, hmaia.fixedPoints_eq_singleton hcomp, hmaia.tendsto_iterate hcomp⟩

end PicardAndMaia

/-! ### Maia-Type Theorem for Enriched Contractions in Quasi-Banach Spaces -/

section MaiaQuasiBanachEnriched

/-- **Theorem 7** (`\label{th5}`, `main.tex:502-522`, generalized to two quasi-norms `Nd, Nρ` and
repaired so the averaged operator `T_λ` with `λ = 1 / (b + 1)` is a Picard operator):
if `Nd` and `Nρ` are two quasi-norms on a real vector space `X` with `Nd(x - y) ≤ Nρ(x - y)`,
`(X, Nd)` is sequentially quasi-complete, `T : X → X` is sequentially continuous with respect to
`Nd`, and `T` is a `(b, θ)`-enriched contraction with respect to `Nρ`, then `T` has a unique
fixed point `p` (`Fix(T) = {p}`), `λ = 1 / (b + 1) ∈ (0, 1]`, and for every `x₀ : X` the
Krasnoselskij iterates `T_λ^[n] x₀` converge to `p` in `(X, Nd)`. When `b = 0`, `T` itself is a
Picard operator with respect to `Nd`. -/
theorem maia_quasiBanach_enriched_contraction {X : Type*} [AddCommGroup X] [Module ℝ X]
    {Cd Cρ b θ : ℝ} {Nd Nρ : X → ℝ} {T : X → X}
    (hNd : NormedSpace.IsQuasiNormFun ℝ Cd Nd)
    (hNρ : NormedSpace.IsQuasiNormFun ℝ Cρ Nρ)
    (hle : ∀ x y : X, Nd (x - y) ≤ Nρ (x - y))
    (hcomp_d : ∀ u : ℕ → X, (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Nd (u m - u n) < ε) →
      ∃ l : X, Filter.Tendsto (fun n ↦ Nd (u n - l)) Filter.atTop (𝓝 0))
    (hcont_d : ∀ (u : ℕ → X) (l : X),
      Filter.Tendsto (fun n ↦ Nd (u n - l)) Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun n ↦ Nd (T (u n) - T l)) Filter.atTop (𝓝 0))
    (hb0 : 0 ≤ b) (hθ0 : 0 ≤ θ) (hθb : θ < b + 1)
    (hTρ : ∀ x y : X, Nρ (b • (x - y) + T x - T y) ≤ θ * Nρ (x - y)) :
    ∃ p : X, Function.fixedPoints T = {p} ∧
      ∃ lam ∈ Set.Ioc (0 : ℝ) 1,
        ∀ x₀ : X, Filter.Tendsto (fun n ↦ Nd (krasnoselskijIter lam T x₀ n - p))
          Filter.atTop (𝓝 0) := by
  let _ : Norm X := ⟨Nρ⟩
  have hXρ : NormedSpace.IsQuasiNorm ℝ X Cρ := hNρ
  have hT_enr : IsEnrichedContractionWith b θ T := ⟨hb0, hθ0, hθb, hTρ⟩
  have hb1 : 0 < b + 1 := by linarith
  let lam : ℝ := 1 / (b + 1)
  have hlam_pos : 0 < lam := one_div_pos.mpr hb1
  have hlam_le_one : lam ≤ 1 := (div_le_one hb1).mpr (by linarith)
  have havg_ρ := hT_enr.isQuasiContractingWith_averagedMap hXρ
  have hqc_ρ : ∀ x₀ : X, NormedSpace.IsQuasiCauchy (krasnoselskijIter lam T x₀) := fun x₀ ↦
    isQuasiCauchy_of_step_ratio_le hXρ havg_ρ.nonneg havg_ρ.lt_one
      (hT_enr.krasnoselskijIter_step_le hXρ x₀)
  have hqc_d : ∀ x₀ : X, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      Nd (krasnoselskijIter lam T x₀ m - krasnoselskijIter lam T x₀ n) < ε := by
    intro x₀ ε hε
    obtain ⟨N, hN⟩ := hqc_ρ x₀ ε hε
    exact ⟨N, fun m hm n hn ↦ (hle _ _).trans_lt (hN m hm n hn)⟩
  have hcont_avg : ∀ (u : ℕ → X) (l : X),
      Filter.Tendsto (fun n ↦ Nd (u n - l)) Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun n ↦ Nd (averagedMap lam T (u n) - averagedMap lam T l))
        Filter.atTop (𝓝 0) := by
    intro u l hu
    have hTu : Filter.Tendsto (fun n ↦ Nd (T (u n) - T l)) Filter.atTop (𝓝 0) := hcont_d u l hu
    have hbound : ∀ n : ℕ, Nd (averagedMap lam T (u n) - averagedMap lam T l) ≤
        Cd * (|1 - lam| * Nd (u n - l) + |lam| * Nd (T (u n) - T l)) := by
      intro n
      have hsplit : averagedMap lam T (u n) - averagedMap lam T l =
          (1 - lam) • (u n - l) + lam • (T (u n) - T l) := by
        simp only [averagedMap_apply]; module
      rw [hsplit]
      calc Nd ((1 - lam) • (u n - l) + lam • (T (u n) - T l))
          ≤ Cd * (Nd ((1 - lam) • (u n - l)) + Nd (lam • (T (u n) - T l))) :=
            hNd.add_le _ _
        _ = Cd * (|1 - lam| * Nd (u n - l) + |lam| * Nd (T (u n) - T l)) := by
            rw [hNd.smul (1 - lam), hNd.smul lam, Real.norm_eq_abs, Real.norm_eq_abs]
    refine squeeze_zero (fun n ↦ hNd.nonneg _) hbound ?_
    have h0 : Cd * (|1 - lam| * 0 + |lam| * 0) = 0 := by ring
    rw [← h0]
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul hu).add (tendsto_const_nhds.mul hTu))
  have heq_lim_d : ∀ {u : ℕ → X} {l₁ l₂ : X},
      Filter.Tendsto (fun n ↦ Nd (u n - l₁)) Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun n ↦ Nd (u n - l₂)) Filter.atTop (𝓝 0) → l₁ = l₂ := by
    intro u l₁ l₂ h₁ h₂
    have hzero : Nd (l₁ - l₂) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hNd.nonneg _)
      rw [zero_add]
      have hδ : 0 < ε / (2 * Cd) := div_pos hε (mul_pos two_pos hNd.pos)
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp h₁) (ε / (2 * Cd)) hδ
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp h₂) (ε / (2 * Cd)) hδ
      set N := max N₁ N₂
      have h1' : Nd (u N - l₁) < ε / (2 * Cd) := by
        simpa only [Real.dist_0_eq_abs, abs_of_nonneg (hNd.nonneg _)] using
          hN₁ N (le_max_left _ _)
      have h2' : Nd (u N - l₂) < ε / (2 * Cd) := by
        simpa only [Real.dist_0_eq_abs, abs_of_nonneg (hNd.nonneg _)] using
          hN₂ N (le_max_right _ _)
      have htri : Nd (l₁ - l₂) ≤ Cd * (Nd (u N - l₁) + Nd (u N - l₂)) := by
        have hid : l₁ - l₂ = (-(u N - l₁)) + (u N - l₂) := by abel
        calc Nd (l₁ - l₂) = Nd ((-(u N - l₁)) + (u N - l₂)) := by rw [hid]
          _ ≤ Cd * (Nd (-(u N - l₁)) + Nd (u N - l₂)) := hNd.add_le _ _
          _ = Cd * (Nd (u N - l₁) + Nd (u N - l₂)) := by rw [hNd.neg]
      calc Nd (l₁ - l₂) ≤ Cd * (Nd (u N - l₁) + Nd (u N - l₂)) := htri
        _ ≤ Cd * (ε / (2 * Cd) + ε / (2 * Cd)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1'.le h2'.le) hNd.pos.le
        _ = ε := by field_simp [hNd.pos.ne']; ring
    exact sub_eq_zero.mp ((hNd.eq_zero_iff (l₁ - l₂)).mp hzero)
  obtain ⟨p, hp_conv⟩ := hcomp_d (krasnoselskijIter lam T 0) (hqc_d 0)
  have hp_shift : Filter.Tendsto
      (fun n ↦ Nd (averagedMap lam T (krasnoselskijIter lam T 0 n) - p)) Filter.atTop (𝓝 0) := by
    have hs := hp_conv.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, krasnoselskijIter_def, Function.iterate_succ_apply'] using hs
  have hfp_avg : Function.IsFixedPt (averagedMap lam T) p :=
    heq_lim_d (hcont_avg _ p hp_conv) hp_shift
  have hfp : Function.IsFixedPt T p := (isFixedPt_averagedMap_iff hlam_pos.ne' T p).mp hfp_avg
  have huniq : ∀ q : X, Function.IsFixedPt T q → q = p := by
    intro q hq
    have hq_avg : averagedMap lam T q = q := (isFixedPt_averagedMap_iff hlam_pos.ne' T q).mpr hq
    have hle_qp : Nρ (q - p) ≤ (θ / (b + 1)) * Nρ (q - p) := by
      calc Nρ (q - p) = Nρ (averagedMap lam T q - averagedMap lam T p) := by
            rw [hq_avg, hfp_avg.eq]
        _ ≤ (θ / (b + 1)) * Nρ (q - p) := havg_ρ.2.2 q p
    have h0 : Nρ (q - p) = 0 := by nlinarith [havg_ρ.lt_one, hNρ.nonneg (q - p)]
    exact sub_eq_zero.mp ((hNρ.eq_zero_iff (q - p)).mp h0)
  refine ⟨p, ?_, lam, ⟨hlam_pos, hlam_le_one⟩, fun x₀ ↦ ?_⟩
  · ext q; simp only [Function.mem_fixedPoints, Set.mem_singleton_iff]
    exact ⟨fun hq ↦ huniq q hq, fun hq ↦ hq ▸ hfp⟩
  · obtain ⟨q, hq_conv⟩ := hcomp_d (krasnoselskijIter lam T x₀) (hqc_d x₀)
    have hq_shift : Filter.Tendsto
        (fun n ↦ Nd (averagedMap lam T (krasnoselskijIter lam T x₀ n) - q)) Filter.atTop (𝓝 0) := by
      have hs := hq_conv.comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, krasnoselskijIter_def, Function.iterate_succ_apply'] using hs
    have hfq : Function.IsFixedPt T q :=
      (isFixedPt_averagedMap_iff hlam_pos.ne' T q).mp (heq_lim_d (hcont_avg _ q hq_conv) hq_shift)
    rwa [huniq q hfq] at hq_conv

/-- Explicit `λ = 1 / (b + 1)` formulation of `maia_quasiBanach_enriched_contraction`:
`T` has a unique fixed point `p`, and for every `x₀ : X` the Krasnoselskij iterates
`(averagedMap (1 / (b + 1)) T)^[n] x₀` converge to `p` in `(X, Nd)`. -/
theorem maia_quasiBanach_enriched_contraction_averaged {X : Type*} [AddCommGroup X] [Module ℝ X]
    {Cd Cρ b θ : ℝ} {Nd Nρ : X → ℝ} {T : X → X}
    (hNd : NormedSpace.IsQuasiNormFun ℝ Cd Nd)
    (hNρ : NormedSpace.IsQuasiNormFun ℝ Cρ Nρ)
    (hle : ∀ x y : X, Nd (x - y) ≤ Nρ (x - y))
    (hcomp_d : ∀ u : ℕ → X, (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Nd (u m - u n) < ε) →
      ∃ l : X, Filter.Tendsto (fun n ↦ Nd (u n - l)) Filter.atTop (𝓝 0))
    (hcont_d : ∀ (u : ℕ → X) (l : X),
      Filter.Tendsto (fun n ↦ Nd (u n - l)) Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun n ↦ Nd (T (u n) - T l)) Filter.atTop (𝓝 0))
    (hb0 : 0 ≤ b) (hθ0 : 0 ≤ θ) (hθb : θ < b + 1)
    (hTρ : ∀ x y : X, Nρ (b • (x - y) + T x - T y) ≤ θ * Nρ (x - y)) :
    ∃ p : X, Function.fixedPoints T = {p} ∧
      ∀ x₀ : X, Filter.Tendsto
        (fun n ↦ Nd ((averagedMap (1 / (b + 1)) T)^[n] x₀ - p)) Filter.atTop (𝓝 0) := by
  let _ : Norm X := ⟨Nρ⟩
  have hXρ : NormedSpace.IsQuasiNorm ℝ X Cρ := hNρ
  have hT_enr : IsEnrichedContractionWith b θ T := ⟨hb0, hθ0, hθb, hTρ⟩
  have hb1 : 0 < b + 1 := by linarith
  let lam : ℝ := 1 / (b + 1)
  have hlam_pos : 0 < lam := one_div_pos.mpr hb1
  have havg_ρ := hT_enr.isQuasiContractingWith_averagedMap hXρ
  have hqc_d : ∀ x₀ : X, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      Nd (krasnoselskijIter lam T x₀ m - krasnoselskijIter lam T x₀ n) < ε := by
    intro x₀ ε hε
    obtain ⟨N, hN⟩ := isQuasiCauchy_of_step_ratio_le hXρ havg_ρ.nonneg havg_ρ.lt_one
      (hT_enr.krasnoselskijIter_step_le hXρ x₀) ε hε
    exact ⟨N, fun m hm n hn ↦ (hle _ _).trans_lt (hN m hm n hn)⟩
  obtain ⟨p, hfix, _, _, _⟩ :=
    maia_quasiBanach_enriched_contraction hNd hNρ hle hcomp_d hcont_d hb0 hθ0 hθb hTρ
  refine ⟨p, hfix, fun x₀ ↦ ?_⟩
  obtain ⟨q, hq_conv⟩ := hcomp_d (krasnoselskijIter lam T x₀) (hqc_d x₀)
  have hq_shift : Filter.Tendsto
      (fun n ↦ Nd (averagedMap lam T (krasnoselskijIter lam T x₀ n) - q)) Filter.atTop (𝓝 0) := by
    have hs := hq_conv.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, krasnoselskijIter_def, Function.iterate_succ_apply'] using hs
  have hcont_avg : Filter.Tendsto
      (fun n ↦ Nd (averagedMap lam T (krasnoselskijIter lam T x₀ n) - averagedMap lam T q))
      Filter.atTop (𝓝 0) := by
    have hTu := hcont_d _ q hq_conv
    have hbound : ∀ n : ℕ,
        Nd (averagedMap lam T (krasnoselskijIter lam T x₀ n) - averagedMap lam T q) ≤
          Cd * (|1 - lam| * Nd (krasnoselskijIter lam T x₀ n - q) +
            |lam| * Nd (T (krasnoselskijIter lam T x₀ n) - T q)) := by
      intro n
      have hsplit : averagedMap lam T (krasnoselskijIter lam T x₀ n) - averagedMap lam T q =
          (1 - lam) • (krasnoselskijIter lam T x₀ n - q) +
            lam • (T (krasnoselskijIter lam T x₀ n) - T q) := by
        simp only [averagedMap_apply]; module
      rw [hsplit]
      calc Nd ((1 - lam) • (krasnoselskijIter lam T x₀ n - q) +
            lam • (T (krasnoselskijIter lam T x₀ n) - T q))
          ≤ Cd * (Nd ((1 - lam) • (krasnoselskijIter lam T x₀ n - q)) +
              Nd (lam • (T (krasnoselskijIter lam T x₀ n) - T q))) := hNd.add_le _ _
        _ = Cd * (|1 - lam| * Nd (krasnoselskijIter lam T x₀ n - q) +
              |lam| * Nd (T (krasnoselskijIter lam T x₀ n) - T q)) := by
            rw [hNd.smul (1 - lam), hNd.smul lam, Real.norm_eq_abs, Real.norm_eq_abs]
    refine squeeze_zero (fun n ↦ hNd.nonneg _) hbound ?_
    have h0 : Cd * (|1 - lam| * 0 + |lam| * 0) = 0 := by ring
    rw [← h0]
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul hq_conv).add (tendsto_const_nhds.mul hTu))
  have hzero : Nd (averagedMap lam T q - q) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hNd.nonneg _)
    rw [zero_add]
    have hδ : 0 < ε / (2 * Cd) := div_pos hε (mul_pos two_pos hNd.pos)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hcont_avg) (ε / (2 * Cd)) hδ
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hq_shift) (ε / (2 * Cd)) hδ
    set N := max N₁ N₂
    have h1' : Nd (averagedMap lam T (krasnoselskijIter lam T x₀ N) - averagedMap lam T q) <
        ε / (2 * Cd) := by
      simpa only [Real.dist_0_eq_abs, abs_of_nonneg (hNd.nonneg _)] using hN₁ N (le_max_left _ _)
    have h2' : Nd (averagedMap lam T (krasnoselskijIter lam T x₀ N) - q) < ε / (2 * Cd) := by
      simpa only [Real.dist_0_eq_abs, abs_of_nonneg (hNd.nonneg _)] using hN₂ N (le_max_right _ _)
    have htri : Nd (averagedMap lam T q - q) ≤
        Cd * (Nd (averagedMap lam T (krasnoselskijIter lam T x₀ N) - averagedMap lam T q) +
          Nd (averagedMap lam T (krasnoselskijIter lam T x₀ N) - q)) := by
      have hid : averagedMap lam T q - q =
          (-(averagedMap lam T (krasnoselskijIter lam T x₀ N) - averagedMap lam T q)) +
            (averagedMap lam T (krasnoselskijIter lam T x₀ N) - q) := by abel
      rw [hid]
      calc Nd ((-(averagedMap lam T (krasnoselskijIter lam T x₀ N) - averagedMap lam T q)) +
            (averagedMap lam T (krasnoselskijIter lam T x₀ N) - q))
          ≤ Cd * (Nd (-(averagedMap lam T (krasnoselskijIter lam T x₀ N) - averagedMap lam T q)) +
              Nd (averagedMap lam T (krasnoselskijIter lam T x₀ N) - q)) := hNd.add_le _ _
        _ = Cd * (Nd (averagedMap lam T (krasnoselskijIter lam T x₀ N) - averagedMap lam T q) +
              Nd (averagedMap lam T (krasnoselskijIter lam T x₀ N) - q)) := by rw [hNd.neg]
    calc Nd (averagedMap lam T q - q)
        ≤ Cd * (Nd (averagedMap lam T (krasnoselskijIter lam T x₀ N) - averagedMap lam T q) +
            Nd (averagedMap lam T (krasnoselskijIter lam T x₀ N) - q)) := htri
      _ ≤ Cd * (ε / (2 * Cd) + ε / (2 * Cd)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1'.le h2'.le) hNd.pos.le
      _ = ε := by field_simp [hNd.pos.ne']; ring
  have hfq_avg : Function.IsFixedPt (averagedMap lam T) q :=
    sub_eq_zero.mp ((hNd.eq_zero_iff _).mp hzero)
  have hfq : q ∈ Function.fixedPoints T := (isFixedPt_averagedMap_iff hlam_pos.ne' T q).mp hfq_avg
  rw [hfix, Set.mem_singleton_iff] at hfq
  rwa [hfq] at hq_conv

/-- Norm-equipped specialization of `maia_quasiBanach_enriched_contraction`: when `(X, ‖·‖)` is
a `Cd`-quasi-Banach space and `Nρ` is a dominating `Cρ`-quasi-norm on `X` with respect to which
`T` is a `(b, θ)`-enriched contraction, the averaged operator `averagedMap (1 / (b + 1)) T` is a
quasi-Picard operator (`IsQuasiPicardOperator`) on `(X, ‖·‖)` (and `T` itself is a
quasi-Picard operator when `b = 0`). -/
theorem maia_quasiBanach_enriched_contraction_norm {X : Type*} [AddCommGroup X] [Module ℝ X]
    [Norm X] {Cd Cρ b θ : ℝ} {Nρ : X → ℝ} {T : X → X}
    (hXd : NormedSpace.IsQuasiNorm ℝ X Cd)
    (hNρ : NormedSpace.IsQuasiNormFun ℝ Cρ Nρ)
    (hle : ∀ x y : X, ‖x - y‖ ≤ Nρ (x - y))
    (hcomp_d : NormedSpace.IsQuasiComplete X)
    (hcont_d : ∀ (u : ℕ → X) (l : X),
      NormedSpace.QuasiTendsto u l → NormedSpace.QuasiTendsto (fun n ↦ T (u n)) (T l))
    (hb0 : 0 ≤ b) (hθ0 : 0 ≤ θ) (hθb : θ < b + 1)
    (hTρ : ∀ x y : X, Nρ (b • (x - y) + T x - T y) ≤ θ * Nρ (x - y)) :
    IsQuasiPicardOperator (averagedMap (1 / (b + 1)) T) ∧
      (b = 0 → IsQuasiPicardOperator T) := by
  have hb1 : 0 < b + 1 := by linarith
  have hlam_ne : (1 / (b + 1) : ℝ) ≠ 0 := (one_div_pos.mpr hb1).ne'
  obtain ⟨p, hfix, hconv⟩ :=
    maia_quasiBanach_enriched_contraction_averaged hXd hNρ hle hcomp_d hcont_d hb0 hθ0 hθb hTρ
  have hfix_avg : Function.fixedPoints (averagedMap (1 / (b + 1)) T) = {p} := by
    rw [fixedPoints_averagedMap_eq hlam_ne T]; exact hfix
  refine ⟨⟨p, hfix_avg, hconv⟩, fun hb_zero ↦ ?_⟩
  subst hb_zero
  have h1 : averagedMap (1 / ((0 : ℝ) + 1)) T = T := by
    rw [zero_add, div_one, averagedMap_one]
  rw [h1] at hfix_avg hconv
  exact ⟨p, hfix_avg, hconv⟩

end MaiaQuasiBanachEnriched

end Papers.arxiv_2404_05754
