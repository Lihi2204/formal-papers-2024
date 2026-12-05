module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, O. Zavarzina, "Strong Law of
   Large Numbers for Random Sets in Banach spaces", arXiv:2410.04832,
   https://arxiv.org/abs/2410.04832v1, DOI: https://doi.org/10.1007/s13398-025-01776-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04832.RandomSetDefs
import PaperLib.Probability.Independence.BanachStrongLaw
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The Reduced Form of the Strong Law of Large Numbers

This module formalizes Section 5 ("The reduced form of SLLN") of V. Kadets and O. Zavarzina,
*"Strong Law of Large Numbers for Random Sets in Banach spaces"*, `arXiv:2410.04832v1`
(`arXiv:2410.04832`), establishing the countable Hausdorff-approximation chain, the separable
reduction lemma for Bochner-integrable multifunctions, countable total dual families, the
zero-expectation singleton theorem, a Borel-measurable singleton-extractor API `singletonPoint`,
and the reduced form of the SLLN for random sets in $B$-convex Banach spaces.

## Main declarations

- `Papers.arxiv_2410_04832.exists_countable_oneSidedHausdorffDist_le`,
  `Papers.arxiv_2410_04832.exists_countable_oneSidedHausdorffDist_le_family`,
  `Papers.arxiv_2410_04832.exists_countable_hausdorffDist_le_family`: countable
  one-sided and two-sided Hausdorff-approximation propositions culminating in the diagonal table
  construction.
- `Papers.arxiv_2410_04832.exists_separable_subspace_multifunction`: separable reduction lemma
  producing a closed separable subspace $Y \subseteq X$ and a Bochner-integrable multifunction
  $\widetilde F \colon \Omega \to BC(Y)$ with $\widetilde F(\omega) \subseteq F(\omega)$ and
  $\mathrm{diam}\, \widetilde F(\omega) = \mathrm{diam}\, F(\omega)$ a.e.
- `Papers.arxiv_2410_04832.IsTotalDual`,
  `Papers.arxiv_2410_04832.exists_countable_isTotalDual`,
  `Papers.arxiv_2410_04832.exists_countable_total_dual_seq`: countable total dual subsets for
  separable normed spaces.
- `Papers.arxiv_2410_04832.ae_subsingleton_of_bochnerIntegral_eq_zero`,
  `Papers.arxiv_2410_04832.ae_exists_eq_singleton_of_bochnerIntegral_eq_zero`: zero-expectation
  singleton theorem (separable and general Banach cases).
- `Papers.arxiv_2410_04832.singletonPoint`: measurable singleton selector on
  `ClosedBoundedConvex X` with Lipschitz/continuity properties on `{diam = 0}` and
  `AEStronglyMeasurable` preservation.
- `Papers.arxiv_2410_04832.reduced_strong_law_ae_of_isBConvex_of_bdd_variance`,
  `Papers.arxiv_2410_04832.enjoysSetReducedSLLN_of_isBConvex`,
  `Papers.arxiv_2410_04832.enjoysSetReducedSLLN_iff_isBConvex`: the reduced form of SLLN under
  uniformly bounded variances in $B$-convex Banach spaces and equivalence with $B$-convexity.

## Source correspondence

- `main.tex` (`\label{form3}`, `main.tex:397-493`):
  - `\label{prop-ch1}` (`main.tex:409-419`): `exists_countable_oneSidedHausdorffDist_le`.
  - `\label{prop-ch2}` (`main.tex:421-430`): `exists_countable_oneSidedHausdorffDist_le_family`.
  - `\label{prop-ch3}` (`main.tex:432-457`): `exists_countable_hausdorffDist_le_family`.
  - `\label{sep_sub}` (`main.tex:402-405`, proof `main.tex:459-466`):
    `exists_separable_subspace_multifunction`.
  - `main.tex:468`: `IsTotalDual`, `exists_countable_isTotalDual`,
    `exists_countable_total_dual_seq`.
  - `\label{one_point}` (`main.tex:470-480`):
    `ae_subsingleton_of_bochnerIntegral_eq_zero_of_separableSpace`,
    `ae_diam_eq_zero_of_bochnerIntegral_eq_zero`, `ae_subsingleton_of_bochnerIntegral_eq_zero`,
    `ae_exists_eq_singleton_of_bochnerIntegral_eq_zero`,
    `ae_subsingleton_of_hasBochnerIntegral_zero`,
    `ae_exists_eq_singleton_of_hasBochnerIntegral_zero`.
  - `\label{thm-form3}` (`main.tex:484-492`):
    `reduced_strong_law_ae_of_isBConvex_of_bdd_variance`,
    `enjoysSetReducedSLLN_of_isBConvex`, `isBConvex_of_enjoysSetReducedSLLN`,
    `enjoysSetReducedSLLN_iff_isBConvex`.

## Formalization Notes

None. Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_04832

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Topology ENNReal NNReal Pointwise
local notation "NormedSpace.IsBConvex" => PaperLib.Infratype.IsBConvex ℝ

/-! ### 1. Countable Hausdorff-Approximation Chain -/

section CountableChain

/-- Given nonempty `U`, bounded `V`, and a countable subset `B ⊆ V`, there exists a countable
nonempty subset `A ⊆ U` with `oneSidedHausdorffDist A B ≤ oneSidedHausdorffDist U V`. -/
theorem exists_countable_oneSidedHausdorffDist_le {X : Type*} [PseudoMetricSpace X]
    {U V B : Set X} (hU_ne : U.Nonempty) (hV_bdd : Bornology.IsBounded V)
    (hBV : B ⊆ V) (hB_cnt : B.Countable) :
    ∃ A : Set X, A ⊆ U ∧ A.Countable ∧ A.Nonempty ∧
      Metric.oneSidedHausdorffDist A B ≤ Metric.oneSidedHausdorffDist U V := by
  classical
  have ⟨u₀, hu₀⟩ := hU_ne
  have _ : Countable B := hB_cnt.to_subtype
  have hex : ∀ p : B × ℕ, ∃ a ∈ U,
      dist a p.1.1 < Metric.oneSidedHausdorffDist U V + 1 / ((p.2 : ℝ) + 1) := by
    rintro ⟨⟨b, hb⟩, m⟩
    have hinf_le : Metric.infDist b U ≤ Metric.oneSidedHausdorffDist U V :=
      (Metric.oneSidedHausdorffDist_le_iff hU_ne hV_bdd
        Metric.oneSidedHausdorffDist_nonneg).mp le_rfl b (hBV hb)
    have hlt : Metric.infDist b U <
        Metric.oneSidedHausdorffDist U V + 1 / ((m : ℝ) + 1) :=
      lt_of_le_of_lt hinf_le (lt_add_of_pos_right _ (by positivity))
    obtain ⟨a, ha, hda⟩ := (Metric.infDist_lt_iff hU_ne).mp hlt
    exact ⟨a, ha, by rwa [dist_comm] at hda⟩
  let u : B × ℕ → X := fun p ↦ (hex p).choose
  let A : Set X := insert u₀ (Set.range u)
  have hAU : A ⊆ U := by
    rintro x (rfl | ⟨p, rfl⟩)
    · exact hu₀
    · exact (hex p).choose_spec.1
  have hA_cnt : A.Countable := (Set.countable_range u).insert u₀
  have hA_ne : A.Nonempty := ⟨u₀, Set.mem_insert u₀ _⟩
  refine ⟨A, hAU, hA_cnt, hA_ne, ?_⟩
  rw [Metric.oneSidedHausdorffDist_le_iff hA_ne (hV_bdd.subset hBV)
    Metric.oneSidedHausdorffDist_nonneg]
  intro b hb
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let p : B × ℕ := (⟨b, hb⟩, m)
  have hup : u p ∈ A := Set.mem_insert_of_mem u₀ (Set.mem_range_self p)
  have hd : dist b (u p) < Metric.oneSidedHausdorffDist U V + 1 / ((m : ℝ) + 1) := by
    rw [dist_comm]
    exact (hex p).choose_spec.2
  exact (Metric.infDist_le_dist_of_mem hup).trans (hd.le.trans (add_le_add_right hm.le _))

/-- Simultaneous one-sided Hausdorff approximation: given `U` nonempty, `V m` bounded, countable
`A ⊆ U`, and countable `B m ⊆ V m`, there is a countable `A_tilde` with `A ⊆ A_tilde ⊆ U` and
`oneSidedHausdorffDist A_tilde (B m) ≤ oneSidedHausdorffDist U (V m)` for all `m`. -/
theorem exists_countable_oneSidedHausdorffDist_le_family {X : Type*} [PseudoMetricSpace X]
    {U : Set X} {V : ℕ → Set X} {A : Set X} {B : ℕ → Set X}
    (hU_ne : U.Nonempty) (hV_bdd : ∀ m, Bornology.IsBounded (V m))
    (hAU : A ⊆ U) (hA_cnt : A.Countable)
    (hBV : ∀ m, B m ⊆ V m) (hB_cnt : ∀ m, (B m).Countable) :
    ∃ A_tilde : Set X, A ⊆ A_tilde ∧ A_tilde ⊆ U ∧ A_tilde.Countable ∧ A_tilde.Nonempty ∧
      ∀ m, Metric.oneSidedHausdorffDist A_tilde (B m) ≤
        Metric.oneSidedHausdorffDist U (V m) := by
  classical
  have hstep : ∀ m, ∃ Am : Set X, Am ⊆ U ∧ Am.Countable ∧ Am.Nonempty ∧
      Metric.oneSidedHausdorffDist Am (B m) ≤ Metric.oneSidedHausdorffDist U (V m) :=
    fun m ↦ exists_countable_oneSidedHausdorffDist_le hU_ne (hV_bdd m) (hBV m) (hB_cnt m)
  choose Am hAmU hAm_cnt hAm_ne hAm_dist using hstep
  let A_tilde : Set X := A ∪ ⋃ m : ℕ, Am m
  have hAt_sub : A ⊆ A_tilde := Set.subset_union_left
  have hAt_U : A_tilde ⊆ U := Set.union_subset hAU (Set.iUnion_subset hAmU)
  have hAt_cnt : A_tilde.Countable := hA_cnt.union (Set.countable_iUnion hAm_cnt)
  have hAt_ne : A_tilde.Nonempty :=
    (hAm_ne 0).mono (Set.subset_union_right.trans' (Set.subset_iUnion Am 0))
  refine ⟨A_tilde, hAt_sub, hAt_U, hAt_cnt, hAt_ne, fun m ↦ ?_⟩
  have hm_sub : Am m ⊆ A_tilde := (Set.subset_iUnion Am m).trans Set.subset_union_right
  exact (Metric.oneSidedHausdorffDist_anti_left hm_sub (hAm_ne m)
    ((hV_bdd m).subset (hBV m))).trans (hAm_dist m)

private structure TableStep {X : Type*} (U : ℕ → Set X) where
  set : ℕ → Set X
  subset : ∀ n, set n ⊆ U n
  countable : ∀ n, (set n).Countable

/-- Countable two-sided Hausdorff approximation for a countable family of bounded nonempty sets:
given countable `A n ⊆ U n`, there exist countable nonempty `A_tilde n` with
`A n ⊆ A_tilde n ⊆ U n` and
`hausdorffDist (A_tilde n) (A_tilde m) ≤ hausdorffDist (U n) (U m)`. -/
theorem exists_countable_hausdorffDist_le_family {X : Type*} [PseudoMetricSpace X]
    {U A : ℕ → Set X} (hU_ne : ∀ n, (U n).Nonempty)
    (hU_bdd : ∀ n, Bornology.IsBounded (U n))
    (hAU : ∀ n, A n ⊆ U n) (hA_cnt : ∀ n, (A n).Countable) :
    ∃ A_tilde : ℕ → Set X,
      (∀ n, A n ⊆ A_tilde n ∧ A_tilde n ⊆ U n ∧ (A_tilde n).Countable ∧ (A_tilde n).Nonempty) ∧
      ∀ n m, Metric.hausdorffDist (A_tilde n) (A_tilde m) ≤ Metric.hausdorffDist (U n) (U m) := by
  classical
  have hnext : ∀ S : TableStep U, ∃ S' : TableStep U, ∀ n,
      S.set n ⊆ S'.set n ∧ (S'.set n).Nonempty ∧
      ∀ m, Metric.oneSidedHausdorffDist (S'.set n) (S.set m) ≤
        Metric.oneSidedHausdorffDist (U n) (U m) := by
    intro S
    have hrow : ∀ n, ∃ Bn : Set X, S.set n ⊆ Bn ∧ Bn ⊆ U n ∧ Bn.Countable ∧ Bn.Nonempty ∧
        ∀ m, Metric.oneSidedHausdorffDist Bn (S.set m) ≤
          Metric.oneSidedHausdorffDist (U n) (U m) :=
      fun n ↦ exists_countable_oneSidedHausdorffDist_le_family (hU_ne n) hU_bdd
        (S.subset n) (S.countable n) S.subset S.countable
    choose Bn hBn1 hBn2 hBn3 hBn4 hBn5 using hrow
    exact ⟨⟨Bn, hBn2, hBn3⟩, fun n ↦ ⟨hBn1 n, hBn4 n, hBn5 n⟩⟩
  let step : TableStep U → TableStep U := fun S ↦ (hnext S).choose
  have hstep_spec : ∀ (S : TableStep U) (n : ℕ),
      S.set n ⊆ (step S).set n ∧ ((step S).set n).Nonempty ∧
      ∀ m, Metric.oneSidedHausdorffDist ((step S).set n) (S.set m) ≤
        Metric.oneSidedHausdorffDist (U n) (U m) :=
    fun S n ↦ (hnext S).choose_spec n
  let table : ℕ → TableStep U := Nat.rec ⟨A, hAU, hA_cnt⟩ fun _ S ↦ step S
  let A_tilde : ℕ → Set X := fun n ↦ ⋃ k : ℕ, (table k).set n
  have hA_sub : ∀ n, A n ⊆ A_tilde n := fun n ↦ Set.subset_iUnion (fun k ↦ (table k).set n) 0
  have hAt_U : ∀ n, A_tilde n ⊆ U n := fun n ↦ Set.iUnion_subset fun k ↦ (table k).subset n
  have hAt_cnt : ∀ n, (A_tilde n).Countable :=
    fun n ↦ Set.countable_iUnion fun k ↦ (table k).countable n
  have hAt_ne : ∀ n, (A_tilde n).Nonempty := fun n ↦
    (hstep_spec (table 0) n).2.1.mono (Set.subset_iUnion (fun k ↦ (table k).set n) 1)
  have hAt_bdd : ∀ n, Bornology.IsBounded (A_tilde n) :=
    fun n ↦ (hU_bdd n).subset (hAt_U n)
  have h_one : ∀ n m,
      Metric.oneSidedHausdorffDist (A_tilde n) (A_tilde m) ≤
        Metric.oneSidedHausdorffDist (U n) (U m) := by
    intro n m
    rw [Metric.oneSidedHausdorffDist_le_iff (hAt_ne n) (hAt_bdd m)
      Metric.oneSidedHausdorffDist_nonneg]
    intro b hb
    rw [Set.mem_iUnion] at hb
    obtain ⟨k, hbk⟩ := hb
    have hsub_nk : (table (k + 1)).set n ⊆ A_tilde n :=
      Set.subset_iUnion (fun j ↦ (table j).set n) (k + 1)
    have hne_nk : ((table (k + 1)).set n).Nonempty := (hstep_spec (table k) n).2.1
    have hbdd_mk : Bornology.IsBounded ((table k).set m) :=
      (hU_bdd m).subset ((table k).subset m)
    have hinf_le : Metric.infDist b ((table (k + 1)).set n) ≤
        Metric.oneSidedHausdorffDist ((table (k + 1)).set n) ((table k).set m) :=
      (Metric.oneSidedHausdorffDist_le_iff hne_nk hbdd_mk
        Metric.oneSidedHausdorffDist_nonneg).mp le_rfl b hbk
    exact (Metric.infDist_le_infDist_of_subset hsub_nk hne_nk).trans
      (hinf_le.trans ((hstep_spec (table k) n).2.2 m))
  refine ⟨A_tilde, fun n ↦ ⟨hA_sub n, hAt_U n, hAt_cnt n, hAt_ne n⟩, fun n m ↦ ?_⟩
  rw [Metric.hausdorffDist_eq_max_oneSided (hAt_ne n) (hAt_ne m) (hAt_bdd n) (hAt_bdd m),
    Metric.hausdorffDist_eq_max_oneSided (hU_ne n) (hU_ne m) (hU_bdd n) (hU_bdd m)]
  exact max_le_max (h_one n m) (h_one m n)

end CountableChain

/-! ### 2. Separable Reduction Lemma -/

section SeparableReduction

private lemma exists_countable_subset_diam_eq {X : Type*} [PseudoMetricSpace X]
    {U : Set X} (hU_ne : U.Nonempty) (hU_bdd : Bornology.IsBounded U) :
    ∃ A : Set X, A ⊆ U ∧ A.Countable ∧ A.Nonempty ∧ Metric.diam A = Metric.diam U := by
  classical
  obtain ⟨u₀, hu₀⟩ := hU_ne
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := U)) with h0 | hpos
  · refine ⟨{u₀}, Set.singleton_subset_iff.mpr hu₀, Set.countable_singleton u₀,
      Set.singleton_nonempty u₀, ?_⟩
    rw [Metric.diam_singleton, h0]
  · have hpair : ∀ m : ℕ, ∃ p : X × X, p.1 ∈ U ∧ p.2 ∈ U ∧
        ((m : ℝ) / ((m : ℝ) + 1)) * Metric.diam U < dist p.1 p.2 := by
      intro m
      let r : ℝ := ((m : ℝ) / ((m : ℝ) + 1)) * Metric.diam U
      have hr_nonneg : 0 ≤ r := mul_nonneg (by positivity) hpos.le
      have hr_lt : r < Metric.diam U := by
        have hfrac : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        simpa [r] using mul_lt_of_lt_one_left hpos hfrac
      by_contra! hle
      exact hr_lt.not_ge
        (Metric.diam_le_of_forall_dist_le hr_nonneg fun x hx y hy ↦ hle ⟨x, y⟩ hx hy)
    choose p hp1 hp2 hpdist using hpair
    let A : Set X := insert u₀ (⋃ m : ℕ, {(p m).1, (p m).2})
    have hAU : A ⊆ U := by
      rintro x (rfl | hx)
      · exact hu₀
      · rw [Set.mem_iUnion] at hx
        obtain ⟨m, hm⟩ := hx
        rcases Set.mem_insert_iff.mp hm with rfl | rfl
        · exact hp1 m
        · exact hp2 m
    have hA_cnt : A.Countable :=
      (Set.countable_iUnion fun m ↦ (Set.countable_singleton _).insert _).insert u₀
    have hA_ne : A.Nonempty := ⟨u₀, Set.mem_insert u₀ _⟩
    refine ⟨A, hAU, hA_cnt, hA_ne, le_antisymm (Metric.diam_mono hAU hU_bdd) ?_⟩
    have hle_m : ∀ m : ℕ, ((m : ℝ) / ((m : ℝ) + 1)) * Metric.diam U ≤ Metric.diam A := fun m ↦ by
      have hm1 : (p m).1 ∈ A :=
        Set.mem_insert_of_mem u₀ (Set.mem_iUnion.mpr ⟨m, Set.mem_insert _ _⟩)
      have hm2 : (p m).2 ∈ A :=
        Set.mem_insert_of_mem u₀ (Set.mem_iUnion.mpr ⟨m, Set.mem_insert_of_mem _ rfl⟩)
      exact (hpdist m).le.trans (Metric.dist_le_diam_of_mem (hU_bdd.subset hAU) hm1 hm2)
    have htend : Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m : ℝ) + 1)) * Metric.diam U)
        atTop (𝓝 (1 * Metric.diam U)) := by
      have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun m : ℕ ↦ 1 - (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_zero] at hinv
        refine hinv.congr fun m ↦ ?_
        have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      exact h1.mul_const _
    rw [one_mul] at htend
    exact le_of_tendsto htend (Filter.Eventually.of_forall hle_m)

private lemma hausdorffDist_convexHull_le {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {S T : Set Y} (hS_ne : S.Nonempty) (hT_ne : T.Nonempty)
    (hS_bdd : Bornology.IsBounded S) (hT_bdd : Bornology.IsBounded T) :
    Metric.hausdorffDist (convexHull ℝ S) (convexHull ℝ T) ≤ Metric.hausdorffDist S T := by
  have hdir : ∀ (A B : Set Y) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
      (hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B) {ε : ℝ} (hε : 0 < ε)
      {x : Y}, x ∈ convexHull ℝ A →
      ∃ y ∈ convexHull ℝ B, dist x y ≤ Metric.hausdorffDist A B + ε := by
    intro A B hA_ne hB_ne hA_bdd hB_bdd ε hε x hx
    let δ : ℝ := Metric.hausdorffDist A B + ε
    have hδ_pos : 0 < δ := add_pos_of_nonneg_of_pos Metric.hausdorffDist_nonneg hε
    let W : Set Y := convexHull ℝ B + Metric.closedBall (0 : Y) δ
    have hW_conv : Convex ℝ W := (convex_convexHull ℝ B).add (convex_closedBall (0 : Y) δ)
    have hAW : A ⊆ W := fun a ha ↦ by
      have hlt : Metric.hausdorffDist A B < δ := lt_add_of_pos_right _ hε
      obtain ⟨b, hb, hab⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt ha hlt
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne hA_bdd hB_bdd)
      refine ⟨b, subset_convexHull ℝ B hb, a - b, ?_, add_sub_cancel b a⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact hab.le
    rcases convexHull_min hAW hW_conv hx with ⟨y, hy, z, hz, hxy⟩
    refine ⟨y, hy, ?_⟩
    rw [← hxy, dist_eq_norm, add_sub_cancel_left]
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine Metric.hausdorffDist_le_of_mem_dist
    (add_nonneg Metric.hausdorffDist_nonneg hε.le)
    (fun x hx ↦ hdir S T hS_ne hT_ne hS_bdd hT_bdd hε hx)
    fun y hy ↦ ?_
  rw [Metric.hausdorffDist_comm]
  exact hdir T S hT_ne hS_ne hT_bdd hS_bdd hε hy

private lemma isBounded_convexHull {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set Y} (hs : Bornology.IsBounded s) : Bornology.IsBounded (convexHull ℝ s) := by
  obtain ⟨R, _, hR⟩ := hs.exists_pos_norm_le
  refine (Metric.isBounded_closedBall (x := (0 : Y)) (r := R)).subset ?_
  refine convexHull_min (fun y hy ↦ ?_) (convex_closedBall (0 : Y) R)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hR y hy

/-- **Separable reduction lemma**: for any Bochner-integrable multifunction `F : Ω → BC(X)` on a
finite measure space with complete `X`, there exist a closed separable subspace `Y ⊆ X` and a
Bochner-integrable multifunction `F_tilde : Ω → BC(Y)` such that a.e. `F_tilde ω ⊆ F ω` and
`diam (F_tilde ω) = diam (F ω)`. -/
theorem exists_separable_subspace_multifunction {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : Ω → ClosedBoundedConvex X} (hF : IsBochnerIntegrable F μ) :
    ∃ (Y : Submodule ℝ X) (F_tilde : Ω → ClosedBoundedConvex Y),
      IsClosed (Y : Set X) ∧ TopologicalSpace.SeparableSpace Y ∧
      IsBochnerIntegrable F_tilde μ ∧
      (∀ᵐ ω ∂μ, (F_tilde ω).map Y.subtypeL ≤ F ω ∧
        Y.subtypeL '' (F_tilde ω : Set Y) ⊆ (F ω : Set X) ∧
        Metric.diam (F_tilde ω : Set Y) = Metric.diam (F ω : Set X)) := by
  classical
  obtain ⟨F_seq, hF_simp, hF_bound, hF_ae, _⟩ :=
    hF.exists_simple_approx_tendsto_bochnerIntegral
  let S_all : Set (ClosedBoundedConvex X) :=
    insert (0 : ClosedBoundedConvex X) (⋃ n : ℕ, Set.range (F_seq n))
  have hS_cnt : S_all.Countable :=
    (Set.countable_iUnion fun n ↦
      ((isSimpleMultifunction_iff_finite_range (F_seq n)).mp (hF_simp n)).1.countable).insert 0
  have hS_ne : S_all.Nonempty := ⟨0, Set.mem_insert 0 _⟩
  obtain ⟨U_idx, hU_range⟩ := hS_cnt.exists_eq_range hS_ne
  have hidx_ex : ∀ A : ClosedBoundedConvex X, ∃ k : ℕ,
      A ∈ S_all → U_idx k = A := fun A ↦ by
    by_cases hA : A ∈ S_all
    · rw [hU_range] at hA
      obtain ⟨k, hk⟩ := hA
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨0, fun h ↦ absurd h hA⟩
  let idx : ClosedBoundedConvex X → ℕ := fun A ↦ (hidx_ex A).choose
  have hidx_eq : ∀ n ω, U_idx (idx (F_seq n ω)) = F_seq n ω := fun n ω ↦
    (hidx_ex (F_seq n ω)).choose_spec
      (Set.mem_insert_of_mem 0 (Set.mem_iUnion.mpr ⟨n, Set.mem_range_self ω⟩))
  have hA_diam : ∀ k : ℕ, ∃ A : Set X,
      A ⊆ (U_idx k : Set X) ∧ A.Countable ∧ A.Nonempty ∧
      Metric.diam A = Metric.diam (U_idx k : Set X) :=
    fun k ↦ exists_countable_subset_diam_eq (U_idx k).nonempty (U_idx k).isBounded
  choose A_seq hAU hA_cnt hA_ne hA_diam_eq using hA_diam
  obtain ⟨A_tilde, hAt_prop, hAt_dist⟩ := exists_countable_hausdorffDist_le_family
    (fun k ↦ (U_idx k).nonempty) (fun k ↦ (U_idx k).isBounded) hAU hA_cnt
  let Y : Submodule ℝ X := (Submodule.span ℝ (⋃ k : ℕ, A_tilde k)).topologicalClosure
  have hY_closed : IsClosed (Y : Set X) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace Y := hY_closed.completeSpace_coe
  have hY_sep : TopologicalSpace.SeparableSpace Y := by
    have hs_cnt : (⋃ k : ℕ, A_tilde k).Countable :=
      Set.countable_iUnion fun k ↦ (hAt_prop k).2.2.1
    have hY_isSep : TopologicalSpace.IsSeparable (Y : Set X) := by
      rw [Submodule.topologicalClosure_coe]
      exact (hs_cnt.isSeparable.span (R := ℝ)).closure
    exact hY_isSep.separableSpace
  have hY_iso : Isometry Y.subtypeL := fun _ _ ↦ rfl
  let B_seq : ℕ → Set Y := fun k ↦ Y.subtypeL ⁻¹' A_tilde k
  have hB_img : ∀ k, Y.subtypeL '' B_seq k = A_tilde k := fun k ↦ by
    ext x
    simp only [B_seq, Set.mem_image, Set.mem_preimage]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · have hxY : x ∈ Y := Submodule.le_topologicalClosure _
        (Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, hx⟩))
      exact ⟨⟨x, hxY⟩, hx, rfl⟩
  have hB_ne : ∀ k, (B_seq k).Nonempty := fun k ↦ by
    obtain ⟨x, hx⟩ := (hAt_prop k).2.2.2
    have hxY : x ∈ Y := Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, hx⟩))
    exact ⟨⟨x, hxY⟩, hx⟩
  have hB_sub_U : ∀ k, B_seq k ⊆ Y.subtypeL ⁻¹' (U_idx k : Set X) := fun k y hy ↦
    (hAt_prop k).2.1 hy
  have hB_bdd : ∀ k, Bornology.IsBounded (B_seq k) := fun k ↦ by
    obtain ⟨M, _, hM⟩ := (U_idx k).isBounded.exists_pos_norm_le
    refine (Metric.isBounded_closedBall (x := (0 : Y)) (r := M)).subset fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM (Y.subtypeL y) (hB_sub_U k hy)
  let C : ℕ → ClosedBoundedConvex Y := fun k ↦
    ClosedBoundedConvex.ofBoundedConvex (convexHull ℝ (B_seq k))
      (convex_convexHull ℝ (B_seq k)) (isBounded_convexHull (hB_bdd k))
      (hB_ne k).convexHull
  have hC_sub : ∀ k, Y.subtypeL '' (C k : Set Y) ⊆ (U_idx k : Set X) := by
    intro k
    have hpre_conv : Convex ℝ (Y.subtypeL ⁻¹' (U_idx k : Set X)) :=
      (U_idx k).convex.linear_preimage Y.subtypeL.toLinearMap
    have hpre_closed : IsClosed (Y.subtypeL ⁻¹' (U_idx k : Set X)) :=
      (U_idx k).isClosed.preimage Y.subtypeL.continuous
    have hC_pre : (C k : Set Y) ⊆ Y.subtypeL ⁻¹' (U_idx k : Set X) := by
      rw [ClosedBoundedConvex.coe_ofBoundedConvex]
      exact closure_minimal (convexHull_min (hB_sub_U k) hpre_conv) hpre_closed
    rintro _ ⟨y, hy, rfl⟩
    exact hC_pre hy
  have hC_map_le : ∀ k, (C k).map Y.subtypeL ≤ U_idx k := fun k ↦ by
    change ((C k).map Y.subtypeL : Set X) ⊆ (U_idx k : Set X)
    rw [ClosedBoundedConvex.coe_map]
    exact closure_minimal (hC_sub k) (U_idx k).isClosed
  have hC_diam : ∀ k, Metric.diam (C k : Set Y) = Metric.diam (U_idx k : Set X) := fun k ↦ by
    have hsub1 : A_tilde k ⊆ Y.subtypeL '' (C k : Set Y) := by
      rw [← hB_img k]
      exact Set.image_mono ((subset_convexHull ℝ (B_seq k)).trans
        (ClosedBoundedConvex.subset_ofBoundedConvex _ _ _ _))
    have h_eq1 : Metric.diam (Y.subtypeL '' (C k : Set Y)) = Metric.diam (C k : Set Y) :=
      hY_iso.diam_image (C k : Set Y)
    have h_bdd_img : Bornology.IsBounded (Y.subtypeL '' (C k : Set Y)) :=
      (U_idx k).isBounded.subset (hC_sub k)
    refine le_antisymm ?_ ?_
    · rw [← h_eq1]
      exact Metric.diam_mono (hC_sub k) (U_idx k).isBounded
    · rw [← hA_diam_eq k]
      exact (Metric.diam_mono (hAt_prop k).1 (h_bdd_img.subset hsub1)).trans
        ((Metric.diam_mono hsub1 h_bdd_img).trans_eq h_eq1)
  have hC_dist : ∀ k j, dist (C k) (C j) ≤ dist (U_idx k) (U_idx j) := fun k j ↦ by
    dsimp only [C]
    rw [ClosedBoundedConvex.dist_ofBoundedConvex]
    refine (hausdorffDist_convexHull_le (hB_ne k) (hB_ne j) (hB_bdd k) (hB_bdd j)).trans ?_
    rw [← Metric.hausdorffDist_image hY_iso, hB_img k, hB_img j,
      ← ClosedBoundedConvex.hausdorffDist_coe]
    exact hAt_dist k j
  have hC_norm : ∀ k, ClosedBoundedConvex.normSet (C k : Set Y) ≤
      ClosedBoundedConvex.normSet (U_idx k : Set X) := fun k ↦ by
    rw [ClosedBoundedConvex.normSet_le_iff (C k).nonempty (C k).isBounded]
    intro y hy
    change ‖Y.subtypeL y‖ ≤ ClosedBoundedConvex.normSet (U_idx k : Set X)
    exact ClosedBoundedConvex.norm_le_normSet (U_idx k).isBounded (hC_sub k ⟨y, hy, rfl⟩)
  let G_seq : ℕ → Ω → ClosedBoundedConvex Y := fun n ω ↦ C (idx (F_seq n ω))
  have hG_simp : ∀ n, IsSimpleMultifunction (G_seq n) := fun n ↦ by
    rw [isSimpleMultifunction_iff_finite_range]
    obtain ⟨hfin_n, hmeas_n⟩ := (isSimpleMultifunction_iff_finite_range (F_seq n)).mp (hF_simp n)
    refine ⟨(hfin_n.image (fun U ↦ C (idx U))).subset ?_, fun W ↦ ?_⟩
    · rintro _ ⟨ω, rfl⟩
      exact ⟨F_seq n ω, ⟨ω, rfl⟩, rfl⟩
    · let S_W : Set (ClosedBoundedConvex X) := {U ∈ Set.range (F_seq n) | C (idx U) = W}
      have hSW_fin : S_W.Finite := hfin_n.subset fun _ h ↦ h.1
      have hpre : G_seq n ⁻¹' {W} = ⋃ U ∈ S_W, F_seq n ⁻¹' {U} := by
        ext ω
        simp only [G_seq, S_W, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
          Set.mem_range]
        exact ⟨fun hW ↦ ⟨F_seq n ω, ⟨⟨ω, rfl⟩, hW⟩, rfl⟩,
          fun ⟨U, ⟨_, hUW⟩, hFU⟩ ↦ by rw [hFU, hUW]⟩
      rw [hpre]
      exact hSW_fin.measurableSet_biUnion fun U _ ↦ hmeas_n U
  let F_tilde : Ω → ClosedBoundedConvex Y := fun ω ↦ limUnder atTop (fun n ↦ G_seq n ω)
  have hG_tendsto_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ G_seq n ω) atTop (𝓝 (F_tilde ω)) := by
    filter_upwards [hF_ae] with ω hω
    have hCau_F : CauchySeq (fun n ↦ F_seq n ω) := hω.cauchySeq
    have hCau_G : CauchySeq (fun n ↦ G_seq n ω) := by
      rw [Metric.cauchySeq_iff] at hCau_F ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hCau_F ε hε
      refine ⟨N, fun n hn m hm ↦ ?_⟩
      have hd := hC_dist (idx (F_seq n ω)) (idx (F_seq m ω))
      rw [hidx_eq n ω, hidx_eq m ω] at hd
      exact hd.trans_lt (hN n hn m hm)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCau_G
    exact tendsto_nhds_limUnder ⟨L, hL⟩
  have hFt_norm_ae : ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (F_tilde ω : Set Y) ≤
      2 * ClosedBoundedConvex.normSet (F ω : Set X) := by
    filter_upwards [hG_tendsto_ae] with ω hω
    have hcont : Continuous fun A : ClosedBoundedConvex Y ↦
        ClosedBoundedConvex.normSet (A : Set Y) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun A B ↦ by
        simpa [Real.dist_eq] using ClosedBoundedConvex.abs_normSet_sub_le_dist A B).continuous
    refine le_of_tendsto_of_tendsto' (hcont.continuousAt.tendsto.comp hω) tendsto_const_nhds
      fun n ↦ ?_
    have h1 := hC_norm (idx (F_seq n ω))
    rw [hidx_eq n ω] at h1
    exact h1.trans (hF_bound n ω)
  have hInt_Ft : IsBochnerIntegrable F_tilde μ := by
    rw [isBochnerIntegrable_iff_exists_simple_approx]
    refine ⟨⟨fun ω ↦ 2 * ClosedBoundedConvex.normSet (F ω : Set X), ?_, hFt_norm_ae⟩,
      ⟨G_seq, hG_simp, hG_tendsto_ae⟩⟩
    simpa only [norm_radstromEmb] using hF.integrable.norm.const_mul 2
  refine ⟨Y, F_tilde, hY_closed, hY_sep, hInt_Ft, ?_⟩
  filter_upwards [hF_ae, hG_tendsto_ae] with ω hωF hωG
  have hmap_le : (F_tilde ω).map Y.subtypeL ≤ F ω := by
    rw [le_iff_radstromEmb_le]
    intro xStar
    have hcont_eval : Continuous fun A : ClosedBoundedConvex X ↦ radstromEmb A xStar :=
      (BoundedContinuousFunction.evalCLM ℝ xStar).continuous.comp isometry_radstromEmb.continuous
    have hlimL : Tendsto (fun n ↦ radstromEmb ((G_seq n ω).map Y.subtypeL) xStar) atTop
        (𝓝 (radstromEmb ((F_tilde ω).map Y.subtypeL) xStar)) :=
      (hcont_eval.comp (ClosedBoundedConvex.lipschitzWith_map Y.subtypeL).continuous).continuousAt
        |>.tendsto.comp hωG
    have hlimR : Tendsto (fun n ↦ radstromEmb (F_seq n ω) xStar) atTop
        (𝓝 (radstromEmb (F ω) xStar)) :=
      hcont_eval.continuousAt.tendsto.comp hωF
    refine le_of_tendsto_of_tendsto' hlimL hlimR fun n ↦ ?_
    exact (le_iff_radstromEmb_le.mp
      (by simpa only [G_seq, hidx_eq n ω] using hC_map_le (idx (F_seq n ω)))) xStar
  have hsub : Y.subtypeL '' (F_tilde ω : Set Y) ⊆ (F ω : Set X) := by
    intro x hx
    have hmem : x ∈ ((F_tilde ω).map Y.subtypeL : Set X) := by
      rw [ClosedBoundedConvex.coe_map]
      exact subset_closure hx
    exact hmap_le hmem
  have hdiam : Metric.diam (F_tilde ω : Set Y) = Metric.diam (F ω : Set X) := by
    have hcont_Y : Continuous fun A : ClosedBoundedConvex Y ↦ Metric.diam (A : Set Y) :=
      (LipschitzWith.of_dist_le_mul (K := 2) fun A B ↦ by
        simpa [Real.dist_eq] using
          ClosedBoundedConvex.abs_diam_sub_le_two_mul_dist A B).continuous
    have hcont_X : Continuous fun A : ClosedBoundedConvex X ↦ Metric.diam (A : Set X) :=
      (LipschitzWith.of_dist_le_mul (K := 2) fun A B ↦ by
        simpa [Real.dist_eq] using
          ClosedBoundedConvex.abs_diam_sub_le_two_mul_dist A B).continuous
    have hlimY : Tendsto (fun n ↦ Metric.diam (G_seq n ω : Set Y)) atTop
        (𝓝 (Metric.diam (F_tilde ω : Set Y))) :=
      hcont_Y.continuousAt.tendsto.comp hωG
    have hlimX : Tendsto (fun n ↦ Metric.diam (F_seq n ω : Set X)) atTop
        (𝓝 (Metric.diam (F ω : Set X))) :=
      hcont_X.continuousAt.tendsto.comp hωF
    have heq_seq : (fun n ↦ Metric.diam (G_seq n ω : Set Y)) =
        fun n ↦ Metric.diam (F_seq n ω : Set X) := funext fun n ↦ by
      dsimp only [G_seq]
      rw [hC_diam (idx (F_seq n ω)), hidx_eq n ω]
    rw [heq_seq] at hlimY
    exact tendsto_nhds_unique hlimY hlimX
  exact ⟨hmap_le, hsub, hdiam⟩

end SeparableReduction

/-! ### 3. Countable Total Dual Subsets and Zero-Expectation Singleton Theorem -/

section ZeroExpectationSingleton

/-- A subset `W` of the continuous dual `StrongDual ℝ X` is *total* if it separates nonzero
vectors from `0`: for every `x ≠ 0`, there exists `f ∈ W` with `f x ≠ 0`. -/
def IsTotalDual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Set (StrongDual ℝ X)) : Prop :=
  ∀ x : X, x ≠ 0 → ∃ f ∈ W, f x ≠ 0

/-- Definitional unfolding of `IsTotalDual`. -/
theorem isTotalDual_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Set (StrongDual ℝ X)) :
    IsTotalDual W = ∀ x : X, x ≠ 0 → ∃ f ∈ W, f x ≠ 0 := by rfl

/-- Characterization of `IsTotalDual`. -/
@[simp]
theorem isTotalDual_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W : Set (StrongDual ℝ X)} :
    IsTotalDual W ↔ ∀ x : X, x ≠ 0 → ∃ f ∈ W, f x ≠ 0 := by rfl

/-- Every separable real normed space admits a countable sequence of continuous linear functionals
of norm `≤ 1` that is total on `Y`. -/
theorem exists_countable_total_dual_seq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace.SeparableSpace Y] :
    ∃ u : ℕ → StrongDual ℝ Y, (∀ n, ‖u n‖ ≤ 1) ∧ ∀ y : Y, y ≠ 0 → ∃ n, u n y ≠ 0 := by
  classical
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense Y
  have hD_ne : D.Nonempty := by
    rw [← closure_nonempty_iff, hD_dense.closure_eq]
    exact Set.univ_nonempty
  obtain ⟨s, hD_eq⟩ := hD_cnt.exists_eq_range hD_ne
  have hdual : ∀ n : ℕ, ∃ f : StrongDual ℝ Y, ‖f‖ ≤ 1 ∧ f (s n) = ‖s n‖ :=
    fun n ↦ exists_dual_vector'' ℝ (s n)
  choose u hu_norm hu_val using hdual
  refine ⟨u, hu_norm, fun y hy ↦ ?_⟩
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨d, hdD, hdy⟩ := Metric.mem_closure_iff.mp (hD_dense.closure_eq ▸ Set.mem_univ y)
    (‖y‖ / 2) (half_pos hy_pos)
  rw [hD_eq, Set.mem_range] at hdD
  obtain ⟨n, rfl⟩ := hdD
  rw [dist_eq_norm] at hdy
  have h_sn_ge : ‖y‖ - ‖y - s n‖ ≤ ‖s n‖ := by
    rw [sub_le_iff_le_add]
    calc
      ‖y‖ = ‖(y - s n) + s n‖ := by abel_nf
      _ ≤ ‖y - s n‖ + ‖s n‖ := norm_add_le _ _
      _ = ‖s n‖ + ‖y - s n‖ := add_comm _ _
  have h_diff : u n (s n) - u n y ≤ ‖y - s n‖ := by
    rw [← map_sub]
    calc
      u n (s n - y) ≤ ‖u n (s n - y)‖ := Real.le_norm_self _
      _ ≤ ‖u n‖ * ‖s n - y‖ := (u n).le_opNorm _
      _ = ‖u n‖ * ‖y - s n‖ := by rw [norm_sub_rev]
      _ ≤ 1 * ‖y - s n‖ := mul_le_mul_of_nonneg_right (hu_norm n) (norm_nonneg _)
      _ = ‖y - s n‖ := one_mul _
  refine ⟨n, ?_⟩
  have hpos : 0 < u n y := by linarith [hu_val n]
  exact hpos.ne'

/-- Every separable real normed space admits a countable total subset of `StrongDual ℝ Y` inside
the dual closed unit ball. -/
theorem exists_countable_isTotalDual {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace.SeparableSpace Y] :
    ∃ W : Set (StrongDual ℝ Y), W.Countable ∧ (∀ f ∈ W, ‖f‖ ≤ 1) ∧ IsTotalDual W := by
  obtain ⟨u, hu_norm, hu_tot⟩ := exists_countable_total_dual_seq (Y := Y)
  refine ⟨Set.range u, Set.countable_range u, ?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hu_norm n
  · obtain ⟨n, hn⟩ := hu_tot y hy
    exact ⟨u n, Set.mem_range_self n, hn⟩

private lemma integrable_supportFun_and_integral_eq_zero {Ω Y : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Ω → ClosedBoundedConvex Y} (hF : IsBochnerIntegrable F μ)
    (h0 : bochnerIntegral F μ = 0) (f : StrongDual ℝ Y) :
    Integrable (fun ω ↦ (F ω).supportFun f) μ ∧ ∫ ω, (F ω).supportFun f ∂μ = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simpa only [ClosedBoundedConvex.supportFun_zero_right] using
      ⟨integrable_zero Ω ℝ μ, integral_zero Ω ℝ⟩
  · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let g : Metric.sphere (0 : StrongDual ℝ Y) 1 :=
      ⟨‖f‖⁻¹ • f, ClosedBoundedConvex.mem_sphere_inv_norm_smul hf⟩
    have h_eq : (fun ω ↦ (F ω).supportFun f) = fun ω ↦ ‖f‖ * radstromEmb (F ω) g := by
      ext ω
      rw [radstromEmb_apply_eq_supportFun]
      have hf_eq : f = ‖f‖ • g.1 := by simp [g, smul_smul, mul_inv_cancel₀ hfn.ne']
      conv_lhs => rw [hf_eq, (F ω).supportFun_smul_of_nonneg g.1 hfn.le]
    have hg := hF.integral_radstromEmb_apply g
    rw [h0, radstromEmb_zero, FunLike.coe_zero, Pi.zero_apply] at hg
    rw [h_eq]
    exact ⟨hg.1.const_mul ‖f‖, by rw [integral_const_mul, hg.2, mul_zero]⟩

/-- **Zero-expectation singleton theorem (separable case)**: if `Y` is separable and
`F : Ω → BC(Y)` is Bochner integrable with `bochnerIntegral F μ = 0`, then `F ω` is a subsingleton
(hence a singleton) for `μ`-almost all `ω`. -/
theorem ae_subsingleton_of_bochnerIntegral_eq_zero_of_separableSpace {Ω Y : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace.SeparableSpace Y] {F : Ω → ClosedBoundedConvex Y}
    (hF : IsBochnerIntegrable F μ) (h0 : bochnerIntegral F μ = 0) :
    ∀ᵐ ω ∂μ, (F ω : Set Y).Subsingleton := by
  obtain ⟨u, _, hu_tot⟩ := exists_countable_total_dual_seq (Y := Y)
  have h_ae_n : ∀ n : ℕ,
      ∀ᵐ ω ∂μ, (F ω).supportFun (u n) + (F ω).supportFun (-u n) = 0 := by
    intro n
    have hpos := integrable_supportFun_and_integral_eq_zero hF h0 (u n)
    have hneg := integrable_supportFun_and_integral_eq_zero hF h0 (-u n)
    have h_nonneg : (0 : Ω → ℝ) ≤ fun ω ↦ (F ω).supportFun (u n) + (F ω).supportFun (-u n) :=
      fun ω ↦ by
        obtain ⟨y, hy⟩ := (F ω).nonempty
        have h1 : u n y ≤ (F ω).supportFun (u n) := (F ω).apply_le_supportFun (u n) hy
        have h2 : (-u n) y ≤ (F ω).supportFun (-u n) := (F ω).apply_le_supportFun (-u n) hy
        rw [neg_apply] at h2
        change 0 ≤ (F ω).supportFun (u n) + (F ω).supportFun (-u n)
        linarith
    have h_int : Integrable (fun ω ↦ (F ω).supportFun (u n) + (F ω).supportFun (-u n)) μ :=
      hpos.1.add hneg.1
    have h_zero : ∫ ω, ((F ω).supportFun (u n) + (F ω).supportFun (-u n)) ∂μ = 0 := by
      rw [integral_add hpos.1 hneg.1, hpos.2, hneg.2, add_zero]
    exact (integral_eq_zero_iff_of_nonneg h_nonneg h_int).mp h_zero
  filter_upwards [ae_all_iff.mpr h_ae_n] with ω hω y₁ hy₁ y₂ hy₂
  by_contra hne
  obtain ⟨n, hn⟩ := hu_tot (y₁ - y₂) (sub_ne_zero.mpr hne)
  have h1 : u n y₁ ≤ (F ω).supportFun (u n) := (F ω).apply_le_supportFun (u n) hy₁
  have h2 : (-u n) y₂ ≤ (F ω).supportFun (-u n) := (F ω).apply_le_supportFun (-u n) hy₂
  have h3 : u n y₂ ≤ (F ω).supportFun (u n) := (F ω).apply_le_supportFun (u n) hy₂
  have h4 : (-u n) y₁ ≤ (F ω).supportFun (-u n) := (F ω).apply_le_supportFun (-u n) hy₁
  rw [neg_apply] at h2 h4
  have hsum := hω n
  have hle : u n y₁ - u n y₂ ≤ 0 := by linarith
  have hge : u n y₂ - u n y₁ ≤ 0 := by linarith
  rw [map_sub] at hn
  exact hn (by linarith)

/-- **Zero-expectation singleton theorem (diameter form)**: in any Banach space `X`, if
`F : Ω → BC(X)` is Bochner integrable on a finite measure space with `bochnerIntegral F μ = 0`,
then `Metric.diam (F ω : Set X) = 0` for `μ`-almost all `ω`. -/
theorem ae_diam_eq_zero_of_bochnerIntegral_eq_zero {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : Ω → ClosedBoundedConvex X} (hF : IsBochnerIntegrable F μ)
    (h0 : bochnerIntegral F μ = 0) :
    ∀ᵐ ω ∂μ, Metric.diam (F ω : Set X) = 0 := by
  obtain ⟨Y, F_tilde, hY_closed, hY_sep, hFt_int, hFt_ae⟩ :=
    exists_separable_subspace_multifunction hF
  have hmono : (bochnerIntegral F_tilde μ).map Y.subtypeL ≤ bochnerIntegral F μ := by
    rw [← bochnerIntegral_map Y.subtypeL hFt_int]
    exact bochnerIntegral_mono (hFt_int.map Y.subtypeL) hF (hFt_ae.mono fun _ h ↦ h.1)
  rw [h0] at hmono
  have hFt0 : bochnerIntegral F_tilde μ = 0 := by
    refine ClosedBoundedConvex.ext (Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun y hy ↦ ?_⟩)
    · obtain ⟨y₀, hy₀⟩ := (bochnerIntegral F_tilde μ).nonempty
      have hy₀_zero : Y.subtypeL y₀ = 0 := by
        have hmem : Y.subtypeL y₀ ∈ ((bochnerIntegral F_tilde μ).map Y.subtypeL : Set X) := by
          rw [ClosedBoundedConvex.coe_map]
          exact subset_closure ⟨y₀, hy₀, rfl⟩
        exact Set.mem_singleton_iff.mp (hmono hmem)
      have hy₀_eq : y₀ = 0 := Subtype.ext hy₀_zero
      rwa [← hy₀_eq]
    · have hmem : Y.subtypeL y ∈ ((bochnerIntegral F_tilde μ).map Y.subtypeL : Set X) := by
        rw [ClosedBoundedConvex.coe_map]
        exact subset_closure ⟨y, hy, rfl⟩
      exact Subtype.ext (Set.mem_singleton_iff.mp (hmono hmem))
  have hFt_sub := ae_subsingleton_of_bochnerIntegral_eq_zero_of_separableSpace hFt_int hFt0
  filter_upwards [hFt_ae, hFt_sub] with ω hω_red hω_sub
  rw [← hω_red.2.2]
  exact Metric.diam_subsingleton hω_sub

/-- **Zero-expectation singleton theorem**: in any Banach space `X`, if `F : Ω → BC(X)` is
Bochner integrable on a finite measure space with `bochnerIntegral F μ = 0`, then `(F ω : Set X)`
is a subsingleton for `μ`-almost all `ω`. -/
theorem ae_subsingleton_of_bochnerIntegral_eq_zero {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : Ω → ClosedBoundedConvex X} (hF : IsBochnerIntegrable F μ)
    (h0 : bochnerIntegral F μ = 0) :
    ∀ᵐ ω ∂μ, (F ω : Set X).Subsingleton := by
  filter_upwards [ae_diam_eq_zero_of_bochnerIntegral_eq_zero hF h0] with ω hω x hx y hy
  have hdist : dist x y ≤ Metric.diam (F ω : Set X) :=
    Metric.dist_le_diam_of_mem (F ω).isBounded hx hy
  rw [hω] at hdist
  exact dist_le_zero.mp hdist

/-- **Zero-expectation singleton theorem (singleton equality form)**: in any Banach space `X`, if
`F : Ω → BC(X)` is Bochner integrable on a finite measure space with `bochnerIntegral F μ = 0`,
then for `μ`-almost all `ω`, `F ω = ClosedBoundedConvex.singleton x` for some `x : X`. -/
theorem ae_exists_eq_singleton_of_bochnerIntegral_eq_zero {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : Ω → ClosedBoundedConvex X} (hF : IsBochnerIntegrable F μ)
    (h0 : bochnerIntegral F μ = 0) :
    ∀ᵐ ω ∂μ, ∃ x : X, F ω = ClosedBoundedConvex.singleton x := by
  filter_upwards [ae_subsingleton_of_bochnerIntegral_eq_zero hF h0] with ω hω
  obtain ⟨x, hx⟩ := (F ω).nonempty
  refine ⟨x, ClosedBoundedConvex.ext ?_⟩
  rw [ClosedBoundedConvex.coe_singleton]
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ hω hy hx⟩

/-- `HasBochnerIntegral F 0 μ` version of `ae_subsingleton_of_bochnerIntegral_eq_zero`. -/
theorem ae_subsingleton_of_hasBochnerIntegral_zero {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : Ω → ClosedBoundedConvex X} (hF : HasBochnerIntegral F 0 μ) :
    ∀ᵐ ω ∂μ, (F ω : Set X).Subsingleton :=
  ae_subsingleton_of_bochnerIntegral_eq_zero (isBochnerIntegrable_iff.mpr ⟨0, hF⟩)
    hF.bochnerIntegral_eq

/-- `HasBochnerIntegral F 0 μ` version of `ae_exists_eq_singleton_of_bochnerIntegral_eq_zero`. -/
theorem ae_exists_eq_singleton_of_hasBochnerIntegral_zero {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : Ω → ClosedBoundedConvex X} (hF : HasBochnerIntegral F 0 μ) :
    ∀ᵐ ω ∂μ, ∃ x : X, F ω = ClosedBoundedConvex.singleton x :=
  ae_exists_eq_singleton_of_bochnerIntegral_eq_zero (isBochnerIntegrable_iff.mpr ⟨0, hF⟩)
    hF.bochnerIntegral_eq

end ZeroExpectationSingleton

/-! ### 4. Borel-Measurable Singleton-Extractor API -/

section SingletonExtractor

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Extract the unique element of `A : ClosedBoundedConvex X` when `Metric.diam (A : Set X) = 0`,
and return `0` otherwise. -/
noncomputable def singletonPoint (A : ClosedBoundedConvex X) : X := by
  classical exact if Metric.diam (A : Set X) = 0 then A.nonempty.some else 0

/-- Definitional unfolding of `singletonPoint`. -/
theorem singletonPoint_def (A : ClosedBoundedConvex X) :
    singletonPoint A =
      (by classical exact if Metric.diam (A : Set X) = 0 then A.nonempty.some else 0) := by
  rfl

/-- When `Metric.diam (A : Set X) = 0`, `singletonPoint A` belongs to `A`. -/
theorem singletonPoint_mem_of_diam_eq_zero {A : ClosedBoundedConvex X}
    (h : Metric.diam (A : Set X) = 0) : singletonPoint A ∈ A := by
  classical
  simp only [singletonPoint_def, h, ↓reduceIte]
  exact A.nonempty.some_mem

/-- When `Metric.diam (A : Set X) = 0`, every point of `A` equals `singletonPoint A`. -/
theorem eq_singletonPoint_of_diam_eq_zero {A : ClosedBoundedConvex X}
    (h : Metric.diam (A : Set X) = 0) {x : X} (hx : x ∈ A) : x = singletonPoint A := by
  have hd : dist x (singletonPoint A) ≤ Metric.diam (A : Set X) :=
    Metric.dist_le_diam_of_mem A.isBounded hx (singletonPoint_mem_of_diam_eq_zero h)
  rw [h] at hd
  exact dist_le_zero.mp hd

/-- Evaluating `singletonPoint` on `ClosedBoundedConvex.singleton x` recovers `x`. -/
@[simp]
theorem singletonPoint_singleton (x : X) :
    singletonPoint (ClosedBoundedConvex.singleton x) = x := by
  have h0 :
      Metric.diam ((ClosedBoundedConvex.singleton x : ClosedBoundedConvex X) : Set X) = 0 := by
    rw [ClosedBoundedConvex.coe_singleton, Metric.diam_singleton]
  have hmem := singletonPoint_mem_of_diam_eq_zero h0
  rwa [ClosedBoundedConvex.mem_singleton] at hmem

/-- Evaluating `singletonPoint` on `0 : ClosedBoundedConvex X` returns `0`. -/
@[simp]
theorem singletonPoint_zero : singletonPoint (0 : ClosedBoundedConvex X) = 0 := by
  rw [← ClosedBoundedConvex.singleton_zero, singletonPoint_singleton]

/-- When `Metric.diam (A : Set X) = 0`, `A` equals
`ClosedBoundedConvex.singleton (singletonPoint A)`. -/
theorem singleton_singletonPoint_of_diam_eq_zero {A : ClosedBoundedConvex X}
    (h : Metric.diam (A : Set X) = 0) :
    ClosedBoundedConvex.singleton (singletonPoint A) = A := by
  refine ClosedBoundedConvex.ext ?_
  rw [ClosedBoundedConvex.coe_singleton]
  exact (Set.eq_singleton_iff_unique_mem.mpr
    ⟨singletonPoint_mem_of_diam_eq_zero h,
      fun _ hx ↦ eq_singletonPoint_of_diam_eq_zero h hx⟩).symm

/-- Off `{A | Metric.diam (A : Set X) = 0}`, `singletonPoint` returns `0`. -/
theorem singletonPoint_of_diam_ne_zero {A : ClosedBoundedConvex X}
    (h : Metric.diam (A : Set X) ≠ 0) : singletonPoint A = 0 := by
  classical simp only [singletonPoint_def, h, ↓reduceIte]

/-- Unconditional norm bound `‖singletonPoint A‖ ≤ ClosedBoundedConvex.normSet (A : Set X)`. -/
theorem norm_singletonPoint_le (A : ClosedBoundedConvex X) :
    ‖singletonPoint A‖ ≤ ClosedBoundedConvex.normSet (A : Set X) := by
  by_cases h : Metric.diam (A : Set X) = 0
  · exact ClosedBoundedConvex.norm_le_normSet A.isBounded (singletonPoint_mem_of_diam_eq_zero h)
  · rw [singletonPoint_of_diam_ne_zero h, norm_zero]
    exact ClosedBoundedConvex.normSet_nonneg A.nonempty A.isBounded

/-- On `{A | Metric.diam (A : Set X) = 0}`, `singletonPoint` is an isometry. -/
theorem dist_singletonPoint_eq_of_diam_eq_zero {A B : ClosedBoundedConvex X}
    (hA : Metric.diam (A : Set X) = 0) (hB : Metric.diam (B : Set X) = 0) :
    dist (singletonPoint A) (singletonPoint B) = dist A B := by
  rw [← ClosedBoundedConvex.dist_singleton, singleton_singletonPoint_of_diam_eq_zero hA,
    singleton_singletonPoint_of_diam_eq_zero hB]

/-- The set of diameter-zero elements in `ClosedBoundedConvex X` is closed. -/
theorem isClosed_setOf_diam_eq_zero :
    IsClosed {A : ClosedBoundedConvex X | Metric.diam (A : Set X) = 0} := by
  have hcont : Continuous fun A : ClosedBoundedConvex X ↦ Metric.diam (A : Set X) :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun A B ↦ by
      simpa [Real.dist_eq] using ClosedBoundedConvex.abs_diam_sub_le_two_mul_dist A B).continuous
  exact isClosed_singleton.preimage hcont

/-- `singletonPoint` is continuous (in fact isometric) on `{A | Metric.diam (A : Set X) = 0}`. -/
theorem continuousOn_singletonPoint_setOf_diam_eq_zero :
    ContinuousOn singletonPoint {A : ClosedBoundedConvex X | Metric.diam (A : Set X) = 0} := by
  have hlip : LipschitzOnWith 1 (singletonPoint (X := X))
      {A : ClosedBoundedConvex X | Metric.diam (A : Set X) = 0} := by
    intro A hA B hB
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist,
      dist_singletonPoint_eq_of_diam_eq_zero hA hB]
  exact hlip.continuousOn

/-- `singletonPoint` is Hausdorff-Borel measurable on `ClosedBoundedConvex X` without
separability assumptions on `X`. -/
theorem measurable_singletonPoint [MeasurableSpace X] [BorelSpace X] :
    @Measurable (ClosedBoundedConvex X) X (borel (ClosedBoundedConvex X)) _ singletonPoint := by
  classical
  let _ : MeasurableSpace (ClosedBoundedConvex X) := borel (ClosedBoundedConvex X)
  have : BorelSpace (ClosedBoundedConvex X) := ⟨rfl⟩
  let S : Set (ClosedBoundedConvex X) := {A | Metric.diam (A : Set X) = 0}
  have hS_meas : MeasurableSet S := isClosed_setOf_diam_eq_zero.measurableSet
  have heq : singletonPoint (X := X) = S.piecewise singletonPoint (fun _ ↦ 0) := by
    ext A
    by_cases hA : A ∈ S
    · simp [Set.piecewise, hA]
    · simp [Set.piecewise, hA, singletonPoint_of_diam_ne_zero hA]
  rw [heq]
  exact ContinuousOn.measurable_piecewise continuousOn_singletonPoint_setOf_diam_eq_zero
    continuousOn_const hS_meas

/-- Composing `singletonPoint` with a Bochner-integrable multifunction yields an a.e.-strongly
measurable vector-valued function without separability assumptions on `X`. -/
theorem aestronglyMeasurable_singletonPoint_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace X] [BorelSpace X] {F : Ω → ClosedBoundedConvex X}
    (hF : IsBochnerIntegrable F μ) :
    AEStronglyMeasurable (fun ω ↦ singletonPoint (F ω)) μ := by
  classical
  let _ : MeasurableSpace (ClosedBoundedConvex X) := borel (ClosedBoundedConvex X)
  have : BorelSpace (ClosedBoundedConvex X) := ⟨rfl⟩
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
  have hR_aesm := hF.integrable.aestronglyMeasurable
  let g := hR_aesm.mk (fun ω ↦ radstromEmb (F ω))
  have hg_sm : StronglyMeasurable g := hR_aesm.stronglyMeasurable_mk
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hR_aesm.ae_eq_mk)
  let F₀ : Ω → ClosedBoundedConvex X := fun ω ↦ if ω ∈ N then 0 else F ω
  have hRF₀_eq : (fun ω ↦ radstromEmb (F₀ ω)) = Nᶜ.indicator g := by
    ext ω
    by_cases hω : ω ∈ N
    · simp [F₀, hω]
    · simp [F₀, hω, show radstromEmb (F ω) = g ω from by_contra fun hne ↦ hω (hN_sub hne)]
  have hRF₀_sm : StronglyMeasurable (fun ω ↦ radstromEmb (F₀ ω)) :=
    hRF₀_eq ▸ hg_sm.indicator hN_meas.compl
  have h_meas_F₀ : Measurable F₀ := by
    have h_meas_Z : Measurable (fun ω ↦ radstromEmb (F₀ ω)) := hRF₀_sm.measurable
    change @Measurable Ω (ClosedBoundedConvex X) _ (borel (ClosedBoundedConvex X)) F₀
    rw [borel_closedBoundedConvex_eq_comap_radstromEmb, measurable_iff_comap_le,
      MeasurableSpace.comap_comp]
    exact h_meas_Z.comap_le
  have hF_ae : F =ᵐ[μ] F₀ := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (fun ω hne ↦ by_contra fun hnotN ↦ hne (by simp [F₀, hnotN])) hN_null
  have h_range_sep : TopologicalSpace.IsSeparable (Set.range F₀) := by
    obtain ⟨t, hts, htc, hst⟩ := hRF₀_sm.isSeparable_range.exists_countable_dense_subset
    refine ⟨radstromEmb ⁻¹' t, htc.preimage radstromEmb_injective, fun A hA ↦ ?_⟩
    have him : radstromEmb '' (radstromEmb ⁻¹' t) = t :=
      Set.image_preimage_eq_of_subset (hts.trans (Set.range_comp_subset_range F₀ radstromEmb))
    rw [isometry_radstromEmb.isEmbedding.closure_eq_preimage_closure_image, him]
    obtain ⟨ω, rfl⟩ := hA
    exact hst ⟨ω, rfl⟩
  have h_meas_comp : Measurable (fun ω ↦ singletonPoint (F₀ ω)) :=
    measurable_singletonPoint.comp h_meas_F₀
  have h_im_sep : TopologicalSpace.IsSeparable (Set.range fun ω ↦ singletonPoint (F₀ ω)) := by
    let S₀ : Set (ClosedBoundedConvex X) := Set.range F₀ ∩ {A | Metric.diam (A : Set X) = 0}
    have hS₀_sep : TopologicalSpace.IsSeparable S₀ := h_range_sep.mono Set.inter_subset_left
    have him_sep : TopologicalSpace.IsSeparable (singletonPoint '' S₀ ∪ {0}) :=
      (continuousOn_singletonPoint_setOf_diam_eq_zero.mono Set.inter_subset_right
        |>.isSeparable_image hS₀_sep).union (Set.finite_singleton 0).isSeparable
    refine him_sep.mono ?_
    rintro _ ⟨ω, rfl⟩
    by_cases hω : Metric.diam (F₀ ω : Set X) = 0
    · exact Or.inl ⟨F₀ ω, ⟨⟨ω, rfl⟩, hω⟩, rfl⟩
    · exact Or.inr (singletonPoint_of_diam_ne_zero hω)
  exact aestronglyMeasurable_iff_aemeasurable_separable.mpr
    ⟨(h_meas_comp.aemeasurable.congr (hF_ae.symm.mono fun _ h ↦ congrArg singletonPoint h)),
      Set.range fun ω ↦ singletonPoint (F₀ ω), h_im_sep,
      hF_ae.mono fun ω hω ↦ ⟨ω, congrArg singletonPoint hω.symm⟩⟩

/-- Composing `singletonPoint` with a Bochner-integrable multifunction is Bochner integrable. -/
theorem integrable_singletonPoint_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace X] [BorelSpace X] {F : Ω → ClosedBoundedConvex X}
    (hF : IsBochnerIntegrable F μ) :
    Integrable (fun ω ↦ singletonPoint (F ω)) μ := by
  refine hF.integrable.norm.mono' (aestronglyMeasurable_singletonPoint_comp hF) ?_
  filter_upwards with ω
  rw [norm_radstromEmb]
  exact norm_singletonPoint_le (F ω)

/-- If `F : Ω → BC(X)` is Bochner integrable on a finite measure space with complete `X` and
`bochnerIntegral F μ = 0`, then `∫ ω, singletonPoint (F ω) ∂μ = 0`. -/
theorem integral_singletonPoint_comp_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {F : Ω → ClosedBoundedConvex X} (hF : IsBochnerIntegrable F μ)
    (h0 : bochnerIntegral F μ = 0) :
    ∫ ω, singletonPoint (F ω) ∂μ = 0 := by
  apply ClosedBoundedConvex.singleton_injective
  rw [← bochnerIntegral_singleton (integrable_singletonPoint_comp hF),
    ClosedBoundedConvex.singleton_zero, ← h0]
  refine bochnerIntegral_congr_ae ?_
  filter_upwards [ae_diam_eq_zero_of_bochnerIntegral_eq_zero hF h0] with ω hω
  exact singleton_singletonPoint_of_diam_eq_zero hω

/-- Real scalar dilation commutes with `ClosedBoundedConvex.singleton`. -/
theorem singleton_smul (c : ℝ) (x : X) :
    ClosedBoundedConvex.singleton (c • x) = c • ClosedBoundedConvex.singleton x :=
  ClosedBoundedConvex.ext (by simp)

/-- Finite sums commute with `ClosedBoundedConvex.singleton`. -/
theorem singleton_finset_sum {ι : Type*} (s : Finset ι) (f : ι → X) :
    ClosedBoundedConvex.singleton (∑ i ∈ s, f i) =
      ∑ i ∈ s, ClosedBoundedConvex.singleton (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ClosedBoundedConvex.singleton_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih,
      ClosedBoundedConvex.singleton_add_singleton]

end SingletonExtractor

/-! ### 5. The Reduced Form of SLLN for Random Sets in B-Convex Spaces -/

section ReducedFormSLLN

/-- **Reduced form of SLLN for random sets in $B$-convex Banach spaces**: if $X$ is a $B$-convex
Banach space and $(\Psi_n)$ is an independent sequence of random sets on a probability space with
$E(\Psi_n) = \{0\}$ and uniformly bounded variances $\int_\Omega \|\Psi_n\|^2\, d\mu \le V$, then
$\left\|\frac{1}{n}\sum_{i=1}^n \Psi_i(\omega)\right\| \to 0$ almost surely. -/
theorem reduced_strong_law_ae_of_isBConvex_of_bdd_variance {Ω X : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hB : NormedSpace.IsBConvex X)
    {Ψ : ℕ → Ω → ClosedBoundedConvex X} (hind : IndepRandomSets Ψ μ)
    (hmeas : ∀ n, IsRandomSet (Ψ n))
    (hInt : ∀ n, IsBochnerIntegrable (Ψ n) μ)
    (hmean : ∀ n, bochnerIntegral (Ψ n) μ = 0)
    {V : ℝ} (hLp : ∀ n, MemLp (fun ω ↦ radstromEmb (Ψ n ω)) 2 μ)
    (hbdd : ∀ n, ∫ ω, (ClosedBoundedConvex.normSet (Ψ n ω : Set X)) ^ 2 ∂μ ≤ V) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      ClosedBoundedConvex.normSet
        (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω : ClosedBoundedConvex X) : Set X))
      atTop (𝓝 0) := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let φ : ℕ → Ω → X := fun n ω ↦ singletonPoint (Ψ n ω)
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦
    measurable_singletonPoint.comp ((isRandomSet_iff_measurable_hausdorff (Ψ n)).mp (hmeas n))
  have hφ_ind : iIndepFun φ μ :=
    ((indepRandomSets_iff_iIndepFun_hausdorff Ψ μ).mp hind).comp
      (fun _ ↦ singletonPoint) (fun _ ↦ measurable_singletonPoint)
  have hφ_aesm : ∀ n, AEStronglyMeasurable (φ n) μ := fun n ↦
    aestronglyMeasurable_iff_aemeasurable_separable.mpr
      ⟨(hφ_meas n).aemeasurable,
        (aestronglyMeasurable_iff_aemeasurable_separable.mp
          (aestronglyMeasurable_singletonPoint_comp (hInt n))).2⟩
  have hφ_Lp : ∀ n, MemLp (φ n) 2 μ := fun n ↦
    (hLp n).mono (hφ_aesm n) <| Filter.Eventually.of_forall fun ω ↦ by
      rw [norm_radstromEmb]
      exact norm_singletonPoint_le (Ψ n ω)
  have hφ_mean : ∀ n, ∫ ω, φ n ω ∂μ = 0 :=
    fun n ↦ integral_singletonPoint_comp_eq_zero (hInt n) (hmean n)
  have hφ_bdd : ∀ n, ∫ ω, ‖φ n ω‖ ^ 2 ∂μ ≤ V := fun n ↦ by
    have h1 : Integrable (fun ω ↦ ‖φ n ω‖ ^ 2) μ := (hφ_Lp n).integrable_norm_pow (by norm_num)
    have h2 : Integrable (fun ω ↦ ClosedBoundedConvex.normSet (Ψ n ω : Set X) ^ 2) μ := by
      simpa only [norm_radstromEmb] using (hLp n).integrable_norm_pow (by norm_num)
    exact (integral_mono h1 h2
      fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_singletonPoint_le (Ψ n ω)) 2).trans (hbdd n)
  have h_vec :=
    PaperLib.ProbabilityTheory.strong_law_ae_of_isBConvex_of_bdd_second_moment
      hB hφ_ind hφ_Lp hφ_mean hφ_bdd
  have hae_sing : ∀ᵐ ω ∂μ, ∀ n, ClosedBoundedConvex.singleton (φ n ω) = Ψ n ω := by
    refine ae_all_iff.mpr fun n ↦ ?_
    filter_upwards [ae_diam_eq_zero_of_bochnerIntegral_eq_zero (hInt n) (hmean n)] with ω hω
    exact singleton_singletonPoint_of_diam_eq_zero hω
  filter_upwards [h_vec, hae_sing] with ω hω_tend hω_sing
  have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, φ i ω‖) atTop
      (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hω_tend
  refine hnorm_tend.congr fun n ↦ ?_
  have hsum : (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω =
      ClosedBoundedConvex.singleton ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, φ i ω) := by
    rw [singleton_smul, singleton_finset_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (hω_sing i).symm
  rw [hsum, ClosedBoundedConvex.coe_singleton, normSet_singleton]

universe w u

/-- Every $B$-convex Banach space enjoys the reduced form of the SLLN for random sets. -/
theorem enjoysSetReducedSLLN_of_isBConvex {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hB : NormedSpace.IsBConvex X) : EnjoysSetReducedSLLN.{w, u} X := by
  rw [enjoysSetReducedSLLN_def]
  intro Ω _ P _ Ψ M hind hmeas hint hmean hbdd
  let B : ℝ := max M 0
  have hLp : ∀ n, MemLp (fun ω ↦ radstromEmb (Ψ n ω)) 2 P := fun n ↦
    MemLp.of_bound (hint n).integrable.aestronglyMeasurable B
      (by filter_upwards [hbdd n] with ω hω
          rw [norm_radstromEmb]; exact hω.trans (le_max_left M 0))
  have hvar : ∀ n, ∫ ω, (ClosedBoundedConvex.normSet (Ψ n ω : Set X)) ^ 2 ∂P ≤ B ^ 2 := fun n ↦ by
    have h2 : Integrable (fun ω ↦ ClosedBoundedConvex.normSet (Ψ n ω : Set X) ^ 2) P := by
      simpa only [norm_radstromEmb] using (hLp n).integrable_norm_pow (by norm_num)
    calc
      ∫ ω, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ^ 2 ∂P
        ≤ ∫ _ω, B ^ 2 ∂P :=
          integral_mono_ae h2 (integrable_const (B ^ 2))
            (by filter_upwards [hbdd n] with ω hω
                exact pow_le_pow_left₀
                  (ClosedBoundedConvex.normSet_nonneg (Ψ n ω).nonempty (Ψ n ω).isBounded)
                  (hω.trans (le_max_left M 0)) 2)
      _ = B ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact reduced_strong_law_ae_of_isBConvex_of_bdd_variance hB hind hmeas hint hmean hLp hvar

/-- If a Banach space enjoys the reduced form of the SLLN for random sets, then it is
$B$-convex. -/
theorem isBConvex_of_enjoysSetReducedSLLN {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (h : EnjoysSetReducedSLLN.{w, u} X) : NormedSpace.IsBConvex X := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  rw [← enjoysVectorFullSLLN_iff_isBConvex.{w, u}, enjoysVectorFullSLLN_iff_reduced]
  rw [enjoysVectorReducedSLLN_def]
  intro Ω _ P _ Ψ M hind hint hmean hbdd
  let Ψ' : ℕ → Ω → X := fun n ω ↦ (hint n).aestronglyMeasurable.mk (Ψ n) ω
  have hae_eq : ∀ n, Ψ n =ᵐ[P] Ψ' n := fun n ↦ (hint n).aestronglyMeasurable.ae_eq_mk
  have hmeas' : ∀ n, Measurable (Ψ' n) :=
    fun n ↦ (hint n).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hind' : iIndepFun Ψ' P := (iIndepFun_congr hae_eq).mp hind
  let Φ : ℕ → Ω → ClosedBoundedConvex X := fun n ω ↦ ClosedBoundedConvex.singleton (Ψ' n ω)
  have hΦ_ind : IndepRandomSets Φ P := by
    let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
    have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
    rw [indepRandomSets_iff]
    dsimp only [Φ]
    simpa only [Function.comp_def, radstromEmb_singleton] using
      hind'.comp (fun _ ↦ singletonToRadstromL X)
        fun _ ↦ (singletonToRadstromL X).continuous.measurable
  have hΦ_meas : ∀ n, IsRandomSet (Φ n) := fun n ↦ IsRandomSet.singleton (hmeas' n)
  have hint' : ∀ n, Integrable (Ψ' n) P := fun n ↦ (hint n).congr (hae_eq n)
  have hΦ_int : ∀ n, IsBochnerIntegrable (Φ n) P := fun n ↦
    isBochnerIntegrable_iff.mpr ⟨_, hasBochnerIntegral_singleton (hint' n)⟩
  have hΦ_mean : ∀ n, bochnerIntegral (Φ n) P = 0 := fun n ↦ by
    rw [bochnerIntegral_singleton (hint' n), ← integral_congr_ae (hae_eq n), hmean n,
      ClosedBoundedConvex.singleton_zero]
  have hΦ_bdd : ∀ n, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Φ n ω : Set X) ≤ M := fun n ↦ by
    filter_upwards [hbdd n, hae_eq n] with ω hω heq
    rw [ClosedBoundedConvex.coe_singleton, normSet_singleton, ← heq]
    exact hω
  rw [enjoysSetReducedSLLN_def] at h
  have hSLLN := h Ω P Φ M hΦ_ind hΦ_meas hΦ_int hΦ_mean hΦ_bdd
  have hae_all : ∀ᵐ ω ∂P, ∀ i, Ψ i ω = Ψ' i ω := ae_all_iff.mpr hae_eq
  filter_upwards [hSLLN, hae_all] with ω hω_tend hall
  refine hω_tend.congr fun n ↦ ?_
  have hsum : (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Φ i ω =
      ClosedBoundedConvex.singleton ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω) := by
    rw [singleton_smul, singleton_finset_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Φ, hall i]
  rw [hsum, ClosedBoundedConvex.coe_singleton, normSet_singleton]

/-- **Reduced set SLLN equivalence**: a Banach space enjoys the reduced form of the SLLN for
random sets if and only if it is $B$-convex. -/
theorem enjoysSetReducedSLLN_iff_isBConvex {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] : EnjoysSetReducedSLLN.{w, u} X ↔ NormedSpace.IsBConvex X :=
  ⟨isBConvex_of_enjoysSetReducedSLLN.{w, u}, enjoysSetReducedSLLN_of_isBConvex.{w, u}⟩

end ReducedFormSLLN

end Papers.arxiv_2410_04832
