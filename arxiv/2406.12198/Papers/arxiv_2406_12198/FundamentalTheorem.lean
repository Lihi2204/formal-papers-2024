module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Maurice Rojas, "On the BCSS Proof of the
   Fundamental Theorem of Algebra", arXiv:2406.12198, https://arxiv.org/abs/2406.12198. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12198.HomotopyCurves

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Real-Analytic Root Curves and the BCSS Proof of FTA

This module completes Section 2 and proves the main theorem (The Fundamental Theorem of Algebra)
from J. Maurice Rojas, *On the BCSS Proof of the Fundamental Theorem of Algebra*
(`arXiv:2406.12198`), under standard Lean axioms and strictly without importing
`Complex.isAlgClosed`.

## Main declarations

* **Global real-analytic root curves**:
  - `unique_continuous_root_lifting`: uniqueness of continuous root liftings along any analytic
    homotopy avoiding `Σ_d`.
  - `exists_global_analytic_root_curves_Icc`: gluing local branches into `d` pairwise-disjoint
    real-analytic root curves on `[a, b]` covering `homotopyGraph d ϕ (Icc a b)`.
  - `exists_global_analytic_root_curves_Ico`: global pairwise-disjoint real-analytic root curves
    on `[0, 1)` covering `homotopyGraph d ϕ (Ico 0 1)`.
* **Discriminant-locus perturbation (`f ∈ Σ_d`) and headline Fundamental Theorem of Algebra**:
  - `aeval_discrMvPoly_smul`, `coeffsOfPoly_C_mul_X_pow_sub_one_notMem_sigmaSet`.
  - `perturbationLineCoeffs`, `perturbationLineCoeffs_last`,
    `polyOfCoeffs_perturbationLineCoeffs`, `exists_perturbation_path_avoiding_sigmaSet`.
  - `exists_root_of_mem_sigmaSet`, `fundamental_theorem_of_algebra_exists_root`.
  - `fundamental_theorem_of_algebra`: every `f : ℂ[X]` of degree `d ≥ 1` satisfies
    `f.roots.card = d`.
  - `fundamental_theorem_of_algebra_sum_rootMultiplicity`:
    `∑ ζ ∈ f.roots.toFinset, f.rootMultiplicity ζ = d`.
  - `fundamental_theorem_of_algebra_factorization`: complete linear factorization
    `f = C f.leadingCoeff * (f.roots.map (X - C ·)).prod`.

## Source correspondence

* `main.tex`:
  - Main theorem (`\begin{fta}`, lines 128--131): `fundamental_theorem_of_algebra`,
    `fundamental_theorem_of_algebra_sum_rootMultiplicity`,
    `fundamental_theorem_of_algebra_factorization`.
  - Section 2.1--2.2 root curves and discriminant perturbation (lines 408--566):
    `unique_continuous_root_lifting`, `exists_global_analytic_root_curves_Icc`,
    `exists_global_analytic_root_curves_Ico`, `perturbationLineCoeffs`,
    `exists_perturbation_path_avoiding_sigmaSet`, `exists_root_of_mem_sigmaSet`.
-/

public section

assert_not_exists Complex.isAlgClosed

open Filter Metric Polynomial Set Topology
open scoped Polynomial

namespace Papers.arxiv_2406_12198

/-! ### Global Real-Analytic Root Curves -/

section GlobalRootCurves

/-- Uniqueness of continuous root liftings: two continuous root curves along a real-analytic
homotopy `ϕ` avoiding `Σ_d` on `[a, b]` that agree at `t = a` coincide on all of `[a, b]`. -/
theorem unique_continuous_root_lifting {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hab : a ≤ b)
    {ϕ : ℝ → (Fin (d + 1) → ℂ)} (hϕ : AnalyticOnNhd ℝ ϕ (Icc a b))
    (hns : ∀ t ∈ Icc a b, ϕ t ∉ sigmaSet d) {γ₁ γ₂ : ℝ → ℂ}
    (hγ₁ : ContinuousOn γ₁ (Icc a b)) (hγ₂ : ContinuousOn γ₂ (Icc a b))
    (hr₁ : ∀ t ∈ Icc a b, (polyOfCoeffs d (ϕ t)).IsRoot (γ₁ t))
    (hr₂ : ∀ t ∈ Icc a b, (polyOfCoeffs d (ϕ t)).IsRoot (γ₂ t))
    (ha : γ₁ a = γ₂ a) :
    ∀ t ∈ Icc a b, γ₁ t = γ₂ t := by
  let S : Set ℝ := {t ∈ Icc a b | γ₁ t = γ₂ t}
  have hS_closed : IsClosed S := by
    have heq : S = Icc a b ∩ {t | γ₁ t - γ₂ t = 0} := by
      ext t; simp [S, sub_eq_zero]
    rw [heq]
    exact (hγ₁.sub hγ₂).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hopen_pt : ∀ t₀ ∈ S, ∃ ε > (0 : ℝ), Metric.ball t₀ ε ∩ Icc a b ⊆ S := by
    intro t₀ ⟨ht₀_Icc, ht₀_eq⟩
    have hnd := (notMem_sigmaSet_all_roots_nonDegenerate hd (hns t₀ ht₀_Icc)).2
      (γ₁ t₀) (hr₁ t₀ ht₀_Icc)
    have hderiv : (polyOfCoeffs d (ϕ t₀)).derivative.eval (γ₁ t₀) ≠ 0 :=
      (isNonDegenerateRoot_iff.mp hnd).2
    obtain ⟨ε, hε, δ, hδ, η, -, -, -, huniq⟩ :=
      exists_analyticOnNhd_polyOfCoeffs_root_branch (hϕ t₀ ht₀_Icc) (hr₁ t₀ ht₀_Icc) hderiv
    have h1 : ∀ᶠ t in 𝓝[Icc a b] t₀, γ₁ t ∈ Metric.ball (γ₁ t₀) δ :=
      (hγ₁ t₀ ht₀_Icc).eventually (Metric.ball_mem_nhds _ hδ)
    have h2 : ∀ᶠ t in 𝓝[Icc a b] t₀, γ₂ t ∈ Metric.ball (γ₁ t₀) δ := by
      rw [ht₀_eq]
      exact (hγ₂ t₀ ht₀_Icc).eventually (Metric.ball_mem_nhds _ hδ)
    have hboth : ∀ᶠ t in 𝓝[Icc a b] t₀,
        γ₁ t ∈ Metric.ball (γ₁ t₀) δ ∧ γ₂ t ∈ Metric.ball (γ₁ t₀) δ := h1.and h2
    rw [eventually_nhdsWithin_iff] at hboth
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hboth
    refine ⟨min ε r, lt_min hε hr_pos, fun t ⟨ht_ball, ht_Icc⟩ ↦ ?_⟩
    have ht_ε : t ∈ Metric.ball t₀ ε := Metric.ball_subset_ball (min_le_left _ _) ht_ball
    have ht_r : t ∈ Metric.ball t₀ r := Metric.ball_subset_ball (min_le_right _ _) ht_ball
    obtain ⟨hγ1_ball, hγ2_ball⟩ := hr ht_r ht_Icc
    have heq1 : γ₁ t = η t := (huniq t ht_ε (γ₁ t) hγ1_ball).mp (hr₁ t ht_Icc)
    have heq2 : γ₂ t = η t := (huniq t ht_ε (γ₂ t) hγ2_ball).mp (hr₂ t ht_Icc)
    exact ⟨ht_Icc, heq1.trans heq2.symm⟩
  let U : Set ℝ := ⋃ (t₀ : ℝ) (ht₀ : t₀ ∈ S), Metric.ball t₀ (Classical.choose (hopen_pt t₀ ht₀))
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hS_open : IsOpen ((Subtype.val : Icc a b → ℝ) ⁻¹' S) := by
    rw [isOpen_induced_iff]
    refine ⟨U, hU_open, ?_⟩
    ext ⟨t, ht⟩
    simp only [Set.mem_preimage, U, Set.mem_iUnion]
    constructor
    · rintro ⟨t₀, ht₀, ht_ball⟩
      exact (Classical.choose_spec (hopen_pt t₀ ht₀)).2 ⟨ht_ball, ht⟩
    · intro htS
      exact ⟨t, htS, Metric.mem_ball_self (Classical.choose_spec (hopen_pt t htS)).1⟩
  have : ConnectedSpace (Icc a b) := isConnected_iff_connectedSpace.mp (isConnected_Icc hab)
  have hclopen : IsClopen ((Subtype.val : Icc a b → ℝ) ⁻¹' S) :=
    ⟨hS_closed.preimage continuous_subtype_val, hS_open⟩
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · exfalso
    have hmem : (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b) ∈ (Subtype.val : Icc a b → ℝ) ⁻¹' S :=
      ⟨left_mem_Icc.mpr hab, ha⟩
    rw [hempty] at hmem
    exact hmem
  · intro t ht
    have hmem : (⟨t, ht⟩ : Icc a b) ∈ (Subtype.val : Icc a b → ℝ) ⁻¹' S := by
      rw [huniv]
      exact mem_univ _
    exact hmem.2

/-- Global real-analytic root curves over `[a, b]`: along any real-analytic path `ϕ` avoiding `Σ_d`
on `[a, b]` with `d` distinct initial roots `ζ₀ : Fin d → ℂ` at `a`, there exist `d`
pairwise-disjoint real-analytic curves `χ : Fin d → ℝ → ℂ` on `[a, b]` starting at `ζ₀` whose
graphs cover the entire incidence graph `homotopyGraph d ϕ (Icc a b)`. -/
theorem exists_global_analytic_root_curves_Icc {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hab : a ≤ b)
    {ϕ : ℝ → (Fin (d + 1) → ℂ)} (hϕ : AnalyticOnNhd ℝ ϕ (Icc a b))
    (hns : ∀ t ∈ Icc a b, ϕ t ∉ sigmaSet d) {ζ₀ : Fin d → ℂ}
    (hinj₀ : Function.Injective ζ₀)
    (hroot₀ : ∀ j : Fin d, (polyOfCoeffs d (ϕ a)).IsRoot (ζ₀ j)) :
    ∃ χ : Fin d → ℝ → ℂ,
      (∀ j : Fin d, AnalyticOnNhd ℝ (χ j) (Icc a b)) ∧
      (∀ j : Fin d, χ j a = ζ₀ j) ∧
      (∀ t ∈ Icc a b, ∀ j : Fin d, (polyOfCoeffs d (ϕ t)).IsRoot (χ j t)) ∧
      (∀ t ∈ Icc a b, Function.Injective (fun j ↦ χ j t)) ∧
      homotopyGraph d ϕ (Icc a b) = ⋃ j : Fin d, (fun t ↦ (t, χ j t)) '' Icc a b := by
  have ha_deg : (polyOfCoeffs d (ϕ a)).natDegree = d :=
    (notMem_sigmaSet_all_roots_nonDegenerate hd (hns a (left_mem_Icc.mpr hab))).1
  have ha_mem : a ∈ fullRootParamSet d ϕ (Icc a b) := by
    rw [mem_fullRootParamSet_iff]
    refine ⟨left_mem_Icc.mpr hab, ?_⟩
    have hcard := (roots_eq_range_of_injective hd ha_deg hinj₀ hroot₀).2
    simpa [homotopyRootSet_def, homotopyEval_def, IsRoot.def] using hcard
  have hD_eq : fullRootParamSet d ϕ (Icc a b) = Icc a b :=
    fullRootParamSet_eq_Icc hd hab hϕ hns ha_mem
  let E : Set ℝ := {c ∈ Icc a b | ∃ χ : Fin d → ℝ → ℂ,
    (∀ j, AnalyticOnNhd ℝ (χ j) (Icc a c)) ∧ (∀ j, χ j a = ζ₀ j) ∧
    (∀ t ∈ Icc a c, ∀ j, (polyOfCoeffs d (ϕ t)).IsRoot (χ j t)) ∧
    (∀ t ∈ Icc a c, Function.Injective (fun j ↦ χ j t))}
  have ha_E : a ∈ E := by
    obtain ⟨ε, hε, η, hη_an, hη_val, hη_sol, hη_inj⟩ :=
      exists_local_root_branches hd (hϕ a (left_mem_Icc.mpr hab))
        (hns a (left_mem_Icc.mpr hab)) hinj₀ hroot₀
    refine ⟨left_mem_Icc.mpr hab, η, fun j t ht ↦ ?_, hη_val, fun t ht j ↦ ?_, fun t ht ↦ ?_⟩
    · have hta : t = a := le_antisymm ht.2 ht.1
      subst hta
      exact hη_an j t (Metric.mem_ball_self hε)
    · have hta : t = a := le_antisymm ht.2 ht.1
      subst hta
      exact hη_sol t (Metric.mem_ball_self hε) j
    · have hta : t = a := le_antisymm ht.2 ht.1
      subst hta
      exact hη_inj t (Metric.mem_ball_self hε)
  have hE_bdd : BddAbove E := ⟨b, fun c hc ↦ hc.1.2⟩
  let s : ℝ := sSup E
  have ha_le_s : a ≤ s := le_csSup hE_bdd ha_E
  have hs_le_b : s ≤ b := csSup_le ⟨a, ha_E⟩ fun c hc ↦ hc.1.2
  have hs_Icc : s ∈ Icc a b := ⟨ha_le_s, hs_le_b⟩
  have hs_deg : (polyOfCoeffs d (ϕ s)).natDegree = d :=
    (notMem_sigmaSet_all_roots_nonDegenerate hd (hns s hs_Icc)).1
  have hs_ne : polyOfCoeffs d (ϕ s) ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hs_deg; omega
  have hs_card : Nat.card {z : ℂ | (polyOfCoeffs d (ϕ s)).IsRoot z} = d := by
    have : s ∈ fullRootParamSet d ϕ (Icc a b) := hD_eq.symm ▸ hs_Icc
    have := (mem_fullRootParamSet_iff _ _ _ _).mp this |>.2
    simpa [homotopyRootSet_def, homotopyEval_def, IsRoot.def] using this
  obtain ⟨ζs, hinj_s, hroot_s⟩ := exists_injective_roots_of_card_eq hs_ne hs_card
  obtain ⟨ε, hε, η, hη_an, -, hη_sol, hη_inj⟩ :=
    exists_local_root_branches hd (hϕ s hs_Icc) (hns s hs_Icc) hinj_s hroot_s
  let c' : ℝ := min b (s + ε / 2)
  have hc'_Icc : c' ∈ Icc a b := ⟨ha_le_s.trans (le_min hs_le_b (by linarith)), min_le_left _ _⟩
  have hs_le_c' : s ≤ c' := le_min hs_le_b (by linarith)
  have hc'_E : c' ∈ E := by
    by_cases hsa : s = a
    · have hball_sub : Icc a c' ⊆ Metric.ball s ε := by
        intro t ht
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : t ≤ s + ε / 2 := ht.2.trans (min_le_right _ _)
        constructor <;> linarith [ht.1]
      have ha_ball : a ∈ Metric.ball s ε := hball_sub (left_mem_Icc.mpr (hsa ▸ hs_le_c'))
      have hrange := (roots_eq_range_of_injective hd ha_deg (hη_inj a ha_ball)
        (hη_sol a ha_ball)).1
      have hmatch : ∀ j : Fin d, ∃ k : Fin d, η k a = ζ₀ j := by
        intro j
        have hmem : ζ₀ j ∈ Set.range (fun k ↦ η k a) := by
          rw [← hrange]
          exact hroot₀ j
        exact hmem
      choose π hπ using hmatch
      have hπ_inj : Function.Injective π := fun j₁ j₂ h ↦
        hinj₀ (by rw [← hπ j₁, ← hπ j₂, h])
      refine ⟨hc'_Icc, fun j ↦ η (π j),
        fun j t ht ↦ hη_an (π j) t (hball_sub ht),
        fun j ↦ hπ j,
        fun t ht j ↦ hη_sol t (hball_sub ht) (π j),
        fun t ht ↦ (hη_inj t (hball_sub ht)).comp hπ_inj⟩
    · have ha_lt_s : a < s := lt_of_le_of_ne ha_le_s (Ne.symm hsa)
      obtain ⟨c, hc_E, hc_gt⟩ := exists_lt_of_lt_csSup ⟨a, ha_E⟩ (show max a (s - ε / 2) < s by
        exact max_lt ha_lt_s (by linarith))
      have ha_lt_c : a < c := (le_max_left _ _).trans_lt hc_gt
      have hc_le_s : c ≤ s := le_csSup hE_bdd hc_E
      have hc_ball : c ∈ Metric.ball s ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : s - ε / 2 < c := (le_max_right _ _).trans_lt hc_gt
        constructor <;> linarith
      have hcc'_sub : Icc c c' ⊆ Metric.ball s ε := by
        intro t ht
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : s - ε / 2 < c := (le_max_right _ _).trans_lt hc_gt
        have h2 : t ≤ s + ε / 2 := ht.2.trans (min_le_right _ _)
        constructor <;> linarith [ht.1]
      obtain ⟨hc_Icc, χ, hχ_an, hχ_a, hχ_sol, hχ_inj⟩ := hc_E
      have hc_deg : (polyOfCoeffs d (ϕ c)).natDegree = d :=
        (notMem_sigmaSet_all_roots_nonDegenerate hd (hns c hc_Icc)).1
      have hrange := (roots_eq_range_of_injective hd hc_deg (hη_inj c hc_ball)
        (hη_sol c hc_ball)).1
      have hmatch : ∀ j : Fin d, ∃ k : Fin d, η k c = χ j c := by
        intro j
        have hmem : χ j c ∈ Set.range (fun k ↦ η k c) := by
          rw [← hrange]
          exact hχ_sol c (right_mem_Icc.mpr ha_lt_c.le) j
        exact hmem
      choose π hπ using hmatch
      have hπ_inj : Function.Injective π := fun j₁ j₂ h ↦ by
        apply hχ_inj c (right_mem_Icc.mpr ha_lt_c.le)
        change χ j₁ c = χ j₂ c
        rw [← hπ j₁, ← hπ j₂, h]
      let χ' : Fin d → ℝ → ℂ := fun j t ↦ if t ≤ c then χ j t else η (π j) t
      have hagree_left : ∀ j : Fin d, ∃ r > (0 : ℝ),
          ∀ t ∈ Icc (max a (c - r)) c, χ j t = η (π j) t := by
        intro j
        have hnd_c := (notMem_sigmaSet_all_roots_nonDegenerate hd (hns c hc_Icc)).2
          (χ j c) (hχ_sol c (right_mem_Icc.mpr ha_lt_c.le) j)
        have hderiv_c : (polyOfCoeffs d (ϕ c)).derivative.eval (χ j c) ≠ 0 :=
          (isNonDegenerateRoot_iff.mp hnd_c).2
        obtain ⟨r₁, hr₁, δ₁, hδ₁, ξ, -, -, -, huniq⟩ :=
          exists_analyticOnNhd_polyOfCoeffs_root_branch (hϕ c hc_Icc)
            (hχ_sol c (right_mem_Icc.mpr ha_lt_c.le) j) hderiv_c
        have hball_c_open : Metric.ball s ε ∈ 𝓝 c := Metric.isOpen_ball.mem_nhds hc_ball
        obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hball_c_open
        have hχ_cont : ContinuousAt (χ j) c :=
          (hχ_an j c (right_mem_Icc.mpr ha_lt_c.le)).continuousAt
        have hη_cont : ContinuousAt (η (π j)) c := (hη_an (π j) c hc_ball).continuousAt
        have h1 : ∀ᶠ t in 𝓝 c, χ j t ∈ Metric.ball (χ j c) δ₁ :=
          hχ_cont.eventually (Metric.ball_mem_nhds _ hδ₁)
        have h2 : ∀ᶠ t in 𝓝 c, η (π j) t ∈ Metric.ball (χ j c) δ₁ := by
          rw [← hπ j]
          exact hη_cont.eventually (Metric.ball_mem_nhds _ hδ₁)
        obtain ⟨r₃, hr₃, hr₃_sub⟩ := Metric.mem_nhds_iff.mp (h1.and h2)
        let r : ℝ := min r₁ (min r₂ r₃) / 2
        have hr_pos : 0 < r := by positivity
        refine ⟨r, hr_pos, fun t ht ↦ ?_⟩
        have ht_dist : dist t c < min r₁ (min r₂ r₃) := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
          have h1 : c - r ≤ t := (le_max_right _ _).trans ht.1
          have hr_eq : r = min r₁ (min r₂ r₃) / 2 := rfl
          linarith
        have ht_r1 : t ∈ Metric.ball c r₁ := lt_of_lt_of_le ht_dist (min_le_left _ _)
        have ht_r2 : t ∈ Metric.ball s ε :=
          hr₂_sub (lt_of_lt_of_le ht_dist ((min_le_right _ _).trans (min_le_left _ _)))
        have ht_r3 : t ∈ Metric.ball c r₃ :=
          lt_of_lt_of_le ht_dist ((min_le_right _ _).trans (min_le_right _ _))
        obtain ⟨hχ_ball, hη_ball⟩ := hr₃_sub ht_r3
        have ht_ac : t ∈ Icc a c := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
        have e1 : χ j t = ξ t := (huniq t ht_r1 (χ j t) hχ_ball).mp (hχ_sol t ht_ac j)
        have e2 : η (π j) t = ξ t := (huniq t ht_r1 (η (π j) t) hη_ball).mp (hη_sol t ht_r2 (π j))
        exact e1.trans e2.symm
      refine ⟨hc'_Icc, χ', ?_, ?_, ?_, ?_⟩
      · intro j t ht
        rcases lt_trichotomy t c with hlt | htc | hgt
        · have heq : χ' j =ᶠ[𝓝 t] χ j :=
            Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun u hu ↦ by
              dsimp [χ']; rw [ite_eq_left (le_of_lt hu)]
          exact (hχ_an j t ⟨ht.1, hlt.le⟩).congr heq.symm
        · rw [htc]
          obtain ⟨r, hr_pos, hagr⟩ := hagree_left j
          have hmem_nhds : Ioi (max a (c - r)) ∈ 𝓝 c :=
            Ioi_mem_nhds (max_lt ha_lt_c (by linarith))
          have heq : χ' j =ᶠ[𝓝 c] η (π j) :=
            Filter.eventuallyEq_of_mem hmem_nhds fun u hu ↦ by
              dsimp [χ']
              by_cases huc : u ≤ c
              · rw [ite_eq_left huc]
                exact hagr u ⟨hu.le, huc⟩
              · rw [ite_eq_right huc]
          exact (hη_an (π j) c hc_ball).congr heq.symm
        · have heq : χ' j =ᶠ[𝓝 t] η (π j) :=
            Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun u hu ↦ by
              dsimp [χ']; rw [ite_eq_right (not_le.mpr hu)]
          exact (hη_an (π j) t (hcc'_sub ⟨hgt.le, ht.2⟩)).congr heq.symm
      · intro j
        dsimp [χ']
        rw [ite_eq_left ha_lt_c.le]
        exact hχ_a j
      · intro t ht j
        dsimp [χ']
        by_cases htc : t ≤ c
        · rw [ite_eq_left htc]
          exact hχ_sol t ⟨ht.1, htc⟩ j
        · rw [ite_eq_right htc]
          exact hη_sol t (hcc'_sub ⟨(not_le.mp htc).le, ht.2⟩) (π j)
      · intro t ht j₁ j₂ heq
        dsimp [χ'] at heq
        by_cases htc : t ≤ c
        · rw [ite_eq_left htc, ite_eq_left htc] at heq
          exact hχ_inj t ⟨ht.1, htc⟩ heq
        · rw [ite_eq_right htc, ite_eq_right htc] at heq
          exact hπ_inj (hη_inj t (hcc'_sub ⟨(not_le.mp htc).le, ht.2⟩) heq)
  have hc'_le_s : c' ≤ s := le_csSup hE_bdd hc'_E
  have hb_le_s : b ≤ s := by
    by_contra hlt
    rw [not_le] at hlt
    have : s < min b (s + ε / 2) := lt_min hlt (by linarith)
    exact not_lt_of_ge hc'_le_s this
  have hsb : s = b := le_antisymm hs_le_b hb_le_s
  have hc'_eq_b : c' = b := le_antisymm (min_le_left _ _) (hsb ▸ hs_le_c')
  rw [hc'_eq_b] at hc'_E
  obtain ⟨-, χ, hχ_an, hχ_a, hχ_sol, hχ_inj⟩ := hc'_E
  refine ⟨χ, hχ_an, hχ_a, hχ_sol, hχ_inj, ?_⟩
  ext ⟨t, ζ⟩
  simp only [mem_homotopyGraph_iff, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨ht, hroot⟩
    have hdeg_t : (polyOfCoeffs d (ϕ t)).natDegree = d :=
      (notMem_sigmaSet_all_roots_nonDegenerate hd (hns t ht)).1
    have hrange := (roots_eq_range_of_injective hd hdeg_t (hχ_inj t ht) (hχ_sol t ht)).1
    have hmem : ζ ∈ Set.range (fun j ↦ χ j t) := hrange ▸ hroot
    rcases hmem with ⟨j, rfl⟩
    exact ⟨j, t, ht, rfl⟩
  · rintro ⟨j, s', hs', hEq⟩
    cases hEq
    exact ⟨hs', hχ_sol t hs' j⟩

/-- Global real-analytic root curves over `[0, 1)`: along any real-analytic path `ϕ` avoiding `Σ_d`
on `[0, 1)` with `d` distinct initial roots `ζ₀ : Fin d → ℂ` at `0`, there exist `d`
pairwise-disjoint real-analytic curves `χ : Fin d → ℝ → ℂ` on `[0, 1)` starting at `ζ₀` whose
graphs cover the entire incidence graph `homotopyGraph d ϕ (Ico 0 1)`. -/
theorem exists_global_analytic_root_curves_Ico {d : ℕ} (hd : 1 ≤ d)
    {ϕ : ℝ → (Fin (d + 1) → ℂ)} (hϕ : AnalyticOnNhd ℝ ϕ (Ico 0 1))
    (hns : ∀ t ∈ Ico (0 : ℝ) 1, ϕ t ∉ sigmaSet d) {ζ₀ : Fin d → ℂ}
    (hinj₀ : Function.Injective ζ₀)
    (hroot₀ : ∀ j : Fin d, (polyOfCoeffs d (ϕ 0)).IsRoot (ζ₀ j)) :
    ∃ χ : Fin d → ℝ → ℂ,
      (∀ j : Fin d, AnalyticOnNhd ℝ (χ j) (Ico 0 1)) ∧
      (∀ j : Fin d, χ j 0 = ζ₀ j) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ j : Fin d, (polyOfCoeffs d (ϕ t)).IsRoot (χ j t)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, Function.Injective (fun j ↦ χ j t)) ∧
      homotopyGraph d ϕ (Ico 0 1) = ⋃ j : Fin d, (fun t ↦ (t, χ j t)) '' Ico 0 1 := by
  have hsub : ∀ b : Ico (0 : ℝ) 1,
      ∃ χb : Fin d → ℝ → ℂ,
        (∀ j, AnalyticOnNhd ℝ (χb j) (Icc 0 b.1)) ∧
        (∀ j, χb j 0 = ζ₀ j) ∧
        (∀ t ∈ Icc 0 b.1, ∀ j, (polyOfCoeffs d (ϕ t)).IsRoot (χb j t)) ∧
        (∀ t ∈ Icc 0 b.1, Function.Injective (fun j ↦ χb j t)) := by
    intro ⟨b, hb0, hb1⟩
    have hIcc_sub : Icc (0 : ℝ) b ⊆ Ico 0 1 := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hb1⟩
    obtain ⟨χb, han, h0, hsol, hinj, -⟩ :=
      exists_global_analytic_root_curves_Icc hd hb0 (hϕ.mono hIcc_sub)
        (fun t ht ↦ hns t (hIcc_sub ht)) hinj₀ hroot₀
    exact ⟨χb, han, h0, hsol, hinj⟩
  choose χb hχb_an hχb_0 hχb_sol hχb_inj using hsub
  have hcompat : ∀ (b₁ b₂ : Ico (0 : ℝ) 1), b₁.1 ≤ b₂.1 →
      ∀ t ∈ Icc (0 : ℝ) b₁.1, ∀ j : Fin d, χb b₁ j t = χb b₂ j t := by
    intro b₁ b₂ hle t ht j
    have hIcc_sub : Icc (0 : ℝ) b₁.1 ⊆ Ico 0 1 := fun u hu ↦ ⟨hu.1, hu.2.trans_lt b₁.2.2⟩
    have hsub12 : Icc (0 : ℝ) b₁.1 ⊆ Icc 0 b₂.1 := Icc_subset_Icc_right hle
    exact unique_continuous_root_lifting hd b₁.2.1 (hϕ.mono hIcc_sub)
      (fun u hu ↦ hns u (hIcc_sub hu))
      (hχb_an b₁ j).continuousOn ((hχb_an b₂ j).continuousOn.mono hsub12)
      (fun u hu ↦ hχb_sol b₁ u hu j) (fun u hu ↦ hχb_sol b₂ u (hsub12 hu) j)
      ((hχb_0 b₁ j).trans (hχb_0 b₂ j).symm) t ht
  let bOf (t : ℝ) (ht : t < 1) : Ico (0 : ℝ) 1 :=
    ⟨(max 0 t + 1) / 2, by linarith [le_max_left (0 : ℝ) t],
      by linarith [max_lt zero_lt_one ht]⟩
  let χ : Fin d → ℝ → ℂ := fun j t ↦
    if ht : t < 1 then χb (bOf t ht) j t else 0
  have hχ_eq_b : ∀ (b : Ico (0 : ℝ) 1) (t : ℝ), t ∈ Icc (0 : ℝ) b.1 →
      ∀ j : Fin d, χ j t = χb b j t := by
    intro b t ht j
    have ht1 : t < 1 := ht.2.trans_lt b.2.2
    dsimp [χ]
    rw [dite_eq_left ht1]
    have ht_le_bOf : t ≤ (bOf t ht1).1 := by
      dsimp [bOf]
      linarith [le_max_right (0 : ℝ) t, max_lt zero_lt_one ht1]
    rcases le_total (bOf t ht1).1 b.1 with hle | hle
    · exact hcompat (bOf t ht1) b hle t ⟨ht.1, ht_le_bOf⟩ j
    · exact (hcompat b (bOf t ht1) hle t ht j).symm
  have hχ_sol : ∀ t ∈ Ico (0 : ℝ) 1, ∀ j : Fin d, (polyOfCoeffs d (ϕ t)).IsRoot (χ j t) := by
    intro t ht j
    let b : Ico (0 : ℝ) 1 := ⟨t, ht⟩
    rw [hχ_eq_b b t (right_mem_Icc.mpr ht.1) j]
    exact hχb_sol b t (right_mem_Icc.mpr ht.1) j
  have hχ_inj : ∀ t ∈ Ico (0 : ℝ) 1, Function.Injective (fun j ↦ χ j t) := by
    intro t ht j₁ j₂ heq
    let b : Ico (0 : ℝ) 1 := ⟨t, ht⟩
    change χ j₁ t = χ j₂ t at heq
    rw [hχ_eq_b b t (right_mem_Icc.mpr ht.1) j₁, hχ_eq_b b t (right_mem_Icc.mpr ht.1) j₂] at heq
    exact hχb_inj b t (right_mem_Icc.mpr ht.1) heq
  refine ⟨χ, ?_, ?_, hχ_sol, hχ_inj, ?_⟩
  · intro j t₀ ht₀
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
    · let b₀ : Ico (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
      have heq : χ j =ᶠ[𝓝 (0 : ℝ)] χb b₀ j := by
        refine Filter.eventuallyEq_of_mem (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)) ?_
        intro t ht
        have ht1 : t < 1 := lt_trans ht (by norm_num)
        by_cases ht0 : 0 ≤ t
        · exact hχ_eq_b b₀ t ⟨ht0, ht.le⟩ j
        · dsimp [χ]
          rw [dite_eq_left ht1]
          have hb_eq : bOf t ht1 = b₀ := by
            ext
            dsimp [bOf, b₀]
            rw [max_eq_left (not_le.mp ht0).le]
            norm_num
          rw [hb_eq]
      exact (hχb_an b₀ j 0 (left_mem_Icc.mpr b₀.2.1)).congr heq.symm
    · let b₁ : Ico (0 : ℝ) 1 := ⟨(t₀ + 1) / 2, by linarith, by linarith [ht₀.2]⟩
      have heq : χ j =ᶠ[𝓝 t₀] χb b₁ j := by
        have hmem : Ioo (0 : ℝ) b₁.1 ∈ 𝓝 t₀ :=
          Ioo_mem_nhds ht₀_pos (by dsimp [b₁]; linarith [ht₀.2])
        exact Filter.eventuallyEq_of_mem hmem fun t ht ↦ hχ_eq_b b₁ t ⟨ht.1.le, ht.2.le⟩ j
      have ht₀_mem : t₀ ∈ Icc (0 : ℝ) b₁.1 := ⟨ht₀.1, by dsimp [b₁]; linarith [ht₀.2]⟩
      exact (hχb_an b₁ j t₀ ht₀_mem).congr heq.symm
  · intro j
    let b₀ : Ico (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    rw [hχ_eq_b b₀ 0 (left_mem_Icc.mpr b₀.2.1) j]
    exact hχb_0 b₀ j
  · ext ⟨t, ζ⟩
    simp only [mem_homotopyGraph_iff, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨ht, hroot⟩
      have hdeg_t : (polyOfCoeffs d (ϕ t)).natDegree = d :=
        (notMem_sigmaSet_all_roots_nonDegenerate hd (hns t ht)).1
      have hrange := (roots_eq_range_of_injective hd hdeg_t (hχ_inj t ht) (hχ_sol t ht)).1
      have hmem : ζ ∈ Set.range (fun j ↦ χ j t) := hrange ▸ hroot
      rcases hmem with ⟨j, rfl⟩
      exact ⟨j, t, ht, rfl⟩
    · rintro ⟨j, s', hs', hEq⟩
      cases hEq
      exact ⟨hs', hχ_sol t hs' j⟩

end GlobalRootCurves

/-! ### Perturbation of `f ∈ Σ_d` and the Fundamental Theorem of Algebra -/

section PerturbationAndFTA

/-- Homogeneity of the discriminant polynomial `Δ_d`: scaling every coefficient by `c ≠ 0` scales
`Δ_d(γ)` by `c ^ (2 * d - 2)` when `d ≥ 1`. -/
theorem aeval_discrMvPoly_smul {d : ℕ} (hd : 1 ≤ d) {c : ℂ} (hc : c ≠ 0)
    (γ : Fin (d + 1) → ℂ) (hlast : γ (Fin.last d) ≠ 0) :
    MvPolynomial.aeval (c • γ) (discrMvPoly d) =
      c ^ (2 * d - 2) * MvPolynomial.aeval γ (discrMvPoly d) := by
  have hpoly : polyOfCoeffs d (c • γ) = C c * polyOfCoeffs d γ := by
    simp only [polyOfCoeffs_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  have hderiv : (polyOfCoeffs d (c • γ)).derivative = C c * (polyOfCoeffs d γ).derivative := by
    rw [hpoly, derivative_C_mul]
  have hmat : sylMatrix d (d - 1) (polyOfCoeffs d (c • γ)) (polyOfCoeffs d (c • γ)).derivative =
      c • sylMatrix d (d - 1) (polyOfCoeffs d γ) (polyOfCoeffs d γ).derivative := by
    ext r c'
    rw [Matrix.smul_apply, smul_eq_mul]
    by_cases hr : (r : ℕ) < d - 1
    · rw [sylMatrix_apply_lt _ _ hr, sylMatrix_apply_lt _ _ hr, hpoly]
      split_ifs <;> simp
    · have hrge : d - 1 ≤ (r : ℕ) := not_lt.mp hr
      rw [sylMatrix_apply_ge _ _ hrge, sylMatrix_apply_ge _ _ hrge, hderiv]
      split_ifs <;> simp
  have hres1 := sylResultant_deriv_eq_mul_discrMvPoly hd (c • γ)
  have hres2 := sylResultant_deriv_eq_mul_discrMvPoly hd γ
  have hdet : sylResultant d (d - 1) (polyOfCoeffs d (c • γ))
      (polyOfCoeffs d (c • γ)).derivative =
      c ^ (d + (d - 1)) * sylResultant d (d - 1) (polyOfCoeffs d γ)
        (polyOfCoeffs d γ).derivative := by
    rw [sylResultant_def, sylResultant_def, hmat, Matrix.det_smul, Fintype.card_fin]
  rw [hres1, hres2] at hdet
  have hpow : c ^ (d + (d - 1)) = c * c ^ (2 * d - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow, Pi.smul_apply, smul_eq_mul] at hdet
  apply mul_left_cancel₀ (mul_ne_zero hc hlast)
  linear_combination hdet

/-- For every `d ≥ 1` and `c ≠ 0`, `c * (X ^ d - 1)` lies outside the discriminant locus `Σ_d`. -/
theorem coeffsOfPoly_C_mul_X_pow_sub_one_notMem_sigmaSet {d : ℕ} (hd : 1 ≤ d) {c : ℂ}
    (hc : c ≠ 0) :
    coeffsOfPoly d (C c * (X ^ d - 1) : ℂ[X]) ∉ sigmaSet d := by
  have hsmul : coeffsOfPoly d (C c * (X ^ d - 1) : ℂ[X]) =
      c • coeffsOfPoly d (X ^ d - 1 : ℂ[X]) := by
    ext i
    simp [coeff_C_mul]
  have hlast1 : coeffsOfPoly d (X ^ d - 1 : ℂ[X]) (Fin.last d) = 1 := by
    rw [coeffsOfPoly_apply, Fin.val_last, coeff_sub, coeff_X_pow_self]
    have h1 : (1 : ℂ[X]).coeff d = 0 := by
      rw [← C_1, coeff_C]
      split_ifs with h
      · omega
      · rfl
    rw [h1, sub_zero]
  rw [hsmul, mem_sigmaSet_iff, Pi.smul_apply, smul_eq_mul, hlast1, mul_one,
    aeval_discrMvPoly_smul hd hc _ (by rw [hlast1]; exact one_ne_zero),
    aeval_discrMvPoly_X_pow_sub_one hd]
  exact mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ hc)
    (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))))

/-- The linear homotopy in coefficient space corresponding to
`L(t, x) = (1 - t) (γ_d x^d - γ_d) + t f(x)`. -/
noncomputable def perturbationLineCoeffs (d : ℕ) (f : ℂ[X]) (t : ℂ) : Fin (d + 1) → ℂ :=
  (1 - t) • coeffsOfPoly d (C (f.coeff d) * (X ^ d - 1)) + t • coeffsOfPoly d f

/-- Definitional unfolding of `perturbationLineCoeffs`. -/
lemma perturbationLineCoeffs_def (d : ℕ) (f : ℂ[X]) (t : ℂ) :
    perturbationLineCoeffs d f t =
      (1 - t) • coeffsOfPoly d (C (f.coeff d) * (X ^ d - 1)) + t • coeffsOfPoly d f := by
  rw [perturbationLineCoeffs]

/-- The `d`-th coefficient along `perturbationLineCoeffs d f t` is identically `f.coeff d`. -/
theorem perturbationLineCoeffs_last {d : ℕ} (hd : 1 ≤ d) (f : ℂ[X]) (t : ℂ) :
    perturbationLineCoeffs d f t (Fin.last d) = f.coeff d := by
  rw [perturbationLineCoeffs_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeffsOfPoly_apply, Fin.val_last,
    coeff_C_mul, coeff_sub, coeff_X_pow_self]
  have h1 : (1 : ℂ[X]).coeff d = 0 := by
    rw [← C_1, coeff_C]
    split_ifs with h
    · omega
    · rfl
  rw [h1, sub_zero, mul_one]
  ring

/-- Polynomial form of `perturbationLineCoeffs d f t`: equals
`(1 - t) * (γ_d x^d - γ_d) + t * f(x)` when `f.natDegree ≤ d`. -/
theorem polyOfCoeffs_perturbationLineCoeffs {d : ℕ} {f : ℂ[X]} (hdeg : f.natDegree ≤ d) (t : ℂ) :
    polyOfCoeffs d (perturbationLineCoeffs d f t) =
      C (1 - t) * (C (f.coeff d) * (X ^ d - 1)) + C t * f := by
  have hdeg0 : (C (f.coeff d) * (X ^ d - 1) : ℂ[X]).natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
  calc
    polyOfCoeffs d (perturbationLineCoeffs d f t)
      = C (1 - t) * polyOfCoeffs d (coeffsOfPoly d (C (f.coeff d) * (X ^ d - 1))) +
          C t * polyOfCoeffs d (coeffsOfPoly d f) := by
          simp only [perturbationLineCoeffs_def, polyOfCoeffs_def, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
            mul_assoc]
    _ = C (1 - t) * (C (f.coeff d) * (X ^ d - 1)) + C t * f := by
          rw [polyOfCoeffs_coeffsOfPoly hdeg0, polyOfCoeffs_coeffsOfPoly hdeg]

/-- Rescaled perturbation path: for any `f : ℂ[X]` of degree `d ≥ 1`, there exists an entire
real-analytic path `ψ : ℝ → (Fin (d + 1) → ℂ)` with `ψ 1 = coeffsOfPoly d f`, constant leading
coefficient `ψ t (Fin.last d) = f.coeff d ≠ 0` on all of `ℝ`, and `ψ t ∉ Σ_d` for every
`t ∈ [0, 1)`. -/
theorem exists_perturbation_path_avoiding_sigmaSet {d : ℕ} (hd : 1 ≤ d) {f : ℂ[X]}
    (hdeg : f.natDegree = d) :
    ∃ ψ : ℝ → (Fin (d + 1) → ℂ),
      (∀ t : ℝ, AnalyticAt ℝ ψ t) ∧
      AnalyticOnNhd ℝ ψ (Icc 0 1) ∧
      ψ 1 = coeffsOfPoly d f ∧
      (∀ t : ℝ, ψ t (Fin.last d) = f.coeff d) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ψ t ∉ sigmaSet d) := by
  classical
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hfd : f.coeff d ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hf_ne
    rwa [leadingCoeff, hdeg] at this
  let p : Fin (d + 1) → ℂ := coeffsOfPoly d (C (f.coeff d) * (X ^ d - 1))
  let q : Fin (d + 1) → ℂ := coeffsOfPoly d f
  let g : MvPolynomial (Fin (d + 1)) ℂ := MvPolynomial.map (Int.castRingHom ℂ) (sigmaMvPoly d)
  let h : ℂ[X] := MvPolynomial.aeval (fun i ↦ C (p i) * (1 - X) + C (q i) * X) g
  have hh_eval : ∀ z : ℂ, h.eval z = MvPolynomial.eval (perturbationLineCoeffs d f z) g := by
    intro z
    have hcomp : ∀ r : MvPolynomial (Fin (d + 1)) ℂ,
        (MvPolynomial.aeval (fun i ↦ C (p i) * (1 - X) + C (q i) * X) r).eval z =
          MvPolynomial.eval ((1 - z) • p + z • q) r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add r₁ r₂ ih₁ ih₂ => simp only [map_add, eval_add, ih₁, ih₂]
      | mul_X r i ih =>
          simp only [map_mul, MvPolynomial.aeval_X, eval_mul, eval_add, eval_C, eval_sub,
            eval_one, eval_X, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
          ring
    simpa [h, perturbationLineCoeffs_def, p, q] using hcomp g
  have h0_ne : h.eval 0 ≠ 0 := by
    rw [hh_eval 0]
    have hp0 : perturbationLineCoeffs d f 0 = p := by simp [perturbationLineCoeffs_def, p]
    rw [hp0]
    have hns0 : p ∉ sigmaSet d := coeffsOfPoly_C_mul_X_pow_sub_one_notMem_sigmaSet hd hfd
    rwa [sigmaSet_eq_complexZeroSet, mem_complexZeroSet] at hns0
  have hh_ne : h ≠ 0 := fun hh0 ↦ h0_ne (by simp [hh0])
  let R : Finset ℂ := h.roots.toFinset.filter fun z : ℂ ↦ z.re < 1
  let ε : ℝ := if hR : R.Nonempty then max 0 ((R.sup' hR (fun z ↦ z.re) + 1) / 2) else 0
  have hε_nonneg : 0 ≤ ε := by
    dsimp [ε]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hε_lt_one : ε < 1 := by
    dsimp [ε]
    split_ifs with hR
    · refine max_lt zero_lt_one ?_
      have hsup_lt : R.sup' hR (fun z ↦ z.re) < 1 :=
        (Finset.sup'_lt_iff hR).mpr fun z hz ↦ (Finset.mem_filter.mp hz).2
      linarith
    · exact zero_lt_one
  have havoid : ∀ s ∈ Ico ε 1, h.eval (s : ℂ) ≠ 0 := by
    intro s hs hroot
    have hmem_roots : (s : ℂ) ∈ h.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hh_ne]
      exact hroot
    have hmem_R : (s : ℂ) ∈ R := Finset.mem_filter.mpr ⟨hmem_roots, by simpa using hs.2⟩
    have hR_ne : R.Nonempty := ⟨(s : ℂ), hmem_R⟩
    have hs_le_sup : s ≤ R.sup' hR_ne (fun z ↦ z.re) := by
      have hle := Finset.le_sup' (f := fun z : ℂ ↦ z.re) hmem_R
      simpa only [Complex.ofReal_re] using hle
    have hsup_lt_one : R.sup' hR_ne (fun z ↦ z.re) < 1 :=
      (Finset.sup'_lt_iff hR_ne).mpr fun z hz ↦ (Finset.mem_filter.mp hz).2
    have hε_eq : ε = max 0 ((R.sup' hR_ne (fun z ↦ z.re) + 1) / 2) := by
      dsimp [ε]; exact dite_eq_left hR_ne
    have hlt_ε : s < ε := by
      rw [hε_eq]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact not_lt_of_ge hs.1 hlt_ε
  let α : ℝ → ℂ := fun t ↦ ((ε + (1 - ε) * t : ℝ) : ℂ)
  let ψ : ℝ → (Fin (d + 1) → ℂ) := fun t ↦ perturbationLineCoeffs d f (α t)
  have hψ_an : ∀ t : ℝ, AnalyticAt ℝ ψ t := by
    intro t
    have haff : AnalyticAt ℝ (fun u : ℝ ↦ ε + (1 - ε) * u) t :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have hα : AnalyticAt ℝ α t := (Complex.ofRealCLM.analyticAt _).comp haff
    have hα1 : AnalyticAt ℝ (fun u : ℝ ↦ 1 - α u) t := analyticAt_const.sub hα
    have hLp : AnalyticAt ℝ (fun z : ℂ ↦ z • p) (1 - α t) :=
      ((ContinuousLinearMap.toSpanSingleton ℂ p).restrictScalars ℝ).analyticAt _
    have hLq : AnalyticAt ℝ (fun z : ℂ ↦ z • q) (α t) :=
      ((ContinuousLinearMap.toSpanSingleton ℂ q).restrictScalars ℝ).analyticAt _
    exact (hLp.comp_of_eq hα1 rfl).add (hLq.comp_of_eq hα rfl)
  refine ⟨ψ, hψ_an, fun t _ ↦ hψ_an t, ?_, ?_, ?_⟩
  · have hα1 : α 1 = 1 := by
      dsimp [α]
      have : ε + (1 - ε) * (1 : ℝ) = 1 := by ring
      rw [this, Complex.ofReal_one]
    simp [ψ, hα1, perturbationLineCoeffs_def]
  · intro t
    exact perturbationLineCoeffs_last hd f (α t)
  · intro t ht
    rw [sigmaSet_eq_complexZeroSet, mem_complexZeroSet]
    dsimp [ψ]
    rw [← hh_eval]
    have hs_mem : ε + (1 - ε) * t ∈ Ico ε 1 := by
      have h1ε : 0 < 1 - ε := by linarith
      constructor
      · nlinarith [ht.1]
      · nlinarith [ht.2]
    exact havoid (ε + (1 - ε) * t) hs_mem

/-- Existence of a complex root for every polynomial of degree `d ≥ 1`, including `f ∈ Σ_d`, proved
via perturbation paths, global root curves on `[0, 1)`, and compactness of the incidence graph
`homotopyGraph d ψ (Icc 0 1)`. -/
theorem exists_root_of_mem_sigmaSet {d : ℕ} (hd : 1 ≤ d) {f : ℂ[X]} (hdeg : f.natDegree = d) :
    ∃ ρ : ℂ, f.IsRoot ρ := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hfd : f.coeff d ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hf_ne
    rwa [leadingCoeff, hdeg] at this
  obtain ⟨ψ, -, hψ_an, hψ1, hψ_lead, hψ_ns⟩ :=
    exists_perturbation_path_avoiding_sigmaSet hd hdeg
  have hg_deg : (polyOfCoeffs d (ψ 0)).natDegree = d :=
    (notMem_sigmaSet_all_roots_nonDegenerate hd (hψ_ns 0 ⟨le_rfl, zero_lt_one⟩)).1
  have hg_ne : polyOfCoeffs d (ψ 0) ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hg_deg; omega
  have hg_card : Nat.card {ζ : ℂ | (polyOfCoeffs d (ψ 0)).IsRoot ζ} = d := by
    have h0ns : coeffsOfPoly d (polyOfCoeffs d (ψ 0)) ∉ sigmaSet d := by
      simpa using hψ_ns 0 ⟨le_rfl, zero_lt_one⟩
    exact (fundamental_theorem_of_algebra_notMem_sigmaSet hd hg_deg h0ns).1
  obtain ⟨ζ₀, hinj₀, hroot₀⟩ := exists_injective_roots_of_card_eq hg_ne hg_card
  obtain ⟨χ, -, -, hχ_sol, -, -⟩ :=
    exists_global_analytic_root_curves_Ico hd (hψ_an.mono Ico_subset_Icc_self) hψ_ns hinj₀ hroot₀
  have hK : IsCompact (homotopyGraph d ψ (Icc 0 1)) :=
    isCompact_homotopyGraph_Icc hd zero_le_one hψ_an.continuousOn
      (fun t _ ↦ by rw [hψ_lead t]; exact hfd)
  let j₀ : Fin d := ⟨0, hd⟩
  let seq : ℕ → ℝ × ℂ := fun n ↦
    (1 - 1 / ((n : ℝ) + 2), χ j₀ (1 - 1 / ((n : ℝ) + 2)))
  have ht_Ico : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ∈ Ico (0 : ℝ) 1 := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hpos]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hseq_mem : ∀ n, seq n ∈ homotopyGraph d ψ (Icc 0 1) := fun n ↦ by
    rw [mem_homotopyGraph_iff]
    exact ⟨Ico_subset_Icc_self (ht_Ico n), hχ_sol _ (ht_Ico n) j₀⟩
  obtain ⟨⟨t_lim, ρ⟩, hp_mem, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hseq_mem
  have ht_lim_one : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hdiv' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine hdiv.congr fun n ↦ ?_
      push_cast
      ring_nf
    simpa using tendsto_const_nhds.sub hdiv'
  have ht_sub : Tendsto (fun k ↦ (seq (φ k)).1) atTop (𝓝 t_lim) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have ht_eq : t_lim = 1 :=
    tendsto_nhds_unique ht_sub (ht_lim_one.comp hφ_mono.tendsto_atTop)
  rw [mem_homotopyGraph_iff, ht_eq, hψ1, polyOfCoeffs_coeffsOfPoly hdeg.le] at hp_mem
  exact ⟨ρ, hp_mem.2⟩

/-- Every complex polynomial of degree `d ≥ 1` has at least one complex root. -/
theorem fundamental_theorem_of_algebra_exists_root {f : ℂ[X]} (hd : 1 ≤ f.natDegree) :
    ∃ ρ : ℂ, f.IsRoot ρ :=
  exists_root_of_mem_sigmaSet hd rfl

/-- **The Fundamental Theorem of Algebra (BCSS homotopy proof)**: every univariate complex
polynomial `f ∈ ℂ[X]` of degree `d ≥ 1` has exactly `d` roots in `ℂ`, counting multiplicities. -/
theorem fundamental_theorem_of_algebra {d : ℕ} (hd : 1 ≤ d) {f : ℂ[X]} (hdeg : f.natDegree = d) :
    f.roots.card = d := by
  have hmain : ∀ n : ℕ, ∀ g : ℂ[X], g ≠ 0 → g.natDegree = n → g.roots.card = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro g hg_ne hg_deg
        rcases n with _ | _ | k
        · have hg_C : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hg_deg
          rw [hg_C, roots_C, Multiset.card_zero]
        · exact (fundamental_theorem_of_algebra_deg_one hg_deg).2.2.2
        · by_cases hns : coeffsOfPoly (k + 2) g ∉ sigmaSet (k + 2)
          · exact (fundamental_theorem_of_algebra_notMem_sigmaSet (by omega) hg_deg hns).2
          · obtain ⟨ρ, hρ⟩ := exists_root_of_mem_sigmaSet (by omega) hg_deg
            let μ : ℕ := g.rootMultiplicity ρ
            have hμ_pos : 1 ≤ μ := (rootMultiplicity_pos hg_ne).mpr hρ
            obtain ⟨q, hg_eq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg_ne ρ
            have hq_ne : q ≠ 0 := fun hq0 ↦ hndvd (hq0 ▸ dvd_zero _)
            have hpow_ne : (X - C ρ) ^ μ ≠ 0 := pow_ne_zero μ (X_sub_C_ne_zero ρ)
            have hdeg_add : g.natDegree = μ + q.natDegree := by
              rw [hg_eq, natDegree_mul hpow_ne hq_ne, natDegree_pow, natDegree_X_sub_C, mul_one]
            have hq_lt : q.natDegree < k + 2 := by omega
            have hq_card : q.roots.card = q.natDegree := ih q.natDegree hq_lt q hq_ne rfl
            rw [hg_eq, roots_mul (mul_ne_zero hpow_ne hq_ne), Multiset.card_add,
              roots_pow, roots_X_sub_C, Multiset.card_nsmul, Multiset.card_singleton, mul_one,
              hq_card]
            omega
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  exact hmain d f hf_ne hdeg

/-- Multiplicity-sum form of the Fundamental Theorem of Algebra: the sum of root multiplicities
over all distinct roots of a polynomial `f` of degree `d ≥ 1` equals `d`. -/
theorem fundamental_theorem_of_algebra_sum_rootMultiplicity {d : ℕ} (hd : 1 ≤ d) {f : ℂ[X]}
    (hdeg : f.natDegree = d) :
    ∑ ζ ∈ f.roots.toFinset, f.rootMultiplicity ζ = d := by
  classical
  calc
    ∑ ζ ∈ f.roots.toFinset, f.rootMultiplicity ζ
      = ∑ ζ ∈ f.roots.toFinset, f.roots.count ζ := by
          refine Finset.sum_congr rfl fun ζ _ ↦ (count_roots f).symm
    _ = f.roots.card := Multiset.toFinset_sum_count_eq f.roots
    _ = d := fundamental_theorem_of_algebra hd hdeg

/-- Complete linear factorization over `ℂ` deduced from the BCSS proof of the Fundamental Theorem
of Algebra without importing `Complex.isAlgClosed`. -/
theorem fundamental_theorem_of_algebra_factorization (f : ℂ[X]) :
    f = C f.leadingCoeff * (f.roots.map fun ζ ↦ X - C ζ).prod := by
  have hcard : f.roots.card = f.natDegree := by
    rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
    · have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero h0
      rw [h0, hfC, roots_C, Multiset.card_zero]
    · exact fundamental_theorem_of_algebra hpos rfl
  exact (C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm

end PerturbationAndFTA

end Papers.arxiv_2406_12198
