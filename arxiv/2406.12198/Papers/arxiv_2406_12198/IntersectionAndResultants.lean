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

public import Papers.arxiv_2406_12198.FundamentalTheorem

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed

/-!
# Geometric Intersection Multiplicity and Resultant/Discriminant Equivalences

This module formalizes Section 3 and the Appendix proof of the resultant converse from
J. Maurice Rojas, *On the BCSS Proof of the Fundamental Theorem of Algebra* (`arXiv:2406.12198`),
under standard Lean axioms and without importing `Complex.isAlgClosed`.

## Main declarations

* **Geometric intersection multiplicity and path independence**:
  - `geomIntersectionMult`: the number of root-curve limit endpoints coinciding with `ρ ∈ ℂ`.
  - `exists_unique_limit_of_root_curve_Ico`: every continuous root curve `χ_j` on `[0, 1)` along
    a continuous path `ψ` with nonvanishing leading coefficient on `[0, 1]` converges to a unique
    root `ρ_j` of `polyOfCoeffs d (ψ 1)` as `t → 1⁻`.
  - `factorization_from_root_curve_limits`: taking the `t → 1⁻` limit recovers the linear
    factorization `f = C (f.coeff d) * ∏ j, (X - C (endpoints j))`.
  - `geomIntersectionMult_eq_rootMultiplicity`: the geometric intersection multiplicity equals
    the algebraic multiplicity `f.rootMultiplicity ρ` for every `ρ ∈ ℂ`.
  - `geomIntersectionMult_path_independent`: path independence of geometric intersection
    multiplicity across all paths avoiding `Σ_d` on `[0, 1)` and ending at `f`.
  - `exists_root_curves_geomIntersectionMult_eq_rootMultiplicity`: every polynomial `f` of degree
    `d ≥ 1` admits an analytic path `ψ` avoiding `Σ_d` on `[0, 1)` and `d` analytic root curves
    whose `t → 1⁻` limits realize `f.rootMultiplicity`.
* **Resultant converse and full discriminant equivalences**:
  - `sylResultant_eq_zero_exists_common_root`: vanishing resultant with nonzero leading
    coefficients `f.coeff d * g.coeff e ≠ 0` implies existence of a common complex root.
  - `sylResultant_eq_zero_iff_exists_common_root`: full equivalence between `Res_{d,e}(f, g) = 0`
    and existence of a common complex root.
  - `discrMvPoly_eq_zero_iff_exists_isDegenerateRoot`: for `d ≥ 2` and `γ_d ≠ 0`,
    `Δ_d(γ) = 0` if and only if `polyOfCoeffs d γ` has a degenerate complex root.
  - `mem_sigmaSet_iff_leading_zero_or_degenerate`: for `d ≥ 2`, `γ ∈ Σ_d` if and only if either
    `γ_d = 0` or `polyOfCoeffs d γ` has a degenerate complex root.

## Source correspondence

* `main.tex`:
  - Section 3 (geometric intersection multiplicity and path independence, lines 569--581):
    `geomIntersectionMult`, `exists_unique_limit_of_root_curve_Ico`,
    `geomIntersectionMult_eq_rootMultiplicity`, `geomIntersectionMult_path_independent`,
    `exists_root_curves_geomIntersectionMult_eq_rootMultiplicity`.
  - Section 3 (`\label{lemma:conv}`, lines 585--590) and Appendix (lines 704--721):
    `sylResultant_eq_zero_exists_common_root`, `sylResultant_eq_zero_iff_exists_common_root`,
    `discrMvPoly_eq_zero_iff_exists_isDegenerateRoot`,
    `mem_sigmaSet_iff_leading_zero_or_degenerate`.
-/

public section

assert_not_exists Complex.isAlgClosed

open Filter Metric Polynomial Set Topology
open scoped Matrix Polynomial

namespace Papers.arxiv_2406_12198

/-! ### Geometric Intersection Multiplicity and Path Independence -/

section GeometricMultiplicity

/-- The geometric intersection multiplicity of `ρ : ℂ` with respect to an endpoint family
`endpoints : Fin d → ℂ`: the number of indices `j : Fin d` whose root curve terminates at `ρ`. -/
noncomputable def geomIntersectionMult {d : ℕ} (endpoints : Fin d → ℂ) (ρ : ℂ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin d ↦ endpoints j = ρ).card

/-- Definitional unfolding of `geomIntersectionMult`. -/
lemma geomIntersectionMult_def {d : ℕ} (endpoints : Fin d → ℂ) (ρ : ℂ) :
    geomIntersectionMult endpoints ρ =
      @Finset.card (Fin d) (@Finset.filter (Fin d) (fun j ↦ endpoints j = ρ)
        (Classical.decPred _) Finset.univ) := by
  rw [geomIntersectionMult]

/-- `geomIntersectionMult endpoints ρ` equals the multiplicity of `ρ` in the image multiset
`Finset.univ.val.map endpoints`. -/
theorem geomIntersectionMult_eq_count {d : ℕ} (endpoints : Fin d → ℂ) (ρ : ℂ) :
    geomIntersectionMult endpoints ρ = (Finset.univ.val.map endpoints).count ρ := by
  classical
  rw [geomIntersectionMult_def]
  have h1 : (Finset.univ.val.map endpoints).count ρ =
      (Finset.univ.val.filter fun j : Fin d ↦ endpoints j = ρ).card := by
    rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
    congr 1
    ext j
    simp [eq_comm]
  rw [h1, Finset.card_def, Finset.filter_val]

/-- Helper: given a continuous root curve `γ` on `[0, 1)` along a continuous homotopy `ψ` on
`[0, 1]` with nonvanishing leading coefficient on `[0, 1]` and `ψ 1 = coeffsOfPoly d f`, for every
`ε > 0` the curve eventually stays in the union of `ε`-balls around the roots of `f`. -/
private lemma eventually_mem_iUnion_ball_roots {d : ℕ} (hd : 1 ≤ d) {f : ℂ[X]}
    (hdeg : f.natDegree = d) {ψ : ℝ → (Fin (d + 1) → ℂ)} (hψ : ContinuousOn ψ (Icc 0 1))
    (hψ1 : ψ 1 = coeffsOfPoly d f) (hlead : ∀ t ∈ Icc (0 : ℝ) 1, ψ t (Fin.last d) ≠ 0)
    {γ : ℝ → ℂ} (hγ_root : ∀ t ∈ Ico (0 : ℝ) 1, (polyOfCoeffs d (ψ t)).IsRoot (γ t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico t₀ 1,
      ∃ r ∈ f.roots.toFinset, γ t ∈ Metric.ball r ε := by
  classical
  by_contra hno
  push Not at hno
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hpick : ∀ n : ℕ, ∃ t ∈ Ico (1 - 1 / ((n : ℝ) + 2)) 1,
      ∀ r ∈ f.roots.toFinset, γ t ∉ Metric.ball r ε := by
    intro n
    have ht0 : 1 - 1 / ((n : ℝ) + 2) ∈ Ico (0 : ℝ) 1 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one hpos]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlt : 0 < 1 / ((n : ℝ) + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
    exact hno _ ht0
  choose t_seq ht_seq_mem ht_seq_out using hpick
  have ht_Ico : ∀ n, t_seq n ∈ Ico (0 : ℝ) 1 := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hpos]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by linarith [(ht_seq_mem n).1], (ht_seq_mem n).2⟩
  have hK : IsCompact (homotopyGraph d ψ (Icc 0 1)) :=
    isCompact_homotopyGraph_Icc hd zero_le_one hψ hlead
  have hseq_mem : ∀ n, (t_seq n, γ (t_seq n)) ∈ homotopyGraph d ψ (Icc 0 1) := fun n ↦ by
    rw [mem_homotopyGraph_iff]
    exact ⟨Ico_subset_Icc_self (ht_Ico n), hγ_root (t_seq n) (ht_Ico n)⟩
  obtain ⟨⟨t_lim, ρ⟩, hp_mem, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hseq_mem
  have ht_lower : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hdiv' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      hdiv.congr fun n ↦ by push_cast; ring_nf
    simpa using tendsto_const_nhds.sub hdiv'
  have ht_lim1 : Tendsto t_seq atTop (𝓝 (1 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ht_lower tendsto_const_nhds
      (fun n ↦ (ht_seq_mem n).1) (fun n ↦ (ht_seq_mem n).2.le)
  have ht_sub : Tendsto (fun k ↦ t_seq (φ k)) atTop (𝓝 t_lim) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have ht_eq : t_lim = 1 := tendsto_nhds_unique ht_sub (ht_lim1.comp hφ_mono.tendsto_atTop)
  rw [mem_homotopyGraph_iff, ht_eq, hψ1, polyOfCoeffs_coeffsOfPoly hdeg.le] at hp_mem
  have hρ_mem : ρ ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hf_ne]
    exact hp_mem.2
  have hγ_sub : Tendsto (fun k ↦ γ (t_seq (φ k))) atTop (𝓝 ρ) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hev : ∀ᶠ k in atTop, γ (t_seq (φ k)) ∈ Metric.ball ρ ε :=
    hγ_sub.eventually (Metric.ball_mem_nhds ρ hε)
  obtain ⟨k, hk⟩ := hev.exists
  exact ht_seq_out (φ k) ρ hρ_mem hk

/-- Every continuous root curve `γ` on `[0, 1)` along a continuous path `ψ` on `[0, 1]` with
nonvanishing leading coefficient and endpoint `ψ 1 = coeffsOfPoly d f` converges as `t → 1⁻` to a
unique root `ρ` of `f`. -/
theorem exists_unique_limit_of_root_curve_Ico {d : ℕ} (hd : 1 ≤ d) {f : ℂ[X]}
    (hdeg : f.natDegree = d) {ψ : ℝ → (Fin (d + 1) → ℂ)} (hψ : ContinuousOn ψ (Icc 0 1))
    (hψ1 : ψ 1 = coeffsOfPoly d f) (hlead : ∀ t ∈ Icc (0 : ℝ) 1, ψ t (Fin.last d) ≠ 0)
    {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (Ico 0 1))
    (hγ_root : ∀ t ∈ Ico (0 : ℝ) 1, (polyOfCoeffs d (ψ t)).IsRoot (γ t)) :
    ∃ ρ : ℂ, f.IsRoot ρ ∧ Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 ρ) := by
  classical
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  let R : Finset ℂ := f.roots.toFinset
  let P : Finset (ℂ × ℂ) := (R ×ˢ R).filter fun p ↦ p.1 ≠ p.2
  let δ : ℝ := if hP : P.Nonempty then (P.inf' hP fun p ↦ dist p.1 p.2) / 3 else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hP
    · have hinf : 0 < P.inf' hP fun p ↦ dist p.1 p.2 := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact dist_pos.mpr (Finset.mem_filter.mp hp).2
      linarith
    · exact one_pos
  have hdisj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
      Disjoint (Metric.ball r₁ δ) (Metric.ball r₂ δ) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hp : (r₁, r₂) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr₁, hr₂⟩, hne⟩
    have hP : P.Nonempty := ⟨(r₁, r₂), hp⟩
    have hδ_eq : δ = (P.inf' hP fun p ↦ dist p.1 p.2) / 3 := by
      dsimp [δ]; exact dite_eq_left hP
    have hle : P.inf' hP (fun p ↦ dist p.1 p.2) ≤ dist r₁ r₂ :=
      Finset.inf'_le (f := fun p : ℂ × ℂ ↦ dist p.1 p.2) hp
    have htri : dist r₁ r₂ ≤ dist r₁ z + dist z r₂ := dist_triangle r₁ z r₂
    rw [dist_comm r₁ z] at htri
    have h1 : dist z r₁ < δ := Metric.mem_ball.mp hz₁
    have h2 : dist z r₂ < δ := Metric.mem_ball.mp hz₂
    linarith
  obtain ⟨t₀, ht₀, hnear₀⟩ :=
    eventually_mem_iUnion_ball_roots hd hdeg hψ hψ1 hlead hγ_root hδ_pos
  obtain ⟨r₀, hr₀, hγt₀⟩ := hnear₀ t₀ ⟨le_rfl, ht₀.2⟩
  let U : Set ℂ := Metric.ball r₀ δ
  let V : Set ℂ := ⋃ r ∈ R.erase r₀, Metric.ball r δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hUV_disj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro z hzU hzV
    rcases Set.mem_iUnion₂.mp hzV with ⟨r, hr, hzB⟩
    have hne : r₀ ≠ r := (Finset.mem_erase.mp hr).1.symm
    exact Set.disjoint_left.mp (hdisj r₀ hr₀ r (Finset.mem_of_mem_erase hr) hne) hzU hzB
  have himg_sub : γ '' Ico t₀ 1 ⊆ U ∪ V := by
    rintro z ⟨t, ht, rfl⟩
    obtain ⟨r, hr, hzB⟩ := hnear₀ t ht
    by_cases hrr₀ : r = r₀
    · exact Or.inl (by subst hrr₀; exact hzB)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hrr₀, hr⟩) hzB)
  have hIco_sub : Ico t₀ 1 ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_left ht₀.1
  have hconn : IsPreconnected (γ '' Ico t₀ 1) :=
    (isConnected_Ico ht₀.2).isPreconnected.image γ (hγ_cont.mono hIco_sub)
  have hneU : (γ '' Ico t₀ 1 ∩ U).Nonempty := ⟨γ t₀, ⟨t₀, ⟨le_rfl, ht₀.2⟩, rfl⟩, hγt₀⟩
  have hstay : γ '' Ico t₀ 1 ⊆ U :=
    hconn.subset_left_of_subset_union hU_open hV_open hUV_disj himg_sub hneU
  refine ⟨r₀, (mem_roots hf_ne).mp (Multiset.mem_toFinset.mp hr₀), ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε' : ℝ := min ε δ
  have hε'_pos : 0 < ε' := lt_min hε hδ_pos
  obtain ⟨t₁, ht₁, hnear₁⟩ :=
    eventually_mem_iUnion_ball_roots hd hdeg hψ hψ1 hlead hγ_root hε'_pos
  have hmax_lt : max t₀ t₁ < 1 := max_lt ht₀.2 ht₁.2
  refine Filter.eventually_of_mem (Ioo_mem_nhdsLT hmax_lt) fun t ht ↦ ?_
  have ht_t₀ : t ∈ Ico t₀ 1 := ⟨(le_max_left _ _).trans ht.1.le, ht.2⟩
  have ht_t₁ : t ∈ Ico t₁ 1 := ⟨(le_max_right _ _).trans ht.1.le, ht.2⟩
  have hmemU : γ t ∈ Metric.ball r₀ δ := hstay ⟨t, ht_t₀, rfl⟩
  obtain ⟨r, hr, hmem_r⟩ := hnear₁ t ht_t₁
  have hmem_rδ : γ t ∈ Metric.ball r δ := Metric.ball_subset_ball (min_le_right _ _) hmem_r
  have hrr₀ : r = r₀ := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj r hr r₀ hr₀ hne) hmem_rδ hmemU
  subst hrr₀
  exact lt_of_lt_of_le (Metric.mem_ball.mp hmem_r) (min_le_left _ _)

/-- Helper: a polynomial `p` of degree `d` with `d` distinct roots `r : Fin d → ℂ` factors as
`C (p.coeff d) * ∏ j, (X - C (r j))`. -/
private lemma eq_C_coeff_mul_prod_X_sub_C_of_distinct_roots {d : ℕ} (hd : 1 ≤ d) {p : ℂ[X]}
    (hdeg : p.natDegree = d) {r : Fin d → ℂ} (hinj : Function.Injective r)
    (hroot : ∀ j : Fin d, p.IsRoot (r j)) :
    p = C (p.coeff d) * ∏ j : Fin d, (X - C (r j)) := by
  have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hlead : p.coeff d ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hp_ne
    rwa [leadingCoeff, hdeg] at this
  let P : ℂ[X] := ∏ j : Fin d, (X - C (r j))
  let q : ℂ[X] := C (p.coeff d) * P
  have hmonic : P.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (r j)
  have hdeg_prod : P.natDegree = d := by
    dsimp [P]
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (r j)]
    simp
  have hdeg_q : q.natDegree = d := by
    dsimp [q]
    rw [natDegree_C_mul hlead, hdeg_prod]
  have hcoeff_q : q.coeff d = p.coeff d := by
    dsimp [q]
    rw [coeff_C_mul, ← hdeg_prod, ← leadingCoeff, hmonic.leadingCoeff, mul_one]
  by_contra hne
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg_le : (p - q).natDegree ≤ d :=
    (natDegree_sub_le p q).trans (max_le hdeg.le hdeg_q.le)
  have hsub_coeff_d : (p - q).coeff d = 0 := by rw [coeff_sub, hcoeff_q, sub_self]
  have hsub_deg_lt : (p - q).natDegree < d := by
    refine lt_of_le_of_ne hsub_deg_le fun heq ↦ ?_
    have := leadingCoeff_ne_zero.mpr hsub_ne
    rw [leadingCoeff, heq] at this
    exact this hsub_coeff_d
  have hsub_roots : ∀ j : Fin d, (p - q).IsRoot (r j) := fun j ↦ by
    rw [IsRoot.def, eval_sub, hroot j]
    have hqj : q.eval (r j) = 0 := by
      dsimp [q, P]
      rw [eval_mul, eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
    rw [hqj, sub_self]
  have hfin_le := (finite_roots_card_le_natDegree_field hsub_ne).2
  have hrange_sub : Set.range r ⊆ {z : ℂ | (p - q).IsRoot z} := by
    rintro z ⟨j, rfl⟩
    exact hsub_roots j
  have hcard_ge : d ≤ Nat.card {z : ℂ | (p - q).IsRoot z} := by
    have hfin := (finite_roots_card_le_natDegree_field hsub_ne).1
    rw [Nat.card_coe_set_eq]
    calc
      d = Nat.card (Fin d) := (Nat.card_fin d).symm
      _ = (Set.range r).ncard := (Set.ncard_range_of_injective hinj).symm
      _ ≤ {z : ℂ | (p - q).IsRoot z}.ncard := Set.ncard_le_ncard hrange_sub hfin
  omega

/-- Taking the `t → 1⁻` limit of `d` pairwise-distinct root curves `χ_j` along a continuous path `ψ`
ending at `f` recovers the complete linear factorization of `f` in terms of the limit endpoints. -/
theorem factorization_from_root_curve_limits {d : ℕ} (hd : 1 ≤ d) {f : ℂ[X]}
    (hdeg : f.natDegree = d) {ψ : ℝ → (Fin (d + 1) → ℂ)}
    (hψ_tendsto : Tendsto ψ (𝓝[<] (1 : ℝ)) (𝓝 (coeffsOfPoly d f)))
    (hlead_Ico : ∀ t ∈ Ico (0 : ℝ) 1, ψ t (Fin.last d) ≠ 0)
    {χ : Fin d → ℝ → ℂ}
    (hχ_root : ∀ t ∈ Ico (0 : ℝ) 1, ∀ j : Fin d, (polyOfCoeffs d (ψ t)).IsRoot (χ j t))
    (hχ_inj : ∀ t ∈ Ico (0 : ℝ) 1, Function.Injective (fun j ↦ χ j t))
    {endpoints : Fin d → ℂ}
    (hχ_lim : ∀ j : Fin d, Tendsto (χ j) (𝓝[<] (1 : ℝ)) (𝓝 (endpoints j))) :
    f = C (f.coeff d) * ∏ j : Fin d, (X - C (endpoints j)) := by
  refine Polynomial.funext fun z ↦ ?_
  have h_lhs : Tendsto (fun t : ℝ ↦ (polyOfCoeffs d (ψ t)).eval z) (𝓝[<] (1 : ℝ))
      (𝓝 (f.eval z)) := by
    have hsum : Tendsto (fun t : ℝ ↦ ∑ i : Fin (d + 1), ψ t i * z ^ (i : ℕ)) (𝓝[<] (1 : ℝ))
        (𝓝 (∑ i : Fin (d + 1), coeffsOfPoly d f i * z ^ (i : ℕ))) :=
      tendsto_finsetSum _ fun i _ ↦
        (((continuous_apply i).tendsto _).comp hψ_tendsto).mul tendsto_const_nhds
    have hfev : ∑ i : Fin (d + 1), coeffsOfPoly d f i * z ^ (i : ℕ) = f.eval z := by
      rw [← eval_polyOfCoeffs, polyOfCoeffs_coeffsOfPoly hdeg.le]
    rw [hfev] at hsum
    exact hsum.congr fun t ↦ (eval_polyOfCoeffs d (ψ t) z).symm
  have h_rhs : Tendsto (fun t : ℝ ↦ ψ t (Fin.last d) * ∏ j : Fin d, (z - χ j t))
      (𝓝[<] (1 : ℝ)) (𝓝 (f.coeff d * ∏ j : Fin d, (z - endpoints j))) := by
    have hlead_lim : Tendsto (fun t : ℝ ↦ ψ t (Fin.last d)) (𝓝[<] (1 : ℝ)) (𝓝 (f.coeff d)) := by
      simpa [Function.comp_def] using ((continuous_apply (Fin.last d)).tendsto _).comp hψ_tendsto
    have hprod_lim : Tendsto (fun t : ℝ ↦ ∏ j : Fin d, (z - χ j t)) (𝓝[<] (1 : ℝ))
        (𝓝 (∏ j : Fin d, (z - endpoints j))) :=
      tendsto_finsetProd _ fun j _ ↦ tendsto_const_nhds.sub (hχ_lim j)
    exact hlead_lim.mul hprod_lim
  have hev_eq : (fun t : ℝ ↦ (polyOfCoeffs d (ψ t)).eval z) =ᶠ[𝓝[<] (1 : ℝ)]
      fun t : ℝ ↦ ψ t (Fin.last d) * ∏ j : Fin d, (z - χ j t) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ ?_
    dsimp only
    have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hdeg_t : (polyOfCoeffs d (ψ t)).natDegree = d :=
      natDegree_polyOfCoeffs_eq (hlead_Ico t ht_Ico)
    have hfac := eq_C_coeff_mul_prod_X_sub_C_of_distinct_roots hd hdeg_t
      (hχ_inj t ht_Ico) (hχ_root t ht_Ico)
    have hcoeff_t : (polyOfCoeffs d (ψ t)).coeff d = ψ t (Fin.last d) := by
      rw [coeff_polyOfCoeffs, dite_eq_left le_rfl]
      rfl
    conv_lhs => rw [hfac]
    rw [hcoeff_t, eval_mul, eval_C, eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  have heq : f.eval z = f.coeff d * ∏ j : Fin d, (z - endpoints j) :=
    tendsto_nhds_unique (h_lhs.congr' hev_eq) h_rhs
  rw [heq, eval_mul, eval_C, eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- Equivalence of geometric and algebraic multiplicity: for any family of `d` pairwise-distinct
root curves `χ` along a path `ψ` tending to `f` with nonvanishing leading coefficient on `[0, 1)`,
the geometric intersection multiplicity `geomIntersectionMult endpoints ρ` equals
`f.rootMultiplicity ρ` for every `ρ ∈ ℂ`. -/
theorem geomIntersectionMult_eq_rootMultiplicity {d : ℕ} (hd : 1 ≤ d) {f : ℂ[X]}
    (hdeg : f.natDegree = d) {ψ : ℝ → (Fin (d + 1) → ℂ)}
    (hψ_tendsto : Tendsto ψ (𝓝[<] (1 : ℝ)) (𝓝 (coeffsOfPoly d f)))
    (hlead_Ico : ∀ t ∈ Ico (0 : ℝ) 1, ψ t (Fin.last d) ≠ 0)
    {χ : Fin d → ℝ → ℂ}
    (hχ_root : ∀ t ∈ Ico (0 : ℝ) 1, ∀ j : Fin d, (polyOfCoeffs d (ψ t)).IsRoot (χ j t))
    (hχ_inj : ∀ t ∈ Ico (0 : ℝ) 1, Function.Injective (fun j ↦ χ j t))
    {endpoints : Fin d → ℂ}
    (hχ_lim : ∀ j : Fin d, Tendsto (χ j) (𝓝[<] (1 : ℝ)) (𝓝 (endpoints j)))
    (ρ : ℂ) :
    geomIntersectionMult endpoints ρ = f.rootMultiplicity ρ := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hfd : f.coeff d ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hf_ne
    rwa [leadingCoeff, hdeg] at this
  have hfac := factorization_from_root_curve_limits hd hdeg hψ_tendsto hlead_Ico
    hχ_root hχ_inj hχ_lim
  have hroots : f.roots = Finset.univ.val.map endpoints := by
    conv_lhs => rw [hfac]
    rw [roots_C_mul _ hfd, roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero _)]
    simp [roots_X_sub_C]
  rw [geomIntersectionMult_eq_count, ← hroots, count_roots]

/-- Path independence of geometric intersection multiplicity: any two paths `ψ₁, ψ₂` tending to `f`
with nonvanishing leading coefficients on `[0, 1)` and pairwise-distinct root curves `χ₁, χ₂`
yield the exact same geometric intersection multiplicity at every `ρ ∈ ℂ`. -/
theorem geomIntersectionMult_path_independent {d : ℕ} (hd : 1 ≤ d) {f : ℂ[X]}
    (hdeg : f.natDegree = d)
    {ψ₁ ψ₂ : ℝ → (Fin (d + 1) → ℂ)}
    (hψ₁ : Tendsto ψ₁ (𝓝[<] (1 : ℝ)) (𝓝 (coeffsOfPoly d f)))
    (hψ₂ : Tendsto ψ₂ (𝓝[<] (1 : ℝ)) (𝓝 (coeffsOfPoly d f)))
    (hlead₁ : ∀ t ∈ Ico (0 : ℝ) 1, ψ₁ t (Fin.last d) ≠ 0)
    (hlead₂ : ∀ t ∈ Ico (0 : ℝ) 1, ψ₂ t (Fin.last d) ≠ 0)
    {χ₁ χ₂ : Fin d → ℝ → ℂ}
    (hχ₁_root : ∀ t ∈ Ico (0 : ℝ) 1, ∀ j : Fin d, (polyOfCoeffs d (ψ₁ t)).IsRoot (χ₁ j t))
    (hχ₂_root : ∀ t ∈ Ico (0 : ℝ) 1, ∀ j : Fin d, (polyOfCoeffs d (ψ₂ t)).IsRoot (χ₂ j t))
    (hχ₁_inj : ∀ t ∈ Ico (0 : ℝ) 1, Function.Injective (fun j ↦ χ₁ j t))
    (hχ₂_inj : ∀ t ∈ Ico (0 : ℝ) 1, Function.Injective (fun j ↦ χ₂ j t))
    {endpoints₁ endpoints₂ : Fin d → ℂ}
    (hlim₁ : ∀ j : Fin d, Tendsto (χ₁ j) (𝓝[<] (1 : ℝ)) (𝓝 (endpoints₁ j)))
    (hlim₂ : ∀ j : Fin d, Tendsto (χ₂ j) (𝓝[<] (1 : ℝ)) (𝓝 (endpoints₂ j)))
    (ρ : ℂ) :
    geomIntersectionMult endpoints₁ ρ = geomIntersectionMult endpoints₂ ρ := by
  rw [geomIntersectionMult_eq_rootMultiplicity hd hdeg hψ₁ hlead₁ hχ₁_root hχ₁_inj hlim₁ ρ,
    geomIntersectionMult_eq_rootMultiplicity hd hdeg hψ₂ hlead₂ hχ₂_root hχ₂_inj hlim₂ ρ]

/-- Existence of a geometric intersection multiplicity realization for every polynomial `f` of
degree `d ≥ 1`: there exist a real-analytic path `ψ` on `[0, 1]` avoiding `Σ_d` on `[0, 1)` with
`ψ 1 = coeffsOfPoly d f`, `d` pairwise-disjoint real-analytic root curves `χ` on `[0, 1)`, and
unique `t → 1⁻` limit endpoints realizing `f.rootMultiplicity ρ` for every `ρ ∈ ℂ`. -/
theorem exists_root_curves_geomIntersectionMult_eq_rootMultiplicity {d : ℕ} (hd : 1 ≤ d)
    {f : ℂ[X]} (hdeg : f.natDegree = d) :
    ∃ ψ : ℝ → (Fin (d + 1) → ℂ), ∃ χ : Fin d → ℝ → ℂ, ∃ endpoints : Fin d → ℂ,
      AnalyticOnNhd ℝ ψ (Icc 0 1) ∧
      ψ 1 = coeffsOfPoly d f ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ψ t ∉ sigmaSet d) ∧
      (∀ j : Fin d, AnalyticOnNhd ℝ (χ j) (Ico 0 1)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ j : Fin d, (polyOfCoeffs d (ψ t)).IsRoot (χ j t)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, Function.Injective (fun j ↦ χ j t)) ∧
      (∀ j : Fin d, Tendsto (χ j) (𝓝[<] (1 : ℝ)) (𝓝 (endpoints j))) ∧
      (∀ ρ : ℂ, geomIntersectionMult endpoints ρ = f.rootMultiplicity ρ) := by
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
  obtain ⟨χ, hχ_an, -, hχ_sol, hχ_inj, -⟩ :=
    exists_global_analytic_root_curves_Ico hd (hψ_an.mono Ico_subset_Icc_self) hψ_ns hinj₀ hroot₀
  have hlead_Icc : ∀ t ∈ Icc (0 : ℝ) 1, ψ t (Fin.last d) ≠ 0 := fun t _ ↦ by
    rw [hψ_lead t]; exact hfd
  have hlim_ex : ∀ j : Fin d, ∃ ρ : ℂ, f.IsRoot ρ ∧ Tendsto (χ j) (𝓝[<] (1 : ℝ)) (𝓝 ρ) :=
    fun j ↦ exists_unique_limit_of_root_curve_Ico hd hdeg hψ_an.continuousOn hψ1 hlead_Icc
      (hχ_an j).continuousOn (fun t ht ↦ hχ_sol t ht j)
  choose endpoints _ hχ_lim using hlim_ex
  have hψ_tendsto : Tendsto ψ (𝓝[<] (1 : ℝ)) (𝓝 (coeffsOfPoly d f)) := by
    rw [← hψ1]
    exact (hψ_an 1 (right_mem_Icc.mpr zero_le_one)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  refine ⟨ψ, χ, endpoints, hψ_an, hψ1, hψ_ns, hχ_an, hχ_sol, hχ_inj, hχ_lim, fun ρ ↦ ?_⟩
  exact geomIntersectionMult_eq_rootMultiplicity hd hdeg hψ_tendsto
    (fun t ht ↦ hlead_Icc t (Ico_subset_Icc_self ht)) hχ_sol hχ_inj hχ_lim ρ

end GeometricMultiplicity

/-! ### Resultant Converse and Full Discriminant Equivalences -/

section ResultantConverse

/-- **Converse of the resultant criterion**: if `d, e ≥ 1`, `f.natDegree ≤ d`, `g.natDegree ≤ e`,
`f.coeff d * g.coeff e ≠ 0`, and `Res_{d, e}(f, g) = 0`, then `f` and `g` share a common complex
root `ζ ∈ ℂ`. -/
theorem sylResultant_eq_zero_exists_common_root {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    {f g : ℂ[X]} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e)
    (hlead : f.coeff d * g.coeff e ≠ 0) (hres : sylResultant d e f g = 0) :
    ∃ ζ : ℂ, f.eval ζ = 0 ∧ g.eval ζ = 0 := by
  have hfd : f.coeff d ≠ 0 := (mul_ne_zero_iff.mp hlead).1
  have hge : g.coeff e ≠ 0 := (mul_ne_zero_iff.mp hlead).2
  have hdegf : f.natDegree = d := le_antisymm hf (le_natDegree_of_ne_zero hfd)
  have hdegg : g.natDegree = e := le_antisymm hg (le_natDegree_of_ne_zero hge)
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdegf; omega
  have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdegg; omega
  rw [sylResultant_def] at hres
  have hdetT : (sylMatrix d e f g)ᵀ.det = 0 := by rw [Matrix.det_transpose, hres]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hv_vecMul : Matrix.vecMul v (sylMatrix d e f g) = 0 := by
    simpa [Matrix.mulVec_transpose] using hv_mul
  let α : Fin e → ℂ := fun i ↦ v ⟨(i : ℕ), by omega⟩
  let β : Fin d → ℂ := fun j ↦ v ⟨(j : ℕ) + e, by omega⟩
  have hrow : sylRowVec d e α β = v := by
    ext r
    by_cases hr : (r : ℕ) < e
    · simp [sylRowVec_apply_lt _ _ hr, α]
    · have hrge : e ≤ (r : ℕ) := not_lt.mp hr
      rw [sylRowVec_apply_ge _ _ hrge]
      dsimp [β]
      congr 1
      ext
      simp
      omega
  rw [← hrow, vecMul_sylMatrix_iff_poly_eq hf hg] at hv_vecMul
  let r : ℂ[X] := ∑ i : Fin e, C (α i) * X ^ (i : ℕ)
  let s : ℂ[X] := ∑ j : Fin d, C (β j) * X ^ (j : ℕ)
  have hrs_eq : r * f + s * g = 0 := by
    simpa [r, s] using hv_vecMul
  have hr_coeff : ∀ i : Fin e, r.coeff (i : ℕ) = α i := by
    intro i
    dsimp [r]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      have hne : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
    · simp
  have hs_coeff : ∀ j : Fin d, s.coeff (j : ℕ) = β j := by
    intro j
    dsimp [s]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
    · simp
  have hs_deg : s.natDegree ≤ d - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    dsimp [s]
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [coeff_C_mul_X_pow]
    have hne : n ≠ (j : ℕ) := by omega
    simp [hne]
  have hv_nz : r ≠ 0 ∨ s ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv_ne
    ext k
    by_cases hk : (k : ℕ) < e
    · have h0 : α ⟨(k : ℕ), hk⟩ = 0 := by
        rw [← hr_coeff ⟨(k : ℕ), hk⟩, hboth.1, coeff_zero]
      exact h0
    · have hkge : e ≤ (k : ℕ) := not_lt.mp hk
      have h0 : β ⟨(k : ℕ) - e, by omega⟩ = 0 := by
        rw [← hs_coeff ⟨(k : ℕ) - e, by omega⟩, hboth.2, coeff_zero]
      dsimp [β] at h0
      convert h0 using 2
      ext
      simp
      omega
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_mul, add_zero] at hrs_eq
    have hr0 : r = 0 := (mul_eq_zero.mp hrs_eq).resolve_right hf_ne
    rcases hv_nz with h | h
    · exact h hr0
    · exact h hs0
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_mul, zero_add] at hrs_eq
    have hs0 : s = 0 := (mul_eq_zero.mp hrs_eq).resolve_right hg_ne
    exact hs_ne hs0
  have hmul_eq : r * f = (-s) * g := by
    linear_combination hrs_eq
  by_contra hno
  push Not at hno
  have hle_roots : f.roots ≤ s.roots := by
    rw [Multiset.le_iff_count]
    intro ζ
    by_cases hζ : f.IsRoot ζ
    · have hg_not : ¬ g.IsRoot ζ := fun hgz ↦ hno ζ hζ hgz
      have hg_count : g.roots.count ζ = 0 := by
        rw [count_roots, rootMultiplicity_eq_zero hg_not]
      have hrf_ne : r * f ≠ 0 := mul_ne_zero hr_ne hf_ne
      have hsg_ne : (-s) * g ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs_ne) hg_ne
      have hcount_eq := congrArg (fun p : ℂ[X] ↦ p.roots.count ζ) hmul_eq
      rw [roots_mul hrf_ne, roots_mul hsg_ne, Multiset.count_add, Multiset.count_add,
        roots_neg, hg_count, add_zero] at hcount_eq
      omega
    · have hf_count : f.roots.count ζ = 0 := by
        rw [count_roots, rootMultiplicity_eq_zero hζ]
      omega
  have hcard_f : f.roots.card = d := fundamental_theorem_of_algebra hd hdegf
  have hcard_le : f.roots.card ≤ s.roots.card := Multiset.card_le_card hle_roots
  have hs_roots_le : s.roots.card ≤ s.natDegree := card_roots' s
  omega

/-- **Full resultant equivalence**: for `d, e ≥ 1` and polynomials `f, g ∈ ℂ[X]` of degrees
`≤ d` and `≤ e` with `f.coeff d * g.coeff e ≠ 0`, `Res_{d, e}(f, g) = 0` if and only if `f` and
`g` have a common complex root. -/
theorem sylResultant_eq_zero_iff_exists_common_root {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    {f g : ℂ[X]} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e)
    (hlead : f.coeff d * g.coeff e ≠ 0) :
    sylResultant d e f g = 0 ↔ ∃ ζ : ℂ, f.eval ζ = 0 ∧ g.eval ζ = 0 := by
  constructor
  · exact sylResultant_eq_zero_exists_common_root hd he hf hg hlead
  · intro hex
    by_contra hne
    exact sylResultant_ne_zero_no_common_root (by omega : 0 < d + e) hf hg hne hex

/-- **Full discriminant equivalence**: for `d ≥ 2` and a coefficient vector `γ : Fin (d + 1) → ℂ`
with `γ_d ≠ 0`, `Δ_d(γ) = 0` if and only if `polyOfCoeffs d γ` has a degenerate complex root
(a root of multiplicity `≥ 2`). -/
theorem discrMvPoly_eq_zero_iff_exists_isDegenerateRoot {d : ℕ} (hd : 2 ≤ d)
    {γ : Fin (d + 1) → ℂ} (hlast : γ (Fin.last d) ≠ 0) :
    MvPolynomial.aeval γ (discrMvPoly d) = 0 ↔
      ∃ ζ : ℂ, IsDegenerateRoot (polyOfCoeffs d γ) ζ := by
  set f : ℂ[X] := polyOfCoeffs d γ
  have hdegf : f.natDegree = d := natDegree_polyOfCoeffs_eq hlast
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdegf; omega
  have hdegg : f.derivative.natDegree ≤ d - 1 :=
    (natDegree_derivative_le f).trans (by rw [hdegf])
  have hcoeff_f : f.coeff d = γ (Fin.last d) := by
    rw [coeff_polyOfCoeffs, dite_eq_left le_rfl]
    rfl
  have hcoeff_g : f.derivative.coeff (d - 1) = (d : ℂ) * γ (Fin.last d) := by
    rw [coeff_derivative, show d - 1 + 1 = d by omega, hcoeff_f]
    have hcast : ((d - 1 : ℕ) : ℂ) + 1 = (d : ℂ) := by
      have : (d - 1 : ℕ) + 1 = d := by omega
      exact_mod_cast this
    rw [hcast, mul_comm]
  have hlead_mul : f.coeff d * f.derivative.coeff (d - 1) ≠ 0 := by
    rw [hcoeff_f, hcoeff_g]
    exact mul_ne_zero hlast (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hlast)
  have hres_eq := sylResultant_deriv_eq_mul_discrMvPoly (by omega : 1 ≤ d) γ
  have hres_iff : sylResultant d (d - 1) f f.derivative = 0 ↔
      MvPolynomial.aeval γ (discrMvPoly d) = 0 := by
    rw [hres_eq, mul_eq_zero, or_iff_right hlast]
  rw [← hres_iff,
    sylResultant_eq_zero_iff_exists_common_root (by omega) (by omega) hdegf.le hdegg hlead_mul]
  exact exists_congr fun ζ ↦ (isDegenerateRoot_iff hf_ne).symm

/-- **Full characterization of the discriminant locus `Σ_d`**: for `d ≥ 2`, `γ ∈ Σ_d` if and only
if either `γ_d = 0` or `polyOfCoeffs d γ` has a degenerate complex root. -/
theorem mem_sigmaSet_iff_leading_zero_or_degenerate {d : ℕ} (hd : 2 ≤ d) (γ : Fin (d + 1) → ℂ) :
    γ ∈ sigmaSet d ↔ γ (Fin.last d) = 0 ∨ ∃ ζ : ℂ, IsDegenerateRoot (polyOfCoeffs d γ) ζ := by
  rw [mem_sigmaSet_iff, mul_eq_zero]
  by_cases hlast : γ (Fin.last d) = 0
  · simp [hlast]
  · simp [hlast, discrMvPoly_eq_zero_iff_exists_isDegenerateRoot hd hlast]

end ResultantConverse

end Papers.arxiv_2406_12198
