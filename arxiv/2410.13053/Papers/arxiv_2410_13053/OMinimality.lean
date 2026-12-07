module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.EffectiveDecomposition

import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.RealAlgebraic.CAD.Existence

/-!
# O-Minimality and Kuratowski Limit Shapes (Section 3.3, Definition 7, Lemma 8, Theorem 9)

This module formalizes the topological properties of Kuratowski limit shapes (Lemma 8,
`thm:limshape-properties`), proves that the ordered real field `ℝ_0` is an o-minimal expansion
of itself (`isOMinimalExpansion_realOR`, via cylindrical algebraic decomposition from `TauCeti`),
and proves Theorem 9 (`thm:limshape`): every sequence `(Z_n)_{n ∈ ℕ}` definable in an o-minimal
expansion of `ℝ_0` converges in the Kuratowski sense.

## Main results

* `Papers.arxiv_2410_13053.mem_kuratowskiLimsup_iff`, `tendsto_infEDist_zero_iff`:
  elementary `ε`-`N` characterizations of `kuratowskiLimsup` and Kuratowski convergence.
* `Papers.arxiv_2410_13053.limitShape_isClosed`: Lemma 8(a).
* `Papers.arxiv_2410_13053.limitShape_eq_empty_iff`: Lemma 8(b).
* `Papers.arxiv_2410_13053.limitShape_compact_thickening`, `limitShape_compact_disjoint`:
  Lemma 8(c).
* `Papers.arxiv_2410_13053.isOMinimalExpansion_realOR`: unconditional witness that `ℝ_0` is an
  o-minimal expansion of `ℝ_0`.
* `Papers.arxiv_2410_13053.isDefinableSeq_kuratowskiConverges`: Theorem 9 (`thm:limshape`).
-/

namespace Papers.arxiv_2410_13053

open Filter FirstOrder FirstOrder.Language Set
open scoped Topology ENNReal

public section

/-! ### Elementary `ε`-`N` characterizations of Kuratowski convergence -/

/-- Membership in `kuratowskiLimsup Z` means arbitrarily close points occur infinitely often. -/
theorem mem_kuratowskiLimsup_iff {d : ℕ} (Z : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ kuratowskiLimsup Z ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ y ∈ Z n, dist x y < ε := by
  rw [mem_kuratowskiLimsup_liminf]
  constructor
  · intro hlim ε hε N
    have hlt : Filter.liminf (fun n ↦ Metric.infEDist x (Z n)) Filter.atTop < ENNReal.ofReal ε := by
      rw [hlim]
      exact ENNReal.ofReal_pos.mpr hε
    have hfreq : ∃ᶠ n in Filter.atTop, Metric.infEDist x (Z n) < ENNReal.ofReal ε :=
      Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨n, hn, hinf⟩ := hfreq N
    obtain ⟨y, hyZ, hed⟩ := (Metric.infEDist_lt_iff).mp hinf
    refine ⟨n, hn, y, hyZ, ?_⟩
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hed
  · intro h
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    rw [zero_add]
    have hfreq : ∃ᶠ n in Filter.atTop, Metric.infEDist x (Z n) ≤ (δ : ℝ≥0∞) := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, y, hyZ, hdist⟩ := h (δ : ℝ) (NNReal.coe_pos.mpr hδ) N
      refine ⟨n, hn, (Metric.infEDist_le_edist_of_mem hyZ).trans ?_⟩
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hdist.le
    exact Filter.liminf_le_of_frequently_le hfreq (by isBoundedDefault)

/-- `Metric.infEDist x (Z n) → 0` iff points within `ε` of `x` exist in `Z n` for all large `n`. -/
theorem tendsto_infEDist_zero_iff {d : ℕ} (Z : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun n ↦ Metric.infEDist x (Z n)) Filter.atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ y ∈ Z n, dist x y < ε := by
  rw [ENNReal.tendsto_atTop_zero]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : Metric.infEDist x (Z n) < ENNReal.ofReal ε :=
      (hN n hn).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
    obtain ⟨y, hyZ, hed⟩ := (Metric.infEDist_lt_iff).mp hlt
    rw [edist_dist] at hed
    exact ⟨y, hyZ, (ENNReal.ofReal_lt_ofReal_iff hε).mp hed⟩
  · intro h r hr
    rcases eq_or_ne r ⊤ with rfl | hrtop
    · exact ⟨0, fun _ _ ↦ le_top⟩
    · have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hrtop
      obtain ⟨N, hN⟩ := h r.toReal hrpos
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨y, hyZ, hdist⟩ := hN n hn
      refine (Metric.infEDist_le_edist_of_mem hyZ).trans ?_
      rw [edist_dist, ← ENNReal.ofReal_toReal hrtop]
      exact ENNReal.ofReal_le_ofReal hdist.le

/-- Any point where `infEDist x (Z n) → 0` automatically belongs to `kuratowskiLimsup Z`. -/
theorem tendsto_infEDist_zero_mem_kuratowskiLimsup {d : ℕ}
    {Z : ℕ → Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (h : Filter.Tendsto (fun n ↦ Metric.infEDist x (Z n)) Filter.atTop (𝓝 0)) :
    x ∈ kuratowskiLimsup Z := by
  rw [mem_kuratowskiLimsup_iff]
  intro ε hε N
  obtain ⟨M, hM⟩ := (tendsto_infEDist_zero_iff Z x).mp h ε hε
  exact ⟨max N M, le_max_left _ _, hM (max N M) (le_max_right _ _)⟩

/-! ### Lemma 8 (`thm:limshape-properties`) -/

/-- `kuratowskiLimsup Z` is always closed in `ℝ^d`. -/
theorem isClosed_kuratowskiLimsup {d : ℕ} (Z : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (kuratowskiLimsup Z) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [mem_kuratowskiLimsup_iff]
  intro ε hε N
  rw [Metric.mem_closure_iff] at hx
  obtain ⟨z, hz, hxz⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨n, hn, y, hyZ, hzy⟩ := (mem_kuratowskiLimsup_iff Z z).mp hz (ε / 2) (half_pos hε) N
  refine ⟨n, hn, y, hyZ, ?_⟩
  calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
    _ < ε / 2 + ε / 2 := add_lt_add hxz hzy
    _ = ε := add_halves ε

/-- **Lemma 8(a) (`thm:limshape-properties`)**: Every limit shape `L` is closed. -/
theorem limitShape_isClosed {d : ℕ} {Z : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {L : Set (EuclideanSpace ℝ (Fin d))} (hL : IsLimitShape Z L) : IsClosed L := by
  rw [hL.2]
  exact isClosed_kuratowskiLimsup Z

/-- **Lemma 8(c) (`thm:limshape-properties`, thickening containment)**: For any compact
`X ⊆ ℝ^d` and `ε > 0`, `Z n ∩ X ⊆ Metric.thickening ε (L ∩ X)` for all sufficiently large `n`. -/
theorem limitShape_compact_thickening {d : ℕ} {Z : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {L : Set (EuclideanSpace ℝ (Fin d))} (hL : IsLimitShape Z L)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, Z n ∩ X ⊆ Metric.thickening ε (L ∩ X) := by
  let Y : Set (EuclideanSpace ℝ (Fin d)) := X \ Metric.thickening ε (L ∩ X)
  have hY_compact : IsCompact Y := hX.diff Metric.isOpen_thickening
  have hY_notL : ∀ y ∈ Y, y ∉ kuratowskiLimsup Z := by
    intro y ⟨hyX, hyNot⟩ hyLim
    apply hyNot
    have hyLX : y ∈ L ∩ X := ⟨hL.2.symm ▸ hyLim, hyX⟩
    exact Metric.self_subset_thickening hε (L ∩ X) hyLX
  have hex : ∀ y : Y, ∃ (δ : ℝ) (N : ℕ),
      0 < δ ∧ ∀ n ≥ N, Disjoint (Z n) (Metric.ball y.1 δ) := by
    intro ⟨y, hy⟩
    have hnot := hY_notL y hy
    rw [mem_kuratowskiLimsup_iff] at hnot
    push Not at hnot
    obtain ⟨δ, hδ, N, hN⟩ := hnot
    refine ⟨δ, N, hδ, fun n hn ↦ Set.disjoint_left.mpr fun z hzZ hzb ↦ ?_⟩
    rw [Metric.mem_ball, dist_comm] at hzb
    exact (hN n hn z hzZ).not_gt hzb
  choose δ Ny hδ hNy using hex
  have hcover : Y ⊆ ⋃ y : Y, Metric.ball y.1 (δ y) := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hY_compact.elim_finite_subcover (fun y : Y ↦ Metric.ball y.1 (δ y))
    (fun _ ↦ Metric.isOpen_ball) hcover
  refine ⟨s.sup Ny, fun n hn x ⟨hxZ, hxX⟩ ↦ ?_⟩
  by_contra hxNot
  have hxY : x ∈ Y := ⟨hxX, hxNot⟩
  obtain ⟨y, hy_s, hxy⟩ := Set.mem_iUnion₂.mp (hs hxY)
  have hny : Ny y ≤ n := le_trans (Finset.le_sup hy_s) hn
  exact Set.disjoint_left.mp (hNy y n hny) hxZ hxy

/-- **Lemma 8(c) (`thm:limshape-properties`, disjoint compact set)**: If `X` is compact and
disjoint from `L`, then `Z n` is disjoint from `X` for all sufficiently large `n`. -/
theorem limitShape_compact_disjoint {d : ℕ} {Z : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {L : Set (EuclideanSpace ℝ (Fin d))} (hL : IsLimitShape Z L)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X) (hdisj : Disjoint L X) :
    ∃ N : ℕ, ∀ n ≥ N, Disjoint (Z n) X := by
  obtain ⟨N, hN⟩ := limitShape_compact_thickening hL hX zero_lt_one
  refine ⟨N, fun n hn ↦ Set.disjoint_iff_inter_eq_empty.mpr ?_⟩
  have hLX : L ∩ X = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj
  have hsub := hN n hn
  rw [hLX, Metric.thickening_empty] at hsub
  exact Set.subset_empty_iff.mp hsub

/-- **Lemma 8(b) (`thm:limshape-properties`)**: `L = ∅` iff every compact `X` is eventually
disjoint from `Z n`. -/
theorem limitShape_eq_empty_iff {d : ℕ} {Z : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {L : Set (EuclideanSpace ℝ (Fin d))} (hL : IsLimitShape Z L) :
    L = ∅ ↔ ∀ X : Set (EuclideanSpace ℝ (Fin d)), IsCompact X →
      ∃ N : ℕ, ∀ n ≥ N, Disjoint (Z n) X := by
  constructor
  · intro hEmpty X hX
    exact limitShape_compact_disjoint hL hX
      (Set.disjoint_left.mpr fun _ h _ ↦ by rw [hEmpty] at h; exact h)
  · intro h
    by_contra hne
    obtain ⟨x, hxL⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨N, hN⟩ := h (Metric.closedBall x 1) (isCompact_closedBall x 1)
    have hxLim : x ∈ kuratowskiLimsup Z := hL.2 ▸ hxL
    obtain ⟨n, hn, y, hyZ, hdist⟩ := (mem_kuratowskiLimsup_iff Z x).mp hxLim 1 zero_lt_one N
    have hyBall : y ∈ Metric.closedBall x 1 := by
      rw [Metric.mem_closedBall, dist_comm]; exact hdist.le
    exact Set.disjoint_left.mp (hN n hn) hyZ hyBall

/-- If `L` is the limit shape of `Z` and an open set `O` meets `L`, then `O` meets `Z n` for all
sufficiently large `n`. -/
theorem limitShape_open_eventually_nonempty {d : ℕ} {Z : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {L : Set (EuclideanSpace ℝ (Fin d))} (hL : IsLimitShape Z L)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O) (hne : (O ∩ L).Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, (O ∩ Z n).Nonempty := by
  obtain ⟨x, hxO, hxL⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hxO
  have hxTend : Filter.Tendsto (fun n ↦ Metric.infEDist x (Z n)) Filter.atTop (𝓝 0) := by
    have hxLim : x ∈ kuratowskiLimsup Z := hL.2 ▸ hxL
    rwa [hL.1] at hxLim
  obtain ⟨N, hN⟩ := (tendsto_infEDist_zero_iff Z x).mp hxTend ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨y, hyZ, hdist⟩ := hN n hn
  refine ⟨y, hball ?_, hyZ⟩
  rw [Metric.mem_ball, dist_comm]
  exact hdist

/-! ### Unconditional witness that `ℝ_0` is o-minimal -/

/-- Unconditional witness that the ordered real field `ℝ_0` is an o-minimal expansion of itself
(proved from adapted cylindrical algebraic decompositions in `TauCeti`). -/
theorem isOMinimalExpansion_realOR :
    @IsOMinimalExpansion langOR realORStructure (LHom.id langOR) := by
  refine ⟨isExpansionOn_realOR_id, fun d X hX ↦ ?_⟩
  have hsemi : TauCeti.IsSemialgebraic X := definable_realOR_isSemialgebraic hX
  obtain ⟨𝒞, h𝒞, hsep⟩ := hsemi.exists_isCAD_subset_or_disjoint
  let 𝒞sub : Set (Set (Fin d → ℝ)) := { E ∈ 𝒞 | E ⊆ X }
  have h𝒞sub_fin : 𝒞sub.Finite := h𝒞.finite.subset fun _ hE ↦ hE.1
  have hX_eq : ⋃₀ 𝒞sub = X := h𝒞.sUnion_sep_subset hsep
  have hrep : ∀ E : Set (Fin d → ℝ), ∃ p : Fin d → ℝ, E ∈ 𝒞sub → p ∈ E := fun E ↦ by
    by_cases hE : E ∈ 𝒞sub
    · obtain ⟨p, hp⟩ := (h𝒞.isConnected hE.1).nonempty
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ absurd h hE⟩
  choose rep hrep_mem using hrep
  refine (h𝒞sub_fin.image (fun E ↦ connectedComponentIn X (rep E))).subset ?_
  rintro _ ⟨x, hxX, rfl⟩
  rw [← hX_eq] at hxX
  obtain ⟨E, hEsub, hxE⟩ := Set.mem_sUnion.mp hxX
  refine ⟨E, hEsub, ?_⟩
  have hconn : IsPreconnected E := (h𝒞.isConnected hEsub.1).isPreconnected
  have hpE : rep E ∈ E := hrep_mem E hEsub
  have hsub : E ⊆ connectedComponentIn X (rep E) :=
    hconn.subset_connectedComponentIn hpE hEsub.2
  exact connectedComponentIn_eq (hsub hxE)

/-! ### Theorem 9 (`thm:limshape`): Definable sequences in o-minimal expansions converge -/

/-- Auxiliary `langOR` formula with parameters `x : Fin d → ℝ` and `Δ : ℝ` expressing
`0 ≤ t ∧ ∑ i, (y_i - x_i)^2 < Δ^2` on `v : Fin d ⊕ Fin 1 → ℝ`. -/
private def ballTimeFormula {d : ℕ} (x : Fin d → ℝ) (Δ : ℝ) :
    langOR.Formula ((Set.univ : Set ℝ) ⊕ (Fin d ⊕ Fin 1)) :=
  let yVar : Fin d → langOR.Term (((Set.univ : Set ℝ) ⊕ (Fin d ⊕ Fin 1)) ⊕ Fin 0) :=
    fun i ↦ Term.var (Sum.inl (Sum.inr (Sum.inl i)))
  let tVar : langOR.Term (((Set.univ : Set ℝ) ⊕ (Fin d ⊕ Fin 1)) ⊕ Fin 0) :=
    Term.var (Sum.inl (Sum.inr (Sum.inr 0)))
  let xConst : Fin d → langOR.Term (((Set.univ : Set ℝ) ⊕ (Fin d ⊕ Fin 1)) ⊕ Fin 0) :=
    fun i ↦ Term.var (Sum.inl (Sum.inl ⟨x i, trivial⟩))
  let ΔConst : langOR.Term (((Set.univ : Set ℝ) ⊕ (Fin d ⊕ Fin 1)) ⊕ Fin 0) :=
    Term.var (Sum.inl (Sum.inl ⟨Δ, trivial⟩))
  let sqDist := orFinSumTerm d fun i ↦ orPow (orSub (yVar i) (xConst i)) 2
  orAnd (orLe orZero tVar) (orLt sqDist (orPow ΔConst 2))

private theorem realizeOR_ballTimeFormula {d : ℕ} (x : Fin d → ℝ) (Δ : ℝ)
    (v : Fin d ⊕ Fin 1 → ℝ) :
    RealizeOR (ballTimeFormula x Δ) (Sum.elim (↑) v) ↔
      0 ≤ v (Sum.inr 0) ∧ ∑ i : Fin d, (v (Sum.inl i) - x i) ^ 2 < Δ ^ 2 := by
  simp only [ballTimeFormula, realizeOR_orAnd, realizeOR_orLe, realizeOR_orLt,
    realizeTermOR_orZero, realizeTermOR_orFinSumTerm, realizeTermOR_orPow,
    realizeTermOR_orSub, realizeTermOR_var, Sum.elim_inl, Sum.elim_inr]

/-- **Theorem 9 (`thm:limshape`)**: Every sequence `(Z_n)_{n ∈ ℕ}` of subsets of `ℝ^d` definable
in an o-minimal expansion `(ℝ, L)` of `ℝ_0` converges in the Kuratowski sense. -/
theorem isDefinableSeq_kuratowskiConverges (L : FirstOrder.Language) [L.Structure ℝ]
    (ι : langOR →ᴸ L) (homin : IsOMinimalExpansion L ι)
    {d : ℕ} {Z : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hZ : IsDefinableSeq L Z) :
    KuratowskiConverges Z := by
  obtain ⟨m, a, φ, hφ⟩ := hZ
  let _ : langOR.Structure ℝ := realORStructure
  let _ : ι.IsExpansionOn ℝ := homin.1
  apply Set.Subset.antisymm
  · intro x hxLim
    rw [Set.mem_ofPred_eq, tendsto_infEDist_zero_iff]
    intro Δ hΔ
    -- Define `A₁ ∩ A₂ ⊆ (Fin d ⊕ Fin 1 → ℝ)` and its projection `T ⊆ (Fin 1 → ℝ)`.
    let A₁ : Set (Fin d ⊕ Fin 1 → ℝ) :=
      { v | 0 ≤ v (Sum.inr 0) ∧ ∑ i : Fin d, (v (Sum.inl i) - x.ofLp i) ^ 2 < Δ ^ 2 }
    let A₂ : Set (Fin d ⊕ Fin 1 → ℝ) :=
      { v | φ.Realize (Sum.elim (v ∘ Sum.inl) (Sum.elim (v ∘ Sum.inr) a)) }
    have hA₁_OR : (Set.univ : Set ℝ).Definable langOR A₁ := by
      rw [Set.definable_iff_exists_formula_sum]
      refine ⟨ballTimeFormula x.ofLp Δ, ?_⟩
      ext v
      exact (realizeOR_ballTimeFormula x.ofLp Δ v).symm.trans (realizeOR_iff_formula_realize _ _)
    have hA₁_L : (Set.univ : Set ℝ).Definable L A₁ := hA₁_OR.map_expansion ι
    have hA₂_L : (Set.univ : Set ℝ).Definable L A₂ := by
      rw [Set.definable_iff_exists_formula_sum]
      let g : Fin d ⊕ Fin 1 ⊕ Fin m → (Set.univ : Set ℝ) ⊕ (Fin d ⊕ Fin 1) := fun idx ↦
        match idx with
        | Sum.inl i => Sum.inr (Sum.inl i)
        | Sum.inr (Sum.inl j) => Sum.inr (Sum.inr j)
        | Sum.inr (Sum.inr j) => Sum.inl ⟨a j, trivial⟩
      refine ⟨φ.relabel g, ?_⟩
      ext v
      simp only [Set.mem_ofPred_eq, A₂, Formula.realize_relabel]
      refine iff_of_eq (congrArg φ.Realize ?_)
      ext idx
      rcases idx with i | (j | j) <;> rfl
    let T : Set (Fin 1 → ℝ) := (fun v : Fin d ⊕ Fin 1 → ℝ ↦ v ∘ Sum.inr) '' (A₁ ∩ A₂)
    have hT_def : (Set.univ : Set ℝ).Definable L T :=
      (hA₁_L.inter hA₂_L).image_comp (Sum.inr : Fin 1 → Fin d ⊕ Fin 1)
    have hT_fin : (connectedComponentIn T '' T).Finite := homin.2 1 T hT_def
    -- Transport to `S ⊆ ℝ` via the homeomorphism `e : ℝ ≃ₜ (Fin 1 → ℝ)`.
    let e : ℝ ≃ₜ (Fin 1 → ℝ) := (Homeomorph.funUnique (Fin 1) ℝ).symm
    let S : Set ℝ := e ⁻¹' T
    have hS_fin : (connectedComponentIn S '' S).Finite := by
      have hmap : ∀ t ∈ S, connectedComponentIn S t = e ⁻¹' connectedComponentIn T (e t) := by
        intro t ht
        have heq : e '' connectedComponentIn S t = connectedComponentIn T (e t) := by
          have := Homeomorph.image_connectedComponentIn e (s := S) (x := t) ht
          simpa [S] using this
        rw [← heq, Set.preimage_image_eq _ e.injective]
      have hsub : connectedComponentIn S '' S ⊆
          (Set.preimage e) '' (connectedComponentIn T '' T) := by
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨connectedComponentIn T (e t), ⟨e t, ht, rfl⟩, (hmap t ht).symm⟩
      exact (hT_fin.image (Set.preimage e)).subset hsub
    -- Show `S` is unbounded above using `x ∈ kuratowskiLimsup Z`.
    have hS_unbdd : ∀ M : ℝ, ∃ t ∈ S, M ≤ t := by
      intro M
      obtain ⟨n, hn, y, hyZ, hdist⟩ :=
        (mem_kuratowskiLimsup_iff Z x).mp hxLim Δ hΔ (Nat.ceil (max 0 M))
      refine ⟨(n : ℝ), ?_, ?_⟩
      · refine ⟨Sum.elim y.ofLp (fun _ ↦ (n : ℝ)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact Nat.cast_nonneg n
        · have hsq : dist y x ^ 2 < Δ ^ 2 := by
            rw [dist_comm] at hdist
            have hnn : 0 ≤ dist y x := dist_nonneg
            nlinarith
          have heucl : ∑ i : Fin d, (y.ofLp i - x.ofLp i) ^ 2 = dist y x ^ 2 := by
            rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Real.norm_eq_abs]
          simpa [heucl] using hsq
        · exact (hφ n y).mp hyZ
        · ext i; rfl
      · have h1 : max 0 M ≤ (Nat.ceil (max 0 M) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (max 0 M) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith [le_max_right (0 : ℝ) M]
    -- Since `S` is a finite union of its connected components, some component is unbounded above.
    have hex_unbdd : ∃ C ∈ connectedComponentIn S '' S, ∀ M : ℝ, ∃ t ∈ C, M ≤ t := by
      by_contra hall
      push Not at hall
      have hbd : ∀ C : Set ℝ, ∃ M : ℝ, C ∈ connectedComponentIn S '' S → ∀ t ∈ C, t < M :=
        fun C ↦ by
          by_cases hC : C ∈ connectedComponentIn S '' S
          · obtain ⟨M, hM⟩ := hall C hC
            exact ⟨M, fun _ ↦ hM⟩
          · exact ⟨0, fun h ↦ absurd h hC⟩
      choose Mf hMf using hbd
      let Mmax : ℝ := hS_fin.toFinset.sup'
        (by
          obtain ⟨t0, ht0, _⟩ := hS_unbdd 0
          exact ⟨connectedComponentIn S t0, hS_fin.mem_toFinset.mpr ⟨t0, ht0, rfl⟩⟩) Mf
      obtain ⟨t, htS, htM⟩ := hS_unbdd Mmax
      have hC_mem : connectedComponentIn S t ∈ connectedComponentIn S '' S := ⟨t, htS, rfl⟩
      have hlt : t < Mf (connectedComponentIn S t) :=
        hMf _ hC_mem t (mem_connectedComponentIn htS)
      have hle : Mf (connectedComponentIn S t) ≤ Mmax :=
        Finset.le_sup' Mf (hS_fin.mem_toFinset.mpr hC_mem)
      linarith
    obtain ⟨C₀, ⟨t₀, ht₀S, rfl⟩, hC₀_unbdd⟩ := hex_unbdd
    have hC₀_ord : (connectedComponentIn S t₀).OrdConnected :=
      isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
    have hC₀_sub : connectedComponentIn S t₀ ⊆ S := connectedComponentIn_subset S t₀
    refine ⟨Nat.ceil (max 0 t₀), fun n hn ↦ ?_⟩
    have ht₀_le : t₀ ≤ (n : ℝ) := by
      have h1 : max 0 t₀ ≤ (Nat.ceil (max 0 t₀) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (max 0 t₀) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith [le_max_right (0 : ℝ) t₀]
    obtain ⟨t₁, ht₁C, hn_le⟩ := hC₀_unbdd (n : ℝ)
    have hnC : (n : ℝ) ∈ connectedComponentIn S t₀ :=
      hC₀_ord.out (mem_connectedComponentIn ht₀S) ht₁C ⟨ht₀_le, hn_le⟩
    have hnS : (n : ℝ) ∈ S := hC₀_sub hnC
    obtain ⟨v, ⟨⟨_, hvdist⟩, hvφ⟩, hve⟩ := hnS
    have hvn : (v ∘ Sum.inr) = fun _ : Fin 1 ↦ (n : ℝ) := by
      ext i
      have := congrFun hve i
      simpa [e] using this
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (v ∘ Sum.inl)
    have hyZ : y ∈ Z n := by
      rw [hφ n y]
      simpa [y, A₂, hvn] using hvφ
    refine ⟨y, hyZ, ?_⟩
    have heucl : dist x y ^ 2 = ∑ i : Fin d, (v (Sum.inl i) - x.ofLp i) ^ 2 := by
      rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [y, Real.norm_eq_abs]
    have hsq : dist x y ^ 2 < Δ ^ 2 := by rw [heucl]; exact hvdist
    have hnn : 0 ≤ dist x y := dist_nonneg
    nlinarith
  · intro x hx
    exact tendsto_infEDist_zero_mem_kuratowskiLimsup hx

/-- In any o-minimal expansion `(ℝ, L)` of `ℝ_0`, every `L`-definable subset `E ⊆ Fin k → ℝ`
either contains or is disjoint from a nonempty open subset `V ⊆ U` of any nonempty open set
`U ⊆ Fin k → ℝ`. -/
theorem exists_open_subset_or_disjoint_of_definable (L : FirstOrder.Language) [L.Structure ℝ]
    (ι : langOR →ᴸ L) (homin : IsOMinimalExpansion L ι) :
    ∀ (k : ℕ) (E U : Set (Fin k → ℝ)),
      (Set.univ : Set ℝ).Definable L E → IsOpen U → U.Nonempty →
      ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ (V ⊆ E ∨ Disjoint V E) := by
  intro k
  induction k with
  | zero =>
    intro E U _ hUo hUne
    obtain ⟨x₀, hx₀⟩ := hUne
    by_cases hxE : x₀ ∈ E
    · exact ⟨U, Subset.rfl, hUo, ⟨x₀, hx₀⟩, Or.inl fun x _ ↦ by rwa [Subsingleton.elim x x₀]⟩
    · refine ⟨U, Subset.rfl, hUo, ⟨x₀, hx₀⟩, Or.inr (Set.disjoint_left.mpr fun x _ hx ↦ ?_)⟩
      rw [Subsingleton.elim x x₀] at hx
      exact hxE hx
  | succ k ih =>
    intro E U hE hUo hUne
    let _ : langOR.Structure ℝ := realORStructure
    let _ : ι.IsExpansionOn ℝ := homin.1
    let e : (Fin k → ℝ) × ℝ ≃ₜ (Fin (k + 1) → ℝ) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun x ↦ (Fin.init x, x (Fin.last k))
        left_inv := fun p ↦ Prod.ext (by simp) (by simp)
        right_inv := fun x ↦ Fin.snoc_init_self x
        continuous_toFun := continuous_pi fun i ↦ by
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · simpa [Function.comp_def] using (continuous_apply j).comp continuous_fst
          · simpa using continuous_snd
        continuous_invFun := Continuous.prodMk
          (continuous_pi fun j ↦ continuous_apply (Fin.castSucc j))
          (continuous_apply (Fin.last k)) }
    obtain ⟨x₀, hx₀⟩ := hUne
    have he_mem : e.symm x₀ ∈ e ⁻¹' U := by simpa using hx₀
    obtain ⟨U', V₀, hU'o, hV₀o, hx'U', hy₀V₀, hprod_sub⟩ :=
      isOpen_prod_iff.mp (hUo.preimage e.continuous) _ _ he_mem
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV₀o _ hy₀V₀
    let a : ℝ := (e.symm x₀).2 - δ
    let b : ℝ := (e.symm x₀).2 + δ
    have hab : a < b := by linarith
    have hIoo_sub : Set.Ioo a b ⊆ V₀ := fun y hy ↦ hball (by
      have hy' : x₀ (Fin.last k) - δ < y ∧ y < x₀ (Fin.last k) + δ := hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy'.1, hy'.2])
    have hbox_sub : U' ×ˢ Set.Ioo a b ⊆ e ⁻¹' U :=
      (Set.prod_mono Subset.rfl hIoo_sub).trans hprod_sub
    let f : Fin (k + 1) → Fin k ⊕ Fin 1 := Fin.lastCases (Sum.inr 0) Sum.inl
    have hf_snoc : ∀ (x' : Fin k → ℝ) (u : Fin 1 → ℝ),
        Sum.elim x' u ∘ f = Fin.snoc x' (u 0) := fun x' u ↦ by
      ext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp [f]
      · simp [f]
    have hE_pre : (Set.univ : Set ℝ).Definable L ((fun g : Fin k ⊕ Fin 1 → ℝ ↦ g ∘ f) ⁻¹' E) :=
      hE.preimage_comp f
    let W₁ : ℚ → ℚ → Set (Fin k → ℝ) := fun p q ↦
      { x' | ∀ y : ℝ, (p : ℝ) < y → y < (q : ℝ) → Fin.snoc x' y ∈ E }
    let W₂ : ℚ → ℚ → Set (Fin k → ℝ) := fun p q ↦
      { x' | ∀ y : ℝ, (p : ℝ) < y → y < (q : ℝ) → Fin.snoc x' y ∉ E }
    have hIoo_def : ∀ p q : ℚ, (Set.univ : Set ℝ).Definable L
        { g : Fin k ⊕ Fin 1 → ℝ | (p : ℝ) < g (Sum.inr 0) ∧ g (Sum.inr 0) < (q : ℝ) } := by
      intro p q
      apply Set.Definable.map_expansion _ ι
      rw [Set.definable_iff_exists_formula_sum]
      let tP : langOR.Term (((Set.univ : Set ℝ) ⊕ (Fin k ⊕ Fin 1)) ⊕ Fin 0) :=
        Term.var (Sum.inl (Sum.inl ⟨(p : ℝ), trivial⟩))
      let tQ : langOR.Term (((Set.univ : Set ℝ) ⊕ (Fin k ⊕ Fin 1)) ⊕ Fin 0) :=
        Term.var (Sum.inl (Sum.inl ⟨(q : ℝ), trivial⟩))
      let tY : langOR.Term (((Set.univ : Set ℝ) ⊕ (Fin k ⊕ Fin 1)) ⊕ Fin 0) :=
        Term.var (Sum.inl (Sum.inr (Sum.inr 0)))
      refine ⟨orAnd (orLt tP tY) (orLt tY tQ), ?_⟩
      ext g
      have hreal : RealizeOR (orAnd (orLt tP tY) (orLt tY tQ)) (Sum.elim (↑) g) ↔
          (p : ℝ) < g (Sum.inr 0) ∧ g (Sum.inr 0) < (q : ℝ) := by
        simp [tP, tQ, tY, realizeOR_orAnd, realizeOR_orLt, realizeTermOR_var]
      exact hreal.symm.trans (realizeOR_iff_formula_realize _ _)
    have hW₁_def : ∀ p q : ℚ, (Set.univ : Set ℝ).Definable L (W₁ p q) := by
      intro p q
      have hfor := ((hIoo_def p q).himp hE_pre).forall_of_finite
      have heq : { x' : Fin k → ℝ | ∀ u : Fin 1 → ℝ,
          Sum.elim x' u ∈ ({ g : Fin k ⊕ Fin 1 → ℝ |
            (p : ℝ) < g (Sum.inr 0) ∧ g (Sum.inr 0) < (q : ℝ) } ⇨
              ((fun g ↦ g ∘ f) ⁻¹' E)) } = W₁ p q := by
        ext x'
        simp only [W₁, Set.mem_ofPred_eq]
        exact ⟨fun h y hpy hyq ↦ by simpa [hf_snoc] using h (fun _ ↦ y) ⟨hpy, hyq⟩,
          fun h u hu ↦ by simpa [hf_snoc] using h (u 0) hu.1 hu.2⟩
      rwa [← heq]
    have hW₂_def : ∀ p q : ℚ, (Set.univ : Set ℝ).Definable L (W₂ p q) := by
      intro p q
      have hfor := ((hIoo_def p q).himp hE_pre.compl).forall_of_finite
      have heq : { x' : Fin k → ℝ | ∀ u : Fin 1 → ℝ,
          Sum.elim x' u ∈ ({ g : Fin k ⊕ Fin 1 → ℝ |
            (p : ℝ) < g (Sum.inr 0) ∧ g (Sum.inr 0) < (q : ℝ) } ⇨
              ((fun g ↦ g ∘ f) ⁻¹' E)ᶜ) } = W₂ p q := by
        ext x'
        simp only [W₂, Set.mem_ofPred_eq]
        exact ⟨fun h y hpy hyq ↦ by simpa [hf_snoc] using h (fun _ ↦ y) ⟨hpy, hyq⟩,
          fun h u hu ↦ by simpa [hf_snoc] using h (u 0) hu.1 hu.2⟩
      rwa [← heq]
    let Idx := { pq : ℚ × ℚ // a < (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (pq.2 : ℝ) ∧ (pq.2 : ℝ) < b }
    let W : Idx × Bool → Set (Fin k → ℝ) := fun idx ↦
      if idx.2 then W₁ idx.1.1.1 idx.1.1.2 else W₂ idx.1.1.1 idx.1.1.2
    have hcover : U' ⊆ ⋃ idx : Idx × Bool, W idx := by
      intro x' _
      let F : Set ℝ := { y : ℝ | Fin.snoc x' y ∈ E }
      let F₁ : Set (Fin 1 → ℝ) := { u : Fin 1 → ℝ | u 0 ∈ F }
      have hF₁_def : (Set.univ : Set ℝ).Definable L F₁ := by
        obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hE
        rw [Set.definable_iff_exists_formula_sum]
        let g : (Set.univ : Set ℝ) ⊕ Fin (k + 1) → (Set.univ : Set ℝ) ⊕ Fin 1 :=
          Sum.elim Sum.inl (Fin.lastCases (Sum.inr 0) fun j ↦ Sum.inl ⟨x' j, trivial⟩)
        refine ⟨φ.relabel g, ?_⟩
        ext u
        simp only [F₁, F, Set.mem_ofPred_eq, Formula.realize_relabel]
        have hE_mem : Fin.snoc x' (u 0) ∈ E ↔
            φ.Realize (Sum.elim (↑) (Fin.snoc x' (u 0))) := by
          have := Set.ext_iff.mp hφ (Fin.snoc x' (u 0))
          simpa using this
        rw [hE_mem]
        refine iff_of_eq (congrArg φ.Realize ?_)
        ext s
        rcases s with r | i
        · rfl
        · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · simp [g]
          · simp [g]
      have hF₁_fin : (connectedComponentIn F₁ '' F₁).Finite := homin.2 1 F₁ hF₁_def
      let e₁ : ℝ ≃ₜ (Fin 1 → ℝ) := (Homeomorph.funUnique (Fin 1) ℝ).symm
      have he₁_img : e₁ '' F = F₁ := by
        ext u
        simp only [e₁, F₁, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hu; exact ⟨u 0, hu, by ext i; rw [Unique.eq_default i]; rfl⟩
      have hF_fin : (connectedComponentIn F '' F).Finite := by
        have hmap : ∀ t ∈ F, connectedComponentIn F t = e₁ ⁻¹' connectedComponentIn F₁ (e₁ t) := by
          intro t ht
          have heq : e₁ '' connectedComponentIn F t = connectedComponentIn F₁ (e₁ t) := by
            have := Homeomorph.image_connectedComponentIn e₁ (s := F) (x := t) ht
            rwa [he₁_img] at this
          rw [← heq, Set.preimage_image_eq _ e₁.injective]
        have hsub : connectedComponentIn F '' F ⊆
            (Set.preimage e₁) '' (connectedComponentIn F₁ '' F₁) := by
          rintro _ ⟨t, ht, rfl⟩
          exact ⟨connectedComponentIn F₁ (e₁ t), ⟨e₁ t, ht, rfl⟩, (hmap t ht).symm⟩
        exact (hF₁_fin.image (Set.preimage e₁)).subset hsub
      by_cases hIoo : ∃ u v : ℝ, a < u ∧ u < v ∧ v < b ∧ Set.Ioo u v ⊆ F
      · obtain ⟨u, v, hau, huv, hvb, hsub⟩ := hIoo
        obtain ⟨p, hup, hpv⟩ := exists_rat_btwn huv
        obtain ⟨q, hpq, hqv⟩ := exists_rat_btwn hpv
        refine Set.mem_iUnion.mpr ⟨(⟨(p, q), hau.trans hup, by exact_mod_cast hpq,
          hqv.trans hvb⟩, true), fun y hpy hyq ↦ hsub ⟨hup.trans hpy, hyq.trans hqv⟩⟩
      · have hsub_sing : ∀ C ∈ connectedComponentIn F '' F, (C ∩ Set.Ioo a b).Subsingleton := by
          rintro C ⟨t, _, rfl⟩ y₁ hy₁ y₂ hy₂
          by_contra hne
          have hord : (connectedComponentIn F t).OrdConnected :=
            isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
          rcases lt_or_gt_of_ne hne with h12 | h21
          · exact hIoo ⟨y₁, y₂, hy₁.2.1, h12, hy₂.2.2, fun z hz ↦
              (connectedComponentIn_subset F t) (hord.out hy₁.1 hy₂.1 ⟨hz.1.le, hz.2.le⟩)⟩
          · exact hIoo ⟨y₂, y₁, hy₂.2.1, h21, hy₁.2.2, fun z hz ↦
              (connectedComponentIn_subset F t) (hord.out hy₂.1 hy₁.1 ⟨hz.1.le, hz.2.le⟩)⟩
        have hFIoo_fin : (F ∩ Set.Ioo a b).Finite := by
          have hEq : F ∩ Set.Ioo a b = ⋃ C ∈ connectedComponentIn F '' F, C ∩ Set.Ioo a b := by
            ext y
            simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image, exists_prop]
            constructor
            · rintro ⟨hyF, hyI⟩
              exact ⟨connectedComponentIn F y, ⟨y, hyF, rfl⟩, mem_connectedComponentIn hyF, hyI⟩
            · rintro ⟨_, ⟨t, _, rfl⟩, hyC, hyI⟩
              exact ⟨connectedComponentIn_subset F t hyC, hyI⟩
          rw [hEq]
          exact hF_fin.biUnion fun C hC ↦ (hsub_sing C hC).finite
        have hdiff_ne : (Set.Ioo a b \ (F ∩ Set.Ioo a b)).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          exact (Set.Ioo_infinite hab) (hFIoo_fin.subset hemp)
        have hdiff_open : IsOpen (Set.Ioo a b \ (F ∩ Set.Ioo a b)) :=
          isOpen_Ioo.sdiff hFIoo_fin.isClosed
        obtain ⟨y₀, hy₀⟩ := hdiff_ne
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hdiff_open y₀ hy₀
        obtain ⟨p, hlp, hpr⟩ := exists_rat_btwn (show y₀ - r < y₀ by linarith)
        obtain ⟨q, hrq, hqr⟩ := exists_rat_btwn (show y₀ < y₀ + r by linarith)
        have hI_sub : Set.Ioo (p : ℝ) q ⊆ Set.Ioo a b \ (F ∩ Set.Ioo a b) := fun y hy ↦
          hr_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [hy.1, hy.2])
        have hpa : a < (p : ℝ) := by
          have hp_mem : (p : ℝ) ∈ Set.Ioo (y₀ - r) (y₀ + r) := ⟨hlp, by linarith⟩
          exact (hr_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [hp_mem.1, hp_mem.2])).1.1
        have hqb : (q : ℝ) < b := by
          have hq_mem : (q : ℝ) ∈ Set.Ioo (y₀ - r) (y₀ + r) := ⟨by linarith, hqr⟩
          exact (hr_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [hq_mem.1, hq_mem.2])).1.2
        refine Set.mem_iUnion.mpr ⟨(⟨(p, q), hpa, by exact_mod_cast (hpr.trans hrq), hqb⟩, false),
          fun y hpy hyq hyF ↦ ?_⟩
        have hmem := hI_sub ⟨hpy, hyq⟩
        exact hmem.2 ⟨hyF, hmem.1⟩
    have hnot_empty : interior (⋃ idx : Idx × Bool, closure (W idx ∩ U')) ≠ ∅ := by
      have hU'sub : U' ⊆ interior (⋃ idx : Idx × Bool, closure (W idx ∩ U')) :=
        interior_maximal (fun x' hx' ↦ by
          obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp (hcover hx')
          exact Set.mem_iUnion.mpr ⟨idx, subset_closure ⟨hidx, hx'⟩⟩) hU'o
      exact Set.Nonempty.ne_empty ⟨(e.symm x₀).1, hU'sub hx'U'⟩
    have hex_nnd : ∃ idx : Idx × Bool, ¬ IsNowhereDense (closure (W idx ∩ U')) := by
      by_contra hall
      push Not at hall
      exact hnot_empty (interior_iUnion_of_isClosed (fun _ ↦ isClosed_closure) hall)
    obtain ⟨idx, hidx_nnd⟩ := hex_nnd
    have hInt_ne : (interior (closure (W idx ∩ U'))).Nonempty := by
      rw [IsNowhereDense, closure_closure, ← Set.not_nonempty_iff_eq_empty] at hidx_nnd
      exact not_not.mp hidx_nnd
    let V' : Set (Fin k → ℝ) := interior (closure (W idx ∩ U')) ∩ U'
    have hV'ne : V'.Nonempty := by
      obtain ⟨z, hz⟩ := hInt_ne
      obtain ⟨w, hwW, hwU'⟩ := (mem_closure_iff_nhds.mp (interior_subset hz))
        (interior (closure (W idx ∩ U'))) (isOpen_interior.mem_nhds hz)
      exact ⟨w, hwW, hwU'.2⟩
    have hW_def : (Set.univ : Set ℝ).Definable L (W idx) := by
      cases hb : idx.2 with
      | true => simpa [W, hb] using hW₁_def idx.1.1.1 idx.1.1.2
      | false => simpa [W, hb] using hW₂_def idx.1.1.1 idx.1.1.2
    obtain ⟨V'', hV''sub, hV''o, hV''ne, hV''case⟩ :=
      ih (W idx) V' hW_def (isOpen_interior.inter hU'o) hV'ne
    have hV''_sub_W : V'' ⊆ W idx := by
      rcases hV''case with hsub | hdisj
      · exact hsub
      · exfalso
        obtain ⟨z, hzV''⟩ := hV''ne
        have hz_cl : z ∈ closure (W idx ∩ U') := interior_subset (hV''sub hzV'').1
        obtain ⟨w, hw_int, hw_in⟩ := (mem_closure_iff_nhds.mp hz_cl) V'' (hV''o.mem_nhds hzV'')
        exact Set.disjoint_left.mp hdisj hw_int hw_in.1
    let p : ℚ := idx.1.1.1
    let q : ℚ := idx.1.1.2
    let V : Set (Fin (k + 1) → ℝ) := e '' (V'' ×ˢ Set.Ioo (p : ℝ) q)
    refine ⟨V, ?_, (e.isOpen_image).mpr (hV''o.prod isOpen_Ioo), ?_, ?_⟩
    · intro y hy
      rcases hy with ⟨⟨x', z⟩, ⟨hx', hz⟩, rfl⟩
      exact hbox_sub ⟨(hV''sub hx').2, idx.1.2.1.trans hz.1, hz.2.trans idx.1.2.2.2⟩
    · obtain ⟨z, hz⟩ := hV''ne
      obtain ⟨y, hy⟩ := Set.nonempty_Ioo.mpr (show (p : ℝ) < q from mod_cast idx.1.2.2.1)
      exact ⟨e (z, y), ⟨z, y⟩, ⟨hz, hy⟩, rfl⟩
    · cases hb : idx.2 with
      | true =>
        left
        rintro _ ⟨⟨x', y⟩, ⟨hx', hy⟩, rfl⟩
        have hxW : x' ∈ W₁ p q := by simpa [W, hb] using hV''_sub_W hx'
        exact hxW y hy.1 hy.2
      | false =>
        right
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨⟨x', y⟩, ⟨hx', hy⟩, rfl⟩ hyE
        have hxW : x' ∈ W₂ p q := by simpa [W, hb] using hV''_sub_W hx'
        exact hxW y hy.1 hy.2 hyE

/-- Helper bridging `MvPolynomial (Fin n) ℝ` evaluation to an `L_or` term with real parameters. -/
private theorem mvPolynomial_term_exists (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    ∃ t : langOR.Term (((Set.univ : Set ℝ) ⊕ Fin n) ⊕ Fin 0),
      ∀ (x : Fin n → ℝ) (xs : Fin 0 → ℝ),
        RealizeTermOR t (Sum.elim (Sum.elim (↑) x) xs) = MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨Term.var (Sum.inl (Sum.inl ⟨a, trivial⟩)), fun x xs ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨tp, htp⟩ := hp
    obtain ⟨tq, htq⟩ := hq
    refine ⟨orAdd tp tq, fun x xs ↦ ?_⟩
    simp [realizeTermOR_orAdd, htp x xs, htq x xs]
  | mul_X p i hp =>
    obtain ⟨tp, htp⟩ := hp
    refine ⟨orMul tp (Term.var (Sum.inl (Sum.inr i))), fun x xs ↦ ?_⟩
    simp [realizeTermOR_orMul, htp x xs]

/-- Helper bridging `TauCeti.IsSemialgebraic` to `@Set.Definable` in `realORStructure`. -/
private theorem isSemialgebraic_definable_realOR {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : TauCeti.IsSemialgebraic K) :
    @Set.Definable ℝ Set.univ langOR realORStructure (Fin n) K := by
  let _ : langOR.Structure ℝ := realORStructure
  let ℬ : Set (Set (Fin n → ℝ)) := { s | (Set.univ : Set ℝ).Definable langOR s }
  have hℬ : MeasureTheory.IsSetAlgebra ℬ :=
    { empty_mem := Set.definable_empty
      compl_mem := fun _ hs ↦ hs.compl
      union_mem := fun _ _ hs ht ↦ hs.union ht }
  have hgen : (Set.range (fun p : MvPolynomial (Fin n) ℝ ↦ {x | MvPolynomial.eval x p = 0}) ∪
      Set.range (fun p : MvPolynomial (Fin n) ℝ ↦ {x | 0 < MvPolynomial.eval x p})) ⊆ ℬ := by
    rintro s (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · obtain ⟨t, ht⟩ := mvPolynomial_term_exists n p
      change (Set.univ : Set ℝ).Definable langOR {x | MvPolynomial.eval x p = 0}
      rw [Set.definable_iff_exists_formula_sum]
      refine ⟨orEq t orZero, ?_⟩
      ext x
      have hreal : RealizeOR (orEq t orZero) (Sum.elim (↑) x) ↔ MvPolynomial.eval x p = 0 := by
        simpa [realizeOR_orEq, realizeTermOR_orZero] using
          iff_of_eq (congrArg (· = 0) (ht x default))
      exact hreal.symm.trans (realizeOR_iff_formula_realize _ _)
    · obtain ⟨t, ht⟩ := mvPolynomial_term_exists n p
      change (Set.univ : Set ℝ).Definable langOR {x | 0 < MvPolynomial.eval x p}
      rw [Set.definable_iff_exists_formula_sum]
      refine ⟨orLt orZero t, ?_⟩
      ext x
      have hreal : RealizeOR (orLt orZero t) (Sum.elim (↑) x) ↔ 0 < MvPolynomial.eval x p := by
        simpa [realizeOR_orLt, realizeTermOR_orZero] using
          iff_of_eq (congrArg (0 < ·) (ht x default))
      exact hreal.symm.trans (realizeOR_iff_formula_realize _ _)
  exact hℬ.generateSetAlgebra_subset hgen (TauCeti.isSemialgebraic_def.mp hK)

/-- If `K ⊆ Fin n → ℝ` is compact and semialgebraic, `E ⊆ Fin n → ℝ` is definable in an
o-minimal expansion `(ℝ, L)` of `ℝ_0`, and both `K ∩ E` and `K \ E` are dense in `K`, then
`K = ∅`. -/
theorem dense_inter_not_dense_diff_of_definable (L : FirstOrder.Language) [L.Structure ℝ]
    (ι : langOR →ᴸ L) (homin : IsOMinimalExpansion L ι)
    {n : ℕ} {K E : Set (Fin n → ℝ)} (hK_comp : IsCompact K)
    (hK_semi : TauCeti.IsSemialgebraic K) (hE_def : (Set.univ : Set ℝ).Definable L E)
    (hKE_dense : ∀ U : Set (Fin n → ℝ), IsOpen U → (U ∩ K).Nonempty →
      (U ∩ (K ∩ E)).Nonempty)
    (hKdiff_dense : ∀ U : Set (Fin n → ℝ), IsOpen U → (U ∩ K).Nonempty →
      (U ∩ (K \ E)).Nonempty) :
    K = ∅ := by
  by_contra hne
  obtain ⟨x₀, hx₀K⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let _ : langOR.Structure ℝ := realORStructure
  let _ : ι.IsExpansionOn ℝ := homin.1
  obtain ⟨𝒞, h𝒞, hsep⟩ := hK_semi.exists_isCAD_subset_or_disjoint
  let 𝒞sub : Set (Set (Fin n → ℝ)) := { C ∈ 𝒞 | C ⊆ K }
  have h𝒞sub_fin : 𝒞sub.Finite := h𝒞.finite.subset fun _ hC ↦ hC.1
  have hK_eq : ⋃₀ 𝒞sub = K := h𝒞.sUnion_sep_subset hsep
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : Nonempty K := ⟨⟨x₀, hx₀K⟩⟩
  have : BaireSpace K := BaireSpace.of_t2Space_locallyCompactSpace
  have : Finite 𝒞sub := h𝒞sub_fin.to_subtype
  let C_K : 𝒞sub → Set K := fun C ↦ ((↑) : K → Fin n → ℝ) ⁻¹' C.1
  have huniv : interior (⋃ C : 𝒞sub, closure (C_K C)) ≠ ∅ := by
    have hcov : Set.univ = ⋃ C : 𝒞sub, C_K C := by
      ext ⟨x, hx⟩
      simp only [Set.mem_univ, Set.mem_iUnion, C_K, Set.mem_preimage, Subtype.exists, true_iff]
      have hx' : x ∈ ⋃₀ 𝒞sub := hK_eq ▸ hx
      obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx'
      exact ⟨C, hC, hxC⟩
    have hcl : (⋃ C : 𝒞sub, closure (C_K C)) = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [hcov]
      exact Set.iUnion_mono fun _ ↦ subset_closure
    rw [hcl, interior_univ]
    exact Set.univ_nonempty.ne_empty
  have hex_nnd : ∃ C : 𝒞sub, ¬ IsNowhereDense (closure (C_K C)) := by
    by_contra hall
    push Not at hall
    exact huniv (interior_iUnion_of_isClosed (fun _ ↦ isClosed_closure) hall)
  obtain ⟨C₀, hC₀_nnd⟩ := hex_nnd
  have hInt_ne : (interior (closure (C_K C₀))).Nonempty := by
    rw [IsNowhereDense, closure_closure, ← Set.not_nonempty_iff_eq_empty] at hC₀_nnd
    exact not_not.mp hC₀_nnd
  have hC₀_lc : IsLocallyClosed (C_K C₀) :=
    (h𝒞.isLocallyClosed C₀.2.1).preimage continuous_subtype_val
  obtain ⟨U₁, F₁, hU₁o, hF₁c, hEq⟩ := hC₀_lc
  have hsub_CK : U₁ ∩ interior (closure (C_K C₀)) ⊆ C_K C₀ := by
    have hcl_sub : closure (C_K C₀) ⊆ F₁ :=
      closure_minimal (hEq ▸ Set.inter_subset_right) hF₁c
    intro z ⟨hzU, hzInt⟩
    rw [hEq]
    exact ⟨hzU, hcl_sub (interior_subset hzInt)⟩
  have hO_ne : (U₁ ∩ interior (closure (C_K C₀))).Nonempty := by
    obtain ⟨z, hz⟩ := hInt_ne
    obtain ⟨w, hwInt, hwC⟩ := (mem_closure_iff_nhds.mp (interior_subset hz))
      (interior (closure (C_K C₀))) (isOpen_interior.mem_nhds hz)
    exact ⟨w, (hEq ▸ hwC).1, hwInt⟩
  obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp (hU₁o.inter isOpen_interior)
  have hWK_sub : W ∩ K ⊆ C₀.1 := by
    intro x ⟨hxW, hxK⟩
    have hxO : (⟨x, hxK⟩ : K) ∈ U₁ ∩ interior (closure (C_K C₀)) := by
      rw [← hW_eq]; exact hxW
    exact hsub_CK hxO
  have hWK_ne : (W ∩ K).Nonempty := by
    obtain ⟨⟨x, hxK⟩, hxO⟩ := hO_ne
    rw [← hW_eq] at hxO
    exact ⟨x, hxO, hxK⟩
  obtain ⟨m, π, _, hφ⟩ := h𝒞.exists_injective_isOpenEmbedding_comp C₀.2.1
  let U_m : Set (Fin m → ℝ) := (fun x : C₀.1 ↦ x.1 ∘ π) '' { x : C₀.1 | x.1 ∈ W }
  have hUm_o : IsOpen U_m :=
    hφ.isOpenMap _ (hWo.preimage continuous_subtype_val)
  have hUm_ne : U_m.Nonempty := by
    obtain ⟨x, hxW, hxK⟩ := hWK_ne
    exact ⟨x ∘ π, ⟨x, hWK_sub ⟨hxW, hxK⟩⟩, hxW, rfl⟩
  let E_m : Set (Fin m → ℝ) := (fun v : Fin n → ℝ ↦ v ∘ π) '' (C₀.1 ∩ E)
  have hC₀_def : (Set.univ : Set ℝ).Definable L C₀.1 :=
    (isSemialgebraic_definable_realOR (h𝒞.isSemialgebraic C₀.2.1)).map_expansion ι
  have hEm_def : (Set.univ : Set ℝ).Definable L E_m :=
    (hC₀_def.inter hE_def).image_comp π
  obtain ⟨V, hV_sub, hVo, hV_ne, hV_case⟩ :=
    exists_open_subset_or_disjoint_of_definable L ι homin m E_m U_m hEm_def hUm_o hUm_ne
  let O_W : Set (Fin n → ℝ) := W ∩ (fun v : Fin n → ℝ ↦ v ∘ π) ⁻¹' V
  have hOW_o : IsOpen O_W :=
    hWo.inter (hVo.preimage (continuous_pi fun i ↦ continuous_apply (π i)))
  have hOW_ne : (O_W ∩ K).Nonempty := by
    obtain ⟨y, hyV⟩ := hV_ne
    obtain ⟨x, hxW, hxy⟩ := hV_sub hyV
    dsimp only at hxy
    exact ⟨x.1, ⟨hxW, show x.1 ∘ π ∈ V by rw [hxy]; exact hyV⟩, C₀.2.2 x.2⟩
  rcases hV_case with hsub | hdisj
  · obtain ⟨z, ⟨hzW, hzV⟩, hzK, hzE⟩ := hKdiff_dense O_W hOW_o hOW_ne
    have hzC₀ : z ∈ C₀.1 := hWK_sub ⟨hzW, hzK⟩
    obtain ⟨w, ⟨hwC₀, hwE⟩, hw_eq⟩ := hsub hzV
    have hzw : (⟨z, hzC₀⟩ : C₀.1) = ⟨w, hwC₀⟩ := hφ.injective hw_eq.symm
    have hzw_val : z = w := congrArg Subtype.val hzw
    exact hzE (hzw_val ▸ hwE)
  · obtain ⟨z, ⟨hzW, hzV⟩, hzK, hzE⟩ := hKE_dense O_W hOW_o hOW_ne
    have hzC₀ : z ∈ C₀.1 := hWK_sub ⟨hzW, hzK⟩
    exact Set.disjoint_left.mp hdisj hzV ⟨z, ⟨hzC₀, hzE⟩, rfl⟩

end

end Papers.arxiv_2410_13053
