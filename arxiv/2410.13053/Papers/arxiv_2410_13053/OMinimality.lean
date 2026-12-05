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

end

end Papers.arxiv_2410_13053
