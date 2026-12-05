module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rayan Harfouche, Giovanni Piccioli, and Lenka Zdeborová, "Integer Traffic Assignment Problem:
Algorithms and Insights on Random Graphs", arXiv:2405.10763 (v1), https://arxiv.org/abs/2405.10763,
DOI 10.1103/PhysRevE.111.014316 (Physical Review E 111.1, 2025: 014316). Original paper copyright
(c) 2024 the authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_10763.Defs
public import Papers.arxiv_2405_10763.WardropKkt
public import Papers.arxiv_2405_10763.ScalingCore
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Order.LiminfLimsup

/-!
# Scaling Regimes, Wardrop Equilibrium, and RRG Thermodynamic Limit

Umbrella and ensemble module for Sections 3–4 and Appendices F–H of Harfouche, Piccioli, and
Zdeborová (`arXiv:2405.10763v1`). Re-exports `Papers.arxiv_2405_10763.WardropKkt` (scaling
parameters `ρ, η`, shortest-path baseline `H_SP`, BPR cost, Wardrop's second principle, and KKT
equivalence) and `Papers.arxiv_2405_10763.ScalingCore` (maximum fractional flow lemma, `F_int`
bounds, TAP lower bound, TAP–ITAP energy ratio convergence, and demand-scaling invariance), and
formalizes the random `d`-regular graph (RRG) + uniform origin-destination ensemble and degeneracy
limit conjecture.

## Main declarations

- **RRG + uniform OD ensemble & degeneracy limit conjecture**:
  `Papers.arxiv_2405_10763.rrgFinset`,
  `Papers.arxiv_2405_10763.exists_large_rrgFinset_nonempty`,
  `Papers.arxiv_2405_10763.rrgPMF`,
  `Papers.arxiv_2405_10763.distinctPairFinset`,
  `Papers.arxiv_2405_10763.uniformDistinctPairPMF`,
  `Papers.arxiv_2405_10763.randomDemandPMF`,
  `Papers.arxiv_2405_10763.rrgDemandPMF`,
  `Papers.arxiv_2405_10763.tapInstanceDegeneracy`,
  `Papers.arxiv_2405_10763.tapInstanceFracIntPaths`,
  `Papers.arxiv_2405_10763.expectedAvgDegeneracy`,
  `Papers.arxiv_2405_10763.expectedFracIntPaths`,
  `Papers.arxiv_2405_10763.expectedFracIntPaths_bounds`,
  `Papers.arxiv_2405_10763.rrgSizeFilter`,
  `Papers.arxiv_2405_10763.degenLimitFilter`,
  `Papers.arxiv_2405_10763.degenLimitFilter_neBot`,
  `Papers.arxiv_2405_10763.DegeneracyLimitConjecture`,
  `Papers.arxiv_2405_10763.tendsto_expectedFracIntPaths_of_degeneracyLimitConjecture`,
  `Papers.arxiv_2405_10763.tendsto_expectedFracIntPaths_limit_of_degeneracyLimitConjecture`.

## Source correspondence

From `main.tex` (`arXiv:2405.10763v1`, Section 3 &
`\label{conj:limit_degen}`):
- `rrgFinset`, `rrgPMF`: uniform distribution over `d`-regular simple graphs on `Fin N`
- `distinctPairFinset`, `uniformDistinctPairPMF`, `randomDemandPMF`: `M` i.i.d. uniform distinct
  origin-destination pairs `(x, y)` (`x ≠ y`)
- `expectedAvgDegeneracy`, `expectedFracIntPaths`, `expectedFracIntPaths_bounds`: ensemble
  averages `𝔼[K]` and `𝔼[F_int]` and the pointwise-averaged bound
  `1 - (𝔼[K] - 1) / etaParam M N ≤ 𝔼[F_int] ≤ 1`
- `DegeneracyLimitConjecture`, `tendsto_expectedFracIntPaths_of_degeneracyLimitConjecture`:
  thermodynamic limit conjecture `𝔼[K] → κ(η)` with `lim_{η → ∞} κ(η) = κ_lim` implying
  `lim_{η → ∞} 𝔼[F_int] = 1`.

## Formalization notes

- In `\label{conj:limit_degen}` and the subsequent limit for `F_int`, the thermodynamic limit
  `M, N \to \infty` with `M / (N(N-1)) = \eta` is taken along graph sizes `N` for which `d`-regular
  graphs exist (e.g., `k * (d + 1)`) and integer path counts `M` approaching density `\eta`. On
  disconnected `d`-regular graphs `G` (which occur with positive finite-`N` probability for
  `N \ge 2d + 2`), instances `(G, D)` with positive demand across distinct connected components
  admit no feasible TAP path flow and are assigned neutral values `K = 1` and `F_int = 1` so that
  `1 - (K - 1) / \eta \le F_int \le 1` holds everywhere.

## Formalization Notes

None.
-/

@[expose] public section

open Finset ENNReal Papers.arxiv_2405_10763

/-! ### Section 7: Random regular graph ensemble and degeneracy limit conjecture -/

/-- Finite set of all `d`-regular simple graphs on `Fin N`. -/
noncomputable def Papers.arxiv_2405_10763.rrgFinset (N d : ℕ) :
    Finset (SimpleGraph (Fin N)) := by
  classical
  exact Finset.univ.filter (fun G : SimpleGraph (Fin N) ↦ ∀ v : Fin N, #{w : Fin N | G.Adj v w} = d)

theorem Papers.arxiv_2405_10763.rrgFinset_def (N d : ℕ) :
    rrgFinset N d = by
      classical
      exact Finset.univ.filter
        (fun G : SimpleGraph (Fin N) ↦ ∀ v : Fin N, #{w : Fin N | G.Adj v w} = d) := rfl

@[simp]
theorem Papers.arxiv_2405_10763.mem_rrgFinset_iff
    (N d : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    G ∈ rrgFinset N d ↔ G.IsRegularOfDegree d := by
  classical
  simp only [rrgFinset_def, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun v ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine iff_of_eq (congrArg (· = d) (Finset.card_bij (fun w _ ↦ w)
    (fun w hw ↦ by simpa [SimpleGraph.mem_neighborFinset] using hw)
    (fun _ _ _ _ h ↦ h)
    (fun w hw ↦ ⟨w, by simpa [SimpleGraph.mem_neighborFinset] using hw, rfl⟩)))

/-- For every `d : ℕ` and `N₀ : ℕ`, there exists `N ≥ max 2 N₀` with `(rrgFinset N d).Nonempty`. -/
theorem Papers.arxiv_2405_10763.exists_large_rrgFinset_nonempty (d N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 2 ≤ N ∧ (rrgFinset N d).Nonempty := by
  let k : ℕ := max 2 N₀
  let N : ℕ := k * (d + 1)
  have hN₀ : N₀ ≤ N :=
    le_trans (le_max_right 2 N₀) (Nat.le_mul_of_pos_right k (Nat.succ_pos d))
  have hN2 : 2 ≤ N :=
    le_trans (le_max_left 2 N₀) (Nat.le_mul_of_pos_right k (Nat.succ_pos d))
  let H : SimpleGraph (Fin k × Fin (d + 1)) :=
    { Adj := fun p q ↦ p.1 = q.1 ∧ p.2 ≠ q.2
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  have hH_reg : H.IsRegularOfDegree d := by
    intro p
    have hnf : H.neighborFinset p =
        ({p.1} : Finset (Fin k)) ×ˢ (Finset.univ.erase p.2) := by
      ext q
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_product,
      Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ p.2),
      Finset.card_univ, Fintype.card_fin]
    omega
  let G : SimpleGraph (Fin N) := H.map finProdFinEquiv.toEmbedding
  have hG_reg : G.IsRegularOfDegree d := by
    intro v
    obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective v
    rw [show finProdFinEquiv p = finProdFinEquiv.toEmbedding p from rfl,
      SimpleGraph.degree_map_apply]
    exact hH_reg p
  exact ⟨N, hN₀, hN2, ⟨G, (mem_rrgFinset_iff N d G).mpr hG_reg⟩⟩

/-- Uniform probability mass function on a nonempty finite set `s : Finset α`. -/
noncomputable def Papers.arxiv_2405_10763.uniformPMFOfFinset
    {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  let f : α → ℝ≥0∞ := fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0
  have hsum : ∑ a ∈ s, f a = 1 := by
    dsimp only [f]
    rw [Finset.sum_congr rfl (fun a ha ↦ ite_eq_left_iff.mpr fun hneg ↦ False.elim (hneg ha)),
      Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
      (ENNReal.natCast_ne_top s.card)
  have hsupp : ∀ a ∉ s, f a = 0 := fun a ha ↦
    ite_eq_right_iff.mpr fun hpos ↦ False.elim (ha hpos)
  exact PMF.ofFinset f s hsum hsupp

theorem Papers.arxiv_2405_10763.uniformPMFOfFinset_apply
    {α : Type*} (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformPMFOfFinset s hs a = by
      classical
      exact if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rfl

theorem Papers.arxiv_2405_10763.mem_support_uniformPMFOfFinset_iff
    {α : Type*} (s : Finset α) (hs : s.Nonempty) (a : α) :
    a ∈ (uniformPMFOfFinset s hs).support ↔ a ∈ s := by
  classical
  rw [PMF.mem_support_iff, uniformPMFOfFinset_apply]
  split_ifs with ha <;> simp [ha]

/-- Uniform probability mass function over all `d`-regular simple graphs on `Fin N`. -/
noncomputable def Papers.arxiv_2405_10763.rrgPMF
    (N d : ℕ) (hrrg : (rrgFinset N d).Nonempty) : PMF (SimpleGraph (Fin N)) :=
  uniformPMFOfFinset (rrgFinset N d) hrrg

theorem Papers.arxiv_2405_10763.rrgPMF_def
    (N d : ℕ) (hrrg : (rrgFinset N d).Nonempty) :
    rrgPMF N d hrrg = uniformPMFOfFinset (rrgFinset N d) hrrg := rfl

theorem Papers.arxiv_2405_10763.mem_support_rrgPMF_iff
    (N d : ℕ) (hrrg : (rrgFinset N d).Nonempty)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    G ∈ (rrgPMF N d hrrg).support ↔ G.IsRegularOfDegree d := by
  rw [rrgPMF_def, mem_support_uniformPMFOfFinset_iff, mem_rrgFinset_iff]

/-- Finset `(Finset.univ : Finset (Fin N)).offDiag` of ordered distinct vertex pairs `(x, y)`. -/
def Papers.arxiv_2405_10763.distinctPairFinset (N : ℕ) : Finset (Fin N × Fin N) :=
  (Finset.univ : Finset (Fin N)).offDiag

theorem Papers.arxiv_2405_10763.distinctPairFinset_def (N : ℕ) :
    distinctPairFinset N = (Finset.univ : Finset (Fin N)).offDiag := rfl

@[simp]
theorem Papers.arxiv_2405_10763.mem_distinctPairFinset_iff (N : ℕ) (z : Fin N × Fin N) :
    z ∈ distinctPairFinset N ↔ z.1 ≠ z.2 := by
  rw [distinctPairFinset_def, Finset.mem_offDiag]
  simp

theorem Papers.arxiv_2405_10763.distinctPairFinset_nonempty (N : ℕ) (hN : 2 ≤ N) :
    (distinctPairFinset N).Nonempty := by
  let x₀ : Fin N := ⟨0, lt_of_lt_of_le zero_lt_two hN⟩
  let x₁ : Fin N := ⟨1, lt_of_lt_of_le one_lt_two hN⟩
  have hne : x₀ ≠ x₁ := fun h ↦ zero_ne_one (congrArg Fin.val h)
  exact ⟨(x₀, x₁), (mem_distinctPairFinset_iff N (x₀, x₁)).mpr hne⟩

/-- Uniform probability mass function over ordered pairs of distinct vertices `(x, y)` in
`Fin N`. -/
noncomputable def Papers.arxiv_2405_10763.uniformDistinctPairPMF
    (N : ℕ) (hN : 2 ≤ N) : PMF (Fin N × Fin N) :=
  uniformPMFOfFinset (distinctPairFinset N) (distinctPairFinset_nonempty N hN)

theorem Papers.arxiv_2405_10763.uniformDistinctPairPMF_def (N : ℕ) (hN : 2 ≤ N) :
    uniformDistinctPairPMF N hN =
      uniformPMFOfFinset (distinctPairFinset N) (distinctPairFinset_nonempty N hN) := rfl

theorem Papers.arxiv_2405_10763.mem_support_uniformDistinctPairPMF_iff
    (N : ℕ) (hN : 2 ≤ N) (z : Fin N × Fin N) :
    z ∈ (uniformDistinctPairPMF N hN).support ↔ z.1 ≠ z.2 := by
  rw [uniformDistinctPairPMF_def, mem_support_uniformPMFOfFinset_iff, mem_distinctPairFinset_iff]

/-- Distribution of `M` independent uniform samples from `distinctPairFinset N`. -/
noncomputable def Papers.arxiv_2405_10763.iidPairPMF
    (N : ℕ) (hN : 2 ≤ N) : (M : ℕ) → PMF (Fin M → Fin N × Fin N)
  | 0 => PMF.pure Fin.elim0
  | M + 1 =>
      (uniformDistinctPairPMF N hN).bind fun pair ↦
        (iidPairPMF N hN M).map (Fin.cons pair)

@[simp]
theorem Papers.arxiv_2405_10763.iidPairPMF_zero (N : ℕ) (hN : 2 ≤ N) :
    iidPairPMF N hN 0 = PMF.pure Fin.elim0 := rfl

@[simp]
theorem Papers.arxiv_2405_10763.iidPairPMF_succ (N : ℕ) (hN : 2 ≤ N) (M : ℕ) :
    iidPairPMF N hN (M + 1) =
      (uniformDistinctPairPMF N hN).bind fun pair ↦
        (iidPairPMF N hN M).map (Fin.cons pair) := rfl

private lemma Papers.arxiv_2405_10763.mem_support_iidPairPMF
    (N : ℕ) (hN : 2 ≤ N) : ∀ (M : ℕ) (od : Fin M → Fin N × Fin N),
    od ∈ (iidPairPMF N hN M).support → ∀ μ : Fin M, (od μ).1 ≠ (od μ).2
  | 0, _, _, μ => Fin.elim0 μ
  | M + 1, od, hod, μ => by
      rw [iidPairPMF_succ, PMF.mem_support_bind_iff] at hod
      obtain ⟨pair, hpair, hmap⟩ := hod
      rw [PMF.mem_support_map_iff] at hmap
      obtain ⟨od', hod', rfl⟩ := hmap
      refine Fin.cases ?_ ?_ μ
      · exact (mem_support_uniformDistinctPairPMF_iff N hN pair).mp hpair
      · intro ν
        exact mem_support_iidPairPMF N hN M od' hod' ν

/-- Distribution `randomDemandPMF N M hN` over integer demand matrices `Fin N → Fin N → ℕ`
induced by `M` i.i.d. uniform ordered pairs of distinct vertices. -/
noncomputable def Papers.arxiv_2405_10763.randomDemandPMF
    (N M : ℕ) (hN : 2 ≤ N) : PMF (Fin N → Fin N → ℕ) :=
  (iidPairPMF N hN M).map demandMatrixOfOD

theorem Papers.arxiv_2405_10763.randomDemandPMF_def (N M : ℕ) (hN : 2 ≤ N) :
    randomDemandPMF N M hN = (iidPairPMF N hN M).map demandMatrixOfOD := rfl

theorem Papers.arxiv_2405_10763.randomDemandPMF_support_diag_zero
    (N M : ℕ) (hN : 2 ≤ N) {D : Fin N → Fin N → ℕ}
    (hD : D ∈ (randomDemandPMF N M hN).support) (x : Fin N) :
    D x x = 0 := by
  rw [randomDemandPMF_def, PMF.mem_support_map_iff] at hD
  obtain ⟨od, hod, rfl⟩ := hD
  have hne := mem_support_iidPairPMF N hN M od hod
  rw [demandMatrixOfOD_def, Finset.card_eq_zero]
  ext μ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro hpair
  exact hne μ (Prod.ext_iff.mp hpair |>.1.trans (Prod.ext_iff.mp hpair |>.2.symm))

theorem Papers.arxiv_2405_10763.randomDemandPMF_support_sum
    (N M : ℕ) (hN : 2 ≤ N) {D : Fin N → Fin N → ℕ}
    (hD : D ∈ (randomDemandPMF N M hN).support) :
    ∑ x : Fin N, ∑ y : Fin N, D x y = M := by
  rw [randomDemandPMF_def, PMF.mem_support_map_iff] at hD
  obtain ⟨od, _, rfl⟩ := hD
  exact sum_demandMatrixOfOD od

/-- Joint distribution `rrgDemandPMF N d M hN hrrg` over `(G, D)` with `G ~ rrgPMF N d hrrg` and
`D ~ randomDemandPMF N M hN`. -/
noncomputable def Papers.arxiv_2405_10763.rrgDemandPMF
    (N d M : ℕ) (hN : 2 ≤ N) (hrrg : (rrgFinset N d).Nonempty) :
    PMF (SimpleGraph (Fin N) × (Fin N → Fin N → ℕ)) :=
  (rrgPMF N d hrrg).bind fun G ↦ (randomDemandPMF N M hN).map (fun D ↦ (G, D))

theorem Papers.arxiv_2405_10763.rrgDemandPMF_def
    (N d M : ℕ) (hN : 2 ≤ N) (hrrg : (rrgFinset N d).Nonempty) :
    rrgDemandPMF N d M hN hrrg =
      (rrgPMF N d hrrg).bind fun G ↦ (randomDemandPMF N M hN).map (fun D ↦ (G, D)) := rfl

theorem Papers.arxiv_2405_10763.mem_support_rrgDemandPMF_snd
    (N d M : ℕ) (hN : 2 ≤ N) (hrrg : (rrgFinset N d).Nonempty)
    {x : SimpleGraph (Fin N) × (Fin N → Fin N → ℕ)}
    (hx : x ∈ (rrgDemandPMF N d M hN hrrg).support) :
    x.2 ∈ (randomDemandPMF N M hN).support := by
  rw [rrgDemandPMF_def, PMF.mem_support_bind_iff] at hx
  obtain ⟨G, _, hmap⟩ := hx
  rw [PMF.mem_support_map_iff] at hmap
  obtain ⟨D, hD, rfl⟩ := hmap
  exact hD

/-- Per-instance TAP degeneracy `K(G, D)` (defaulting to `1` on infeasible disconnected pairs). -/
noncomputable def Papers.arxiv_2405_10763.tapInstanceDegeneracy
    {N : ℕ} (G : SimpleGraph (Fin N)) (φ φ' : ℝ → ℝ) (D : Fin N → Fin N → ℕ) : ℝ := by
  classical
  exact if h : ∃ hTap : TapPathFlow G (fun x y ↦ (D x y : ℝ)),
      IsTapGlobalMin G φ (fun x y ↦ (D x y : ℝ)) hTap.edgeFlow then
    avgTapDegeneracy G φ' (Classical.choose h).edgeFlow (fun x y ↦ (D x y : ℝ))
  else 1

theorem Papers.arxiv_2405_10763.tapInstanceDegeneracy_def
    {N : ℕ} (G : SimpleGraph (Fin N)) (φ φ' : ℝ → ℝ) (D : Fin N → Fin N → ℕ) :
    tapInstanceDegeneracy G φ φ' D = by
      classical
      exact if h : ∃ hTap : TapPathFlow G (fun x y ↦ (D x y : ℝ)),
          IsTapGlobalMin G φ (fun x y ↦ (D x y : ℝ)) hTap.edgeFlow then
        avgTapDegeneracy G φ' (Classical.choose h).edgeFlow (fun x y ↦ (D x y : ℝ))
      else 1 := rfl

/-- Under strictly convex edge costs `φ` on `[0, ∞)`, `tapInstanceDegeneracy G φ φ' D` equals
`avgTapDegeneracy G φ' I (fun x y ↦ (D x y : ℝ))` for every TAP global minimum edge flow `I`
(uniqueness of Wardrop support paths and average degeneracy at TAP optimality). -/
theorem Papers.arxiv_2405_10763.tapInstanceDegeneracy_eq_of_isTapGlobalMin_of_strictConvex
    {N : ℕ} (G : SimpleGraph (Fin N)) [inst : DecidableRel G.Adj] {φ : ℝ → ℝ} (φ' : ℝ → ℝ)
    {D : Fin N → Fin N → ℕ} {I : Sym2 (Fin N) → ℝ}
    (hφ : StrictConvexOn ℝ (Set.Ici 0) φ)
    (hmin : IsTapGlobalMin G φ (fun x y ↦ (D x y : ℝ)) I) :
    tapInstanceDegeneracy G φ φ' D = avgTapDegeneracy G φ' I (fun x y ↦ (D x y : ℝ)) := by
  classical
  obtain rfl : inst = Classical.decRel G.Adj := Subsingleton.elim _ _
  obtain ⟨hTap, rfl⟩ := hmin.1
  rw [tapInstanceDegeneracy_def]
  split_ifs with hex
  · rw [tapGlobalMin_edgeFlow_eq_of_strictConvex hφ (Classical.choose_spec hex) hmin]
  · exact False.elim (hex ⟨hTap, hmin⟩)

/-- Per-instance TAP integer-path fraction `F_int(G, D)` (defaulting to `1` on infeasible
disconnected pairs). -/
noncomputable def Papers.arxiv_2405_10763.tapInstanceFracIntPaths
    {N : ℕ} (G : SimpleGraph (Fin N)) (φ : ℝ → ℝ) (D : Fin N → Fin N → ℕ) : ℝ := by
  classical
  exact if h : ∃ hTap : TapPathFlow G (fun x y ↦ (D x y : ℝ)),
      IsTapGlobalMin G φ (fun x y ↦ (D x y : ℝ)) hTap.edgeFlow then
    fracIntPaths D (Classical.choose h)
  else 1

theorem Papers.arxiv_2405_10763.tapInstanceFracIntPaths_def
    {N : ℕ} (G : SimpleGraph (Fin N)) (φ : ℝ → ℝ) (D : Fin N → Fin N → ℕ) :
    tapInstanceFracIntPaths G φ D = by
      classical
      exact if h : ∃ hTap : TapPathFlow G (fun x y ↦ (D x y : ℝ)),
          IsTapGlobalMin G φ (fun x y ↦ (D x y : ℝ)) hTap.edgeFlow then
        fracIntPaths D (Classical.choose h)
      else 1 := rfl

/-- Ensemble average TAP path degeneracy `𝔼_{G, D}[K]` under `rrgDemandPMF`. -/
noncomputable def Papers.arxiv_2405_10763.expectedAvgDegeneracy
    (N d M : ℕ) (hN : 2 ≤ N) (hrrg : (rrgFinset N d).Nonempty) (φ φ' : ℝ → ℝ) : ℝ :=
  ∑' x : SimpleGraph (Fin N) × (Fin N → Fin N → ℕ),
    (rrgDemandPMF N d M hN hrrg x).toReal * tapInstanceDegeneracy x.1 φ φ' x.2

theorem Papers.arxiv_2405_10763.expectedAvgDegeneracy_def
    (N d M : ℕ) (hN : 2 ≤ N) (hrrg : (rrgFinset N d).Nonempty) (φ φ' : ℝ → ℝ) :
    expectedAvgDegeneracy N d M hN hrrg φ φ' =
      ∑' x : SimpleGraph (Fin N) × (Fin N → Fin N → ℕ),
        (rrgDemandPMF N d M hN hrrg x).toReal * tapInstanceDegeneracy x.1 φ φ' x.2 := rfl

/-- Ensemble average TAP integer-path fraction `𝔼_{G, D}[F_int]` under `rrgDemandPMF`. -/
noncomputable def Papers.arxiv_2405_10763.expectedFracIntPaths
    (N d M : ℕ) (hN : 2 ≤ N) (hrrg : (rrgFinset N d).Nonempty) (φ : ℝ → ℝ) : ℝ :=
  ∑' x : SimpleGraph (Fin N) × (Fin N → Fin N → ℕ),
    (rrgDemandPMF N d M hN hrrg x).toReal * tapInstanceFracIntPaths x.1 φ x.2

theorem Papers.arxiv_2405_10763.expectedFracIntPaths_def
    (N d M : ℕ) (hN : 2 ≤ N) (hrrg : (rrgFinset N d).Nonempty) (φ : ℝ → ℝ) :
    expectedFracIntPaths N d M hN hrrg φ =
      ∑' x : SimpleGraph (Fin N) × (Fin N → Fin N → ℕ),
        (rrgDemandPMF N d M hN hrrg x).toReal * tapInstanceFracIntPaths x.1 φ x.2 := rfl

private lemma Papers.arxiv_2405_10763.tapInstanceDegeneracy_nonneg
    {N : ℕ} (G : SimpleGraph (Fin N)) (φ φ' : ℝ → ℝ) (D : Fin N → Fin N → ℕ) :
    0 ≤ tapInstanceDegeneracy G φ φ' D := by
  classical
  rw [tapInstanceDegeneracy_def]
  split_ifs
  · rw [avgTapDegeneracy_def]
    exact div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> positivity)
      (Nat.cast_nonneg _)
  · exact zero_le_one

private lemma Papers.arxiv_2405_10763.tapInstanceDegeneracy_le_bound
    (N : ℕ) (φ φ' : ℝ → ℝ) :
    ∃ B : ℝ, ∀ (G : SimpleGraph (Fin N)) (D : Fin N → Fin N → ℕ),
      tapInstanceDegeneracy G φ φ' D ≤ B := by
  classical
  let f : SimpleGraph (Fin N) → ℝ := fun G ↦
    1 + ∑ x : Fin N, ∑ y : Fin N, (Fintype.card (G.Path x y) : ℝ)
  obtain ⟨G₀, _, hG₀⟩ := Finset.exists_max_image (Finset.univ : Finset (SimpleGraph (Fin N))) f
    Finset.univ_nonempty
  refine ⟨f G₀, fun G D ↦ le_trans ?_ (hG₀ G (Finset.mem_univ G))⟩
  rw [tapInstanceDegeneracy_def]
  split_ifs with hex
  · dsimp only [f]
    have hle : avgTapDegeneracy G φ' (Classical.choose hex).edgeFlow (fun x y ↦ (D x y : ℝ)) ≤
        ∑ x : Fin N, ∑ y : Fin N, (Fintype.card (G.Path x y) : ℝ) := by
      rw [avgTapDegeneracy_def]
      rcases Nat.eq_zero_or_pos (activeDemandCount (fun x y : Fin N ↦ (D x y : ℝ))) with hQ0 | hQpos
      · rw [hQ0, Nat.cast_zero, _root_.div_zero]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      · have hQ1 : (1 : ℝ) ≤ (activeDemandCount (fun x y : Fin N ↦ (D x y : ℝ)) : ℝ) :=
          Nat.one_le_cast.mpr hQpos
        refine (div_le_self (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> positivity) hQ1).trans ?_
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        split_ifs
        · exact Nat.cast_le.mpr (Finset.card_le_univ _)
        · exact Nat.cast_nonneg _
    linarith
  · dsimp only [f]
    have hnn : 0 ≤ ∑ x : Fin N, ∑ y : Fin N, (Fintype.card (G.Path x y) : ℝ) :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ Nat.cast_nonneg _
    linarith

private lemma Papers.arxiv_2405_10763.tapInstanceFracIntPaths_nonneg
    {N : ℕ} (G : SimpleGraph (Fin N)) (φ : ℝ → ℝ) (D : Fin N → Fin N → ℕ) :
    0 ≤ tapInstanceFracIntPaths G φ D := by
  classical
  rw [tapInstanceFracIntPaths_def]
  split_ifs
  · exact fracIntPaths_nonneg D _
  · exact zero_le_one

private lemma Papers.arxiv_2405_10763.tapInstanceFracIntPaths_le_one
    {N : ℕ} (G : SimpleGraph (Fin N)) (φ : ℝ → ℝ) (D : Fin N → Fin N → ℕ) :
    tapInstanceFracIntPaths G φ D ≤ 1 := by
  classical
  rw [tapInstanceFracIntPaths_def]
  split_ifs
  · exact fracIntPaths_le_one D _
  · exact le_rfl

private lemma Papers.arxiv_2405_10763.pmf_summable_toReal {α : Type*} (μ : PMF α) :
    Summable (fun a ↦ (μ a).toReal) := by
  refine @summable_of_sum_le α (fun a ↦ (μ a).toReal) 1 (fun _ ↦ ENNReal.toReal_nonneg) fun s ↦ ?_
  rw [← ENNReal.toReal_sum (fun a _ ↦ μ.apply_ne_top a)]
  calc
    (∑ a ∈ s, μ a).toReal ≤ (∑' a, μ a).toReal :=
      ENNReal.toReal_mono μ.tsum_coe_ne_top (sum_le_tsum s)
    _ = 1 := by rw [μ.tsum_coe, ENNReal.toReal_one]

private lemma Papers.arxiv_2405_10763.pmf_tsum_toReal {α : Type*} (μ : PMF α) :
    ∑' a, (μ a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a ↦ μ.apply_ne_top a), μ.tsum_coe, ENNReal.toReal_one]

private lemma Papers.arxiv_2405_10763.pmf_summable_toReal_mul_bounded
    {α : Type*} (μ : PMF α) {g : α → ℝ}
    (hg_nn : ∀ a, 0 ≤ g a) {B : ℝ} (hg_le : ∀ a, g a ≤ B) :
    Summable (fun a ↦ (μ a).toReal * g a) :=
  Summable.of_nonneg_of_le
    (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hg_nn a))
    (fun a ↦ mul_le_mul_of_nonneg_left (hg_le a) ENNReal.toReal_nonneg)
    ((pmf_summable_toReal μ).mul_right B)

/-- Ensemble average bounds `1 - (𝔼[K] - 1) / etaParam M N ≤ 𝔼[F_int] ≤ 1` for `0 < M`. -/
theorem Papers.arxiv_2405_10763.expectedFracIntPaths_bounds
    (N d M : ℕ) (hN : 2 ≤ N) (hrrg : (rrgFinset N d).Nonempty)
    {φ φ' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt φ (φ' x) (Set.Ici 0) x)
    (hM : 0 < M) :
    1 - (expectedAvgDegeneracy N d M hN hrrg φ φ' - 1) / etaParam M N ≤
        expectedFracIntPaths N d M hN hrrg φ ∧
      expectedFracIntPaths N d M hN hrrg φ ≤ 1 := by
  classical
  let μ := rrgDemandPMF N d M hN hrrg
  have hpoint : ∀ x : SimpleGraph (Fin N) × (Fin N → Fin N → ℕ),
      (μ x).toReal * (1 - (tapInstanceDegeneracy x.1 φ φ' x.2 - 1) / etaParam M N) ≤
        (μ x).toReal * tapInstanceFracIntPaths x.1 φ x.2 := by
    intro x
    by_cases hx : x ∈ μ.support
    · have hxD : x.2 ∈ (randomDemandPMF N M hN).support :=
        mem_support_rrgDemandPMF_snd N d M hN hrrg hx
      have hdiag : ∀ v : Fin N, x.2 v v = 0 :=
        randomDemandPMF_support_diag_zero N M hN hxD
      have hsum : ∑ u : Fin N, ∑ v : Fin N, x.2 u v = M :=
        randomDemandPMF_support_sum N M hN hxD
      have hineq : 1 - (tapInstanceDegeneracy x.1 φ φ' x.2 - 1) / etaParam M N ≤
          tapInstanceFracIntPaths x.1 φ x.2 := by
        rw [tapInstanceDegeneracy_def, tapInstanceFracIntPaths_def]
        split_ifs with hex
        · let hStar := Classical.choose hex
          have hStar_min : IsTapGlobalMin x.1 φ (fun u v ↦ (x.2 u v : ℝ)) hStar.edgeFlow :=
            Classical.choose_spec hex
          have hStar_deriv : ∀ e ∈ x.1.edgeFinset,
              HasDerivWithinAt φ (φ' (hStar.edgeFlow e)) (Set.Ici 0) (hStar.edgeFlow e) :=
            fun e _ ↦ hderiv (hStar.edgeFlow e) (hStar.edgeFlow_nonneg e)
          have hlb := fracIntPaths_ge_one_sub_degen hStar hStar_min.isTapLocalMin hStar_deriv
            hdiag (by simpa [hsum] using hM)
          simpa [hsum] using hlb
        · norm_num
      exact mul_le_mul_of_nonneg_left hineq ENNReal.toReal_nonneg
    · have hμ0 : μ x = 0 := (μ.apply_eq_zero_iff x).mpr hx
      simp [hμ0]
  obtain ⟨B, hB⟩ := tapInstanceDegeneracy_le_bound N φ φ'
  have hsum1 : Summable (fun x ↦ (μ x).toReal) := pmf_summable_toReal μ
  have hsumK : Summable (fun x ↦ (μ x).toReal * tapInstanceDegeneracy x.1 φ φ' x.2) :=
    pmf_summable_toReal_mul_bounded μ (fun x ↦ tapInstanceDegeneracy_nonneg x.1 φ φ' x.2)
      (fun x ↦ hB x.1 x.2)
  have hsumF : Summable (fun x ↦ (μ x).toReal * tapInstanceFracIntPaths x.1 φ x.2) :=
    pmf_summable_toReal_mul_bounded μ (fun x ↦ tapInstanceFracIntPaths_nonneg x.1 φ x.2)
      (fun x ↦ tapInstanceFracIntPaths_le_one x.1 φ x.2)
  have hrew : (fun x ↦
      (μ x).toReal * (1 - (tapInstanceDegeneracy x.1 φ φ' x.2 - 1) / etaParam M N)) =
      fun x ↦ (μ x).toReal -
        ((μ x).toReal * tapInstanceDegeneracy x.1 φ φ' x.2 - (μ x).toReal) / etaParam M N := by
    ext x
    ring
  have hsum_lhs : Summable (fun x ↦
      (μ x).toReal * (1 - (tapInstanceDegeneracy x.1 φ φ' x.2 - 1) / etaParam M N)) := by
    rw [hrew]
    exact hsum1.sub ((hsumK.sub hsum1).div_const _)
  have htsum_le := Summable.tsum_le_tsum hpoint hsum_lhs hsumF
  have hlhs_eq :
      (∑' x, (μ x).toReal * (1 - (tapInstanceDegeneracy x.1 φ φ' x.2 - 1) / etaParam M N)) =
        1 - (expectedAvgDegeneracy N d M hN hrrg φ φ' - 1) / etaParam M N := by
    rw [hrew, Summable.tsum_sub hsum1 ((hsumK.sub hsum1).div_const _), tsum_div_const,
      Summable.tsum_sub hsumK hsum1, pmf_tsum_toReal]
    rfl
  refine ⟨hlhs_eq ▸ htsum_le, ?_⟩
  have hle1 : ∑' x, (μ x).toReal * tapInstanceFracIntPaths x.1 φ x.2 ≤ ∑' x, (μ x).toReal :=
    Summable.tsum_le_tsum
      (fun x ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
        (tapInstanceFracIntPaths_le_one x.1 φ x.2))
      hsumF hsum1
  rwa [pmf_tsum_toReal] at hle1

/-- Filter `rrgSizeFilter d` of vertex counts `N → ∞` with `2 ≤ N` and nonempty `rrgFinset N d`. -/
noncomputable def Papers.arxiv_2405_10763.rrgSizeFilter (d : ℕ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {N : ℕ | 2 ≤ N ∧ (rrgFinset N d).Nonempty}

theorem Papers.arxiv_2405_10763.rrgSizeFilter_def (d : ℕ) :
    rrgSizeFilter d =
      Filter.atTop ⊓ Filter.principal {N : ℕ | 2 ≤ N ∧ (rrgFinset N d).Nonempty} := rfl

instance Papers.arxiv_2405_10763.instNeBotRrgSizeFilter (d : ℕ) :
    Filter.NeBot (rrgSizeFilter d) := by
  rw [rrgSizeFilter_def, Filter.inf_principal_neBot_iff]
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  obtain ⟨N₀, hN₀⟩ := hs
  obtain ⟨N, hle, hN2, hrrg⟩ := exists_large_rrgFinset_nonempty d N₀
  exact ⟨N, hN₀ N hle, ⟨hN2, hrrg⟩⟩

/-- Thermodynamic limit filter `degenLimitFilter d η` over `(N, M) : ℕ × ℕ` with `N → ∞` along
`rrgSizeFilter d` and `etaParam M N → η`. -/
noncomputable def Papers.arxiv_2405_10763.degenLimitFilter (d : ℕ) (η : ℝ) : Filter (ℕ × ℕ) :=
  Filter.comap Prod.fst (rrgSizeFilter d) ⊓
    Filter.comap (fun p : ℕ × ℕ ↦ etaParam p.2 p.1) (nhds η)

theorem Papers.arxiv_2405_10763.degenLimitFilter_def (d : ℕ) (η : ℝ) :
    degenLimitFilter d η =
      Filter.comap Prod.fst (rrgSizeFilter d) ⊓
        Filter.comap (fun p : ℕ × ℕ ↦ etaParam p.2 p.1) (nhds η) := rfl

theorem Papers.arxiv_2405_10763.degenLimitFilter_neBot
    (d : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    Filter.NeBot (degenLimitFilter d η) := by
  rw [degenLimitFilter_def, Filter.neBot_iff]
  intro hbot
  rw [Filter.inf_eq_bot_iff] at hbot
  obtain ⟨U, hU, V, hV, huv⟩ := hbot
  rw [Filter.mem_comap] at hU hV
  obtain ⟨S, hS, hSU⟩ := hU
  obtain ⟨W, hW, hWV⟩ := hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
  rw [rrgSizeFilter_def, Filter.mem_inf_principal, Filter.mem_atTop_sets] at hS
  obtain ⟨N₀, hN₀⟩ := hS
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hleN, hN2, hrrg⟩ := exists_large_rrgFinset_nonempty d (max N₀ (K₀ + 2))
  have hN_ge_N₀ : N₀ ≤ N := le_trans (le_max_left _ _) hleN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hden_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) :=
    mul_pos (zero_lt_one.trans hN1) (sub_pos.mpr hN1)
  have hK₀_lt_den : (K₀ : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by
    have h1 : (K₀ : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : K₀ < N)
    have h2 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    calc
      (K₀ : ℝ) < (N : ℝ) := h1
      _ = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * ((N : ℝ) - 1) := mul_le_mul_of_nonneg_left h2 (zero_lt_one.trans hN1).le
  have hinv_lt_ε : 1 / ((N : ℝ) * ((N : ℝ) - 1)) < ε := by
    rw [div_lt_iff₀ hden_pos]
    have h1 : 1 < ε * (K₀ : ℝ) := (div_lt_iff₀' hε).mp hK₀
    exact lt_trans h1 (mul_lt_mul_of_pos_left hK₀_lt_den hε)
  let M : ℕ := Nat.floor (η * ((N : ℝ) * ((N : ℝ) - 1)))
  have hprod_nn : 0 ≤ η * ((N : ℝ) * ((N : ℝ) - 1)) := mul_nonneg hη hden_pos.le
  have hM_le : (M : ℝ) ≤ η * ((N : ℝ) * ((N : ℝ) - 1)) := Nat.floor_le hprod_nn
  have hlt_M1 : η * ((N : ℝ) * ((N : ℝ) - 1)) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hη_le : etaParam M N ≤ η := by
    rw [etaParam_def]
    exact (div_le_iff₀ hden_pos).mpr hM_le
  have hη_lt : η < etaParam M N + ε := by
    rw [etaParam_def]
    have h1 : η < ((M : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) - 1)) :=
      (lt_div_iff₀ hden_pos).mpr hlt_M1
    rw [add_div] at h1
    linarith
  have hdist : dist (etaParam M N) η < ε := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  have hmemS : N ∈ S := hN₀ N hN_ge_N₀ ⟨hN2, hrrg⟩
  have hmemU : (N, M) ∈ U := hSU hmemS
  have hmemV : (N, M) ∈ V := hWV (hball hdist)
  exact Set.eq_empty_iff_forall_notMem.mp huv (N, M) ⟨hmemU, hmemV⟩

/-- Sequence `expectedAvgDegeneracySeq d φ φ'` of ensemble-averaged TAP degeneracies indexed by
`(N, M) : ℕ × ℕ` (defaulting to `0` outside valid `d`-regular graph sizes). -/
noncomputable def Papers.arxiv_2405_10763.expectedAvgDegeneracySeq
    (d : ℕ) (φ φ' : ℝ → ℝ) (p : ℕ × ℕ) : ℝ := by
  classical
  exact if h : 2 ≤ p.1 ∧ (rrgFinset p.1 d).Nonempty then
    expectedAvgDegeneracy p.1 d p.2 h.1 h.2 φ φ'
  else 0

theorem Papers.arxiv_2405_10763.expectedAvgDegeneracySeq_def
    (d : ℕ) (φ φ' : ℝ → ℝ) (p : ℕ × ℕ) :
    expectedAvgDegeneracySeq d φ φ' p = by
      classical
      exact if h : 2 ≤ p.1 ∧ (rrgFinset p.1 d).Nonempty then
        expectedAvgDegeneracy p.1 d p.2 h.1 h.2 φ φ'
      else 0 := rfl

/-- Sequence `expectedFracIntPathsSeq d φ` of ensemble-averaged TAP integer-path fractions indexed
by `(N, M) : ℕ × ℕ` (defaulting to `0` outside valid `d`-regular graph sizes). -/
noncomputable def Papers.arxiv_2405_10763.expectedFracIntPathsSeq
    (d : ℕ) (φ : ℝ → ℝ) (p : ℕ × ℕ) : ℝ := by
  classical
  exact if h : 2 ≤ p.1 ∧ (rrgFinset p.1 d).Nonempty then
    expectedFracIntPaths p.1 d p.2 h.1 h.2 φ
  else 0

theorem Papers.arxiv_2405_10763.expectedFracIntPathsSeq_def
    (d : ℕ) (φ : ℝ → ℝ) (p : ℕ × ℕ) :
    expectedFracIntPathsSeq d φ p = by
      classical
      exact if h : 2 ≤ p.1 ∧ (rrgFinset p.1 d).Nonempty then
        expectedFracIntPaths p.1 d p.2 h.1 h.2 φ
      else 0 := rfl

/-- Thermodynamic degeneracy-limit predicate for `d`-regular random graphs and uniform random
origin-destination pairs: as `N, M → ∞` with `M / (N * (N - 1)) → η > 0`, the ensemble-averaged
TAP path degeneracy `𝔼[K]` converges to a finite limit `κ(η)`, and `lim_{η → ∞} κ(η)` exists and
is finite. -/
def Papers.arxiv_2405_10763.DegeneracyLimitConjecture
    (d : ℕ) (φ φ' : ℝ → ℝ) : Prop :=
  ∃ (κ : ℝ → ℝ) (κ_lim : ℝ),
    (∀ η : ℝ, 0 < η →
      Filter.Tendsto (expectedAvgDegeneracySeq d φ φ') (degenLimitFilter d η) (nhds (κ η))) ∧
    Filter.Tendsto κ Filter.atTop (nhds κ_lim)

theorem Papers.arxiv_2405_10763.DegeneracyLimitConjecture_def
    (d : ℕ) (φ φ' : ℝ → ℝ) :
    DegeneracyLimitConjecture d φ φ' ↔
      ∃ (κ : ℝ → ℝ) (κ_lim : ℝ),
        (∀ η : ℝ, 0 < η →
          Filter.Tendsto (expectedAvgDegeneracySeq d φ φ') (degenLimitFilter d η) (nhds (κ η))) ∧
        Filter.Tendsto κ Filter.atTop (nhds κ_lim) := Iff.rfl

private lemma Papers.arxiv_2405_10763.expectedFracIntPathsSeq_nonneg
    (d : ℕ) (φ : ℝ → ℝ) (p : ℕ × ℕ) :
    0 ≤ expectedFracIntPathsSeq d φ p := by
  classical
  rw [expectedFracIntPathsSeq_def]
  split_ifs
  · rw [expectedFracIntPaths_def]
    exact tsum_nonneg fun x ↦
      mul_nonneg ENNReal.toReal_nonneg (tapInstanceFracIntPaths_nonneg x.1 φ x.2)
  · exact le_rfl

private lemma Papers.arxiv_2405_10763.expectedFracIntPathsSeq_le_one
    (d : ℕ) (φ : ℝ → ℝ) (p : ℕ × ℕ) :
    expectedFracIntPathsSeq d φ p ≤ 1 := by
  classical
  rw [expectedFracIntPathsSeq_def]
  split_ifs with hp
  · rw [expectedFracIntPaths_def]
    let μ := rrgDemandPMF p.1 d p.2 hp.1 hp.2
    have hsumF : Summable (fun x ↦ (μ x).toReal * tapInstanceFracIntPaths x.1 φ x.2) :=
      pmf_summable_toReal_mul_bounded μ
        (fun x ↦ tapInstanceFracIntPaths_nonneg x.1 φ x.2)
        (fun x ↦ tapInstanceFracIntPaths_le_one x.1 φ x.2)
    have hle1 := Summable.tsum_le_tsum
      (fun x ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
        (tapInstanceFracIntPaths_le_one x.1 φ x.2))
      hsumF (pmf_summable_toReal μ)
    rwa [pmf_tsum_toReal μ] at hle1
  · exact zero_le_one

/-- Under `DegeneracyLimitConjecture d φ φ'` with differentiable edge cost `φ` on `[0, ∞)`, both
the `liminf` and `limsup` of `𝔼[F_int]` along `degenLimitFilter d η` converge to `1` as
`η → ∞`. -/
theorem Papers.arxiv_2405_10763.tendsto_expectedFracIntPaths_of_degeneracyLimitConjecture
    (d : ℕ) {φ φ' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt φ (φ' x) (Set.Ici 0) x)
    (hconj : DegeneracyLimitConjecture d φ φ') :
    Filter.Tendsto
        (fun η : ℝ ↦ Filter.liminf (expectedFracIntPathsSeq d φ) (degenLimitFilter d η))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun η : ℝ ↦ Filter.limsup (expectedFracIntPathsSeq d φ) (degenLimitFilter d η))
        Filter.atTop (nhds 1) := by
  classical
  obtain ⟨κ, κ_lim, hκ_lim, hκ_top⟩ := hconj
  have hbound_η : ∀ η : ℝ, 0 < η →
      1 - (κ η - 1) / η ≤
        Filter.liminf (expectedFracIntPathsSeq d φ) (degenLimitFilter d η) ∧
      Filter.limsup (expectedFracIntPathsSeq d φ) (degenLimitFilter d η) ≤ 1 := by
    intro η hη
    have hne : Filter.NeBot (degenLimitFilter d η) := degenLimitFilter_neBot d hη.le
    have hev_valid : ∀ᶠ p : ℕ × ℕ in degenLimitFilter d η,
        2 ≤ p.1 ∧ (rrgFinset p.1 d).Nonempty := by
      rw [degenLimitFilter_def]
      exact Filter.mem_inf_of_left
        (Filter.mem_comap.mpr ⟨_, Filter.mem_inf_of_right (Filter.mem_principal_self _),
          fun _ hp ↦ hp⟩)
    have htend_η : Filter.Tendsto (fun p : ℕ × ℕ ↦ etaParam p.2 p.1)
        (degenLimitFilter d η) (nhds η) := by
      rw [degenLimitFilter_def]
      exact Filter.tendsto_comap.mono_left inf_le_right
    have hev_η_pos : ∀ᶠ p : ℕ × ℕ in degenLimitFilter d η, 0 < etaParam p.2 p.1 :=
      htend_η.eventually (lt_mem_nhds hη)
    have hev_bounds : ∀ᶠ p : ℕ × ℕ in degenLimitFilter d η,
        1 - (expectedAvgDegeneracySeq d φ φ' p - 1) / etaParam p.2 p.1 ≤
          expectedFracIntPathsSeq d φ p ∧
        expectedFracIntPathsSeq d φ p ≤ 1 := by
      filter_upwards [hev_valid, hev_η_pos] with p hp_valid hp_pos
      have hM_pos : 0 < p.2 := by
        by_contra hM0
        have hM_eq : p.2 = 0 := Nat.eq_zero_of_not_pos hM0
        rw [hM_eq, etaParam_def, Nat.cast_zero, zero_div] at hp_pos
        exact lt_irrefl 0 hp_pos
      have hb := expectedFracIntPaths_bounds p.1 d p.2 hp_valid.1 hp_valid.2 hderiv hM_pos
      rw [expectedAvgDegeneracySeq_def, expectedFracIntPathsSeq_def]
      split_ifs
      exact hb
    have hbdd_above : (degenLimitFilter d η).IsBoundedUnder (· ≤ ·)
        (expectedFracIntPathsSeq d φ) :=
      ⟨1, Filter.eventually_map.mpr
        (Filter.Eventually.of_forall (expectedFracIntPathsSeq_le_one d φ))⟩
    have hbdd_below : (degenLimitFilter d η).IsBoundedUnder (· ≥ ·)
        (expectedFracIntPathsSeq d φ) :=
      ⟨0, Filter.eventually_map.mpr
        (Filter.Eventually.of_forall (expectedFracIntPathsSeq_nonneg d φ))⟩
    have htend_lb : Filter.Tendsto
        (fun p : ℕ × ℕ ↦ 1 - (expectedAvgDegeneracySeq d φ φ' p - 1) / etaParam p.2 p.1)
        (degenLimitFilter d η) (nhds (1 - (κ η - 1) / η)) :=
      tendsto_const_nhds.sub (((hκ_lim η hη).sub tendsto_const_nhds).div htend_η hη.ne')
    refine ⟨?_, ?_⟩
    · rw [← htend_lb.liminf_eq]
      exact Filter.liminf_le_liminf (Filter.Eventually.mono hev_bounds fun _ hp ↦ hp.1)
        htend_lb.isBoundedUnder_ge hbdd_above.isCoboundedUnder_ge
    · exact Filter.limsup_le_of_le hbdd_below.isCoboundedUnder_le
        (Filter.Eventually.mono hev_bounds fun _ hp ↦ hp.2)
  have htend_lower : Filter.Tendsto (fun η : ℝ ↦ 1 - (κ η - 1) / η)
      Filter.atTop (nhds 1) := by
    have hdiv : Filter.Tendsto (fun η : ℝ ↦ (κ η - 1) / η) Filter.atTop (nhds 0) := by
      have hmul : Filter.Tendsto (fun η : ℝ ↦ (κ η - 1) * η⁻¹) Filter.atTop
          (nhds ((κ_lim - 1) * 0)) :=
        (hκ_top.sub tendsto_const_nhds).mul tendsto_inv_atTop_zero
      simpa [div_eq_mul_inv] using hmul
    simpa using tendsto_const_nhds.sub hdiv
  have hev_le_liminf : ∀ᶠ η : ℝ in Filter.atTop,
      1 - (κ η - 1) / η ≤
        Filter.liminf (expectedFracIntPathsSeq d φ) (degenLimitFilter d η) :=
    Filter.eventually_atTop.mpr ⟨1, fun η hη ↦ (hbound_η η (by linarith)).1⟩
  have hev_liminf_le_limsup : ∀ᶠ η : ℝ in Filter.atTop,
      Filter.liminf (expectedFracIntPathsSeq d φ) (degenLimitFilter d η) ≤
        Filter.limsup (expectedFracIntPathsSeq d φ) (degenLimitFilter d η) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun η hη ↦ ?_⟩
    have hη_pos : 0 < η := by linarith
    have hne : Filter.NeBot (degenLimitFilter d η) := degenLimitFilter_neBot d hη_pos.le
    have hbdd_above : (degenLimitFilter d η).IsBoundedUnder (· ≤ ·)
        (expectedFracIntPathsSeq d φ) :=
      ⟨1, Filter.eventually_map.mpr
        (Filter.Eventually.of_forall (expectedFracIntPathsSeq_le_one d φ))⟩
    have hbdd_below : (degenLimitFilter d η).IsBoundedUnder (· ≥ ·)
        (expectedFracIntPathsSeq d φ) :=
      ⟨0, Filter.eventually_map.mpr
        (Filter.Eventually.of_forall (expectedFracIntPathsSeq_nonneg d φ))⟩
    exact Filter.liminf_le_limsup hbdd_above hbdd_below
  have hev_limsup_le_one : ∀ᶠ η : ℝ in Filter.atTop,
      Filter.limsup (expectedFracIntPathsSeq d φ) (degenLimitFilter d η) ≤ (1 : ℝ) :=
    Filter.eventually_atTop.mpr ⟨1, fun η hη ↦ (hbound_η η (by linarith)).2⟩
  refine ⟨?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lower tendsto_const_nhds
      hev_le_liminf ((hev_liminf_le_limsup.and hev_limsup_le_one).mono fun _ h ↦ h.1.trans h.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lower tendsto_const_nhds
      ((hev_le_liminf.and hev_liminf_le_limsup).mono fun _ h ↦ h.1.trans h.2) hev_limsup_le_one

/-- If `𝔼[F_int]` converges along `degenLimitFilter d η` to `f η` for all sufficiently large `η`,
then `DegeneracyLimitConjecture d φ φ'` implies `f η → 1` as `η → ∞`. -/
theorem Papers.arxiv_2405_10763.tendsto_expectedFracIntPaths_limit_of_degeneracyLimitConjecture
    (d : ℕ) {φ φ' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt φ (φ' x) (Set.Ici 0) x)
    (hconj : DegeneracyLimitConjecture d φ φ')
    {f : ℝ → ℝ}
    (hf : ∀ᶠ η : ℝ in Filter.atTop,
      Filter.Tendsto (expectedFracIntPathsSeq d φ) (degenLimitFilter d η) (nhds (f η))) :
    Filter.Tendsto f Filter.atTop (nhds 1) := by
  have hliminf := (tendsto_expectedFracIntPaths_of_degeneracyLimitConjecture
    d hderiv hconj).1
  refine hliminf.congr' ?_
  filter_upwards [hf, Filter.eventually_gt_atTop (0 : ℝ)] with η hη_tend hη_pos
  have hne : Filter.NeBot (degenLimitFilter d η) := degenLimitFilter_neBot d hη_pos.le
  exact hη_tend.liminf_eq

end
