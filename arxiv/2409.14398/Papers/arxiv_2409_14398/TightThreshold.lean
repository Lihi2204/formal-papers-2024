module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Anna Geisler, "Minimum degree
   k and k-connectedness usually arrive together", arXiv:2409.14398,
   https://arxiv.org/abs/2409.14398, DOI: https://doi.org/10.1016/j.disc.2025.114453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14398.Preliminaries
public import Papers.arxiv_2409_14398.TightExpansion
public import Papers.arxiv_2409_14398.TightHostGraph

import PaperLib.Probability.Percolation.ThinningSprinkling
import TauCeti.Probability.Independence.DisjointBlocks
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tightness Threshold Separation and Theorem 2 (Diskin–Geisler)

Completion of Section 4 (`main.tex`, lines 98–101 and 363–379)
for Sahar Diskin and Anna Geisler, *Minimum degree $k$ and $k$-connectedness usually arrive
together* (`arXiv:2409.14398`):

1. **Block cross-edges and disconnection bridge**: `tightBlockCrossEdges`, exact cardinality
   `card_tightBlockCrossEdges` ($d - d_1$), pairwise disjointness across blocks
   `pairwise_disjoint_tightBlockCrossEdges`, and the deterministic disconnection lemma
   `not_connected_of_disjoint_tightBlockCrossEdges`.
2. **Threshold percolation parameter (`main.tex` l.363–378)**: `tightThresholdProb` satisfying
   $(1 - p)^d = (n \log d)^{-1}$ and $(1 - p)^{d - d_1} = (n \log d)^{-9/19}$, the isolated-vertex
   union bound `bondMeasure_real_not_minDegree_one_le`, the independent-block connectivity upper
   bound `bondMeasure_real_connected_tightGraph_le`, and the asymptotic bond-percolation separation
   `tendsto_bondMeasure_tightGraph_separation`.
3. **Theorem 2 (`\label{th: tight}`, `main.tex` l.98–101, 309–379)**: `theorem_tight`, proving
   that for all sequences $(d_m, n_m)$ with $d_m \to \infty$, $d_m^2 \le n_m$, $38 \mid d_m$, and
   $(d_m + 2) \mid n_m$, and any $\varepsilon > 0$, there exists a sequence of $d_m$-regular
   $n_m$-vertex graphs satisfying global $1 / 10$-expansion and local $(1 - \varepsilon) d_m$
   expansion up to order $\varepsilon d_m / 3$ for which $\tau_1 < \tau_{\mathrm{conn}}$ holds whp.
4. **Concrete joint non-vacuity witness**: `exists_nontrivial_tightGraph_witness`.

## Main declarations

- `Papers.arxiv_2409_14398.tightBlockCrossEdges`,
  `Papers.arxiv_2409_14398.tightBlockCrossEdges_def`,
  `Papers.arxiv_2409_14398.mem_tightBlockCrossEdges`,
  `Papers.arxiv_2409_14398.card_tightBlockCrossEdges`,
  `Papers.arxiv_2409_14398.pairwise_disjoint_tightBlockCrossEdges`,
  `Papers.arxiv_2409_14398.not_connected_of_disjoint_tightBlockCrossEdges`.
- `Papers.arxiv_2409_14398.tightThresholdProb`,
  `Papers.arxiv_2409_14398.tightThresholdProb_def`,
  `Papers.arxiv_2409_14398.coe_tightThresholdProb`,
  `Papers.arxiv_2409_14398.one_sub_tightThresholdProb_pow_d`,
  `Papers.arxiv_2409_14398.one_sub_tightThresholdProb_pow_sub`,
  `Papers.arxiv_2409_14398.bondMeasure_real_not_minDegree_one_le`,
  `Papers.arxiv_2409_14398.bondMeasure_real_connected_tightGraph_le`,
  `Papers.arxiv_2409_14398.bondMeasure_real_tightGraph_separation_ge`,
  `Papers.arxiv_2409_14398.tendsto_bondMeasure_tightGraph_separation`.
- `Papers.arxiv_2409_14398.theorem_tight`.
- `Papers.arxiv_2409_14398.exists_nontrivial_tightGraph_witness`.

## Source correspondence

- `main.tex` (`arXiv:2409.14398`):
  - `l.315`, `l.373–378` (block cross-edges, independence across $v \in V(H)$, disconnection):
    `tightBlockCrossEdges`, `card_tightBlockCrossEdges`,
    `pairwise_disjoint_tightBlockCrossEdges`,
    `not_connected_of_disjoint_tightBlockCrossEdges`,
    `bondMeasure_real_connected_tightGraph_le`.
  - `l.363–371` (threshold $(1 - p)^d = (n \log d)^{-1}$ and isolated vertices union bound):
    `tightThresholdProb`, `one_sub_tightThresholdProb_pow_d`,
    `bondMeasure_real_not_minDegree_one_le`, `tendsto_bondMeasure_tightGraph_separation`.
  - `\label{th: tight}` (`l.98–101`, `l.309–379`): `theorem_tight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14398

open SimpleGraph MeasureTheory ProbabilityTheory ProbabilityTheory.RandomGraphProcess Filter
open scoped Finset Topology ENNReal

private theorem iIndepSet_of_measurableSet_blockSigma
    {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {Z : ∀ i, Ω → β i}
    (hZ : iIndepFun Z μ) (hZm : ∀ i, Measurable (Z i))
    {B : κ → Set ι} (hB : Pairwise fun u v ↦ Disjoint (B u) (B v))
    {E : κ → Set Ω} (hE : ∀ v, MeasurableSet[TauCeti.Probability.blockSigma Z (B v)] (E v)) :
    iIndepSet E μ := by
  have hE_meas : ∀ v, MeasurableSet (E v) := fun v ↦
    TauCeti.Probability.blockSigma_le (B v) (fun i _ ↦ hZm i) _ (hE v)
  rw [iIndepSet_iff_meas_biInter hE_meas]
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hdisj : Disjoint (B a) (⋃ v ∈ t, B v) :=
      Set.disjoint_iUnion₂_right.mpr fun v hv ↦ hB (fun h ↦ ha (h ▸ hv))
    have ht_meas :
        MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ v ∈ t, B v)] (⋂ v ∈ t, E v) :=
      MeasurableSet.biInter t.countable_toSet fun v hv ↦
        TauCeti.Probability.blockSigma_mono
          (Set.subset_iUnion₂_of_subset v hv Set.Subset.rfl) _ (hE v)
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZm hdisj
    rw [(Indep_iff _ _ _).mp hind (E a) (⋂ v ∈ t, E v) (hE a) ht_meas, ih]

/-! ### 1. Block Cross-Edges and Disconnection Bridge -/

section BlockCrossEdges

private lemma card_fin_filter_lt (m k : ℕ) (hk : k ≤ m) :
    #(Finset.univ.filter fun j : Fin m ↦ j.1 < k) = k := by
  have h : #(Finset.univ.filter fun j : Fin m ↦ j.1 < k) = #(Finset.univ : Finset (Fin k)) := by
    refine Finset.card_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
    intro ⟨i, hi⟩ _
    exact ⟨⟨i, lt_of_lt_of_le hi hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  simpa using h

/-- The `d - d₁` edges in `tightGraph H d d₁ n hn` connecting `v ∈ V(H)` to the matched vertices
`{j : Fin (d + 1) | j.1 < d - d₁}` of block `F(v)`. -/
def tightBlockCrossEdges {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ n : ℕ) (hn : n = N * (d + 2))
    (v : Fin N) : Finset ((tightGraph H d d₁ n hn).edgeSet) :=
  Finset.univ.map
    ⟨fun j : {j : Fin (d + 1) // j.1 < d - d₁} ↦
      ⟨s(tightVertexEquiv N d n hn (Sum.inl v), tightVertexEquiv N d n hn (Sum.inr (v, j.1))), by
        rw [mem_edgeSet, tightGraph_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          tightRawGraph_adj]; exact ⟨rfl, j.2⟩⟩,
     fun _ _ h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Prod.mk.inj (Sum.inr.inj ((tightVertexEquiv N d n hn).injective h2))).2
      · exact absurd ((tightVertexEquiv N d n hn).injective h1) Sum.inl_ne_inr⟩

/-- Definitional expansion of `tightBlockCrossEdges`. -/
theorem tightBlockCrossEdges_def {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ n : ℕ)
    (hn : n = N * (d + 2)) (v : Fin N) :
    tightBlockCrossEdges H d d₁ n hn v = Finset.univ.map
      (⟨fun j : {j : Fin (d + 1) // j.1 < d - d₁} ↦
        ⟨s(tightVertexEquiv N d n hn (Sum.inl v), tightVertexEquiv N d n hn (Sum.inr (v, j.1))), by
          rw [mem_edgeSet, tightGraph_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
            tightRawGraph_adj]; exact ⟨rfl, j.2⟩⟩,
       fun _ _ h ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext (Prod.mk.inj (Sum.inr.inj ((tightVertexEquiv N d n hn).injective h2))).2
        · exact absurd ((tightVertexEquiv N d n hn).injective h1) Sum.inl_ne_inr⟩ :
        {j : Fin (d + 1) // j.1 < d - d₁} ↪ (tightGraph H d d₁ n hn).edgeSet) := rfl

/-- Membership characterization for `tightBlockCrossEdges`. -/
@[simp, grind =]
theorem mem_tightBlockCrossEdges {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ n : ℕ)
    (hn : n = N * (d + 2)) (v : Fin N) (e : (tightGraph H d d₁ n hn).edgeSet) :
    e ∈ tightBlockCrossEdges H d d₁ n hn v ↔
      ∃ j : Fin (d + 1), j.1 < d - d₁ ∧
        (e : Sym2 (Fin n)) =
          s(tightVertexEquiv N d n hn (Sum.inl v),
            tightVertexEquiv N d n hn (Sum.inr (v, j))) := by
  rw [tightBlockCrossEdges_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨j, hj⟩, _, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, heq⟩; exact ⟨⟨j, hj⟩, Finset.mem_univ _, Subtype.ext heq.symm⟩

/-- Exact cardinality `#(tightBlockCrossEdges H d d₁ n hn v) = d - d₁` whenever `d₁ ≤ d`. -/
theorem card_tightBlockCrossEdges {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ n : ℕ)
    (hn : n = N * (d + 2)) (hle : d₁ ≤ d) (v : Fin N) :
    #(tightBlockCrossEdges H d d₁ n hn v) = d - d₁ := by
  have hk : d - d₁ ≤ d + 1 :=
    Nat.le_trans (Nat.le_add_right (d - d₁) d₁)
      (Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel hle)) (Nat.le_succ d))
  rw [tightBlockCrossEdges_def, Finset.card_map, Finset.card_univ, Fintype.card_subtype,
    card_fin_filter_lt (d + 1) (d - d₁) hk]

/-- The block cross-edge finsets `tightBlockCrossEdges H d d₁ n hn v` are pairwise disjoint across
distinct `v : Fin N`. -/
theorem pairwise_disjoint_tightBlockCrossEdges {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ n : ℕ)
    (hn : n = N * (d + 2)) :
    Pairwise (fun u v ↦
      Disjoint (tightBlockCrossEdges H d d₁ n hn u) (tightBlockCrossEdges H d d₁ n hn v)) := by
  intro u v huv
  rw [Finset.disjoint_left]
  intro e heu hev
  obtain ⟨j₁, _, he₁⟩ := (mem_tightBlockCrossEdges H d d₁ n hn u e).mp heu
  obtain ⟨j₂, _, he₂⟩ := (mem_tightBlockCrossEdges H d d₁ n hn v e).mp hev
  rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact huv (Sum.inl.inj ((tightVertexEquiv N d n hn).injective h1))
  · exact absurd ((tightVertexEquiv N d n hn).injective h1) Sum.inl_ne_inr

/-- For any spanning subgraph `G' ≤ tightGraph H d d₁ n hn`, if all cross-edges
`tightBlockCrossEdges H d d₁ n hn v` for some `v : Fin N` are absent from `G'`, then `G'` is
disconnected. -/
theorem not_connected_of_disjoint_tightBlockCrossEdges {N : ℕ} {H : SimpleGraph (Fin N)}
    {d d₁ n : ℕ} {hn : n = N * (d + 2)} {G' : SimpleGraph (Fin n)}
    (hG' : G' ≤ tightGraph H d d₁ n hn)
    (hmiss : ∃ v : Fin N,
      ∀ e ∈ tightBlockCrossEdges H d d₁ n hn v, (e : Sym2 (Fin n)) ∉ G'.edgeSet) :
    ¬ G'.Connected := by
  obtain ⟨v, hv⟩ := hmiss
  intro hconn
  let equiv := tightVertexEquiv N d n hn
  let Fv : Set (Fin n) := Set.range fun j : Fin (d + 1) ↦ equiv (Sum.inr (v, j))
  have hFv_ne : Fv.Nonempty := ⟨equiv (Sum.inr (v, 0)), 0, rfl⟩
  have hFvc_ne : Fvᶜ.Nonempty := ⟨equiv (Sum.inl v), fun ⟨j, hj⟩ ↦
    absurd (equiv.injective hj) Sum.inr_ne_inl⟩
  obtain ⟨e, he⟩ := edgeBoundarySet_nonempty_of_connected hconn hFv_ne hFvc_ne
  refine Sym2.ind (fun x y hxy ↦ ?_) e he
  rw [mem_edgeBoundarySet_mk] at hxy
  rcases hxy with ⟨hadj', hcr⟩
  have hmem_cross : ∀ {a b : Fin n}, G'.Adj a b → a ∈ Fv → b ∉ Fv → False := by
    intro a b hab' ha hb
    have hab : (tightGraph H d d₁ n hn).Adj a b := hG' hab'
    rcases ha with ⟨j, rfl⟩
    rw [tightGraph_adj] at hab
    have hsym : equiv.symm (equiv (Sum.inr (v, j))) = Sum.inr (v, j) := equiv.symm_apply_apply _
    rw [hsym] at hab
    rcases hsym_b : equiv.symm b with w | ⟨w, j'⟩
    · rw [hsym_b, tightRawGraph_adj] at hab
      obtain ⟨rfl, hj_lt⟩ := hab
      have hb_eq : b = equiv (Sum.inl w) := by rw [← hsym_b, equiv.apply_symm_apply]
      let e0 : (tightGraph H d d₁ n hn).edgeSet :=
        ⟨s(equiv (Sum.inl w), equiv (Sum.inr (w, j))), by
          rw [mem_edgeSet, tightGraph_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
            tightRawGraph_adj]
          exact ⟨rfl, hj_lt⟩⟩
      have he0_mem : e0 ∈ tightBlockCrossEdges H d d₁ n hn w :=
        (mem_tightBlockCrossEdges H d d₁ n hn w e0).mpr ⟨j, hj_lt, rfl⟩
      have he0_in : (e0 : Sym2 (Fin n)) ∈ G'.edgeSet := by
        change s(equiv (Sum.inl w), equiv (Sum.inr (w, j))) ∈ G'.edgeSet
        rw [← hb_eq, Sym2.eq_swap]
        exact G'.mem_edgeSet.mpr hab'
      exact hv e0 he0_mem he0_in
    · rw [hsym_b, tightRawGraph_adj] at hab
      obtain ⟨rfl, _⟩ := hab
      exact hb ⟨j', by change equiv (Sum.inr (v, j')) = b; rw [← hsym_b, equiv.apply_symm_apply]⟩
  rcases hcr with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact hmem_cross hadj' hx hy
  · exact hmem_cross hadj'.symm hy hx

end BlockCrossEdges

/-! ### 2. Percolation Threshold Bounds (`main.tex` l.363–379) -/

section ThresholdBounds

/-- Percolation retention probability $p \in [0, 1]$ satisfying $(1 - p)^d = (n \log d)^{-1}$
for $d \ge 3$ and $n \ge 1$. -/
noncomputable def tightThresholdProb (d n : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 - (1 / ((n : ℝ) * Real.log (d : ℝ))) ^ ((1 : ℝ) / (d : ℝ)))

/-- Definitional expansion of `tightThresholdProb`. -/
theorem tightThresholdProb_def (d n : ℕ) :
    tightThresholdProb d n =
      Set.projIcc 0 1 zero_le_one
        (1 - (1 / ((n : ℝ) * Real.log (d : ℝ))) ^ ((1 : ℝ) / (d : ℝ))) := rfl

private lemma one_le_log_of_three_le {d : ℕ} (hd : 3 ≤ d) : (1 : ℝ) ≤ Real.log (d : ℝ) := by
  have h3d : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h3 : Real.exp 1 ≤ (d : ℝ) := by linarith [Real.exp_one_lt_d9]
  rw [Real.le_log_iff_exp_le (by positivity)]
  exact h3

/-- Real value of `tightThresholdProb d n` when `3 ≤ d` and `1 ≤ n`. -/
theorem coe_tightThresholdProb {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) :
    (tightThresholdProb d n : ℝ) =
      1 - (1 / ((n : ℝ) * Real.log (d : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hlog : (1 : ℝ) ≤ Real.log (d : ℝ) := one_le_log_of_three_le hd
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod : (1 : ℝ) ≤ (n : ℝ) * Real.log (d : ℝ) := by nlinarith
  have hbase_pos : 0 < 1 / ((n : ℝ) * Real.log (d : ℝ)) := by positivity
  have hbase_le : 1 / ((n : ℝ) * Real.log (d : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hprod
  have hpow_le : (1 / ((n : ℝ) * Real.log (d : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one hbase_pos.le hbase_le (by positivity)
  have hpow_nn : 0 ≤ (1 / ((n : ℝ) * Real.log (d : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) := by positivity
  have hmem : 1 - (1 / ((n : ℝ) * Real.log (d : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  rw [tightThresholdProb_def, Set.coe_projIcc]
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

/-- Exact identity $(1 - p)^d = (n \log d)^{-1}$ for `p = tightThresholdProb d n`. -/
theorem one_sub_tightThresholdProb_pow_d {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) :
    (1 - (tightThresholdProb d n : ℝ)) ^ d = 1 / ((n : ℝ) * Real.log (d : ℝ)) := by
  have hlog : (1 : ℝ) ≤ Real.log (d : ℝ) := one_le_log_of_three_le hd
  have hbase_nn : 0 ≤ 1 / ((n : ℝ) * Real.log (d : ℝ)) := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  rw [coe_tightThresholdProb hd hn, sub_sub_cancel, ← Real.rpow_natCast,
    ← Real.rpow_mul hbase_nn, one_div_mul_cancel hd_ne, Real.rpow_one]

/-- Exact identity $(1 - p)^{d - d_1} = (n \log d)^{-9/19}$ when `38 ∣ d`, `38 ≤ d`,
`d₁ = 10 * d / 19`, and `1 ≤ n`. -/
theorem one_sub_tightThresholdProb_pow_sub {d d₁ n : ℕ} (hd38 : 38 ∣ d) (hle38 : 38 ≤ d)
    (hd₁ : d₁ = 10 * d / 19) (hn : 1 ≤ n) :
    (1 - (tightThresholdProb d n : ℝ)) ^ (d - d₁) =
      (1 / ((n : ℝ) * Real.log (d : ℝ))) ^ ((9 : ℝ) / 19) := by
  have hd3 : 3 ≤ d := by omega
  have hlog : (1 : ℝ) ≤ Real.log (d : ℝ) := one_le_log_of_three_le hd3
  have hbase_nn : 0 ≤ 1 / ((n : ℝ) * Real.log (d : ℝ)) := by positivity
  have h19 : 19 * (d - d₁) = 9 * d := by obtain ⟨k, rfl⟩ := hd38; omega
  have hexp : ((1 : ℝ) / (d : ℝ)) * ((d - d₁ : ℕ) : ℝ) = (9 : ℝ) / 19 := by
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have h19r : (19 : ℝ) * ((d - d₁ : ℕ) : ℝ) = 9 * (d : ℝ) := by exact_mod_cast h19
    field_simp
    linarith
  rw [coe_tightThresholdProb hd3 hn, sub_sub_cancel, ← Real.rpow_natCast,
    ← Real.rpow_mul hbase_nn, hexp]

/-- Union bound on having an isolated vertex (minimum degree $< 1$) under bond percolation on a
`d`-regular finite graph: $\mathbb{P}_{G, p}(\delta(G_p) < 1) \le |V| (1 - p)^d$. -/
theorem bondMeasure_real_not_minDegree_one_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hV : Nonempty V) (p : unitInterval) :
    (G.bondMeasure p).real
        {ω | ¬ ∀ [DecidableRel (G.bondOpenGraph ω).Adj], 1 ≤ (G.bondOpenGraph ω).minDegree} ≤
      (Fintype.card V : ℝ) * (1 - (p : ℝ)) ^ d := by
  classical
  let inc : V → Finset G.edgeSet := fun v ↦
    Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)
  let iso : V → Set (G.edgeSet → Bool) := fun v ↦ {ω | ∀ e ∈ inc v, ω e = false}
  have hcard_inc : ∀ v : V, #(inc v) = d := fun v ↦ by
    have hbij : #(inc v) = #(G.incidenceFinset v) := by
      refine Finset.card_bij (fun e _ ↦ (e : Sym2 V)) ?_ ?_ ?_
      · intro e he
        exact G.mem_incidenceFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        rcases G.mem_incidenceFinset.mp he with ⟨heG, hve⟩
        exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩, rfl⟩
    rw [hbij, G.card_incidenceFinset_eq_degree v, hreg.degree_eq v]
  have hsub : {ω : G.edgeSet → Bool |
      ¬ ∀ [DecidableRel (G.bondOpenGraph ω).Adj], 1 ≤ (G.bondOpenGraph ω).minDegree} ⊆
      ⋃ v ∈ (Finset.univ : Finset V), iso v := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_iUnion₂] at hnot
    simp only [iso, Set.mem_ofPred_eq, not_exists] at hnot
    apply hω
    intro hdec
    have hdeg_pos : ∀ v : V, 1 ≤ (G.bondOpenGraph ω).degree v := fun v ↦ by
      have hv_not := hnot v (Finset.mem_univ v)
      push Not at hv_not
      obtain ⟨e, he_inc, he_ne⟩ := hv_not
      have he_true : ω e = true := Bool.eq_true_of_not_eq_false he_ne
      have hv_mem : v ∈ (e : Sym2 V) := (Finset.mem_filter.mp he_inc).2
      obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hv_mem
      have hadjG : G.Adj v u := G.mem_edgeSet.mp (hu ▸ e.2)
      have hadj : (G.bondOpenGraph ω).Adj v u := by
        rw [bondOpenGraph_adj]
        refine ⟨hadjG, ?_⟩
        have heq : (⟨s(v, u), G.mem_edgeSet.mpr hadjG⟩ : G.edgeSet) = e := Subtype.ext hu.symm
        rw [heq]; exact he_true
      exact Finset.card_pos.mpr ⟨u, ((G.bondOpenGraph ω).mem_neighborFinset v u).mpr hadj⟩
    obtain ⟨v, hv_min⟩ := (G.bondOpenGraph ω).exists_minimal_degree_vertex
    rw [hv_min]
    exact hdeg_pos v
  calc (G.bondMeasure p).real
        {ω | ¬ ∀ [DecidableRel (G.bondOpenGraph ω).Adj], 1 ≤ (G.bondOpenGraph ω).minDegree}
      ≤ (G.bondMeasure p).real (⋃ v ∈ (Finset.univ : Finset V), iso v) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ v ∈ (Finset.univ : Finset V), (G.bondMeasure p).real (iso v) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ v ∈ (Finset.univ : Finset V), (1 - (p : ℝ)) ^ d := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [bondMeasure_def, bernoulliHomMeasure_real_forall_false, hcard_inc v]
    _ = (Fintype.card V : ℝ) * (1 - (p : ℝ)) ^ d := by simp

/-- Independent-block upper bound on connectedness of `tightGraph H d d₁ n hn` under bond
percolation: $\mathbb{P}_{G, p}(G_p \text{ connected}) \le (1 - (1 - p)^{d - d_1})^N
\le \exp(-N (1 - p)^{d - d_1})$. -/
theorem bondMeasure_real_connected_tightGraph_le {N : ℕ} {H : SimpleGraph (Fin N)}
    {d d₁ n : ℕ} {hn : n = N * (d + 2)} (hle : d₁ ≤ d) (p : unitInterval) :
    ((tightGraph H d d₁ n hn).bondMeasure p).real
        {ω | ((tightGraph H d d₁ n hn).bondOpenGraph ω).Connected} ≤
      Real.exp (-(N : ℝ) * (1 - (p : ℝ)) ^ (d - d₁)) := by
  classical
  let G := tightGraph H d d₁ n hn
  let E_open : Fin N → Set (G.edgeSet → Bool) := fun v ↦
    {ω | ∃ e ∈ tightBlockCrossEdges H d d₁ n hn v, ω e = true}
  have hsub : {ω : G.edgeSet → Bool | (G.bondOpenGraph ω).Connected} ⊆
      ⋂ v ∈ (Finset.univ : Finset (Fin N)), E_open v := by
    intro ω hconn
    rw [Set.mem_iInter₂]
    intro v _
    by_contra hnone
    simp only [E_open, Set.mem_ofPred_eq, not_exists, not_and] at hnone
    refine not_connected_of_disjoint_tightBlockCrossEdges (G.bondOpenGraph_le ω) ⟨v, ?_⟩ hconn
    intro e he hmem
    rw [bondOpenGraph_edgeSet] at hmem
    obtain ⟨_, hω⟩ := hmem
    exact hnone e he hω
  let Z : G.edgeSet → (G.edgeSet → Bool) → Bool := fun e ω ↦ ω e
  let B : Fin N → Set G.edgeSet := fun v ↦ (tightBlockCrossEdges H d d₁ n hn v : Set G.edgeSet)
  have hZ : iIndepFun Z (G.bondMeasure p) := by
    rw [bondMeasure_def, bernoulliHomMeasure_def]
    exact iIndepFun_eval_bernoulliProdMeasure _
  have hB : Pairwise fun u v ↦ Disjoint (B u) (B v) := fun u v huv ↦
    Finset.disjoint_coe.mpr (pairwise_disjoint_tightBlockCrossEdges H d d₁ n hn huv)
  have hE_block : ∀ v : Fin N,
      MeasurableSet[TauCeti.Probability.blockSigma Z (B v)] (E_open v) := fun v ↦ by
    have heq : E_open v =
        ⋃ e ∈ B v, {ω : G.edgeSet → Bool | ω e = true} := by
      ext ω
      simp only [E_open, B, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, exists_prop]
      exact Iff.rfl
    rw [heq]
    refine MeasurableSet.biUnion (B v).to_countable fun e he ↦ ?_
    have hme : Measurable[TauCeti.Probability.blockSigma Z (B v)] (Z e) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) he
    exact hme (measurableSet_singleton true)
  have hInd : iIndepSet E_open (G.bondMeasure p) :=
    iIndepSet_of_measurableSet_blockSigma hZ (fun e ↦ measurable_pi_apply e) hB hE_block
  have hE_meas : ∀ v : Fin N, MeasurableSet (E_open v) := fun v ↦
    TauCeti.Probability.blockSigma_le (B v) (fun e _ ↦ measurable_pi_apply e) _ (hE_block v)
  have hE_prob : ∀ v : Fin N, (G.bondMeasure p).real (E_open v) = 1 - (1 - (p : ℝ)) ^ (d - d₁) := by
    intro v
    have hcompl : (E_open v)ᶜ =
        {ω : G.edgeSet → Bool | ∀ e ∈ tightBlockCrossEdges H d d₁ n hn v, ω e = false} := by
      ext ω
      simp only [Set.mem_compl_iff, E_open, Set.mem_ofPred_eq, not_exists, not_and,
        Bool.not_eq_true]
    have h1 := measureReal_compl (μ := G.bondMeasure p) (hE_meas v)
    have huniv : (G.bondMeasure p).real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    have h2 : (G.bondMeasure p).real (E_open v)ᶜ = (1 - (p : ℝ)) ^ (d - d₁) := by
      rw [hcompl, bondMeasure_def, bernoulliHomMeasure_real_forall_false,
        card_tightBlockCrossEdges H d d₁ n hn hle v]
    linarith
  have hbiInter :
      (G.bondMeasure p).real (⋂ v ∈ (Finset.univ : Finset (Fin N)), E_open v) =
        ∏ v ∈ (Finset.univ : Finset (Fin N)), (G.bondMeasure p).real (E_open v) := by
    rw [measureReal_def, (iIndepSet_iff_meas_biInter hE_meas).mp hInd Finset.univ,
      ENNReal.toReal_prod]
    rfl
  have hbase_nn : 0 ≤ 1 - (1 - (p : ℝ)) ^ (d - d₁) := by
    have h1 : (1 - (p : ℝ)) ^ (d - d₁) ≤ 1 :=
      pow_le_one₀ (by linarith [p.2.2]) (by linarith [p.2.1])
    linarith
  calc (G.bondMeasure p).real {ω | (G.bondOpenGraph ω).Connected}
      ≤ (G.bondMeasure p).real (⋂ v ∈ (Finset.univ : Finset (Fin N)), E_open v) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = ∏ v ∈ (Finset.univ : Finset (Fin N)), (1 - (1 - (p : ℝ)) ^ (d - d₁)) := by
        rw [hbiInter]; exact Finset.prod_congr rfl fun v _ ↦ hE_prob v
    _ = (1 - (1 - (p : ℝ)) ^ (d - d₁)) ^ N := by simp
    _ ≤ (Real.exp (-((1 - (p : ℝ)) ^ (d - d₁)))) ^ N := by
        refine pow_le_pow_left₀ hbase_nn ?_ N
        linarith [Real.add_one_le_exp (-((1 - (p : ℝ)) ^ (d - d₁)))]
    _ = Real.exp (-(N : ℝ) * (1 - (p : ℝ)) ^ (d - d₁)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

private lemma isRegularOfDegree_of_eq {V : Type*} {G₁ G₂ : SimpleGraph V}
    {inst₁ : G₁.LocallyFinite} {inst₂ : G₂.LocallyFinite} {k : ℕ}
    (h : G₁ = G₂) (hreg : @IsRegularOfDegree V G₁ inst₁ k) :
    @IsRegularOfDegree V G₂ inst₂ k := by
  subst h
  have heq : inst₁ = inst₂ := funext fun v ↦ Subsingleton.elim (inst₁ v) (inst₂ v)
  subst heq
  exact hreg

private lemma log_le_mul_rpow_inv {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    Real.log x ≤ (k : ℝ) * x ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hx_pos : 0 < x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / (k : ℝ)))
  rw [Real.log_rpow hx_pos] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hk_pos.le
  rw [← mul_assoc, mul_one_div_cancel hk_pos.ne', one_mul] at hmul
  linarith

/-- Non-asymptotic bond-percolation threshold separation on `tightGraph`: whenever
`n = N * (d + 2)`, `38 ∣ d`, `38 ≤ d`, `d ^ 2 ≤ n`, and `H` is `(10 * d / 19)`-regular, at
retention probability `p = tightThresholdProb d n` the event that `G_p` has minimum degree at
least one and is disconnected has probability at least
`1 - (1 / log d + exp(-(n ^ (1 / 76) / 152)))`. -/
theorem bondMeasure_real_tightGraph_separation_ge {N d n : ℕ} {H : SimpleGraph (Fin N)}
    [H.LocallyFinite] (hn : n = N * (d + 2)) (hd38 : 38 ∣ d) (hle38 : 38 ≤ d) (hd_sq : d ^ 2 ≤ n)
    (hregH : H.IsRegularOfDegree (10 * d / 19)) :
    1 - (1 / Real.log (d : ℝ) + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 76) / 152))) ≤
      ((tightGraph H d (10 * d / 19) n hn).bondMeasure (tightThresholdProb d n)).real
        {ω | (∀ [DecidableRel ((tightGraph H d (10 * d / 19) n hn).bondOpenGraph ω).Adj],
              1 ≤ ((tightGraph H d (10 * d / 19) n hn).bondOpenGraph ω).minDegree) ∧
          ¬ ((tightGraph H d (10 * d / 19) n hn).bondOpenGraph ω).Connected} := by
  have hd_even : Even d := by obtain ⟨k, hk⟩ := hd38; exact ⟨19 * k, by omega⟩
  have hd1_even : Even (10 * d / 19) := by obtain ⟨k, hk⟩ := hd38; exact ⟨10 * k, by omega⟩
  have hd1_le : 10 * d / 19 ≤ d := by omega
  classical
  let G := tightGraph H d (10 * d / 19) n hn
  let p := tightThresholdProb d n
  let A : Set (G.edgeSet → Bool) :=
    {ω | ∀ [DecidableRel (G.bondOpenGraph ω).Adj], 1 ≤ (G.bondOpenGraph ω).minDegree}
  let B : Set (G.edgeSet → Bool) := {ω | (G.bondOpenGraph ω).Connected}
  have hAB_compl : (A ∩ Bᶜ)ᶜ = Aᶜ ∪ B := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]; tauto
  have hcomp_eq : (G.bondMeasure p).real (A ∩ Bᶜ) = 1 - (G.bondMeasure p).real (Aᶜ ∪ B) := by
    have h1 := measureReal_compl (μ := G.bondMeasure p)
      (by rw [measurableSpace_pi_bool_eq_top]; trivial : MeasurableSet (A ∩ Bᶜ))
    have huniv : (G.bondMeasure p).real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [huniv, hAB_compl] at h1; linarith
  have hunion : (G.bondMeasure p).real (Aᶜ ∪ B) ≤
      (G.bondMeasure p).real Aᶜ + (G.bondMeasure p).real B := measureReal_union_le _ _
  have hregG : G.IsRegularOfDegree d :=
    isRegularOfDegree_tightGraph hn (isRegularOfDegree_of_eq rfl hregH) hd_even hd1_even hd1_le
  have hn_ge2 : 2 ≤ n := by nlinarith
  have hAc : (G.bondMeasure p).real Aᶜ ≤ 1 / Real.log (d : ℝ) := by
    have h1 := bondMeasure_real_not_minDegree_one_le G hregG (Fin.pos_iff_nonempty.mp (by omega)) p
    rw [Fintype.card_fin, one_sub_tightThresholdProb_pow_d (by omega) (by omega)] at h1
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    calc (G.bondMeasure p).real Aᶜ ≤ (n : ℝ) * (1 / ((n : ℝ) * Real.log (d : ℝ))) := h1
      _ = 1 / Real.log (d : ℝ) := by field_simp
  have hB : (G.bondMeasure p).real B ≤ Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 76) / 152)) := by
    have h1 := bondMeasure_real_connected_tightGraph_le (H := H) (hn := hn) hd1_le p
    rw [one_sub_tightThresholdProb_pow_sub hd38 hle38 rfl (by omega)] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (d : ℝ) :=
      lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le (by omega))
    have hd_le_sqrt : (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq_r : (d : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hd_sq
      calc (d : ℝ) = ((d : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hsq_r (by norm_num)
    have hN_ge : (n : ℝ) ^ ((1 : ℝ) / 2) / 2 ≤ (N : ℝ) := by
      have hnr : (n : ℝ) = (N : ℝ) * ((d : ℝ) + 2) := by exact_mod_cast hn
      have hd2 : (d : ℝ) + 2 ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
        linarith
      have hhalf : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : d ≤ d ^ 2).trans hd_sq
    have hlog_le : Real.log (d : ℝ) ≤ 76 * (n : ℝ) ^ ((1 : ℝ) / 76) :=
      (Real.log_le_log hd_pos hd_le_n).trans (log_le_mul_rpow_inv hn1 (by decide))
    have hlog_pow : (Real.log (d : ℝ)) ^ ((9 : ℝ) / 19) ≤
        76 * (n : ℝ) ^ ((9 : ℝ) / (19 * 76)) := by
      have h1' := Real.rpow_le_rpow hlog_pos.le hlog_le (by norm_num : (0 : ℝ) ≤ 9 / 19)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos.le] at h1'
      have h76 : (76 : ℝ) ^ ((9 : ℝ) / 19) ≤ 76 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (9 : ℝ) / 19 ≤ 1)).trans_eq
          (Real.rpow_one 76)
      exact h1'.trans (by
        rw [show (1 : ℝ) / 76 * (9 / 19) = 9 / (19 * 76) by ring]
        exact mul_le_mul_of_nonneg_right h76 (by positivity))
    have hdenom_pos : 0 < ((n : ℝ) * Real.log (d : ℝ)) ^ ((9 : ℝ) / 19) := by positivity
    have hdenom_le : ((n : ℝ) * Real.log (d : ℝ)) ^ ((9 : ℝ) / 19) ≤
        76 * (n : ℝ) ^ ((9 : ℝ) / 19 + 9 / (19 * 76)) := by
      rw [Real.mul_rpow hn_pos.le hlog_pos.le, Real.rpow_add hn_pos]
      calc (n : ℝ) ^ ((9 : ℝ) / 19) * Real.log (d : ℝ) ^ ((9 : ℝ) / 19)
          ≤ (n : ℝ) ^ ((9 : ℝ) / 19) * (76 * (n : ℝ) ^ ((9 : ℝ) / (19 * 76))) :=
            mul_le_mul_of_nonneg_left hlog_pow (by positivity)
        _ = 76 * ((n : ℝ) ^ ((9 : ℝ) / 19) * (n : ℝ) ^ ((9 : ℝ) / (19 * 76))) := by ring
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
    have hexp_ge : (n : ℝ) ^ ((1 : ℝ) / 76) / 152 ≤
        (N : ℝ) * (1 / ((n : ℝ) * Real.log (d : ℝ)) ^ ((9 : ℝ) / 19)) := by
      rw [mul_one_div, le_div_iff₀ hdenom_pos]
      calc (n : ℝ) ^ ((1 : ℝ) / 76) / 152 * ((n : ℝ) * Real.log (d : ℝ)) ^ ((9 : ℝ) / 19)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 76) / 152 *
              (76 * (n : ℝ) ^ ((9 : ℝ) / 19 + 9 / (19 * 76))) :=
            mul_le_mul_of_nonneg_left hdenom_le (by positivity)
        _ = (n : ℝ) ^ ((1 : ℝ) / 76 + ((9 : ℝ) / 19 + 9 / (19 * 76))) / 2 := by
            rw [Real.rpow_add hn_pos ((1 : ℝ) / 76) ((9 : ℝ) / 19 + 9 / (19 * 76))]; ring
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / 2 :=
            div_le_div_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
        _ ≤ (N : ℝ) := hN_ge
    linarith
  change 1 - (1 / Real.log (d : ℝ) + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 76) / 152))) ≤
    (G.bondMeasure p).real (A ∩ Bᶜ)
  linarith [hcomp_eq, hunion, hAc, hB]

private lemma tendsto_tight_lower_bound {d n : ℕ → ℕ} (hd_tendsto : Tendsto d atTop atTop)
    (hd_sq : ∀ᶠ m in atTop, d m ^ 2 ≤ n m) :
    Tendsto (fun m ↦
      1 - (1 / Real.log (d m : ℝ) + Real.exp (-((n m : ℝ) ^ ((1 : ℝ) / 76) / 152))))
      atTop (𝓝 1) := by
  have hn_tendsto : Tendsto n atTop atTop :=
    tendsto_atTop_mono' atTop hd_sq ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hd_tendsto)
  have hlog_inv : Tendsto (fun m ↦ (1 : ℝ) / Real.log (d m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hd_tendsto))
  have hexp_tendsto : Tendsto (fun m ↦ Real.exp (-((n m : ℝ) ^ ((1 : ℝ) / 76) / 152)))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun m ↦ (n m : ℝ) ^ ((1 : ℝ) / 76)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 76)).comp
        (tendsto_natCast_atTop_atTop.comp hn_tendsto)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 152) hpow))
  simpa using tendsto_const_nhds.sub (hlog_inv.add hexp_tendsto)

/-- Asymptotic bond-percolation threshold separation on `tightGraph`: under `d m → ∞`,
`d m ^ 2 ≤ n m`, `38 ∣ d m`, `n m = N m * (d m + 2)`, and `d₁ m = 10 * d m / 19`, at retention
probability `p m = tightThresholdProb (d m) (n m)`, the event that `G_{m, p_m}` has minimum
degree at least one and is disconnected holds with probability tending to `1`. -/
theorem tendsto_bondMeasure_tightGraph_separation {d n N : ℕ → ℕ}
    (H : ∀ m, SimpleGraph (Fin (N m))) (hn : ∀ m, n m = N m * (d m + 2))
    (hd_tendsto : Tendsto d atTop atTop) (hd_sq : ∀ᶠ m in atTop, d m ^ 2 ≤ n m)
    (hd38 : ∀ᶠ m in atTop, 38 ∣ d m)
    (hregH : ∀ᶠ m in atTop,
      ∀ [(H m).LocallyFinite], (H m).IsRegularOfDegree (10 * d m / 19)) :
    Tendsto (fun m ↦
      let G := tightGraph (H m) (d m) (10 * d m / 19) (n m) (hn m)
      (G.bondMeasure (tightThresholdProb (d m) (n m))).real
        {ω | (∀ [DecidableRel (G.bondOpenGraph ω).Adj], 1 ≤ (G.bondOpenGraph ω).minDegree) ∧
          ¬ (G.bondOpenGraph ω).Connected}) atTop (𝓝 1) := by
  classical
  have hd_ge38 : ∀ᶠ m in atTop, 38 ≤ d m := hd_tendsto.eventually_ge_atTop 38
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_tight_lower_bound hd_tendsto hd_sq)
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hd_sq, hd38, hregH, hd_ge38] with m hsq h38 hreg_m h38le
  exact bondMeasure_real_tightGraph_separation_ge (hn m) h38 h38le hsq hreg_m

end ThresholdBounds

/-! ### 3. Theorem 2 (`\label{th: tight}`, `main.tex` l.98–101 & l.309–379) -/

section TheoremTight

private lemma edgeOrderMeasure_real_hittingTime_lt_congr {V : Type*} {G₁ G₂ : SimpleGraph V}
    {inst₁ : Fintype G₁.edgeSet} [inst₂ : Fintype G₂.edgeSet] (h : G₁ = G₂)
    (P Q : Set (SimpleGraph V)) :
    @Measure.real _ _ (@edgeOrderMeasure V G₁ inst₁)
        {π | @hittingTime V G₁ inst₁ P π < @hittingTime V G₁ inst₁ Q π} =
      (edgeOrderMeasure G₂).real {π | hittingTime G₂ P π < hittingTime G₂ Q π} := by
  subst h
  cases Subsingleton.elim inst₁ inst₂
  rfl

/-- For all sequences $(d_m, n_m)$ with $d_m \to \infty$, eventually $d_m^2 \le n_m$, and the
divisibility conditions $38 \mid d_m$ and $(d_m + 2) \mid n_m$, and every $\varepsilon > 0$,
there exists a sequence of graphs $G_m$ on `Fin (n m)` that are eventually $d_m$-regular, satisfy
global $1 / 10$-edge-expansion for $|U| \le n_m / 2$ and local $(1 - \varepsilon) d_m$
edge-expansion for $|U| \le \varepsilon d_m / 3$, and for which the hitting time $\tau_1$ of
minimum degree at least one is strictly less than the hitting time $\tau_{\mathrm{conn}}$ of
connectivity with high probability in the random graph process on $G_m$. -/
theorem theorem_tight {d n : ℕ → ℕ} (hd_tendsto : Tendsto d atTop atTop)
    (hd_sq : ∀ᶠ m in atTop, d m ^ 2 ≤ n m) (hd38 : ∀ᶠ m in atTop, 38 ∣ d m)
    (hd2_dvd : ∀ᶠ m in atTop, d m + 2 ∣ n m) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ∀ m, SimpleGraph (Fin (n m)),
      ∀ [∀ m, DecidableRel (G m).Adj],
        (∀ᶠ m in atTop, (G m).IsRegularOfDegree (d m)) ∧
        (∀ᶠ m in atTop, ∀ U : Finset (Fin (n m)), 2 * #U ≤ n m →
          (#U : ℝ) / 10 ≤ (((G m).edgeBoundarySet (U : Set (Fin (n m)))).ncard : ℝ)) ∧
        (∀ᶠ m in atTop, ∀ U : Finset (Fin (n m)), (#U : ℝ) ≤ ε * (d m : ℝ) / 3 →
          (1 - ε) * (d m : ℝ) * (#U : ℝ) ≤
            (((G m).edgeBoundarySet (U : Set (Fin (n m)))).ncard : ℝ)) ∧
        Tendsto (fun m ↦
          (edgeOrderMeasure (G m)).real
            {π | hittingTime (G m)
                {H : SimpleGraph (Fin (n m)) | ∀ [DecidableRel H.Adj], 1 ≤ H.minDegree} π <
              hittingTime (G m) {H : SimpleGraph (Fin (n m)) | H.Connected} π})
          atTop (𝓝 1) := by
  classical
  let N : ℕ → ℕ := fun m ↦ n m / (d m + 2)
  let d₁ : ℕ → ℕ := fun m ↦ 10 * d m / 19
  let good : ℕ → Prop := fun m ↦
    n m = N m * (d m + 2) ∧ 38 ∣ d m ∧ 38 ≤ d m ∧ 4000000 ≤ d₁ m ∧ Even (d₁ m) ∧ d₁ m ≤ N m - 2
  have hgood_ev : ∀ᶠ m in atTop, good m := by
    have hd_big : ∀ᶠ m in atTop, 7600000 ≤ d m := hd_tendsto.eventually_ge_atTop 7600000
    filter_upwards [hd_sq, hd38, hd2_dvd, hd_big] with m hsq h38 hdvd hbig
    have hmul : n m = N m * (d m + 2) := (Nat.div_mul_cancel hdvd).symm
    obtain ⟨k, hk⟩ := h38
    have hd1_eq : d₁ m = 20 * k := by dsimp only [d₁]; omega
    have hN_ge : d m - 2 ≤ N m := by
      have hd2 : 2 ≤ d m := by omega
      have h1 : (d m - 2) * (d m + 2) ≤ n m := (by zify [hd2]; nlinarith : _ ≤ d m ^ 2).trans hsq
      rw [hmul] at h1; exact Nat.le_of_mul_le_mul_right h1 (by omega)
    exact ⟨hmul, ⟨k, hk⟩, by omega, by omega, ⟨10 * k, by omega⟩, by omega⟩
  have hhex : ∀ m, ∃ H : SimpleGraph (Fin (N m)),
      good m →
        (∀ [H.LocallyFinite], H.IsRegularOfDegree (d₁ m)) ∧
        (∀ U : Finset (Fin (N m)), #U ≤ N m / 2 →
          (d₁ m : ℝ) / 3 * (#U : ℝ) ≤ ((H.edgeBoundarySet (U : Set (Fin (N m)))).ncard : ℝ)) := by
    intro m
    by_cases hg : good m
    · obtain ⟨_, _, _, h4m, hev, hle⟩ := hg
      obtain ⟨H, _, hreg, hexp⟩ := exists_regular_edgeExpander_any_density h4m hev hle
      exact ⟨H, fun _ ↦ ⟨fun [_] ↦ isRegularOfDegree_of_eq rfl hreg, hexp⟩⟩
    · exact ⟨⊥, fun h ↦ absurd h hg⟩
  choose H hH using hhex
  let G : ∀ m, SimpleGraph (Fin (n m)) := fun m ↦
    if h : n m = N m * (d m + 2) then tightGraph (H m) (d m) (d₁ m) (n m) h else ⊥
  refine ⟨G, ?_⟩
  intro hdecG
  have hG_eq : ∀ m (h : n m = N m * (d m + 2)),
      G m = tightGraph (H m) (d m) (d₁ m) (n m) h := fun m h ↦ by simp [G, h]
  have hregG : ∀ᶠ m in atTop, (G m).IsRegularOfDegree (d m) := by
    filter_upwards [hgood_ev] with m hm
    have hevd : Even (d m) := by obtain ⟨k, hk⟩ := hm.2.1; exact ⟨19 * k, by omega⟩
    have hreg := isRegularOfDegree_tightGraph hm.1 ((hH m hm).1) hevd hm.2.2.2.2.1
      (by dsimp only [d₁]; omega)
    exact isRegularOfDegree_of_eq (hG_eq m hm.1).symm hreg
  have hglob : ∀ᶠ m in atTop, ∀ U : Finset (Fin (n m)), 2 * #U ≤ n m →
      (#U : ℝ) / 10 ≤ (((G m).edgeBoundarySet (U : Set (Fin (n m)))).ncard : ℝ) := by
    filter_upwards [hgood_ev] with m hm
    rw [hG_eq m hm.1]
    exact tightGraph_global_expansion hm.1 hm.2.1 hm.2.2.1 rfl ((hH m hm).1) (hH m hm).2
  have hloc : ∀ᶠ m in atTop, ∀ U : Finset (Fin (n m)), (#U : ℝ) ≤ ε * (d m : ℝ) / 3 →
      (1 - ε) * (d m : ℝ) * (#U : ℝ) ≤
        (((G m).edgeBoundarySet (U : Set (Fin (n m)))).ncard : ℝ) := by
    have hd_eps : ∀ᶠ m in atTop, (3 : ℝ) ≤ 2 * ε * (d m : ℝ) :=
      (Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.comp hd_tendsto)).eventually_ge_atTop 3
    filter_upwards [hgood_ev, hd_eps] with m hm hde
    rw [hG_eq m hm.1]
    exact tightGraph_local_expansion hm.1 hm.2.1 hm.2.2.1 rfl ((hH m hm).1) (hH m hm).2 hε hde
  refine ⟨hregG, hglob, hloc, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_tight_lower_bound hd_tendsto hd_sq)
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hgood_ev, hd_sq] with m hm hsq
  have hnm := hm.1
  let Gm := tightGraph (H m) (d m) (10 * d m / 19) (n m) hnm
  let P : Set (SimpleGraph (Fin (n m))) := {K | ∀ [DecidableRel K.Adj], 1 ≤ K.minDegree}
  let Q : Set (SimpleGraph (Fin (n m))) := {K | K.Connected}
  have hconnG : Gm.Connected :=
    connected_tightGraph hnm (by have := hm.2.2.2.1; have := hm.2.2.2.2.2; omega) hm.2.1 hm.2.2.1
      rfl ((hH m hm).1) (hH m hm).2
  have hQ_up : IsUpperSet Q := fun K₁ K₂ hle hK₁ ↦ hK₁.mono hle
  have hbond := bondMeasure_real_tightGraph_separation_ge hnm hm.2.1 hm.2.2.1 hsq ((hH m hm).1)
  have hcouple :=
    edgeOrderMeasure_real_hittingTime_lt_ge_of_bondMeasure Gm (P := P) (Q := Q)
      (tightThresholdProb (d m) (n m)) hQ_up hconnG
  exact (hbond.trans hcouple).trans_eq
    (edgeOrderMeasure_real_hittingTime_lt_congr (hG_eq m hnm).symm P Q)

end TheoremTight

/-! ### 4. Concrete Joint Non-Vacuity Witness -/

section Witnesses

/-- Concrete `[Nontrivial]` joint non-vacuity witness:
1. `(N, d₁) = (8000000, 4000000)` and `(4000002, 4000000)` satisfy all hypotheses of
   `exists_regular_edgeExpander_any_density` in the sparse and dense regimes respectively.
2. For `H = (⊤ : SimpleGraph (Fin 21))`, `d = 38`, `d₁ = 20`, `n = 840`:
   - `tightGraph H 38 20 840 rfl` is `38`-regular (`isRegularOfDegree_tightGraph`) and connected
     (`connected_tightGraph`);
   - satisfies global `1 / 10` expansion (`tightGraph_global_expansion`) and local `1 - 1 / 4`
     expansion (`tightGraph_local_expansion`);
   - has pairwise-disjoint block cross-edge finsets of size `18` (`card_tightBlockCrossEdges`,
     `pairwise_disjoint_tightBlockCrossEdges`);
   - deleting block `0`'s cross-edges yields a disconnected spanning subgraph
     (`not_connected_of_disjoint_tightBlockCrossEdges`).
3. The sequence `d m = 38 * (m + 1)`, `n m = (38 * (m + 1)) ^ 2 * (38 * (m + 1) + 2)` satisfies
   all hypotheses of `theorem_tight`. -/
theorem exists_nontrivial_tightGraph_witness :
    (4000000 ≤ (4000000 : ℕ) ∧ Even (4000000 : ℕ) ∧ (4000000 : ℕ) ≤ 8000000 - 2 ∧
      (4000000 : ℕ) ≤ 4000002 - 2) ∧
    (Nontrivial (Fin 840) ∧
      (tightGraph (⊤ : SimpleGraph (Fin 21)) 38 20 840 rfl).IsRegularOfDegree 38 ∧
      (tightGraph (⊤ : SimpleGraph (Fin 21)) 38 20 840 rfl).Connected ∧
      (∀ U : Finset (Fin 840), 2 * #U ≤ 840 →
        (#U : ℝ) / 10 ≤
          (((tightGraph (⊤ : SimpleGraph (Fin 21)) 38 20 840 rfl).edgeBoundarySet
            (U : Set (Fin 840))).ncard : ℝ)) ∧
      (∀ U : Finset (Fin 840), (#U : ℝ) ≤ (1 / 4 : ℝ) * (38 : ℝ) / 3 →
        (1 - (1 / 4 : ℝ)) * (38 : ℝ) * (#U : ℝ) ≤
          (((tightGraph (⊤ : SimpleGraph (Fin 21)) 38 20 840 rfl).edgeBoundarySet
            (U : Set (Fin 840))).ncard : ℝ)) ∧
      #(tightBlockCrossEdges (⊤ : SimpleGraph (Fin 21)) 38 20 840 rfl 0) = 18 ∧
      Pairwise (fun u v ↦
        Disjoint (tightBlockCrossEdges (⊤ : SimpleGraph (Fin 21)) 38 20 840 rfl u)
          (tightBlockCrossEdges (⊤ : SimpleGraph (Fin 21)) 38 20 840 rfl v)) ∧
      ∃ G' ≤ tightGraph (⊤ : SimpleGraph (Fin 21)) 38 20 840 rfl, ¬ G'.Connected) ∧
    (Tendsto (fun m : ℕ ↦ 38 * (m + 1)) atTop atTop ∧
      (∀ m : ℕ, (38 * (m + 1)) ^ 2 ≤ (38 * (m + 1)) ^ 2 * (38 * (m + 1) + 2)) ∧
      (∀ m : ℕ, 38 ∣ 38 * (m + 1)) ∧
      (∀ m : ℕ, 38 * (m + 1) + 2 ∣ (38 * (m + 1)) ^ 2 * (38 * (m + 1) + 2))) := by
  classical
  let H : SimpleGraph (Fin 21) := ⊤
  have hregH : H.IsRegularOfDegree 20 := by simpa [H] using IsRegularOfDegree.top (V := Fin 21)
  have hexpH : ∀ U : Finset (Fin 21), #U ≤ 21 / 2 →
      (20 : ℝ) / 3 * (#U : ℝ) ≤ ((H.edgeBoundarySet (U : Set (Fin 21))).ncard : ℝ) := by
    intro U hU
    rw [PaperLib.SimpleGraph.ncard_edgeBoundarySet_top, Fintype.card_fin]
    have hmul : 20 * #U ≤ 3 * (#U * (21 - #U)) := by
      have h11 : 11 ≤ 21 - #U := by omega
      calc 20 * #U ≤ 33 * #U := Nat.mul_le_mul_right _ (by omega)
        _ = 3 * (#U * 11) := by ring
        _ ≤ 3 * (#U * (21 - #U)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ h11)
    have hmul_r : (20 : ℝ) * (#U : ℝ) ≤ 3 * ((#U * (21 - #U) : ℕ) : ℝ) := by exact_mod_cast hmul
    linarith
  let G := tightGraph H 38 20 840 rfl
  let ω : G.edgeSet → Bool :=
    fun e ↦ !decide (e ∈ tightBlockCrossEdges H 38 20 840 rfl 0)
  let G' : SimpleGraph (Fin 840) := G.bondOpenGraph ω
  have hG'le : G' ≤ G := G.bondOpenGraph_le ω
  have hG'miss : ∀ e ∈ tightBlockCrossEdges H 38 20 840 rfl 0,
      (e : Sym2 (Fin 840)) ∉ G'.edgeSet := by
    intro e he hmem
    rw [bondOpenGraph_edgeSet] at hmem
    obtain ⟨_, hω⟩ := hmem
    have hdec : decide (e ∈ tightBlockCrossEdges H 38 20 840 rfl 0) = true := decide_eq_true he
    have hfalse : ω e = false := by dsimp [ω]; rw [hdec]; rfl
    change ω e = true at hω
    rw [hfalse] at hω
    cases hω
  refine ⟨⟨by omega, ⟨2000000, rfl⟩, by omega, by omega⟩,
    ⟨inferInstance,
      isRegularOfDegree_tightGraph rfl hregH ⟨19, rfl⟩ ⟨10, rfl⟩ (by omega),
      connected_tightGraph rfl (by omega) ⟨1, rfl⟩ (by omega) rfl hregH hexpH,
      tightGraph_global_expansion rfl ⟨1, rfl⟩ (by omega) rfl hregH hexpH,
      tightGraph_local_expansion rfl ⟨1, rfl⟩ (by omega) rfl hregH hexpH
        (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (3 : ℝ) ≤ 2 * (1 / 4 : ℝ) * (38 : ℕ)),
      card_tightBlockCrossEdges H 38 20 840 rfl (by omega) 0,
      pairwise_disjoint_tightBlockCrossEdges H 38 20 840 rfl,
      ⟨G', hG'le, not_connected_of_disjoint_tightBlockCrossEdges hG'le ⟨0, hG'miss⟩⟩⟩,
    ⟨tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩,
      fun m ↦ Nat.le_mul_of_pos_right _ (by omega),
      fun m ↦ ⟨m + 1, rfl⟩,
      fun m ↦ ⟨(38 * (m + 1)) ^ 2, by ring⟩⟩⟩

end Witnesses

end Papers.arxiv_2409_14398
