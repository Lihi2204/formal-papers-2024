module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Agarwal, Varun Jindal, "Set
   Convergences via bornology", arXiv:2405.07705, https://arxiv.org/abs/2405.07705. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07705.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Miss-Type Characterization of the Upper Distance Topology and Specializations

This module formalizes Section 4 of Yogesh Agarwal and Varun Jindal's *Set Convergences via
bornology* (`arXiv:2405.07705v1`) on canonical `Mathlib` and `PaperLib` hyperspace carriers,
under standard Lean axioms:

- Miss-type characterization of $\tau_{\mathcal{S},d}^+$ for `nonemptySets b` via
  `IsUpperFunEnlargementMiss`, plus the non-bornology counterexample (`EuclideanSpace ℝ (Fin 2)`)
  disproving closedness of the literal `0 < p 0` sets and verifying the `0 ≤ p 0` repair.
- Boundedness dichotomy for `funEnlargement C f` on metrically bounded sets, upper Attouch–Wets
  `List.TFAE` equivalence, equality of upper bounded gap, proximal, and Attouch–Wets topologies,
  and upper Wijsman ball-disjointness equivalence.

## Main declarations

- `Papers.«arxiv-2405.07705».tendsto_upperDistTopology_iff_isUpperFunEnlargementMiss`
- `Papers.«arxiv-2405.07705».ex4_2_literal_A`, `Papers.«arxiv-2405.07705».ex4_2_literal_A_seq`,
  `Papers.«arxiv-2405.07705».ex4_2_literal_A_not_isClosed`,
  `Papers.«arxiv-2405.07705».ex4_2_literal_A_seq_not_isClosed`,
  `Papers.«arxiv-2405.07705».ex4_2_literal_not_isClosed`
- `Papers.«arxiv-2405.07705».ex4_2_A`, `Papers.«arxiv-2405.07705».ex4_2_A_seq`,
  `Papers.«arxiv-2405.07705».ex4_2_family`,
  `Papers.«arxiv-2405.07705».ex4_2_family_not_hereditary`,
  `Papers.«arxiv-2405.07705».ex4_2_isUpperFunEnlargementMiss`,
  `Papers.«arxiv-2405.07705».ex4_2_not_tendsto_upperDistTopology`,
  `Papers.«arxiv-2405.07705».ex4_2_repaired`
- `Papers.«arxiv-2405.07705».isBounded_or_eq_univ_funEnlargement`
- `Papers.«arxiv-2405.07705».tfae_upperAttouchWets_tendsto`,
  `Papers.«arxiv-2405.07705».isUpperFunEnlargementMiss_bounded_iff_disjoint_thickening`,
  `Papers.«arxiv-2405.07705».tendsto_upperAttouchWets_iff_isUpperFunEnlargementMiss`,
  `Papers.«arxiv-2405.07705».tendsto_upperAttouchWets_iff_disjoint_thickening`
- `Papers.«arxiv-2405.07705».nonemptySubsets_upperGapTopology_bounded_eq_upperProximalTopology`,
  `Papers.«arxiv-2405.07705».nonemptySubsets_upperGapTopology_bounded_eq_upperDistTopology`,
  `Papers.«arxiv-2405.07705».upperGapTopology_bounded_eq_upperProximalTopology`,
  `Papers.«arxiv-2405.07705».upperGapTopology_bounded_eq_upperAttouchWets`,
  `Papers.«arxiv-2405.07705».upperProximalTopology_bounded_eq_upperAttouchWets`,
  `Papers.«arxiv-2405.07705».tendsto_upperWijsman_iff_disjoint_ball`

## Source correspondence

- `Set_Convergences_via_bornology_YV.tex`, Section 4 (`L239-331`):
  `\label{Miss theorem for S topology}` (`L250-265`), `\label{counterexanple_Tsd}` (`L276-278`),
  `\label{Bounded set}` (`L287-294`), `\label{awgap}` (`L297-319`), Remark (`L320-322`), and
  `\label{wijsman equivalence}` (`L323-330`).

## Formalization notes

In `Set_Convergences_via_bornology_YV.tex` (`L276-278`, Example 4.2), the literal
definitions of $A$ and $A_n$ use $x > 0$ in their second branch, omitting $(0, 1)$, so neither set
is closed (`ex4_2_literal_not_isClosed`). Replacing $x > 0$ with $x \ge 0$ yields closed sets
satisfying both the miss condition and non-convergence (`ex4_2_repaired`).
-/

public section

namespace Papers.arxiv_2405_07705

open Filter Set TopologicalSpace
open scoped Topology

/-! ### Miss-Type Characterization of the Upper Distance Topology -/

section MissCharacterization

private lemma infDist_ge_of_disjoint_funEnlargement {X : Type*} [PseudoMetricSpace X]
    {A S : Set X} (hAne : A.Nonempty) {f : X → ℝ} (hdisj : Disjoint A (funEnlargement S f))
    {x : X} (hxS : x ∈ S) : f x ≤ Metric.infDist x A := by
  by_contra hlt
  obtain ⟨a, haA, hax⟩ := (Metric.infDist_lt_iff hAne).mp (not_le.mp hlt)
  have ha_mem : a ∈ funEnlargement S f :=
    mem_funEnlargement_iff.mpr ⟨x, hxS, by simpa [dist_comm] using hax⟩
  exact Set.disjoint_left.mp hdisj haA ha_mem

private lemma infDist_lt_of_notMem_outsideThickening {X : Type*} [PseudoMetricSpace X]
    {A S : Set X} (hAne : A.Nonempty) {ε : ℝ} {x : X} (hxS : x ∈ S)
    (hx : x ∉ {y ∈ S | y ∉ Metric.thickening ε A}) : Metric.infDist x A < ε := by
  refine (Metric.mem_thickening_iff_infDist_lt hAne).mp ?_
  by_contra hnot
  exact hx ⟨hxS, hnot⟩

private lemma le_infDist_of_mem_outsideThickening {X : Type*} [PseudoMetricSpace X]
    {A S : Set X} (hAne : A.Nonempty) {ε : ℝ} {x : X}
    (hx : x ∈ {y ∈ S | y ∉ Metric.thickening ε A}) : ε ≤ Metric.infDist x A :=
  not_lt.mp fun hlt ↦ hx.2 ((Metric.mem_thickening_iff_infDist_lt hAne).mpr hlt)

/-- On `NonemptyCloseds X`, convergence along a filter `L` in the upper distance topology
generated by `nonemptySets b` is equivalent to
`IsUpperFunEnlargementMiss (nonemptySets b) L A_ A`. -/
theorem tendsto_upperDistTopology_iff_isUpperFunEnlargementMiss
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X} {ι : Type*} {L : Filter ι}
    {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
      IsUpperFunEnlargementMiss (nonemptySets b) L A_ A := by
  classical
  rw [NonemptyCloseds.tendsto_upperDistTopology_iff, isUpperFunEnlargementMiss_iff]
  constructor
  · intro h S hS f g _ _ hinf hdisj
    have hSne : S.Nonempty := nonempty_of_mem_nonemptySets hS
    obtain ⟨r, hr0, hrgf⟩ := (pos_sInf_sub_iff hSne).mp hinf
    filter_upwards [h S hS r hr0] with i hi
    refine Set.disjoint_left.mpr fun a haAi ha_mem ↦ ?_
    obtain ⟨x, hxS, hax⟩ := mem_funEnlargement_iff.mp ha_mem
    have hg_le : g x ≤ Metric.infDist x (A : Set X) :=
      infDist_ge_of_disjoint_funEnlargement A.nonempty hdisj hxS
    have hinf_lt : Metric.infDist x (A : Set X) - Metric.infDist x (A_ i : Set X) < r := hi x hxS
    have hf_lt : f x < Metric.infDist x (A_ i : Set X) := by linarith [hrgf x hxS]
    have hle_dist : Metric.infDist x (A_ i : Set X) ≤ dist x a :=
      Metric.infDist_le_dist_of_mem haAi
    rw [dist_comm] at hle_dist
    linarith
  · intro h S hS ε hε
    let S' : Set X := {x ∈ S | x ∉ Metric.thickening ε (A : Set X)}
    rcases S'.eq_empty_or_nonempty with hS'empty | hS'ne
    · refine Eventually.of_forall fun i x hxS ↦ ?_
      have hx_not : x ∉ S' := by rw [hS'empty]; exact Set.notMem_empty x
      have hlt : Metric.infDist x (A : Set X) < ε :=
        infDist_lt_of_notMem_outsideThickening A.nonempty hxS hx_not
      linarith [Metric.infDist_nonneg (x := x) (s := (A_ i : Set X))]
    · have hS'mem : S' ∈ nonemptySets b :=
        subset_mem_nonemptySets hS'ne (fun _ hx ↦ hx.1) hS
      have hgeε : ∀ x ∈ S', ε ≤ Metric.infDist x (A : Set X) :=
        fun x hx ↦ le_infDist_of_mem_outsideThickening A.nonempty hx
      let g : X → ℝ := fun x ↦ if x ∈ S' then Metric.infDist x (A : Set X) else 1
      let f : X → ℝ := fun x ↦ if x ∈ S' then Metric.infDist x (A : Set X) - ε / 2 else 1 / 2
      have hfpos : ∀ x, 0 < f x := fun x ↦ by
        by_cases hx : x ∈ S'
        · simp only [f, hx, ↓reduceIte]; linarith [hgeε x hx]
        · simp only [f, hx, ↓reduceIte]; norm_num
      have hgpos : ∀ x, 0 < g x := fun x ↦ by
        by_cases hx : x ∈ S'
        · simp only [g, hx, ↓reduceIte]; linarith [hgeε x hx]
        · simp only [g, hx, ↓reduceIte]; norm_num
      have hinfpos : 0 < sInf ((fun x ↦ g x - f x) '' S') := by
        refine (pos_sInf_sub_iff hS'ne).mpr ⟨ε / 2, half_pos hε, fun x hx ↦ ?_⟩
        simp only [g, f, hx, ↓reduceIte]
        linarith
      have hdisj : Disjoint (A : Set X) (funEnlargement S' g) := by
        refine Set.disjoint_left.mpr fun a haA ha_mem ↦ ?_
        obtain ⟨x, hxS', hax⟩ := mem_funEnlargement_iff.mp ha_mem
        simp only [g, hxS', ↓reduceIte] at hax
        have hle := Metric.infDist_le_dist_of_mem (x := x) haA
        rw [dist_comm] at hle
        linarith
      filter_upwards [h S' hS'mem f g hfpos hgpos hinfpos hdisj] with i hi x hxS
      by_cases hxS' : x ∈ S'
      · have hle : f x ≤ Metric.infDist x (A_ i : Set X) :=
          infDist_ge_of_disjoint_funEnlargement (A_ i).nonempty hi hxS'
        simp only [f, hxS', ↓reduceIte] at hle
        linarith
      · have hlt : Metric.infDist x (A : Set X) < ε :=
          infDist_lt_of_notMem_outsideThickening A.nonempty hxS hxS'
        linarith [Metric.infDist_nonneg (x := x) (s := (A_ i : Set X))]

end MissCharacterization

/-! ### Non-Bornology Counterexample on Euclidean Plane -/

section Counterexample

private lemma tendsto_vec2 {x y : ℕ → ℝ} {x₀ y₀ : ℝ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun k ↦ !₂[x k, y k]) atTop (𝓝 !₂[x₀, y₀]) := by
  have hpi : Tendsto (fun k ↦ ![x k, y k]) atTop (𝓝 ![x₀, y₀]) :=
    tendsto_pi_nhds.mpr (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hpi

private lemma tendsto_one_div_succ :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  exact (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hk)).trans_lt hN

private lemma dist_vec2_vertical {x y₁ y₂ : ℝ} :
    dist (!₂[x, y₁]) (!₂[x, y₂]) = |y₁ - y₂| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.dist_eq]
  rw [sq_abs, Real.sqrt_sq_eq_abs]

/-- Literal target set in `EuclideanSpace ℝ (Fin 2)` using strict positivity `0 < p 0` on the
upper ray; fails to be closed because `(0, 1)` lies in its closure. -/
def ex4_2_literal_A : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ≤ 0 ∧ p 1 = 0} ∪ {p | 0 < p 0 ∧ p 1 = 1}

/-- Literal sequence of sets in `EuclideanSpace ℝ (Fin 2)` using strict positivity `0 < p 0` on
the sloped ray; each member fails to be closed because `(0, 1)` lies in its closure. -/
def ex4_2_literal_A_seq (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ≤ 0 ∧ p 1 = 0} ∪ {p | 0 < p 0 ∧ p 1 = 1 - p 0 / ((n : ℝ) + 1)}

/-- `ex4_2_literal_A` is not closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem ex4_2_literal_A_not_isClosed : ¬ IsClosed ex4_2_literal_A := by
  intro hclosed
  let q : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  have hq_not_mem : q ∉ ex4_2_literal_A := by
    rintro (⟨_, h1⟩ | ⟨h0, _⟩)
    · simp [q] at h1
    · simp [q] at h0
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[(1 : ℝ) / ((k : ℝ) + 1), 1]
  have hmem : ∀ k : ℕ, seq k ∈ ex4_2_literal_A := fun k ↦
    Or.inr ⟨by dsimp [seq]; positivity, rfl⟩
  have htend : Tendsto seq atTop (𝓝 q) :=
    tendsto_vec2 tendsto_one_div_succ tendsto_const_nhds
  have hcl : q ∈ closure ex4_2_literal_A :=
    mem_closure_of_tendsto htend (Eventually.of_forall hmem)
  rw [hclosed.closure_eq] at hcl
  exact hq_not_mem hcl

/-- Every `ex4_2_literal_A_seq n` is not closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem ex4_2_literal_A_seq_not_isClosed (n : ℕ) : ¬ IsClosed (ex4_2_literal_A_seq n) := by
  intro hclosed
  let q : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  have hq_not_mem : q ∉ ex4_2_literal_A_seq n := by
    rintro (⟨_, h1⟩ | ⟨h0, _⟩)
    · simp [q] at h1
    · simp [q] at h0
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ !₂[(1 : ℝ) / ((k : ℝ) + 1), 1 - ((1 : ℝ) / ((k : ℝ) + 1)) / ((n : ℝ) + 1)]
  have hmem : ∀ k : ℕ, seq k ∈ ex4_2_literal_A_seq n := fun k ↦
    Or.inr ⟨by dsimp [seq]; positivity, rfl⟩
  have hy_tend : Tendsto (fun k : ℕ ↦ 1 - ((1 : ℝ) / ((k : ℝ) + 1)) / ((n : ℝ) + 1))
      atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_succ.div_const ((n : ℝ) + 1))
  have htend : Tendsto seq atTop (𝓝 q) :=
    tendsto_vec2 tendsto_one_div_succ hy_tend
  have hcl : q ∈ closure (ex4_2_literal_A_seq n) :=
    mem_closure_of_tendsto htend (Eventually.of_forall hmem)
  rw [hclosed.closure_eq] at hcl
  exact hq_not_mem hcl

/-- Combined disproof showing that neither `ex4_2_literal_A` nor any `ex4_2_literal_A_seq n` is
closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem ex4_2_literal_not_isClosed :
    ¬ IsClosed ex4_2_literal_A ∧ ∀ n : ℕ, ¬ IsClosed (ex4_2_literal_A_seq n) :=
  ⟨ex4_2_literal_A_not_isClosed, ex4_2_literal_A_seq_not_isClosed⟩

/-- Repaired closed target set in `EuclideanSpace ℝ (Fin 2)` using `0 ≤ p 0` in the second
branch. -/
def ex4_2_A : NonemptyCloseds (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 0 ≤ 0 ∧ p 1 = 0} ∪ {p | 0 ≤ p 0 ∧ p 1 = 1}
  isClosed' := by
    have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    refine IsClosed.union ?_ ?_
    · exact (isClosed_Iic.preimage h0).inter (isClosed_singleton.preimage h1)
    · exact (isClosed_Ici.preimage h0).inter (isClosed_singleton.preimage h1)
  nonempty' := ⟨!₂[0, 0], Or.inl ⟨le_rfl, rfl⟩⟩

/-- Repaired closed sequence in `EuclideanSpace ℝ (Fin 2)` using `0 ≤ p 0` in the second
branch. -/
def ex4_2_A_seq (n : ℕ) : NonemptyCloseds (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 0 ≤ 0 ∧ p 1 = 0} ∪ {p | 0 ≤ p 0 ∧ p 1 = 1 - p 0 / ((n : ℝ) + 1)}
  isClosed' := by
    have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    refine IsClosed.union ?_ ?_
    · exact (isClosed_Iic.preimage h0).inter (isClosed_singleton.preimage h1)
    · exact (isClosed_Ici.preimage h0).inter
        (isClosed_eq h1 (continuous_const.sub (h0.div_const ((n : ℝ) + 1))))
  nonempty' := ⟨!₂[0, 0], Or.inl ⟨le_rfl, rfl⟩⟩

/-- The non-hereditary family consisting of the horizontal axis and all nonempty finite subsets of
`EuclideanSpace ℝ (Fin 2)`. -/
def ex4_2_family : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {{p | p 1 = 0}} ∪ finiteNonemptySets (EuclideanSpace ℝ (Fin 2))

/-- `ex4_2_family` is not hereditary (and hence does not arise as `nonemptySets b` for any
bornology `b`). -/
theorem ex4_2_family_not_hereditary :
    ∃ S ∈ ex4_2_family, ∃ T ⊆ S, T.Nonempty ∧ T ∉ ex4_2_family := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
  let T : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0 ∧ p 1 = 0}
  refine ⟨S, Or.inl rfl, T, fun _ hp ↦ hp.2, ⟨!₂[0, 0], le_rfl, rfl⟩, fun hT ↦ ?_⟩
  rw [ex4_2_family, Set.mem_union, Set.mem_singleton_iff, finiteNonemptySets_eq] at hT
  rcases hT with hEq | ⟨_, hTfin⟩
  · have hmem : !₂[(-1 : ℝ), 0] ∈ T := hEq ▸ (rfl : !₂[(-1 : ℝ), 0] ∈ S)
    linarith [show (-1 : ℝ) = (!₂[(-1 : ℝ), 0]) 0 from rfl, hmem.1]
  · have hinf : (Set.range (fun k : ℕ ↦ !₂[(k : ℝ), 0])).Infinite :=
      Set.infinite_range_of_injective fun m n hmn ↦ by
        have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hmn
        change (m : ℝ) = (n : ℝ) at h0
        exact_mod_cast h0
    refine hinf (hTfin.subset ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨Nat.cast_nonneg k, rfl⟩

/-- The repaired sequence `ex4_2_A_seq` satisfies `IsUpperFunEnlargementMiss` to `ex4_2_A` with
respect to `ex4_2_family`. -/
theorem ex4_2_isUpperFunEnlargementMiss :
    IsUpperFunEnlargementMiss ex4_2_family atTop ex4_2_A_seq ex4_2_A := by
  classical
  rw [isUpperFunEnlargementMiss_iff]
  intro S hS f g _ hg hinf hdisj
  rw [ex4_2_family, Set.mem_union, Set.mem_singleton_iff, finiteNonemptySets_eq] at hS
  rcases hS with rfl | ⟨hSne, hSfin⟩
  · exfalso
    have hA : !₂[(0 : ℝ), 0] ∈ (ex4_2_A : Set (EuclideanSpace ℝ (Fin 2))) :=
      Or.inl ⟨le_rfl, rfl⟩
    have hS0 : !₂[(0 : ℝ), 0] ∈ ({p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} : Set _) := rfl
    have hEnl : !₂[(0 : ℝ), 0] ∈
        funEnlargement ({p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} : Set _) g :=
      mem_funEnlargement_iff.mpr ⟨!₂[0, 0], hS0, by simpa only [dist_self] using hg !₂[0, 0]⟩
    exact Set.disjoint_left.mp hdisj hA hEnl
  · obtain ⟨r, hr, hrgf⟩ := (pos_sInf_sub_iff hSne).mp hinf
    let F : Finset (EuclideanSpace ℝ (Fin 2)) := hSfin.toFinset
    have hFne : F.Nonempty := by simpa [F, Finset.Nonempty, Set.Nonempty] using hSne
    obtain ⟨M₀, hM₀⟩ := F.exists_max_image (fun p ↦ p 0 + f p) hFne
    let M : ℝ := M₀ 0 + f M₀
    have hMbd : ∀ p ∈ S, p 0 + f p ≤ M := fun p hp ↦ hM₀.2 p (hSfin.mem_toFinset.mpr hp)
    obtain ⟨N, hN⟩ := exists_nat_gt (M / r)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ Set.disjoint_left.mpr fun a haAn haEnl ↦ ?_⟩
    obtain ⟨p, hpS, hap⟩ := mem_funEnlargement_iff.mp haEnl
    rcases haAn with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
    · have haA : a ∈ (ex4_2_A : Set (EuclideanSpace ℝ (Fin 2))) := Or.inl ⟨ha0, ha1⟩
      have hag : a ∈ funEnlargement S g :=
        mem_funEnlargement_iff.mpr ⟨p, hpS, by linarith [hrgf p hpS]⟩
      exact Set.disjoint_left.mp hdisj haA hag
    · let a' : EuclideanSpace ℝ (Fin 2) := !₂[a 0, 1]
      have ha'A : a' ∈ (ex4_2_A : Set (EuclideanSpace ℝ (Fin 2))) := Or.inr ⟨ha0, rfl⟩
      have ha_eq : a = !₂[a 0, 1 - a 0 / ((n : ℝ) + 1)] := by
        ext i; fin_cases i <;> [rfl; exact ha1]
      have hdist_aa' : dist a' a = a 0 / ((n : ℝ) + 1) := by
        have h_eq : dist !₂[a 0, 1] !₂[a 0, 1 - a 0 / ((n : ℝ) + 1)] = a 0 / ((n : ℝ) + 1) := by
          rw [dist_vec2_vertical]
          simpa [sub_sub_cancel] using abs_of_nonneg (div_nonneg ha0 (by positivity))
        simpa [a', ← ha_eq] using h_eq
      have ha0_lt_M : a 0 < M := by
        have hcoord := PiLp.dist_apply_le a p 0
        rw [Real.dist_eq] at hcoord
        linarith [(le_abs_self (a 0 - p 0)).trans hcoord, hMbd p hpS]
      have hdiv_lt : a 0 / ((n : ℝ) + 1) < r := by
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn_gt : M / r < (n : ℝ) + 1 :=
          hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
        have h2 : M / ((n : ℝ) + 1) < r := by
          rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hr] at hn_gt; linarith
        exact (div_lt_div_of_pos_right ha0_lt_M hn_pos).trans h2
      have ha'g : a' ∈ funEnlargement S g := by
        refine mem_funEnlargement_iff.mpr ⟨p, hpS, ?_⟩
        calc
          dist a' p ≤ dist a' a + dist a p := dist_triangle a' a p
          _ < r + f p := by linarith [hdist_aa', hdiv_lt, hap]
          _ ≤ g p := by linarith [hrgf p hpS]
      exact Set.disjoint_left.mp hdisj ha'A ha'g

/-- The repaired sequence `ex4_2_A_seq` fails to converge to `ex4_2_A` in the upper distance
topology generated by `ex4_2_family`. -/
theorem ex4_2_not_tendsto_upperDistTopology :
    ¬ Tendsto ex4_2_A_seq atTop
      (@nhds _ (NonemptyCloseds.upperDistTopology ex4_2_family) ex4_2_A) := by
  intro htend
  rw [NonemptyCloseds.tendsto_upperDistTopology_iff] at htend
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (htend {p | p 1 = 0} (Or.inl rfl) (1 / 2) (by norm_num))
  let p : EuclideanSpace ℝ (Fin 2) := !₂[(N : ℝ) + 1, 0]
  have hpAN : p ∈ (ex4_2_A_seq N : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine Or.inr ⟨by dsimp [p]; positivity, ?_⟩
    simp only [p, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
    rw [div_self (by positivity), sub_self]
  have hinf_zero : Metric.infDist p (ex4_2_A_seq N : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    Metric.infDist_zero_of_mem hpAN
  have hinf_ge : (1 : ℝ) ≤ Metric.infDist p (ex4_2_A : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine (Metric.le_infDist ex4_2_A.nonempty).mpr fun a ha ↦ ?_
    rcases ha with ⟨ha0, _⟩ | ⟨_, ha1⟩
    · have hle := PiLp.dist_apply_le p a 0
      rw [Real.dist_eq] at hle
      have hp0 : p 0 = (N : ℝ) + 1 := rfl
      linarith [le_abs_self (p 0 - a 0), show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
    · have hle := PiLp.dist_apply_le p a 1
      rw [Real.dist_eq, show p 1 = 0 from rfl, ha1, zero_sub, abs_neg, abs_one] at hle
      exact hle
  linarith [hN N le_rfl p rfl]

/-- Repaired example: `ex4_2_A_seq` satisfies `IsUpperFunEnlargementMiss` to `ex4_2_A` on
`ex4_2_family`, yet fails to converge in `NonemptyCloseds.upperDistTopology ex4_2_family`. -/
theorem ex4_2_repaired :
    IsUpperFunEnlargementMiss ex4_2_family atTop ex4_2_A_seq ex4_2_A ∧
      ¬ Tendsto ex4_2_A_seq atTop
        (@nhds _ (NonemptyCloseds.upperDistTopology ex4_2_family) ex4_2_A) :=
  ⟨ex4_2_isUpperFunEnlargementMiss, ex4_2_not_tendsto_upperDistTopology⟩

end Counterexample

/-! ### Boundedness Dichotomy for Variable-Radius Enlargements -/

section BoundedFunEnlargement

/-- For any metrically bounded subset `C` of a pseudometric space and any `f : X → ℝ`, the
variable-radius enlargement `funEnlargement C f` is either metrically bounded or `Set.univ`. -/
theorem isBounded_or_eq_univ_funEnlargement {X : Type*} [PseudoMetricSpace X]
    {C : Set X} (hC : Bornology.IsBounded C) (f : X → ℝ) :
    Bornology.IsBounded (funEnlargement C f) ∨ funEnlargement C f = Set.univ := by
  by_cases hbdd : BddAbove (f '' C)
  · left
    obtain ⟨r, hr⟩ := hbdd
    have hsub : funEnlargement C f ⊆ Metric.thickening r C := by
      rw [← funEnlargement_const C r]
      exact funEnlargement_mono_fun fun x hx ↦ hr (Set.mem_image_of_mem f hx)
    exact hC.thickening.subset hsub
  · right
    have hCne : C.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      exact hbdd (by simp)
    obtain ⟨x₀, _⟩ := hCne
    obtain ⟨r, hCr⟩ := (Metric.isBounded_iff_subset_ball x₀).mp hC
    refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    obtain ⟨_, ⟨x', hx', rfl⟩, hx'lt⟩ := (not_bddAbove_iff.mp hbdd) (r + dist x₀ z)
    refine mem_funEnlargement_iff.mpr ⟨x', hx', ?_⟩
    have hx'r : dist x' x₀ < r := Metric.mem_ball.mp (hCr hx')
    calc
      dist z x' ≤ dist z x₀ + dist x₀ x' := dist_triangle z x₀ x'
      _ = dist x₀ z + dist x' x₀ := by rw [dist_comm z x₀, dist_comm x₀ x']
      _ < r + dist x₀ z := by linarith
      _ < f x' := hx'lt

end BoundedFunEnlargement

/-! ### Upper Attouch–Wets, Bounded Proximal, and Wijsman Corollaries -/

section Specializations

private lemma upperAttouchWets_eq_upperDistTopology_bounded (X : Type*)
    [PseudoMetricSpace X] :
    NonemptyCloseds.upperAttouchWets X =
      NonemptyCloseds.upperDistTopology (boundedNonemptySets X) := by
  rw [NonemptyCloseds.upperAttouchWets_def, boundedNonemptySets_def, nonemptySets_def]

/-- Three-way equivalence (`List.TFAE`) for filter convergence in the upper Attouch–Wets
topology on `NonemptyCloseds X`, via constant bounded thickenings and variable-radius bounded
enlargements. -/
theorem tfae_upperAttouchWets_tendsto {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    List.TFAE
      [ ∀ S ∈ boundedNonemptySets X, ∀ α ε : ℝ, 0 < α → α < ε →
          Disjoint (A : Set X) (Metric.thickening ε S) →
          ∀ᶠ i in L, Disjoint (A_ i : Set X) (Metric.thickening α S),
        IsUpperFunEnlargementMiss (boundedNonemptySets X) L A_ A,
        Tendsto A_ L (@nhds _ (NonemptyCloseds.upperAttouchWets X) A) ] := by
  tfae_have 1 → 2 := by
    rw [isUpperFunEnlargementMiss_iff]
    intro h S hS f g hf _ hinf hdisj
    obtain ⟨hSne, hSbd⟩ := mem_boundedNonemptySets_iff.mp hS
    obtain ⟨r, hr, hrgf⟩ := (pos_sInf_sub_iff hSne).mp hinf
    let S' : Set X := funEnlargement S f
    have hsub : Metric.thickening r S' ⊆ funEnlargement S g :=
      thickening_funEnlargement_subset fun x hx ↦ by linarith [hrgf x hx]
    have hdisj' : Disjoint (A : Set X) (Metric.thickening r S') := hdisj.mono_right hsub
    have hS'ne : S'.Nonempty := nonempty_funEnlargement hSne fun x _ ↦ hf x
    rcases isBounded_or_eq_univ_funEnlargement hSbd f with hS'bd | hS'univ
    · have hS'mem : S' ∈ boundedNonemptySets X := mem_boundedNonemptySets_iff.mpr ⟨hS'ne, hS'bd⟩
      filter_upwards [h S' hS'mem (r / 2) r (half_pos hr) (half_lt_self hr) hdisj'] with i hi
      exact hi.mono_right (Metric.self_subset_thickening (half_pos hr) S')
    · exfalso
      have hA_sub : (A : Set X) ⊆ Metric.thickening r S' := by
        rw [show S' = funEnlargement S f from rfl, hS'univ]
        exact (Set.subset_univ _).trans (Metric.self_subset_thickening hr Set.univ)
      obtain ⟨a, haA⟩ := A.nonempty
      exact Set.disjoint_left.mp hdisj' haA (hA_sub haA)
  tfae_have 2 → 3 := by
    intro h
    rw [upperAttouchWets_eq_upperDistTopology_bounded, boundedNonemptySets_def]
    rw [boundedNonemptySets_def] at h
    exact tendsto_upperDistTopology_iff_isUpperFunEnlargementMiss.mpr h
  tfae_have 3 → 2 := by
    intro h
    rw [upperAttouchWets_eq_upperDistTopology_bounded, boundedNonemptySets_def] at h
    rw [boundedNonemptySets_def]
    exact tendsto_upperDistTopology_iff_isUpperFunEnlargementMiss.mp h
  tfae_have 2 → 1 := by
    intro h S hS α ε hα hαε hdisj
    rw [isUpperFunEnlargementMiss_iff] at h
    have hSne : S.Nonempty := (mem_boundedNonemptySets_iff.mp hS).1
    have hε : 0 < ε := hα.trans hαε
    have hinf : 0 < sInf ((fun _ : X ↦ ε - α) '' S) :=
      (pos_sInf_sub_iff hSne).mpr ⟨ε - α, sub_pos.mpr hαε, fun _ _ ↦ le_rfl⟩
    rw [← funEnlargement_const S ε] at hdisj
    rw [← funEnlargement_const S α]
    exact h S hS (fun _ ↦ α) (fun _ ↦ ε) (fun _ ↦ hα) (fun _ ↦ hε) hinf hdisj
  tfae_finish

/-- Equivalence between `IsUpperFunEnlargementMiss` on `boundedNonemptySets X` and the
constant-radius bounded-thickening miss condition. -/
theorem isUpperFunEnlargementMiss_bounded_iff_disjoint_thickening
    {X : Type*} [PseudoMetricSpace X] {ι : Type*} {L : Filter ι}
    {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    IsUpperFunEnlargementMiss (boundedNonemptySets X) L A_ A ↔
      ∀ S ∈ boundedNonemptySets X, ∀ α ε : ℝ, 0 < α → α < ε →
        Disjoint (A : Set X) (Metric.thickening ε S) →
        ∀ᶠ i in L, Disjoint (A_ i : Set X) (Metric.thickening α S) :=
  tfae_upperAttouchWets_tendsto.out 2 1

/-- Equivalence between convergence in `NonemptyCloseds.upperAttouchWets X` and
`IsUpperFunEnlargementMiss (boundedNonemptySets X) L A_ A`. -/
theorem tendsto_upperAttouchWets_iff_isUpperFunEnlargementMiss
    {X : Type*} [PseudoMetricSpace X] {ι : Type*} {L : Filter ι}
    {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperAttouchWets X) A) ↔
      IsUpperFunEnlargementMiss (boundedNonemptySets X) L A_ A :=
  tfae_upperAttouchWets_tendsto.out 3 2

/-- Equivalence between convergence in `NonemptyCloseds.upperAttouchWets X` and the
constant-radius bounded-thickening miss condition. -/
theorem tendsto_upperAttouchWets_iff_disjoint_thickening
    {X : Type*} [PseudoMetricSpace X] {ι : Type*} {L : Filter ι}
    {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperAttouchWets X) A) ↔
      ∀ S ∈ boundedNonemptySets X, ∀ α ε : ℝ, 0 < α → α < ε →
        Disjoint (A : Set X) (Metric.thickening ε S) →
        ∀ᶠ i in L, Disjoint (A_ i : Set X) (Metric.thickening α S) :=
  tfae_upperAttouchWets_tendsto.out 3 1

/-- On `NonemptySubsets X`, the upper gap topology generated by nonempty bounded subsets coincides
with the upper bounded proximal topology. -/
theorem nonemptySubsets_upperGapTopology_bounded_eq_upperProximalTopology
    (X : Type*) [PseudoMetricSpace X] :
    NonemptySubsets.upperGapTopology (boundedNonemptySets X) =
      NonemptySubsets.upperProximalTopology (boundedNonemptySets X) := by
  refine le_antisymm (NonemptySubsets.upperGapTopology_le_upperProximalTopology _) ?_
  rw [NonemptySubsets.upperGapTopology_def, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨S, hS, r, rfl⟩
  change IsOpen[NonemptySubsets.upperProximalTopology (boundedNonemptySets X)] _
  obtain ⟨hSne, hSbd⟩ := mem_boundedNonemptySets_iff.mp hS
  rcases lt_or_ge r 0 with hrneg | hrnonneg
  · have huniv : {C : NonemptySubsets X | r < Metric.gapDist S (C : Set X)} = Set.univ :=
      Set.eq_univ_of_forall fun C ↦ hrneg.trans_le (Metric.gapDist_nonneg S C)
    rw [huniv]
    exact @isOpen_univ _ (NonemptySubsets.upperProximalTopology (boundedNonemptySets X))
  · rw [@isOpen_iff_mem_nhds _ (NonemptySubsets.upperProximalTopology (boundedNonemptySets X))]
    intro A hA
    obtain ⟨r₁, hr₁, hr₁A⟩ := exists_between hA
    obtain ⟨r₂, hr₁₂, hr₂A⟩ := exists_between hr₁A
    let S' : Set X := Metric.thickening r₁ S
    have hS'mem : S' ∈ boundedNonemptySets X := mem_boundedNonemptySets_iff.mpr
      ⟨hSne.mono (Metric.self_subset_thickening (hrnonneg.trans_lt hr₁) S), hSbd.thickening⟩
    have hAmem : A ∈ NonemptySubsets.missThickening S' := by
      rw [NonemptySubsets.mem_missThickening_iff]
      refine ⟨r₂ - r₁, sub_pos.mpr hr₁₂, Set.disjoint_left.mpr fun x hxS' hxA ↦ ?_⟩
      obtain ⟨s, hs, hxs⟩ := Metric.mem_thickening_iff.mp hxS'
      obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hxA
      have hdist : dist s a < r₂ := calc
        dist s a ≤ dist s x + dist x a := dist_triangle s x a
        _ = dist x s + dist x a := by rw [dist_comm s x]
        _ < r₁ + (r₂ - r₁) := add_lt_add hxs hxa
        _ = r₂ := by ring
      exact not_lt_of_ge (Metric.gapDist_le_dist_of_mem hs ha) (hdist.trans hr₂A)
    refine mem_of_superset (@IsOpen.mem_nhds _
      (NonemptySubsets.upperProximalTopology (boundedNonemptySets X)) _ _
      (NonemptySubsets.isOpen_upperProximal_missThickening hS'mem) hAmem) fun C hC ↦ ?_
    obtain ⟨δ, hδ, hdisjC⟩ := NonemptySubsets.mem_missThickening_iff.mp hC
    have hdisjCS' : Disjoint (C : Set X) S' :=
      hdisjC.symm.mono_left (Metric.self_subset_thickening hδ (C : Set X))
    exact hr₁.trans_le ((Metric.le_gapDist_iff_disjoint_thickening hSne C.nonempty).mpr hdisjCS')

/-- On `NonemptySubsets X`, the upper gap topology generated by nonempty bounded subsets coincides
with the upper distance topology generated by nonempty bounded subsets. -/
theorem nonemptySubsets_upperGapTopology_bounded_eq_upperDistTopology
    (X : Type*) [PseudoMetricSpace X] :
    NonemptySubsets.upperGapTopology (boundedNonemptySets X) =
      NonemptySubsets.upperDistTopology (boundedNonemptySets X) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.le_def]
    intro U hU
    rw [@isOpen_iff_mem_nhds _ (NonemptySubsets.upperGapTopology (boundedNonemptySets X))]
    intro A hAU
    obtain ⟨a₀, ha₀⟩ := A.nonempty
    have hne : (boundedNonemptySets X).Nonempty :=
      ⟨{a₀}, mem_boundedNonemptySets_iff.mpr ⟨⟨a₀, rfl⟩, Bornology.isBounded_singleton⟩⟩
    have hun : ∀ S₁ ∈ boundedNonemptySets X, ∀ S₂ ∈ boundedNonemptySets X,
        S₁ ∪ S₂ ∈ boundedNonemptySets X := fun S₁ h₁ S₂ h₂ ↦ by
      rw [boundedNonemptySets_def] at h₁ h₂ ⊢; exact union_mem_nonemptySets h₁ h₂
    have hU_nhd :=
      @IsOpen.mem_nhds _ (NonemptySubsets.upperDistTopology (boundedNonemptySets X)) _ _ hU hAU
    obtain ⟨S, hS, ε, hε, hsub⟩ :=
      (NonemptySubsets.mem_nhds_upperDistTopology_iff_single hne hun).mp hU_nhd
    let S' : Set X := {x ∈ S | x ∉ Metric.thickening ε (A : Set X)}
    rcases S'.eq_empty_or_nonempty with hS'empty | hS'ne
    · refine mem_of_superset Filter.univ_mem fun C _ ↦ hsub fun x hxS ↦ ?_
      have hx_not : x ∉ S' := by rw [hS'empty]; exact Set.notMem_empty x
      linarith [infDist_lt_of_notMem_outsideThickening A.nonempty hxS hx_not,
        Metric.infDist_nonneg (x := x) (s := (C : Set X))]
    · have hS'bd : Bornology.IsBounded S' :=
        (mem_boundedNonemptySets_iff.mp hS).2.subset fun _ hx ↦ hx.1
      let f : X → ℝ := fun x ↦ Metric.infDist x (A : Set X) - ε / 2
      let T : Set X := funEnlargement S' f
      have hTne : T.Nonempty := nonempty_funEnlargement hS'ne fun x hx ↦ by
        dsimp [f]; linarith [le_infDist_of_mem_outsideThickening A.nonempty hx]
      have hdisjAT : Disjoint (A : Set X) T := Set.disjoint_left.mpr fun a haA haT ↦ by
        obtain ⟨x, hxS', hax⟩ := mem_funEnlargement_iff.mp haT
        have hle := Metric.infDist_le_dist_of_mem (x := x) haA
        rw [dist_comm] at hle; dsimp [f] at hax; linarith
      have hTbd : Bornology.IsBounded T := by
        rcases isBounded_or_eq_univ_funEnlargement hS'bd f with hbd | huniv
        · exact hbd
        · exfalso
          have ha₀T : a₀ ∈ T := by change a₀ ∈ funEnlargement S' f; rw [huniv]; trivial
          exact Set.disjoint_left.mp hdisjAT ha₀ ha₀T
      have hTmem : T ∈ boundedNonemptySets X := mem_boundedNonemptySets_iff.mpr ⟨hTne, hTbd⟩
      have hgapA : ε / 4 < Metric.gapDist T (A : Set X) := by
        have hge : ε / 2 ≤ Metric.gapDist T (A : Set X) :=
          (Metric.le_gapDist_iff hTne A.nonempty).mpr fun y hyT a haA ↦ by
            obtain ⟨x, hxS', hyx⟩ := mem_funEnlargement_iff.mp hyT
            have hle := Metric.infDist_le_dist_of_mem (x := x) haA
            have htri := dist_triangle x y a
            rw [dist_comm x y] at htri; dsimp [f] at hyx; linarith
        linarith
      let V : Set (NonemptySubsets X) :=
        {C : NonemptySubsets X | ε / 4 < Metric.gapDist T (C : Set X)}
      have hVopen : IsOpen[NonemptySubsets.upperGapTopology (boundedNonemptySets X)] V := by
        rw [NonemptySubsets.upperGapTopology_def]
        exact isOpen_generateFrom_of_mem ⟨T, hTmem, ε / 4, rfl⟩
      refine mem_of_superset (@IsOpen.mem_nhds _
        (NonemptySubsets.upperGapTopology (boundedNonemptySets X)) _ _ hVopen hgapA) fun C hC ↦ ?_
      refine hsub fun x hxS ↦ ?_
      by_cases hxS' : x ∈ S'
      · have hdisjCT : Disjoint (C : Set X) T := Set.disjoint_left.mpr fun c hcC hcT ↦ by
          change ε / 4 < Metric.gapDist T (C : Set X) at hC
          linarith [Metric.gapDist_le_dist_of_mem hcT hcC, dist_self c]
        have hleC := infDist_ge_of_disjoint_funEnlargement C.nonempty hdisjCT hxS'
        dsimp [f] at hleC; linarith
      · linarith [infDist_lt_of_notMem_outsideThickening A.nonempty hxS hxS',
          Metric.infDist_nonneg (x := x) (s := (C : Set X))]
  · rw [nonemptySubsets_upperGapTopology_bounded_eq_upperProximalTopology]
    exact NonemptySubsets.upperDistTopology_le_upperProximalTopology (boundedNonemptySets X)

/-- On `NonemptyCloseds X`, the upper bounded gap topology coincides with the upper bounded
proximal topology. -/
theorem upperGapTopology_bounded_eq_upperProximalTopology (X : Type*) [PseudoMetricSpace X] :
    NonemptyCloseds.upperGapTopology (boundedNonemptySets X) =
      NonemptyCloseds.upperProximalTopology (boundedNonemptySets X) := by
  rw [NonemptyCloseds.upperGapTopology_def, NonemptyCloseds.upperProximalTopology_def,
    nonemptySubsets_upperGapTopology_bounded_eq_upperProximalTopology]

/-- On `NonemptyCloseds X`, the upper bounded gap topology coincides with the upper Attouch–Wets
topology. -/
theorem upperGapTopology_bounded_eq_upperAttouchWets (X : Type*) [PseudoMetricSpace X] :
    NonemptyCloseds.upperGapTopology (boundedNonemptySets X) =
      NonemptyCloseds.upperAttouchWets X := by
  rw [NonemptyCloseds.upperGapTopology_def, upperAttouchWets_eq_upperDistTopology_bounded,
    NonemptyCloseds.upperDistTopology_def,
    nonemptySubsets_upperGapTopology_bounded_eq_upperDistTopology]

/-- On `NonemptyCloseds X`, the upper bounded proximal topology coincides with the upper
Attouch–Wets topology. -/
theorem upperProximalTopology_bounded_eq_upperAttouchWets (X : Type*) [PseudoMetricSpace X] :
    NonemptyCloseds.upperProximalTopology (boundedNonemptySets X) =
      NonemptyCloseds.upperAttouchWets X := by
  rw [← upperGapTopology_bounded_eq_upperProximalTopology,
    upperGapTopology_bounded_eq_upperAttouchWets]

/-- On `NonemptyCloseds X`, convergence along a filter `L` in `NonemptyCloseds.upperWijsman X`
is equivalent to eventually missing `Metric.ball x α` whenever `A` misses `Metric.ball x ε` for
`0 < α < ε`. -/
theorem tendsto_upperWijsman_iff_disjoint_ball {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperWijsman X) A) ↔
      ∀ (x : X) (α ε : ℝ), 0 < α → α < ε →
        Disjoint (A : Set X) (Metric.ball x ε) →
        ∀ᶠ i in L, Disjoint (A_ i : Set X) (Metric.ball x α) := by
  rw [← NonemptyCloseds.upperGapTopology_singleton_eq_upperWijsman,
    NonemptyCloseds.tendsto_upperGapTopology_iff_disjoint_thickening
      (𝒮 := {S : Set X | ∃ x : X, S = {x}}) (fun _ ⟨x, hx⟩ ↦ hx ▸ Set.singleton_nonempty x)]
  constructor
  · intro h x α ε hα hαε hdisj
    have h' := h {x} ⟨x, rfl⟩ α ε hα hαε (by rwa [Metric.thickening_singleton])
    simpa only [Metric.thickening_singleton] using h'
  · rintro h _ ⟨x, rfl⟩ α ε hα hαε hdisj
    rw [Metric.thickening_singleton] at hdisj ⊢
    exact h x α ε hα hαε hdisj

end Specializations

end Papers.arxiv_2405_07705
