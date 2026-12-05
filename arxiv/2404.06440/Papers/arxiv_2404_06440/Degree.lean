module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, "Degree of 1-dimensional
   tropical prevariety", arXiv:2404.06440, https://arxiv.org/abs/2404.06440. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.06440/README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2404_06440.Basic
public import Papers.arxiv_2404_06440.MonomialCounting
public import Papers.arxiv_2404_06440.Polyhedron

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Dimension, 1D Linear Upper Bounds, Lifted Polyhedron, and Active-Edge Graph

Formalizes the geometric and graph-theoretic foundations of Section 3 of Grigoriev
(arXiv:2404.06440) in arbitrary dimension `n`: prevariety dimension, 1D polyhedral cover and
linear upper bounds for `tropHilbert`/`tropHilbertBox`, the lifted polyhedron edge lemma, and
the active-edge graph connectedness bound.

## Main declarations

* `tropPrevarietyDim`, `tropPrevarietyDim_eq_sSup_cover`: prevariety dimension and cover maximum.
* `HasTropDegree`, `tropDegreeReal`, `HasTropDegreeBox`, `tropDegreeBoxReal`: tropical degree and
  box degree predicates and `limUnder` values.
* `exists_polyhedral_cover_dim_one`, `eq_singleton_of_finrank_vectorSpan_eq_zero`,
  `exists_integral_line_param_of_finrank_eq_one`, `tropHilbertBox_iUnion_le_sum`,
  `exists_linear_upper_bound_tropHilbert`, `exists_linear_upper_bound_tropHilbertBox`: 1D cover
  and linear upper bounds.
* `liftedPolyhedron`, `adjacent_segment_disjoint_liftedPolyhedron`,
  `adjacent_segment_exposed_face_liftedPolyhedron`, `disjoint_open_combos_of_strict_witnesses`:
  lifted polyhedron, edge lemma, and open combination disjointness.
* `activeEdgeGraph`, `card_le_edgeFinset_add_card_connectedComponent`,
  `connectedComponents_activeEdgeGraph_le`: active-edge graph and connectedness bound.

## Source correspondence

Compiled `min-plus_Hilbert-2.tex`:
* Section 3 opening (lines 393–395): `tropPrevarietyDim`, `HasTropDegree`, `tropDegreeReal`.
* Lemma 3.2 (`\label{subadditivity}`, lines 405–410): `exists_tendsto_div_of_supermult_nat`.
* Lemma 3.3 (`\label{edge}`, lines 440–452): `liftedPolyhedron`, `adjacent_segment_*`.
* Lemma 3.4 (`\label{connected}`, lines 461–470): `activeEdgeGraph`,
  `connectedComponents_activeEdgeGraph_le`.
* Section 4 box-degree definition (lines 1131–1135): `HasTropDegreeBox`, `tropDegreeBoxReal`.

-/

@[expose] public section

namespace Papers.arxiv_2404_06440

open scoped BigOperators Topology

/-! ### Dimension of a tropical prevariety -/

/-- The geometric dimension of `V ⊆ ℝ^n`, defined as the supremum of affine dimensions of
nonempty convex subsets contained in `V`. -/
noncomputable def tropPrevarietyDim {n : ℕ} (V : Set (Fin n → ℝ)) : ℕ :=
  sSup {m : ℕ | ∃ C : Set (Fin n → ℝ),
    C.Nonempty ∧ Convex ℝ C ∧ C ⊆ V ∧ Module.finrank ℝ (vectorSpan ℝ C) = m}

/-- Definitional unfolding of `tropPrevarietyDim`. -/
theorem tropPrevarietyDim_def {n : ℕ} (V : Set (Fin n → ℝ)) :
    tropPrevarietyDim V = sSup {m : ℕ | ∃ C : Set (Fin n → ℝ),
      C.Nonempty ∧ Convex ℝ C ∧ C ⊆ V ∧ Module.finrank ℝ (vectorSpan ℝ C) = m} := rfl

private lemma tropPrevarietyDim_set_bddAbove {n : ℕ} (V : Set (Fin n → ℝ)) :
    BddAbove {m : ℕ | ∃ C : Set (Fin n → ℝ),
      C.Nonempty ∧ Convex ℝ C ∧ C ⊆ V ∧ Module.finrank ℝ (vectorSpan ℝ C) = m} :=
  ⟨n, by rintro m ⟨C, _, _, _, rfl⟩
         exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)⟩

/-- The dimension of any subset of `ℝ^n` is at most `n`. -/
theorem tropPrevarietyDim_le {n : ℕ} (V : Set (Fin n → ℝ)) : tropPrevarietyDim V ≤ n :=
  csSup_le' fun _ ⟨C, _, _, _, hm⟩ ↦
    hm ▸ (Submodule.finrank_le (vectorSpan ℝ C)).trans_eq (Module.finrank_fin_fun ℝ)

/-- Any nonempty convex subset `C ⊆ V` has affine dimension at most `tropPrevarietyDim V`. -/
theorem finrank_vectorSpan_le_tropPrevarietyDim {n : ℕ} {V C : Set (Fin n → ℝ)}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hCV : C ⊆ V) :
    Module.finrank ℝ (vectorSpan ℝ C) ≤ tropPrevarietyDim V :=
  le_csSup (tropPrevarietyDim_set_bddAbove V) ⟨C, hCne, hCconv, hCV, rfl⟩

/-- Monotonicity of `tropPrevarietyDim` under set inclusion. -/
theorem tropPrevarietyDim_mono {n : ℕ} {V₁ V₂ : Set (Fin n → ℝ)} (hV : V₁ ⊆ V₂) :
    tropPrevarietyDim V₁ ≤ tropPrevarietyDim V₂ :=
  csSup_le' fun _ ⟨_, hCne, hCconv, hCV, hm⟩ ↦
    hm ▸ finrank_vectorSpan_le_tropPrevarietyDim hCne hCconv (hCV.trans hV)

/-- The dimension of the empty set is `0`. -/
@[simp] theorem tropPrevarietyDim_empty {n : ℕ} :
    tropPrevarietyDim (∅ : Set (Fin n → ℝ)) = 0 := by
  have he : {m : ℕ | ∃ C : Set (Fin n → ℝ), C.Nonempty ∧ Convex ℝ C ∧
      C ⊆ (∅ : Set (Fin n → ℝ)) ∧ Module.finrank ℝ (vectorSpan ℝ C) = m} = ∅ := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨x, hx⟩, _, hC, _⟩; exact hC hx
  rw [tropPrevarietyDim_def, he]; simp

private lemma exists_open_subset_of_subset_biUnion_closed {X ι : Type*} [TopologicalSpace X] :
    ∀ (s : Finset ι) (U : Set X) (F : ι → Set X),
      U.Nonempty → IsOpen U → (∀ i ∈ s, IsClosed (F i)) → U ⊆ ⋃ i ∈ s, F i →
      ∃ i ∈ s, ∃ W : Set X, W.Nonempty ∧ IsOpen W ∧ W ⊆ U ∩ F i := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty => intro U _ ⟨x, hx⟩ _ _ hsub; simpa using hsub hx
  | @insert i s' _ ih =>
    intro U F hUne hUopen hFcl hsub
    by_cases hUi : U ⊆ F i
    · exact ⟨i, Finset.mem_insert_self i s', U, hUne, hUopen, Set.subset_inter le_rfl hUi⟩
    · have hU'sub : U \ F i ⊆ ⋃ j ∈ s', F j := fun x ⟨hxU, hxFi⟩ ↦ by
        obtain ⟨j, hj, hxFj⟩ := Set.mem_iUnion₂.mp (hsub hxU)
        rcases Finset.mem_insert.mp hj with rfl | hjs'
        · exact False.elim (hxFi hxFj)
        · exact Set.mem_iUnion₂.mpr ⟨j, hjs', hxFj⟩
      obtain ⟨j, hjs', W, hWne, hWopen, hWsub⟩ := ih (U \ F i) F (Set.not_subset.mp hUi)
        (hUopen.sdiff (hFcl i (Finset.mem_insert_self i s')))
        (fun k hk ↦ hFcl k (Finset.mem_insert_of_mem hk)) hU'sub
      exact ⟨j, Finset.mem_insert_of_mem hjs', W, hWne, hWopen,
        hWsub.trans (Set.inter_subset_inter_left (F j) Set.sdiff_subset)⟩

/-- If `V` is a finite union `⋃ i : Fin c, P i` of nonempty closed convex sets in `ℝ^n`, then
`tropPrevarietyDim V` equals the supremum of `Module.finrank ℝ (vectorSpan ℝ (P i))`. -/
theorem tropPrevarietyDim_eq_sSup_cover {n c : ℕ} {V : Set (Fin n → ℝ)}
    {P : Fin c → Set (Fin n → ℝ)} (hV : V = ⋃ i, P i)
    (hPne : ∀ i, (P i).Nonempty) (hPcl : ∀ i, IsClosed (P i)) (hPconv : ∀ i, Convex ℝ (P i)) :
    tropPrevarietyDim V = sSup {Module.finrank ℝ (vectorSpan ℝ (P i)) | i : Fin c} := by
  subst hV
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [Set.iUnion_of_empty]
  · have hD_ne : {Module.finrank ℝ (vectorSpan ℝ (P i)) | i : Fin c}.Nonempty := ⟨_, ⟨0, hc⟩, rfl⟩
    have hD_bdd : BddAbove {Module.finrank ℝ (vectorSpan ℝ (P i)) | i : Fin c} :=
      ⟨n, by rintro _ ⟨i, rfl⟩
             exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)⟩
    refine le_antisymm (csSup_le' fun _ ⟨C, hCne, hCconv, hCV, hm⟩ ↦ ?_) (csSup_le hD_ne ?_)
    · subst hm
      obtain ⟨_, ⟨y₀, hy₀_int, rfl⟩⟩ := hCne.intrinsicInterior hCconv
      let A := affineSpan ℝ C
      let U : Set A := interior (((↑) : A → Fin n → ℝ) ⁻¹' C)
      have hU_sub : U ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin c)), ((↑) : A → Fin n → ℝ) ⁻¹' P i :=
        fun y hy ↦ by
          have hyC := interior_subset (s := ((↑) : A → Fin n → ℝ) ⁻¹' C) hy
          simpa using Set.mem_iUnion.mp (hCV hyC)
      obtain ⟨i, _, W, hWne, hWopen, hWsub⟩ := exists_open_subset_of_subset_biUnion_closed
        Finset.univ U (fun i ↦ ((↑) : A → Fin n → ℝ) ⁻¹' P i) ⟨y₀, hy₀_int⟩ isOpen_interior
        (fun i _ ↦ (hPcl i).preimage continuous_subtype_val) hU_sub
      obtain ⟨w₀, hw₀W⟩ := hWne
      have hw₀_mem : (w₀ : Fin n → ℝ) ∈ P i := (hWsub hw₀W).2
      have hspan_le : vectorSpan ℝ C ≤ vectorSpan ℝ (P i) := fun v hv ↦ by
        have hv_dir : v ∈ A.direction := by rwa [direction_affineSpan]
        let γ : ℝ → A := fun t ↦ ⟨(w₀ : Fin n → ℝ) + t • v, by
          simpa [vadd_eq_add, add_comm] using
            AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem t hv_dir) w₀.2⟩
        have hγ_cont : Continuous γ :=
          (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hγ_cont.continuousAt.preimage_mem_nhds
          ((Subtype.ext (by simp [γ]) : γ 0 = w₀) ▸ hWopen.mem_nhds hw₀W))
        have ht_pos : 0 < δ / 2 := half_pos hδ_pos
        have ht_mem : δ / 2 ∈ γ ⁻¹' W := hδ_sub (by
          simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith)
        have hpt : (w₀ : Fin n → ℝ) + (δ / 2) • v ∈ P i := (hWsub ht_mem).2
        have htv_span : (δ / 2) • v ∈ vectorSpan ℝ (P i) := by
          simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hpt hw₀_mem
        have h1 := (vectorSpan ℝ (P i)).smul_mem (δ / 2)⁻¹ htv_span
        rwa [inv_smul_smul₀ ht_pos.ne'] at h1
      exact (Submodule.finrank_mono hspan_le).trans (le_csSup hD_bdd ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact finrank_vectorSpan_le_tropPrevarietyDim (hPne i) (hPconv i) (Set.subset_iUnion P i)

/-! ### Tropical degree predicates and extended subadditivity -/

/-- `V` has tropical degree `d` when `tropHilbert V k / k` converges to `d` as `k → ∞`. -/
def HasTropDegree {n : ℕ} (V : Set (Fin n → ℝ)) (d : ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ ↦ (tropHilbert V k : ℝ) / k) Filter.atTop (𝓝 d)

theorem hasTropDegree_def {n : ℕ} (V : Set (Fin n → ℝ)) (d : ℝ) :
    HasTropDegree V d ↔
      Filter.Tendsto (fun k : ℕ ↦ (tropHilbert V k : ℝ) / k) Filter.atTop (𝓝 d) := Iff.rfl

/-- `V` has box tropical degree `d` when `tropHilbertBox V k / k` converges to `d`. -/
def HasTropDegreeBox {n : ℕ} (V : Set (Fin n → ℝ)) (d : ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ ↦ (tropHilbertBox V k : ℝ) / k) Filter.atTop (𝓝 d)

theorem hasTropDegreeBox_def {n : ℕ} (V : Set (Fin n → ℝ)) (d : ℝ) :
    HasTropDegreeBox V d ↔
      Filter.Tendsto (fun k : ℕ ↦ (tropHilbertBox V k : ℝ) / k) Filter.atTop (𝓝 d) := Iff.rfl

/-- The tropical degree of `V`, defined via `Filter.limUnder` of `tropHilbert V k / k`. -/
noncomputable def tropDegreeReal {n : ℕ} (V : Set (Fin n → ℝ)) : ℝ :=
  Filter.limUnder Filter.atTop (fun k : ℕ ↦ (tropHilbert V k : ℝ) / k)

theorem tropDegreeReal_def {n : ℕ} (V : Set (Fin n → ℝ)) :
    tropDegreeReal V =
      Filter.limUnder Filter.atTop (fun k : ℕ ↦ (tropHilbert V k : ℝ) / k) := rfl

theorem tropDegreeReal_eq_of_tendsto {n : ℕ} {V : Set (Fin n → ℝ)} {d : ℝ}
    (h : HasTropDegree V d) : tropDegreeReal V = d := h.limUnder_eq

theorem hasTropDegree_tropDegreeReal {n : ℕ} {V : Set (Fin n → ℝ)}
    (h : ∃ d : ℝ, HasTropDegree V d) : HasTropDegree V (tropDegreeReal V) := tendsto_nhds_limUnder h

/-- The box tropical degree of `V`, defined via `Filter.limUnder` of `tropHilbertBox V k / k`. -/
noncomputable def tropDegreeBoxReal {n : ℕ} (V : Set (Fin n → ℝ)) : ℝ :=
  Filter.limUnder Filter.atTop (fun k : ℕ ↦ (tropHilbertBox V k : ℝ) / k)

theorem tropDegreeBoxReal_def {n : ℕ} (V : Set (Fin n → ℝ)) :
    tropDegreeBoxReal V =
      Filter.limUnder Filter.atTop (fun k : ℕ ↦ (tropHilbertBox V k : ℝ) / k) := rfl

theorem tropDegreeBoxReal_eq_of_tendsto {n : ℕ} {V : Set (Fin n → ℝ)} {d : ℝ}
    (h : HasTropDegreeBox V d) : tropDegreeBoxReal V = d := h.limUnder_eq

theorem hasTropDegreeBox_tropDegreeBoxReal {n : ℕ} {V : Set (Fin n → ℝ)}
    (h : ∃ d : ℝ, HasTropDegreeBox V d) : HasTropDegreeBox V (tropDegreeBoxReal V) :=
  tendsto_nhds_limUnder h

/-- Extended subadditivity for natural-valued sequences with a linear upper bound. -/
theorem exists_tendsto_div_of_supermult_nat (a : ℕ → ℕ)
    (ha_mono : ∀ i j, 1 ≤ i → i ≤ j → a i ≤ a j) (c : ℝ)
    (ha_super : ∀ k r : ℕ, 1 ≤ k → 1 ≤ r → (r : ℝ) * ((a k : ℝ) - c) ≤ (a (k * r) : ℝ))
    (ha_bdd : ∃ C : ℝ, ∀ k ≥ 1, (a k : ℝ) ≤ C * k) :
    ∃ L : ℝ, Filter.Tendsto (fun q : ℕ ↦ (a q : ℝ) / (q : ℝ)) Filter.atTop (𝓝 L) :=
  exists_tendsto_div_of_supermult_bddAbove (fun k ↦ (a k : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
    (fun i j hi hij ↦ Nat.cast_le.mpr (ha_mono i j hi hij)) c ha_super ha_bdd

/-! ### 1D polyhedral decomposition and linear upper bounds -/

/-- Any 1-dimensional min-plus prevariety `V ⊆ ℝ^n` is a nonempty finite union of nonempty
rational-normal polyhedra of affine dimension at most `1`. -/
theorem exists_polyhedral_cover_dim_one {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : IsMinPlusPrevariety V) (hdim : tropPrevarietyDim V = 1) :
    ∃ (c : ℕ) (P : Fin c → Set (Fin n → ℝ)),
      0 < c ∧ V = ⋃ l, P l ∧ (∀ l, (P l).Nonempty) ∧
      (∀ l, TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast n)
        (P l)) ∧
      (∀ l, Module.finrank ℝ (vectorSpan ℝ (P l)) ≤ 1) := by
  classical
  obtain ⟨k, Q, hQ, rfl⟩ := (isMinPlusPrevariety_iff_isRationalNormalPolyhedralUnion V).mp hV
  let I := {i : Fin k // (Q i).Nonempty}
  let c := Fintype.card I; let eqv : Fin c ≃ I := (Fintype.equivFin I).symm
  let P : Fin c → Set (Fin n → ℝ) := fun l ↦ Q (eqv l).1
  have hU_eq : (⋃ i : Fin k, Q i) = ⋃ l : Fin c, P l := by
    ext x; simp only [Set.mem_iUnion, P]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨eqv.symm ⟨i, ⟨x, hi⟩⟩, by simpa using hi⟩, fun ⟨l, hl⟩ ↦ ⟨(eqv l).1, hl⟩⟩
  have hPne : ∀ l, (P l).Nonempty := fun l ↦ (eqv l).2
  have hP : ∀ l, TauCeti.IsRationalNormalPolyhedron
      (TauCeti.Toric.isIntegralLattice_intCast n) (P l) := fun l ↦ hQ (eqv l).1
  have hc_pos : 0 < c := by_contra fun h0 ↦ by
    have hVempty : (⋃ l : Fin c, P l) = ∅ := Set.iUnion_eq_empty.mpr fun l ↦ absurd l.2 (by omega)
    rw [hU_eq, hVempty, tropPrevarietyDim_empty] at hdim; omega
  refine ⟨c, P, hc_pos, hU_eq, hPne, hP, fun l ↦ ?_⟩
  have hdim_cover := tropPrevarietyDim_eq_sSup_cover hU_eq hPne
    (fun l' ↦ (hP l').isClosed) (fun l' ↦ (hP l').convex)
  rw [hdim] at hdim_cover
  have hbdd : BddAbove {Module.finrank ℝ (vectorSpan ℝ (P l')) | l' : Fin c} :=
    ⟨n, by rintro _ ⟨l', rfl⟩
           exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)⟩
  exact (le_csSup hbdd ⟨l, rfl⟩).trans_eq hdim_cover.symm

/-- A nonempty subset `P ⊆ ℝ^n` with `Module.finrank ℝ (vectorSpan ℝ P) = 0` is a singleton. -/
theorem eq_singleton_of_finrank_vectorSpan_eq_zero {n : ℕ} {P : Set (Fin n → ℝ)}
    (hPne : P.Nonempty) (hdim : Module.finrank ℝ (vectorSpan ℝ P) = 0) :
    ∃ x₀ : Fin n → ℝ, P = {x₀} := by
  obtain ⟨x₀, hx₀⟩ := hPne
  have hbot : vectorSpan ℝ P = ⊥ := Submodule.finrank_eq_zero.mp hdim
  refine ⟨x₀, Set.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun x hx ↦ ?_⟩⟩
  have hv := vsub_mem_vectorSpan ℝ hx hx₀
  rwa [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv

/-- Any 1-dimensional nonempty rational-normal polyhedron `P ⊆ ℝ^n` can be parameterized as
`{x₀ + t • wℝ | t ∈ J}` with `w : Fin n → ℤ` nonzero and `J : Set ℝ` nonempty, closed, convex,
and non-singleton. -/
theorem exists_integral_line_param_of_finrank_eq_one {n : ℕ} {P : Set (Fin n → ℝ)}
    (hPne : P.Nonempty)
    (hP : TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast n) P)
    (hdim : Module.finrank ℝ (vectorSpan ℝ P) = 1) :
    ∃ (x₀ : Fin n → ℝ) (w : Fin n → ℤ) (J : Set ℝ),
      x₀ ∈ P ∧ w ≠ 0 ∧ J.Nonempty ∧ IsClosed J ∧ Convex ℝ J ∧
      (∃ t₁ ∈ J, t₁ ≠ 0) ∧ P = {x₀ + t • (fun j ↦ (w j : ℝ)) | t ∈ J} := by
  obtain ⟨x₀, hx₀⟩ := hPne
  obtain ⟨w_fam, hw_ind, hw_span⟩ := exists_integral_basis_vectorSpan ⟨x₀, hx₀⟩ hP
  let i₀ : Fin (Module.finrank ℝ (vectorSpan ℝ P)) := ⟨0, by omega⟩
  let w : Fin n → ℤ := w_fam i₀; let wℝ : Fin n → ℝ := fun j ↦ (w j : ℝ)
  have hw_ne : w ≠ 0 := fun h ↦ hw_ind.ne_zero i₀ (funext fun j ↦ by simp [w, h])
  have hrange : Set.range (fun a j ↦ (w_fam a j : ℝ)) = {wℝ} := by
    ext v; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ by
      have : a = i₀ := Fin.ext (by have := a.2; omega); subst this; exact ha.symm,
      fun hv ↦ ⟨i₀, hv.symm⟩⟩
  have hspan_eq : vectorSpan ℝ P = Submodule.span ℝ {wℝ} := by rw [← hw_span, hrange]
  let J : Set ℝ := {t : ℝ | x₀ + t • wℝ ∈ P}
  have h0J : (0 : ℝ) ∈ J := by simpa [J] using hx₀
  have hJ_cl : IsClosed J :=
    hP.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hJ_conv : Convex ℝ J := hP.convex.affine_preimage
    { toFun := fun t ↦ x₀ + t • wℝ, linear := LinearMap.smulRight LinearMap.id wℝ,
      map_vadd' := fun _ _ ↦ by
        simp only [vadd_eq_add, LinearMap.smulRight_apply, LinearMap.id_apply, add_smul]; abel }
  have hP_eq : P = {x₀ + t • wℝ | t ∈ J} := by
    ext y; simp only [Set.mem_ofPred_eq, J]
    refine ⟨fun hy ↦ ?_, fun ⟨_, htJ, h⟩ ↦ h ▸ htJ⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hspan_eq ▸ vsub_mem_vectorSpan ℝ hy hx₀)
    have hy_eq : x₀ + t • wℝ = y := by rw [vsub_eq_sub] at ht; rw [ht]; abel
    exact ⟨t, by rwa [hy_eq], hy_eq⟩
  have hJ_non_sing : ∃ t₁ ∈ J, t₁ ≠ 0 := by_contra fun h ↦ by
    push Not at h
    have hP_sing : P = {x₀} := by
      ext y; rw [hP_eq]; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨t, htJ, hy⟩ ↦ by rw [← hy, h t htJ, zero_smul, add_zero],
        fun hy ↦ ⟨0, h0J, by simp [hy]⟩⟩
    have h0 : Module.finrank ℝ (vectorSpan ℝ P) = 0 := by simp [hP_sing]
    omega
  exact ⟨x₀, w, J, hx₀, hw_ne, ⟨0, h0J⟩, hJ_cl, hJ_conv, hJ_non_sing, hP_eq⟩

/-- Any point in a closed convex subset `J ⊆ ℝ` strictly between any finite endpoints has an open
neighborhood inside `J`. -/
theorem closed_convex_interior_Ioo {J : Set ℝ} (hJcl : IsClosed J) (hJconv : Convex ℝ J)
    {t : ℝ} (ht : t ∈ J) (hlo : BddBelow J → t ≠ sInf J) (hhi : BddAbove J → t ≠ sSup J) :
    ∃ η > 0, Set.Ioo (t - η) (t + η) ⊆ J := by
  obtain ⟨u, huJ, hut⟩ : ∃ u ∈ J, u < t := by
    by_cases hbb : BddBelow J
    · exact ⟨sInf J, hJcl.csInf_mem ⟨t, ht⟩ hbb, lt_of_le_of_ne (csInf_le hbb ht) (hlo hbb).symm⟩
    · exact not_bddBelow_iff.mp hbb t
  obtain ⟨v, hvJ, htv⟩ : ∃ v ∈ J, t < v := by
    by_cases hba : BddAbove J
    · exact ⟨sSup J, hJcl.csSup_mem ⟨t, ht⟩ hba, lt_of_le_of_ne (le_csSup hba ht) (hhi hba)⟩
    · exact not_bddAbove_iff.mp hba t
  refine ⟨min (t - u) (v - t), lt_min (sub_pos.mpr hut) (sub_pos.mpr htv), fun y hy ↦
    hJconv.ordConnected.out huJ hvJ ⟨by linarith [hy.1, min_le_left (t - u) (v - t)],
      by linarith [hy.2, min_le_right (t - u) (v - t)]⟩⟩

/-- Lower bound for `tropHilbertBox` on a union by each component. -/
theorem tropHilbertBox_le_of_mem_iUnion {n : ℕ} {ι : Type*} (V : ι → Set (Fin n → ℝ)) (l₀ : ι)
    (k : ℕ) : tropHilbertBox (V l₀) k ≤ tropHilbertBox (⋃ l, V l) k :=
  tropHilbertBox_mono_left (Set.subset_iUnion V l₀) k

/-- The box tropical Hilbert function of a finite union is at most the sum of its components. -/
theorem tropHilbertBox_iUnion_le_sum {n : ℕ} {ι : Type*} [Fintype ι] (V : ι → Set (Fin n → ℝ))
    (k : ℕ) : tropHilbertBox (⋃ l, V l) k ≤ ∑ l : ι, tropHilbertBox (V l) k := by
  classical
  obtain ⟨S, hS_sub, hind, hcard⟩ := exists_finset_indep_card_eq_tropHilbertBox (⋃ l, V l) k
  obtain ⟨b, v, hv, _, hcert⟩ := hind
  choose idx hidx using fun s : S ↦ Set.mem_iUnion.mp (hv s)
  let piece : ι → Finset (Fin n → ℕ) :=
    fun l ↦ (Finset.univ.filter fun s : S ↦ idx s = l).image Subtype.val
  have hpiece_le : ∀ l : ι, (piece l).card ≤ tropHilbertBox (V l) k := fun l ↦ by
    refine card_le_tropHilbertBox (fun α hα ↦ by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hα; exact hS_sub s.2) ?_
    change TropIndependentOn (V l) (fun t : piece l ↦ tropMonomial t.1)
    have hmem : ∀ t : piece l, ∃ s : S, s.1 = t.1 ∧ idx s = l := fun t ↦ by
      obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp t.2; exact ⟨s, hst, (Finset.mem_filter.mp hs).2⟩
    let s_of : piece l → S := fun t ↦ Classical.choose (hmem t)
    have hs_eq : ∀ t : piece l, (s_of t).1 = t.1 := fun t ↦ (Classical.choose_spec (hmem t)).1
    have hidx_eq : ∀ t : piece l, idx (s_of t) = l := fun t ↦ (Classical.choose_spec (hmem t)).2
    refine ⟨fun t ↦ b (s_of t), fun t ↦ v (s_of t),
      fun t ↦ by have h := hidx (s_of t); rwa [hidx_eq t] at h,
      fun _ ↦ tropEval_tropMonomial_ne_top _ _, fun t₀ t hne ↦ ?_⟩
    simpa only [hs_eq] using hcert (s_of t₀) (s_of t) fun heq ↦
      hne (Subtype.ext ((hs_eq t).symm.trans ((congrArg Subtype.val heq).trans (hs_eq t₀))))
  have hS_eq : S = Finset.univ.biUnion piece := by
    ext α; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, piece, Finset.mem_image,
      Finset.mem_filter]
    exact ⟨fun hα ↦ ⟨idx ⟨α, hα⟩, ⟨α, hα⟩, rfl, rfl⟩, fun ⟨_, s, _, hs⟩ ↦ hs ▸ s.2⟩
  rw [← hcard, hS_eq]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ ↦ hpiece_le l)

private lemma card_indep_box_le_zero_dim {n : ℕ} {P : Set (Fin n → ℝ)}
    (hPne : P.Nonempty) (hdim : Module.finrank ℝ (vectorSpan ℝ P) = 0)
    {T : Finset (Fin n → ℕ)} (hind : TropMonomialsIndepOn P T) : T.card ≤ 1 := by
  obtain ⟨x₀, rfl⟩ := eq_singleton_of_finrank_vectorSpan_eq_zero hPne hdim
  obtain ⟨b, v, hv, _, hcert⟩ := hind
  refine Finset.card_le_one.mpr fun α hα β hβ ↦ by_contra fun hne ↦ ?_
  have hv1 : v ⟨α, hα⟩ = x₀ := Set.mem_singleton_iff.mp (hv ⟨α, hα⟩)
  have hv2 : v ⟨β, hβ⟩ = x₀ := Set.mem_singleton_iff.mp (hv ⟨β, hβ⟩)
  have h12 := hcert ⟨α, hα⟩ ⟨β, hβ⟩ (fun h ↦ hne (congrArg Subtype.val h).symm)
  have h21 := hcert ⟨β, hβ⟩ ⟨α, hα⟩ (fun h ↦ hne (congrArg Subtype.val h))
  simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe, hv1, hv2] at h12 h21
  linarith

/-- Linear pairing of an exponent tuple `α : Fin n → ℕ` with a parameterized point
`x₀ + t • w`. -/
theorem dot_add_smul_int {n : ℕ} (α : Fin n → ℕ) (x₀ : Fin n → ℝ)
    (w : Fin n → ℤ) (t : ℝ) :
    ∑ j : Fin n, (α j : ℝ) * (x₀ + t • fun k ↦ (w k : ℝ)) j =
      ((∑ j : Fin n, (α j : ℤ) * w j : ℤ) : ℝ) * t + ∑ j : Fin n, (α j : ℝ) * x₀ j := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  push_cast; rw [add_comm]; congr 1; simp_rw [mul_left_comm, ← Finset.mul_sum]; ring

private lemma card_indep_box_le_one_dim {n k : ℕ} {P : Set (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {w : Fin n → ℤ} {J : Set ℝ}
    (hP_eq : P = {x₀ + t • (fun j ↦ (w j : ℝ)) | t ∈ J})
    {T : Finset (Fin n → ℕ)} (hT : T ⊆ monomialBoxDecls n k)
    (hind : TropMonomialsIndepOn P T) :
    T.card ≤ 2 * (∑ j : Fin n, (w j).natAbs) * k + 1 := by
  classical
  let B : ℕ := ∑ j : Fin n, (w j).natAbs
  obtain ⟨b, v, hv, _, hcert⟩ := hind
  let φ : (Fin n → ℕ) → ℤ := fun α ↦ ∑ j : Fin n, (α j : ℤ) * w j
  have hφ_inj : Set.InjOn φ T := fun α hα β hβ heq ↦ by_contra fun hne ↦ by
    obtain ⟨t₁, _, ht₁⟩ := hP_eq ▸ hv ⟨α, hα⟩; obtain ⟨t₂, _, ht₂⟩ := hP_eq ▸ hv ⟨β, hβ⟩
    have h12 := hcert ⟨α, hα⟩ ⟨β, hβ⟩ (fun h ↦ hne (congrArg Subtype.val h).symm)
    have h21 := hcert ⟨β, hβ⟩ ⟨α, hα⟩ (fun h ↦ hne (congrArg Subtype.val h))
    simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe] at h12 h21
    rw [← ht₁, dot_add_smul_int, dot_add_smul_int] at h12
    rw [← ht₂, dot_add_smul_int, dot_add_smul_int] at h21
    have heqr : (φ α : ℝ) = (φ β : ℝ) := by exact_mod_cast heq
    dsimp only [φ] at heqr; rw [heqr] at h12 h21; linarith
  let box : Finset ℤ := Finset.Icc (-((B * k : ℕ) : ℤ)) ((B * k : ℕ) : ℤ)
  have himg_sub : T.image φ ⊆ box := fun z hz ↦ by
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hz; refine Finset.mem_Icc.mpr (abs_le.mp ?_)
    calc |φ α| ≤ ∑ j : Fin n, |(α j : ℤ) * w j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, (α j : ℤ) * ((w j).natAbs : ℤ) := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Int.abs_eq_natAbs]
      _ ≤ ∑ j : Fin n, (k : ℤ) * ((w j).natAbs : ℤ) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right
            (Int.ofNat_le.mpr (mem_monomialBoxDecls.mp (hT hα) j)) (Int.natCast_nonneg _)
      _ = ((B * k : ℕ) : ℤ) := by rw [← Finset.mul_sum]; push_cast [B]; ring
  have hbox_card : box.card = 2 * (B * k) + 1 := by
    rw [Int.card_Icc, show ((B * k : ℕ) : ℤ) + 1 - -((B * k : ℕ) : ℤ) =
      ((2 * (B * k) + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  calc T.card = (T.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
    _ ≤ box.card := Finset.card_le_card himg_sub
    _ = 2 * B * k + 1 := by rw [hbox_card]; ring

/-- Linear upper bound for `tropHilbertBox` of a 1-dimensional min-plus prevariety. -/
theorem exists_linear_upper_bound_tropHilbertBox {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : IsMinPlusPrevariety V) (hdim : tropPrevarietyDim V = 1) :
    ∃ C : ℝ, ∀ k ≥ 1, (tropHilbertBox V k : ℝ) ≤ C * k := by
  classical
  obtain ⟨c, P, _, rfl, hPne, hP, hPdim⟩ := exists_polyhedral_cover_dim_one hV hdim
  have hbound : ∀ l : Fin c, ∃ C_l : ℕ, ∀ k ≥ 1, tropHilbertBox (P l) k ≤ C_l * k := fun l ↦ by
    rcases (by have := hPdim l; omega : Module.finrank ℝ (vectorSpan ℝ (P l)) = 0 ∨
        Module.finrank ℝ (vectorSpan ℝ (P l)) = 1) with hl0 | hl1
    · refine ⟨1, fun k _ ↦ ?_⟩
      obtain ⟨_, _, hT_ind, hcard⟩ := exists_finset_indep_card_eq_tropHilbertBox (P l) k
      exact hcard ▸ (card_indep_box_le_zero_dim (hPne l) hl0 hT_ind).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    · obtain ⟨_, w, _, _, _, _, _, _, _, hP_eq⟩ :=
        exists_integral_line_param_of_finrank_eq_one (hPne l) (hP l) hl1
      refine ⟨2 * (∑ j : Fin n, (w j).natAbs) + 1, fun k hk ↦ ?_⟩
      obtain ⟨_, hT_sub, hT_ind, hcard⟩ := exists_finset_indep_card_eq_tropHilbertBox (P l) k
      have := card_indep_box_le_one_dim hP_eq hT_sub hT_ind; nlinarith
  choose C_fn hC_fn using hbound
  refine ⟨((∑ l : Fin c, C_fn l : ℕ) : ℝ), fun k hk ↦ ?_⟩
  have h_le : tropHilbertBox (⋃ l, P l) k ≤ (∑ l : Fin c, C_fn l) * k := by
    rw [Finset.sum_mul]
    exact (tropHilbertBox_iUnion_le_sum P k).trans (Finset.sum_le_sum fun l _ ↦ hC_fn l k hk)
  exact_mod_cast h_le

/-- Linear upper bound for `tropHilbert` of a 1-dimensional min-plus prevariety. -/
theorem exists_linear_upper_bound_tropHilbert {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : IsMinPlusPrevariety V) (hdim : tropPrevarietyDim V = 1) :
    ∃ C : ℝ, ∀ k ≥ 1, (tropHilbert V k : ℝ) ≤ C * k := by
  obtain ⟨C, hC⟩ := exists_linear_upper_bound_tropHilbertBox hV hdim
  exact ⟨C, fun k hk ↦ (Nat.cast_le.mpr (tropHilbert_le_tropHilbertBox V k)).trans (hC k hk)⟩

/-! ### Lifted polyhedron, edge lemma, and edge combination disjointness -/

/-- The lifted polyhedron `P ⊆ ℝ^n × ℝ` formed as the convex hull of the vertical rays
`{((s_1, ..., s_n), z) | a s ≤ z}` for `s ∈ S`. -/
noncomputable def liftedPolyhedron {n : ℕ} (S : Finset (Fin n → ℕ)) (a : S → ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  convexHull ℝ (⋃ s : S, {p : (Fin n → ℝ) × ℝ | p.1 = (fun j ↦ (s.1 j : ℝ)) ∧ a s ≤ p.2})

theorem liftedPolyhedron_def {n : ℕ} (S : Finset (Fin n → ℕ)) (a : S → ℝ) :
    liftedPolyhedron S a = convexHull ℝ (⋃ s : S, {p : (Fin n → ℝ) × ℝ |
      p.1 = (fun j ↦ (s.1 j : ℝ)) ∧ a s ≤ p.2}) := rfl

private lemma evalLifted_comb {n : ℕ} (v_e : Fin n → ℝ) (u v : ℝ) (x y : (Fin n → ℝ) × ℝ) :
    (∑ j, (u • x + v • y).1 j * v_e j) + (u • x + v • y).2 =
      u * ((∑ j, x.1 j * v_e j) + x.2) + v * ((∑ j, y.1 j * v_e j) + y.2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum]; ring

/-- **Edge lemma.** If `s₁ ≠ s₂` in `S` have a strict two-way tie at `v_e` (`⟨s₁, v_e⟩ + a s₁ =
⟨s₂, v_e⟩ + a s₂ = b < ⟨s, v_e⟩ + a s` for all `s ∉ {s₁, s₂}`), then the segment joining their
lifted points is disjoint from the lifted polyhedron `P'` of `S \ {s₁, s₂}`. -/
theorem adjacent_segment_disjoint_liftedPolyhedron {n : ℕ} (S : Finset (Fin n → ℕ)) (a : S → ℝ)
    {s₁ s₂ : S} (_hne : s₁ ≠ s₂) (v_e : Fin n → ℝ) (b : ℝ)
    (h₁ : (∑ j, (s₁.1 j : ℝ) * v_e j) + a s₁ = b)
    (h₂ : (∑ j, (s₂.1 j : ℝ) * v_e j) + a s₂ = b)
    (hstrict : ∀ s : S, s ≠ s₁ → s ≠ s₂ → b < (∑ j, (s.1 j : ℝ) * v_e j) + a s) :
    let S' : Finset (Fin n → ℕ) := (S.erase s₁.1).erase s₂.1
    let a' : S' → ℝ := fun s ↦ a ⟨s.1, Finset.erase_subset _ _ (Finset.erase_subset _ _ s.2)⟩
    Disjoint (segment ℝ ((fun j ↦ (s₁.1 j : ℝ)), a s₁) ((fun j ↦ (s₂.1 j : ℝ)), a s₂))
      (liftedPolyhedron S' a') := by
  intro S' a'
  let φ := fun p : (Fin n → ℝ) × ℝ ↦ (∑ j, p.1 j * v_e j) + p.2
  have hseg_eq : ∀ p ∈ segment ℝ ((fun j ↦ (s₁.1 j : ℝ)), a s₁)
      ((fun j ↦ (s₂.1 j : ℝ)), a s₂), φ p = b := by
    rintro p ⟨u, v, _, _, huv, rfl⟩
    change (∑ j, (u • ((fun j ↦ (s₁.1 j : ℝ)), a s₁) +
      v • ((fun j ↦ (s₂.1 j : ℝ)), a s₂)).1 j * v_e j) + _ = b
    rw [evalLifted_comb, show (∑ j, (s₁.1 j : ℝ) * v_e j) + a s₁ = b from h₁,
      show (∑ j, (s₂.1 j : ℝ) * v_e j) + a s₂ = b from h₂, ← add_mul, huv, one_mul]
  have hconv : Convex ℝ {q : (Fin n → ℝ) × ℝ | b < φ q} := by
    rintro x hx y hy u v hu hv huv
    change b < (∑ j, x.1 j * v_e j) + x.2 at hx
    change b < (∑ j, y.1 j * v_e j) + y.2 at hy
    change b < (∑ j, (u • x + v • y).1 j * v_e j) + (u • x + v • y).2
    rw [evalLifted_comb]
    rcases eq_or_lt_of_le hu with rfl | hup
    · have : v = 1 := by linarith
      subst this; simpa using hy
    · have : b = u * b + v * b := by rw [← add_mul, huv, one_mul]
      nlinarith [mul_lt_mul_of_pos_left hx hup, mul_le_mul_of_nonneg_left (le_of_lt hy) hv]
  have hP'_gt : ∀ p ∈ liftedPolyhedron S' a', b < φ p := fun p hp ↦
    convexHull_min (fun q hq ↦ by
      obtain ⟨s, hq_eq, _⟩ := Set.mem_iUnion.mp hq
      let sS : S := ⟨s.1, Finset.erase_subset _ _ (Finset.erase_subset _ _ s.2)⟩
      have hs1 : sS ≠ s₁ := fun h ↦
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase s.2) (congrArg Subtype.val h)
      have hs2 : sS ≠ s₂ := fun h ↦ Finset.ne_of_mem_erase s.2 (congrArg Subtype.val h)
      change b < (∑ j, q.1 j * v_e j) + q.2; rw [hq_eq]; linarith [hstrict sS hs1 hs2])
      hconv (liftedPolyhedron_def S' a' ▸ hp)
  exact Set.disjoint_left.mpr fun p hp1 hp2 ↦ (hseg_eq p hp1).not_gt (hP'_gt p hp2)

/-- The segment joining two adjacent vertices `s₁, s₂` is an exposed face of `liftedPolyhedron S a`
supported by the hyperplane `∑ j, x j * v_e j + z = b`. -/
theorem adjacent_segment_exposed_face_liftedPolyhedron {n : ℕ} (S : Finset (Fin n → ℕ))
    (a : S → ℝ) {s₁ s₂ : S} (v_e : Fin n → ℝ) (b : ℝ)
    (h₁ : (∑ j, (s₁.1 j : ℝ) * v_e j) + a s₁ = b)
    (h₂ : (∑ j, (s₂.1 j : ℝ) * v_e j) + a s₂ = b)
    (hstrict : ∀ s : S, s ≠ s₁ → s ≠ s₂ → b < (∑ j, (s.1 j : ℝ) * v_e j) + a s) :
    let φ := fun p : (Fin n → ℝ) × ℝ ↦ (∑ j, p.1 j * v_e j) + p.2
    (∀ p ∈ liftedPolyhedron S a, b ≤ φ p) ∧
    liftedPolyhedron S a ∩ {p | φ p ≤ b} =
      segment ℝ ((fun j ↦ (s₁.1 j : ℝ)), a s₁) ((fun j ↦ (s₂.1 j : ℝ)), a s₂) := by
  intro φ
  let p₁ : (Fin n → ℝ) × ℝ := ((fun j ↦ (s₁.1 j : ℝ)), a s₁)
  let p₂ : (Fin n → ℝ) × ℝ := ((fun j ↦ (s₂.1 j : ℝ)), a s₂)
  let Q : Set ((Fin n → ℝ) × ℝ) := {p | b ≤ φ p ∧ (φ p = b → p ∈ segment ℝ p₁ p₂)}
  have hQ_conv : Convex ℝ Q := by
    rintro x ⟨hx_le, hx_eq⟩ y ⟨hy_le, hy_eq⟩ u v hu hv huv
    have hφ_comb : φ (u • x + v • y) = u * φ x + v * φ y := evalLifted_comb v_e u v x y
    have hbv : b = u * b + v * b := by rw [← add_mul, huv, one_mul]
    refine ⟨by rw [hφ_comb]; nlinarith [mul_le_mul_of_nonneg_left hx_le hu,
      mul_le_mul_of_nonneg_left hy_le hv], fun hcomb ↦ ?_⟩
    rw [hφ_comb] at hcomb
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have : v = 1 := by linarith
      subst this; simpa using hy_eq (by linarith)
    · rcases eq_or_lt_of_le hv with rfl | hv_pos
      · have : u = 1 := by linarith
        subst this; simpa using hx_eq (by linarith)
      · have h1 : 0 ≤ u * (φ x - b) := mul_nonneg hu (sub_nonneg.mpr hx_le)
        have h2 : 0 ≤ v * (φ y - b) := mul_nonneg hv (sub_nonneg.mpr hy_le)
        have hx0 : φ x = b :=
          sub_eq_zero.mp ((mul_eq_zero.mp (by nlinarith)).resolve_left hu_pos.ne')
        have hy0 : φ y = b :=
          sub_eq_zero.mp ((mul_eq_zero.mp (by nlinarith)).resolve_left hv_pos.ne')
        exact convex_segment p₁ p₂ (hx_eq hx0) (hy_eq hy0) hu hv huv
  have hgen_sub : (⋃ s : S, {p : (Fin n → ℝ) × ℝ | p.1 = (fun j ↦ (s.1 j : ℝ)) ∧ a s ≤ p.2}) ⊆
      Q := fun q hq ↦ by
    obtain ⟨s, hq1, hq2⟩ := Set.mem_iUnion.mp hq
    have hqs : φ q = (∑ j, (s.1 j : ℝ) * v_e j) + q.2 := by simp [φ, hq1]
    rcases eq_or_ne s s₁ with rfl | hs1
    · exact ⟨by linarith, fun hqb ↦ by
        have hq : q = p₁ := Prod.ext hq1 (by dsimp only [φ] at hqb; linarith)
        rw [hq]; exact left_mem_segment ℝ p₁ p₂⟩
    · rcases eq_or_ne s s₂ with rfl | hs2
      · exact ⟨by linarith, fun hqb ↦ by
          have hq : q = p₂ := Prod.ext hq1 (by dsimp only [φ] at hqb; linarith)
          rw [hq]; exact right_mem_segment ℝ p₁ p₂⟩
      · have := hstrict s hs1 hs2; exact ⟨by linarith, fun _ ↦ False.elim (by linarith)⟩
  have hPQ : liftedPolyhedron S a ⊆ Q := convexHull_min hgen_sub hQ_conv
  refine ⟨fun p hp ↦ (hPQ hp).1, ?_⟩
  ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hp, hple⟩ ↦ (hPQ hp).2 (le_antisymm hple (hPQ hp).1), fun hp_seg ↦ ?_⟩
  have hp₁ : p₁ ∈ liftedPolyhedron S a :=
    subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨s₁, rfl, le_rfl⟩)
  have hp₂ : p₂ ∈ liftedPolyhedron S a :=
    subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨s₂, rfl, le_rfl⟩)
  refine ⟨(convex_convexHull ℝ _).segment_subset hp₁ hp₂ hp_seg, ?_⟩
  obtain ⟨u, v, _, _, huv, rfl⟩ := hp_seg
  change (∑ j, (u • p₁ + v • p₂).1 j * v_e j) + (u • p₁ + v • p₂).2 ≤ b
  rw [evalLifted_comb v_e u v p₁ p₂, show (∑ j, p₁.1 j * v_e j) + p₁.2 = b from h₁,
    show (∑ j, p₂.1 j * v_e j) + p₂.2 = b from h₂, ← add_mul, huv, one_mul]

private lemma strict_convex_comb_lt_of_witness {n r : ℕ} (S : Finset (Fin n → ℕ)) (a : S → ℝ)
    {s₁ s₂ t₁ t₂ : S} (v_e : Fin n → ℝ) (b : ℝ)
    (h₁ : (∑ j, (s₁.1 j : ℝ) * v_e j) + a s₁ = b)
    (h₂ : (∑ j, (s₂.1 j : ℝ) * v_e j) + a s₂ = b)
    (he_strict : ∀ s : S, s ≠ s₁ → s ≠ s₂ → b < (∑ j, (s.1 j : ℝ) * v_e j) + a s)
    {p p' : ℕ} (_hp : p ≤ r) (hp' : p' ≤ r)
    (ht_out : (0 < r - p' ∧ t₁ ≠ s₁ ∧ t₁ ≠ s₂) ∨ (0 < p' ∧ t₂ ≠ s₁ ∧ t₂ ≠ s₂))
    (hdot : ((r : ℝ) - p) * ∑ j, (s₁.1 j : ℝ) * v_e j + (p : ℝ) * ∑ j, (s₂.1 j : ℝ) * v_e j =
      ((r : ℝ) - p') * ∑ j, (t₁.1 j : ℝ) * v_e j + (p' : ℝ) * ∑ j, (t₂.1 j : ℝ) * v_e j) :
    ((r : ℝ) - p) * a s₁ + (p : ℝ) * a s₂ < ((r : ℝ) - p') * a t₁ + (p' : ℝ) * a t₂ := by
  have hle_any : ∀ t : S, b ≤ (∑ j, (t.1 j : ℝ) * v_e j) + a t := fun t ↦ by
    by_cases h1 : t = s₁
    · rw [h1, h₁]
    · by_cases h2 : t = s₂
      · rw [h2, h₂]
      · exact (he_strict t h1 h2).le
  have hpr_nn : (0 : ℝ) ≤ (r : ℝ) - p' := sub_nonneg.mpr (Nat.cast_le.mpr hp')
  have hp'_nn : (0 : ℝ) ≤ (p' : ℝ) := Nat.cast_nonneg _
  have hsum_gt : (r : ℝ) * b <
      ((r : ℝ) - p') * ((∑ j, (t₁.1 j : ℝ) * v_e j) + a t₁) +
        (p' : ℝ) * ((∑ j, (t₂.1 j : ℝ) * v_e j) + a t₂) := by
    rw [show (r : ℝ) * b = ((r : ℝ) - p') * b + (p' : ℝ) * b by ring]
    rcases ht_out with ⟨hpos, ht11, ht12⟩ | ⟨hpos, ht21, ht22⟩
    · exact add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (he_strict t₁ ht11 ht12) (sub_pos.mpr (Nat.cast_lt.mpr (by omega))))
        (mul_le_mul_of_nonneg_left (hle_any t₂) hp'_nn)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hle_any t₁) hpr_nn)
        (mul_lt_mul_of_pos_left (he_strict t₂ ht21 ht22) (Nat.cast_pos.mpr hpos))
  have hlhs_eq : (r : ℝ) * b =
      ((r : ℝ) - p) * ((∑ j, (s₁.1 j : ℝ) * v_e j) + a s₁) +
        (p : ℝ) * ((∑ j, (s₂.1 j : ℝ) * v_e j) + a s₂) := by rw [h₁, h₂]; ring
  linarith

/-- Distinct adjacent pairs have disjoint open lattice convex combinations `(r - p) α + p β`
(`1 ≤ p ≤ r - 1`), and none coincides with `r • γ` for `γ ∈ S`. -/
theorem disjoint_open_combos_of_strict_witnesses {n r : ℕ} (hr : 1 ≤ r)
    (S : Finset (Fin n → ℕ)) (a : S → ℝ) (v : S → Fin n → ℝ)
    (hstrict : ∀ s₀ s : S, s ≠ s₀ →
      (∑ j, (s₀.1 j : ℝ) * v s₀ j) + a s₀ < (∑ j, (s.1 j : ℝ) * v s₀ j) + a s) :
    (∀ {s₁ s₂ u : S}, s₁ ≠ s₂ → ∀ (v_e : Fin n → ℝ) (b : ℝ),
      (∑ j, (s₁.1 j : ℝ) * v_e j) + a s₁ = b →
      (∑ j, (s₂.1 j : ℝ) * v_e j) + a s₂ = b →
      (∀ s : S, s ≠ s₁ → s ≠ s₂ → b < (∑ j, (s.1 j : ℝ) * v_e j) + a s) →
      ∀ {p : ℕ}, 1 ≤ p → p ≤ r - 1 →
      (fun j ↦ (r - p) * s₁.1 j + p * s₂.1 j) ≠ (fun j ↦ r * u.1 j)) ∧
    (∀ {s₁ s₂ t₁ t₂ : S}, s₁ ≠ s₂ → t₁ ≠ t₂ →
      ∀ (v_e v_e' : Fin n → ℝ) (b b' : ℝ),
      (∑ j, (s₁.1 j : ℝ) * v_e j) + a s₁ = b →
      (∑ j, (s₂.1 j : ℝ) * v_e j) + a s₂ = b →
      (∀ s : S, s ≠ s₁ → s ≠ s₂ → b < (∑ j, (s.1 j : ℝ) * v_e j) + a s) →
      (∑ j, (t₁.1 j : ℝ) * v_e' j) + a t₁ = b' →
      (∑ j, (t₂.1 j : ℝ) * v_e' j) + a t₂ = b' →
      (∀ s : S, s ≠ t₁ → s ≠ t₂ → b' < (∑ j, (s.1 j : ℝ) * v_e' j) + a s) →
      ∀ {p p' : ℕ}, 1 ≤ p → p ≤ r - 1 → 1 ≤ p' → p' ≤ r - 1 →
      (fun j ↦ (r - p) * s₁.1 j + p * s₂.1 j) = (fun j ↦ (r - p') * t₁.1 j + p' * t₂.1 j) →
      ({s₁.1, s₂.1} : Finset (Fin n → ℕ)) = {t₁.1, t₂.1} ∧
        (s₁ = t₁ → s₂ = t₂ → p = p') ∧ (s₁ = t₂ → s₂ = t₁ → p + p' = r)) := by
  have hcast_eq : ∀ {α β : Fin n → ℕ} {p : ℕ} (hp : p ≤ r) (x : Fin n → ℝ),
      (∑ j : Fin n, (((r - p) * α j + p * β j : ℕ) : ℝ) * x j) =
        ((r : ℝ) - p) * ∑ j, (α j : ℝ) * x j + (p : ℝ) * ∑ j, (β j : ℝ) * x j := fun hp x ↦ by
    push_cast [Nat.cast_sub hp]
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  constructor
  · intro s₁ s₂ u hs v_e b h₁ h₂ he_strict p hp1 hpr heq
    have hp_le : p ≤ r := by omega
    rcases eq_or_ne u s₁ with rfl | hu1
    · apply hs; ext j
      have hsplit : (r - p) * u.1 j + p * s₂.1 j = (r - p) * u.1 j + p * u.1 j := by
        rw [congrFun heq j, ← Nat.add_mul, Nat.sub_add_cancel hp_le]
      exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel hsplit)).symm
    · rcases eq_or_ne u s₂ with rfl | hu2
      · apply hs; ext j
        have hsplit : (r - p) * s₁.1 j + p * u.1 j = (r - p) * u.1 j + p * u.1 j := by
          rw [congrFun heq j, ← Nat.add_mul, Nat.sub_add_cancel hp_le]
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r - p) (Nat.add_right_cancel hsplit)
      · have hdot_u : ∀ x : Fin n → ℝ,
            ((r : ℝ) - p) * ∑ j, (s₁.1 j : ℝ) * x j + (p : ℝ) * ∑ j, (s₂.1 j : ℝ) * x j =
              ((r : ℝ) - ((0 : ℕ) : ℝ)) * ∑ j, (u.1 j : ℝ) * x j +
                ((0 : ℕ) : ℝ) * ∑ j, (u.1 j : ℝ) * x j := fun x ↦ by
          rw [← hcast_eq hp_le x, Nat.cast_zero, sub_zero, zero_mul, add_zero]
          have : ∑ j : Fin n, (((r - p) * s₁.1 j + p * s₂.1 j : ℕ) : ℝ) * x j =
              ∑ j : Fin n, ((r * u.1 j : ℕ) : ℝ) * x j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [congrFun heq j]
          rw [this]; push_cast; simp_rw [mul_assoc, ← Finset.mul_sum]
        have hlt1 := strict_convex_comb_lt_of_witness S a (t₁ := u) (t₂ := u) v_e b h₁ h₂
          he_strict (p := p) (p' := 0) hp_le (Nat.zero_le r)
          (Or.inl ⟨by omega, hu1, hu2⟩) (hdot_u v_e)
        have hlt2 := strict_convex_comb_lt_of_witness S a (s₁ := u) (s₂ := u)
          (t₁ := s₁) (t₂ := s₂) (v u) ((∑ j, (u.1 j : ℝ) * v u j) + a u)
          rfl rfl (fun s _ hs2 ↦ hstrict u s hs2) (p := 0) (p' := p) (Nat.zero_le r) hp_le
          (Or.inl ⟨by omega, hu1.symm, hu1.symm⟩) (by simpa using (hdot_u (v u)).symm)
        linarith [hlt1, hlt2]
  · intro s₁ s₂ t₁ t₂ hs ht v_e v_e' b b' h₁ h₂ he_strict h₁' h₂' he_strict'
      p p' hp1 hpr hp'1 hp'r heq
    have hp_le : p ≤ r := by omega
    have hp'_le : p' ≤ r := by omega
    have hset_eq : ({s₁.1, s₂.1} : Finset (Fin n → ℕ)) = {t₁.1, t₂.1} := by
      have hdot : ∀ x : Fin n → ℝ,
          ((r : ℝ) - p) * ∑ j, (s₁.1 j : ℝ) * x j + (p : ℝ) * ∑ j, (s₂.1 j : ℝ) * x j =
            ((r : ℝ) - p') * ∑ j, (t₁.1 j : ℝ) * x j + (p' : ℝ) * ∑ j, (t₂.1 j : ℝ) * x j :=
        fun x ↦ by
          rw [← hcast_eq hp_le x, ← hcast_eq hp'_le x]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [congrFun heq j]
      by_contra hne_set
      have hout : ∀ {a₁ a₂ b₁ b₂ : S}, a₁ ≠ a₂ → b₁ ≠ b₂ →
          ({a₁.1, a₂.1} : Finset (Fin n → ℕ)) ≠ {b₁.1, b₂.1} →
          (b₁ ≠ a₁ ∧ b₁ ≠ a₂) ∨ (b₂ ≠ a₁ ∧ b₂ ≠ a₂) := fun {a₁ a₂ b₁ b₂} ha hb hne ↦ by
        have hnsub : ¬ (({b₁.1, b₂.1} : Finset (Fin n → ℕ)) ⊆ {a₁.1, a₂.1}) := fun hsub ↦
          hne (Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_pair (fun h ↦ ha (Subtype.ext h)),
              Finset.card_pair (fun h ↦ hb (Subtype.ext h))])).symm
        rw [Finset.subset_iff] at hnsub; push Not at hnsub
        obtain ⟨z, hz1, hz2⟩ := hnsub
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl
        · exact Or.inl ⟨fun h ↦ hz2 (Or.inl (congrArg Subtype.val h)),
            fun h ↦ hz2 (Or.inr (congrArg Subtype.val h))⟩
        · exact Or.inr ⟨fun h ↦ hz2 (Or.inl (congrArg Subtype.val h)),
            fun h ↦ hz2 (Or.inr (congrArg Subtype.val h))⟩
      have hlt1 := strict_convex_comb_lt_of_witness S a v_e b h₁ h₂ he_strict hp_le hp'_le
        ((hout hs ht hne_set).elim (fun h ↦ Or.inl ⟨by omega, h⟩) (fun h ↦ Or.inr ⟨by omega, h⟩))
        (hdot v_e)
      have hlt2 := strict_convex_comb_lt_of_witness S a v_e' b' h₁' h₂' he_strict' hp'_le hp_le
        ((hout ht hs (Ne.symm hne_set)).elim (fun h ↦ Or.inl ⟨by omega, h⟩)
          (fun h ↦ Or.inr ⟨by omega, h⟩)) (hdot v_e').symm
      linarith
    have hdiff_j : ∃ j, s₁.1 j ≠ s₂.1 j := by_contra fun h ↦ by
      push Not at h; exact hs (Subtype.ext (funext h))
    refine ⟨hset_eq, ?_, ?_⟩
    · rintro rfl rfl; obtain ⟨j, hj⟩ := hdiff_j
      have heqj := congrFun heq j; zify [hp_le, hp'_le] at heqj
      have hmul : ((p : ℤ) - p') * ((s₂.1 j : ℤ) - s₁.1 j) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · omega
      · exact False.elim (hj (by omega))
    · rintro rfl rfl; obtain ⟨j, hj⟩ := hdiff_j
      have heqj := congrFun heq j; zify [hp_le, hp'_le] at heqj
      have hmul : ((p : ℤ) + p' - r) * ((s₂.1 j : ℤ) - s₁.1 j) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · omega
      · exact False.elim (hj (by omega))

/-! ### Active-edge graph and connected components bound -/

/-- The active-edge graph on `S` induced by a polyhedral cover `P` and weights `a`: two distinct
exponents `s₁ ≠ s₂` are adjacent when some `v ∈ P l` realizes a strict two-way tie between `s₁`
and `s₂` strictly below all other elements of `S`. -/
def activeEdgeGraph {n c : ℕ} (P : Fin c → Set (Fin n → ℝ)) (S : Finset (Fin n → ℕ))
    (a : S → ℝ) : SimpleGraph S where
  Adj s₁ s₂ := s₁ ≠ s₂ ∧ ∃ (l : Fin c) (v : Fin n → ℝ), v ∈ P l ∧
    (∑ j, (s₁.1 j : ℝ) * v j) + a s₁ = (∑ j, (s₂.1 j : ℝ) * v j) + a s₂ ∧
    ∀ s : S, s ≠ s₁ → s ≠ s₂ →
      (∑ j, (s₁.1 j : ℝ) * v j) + a s₁ < (∑ j, (s.1 j : ℝ) * v j) + a s
  symm := ⟨fun _ _ h ↦ by
    obtain ⟨l, v, hv, heq, hs⟩ := h.2
    exact ⟨h.1.symm, l, v, hv, heq.symm, fun s h1 h2 ↦ heq ▸ hs s h2 h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `activeEdgeGraph`. -/
theorem activeEdgeGraph_adj_iff {n c : ℕ} (P : Fin c → Set (Fin n → ℝ))
    (S : Finset (Fin n → ℕ)) (a : S → ℝ) {s₁ s₂ : S} :
    (activeEdgeGraph P S a).Adj s₁ s₂ ↔
      s₁ ≠ s₂ ∧ ∃ (l : Fin c) (v : Fin n → ℝ), v ∈ P l ∧
        (∑ j, (s₁.1 j : ℝ) * v j) + a s₁ = (∑ j, (s₂.1 j : ℝ) * v j) + a s₂ ∧
        ∀ s : S, s ≠ s₁ → s ≠ s₂ →
          (∑ j, (s₁.1 j : ℝ) * v j) + a s₁ < (∑ j, (s.1 j : ℝ) * v j) + a s := Iff.rfl

/-- For any finite simple graph `G`, `Fintype.card V ≤ G.edgeFinset.card + #ConnectedComponents`. -/
theorem card_le_edgeFinset_add_card_connectedComponent {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤ G.edgeFinset.card + Fintype.card G.ConnectedComponent := by
  obtain ⟨F, hFle, hFacyc, hFreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hcc_eq : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent :=
    Nat.card_congr ⟨Quot.lift G.connectedComponentMk fun _ _ h ↦
        SimpleGraph.ConnectedComponent.sound (hFreach ▸ h),
      Quot.lift F.connectedComponentMk fun _ _ h ↦
        SimpleGraph.ConnectedComponent.sound (hFreach.symm ▸ h),
      Quot.ind (fun _ ↦ rfl), Quot.ind (fun _ ↦ rfl)⟩
  have hF_le_G : F.edgeSet.ncard ≤ G.edgeFinset.card := by
    have h1 := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFle) (Set.toFinite _)
    have hG_eq : (G.edgeFinset : Set (Sym2 V)) = G.edgeSet := SimpleGraph.coe_edgeFinset G
    rwa [← hG_eq, Set.ncard_coe_finset] at h1
  have hF_eq := hFacyc.ncard_edgeSet_add_card_connectedComponent
  rw [hcc_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hF_eq
  calc Fintype.card V = F.edgeSet.ncard + Fintype.card G.ConnectedComponent := hF_eq.symm
    _ ≤ G.edgeFinset.card + Fintype.card G.ConnectedComponent := Nat.add_le_add_right hF_le_G _

private lemma reachable_on_one_dim_piece {n c : ℕ} (P : Fin c → Set (Fin n → ℝ))
    (S : Finset (Fin n → ℕ)) (a : S → ℝ) (l : Fin c)
    {x₀ : Fin n → ℝ} {w : Fin n → ℤ} {J : Set ℝ} (_hJcl : IsClosed J) (hJconv : Convex ℝ J)
    (hP_eq : P l = {x₀ + t • (fun j ↦ (w j : ℝ)) | t ∈ J})
    (hno3 : ∀ s₁ s₂ s₃ : S, s₁ ≠ s₂ → s₂ ≠ s₃ → s₁ ≠ s₃ → ∀ v ∈ P l,
      ¬ ((∑ j, (s₁.1 j : ℝ) * v j) + a s₁ = (∑ j, (s₂.1 j : ℝ) * v j) + a s₂ ∧
         (∑ j, (s₁.1 j : ℝ) * v j) + a s₁ = (∑ j, (s₃.1 j : ℝ) * v j) + a s₃))
    {s_a s_b : S} {t_a t_b : ℝ} (hta : t_a ∈ J) (htb : t_b ∈ J)
    (hmin_a : ∀ s : S, (∑ j, (s_a.1 j : ℝ) * (x₀ + t_a • fun k ↦ (w k : ℝ)) j) + a s_a ≤
      (∑ j, (s.1 j : ℝ) * (x₀ + t_a • fun k ↦ (w k : ℝ)) j) + a s)
    (hmin_b : ∀ s : S, (∑ j, (s_b.1 j : ℝ) * (x₀ + t_b • fun k ↦ (w k : ℝ)) j) + a s_b ≤
      (∑ j, (s.1 j : ℝ) * (x₀ + t_b • fun k ↦ (w k : ℝ)) j) + a s) :
    (activeEdgeGraph P S a).Reachable s_a s_b := by
  classical
  wlog htab : t_a ≤ t_b generalizing s_a s_b t_a t_b
  · exact (this htb hta hmin_b hmin_a (le_of_not_ge htab)).symm
  let G := activeEdgeGraph P S a; let wℝ : Fin n → ℝ := fun k ↦ (w k : ℝ)
  let val : S → ℝ → ℝ := fun s t ↦ (∑ j, (s.1 j : ℝ) * (x₀ + t • wℝ) j) + a s
  have hval_cont : ∀ s : S, Continuous (val s) := fun s ↦ by
    have : val s = fun t ↦ ((∑ j, (s.1 j : ℤ) * w j : ℤ) : ℝ) * t +
        (∑ j, (s.1 j : ℝ) * x₀ j + a s) := funext fun t ↦ by
      simp only [val, wℝ, dot_add_smul_int]; ring
    rw [this]; fun_prop
  let I : S → Set ℝ := fun s ↦ Set.Icc t_a t_b ∩ ⋂ s' : S, {t | val s t ≤ val s' t}
  have hI_mem : ∀ {s : S} {t : ℝ}, t ∈ I s ↔ t ∈ Set.Icc t_a t_b ∧ ∀ s' : S, val s t ≤ val s' t :=
    fun {_ _} ↦ by simp [I]
  have hI_cl : ∀ s : S, IsClosed (I s) := fun s ↦
    isClosed_Icc.inter (isClosed_iInter fun s' ↦ isClosed_le (hval_cont s) (hval_cont s'))
  let A := ⋃ s ∈ Finset.univ.filter (fun s : S ↦ G.Reachable s_a s), I s
  let B := ⋃ s ∈ Finset.univ.filter (fun s : S ↦ ¬ G.Reachable s_a s), I s
  have hA_cl : IsClosed A := (Finset.finite_toSet _).isClosed_biUnion fun s _ ↦ hI_cl s
  have hB_cl : IsClosed B := (Finset.finite_toSet _).isClosed_biUnion fun s _ ↦ hI_cl s
  have hadj_of_tie : ∀ {s₁ s₂ : S} {t : ℝ}, t ∈ Set.Icc t_a t_b → s₁ ≠ s₂ →
      t ∈ I s₁ → t ∈ I s₂ → G.Adj s₁ s₂ := fun {s₁ s₂ t} ht hne ht1 ht2 ↦ by
    have hpt : x₀ + t • wℝ ∈ P l := by
      rw [hP_eq]; exact ⟨t, hJconv.ordConnected.out hta htb ht, rfl⟩
    have h1 := (hI_mem.mp ht1).2
    have heq12 : val s₁ t = val s₂ t := le_antisymm (h1 s₂) ((hI_mem.mp ht2).2 s₁)
    exact ⟨hne, l, x₀ + t • wℝ, hpt, heq12, fun s hs1 hs2 ↦ lt_of_le_of_ne (h1 s) fun hle ↦
      hno3 s₁ s₂ s hne hs2.symm hs1.symm _ hpt ⟨heq12, hle⟩⟩
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun t htA htB ↦ by
    obtain ⟨s₁, hs₁, ht1⟩ := Set.mem_iUnion₂.mp htA; obtain ⟨s₂, hs₂, ht2⟩ := Set.mem_iUnion₂.mp htB
    have hr1 : G.Reachable s_a s₁ := (Finset.mem_filter.mp hs₁).2
    have hr2 : ¬ G.Reachable s_a s₂ := (Finset.mem_filter.mp hs₂).2
    have hne : s₁ ≠ s₂ := fun h ↦ hr2 (h ▸ hr1)
    exact hr2 (hr1.trans (hadj_of_tie (hI_mem.mp ht1).1 hne ht1 ht2).reachable)
  have hcov : Set.Icc t_a t_b ⊆ A ∪ B := fun t ht ↦ by
    obtain ⟨s, _, hmin⟩ :=
      Finset.univ.exists_min_image (fun s : S ↦ val s t) ⟨s_a, Finset.mem_univ _⟩
    have hts : t ∈ I s := hI_mem.mpr ⟨ht, fun s' ↦ hmin s' (Finset.mem_univ _)⟩
    by_cases hr : G.Reachable s_a s
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hts⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hts⟩)
  have hAne : (Set.Icc t_a t_b ∩ A).Nonempty := ⟨t_a, ⟨le_rfl, htab⟩,
    Set.mem_iUnion₂.mpr ⟨s_a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl s_a⟩,
      hI_mem.mpr ⟨⟨le_rfl, htab⟩, hmin_a⟩⟩⟩
  have htb_in_A : t_b ∈ A := by_contra fun htbA ↦ by
    obtain ⟨t, htIcc, htBc, htAc⟩ := isPreconnected_Icc Bᶜ Aᶜ hB_cl.isOpen_compl hA_cl.isOpen_compl
      (fun t _ ↦ by
        by_cases htB : t ∈ B
        · exact Or.inr fun htA ↦ Set.disjoint_left.mp hdisj htA htB
        · exact Or.inl htB)
      (by
        obtain ⟨t, ht1, htA⟩ := hAne
        exact ⟨t, ht1, fun htB ↦ Set.disjoint_left.mp hdisj htA htB⟩)
      ⟨t_b, ⟨htab, le_rfl⟩, htbA⟩
    exact (hcov htIcc).elim htAc htBc
  obtain ⟨s', hs', ht_b⟩ := Set.mem_iUnion₂.mp htb_in_A
  have hrs' : G.Reachable s_a s' := (Finset.mem_filter.mp hs').2
  rcases eq_or_ne s' s_b with rfl | hne
  · exact hrs'
  · exact hrs'.trans
      (hadj_of_tie ⟨htab, le_rfl⟩ hne ht_b (hI_mem.mpr ⟨⟨htab, le_rfl⟩, hmin_b⟩)).reachable

/-- **Connectedness bound.** Under strict independence at `v : S → ⋃ l, P l` with no 3-term ties
on any `P l`, `activeEdgeGraph P S a` has at most `c` connected components and
`S.card ≤ edgeFinset.card + c`. -/
theorem connectedComponents_activeEdgeGraph_le {n c : ℕ} (P : Fin c → Set (Fin n → ℝ))
    (S : Finset (Fin n → ℕ)) (a : S → ℝ) (v : S → Fin n → ℝ)
    (hv : ∀ s : S, ∃ l : Fin c, v s ∈ P l)
    (hstrict : ∀ s₀ s : S, s ≠ s₀ →
      (∑ j, (s₀.1 j : ℝ) * v s₀ j) + a s₀ < (∑ j, (s.1 j : ℝ) * v s₀ j) + a s)
    (hP_cov : ∀ l : Fin c, (∃ p : Fin n → ℝ, P l = {p}) ∨
      ∃ (x₀ : Fin n → ℝ) (w : Fin n → ℤ) (J : Set ℝ),
        IsClosed J ∧ Convex ℝ J ∧ P l = {x₀ + t • (fun j ↦ (w j : ℝ)) | t ∈ J})
    (hno3 : ∀ l : Fin c, ∀ s₁ s₂ s₃ : S, s₁ ≠ s₂ → s₂ ≠ s₃ → s₁ ≠ s₃ → ∀ x ∈ P l,
      ¬ ((∑ j, (s₁.1 j : ℝ) * x j) + a s₁ = (∑ j, (s₂.1 j : ℝ) * x j) + a s₂ ∧
         (∑ j, (s₁.1 j : ℝ) * x j) + a s₁ = (∑ j, (s₃.1 j : ℝ) * x j) + a s₃)) :
    let _ := Classical.propDecidable
    Fintype.card (activeEdgeGraph P S a).ConnectedComponent ≤ c ∧
      S.card ≤ (activeEdgeGraph P S a).edgeFinset.card + c := by
  classical
  let G := activeEdgeGraph P S a; choose idx hidx using hv
  have hreach_same : ∀ s₁ s₂ : S, idx s₁ = idx s₂ → G.Reachable s₁ s₂ := fun s₁ s₂ heq ↦ by
    let l := idx s₁; have h1 : v s₁ ∈ P l := hidx s₁
    have h2 : v s₂ ∈ P l := by simpa [l, heq] using hidx s₂
    rcases hP_cov l with ⟨p, hPl⟩ | ⟨x₀, w, J, hJcl, hJconv, hPl⟩
    · rw [hPl, Set.mem_singleton_iff] at h1 h2
      have hs12 : s₁ = s₂ := by_contra fun hne ↦ by
        have ha := hstrict s₁ s₂ (Ne.symm hne); have hb := hstrict s₂ s₁ hne
        rw [h1] at ha; rw [h2] at hb; linarith
      subst hs12; exact .refl _
    · rw [hPl] at h1 h2; obtain ⟨t₁, ht₁, hvt₁⟩ := h1; obtain ⟨t₂, ht₂, hvt₂⟩ := h2
      refine reachable_on_one_dim_piece P S a l hJcl hJconv hPl (hno3 l) ht₁ ht₂ ?_ ?_
      · intro s; by_cases hs : s = s₁
        · subst hs; exact le_rfl
        · rw [hvt₁]; exact (hstrict s₁ s hs).le
      · intro s; by_cases hs : s = s₂
        · subst hs; exact le_rfl
        · rw [hvt₂]; exact (hstrict s₂ s hs).le
  have hcc_le : Fintype.card G.ConnectedComponent ≤ c :=
    (Fintype.card_le_of_injective (fun C : G.ConnectedComponent ↦ idx (Quot.out C))
      fun C₁ C₂ heq ↦ by
        rw [← Quot.out_eq C₁, ← Quot.out_eq C₂]
        exact SimpleGraph.ConnectedComponent.sound (hreach_same _ _ heq)).trans_eq
      (Fintype.card_fin c)
  have hcard_le := card_le_edgeFinset_add_card_connectedComponent G
  rw [Fintype.card_coe] at hcard_le
  exact ⟨hcc_le, hcard_le.trans (Nat.add_le_add_left hcc_le _)⟩


end Papers.arxiv_2404_06440
