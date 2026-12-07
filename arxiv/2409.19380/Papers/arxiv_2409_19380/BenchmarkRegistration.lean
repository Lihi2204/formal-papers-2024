module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Bernal, Jim Lawrence, Gunay Dogan,
   Charles Hagwood, "On Computing Elastic Shape Distances between Curves in d-dimensional
   Space", arXiv:2409.19380, https://arxiv.org/abs/2409.19380, DOI:
   https://doi.org/10.6028/NIST.TN.2164. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19380.FFTRegistration
public import Papers.arxiv_2409_19380.SphericalEllipsoid

/-!
# Common-Partition Preprocessing and End-to-End Benchmark Curve Registration

End-to-end integration of the alternating elastic registration procedures (`procedure1`,
`procedure2`, and FFT-accelerated `procedure3`), common-partition preprocessing, and bidirectional
orientation recovery on the three-dimensional circular helix and spherical ellipsoid families in
`EuclideanSpace ℝ (Fin 3)` under standard Lean axioms:

1. **Common-partition preprocessing**: the closed-curve `max N M` uniform common partition
   `closedCommonPartition` and the open-curve sorted union partition `openUnionPartition` refining
   arbitrary input partitions `P₁ : UnitPartition N` and `P₂ : UnitPartition M`.
2. **End-to-end `procedure1` and `procedure2` registration of 3D circular helices**: exact
   zero-energy recovery, `SO(3)` rotation membership, iteration bounds, and diffeomorphism strict
   monotonicity for equal-loop helices (`unitHelixZ T` vs `unitHelixX T`), specializing to
   `451`-node partitions on the 3-loop (`6π`) benchmark pair.
3. **End-to-end `procedure2` and `procedure3` (`itop = 1`) on 3D spherical ellipsoids**:
   exact zero-energy recovery on `4(k + 1)`-panel uniform partitions for `(r, a, b)` vs `(r, b, a)`,
   specializing simultaneously to both Section 6 benchmark discretizations `N = 1001 = max 1001 901`
   (`k = 249`) and `N = 46001 = max 46001 45001` (`k = 11499`) on `(2, 13/10, 1)` and
   `(2, 1, 13/10)`.
4. **Bidirectional (unoriented) discrete registration**: `unorientedProcedure2Energy` and
   `unorientedProcedure3Energy` taking the minimum of forward and `reverseCurve`-reversed discrete
   energies, recovering exact zero elastic shape distance when the first benchmark spherical
   ellipsoid is given with reversed orientation.

## Main declarations

* `closedCommonPartition`, `closedCommonPartition_def`, `closedCommonPartition_pts`,
  `openUnionFinset`, `openUnionFinset_def`, `two_le_card_openUnionFinset`, `openUnionPartition`,
  `pts_mem_openUnionPartition_left`, `pts_mem_openUnionPartition_right`
* `procedure1_unitHelix_same_energy_eq_zero`, `procedure2_unitHelix_same_energy_eq_zero`,
  `procedure2_threeLoopHelix_451_energy_eq_zero`
* `procedure2_unitSphericalEllipsoid_energy_eq_zero`,
  `procedure3_unitSphericalEllipsoid_energy_eq_zero`,
  `procedure2_and_procedure3_benchmarkEllipsoid_1001_eq_zero`,
  `procedure2_and_procedure3_benchmarkEllipsoid_46001_eq_zero`
* `unorientedProcedure2Energy`, `unorientedProcedure2Energy_def`,
  `unorientedProcedure2Energy_reverseCurve_left`,
  `unorientedProcedure2Energy_reverseCurve_benchmarkEllipsoid_46001_eq_zero`,
  `unorientedProcedure3Energy`, `unorientedProcedure3Energy_def`,
  `unorientedProcedure3Energy_reverseCurve_left`,
  `unorientedProcedure3Energy_reverseCurve_benchmarkEllipsoid_46001_eq_zero`

## Source correspondence

* `paperesdistd.tex` (arXiv:2409.19380v1):
  - Section 1, lines 85–94, and Section 6, lines 1691–1694: computing the elastic shape distance in
    both directions of the first curve (`β₁` and `reverseCurve β₁`) and taking the smaller value.
  - Section 6, lines 1490–1508: common-partition construction (`uniformUnitPartition` of size
    `max N M` when at least one curve is closed; union of two partitions when both curves are open).
  - Section 6, lines 1528–1695: executing `procedure2` on 3D circular helices (`N = 451`, `T = 6π`)
    and executing `procedure2` and FFT-based `procedure3` (`itop = 1`) on 3D spherical ellipsoids
    (`(2, 1.3, 1.0)` vs `(2, 1.0, 1.3)` at common uniform sizes `1001 = max 1001 901` and
    `46001 = max 46001 45001`).

## Formalization Notes

None.
-/

public section

open Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2409_19380

/-! ### 1. Common-Partition Preprocessing (`max N M` Closed Uniform & Open Union Partitions) -/

/-- Closed-curve common uniform partition of `[0, 1]` of size `max N M` associated with two input
partitions `P₁ : UnitPartition N` and `P₂ : UnitPartition M`. -/
@[expose] noncomputable def closedCommonPartition {N M : ℕ}
    (P₁ : UnitPartition N) (_P₂ : UnitPartition M) : UnitPartition (max N M) :=
  uniformUnitPartition (le_max_of_le_left P₁.hN)

/-- Definitional unfolding of `closedCommonPartition`. -/
theorem closedCommonPartition_def {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M) :
    closedCommonPartition P₁ P₂ = uniformUnitPartition (le_max_of_le_left P₁.hN) := rfl

/-- Nodal coordinates of `closedCommonPartition`. -/
@[simp, grind =]
theorem closedCommonPartition_pts {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (l : Fin (max N M)) :
    (closedCommonPartition P₁ P₂).pts l = (l : ℝ) / ((max N M - 1 : ℕ) : ℝ) := rfl

/-- Finite union of all partition nodes of `P₁ : UnitPartition N` and `P₂ : UnitPartition M`. -/
@[expose] noncomputable def openUnionFinset {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) : Finset ℝ :=
  have := Classical.propDecidable
  Finset.univ.image P₁.pts ∪ Finset.univ.image P₂.pts

/-- Definitional unfolding of `openUnionFinset`. -/
theorem openUnionFinset_def {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M) :
    openUnionFinset P₁ P₂ =
      (have := Classical.propDecidable
       Finset.univ.image P₁.pts ∪ Finset.univ.image P₂.pts) := rfl

private lemma mem_openUnionFinset_iff {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (x : ℝ) :
    x ∈ openUnionFinset P₁ P₂ ↔ (∃ i : Fin N, P₁.pts i = x) ∨ (∃ j : Fin M, P₂.pts j = x) := by
  classical
  change x ∈ Finset.univ.image P₁.pts ∪ Finset.univ.image P₂.pts ↔ _
  simp

/-- Every `openUnionFinset P₁ P₂` has at least `2` distinct nodes (`0` and `1`). -/
theorem two_le_card_openUnionFinset {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M) :
    2 ≤ (openUnionFinset P₁ P₂).card := by
  classical
  have h0 : (0 : ℝ) ∈ openUnionFinset P₁ P₂ :=
    (mem_openUnionFinset_iff P₁ P₂ 0).mpr (Or.inl ⟨⟨0, by have := P₁.hN; omega⟩, P₁.pts_zero⟩)
  have h1 : (1 : ℝ) ∈ openUnionFinset P₁ P₂ :=
    (mem_openUnionFinset_iff P₁ P₂ 1).mpr
      (Or.inl ⟨⟨N - 1, by have := P₁.hN; omega⟩, P₁.pts_last⟩)
  have hsub : ({0, 1} : Finset ℝ) ⊆ openUnionFinset P₁ P₂ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact h0
    · rw [Finset.mem_singleton.mp hx1]; exact h1
  calc 2 = ({0, 1} : Finset ℝ).card := by norm_num
    _ ≤ (openUnionFinset P₁ P₂).card := Finset.card_le_card hsub

/-- Open-curve common union partition sorting `openUnionFinset P₁ P₂` into a strictly increasing
`UnitPartition` of `[0, 1]`. -/
noncomputable def openUnionPartition {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) :
    UnitPartition (openUnionFinset P₁ P₂).card := by
  let S := openUnionFinset P₁ P₂
  let L := S.sort (· ≤ ·)
  have hlen : L.length = S.card := S.length_sort (· ≤ ·)
  have hcard : 2 ≤ S.card := two_le_card_openUnionFinset P₁ P₂
  have hpair : L.Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (List.nodup_iff_pairwise_ne.mp (S.sort_nodup (· ≤ ·)))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2
  refine
    { hN := hcard
      pts := fun k ↦ L[k.1]'(by rw [hlen]; exact k.2)
      strictMono := fun i j hij ↦ List.pairwise_iff_getElem.mp hpair i.1 j.1
        (by rw [hlen]; exact i.2) (by rw [hlen]; exact j.2) hij
      pts_zero := ?_
      pts_last := ?_ }
  · change L[0]'(by rw [hlen]; omega) = 0
    have h0_mem : (0 : ℝ) ∈ L :=
      (S.mem_sort (· ≤ ·)).mpr
        ((mem_openUnionFinset_iff P₁ P₂ 0).mpr
          (Or.inl ⟨⟨0, by have := P₁.hN; omega⟩, P₁.pts_zero⟩))
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem h0_mem
    have hge0 : (0 : ℝ) ≤ L[0]'(by rw [hlen]; omega) := by
      have hm : L[0]'(by rw [hlen]; omega) ∈ S :=
        (S.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      rcases (mem_openUnionFinset_iff P₁ P₂ _).mp hm with ⟨i, hi⟩ | ⟨j, hj⟩
      · rw [← hi]; exact (P₁.pts_mem_Icc i).1
      · rw [← hj]; exact (P₂.pts_mem_Icc j).1
    have hle0 : L[0]'(by rw [hlen]; omega) ≤ 0 := by
      rcases Nat.eq_zero_or_pos idx with rfl | hpos
      · exact hidx_eq.le
      · exact ((List.pairwise_iff_getElem.mp hpair 0 idx (by rw [hlen]; omega) hidx_lt
          hpos).trans_eq hidx_eq).le
    exact le_antisymm hle0 hge0
  · change L[S.card - 1]'(by rw [hlen]; omega) = 1
    have h1_mem : (1 : ℝ) ∈ L :=
      (S.mem_sort (· ≤ ·)).mpr
        ((mem_openUnionFinset_iff P₁ P₂ 1).mpr
          (Or.inl ⟨⟨N - 1, by have := P₁.hN; omega⟩, P₁.pts_last⟩))
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem h1_mem
    have hle1 : L[S.card - 1]'(by rw [hlen]; omega) ≤ 1 := by
      have hm : L[S.card - 1]'(by rw [hlen]; omega) ∈ S :=
        (S.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      rcases (mem_openUnionFinset_iff P₁ P₂ _).mp hm with ⟨i, hi⟩ | ⟨j, hj⟩
      · rw [← hi]; exact (P₁.pts_mem_Icc i).2
      · rw [← hj]; exact (P₂.pts_mem_Icc j).2
    have hge1 : 1 ≤ L[S.card - 1]'(by rw [hlen]; omega) := by
      have hidx_le : idx ≤ S.card - 1 := by omega
      rcases eq_or_lt_of_le hidx_le with heq | hlt
      · subst heq; exact hidx_eq.ge
      · exact (hidx_eq.symm.trans_lt
          (List.pairwise_iff_getElem.mp hpair idx (S.card - 1) hidx_lt
            (by rw [hlen]; omega) hlt)).le
    exact le_antisymm hle1 hge1

/-- Every node of `P₁` appears as a node of `openUnionPartition P₁ P₂`. -/
theorem pts_mem_openUnionPartition_left {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (i : Fin N) :
    ∃ k : Fin (openUnionFinset P₁ P₂).card, (openUnionPartition P₁ P₂).pts k = P₁.pts i := by
  let S := openUnionFinset P₁ P₂
  have hmem : P₁.pts i ∈ S.sort (· ≤ ·) :=
    (S.mem_sort (· ≤ ·)).mpr ((mem_openUnionFinset_iff P₁ P₂ _).mpr (Or.inl ⟨i, rfl⟩))
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
  exact ⟨⟨idx, by rwa [S.length_sort (· ≤ ·)] at hidx_lt⟩, hidx_eq⟩

/-- Every node of `P₂` appears as a node of `openUnionPartition P₁ P₂`. -/
theorem pts_mem_openUnionPartition_right {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (j : Fin M) :
    ∃ k : Fin (openUnionFinset P₁ P₂).card, (openUnionPartition P₁ P₂).pts k = P₂.pts j := by
  let S := openUnionFinset P₁ P₂
  have hmem : P₂.pts j ∈ S.sort (· ≤ ·) :=
    (S.mem_sort (· ≤ ·)).mpr ((mem_openUnionFinset_iff P₁ P₂ _).mpr (Or.inr ⟨j, rfl⟩))
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
  exact ⟨⟨idx, by rwa [S.length_sort (· ≤ ·)] at hidx_lt⟩, hidx_eq⟩

/-! ### 2. End-to-End `procedure1` & `procedure2` Registration of 3D Circular Helices -/

/-- End-to-end `procedure1` registration on equal-loop 3D circular helices (`unitHelixZ T` vs
`unitHelixX T`) on any common partition `P : UnitPartition N` (`1 ≤ ω`): `procedure1` returns a
proper rotation in `SO(3)`, a strictly monotone diffeomorphism, and exact zero mismatch energy. -/
theorem procedure1_unitHelix_same_energy_eq_zero {N : ℕ} (P : UnitPartition N)
    {ω : ℕ} (hω : 1 ≤ ω) (T : ℝ) :
    let out := procedure1 P {0} (Finset.singleton_nonempty 0) ω
      (unitHelixZ T) (srvf (unitHelixZ T)) (fun l ↦ srvf (unitHelixX T) (P.pts l))
    out.rot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      StrictMono out.γ ∧
      out.energy = 0 := by
  refine ⟨procedure1_rot_mem_so _ _ _ _ _ _ _, procedure1_γ_strictMono _ _ _ _ _ _ _, ?_⟩
  refine procedure1_energy_eq_zero_of_exact P {0} (Finset.singleton_nonempty 0) hω _ _ _ ?_
  refine ⟨0, Finset.mem_singleton_self 0, helixCyclicRot,
    helixCyclicRot_mem_specialOrthogonalGroup, fun l ↦ ?_⟩
  rw [zero_add, toEuclideanLin_helixCyclicRot_srvf_unitHelixZ]

/-- End-to-end `procedure2` registration on equal-loop 3D circular helices (`unitHelixZ T` vs
`unitHelixX T`) on any common partition `P : UnitPartition N` (`1 ≤ itop`, `1 ≤ ω`): `procedure2`
terminates in `1 ≤ iters ≤ iten + 1` iterations with `rot ∈ SO(3)`, strictly monotone `γ`, and exact
zero elastic mismatch energy. -/
theorem procedure2_unitHelix_same_energy_eq_zero {N : ℕ} (P : UnitPartition N)
    {itop ω : ℕ} (hitop : 1 ≤ itop) (hω : 1 ≤ ω) (iten : ℕ) (tol : ℝ) (T : ℝ) :
    let out := procedure2 P {0} (Finset.singleton_nonempty 0) itop ω iten tol
      (unitHelixZ T) (srvf (unitHelixZ T))
      (fun l ↦ unitHelixX T (P.pts l)) (fun l ↦ srvf (unitHelixX T) (P.pts l))
    1 ≤ out.iters ∧ out.iters ≤ iten + 1 ∧
      out.rot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      StrictMono out.γ ∧
      out.energy = 0 := by
  have hiters := procedure2_iters_bounds P {0} (Finset.singleton_nonempty 0) itop ω iten tol
    (unitHelixZ T) (srvf (unitHelixZ T))
    (fun l ↦ unitHelixX T (P.pts l)) (fun l ↦ srvf (unitHelixX T) (P.pts l))
  refine ⟨hiters.1, hiters.2, procedure2_rot_mem_so _ _ _ _ _ _ _ _ _ _ _,
    procedure2_γ_strictMono _ _ _ _ _ _ _ _ _ _ _, ?_⟩
  refine procedure2_energy_eq_zero_of_card_le_itop P {0} (Finset.singleton_nonempty 0)
    (by simpa using hitop) hω iten tol _ _ _ _ ?_
  refine ⟨0, Finset.mem_singleton_self 0, helixCyclicRot,
    helixCyclicRot_mem_specialOrthogonalGroup, fun l ↦ ?_⟩
  rw [zero_add, toEuclideanLin_helixCyclicRot_srvf_unitHelixZ]

/-- Specialization of `procedure2_unitHelix_same_energy_eq_zero` to a `451`-node partition on the
3-loop (`6π`) circular helix benchmark pair (`1 ≤ itop`, `1 ≤ ω`). -/
theorem procedure2_threeLoopHelix_451_energy_eq_zero (P : UnitPartition 451)
    {itop ω : ℕ} (hitop : 1 ≤ itop) (hω : 1 ≤ ω) :
    let out := procedure2 P {0} (Finset.singleton_nonempty 0) itop ω
      procDefaultMaxIters procDefaultTol
      (unitHelixZ (6 * Real.pi)) (srvf (unitHelixZ (6 * Real.pi)))
      (fun l ↦ unitHelixX (6 * Real.pi) (P.pts l))
      (fun l ↦ srvf (unitHelixX (6 * Real.pi)) (P.pts l))
    1 ≤ out.iters ∧ out.iters ≤ 11 ∧
      out.rot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      StrictMono out.γ ∧
      out.energy = 0 :=
  procedure2_unitHelix_same_energy_eq_zero P hitop hω procDefaultMaxIters procDefaultTol
    (6 * Real.pi)

/-! ### 3. End-to-End `procedure2` & `procedure3` (`itop = 1`) on 3D Spherical Ellipsoids -/

/-- End-to-end `procedure2` registration (`itop = 1`, `1 ≤ ω`) of closed 3D spherical ellipsoids
`unitSphericalEllipsoidZ r a b` and `unitSphericalEllipsoidX r b a` across all starting points on a
`4(k + 1)`-panel uniform partition. -/
theorem procedure2_unitSphericalEllipsoid_energy_eq_zero (k : ℕ)
    {ω : ℕ} (hω : 1 ≤ ω) (iten : ℕ) (tol : ℝ) (r a b : ℝ) :
    have : NeZero (4 * (k + 1)) := ⟨by omega⟩
    let hN : 2 ≤ 4 * (k + 1) + 1 := by omega
    let P := uniformUnitPartition hN
    let ϕ : Fin (4 * (k + 1)) → ℝ := fun m ↦ P.pts ⟨m.1, Nat.lt_succ_of_lt m.2⟩
    let K : Finset ℝ := Finset.univ.image ϕ
    let hK : K.Nonempty := Finset.univ_nonempty.image ϕ
    let out := procedure2 P K hK 1 ω iten tol
      (unitSphericalEllipsoidZ r a b) (srvf (unitSphericalEllipsoidZ r a b))
      (fun j ↦ unitSphericalEllipsoidX r b a (P.pts j))
      (fun j ↦ srvf (unitSphericalEllipsoidX r b a) (P.pts j))
    1 ≤ out.iters ∧ out.iters ≤ iten + 1 ∧
      out.rot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      StrictMono out.γ ∧
      out.energy = 0 := by
  have : NeZero (4 * (k + 1)) := ⟨by omega⟩
  have hN : 2 ≤ 4 * (k + 1) + 1 := by omega
  let P := uniformUnitPartition hN
  let ϕ : Fin (4 * (k + 1)) → ℝ := fun m ↦ P.pts ⟨m.1, Nat.lt_succ_of_lt m.2⟩
  let K : Finset ℝ := Finset.univ.image ϕ
  have hK : K.Nonempty := Finset.univ_nonempty.image ϕ
  have hiters := procedure2_iters_bounds P K hK 1 ω iten tol
    (unitSphericalEllipsoidZ r a b) (srvf (unitSphericalEllipsoidZ r a b))
    (fun j ↦ unitSphericalEllipsoidX r b a (P.pts j))
    (fun j ↦ srvf (unitSphericalEllipsoidX r b a) (P.pts j))
  refine ⟨hiters.1, hiters.2, procedure2_rot_mem_so _ _ _ _ _ _ _ _ _ _ _,
    procedure2_γ_strictMono _ _ _ _ _ _ _ _ _ _ _, ?_⟩
  refine procedure2_energy_eq_zero_of_closed_uniform (L := 4 * (k + 1)) hN K hK le_rfl hω iten tol
    (unitSphericalEllipsoidZ r a b) (periodic_srvf_unitSphericalEllipsoidZ r a b)
    (fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨m, -, rfl⟩
      exact ⟨m, rfl⟩)
    _ _ ?_
  have hm_mem : ϕ ⟨k + 1, by omega⟩ ∈ K :=
    Finset.mem_image_of_mem ϕ (Finset.mem_univ (⟨k + 1, by omega⟩ : Fin (4 * (k + 1))))
  have hpt : ϕ ⟨k + 1, by omega⟩ = 1 / 4 := by
    simp only [ϕ, P, uniformUnitPartition_pts, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne]
  exact ⟨ϕ ⟨k + 1, by omega⟩, hm_mem, ellipsoidAlignRot,
    ellipsoidAlignRot_mem_specialOrthogonalGroup, fun l ↦ by
      rw [hpt, toEuclideanLin_ellipsoidAlignRot_srvf_unitSphericalEllipsoidZ]⟩

/-- End-to-end FFT-accelerated `procedure3` registration (`itop = 1`, `1 ≤ ω`) of closed 3D
spherical ellipsoids `unitSphericalEllipsoidZ r a b` and `unitSphericalEllipsoidX r b a` across all
starting points on a `4(k + 1)`-panel uniform partition. -/
theorem procedure3_unitSphericalEllipsoid_energy_eq_zero (k : ℕ)
    {ω : ℕ} (hω : 1 ≤ ω) (iten : ℕ) (tol : ℝ) (r a b : ℝ) :
    have : NeZero (4 * (k + 1)) := ⟨by omega⟩
    let P := uniformUnitPartition (N := 4 * (k + 1) + 1) (by omega)
    let out := procedure3 (Finset.univ : Finset (Fin (4 * (k + 1)))) Finset.univ_nonempty
      1 ω iten tol
      (fun j ↦ unitSphericalEllipsoidZ r a b (P.pts j))
      (fun j ↦ srvf (unitSphericalEllipsoidZ r a b) (P.pts j))
      (fun j ↦ unitSphericalEllipsoidX r b a (P.pts j))
      (fun j ↦ srvf (unitSphericalEllipsoidX r b a) (P.pts j))
    1 ≤ out.iters ∧ out.iters ≤ iten + 1 ∧
      out.rot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      StrictMono out.γ ∧
      out.energy = 0 := by
  have : NeZero (4 * (k + 1)) := ⟨by omega⟩
  have hN : 2 ≤ 4 * (k + 1) + 1 := by omega
  let P := uniformUnitPartition hN
  let β₁ : Fin (4 * (k + 1) + 1) → EuclideanSpace ℝ (Fin 3) :=
    fun j ↦ unitSphericalEllipsoidZ r a b (P.pts j)
  let q₁ : Fin (4 * (k + 1) + 1) → EuclideanSpace ℝ (Fin 3) :=
    fun j ↦ srvf (unitSphericalEllipsoidZ r a b) (P.pts j)
  let β₂ : Fin (4 * (k + 1) + 1) → EuclideanSpace ℝ (Fin 3) :=
    fun j ↦ unitSphericalEllipsoidX r b a (P.pts j)
  let q₂ : Fin (4 * (k + 1) + 1) → EuclideanSpace ℝ (Fin 3) :=
    fun j ↦ srvf (unitSphericalEllipsoidX r b a) (P.pts j)
  have hiters := procedure3_iters_bounds Finset.univ Finset.univ_nonempty 1 ω iten tol β₁ q₁ β₂ q₂
  have hq₂_closed : q₂ ⟨4 * (k + 1), Nat.lt_succ_self _⟩ = q₂ ⟨0, Nat.zero_lt_succ _⟩ := by
    change srvf (unitSphericalEllipsoidX r b a) (P.pts ⟨4 * (k + 1), _⟩) =
      srvf (unitSphericalEllipsoidX r b a) (P.pts ⟨0, _⟩)
    have hpL : P.pts ⟨4 * (k + 1), Nat.lt_succ_self _⟩ = 1 := P.pts_last
    have hp0 : P.pts ⟨0, Nat.zero_lt_succ _⟩ = 0 := P.pts_zero
    rw [hpL, hp0]
    simpa using periodic_srvf_unitSphericalEllipsoidX r b a 0
  refine ⟨hiters.1, hiters.2, procedure3_rot_mem_so _ _ _ _ _ _ _ _ _ _,
    procedure3_γ_strictMono _ _ _ _ _ _ _ _ _ _, ?_⟩
  refine procedure3_energy_eq_zero_of_exact Finset.univ Finset.univ_nonempty le_rfl hω iten tol
    β₁ q₁ β₂ hq₂_closed ?_
  have hpt : P.pts ⟨k + 1, by omega⟩ = 1 / 4 := by
    simp only [P, uniformUnitPartition_pts, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne]
  refine ⟨⟨k + 1, by omega⟩, Finset.mem_univ _, ellipsoidAlignRot,
    ellipsoidAlignRot_mem_specialOrthogonalGroup, fun l ↦ ?_⟩
  have hshift := shiftedClosedNodes_eq_periodic_sample (L := 4 * (k + 1)) hN
    (periodic_srvf_unitSphericalEllipsoidZ r a b) (fun _ ↦ rfl) ⟨k + 1, by omega⟩ l
  rw [hshift, hpt, toEuclideanLin_ellipsoidAlignRot_srvf_unitSphericalEllipsoidZ]

/-- Simultaneous specialization of `procedure2` and FFT-based `procedure3` (`itop = 1`) to the
benchmark spherical ellipsoids `(2, 13/10, 1)` vs `(2, 1, 13/10)` at common uniform size
`N = 1001 = max 1001 901` (`k = 249`). -/
theorem procedure2_and_procedure3_benchmarkEllipsoid_1001_eq_zero {ω : ℕ} (hω : 1 ≤ ω) :
    let hN : 2 ≤ 1001 := by omega
    let P := uniformUnitPartition hN
    let ϕ : Fin 1000 → ℝ := fun m ↦ P.pts ⟨m.1, Nat.lt_succ_of_lt m.2⟩
    let K : Finset ℝ := Finset.univ.image ϕ
    (procedure2 P K (Finset.univ_nonempty.image ϕ) 1 ω procDefaultMaxIters procDefaultTol
      (unitSphericalEllipsoidZ 2 (13 / 10) 1) (srvf (unitSphericalEllipsoidZ 2 (13 / 10) 1))
      (fun j ↦ unitSphericalEllipsoidX 2 1 (13 / 10) (P.pts j))
      (fun j ↦ srvf (unitSphericalEllipsoidX 2 1 (13 / 10)) (P.pts j))).energy = 0 ∧
    (procedure3 (Finset.univ : Finset (Fin 1000)) Finset.univ_nonempty
      1 ω procDefaultMaxIters procDefaultTol
      (fun j ↦ unitSphericalEllipsoidZ 2 (13 / 10) 1 (P.pts j))
      (fun j ↦ srvf (unitSphericalEllipsoidZ 2 (13 / 10) 1) (P.pts j))
      (fun j ↦ unitSphericalEllipsoidX 2 1 (13 / 10) (P.pts j))
      (fun j ↦ srvf (unitSphericalEllipsoidX 2 1 (13 / 10)) (P.pts j))).energy = 0 :=
  ⟨(procedure2_unitSphericalEllipsoid_energy_eq_zero 249 hω procDefaultMaxIters procDefaultTol
      2 (13 / 10) 1).2.2.2.2,
   (procedure3_unitSphericalEllipsoid_energy_eq_zero 249 hω procDefaultMaxIters procDefaultTol
      2 (13 / 10) 1).2.2.2.2⟩

/-- Simultaneous specialization of `procedure2` and FFT-based `procedure3` (`itop = 1`) to the
benchmark spherical ellipsoids `(2, 13/10, 1)` vs `(2, 1, 13/10)` at common uniform size
`N = 46001 = max 46001 45001` (`k = 11499`). -/
theorem procedure2_and_procedure3_benchmarkEllipsoid_46001_eq_zero {ω : ℕ} (hω : 1 ≤ ω) :
    let hN : 2 ≤ 46001 := by omega
    let P := uniformUnitPartition hN
    let ϕ : Fin 46000 → ℝ := fun m ↦ P.pts ⟨m.1, Nat.lt_succ_of_lt m.2⟩
    let K : Finset ℝ := Finset.univ.image ϕ
    (procedure2 P K (Finset.univ_nonempty.image ϕ) 1 ω procDefaultMaxIters procDefaultTol
      (unitSphericalEllipsoidZ 2 (13 / 10) 1) (srvf (unitSphericalEllipsoidZ 2 (13 / 10) 1))
      (fun j ↦ unitSphericalEllipsoidX 2 1 (13 / 10) (P.pts j))
      (fun j ↦ srvf (unitSphericalEllipsoidX 2 1 (13 / 10)) (P.pts j))).energy = 0 ∧
    (procedure3 (Finset.univ : Finset (Fin 46000)) Finset.univ_nonempty
      1 ω procDefaultMaxIters procDefaultTol
      (fun j ↦ unitSphericalEllipsoidZ 2 (13 / 10) 1 (P.pts j))
      (fun j ↦ srvf (unitSphericalEllipsoidZ 2 (13 / 10) 1) (P.pts j))
      (fun j ↦ unitSphericalEllipsoidX 2 1 (13 / 10) (P.pts j))
      (fun j ↦ srvf (unitSphericalEllipsoidX 2 1 (13 / 10)) (P.pts j))).energy = 0 :=
  ⟨(procedure2_unitSphericalEllipsoid_energy_eq_zero 11499 hω procDefaultMaxIters procDefaultTol
      2 (13 / 10) 1).2.2.2.2,
   (procedure3_unitSphericalEllipsoid_energy_eq_zero 11499 hω procDefaultMaxIters procDefaultTol
      2 (13 / 10) 1).2.2.2.2⟩

/-! ### 4. Bidirectional (Unoriented) Discrete Registration Recovery -/

/-- Unoriented discrete registration energy of `procedure2` taking the smaller of the forward
(`β₁`) and direction-reversed (`reverseCurve β₁`) computed energies. -/
@[expose] noncomputable def unorientedProcedure2Energy {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  min
    (procedure2 P K hK itop ω iten tol β₁ (srvf β₁) β₂ q₂).energy
    (procedure2 P K hK itop ω iten tol (reverseCurve β₁) (srvf (reverseCurve β₁)) β₂ q₂).energy

/-- Definitional unfolding of `unorientedProcedure2Energy`. -/
theorem unorientedProcedure2Energy_def {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    unorientedProcedure2Energy P K hK itop ω iten tol β₁ β₂ q₂ =
      min
        (procedure2 P K hK itop ω iten tol β₁ (srvf β₁) β₂ q₂).energy
        (procedure2 P K hK itop ω iten tol
          (reverseCurve β₁) (srvf (reverseCurve β₁)) β₂ q₂).energy := rfl

/-- Direction-reversal symmetry of `unorientedProcedure2Energy` in the first curve `β₁`. -/
@[simp, grind =]
theorem unorientedProcedure2Energy_reverseCurve_left {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    unorientedProcedure2Energy P K hK itop ω iten tol (reverseCurve β₁) β₂ q₂ =
      unorientedProcedure2Energy P K hK itop ω iten tol β₁ β₂ q₂ := by
  rw [unorientedProcedure2Energy_def P K hK itop ω iten tol (reverseCurve β₁) β₂ q₂,
    unorientedProcedure2Energy_def P K hK itop ω iten tol β₁ β₂ q₂,
    reverseCurve_reverseCurve, min_comm]

/-- Reversing the direction of the first spherical ellipsoid in the `46001`-node benchmark and
running `procedure2` (`itop = 1`) in both directions recovers exact `0` elastic shape distance. -/
theorem unorientedProcedure2Energy_reverseCurve_benchmarkEllipsoid_46001_eq_zero
    {ω : ℕ} (hω : 1 ≤ ω) :
    let hN : 2 ≤ 46001 := by omega
    let P := uniformUnitPartition hN
    let ϕ : Fin 46000 → ℝ := fun m ↦ P.pts ⟨m.1, Nat.lt_succ_of_lt m.2⟩
    let K : Finset ℝ := Finset.univ.image ϕ
    unorientedProcedure2Energy P K (Finset.univ_nonempty.image ϕ) 1 ω
      procDefaultMaxIters procDefaultTol
      (reverseCurve (unitSphericalEllipsoidZ 2 (13 / 10) 1))
      (fun j ↦ unitSphericalEllipsoidX 2 1 (13 / 10) (P.pts j))
      (fun j ↦ srvf (unitSphericalEllipsoidX 2 1 (13 / 10)) (P.pts j)) = 0 := by
  dsimp only
  rw [unorientedProcedure2Energy_reverseCurve_left, unorientedProcedure2Energy_def]
  have hfwd := (procedure2_and_procedure3_benchmarkEllipsoid_46001_eq_zero hω).1
  have hrev_nonneg := procedure2_energy_nonneg
    (uniformUnitPartition (N := 46001) (by omega))
    (Finset.univ.image fun m : Fin 46000 ↦
      (uniformUnitPartition (N := 46001) (by omega)).pts ⟨m.1, Nat.lt_succ_of_lt m.2⟩)
    (Finset.univ_nonempty.image _)
    1 ω procDefaultMaxIters procDefaultTol
    (reverseCurve (unitSphericalEllipsoidZ 2 (13 / 10) 1))
    (srvf (reverseCurve (unitSphericalEllipsoidZ 2 (13 / 10) 1)))
    (fun j ↦ unitSphericalEllipsoidX 2 1 (13 / 10)
      ((uniformUnitPartition (N := 46001) (by omega)).pts j))
    (fun j ↦ srvf (unitSphericalEllipsoidX 2 1 (13 / 10))
      ((uniformUnitPartition (N := 46001) (by omega)).pts j))
  exact min_eq_left (hfwd.trans_le hrev_nonneg) |>.trans hfwd

/-- Unoriented discrete registration energy of FFT-based `procedure3` taking the smaller of the
forward (`β₁`) and direction-reversed (`reverseCurve β₁`) sampled energies on the uniform
`(L + 1)`-node partition. -/
@[expose] noncomputable def unorientedProcedure3Energy {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let P := uniformUnitPartition (Nat.succ_le_succ (NeZero.one_le : 1 ≤ L))
  min
    (procedure3 K_idx hK itop ω iten tol
      (fun j ↦ β₁ (P.pts j)) (fun j ↦ srvf β₁ (P.pts j)) β₂ q₂).energy
    (procedure3 K_idx hK itop ω iten tol
      (fun j ↦ reverseCurve β₁ (P.pts j))
      (fun j ↦ srvf (reverseCurve β₁) (P.pts j)) β₂ q₂).energy

/-- Definitional unfolding of `unorientedProcedure3Energy`. -/
theorem unorientedProcedure3Energy_def {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) :
    unorientedProcedure3Energy K_idx hK itop ω iten tol β₁ β₂ q₂ =
      let P := uniformUnitPartition (Nat.succ_le_succ (NeZero.one_le : 1 ≤ L))
      min
        (procedure3 K_idx hK itop ω iten tol
          (fun j ↦ β₁ (P.pts j)) (fun j ↦ srvf β₁ (P.pts j)) β₂ q₂).energy
        (procedure3 K_idx hK itop ω iten tol
          (fun j ↦ reverseCurve β₁ (P.pts j))
          (fun j ↦ srvf (reverseCurve β₁) (P.pts j)) β₂ q₂).energy := rfl

/-- Direction-reversal symmetry of `unorientedProcedure3Energy` in the first curve `β₁`. -/
@[simp, grind =]
theorem unorientedProcedure3Energy_reverseCurve_left {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) :
    unorientedProcedure3Energy K_idx hK itop ω iten tol (reverseCurve β₁) β₂ q₂ =
      unorientedProcedure3Energy K_idx hK itop ω iten tol β₁ β₂ q₂ := by
  rw [unorientedProcedure3Energy_def, unorientedProcedure3Energy_def, reverseCurve_reverseCurve]
  dsimp only
  exact min_comm _ _

/-- Reversing the direction of the first spherical ellipsoid in the `46001`-node benchmark and
running FFT-accelerated `procedure3` (`itop = 1`) in both directions recovers exact `0` elastic
shape distance. -/
theorem unorientedProcedure3Energy_reverseCurve_benchmarkEllipsoid_46001_eq_zero
    {ω : ℕ} (hω : 1 ≤ ω) :
    let P := uniformUnitPartition (N := 46001) (by omega)
    unorientedProcedure3Energy (Finset.univ : Finset (Fin 46000)) Finset.univ_nonempty
      1 ω procDefaultMaxIters procDefaultTol
      (reverseCurve (unitSphericalEllipsoidZ 2 (13 / 10) 1))
      (fun j ↦ unitSphericalEllipsoidX 2 1 (13 / 10) (P.pts j))
      (fun j ↦ srvf (unitSphericalEllipsoidX 2 1 (13 / 10)) (P.pts j)) = 0 := by
  dsimp only
  rw [unorientedProcedure3Energy_reverseCurve_left, unorientedProcedure3Energy_def]
  dsimp only
  have hfwd := (procedure2_and_procedure3_benchmarkEllipsoid_46001_eq_zero hω).2
  have hrev_nonneg := procedure3_energy_nonneg
    (Finset.univ : Finset (Fin 46000))
    Finset.univ_nonempty
    1 ω procDefaultMaxIters procDefaultTol
    (fun j ↦ reverseCurve (unitSphericalEllipsoidZ 2 (13 / 10) 1)
      ((uniformUnitPartition (N := 46001) (by omega)).pts j))
    (fun j ↦ srvf (reverseCurve (unitSphericalEllipsoidZ 2 (13 / 10) 1))
      ((uniformUnitPartition (N := 46001) (by omega)).pts j))
    (fun j ↦ unitSphericalEllipsoidX 2 1 (13 / 10)
      ((uniformUnitPartition (N := 46001) (by omega)).pts j))
    (fun j ↦ srvf (unitSphericalEllipsoidX 2 1 (13 / 10))
      ((uniformUnitPartition (N := 46001) (by omega)).pts j))
  exact min_eq_left (hfwd.trans_le hrev_nonneg) |>.trans hfwd

end Papers.arxiv_2409_19380
