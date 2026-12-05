module

/- Source paper attribution (adapted work): R. Deb and A. K. Das, "On the solution set of
semi-infinite tensor complementarity problem", arXiv:2401.00189 (2023-12-30),
https://arxiv.org/abs/2401.00189. Copyright © 2023 R. Deb, A. K. Das.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (CC BY 4.0
Section 5 Disclaimer of Warranties). Adapted work: AI-generated Lean 4 formalization modified from
the original preprint. No endorsement by the authors or arXiv is implied. -/

public import Papers.arxiv_2401_00189.Defs

/-!
# Solution Set Existence, Envelope Bounds, and Feasibility for Semi-Infinite TCP

Formalization of the main existence, compact-envelope comparison, and semi-infinite `S`-tensor
feasibility results for `SITCP(q(ω), A(ω), Ω)` from Deb and Das (`arXiv:2401.00189`, Section 3):

1. **Finite intersection characterization and compactness (Theorem 3.1)**: under an `R₀`-tensor
   assumption at some `ω₀ ∈ Ω` and `2 ≤ m`, `sitcpSolutionSet q A Ω` is compact and nonempty if
   and only if every finite subfamily has a common solution.
2. **Envelope bounds and exact representation (Theorem 3.2)**: componentwise compact envelope
   inequalities, the general inclusion
   `tcpSolutionSet (supTensor A Ω) (supVec q Ω) ∩ tcpSolutionSet (infTensor A Ω) (infVec q Ω) ⊆`
   `sitcpSolutionSet q A Ω`, and equality when each row subtensor and `q`-entry attains its
   minimum and maximum at a common parameter point.
3. **Semi-infinite `S`-tensors and universal feasibility (Theorem 3.3 and Corollary 3.1)**:
   equivalence between `IsSemiInfiniteSTensor A Ω` and feasibility of `SITCP(q(ω), A(ω), Ω)` for
   all continuous `q` on compact `Ω` when `2 ≤ m`, together with the sufficient condition that
   `infTensor A Ω` is an `S`-tensor.

## Main declarations

- **Theorem 3.1**: `Papers.arxiv_2401_00189.sitcpSolutionSet_mono`,
  `Papers.arxiv_2401_00189.sitcpSolutionSet_nonempty_iff_finset`,
  `Papers.arxiv_2401_00189.sitcpSolutionSet_nonempty_iff_fin`,
  `Papers.arxiv_2401_00189.isCompact_sitcpSolutionSet_of_isR0Tensor`.
- **Theorem 3.2**: `Papers.arxiv_2401_00189.tensorMulVec_infTensor_add_infVec_le`,
  `Papers.arxiv_2401_00189.tensorMulVec_add_le_supTensor_add_supVec`,
  `Papers.arxiv_2401_00189.tcpSolutionSet_envelope_inter_subset_sitcpSolutionSet`,
  `Papers.arxiv_2401_00189.sitcpSolutionSet_eq_tcpSolutionSet_envelope_inter`.
- **Theorem 3.3 & Corollary 3.1**:
  `Papers.arxiv_2401_00189.isSemiInfiniteSTensor_iff_forall_continuousOn_feasible`,
  `Papers.arxiv_2401_00189.isSemiInfiniteSTensor_of_isSTensor_infTensor`,
  `Papers.arxiv_2401_00189.sitcpFeasibleSet_nonempty_of_isSTensor_infTensor`.

## Source correspondence

Anchored to `Semi-infinite_TCP.tex`, Section 3:
- Theorem 3.1 (`\label{boundedness theorem for R_0-tensor}` / FIP):
  `sitcpSolutionSet_nonempty_iff_finset`, `sitcpSolutionSet_nonempty_iff_fin`,
  `isCompact_sitcpSolutionSet_of_isR0Tensor`.
- Theorem 3.2 (`\label{relation with max and min}`):
  `tensorMulVec_infTensor_add_infVec_le`, `tensorMulVec_add_le_supTensor_add_supVec`,
  `tcpSolutionSet_envelope_inter_subset_sitcpSolutionSet`,
  `sitcpSolutionSet_eq_tcpSolutionSet_envelope_inter`.
- Theorem 3.3 (`\label{theorem with feasibility}`) and Corollary 3.1:
  `isSemiInfiniteSTensor_iff_forall_continuousOn_feasible`,
  `isSemiInfiniteSTensor_of_isSTensor_infTensor`,
  `sitcpFeasibleSet_nonempty_of_isSTensor_infTensor`.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2401_00189

/-! ### Theorem 3.1: Existence via Finite Intersection Property and Compactness -/

section ExistenceAndCompactness

variable {m : ℕ} {ι ΩType : Type*} [Fintype ι]
variable {q : ΩType → ι → ℝ} {A : ΩType → (Fin m → ι) → ℝ}

/-- Antitonicity of `sitcpSolutionSet q A` in the parameter set `Ω`. -/
theorem sitcpSolutionSet_mono {Ω₁ Ω₂ : Set ΩType} (hsub : Ω₁ ⊆ Ω₂) :
    sitcpSolutionSet q A Ω₂ ⊆ sitcpSolutionSet q A Ω₁ := fun _ hx ↦
  ⟨hx.nonneg, fun _ hω ↦ hx.isTCPSolution (hsub hω)⟩

/-- If `2 ≤ m` and `A ω₀` is an `R₀`-tensor for some `ω₀ ∈ Ω`, then `sitcpSolutionSet q A Ω`
is nonempty iff every finite subset of `Ω` admits a common solution. -/
theorem sitcpSolutionSet_nonempty_iff_finset {Ω : Set ΩType} (hm : 2 ≤ m) {ω₀ : ΩType}
    (hω₀ : ω₀ ∈ Ω) (hR0 : Complementarity.IsR0Tensor (A ω₀)) :
    (sitcpSolutionSet q A Ω).Nonempty ↔
      ∀ F : Finset ΩType, (↑F : Set ΩType) ⊆ Ω →
        (sitcpSolutionSet q A (↑F : Set ΩType)).Nonempty := by
  refine ⟨fun ⟨x, hx⟩ _ hF ↦ ⟨x, sitcpSolutionSet_mono hF hx⟩, fun hfin ↦ ?_⟩
  classical
  have hne : Ω.Nonempty := ⟨ω₀, hω₀⟩
  rw [sitcpSolutionSet_eq_iInter hne]
  let s : Set (ι → ℝ) := Complementarity.tcpSolutionSet (A ω₀) (q ω₀)
  have hs : IsCompact s := hR0.isCompact_tcpSolutionSet hm (q ω₀)
  let t : Ω → Set (ι → ℝ) := fun ω ↦ Complementarity.tcpSolutionSet (A ω.1) (q ω.1)
  have ht : ∀ ω : Ω, IsClosed (t ω) := fun ω ↦
    Complementarity.isClosed_tcpSolutionSet (A ω.1) (q ω.1)
  have hsub : s ∩ ⋂ ω : Ω, t ω ⊆ ⋂ ω ∈ Ω, Complementarity.tcpSolutionSet (A ω) (q ω) := by
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_iInter] at hx ⊢
    intro ω hω
    exact hx.2 ⟨ω, hω⟩
  refine Set.Nonempty.mono hsub (hs.inter_iInter_nonempty t ht fun u ↦ ?_)
  let F : Finset ΩType := insert ω₀ (u.image Subtype.val)
  have hF : (↑F : Set ΩType) ⊆ Ω := by
    intro ω hω
    simp only [F, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe, Subtype.exists, exists_and_right, exists_eq_right] at hω
    rcases hω with rfl | ⟨hωΩ, _⟩
    · exact hω₀
    · exact hωΩ
  obtain ⟨x, hx⟩ := hfin F hF
  refine ⟨x, ?_, ?_⟩
  · exact sitcpSolutionSet_subset_tcpSolutionSet
      (Finset.mem_coe.mpr (Finset.mem_insert_self ω₀ _)) hx
  · simp only [Set.mem_iInter]
    intro ω hω
    have hωF : ω.1 ∈ (↑F : Set ΩType) := Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hω))
    exact sitcpSolutionSet_subset_tcpSolutionSet hωF hx

/-- If `2 ≤ m` and `A ω₀` is an `R₀`-tensor for some `ω₀ ∈ Ω`, then `sitcpSolutionSet q A Ω`
is nonempty iff every finite tuple `ω : Fin p → ΩType` taking values in `Ω` has nonempty
intersection of pointwise TCP solution sets. -/
theorem sitcpSolutionSet_nonempty_iff_fin {Ω : Set ΩType} (hm : 2 ≤ m) {ω₀ : ΩType}
    (hω₀ : ω₀ ∈ Ω) (hR0 : Complementarity.IsR0Tensor (A ω₀)) :
    (sitcpSolutionSet q A Ω).Nonempty ↔
      ∀ (p : ℕ) (ω : Fin p → ΩType), (∀ k, ω k ∈ Ω) →
        (⋂ k : Fin p, Complementarity.tcpSolutionSet (A (ω k)) (q (ω k))).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩ p ω hω
    exact ⟨x, Set.mem_iInter.mpr fun k ↦ sitcpSolutionSet_subset_tcpSolutionSet (hω k) hx⟩
  · intro hfin
    rw [sitcpSolutionSet_nonempty_iff_finset hm hω₀ hR0]
    intro F hF
    let ω : Fin (F.card + 1) → ΩType := Fin.cons ω₀ fun k ↦ (F.equivFin.symm k).1
    have hω : ∀ k, ω k ∈ Ω := fun k ↦ by
      cases k using Fin.cases with
      | zero => exact hω₀
      | succ j => exact hF (F.equivFin.symm j).2
    obtain ⟨x, hx⟩ := hfin (F.card + 1) ω hω
    simp only [Set.mem_iInter] at hx
    refine ⟨x, ?_, ?_⟩
    · exact (Complementarity.mem_tcpSolutionSet.mp (hx 0)).nonneg
    · intro a ha
      have haF : a ∈ F := Finset.mem_coe.mp ha
      let j := F.equivFin ⟨a, haF⟩
      have heq : ω j.succ = a := by simp [ω, j]
      exact heq ▸ Complementarity.mem_tcpSolutionSet.mp (hx j.succ)

/-- Compactness of `sitcpSolutionSet q A Ω` whenever `2 ≤ m` and `A ω₀` is an `R₀`-tensor at some
`ω₀ ∈ Ω`. -/
theorem isCompact_sitcpSolutionSet_of_isR0Tensor {Ω : Set ΩType} (hm : 2 ≤ m) {ω₀ : ΩType}
    (hω₀ : ω₀ ∈ Ω) (hR0 : Complementarity.IsR0Tensor (A ω₀)) :
    IsCompact (sitcpSolutionSet q A Ω) :=
  (hR0.isCompact_tcpSolutionSet hm (q ω₀)).of_isClosed_subset
    (isClosed_sitcpSolutionSet q A Ω) (sitcpSolutionSet_subset_tcpSolutionSet hω₀)

end ExistenceAndCompactness

/-! ### Theorem 3.2: Compact Envelope Bounds and Exact Representation -/

section EnvelopeRelation

variable {m : ℕ} {ι ΩType : Type*} [Fintype ι] [TopologicalSpace ΩType]
variable {q : ΩType → ι → ℝ} {A : ΩType → (Fin m → ι) → ℝ} {Ω : Set ΩType}

/-- Lower compact-envelope bound for `A ω x^{m-1} + q ω` when `0 ≤ x`. -/
theorem tensorMulVec_infTensor_add_infVec_le (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω)
    (hq : ContinuousOn q Ω) {ω : ΩType} (hω : ω ∈ Ω) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) :
    (Complementarity.tensorMulVec (infTensor A Ω) x + infVec q Ω) i ≤
      (Complementarity.tensorMulVec (A ω) x + q ω) i :=
  add_le_add (tensorMulVec_infTensor_le hcomp hA hω hx i) (infVec_le hcomp hq hω i)

/-- Upper compact-envelope bound for `A ω x^{m-1} + q ω` when `0 ≤ x`. -/
theorem tensorMulVec_add_le_supTensor_add_supVec (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω)
    (hq : ContinuousOn q Ω) {ω : ΩType} (hω : ω ∈ Ω) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) :
    (Complementarity.tensorMulVec (A ω) x + q ω) i ≤
      (Complementarity.tensorMulVec (supTensor A Ω) x + supVec q Ω) i :=
  add_le_add (tensorMulVec_le_supTensor hcomp hA hω hx i) (le_supVec hcomp hq hω i)

/-- Any simultaneous solution of the upper and lower envelope TCPs solves
`SITCP(q(ω), A(ω), Ω)`. -/
theorem tcpSolutionSet_envelope_inter_subset_sitcpSolutionSet (hne : Ω.Nonempty)
    (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω) (hq : ContinuousOn q Ω) :
    Complementarity.tcpSolutionSet (supTensor A Ω) (supVec q Ω) ∩
        Complementarity.tcpSolutionSet (infTensor A Ω) (infVec q Ω) ⊆
      sitcpSolutionSet q A Ω := by
  rw [sitcpSolutionSet_eq_iInter hne]
  rintro x ⟨hx_sup, hx_inf⟩
  rw [Complementarity.mem_tcpSolutionSet] at hx_sup hx_inf
  simp only [Set.mem_iInter, Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff]
  intro ω hω
  have hx_nn : ∀ i, 0 ≤ x i := hx_inf.nonneg
  refine ⟨hx_nn, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (hx_inf.map_nonneg i).trans
      (tensorMulVec_infTensor_add_infVec_le hcomp hA hq hω hx_nn i)
  · have h_nonneg : 0 ≤ x i * (Complementarity.tensorMulVec (A ω) x + q ω) i :=
      mul_nonneg (hx_nn i) ((hx_inf.map_nonneg i).trans
        (tensorMulVec_infTensor_add_infVec_le hcomp hA hq hω hx_nn i))
    have h_le : x i * (Complementarity.tensorMulVec (A ω) x + q ω) i ≤
        x i * (Complementarity.tensorMulVec (supTensor A Ω) x + supVec q Ω) i :=
      mul_le_mul_of_nonneg_left
        (tensorMulVec_add_le_supTensor_add_supVec hcomp hA hq hω hx_nn i) (hx_nn i)
    exact le_antisymm (h_le.trans (hx_sup.mul_eq_zero i).le) h_nonneg

omit [TopologicalSpace ΩType] in
private lemma tensorMulVec_apply_eq_of_rowSubtensor_eq (hm : 1 ≤ m) {B C : (Fin m → ι) → ℝ}
    {i : ι} (hrow : Complementarity.rowSubtensor B i = Complementarity.rowSubtensor C i)
    (x : ι → ℝ) :
    Complementarity.tensorMulVec B x i = Complementarity.tensorMulVec C x i := by
  simp only [Complementarity.tensorMulVec_apply hm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hentry := congrFun hrow α
  simp only [Complementarity.rowSubtensor_apply hm] at hentry
  rw [hentry]

omit [TopologicalSpace ΩType] in
private lemma mem_tcpSolutionSet_of_rowSubtensor_eq (hm : 1 ≤ m) {B : (Fin m → ι) → ℝ}
    {r x : ι → ℝ} (hx : x ∈ sitcpSolutionSet q A Ω)
    (hrow : ∀ i : ι, ∃ ω ∈ Ω,
      Complementarity.rowSubtensor B i = Complementarity.rowSubtensor (A ω) i ∧ r i = q ω i) :
    x ∈ Complementarity.tcpSolutionSet B r := by
  rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff]
  have hcoord : ∀ i, 0 ≤ (Complementarity.tensorMulVec B x + r) i ∧
      x i * (Complementarity.tensorMulVec B x + r) i = 0 := fun i ↦ by
    obtain ⟨ω, hω, hB, hr⟩ := hrow i
    have heq : (Complementarity.tensorMulVec B x + r) i =
        (Complementarity.tensorMulVec (A ω) x + q ω) i := by
      simp only [Pi.add_apply, tensorMulVec_apply_eq_of_rowSubtensor_eq hm hB x, hr]
    rw [heq]
    exact ⟨(hx.isTCPSolution hω).map_nonneg i, (hx.isTCPSolution hω).mul_eq_zero i⟩
  exact ⟨hx.nonneg, fun i ↦ (hcoord i).1, fun i ↦ (hcoord i).2⟩

/-- When each row subtensor and `q`-coordinate attains its minimum and maximum at a common
parameter point in `Ω`, the SITCP solution set equals the intersection of the upper and lower
envelope TCP solution sets. -/
theorem sitcpSolutionSet_eq_tcpSolutionSet_envelope_inter (hm : 1 ≤ m) (hne : Ω.Nonempty)
    (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω) (hq : ContinuousOn q Ω)
    (hmin : ∀ i : ι, ∃ ω' ∈ Ω, Complementarity.rowSubtensor (infTensor A Ω) i =
        Complementarity.rowSubtensor (A ω') i ∧ infVec q Ω i = q ω' i)
    (hmax : ∀ i : ι, ∃ ωb ∈ Ω, Complementarity.rowSubtensor (supTensor A Ω) i =
        Complementarity.rowSubtensor (A ωb) i ∧ supVec q Ω i = q ωb i) :
    sitcpSolutionSet q A Ω =
      Complementarity.tcpSolutionSet (supTensor A Ω) (supVec q Ω) ∩
        Complementarity.tcpSolutionSet (infTensor A Ω) (infVec q Ω) :=
  Set.Subset.antisymm
    (fun _ hx ↦ ⟨mem_tcpSolutionSet_of_rowSubtensor_eq hm hx hmax,
      mem_tcpSolutionSet_of_rowSubtensor_eq hm hx hmin⟩)
    (tcpSolutionSet_envelope_inter_subset_sitcpSolutionSet hne hcomp hA hq)

end EnvelopeRelation

/-! ### Theorem 3.3 and Corollary 3.1: Semi-Infinite `S`-Tensors and Universal Feasibility -/

section SemiInfiniteSTensorFeasibility

variable {m : ℕ} {ι ΩType : Type*} [Fintype ι] [TopologicalSpace ΩType]
variable {A : ΩType → (Fin m → ι) → ℝ} {Ω : Set ΩType}

private lemma sitcpFeasibleSet_nonempty_of_isSemiInfiniteSTensor (hm : 2 ≤ m)
    (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω) (hS : IsSemiInfiniteSTensor A Ω)
    {q : ΩType → ι → ℝ} (hq : ContinuousOn q Ω) : (sitcpFeasibleSet q A Ω).Nonempty := by
  by_cases hne : Ω.Nonempty
  · by_cases hemp : IsEmpty ι
    · refine ⟨0, fun i ↦ isEmptyElim i, fun _ _ ↦
        ⟨fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩⟩
    · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hemp
      have huniv : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      obtain ⟨x, hx_pos, hAx_pos⟩ := hS
      have hmin : ∀ i : ι, ∃ ω ∈ Ω,
          IsMinOn (fun ω' ↦ Complementarity.tensorMulVec (A ω') x i) Ω ω := fun i ↦
        hcomp.exists_isMinOn hne
          ((continuous_apply i).comp_continuousOn (continuousOn_apply_tensorMulVec hA x))
      choose ω_ hω_mem hω_min using hmin
      let μ : ℝ := Finset.univ.inf' huniv fun i ↦ Complementarity.tensorMulVec (A (ω_ i)) x i
      have hμ_pos : 0 < μ :=
        (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hAx_pos (ω_ i) (hω_mem i) i
      have hμ_le : ∀ ω ∈ Ω, ∀ i : ι, μ ≤ Complementarity.tensorMulVec (A ω) x i := fun ω hω i ↦
        (Finset.inf'_le _ (Finset.mem_univ i)).trans (hω_min i hω)
      let M : ℝ := 1 + ∑ i : ι, |infVec q Ω i|
      have hM_pos : 0 < M := by positivity
      have hM_add : ∀ i : ι, 0 ≤ M + infVec q Ω i := fun i ↦ by
        have hle : |infVec q Ω i| ≤ ∑ j : ι, |infVec q Ω j| :=
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (infVec q Ω j)) (Finset.mem_univ i)
        linarith [neg_abs_le (infVec q Ω i)]
      have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      let c : ℝ := (M / μ) ^ (1 / ((m : ℝ) - 1))
      have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hM_pos hμ_pos) _
      have hc_pow : c ^ ((m : ℝ) - 1) = M / μ := by
        rw [← Real.rpow_mul (div_pos hM_pos hμ_pos).le, one_div_mul_cancel hm_pos.ne',
          Real.rpow_one]
      refine ⟨c • x, fun i ↦ mul_nonneg hc_pos.le (hx_pos i).le, fun ω hω ↦
        ⟨fun i ↦ mul_nonneg hc_pos.le (hx_pos i).le, fun i ↦ ?_⟩⟩
      have hhom := congrFun (Complementarity.isPosHomogeneousOfDeg_tensorMulVec hm1 (A ω) c
        hc_pos x (fun j ↦ (hx_pos j).le)) i
      simp only [Pi.smul_apply, smul_eq_mul, hc_pow] at hhom
      simp only [Pi.add_apply, hhom]
      calc
        0 ≤ M + infVec q Ω i := hM_add i
        _ = M / μ * μ + infVec q Ω i := by field_simp [hμ_pos.ne']
        _ ≤ M / μ * Complementarity.tensorMulVec (A ω) x i + q ω i :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hμ_le ω hω i) (div_pos hM_pos hμ_pos).le)
            (infVec_le hcomp hq hω i)
  · refine ⟨0, fun _ ↦ le_rfl, fun ω hω ↦ absurd ⟨ω, hω⟩ hne⟩

private lemma isSemiInfiniteSTensor_of_forall_continuousOn_feasible (hcomp : IsCompact Ω)
    (hA : ContinuousOn A Ω)
    (hfeas : ∀ q : ΩType → ι → ℝ, ContinuousOn q Ω → (sitcpFeasibleSet q A Ω).Nonempty) :
    IsSemiInfiniteSTensor A Ω := by
  obtain ⟨x, hx⟩ := hfeas (fun _ _ ↦ -1) continuousOn_const
  rw [mem_sitcpFeasibleSet] at hx
  have hK : IsCompact (Set.univ : Set Ω) := isCompact_iff_isCompact_univ.mp hcomp
  have hA_cont : Continuous (Ω.domRestrict A) := continuousOn_iff_continuous_domRestrict.mp hA
  let g : ℝ × Ω → ι → ℝ := fun z ↦
    Complementarity.tensorMulVec (Ω.domRestrict A z.2) (x + z.1 • fun _ ↦ 1)
  have hg1 : Continuous (fun z : ℝ × Ω ↦ Ω.domRestrict A z.2) := hA_cont.comp continuous_snd
  have hg2 : Continuous (fun z : ℝ × Ω ↦ x + z.1 • (fun _ : ι ↦ (1 : ℝ))) :=
    continuous_const.add (continuous_fst.smul continuous_const)
  have hg : Continuous g := Complementarity.continuous_tensorMulVec.comp (hg1.prodMk hg2)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, ∀ ω ∈ (Set.univ : Set Ω), 0 < g (t, ω) i := by
    refine Filter.eventually_all.mpr fun i ↦
      hK.eventually_forall_of_forall_eventually fun ω _ ↦ ?_
    have hpos0 : 0 < g (0, ω) i := by
      have h1 := (Complementarity.mem_tcpFeasibleSet.mp (hx.2 ω.1 ω.2)).2 i
      simp only [g, zero_smul, add_zero, Set.domRestrict_apply, Pi.add_apply] at h1 ⊢
      linarith
    exact ((continuous_apply i).comp hg).continuousAt.eventually (Ioi_mem_nhds hpos0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  have ht_dist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  refine ⟨x + (δ / 2) • fun _ ↦ 1, fun i ↦ ?_, fun ω hω i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    linarith [hx.1 i]
  · exact hδ ht_dist i ⟨ω, hω⟩ (Set.mem_univ _)

/-- For `2 ≤ m`, compact `Ω`, and continuous `A` on `Ω`, `A` is a semi-infinite `S`-tensor
relative to `Ω` if and only if `SITCP(q(ω), A(ω), Ω)` is feasible for every continuous `q` on
`Ω`. -/
theorem isSemiInfiniteSTensor_iff_forall_continuousOn_feasible (hm : 2 ≤ m)
    (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω) :
    IsSemiInfiniteSTensor A Ω ↔
      ∀ q : ΩType → ι → ℝ, ContinuousOn q Ω → (sitcpFeasibleSet q A Ω).Nonempty :=
  ⟨fun hS _ hq ↦ sitcpFeasibleSet_nonempty_of_isSemiInfiniteSTensor hm hcomp hA hS hq,
    fun hfeas ↦ isSemiInfiniteSTensor_of_forall_continuousOn_feasible hcomp hA hfeas⟩

/-- If the componentwise lower envelope `infTensor A Ω` is an `S`-tensor on compact `Ω` for
continuous `A`, then `A` is a semi-infinite `S`-tensor relative to `Ω`. -/
theorem isSemiInfiniteSTensor_of_isSTensor_infTensor (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω)
    (hS : Complementarity.IsSTensor (infTensor A Ω)) :
    IsSemiInfiniteSTensor A Ω := by
  obtain ⟨x, hx_pos, hinf_pos⟩ := Complementarity.isSTensor_iff.mp hS
  refine ⟨x, hx_pos, fun ω hω i ↦ ?_⟩
  exact (hinf_pos i).trans_le
    (tensorMulVec_infTensor_le hcomp hA hω (fun j ↦ (hx_pos j).le) i)

/-- If `2 ≤ m`, `Ω` is compact, `A` is continuous on `Ω`, and `infTensor A Ω` is an `S`-tensor,
then `SITCP(q(ω), A(ω), Ω)` is feasible for every continuous `q` on `Ω`. -/
theorem sitcpFeasibleSet_nonempty_of_isSTensor_infTensor (hm : 2 ≤ m)
    (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω)
    (hS : Complementarity.IsSTensor (infTensor A Ω)) :
    ∀ q : ΩType → ι → ℝ, ContinuousOn q Ω → (sitcpFeasibleSet q A Ω).Nonempty :=
  (isSemiInfiniteSTensor_iff_forall_continuousOn_feasible hm hcomp hA).mp
    (isSemiInfiniteSTensor_of_isSTensor_infTensor hcomp hA hS)

end SemiInfiniteSTensorFeasibility

end Papers.arxiv_2401_00189
