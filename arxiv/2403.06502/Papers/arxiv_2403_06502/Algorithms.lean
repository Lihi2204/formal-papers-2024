module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Lei Xin, Shreyas
   Sundaram, "Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine
   Adversaries", arXiv:2403.06502 (v1), https://arxiv.org/abs/2403.06502v1, DOI:
   https://doi.org/10.1109/TSIPN.2024.3379844. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06502.Defs

/-!
# Resilient Distributed Optimization Filtering Algorithms

This module formalizes the message reception model, distance-based and min-max filtering steps,
convex weight matrices, and iterative state/auxiliary dynamics of Simultaneous Distance-MinMax
Filtering Dynamics (`alg: DMM_filter`) and Simultaneous Distance Filtering Dynamics
(`alg: D_filter`) from Kuwaranancharoen, Xin, and Sundaram (`arXiv:2403.06502v1`).

## Main declarations

- `Papers.arxiv_2403_06502.receivedVec`: message reception under regular broadcast and
  potentially conflicting Byzantine transmissions.
- `Papers.arxiv_2403_06502.IsDistFilteredSet`,
  `Papers.arxiv_2403_06502.IsCoordMinMaxRemoved`,
  `Papers.arxiv_2403_06502.IsVecMinMaxFilteredSet`,
  `Papers.arxiv_2403_06502.IsScalarMinMaxFilteredSet`: distance and min-max filtering operators.
- `Papers.arxiv_2403_06502.IsSupportedWeight`: positive weight condition with lower bound `ω`
  (`asm: weight matrices`).
- `Papers.arxiv_2403_06502.IsAuxStep`, `Papers.arxiv_2403_06502.IsAuxTrajectory`:
  auxiliary point consensus dynamics.
- `Papers.arxiv_2403_06502.IsDMMStep`, `Papers.arxiv_2403_06502.IsDMMTrajectory`:
  Simultaneous Distance-MinMax Filtering Dynamics (`alg: DMM_filter`).
- `Papers.arxiv_2403_06502.IsDFStep`, `Papers.arxiv_2403_06502.IsDFTrajectory`:
  Simultaneous Distance Filtering Dynamics (`alg: D_filter`).
- `Papers.arxiv_2403_06502.IsApproxMinInit`: approximate local-minimizer initialization.

## Source correspondence

- `contents/sec-algorithm.tex`: `alg: DMM_filter`, `alg: D_filter`, and equations
  `\eqref{def: D-metric}`, `\eqref{eqn: X^mm}`, `\eqref{eqn: weight average}`,
  `\eqref{eqn: grad dynamic}`, and `\eqref{eqn: weight average y}`.
- `contents/sec-result.tex`: `asm: weight matrices`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2403_06502

/-! ### Message reception and resilient filtering operators -/

section Filters

variable {V : Type*}

/-- Value received by regular agent `i` from sender `j`: equals `state j` when `j ∉ A` is regular,
and equals the adversarial message `advMsg j i` sent from `j` to `i` when `j ∈ A` is Byzantine. -/
noncomputable def receivedVec {α : Type*} (A : Set V) (state : V → α) (advMsg : V → V → α)
    (i j : V) : α :=
  @ite _ (j ∈ A) (Classical.propDecidable (j ∈ A)) (advMsg j i) (state j)

lemma receivedVec_def {α : Type*} (A : Set V) (state : V → α) (advMsg : V → V → α) (i j : V) :
    receivedVec A state advMsg i j =
      @ite _ (j ∈ A) (Classical.propDecidable (j ∈ A)) (advMsg j i) (state j) := by rfl

@[simp]
theorem receivedVec_of_mem {α : Type*} {A : Set V} {state : V → α} {advMsg : V → V → α}
    {i j : V} (hj : j ∈ A) :
    receivedVec A state advMsg i j = advMsg j i := by
  simp [receivedVec, hj]

@[simp]
theorem receivedVec_of_notMem {α : Type*} {A : Set V} {state : V → α} {advMsg : V → V → α}
    {i j : V} (hj : j ∉ A) :
    receivedVec A state advMsg i j = state j := by
  simp [receivedVec, hj]

/-- Distance-based filter (`dist_filt`): removes up to `F` senders in `𝒩_i^{\mathrm{in}} ∪ {i}`
whose Euclidean distance `‖x_j - y_i‖` to `y_i` is strictly larger than `‖x_i - y_i‖`. -/
def IsDistFilteredSet {d : ℕ} (G : Digraph V) (F : ℕ) (yi : EuclideanSpace ℝ (Fin d))
    (xRecv : V → EuclideanSpace ℝ (Fin d)) (i : V) (Vdist : Set V) : Prop :=
  ∃ rem : Set V,
    IsUpperTrim (inClosedNeighborhood G i) (fun j ↦ ‖xRecv j - yi‖) i F rem ∧
      Vdist = inClosedNeighborhood G i \ rem

lemma isDistFilteredSet_def {d : ℕ} (G : Digraph V) (F : ℕ) (yi : EuclideanSpace ℝ (Fin d))
    (xRecv : V → EuclideanSpace ℝ (Fin d)) (i : V) (Vdist : Set V) :
    IsDistFilteredSet G F yi xRecv i Vdist =
      ∃ rem : Set V,
        IsUpperTrim (inClosedNeighborhood G i) (fun j ↦ ‖xRecv j - yi‖) i F rem ∧
          Vdist = inClosedNeighborhood G i \ rem := by rfl

@[simp]
theorem isDistFilteredSet_iff {d : ℕ} {G : Digraph V} {F : ℕ} {yi : EuclideanSpace ℝ (Fin d)}
    {xRecv : V → EuclideanSpace ℝ (Fin d)} {i : V} {Vdist : Set V} :
    IsDistFilteredSet G F yi xRecv i Vdist ↔
      ∃ rem : Set V,
        IsUpperTrim (inClosedNeighborhood G i) (fun j ↦ ‖xRecv j - yi‖) i F rem ∧
          Vdist = inClosedNeighborhood G i \ rem := by rfl

theorem IsDistFilteredSet.self_mem {d : ℕ} {G : Digraph V} {F : ℕ}
    {yi : EuclideanSpace ℝ (Fin d)} {xRecv : V → EuclideanSpace ℝ (Fin d)} {i : V} {Vdist : Set V}
    (h : IsDistFilteredSet G F yi xRecv i Vdist) : i ∈ Vdist := by
  rcases h with ⟨rem, hrem, rfl⟩
  exact ⟨self_mem_inClosedNeighborhood G i, hrem.notMem_self⟩

theorem IsDistFilteredSet.subset {d : ℕ} {G : Digraph V} {F : ℕ}
    {yi : EuclideanSpace ℝ (Fin d)} {xRecv : V → EuclideanSpace ℝ (Fin d)} {i : V} {Vdist : Set V}
    (h : IsDistFilteredSet G F yi xRecv i Vdist) : Vdist ⊆ inClosedNeighborhood G i := by
  rcases h with ⟨_, _, rfl⟩
  exact Set.sdiff_subset

/-- Two-sided scalar min-max removal set on `U` relative to `val i`. -/
def IsCoordMinMaxRemoved (U : Set V) (val : V → ℝ) (i : V) (F : ℕ) (Vrem : Set V) : Prop :=
  ∃ remHi remLo : Set V,
    IsUpperTrim U val i F remHi ∧ IsLowerTrim U val i F remLo ∧ Vrem = remHi ∪ remLo

lemma isCoordMinMaxRemoved_def (U : Set V) (val : V → ℝ) (i : V) (F : ℕ) (Vrem : Set V) :
    IsCoordMinMaxRemoved U val i F Vrem =
      ∃ remHi remLo : Set V,
        IsUpperTrim U val i F remHi ∧ IsLowerTrim U val i F remLo ∧ Vrem = remHi ∪ remLo := by rfl

@[simp]
theorem isCoordMinMaxRemoved_iff {U : Set V} {val : V → ℝ} {i : V} {F : ℕ} {Vrem : Set V} :
    IsCoordMinMaxRemoved U val i F Vrem ↔
      ∃ remHi remLo : Set V,
        IsUpperTrim U val i F remHi ∧ IsLowerTrim U val i F remLo ∧ Vrem = remHi ∪ remLo := by rfl

theorem IsCoordMinMaxRemoved.notMem_self {U : Set V} {val : V → ℝ} {i : V} {F : ℕ} {Vrem : Set V}
    (h : IsCoordMinMaxRemoved U val i F Vrem) : i ∉ Vrem := by
  rcases h with ⟨remHi, remLo, hHi, hLo, rfl⟩
  exact fun hm ↦ hm.elim hHi.notMem_self hLo.notMem_self

/-- Whole-vector min-max filter (`x_minmax_filt`): removes every sender in `Vdist` discarded in any
coordinate `ℓ : Fin d`. -/
def IsVecMinMaxFilteredSet {d : ℕ} (Vdist : Set V) (xRecv : V → EuclideanSpace ℝ (Fin d))
    (i : V) (F : ℕ) (Vmm : Set V) : Prop :=
  ∃ Vrem : Fin d → Set V,
    (∀ ℓ : Fin d, IsCoordMinMaxRemoved Vdist (fun j ↦ (xRecv j).ofLp ℓ) i F (Vrem ℓ)) ∧
      Vmm = Vdist \ ⋃ ℓ : Fin d, Vrem ℓ

lemma isVecMinMaxFilteredSet_def {d : ℕ} (Vdist : Set V) (xRecv : V → EuclideanSpace ℝ (Fin d))
    (i : V) (F : ℕ) (Vmm : Set V) :
    IsVecMinMaxFilteredSet Vdist xRecv i F Vmm =
      ∃ Vrem : Fin d → Set V,
        (∀ ℓ : Fin d, IsCoordMinMaxRemoved Vdist (fun j ↦ (xRecv j).ofLp ℓ) i F (Vrem ℓ)) ∧
          Vmm = Vdist \ ⋃ ℓ : Fin d, Vrem ℓ := by rfl

@[simp]
theorem isVecMinMaxFilteredSet_iff {d : ℕ} {Vdist : Set V}
    {xRecv : V → EuclideanSpace ℝ (Fin d)} {i : V} {F : ℕ} {Vmm : Set V} :
    IsVecMinMaxFilteredSet Vdist xRecv i F Vmm ↔
      ∃ Vrem : Fin d → Set V,
        (∀ ℓ : Fin d, IsCoordMinMaxRemoved Vdist (fun j ↦ (xRecv j).ofLp ℓ) i F (Vrem ℓ)) ∧
          Vmm = Vdist \ ⋃ ℓ : Fin d, Vrem ℓ := by rfl

theorem IsVecMinMaxFilteredSet.self_mem {d : ℕ} {Vdist : Set V}
    {xRecv : V → EuclideanSpace ℝ (Fin d)} {i : V} {F : ℕ} {Vmm : Set V}
    (hi : i ∈ Vdist) (h : IsVecMinMaxFilteredSet Vdist xRecv i F Vmm) : i ∈ Vmm := by
  rcases h with ⟨Vrem, hrem, rfl⟩
  refine ⟨hi, ?_⟩
  simp only [Set.mem_iUnion, not_exists]
  exact fun ℓ ↦ (hrem ℓ).notMem_self

theorem IsVecMinMaxFilteredSet.subset_dist {d : ℕ} {Vdist : Set V}
    {xRecv : V → EuclideanSpace ℝ (Fin d)} {i : V} {F : ℕ} {Vmm : Set V}
    (h : IsVecMinMaxFilteredSet Vdist xRecv i F Vmm) : Vmm ⊆ Vdist := by
  rcases h with ⟨_, _, rfl⟩
  exact Set.sdiff_subset

/-- Coordinate-wise auxiliary min-max filter (`y_minmax_filt`) along a single coordinate. -/
def IsScalarMinMaxFilteredSet (G : Digraph V) (F : ℕ) (yCoordRecv : V → ℝ) (i : V)
    (Ymm : Set V) : Prop :=
  ∃ Vrem : Set V,
    IsCoordMinMaxRemoved (inClosedNeighborhood G i) yCoordRecv i F Vrem ∧
      Ymm = inClosedNeighborhood G i \ Vrem

lemma isScalarMinMaxFilteredSet_def (G : Digraph V) (F : ℕ) (yCoordRecv : V → ℝ) (i : V)
    (Ymm : Set V) :
    IsScalarMinMaxFilteredSet G F yCoordRecv i Ymm =
      ∃ Vrem : Set V,
        IsCoordMinMaxRemoved (inClosedNeighborhood G i) yCoordRecv i F Vrem ∧
          Ymm = inClosedNeighborhood G i \ Vrem := by rfl

@[simp]
theorem isScalarMinMaxFilteredSet_iff {G : Digraph V} {F : ℕ} {yCoordRecv : V → ℝ} {i : V}
    {Ymm : Set V} :
    IsScalarMinMaxFilteredSet G F yCoordRecv i Ymm ↔
      ∃ Vrem : Set V,
        IsCoordMinMaxRemoved (inClosedNeighborhood G i) yCoordRecv i F Vrem ∧
          Ymm = inClosedNeighborhood G i \ Vrem := by rfl

theorem IsScalarMinMaxFilteredSet.self_mem {G : Digraph V} {F : ℕ} {yCoordRecv : V → ℝ} {i : V}
    {Ymm : Set V} (h : IsScalarMinMaxFilteredSet G F yCoordRecv i Ymm) : i ∈ Ymm := by
  rcases h with ⟨Vrem, hrem, rfl⟩
  exact ⟨self_mem_inClosedNeighborhood G i, hrem.notMem_self⟩

theorem IsScalarMinMaxFilteredSet.subset {G : Digraph V} {F : ℕ} {yCoordRecv : V → ℝ} {i : V}
    {Ymm : Set V} (h : IsScalarMinMaxFilteredSet G F yCoordRecv i Ymm) :
    Ymm ⊆ inClosedNeighborhood G i := by
  rcases h with ⟨_, _, rfl⟩
  exact Set.sdiff_subset

/-- Approximate local-minimizer initialization (`Lines 1–2` of `alg: DMM_filter`): each regular
agent `i ∈ Aᶜ` computes `x̂_i^*` within `ε^* ≥ 0` of a true local minimizer `x_i^*` of `f_i` and
sets `x_i[0] = y_i[0] = x̂_i^*`. -/
def IsApproxMinInit {d : ℕ} (A : Set V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar xHat : V → EuclideanSpace ℝ (Fin d)) (εStar : ℝ)
    (x0 y0 : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ εStar ∧
    ∀ i ∈ Aᶜ, IsMinOn (f i) Set.univ (xStar i) ∧
      ‖xHat i - xStar i‖ ≤ εStar ∧ x0 i = xHat i ∧ y0 i = xHat i

lemma isApproxMinInit_def {d : ℕ} (A : Set V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar xHat : V → EuclideanSpace ℝ (Fin d)) (εStar : ℝ)
    (x0 y0 : V → EuclideanSpace ℝ (Fin d)) :
    IsApproxMinInit A f xStar xHat εStar x0 y0 =
      (0 ≤ εStar ∧
        ∀ i ∈ Aᶜ, IsMinOn (f i) Set.univ (xStar i) ∧
          ‖xHat i - xStar i‖ ≤ εStar ∧ x0 i = xHat i ∧ y0 i = xHat i) := by rfl

@[simp]
theorem isApproxMinInit_iff {d : ℕ} {A : Set V} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar xHat : V → EuclideanSpace ℝ (Fin d)} {εStar : ℝ}
    {x0 y0 : V → EuclideanSpace ℝ (Fin d)} :
    IsApproxMinInit A f xStar xHat εStar x0 y0 ↔
      0 ≤ εStar ∧
        ∀ i ∈ Aᶜ, IsMinOn (f i) Set.univ (xStar i) ∧
          ‖xHat i - xStar i‖ ≤ εStar ∧ x0 i = xHat i ∧ y0 i = xHat i := by rfl

end Filters

/-! ### Weight vectors and distributed optimization dynamics -/

section Dynamics

variable {V : Type*} [Fintype V] {d : ℕ}

/-- Convex weight assignment supported on `S` with lower bound `ω` on every surviving sender. -/
def IsSupportedWeight (ω : ℝ) (S : Set V) (w : V → ℝ) : Prop :=
  (∀ j : V, 0 ≤ w j) ∧
    (∀ j : V, 0 < w j ↔ j ∈ S) ∧
    (∑ j : V, w j = 1) ∧
    ∀ j ∈ S, ω ≤ w j

lemma isSupportedWeight_def (ω : ℝ) (S : Set V) (w : V → ℝ) :
    IsSupportedWeight ω S w =
      ((∀ j : V, 0 ≤ w j) ∧
        (∀ j : V, 0 < w j ↔ j ∈ S) ∧
        (∑ j : V, w j = 1) ∧
        ∀ j ∈ S, ω ≤ w j) := by rfl

@[simp]
theorem isSupportedWeight_iff {ω : ℝ} {S : Set V} {w : V → ℝ} :
    IsSupportedWeight ω S w ↔
      (∀ j : V, 0 ≤ w j) ∧
        (∀ j : V, 0 < w j ↔ j ∈ S) ∧
        (∑ j : V, w j = 1) ∧
        ∀ j ∈ S, ω ≤ w j := by rfl

theorem IsSupportedWeight.eq_zero_of_notMem {ω : ℝ} {S : Set V} {w : V → ℝ}
    (hw : IsSupportedWeight ω S w) {j : V} (hj : j ∉ S) : w j = 0 :=
  le_antisymm (le_of_not_gt fun hpos ↦ hj ((hw.2.1 j).mp hpos)) (hw.1 j)

theorem IsSupportedWeight.le_one {ω : ℝ} {S : Set V} {w : V → ℝ}
    (hw : IsSupportedWeight ω S w) (j : V) : w j ≤ 1 := by
  rw [← hw.2.2.1]
  exact Finset.single_le_sum (fun q _ ↦ hw.1 q) (Finset.mem_univ j)

theorem IsSupportedWeight.omega_le_one {ω : ℝ} {S : Set V} {w : V → ℝ}
    (hw : IsSupportedWeight ω S w) {j : V} (hj : j ∈ S) : ω ≤ 1 :=
  (hw.2.2.2 j hj).trans (hw.le_one j)

/-- One-step auxiliary point update (`y_minmax_filt` followed by `y_weighted_average`) for all
regular agents `i ∈ Aᶜ` across all coordinates `ℓ : Fin d`. -/
def IsAuxStep (G : Digraph V) (A : Set V) (F : ℕ) (ω : ℝ)
    (yk yNext : V → EuclideanSpace ℝ (Fin d))
    (yAdvk : V → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i ∈ Aᶜ, ∀ ℓ : Fin d, ∃ (Ymm : Set V) (wy : V → ℝ),
    IsScalarMinMaxFilteredSet G F (fun j ↦ (receivedVec A yk yAdvk i j).ofLp ℓ) i Ymm ∧
      IsSupportedWeight ω Ymm wy ∧
      (yNext i).ofLp ℓ = ∑ j : V, wy j * (receivedVec A yk yAdvk i j).ofLp ℓ

lemma isAuxStep_def (G : Digraph V) (A : Set V) (F : ℕ) (ω : ℝ)
    (yk yNext : V → EuclideanSpace ℝ (Fin d))
    (yAdvk : V → V → EuclideanSpace ℝ (Fin d)) :
    IsAuxStep G A F ω yk yNext yAdvk =
      ∀ i ∈ Aᶜ, ∀ ℓ : Fin d, ∃ (Ymm : Set V) (wy : V → ℝ),
        IsScalarMinMaxFilteredSet G F (fun j ↦ (receivedVec A yk yAdvk i j).ofLp ℓ) i Ymm ∧
          IsSupportedWeight ω Ymm wy ∧
          (yNext i).ofLp ℓ = ∑ j : V, wy j * (receivedVec A yk yAdvk i j).ofLp ℓ := by rfl

@[simp]
theorem isAuxStep_iff {G : Digraph V} {A : Set V} {F : ℕ} {ω : ℝ}
    {yk yNext : V → EuclideanSpace ℝ (Fin d)} {yAdvk : V → V → EuclideanSpace ℝ (Fin d)} :
    IsAuxStep G A F ω yk yNext yAdvk ↔
      ∀ i ∈ Aᶜ, ∀ ℓ : Fin d, ∃ (Ymm : Set V) (wy : V → ℝ),
        IsScalarMinMaxFilteredSet G F (fun j ↦ (receivedVec A yk yAdvk i j).ofLp ℓ) i Ymm ∧
          IsSupportedWeight ω Ymm wy ∧
          (yNext i).ofLp ℓ = ∑ j : V, wy j * (receivedVec A yk yAdvk i j).ofLp ℓ := by rfl

/-- Auxiliary point trajectory `{y_i[k]}_{k ∈ ℕ}` with weight lower bound `ω > 0`. -/
def IsAuxTrajectory (G : Digraph V) (A : Set V) (F : ℕ) (ω : ℝ)
    (y : ℕ → V → EuclideanSpace ℝ (Fin d))
    (yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < ω ∧ ∀ k : ℕ, IsAuxStep G A F ω (y k) (y (k + 1)) (yAdv k)

lemma isAuxTrajectory_def (G : Digraph V) (A : Set V) (F : ℕ) (ω : ℝ)
    (y : ℕ → V → EuclideanSpace ℝ (Fin d))
    (yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)) :
    IsAuxTrajectory G A F ω y yAdv =
      (0 < ω ∧ ∀ k : ℕ, IsAuxStep G A F ω (y k) (y (k + 1)) (yAdv k)) := by rfl

@[simp]
theorem isAuxTrajectory_iff {G : Digraph V} {A : Set V} {F : ℕ} {ω : ℝ}
    {y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)} :
    IsAuxTrajectory G A F ω y yAdv ↔
      0 < ω ∧ ∀ k : ℕ, IsAuxStep G A F ω (y k) (y (k + 1)) (yAdv k) := by rfl

/-- One iteration of Simultaneous Distance-MinMax Filtering Dynamics (`alg: DMM_filter`). -/
def IsDMMStep (G : Digraph V) (A : Set V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηk : ℝ) (F : ℕ) (ω : ℝ)
    (xk zk gk yk xNext yNext : V → EuclideanSpace ℝ (Fin d))
    (xAdvk yAdvk : V → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsAuxStep G A F ω yk yNext yAdvk ∧
    ∀ i ∈ Aᶜ,
      (∃ (Vdist Vmm : Set V) (wx : V → ℝ),
        IsDistFilteredSet G F (yk i) (receivedVec A xk xAdvk i) i Vdist ∧
          IsVecMinMaxFilteredSet Vdist (receivedVec A xk xAdvk i) i F Vmm ∧
          IsSupportedWeight ω Vmm wx ∧
          zk i = ∑ j : V, wx j • receivedVec A xk xAdvk i j) ∧
      gk i ∈ euclideanSubdiff (f i) (zk i) ∧
      xNext i = zk i - ηk • gk i

lemma isDMMStep_def (G : Digraph V) (A : Set V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηk : ℝ) (F : ℕ) (ω : ℝ)
    (xk zk gk yk xNext yNext : V → EuclideanSpace ℝ (Fin d))
    (xAdvk yAdvk : V → V → EuclideanSpace ℝ (Fin d)) :
    IsDMMStep G A f ηk F ω xk zk gk yk xNext yNext xAdvk yAdvk =
      (IsAuxStep G A F ω yk yNext yAdvk ∧
        ∀ i ∈ Aᶜ,
          (∃ (Vdist Vmm : Set V) (wx : V → ℝ),
            IsDistFilteredSet G F (yk i) (receivedVec A xk xAdvk i) i Vdist ∧
              IsVecMinMaxFilteredSet Vdist (receivedVec A xk xAdvk i) i F Vmm ∧
              IsSupportedWeight ω Vmm wx ∧
              zk i = ∑ j : V, wx j • receivedVec A xk xAdvk i j) ∧
          gk i ∈ euclideanSubdiff (f i) (zk i) ∧
          xNext i = zk i - ηk • gk i) := by rfl

@[simp]
theorem isDMMStep_iff {G : Digraph V} {A : Set V} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {ηk : ℝ} {F : ℕ} {ω : ℝ} {xk zk gk yk xNext yNext : V → EuclideanSpace ℝ (Fin d)}
    {xAdvk yAdvk : V → V → EuclideanSpace ℝ (Fin d)} :
    IsDMMStep G A f ηk F ω xk zk gk yk xNext yNext xAdvk yAdvk ↔
      IsAuxStep G A F ω yk yNext yAdvk ∧
        ∀ i ∈ Aᶜ,
          (∃ (Vdist Vmm : Set V) (wx : V → ℝ),
            IsDistFilteredSet G F (yk i) (receivedVec A xk xAdvk i) i Vdist ∧
              IsVecMinMaxFilteredSet Vdist (receivedVec A xk xAdvk i) i F Vmm ∧
              IsSupportedWeight ω Vmm wx ∧
              zk i = ∑ j : V, wx j • receivedVec A xk xAdvk i j) ∧
          gk i ∈ euclideanSubdiff (f i) (zk i) ∧
          xNext i = zk i - ηk • gk i := by rfl

/-- Full trajectory of Simultaneous Distance-MinMax Filtering Dynamics (`alg: DMM_filter`). -/
def IsDMMTrajectory (G : Digraph V) (A : Set V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℕ → ℝ) (F : ℕ) (ω : ℝ)
    (x z g y : ℕ → V → EuclideanSpace ℝ (Fin d))
    (xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < ω ∧ ∀ k : ℕ, IsDMMStep G A f (η k) F ω
    (x k) (z k) (g k) (y k) (x (k + 1)) (y (k + 1)) (xAdv k) (yAdv k)

lemma isDMMTrajectory_def (G : Digraph V) (A : Set V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℕ → ℝ) (F : ℕ) (ω : ℝ)
    (x z g y : ℕ → V → EuclideanSpace ℝ (Fin d))
    (xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)) :
    IsDMMTrajectory G A f η F ω x z g y xAdv yAdv =
      (0 < ω ∧ ∀ k : ℕ, IsDMMStep G A f (η k) F ω
        (x k) (z k) (g k) (y k) (x (k + 1)) (y (k + 1)) (xAdv k) (yAdv k)) := by rfl

@[simp]
theorem isDMMTrajectory_iff {G : Digraph V} {A : Set V} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {η : ℕ → ℝ} {F : ℕ} {ω : ℝ} {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)} :
    IsDMMTrajectory G A f η F ω x z g y xAdv yAdv ↔
      0 < ω ∧ ∀ k : ℕ, IsDMMStep G A f (η k) F ω
        (x k) (z k) (g k) (y k) (x (k + 1)) (y (k + 1)) (xAdv k) (yAdv k) := by rfl

theorem IsDMMTrajectory.isAuxTrajectory {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {F : ℕ} {ω : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    (h : IsDMMTrajectory G A f η F ω x z g y xAdv yAdv) :
    IsAuxTrajectory G A F ω y yAdv :=
  ⟨h.1, fun k ↦ (h.2 k).1⟩

/-- One iteration of Simultaneous Distance Filtering Dynamics (`alg: D_filter`). -/
def IsDFStep (G : Digraph V) (A : Set V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηk : ℝ) (F : ℕ) (ω : ℝ)
    (xk zk gk yk xNext yNext : V → EuclideanSpace ℝ (Fin d))
    (xAdvk yAdvk : V → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsAuxStep G A F ω yk yNext yAdvk ∧
    ∀ i ∈ Aᶜ,
      (∃ (Vdist : Set V) (wx : V → ℝ),
        IsDistFilteredSet G F (yk i) (receivedVec A xk xAdvk i) i Vdist ∧
          IsSupportedWeight ω Vdist wx ∧
          zk i = ∑ j : V, wx j • receivedVec A xk xAdvk i j) ∧
      gk i ∈ euclideanSubdiff (f i) (zk i) ∧
      xNext i = zk i - ηk • gk i

lemma isDFStep_def (G : Digraph V) (A : Set V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηk : ℝ) (F : ℕ) (ω : ℝ)
    (xk zk gk yk xNext yNext : V → EuclideanSpace ℝ (Fin d))
    (xAdvk yAdvk : V → V → EuclideanSpace ℝ (Fin d)) :
    IsDFStep G A f ηk F ω xk zk gk yk xNext yNext xAdvk yAdvk =
      (IsAuxStep G A F ω yk yNext yAdvk ∧
        ∀ i ∈ Aᶜ,
          (∃ (Vdist : Set V) (wx : V → ℝ),
            IsDistFilteredSet G F (yk i) (receivedVec A xk xAdvk i) i Vdist ∧
              IsSupportedWeight ω Vdist wx ∧
              zk i = ∑ j : V, wx j • receivedVec A xk xAdvk i j) ∧
          gk i ∈ euclideanSubdiff (f i) (zk i) ∧
          xNext i = zk i - ηk • gk i) := by rfl

@[simp]
theorem isDFStep_iff {G : Digraph V} {A : Set V} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {ηk : ℝ} {F : ℕ} {ω : ℝ} {xk zk gk yk xNext yNext : V → EuclideanSpace ℝ (Fin d)}
    {xAdvk yAdvk : V → V → EuclideanSpace ℝ (Fin d)} :
    IsDFStep G A f ηk F ω xk zk gk yk xNext yNext xAdvk yAdvk ↔
      IsAuxStep G A F ω yk yNext yAdvk ∧
        ∀ i ∈ Aᶜ,
          (∃ (Vdist : Set V) (wx : V → ℝ),
            IsDistFilteredSet G F (yk i) (receivedVec A xk xAdvk i) i Vdist ∧
              IsSupportedWeight ω Vdist wx ∧
              zk i = ∑ j : V, wx j • receivedVec A xk xAdvk i j) ∧
          gk i ∈ euclideanSubdiff (f i) (zk i) ∧
          xNext i = zk i - ηk • gk i := by rfl

/-- Full trajectory of Simultaneous Distance Filtering Dynamics (`alg: D_filter`). -/
def IsDFTrajectory (G : Digraph V) (A : Set V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℕ → ℝ) (F : ℕ) (ω : ℝ)
    (x z g y : ℕ → V → EuclideanSpace ℝ (Fin d))
    (xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < ω ∧ ∀ k : ℕ, IsDFStep G A f (η k) F ω
    (x k) (z k) (g k) (y k) (x (k + 1)) (y (k + 1)) (xAdv k) (yAdv k)

lemma isDFTrajectory_def (G : Digraph V) (A : Set V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℕ → ℝ) (F : ℕ) (ω : ℝ)
    (x z g y : ℕ → V → EuclideanSpace ℝ (Fin d))
    (xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)) :
    IsDFTrajectory G A f η F ω x z g y xAdv yAdv =
      (0 < ω ∧ ∀ k : ℕ, IsDFStep G A f (η k) F ω
        (x k) (z k) (g k) (y k) (x (k + 1)) (y (k + 1)) (xAdv k) (yAdv k)) := by rfl

@[simp]
theorem isDFTrajectory_iff {G : Digraph V} {A : Set V} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {η : ℕ → ℝ} {F : ℕ} {ω : ℝ} {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)} :
    IsDFTrajectory G A f η F ω x z g y xAdv yAdv ↔
      0 < ω ∧ ∀ k : ℕ, IsDFStep G A f (η k) F ω
        (x k) (z k) (g k) (y k) (x (k + 1)) (y (k + 1)) (xAdv k) (yAdv k) := by rfl

theorem IsDFTrajectory.isAuxTrajectory {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {F : ℕ} {ω : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    (h : IsDFTrajectory G A f η F ω x z g y xAdv yAdv) :
    IsAuxTrajectory G A F ω y yAdv :=
  ⟨h.1, fun k ↦ (h.2 k).1⟩

end Dynamics

end Papers.arxiv_2403_06502
