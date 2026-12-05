module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Salcedo, "Reduction of unitary
   operators, quantum graphs and quantum channels", arXiv:2407.19536 (v1),
   https://arxiv.org/abs/2407.19536v1, DOI: https://doi.org/10.1088/1751-8121/ada2c8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19536.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Unitary Networks

This module formalizes unitary networks from Section 2.5 of the paper, building the direct-sum
network spaces, internal/external sector decompositions, dimension constraints, nodewise
`ReductionSystem` characterization, and the two-node instantiation.

## Main declarations

* `Papers.arxiv_2407_19536.NetworkDomainNode`,
  `Papers.arxiv_2407_19536.NetworkCodomainNode`, `Papers.arxiv_2407_19536.NetworkDomain`,
  `Papers.arxiv_2407_19536.NetworkCodomain` — direct-sum Hilbert spaces over nodes and sectors.
* `Papers.arxiv_2407_19536.networkTotalUnitary`,
  `Papers.arxiv_2407_19536.networkConnection`,
  `Papers.arxiv_2407_19536.unitaryNetwork` — assembled node unitaries, internal connections,
  and reduced network operator.
* `Papers.arxiv_2407_19536.network_internal_finrank_eq`,
  `Papers.arxiv_2407_19536.network_node_finrank_sum_eq` — dimension balance equations.
* `Papers.arxiv_2407_19536.unitaryNetwork_apply_iff` — nodewise reduction equations.
* `Papers.arxiv_2407_19536.fig2TwoNodeNetwork`,
  `Papers.arxiv_2407_19536.fig2TwoNodeNetwork_apply_iff` — two-node network instantiation.

## Source correspondence

* `paper.v2.tex` Section 2.5, Definition 2 (`df:2`, lines 1523-1573), dimension conditions
  (lines 1584-1591), vanishing-sector footnote (lines 1577-1578), and Figure 2 (`FIG2.pdf`,
  `fig:2`, lines 1511-1521), `arXiv:2407.19536v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19536

open scoped InnerProductSpace

section NetworkSpaces

variable {ι : Type*} [Fintype ι]

/-- Domain Hilbert space `⊕_β H_{αβ}` at node `α`, where `none` indexes the external sector
and `some β` indexes internal incoming flow from node `β`. -/
abbrev NetworkDomainNode (H_sub : ι → Option ι → Type*) (α : ι) : Type _ :=
  PiLp 2 (fun β : Option ι ↦ H_sub α β)

/-- Codomain Hilbert space `⊕_β F_{βα}` at node `α`, where `none` indexes the external sector
and `some β` indexes internal outgoing flow to node `β`. -/
abbrev NetworkCodomainNode (F_sub : Option ι → ι → Type*) (α : ι) : Type _ :=
  PiLp 2 (fun β : Option ι ↦ F_sub β α)

/-- Total domain Hilbert space `⊕_α H^{(α)}` of a unitary network. -/
abbrev NetworkDomain (H_sub : ι → Option ι → Type*) : Type _ :=
  PiLp 2 (NetworkDomainNode H_sub)

/-- Total codomain Hilbert space `⊕_α F^{(α)}` of a unitary network. -/
abbrev NetworkCodomain (F_sub : Option ι → ι → Type*) : Type _ :=
  PiLp 2 (NetworkCodomainNode F_sub)

end NetworkSpaces

section NetworkOperators

variable {ι : Type*} [Fintype ι]
  (H_sub : ι → Option ι → Type*) (F_sub : Option ι → ι → Type*)
  [∀ α β, NormedAddCommGroup (H_sub α β)] [∀ α β, InnerProductSpace ℂ (H_sub α β)]
  [∀ α β, NormedAddCommGroup (F_sub α β)] [∀ α β, InnerProductSpace ℂ (F_sub α β)]

/-- Total unitary operator `U = ⊕_α U_α` assembled from node unitaries. -/
noncomputable def networkTotalUnitary {H_sub : ι → Option ι → Type*}
    {F_sub : Option ι → ι → Type*}
    [∀ α β, NormedAddCommGroup (H_sub α β)] [∀ α β, InnerProductSpace ℂ (H_sub α β)]
    [∀ α β, NormedAddCommGroup (F_sub α β)] [∀ α β, InnerProductSpace ℂ (F_sub α β)]
    (U_node : ∀ α : ι, NetworkDomainNode H_sub α ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub α) :
    NetworkDomain H_sub ≃ₗᵢ[ℂ] NetworkCodomain F_sub :=
  LinearIsometryEquiv.piLpCongrRight 2 U_node

theorem networkTotalUnitary_def {H_sub : ι → Option ι → Type*} {F_sub : Option ι → ι → Type*}
    [∀ α β, NormedAddCommGroup (H_sub α β)] [∀ α β, InnerProductSpace ℂ (H_sub α β)]
    [∀ α β, NormedAddCommGroup (F_sub α β)] [∀ α β, InnerProductSpace ℂ (F_sub α β)]
    (U_node : ∀ α : ι, NetworkDomainNode H_sub α ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub α) :
    networkTotalUnitary U_node = LinearIsometryEquiv.piLpCongrRight 2 U_node := by rfl

@[simp]
theorem networkTotalUnitary_apply {H_sub : ι → Option ι → Type*} {F_sub : Option ι → ι → Type*}
    [∀ α β, NormedAddCommGroup (H_sub α β)] [∀ α β, InnerProductSpace ℂ (H_sub α β)]
    [∀ α β, NormedAddCommGroup (F_sub α β)] [∀ α β, InnerProductSpace ℂ (F_sub α β)]
    (U_node : ∀ α : ι, NetworkDomainNode H_sub α ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub α)
    (x : NetworkDomain H_sub) (α : ι) :
    networkTotalUnitary U_node x α = U_node α (x α) := by rfl

@[simp]
theorem networkTotalUnitary_symm_apply {H_sub : ι → Option ι → Type*}
    {F_sub : Option ι → ι → Type*}
    [∀ α β, NormedAddCommGroup (H_sub α β)] [∀ α β, InnerProductSpace ℂ (H_sub α β)]
    [∀ α β, NormedAddCommGroup (F_sub α β)] [∀ α β, InnerProductSpace ℂ (F_sub α β)]
    (U_node : ∀ α : ι, NetworkDomainNode H_sub α ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub α)
    (y : NetworkCodomain F_sub) (α : ι) :
    (networkTotalUnitary U_node).symm y α = (U_node α).symm (y α) := by rfl

/-- Internal domain subspace `H₁ = ⊕_{α, β} H_{αβ}` (vanishing on external `none` sectors). -/
def networkInternalH : Submodule ℂ (NetworkDomain H_sub) where
  carrier := {x : NetworkDomain H_sub | ∀ α, x α none = 0}
  zero_mem' := fun _ ↦ rfl
  add_mem' hx hy α := by simp [hx α, hy α]
  smul_mem' c x hx α := by simp [hx α]

omit [Fintype ι] in
theorem networkInternalH_def :
    (networkInternalH H_sub : Set (NetworkDomain H_sub)) = {x | ∀ α, x α none = 0} := by rfl

omit [Fintype ι] in
@[simp]
theorem mem_networkInternalH_iff (x : NetworkDomain H_sub) :
    x ∈ networkInternalH H_sub ↔ ∀ α, x α none = 0 := Iff.rfl

/-- Internal codomain subspace `F₁ = ⊕_{α, β} F_{αβ}` (vanishing on external `none` sectors). -/
def networkInternalF : Submodule ℂ (NetworkCodomain F_sub) where
  carrier := {y : NetworkCodomain F_sub | ∀ α, y α none = 0}
  zero_mem' := fun _ ↦ rfl
  add_mem' hx hy α := by simp [hx α, hy α]
  smul_mem' c y hy α := by simp [hy α]

omit [Fintype ι] in
theorem networkInternalF_def :
    (networkInternalF F_sub : Set (NetworkCodomain F_sub)) = {y | ∀ α, y α none = 0} := by rfl

omit [Fintype ι] in
@[simp]
theorem mem_networkInternalF_iff (y : NetworkCodomain F_sub) :
    y ∈ networkInternalF F_sub ↔ ∀ α, y α none = 0 := Iff.rfl

omit [∀ α β, InnerProductSpace ℂ (H_sub α β)] in
private theorem norm_sq_networkDomain (x : NetworkDomain H_sub) :
    ‖x‖ ^ 2 = ∑ α : ι, (‖x α none‖ ^ 2 + ∑ β : ι, ‖x α (some β)‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]

omit [∀ α β, InnerProductSpace ℂ (F_sub α β)] in
private theorem norm_sq_networkCodomain (y : NetworkCodomain F_sub) :
    ‖y‖ ^ 2 = ∑ α : ι, (‖y α none‖ ^ 2 + ∑ β : ι, ‖y α (some β)‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]

theorem mem_networkInternalH_orthogonal_iff (x : NetworkDomain H_sub) :
    x ∈ (networkInternalH H_sub)ᗮ ↔ ∀ α β, x α (some β) = 0 := by
  classical
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hx α₀ β₀
    let z : NetworkDomain H_sub :=
      PiLp.single 2 α₀ (PiLp.single 2 (some β₀) (x α₀ (some β₀)))
    have hz : z ∈ networkInternalH H_sub := fun α ↦ by
      by_cases hα : α = α₀
      · subst hα
        simp [z]
      · simp [z, hα]
    have h0 := hx z hz
    have hinner : ⟪z, x⟫_ℂ = ⟪x α₀ (some β₀), x α₀ (some β₀)⟫_ℂ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single α₀]
      · rw [PiLp.inner_apply, Finset.sum_eq_single (some β₀)]
        · simp [z]
        · intro γ _ hγ
          have hzγ : z α₀ γ = 0 := by simp [z, hγ]
          rw [hzγ, inner_zero_left]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · intro α _ hα
        have hzα : z α = 0 := by simp [z, hα]
        rw [hzα, inner_zero_left]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hinner, inner_self_eq_zero] at h0
    exact h0
  · intro hx z hz
    simp only [PiLp.inner_apply, Fintype.sum_option]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [hz α, inner_zero_left, zero_add]
    exact Finset.sum_eq_zero fun β _ ↦ by rw [hx α β, inner_zero_right]

theorem mem_networkInternalF_orthogonal_iff (y : NetworkCodomain F_sub) :
    y ∈ (networkInternalF F_sub)ᗮ ↔ ∀ α β, y α (some β) = 0 := by
  classical
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hy α₀ β₀
    let z : NetworkCodomain F_sub :=
      PiLp.single 2 α₀ (PiLp.single 2 (some β₀) (y α₀ (some β₀)))
    have hz : z ∈ networkInternalF F_sub := fun α ↦ by
      by_cases hα : α = α₀
      · subst hα
        simp [z]
      · simp [z, hα]
    have h0 := hy z hz
    have hinner : ⟪z, y⟫_ℂ = ⟪y α₀ (some β₀), y α₀ (some β₀)⟫_ℂ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single α₀]
      · rw [PiLp.inner_apply, Finset.sum_eq_single (some β₀)]
        · simp [z]
        · intro γ _ hγ
          have hzγ : z α₀ γ = 0 := by simp [z, hγ]
          rw [hzγ, inner_zero_left]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · intro α _ hα
        have hzα : z α = 0 := by simp [z, hα]
        rw [hzα, inner_zero_left]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hinner, inner_self_eq_zero] at h0
    exact h0
  · intro hy z hz
    simp only [PiLp.inner_apply, Fintype.sum_option]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [hz α, inner_zero_left, zero_add]
    exact Finset.sum_eq_zero fun β _ ↦ by rw [hy α β, inner_zero_right]

/-- Canonical identification of the external domain `(networkInternalH H_sub)ᗮ` with
`⊕_α H_{α 0}`. -/
noncomputable def networkExternalHEquiv [DecidableEq ι] :
    ↥(networkInternalH H_sub)ᗮ ≃ₗᵢ[ℂ] PiLp 2 (fun α : ι ↦ H_sub α none) where
  toFun x := WithLp.toLp 2 (fun α ↦ (x : NetworkDomain H_sub) α none)
  invFun v := ⟨WithLp.toLp 2 (fun α ↦ PiLp.single 2 (none : Option ι) (v α)),
    (mem_networkInternalH_orthogonal_iff H_sub _).mpr fun α β ↦ by simp⟩
  left_inv x := Subtype.ext <| PiLp.ext fun α ↦ PiLp.ext fun γ ↦ by
    cases γ with
    | none => simp
    | some β => simp [((mem_networkInternalH_orthogonal_iff H_sub _).mp x.2) α β]
  right_inv v := PiLp.ext fun α ↦ by simp
  map_add' x y := PiLp.ext fun α ↦ rfl
  map_smul' c x := PiLp.ext fun α ↦ rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      ← Submodule.norm_coe, norm_sq_networkDomain]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have h0 : ∀ β, (x : NetworkDomain H_sub) α (some β) = 0 :=
      ((mem_networkInternalH_orthogonal_iff H_sub _).mp x.2) α
    simp [h0]

@[simp]
theorem networkExternalHEquiv_apply [DecidableEq ι] (x : ↥(networkInternalH H_sub)ᗮ) (α : ι) :
    networkExternalHEquiv H_sub x α = (x : NetworkDomain H_sub) α none := by rfl

@[simp]
theorem coe_networkExternalHEquiv_symm_apply_none [DecidableEq ι]
    (v : PiLp 2 (fun α : ι ↦ H_sub α none)) (α : ι) :
    ((networkExternalHEquiv H_sub).symm v : NetworkDomain H_sub) α none = v α := by
  change (PiLp.single 2 (none : Option ι) (v α)) none = v α
  simp

@[simp]
theorem coe_networkExternalHEquiv_symm_apply_some [DecidableEq ι]
    (v : PiLp 2 (fun α : ι ↦ H_sub α none)) (α β : ι) :
    ((networkExternalHEquiv H_sub).symm v : NetworkDomain H_sub) α (some β) = 0 := by
  change (PiLp.single 2 (none : Option ι) (v α)) (some β) = 0
  simp

/-- Canonical identification of the external codomain `(networkInternalF F_sub)ᗮ` with
`⊕_α F_{0 α}`. -/
noncomputable def networkExternalFEquiv [DecidableEq ι] :
    ↥(networkInternalF F_sub)ᗮ ≃ₗᵢ[ℂ] PiLp 2 (fun α : ι ↦ F_sub none α) where
  toFun y := WithLp.toLp 2 (fun α ↦ (y : NetworkCodomain F_sub) α none)
  invFun w := ⟨WithLp.toLp 2 (fun α ↦ PiLp.single 2 (none : Option ι) (w α)),
    (mem_networkInternalF_orthogonal_iff F_sub _).mpr fun α β ↦ by simp⟩
  left_inv y := Subtype.ext <| PiLp.ext fun α ↦ PiLp.ext fun γ ↦ by
    cases γ with
    | none => simp
    | some β => simp [((mem_networkInternalF_orthogonal_iff F_sub _).mp y.2) α β]
  right_inv w := PiLp.ext fun α ↦ by simp
  map_add' x y := PiLp.ext fun α ↦ rfl
  map_smul' c x := PiLp.ext fun α ↦ rfl
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      ← Submodule.norm_coe, norm_sq_networkCodomain]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have h0 : ∀ β, (y : NetworkCodomain F_sub) α (some β) = 0 :=
      ((mem_networkInternalF_orthogonal_iff F_sub _).mp y.2) α
    simp [h0]

@[simp]
theorem networkExternalFEquiv_apply [DecidableEq ι] (y : ↥(networkInternalF F_sub)ᗮ) (α : ι) :
    networkExternalFEquiv F_sub y α = (y : NetworkCodomain F_sub) α none := by rfl

@[simp]
theorem coe_networkExternalFEquiv_symm_apply_none [DecidableEq ι]
    (w : PiLp 2 (fun α : ι ↦ F_sub none α)) (α : ι) :
    ((networkExternalFEquiv F_sub).symm w : NetworkCodomain F_sub) α none = w α := by
  change (PiLp.single 2 (none : Option ι) (w α) : NetworkCodomainNode F_sub α) none = w α
  simp

@[simp]
theorem coe_networkExternalFEquiv_symm_apply_some [DecidableEq ι]
    (w : PiLp 2 (fun α : ι ↦ F_sub none α)) (α β : ι) :
    ((networkExternalFEquiv F_sub).symm w : NetworkCodomain F_sub) α (some β) = 0 := by
  change (PiLp.single 2 (none : Option ι) (w α) : NetworkCodomainNode F_sub α) (some β) = 0
  simp

/-- Canonical identification of the internal domain `networkInternalH H_sub` with
`⊕_{(α, β)} H_{αβ}`. -/
noncomputable def networkInternalHEquiv :
    networkInternalH H_sub ≃ₗᵢ[ℂ] PiLp 2 (fun p : ι × ι ↦ H_sub p.1 (some p.2)) where
  toFun x := WithLp.toLp 2 (fun p ↦ (x : NetworkDomain H_sub) p.1 (some p.2))
  invFun v := ⟨WithLp.toLp 2 (fun α ↦ WithLp.toLp 2 fun γ ↦ match γ with
      | none => 0
      | some β => v (α, β)), fun _ ↦ rfl⟩
  left_inv x := Subtype.ext <| PiLp.ext fun α ↦ PiLp.ext fun γ ↦ by
    cases γ with
    | none => exact (x.2 α).symm
    | some β => rfl
  right_inv v := PiLp.ext fun p ↦ rfl
  map_add' x y := PiLp.ext fun p ↦ rfl
  map_smul' c x := PiLp.ext fun p ↦ rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    change ∑ p : ι × ι, ‖(x : NetworkDomain H_sub) p.1 (some p.2)‖ ^ 2 = ‖x‖ ^ 2
    rw [Fintype.sum_prod_type, ← Submodule.norm_coe, norm_sq_networkDomain]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [x.2 α]

@[simp]
theorem networkInternalHEquiv_apply (x : networkInternalH H_sub) (p : ι × ι) :
    networkInternalHEquiv H_sub x p = (x : NetworkDomain H_sub) p.1 (some p.2) := by rfl

@[simp]
theorem coe_networkInternalHEquiv_symm_apply_none
    (v : PiLp 2 (fun p : ι × ι ↦ H_sub p.1 (some p.2))) (α : ι) :
    ((networkInternalHEquiv H_sub).symm v : NetworkDomain H_sub) α none = 0 := by rfl

@[simp]
theorem coe_networkInternalHEquiv_symm_apply_some
    (v : PiLp 2 (fun p : ι × ι ↦ H_sub p.1 (some p.2))) (α β : ι) :
    ((networkInternalHEquiv H_sub).symm v : NetworkDomain H_sub) α (some β) = v (α, β) := by rfl

/-- Canonical identification of the internal codomain `networkInternalF F_sub` with
`⊕_{(α, β)} F_{αβ}`, matching flow from node `β` to node `α`. -/
noncomputable def networkInternalFEquiv :
    networkInternalF F_sub ≃ₗᵢ[ℂ] PiLp 2 (fun p : ι × ι ↦ F_sub (some p.1) p.2) where
  toFun y := WithLp.toLp 2 (fun p ↦ (y : NetworkCodomain F_sub) p.2 (some p.1))
  invFun w := ⟨WithLp.toLp 2 (fun β ↦ WithLp.toLp 2 fun γ ↦ match γ with
      | none => 0
      | some α => w (α, β)), fun _ ↦ rfl⟩
  left_inv y := Subtype.ext <| PiLp.ext fun β ↦ PiLp.ext fun γ ↦ by
    cases γ with
    | none => exact (y.2 β).symm
    | some α => rfl
  right_inv w := PiLp.ext fun p ↦ rfl
  map_add' x y := PiLp.ext fun p ↦ rfl
  map_smul' c x := PiLp.ext fun p ↦ rfl
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    change ∑ p : ι × ι, ‖(y : NetworkCodomain F_sub) p.2 (some p.1)‖ ^ 2 = ‖y‖ ^ 2
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← Submodule.norm_coe, norm_sq_networkCodomain]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp [y.2 β]

@[simp]
theorem networkInternalFEquiv_apply (y : networkInternalF F_sub) (p : ι × ι) :
    networkInternalFEquiv F_sub y p = (y : NetworkCodomain F_sub) p.2 (some p.1) := by rfl

@[simp]
theorem coe_networkInternalFEquiv_symm_apply_none
    (w : PiLp 2 (fun p : ι × ι ↦ F_sub (some p.1) p.2)) (β : ι) :
    ((networkInternalFEquiv F_sub).symm w : NetworkCodomain F_sub) β none = 0 := by rfl

@[simp]
theorem coe_networkInternalFEquiv_symm_apply_some
    (w : PiLp 2 (fun p : ι × ι ↦ F_sub (some p.1) p.2)) (α β : ι) :
    ((networkInternalFEquiv F_sub).symm w : NetworkCodomain F_sub) β (some α) = w (α, β) := by
  rfl

variable {H_sub F_sub}

/-- Internal connection unitary `Ω = ⊕_{α, β} Ω_{αβ}` between internal sectors. -/
noncomputable def networkConnection
    (Ω_conn : ∀ α β : ι, F_sub (some α) β ≃ₗᵢ[ℂ] H_sub α (some β)) :
    networkInternalF F_sub ≃ₗᵢ[ℂ] networkInternalH H_sub :=
  (networkInternalFEquiv F_sub).trans
    ((LinearIsometryEquiv.piLpCongrRight 2 (fun p : ι × ι ↦ Ω_conn p.1 p.2)).trans
      (networkInternalHEquiv H_sub).symm)

theorem networkConnection_def
    (Ω_conn : ∀ α β : ι, F_sub (some α) β ≃ₗᵢ[ℂ] H_sub α (some β)) :
    networkConnection Ω_conn = (networkInternalFEquiv F_sub).trans
      ((LinearIsometryEquiv.piLpCongrRight 2 (fun p : ι × ι ↦ Ω_conn p.1 p.2)).trans
        (networkInternalHEquiv H_sub).symm) := by rfl

@[simp]
theorem coe_networkConnection_apply_none
    (Ω_conn : ∀ α β : ι, F_sub (some α) β ≃ₗᵢ[ℂ] H_sub α (some β))
    (y : networkInternalF F_sub) (α : ι) :
    (networkConnection Ω_conn y : NetworkDomain H_sub) α none = 0 := by
  rw [networkConnection_def]
  simp

@[simp]
theorem coe_networkConnection_apply_some
    (Ω_conn : ∀ α β : ι, F_sub (some α) β ≃ₗᵢ[ℂ] H_sub α (some β))
    (y : networkInternalF F_sub) (α β : ι) :
    (networkConnection Ω_conn y : NetworkDomain H_sub) α (some β) =
      Ω_conn α β ((y : NetworkCodomain F_sub) β (some α)) := by
  rw [networkConnection_def]
  simp

/-- Unitary network reduction `Ω · U : (⊕_α H_{α 0}) ≃ₗᵢ[ℂ] (⊕_α F_{0 α})`. -/
noncomputable def unitaryNetwork [DecidableEq ι]
    [∀ α β, FiniteDimensional ℂ (H_sub α β)] [∀ α β, FiniteDimensional ℂ (F_sub α β)]
    (U_node : ∀ α : ι, NetworkDomainNode H_sub α ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub α)
    (Ω_conn : ∀ α β : ι, F_sub (some α) β ≃ₗᵢ[ℂ] H_sub α (some β)) :
    PiLp 2 (fun α : ι ↦ H_sub α none) ≃ₗᵢ[ℂ] PiLp 2 (fun α : ι ↦ F_sub none α) :=
  (networkExternalHEquiv H_sub).symm.trans
    ((unitaryReduction (networkTotalUnitary U_node) (networkConnection Ω_conn)).trans
      (networkExternalFEquiv F_sub))

theorem unitaryNetwork_def [DecidableEq ι]
    [∀ α β, FiniteDimensional ℂ (H_sub α β)] [∀ α β, FiniteDimensional ℂ (F_sub α β)]
    (U_node : ∀ α : ι, NetworkDomainNode H_sub α ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub α)
    (Ω_conn : ∀ α β : ι, F_sub (some α) β ≃ₗᵢ[ℂ] H_sub α (some β)) :
    unitaryNetwork U_node Ω_conn = (networkExternalHEquiv H_sub).symm.trans
      ((unitaryReduction (networkTotalUnitary U_node) (networkConnection Ω_conn)).trans
        (networkExternalFEquiv F_sub)) := by rfl

@[simp]
theorem unitaryNetwork_apply [DecidableEq ι]
    [∀ α β, FiniteDimensional ℂ (H_sub α β)] [∀ α β, FiniteDimensional ℂ (F_sub α β)]
    (U_node : ∀ α : ι, NetworkDomainNode H_sub α ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub α)
    (Ω_conn : ∀ α β : ι, F_sub (some α) β ≃ₗᵢ[ℂ] H_sub α (some β))
    (ψ₀ : PiLp 2 (fun α : ι ↦ H_sub α none)) :
    unitaryNetwork U_node Ω_conn ψ₀ = networkExternalFEquiv F_sub
      (unitaryReduction (networkTotalUnitary U_node) (networkConnection Ω_conn)
        ((networkExternalHEquiv H_sub).symm ψ₀)) := by rfl

end NetworkOperators

section DimensionsAndSystem

variable {ι : Type*} [Fintype ι]
  {H_sub : ι → Option ι → Type*} {F_sub : Option ι → ι → Type*}
  [∀ α β, NormedAddCommGroup (H_sub α β)] [∀ α β, InnerProductSpace ℂ (H_sub α β)]
  [∀ α β, NormedAddCommGroup (F_sub α β)] [∀ α β, InnerProductSpace ℂ (F_sub α β)]

omit [Fintype ι] in
/-- Dimension equality `dim H_{αβ} = dim F_{αβ}` on internal connecting sectors. -/
theorem network_internal_finrank_eq
    (Ω_conn : ∀ α β : ι, F_sub (some α) β ≃ₗᵢ[ℂ] H_sub α (some β)) (α β : ι) :
    Module.finrank ℂ (H_sub α (some β)) = Module.finrank ℂ (F_sub (some α) β) :=
  (Ω_conn α β).symm.toLinearEquiv.finrank_eq

/-- Nodewise dimension balance `∑_β dim H_{αβ} = ∑_β dim F_{βα}` induced by node unitaries. -/
theorem network_node_finrank_sum_eq
    [∀ α β, FiniteDimensional ℂ (H_sub α β)] [∀ α β, FiniteDimensional ℂ (F_sub α β)]
    (U_node : ∀ α : ι, NetworkDomainNode H_sub α ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub α)
    (α : ι) :
    ∑ β : Option ι, Module.finrank ℂ (H_sub α β) =
      ∑ β : Option ι, Module.finrank ℂ (F_sub β α) := by
  have hfin := (U_node α).toLinearEquiv.finrank_eq
  have hL : Module.finrank ℂ (NetworkDomainNode H_sub α) =
      ∑ β : Option ι, Module.finrank ℂ (H_sub α β) := by
    rw [(WithLp.linearEquiv 2 ℂ (∀ β : Option ι, H_sub α β)).finrank_eq]
    exact Module.finrank_pi_fintype ℂ
  have hR : Module.finrank ℂ (NetworkCodomainNode F_sub α) =
      ∑ β : Option ι, Module.finrank ℂ (F_sub β α) := by
    rw [(WithLp.linearEquiv 2 ℂ (∀ β : Option ι, F_sub β α)).finrank_eq]
    exact Module.finrank_pi_fintype ℂ
  rw [← hL, ← hR]
  exact hfin

/-- Between zero-dimensional Hilbert spaces, there exists a unique linear isometry
equivalence. -/
theorem subsingleton_linearIsometryEquiv_exists_unique {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [Subsingleton A] [Subsingleton B] : ∃! _ : A ≃ₗᵢ[ℂ] B, True := by
  refine ⟨{
    toFun := fun _ ↦ 0
    invFun := fun _ ↦ 0
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun _ ↦ Subsingleton.elim _ _
    map_add' := fun _ _ ↦ Subsingleton.elim _ _
    map_smul' := fun _ _ ↦ Subsingleton.elim _ _
    norm_map' := fun a ↦ by simp [Subsingleton.elim a 0] }, trivial, fun f _ ↦
    LinearIsometryEquiv.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- Nodewise characterization of `unitaryNetwork U_node Ω_conn ψ₀ = φ₀` via internal amplitudes
`ψ_{αβ} = Ω_{αβ} φ_{αβ}` and node equations `U_α (ψ₀(α), (ψ_{αβ})_β) = (φ₀(α), (φ_{βα})_β)`. -/
theorem unitaryNetwork_apply_iff [DecidableEq ι]
    [∀ α β, FiniteDimensional ℂ (H_sub α β)] [∀ α β, FiniteDimensional ℂ (F_sub α β)]
    (U_node : ∀ α : ι, NetworkDomainNode H_sub α ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub α)
    (Ω_conn : ∀ α β : ι, F_sub (some α) β ≃ₗᵢ[ℂ] H_sub α (some β))
    (ψ₀ : PiLp 2 (fun α : ι ↦ H_sub α none))
    (φ₀ : PiLp 2 (fun α : ι ↦ F_sub none α)) :
    unitaryNetwork U_node Ω_conn ψ₀ = φ₀ ↔
      ∃ (ψ_int : ∀ α β : ι, H_sub α (some β)) (φ_int : ∀ α β : ι, F_sub (some α) β),
        (∀ α : ι,
          U_node α (WithLp.toLp 2 fun γ ↦ match γ with
            | none => ψ₀ α
            | some β => ψ_int α β) =
          WithLp.toLp 2 fun γ ↦ match γ with
            | none => φ₀ α
            | some β => φ_int β α) ∧
        (∀ α β : ι, ψ_int α β = Ω_conn α β (φ_int α β)) := by
  rw [unitaryNetwork_apply]
  change (networkExternalFEquiv F_sub).toEquiv _ = φ₀ ↔ _
  rw [← (networkExternalFEquiv F_sub).toEquiv.eq_symm_apply]
  change unitaryReduction (networkTotalUnitary U_node) (networkConnection Ω_conn)
    ((networkExternalHEquiv H_sub).symm ψ₀) = (networkExternalFEquiv F_sub).symm φ₀ ↔ _
  rw [unitaryReduction_apply_eq_iff]
  constructor
  · rintro ⟨ψ₁, φ₁, hsys⟩
    obtain ⟨heq, hψ⟩ := (reductionSystem_def _ _ _ _ _ _).mp hsys
    refine ⟨fun α β ↦ (ψ₁ : NetworkDomain H_sub) α (some β),
      fun α β ↦ (φ₁ : NetworkCodomain F_sub) β (some α), ?_, ?_⟩
    · intro α
      have hnode := congrFun (congrArg WithLp.ofLp heq) α
      simp only [PiLp.add_apply, networkTotalUnitary_apply] at hnode
      have hdom : (WithLp.toLp 2 fun γ ↦ match γ with
            | none => ψ₀ α
            | some β => (ψ₁ : NetworkDomain H_sub) α (some β)) =
          ((networkExternalHEquiv H_sub).symm ψ₀ : NetworkDomain H_sub) α +
            (ψ₁ : NetworkDomain H_sub) α := by
        apply PiLp.ext; rintro (_ | β) <;> simp [ψ₁.2 α]
      have hcod : ((networkExternalFEquiv F_sub).symm φ₀ : NetworkCodomain F_sub) α +
            (φ₁ : NetworkCodomain F_sub) α =
          WithLp.toLp 2 fun γ ↦ match γ with
            | none => φ₀ α
            | some β => (φ₁ : NetworkCodomain F_sub) α (some β) := by
        apply PiLp.ext; rintro (_ | β) <;> simp [φ₁.2 α]
      calc U_node α _ = U_node α (((networkExternalHEquiv H_sub).symm ψ₀ :
              NetworkDomain H_sub) α + (ψ₁ : NetworkDomain H_sub) α) :=
            congrArg (U_node α) hdom
        _ = ((networkExternalFEquiv F_sub).symm φ₀ : NetworkCodomain F_sub) α +
              (φ₁ : NetworkCodomain F_sub) α := hnode.symm
        _ = _ := hcod
    · intro α β
      have hconn := congrFun (congrArg WithLp.ofLp (congrFun (congrArg WithLp.ofLp hψ) α))
        (some β)
      simpa using hconn
  · rintro ⟨ψ_int, φ_int, hnodes, hconns⟩
    let ψ₁ : networkInternalH H_sub :=
      ⟨WithLp.toLp 2 (fun α ↦ WithLp.toLp 2 fun γ ↦ match γ with
        | none => 0
        | some β => ψ_int α β), fun _ ↦ rfl⟩
    let φ₁ : networkInternalF F_sub :=
      ⟨WithLp.toLp 2 (fun β ↦ WithLp.toLp 2 fun γ ↦ match γ with
        | none => 0
        | some α => φ_int α β), fun _ ↦ rfl⟩
    refine ⟨ψ₁, φ₁, (reductionSystem_def _ _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
    · apply PiLp.ext; intro α
      have hdom : ((networkExternalHEquiv H_sub).symm ψ₀ : NetworkDomain H_sub) α +
          (ψ₁ : NetworkDomain H_sub) α =
          WithLp.toLp 2 fun γ ↦ match γ with | none => ψ₀ α | some β => ψ_int α β := by
        apply PiLp.ext; rintro (_ | β) <;> simp [ψ₁]
      have hcod : ((networkExternalFEquiv F_sub).symm φ₀ : NetworkCodomain F_sub) α +
          (φ₁ : NetworkCodomain F_sub) α =
          WithLp.toLp 2 fun γ ↦ match γ with | none => φ₀ α | some β => φ_int β α := by
        apply PiLp.ext; rintro (_ | β) <;> simp [φ₁]
      calc ((networkExternalFEquiv F_sub).symm φ₀ : NetworkCodomain F_sub) α +
            (φ₁ : NetworkCodomain F_sub) α
          = WithLp.toLp 2 fun γ ↦ match γ with
              | none => φ₀ α | some β => φ_int β α := hcod
        _ = U_node α (WithLp.toLp 2 fun γ ↦ match γ with
              | none => ψ₀ α | some β => ψ_int α β) := (hnodes α).symm
        _ = U_node α (((networkExternalHEquiv H_sub).symm ψ₀ : NetworkDomain H_sub) α +
              (ψ₁ : NetworkDomain H_sub) α) := congrArg (U_node α) hdom.symm
    · apply PiLp.ext; intro α; apply PiLp.ext; intro γ
      cases γ with
      | none => simp [ψ₁]
      | some β =>
        rw [coe_networkConnection_apply_some]
        exact hconns α β

end DimensionsAndSystem

section TwoNodeNetwork

variable
  {H_sub : Fin 2 → Option (Fin 2) → Type*} {F_sub : Option (Fin 2) → Fin 2 → Type*}
  [∀ α β, NormedAddCommGroup (H_sub α β)] [∀ α β, InnerProductSpace ℂ (H_sub α β)]
  [∀ α β, FiniteDimensional ℂ (H_sub α β)]
  [∀ α β, NormedAddCommGroup (F_sub α β)] [∀ α β, InnerProductSpace ℂ (F_sub α β)]
  [∀ α β, FiniteDimensional ℂ (F_sub α β)]

/-- Two-node unitary network assembled from node unitaries `U₁, U₂` and connecting maps
`Ω₁₁, Ω₁₂, Ω₂₁, Ω₂₂`. -/
noncomputable def fig2TwoNodeNetwork
    (U₁ : NetworkDomainNode H_sub 0 ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub 0)
    (U₂ : NetworkDomainNode H_sub 1 ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub 1)
    (Ω₁₁ : F_sub (some 0) 0 ≃ₗᵢ[ℂ] H_sub 0 (some 0))
    (Ω₁₂ : F_sub (some 0) 1 ≃ₗᵢ[ℂ] H_sub 0 (some 1))
    (Ω₂₁ : F_sub (some 1) 0 ≃ₗᵢ[ℂ] H_sub 1 (some 0))
    (Ω₂₂ : F_sub (some 1) 1 ≃ₗᵢ[ℂ] H_sub 1 (some 1)) :
    PiLp 2 (fun α : Fin 2 ↦ H_sub α none) ≃ₗᵢ[ℂ] PiLp 2 (fun α : Fin 2 ↦ F_sub none α) :=
  unitaryNetwork (ι := Fin 2)
    (fun α ↦ match α with | 0 => U₁ | 1 => U₂)
    (fun α β ↦ match α, β with | 0, 0 => Ω₁₁ | 0, 1 => Ω₁₂ | 1, 0 => Ω₂₁ | 1, 1 => Ω₂₂)

theorem fig2TwoNodeNetwork_def
    (U₁ : NetworkDomainNode H_sub 0 ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub 0)
    (U₂ : NetworkDomainNode H_sub 1 ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub 1)
    (Ω₁₁ : F_sub (some 0) 0 ≃ₗᵢ[ℂ] H_sub 0 (some 0))
    (Ω₁₂ : F_sub (some 0) 1 ≃ₗᵢ[ℂ] H_sub 0 (some 1))
    (Ω₂₁ : F_sub (some 1) 0 ≃ₗᵢ[ℂ] H_sub 1 (some 0))
    (Ω₂₂ : F_sub (some 1) 1 ≃ₗᵢ[ℂ] H_sub 1 (some 1)) :
    fig2TwoNodeNetwork U₁ U₂ Ω₁₁ Ω₁₂ Ω₂₁ Ω₂₂ = unitaryNetwork (ι := Fin 2)
      (fun α ↦ match α with | 0 => U₁ | 1 => U₂)
      (fun α β ↦ match α, β with
        | 0, 0 => Ω₁₁ | 0, 1 => Ω₁₂ | 1, 0 => Ω₂₁ | 1, 1 => Ω₂₂) := by rfl

/-- Explicit reduction equations for the two-node unitary network in terms of `(U₁, U₂)` and
`(Ω₁₁, Ω₁₂, Ω₂₁, Ω₂₂)`. -/
theorem fig2TwoNodeNetwork_apply_iff
    (U₁ : NetworkDomainNode H_sub 0 ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub 0)
    (U₂ : NetworkDomainNode H_sub 1 ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub 1)
    (Ω₁₁ : F_sub (some 0) 0 ≃ₗᵢ[ℂ] H_sub 0 (some 0))
    (Ω₁₂ : F_sub (some 0) 1 ≃ₗᵢ[ℂ] H_sub 0 (some 1))
    (Ω₂₁ : F_sub (some 1) 0 ≃ₗᵢ[ℂ] H_sub 1 (some 0))
    (Ω₂₂ : F_sub (some 1) 1 ≃ₗᵢ[ℂ] H_sub 1 (some 1))
    (ψ₀ : PiLp 2 (fun α : Fin 2 ↦ H_sub α none))
    (φ₀ : PiLp 2 (fun α : Fin 2 ↦ F_sub none α)) :
    fig2TwoNodeNetwork U₁ U₂ Ω₁₁ Ω₁₂ Ω₂₁ Ω₂₂ ψ₀ = φ₀ ↔
      ∃ (ψ₁₁ : H_sub 0 (some 0)) (ψ₁₂ : H_sub 0 (some 1))
        (ψ₂₁ : H_sub 1 (some 0)) (ψ₂₂ : H_sub 1 (some 1))
        (φ₁₁ : F_sub (some 0) 0) (φ₁₂ : F_sub (some 0) 1)
        (φ₂₁ : F_sub (some 1) 0) (φ₂₂ : F_sub (some 1) 1),
        U₁ (WithLp.toLp 2 fun γ ↦ match γ with
          | none => ψ₀ 0 | some 0 => ψ₁₁ | some 1 => ψ₁₂) =
          WithLp.toLp 2 (fun γ ↦ match γ with
            | none => φ₀ 0 | some 0 => φ₁₁ | some 1 => φ₂₁) ∧
        U₂ (WithLp.toLp 2 fun γ ↦ match γ with
          | none => ψ₀ 1 | some 0 => ψ₂₁ | some 1 => ψ₂₂) =
          WithLp.toLp 2 (fun γ ↦ match γ with
            | none => φ₀ 1 | some 0 => φ₁₂ | some 1 => φ₂₂) ∧
        ψ₁₁ = Ω₁₁ φ₁₁ ∧ ψ₁₂ = Ω₁₂ φ₁₂ ∧ ψ₂₁ = Ω₂₁ φ₂₁ ∧ ψ₂₂ = Ω₂₂ φ₂₂ := by
  rw [fig2TwoNodeNetwork_def, unitaryNetwork_apply_iff]
  constructor
  · rintro ⟨ψ_int, φ_int, hnodes, hconns⟩
    refine ⟨ψ_int 0 0, ψ_int 0 1, ψ_int 1 0, ψ_int 1 1,
      φ_int 0 0, φ_int 0 1, φ_int 1 0, φ_int 1 1, ?_, ?_,
      hconns 0 0, hconns 0 1, hconns 1 0, hconns 1 1⟩
    · calc U₁ _ = U₁ (WithLp.toLp 2 fun γ ↦ match γ with
              | none => ψ₀ 0 | some β => ψ_int 0 β) :=
            congrArg U₁ (PiLp.ext fun γ ↦ by
              rcases γ with _ | ⟨_ | _ | k, hk⟩ <;> first | rfl | omega)
        _ = WithLp.toLp 2 (fun γ ↦ match γ with
              | none => φ₀ 0 | some β => φ_int β 0) := by
            convert hnodes 0 <;> (rename_i x; cases x <;> rfl)
        _ = _ := PiLp.ext fun γ ↦ by
            rcases γ with _ | ⟨_ | _ | k, hk⟩ <;> first | rfl | omega
    · calc U₂ _ = U₂ (WithLp.toLp 2 fun γ ↦ match γ with
              | none => ψ₀ 1 | some β => ψ_int 1 β) :=
            congrArg U₂ (PiLp.ext fun γ ↦ by
              rcases γ with _ | ⟨_ | _ | k, hk⟩ <;> first | rfl | omega)
        _ = WithLp.toLp 2 (fun γ ↦ match γ with
              | none => φ₀ 1 | some β => φ_int β 1) := by
            convert hnodes 1 <;> (rename_i x; cases x <;> rfl)
        _ = _ := PiLp.ext fun γ ↦ by
            rcases γ with _ | ⟨_ | _ | k, hk⟩ <;> first | rfl | omega
  · rintro ⟨ψ₁₁, ψ₁₂, ψ₂₁, ψ₂₂, φ₁₁, φ₁₂, φ₂₁, φ₂₂, hU₁, hU₂, h11, h12, h21, h22⟩
    let ψ_int : ∀ α β : Fin 2, H_sub α (some β) := fun α β ↦
      match α, β with | 0, 0 => ψ₁₁ | 0, 1 => ψ₁₂ | 1, 0 => ψ₂₁ | 1, 1 => ψ₂₂
    let φ_int : ∀ α β : Fin 2, F_sub (some α) β := fun α β ↦
      match α, β with | 0, 0 => φ₁₁ | 0, 1 => φ₁₂ | 1, 0 => φ₂₁ | 1, 1 => φ₂₂
    refine ⟨ψ_int, φ_int, fun α ↦ ?_, fun α β ↦ ?_⟩
    · by_cases hα : α = 0
      · subst hα
        change U₁ _ = _
        calc U₁ _ = U₁ (WithLp.toLp 2 fun γ ↦ match γ with
                | none => ψ₀ 0 | some 0 => ψ₁₁ | some 1 => ψ₁₂) :=
              congrArg U₁ (PiLp.ext fun γ ↦ by
                rcases γ with _ | ⟨_ | _ | k, hk⟩ <;> first | rfl | omega)
          _ = WithLp.toLp 2 (fun γ ↦ match γ with
                | none => φ₀ 0 | some 0 => φ₁₁ | some 1 => φ₂₁) := hU₁
          _ = _ := PiLp.ext fun γ ↦ by
              rcases γ with _ | ⟨_ | _ | k, hk⟩ <;> first | rfl | omega
      · have hα1 : α = 1 := Fin.ext (by omega)
        subst hα1
        change U₂ _ = _
        calc U₂ _ = U₂ (WithLp.toLp 2 fun γ ↦ match γ with
                | none => ψ₀ 1 | some 0 => ψ₂₁ | some 1 => ψ₂₂) :=
              congrArg U₂ (PiLp.ext fun γ ↦ by
                rcases γ with _ | ⟨_ | _ | k, hk⟩ <;> first | rfl | omega)
          _ = WithLp.toLp 2 (fun γ ↦ match γ with
                | none => φ₀ 1 | some 0 => φ₁₂ | some 1 => φ₂₂) := hU₂
          _ = _ := PiLp.ext fun γ ↦ by
              rcases γ with _ | ⟨_ | _ | k, hk⟩ <;> first | rfl | omega
    · by_cases hα : α = 0 <;> by_cases hβ : β = 0
      · subst hα hβ; exact h11
      · have hβ1 : β = 1 := Fin.ext (by omega)
        subst hα hβ1; exact h12
      · have hα1 : α = 1 := Fin.ext (by omega)
        subst hα1 hβ; exact h21
      · have hα1 : α = 1 := Fin.ext (by omega)
        have hβ1 : β = 1 := Fin.ext (by omega)
        subst hα1 hβ1; exact h22

/-- Dimension balance equations for the two-node unitary network. -/
theorem fig2TwoNodeNetwork_finrank_eq
    (U₁ : NetworkDomainNode H_sub 0 ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub 0)
    (U₂ : NetworkDomainNode H_sub 1 ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub 1)
    (Ω₁₁ : F_sub (some 0) 0 ≃ₗᵢ[ℂ] H_sub 0 (some 0))
    (Ω₁₂ : F_sub (some 0) 1 ≃ₗᵢ[ℂ] H_sub 0 (some 1))
    (Ω₂₁ : F_sub (some 1) 0 ≃ₗᵢ[ℂ] H_sub 1 (some 0))
    (Ω₂₂ : F_sub (some 1) 1 ≃ₗᵢ[ℂ] H_sub 1 (some 1)) :
    Module.finrank ℂ (H_sub 0 (some 0)) = Module.finrank ℂ (F_sub (some 0) 0) ∧
    Module.finrank ℂ (H_sub 0 (some 1)) = Module.finrank ℂ (F_sub (some 0) 1) ∧
    Module.finrank ℂ (H_sub 1 (some 0)) = Module.finrank ℂ (F_sub (some 1) 0) ∧
    Module.finrank ℂ (H_sub 1 (some 1)) = Module.finrank ℂ (F_sub (some 1) 1) ∧
    Module.finrank ℂ (H_sub 0 none) + Module.finrank ℂ (H_sub 0 (some 0)) +
      Module.finrank ℂ (H_sub 0 (some 1)) =
      Module.finrank ℂ (F_sub none 0) + Module.finrank ℂ (F_sub (some 0) 0) +
        Module.finrank ℂ (F_sub (some 1) 0) ∧
    Module.finrank ℂ (H_sub 1 none) + Module.finrank ℂ (H_sub 1 (some 0)) +
      Module.finrank ℂ (H_sub 1 (some 1)) =
      Module.finrank ℂ (F_sub none 1) + Module.finrank ℂ (F_sub (some 0) 1) +
        Module.finrank ℂ (F_sub (some 1) 1) := by
  let U_node : ∀ α : Fin 2, NetworkDomainNode H_sub α ≃ₗᵢ[ℂ] NetworkCodomainNode F_sub α :=
    fun α ↦ match α with | 0 => U₁ | 1 => U₂
  let Ω_conn : ∀ α β : Fin 2, F_sub (some α) β ≃ₗᵢ[ℂ] H_sub α (some β) :=
    fun α β ↦ match α, β with | 0, 0 => Ω₁₁ | 0, 1 => Ω₁₂ | 1, 0 => Ω₂₁ | 1, 1 => Ω₂₂
  have hb0 := network_node_finrank_sum_eq U_node 0
  have hb1 := network_node_finrank_sum_eq U_node 1
  simp only [Fintype.sum_option, Fin.sum_univ_two] at hb0 hb1
  refine ⟨network_internal_finrank_eq Ω_conn 0 0, network_internal_finrank_eq Ω_conn 0 1,
    network_internal_finrank_eq Ω_conn 1 0, network_internal_finrank_eq Ω_conn 1 1, ?_, ?_⟩
  · linarith
  · linarith

end TwoNodeNetwork

end Papers.arxiv_2407_19536
