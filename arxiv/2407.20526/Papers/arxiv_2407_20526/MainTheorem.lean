module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqi Zhao, Andrew C. Doherty, Isaac H.
   Kim, "On the energy barrier of hypergraph product codes", arXiv:2407.20526v1,
   https://arxiv.org/abs/2407.20526v1, DOI: https://doi.org/10.1103/PhysRevLett.134.180601.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20526.CanonicalBarrier
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Theorem 2: Exact Energy Barrier of Hypergraph Product Codes

This module combines Theorem 1 (`StabilizerBarrier`), the completeness and symmetries of
canonical logical operators (`HypergraphProduct`), and Proposition 1 (`CanonicalBarrier`) to
establish the main theorem of `arXiv:2407.20526`:

* Unconditional upper bound `Δ(H) ≤ Δ_can(H)` (`main.tex:196-198`).
* Unconditional tight bound `Δ_can(H) ≤ max (Δ(H)) ((w_c / 2) * w_q)` and additive `O(1)` gap
  `Δ_can(H) ≤ Δ(H) + w_c * w_q` (`main.tex:44, 230`).
* **Theorem 2** (`\label{thm:hypergraph_ldpc_energy_barrier}`, Eq. (1), `main.tex:67, 235-242`):
  exact finite-size (`ℕ∞` and `ℕ`) and asymptotic LDPC family equality
  `Δ(H) = min (Δ(H₁), Δ(H₂), Δ(H₁ᵀ), Δ(H₂ᵀ))` whenever the parent barriers are at least `w_c * w_q`
  and the two logical sectors are matched (`(0 < k₁ ↔ 0 < k₂) ∧ (0 < k₁ᵀ ↔ 0 < k₂ᵀ)`, which holds
  both under the paper's standing `0 < k₁, k₂, k₁ᵀ, k₂ᵀ` assumption and for full-row-rank codes
  with `k₁ᵀ = k₂ᵀ = 0`).

## Main definitions

* `Papers.«arxiv-2407.20526».hgpZBarrierENat`: infimum of pure-`Z` nontrivial logical energy
  barriers of `hgpCSSCode H₁ H₂` in `ℕ∞`.
* `Papers.«arxiv-2407.20526».hgpCanonicalEnergyBarrierENat`: exact canonical energy barrier of
  `hgpCSSCode H₁ H₂` in `ℕ∞`.

## Main results

* `Papers.«arxiv-2407.20526».quantumEnergyBarrierENat_hgp_le_canonical`: unconditional canonical
  upper bound.
* `Papers.«arxiv-2407.20526».hgpCanonicalEnergyBarrierENat_le_max`,
  `Papers.«arxiv-2407.20526».hgpCanonicalEnergyBarrierENat_le_add`: unconditional tight and
  additive `O(1)` lower bounds (`main.tex:44, 230`).
* `Papers.«arxiv-2407.20526».quantumEnergyBarrierENat_hgp_eq_canonical_of_le`: general exact
  finite-size canonical equality.
* `Papers.«arxiv-2407.20526».thm_hypergraph_ldpc_energy_barrier_enat`,
  `Papers.«arxiv-2407.20526».thm_hypergraph_ldpc_energy_barrier_enat_of_sparseGenerators`,
  `Papers.«arxiv-2407.20526».thm_hypergraph_ldpc_energy_barrier_of_parent_degrees`,
  `Papers.«arxiv-2407.20526».thm_hypergraph_ldpc_energy_barrier_nat`,
  `Papers.«arxiv-2407.20526».thm_hypergraph_ldpc_energy_barrier_fullRowRank`,
  `Papers.«arxiv-2407.20526».thm_hypergraph_ldpc_energy_barrier_asymptotic`: Theorem 2.
-/

public section

namespace Papers.arxiv_2407_20526

open Finset Matrix Filter
open InformationTheory.Coding
open scoped BigOperators

section MainTheorem

variable {V₁ C₁ V₂ C₂ : Type*}
  [Fintype V₁] [Fintype C₁] [Fintype V₂] [Fintype C₂]
  [DecidableEq V₁] [DecidableEq C₁] [DecidableEq V₂] [DecidableEq C₂]

/-- Infimum of energy barriers over all nontrivial pure-`Z` logical operators of
`hgpCSSCode H₁ H₂` in `ℕ∞`. -/
noncomputable def hgpZBarrierENat (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) : ℕ∞ :=
  ⨅ (z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2)
    (_ : (hgpCSSCode H₁ H₂).hX *ᵥ z = 0)
    (_ : z ∉ (hgpCSSCode H₁ H₂).hZ.generatedBy),
    (pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) : ℕ∞)

omit [DecidableEq V₁] [DecidableEq C₁] [DecidableEq V₂] [DecidableEq C₂] in
/-- Exact canonical energy barrier of `hgpCSSCode H₁ H₂` in `ℕ∞`, combining canonical logical-`Z`
operators (`hgpCanonicalZBarrierENat H₁ H₂`) and canonical logical-`X` operators (via `X`/`Z`
symmetry, `hgpCanonicalZBarrierENat H₂ H₁`). -/
noncomputable def hgpCanonicalEnergyBarrierENat (H₁ : Matrix C₁ V₁ (ZMod 2))
    (H₂ : Matrix C₂ V₂ (ZMod 2)) : ℕ∞ :=
  min (hgpCanonicalZBarrierENat H₁ H₂) (hgpCanonicalZBarrierENat H₂ H₁)

omit [DecidableEq V₁] [DecidableEq C₁] [DecidableEq V₂] [DecidableEq C₂] in
/-- Explicit formula for `hgpCanonicalEnergyBarrierENat H₁ H₂`. -/
theorem hgpCanonicalEnergyBarrierENat_eq (H₁ : Matrix C₁ V₁ (ZMod 2))
    (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    hgpCanonicalEnergyBarrierENat H₁ H₂ =
      min (hgpCanonicalZBarrierENat H₁ H₂) (hgpCanonicalZBarrierENat H₂ H₁) := by
  rfl

omit [DecidableEq V₁] [DecidableEq C₁] [DecidableEq V₂] [DecidableEq C₂] in
/-- Under matched sector activity `(0 < k₁ ↔ 0 < k₂) ∧ (0 < k₁ᵀ ↔ 0 < k₂ᵀ)` (which holds in
particular when all four parent codes are nontrivial `0 < k₁, k₂, k₁ᵀ, k₂ᵀ`, or when both `H₁`
and `H₂` have full row rank `k₁ᵀ = k₂ᵀ = 0` and `0 < k₁, k₂`), the canonical energy barrier equals
`min (min (Δ(H₁)) (Δ(H₂))) (min (Δ(H₁ᵀ)) (Δ(H₂ᵀ)))` in `ℕ∞`. -/
theorem hgpCanonicalEnergyBarrierENat_eq_min_parents
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (hmatch12 : 0 < Module.finrank (ZMod 2) H₁.checkedBy ↔
      0 < Module.finrank (ZMod 2) H₂.checkedBy)
    (hmatchT : 0 < Module.finrank (ZMod 2) H₁ᵀ.checkedBy ↔
      0 < Module.finrank (ZMod 2) H₂ᵀ.checkedBy) :
    hgpCanonicalEnergyBarrierENat H₁ H₂ =
      min (min (classicalEnergyBarrierENat H₁) (classicalEnergyBarrierENat H₂))
        (min (classicalEnergyBarrierENat H₁ᵀ) (classicalEnergyBarrierENat H₂ᵀ)) := by
  rw [hgpCanonicalEnergyBarrierENat_eq, hgpCanonicalZBarrierENat_eq, hgpCanonicalZBarrierENat_eq]
  have h1 :
      (if 0 < Module.finrank (ZMod 2) H₁.checkedBy ∧ 0 < Module.finrank (ZMod 2) H₂.checkedBy
        then classicalEnergyBarrierENat H₁ else ⊤) = classicalEnergyBarrierENat H₁ := by
    by_cases hk : 0 < Module.finrank (ZMod 2) H₁.checkedBy
    · simp only [hk, hmatch12.mp hk, and_self, ↓reduceIte]
    · have hk0 : Module.finrank (ZMod 2) H₁.checkedBy = 0 := by omega
      simp only [hk, false_and, ↓reduceIte]
      exact ((classicalEnergyBarrierENat_eq_top_iff H₁).mpr hk0).symm
  have h2 :
      (if 0 < Module.finrank (ZMod 2) H₂.checkedBy ∧ 0 < Module.finrank (ZMod 2) H₁.checkedBy
        then classicalEnergyBarrierENat H₂ else ⊤) = classicalEnergyBarrierENat H₂ := by
    by_cases hk : 0 < Module.finrank (ZMod 2) H₂.checkedBy
    · simp only [hk, hmatch12.mpr hk, and_self, ↓reduceIte]
    · have hk0 : Module.finrank (ZMod 2) H₂.checkedBy = 0 := by omega
      simp only [hk, false_and, ↓reduceIte]
      exact ((classicalEnergyBarrierENat_eq_top_iff H₂).mpr hk0).symm
  have h1T :
      (if 0 < Module.finrank (ZMod 2) H₂ᵀ.checkedBy ∧ 0 < Module.finrank (ZMod 2) H₁ᵀ.checkedBy
        then classicalEnergyBarrierENat H₁ᵀ else ⊤) = classicalEnergyBarrierENat H₁ᵀ := by
    by_cases hk : 0 < Module.finrank (ZMod 2) H₁ᵀ.checkedBy
    · simp only [hk, hmatchT.mp hk, and_self, ↓reduceIte]
    · have hk0 : Module.finrank (ZMod 2) H₁ᵀ.checkedBy = 0 := by omega
      simp only [hk, and_false, ↓reduceIte]
      exact ((classicalEnergyBarrierENat_eq_top_iff H₁ᵀ).mpr hk0).symm
  have h2T :
      (if 0 < Module.finrank (ZMod 2) H₁ᵀ.checkedBy ∧ 0 < Module.finrank (ZMod 2) H₂ᵀ.checkedBy
        then classicalEnergyBarrierENat H₂ᵀ else ⊤) = classicalEnergyBarrierENat H₂ᵀ := by
    by_cases hk : 0 < Module.finrank (ZMod 2) H₂ᵀ.checkedBy
    · simp only [hk, hmatchT.mpr hk, and_self, ↓reduceIte]
    · have hk0 : Module.finrank (ZMod 2) H₂ᵀ.checkedBy = 0 := by omega
      simp only [hk, and_false, ↓reduceIte]
      exact ((classicalEnergyBarrierENat_eq_top_iff H₂ᵀ).mpr hk0).symm
  rw [h1, h2, h1T, h2T]
  ac_rfl

/-- Splitting the quantum energy barrier of `hgpGenerators H₁ H₂` via Symmetry 1 (`X`/`Z` duality):
`Δ(HGP(H₁, H₂)) = min (Δ_Z(H₁, H₂)) (Δ_Z(H₂, H₁))`. -/
theorem quantumEnergyBarrierENat_hgp_eq_min (H₁ : Matrix C₁ V₁ (ZMod 2))
    (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    quantumEnergyBarrierENat (hgpGenerators H₁ H₂) =
      min (hgpZBarrierENat H₁ H₂) (hgpZBarrierENat H₂ H₁) := by
  rw [hgpGenerators_eq, quantumEnergyBarrierENat_css_eq_min]
  congr 1
  · simp only [hgpZBarrierENat, hgpGenerators_eq]
  · refine le_antisymm ?_ ?_
    · refine le_iInf fun z ↦ le_iInf fun hz ↦ le_iInf fun hz_not ↦ ?_
      let x : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2 := z ∘ hgpSwapEquiv
      have hcomp : x ∘ hgpSwapEquiv.symm = z := by ext q; simp [x]
      have hnt_z : (hgpCSSCode H₂ H₁).toStabilizerCode.IsNontrivialLogical (PauliOp.pauliZ z) :=
        (isNontrivialLogical_css_pauliZ_iff _ z).mpr ⟨hz, hz_not⟩
      have hnt_x : (hgpCSSCode H₁ H₂).toStabilizerCode.IsNontrivialLogical (PauliOp.pauliX x) :=
        (isNontrivialLogical_hgp_pauliX_iff_swap12 H₁ H₂ x).mpr (hcomp ▸ hnt_z)
      obtain ⟨hx, hx_not⟩ := (isNontrivialLogical_css_pauliX_iff _ x).mp hnt_x
      refine iInf_le_of_le x (iInf_le_of_le hx (iInf_le_of_le hx_not ?_))
      rw [← hgpGenerators_eq, pauliEnergyBarrier_hgp_swap12 H₁ H₂ x, hcomp]
    · refine le_iInf fun x ↦ le_iInf fun hx ↦ le_iInf fun hx_not ↦ ?_
      let z : (V₂ × V₁) ⊕ (C₂ × C₁) → ZMod 2 := x ∘ hgpSwapEquiv.symm
      have hnt_x : (hgpCSSCode H₁ H₂).toStabilizerCode.IsNontrivialLogical (PauliOp.pauliX x) :=
        (isNontrivialLogical_css_pauliX_iff _ x).mpr ⟨hx, hx_not⟩
      have hnt_z : (hgpCSSCode H₂ H₁).toStabilizerCode.IsNontrivialLogical (PauliOp.pauliZ z) :=
        (isNontrivialLogical_hgp_pauliX_iff_swap12 H₁ H₂ x).mp hnt_x
      obtain ⟨hz, hz_not⟩ := (isNontrivialLogical_css_pauliZ_iff _ z).mp hnt_z
      refine iInf_le_of_le z (iInf_le_of_le hz (iInf_le_of_le hz_not ?_))
      rw [← hgpGenerators_eq, pauliEnergyBarrier_hgp_swap12 H₁ H₂ x]

/-- Unconditional pure-`Z` canonical upper bound (`main.tex:196-198`):
`hgpZBarrierENat H₁ H₂ ≤ hgpCanonicalZBarrierENat H₁ H₂`. -/
theorem hgpZBarrierENat_le_canonical (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    hgpZBarrierENat H₁ H₂ ≤ hgpCanonicalZBarrierENat H₁ H₂ := by
  obtain ⟨J₂, hJ₂, hcardJ₂⟩ := exists_isComplementCoordSet H₂
  obtain ⟨I₁, hI₁, hcardI₁⟩ := exists_isComplementCoordSet H₁ᵀ
  rw [← iInf_canonicalZ_pauliEnergyBarrier_eq hJ₂ hI₁ hcardJ₂ hcardI₁]
  refine le_iInf fun z ↦ le_iInf fun hz ↦ le_iInf fun hz0 ↦ ?_
  have hker : (hgpCSSCode H₁ H₂).hX *ᵥ z = 0 := hz.mulVec_hX_eq_zero
  have hnot : z ∉ (hgpCSSCode H₁ H₂).hZ.generatedBy := fun hmem ↦
    hz0 ((hz.mem_hZ_generatedBy_iff hJ₂ hI₁).mp hmem)
  exact iInf_le_of_le z (iInf_le_of_le hker (iInf_le_of_le hnot le_rfl))

private lemma hammingNorm_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (f : β → ZMod 2) (e : α ≃ β) : hammingNorm (f ∘ e) = hammingNorm f := by
  rw [hammingNorm, hammingNorm]
  refine Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ by simpa using ha)
    (fun a _ b _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩)

private lemma isSparseCSS_hgp_swap {H₁ : Matrix C₁ V₁ (ZMod 2)} {H₂ : Matrix C₂ V₂ (ZMod 2)}
    {w_c w_q : ℕ} (hsp : IsSparseCSS (hgpCSSCode H₁ H₂) w_c w_q) :
    IsSparseCSS (hgpCSSCode H₂ H₁) w_c w_q := by
  rw [isSparseCSS_iff] at hsp ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨c₂, v₁⟩
    have hrow : (hgpCSSCode H₂ H₁).hX.row (c₂, v₁) =
        (hgpCSSCode H₁ H₂).hZ.row (v₁, c₂) ∘ hgpSwapEquiv.symm := by
      ext q
      have h := congrFun (congrFun (hgpHZ_eq_submatrix_hgpHX_swap H₁ H₂) (v₁, c₂))
        (hgpSwapEquiv.symm q)
      simpa [Matrix.row_apply, Matrix.submatrix_apply] using h.symm
    rw [hrow, hammingNorm_comp_equiv]
    exact hsp.2.1 (v₁, c₂)
  · intro ⟨v₂, c₁⟩
    have hrow : (hgpCSSCode H₂ H₁).hZ.row (v₂, c₁) =
        (hgpCSSCode H₁ H₂).hX.row (c₁, v₂) ∘ hgpSwapEquiv.symm := by
      ext q
      have h := congrFun (congrFun (hgpHX_eq_submatrix_hgpHZ_swap H₁ H₂) (c₁, v₂))
        (hgpSwapEquiv.symm q)
      simpa [Matrix.row_apply, Matrix.submatrix_apply] using h.symm
    rw [hrow, hammingNorm_comp_equiv]
    exact hsp.1 (c₁, v₂)
  · intro q
    have hcol : (hgpCSSCode H₂ H₁).hX.col q =
        (hgpCSSCode H₁ H₂).hZ.col (hgpSwapEquiv.symm q) ∘ Equiv.prodComm C₂ V₁ := by
      ext ⟨c₂, v₁⟩
      have h := congrFun (congrFun (hgpHZ_eq_submatrix_hgpHX_swap H₁ H₂) (v₁, c₂))
        (hgpSwapEquiv.symm q)
      simpa [Matrix.col_apply, Matrix.submatrix_apply] using h.symm
    rw [hcol, hammingNorm_comp_equiv]
    exact hsp.2.2.2 (hgpSwapEquiv.symm q)
  · intro q
    have hcol : (hgpCSSCode H₂ H₁).hZ.col q =
        (hgpCSSCode H₁ H₂).hX.col (hgpSwapEquiv.symm q) ∘ Equiv.prodComm V₂ C₁ := by
      ext ⟨v₂, c₁⟩
      have h := congrFun (congrFun (hgpHX_eq_submatrix_hgpHZ_swap H₁ H₂) (c₁, v₂))
        (hgpSwapEquiv.symm q)
      simpa [Matrix.col_apply, Matrix.submatrix_apply] using h.symm
    rw [hcol, hammingNorm_comp_equiv]
    exact hsp.2.2.1 (hgpSwapEquiv.symm q)

/-- Unconditional tight lower bound on pure-`Z` logicals under CSS matrix sparsity `(w_c, w_q)`:
`hgpCanonicalZBarrierENat H₁ H₂ ≤ max (hgpZBarrierENat H₁ H₂) ((w_c / 2) * w_q)`. -/
theorem hgpCanonicalZBarrierENat_le_max_zBarrier {H₁ : Matrix C₁ V₁ (ZMod 2)}
    {H₂ : Matrix C₂ V₂ (ZMod 2)} {w_c w_q : ℕ}
    (hsp : IsSparseCSS (hgpCSSCode H₁ H₂) w_c w_q) :
    hgpCanonicalZBarrierENat H₁ H₂ ≤
      max (hgpZBarrierENat H₁ H₂) (((w_c / 2) * w_q : ℕ) : ℕ∞) := by
  obtain ⟨J₂, hJ₂, hcardJ₂⟩ := exists_isComplementCoordSet H₂
  obtain ⟨I₁, hI₁, hcardI₁⟩ := exists_isComplementCoordSet H₁ᵀ
  have hle_all : ∀ z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2,
      (hgpCSSCode H₁ H₂).hX *ᵥ z = 0 → z ∉ (hgpCSSCode H₁ H₂).hZ.generatedBy →
      hgpCanonicalZBarrierENat H₁ H₂ ≤
        max (pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) : ℕ∞)
          (((w_c / 2) * w_q : ℕ) : ℕ∞) := by
    intro z hz hnot
    obtain ⟨z₀, ⟨hcan, hdiff⟩, _⟩ := exists_unique_canonicalZ_equiv hJ₂ hI₁ hz
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hnot (by rwa [h0, add_zero] at hdiff)
    have hmul : PauliOp.pauliZ z₀ = PauliOp.pauliZ z * PauliOp.pauliZ (z + z₀) := by
      ext q
      · simp
      · simp
      · simp only [PauliOp.zVec_mul, PauliOp.zVec_pauliZ, Pi.add_apply]
        have hz2 : z q + z q = 0 := by generalize z q = a; revert a; decide
        rw [← add_assoc, hz2, zero_add]
    have hcent : PauliOp.pauliZ z ∈ (hgpGenerators H₁ H₂).code.centralizer := by
      rw [hgpGenerators_eq, cssStabilizerGenerators_code, mem_centralizer_css_iff]
      exact ⟨by simpa using hz, by simp⟩
    have hstab : PauliOp.pauliZ (z + z₀) ∈ (hgpCSSCode H₁ H₂).toStabilizerCode.stabilizer :=
      CSSCode.mem_stabilizer_toStabilizerCode_iff.mpr ⟨by simp, by simp, by simpa using hdiff⟩
    have hbar_s : pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ (z + z₀)) ≤
        (w_c / 2) * w_q := by
      rw [hgpGenerators_eq]
      exact pauliEnergyBarrier_le_half_mul_of_mem_stabilizer_css hsp hstab
    have hstep : pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z₀) ≤
        max (pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z)) ((w_c / 2) * w_q) := by
      rw [hmul]
      exact (pauliEnergyBarrier_mul_le_max_of_mem_centralizer hcent _).trans
        (max_le_max_left _ hbar_s)
    have hcan_le := hgpCanonicalZBarrierENat_le_of_canonicalZ hJ₂ hI₁ hcardJ₂ hcardI₁ hcan hz₀_ne
    have hstep_enat : (pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z₀) : ℕ∞) ≤
        max (pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) : ℕ∞)
          (((w_c / 2) * w_q : ℕ) : ℕ∞) := by
      rcases le_total (pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z))
        ((w_c / 2) * w_q) with h | h
      · rw [max_eq_right h] at hstep
        exact (Nat.cast_le.mpr hstep).trans (le_max_right _ _)
      · rw [max_eq_left h] at hstep
        exact (Nat.cast_le.mpr hstep).trans (le_max_left _ _)
    exact hcan_le.trans hstep_enat
  by_cases hle : hgpCanonicalZBarrierENat H₁ H₂ ≤ (((w_c / 2) * w_q : ℕ) : ℕ∞)
  · exact hle.trans (le_max_right _ _)
  · push Not at hle
    refine le_trans ?_ (le_max_left _ _)
    refine le_iInf fun z ↦ le_iInf fun hz ↦ le_iInf fun hnot ↦ ?_
    have h1 := hle_all z hz hnot
    rcases le_total (pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) : ℕ∞)
      (((w_c / 2) * w_q : ℕ) : ℕ∞) with h | h
    · rw [max_eq_right h] at h1
      exact absurd h1 (not_le_of_gt hle)
    · rwa [max_eq_left h] at h1

/-- Exact pure-`Z` equality when `(w_c * w_q : ℕ∞) ≤ hgpCanonicalZBarrierENat H₁ H₂`:
`hgpZBarrierENat H₁ H₂ = hgpCanonicalZBarrierENat H₁ H₂`. -/
theorem hgpZBarrierENat_eq_canonical_of_le {H₁ : Matrix C₁ V₁ (ZMod 2)}
    {H₂ : Matrix C₂ V₂ (ZMod 2)} {w_c w_q : ℕ}
    (hsp : IsSparseCSS (hgpCSSCode H₁ H₂) w_c w_q)
    (hge : ((w_c * w_q : ℕ) : ℕ∞) ≤ hgpCanonicalZBarrierENat H₁ H₂) :
    hgpZBarrierENat H₁ H₂ = hgpCanonicalZBarrierENat H₁ H₂ := by
  refine le_antisymm (hgpZBarrierENat_le_canonical H₁ H₂) ?_
  obtain ⟨J₂, hJ₂, hcardJ₂⟩ := exists_isComplementCoordSet H₂
  obtain ⟨I₁, hI₁, hcardI₁⟩ := exists_isComplementCoordSet H₁ᵀ
  refine le_iInf fun z ↦ le_iInf fun hz ↦ le_iInf fun hnot ↦ ?_
  obtain ⟨z₀, ⟨hcan, hdiff⟩, _⟩ := exists_unique_canonicalZ_equiv hJ₂ hI₁ hz
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hnot (by rwa [h0, add_zero] at hdiff)
  have hcan_le : hgpCanonicalZBarrierENat H₁ H₂ ≤
      (pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z₀) : ℕ∞) :=
    hgpCanonicalZBarrierENat_le_of_canonicalZ hJ₂ hI₁ hcardJ₂ hcardI₁ hcan hz₀_ne
  have hge_z₀ : w_c * w_q ≤ pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z₀) :=
    Nat.cast_le.mp (hge.trans hcan_le)
  have hmul : PauliOp.pauliZ z = PauliOp.pauliZ z₀ * PauliOp.pauliZ (z + z₀) := by
    ext q
    · simp
    · simp
    · simp only [PauliOp.zVec_mul, PauliOp.zVec_pauliZ, Pi.add_apply]
      have hz₀2 : z₀ q + z₀ q = 0 := by generalize z₀ q = a; revert a; decide
      rw [add_comm (z q) (z₀ q), ← add_assoc, hz₀2, zero_add]
  have hcent₀ : PauliOp.pauliZ z₀ ∈ (hgpCSSCode H₁ H₂).toStabilizerCode.centralizer := by
    rw [mem_centralizer_css_iff]
    exact ⟨by simpa using hcan.mulVec_hX_eq_zero, by simp⟩
  have hstab : PauliOp.pauliZ (z + z₀) ∈ (hgpCSSCode H₁ H₂).toStabilizerCode.stabilizer :=
    CSSCode.mem_stabilizer_toStabilizerCode_iff.mpr ⟨by simp, by simp, by simpa using hdiff⟩
  have heq : pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z₀) =
      pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) := by
    rw [hmul, hgpGenerators_eq]
    rw [hgpGenerators_eq] at hge_z₀
    exact pauliEnergyBarrier_mul_eq_of_le_css hsp hcent₀ hstab (.inl hge_z₀)
  rwa [← heq]

/-- **Unconditional Canonical Upper Bound** (`main.tex:196-198`): for any two binary matrices
`H₁, H₂`, `Δ(HGP(H₁, H₂)) ≤ Δ_can(H₁, H₂)`. -/
theorem quantumEnergyBarrierENat_hgp_le_canonical (H₁ : Matrix C₁ V₁ (ZMod 2))
    (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    quantumEnergyBarrierENat (hgpGenerators H₁ H₂) ≤ hgpCanonicalEnergyBarrierENat H₁ H₂ := by
  rw [quantumEnergyBarrierENat_hgp_eq_min, hgpCanonicalEnergyBarrierENat_eq]
  exact min_le_min (hgpZBarrierENat_le_canonical H₁ H₂) (hgpZBarrierENat_le_canonical H₂ H₁)

/-- **Unconditional Tight Max Bound** (`main.tex:44, 230`): under CSS matrix sparsity `(w_c, w_q)`,
`Δ_can(H₁, H₂) ≤ max (Δ(HGP(H₁, H₂))) ((w_c / 2) * w_q)`. -/
theorem hgpCanonicalEnergyBarrierENat_le_max {H₁ : Matrix C₁ V₁ (ZMod 2)}
    {H₂ : Matrix C₂ V₂ (ZMod 2)} {w_c w_q : ℕ}
    (hsp : IsSparseCSS (hgpCSSCode H₁ H₂) w_c w_q) :
    hgpCanonicalEnergyBarrierENat H₁ H₂ ≤
      max (quantumEnergyBarrierENat (hgpGenerators H₁ H₂)) (((w_c / 2) * w_q : ℕ) : ℕ∞) := by
  have h1 := hgpCanonicalZBarrierENat_le_max_zBarrier hsp
  have h2 := hgpCanonicalZBarrierENat_le_max_zBarrier (isSparseCSS_hgp_swap hsp)
  rw [quantumEnergyBarrierENat_hgp_eq_min, hgpCanonicalEnergyBarrierENat_eq,
    max_min_distrib_right]
  exact min_le_min h1 h2

/-- **Unconditional Additive `O(1)` Bound** (Abstract, `main.tex:44`): under CSS matrix sparsity
`(w_c, w_q)`, the quantum energy barrier equals the canonical energy barrier up to an additive
constant at most `w_c * w_q`:
`Δ(H) ≤ Δ_can(H) ≤ Δ(H) + w_c * w_q`. -/
theorem hgpCanonicalEnergyBarrierENat_le_add {H₁ : Matrix C₁ V₁ (ZMod 2)}
    {H₂ : Matrix C₂ V₂ (ZMod 2)} {w_c w_q : ℕ}
    (hsp : IsSparseCSS (hgpCSSCode H₁ H₂) w_c w_q) :
    hgpCanonicalEnergyBarrierENat H₁ H₂ ≤
      quantumEnergyBarrierENat (hgpGenerators H₁ H₂) + ((w_c * w_q : ℕ) : ℕ∞) := by
  refine (hgpCanonicalEnergyBarrierENat_le_max hsp).trans (max_le le_self_add ?_)
  have hhalf : (w_c / 2) * w_q ≤ w_c * w_q := Nat.mul_le_mul_right w_q (Nat.div_le_self w_c 2)
  exact (Nat.cast_le.mpr hhalf).trans le_add_self

/-- **General Finite-Size Canonical Equality**: under CSS matrix sparsity `(w_c, w_q)`, if
`w_c * w_q ≤ hgpCanonicalEnergyBarrierENat H₁ H₂`, then
`quantumEnergyBarrierENat (hgpGenerators H₁ H₂) = hgpCanonicalEnergyBarrierENat H₁ H₂`. -/
theorem quantumEnergyBarrierENat_hgp_eq_canonical_of_le {H₁ : Matrix C₁ V₁ (ZMod 2)}
    {H₂ : Matrix C₂ V₂ (ZMod 2)} {w_c w_q : ℕ}
    (hsp : IsSparseCSS (hgpCSSCode H₁ H₂) w_c w_q)
    (hge : ((w_c * w_q : ℕ) : ℕ∞) ≤ hgpCanonicalEnergyBarrierENat H₁ H₂) :
    quantumEnergyBarrierENat (hgpGenerators H₁ H₂) = hgpCanonicalEnergyBarrierENat H₁ H₂ := by
  rw [hgpCanonicalEnergyBarrierENat_eq, le_min_iff] at hge
  rw [quantumEnergyBarrierENat_hgp_eq_min, hgpCanonicalEnergyBarrierENat_eq,
    hgpZBarrierENat_eq_canonical_of_le hsp hge.1,
    hgpZBarrierENat_eq_canonical_of_le (isSparseCSS_hgp_swap hsp) hge.2]

/-- **Theorem 2 (`ℕ∞` finite-size form)** (`\label{thm:hypergraph_ldpc_energy_barrier}`,
Eq. (1), `main.tex:67, 235-242`): for any `(w_c, w_q)` CSS-sparse hypergraph product code with
matched sector activity `(0 < k₁ ↔ 0 < k₂) ∧ (0 < k₁ᵀ ↔ 0 < k₂ᵀ)`, if all four parent classical
energy barriers are at least `w_c * w_q`, then
`Δ(H) = min (Δ(H₁), Δ(H₂), Δ(H₁ᵀ), Δ(H₂ᵀ))`. -/
theorem thm_hypergraph_ldpc_energy_barrier_enat {H₁ : Matrix C₁ V₁ (ZMod 2)}
    {H₂ : Matrix C₂ V₂ (ZMod 2)} {w_c w_q : ℕ}
    (hsp : IsSparseCSS (hgpCSSCode H₁ H₂) w_c w_q)
    (hmatch12 : 0 < Module.finrank (ZMod 2) H₁.checkedBy ↔
      0 < Module.finrank (ZMod 2) H₂.checkedBy)
    (hmatchT : 0 < Module.finrank (ZMod 2) H₁ᵀ.checkedBy ↔
      0 < Module.finrank (ZMod 2) H₂ᵀ.checkedBy)
    (hge : ((w_c * w_q : ℕ) : ℕ∞) ≤
      min (min (classicalEnergyBarrierENat H₁) (classicalEnergyBarrierENat H₂))
        (min (classicalEnergyBarrierENat H₁ᵀ) (classicalEnergyBarrierENat H₂ᵀ))) :
    quantumEnergyBarrierENat (hgpGenerators H₁ H₂) =
      min (min (classicalEnergyBarrierENat H₁) (classicalEnergyBarrierENat H₂))
        (min (classicalEnergyBarrierENat H₁ᵀ) (classicalEnergyBarrierENat H₂ᵀ)) := by
  have hcan := hgpCanonicalEnergyBarrierENat_eq_min_parents H₁ H₂ hmatch12 hmatchT
  rw [← hcan] at hge ⊢
  exact quantumEnergyBarrierENat_hgp_eq_canonical_of_le hsp hge

/-- **Theorem 2 (total-degree generator sparsity form)**: identical equality under
`IsSparseGenerators (hgpGenerators H₁ H₂) w_c w_q`. -/
theorem thm_hypergraph_ldpc_energy_barrier_enat_of_sparseGenerators
    {H₁ : Matrix C₁ V₁ (ZMod 2)} {H₂ : Matrix C₂ V₂ (ZMod 2)} {w_c w_q : ℕ}
    (hsp : IsSparseGenerators (hgpGenerators H₁ H₂) w_c w_q)
    (hmatch12 : 0 < Module.finrank (ZMod 2) H₁.checkedBy ↔
      0 < Module.finrank (ZMod 2) H₂.checkedBy)
    (hmatchT : 0 < Module.finrank (ZMod 2) H₁ᵀ.checkedBy ↔
      0 < Module.finrank (ZMod 2) H₂ᵀ.checkedBy)
    (hge : ((w_c * w_q : ℕ) : ℕ∞) ≤
      min (min (classicalEnergyBarrierENat H₁) (classicalEnergyBarrierENat H₂))
        (min (classicalEnergyBarrierENat H₁ᵀ) (classicalEnergyBarrierENat H₂ᵀ))) :
    quantumEnergyBarrierENat (hgpGenerators H₁ H₂) =
      min (min (classicalEnergyBarrierENat H₁) (classicalEnergyBarrierENat H₂))
        (min (classicalEnergyBarrierENat H₁ᵀ) (classicalEnergyBarrierENat H₂ᵀ)) :=
  thm_hypergraph_ldpc_energy_barrier_enat
    (IsSparseGenerators.toIsSparseCSS (by rwa [← hgpGenerators_eq])) hmatch12 hmatchT hge

/-- **Theorem 2 (parent row/column weight form)** (`main.tex:236`): given row and column weight
bounds `(d₁r, d₁c)` on `H₁` and `(d₂r, d₂c)` on `H₂`, if the parent classical energy barriers are
at least `max (d₁r + d₂c) (d₂r + d₁c) * max (max d₁r d₁c) (max d₂r d₂c)`, then
`Δ(H) = min (Δ(H₁), Δ(H₂), Δ(H₁ᵀ), Δ(H₂ᵀ))`. -/
theorem thm_hypergraph_ldpc_energy_barrier_of_parent_degrees
    {H₁ : Matrix C₁ V₁ (ZMod 2)} {H₂ : Matrix C₂ V₂ (ZMod 2)} {d₁r d₁c d₂r d₂c : ℕ}
    (h₁r : ∀ c₁, hammingNorm (H₁.row c₁) ≤ d₁r) (h₁c : ∀ v₁, hammingNorm (H₁.col v₁) ≤ d₁c)
    (h₂r : ∀ c₂, hammingNorm (H₂.row c₂) ≤ d₂r) (h₂c : ∀ v₂, hammingNorm (H₂.col v₂) ≤ d₂c)
    (hmatch12 : 0 < Module.finrank (ZMod 2) H₁.checkedBy ↔
      0 < Module.finrank (ZMod 2) H₂.checkedBy)
    (hmatchT : 0 < Module.finrank (ZMod 2) H₁ᵀ.checkedBy ↔
      0 < Module.finrank (ZMod 2) H₂ᵀ.checkedBy)
    (hge : ((max (d₁r + d₂c) (d₂r + d₁c) * max (max d₁r d₁c) (max d₂r d₂c) : ℕ) : ℕ∞) ≤
      min (min (classicalEnergyBarrierENat H₁) (classicalEnergyBarrierENat H₂))
        (min (classicalEnergyBarrierENat H₁ᵀ) (classicalEnergyBarrierENat H₂ᵀ))) :
    quantumEnergyBarrierENat (hgpGenerators H₁ H₂) =
      min (min (classicalEnergyBarrierENat H₁) (classicalEnergyBarrierENat H₂))
        (min (classicalEnergyBarrierENat H₁ᵀ) (classicalEnergyBarrierENat H₂ᵀ)) :=
  thm_hypergraph_ldpc_energy_barrier_enat (isSparseCSS_hgpCSSCode h₁r h₁c h₂r h₂c)
    hmatch12 hmatchT hge

private lemma enat_coe_min (a b : ℕ) : ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) (b : ℕ∞) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

/-- **Theorem 2 (`ℕ`-valued form, all four parent codes nontrivial)**
(`\label{thm:hypergraph_ldpc_energy_barrier}`, `main.tex:154, 235-242`): when all four parent
codes `H₁, H₂, H₁ᵀ, H₂ᵀ` have positive dimension and energy barrier at least `w_c * w_q`,
`quantumEnergyBarrier (hgpGenerators H₁ H₂) = min (min (Δ(H₁)) (Δ(H₂))) (min (Δ(H₁ᵀ)) (Δ(H₂ᵀ)))`. -/
theorem thm_hypergraph_ldpc_energy_barrier_nat {H₁ : Matrix C₁ V₁ (ZMod 2)}
    {H₂ : Matrix C₂ V₂ (ZMod 2)} {w_c w_q : ℕ}
    (hsp : IsSparseCSS (hgpCSSCode H₁ H₂) w_c w_q)
    (hk₁ : 0 < Module.finrank (ZMod 2) H₁.checkedBy)
    (hk₂ : 0 < Module.finrank (ZMod 2) H₂.checkedBy)
    (hk₁T : 0 < Module.finrank (ZMod 2) H₁ᵀ.checkedBy)
    (hk₂T : 0 < Module.finrank (ZMod 2) H₂ᵀ.checkedBy)
    (hge : w_c * w_q ≤
      min (min (classicalEnergyBarrier H₁) (classicalEnergyBarrier H₂))
        (min (classicalEnergyBarrier H₁ᵀ) (classicalEnergyBarrier H₂ᵀ))) :
    quantumEnergyBarrier (hgpGenerators H₁ H₂) =
      min (min (classicalEnergyBarrier H₁) (classicalEnergyBarrier H₂))
        (min (classicalEnergyBarrier H₁ᵀ) (classicalEnergyBarrier H₂ᵀ)) := by
  have hk_hgp : 0 < (hgpGenerators H₁ H₂).code.numLogicalQubits := by
    rw [hgpGenerators_eq, cssStabilizerGenerators_code, hgp_numLogicalQubits_eq]
    exact Nat.add_pos_left (Nat.mul_pos hk₁ hk₂) _
  have hcoe_min :
      min (min (classicalEnergyBarrierENat H₁) (classicalEnergyBarrierENat H₂))
        (min (classicalEnergyBarrierENat H₁ᵀ) (classicalEnergyBarrierENat H₂ᵀ)) =
      ((min (min (classicalEnergyBarrier H₁) (classicalEnergyBarrier H₂))
        (min (classicalEnergyBarrier H₁ᵀ) (classicalEnergyBarrier H₂ᵀ)) : ℕ) : ℕ∞) := by
    rw [classicalEnergyBarrierENat_eq_coe H₁ hk₁, classicalEnergyBarrierENat_eq_coe H₂ hk₂,
      classicalEnergyBarrierENat_eq_coe H₁ᵀ hk₁T, classicalEnergyBarrierENat_eq_coe H₂ᵀ hk₂T,
      ← enat_coe_min, ← enat_coe_min, ← enat_coe_min]
  have hmain := thm_hypergraph_ldpc_energy_barrier_enat hsp
    (iff_of_true hk₁ hk₂) (iff_of_true hk₁T hk₂T) (by rw [hcoe_min]; exact Nat.cast_le.mpr hge)
  rw [quantumEnergyBarrierENat_eq_coe _ hk_hgp, hcoe_min] at hmain
  exact Nat.cast_injective hmain

/-- **Theorem 2 (`ℕ`-valued specialization for full-row-rank parent matrices)**: when `H₁, H₂`
have positive code dimension (`0 < k₁, k₂`), full row rank (`k₁ᵀ = k₂ᵀ = 0`), and
`w_c * w_q ≤ min (Δ(H₁)) (Δ(H₂))`, then
`quantumEnergyBarrier (hgpGenerators H₁ H₂) = min (Δ(H₁)) (Δ(H₂))`. -/
theorem thm_hypergraph_ldpc_energy_barrier_fullRowRank {H₁ : Matrix C₁ V₁ (ZMod 2)}
    {H₂ : Matrix C₂ V₂ (ZMod 2)} {w_c w_q : ℕ}
    (hsp : IsSparseCSS (hgpCSSCode H₁ H₂) w_c w_q)
    (hk₁ : 0 < Module.finrank (ZMod 2) H₁.checkedBy)
    (hk₂ : 0 < Module.finrank (ZMod 2) H₂.checkedBy)
    (hk₁T : Module.finrank (ZMod 2) H₁ᵀ.checkedBy = 0)
    (hk₂T : Module.finrank (ZMod 2) H₂ᵀ.checkedBy = 0)
    (hge : w_c * w_q ≤ min (classicalEnergyBarrier H₁) (classicalEnergyBarrier H₂)) :
    quantumEnergyBarrier (hgpGenerators H₁ H₂) =
      min (classicalEnergyBarrier H₁) (classicalEnergyBarrier H₂) := by
  have hk_hgp : 0 < (hgpGenerators H₁ H₂).code.numLogicalQubits := by
    rw [hgpGenerators_eq, cssStabilizerGenerators_code, hgp_numLogicalQubits_eq]
    exact Nat.add_pos_left (Nat.mul_pos hk₁ hk₂) _
  have h1T_top : classicalEnergyBarrierENat H₁ᵀ = ⊤ :=
    (classicalEnergyBarrierENat_eq_top_iff H₁ᵀ).mpr hk₁T
  have h2T_top : classicalEnergyBarrierENat H₂ᵀ = ⊤ :=
    (classicalEnergyBarrierENat_eq_top_iff H₂ᵀ).mpr hk₂T
  have hcoe :
      min (min (classicalEnergyBarrierENat H₁) (classicalEnergyBarrierENat H₂))
        (min (classicalEnergyBarrierENat H₁ᵀ) (classicalEnergyBarrierENat H₂ᵀ)) =
      ((min (classicalEnergyBarrier H₁) (classicalEnergyBarrier H₂) : ℕ) : ℕ∞) := by
    rw [classicalEnergyBarrierENat_eq_coe H₁ hk₁, classicalEnergyBarrierENat_eq_coe H₂ hk₂,
      h1T_top, h2T_top, min_self, min_top_right, ← enat_coe_min]
  have hmain := thm_hypergraph_ldpc_energy_barrier_enat hsp
    (iff_of_true hk₁ hk₂) (iff_of_false (by omega) (by omega))
    (by rw [hcoe]; exact Nat.cast_le.mpr hge)
  rw [quantumEnergyBarrierENat_eq_coe _ hk_hgp, hcoe] at hmain
  exact Nat.cast_injective hmain

/-- **Theorem 2 (Asymptotic LDPC Family Form)** (`\label{thm:hypergraph_ldpc_energy_barrier}`,
`main.tex:235-240`): for any family of hypergraph product codes with uniformly `O(1)`-bounded
row and column weights and matched sector activity whose parent classical energy barriers are
eventually at least `w_c * w_q` (e.g., diverging to `⊤`), eventually
`Δ(H_n) = min (Δ(H₁ n), Δ(H₂ n), Δ((H₁ n)ᵀ), Δ((H₂ n)ᵀ))`. -/
theorem thm_hypergraph_ldpc_energy_barrier_asymptotic
    {V₁ C₁ V₂ C₂ : ℕ → Type*}
    [∀ n, Fintype (V₁ n)] [∀ n, Fintype (C₁ n)] [∀ n, Fintype (V₂ n)] [∀ n, Fintype (C₂ n)]
    [∀ n, DecidableEq (V₁ n)] [∀ n, DecidableEq (C₁ n)]
    [∀ n, DecidableEq (V₂ n)] [∀ n, DecidableEq (C₂ n)]
    (H₁ : ∀ n, Matrix (C₁ n) (V₁ n) (ZMod 2)) (H₂ : ∀ n, Matrix (C₂ n) (V₂ n) (ZMod 2))
    {d₁r d₁c d₂r d₂c : ℕ}
    (h₁r : ∀ n c₁, hammingNorm ((H₁ n).row c₁) ≤ d₁r)
    (h₁c : ∀ n v₁, hammingNorm ((H₁ n).col v₁) ≤ d₁c)
    (h₂r : ∀ n c₂, hammingNorm ((H₂ n).row c₂) ≤ d₂r)
    (h₂c : ∀ n v₂, hammingNorm ((H₂ n).col v₂) ≤ d₂c)
    (hmatch12 : ∀ᶠ n in atTop,
      0 < Module.finrank (ZMod 2) (H₁ n).checkedBy ↔
        0 < Module.finrank (ZMod 2) (H₂ n).checkedBy)
    (hmatchT : ∀ᶠ n in atTop,
      0 < Module.finrank (ZMod 2) (H₁ n)ᵀ.checkedBy ↔
        0 < Module.finrank (ZMod 2) (H₂ n)ᵀ.checkedBy)
    (hgrow : ∀ᶠ n in atTop,
      ((max (d₁r + d₂c) (d₂r + d₁c) * max (max d₁r d₁c) (max d₂r d₂c) : ℕ) : ℕ∞) ≤
        min (min (classicalEnergyBarrierENat (H₁ n)) (classicalEnergyBarrierENat (H₂ n)))
          (min (classicalEnergyBarrierENat (H₁ n)ᵀ) (classicalEnergyBarrierENat (H₂ n)ᵀ))) :
    ∀ᶠ n in atTop,
      quantumEnergyBarrierENat (hgpGenerators (H₁ n) (H₂ n)) =
        min (min (classicalEnergyBarrierENat (H₁ n)) (classicalEnergyBarrierENat (H₂ n)))
          (min (classicalEnergyBarrierENat (H₁ n)ᵀ) (classicalEnergyBarrierENat (H₂ n)ᵀ)) := by
  filter_upwards [hmatch12, hmatchT, hgrow] with n hm12 hmT hg
  exact thm_hypergraph_ldpc_energy_barrier_of_parent_degrees
    (h₁r n) (h₁c n) (h₂r n) (h₂c n) hm12 hmT hg

end MainTheorem

end Papers.arxiv_2407_20526
