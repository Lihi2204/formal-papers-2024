module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Stylianou, Vladimir Sidorenko,
   Christian Deppe, Holger Boche, "Minimal Trellises for non-Degenerate and Degenerate Decoding
   of Quantum Stabilizer Codes", arXiv:2410.07897 (v1), https://arxiv.org/abs/2410.07897v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07897.CSSTrellis
public import Papers.arxiv_2410_07897.ComplexityBounds
public import Papers.arxiv_2410_07897.Counterexamples

import Mathlib.Tactic

/-!
# Table 1 Multi-Goal Trellises (`[[7, 1, 3]]`, `[[9, 1, 3]]`, `[[15, 1, 3]]`) and Parity Obstruction

Formalizes the remaining Table 1 minimal multi-goal trellises (`samplepaper.tex:1140-1142`)
together with a permutation-invariant edge-parity obstruction (`even_numEdges_of_no_zero_col`):
- **Edge-parity obstruction (`even_numEdges_of_no_zero_col`, `even_numEdges_of_perm_no_zero_col`)**:
  whenever `H` has no identically trivial coordinate, every minimal multi-goal trellis presenting
  `(H, H')`—and every minimal multi-goal trellis under any coordinate permutation—has an even
  number of edges, ruling out Table 1's odd edge counts `293` (`[[7, 1, 3]]` `T`), `131`
  (`[[9, 1, 3]]` `T`), and `273` (`[[15, 1, 3]]` `T_X`) under all qubit permutations.
- **Steane `[[7, 1, 3]]` joint trellis (`steaneJointTrellis`)**: `|V| = 185`, `|E| = 292`,
  `2|E| - |V| = 399` (refuting Table 1's `|E| = 293`, `2|E| - |V| = 401`).
- **Shor `[[9, 1, 3]]` CSS trellises (`shorTrellisX`, `shorTrellisZ`, `shorJointTrellis`)**:
  `T_X` (`|V| = 27`, `|E| = 30`, `2|E| - |V| = 33 ≠ 32`), `T_Z` (`|V| = 27`, `|E| = 42`,
  `2|E| - |V| = 57`), and `T` (`|V| = 85 ≠ 81`, `|E| = 148 ≠ 131`, `2|E| - |V| = 211 ≠ 183`).
- **QRM `[[15, 1, 3]]` CSS code & trellises (`qrmC1`, `qrmC2`, `qrmTrellisX`, `qrmTrellisZ`,
  `qrmJointTrellis`)**: `T_X` (`|V_X| = 221`, `|E_X| = 250`, `2|E_X| - |V_X| = 279`, refuting
  Table 1's `219, 273, 246`), `T_Z` (`|V_Z| = 221`, `|E_Z| = 378`, `2|E_Z| - |V_Z| = 535`), and
  `T` (`|V| = 4777`, `|E| = 8868`, `2|E| - |V| = 12959`).
-/

public section

namespace Papers.arxiv_2410_07897

open QuantumInformation TauCeti

universe u

/-! ## 1. Permutation-Invariant Edge-Parity Obstruction -/

/-- Coordinate permutation `w ↦ w ∘ σ` as a group automorphism of `Fin n → Pauli1`. -/
def permPauliMulEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → Pauli1) ≃* (Fin n → Pauli1) where
  toFun w := w ∘ σ
  invFun w := w ∘ σ.symm
  left_inv w := funext fun i ↦ by simp
  right_inv w := funext fun i ↦ by simp
  map_mul' _ _ := rfl

/-- Image of a Pauli subgroup `K ≤ (Fin n → Pauli1)` under coordinate permutation `σ`. -/
def permPauliSubgroup {n : ℕ} (σ : Equiv.Perm (Fin n)) (K : Subgroup (Fin n → Pauli1)) :
    Subgroup (Fin n → Pauli1) :=
  K.map (permPauliMulEquiv σ).toMonoidHom

@[simp] theorem mem_permPauliSubgroup_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (K : Subgroup (Fin n → Pauli1)) (w : Fin n → Pauli1) :
    w ∈ permPauliSubgroup σ K ↔ w ∘ σ.symm ∈ K := by
  rw [permPauliSubgroup, Subgroup.mem_map]
  refine ⟨?_, fun hw ↦ ⟨w ∘ σ.symm, hw, funext fun i ↦ by dsimp [permPauliMulEquiv]; simp⟩⟩
  rintro ⟨v, hv, rfl⟩
  convert hv using 1; ext i; dsimp [permPauliMulEquiv]; simp

theorem permPauliSubgroup_mono {n : ℕ} (σ : Equiv.Perm (Fin n))
    {H' H : Subgroup (Fin n → Pauli1)} (hsub : H' ≤ H) :
    permPauliSubgroup σ H' ≤ permPauliSubgroup σ H :=
  Subgroup.map_mono hsub

/-- Coordinate permutation `α ↦ α ∘ σ` on binary linear codes. -/
def permLinearCode {n : ℕ} (σ : Equiv.Perm (Fin n)) (C : LinearCode (ZMod 2) (Fin n)) :
    LinearCode (ZMod 2) (Fin n) :=
  C.comap ({ toFun := fun α ↦ α ∘ σ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))

@[simp] theorem mem_permLinearCode_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C : LinearCode (ZMod 2) (Fin n)) (α : Fin n → ZMod 2) :
    α ∈ permLinearCode σ C ↔ α ∘ σ ∈ C := Iff.rfl

private lemma dotProduct_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (u v : Fin n → ZMod 2) :
    (u ∘ σ) ⬝ᵥ (v ∘ σ) = u ⬝ᵥ v :=
  Equiv.sum_comp σ (fun i ↦ u i * v i)

theorem permLinearCode_dual_le {n : ℕ} (σ : Equiv.Perm (Fin n))
    {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hdual : C₂.euclideanDual ≤ C₁) :
    (permLinearCode σ C₂).euclideanDual ≤ permLinearCode σ C₁ := by
  intro α hα; rw [mem_permLinearCode_iff]
  refine hdual (Submodule.mem_euclideanDual'.mpr fun β hβ ↦ ?_)
  have hβ' : β ∘ σ.symm ∈ permLinearCode σ C₂ := by
    rw [mem_permLinearCode_iff]; convert hβ using 1; ext i; simp
  have hdot := Submodule.mem_euclideanDual'.mp hα (β ∘ σ.symm) hβ'
  rw [← dotProduct_comp_perm σ] at hdot
  convert hdot using 2; ext i; simp

theorem cssNormalizerX_permLinearCode {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C₂ : LinearCode (ZMod 2) (Fin n)) :
    cssNormalizerX (permLinearCode σ C₂) = permPauliSubgroup σ.symm (cssNormalizerX C₂) := by
  ext w; rw [mem_cssNormalizerX_iff, mem_permPauliSubgroup_iff, Equiv.symm_symm,
    mem_cssNormalizerX_iff]
  refine ⟨fun ⟨α, hα, hw⟩ ↦ ⟨α ∘ σ, hα, funext fun i ↦ ?_⟩,
    fun ⟨α, hα, hw⟩ ↦ ⟨α ∘ σ.symm, ?_, funext fun i ↦ ?_⟩⟩
  · have h := congrFun hw (σ i); change w (σ i) = cssXVec α (σ i) at h
    exact h
  · rw [mem_permLinearCode_iff]; convert hα using 1; ext i; simp
  · have h := congrFun hw (σ.symm i); change w (σ (σ.symm i)) = cssXVec α (σ.symm i) at h
    rw [Equiv.apply_symm_apply] at h; exact h

theorem cssNormalizerZ_permLinearCode {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C₁ : LinearCode (ZMod 2) (Fin n)) :
    cssNormalizerZ (permLinearCode σ C₁) = permPauliSubgroup σ.symm (cssNormalizerZ C₁) := by
  ext w; rw [mem_cssNormalizerZ_iff, mem_permPauliSubgroup_iff, Equiv.symm_symm,
    mem_cssNormalizerZ_iff]
  refine ⟨fun ⟨β, hβ, hw⟩ ↦ ⟨β ∘ σ, hβ, funext fun i ↦ ?_⟩,
    fun ⟨β, hβ, hw⟩ ↦ ⟨β ∘ σ.symm, ?_, funext fun i ↦ ?_⟩⟩
  · have h := congrFun hw (σ i); change w (σ i) = cssZVec β (σ i) at h
    exact h
  · rw [mem_permLinearCode_iff]; convert hβ using 1; ext i; simp
  · have h := congrFun hw (σ.symm i); change w (σ (σ.symm i)) = cssZVec β (σ.symm i) at h
    rw [Equiv.apply_symm_apply] at h; exact h

theorem cssStabilizerX_permLinearCode {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C₁ : LinearCode (ZMod 2) (Fin n)) :
    cssStabilizerX (permLinearCode σ C₁) = permPauliSubgroup σ.symm (cssStabilizerX C₁) := by
  ext w; rw [mem_cssStabilizerX_iff, mem_permPauliSubgroup_iff, Equiv.symm_symm,
    mem_cssStabilizerX_iff]
  have heq : (permLinearCode σ C₁).euclideanDual = permLinearCode σ C₁.euclideanDual := by
    ext α; simp only [Submodule.mem_euclideanDual', mem_permLinearCode_iff]
    refine ⟨fun h β hβ ↦ ?_, fun h β hβ ↦ ?_⟩
    · have h1 := h (β ∘ σ.symm) (by convert hβ using 1; ext i; simp)
      rw [← dotProduct_comp_perm σ] at h1
      convert h1 using 2; ext i; simp
    · rw [← dotProduct_comp_perm σ]; exact h (β ∘ σ) hβ
  rw [heq]
  refine ⟨fun ⟨α, hα, hw⟩ ↦ ⟨α ∘ σ, hα, funext fun i ↦ ?_⟩,
    fun ⟨α, hα, hw⟩ ↦ ⟨α ∘ σ.symm, ?_, funext fun i ↦ ?_⟩⟩
  · have h := congrFun hw (σ i); change w (σ i) = cssXVec α (σ i) at h
    exact h
  · rw [mem_permLinearCode_iff]; convert hα using 1; ext i; simp
  · have h := congrFun hw (σ.symm i); change w (σ (σ.symm i)) = cssXVec α (σ.symm i) at h
    rw [Equiv.apply_symm_apply] at h; exact h

/-- **Edge-parity obstruction (`even_numEdges_of_no_zero_col`)**: if `H` has no identically trivial
coordinate (`∀ t, ∃ w ∈ H, w t ≠ 1`), then every minimal multi-goal trellis presenting
`(H, H')` has an even number of edges in every section and an even total edge count `T.numEdges`. -/
theorem even_numEdges_of_no_zero_col {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    (hcol : ∀ t : Fin n, ∃ w ∈ H, w t ≠ 1)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (subgroupJointCode hsub e)) : Even T.numEdges := by
  obtain ⟨iso⟩ := isMinimalJoint_subgroup_iso_canonical hsub e hMin
  have ⟨hP, _, _⟩ := (isMinimalJoint_subgroup_iff_isReduced_isBiproper hsub e).mp hMin
  have hsec (t : Fin n) : Even ((T.E t).card) := by
    have hcard : (T.E t).card = 2 ^ (Module.finrank (ZMod 2) (phaseSubmodule H) -
        (pastDim H' t.castSucc + futDim H t.succ)) := by
      rw [← trellisIso_card_E iso t, jointCanonicalTrellis_subgroup_card_E]
    have hne1 : (T.E t).card ≠ 1 := fun h1 ↦ by
      obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
      obtain ⟨w, hwH, hwt⟩ := hcol t
      have hcode : T.code = (H : Set (Fin n → Pauli1)) :=
        hP.code_eq_union.trans (subgroupJointCode_union hsub e)
      obtain ⟨p₁, hp₁⟩ := (Trellis.mem_code_iff T).mp (hcode ▸ (SetLike.mem_coe.mpr H.one_mem))
      obtain ⟨p₂, hp₂⟩ := (Trellis.mem_code_iff T).mp (hcode ▸ (SetLike.mem_coe.mpr hwH))
      have he1 : (p₁.verts t.castSucc, p₁.verts t.succ, p₁.word t) = e₀ :=
        Finset.mem_singleton.mp (he₀ ▸ p₁.edge_mem t)
      have he2 : (p₂.verts t.castSucc, p₂.verts t.succ, p₂.word t) = e₀ :=
        Finset.mem_singleton.mp (he₀ ▸ p₂.edge_mem t)
      have hp₁' := congrFun hp₁ t
      have hp₂' := congrFun hp₂ t
      have hwt' : w t = (1 : Fin n → Pauli1) t := by
        rw [← hp₂', ← hp₁']
        exact (congrArg (fun x ↦ x.2.2) he2).trans (congrArg (fun x ↦ x.2.2) he1).symm
      exact hwt hwt'
    rw [hcard] at hne1 ⊢
    have hd : Module.finrank (ZMod 2) (phaseSubmodule H) -
        (pastDim H' t.castSucc + futDim H t.succ) ≠ 0 := fun hd0 ↦ by simp [hd0] at hne1
    exact even_iff_two_dvd.mpr (dvd_pow_self 2 hd)
  rw [trellis_numEdges_eq]
  exact Finset.sum_induction _ Even (fun _ _ ↦ Even.add) Even.zero fun t _ ↦ hsec t

/-- Permutation-invariant corollary: under ANY coordinate permutation `σ : Equiv.Perm (Fin n)`,
every minimal multi-goal trellis presenting the permuted coset joint code has `Even T.numEdges`. -/
theorem even_numEdges_of_perm_no_zero_col {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (hcol : ∀ t : Fin n, ∃ w ∈ H, w t ≠ 1) (σ : Equiv.Perm (Fin n))
    (e : Fin m ≃ (↥(permPauliSubgroup σ H) ⧸
      (permPauliSubgroup σ H').subgroupOf (permPauliSubgroup σ H)))
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (subgroupJointCode (permPauliSubgroup_mono σ hsub) e)) :
    Even T.numEdges := by
  refine even_numEdges_of_no_zero_col (permPauliSubgroup_mono σ hsub) e (fun t ↦ ?_) hMin
  obtain ⟨w, hwH, hwt⟩ := hcol (σ t)
  refine ⟨permPauliMulEquiv σ w, ?_, hwt⟩
  rw [mem_permPauliSubgroup_iff]; convert hwH using 1; ext i; simp [permPauliMulEquiv]

/-! ## 2. Shared Restricted-TOF Joint CSS Helpers -/

private lemma finrank_checkedBy_pivots {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (hli : ∀ g : Fin r → ZMod 2, ∑ i, g i • H.row i = 0 → ∀ i, g i = 0) :
    Module.finrank (ZMod 2) H.checkedBy = n - r := by
  have hd := Submodule.finrank_add_finrank_euclideanDual H.checkedBy
  have heq : Module.finrank (ZMod 2) H.checkedBy.euclideanDual = r := by
    rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual,
      Matrix.generatedBy_eq_span_rows]
    exact (finrank_span_eq_card (Fintype.linearIndependent_iff.mpr hli)).trans (Fintype.card_fin r)
  rw [Fintype.card_fin, heq] at hd; omega

private lemma checkedBy_dual_le' {r₁ r₂ n : ℕ} (H₁ : Matrix (Fin r₁) (Fin n) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n) (ZMod 2)) (h : H₂.generatedBy ≤ H₁.checkedBy) :
    (Matrix.checkedBy H₂).euclideanDual ≤ Matrix.checkedBy H₁ := by
  nth_rw 1 [Matrix.checkedBy_eq_euclideanDual_generatedBy]
  rwa [Submodule.euclideanDual_euclideanDual]

private lemma cssDim_eq_of_finrank' {n : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
    (hdual : C₂.euclideanDual ≤ C₁) :
    cssDim C₁ C₂ + n = Module.finrank (ZMod 2) C₂ + Module.finrank (ZMod 2) C₁ := by
  have h := (cssStabilizerCode C₁ C₂ hdual).finrank_N_eff
  rw [cssStabilizerCode_N_eff, (Submodule.prodEquiv C₂ C₁).finrank_eq, Module.finrank_prod] at h
  omega

private lemma subgroup_closure_eq_of_mem {G : Type*} [Group G] {r₁ r₂ : ℕ}
    (f₁ : Fin r₁ → G) (f₂ : Fin r₂ → G)
    (h12 : ∀ i, f₁ i ∈ Subgroup.closure (Set.range f₂))
    (h21 : ∀ j, f₂ j ∈ Subgroup.closure (Set.range f₁)) :
    Subgroup.closure (Set.range f₁) = Subgroup.closure (Set.range f₂) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]; exact Set.range_subset_iff.mpr h12
  · rw [Subgroup.closure_le]; exact Set.range_subset_iff.mpr h21

private lemma cosetWordProd_single_indep_of_dual {n rS : ℕ} {G_S : Fin rS → Fin n → Pauli1}
    {G_L : Fin 1 → Fin n → Pauli1} (u : Fin n → Pauli1) (hS : ∀ i, pauliInner u (G_S i) = 0)
    (hL : pauliInner u (G_L 0) ≠ 0) {b₁ b₂ : Fin 1 → Bool}
    (hmem : cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ Subgroup.closure (Set.range G_S)) :
    b₁ = b₂ := by
  have h0 : pauliInner u (cosetWordProd G_L b₁ * cosetWordProd G_L b₂) = 0 := by
    have hin : ∀ x ∈ Subgroup.closure (Set.range G_S), pauliInner u x = 0 := fun x hx ↦ by
      induction hx using Subgroup.closure_induction with
      | mem _ hm => obtain ⟨i, rfl⟩ := hm; exact hS i
      | one => simp
      | mul _ _ _ _ a b => rw [pauliInner_mul_right, a, b, add_zero]
      | inv x _ a => rwa [show x⁻¹ = x from funext fun _ ↦ Pauli1.inv_eq_self _]
    exact hin _ hmem
  rw [cosetWordProd_mul, cosetWordProd_def, Fin.prod_univ_one] at h0
  ext j; fin_cases j; cases h1 : b₁ 0 <;> cases h2 : b₂ 0 <;> simp_all

private lemma closure_append_eq_css_S_group {n rX rZ : ℕ}
    {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hdual : C₂.euclideanDual ≤ C₁)
    {G_SX : Fin rX → Fin n → Pauli1} {G_SZ : Fin rZ → Fin n → Pauli1}
    (hSX : Subgroup.closure (Set.range G_SX) = cssStabilizerX C₁)
    (hSZ : Subgroup.closure (Set.range G_SZ) = cssStabilizerZ C₂) :
    Subgroup.closure (Set.range (Fin.append G_SX G_SZ)) =
      (cssStabilizerCode C₁ C₂ hdual).S_group := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]; rintro _ ⟨k, rfl⟩; induction k using Fin.addCases with
    | left i =>
      rw [Fin.append_left, SetLike.mem_coe, mem_cssStabilizerCode_S_group_iff]
      exact ⟨G_SX i, hSX ▸ Subgroup.subset_closure ⟨i, rfl⟩, 1,
        (cssStabilizerZ C₂).one_mem, (mul_one _).symm⟩
    | right j =>
      rw [Fin.append_right, SetLike.mem_coe, mem_cssStabilizerCode_S_group_iff]
      exact ⟨1, (cssStabilizerX C₁).one_mem, G_SZ j,
        hSZ ▸ Subgroup.subset_closure ⟨j, rfl⟩, (one_mul _).symm⟩
  · rintro e he
    obtain ⟨x, hx, z, hz, rfl⟩ := mem_cssStabilizerCode_S_group_iff.mp (SetLike.mem_coe.mp he)
    rw [← hSX] at hx; rw [← hSZ] at hz
    have hsubX : Subgroup.closure (Set.range G_SX) ≤
        Subgroup.closure (Set.range (Fin.append G_SX G_SZ)) :=
      Subgroup.closure_mono (Set.range_subset_iff.mpr fun i ↦
        ⟨Fin.castAdd rZ i, Fin.append_left G_SX G_SZ i⟩)
    have hsubZ : Subgroup.closure (Set.range G_SZ) ≤
        Subgroup.closure (Set.range (Fin.append G_SX G_SZ)) :=
      Subgroup.closure_mono (Set.range_subset_iff.mpr fun j ↦
        ⟨Fin.natAdd rX j, Fin.append_right G_SX G_SZ j⟩)
    exact Subgroup.mul_mem _ (hsubX hx) (hsubZ hz)

private lemma append_mem_css_N_group {n k : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
    (hdual : C₂.euclideanDual ≤ C₁) {G_LX G_LZ : Fin k → Fin n → Pauli1}
    (hLX : ∀ j, G_LX j ∈ cssNormalizerX C₂) (hLZ : ∀ j, G_LZ j ∈ cssNormalizerZ C₁)
    (j : Fin (k + k)) : Fin.append G_LX G_LZ j ∈ (cssStabilizerCode C₁ C₂ hdual).N_group := by
  induction j using Fin.addCases with
  | left i =>
    rw [Fin.append_left, mem_cssStabilizerCode_N_group_iff]
    exact ⟨G_LX i, hLX i, 1, (cssNormalizerZ C₁).one_mem, (mul_one _).symm⟩
  | right j =>
    rw [Fin.append_right, mem_cssStabilizerCode_N_group_iff]
    exact ⟨1, (cssNormalizerX C₂).one_mem, G_LZ j, hLZ j, (one_mul _).symm⟩

private lemma isPureX_cosetWordProd {n r : ℕ} {G_L : Fin r → Fin n → Pauli1}
    (hp : ∀ j, IsPureX (G_L j)) (b : Fin r → Bool) : IsPureX (cosetWordProd G_L b) := by
  rw [cosetWordProd_def]
  exact Finset.prod_induction _ IsPureX (fun _ _ ↦ isPureX_mul)
    (cssXVec_zero n ▸ cssXVec_isPureX (0 : Fin n → ZMod 2))
    fun j _ ↦ by
      cases b j
      · simpa using (cssXVec_zero n ▸ cssXVec_isPureX (0 : Fin n → ZMod 2))
      · simpa using hp j

private lemma isPureZ_cosetWordProd {n r : ℕ} {G_L : Fin r → Fin n → Pauli1}
    (hp : ∀ j, IsPureZ (G_L j)) (b : Fin r → Bool) : IsPureZ (cosetWordProd G_L b) := by
  rw [cosetWordProd_def]
  exact Finset.prod_induction _ IsPureZ (fun _ _ ↦ isPureZ_mul)
    (cssZVec_zero n ▸ cssZVec_isPureZ (0 : Fin n → ZMod 2))
    fun j _ ↦ by
      cases b j
      · simpa using (cssZVec_zero n ▸ cssZVec_isPureZ (0 : Fin n → ZMod 2))
      · simpa using hp j

private lemma cosetWordProd_append_indep_of_css {n k : ℕ}
    {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hdual : C₂.euclideanDual ≤ C₁)
    {G_LX G_LZ : Fin k → Fin n → Pauli1}
    (hpX : ∀ j, IsPureX (G_LX j)) (hpZ : ∀ j, IsPureZ (G_LZ j))
    (hiX : ∀ b₁ b₂ : Fin k → Bool,
      cosetWordProd G_LX b₁ * cosetWordProd G_LX b₂ ∈ cssStabilizerX C₁ → b₁ = b₂)
    (hiZ : ∀ b₁ b₂ : Fin k → Bool,
      cosetWordProd G_LZ b₁ * cosetWordProd G_LZ b₂ ∈ cssStabilizerZ C₂ → b₁ = b₂)
    (b₁ b₂ : Fin (k + k) → Bool)
    (hmem : cosetWordProd (Fin.append G_LX G_LZ) b₁ * cosetWordProd (Fin.append G_LX G_LZ) b₂ ∈
      (cssStabilizerCode C₁ C₂ hdual).S_group) : b₁ = b₂ := by
  have hsplit (b : Fin (k + k) → Bool) :
      cosetWordProd (Fin.append G_LX G_LZ) b =
        cosetWordProd G_LX (fun i ↦ b (Fin.castAdd k i)) *
          cosetWordProd G_LZ (fun j ↦ b (Fin.natAdd k j)) := by
    simp only [cosetWordProd_def, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  rw [hsplit b₁, hsplit b₂] at hmem
  obtain ⟨sX, hsX, sZ, hsZ, heq⟩ := mem_cssStabilizerCode_S_group_iff.mp hmem
  have hcomm : cosetWordProd G_LZ (fun j ↦ b₁ (Fin.natAdd k j)) *
      cosetWordProd G_LX (fun i ↦ b₂ (Fin.castAdd k i)) =
      cosetWordProd G_LX (fun i ↦ b₂ (Fin.castAdd k i)) *
        cosetWordProd G_LZ (fun j ↦ b₁ (Fin.natAdd k j)) := funext fun _ ↦ mul_comm _ _
  have hprod : (cosetWordProd G_LX (fun i ↦ b₁ (Fin.castAdd k i)) *
      cosetWordProd G_LX (fun i ↦ b₂ (Fin.castAdd k i))) *
      (cosetWordProd G_LZ (fun j ↦ b₁ (Fin.natAdd k j)) *
        cosetWordProd G_LZ (fun j ↦ b₂ (Fin.natAdd k j))) = sX * sZ := by
    calc (cosetWordProd G_LX (fun i ↦ b₁ (Fin.castAdd k i)) *
            cosetWordProd G_LX (fun i ↦ b₂ (Fin.castAdd k i))) *
          (cosetWordProd G_LZ (fun j ↦ b₁ (Fin.natAdd k j)) *
            cosetWordProd G_LZ (fun j ↦ b₂ (Fin.natAdd k j)))
        = cosetWordProd G_LX (fun i ↦ b₁ (Fin.castAdd k i)) *
            ((cosetWordProd G_LX (fun i ↦ b₂ (Fin.castAdd k i)) *
              cosetWordProd G_LZ (fun j ↦ b₁ (Fin.natAdd k j))) *
             cosetWordProd G_LZ (fun j ↦ b₂ (Fin.natAdd k j))) := by
          simp only [mul_assoc]
      _ = cosetWordProd G_LX (fun i ↦ b₁ (Fin.castAdd k i)) *
            ((cosetWordProd G_LZ (fun j ↦ b₁ (Fin.natAdd k j)) *
              cosetWordProd G_LX (fun i ↦ b₂ (Fin.castAdd k i))) *
             cosetWordProd G_LZ (fun j ↦ b₂ (Fin.natAdd k j))) := by
          rw [hcomm]
      _ = (cosetWordProd G_LX (fun i ↦ b₁ (Fin.castAdd k i)) *
            cosetWordProd G_LZ (fun j ↦ b₁ (Fin.natAdd k j))) *
          (cosetWordProd G_LX (fun i ↦ b₂ (Fin.castAdd k i)) *
            cosetWordProd G_LZ (fun j ↦ b₂ (Fin.natAdd k j))) := by
          simp only [mul_assoc]
      _ = sX * sZ := heq
  have hsXp : IsPureX sX :=
    (mem_cssStabilizerX_iff.mp hsX).elim fun _ h ↦ h.2 ▸ cssXVec_isPureX _
  have hsZp : IsPureZ sZ :=
    (mem_cssStabilizerZ_iff.mp hsZ).elim fun _ h ↦ h.2 ▸ cssZVec_isPureZ _
  obtain ⟨hXeq, hZeq⟩ := mul_pureX_pureZ_inj
    (isPureX_mul (isPureX_cosetWordProd hpX _) (isPureX_cosetWordProd hpX _)) hsXp
    (isPureZ_mul (isPureZ_cosetWordProd hpZ _) (isPureZ_cosetWordProd hpZ _)) hsZp hprod
  have hbX := hiX _ _ (hXeq ▸ hsX)
  have hbZ := hiZ _ _ (hZeq ▸ hsZ)
  ext idx; induction idx using Fin.addCases with
  | left i => exact congrFun hbX i
  | right j => exact congrFun hbZ j

private lemma prefixGen_counts' {rS rL n : ℕ}
    {G_S : Fin rS → Fin n → Pauli1} {G_L : Fin rL → Fin n → Pauli1}
    (hTOF : IsTOF (extendPauliGenerator G_S G_L)) :
    let T := prefixTrellis (n := n) (r := rL) (generatorTrellis (extendPauliGenerator G_S G_L))
    T.numVertices = (∑ t : Fin (n + 1), ∏ k : Fin (rS + rL),
      if activeAt (extendPauliGenerator G_S G_L k) ⟨t.1, by omega⟩ then 2 else 1) ∧
    T.numEdges = ∑ t : Fin n, ∏ k : Fin (rS + rL),
      ((atomicTrellis (extendPauliGenerator G_S G_L k)).E (Fin.castAdd rL t)).card := by
  refine ⟨?_, ?_⟩
  · change (∑ t : Fin (n + 1), Fintype.card (∀ k : Fin (rS + rL),
      (atomicTrellis (extendPauliGenerator G_S G_L k)).V ⟨t.1, by omega⟩)) = _
    simp_rw [Fintype.card_pi, card_atomicTrellis_V]
  · change (∑ t : Fin n, ((generatorTrellis (extendPauliGenerator G_S G_L)).E
      (Fin.castAdd rL t)).card) = _; simp_rw [card_generatorTrellis_E_of_isTOF hTOF]

private lemma rtof_stabilizer_finish {n k rS rL : ℕ} (C : StabilizerCode n k) (hrL : rL = 2 * k)
    {G_S : Fin rS → Fin n → Pauli1} {G_L : Fin rL → Fin n → Pauli1}
    (hRTOF : IsRestrictedTOF G_S G_L) (hS : Subgroup.closure (Set.range G_S) = C.S_group)
    (hL_mem : ∀ j, G_L j ∈ C.N_group)
    (hL_indep : ∀ b₁ b₂ : Fin rL → Bool,
      cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ C.S_group → b₁ = b₂) :
    let T := prefixTrellis (n := n) (r := rL) (generatorTrellis (extendPauliGenerator G_S G_L))
    T.IsReduced ∧ T.IsBiproper ∧
      T.PresentsJointCode (stabilizerJointCode C) ∧
      T.IsMinimalJoint (stabilizerJointCode C) := by
  subst hrL
  have hcard : Nat.card (↥C.N_group ⧸ C.S_group.subgroupOf C.N_group) = 2 ^ (2 * k) :=
    C.natCard_quotient_N_S
  have hm := prefixExtendGenerator_isMinimal_of_isRestrictedTOF.{0} C.S_group_le_N_group
    G_S G_L hRTOF hS hL_mem hL_indep hcard
  let e₁ := logicalGeneratorsEquiv G_L hL_mem hL_indep hcard
  let e₂ := stabilizerQuotientEquiv C
  have hP' : (prefixTrellis (n := n) (r := 2 * k)
      (generatorTrellis (extendPauliGenerator G_S G_L))).PresentsJointCode
      (stabilizerJointCode C) :=
    (presentsJointCode_subgroupJointCode_congr C.S_group_le_N_group e₁ e₂).mp hm.2.2.1
  exact ⟨hm.1, hm.2.1, hP', (isMinimalJoint_bundle.{0, 0, 0} hP' hm.1 hm.2.1).1⟩

private lemma isMinimalJoint_stabilizer_cast {n k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (C : StabilizerCode n k₁) {T : Trellis.{0, 0} n (fun _ ↦ Pauli1)}
    (h : T.IsReduced ∧ T.IsBiproper ∧
      T.PresentsJointCode (stabilizerJointCode C) ∧
      T.IsMinimalJoint (stabilizerJointCode C)) :
    T.IsReduced ∧ T.IsBiproper ∧
      T.PresentsJointCode (stabilizerJointCode (cast (congrArg (StabilizerCode n) hk) C)) ∧
      T.IsMinimalJoint (stabilizerJointCode (cast (congrArg (StabilizerCode n) hk) C)) := by
  subst hk; exact h

/-! ## 3. Steane `[[7, 1, 3]]` Joint Trellis (`samplepaper.tex:1140`) -/

private def steaneGSX' : Fin 3 → Fin 7 → Pauli1 :=
  ![![.X, .X, .X, .X, .I, .I, .I], ![.I, .X, .X, .I, .I, .X, .X], ![.I, .I, .X, .X, .X, .X, .I]]
private def steaneGLX' : Fin 1 → Fin 7 → Pauli1 := ![![.I, .I, .I, .I, .X, .X, .X]]
private def steaneGSZ' : Fin 3 → Fin 7 → Pauli1 :=
  ![![.Z, .Z, .Z, .Z, .I, .I, .I], ![.I, .Z, .Z, .I, .I, .Z, .Z], ![.I, .I, .Z, .Z, .Z, .Z, .I]]
private def steaneGLZ' : Fin 1 → Fin 7 → Pauli1 := ![![.I, .I, .I, .I, .Z, .Z, .Z]]

/-- Joint stabilizer generator matrix `G(S)` of Steane's `[[7, 1, 3]]` code. -/
def steaneJointGS : Fin 6 → Fin 7 → Pauli1 := Fin.append steaneGSX' steaneGSZ'
/-- Joint logical generator matrix `G(L)` of Steane's `[[7, 1, 3]]` code. -/
def steaneJointGL : Fin 2 → Fin 7 → Pauli1 := Fin.append steaneGLX' steaneGLZ'

theorem steaneJoint_isRestrictedTOF : IsRestrictedTOF steaneJointGS steaneJointGL := by decide

/-- Minimal multi-goal trellis `T` presenting `stabilizerJointCode steaneCSSCode`
(`[[7, 1, 3]]`). -/
noncomputable def steaneJointTrellis : Trellis.{0, 0} 7 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator steaneJointGS steaneJointGL))

private lemma steane_isParityCheck' : steaneCode.IsParityCheckMatrix steaneH :=
  steaneCode_def ▸ Matrix.isParityCheckMatrix_checkedBy steaneH
private lemma steane_closure_GSX' :
    Subgroup.closure (Set.range steaneGSX') = cssStabilizerX steaneCode := by
  rw [cssStabilizerX_eq_closure_rows steane_isParityCheck', steaneH_def]
  exact subgroup_closure_eq_of_mem _ _
    (fun i ↦ Subgroup.subset_closure ⟨i, by fin_cases i <;> decide⟩)
    (fun i ↦ Subgroup.subset_closure ⟨i, by fin_cases i <;> decide⟩)
private lemma steane_closure_GSZ' :
    Subgroup.closure (Set.range steaneGSZ') = cssStabilizerZ steaneCode := by
  rw [cssStabilizerZ_eq_closure_rows steane_isParityCheck', steaneH_def]
  exact subgroup_closure_eq_of_mem _ _
    (fun i ↦ Subgroup.subset_closure ⟨i, by fin_cases i <;> decide⟩)
    (fun i ↦ Subgroup.subset_closure ⟨i, by fin_cases i <;> decide⟩)
private lemma steane_GLX_mem' : ∀ j, steaneGLX' j ∈ cssNormalizerX steaneCode := fun j ↦ by
  fin_cases j; refine (cssSyndromeZ_eq_zero_iff_mem_cssNormalizerX steane_isParityCheck' ?_).mp ?_
  · exact (by decide : steaneGLX' 0 = cssXVec ![0, 0, 0, 0, 1, 1, 1]) ▸ cssXVec_isPureX _
  · rw [cssSyndromeZ_eq_mulVec, steaneH_def]; ext i; fin_cases i <;> decide
private lemma steane_GLZ_mem' : ∀ j, steaneGLZ' j ∈ cssNormalizerZ steaneCode := fun j ↦ by
  fin_cases j; refine (cssSyndromeX_eq_zero_iff_mem_cssNormalizerZ steane_isParityCheck' ?_).mp ?_
  · exact (by decide : steaneGLZ' 0 = cssZVec ![0, 0, 0, 0, 1, 1, 1]) ▸ cssZVec_isPureZ _
  · rw [cssSyndromeX_eq_mulVec, steaneH_def]; ext i; fin_cases i <;> decide

theorem steaneJointTrellis_layerCards (t : Fin 8) :
    Fintype.card (steaneJointTrellis.V t) = ![1, 4, 16, 64, 16, 64, 16, 4] t := by
  change Fintype.card (∀ i : Fin 8,
    (atomicTrellis (extendPauliGenerator steaneJointGS steaneJointGL i)).V ⟨t.1, by omega⟩) = _
  rw [Fintype.card_pi]; simp_rw [card_atomicTrellis_V]; fin_cases t <;> decide

theorem steaneJointTrellis_edgeCards (t : Fin 7) :
    (steaneJointTrellis.E t).card = ![4, 16, 64, 64, 64, 64, 16] t := by
  change ((generatorTrellis (extendPauliGenerator steaneJointGS steaneJointGL)).E
    (Fin.castAdd 2 t)).card = _
  rw [card_generatorTrellis_E_of_isTOF (extendPauliGenerator_isTOF_of_isRestrictedTOF
    steaneJoint_isRestrictedTOF)]; fin_cases t <;> decide

/-- Minimality and exact complexity (`|V| = 185`, `|E| = 292`, `2|E| - |V| = 399`) of
`steaneJointTrellis`, refuting Table 1's `|E| = 293` and `2|E| - |V| =
  401` (`samplepaper.tex:1140`). -/
theorem steaneJointTrellis_isMinimal :
    steaneJointTrellis.IsReduced ∧ steaneJointTrellis.IsBiproper ∧
      steaneJointTrellis.PresentsJointCode (stabilizerJointCode steaneCSSCode) ∧
      steaneJointTrellis.IsMinimalJoint (stabilizerJointCode steaneCSSCode) ∧
      steaneJointTrellis.numVertices = 185 ∧ steaneJointTrellis.numEdges = 292 ∧
      2 * steaneJointTrellis.numEdges - steaneJointTrellis.numVertices = 399 ∧
      steaneJointTrellis.numEdges ≠ 293 ∧
      2 * steaneJointTrellis.numEdges - steaneJointTrellis.numVertices ≠ 401 := by
  have hm0 := rtof_stabilizer_finish
    (cssStabilizerCode steaneCode steaneCode steaneCode_dual_le)
    (by rw [cssDim_steaneCode]) steaneJoint_isRestrictedTOF
    (closure_append_eq_css_S_group steaneCode_dual_le steane_closure_GSX' steane_closure_GSZ')
    (append_mem_css_N_group steaneCode_dual_le steane_GLX_mem' steane_GLZ_mem')
    (cosetWordProd_append_indep_of_css steaneCode_dual_le
      (fun j ↦ by
        fin_cases j
        exact (by decide : steaneGLX' 0 = cssXVec ![0, 0, 0, 0, 1, 1, 1]) ▸ cssXVec_isPureX _)
      (fun j ↦ by
        fin_cases j
        exact (by decide : steaneGLZ' 0 = cssZVec ![0, 0, 0, 0, 1, 1, 1]) ▸ cssZVec_isPureZ _)
      (fun _ _ h ↦ cosetWordProd_single_indep_of_dual (fun _ ↦ .Z)
        (fun i ↦ by fin_cases i <;> decide) (by decide) (steane_closure_GSX' ▸ h))
      (fun _ _ h ↦ cosetWordProd_single_indep_of_dual (fun _ ↦ .X)
        (fun i ↦ by fin_cases i <;> decide) (by decide) (steane_closure_GSZ' ▸ h)))
  have hm := isMinimalJoint_stabilizer_cast cssDim_steaneCode _ hm0
  have hnV : steaneJointTrellis.numVertices = 185 := by
    rw [trellis_numVertices_eq]; simp_rw [steaneJointTrellis_layerCards]; decide
  have hnE : steaneJointTrellis.numEdges = 292 := by
    rw [trellis_numEdges_eq]; simp_rw [steaneJointTrellis_edgeCards]; decide
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hnV, hnE, by omega, by omega, by omega⟩

/-- No coordinate permutation of Steane's `[[7, 1, 3]]` code admits a minimal multi-goal trellis
with `293` edges (since every minimal multi-goal trellis has `Even T.numEdges`). -/
theorem steane_perm_numEdges_ne_293 (σ : Equiv.Perm (Fin 7))
    {T : Trellis.{u, 0} 7 (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (stabilizerJointCode
      (cssStabilizerCode (permLinearCode σ steaneCode) (permLinearCode σ steaneCode)
        (permLinearCode_dual_le σ steaneCode_dual_le)))) :
    Even T.numEdges ∧ T.numEdges ≠ 293 := by
  let C_perm := cssStabilizerCode (permLinearCode σ steaneCode) (permLinearCode σ steaneCode)
    (permLinearCode_dual_le σ steaneCode_dual_le)
  have hev := even_numEdges_of_no_zero_col C_perm.S_group_le_N_group
    (stabilizerQuotientEquiv C_perm)
    (fun t ↦ by
      have hS := cssStabilizerX_le_cssNormalizerX steaneCode_dual_le
      have hex (s : Fin 7) : ∃ w ∈ cssNormalizerX steaneCode, w s ≠ 1 := by
        fin_cases s
        · exact ⟨steaneGSX' 0, hS (steane_closure_GSX' ▸ Subgroup.subset_closure ⟨0, rfl⟩),
          by decide⟩
        · exact ⟨steaneGSX' 0, hS (steane_closure_GSX' ▸ Subgroup.subset_closure ⟨0, rfl⟩),
          by decide⟩
        · exact ⟨steaneGSX' 0, hS (steane_closure_GSX' ▸ Subgroup.subset_closure ⟨0, rfl⟩),
          by decide⟩
        · exact ⟨steaneGSX' 0, hS (steane_closure_GSX' ▸ Subgroup.subset_closure ⟨0, rfl⟩),
          by decide⟩
        · exact ⟨steaneGLX' 0, steane_GLX_mem' 0, by decide⟩
        · exact ⟨steaneGLX' 0, steane_GLX_mem' 0, by decide⟩
        · exact ⟨steaneGLX' 0, steane_GLX_mem' 0, by decide⟩
      obtain ⟨w₀, hw₀NX, hne⟩ := hex (σ.symm t)
      obtain ⟨α, hα, hw₀⟩ := mem_cssNormalizerX_iff.mp hw₀NX
      refine ⟨cssXVec (α ∘ σ.symm), ?_, ?_⟩
      · rw [mem_cssStabilizerCode_N_group_iff]
        refine ⟨cssXVec (α ∘ σ.symm), mem_cssNormalizerX_iff.mpr ⟨α ∘ σ.symm, ?_, rfl⟩,
          1, (cssNormalizerZ (permLinearCode σ steaneCode)).one_mem, (mul_one _).symm⟩
        rw [mem_permLinearCode_iff]; convert hα using 1; ext i; simp
      · simpa [hw₀, cssXVec_apply] using hne)
    hMin
  exact ⟨hev, fun h293 ↦ by rw [h293] at hev; revert hev; decide⟩

/-! ## 4. Shor `[[9, 1, 3]]` CSS Trellises (`samplepaper.tex:1141`) -/

/-- Dual-containment `shorC2.euclideanDual ≤ shorC1`. -/
theorem shor_dual_le : shorC2.euclideanDual ≤ shorC1 :=
  checkedBy_dual_le' shorH1 shorH2 (Matrix.generatedBy_le_checkedBy_iff.mpr (by decide))
/-- Dimension `k₁ = 7` of `shorC1`. -/
theorem finrank_shorC1 : Module.finrank (ZMod 2) shorC1 = 7 :=
  finrank_checkedBy_pivots shorH1 (by decide)
/-- Dimension `k₂ = 3` of `shorC2`. -/
theorem finrank_shorC2 : Module.finrank (ZMod 2) shorC2 = 3 :=
  finrank_checkedBy_pivots shorH2 (by decide)
/-- Logical dimension `cssDim shorC1 shorC2 = 1` of Shor's `[[9, 1, 3]]` CSS code. -/
theorem shor_cssDim : cssDim shorC1 shorC2 = 1 := by
  have := cssDim_eq_of_finrank' (C₁ := shorC1) (C₂ := shorC2) shor_dual_le
  have := finrank_shorC1; have := finrank_shorC2; omega
/-- Shor `[[9, 1, 3]]` CSS stabilizer code. -/
noncomputable def shorCSSCode : StabilizerCode 9 1 :=
  cast (congrArg (StabilizerCode 9) shor_cssDim) (cssStabilizerCode shorC1 shorC2 shor_dual_le)

/-- Pure-$X$ stabilizer generator matrix `G(S_X)` of Shor's `[[9, 1, 3]]` code. -/
def shorGSX : Fin 2 → Fin 9 → Pauli1 :=
  ![![.X, .X, .X, .X, .X, .X, .I, .I, .I], ![.I, .I, .I, .X, .X, .X, .X, .X, .X]]
/-- Pure-$X$ logical generator matrix `G(L_X)` of Shor's `[[9, 1, 3]]` code. -/
def shorGLX : Fin 1 → Fin 9 → Pauli1 := ![![.I, .I, .I, .I, .I, .I, .X, .X, .X]]
/-- Pure-$Z$ stabilizer generator matrix `G(S_Z)` of Shor's `[[9, 1, 3]]` code. -/
def shorGSZ : Fin 6 → Fin 9 → Pauli1 :=
  ![![.Z, .Z, .I, .I, .I, .I, .I, .I, .I], ![.I, .Z, .Z, .I, .I, .I, .I, .I, .I],
    ![.I, .I, .I, .Z, .Z, .I, .I, .I, .I], ![.I, .I, .I, .I, .Z, .Z, .I, .I, .I],
    ![.I, .I, .I, .I, .I, .I, .Z, .Z, .I], ![.I, .I, .I, .I, .I, .I, .I, .Z, .Z]]
/-- Pure-$Z$ logical generator matrix `G(L_Z)` of Shor's `[[9, 1, 3]]` code. -/
def shorGLZ : Fin 1 → Fin 9 → Pauli1 := ![![.I, .I, .Z, .I, .I, .Z, .I, .I, .Z]]
/-- Joint stabilizer generator matrix `G(S)` of Shor's `[[9, 1, 3]]` code. -/
def shorJointGS : Fin 8 → Fin 9 → Pauli1 := Fin.append shorGSX shorGSZ
/-- Joint logical generator matrix `G(L)` of Shor's `[[9, 1, 3]]` code. -/
def shorJointGL : Fin 2 → Fin 9 → Pauli1 := Fin.append shorGLX shorGLZ

theorem shorX_isRestrictedTOF : IsRestrictedTOF shorGSX shorGLX := by decide
theorem shorZ_isRestrictedTOF : IsRestrictedTOF shorGSZ shorGLZ := by decide
theorem shorJoint_isRestrictedTOF : IsRestrictedTOF shorJointGS shorJointGL := by decide

/-- Minimal $X$-coset multi-goal trellis of Shor's `[[9, 1, 3]]` code (`(N_X, S_X)`). -/
noncomputable def shorTrellisX : Trellis.{0, 0} 9 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator shorGSX shorGLX))
/-- Minimal $Z$-coset multi-goal trellis of Shor's `[[9, 1, 3]]` code (`(N_Z, S_Z)`). -/
noncomputable def shorTrellisZ : Trellis.{0, 0} 9 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator shorGSZ shorGLZ))
/-- Minimal joint multi-goal trellis `T` of Shor's `[[9, 1, 3]]` code (`(N, S)`). -/
noncomputable def shorJointTrellis : Trellis.{0, 0} 9 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator shorJointGS shorJointGL))

private lemma shor_closure_GSX :
    Subgroup.closure (Set.range shorGSX) = cssStabilizerX shorC1 := by
  rw [shorC1_def, cssStabilizerX_eq_closure_rows (Matrix.isParityCheckMatrix_checkedBy shorH1)]
  exact subgroup_closure_eq_of_mem _ _
    (fun i ↦ Subgroup.subset_closure ⟨i, by fin_cases i <;> decide⟩)
    (fun i ↦ Subgroup.subset_closure ⟨i, by fin_cases i <;> decide⟩)
private lemma shor_closure_GSZ :
    Subgroup.closure (Set.range shorGSZ) = cssStabilizerZ shorC2 := by
  rw [shorC2_def, cssStabilizerZ_eq_closure_rows (Matrix.isParityCheckMatrix_checkedBy shorH2)]
  exact subgroup_closure_eq_of_mem _ _
    (fun i ↦ Subgroup.subset_closure ⟨i, by fin_cases i <;> decide⟩)
    (fun i ↦ Subgroup.subset_closure ⟨i, by fin_cases i <;> decide⟩)
private lemma shor_GLX_mem : ∀ j, shorGLX j ∈ cssNormalizerX shorC2 := fun j ↦ by
  fin_cases j; rw [shorC2_def]
  refine (cssSyndromeZ_eq_zero_iff_mem_cssNormalizerX
    (Matrix.isParityCheckMatrix_checkedBy shorH2) ?_).mp ?_
  · exact (by decide : shorGLX 0 = cssXVec ![0, 0, 0, 0, 0, 0, 1, 1, 1]) ▸ cssXVec_isPureX _
  · rw [cssSyndromeZ_eq_mulVec]; ext i; fin_cases i <;> decide
private lemma shor_GLZ_mem : ∀ j, shorGLZ j ∈ cssNormalizerZ shorC1 := fun j ↦ by
  fin_cases j; rw [shorC1_def]
  refine (cssSyndromeX_eq_zero_iff_mem_cssNormalizerZ
    (Matrix.isParityCheckMatrix_checkedBy shorH1) ?_).mp ?_
  · exact (by decide : shorGLZ 0 = cssZVec ![0, 0, 1, 0, 0, 1, 0, 0, 1]) ▸ cssZVec_isPureZ _
  · rw [cssSyndromeX_eq_mulVec]; ext i; fin_cases i <;> decide
private lemma shor_GLX_indep (b₁ b₂ : Fin 1 → Bool)
    (h : cosetWordProd shorGLX b₁ * cosetWordProd shorGLX b₂ ∈ cssStabilizerX shorC1) : b₁ = b₂ :=
  cosetWordProd_single_indep_of_dual ![.Z, .I, .I, .Z, .I, .I, .Z, .I, .I]
    (fun i ↦ by fin_cases i <;> decide) (by decide) (shor_closure_GSX ▸ h)
private lemma shor_GLZ_indep (b₁ b₂ : Fin 1 → Bool)
    (h : cosetWordProd shorGLZ b₁ * cosetWordProd shorGLZ b₂ ∈ cssStabilizerZ shorC2) : b₁ = b₂ :=
  cosetWordProd_single_indep_of_dual ![.X, .X, .X, .I, .I, .I, .I, .I, .I]
    (fun i ↦ by fin_cases i <;> decide) (by decide) (shor_closure_GSZ ▸ h)

/-- Minimality and exact complexity (`|V| = 27`, `|E| = 30`, `2|E| - |V| = 33 ≠ 32`) of
`shorTrellisX` (`(N_X, S_X)`, Table 1 $T_Z$ row, `samplepaper.tex:1141`). -/
theorem shorTrellisX_isMinimal :
    shorTrellisX.IsReduced ∧ shorTrellisX.IsBiproper ∧
      shorTrellisX.PresentsJointCode (cssJointCodeX shorC1 shorC2 shor_dual_le) ∧
      shorTrellisX.IsMinimalJoint (cssJointCodeX shorC1 shorC2 shor_dual_le) ∧
      shorTrellisX.numVertices = 27 ∧ shorTrellisX.numEdges = 30 ∧
      2 * shorTrellisX.numEdges - shorTrellisX.numVertices = 33 ∧
      2 * shorTrellisX.numEdges - shorTrellisX.numVertices ≠ 32 := by
  have hm := prefixExtendGenerator_cssX_isMinimal.{0} shorC1 shorC2 shor_dual_le
    shorGSX shorGLX shorX_isRestrictedTOF shor_closure_GSX shor_GLX_mem shor_GLX_indep
    shor_cssDim.symm
  have ⟨hV', hE'⟩ := prefixGen_counts' (extendPauliGenerator_isTOF_of_isRestrictedTOF
    shorX_isRestrictedTOF)
  have ⟨hV, hE⟩ : shorTrellisX.numVertices = 27 ∧ shorTrellisX.numEdges = 30 := by
    dsimp only [shorTrellisX]; exact ⟨by rw [hV']; decide, by rw [hE']; decide⟩
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hV, hE, by omega, by omega⟩

/-- Minimality and exact complexity (`|V| = 27`, `|E| = 42`, `2|E| - |V| = 57`) of
`shorTrellisZ` (`(N_Z, S_Z)`, Table 1 $T_X$ row, `samplepaper.tex:1141`). -/
theorem shorTrellisZ_isMinimal :
    shorTrellisZ.IsReduced ∧ shorTrellisZ.IsBiproper ∧
      shorTrellisZ.PresentsJointCode (cssJointCodeZ shorC1 shorC2 shor_dual_le) ∧
      shorTrellisZ.IsMinimalJoint (cssJointCodeZ shorC1 shorC2 shor_dual_le) ∧
      shorTrellisZ.numVertices = 27 ∧ shorTrellisZ.numEdges = 42 ∧
      2 * shorTrellisZ.numEdges - shorTrellisZ.numVertices = 57 := by
  have hm := prefixExtendGenerator_cssZ_isMinimal.{0} shorC1 shorC2 shor_dual_le
    shorGSZ shorGLZ shorZ_isRestrictedTOF shor_closure_GSZ shor_GLZ_mem shor_GLZ_indep
    shor_cssDim.symm
  have ⟨hV', hE'⟩ := prefixGen_counts' (extendPauliGenerator_isTOF_of_isRestrictedTOF
    shorZ_isRestrictedTOF)
  have ⟨hV, hE⟩ : shorTrellisZ.numVertices = 27 ∧ shorTrellisZ.numEdges = 42 := by
    dsimp only [shorTrellisZ]; exact ⟨by rw [hV']; decide, by rw [hE']; decide⟩
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hV, hE, by omega⟩

/-- Minimality and exact complexity (`|V| = 85`, `|E| = 148`, `2|E| - |V| = 211`) of
`shorJointTrellis`, refuting Table 1's `(81, 131, 183)` (`samplepaper.tex:1141`). -/
theorem shorJointTrellis_isMinimal :
    shorJointTrellis.IsReduced ∧ shorJointTrellis.IsBiproper ∧
      shorJointTrellis.PresentsJointCode (stabilizerJointCode shorCSSCode) ∧
      shorJointTrellis.IsMinimalJoint (stabilizerJointCode shorCSSCode) ∧
      shorJointTrellis.numVertices = 85 ∧ shorJointTrellis.numEdges = 148 ∧
      2 * shorJointTrellis.numEdges - shorJointTrellis.numVertices = 211 ∧
      shorJointTrellis.numVertices ≠ 81 ∧ shorJointTrellis.numEdges ≠ 131 ∧
      2 * shorJointTrellis.numEdges - shorJointTrellis.numVertices ≠ 183 := by
  have hm0 := rtof_stabilizer_finish (cssStabilizerCode shorC1 shorC2 shor_dual_le)
    (by rw [shor_cssDim]) shorJoint_isRestrictedTOF
    (closure_append_eq_css_S_group shor_dual_le shor_closure_GSX shor_closure_GSZ)
    (append_mem_css_N_group shor_dual_le shor_GLX_mem shor_GLZ_mem)
    (cosetWordProd_append_indep_of_css shor_dual_le
      (fun j ↦ by
        fin_cases j
        exact (by decide : shorGLX 0 = cssXVec ![0, 0, 0, 0, 0, 0, 1, 1, 1]) ▸ cssXVec_isPureX _)
      (fun j ↦ by
        fin_cases j
        exact (by decide : shorGLZ 0 = cssZVec ![0, 0, 1, 0, 0, 1, 0, 0, 1]) ▸ cssZVec_isPureZ _)
      shor_GLX_indep shor_GLZ_indep)
  have hm := isMinimalJoint_stabilizer_cast shor_cssDim _ hm0
  have ⟨hV', hE'⟩ := prefixGen_counts' (extendPauliGenerator_isTOF_of_isRestrictedTOF
    shorJoint_isRestrictedTOF)
  have ⟨hV, hE⟩ : shorJointTrellis.numVertices = 85 ∧ shorJointTrellis.numEdges = 148 := by
    dsimp only [shorJointTrellis]; exact ⟨by rw [hV']; decide, by rw [hE']; decide⟩
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hV, hE, by omega, by omega, by omega, by omega⟩

/-- No coordinate permutation of Shor's `[[9, 1, 3]]` code admits a minimal multi-goal trellis
with `131` edges (since every minimal multi-goal trellis has `Even T.numEdges`). -/
theorem shor_perm_numEdges_ne_131 (σ : Equiv.Perm (Fin 9))
    {T : Trellis.{u, 0} 9 (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (stabilizerJointCode
      (cssStabilizerCode (permLinearCode σ shorC1) (permLinearCode σ shorC2)
        (permLinearCode_dual_le σ shor_dual_le)))) :
    Even T.numEdges ∧ T.numEdges ≠ 131 := by
  let C_perm := cssStabilizerCode (permLinearCode σ shorC1) (permLinearCode σ shorC2)
    (permLinearCode_dual_le σ shor_dual_le)
  have hev := even_numEdges_of_no_zero_col C_perm.S_group_le_N_group
    (stabilizerQuotientEquiv C_perm)
    (fun t ↦ by
      have hS := cssStabilizerX_le_cssNormalizerX shor_dual_le
      have hmemNX : shorGSX 0 * shorGLX 0 ∈ cssNormalizerX shorC2 :=
        (cssNormalizerX shorC2).mul_mem
          (hS (shor_closure_GSX ▸ Subgroup.subset_closure ⟨0, rfl⟩))
          (shor_GLX_mem 0)
      obtain ⟨α, hα, hw₀⟩ := mem_cssNormalizerX_iff.mp hmemNX
      refine ⟨cssXVec (α ∘ σ.symm), ?_, ?_⟩
      · rw [mem_cssStabilizerCode_N_group_iff]
        refine ⟨cssXVec (α ∘ σ.symm), mem_cssNormalizerX_iff.mpr ⟨α ∘ σ.symm, ?_, rfl⟩,
          1, (cssNormalizerZ (permLinearCode σ shorC1)).one_mem, (mul_one _).symm⟩
        rw [mem_permLinearCode_iff]; convert hα using 1; ext i; simp
      · have hne : (shorGSX 0 * shorGLX 0) (σ.symm t) ≠ 1 := by
          generalize σ.symm t = s; fin_cases s <;> decide
        rw [hw₀] at hne
        simpa [cssXVec_apply] using hne)
    hMin
  exact ⟨hev, fun h131 ↦ by rw [h131] at hev; revert hev; decide⟩

/-! ## 5. QRM `[[15, 1, 3]]` CSS Code & Trellises (`samplepaper.tex:1142`) -/

/-- Parity-check matrix `H₁` (`4 × 15`, `[15, 11, 3]` Hamming code) of QRM `[[15, 1, 3]]`. -/
def qrmH1 : Matrix (Fin 4) (Fin 15) (ZMod 2) :=
  ![![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- Parity-check matrix `H₂` (`10 × 15`, `[15, 5, 7]` punctured RM(1, 4)) of QRM `[[15, 1, 3]]`. -/
def qrmH2 : Matrix (Fin 10) (Fin 15) (ZMod 2) :=
  ![![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]]

/-- Classical `[15, 11, 3]` code `qrmC1 := Matrix.checkedBy qrmH1`. -/
def qrmC1 : LinearCode (ZMod 2) (Fin 15) := Matrix.checkedBy qrmH1
/-- Classical `[15, 5, 7]` code `qrmC2 := Matrix.checkedBy qrmH2`. -/
def qrmC2 : LinearCode (ZMod 2) (Fin 15) := Matrix.checkedBy qrmH2

/-- Dual-containment `qrmC2.euclideanDual ≤ qrmC1`. -/
theorem qrm_dual_le : qrmC2.euclideanDual ≤ qrmC1 :=
  checkedBy_dual_le' qrmH1 qrmH2 (Matrix.generatedBy_le_checkedBy_iff.mpr (by
    ext i j; fin_cases i <;> fin_cases j <;> decide))

/-- Dimension `k₁ = 11` of `qrmC1`. -/
theorem finrank_qrmC1 : Module.finrank (ZMod 2) qrmC1 = 11 :=
  finrank_checkedBy_pivots qrmH1 fun g hc i ↦ by
    have h0 : g 0 = 0 := by simpa [Fin.sum_univ_four, Matrix.row, qrmH1] using congrFun hc 0
    have h1 : g 1 = 0 := by simpa [Fin.sum_univ_four, Matrix.row, qrmH1] using congrFun hc 1
    have h2 : g 2 = 0 := by simpa [Fin.sum_univ_four, Matrix.row, qrmH1] using congrFun hc 3
    have h3 : g 3 = 0 := by simpa [Fin.sum_univ_four, Matrix.row, qrmH1] using congrFun hc 7
    fin_cases i <;> assumption

private lemma sum_fin_ten (f : Fin 10 → ZMod 2) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ]; ring

/-- Dimension `k₂ = 5` of `qrmC2`. -/
theorem finrank_qrmC2 : Module.finrank (ZMod 2) qrmC2 = 5 :=
  finrank_checkedBy_pivots qrmH2 fun g hc i ↦ by
    have hcol (c : Fin 15) (v : Fin 10 → ZMod 2) (hv : (fun k ↦ qrmH2 k c) = v) :
        g 0 * v 0 + g 1 * v 1 + g 2 * v 2 + g 3 * v 3 + g 4 * v 4 +
          g 5 * v 5 + g 6 * v 6 + g 7 * v 7 + g 8 * v 8 + g 9 * v 9 = 0 := by
      subst hv
      have h := congrFun hc c; change ∑ k : Fin 10, g k * qrmH2 k c = 0 at h
      rwa [sum_fin_ten] at h
    have h0 : g 0 = 0 := by
      have := hcol 0 ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide)
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linear_combination this
    have h1 : g 1 = 0 := by
      have := hcol 1 ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0] (by decide)
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linear_combination this
    have h2 : g 2 = 0 := by
      have := hcol 3 ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0] (by decide)
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linear_combination this
    have h3 : g 3 = 0 := by
      have := hcol 7 ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0] (by decide)
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linear_combination this
    have h4 : g 4 = 0 := by
      have := hcol 2 ![1, 1, 0, 0, 1, 0, 0, 0, 0, 0] (by decide)
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linear_combination this - h0 - h1
    have h5 : g 5 = 0 := by
      have := hcol 4 ![1, 0, 1, 0, 0, 1, 0, 0, 0, 0] (by decide)
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linear_combination this - h0 - h2
    have h6 : g 6 = 0 := by
      have := hcol 8 ![1, 0, 0, 1, 0, 0, 1, 0, 0, 0] (by decide)
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linear_combination this - h0 - h3
    have h7 : g 7 = 0 := by
      have := hcol 5 ![0, 1, 1, 0, 0, 0, 0, 1, 0, 0] (by decide)
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linear_combination this - h1 - h2
    have h8 : g 8 = 0 := by
      have := hcol 9 ![0, 1, 0, 1, 0, 0, 0, 0, 1, 0] (by decide)
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linear_combination this - h1 - h3
    have h9 : g 9 = 0 := by
      have := hcol 11 ![0, 0, 1, 1, 0, 0, 0, 0, 0, 1] (by decide)
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linear_combination this - h2 - h3
    fin_cases i <;> assumption

/-- Logical dimension `cssDim qrmC1 qrmC2 = 1` of QRM `[[15, 1, 3]]`. -/
theorem qrm_cssDim : cssDim qrmC1 qrmC2 = 1 := by
  have := cssDim_eq_of_finrank' (C₁ := qrmC1) (C₂ := qrmC2) qrm_dual_le
  have := finrank_qrmC1; have := finrank_qrmC2; omega

/-- QRM `[[15, 1, 3]]` CSS stabilizer code. -/
noncomputable def qrmCSSCode : StabilizerCode 15 1 :=
  cast (congrArg (StabilizerCode 15) qrm_cssDim) (cssStabilizerCode qrmC1 qrmC2 qrm_dual_le)

/-- Pure-$X$ restricted-TOF stabilizer generator matrix `G(S_X)` of QRM `[[15, 1, 3]]`. -/
def qrmGSX : Fin 4 → Fin 15 → Pauli1 :=
  ![![.X, .I, .X, .I, .X, .I, .X, .X, .I, .X, .I, .X, .I, .X, .I],
    ![.I, .X, .X, .I, .I, .X, .X, .X, .X, .I, .I, .X, .X, .I, .I],
    ![.I, .I, .I, .X, .X, .X, .X, .X, .X, .X, .X, .I, .I, .I, .I],
    ![.I, .I, .I, .I, .I, .I, .I, .X, .X, .X, .X, .X, .X, .X, .X]]

/-- Pure-$X$ restricted-TOF logical generator matrix `G(L_X)` of QRM `[[15, 1, 3]]`. -/
def qrmGLX : Fin 1 → Fin 15 → Pauli1 :=
  ![![.I, .I, .X, .I, .X, .X, .I, .I, .X, .X, .I, .X, .I, .I, .X]]

/-- Pure-$Z$ restricted-TOF stabilizer generator matrix `G(S_Z)` of QRM `[[15, 1, 3]]`. -/
def qrmGSZ : Fin 10 → Fin 15 → Pauli1 :=
  ![![.Z, .I, .Z, .Z, .I, .Z, .I, .I, .I, .I, .I, .I, .I, .I, .I],
    ![.I, .Z, .Z, .Z, .Z, .I, .I, .I, .I, .I, .I, .I, .I, .I, .I],
    ![.I, .I, .Z, .Z, .Z, .Z, .I, .Z, .I, .I, .I, .Z, .I, .I, .I],
    ![.I, .I, .I, .Z, .Z, .Z, .Z, .I, .I, .I, .I, .I, .I, .I, .I],
    ![.I, .I, .I, .I, .Z, .I, .Z, .Z, .I, .Z, .I, .I, .I, .I, .I],
    ![.I, .I, .I, .I, .I, .Z, .Z, .Z, .Z, .I, .I, .I, .I, .I, .I],
    ![.I, .I, .I, .I, .I, .I, .I, .Z, .Z, .Z, .Z, .I, .I, .I, .I],
    ![.I, .I, .I, .I, .I, .I, .I, .I, .Z, .I, .Z, .Z, .I, .Z, .I],
    ![.I, .I, .I, .I, .I, .I, .I, .I, .I, .Z, .Z, .Z, .Z, .I, .I],
    ![.I, .I, .I, .I, .I, .I, .I, .I, .I, .I, .I, .Z, .Z, .Z, .Z]]

/-- Pure-$Z$ restricted-TOF logical generator matrix `G(L_Z)` of QRM `[[15, 1, 3]]`. -/
def qrmGLZ : Fin 1 → Fin 15 → Pauli1 :=
  ![![.I, .I, .I, .I, .I, .I, .Z, .I, .I, .I, .Z, .I, .Z, .Z, .Z]]

/-- Joint restricted-TOF stabilizer generator matrix `G(S)` of QRM `[[15, 1, 3]]`. -/
def qrmJointGS : Fin 14 → Fin 15 → Pauli1 := Fin.append qrmGSX qrmGSZ
/-- Joint restricted-TOF logical generator matrix `G(L)` of QRM `[[15, 1, 3]]`. -/
def qrmJointGL : Fin 2 → Fin 15 → Pauli1 := Fin.append qrmGLX qrmGLZ

theorem qrmX_isRestrictedTOF : IsRestrictedTOF qrmGSX qrmGLX := by decide
theorem qrmZ_isRestrictedTOF : IsRestrictedTOF qrmGSZ qrmGLZ := by decide
theorem qrmJoint_isRestrictedTOF : IsRestrictedTOF qrmJointGS qrmJointGL := by decide

/-- Minimal $X$-coset multi-goal trellis `T_X` of QRM `[[15, 1, 3]]`. -/
noncomputable def qrmTrellisX : Trellis.{0, 0} 15 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator qrmGSX qrmGLX))
/-- Minimal $Z$-coset multi-goal trellis `T_Z` of QRM `[[15, 1, 3]]`. -/
noncomputable def qrmTrellisZ : Trellis.{0, 0} 15 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator qrmGSZ qrmGLZ))
/-- Minimal joint multi-goal trellis `T` of QRM `[[15, 1, 3]]`. -/
noncomputable def qrmJointTrellis : Trellis.{0, 0} 15 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator qrmJointGS qrmJointGL))

private lemma qrm_closure_GSX :
    Subgroup.closure (Set.range qrmGSX) = cssStabilizerX qrmC1 := by
  rw [qrmC1, cssStabilizerX_eq_closure_rows (Matrix.isParityCheckMatrix_checkedBy qrmH1)]
  let g (k : Fin 4) : Subgroup.closure (Set.range qrmGSX) :=
    ⟨qrmGSX k, Subgroup.subset_closure ⟨k, rfl⟩⟩
  let h (k : Fin 4) : Subgroup.closure (Set.range fun j ↦ cssXVec (qrmH1.row j)) :=
    ⟨cssXVec (qrmH1.row k), Subgroup.subset_closure ⟨k, rfl⟩⟩
  refine subgroup_closure_eq_of_mem _ _ (fun i ↦ ?_) (fun i ↦ ?_)
  · fin_cases i
    · exact (by decide : qrmGSX 0 = (h 0 * h 3).1) ▸ (h 0 * h 3).2
    · exact (by decide : qrmGSX 1 = (h 1 * h 3).1) ▸ (h 1 * h 3).2
    · exact (by decide : qrmGSX 2 = (h 2 * h 3).1) ▸ (h 2 * h 3).2
    · exact (by decide : qrmGSX 3 = (h 3).1) ▸ (h 3).2
  · fin_cases i
    · exact (by decide : cssXVec (qrmH1.row 0) = (g 0 * g 3).1) ▸ (g 0 * g 3).2
    · exact (by decide : cssXVec (qrmH1.row 1) = (g 1 * g 3).1) ▸ (g 1 * g 3).2
    · exact (by decide : cssXVec (qrmH1.row 2) = (g 2 * g 3).1) ▸ (g 2 * g 3).2
    · exact (by decide : cssXVec (qrmH1.row 3) = (g 3).1) ▸ (g 3).2

private lemma qrm_closure_GSZ :
    Subgroup.closure (Set.range qrmGSZ) = cssStabilizerZ qrmC2 := by
  rw [qrmC2, cssStabilizerZ_eq_closure_rows (Matrix.isParityCheckMatrix_checkedBy qrmH2)]
  let g (k : Fin 10) : Subgroup.closure (Set.range qrmGSZ) :=
    ⟨qrmGSZ k, Subgroup.subset_closure ⟨k, rfl⟩⟩
  let h (k : Fin 10) : Subgroup.closure (Set.range fun j ↦ cssZVec (qrmH2.row j)) :=
    ⟨cssZVec (qrmH2.row k), Subgroup.subset_closure ⟨k, rfl⟩⟩
  refine subgroup_closure_eq_of_mem _ _ (fun i ↦ ?_) (fun i ↦ ?_)
  · fin_cases i
    · exact (by decide : qrmGSZ 0 = (h 0 * h 2 * h 6 * h 9).1) ▸ (h 0 * h 2 * h 6 * h 9).2
    · exact (by decide : qrmGSZ 1 = (h 1 * h 2 * h 8 * h 9).1) ▸ (h 1 * h 2 * h 8 * h 9).2
    · exact (by decide : qrmGSZ 2 = (h 2 * h 3 * h 4 * h 6 * h 8 * h 9).1) ▸
        (h 2 * h 3 * h 4 * h 6 * h 8 * h 9).2
    · exact (by decide : qrmGSZ 3 = (h 2 * h 9).1) ▸ (h 2 * h 9).2
    · exact (by decide : qrmGSZ 4 = (h 3 * h 5 * h 6 * h 9).1) ▸ (h 3 * h 5 * h 6 * h 9).2
    · exact (by decide : qrmGSZ 5 = (h 3 * h 7 * h 8 * h 9).1) ▸ (h 3 * h 7 * h 8 * h 9).2
    · exact (by decide : qrmGSZ 6 = (h 3 * h 9).1) ▸ (h 3 * h 9).2
    · exact (by decide : qrmGSZ 7 = (h 6 * h 9).1) ▸ (h 6 * h 9).2
    · exact (by decide : qrmGSZ 8 = (h 8 * h 9).1) ▸ (h 8 * h 9).2
    · exact (by decide : qrmGSZ 9 = (h 9).1) ▸ (h 9).2
  · fin_cases i
    · exact (by decide : cssZVec (qrmH2.row 0) = (g 0 * g 3 * g 7 * g 9).1) ▸
        (g 0 * g 3 * g 7 * g 9).2
    · exact (by decide : cssZVec (qrmH2.row 1) = (g 1 * g 3 * g 8 * g 9).1) ▸
        (g 1 * g 3 * g 8 * g 9).2
    · exact (by decide : cssZVec (qrmH2.row 2) = (g 3 * g 9).1) ▸ (g 3 * g 9).2
    · exact (by decide : cssZVec (qrmH2.row 3) = (g 6 * g 9).1) ▸ (g 6 * g 9).2
    · exact (by decide : cssZVec (qrmH2.row 4) = (g 2 * g 3 * g 6 * g 7 * g 8 * g 9).1) ▸
        (g 2 * g 3 * g 6 * g 7 * g 8 * g 9).2
    · exact (by decide : cssZVec (qrmH2.row 5) = (g 4 * g 6 * g 7 * g 9).1) ▸
        (g 4 * g 6 * g 7 * g 9).2
    · exact (by decide : cssZVec (qrmH2.row 6) = (g 7 * g 9).1) ▸ (g 7 * g 9).2
    · exact (by decide : cssZVec (qrmH2.row 7) = (g 5 * g 6 * g 8 * g 9).1) ▸
        (g 5 * g 6 * g 8 * g 9).2
    · exact (by decide : cssZVec (qrmH2.row 8) = (g 8 * g 9).1) ▸ (g 8 * g 9).2
    · exact (by decide : cssZVec (qrmH2.row 9) = (g 9).1) ▸ (g 9).2

private lemma qrm_GLX_mem : ∀ j, qrmGLX j ∈ cssNormalizerX qrmC2 := fun j ↦ by
  fin_cases j; rw [qrmC2]
  refine (cssSyndromeZ_eq_zero_iff_mem_cssNormalizerX
    (Matrix.isParityCheckMatrix_checkedBy qrmH2) ?_).mp ?_
  · exact (by decide : qrmGLX 0 = cssXVec ![0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1]) ▸
      cssXVec_isPureX _
  · rw [cssSyndromeZ_eq_mulVec]; ext i; fin_cases i <;> decide

private lemma qrm_GLZ_mem : ∀ j, qrmGLZ j ∈ cssNormalizerZ qrmC1 := fun j ↦ by
  fin_cases j; rw [qrmC1]
  refine (cssSyndromeX_eq_zero_iff_mem_cssNormalizerZ
    (Matrix.isParityCheckMatrix_checkedBy qrmH1) ?_).mp ?_
  · exact (by decide : qrmGLZ 0 = cssZVec ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1]) ▸
      cssZVec_isPureZ _
  · rw [cssSyndromeX_eq_mulVec]; ext i; fin_cases i <;> decide

private lemma qrm_GLX_indep (b₁ b₂ : Fin 1 → Bool)
    (h : cosetWordProd qrmGLX b₁ * cosetWordProd qrmGLX b₂ ∈ cssStabilizerX qrmC1) : b₁ = b₂ :=
  cosetWordProd_single_indep_of_dual (fun _ ↦ .Z)
    (fun i ↦ by fin_cases i <;> decide) (by decide) (qrm_closure_GSX ▸ h)

private lemma qrm_GLZ_indep (b₁ b₂ : Fin 1 → Bool)
    (h : cosetWordProd qrmGLZ b₁ * cosetWordProd qrmGLZ b₂ ∈ cssStabilizerZ qrmC2) : b₁ = b₂ :=
  cosetWordProd_single_indep_of_dual (fun _ ↦ .X)
    (fun i ↦ by fin_cases i <;> decide) (by decide) (qrm_closure_GSZ ▸ h)

/-- Minimality and exact complexity (`|V_X| = 221`, `|E_X| = 250`, `2|E_X| - |V_X| = 279`) of
`qrmTrellisX`, refuting Table 1's `(219, 273, 246)` (`samplepaper.tex:1142`). -/
theorem qrmTrellisX_isMinimal :
    qrmTrellisX.IsReduced ∧ qrmTrellisX.IsBiproper ∧
      qrmTrellisX.PresentsJointCode (cssJointCodeX qrmC1 qrmC2 qrm_dual_le) ∧
      qrmTrellisX.IsMinimalJoint (cssJointCodeX qrmC1 qrmC2 qrm_dual_le) ∧
      qrmTrellisX.numVertices = 221 ∧ qrmTrellisX.numEdges = 250 ∧
      2 * qrmTrellisX.numEdges - qrmTrellisX.numVertices = 279 ∧
      qrmTrellisX.numVertices ≠ 219 ∧ qrmTrellisX.numEdges ≠ 273 ∧
      2 * qrmTrellisX.numEdges - qrmTrellisX.numVertices ≠ 246 := by
  have hm := prefixExtendGenerator_cssX_isMinimal.{0} qrmC1 qrmC2 qrm_dual_le
    qrmGSX qrmGLX qrmX_isRestrictedTOF qrm_closure_GSX qrm_GLX_mem qrm_GLX_indep qrm_cssDim.symm
  have ⟨hV', hE'⟩ := prefixGen_counts' (extendPauliGenerator_isTOF_of_isRestrictedTOF
    qrmX_isRestrictedTOF)
  have ⟨hV, hE⟩ : qrmTrellisX.numVertices = 221 ∧ qrmTrellisX.numEdges = 250 := by
    dsimp only [qrmTrellisX]; exact ⟨by rw [hV']; decide, by rw [hE']; decide⟩
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hV, hE, by omega, by omega, by omega, by omega⟩

/-- Minimality and exact complexity (`|V_Z| = 221`, `|E_Z| = 378`, `2|E_Z| - |V_Z| = 535`) of
`qrmTrellisZ` (`samplepaper.tex:1142`). -/
theorem qrmTrellisZ_isMinimal :
    qrmTrellisZ.IsReduced ∧ qrmTrellisZ.IsBiproper ∧
      qrmTrellisZ.PresentsJointCode (cssJointCodeZ qrmC1 qrmC2 qrm_dual_le) ∧
      qrmTrellisZ.IsMinimalJoint (cssJointCodeZ qrmC1 qrmC2 qrm_dual_le) ∧
      qrmTrellisZ.numVertices = 221 ∧ qrmTrellisZ.numEdges = 378 ∧
      2 * qrmTrellisZ.numEdges - qrmTrellisZ.numVertices = 535 := by
  have hm := prefixExtendGenerator_cssZ_isMinimal.{0} qrmC1 qrmC2 qrm_dual_le
    qrmGSZ qrmGLZ qrmZ_isRestrictedTOF qrm_closure_GSZ qrm_GLZ_mem qrm_GLZ_indep qrm_cssDim.symm
  have ⟨hV', hE'⟩ := prefixGen_counts' (extendPauliGenerator_isTOF_of_isRestrictedTOF
    qrmZ_isRestrictedTOF)
  have ⟨hV, hE⟩ : qrmTrellisZ.numVertices = 221 ∧ qrmTrellisZ.numEdges = 378 := by
    dsimp only [qrmTrellisZ]; exact ⟨by rw [hV']; decide, by rw [hE']; decide⟩
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hV, hE, by omega⟩

/-- Minimality and exact complexity (`|V| = 4777`, `|E| = 8868`, `2|E| - |V| = 12959`) of
`qrmJointTrellis` (`samplepaper.tex:1142`). -/
theorem qrmJointTrellis_isMinimal :
    qrmJointTrellis.IsReduced ∧ qrmJointTrellis.IsBiproper ∧
      qrmJointTrellis.PresentsJointCode (stabilizerJointCode qrmCSSCode) ∧
      qrmJointTrellis.IsMinimalJoint (stabilizerJointCode qrmCSSCode) ∧
      qrmJointTrellis.numVertices = 4777 ∧ qrmJointTrellis.numEdges = 8868 ∧
      2 * qrmJointTrellis.numEdges - qrmJointTrellis.numVertices = 12959 := by
  have hm0 := rtof_stabilizer_finish (cssStabilizerCode qrmC1 qrmC2 qrm_dual_le)
    (by rw [qrm_cssDim]) qrmJoint_isRestrictedTOF
    (closure_append_eq_css_S_group qrm_dual_le qrm_closure_GSX qrm_closure_GSZ)
    (append_mem_css_N_group qrm_dual_le qrm_GLX_mem qrm_GLZ_mem)
    (cosetWordProd_append_indep_of_css qrm_dual_le
      (fun j ↦ by
        fin_cases j
        exact (by decide : qrmGLX 0 = cssXVec ![0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1]) ▸
          cssXVec_isPureX _)
      (fun j ↦ by
        fin_cases j
        exact (by decide : qrmGLZ 0 = cssZVec ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1]) ▸
          cssZVec_isPureZ _)
      qrm_GLX_indep qrm_GLZ_indep)
  have hm := isMinimalJoint_stabilizer_cast qrm_cssDim _ hm0
  have ⟨hV', hE'⟩ := prefixGen_counts' (extendPauliGenerator_isTOF_of_isRestrictedTOF
    qrmJoint_isRestrictedTOF)
  have ⟨hV, hE⟩ : qrmJointTrellis.numVertices = 4777 ∧ qrmJointTrellis.numEdges = 8868 := by
    dsimp only [qrmJointTrellis]; exact ⟨by rw [hV']; decide, by rw [hE']; decide⟩
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hV, hE, by omega⟩

/-- No coordinate permutation of QRM `[[15, 1, 3]]` admits a minimal $X$-coset multi-goal trellis
with `273` edges (since every minimal multi-goal trellis has `Even T.numEdges`). -/
theorem qrm_perm_numEdgesX_ne_273 (σ : Equiv.Perm (Fin 15))
    {T : Trellis.{u, 0} 15 (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeX (permLinearCode σ qrmC1) (permLinearCode σ qrmC2)
      (permLinearCode_dual_le σ qrm_dual_le))) :
    Even T.numEdges ∧ T.numEdges ≠ 273 := by
  have hev := even_numEdges_of_no_zero_col
    (cssStabilizerX_le_cssNormalizerX (permLinearCode_dual_le σ qrm_dual_le))
    (cssXQuotientEquiv (permLinearCode σ qrmC1) (permLinearCode σ qrmC2)
      (permLinearCode_dual_le σ qrm_dual_le))
    (fun t ↦ by
      have hS := cssStabilizerX_le_cssNormalizerX qrm_dual_le
      have hmem (k : Fin 4) : qrmGSX k ∈ cssNormalizerX qrmC2 :=
        hS (qrm_closure_GSX ▸ Subgroup.subset_closure ⟨k, rfl⟩)
      have hex (s : Fin 15) : ∃ w ∈ cssNormalizerX qrmC2, w s ≠ 1 := by
        fin_cases s
        · exact ⟨qrmGSX 0, hmem 0, by decide⟩
        · exact ⟨qrmGSX 1, hmem 1, by decide⟩
        · exact ⟨qrmGSX 0, hmem 0, by decide⟩
        · exact ⟨qrmGSX 2, hmem 2, by decide⟩
        · exact ⟨qrmGSX 0, hmem 0, by decide⟩
        · exact ⟨qrmGSX 1, hmem 1, by decide⟩
        · exact ⟨qrmGSX 0, hmem 0, by decide⟩
        · exact ⟨qrmGSX 3, hmem 3, by decide⟩
        · exact ⟨qrmGSX 3, hmem 3, by decide⟩
        · exact ⟨qrmGSX 3, hmem 3, by decide⟩
        · exact ⟨qrmGSX 3, hmem 3, by decide⟩
        · exact ⟨qrmGSX 3, hmem 3, by decide⟩
        · exact ⟨qrmGSX 3, hmem 3, by decide⟩
        · exact ⟨qrmGSX 3, hmem 3, by decide⟩
        · exact ⟨qrmGSX 3, hmem 3, by decide⟩
      obtain ⟨w, hw, hwt⟩ := hex (σ.symm t)
      refine ⟨permPauliMulEquiv σ.symm w, ?_, hwt⟩
      rw [cssNormalizerX_permLinearCode, mem_permPauliSubgroup_iff, Equiv.symm_symm]
      convert hw using 1; ext i; simp [permPauliMulEquiv])
    (cssJointCodeX_def _ _ _ ▸ hMin)
  exact ⟨hev, fun h273 ↦ by rw [h273] at hev; revert hev; decide⟩

/-- No coordinate permutation of QRM `[[15, 1, 3]]` admits a minimal $Z$-coset multi-goal trellis
with `273` edges (since every minimal multi-goal trellis has `Even T.numEdges`). -/
theorem qrm_perm_numEdgesZ_ne_273 (σ : Equiv.Perm (Fin 15))
    {T : Trellis.{u, 0} 15 (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeZ (permLinearCode σ qrmC1) (permLinearCode σ qrmC2)
      (permLinearCode_dual_le σ qrm_dual_le))) :
    Even T.numEdges ∧ T.numEdges ≠ 273 := by
  have hev := even_numEdges_of_no_zero_col
    (cssStabilizerZ_le_cssNormalizerZ (permLinearCode_dual_le σ qrm_dual_le))
    (cssZQuotientEquiv (permLinearCode σ qrmC1) (permLinearCode σ qrmC2)
      (permLinearCode_dual_le σ qrm_dual_le))
    (fun t ↦ by
      have hS := cssStabilizerZ_le_cssNormalizerZ qrm_dual_le
      have hmem (k : Fin 10) : qrmGSZ k ∈ cssNormalizerZ qrmC1 :=
        hS (qrm_closure_GSZ ▸ Subgroup.subset_closure ⟨k, rfl⟩)
      have hex (s : Fin 15) : ∃ w ∈ cssNormalizerZ qrmC1, w s ≠ 1 := by
        fin_cases s
        · exact ⟨qrmGSZ 0, hmem 0, by decide⟩
        · exact ⟨qrmGSZ 1, hmem 1, by decide⟩
        · exact ⟨qrmGSZ 0, hmem 0, by decide⟩
        · exact ⟨qrmGSZ 0, hmem 0, by decide⟩
        · exact ⟨qrmGSZ 1, hmem 1, by decide⟩
        · exact ⟨qrmGSZ 0, hmem 0, by decide⟩
        · exact ⟨qrmGSZ 3, hmem 3, by decide⟩
        · exact ⟨qrmGSZ 2, hmem 2, by decide⟩
        · exact ⟨qrmGSZ 5, hmem 5, by decide⟩
        · exact ⟨qrmGSZ 4, hmem 4, by decide⟩
        · exact ⟨qrmGSZ 6, hmem 6, by decide⟩
        · exact ⟨qrmGSZ 2, hmem 2, by decide⟩
        · exact ⟨qrmGSZ 9, hmem 9, by decide⟩
        · exact ⟨qrmGSZ 7, hmem 7, by decide⟩
        · exact ⟨qrmGSZ 9, hmem 9, by decide⟩
      obtain ⟨w, hw, hwt⟩ := hex (σ.symm t)
      refine ⟨permPauliMulEquiv σ.symm w, ?_, hwt⟩
      rw [cssNormalizerZ_permLinearCode, mem_permPauliSubgroup_iff, Equiv.symm_symm]
      convert hw using 1; ext i; simp [permPauliMulEquiv])
    (cssJointCodeZ_def _ _ _ ▸ hMin)
  exact ⟨hev, fun h273 ↦ by rw [h273] at hev; revert hev; decide⟩

end Papers.arxiv_2410_07897
end
