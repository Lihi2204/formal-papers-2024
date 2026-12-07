module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04172.HeisenbergModel
public import Papers.arxiv_2404_04172.SSRNegativity

/-!
# Analytical Witness Counterexamples for Cluster-Expansion and SSR Bounds

This module provides explicit standard-Lean-axioms counterexamples witnessing edge cases in the
cluster-expansion and SSR negativity bounds for `Thermal_area_main.tex` (`arXiv:2404.04172v3`):

- `Papers.«arxiv-2404.04172».l629_operator_schmidt_scaling_counterexample`: witnesses why the
  product bound `‖h_i^(s)‖ ‖h_j^(s)‖ ≤ ‖h_{i,j}‖` (used in `v3` `Eq. derivation_2` and
  `AreaLaw.lean`) is essential, as unbalanced scalar rescaling breaks
  `max_s {‖h_i^(s)‖, ‖h_j^(s)‖} ≤ ‖h_{i,j}‖`.
- `Papers.«arxiv-2404.04172».l1047_complement_support_counterexample`: in `v3` SM Section `sec3`
  (`Eq. decomp_cl_and_cl-co`), avoiding overcounting requires excluding `X ∪ V_{w_cl}`
  (`clusterSpan X f₁`), yet the Golden–Thompson trace bound omits `|X|` in
  `2 β g u |V_{w_cl}| ≤ 2 β g u k s`, failing when `|X| > k s` (`256 > 256 exp (-2)`).
- `Papers.«arxiv-2404.04172».l1102_chain_factorial_counterexample`: witnesses why omitting `1/s'!`
  on the ordered site-chain upper bound (`Thermal_area_main.tex:1012–1015`, following
  `Eq. rhocl1wclsr`, where `v3` already drops `1/s'!` on the RHS) is strictly necessary:
  retaining `1/s'!` on the ordered site-chain sum undercounts at `s' = 2` (`4 > 2`).
- `Papers.«arxiv-2404.04172».l1109_remainder_tree_counterexample`: witnesses why a naive
  sequential remainder sum without BFS layer factorials fails on a 3-site chain at `n = 2`
  (`42 > 24`), motivating the BFS layered decomposition (`v3` `Eq. wclr` and `bfsLayerBound`).
- `Papers.«arxiv-2404.04172».l1286_missing_sign_counterexample`: in `v3` SM Section VI (Step 4,
  `Thermal_area_main.tex:1333`), dropping `(-1)^{n^2}` under the square root flips a positive
  single-mode radicand `1/2 > 0` to `-1/2 < 0`.

## Source correspondence

`Thermal_area_main.tex` (`v3`):
- Eq. `derivation_2` (L588): `l629_operator_schmidt_scaling_counterexample`.
- SM Section `sec3` complement cluster trace bound (`Eq. decomp_cl_and_cl-co`, L951–958):
  `l1047_complement_support_counterexample`.
- SM Section `sec3` chain bound (`Eq. rhocl1wclsr`, L968, L1012–1015):
  `l1102_chain_factorial_counterexample`.
- SM Section `sec3` BFS remainder bound (`Eq. wclr`, L1033–1048):
  `l1109_remainder_tree_counterexample`.
- SM Section VI Step 4 SSR negativity prefactor (L1333, `SSR,60`–`SSR,61` L1338–1339):
  `l1286_missing_sign_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04172

open Matrix TauCeti.QuantumSpin
open scoped Kronecker Matrix.Norms.L2Operator

/-- **Tensor-factor scaling witness**: scalar rescaling of a tensor-product decomposition
$h_{i,j} = h_i \otimes h_j$ breaks $\max\{\|h_i\|, \|h_j\|\} \le \|h_{i,j}\|$ while the product
bound $\|h_i\| \|h_j\| \le \|h_{i,j}\|$ (used in `v3` `Eq. derivation_2` and `AreaLaw.lean`)
holds. -/
theorem l629_operator_schmidt_scaling_counterexample :
    ∃ (h_ij : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (h_i h_j : Matrix (Fin 2) (Fin 2) ℂ),
      h_ij.IsHermitian ∧ h_i.IsHermitian ∧ h_j.IsHermitian ∧
      h_ij = h_i ⊗ₖ h_j ∧
      ‖h_ij‖ < max ‖h_i‖ ‖h_j‖ ∧
      ‖h_i‖ * ‖h_j‖ ≤ ‖h_ij‖ := by
  let h_ij : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  let h_i : Matrix (Fin 2) (Fin 2) ℂ := 1
  let h_j : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hh_ij : h_ij.IsHermitian := isHermitian_one.smul (by simp [IsSelfAdjoint])
  have hh_j : h_j.IsHermitian := isHermitian_one.smul (by simp [IsSelfAdjoint])
  have nh_ij : ‖h_ij‖ = 1 / 4 := by
    refine l2_opNorm_eq_of_isHermitian_sq_eq hh_ij (c := 1 / 4) (by norm_num) ?_
    ext x y; simp [h_ij, Matrix.one_apply]; norm_num
  have nh_i : ‖h_i‖ = 1 :=
    l2_opNorm_eq_of_isHermitian_sq_eq isHermitian_one zero_le_one (by simp)
  have nh_j : ‖h_j‖ = 1 / 4 := by
    refine l2_opNorm_eq_of_isHermitian_sq_eq hh_j (c := 1 / 4) (by norm_num) ?_
    ext x y; simp [h_j, Matrix.one_apply]; norm_num
  refine ⟨h_ij, h_i, h_j, hh_ij, isHermitian_one, hh_j, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩ ⟨c, d⟩
    by_cases hac : a = c <;> by_cases hbd : b = d <;>
      simp [h_ij, h_i, h_j, hac, hbd]
  · rw [nh_ij, nh_i, nh_j]; norm_num
  · rw [nh_ij, nh_i, nh_j]; norm_num

/-- **Complement support counterexample** (`Eq. decomp_cl_and_cl-co` in SM Section `sec3` of
`Thermal_area_main.tex`): on `Λ = {0, 1, 2, 3}`, `X = {0, 1, 2}`, `Y = {3}`, `w_cl = [{2, 3}]`
(`s = 1`, `k = 2`, `g = 1`, `α = 2`, `β = 1`, `|X| = 3 > k * s`), the complement Hamiltonian
excluding `clusterSpan X f₁ = X ∪ V_{w_cl} = Λ` gives
`Tr[exp(-H^{(+)}_{Λ \ clusterSpan X f₁})] = 256`, strictly exceeding both `Z^2 * exp(2βg|V_{w_cl}|)`
and `Z^2 * exp(2βgks)` (`= 256 * exp(-2)`), showing `|X|` cannot be omitted. -/
theorem l1047_complement_support_counterexample :
    let s₀ : Site 1 := fun _ ↦ 0
    let s₁ : Site 1 := fun _ ↦ 1
    let s₂ : Site 1 := fun _ ↦ 2
    let s₃ : Site 1 := fun _ ↦ 3
    let Λ : Finset (Site 1) := {s₀, s₁, s₂, s₃}
    let X : Finset (Site 1) := {s₀, s₁, s₂}
    let Y : Finset (Site 1) := {s₃}
    let f₁ : Fin 1 → Finset (Site 1) := ![{s₂, s₃}]
    ∃ (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site 1) (Fin 2)),
      IsKLocal Φ 2 ∧ HasPowerLawDecay Φ Λ 1 2 ∧
      f₁ ∈ connectedTuples Φ Λ 2 X Y 1 ∧ Φ (f₁ 0) ≠ 0 ∧ 2 * 1 < X.card ∧
      Complex.re (NormedSpace.exp (-((1 : ℝ) • liftPlus (inclusion Finset.sdiff_subset
        (Φ.localHamiltonian (Λ \ clusterSpan X f₁)))))).trace = 256 ∧
      (Complex.re (NormedSpace.exp (-((1 : ℝ) • Φ.localHamiltonian Λ))).trace) ^ 2 *
          Real.exp (2 * 1 * 1 * ((Finset.univ.biUnion f₁).card : ℝ)) <
        Complex.re (NormedSpace.exp (-((1 : ℝ) • liftPlus (inclusion Finset.sdiff_subset
          (Φ.localHamiltonian (Λ \ clusterSpan X f₁)))))).trace ∧
      (Complex.re (NormedSpace.exp (-((1 : ℝ) • Φ.localHamiltonian Λ))).trace) ^ 2 *
          Real.exp (2 * 1 * 1 * ((2 * 1 : ℕ) : ℝ)) <
        Complex.re (NormedSpace.exp (-((1 : ℝ) • liftPlus (inclusion Finset.sdiff_subset
          (Φ.localHamiltonian (Λ \ clusterSpan X f₁)))))).trace := by
  let _ : NormedAlgebra ℝ (Matrix ((({fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3} :
      Finset (Site 1)) → Fin 2) ×
      (({fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3} : Finset (Site 1)) → Fin 2))
      ((({fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3} : Finset (Site 1)) → Fin 2) ×
      (({fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3} : Finset (Site 1)) → Fin 2)) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix (({fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3} :
      Finset (Site 1)) → Fin 2)
      (({fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3} : Finset (Site 1)) → Fin 2) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  let s₀ : Site 1 := fun _ ↦ 0
  let s₁ : Site 1 := fun _ ↦ 1
  let s₂ : Site 1 := fun _ ↦ 2
  let s₃ : Site 1 := fun _ ↦ 3
  let Λ : Finset (Site 1) := {s₀, s₁, s₂, s₃}
  let X : Finset (Site 1) := {s₀, s₁, s₂}
  let Y : Finset (Site 1) := {s₃}
  let f₁ : Fin 1 → Finset (Site 1) := ![{s₂, s₃}]
  have hs01 : s₀ ≠ s₁ := fun h ↦ by have := congrFun h 0; norm_num [s₀, s₁] at this
  have hs02 : s₀ ≠ s₂ := fun h ↦ by have := congrFun h 0; norm_num [s₀, s₂] at this
  have hs03 : s₀ ≠ s₃ := fun h ↦ by have := congrFun h 0; norm_num [s₀, s₃] at this
  have hs12 : s₁ ≠ s₂ := fun h ↦ by have := congrFun h 0; norm_num [s₁, s₂] at this
  have hs13 : s₁ ≠ s₃ := fun h ↦ by have := congrFun h 0; norm_num [s₁, s₃] at this
  have hs23 : s₂ ≠ s₃ := fun h ↦ by have := congrFun h 0; norm_num [s₂, s₃] at this
  let Φ : TauCeti.QuantumSpin.Interaction ℂ (Site 1) (Fin 2) :=
    { toFun := fun Z ↦
        if Z = {s₀} then 1
        else if Z = {s₁} then 1
        else if Z = {s₂} then ((3 / 4 : ℝ) : ℂ) • 1
        else if Z = {s₂, s₃} then ((1 / 4 : ℝ) : ℂ) • 1
        else 0
      isHermitian' := fun Z ↦ by
        split_ifs
        · exact isHermitian_one
        · exact isHermitian_one
        · exact isHermitian_one.smul (by simp [IsSelfAdjoint])
        · exact isHermitian_one.smul (by simp [IsSelfAdjoint])
        · exact isHermitian_zero
      apply_empty' := by
        have h0 : (∅ : Finset (Site 1)) ≠ {s₀} := Finset.empty_ne_singleton s₀
        have h1 : (∅ : Finset (Site 1)) ≠ {s₁} := Finset.empty_ne_singleton s₁
        have h2 : (∅ : Finset (Site 1)) ≠ {s₂} := Finset.empty_ne_singleton s₂
        have h23 : (∅ : Finset (Site 1)) ≠ {s₂, s₃} := fun h ↦ by
          have hm : s₂ ∈ (∅ : Finset (Site 1)) := h ▸ Finset.mem_insert_self s₂ {s₃}
          simp at hm
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h23] }
  have hk2 : IsKLocal Φ 2 := by
    rw [isKLocal_def]
    intro Z hZ
    dsimp only [Φ]
    rw [TauCeti.QuantumSpin.Interaction.coe_mk]
    split_ifs with h0 h1 h2 h23
    · subst h0; simp at hZ
    · subst h1; simp at hZ
    · subst h2; simp at hZ
    · subst h23; rw [Finset.card_pair hs23] at hZ; omega
    · rfl
  have hne01 : ({s₀} : Finset (Site 1)) ≠ {s₁} := fun h ↦ hs01 (Finset.singleton_injective h)
  have hne02 : ({s₀} : Finset (Site 1)) ≠ {s₂} := fun h ↦ hs02 (Finset.singleton_injective h)
  have hne12 : ({s₁} : Finset (Site 1)) ≠ {s₂} := fun h ↦ hs12 (Finset.singleton_injective h)
  have hne0_23 : ({s₀} : Finset (Site 1)) ≠ {s₂, s₃} := fun h ↦ by
    have := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hs23] at this
    omega
  have hne1_23 : ({s₁} : Finset (Site 1)) ≠ {s₂, s₃} := fun h ↦ by
    have := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hs23] at this
    omega
  have hne2_23 : ({s₂} : Finset (Site 1)) ≠ {s₂, s₃} := fun h ↦ by
    have := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hs23] at this
    omega
  have hnorm0 : ‖Φ {s₀}‖ = 1 := by
    dsimp only [Φ]
    rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_left rfl]
    exact l2_opNorm_eq_of_isHermitian_sq_eq isHermitian_one zero_le_one (by simp)
  have hnorm1 : ‖Φ {s₁}‖ = 1 := by
    dsimp only [Φ]
    rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right hne01.symm, ite_eq_left rfl]
    exact l2_opNorm_eq_of_isHermitian_sq_eq isHermitian_one zero_le_one (by simp)
  have hnorm2 : ‖Φ {s₂}‖ = 3 / 4 := by
    dsimp only [Φ]
    rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right hne02.symm,
      ite_eq_right hne12.symm, ite_eq_left rfl]
    refine l2_opNorm_eq_of_isHermitian_sq_eq
      (isHermitian_one.smul (by simp [IsSelfAdjoint])) (c := 3 / 4) (by norm_num) ?_
    ext x y; simp [Matrix.one_apply]; norm_num
  have hnorm23 : ‖Φ {s₂, s₃}‖ = 1 / 4 := by
    dsimp only [Φ]
    rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right hne0_23.symm,
      ite_eq_right hne1_23.symm, ite_eq_right hne2_23.symm, ite_eq_left rfl]
    refine l2_opNorm_eq_of_isHermitian_sq_eq
      (isHermitian_one.smul (by simp [IsSelfAdjoint])) (c := 1 / 4) (by norm_num) ?_
    ext x y; simp [Matrix.one_apply]; norm_num
  have hΦ23_ne : Φ {s₂, s₃} ≠ 0 := by
    intro h0; have := congrArg norm h0; rw [hnorm23, norm_zero] at this; norm_num at this
  let S₀ : Finset (Finset (Site 1)) := {{s₀}, {s₁}, {s₂}, {s₂, s₃}}
  have hS₀_sub : S₀ ⊆ Λ.powerset := by
    intro Z hZ
    rw [Finset.mem_powerset]
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl | rfl | rfl <;> simp [Λ, Finset.subset_iff]
  have hΦ_zero_not_mem (Z : Finset (Site 1)) (hZ : Z ∉ S₀) : Φ Z = 0 := by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hZ
    dsimp only [Φ]
    rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right hZ.1, ite_eq_right hZ.2.1,
      ite_eq_right hZ.2.2.1, ite_eq_right hZ.2.2.2]
  have hDecay : HasPowerLawDecay Φ Λ 1 2 := by
    rw [hasPowerLawDecay_def]
    intro i hi j hj
    have hpc : pairCoupling Φ Λ i j = ∑ Z ∈ S₀, if i ∈ Z ∧ j ∈ Z then ‖Φ Z‖ else 0 := by
      rw [pairCoupling_def, Finset.sum_filter]
      exact (Finset.sum_subset hS₀_sub fun Z _ hZnot ↦ by
        simp [hΦ_zero_not_mem Z hZnot]).symm
    rw [hpc]
    rw [Finset.sum_insert (by simp [hne01, hne02, hne0_23]),
      Finset.sum_insert (by simp [hne12, hne1_23]),
      Finset.sum_insert (by simp [hne2_23]), Finset.sum_singleton, hnorm0, hnorm1, hnorm2, hnorm23]
    simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      simp [manhattanDist_def, s₀, s₁, s₂, s₃, hs01, hs01.symm, hs02, hs02.symm, hs03, hs03.symm,
        hs12, hs12.symm, hs13, hs13.symm, hs23, hs23.symm] <;> norm_num
  have hf₁_mem : f₁ ∈ connectedTuples Φ Λ 2 X Y 1 := by
    rw [connectedTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
    have hact : ({s₂, s₃} : Finset (Site 1)) ∈ activeSubsets Φ Λ 2 := by
      rw [activeSubsets_def, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset_iff.mpr ⟨by simp [Λ], by simp [Λ]⟩,
        ⟨s₂, Finset.mem_insert_self _ _⟩, by rw [Finset.card_pair hs23]⟩
    refine ⟨fun r ↦ by fin_cases r; exact hact, ?_, ?_⟩
    · ext r; fin_cases r
      simp only [Finset.mem_univ, iff_true]
      rw [reachableStep_fst_succ, Finset.mem_filter, reachableStep_snd_zero]
      exact ⟨Finset.mem_univ 0, Finset.not_disjoint_iff.mpr
        ⟨s₂, Finset.mem_insert_self _ _, by simp [X]⟩⟩
    · rw [Finset.not_disjoint_iff]
      refine ⟨s₃, Finset.mem_singleton_self _, ?_⟩
      rw [clusterSpan_def]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨0, Finset.mem_univ 0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  have hX_card : 2 * 1 < X.card := by
    have hs0X : s₀ ∉ ({s₁, s₂} : Finset (Site 1)) := by simp [hs01, hs02]
    have hx3 : X.card = 3 := by
      dsimp only [X]
      rw [Finset.card_insert_of_notMem hs0X, Finset.card_pair hs12]
    omega
  have hsdiff_empty : Λ \ clusterSpan X f₁ = ∅ := by
    ext x
    simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not,
      clusterSpan_def, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    intro hxΛ
    simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hxΛ
    rcases hxΛ with rfl | rfl | rfl | rfl
    · exact Or.inl (by simp [X])
    · exact Or.inl (by simp [X])
    · exact Or.inl (by simp [X])
    · exact Or.inr ⟨0, by simp [f₁]⟩
  have hΛ_card : Λ.card = 4 := by
    have hs0Λ : s₀ ∉ ({s₁, s₂, s₃} : Finset (Site 1)) := by simp [hs01, hs02, hs03]
    have hs1Λ : s₁ ∉ ({s₂, s₃} : Finset (Site 1)) := by simp [hs12, hs13]
    dsimp only [Λ]
    rw [Finset.card_insert_of_notMem hs0Λ, Finset.card_insert_of_notMem hs1Λ,
      Finset.card_pair hs23]
  have hcard_conf : Fintype.card (Λ → Fin 2) = 16 := by
    rw [Fintype.card_fun, Fintype.card_coe, hΛ_card, Fintype.card_fin]
    norm_num
  have hLHS_eq : Complex.re (NormedSpace.exp (-((1 : ℝ) • liftPlus (inclusion Finset.sdiff_subset
      (Φ.localHamiltonian (Λ \ clusterSpan X f₁)))))).trace = 256 := by
    have hΦ0 : ∀ (W : Finset (Site 1)), W = ∅ → ∀ (hW : W ⊆ Λ \ clusterSpan X f₁),
        inclusion hW (Φ W) = 0 := by
      rintro W rfl hW
      rw [Φ.apply_empty, map_zero]
    have hH0 : Φ.localHamiltonian (Λ \ clusterSpan X f₁) = 0 := by
      rw [TauCeti.QuantumSpin.Interaction.localHamiltonian_def, Finset.sum_eq_zero]
      intro Z _
      exact hΦ0 (Z : Finset (Site 1))
        (Finset.subset_empty.mp (hsdiff_empty ▸ Finset.mem_powerset.mp Z.2))
        (Finset.mem_powerset.mp Z.2)
    have hl0 : liftPlus (0 : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ) = 0 := by
      ext p q; simp [liftPlus_def, liftLeft_def, liftRight_def]
    rw [hH0, map_zero, hl0, smul_zero, neg_zero, NormedSpace.exp_zero, Matrix.trace_one,
      Fintype.card_prod, hcard_conf]
    norm_num
  have hHΛ_eq : Φ.localHamiltonian Λ = ((3 : ℝ) : ℂ) • (1 : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ) := by
    let term : Finset (Site 1) → Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ := fun Z ↦
      if h : Z ⊆ Λ then inclusion h (Φ Z) else 0
    rw [TauCeti.QuantumSpin.Interaction.localHamiltonian_def]
    have hattach : ∑ Z ∈ Λ.powerset.attach, inclusion (Finset.mem_powerset.mp Z.2) (Φ Z) =
        ∑ Z ∈ Λ.powerset, term Z := by
      have heq : (fun Z : Λ.powerset ↦ inclusion (Finset.mem_powerset.mp Z.2) (Φ Z)) =
          fun Z : Λ.powerset ↦ term Z := by
        ext ⟨Z, hZ⟩ p q
        simp [term, Finset.mem_powerset.mp hZ]
      rw [heq]
      exact Finset.sum_attach Λ.powerset term
    rw [hattach, ← Finset.sum_subset hS₀_sub fun Z _ hZnot ↦ by
      dsimp only [term]; split_ifs with hsub
      · rw [hΦ_zero_not_mem Z hZnot, map_zero]
      · rfl]
    rw [Finset.sum_insert (by simp [hne01, hne02, hne0_23]),
      Finset.sum_insert (by simp [hne12, hne1_23]),
      Finset.sum_insert (by simp [hne2_23]), Finset.sum_singleton]
    have ht0 : term {s₀} = 1 := by
      dsimp only [term]
      rw [dite_eq_left (Finset.mem_powerset.mp (hS₀_sub (Finset.mem_insert_self _ _)))]
      dsimp only [Φ]; rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_left rfl, map_one]
    have ht1 : term {s₁} = 1 := by
      dsimp only [term]
      rw [dite_eq_left (Finset.mem_powerset.mp (hS₀_sub (by simp [S₀])))]
      dsimp only [Φ]
      rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right hne01.symm, ite_eq_left rfl, map_one]
    have ht2 : term {s₂} = ((3 / 4 : ℝ) : ℂ) • 1 := by
      dsimp only [term]
      rw [dite_eq_left (Finset.mem_powerset.mp (hS₀_sub (by simp [S₀])))]
      dsimp only [Φ]
      rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right hne02.symm,
        ite_eq_right hne12.symm, ite_eq_left rfl, map_smul, map_one]
    have ht23 : term {s₂, s₃} = ((1 / 4 : ℝ) : ℂ) • 1 := by
      dsimp only [term]
      rw [dite_eq_left (Finset.mem_powerset.mp (hS₀_sub (by simp [S₀])))]
      dsimp only [Φ]
      rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right hne0_23.symm,
        ite_eq_right hne1_23.symm, ite_eq_right hne2_23.symm, ite_eq_left rfl, map_smul, map_one]
    rw [ht0, ht1, ht2, ht23]
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num
  have hZ_eq : Complex.re (NormedSpace.exp (-((1 : ℝ) • Φ.localHamiltonian Λ))).trace =
      16 * Real.exp (-3) := by
    rw [hHΛ_eq]
    have harg : -((1 : ℝ) • ((3 : ℝ) : ℂ) • (1 : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ)) =
        algebraMap ℝ _ (-3 : ℝ) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext p q
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.real_smul]
      split_ifs <;> push_cast <;> ring
    rw [harg, ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ,
      Algebra.algebraMap_eq_smul_one, Matrix.trace_smul, Matrix.trace_one, hcard_conf]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    ring
  have hV_card : (Finset.univ.biUnion f₁).card = 2 := by
    have hbi : Finset.univ.biUnion f₁ = ({s₂, s₃} : Finset (Site 1)) := by
      ext x; simp [f₁]
    rw [hbi, Finset.card_pair hs23]
  have hlt_exp : (16 * Real.exp (-3)) ^ 2 * Real.exp 4 < 256 := by
    have hpow : (16 * Real.exp (-3)) ^ 2 * Real.exp 4 = 256 * Real.exp (-2) := by
      calc (16 * Real.exp (-3)) ^ 2 * Real.exp 4
          = 256 * (Real.exp (-3) * Real.exp (-3) * Real.exp 4) := by ring
        _ = 256 * Real.exp ((-3) + (-3) + 4) := by rw [← Real.exp_add, ← Real.exp_add]
        _ = 256 * Real.exp (-2) := by norm_num
    rw [hpow]
    have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  refine ⟨Φ, hk2, hDecay, hf₁_mem, hΦ23_ne, hX_card, hLHS_eq, ?_, ?_⟩
  · rw [hLHS_eq, hZ_eq, hV_card]; norm_num at hlt_exp ⊢; linarith
  · rw [hLHS_eq, hZ_eq]; norm_num at hlt_exp ⊢; linarith

/-- **Chain factorial witness** (motivating the absence of `1/s'!` on the ordered site-chain
RHS at `Thermal_area_main.tex:1012–1015` following `Eq. rhocl1wclsr`): at `s' = 2` on a 3-site
chain `X = {0}`, `Y = {2}`, `Λ = {0, 1, 2}` with unit terms on `{0, 1}` and `{1, 2}`, the
exact unordered-set LHS (`∑_P ‖h^{(+)}_{Z_{P_1}}‖ ‖h^{(+)}_{Z_{P_2}}‖ / 2! = 4`) strictly
exceeds the naive `2^2 / 2! * 1 = 2` expression obtained if `1/s'!` were retained on the ordered
site-chain sum. -/
theorem l1102_chain_factorial_counterexample :
    let Λ : Finset (Site 1) := {fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2}
    let X : Finset (Site 1) := {fun _ ↦ 0}
    let Y : Finset (Site 1) := {fun _ ↦ 2}
    let s₀ : Site 1 := fun _ ↦ 0
    let s₁ : Site 1 := fun _ ↦ 1
    let s₂ : Site 1 := fun _ ↦ 2
    ∃ (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site 1) (Fin 2)),
      IsKLocal Φ 2 ∧ ‖Φ {s₀, s₁}‖ = 1 ∧ ‖Φ {s₁, s₂}‖ = 1 ∧
      ((2 : ℕ).factorial : ℝ)⁻¹ *
        ∑ f ∈ connectedTuples Φ Λ 2 X Y 2 with ‖Φ (f 0)‖ * ‖Φ (f 1)‖ ≠ 0,
          (2 * ‖Φ (f 0)‖) * (2 * ‖Φ (f 1)‖) >
      ((2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) *
        (∑ i₁ ∈ X, ∑ i₂ ∈ Λ, ∑ Z₁ ∈ Λ.powerset with i₁ ∈ Z₁ ∧ i₂ ∈ Z₁,
          ∑ i₃ ∈ Y, ∑ Z₂ ∈ Λ.powerset with i₂ ∈ Z₂ ∧ i₃ ∈ Z₂, ‖Φ Z₁‖ * ‖Φ Z₂‖) := by
  let s₀ : Site 1 := fun _ ↦ 0
  let s₁ : Site 1 := fun _ ↦ 1
  let s₂ : Site 1 := fun _ ↦ 2
  let Λ : Finset (Site 1) := {s₀, s₁, s₂}
  let X : Finset (Site 1) := {s₀}
  let Y : Finset (Site 1) := {s₂}
  have hs01 : s₀ ≠ s₁ := fun h ↦ by have := congrFun h 0; norm_num [s₀, s₁] at this
  have hs02 : s₀ ≠ s₂ := fun h ↦ by have := congrFun h 0; norm_num [s₀, s₂] at this
  have hs12 : s₁ ≠ s₂ := fun h ↦ by have := congrFun h 0; norm_num [s₁, s₂] at this
  let Φ : TauCeti.QuantumSpin.Interaction ℂ (Site 1) (Fin 2) :=
    { toFun := fun Z ↦ if Z = {s₀, s₁} ∨ Z = {s₁, s₂} then 1 else 0
      isHermitian' := fun Z ↦ by split_ifs <;> simp [isHermitian_one, isHermitian_zero]
      apply_empty' := by
        rw [ite_eq_right]
        rintro (h | h)
        · have hm : s₀ ∈ (∅ : Finset (Site 1)) := h ▸ Finset.mem_insert_self s₀ {s₁}
          simp at hm
        · have hm : s₁ ∈ (∅ : Finset (Site 1)) := h ▸ Finset.mem_insert_self s₁ {s₂}
          simp at hm }
  have hk2 : IsKLocal Φ 2 := by
    rw [isKLocal_def]
    intro Z hZ
    dsimp only [Φ]
    rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right]
    rintro (rfl | rfl)
    · rw [Finset.card_pair hs01] at hZ; omega
    · rw [Finset.card_pair hs12] at hZ; omega
  have hnorm1 : ‖Φ {s₀, s₁}‖ = 1 := by
    dsimp only [Φ]
    rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_left (Or.inl rfl)]
    exact l2_opNorm_eq_of_isHermitian_sq_eq isHermitian_one zero_le_one (by simp)
  have hnorm2 : ‖Φ {s₁, s₂}‖ = 1 := by
    dsimp only [Φ]
    rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_left (Or.inr rfl)]
    exact l2_opNorm_eq_of_isHermitian_sq_eq isHermitian_one zero_le_one (by simp)
  have hne12 : ({s₀, s₁} : Finset (Site 1)) ≠ {s₁, s₂} := fun h ↦ by
    have : s₀ ∈ ({s₁, s₂} : Finset (Site 1)) := h ▸ Finset.mem_insert_self s₀ {s₁}
    simp [hs01, hs02] at this
  have hnormZ (Z : Finset (Site 1)) : ‖Φ Z‖ = if Z = {s₀, s₁} ∨ Z = {s₁, s₂} then 1 else 0 := by
    by_cases hZ : Z = {s₀, s₁} ∨ Z = {s₁, s₂}
    · rw [ite_eq_left hZ]
      rcases hZ with rfl | rfl <;> assumption
    · rw [ite_eq_right hZ]
      have h0 : Φ Z = 0 := by
        dsimp only [Φ]
        rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right hZ]
      rw [h0, norm_zero]
  refine ⟨Φ, hk2, hnorm1, hnorm2, ?_⟩
  let f12 : Fin 2 → Finset (Site 1) := ![{s₀, s₁}, {s₁, s₂}]
  let f21 : Fin 2 → Finset (Site 1) := ![{s₁, s₂}, {s₀, s₁}]
  have hf_mem (g : Fin 2 → Finset (Site 1)) (hg0 : g 0 = {s₀, s₁} ∨ g 0 = {s₁, s₂})
      (hg1 : g 1 = {s₀, s₁} ∨ g 1 = {s₁, s₂}) (hne : g 0 ≠ g 1) :
      g ∈ connectedTuples Φ Λ 2 X Y 2 := by
    rw [connectedTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
    have hact : ∀ r : Fin 2, g r ∈ activeSubsets Φ Λ 2 := fun r ↦ by
      rw [activeSubsets_def, Finset.mem_filter, Finset.mem_powerset]
      have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
      rcases hr with rfl | rfl
      · rcases hg0 with h | h <;> rw [h]
        · exact ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, by simp [Λ]⟩,
            ⟨s₀, Finset.mem_insert_self _ _⟩, by rw [Finset.card_pair hs01]⟩
        · exact ⟨Finset.insert_subset_iff.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [Λ]⟩,
            ⟨s₁, Finset.mem_insert_self _ _⟩, by rw [Finset.card_pair hs12]⟩
      · rcases hg1 with h | h <;> rw [h]
        · exact ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, by simp [Λ]⟩,
            ⟨s₀, Finset.mem_insert_self _ _⟩, by rw [Finset.card_pair hs01]⟩
        · exact ⟨Finset.insert_subset_iff.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [Λ]⟩,
            ⟨s₁, Finset.mem_insert_self _ _⟩, by rw [Finset.card_pair hs12]⟩
    refine ⟨hact, ?_, ?_⟩
    · rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · ext r; simp only [Finset.mem_univ, iff_true]
        have hstep1 : (0 : Fin 2) ∈ (reachableStep X g 1).1 := by
          rw [reachableStep_fst_succ, Finset.mem_filter, reachableStep_snd_zero]
          exact ⟨Finset.mem_univ 0, Finset.not_disjoint_iff.mpr
            ⟨s₀, h0 ▸ Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩⟩
        rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl
        · exact reachableStep_fst_mono_le X g (by omega) hstep1
        · rw [reachableStep_fst_succ X g 1, Finset.mem_filter]
          refine ⟨Finset.mem_univ 1, Finset.not_disjoint_iff.mpr ⟨s₁, ?_, ?_⟩⟩
          · rw [h1]; exact Finset.mem_insert_self _ _
          · rw [reachableStep_snd_succ]
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨0, hstep1, h0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      · ext r; simp only [Finset.mem_univ, iff_true]
        have hstep1 : (1 : Fin 2) ∈ (reachableStep X g 1).1 := by
          rw [reachableStep_fst_succ, Finset.mem_filter, reachableStep_snd_zero]
          exact ⟨Finset.mem_univ 1, Finset.not_disjoint_iff.mpr
            ⟨s₀, h1 ▸ Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩⟩
        rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl
        · rw [reachableStep_fst_succ X g 1, Finset.mem_filter]
          refine ⟨Finset.mem_univ 0, Finset.not_disjoint_iff.mpr ⟨s₁, ?_, ?_⟩⟩
          · rw [h0]; exact Finset.mem_insert_self _ _
          · rw [reachableStep_snd_succ]
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨1, hstep1, h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
        · exact reachableStep_fst_mono_le X g (by omega) hstep1
      · exact absurd (h0.trans h1.symm) hne
    · rw [Finset.not_disjoint_iff]
      refine ⟨s₂, Finset.mem_singleton_self _, ?_⟩
      rw [clusterSpan_def]
      rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ 1, ?_⟩)
        rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, ?_⟩)
        rw [h0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact absurd (h0.trans h1.symm) hne
  have hsub : {f12, f21} ⊆
      (connectedTuples Φ Λ 2 X Y 2).filter (fun f ↦ ‖Φ (f 0)‖ * ‖Φ (f 1)‖ ≠ 0) := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · refine Finset.mem_filter.mpr ⟨hf_mem f12 (Or.inl rfl) (Or.inr rfl) hne12, ?_⟩
      change ‖Φ {s₀, s₁}‖ * ‖Φ {s₁, s₂}‖ ≠ 0
      rw [hnorm1, hnorm2]; norm_num
    · refine Finset.mem_filter.mpr ⟨hf_mem f21 (Or.inr rfl) (Or.inl rfl) hne12.symm, ?_⟩
      change ‖Φ {s₁, s₂}‖ * ‖Φ {s₀, s₁}‖ ≠ 0
      rw [hnorm1, hnorm2]; norm_num
  have hf12_ne : f12 ≠ f21 := fun h ↦ hne12 (congrFun h 0)
  have hlhs_ge : (4 : ℝ) ≤ ((2 : ℕ).factorial : ℝ)⁻¹ *
      ∑ f ∈ (connectedTuples Φ Λ 2 X Y 2).filter (fun f ↦ ‖Φ (f 0)‖ * ‖Φ (f 1)‖ ≠ 0),
        (2 * ‖Φ (f 0)‖) * (2 * ‖Φ (f 1)‖) := by
    have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun f ↦ (2 * ‖Φ (f 0)‖) * (2 * ‖Φ (f 1)‖))
      fun _ _ _ ↦ mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
        (mul_nonneg zero_le_two (norm_nonneg _))
    rw [Finset.sum_pair hf12_ne] at hsum_ge
    change (2 * ‖Φ {s₀, s₁}‖) * (2 * ‖Φ {s₁, s₂}‖) +
        (2 * ‖Φ {s₁, s₂}‖) * (2 * ‖Φ {s₀, s₁}‖) ≤ _ at hsum_ge
    rw [hnorm1, hnorm2] at hsum_ge
    norm_num at hsum_ge ⊢
    linarith
  have hrhs_le : ((2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) *
      (∑ i₁ ∈ X, ∑ i₂ ∈ Λ, ∑ Z₁ ∈ Λ.powerset with i₁ ∈ Z₁ ∧ i₂ ∈ Z₁,
        ∑ i₃ ∈ Y, ∑ Z₂ ∈ Λ.powerset with i₂ ∈ Z₂ ∧ i₃ ∈ Z₂, ‖Φ Z₁‖ * ‖Φ Z₂‖) ≤ 2 := by
    have hXsum : ∑ i₁ ∈ X, ∑ i₂ ∈ Λ, ∑ Z₁ ∈ Λ.powerset with i₁ ∈ Z₁ ∧ i₂ ∈ Z₁,
        ∑ i₃ ∈ Y, ∑ Z₂ ∈ Λ.powerset with i₂ ∈ Z₂ ∧ i₃ ∈ Z₂, ‖Φ Z₁‖ * ‖Φ Z₂‖ = 1 := by
      simp only [X, Y, Finset.sum_singleton]
      have hs0_notin : s₀ ∉ ({s₁, s₂} : Finset (Site 1)) := by simp [hs01, hs02]
      have hs1_notin : s₁ ∉ ({s₂} : Finset (Site 1)) := by simp [hs12]
      have h0 : ∑ Z₁ ∈ Λ.powerset with s₀ ∈ Z₁ ∧ s₀ ∈ Z₁,
          ∑ Z₂ ∈ Λ.powerset with s₀ ∈ Z₂ ∧ s₂ ∈ Z₂, ‖Φ Z₁‖ * ‖Φ Z₂‖ = 0 := by
        refine Finset.sum_eq_zero fun Z₁ _ ↦ Finset.sum_eq_zero fun Z₂ hZ₂ ↦ ?_
        have hZ₂m := (Finset.mem_filter.mp hZ₂).2
        have hnone : ¬(Z₂ = {s₀, s₁} ∨ Z₂ = {s₁, s₂}) := by
          rintro (rfl | rfl)
          · simp [hs02.symm, hs12.symm] at hZ₂m
          · simp [hs01, hs02] at hZ₂m
        simp [hnormZ Z₂, hnone]
      have h2 : ∑ Z₁ ∈ Λ.powerset with s₀ ∈ Z₁ ∧ s₂ ∈ Z₁,
          ∑ Z₂ ∈ Λ.powerset with s₂ ∈ Z₂ ∧ s₂ ∈ Z₂, ‖Φ Z₁‖ * ‖Φ Z₂‖ = 0 := by
        refine Finset.sum_eq_zero fun Z₁ hZ₁ ↦ ?_
        have hZ₁m := (Finset.mem_filter.mp hZ₁).2
        have hnone : ¬(Z₁ = {s₀, s₁} ∨ Z₁ = {s₁, s₂}) := by
          rintro (rfl | rfl)
          · simp [hs02.symm, hs12.symm] at hZ₁m
          · simp [hs01, hs02] at hZ₁m
        refine Finset.sum_eq_zero fun Z₂ _ ↦ by simp [hnormZ Z₁, hnone]
      have h1 : ∑ Z₁ ∈ Λ.powerset with s₀ ∈ Z₁ ∧ s₁ ∈ Z₁,
          ∑ Z₂ ∈ Λ.powerset with s₁ ∈ Z₂ ∧ s₂ ∈ Z₂, ‖Φ Z₁‖ * ‖Φ Z₂‖ = 1 := by
        have hz1_mem : ({s₀, s₁} : Finset (Site 1)) ∈ Λ.powerset.filter fun Z ↦ s₀ ∈ Z ∧ s₁ ∈ Z :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
            ⟨Finset.mem_insert_self _ _, by simp [Λ]⟩),
            Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        have hz2_mem : ({s₁, s₂} : Finset (Site 1)) ∈ Λ.powerset.filter fun Z ↦ s₁ ∈ Z ∧ s₂ ∈ Z :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [Λ]⟩),
            Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        rw [Finset.sum_eq_single ({s₀, s₁} : Finset (Site 1)),
          Finset.sum_eq_single ({s₁, s₂} : Finset (Site 1))]
        · simp [hnorm1, hnorm2]
        · intro Z₂ hZ₂ hZ₂ne
          have hnone : ¬(Z₂ = {s₀, s₁} ∨ Z₂ = {s₁, s₂}) := by
            rintro (rfl | rfl)
            · have hs2m := (Finset.mem_filter.mp hZ₂).2.2
              simp [hs02.symm, hs12.symm] at hs2m
            · exact hZ₂ne rfl
          simp [hnormZ Z₂, hnone]
        · intro h; exact absurd hz2_mem h
        · intro Z₁ hZ₁ hZ₁ne
          have hnone : ¬(Z₁ = {s₀, s₁} ∨ Z₁ = {s₁, s₂}) := by
            rintro (rfl | rfl)
            · exact hZ₁ne rfl
            · have hs0m := (Finset.mem_filter.mp hZ₁).2.1
              simp [hs01, hs02] at hs0m
          exact Finset.sum_eq_zero fun Z₂ _ ↦ by simp [hnormZ Z₁, hnone]
        · intro h; exact absurd hz1_mem h
      dsimp only [Λ]
      rw [Finset.sum_insert hs0_notin, Finset.sum_insert hs1_notin, Finset.sum_singleton]
      change _ + (_ + _) = 1
      rw [h0, h1, h2]
      ring
    rw [hXsum]; norm_num
  linarith

/-- **Remainder-tree multiplicity witness**: at `n = 2` on `Λ = {0, 1, 2}` with seed `L = {0}`
and `‖Φ {0, 1}‖ = 1`, `‖Φ {1, 2}‖ = 10`, the exact BFS remainder sum
`(2^2 / 2!) * ∑_{g ∈ reachTuples L 2} ∏_a ‖Φ (g a)‖ = 42` strictly exceeds a naive sequential
bound (`24`), motivating the BFS layered decomposition in `v3` (`Eq. wclr`) and `bfsLayerBound`. -/
theorem l1109_remainder_tree_counterexample :
    let s₀ : Site 1 := fun _ ↦ 0
    let s₁ : Site 1 := fun _ ↦ 1
    let s₂ : Site 1 := fun _ ↦ 2
    let Λ : Finset (Site 1) := {s₀, s₁, s₂}
    let L : Finset (Site 1) := {s₀}
    ∃ (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site 1) (Fin 2)),
      IsKLocal Φ 2 ∧ ‖Φ {s₀, s₁}‖ = 1 ∧ ‖Φ {s₁, s₂}‖ = 10 ∧
      ((2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) *
        ∑ g ∈ reachTuples Φ Λ 2 L 2, ∏ a : Fin 2, ‖Φ (g a)‖ >
      ((2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) *
        ∑ i₁ ∈ L, ∑ Z₁ ∈ Λ.powerset with i₁ ∈ Z₁,
          ∑ i₂ ∈ L ∪ Z₁, ∑ Z₂ ∈ Λ.powerset with i₂ ∈ Z₂, ‖Φ Z₁‖ * ‖Φ Z₂‖ := by
  let s₀ : Site 1 := fun _ ↦ 0
  let s₁ : Site 1 := fun _ ↦ 1
  let s₂ : Site 1 := fun _ ↦ 2
  let Λ : Finset (Site 1) := {s₀, s₁, s₂}
  let L : Finset (Site 1) := {s₀}
  have hs01 : s₀ ≠ s₁ := fun h ↦ by have := congrFun h 0; norm_num [s₀, s₁] at this
  have hs02 : s₀ ≠ s₂ := fun h ↦ by have := congrFun h 0; norm_num [s₀, s₂] at this
  have hs12 : s₁ ≠ s₂ := fun h ↦ by have := congrFun h 0; norm_num [s₁, s₂] at this
  let Φ : TauCeti.QuantumSpin.Interaction ℂ (Site 1) (Fin 2) :=
    { toFun := fun Z ↦ if Z = {s₀, s₁} then 1 else if Z = {s₁, s₂} then (10 : ℂ) • 1 else 0
      isHermitian' := fun Z ↦ by
        split_ifs
        · exact isHermitian_one
        · exact isHermitian_one.smul (by simp [IsSelfAdjoint])
        · exact isHermitian_zero
      apply_empty' := by
        have h1 : (∅ : Finset (Site 1)) ≠ {s₀, s₁} := fun h ↦ by
          have hm : s₀ ∈ (∅ : Finset (Site 1)) := h ▸ Finset.mem_insert_self s₀ {s₁}
          simp at hm
        have h2 : (∅ : Finset (Site 1)) ≠ {s₁, s₂} := fun h ↦ by
          have hm : s₁ ∈ (∅ : Finset (Site 1)) := h ▸ Finset.mem_insert_self s₁ {s₂}
          simp at hm
        rw [ite_eq_right h1, ite_eq_right h2] }
  have hk2 : IsKLocal Φ 2 := by
    rw [isKLocal_def]
    intro Z hZ
    dsimp only [Φ]
    rw [TauCeti.QuantumSpin.Interaction.coe_mk]
    split_ifs with h1 h2
    · subst h1; rw [Finset.card_pair hs01] at hZ; omega
    · subst h2; rw [Finset.card_pair hs12] at hZ; omega
    · rfl
  have hne12 : ({s₀, s₁} : Finset (Site 1)) ≠ {s₁, s₂} := fun h ↦ by
    have : s₀ ∈ ({s₁, s₂} : Finset (Site 1)) := h ▸ Finset.mem_insert_self s₀ {s₁}
    simp [hs01, hs02] at this
  have hnorm1 : ‖Φ {s₀, s₁}‖ = 1 := by
    dsimp only [Φ]
    rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_left rfl]
    exact l2_opNorm_eq_of_isHermitian_sq_eq isHermitian_one zero_le_one (by simp)
  have hnorm2 : ‖Φ {s₁, s₂}‖ = 10 := by
    dsimp only [Φ]
    rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right hne12.symm, ite_eq_left rfl]
    refine l2_opNorm_eq_of_isHermitian_sq_eq
      (isHermitian_one.smul (by simp [IsSelfAdjoint])) (c := 10) (by norm_num) ?_
    ext x y; simp [Matrix.one_apply]; norm_num
  have hnormZ (Z : Finset (Site 1)) :
      ‖Φ Z‖ = if Z = {s₀, s₁} then 1 else if Z = {s₁, s₂} then 10 else 0 := by
    by_cases h1 : Z = {s₀, s₁}
    · rw [ite_eq_left h1, h1, hnorm1]
    · by_cases h2 : Z = {s₁, s₂}
      · rw [ite_eq_right h1, ite_eq_left h2, h2, hnorm2]
      · have h0 : Φ Z = 0 := by
          dsimp only [Φ]
          rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right h1, ite_eq_right h2]
        rw [ite_eq_right h1, ite_eq_right h2, h0, norm_zero]
  refine ⟨Φ, hk2, hnorm1, hnorm2, ?_⟩
  let g11 : Fin 2 → Finset (Site 1) := ![{s₀, s₁}, {s₀, s₁}]
  let g12 : Fin 2 → Finset (Site 1) := ![{s₀, s₁}, {s₁, s₂}]
  let g21 : Fin 2 → Finset (Site 1) := ![{s₁, s₂}, {s₀, s₁}]
  have hact1 : ({s₀, s₁} : Finset (Site 1)) ∈ activeSubsets Φ Λ 2 := by
    rw [activeSubsets_def, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, by simp [Λ]⟩,
      ⟨s₀, Finset.mem_insert_self _ _⟩, by rw [Finset.card_pair hs01]⟩
  have hact2 : ({s₁, s₂} : Finset (Site 1)) ∈ activeSubsets Φ Λ 2 := by
    rw [activeSubsets_def, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      by simp [Λ]⟩, ⟨s₁, Finset.mem_insert_self _ _⟩, by rw [Finset.card_pair hs12]⟩
  have hg11_mem : g11 ∈ reachTuples Φ Λ 2 L 2 := by
    rw [reachTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun r ↦ by fin_cases r <;> exact hact1, ?_⟩
    ext r; simp only [Finset.mem_univ, iff_true]
    rw [reachableStep_fst_succ L g11 1, Finset.mem_filter, reachableStep_snd_succ L g11 0]
    refine ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨s₀, ?_, Finset.mem_union_left _
      (Finset.mem_singleton_self _)⟩⟩
    fin_cases r <;> exact Finset.mem_insert_self _ _
  have hg12_mem : g12 ∈ reachTuples Φ Λ 2 L 2 := by
    rw [reachTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun r ↦ by fin_cases r <;> first | exact hact1 | exact hact2, ?_⟩
    have h0 : (0 : Fin 2) ∈ (reachableStep L g12 1).1 := by
      rw [reachableStep_fst_succ, Finset.mem_filter, reachableStep_snd_zero]
      exact ⟨Finset.mem_univ 0, Finset.not_disjoint_iff.mpr
        ⟨s₀, Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩⟩
    ext r; simp only [Finset.mem_univ, iff_true]
    fin_cases r
    · exact reachableStep_fst_mono_le L g12 (by omega) h0
    · rw [reachableStep_fst_succ L g12 1, Finset.mem_filter]
      refine ⟨Finset.mem_univ 1, Finset.not_disjoint_iff.mpr ⟨s₁, Finset.mem_insert_self _ _, ?_⟩⟩
      rw [reachableStep_snd_succ]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨0, h0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  have hg21_mem : g21 ∈ reachTuples Φ Λ 2 L 2 := by
    rw [reachTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun r ↦ by fin_cases r <;> first | exact hact2 | exact hact1, ?_⟩
    have h1 : (1 : Fin 2) ∈ (reachableStep L g21 1).1 := by
      rw [reachableStep_fst_succ, Finset.mem_filter, reachableStep_snd_zero]
      exact ⟨Finset.mem_univ 1, Finset.not_disjoint_iff.mpr
        ⟨s₀, Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩⟩
    ext r; simp only [Finset.mem_univ, iff_true]
    fin_cases r
    · rw [reachableStep_fst_succ L g21 1, Finset.mem_filter]
      refine ⟨Finset.mem_univ 0, Finset.not_disjoint_iff.mpr ⟨s₁, Finset.mem_insert_self _ _, ?_⟩⟩
      rw [reachableStep_snd_succ]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨1, h1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    · exact reachableStep_fst_mono_le L g21 (by omega) h1
  have hlhs_ge : (42 : ℝ) ≤ ((2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) *
      ∑ g ∈ reachTuples Φ Λ 2 L 2, ∏ a : Fin 2, ‖Φ (g a)‖ := by
    have hsub : {g11, g12, g21} ⊆ reachTuples Φ Λ 2 L 2 := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl <;> assumption
    have h11_12 : g11 ≠ g12 := fun h ↦ hne12 (congrFun h 1)
    have h11_21 : g11 ≠ g21 := fun h ↦ hne12 (congrFun h 0)
    have h12_21 : g12 ≠ g21 := fun h ↦ hne12 (congrFun h 0)
    have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun g ↦ ∏ a : Fin 2, ‖Φ (g a)‖)
      fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    rw [Finset.sum_insert (by simp [h11_12, h11_21]), Finset.sum_pair h12_21] at hsum_ge
    simp only [Fin.prod_univ_two] at hsum_ge
    change ‖Φ {s₀, s₁}‖ * ‖Φ {s₀, s₁}‖ +
        (‖Φ {s₀, s₁}‖ * ‖Φ {s₁, s₂}‖ + ‖Φ {s₁, s₂}‖ * ‖Φ {s₀, s₁}‖) ≤ _ at hsum_ge
    rw [hnorm1, hnorm2] at hsum_ge
    norm_num at hsum_ge ⊢
    linarith
  have hrhs_eq : ((2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) *
      (∑ i₁ ∈ L, ∑ Z₁ ∈ Λ.powerset with i₁ ∈ Z₁,
        ∑ i₂ ∈ L ∪ Z₁, ∑ Z₂ ∈ Λ.powerset with i₂ ∈ Z₂, ‖Φ Z₁‖ * ‖Φ Z₂‖) = 24 := by
    have hz1_s0 : ({s₀, s₁} : Finset (Site 1)) ∈ Λ.powerset.filter fun Z ↦ s₀ ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_insert_self _ _, by simp [Λ]⟩), Finset.mem_insert_self _ _⟩
    have hz1_s1 : ({s₀, s₁} : Finset (Site 1)) ∈ Λ.powerset.filter fun Z ↦ s₁ ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_insert_self _ _, by simp [Λ]⟩),
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hz2_s1 : ({s₁, s₂} : Finset (Site 1)) ∈ Λ.powerset.filter fun Z ↦ s₁ ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [Λ]⟩),
        Finset.mem_insert_self _ _⟩
    have hs0_only (Z : Finset (Site 1)) (hZ : Z ∈ Λ.powerset.filter fun Z ↦ s₀ ∈ Z)
        (hZne : Z ≠ {s₀, s₁}) : ‖Φ Z‖ = 0 := by
      have hs0Z := (Finset.mem_filter.mp hZ).2
      have hne2 : Z ≠ {s₁, s₂} := fun h ↦ by rw [h] at hs0Z; simp [hs01, hs02] at hs0Z
      rw [hnormZ, ite_eq_right hZne, ite_eq_right hne2]
    have hL_un : L ∪ ({s₀, s₁} : Finset (Site 1)) = {s₀, s₁} := by
      ext x; simp only [L, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
    have hs1_sum : ∑ Z₂ ∈ Λ.powerset with s₁ ∈ Z₂, ‖Φ {s₀, s₁}‖ * ‖Φ Z₂‖ = 11 := by
      rw [← Finset.sum_subset (s₁ := ({({s₀, s₁} : Finset (Site 1)), {s₁, s₂}}))
        (s₂ := Λ.powerset.filter fun Z ↦ s₁ ∈ Z)]
      · rw [Finset.sum_pair hne12, hnorm1, hnorm2]
        norm_num
      · intro Z hZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
        rcases hZ with rfl | rfl <;> assumption
      · intro Z _ hZnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hZnot
        rw [hnormZ Z, ite_eq_right hZnot.1, ite_eq_right hZnot.2, mul_zero]
    have hs0_sum : ∑ Z₂ ∈ Λ.powerset with s₀ ∈ Z₂, ‖Φ {s₀, s₁}‖ * ‖Φ Z₂‖ = 1 := by
      rw [Finset.sum_eq_single ({s₀, s₁} : Finset (Site 1))]
      · rw [hnorm1]; norm_num
      · intro Z₂ hZ₂ hZ₂ne; rw [hs0_only Z₂ hZ₂ hZ₂ne, mul_zero]
      · intro h; exact absurd hz1_s0 h
    have hinner : ∑ i₁ ∈ L, ∑ Z₁ ∈ Λ.powerset with i₁ ∈ Z₁,
        ∑ i₂ ∈ L ∪ Z₁, ∑ Z₂ ∈ Λ.powerset with i₂ ∈ Z₂, ‖Φ Z₁‖ * ‖Φ Z₂‖ = 12 := by
      dsimp only [L]
      rw [Finset.sum_singleton, Finset.sum_eq_single ({s₀, s₁} : Finset (Site 1))]
      · rw [hL_un, Finset.sum_pair hs01, hs0_sum, hs1_sum]
        norm_num
      · intro Z₁ hZ₁ hZ₁ne
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [hs0_only Z₁ hZ₁ hZ₁ne, zero_mul]
      · intro h; exact absurd hz1_s0 h
    rw [hinner]
    norm_num
  linarith

/-- **SSR sign-factor counterexample** (Step 4 of SM Section VI in `Thermal_area_main.tex`): at
`n = 1` (`n_A = 1, n_B = 0`) with `γ = 2`, `(-1)^(1^2) = -1` cancels `Pf[B] = -1` so the exact
radicand `(1/2 : ℝ) > 0`, whereas omitting `(-1)^{n^2}` in the intermediate equality yields a
strictly negative radicand `(-1/2 : ℝ) < 0`. -/
theorem l1286_missing_sign_counterexample :
    ∃ (Γ : Matrix (Fin (2 * (1 + 0))) (Fin (2 * (1 + 0))) ℂ),
      Γ = !![0, 2; -2, 0] ∧
      ∃ (hΓ : Γ.IsAlternating) (hB : (ssrB 1 0 Γ).IsAlternating)
        (hΓ' : (ssrGammaPrime 1 0 Γ).IsAlternating),
        0 < (((-1 : ℂ) ^ (1 ^ 2) * hB.pfaffian * hΓ'.pfaffian) / hΓ.pfaffian ^ 2).re ∧
        ((hB.pfaffian * hΓ'.pfaffian) / hΓ.pfaffian ^ 2).re < 0 := by
  let Γ : Matrix (Fin (2 * (1 + 0))) (Fin (2 * (1 + 0))) ℂ := !![0, 2; -2, 0]
  have hΓ : Γ.IsAlternating := Matrix.isAlternating_iff.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Γ], fun i ↦ by fin_cases i <;> simp [Γ]⟩
  obtain ⟨hB, hΓ', hsign, _, _⟩ := ssr_single_mode_pfaffian_identity 2
  have hpfΓ : hΓ.pfaffian = 2 := by rw [hΓ.pfaffian_one]; rfl
  have hpfB : hB.pfaffian = -1 := by
    have h1 := hsign
    rw [show (-1 : ℂ) ^ (1 ^ 2) = -1 by norm_num] at h1
    linear_combination -h1
  have hpfΓ' : hΓ'.pfaffian = 2 := by
    rw [hΓ'.pfaffian_one]
    have h_eq := ssrGammaPrime_single_mode 2
    dsimp only at h_eq
    have h01 := congrFun (congrFun h_eq 0) 1
    simpa using h01.trans
      (by simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  refine ⟨Γ, rfl, hΓ, hB, hΓ', ?_, ?_⟩
  · rw [hpfΓ, hpfB, hpfΓ']; norm_num
  · rw [hpfΓ, hpfB, hpfΓ']; norm_num

end Papers.arxiv_2404_04172
