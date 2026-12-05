module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Hideto Nakashima'], "An example of
   homogeneous cones whose basic relative invariant has maximal degree", arXiv:2405.09089 (v1),
   https://arxiv.org/abs/2405.09089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09089.RankThreeCone

/-!
# Rank-3 Homogeneous Cones with `d₃₂ = 0` and Their Dual Realizations

This module formalizes the explicit primal and dual rank-3 Ishi cone realizations for Case (4)
(`r = d₃₂ = 0`, `s = d₂₁ ≥ 1`, `n = d₃₁ ≥ 1`) in the proof of Proposition 4.5 of Hideto Nakashima
(arXiv:2405.09089v1, lines 1173–1217), proved under standard Lean axioms:

## Main declarations

- `image_dualCone_of_isometry`: transport of `dualCone` along an isometric linear cone equivalence.
- `rank3ZeroSystem`, `rank3ZeroParamEquiv`, `rank3ZeroParamEquiv_mem_cone_iff`: explicit rank-3
  Ishi system with block sizes `(s + n, 1, 1)` and structure constants `(0, s, n)`, together with
  its explicit cone positivity criterion `x₁₁ > 0`, `x₁₁ x₂₂ - ‖y‖² > 0`, `x₁₁ x₃₃ - ‖z‖² > 0`.
- `rank3ZeroCanonEquiv`, `rank3ZeroCanonEquiv_ambientInner`, `rank3ZeroCanonEquiv_mem_cone_iff`:
  canonical isometric cone equivalence for any rank-3 Ishi system with `d₃₂ = 0`, `d₂₁ > 0`,
  `d₃₁ > 0`.
- `rank3ZeroDualSystem`, `rank3ZeroDualParamEquiv`, `rank3ZeroDualParamEquiv_mem_cone_iff`,
  `dualCone_rank3ZeroSystem_eq`, `rank3ZeroDualIso`, `rank3ZeroDualIso_image_dualCone`: explicit
  block-reversed dual Ishi system with structure constants `(s, 0, n)`, positivity criterion
  `ξ₃₃ > 0`, `ξ₂₂ > 0`, `ξ₁₁ ξ₂₂ ξ₃₃ - ξ₂₂ ‖ζ‖² - ξ₃₃ ‖η‖² > 0`, and mutual duality.
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix

section Helpers

private lemma fin3_ind {motive : Fin 3 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (i : Fin 3) : motive i := by
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma fin1_eq {m : ℕ} (hm : m = 1) (a b : Fin m) : a = b := by
  subst hm
  exact Subsingleton.elim a b

/-- Transport of `dualCone` under an isometric linear isomorphism mapping `ΩV` onto `ΩW`. -/
theorem image_dualCone_of_isometry
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    {BV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {BW : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    {ΩV : Set V} {ΩW : Set W} (e : V ≃ₗ[ℝ] W)
    (hB : ∀ x y : V, BW (e x) (e y) = BV x y)
    (hΩ : ∀ x : V, e x ∈ ΩW ↔ x ∈ ΩV) :
    e '' dualCone BV ΩV = dualCone BW ΩW := by
  let h : V ≃ₜ W :=
    { toEquiv := e.toEquiv
      continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
  have himg : e '' ΩV = ΩW := by
    ext w
    exact ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ (hΩ x).mpr hx,
      fun hw ↦ ⟨e.symm w, (hΩ (e.symm w)).mp (by simpa using hw), e.apply_symm_apply w⟩⟩
  have hcl : closure ΩW = e '' closure ΩV := by
    rw [← himg]
    exact (h.image_closure ΩV).symm
  ext w
  rw [mem_dualCone_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩ w' hw' hw'0
    rw [hcl] at hw'
    obtain ⟨x, hx, rfl⟩ := hw'
    have hx0 : x ≠ 0 := fun h0 ↦ hw'0 (by simp [h0])
    rw [hB]
    exact mem_dualCone_iff.mp hy x hx hx0
  · intro hw
    refine ⟨e.symm w, mem_dualCone_iff.mpr fun x hx hx0 ↦ ?_, e.apply_symm_apply w⟩
    have hex : e x ∈ closure ΩW := by rw [hcl]; exact ⟨x, hx, rfl⟩
    have hex0 : e x ≠ 0 := fun h0 ↦ hx0 (e.injective (by simpa using h0))
    have hpos := hw (e x) hex hex0
    rw [← hB x (e.symm w), e.apply_symm_apply]
    exact hpos

end Helpers

/-! ### Section 1: Primal Realization `rank3ZeroSystem` (`r = 0`, `s, n ≥ 1`) -/

section PrimalZero

/-- Left block embedding `y ↦ [y | 0]` into `Matrix (Fin 1) (Fin (s + n)) ℝ`. -/
def zeroLeftMap (s n : ℕ) : (Fin s → ℝ) →ₗ[ℝ] Matrix (Fin 1) (Fin (s + n)) ℝ where
  toFun y := Matrix.of fun _ col ↦ Sum.elim y 0 (finSumFinEquiv.symm col)
  map_add' y₁ y₂ := by ext _ col; rcases h : finSumFinEquiv.symm col with j | k <;> simp [h]
  map_smul' c y := by ext _ col; rcases h : finSumFinEquiv.symm col with j | k <;> simp [h]

/-- Right block embedding `z ↦ [0 | z]` into `Matrix (Fin 1) (Fin (s + n)) ℝ`. -/
def zeroRightMap (s n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin 1) (Fin (s + n)) ℝ where
  toFun z := Matrix.of fun _ col ↦ Sum.elim 0 z (finSumFinEquiv.symm col)
  map_add' z₁ z₂ := by ext _ col; rcases h : finSumFinEquiv.symm col with j | k <;> simp [h]
  map_smul' c z := by ext _ col; rcases h : finSumFinEquiv.symm col with j | k <;> simp [h]

private lemma zeroLeftMap_injective (s n : ℕ) : Function.Injective (zeroLeftMap s n) := by
  intro y₁ y₂ h
  ext j
  have hpt := congrFun (congrFun h ⟨0, Nat.zero_lt_one⟩) (finSumFinEquiv (Sum.inl j))
  simpa [zeroLeftMap] using hpt

private lemma zeroRightMap_injective (s n : ℕ) : Function.Injective (zeroRightMap s n) := by
  intro z₁ z₂ h
  ext k
  have hpt := congrFun (congrFun h ⟨0, Nat.zero_lt_one⟩) (finSumFinEquiv (Sum.inr k))
  simpa [zeroRightMap] using hpt

/-- Block sizes `(s + n, 1, 1)` for `rank3ZeroSystem`. -/
@[reducible, expose] def rank3ZeroBlockSizes (s n : ℕ) (i : Fin 3) : ℕ :=
  if i.1 == 0 then s + n else 1

/-- Off-diagonal subspaces for `rank3ZeroSystem s n`: `(1, 0)` has dimension `s`, `(2, 0)` has
dimension `n`, and `(2, 1)` is `⊥` (`r = 0`). -/
@[expose] def rank3ZeroSpace (s n : ℕ) (k j : Fin 3) (_hjk : j < k) :
    Submodule ℝ (Matrix (Fin (rank3ZeroBlockSizes s n k)) (Fin (rank3ZeroBlockSizes s n j)) ℝ) :=
  match k, j with
  | ⟨1, _⟩, ⟨0, _⟩ => LinearMap.range (zeroLeftMap s n)
  | ⟨2, _⟩, ⟨0, _⟩ => LinearMap.range (zeroRightMap s n)
  | _, _ => ⊥

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- Explicit rank-3 Ishi system realizing `(d₃₂, d₂₁, d₃₁) = (0, s, n)` (`s, n ≥ 1`) in
Proposition 4.5 Case (4). -/
@[expose] def rank3ZeroSystem (s n : ℕ) (hs : 0 < s) (_hn : 0 < n) : IshiSystem 3 where
  n := rank3ZeroBlockSizes s n
  hn i := by rcases fin3_eq i with rfl | rfl | rfl <;> simp [rank3ZeroBlockSizes]; omega
  space := rank3ZeroSpace s n
  v1 := fun {i j k} hij hjk {X _} hX _ ↦ by
    rcases fin3_eq i with rfl | rfl | rfl <;>
      rcases fin3_eq j with rfl | rfl | rfl <;>
      rcases fin3_eq k with rfl | rfl | rfl <;>
      try exact absurd hij (by decide)
    all_goals try exact absurd hjk (by decide)
    have hX0 : X = 0 :=
      (@Submodule.mem_bot ℝ (Matrix (Fin 1) (Fin 1) ℝ) _ _ _ _).mp hX
    rw [hX0, Matrix.zero_mul]
    exact Submodule.zero_mem _
  v2 := fun {i j k} hij hjk {X Y} hX hY ↦ by
    rcases fin3_eq i with rfl | rfl | rfl <;>
      rcases fin3_eq j with rfl | rfl | rfl <;>
      rcases fin3_eq k with rfl | rfl | rfl <;>
      try exact absurd hij (by decide)
    all_goals try exact absurd hjk (by decide)
    obtain ⟨z, rfl⟩ := hX
    obtain ⟨y, rfl⟩ := hY
    change zeroRightMap s n z * (zeroLeftMap s n y)ᵀ ∈
      (⊥ : Submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ))
    rw [Submodule.mem_bot]
    ext a b
    rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp [zeroLeftMap, zeroRightMap]
  v3 := fun {j k} hjk {X} hX ↦ by
    rcases fin3_eq k with rfl | rfl | rfl <;>
      rcases fin3_eq j with rfl | rfl | rfl <;>
      try exact absurd hjk (by decide)
    · obtain ⟨y, rfl⟩ := hX
      refine ⟨∑ m, y m ^ 2, ?_⟩
      ext a b
      have ha : a = ⟨0, Nat.zero_lt_one⟩ := fin1_eq rfl a _
      have hb : b = ⟨0, Nat.zero_lt_one⟩ := fin1_eq rfl b _
      subst ha; subst hb
      change (zeroLeftMap s n y * (zeroLeftMap s n y)ᵀ)
          ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
        ((∑ m, y m ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
      rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp [zeroLeftMap, sq]
    · obtain ⟨z, rfl⟩ := hX
      refine ⟨∑ m, z m ^ 2, ?_⟩
      ext a b
      have ha : a = ⟨0, Nat.zero_lt_one⟩ := fin1_eq rfl a _
      have hb : b = ⟨0, Nat.zero_lt_one⟩ := fin1_eq rfl b _
      subst ha; subst hb
      change (zeroRightMap s n z * (zeroRightMap s n z)ᵀ)
          ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
        ((∑ m, z m ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
      rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp [zeroRightMap, sq]
    · have hX0 : X = 0 :=
        (@Submodule.mem_bot ℝ (Matrix (Fin 1) (Fin 1) ℝ) _ _ _ _).mp hX
      rw [hX0]
      exact ⟨0, by simp⟩

theorem rank3ZeroSystem_dim_21 (s n : ℕ) (hs : 0 < s) (hn : 0 < n) :
    (rank3ZeroSystem s n hs hn).dim 2 1 (by decide) = 0 := by
  rw [IshiSystem.dim_def]
  change Module.finrank ℝ (⊥ : Submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)) = 0
  exact finrank_bot ℝ _

theorem rank3ZeroSystem_dim_10 (s n : ℕ) (hs : 0 < s) (hn : 0 < n) :
    (rank3ZeroSystem s n hs hn).dim 1 0 (by decide) = s := by
  rw [IshiSystem.dim_def]
  change Module.finrank ℝ (LinearMap.range (zeroLeftMap s n)) = s
  rw [← (LinearEquiv.ofInjective (zeroLeftMap s n) (zeroLeftMap_injective s n)).finrank_eq]
  simp

theorem rank3ZeroSystem_dim_20 (s n : ℕ) (hs : 0 < s) (hn : 0 < n) :
    (rank3ZeroSystem s n hs hn).dim 2 0 (by decide) = n := by
  rw [IshiSystem.dim_def]
  change Module.finrank ℝ (LinearMap.range (zeroRightMap s n)) = n
  rw [← (LinearEquiv.ofInjective (zeroRightMap s n) (zeroRightMap_injective s n)).finrank_eq]
  simp

/-- `(rank3ZeroSystem s n hs hn).cone` is an irreducible homogeneous cone. -/
theorem isIrreducibleHomogeneousCone_rank3ZeroSystem (s n : ℕ) (hs : 0 < s) (hn : 0 < n) :
    IsIrreducibleHomogeneousCone (rank3ZeroSystem s n hs hn).cone := by
  let S₀ := rank3ZeroSystem s n hs hn
  have _ : Nonempty (Fin 3) := ⟨0⟩
  rw [S₀.isIrreducibleHomogeneousCone_iff_connected (by decide)]
  have hadj01 : S₀.blockGraph.Adj 0 1 := by
    rw [S₀.blockGraph_adj_of_lt (by decide : (0 : Fin 3) < 1)]
    simpa [S₀, rank3ZeroSystem_dim_10] using hs
  have hadj02 : S₀.blockGraph.Adj 0 2 := by
    rw [S₀.blockGraph_adj_of_lt (by decide : (0 : Fin 3) < 2)]
    simpa [S₀, rank3ZeroSystem_dim_20] using hn
  refine ⟨fun u v ↦ ?_⟩
  have h0u : S₀.blockGraph.Reachable 0 u := by
    cases u using fin3_ind
    · exact SimpleGraph.Reachable.refl 0
    · exact hadj01.reachable
    · exact hadj02.reachable
  have h0v : S₀.blockGraph.Reachable 0 v := by
    cases v using fin3_ind
    · exact SimpleGraph.Reachable.refl 0
    · exact hadj01.reachable
    · exact hadj02.reachable
  exact h0u.symm.trans h0v

/-- Coordinate equivalence `(x₁₁, x₂₂, x₃₃, y, z) ≃ₗ[ℝ]
    (rank3ZeroSystem s n hs hn).ambientSpace`. -/
noncomputable def rank3ZeroParamEquiv (s n : ℕ) (hs : 0 < s) (hn : 0 < n) :
    (ℝ × ℝ × ℝ × (Fin s → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ]
      (rank3ZeroSystem s n hs hn).ambientSpace :=
  let S₀ := rank3ZeroSystem s n hs hn
  let e10 : (Fin s → ℝ) ≃ₗ[ℝ] S₀.space 1 0 (by decide) :=
    LinearEquiv.ofInjective (zeroLeftMap s n) (zeroLeftMap_injective s n)
  let e20 : (Fin n → ℝ) ≃ₗ[ℝ] S₀.space 2 0 (by decide) :=
    LinearEquiv.ofInjective (zeroRightMap s n) (zeroRightMap_injective s n)
  { toFun := fun ⟨x₁₁, x₂₂, x₃₃, y, z⟩ ↦
      S₀.mkAmbient ![x₁₁, x₂₂, x₃₃] fun {k j} hjk ↦
        match k, j, hjk with
        | ⟨1, _⟩, ⟨0, _⟩, _ => e10 y
        | ⟨2, _⟩, ⟨0, _⟩, _ => e20 z
        | ⟨2, _⟩, ⟨1, _⟩, _ => 0
    invFun := fun X ↦
      (S₀.diagVal X 0, S₀.diagVal X 1, S₀.diagVal X 2,
        e10.symm (S₀.offBlock X (by decide : (0 : Fin 3) < 1)),
        e20.symm (S₀.offBlock X (by decide : (0 : Fin 3) < 2)))
    left_inv := fun ⟨x₁₁, x₂₂, x₃₃, y, z⟩ ↦ by
      simp only [IshiSystem.diagVal_mkAmbient, IshiSystem.offBlock_mkAmbient,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, LinearEquiv.symm_apply_apply]
    right_inv := fun X ↦ by
      apply S₀.ambientSpace_ext
      · intro i; cases i using fin3_ind <;> simp
      · intro k j hjk
        cases k using fin3_ind <;> cases j using fin3_ind <;>
          try exact absurd hjk (by decide)
        · rw [IshiSystem.offBlock_mkAmbient]; exact e10.apply_symm_apply _
        · rw [IshiSystem.offBlock_mkAmbient]; exact e20.apply_symm_apply _
        · rw [IshiSystem.offBlock_mkAmbient]
          apply Subtype.ext
          dsimp only [S₀]
          have hm : ((rank3ZeroSystem s n hs hn).offBlock X (by decide : (1 : Fin 3) < 2)).1 ∈
              (⊥ : Submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)) :=
            ((rank3ZeroSystem s n hs hn).offBlock X (by decide : (1 : Fin 3) < 2)).2
          exact ((@Submodule.mem_bot ℝ (Matrix (Fin 1) (Fin 1) ℝ) _ _ _ _).mp hm).symm
    map_add' := fun ⟨_, _, _, y₁, z₁⟩ ⟨_, _, _, y₂, z₂⟩ ↦ by
      apply S₀.ambientSpace_ext
      · intro i; cases i using fin3_ind <;> simp
      · intro k j hjk
        cases k using fin3_ind <;> cases j using fin3_ind <;>
          try exact absurd hjk (by decide)
        · simp only [IshiSystem.offBlock_add, IshiSystem.offBlock_mkAmbient]
          exact map_add e10 y₁ y₂
        · simp only [IshiSystem.offBlock_add, IshiSystem.offBlock_mkAmbient]
          exact map_add e20 z₁ z₂
        · simp only [IshiSystem.offBlock_add, IshiSystem.offBlock_mkAmbient, add_zero]
    map_smul' := fun c ⟨_, _, _, y, z⟩ ↦ by
      apply S₀.ambientSpace_ext
      · intro i; cases i using fin3_ind <;> simp
      · intro k j hjk
        cases k using fin3_ind <;> cases j using fin3_ind <;>
          try exact absurd hjk (by decide)
        · simp only [IshiSystem.offBlock_smul, IshiSystem.offBlock_mkAmbient, RingHom.id_apply]
          exact map_smul e10 c y
        · simp only [IshiSystem.offBlock_smul, IshiSystem.offBlock_mkAmbient, RingHom.id_apply]
          exact map_smul e20 c z
        · simp only [IshiSystem.offBlock_smul, IshiSystem.offBlock_mkAmbient, RingHom.id_apply,
            smul_zero] }

private lemma rank3Zero_blockInner_10 (s n : ℕ) (hs : 0 < s) (hn : 0 < n) (y₁ y₂ : Fin s → ℝ) :
    (rank3ZeroSystem s n hs hn).blockInner (by decide : (0 : Fin 3) < 1)
      ⟨zeroLeftMap s n y₁, ⟨y₁, rfl⟩⟩ ⟨zeroLeftMap s n y₂, ⟨y₂, rfl⟩⟩ = y₁ ⬝ᵥ y₂ := by
  rw [IshiSystem.blockInner_def]
  change (1 / 2 : ℝ) *
    ((zeroLeftMap s n y₁ * (zeroLeftMap s n y₂)ᵀ) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ +
      (zeroLeftMap s n y₂ * (zeroLeftMap s n y₁)ᵀ) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) =
    y₁ ⬝ᵥ y₂
  rw [Matrix.mul_apply, Matrix.mul_apply, ← finSumFinEquiv.sum_comp, ← finSumFinEquiv.sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [zeroLeftMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.transpose_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero, dotProduct]
  have hcomm : ∑ x : Fin s, y₂ x * y₁ x = ∑ x : Fin s, y₁ x * y₂ x :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [hcomm]
  ring

private lemma rank3Zero_blockInner_20 (s n : ℕ) (hs : 0 < s) (hn : 0 < n) (z₁ z₂ : Fin n → ℝ) :
    (rank3ZeroSystem s n hs hn).blockInner (by decide : (0 : Fin 3) < 2)
      ⟨zeroRightMap s n z₁, ⟨z₁, rfl⟩⟩ ⟨zeroRightMap s n z₂, ⟨z₂, rfl⟩⟩ = z₁ ⬝ᵥ z₂ := by
  rw [IshiSystem.blockInner_def]
  change (1 / 2 : ℝ) *
    ((zeroRightMap s n z₁ * (zeroRightMap s n z₂)ᵀ) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ +
      (zeroRightMap s n z₂ * (zeroRightMap s n z₁)ᵀ) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) =
    z₁ ⬝ᵥ z₂
  rw [Matrix.mul_apply, Matrix.mul_apply, ← finSumFinEquiv.sum_comp, ← finSumFinEquiv.sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [zeroRightMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.transpose_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, zero_add, dotProduct]
  have hcomm : ∑ x : Fin n, z₂ x * z₁ x = ∑ x : Fin n, z₁ x * z₂ x :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [hcomm]
  ring

private lemma sum_offDiag3_blockInner (S : IshiSystem 3) (X Y : S.ambientSpace) :
    ∑ p : IshiSystem.OffDiagIdx 3, S.blockInner p.2 (S.offBlock X p.2) (S.offBlock Y p.2) =
      S.blockInner (by decide : (0 : Fin 3) < 1) (S.offBlock X (by decide))
        (S.offBlock Y (by decide)) +
      S.blockInner (by decide : (0 : Fin 3) < 2) (S.offBlock X (by decide))
        (S.offBlock Y (by decide)) +
      S.blockInner (by decide : (1 : Fin 3) < 2) (S.offBlock X (by decide))
        (S.offBlock Y (by decide)) := by
  let s3 : Finset (IshiSystem.OffDiagIdx 3) :=
    {⟨(1, 0), by decide⟩, ⟨(2, 0), by decide⟩, ⟨(2, 1), by decide⟩}
  have hs3 : Finset.univ = s3 := by
    ext ⟨⟨k, j⟩, hjk⟩
    simp only [Finset.mem_univ, true_iff, s3, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq, Prod.mk.injEq]
    cases k using fin3_ind <;> cases j using fin3_ind <;>
      first | exact absurd hjk (by decide) | simp
  rw [hs3]; simp [s3, add_assoc]

/-- Explicit ambient inner product formula on `rank3ZeroSystem s n hs hn`. -/
theorem rank3ZeroSystem_ambientInner_apply (s n : ℕ) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (y η : Fin s → ℝ) (z ζ : Fin n → ℝ) :
    (rank3ZeroSystem s n hs hn).ambientInner
      (rank3ZeroParamEquiv s n hs hn (x₁₁, x₂₂, x₃₃, y, z))
      (rank3ZeroParamEquiv s n hs hn (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ)) =
    x₁₁ * ξ₁₁ + x₂₂ * ξ₂₂ + x₃₃ * ξ₃₃ + 2 * (y ⬝ᵥ η) + 2 * (z ⬝ᵥ ζ) := by
  let S₀ := rank3ZeroSystem s n hs hn
  let X := rank3ZeroParamEquiv s n hs hn (x₁₁, x₂₂, x₃₃, y, z)
  let Y := rank3ZeroParamEquiv s n hs hn (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ)
  rw [S₀.ambientInner_apply, Fin.sum_univ_three, sum_offDiag3_blockInner S₀ X Y]
  have hd0 : S₀.diagVal X 0 = x₁₁ := S₀.diagVal_mkAmbient _ _ 0
  have hd1 : S₀.diagVal X 1 = x₂₂ := S₀.diagVal_mkAmbient _ _ 1
  have hd2 : S₀.diagVal X 2 = x₃₃ := S₀.diagVal_mkAmbient _ _ 2
  have hd0' : S₀.diagVal Y 0 = ξ₁₁ := S₀.diagVal_mkAmbient _ _ 0
  have hd1' : S₀.diagVal Y 1 = ξ₂₂ := S₀.diagVal_mkAmbient _ _ 1
  have hd2' : S₀.diagVal Y 2 = ξ₃₃ := S₀.diagVal_mkAmbient _ _ 2
  have h10X : S₀.offBlock X (by decide : (0 : Fin 3) < 1) = ⟨zeroLeftMap s n y, ⟨y, rfl⟩⟩ :=
    S₀.offBlock_mkAmbient _ _ (by decide)
  have h10Y : S₀.offBlock Y (by decide : (0 : Fin 3) < 1) = ⟨zeroLeftMap s n η, ⟨η, rfl⟩⟩ :=
    S₀.offBlock_mkAmbient _ _ (by decide)
  have h20X : S₀.offBlock X (by decide : (0 : Fin 3) < 2) = ⟨zeroRightMap s n z, ⟨z, rfl⟩⟩ :=
    S₀.offBlock_mkAmbient _ _ (by decide)
  have h20Y : S₀.offBlock Y (by decide : (0 : Fin 3) < 2) = ⟨zeroRightMap s n ζ, ⟨ζ, rfl⟩⟩ :=
    S₀.offBlock_mkAmbient _ _ (by decide)
  have h21X : S₀.offBlock X (by decide : (1 : Fin 3) < 2) = 0 :=
    S₀.offBlock_mkAmbient _ _ (by decide)
  rw [hd0, hd1, hd2, hd0', hd1', hd2', h10X, h10Y, h20X, h20Y, h21X,
    S₀.blockInner_zero_left, rank3Zero_blockInner_10, rank3Zero_blockInner_20]
  ring

/-- Cone membership criterion for `rank3ZeroSystem s n hs hn`
    (matching `note_deg.tex:1207-1209`). -/
theorem rank3ZeroParamEquiv_mem_cone_iff (s n : ℕ) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ : ℝ) (y : Fin s → ℝ) (z : Fin n → ℝ) :
    rank3ZeroParamEquiv s n hs hn (x₁₁, x₂₂, x₃₃, y, z) ∈
      (rank3ZeroSystem s n hs hn).cone ↔
      0 < x₁₁ ∧ 0 < x₁₁ * x₂₂ - ∑ j, y j ^ 2 ∧ 0 < x₁₁ * x₃₃ - ∑ k, z k ^ 2 := by
  let S₀ := rank3ZeroSystem s n hs hn
  let X := rank3ZeroParamEquiv s n hs hn (x₁₁, x₂₂, x₃₃, y, z)
  rw [mem_cone_iff_rank3 S₀ X]
  have hd0 : S₀.diagVal X 0 = x₁₁ := S₀.diagVal_mkAmbient _ _ 0
  have hd1 : S₀.diagVal X 1 = x₂₂ := S₀.diagVal_mkAmbient _ _ 1
  have hd2 : S₀.diagVal X 2 = x₃₃ := S₀.diagVal_mkAmbient _ _ 2
  have h10 : S₀.offBlock X (by decide : (0 : Fin 3) < 1) = ⟨zeroLeftMap s n y, ⟨y, rfl⟩⟩ :=
    S₀.offBlock_mkAmbient _ _ (by decide)
  have h20 : S₀.offBlock X (by decide : (0 : Fin 3) < 2) = ⟨zeroRightMap s n z, ⟨z, rfl⟩⟩ :=
    S₀.offBlock_mkAmbient _ _ (by decide)
  have hbot : ∀ w : S₀.space 2 1 (by decide : (1 : Fin 3) < 2), w = 0 := fun w ↦ by
    apply Subtype.ext
    have hm : w.1 ∈ (⊥ : Submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)) := w.2
    exact (Submodule.mem_bot ℝ).mp hm
  rw [hd0, hd1, hd2, h10, h20, rank3Zero_blockInner_10, rank3Zero_blockInner_20]
  simp_rw [hbot]
  rw [S₀.blockInner_zero_left, sub_zero]
  simp only [dotProduct, ← sq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (mul_pos_iff_of_pos_left h2).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, mul_pos h2 h3⟩

/-- Canonical isometric isomorphism from any rank-3 Ishi system `S` with `d₃₂ = 0`, `d₂₁ > 0`,
`d₃₁ > 0` to `rank3ZeroSystem`. -/
noncomputable def rank3ZeroCanonEquiv (S : IshiSystem 3)
    (hr0 : S.dim 2 1 (by decide) = 0)
    (hs : 0 < S.dim 1 0 (by decide)) (hn : 0 < S.dim 2 0 (by decide)) :
    S.ambientSpace ≃ₗ[ℝ]
      (rank3ZeroSystem (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) hs hn).ambientSpace :=
  let eS : S.ambientSpace ≃ₗ[ℝ]
      (ℝ × ℝ × ℝ × (Fin (S.dim 1 0 (by decide)) → ℝ) × (Fin (S.dim 2 0 (by decide)) → ℝ)) :=
    { toFun := fun X ↦
        (S.diagVal X 0, S.diagVal X 1, S.diagVal X 2,
          (S.offBasis (by decide : (0 : Fin 3) < 1)).equivFun (S.offBlock X (by decide)),
          (S.offBasis (by decide : (0 : Fin 3) < 2)).equivFun (S.offBlock X (by decide)))
      invFun := fun ⟨x₁₁, x₂₂, x₃₃, y, z⟩ ↦
        S.mkAmbient ![x₁₁, x₂₂, x₃₃] fun {k j} hjk ↦
          match k, j, hjk with
          | ⟨1, _⟩, ⟨0, _⟩, _ => (S.offBasis (by decide : (0 : Fin 3) < 1)).equivFun.symm y
          | ⟨2, _⟩, ⟨0, _⟩, _ => (S.offBasis (by decide : (0 : Fin 3) < 2)).equivFun.symm z
          | ⟨2, _⟩, ⟨1, _⟩, _ => 0
      left_inv := fun X ↦ by
        have hbot : S.space 2 1 (by decide) = ⊥ :=
          Submodule.finrank_eq_zero.mp (S.dim_def 2 1 (by decide) ▸ hr0)
        apply S.ambientSpace_ext
        · intro i; cases i using fin3_ind <;> simp
        · intro k j hjk
          cases k using fin3_ind <;> cases j using fin3_ind <;>
            try exact absurd hjk (by decide)
          · simp
          · simp
          · rw [S.offBlock_mkAmbient]
            apply Subtype.ext
            let m : Matrix (Fin (S.n 2)) (Fin (S.n 1)) ℝ :=
              (S.offBlock X (by decide : (1 : Fin 3) < 2)).1
            have hmem : m ∈ (⊥ : Submodule ℝ _) :=
              Eq.mp (congrArg (m ∈ ·) hbot) (S.offBlock X (by decide : (1 : Fin 3) < 2)).2
            exact ((Submodule.mem_bot ℝ).mp hmem).symm
      right_inv := fun ⟨x₁₁, x₂₂, x₃₃, y, z⟩ ↦ by
        simp only [S.diagVal_mkAmbient, S.offBlock_mkAmbient, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          LinearEquiv.apply_symm_apply]
      map_add' := fun X Y ↦ by
        apply Prod.ext (by simp)
        apply Prod.ext (by simp)
        apply Prod.ext (by simp)
        apply Prod.ext (by simp [map_add]) (by simp [map_add])
      map_smul' := fun c X ↦ by
        apply Prod.ext (by simp)
        apply Prod.ext (by simp)
        apply Prod.ext (by simp)
        apply Prod.ext (by simp [map_smul]) (by simp [map_smul]) }
  eS.trans (rank3ZeroParamEquiv (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) hs hn)

theorem rank3ZeroCanonEquiv_ambientInner (S : IshiSystem 3)
    (hr0 : S.dim 2 1 (by decide) = 0)
    (hs : 0 < S.dim 1 0 (by decide)) (hn : 0 < S.dim 2 0 (by decide))
    (X Y : S.ambientSpace) :
    (rank3ZeroSystem (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) hs hn).ambientInner
      (rank3ZeroCanonEquiv S hr0 hs hn X) (rank3ZeroCanonEquiv S hr0 hs hn Y) =
      S.ambientInner X Y := by
  have hbot : S.space 2 1 (by decide) = ⊥ :=
    Submodule.finrank_eq_zero.mp (S.dim_def 2 1 (by decide) ▸ hr0)
  have h21X : S.offBlock X (by decide : (1 : Fin 3) < 2) = 0 := by
    apply Subtype.ext
    let m : Matrix (Fin (S.n 2)) (Fin (S.n 1)) ℝ := (S.offBlock X (by decide : (1 : Fin 3) < 2)).1
    have hm : m ∈ (⊥ : Submodule ℝ _) :=
      Eq.mp (congrArg (m ∈ ·) hbot) (S.offBlock X (by decide : (1 : Fin 3) < 2)).2
    exact (Submodule.mem_bot ℝ).mp hm
  dsimp only [rank3ZeroCanonEquiv, LinearEquiv.trans_apply]
  change (rank3ZeroSystem _ _ hs hn).ambientInner
    (rank3ZeroParamEquiv _ _ hs hn _) (rank3ZeroParamEquiv _ _ hs hn _) = S.ambientInner X Y
  rw [rank3ZeroSystem_ambientInner_apply, S.ambientInner_apply, Fin.sum_univ_three,
    sum_offDiag3_blockInner S X Y, h21X, S.blockInner_zero_left, add_zero,
    S.blockInner_eq_sum_repr (by decide : (0 : Fin 3) < 1),
    S.blockInner_eq_sum_repr (by decide : (0 : Fin 3) < 2)]
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    dotProduct, Module.Basis.equivFun_apply]
  ring

theorem rank3ZeroCanonEquiv_mem_cone_iff (S : IshiSystem 3)
    (hr0 : S.dim 2 1 (by decide) = 0)
    (hs : 0 < S.dim 1 0 (by decide)) (hn : 0 < S.dim 2 0 (by decide))
    (X : S.ambientSpace) :
    rank3ZeroCanonEquiv S hr0 hs hn X ∈
      (rank3ZeroSystem (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) hs hn).cone ↔
      X ∈ S.cone := by
  have hbot : S.space 2 1 (by decide) = ⊥ :=
    Submodule.finrank_eq_zero.mp (S.dim_def 2 1 (by decide) ▸ hr0)
  have hzero : ∀ w : S.space 2 1 (by decide), w = 0 := fun w ↦ by
    apply Subtype.ext
    let m : Matrix (Fin (S.n 2)) (Fin (S.n 1)) ℝ := w.1
    have hm : m ∈ (⊥ : Submodule ℝ _) := Eq.mp (congrArg (m ∈ ·) hbot) w.2
    exact (Submodule.mem_bot ℝ).mp hm
  dsimp only [rank3ZeroCanonEquiv, LinearEquiv.trans_apply]
  change rank3ZeroParamEquiv _ _ hs hn _ ∈ _ ↔ X ∈ S.cone
  rw [rank3ZeroParamEquiv_mem_cone_iff, mem_cone_iff_rank3 S X]
  simp_rw [hzero]
  rw [S.blockInner_zero_left, sub_zero,
    S.blockInner_self_eq_sum_repr_sq (by decide : (0 : Fin 3) < 1),
    S.blockInner_self_eq_sum_repr_sq (by decide : (0 : Fin 3) < 2)]
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Module.Basis.equivFun_apply]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, mul_pos h2 h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (mul_pos_iff_of_pos_left h2).mp h3⟩

end PrimalZero

/-! ### Section 2: Dual Realization `rank3ZeroDualSystem` and Mutual Duality -/

section DualZero

/-- Block sizes `(n, s, 1)` for `rank3ZeroDualSystem`. -/
@[reducible, expose] def rank3ZeroDualBlockSizes (s n : ℕ) (i : Fin 3) : ℕ :=
  if i.1 == 0 then n else if i.1 == 1 then s else 1

/-- Off-diagonal subspaces for `rank3ZeroDualSystem s n`: `(1, 0)` is `⊥` (`d*₂₁ = 0`), `(2, 0)` is
`⊤` (`d*₃₁ = n`), and `(2, 1)` is `⊤` (`d*₃₂ = s`). -/
@[expose] def rank3ZeroDualSpace (s n : ℕ) (k j : Fin 3) (_hjk : j < k) :
    Submodule ℝ
      (Matrix (Fin (rank3ZeroDualBlockSizes s n k)) (Fin (rank3ZeroDualBlockSizes s n j)) ℝ) :=
  match k, j with
  | ⟨1, _⟩, ⟨0, _⟩ => ⊥
  | _, _ => ⊤

/-- Block-reversed lower-triangular rank-3 Ishi system realizing `(d*₃₂, d*₂₁, d*₃₁) = (s, 0, n)`
for the dual cone in Proposition 4.5 Case (4). -/
@[expose] def rank3ZeroDualSystem (s n : ℕ) (hs : 0 < s) (hn : 0 < n) : IshiSystem 3 where
  n := rank3ZeroDualBlockSizes s n
  hn i := by fin_cases i <;> simp [rank3ZeroDualBlockSizes, hs, hn]
  space := rank3ZeroDualSpace s n
  v1 := fun {i j k} hij hjk {_ _} _ _ ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd hij (by decide) | exact absurd hjk (by decide) | exact Submodule.mem_top
  v2 := fun {i j k} hij hjk {_ _} _ _ ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd hij (by decide) | exact absurd hjk (by decide) | exact Submodule.mem_top
  v3 := fun {j k} hjk {X} hX ↦ by
    fin_cases k <;> fin_cases j <;>
      try exact absurd hjk (by decide)
    · rw [(Submodule.mem_bot ℝ).mp hX]
      exact ⟨0, by simp⟩
    · refine ⟨(X * Xᵀ) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩, ?_⟩
      ext a b; fin_cases a; fin_cases b; simp
    · refine ⟨(X * Xᵀ) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩, ?_⟩
      ext a b; fin_cases a; fin_cases b; simp

theorem rank3ZeroDualSystem_dim_21 (s n : ℕ) (hs : 0 < s) (hn : 0 < n) :
    (rank3ZeroDualSystem s n hs hn).dim 2 1 (by decide) = s := by
  rw [IshiSystem.dim_def]
  change Module.finrank ℝ (⊤ : Submodule ℝ (Matrix (Fin 1) (Fin s) ℝ)) = s
  rw [finrank_top, Module.finrank_matrix]; simp

theorem rank3ZeroDualSystem_dim_10 (s n : ℕ) (hs : 0 < s) (hn : 0 < n) :
    (rank3ZeroDualSystem s n hs hn).dim 1 0 (by decide) = 0 := by
  rw [IshiSystem.dim_def]
  change Module.finrank ℝ (⊥ : Submodule ℝ (Matrix (Fin s) (Fin n) ℝ)) = 0
  exact finrank_bot ℝ _

theorem rank3ZeroDualSystem_dim_20 (s n : ℕ) (hs : 0 < s) (hn : 0 < n) :
    (rank3ZeroDualSystem s n hs hn).dim 2 0 (by decide) = n := by
  rw [IshiSystem.dim_def]
  change Module.finrank ℝ (⊤ : Submodule ℝ (Matrix (Fin 1) (Fin n) ℝ)) = n
  rw [finrank_top, Module.finrank_matrix]; simp

/-- `(rank3ZeroDualSystem s n hs hn).cone` is an irreducible homogeneous cone. -/
theorem isIrreducibleHomogeneousCone_rank3ZeroDualSystem (s n : ℕ) (hs : 0 < s) (hn : 0 < n) :
    IsIrreducibleHomogeneousCone (rank3ZeroDualSystem s n hs hn).cone := by
  let S' := rank3ZeroDualSystem s n hs hn
  have _ : Nonempty (Fin 3) := ⟨0⟩
  rw [S'.isIrreducibleHomogeneousCone_iff_connected (by decide)]
  have hadj02 : S'.blockGraph.Adj 0 2 := by
    rw [S'.blockGraph_adj_of_lt (by decide : (0 : Fin 3) < 2)]
    simpa [S', rank3ZeroDualSystem_dim_20] using hn
  have hadj12 : S'.blockGraph.Adj 1 2 := by
    rw [S'.blockGraph_adj_of_lt (by decide : (1 : Fin 3) < 2)]
    simpa [S', rank3ZeroDualSystem_dim_21] using hs
  refine ⟨fun u v ↦ ?_⟩
  have hu2 : S'.blockGraph.Reachable u 2 := by
    cases u using fin3_ind
    · exact hadj02.reachable
    · exact hadj12.reachable
    · exact SimpleGraph.Reachable.refl 2
  have hv2 : S'.blockGraph.Reachable v 2 := by
    cases v using fin3_ind
    · exact hadj02.reachable
    · exact hadj12.reachable
    · exact SimpleGraph.Reachable.refl 2
  exact hu2.trans hv2.symm

/-- Coordinate equivalence `(ξ₁₁, ξ₂₂, ξ₃₃, η, ζ) ≃ₗ[ℝ]
(rank3ZeroDualSystem s n hs hn).ambientSpace` matching `note_deg.tex` lines 1194–1202. -/
noncomputable def rank3ZeroDualParamEquiv (s n : ℕ) (hs : 0 < s) (hn : 0 < n) :
    (ℝ × ℝ × ℝ × (Fin s → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ]
      (rank3ZeroDualSystem s n hs hn).ambientSpace :=
  let S' := rank3ZeroDualSystem s n hs hn
  { toFun := fun ⟨ξ₁₁, ξ₂₂, ξ₃₃, η, ζ⟩ ↦
      S'.mkAmbient ![ξ₃₃, ξ₂₂, ξ₁₁] fun {k j} hjk ↦
        match k, j, hjk with
        | ⟨1, _⟩, ⟨0, _⟩, _ => 0
        | ⟨2, _⟩, ⟨0, _⟩, _ =>
          ⟨Matrix.of fun _ c ↦ ζ c,
            (Submodule.mem_top : _ ∈ (⊤ : Submodule ℝ (Matrix (Fin 1) (Fin n) ℝ)))⟩
        | ⟨2, _⟩, ⟨1, _⟩, _ =>
          ⟨Matrix.of fun _ b ↦ η b,
            (Submodule.mem_top : _ ∈ (⊤ : Submodule ℝ (Matrix (Fin 1) (Fin s) ℝ)))⟩
    invFun := fun Ξ ↦
      (S'.diagVal Ξ 2, S'.diagVal Ξ 1, S'.diagVal Ξ 0,
        fun b ↦ (S'.offBlock Ξ (by decide : (1 : Fin 3) < 2)).1 ⟨0, zero_lt_one⟩ b,
        fun c ↦ (S'.offBlock Ξ (by decide : (0 : Fin 3) < 2)).1 ⟨0, zero_lt_one⟩ c)
    left_inv := fun ⟨ξ₁₁, ξ₂₂, ξ₃₃, η, ζ⟩ ↦ by
      simp only [IshiSystem.diagVal_mkAmbient, IshiSystem.offBlock_mkAmbient,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rfl
    right_inv := fun Ξ ↦ by
      apply S'.ambientSpace_ext
      · intro i; cases i using fin3_ind <;> simp
      · intro k j hjk
        cases k using fin3_ind <;> cases j using fin3_ind <;>
          try exact absurd hjk (by decide)
        · rw [IshiSystem.offBlock_mkAmbient]
          apply Subtype.ext
          dsimp only [S']
          have hm : ((rank3ZeroDualSystem s n hs hn).offBlock Ξ
              (by decide : (0 : Fin 3) < 1)).1 ∈
              (⊥ : Submodule ℝ (Matrix (Fin s) (Fin n) ℝ)) :=
            ((rank3ZeroDualSystem s n hs hn).offBlock Ξ (by decide : (0 : Fin 3) < 1)).2
          exact ((@Submodule.mem_bot ℝ (Matrix (Fin s) (Fin n) ℝ) _ _ _ _).mp hm).symm
        · rw [IshiSystem.offBlock_mkAmbient]
          apply Subtype.ext; ext a c
          have ha : a = ⟨0, zero_lt_one⟩ := fin1_eq rfl a _
          subst ha; rfl
        · rw [IshiSystem.offBlock_mkAmbient]
          apply Subtype.ext; ext a b
          have ha : a = ⟨0, zero_lt_one⟩ := fin1_eq rfl a _
          subst ha; rfl
    map_add' := fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ ↦ by
      apply S'.ambientSpace_ext
      · intro i; cases i using fin3_ind <;> simp
      · intro k j hjk
        cases k using fin3_ind <;> cases j using fin3_ind <;>
          try exact absurd hjk (by decide)
        · simp only [IshiSystem.offBlock_add, IshiSystem.offBlock_mkAmbient, add_zero]
        · simp only [IshiSystem.offBlock_add, IshiSystem.offBlock_mkAmbient]
          apply Subtype.ext; ext a c; rfl
        · simp only [IshiSystem.offBlock_add, IshiSystem.offBlock_mkAmbient]
          apply Subtype.ext; ext a b; rfl
    map_smul' := fun c ⟨_, _, _, _, _⟩ ↦ by
      apply S'.ambientSpace_ext
      · intro i; cases i using fin3_ind <;> simp
      · intro k j hjk
        cases k using fin3_ind <;> cases j using fin3_ind <;>
          try exact absurd hjk (by decide)
        · simp only [IshiSystem.offBlock_smul, IshiSystem.offBlock_mkAmbient, RingHom.id_apply,
            smul_zero]
        · simp only [IshiSystem.offBlock_smul, IshiSystem.offBlock_mkAmbient, RingHom.id_apply]
          apply Subtype.ext; ext a q; rfl
        · simp only [IshiSystem.offBlock_smul, IshiSystem.offBlock_mkAmbient, RingHom.id_apply]
          apply Subtype.ext; ext a q; rfl }

/-- Cone membership criterion for `rank3ZeroDualSystem s n hs hn`
(matching `note_deg.tex:1213-1215`). -/
theorem rank3ZeroDualParamEquiv_mem_cone_iff (s n : ℕ) (hs : 0 < s) (hn : 0 < n)
    (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (η : Fin s → ℝ) (ζ : Fin n → ℝ) :
    rank3ZeroDualParamEquiv s n hs hn (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ) ∈
      (rank3ZeroDualSystem s n hs hn).cone ↔
      0 < ξ₃₃ ∧ 0 < ξ₂₂ ∧
        0 < ξ₁₁ * ξ₂₂ * ξ₃₃ - ξ₂₂ * (∑ k, ζ k ^ 2) - ξ₃₃ * (∑ j, η j ^ 2) := by
  let S' := rank3ZeroDualSystem s n hs hn
  let Ξ := rank3ZeroDualParamEquiv s n hs hn (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ)
  rw [mem_cone_iff_rank3 S' Ξ]
  have hd0 : S'.diagVal Ξ 0 = ξ₃₃ := S'.diagVal_mkAmbient _ _ 0
  have hd1 : S'.diagVal Ξ 1 = ξ₂₂ := S'.diagVal_mkAmbient _ _ 1
  have hd2 : S'.diagVal Ξ 2 = ξ₁₁ := S'.diagVal_mkAmbient _ _ 2
  have h10 : S'.offBlock Ξ (by decide : (0 : Fin 3) < 1) = 0 := S'.offBlock_mkAmbient _ _ _
  have h20 : S'.blockInner (by decide : (0 : Fin 3) < 2)
      (S'.offBlock Ξ (by decide)) (S'.offBlock Ξ (by decide)) = ∑ k, ζ k ^ 2 := by
    rw [S'.blockInner_self_eq_sum_sq (by decide)]
    have hcoe : (S'.offBlock Ξ (by decide : (0 : Fin 3) < 2)).1 = Matrix.of fun _ c ↦ ζ c :=
      congrArg Subtype.val (S'.offBlock_mkAmbient _ _ (by decide : (0 : Fin 3) < 2))
    rw [hcoe]
    change (∑ a : Fin 1, ∑ c : Fin n, ((Matrix.of fun _ c ↦ ζ c) a c) ^ 2) / (1 : ℕ) = _
    simp
  have hB0 : (⟨(S'.offBlock Ξ (by decide : (0 : Fin 3) < 2)).1 *
        (S'.offBlock Ξ (by decide : (0 : Fin 3) < 1)).1ᵀ,
      S'.v2 (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)
        (S'.offBlock Ξ (by decide : (0 : Fin 3) < 2)).2
        (S'.offBlock Ξ (by decide : (0 : Fin 3) < 1)).2⟩ :
      S'.space 2 1 (by decide)) = 0 := by
    apply Subtype.ext
    change (S'.offBlock Ξ (by decide : (0 : Fin 3) < 2)).1 *
      (S'.offBlock Ξ (by decide : (0 : Fin 3) < 1)).1ᵀ = 0
    rw [h10, Submodule.coe_zero, Matrix.transpose_zero, Matrix.mul_zero]
  have h21 : S'.blockInner (by decide : (1 : Fin 3) < 2)
      (ξ₃₃ • S'.offBlock Ξ (by decide)) (ξ₃₃ • S'.offBlock Ξ (by decide)) =
      ξ₃₃ ^ 2 * ∑ j, η j ^ 2 := by
    rw [S'.blockInner_smul_left, S'.blockInner_smul_right,
      S'.blockInner_self_eq_sum_sq (by decide)]
    have hcoe : (S'.offBlock Ξ (by decide : (1 : Fin 3) < 2)).1 = Matrix.of fun _ b ↦ η b :=
      congrArg Subtype.val (S'.offBlock_mkAmbient _ _ (by decide : (1 : Fin 3) < 2))
    rw [hcoe]
    change ξ₃₃ * (ξ₃₃ *
      ((∑ a : Fin 1, ∑ b : Fin s, ((Matrix.of fun _ b ↦ η b) a b) ^ 2) / (1 : ℕ))) = _
    simp only [Matrix.of_apply, Fin.sum_univ_one, Nat.cast_one, div_one]
    ring
  rw [hB0, sub_zero, hd0, hd1, hd2, h10, S'.blockInner_zero_left, sub_zero, h20, h21]
  have hid : ξ₃₃ * ξ₂₂ * (ξ₃₃ * ξ₁₁ - ∑ k, ζ k ^ 2) - ξ₃₃ ^ 2 * ∑ j, η j ^ 2 =
      ξ₃₃ * (ξ₁₁ * ξ₂₂ * ξ₃₃ - ξ₂₂ * (∑ k, ζ k ^ 2) - ξ₃₃ * (∑ j, η j ^ 2)) := by ring
  rw [hid]
  constructor
  · rintro ⟨h33, h32, hprod⟩
    exact ⟨h33, (mul_pos_iff_of_pos_left h33).mp h32, (mul_pos_iff_of_pos_left h33).mp hprod⟩
  · rintro ⟨h33, h22, hcub⟩
    exact ⟨h33, mul_pos h33 h22, mul_pos h33 hcub⟩

private lemma mem_closure_rank3ZeroSystem (s n : ℕ) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ : ℝ) (y : Fin s → ℝ) (z : Fin n → ℝ)
    (hpert : ∀ δ : ℝ, 0 < δ →
      0 < x₁₁ + δ ∧ 0 < (x₁₁ + δ) * (x₂₂ + δ) - ∑ j, y j ^ 2 ∧
        0 < (x₁₁ + δ) * (x₃₃ + δ) - ∑ k, z k ^ 2) :
    rank3ZeroParamEquiv s n hs hn (x₁₁, x₂₂, x₃₃, y, z) ∈
      closure (rank3ZeroSystem s n hs hn).cone := by
  let E := rank3ZeroParamEquiv s n hs hn
  let φ : ℝ → (rank3ZeroSystem s n hs hn).ambientSpace :=
    fun δ ↦ E (x₁₁, x₂₂, x₃₃, y, z) + δ • E (1, 1, 1, 0, 0)
  have hcont : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
  have h0cl : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have himg : φ 0 ∈ closure (φ '' Set.Ioi (0 : ℝ)) :=
    image_closure_subset_closure_image hcont ⟨0, h0cl, rfl⟩
  have hsub : φ '' Set.Ioi (0 : ℝ) ⊆ (rank3ZeroSystem s n hs hn).cone := by
    rintro _ ⟨δ, hδ, rfl⟩
    have hlin : φ δ = E (x₁₁ + δ, x₂₂ + δ, x₃₃ + δ, y, z) := by
      dsimp only [φ]
      rw [← map_smul, ← map_add]
      congr 1
      simp
    rw [hlin, rank3ZeroParamEquiv_mem_cone_iff]
    exact hpert δ hδ
  simpa [φ] using closure_mono hsub himg

private lemma rank3Zero_coupling_pos (s n : ℕ) (hs : 0 < s) (hn : 0 < n)
    {Y : (rank3ZeroSystem s n hs hn).ambientSpace}
    {a₁ a₂ a₃ : ℝ} {ya : Fin s → ℝ} {za : Fin n → ℝ}
    (hY : Y ∈ (rank3ZeroSystem s n hs hn).cone)
    (ha33 : 0 < a₃) (ha22 : 0 < a₂)
    (hacub : 0 < a₁ * a₂ * a₃ - a₂ * (∑ k, za k ^ 2) - a₃ * (∑ j, ya j ^ 2)) :
    0 < (rank3ZeroSystem s n hs hn).ambientInner Y
      (rank3ZeroParamEquiv s n hs hn (a₁, a₂, a₃, ya, za)) := by
  obtain ⟨⟨x₁₁, x₂₂, x₃₃, y, z⟩, rfl⟩ := (rank3ZeroParamEquiv s n hs hn).surjective Y
  obtain ⟨hx11, hxy, hxz⟩ := (rank3ZeroParamEquiv_mem_cone_iff s n hs hn _ _ _ _ _).mp hY
  rw [rank3ZeroSystem_ambientInner_apply]
  have hid :
      x₁₁ * a₁ + x₂₂ * a₂ + x₃₃ * a₃ + 2 * (y ⬝ᵥ ya) + 2 * (z ⬝ᵥ za) =
      x₁₁ * ((a₁ * a₂ * a₃ - a₂ * (∑ k, za k ^ 2) - a₃ * (∑ j, ya j ^ 2)) / (a₂ * a₃)) +
      ((x₁₁ * x₂₂ - ∑ j, y j ^ 2) / x₁₁) * a₂ +
      ((x₁₁ * x₃₃ - ∑ k, z k ^ 2) / x₁₁) * a₃ +
      x₁₁ * a₂ * (∑ j, (a₂⁻¹ * ya j + x₁₁⁻¹ * y j) ^ 2) +
      x₁₁ * a₃ * (∑ k, (a₃⁻¹ * za k + x₁₁⁻¹ * z k) ^ 2) := by
    have hy_sq : ∑ j, (a₂⁻¹ * ya j + x₁₁⁻¹ * y j) ^ 2 =
        a₂⁻¹ ^ 2 * (∑ j, ya j ^ 2) + 2 * (a₂⁻¹ * x₁₁⁻¹) * (y ⬝ᵥ ya) +
          x₁₁⁻¹ ^ 2 * (∑ j, y j ^ 2) := by
      simp only [dotProduct, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hz_sq : ∑ k, (a₃⁻¹ * za k + x₁₁⁻¹ * z k) ^ 2 =
        a₃⁻¹ ^ 2 * (∑ k, za k ^ 2) + 2 * (a₃⁻¹ * x₁₁⁻¹) * (z ⬝ᵥ za) +
          x₁₁⁻¹ ^ 2 * (∑ k, z k ^ 2) := by
      simp only [dotProduct, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hy_sq, hz_sq]
    field_simp [hx11.ne', ha22.ne', ha33.ne']
    ring
  rw [hid]
  have h1 : 0 < x₁₁ * ((a₁ * a₂ * a₃ - a₂ * (∑ k, za k ^ 2) - a₃ * (∑ j, ya j ^ 2)) /
      (a₂ * a₃)) := mul_pos hx11 (div_pos hacub (mul_pos ha22 ha33))
  have h2 : 0 < ((x₁₁ * x₂₂ - ∑ j, y j ^ 2) / x₁₁) * a₂ := mul_pos (div_pos hxy hx11) ha22
  have h3 : 0 < ((x₁₁ * x₃₃ - ∑ k, z k ^ 2) / x₁₁) * a₃ := mul_pos (div_pos hxz hx11) ha33
  have h4 : 0 ≤ x₁₁ * a₂ * (∑ j, (a₂⁻¹ * ya j + x₁₁⁻¹ * y j) ^ 2) :=
    mul_nonneg (mul_nonneg hx11.le ha22.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h5 : 0 ≤ x₁₁ * a₃ * (∑ k, (a₃⁻¹ * za k + x₁₁⁻¹ * z k) ^ 2) :=
    mul_nonneg (mul_nonneg hx11.le ha33.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Mutual duality between `rank3ZeroSystem` and `rank3ZeroDualSystem`. -/
theorem dualCone_rank3ZeroSystem_eq (s n : ℕ) (hs : 0 < s) (hn : 0 < n) :
    ((rank3ZeroParamEquiv s n hs hn).symm.trans (rank3ZeroDualParamEquiv s n hs hn)) ''
      dualCone (rank3ZeroSystem s n hs hn).ambientInner (rank3ZeroSystem s n hs hn).cone =
      (rank3ZeroDualSystem s n hs hn).cone := by
  let S₀ := rank3ZeroSystem s n hs hn
  let E := rank3ZeroParamEquiv s n hs hn
  let E' := rank3ZeroDualParamEquiv s n hs hn
  let φ := E.symm.trans E'
  ext Ξ
  obtain ⟨⟨ξ₁₁, ξ₂₂, ξ₃₃, η, ζ⟩, rfl⟩ := E'.surjective Ξ
  have himg : E' (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ) ∈ φ '' dualCone S₀.ambientInner S₀.cone ↔
      E (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ) ∈ dualCone S₀.ambientInner S₀.cone := by
    constructor
    · rintro ⟨Y, hY, hEq⟩
      have hY' : Y = E (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ) := by
        apply φ.injective
        simpa [φ] using hEq
      rwa [← hY']
    · intro hY
      exact ⟨E (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ), hY, by simp [φ]⟩
  rw [himg, rank3ZeroDualParamEquiv_mem_cone_iff, mem_dualCone_iff]
  constructor
  · intro hdual
    have hξ22 : 0 < ξ₂₂ := by
      let X₁ := E (0, 1, 0, 0, 0)
      have hcl : X₁ ∈ closure S₀.cone := mem_closure_rank3ZeroSystem s n hs hn 0 1 0 0 0
        fun δ hδ ↦ ⟨by linarith, by simp; nlinarith, by simp; nlinarith⟩
      have hne : X₁ ≠ 0 := fun h0 ↦ by
        have := congrArg E.symm h0; simp [X₁] at this
      have hpos := hdual X₁ hcl hne
      rw [rank3ZeroSystem_ambientInner_apply] at hpos
      simpa using hpos
    have hξ33 : 0 < ξ₃₃ := by
      let X₂ := E (0, 0, 1, 0, 0)
      have hcl : X₂ ∈ closure S₀.cone := mem_closure_rank3ZeroSystem s n hs hn 0 0 1 0 0
        fun δ hδ ↦ ⟨by linarith, by simp; nlinarith, by simp; nlinarith⟩
      have hne : X₂ ≠ 0 := fun h0 ↦ by
        have := congrArg E.symm h0; simp [X₂] at this
      have hpos := hdual X₂ hcl hne
      rw [rank3ZeroSystem_ambientInner_apply] at hpos
      simpa using hpos
    refine ⟨hξ33, hξ22, ?_⟩
    let y₀ : Fin s → ℝ := -(ξ₂₂⁻¹ • η)
    let z₀ : Fin n → ℝ := -(ξ₃₃⁻¹ • ζ)
    let a₂ : ℝ := ∑ j, y₀ j ^ 2
    let a₃ : ℝ := ∑ k, z₀ k ^ 2
    let X₃ := E (1, a₂, a₃, y₀, z₀)
    have ha₂_nn : 0 ≤ a₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have ha₃_nn : 0 ≤ a₃ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcl : X₃ ∈ closure S₀.cone := mem_closure_rank3ZeroSystem s n hs hn 1 a₂ a₃ y₀ z₀
      fun δ hδ ↦ ⟨by linarith, by dsimp only [a₂]; nlinarith, by dsimp only [a₃]; nlinarith⟩
    have hne : X₃ ≠ 0 := fun h0 ↦ by
      have := congrArg E.symm h0; simp [X₃] at this
    have hpos := hdual X₃ hcl hne
    rw [rank3ZeroSystem_ambientInner_apply] at hpos
    have hy_eq : a₂ * ξ₂₂ + 2 * (y₀ ⬝ᵥ η) = -(ξ₂₂⁻¹ * ∑ j, η j ^ 2) := by
      have h1 : a₂ = ξ₂₂⁻¹ ^ 2 * ∑ j, η j ^ 2 := by
        dsimp only [a₂, y₀]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      have h2 : y₀ ⬝ᵥ η = -(ξ₂₂⁻¹ * ∑ j, η j ^ 2) := by
        dsimp only [y₀]
        simp only [dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2]; field_simp [hξ22.ne']; ring
    have hz_eq : a₃ * ξ₃₃ + 2 * (z₀ ⬝ᵥ ζ) = -(ξ₃₃⁻¹ * ∑ k, ζ k ^ 2) := by
      have h1 : a₃ = ξ₃₃⁻¹ ^ 2 * ∑ k, ζ k ^ 2 := by
        dsimp only [a₃, z₀]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      have h2 : z₀ ⬝ᵥ ζ = -(ξ₃₃⁻¹ * ∑ k, ζ k ^ 2) := by
        dsimp only [z₀]
        simp only [dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, h2]; field_simp [hξ33.ne']; ring
    have hlin : 0 < ξ₁₁ - ξ₂₂⁻¹ * (∑ j, η j ^ 2) - ξ₃₃⁻¹ * (∑ k, ζ k ^ 2) := by linarith
    have hprod := mul_pos (mul_pos hξ22 hξ33) hlin
    have hrew : ξ₂₂ * ξ₃₃ * (ξ₁₁ - ξ₂₂⁻¹ * (∑ j, η j ^ 2) - ξ₃₃⁻¹ * (∑ k, ζ k ^ 2)) =
        ξ₁₁ * ξ₂₂ * ξ₃₃ - ξ₂₂ * (∑ k, ζ k ^ 2) - ξ₃₃ * (∑ j, η j ^ 2) := by
      field_simp [hξ22.ne', hξ33.ne']; ring
    rwa [hrew] at hprod
  · rintro ⟨hξ33, hξ22, hcub⟩ X hX hX0
    have hopen : IsOpen (rank3ZeroDualSystem s n hs hn).cone :=
      (rank3ZeroDualSystem s n hs hn).isOpen_cone
    let dX' := φ X
    have hcont' : Continuous (fun t : ℝ ↦ E' (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ) - t • dX') :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hmem0 : (0 : ℝ) ∈ (fun t : ℝ ↦ E' (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ) - t • dX') ⁻¹'
        (rank3ZeroDualSystem s n hs hn).cone := by
      simpa using (rank3ZeroDualParamEquiv_mem_cone_iff s n hs hn _ _ _ _ _).mpr
        ⟨hξ33, hξ22, hcub⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen.preimage hcont') 0 hmem0
    have hshift : E' (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ) - (ε / 2) • dX' ∈
        (rank3ZeroDualSystem s n hs hn).cone :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    let Ξ_shift := φ.symm (E' (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ) - (ε / 2) • dX')
    have hΞ_eq : Ξ_shift = E (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ) - (ε / 2) • X := by
      dsimp only [Ξ_shift, dX']
      rw [map_sub, map_smul, φ.symm_apply_apply]
      congr 1; simp [φ]
    have hcl_nn : 0 ≤ S₀.ambientInner X Ξ_shift := by
      have hcontL : Continuous (fun Y ↦ S₀.ambientInner Y Ξ_shift) :=
        (S₀.ambientInner.flip Ξ_shift).continuous_of_finiteDimensional
      refine closure_minimal (fun Y hY ↦ ?_) (isClosed_le continuous_const hcontL) hX
      obtain ⟨⟨a₁, a₂, a₃, ya, za⟩, hEqShift⟩ := E'.surjective
        (E' (ξ₁₁, ξ₂₂, ξ₃₃, η, ζ) - (ε / 2) • dX')
      have hmem' : E' (a₁, a₂, a₃, ya, za) ∈ (rank3ZeroDualSystem s n hs hn).cone := by
        rwa [hEqShift]
      obtain ⟨ha33, ha22, hacub⟩ :=
        (rank3ZeroDualParamEquiv_mem_cone_iff s n hs hn _ _ _ _ _).mp hmem'
      have hΞ_eq' : Ξ_shift = E (a₁, a₂, a₃, ya, za) := by
        dsimp only [Ξ_shift]; rw [← hEqShift]; simp [φ]
      rw [hΞ_eq']
      exact (rank3Zero_coupling_pos s n hs hn hY ha33 ha22 hacub).le
    rw [hΞ_eq, map_sub, map_smul, smul_eq_mul] at hcl_nn
    have hB := isInnerProductBilin_iff.mp S₀.isInnerProductBilin_ambientInner
    have hXX : 0 < S₀.ambientInner X X :=
      lt_of_le_of_ne (hB.2.1 X) (Ne.symm fun h0 ↦ hX0 (hB.2.2 X h0))
    have hpos' : 0 < (ε / 2) * S₀.ambientInner X X := mul_pos (half_pos hε) hXX
    linarith

/-- Linear equivalence mapping `dualCone S.ambientInner S.cone` onto
`(rank3ZeroDualSystem s n hs hn).cone` for any `S : IshiSystem 3` with `d₃₂ = 0`. -/
noncomputable def rank3ZeroDualIso (S : IshiSystem 3)
    (hr0 : S.dim 2 1 (by decide) = 0)
    (hs : 0 < S.dim 1 0 (by decide)) (hn : 0 < S.dim 2 0 (by decide)) :
    S.ambientSpace ≃ₗ[ℝ]
      (rank3ZeroDualSystem (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) hs hn).ambientSpace :=
  ((rank3ZeroCanonEquiv S hr0 hs hn).trans
    (rank3ZeroParamEquiv (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) hs hn).symm).trans
    (rank3ZeroDualParamEquiv (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) hs hn)

theorem rank3ZeroDualIso_image_dualCone (S : IshiSystem 3)
    (hr0 : S.dim 2 1 (by decide) = 0)
    (hs : 0 < S.dim 1 0 (by decide)) (hn : 0 < S.dim 2 0 (by decide)) :
    rank3ZeroDualIso S hr0 hs hn '' dualCone S.ambientInner S.cone =
      (rank3ZeroDualSystem (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) hs hn).cone := by
  have h1 := image_dualCone_of_isometry (rank3ZeroCanonEquiv S hr0 hs hn)
    (rank3ZeroCanonEquiv_ambientInner S hr0 hs hn) (rank3ZeroCanonEquiv_mem_cone_iff S hr0 hs hn)
  have h2 := dualCone_rank3ZeroSystem_eq (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) hs hn
  have hcoe : (rank3ZeroDualIso S hr0 hs hn : S.ambientSpace → _) =
      ((rank3ZeroParamEquiv (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) hs hn).symm.trans
        (rank3ZeroDualParamEquiv (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) hs hn)) ∘
        (rank3ZeroCanonEquiv S hr0 hs hn) := rfl
  rw [hcoe, Set.image_comp, h1, h2]

end DualZero

end Papers.arxiv_2405_09089
