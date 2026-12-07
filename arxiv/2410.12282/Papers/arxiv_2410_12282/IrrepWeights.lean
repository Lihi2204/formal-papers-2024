module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shripad Garge, Uday Bhaskar Sharma, "A
   Frobenius-Type Formula for Compact Lie Groups", arXiv:2410.12282,
   https://arxiv.org/abs/2410.12282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12282.TorusWeights

import Papers.arxiv_2410_12282.TorusConjugationBounds
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Classification
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Torus.Exhaustion
import TauCeti.RepresentationTheory.Compact.Character.Basis

/-!
# Weight-Bounded Irreducible Balls and Non-Abelian Asymptotics

Finiteness and exhaustion of the weight-bounded irreducible character sets `irrepTorusBall` (`ℓ^∞`)
and `irrepTorusL1Ball` (`ℓ¹`) for `Irr(G)_n`, compatibility with `torusIrrepBallOn` /
`torusIrrepL1BallOn` when `T = ⊤` (abelian case), divergence `|Irr(G)_n| → ∞` for nontrivial
connected compact Lie groups, and the vanishing limit of normalized Frobenius character sums for
connected compact nonabelian Lie groups and `SU(2)`.

## Main declarations

* `Papers.arxiv_2410_12282.finite_setOf_hasBoundedTorusWeights`,
  `Papers.arxiv_2410_12282.finite_setOf_hasBoundedTorusWeightSum`: finiteness of the set of
  unitary irreducible equivalence classes with `ℓ^∞` / `ℓ¹` torus weights bounded by `n`.
* `Papers.arxiv_2410_12282.irrepTorusBall`, `Papers.arxiv_2410_12282.irrepTorusL1Ball`:
  finite subsets `Irr(G)_n` of `IrrepClass ℂ G` cut out by `ℓ^∞` and `ℓ¹` torus weight bounds.
* `Papers.arxiv_2410_12282.irrepTorusBall_eq_torusIrrepBallOn_of_top`,
  `Papers.arxiv_2410_12282.irrepTorusL1Ball_eq_torusIrrepL1BallOn_of_top`: agreement with
  `torusIrrepBallOn eG n` and `torusIrrepL1BallOn eG n` when `e` extends to
  `eG : G ≃ₜ* CompactTorus r`.
* `Papers.arxiv_2410_12282.tendsto_card_irrepTorusBall_atTop`,
  `Papers.arxiv_2410_12282.tendsto_card_irrepTorusL1Ball_atTop`: divergence `|Irr(G)_n| → ∞`
  as `n → ∞` for nontrivial connected compact Lie groups.
* `Papers.arxiv_2410_12282.tendsto_frobeniusCharSum_connected_nonabelian_lie_of_tendsto_card`,
  `Papers.arxiv_2410_12282.tendsto_frobeniusCharSum_connected_nonabelian_lie`,
  `Papers.arxiv_2410_12282.tendsto_frobeniusCharSum_connected_nonabelian_lie_l1`: vanishing of
  `|Irr(G)_n|^{-(d - r + 1)} ∑_{χ ∈ Irr(G)_n} χ(g) / χ(1)` as `n → ∞` for connected compact
  nonabelian Lie groups.
* `Papers.arxiv_2410_12282.tendsto_frobeniusCharSum_su2`: concrete `SU(2)` case with exponent
  `3 = 3 - 1 + 1`.

## Source correspondence

* `main.tex` (`arXiv:2410.12282v1`):
  * Section 3 (`lines 279–285`): `irrepTorusBall`, `irrepTorusL1Ball`,
    `tendsto_frobeniusCharSum_su2`.
  * Section 3, Theorem 3.6 (`lines 287–305`): `finite_setOf_hasBoundedTorusWeights`,
    `finite_setOf_hasBoundedTorusWeightSum`, `tendsto_card_irrepTorusBall_atTop`,
    `tendsto_card_irrepTorusL1Ball_atTop`,
    `tendsto_frobeniusCharSum_connected_nonabelian_lie_of_tendsto_card`,
    `tendsto_frobeniusCharSum_connected_nonabelian_lie`,
    `tendsto_frobeniusCharSum_connected_nonabelian_lie_l1`.

-/

public section

namespace Papers.arxiv_2410_12282

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

section IrrepTorusBallAndAsymptotics

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- In a connected compact smooth real Lie group `G` with maximal torus `T` and torus coordinates
`e : T ≃ₜ* CompactTorus r`, there are only finitely many unitary irreducible equivalence classes
`i : IrrepClass ℂ G` whose torus weights are bounded by `n`. -/
theorem finite_setOf_hasBoundedTorusWeights {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r) (n : ℕ) :
    {i : IrrepClass ℂ G | hasBoundedTorusWeights e n i}.Finite := by
  let _ : T2Space G := (𝓡 d).t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : G))
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let 𝔱 := Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T
  let r₀ := Module.finrank ℝ 𝔱
  refine hT.isTorus.elim (I := 𝓡 d) fun d_emb ↦ ?_; intros
  let I_T := 𝓘(ℝ, 𝔱.toSubmodule)
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I_T T) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := I_T) (n := ∞) (by simp) (1 : T))
  let L_ker := (lieExpAddMonoidHom (I := I_T) (G := T)).ker.toIntSubmodule
  let _ : Module.Free ℤ L_ker := ZLattice.module_free ℝ L_ker
  let _ : Module.Finite ℤ L_ker := ZLattice.module_finite ℝ L_ker
  have hdim_ker : Module.finrank ℤ L_ker = r₀ :=
    (finrank_ker_lieExpAddMonoidHom (I := I_T) (G := T)).trans
      (finrank_leftInvariantDerivation_eq_modelVectorSpace
        (ContMDiffMul.isInteriorPoint (I := I_T) (n := ∞) (by simp) (1 : T)))
  let b_ker : Module.Basis (Fin r₀) ℤ L_ker := Module.finBasisOfFinrankEq ℤ L_ker hdim_ker
  let e_std : T ≃ₜ* CompactTorus r₀ :=
    (Module.Basis.lieGroupPiCircleEquiv b_ker).trans (piCircleEquivCompactTorus r₀)
  obtain ⟨K, htrans⟩ := hasBoundedTorusWeights_transport e e_std
  suffices hstd : ∀ N : ℕ, {i : IrrepClass ℂ G | hasBoundedTorusWeights e_std N i}.Finite from
    (hstd (K * n)).subset fun i hi ↦ htrans n i hi
  intro N
  let b_ℝ : Module.Basis (Fin r₀) ℝ (LeftInvariantDerivation I_T T) := b_ker.ofZLatticeBasis ℝ _
  let A_T : (Fin r₀ → ℝ) ≃ₗ[ℝ] LeftInvariantDerivation I_T T := b_ℝ.equivFun.symm
  let e_θ : (Fin r₀ → ℝ) ≃L[ℝ] 𝔱.toSubmodule :=
    (A_T.trans d_emb.lieEquivLieSubalgebraOfSubgroup.toLinearEquiv).toContinuousLinearEquiv
  have hexp_T_coe : ∀ θ : Fin r₀ → ℝ,
      ((lieExp (I := I_T) (A_T θ) : T) : G) = lieExp (I := 𝓡 d) (e_θ θ : 𝔤) := fun θ ↦ by
    have hm : d_emb.subtypeVal (lieExp (I := I_T) (A_T θ)) =
        lieExp (I := 𝓡 d) (_root_.lieMap d_emb.subtypeVal (A_T θ)) :=
      map_lieExp d_emb.subtypeVal (A_T θ)
    have hs := d_emb.subtypeVal_apply (lieExp (I := I_T) (A_T θ))
    have hl := d_emb.lieMapSubtypeVal_apply (A_T θ)
    have heq := d_emb.lieEquivLieSubalgebraOfSubgroup_apply (A_T θ)
    dsimp only at hm hs hl heq
    rw [hs, ← hl, ← heq] at hm
    have hcoe : (e_θ θ : 𝔤) = (d_emb.lieEquivLieSubalgebraOfSubgroup (A_T θ) : 𝔤) := by
      simp only [e_θ, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply,
        LieEquiv.coe_toLinearEquiv]
    rw [hcoe]
    exact hm
  have he_std_exp : ∀ (θ : Fin r₀ → ℝ) (j : Fin r₀),
      Multiplicative.toAdd (e_std (lieExp (I := I_T) (A_T θ)) j) =
        ((θ j : ℝ) : AddCircle (1 : ℝ)) := fun θ j ↦ by
    change Multiplicative.toAdd (piCircleEquivCompactTorus r₀
      (Module.Basis.lieGroupPiCircleEquiv b_ker (lieExp (I := I_T) (A_T θ))) j) = _
    rw [piCircleEquivCompactTorus_apply, toAdd_ofAdd, Module.Basis.lieGroupPiCircleEquiv_apply,
      Module.Basis.lieGroupUnitAddTorusEquiv_apply_lieExp, ← AddCircle.homeomorphCircle_apply
        one_ne_zero, Homeomorph.symm_apply_apply]
    exact congrArg (fun x : ℝ ↦ (x : AddCircle (1 : ℝ)))
      (congrFun (b_ℝ.equivFun.apply_symm_apply θ) j)
  obtain ⟨t₀, ht₀, ε, M_val, hε, _, hbox_bound⟩ :=
    exists_torus_box_character_sq_bound hT e_θ
  obtain ⟨C_box, hC_pos, hC_trig⟩ := exists_pos_sum_norm_sq_le_setIntegral_trigPoly r₀ N
    (a := fun _ ↦ -ε) (b := fun _ ↦ ε) (fun _ ↦ by linarith)
  let B_nat : ℕ := ⌊C_box * M_val⌋₊
  let multNat (i : IrrepClass ℂ G) (m : Fin r₀ → ℤ) : ℕ :=
    (exists_nat_torusWeightMult_eq e_std i m).choose
  have hmultNat : ∀ i m, (multNat i m : ℂ) = torusWeightMult e_std i m :=
    fun i m ↦ (exists_nat_torusWeightMult_eq e_std i m).choose_spec.symm
  have hmult_le : ∀ i : IrrepClass ℂ G, hasBoundedTorusWeights e_std N i →
      ∀ m : torusWeightBox r₀ N, multNat i m.1 ≤ B_nat := fun i hi m ↦ by
    let c : torusWeightBox r₀ N → ℂ := fun m' ↦ torusWeightMult e_std i m'.1 *
      ∏ j : Fin r₀, fourier (T := (1 : ℝ)) (m'.1 j) (Multiplicative.toAdd (e_std ⟨t₀, ht₀⟩ j))
    have hnorm_c : ∀ m' : torusWeightBox r₀ N, ‖c m'‖ = (multNat i m'.1 : ℝ) := fun m' ↦ by
      dsimp only [c]; rw [← hmultNat, norm_mul, Complex.norm_natCast, norm_prod,
        Finset.prod_eq_one (fun _ _ ↦ by simp [fourier_apply, Circle.norm_coe]), mul_one]
    have hpoly_eq : ∀ θ : Fin r₀ → ℝ,
        ContRepresentation.character (IrrepClass.model i).rep
          (IrrepClass.model i).continuous_rep (t₀ * lieExp (I := 𝓡 d) (e_θ θ : 𝔤)) =
          ∑ m' : torusWeightBox r₀ N, c m' * ∏ j : Fin r₀,
            Complex.exp (2 * Real.pi * Complex.I * ((m'.1 j : ℝ) : ℂ) * (θ j : ℂ)) := fun θ ↦ by
      classical
      let sT : T := ⟨t₀, ht₀⟩ * lieExp (I := I_T) (A_T θ)
      have hzero_out : ∀ m' ∈ torusWeightBox r₀ N,
          m' ∉ (finite_torusWeights e_std i).toFinset →
          torusWeightMult e_std i m' * ∏ j : Fin r₀,
            fourier (T := (1 : ℝ)) (m' j) (Multiplicative.toAdd (e_std sT j)) = 0 :=
        fun m' _ hm' ↦ by
          rw [Set.Finite.mem_toFinset, mem_torusWeights_iff, not_not] at hm'; rw [hm', zero_mul]
      rw [show t₀ * lieExp (I := 𝓡 d) (e_θ θ : 𝔤) = (e_std.symm (e_std sT) : G) by
            rw [e_std.symm_apply_apply, Subgroup.coe_mul, hexp_T_coe],
        character_eq_sum_torusWeights e_std i (e_std sT),
        Finset.sum_subset (fun m' hm' ↦ mem_torusWeightBox_iff.mpr
          ((hasBoundedTorusWeights_def _ _ _).mp hi m' ((Set.Finite.mem_toFinset _).mp hm')))
          hzero_out,
        Finset.univ_eq_attach, ← Finset.sum_attach (torusWeightBox r₀ N)]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      dsimp only [c, sT]; rw [mul_assoc]; congr 1; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_mul, Pi.mul_apply, toAdd_mul, he_std_exp θ j]
      simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
      congr 1; rw [← fourier_apply, fourier_coe_apply]; congr 1; push_cast; ring
    have hsq_le : ((multNat i m.1 : ℝ) ^ 2) ≤ C_box * M_val :=
      calc (multNat i m.1 : ℝ) ^ 2 = ‖c m‖ ^ 2 := by rw [hnorm_c]
        _ ≤ ∑ m' : torusWeightBox r₀ N, ‖c m'‖ ^ 2 :=
            Finset.single_le_sum (f := fun m' : torusWeightBox r₀ N ↦ ‖c m'‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
        _ ≤ C_box * ∫ θ in Set.pi Set.univ (fun _ ↦ Set.Ioo (-ε) ε),
              ‖∑ m' : torusWeightBox r₀ N, c m' * ∏ j : Fin r₀,
                Complex.exp (2 * Real.pi * Complex.I * ((m'.1 j : ℝ) : ℂ) * (θ j : ℂ))‖ ^ 2
              ∂volume := hC_trig c
        _ = C_box * ∫ θ in Set.pi Set.univ (fun _ ↦ Set.Ioo (-ε) ε),
              ‖ContRepresentation.character (IrrepClass.model i).rep
                (IrrepClass.model i).continuous_rep (t₀ * lieExp (I := 𝓡 d) (e_θ θ : 𝔤))‖ ^ 2
              ∂volume := by congr 2; ext θ; rw [hpoly_eq θ]
        _ ≤ C_box * M_val := mul_le_mul_of_nonneg_left (hbox_bound i) hC_pos.le
    rcases Nat.eq_zero_or_pos (multNat i m.1) with h0 | hpos
    · omega
    · have h1 : (1 : ℝ) ≤ (multNat i m.1 : ℝ) := by exact_mod_cast hpos
      exact Nat.le_floor ((le_self_pow₀ h1 two_ne_zero).trans hsq_le)
  refine Finite.of_injective
    (fun (i : {i : IrrepClass ℂ G | hasBoundedTorusWeights e_std N i}) (m : torusWeightBox r₀ N) ↦
      (⟨multNat i.1 m.1, Nat.lt_succ_of_le (hmult_le i.1 i.2 m)⟩ : Fin (B_nat + 1)))
    fun i₁ i₂ henc ↦ Subtype.ext <| irrepClass_eq_of_character_eq fun g ↦ ?_
  have hcov : g ∈ ⋃ a : G, (T.map (MulAut.conj a).toMonoidHom : Set G) := by
    rw [hT.iUnion_map_conj_eq_univ (𝓡 d)]; exact Set.mem_univ g
  obtain ⟨a, t, ht, rfl⟩ := Set.mem_iUnion.mp hcov
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [ContRepresentation.character_conj, ContRepresentation.character_conj]
  classical
  rw [show (t : G) = (e_std.symm (e_std ⟨t, ht⟩) : G) by rw [e_std.symm_apply_apply],
    character_eq_sum_torusWeights e_std i₁.1, character_eq_sum_torusWeights e_std i₂.1,
    Finset.sum_subset (fun m hm ↦ mem_torusWeightBox_iff.mpr
      ((hasBoundedTorusWeights_def _ _ _).mp i₁.2 m ((Set.Finite.mem_toFinset _).mp hm)))
      (fun m _ hm ↦ by
      rw [Set.Finite.mem_toFinset, mem_torusWeights_iff, not_not] at hm; rw [hm, zero_mul]),
    Finset.sum_subset (fun m hm ↦ mem_torusWeightBox_iff.mpr
      ((hasBoundedTorusWeights_def _ _ _).mp i₂.2 m ((Set.Finite.mem_toFinset _).mp hm)))
      (fun m _ hm ↦ by
      rw [Set.Finite.mem_toFinset, mem_torusWeights_iff, not_not] at hm; rw [hm, zero_mul])]
  exact Finset.sum_congr rfl fun m hm ↦ by
    have heq : multNat i₁.1 m = multNat i₂.1 m := congrArg Fin.val (congrFun henc ⟨m, hm⟩)
    rw [← hmultNat i₁.1 m, ← hmultNat i₂.1 m, heq]

/-- The finite set `Irr(G)_n` of unitary irreducible equivalence classes of `G` whose torus
weights along `e : T ≃ₜ* CompactTorus r` have coordinates bounded in absolute value by `n`. -/
noncomputable def irrepTorusBall {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r) (n : ℕ) :
    Finset (IrrepClass ℂ G) :=
  (finite_setOf_hasBoundedTorusWeights (d := d) hT e n).toFinset

/-- Definitional unfolding of `irrepTorusBall`. -/
theorem irrepTorusBall_def {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r) (n : ℕ) :
    irrepTorusBall (d := d) hT e n =
      (finite_setOf_hasBoundedTorusWeights (d := d) hT e n).toFinset := by rfl

@[simp]
theorem mem_irrepTorusBall_iff {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    {hT : TauCeti.Lie.IsMaximalTorus T} {e : T ≃ₜ* CompactTorus r} {n : ℕ}
    {i : IrrepClass ℂ G} :
    i ∈ irrepTorusBall (d := d) hT e n ↔ hasBoundedTorusWeights e n i := by
  rw [irrepTorusBall_def, Set.Finite.mem_toFinset]; rfl

/-- Monotonicity of `n ↦ irrepTorusBall hT e n` with respect to weight cutoff `n`. -/
theorem irrepTorusBall_mono {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r) :
    Monotone (irrepTorusBall (d := d) hT e) := fun _ _ hmn _ hi ↦ by
  rw [mem_irrepTorusBall_iff, hasBoundedTorusWeights_def] at hi ⊢
  exact fun w hw j ↦ (hi w hw j).trans (Nat.cast_le.mpr hmn)

/-- Exhaustion of `IrrepClass ℂ G` by the weight-bounded finite sets `irrepTorusBall hT e n`. -/
theorem exists_mem_irrepTorusBall {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r) (i : IrrepClass ℂ G) :
    ∃ n : ℕ, i ∈ irrepTorusBall (d := d) hT e n := by
  let S := (finite_torusWeights e i).toFinset ×ˢ (Finset.univ : Finset (Fin r))
  refine ⟨S.sup (fun p ↦ (p.1 p.2).natAbs), ?_⟩
  rw [mem_irrepTorusBall_iff, hasBoundedTorusWeights_def]
  intro m hm j
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact Finset.le_sup (f := fun p : (Fin r → ℤ) × Fin r ↦ (p.1 p.2).natAbs)
    (show (m, j) ∈ S from Finset.mem_product.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr hm, Finset.mem_univ j⟩)

/-- In a connected compact smooth real Lie group `G` with maximal torus `T` and torus coordinates
`e : T ≃ₜ* CompactTorus r`, there are only finitely many unitary irreducible equivalence classes
`i : IrrepClass ℂ G` whose `ℓ¹` torus weight sum is bounded by `n`. -/
theorem finite_setOf_hasBoundedTorusWeightSum {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r) (n : ℕ) :
    {i : IrrepClass ℂ G | hasBoundedTorusWeightSum e n i}.Finite :=
  (finite_setOf_hasBoundedTorusWeights (d := d) hT e n).subset fun _ hi ↦
    hi.hasBoundedTorusWeights

/-- The finite set `Irr(G)_n^{ℓ¹}` of unitary irreducible equivalence classes of `G` whose torus
weights along `e : T ≃ₜ* CompactTorus r` satisfy the `ℓ¹` weight-sum bound `∑ j, |m j| ≤ n`. -/
noncomputable def irrepTorusL1Ball {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r) (n : ℕ) :
    Finset (IrrepClass ℂ G) :=
  (finite_setOf_hasBoundedTorusWeightSum (d := d) hT e n).toFinset

/-- Definitional unfolding of `irrepTorusL1Ball`. -/
theorem irrepTorusL1Ball_def {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r) (n : ℕ) :
    irrepTorusL1Ball (d := d) hT e n =
      (finite_setOf_hasBoundedTorusWeightSum (d := d) hT e n).toFinset := by rfl

/-- Membership characterization for `irrepTorusL1Ball`. -/
@[simp]
theorem mem_irrepTorusL1Ball_iff {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    {hT : TauCeti.Lie.IsMaximalTorus T} {e : T ≃ₜ* CompactTorus r} {n : ℕ}
    {i : IrrepClass ℂ G} :
    i ∈ irrepTorusL1Ball (d := d) hT e n ↔ hasBoundedTorusWeightSum e n i := by
  rw [irrepTorusL1Ball_def, Set.Finite.mem_toFinset]; rfl

/-- Every class in `irrepTorusL1Ball hT e n` lies in `irrepTorusBall hT e n`. -/
theorem irrepTorusL1Ball_subset_irrepTorusBall {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r) (n : ℕ) :
    irrepTorusL1Ball (d := d) hT e n ⊆ irrepTorusBall (d := d) hT e n := fun _ hi ↦ by
  rw [mem_irrepTorusL1Ball_iff] at hi
  rw [mem_irrepTorusBall_iff]
  exact hi.hasBoundedTorusWeights

/-- Monotonicity of `n ↦ irrepTorusL1Ball hT e n` with respect to weight-sum cutoff `n`. -/
theorem irrepTorusL1Ball_mono {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r) :
    Monotone (irrepTorusL1Ball (d := d) hT e) := fun _ _ hmn _ hi ↦ by
  rw [mem_irrepTorusL1Ball_iff, hasBoundedTorusWeightSum_def] at hi ⊢
  exact fun w hw ↦ (hi w hw).trans (Nat.cast_le.mpr hmn)

/-- Exhaustion of `IrrepClass ℂ G` by the `ℓ¹` weight-sum balls `irrepTorusL1Ball hT e n`. -/
theorem exists_mem_irrepTorusL1Ball {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r) (i : IrrepClass ℂ G) :
    ∃ n : ℕ, i ∈ irrepTorusL1Ball (d := d) hT e n := by
  obtain ⟨n, hn⟩ := exists_mem_irrepTorusBall (d := d) hT e i
  rw [mem_irrepTorusBall_iff] at hn
  exact ⟨r * n, mem_irrepTorusL1Ball_iff.mpr hn.hasBoundedTorusWeightSum_mul⟩

/-- Canonical topological group isomorphism `(⊤ : Subgroup G) ≃ₜ* G`. -/
def topContinuousMulEquiv (G : Type*) [Group G] [TopologicalSpace G] :
    (⊤ : Subgroup G) ≃ₜ* G where
  toFun := Subtype.val
  invFun g := ⟨g, Subgroup.mem_top g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk fun g ↦ Subgroup.mem_top g

private lemma finset_eq_of_frobeniusCharSum_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {S₁ S₂ : Finset (IrrepClass ℂ G)}
    (hsum : ∀ g : G, frobeniusCharSum S₁ g = frobeniusCharSum S₂ g) : S₁ = S₂ := by
  classical
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  let b := stdCharacterBasis ℂ G
  have hinner : ∀ (S : Finset (IrrepClass ℂ G)) (j : IrrepClass ℂ G),
      (∫ g : G, frobeniusCharSum S g *
        (starRingEnd ℂ) (ContRepresentation.character (IrrepClass.model j).rep
          (IrrepClass.model j).continuous_rep g) ∂haarProb G) =
        if j ∈ S then ((IrrepClass.model j).dim : ℂ)⁻¹ else 0 := fun S j ↦ by
    rw [show (fun g : G ↦ frobeniusCharSum S g *
        (starRingEnd ℂ) (ContRepresentation.character (IrrepClass.model j).rep
          (IrrepClass.model j).continuous_rep g)) =
        fun g ↦ ∑ i ∈ S, ((IrrepClass.model i).dim : ℂ)⁻¹ *
          (ContRepresentation.character (IrrepClass.model i).rep
            (IrrepClass.model i).continuous_rep g *
            (starRingEnd ℂ) (ContRepresentation.character (IrrepClass.model j).rep
              (IrrepClass.model j).continuous_rep g)) from funext fun g ↦ by
        rw [frobeniusCharSum_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum _ fun i _ ↦ Continuous.integrable_of_hasCompactSupport
        (by fun_prop) (HasCompactSupport.of_compactSpace _)]
    have hterm : ∀ i ∈ S,
        (∫ g : G, ((IrrepClass.model i).dim : ℂ)⁻¹ *
          (ContRepresentation.character (IrrepClass.model i).rep
            (IrrepClass.model i).continuous_rep g *
            (starRingEnd ℂ) (ContRepresentation.character (IrrepClass.model j).rep
              (IrrepClass.model j).continuous_rep g)) ∂haarProb G) =
          if j = i then ((IrrepClass.model i).dim : ℂ)⁻¹ else 0 := fun i _ ↦ by
      rw [integral_const_mul]
      have hb := orthonormal_iff_ite.mp b.orthonormal j i
      rw [Submodule.coe_inner, coe_stdCharacterBasis, coe_characterFamily, coe_characterFamily,
        ContRepresentation.characterLp_def, ContRepresentation.characterLp_def,
        ContinuousMap.inner_toLp] at hb
      rw [(integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)).trans hb]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hj : j ∈ S
    · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (fun h ↦ absurd hj h)]
      simp [hj]
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun i hi ↦ by simp [show j ≠ i from fun h ↦ hj (h ▸ hi)]
  ext j
  have heq := (hinner S₁ j).symm.trans ((integral_congr_ae
    (Eventually.of_forall fun g ↦ by rw [hsum g])).trans (hinner S₂ j))
  have hne : ((IrrepClass.model j).dim : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (IrrepClass.model j).dim_pos.ne')
  by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte] at heq; exact absurd heq hne
  · simp only [h1, h2, ↓reduceIte] at heq; exact absurd heq.symm hne
  · simp [h1, h2]

private noncomputable def congrRepEquiv {𝕜 G V W : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (e : V ≃L[𝕜] W) (ρ : ContRepresentation 𝕜 G V) :
    ρ.toRepresentation.Equiv (ContinuousLinearEquiv.congr e ρ).toRepresentation :=
  let φ := ρ.congrEquiv e
  Representation.Equiv.mk φ.toContinuousLinearEquiv.toLinearEquiv fun g ↦
    LinearMap.ext fun v ↦ congr($(φ.isIntertwining g) v)

private lemma exists_weightOf_of_top {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (e : T ≃ₜ* CompactTorus r)
    {eG : G ≃ₜ* CompactTorus r} (he : ∀ t : T, e t = eG (t : G)) :
    ∃ weightOf : IrrepClass ℂ G → (Fin r → ℤ),
      Function.Bijective weightOf ∧
      (∀ i : IrrepClass ℂ G, (IrrepClass.model i).dim = 1) ∧
      (∀ (i : IrrepClass ℂ G) (g : G),
        ContRepresentation.character (IrrepClass.model i).rep
          (IrrepClass.model i).continuous_rep g =
        ∏ j : Fin r, fourier (T := (1 : ℝ)) (weightOf i j) (Multiplicative.toAdd (eG g j))) ∧
      (∀ i : IrrepClass ℂ G, torusWeights e i = {weightOf i}) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have _ : IsMulCommutative G :=
    ⟨⟨fun a b ↦ eG.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have he_symm : ∀ s : CompactTorus r, (e.symm s : G) = eG.symm s := fun s ↦
    eG.injective (by rw [← he (e.symm s), e.apply_symm_apply, eG.apply_symm_apply])
  have hdim_one : ∀ i : IrrepClass ℂ G, (IrrepClass.model i).dim = 1 := fun i ↦ by
    have _ := (IrrepClass.model i).isIrreducible
    simpa only [finrank_euclideanSpace_fin] using
      Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative
        (IrrepClass.model i).rep.toRepresentation
  choose wTuple hwTuple using exists_torusWeightTuple e
  let weightOf (i : IrrepClass ℂ G) : Fin r → ℤ := wTuple i ⟨0, (IrrepClass.model i).dim_pos⟩
  have hweight_char : ∀ (i : IrrepClass ℂ G) (g : G),
      ContRepresentation.character (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep g =
      ∏ j : Fin r, fourier (T := (1 : ℝ)) (weightOf i j) (Multiplicative.toAdd (eG g j)) :=
    fun i g ↦ by
      conv_lhs => rw [show g = (e.symm (eG g) : G) by rw [he_symm (eG g), eG.symm_apply_apply]]
      rw [hwTuple i (eG g), Finset.sum_eq_single ⟨0, (IrrepClass.model i).dim_pos⟩
        (fun b _ hb ↦ absurd (Fin.ext (by have := hdim_one i; have := b.isLt; omega)) hb)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hweight_bij : Function.Bijective weightOf := by
    refine ⟨fun i₁ i₂ h ↦ irrepClass_eq_of_character_eq fun g ↦ by
      rw [hweight_char i₁ g, hweight_char i₂ g, h], fun m ↦ ?_⟩
    let ρG : ContRepresentation ℂ G ℂ :=
      (torusFourierRep r m).restrict eG.toMulEquiv.toMonoidHom
    have hρG : Continuous ρG := (continuous_torusFourierRep r m).comp eG.continuous
    have hirr : Representation.IsIrreducible ρG.toRepresentation :=
      (MonoidHom.isIrreducible_comp_surjective_iff eG.toMulEquiv.toMonoidHom eG.surjective
        (torusFourierRep r m).toRepresentation).mpr (isIrreducible_torusFourierRep r m)
    let e₁ : ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1) := IrrepModel.oneDimensionalEquiv
    obtain ⟨i, u, hu⟩ := (isIrrepSkeleton_model ℂ G).exists_congr_eq 1
      (ContinuousLinearEquiv.congr e₁.toContinuousLinearEquiv ρG)
      (ContinuousLinearEquiv.continuous_congr _ hρG)
      (((isUnitary_torusFourierRep r m).restrict _).congr e₁)
      (ContinuousLinearEquiv.isIrreducible_congr _ hirr)
    refine ⟨i, fourier_prod_inj _ _ fun s ↦ ?_⟩
    rw [← eG.apply_symm_apply s, ← hweight_char i (eG.symm s), eG.apply_symm_apply]
    have hc₁ := congrRepEquiv e₁.toContinuousLinearEquiv ρG
    have hc₂ := congrRepEquiv u.toContinuousLinearEquiv
      (ContinuousLinearEquiv.congr e₁.toContinuousLinearEquiv ρG)
    rw [hu] at hc₂
    rw [ContRepresentation.coe_character,
      ← congrFun (Representation.char_iso (hc₁.trans hc₂)) (eG.symm s)]
    change LinearMap.trace ℂ ℂ (torusFourierRep r m (eG (eG.symm s)) : ℂ →ₗ[ℂ] ℂ) = _
    rw [eG.apply_symm_apply, show (torusFourierRep r m s : ℂ →ₗ[ℂ] ℂ) =
        (∏ j : Fin r, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (s j))) •
          LinearMap.id from LinearMap.ext fun _ ↦ by simp,
      map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  refine ⟨weightOf, hweight_bij, hdim_one, hweight_char, fun i ↦ ?_⟩
  rw [torusWeights_eq_range e i (hwTuple i)]; ext m
  simp only [Set.mem_range, Set.mem_singleton_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ha.symm.trans (congrArg (wTuple i)
    (Fin.ext (by have := hdim_one i; have := a.isLt; omega))),
    fun hm ↦ ⟨⟨0, (IrrepClass.model i).dim_pos⟩, hm.symm⟩⟩

/-- When `e : T ≃ₜ* CompactTorus r` is compatible with an ambient isomorphism
`eG : G ≃ₜ* CompactTorus r` (in particular when `T = ⊤` and
`e = (topContinuousMulEquiv G).trans eG`), `irrepTorusBall hT e n = torusIrrepBallOn eG n`. -/
theorem irrepTorusBall_eq_torusIrrepBallOn_of_top {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [ConnectedSpace G] [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r)
    {eG : G ≃ₜ* CompactTorus r} (he : ∀ t : T, e t = eG (t : G)) (n : ℕ) :
    irrepTorusBall (d := d) hT e n = torusIrrepBallOn eG n := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  obtain ⟨weightOf, hweight_bij, hdim_one, hweight_char, htw⟩ :=
    exists_weightOf_of_top (d := d) e he
  have hmem_iff : ∀ i : IrrepClass ℂ G,
      i ∈ irrepTorusBall (d := d) hT e n ↔ weightOf i ∈ torusWeightBox r n := fun i ↦ by
    rw [mem_irrepTorusBall_iff, hasBoundedTorusWeights_def, htw i, mem_torusWeightBox_iff]; simp
  refine finset_eq_of_frobeniusCharSum_eq fun g ↦ ?_
  rw [frobeniusCharSum_torusIrrepBallOn, frobeniusCharSum_torusIrrepBall, frobeniusCharSum_def]
  let wEquiv := Equiv.ofBijective weightOf hweight_bij
  refine Finset.sum_nbij' wEquiv wEquiv.symm (fun i hi ↦ (hmem_iff i).mp hi)
    (fun m hm ↦ (hmem_iff (wEquiv.symm m)).mpr
      (by rwa [show weightOf (wEquiv.symm m) = m from wEquiv.apply_symm_apply m]))
    (fun i _ ↦ wEquiv.symm_apply_apply i) (fun m _ ↦ wEquiv.apply_symm_apply m) fun i _ ↦ ?_
  have hd : ((IrrepClass.model i).dim : ℂ) = 1 := by exact_mod_cast hdim_one i
  rw [hd, div_one, hweight_char i g]; rfl

/-- Compatibility of the `ℓ¹` weight-sum ball `irrepTorusL1Ball` with `torusIrrepL1BallOn` when
`e : T ≃ₜ* CompactTorus r` extends to `eG : G ≃ₜ* CompactTorus r`. -/
theorem irrepTorusL1Ball_eq_torusIrrepL1BallOn_of_top {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [ConnectedSpace G] [LieGroup (𝓡 d) ∞ G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r)
    {eG : G ≃ₜ* CompactTorus r} (he : ∀ t : T, e t = eG (t : G)) (n : ℕ) :
    irrepTorusL1Ball (d := d) hT e n = torusIrrepL1BallOn eG n := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  obtain ⟨weightOf, hweight_bij, hdim_one, hweight_char, htw⟩ :=
    exists_weightOf_of_top (d := d) e he
  have hmem_iff : ∀ i : IrrepClass ℂ G,
      i ∈ irrepTorusL1Ball (d := d) hT e n ↔ weightOf i ∈ torusWeightL1Ball r n := fun i ↦ by
    rw [mem_irrepTorusL1Ball_iff, hasBoundedTorusWeightSum_def, htw i, mem_torusWeightL1Ball_iff]
    simp
  refine finset_eq_of_frobeniusCharSum_eq fun g ↦ ?_
  rw [frobeniusCharSum_torusIrrepL1BallOn, frobeniusCharSum_torusIrrepL1Ball, frobeniusCharSum_def]
  let wEquiv := Equiv.ofBijective weightOf hweight_bij
  refine Finset.sum_nbij' wEquiv wEquiv.symm (fun i hi ↦ (hmem_iff i).mp hi)
    (fun m hm ↦ (hmem_iff (wEquiv.symm m)).mpr
      (by rwa [show weightOf (wEquiv.symm m) = m from wEquiv.apply_symm_apply m]))
    (fun i _ ↦ wEquiv.symm_apply_apply i) (fun m _ ↦ wEquiv.apply_symm_apply m) fun i _ ↦ ?_
  have hd : ((IrrepClass.model i).dim : ℂ) = 1 := by exact_mod_cast hdim_one i
  rw [hd, div_one, hweight_char i g]; rfl

private lemma tendsto_card_atTop_of_exhaustion {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] [Nontrivial G] (B : ℕ → Finset (IrrepClass ℂ G))
    (hmono : Monotone B) (hexh : ∀ i : IrrepClass ℂ G, ∃ n : ℕ, i ∈ B n) :
    Tendsto (fun n ↦ (B n).card) atTop atTop := by
  let _ : T2Space G := (𝓡 d).t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have _ : Infinite G := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin
    let _ : DiscreteTopology G := Finite.instDiscreteTopology
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have huniv : ({(1 : G)} : Set G) = Set.univ :=
      IsClopen.eq_univ ⟨isClosed_discrete _, isOpen_discrete _⟩ ⟨1, rfl⟩
    exact hg (Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ g))
  have _ : Infinite (IrrepClass ℂ G) := infinite_irrepClass_of_infinite_compact
  rw [Filter.tendsto_atTop_atTop]; intro M
  let S := (Finset.range M).map (Infinite.natEmbedding (IrrepClass ℂ G))
  choose f hf using hexh
  refine ⟨S.sup f, fun n hn ↦ ?_⟩
  simpa [S] using Finset.card_le_card fun i hi ↦ hmono ((Finset.le_sup hi).trans hn) (hf i)

/-- For a nontrivial connected compact smooth Lie group `G`, the cardinality
`(irrepTorusBall hT e n).card` diverges to `∞` as `n → ∞`. -/
theorem tendsto_card_irrepTorusBall_atTop {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] [Nontrivial G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r) :
    Tendsto (fun n ↦ (irrepTorusBall (d := d) hT e n).card) atTop atTop :=
  tendsto_card_atTop_of_exhaustion (d := d) (irrepTorusBall (d := d) hT e)
    (irrepTorusBall_mono (d := d) hT e) (exists_mem_irrepTorusBall (d := d) hT e)

/-- For a nontrivial connected compact smooth Lie group `G`, the cardinality
`(irrepTorusL1Ball hT e n).card` diverges to `∞` as `n → ∞`. -/
theorem tendsto_card_irrepTorusL1Ball_atTop {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] [Nontrivial G] {T : Subgroup G} {r : ℕ}
    (hT : TauCeti.Lie.IsMaximalTorus T) (e : T ≃ₜ* CompactTorus r) :
    Tendsto (fun n ↦ (irrepTorusL1Ball (d := d) hT e n).card) atTop atTop :=
  tendsto_card_atTop_of_exhaustion (d := d) (irrepTorusL1Ball (d := d) hT e)
    (irrepTorusL1Ball_mono (d := d) hT e) (exists_mem_irrepTorusL1Ball (d := d) hT e)

/-- General **Theorem 3.6 (`arXiv:2410.12282`, Section 3):** for any connected compact nonabelian
`d`-dimensional smooth real Lie group `G` of rank `r` and any sequence
`S : ℕ → Finset (IrrepClass ℂ G)` with `(S n).card → ∞`,
`|S n|^{-(d - r + 1)} ∑_{χ ∈ S n} χ(g) / χ(1) → 0`. -/
theorem tendsto_frobeniusCharSum_connected_nonabelian_lie_of_tendsto_card {d : ℕ} {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [ConnectedSpace G] [LieGroup (𝓡 d) ∞ G] (hnonab : Subgroup.center G ≠ ⊤)
    {T : Subgroup G} {r : ℕ} (hT : TauCeti.Lie.IsMaximalTorus T)
    (e : T ≃ₜ* CompactTorus r) (S : ℕ → Finset (IrrepClass ℂ G))
    (hcard_top : Tendsto (fun n ↦ (S n).card) atTop atTop) (g : G) :
    Tendsto (fun n ↦
      (1 / ((S n).card : ℂ) ^ (d - r + 1)) * frobeniusCharSum (S n) g) atTop (𝓝 0) := by
  let _ : T2Space G := (𝓡 d).t2Space_of_lieGroup ∞
  have hr_eq : r = Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T) :=
    eq_finrank_of_continuousMulEquiv_compactTorus (d := d) hT.isTorus e
  have hgap : 2 ≤ d - r := by
    rw [hr_eq]; exact two_le_finrank_sub_rank_of_nonabelian (d := d) hnonab hT
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun n ↦ (1 : ℝ) / ((S n).card : ℝ))
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((hcard_top.eventually (eventually_ge_atTop 1)).mono fun n hn ↦ ?_)
    (tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hcard_top))
  let c : ℝ := ((S n).card : ℝ)
  have hc_one : (1 : ℝ) ≤ ((S n).card : ℝ) := by exact_mod_cast hn
  have hc_pos : 0 < c := zero_lt_one.trans_le hc_one
  rw [norm_mul, one_div, norm_inv, norm_pow, Complex.norm_natCast]
  calc (c ^ (d - r + 1))⁻¹ * ‖frobeniusCharSum (S n) g‖
      ≤ (c ^ (d - r + 1))⁻¹ * c :=
        mul_le_mul_of_nonneg_left (norm_frobeniusCharSum_le _ g) (by positivity)
    _ = 1 / c ^ (d - r) := by rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hc_pos.ne',
        mul_one, one_div]
    _ ≤ 1 / c := one_div_le_one_div_of_le hc_pos
        (by simpa using pow_le_pow_right₀ hc_one (by omega : 1 ≤ d - r))

/-- For any connected compact nonabelian `d`-dimensional smooth real Lie group `G` with maximal
torus `T` and torus coordinates `e : T ≃ₜ* CompactTorus r` (so `r = dim Lie(T)`), the normalized
Frobenius character sum `|Irr(G)_n|^{-(d - r + 1)} ∑_{χ ∈ Irr(G)_n} χ(g) / χ(1)` converges to `0`
as `n → ∞` for every `g : G`. -/
theorem tendsto_frobeniusCharSum_connected_nonabelian_lie {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [ConnectedSpace G] [LieGroup (𝓡 d) ∞ G] (hnonab : Subgroup.center G ≠ ⊤)
    {T : Subgroup G} {r : ℕ} (hT : TauCeti.Lie.IsMaximalTorus T)
    (e : T ≃ₜ* CompactTorus r) (g : G) :
    Tendsto (fun n ↦
      (1 / ((irrepTorusBall (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
        frobeniusCharSum (irrepTorusBall (d := d) hT e n) g) atTop (𝓝 0) := by
  have _ : Nontrivial G := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnonab (eq_top_iff.mpr fun x _ ↦ Subgroup.mem_center_iff.mpr fun _ ↦
      Subsingleton.elim _ _)
  exact tendsto_frobeniusCharSum_connected_nonabelian_lie_of_tendsto_card hnonab hT e
    (irrepTorusBall (d := d) hT e) (tendsto_card_irrepTorusBall_atTop (d := d) hT e) g

/-- **Theorem 3.6 (`arXiv:2410.12282`, Section 3) for `ℓ¹` weight-sum balls:** for any connected
compact nonabelian `d`-dimensional smooth real Lie group `G` with maximal torus `T` and
`e : T ≃ₜ* CompactTorus r`, the normalized Frobenius character sum over `irrepTorusL1Ball hT e n`
converges to `0` as `n → ∞` for every `g : G`. -/
theorem tendsto_frobeniusCharSum_connected_nonabelian_lie_l1 {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [ConnectedSpace G] [LieGroup (𝓡 d) ∞ G] (hnonab : Subgroup.center G ≠ ⊤)
    {T : Subgroup G} {r : ℕ} (hT : TauCeti.Lie.IsMaximalTorus T)
    (e : T ≃ₜ* CompactTorus r) (g : G) :
    Tendsto (fun n ↦
      (1 / ((irrepTorusL1Ball (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
        frobeniusCharSum (irrepTorusL1Ball (d := d) hT e n) g) atTop (𝓝 0) := by
  have _ : Nontrivial G := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnonab (eq_top_iff.mpr fun x _ ↦ Subgroup.mem_center_iff.mpr fun _ ↦
      Subsingleton.elim _ _)
  exact tendsto_frobeniusCharSum_connected_nonabelian_lie_of_tendsto_card hnonab hT e
    (irrepTorusL1Ball (d := d) hT e) (tendsto_card_irrepTorusL1Ball_atTop (d := d) hT e) g

/-- For `SU(2)` (`d = 3`, `r = 1`), the normalized Frobenius character sum
`(1 / |Irr(SU(2))_n|^3) ∑_{χ ∈ Irr(SU(2))_n} χ(g) / χ(1)` converges to `0` as `n → ∞`. -/
theorem tendsto_frobeniusCharSum_su2 (g : SU2) :
    Tendsto (fun n ↦
      (1 / ((su2IrrepBall n).card : ℂ) ^ 3) * frobeniusCharSum (su2IrrepBall n) g)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr
        fun _ ↦ by push_cast; rfl)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdiv
  have hc_one : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hc_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := zero_lt_one.trans_le hc_one
  rw [norm_mul, one_div, norm_inv, norm_pow, Complex.norm_natCast, card_su2IrrepBall]
  calc (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ * ‖frobeniusCharSum (su2IrrepBall n) g‖
      ≤ (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ * ((n + 1 : ℕ) : ℝ) := by
        have hle := norm_frobeniusCharSum_le (su2IrrepBall n) g
        rw [card_su2IrrepBall] at hle; exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by field_simp
    _ ≤ 1 / ((n + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le hc_pos (by nlinarith)

end IrrepTorusBallAndAsymptotics

end Papers.arxiv_2410_12282
