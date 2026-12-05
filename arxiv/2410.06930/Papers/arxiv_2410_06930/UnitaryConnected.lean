module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrique Vitório,
   "The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in a
   Symplectic Reduction", arXiv:2410.06930 (2026-06-24),
   https://arxiv.org/abs/2410.06930. Original paper copyright (c) 2024-2026
   Henrique Vitório, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Analysis.Spectral.HilbertInertia

import Mathlib.Topology.Connected.PathConnected
import Papers.arxiv_2410_06930.UnitaryRotations
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Path-Connectedness of Strongly Indefinite Invertible Self-Adjoint Operators

Proves that on any separable infinite-dimensional real Hilbert space `H`, the space
`ℱ̂_*(H) ∩ GL(H)` of invertible self-adjoint operators with infinite positive and negative inertia
is path-connected. This supplies the topological connectivity ingredient cited in Section 3.1
(proof of Lemma `lemmanondegenerate`) of Henrique Vitório, *The Spectral Flow of a Restriction to a
Subspace and the Maslov Indices in a Symplectic Reduction* (`arXiv:2410.06930`).

Using `Papers.arxiv_2410_06930.UnitaryRotations`, every invertible strongly indefinite
self-adjoint operator retracts to a symmetry `cfc sgn A`, any two such symmetries are unitarily
conjugate, and any unitary `U : H ≃ₗᵢ[ℝ] H` joins to `1` via an infinite orthonormal complement
rotation and an explicit `ℕ`-indexed two-step Eilenberg swindle on `ℓ²(ℕ, H₁)`.

## Main declarations

* `exists_path_isSelfAdjoint_isInvertible_of_stronglyIndefinite`: any two strongly indefinite
  invertible self-adjoint operators on a separable real Hilbert space are joined by a continuous
  path of invertible self-adjoint operators on `[0, 1]`.

## Source correspondence

Formalizes the path-connectedness ingredient cited in `sectionproof` (`lemmanondegenerate`) of
`Spectralflow_Maslovreduction.tex`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_06930

open Module Submodule Topology TopologicalSpace Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal

section UnitaryGroupConnected

private lemma opNorm_lie_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (U : H₁ ≃ₗᵢ[ℝ] H₂) :
    ‖(U : H₁ →L[ℝ] H₂)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [U.norm_map]

private lemma opNorm_one_le (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ‖(1 : G →L[ℝ] G)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

private lemma mapCLM_two_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : ℕ → G →L[ℝ] G) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ n, ‖T n‖ ≤ K)
    (x : lp (fun _ : ℕ ↦ G) 2) (n : ℕ) :
    (lp.mapCLM 2 T hK hTK x) n = T n (x n) := rfl

private lemma exists_unit_mem_orthogonal_finset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H) (S : Finset H) :
    ∃ v : H, ‖v‖ = 1 ∧ ∀ s ∈ S, ⟪v, s⟫_ℝ = 0 := by
  let K : Submodule ℝ H := Submodule.span ℝ (S : Set H)
  have hK_fin : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  have hK_ne : K ≠ ⊤ := fun htop ↦
    hinf ((LinearEquiv.ofEq K ⊤ htop).trans Submodule.topEquiv).finiteDimensional
  have hK_orth_ne : Kᗮ ≠ ⊥ := by
    intro hbot
    have hcl := K.isClosed_of_finiteDimensional
    have : CompleteSpace K := hcl.completeSpace_coe
    have htop : K = ⊤ := by
      rw [← K.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
    exact hK_ne htop
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_orth_ne
  refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw_ne], fun s hs ↦ ?_⟩
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
    hw_mem s (Submodule.subset_span hs), mul_zero]

private lemma exists_orth_seqs_for_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H)
    (U : H ≃ₗᵢ[ℝ] H) :
    ∃ (a z : ℕ → H), Orthonormal ℝ a ∧ Orthonormal ℝ z ∧
      (∀ i j, ⟪a i, z j⟫_ℝ = 0) ∧ (∀ i j, ⟪U (a i), z j⟫_ℝ = 0) := by
  classical
  let nextA (L : List (H × H)) : H :=
    Classical.choose (exists_unit_mem_orthogonal_finset hinf
      (L.toFinset.biUnion fun p ↦ {p.1, p.2, U.symm p.2}))
  have hnextA (L : List (H × H)) :
      ‖nextA L‖ = 1 ∧ ∀ p ∈ L,
        ⟪nextA L, p.1⟫_ℝ = 0 ∧ ⟪nextA L, p.2⟫_ℝ = 0 ∧ ⟪nextA L, U.symm p.2⟫_ℝ = 0 := by
    have hspec := Classical.choose_spec (exists_unit_mem_orthogonal_finset hinf
      (L.toFinset.biUnion fun p ↦ {p.1, p.2, U.symm p.2}))
    refine ⟨hspec.1, fun p hp ↦ ⟨?_, ?_, ?_⟩⟩
    · exact hspec.2 _ (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, by simp⟩)
    · exact hspec.2 _ (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, by simp⟩)
    · exact hspec.2 _ (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, by simp⟩)
  let nextZ (L : List (H × H)) (an : H) : H :=
    Classical.choose (exists_unit_mem_orthogonal_finset hinf
      ({an, U an} ∪ L.toFinset.biUnion fun p ↦ {p.1, p.2, U p.1}))
  have hnextZ (L : List (H × H)) (an : H) :
      ‖nextZ L an‖ = 1 ∧ ⟪nextZ L an, an⟫_ℝ = 0 ∧ ⟪nextZ L an, U an⟫_ℝ = 0 ∧
      ∀ p ∈ L, ⟪nextZ L an, p.1⟫_ℝ = 0 ∧ ⟪nextZ L an, p.2⟫_ℝ = 0 ∧ ⟪nextZ L an, U p.1⟫_ℝ = 0 := by
    have hspec := Classical.choose_spec (exists_unit_mem_orthogonal_finset hinf
      ({an, U an} ∪ L.toFinset.biUnion fun p ↦ {p.1, p.2, U p.1}))
    refine ⟨hspec.1, hspec.2 _ (by simp), hspec.2 _ (by simp), fun p hp ↦ ⟨?_, ?_, ?_⟩⟩
    · exact hspec.2 _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, by simp⟩))
    · exact hspec.2 _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, by simp⟩))
    · exact hspec.2 _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, by simp⟩))
  let seq : ℕ → List (H × H) := Nat.rec [] fun _ L ↦
    let an := nextA L
    L ++ [(an, nextZ L an)]
  have hlen (n : ℕ) : (seq n).length = n := by
    induction n with
    | zero => rfl
    | succ k ih => simp [seq, ih]
  let pair : ℕ → H × H := fun n ↦ (seq (n + 1))[n]'(by
    change n < (seq n ++ [(nextA (seq n), nextZ (seq n) (nextA (seq n)))]).length
    rw [List.length_append, hlen]; simp)
  have hpair_eq (n m : ℕ) (hnm : n < m) :
      (seq m)[n]'(by rw [hlen]; exact hnm) = pair n := by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hnm) with rfl | hnk
      · rfl
      · have hk : n < (seq k).length := (hlen k).symm ▸ hnk
        change (seq k ++ _)[n]'(by simp [seq, hlen, Nat.lt_succ_of_lt hnk]) = pair n
        rw [List.getElem_append_left hk, ih hnk]
  have hpair_mem (n m : ℕ) (hnm : n < m) : pair n ∈ seq m := by
    rw [← hpair_eq n m hnm]; exact List.getElem_mem _
  have hpair_def (n : ℕ) :
      pair n = (nextA (seq n), nextZ (seq n) (nextA (seq n))) := by
    change (seq n ++ [(nextA (seq n), nextZ (seq n) (nextA (seq n)))])[n]'_ = _
    rw [List.getElem_append_right (by rw [hlen])]
    simp [hlen]
  let a : ℕ → H := fun n ↦ (pair n).1
  let z : ℕ → H := fun n ↦ (pair n).2
  have ha_norm (n : ℕ) : ‖a n‖ = 1 := by
    dsimp only [a]; rw [hpair_def]; exact (hnextA (seq n)).1
  have hz_norm (n : ℕ) : ‖z n‖ = 1 := by
    dsimp only [z]; rw [hpair_def]; exact (hnextZ (seq n) _).1
  have haz_lt (j i : ℕ) (hji : j < i) :
      ⟪a i, z j⟫_ℝ = 0 ∧ ⟪U (a i), z j⟫_ℝ = 0 ∧ ⟪a i, a j⟫_ℝ = 0 := by
    have hmem := hpair_mem j i hji
    have ha_eq : a i = nextA (seq i) := by dsimp only [a]; rw [hpair_def]
    have hsp := (hnextA (seq i)).2 (pair j) hmem
    refine ⟨ha_eq ▸ hsp.2.1, ?_, ha_eq ▸ hsp.1⟩
    rw [← U.apply_symm_apply (z j), U.inner_map_map, ha_eq]
    exact hsp.2.2
  have hza_le (i j : ℕ) (hij : i ≤ j) :
      ⟪a i, z j⟫_ℝ = 0 ∧ ⟪U (a i), z j⟫_ℝ = 0 ∧ (i < j → ⟪z i, z j⟫_ℝ = 0) := by
    have hz_eq : z j = nextZ (seq j) (nextA (seq j)) := by dsimp only [z]; rw [hpair_def]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · have hsp := (hnextZ (seq i) (nextA (seq i))).2
      have ha_eq : a i = nextA (seq i) := by dsimp only [a]; rw [hpair_def]
      refine ⟨by rw [real_inner_comm, hz_eq, ha_eq]; exact hsp.1,
        by rw [real_inner_comm, hz_eq, ha_eq]; exact hsp.2.1,
        fun h ↦ absurd h (lt_irrefl i)⟩
    · have hmem := hpair_mem i j hlt
      have hsp := (hnextZ (seq j) (nextA (seq j))).2.2.2 (pair i) hmem
      refine ⟨by rw [real_inner_comm, hz_eq]; exact hsp.1,
        by rw [real_inner_comm, hz_eq]; exact hsp.2.2,
        fun _ ↦ by rw [real_inner_comm, hz_eq]; exact hsp.2.1⟩
  refine ⟨a, z, orthonormal_iff_ite.mpr fun i j ↦ ?_, orthonormal_iff_ite.mpr fun i j ↦ ?_,
    fun i j ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; simp [ha_norm]
    · simp only [hij, ↓reduceIte]
      rcases lt_or_gt_of_ne hij with h | h
      · rw [real_inner_comm]; exact (haz_lt i j h).2.2
      · exact (haz_lt j i h).2.2
  · by_cases hij : i = j
    · subst hij; simp [hz_norm]
    · simp only [hij, ↓reduceIte]
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hza_le i j h.le).2.2 h
      · rw [real_inner_comm]; exact (hza_le j i h.le).2.2 h
  · rcases le_or_gt i j with h | h
    · exact (hza_le i j h).1
    · exact (haz_lt j i h).1
  · rcases le_or_gt i j with h | h
    · exact (hza_le i j h).2.1
    · exact (haz_lt j i h).2.1

private lemma hilbertBasis_of_orthonormal_seq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u : ℕ → H) (hu : Orthonormal ℝ u) :
    ∃ b : HilbertBasis ℕ ℝ (Submodule.span ℝ (Set.range u)).topologicalClosure,
      ∀ n : ℕ, (b n : H) = u n := by
  let M : Submodule ℝ H := (Submodule.span ℝ (Set.range u)).topologicalClosure
  have : CompleteSpace M :=
    (Submodule.span ℝ (Set.range u)).isClosed_topologicalClosure.completeSpace_coe
  have hu_mem (n : ℕ) : u n ∈ M :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  let v : ℕ → M := fun n ↦ ⟨u n, hu_mem n⟩
  have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦
    orthonormal_iff_ite.mp hu i j
  have hy_v (w : H) (hw : w ∈ Submodule.span ℝ (Set.range u)) :
      (⟨w, Submodule.le_topologicalClosure _ hw⟩ : M) ∈ Submodule.span ℝ (Set.range v) := by
    induction hw using Submodule.span_induction with
    | mem _ hs => obtain ⟨n, rfl⟩ := hs; exact Submodule.subset_span ⟨n, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
    | smul c _ _ ih => exact Submodule.smul_mem _ c ih
  have hv_span : ⊤ ≤ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
    intro x _
    have hx_cl : (x : H) ∈ closure (Submodule.span ℝ (Set.range u) : Set H) := x.2
    rw [Metric.mem_closure_iff] at hx_cl
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨y, hy_sp, hyd⟩ := hx_cl ε hε
    exact ⟨⟨y, Submodule.le_topologicalClosure _ hy_sp⟩, hy_v y hy_sp, hyd⟩
  exact ⟨HilbertBasis.mk hv_orth hv_span, fun n ↦ by rw [HilbertBasis.coe_mk]⟩

private def lpTwoShiftEquiv (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] :
    WithLp 2 (G × lp (fun _ : ℕ ↦ G) 2) ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ G) 2 where
  toFun u := ⟨fun n ↦ match n with | 0 => u.ofLp.1 | k + 1 => u.ofLp.2 k,
    (memℓp_gen_iff (by norm_num)).mpr ((summable_nat_add_iff 1).mp (by
      simpa using (lp.memℓp u.ofLp.2).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)))⟩
  invFun z := WithLp.toLp 2 (z 0, ⟨fun k ↦ z (k + 1), (memℓp_gen_iff (by norm_num)).mpr
    ((summable_nat_add_iff 1).mpr
      ((lp.memℓp z).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)))⟩)
  left_inv u := by apply WithLp.ofLp_injective; apply Prod.ext <;> [rfl; exact lp.ext rfl]
  right_inv z := lp.ext <| funext fun n ↦ by cases n <;> rfl
  map_add' u v := lp.ext <| funext fun n ↦ by cases n <;> rfl
  map_smul' c u := lp.ext <| funext fun n ↦ by cases n <;> rfl
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, WithLp.prod_inner_apply, lp.inner_eq_tsum]
    have hsum : Summable fun n : ℕ ↦
        ⟪(match n with | 0 => u.ofLp.1 | k + 1 => u.ofLp.2 k),
         (match n with | 0 => u.ofLp.1 | k + 1 => u.ofLp.2 k)⟫_ℝ := by
      simp only [real_inner_self_eq_norm_sq]
      exact (summable_nat_add_iff 1).mp (by
        simpa [Real.rpow_two] using
          (lp.memℓp u.ofLp.2).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
    exact hsum.tsum_eq_zero_add

private def orthSplitEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Submodule ℝ H) [CompleteSpace A] :
    H ≃ₗᵢ[ℝ] WithLp 2 (↥Aᗮ × ↥A) where
  toFun x := WithLp.toLp 2 (Aᗮ.orthogonalProjectionOnto x, A.orthogonalProjectionOnto x)
  invFun u := (u.ofLp.1 : H) + (u.ofLp.2 : H)
  left_inv x := by
    change (Aᗮ.orthogonalProjectionOnto x : H) + (A.orthogonalProjectionOnto x : H) = x
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      add_comm]
    exact Submodule.starProjection_add_starProjection_orthogonal x
  right_inv u := by
    apply WithLp.ofLp_injective; apply Prod.ext <;> apply Subtype.ext
    · rw [Submodule.coe_orthogonalProjectionOnto_apply, map_add,
        Submodule.starProjection_eq_self_iff.mpr u.ofLp.1.2,
        (Submodule.starProjection_apply_eq_zero_iff Aᗮ).mpr
          (by rw [Submodule.orthogonal_orthogonal]; exact u.ofLp.2.2), add_zero]
    · rw [Submodule.coe_orthogonalProjectionOnto_apply, map_add,
        (Submodule.starProjection_apply_eq_zero_iff A).mpr u.ofLp.1.2,
        Submodule.starProjection_eq_self_iff.mpr u.ofLp.2.2, zero_add]
  map_add' _ _ := by apply WithLp.ofLp_injective; ext <;> simp
  map_smul' _ _ := by apply WithLp.ofLp_injective; ext <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    have hsplit : x = (Aᗮ.starProjection x : H) + (A.starProjection x : H) :=
      (Submodule.starProjection_add_starProjection_orthogonal x).symm.trans (add_comm _ _)
    have horth : ⟪(Aᗮ.starProjection x : H), (A.starProjection x : H)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (A.starProjection_apply_mem x)
        (Aᗮ.starProjection_apply_mem x)
    have horth' : ⟪(A.starProjection x : H), (Aᗮ.starProjection x : H)⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact horth
    change ⟪(Aᗮ.starProjection x : H), (Aᗮ.starProjection x : H)⟫_ℝ +
        ⟪(A.starProjection x : H), (A.starProjection x : H)⟫_ℝ = ⟪x, x⟫_ℝ
    conv_rhs => rw [hsplit]
    rw [inner_add_left, inner_add_right, inner_add_right, horth, horth', add_zero, zero_add]

private def withLpProdEquiv {G₁ G₁' G₂ G₂' : Type*}
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    [NormedAddCommGroup G₁'] [InnerProductSpace ℝ G₁']
    [NormedAddCommGroup G₂] [InnerProductSpace ℝ G₂]
    [NormedAddCommGroup G₂'] [InnerProductSpace ℝ G₂']
    (e₁ : G₁ ≃ₗᵢ[ℝ] G₁') (e₂ : G₂ ≃ₗᵢ[ℝ] G₂') :
    WithLp 2 (G₁ × G₂) ≃ₗᵢ[ℝ] WithLp 2 (G₁' × G₂') where
  toFun u := WithLp.toLp 2 (e₁ u.ofLp.1, e₂ u.ofLp.2)
  invFun v := WithLp.toLp 2 (e₁.symm v.ofLp.1, e₂.symm v.ofLp.2)
  left_inv u := by apply WithLp.ofLp_injective; ext <;> simp
  right_inv v := by apply WithLp.ofLp_injective; ext <;> simp
  map_add' _ _ := by apply WithLp.ofLp_injective; ext <;> simp
  map_smul' _ _ := by apply WithLp.ofLp_injective; ext <;> simp
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp

private lemma unitary_joinedIn_diag_of_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) (U : H ≃ₗᵢ[ℝ] H) :
    ∃ (H₁ : Submodule ℝ H) (_ : CompleteSpace H₁) (_ : ¬ FiniteDimensional ℝ H₁)
      (_ : SeparableSpace H₁) (T : H₁ ≃ₗᵢ[ℝ] H₁) (Φ : H ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ↥H₁) 2),
      JoinedIn (UnitarySet H) (U : H →L[ℝ] H)
        ((Φ.symm : lp (fun _ : ℕ ↦ ↥H₁) 2 →L[ℝ] H) ∘L
          lp.mapCLM 2 (fun n : ℕ ↦ if n = 0 then (T : H₁ →L[ℝ] H₁) else 1) zero_le_one
            (fun n ↦ by split_ifs <;> [exact opNorm_lie_le T; exact opNorm_one_le _]) ∘L
          (Φ : H →L[ℝ] lp (fun _ : ℕ ↦ ↥H₁) 2)) := by
  obtain ⟨a, z, ha_orth, hz_orth, haz, hbz⟩ := exists_orth_seqs_for_unitary hinf U
  let b : ℕ → H := fun n ↦ U (a n)
  have hb_orth : Orthonormal ℝ b := orthonormal_iff_ite.mpr fun i j ↦ by
    change ⟪U (a i), U (a j)⟫_ℝ = _
    rw [U.inner_map_map]; exact orthonormal_iff_ite.mp ha_orth i j
  let A : Submodule ℝ H := (Submodule.span ℝ (Set.range a)).topologicalClosure
  let B : Submodule ℝ H := (Submodule.span ℝ (Set.range b)).topologicalClosure
  let Z : Submodule ℝ H := (Submodule.span ℝ (Set.range z)).topologicalClosure
  have : CompleteSpace A :=
    (Submodule.span ℝ (Set.range a)).isClosed_topologicalClosure.completeSpace_coe
  have : CompleteSpace B :=
    (Submodule.span ℝ (Set.range b)).isClosed_topologicalClosure.completeSpace_coe
  have : CompleteSpace Z :=
    (Submodule.span ℝ (Set.range z)).isClosed_topologicalClosure.completeSpace_coe
  have h_orth_closure (u v : ℕ → H) (huv : ∀ i j, ⟪u i, v j⟫_ℝ = 0) :
      ∀ x ∈ (Submodule.span ℝ (Set.range u)).topologicalClosure,
        ∀ y ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure, ⟪x, y⟫_ℝ = 0 := by
    intro x hx y hy
    have hsp_right (w : H) (hw : ∀ j, ⟪w, v j⟫_ℝ = 0) :
        ∀ y ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure, ⟪w, y⟫_ℝ = 0 := by
      intro y hy
      have hy_cl : y ∈ (Submodule.span ℝ (Set.range v))ᗮᗮ := by
        rwa [Submodule.orthogonal_orthogonal_eq_closure]
      refine hy_cl w ?_
      rw [Submodule.mem_orthogonal]; rintro z hz
      induction hz using Submodule.span_induction with
      | mem _ hs => obtain ⟨j, rfl⟩ := hs; rw [real_inner_comm]; exact hw j
      | zero => exact inner_zero_left _
      | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
      | smul c _ _ ih => rw [inner_smul_left, RCLike.conj_to_real, ih, mul_zero]
    refine hsp_right x (fun j ↦ ?_) y hy
    have hx_cl : x ∈ (Submodule.span ℝ (Set.range u))ᗮᗮ := by
      rwa [Submodule.orthogonal_orthogonal_eq_closure]
    rw [real_inner_comm]
    refine hx_cl (v j) ?_
    rw [Submodule.mem_orthogonal]; rintro z hz
    induction hz using Submodule.span_induction with
    | mem _ hs => obtain ⟨i, rfl⟩ := hs; exact huv i j
    | zero => exact inner_zero_left _
    | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
    | smul c _ _ ih => rw [inner_smul_left, RCLike.conj_to_real, ih, mul_zero]
  have hBZ_orth : ∀ x ∈ B, ∀ y ∈ Z, ⟪x, y⟫_ℝ = 0 := h_orth_closure b z hbz
  have hZA_orth : ∀ x ∈ Z, ∀ y ∈ A, ⟪x, y⟫_ℝ = 0 :=
    fun x hx y hy ↦ by rw [real_inner_comm]; exact h_orth_closure a z haz y hy x hx
  obtain ⟨ba, hba⟩ := hilbertBasis_of_orthonormal_seq a ha_orth
  obtain ⟨bb, hbb⟩ := hilbertBasis_of_orthonormal_seq b hb_orth
  obtain ⟨bz, hbz_eq⟩ := hilbertBasis_of_orthonormal_seq z hz_orth
  let J_BZ : B ≃ₗᵢ[ℝ] Z := bb.repr.trans bz.repr.symm
  let J_ZA : Z ≃ₗᵢ[ℝ] A := bz.repr.trans ba.repr.symm
  have hJ_BZ (n : ℕ) : (J_BZ (bb n) : H) = z n := by
    have h1 : J_BZ (bb n) = bz n := by
      change bz.repr.symm (bb.repr (bb n)) = bz n; rw [bb.repr_self, bz.repr_symm_single]
    rw [h1, hbz_eq]
  have hJ_ZA (n : ℕ) : (J_ZA (bz n) : H) = a n := by
    have h1 : J_ZA (bz n) = ba n := by
      change ba.repr.symm (bz.repr (bz n)) = ba n; rw [bz.repr_self, ba.repr_symm_single]
    rw [h1, hba]
  obtain ⟨hR1_0, hR1_u, hR1_c, hR1_m, _⟩ := rotSub_properties hBZ_orth J_BZ
  obtain ⟨hR2_0, hR2_u, hR2_c, hR2_m, _⟩ := rotSub_properties hZA_orth J_ZA
  let γ_rot : ℝ → H →L[ℝ] H := fun θ ↦ rotSub Z A J_ZA θ ∘L rotSub B Z J_BZ θ ∘L (U : H →L[ℝ] H)
  let U' : H →L[ℝ] H := γ_rot (Real.pi / 2)
  have hU'_mem : U' ∈ UnitarySet H :=
    comp_mem_unitarySet (hR2_u _)
      (comp_mem_unitarySet (hR1_u _) (linearIsometryEquiv_mem_unitarySet U))
  have hU'_joined : JoinedIn (UnitarySet H) (U : H →L[ℝ] H) U' := by
    refine JoinedIn.ofLine (f := fun s : ℝ ↦ γ_rot (s * (Real.pi / 2))) ?_ ?_ ?_ ?_
    · exact ((hR2_c.clm_comp (hR1_c.clm_comp continuous_const)).comp
        (continuous_id.mul continuous_const)).continuousOn
    · ext x; simp [γ_rot, hR1_0, hR2_0]
    · simp [U']
    · rintro _ ⟨s, _, rfl⟩
      exact comp_mem_unitarySet (hR2_u _)
        (comp_mem_unitarySet (hR1_u _) (linearIsometryEquiv_mem_unitarySet U))
  have hU'_fixA : ∀ x ∈ A, U' x = x := by
    have h_span : Submodule.span ℝ (Set.range a) ≤ (U' - 1).ker := fun x hx ↦ by
      rw [LinearMap.mem_ker]; change U' x - x = 0; rw [sub_eq_zero]
      induction hx using Submodule.span_induction with
      | mem _ hs =>
        obtain ⟨n, rfl⟩ := hs
        have hUb : U (a n) = (bb n : H) := (hbb n).symm
        have h1 : rotSub B Z J_BZ (Real.pi / 2) (U (a n)) = (bz n : H) := by
          rw [hUb, hR1_m (bb n), hJ_BZ, hbz_eq]
        change rotSub Z A J_ZA (Real.pi / 2) (rotSub B Z J_BZ (Real.pi / 2) (U (a n))) = a n
        rw [h1, hR2_m (bz n), hJ_ZA]
      | zero => exact map_zero U'
      | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2]
      | smul c _ _ ih => rw [map_smul, ih]
    have hcl : IsClosed ((U' - 1).ker : Set H) := isClosed_singleton.preimage (U' - 1).continuous
    intro x hx
    have hx' : x ∈ (U' - 1).ker := Submodule.topologicalClosure_minimal _ h_span hcl hx
    rw [LinearMap.mem_ker] at hx'
    exact sub_eq_zero.mp hx'
  have hU'_adj_fixA : ∀ x ∈ A, U'.adjoint x = x := fun x hx ↦ by
    have h1 := DFunLike.congr_fun hU'_mem.1 x
    change U'.adjoint (U' x) = x at h1
    rwa [hU'_fixA x hx] at h1
  let H₁ : Submodule ℝ H := Aᗮ
  have : CompleteSpace H₁ := A.isClosed_orthogonal.completeSpace_coe
  have : SeparableSpace H₁ := inferInstanceAs (SeparableSpace (H₁ : Set H))
  have hH1_inf : ¬ FiniteDimensional ℝ H₁ := by
    intro _
    let vz : ℕ → H₁ := fun n ↦ ⟨z n, fun y hy ↦ by
      rw [real_inner_comm]; exact hZA_orth (z n) (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨n, rfl⟩)) y hy⟩
    have hvz_orth : Orthonormal ℝ vz := orthonormal_iff_ite.mpr fun i j ↦
      orthonormal_iff_ite.mp hz_orth i j
    let n : ℕ := Module.finrank ℝ H₁ + 1
    have hle := (hvz_orth.linearIndependent.comp (Fin.val : Fin n → ℕ)
      Fin.val_injective).fintype_card_le_finrank
    simp [n] at hle
  have hU'_H1 (y : H₁) : U' (y : H) ∈ H₁ := fun x hx ↦ by
    rw [← adjoint_inner_left, hU'_adj_fixA x hx]
    exact y.2 x hx
  have hU'_adj_H1 (y : H₁) : U'.adjoint (y : H) ∈ H₁ := fun x hx ↦ by
    rw [real_inner_comm, adjoint_inner_left, hU'_fixA x hx, real_inner_comm]
    exact y.2 x hx
  let T : H₁ ≃ₗᵢ[ℝ] H₁ :=
    { toFun := fun y ↦ ⟨U' (y : H), hU'_H1 y⟩
      invFun := fun y ↦ ⟨U'.adjoint (y : H), hU'_adj_H1 y⟩
      left_inv := fun y ↦ Subtype.ext (DFunLike.congr_fun hU'_mem.1 (y : H))
      right_inv := fun y ↦ Subtype.ext (DFunLike.congr_fun hU'_mem.2 (y : H))
      map_add' := fun _ _ ↦ Subtype.ext (map_add U' _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul U' _ _)
      norm_map' := fun y ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq]
        change ⟪U' (y : H), U' (y : H)⟫_ℝ = ⟪(y : H), (y : H)⟫_ℝ
        rw [← adjoint_inner_left U' (y : H) (U' (y : H))]
        change ⟪(U'.adjoint ∘L U') (y : H), (y : H)⟫_ℝ = _
        rw [hU'_mem.1]; rfl }
  obtain ⟨bh1⟩ := exists_hilbertBasis_nat hH1_inf
  let X := lp (fun _ : ℕ ↦ ↥H₁) 2
  let vX : ℕ → X := fun k ↦ lp.single 2 (Nat.unpair k).1 (bh1 (Nat.unpair k).2)
  have hvX_orth : Orthonormal ℝ vX := orthonormal_iff_ite.mpr fun i j ↦ by
    dsimp only [vX]
    rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij
      have h1 := orthonormal_iff_ite.mp bh1.orthonormal (Nat.unpair i).2 (Nat.unpair i).2
      simpa using h1
    · simp only [hij, ↓reduceIte]
      split_ifs with h1
      · have h2 : (Nat.unpair i).2 ≠ (Nat.unpair j).2 := fun h2 ↦ hij <| by
          rw [← Nat.pair_unpair i, ← Nat.pair_unpair j, h1, h2]
        have ho := orthonormal_iff_ite.mp bh1.orthonormal (Nat.unpair i).2 (Nat.unpair j).2
        simpa [h2] using ho
      · exact inner_zero_right _
  have hvX_bot : (Submodule.span ℝ (Set.range vX))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    refine lp.ext <| funext fun n ↦ ?_
    rw [lp.coeFn_zero, Pi.zero_apply]
    apply bh1.repr.injective; ext m
    rw [bh1.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
    have h0 := hx (vX (Nat.pair n m)) (Submodule.subset_span ⟨Nat.pair n m, rfl⟩)
    dsimp only [vX] at h0
    rwa [Nat.unpair_pair, lp.inner_single_left] at h0
  let bX : HilbertBasis ℕ ℝ X := HilbertBasis.mkOfOrthogonalEqBot hvX_orth hvX_bot
  let eAX : A ≃ₗᵢ[ℝ] X := ba.repr.trans bX.repr.symm
  let Φ : H ≃ₗᵢ[ℝ] X :=
    (orthSplitEquiv A).trans ((withLpProdEquiv (LinearIsometryEquiv.refl ℝ H₁) eAX).trans
      (lpTwoShiftEquiv H₁))
  let D : X →L[ℝ] X := lp.mapCLM 2 (fun n : ℕ ↦ if n = 0 then (T : H₁ →L[ℝ] H₁) else 1)
    zero_le_one (fun n ↦ by split_ifs <;> [exact opNorm_lie_le T; exact opNorm_one_le _])
  have hU'_eq : U' = (Φ.symm : X →L[ℝ] H) ∘L D ∘L (Φ : H →L[ℝ] X) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    apply Φ.injective
    change Φ (U' x) = Φ (Φ.symm (D (Φ x)))
    rw [Φ.apply_symm_apply]
    refine lp.ext <| funext fun n ↦ ?_
    have hsplit : x = (Aᗮ.starProjection x : H) + (A.starProjection x : H) :=
      (Submodule.starProjection_add_starProjection_orthogonal x).symm.trans (add_comm _ _)
    have hU'x : U' x = ((T (Aᗮ.orthogonalProjectionOnto x) : H₁) : H) +
        (A.orthogonalProjectionOnto x : H) := by
      nth_rw 1 [hsplit, map_add]; congr 1; exact hU'_fixA _ (A.starProjection_apply_mem x)
    have hΦ_apply (y : H₁) (w : A) :
        Φ ((y : H) + (w : H)) = lpTwoShiftEquiv H₁ (WithLp.toLp 2 (y, eAX w)) := by
      change Φ ((orthSplitEquiv A).symm (WithLp.toLp 2 (y, w))) = _
      have h0 : (orthSplitEquiv A) ((orthSplitEquiv A).symm (WithLp.toLp 2 (y, w))) =
          WithLp.toLp 2 (y, w) := (orthSplitEquiv A).apply_symm_apply _
      dsimp only [Φ, LinearIsometryEquiv.trans_apply]; rw [h0]; rfl
    have h1 := hΦ_apply (Aᗮ.orthogonalProjectionOnto x) (A.orthogonalProjectionOnto x)
    have h2 := hΦ_apply (T (Aᗮ.orthogonalProjectionOnto x)) (A.orthogonalProjectionOnto x)
    rw [← Submodule.coe_orthogonalProjectionOnto_apply Aᗮ x,
      ← Submodule.coe_orthogonalProjectionOnto_apply A x] at hsplit
    rw [← hsplit] at h1
    rw [← hU'x] at h2
    cases n with
    | zero =>
      dsimp only [D]; rw [mapCLM_two_apply]; simp only [↓reduceIte, h2, h1]; rfl
    | succ k =>
      dsimp only [D]
      rw [mapCLM_two_apply]
      simp only [Nat.succ_ne_zero, ↓reduceIte, one_apply_eq_self, h2, h1]; rfl
  exact ⟨H₁, inferInstance, hH1_inf, inferInstance, T, Φ, hU'_eq ▸ hU'_joined⟩

private def evenSwap : Equiv.Perm ℕ where
  toFun n := if Even n then n + 1 else n - 1
  invFun n := if Even n then n + 1 else n - 1
  left_inv n := by
    by_cases hn : Even n
    · have ho : ¬ Even (n + 1) := fun h ↦ (Nat.even_add_one.mp h) hn
      simp [hn, ho]
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
      have he : Even (n - 1) := ⟨k, by omega⟩
      simp only [hn, ↓reduceIte, he]; omega
  right_inv n := by
    by_cases hn : Even n
    · have ho : ¬ Even (n + 1) := fun h ↦ (Nat.even_add_one.mp h) hn
      simp [hn, ho]
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
      have he : Even (n - 1) := ⟨k, by omega⟩
      simp only [hn, ↓reduceIte, he]; omega

private def permuteLp (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (σ : Equiv.Perm ℕ) : lp (fun _ : ℕ ↦ G) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ G) 2 where
  toFun x := ⟨x ∘ σ, (memℓp_gen_iff (by norm_num)).mpr
    (σ.summable_iff.mpr ((lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)))⟩
  invFun x := ⟨x ∘ σ.symm, (memℓp_gen_iff (by norm_num)).mpr
    (σ.symm.summable_iff.mpr ((lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)))⟩
  left_inv x := lp.ext <| funext fun n ↦ by simp
  right_inv x := lp.ext <| funext fun n ↦ by simp
  map_add' _ _ := lp.ext <| funext fun _ ↦ rfl
  map_smul' _ _ := lp.ext <| funext fun _ ↦ rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    exact congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal)) (σ.tsum_eq fun n ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal)

private lemma unitary_joinedIn_id_of_hilbert {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] (T : G ≃ₗᵢ[ℝ] G) :
    let X := lp (fun _ : ℕ ↦ G) 2
    JoinedIn (UnitarySet X)
      (lp.mapCLM 2 (fun n : ℕ ↦ if n = 0 then (T : G →L[ℝ] G) else 1) zero_le_one
        (fun n ↦ by split_ifs <;> [exact opNorm_lie_le T; exact opNorm_one_le G]))
      1 := by
  intro X
  let T_clm : G →L[ℝ] G := (T : G →L[ℝ] G)
  let Ts_clm : G →L[ℝ] G := (T.symm : G →L[ℝ] G)
  have hTTs : T_clm ∘L Ts_clm = 1 := ContinuousLinearMap.ext fun x ↦ T.apply_symm_apply x
  have hTsT : Ts_clm ∘L T_clm = 1 := ContinuousLinearMap.ext fun x ↦ T.symm_apply_apply x
  have hT_norm : ‖T_clm‖ ≤ 1 := opNorm_lie_le T
  have hTs_norm : ‖Ts_clm‖ ≤ 1 := opNorm_lie_le T.symm
  have mapCLM_unitary (f : ℕ → G ≃ₗᵢ[ℝ] G) :
      (lp.mapCLM 2 (fun n ↦ (f n : G →L[ℝ] G)) zero_le_one
        (fun n ↦ opNorm_lie_le (f n))) ∈ UnitarySet X := by
    let D := lp.mapCLM 2 (fun n ↦ (f n : G →L[ℝ] G)) zero_le_one (fun n ↦ opNorm_lie_le (f n))
    have hadj : D.adjoint = lp.mapCLM 2 (fun i ↦ (f i : G →L[ℝ] G).adjoint) zero_le_one
        (fun n ↦ by rw [adjoint_lie (f n)]; exact opNorm_lie_le (f n).symm) :=
      lp.adjoint_mapCLM (fun n ↦ (f n : G →L[ℝ] G)) zero_le_one
        (fun n ↦ opNorm_lie_le (f n)) zero_le_one fun n ↦ by
          rw [adjoint_lie (f n)]; exact opNorm_lie_le (f n).symm
    have hD_adj_apply (n : ℕ) (x : X) : (D.adjoint x) n = (f n).symm (x n) := by
      rw [hadj, mapCLM_two_apply, adjoint_lie]; rfl
    refine ⟨ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_,
      ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_⟩
    · rw [comp_apply, hD_adj_apply, mapCLM_two_apply]; exact (f n).symm_apply_apply (x n)
    · rw [comp_apply, mapCLM_two_apply, hD_adj_apply]; exact (f n).apply_symm_apply (x n)
  let D_alt := lp.mapCLM 2 (fun n : ℕ ↦ if Even n then T_clm else Ts_clm) zero_le_one
    (fun n ↦ by split_ifs <;> assumption)
  let D_shift := lp.mapCLM 2 (fun n : ℕ ↦ if n = 0 then (1 : G →L[ℝ] G) else
    if Even (n - 1) then T_clm else Ts_clm) zero_le_one (fun n ↦ by
      split_ifs <;> [exact opNorm_one_le G; exact hT_norm; exact hTs_norm])
  have hU0_fac :
      lp.mapCLM 2 (fun n : ℕ ↦ if n = 0 then T_clm else 1) zero_le_one
        (fun n ↦ by split_ifs <;> [exact hT_norm; exact opNorm_one_le G]) =
      D_alt ∘L D_shift := by
    refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_
    simp only [comp_apply, mapCLM_two_apply, D_alt, D_shift]
    cases n with
    | zero => simp
    | succ k =>
      by_cases hke : Even k
      · have hko : ¬ Even (k + 1) := fun h ↦ (Nat.even_add_one.mp h) hke
        simp [hke, hko, (DFunLike.congr_fun hTsT (x (k + 1))).symm]
      · have hko : Even (k + 1) := Nat.even_add_one.mpr hke
        simp [hke, hko, (DFunLike.congr_fun hTTs (x (k + 1))).symm]
  let P_perm := permuteLp G evenSwap
  let D_sign : X →L[ℝ] X := lp.mapCLM 2 (fun n : ℕ ↦ if Even n then (1 : G →L[ℝ] G) else -1)
    zero_le_one (fun n ↦ by
      split_ifs <;> [exact opNorm_one_le G;
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp])
  let J_even : X →L[ℝ] X := D_sign ∘L (P_perm : X →L[ℝ] X)
  have hP_adj : (P_perm : X →L[ℝ] X).adjoint = (P_perm : X →L[ℝ] X) :=
    ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ by
      rw [adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine (evenSwap.tsum_eq fun n ↦ ⟪y n, (P_perm x) n⟫_ℝ).symm.trans (tsum_congr fun n ↦ ?_)
      have h_inv (m : ℕ) : evenSwap (evenSwap m) = m := evenSwap.left_inv m
      change ⟪y (evenSwap n), x (evenSwap (evenSwap n))⟫_ℝ = ⟪y (evenSwap n), x n⟫_ℝ
      rw [h_inv n]
  have hD_sign_adj : D_sign.adjoint = D_sign := by
    rw [← isSelfAdjoint_iff', lp.isSelfAdjoint_mapCLM_iff]
    intro n; split_ifs
    · exact IsSelfAdjoint.one _
    · exact (IsSelfAdjoint.one _).neg
  have hJ_apply (x : X) (n : ℕ) : (J_even x) n = if Even n then x (n + 1) else -x (n - 1) := by
    change (D_sign (P_perm x)) n = _
    rw [mapCLM_two_apply]
    by_cases hn : Even n <;> simp [hn, P_perm, permuteLp, evenSwap]
  have hJJ : J_even ∘L J_even = -1 := ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
    rw [comp_apply, neg_apply, one_apply_eq_self, hJ_apply]
    by_cases hn : Even n
    · have ho : ¬ Even (n + 1) := fun h ↦ (Nat.even_add_one.mp h) hn
      simp [hn, ho, hJ_apply]
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
      have he : Even (n - 1) := ⟨k, by omega⟩
      have hn1 : n - 1 + 1 = n := by omega
      simp [hn, he, hJ_apply, hn1]
  have hJ_adj : J_even.adjoint = -J_even := by
    rw [adjoint_comp, hP_adj, hD_sign_adj]
    refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_
    rw [comp_apply, neg_apply, lp.coeFn_neg, Pi.neg_apply, hJ_apply]
    change (D_sign x) (evenSwap n) = _
    rw [mapCLM_two_apply]
    by_cases hn : Even n
    · have ho : ¬ Even (n + 1) := fun h ↦ (Nat.even_add_one.mp h) hn
      simp [hn, ho, evenSwap]
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
      have he : Even (n - 1) := ⟨k, by omega⟩
      simp [hn, he, evenSwap]
  let R : ℝ → X →L[ℝ] X := fun θ ↦ Real.cos θ • (1 : X →L[ℝ] X) + Real.sin θ • J_even
  have hR0 : R 0 = 1 := by simp [R]
  have hR_adj (θ : ℝ) : (R θ).adjoint = R (-θ) := by
    dsimp only [R]; rw [map_add, map_smul, map_smul, (IsSelfAdjoint.one _).adjoint_eq, hJ_adj,
      Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]
  have hR_mul (θ φ : ℝ) : R θ ∘L R φ = R (θ + φ) := by
    dsimp only [R]
    change (Real.cos θ • 1 + Real.sin θ • J_even) * (Real.cos φ • 1 + Real.sin φ • J_even) =
      Real.cos (θ + φ) • 1 + Real.sin (θ + φ) • J_even
    have hJ2 : J_even * J_even = -1 := hJJ
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, one_mul,
      mul_one, hJ2, smul_neg, Real.cos_add, Real.sin_add, sub_smul, add_smul]
    module
  have hR_u (θ : ℝ) : R θ ∈ UnitarySet X := ⟨by rw [hR_adj, hR_mul, neg_add_cancel, hR0],
    by rw [hR_adj, hR_mul, add_neg_cancel, hR0]⟩
  have hR_c : Continuous R :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  let D_L := lp.mapCLM 2 (fun n : ℕ ↦ if Even n then T_clm else 1) zero_le_one
    (fun n ↦ by split_ifs <;> [exact hT_norm; exact opNorm_one_le G])
  let D_R := lp.mapCLM 2 (fun n : ℕ ↦ if Even n then (1 : G →L[ℝ] G) else Ts_clm) zero_le_one
    (fun n ↦ by split_ifs <;> [exact opNorm_one_le G; exact hTs_norm])
  have hDL_u : D_L ∈ UnitarySet X := by
    have heq : D_L = lp.mapCLM 2
        (fun n ↦ ((if Even n then T else LinearIsometryEquiv.refl ℝ G : G ≃ₗᵢ[ℝ] G) : G →L[ℝ] G))
        zero_le_one
        (fun n ↦ opNorm_lie_le (if Even n then T else LinearIsometryEquiv.refl ℝ G)) :=
      ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
        simp only [D_L, mapCLM_two_apply]; split_ifs <;> rfl
    rw [heq]; exact mapCLM_unitary _
  have hDR_u : D_R ∈ UnitarySet X := by
    have heq : D_R = lp.mapCLM 2
        (fun n ↦ ((if Even n then LinearIsometryEquiv.refl ℝ G else T.symm : G ≃ₗᵢ[ℝ] G) :
          G →L[ℝ] G))
        zero_le_one
        (fun n ↦ opNorm_lie_le (if Even n then LinearIsometryEquiv.refl ℝ G else T.symm)) :=
      ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
        simp only [D_R, mapCLM_two_apply]; split_ifs <;> rfl
    rw [heq]; exact mapCLM_unitary _
  have hDL_DR : D_L ∘L D_R = D_alt := ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
    simp only [comp_apply, mapCLM_two_apply, D_L, D_R, D_alt]
    split_ifs <;> simp
  have hRpi2 : R (Real.pi / 2) = J_even := by simp [R]
  have hRm_pi2 : R (-(Real.pi / 2)) = -J_even := by simp [R]
  have hDL_app (y : X) (m : ℕ) : (D_L y) m = if Even m then T_clm (y m) else y m := by
    dsimp only [D_L]; rw [mapCLM_two_apply]; split_ifs <;> rfl
  have hDR_app (y : X) (m : ℕ) : (D_R y) m = if Even m then y m else Ts_clm (y m) := by
    dsimp only [D_R]; rw [mapCLM_two_apply]; split_ifs <;> rfl
  have hDL_rot : D_L ∘L R (Real.pi / 2) ∘L D_R ∘L R (-(Real.pi / 2)) = 1 := by
    rw [hRpi2, hRm_pi2]
    refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_
    rw [comp_apply, comp_apply, comp_apply, one_apply_eq_self]
    change (D_L (J_even (D_R ((-J_even) x)))) n = x n
    rw [hDL_app]
    by_cases hn : Even n
    · have ho : ¬ Even (n + 1) := fun h ↦ (Nat.even_add_one.mp h) hn
      calc (if Even n then T_clm ((J_even (D_R (-J_even x))) n) else (J_even (D_R (-J_even x))) n)
          = T_clm ((J_even (D_R (-J_even x))) n) := by simp only [hn, ↓reduceIte]
        _ = T_clm ((D_R (-J_even x)) (n + 1)) := by simp only [hJ_apply, hn, ↓reduceIte]
        _ = T_clm (Ts_clm ((-J_even x) (n + 1))) := by simp only [hDR_app, ho, ↓reduceIte]
        _ = (-J_even x) (n + 1) := by rw [← comp_apply, hTTs, one_apply_eq_self]
        _ = -(J_even x (n + 1)) := rfl
        _ = x n := by simp [hJ_apply, ho]
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
      have he : Even (n - 1) := ⟨k, by omega⟩
      have hn1 : n - 1 + 1 = n := by omega
      calc (if Even n then T_clm ((J_even (D_R (-J_even x))) n) else (J_even (D_R (-J_even x))) n)
          = (J_even (D_R (-J_even x))) n := by simp only [hn, ↓reduceIte]
        _ = -(D_R (-J_even x) (n - 1)) := by simp only [hJ_apply, hn, ↓reduceIte]
        _ = -((-J_even x) (n - 1)) := by simp only [hDR_app, he, ↓reduceIte]
        _ = J_even x (n - 1) := by change -(-(J_even x (n - 1))) = _; exact neg_neg _
        _ = x (n - 1 + 1) := by simp only [hJ_apply, he, ↓reduceIte]
        _ = x n := by rw [hn1]
  let γ₁ : ℝ → X →L[ℝ] X := fun θ ↦ D_L ∘L R θ ∘L D_R ∘L R (-θ)
  have hγ₁_u (θ : ℝ) : γ₁ θ ∈ UnitarySet X :=
    comp_mem_unitarySet hDL_u (comp_mem_unitarySet (hR_u θ) (comp_mem_unitarySet hDR_u (hR_u (-θ))))
  have hγ₁_c : Continuous γ₁ :=
    continuous_const.clm_comp (hR_c.clm_comp (continuous_const.clm_comp (hR_c.comp continuous_neg)))
  have hD_alt_joined : JoinedIn (UnitarySet X) D_alt 1 := by
    refine JoinedIn.ofLine (f := fun s : ℝ ↦ γ₁ (s * (Real.pi / 2))) ?_ ?_ ?_ ?_
    · exact (hγ₁_c.comp (continuous_id.mul continuous_const)).continuousOn
    · exact ContinuousLinearMap.ext fun x ↦ by
        dsimp only [γ₁]
        rw [zero_mul, neg_zero, hR0, comp_apply, comp_apply, comp_apply, one_apply_eq_self,
          one_apply_eq_self]
        exact DFunLike.congr_fun hDL_DR x
    · dsimp only [γ₁]
      rw [one_mul]
      exact hDL_rot
    · rintro _ ⟨s, _, rfl⟩; exact hγ₁_u _
  let eProd := WithLp.prodContinuousLinearEquiv 2 ℝ G X
  let Φ_shift := lpTwoShiftEquiv G
  let diagLift (A : X →L[ℝ] X) : WithLp 2 (G × X) →L[ℝ] WithLp 2 (G × X) :=
    (eProd.symm : G × X →L[ℝ] WithLp 2 (G × X)) ∘L
      (ContinuousLinearMap.inl ℝ G X ∘L WithLp.fstL 2 ℝ G X +
        ContinuousLinearMap.inr ℝ G X ∘L A ∘L WithLp.sndL 2 ℝ G X)
  have hdiag_apply (A : X →L[ℝ] X) (u : WithLp 2 (G × X)) :
      diagLift A u = WithLp.toLp 2 (u.ofLp.1, A u.ofLp.2) := by
    apply WithLp.ofLp_injective; apply Prod.ext <;> simp [diagLift, eProd]
  let liftOp (A : X →L[ℝ] X) : X →L[ℝ] X :=
    (Φ_shift : WithLp 2 (G × X) →L[ℝ] X) ∘L diagLift A ∘L
      (Φ_shift.symm : X →L[ℝ] WithLp 2 (G × X))
  have h_lift_cont : Continuous liftOp := by
    have h_mid : Continuous diagLift :=
      continuous_const.clm_comp
        (continuous_const.add (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)))
    exact continuous_const.clm_comp (h_mid.clm_comp continuous_const)
  have hS_lift_mem {A : X →L[ℝ] X} (hA : A ∈ UnitarySet X) : liftOp A ∈ UnitarySet X := by
    have hB_adj : (diagLift A).adjoint = diagLift A.adjoint :=
      ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ by
        rw [adjoint_inner_left, hdiag_apply, hdiag_apply, WithLp.prod_inner_apply,
          WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
          ← adjoint_inner_left A x.ofLp.2 y.ofLp.2]
    have hB_u : diagLift A ∈ UnitarySet (WithLp 2 (G × X)) := by
      refine ⟨ContinuousLinearMap.ext fun u ↦ ?_, ContinuousLinearMap.ext fun u ↦ ?_⟩
      · rw [comp_apply, hB_adj, hdiag_apply, hdiag_apply]
        apply WithLp.ofLp_injective; refine Prod.ext rfl ?_
        exact DFunLike.congr_fun hA.1 u.ofLp.2
      · rw [comp_apply, hB_adj, hdiag_apply, hdiag_apply]
        apply WithLp.ofLp_injective; refine Prod.ext rfl ?_
        exact DFunLike.congr_fun hA.2 u.ofLp.2
    exact conj_mem_unitarySet Φ_shift.symm hB_u
  have h_lift_apply (A : X →L[ℝ] X) (x : X) (n : ℕ) :
      (liftOp A x) n = match n with | 0 => x 0 | k + 1 => (A (Φ_shift.symm x).ofLp.2) k := by
    dsimp only [liftOp]; rw [comp_apply, comp_apply, hdiag_apply]
    cases n <;> rfl
  have h_lift_D_alt : liftOp D_alt = D_shift :=
    ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
      rw [h_lift_apply]
      cases n with
      | zero => dsimp only [D_shift]; rw [mapCLM_two_apply]; rfl
      | succ k =>
        change (D_alt (Φ_shift.symm x).ofLp.2) k = (D_shift x) (k + 1)
        dsimp only [D_alt, D_shift]
        rw [mapCLM_two_apply, mapCLM_two_apply]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rfl
  have h_lift_1 : liftOp 1 = 1 :=
    ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
      rw [h_lift_apply]
      cases n with
      | zero => rfl
      | succ k => rw [one_apply_eq_self]; rfl
  obtain ⟨p_alt, hp_alt⟩ := hD_alt_joined
  rw [hU0_fac]
  let γ_tot : Path (D_alt ∘L D_shift) (1 : X →L[ℝ] X) :=
    ⟨⟨fun t ↦ p_alt t ∘L liftOp (p_alt t),
      p_alt.continuous.clm_comp (h_lift_cont.comp p_alt.continuous)⟩,
      by dsimp only; rw [p_alt.source, h_lift_D_alt],
      by dsimp only; rw [p_alt.target, h_lift_1]; rfl⟩
  exact ⟨γ_tot, fun t ↦ comp_mem_unitarySet (hp_alt t) (hS_lift_mem (hp_alt t))⟩

private lemma unitary_joinedIn_one_of_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) (U : H ≃ₗᵢ[ℝ] H) :
    JoinedIn (UnitarySet H) (U : H →L[ℝ] H) 1 := by
  obtain ⟨H₁, _, _, _, T, Φ, hdiag⟩ := unitary_joinedIn_diag_of_hilbert hinf U
  let X := lp (fun _ : ℕ ↦ ↥H₁) 2
  let D := lp.mapCLM 2 (fun n : ℕ ↦ if n = 0 then (T : H₁ →L[ℝ] H₁) else 1) zero_le_one
    (fun n ↦ by split_ifs <;> [exact opNorm_lie_le T; exact opNorm_one_le _])
  obtain ⟨p, hp⟩ := unitary_joinedIn_id_of_hilbert T
  let γ₁ : Path ((Φ.symm : X →L[ℝ] H) ∘L D ∘L (Φ : H →L[ℝ] X)) 1 :=
    ⟨⟨fun t ↦ (Φ.symm : X →L[ℝ] H) ∘L p t ∘L (Φ : H →L[ℝ] X),
      continuous_const.clm_comp (p.continuous.clm_comp continuous_const)⟩,
      by dsimp only; rw [p.source],
      by
        dsimp only; rw [p.target]
        exact ContinuousLinearMap.ext fun x ↦ by
          change Φ.symm ((1 : X →L[ℝ] X) (Φ x)) = x
          rw [one_apply_eq_self, Φ.symm_apply_apply]⟩
  have h1 : JoinedIn (UnitarySet H) ((Φ.symm : X →L[ℝ] H) ∘L D ∘L (Φ : H →L[ℝ] X)) 1 :=
    ⟨γ₁, fun t ↦ conj_mem_unitarySet Φ (hp t)⟩
  exact hdiag.trans h1

/-- Any two strongly indefinite invertible self-adjoint operators on a separable real Hilbert
space are joined by a continuous path of invertible self-adjoint operators on `[0, 1]`. -/
theorem exists_path_isSelfAdjoint_isInvertible_of_stronglyIndefinite
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] {A₀ A₁ : H →L[ℝ] H}
    (h₀_sa : IsSelfAdjoint A₀) (h₀_inv : A₀.IsInvertible)
    (h₀_neg : A₀.negInertia = ⊤) (h₀_pos : A₀.posInertia = ⊤)
    (h₁_sa : IsSelfAdjoint A₁) (h₁_inv : A₁.IsInvertible)
    (h₁_neg : A₁.negInertia = ⊤) (h₁_pos : A₁.posInertia = ⊤) :
    ∃ γ : ℝ → H →L[ℝ] H, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = A₀ ∧ γ 1 = A₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (γ t) ∧ (γ t).IsInvertible := by
  let F : Set (H →L[ℝ] H) := {T | IsSelfAdjoint T ∧ T.IsInvertible}
  have hinf : ¬ FiniteDimensional ℝ H := not_finiteDimensional_of_negInertia_eq_top h₀_neg
  let S₀ : H →L[ℝ] H := cfc (fun x : ℝ ↦ if 0 < x then 1 else -1) A₀
  let S₁ : H →L[ℝ] H := cfc (fun x : ℝ ↦ if 0 < x then 1 else -1) A₁
  obtain ⟨hS₀_sa, hS₀_sq, hpath₀, hS₀_pos, hS₀_neg⟩ :=
    cfc_retraction_to_symmetry h₀_sa h₀_inv h₀_neg h₀_pos
  obtain ⟨hS₁_sa, hS₁_sq, hpath₁, hS₁_pos, hS₁_neg⟩ :=
    cfc_retraction_to_symmetry h₁_sa h₁_inv h₁_neg h₁_pos
  obtain ⟨U, hconj⟩ :=
    symmetry_unitary_conjugacy hS₀_sa hS₀_sq hS₀_pos hS₀_neg hS₁_sa hS₁_sq hS₁_pos hS₁_neg
  obtain ⟨pU, hpU⟩ := unitary_joinedIn_one_of_hilbert hinf U
  have hU_adj := adjoint_lie U
  have hS₀_inv : S₀.IsInvertible :=
    ⟨ContinuousLinearEquiv.equivOfInverse S₀ S₀ (fun x ↦ DFunLike.congr_fun hS₀_sq x)
      (fun x ↦ DFunLike.congr_fun hS₀_sq x), rfl⟩
  let γS : Path S₁ S₀ :=
    ⟨⟨fun t ↦ pU t ∘L S₀ ∘L (pU t).adjoint,
      pU.continuous.clm_comp (continuous_const.clm_comp
        ((ContinuousLinearMap.adjoint : (H →L[ℝ] H) ≃ₗᵢ[ℝ] (H →L[ℝ] H)).continuous.comp
          pU.continuous))⟩,
      by dsimp only; rw [pU.source, hU_adj]; exact hconj.symm,
      by
        dsimp only; rw [pU.target, (IsSelfAdjoint.one (H →L[ℝ] H)).adjoint_eq]
        ext x; simp⟩
  have hS_path : JoinedIn F S₁ S₀ := ⟨γS, fun t ↦ by
    have ht := hpU t
    have hV_inv : (pU t).IsInvertible :=
      ⟨ContinuousLinearEquiv.equivOfInverse (pU t) (pU t).adjoint
        (fun x ↦ DFunLike.congr_fun ht.1 x) (fun x ↦ DFunLike.congr_fun ht.2 x), rfl⟩
    have hVadj_inv : (pU t).adjoint.IsInvertible :=
      ⟨ContinuousLinearEquiv.equivOfInverse (pU t).adjoint (pU t)
        (fun x ↦ DFunLike.congr_fun ht.2 x) (fun x ↦ DFunLike.congr_fun ht.1 x), rfl⟩
    refine ⟨?_, hV_inv.comp (hS₀_inv.comp hVadj_inv)⟩
    change IsSelfAdjoint (pU t ∘L S₀ ∘L (pU t).adjoint)
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, comp_assoc, hS₀_sa.adjoint_eq,
      adjoint_adjoint]⟩
  have htot : JoinedIn F A₀ A₁ := (hpath₀.trans hS_path.symm).trans hpath₁.symm
  obtain ⟨γp, hγp⟩ := htot
  exact ⟨γp.extend, γp.continuous_extend.continuousOn, γp.extend_zero, γp.extend_one,
    fun t _ ↦ hγp _⟩

end UnitaryGroupConnected

end Papers.arxiv_2410_06930
end
