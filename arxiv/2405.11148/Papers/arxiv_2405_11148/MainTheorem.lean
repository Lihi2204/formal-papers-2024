module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timur Oikhberg, Mary Angelica Tursi,
   "Lattice renormings of $C_0(X)$ spaces", arXiv:2405.11148 (v1), https://arxiv.org/abs/2405.11148.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11148.DualComparison

import PaperLib.Topology.UniformSpace.EquicontinuousClosure
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Papers.arxiv_2405_11148.SOTConvergence

/-!
# Section 4 (Part 3): Weight Rigidity, Orbit Preservation, and Main Display Theorem

Formalizes the completion of Section 4 and Theorem `\label{t:main-theorem}` from Timur Oikhberg
and Mary Angelica Tursi, *Lattice renormings of $C_0(X)$ spaces* (`arXiv:2405.11148v1`) inside
`Papers.arxiv_2405_11148`.

## Main declarations

- `latticeEquiv_weight_eq_one_of_renormed`: weight `w = 1` and preservation of `[t_i^0]`.
- `latticeHomeomorph_comp_mem_orbitClosure`: `φ ∘ t ∈ orbitClosure G t` for `t ∈ \widetilde{N}`.
- `exists_renorming_isLatticeEquivNorm_eq_isom`: Main Theorem, yielding
  an equivalent lattice norm `‖·‖ ≤ N ≤ C‖·‖` with `ISO(C₀(X, ℝ), N) = G`.
- `hasDisplay_of_isClosed_isLocallyEquicontinuous`,
  `isDisplayableOn_of_isClosed_isLocallyEquicontinuous`:
  display corollaries for `subgroupInclusion`.

## Source correspondence

- `\label{l:w=1}` (`arXiv:2405.11148v1`, Sec. 4, L1660–1695):
  `latticeEquiv_weight_eq_one_of_renormed`.
- `\label{l:preserve_orbits}` (`arXiv:2405.11148v1`, Sec. 4, L1697–1762):
  `latticeHomeomorph_comp_mem_orbitClosure`.
- `\label{t:main-theorem}` (`arXiv:2405.11148v1`, Sec. 1 L253–255, Sec. 4 L1764–1769):
  `exists_renorming_isLatticeEquivNorm_eq_isom`,
  `hasDisplay_of_isClosed_isLocallyEquicontinuous`,
  `isDisplayableOn_of_isClosed_isLocallyEquicontinuous`.

## Formalization Notes

None (the Baire category argument uses `φ⁻¹ '' [t_i^0]` as well as `[t_i^0]` so that `k` outside
the union avoids both).
-/

public section

namespace Papers.arxiv_2405_11148

open Filter Metric Set TopologicalSpace
open scoped Topology ZeroAtInfty

/-! ### 1. Weight rigidity and preservation of single-point orbit closures -/

section UnitWeightLemma

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

private lemma opNorm_comp_latticeIsometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] (φ : StrongDual ℝ E) (T : LatticeIsometry E) :
    ‖φ.comp (T.toLinearIsometryEquiv.toContinuousLinearEquiv : E →L[ℝ] E)‖ = ‖φ‖ := by
  let L : E →L[ℝ] E := T.toLinearIsometryEquiv.toContinuousLinearEquiv
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun y ↦ ?_
    calc ‖(φ.comp L) y‖ = ‖φ (L y)‖ := rfl
      _ ≤ ‖φ‖ * ‖L y‖ := φ.le_opNorm _
      _ = ‖φ‖ * ‖y‖ := by rw [show ‖L y‖ = ‖y‖ from T.toLinearIsometryEquiv.norm_map y]
  · refine ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg _) fun y ↦ ?_
    let L' : E →L[ℝ] E := T⁻¹.toLinearIsometryEquiv.toContinuousLinearEquiv
    have hy : φ y = (φ.comp L) (L' y) := by change φ y = φ (T (T⁻¹ y)); simp
    calc ‖φ y‖ = ‖(φ.comp L) (L' y)‖ := congrArg norm hy
      _ ≤ ‖φ.comp L‖ * ‖L' y‖ := (φ.comp L).le_opNorm _
      _ = ‖φ.comp L‖ * ‖y‖ := by rw [show ‖L' y‖ = ‖y‖ from T⁻¹.toLinearIsometryEquiv.norm_map y]

private lemma evalRenormed_comp_latticeIsometry {N : Seminorm ℝ C₀(X, ℝ)}
    {hN : IsLatticeEquivNorm N} (T : LatticeIsometry (RenormedLattice N hN)) (k : X) :
    let T₀ : LatticeEquiv C₀(X, ℝ) := (RenormedLattice.latticeEquivConj N hN).symm T.toLatticeEquiv
    (evalRenormed N hN k).comp
        (T.toLinearIsometryEquiv.toContinuousLinearEquiv :
          RenormedLattice N hN →L[ℝ] RenormedLattice N hN) =
      T₀.latticeWeight k • evalRenormed N hN (T₀.latticeHomeomorph k) := by
  ext y
  let T₀ : LatticeEquiv C₀(X, ℝ) := (RenormedLattice.latticeEquivConj N hN).symm T.toLatticeEquiv
  have hval : (T y).val = T₀ y.val := by
    change ((RenormedLattice.latticeEquivConj N hN T₀) y).val = T₀ y.val
    rw [(RenormedLattice.latticeEquivConj N hN).apply_symm_apply T.toLatticeEquiv]
    rfl
  change evalRenormed N hN k (T y) =
    T₀.latticeWeight k * evalRenormed N hN (T₀.latticeHomeomorph k) y
  rw [evalRenormed_apply, evalRenormed_apply, hval, T₀.apply_eq_latticeWeight_mul]

private lemma norm_evalRenormed_eq_weight_mul {N : Seminorm ℝ C₀(X, ℝ)}
    {hN : IsLatticeEquivNorm N} (T : LatticeIsometry (RenormedLattice N hN)) (k : X) :
    let T₀ : LatticeEquiv C₀(X, ℝ) := (RenormedLattice.latticeEquivConj N hN).symm T.toLatticeEquiv
    ‖evalRenormed N hN k‖ = T₀.latticeWeight k * ‖evalRenormed N hN (T₀.latticeHomeomorph k)‖ := by
  let T₀ : LatticeEquiv C₀(X, ℝ) := (RenormedLattice.latticeEquivConj N hN).symm T.toLatticeEquiv
  have hcomp := congrArg norm (evalRenormed_comp_latticeIsometry T k)
  rw [opNorm_comp_latticeIsometry, norm_smul, Real.norm_eq_abs,
    abs_of_pos (T₀.latticeWeight_pos k)] at hcomp
  exact hcomp

private lemma one_lt_lam_of_strictAnti_tendsto {lam : ℕ → ℝ} (hlam_strict : StrictAnti lam)
    (hlam_tend : Tendsto lam atTop (𝓝 1)) (i : ℕ) : 1 < lam i :=
  lt_of_le_of_lt
    (le_of_tendsto hlam_tend
      (Filter.eventually_atTop.mpr ⟨i + 1, fun _ hm ↦ hlam_strict.antitone hm⟩))
    (hlam_strict (Nat.lt_succ_self i))

/-- For any lattice isometry `T` of `(C₀(X, ℝ), tripleNorm)`, its conjugated operator `T₀` on
`C₀(X, ℝ)` has weight `T₀.latticeWeight = 1` everywhere, and its underlying homeomorphism
preserves every `[t₀ i]`. -/
theorem latticeEquiv_weight_eq_one_of_renormed {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    {G' : Subgroup G} {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hlam_strict : StrictAnti lam)
    (hlam_tend : Tendsto lam atTop (𝓝 1)) (ht₀ : DenseRange t₀) (hG' : Dense (G' : Set G))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x))
    (T : LatticeIsometry (RenormedLattice (tripleNorm hcomb hlam_nn) hN)) :
    let T₀ : LatticeEquiv C₀(X, ℝ) :=
      (RenormedLattice.latticeEquivConj (tripleNorm hcomb hlam_nn) hN).symm T.toLatticeEquiv
    T₀.latticeWeight = 1 ∧
      ∀ (i : ℕ) (k : X),
        k ∈ ptOrbitClosure G (t₀ i) ↔ T₀.latticeHomeomorph k ∈ ptOrbitClosure G (t₀ i) := by
  let N := tripleNorm hcomb hlam_nn
  let T₀ : LatticeEquiv C₀(X, ℝ) := (RenormedLattice.latticeEquivConj N hN).symm T.toLatticeEquiv
  let φ : X ≃ₜ X := T₀.latticeHomeomorph
  let F : ℕ → Set X := fun m ↦ if Even m then ptOrbitClosure G (t₀ (m / 2))
    else φ.symm '' ptOrbitClosure G (t₀ (m / 2))
  have hF_closed : ∀ m : ℕ, IsClosed (F m) := fun m ↦ by
    dsimp only [F]; split_ifs
    · exact isClosed_ptOrbitClosure G _
    · exact φ.symm.isClosedMap _ (isClosed_ptOrbitClosure G _)
  have hF_int : ∀ m : ℕ, interior (F m) = ∅ := fun m ↦ by
    have hnd_pt : ∀ i : ℕ, interior (ptOrbitClosure G (t₀ i)) = ∅ := fun i ↦ hnd (t₀ i)
    dsimp only [F]; split_ifs
    · exact hnd_pt _
    · rw [← φ.symm.image_interior, hnd_pt _, Set.image_empty]
  have hF_nd : ∀ m : ℕ, IsNowhereDense (F m) := fun m ↦ by
    rw [IsNowhereDense, (hF_closed m).closure_eq]
    exact hF_int m
  have : BaireSpace X := BaireSpace.of_t2Space_locallyCompactSpace
  have hU_dense : Dense (⋃ m : ℕ, F m)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (interior_iUnion_eq_empty_of_isClosed_nat hF_closed hF_nd)
  have hw_dense : ∀ k ∈ (⋃ m : ℕ, F m)ᶜ, T₀.latticeWeight k = 1 := fun k hk ↦ by
    have hk1 : ∀ i : ℕ, k ∉ ptOrbitClosure G (t₀ i) := fun i hi ↦
      hk (Set.mem_iUnion.mpr ⟨2 * i, by simp [F, hi]⟩)
    have hk2 : ∀ i : ℕ, φ k ∉ ptOrbitClosure G (t₀ i) := fun i hi ↦
      hk (Set.mem_iUnion.mpr ⟨2 * i + 1, by
        simp only [F, Nat.not_even_bit1, ↓reduceIte, show (2 * i + 1) / 2 = i by omega]
        exact ⟨φ k, hi, φ.symm_apply_apply k⟩⟩)
    have h1 := norm_evalRenormed_of_notMem_ptOrbitClosure hcomb hlam_nn (hN := hN)
      hlam_strict.antitone hlam_tend ht₀ hk1
    have h2 := norm_evalRenormed_of_notMem_ptOrbitClosure hcomb hlam_nn (hN := hN)
      hlam_strict.antitone hlam_tend ht₀ hk2
    have hmul := norm_evalRenormed_eq_weight_mul T k
    change ‖evalRenormed N hN k‖ = T₀.latticeWeight k * ‖evalRenormed N hN (φ k)‖ at hmul
    rw [h1, h2, mul_one] at hmul; exact hmul.symm
  have hw_one : T₀.latticeWeight = 1 := BoundedContinuousFunction.ext
    (congrFun (Continuous.ext_on hU_dense T₀.latticeWeight.continuous continuous_const hw_dense))
  have hnorm_eq : ∀ k : X, ‖evalRenormed N hN k‖ = ‖evalRenormed N hN (φ k)‖ := fun k ↦ by
    have hmul := norm_evalRenormed_eq_weight_mul T k
    change ‖evalRenormed N hN k‖ = T₀.latticeWeight k * ‖evalRenormed N hN (φ k)‖ at hmul
    rw [hw_one, FunLike.coe_one, Pi.one_apply, one_mul] at hmul
    exact hmul
  have hfwd : ∀ (ψ : X ≃ₜ X), (∀ x : X, ‖evalRenormed N hN x‖ = ‖evalRenormed N hN (ψ x)‖) →
      ∀ (i : ℕ) (k : X), k ∈ ptOrbitClosure G (t₀ i) → ψ k ∈ ptOrbitClosure G (t₀ i) := by
    intro ψ hψ i k hk
    have h_lt_one : ‖evalRenormed N hN (ψ k)‖ < 1 := by
      rw [← hψ k, norm_evalRenormed_mem_ptOrbitClosure hcomb hlam_nn (hN := hN) hlam_strict.antitone
        hlam_tend hG' hdisj hk]
      exact inv_lt_one_of_one_lt₀ (one_lt_lam_of_strictAnti_tendsto hlam_strict hlam_tend i)
    have hex : ∃ j : ℕ, ψ k ∈ ptOrbitClosure G (t₀ j) := by
      by_contra hnone; push Not at hnone
      have h1 := norm_evalRenormed_of_notMem_ptOrbitClosure hcomb hlam_nn (hN := hN)
        hlam_strict.antitone hlam_tend ht₀ hnone
      linarith
    obtain ⟨j, hj⟩ := hex
    have hij : (lam j)⁻¹ = (lam i)⁻¹ := by
      rw [← norm_evalRenormed_mem_ptOrbitClosure hcomb hlam_nn (hN := hN) hlam_strict.antitone
        hlam_tend hG' hdisj hj, ← hψ k,
        norm_evalRenormed_mem_ptOrbitClosure hcomb hlam_nn (hN := hN) hlam_strict.antitone
        hlam_tend hG' hdisj hk]
    have hji : j = i := hlam_strict.injective (inv_injective hij)
    exact hji ▸ hj
  refine ⟨hw_one, fun i k ↦ ⟨hfwd φ hnorm_eq i k, fun hφk ↦ ?_⟩⟩
  simpa only [Homeomorph.symm_apply_apply] using
    hfwd φ.symm (fun x ↦ by simpa using (hnorm_eq (φ.symm x)).symm) i (φ k) hφk

private lemma norm_linearComb_evalRenormed_comp_homeomorph {N : Seminorm ℝ C₀(X, ℝ)}
    {hN : IsLatticeEquivNorm N} (T : LatticeIsometry (RenormedLattice N hN))
    (hw : ((RenormedLattice.latticeEquivConj N hN).symm T.toLatticeEquiv).latticeWeight = 1)
    {n : ℕ} (u : Fin (n + 1) → X) (β : Fin (n + 1) → ℝ) :
    let φ := ((RenormedLattice.latticeEquivConj N hN).symm T.toLatticeEquiv).latticeHomeomorph
    ‖∑ k : Fin (n + 1), β k • evalRenormed N hN (u k)‖ =
      ‖∑ k : Fin (n + 1), β k • evalRenormed N hN (φ (u k))‖ := by
  let T₀ := (RenormedLattice.latticeEquivConj N hN).symm T.toLatticeEquiv
  let φ := T₀.latticeHomeomorph
  have hcomp : (∑ k : Fin (n + 1), β k • evalRenormed N hN (u k)).comp
      (T.toLinearIsometryEquiv.toContinuousLinearEquiv :
        RenormedLattice N hN →L[ℝ] RenormedLattice N hN) =
      ∑ k : Fin (n + 1), β k • evalRenormed N hN (φ (u k)) := by
    ext y
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrArg (fun f : StrongDual ℝ (RenormedLattice N hN) ↦ f y)
      (evalRenormed_comp_latticeIsometry T (u k))
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hw,
      FunLike.coe_one, Pi.one_apply, one_mul] at hk
    rw [hk]
  calc ‖∑ k : Fin (n + 1), β k • evalRenormed N hN (u k)‖
      = ‖(∑ k : Fin (n + 1), β k • evalRenormed N hN (u k)).comp
          (T.toLinearIsometryEquiv.toContinuousLinearEquiv :
            RenormedLattice N hN →L[ℝ] RenormedLattice N hN)‖ :=
        (opNorm_comp_latticeIsometry _ T).symm
    _ = ‖∑ k : Fin (n + 1), β k • evalRenormed N hN (φ (u k))‖ := by rw [hcomp]

end UnitWeightLemma

/-! ### 2. Orbit-closure preservation on `\widetilde{N}` -/

section PreserveOrbitsLemma

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

private lemma ptOrbitClosure_fin1_eq_iff {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {u v : Fin 1 → X} (huv : ptOrbitClosure G (u 0) = ptOrbitClosure G (v 0)) :
    orbitClosure G u = orbitClosure G v := by
  have hmem : v 0 ∈ ptOrbitClosure G (u 0) := huv ▸ self_mem_ptOrbitClosure G (v 0)
  have hfin1 : (fun _ : Fin 1 ↦ v 0) ∈ orbitClosure G (fun _ : Fin 1 ↦ u 0) :=
    (mem_ptOrbitClosure_iff_fin1 G (u 0) (v 0)).mp hmem
  have hu : (fun _ : Fin 1 ↦ u 0) = u := funext fun k ↦ congrArg u (Subsingleton.elim 0 k)
  have hv : (fun _ : Fin 1 ↦ v 0) = v := funext fun k ↦ congrArg v (Subsingleton.elim 0 k)
  rw [hu, hv] at hfin1
  exact ((mem_orbitClosure_iff_orbitClosure_eq hG).mp hfin1).symm

private lemma preserve_orbitClosure_step_of_almostEquiv
    {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X} {C : ℝ}
    {lam : ℕ → ℝ} {L : ℝ} {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hlam_strict : StrictAnti lam)
    (hlam_tend : Tendsto lam atTop (𝓝 1))
    (hlam_bounds : ∀ j : ℕ, 1 < lam j ∧ lam j ≤ (11 / 10 : ℝ)) (hG' : Dense (G' : Set G))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    (φ : X ≃ₜ X)
    (hφ_pt : ∀ (j : ℕ) (k : X), k ∈ ptOrbitClosure G (t₀ j) ↔ φ k ∈ ptOrbitClosure G (t₀ j))
    (hφ_norm : ∀ {n : ℕ} (u : Fin (n + 1) → X) (β : Fin (n + 1) → ℝ),
      ‖∑ k : Fin (n + 1), β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (u k)‖ =
        ‖∑ k : Fin (n + 1), β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (φ (u k))‖)
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t)
    (halm : IsAlmostEquiv G t (φ ∘ t)) :
    φ ∘ t ∈ orbitClosure G t := by
  have hlam_ne : ∀ j : ℕ, lam j ≠ 0 := fun j ↦ (lt_trans zero_lt_one (hlam_bounds j).1).ne'
  let s : Fin (n + 1) → X := φ ∘ t
  have hs : IsNTildeTuple G t₀ i n s := ⟨ht.1, fun k ↦
    (hφ_pt (i + k.1) (t k)).mp (gPrimeOrbit_subset_ptOrbitClosure G' _ (ht.2 k))⟩
  have heq_Icc : ∀ β : Fin (n + 1) → ℝ, (∀ k, 4 / 5 ≤ β k ∧ β k ≤ 1) →
      ∑ k : Fin (n + 1), β k * aVec lam b i t k =
        ‖∑ k : Fin (n + 1), β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (s k)‖ :=
    fun β hβ ↦ by
      rw [← norm_linearComb_evalRenormed_eq_dot_aVec_Icc hcomb hlam_nn hlam_strict.antitone
        hlam_tend hlam_bounds hG' hG hdisj ht hβ]
      exact hφ_norm t β
  by_contra hnot
  by_cases hex : ∃ t' : Fin (n + 1) → X,
      IsNTuple G' t₀ i n t' ∧ orbitClosure G s = orbitClosure G t'
  · obtain ⟨t', ht', hs_eq⟩ := hex
    have hne_oc : orbitClosure G t ≠ orbitClosure G t' := fun heq ↦
      hnot ((mem_orbitClosure_iff_orbitClosure_eq hG).mpr (hs_eq.trans heq.symm))
    have halm' : IsAlmostEquiv G t t' := ⟨ht.1,
      halm.2.1.trans (orbitClosure_tupleSlice_eq hs_eq _ _ (Nat.zero_le _) (Nat.sub_le n 1)),
      halm.2.2.trans (orbitClosure_tupleSlice_eq hs_eq _ _ ht.1 le_rfl)⟩
    have ha_ne : aVec lam b i t ≠ aVec lam b i t' := fun ha ↦
      hne_oc
        ((aVec_eq_iff_orbitClosure_of_almostEquiv hcomb hlam_strict hlam_ne ht ht' halm').mp ha).2
    have hex_coord : ∃ k₀ : Fin (n + 1), aVec lam b i t k₀ ≠ aVec lam b i t' k₀ := by
      by_contra hall; push Not at hall; exact ha_ne (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex_coord
    let β₁ : Fin (n + 1) → ℝ := fun _ ↦ 1
    let β₂ : Fin (n + 1) → ℝ := Function.update β₁ k₀ (4 / 5)
    have hβ₁ : ∀ k, 4 / 5 ≤ β₁ k ∧ β₁ k ≤ 1 := fun _ ↦ ⟨by norm_num, le_rfl⟩
    have hβ₂ : ∀ k, 4 / 5 ≤ β₂ k ∧ β₂ k ≤ 1 := fun k ↦ by
      by_cases hk : k = k₀
      · simp [β₂, hk]; norm_num
      · simpa [β₂, hk] using hβ₁ k
    have hdot_eq : ∀ (β : Fin (n + 1) → ℝ), (∀ k, 4 / 5 ≤ β k ∧ β k ≤ 1) →
        ∑ k : Fin (n + 1), β k * aVec lam b i t k =
          ∑ k : Fin (n + 1), β k * aVec lam b i t' k := fun β hβ ↦ by
      rw [heq_Icc β hβ, norm_linearComb_evalRenormed_eq_dot_aVec_of_orbitClosure hcomb hlam_nn
        hlam_strict.antitone hlam_tend hlam_bounds hG' hG hdisj ht' hs_eq
        fun k ↦ abs_le.mpr ⟨by linarith [(hβ k).2], by linarith [(hβ k).1]⟩]
    have h1 := hdot_eq β₁ hβ₁
    have h2 := hdot_eq β₂ hβ₂
    have hsub_lhs : ∑ k : Fin (n + 1), (β₁ k - β₂ k) * aVec lam b i t k =
        (1 / 5 : ℝ) * aVec lam b i t k₀ := by
      have hterm : ∀ k : Fin (n + 1), (β₁ k - β₂ k) * aVec lam b i t k =
          if k = k₀ then (1 / 5 : ℝ) * aVec lam b i t k₀ else 0 := fun k ↦ by
        dsimp only [β₂, β₁]
        by_cases hk : k = k₀
        · simp [hk]; norm_num
        · simp [hk]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsub_rhs : ∑ k : Fin (n + 1), (β₁ k - β₂ k) * aVec lam b i t' k =
        (1 / 5 : ℝ) * aVec lam b i t' k₀ := by
      have hterm : ∀ k : Fin (n + 1), (β₁ k - β₂ k) * aVec lam b i t' k =
          if k = k₀ then (1 / 5 : ℝ) * aVec lam b i t' k₀ else 0 := fun k ↦ by
        dsimp only [β₂, β₁]
        by_cases hk : k = k₀
        · simp [hk]; norm_num
        · simp [hk]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdiff : ∑ k : Fin (n + 1), (β₁ k - β₂ k) * aVec lam b i t k =
        ∑ k : Fin (n + 1), (β₁ k - β₂ k) * aVec lam b i t' k := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2]
    rw [hsub_lhs, hsub_rhs] at hdiff
    exact hk₀ (by linarith)
  · let β₁ : Fin (n + 1) → ℝ := fun _ ↦ 1
    let β₂ : Fin (n + 1) → ℝ := Function.update β₁ 0 (4 / 5)
    have hβ₁ : ∀ k, 4 / 5 ≤ β₁ k ∧ β₁ k ≤ 1 := fun _ ↦ ⟨by norm_num, le_rfl⟩
    have hβ₂ : ∀ k, 4 / 5 ≤ β₂ k ∧ β₂ k ≤ 1 := fun k ↦ by
      by_cases hk : k = 0
      · simp [β₂, hk]; norm_num
      · simpa [β₂, hk] using hβ₁ k
    have hdot_eq : ∀ (β : Fin (n + 1) → ℝ), (∀ k, 4 / 5 ≤ β k ∧ β k ≤ 1) →
        ∑ k : Fin (n + 1), β k * aVec lam b i t k =
          ∑ k : Fin (n + 1), β k * aVecComparison L lam b c i t k := fun β hβ ↦ by
      rw [heq_Icc β hβ, norm_linearComb_evalRenormed_comparison_Icc hcomb hlam_nn
        hlam_strict.antitone hlam_tend hlam_bounds hG' hG hdisj ht hs halm hex hβ]
    have h1 := hdot_eq β₁ hβ₁
    have h2 := hdot_eq β₂ hβ₂
    have hsub_lhs : ∑ k : Fin (n + 1), (β₁ k - β₂ k) * aVec lam b i t k =
        (1 / 5 : ℝ) * aVec lam b i t 0 := by
      have hterm : ∀ k : Fin (n + 1), (β₁ k - β₂ k) * aVec lam b i t k =
          if k = 0 then (1 / 5 : ℝ) * aVec lam b i t 0 else 0 := fun k ↦ by
        dsimp only [β₂, β₁]
        by_cases hk : k = 0
        · simp [hk]; norm_num
        · simp [hk]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsub_rhs : ∑ k : Fin (n + 1), (β₁ k - β₂ k) * aVecComparison L lam b c i t k =
        (1 / 5 : ℝ) * aVecComparison L lam b c i t 0 := by
      have hterm : ∀ k : Fin (n + 1), (β₁ k - β₂ k) * aVecComparison L lam b c i t k =
          if k = 0 then (1 / 5 : ℝ) * aVecComparison L lam b c i t 0 else 0 := fun k ↦ by
        dsimp only [β₂, β₁]
        by_cases hk : k = 0
        · simp [hk]; norm_num
        · simp [hk]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdiff : ∑ k : Fin (n + 1), (β₁ k - β₂ k) * aVec lam b i t k =
        ∑ k : Fin (n + 1), (β₁ k - β₂ k) * aVecComparison L lam b c i t k := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2]
    rw [hsub_lhs, hsub_rhs] at hdiff
    exact aVec_zero_ne_aVecComparison_zero hcomb hlam_ne hG' hG ht hs hex (by linarith)

private lemma preserve_orbitClosure_isNTuple {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    {G' : Subgroup G} {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hlam_strict : StrictAnti lam)
    (hlam_tend : Tendsto lam atTop (𝓝 1))
    (hlam_bounds : ∀ j : ℕ, 1 < lam j ∧ lam j ≤ (11 / 10 : ℝ)) (ht₀ : DenseRange t₀)
    (hG' : Dense (G' : Set G))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x))
    (T : LatticeIsometry (RenormedLattice (tripleNorm hcomb hlam_nn) hN)) :
    let φ :=
      ((RenormedLattice.latticeEquivConj (tripleNorm hcomb hlam_nn) hN).symm
        T.toLatticeEquiv).latticeHomeomorph
    ∀ (m i : ℕ) (t : Fin (m + 1 + 1) → X),
      IsNTuple G' t₀ i (m + 1) t → φ ∘ t ∈ orbitClosure G t := by
  dsimp only
  let N := tripleNorm hcomb hlam_nn
  let T₀ : LatticeEquiv C₀(X, ℝ) := (RenormedLattice.latticeEquivConj N hN).symm T.toLatticeEquiv
  let φ : X ≃ₜ X := T₀.latticeHomeomorph
  obtain ⟨hw_one, hφ_pt⟩ := latticeEquiv_weight_eq_one_of_renormed hcomb hlam_nn (hN := hN)
    hlam_strict hlam_tend ht₀ hG' hdisj hnd T
  have hφ_norm : ∀ {n : ℕ} (u : Fin (n + 1) → X) (β : Fin (n + 1) → ℝ),
      ‖∑ k : Fin (n + 1), β k • evalRenormed N hN (u k)‖ =
        ‖∑ k : Fin (n + 1), β k • evalRenormed N hN (φ (u k))‖ := fun u β ↦
    norm_linearComb_evalRenormed_comp_homeomorph T hw_one u β
  intro m
  induction m with
  | zero =>
    intro i t ht
    have h0 : ptOrbitClosure G (t 0) = ptOrbitClosure G (φ (t 0)) := by
      have ht0 : t 0 ∈ ptOrbitClosure G (t₀ i) :=
        gPrimeOrbit_subset_ptOrbitClosure G' _ (by simpa using ht.2 0)
      have hφ0 : φ (t 0) ∈ ptOrbitClosure G (t₀ i) := (hφ_pt i (t 0)).mp ht0
      exact ((ptOrbitClosure_eq_iff hG).mp ht0).trans ((ptOrbitClosure_eq_iff hG).mp hφ0).symm
    have h1 : ptOrbitClosure G (t 1) = ptOrbitClosure G (φ (t 1)) := by
      have ht1 : t 1 ∈ ptOrbitClosure G (t₀ (i + 1)) :=
        gPrimeOrbit_subset_ptOrbitClosure G' _ (by simpa using ht.2 1)
      have hφ1 : φ (t 1) ∈ ptOrbitClosure G (t₀ (i + 1)) := (hφ_pt (i + 1) (t 1)).mp ht1
      exact ((ptOrbitClosure_eq_iff hG).mp ht1).trans ((ptOrbitClosure_eq_iff hG).mp hφ1).symm
    have halm : IsAlmostEquiv G t (φ ∘ t) := ⟨le_rfl,
      ptOrbitClosure_fin1_eq_iff hG (by simpa [tupleSlice_apply] using h0),
      ptOrbitClosure_fin1_eq_iff hG (by simpa [tupleSlice_apply] using h1)⟩
    exact preserve_orbitClosure_step_of_almostEquiv hcomb hlam_nn hlam_strict hlam_tend hlam_bounds
      hG' hG hdisj φ hφ_pt hφ_norm ht halm
  | succ m ih =>
    intro i t ht
    have halm : IsAlmostEquiv G t (φ ∘ t) := by
      refine ⟨by omega, ?_, ?_⟩
      · have hsl : IsNTuple G' t₀ i (m + 1) (tupleSlice t 0 (m + 1) (Nat.zero_le _) (by omega)) :=
          by simpa using ht.slice (a := 0) (b := m + 1) (by omega) (by omega)
        have hcomp : φ ∘ tupleSlice t 0 (m + 1) (Nat.zero_le _) (by omega) =
            tupleSlice (φ ∘ t) 0 (m + 1) (Nat.zero_le _) (by omega) := rfl
        exact ((mem_orbitClosure_iff_orbitClosure_eq hG).mp (hcomp ▸ ih i _ hsl)).symm
      · have hsl : IsNTuple G' t₀ (i + 1) (m + 1) (tupleSlice t 1 (m + 2) (by omega) le_rfl) :=
          by simpa using ht.slice (a := 1) (b := m + 2) (by omega) le_rfl
        have hcomp : φ ∘ tupleSlice t 1 (m + 2) (by omega) le_rfl =
            tupleSlice (φ ∘ t) 1 (m + 2) (by omega) le_rfl := rfl
        exact ((mem_orbitClosure_iff_orbitClosure_eq hG).mp (hcomp ▸ ih (i + 1) _ hsl)).symm
    exact preserve_orbitClosure_step_of_almostEquiv hcomb hlam_nn hlam_strict hlam_tend hlam_bounds
      hG' hG hdisj φ hφ_pt hφ_norm ht halm

/-- For every `s ∈ \widetilde{N}`, `φ ∘ s ∈ orbitClosure G s` where `φ` is the underlying
homeomorphism of any lattice isometry `T` of `(C₀(X, ℝ), tripleNorm)`. -/
theorem latticeHomeomorph_comp_mem_orbitClosure {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    {G' : Subgroup G} {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hlam_strict : StrictAnti lam)
    (hlam_tend : Tendsto lam atTop (𝓝 1))
    (hlam_bounds : ∀ j : ℕ, 1 < lam j ∧ lam j ≤ (11 / 10 : ℝ)) (ht₀ : DenseRange t₀)
    (hG' : Dense (G' : Set G))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x))
    (T : LatticeIsometry (RenormedLattice (tripleNorm hcomb hlam_nn) hN))
    {i n : ℕ} {s : Fin (n + 1) → X} (hs : IsNTildeTuple G t₀ i n s) :
    ((RenormedLattice.latticeEquivConj (tripleNorm hcomb hlam_nn) hN).symm
      T.toLatticeEquiv).latticeHomeomorph ∘ s ∈ orbitClosure G s := by
  let N := tripleNorm hcomb hlam_nn
  let φ : X ≃ₜ X :=
    ((RenormedLattice.latticeEquivConj N hN).symm T.toLatticeEquiv).latticeHomeomorph
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by have := hs.1; omega⟩
  subst hm
  obtain ⟨sSeq, hsSeq, hs_tend⟩ := hs.exists_tendsto_isNTuple hG'
  have hmem : ∀ j : ℕ, φ ∘ sSeq j ∈ orbitClosure G (sSeq j) := fun j ↦
    preserve_orbitClosure_isNTuple hcomb hlam_nn hlam_strict hlam_tend hlam_bounds ht₀ hG' hG
      hdisj hnd T m i (sSeq j) (hsSeq j)
  have heq_act : Equicontinuous
      (fun g : G ↦ (tupleAct (g : LatticeIsometry C₀(X, ℝ)) :
        (Fin (m + 1 + 1) → X) → (Fin (m + 1 + 1) → X))) :=
    isLocallyEquicontinuous_iff_equicontinuous.mp (isLocallyEquicontinuous_tupleAct hG (m + 1 + 1))
  have hφ_cont : Continuous (fun u : Fin (m + 1 + 1) → X ↦ φ ∘ u) :=
    continuous_pi fun k ↦ φ.continuous.comp (continuous_apply k)
  rw [orbitClosure_def, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((heq_act s) {p | dist p.1 p.2 < ε / 3} (Metric.dist_mem_uniformity (by positivity)))
  obtain ⟨j₁, hj₁⟩ := Metric.tendsto_atTop.mp hs_tend δ hδ
  obtain ⟨j₂, hj₂⟩ :=
    Metric.tendsto_atTop.mp (hφ_cont.continuousAt.tendsto.comp hs_tend) (ε / 3) (by positivity)
  let j : ℕ := max j₁ j₂
  obtain ⟨_, ⟨g, rfl⟩, hg_dist⟩ :=
    Metric.mem_closure_iff.mp ((orbitClosure_def G _).symm ▸ hmem j) (ε / 3) (by positivity)
  refine ⟨tupleAct g.1 s, ⟨g, rfl⟩, ?_⟩
  have h1 : dist (tupleAct g.1 s) (tupleAct g.1 (sSeq j)) < ε / 3 :=
    hball (by simpa [Metric.mem_ball] using hj₁ j (le_max_left j₁ j₂)) g
  have h2 : dist (φ ∘ sSeq j) (φ ∘ s) < ε / 3 := hj₂ j (le_max_right j₁ j₂)
  have htri : dist (φ ∘ s) (tupleAct g.1 s) ≤
      dist (φ ∘ s) (φ ∘ sSeq j) + dist (φ ∘ sSeq j) (tupleAct g.1 (sSeq j)) +
        dist (tupleAct g.1 (sSeq j)) (tupleAct g.1 s) :=
    dist_triangle4 _ _ _ _
  rw [dist_comm (φ ∘ s) (φ ∘ sSeq j), dist_comm (tupleAct g.1 (sSeq j)) (tupleAct g.1 s)] at htri
  linarith

end PreserveOrbitsLemma

/-! ### 3. Main renorming and displayability theorem -/

section MainTheorem

private lemma lamSeq_strictAnti {C' : ℝ} (hC' : 1 < C') :
    StrictAnti (fun j : ℕ ↦ 1 + (C' - 1) / ((j : ℝ) + 2)) := fun i j hij ↦ by
  simp only [add_lt_add_iff_left]
  exact div_lt_div_of_pos_left (sub_pos.mpr hC') (by positivity) (by gcongr)

private lemma lamSeq_tendsto (C' : ℝ) :
    Tendsto (fun j : ℕ ↦ 1 + (C' - 1) / ((j : ℝ) + 2)) atTop (𝓝 1) := by
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma lamSeq_bounds {C' : ℝ} (hC' : 1 < C') (hC'_le : C' ≤ 11 / 10) (j : ℕ) :
    1 < (1 + (C' - 1) / ((j : ℝ) + 2)) ∧ (1 + (C' - 1) / ((j : ℝ) + 2)) ≤ 11 / 10 := by
  have hj : (1 : ℝ) ≤ (j : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
  have hdiv : (C' - 1) / ((j : ℝ) + 2) ≤ C' - 1 := div_le_self (sub_pos.mpr hC').le hj
  exact ⟨by linarith [show 0 < (C' - 1) / ((j : ℝ) + 2) by positivity], by linarith⟩

private lemma lamSeq_zero_lt {C' : ℝ} (hC' : 1 < C') : 1 + (C' - 1) / ((0 : ℕ) + 2) < C' := by
  norm_num; linarith

/-- If `X` is a locally compact Polish metric space and `G ≤ LatticeIsometry C₀(X, ℝ)` is
relatively SOT-closed, acts locally equicontinuously on `X`, and has nowhere-dense orbits, then
for every `C > 1` there exists an equivalent lattice norm `N` on `C₀(X, ℝ)` with
`‖·‖ ≤ N ≤ C‖·‖` whose full lattice isometry group equals `G` (via conjugation). -/
theorem exists_renorming_isLatticeEquivNorm_eq_isom {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [PolishSpace X] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_closed : IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x))
    (hG_eq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {C : ℝ} (hC : 1 < C) :
    ∃ (N : Seminorm ℝ C₀(X, ℝ)) (hN : IsLatticeEquivNorm N),
      (∀ f : C₀(X, ℝ), ‖f‖ ≤ N f ∧ N f ≤ C * ‖f‖) ∧
      Set.range (fun g : G ↦ RenormedLattice.latticeEquivConj N hN g.1.toLatticeEquiv) =
        Set.range (LatticeIsometry.toLatticeEquiv :
          LatticeIsometry (RenormedLattice N hN) → LatticeEquiv (RenormedLattice N hN)) := by
  by_cases hne : Nonempty X
  · let C' : ℝ := min C (11 / 10)
    have hC' : 1 < C' := lt_min hC (by norm_num)
    have hC'_le : C' ≤ 11 / 10 := min_le_right _ _
    have hC'_le_C : C' ≤ C := min_le_left _ _
    let lam : ℕ → ℝ := fun j ↦ 1 + (C' - 1) / ((j : ℝ) + 2)
    have hlam_strict : StrictAnti lam := lamSeq_strictAnti hC'
    have hlam_tend : Tendsto lam atTop (𝓝 1) := lamSeq_tendsto C'
    have hlam_bounds : ∀ j : ℕ, 1 < lam j ∧ lam j ≤ 11 / 10 := lamSeq_bounds hC' hC'_le
    have hlam_nn : ∀ j : ℕ, 0 ≤ lam j := fun j ↦ le_trans zero_le_one (hlam_bounds j).1.le
    have hlam_ge : ∀ j : ℕ, 1 ≤ lam j := fun j ↦ (hlam_bounds j).1.le
    have hlam0 : lam 0 < C' := by simpa only [lam, Nat.cast_zero] using lamSeq_zero_lt hC'
    obtain ⟨t₀, ht₀_dense, hdisj⟩ := exists_dense_seq_disjoint_orbitClosure G hG_eq hnd
    obtain ⟨G', hG'_count, hG'_dense⟩ := exists_countable_dense_subgroup G
    obtain ⟨L, b, c, hcomb⟩ := exists_combinatorialMap G G' hG'_count t₀ hlam_strict.antitone hlam0
    let N : Seminorm ℝ C₀(X, ℝ) := tripleNorm hcomb hlam_nn
    let hN : IsLatticeEquivNorm N := isLatticeEquivNorm_tripleNorm hcomb hlam_nn hlam_ge ht₀_dense
    refine ⟨N, hN, fun f ↦ ⟨norm_le_tripleNorm hcomb hlam_nn hlam_ge ht₀_dense f,
      (tripleNorm_le_mul_norm hcomb hlam_nn f).trans
        (mul_le_mul_of_nonneg_right hC'_le_C (norm_nonneg f))⟩, Set.ext fun U ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨g, rfl⟩
      exact (RenormedLattice.mem_range_latticeIsometry_conj_iff N hN g.1.toLatticeEquiv).mpr
        (tripleNorm_map_of_mem hcomb hlam_nn hG'_dense g)
    · rintro ⟨T, rfl⟩
      let T₀ : LatticeEquiv C₀(X, ℝ) :=
        (RenormedLattice.latticeEquivConj N hN).symm T.toLatticeEquiv
      let φ : X ≃ₜ X := T₀.latticeHomeomorph
      have hw_one : T₀.latticeWeight = 1 :=
        (latticeEquiv_weight_eq_one_of_renormed hcomb hlam_nn (hN := hN) hlam_strict hlam_tend
          ht₀_dense hG'_dense hdisj hnd T).1
      let S : LatticeIsometry C₀(X, ℝ) := compHomeomorphLatticeIsometry φ
      have hS_eq : S.toLatticeEquiv = T₀ := LatticeEquiv.ext fun f ↦ ZeroAtInftyContinuousMap.ext
        fun x ↦ by
          change S f x = T₀ f x
          rw [S.apply_eq_comp_latticeHomeomorph, T₀.apply_eq_latticeWeight_mul, hw_one,
            FunLike.coe_one, Pi.one_apply, one_mul,
            LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry]
      have hS_conj : RenormedLattice.latticeEquivConj N hN S.toLatticeEquiv = T.toLatticeEquiv := by
        rw [hS_eq]; exact (RenormedLattice.latticeEquivConj N hN).apply_symm_apply T.toLatticeEquiv
      have hg_ex : ∀ m : ℕ, ∃ g : G,
          dist (tupleAct g.1 (prefixTuple t₀ (m + 1))) (φ ∘ prefixTuple t₀ (m + 1)) <
            1 / ((m : ℝ) + 1) := fun m ↦ by
        have hnt : IsNTildeTuple G t₀ 0 (m + 1) (prefixTuple t₀ (m + 1)) :=
          ⟨Nat.le_add_left 1 m, fun k ↦ by
            simpa only [Nat.zero_add, prefixTuple_apply] using self_mem_ptOrbitClosure G (t₀ k.1)⟩
        have hmem := latticeHomeomorph_comp_mem_orbitClosure hcomb hlam_nn (hN := hN) hlam_strict
          hlam_tend hlam_bounds ht₀_dense hG'_dense hG_eq hdisj hnd T hnt
        obtain ⟨_, ⟨g, rfl⟩, hd⟩ :=
          Metric.mem_closure_iff.mp ((orbitClosure_def G _).symm ▸ hmem) (1 / ((m : ℝ) + 1))
            (by positivity)
        exact ⟨g, by rw [dist_comm]; exact hd⟩
      choose g hg_dist using hg_ex
      have hpt_t₀ : ∀ k : ℕ, Tendsto
          (fun m ↦ (g m : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph (t₀ k))
          atTop (𝓝 (φ (t₀ k))) :=
        fun k ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
          obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
          refine ⟨max M k, fun m hm ↦ ?_⟩
          have hk_lt : k < m + 2 := by omega
          have hcoord := (dist_pi_lt_iff (by positivity)).mp (hg_dist m) ⟨k, hk_lt⟩
          have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
            gcongr; exact_mod_cast le_trans (le_max_left M k) hm
          exact hcoord.trans_le (hdiv.trans hM.le)
      have heq_univ : EquicontinuousOn
          (fun m : ℕ ↦ ((g m : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)) Set.univ :=
        (isLocallyEquicontinuous_iff_equicontinuous.mp (hG_eq.comp_index g)).equicontinuousOn
          Set.univ
      have hpt : ∀ x : X, Tendsto
          (fun m ↦ (g m : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph x) atTop (𝓝 (φ x)) :=
        fun x ↦ EquicontinuousOn.tendsto_of_dense (U := Set.range t₀) heq_univ
          φ.continuous.continuousOn (Set.subset_univ _) (by rw [ht₀_dense.closure_eq])
          (by rintro _ ⟨k, rfl⟩; exact hpt_t₀ k) (Set.mem_univ x)
      have hunif : ∀ K : Set X, IsCompact K →
          TendstoUniformlyOn (fun m x ↦ (g m : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph x)
            S.latticeHomeomorph atTop K := fun K hK ↦ by
        rw [LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry]
        exact EquicontinuousOn.tendstoUniformlyOn_of_dense ((hG_eq.comp_index g) K hK) hK
          φ.continuous.continuousOn Subset.rfl subset_closure fun x _ ↦ hpt x
      have hsot : Tendsto (fun m ↦ (g m : LatticeIsometry C₀(X, ℝ))) atTop (𝓝 S) :=
        (tendsto_sot_iff_latticeIsometry_of_isLocallyEquicontinuous_inv
          ((isLocallyEquicontinuous_symm_of_subgroup hG_eq).comp_index g)).mpr hunif
      have hS_mem : S ∈ G := hG_closed.mem_of_tendsto hsot (Eventually.of_forall fun m ↦ (g m).2)
      exact ⟨⟨S, hS_mem⟩, hS_conj⟩
  · have : IsEmpty X := not_nonempty_iff.mp hne
    have : Subsingleton C₀(X, ℝ) := ⟨fun f g ↦ ZeroAtInftyContinuousMap.ext fun x ↦ isEmptyElim x⟩
    have hN0 : IsLatticeEquivNorm (normSeminorm ℝ C₀(X, ℝ)) :=
      ⟨fun _ _ _ ↦ by simp [Subsingleton.elim _ (0 : C₀(X, ℝ))],
        1, C, zero_lt_one, fun f ↦ by simp [Subsingleton.elim f 0]⟩
    refine ⟨normSeminorm ℝ C₀(X, ℝ), hN0, fun f ↦ by simp [Subsingleton.elim f 0],
      Set.ext fun U ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨g, rfl⟩
      exact (RenormedLattice.mem_range_latticeIsometry_conj_iff _ hN0 _).mpr fun x ↦ by
        simp [Subsingleton.elim x 0]
    · rintro ⟨T, rfl⟩
      have : Subsingleton (RenormedLattice (normSeminorm ℝ C₀(X, ℝ)) hN0) :=
        ⟨fun a b ↦ RenormedLattice.ext (Subsingleton.elim _ _)⟩
      have hT1 : T.toLatticeEquiv =
          RenormedLattice.latticeEquivConj _ hN0 (1 : LatticeIsometry C₀(X, ℝ)).toLatticeEquiv :=
        LatticeEquiv.ext fun y ↦ Subsingleton.elim _ _
      exact ⟨1, hT1.symm⟩

/-- Direct `C₀(X, ℝ)` characterization `range G = {T | ∀ f, N (T f) = N f}` via
`exists_renorming_isLatticeEquivNorm_eq_isom`. -/
theorem exists_renorming_eq_latticeEquiv_range {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [PolishSpace X] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_closed : IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x))
    (hG_eq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {C : ℝ} (hC : 1 < C) :
    ∃ (N : Seminorm ℝ C₀(X, ℝ)), IsLatticeEquivNorm N ∧
      (∀ f : C₀(X, ℝ), ‖f‖ ≤ N f ∧ N f ≤ C * ‖f‖) ∧
      Set.range (fun g : G ↦ g.1.toLatticeEquiv) =
        {T : LatticeEquiv C₀(X, ℝ) | ∀ f, N (T f) = N f} :=
  by
    obtain ⟨N, hN, hbounds, hrange⟩ :=
      exists_renorming_isLatticeEquivNorm_eq_isom G hG_closed hnd hG_eq hC
    refine ⟨N, hN, hbounds, Set.ext fun T ↦ ?_⟩
    rw [← (RenormedLattice.latticeEquivConj N hN).injective.mem_set_image, ← Set.range_comp,
      Function.comp_def]
    change RenormedLattice.latticeEquivConj N hN T ∈
      Set.range (fun g : G ↦ RenormedLattice.latticeEquivConj N hN g.1.toLatticeEquiv) ↔
        ∀ f : C₀(X, ℝ), N (T f) = N f
    rw [hrange, RenormedLattice.mem_range_latticeIsometry_conj_iff]

/-- Subgroup inclusion `subgroupInclusion G` is a display whenever `G ≤ LatticeIsometry C₀(X, ℝ)`
is relatively SOT-closed, locally equicontinuous, and has nowhere-dense orbits. -/
theorem hasDisplay_of_isClosed_isLocallyEquicontinuous {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [PolishSpace X] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_closed : IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x))
    (hG_eq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X))) :
    HasDisplay (subgroupInclusion G) := by
  obtain ⟨N, hN, _, hrange⟩ :=
    exists_renorming_isLatticeEquivNorm_eq_isom G hG_closed hnd hG_eq (by norm_num : (1 : ℝ) < 2)
  exact ⟨isTopologicallyFaithful_subgroupInclusion G, N, hN, hrange⟩

/-- `G` is displayable on `C₀(X, ℝ)` whenever `G ≤ LatticeIsometry C₀(X, ℝ)` is relatively
SOT-closed, locally equicontinuous, and has nowhere-dense orbits. -/
theorem isDisplayableOn_of_isClosed_isLocallyEquicontinuous {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [PolishSpace X] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_closed : IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x))
    (hG_eq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X))) :
    IsDisplayableOn G C₀(X, ℝ) :=
  ⟨subgroupInclusion G,
    hasDisplay_of_isClosed_isLocallyEquicontinuous G hG_closed hnd hG_eq⟩

end MainTheorem

end Papers.arxiv_2405_11148

end
