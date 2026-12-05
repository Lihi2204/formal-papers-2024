module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han,
   "$r$-Minimal Codes with Respect to Rank Metric", arXiv:2408.15592 (v1),
   https://arxiv.org/abs/2408.15592, DOI:
   https://doi.org/10.1109/tit.2025.3585604. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearSet.Evasive
public import Papers.arxiv_2408_15592.EvasiveSubspaces
public import Papers.arxiv_2408_15592.QBinomialBounds
public import Papers.arxiv_2408_15592.RankAttainment
public import Papers.arxiv_2408_15592.RankSupport

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dual.Lemmas
import Papers.arxiv_2408_15592.LatticeMinimal

/-!
# Linear Cutting $r$-Blocking Sets, Subspace Avoidance, and Linearity Index

This module formalizes Sections 4.1 and 4.2 of Yang Xu, Haibin Kan, and Guangyue Han,
*$r$-Minimal Codes with Respect to Rank Metric*:

1. **Canonical bridge (`isEvasive_natCast_iff_projectivization_isEvasive`)**:
   equivalence between `IsEvasive` at a nonnegative integer threshold `(b : ℤ)` and
   `Projectivization.IsEvasive` over a finite-dimensional extension `E / F`.
2. **Subspace avoidance, complementary sum, and maximum subcode rank weight**:
   * For `A ≤_F Y` with `dim_F A ≤ [E : F] · t`, existence of a `(k - t)`-dimensional
     `E`-subspace `V ≤_E Y` disjoint from `A` (`exists_disjoint_subspace_of_finrank_le_mul`,
     `exists_inter_eq_singleton_zero_subspace_of_finrank_le_mul`).
   * For `B ≤_F Y` with `[E : F] · t ≤ dim_F B`, existence of a `(k - t)`-dimensional
     `E`-subspace `W ≤_E Y` with `B ⊔ W = ⊤` (`exists_sup_eq_top_subspace_of_mul_le_finrank`).
   * Attainment and supremum formula `max_{D ≤_E C, dim_E D = s} wt(D) = min(m s, wt(C))`
     (`rankWeight_subcode_le_min`, `exists_subcode_rankWeight_eq_min`,
     `sSup_rankWeight_subcode_eq_min`).
   * Finite-field subset avoidance bound under scalar stabilizer size `w`
     (`exists_subspace_inter_eq_singleton_zero_of_natCard_mul_le`,
     `exists_subspace_inter_eq_singleton_zero_of_natCard_le`).
3. **Linearity index and characterizations of linear cutting $r$-blocking sets**:
   * Linearity index `linearityIndex E A = max {dim_E V | V ≤_E Y, V ⊆ A}` and order API.
   * Three-way equivalence between `IsCuttingBlockingSet E A r`, sum dimension lower bounds,
     and `(k - r - 1, dim_F A - m r - 1)`-evasiveness (`isCuttingBlockingSet_subspace_tfae`).
   * Trace-duality lower bound `s ≤ linearityIndex E B` when `dim_F B ≥ k (m - 1) + s`
     (`le_linearityIndex_of_finrank_ge`, `exists_subspace_subset_of_finrank_ge`).
   * Dimension lower bounds for linear cutting $r$-blocking sets from evasive upper bounds and
     from `linearityIndex` (`finrank_ge_add_one_of_isEvasive_upper_bound`,
     `isCuttingBlockingSet_sub_one_iff_finrank`,
     `isCuttingBlockingSet_iff_linearityIndex_le_of_finrank_eq`,
     `mul_add_le_finrank_of_isCuttingBlockingSet`,
     `mul_add_one_le_finrank_of_isCuttingBlockingSet`).

## Source correspondence

* `main.tex`:
  * Section 4.1 (lines 689–736): Theorem 4.1(1)–(2) and Proposition 4.1.
  * Section 4.2 (lines 742–818): equation (4.1) (`linearityIndex`), Theorem 4.2,
    Proposition 4.2, Corollary 4.1, and Corollary 4.2(1)–(4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_15592

open scoped Pointwise

/-! ### Canonical bridge for `IsEvasive` -/

section EvasiveBridge

variable {F E Y : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [AddCommGroup Y] [Module F Y] [Module E Y] [IsScalarTower F E Y] [FiniteDimensional E Y]

/-- At a natural-number intersection bound `(b : ℤ)`, `IsEvasive E J h (b : ℤ)` coincides with
`Projectivization.IsEvasive E h b J`. -/
theorem isEvasive_natCast_iff_projectivization_isEvasive {J : Submodule F Y} {h b : ℕ} :
    IsEvasive E J h (b : ℤ) ↔ Projectivization.IsEvasive E h b J := by
  have : FiniteDimensional F Y := FiniteDimensional.trans F E Y
  rw [isEvasive_iff, Projectivization.isEvasive_iff]
  refine and_congr Iff.rfl ⟨fun hM W _ hW ↦ ⟨inferInstance, ?_⟩, fun hW M hM ↦ ?_⟩
  · rw [inf_comm]
    exact Int.ofNat_le.mp (hM W hW)
  · have hle := (hW M inferInstance hM).2
    rw [inf_comm] at hle
    exact Int.ofNat_le.mpr hle

end EvasiveBridge


/-! ### Subspace avoidance, complementary sums, and maximum subcode rank weights -/

section SubspaceAvoidance

variable {F E Y : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [AddCommGroup Y] [Module F Y] [Module E Y] [IsScalarTower F E Y] [FiniteDimensional E Y]

omit [FiniteDimensional F E] [FiniteDimensional E Y] in
private lemma disjoint_restrictScalars_iff_inter_eq_singleton_zero
    {A : Submodule F Y} {V : Submodule E Y} :
    Disjoint A (V.restrictScalars F) ↔ (A : Set Y) ∩ (V : Set Y) = {0} := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  constructor
  · intro h
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    exact ⟨fun ⟨hxA, hxV⟩ ↦ h x ⟨hxA, hxV⟩, fun hx ↦ hx ▸ ⟨A.zero_mem, V.zero_mem⟩⟩
  · intro h x ⟨hxA, hxV⟩
    have hx : x ∈ (A : Set Y) ∩ (V : Set Y) := ⟨hxA, hxV⟩
    rwa [h, Set.mem_singleton_iff] at hx

private lemma exists_codim_one_disjoint_of_span_eq_top {w : ℕ} (hw : 1 ≤ w)
    {A : Submodule F (Fin w → E)} (hA : Module.finrank F A ≤ Module.finrank F E)
    (hspan : Submodule.span E (A : Set (Fin w → E)) = ⊤) :
    ∃ I : Submodule E (Fin w → E),
      Module.finrank E I = w - 1 ∧ Disjoint A (I.restrictScalars F) := by
  set m := Module.finrank F E
  set d := Module.finrank F A
  let bA : Module.Basis (Fin d) F A := Module.finBasis F A
  let G : Matrix (Fin w) (Fin m) E :=
    Matrix.of fun i j ↦ if h : j.1 < d then (bA ⟨j.1, h⟩ : Fin w → E) i else 0
  have hcol : Submodule.span F (Set.range G.col) = A := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      by_cases hj : j.1 < d
      · have hcol_eq : G.col j = (bA ⟨j.1, hj⟩ : Fin w → E) := by
          ext i; simp [G, Matrix.col, hj]
        rw [hcol_eq]
        exact (bA ⟨j.1, hj⟩).2
      · have hcol_eq : G.col j = 0 := by ext i; simp [G, Matrix.col, hj]
        rw [hcol_eq]
        exact A.zero_mem
    · intro x hx
      have hrepr : x = ∑ t : Fin d, bA.repr ⟨x, hx⟩ t • (bA t : Fin w → E) := by
        have h := (congrArg Subtype.val (bA.sum_repr ⟨x, hx⟩)).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h
      rw [hrepr]
      refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨⟨t.1, t.2.trans_le hA⟩, ?_⟩
      ext i
      simp [G, Matrix.col, t.2]
  let C : Submodule E (Fin m → E) := G.generatedBy
  obtain ⟨α, hαC, hαsupp⟩ := RankMetric.exists_word_rowSupport_eq_rankSupport (le_refl m) C
  have hα0 : α ≠ 0 := by
    intro h0
    have hbot : RankMetric.rankSupport F (C : Set (Fin m → E)) = ⊥ := by
      rw [← hαsupp, h0, RankMetric.rowSupport_zero]
    have hwt : RankMetric.rankWeight F (C : Set (Fin m → E)) = 0 := by
      rw [RankMetric.rankWeight_def, hbot, finrank_bot]
    rw [RankMetric.rankWeight_generatedBy, hcol, Submodule.finrank_eq_zero] at hwt
    rw [hwt, Submodule.bot_coe, Submodule.span_zero_singleton] at hspan
    have hw0 : w = 0 := by
      have h := congrArg (fun S : Submodule E (Fin w → E) ↦ Module.finrank E S) hspan
      simpa [finrank_bot, finrank_top, Module.finrank_fin_fun] using h.symm
    omega
  obtain ⟨γ, hγG⟩ := Matrix.mem_generatedBy_iff.mp hαC
  have hγ0 : γ ≠ 0 := by
    intro h0
    apply hα0
    rw [← hγG, h0, Matrix.zero_vecMul]
  let P : Submodule E (Fin w → E) := Submodule.span E {γ}
  have hPdim : Module.finrank E P = 1 := finrank_span_singleton hγ0
  let I : Submodule E (Fin w → E) := P.euclideanDual
  have hIdim : Module.finrank E I = w - 1 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual P
    rw [Fintype.card_fin, hPdim] at hsum
    dsimp only [I]
    omega
  have hsupp_le :
      RankMetric.rankSupport F (Submodule.map G.vecMulLinear ⊤ : Set (Fin m → E)) ≤
        RankMetric.rankSupport F (Submodule.map G.vecMulLinear P : Set (Fin m → E)) := by
    have htop_map : Submodule.map G.vecMulLinear (⊤ : Submodule E (Fin w → E)) = C := by
      rw [Submodule.map_top, ← Matrix.generatedBy_def]
    have hαP : α ∈ P.map G.vecMulLinear :=
      ⟨γ, Submodule.subset_span rfl, hγG⟩
    rw [htop_map, ← hαsupp]
    exact RankMetric.rowSupport_le_rankSupport hαP
  have hle_bot :=
    (RankMetric.rankSupport_map_vecMulLinear_le_iff (F := F) G P ⊤).mp hsupp_le
  rw [Submodule.euclideanDual_top_eq_bot, hcol] at hle_bot
  refine ⟨I, hIdim, ?_⟩
  rw [disjoint_iff, eq_bot_iff, inf_comm]
  exact hle_bot

/-- If `Module.finrank E Y = k`, `t ≤ k`, and `A : Submodule F Y` has
`Module.finrank F A ≤ Module.finrank F E * t`, then there exists a `(k - t)`-dimensional
`E`-subspace `V ≤ Y` disjoint from `A`. -/
theorem exists_disjoint_subspace_of_finrank_le_mul {k t : ℕ} (hk : Module.finrank E Y = k)
    (ht : t ≤ k) {A : Submodule F Y} (hA : Module.finrank F A ≤ Module.finrank F E * t) :
    ∃ V : Submodule E Y, Module.finrank E V = k - t ∧ Disjoint A (V.restrictScalars F) := by
  have : FiniteDimensional F Y := FiniteDimensional.trans F E Y
  set m := Module.finrank F E
  have hm_pos : 1 ≤ m := Module.finrank_pos
  have hYdim : Module.finrank F Y = m * k := by
    rw [← Module.finrank_mul_finrank F E Y, hk]
  induction t generalizing A with
  | zero =>
    have hA0 : A = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    refine ⟨⊤, by rw [finrank_top, hk, Nat.sub_zero], ?_⟩
    rw [hA0]
    exact disjoint_bot_left
  | succ t ih =>
    have hBtop : m * (t + 1) ≤ Module.finrank F (⊤ : Submodule F Y) := by
      rw [finrank_top, hYdim]
      exact Nat.mul_le_mul_left m ht
    obtain ⟨B, hAB, _, hBdim⟩ :=
      exists_le_and_le_and_finrank_eq (le_top : A ≤ ⊤) hA hBtop
    obtain ⟨H, hHB, hHdim⟩ :=
      Submodule.exists_le_and_finrank_eq B (show m * t ≤ Module.finrank F B by
        rw [hBdim]; exact Nat.mul_le_mul_left m (Nat.le_succ t))
    obtain ⟨M, hMdim, hHM_disj⟩ := ih (Nat.le_of_succ_le ht) hHdim.le
    have hMF_dim : Module.finrank F ↥(M.restrictScalars F) = m * (k - t) :=
      (Module.finrank_mul_finrank F E M).symm.trans (by rw [hMdim])
    have hHM_top : H ⊔ M.restrictScalars F = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H (M.restrictScalars F)
      rw [hHM_disj.eq_bot, finrank_bot, add_zero, hHdim, hMF_dim] at hgrass
      rw [hYdim]
      have hmul : m * t + m * (k - t) = m * k := by
        rw [← mul_add, Nat.add_sub_of_le (Nat.le_of_succ_le ht)]
      exact hgrass.trans hmul
    have hBM_top : B ⊔ M.restrictScalars F = ⊤ :=
      top_unique (hHM_top ▸ sup_le_sup_right hHB _)
    set K : Submodule F Y := B ⊓ M.restrictScalars F
    have hKdim : Module.finrank F K = m := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq B (M.restrictScalars F)
      change Module.finrank F ↥(B ⊔ M.restrictScalars F) + Module.finrank F K = _ at hgrass
      rw [hBM_top, finrank_top, hYdim, hBdim, hMF_dim] at hgrass
      have hmul : m * (t + 1) + m * (k - t) = m * k + m := by
        have hk_eq : (t + 1) + (k - t) = k + 1 := by omega
        calc m * (t + 1) + m * (k - t)
            = m * ((t + 1) + (k - t)) := (mul_add m _ _).symm
          _ = m * (k + 1) := by rw [hk_eq]
          _ = m * k + m := by ring
      omega
    let X : Submodule E Y := Submodule.span E (K : Set Y)
    have hXM : X ≤ M := Submodule.span_le.mpr fun _ hx ↦ hx.2
    have hKX : K ≤ X.restrictScalars F := fun _ hx ↦ Submodule.subset_span hx
    set w := Module.finrank E X
    have hw_pos : 1 ≤ w := by
      refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hw0 ↦ ?_)
      have hXbot : X = ⊥ := Submodule.finrank_eq_zero.mp hw0
      have hKbot : K = ⊥ := le_bot_iff.mp (by simpa [hXbot] using hKX)
      rw [hKbot, finrank_bot] at hKdim
      omega
    let K_X : Submodule F X := K.comap (X.subtype.restrictScalars F)
    have hKX_map : K_X.map (X.subtype.restrictScalars F) = K := by
      ext y
      simp only [K_X, Submodule.mem_map, Submodule.mem_comap, LinearMap.restrictScalars_apply,
        Submodule.coe_subtype]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨⟨y, hKX hy⟩, hy, rfl⟩⟩
    have hKX_dim : Module.finrank F K_X = m := by
      have hinj : Function.Injective (X.subtype.restrictScalars F) := Subtype.val_injective
      rw [← hKdim, ← hKX_map]
      exact (Submodule.equivMapOfInjective (X.subtype.restrictScalars F) hinj K_X).finrank_eq
    have hKX_span : Submodule.span E (K_X : Set X) = ⊤ := by
      apply Submodule.map_injective_of_injective X.injective_subtype
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
      have himg : X.subtype '' (K_X : Set X) = (K : Set Y) := by
        ext y
        simp only [Set.mem_image, SetLike.mem_coe, Submodule.coe_subtype, K_X,
          Submodule.mem_comap, LinearMap.restrictScalars_apply]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨⟨y, hKX hy⟩, hy, rfl⟩⟩
      rw [himg]
    let eX : X ≃ₗ[E] (Fin w → E) := (Module.finBasis E X).equivFun
    let K' : Submodule F (Fin w → E) := K_X.map (eX.restrictScalars F).toLinearMap
    have hK'_dim : Module.finrank F K' ≤ m :=
      ((LinearEquiv.finrank_map_eq (eX.restrictScalars F) K_X).trans hKX_dim).le
    have hK'_span : Submodule.span E (K' : Set (Fin w → E)) = ⊤ := by
      have himg : (K' : Set (Fin w → E)) = eX.toLinearMap '' (K_X : Set X) := by ext v; simp [K']
      rw [himg, ← Submodule.map_span, hKX_span, Submodule.map_top,
        LinearMap.range_eq_top.mpr eX.surjective]
    obtain ⟨I', hI'_dim, hI'_disj⟩ :=
      exists_codim_one_disjoint_of_span_eq_top hw_pos hK'_dim hK'_span
    let I_X : Submodule E X := I'.map eX.symm.toLinearMap
    let I : Submodule E Y := I_X.map X.subtype
    have hIX : I ≤ X := Submodule.map_subtype_le X I_X
    have hI_dim : Module.finrank E I = w - 1 := by
      rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq, hI'_dim]
    have hKI_disj : Disjoint K (I.restrictScalars F) := by
      rw [disjoint_iff, eq_bot_iff]
      rintro y ⟨hyK, hyI⟩
      change y ∈ I at hyI
      rw [Submodule.mem_map] at hyI
      obtain ⟨x, hxIX, rfl⟩ := hyI
      rw [Submodule.mem_map] at hxIX
      obtain ⟨z, hzI', rfl⟩ := hxIX
      have hzK' : z ∈ K' := by
        refine ⟨eX.symm z, hyK, ?_⟩
        simp
      have hz0 : z ∈ K' ⊓ I'.restrictScalars F := ⟨hzK', hzI'⟩
      rw [hI'_disj.eq_bot, Submodule.mem_bot] at hz0
      simp [hz0]
    obtain ⟨W₀, hXW₀_sup, hXW₀_disj⟩ := exists_sup_eq_and_disjoint_of_le hXM
    have hW₀M : W₀ ≤ M := le_sup_right.trans hXW₀_sup.le
    let V : Submodule E Y := I ⊔ W₀
    have hVM : V ≤ M := sup_le (hIX.trans hXM) hW₀M
    have hIW₀_disj : Disjoint I W₀ := hXW₀_disj.mono_left hIX
    have hV_dim : Module.finrank E V = k - (t + 1) := by
      have hg1 := Submodule.finrank_sup_add_finrank_inf_eq X W₀
      rw [hXW₀_sup, hXW₀_disj.eq_bot, finrank_bot, add_zero, hMdim] at hg1
      have hg2 := Submodule.finrank_sup_add_finrank_inf_eq I W₀
      rw [hIW₀_disj.eq_bot, finrank_bot, add_zero, hI_dim] at hg2
      change Module.finrank E V = w - 1 + Module.finrank E W₀ at hg2
      omega
    have hBV_disj : Disjoint B (V.restrictScalars F) := by
      rw [disjoint_iff, eq_bot_iff]
      rintro y ⟨hyB, hyV⟩
      have hyM : y ∈ M := hVM hyV
      have hyK : y ∈ K := ⟨hyB, hyM⟩
      change y ∈ V at hyV
      rw [Submodule.mem_sup] at hyV
      obtain ⟨i, hiI, w₀, hw₀, rfl⟩ := hyV
      have hw₀X : w₀ ∈ X := by
        have h1 : w₀ = (i + w₀) - i := by abel
        rw [h1]
        exact X.sub_mem (hKX hyK) (hIX hiI)
      have hw₀0 : w₀ = 0 := by
        have hmem : w₀ ∈ X ⊓ W₀ := ⟨hw₀X, hw₀⟩
        rwa [hXW₀_disj.eq_bot, Submodule.mem_bot] at hmem
      rw [hw₀0, add_zero] at hyK ⊢
      have hi0 : i ∈ K ⊓ I.restrictScalars F := ⟨hyK, hiI⟩
      rwa [hKI_disj.eq_bot, Submodule.mem_bot] at hi0
    exact ⟨V, hV_dim, hBV_disj.mono_left hAB⟩

/-- Set-intersection formulation of `exists_disjoint_subspace_of_finrank_le_mul`. -/
theorem exists_inter_eq_singleton_zero_subspace_of_finrank_le_mul {k t : ℕ}
    (hk : Module.finrank E Y = k) (ht : t ≤ k) {A : Submodule F Y}
    (hA : Module.finrank F A ≤ Module.finrank F E * t) :
    ∃ V : Submodule E Y, Module.finrank E V = k - t ∧ (A : Set Y) ∩ (V : Set Y) = {0} := by
  obtain ⟨V, hVdim, hdisj⟩ := exists_disjoint_subspace_of_finrank_le_mul hk ht hA
  exact ⟨V, hVdim, disjoint_restrictScalars_iff_inter_eq_singleton_zero.mp hdisj⟩

/-- If `Module.finrank E Y = k`, `t ≤ k`, and `B : Submodule F Y` satisfies
`Module.finrank F E * t ≤ Module.finrank F B`, then there exists a `(k - t)`-dimensional
`E`-subspace `W ≤ Y` with `B ⊔ W.restrictScalars F = ⊤`. -/
theorem exists_sup_eq_top_subspace_of_mul_le_finrank {k t : ℕ} (hk : Module.finrank E Y = k)
    (ht : t ≤ k) {B : Submodule F Y} (hB : Module.finrank F E * t ≤ Module.finrank F B) :
    ∃ W : Submodule E Y, Module.finrank E W = k - t ∧ B ⊔ W.restrictScalars F = ⊤ := by
  have : FiniteDimensional F Y := FiniteDimensional.trans F E Y
  obtain ⟨A, hAB, hAdim⟩ := Submodule.exists_le_and_finrank_eq B hB
  obtain ⟨W, hWdim, hdisj⟩ := exists_disjoint_subspace_of_finrank_le_mul hk ht hAdim.le
  have hWF_dim : Module.finrank F ↥(W.restrictScalars F) = Module.finrank F E * (k - t) :=
    (Module.finrank_mul_finrank F E W).symm.trans (by rw [hWdim])
  have hAW_top : A ⊔ W.restrictScalars F = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A (W.restrictScalars F)
    rw [hdisj.eq_bot, finrank_bot, add_zero, hAdim, hWF_dim] at hgrass
    have hYdim : Module.finrank F Y = Module.finrank F E * k := by
      rw [← Module.finrank_mul_finrank F E Y, hk]
    rw [hYdim]
    exact hgrass.trans (by rw [← mul_add, Nat.add_sub_of_le ht])
  exact ⟨W, hWdim, top_unique (hAW_top ▸ sup_le_sup_right hAB _)⟩

end SubspaceAvoidance


section MaxSubcodeRankWeight

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- Every `s`-dimensional `E`-subcode `D ≤ C` has rank weight at most
`min (Module.finrank F E * s) (RankMetric.rankWeight F C)`. -/
theorem rankWeight_subcode_le_min {n s : ℕ} {C D : Submodule E (Fin n → E)}
    (hDC : D ≤ C) (hDs : Module.finrank E D = s) :
    RankMetric.rankWeight F (D : Set (Fin n → E)) ≤
      min (Module.finrank F E * s) (RankMetric.rankWeight F (C : Set (Fin n → E))) := by
  refine le_min ?_ (RankMetric.rankWeight_mono hDC)
  obtain ⟨G, hG, _⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix D
  calc RankMetric.rankWeight F (D : Set (Fin n → E))
      ≤ Module.finrank F D := RankMetric.rankWeight_le_finrank rfl hG
    _ = Module.finrank F E * s := by rw [← Module.finrank_mul_finrank F E D, hDs]

/-- For an `[n, k]` code `C ≤ E^n` and `s ≤ k`, there exists an `s`-dimensional `E`-subcode
`D ≤ C` attaining `RankMetric.rankWeight F D = min (Module.finrank F E * s) (rankWeight F C)`. -/
theorem exists_subcode_rankWeight_eq_min {k n s : ℕ} {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = k) (hs : s ≤ k) :
    ∃ D : Submodule E (Fin n → E),
      D ≤ C ∧ Module.finrank E D = s ∧
        RankMetric.rankWeight F (D : Set (Fin n → E)) =
          min (Module.finrank F E * s) (RankMetric.rankWeight F (C : Set (Fin n → E))) := by
  subst hC
  set k := Module.finrank E C
  set m := Module.finrank F E
  obtain ⟨G, hG, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hinj : Function.Injective G.vecMulLinear := by
    intro a b hab
    have h0 : Matrix.vecMul (a - b) G = 0 := by
      change G.vecMulLinear (a - b) = 0
      rw [map_sub, hab, sub_self]
    have hlin : ∑ i : Fin k, (a - b) i • G.row i = 0 := by
      ext j
      simpa only [Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] using congrFun h0 j
    have hcoeff := Fintype.linearIndependent_iff.mp hli (a - b) hlin
    ext i
    exact sub_eq_zero.mp (hcoeff i)
  set U : Submodule F (Fin k → E) := Submodule.span F (Set.range G.col)
  have hwtC : RankMetric.rankWeight F (C : Set (Fin n → E)) = Module.finrank F U := by
    rw [← hgen, RankMetric.rankWeight_generatedBy]
  have hk_space : Module.finrank E (Fin k → E) = k := Module.finrank_fin_fun E
  have hkF_space : Module.finrank F (Fin k → E) = m * k := by
    rw [← Module.finrank_mul_finrank F E (Fin k → E), hk_space]
  rcases le_or_gt (m * s) (Module.finrank F U) with hle | hgt
  · obtain ⟨V, hVdim, hUV_top⟩ :=
      exists_sup_eq_top_subspace_of_mul_le_finrank hk_space hs hle
    let B : Submodule E (Fin k → E) := V.euclideanDual
    have hBdual : B.euclideanDual = V := Submodule.euclideanDual_euclideanDual V
    have hBdim : Module.finrank E B = s := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual V
      rw [Fintype.card_fin, hVdim] at hsum
      dsimp only [B]
      omega
    let D : Submodule E (Fin n → E) := B.map G.vecMulLinear
    have hDC : D ≤ C := by
      rw [← hgen, Matrix.generatedBy_def]
      exact LinearMap.map_le_range
    have hDdim : Module.finrank E D = s :=
      (Submodule.equivMapOfInjective G.vecMulLinear hinj B).finrank_eq.symm.trans hBdim
    refine ⟨D, hDC, hDdim, ?_⟩
    rw [hwtC, Nat.min_eq_left hle, RankMetric.rankWeight_map_vecMulLinear, hBdual]
    change Module.finrank F U - Module.finrank F ↥(V.restrictScalars F ⊓ U) = m * s
    have hVF_dim : Module.finrank F ↥(V.restrictScalars F) = m * (k - s) :=
      (Module.finrank_mul_finrank F E V).symm.trans (by rw [hVdim])
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (V.restrictScalars F) U
    rw [sup_comm, hUV_top, finrank_top, hkF_space, hVF_dim] at hgrass
    have hmul : m * k - m * (k - s) = m * s := by
      have h1 : m * (k - s) + m * s = m * k := by
        rw [← mul_add, Nat.sub_add_cancel hs]
      omega
    omega
  · obtain ⟨W, hWdim, hUW_disj⟩ :=
      exists_disjoint_subspace_of_finrank_le_mul hk_space hs hgt.le
    let P : Submodule E (Fin k → E) := W.euclideanDual
    have hPdual : P.euclideanDual = W := Submodule.euclideanDual_euclideanDual W
    have hPdim : Module.finrank E P = s := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual W
      rw [Fintype.card_fin, hWdim] at hsum
      dsimp only [P]
      omega
    let Q : Submodule E (Fin n → E) := P.map G.vecMulLinear
    have hQC : Q ≤ C := by
      rw [← hgen, Matrix.generatedBy_def]
      exact LinearMap.map_le_range
    have hQdim : Module.finrank E Q = s :=
      (Submodule.equivMapOfInjective G.vecMulLinear hinj P).finrank_eq.symm.trans hPdim
    refine ⟨Q, hQC, hQdim, ?_⟩
    rw [hwtC, Nat.min_eq_right hgt.le, RankMetric.rankWeight_map_vecMulLinear, hPdual,
      inf_comm, hUW_disj.eq_bot, finrank_bot, Nat.sub_zero]

/-- Supremum formula for the maximum rank weight among `s`-dimensional subcodes of an `[n, k]`
code `C`. -/
theorem sSup_rankWeight_subcode_eq_min {k n s : ℕ} {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = k) (hs : s ≤ k) :
    sSup ((fun D : Submodule E (Fin n → E) ↦ RankMetric.rankWeight F (D : Set (Fin n → E))) ''
        {D | D ≤ C ∧ Module.finrank E D = s}) =
      min (Module.finrank F E * s) (RankMetric.rankWeight F (C : Set (Fin n → E))) := by
  set M := min (Module.finrank F E * s) (RankMetric.rankWeight F (C : Set (Fin n → E)))
  obtain ⟨D₀, hD₀C, hD₀s, hD₀wt⟩ := exists_subcode_rankWeight_eq_min (F := F) hC hs
  have hmem : M ∈ (fun D : Submodule E (Fin n → E) ↦
      RankMetric.rankWeight F (D : Set (Fin n → E))) '' {D | D ≤ C ∧ Module.finrank E D = s} :=
    ⟨D₀, ⟨hD₀C, hD₀s⟩, hD₀wt⟩
  have hbdd : BddAbove ((fun D : Submodule E (Fin n → E) ↦
      RankMetric.rankWeight F (D : Set (Fin n → E))) '' {D | D ≤ C ∧ Module.finrank E D = s}) :=
    ⟨M, fun _ ⟨D, ⟨hDC, hDs⟩, hw⟩ ↦ hw ▸ rankWeight_subcode_le_min hDC hDs⟩
  refine le_antisymm
    (csSup_le ⟨M, hmem⟩ fun _ ⟨D, ⟨hDC, hDs⟩, hw⟩ ↦ hw ▸ rankWeight_subcode_le_min hDC hDs)
    (le_csSup hbdd hmem)

end MaxSubcodeRankWeight


section FiniteFieldSubsetAvoidance

variable {P X : Type*} [Field P] [Fintype P] [AddCommGroup X] [Module P X] [FiniteDimensional P X]

omit [Fintype P] [FiniteDimensional P X] in
private lemma natCard_stabilizer_units_eq (H : Set X) :
    Nat.card (MulAction.stabilizer Pˣ H) = Nat.card {a : P // a ≠ 0 ∧ a • H = H} := by
  refine Nat.card_congr
    { toFun := fun ⟨u, hu⟩ ↦ ⟨(u : P), u.ne_zero, by
        simpa [MulAction.mem_stabilizer_iff, Units.smul_def] using hu⟩
      invFun := fun ⟨a, ha0, haH⟩ ↦ ⟨Units.mk0 a ha0, by
        rw [MulAction.mem_stabilizer_iff]
        simpa [Units.smul_def] using haH⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun ⟨a, _, _⟩ ↦ Subtype.ext rfl }

/-- Cleared-denominator finite-field subset avoidance bound: if `(0 : X) ∈ H`, `t ≤ k`, and
`Nat.card H * (q - 1) ≤ w * (q ^ (k + 1 - t) - 1)` where `w = |{a ∈ P \ {0} | a • H = H}|`,
then there exists a `t`-dimensional `P`-subspace `L ≤ X` with `H ∩ L = {0}`. -/
theorem exists_subspace_inter_eq_singleton_zero_of_natCard_mul_le {k t : ℕ}
    (hk : Module.finrank P X = k) (ht : t ≤ k) {H : Set X} (h0 : (0 : X) ∈ H)
    (hcard : Nat.card H * (Fintype.card P - 1) ≤
      Nat.card {a : P // a ≠ 0 ∧ a • H = H} * (Fintype.card P ^ (k + 1 - t) - 1)) :
    ∃ L : Submodule P X, Module.finrank P L = t ∧ H ∩ (L : Set X) = {0} := by
  classical
  have : Finite X := Module.finite_of_finite P
  have : Fintype X := Fintype.ofFinite X
  set q := Fintype.card P
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hXcard : Fintype.card X = q ^ k := by
    rw [Module.card_eq_pow_finrank (K := P), hk]
  induction t generalizing H with
  | zero =>
    refine ⟨⊥, finrank_bot P X, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_bot, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ by subst hx; exact ⟨h0, rfl⟩⟩
  | succ t ih =>
    set w := Nat.card {a : P // a ≠ 0 ∧ a • H = H}
    have hw_stab : Fintype.card (MulAction.stabilizer Pˣ H) = w := by
      rw [← Nat.card_eq_fintype_card, natCard_stabilizer_units_eq]
    have hw_pos : 1 ≤ w := by
      rw [← hw_stab]
      exact Fintype.card_pos
    have horb : Fintype.card (MulAction.orbit Pˣ H) * w = q - 1 := by
      rw [← hw_stab, MulAction.card_orbit_mul_card_stabilizer_eq_card_group, Fintype.card_units]
    let U : Set X := ⋃ S ∈ (Finset.univ : Finset (MulAction.orbit Pˣ H)), (S : Set X)
    have hU_eq : U = ⋃ u : Pˣ, (u • H : Set X) := by
      ext x
      simp only [U, Finset.mem_univ, Set.mem_iUnion, exists_true_left, Subtype.exists,
        MulAction.mem_orbit_iff]
      exact ⟨fun ⟨S, ⟨u, hu⟩, hx⟩ ↦ ⟨u, hu ▸ hx⟩, fun ⟨u, hx⟩ ↦ ⟨u • H, ⟨u, rfl⟩, hx⟩⟩
    have hH_ncard : H.ncard = Nat.card H := (Nat.card_coe_set_eq H).symm
    have hU_ncard_le : U.ncard ≤ Fintype.card (MulAction.orbit Pˣ H) * Nat.card H := by
      have h1 : U.ncard ≤
          ∑ S ∈ (Finset.univ : Finset (MulAction.orbit Pˣ H)), (S : Set X).ncard :=
        Finset.set_ncard_biUnion_le _ _
      have h2 : ∀ S : MulAction.orbit Pˣ H, (S : Set X).ncard = Nat.card H := by
        rintro ⟨S, hS⟩
        obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.mp hS
        change (u • H : Set X).ncard = Nat.card H
        have himg : (u • H : Set X) = (fun x : X ↦ u • x) '' H := rfl
        rw [himg, Set.ncard_image_of_injective H (MulAction.injective u), hH_ncard]
      simpa [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul] using h1
    have hU_lt : U.ncard < q ^ k := by
      have hk_sub : k + 1 - (t + 1) = k - t := by omega
      rw [hk_sub] at hcard
      have hpow_le : q ^ (k - t) ≤ q ^ k := Nat.pow_le_pow_right (by omega) (Nat.sub_le k t)
      have hmul1 : U.ncard * w ≤ Fintype.card (MulAction.orbit Pˣ H) * Nat.card H * w :=
        Nat.mul_le_mul_right w hU_ncard_le
      have hmul2 : Fintype.card (MulAction.orbit Pˣ H) * Nat.card H * w =
          Nat.card H * (q - 1) := by
        calc Fintype.card (MulAction.orbit Pˣ H) * Nat.card H * w
            = Nat.card H * (Fintype.card (MulAction.orbit Pˣ H) * w) := by ring
          _ = Nat.card H * (q - 1) := by rw [horb]
      have hmul3 : U.ncard * w ≤ w * (q ^ k - 1) := by
        have hsub : q ^ (k - t) - 1 ≤ q ^ k - 1 := Nat.sub_le_sub_right hpow_le 1
        exact (hmul1.trans_eq hmul2).trans (hcard.trans (Nat.mul_le_mul_left w hsub))
      have hle_qk1 : U.ncard ≤ q ^ k - 1 := by
        rw [mul_comm w] at hmul3
        exact Nat.le_of_mul_le_mul_right hmul3 hw_pos
      have hqk_pos : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
      omega
    have hU_ne_univ : U ≠ Set.univ := by
      intro huniv
      rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, hXcard] at hU_lt
      exact lt_irrefl _ hU_lt
    obtain ⟨z, hzU⟩ := Set.nonempty_compl.mpr hU_ne_univ
    rw [Set.mem_compl_iff, hU_eq, Set.mem_iUnion] at hzU
    push Not at hzU
    have hz_not_smul : ∀ {a : P}, a ≠ 0 → z ∉ a • H := fun {a} ha ↦ by
      simpa [Units.smul_def] using hzU (Units.mk0 a ha)
    have hz0 : z ≠ 0 := by
      intro h0z
      apply hz_not_smul (one_ne_zero (α := P))
      rw [one_smul, h0z]
      exact h0
    let I : Submodule P X := Submodule.span P {z}
    have hIdim : Module.finrank P I = 1 := finrank_span_singleton hz0
    have hHI : H ∩ (I : Set X) = {0} := by
      ext x
      simp only [I, Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_span_singleton,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hxH, b, hbz⟩ ↦ ?_, fun hx ↦ by subst hx; exact ⟨h0, 0, zero_smul P z⟩⟩
      by_cases hb : b = 0
      · rw [← hbz, hb, zero_smul]
      · exfalso
        apply hz_not_smul (inv_ne_zero hb)
        refine ⟨x, hxH, ?_⟩
        dsimp only
        rw [← hbz, inv_smul_smul₀ hb]
    let H' : Set X := H + (I : Set X)
    have h0' : (0 : X) ∈ H' := ⟨0, h0, 0, I.zero_mem, add_zero 0⟩
    set v := Nat.card {a : P // a ≠ 0 ∧ a • H' = H'}
    have hw_le_v : w ≤ v := by
      have hsub : {a : P | a ≠ 0 ∧ a • H = H} ⊆ {a : P | a ≠ 0 ∧ a • H' = H'} := by
        rintro a ⟨ha0, haH⟩
        refine ⟨ha0, ?_⟩
        have haI : a • (I : Set X) = (I : Set X) := by
          ext y
          simp only [Set.mem_smul_set, SetLike.mem_coe]
          exact ⟨fun ⟨i, hi, hai⟩ ↦ hai ▸ I.smul_mem a hi,
            fun hy ↦ ⟨a⁻¹ • y, I.smul_mem a⁻¹ hy, smul_inv_smul₀ ha0 y⟩⟩
        ext y
        simp only [H', Set.mem_smul_set, Set.mem_add]
        constructor
        · rintro ⟨_, ⟨h, hh, i, hi, rfl⟩, rfl⟩
          rw [smul_add]
          exact ⟨a • h, haH ▸ Set.smul_mem_smul_set hh,
            a • i, haI ▸ Set.smul_mem_smul_set hi, rfl⟩
        · rintro ⟨h, hh, i, hi, rfl⟩
          rw [← haH] at hh
          rw [← haI] at hi
          obtain ⟨h₁, hh₁, rfl⟩ := hh
          obtain ⟨i₁, hi₁, rfl⟩ := hi
          exact ⟨h₁ + i₁, ⟨h₁, hh₁, i₁, hi₁, rfl⟩, smul_add a h₁ i₁⟩
      exact Nat.card_mono (Set.toFinite _) hsub
    have hH'_card : Nat.card H' ≤ q * Nat.card H := by
      let f : H × P → X := fun p ↦ p.1.1 + p.2 • z
      have hsub : H' ⊆ Set.range f := by
        rintro _ ⟨h, hh, i, hi, rfl⟩
        change i ∈ Submodule.span P {z} at hi
        rw [Submodule.mem_span_singleton] at hi
        obtain ⟨b, rfl⟩ := hi
        exact ⟨(⟨h, hh⟩, b), rfl⟩
      calc Nat.card H'
          ≤ Nat.card (Set.range f) := Nat.card_mono (Set.toFinite _) hsub
        _ ≤ Nat.card (H × P) := Finite.card_range_le f
        _ = Nat.card H * q := by rw [Nat.card_prod, Nat.card_eq_fintype_card (α := P)]
        _ = q * Nat.card H := mul_comm _ _
    have hcard' : Nat.card H' * (q - 1) ≤ v * (q ^ (k + 1 - t) - 1) := by
      have hk_sub : k + 1 - (t + 1) = k - t := by omega
      rw [hk_sub] at hcard
      have hk_pow : q * q ^ (k - t) = q ^ (k + 1 - t) := by
        have heq : k + 1 - t = (k - t) + 1 := by omega
        rw [heq, pow_succ, mul_comm]
      have hq_pos : 1 ≤ q ^ (k - t) := Nat.one_le_pow _ q (by omega)
      calc Nat.card H' * (q - 1)
          ≤ (q * Nat.card H) * (q - 1) := Nat.mul_le_mul_right _ hH'_card
        _ = q * (Nat.card H * (q - 1)) := by ring
        _ ≤ q * (w * (q ^ (k - t) - 1)) := Nat.mul_le_mul_left q hcard
        _ ≤ q * (v * (q ^ (k - t) - 1)) :=
            Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ hw_le_v)
        _ = v * (q * (q ^ (k - t) - 1)) := by ring
        _ = v * (q * q ^ (k - t) - q) := by rw [Nat.mul_sub_left_distrib, mul_one]
        _ = v * (q ^ (k + 1 - t) - q) := by rw [hk_pow]
        _ ≤ v * (q ^ (k + 1 - t) - 1) :=
            Nat.mul_le_mul_left v (Nat.sub_le_sub_left (by omega) _)
    obtain ⟨J, hJdim, hH'J⟩ := ih (Nat.le_of_succ_le ht) h0' hcard'
    have hIJ_disj : Disjoint I J := by
      rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hxI, hxJ⟩
      have hxH' : x ∈ H' := ⟨0, h0, x, hxI, zero_add x⟩
      have hx0 : x ∈ H' ∩ (J : Set X) := ⟨hxH', hxJ⟩
      rwa [hH'J, Set.mem_singleton_iff] at hx0
    let L : Submodule P X := I ⊔ J
    have hLdim : Module.finrank P L = t + 1 := by
      have hg := Submodule.finrank_sup_add_finrank_inf_eq I J
      rw [hIJ_disj.eq_bot, finrank_bot, add_zero, hIdim, hJdim] at hg
      exact hg.trans (by omega)
    refine ⟨L, hLdim, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxH, hxL⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨h0, L.zero_mem⟩⟩
    rw [Submodule.mem_sup] at hxL
    obtain ⟨i, hiI, j, hjJ, hij⟩ := hxL
    have hjH' : j ∈ H' := ⟨x, hxH, -i, I.neg_mem hiI, by rw [← hij]; abel⟩
    have hj0 : j = 0 := by
      have hmem : j ∈ H' ∩ (J : Set X) := ⟨hjH', hjJ⟩
      rwa [hH'J, Set.mem_singleton_iff] at hmem
    rw [hj0, add_zero] at hij
    have hi0 : x ∈ H ∩ (I : Set X) := ⟨hxH, hij ▸ hiI⟩
    rwa [hHI, Set.mem_singleton_iff] at hi0

/-- Real-valued quotient formulation of the finite-field subset avoidance bound: if `(0 : X) ∈ H`,
`t ≤ k`, and `|H| ≤ w (q^(k + 1 - t) - 1) / (q - 1)`, then there exists a `t`-dimensional
`P`-subspace `L ≤ X` with `H ∩ L = {0}`. -/
theorem exists_subspace_inter_eq_singleton_zero_of_natCard_le {k t : ℕ}
    (hk : Module.finrank P X = k) (ht : t ≤ k) {H : Set X} (h0 : (0 : X) ∈ H)
    (hcard : (Nat.card H : ℝ) ≤
      (Nat.card {a : P // a ≠ 0 ∧ a • H = H} : ℝ) *
        ((Fintype.card P : ℝ) ^ (k + 1 - t) - 1) / ((Fintype.card P : ℝ) - 1)) :
    ∃ L : Submodule P X, Module.finrank P L = t ∧ H ∩ (L : Set X) = {0} := by
  have hq2 : 2 ≤ Fintype.card P := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card P : ℝ) - 1 := by
    have h1 : (1 : ℝ) < (Fintype.card P : ℝ) := by exact_mod_cast hq2
    linarith
  have hmul_real : (Nat.card H : ℝ) * ((Fintype.card P : ℝ) - 1) ≤
      (Nat.card {a : P // a ≠ 0 ∧ a • H = H} : ℝ) *
        ((Fintype.card P : ℝ) ^ (k + 1 - t) - 1) :=
    (le_div_iff₀ hq_pos).mp hcard
  have hq1 : 1 ≤ Fintype.card P := by omega
  have hpow1 : 1 ≤ Fintype.card P ^ (k + 1 - t) := Nat.one_le_pow _ _ hq1
  have hcast_lhs :
      ((Nat.card H * (Fintype.card P - 1) : ℕ) : ℝ) =
        (Nat.card H : ℝ) * ((Fintype.card P : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]
  have hcast_rhs :
      ((Nat.card {a : P // a ≠ 0 ∧ a • H = H} *
          (Fintype.card P ^ (k + 1 - t) - 1) : ℕ) : ℝ) =
        (Nat.card {a : P // a ≠ 0 ∧ a • H = H} : ℝ) *
          ((Fintype.card P : ℝ) ^ (k + 1 - t) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one]
  rw [← hcast_lhs, ← hcast_rhs] at hmul_real
  exact exists_subspace_inter_eq_singleton_zero_of_natCard_mul_le hk ht h0
    (Nat.cast_le.mp hmul_real)

end FiniteFieldSubsetAvoidance


/-! ### Linearity index and linear cutting $r$-blocking sets -/

section LinearityIndexDef

/-- The linearity index `ℒ(A)` of an `F`-subspace `A : Submodule F Y` with respect to `E`,
defined as the supremum of `Module.finrank E V` over all `E`-subspaces `V ≤ Y` contained in `A`. -/
noncomputable def linearityIndex (E : Type*) {F Y : Type*} [Field F] [Field E]
    [AddCommGroup Y] [Module F Y] [Module E Y] (A : Submodule F Y) : ℕ :=
  sSup {d : ℕ | ∃ V : Submodule E Y, (V : Set Y) ⊆ (A : Set Y) ∧ Module.finrank E V = d}

/-- Definitional expansion of `linearityIndex`. -/
theorem linearityIndex_def (E : Type*) {F Y : Type*} [Field F] [Field E]
    [AddCommGroup Y] [Module F Y] [Module E Y] (A : Submodule F Y) :
    linearityIndex E A =
      sSup {d : ℕ | ∃ V : Submodule E Y, (V : Set Y) ⊆ (A : Set Y) ∧ Module.finrank E V = d} := by
  rfl

end LinearityIndexDef


section LinearityIndexAPI

variable {F E Y : Type*} [Field F] [Field E] [AddCommGroup Y] [Module F Y] [Module E Y]

private lemma zero_mem_linearityIndexSet (A : Submodule F Y) :
    0 ∈ {d : ℕ | ∃ V : Submodule E Y, (V : Set Y) ⊆ (A : Set Y) ∧ Module.finrank E V = d} :=
  ⟨⊥, by simp [Set.singleton_subset_iff, A.zero_mem], finrank_bot E Y⟩

/-- The linearity index of `⊥` is `0`. -/
@[simp, grind =]
theorem linearityIndex_bot : linearityIndex E (⊥ : Submodule F Y) = 0 := by
  rw [linearityIndex_def]
  have hb : ∀ d ∈ {d : ℕ | ∃ V : Submodule E Y,
      (V : Set Y) ⊆ ((⊥ : Submodule F Y) : Set Y) ∧ Module.finrank E V = d}, d ≤ 0 := by
    rintro d ⟨V, hV, rfl⟩
    have hV0 : V = ⊥ := le_bot_iff.mp fun x hx ↦ hV hx
    rw [hV0, finrank_bot]
  exact le_antisymm (csSup_le ⟨0, zero_mem_linearityIndexSet ⊥⟩ hb)
    (le_csSup ⟨0, hb⟩ (zero_mem_linearityIndexSet ⊥))

variable [FiniteDimensional E Y]

private lemma bddAbove_linearityIndexSet (A : Submodule F Y) :
    BddAbove {d : ℕ | ∃ V : Submodule E Y, (V : Set Y) ⊆ (A : Set Y) ∧ Module.finrank E V = d} :=
  ⟨Module.finrank E Y, fun _ ⟨V, _, hd⟩ ↦ hd ▸ Submodule.finrank_le V⟩

/-- In a finite-dimensional `E`-space `Y`, there exists an `E`-subspace `V ⊆ A` attaining
`Module.finrank E V = linearityIndex E A`. -/
theorem exists_subspace_subset_finrank_eq_linearityIndex (A : Submodule F Y) :
    ∃ V : Submodule E Y, (V : Set Y) ⊆ (A : Set Y) ∧ Module.finrank E V = linearityIndex E A :=
  Nat.sSup_mem ⟨0, zero_mem_linearityIndexSet A⟩ (bddAbove_linearityIndexSet A)

/-- Every `E`-subspace `V` contained in `A` satisfies `Module.finrank E V ≤ linearityIndex E A`. -/
theorem finrank_le_linearityIndex {A : Submodule F Y} {V : Submodule E Y}
    (hVA : (V : Set Y) ⊆ (A : Set Y)) :
    Module.finrank E V ≤ linearityIndex E A :=
  le_csSup (bddAbove_linearityIndexSet A) ⟨V, hVA, rfl⟩

/-- `linearityIndex E A` never exceeds `Module.finrank E Y`. -/
theorem linearityIndex_le_finrank (A : Submodule F Y) :
    linearityIndex E A ≤ Module.finrank E Y := by
  obtain ⟨V, _, hV⟩ := exists_subspace_subset_finrank_eq_linearityIndex (E := E) A
  exact hV ▸ Submodule.finrank_le V

/-- Upper-bound characterization of `linearityIndex`. -/
theorem linearityIndex_le_iff {A : Submodule F Y} {b : ℕ} :
    linearityIndex E A ≤ b ↔
      ∀ V : Submodule E Y, (V : Set Y) ⊆ (A : Set Y) → Module.finrank E V ≤ b := by
  constructor
  · intro hb V hVA
    exact (finrank_le_linearityIndex hVA).trans hb
  · intro h
    obtain ⟨V, hVA, hV⟩ := exists_subspace_subset_finrank_eq_linearityIndex (E := E) A
    exact hV ▸ h V hVA

/-- Monotonicity of `linearityIndex` under `F`-subspace inclusion. -/
theorem linearityIndex_mono {A B : Submodule F Y} (hAB : A ≤ B) :
    linearityIndex E A ≤ linearityIndex E B :=
  linearityIndex_le_iff.mpr fun _ hVA ↦ finrank_le_linearityIndex (hVA.trans hAB)

/-- The linearity index of `⊤ : Submodule F Y` equals `Module.finrank E Y`. -/
@[simp, grind =]
theorem linearityIndex_top : linearityIndex E (⊤ : Submodule F Y) = Module.finrank E Y := by
  refine le_antisymm (linearityIndex_le_finrank ⊤) ?_
  have hle := finrank_le_linearityIndex (A := (⊤ : Submodule F Y)) (V := (⊤ : Submodule E Y))
    (Set.subset_univ _)
  rwa [finrank_top] at hle

end LinearityIndexAPI


section LinearCuttingBlockingSets

variable {F E Y : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [AddCommGroup Y] [Module F Y] [Module E Y] [IsScalarTower F E Y] [FiniteDimensional E Y]

/-- Every cutting `r`-blocking set `S` with `r < Module.finrank E Y` spans `Y` over `E`. -/
theorem IsCuttingBlockingSet.span_eq_top {S : Set Y} {r : ℕ}
    (hS : IsCuttingBlockingSet E S r) (hr : r < Module.finrank E Y) :
    Submodule.span E S = ⊤ := by
  by_contra hne
  obtain ⟨v, _, hv⟩ := IsConcreteLE.not_le_iff_exists.mp fun htop ↦ hne (top_unique htop)
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ (Submodule.span E S).zero_mem)
  have h1le : Module.finrank E (Submodule.span E {v}) ≤ Module.finrank E Y - r := by
    rw [finrank_span_singleton hv0]
    omega
  have hkr_top : Module.finrank E Y - r ≤ Module.finrank E (⊤ : Submodule E Y) := by
    rw [finrank_top]
    exact Nat.sub_le _ _
  obtain ⟨V, hvV, _, hVdim⟩ :=
    exists_le_and_le_and_finrank_eq (le_top : Submodule.span E {v} ≤ ⊤) h1le hkr_top
  have hspanV : Submodule.span E (S ∩ (V : Set Y)) = V := hS V hVdim
  have hvS : v ∈ Submodule.span E S :=
    (Submodule.span_mono Set.inter_subset_left) (hspanV ▸ hvV (Submodule.subset_span rfl))
  exact hv hvS

omit [FiniteDimensional F E] [FiniteDimensional E Y] in
private lemma coe_add_coe_eq_coe_sup (A : Submodule F Y) (W : Submodule E Y) :
    (A : Set Y) + (W : Set Y) = ((A ⊔ W.restrictScalars F : Submodule F Y) : Set Y) := by
  ext y
  simp [Set.mem_add, Submodule.mem_sup]

/-- Sum-dimension characterization of linear cutting `r`-blocking sets (`r < k`):
`IsCuttingBlockingSet E A r` iff every `(k - r - 1)`-dimensional `E`-subspace `W` satisfies
`(k - 1) * [E : F] + 1 ≤ dim_F (A + W)`. -/
theorem isCuttingBlockingSet_subspace_iff_finrank_sup {k r : ℕ} (hk : Module.finrank E Y = k)
    (hr : r < k) {A : Submodule F Y} :
    IsCuttingBlockingSet E (A : Set Y) r ↔
      ∀ W : Submodule E Y, Module.finrank E W = k - r - 1 →
        (k - 1) * Module.finrank F E + 1 ≤ Module.finrank F ↥(A ⊔ W.restrictScalars F) := by
  have : FiniteDimensional F Y := FiniteDimensional.trans F E Y
  set m := Module.finrank F E
  have hm_pos : 1 ≤ m := Module.finrank_pos
  have hrY : r < Module.finrank E Y := hk ▸ hr
  rw [isCuttingBlockingSet_iff_add_inter_ne_singleton_zero A.zero_mem hrY, hk]
  constructor
  · intro h W hW
    by_contra hlt
    have hle : Module.finrank F ↥(A ⊔ W.restrictScalars F) ≤ m * (k - 1) := by
      rw [mul_comm]
      omega
    obtain ⟨I, hIdim, hdisj⟩ :=
      exists_disjoint_subspace_of_finrank_le_mul hk (Nat.sub_le k 1) hle
    have hI1 : Module.finrank E I = 1 := by omega
    have hinter := disjoint_restrictScalars_iff_inter_eq_singleton_zero.mp hdisj
    rw [← coe_add_coe_eq_coe_sup] at hinter
    exact h W I hW hI1 hinter
  · intro h W I hW hI hinter
    have hsup_ge := h W hW
    have hIF : Module.finrank F ↥(I.restrictScalars F) = m :=
      (Module.finrank_mul_finrank F E I).symm.trans (by rw [hI, mul_one])
    have hYdim : Module.finrank F Y = k * m := by
      rw [← Module.finrank_mul_finrank F E Y, hk, mul_comm]
    have hgrass :=
      Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ W.restrictScalars F) (I.restrictScalars F)
    have hsup_top :
        Module.finrank F ↥((A ⊔ W.restrictScalars F) ⊔ I.restrictScalars F) ≤ k * m :=
      (Submodule.finrank_le _).trans_eq hYdim
    have hmul : (k - 1) * m + m = k * m := by
      have hk1 : k - 1 + 1 = k := by omega
      calc (k - 1) * m + m = (k - 1 + 1) * m := by ring
        _ = k * m := by rw [hk1]
    have hinf_pos : 1 ≤ Module.finrank F ↥((A ⊔ W.restrictScalars F) ⊓ I.restrictScalars F) := by
      omega
    have hdisj : Disjoint (A ⊔ W.restrictScalars F) (I.restrictScalars F) := by
      rw [disjoint_restrictScalars_iff_inter_eq_singleton_zero, ← coe_add_coe_eq_coe_sup]
      exact hinter
    rw [hdisj.eq_bot, finrank_bot] at hinf_pos
    omega

/-- Evasive-subspace characterization of linear cutting `r`-blocking sets (`r < k`):
`IsCuttingBlockingSet E A r` iff `A` is `(k - r - 1, dim_F A - [E : F] * r - 1)`-evasive in `Y`. -/
theorem isCuttingBlockingSet_subspace_iff_isEvasive {k r : ℕ} (hk : Module.finrank E Y = k)
    (hr : r < k) {A : Submodule F Y} :
    IsCuttingBlockingSet E (A : Set Y) r ↔
      IsEvasive E A (k - r - 1)
        ((Module.finrank F A : ℤ) - (Module.finrank F E * r : ℤ) - 1) := by
  have : FiniteDimensional F Y := FiniteDimensional.trans F E Y
  set m := Module.finrank F E
  have hGrass_iff :
      (∀ W : Submodule E Y, Module.finrank E W = k - r - 1 →
        (k - 1) * m + 1 ≤ Module.finrank F ↥(A ⊔ W.restrictScalars F)) ↔
      (∀ W : Submodule E Y, Module.finrank E W = k - r - 1 →
        (Module.finrank F ↥(A ⊓ W.restrictScalars F) : ℤ) ≤
          (Module.finrank F A : ℤ) - (m * r : ℤ) - 1) := by
    refine forall_congr' fun W ↦ imp_congr_right fun hW ↦ ?_
    have hWF : Module.finrank F ↥(W.restrictScalars F) = m * (k - r - 1) :=
      (Module.finrank_mul_finrank F E W).symm.trans (by rw [hW])
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A (W.restrictScalars F)
    rw [hWF] at hgrass
    have hkm : (k - 1) * m = m * (k - r - 1) + m * r := by
      have hk_eq : k - 1 = (k - r - 1) + r := by omega
      rw [hk_eq]
      ring
    omega
  constructor
  · intro hA
    refine ⟨hA.span_eq_top (hk ▸ hr), ?_⟩
    exact hGrass_iff.mp ((isCuttingBlockingSet_subspace_iff_finrank_sup hk hr).mp hA)
  · intro hEv
    exact (isCuttingBlockingSet_subspace_iff_finrank_sup hk hr).mpr (hGrass_iff.mpr hEv.2)

/-- Three-way equivalence characterizing linear cutting `r`-blocking sets in terms of sum
dimensions and evasive subspaces (`r < k`). -/
theorem isCuttingBlockingSet_subspace_tfae {k r : ℕ} (hk : Module.finrank E Y = k)
    (hr : r < k) (A : Submodule F Y) :
    List.TFAE
      [ IsCuttingBlockingSet E (A : Set Y) r,
        ∀ W : Submodule E Y, Module.finrank E W = k - r - 1 →
          (k - 1) * Module.finrank F E + 1 ≤ Module.finrank F ↥(A ⊔ W.restrictScalars F),
        IsEvasive E A (k - r - 1)
          ((Module.finrank F A : ℤ) - (Module.finrank F E * r : ℤ) - 1) ] := by
  tfae_have 1 ↔ 2 := isCuttingBlockingSet_subspace_iff_finrank_sup hk hr
  tfae_have 1 ↔ 3 := isCuttingBlockingSet_subspace_iff_isEvasive hk hr
  tfae_finish

/-- If `Module.finrank E Y = k`, `s ≤ k`, and `k * ([E : F] - 1) + s ≤ Module.finrank F B`,
then `B` contains an `s`-dimensional `E`-subspace `V ≤ Y`. -/
theorem exists_subspace_subset_of_finrank_ge {k s : ℕ} (hk : Module.finrank E Y = k)
    (hs : s ≤ k) {B : Submodule F Y}
    (hB : k * (Module.finrank F E - 1) + s ≤ Module.finrank F B) :
    ∃ V : Submodule E Y, (V : Set Y) ⊆ (B : Set Y) ∧ Module.finrank E V = s := by
  have : FiniteDimensional F Y := FiniteDimensional.trans F E Y
  set m := Module.finrank F E
  have hm_pos : 1 ≤ m := Module.finrank_pos
  let bE : Module.Basis (Fin m) F E := Module.finBasis F E
  let i₀ : Fin m := ⟨0, hm_pos⟩
  let τ : E →ₗ[F] F := bE.coord i₀
  have hτ_one : τ (bE i₀) = 1 := by
    simp [τ]
  let eY : Y ≃ₗ[E] (Fin k → E) := (Module.finBasisOfFinrankEq E Y hk).equivFun
  let B' : Submodule F (Fin k → E) := B.map (eY.restrictScalars F).toLinearMap
  have hB'dim : Module.finrank F B' = Module.finrank F B :=
    LinearEquiv.finrank_map_eq (eY.restrictScalars F) B
  let ψ : (Fin k → E) →ₗ[F] Module.Dual F (Fin k → E) :=
    { toFun := fun u ↦
        { toFun := fun v ↦ τ (u ⬝ᵥ v)
          map_add' := fun v₁ v₂ ↦ by rw [dotProduct_add, map_add]
          map_smul' := fun c v ↦ by
            have hsmul : (c • v : Fin k → E) = (algebraMap F E c) • v := by
              ext j; exact (algebraMap_smul E c (v j)).symm
            rw [hsmul, dotProduct_smul, algebraMap_smul E, map_smul, RingHom.id_apply] }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp [add_dotProduct]
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        change τ ((c • u) ⬝ᵥ v) = c * τ (u ⬝ᵥ v)
        have hsmul : (c • u : Fin k → E) = (algebraMap F E c) • u := by
          ext j; exact (algebraMap_smul E c (u j)).symm
        rw [hsmul, smul_dotProduct, algebraMap_smul E, map_smul, smul_eq_mul] }
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    ext j
    by_contra huj
    let v : Fin k → E := Pi.single j ((u j)⁻¹ * bE i₀)
    have hdot : u ⬝ᵥ v = bE i₀ := by
      rw [dotProduct_single, mul_inv_cancel_left₀ huj]
    have h0 : ψ u v = 0 := by rw [LinearMap.mem_ker.mp hu]; rfl
    change τ (u ⬝ᵥ v) = 0 at h0
    rw [hdot, hτ_one] at h0
    exact one_ne_zero h0
  have hψ_bij : Function.Bijective ψ :=
    ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hψ_inj⟩
  let eψ : (Fin k → E) ≃ₗ[F] Module.Dual F (Fin k → E) := LinearEquiv.ofBijective ψ hψ_bij
  let starF : Submodule F (Fin k → E) → Submodule F (Fin k → E) :=
    fun S ↦ S.dualAnnihilator.map eψ.symm.toLinearMap
  have hmem_starF : ∀ {S : Submodule F (Fin k → E)} {v : Fin k → E},
      v ∈ starF S ↔ ∀ u ∈ S, τ (u ⬝ᵥ v) = 0 := by
    intro S v
    simp only [starF, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨f, hf, rfl⟩ u hu
      have hev : eψ (eψ.symm f) = f := eψ.apply_symm_apply f
      have h0 : f u = 0 := (Submodule.mem_dualAnnihilator f).mp hf u hu
      rw [← hev] at h0
      change τ (eψ.symm f ⬝ᵥ u) = 0 at h0
      rwa [dotProduct_comm] at h0
    · intro hv
      refine ⟨eψ v, (Submodule.mem_dualAnnihilator (eψ v)).mpr fun u hu ↦ ?_,
        eψ.symm_apply_apply v⟩
      change τ (v ⬝ᵥ u) = 0
      rw [dotProduct_comm]
      exact hv u hu
  have hkm_space : Module.finrank F (Fin k → E) = k * m := by
    rw [← Module.finrank_mul_finrank F E (Fin k → E), Module.finrank_fin_fun, mul_comm]
  have hdim_starF : ∀ S : Submodule F (Fin k → E),
      Module.finrank F (starF S) = k * m - Module.finrank F S := fun S ↦ by
    have h1 : Module.finrank F (starF S) = Module.finrank F S.dualAnnihilator :=
      LinearEquiv.finrank_map_eq eψ.symm S.dualAnnihilator
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq S
    rw [hkm_space] at h2
    omega
  have hanti_starF : ∀ {S₁ S₂ : Submodule F (Fin k → E)}, S₁ ≤ S₂ → starF S₂ ≤ starF S₁ :=
    fun h12 _ hv ↦ hmem_starF.mpr fun u hu ↦ hmem_starF.mp hv u (h12 hu)
  have hstar_starF : ∀ S : Submodule F (Fin k → E), starF (starF S) = S := fun S ↦ by
    have hle : S ≤ starF (starF S) := fun u hu ↦
      hmem_starF.mpr fun v hv ↦ by
        rw [dotProduct_comm]
        exact hmem_starF.mp hv u hu
    have hSle : Module.finrank F S ≤ k * m :=
      (Submodule.finrank_le S).trans_eq hkm_space
    exact (Submodule.eq_of_le_of_finrank_eq hle (by
      rw [hdim_starF, hdim_starF]
      omega)).symm
  let Bstar : Submodule F (Fin k → E) := starF B'
  have hBstar_dim : Module.finrank F Bstar ≤ k - s := by
    rw [hdim_starF, hB'dim]
    have hkm_eq : k * (m - 1) + k = k * m := by
      have hm1 : m - 1 + 1 = m := by omega
      calc k * (m - 1) + k = k * (m - 1 + 1) := by ring
        _ = k * m := by rw [hm1]
    omega
  let J : Submodule E (Fin k → E) := Submodule.span E (Bstar : Set (Fin k → E))
  have hJ_dim : Module.finrank E J ≤ k - s := by
    set d := Module.finrank F Bstar
    let bB : Module.Basis (Fin d) F Bstar := Module.finBasis F Bstar
    have hJ_eq : J = Submodule.span E (Set.range fun i : Fin d ↦ (bB i : Fin k → E)) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · intro x hx
        have hrepr : x = ∑ i : Fin d, bB.repr ⟨x, hx⟩ i • (bB i : Fin k → E) := by
          have h := (congrArg Subtype.val (bB.sum_repr ⟨x, hx⟩)).symm
          simpa only [Submodule.coe_sum, SetLike.val_smul] using h
        rw [hrepr]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [← algebraMap_smul E]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span (bB i).2
    calc Module.finrank E J
        = Module.finrank E (Submodule.span E (Set.range fun i : Fin d ↦ (bB i : Fin k → E))) := by
          rw [hJ_eq]
      _ ≤ d := (finrank_range_le_card _).trans_eq (Fintype.card_fin d)
      _ ≤ k - s := hBstar_dim
  let Jstar : Submodule E (Fin k → E) :=
    { carrier := (starF (J.restrictScalars F) : Set (Fin k → E))
      add_mem' := (starF (J.restrictScalars F)).add_mem
      zero_mem' := (starF (J.restrictScalars F)).zero_mem
      smul_mem' := fun e v hv ↦ by
        change v ∈ starF (J.restrictScalars F) at hv
        change e • v ∈ starF (J.restrictScalars F)
        rw [hmem_starF] at hv ⊢
        intro u hu
        have heu : e • u ∈ J.restrictScalars F := J.smul_mem e hu
        have hdot : u ⬝ᵥ (e • v) = (e • u) ⬝ᵥ v := by
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hdot]
        exact hv (e • u) heu }
  have hJstar_le_B' : Jstar.restrictScalars F ≤ B' := by
    have hBJ : Bstar ≤ J.restrictScalars F := fun _ hx ↦ Submodule.subset_span hx
    calc Jstar.restrictScalars F
        = starF (J.restrictScalars F) := rfl
      _ ≤ starF Bstar := hanti_starF hBJ
      _ = B' := hstar_starF B'
  have hs_le_Jstar : s ≤ Module.finrank E Jstar := by
    have hJF_dim : Module.finrank F ↥(J.restrictScalars F) = m * Module.finrank E J :=
      (Module.finrank_mul_finrank F E J).symm
    have hJstarF_dim : Module.finrank F ↥(Jstar.restrictScalars F) = m * Module.finrank E Jstar :=
      (Module.finrank_mul_finrank F E Jstar).symm
    have hd : Module.finrank F ↥(Jstar.restrictScalars F) =
        k * m - Module.finrank F ↥(J.restrictScalars F) :=
      hdim_starF (J.restrictScalars F)
    rw [hJstarF_dim, hJF_dim] at hd
    have hJle_k : Module.finrank E J ≤ k := hJ_dim.trans (Nat.sub_le k s)
    have hmul : k * m - m * Module.finrank E J = m * (k - Module.finrank E J) := by
      have h1 : m * (k - Module.finrank E J) + m * Module.finrank E J = k * m := by
        rw [← mul_add, Nat.sub_add_cancel hJle_k, mul_comm]
      omega
    rw [hmul] at hd
    have heq : Module.finrank E Jstar = k - Module.finrank E J :=
      Nat.eq_of_mul_eq_mul_left hm_pos hd
    omega
  obtain ⟨V', hV'J, hV'dim⟩ := Submodule.exists_le_and_finrank_eq Jstar hs_le_Jstar
  let V : Submodule E Y := V'.map eY.symm.toLinearMap
  refine ⟨V, ?_, (LinearEquiv.finrank_map_eq eY.symm V').trans hV'dim⟩
  rintro y ⟨v', hv', rfl⟩
  have hv'B' : v' ∈ B' := hJstar_le_B' (hV'J hv')
  obtain ⟨b, hbB, hbe⟩ := hv'B'
  have hyb : eY.symm v' = b := by
    rw [← hbe]
    exact eY.symm_apply_apply b
  exact hyb ▸ hbB

/-- Lower bound on `linearityIndex`: if `Module.finrank E Y = k`, `s ≤ k`, and
`k * ([E : F] - 1) + s ≤ Module.finrank F B`, then `s ≤ linearityIndex E B`. -/
theorem le_linearityIndex_of_finrank_ge {k s : ℕ} (hk : Module.finrank E Y = k)
    (hs : s ≤ k) {B : Submodule F Y}
    (hB : k * (Module.finrank F E - 1) + s ≤ Module.finrank F B) :
    s ≤ linearityIndex E B := by
  obtain ⟨V, hVB, hVdim⟩ := exists_subspace_subset_of_finrank_ge hk hs hB
  exact hVdim ▸ finrank_le_linearityIndex hVB

/-- If every `(k - r - 1, b - m r - 1)`-evasive `F`-subspace `J ≤ Y` satisfies
`(dim_F J : ℤ) ≤ b - 1` (with `b ≤ k m`), then every linear cutting `r`-blocking set `A ≤ Y`
satisfies `b + 1 ≤ dim_F A`. -/
theorem finrank_ge_add_one_of_isEvasive_upper_bound {k r b : ℕ} (hk : Module.finrank E Y = k)
    (hr : r < k) (hb : b ≤ k * Module.finrank F E)
    (hEv : ∀ J : Submodule F Y,
      IsEvasive E J (k - r - 1) ((b : ℤ) - (Module.finrank F E * r : ℤ) - 1) →
        (Module.finrank F J : ℤ) ≤ (b : ℤ) - 1)
    {A : Submodule F Y} (hA : IsCuttingBlockingSet E (A : Set Y) r) :
    b + 1 ≤ Module.finrank F A := by
  have : FiniteDimensional F Y := FiniteDimensional.trans F E Y
  by_contra hlt
  have hAb : Module.finrank F A ≤ b := by omega
  have hb_top : b ≤ Module.finrank F (⊤ : Submodule F Y) := by
    rw [finrank_top, ← Module.finrank_mul_finrank F E Y, hk, mul_comm]
    exact hb
  obtain ⟨B, hAB, _, hBdim⟩ := exists_le_and_le_and_finrank_eq (le_top : A ≤ ⊤) hAb hb_top
  have hB_block : IsCuttingBlockingSet E (B : Set Y) r := hA.mono hAB
  have hB_ev := (isCuttingBlockingSet_subspace_iff_isEvasive hk hr).mp hB_block
  rw [hBdim] at hB_ev
  have hle := hEv B hB_ev
  rw [hBdim] at hle
  omega

/-- Natural-number counterpart of `finrank_ge_add_one_of_isEvasive_upper_bound` assuming
`Module.finrank F J + 1 ≤ b` on `(k - r - 1, b - m r - 1)`-evasive subspaces. -/
theorem finrank_ge_add_one_of_isEvasive_add_one_le {k r b : ℕ} (hk : Module.finrank E Y = k)
    (hr : r < k) (hb : b ≤ k * Module.finrank F E)
    (hEv : ∀ J : Submodule F Y,
      IsEvasive E J (k - r - 1) ((b : ℤ) - (Module.finrank F E * r : ℤ) - 1) →
        Module.finrank F J + 1 ≤ b)
    {A : Submodule F Y} (hA : IsCuttingBlockingSet E (A : Set Y) r) :
    b + 1 ≤ Module.finrank F A :=
  finrank_ge_add_one_of_isEvasive_upper_bound hk hr hb
    (fun J hJ ↦ by have := hEv J hJ; omega) hA

/-- For `1 ≤ k`, `A ≤_F Y` is a cutting `(k - 1)`-blocking set of `Y` if and only if
`(k - 1) * [E : F] + 1 ≤ Module.finrank F A`. -/
theorem isCuttingBlockingSet_sub_one_iff_finrank {k : ℕ} (hk : Module.finrank E Y = k)
    (hk1 : 1 ≤ k) {A : Submodule F Y} :
    IsCuttingBlockingSet E (A : Set Y) (k - 1) ↔
      (k - 1) * Module.finrank F E + 1 ≤ Module.finrank F A := by
  have hr : k - 1 < k := by omega
  rw [isCuttingBlockingSet_subspace_iff_finrank_sup hk hr]
  have hsub0 : k - (k - 1) - 1 = 0 := by omega
  rw [hsub0]
  constructor
  · intro h
    have hbot := h ⊥ (finrank_bot E Y)
    have hsup_bot : A ⊔ (⊥ : Submodule E Y).restrictScalars F = A := by
      have hb : (⊥ : Submodule E Y).restrictScalars F = ⊥ := rfl
      rw [hb, sup_bot_eq]
    rwa [hsup_bot] at hbot
  · intro hA W hW0
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
    subst hWbot
    have hsup_bot : A ⊔ (⊥ : Submodule E Y).restrictScalars F = A := by
      have hb : (⊥ : Submodule E Y).restrictScalars F = ⊥ := rfl
      rw [hb, sup_bot_eq]
    rwa [hsup_bot]

/-- For `1 ≤ k`, `A ≤_F Y` is a cutting `(k - 1)`-blocking set of `Y` if and only if `A` is a
cutting `r`-blocking set of `Y` for every `r < k`. -/
theorem isCuttingBlockingSet_sub_one_iff_forall_lt {k : ℕ} (hk : Module.finrank E Y = k)
    (hk1 : 1 ≤ k) {A : Submodule F Y} :
    IsCuttingBlockingSet E (A : Set Y) (k - 1) ↔
      ∀ r < k, IsCuttingBlockingSet E (A : Set Y) r := by
  have : FiniteDimensional F Y := FiniteDimensional.trans F E Y
  constructor
  · intro h r hr
    have hA := (isCuttingBlockingSet_sub_one_iff_finrank hk hk1).mp h
    rw [isCuttingBlockingSet_subspace_iff_finrank_sup hk hr]
    intro W _
    exact hA.trans (Submodule.finrank_mono le_sup_left)
  · intro h
    exact h (k - 1) (by omega)

/-- When `Module.finrank F A = (k - 1) * [E : F]` and `r < k`, `A` is a cutting `r`-blocking
set of `Y` if and only if `(linearityIndex E A : ℤ) ≤ k - r - 2`. -/
theorem isCuttingBlockingSet_iff_linearityIndex_le_of_finrank_eq {k r : ℕ}
    (hk : Module.finrank E Y = k) (hr : r < k) {A : Submodule F Y}
    (hA : Module.finrank F A = (k - 1) * Module.finrank F E) :
    IsCuttingBlockingSet E (A : Set Y) r ↔
      (linearityIndex E A : ℤ) ≤ (k : ℤ) - (r : ℤ) - 2 := by
  have : FiniteDimensional F Y := FiniteDimensional.trans F E Y
  rw [isCuttingBlockingSet_subspace_iff_finrank_sup hk hr]
  have hnot_sub_iff : ∀ W : Submodule E Y,
      (k - 1) * Module.finrank F E + 1 ≤ Module.finrank F ↥(A ⊔ W.restrictScalars F) ↔
        ¬ ((W : Set Y) ⊆ (A : Set Y)) := fun W ↦ by
    have hle : Module.finrank F A ≤ Module.finrank F ↥(A ⊔ W.restrictScalars F) :=
      Submodule.finrank_mono le_sup_left
    constructor
    · intro hbig hsub
      have hWA : W.restrictScalars F ≤ A := hsub
      rw [sup_eq_left.mpr hWA, hA] at hbig
      omega
    · intro hnot
      by_contra hlt
      have heq_dim : Module.finrank F A = Module.finrank F ↥(A ⊔ W.restrictScalars F) := by omega
      have heq_sub : A = A ⊔ W.restrictScalars F :=
        Submodule.eq_of_le_of_finrank_eq le_sup_left heq_dim
      have hWA : W.restrictScalars F ≤ A := le_sup_right.trans heq_sub.symm.le
      exact hnot hWA
  simp_rw [hnot_sub_iff]
  constructor
  · intro h
    by_contra hgt
    have hge : k - r - 1 ≤ linearityIndex E A := by omega
    obtain ⟨V, hVA, hVdim⟩ := exists_subspace_subset_finrank_eq_linearityIndex (E := E) A
    obtain ⟨W, hWV, hWdim⟩ := Submodule.exists_le_and_finrank_eq V (hVdim ▸ hge)
    exact h W hWdim (Set.Subset.trans hWV hVA)
  · intro hle W hW hWA
    have hWle : Module.finrank E W ≤ linearityIndex E A := finrank_le_linearityIndex hWA
    rw [hW] at hWle
    omega

omit [Algebra F E] [FiniteDimensional F E] [IsScalarTower F E Y] in
private lemma exists_linearIndependent_mem_and_disjoint {J : Submodule E Y}
    {A : Submodule F Y} (hspan : Submodule.span E (A : Set Y) = ⊤) :
    ∀ t : ℕ, Module.finrank E J + t ≤ Module.finrank E Y →
      ∃ S : Fin t → Y,
        (∀ i, S i ∈ A) ∧ LinearIndependent E S ∧
          Disjoint J (Submodule.span E (Set.range S)) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type, ?_⟩
    have hemp : Set.range (Fin.elim0 : Fin 0 → Y) = ∅ := by ext x; simp
    rw [hemp, Submodule.span_empty]
    exact disjoint_bot_right
  | succ t ih =>
    intro ht
    obtain ⟨S₀, hS₀A, hS₀_li, hJS₀_disj⟩ := ih (by omega)
    let K₀ : Submodule E Y := Submodule.span E (Set.range S₀)
    have hK₀_dim : Module.finrank E K₀ = t :=
      (finrank_span_eq_card hS₀_li).trans (Fintype.card_fin t)
    let W₀ : Submodule E Y := J ⊔ K₀
    have hW₀_dim : Module.finrank E W₀ = Module.finrank E J + t := by
      have hg := Submodule.finrank_sup_add_finrank_inf_eq J K₀
      rw [hJS₀_disj.eq_bot, finrank_bot, add_zero, hK₀_dim] at hg
      exact hg
    have hW₀_ne_top : W₀ ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top] at hW₀_dim
      omega
    have hnot_sub : ¬ (A : Set Y) ⊆ (W₀ : Set Y) := fun hsub ↦
      hW₀_ne_top (top_unique (hspan ▸ Submodule.span_le.mpr hsub))
    rw [Set.not_subset] at hnot_sub
    obtain ⟨v, hvA, hvW₀⟩ := hnot_sub
    let S : Fin (t + 1) → Y := Fin.lastCases v S₀
    have hSA : ∀ i, S i ∈ A :=
      Fin.lastCases (by simpa [S] using hvA) (fun j ↦ by simpa [S] using hS₀A j)
    have hS_li : LinearIndependent E S := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hsum : (∑ j : Fin t, c j.castSucc • S₀ j) + c (Fin.last t) • v = 0 := by
        simpa [S, Fin.sum_univ_castSucc] using hc
      have hclast : c (Fin.last t) = 0 := by
        by_contra hc0
        apply hvW₀
        have hveq : v = (-(c (Fin.last t))⁻¹) • ∑ j : Fin t, c j.castSucc • S₀ j := by
          have h1 : c (Fin.last t) • v = -∑ j : Fin t, c j.castSucc • S₀ j :=
            eq_neg_of_add_eq_zero_right hsum
          rw [← inv_smul_smul₀ hc0 v, h1, smul_neg, neg_smul]
        rw [hveq]
        exact Submodule.mem_sup_right (Submodule.smul_mem _ _
          (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
      rw [hclast, zero_smul, add_zero] at hsum
      have hhead := Fintype.linearIndependent_iff.mp hS₀_li (fun j ↦ c j.castSucc) hsum
      exact Fin.lastCases hclast hhead i
    have hJS_disj : Disjoint J (Submodule.span E (Set.range S)) := by
      rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hxJ, hxS⟩
      rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hxS
      obtain ⟨c, rfl⟩ := hxS
      have hsum : ∑ i : Fin (t + 1), c i • S i =
          (∑ j : Fin t, c j.castSucc • S₀ j) + c (Fin.last t) • v := by
        simp [S, Fin.sum_univ_castSucc]
      have hclast : c (Fin.last t) = 0 := by
        by_contra hc0
        apply hvW₀
        have hmem_sub : c (Fin.last t) • v ∈ W₀ := by
          have h1 : c (Fin.last t) • v =
              (∑ i : Fin (t + 1), c i • S i) - ∑ j : Fin t, c j.castSucc • S₀ j := by
            rw [hsum]; abel
          rw [h1]
          exact W₀.sub_mem (Submodule.mem_sup_left hxJ) (Submodule.mem_sup_right
            (Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
        have hv_mem : (c (Fin.last t))⁻¹ • (c (Fin.last t) • v) ∈ W₀ :=
          W₀.smul_mem _ hmem_sub
        rwa [inv_smul_smul₀ hc0] at hv_mem
      rw [hsum, hclast, zero_smul, add_zero] at hxJ ⊢
      have hxK₀ : ∑ j : Fin t, c j.castSucc • S₀ j ∈ K₀ :=
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hx0 : ∑ j : Fin t, c j.castSucc • S₀ j ∈ J ⊓ K₀ := ⟨hxJ, hxK₀⟩
      rwa [hJS₀_disj.eq_bot, Submodule.mem_bot] at hx0
    exact ⟨S, hSA, hS_li, hJS_disj⟩

/-- Linearity-index dimension lower bound for linear cutting `r`-blocking sets (`r < k`):
for `s = min (k - r - 1) (linearityIndex E A)`, `([E : F] - 1) * (r + s) + k ≤ dim_F A`. -/
theorem mul_add_le_finrank_of_isCuttingBlockingSet {k r : ℕ} (hk : Module.finrank E Y = k)
    (hr : r < k) {A : Submodule F Y} (hA : IsCuttingBlockingSet E (A : Set Y) r) :
    (Module.finrank F E - 1) * (r + min (k - r - 1) (linearityIndex E A)) + k ≤
      Module.finrank F A := by
  have : FiniteDimensional F Y := FiniteDimensional.trans F E Y
  set m := Module.finrank F E
  have hm_pos : 1 ≤ m := Module.finrank_pos
  set s := min (k - r - 1) (linearityIndex E A)
  have hs_le_kr : s ≤ k - r - 1 := Nat.min_le_left _ _
  have hs_le_lin : s ≤ linearityIndex E A := Nat.min_le_right _ _
  obtain ⟨V₀, hV₀A, hV₀dim⟩ := exists_subspace_subset_finrank_eq_linearityIndex (E := E) A
  obtain ⟨J, hJV₀, hJdim⟩ := Submodule.exists_le_and_finrank_eq V₀ (hV₀dim ▸ hs_le_lin)
  have hJA : J.restrictScalars F ≤ A := Set.Subset.trans hJV₀ hV₀A
  have hEv := (isCuttingBlockingSet_subspace_iff_isEvasive hk hr).mp hA
  set t := k - r - 1 - s
  obtain ⟨S, hSA, hS_liE, hJS_disj⟩ :=
    exists_linearIndependent_mem_and_disjoint (J := J) hEv.1 t (by omega)
  let K : Submodule E Y := Submodule.span E (Set.range S)
  let W : Submodule E Y := K ⊔ J
  have hKdim : Module.finrank E K = t :=
    (finrank_span_eq_card hS_liE).trans (Fintype.card_fin t)
  have hWdim : Module.finrank E W = k - r - 1 := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq K J
    rw [hJS_disj.symm.eq_bot, finrank_bot, add_zero, hKdim, hJdim] at hg
    exact hg.trans (by omega)
  have hS_liF : LinearIndependent F S := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcE : ∑ j : Fin t, (algebraMap F E (c j)) • S j = 0 := by
      simpa only [algebraMap_smul] using hc
    exact (algebraMap F E).injective
      ((Fintype.linearIndependent_iff.mp hS_liE (fun j ↦ algebraMap F E (c j)) hcE i).trans
        (map_zero _).symm)
  let SF : Submodule F Y := Submodule.span F (Set.range S)
  have hSF_dim : Module.finrank F SF = t :=
    (finrank_span_eq_card hS_liF).trans (Fintype.card_fin t)
  have hSF_le_K : SF ≤ K.restrictScalars F :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span ⟨i, rfl⟩
  have hJSF_disj : Disjoint (J.restrictScalars F) SF := by
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxJ, hxSF⟩
    have hx0 : x ∈ J ⊓ K := ⟨hxJ, hSF_le_K hxSF⟩
    rwa [hJS_disj.eq_bot, Submodule.mem_bot] at hx0
  have hJF_dim : Module.finrank F ↥(J.restrictScalars F) = m * s :=
    (Module.finrank_mul_finrank F E J).symm.trans (by rw [hJdim])
  have hsup_dim : Module.finrank F ↥(J.restrictScalars F ⊔ SF) = m * s + t := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq (J.restrictScalars F) SF
    rw [hJSF_disj.eq_bot, finrank_bot, add_zero, hJF_dim, hSF_dim] at hg
    exact hg
  have hsup_le_inf : J.restrictScalars F ⊔ SF ≤ A ⊓ W.restrictScalars F := by
    refine sup_le (le_inf hJA (Submodule.restrictScalars_mono F le_sup_right)) ?_
    refine le_inf (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hSA i) ?_
    exact hSF_le_K.trans (Submodule.restrictScalars_mono F le_sup_left)
  have hinf_ge : m * s + t ≤ Module.finrank F ↥(A ⊓ W.restrictScalars F) :=
    hsup_dim ▸ Submodule.finrank_mono hsup_le_inf
  have hinf_le : (Module.finrank F ↥(A ⊓ W.restrictScalars F) : ℤ) ≤
      (Module.finrank F A : ℤ) - (m * r : ℤ) - 1 := hEv.2 W hWdim
  have hm_eq : (m - 1) * (r + s) + r + s = m * r + m * s := by
    have hm1 : m - 1 + 1 = m := by omega
    calc (m - 1) * (r + s) + r + s = (m - 1 + 1) * (r + s) := by ring
      _ = m * (r + s) := by rw [hm1]
      _ = m * r + m * s := by ring
  omega

/-- If `[E : F] ≤ k` and `[E : F] - 1 ≤ r < k`, then every linear cutting `r`-blocking set
`A ≤_F Y` satisfies `(k - 1) * [E : F] + 1 ≤ Module.finrank F A`. -/
theorem mul_add_one_le_finrank_of_isCuttingBlockingSet {k r : ℕ} (hk : Module.finrank E Y = k)
    (hmk : Module.finrank F E ≤ k) (hmr : Module.finrank F E - 1 ≤ r) (hrk : r < k)
    {A : Submodule F Y} (hA : IsCuttingBlockingSet E (A : Set Y) r) :
    (k - 1) * Module.finrank F E + 1 ≤ Module.finrank F A := by
  have : FiniteDimensional F Y := FiniteDimensional.trans F E Y
  set m := Module.finrank F E
  have hm_pos : 1 ≤ m := Module.finrank_pos
  by_contra hlt
  have hAle : Module.finrank F A ≤ (k - 1) * m := by omega
  have hBtop : (k - 1) * m ≤ Module.finrank F (⊤ : Submodule F Y) := by
    rw [finrank_top, ← Module.finrank_mul_finrank F E Y, hk]
    change (k - 1) * m ≤ m * k
    rw [mul_comm m k]
    exact Nat.mul_le_mul_right m (Nat.sub_le k 1)
  obtain ⟨B, hAB, _, hBdim⟩ := exists_le_and_le_and_finrank_eq (le_top : A ≤ ⊤) hAle hBtop
  have hB_block : IsCuttingBlockingSet E (B : Set Y) r := hA.mono hAB
  have hlin_le :=
    (isCuttingBlockingSet_iff_linearityIndex_le_of_finrank_eq hk hrk hBdim).mp hB_block
  have hB_ge : k * (m - 1) + (k - m) ≤ Module.finrank F B := by
    rw [hBdim]
    have h1 : k * (m - 1) + k = k * m := by
      have hm1 : m - 1 + 1 = m := by omega
      calc k * (m - 1) + k = k * (m - 1 + 1) := by ring
        _ = k * m := by rw [hm1]
    have h2 : (k - 1) * m + m = k * m := by
      have hk1 : k - 1 + 1 = k := by omega
      calc (k - 1) * m + m = (k - 1 + 1) * m := by ring
        _ = k * m := by rw [hk1]
    omega
  have hlin_ge := le_linearityIndex_of_finrank_ge hk (Nat.sub_le k m) hB_ge
  omega

end LinearCuttingBlockingSets

end Papers.arxiv_2408_15592
