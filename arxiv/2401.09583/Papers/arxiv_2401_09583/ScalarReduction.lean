module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09583.BrsOrdinalComplemented
public import Papers.arxiv_2401_09583.FiniteScalarReduction
public import Papers.arxiv_2401_09583.RomegaBlockEmbed

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Scalar Reduction for Diagonal Operators on `R_ω^{p,0}`

This module proves Theorem `\label{close to a scalar of id}` of `arXiv:2401.09583`
(`R_omega_p.tex:1515-1549`): every diagonal operator `T : R_ω^{p,0} →L[ℝ] R_ω^{p,0}`
(`1 < p < ∞`) is an orthogonal factor with error `ε > 0` of `λ₀ • id` for some
`λ₀ ∈ 𝒜(𝒟(T))`.

## Main declarations

* `Papers.arxiv_2401_09583.BRS.exists_scalar_orthogFactorWithError`: Theorem
  `\label{close to a scalar of id}` with explicit orthogonal complementation witness `hR0`.
* `Papers.arxiv_2401_09583.BRS.exists_scalar_orthogFactorWithError'`: unconditional Theorem
  `\label{close to a scalar of id}` using Theorem 4.4 / Remark 4.11.

## Source correspondence

Formalizes Section 6 (`\label{close to a scalar of id}`, `R_omega_p.tex`, lines 1515–1549) of
`arXiv:2401.09583`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti.unitInterval
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2401_09583.BRS

/-! ### Part 1: Restriction of a diagonal operator on `R_ω^{p,0}` to `L_p^{M,0}` -/

private lemma compRomegaCoord_haarLp_local (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (I : DyadicIdx) :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (fun t : unitInterval ↦ romegaSeqMap t n)
      (measurePreserving_romegaCoord n) (I.haarLp p) = romegaHaarLp p n I := by
  refine Lp.ext ?_
  have hmp := measurePreserving_romegaCoord n
  filter_upwards [Lp.coeFn_compMeasurePreserving (I.haarLp p) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (I.coeFn_haarLp p),
    coeFn_romegaHaarLp p n I] with t h1 h2 h3
  change ((Lp.compMeasurePreserving (fun t ↦ romegaSeqMap t n) hmp)
    (I.haarLp p) : unitInterval → ℝ) t = _
  rw [h1, h2, h3, Function.comp_apply, romegaHaarFun_apply]

private def levelCoordEmbed (p : ℝ≥0∞) [Fact (1 ≤ p)] {M : ℕ} (hM : 1 ≤ M) :
    lpFinZero p M →ₗᵢ[ℝ] romegaZeroSubspace p :=
  let U := Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (fun t : unitInterval ↦ romegaSeqMap t M)
    (measurePreserving_romegaCoord M) (p := p)
  have hmem : ∀ f : lpFinZero p M, U f.1 ∈ romegaZeroSubspace p := fun f ↦ by
    have hf : f.1 ∈ Submodule.span ℝ
        ((fun I : DyadicIdx ↦ I.haarLp p) '' (dyadicUpTo (M - 1) : Set DyadicIdx)) := by
      rw [← lpFinZero_of_ne_zero p (by omega)]; exact f.2
    refine Submodule.span_induction (p := fun g _ ↦ U g ∈ romegaZeroSubspace p) ?_
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun g₁ g₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c g _ hg ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hg) hf
    rintro _ ⟨I, hI, rfl⟩
    rw [compRomegaCoord_haarLp_local p M I]
    exact romegaHaarLp_mem_romegaZeroSubspace p ⟨M, hM, I, Finset.mem_coe.mp hI⟩
  { toLinearMap :=
      { toFun := fun f ↦ ⟨U f.1, hmem f⟩
        map_add' := fun f₁ f₂ ↦ Subtype.ext (map_add U f₁.1 f₂.1)
        map_smul' := fun c f ↦ Subtype.ext (map_smul U c f.1) }
    norm_map' := fun f ↦ U.norm_map f.1 }

private lemma levelCoordEmbed_haarLpFinZero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M : ℕ} (hM : 1 ≤ M) (I : DyadicIdx) (hI : I ∈ dyadicUpTo (M - 1)) :
    levelCoordEmbed p hM (haarLpFinZero p hM I hI) =
      romegaHaarZero p ⟨M, hM, I, hI⟩ := by
  ext1
  change Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (fun t : unitInterval ↦ romegaSeqMap t M)
    (measurePreserving_romegaCoord M) (haarLpFinZero p hM I hI).1 =
    (romegaHaarZero p ⟨M, hM, I, hI⟩).1
  rw [coe_haarLpFinZero, coe_romegaHaarZero, compRomegaCoord_haarLp_local]

private def restrictDiagToFin (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (q : ℝ≥0∞)
    {M : ℕ} (hM : 1 ≤ M)
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) (hT_diag : IsRomegaDiagonal T) :
    lpFinZero p M →L[ℝ] lpFinZero p M :=
  LinearMap.mkContinuous
    ((haarFinZeroBasis p hp hM).constr ℝ fun I ↦
      romegaDiagEntry q T ⟨M, hM, I.1, I.2⟩ • haarLpFinZero p hM I.1 I.2)
    ‖T‖
    (fun f ↦ by
      let b := haarFinZeroBasis p hp hM
      let ι := levelCoordEmbed p hM
      have hf_repr : f = ∑ I : dyadicUpTo (M - 1), b.repr f I • haarLpFinZero p hM I.1 I.2 :=
        (b.sum_repr f).symm.trans
          (Finset.sum_congr rfl fun I _ ↦ by rw [haarFinZeroBasis_apply])
      have hcomm : ι ((b.constr ℝ fun I ↦
          romegaDiagEntry q T ⟨M, hM, I.1, I.2⟩ • haarLpFinZero p hM I.1 I.2) f) = T (ι f) := by
        conv_lhs => rw [hf_repr, map_sum, map_sum]
        conv_rhs => rw [hf_repr, map_sum, map_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [map_smul, ← haarFinZeroBasis_apply p hp hM I, Module.Basis.constr_basis,
          haarFinZeroBasis_apply, map_smul, map_smul, levelCoordEmbed_haarLpFinZero p hM I.1 I.2,
          map_smul, map_smul, levelCoordEmbed_haarLpFinZero p hM I.1 I.2,
          hT_diag.apply_romegaHaarZero q ⟨M, hM, I.1, I.2⟩]
      calc ‖(b.constr ℝ fun I ↦
              romegaDiagEntry q T ⟨M, hM, I.1, I.2⟩ • haarLpFinZero p hM I.1 I.2) f‖
          = ‖ι ((b.constr ℝ fun I ↦
              romegaDiagEntry q T ⟨M, hM, I.1, I.2⟩ • haarLpFinZero p hM I.1 I.2) f)‖ :=
            (ι.norm_map _).symm
        _ = ‖T (ι f)‖ := by rw [hcomm]
        _ ≤ ‖T‖ * ‖ι f‖ := T.le_opNorm _
        _ = ‖T‖ * ‖f‖ := by rw [ι.norm_map])

private lemma norm_restrictDiagToFin_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (q : ℝ≥0∞)
    {M : ℕ} (hM : 1 ≤ M)
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) (hT_diag : IsRomegaDiagonal T) :
    ‖restrictDiagToFin p hp q hM T hT_diag‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

private lemma restrictDiagToFin_isHaarDiagonalFin (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (q : ℝ≥0∞) {M : ℕ} (hM : 1 ≤ M)
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) (hT_diag : IsRomegaDiagonal T) :
    IsHaarDiagonalFin p hM (restrictDiagToFin p hp q hM T hT_diag) := by
  intro I hI
  refine ⟨romegaDiagEntry q T ⟨M, hM, I, hI⟩, ?_⟩
  change ((haarFinZeroBasis p hp hM).constr ℝ _) (haarLpFinZero p hM I hI) = _
  rw [← haarFinZeroBasis_apply p hp hM ⟨I, hI⟩, Module.Basis.constr_basis, haarFinZeroBasis_apply]

private lemma haarDiagEntryFinTotal_restrictDiagToFin (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (q : ℝ≥0∞) {M : ℕ} (hM : 1 ≤ M)
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) (hT_diag : IsRomegaDiagonal T)
    {J : DyadicIdx} (hJ : J ∈ dyadicUpTo (M - 1)) :
    haarDiagEntryFinTotal hM (restrictDiagToFin p hp q hM T hT_diag) J =
      romegaDiagEntry q T ⟨M, hM, J, hJ⟩ := by
  rw [haarDiagEntryFinTotal_eq hM _ hJ]
  have h1 := (restrictDiagToFin_isHaarDiagonalFin p hp q hM T hT_diag).apply_haarLpFinZero p hM J hJ
  have h2 : restrictDiagToFin p hp q hM T hT_diag (haarLpFinZero p hM J hJ) =
      romegaDiagEntry q T ⟨M, hM, J, hJ⟩ • haarLpFinZero p hM J hJ := by
    change ((haarFinZeroBasis p hp hM).constr ℝ _) (haarLpFinZero p hM J hJ) = _
    rw [← haarFinZeroBasis_apply p hp hM ⟨J, hJ⟩, Module.Basis.constr_basis, haarFinZeroBasis_apply]
  have hne : haarLpFinZero p hM J hJ ≠ 0 := by
    intro h0
    have hnorm : ‖(haarLpFinZero p hM J hJ : lpFinZero p M)‖ = 0 := by rw [h0, norm_zero]
    change ‖J.haarLp p‖ = 0 at hnorm
    rw [DyadicIdx.haarLp_norm Fact.out hp J] at hnorm
    linarith [Real.rpow_pos_of_pos J.measure_pos (1 / p.toReal)]
  exact smul_left_injective ℝ hne (h1.symm.trans h2)

private lemma diagEntryAvgFin_restrictDiagToFin_subset (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (q : ℝ≥0∞) {M : ℕ} (hM : 1 ≤ M)
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) (hT_diag : IsRomegaDiagonal T) :
    diagEntryAvgFin hM (restrictDiagToFin p hp q hM T hT_diag) ⊆ romegaDiagAvgSet q T := by
  rintro r ⟨s, hsne, hs_sub, rfl⟩
  let φ : { J : DyadicIdx // J ∈ s } → DOmegaIdx := fun J ↦ ⟨M, hM, J.1, hs_sub J.2⟩
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ Subtype.ext (congrArg DOmegaIdx.interval h)
  rw [romegaDiagAvgSet_def]
  refine ⟨s.attach.image φ, Finset.Nonempty.image (Finset.attach_nonempty_iff.2 hsne) φ, ?_⟩
  rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_attach,
    Finset.sum_image fun _ _ _ _ h ↦ hφ_inj h, ← Finset.sum_attach s
      (fun J ↦ haarDiagEntryFinTotal hM (restrictDiagToFin p hp q hM T hT_diag) J)]
  congr 1
  exact Finset.sum_congr rfl fun J _ ↦
    haarDiagEntryFinTotal_restrictDiagToFin p hp q hM T hT_diag (hs_sub J.2)

/-! ### Part 2: Level selection, finite-level extraction, and diagonal compression -/

private def scalarLevelSeq (Γ ε' : ℝ) : ℕ → ℕ
  | 0 => Nat.ceil (7 + 4 * Γ / ε' + 2 * Real.logb 2 (Γ / ε')) + 2
  | k + 1 =>
    max (scalarLevelSeq Γ ε' k + 1)
      (Nat.ceil (((k + 1 + 1 : ℕ) : ℝ) + 6 + ((k + 1 + 1 : ℕ) : ℝ) * (4 * Γ / ε') +
        3 * Real.logb 2 ((k + 1 + 1 : ℕ) : ℝ) + 2 * Real.logb 2 (Γ / ε')) + k + 3)

private lemma scalarLevelSeq_strictMono (Γ ε' : ℝ) : StrictMono (scalarLevelSeq Γ ε') :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [scalarLevelSeq]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma scalarLevelSeq_ge_succ (Γ ε' : ℝ) (k : ℕ) :
    k + 1 ≤ scalarLevelSeq Γ ε' k := by
  cases k with
  | zero => rw [scalarLevelSeq]; omega
  | succ k => rw [scalarLevelSeq]; exact le_trans (by omega) (le_max_right _ _)

private lemma scalarLevelSeq_one_le (Γ ε' : ℝ) (k : ℕ) :
    1 ≤ scalarLevelSeq Γ ε' k :=
  le_trans (by omega) (scalarLevelSeq_ge_succ Γ ε' k)

private lemma scalarLevelSeq_lt (Γ ε' : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) + 6 + ((k + 1 : ℕ) : ℝ) * (4 * Γ / ε') +
      3 * Real.logb 2 ((k + 1 : ℕ) : ℝ) + 2 * Real.logb 2 (Γ / ε') <
      scalarLevelSeq Γ ε' k := by
  cases k with
  | zero =>
    have hceil := Nat.le_ceil (7 + 4 * Γ / ε' + 2 * Real.logb 2 (Γ / ε'))
    rw [scalarLevelSeq]; push_cast
    rw [Real.logb_one, mul_zero, add_zero]
    linarith
  | succ k =>
    have hceil := Nat.le_ceil (((k + 1 + 1 : ℕ) : ℝ) + 6 +
      ((k + 1 + 1 : ℕ) : ℝ) * (4 * Γ / ε') +
      3 * Real.logb 2 ((k + 1 + 1 : ℕ) : ℝ) + 2 * Real.logb 2 (Γ / ε'))
    have hle : Nat.ceil (((k + 1 + 1 : ℕ) : ℝ) + 6 + ((k + 1 + 1 : ℕ) : ℝ) * (4 * Γ / ε') +
        3 * Real.logb 2 ((k + 1 + 1 : ℕ) : ℝ) + 2 * Real.logb 2 (Γ / ε')) + k + 3 ≤
        scalarLevelSeq Γ ε' (k + 1) := by
      rw [scalarLevelSeq]; exact le_max_right _ _
    have hleR : ((Nat.ceil (((k + 1 + 1 : ℕ) : ℝ) + 6 + ((k + 1 + 1 : ℕ) : ℝ) * (4 * Γ / ε') +
        3 * Real.logb 2 ((k + 1 + 1 : ℕ) : ℝ) + 2 * Real.logb 2 (Γ / ε')) + k + 3 : ℕ) : ℝ) ≤
        scalarLevelSeq Γ ε' (k + 1) := by exact_mod_cast hle
    push_cast at hceil hleR ⊢
    linarith

private structure ScalarLevelData (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (m M : ℕ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p)) (ε' : ℝ) where
  lam₀ : ℝ
  B : DyadicIdx → Finset DyadicIdx
  σ : ∀ I, SignCube (B I)
  lam_I : DyadicIdx → ℝ
  hlam₀ : lam₀ ∈ romegaDiagAvgSet (ENNReal.ofReal (p / (p - 1))) T
  hB_sub : ∀ I ∈ dyadicUpTo (m - 1), ∃ l < M, B I ⊆ dyadicLevel l
  hdisj : ∀ I₁ ∈ dyadicUpTo (m - 1), ∀ I₂ ∈ dyadicUpTo (m - 1),
    I₁ ≠ I₂ → Disjoint (B I₁) (B I₂)
  hid : IdentDistrib (fun (t : unitInterval) (I : dyadicUpTo (m - 1)) ↦ I.1.haarFun t)
    (fun (t : unitInterval) (I : dyadicUpTo (m - 1)) ↦
      randHaarBlock (B I.1) (σ I.1) t) volume volume
  hlam_eq : ∀ (I : DyadicIdx) (hI : I ∈ dyadicUpTo (m - 1)),
    I.measure⁻¹ * ∑ J ∈ (B I).attach,
      J.1.measure * romegaDiagEntry (ENNReal.ofReal (p / (p - 1))) T
        ⟨M, by obtain ⟨l, hlM, _⟩ := hB_sub I hI; omega, J.1, mem_dyadicUpTo.2 (by
          obtain ⟨l, hlM, hBl⟩ := hB_sub I hI
          rw [mem_dyadicLevel.1 (hBl J.2)]; omega)⟩ = lam_I I
  hlam_close : ∀ I ∈ dyadicUpTo (m - 1), |lam_I I - lam₀| ≤ 3 * ε' / 4

private lemma exists_scalarLevelData {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) {Γ ε' : ℝ} (hΓ : 0 < Γ) (hε' : 0 < ε')
    (hM_ineq : (m : ℝ) + 6 + (m : ℝ) * (4 * Γ / ε') + 3 * Real.logb 2 m +
      2 * Real.logb 2 (Γ / ε') < M)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p))
    (hT_diag : IsRomegaDiagonal T) (hT_norm : ‖T‖ ≤ Γ) :
    Nonempty (ScalarLevelData p m M T ε') := by
  let pE := ENNReal.ofReal p
  let qE := ENNReal.ofReal (p / (p - 1))
  have hp_ne : pE ≠ ∞ := ENNReal.ofReal_ne_top
  have hM : 1 ≤ M := hm.trans hmM
  let T_M := restrictDiagToFin pE hp_ne qE hM T hT_diag
  obtain ⟨lam₀, B, σ, lam_I, hlam₀, hB_sub, hdisj, hid, hlam_eq, hlam_close⟩ :=
    exists_stabilized_blocks_of_lpFinZero hp hm hmM hΓ hε' hM_ineq T_M
      (restrictDiagToFin_isHaarDiagonalFin pE hp_ne qE hM T hT_diag)
      ((norm_restrictDiagToFin_le pE hp_ne qE hM T hT_diag).trans hT_norm)
  refine ⟨⟨lam₀, B, σ, lam_I,
    diagEntryAvgFin_restrictDiagToFin_subset pE hp_ne qE hM T hT_diag hlam₀,
    hB_sub, hdisj, hid, fun I hI ↦ ?_, hlam_close⟩⟩
  have hattach : (∑ J ∈ B I, J.measure * haarDiagEntryFinTotal hM T_M J) =
      ∑ J ∈ (B I).attach, J.1.measure * haarDiagEntryFinTotal hM T_M J.1 :=
    (Finset.sum_attach (B I) (fun J ↦ J.measure * haarDiagEntryFinTotal hM T_M J)).symm
  rw [← hlam_eq I hI, hattach]
  congr 1
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  obtain ⟨l, hlM, hBl⟩ := hB_sub I hI
  have hJM : J.1 ∈ dyadicUpTo (M - 1) := by
    rw [mem_dyadicUpTo, mem_dyadicLevel.1 (hBl J.2)]; omega
  rw [haarDiagEntryFinTotal_restrictDiagToFin pE hp_ne qE hM T hT_diag hJM]

private def getScalarLevelData {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) {Γ ε' : ℝ} (hΓ : 0 < Γ) (hε' : 0 < ε')
    (hM_ineq : (m : ℝ) + 6 + (m : ℝ) * (4 * Γ / ε') + 3 * Real.logb 2 m +
      2 * Real.logb 2 (Γ / ε') < M)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p))
    (hT_diag : IsRomegaDiagonal T) (hT_norm : ‖T‖ ≤ Γ) :
    ScalarLevelData p m M T ε' :=
  Classical.choice (exists_scalarLevelData hp hm hmM hΓ hε' hM_ineq T hT_diag hT_norm)

private lemma identDistrib_restrict_upTo {m n : ℕ} (hnm : n ≤ m)
    (B : DyadicIdx → Finset DyadicIdx) (σ : ∀ I, SignCube (B I))
    (hid : IdentDistrib (fun (t : unitInterval) (I : dyadicUpTo (m - 1)) ↦ I.1.haarFun t)
      (fun (t : unitInterval) (I : dyadicUpTo (m - 1)) ↦
        randHaarBlock (B I.1) (σ I.1) t) volume volume) :
    IdentDistrib (fun (t : unitInterval) (I : dyadicUpTo (n - 1)) ↦ I.1.haarFun t)
      (fun (t : unitInterval) (I : dyadicUpTo (n - 1)) ↦
        randHaarBlock (B I.1) (σ I.1) t) volume volume := by
  let proj : (dyadicUpTo (m - 1) → ℝ) → (dyadicUpTo (n - 1) → ℝ) := fun v I ↦
    v ⟨I.1, mem_dyadicUpTo.2 (le_trans (mem_dyadicUpTo.1 I.2) (Nat.sub_le_sub_right hnm 1))⟩
  have hproj_meas : Measurable proj := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  exact hid.comp hproj_meas

private lemma integral_romegaRandBlockLp_mul_sum {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (B₁ B₂ : Finset DyadicIdx) (M₁ M₂ : ℕ) (θ₁ : SignCube B₁) (c₂ : B₂ → ℝ) :
    lpDualPairing (romegaRandBlockLp q B₁ M₁ θ₁)
      (∑ K₂ ∈ B₂.attach, c₂ K₂ • romegaHaarLp p M₂ K₂.1) =
      ∑ K₁ ∈ B₁.attach, ∑ K₂ ∈ B₂.attach,
        radSign (θ₁ K₁) * c₂ K₂ * (if M₁ = M₂ ∧ K₁.1 = K₂.1 then K₁.1.measure else 0) := by
  rw [romegaRandBlockLp_def, lpDualPairing_def]
  let g : Lp ℝ p (volume : Measure unitInterval) :=
    ∑ K₂ ∈ B₂.attach, c₂ K₂ • romegaHaarLp p M₂ K₂.1
  have hae₁ : (fun t ↦ ((∑ K₁ ∈ B₁.attach, radSign (θ₁ K₁) • romegaHaarLp q M₁ K₁.1 :
        Lp ℝ q volume) : unitInterval → ℝ) t * (g : unitInterval → ℝ) t) =ᵐ[volume]
      fun t ↦ ∑ K₁ ∈ B₁.attach,
        radSign (θ₁ K₁) * (romegaHaarFun M₁ K₁.1 t * (g : unitInterval → ℝ) t) := by
    filter_upwards [coeFn_finsetSum_smul B₁.attach (fun K₁ ↦ radSign (θ₁ K₁))
      (fun K₁ ↦ romegaHaarLp q M₁ K₁.1) (fun K₁ ↦ coeFn_romegaHaarLp q M₁ K₁.1)] with t ht
    rw [ht, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint₁ : ∀ K₁ ∈ B₁.attach,
      Integrable (fun t ↦ radSign (θ₁ K₁) * (romegaHaarFun M₁ K₁.1 t * (g : unitInterval → ℝ) t))
        volume := fun K₁ _ ↦
    (bdd_mul_integrable_and_abs_le (measurable_romegaHaarFun M₁ K₁.1).aestronglyMeasurable
      (ae_of_all _ (abs_romegaHaarFun_le_one M₁ K₁.1)) g).1.const_mul _
  rw [integral_congr_ae hae₁, integral_finsetSum B₁.attach hint₁]
  refine Finset.sum_congr rfl fun K₁ _ ↦ ?_
  rw [integral_const_mul]
  have hae₂ : (fun t ↦ romegaHaarFun M₁ K₁.1 t * (g : unitInterval → ℝ) t) =ᵐ[volume]
      fun t ↦ ∑ K₂ ∈ B₂.attach, c₂ K₂ * (romegaHaarFun M₁ K₁.1 t * romegaHaarFun M₂ K₂.1 t) := by
    filter_upwards [coeFn_finsetSum_smul B₂.attach c₂ (fun K₂ ↦ romegaHaarLp p M₂ K₂.1)
      (fun K₂ ↦ coeFn_romegaHaarLp p M₂ K₂.1)] with t ht
    change romegaHaarFun M₁ K₁.1 t * ((∑ K₂ ∈ B₂.attach, c₂ K₂ • romegaHaarLp p M₂ K₂.1 :
      Lp ℝ p volume) : unitInterval → ℝ) t = _
    rw [ht, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint₂ : ∀ K₂ ∈ B₂.attach,
      Integrable (fun t ↦ c₂ K₂ * (romegaHaarFun M₁ K₁.1 t * romegaHaarFun M₂ K₂.1 t))
        volume := fun K₂ _ ↦
    (Integrable.of_bound ((measurable_romegaHaarFun M₁ K₁.1).mul
      (measurable_romegaHaarFun M₂ K₂.1)).aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by
        change |romegaHaarFun M₁ K₁.1 t * romegaHaarFun M₂ K₂.1 t| ≤ 1
        rw [abs_mul]
        exact (mul_le_mul (abs_romegaHaarFun_le_one M₁ K₁.1 t)
          (abs_romegaHaarFun_le_one M₂ K₂.1 t) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1))).const_mul _
  rw [integral_congr_ae hae₂, integral_finsetSum B₂.attach hint₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K₂ _ ↦ ?_
  rw [integral_const_mul, ← mul_assoc]
  by_cases hM : M₁ = M₂
  · subst hM
    simp only [true_and, integral_romegaHaarFun_mul_same]
  · simp only [hM, false_and, ↓reduceIte, integral_romegaHaarFun_mul_ne hM, mul_zero]

private lemma orthogCompress_scalarBlock_diag {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT_diag : IsRomegaDiagonal T)
    (N : ℕ → ℕ) (hN_inj : Function.Injective N)
    (B : DOmegaIdx → Finset DyadicIdx) (θ : ∀ x, SignCube (B x))
    (hB_sub : ∀ x : DOmegaIdx, ∃ l < N x.level, B x ⊆ dyadicLevel l)
    (hdisj_B : ∀ x₁ x₂ : DOmegaIdx, x₁.level = x₂.level → x₁ ≠ x₂ → Disjoint (B x₁) (B x₂))
    (lam_I : DOmegaIdx → ℝ)
    (hlam_eq : ∀ x : DOmegaIdx,
      x.interval.measure⁻¹ * ∑ J ∈ (B x).attach,
        J.1.measure * romegaDiagEntry (ENNReal.ofReal (p / (p - 1))) T
          ⟨N x.level, by obtain ⟨l, hlN, _⟩ := hB_sub x; omega, J.1, mem_dyadicUpTo.2 (by
            obtain ⟨l, hlN, hBl⟩ := hB_sub x
            rw [mem_dyadicLevel.1 (hBl J.2)]
            omega)⟩ = lam_I x)
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)))
    (hj_apply : ∀ x : DOmegaIdx, (j (romegaHaarZero (ENNReal.ofReal p) x)).1 =
      romegaRandBlockLp (ENNReal.ofReal p) (B x) (N x.level) (θ x))
    (x : DOmegaIdx) :
    j.orthogCompress hR0 T (romegaHaarZero (ENNReal.ofReal p) x) =
      lam_I x • romegaHaarZero (ENNReal.ofReal p) x := by
  let pE := ENNReal.ofReal p
  let qE := ENNReal.ofReal (p / (p - 1))
  let hYj := hR0.of_distributionalIso j.isoRange
  have hJM (y : DOmegaIdx) (J : B y) : J.1 ∈ dyadicUpTo (N y.level - 1) := by
    obtain ⟨l, hlN, hBl⟩ := hB_sub y
    rw [mem_dyadicUpTo, mem_dyadicLevel.1 (hBl J.2)]
    omega
  have hN_pos (y : DOmegaIdx) : 1 ≤ N y.level := by
    obtain ⟨l, hlN, _⟩ := hB_sub y; omega
  have hjx_zero : j (romegaHaarZero pE x) =
      ∑ J ∈ (B x).attach, radSign (θ x J) •
        romegaHaarZero pE ⟨N x.level, hN_pos x, J.1, hJM x J⟩ := by
    ext1
    rw [hj_apply x, romegaRandBlockLp_def, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [SetLike.val_smul, coe_romegaHaarZero]
  have hTx : (T (j (romegaHaarZero pE x))).1 =
      ∑ J ∈ (B x).attach,
        (radSign (θ x J) * romegaDiagEntry qE T ⟨N x.level, hN_pos x, J.1, hJM x J⟩) •
          romegaHaarLp pE (N x.level) J.1 := by
    rw [hjx_zero, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [map_smul, hT_diag.apply_romegaHaarZero qE ⟨N x.level, hN_pos x, J.1, hJM x J⟩,
      smul_smul, SetLike.val_smul, coe_romegaHaarZero]
  have hproj : hYj.orthogProjLp (T (j (romegaHaarZero pE x))).1 =
      (j (lam_I x • romegaHaarZero pE x)).1 := by
    rw [orthogProjLp_distributionalEmbedding_eq_tsum hp hR0 j]
    have hterm (z : DOmegaIdx) :
        (z.interval.measure⁻¹ * lpDualPairing (romegaCopyLq p j z)
          (T (j (romegaHaarZero pE x))).1) • (j (romegaHaarZero pE z)).1 =
          if z = x then (j (lam_I x • romegaHaarZero pE x)).1 else 0 := by
      rw [lpDualPairing_romegaCopyLq_eq hp hR0 j (hj_apply z), hTx,
        integral_romegaRandBlockLp_mul_sum]
      by_cases hzx : z = x
      · subst hzx
        rw [ite_eq_left rfl, map_smul, SetLike.val_smul]
        congr 1
        have hsum_eq : ∑ K₁ ∈ (B z).attach, ∑ K₂ ∈ (B z).attach,
            radSign (θ z K₁) * (radSign (θ z K₂) *
              romegaDiagEntry qE T ⟨N z.level, hN_pos z, K₂.1, hJM z K₂⟩) *
              (if N z.level = N z.level ∧ K₁.1 = K₂.1 then K₁.1.measure else 0) =
            ∑ K₁ ∈ (B z).attach,
              K₁.1.measure * romegaDiagEntry qE T ⟨N z.level, hN_pos z, K₁.1, hJM z K₁⟩ := by
          refine Finset.sum_congr rfl fun K₁ _ ↦ ?_
          rw [Finset.sum_eq_single K₁ (fun K₂ _ hne ↦ by
              have hne' : ¬ (N z.level = N z.level ∧ K₁.1 = K₂.1) := fun ⟨_, h⟩ ↦
                hne (Subtype.ext h.symm)
              rw [ite_eq_right hne', mul_zero])
            (fun h ↦ absurd (Finset.mem_attach _ K₁) h), ite_eq_left ⟨rfl, rfl⟩,
            show radSign (θ z K₁) * (radSign (θ z K₁) *
              romegaDiagEntry qE T ⟨N z.level, hN_pos z, K₁.1, hJM z K₁⟩) * K₁.1.measure =
              radSign (θ z K₁) ^ 2 *
                (K₁.1.measure * romegaDiagEntry qE T ⟨N z.level, hN_pos z, K₁.1, hJM z K₁⟩) by
              ring,
            radSign_sq, one_mul]
        rw [hsum_eq]
        exact hlam_eq z
      · rw [ite_eq_right hzx]
        have hzero : ∑ K₁ ∈ (B z).attach, ∑ K₂ ∈ (B x).attach,
            radSign (θ z K₁) * (radSign (θ x K₂) *
              romegaDiagEntry qE T ⟨N x.level, hN_pos x, K₂.1, hJM x K₂⟩) *
              (if N z.level = N x.level ∧ K₁.1 = K₂.1 then K₁.1.measure else 0) = 0 := by
          refine Finset.sum_eq_zero fun K₁ _ ↦ Finset.sum_eq_zero fun K₂ _ ↦ ?_
          by_cases hlev : z.level = x.level
          · have hdisj := hdisj_B z x hlev hzx
            have hneK : K₁.1 ≠ K₂.1 := fun h ↦ Finset.disjoint_left.1 hdisj K₁.2 (h ▸ K₂.2)
            rw [ite_eq_right (fun ⟨_, h⟩ ↦ hneK h), mul_zero]
          · have hneN : N z.level ≠ N x.level := fun h ↦ hlev (hN_inj h)
            rw [ite_eq_right (fun ⟨h, _⟩ ↦ hneN h), mul_zero]
        rw [hzero, mul_zero, zero_smul]
    rw [tsum_congr hterm, tsum_ite_eq x _]
  rw [j.orthogCompress_apply hR0]
  exact (congrArg j.symmRange (Subtype.ext hproj :
    (⟨hYj.orthogProjLp (T (j (romegaHaarZero pE x))).1, hYj.orthogProjLp_mem _⟩ : j.range) =
      ⟨(j (lam_I x • romegaHaarZero pE x)).1, j.mem_range.mpr ⟨_, rfl⟩⟩)).trans
    (j.symmRange_apply_self _)

/-! ### Part 3: Main scalar reduction theorem -/

/-- **Theorem `\label{close to a scalar of id}`** (`arXiv:2401.09583`, Section 6,
`R_omega_p.tex:1515-1549`): every diagonal operator `T : R_ω^{p,0} →L[ℝ] R_ω^{p,0}` (`1 < p < ∞`)
is an orthogonal factor with error `ε > 0` of `λ₀ • id` for some `λ₀ ∈ 𝒜(𝒟(T))`. -/
theorem exists_scalar_orthogFactorWithError {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p))
    (hT_diag : IsRomegaDiagonal T) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam₀ ∈ romegaDiagAvgSet (ENNReal.ofReal (p / (p - 1))) T,
      IsOrthogFactorWithError hR0 ε T
        (lam₀ • ContinuousLinearMap.id ℝ (romegaZeroSubspace (ENNReal.ofReal p))) := by
  obtain ⟨_, hpq, hq1, _, _⟩ := conjExponent_dr hp
  have _ := hpq.ennrealOfReal
  have _ : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := ⟨hq1⟩
  let pE := ENNReal.ofReal p
  let qE := ENNReal.ofReal (p / (p - 1))
  have hp_ne : pE ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_ne : qE ≠ ∞ := ENNReal.ofReal_ne_top
  have hpstar_pos : 0 < burkholderPStar p - 1 := by linarith [one_le_burkholderPStar_sub_one hp]
  let Γ : ℝ := max ‖T‖ 1
  have hΓ : 0 < Γ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε' : ℝ := ε / (4 * (burkholderPStar p - 1) ^ 2)
  have hε' : 0 < ε' := by positivity
  let Mseq : ℕ → ℕ := scalarLevelSeq Γ ε'
  have hM_mono : StrictMono Mseq := scalarLevelSeq_strictMono Γ ε'
  have hM_ge (k : ℕ) : k + 1 ≤ Mseq k := scalarLevelSeq_ge_succ Γ ε' k
  let Dseq : ∀ k : ℕ, ScalarLevelData p (k + 1) (Mseq k) T ε' := fun k ↦
    getScalarLevelData hp (by omega) (hM_ge k) hΓ hε' (scalarLevelSeq_lt Γ ε' k) T hT_diag
      (le_max_left _ _)
  have hlamSeq_bdd (k : ℕ) : (Dseq k).lam₀ ∈ Set.Icc (-‖T‖) ‖T‖ := by
    have hmem := (Dseq k).hlam₀
    rw [romegaDiagAvgSet_def] at hmem
    obtain ⟨s, hsne, hs⟩ := hmem
    rw [hs, Set.mem_Icc, ← abs_le, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    calc (s.card : ℝ)⁻¹ * |∑ y ∈ s, romegaDiagEntry qE T y|
        ≤ (s.card : ℝ)⁻¹ * ∑ y ∈ s, |romegaDiagEntry qE T y| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.2 (Nat.cast_nonneg _))
      _ ≤ (s.card : ℝ)⁻¹ * ∑ _y ∈ s, ‖T‖ := by
          gcongr with y _
          exact abs_romegaDiagEntry_le_opNorm hp_ne hq_ne T y
      _ = ‖T‖ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.2 hsne.card_pos.ne'), one_mul]
  obtain ⟨lam_inf, _, φ, hφ_mono, hφ_tendsto⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_Icc (-‖T‖) ‖T‖) hlamSeq_bdd
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hφ_tendsto (ε' / 2) (by positivity)
  let lam₀ : ℝ := (Dseq (φ K)).lam₀
  have hlam₀ : lam₀ ∈ romegaDiagAvgSet qE T := (Dseq (φ K)).hlam₀
  let idx (n : ℕ) : ℕ := φ (K + n)
  have hidx_mono : StrictMono idx := fun a b hab ↦ hφ_mono (by omega)
  have hidx_ge (n : ℕ) : n ≤ idx n := le_trans (Nat.le_add_left n K) (hφ_mono.id_le (K + n))
  let N : ℕ → ℕ := fun n ↦ Mseq (idx n)
  have hN_inj : Function.Injective N := (hM_mono.comp hidx_mono).injective
  let B : DOmegaIdx → Finset DyadicIdx := fun x ↦ (Dseq (idx x.level)).B x.interval
  let θ : ∀ x : DOmegaIdx, SignCube (B x) := fun x ↦ (Dseq (idx x.level)).σ x.interval
  let lam_I : DOmegaIdx → ℝ := fun x ↦ (Dseq (idx x.level)).lam_I x.interval
  have hx_mem_idx (x : DOmegaIdx) : x.interval ∈ dyadicUpTo (idx x.level + 1 - 1) := by
    have hle : x.level - 1 ≤ idx x.level + 1 - 1 := by have := hidx_ge x.level; omega
    exact mem_dyadicUpTo.2 (le_trans (mem_dyadicUpTo.1 x.interval_mem) hle)
  have hB_sub (x : DOmegaIdx) : ∃ l < N x.level, B x ⊆ dyadicLevel l :=
    (Dseq (idx x.level)).hB_sub x.interval (hx_mem_idx x)
  have hdisj_B (x₁ x₂ : DOmegaIdx) (hlev : x₁.level = x₂.level) (hne : x₁ ≠ x₂) :
      Disjoint (B x₁) (B x₂) := by
    have hint : x₁.interval ≠ x₂.interval := fun h ↦ hne (DOmegaIdx.ext hlev h)
    have hdisj := (Dseq (idx x₁.level)).hdisj x₁.interval (hx_mem_idx x₁) x₂.interval
      (hlev ▸ hx_mem_idx x₂) hint
    change Disjoint ((Dseq (idx x₁.level)).B x₁.interval) ((Dseq (idx x₂.level)).B x₂.interval)
    rw [← hlev]
    exact hdisj
  have hlevel (n : ℕ) (hn : 1 ≤ n) :
      IdentDistrib (fun (t : unitInterval) (I : dyadicUpTo (n - 1)) ↦ I.1.haarFun t)
        (fun (t : unitInterval) (I : dyadicUpTo (n - 1)) ↦
          randHaarBlock (B ⟨n, hn, I.1, I.2⟩) (θ ⟨n, hn, I.1, I.2⟩) t) volume volume :=
    identDistrib_restrict_upTo (le_trans (hidx_ge n) (Nat.le_succ _))
      (Dseq (idx n)).B (Dseq (idx n)).σ (Dseq (idx n)).hid
  have hlam_eq (x : DOmegaIdx) :
      x.interval.measure⁻¹ * ∑ J ∈ (B x).attach,
        J.1.measure * romegaDiagEntry qE T ⟨N x.level, by obtain ⟨l, hlN, _⟩ := hB_sub x; omega,
          J.1, mem_dyadicUpTo.2 (by
            obtain ⟨l, hlN, hBl⟩ := hB_sub x
            rw [mem_dyadicLevel.1 (hBl J.2)]
            omega)⟩ = lam_I x :=
    (Dseq (idx x.level)).hlam_eq x.interval (hx_mem_idx x)
  have hlam_close (x : DOmegaIdx) : |lam_I x - lam₀| ≤ 2 * ε' := by
    have h1 : |lam_I x - (Dseq (idx x.level)).lam₀| ≤ 3 * ε' / 4 :=
      (Dseq (idx x.level)).hlam_close x.interval (hx_mem_idx x)
    have h2 : dist ((Dseq (idx x.level)).lam₀) lam_inf < ε' / 2 := hK (K + x.level) (by omega)
    have h3 : dist lam₀ lam_inf < ε' / 2 := hK K le_rfl
    rw [Real.dist_eq] at h2 h3
    have htri : |lam_I x - lam₀| ≤ |lam_I x - (Dseq (idx x.level)).lam₀| +
        |(Dseq (idx x.level)).lam₀ - lam_inf| + |lam_inf - lam₀| := by
      have h12 := abs_add_le (lam_I x - (Dseq (idx x.level)).lam₀)
        ((Dseq (idx x.level)).lam₀ - lam_inf + (lam_inf - lam₀))
      have h23 := abs_add_le ((Dseq (idx x.level)).lam₀ - lam_inf) (lam_inf - lam₀)
      have heq : (lam_I x - (Dseq (idx x.level)).lam₀) +
          ((Dseq (idx x.level)).lam₀ - lam_inf + (lam_inf - lam₀)) = lam_I x - lam₀ := by ring
      rw [heq] at h12
      exact h12.trans ((add_le_add_right h23 _).trans_eq (add_assoc _ _ _).symm)
    rw [abs_sub_comm lam_inf lam₀] at htri
    linarith
  let bZero : DOmegaIdx → romegaZeroSubspace pE := fun x ↦
    romegaRandBlockZero (hB_sub x).choose_spec.1 (hB_sub x).choose_spec.2 (θ x)
  have hbZero_coe (x : DOmegaIdx) : (bZero x : Lp ℝ pE (volume : Measure unitInterval)) =
      romegaRandBlockLp pE (B x) (N x.level) (θ x) :=
    coe_romegaRandBlockZero (hB_sub x).choose_spec.1 (hB_sub x).choose_spec.2 (θ x)
  obtain ⟨j, hj_apply⟩ := linearExtendOfIdentDistrib hp bZero fun c ↦ by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
      identDistrib_finsupp_sum_of_level N hN_inj B θ bZero hbZero_coe hlevel c
  have hj_coe (x : DOmegaIdx) : (j (romegaHaarZero pE x)).1 =
      romegaRandBlockLp pE (B x) (N x.level) (θ x) := by
    rw [hj_apply x, hbZero_coe x]
  obtain ⟨D, ⟨hD_basis, hD_norm⟩, hD_uniq⟩ :=
    exists_romegaDiag_op hp (M := 2 * ε') hlam_close
  have hD_eq : j.orthogCompress hR0 T -
      lam₀ • ContinuousLinearMap.id ℝ (romegaZeroSubspace pE) = D := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have hcl : IsClosed { v : romegaZeroSubspace pE |
        (j.orthogCompress hR0 T - lam₀ • ContinuousLinearMap.id ℝ (romegaZeroSubspace pE)) v =
          D v } :=
      isClosed_eq (j.orthogCompress hR0 T -
        lam₀ • ContinuousLinearMap.id ℝ (romegaZeroSubspace pE)).continuous D.continuous
    refine hcl.closure_subset_iff.2 (fun v hv ↦ ?_)
      ((dense_romegaHaarZero_span p hp).closure_eq ▸ Set.mem_univ u)
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
    simp only [Set.mem_ofPred_eq, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, map_smul]; congr 1
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      orthogCompress_scalarBlock_diag hp hR0 T hT_diag N hN_inj B θ hB_sub hdisj_B lam_I hlam_eq
        j hj_coe x, hD_basis x]
    exact (sub_smul (lam_I x) lam₀ (romegaHaarZero (ENNReal.ofReal p) x)).symm
  refine ⟨lam₀, hlam₀, j, ?_⟩
  rw [hD_eq]
  refine hD_norm.trans_lt ?_
  have hsq : (burkholderPStar p - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hpstar_pos.ne'
  calc (burkholderPStar p - 1) ^ 2 * (2 * (ε / (4 * (burkholderPStar p - 1) ^ 2)))
      = ε / 2 := by field_simp; norm_num
    _ < ε := half_lt_self hε

/-- **Theorem `\label{close to a scalar of id}`** (unconditional form using Theorem 4.4 /
Remark 4.11): for every `1 < p < ∞`, every diagonal operator `T : R_ω^{p,0} →L[ℝ] R_ω^{p,0}` is
an orthogonal factor with error `ε > 0` of `λ₀ • id` for some `λ₀ ∈ 𝒜(𝒟(T))`. -/
theorem exists_scalar_orthogFactorWithError' {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p))
    (hT_diag : IsRomegaDiagonal T) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam₀ ∈ romegaDiagAvgSet (ENNReal.ofReal (p / (p - 1))) T,
      IsOrthogFactorWithError (isOrthogComplemented_romegaZeroSubspace hp) ε T
        (lam₀ • ContinuousLinearMap.id ℝ (romegaZeroSubspace (ENNReal.ofReal p))) :=
  exists_scalar_orthogFactorWithError hp (isOrthogComplemented_romegaZeroSubspace hp) T hT_diag hε

end Papers.arxiv_2401_09583.BRS
