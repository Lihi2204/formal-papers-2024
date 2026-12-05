module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "On collectively
   sigma-Levi sets of operators", arXiv:2408.03686 (v1, 2024-08-07),
   https://arxiv.org/abs/2408.03686v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import Papers.arxiv_2408_03686.OrderConvergence
public import Papers.arxiv_2408_03686.BanachLattices
public import TauCeti.Algebra.Module.LinearMap.FiniteRank
public import TauCeti.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.Normed.BanachLattice.OrderedDual

/-!
# $\sigma$-Levi, Quasi-$\mathrm{c}$-$\sigma$-Levi, and Quasi-$\sigma$-Levi Operators

This module formalizes Section 1, Definition 1 (`\label{order-to-topology}`, lines 86–106), the
inclusion hierarchy (lines 110–111), and Lemma 1 (`\label{prop2}`, lines 145–198) of Emelyanov's
paper *On collectively $\sigma$-Levi sets of operators* (`arXiv:2408.03686`), together with the
normed-lattice convergence bridges required by Lemma 1 `ii)`–`iii)` (reusing the Riesz–Kantorovich
dual-lattice decomposition `OrderedDual` / `StrongDual.posPart` from
`PaperLib.Analysis.Normed.BanachLattice.OrderedDual`):

1. **Normed-lattice convergence and Archimedean bridges**:
   - `Papers.arxiv_2408_03686.isArchimedeanLatticeGroup_of_hasSolidNorm`,
     `Papers.arxiv_2408_03686.instIsArchimedeanLatticeGroupOfHasSolidNorm`,
     `Papers.arxiv_2408_03686.tendstoDown_of_antitone_tendsto_zero`,
     `Papers.arxiv_2408_03686.tendsto_of_monotone_subseq`,
     `Papers.arxiv_2408_03686.seqOrderConverges_of_monotone_tendsto`, and
     `Papers.arxiv_2408_03686.seqOrderConverges_smul_of_tendsto`.
2. **Definition 1 (`\label{order-to-topology}`, lines 86–106) and inclusions (lines 110–111)**:
   - Both algebraic linear-map predicates (`IsSigmaLeviLM`, `IsQuasiCSigmaLeviLM`,
     `IsQuasiSigmaLeviLM` on `E →ₗ[ℝ] F`) and continuous-linear-map predicates (`IsSigmaLevi`,
     `IsQuasiCSigmaLevi`, `IsQuasiSigmaLevi` on `E →L[ℝ] F`), formulated both on `posUnitBall E`
     and equivalently on arbitrary norm-bounded increasing sequences in `E_+`.
   - Inclusions `IsSigmaLeviLM.isQuasiCSigmaLeviLM`, `IsQuasiCSigmaLeviLM.isQuasiSigmaLeviLM`,
     `IsSigmaLevi.isQuasiCSigmaLevi`, and `IsQuasiCSigmaLevi.isQuasiSigmaLevi`.
3. **Lemma 1 (`\label{prop2}`, lines 145–198)**:
   - `i)` Vector-space structure: `quasiCSigmaLeviLMSubmodule`, `quasiSigmaLeviLMSubmodule`,
     `quasiCSigmaLeviSubmodule`, and `quasiSigmaLeviSubmodule`.
   - `ii)` Sharp repaired finite-rank inclusion: `isSigmaLeviLM_of_fin_dual_sum` (for finite sums
     $\sum_{k=1}^n f_k \otimes y_k$ with $f_k \in E'$ into any Archimedean vector lattice $F$) and
     `isSigmaLevi_of_isFiniteRank` (for every continuous finite-rank operator `T : E →L[ℝ] F` into
     a normed lattice `F`). Discontinuous algebraic finite-rank counterexamples and
     non-Archimedean codomain counterexamples are proved in `Errata.lean`.
   - `iii)` Positive compact inclusion: `isQuasiCSigmaLevi_of_isCompactOperator_of_nonneg`
     ($\mathrm{K}_+(E, F) \subseteq \mathrm{L}^\sigma_{\mathrm{qcLevi}}(E, F)$ for any normed
     lattices $E, F$, requiring no completeness assumption on $E$ or $F$).

## Main declarations

- `Papers.arxiv_2408_03686.isArchimedeanLatticeGroup_of_hasSolidNorm`,
  `Papers.arxiv_2408_03686.instIsArchimedeanLatticeGroupOfHasSolidNorm`,
  `Papers.arxiv_2408_03686.tendstoDown_of_antitone_tendsto_zero`,
  `Papers.arxiv_2408_03686.tendsto_of_monotone_subseq`,
  `Papers.arxiv_2408_03686.seqOrderConverges_of_monotone_tendsto`,
  `Papers.arxiv_2408_03686.seqOrderConverges_smul_of_tendsto`
- `Papers.arxiv_2408_03686.IsSigmaLeviLM`, `Papers.arxiv_2408_03686.IsQuasiCSigmaLeviLM`,
  `Papers.arxiv_2408_03686.IsQuasiSigmaLeviLM`, `Papers.arxiv_2408_03686.IsSigmaLevi`,
  `Papers.arxiv_2408_03686.IsQuasiCSigmaLevi`, `Papers.arxiv_2408_03686.IsQuasiSigmaLevi`,
  `Papers.arxiv_2408_03686.isSigmaLeviLM_iff_norm_bdd`,
  `Papers.arxiv_2408_03686.isQuasiCSigmaLeviLM_iff_norm_bdd`,
  `Papers.arxiv_2408_03686.isQuasiSigmaLeviLM_iff_norm_bdd`
- `Papers.arxiv_2408_03686.IsSigmaLeviLM.isQuasiCSigmaLeviLM`,
  `Papers.arxiv_2408_03686.IsQuasiCSigmaLeviLM.isQuasiSigmaLeviLM`,
  `Papers.arxiv_2408_03686.IsSigmaLevi.isQuasiCSigmaLevi`,
  `Papers.arxiv_2408_03686.IsQuasiCSigmaLevi.isQuasiSigmaLevi`
- `Papers.arxiv_2408_03686.quasiCSigmaLeviLMSubmodule`,
  `Papers.arxiv_2408_03686.quasiSigmaLeviLMSubmodule`,
  `Papers.arxiv_2408_03686.quasiCSigmaLeviSubmodule`,
  `Papers.arxiv_2408_03686.quasiSigmaLeviSubmodule`
- `Papers.arxiv_2408_03686.isSigmaLeviLM_of_fin_dual_sum`,
  `Papers.arxiv_2408_03686.isSigmaLevi_of_isFiniteRank`,
  `Papers.arxiv_2408_03686.isQuasiCSigmaLevi_of_isCompactOperator_of_nonneg`,
  `Papers.arxiv_2408_03686.isSigmaLevi_id_real`,
  `Papers.arxiv_2408_03686.isSigmaLevi_evalCLM_c0`

## Source correspondence

- `main.tex`:
  - Section 1, Definition `\label{order-to-topology}` (`lines 86--106`):
    `Papers.arxiv_2408_03686.IsSigmaLeviLM`, `Papers.arxiv_2408_03686.IsQuasiCSigmaLeviLM`,
    `Papers.arxiv_2408_03686.IsQuasiSigmaLeviLM`, `Papers.arxiv_2408_03686.IsSigmaLevi`,
    `Papers.arxiv_2408_03686.IsQuasiCSigmaLevi`, `Papers.arxiv_2408_03686.IsQuasiSigmaLevi`,
    `Papers.arxiv_2408_03686.isSigmaLeviLM_iff_norm_bdd`,
    `Papers.arxiv_2408_03686.isQuasiCSigmaLeviLM_iff_norm_bdd`,
    `Papers.arxiv_2408_03686.isQuasiSigmaLeviLM_iff_norm_bdd`.
  - Section 1, inclusions (`lines 110--111`):
    `Papers.arxiv_2408_03686.IsSigmaLeviLM.isQuasiCSigmaLeviLM`,
    `Papers.arxiv_2408_03686.IsQuasiCSigmaLeviLM.isQuasiSigmaLeviLM`,
    `Papers.arxiv_2408_03686.IsSigmaLevi.isQuasiCSigmaLevi`,
    `Papers.arxiv_2408_03686.IsQuasiCSigmaLevi.isQuasiSigmaLevi`.
  - Section 1, Lemma `\label{prop2}` (`lines 145--198`):
    - `i)` `Papers.arxiv_2408_03686.quasiCSigmaLeviLMSubmodule`,
      `Papers.arxiv_2408_03686.quasiSigmaLeviLMSubmodule`,
      `Papers.arxiv_2408_03686.quasiCSigmaLeviSubmodule`,
      `Papers.arxiv_2408_03686.quasiSigmaLeviSubmodule`.
    - `ii)` `Papers.arxiv_2408_03686.isSigmaLeviLM_of_fin_dual_sum`,
      `Papers.arxiv_2408_03686.isSigmaLevi_of_isFiniteRank`.
    - `iii)` `Papers.arxiv_2408_03686.isQuasiCSigmaLevi_of_isCompactOperator_of_nonneg`.

## Formalization Notes

- **Section 1, Lemma 1 `ii)` (`\label{prop2}`, lines 146, 152, 164–188)**:
  Line 152 states $\mathrm{L}_{\mathrm{FR}}(E, F) \subseteq \mathrm{L}^\sigma_{\mathrm{Levi}}(E, F)$
  for an arbitrary normed lattice $E$ and vector lattice $F$, whereas the proof on line 166 writes
  $T = \sum_{k=1}^n f_k \otimes y_k$ with $f_k \in E'$ (continuous linear functionals) and uses
  order convergence of scalar multiples in $F$ (which requires $F$ to be Archimedean). Both
  discontinuous rank-one linear maps $c_0 \to \mathbb{R}$ and continuous rank-one linear maps
  $\mathbb{R} \to \mathbb{R} \times_{\mathrm{lex}} \mathbb{R}$ refute the unguarded statement
  (see `Errata.lean` and `README.md#formalization-notes`). Here we prove the sharp repaired forms
  `isSigmaLeviLM_of_fin_dual_sum` and `isSigmaLevi_of_isFiniteRank`.
-/

@[expose] public section

namespace Papers.arxiv_2408_03686

open Filter Topology VectorLattice
open scoped Papers.arxiv_2408_03686 ZeroAtInfty

/-! ### Normed-Lattice Order Bridges -/

section NormedLatticeBridges

/-- Every normed lattice with solid norm is an Archimedean lattice-ordered group. -/
theorem isArchimedeanLatticeGroup_of_hasSolidNorm (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F] :
    IsArchimedeanLatticeGroup F where
  eq_zero_of_forall_nsmul_le x y hx _ hbound := by
    by_contra hx0
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨n, hn⟩ := exists_nat_gt (‖y‖ / ‖x‖)
    have hnorm_le : (n : ℝ) * ‖x‖ ≤ ‖y‖ := by
      have h1 : ‖n • x‖ ≤ ‖y‖ :=
        norm_le_norm_of_nonneg_of_le (nsmul_nonneg hx n) (hbound n)
      rwa [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at h1
    have hgt : ‖y‖ < (n : ℝ) * ‖x‖ := (div_lt_iff₀ hpos).mp hn
    linarith

/-- Low-priority scoped instance equipping every real normed lattice with
`IsArchimedeanLatticeGroup`. -/
scoped instance (priority := 100) instIsArchimedeanLatticeGroupOfHasSolidNorm (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F] :
    IsArchimedeanLatticeGroup F :=
  isArchimedeanLatticeGroup_of_hasSolidNorm F

/-- In a normed lattice, an antitone sequence of nonnegative elements converging in norm to `0`
decreases to `0` in order (`p ↓ 0`). -/
theorem tendstoDown_of_antitone_tendsto_zero {F : Type*}
    [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {p : ℕ → F} (hanti : Antitone p) (hnonneg : ∀ n, 0 ≤ p n) (htend : Tendsto p atTop (𝓝 0)) :
    TendstoDown p 0 := by
  refine ⟨hanti, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hnonneg n
  · intro w hw
    have hwnorm : ∀ n : ℕ, ‖w⁺‖ ≤ ‖p n‖ := fun n ↦
      norm_le_norm_of_nonneg_of_le (posPart_nonneg w) (sup_le (hw ⟨n, rfl⟩) (hnonneg n))
    have htend_norm : Tendsto (fun n ↦ ‖p n‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using htend.norm
    have hle0 : ‖w⁺‖ ≤ 0 := ge_of_tendsto' htend_norm hwnorm
    exact posPart_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- In a normed lattice, if a monotone sequence `x : ℕ → F` has a subsequence converging in norm to
`y`, then the entire sequence `x` converges in norm to `y`. -/
theorem tendsto_of_monotone_subseq {F : Type*}
    [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {x : ℕ → F} {y : F} {ψ : ℕ → ℕ} (hx : Monotone x) (hψ : StrictMono ψ)
    (hsub : Tendsto (fun k ↦ x (ψ k)) atTop (𝓝 y)) :
    Tendsto x atTop (𝓝 y) := by
  have hle_y : ∀ m : ℕ, x m ≤ y := fun m ↦ by
    have hclosed : IsClosed {z : F | x m ≤ z} := by
      have hset : {z : F | x m ≤ z} = (fun z : F ↦ (x m - z)⁺) ⁻¹' {0} := by
        ext z
        simp [posPart_eq_zero]
      rw [hset]
      have hcont : Continuous (fun z : F ↦ (x m - z)⁺) :=
        (continuous_const.sub continuous_id).sup continuous_const
      exact isClosed_singleton.preimage hcont
    refine hclosed.mem_of_tendsto hsub ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    exact hx (hk.trans (hψ.id_le k))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsub ε hε
  refine ⟨ψ K, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have h1 : 0 ≤ y - x n := sub_nonneg.mpr (hle_y n)
  have h2 : y - x n ≤ y - x (ψ K) := sub_le_sub_left (hx hn) y
  have hnorm : ‖y - x n‖ ≤ ‖y - x (ψ K)‖ := norm_le_norm_of_nonneg_of_le h1 h2
  have hdist : ‖y - x (ψ K)‖ < ε := by
    simpa only [dist_eq_norm, norm_sub_rev] using hK K le_rfl
  exact hnorm.trans_lt hdist

/-- In a normed lattice, every monotone sequence converging in norm to `y` sequentially
order-converges to `y`. -/
theorem seqOrderConverges_of_monotone_tendsto {F : Type*}
    [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {x : ℕ → F} {y : F} (hx : Monotone x) (htend : Tendsto x atTop (𝓝 y)) :
    SeqOrderConverges x y := by
  have hle_y : ∀ n : ℕ, x n ≤ y := fun n ↦ by
    have hclosed : IsClosed {z : F | x n ≤ z} := by
      have hset : {z : F | x n ≤ z} = (fun z : F ↦ (x n - z)⁺) ⁻¹' {0} := by
        ext z
        simp [posPart_eq_zero]
      rw [hset]
      exact isClosed_singleton.preimage
        ((continuous_const.sub continuous_id).sup continuous_const)
    refine hclosed.mem_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hx hm
  let p : ℕ → F := fun n ↦ y - x n
  have hp_anti : Antitone p := fun m n hmn ↦ sub_le_sub_left (hx hmn) y
  have hp_nonneg : ∀ n, 0 ≤ p n := fun n ↦ sub_nonneg.mpr (hle_y n)
  have hp_tend : Tendsto p atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := y)).sub htend
  refine ⟨p, tendstoDown_of_antitone_tendsto_zero hp_anti hp_nonneg hp_tend, fun n ↦ ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (hp_nonneg n)]

/-- In an Archimedean real vector lattice `F`, if `r : ℕ → ℝ` converges to `a : ℝ`, then
`n ↦ r n • v` sequentially order-converges to `a • v` for any `v : F`. -/
theorem seqOrderConverges_smul_of_tendsto {F : Type*}
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    [IsArchimedeanLatticeGroup F] {r : ℕ → ℝ} {a : ℝ} (hr : Tendsto r atTop (𝓝 a)) (v : F) :
    SeqOrderConverges (fun m ↦ r m • v) (a • v) := by
  classical
  have hcauchy := Metric.tendsto_atTop.mp hr
  have hex_ub : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, |r m - a| ≤ B := by
    obtain ⟨N, hN⟩ := hcauchy 1 zero_lt_one
    let s : Finset ℝ := (Finset.range N).image fun m : ℕ ↦ |r m - a|
    let B : ℝ := insert (1 : ℝ) s |>.max' (Finset.insert_nonempty 1 s)
    have h1B : 1 ≤ B := Finset.le_max' _ 1 (Finset.mem_insert_self 1 s)
    refine ⟨B, zero_le_one.trans h1B, fun m ↦ ?_⟩
    by_cases hm : m < N
    · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun k : ℕ ↦ |r k - a|) (Finset.mem_range.mpr hm)))
    · have hlt : |r m - a| < 1 := by
        simpa only [Real.dist_eq] using hN m (Nat.not_lt.mp hm)
      exact hlt.le.trans h1B
  obtain ⟨B, _, hB⟩ := hex_ub
  let c : ℕ → ℝ := fun m ↦ sSup ((fun j : ℕ ↦ |r j - a|) '' Set.Ici m)
  have hc_bdd : ∀ m : ℕ, BddAbove ((fun j : ℕ ↦ |r j - a|) '' Set.Ici m) := fun m ↦
    ⟨B, by rintro _ ⟨j, _, rfl⟩; exact hB j⟩
  have hc_ne : ∀ m : ℕ, ((fun j : ℕ ↦ |r j - a|) '' Set.Ici m).Nonempty := fun m ↦
    ⟨|r m - a|, m, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hc_nonneg : ∀ m : ℕ, 0 ≤ c m := fun m ↦
    (abs_nonneg _).trans (le_csSup (hc_bdd m) ⟨m, Set.mem_Ici.mpr le_rfl, rfl⟩)
  have hc_anti : Antitone c := fun m₁ m₂ hm ↦
    csSup_le_csSup (hc_bdd m₁) (hc_ne m₂) (Set.image_mono (Set.Ici_subset_Ici.mpr hm))
  have hc_glb : IsGLB (Set.range c) 0 := by
    refine ⟨by rintro _ ⟨m, rfl⟩; exact hc_nonneg m, fun w hw ↦ ?_⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨M, hM⟩ := hcauchy (ε / 2) (half_pos hε)
    have hcM : c M ≤ ε / 2 := by
      refine csSup_le (hc_ne M) ?_
      rintro _ ⟨j, hj, rfl⟩
      have hlt : |r j - a| < ε / 2 := by simpa only [Real.dist_eq] using hM j hj
      exact hlt.le
    exact (hw ⟨M, rfl⟩).trans (hcM.trans (half_lt_self hε).le)
  let p : ℕ → F := fun m ↦ c m • |v|
  have hp_down : TendstoDown p 0 := by
    refine ⟨fun m₁ m₂ hm ↦ smul_le_smul_of_nonneg_right (hc_anti hm) (abs_nonneg v), ?_, ?_⟩
    · rintro _ ⟨m, rfl⟩
      exact smul_nonneg (hc_nonneg m) (abs_nonneg v)
    · intro w hw
      refine IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul (abs_nonneg v) fun ε hε ↦ ?_
      have hnot : ¬ ∀ m : ℕ, ε ≤ c m := fun hall ↦
        (not_le.mpr hε) (hc_glb.2 fun _ ⟨m, hm⟩ ↦ hm ▸ hall m)
      push Not at hnot
      obtain ⟨m, hm⟩ := hnot
      exact (hw ⟨m, rfl⟩).trans (smul_le_smul_of_nonneg_right hm.le (abs_nonneg v))
  refine ⟨p, hp_down, fun m ↦ ?_⟩
  rw [← sub_smul, VectorLattice.abs_smul]
  exact smul_le_smul_of_nonneg_right
    (le_csSup (hc_bdd m) ⟨m, Set.mem_Ici.mpr le_rfl, rfl⟩) (abs_nonneg v)

end NormedLatticeBridges

/-! ### Definition 1 and Inclusions (`lines 86--111`) -/

section DefsAndInclusions

/-- A linear operator `T : E →ₗ[ℝ] F` from a seminormed ordered space `E` to a vector lattice `F`
is *$\sigma$-Levi* ($T \in \mathrm{L}^\sigma_{\mathrm{Levi}}(E, F)$) if for every increasing
sequence `(x_n)` in `(B_E)_+` there exists `a : E` such that `T (x_n)` sequentially order-converges
to `T a`. -/
def IsSigmaLeviLM {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →ₗ[ℝ] F) : Prop :=
  ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
    ∃ a : E, SeqOrderConverges (fun n ↦ T (x n)) (T a)

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsSigmaLeviLM`. -/
theorem isSigmaLeviLM_def {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →ₗ[ℝ] F) :
    IsSigmaLeviLM T =
      (∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ a : E, SeqOrderConverges (fun n ↦ T (x n)) (T a)) :=
  rfl

@[simp, grind =]
theorem isSigmaLeviLM_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] {T : E →ₗ[ℝ] F} :
    IsSigmaLeviLM T ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ a : E, SeqOrderConverges (fun n ↦ T (x n)) (T a) :=
  Iff.rfl

/-- A linear operator `T : E →ₗ[ℝ] F` is *quasi-$\mathrm{c}$-$\sigma$-Levi*
($T \in \mathrm{L}^\sigma_{\mathrm{qcLevi}}(E, F)$) if for every increasing sequence `(x_n)` in
`(B_E)_+` the image sequence `(T (x_n))` sequentially order-converges in `F`. -/
def IsQuasiCSigmaLeviLM {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →ₗ[ℝ] F) : Prop :=
  ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
    ∃ y : F, SeqOrderConverges (fun n ↦ T (x n)) y

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsQuasiCSigmaLeviLM`. -/
theorem isQuasiCSigmaLeviLM_def {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →ₗ[ℝ] F) :
    IsQuasiCSigmaLeviLM T =
      (∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ y : F, SeqOrderConverges (fun n ↦ T (x n)) y) :=
  rfl

@[simp, grind =]
theorem isQuasiCSigmaLeviLM_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F] {T : E →ₗ[ℝ] F} :
    IsQuasiCSigmaLeviLM T ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ y : F, SeqOrderConverges (fun n ↦ T (x n)) y :=
  Iff.rfl

/-- A linear operator `T : E →ₗ[ℝ] F` is *quasi-$\sigma$-Levi*
($T \in \mathrm{L}^\sigma_{\mathrm{qLevi}}(E, F)$) if for every increasing sequence `(x_n)` in
`(B_E)_+` the image sequence `(T (x_n))` is sequentially order-Cauchy in `F`. -/
def IsQuasiSigmaLeviLM {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →ₗ[ℝ] F) : Prop :=
  ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
    IsSeqOrderCauchy (fun n ↦ T (x n))

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsQuasiSigmaLeviLM`. -/
theorem isQuasiSigmaLeviLM_def {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →ₗ[ℝ] F) :
    IsQuasiSigmaLeviLM T =
      (∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        IsSeqOrderCauchy (fun n ↦ T (x n))) :=
  rfl

@[simp, grind =]
theorem isQuasiSigmaLeviLM_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F] {T : E →ₗ[ℝ] F} :
    IsQuasiSigmaLeviLM T ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        IsSeqOrderCauchy (fun n ↦ T (x n)) :=
  Iff.rfl

/-- A continuous linear operator `T : E →L[ℝ] F` is *$\sigma$-Levi* if its underlying linear map is
`IsSigmaLeviLM`. -/
def IsSigmaLevi {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →L[ℝ] F) : Prop :=
  IsSigmaLeviLM (T : E →ₗ[ℝ] F)

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsSigmaLevi`. -/
theorem isSigmaLevi_def {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →L[ℝ] F) :
    IsSigmaLevi T = IsSigmaLeviLM (T : E →ₗ[ℝ] F) :=
  rfl

@[simp, grind =]
theorem isSigmaLevi_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] {T : E →L[ℝ] F} :
    IsSigmaLevi T ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ a : E, SeqOrderConverges (fun n ↦ T (x n)) (T a) :=
  Iff.rfl

/-- A continuous linear operator `T : E →L[ℝ] F` is *quasi-$\mathrm{c}$-$\sigma$-Levi* if its
underlying linear map is `IsQuasiCSigmaLeviLM`. -/
def IsQuasiCSigmaLevi {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →L[ℝ] F) : Prop :=
  IsQuasiCSigmaLeviLM (T : E →ₗ[ℝ] F)

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsQuasiCSigmaLevi`. -/
theorem isQuasiCSigmaLevi_def {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →L[ℝ] F) :
    IsQuasiCSigmaLevi T = IsQuasiCSigmaLeviLM (T : E →ₗ[ℝ] F) :=
  rfl

@[simp, grind =]
theorem isQuasiCSigmaLevi_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] {T : E →L[ℝ] F} :
    IsQuasiCSigmaLevi T ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ y : F, SeqOrderConverges (fun n ↦ T (x n)) y :=
  Iff.rfl

/-- A continuous linear operator `T : E →L[ℝ] F` is *quasi-$\sigma$-Levi* if its underlying linear
map is `IsQuasiSigmaLeviLM`. -/
def IsQuasiSigmaLevi {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →L[ℝ] F) : Prop :=
  IsQuasiSigmaLeviLM (T : E →ₗ[ℝ] F)

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsQuasiSigmaLevi`. -/
theorem isQuasiSigmaLevi_def {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →L[ℝ] F) :
    IsQuasiSigmaLevi T = IsQuasiSigmaLeviLM (T : E →ₗ[ℝ] F) :=
  rfl

@[simp, grind =]
theorem isQuasiSigmaLevi_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] {T : E →L[ℝ] F} :
    IsQuasiSigmaLevi T ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        IsSeqOrderCauchy (fun n ↦ T (x n)) :=
  Iff.rfl

/-- Equivalence between the positive unit-ball formulation `(B_E)_+` and the arbitrary norm-bounded
`E_+` formulation of `IsSigmaLeviLM`. -/
theorem isSigmaLeviLM_iff_norm_bdd {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E] [PosSMulMono ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] [PosSMulMono ℝ F] {T : E →ₗ[ℝ] F} :
    IsSigmaLeviLM T ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, 0 ≤ x n) → Bornology.IsBounded (Set.range x) →
        ∃ a : E, SeqOrderConverges (fun n ↦ T (x n)) (T a) := by
  constructor
  · intro hT x hx_mono hx0 hbdd
    obtain ⟨M, hM_pos, hy_mono, hy_ball⟩ := exists_posUnitBall_rescale hx_mono hx0 hbdd
    obtain ⟨b, hb⟩ := hT _ hy_mono hy_ball
    exact ⟨M • b, by simpa [smul_smul, mul_inv_cancel₀ hM_pos.ne'] using hb.smul M⟩
  · intro h x hx_mono hx_ball
    exact h x hx_mono (fun n ↦ nonneg_of_mem_posUnitBall (hx_ball n))
      (isBounded_range_of_mem_posUnitBall hx_ball)

/-- Equivalence between the positive unit-ball formulation and the norm-bounded `E_+` formulation of
`IsQuasiCSigmaLeviLM`. -/
theorem isQuasiCSigmaLeviLM_iff_norm_bdd {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E] [PosSMulMono ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] [PosSMulMono ℝ F] {T : E →ₗ[ℝ] F} :
    IsQuasiCSigmaLeviLM T ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, 0 ≤ x n) → Bornology.IsBounded (Set.range x) →
        ∃ y : F, SeqOrderConverges (fun n ↦ T (x n)) y := by
  constructor
  · intro hT x hx_mono hx0 hbdd
    obtain ⟨M, hM_pos, hz_mono, hz_ball⟩ := exists_posUnitBall_rescale hx_mono hx0 hbdd
    obtain ⟨y, hy⟩ := hT _ hz_mono hz_ball
    exact ⟨M • y, by simpa [smul_smul, mul_inv_cancel₀ hM_pos.ne'] using hy.smul M⟩
  · intro h x hx_mono hx_ball
    exact h x hx_mono (fun n ↦ nonneg_of_mem_posUnitBall (hx_ball n))
      (isBounded_range_of_mem_posUnitBall hx_ball)

/-- Equivalence between the positive unit-ball formulation and the norm-bounded `E_+` formulation of
`IsQuasiSigmaLeviLM`. -/
theorem isQuasiSigmaLeviLM_iff_norm_bdd {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E] [PosSMulMono ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] [PosSMulMono ℝ F] {T : E →ₗ[ℝ] F} :
    IsQuasiSigmaLeviLM T ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, 0 ≤ x n) → Bornology.IsBounded (Set.range x) →
        IsSeqOrderCauchy (fun n ↦ T (x n)) := by
  constructor
  · intro hT x hx_mono hx0 hbdd
    obtain ⟨M, hM_pos, hz_mono, hz_ball⟩ := exists_posUnitBall_rescale hx_mono hx0 hbdd
    simpa [smul_smul, mul_inv_cancel₀ hM_pos.ne'] using (hT _ hz_mono hz_ball).smul M
  · intro h x hx_mono hx_ball
    exact h x hx_mono (fun n ↦ nonneg_of_mem_posUnitBall (hx_ball n))
      (isBounded_range_of_mem_posUnitBall hx_ball)

/-- The zero linear map is $\sigma$-Levi. -/
theorem isSigmaLeviLM_zero {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] :
    IsSigmaLeviLM (0 : E →ₗ[ℝ] F) :=
  fun _ _ _ ↦ ⟨0, by simpa using seqOrderConverges_const (0 : F)⟩

/-- The zero continuous linear map is $\sigma$-Levi. -/
theorem isSigmaLevi_zero {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] :
    IsSigmaLevi (0 : E →L[ℝ] F) :=
  isSigmaLeviLM_zero

/-- Every $\sigma$-Levi linear operator is quasi-$\mathrm{c}$-$\sigma$-Levi
($\mathrm{L}^\sigma_{\mathrm{Levi}}(E, F) \subseteq \mathrm{L}^\sigma_{\mathrm{qcLevi}}(E, F)$). -/
theorem IsSigmaLeviLM.isQuasiCSigmaLeviLM {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F]
    {T : E →ₗ[ℝ] F} (hT : IsSigmaLeviLM T) :
    IsQuasiCSigmaLeviLM T :=
  fun x hx hx_ball ↦ let ⟨a, ha⟩ := hT x hx hx_ball; ⟨T a, ha⟩

/-- Every quasi-$\mathrm{c}$-$\sigma$-Levi linear operator into an ordered vector lattice is
quasi-$\sigma$-Levi
($\mathrm{L}^\sigma_{\mathrm{qcLevi}}(E, F) \subseteq \mathrm{L}^\sigma_{\mathrm{qLevi}}(E, F)$). -/
theorem IsQuasiCSigmaLeviLM.isQuasiSigmaLeviLM {E F : Type*} [SeminormedAddCommGroup E]
    [PartialOrder E] [Module ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {T : E →ₗ[ℝ] F} (hT : IsQuasiCSigmaLeviLM T) :
    IsQuasiSigmaLeviLM T :=
  fun x hx hx_ball ↦ let ⟨_, hy⟩ := hT x hx hx_ball; hy.isSeqOrderCauchy

/-- Every $\sigma$-Levi continuous linear operator is quasi-$\mathrm{c}$-$\sigma$-Levi. -/
theorem IsSigmaLevi.isQuasiCSigmaLevi {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F]
    {T : E →L[ℝ] F} (hT : IsSigmaLevi T) :
    IsQuasiCSigmaLevi T :=
  IsSigmaLeviLM.isQuasiCSigmaLeviLM hT

/-- Every quasi-$\mathrm{c}$-$\sigma$-Levi continuous linear operator into an ordered vector lattice
is quasi-$\sigma$-Levi. -/
theorem IsQuasiCSigmaLevi.isQuasiSigmaLevi {E F : Type*} [SeminormedAddCommGroup E]
    [PartialOrder E] [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] [Module ℝ F] {T : E →L[ℝ] F} (hT : IsQuasiCSigmaLevi T) :
    IsQuasiSigmaLevi T :=
  IsQuasiCSigmaLeviLM.isQuasiSigmaLeviLM hT

end DefsAndInclusions

/-! ### Vector Subspaces, Finite-Rank Operators, and Positive Compact Operators -/

section SubspacesAndOperators

/-- Scalar closure of `IsSigmaLeviLM`. -/
theorem IsSigmaLeviLM.smul {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] [PosSMulMono ℝ F]
    {T : E →ₗ[ℝ] F} (hT : IsSigmaLeviLM T) (c : ℝ) :
    IsSigmaLeviLM (c • T) :=
  fun x hx hx_ball ↦ let ⟨a, ha⟩ := hT x hx hx_ball; ⟨a, ha.smul c⟩

/-- Scalar closure of `IsSigmaLevi`. -/
theorem IsSigmaLevi.smul {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] [ContinuousConstSMul ℝ F]
    [PosSMulMono ℝ F] {T : E →L[ℝ] F} (hT : IsSigmaLevi T) (c : ℝ) :
    IsSigmaLevi (c • T) :=
  IsSigmaLeviLM.smul hT c

/-- Additive closure of `IsQuasiCSigmaLeviLM`. -/
theorem IsQuasiCSigmaLeviLM.add {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {S T : E →ₗ[ℝ] F} (hS : IsQuasiCSigmaLeviLM S) (hT : IsQuasiCSigmaLeviLM T) :
    IsQuasiCSigmaLeviLM (S + T) :=
  fun x hx hx_ball ↦
    let ⟨y₁, hy₁⟩ := hS x hx hx_ball
    let ⟨y₂, hy₂⟩ := hT x hx hx_ball
    ⟨y₁ + y₂, hy₁.add hy₂⟩

/-- Scalar closure of `IsQuasiCSigmaLeviLM`. -/
theorem IsQuasiCSigmaLeviLM.smul {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F] [PosSMulMono ℝ F]
    {T : E →ₗ[ℝ] F} (hT : IsQuasiCSigmaLeviLM T) (c : ℝ) :
    IsQuasiCSigmaLeviLM (c • T) :=
  fun x hx hx_ball ↦ let ⟨y, hy⟩ := hT x hx hx_ball; ⟨c • y, hy.smul c⟩

/-- Negation closure of `IsQuasiCSigmaLeviLM`. -/
theorem IsQuasiCSigmaLeviLM.neg {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F]
    {T : E →ₗ[ℝ] F} (hT : IsQuasiCSigmaLeviLM T) :
    IsQuasiCSigmaLeviLM (-T) :=
  fun x hx hx_ball ↦ let ⟨y, hy⟩ := hT x hx hx_ball; ⟨-y, hy.neg⟩

/-- Subtractive closure of `IsQuasiCSigmaLeviLM`. -/
theorem IsQuasiCSigmaLeviLM.sub {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {S T : E →ₗ[ℝ] F} (hS : IsQuasiCSigmaLeviLM S) (hT : IsQuasiCSigmaLeviLM T) :
    IsQuasiCSigmaLeviLM (S - T) := by
  simpa only [sub_eq_add_neg] using hS.add hT.neg

/-- Additive closure of `IsQuasiSigmaLeviLM`. -/
theorem IsQuasiSigmaLeviLM.add {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {S T : E →ₗ[ℝ] F} (hS : IsQuasiSigmaLeviLM S) (hT : IsQuasiSigmaLeviLM T) :
    IsQuasiSigmaLeviLM (S + T) :=
  fun x hx hx_ball ↦ (hS x hx hx_ball).add (hT x hx hx_ball)

/-- Scalar closure of `IsQuasiSigmaLeviLM`. -/
theorem IsQuasiSigmaLeviLM.smul {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F] [PosSMulMono ℝ F]
    {T : E →ₗ[ℝ] F} (hT : IsQuasiSigmaLeviLM T) (c : ℝ) :
    IsQuasiSigmaLeviLM (c • T) :=
  fun x hx hx_ball ↦ (hT x hx hx_ball).smul c

/-- Negation closure of `IsQuasiSigmaLeviLM`. -/
theorem IsQuasiSigmaLeviLM.neg {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F]
    {T : E →ₗ[ℝ] F} (hT : IsQuasiSigmaLeviLM T) :
    IsQuasiSigmaLeviLM (-T) :=
  fun x hx hx_ball ↦ (hT x hx hx_ball).neg

/-- Subtractive closure of `IsQuasiSigmaLeviLM`. -/
theorem IsQuasiSigmaLeviLM.sub {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {S T : E →ₗ[ℝ] F} (hS : IsQuasiSigmaLeviLM S) (hT : IsQuasiSigmaLeviLM T) :
    IsQuasiSigmaLeviLM (S - T) := by
  simpa only [sub_eq_add_neg] using hS.add hT.neg

/-- The real vector subspace $\mathrm{L}^\sigma_{\mathrm{qcLevi}}(E, F)$ of `E →ₗ[ℝ] F` consisting
of all quasi-$\mathrm{c}$-$\sigma$-Levi linear operators. -/
def quasiCSigmaLeviLMSubmodule (E F : Type*) [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    [PosSMulMono ℝ F] : Submodule ℝ (E →ₗ[ℝ] F) where
  carrier := {T | IsQuasiCSigmaLeviLM T}
  zero_mem' := isSigmaLeviLM_zero.isQuasiCSigmaLeviLM
  add_mem' hS hT := hS.add hT
  smul_mem' c _ hT := hT.smul c

@[simp, grind =]
theorem mem_quasiCSigmaLeviLMSubmodule_iff {E F : Type*} [SeminormedAddCommGroup E]
    [PartialOrder E] [Module ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    [PosSMulMono ℝ F] {T : E →ₗ[ℝ] F} :
    T ∈ quasiCSigmaLeviLMSubmodule E F ↔ IsQuasiCSigmaLeviLM T :=
  Iff.rfl

/-- The real vector subspace $\mathrm{L}^\sigma_{\mathrm{qLevi}}(E, F)$ of `E →ₗ[ℝ] F` consisting
of all quasi-$\sigma$-Levi linear operators. -/
def quasiSigmaLeviLMSubmodule (E F : Type*) [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    [PosSMulMono ℝ F] : Submodule ℝ (E →ₗ[ℝ] F) where
  carrier := {T | IsQuasiSigmaLeviLM T}
  zero_mem' := isSigmaLeviLM_zero.isQuasiCSigmaLeviLM.isQuasiSigmaLeviLM
  add_mem' hS hT := hS.add hT
  smul_mem' c _ hT := hT.smul c

@[simp, grind =]
theorem mem_quasiSigmaLeviLMSubmodule_iff {E F : Type*} [SeminormedAddCommGroup E]
    [PartialOrder E] [Module ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    [PosSMulMono ℝ F] {T : E →ₗ[ℝ] F} :
    T ∈ quasiSigmaLeviLMSubmodule E F ↔ IsQuasiSigmaLeviLM T :=
  Iff.rfl

/-- The real vector subspace of `E →L[ℝ] F` consisting of all quasi-$\mathrm{c}$-$\sigma$-Levi
continuous linear operators. -/
def quasiCSigmaLeviSubmodule (E F : Type*) [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F] [IsTopologicalAddGroup F]
    [IsOrderedAddMonoid F] [Module ℝ F] [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F] :
    Submodule ℝ (E →L[ℝ] F) where
  carrier := {T | IsQuasiCSigmaLevi T}
  zero_mem' := isSigmaLevi_zero.isQuasiCSigmaLevi
  add_mem' hS hT := IsQuasiCSigmaLeviLM.add hS hT
  smul_mem' c _ hT := IsQuasiCSigmaLeviLM.smul hT c

@[simp, grind =]
theorem mem_quasiCSigmaLeviSubmodule_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F] [IsTopologicalAddGroup F]
    [IsOrderedAddMonoid F] [Module ℝ F] [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F]
    {T : E →L[ℝ] F} :
    T ∈ quasiCSigmaLeviSubmodule E F ↔ IsQuasiCSigmaLevi T :=
  Iff.rfl

/-- The real vector subspace of `E →L[ℝ] F` consisting of all quasi-$\sigma$-Levi continuous linear
operators. -/
def quasiSigmaLeviSubmodule (E F : Type*) [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F] [IsTopologicalAddGroup F]
    [IsOrderedAddMonoid F] [Module ℝ F] [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F] :
    Submodule ℝ (E →L[ℝ] F) where
  carrier := {T | IsQuasiSigmaLevi T}
  zero_mem' := isSigmaLevi_zero.isQuasiCSigmaLevi.isQuasiSigmaLevi
  add_mem' hS hT := IsQuasiSigmaLeviLM.add hS hT
  smul_mem' c _ hT := IsQuasiSigmaLeviLM.smul hT c

@[simp, grind =]
theorem mem_quasiSigmaLeviSubmodule_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F] [IsTopologicalAddGroup F]
    [IsOrderedAddMonoid F] [Module ℝ F] [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F]
    {T : E →L[ℝ] F} :
    T ∈ quasiSigmaLeviSubmodule E F ↔ IsQuasiSigmaLevi T :=
  Iff.rfl

private lemma exists_tendsto_apply_of_monotone_posUnitBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    (f : E →L[ℝ] ℝ) {x : ℕ → E} (hx : Monotone x) (hx_ball : ∀ m, x m ∈ posUnitBall E) :
    ∃ c : ℝ, Tendsto (fun m ↦ f (x m)) atTop (𝓝 c) := by
  let φ : OrderedDual E := OrderedDual.toOrderedDual f
  let f₁ : E →L[ℝ] ℝ := OrderedDual.ofOrderedDual φ⁺
  let f₂ : E →L[ℝ] ℝ := OrderedDual.ofOrderedDual φ⁻
  have hf_mono : ∀ {ψ : OrderedDual E}, 0 ≤ ψ → Monotone (OrderedDual.ofOrderedDual ψ) :=
    fun hψ _ _ hmn ↦ sub_nonneg.mp <| by
      rw [← map_sub]
      exact OrderedDual.nonneg_iff.mp hψ _ (sub_nonneg.mpr hmn)
  have hbdd : ∀ g : E →L[ℝ] ℝ, BddAbove (Set.range fun m ↦ g (x m)) := fun g ↦
    ⟨‖g‖, by
      rintro _ ⟨m, rfl⟩
      exact (le_abs_self _).trans ((g.le_opNorm (x m)).trans
        (mul_le_of_le_one_right (norm_nonneg g) (norm_le_one_of_mem_posUnitBall (hx_ball m))))⟩
  have h₁ : Tendsto (fun m ↦ f₁ (x m)) atTop (𝓝 (⨆ m, f₁ (x m))) :=
    tendsto_atTop_ciSup ((hf_mono (posPart_nonneg φ)).comp hx) (hbdd f₁)
  have h₂ : Tendsto (fun m ↦ f₂ (x m)) atTop (𝓝 (⨆ m, f₂ (x m))) :=
    tendsto_atTop_ciSup ((hf_mono (negPart_nonneg φ)).comp hx) (hbdd f₂)
  refine ⟨(⨆ m, f₁ (x m)) - (⨆ m, f₂ (x m)), ?_⟩
  have hsub : (fun m ↦ f (x m)) = fun m ↦ f₁ (x m) - f₂ (x m) := by
    ext m
    have hdiff : f₁ - f₂ = f := by
      dsimp only [f₁, f₂]
      rw [← map_sub, posPart_sub_negPart]
      exact OrderedDual.ofOrderedDual_toOrderedDual f
    exact (DFunLike.congr_fun hdiff (x m)).symm
  rw [hsub]
  exact h₁.sub h₂

/-- If `E` is a normed lattice, `F` is an Archimedean real vector lattice, and `T : E →ₗ[ℝ] F`
admits a finite representation `T z = ∑ k, f_k(z) • y_k` with continuous linear functionals
`f_k ∈ E'` and vectors `y_k ∈ F`, then `T` is a $\sigma$-Levi operator (`IsSigmaLeviLM T`). -/
theorem isSigmaLeviLM_of_fin_dual_sum {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    [IsArchimedeanLatticeGroup F] {T : E →ₗ[ℝ] F}
    (hT : ∃ (n : ℕ) (f : Fin n → E →L[ℝ] ℝ) (y : Fin n → F),
      ∀ z : E, T z = ∑ k : Fin n, f k z • y k) :
    IsSigmaLeviLM T := by
  obtain ⟨n, f, y, hrepr⟩ := hT
  let R : Submodule ℝ F := LinearMap.range T
  classical
  have hle_span : R ≤ Submodule.span ℝ (Set.range y) := by
    rintro _ ⟨z, rfl⟩
    rw [hrepr z]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hfin_span : FiniteDimensional ℝ (Submodule.span ℝ (Set.range y)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
  have hfin_R : FiniteDimensional ℝ R := Submodule.finiteDimensional_of_le hle_span
  let bR := Module.finBasis ℝ R
  let d := Module.finrank ℝ R
  let TR : E →ₗ[ℝ] R := T.rangeRestrict
  have hcoord_cont : ∀ i : Fin d, ∃ g : E →L[ℝ] ℝ, ∀ z : E, g z = bR.coord i (TR z) := fun i ↦ by
    obtain ⟨ψ, hψ⟩ := (bR.coord i).exists_extend
    refine ⟨∑ k : Fin n, ψ (y k) • f k, fun z ↦ ?_⟩
    have happ := DFunLike.congr_fun hψ (TR z)
    change ψ (T z) = bR.coord i (TR z) at happ
    rw [← happ, hrepr z, map_sum]
    simp [smul_eq_mul, mul_comm]
  choose g hg using hcoord_cont
  let e : Fin d → E := fun i ↦ (bR i).2.choose
  have he : ∀ i : Fin d, T (e i) = (bR i : F) := fun i ↦ (bR i).2.choose_spec
  have hT_basis : ∀ z : E, T z = ∑ i : Fin d, g i z • T (e i) := fun z ↦ by
    calc T z = R.subtype (TR z) := rfl
      _ = R.subtype (∑ i : Fin d, bR.coord i (TR z) • bR i) :=
          congrArg R.subtype (bR.sum_repr (TR z)).symm
      _ = ∑ i : Fin d, g i z • T (e i) := by
          simp only [map_sum, map_smul, Submodule.coe_subtype, hg, he]
  intro x hx hx_ball
  choose c hc using fun i : Fin d ↦
    exists_tendsto_apply_of_monotone_posUnitBall (g i) hx hx_ball
  refine ⟨∑ i : Fin d, c i • e i, ?_⟩
  have hTa : T (∑ i : Fin d, c i • e i) = ∑ i : Fin d, c i • T (e i) := by
    simp [map_sum, map_smul]
  have hTx : (fun m ↦ T (x m)) = fun m ↦ ∑ i : Fin d, g i (x m) • T (e i) := by
    ext m
    exact hT_basis (x m)
  rw [hTa, hTx]
  exact SeqOrderConverges.finset_sum Finset.univ fun i _ ↦
    seqOrderConverges_smul_of_tendsto (hc i) (T (e i))

/-- Every continuous finite-rank operator `T : E →L[ℝ] F` between normed lattices is a
$\sigma$-Levi operator
($\mathrm{L}_{\mathrm{FR}}(E, F) \cap \mathcal{L}(E, F) \subseteq
\mathrm{L}^\sigma_{\mathrm{Levi}}(E, F)$). -/
theorem isSigmaLevi_of_isFiniteRank {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    {T : E →L[ℝ] F} (hT : (T : E →ₗ[ℝ] F).IsFiniteRank) :
    IsSigmaLevi T := by
  let R : Submodule ℝ F := LinearMap.range (T : E →ₗ[ℝ] F)
  have hfg : R.FG := hT.hasFiniteRange
  have : FiniteDimensional ℝ R := Module.Finite.iff_fg.mpr hfg
  let b := Module.finBasis ℝ R
  let n := Module.finrank ℝ R
  let tr : E →L[ℝ] R := T.codRestrict R fun z ↦ ⟨z, rfl⟩
  let f : Fin n → E →L[ℝ] ℝ := fun i ↦ (b.coord i).toContinuousLinearMap.comp tr
  let y : Fin n → F := fun i ↦ (b i : F)
  refine isSigmaLeviLM_of_fin_dual_sum ⟨n, f, y, fun z ↦ ?_⟩
  calc T z = R.subtype (tr z) := rfl
    _ = R.subtype (∑ i : Fin n, b.coord i (tr z) • b i) :=
        congrArg R.subtype (b.sum_repr (tr z)).symm
    _ = ∑ i : Fin n, f i z • y i := by
        simp only [map_sum, map_smul, Submodule.coe_subtype, f, y,
          ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']

/-- If `E` is a normed lattice-ordered real vector space and `F` is a normed lattice-ordered real
vector space with solid norm (`HasSolidNorm F`), then every positive compact operator
`T : E →L[ℝ] F` is quasi-$\mathrm{c}$-$\sigma$-Levi
($\mathrm{K}_+(E, F) \subseteq \mathrm{L}^\sigma_{\mathrm{qcLevi}}(E, F)$). -/
theorem isQuasiCSigmaLevi_of_isCompactOperator_of_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {T : E →L[ℝ] F} (hK : IsCompactOperator T) (hpos : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) :
    IsQuasiCSigmaLevi T := by
  intro x hx hx_ball
  have hnorm : ∀ m : ℕ, ‖x m‖ ≤ 1 := fun m ↦ norm_le_one_of_mem_posUnitBall (hx_ball m)
  obtain ⟨y, ψ, hψ, hsub⟩ :=
    IsCompactOperator.exists_subseq_tendsto (K := (T : E →ₗ[ℝ] F)) hK hnorm
  have hT_mono : Monotone (fun m ↦ T (x m)) := fun m n hmn ↦ by
    have hdiff : 0 ≤ x n - x m := sub_nonneg.mpr (hx hmn)
    simpa only [map_sub, sub_nonneg] using hpos hdiff
  have htend : Tendsto (fun m ↦ T (x m)) atTop (𝓝 y) :=
    tendsto_of_monotone_subseq hT_mono hψ hsub
  exact ⟨y, seqOrderConverges_of_monotone_tendsto hT_mono htend⟩

/-- Concrete non-vacuity witness: `id : ℝ →L[ℝ] ℝ` is a $\sigma$-Levi operator. -/
theorem isSigmaLevi_id_real : IsSigmaLevi (ContinuousLinearMap.id ℝ ℝ) :=
  isSigmaLevi_of_isFiniteRank LinearMap.IsFiniteRank.of_finite_rng

/-- Concrete infinite-dimensional non-vacuity witness: every coordinate functional
`ZeroAtInftyContinuousMap.evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ` is a $\sigma$-Levi operator. -/
theorem isSigmaLevi_evalCLM_c0 (k : ℕ) :
    IsSigmaLevi (ZeroAtInftyContinuousMap.evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ) :=
  isSigmaLevi_of_isFiniteRank LinearMap.IsFiniteRank.of_finite_rng

end SubspacesAndOperators

end Papers.arxiv_2408_03686
