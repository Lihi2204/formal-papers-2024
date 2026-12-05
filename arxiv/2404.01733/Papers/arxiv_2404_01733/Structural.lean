module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachProperties
public import PaperLib.Analysis.NormedSpace.SimonsMilman
public import PaperLib.Analysis.UnconditionalBasisRigidity.ReflexivityBasis
public import Papers.arxiv_2404_01733.NoEllOne
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.Bases.Reflexive
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Structural Characterizations: Schur Property, $\ell_1$-Saturation, and Lack of $c_0$

This module formalizes Sections 3.A and 3.B (`\section{Towards structural theorems}`,
`ZOO-fin.tex:317–395`) of *The zoo of combinatorial Banach spaces* (`arXiv:2404.01733`) under
standard Lean axioms:

1. **Section 3.A — Characterization of the Schur property (`ZOO-fin.tex:322–366`)**:
   - Normalized and $\mathcal{F}$-supported normalized block basic sequences (`IsNormBlockSeq`,
     `IsFSuppNormBlockSeq`);
   - Lemma 3.1: `hasSchurProperty_iff_no_weakly_null_fSuppNormBlockSeq`;
   - Theorem 3.2: `sSup_limsup_extremePoints_closedBall_eq`;
   - Property $(S)$ (`HasPropertyS`) and Theorem 3.3:
     `hasSchurProperty_iff_hasPropertyS`;
   - Combinatorial strengthenings and weakenings $(S^*)$ (`HasPropertySStar`) and $(U_S)$
     (`HasUniformSchur`), with `HasPropertySStar.hasPropertyS`, `HasPropertyS.hasUniformSchur`,
     and `HasPropertyS.isSaturatedBy_lp_one`.
2. **Section 3.B — Characterization of the lack of copies of $c_0$ (`ZOO-fin.tex:368–395`)**:
   - Equivalence of `¬ ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace ℱ)`, bounded completeness of $(e_n)$,
     and `EXH(ℱ) = FIN(ℱ)` (`tfae_no_zeroAtInfty_boundedlyComplete_exh_eq_fin`);
   - Formal block sums `formalBlockSum`, $(\text{nbb} \sim c_0)$ equivalence
     `bddAbove_norm_sum_iff_isFinMem_formalBlockSum`, and supremum-series norm identity
     `combENorm_formalBlockSum_eq_iSup_tsum`;
   - Property $(\neg c_0)$ (`HasNoC0Property`), `not_containsCopy_zeroAtInfty_iff_hasNoC0Property`,
     Property $(U_{\neg c_0})$ (`HasUniformNoC0`), and diagram implications
     `HasNoC0Property.of_isSaturatedBy_lp_one`, `HasNoC0Property.hasUniformNoC0`, and
     `HasUniformSchur.hasUniformNoC0`.

## Main declarations

- `Papers.arxiv_2404_01733.IsNormBlockSeq`, `Papers.arxiv_2404_01733.IsFSuppNormBlockSeq`
- `Papers.arxiv_2404_01733.hasSchurProperty_iff_no_weakly_null_fSuppNormBlockSeq`,
  `Papers.arxiv_2404_01733.HasPropertyS`,
  `Papers.arxiv_2404_01733.hasSchurProperty_iff_hasPropertyS`,
  `Papers.arxiv_2404_01733.HasPropertySStar`, `Papers.arxiv_2404_01733.HasUniformSchur`
- `Papers.arxiv_2404_01733.tfae_no_zeroAtInfty_boundedlyComplete_exh_eq_fin`,
  `Papers.arxiv_2404_01733.HasNoC0Property`,
  `Papers.arxiv_2404_01733.not_containsCopy_zeroAtInfty_iff_hasNoC0Property`,
  `Papers.arxiv_2404_01733.HasUniformNoC0`

## Source correspondence

- `ZOO-fin.tex`, lines 317–395 (`arXiv:2404.01733`).

## Source notes

None in Sections 3.A–3.B (see `AntiCompactness.lean` and `Papers/arxiv_2404_01733/README.md`
`## Formalization Notes` for Section 3.C).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

namespace NormedSpace
export PaperLib.NormedSpace.AsymptoticConvexity
  (HasSchurProperty hasSchurProperty_iff_tendsto_zero)
end NormedSpace

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### 1. Section 3.A: Block basic sequences and the Schur property (`ZOO-fin.tex:322–366`) -/

section SchurCharacterization

/-- A sequence `x : ℕ → CombSpace ℱ` is a **normalized block basic sequence** with respect to the
canonical basis $(e_n)_{n \in \mathbb{N}}$ and block endpoints `m : ℕ → ℕ` if `m k < m (k + 1)`,
`‖x k‖ = 1`, and `x k` is supported on `[m k, m (k + 1))`. -/
def IsNormBlockSeq (ℱ : Set (Set ℕ)) [IsCover ℱ] (x : ℕ → CombSpace ℱ) (m : ℕ → ℕ) : Prop :=
  (∀ k, m k < m (k + 1)) ∧ (∀ k, ‖x k‖ = 1) ∧
    (∀ k, CombSpace.projCLM ℱ (Finset.Ico (m k) (m (k + 1)) : Set ℕ) (x k) = x k)

theorem isNormBlockSeq_def (ℱ : Set (Set ℕ)) [IsCover ℱ] (x : ℕ → CombSpace ℱ) (m : ℕ → ℕ) :
    IsNormBlockSeq ℱ x m = ((∀ k, m k < m (k + 1)) ∧ (∀ k, ‖x k‖ = 1) ∧
      (∀ k, CombSpace.projCLM ℱ (Finset.Ico (m k) (m (k + 1)) : Set ℕ) (x k) = x k)) := by rfl

theorem IsNormBlockSeq.strictMono {ℱ : Set (Set ℕ)} [IsCover ℱ] {x : ℕ → CombSpace ℱ}
    {m : ℕ → ℕ} (hx : IsNormBlockSeq ℱ x m) : StrictMono m :=
  strictMono_nat_of_lt_succ hx.1

theorem IsNormBlockSeq.apply_eq_zero_of_notMem {ℱ : Set (Set ℕ)} [IsCover ℱ]
    {x : ℕ → CombSpace ℱ} {m : ℕ → ℕ} (hx : IsNormBlockSeq ℱ x m) {k j : ℕ}
    (hj : j ∉ Finset.Ico (m k) (m (k + 1))) : x k j = 0 := by
  have h := congrFun (congrArg (fun v : CombSpace ℱ ↦ (v : ℕ → ℝ)) (hx.2.2 k)) j
  rw [CombSpace.coe_projCLM, coordProj_apply_of_notMem (Finset.mem_coe.not.mpr hj)] at h
  exact h.symm

/-- An **$\mathcal{F}$-supported normalized block basic sequence** (`ZOO-fin.tex:329`): a
normalized block basic sequence `x` with `Function.support (x k) ∈ ℱ` for every `k`. -/
def IsFSuppNormBlockSeq (ℱ : Set (Set ℕ)) [IsCover ℱ] (x : ℕ → CombSpace ℱ) (m : ℕ → ℕ) : Prop :=
  IsNormBlockSeq ℱ x m ∧ ∀ k, Function.support (x k : ℕ → ℝ) ∈ ℱ

theorem isFSuppNormBlockSeq_def (ℱ : Set (Set ℕ)) [IsCover ℱ] (x : ℕ → CombSpace ℱ)
    (m : ℕ → ℕ) :
    IsFSuppNormBlockSeq ℱ x m =
      (IsNormBlockSeq ℱ x m ∧ ∀ k, Function.support (x k : ℕ → ℝ) ∈ ℱ) := by rfl

/-- For an $\mathcal{F}$-supported vector `v`, `‖P_A(v)‖_ℱ = ∑_{j ∈ supp(v) ∩ A} |v(j)|`
(`ZOO-fin.tex:386`). -/
theorem norm_projCLM_eq_sum_of_support_mem {Ω : Type*} {ℱ : Set (Set Ω)} [IsFHC ℱ]
    {v : CombSpace ℱ} (hsupp : Function.support (v : Ω → ℝ) ∈ ℱ) (A : Set Ω) :
    ‖CombSpace.projCLM ℱ A v‖ =
      ∑ j ∈ (IsFHC.finite hsupp).toFinset, A.indicator (fun i ↦ |v i|) j := by
  classical
  let S := (IsFHC.finite hsupp).toFinset
  let SA := S.filter (· ∈ A)
  have hSA_mem : (SA : Set Ω) ∈ ℱ := IsHereditary.subset_mem
    (fun j hj ↦ (Finite.mem_toFinset _).mp (Finset.mem_filter.mp hj).1) hsupp
  have hsum_eq : (∑ j ∈ S, A.indicator (fun i ↦ |v i|) j) = ∑ j ∈ SA, |v j| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjA : j ∈ A <;> simp [hjA]
  rw [hsum_eq]
  refine le_antisymm ?_ ?_
  · rw [CombSpace.norm_le_iff (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
    refine iSup₂_le fun F _ ↦ ENNReal.ofReal_le_ofReal ?_
    let FA := F.filter (fun j ↦ j ∈ SA)
    have hFA_sum : ∑ j ∈ F, |CombSpace.projCLM ℱ A v j| = ∑ j ∈ FA, |v j| := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [CombSpace.coe_projCLM]
      by_cases hjS : j ∈ SA
      · rcases Finset.mem_filter.mp hjS with ⟨_, hjA⟩
        simp [hjS, coordProj_apply_of_mem hjA]
      · simp only [hjS, ↓reduceIte]
        by_cases hjA : j ∈ A
        · have hv0 : v j = 0 := by
            by_contra hne
            exact hjS (Finset.mem_filter.mpr ⟨(Finite.mem_toFinset _).mpr hne, hjA⟩)
          rw [coordProj_apply_of_mem hjA, hv0, abs_zero]
        · rw [coordProj_apply_of_notMem hjA, abs_zero]
    rw [hFA_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
      (fun _ _ _ ↦ abs_nonneg _)
  · have hSA_eval : ∑ j ∈ SA, |v j| = ∑ j ∈ SA, |CombSpace.projCLM ℱ A v j| :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [CombSpace.coe_projCLM, coordProj_apply_of_mem (Finset.mem_filter.mp hj).2]
    rw [hSA_eval]
    exact CombSpace.sum_abs_le_norm ℱ (CombSpace.projCLM ℱ A v) hSA_mem

/-- Extracting an $\mathcal{F}$-supported projection of norm `1` from a normalized block vector. -/
private theorem exists_fSupp_proj_of_norm_block {ℱ : Set (Set ℕ)} [IsFHC ℱ]
    {y : CombSpace ℱ} {a b : ℕ} (hy_norm : ‖y‖ = 1)
    (hy_supp : CombSpace.projCLM ℱ (Finset.Ico a b : Set ℕ) y = y) :
    ∃ F : Finset ℕ, F ⊆ Finset.Ico a b ∧ (F : Set ℕ) ∈ ℱ ∧
      ‖CombSpace.projCLM ℱ (F : Set ℕ) y‖ = 1 ∧
      Function.support (CombSpace.projCLM ℱ (F : Set ℕ) y : ℕ → ℝ) ∈ ℱ := by
  classical
  let P := (Finset.Ico a b).powerset.filter (fun F : Finset ℕ ↦ (F : Set ℕ) ∈ ℱ)
  have hP_ne : P.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simpa using IsFHC.empty_mem⟩⟩
  obtain ⟨F, hFP, hF_max⟩ := P.exists_max_image (fun G ↦ ∑ j ∈ G, |y j|) hP_ne
  rcases Finset.mem_filter.mp hFP with ⟨hF_sub_pow, hF_mem⟩
  have hF_sub : F ⊆ Finset.Ico a b := Finset.mem_powerset.mp hF_sub_pow
  have hsupp_mem : Function.support (CombSpace.projCLM ℱ (F : Set ℕ) y : ℕ → ℝ) ∈ ℱ := by
    refine IsHereditary.subset_mem (fun j hj ↦ ?_) hF_mem
    by_contra hjF
    apply hj
    rw [CombSpace.coe_projCLM, coordProj_apply_of_notMem hjF]
  refine ⟨F, hF_sub, hF_mem, ?_, hsupp_mem⟩
  refine le_antisymm ?_ ?_
  · exact (CombSpace.norm_projCLM_apply_le ℱ (F : Set ℕ) y).trans_eq hy_norm
  · have hsum_ge : 1 ≤ ∑ j ∈ F, |y j| := by
      have h0 : 0 ≤ ∑ j ∈ F, |y j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rw [← hy_norm, CombSpace.norm_le_iff h0,
        combENorm_eq_iSup_of_forall_finite (fun _ hH ↦ IsFHC.finite hH)]
      refine iSup₂_le fun H hH ↦ ENNReal.ofReal_le_ofReal ?_
      let H' := H.filter (· ∈ Finset.Ico a b)
      have hH'_P : H' ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (fun _ hj ↦ (Finset.mem_filter.mp hj).2),
          IsHereditary.subset_mem (fun _ hj ↦ (Finset.mem_filter.mp hj).1) hH⟩
      have hH_sum : ∑ j ∈ H, |y j| = ∑ j ∈ H', |y j| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjI : j ∈ Finset.Ico a b
        · simp [hjI]
        · have hy0 : y j = 0 := by
            have h := congrFun (congrArg (fun v : CombSpace ℱ ↦ (v : ℕ → ℝ)) hy_supp) j
            rw [CombSpace.coe_projCLM, coordProj_apply_of_notMem (Finset.mem_coe.not.mpr hjI)] at h
            exact h.symm
          simp [hjI, hy0]
      rw [hH_sum]
      exact hF_max H' hH'_P
    have hF_eval : ∑ j ∈ F, |y j| = ∑ j ∈ F, |CombSpace.projCLM ℱ (F : Set ℕ) y j| :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [CombSpace.coe_projCLM, coordProj_apply_of_mem (Finset.mem_coe.mpr hj)]
    exact hsum_ge.trans ((le_of_eq hF_eval).trans
      (CombSpace.sum_abs_le_norm ℱ (CombSpace.projCLM ℱ (F : Set ℕ) y) hF_mem))

/-- **Lemma 3.1 (`\label{Sch-lemma}`, `ZOO-fin.tex:326–338`)**: $X_{\mathcal{F}}$ satisfies the
Schur property if and only if no $\mathcal{F}$-supported normalized block basic sequence in
$X_{\mathcal{F}}$ is weakly null. -/
theorem hasSchurProperty_iff_no_weakly_null_fSuppNormBlockSeq (ℱ : Set (Set ℕ)) [IsFHC ℱ] :
    NormedSpace.HasSchurProperty ℝ (CombSpace ℱ) ↔
      ∀ (x : ℕ → CombSpace ℱ) (m : ℕ → ℕ), IsFSuppNormBlockSeq ℱ x m →
        ¬ Tendsto (fun n ↦ toWeakSpace ℝ (CombSpace ℱ) (x n)) atTop
          (𝓝 (toWeakSpace ℝ (CombSpace ℱ) 0)) := by
  refine ⟨fun hsch x m hx hweak ↦ ?_, fun hno ↦ ?_⟩
  · have hnorm := (NormedSpace.hasSchurProperty_iff_tendsto_zero.mp hsch hweak).norm
    simp only [hx.1.2.1, norm_zero] at hnorm
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)
  · by_contra hns
    rw [NormedSpace.hasSchurProperty_iff_tendsto_zero] at hns
    push Not at hns
    obtain ⟨u₀, hu₀_weak, hu₀_not_zero⟩ := hns
    rw [Metric.tendsto_atTop] at hu₀_not_zero
    push Not at hu₀_not_zero
    obtain ⟨δ, hδ_pos, hfreq⟩ := hu₀_not_zero
    have hex_sub : ∀ N : ℕ, ∃ n ≥ N, δ ≤ ‖u₀ n‖ := fun N ↦ by
      obtain ⟨n, hn, hdist⟩ := hfreq N
      rw [dist_zero_right] at hdist
      exact ⟨n, hn, hdist⟩
    let ψ : ℕ → ℕ := fun k ↦
      Nat.rec (hex_sub 0).choose (fun _ prev ↦ (hex_sub (prev + 1)).choose) k
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      (hex_sub (ψ k + 1)).choose_spec.1
    have hψ_low : ∀ k, δ ≤ ‖u₀ (ψ k)‖ := fun k ↦ by
      cases k with
      | zero => exact (hex_sub 0).choose_spec.2
      | succ k => exact (hex_sub (ψ k + 1)).choose_spec.2
    let x : ℕ → CombSpace ℱ := u₀ ∘ ψ
    have hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ (CombSpace ℱ) (x n)) atTop (𝓝 0) :=
      hu₀_weak.comp hψ_mono.tendsto_atTop
    obtain ⟨φ, m, e, hφ_mono, hm_lt, hw_low, he_apply⟩ :=
      (CombSpace.basis ℱ).exists_subseq_block_equiv_of_tendsto_weak hx_weak hδ_pos hψ_low
    let w : ℕ → CombSpace ℱ := fun k ↦
      (CombSpace.basis ℱ).proj (Finset.Ico (m k) (m (k + 1))) (x (φ k))
    have hw_eq_proj : ∀ k, w k = CombSpace.projCLM ℱ (Finset.Ico (m k) (m (k + 1)) : Set ℕ)
        (x (φ k)) := fun k ↦ by
      dsimp only [w]; rw [CombSpace.proj_basis_eq_projCLM]
    have hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ (CombSpace ℱ) (w k)) atTop
        (𝓝 (toWeakSpace ℝ (CombSpace ℱ) 0)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      let M_w := (Submodule.span ℝ (Set.range w)).topologicalClosure
      let M_x := (Submodule.span ℝ (Set.range (x ∘ φ))).topologicalClosure
      let f_w : StrongDual ℝ M_w := f.comp M_w.subtypeL
      let f_x : StrongDual ℝ M_x := f_w.comp e.symm.toContinuousLinearMap
      obtain ⟨g, hg_ext, -⟩ := exists_extension_norm_eq M_x f_x
      have hg_tend : Tendsto (fun k ↦ g (x (φ k))) atTop (𝓝 0) := by
        have hxφ_w : Tendsto (fun k ↦ toWeakSpace ℝ (CombSpace ℱ) (x (φ k))) atTop
            (𝓝 (toWeakSpace ℝ (CombSpace ℱ) 0)) := hx_weak.comp hφ_mono.tendsto_atTop
        simpa using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hxφ_w) g
      rw [map_zero]
      refine hg_tend.congr fun k ↦ ?_
      let wk_mem : M_w := ⟨w k, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)⟩
      have hek : (e wk_mem : CombSpace ℱ) = x (φ k) := he_apply k
      calc g (x (φ k))
          = g (e wk_mem : CombSpace ℱ) := by rw [hek]
        _ = f_x (e wk_mem) := hg_ext (e wk_mem)
        _ = f_w (e.symm (e wk_mem)) := rfl
        _ = f (w k) := by rw [e.symm_apply_apply]; rfl
    let y : ℕ → CombSpace ℱ := fun k ↦ ‖w k‖⁻¹ • w k
    have hy_norm : ∀ k, ‖y k‖ = 1 := fun k ↦ by
      have hpos : 0 < ‖w k‖ := lt_of_lt_of_le (half_pos hδ_pos) (hw_low k)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hy_supp : ∀ k, CombSpace.projCLM ℱ (Finset.Ico (m k) (m (k + 1)) : Set ℕ) (y k) = y k :=
      fun k ↦ by
      ext j
      rw [CombSpace.coe_projCLM]
      by_cases hj : j ∈ (Finset.Ico (m k) (m (k + 1)) : Set ℕ)
      · exact coordProj_apply_of_mem hj
      · rw [coordProj_apply_of_notMem hj]
        dsimp only [y]
        rw [CombSpace.smul_apply, hw_eq_proj k, CombSpace.coe_projCLM,
          coordProj_apply_of_notMem hj, mul_zero]
    have hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ (CombSpace ℱ) (y k)) atTop
        (𝓝 (toWeakSpace ℝ (CombSpace ℱ) 0)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      have hfw : Tendsto (fun k ↦ f (w k)) atTop (𝓝 0) := by
        simpa using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak) f
      rw [map_zero]
      rw [Metric.tendsto_atTop] at hfw ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hfw (ε * (δ / 2)) (by positivity)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hlt := hN k hk
      rw [Real.dist_eq, sub_zero] at hlt ⊢
      dsimp only [y]
      rw [map_smul, smul_eq_mul, abs_mul]
      have hpos : δ / 2 ≤ ‖w k‖ := hw_low k
      have hinv_le : |‖w k‖⁻¹| ≤ (δ / 2)⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (half_pos hδ_pos) hpos))]
        exact inv_anti₀ (half_pos hδ_pos) hpos
      calc |‖w k‖⁻¹| * |f (w k)|
          ≤ (δ / 2)⁻¹ * |f (w k)| := mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
        _ < (δ / 2)⁻¹ * (ε * (δ / 2)) :=
            mul_lt_mul_of_pos_left hlt (inv_pos.mpr (half_pos hδ_pos))
        _ = ε := by field_simp [(half_pos hδ_pos).ne']
    choose F hF_sub hF_mem hF_norm hF_supp using fun k ↦
      exists_fSupp_proj_of_norm_block (hy_norm k) (hy_supp k)
    let z : ℕ → CombSpace ℱ := fun k ↦ CombSpace.projCLM ℱ (F k : Set ℕ) (y k)
    have hz_block : IsFSuppNormBlockSeq ℱ z m := by
      refine ⟨⟨hm_lt, hF_norm, fun k ↦ ?_⟩, hF_supp⟩
      ext j
      rw [CombSpace.coe_projCLM]
      by_cases hj : j ∈ (Finset.Ico (m k) (m (k + 1)) : Set ℕ)
      · exact coordProj_apply_of_mem hj
      · rw [coordProj_apply_of_notMem hj]
        have hjF : j ∉ (F k : Set ℕ) := fun h ↦ hj (Finset.mem_coe.mpr (hF_sub k h))
        dsimp only [z]
        rw [CombSpace.coe_projCLM, coordProj_apply_of_notMem hjF]
    have hz_weak : Tendsto (fun k ↦ toWeakSpace ℝ (CombSpace ℱ) (z k)) atTop
        (𝓝 (toWeakSpace ℝ (CombSpace ℱ) 0)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      let A : Set ℕ := ⋃ k : ℕ, (F k : Set ℕ)
      let g : StrongDual ℝ (CombSpace ℱ) := f.comp (CombSpace.projCLM ℱ A)
      have hgy : Tendsto (fun k ↦ g (y k)) atTop (𝓝 0) := by
        simpa using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy_weak) g
      have hm_mono : StrictMono m := strictMono_nat_of_lt_succ hm_lt
      rw [map_zero]
      refine hgy.congr fun k ↦ ?_
      have hproj_eq : CombSpace.projCLM ℱ A (y k) = z k := by
        ext j
        dsimp only [z]
        rw [CombSpace.coe_projCLM, CombSpace.coe_projCLM]
        by_cases hjI : j ∈ (Finset.Ico (m k) (m (k + 1)) : Set ℕ)
        · have hjA_iff : j ∈ A ↔ j ∈ (F k : Set ℕ) := by
            refine ⟨fun hjA ↦ ?_, fun hjF ↦ mem_iUnion.mpr ⟨k, hjF⟩⟩
            rcases mem_iUnion.mp hjA with ⟨r, hjr⟩
            have hjIr : j ∈ Finset.Ico (m r) (m (r + 1)) := hF_sub r hjr
            rcases lt_trichotomy r k with hlt | rfl | hgt
            · have := (Finset.mem_Ico.mp hjIr).2
              have := (Finset.mem_Ico.mp hjI).1
              have := hm_mono.monotone (by omega : r + 1 ≤ k)
              omega
            · exact hjr
            · have := (Finset.mem_Ico.mp hjIr).1
              have := (Finset.mem_Ico.mp hjI).2
              have := hm_mono.monotone (by omega : k + 1 ≤ r)
              omega
          by_cases hjF : j ∈ (F k : Set ℕ)
          · rw [coordProj_apply_of_mem (hjA_iff.mpr hjF), coordProj_apply_of_mem hjF]
          · rw [coordProj_apply_of_notMem (hjA_iff.not.mpr hjF), coordProj_apply_of_notMem hjF]
        · have hy0 : y k j = 0 := by
            have h := congrFun (congrArg (fun v : CombSpace ℱ ↦ (v : ℕ → ℝ)) (hy_supp k)) j
            rw [CombSpace.coe_projCLM, coordProj_apply_of_notMem hjI] at h
            exact h.symm
          by_cases hjA : j ∈ A <;> by_cases hjF : j ∈ (F k : Set ℕ) <;>
            simp [coordProj_apply_of_mem, coordProj_apply_of_notMem, hjA, hjF, hy0]
      simp [g, hproj_eq]
    exact hno z m hz_block hz_weak

/-- **Theorem 3.2 (`\label{suplimsup}`, `ZOO-fin.tex:342–345`)**: for any Banach space $X$ and
bounded sequence $(x_n)$ in $X$,
$\sup_{f \in \mathrm{Ext}(B(X^*))} \limsup_n f(x_n) = \sup_{g \in B(X^*)} \limsup_n g(x_n)$. -/
theorem sSup_limsup_extremePoints_closedBall_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {x : ℕ → X} (hx : Bornology.IsBounded (Set.range x)) :
    sSup ((fun f : StrongDual ℝ X ↦ Filter.limsup (fun n ↦ f (x n)) atTop) ''
      extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ X) 1)) =
    sSup ((fun g : StrongDual ℝ X ↦ Filter.limsup (fun n ↦ g (x n)) atTop) ''
      Metric.closedBall (0 : StrongDual ℝ X) 1) := by
  have himg (S : Set (StrongDual ℝ X)) :
      ((fun f : StrongDual ℝ X ↦ Filter.limsup (fun n ↦ f (x n)) atTop) '' S) =
        {l | ∃ f ∈ S, l = Filter.limsup (fun n ↦ f (x n)) atTop} := by
    ext l; simp [eq_comm]
  rw [himg, himg]
  exact StrongDual.sSup_limsup_extremePoints_eq hx

/-- **Property $(S)$ (`ZOO-fin.tex:349`)**: for every $\mathcal{F}$-supported normalized block
basic sequence $(x_n)$ in $X_{\mathcal{F}}$, there exists $A \in \overline{\mathcal{F}}$ such that
$\limsup_{n \to \infty} \|P_A(x_n)\|_{\mathcal{F}} > 0$. -/
def HasPropertyS (ℱ : Set (Set ℕ)) [IsCover ℱ] : Prop :=
  ∀ (x : ℕ → CombSpace ℱ) (m : ℕ → ℕ), IsFSuppNormBlockSeq ℱ x m →
    ∃ A ∈ cantorClosure ℱ,
      0 < Filter.limsup (fun n ↦ ENNReal.ofReal ‖CombSpace.projCLM ℱ A (x n)‖) atTop

theorem hasPropertyS_def (ℱ : Set (Set ℕ)) [IsCover ℱ] :
    HasPropertyS ℱ = (∀ (x : ℕ → CombSpace ℱ) (m : ℕ → ℕ), IsFSuppNormBlockSeq ℱ x m →
      ∃ A ∈ cantorClosure ℱ,
        0 < Filter.limsup (fun n ↦ ENNReal.ofReal ‖CombSpace.projCLM ℱ A (x n)‖) atTop) := by rfl

theorem hasPropertyS_iff_frequently (ℱ : Set (Set ℕ)) [IsCover ℱ] :
    HasPropertyS ℱ ↔ ∀ (x : ℕ → CombSpace ℱ) (m : ℕ → ℕ), IsFSuppNormBlockSeq ℱ x m →
      ∃ A ∈ cantorClosure ℱ, ∃ δ > 0, ∃ᶠ n in atTop, δ ≤ ‖CombSpace.projCLM ℱ A (x n)‖ := by
  refine forall_congr' fun x ↦ forall_congr' fun m ↦ imp_congr_right fun _ ↦
    exists_congr fun A ↦ and_congr_right fun _ ↦ ⟨fun hpos ↦ ?_, fun ⟨δ, hδ, hfreq⟩ ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have htend : Tendsto (fun n ↦ ENNReal.ofReal ‖CombSpace.projCLM ℱ A (x n)‖) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      by_cases htop : ε = ⊤
      · subst htop; exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top.le
      have hpos_r : 0 < ε.toReal / 2 := half_pos (ENNReal.toReal_pos hε.ne' htop)
      have hev : ∀ᶠ n in atTop, ‖CombSpace.projCLM ℱ A (x n)‖ < ε.toReal / 2 := by
        simpa [Filter.Frequently, not_le] using hnot (ε.toReal / 2) hpos_r
      filter_upwards [hev] with n hn
      exact (ENNReal.ofReal_le_ofReal hn.le).trans
        ((ENNReal.ofReal_le_ofReal (half_lt_self (ENNReal.toReal_pos hε.ne' htop)).le).trans_eq
          (ENNReal.ofReal_toReal htop))
    rw [htend.limsup_eq] at hpos
    exact lt_irrefl 0 hpos
  · refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) ?_
    refine Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn) ?_
    exact ⟨⊤, Filter.Eventually.of_forall fun _ ↦ le_top⟩

/-- **Theorem 3.3 (`\label{Schur}`, `ZOO-fin.tex:348–356`)**: $X_{\mathcal{F}}$ satisfies the
Schur property if and only if $\mathcal{F}$ satisfies property $(S)$. -/
theorem hasSchurProperty_iff_hasPropertyS (ℱ : Set (Set ℕ)) [IsFHC ℱ] :
    NormedSpace.HasSchurProperty ℝ (CombSpace ℱ) ↔ HasPropertyS ℱ := by
  classical
  rw [hasSchurProperty_iff_no_weakly_null_fSuppNormBlockSeq, hasPropertyS_iff_frequently]
  refine ⟨fun hno x m hx ↦ ?_, fun hS x m hx hweak ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    refine hno x m hx ?_
    have hbdd : Bornology.IsBounded (Set.range x) :=
      (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, by
        rintro _ ⟨n, rfl⟩; simp [hx.1.2.1 n]⟩
    rw [NormedSpace.tendsto_toWeakSpace_iff_forall_extremePoints_tendsto hbdd 0]
    intro f hf
    rw [extremePoints_closedBall_dual_eq ℱ] at hf
    rcases mem_WSet_iff.mp hf with ⟨hf_vals, hf_supp_max⟩
    have hf_supp : Function.support (dualToSeq ℱ f) ∈ cantorClosure ℱ :=
      maxSubsets_subset (cantorClosure ℱ) hf_supp_max
    let A := Function.support (dualToSeq ℱ f)
    have htend_norm : Tendsto (fun n ↦ ‖CombSpace.projCLM ℱ A (x n)‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hev : ∀ᶠ n in atTop, ‖CombSpace.projCLM ℱ A (x n)‖ < ε := by
        simpa [Filter.Frequently, not_le] using hnot A hf_supp (ε / 2) (half_pos hε)
          |>.mono fun n hn ↦ hn.trans (half_lt_self hε)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact hN n hn
    rw [Metric.tendsto_atTop] at htend_norm ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend_norm ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [map_zero, Real.dist_eq, sub_zero]
    have hle_proj : |f (x n)| ≤ ‖CombSpace.projCLM ℱ A (x n)‖ := by
      have hfin := IsFHC.finite (hx.2 n)
      have hf_eq : f (x n) = ∑ j ∈ hfin.toFinset, dualToSeq ℱ f j * x n j := by
        rw [← tsum_dual_pairing ℱ f (x n),
          tsum_eq_sum (s := hfin.toFinset) fun j hj ↦ by
            have hj0 : x n j = 0 := not_not.mp fun h0 ↦
              hj (hfin.mem_toFinset.mpr (Function.mem_support.mpr h0))
            rw [hj0, mul_zero]]
      rw [hf_eq, norm_projCLM_eq_sum_of_support_mem (hx.2 n) A]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases hjA : j ∈ A
      · rw [abs_mul, indicator_of_mem hjA]
        have h1 : |dualToSeq ℱ f j| ≤ 1 := by
          rcases hf_vals j with h | h | h
          · rw [h]; norm_num
          · rw [h]; norm_num
          · have h' : dualToSeq ℱ f j = 1 := h; rw [h']; norm_num
        exact mul_le_of_le_one_left (abs_nonneg (x n j)) h1
      · have hf0 : dualToSeq ℱ f j = 0 := not_not.mp hjA
        rw [indicator_of_notMem hjA, hf0, zero_mul, abs_zero]
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact hle_proj.trans_lt hlt
  · obtain ⟨A, hA_cl, δ, hδ, hfreq⟩ := hS x m hx
    have hm_mono := hx.1.strictMono
    let U : Set ℕ := ⋃ n : ℕ, Finset.Ico (m n) (m (n + 1))
    have hex_blk : ∀ k : ℕ, ∃ n : ℕ, k ∈ U → k ∈ Finset.Ico (m n) (m (n + 1)) := fun k ↦ by
      by_cases hk : k ∈ U
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hk; exact ⟨n, fun _ ↦ hn⟩
      · exact ⟨0, fun h ↦ absurd h hk⟩
    choose blkOf hblkOf using hex_blk
    have hblkOf_eq {n k : ℕ} (hk : k ∈ Finset.Ico (m n) (m (n + 1))) : blkOf k = n := by
      have hkU : k ∈ U := mem_iUnion.mpr ⟨n, hk⟩
      have hmem := hblkOf k hkU
      rcases lt_trichotomy (blkOf k) n with hlt | heq | hgt
      · have := (Finset.mem_Ico.mp hmem).2
        have := (Finset.mem_Ico.mp hk).1
        have := hm_mono.monotone (by omega : blkOf k + 1 ≤ n); omega
      · exact heq
      · have := (Finset.mem_Ico.mp hmem).1
        have := (Finset.mem_Ico.mp hk).2
        have := hm_mono.monotone (by omega : n + 1 ≤ blkOf k); omega
    let σ : ℕ → ℝ := fun k ↦
      if k ∈ A ∧ k ∈ U then (if 0 ≤ x (blkOf k) k then 1 else -1) else 0
    have hσ_vals : ∀ k, σ k ∈ ({-1, 0, 1} : Set ℝ) := fun k ↦ by
      dsimp only [σ]; split_ifs <;> simp
    have hσ_supp : Function.support σ ⊆ A := fun k hk ↦ by
      by_contra hkA; apply hk; simp [σ, hkA]
    have hσ_cl : Function.support σ ∈ cantorClosure ℱ :=
      IsHereditary.subset_mem hσ_supp hA_cl
    let f : StrongDual ℝ (CombSpace ℱ) := signedFunc ℱ σ hσ_vals hσ_cl
    have hf_eval : ∀ n : ℕ, f (x n) = ‖CombSpace.projCLM ℱ A (x n)‖ := fun n ↦ by
      have hfin := IsFHC.finite (hx.2 n)
      rw [← tsum_dual_pairing ℱ f (x n),
        tsum_eq_sum (s := hfin.toFinset) fun j hj ↦ by
          have hj0 : x n j = 0 := not_not.mp fun h0 ↦ hj ((Finite.mem_toFinset _).mpr h0)
          rw [hj0, mul_zero],
        norm_projCLM_eq_sum_of_support_mem (hx.2 n) A]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : x n j ≠ 0 := (Finite.mem_toFinset _).mp hj
      have hjI : j ∈ Finset.Ico (m n) (m (n + 1)) := by
        by_contra hnot; exact hj_ne (hx.1.apply_eq_zero_of_notMem hnot)
      have hjU : j ∈ U := mem_iUnion.mpr ⟨n, hjI⟩
      rw [dualToSeq_signedFunc]
      by_cases hjA : j ∈ A
      · have hbn : blkOf j = n := hblkOf_eq hjI
        rw [indicator_of_mem hjA]
        simp only [σ, hjA, hjU, and_self, ↓reduceIte, hbn]
        by_cases hnonneg : 0 ≤ x n j
        · simp [hnonneg, abs_of_nonneg hnonneg]
        · have hneg : x n j < 0 := not_le.mp hnonneg
          simp [hnonneg, abs_of_neg hneg]
      · rw [indicator_of_notMem hjA]; simp [σ, hjA]
    have hft : Tendsto (fun n ↦ f (x n)) atTop (𝓝 0) := by
      simpa using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) f
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hft (δ / 2) (half_pos hδ)
    obtain ⟨n, hnN, hnδ⟩ := Filter.frequently_atTop.mp hfreq N
    have hlt := hN n hnN
    rw [Real.dist_eq, sub_zero, hf_eval n, abs_of_nonneg (norm_nonneg _)] at hlt
    linarith

/-- **Property $(S^*)$ (`ZOO-fin.tex:359`)**: for every pairwise disjoint sequence $(F_n)$ in
$\mathcal{F}$, there is a finite collection $\mathcal{A} \subseteq \overline{\mathcal{F}}$ such that
$F_n \subseteq \bigcup \mathcal{A}$ for infinitely many $n$. -/
def HasPropertySStar (ℱ : Set (Set ℕ)) : Prop :=
  ∀ F : ℕ → Set ℕ, Pairwise (Disjoint on F) → (∀ n, F n ∈ ℱ) →
    ∃ 𝒜 : Finset (Set ℕ), (𝒜 : Set (Set ℕ)) ⊆ cantorClosure ℱ ∧
      ∃ᶠ n in atTop, F n ⊆ ⋃ A ∈ 𝒜, A

theorem hasPropertySStar_def (ℱ : Set (Set ℕ)) :
    HasPropertySStar ℱ = (∀ F : ℕ → Set ℕ, Pairwise (Disjoint on F) → (∀ n, F n ∈ ℱ) →
      ∃ 𝒜 : Finset (Set ℕ), (𝒜 : Set (Set ℕ)) ⊆ cantorClosure ℱ ∧
        ∃ᶠ n in atTop, F n ⊆ ⋃ A ∈ 𝒜, A) := by rfl

/-- **Uniform Schur property $(U_S)$ (`ZOO-fin.tex:364`)**: for every pairwise disjoint sequence
$(F_n)$ in $\mathcal{F} \setminus \{\emptyset\}$, there exists $A \in \overline{\mathcal{F}}$ such
that $\limsup_{n \to \infty} |A \cap F_n| / |F_n| > 0$. -/
def HasUniformSchur (ℱ : Set (Set ℕ)) : Prop :=
  ∀ F : ℕ → Set ℕ, Pairwise (Disjoint on F) → (∀ n, F n ∈ ℱ ∧ F n ≠ ∅) →
    ∃ A ∈ cantorClosure ℱ,
      0 < Filter.limsup (fun n ↦ ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ))) atTop

theorem hasUniformSchur_def (ℱ : Set (Set ℕ)) :
    HasUniformSchur ℱ = (∀ F : ℕ → Set ℕ, Pairwise (Disjoint on F) → (∀ n, F n ∈ ℱ ∧ F n ≠ ∅) →
      ∃ A ∈ cantorClosure ℱ,
        0 < Filter.limsup
          (fun n ↦ ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ))) atTop) := by rfl

theorem hasUniformSchur_iff_frequently (ℱ : Set (Set ℕ)) :
    HasUniformSchur ℱ ↔
      ∀ F : ℕ → Set ℕ, Pairwise (Disjoint on F) → (∀ n, F n ∈ ℱ ∧ F n ≠ ∅) →
        ∃ A ∈ cantorClosure ℱ, ∃ δ > 0,
          ∃ᶠ n in atTop, δ ≤ ((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ) := by
  refine forall_congr' fun F ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    exists_congr fun A ↦ and_congr_right fun _ ↦ ⟨fun hpos ↦ ?_, fun ⟨δ, hδ, hfreq⟩ ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have htend : Tendsto
        (fun n ↦ ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ))) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      by_cases htop : ε = ⊤
      · subst htop; exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top.le
      have hpos_r : 0 < ε.toReal / 2 := half_pos (ENNReal.toReal_pos hε.ne' htop)
      have hev : ∀ᶠ n in atTop, ((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ) < ε.toReal / 2 := by
        simpa [Filter.Frequently, not_le] using hnot (ε.toReal / 2) hpos_r
      filter_upwards [hev] with n hn
      exact (ENNReal.ofReal_le_ofReal hn.le).trans
        ((ENNReal.ofReal_le_ofReal (half_lt_self (ENNReal.toReal_pos hε.ne' htop)).le).trans_eq
          (ENNReal.ofReal_toReal htop))
    rw [htend.limsup_eq] at hpos
    exact lt_irrefl 0 hpos
  · refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) ?_
    refine Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn) ?_
    exact ⟨⊤, Filter.Eventually.of_forall fun _ ↦ le_top⟩

private theorem frequently_bexists_finset {α : Type*} {s : Finset α} {P : α → ℕ → Prop}
    (h : ∃ᶠ n in atTop, ∃ a ∈ s, P a n) : ∃ a ∈ s, ∃ᶠ n in atTop, P a n := by
  classical
  induction s using Finset.induction with
  | empty =>
    exfalso
    obtain ⟨n, -, ⟨a, ha, -⟩⟩ := Filter.frequently_atTop.mp h 0
    exact Finset.notMem_empty a ha
  | @insert b t hb ih =>
    have hor : (∃ᶠ n in atTop, P b n) ∨ (∃ᶠ n in atTop, ∃ a ∈ t, P a n) := by
      rw [← Filter.frequently_or_distrib]
      exact h.mono fun n ⟨a, ha, hP⟩ ↦ by
        rcases Finset.mem_insert.mp ha with rfl | hat
        · exact Or.inl hP
        · exact Or.inr ⟨a, hat, hP⟩
    rcases hor with hb_freq | ht_freq
    · exact ⟨b, Finset.mem_insert_self b t, hb_freq⟩
    · obtain ⟨a, ha, ha_freq⟩ := ih ht_freq
      exact ⟨a, Finset.mem_insert_of_mem ha, ha_freq⟩

/-- **Diagram implication $(S^*) \Rightarrow (S)$ (`ZOO-fin.tex:358–359, 444–446`)**. -/
theorem HasPropertySStar.hasPropertyS {ℱ : Set (Set ℕ)} [IsFHC ℱ] (hS : HasPropertySStar ℱ) :
    HasPropertyS ℱ := by
  classical
  rw [hasPropertyS_iff_frequently]
  intro x m hx
  let F : ℕ → Set ℕ := fun n ↦ Function.support (x n : ℕ → ℝ)
  have hm_mono := hx.1.strictMono
  have hF_disj : Pairwise (Disjoint on F) := fun i j hij ↦ by
    refine disjoint_left.mpr fun k hki hkj ↦ ?_
    have hiI : k ∈ Finset.Ico (m i) (m (i + 1)) := by
      by_contra hnot; exact hki (hx.1.apply_eq_zero_of_notMem hnot)
    have hjI : k ∈ Finset.Ico (m j) (m (j + 1)) := by
      by_contra hnot; exact hkj (hx.1.apply_eq_zero_of_notMem hnot)
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have := (Finset.mem_Ico.mp hiI).2; have := (Finset.mem_Ico.mp hjI).1
      have := hm_mono.monotone (by omega : i + 1 ≤ j); omega
    · exact hij heq
    · have := (Finset.mem_Ico.mp hiI).1; have := (Finset.mem_Ico.mp hjI).2
      have := hm_mono.monotone (by omega : j + 1 ≤ i); omega
  obtain ⟨𝒜, h𝒜_cl, hfreq⟩ := hS F hF_disj hx.2
  have h𝒜_ne : 𝒜.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    obtain ⟨n, -, hsub⟩ := Filter.frequently_atTop.mp hfreq 0
    have hxn0 : x n = 0 := by
      ext k; by_contra hne
      have hk : k ∈ ⋃ A ∈ (∅ : Finset (Set ℕ)), A := hsub hne
      simp at hk
    have hnorm := hx.1.2.1 n
    rw [hxn0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hcard_pos : (0 : ℝ) < 𝒜.card := Nat.cast_pos.mpr h𝒜_ne.card_pos
  have hfreq_sum : ∃ᶠ n in atTop,
      ∃ A ∈ 𝒜, (𝒜.card : ℝ)⁻¹ ≤ ‖CombSpace.projCLM ℱ A (x n)‖ := by
    refine hfreq.mono fun n hsub ↦ ?_
    by_contra hlt_all
    push Not at hlt_all
    have h1 : (1 : ℝ) ≤ ∑ A ∈ 𝒜, ‖CombSpace.projCLM ℱ A (x n)‖ := by
      have huniv : ‖CombSpace.projCLM ℱ univ (x n)‖ = 1 := by
        have heq : CombSpace.projCLM ℱ univ (x n) = x n := by ext j; simp
        rw [heq, hx.1.2.1 n]
      rw [← huniv, norm_projCLM_eq_sum_of_support_mem (hx.2 n) univ]
      simp_rw [norm_projCLM_eq_sum_of_support_mem (hx.2 n)]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjF : j ∈ F n := (Finite.mem_toFinset _).mp hj
      have hjU : j ∈ ⋃ A ∈ 𝒜, A := hsub hjF
      rcases mem_iUnion₂.mp hjU with ⟨A₀, hA₀, hjA₀⟩
      rw [indicator_univ]
      calc |x n j|
          = A₀.indicator (fun i ↦ |x n i|) j := (indicator_of_mem hjA₀ (fun i ↦ |x n i|)).symm
        _ ≤ ∑ A ∈ 𝒜, A.indicator (fun i ↦ |x n i|) j :=
            Finset.single_le_sum (f := fun A : Set ℕ ↦ A.indicator (fun i ↦ |x n i|) j)
              (fun A _ ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) j) hA₀
    have hlt_sum : ∑ A ∈ 𝒜, ‖CombSpace.projCLM ℱ A (x n)‖ < 1 := by
      calc ∑ A ∈ 𝒜, ‖CombSpace.projCLM ℱ A (x n)‖
          < ∑ _A ∈ 𝒜, (𝒜.card : ℝ)⁻¹ :=
            Finset.sum_lt_sum_of_nonempty h𝒜_ne fun A hA ↦ hlt_all A hA
        _ = (𝒜.card : ℝ) * (𝒜.card : ℝ)⁻¹ := by simp
        _ = 1 := mul_inv_cancel₀ hcard_pos.ne'
    linarith
  obtain ⟨A, hA_mem, hA_freq⟩ := frequently_bexists_finset hfreq_sum
  exact ⟨A, h𝒜_cl hA_mem, (𝒜.card : ℝ)⁻¹, inv_pos.mpr hcard_pos, hA_freq⟩

/-- Extracting a strictly block-separated subsequence and its normalized uniform averages from any
pairwise disjoint sequence of nonempty sets in $\mathcal{F}$. -/
private theorem exists_uniform_block_subseq {ℱ : Set (Set ℕ)} [IsFHC ℱ]
    {F : ℕ → Set ℕ} (hdisj : Pairwise (Disjoint on F)) (hF : ∀ n, F n ∈ ℱ ∧ F n ≠ ∅) :
    ∃ (φ m : ℕ → ℕ) (x : ℕ → CombSpace ℱ),
      StrictMono φ ∧ IsFSuppNormBlockSeq ℱ x m ∧
      ∀ (A : Set ℕ) (k : ℕ),
        ‖CombSpace.projCLM ℱ A (x k)‖ =
          ((A ∩ F (φ k)).ncard : ℝ) / ((F (φ k)).ncard : ℝ) := by
  classical
  have hfin (n : ℕ) : (F n).Finite := IsFHC.finite (hF n).1
  have hstep : ∀ (prev_φ m_cur : ℕ), ∃ (φ_next m_next : ℕ),
      prev_φ < φ_next ∧ m_cur < m_next ∧ F φ_next ⊆ Finset.Ico m_cur m_next := by
    intro prev_φ m_cur
    let bad : Set ℕ := {n : ℕ | ∃ j ∈ F n, j < m_cur}
    have hbad_fin : bad.Finite := by
      have hex_idx : ∀ j : Fin m_cur, ∃ n : ℕ, ∀ r : ℕ, j.1 ∈ F r → r = n := fun j ↦ by
        by_cases hj : ∃ n, j.1 ∈ F n
        · obtain ⟨n, hn⟩ := hj
          exact ⟨n, fun r hr ↦ by
            by_contra hne
            exact disjoint_left.mp (hdisj hne) hr hn⟩
        · exact ⟨0, fun r hr ↦ absurd ⟨r, hr⟩ hj⟩
      choose idxOf hidxOf using hex_idx
      refine (finite_univ.image idxOf).subset fun r hr ↦ ?_
      rcases hr with ⟨j, hjF, hjm⟩
      exact ⟨⟨j, hjm⟩, mem_univ _, (hidxOf ⟨j, hjm⟩ r hjF).symm⟩
    let φ_next := max (prev_φ + 1) (hbad_fin.toFinset.sup (fun n : ℕ ↦ n) + 1)
    have hge_m : ∀ j ∈ F φ_next, m_cur ≤ j := by
      intro j hjF
      by_contra hlt
      have hmem_bad : φ_next ∈ hbad_fin.toFinset :=
        hbad_fin.mem_toFinset.mpr ⟨j, hjF, not_le.mp hlt⟩
      have hle : φ_next ≤ hbad_fin.toFinset.sup (fun n : ℕ ↦ n) :=
        Finset.le_sup (f := fun n : ℕ ↦ n) hmem_bad
      have hge : hbad_fin.toFinset.sup (fun n : ℕ ↦ n) + 1 ≤ φ_next := le_max_right _ _
      omega
    let m_next := max (m_cur + 1) ((hfin φ_next).toFinset.sup (fun n : ℕ ↦ n) + 1)
    refine ⟨φ_next, m_next, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), fun j hjF ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_Ico]
    refine ⟨hge_m j hjF, ?_⟩
    have hle : j ≤ (hfin φ_next).toFinset.sup (fun n : ℕ ↦ n) :=
      Finset.le_sup (f := fun n : ℕ ↦ n) ((hfin φ_next).mem_toFinset.mpr hjF)
    have hge : (hfin φ_next).toFinset.sup (fun n : ℕ ↦ n) + 1 ≤ m_next := le_max_right _ _
    omega
  let step (st : ℕ × ℕ) : { p : ℕ × ℕ // st.1 < p.1 ∧ st.2 < p.2 ∧
      F p.1 ⊆ Finset.Ico st.2 p.2 } :=
    ⟨((hstep st.1 st.2).choose, (hstep st.1 st.2).choose_spec.choose),
      (hstep st.1 st.2).choose_spec.choose_spec⟩
  let state : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun _ st ↦ (step st).1
  let φ : ℕ → ℕ := fun k ↦ (state (k + 1)).1
  let m : ℕ → ℕ := fun k ↦ (state k).2
  have hspec (k : ℕ) := (step (state k)).2
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hspec (k + 1)).1
  have hm_lt : ∀ k, m k < m (k + 1) := fun k ↦ (hspec k).2.1
  have hF_sub : ∀ k, F (φ k) ⊆ Finset.Ico (m k) (m (k + 1)) := fun k ↦ (hspec k).2.2
  let S (k : ℕ) : Finset ℕ := (hfin (φ k)).toFinset
  have hS_coe (k : ℕ) : (S k : Set ℕ) = F (φ k) := (hfin (φ k)).coe_toFinset
  have hS_ne (k : ℕ) : (S k).Nonempty := by
    rw [← Finset.coe_nonempty, hS_coe]; exact nonempty_iff_ne_empty.mpr (hF (φ k)).2
  let x : ℕ → CombSpace ℱ := fun k ↦
    ((S k).card : ℝ)⁻¹ • ∑ j ∈ S k, CombSpace.basisVec ℱ j
  have hx_apply (k j : ℕ) : x k j = if j ∈ F (φ k) then ((S k).card : ℝ)⁻¹ else 0 := by
    dsimp only [x]
    rw [CombSpace.smul_apply, CombSpace.sum_apply]
    by_cases hj : j ∈ F (φ k)
    · have hjS : j ∈ S k := (hfin (φ k)).mem_toFinset.mpr hj
      simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [CombSpace.basisVec_apply_of_ne ℱ hij.symm]
      · intro hj'; exact absurd hjS hj'
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_zero fun i hi ↦ by
        have hij : j ≠ i := fun h ↦ hj (h ▸ (hfin (φ k)).mem_toFinset.mp hi)
        simp [CombSpace.basisVec_apply_of_ne ℱ hij], mul_zero]
  have hx_supp (k : ℕ) : Function.support (x k : ℕ → ℝ) = F (φ k) := by
    ext j
    rw [Function.mem_support, hx_apply]
    have hpos : (0 : ℝ) < (S k).card := Nat.cast_pos.mpr (hS_ne k).card_pos
    by_cases hj : j ∈ F (φ k) <;> simp [hj, hpos.ne']
  have hx_supp_mem (k : ℕ) : Function.support (x k : ℕ → ℝ) ∈ ℱ := by
    rw [hx_supp]; exact (hF (φ k)).1
  have hx_proj_formula (A : Set ℕ) (k : ℕ) :
      ‖CombSpace.projCLM ℱ A (x k)‖ =
        ((A ∩ F (φ k)).ncard : ℝ) / ((F (φ k)).ncard : ℝ) := by
    rw [norm_projCLM_eq_sum_of_support_mem (hx_supp_mem k) A]
    have htoFin : (IsFHC.finite (hx_supp_mem k)).toFinset = S k := by
      ext j; simp [S, hx_supp]
    rw [htoFin]
    have hncard_F : (F (φ k)).ncard = (S k).card := by rw [← hS_coe, Set.ncard_coe_finset]
    have hncard_AF : (A ∩ F (φ k)).ncard = ((S k).filter (· ∈ A)).card := by
      have heq : (((S k).filter (· ∈ A) : Finset ℕ) : Set ℕ) = A ∩ F (φ k) := by
        ext j; simp [S, and_comm]
      rw [← heq, Set.ncard_coe_finset]
    rw [hncard_F, hncard_AF]
    have hpos : (0 : ℝ) ≤ ((S k).card : ℝ)⁻¹ := by positivity
    calc (∑ j ∈ S k, A.indicator (fun i ↦ |x k i|) j)
        = ∑ j ∈ (S k).filter (· ∈ A), ((S k).card : ℝ)⁻¹ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjF : j ∈ F (φ k) := (hfin (φ k)).mem_toFinset.mp hj
          by_cases hjA : j ∈ A
          · simp [hjA, hx_apply, hjF, abs_of_nonneg hpos]
          · simp [hjA]
      _ = (((S k).filter (· ∈ A)).card : ℝ) * ((S k).card : ℝ)⁻¹ := by simp
      _ = (((S k).filter (· ∈ A)).card : ℝ) / ((S k).card : ℝ) := div_eq_mul_inv _ _
  have hx_norm (k : ℕ) : ‖x k‖ = 1 := by
    have huniv : CombSpace.projCLM ℱ univ (x k) = x k := by ext j; simp
    rw [← huniv, hx_proj_formula univ k, univ_inter]
    have hncard_pos : (0 : ℝ) < (F (φ k)).ncard := by
      rw [← hS_coe, Set.ncard_coe_finset]
      exact Nat.cast_pos.mpr (hS_ne k).card_pos
    exact div_self hncard_pos.ne'
  have hx_blk (k : ℕ) :
      CombSpace.projCLM ℱ (Finset.Ico (m k) (m (k + 1)) : Set ℕ) (x k) = x k := by
    ext j
    rw [CombSpace.coe_projCLM]
    by_cases hj : j ∈ (Finset.Ico (m k) (m (k + 1)) : Set ℕ)
    · exact coordProj_apply_of_mem hj
    · rw [coordProj_apply_of_notMem hj, hx_apply]
      have hjF : j ∉ F (φ k) := fun h ↦ hj (hF_sub k h)
      simp [hjF]
  exact ⟨φ, m, x, hφ_mono, ⟨⟨hm_lt, hx_norm, hx_blk⟩, hx_supp_mem⟩, hx_proj_formula⟩

/-- **Diagram implication $(S) \Rightarrow (U_S)$ (`ZOO-fin.tex:365, 446–448`)**. -/
theorem HasPropertyS.hasUniformSchur {ℱ : Set (Set ℕ)} [IsFHC ℱ] (hS : HasPropertyS ℱ) :
    HasUniformSchur ℱ := by
  rw [hasUniformSchur_iff_frequently]
  intro F hdisj hF
  obtain ⟨φ, m, x, hφ_mono, hx, hproj⟩ := exists_uniform_block_subseq hdisj hF
  obtain ⟨A, hA_cl, δ, hδ, hfreq⟩ := (hasPropertyS_iff_frequently ℱ).mp hS x m hx
  refine ⟨A, hA_cl, δ, hδ, ?_⟩
  rw [Filter.frequently_atTop] at hfreq ⊢
  intro N
  obtain ⟨k, hkN, hkδ⟩ := hfreq N
  rw [hproj A k] at hkδ
  exact ⟨φ k, hkN.trans (hφ_mono.id_le k), hkδ⟩

/-- **Diagram implication $(S) \Rightarrow \ell_1\text{-saturated}$ (`ZOO-fin.tex:446`)**. -/
theorem HasPropertyS.isSaturatedBy_lp_one {ℱ : Set (Set ℕ)} [IsFHC ℱ] (hS : HasPropertyS ℱ) :
    NormedSpace.IsSaturatedBy ℝ ℓ^1(ℕ, ℝ) (CombSpace ℱ) :=
  NormedSpace.HasSchurProperty.isSaturatedBy_lp_one_of_unconditionalBasis (CombSpace.basis ℱ)
    ((hasSchurProperty_iff_hasPropertyS ℱ).mpr hS)

end SchurCharacterization

/-! ### 2. Section 3.B: Characterization of the lack of copies of $c_0$ (`ZOO-fin.tex:368–395`) -/

section NoC0Characterization

/-- The formal sum $s(\overline{x})(j) = \sum_{k=0}^\infty x_k(j)$ of a sequence of vectors in
$X_{\mathcal{F}}$ (`ZOO-fin.tex:380`). For a block sequence, at most one summand is nonzero at each
coordinate $j$. -/
def formalBlockSum {ℱ : Set (Set ℕ)} (x : ℕ → CombSpace ℱ) : ℕ → ℝ :=
  fun j ↦ ∑' k : ℕ, x k j

theorem formalBlockSum_def {ℱ : Set (Set ℕ)} (x : ℕ → CombSpace ℱ) :
    formalBlockSum x = fun j ↦ ∑' k : ℕ, x k j := by rfl

theorem IsNormBlockSeq.formalBlockSum_apply_of_mem {ℱ : Set (Set ℕ)} [IsCover ℱ]
    {x : ℕ → CombSpace ℱ} {m : ℕ → ℕ} (hx : IsNormBlockSeq ℱ x m) {k j : ℕ}
    (hj : j ∈ Finset.Ico (m k) (m (k + 1))) : formalBlockSum x j = x k j := by
  have hm := hx.strictMono
  rw [formalBlockSum_def]
  exact tsum_eq_single k fun r hr ↦ hx.apply_eq_zero_of_notMem fun hjr ↦ by
    rcases lt_trichotomy r k with hlt | heq | hgt
    · have := (Finset.mem_Ico.mp hjr).2; have := (Finset.mem_Ico.mp hj).1
      have := hm.monotone (by omega : r + 1 ≤ k); omega
    · exact hr heq
    · have := (Finset.mem_Ico.mp hjr).1; have := (Finset.mem_Ico.mp hj).2
      have := hm.monotone (by omega : k + 1 ≤ r); omega

theorem IsNormBlockSeq.formalBlockSum_apply_of_notMem_iUnion {ℱ : Set (Set ℕ)} [IsCover ℱ]
    {x : ℕ → CombSpace ℱ} {m : ℕ → ℕ} (hx : IsNormBlockSeq ℱ x m) {j : ℕ}
    (hj : ∀ k, j ∉ Finset.Ico (m k) (m (k + 1))) : formalBlockSum x j = 0 := by
  rw [formalBlockSum_def]
  have h0 (k : ℕ) : x k j = 0 := hx.apply_eq_zero_of_notMem (hj k)
  simp [h0]

theorem IsNormBlockSeq.sum_range_eq_coordProj_formalBlockSum {ℱ : Set (Set ℕ)} [IsCover ℱ]
    {x : ℕ → CombSpace ℱ} {m : ℕ → ℕ} (hx : IsNormBlockSeq ℱ x m) (N : ℕ) (j : ℕ) :
    (∑ k ∈ Finset.range N, x k) j =
      coordProj (Finset.Ico (m 0) (m N) : Set ℕ) (formalBlockSum x) j := by
  have hm := hx.strictMono
  rw [CombSpace.sum_apply]
  by_cases hjI : j ∈ Finset.Ico (m 0) (m N)
  · rw [coordProj_apply_of_mem (Finset.mem_coe.mpr hjI)]
    have hex : ∃ k < N, j ∈ Finset.Ico (m k) (m (k + 1)) := by
      induction N with
      | zero => simp at hjI
      | succ n ih =>
        by_cases hjn : j < m n
        · obtain ⟨k, hk, hjk⟩ := ih (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hjI).1, hjn⟩)
          exact ⟨k, Nat.lt_succ_of_lt hk, hjk⟩
        · exact ⟨n, Nat.lt_succ_self n,
            Finset.mem_Ico.mpr ⟨not_lt.mp hjn, (Finset.mem_Ico.mp hjI).2⟩⟩
    obtain ⟨k, hkN, hjk⟩ := hex
    rw [hx.formalBlockSum_apply_of_mem hjk, Finset.sum_eq_single k]
    · intro r _ hrk
      refine hx.apply_eq_zero_of_notMem fun hjr ↦ ?_
      rcases lt_trichotomy r k with hlt | heq | hgt
      · have := (Finset.mem_Ico.mp hjr).2; have := (Finset.mem_Ico.mp hjk).1
        have := hm.monotone (by omega : r + 1 ≤ k); omega
      · exact hrk heq
      · have := (Finset.mem_Ico.mp hjr).1; have := (Finset.mem_Ico.mp hjk).2
        have := hm.monotone (by omega : k + 1 ≤ r); omega
    · intro hk'; exact absurd (Finset.mem_range.mpr hkN) hk'
  · rw [coordProj_apply_of_notMem (Finset.mem_coe.not.mpr hjI)]
    refine Finset.sum_eq_zero fun k hk ↦ hx.apply_eq_zero_of_notMem fun hjk ↦ hjI ?_
    have hkN : k < N := Finset.mem_range.mp hk
    exact Finset.mem_Ico.mpr ⟨(hm.monotone (Nat.zero_le k)).trans (Finset.mem_Ico.mp hjk).1,
      (Finset.mem_Ico.mp hjk).2.trans_le (hm.monotone (by omega : k + 1 ≤ N))⟩

/-- **($\mathrm{nbb} \sim c_0$) norm-finiteness equivalence (`ZOO-fin.tex:378–380`)**: for a
normalized block basic sequence $\overline{x} = (x_k)$, the partial sums $\sum_{k < N} x_k$ are
bounded in $X_{\mathcal{F}}$ iff $\|s(\overline{x})\|_{\mathcal{F}} < \infty$. -/
theorem bddAbove_norm_sum_iff_isFinMem_formalBlockSum {ℱ : Set (Set ℕ)} [IsFHC ℱ]
    {x : ℕ → CombSpace ℱ} {m : ℕ → ℕ} (hx : IsNormBlockSeq ℱ x m) :
    BddAbove (Set.range fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, x k‖) ↔
      IsFinMem ℱ (formalBlockSum x) := by
  have hm := hx.strictMono
  refine ⟨fun ⟨K, hK⟩ ↦ ?_, fun hfin ↦ ?_⟩
  · have hK0 : 0 ≤ K := by simpa using hK ⟨0, rfl⟩
    rw [isFinMem_iff]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := K))
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
    refine iSup₂_le fun F hF ↦ ENNReal.ofReal_le_ofReal ?_
    let N := F.sup (fun n : ℕ ↦ n) + 1
    have heq_sum : ∑ j ∈ F, |formalBlockSum x j| = ∑ j ∈ F, |(∑ k ∈ Finset.range N, x k) j| := by
      refine Finset.sum_congr rfl fun j hjF ↦ ?_
      rw [hx.sum_range_eq_coordProj_formalBlockSum N j]
      by_cases hj0 : m 0 ≤ j
      · have hjN : j < m N := lt_of_lt_of_le
          (Nat.lt_succ_of_le (Finset.le_sup (f := fun n : ℕ ↦ n) hjF)) (hm.id_le N)
        rw [coordProj_apply_of_mem (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hj0, hjN⟩))]
      · rw [coordProj_apply_of_notMem (fun h ↦ hj0 (Finset.mem_Ico.mp (Finset.mem_coe.mp h)).1),
          hx.formalBlockSum_apply_of_notMem_iUnion fun k hk ↦
            hj0 ((hm.monotone (Nat.zero_le k)).trans (Finset.mem_Ico.mp hk).1)]
    rw [heq_sum]
    exact (CombSpace.sum_abs_le_norm ℱ (∑ k ∈ Finset.range N, x k) hF).trans (hK ⟨N, rfl⟩)
  · refine ⟨(combENorm ℱ (formalBlockSum x)).toReal, ?_⟩
    rintro _ ⟨N, rfl⟩
    rw [CombSpace.norm_le_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (isFinMem_iff.mp hfin).ne]
    refine (combENorm_mono_pointwise ℱ fun j ↦ ?_).trans
      (combENorm_coordProj_le ℱ (Finset.Ico (m 0) (m N) : Set ℕ) (formalBlockSum x))
    rw [hx.sum_range_eq_coordProj_formalBlockSum N j]

/-- The formal sum of a normalized block basic sequence is never in $\mathrm{EXH}(\mathcal{F})$. -/
private theorem not_isExhMem_formalBlockSum {ℱ : Set (Set ℕ)} [IsCover ℱ]
    {x : ℕ → CombSpace ℱ} {m : ℕ → ℕ} (hx : IsNormBlockSeq ℱ x m) :
    ¬ IsExhMem ℱ (formalBlockSum x) := by
  intro hexh
  have hm := hx.strictMono
  obtain ⟨E, hE⟩ := isExhMem_iff_forall_pos.mp hexh (1 / 2) (by positivity)
  let k := E.sup (fun n : ℕ ↦ n) + 1
  have hle_one : ENNReal.ofReal 1 ≤ combENorm ℱ (coordProj (E : Set ℕ)ᶜ (formalBlockSum x)) := by
    rw [← hx.2.1 k, CombSpace.ofReal_norm ℱ (x k)]
    refine combENorm_mono_pointwise ℱ fun j ↦ ?_
    by_cases hjI : j ∈ Finset.Ico (m k) (m (k + 1))
    · have hjE : j ∉ (E : Set ℕ) := fun h ↦ by
        have h1 : j ≤ E.sup (fun n : ℕ ↦ n) :=
          Finset.le_sup (f := fun n : ℕ ↦ n) (Finset.mem_coe.mp h)
        have h2 : k ≤ m k := hm.id_le k
        have h3 := (Finset.mem_Ico.mp hjI).1
        omega
      rw [coordProj_apply_of_mem hjE, hx.formalBlockSum_apply_of_mem hjI]
    · rw [hx.apply_eq_zero_of_notMem hjI, abs_zero]
      exact abs_nonneg _
  have hlt := hle_one.trans_lt hE
  have hnot : ¬ ENNReal.ofReal 1 < ENNReal.ofReal (1 / 2) :=
    not_lt.mpr (ENNReal.ofReal_le_ofReal (by norm_num))
  exact hnot hlt

/-- If a normalized block basic sequence has finite formal-sum norm, then $X_{\mathcal{F}}$ contains
an isomorphic copy of $c_0$. -/
theorem containsCopy_zeroAtInfty_of_isFinMem_formalBlockSum {ℱ : Set (Set ℕ)} [IsFHC ℱ]
    {x : ℕ → CombSpace ℱ} {m : ℕ → ℕ} (hx : IsNormBlockSeq ℱ x m)
    (hfin : IsFinMem ℱ (formalBlockSum x)) :
    NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace ℱ) := by
  classical
  have hy_proj (k : ℕ) :
      (CombSpace.basis ℱ).proj (Finset.Ico (m k) (m (k + 1))) (x k) = x k := by
    rw [CombSpace.proj_basis_eq_projCLM]; exact hx.2.2 k
  obtain ⟨bx, hbx_coe, _⟩ :=
    (CombSpace.basis ℱ).exists_block hx.1 hy_proj zero_lt_one fun k ↦ (hx.2.1 k).ge
  obtain ⟨K₀, hK₀⟩ := (bddAbove_norm_sum_iff_isFinMem_formalBlockSum hx).mpr hfin
  let K := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfin_le : combENorm ℱ (formalBlockSum x) ≤ ENNReal.ofReal K := by
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
    refine iSup₂_le fun F hF ↦ ENNReal.ofReal_le_ofReal ?_
    let N := F.sup (fun n : ℕ ↦ n) + 1
    have hm := hx.strictMono
    have heq_sum : ∑ j ∈ F, |formalBlockSum x j| = ∑ j ∈ F, |(∑ k ∈ Finset.range N, x k) j| := by
      refine Finset.sum_congr rfl fun j hjF ↦ ?_
      rw [hx.sum_range_eq_coordProj_formalBlockSum N j]
      by_cases hj0 : m 0 ≤ j
      · have hjN : j < m N := lt_of_lt_of_le
          (Nat.lt_succ_of_le (Finset.le_sup (f := fun n : ℕ ↦ n) hjF)) (hm.id_le N)
        rw [coordProj_apply_of_mem (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hj0, hjN⟩))]
      · rw [coordProj_apply_of_notMem (fun h ↦ hj0 (Finset.mem_Ico.mp (Finset.mem_coe.mp h)).1),
          hx.formalBlockSum_apply_of_notMem_iUnion fun k hk ↦
            hj0 ((hm.monotone (Nat.zero_le k)).trans (Finset.mem_Ico.mp hk).1)]
    rw [heq_sum]
    exact (CombSpace.sum_abs_le_norm ℱ _ hF).trans ((hK₀ ⟨N, rfl⟩).trans (le_max_left _ _))
  let b₀ := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)
  have hequiv : bx.IsEquivalent b₀ := by
    rw [UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds]
    refine ⟨K⁻¹, inv_pos.mpr hK_pos, 1, zero_lt_one, fun A a ↦ ?_⟩
    let u : C₀(ℕ, ℝ) := ∑ k ∈ A, a k • b₀ k
    have hu_apply (k : ℕ) : u k = if k ∈ A then a k else 0 := by
      simp [u, b₀, ZeroAtInftyContinuousMap.smul_single_one]
    have hbx_sum : ‖∑ k ∈ A, a k • bx k‖ = ‖∑ k ∈ A, a k • x k‖ := by
      rw [← Submodule.norm_coe]; simp [hbx_coe]
    rw [hbx_sum]
    refine ⟨?_, ?_⟩
    · rw [inv_mul_le_iff₀ hK_pos]
      rw [CombSpace.norm_le_iff (mul_nonneg hK_pos.le (norm_nonneg u))]
      calc combENorm ℱ (∑ k ∈ A, a k • x k : CombSpace ℱ)
          ≤ combENorm ℱ (‖u‖ • formalBlockSum x) := by
            refine combENorm_mono_pointwise ℱ fun j ↦ ?_
            rw [CombSpace.sum_apply, Pi.smul_apply, smul_eq_mul, abs_mul,
              abs_of_nonneg (norm_nonneg u)]
            by_cases hex : ∃ k, j ∈ Finset.Ico (m k) (m (k + 1))
            · obtain ⟨k, hjk⟩ := hex
              have hm := hx.strictMono
              rw [hx.formalBlockSum_apply_of_mem hjk]
              by_cases hkA : k ∈ A
              · rw [Finset.sum_eq_single k]
                · rw [CombSpace.smul_apply, abs_mul]
                  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                  have hle := ZeroAtInftyContinuousMap.norm_coe_le_norm u k
                  simpa [Real.norm_eq_abs, hu_apply k, hkA] using hle
                · intro r _ hrk
                  rw [CombSpace.smul_apply, hx.apply_eq_zero_of_notMem fun hjr ↦ ?_, mul_zero]
                  rcases lt_trichotomy r k with hlt | heq | hgt
                  · have := (Finset.mem_Ico.mp hjr).2; have := (Finset.mem_Ico.mp hjk).1
                    have := hm.monotone (by omega : r + 1 ≤ k); omega
                  · exact hrk heq
                  · have := (Finset.mem_Ico.mp hjr).1; have := (Finset.mem_Ico.mp hjk).2
                    have := hm.monotone (by omega : k + 1 ≤ r); omega
                · intro hk'; exact absurd hkA hk'
              · have h0 : (∑ i ∈ A, (a i • x i) j) = 0 := Finset.sum_eq_zero fun r hr ↦ by
                  have hrk : r ≠ k := fun h ↦ hkA (h ▸ hr)
                  rw [CombSpace.smul_apply, hx.apply_eq_zero_of_notMem fun hjr ↦ ?_, mul_zero]
                  rcases lt_trichotomy r k with hlt | heq | hgt
                  · have := (Finset.mem_Ico.mp hjr).2; have := (Finset.mem_Ico.mp hjk).1
                    have := hm.monotone (by omega : r + 1 ≤ k); omega
                  · exact hrk heq
                  · have := (Finset.mem_Ico.mp hjr).1; have := (Finset.mem_Ico.mp hjk).2
                    have := hm.monotone (by omega : k + 1 ≤ r); omega
                rw [h0, abs_zero]; positivity
            · push Not at hex
              have h0 : (∑ i ∈ A, (a i • x i) j) = 0 := Finset.sum_eq_zero fun r _ ↦ by
                rw [CombSpace.smul_apply, hx.apply_eq_zero_of_notMem (hex r), mul_zero]
              rw [h0, abs_zero]; positivity
        _ = ENNReal.ofReal ‖u‖ * combENorm ℱ (formalBlockSum x) := by
            rw [combENorm_smul, abs_of_nonneg (norm_nonneg u)]
        _ ≤ ENNReal.ofReal ‖u‖ * ENNReal.ofReal K := by gcongr
        _ = ENNReal.ofReal (K * ‖u‖) := by
            rw [mul_comm, ENNReal.ofReal_mul hK_pos.le]
    · rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun k ↦ ?_
      rw [hu_apply k, Real.norm_eq_abs]
      by_cases hkA : k ∈ A
      · simp only [hkA, ↓reduceIte]
        have hproj_eq : CombSpace.projCLM ℱ (Finset.Ico (m k) (m (k + 1)) : Set ℕ)
            (∑ r ∈ A, a r • x r) = a k • x k := by
          ext j
          rw [CombSpace.coe_projCLM]
          by_cases hj : j ∈ (Finset.Ico (m k) (m (k + 1)) : Set ℕ)
          · rw [coordProj_apply_of_mem hj, CombSpace.sum_apply, Finset.sum_eq_single k]
            · intro r _ hrk
              rw [CombSpace.smul_apply, hx.apply_eq_zero_of_notMem fun hjr ↦ ?_, mul_zero]
              have hm := hx.strictMono
              rcases lt_trichotomy r k with hlt | heq | hgt
              · have := (Finset.mem_Ico.mp hjr).2
                have := (Finset.mem_Ico.mp (Finset.mem_coe.mp hj)).1
                have := hm.monotone (by omega : r + 1 ≤ k); omega
              · exact hrk heq
              · have := (Finset.mem_Ico.mp hjr).1
                have := (Finset.mem_Ico.mp (Finset.mem_coe.mp hj)).2
                have := hm.monotone (by omega : k + 1 ≤ r); omega
            · intro hk'; exact absurd hkA hk'
          · rw [coordProj_apply_of_notMem hj, CombSpace.smul_apply,
              hx.apply_eq_zero_of_notMem (Finset.mem_coe.not.mp hj), mul_zero]
        have hle := CombSpace.norm_projCLM_apply_le ℱ (Finset.Ico (m k) (m (k + 1)) : Set ℕ)
          (∑ r ∈ A, a r • x r)
        rwa [hproj_eq, norm_smul, Real.norm_eq_abs, hx.2.1 k, mul_one] at hle
      · simp [hkA]
  have _ : CompleteSpace (Submodule.span ℝ (Set.range x)).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact (NormedSpace.ContainsCopy.of_continuousLinearEquiv hequiv.equiv.symm).trans
    ⟨(Submodule.span ℝ (Set.range x)).topologicalClosure.subtypeL, 1, zero_lt_one, fun _ ↦ by simp⟩

/-- **Opening equivalence of Section 3.B (`ZOO-fin.tex:370–371`, `BNF20` Theorem 5.4)**: for
$\mathcal{F} \in \mathrm{FHC}$, the following are equivalent:
1. $X_{\mathcal{F}}$ does not contain a copy of $c_0$;
2. the canonical basis $(e_n)$ of $X_{\mathcal{F}}$ is boundedly complete;
3. $\mathrm{EXH}(\mathcal{F}) = \mathrm{FIN}(\mathcal{F})$. -/
theorem tfae_no_zeroAtInfty_boundedlyComplete_exh_eq_fin (ℱ : Set (Set ℕ)) [IsFHC ℱ] :
    List.TFAE
      [¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace ℱ),
       (CombSpace.basis ℱ).toSchauderBasis.IsBoundedlyComplete,
       {x : ℕ → ℝ | IsExhMem ℱ x} = {x : ℕ → ℝ | IsFinMem ℱ x}] := by
  tfae_have 1 → 2 := fun hno ↦ by
    by_contra hnbc
    obtain ⟨M, _, ⟨e⟩⟩ :=
      (CombSpace.basis ℱ).exists_closed_equiv_zeroAtInfty_of_not_isBoundedlyComplete hnbc
    exact hno ((NormedSpace.ContainsCopy.of_continuousLinearEquiv e.symm).trans
      ⟨M.subtypeL, 1, zero_lt_one, fun _ ↦ by simp⟩)
  tfae_have 2 → 3 := fun hbc ↦ by
    refine Subset.antisymm (fun _ hx ↦ hx.isFinMem) fun x hx ↦ ?_
    have hbdd : BddAbove (Set.range fun n : ℕ ↦
        ‖∑ i ∈ Finset.range n, x i • (CombSpace.basis ℱ).toSchauderBasis i‖) := by
      refine ⟨(combENorm ℱ x).toReal, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [CombSpace.norm_le_iff ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (isFinMem_iff.mp hx).ne]
      refine combENorm_mono_pointwise ℱ fun j ↦ ?_
      have heq : (∑ i ∈ Finset.range n, x i • (CombSpace.basis ℱ).toSchauderBasis i) j =
          if j ∈ Finset.range n then x j else 0 := by
        simp only [UnconditionalSchauderBasis.coe_toSchauderBasis, CombSpace.basis_apply,
          CombSpace.sum_apply, CombSpace.smul_apply]
        by_cases hj : j ∈ Finset.range n
        · simp only [hj, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [CombSpace.basisVec_apply_of_ne ℱ hij.symm]
          · intro hj'; exact absurd hj hj'
        · simp only [hj, ↓reduceIte]
          exact Finset.sum_eq_zero fun i hi ↦ by
            have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
            simp [CombSpace.basisVec_apply_of_ne ℱ hij]
      rw [heq]
      by_cases hj : j ∈ Finset.range n <;> simp [hj]
    obtain ⟨y, hy⟩ := (CombSpace.basis ℱ).toSchauderBasis.isBoundedlyComplete_iff.mp hbc x hbdd
    have hy_eq : (y : ℕ → ℝ) = x := funext fun i ↦ by
      have hi := hy i
      rwa [UnconditionalSchauderBasis.toSchauderBasis_coord, CombSpace.basis_coord,
        CombSpace.coordCLM_apply] at hi
    exact hy_eq ▸ y.exh_mem'
  tfae_have 3 → 1 := fun heq hcopy ↦ by
    obtain ⟨m, y, _, hm_lt, hy_norm, hy_proj, _, hbdd, _⟩ :=
      (CombSpace.basis ℱ).exists_normalized_block_equiv_zeroAtInfty_of_containsCopy hcopy
    have hy_blk : IsNormBlockSeq ℱ y m := ⟨hm_lt, hy_norm, fun k ↦ by
      rw [← CombSpace.proj_basis_eq_projCLM]; exact hy_proj k⟩
    have hfin : IsFinMem ℱ (formalBlockSum y) :=
      (bddAbove_norm_sum_iff_isFinMem_formalBlockSum hy_blk).mp
        (let ⟨K, hK⟩ := hbdd; ⟨K, by rintro _ ⟨N, rfl⟩; exact hK N⟩)
    have hexh : IsExhMem ℱ (formalBlockSum y) := by
      change formalBlockSum y ∈ {x : ℕ → ℝ | IsExhMem ℱ x}
      rwa [heq]
    exact not_isExhMem_formalBlockSum hy_blk hexh
  tfae_finish

/-- **Supremum-series norm identity for $s(\overline{x})$ (`ZOO-fin.tex:385–386`)**: for any
$\mathcal{F}$-supported normalized block basic sequence $\overline{x}$ and any family
$\mathcal{H}$ with $\mathcal{F} \subseteq \mathcal{H} \subseteq \overline{\mathcal{F}}$,
$\|s(\overline{x})\|_{\mathcal{F}} =
\sup_{H \in \mathcal{H}} \sum_{n=0}^\infty \|P_H(x_n)\|_{\mathcal{F}}$. -/
theorem combENorm_formalBlockSum_eq_iSup_tsum {ℱ ℋ : Set (Set ℕ)} [IsFHC ℱ]
    (hℱℋ : ℱ ⊆ ℋ) (hℋcl : ℋ ⊆ cantorClosure ℱ)
    {x : ℕ → CombSpace ℱ} {m : ℕ → ℕ} (hx : IsFSuppNormBlockSeq ℱ x m) :
    combENorm ℱ (formalBlockSum x) =
      ⨆ H ∈ ℋ, ∑' n : ℕ, ENNReal.ofReal ‖CombSpace.projCLM ℱ H (x n)‖ := by
  classical
  have hm := hx.1.strictMono
  have hproj_H (H : Set ℕ) (hH : H ∈ cantorClosure ℱ) :
      ∑' n : ℕ, ENNReal.ofReal ‖CombSpace.projCLM ℱ H (x n)‖ =
        ∑' k : H, ENNReal.ofReal |formalBlockSum x k.1| := by
    have hterm_eq (n : ℕ) : ENNReal.ofReal ‖CombSpace.projCLM ℱ H (x n)‖ =
        ∑' k : H,
          ENNReal.ofReal (if k.1 ∈ Finset.Ico (m n) (m (n + 1)) then |x n k.1| else 0) := by
      rw [norm_projCLM_eq_sum_of_support_mem (hx.2 n) H,
        ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) j)]
      let T : Finset H := (IsFHC.finite (hx.2 n)).toFinset.subtype (· ∈ H)
      rw [tsum_eq_sum (s := T) fun z hz ↦ by
        rw [Finset.mem_subtype] at hz
        have hx0 : x n z.1 = 0 := not_not.mp fun hne ↦ hz ((Finite.mem_toFinset _).mpr hne)
        simp [hx0]]
      let S_H := (IsFHC.finite (hx.2 n)).toFinset.filter (· ∈ H)
      have hsum_SH :
          ∑ j ∈ (IsFHC.finite (hx.2 n)).toFinset, ENNReal.ofReal (H.indicator (fun i ↦ |x n i|) j) =
          ∑ j ∈ S_H,
            ENNReal.ofReal (if j ∈ Finset.Ico (m n) (m (n + 1)) then |x n j| else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_ne : x n j ≠ 0 := (Finite.mem_toFinset _).mp hj
        have hjI : j ∈ Finset.Ico (m n) (m (n + 1)) := by
          by_contra hnot; exact hj_ne (hx.1.apply_eq_zero_of_notMem hnot)
        by_cases hjH : j ∈ H <;> simp [hjH, hjI]
      rw [hsum_SH]
      exact (Finset.sum_nbij (fun z : H ↦ z.1)
        (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hz, z.2⟩)
        (fun a _ b _ hab ↦ Subtype.ext hab)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩,
          Finset.mem_subtype.mpr (Finset.mem_filter.mp hj).1, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    simp_rw [hterm_eq]
    rw [tsum_comm]
    refine tsum_congr fun k ↦ ?_
    by_cases hex : ∃ n, k.1 ∈ Finset.Ico (m n) (m (n + 1))
    · obtain ⟨n, hkn⟩ := hex
      rw [hx.1.formalBlockSum_apply_of_mem hkn, tsum_eq_single n]
      · simp [hkn]
      · intro r hr
        have hnot : k.1 ∉ Finset.Ico (m r) (m (r + 1)) := fun hkr ↦ by
          rcases lt_trichotomy r n with hlt | heq | hgt
          · have := (Finset.mem_Ico.mp hkr).2; have := (Finset.mem_Ico.mp hkn).1
            have := hm.monotone (by omega : r + 1 ≤ n); omega
          · exact hr heq
          · have := (Finset.mem_Ico.mp hkr).1; have := (Finset.mem_Ico.mp hkn).2
            have := hm.monotone (by omega : n + 1 ≤ r); omega
        simp [hnot]
    · push Not at hex
      rw [hx.1.formalBlockSum_apply_of_notMem_iUnion hex, abs_zero, ENNReal.ofReal_zero]
      have h0 (n : ℕ) :
          ENNReal.ofReal (if k.1 ∈ Finset.Ico (m n) (m (n + 1)) then |x n k.1| else 0) = 0 := by
        simp [hex n]
      simp_rw [h0, tsum_zero]
  have h_eq_cl : combENorm ℱ (formalBlockSum x) = combENorm (cantorClosure ℱ) (formalBlockSum x) :=
    (combENorm_cantorClosure ℱ (formalBlockSum x)).symm
  refine le_antisymm ?_ ?_
  · calc combENorm ℱ (formalBlockSum x)
        = ⨆ H ∈ ℱ, ∑' k : H, ENNReal.ofReal |formalBlockSum x k.1| := combENorm_def _ _
      _ ≤ ⨆ H ∈ ℋ, ∑' k : H, ENNReal.ofReal |formalBlockSum x k.1| :=
          iSup₂_le fun H hH ↦
            le_iSup₂ (f := fun (H : Set ℕ) _ ↦ ∑' k : H, ENNReal.ofReal |formalBlockSum x k.1|)
              H (hℱℋ hH)
      _ = ⨆ H ∈ ℋ, ∑' n : ℕ, ENNReal.ofReal ‖CombSpace.projCLM ℱ H (x n)‖ :=
          iSup_congr fun H ↦ iSup_congr fun hH ↦ (hproj_H H (hℋcl hH)).symm
  · refine iSup₂_le fun H hH ↦ ?_
    rw [hproj_H H (hℋcl hH), h_eq_cl, combENorm_def]
    exact le_iSup₂ (f := fun (C : Set ℕ) _ ↦ ∑' k : C, ENNReal.ofReal |formalBlockSum x k.1|)
      H (hℋcl hH)

/-- **Property $(\neg c_0)$ (`ZOO-fin.tex:390`)**: for every $\mathcal{F}$-supported normalized
block basic sequence $(x_n)$ in $X_{\mathcal{F}}$,
$\sup_{A \in \overline{\mathcal{F}}} \sum_{n=0}^\infty \|P_A(x_n)\|_{\mathcal{F}} = \infty$. -/
def HasNoC0Property (ℱ : Set (Set ℕ)) [IsCover ℱ] : Prop :=
  ∀ (x : ℕ → CombSpace ℱ) (m : ℕ → ℕ), IsFSuppNormBlockSeq ℱ x m →
    ⨆ A ∈ cantorClosure ℱ, ∑' n : ℕ, ENNReal.ofReal ‖CombSpace.projCLM ℱ A (x n)‖ = ⊤

theorem hasNoC0Property_def (ℱ : Set (Set ℕ)) [IsCover ℱ] :
    HasNoC0Property ℱ = (∀ (x : ℕ → CombSpace ℱ) (m : ℕ → ℕ), IsFSuppNormBlockSeq ℱ x m →
      ⨆ A ∈ cantorClosure ℱ, ∑' n : ℕ, ENNReal.ofReal ‖CombSpace.projCLM ℱ A (x n)‖ = ⊤) := by rfl

/-- **Characterization of lack of copies of $c_0$ (`ZOO-fin.tex:389–390`)**: $X_{\mathcal{F}}$
contains no isomorphic copy of $c_0$ if and only if $\mathcal{F}$ satisfies $(\neg c_0)$. -/
theorem not_containsCopy_zeroAtInfty_iff_hasNoC0Property (ℱ : Set (Set ℕ)) [IsFHC ℱ] :
    ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace ℱ) ↔ HasNoC0Property ℱ := by
  refine ⟨fun hno x m hx ↦ ?_, fun hnc0 hcopy ↦ ?_⟩
  · rw [← combENorm_formalBlockSum_eq_iSup_tsum (subset_cantorClosure ℱ) Subset.rfl hx]
    by_contra hne_top
    exact hno (containsCopy_zeroAtInfty_of_isFinMem_formalBlockSum hx.1
      (isFinMem_iff.mpr (lt_top_iff_ne_top.mpr hne_top)))
  · obtain ⟨m, y, _, hm_lt, hy_norm, hy_proj, _, hbdd, _⟩ :=
      (CombSpace.basis ℱ).exists_normalized_block_equiv_zeroAtInfty_of_containsCopy hcopy
    have hy_supp : ∀ k, CombSpace.projCLM ℱ (Finset.Ico (m k) (m (k + 1)) : Set ℕ) (y k) = y k :=
      fun k ↦ by rw [← CombSpace.proj_basis_eq_projCLM]; exact hy_proj k
    have hy_blk : IsNormBlockSeq ℱ y m := ⟨hm_lt, hy_norm, hy_supp⟩
    choose F hF_sub hF_mem hF_norm hF_supp using fun k ↦
      exists_fSupp_proj_of_norm_block (hy_norm k) (hy_supp k)
    let z : ℕ → CombSpace ℱ := fun k ↦ CombSpace.projCLM ℱ (F k : Set ℕ) (y k)
    have hz_blk : IsFSuppNormBlockSeq ℱ z m := by
      refine ⟨⟨hm_lt, hF_norm, fun k ↦ ?_⟩, hF_supp⟩
      ext j
      rw [CombSpace.coe_projCLM]
      by_cases hj : j ∈ (Finset.Ico (m k) (m (k + 1)) : Set ℕ)
      · exact coordProj_apply_of_mem hj
      · rw [coordProj_apply_of_notMem hj]
        have hjF : j ∉ (F k : Set ℕ) := fun h ↦ hj (Finset.mem_coe.mpr (hF_sub k h))
        dsimp only [z]
        rw [CombSpace.coe_projCLM, coordProj_apply_of_notMem hjF]
    have hy_fin : IsFinMem ℱ (formalBlockSum y) :=
      (bddAbove_norm_sum_iff_isFinMem_formalBlockSum hy_blk).mp
        (let ⟨K, hK⟩ := hbdd; ⟨K, by rintro _ ⟨N, rfl⟩; exact hK N⟩)
    have hz_le_y : combENorm ℱ (formalBlockSum z) ≤ combENorm ℱ (formalBlockSum y) := by
      refine combENorm_mono_pointwise ℱ fun j ↦ ?_
      by_cases hex : ∃ k, j ∈ Finset.Ico (m k) (m (k + 1))
      · obtain ⟨k, hjk⟩ := hex
        rw [hz_blk.1.formalBlockSum_apply_of_mem hjk, hy_blk.formalBlockSum_apply_of_mem hjk]
        dsimp only [z]
        rw [CombSpace.coe_projCLM]
        exact abs_coordProj_le (F k : Set ℕ) (y k) j
      · push Not at hex
        rw [hz_blk.1.formalBlockSum_apply_of_notMem_iUnion hex,
          hy_blk.formalBlockSum_apply_of_notMem_iUnion hex]
    have hz_lt_top : combENorm ℱ (formalBlockSum z) < ⊤ :=
      hz_le_y.trans_lt (isFinMem_iff.mp hy_fin)
    rw [combENorm_formalBlockSum_eq_iSup_tsum (subset_cantorClosure ℱ) Subset.rfl hz_blk,
      hnc0 z m hz_blk] at hz_lt_top
    exact lt_irrefl ⊤ hz_lt_top

/-- **Uniform no-$c_0$ property $(U_{\neg c_0})$ (`ZOO-fin.tex:394`)**: for every pairwise disjoint
sequence $(F_n)$ in $\mathcal{F} \setminus \{\emptyset\}$,
$\sup_{A \in \overline{\mathcal{F}}} \sum_{n=0}^\infty |A \cap F_n| / |F_n| = \infty$. -/
def HasUniformNoC0 (ℱ : Set (Set ℕ)) : Prop :=
  ∀ F : ℕ → Set ℕ, Pairwise (Disjoint on F) → (∀ n, F n ∈ ℱ ∧ F n ≠ ∅) →
    ⨆ A ∈ cantorClosure ℱ,
      ∑' n : ℕ, ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ)) = ⊤

theorem hasUniformNoC0_def (ℱ : Set (Set ℕ)) :
    HasUniformNoC0 ℱ = (∀ F : ℕ → Set ℕ, Pairwise (Disjoint on F) → (∀ n, F n ∈ ℱ ∧ F n ≠ ∅) →
      ⨆ A ∈ cantorClosure ℱ,
        ∑' n : ℕ, ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ)) = ⊤) := by rfl

/-- **Diagram implication $\ell_1\text{-saturated} \Rightarrow (\neg c_0)$ (`ZOO-fin.tex:446`)**. -/
theorem HasNoC0Property.of_isSaturatedBy_lp_one {ℱ : Set (Set ℕ)} [IsFHC ℱ]
    (hsat : NormedSpace.IsSaturatedBy ℝ ℓ^1(ℕ, ℝ) (CombSpace ℱ)) : HasNoC0Property ℱ :=
  (not_containsCopy_zeroAtInfty_iff_hasNoC0Property ℱ).mp
    hsat.not_containsCopy_of_lp_one_zeroAtInfty

/-- **Diagram implication $(\neg c_0) \Rightarrow (U_{\neg c_0})$ (`ZOO-fin.tex:393–394`)**. -/
theorem HasNoC0Property.hasUniformNoC0 {ℱ : Set (Set ℕ)} [IsFHC ℱ] (hnc0 : HasNoC0Property ℱ) :
    HasUniformNoC0 ℱ := by
  intro F hdisj hF
  obtain ⟨φ, m, x, hφ_mono, hx, hproj⟩ := exists_uniform_block_subseq hdisj hF
  have htop := hnc0 x m hx
  refine top_unique (htop ▸ iSup₂_mono fun A _ ↦ ?_)
  let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ))
  calc ∑' k : ℕ, ENNReal.ofReal ‖CombSpace.projCLM ℱ A (x k)‖
      = ∑' k : ℕ, g (φ k) := tsum_congr fun k ↦ by rw [hproj A k]
    _ ≤ ∑' n : ℕ, g n := tsum_comp_le_tsum_of_injective hφ_mono.injective g

/-- **Diagram implication $(U_S) \Rightarrow (U_{\neg c_0})$ (`ZOO-fin.tex:448`)**. -/
theorem HasUniformSchur.hasUniformNoC0 {ℱ : Set (Set ℕ)} (hU : HasUniformSchur ℱ) :
    HasUniformNoC0 ℱ := by
  intro F hdisj hF
  obtain ⟨A, hA_cl, δ, hδ, hfreq⟩ := (hasUniformSchur_iff_frequently ℱ).mp hU F hdisj hF
  have hex_ge : ∀ N : ℕ, ∃ n ≥ N, δ ≤ ((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ) :=
    Filter.frequently_atTop.mp hfreq
  let ψ : ℕ → ℕ := fun k ↦
    Nat.rec (hex_ge 0).choose (fun _ prev ↦ (hex_ge (prev + 1)).choose) k
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    (hex_ge (ψ k + 1)).choose_spec.1
  have hψ_ge : ∀ k, δ ≤ ((A ∩ F (ψ k)).ncard : ℝ) / ((F (ψ k)).ncard : ℝ) := fun k ↦ by
    cases k with
    | zero => exact (hex_ge 0).choose_spec.2
    | succ k => exact (hex_ge (ψ k + 1)).choose_spec.2
  let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ))
  have htsum_top : ∑' n : ℕ, g n = ⊤ := by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞)
        = ∑' _ : ℕ, ENNReal.ofReal δ :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hδ).ne').symm
      _ ≤ ∑' k : ℕ, g (ψ k) := tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hψ_ge k)
      _ ≤ ∑' n : ℕ, g n := tsum_comp_le_tsum_of_injective hψ_mono.injective g
  exact top_unique (htsum_top ▸ le_iSup₂
    (f := fun (B : Set ℕ) _ ↦
      ∑' n : ℕ, ENNReal.ofReal (((B ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ))) A hA_cl)

end NoC0Characterization

end Papers.arxiv_2404_01733
