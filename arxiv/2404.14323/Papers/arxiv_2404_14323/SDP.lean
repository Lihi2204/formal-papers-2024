module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiping Liu, Chengkai Zhu, Hua-Lei Yin, Xin
   Wang, "Quantum Coherence and Distinguishability as Complementary Resources: A
   Resource-Theoretic Perspective from Wave-Particle Duality", arXiv:2404.14323 (v4),
   https://arxiv.org/abs/2404.14323, DOI: https://doi.org/10.1103/PhysRevA.111.062215. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14323.Robustness

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Strong Semidefinite Programming Duality and Multiplicativity of $C_R$

Formalization of primal attainment, strong semidefinite programming duality, coherence-witness
characterization, and tensor-product multiplicativity for the robustness of coherence $C_R(\rho)$:

1. **Primal attainment**: `robustnessOfCoherence ρ ∈ robustnessFeasibleSet ρ` for every density
   matrix `ρ`, proved by compactness of the finite-dimensional state space.
2. **Strong SDP duality**:
   $$1 + C_R(\rho) = \sup \{ \mathrm{Re}\,\mathrm{Tr}(\rho S) \mid S \ge 0,\ S_{ii} = 1 \;\forall i
   \},$$
   proved via geometric Hahn–Banach separation between the compact affine image of incoherent
   states and the closed positive-semidefinite cone.
3. **Coherence-witness SDP**:
   $$C_R(\rho) = \sup \{ \mathrm{Re}\,\mathrm{Tr}(W \rho) \mid W^\dagger = W,\ \Delta(W) \le 0,\
   W \ge -I \}.$$
4. **Multiplicativity under tensor products**:
   $$1 + C_R(\rho_1 \otimes \rho_2) = (1 + C_R(\rho_1))(1 + C_R(\rho_2)).$$

## Main declarations

- `Papers.arxiv_2404_14323.robustnessOfCoherence_mem_robustnessFeasibleSet`
- `Papers.arxiv_2404_14323.one_add_robustnessOfCoherence_eq_sSup_dual`
- `Papers.arxiv_2404_14323.robustnessOfCoherence_eq_sSup_witness`
- `Papers.arxiv_2404_14323.one_add_robustnessOfCoherence_kronecker`

## Source correspondence

- `Main.tex` (`arXiv:2404.14323v4`), Appendix B
  (`\label{appendix: QRT_coherence}`, Definition 2, lines 637–664).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

namespace Papers.arxiv_2404_14323

/-! ### 1. Compactness of density matrices and primal attainment -/

section PrimalAttainment

private theorem continuous_entry {n : Type*} (i j : n) :
    Continuous fun M : CStarMatrix n n ℂ ↦ M i j :=
  show Continuous fun M : Matrix n n ℂ ↦ M i j from (continuous_apply j).comp (continuous_apply i)

private theorem continuous_ofMatrix {n : Type*} :
    Continuous (CStarMatrix.ofMatrix : (n → n → ℂ) → CStarMatrix n n ℂ) :=
  show Continuous (id : (n → n → ℂ) → Matrix n n ℂ) from continuous_id

private theorem continuous_finset_sum_cstar {ι : Type*} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [AddCommMonoid Y] [ContinuousAdd Y]
    (s : Finset ι) {f : ι → X → Y} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_trace_cstar {n : Type*} [Fintype n] :
    Continuous (CStarMatrix.trace : CStarMatrix n n ℂ → ℂ) := by
  have heq : (CStarMatrix.trace : CStarMatrix n n ℂ → ℂ) = fun M ↦ ∑ i : n, M i i := by
    ext M
    rw [CStarMatrix.trace_def, Matrix.trace]
    rfl
  rw [heq]
  exact continuous_finset_sum_cstar _ fun i _ ↦ continuous_entry i i

private theorem isClosed_nonneg_cstar {n : Type*} [Fintype n] :
    IsClosed { M : CStarMatrix n n ℂ | 0 ≤ M } := by
  have heq : { M : CStarMatrix n n ℂ | 0 ≤ M } =
      ⋂ x : n → ℂ, { M : CStarMatrix n n ℂ |
        0 ≤ (∑ i : n, ∑ j : n, star (x i) * M i j * x j).re ∧
        0 = (∑ i : n, ∑ j : n, star (x i) * M i j * x j).im } := by
    ext M
    simp only [Set.mem_iInter, CStarMatrix.nonneg_iff_forall_sum_nonneg, Complex.nonneg_iff]
    rfl
  rw [heq]
  refine isClosed_iInter fun x ↦ ?_
  have hq : Continuous fun M : CStarMatrix n n ℂ ↦
      ∑ i : n, ∑ j : n, star (x i) * M i j * x j :=
    continuous_finset_sum_cstar _ fun i _ ↦ continuous_finset_sum_cstar _ fun j _ ↦
      ((continuous_const.mul (continuous_entry i j)).mul continuous_const)
  exact (isClosed_Ici.preimage (Complex.continuous_re.comp hq)).inter
    (isClosed_eq continuous_const (Complex.continuous_im.comp hq))

private theorem isClosed_isDensityMatrix {n : Type*} [Fintype n] :
    IsClosed { τ : CStarMatrix n n ℂ | CStarMatrix.IsDensityMatrix τ } := by
  have heq : { τ : CStarMatrix n n ℂ | CStarMatrix.IsDensityMatrix τ } =
      { τ : CStarMatrix n n ℂ | 0 ≤ τ } ∩
      { τ : CStarMatrix n n ℂ | CStarMatrix.trace τ = 1 } := by
    ext τ
    exact CStarMatrix.isDensityMatrix_iff τ
  rw [heq]
  exact isClosed_nonneg_cstar.inter (isClosed_eq continuous_trace_cstar continuous_const)

private theorem isCompact_isDensityMatrix {n : Type*} [Fintype n] :
    IsCompact { τ : CStarMatrix n n ℂ | CStarMatrix.IsDensityMatrix τ } := by
  let box : Set (n → n → ℂ) :=
    Set.univ.pi fun _ : n ↦ Set.univ.pi fun _ : n ↦ Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact (CStarMatrix.ofMatrix '' box) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_closedBall (0 : ℂ) 1).image continuous_ofMatrix
  refine IsCompact.of_isClosed_subset hbox isClosed_isDensityMatrix fun τ hτ ↦ ?_
  refine ⟨fun i j ↦ τ i j, fun i _ j _ ↦ ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle := norm_entry_le_re_trace_of_nonneg hτ.nonneg i j
  rw [hτ.trace_eq_one, Complex.one_re] at hle
  exact hle

private theorem isClosed_isIncoherentState {n : Type*} [Fintype n] [DecidableEq n] :
    IsClosed { σ : CStarMatrix n n ℂ | IsIncoherentState σ } := by
  have heq : { σ : CStarMatrix n n ℂ | IsIncoherentState σ } =
      { σ : CStarMatrix n n ℂ | CStarMatrix.IsDensityMatrix σ } ∩
      ⋂ (i : n) (j : n) (_ : i ≠ j), { σ : CStarMatrix n n ℂ | σ i j = 0 } := by
    ext σ
    change IsIncoherentState σ ↔
      CStarMatrix.IsDensityMatrix σ ∧
        σ ∈ ⋂ (i : n) (j : n) (_ : i ≠ j), { σ' : CStarMatrix n n ℂ | σ' i j = 0 }
    rw [isIncoherentState_iff_offDiag]
    simp only [Set.mem_iInter]
    rfl
  rw [heq]
  exact isClosed_isDensityMatrix.inter <|
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_entry i j) continuous_const

private theorem isCompact_isIncoherentState {n : Type*} [Fintype n] [DecidableEq n] :
    IsCompact { σ : CStarMatrix n n ℂ | IsIncoherentState σ } :=
  IsCompact.of_isClosed_subset isCompact_isDensityMatrix isClosed_isIncoherentState fun _ h ↦ h.1

/-- Primal attainment for the robustness of coherence: for every density matrix $\rho$, the infimum
defining $C_R(\rho)$ is attained by some noise density matrix $\tau$. -/
theorem robustnessOfCoherence_mem_robustnessFeasibleSet {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    robustnessOfCoherence ρ ∈ robustnessFeasibleSet ρ := by
  set s₀ : ℝ := robustnessOfCoherence ρ
  have hex (k : ℕ) : ∃ s ∈ robustnessFeasibleSet ρ, s < s₀ + 1 / ((k : ℝ) + 1) := by
    refine (csInf_lt_iff (robustnessFeasibleSet_bddBelow ρ)
      (robustnessFeasibleSet_nonempty hρ)).mp ?_
    rw [← robustnessOfCoherence_def]
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  choose s hs_mem hs_lt using hex
  choose τ hτ_dens hδ_inc using fun k ↦ (hs_mem k).2
  have hs_le (k : ℕ) : s₀ ≤ s k := robustnessOfCoherence_le_of_mem (hs_mem k)
  have hs_tendsto : Tendsto s atTop (𝓝 s₀) := by
    have hupper : Tendsto (fun k : ℕ ↦ s₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 s₀) := by
      have h := (tendsto_const_nhds (x := s₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hs_le
      fun k ↦ (hs_lt k).le
  obtain ⟨τ₀, hτ₀_dens, φ, hφ_mono, hτ_sub⟩ :=
    isCompact_isDensityMatrix.tendsto_subseq fun k ↦ hτ_dens k
  have hs_sub : Tendsto (s ∘ φ) atTop (𝓝 s₀) := hs_tendsto.comp hφ_mono.tendsto_atTop
  have hs₀_nonneg : 0 ≤ s₀ := robustnessOfCoherence_nonneg ρ
  have h1s₀_ne : 1 + s₀ ≠ 0 := by linarith
  have hinv_sub : Tendsto (fun k : ℕ ↦ (1 + s (φ k))⁻¹) atTop (𝓝 ((1 + s₀)⁻¹)) :=
    (tendsto_const_nhds.add hs_sub).inv₀ h1s₀_ne
  have hcomb_sub :
      Tendsto (fun k : ℕ ↦ ((1 + s (φ k))⁻¹ : ℝ) • (ρ + (s (φ k)) • τ (φ k))) atTop
        (𝓝 (((1 + s₀)⁻¹ : ℝ) • (ρ + s₀ • τ₀))) :=
    hinv_sub.smul (tendsto_const_nhds.add (hs_sub.smul hτ_sub))
  have hδ₀ : IsIncoherentState (((1 + s₀)⁻¹ : ℝ) • (ρ + s₀ • τ₀)) :=
    isClosed_isIncoherentState.mem_of_tendsto hcomb_sub (Eventually.of_forall fun k ↦ hδ_inc (φ k))
  exact ⟨hs₀_nonneg, τ₀, hτ₀_dens, hδ₀⟩

end PrimalAttainment

/-! ### 2. Strong semidefinite programming duality and coherence witnesses -/

section StrongDuality

private theorem convex_isIncoherentState {n : Type*} [Fintype n] [DecidableEq n] :
    Convex ℝ { σ : CStarMatrix n n ℂ | IsIncoherentState σ } := by
  intro σ₁ h₁ σ₂ h₂ a b ha hb hab
  have hsmul (r : ℝ) (Y : CStarMatrix n n ℂ) :
      dephasingChannel n (r • Y) = r • dephasingChannel n Y := by
    change dephasingChannel n ((r : ℂ) • Y) = (r : ℂ) • dephasingChannel n Y
    exact map_smul (dephasingChannel n) (r : ℂ) Y
  refine ⟨(CStarMatrix.isDensityMatrix_iff _).mpr
    ⟨add_nonneg (smul_nonneg ha h₁.1.nonneg) (smul_nonneg hb h₂.1.nonneg), ?_⟩, ?_⟩
  · rw [trace_add, trace_real_smul, trace_real_smul, h₁.1.trace_eq_one, h₂.1.trace_eq_one,
      mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  · rw [map_add, hsmul, hsmul, h₁.2, h₂.2]

private theorem exists_hermitian_repr_strongDual {n : Type*} [Fintype n]
    (f : StrongDual ℝ (CStarMatrix n n ℂ)) :
    ∃ S₀ : CStarMatrix n n ℂ, S₀.conjTranspose = S₀ ∧
      ∀ H : CStarMatrix n n ℂ, H.conjTranspose = H →
        f H = (CStarMatrix.trace (H * S₀)).re := by
  classical
  let A : CStarMatrix n n ℂ :=
    CStarMatrix.ofMatrix fun i j ↦
      (f (CStarMatrix.stdBasis j i) : ℂ) -
        Complex.I * (f (Complex.I • CStarMatrix.stdBasis j i) : ℂ)
  have hfA (M : CStarMatrix n n ℂ) : f M = (CStarMatrix.trace (M * A)).re := by
    have hbasis (i j : n) (z : ℂ) :
        z • CStarMatrix.stdBasis i j =
          (z.re : ℝ) • CStarMatrix.stdBasis i j +
            (z.im : ℝ) • (Complex.I • CStarMatrix.stdBasis i j) := by
      ext a b
      simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, Complex.real_smul, smul_eq_mul]
      conv_lhs => rw [← Complex.re_add_im z]
      ring
    conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis M]
    rw [map_sum]
    have htr : (CStarMatrix.trace (M * A)).re =
        ∑ i : n, ∑ j : n, (M i j * A j i).re := by
      rw [CStarMatrix.trace_def, Matrix.trace]
      simp only [CStarMatrix.ofMatrix_symm_apply, Matrix.diag_apply, CStarMatrix.mul_apply,
        Complex.re_sum]
    rw [htr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbasis i j (M i j), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hAji : A j i = (f (CStarMatrix.stdBasis i j) : ℂ) -
        Complex.I * (f (Complex.I • CStarMatrix.stdBasis i j) : ℂ) := rfl
    rw [hAji]
    simp [Complex.mul_re]
  let S₀ : CStarMatrix n n ℂ := (1 / 2 : ℝ) • (A + A.conjTranspose)
  have hS₀_herm : S₀.conjTranspose = S₀ := by
    ext i j
    simp only [S₀, CStarMatrix.conjTranspose_apply, CStarMatrix.smul_apply, CStarMatrix.add_apply,
      Complex.real_smul, star_add, star_mul', star_star]
    have h12 : star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [h12, add_comm (A i j)]
  refine ⟨S₀, hS₀_herm, fun H hH ↦ ?_⟩
  have hHA_conj : H * A.conjTranspose = (A * H).conjTranspose := by
    ext i j
    simp only [CStarMatrix.conjTranspose_apply, CStarMatrix.mul_apply, star_sum, star_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hHki : star (H k i) = H i k := by
      rw [← CStarMatrix.conjTranspose_apply, hH]
    rw [hHki]
  have htr_conj : (CStarMatrix.trace (H * A.conjTranspose)).re = f H := by
    rw [hHA_conj, CStarMatrix.trace_conjTranspose, Complex.star_def, Complex.conj_re,
      CStarMatrix.trace_mul_comm, ← hfA H]
  have hexp : H * S₀ = (1 / 2 : ℝ) • (H * A + H * A.conjTranspose) := by
    dsimp [S₀]
    rw [mul_smul_comm, mul_add]
  rw [hexp, trace_real_smul, trace_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_re, ← hfA H, htr_conj]
  ring

/-- Strong semidefinite programming duality for the robustness of coherence: for every density
matrix $\rho$,
$$1 + C_R(\rho) = \sup \{ \mathrm{Re}\,\mathrm{Tr}(\rho S) \mid S \ge 0,\ S_{ii} = 1 \;\forall i
\}.$$ -/
theorem one_add_robustnessOfCoherence_eq_sSup_dual {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    1 + robustnessOfCoherence ρ =
      sSup { r : ℝ | ∃ S : CStarMatrix n n ℂ,
        0 ≤ S ∧ (∀ i : n, S i i = 1) ∧ r = (CStarMatrix.trace (ρ * S)).re } := by
  set D : Set ℝ := { r : ℝ | ∃ S : CStarMatrix n n ℂ,
    0 ≤ S ∧ (∀ i : n, S i i = 1) ∧ r = (CStarMatrix.trace (ρ * S)).re }
  have h1_nonneg : (0 : CStarMatrix n n ℂ) ≤ 1 :=
    CStarMatrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one
  have h1_mem : (1 : ℝ) ∈ D := by
    refine ⟨1, h1_nonneg, fun i ↦ by simp, ?_⟩
    rw [mul_one, hρ.trace_eq_one, Complex.one_re]
  have hD_ne : D.Nonempty := ⟨1, h1_mem⟩
  have hD_upper : ∀ r ∈ D, r ≤ 1 + robustnessOfCoherence ρ := by
    rintro r ⟨S, hS, hdiag, rfl⟩
    exact le_one_add_robustnessOfCoherence_of_posSemidef hρ hS hdiag
  have hD_bdd : BddAbove D := ⟨1 + robustnessOfCoherence ρ, hD_upper⟩
  refine le_antisymm ?_ (csSup_le hD_ne hD_upper)
  by_contra! hlt
  set μ : ℝ := (sSup D + (1 + robustnessOfCoherence ρ)) / 2
  have hμ_gt_sup : sSup D < μ := by dsimp [μ]; linarith
  have hμ_lt : μ < 1 + robustnessOfCoherence ρ := by dsimp [μ]; linarith
  have h1_le_sup : (1 : ℝ) ≤ sSup D := le_csSup hD_bdd h1_mem
  have hμ_gt_one : 1 < μ := lt_of_le_of_lt h1_le_sup hμ_gt_sup
  have hμ_pos : 0 < μ := by linarith
  let g : CStarMatrix n n ℂ → CStarMatrix n n ℂ := fun σ ↦ μ • σ - ρ
  have hg_cont : Continuous g :=
    ((continuous_const (y := μ)).smul continuous_id).sub (continuous_const (y := ρ))
  let K : Set (CStarMatrix n n ℂ) := g '' { σ : CStarMatrix n n ℂ | IsIncoherentState σ }
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨σ₁, hσ₁, rfl⟩ _ ⟨σ₂, hσ₂, rfl⟩ a b ha hb hab
    refine ⟨a • σ₁ + b • σ₂, convex_isIncoherentState hσ₁ hσ₂ ha hb hab, ?_⟩
    dsimp [g]
    rw [smul_add, smul_sub, smul_sub, smul_comm μ a σ₁, smul_comm μ b σ₂]
    ext i j
    simp only [CStarMatrix.add_apply, CStarMatrix.sub_apply, CStarMatrix.smul_apply,
      Complex.real_smul]
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination ρ i j * hab_c
  have hK_comp : IsCompact K := isCompact_isIncoherentState.image hg_cont
  let C : Set (CStarMatrix n n ℂ) := { P : CStarMatrix n n ℂ | 0 ≤ P }
  have hC_conv : Convex ℝ C :=
    fun P₁ h₁ P₂ h₂ a b ha hb _ ↦
      show 0 ≤ a • P₁ + b • P₂ from add_nonneg (smul_nonneg ha h₁) (smul_nonneg hb h₂)
  have hdisj : Disjoint K C := by
    rw [Set.disjoint_left]
    rintro _ ⟨σ, hσ, rfl⟩ hP
    have hle : ρ ≤ μ • σ := sub_nonneg.mp hP
    have hPbdd : BddBelow { lam : ℝ | 0 ≤ lam ∧ ∃ σ' : CStarMatrix n n ℂ,
        IsIncoherentState σ' ∧ ρ ≤ lam • σ' } := ⟨0, fun _ h ↦ h.1⟩
    have hge : 1 + robustnessOfCoherence ρ ≤ μ := by
      rw [one_add_robustnessOfCoherence_eq_sInf hρ]
      exact csInf_le hPbdd ⟨hμ_pos.le, σ, hσ, hle⟩
    linarith
  have : LocallyConvexSpace ℝ (CStarMatrix n n ℂ) :=
    Topology.IsInducing.locallyConvexSpace
      (f := ({ toFun := fun M i j ↦ M i j
               map_add' := fun _ _ ↦ rfl
               map_smul' := fun _ _ ↦ rfl } : CStarMatrix n n ℂ →ₗ[ℝ] n → n → ℂ))
      ({ toFun := fun M i j ↦ M i j
         invFun := CStarMatrix.ofMatrix
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl
         continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_entry i j
         continuous_invFun := continuous_ofMatrix } :
        CStarMatrix n n ℂ ≃ₜ (n → n → ℂ)).isInducing
  obtain ⟨f, u, v, hfK, huv, hfC⟩ :=
    geometric_hahn_banach_compact_closed hK_conv hK_comp hC_conv isClosed_nonneg_cstar hdisj
  have hv_neg : v < 0 := by simpa using hfC 0 (show (0 : CStarMatrix n n ℂ) ≤ 0 from le_rfl)
  have hf_cone : ∀ P ∈ C, 0 ≤ f P := by
    intro P hP
    by_contra! hfP
    set t : ℝ := (-v + 1) / (-f P)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have htP : t • P ∈ C := show 0 ≤ t • P from smul_nonneg ht_pos.le hP
    have hvt := hfC (t • P) htP
    rw [map_smul, smul_eq_mul] at hvt
    have hmul : t * f P = v - 1 := by
      dsimp [t]
      have hne : f P ≠ 0 := hfP.ne
      field_simp [hne]
      ring
    linarith
  obtain ⟨S₀, hS₀_herm, hf_repr⟩ := exists_hermitian_repr_strongDual f
  have hS₀_nonneg : 0 ≤ S₀ := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro x
    have hpx_herm : (CStarMatrix.pureState x).conjTranspose = CStarMatrix.pureState x := by
      ext i j
      simp [CStarMatrix.conjTranspose_apply, CStarMatrix.pureState_apply, mul_comm]
    have htr_eq : CStarMatrix.trace (CStarMatrix.pureState x * S₀) =
        ∑ i : n, ∑ j : n, star (x i) * S₀ i j * x j := by
      rw [CStarMatrix.trace_def, Matrix.trace]
      simp only [CStarMatrix.ofMatrix_symm_apply, Matrix.diag_apply, CStarMatrix.mul_apply,
        CStarMatrix.pureState_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hstar_q : star (CStarMatrix.trace (CStarMatrix.pureState x * S₀)) =
        CStarMatrix.trace (CStarMatrix.pureState x * S₀) := by
      rw [← CStarMatrix.trace_conjTranspose]
      have hmul_conj : (CStarMatrix.pureState x * S₀).conjTranspose =
          S₀ * CStarMatrix.pureState x := by
        ext i j
        simp only [CStarMatrix.conjTranspose_apply, CStarMatrix.mul_apply, star_sum, star_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hS₀_ki : star (S₀ k i) = S₀ i k := by
          rw [← CStarMatrix.conjTranspose_apply, hS₀_herm]
        have hpx_jk : star (CStarMatrix.pureState x j k) = CStarMatrix.pureState x k j := by
          rw [← CStarMatrix.conjTranspose_apply, hpx_herm]
        rw [hS₀_ki, hpx_jk]
      rw [hmul_conj, CStarMatrix.trace_mul_comm]
    rw [← htr_eq, Complex.nonneg_iff]
    refine ⟨?_, (Complex.conj_eq_iff_im.mp hstar_q).symm⟩
    rw [← hf_repr _ hpx_herm]
    exact hf_cone _ (CStarMatrix.pureState_nonneg x)
  have hρ_herm : ρ.conjTranspose = ρ :=
    CStarMatrix.ofMatrix.symm.injective (CStarMatrix.nonneg_iff_posSemidef.mp hρ.nonneg).isHermitian
  have hdiag_lt (i : n) : μ * (S₀ i i).re < (CStarMatrix.trace (ρ * S₀)).re := by
    have hmem : g (CStarMatrix.stdBasis i i) ∈ K := ⟨_, isIncoherentState_stdBasis i, rfl⟩
    have hlt_u : f (μ • CStarMatrix.stdBasis i i - ρ) < u := hfK _ hmem
    have hstd_herm : (CStarMatrix.stdBasis i i).conjTranspose = CStarMatrix.stdBasis i i := by
      change star (CStarMatrix.stdBasis i i) = CStarMatrix.stdBasis i i
      simp
    rw [map_sub, map_smul, smul_eq_mul, hf_repr _ hstd_herm, hf_repr _ hρ_herm,
      CStarMatrix.trace_stdBasis_mul] at hlt_u
    linarith
  have : Nonempty n := hρ.nonempty
  set M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : n ↦ (S₀ i i).re
  obtain ⟨i₀, -, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : n ↦ (S₀ i i).re)
  have hM₀_nonneg : 0 ≤ M₀ := by
    dsimp only [M₀]
    rw [hi₀_eq]
    exact diag_re_nonneg_of_nonneg hS₀_nonneg i₀
  have hμM₀_lt : μ * M₀ < (CStarMatrix.trace (ρ * S₀)).re := by
    dsimp only [M₀]
    rw [hi₀_eq]
    exact hdiag_lt i₀
  have htr_pos : 0 < (CStarMatrix.trace (ρ * S₀)).re :=
    lt_of_le_of_lt (mul_nonneg hμ_pos.le hM₀_nonneg) hμM₀_lt
  have hM₀_ne : M₀ ≠ 0 := by
    intro hM₀_zero
    have htr_S₀ : CStarMatrix.trace S₀ = 0 := by
      rw [CStarMatrix.trace_def, Matrix.trace]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hre_le : (S₀ i i).re ≤ M₀ :=
        Finset.le_sup' (fun j : n ↦ (S₀ j j).re) (Finset.mem_univ i)
      have hre_zero : (S₀ i i).re = 0 :=
        le_antisymm (hre_le.trans hM₀_zero.le) (diag_re_nonneg_of_nonneg hS₀_nonneg i)
      exact Complex.ext hre_zero (diag_im_eq_zero_of_nonneg hS₀_nonneg i)
    have hS₀_zero : S₀ = 0 := eq_zero_of_nonneg_of_trace_eq_zero hS₀_nonneg htr_S₀
    simp [hS₀_zero] at htr_pos
  have hM₀_pos : 0 < M₀ := lt_of_le_of_ne hM₀_nonneg (Ne.symm hM₀_ne)
  let S₁ : CStarMatrix n n ℂ := M₀⁻¹ • S₀
  have hS₁_nonneg : 0 ≤ S₁ := smul_nonneg (inv_nonneg.mpr hM₀_pos.le) hS₀_nonneg
  have hS₁_diag_le (i : n) : (S₁ i i).re ≤ 1 := by
    have hle : (S₀ i i).re ≤ M₀ :=
      Finset.le_sup' (fun j : n ↦ (S₀ j j).re) (Finset.mem_univ i)
    simp only [S₁, CStarMatrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact (inv_mul_le_iff₀ hM₀_pos).mpr (by linarith)
  let D₁ : CStarMatrix n n ℂ := ∑ j : n, (1 - (S₁ j j).re) • CStarMatrix.stdBasis j j
  have hD₁_nonneg : 0 ≤ D₁ :=
    Finset.sum_nonneg fun j _ ↦
      smul_nonneg (sub_nonneg.mpr (hS₁_diag_le j)) (CStarMatrix.stdBasis_diag_nonneg j)
  let S : CStarMatrix n n ℂ := S₁ + D₁
  have hS_nonneg : 0 ≤ S := add_nonneg hS₁_nonneg hD₁_nonneg
  have hS_diag (i : n) : S i i = 1 := by
    simp only [S, D₁, CStarMatrix.add_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
      CStarMatrix.stdBasis_apply, Complex.real_smul]
    rw [Finset.sum_eq_single i]
    · simp only [and_self, ↓reduceIte, mul_one]
      have him := diag_im_eq_zero_of_nonneg hS₁_nonneg i
      exact Complex.ext (by simp) (by simp [him])
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hS_mem : (CStarMatrix.trace (ρ * S)).re ∈ D := ⟨S, hS_nonneg, hS_diag, rfl⟩
  have htr_D₁_nonneg : 0 ≤ (CStarMatrix.trace (ρ * D₁)).re :=
    (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg hρ.nonneg hD₁_nonneg)).1
  have htr_S₁ : (CStarMatrix.trace (ρ * S₁)).re = M₀⁻¹ * (CStarMatrix.trace (ρ * S₀)).re := by
    dsimp [S₁]
    rw [mul_smul_comm, trace_real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hμ_lt_S₁ : μ < (CStarMatrix.trace (ρ * S₁)).re := by
    rw [htr_S₁, lt_inv_mul_iff₀ hM₀_pos, mul_comm]
    exact hμM₀_lt
  have htr_S : (CStarMatrix.trace (ρ * S)).re =
      (CStarMatrix.trace (ρ * S₁)).re + (CStarMatrix.trace (ρ * D₁)).re := by
    dsimp [S]
    rw [mul_add, trace_add, Complex.add_re]
  have hle_sup : (CStarMatrix.trace (ρ * S)).re ≤ sSup D := le_csSup hD_bdd hS_mem
  linarith

/-- Coherence-witness semidefinite programming characterization of the robustness of coherence:
for every density matrix $\rho$,
$$C_R(\rho) = \sup \{ \mathrm{Re}\,\mathrm{Tr}(W \rho) \mid W^\dagger = W,\ \Delta(W) \le 0,\
W \ge -I \}.$$ -/
theorem robustnessOfCoherence_eq_sSup_witness {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    robustnessOfCoherence ρ =
      sSup { r : ℝ | ∃ W : CStarMatrix n n ℂ,
        W.conjTranspose = W ∧ dephasingChannel n W ≤ 0 ∧ -(1 : CStarMatrix n n ℂ) ≤ W ∧
        r = (CStarMatrix.trace (W * ρ)).re } := by
  set Wset : Set ℝ := { r : ℝ | ∃ W : CStarMatrix n n ℂ,
    W.conjTranspose = W ∧ dephasingChannel n W ≤ 0 ∧ -(1 : CStarMatrix n n ℂ) ≤ W ∧
    r = (CStarMatrix.trace (W * ρ)).re }
  have h1_nonneg : (0 : CStarMatrix n n ℂ) ≤ 1 :=
    CStarMatrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one
  have h0_mem : (0 : ℝ) ∈ Wset := by
    refine ⟨0, ?_, ?_, neg_nonpos.mpr h1_nonneg, by simp⟩
    · ext i j; simp
    · rw [map_zero]
  have hW_ne : Wset.Nonempty := ⟨0, h0_mem⟩
  have hW_upper : ∀ r ∈ Wset, r ≤ robustnessOfCoherence ρ := by
    rintro r ⟨W, -, hWdep, hWge, rfl⟩
    let S : CStarMatrix n n ℂ := (W + 1) + (-dephasingChannel n W)
    have hW1_nonneg : 0 ≤ W + 1 := by
      have h := add_le_add_right hWge 1
      simpa [add_comm] using h
    have hdep_nonneg : 0 ≤ -dephasingChannel n W := neg_nonneg.mpr hWdep
    have hS_nonneg : 0 ≤ S := add_nonneg hW1_nonneg hdep_nonneg
    have hS_diag (i : n) : S i i = 1 := by
      simp [S, dephasingChannel_apply]
    have hbound := le_one_add_robustnessOfCoherence_of_posSemidef hρ hS_nonneg hS_diag
    have htr_dep_nonneg : 0 ≤ (CStarMatrix.trace (ρ * (-dephasingChannel n W))).re :=
      (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg hρ.nonneg hdep_nonneg)).1
    have htr_S : (CStarMatrix.trace (ρ * S)).re =
        (CStarMatrix.trace (W * ρ)).re + 1 +
          (CStarMatrix.trace (ρ * (-dephasingChannel n W))).re := by
      dsimp [S]
      rw [mul_add, mul_add, mul_one, trace_add, trace_add, hρ.trace_eq_one,
        CStarMatrix.trace_mul_comm ρ W, Complex.add_re, Complex.add_re, Complex.one_re]
    linarith
  have hW_bdd : BddAbove Wset := ⟨robustnessOfCoherence ρ, hW_upper⟩
  refine le_antisymm ?_ (csSup_le hW_ne hW_upper)
  suffices h1 : 1 + robustnessOfCoherence ρ ≤ 1 + sSup Wset by linarith
  rw [one_add_robustnessOfCoherence_eq_sSup_dual hρ]
  have hD_ne : { r : ℝ | ∃ S : CStarMatrix n n ℂ,
      0 ≤ S ∧ (∀ i : n, S i i = 1) ∧ r = (CStarMatrix.trace (ρ * S)).re }.Nonempty := by
    refine ⟨1, 1, h1_nonneg, fun i ↦ by simp, ?_⟩
    rw [mul_one, hρ.trace_eq_one, Complex.one_re]
  refine csSup_le hD_ne ?_
  rintro r ⟨S, hS, hdiag, rfl⟩
  let W : CStarMatrix n n ℂ := S - 1
  have hS_herm : S.conjTranspose = S :=
    CStarMatrix.ofMatrix.symm.injective (CStarMatrix.nonneg_iff_posSemidef.mp hS).isHermitian
  have hW_herm : W.conjTranspose = W := by
    ext i j
    have hS_ij : star (S j i) = S i j := by
      rw [← CStarMatrix.conjTranspose_apply, hS_herm]
    by_cases hij : i = j
    · subst hij
      simp [W, CStarMatrix.conjTranspose_apply, hS_ij]
    · have hji : j ≠ i := Ne.symm hij
      simp [W, CStarMatrix.conjTranspose_apply, hij, hji, hS_ij]
  have hW_dep : dephasingChannel n W ≤ 0 := by
    have hzero : dephasingChannel n W = 0 := by
      ext i j
      rw [dephasingChannel_apply]
      by_cases hij : i = j
      · subst hij
        simp [W, hdiag i]
      · simp [hij]
    rw [hzero]
  have hW_ge : -(1 : CStarMatrix n n ℂ) ≤ W := by
    simpa [W] using sub_le_sub_right hS 1
  have htr_W : (CStarMatrix.trace (W * ρ)).re = (CStarMatrix.trace (ρ * S)).re - 1 := by
    rw [CStarMatrix.trace_mul_comm W ρ]
    dsimp [W]
    rw [mul_sub, mul_one, trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re]
  have hmem : (CStarMatrix.trace (ρ * S)).re - 1 ∈ Wset :=
    ⟨W, hW_herm, hW_dep, hW_ge, htr_W.symm⟩
  have hle := le_csSup hW_bdd hmem
  linarith

end StrongDuality

/-! ### 3. Multiplicativity under tensor products -/

section Multiplicativity

/-- Multiplicativity of $1 + C_R(\cdot)$ under Kronecker tensor products of quantum states:
for any two density matrices $\rho_1$ and $\rho_2$,
$$1 + C_R(\rho_1 \otimes \rho_2) = (1 + C_R(\rho_1))(1 + C_R(\rho_2)).$$ -/
theorem one_add_robustnessOfCoherence_kronecker {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {ρ₁ : CStarMatrix m m ℂ} {ρ₂ : CStarMatrix n n ℂ}
    (h₁ : CStarMatrix.IsDensityMatrix ρ₁) (h₂ : CStarMatrix.IsDensityMatrix ρ₂) :
    1 + robustnessOfCoherence
          (CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm ρ₁ ⊗ₖ CStarMatrix.ofMatrix.symm ρ₂)) =
      (1 + robustnessOfCoherence ρ₁) * (1 + robustnessOfCoherence ρ₂) := by
  let ρ₁₂ : CStarMatrix (m × n) (m × n) ℂ :=
    CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm ρ₁ ⊗ₖ CStarMatrix.ofMatrix.symm ρ₂)
  have h₁₂ : CStarMatrix.IsDensityMatrix ρ₁₂ := by
    rw [CStarMatrix.isDensityMatrix_iff, CStarMatrix.nonneg_iff_posSemidef,
      CStarMatrix.ofMatrix.symm_apply_apply, CStarMatrix.trace_ofMatrix, Matrix.trace_kronecker]
    exact ⟨(CStarMatrix.nonneg_iff_posSemidef.mp h₁.nonneg).kronecker
      (CStarMatrix.nonneg_iff_posSemidef.mp h₂.nonneg),
      by rw [← CStarMatrix.trace_def, ← CStarMatrix.trace_def, h₁.trace_eq_one, h₂.trace_eq_one,
        mul_one]⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨hs₁, τ₁, hτ₁, hσ₁⟩ := robustnessOfCoherence_mem_robustnessFeasibleSet h₁
    obtain ⟨hs₂, τ₂, hτ₂, hσ₂⟩ := robustnessOfCoherence_mem_robustnessFeasibleSet h₂
    set lam₁ : ℝ := 1 + robustnessOfCoherence ρ₁
    set lam₂ : ℝ := 1 + robustnessOfCoherence ρ₂
    set σ₁ : CStarMatrix m m ℂ := (lam₁⁻¹ : ℝ) • (ρ₁ + robustnessOfCoherence ρ₁ • τ₁)
    set σ₂ : CStarMatrix n n ℂ := (lam₂⁻¹ : ℝ) • (ρ₂ + robustnessOfCoherence ρ₂ • τ₂)
    have hlam₁_pos : 0 < lam₁ := by linarith
    have hlam₂_pos : 0 < lam₂ := by linarith
    have hle₁ : ρ₁ ≤ lam₁ • σ₁ := by
      dsimp [σ₁]
      rw [smul_smul, mul_inv_cancel₀ hlam₁_pos.ne', one_smul, le_add_iff_nonneg_right]
      exact smul_nonneg hs₁ hτ₁.nonneg
    have hle₂ : ρ₂ ≤ lam₂ • σ₂ := by
      dsimp [σ₂]
      rw [smul_smul, mul_inv_cancel₀ hlam₂_pos.ne', one_smul, le_add_iff_nonneg_right]
      exact smul_nonneg hs₂ hτ₂.nonneg
    let σ₁₂ : CStarMatrix (m × n) (m × n) ℂ :=
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm σ₁ ⊗ₖ CStarMatrix.ofMatrix.symm σ₂)
    have hσ₁₂_inc : IsIncoherentState σ₁₂ := isIncoherentState_kronecker hσ₁ hσ₂
    have hle₁₂ : ρ₁₂ ≤ (lam₁ * lam₂) • σ₁₂ := by
      rw [← sub_nonneg, CStarMatrix.nonneg_iff_posSemidef]
      let A₁ := CStarMatrix.ofMatrix.symm ρ₁
      let B₁ := CStarMatrix.ofMatrix.symm (lam₁ • σ₁)
      let A₂ := CStarMatrix.ofMatrix.symm ρ₂
      let B₂ := CStarMatrix.ofMatrix.symm (lam₂ • σ₂)
      have hdecomp : CStarMatrix.ofMatrix.symm ((lam₁ * lam₂) • σ₁₂ - ρ₁₂) =
          (B₁ - A₁) ⊗ₖ B₂ + A₁ ⊗ₖ (B₂ - A₂) := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp only [σ₁₂, ρ₁₂, A₁, B₁, A₂, B₂, CStarMatrix.ofMatrix_symm_apply,
          CStarMatrix.sub_apply, CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply,
          Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply, Complex.real_smul,
          Complex.ofReal_mul]
        ring
      rw [hdecomp]
      have hB₁A₁ : (B₁ - A₁).PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle₁)
      have hB₂ : B₂.PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp (smul_nonneg hlam₂_pos.le hσ₂.1.nonneg)
      have hA₁ : A₁.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp h₁.nonneg
      have hB₂A₂ : (B₂ - A₂).PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle₂)
      exact (hB₁A₁.kronecker hB₂).add (hA₁.kronecker hB₂A₂)
    rw [one_add_robustnessOfCoherence_eq_sInf h₁₂]
    refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ?_
    exact ⟨mul_nonneg hlam₁_pos.le hlam₂_pos.le, σ₁₂, hσ₁₂_inc, hle₁₂⟩
  · set D₁ : Set ℝ := { r : ℝ | ∃ S : CStarMatrix m m ℂ,
      0 ≤ S ∧ (∀ i : m, S i i = 1) ∧ r = (CStarMatrix.trace (ρ₁ * S)).re }
    set D₂ : Set ℝ := { r : ℝ | ∃ S : CStarMatrix n n ℂ,
      0 ≤ S ∧ (∀ j : n, S j j = 1) ∧ r = (CStarMatrix.trace (ρ₂ * S)).re }
    have hD₁_ne : D₁.Nonempty :=
      ⟨1, 1, CStarMatrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one,
        fun i ↦ by simp, by rw [mul_one, h₁.trace_eq_one, Complex.one_re]⟩
    have hD₂_ne : D₂.Nonempty :=
      ⟨1, 1, CStarMatrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one,
        fun j ↦ by simp, by rw [mul_one, h₂.trace_eq_one, Complex.one_re]⟩
    have hprod_le : ∀ r₁ ∈ D₁, ∀ r₂ ∈ D₂, r₁ * r₂ ≤ 1 + robustnessOfCoherence ρ₁₂ := by
      rintro r₁ ⟨S₁, hS₁, hdiag₁, rfl⟩ r₂ ⟨S₂, hS₂, hdiag₂, rfl⟩
      let S₁₂ : CStarMatrix (m × n) (m × n) ℂ :=
        CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm S₁ ⊗ₖ CStarMatrix.ofMatrix.symm S₂)
      have hS₁₂_nonneg : 0 ≤ S₁₂ :=
        CStarMatrix.nonneg_iff_posSemidef.mpr <|
          (CStarMatrix.nonneg_iff_posSemidef.mp hS₁).kronecker
            (CStarMatrix.nonneg_iff_posSemidef.mp hS₂)
      have hS₁₂_diag : ∀ p : m × n, S₁₂ p p = 1 := by
        rintro ⟨i, j⟩
        simp [S₁₂, Matrix.kroneckerMap_apply, hdiag₁ i, hdiag₂ j]
      have htr_prod : CStarMatrix.trace (ρ₁₂ * S₁₂) =
          CStarMatrix.trace (ρ₁ * S₁) * CStarMatrix.trace (ρ₂ * S₂) := by
        rw [CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul]
        dsimp only [ρ₁₂, S₁₂]
        rw [CStarMatrix.ofMatrix.symm_apply_apply, CStarMatrix.ofMatrix.symm_apply_apply,
          ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
          ← CStarMatrix.ofMatrix_symm_mul, ← CStarMatrix.ofMatrix_symm_mul,
          ← CStarMatrix.trace_def, ← CStarMatrix.trace_def]
      have him₁ : (CStarMatrix.trace (ρ₁ * S₁)).im = 0 :=
        (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg h₁.nonneg hS₁)).2.symm
      have him₂ : (CStarMatrix.trace (ρ₂ * S₂)).im = 0 :=
        (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg h₂.nonneg hS₂)).2.symm
      have hre_prod : (CStarMatrix.trace (ρ₁ * S₁)).re * (CStarMatrix.trace (ρ₂ * S₂)).re =
          (CStarMatrix.trace (ρ₁₂ * S₁₂)).re := by
        rw [htr_prod, Complex.mul_re, him₁, him₂, mul_zero, sub_zero]
      rw [hre_prod]
      exact le_one_add_robustnessOfCoherence_of_posSemidef h₁₂ hS₁₂_nonneg hS₁₂_diag
    have hc₁_pos : 0 < 1 + robustnessOfCoherence ρ₁ := by
      linarith [robustnessOfCoherence_nonneg ρ₁]
    have hstep₁ : ∀ r₂ ∈ D₂, (1 + robustnessOfCoherence ρ₁) * r₂ ≤
        1 + robustnessOfCoherence ρ₁₂ := by
      rintro r₂ hr₂
      rcases hr₂ with ⟨S₂, hS₂, hdiag₂, rfl⟩
      have hr₂_nonneg : 0 ≤ (CStarMatrix.trace (ρ₂ * S₂)).re :=
        (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg h₂.nonneg hS₂)).1
      rcases hr₂_nonneg.eq_or_lt with hzero | hpos
      · rw [← hzero, mul_zero]
        linarith [robustnessOfCoherence_nonneg ρ₁₂]
      · rw [← le_div_iff₀ hpos, one_add_robustnessOfCoherence_eq_sSup_dual h₁]
        refine csSup_le hD₁_ne fun r₁ hr₁ ↦ (le_div_iff₀ hpos).mpr ?_
        exact hprod_le r₁ hr₁ _ ⟨S₂, hS₂, hdiag₂, rfl⟩
    rw [mul_comm, ← le_div_iff₀ hc₁_pos, one_add_robustnessOfCoherence_eq_sSup_dual h₂]
    refine csSup_le hD₂_ne fun r₂ hr₂ ↦ (le_div_iff₀ hc₁_pos).mpr ?_
    rw [mul_comm]
    exact hstep₁ r₂ hr₂

end Multiplicativity

end Papers.arxiv_2404_14323
