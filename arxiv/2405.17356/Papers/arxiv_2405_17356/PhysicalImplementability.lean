module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Gilad Gour, Xin Wang, Lei
   Zhang, Chenghong Zhu, "Physical Implementability for Reversible Magic State Manipulation",
   arXiv:2405.17356, https://arxiv.org/abs/2405.17356. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Concentration
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2405_17356.MagicReversibility

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical Implementability of `PWPq` Operations (Section 5 and Appendix B)

Formalization of Definition 2 (`def:phy implement`, `main.tex:863-868`), the two-variable SDP
reduction (`main.tex:871-877` and Appendix B `appendix:sdp simplified`, `main.tex:989-1020`),
feasibility, compactness attainment of the minimum, the zero-cost characterization
`ν = 0 ↔ CPTP-PWP`, and the Hoeffding sampling overhead bound (`main.tex:878`) of Yu-Ao Chen,
Gilad Gour, Xin Wang, Lei Zhang, and Chenghong Zhu, *Physical Implementability for Reversible Magic
State Manipulation* (`arXiv:2405.17356`).

## Main definitions

* `HasApproxQuasiProbDecomp` / `HasQuasiProbDecomp`: Definition 2 (`main.tex:863-868`,
  `main.tex:993-997`) quasi-probability decomposition `𝒩 = ∑_j c_j 𝒩_j` into CPTP-PWP channels
  with `∑_j c_j = 1`, `W_𝒩 ≥ 0`, `‖𝒩(ρ) - σ‖_∞ ≤ ε` (exact `𝒩(ρ) = σ` at `ε = 0`), and overhead
  `γ = ∑_j |c_j|`.
* `IsApproxSDPFeasible`: the two-variable SDP constraints (`main.tex:871-877`, Appendix B
  `main.tex:1006-1020`) on Choi matrices `𝒥_{𝒩_1}, 𝒥_{𝒩_2}` with objective `2c - 1`.
* `physicalImplementabilityGammaApprox` / `physicalImplementabilityGamma`: optimal sampling
  overhead `γ_ε(ρ → σ)` (and exact `γ(ρ → σ)`).
* `physicalImplementabilityApprox` / `physicalImplementability`: the physical implementability
  `ν_ε(ρ → σ) = log₂ γ_ε(ρ → σ)` and exact `ν(ρ → σ) = log₂ γ(ρ → σ)` (`main.tex:866, 878`).

## Main results

* `hermitian_l2_opNorm_le_iff_loewner`: for a Hermitian matrix `H` and `0 ≤ ε`,
  `-(ε • I) ⪯ H ⪯ ε • I ↔ ‖H‖_∞ ≤ ε` (`main.tex:870, 876, 1013, 1019`).
* `hasApproxQuasiProbDecomp_iff_sdpFeasible`: Appendix B SDP reduction (`main.tex:989-1020`) —
  exact equivalence between Definition 2 at cost `γ` and the two-variable SDP at `c = (γ + 1) / 2`
  (equivalently `γ = 2c - 1`).
* `exists_exact_sdp_iff_magicMana_le`: exact feasibility holds iff `∃ 𝒩 ∈ PWPq, 𝒩(ρ) = σ` iff
  `ℳ(σ) ≤ ℳ(ρ)`.
* `exists_attaining_approxQuasiProbDecomp`: compactness attainment — whenever the SDP is feasible,
  the minimum `γ` is attained by a feasible decomposition (justifying `min` at `main.tex:866`).
* `physicalImplementabilityApprox_nonneg`, `rpow_physicalImplementabilityApprox`, and
  `physicalImplementabilityApprox_eq_zero_iff` / `physicalImplementability_eq_zero_iff`:
  `ν ≥ 0`, `2 ^ ν = γ`, and `ν = 0 ↔ ∃ 𝒩 ∈ CPTP-PWP, 𝒩(ρ) = σ` (`main.tex:878`).
* `quasiProb_hoeffding_sampling_bound`: Hoeffding sampling bound (`main.tex:878`) via
  `Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le`:
  `S ≥ 2 (2c - 1)^2 log(2 / δ) / ε^2` ensures estimation error `< ε` with probability `≥ 1 - δ`.
-/

public section

namespace Papers.arxiv_2405_17356

open Matrix Complex Cslib.Quantum
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### Spectral norm vs. Loewner interval equivalence for Hermitian matrices -/

/-- A finite sum of positive semidefinite matrices is positive semidefinite. -/
private theorem posSemidef_finset_sum {ι α : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Scalar multiple of the identity equals a constant diagonal matrix. -/
private theorem smul_one_eq_diagonal_const {n : Type*} [DecidableEq n] (c : ℂ) :
    c • (1 : Matrix n n ℂ) = diagonal (fun _ => c) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Left multiplication by a unitary matrix preserves the L2 operator norm. -/
private theorem l2_opNorm_unitary_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    open scoped Matrix.Norms.L2Operator in
    ‖(U : Matrix n n ℂ) * M‖ = ‖M‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hsq : ‖(U : Matrix n n ℂ) * M‖ * ‖(U : Matrix n n ℂ) * M‖ = ‖M‖ * ‖M‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    congr 1
    calc ((U : Matrix n n ℂ) * M)ᴴ * ((U : Matrix n n ℂ) * M)
        = Mᴴ * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) * M) := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Mᴴ * M := by
            have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
              Unitary.coe_star_mul_self U
            rw [hU, Matrix.one_mul]
  nlinarith [norm_nonneg ((U : Matrix n n ℂ) * M), norm_nonneg M]

/-- Unitary conjugation preserves the L2 operator norm. -/
private theorem l2_opNorm_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    open scoped Matrix.Norms.L2Operator in
    ‖(U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ‖ = ‖M‖ := by
  open scoped Matrix.Norms.L2Operator in
  calc ‖(U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ‖
      = ‖((U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ)ᴴ‖ :=
          (Matrix.l2_opNorm_conjTranspose _).symm
    _ = ‖(U : Matrix n n ℂ) * (Mᴴ * (U : Matrix n n ℂ)ᴴ)‖ := by
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    _ = ‖Mᴴ * (U : Matrix n n ℂ)ᴴ‖ := l2_opNorm_unitary_mul U _
    _ = ‖(Mᴴ * (U : Matrix n n ℂ)ᴴ)ᴴ‖ := (Matrix.l2_opNorm_conjTranspose _).symm
    _ = ‖(U : Matrix n n ℂ) * M‖ := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
    _ = ‖M‖ := l2_opNorm_unitary_mul U M

/-- For a Hermitian matrix `H` and `0 ≤ ε`, the Loewner interval `-ε I ⪯ H ⪯ ε I` is equivalent to
the spectral norm bound `‖H‖_∞ ≤ ε` (`main.tex:870, 876, 1013, 1019`). -/
theorem hermitian_l2_opNorm_le_iff_loewner {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {ε : ℝ} (hε : 0 ≤ ε) :
    (-((ε : ℂ) • (1 : Matrix n n ℂ)) ≤ H ∧ H ≤ (ε : ℂ) • (1 : Matrix n n ℂ)) ↔
      (open scoped Matrix.Norms.L2Operator in ‖H‖ ≤ ε) := by
  open scoped Matrix.Norms.L2Operator in
  let U := hH.eigenvectorUnitary
  let lam : n → ℝ := hH.eigenvalues
  have hspec : H = (U : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ lam) * (U : Matrix n n ℂ)ᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
  have hUU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hUstarU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hnorm : ‖H‖ = ‖Complex.ofReal ∘ lam‖ := by
    rw [hspec, l2_opNorm_conj_unitary U, Matrix.l2_opNorm_diagonal]
  have hnorm_iff : ‖H‖ ≤ ε ↔ ∀ i, |lam i| ≤ ε := by
    rw [hnorm, pi_norm_le_iff_of_nonneg hε]
    refine forall_congr' fun i => ?_
    simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
  have hconj_psd (M : Matrix n n ℂ) :
      ((U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ).PosSemidef ↔ M.PosSemidef := by
    constructor
    · intro hM
      have h1 := hM.conjTranspose_mul_mul_same (U : Matrix n n ℂ)
      have heq : (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ) *
          (U : Matrix n n ℂ) = M := by
        calc (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ) *
              (U : Matrix n n ℂ)
            = ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * M *
                ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by simp only [Matrix.mul_assoc]
          _ = M := by rw [hUstarU, Matrix.one_mul, Matrix.mul_one]
      rwa [heq] at h1
    · intro hM
      exact hM.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  have hscale_one : (ε : ℂ) • (1 : Matrix n n ℂ) =
      (U : Matrix n n ℂ) * diagonal (fun _ => (ε : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
    rw [← smul_one_eq_diagonal_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have hloewner_iff :
      (-((ε : ℂ) • (1 : Matrix n n ℂ)) ≤ H ∧ H ≤ (ε : ℂ) • (1 : Matrix n n ℂ)) ↔
        ∀ i, |lam i| ≤ ε := by
    rw [Matrix.le_iff, Matrix.le_iff, sub_neg_eq_add]
    have h1 : H + (ε : ℂ) • (1 : Matrix n n ℂ) =
        (U : Matrix n n ℂ) * diagonal (fun i => ((lam i + ε : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      rw [hspec, hscale_one, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.ofReal_add]
      · simp [diagonal_apply_ne _ hij]
    have h2 : (ε : ℂ) • (1 : Matrix n n ℂ) - H =
        (U : Matrix n n ℂ) * diagonal (fun i => ((ε - lam i : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      rw [hspec, hscale_one, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.ofReal_sub]
      · simp [diagonal_apply_ne _ hij]
    rw [h1, h2, hconj_psd, hconj_psd, posSemidef_diagonal_iff, posSemidef_diagonal_iff]
    simp only [Complex.zero_le_real]
    constructor
    · rintro ⟨hl, hu⟩ i
      exact abs_le.mpr ⟨by linarith [hl i], by linarith [hu i]⟩
    · intro h
      exact ⟨fun i => by linarith [(abs_le.mp (h i)).1],
        fun i => by linarith [(abs_le.mp (h i)).2]⟩
  exact hloewner_iff.trans hnorm_iff.symm

/-! ### Definition 2 (`def:phy implement`) and two-variable SDP constraints -/

/-- **Definition 2 (`def:phy implement`, `main.tex:863-870`)**: existence of a finite
quasi-probability decomposition `𝒩 = ∑_j c_j 𝒩_j` into CPTP-PWP channels with affine weights
`∑_j c_j = 1`, net `W_𝒩 ≥ 0`, transformation error `‖𝒩(ρ) - σ‖_∞ ≤ ε`, and sampling cost
`∑_j |c_j| = γ`. -/
def HasApproxQuasiProbDecomp (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ)
    (ε γ : ℝ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℝ)
      (N : Fin m → (Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ)),
    (∑ j, c j = 1) ∧
    (∀ j, IsCPTPPWP dA dB (N j)) ∧
    IsCompletelyPWP dA dB (∑ j, (c j : ℂ) • N j) ∧
    (open scoped Matrix.Norms.L2Operator in ‖(∑ j, (c j : ℂ) • N j) ρ - σ‖ ≤ ε) ∧
    (∑ j, |c j| = γ)

/-- Exact (`ε = 0`) quasi-probability decomposition of Definition 2 (`main.tex:866, 993-997`). -/
def HasQuasiProbDecomp (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ)
    (γ : ℝ) : Prop :=
  HasApproxQuasiProbDecomp dA dB ρ σ 0 γ

/-- `HasQuasiProbDecomp` is the `ε = 0` specialization of `HasApproxQuasiProbDecomp`. -/
theorem hasQuasiProbDecomp_iff_approx (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ) (γ : ℝ) :
    HasQuasiProbDecomp dA dB ρ σ γ ↔ HasApproxQuasiProbDecomp dA dB ρ σ 0 γ :=
  Iff.rfl

/-- Exact characterization of `HasQuasiProbDecomp` with literal equality `𝒩(ρ) = σ`. -/
theorem hasQuasiProbDecomp_iff (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ) (γ : ℝ) :
    HasQuasiProbDecomp dA dB ρ σ γ ↔
      ∃ (m : ℕ) (c : Fin m → ℝ)
          (N : Fin m → (Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ)),
        (∑ j, c j = 1) ∧
        (∀ j, IsCPTPPWP dA dB (N j)) ∧
        IsCompletelyPWP dA dB (∑ j, (c j : ℂ) • N j) ∧
        (∑ j, (c j : ℂ) • N j) ρ = σ ∧
        (∑ j, |c j| = γ) := by
  open scoped Matrix.Norms.L2Operator in
  simp only [HasQuasiProbDecomp, HasApproxQuasiProbDecomp, norm_le_zero_iff, sub_eq_zero]

/-- Two-variable SDP feasibility predicate (`main.tex:871-877`, Appendix B `main.tex:1014-1020`):
there exist Choi matrices `J₁, J₂ ⪰ 0` with `Tr_2 J₁ = c I`, `Tr_2 J₂ = (c - 1) I`,
`W_{𝒩₁}, W_{𝒩₂}, W_{𝒩₁ - 𝒩₂} ≥ 0`, and `-ε I ⪯ Tr_A[(ρᵀ ⊗ I) (J₁ - J₂)] - σ ⪯ ε I`. -/
def IsApproxSDPFeasible (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ)
    (ε c : ℝ) : Prop :=
  ∃ J₁ J₂ : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ,
    J₁.PosSemidef ∧ J₂.PosSemidef ∧
    partialTraceRight J₁ = (c : ℂ) • (1 : Matrix (ZMod dA) (ZMod dA) ℂ) ∧
    partialTraceRight J₂ = ((c - 1 : ℝ) : ℂ) • (1 : Matrix (ZMod dA) (ZMod dA) ℂ) ∧
    (∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix J₁) v u) ∧
    (∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix J₂) v u) ∧
    (∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix (J₁ - J₂)) v u) ∧
    -((ε : ℂ) • (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) ≤
      partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) * (J₁ - J₂)) - σ ∧
    partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) * (J₁ - J₂)) - σ ≤
      (ε : ℂ) • (1 : Matrix (ZMod dB) (ZMod dB) ℂ)

/-- Unfolding characterization of `IsApproxSDPFeasible`. -/
theorem isApproxSDPFeasible_iff (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ) (ε c : ℝ) :
    IsApproxSDPFeasible dA dB ρ σ ε c ↔
      ∃ J₁ J₂ : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ,
        J₁.PosSemidef ∧ J₂.PosSemidef ∧
        partialTraceRight J₁ = (c : ℂ) • (1 : Matrix (ZMod dA) (ZMod dA) ℂ) ∧
        partialTraceRight J₂ = ((c - 1 : ℝ) : ℂ) • (1 : Matrix (ZMod dA) (ZMod dA) ℂ) ∧
        (∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix J₁) v u) ∧
        (∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix J₂) v u) ∧
        (∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix (J₁ - J₂)) v u) ∧
        -((ε : ℂ) • (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) ≤
          partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) * (J₁ - J₂)) - σ ∧
        partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) * (J₁ - J₂)) - σ ≤
          (ε : ℂ) • (1 : Matrix (ZMod dB) (ZMod dB) ℂ) :=
  Iff.rfl

/-- Any SDP-feasible `c` satisfies `1 ≤ c`. -/
theorem one_le_of_isApproxSDPFeasible {dA dB : ℕ} [NeZero dA] [NeZero dB]
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    {ε c : ℝ} (h : IsApproxSDPFeasible dA dB ρ σ ε c) :
    1 ≤ c := by
  rcases h with ⟨_, J₂, _, hJ₂, _, htr₂, _, _, _, _, _⟩
  have hpsd : (partialTraceRight J₂).PosSemidef := posSemidef_partialTraceRight hJ₂
  rw [htr₂] at hpsd
  have hdiag : (0 : ℂ) ≤ (((c - 1 : ℝ) : ℂ) • (1 : Matrix (ZMod dA) (ZMod dA) ℂ)) 0 0 :=
    hpsd.diag_nonneg
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.zero_le_real] at hdiag
  linarith

/-- Any quasi-probability decomposition satisfies `1 ≤ γ`. -/
theorem one_le_of_hasApproxQuasiProbDecomp {dA dB : ℕ} [NeZero dA] [NeZero dB]
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    {ε γ : ℝ} (h : HasApproxQuasiProbDecomp dA dB ρ σ ε γ) :
    1 ≤ γ := by
  rcases h with ⟨m, c, _, hsum, _, _, _, hγ⟩
  calc (1 : ℝ) = |∑ j, c j| := by rw [hsum, abs_one]
    _ ≤ ∑ j, |c j| := Finset.abs_sum_le_sum_abs c Finset.univ
    _ = γ := hγ

/-- **Appendix B SDP Reduction (`appendix:sdp simplified`, `main.tex:871-877, 989-1020`)**:
existence of a Definition 2 quasi-probability decomposition with overhead `γ` and error `≤ ε` is
equivalent to feasibility of the two-variable Choi-matrix SDP at `c = (γ + 1) / 2` (so
`2c - 1 = γ`). -/
theorem hasApproxQuasiProbDecomp_iff_sdpFeasible {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : 0 ≤ ε) (γ : ℝ) :
    HasApproxQuasiProbDecomp dA dB ρ σ ε γ ↔
      IsApproxSDPFeasible dA dB ρ σ ε ((γ + 1) / 2) := by
  constructor
  · rintro ⟨m, c, N, hsum, hCPTP, hnetPWP, herr, hγ⟩
    let cp : Fin m → ℝ := fun j => max (c j) 0
    let cn : Fin m → ℝ := fun j => max (-c j) 0
    have hcp_nn (j : Fin m) : 0 ≤ cp j := le_max_right _ _
    have hcn_nn (j : Fin m) : 0 ≤ cn j := le_max_right _ _
    have hdiff (j : Fin m) : cp j - cn j = c j := by
      dsimp only [cp, cn]
      rcases le_total 0 (c j) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hadd (j : Fin m) : cp j + cn j = |c j| := by
      dsimp only [cp, cn]
      rcases le_total 0 (c j) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
    have hsum_sub : (∑ j, cp j) - (∑ j, cn j) = 1 := by
      rw [← Finset.sum_sub_distrib]
      simpa only [hdiff] using hsum
    have hsum_add : (∑ j, cp j) + (∑ j, cn j) = γ := by
      rw [← Finset.sum_add_distrib]
      simpa only [hadd] using hγ
    have hsum_cp : ∑ j, cp j = (γ + 1) / 2 := by linarith
    have hsum_cn : ∑ j, cn j = (γ + 1) / 2 - 1 := by linarith
    let J₁ : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ :=
      ∑ j, (cp j : ℂ) • choiMatrix (N j)
    let J₂ : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ :=
      ∑ j, (cn j : ℂ) • choiMatrix (N j)
    have hJ₁_psd : J₁.PosSemidef := by
      refine posSemidef_finset_sum Finset.univ _ fun j _ => ?_
      have hNj : (choiMatrix (N j)).PosSemidef :=
        (isCompletelyPositive_iff_choiMatrix_posSemidef (N j)).mp (hCPTP j).isCPTP.1
      exact hNj.smul (Complex.zero_le_real.mpr (hcp_nn j))
    have hJ₂_psd : J₂.PosSemidef := by
      refine posSemidef_finset_sum Finset.univ _ fun j _ => ?_
      have hNj : (choiMatrix (N j)).PosSemidef :=
        (isCompletelyPositive_iff_choiMatrix_posSemidef (N j)).mp (hCPTP j).isCPTP.1
      exact hNj.smul (Complex.zero_le_real.mpr (hcn_nn j))
    have htr_sum (w : Fin m → ℝ) :
        partialTraceRight (∑ j, (w j : ℂ) • choiMatrix (N j)) =
          ((∑ j, w j : ℝ) : ℂ) • (1 : Matrix (ZMod dA) (ZMod dA) ℂ) := by
      ext a b
      simp only [partialTraceRight_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have hterm (j : Fin m) :
          (∑ k : ZMod dB, (w j : ℂ) * choiMatrix (N j) (a, k) (b, k)) =
            (w j : ℂ) * (1 : Matrix (ZMod dA) (ZMod dA) ℂ) a b := by
        rw [← Finset.mul_sum]
        have htp := (isTracePreserving_iff_partialTraceRight_choiMatrix (N j)).mp
          (hCPTP j).isCPTP.2
        have hab := congrFun (congrFun htp a) b
        simpa only [partialTraceRight_apply] using congrArg ((w j : ℂ) * ·) hab
      simp_rw [hterm, ← Finset.sum_mul, Complex.ofReal_sum]
    have htr₁ : partialTraceRight J₁ = (((γ + 1) / 2 : ℝ) : ℂ) • 1 := by
      simpa only [hsum_cp] using htr_sum cp
    have htr₂ : partialTraceRight J₂ = (((γ + 1) / 2 - 1 : ℝ) : ℂ) • 1 := by
      simpa only [hsum_cn] using htr_sum cn
    have hJ₁_eq : ofChoiMatrix J₁ = ∑ j, (cp j : ℂ) • N j := by
      have hch : J₁ = choiMatrix (∑ j, (cp j : ℂ) • N j) := by
        rw [choiMatrix_sum]
        exact Finset.sum_congr rfl fun j _ => (choiMatrix_smul _ _).symm
      rw [hch, ofChoiMatrix_choiMatrix]
    have hJ₂_eq : ofChoiMatrix J₂ = ∑ j, (cn j : ℂ) • N j := by
      have hch : J₂ = choiMatrix (∑ j, (cn j : ℂ) • N j) := by
        rw [choiMatrix_sum]
        exact Finset.sum_congr rfl fun j _ => (choiMatrix_smul _ _).symm
      rw [hch, ofChoiMatrix_choiMatrix]
    have hJsub_eq : ofChoiMatrix (J₁ - J₂) = ∑ j, (c j : ℂ) • N j := by
      rw [ofChoiMatrix_sub, hJ₁_eq, hJ₂_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul, ← Complex.ofReal_sub, hdiff j]
    have hW₁ : ∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix J₁) v u := by
      intro v u
      rw [hJ₁_eq, stochasticWignerMatrix_sum, Matrix.sum_apply]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [stochasticWignerMatrix_smul, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (Complex.zero_le_real.mpr (hcp_nn j))
        ((isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA (N j)).mp
          (hCPTP j).isCompletelyPWP v u)
    have hW₂ : ∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix J₂) v u := by
      intro v u
      rw [hJ₂_eq, stochasticWignerMatrix_sum, Matrix.sum_apply]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [stochasticWignerMatrix_smul, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (Complex.zero_le_real.mpr (hcn_nn j))
        ((isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA (N j)).mp
          (hCPTP j).isCompletelyPWP v u)
    have hWsub : ∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix (J₁ - J₂)) v u := by
      rw [hJsub_eq]
      exact (isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA _).mp hnetPWP
    have hnetHP : IsHermitianPreserving (∑ j, (c j : ℂ) • N j) := by
      rw [← stochasticWignerMatrix_real_iff_isHermitianPreserving hdA hdB]
      intro v u
      have hnn := (isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA _).mp hnetPWP v u
      exact ((Complex.le_def.mp hnn).2).symm
    have hdiff_H : ((∑ j, (c j : ℂ) • N j) ρ - σ).IsHermitian :=
      (isHermitianPreserving_iff.mp hnetHP ρ hρ.posSemidef.isHermitian).sub
        hσ.posSemidef.isHermitian
    have hloew := (hermitian_l2_opNorm_le_iff_loewner hdiff_H hε).mpr herr
    have hpt : partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) * (J₁ - J₂)) =
        (∑ j, (c j : ℂ) • N j) ρ := by
      rw [← ofChoiMatrix_eq_partialTraceLeft, hJsub_eq]
    rw [← hpt] at hloew
    exact ⟨J₁, J₂, hJ₁_psd, hJ₂_psd, htr₁, htr₂, hW₁, hW₂, hWsub, hloew.1, hloew.2⟩
  · intro hsdp
    have hc_ge : 1 ≤ (γ + 1) / 2 := one_le_of_isApproxSDPFeasible hsdp
    rcases hsdp with ⟨J₁, J₂, hJ₁, hJ₂, htr₁, htr₂, hW₁, hW₂, hWsub, hlo_l, hlo_u⟩
    set cVal : ℝ := (γ + 1) / 2
    have hNsub_H : (ofChoiMatrix (J₁ - J₂) ρ - σ).IsHermitian := by
      have hHP : IsHermitianPreserving (ofChoiMatrix (J₁ - J₂)) :=
        (stochasticWignerMatrix_real_iff_isHermitianPreserving hdA hdB _).mp fun v u =>
          ((Complex.le_def.mp (hWsub v u)).2).symm
      exact (isHermitianPreserving_iff.mp hHP ρ hρ.posSemidef.isHermitian).sub
        hσ.posSemidef.isHermitian
    have herr_sub :
        (open scoped Matrix.Norms.L2Operator in ‖ofChoiMatrix (J₁ - J₂) ρ - σ‖ ≤ ε) := by
      rw [← ofChoiMatrix_eq_partialTraceLeft] at hlo_l hlo_u
      exact (hermitian_l2_opNorm_le_iff_loewner hNsub_H hε).mp ⟨hlo_l, hlo_u⟩
    rcases eq_or_lt_of_le hc_ge with hc_eq | hc_gt
    · -- Case `cVal = 1` (`γ = 1`): `J₂ = 0`, single CPTP-PWP channel `ofChoiMatrix J₁`.
      have hJ₂_zero : J₂ = 0 := by
        have htr_zero : J₂.trace = 0 := by
          have h1 : J₂.trace = (partialTraceRight J₂).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight_apply,
              Fintype.sum_prod_type]
          rw [h1, htr₂, ← hc_eq]
          simp
        exact hJ₂.trace_eq_zero_iff.mp htr_zero
      let N₀ := ofChoiMatrix J₁
      have hN₀_CPTP : IsCPTPPWP dA dB N₀ := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_ofChoiMatrix]; exact hJ₁
        · rw [isTracePreserving_iff_partialTraceRight_choiMatrix, choiMatrix_ofChoiMatrix, htr₁,
            ← hc_eq, Complex.ofReal_one, one_smul]
        · exact (isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA N₀).mpr hW₁
      refine ⟨1, fun _ => 1, fun _ => N₀, by simp, fun _ => hN₀_CPTP, ?_, ?_, ?_⟩
      · simpa only [Fin.sum_univ_one, Complex.ofReal_one, one_smul] using hN₀_CPTP.isCompletelyPWP
      · simpa only [Fin.sum_univ_one, Complex.ofReal_one, one_smul, hJ₂_zero, sub_zero]
          using herr_sub
      · simp only [Fin.sum_univ_one, abs_one]
        dsimp only [cVal] at hc_eq
        linarith
    · -- Case `cVal > 1`: two-term decomposition `cVal • N₁ - (cVal - 1) • N₂`.
      have hc1_pos : 0 < cVal := lt_trans zero_lt_one hc_gt
      have hc2_pos : 0 < cVal - 1 := sub_pos.mpr hc_gt
      let N₁ := ofChoiMatrix (((cVal⁻¹ : ℝ) : ℂ) • J₁)
      let N₂ := ofChoiMatrix ((((cVal - 1)⁻¹ : ℝ) : ℂ) • J₂)
      have hN₁_CPTP : IsCPTPPWP dA dB N₁ := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_ofChoiMatrix]
          exact hJ₁.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hc1_pos)))
        · rw [isTracePreserving_iff_partialTraceRight_choiMatrix, choiMatrix_ofChoiMatrix,
            partialTraceRight_smul, htr₁, smul_smul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ (ne_of_gt hc1_pos), Complex.ofReal_one, one_smul]
        · rw [isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA]
          intro v u
          dsimp only [N₁]
          rw [ofChoiMatrix_smul, stochasticWignerMatrix_smul, Matrix.smul_apply, smul_eq_mul]
          exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hc1_pos)))
            (hW₁ v u)
      have hN₂_CPTP : IsCPTPPWP dA dB N₂ := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_ofChoiMatrix]
          exact hJ₂.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hc2_pos)))
        · rw [isTracePreserving_iff_partialTraceRight_choiMatrix, choiMatrix_ofChoiMatrix,
            partialTraceRight_smul, htr₂, smul_smul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ (ne_of_gt hc2_pos), Complex.ofReal_one, one_smul]
        · rw [isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA]
          intro v u
          dsimp only [N₂]
          rw [ofChoiMatrix_smul, stochasticWignerMatrix_smul, Matrix.smul_apply, smul_eq_mul]
          exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hc2_pos)))
            (hW₂ v u)
      let coeff : Fin 2 → ℝ := ![cVal, -(cVal - 1)]
      let maps : Fin 2 → (Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) :=
        ![N₁, N₂]
      have hnet : (∑ j : Fin 2, (coeff j : ℂ) • maps j) = ofChoiMatrix (J₁ - J₂) := by
        rw [Fin.sum_univ_two]
        simp only [coeff, maps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          N₁, N₂, ofChoiMatrix_smul, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (ne_of_gt hc1_pos), Complex.ofReal_one, one_smul,
          neg_mul, mul_inv_cancel₀ (ne_of_gt hc2_pos), Complex.ofReal_neg, neg_smul,
          ← sub_eq_add_neg, ofChoiMatrix_sub]
      refine ⟨2, coeff, maps, ?_, fun j => ?_, ?_, ?_, ?_⟩
      · simp [coeff, Fin.sum_univ_two]
      · fin_cases j
        · exact hN₁_CPTP
        · exact hN₂_CPTP
      · rw [hnet, isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA]; exact hWsub
      · rw [hnet]; exact herr_sub
      · simp only [coeff, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, abs_neg, abs_of_pos hc1_pos, abs_of_pos hc2_pos]
        dsimp only [cVal]
        linarith

/-! ### Exact feasibility (`∃ c, IsApproxSDPFeasible dA dB ρ σ 0 c ↔ ℳ(σ) ≤ ℳ(ρ)`) -/

/-- Every `PWPq` map `𝒩` admits a two-variable Choi decomposition `𝒥_𝒩 = J₁ - J₂` with `J₁, J₂ ⪰ 0`,
`Tr_2 J₁ = c I`, `Tr_2 J₂ = (c - 1) I`, and `W_{𝒩₁}, W_{𝒩₂} ≥ 0`, obtained by adding a
sufficiently large multiple of the completely depolarizing channel. -/
theorem exists_choi_decomp_of_isPWPq {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ}
    (hN : IsPWPq dA dB N) :
    ∃ (c : ℝ) (J₁ J₂ : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ),
      J₁ - J₂ = choiMatrix N ∧
      J₁.PosSemidef ∧ J₂.PosSemidef ∧
      partialTraceRight J₁ = (c : ℂ) • (1 : Matrix (ZMod dA) (ZMod dA) ℂ) ∧
      partialTraceRight J₂ = ((c - 1 : ℝ) : ℂ) • (1 : Matrix (ZMod dA) (ZMod dA) ℂ) ∧
      (∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix J₁) v u) ∧
      (∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix J₂) v u) := by
  let J := choiMatrix N
  have hJ_H : J.IsHermitian :=
    (isHermitianPreserving_iff_choiMatrix_isHermitian N).mp hN.isHermitianPreserving
  let lam : ℝ := ∑ p : ZMod dA × ZMod dB, |hJ_H.eigenvalues p|
  have hlam_nn : 0 ≤ lam := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlam_ge (p : ZMod dA × ZMod dB) : -lam ≤ hJ_H.eigenvalues p := by
    have habs : |hJ_H.eigenvalues p| ≤ lam :=
      Finset.single_le_sum (fun q _ => abs_nonneg (hJ_H.eigenvalues q)) (Finset.mem_univ p)
    linarith [(abs_le.mp habs).1]
  have hJ_add_psd :
      (J + (lam : ℂ) • (1 : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ)).PosSemidef := by
    let U := hJ_H.eigenvectorUnitary
    have hUU : (U : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ) *
        (U : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self U
    have hspec : J = (U : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ) *
        diagonal (Complex.ofReal ∘ hJ_H.eigenvalues) *
        (U : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ)ᴴ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
        RCLike.ofReal_eq_complex_ofReal] using hJ_H.spectral_theorem
    have hscale : (lam : ℂ) • (1 : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ) =
        (U : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ) *
          diagonal (fun _ => (lam : ℂ)) *
          (U : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ)ᴴ := by
      rw [← smul_one_eq_diagonal_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have heq : J + (lam : ℂ) • (1 : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ) =
        (U : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ) *
          diagonal (fun p => ((hJ_H.eigenvalues p + lam : ℝ) : ℂ)) *
          (U : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ)ᴴ := by
      conv_lhs => rw [hspec, hscale]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext p q
      by_cases hpq : p = q
      · subst hpq; simp [Complex.ofReal_add]
      · simp [diagonal_apply_ne _ hpq]
    rw [heq]
    have hdiag : (diagonal (fun p => ((hJ_H.eigenvalues p + lam : ℝ) : ℂ))).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun p => Complex.zero_le_real.mpr (by linarith [hlam_ge p])
    exact hdiag.mul_mul_conjTranspose_same _
  let D := depolarizingMap (ZMod dA) (ZMod dB)
  have hD_CPTP : IsCPTPPWP dA dB D := isCPTPPWP_depolarizingMap hdA hdB
  let t : ℝ := (dB : ℝ) * lam
  have ht_nn : 0 ≤ t := mul_nonneg (Nat.cast_nonneg dB) hlam_nn
  have hdB0 : (dB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne dB)
  have htD : (t : ℂ) • choiMatrix D =
      (lam : ℂ) • (1 : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ) := by
    rw [choiMatrix_depolarizingMap, ZMod.card, smul_smul]
    congr 1
    dsimp only [t]
    push_cast
    field_simp [hdB0]
  let J₁ : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ := J + (t : ℂ) • choiMatrix D
  let J₂ : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ := (t : ℂ) • choiMatrix D
  have htrJ : partialTraceRight J = 1 :=
    (isTracePreserving_iff_partialTraceRight_choiMatrix N).mp hN.isTracePreserving
  have htrD : partialTraceRight (choiMatrix D) = 1 :=
    (isTracePreserving_iff_partialTraceRight_choiMatrix D).mp hD_CPTP.isCPTP.2
  have hWN : ∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB N v u :=
    (isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA N).mp hN.isCompletelyPWP
  have hWD : ∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB D v u :=
    (isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA D).mp hD_CPTP.isCompletelyPWP
  refine ⟨1 + t, J₁, J₂, by simp [J₁, J₂, J], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [J₁, htD] using hJ_add_psd
  · rw [show J₂ = (lam : ℂ) • 1 from htD]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hlam_nn)
  · rw [show J₁ = J + (t : ℂ) • choiMatrix D from rfl, partialTraceRight_add,
      partialTraceRight_smul, htrJ, htrD, Complex.ofReal_add, Complex.ofReal_one, add_smul,
      one_smul]
  · rw [show J₂ = (t : ℂ) • choiMatrix D from rfl, partialTraceRight_smul, htrD]
    congr 1
    push_cast; ring
  · intro v u
    rw [show J₁ = J + (t : ℂ) • choiMatrix D from rfl, ofChoiMatrix_add, ofChoiMatrix_smul,
      ofChoiMatrix_choiMatrix, ofChoiMatrix_choiMatrix, stochasticWignerMatrix_add,
      stochasticWignerMatrix_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (hWN v u) (mul_nonneg (Complex.zero_le_real.mpr ht_nn) (hWD v u))
  · intro v u
    rw [show J₂ = (t : ℂ) • choiMatrix D from rfl, ofChoiMatrix_smul, ofChoiMatrix_choiMatrix,
      stochasticWignerMatrix_smul, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr ht_nn) (hWD v u)

/-- Exact SDP feasibility (at `ε = 0`) holds iff there exists a `PWPq` operation mapping `ρ` to `σ`,
which by Theorem 2 holds iff `ℳ(σ) ≤ ℳ(ρ)`. -/
theorem exists_exact_sdp_iff_magicMana_le {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (∃ γ, HasQuasiProbDecomp dA dB ρ σ γ) ↔ magicMana dB σ ≤ magicMana dA ρ := by
  rw [← exists_pwpq_map_iff_magicMana_le hdA hdB hρ hσ]
  constructor
  · rintro ⟨γ, hγ⟩
    rcases (hasQuasiProbDecomp_iff dA dB ρ σ γ).mp hγ with ⟨m, c, N, hsum, hCPTP, hnetPWP, hmap, _⟩
    let M := ∑ j, (c j : ℂ) • N j
    refine ⟨M, ⟨?_, ?_, hnetPWP⟩, hmap⟩
    · rw [← stochasticWignerMatrix_real_iff_isHermitianPreserving hdA hdB]
      intro v u
      exact ((Complex.le_def.mp ((isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA M).mp
        hnetPWP v u)).2).symm
    · rw [isTracePreserving_iff]
      intro X
      simp only [M, LinearMap.sum_apply, LinearMap.smul_apply, trace_sum, trace_smul, smul_eq_mul]
      have hterm (j : Fin m) : (N j X).trace = X.trace :=
        isTracePreserving_iff.mp (hCPTP j).isCPTP.2 X
      simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
  · rintro ⟨N, hN, hNρ⟩
    obtain ⟨c, J₁, J₂, hsub, hJ₁, hJ₂, htr₁, htr₂, hW₁, hW₂⟩ :=
      exists_choi_decomp_of_isPWPq hdA hdB hN
    refine ⟨2 * c - 1, ?_⟩
    rw [HasQuasiProbDecomp, hasApproxQuasiProbDecomp_iff_sdpFeasible hdA hdB hρ hσ le_rfl]
    have hc : (2 * c - 1 + 1) / 2 = c := by ring
    rw [hc]
    have hpt :
        partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) * (J₁ - J₂)) - σ = 0 := by
      rw [← ofChoiMatrix_eq_partialTraceLeft, hsub, ofChoiMatrix_choiMatrix, hNρ, sub_self]
    refine ⟨J₁, J₂, hJ₁, hJ₂, htr₁, htr₂, hW₁, hW₂, ?_, ?_, ?_⟩
    · rw [hsub, ofChoiMatrix_choiMatrix]
      exact (isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA N).mp hN.isCompletelyPWP
    · rw [hpt]; simp
    · rw [hpt]; simp

/-! ### Compactness attainment of the optimal physical implementability -/

/-- Entrywise bound for a PSD matrix: `2 ‖J p q‖ ≤ (J p p).re + (J q q).re`. -/
private theorem two_mul_norm_le_diag_add_of_posSemidef {ι : Type*} [Finite ι]
    {J : Matrix ι ι ℂ} (hJ : J.PosSemidef) (p q : ι) :
    2 * ‖J p q‖ ≤ (J p p).re + (J q q).re := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  by_cases h0 : J p q = 0
  · rw [h0, norm_zero, mul_zero]
    have hp : 0 ≤ (J p p).re := (Complex.le_def.mp (hJ.diag_nonneg (i := p))).1
    have hq : 0 ≤ (J q q).re := (Complex.le_def.mp (hJ.diag_nonneg (i := q))).1
    linarith
  · have hnorm_pos : 0 < ‖J p q‖ := norm_pos_iff.mpr h0
    let z : ℂ := -star (J p q) / (‖J p q‖ : ℂ)
    have hnorm_z : ‖z‖ = 1 := by
      simp only [z, norm_div, norm_neg, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hnorm_pos, div_self (ne_of_gt hnorm_pos)]
    have hz_mul : star z * z = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', hnorm_z]
      simp
    have hJpq_z : J p q * z = -(‖J p q‖ : ℂ) := by
      dsimp only [z]
      rw [mul_div_assoc', mul_neg, Complex.star_def, Complex.mul_conj',
        div_eq_iff (Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos))]
      ring
    let x : ι → ℂ := Pi.single (M := fun _ => ℂ) p (1 : ℂ) + Pi.single (M := fun _ => ℂ) q z
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hJ).2 x
    have hval : star x ⬝ᵥ (J *ᵥ x) =
        J p p + star z * z * J q q + J p q * z + star (J p q * z) := by
      simp only [x, Pi.star_apply, dotProduct, mulVec, Pi.add_apply, star_add, mul_add, add_mul,
        Finset.sum_add_distrib]
      have hsingle_l (a : ι) (c : ℂ) (f : ι → ℂ) :
          (∑ i : ι, Pi.single (M := fun _ => ℂ) a c i * f i) = c * f a := by
        rw [Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
        simp
      have hsingle_r (a : ι) (c : ℂ) (f : ι → ℂ) :
          (∑ i : ι, f i * Pi.single (M := fun _ => ℂ) a c i) = f a * c := by
        rw [Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
        simp
      have hstar_single (a : ι) (c : ℂ) (i : ι) :
          star (Pi.single (M := fun _ => ℂ) a c i) = Pi.single (M := fun _ => ℂ) a (star c) i := by
        by_cases h : i = a
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      simp_rw [hstar_single, hsingle_r, hsingle_l, star_one, one_mul, mul_one]
      have hHqp : J q p = star (J p q) := by
        have := congrFun (congrFun hJ.isHermitian.eq q) p
        simpa [conjTranspose_apply] using this.symm
      rw [hHqp, star_mul']
      ring
    rw [hval, hz_mul, one_mul, hJpq_z, Complex.star_def, map_neg, Complex.conj_ofReal] at hquad
    have hre := (Complex.le_def.mp hquad).1
    simp only [Complex.zero_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
    linarith

/-- Entrywise norm bound for a PSD bipartite matrix with `partialTraceRight J = r • 1`. -/
private theorem norm_entry_le_of_posSemidef_partialTraceRight {dA dB : ℕ} [NeZero dA] [NeZero dB]
    {J : Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ}
    (hJ : J.PosSemidef) {r : ℝ}
    (htr : partialTraceRight J = (r : ℂ) • (1 : Matrix (ZMod dA) (ZMod dA) ℂ))
    (p q : ZMod dA × ZMod dB) :
    ‖J p q‖ ≤ r * (dA : ℝ) := by
  have hdiag_le (a : ZMod dA × ZMod dB) : (J a a).re ≤ r * (dA : ℝ) := by
    have htrJ : (J.trace).re = r * (dA : ℝ) := by
      have h1 : J.trace = (partialTraceRight J).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight_apply, Fintype.sum_prod_type]
      rw [h1, htr, trace_smul, trace_one, ZMod.card, smul_eq_mul]
      simp
    rw [← htrJ, Matrix.trace, Complex.re_sum]
    exact Finset.single_le_sum (fun b _ => (Complex.le_def.mp (hJ.diag_nonneg (i := b))).1)
      (Finset.mem_univ a)
  linarith [two_mul_norm_le_diag_add_of_posSemidef hJ p q, hdiag_le p, hdiag_le q]

/-- Optimal sampling overhead `γ_ε(ρ → σ) = inf {γ | HasApproxQuasiProbDecomp dA dB ρ σ ε γ}`
(`main.tex:866, 872, 878`). -/
noncomputable def physicalImplementabilityGammaApprox (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ) (ε : ℝ) : ℝ :=
  sInf {γ : ℝ | HasApproxQuasiProbDecomp dA dB ρ σ ε γ}

/-- Exact (`ε = 0`) optimal sampling overhead `γ(ρ → σ)` (`main.tex:866`). -/
noncomputable def physicalImplementabilityGamma (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ) : ℝ :=
  physicalImplementabilityGammaApprox dA dB ρ σ 0

/-- **Definition 2 (`def:phy implement`, `main.tex:866, 870, 878`)**: the `ε`-error physical
implementability `ν_ε(ρ → σ) = log₂ γ_ε(ρ → σ)`. -/
noncomputable def physicalImplementabilityApprox (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ) (ε : ℝ) : ℝ :=
  Real.logb 2 (physicalImplementabilityGammaApprox dA dB ρ σ ε)

/-- **Definition 2 (`def:phy implement`, `main.tex:866`)**: exact physical implementability
`ν(ρ → σ) = log₂ γ(ρ → σ)`. -/
noncomputable def physicalImplementability (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ) : ℝ :=
  physicalImplementabilityApprox dA dB ρ σ 0

/-- Semantic formula for `physicalImplementabilityApprox`. -/
theorem physicalImplementabilityApprox_eq_logb (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ) (ε : ℝ) :
    physicalImplementabilityApprox dA dB ρ σ ε =
      Real.logb 2 (physicalImplementabilityGammaApprox dA dB ρ σ ε) := by rfl

/-- Semantic `sInf` formula for `physicalImplementabilityGamma`. -/
theorem physicalImplementabilityGamma_eq_sInf (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ) :
    physicalImplementabilityGamma dA dB ρ σ =
      sInf {γ : ℝ | HasQuasiProbDecomp dA dB ρ σ γ} := by rfl

/-- Semantic formula for `physicalImplementability`. -/
theorem physicalImplementability_eq_logb (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ) :
    physicalImplementability dA dB ρ σ =
      Real.logb 2 (physicalImplementabilityGamma dA dB ρ σ) := by rfl

/-- **Compactness attainment**: whenever `HasApproxQuasiProbDecomp dA dB ρ σ ε γ₀` holds for some
`γ₀`, the infimum `γ_ε(ρ → σ)` is attained by an actual quasi-probability decomposition (justifying
writing `min` in Definition 2, `main.tex:866`). -/
theorem exists_attaining_approxQuasiProbDecomp {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hfeas : ∃ γ₀, HasApproxQuasiProbDecomp dA dB ρ σ ε γ₀) :
    HasApproxQuasiProbDecomp dA dB ρ σ ε (physicalImplementabilityGammaApprox dA dB ρ σ ε) := by
  obtain ⟨γ₀, hγ₀⟩ := hfeas
  set c₀ : ℝ := (γ₀ + 1) / 2
  have hsdp₀ : IsApproxSDPFeasible dA dB ρ σ ε c₀ :=
    (hasApproxQuasiProbDecomp_iff_sdpFeasible hdA hdB hρ hσ hε γ₀).mp hγ₀
  rcases hsdp₀ with ⟨J₁₀, J₂₀, hJ₁₀, hJ₂₀, htr₁₀, htr₂₀, hW₁₀, hW₂₀, hWsub₀, hlo_l₀, hlo_u₀⟩
  let M := Matrix (ZMod dA × ZMod dB) (ZMod dA × ZMod dB) ℂ
  let S : Set (ℝ × M × M) := { x |
    x.1 ≤ c₀ ∧
    x.2.1.PosSemidef ∧ x.2.2.PosSemidef ∧
    partialTraceRight x.2.1 = (x.1 : ℂ) • (1 : Matrix (ZMod dA) (ZMod dA) ℂ) ∧
    partialTraceRight x.2.2 = ((x.1 - 1 : ℝ) : ℂ) • (1 : Matrix (ZMod dA) (ZMod dA) ℂ) ∧
    (∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix x.2.1) v u) ∧
    (∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix x.2.2) v u) ∧
    (∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix (x.2.1 - x.2.2)) v u) ∧
    -((ε : ℂ) • (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) ≤
      partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) * (x.2.1 - x.2.2)) - σ ∧
    partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) * (x.2.1 - x.2.2)) - σ ≤
      (ε : ℂ) • (1 : Matrix (ZMod dB) (ZMod dB) ℂ) }
  have hS_ne : S.Nonempty :=
    ⟨(c₀, J₁₀, J₂₀), le_rfl, hJ₁₀, hJ₂₀, htr₁₀, htr₂₀, hW₁₀, hW₂₀, hWsub₀, hlo_l₀, hlo_u₀⟩
  -- Continuity helpers on the product topology of `Matrix`
  have hcont_entry (p q : ZMod dA × ZMod dB) : Continuous (fun J : M => J p q) :=
    (continuous_apply q).comp (continuous_apply p)
  have hcont_ptr : Continuous (partialTraceRight : M → Matrix (ZMod dA) (ZMod dA) ℂ) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    simp only [partialTraceRight_apply]
    fun_prop
  have hcont_ptl : Continuous (fun J : M =>
      partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) * J)) := by
    refine continuous_pi fun k => continuous_pi fun l => ?_
    have heq (J : M) :
        partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) * J) k l =
          ∑ i : ZMod dA, ∑ j : ZMod dA, ρ i j * J (i, k) (j, l) := by
      rw [← ofChoiMatrix_eq_partialTraceLeft, ofChoiMatrix_apply]
    simp_rw [heq]
    fun_prop
  have hcont_wig (v : ZMod dB × ZMod dB) (u : ZMod dA × ZMod dA) :
      Continuous (fun J : M => stochasticWignerMatrix dA dB (ofChoiMatrix J) v u) := by
    have heq (J : M) :
        stochasticWignerMatrix dA dB (ofChoiMatrix J) v u =
          ((dB : ℂ)⁻¹) * ∑ k : ZMod dB, ∑ l : ZMod dB,
            phaseSpacePoint dB v k l *
              ∑ i : ZMod dA, ∑ j : ZMod dA, phaseSpacePoint dA u i j * J (i, l) (j, k) := by
      rw [stochasticWignerMatrix_apply, wignerFunc_eq_trace, Matrix.trace]
      congr 1
      simp only [Matrix.diag_apply, Matrix.mul_apply, ofChoiMatrix_apply]
    simp_rw [heq]
    fun_prop
  have hclosed_nonnegC : IsClosed {z : ℂ | (0 : ℂ) ≤ z} := by
    have heq : {z : ℂ | (0 : ℂ) ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Complex.le_def, Complex.zero_re,
        Complex.zero_im, eq_comm]
    rw [heq]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have hS_closed : IsClosed S := by
    have hc1 : IsClosed {x : ℝ × M × M | x.1 ≤ c₀} :=
      isClosed_le continuous_fst continuous_const
    have hc2 : IsClosed {x : ℝ × M × M | x.2.1.PosSemidef} := by
      simpa only [← Matrix.nonneg_iff_posSemidef, Function.comp_apply] using
        isClosed_le (continuous_const : Continuous fun _ : ℝ × M × M => (0 : M))
          (continuous_fst.comp continuous_snd)
    have hc3 : IsClosed {x : ℝ × M × M | x.2.2.PosSemidef} := by
      simpa only [← Matrix.nonneg_iff_posSemidef, Function.comp_apply] using
        isClosed_le (continuous_const : Continuous fun _ : ℝ × M × M => (0 : M))
          (continuous_snd.comp continuous_snd)
    have hc4 : IsClosed {x : ℝ × M × M |
        partialTraceRight x.2.1 = (x.1 : ℂ) • (1 : Matrix (ZMod dA) (ZMod dA) ℂ)} :=
      isClosed_eq (hcont_ptr.comp (continuous_fst.comp continuous_snd))
        ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_const)
    have hc5 : IsClosed {x : ℝ × M × M |
        partialTraceRight x.2.2 = ((x.1 - 1 : ℝ) : ℂ) • (1 : Matrix (ZMod dA) (ZMod dA) ℂ)} :=
      isClosed_eq (hcont_ptr.comp (continuous_snd.comp continuous_snd))
        ((Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const)).smul
          continuous_const)
    have hc6 : IsClosed {x : ℝ × M × M |
        ∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix x.2.1) v u} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun u =>
        hclosed_nonnegC.preimage ((hcont_wig v u).comp (continuous_fst.comp continuous_snd))
    have hc7 : IsClosed {x : ℝ × M × M |
        ∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix x.2.2) v u} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun u =>
        hclosed_nonnegC.preimage ((hcont_wig v u).comp (continuous_snd.comp continuous_snd))
    have hc8 : IsClosed {x : ℝ × M × M |
        ∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB (ofChoiMatrix (x.2.1 - x.2.2)) v u} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun u =>
        hclosed_nonnegC.preimage ((hcont_wig v u).comp
          ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))
    have hcont_diff : Continuous (fun x : ℝ × M × M =>
        partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) * (x.2.1 - x.2.2)) - σ) :=
      (hcont_ptl.comp ((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd))).sub continuous_const
    have hc9 : IsClosed {x : ℝ × M × M |
        -((ε : ℂ) • (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) ≤
          partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) * (x.2.1 - x.2.2)) - σ} :=
      isClosed_le continuous_const hcont_diff
    have hc10 : IsClosed {x : ℝ × M × M |
        partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix (ZMod dB) (ZMod dB) ℂ)) * (x.2.1 - x.2.2)) - σ ≤
          (ε : ℂ) • (1 : Matrix (ZMod dB) (ZMod dB) ℂ)} :=
      isClosed_le hcont_diff continuous_const
    exact hc1.inter (hc2.inter (hc3.inter (hc4.inter (hc5.inter
      (hc6.inter (hc7.inter (hc8.inter (hc9.inter hc10))))))))
  -- Bounding compact box `Set.Icc 1 c₀ ×ˢ K ×ˢ K`
  let R : ℝ := c₀ * (dA : ℝ)
  let K : Set M := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) R
  have hK_compact : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) R
  have hbox_compact : IsCompact (Set.Icc (1 : ℝ) c₀ ×ˢ (K ×ˢ K)) :=
    isCompact_Icc.prod (hK_compact.prod hK_compact)
  have hS_sub : S ⊆ Set.Icc (1 : ℝ) c₀ ×ˢ (K ×ˢ K) := by
    intro ⟨c, J₁, J₂⟩ hx
    rcases hx with ⟨hc_le, hJ₁, hJ₂, htr₁, htr₂, hW₁, hW₂, hWsub, hlo_l, hlo_u⟩
    have hc_ge : 1 ≤ c := one_le_of_isApproxSDPFeasible
      ⟨J₁, J₂, hJ₁, hJ₂, htr₁, htr₂, hW₁, hW₂, hWsub, hlo_l, hlo_u⟩
    refine ⟨⟨hc_ge, hc_le⟩, ?_, ?_⟩
    · intro p _ q _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (norm_entry_le_of_posSemidef_partialTraceRight hJ₁ htr₁ p q)
        (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg dA))
    · intro p _ q _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (norm_entry_le_of_posSemidef_partialTraceRight hJ₂ htr₂ p q)
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg dA))
  have hS_compact : IsCompact S := hbox_compact.of_isClosed_subset hS_closed hS_sub
  obtain ⟨⟨c_min, J₁_min, J₂_min⟩, hmin_mem, hmin_isMin⟩ :=
    hS_compact.exists_isMinOn hS_ne continuous_fst.continuousOn
  have hsdp_min : IsApproxSDPFeasible dA dB ρ σ ε c_min :=
    ⟨J₁_min, J₂_min, hmin_mem.2.1, hmin_mem.2.2.1, hmin_mem.2.2.2.1, hmin_mem.2.2.2.2.1,
      hmin_mem.2.2.2.2.2.1, hmin_mem.2.2.2.2.2.2.1, hmin_mem.2.2.2.2.2.2.2.1,
      hmin_mem.2.2.2.2.2.2.2.2.1, hmin_mem.2.2.2.2.2.2.2.2.2⟩
  have hγ_min : HasApproxQuasiProbDecomp dA dB ρ σ ε (2 * c_min - 1) := by
    rw [hasApproxQuasiProbDecomp_iff_sdpFeasible hdA hdB hρ hσ hε]
    have hc : (2 * c_min - 1 + 1) / 2 = c_min := by ring
    rwa [hc]
  have hsInf_eq : physicalImplementabilityGammaApprox dA dB ρ σ ε = 2 * c_min - 1 := by
    rw [physicalImplementabilityGammaApprox]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨1, fun γ hγ => one_le_of_hasApproxQuasiProbDecomp hγ⟩ hγ_min
    · refine le_csInf ⟨γ₀, hγ₀⟩ fun γ hγ => ?_
      by_cases hle : γ ≤ γ₀
      · have hsdp_γ := (hasApproxQuasiProbDecomp_iff_sdpFeasible hdA hdB hρ hσ hε γ).mp hγ
        rcases hsdp_γ with ⟨J₁, J₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        have hmem : ((γ + 1) / 2, J₁, J₂) ∈ S :=
          ⟨by dsimp only [c₀]; linarith, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        have hc_le : c_min ≤ (γ + 1) / 2 := hmin_isMin hmem
        linarith
      · have hc_min_le : c_min ≤ c₀ := hmin_mem.1
        dsimp only [c₀] at hc_min_le
        linarith
  rwa [hsInf_eq]

/-! ### Core properties of physical implementability (`main.tex:878`) -/

/-- Whenever feasible, `1 ≤ γ_ε(ρ → σ)`. -/
theorem one_le_physicalImplementabilityGammaApprox {dA dB : ℕ} [NeZero dA] [NeZero dB]
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    {ε : ℝ} (hfeas : ∃ γ₀, HasApproxQuasiProbDecomp dA dB ρ σ ε γ₀) :
    1 ≤ physicalImplementabilityGammaApprox dA dB ρ σ ε :=
  le_csInf hfeas fun _ hγ => one_le_of_hasApproxQuasiProbDecomp hγ

/-- Whenever feasible, `0 ≤ ν_ε(ρ → σ)` (`main.tex:878`). -/
theorem physicalImplementabilityApprox_nonneg {dA dB : ℕ} [NeZero dA] [NeZero dB]
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    {ε : ℝ} (hfeas : ∃ γ₀, HasApproxQuasiProbDecomp dA dB ρ σ ε γ₀) :
    0 ≤ physicalImplementabilityApprox dA dB ρ σ ε := by
  rw [physicalImplementabilityApprox_eq_logb]
  exact Real.logb_nonneg (by norm_num) (one_le_physicalImplementabilityGammaApprox hfeas)

/-- The optimal SDP value equals `2 ^ ν_ε(ρ → σ)` (`main.tex:878`). -/
theorem rpow_physicalImplementabilityApprox {dA dB : ℕ} [NeZero dA] [NeZero dB]
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    {ε : ℝ} (hfeas : ∃ γ₀, HasApproxQuasiProbDecomp dA dB ρ σ ε γ₀) :
    (2 : ℝ) ^ physicalImplementabilityApprox dA dB ρ σ ε =
      physicalImplementabilityGammaApprox dA dB ρ σ ε := by
  rw [physicalImplementabilityApprox_eq_logb]
  exact Real.rpow_logb (by norm_num) (by norm_num)
    (lt_of_lt_of_le zero_lt_one (one_le_physicalImplementabilityGammaApprox hfeas))

/-- **Zero-cost characterization (`main.tex:878`)**: when feasible at tolerance `ε ≥ 0`,
`ν_ε(ρ → σ) = 0` if and only if there exists a physical `CPTP-PWP` channel `𝒩` with
`‖𝒩(ρ) - σ‖_∞ ≤ ε`. -/
theorem physicalImplementabilityApprox_eq_zero_iff {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hfeas : ∃ γ₀, HasApproxQuasiProbDecomp dA dB ρ σ ε γ₀) :
    physicalImplementabilityApprox dA dB ρ σ ε = 0 ↔
      ∃ N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ,
        IsCPTPPWP dA dB N ∧
        (open scoped Matrix.Norms.L2Operator in ‖N ρ - σ‖ ≤ ε) := by
  have hge1 : 1 ≤ physicalImplementabilityGammaApprox dA dB ρ σ ε :=
    one_le_physicalImplementabilityGammaApprox hfeas
  have hν_iff : physicalImplementabilityApprox dA dB ρ σ ε = 0 ↔
      physicalImplementabilityGammaApprox dA dB ρ σ ε = 1 := by
    constructor
    · intro h0
      have hrp := rpow_physicalImplementabilityApprox hfeas
      rw [h0, Real.rpow_zero] at hrp
      exact hrp.symm
    · intro h1
      rw [physicalImplementabilityApprox_eq_logb, h1, Real.logb_one]
  rw [hν_iff]
  constructor
  · intro h1
    have hatt := exists_attaining_approxQuasiProbDecomp hdA hdB hρ hσ hε hfeas
    rw [h1, hasApproxQuasiProbDecomp_iff_sdpFeasible hdA hdB hρ hσ hε] at hatt
    have hc : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
    rw [hc] at hatt
    rcases hatt with ⟨J₁, J₂, hJ₁, hJ₂, htr₁, htr₂, hW₁, _, _, hlo_l, hlo_u⟩
    have hJ₂_zero : J₂ = 0 := by
      have htr_zero : J₂.trace = 0 := by
        have h1 : J₂.trace = (partialTraceRight J₂).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight_apply,
            Fintype.sum_prod_type]
        rw [h1, htr₂]; simp
      exact hJ₂.trace_eq_zero_iff.mp htr_zero
    let N := ofChoiMatrix J₁
    refine ⟨N, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_ofChoiMatrix]; exact hJ₁
    · rw [isTracePreserving_iff_partialTraceRight_choiMatrix, choiMatrix_ofChoiMatrix, htr₁,
        Complex.ofReal_one, one_smul]
    · exact (isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA N).mpr hW₁
    · rw [hJ₂_zero, sub_zero, ← ofChoiMatrix_eq_partialTraceLeft] at hlo_l hlo_u
      have hNH : (N ρ - σ).IsHermitian := by
        have hHP : IsHermitianPreserving N :=
          (stochasticWignerMatrix_real_iff_isHermitianPreserving hdA hdB N).mp fun v u =>
            ((Complex.le_def.mp (hW₁ v u)).2).symm
        exact (isHermitianPreserving_iff.mp hHP ρ hρ.posSemidef.isHermitian).sub
          hσ.posSemidef.isHermitian
      exact (hermitian_l2_opNorm_le_iff_loewner hNH hε).mp ⟨hlo_l, hlo_u⟩
  · rintro ⟨N, hN, herr⟩
    have hdecomp1 : HasApproxQuasiProbDecomp dA dB ρ σ ε 1 := by
      refine ⟨1, fun _ => 1, fun _ => N, by simp, fun _ => hN, ?_, ?_, by simp⟩
      · simpa only [Fin.sum_univ_one, Complex.ofReal_one, one_smul] using hN.isCompletelyPWP
      · simpa only [Fin.sum_univ_one, Complex.ofReal_one, one_smul] using herr
    exact le_antisymm
      (csInf_le ⟨1, fun _ h => one_le_of_hasApproxQuasiProbDecomp h⟩ hdecomp1) hge1

/-- Exact (`ε = 0`) zero-cost characterization (`main.tex:878`): when `ℳ(σ) ≤ ℳ(ρ)`,
`ν(ρ → σ) = 0` iff there exists a physical `CPTP-PWP` channel `𝒩` with `𝒩(ρ) = σ`. -/
theorem physicalImplementability_eq_zero_iff {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hmana : magicMana dB σ ≤ magicMana dA ρ) :
    physicalImplementability dA dB ρ σ = 0 ↔
      ∃ N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ,
        IsCPTPPWP dA dB N ∧ N ρ = σ := by
  have hfeas : ∃ γ₀, HasApproxQuasiProbDecomp dA dB ρ σ 0 γ₀ :=
    (exists_exact_sdp_iff_magicMana_le hdA hdB hρ hσ).mpr hmana
  rw [physicalImplementability,
    physicalImplementabilityApprox_eq_zero_iff hdA hdB hρ hσ le_rfl hfeas]
  open scoped Matrix.Norms.L2Operator in
  simp only [norm_le_zero_iff, sub_eq_zero]

/-! ### Hoeffding sampling overhead bound (`main.tex:878`) -/

/-- Sampling probability mass function `p_j = |c_j| / γ` induced by a quasi-probability
decomposition with `γ = ∑ j, |c_j| > 0`. -/
noncomputable def quasiProbPMF {m : ℕ} (c : Fin m → ℝ) (hγ : 0 < ∑ j, |c j|) : PMF (Fin m) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (|c j| / ∑ i, |c i|)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (abs_nonneg _) (le_of_lt hγ)),
      ← Finset.sum_div, div_self (ne_of_gt hγ), ENNReal.ofReal_one])

/-- **Hoeffding sampling overhead bound (`main.tex:878`)**: given a quasi-probability decomposition
with weights `c : Fin m → ℝ`, `γ = ∑_j |c_j| = 2c - 1 > 0`, and bounded channel-expectation
outcomes `o : Fin m → ℝ` (`|o_j| ≤ 1`), drawing `S` independent samples from `quasiProbPMF c`
gives an unbiased signed estimator `X_k = γ · sign(c_{j_k}) · o_{j_k}` whose empirical average
deviates from `∑_j c_j o_j` by at least `ε` with probability at most `δ` whenever
`S ≥ 2 γ² log(2 / δ) / ε²`. -/
theorem quasiProb_hoeffding_sampling_bound {m S : ℕ} (c : Fin m → ℝ)
    (hγ : 0 < ∑ j, |c j|) (o : Fin m → ℝ) (ho : ∀ j, |o j| ≤ 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hS : 2 * (∑ j, |c j|) ^ 2 * Real.log (2 / δ) / ε ^ 2 ≤ S) :
    let γ : ℝ := ∑ j, |c j|
    let s : Fin m → ℝ := fun j => (if 0 ≤ c j then (1 : ℝ) else -1) * o j
    (Cslib.Probability.PMF.pi (fun _ : Fin S => quasiProbPMF c hγ)).toOuterMeasure
      {ω | ε ≤ |(∑ k : Fin S, γ * s (ω k)) / S - ∑ j, c j * o j|} ≤
        ENNReal.ofReal δ := by
  intro γ s
  have hγ_pos : 0 < γ := hγ
  have hs_le : ∀ j, |s j| ≤ 1 := fun j => by
    dsimp only [s]
    rw [abs_mul]
    have hsign : |(if 0 ≤ c j then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    rw [hsign, one_mul]
    exact ho j
  have hmean : ∑ j, (quasiProbPMF c hγ j).toReal * s j = (∑ j, c j * o j) / γ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpj : (quasiProbPMF c hγ j).toReal = |c j| / γ := by
      dsimp only [quasiProbPMF, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) (le_of_lt hγ_pos))
    rw [hpj]
    dsimp only [s]
    by_cases hcj : 0 ≤ c j
    · rw [ite_eq_left hcj, abs_of_nonneg hcj]; ring
    · rw [ite_eq_right hcj, abs_of_neg (lt_of_not_ge hcj)]; ring
  have hevent :
      {ω : Fin S → Fin m | ε ≤ |(∑ k : Fin S, γ * s (ω k)) / S - ∑ j, c j * o j|} =
        {ω : Fin S → Fin m | ε / γ ≤ |(∑ k : Fin S, s (ω k)) / S -
          ∑ j, (quasiProbPMF c hγ j).toReal * s j|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmean]
    have hscale :
        (∑ k : Fin S, γ * s (ω k)) / S - ∑ j, c j * o j =
          γ * ((∑ k : Fin S, s (ω k)) / S - (∑ j, c j * o j) / γ) := by
      rw [← Finset.mul_sum, mul_sub, mul_div_assoc, mul_div_cancel₀ _ (ne_of_gt hγ_pos)]
    rw [hscale, abs_mul, abs_of_pos hγ_pos, div_le_iff₀' hγ_pos]
  rw [hevent]
  refine (Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le
    (m := S) (quasiProbPMF c hγ) s hs_le (div_nonneg (le_of_lt hε) (le_of_lt hγ_pos))).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp_le : -((S : ℝ) * (ε / γ) ^ 2) / 2 ≤ -Real.log (2 / δ) := by
    have hεγ_pos : 0 < (ε / γ) ^ 2 := sq_pos_of_pos (div_pos hε hγ_pos)
    have h1 : 2 * Real.log (2 / δ) ≤ (S : ℝ) * (ε / γ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hS (le_of_lt hεγ_pos)
      have hlhs : 2 * γ ^ 2 * Real.log (2 / δ) / ε ^ 2 * (ε / γ) ^ 2 = 2 * Real.log (2 / δ) := by
        field_simp [ne_of_gt hε, ne_of_gt hγ_pos]
      rwa [hlhs] at hmul
    linarith
  calc 2 * Real.exp (-((S : ℝ) * (ε / γ) ^ 2) / 2)
      ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
    _ = 2 * (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ)]
    _ = δ := by field_simp [ne_of_gt hδ]

end Papers.arxiv_2405_17356
