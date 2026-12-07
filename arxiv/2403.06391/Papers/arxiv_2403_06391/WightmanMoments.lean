module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Towards verifications of
   Krylov complexity", arXiv:2403.06391 (v2), https://arxiv.org/abs/2403.06391v2, DOI:
   https://doi.org/10.1093/ptep/ptae073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06391.HeisenbergClosure
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

/-!
# General Wightman Inner Product and Exact Moment Formula for Unbounded Systems

Formalizes Section 6 (`\label{sec:mumother}`, `main.tex:1261-1624`) of Ryu Sasaki, *Towards
verifications of Krylov complexity* (`arXiv:2403.06391v2`):

1. Bounded-operator Wightman inner product (`\eqref{binn}`), conjugate and adjoint symmetry
   (`\eqref{bnorm}`), Liouville flip and `V† = ±V` vanishing (`\eqref{symmglip}`), plus the
   `2 × 2` counterexample for non-symmetric `(V, W)_ρ` (`main.tex:1318-1329`).
2. Boltzmann-damped Hilbert–Schmidt operators `boltzmannMatrixHS`, eigenbasis core
   double-commutator closure (`\eqref{Lmcom}`), Theorem 6.1 (`krylovMoment_wightman_exact`,
   `\eqref{3termb}`, `\eqref{finmumb}`, `\eqref{mainthb}`), and sharp
   geometric Lanczos stopping (`wightman_geometric_stopping`, separating `0 < μ₂ < λ²` at `O₂`
   from `μ₂ = λ²` at `O₁`).

All results are proved under standard Lean axioms.

## Source correspondence & errata

- `main.tex` `\label{sec:mumother}` (`main.tex:1261-1624`), `\eqref{binn}`, `\eqref{bnorm}`,
  `\eqref{symmglip}`, `\eqref{3termb}`--`\eqref{mainthb}`, and Theorem `\label{theo:mainb}`.
- Errata: none for lines `1261-1624`; `wightman_geometric_stopping` separates `0 < μ₂ < λ²`
  (stopping at `O₂`) from `μ₂ = λ²` (stopping at `O₁`).
-/

noncomputable section

open Complex Finset Matrix Polynomial Filter
open scoped ComplexConjugate InnerProductSpace ENNReal lp Topology

namespace Papers.arxiv_2403_06391

public section

section BoundedWightman

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded self-adjoint Hilbert–Schmidt diagonal operator `e_i ↦ w_i e_i` from an
`ℓ²`-summable real weight sequence `w`. -/
def boltzmannDiagOp (e : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hw : Summable fun i ↦ w i ^ 2) : H →L[ℂ] H :=
  e.columnOperator ⟨fun i ↦ (w i : ℂ) • e i, (memℓp_gen_iff (by norm_num)).2 <| hw.congr fun i ↦ by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      e.orthonormal.1 i, mul_one, sq_abs]⟩
lemma boltzmannDiagOp_def (e : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hw : Summable fun i ↦ w i ^ 2) :
    boltzmannDiagOp e w hw = e.columnOperator ⟨fun i ↦ (w i : ℂ) • e i,
      (memℓp_gen_iff (by norm_num)).2 <| hw.congr fun i ↦ by
        rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          e.orthonormal.1 i, mul_one, sq_abs]⟩ := by rfl
@[simp] lemma boltzmannDiagOp_apply_basis (e : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hw : Summable fun i ↦ w i ^ 2) (i : ι) :
    boltzmannDiagOp e w hw (e i) = (w i : ℂ) • e i := by
  rw [boltzmannDiagOp_def]; exact e.columnOperator_apply_self _ i

@[simp] lemma adjoint_boltzmannDiagOp (e : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hw : Summable fun i ↦ w i ^ 2) :
    ContinuousLinearMap.adjoint (boltzmannDiagOp e w hw) = boltzmannDiagOp e w hw := by
  have hon (j : ι) : ContinuousLinearMap.adjoint (boltzmannDiagOp e w hw) (e j) =
      boltzmannDiagOp e w hw (e j) := e.repr.injective <| by
    ext i; classical
    rw [e.repr_apply_apply, e.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
      boltzmannDiagOp_apply_basis, boltzmannDiagOp_apply_basis, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    rcases eq_or_ne i j with rfl | hij <;> [simp; simp [e.orthonormal.2 hij]]
  ext x; exact ((e.hasSum_repr x).mapL (ContinuousLinearMap.adjoint
      (boltzmannDiagOp e w hw))).unique <|
    ((e.hasSum_repr x).mapL (boltzmannDiagOp e w hw)).congr_fun fun j ↦ by simp [hon]
theorem isHilbertSchmidt_boltzmannDiagOp (e : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hw : Summable fun i ↦ w i ^ 2) : (boltzmannDiagOp e w hw).IsHilbertSchmidt := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ e,
    boltzmannDiagOp_def, e.hilbertSchmidtEnergy_columnOperator]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- Partition function `Z = ∑_{n=0}^∞ e^{-β E(n)}` (`\eqref{binn}`). -/
def boltzmannZ (β : ℝ) (E : ℕ → ℝ) : ℝ := ∑' n : ℕ, Real.exp (-β * E n)
lemma boltzmannZ_def (β : ℝ) (E : ℕ → ℝ) :
    boltzmannZ β E = ∑' n : ℕ, Real.exp (-β * E n) := by rfl
theorem boltzmannZ_pos {β : ℝ} {E : ℕ → ℝ}
    (hE : Summable fun n : ℕ ↦ Real.exp (-β * E n)) : 0 < boltzmannZ β E :=
  lt_of_lt_of_le (Real.exp_pos _) (hE.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)
theorem summable_exp_half_sq {β : ℝ} {E : ℕ → ℝ}
    (hE : Summable fun n : ℕ ↦ Real.exp (-β * E n)) :
    Summable fun n : ℕ ↦ Real.exp (-β * E n / 2) ^ 2 :=
  hE.congr fun n ↦ by rw [sq, ← Real.exp_add]; congr 1; ring
theorem operatorTrace_boltzmannHalf_comp_self (e : HilbertBasis ℕ ℂ H) {β : ℝ} {E : ℕ → ℝ}
    (hE : Summable fun n : ℕ ↦ Real.exp (-β * E n)) :
    let ρHalf := boltzmannDiagOp e (fun n ↦ Real.exp (-β * E n / 2)) (summable_exp_half_sq hE)
    (ρHalf ∘L ρHalf) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ∧
      (ρHalf ∘L ρHalf).operatorTrace = (boltzmannZ β E : ℂ) := by
  intro ρHalf; have hHS : ρHalf.IsHilbertSchmidt := isHilbertSchmidt_boltzmannDiagOp e _ _
  refine ⟨hHS.comp_mem_traceClass hHS, ?_⟩
  rw [show (ρHalf ∘L ρHalf).operatorTrace = ρHalf.hilbertSchmidtInner ρHalf from by
      rw [← ContinuousLinearMap.operatorTrace_adjoint_comp, adjoint_boltzmannDiagOp],
    ContinuousLinearMap.hilbertSchmidtInner_eq_tsum hHS hHS e,
    boltzmannZ_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [boltzmannDiagOp_apply_basis, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K, e.orthonormal.1 n]
  simp only [Complex.coe_algebraMap, one_pow, Complex.ofReal_one, mul_one, ← Complex.ofReal_mul,
    ← Real.exp_add]; congr 2; ring

/-- Wightman finite-temperature inner product
`(V, W)_β = Z⁻¹ Tr(e^{-β H / 2} V† e^{-β H / 2} W)` (`\eqref{binn}`). -/
def wightmanInner (ρHalf : H →L[ℂ] H) (Z : ℝ) (V W : H →L[ℂ] H) : ℂ :=
  ((Z⁻¹ : ℝ) : ℂ) * (ρHalf ∘L ContinuousLinearMap.adjoint V ∘L ρHalf ∘L W).operatorTrace
lemma wightmanInner_def (ρHalf : H →L[ℂ] H) (Z : ℝ) (V W : H →L[ℂ] H) :
    wightmanInner ρHalf Z V W =
      ((Z⁻¹ : ℝ) : ℂ) * (ρHalf ∘L ContinuousLinearMap.adjoint V ∘L ρHalf ∘L W).operatorTrace :=
  by rfl
private lemma wightman_traceClass_prod {ρHalf : H →L[ℂ] H} (hρ : ρHalf.IsHilbertSchmidt)
    (A B : H →L[ℂ] H) : (ρHalf ∘L A ∘L ρHalf ∘L B) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  simpa only [ContinuousLinearMap.comp_assoc] using
    (hρ.comp_right A).comp_mem_traceClass (hρ.comp_right B)
theorem wightmanInner_smul_right (ρHalf : H →L[ℂ] H) (Z : ℝ) (c : ℂ) (V W : H →L[ℂ] H) :
    wightmanInner ρHalf Z V (c • W) = c * wightmanInner ρHalf Z V W := by
  simp only [wightmanInner_def, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.operatorTrace_smul]; ring
theorem wightmanInner_smul_left (ρHalf : H →L[ℂ] H) (Z : ℝ) (c : ℂ) (V W : H →L[ℂ] H) :
    wightmanInner ρHalf Z (c • V) W = starRingEnd ℂ c * wightmanInner ρHalf Z V W := by
  simp only [wightmanInner_def, ContinuousLinearMap.adjoint.map_smulₛₗ,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.operatorTrace_smul]; ring
theorem wightmanInner_neg_left (ρHalf : H →L[ℂ] H) (Z : ℝ) (V W : H →L[ℂ] H) :
    wightmanInner ρHalf Z (-V) W = -wightmanInner ρHalf Z V W := by
  simpa using wightmanInner_smul_left ρHalf Z (-1 : ℂ) V W
theorem wightmanInner_neg_right (ρHalf : H →L[ℂ] H) (Z : ℝ) (V W : H →L[ℂ] H) :
    wightmanInner ρHalf Z V (-W) = -wightmanInner ρHalf Z V W := by
  simpa using wightmanInner_smul_right ρHalf Z (-1 : ℂ) V W
theorem wightmanInner_add_left {ρHalf : H →L[ℂ] H} (hρ : ρHalf.IsHilbertSchmidt) (Z : ℝ)
    (V₁ V₂ W : H →L[ℂ] H) : wightmanInner ρHalf Z (V₁ + V₂) W =
      wightmanInner ρHalf Z V₁ W + wightmanInner ρHalf Z V₂ W := by
  simp only [wightmanInner_def, map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  rw [ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (wightman_traceClass_prod hρ _ _)
    (wightman_traceClass_prod hρ _ _), mul_add]
theorem wightmanInner_add_right {ρHalf : H →L[ℂ] H} (hρ : ρHalf.IsHilbertSchmidt) (Z : ℝ)
    (V W₁ W₂ : H →L[ℂ] H) : wightmanInner ρHalf Z V (W₁ + W₂) =
      wightmanInner ρHalf Z V W₁ + wightmanInner ρHalf Z V W₂ := by
  simp only [wightmanInner_def, ContinuousLinearMap.comp_add]
  rw [ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (wightman_traceClass_prod hρ _ _)
    (wightman_traceClass_prod hρ _ _), mul_add]
theorem wightmanInner_sub_left {ρHalf : H →L[ℂ] H} (hρ : ρHalf.IsHilbertSchmidt) (Z : ℝ)
    (V₁ V₂ W : H →L[ℂ] H) : wightmanInner ρHalf Z (V₁ - V₂) W =
      wightmanInner ρHalf Z V₁ W - wightmanInner ρHalf Z V₂ W := by
  simp only [sub_eq_add_neg, wightmanInner_add_left hρ, wightmanInner_neg_left]
theorem wightmanInner_sub_right {ρHalf : H →L[ℂ] H} (hρ : ρHalf.IsHilbertSchmidt) (Z : ℝ)
    (V W₁ W₂ : H →L[ℂ] H) : wightmanInner ρHalf Z V (W₁ - W₂) =
      wightmanInner ρHalf Z V W₁ - wightmanInner ρHalf Z V W₂ := by
  simp only [sub_eq_add_neg, wightmanInner_add_right hρ, wightmanInner_neg_right]

/-- Conjugate symmetry `(V, W)_β = (W, V)_β^*` (`\eqref{bnorm}`). -/
theorem wightmanInner_conj_symm {ρHalf : H →L[ℂ] H} (hρ : ρHalf.IsHilbertSchmidt)
    (hρ_adj : ContinuousLinearMap.adjoint ρHalf = ρHalf) (Z : ℝ) (V W : H →L[ℂ] H) :
    wightmanInner ρHalf Z V W = starRingEnd ℂ (wightmanInner ρHalf Z W V) := by
  rw [wightmanInner_def, wightmanInner_def, map_mul, Complex.conj_ofReal, ← RCLike.star_def,
    ← ContinuousLinearMap.operatorTrace_adjoint]; congr 1
  have hT_tc : (ρHalf ∘L W ∘L ρHalf) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    simpa only [ContinuousLinearMap.comp_assoc] using (hρ.comp_right W).comp_mem_traceClass hρ
  rw [show ContinuousLinearMap.adjoint (ρHalf ∘L ContinuousLinearMap.adjoint W ∘L ρHalf ∘L V) =
        ContinuousLinearMap.adjoint V ∘L (ρHalf ∘L W ∘L ρHalf) by
      simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hρ_adj,
        ContinuousLinearMap.comp_assoc],
    ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hT_tc _]
  simpa only [ContinuousLinearMap.comp_assoc] using ((hρ.comp_right W).operatorTrace_comp_comm
    (hρ.comp_right (ContinuousLinearMap.adjoint V))).symm

/-- Adjoint symmetry `(V, W)_β = (W†, V†)_β` (`\eqref{bnorm}`). -/
theorem wightmanInner_adjoint_symm {ρHalf : H →L[ℂ] H} (hρ : ρHalf.IsHilbertSchmidt)
    (Z : ℝ) (V W : H →L[ℂ] H) :
    wightmanInner ρHalf Z V W =
      wightmanInner ρHalf Z (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint V) := by
  rw [wightmanInner_def, wightmanInner_def]; congr 1
  simpa only [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc] using
    (hρ.comp_right (ContinuousLinearMap.adjoint V)).operatorTrace_comp_comm (hρ.comp_right W)

/-- Liouville flip identity `(V, [H₀, W])_β = ([H₀, V], W)_β` when bounded self-adjoint `H₀`
commutes with `ρHalf` (`\eqref{Lflip}` for the Wightman inner product). -/
theorem wightmanInner_liouville_flip {ρHalf H0 : H →L[ℂ] H} (hρ : ρHalf.IsHilbertSchmidt)
    (hH0_adj : ContinuousLinearMap.adjoint H0 = H0) (hcomm : H0 ∘L ρHalf = ρHalf ∘L H0)
    (Z : ℝ) (V W : H →L[ℂ] H) :
    wightmanInner ρHalf Z V (H0 ∘L W - W ∘L H0) =
      wightmanInner ρHalf Z (H0 ∘L V - V ∘L H0) W := by
  have h1 : wightmanInner ρHalf Z V (H0 ∘L W) = wightmanInner ρHalf Z (H0 ∘L V) W := by
    rw [wightmanInner_def, wightmanInner_def]; congr 1
    simp only [ContinuousLinearMap.adjoint_comp, hH0_adj, ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc H0 ρHalf W, hcomm, ContinuousLinearMap.comp_assoc]
  have h2 : wightmanInner ρHalf Z V (W ∘L H0) = wightmanInner ρHalf Z (V ∘L H0) W := by
    rw [wightmanInner_def, wightmanInner_def]; congr 1
    have hc := ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass
      (wightman_traceClass_prod hρ (ContinuousLinearMap.adjoint V) W) H0
    rw [show ρHalf ∘L ContinuousLinearMap.adjoint V ∘L ρHalf ∘L (W ∘L H0) =
        (ρHalf ∘L ContinuousLinearMap.adjoint V ∘L ρHalf ∘L W) ∘L H0 by
        simp only [ContinuousLinearMap.comp_assoc], hc.symm]
    simp only [ContinuousLinearMap.adjoint_comp, hH0_adj, ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc H0 ρHalf, hcomm, ContinuousLinearMap.comp_assoc]
  rw [wightmanInner_sub_right hρ, wightmanInner_sub_left hρ, h1, h2]

/-- Vanishing of `(V, [H₀, V])_β` whenever `V† = ±V` (`\eqref{symmglip}`). -/
theorem wightmanInner_liouville_self_eq_zero {ρHalf H0 V : H →L[ℂ] H}
    (hρ : ρHalf.IsHilbertSchmidt) (hH0_adj : ContinuousLinearMap.adjoint H0 = H0)
    (hcomm : H0 ∘L ρHalf = ρHalf ∘L H0) (Z : ℝ)
    (hV : ContinuousLinearMap.adjoint V = V ∨ ContinuousLinearMap.adjoint V = -V) :
    wightmanInner ρHalf Z V (H0 ∘L V - V ∘L H0) = 0 := by
  have hflip : wightmanInner ρHalf Z V (H0 ∘L V - V ∘L H0) =
      -wightmanInner ρHalf Z V (H0 ∘L V - V ∘L H0) := by
    nth_rw 1 [wightmanInner_adjoint_symm hρ Z]
    simp only [map_sub, ContinuousLinearMap.adjoint_comp, hH0_adj]
    rcases hV with hV | hV
    · rw [hV, ← neg_sub (H0 ∘L V) (V ∘L H0), wightmanInner_neg_left,
        ← wightmanInner_liouville_flip hρ hH0_adj hcomm Z V V]
    · rw [hV, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_sub_neg,
        wightmanInner_neg_right, ← wightmanInner_liouville_flip hρ hH0_adj hcomm Z V V]
  have h0 := sub_eq_zero.mpr hflip; rw [sub_neg_eq_add, ← two_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left two_ne_zero

/-- Expansion of the bounded-operator Wightman inner product in an energy eigenbasis `e`. -/
theorem wightmanInner_eq_tsum_tsum (e : HilbertBasis ℕ ℂ H) {β : ℝ} {E : ℕ → ℝ}
    (hE : Summable fun n : ℕ ↦ Real.exp (-β * E n)) (Z : ℝ) (V W : H →L[ℂ] H) :
    let ρHalf := boltzmannDiagOp e (fun n ↦ Real.exp (-β * E n / 2)) (summable_exp_half_sq hE)
    wightmanInner ρHalf Z V W = ((Z⁻¹ : ℝ) : ℂ) *
      ∑' n : ℕ, ∑' l : ℕ, ((Real.exp (-β * (E n + E l) / 2) : ℝ) : ℂ) *
        (starRingEnd ℂ ⟪e l, V (e n)⟫_ℂ * ⟪e l, W (e n)⟫_ℂ) := by
  intro ρHalf
  have hρ : ρHalf.IsHilbertSchmidt := isHilbertSchmidt_boltzmannDiagOp e _ _
  have hρ_adj : ContinuousLinearMap.adjoint ρHalf = ρHalf := adjoint_boltzmannDiagOp e _ _
  rw [wightmanInner_def, show ρHalf ∘L ContinuousLinearMap.adjoint V ∘L ρHalf ∘L W =
      ContinuousLinearMap.adjoint (V ∘L ρHalf) ∘L (ρHalf ∘L W) by
      simp only [ContinuousLinearMap.adjoint_comp, hρ_adj, ContinuousLinearMap.comp_assoc],
    ContinuousLinearMap.operatorTrace_adjoint_comp,
    ContinuousLinearMap.hilbertSchmidtInner_eq_tsum (hρ.comp_left V) (hρ.comp_right W) e]
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [← e.tsum_inner_mul_inner ((V ∘L ρHalf) (e n)) ((ρHalf ∘L W) (e n))]
  refine tsum_congr fun l ↦ ?_; simp only [ContinuousLinearMap.comp_apply]
  nth_rw 1 [← inner_conj_symm]
  rw [boltzmannDiagOp_apply_basis, map_smul, inner_smul_right, map_mul, Complex.conj_ofReal,
    ← ContinuousLinearMap.adjoint_inner_left ρHalf, hρ_adj, boltzmannDiagOp_apply_basis,
    inner_smul_left, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3; ring

/-- Non-symmetric finite-temperature inner product `(V, W)_ρ = Z⁻¹ Tr(V† ρ₁ W ρ₂)`
(`main.tex:1321`). -/
def nonsymWightmanInner {N : ℕ} (ρ₁ ρ₂ : OpMat N) (Z : ℝ) (V W : OpMat N) : ℂ :=
  ((Z⁻¹ : ℝ) : ℂ) * (Vᴴ * ρ₁ * W * ρ₂).trace
lemma nonsymWightmanInner_def {N : ℕ} (ρ₁ ρ₂ : OpMat N) (Z : ℝ) (V W : OpMat N) :
    nonsymWightmanInner ρ₁ ρ₂ Z V W = ((Z⁻¹ : ℝ) : ℂ) * (Vᴴ * ρ₁ * W * ρ₂).trace := by rfl
theorem nonsymWightmanInner_conj_symm {N : ℕ} {ρ₁ ρ₂ : OpMat N}
    (hρ₁ : ρ₁.IsHermitian) (hρ₂ : ρ₂.IsHermitian) (Z : ℝ) (V W : OpMat N) :
    nonsymWightmanInner ρ₁ ρ₂ Z V W = starRingEnd ℂ (nonsymWightmanInner ρ₁ ρ₂ Z W V) := by
  rw [nonsymWightmanInner_def, nonsymWightmanInner_def, map_mul, Complex.conj_ofReal]; congr 1
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ₁.eq, hρ₂.eq,
    Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm ρ₂ (Vᴴ * (ρ₁ * W))]; simp only [Matrix.mul_assoc]
theorem nonsymWightmanInner_liouville_flip {N : ℕ} {H ρ₁ ρ₂ : OpMat N}
    (hH : H.IsHermitian) (hcomm₁ : H * ρ₁ = ρ₁ * H) (hcomm₂ : H * ρ₂ = ρ₂ * H)
    (Z : ℝ) (V W : OpMat N) :
    nonsymWightmanInner ρ₁ ρ₂ Z V (liouville H W) =
      nonsymWightmanInner ρ₁ ρ₂ Z (liouville H V) W := by
  rw [nonsymWightmanInner_def, nonsymWightmanInner_def]; congr 1
  simp only [liouville_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  rw [show (Vᴴ * ρ₁ * (H * W) * ρ₂).trace = (Vᴴ * H * ρ₁ * W * ρ₂).trace by
      simp [Matrix.mul_assoc, hcomm₁],
    show (Vᴴ * ρ₁ * (W * H) * ρ₂).trace = (H * Vᴴ * ρ₁ * W * ρ₂).trace by
      rw [show Vᴴ * ρ₁ * (W * H) * ρ₂ = (Vᴴ * ρ₁ * W * ρ₂) * H by
        simp [Matrix.mul_assoc, ← hcomm₂], Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]]

/-- Counterexample for non-symmetric inner products (`main.tex:1318-1329`): on `OpMat 1`, positive
diagonal `ρ₁ ≠ ρ₂` commuting with Hermitian `H = diag(0, 1)`, Hermitian `V = [[0, 1], [1, 0]]`,
and `W = ℒ V` satisfy both `(A, B)_ρ = (B, A)_ρ^*` and `(A, ℒ B)_ρ = (ℒ A, B)_ρ` for all `A, B`,
yet `(V, ℒ V)_ρ ≠ 0` and `(V, W)_ρ ≠ (W†, V†)_ρ`. -/
theorem exists_nonsymmetric_inner_flip_and_hermitian_nonzero :
    ∃ (H ρ₁ ρ₂ V W : OpMat 1) (Z : ℝ),
      0 < Z ∧ H.IsHermitian ∧ ρ₁.IsHermitian ∧ ρ₂.IsHermitian ∧
      (∀ i : Fin 2, 0 < (ρ₁ i i).re ∧ 0 < (ρ₂ i i).re) ∧
      ρ₁ ≠ ρ₂ ∧ H * ρ₁ = ρ₁ * H ∧ H * ρ₂ = ρ₂ * H ∧ V.IsHermitian ∧
      (∀ A B : OpMat 1,
        nonsymWightmanInner ρ₁ ρ₂ Z A B = starRingEnd ℂ (nonsymWightmanInner ρ₁ ρ₂ Z B A)) ∧
      (∀ A B : OpMat 1,
        nonsymWightmanInner ρ₁ ρ₂ Z A (liouville H B) =
          nonsymWightmanInner ρ₁ ρ₂ Z (liouville H A) B) ∧
      nonsymWightmanInner ρ₁ ρ₂ Z V (liouville H V) ≠ 0 ∧
      nonsymWightmanInner ρ₁ ρ₂ Z V W ≠ nonsymWightmanInner ρ₁ ρ₂ Z Wᴴ Vᴴ := by
  let H : OpMat 1 := realDiagOp fun x : Fin 2 ↦ if x.val = 0 then 0 else 1
  let ρ₁ : OpMat 1 := realDiagOp fun _ : Fin 2 ↦ 1
  let ρ₂ : OpMat 1 := realDiagOp fun x : Fin 2 ↦ if x.val = 0 then 1 else 2
  let V : OpMat 1 := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else (1 : ℂ)
  let W : OpMat 1 := liouville H V; let Z : ℝ := 3
  have hH : H.IsHermitian := realDiagOp_isHermitian _
  have hρ₁ : ρ₁.IsHermitian := realDiagOp_isHermitian _
  have hρ₂ : ρ₂.IsHermitian := realDiagOp_isHermitian _
  have hcomm (f : Fin 2 → ℝ) : H * realDiagOp f = realDiagOp f * H := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply]
  have hV : V.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  have hsym := nonsymWightmanInner_conj_symm hρ₁ hρ₂ Z
  have hVL : nonsymWightmanInner ρ₁ ρ₂ Z V W = ((-1 / 3 : ℝ) : ℂ) := by
    rw [nonsymWightmanInner_def, show W = H * V - V * H from liouville_def H V, hV.eq,
      show (V * ρ₁ * (H * V - V * H) * ρ₂).trace = (-1 : ℂ) by
        simp [Matrix.trace, H, ρ₁, ρ₂, V, Matrix.mul_apply, Fin.sum_univ_succ]; norm_num]
    norm_num [Z]
  have hVW_ne : nonsymWightmanInner ρ₁ ρ₂ Z V W ≠ nonsymWightmanInner ρ₁ ρ₂ Z Wᴴ Vᴴ := by
    have hW_adj : Wᴴ = -W := by simpa [W, hV.eq] using conjTranspose_liouville hH V
    have hWV : nonsymWightmanInner ρ₁ ρ₂ Z W V = ((-1 / 3 : ℝ) : ℂ) :=
      (starRingEnd ℂ).injective <| by rw [← hsym V W, hVL, Complex.conj_ofReal]
    rw [hVL, nonsymWightmanInner_def, Matrix.conjTranspose_conjTranspose, hV.eq,
      show W = -Wᴴ by rw [hW_adj, neg_neg], Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.trace_neg, mul_neg, ← nonsymWightmanInner_def, hWV]; norm_num
  exact ⟨H, ρ₁, ρ₂, V, W, Z, by norm_num [Z], hH, hρ₁, hρ₂,
    fun i ↦ by fin_cases i <;> simp [ρ₁, ρ₂],
    fun h ↦ by simpa [ρ₁, ρ₂] using congr_arg (fun M : OpMat 1 ↦ M 1 1) h,
    hcomm _, hcomm _, hV, hsym, nonsymWightmanInner_liouville_flip hH (hcomm _) (hcomm _) Z,
    by rw [← show W = liouville H V from rfl, hVL]; norm_num, hVW_ne⟩

end BoundedWightman

section BoltzmannMatrixHS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_exp_quarter_mul_sq (β a b : ℝ) (z : ℂ) :
    ‖((Real.exp (-β * (a + b) / 4) : ℝ) : ℂ) * z‖ ^ 2 =
      Real.exp (-β * (a + b) / 2) * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
    sq, ← Real.exp_add]; congr 2; ring
theorem summable_boltzmannMatrix_col (β : ℝ) (E : ℕ → ℝ) (M : ℕ → ℕ → ℂ)
    (hM : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M p.1 p.2‖ ^ 2)
    (n : ℕ) :
    Summable fun l : ℕ ↦ ‖((Real.exp (-β * (E l + E n) / 4) : ℝ) : ℂ) * M l n‖ ^ 2 :=
  (hM.comp_injective (i := fun l : ℕ ↦ (l, n)) fun _ _ h ↦ (Prod.ext_iff.mp h).1).congr
    fun l ↦ (norm_exp_quarter_mul_sq β (E l) (E n) (M l n)).symm
lemma memLp2_boltz {β : ℝ} {E : ℕ → ℝ} {M : ℕ → ℕ → ℂ}
    (hM : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M p.1 p.2‖ ^ 2)
    (n : ℕ) : Memℓp (fun l ↦ ((Real.exp (-β * (E l + E n) / 4) : ℝ) : ℂ) * M l n) 2 :=
  (memℓp_gen_iff (by norm_num)).2 <| by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using summable_boltzmannMatrix_col β E M hM n
omit [CompleteSpace H] in
theorem summable_boltzmannMatrix_cols_norm_sq (e : HilbertBasis ℕ ℂ H) (β : ℝ) (E : ℕ → ℝ)
    (M : ℕ → ℕ → ℂ)
    (hM : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M p.1 p.2‖ ^ 2) :
    Summable fun n : ℕ ↦ ‖e.repr.symm ⟨_, memLp2_boltz hM n⟩‖ ^ 2 := by
  refine ((summable_prod_of_nonneg fun p ↦
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _) : _).1 hM.prod_symm).2.congr fun n ↦ ?_
  have hv := lp.hasSum_norm (p := 2) (by norm_num) ⟨_, memLp2_boltz hM n⟩
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hv
  rw [e.repr.symm.norm_map, ← hv.tsum_eq]
  exact tsum_congr fun l ↦ (norm_exp_quarter_mul_sq β (E l) (E n) (M l n)).symm

/-- Boltzmann-damped Hilbert–Schmidt operator `D_β(M)` with matrix elements
`⟨e_l | D_β(M) | e_n⟩ = e^{-β (E(l) + E(n)) / 4} M_{l, n}` via `HilbertBasis.columnOperator`. -/
def boltzmannMatrixHS (e : HilbertBasis ℕ ℂ H) (β : ℝ) (E : ℕ → ℝ) (M : ℕ → ℕ → ℂ)
    (hM : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M p.1 p.2‖ ^ 2) :
    H →L[ℂ] H :=
  e.columnOperator ⟨fun n ↦ e.repr.symm ⟨_, memLp2_boltz hM n⟩,
    (memℓp_gen_iff (by norm_num)).2 <| by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        summable_boltzmannMatrix_cols_norm_sq e β E M hM⟩
lemma boltzmannMatrixHS_def (e : HilbertBasis ℕ ℂ H) (β : ℝ) (E : ℕ → ℝ) (M : ℕ → ℕ → ℂ)
    (hM : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M p.1 p.2‖ ^ 2) :
    boltzmannMatrixHS e β E M hM = e.columnOperator ⟨fun n ↦ e.repr.symm ⟨_, memLp2_boltz hM n⟩,
      (memℓp_gen_iff (by norm_num)).2 <| by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          summable_boltzmannMatrix_cols_norm_sq e β E M hM⟩ := by rfl
@[simp] lemma inner_basis_boltzmannMatrixHS_apply_basis (e : HilbertBasis ℕ ℂ H) (β : ℝ)
    (E : ℕ → ℝ) (M : ℕ → ℕ → ℂ)
    (hM : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M p.1 p.2‖ ^ 2)
    (l n : ℕ) :
    ⟪e l, boltzmannMatrixHS e β E M hM (e n)⟫_ℂ =
      ((Real.exp (-β * (E l + E n) / 4) : ℝ) : ℂ) * M l n := by
  rw [boltzmannMatrixHS_def, e.columnOperator_apply_self, ← e.repr_apply_apply]
  change (e.repr (e.repr.symm _)) l = _; rw [e.repr.apply_symm_apply]
theorem isHilbertSchmidt_boltzmannMatrixHS (e : HilbertBasis ℕ ℂ H) (β : ℝ) (E : ℕ → ℝ)
    (M : ℕ → ℕ → ℂ)
    (hM : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M p.1 p.2‖ ^ 2) :
    (boltzmannMatrixHS e β E M hM).IsHilbertSchmidt := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ e,
    boltzmannMatrixHS_def, e.hilbertSchmidtEnergy_columnOperator]
  exact ENNReal.pow_ne_top eNorm_ne_top
theorem adjoint_boltzmannMatrixHS_comp_mem_traceClass (e : HilbertBasis ℕ ℂ H) (β : ℝ)
    (E : ℕ → ℝ) (M₁ M₂ : ℕ → ℕ → ℂ)
    (hM₁ : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M₁ p.1 p.2‖ ^ 2)
    (hM₂ : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M₂ p.1 p.2‖ ^ 2) :
    (ContinuousLinearMap.adjoint (boltzmannMatrixHS e β E M₁ hM₁) ∘L
        boltzmannMatrixHS e β E M₂ hM₂) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  (isHilbertSchmidt_boltzmannMatrixHS e β E M₁ hM₁).adjoint.comp_mem_traceClass
    (isHilbertSchmidt_boltzmannMatrixHS e β E M₂ hM₂)
theorem summable_boltzmannMatrix_prod (β : ℝ) (E : ℕ → ℝ) (M₁ M₂ : ℕ → ℕ → ℂ)
    (hM₁ : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M₁ p.1 p.2‖ ^ 2)
    (hM₂ : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M₂ p.1 p.2‖ ^ 2) :
    Summable fun p : ℕ × ℕ ↦ ((Real.exp (-β * (E p.1 + E p.2) / 2) : ℝ) : ℂ) *
      (starRingEnd ℂ (M₁ p.1 p.2) * M₂ p.1 p.2) := by
  refine .of_norm_bounded (g := fun p : ℕ × ℕ ↦ (Real.exp (-β * (E p.1 + E p.2) / 2) *
      ‖M₁ p.1 p.2‖ ^ 2 + Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M₂ p.1 p.2‖ ^ 2) / 2)
    ((hM₁.add hM₂).div_const 2) fun p ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Complex.star_def, norm_star]
  nlinarith [Real.exp_pos (-β * (E p.1 + E p.2) / 2), sq_nonneg (‖M₁ p.1 p.2‖ - ‖M₂ p.1 p.2‖)]

theorem operatorTrace_adjoint_boltzmannMatrixHS_comp (e : HilbertBasis ℕ ℂ H) (β : ℝ) (E : ℕ → ℝ)
    (M₁ M₂ : ℕ → ℕ → ℂ)
    (hM₁ : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M₁ p.1 p.2‖ ^ 2)
    (hM₂ : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M₂ p.1 p.2‖ ^ 2) :
    (ContinuousLinearMap.adjoint (boltzmannMatrixHS e β E M₁ hM₁) ∘L
        boltzmannMatrixHS e β E M₂ hM₂).operatorTrace =
      ∑' n : ℕ, ∑' l : ℕ, ((Real.exp (-β * (E l + E n) / 2) : ℝ) : ℂ) *
        (starRingEnd ℂ (M₁ l n) * M₂ l n) := by
  rw [ContinuousLinearMap.operatorTrace_adjoint_comp,
    ContinuousLinearMap.hilbertSchmidtInner_eq_tsum
      (isHilbertSchmidt_boltzmannMatrixHS e β E M₁ hM₁)
      (isHilbertSchmidt_boltzmannMatrixHS e β E M₂ hM₂) e]
  refine tsum_congr fun n ↦ ?_; rw [← e.tsum_inner_mul_inner _ _]; refine tsum_congr fun l ↦ ?_
  nth_rw 1 [← inner_conj_symm]
  rw [inner_basis_boltzmannMatrixHS_apply_basis, inner_basis_boltzmannMatrixHS_apply_basis,
    map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3; ring
theorem operatorTrace_adjoint_boltzmannMatrixHS_comp_prod (e : HilbertBasis ℕ ℂ H) (β : ℝ)
    (E : ℕ → ℝ) (M₁ M₂ : ℕ → ℕ → ℂ)
    (hM₁ : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M₁ p.1 p.2‖ ^ 2)
    (hM₂ : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M₂ p.1 p.2‖ ^ 2) :
    (ContinuousLinearMap.adjoint (boltzmannMatrixHS e β E M₁ hM₁) ∘L
        boltzmannMatrixHS e β E M₂ hM₂).operatorTrace =
      ∑' p : ℕ × ℕ, ((Real.exp (-β * (E p.1 + E p.2) / 2) : ℝ) : ℂ) *
        (starRingEnd ℂ (M₁ p.1 p.2) * M₂ p.1 p.2) := by
  rw [operatorTrace_adjoint_boltzmannMatrixHS_comp, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact ((summable_boltzmannMatrix_prod β E M₁ M₂ hM₁ hM₂).prod_symm.tsum_prod).symm
theorem boltzmannMatrixHS_eq_zero_iff (e : HilbertBasis ℕ ℂ H) (β : ℝ) (E : ℕ → ℝ)
    (M : ℕ → ℕ → ℂ)
    (hM : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖M p.1 p.2‖ ^ 2) :
    boltzmannMatrixHS e β E M hM = 0 ↔ ∀ l n : ℕ, M l n = 0 := by
  refine ⟨fun h0 l n ↦ ?_, fun h0 ↦ ?_⟩
  · have h := congr_arg (fun T : H →L[ℂ] H ↦ ⟪e l, T (e n)⟫_ℂ) h0
    simp only [inner_basis_boltzmannMatrixHS_apply_basis, zero_apply, inner_zero_right,
      mul_eq_zero] at h
    exact h.resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  · rw [boltzmannMatrixHS_def, e.columnOperator_eq_iff]; intro n; apply e.repr.injective; ext l
    rw [zero_apply, map_zero, e.repr.apply_symm_apply]; simp [h0 l n]

end BoltzmannMatrixHS

section CoreEigenbasisClosure

/-- Matrix element `⟨l | T | n⟩` of a core operator `T : Module.End ℂ (ℕ →₀ ℂ)`. -/
def coreMat (T : Module.End ℂ (ℕ →₀ ℂ)) (l n : ℕ) : ℂ := T (Finsupp.single n 1) l
lemma coreMat_def (T : Module.End ℂ (ℕ →₀ ℂ)) (l n : ℕ) :
    coreMat T l n = T (Finsupp.single n 1) l := by rfl
@[simp] lemma coreMat_zero (l n : ℕ) : coreMat 0 l n = 0 := by simp [coreMat_def]
@[simp] lemma coreMat_one (l n : ℕ) : coreMat 1 l n = if l = n then 1 else 0 := by
  simp [coreMat_def, Finsupp.single_apply, eq_comm]
@[simp] lemma coreMat_add (S T : Module.End ℂ (ℕ →₀ ℂ)) (l n : ℕ) :
    coreMat (S + T) l n = coreMat S l n + coreMat T l n := by simp [coreMat_def]
@[simp] lemma coreMat_sub (S T : Module.End ℂ (ℕ →₀ ℂ)) (l n : ℕ) :
    coreMat (S - T) l n = coreMat S l n - coreMat T l n := by simp [coreMat_def]
@[simp] lemma coreMat_neg (T : Module.End ℂ (ℕ →₀ ℂ)) (l n : ℕ) :
    coreMat (-T) l n = -coreMat T l n := by simp [coreMat_def]
@[simp] lemma coreMat_smul (c : ℂ) (T : Module.End ℂ (ℕ →₀ ℂ)) (l n : ℕ) :
    coreMat (c • T) l n = c * coreMat T l n := by simp [coreMat_def]
lemma coreEnd_ext_coreMat {S T : Module.End ℂ (ℕ →₀ ℂ)}
    (h : ∀ l n : ℕ, coreMat S l n = coreMat T l n) : S = T := by
  refine Finsupp.lhom_ext fun n c ↦ ?_
  rw [show Finsupp.single n c = c • Finsupp.single n (1 : ℂ) by simp, map_smul, map_smul]
  congr 1; ext l; exact h l n
/-- Diagonal core operator `|n⟩ ↦ f(n) |n⟩` on `ℕ →₀ ℂ`. -/
def diagCore (f : ℕ → ℂ) : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lift (ℕ →₀ ℂ) ℂ ℕ fun n ↦ f n • Finsupp.single n 1
lemma diagCore_def (f : ℕ → ℂ) :
    diagCore f = Finsupp.lift (ℕ →₀ ℂ) ℂ ℕ fun n ↦ f n • Finsupp.single n 1 := by rfl
@[simp] lemma diagCore_apply_single (f : ℕ → ℂ) (n : ℕ) :
    diagCore f (Finsupp.single n 1) = f n • Finsupp.single n 1 := by
  rw [diagCore_def, Finsupp.lift_apply, Finsupp.sum_single_index (by simp), one_smul]
lemma diagCore_apply_eval (f : ℕ → ℂ) (v : ℕ →₀ ℂ) (l : ℕ) : diagCore f v l = f l * v l := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add a b g _ _ ih =>
      rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ih,
        show Finsupp.single a b = b • Finsupp.single a (1 : ℂ) by simp, map_smul,
        diagCore_apply_single, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply]
      rcases eq_or_ne a l with rfl | hla <;> [simp; simp [hla]]; ring
@[simp] lemma coreMat_diagCore (f : ℕ → ℂ) (l n : ℕ) :
    coreMat (diagCore f) l n = if l = n then f n else 0 := by
  rw [coreMat_def, diagCore_apply_eval, Finsupp.single_apply]
  rcases eq_or_ne l n with rfl | h <;> [simp; simp [h, Ne.symm]]
lemma coreMat_comp_diagCore (T : Module.End ℂ (ℕ →₀ ℂ)) (f : ℕ → ℂ) (l n : ℕ) :
    coreMat (T ∘ₗ diagCore f) l n = coreMat T l n * f n := by
  rw [coreMat_def, LinearMap.comp_apply, diagCore_apply_single, map_smul, Finsupp.smul_apply,
    smul_eq_mul, ← coreMat_def, mul_comm]
lemma coreMat_diagCore_comp (f : ℕ → ℂ) (T : Module.End ℂ (ℕ →₀ ℂ)) (l n : ℕ) :
    coreMat (diagCore f ∘ₗ T) l n = f l * coreMat T l n := by
  rw [coreMat_def, LinearMap.comp_apply, diagCore_apply_eval, coreMat_def]
lemma diagCore_add (f g : ℕ → ℂ) : diagCore (fun n ↦ f n + g n) = diagCore f + diagCore g :=
  coreEnd_ext_coreMat fun _ _ ↦ by simp only [coreMat_diagCore, coreMat_add]; split_ifs <;> ring
lemma diagCore_smul (c : ℂ) (f : ℕ → ℂ) : diagCore (fun n ↦ c * f n) = c • diagCore f :=
  coreEnd_ext_coreMat fun _ _ ↦ by simp only [coreMat_diagCore, coreMat_smul]; split_ifs <;> ring
lemma diagCore_mul (f g : ℕ → ℂ) : diagCore (fun n ↦ f n * g n) = diagCore f ∘ₗ diagCore g :=
  coreEnd_ext_coreMat fun _ _ ↦ by
    simp only [coreMat_diagCore, coreMat_comp_diagCore]; split_ifs <;> ring
lemma diagCore_one : diagCore (fun _ ↦ (1 : ℂ)) = 1 := coreEnd_ext_coreMat fun _ _ ↦ by simp
theorem aeval_diagCore (E : ℕ → ℝ) (P : ℝ[X]) :
    Polynomial.aeval (diagCore fun n ↦ (E n : ℂ)) P =
      diagCore fun n ↦ ((P.eval (E n) : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [map_add, Polynomial.eval_add, Complex.ofReal_add, ihp, ihq, ← diagCore_add]
  | monomial k a =>
      have hpow : (diagCore fun n ↦ (E n : ℂ)) ^ k = diagCore fun n ↦ ((E n : ℂ) ^ k) :=
        Nat.rec (by simp [diagCore_one]) (fun _ ihk ↦ by
          rw [pow_succ, ihk, Module.End.mul_eq_comp, ← diagCore_mul]; rfl) k
      rw [Polynomial.aeval_monomial, hpow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, ← IsScalarTower.algebraMap_smul ℂ a, Complex.coe_algebraMap, ← diagCore_smul]
      congr 1; ext n; simp [Polynomial.eval_monomial]

/-- Symmetric tridiagonal core operator `|n⟩ ↦ B_n |n⟩ + off_n |n+1⟩ + off_{n-1} |n-1⟩`. -/
def tridiagCore (B off : ℕ → ℝ) : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lift (ℕ →₀ ℂ) ℂ ℕ fun n ↦
    (B n : ℂ) • Finsupp.single n 1 + (off n : ℂ) • Finsupp.single (n + 1) 1 +
      if 1 ≤ n then (off (n - 1) : ℂ) • Finsupp.single (n - 1) 1 else 0
lemma tridiagCore_def (B off : ℕ → ℝ) :
    tridiagCore B off =
      Finsupp.lift (ℕ →₀ ℂ) ℂ ℕ fun n ↦
        (B n : ℂ) • Finsupp.single n 1 + (off n : ℂ) • Finsupp.single (n + 1) 1 +
          if 1 ≤ n then (off (n - 1) : ℂ) • Finsupp.single (n - 1) 1 else 0 := by rfl
/-- Tridiagonal matrix-element specification for an eigenbasis core operator `T`. -/
def IsTridiagCoreMat (T : Module.End ℂ (ℕ →₀ ℂ)) (B off : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, coreMat T n n = (B n : ℂ)) ∧ (∀ n : ℕ, coreMat T (n + 1) n = (off n : ℂ)) ∧
    (∀ n : ℕ, coreMat T n (n + 1) = (off n : ℂ)) ∧
    (∀ l n : ℕ, l ≠ n → l ≠ n + 1 → n ≠ l + 1 → coreMat T l n = 0)
lemma isTridiagCoreMat_iff (T : Module.End ℂ (ℕ →₀ ℂ)) (B off : ℕ → ℝ) :
    IsTridiagCoreMat T B off ↔
      (∀ n : ℕ, coreMat T n n = (B n : ℂ)) ∧ (∀ n : ℕ, coreMat T (n + 1) n = (off n : ℂ)) ∧
        (∀ n : ℕ, coreMat T n (n + 1) = (off n : ℂ)) ∧
        (∀ l n : ℕ, l ≠ n → l ≠ n + 1 → n ≠ l + 1 → coreMat T l n = 0) := by rfl
theorem tridiagCore_isTridiagCoreMat (B off : ℕ → ℝ) :
    IsTridiagCoreMat (tridiagCore B off) B off := by
  have heval (l n : ℕ) : coreMat (tridiagCore B off) l n =
      (if l = n then (B n : ℂ) else 0) + (if l = n + 1 then (off n : ℂ) else 0) +
        (if n = l + 1 then (off l : ℂ) else 0) := by
    rw [coreMat_def, tridiagCore_def, Finsupp.lift_apply, Finsupp.sum_single_index (by simp),
      one_smul, Finsupp.add_apply, Finsupp.add_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    congr 1; · congr 1 <;> simp [eq_comm]
    · rcases eq_or_ne n (l + 1) with rfl | h2
      · simp
      · by_cases hn1 : 1 ≤ n <;> [simp [hn1, h2, show n - 1 ≠ l by omega]; simp [hn1, h2]]
  exact ⟨fun n ↦ by simp [heval n n], fun n ↦ by simp [heval (n + 1) n, show n ≠ n + 2 by omega],
    fun n ↦ by simp [heval n (n + 1), show n ≠ n + 2 by omega],
    fun l n h0 h1 h2 ↦ by simp [heval l n, h0, h1, h2]⟩

/-- Core Liouville superoperator `ℒ(T) = [H, T]` via `QuantumInformation.commutatorOp`. -/
abbrev coreLiouville (H T : Module.End ℂ (ℕ →₀ ℂ)) : Module.End ℂ (ℕ →₀ ℂ) :=
  QuantumInformation.commutatorOp H T
lemma coreLiouville_def (H T : Module.End ℂ (ℕ →₀ ℂ)) :
    coreLiouville H T = H ∘ₗ T - T ∘ₗ H := QuantumInformation.commutatorOp_def H T
/-- `coreLiouville H` as a `ℂ`-linear endomorphism of `Module.End ℂ (ℕ →₀ ℂ)`. -/
def coreLiouvilleLM (H : Module.End ℂ (ℕ →₀ ℂ)) :
    Module.End ℂ (ℕ →₀ ℂ) →ₗ[ℂ] Module.End ℂ (ℕ →₀ ℂ) where
  toFun := coreLiouville H
  map_add' _ _ := by simp only [coreLiouville_def, LinearMap.comp_add, LinearMap.add_comp]; abel
  map_smul' _ _ := by
    simp only [coreLiouville_def, LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply,
      smul_sub]
@[simp] lemma coreLiouvilleLM_apply (H T : Module.End ℂ (ℕ →₀ ℂ)) :
    coreLiouvilleLM H T = coreLiouville H T := by rfl
/-- `m`-th iterate `ℒ^m(T)` of the core Liouville superoperator. -/
def coreLiouvillePow (H : Module.End ℂ (ℕ →₀ ℂ)) (m : ℕ) (T : Module.End ℂ (ℕ →₀ ℂ)) :
    Module.End ℂ (ℕ →₀ ℂ) := (coreLiouville H)^[m] T
@[simp] lemma coreLiouvillePow_zero (H T : Module.End ℂ (ℕ →₀ ℂ)) :
    coreLiouvillePow H 0 T = T := by rfl
@[simp] lemma coreLiouvillePow_succ (H : Module.End ℂ (ℕ →₀ ℂ)) (m : ℕ)
    (T : Module.End ℂ (ℕ →₀ ℂ)) :
    coreLiouvillePow H (m + 1) T = coreLiouville H (coreLiouvillePow H m T) :=
  Function.iterate_succ_apply' (coreLiouville H) m T
lemma coreLiouvillePow_smul (H : Module.End ℂ (ℕ →₀ ℂ)) (m : ℕ) (c : ℂ)
    (T : Module.End ℂ (ℕ →₀ ℂ)) :
    coreLiouvillePow H m (c • T) = c • coreLiouvillePow H m T := by
  induction m with
  | zero => simp
  | succ m ih => rw [coreLiouvillePow_succ, ih, ← coreLiouvilleLM_apply, map_smul,
      coreLiouvilleLM_apply, ← coreLiouvillePow_succ]
lemma coreMat_liouville_diagCore (E : ℕ → ℝ) (T : Module.End ℂ (ℕ →₀ ℂ)) (l n : ℕ) :
    coreMat (coreLiouville (diagCore fun k ↦ (E k : ℂ)) T) l n =
      ((E l - E n : ℝ) : ℂ) * coreMat T l n := by
  rw [coreLiouville_def, coreMat_sub, coreMat_diagCore_comp, coreMat_comp_diagCore,
    Complex.ofReal_sub]; ring
lemma coreMat_liouvillePow_diagCore (E : ℕ → ℝ) (m : ℕ) (T : Module.End ℂ (ℕ →₀ ℂ)) (l n : ℕ) :
    coreMat (coreLiouvillePow (diagCore fun k ↦ (E k : ℂ)) m T) l n =
      ((E l - E n : ℝ) : ℂ) ^ m * coreMat T l n := by
  induction m with
  | zero => simp
  | succ m ih => rw [coreLiouvillePow_succ, coreMat_liouville_diagCore, ih, pow_succ']; ring
private lemma coreLiouville_comp_aeval (E : ℕ → ℝ) (T : Module.End ℂ (ℕ →₀ ℂ)) (P : ℝ[X]) :
    let H := diagCore fun k ↦ (E k : ℂ)
    coreLiouville H (T ∘ₗ Polynomial.aeval H P) = coreLiouville H T ∘ₗ Polynomial.aeval H P := by
  intro H; refine coreEnd_ext_coreMat fun l n ↦ ?_; dsimp only [H]
  rw [aeval_diagCore, coreMat_liouville_diagCore, coreMat_comp_diagCore, coreMat_comp_diagCore,
    coreMat_liouville_diagCore]; ring
private lemma coreLiouville_aeval_eq_zero (E : ℕ → ℝ) (P : ℝ[X]) :
    let H := diagCore fun k ↦ (E k : ℂ)
    coreLiouville H (Polynomial.aeval H P) = 0 := by
  intro H; refine coreEnd_ext_coreMat fun l n ↦ ?_
  simp only [H, aeval_diagCore, coreMat_liouville_diagCore, coreMat_diagCore, coreMat_zero]
  split_ifs with h <;> simp [h]

/-- Core double-commutator relation (`\eqref{twocom}`, `\eqref{Ltwocom}`) on `ℕ →₀ ℂ` from a
symmetric tridiagonal eigenbasis action and quadratic roots `α₊, α₋`. -/
theorem core_twocom_of_tridiag {η_core : Module.End ℂ (ℕ →₀ ℂ)} {E B off ap am : ℕ → ℝ}
    {R0 R1 Rm1 : ℝ[X]} (hη : IsTridiagCoreMat η_core B off)
    (hsum : ∀ n : ℕ, ap n + am n = R1.eval (E n))
    (hprod : ∀ n : ℕ, ap n * am n = -R0.eval (E n))
    (halp : ∀ n : ℕ, E (n + 1) - E n = ap n)
    (halm : ∀ n : ℕ, 1 ≤ n → E (n - 1) - E n = am n)
    (hR_diag : ∀ n : ℕ, R0.eval (E n) * B n = -Rm1.eval (E n)) :
    let H_core := diagCore fun k ↦ (E k : ℂ)
    coreLiouvillePow H_core 2 η_core =
      η_core ∘ₗ Polynomial.aeval H_core R0 +
        coreLiouville H_core η_core ∘ₗ Polynomial.aeval H_core R1 +
        Polynomial.aeval H_core Rm1 := by
  intro H_core; refine coreEnd_ext_coreMat fun l n ↦ ?_; dsimp only [H_core]
  rw [coreMat_liouvillePow_diagCore, coreMat_add, coreMat_add, aeval_diagCore, aeval_diagCore,
    aeval_diagCore, coreMat_comp_diagCore, coreMat_comp_diagCore, coreMat_liouville_diagCore,
    coreMat_diagCore]
  have hroot {r : ℝ} (hr : r = ap n ∨ r = am n) :
      (r : ℂ) ^ 2 = ((R0.eval (E n) : ℝ) : ℂ) + (r : ℂ) * ((R1.eval (E n) : ℝ) : ℂ) := by
    exact_mod_cast (by rcases hr with rfl | rfl <;>
      [linear_combination ap n * hsum n - hprod n; linear_combination am n * hsum n - hprod n] :
      r ^ 2 = R0.eval (E n) + r * R1.eval (E n))
  rcases eq_or_ne l n with rfl | hln
  · simp only [sub_self, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, ↓reduceIte, add_zero, hη.1 l]
    have hr := hR_diag l; norm_cast; linear_combination -hr
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hln, add_zero]
    by_cases h1 : l = n + 1
    · rw [show ((E l - E n : ℝ) : ℂ) = (ap n : ℂ) by rw [h1, halp n], hroot (.inl rfl)]; ring
    · by_cases h2 : n = l + 1
      · rw [show ((E l - E n : ℝ) : ℂ) = (am n : ℂ) by
          rw [show l = n - 1 by omega, halm n (by omega)], hroot (.inr rfl)]; ring
      · rw [hη.2.2.2 l n hln h1 h2]; ring

/-- Iterated core Liouville commutator closure (`\eqref{Lmcom}`) on `ℕ →₀ ℂ`. -/
theorem coreLiouvillePow_eq_commPoly {E : ℕ → ℝ} {η_core : Module.End ℂ (ℕ →₀ ℂ)}
    {R0 R1 Rm1 : ℝ[X]}
    (htwocom : let H_core := diagCore fun k ↦ (E k : ℂ)
      coreLiouvillePow H_core 2 η_core =
        η_core ∘ₗ Polynomial.aeval H_core R0 +
          coreLiouville H_core η_core ∘ₗ Polynomial.aeval H_core R1 +
          Polynomial.aeval H_core Rm1) :
    let H_core := diagCore fun k ↦ (E k : ℂ)
    ∀ m : ℕ, coreLiouvillePow H_core m η_core =
      η_core ∘ₗ Polynomial.aeval H_core (commPolyA R0 R1 Rm1 m) +
        coreLiouville H_core η_core ∘ₗ Polynomial.aeval H_core (commPolyB R0 R1 Rm1 m) +
        Polynomial.aeval H_core (commPolyC R0 R1 Rm1 m) := by
  intro H_core m; induction m with
  | zero => simp [← Module.End.mul_eq_comp]
  | succ m ih =>
      rw [coreLiouvillePow_succ, ih, ← coreLiouvilleLM_apply, map_add, map_add,
        coreLiouvilleLM_apply, coreLiouvilleLM_apply, coreLiouvilleLM_apply,
        coreLiouville_comp_aeval, coreLiouville_comp_aeval, coreLiouville_aeval_eq_zero, add_zero,
        show coreLiouville H_core (coreLiouville H_core η_core) = coreLiouvillePow H_core 2 η_core
          by simp,
        htwocom, commPolyA_succ, commPolyB_succ, commPolyC_succ, map_mul, map_add, map_mul,
        map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.add_comp, LinearMap.add_comp, LinearMap.comp_add]
      simp only [LinearMap.comp_assoc]; abel

/-- Eigenbasis matrix element formula for `\eqref{Lmcom}`:
`(ℒ^m η)_{l, n} = η_{l, n} A_m(E n) + (E l - E n) η_{l, n} B_m(E n) + δ_{l, n} C_m(E n)`. -/
theorem coreMat_liouvillePow_eq_commPoly {E : ℕ → ℝ} {η_core : Module.End ℂ (ℕ →₀ ℂ)}
    {R0 R1 Rm1 : ℝ[X]}
    (htwocom : let H_core := diagCore fun k ↦ (E k : ℂ)
      coreLiouvillePow H_core 2 η_core =
        η_core ∘ₗ Polynomial.aeval H_core R0 +
          coreLiouville H_core η_core ∘ₗ Polynomial.aeval H_core R1 +
          Polynomial.aeval H_core Rm1)
    (m l n : ℕ) :
    let H_core := diagCore fun k ↦ (E k : ℂ)
    coreMat (coreLiouvillePow H_core m η_core) l n =
      coreMat η_core l n * (((commPolyA R0 R1 Rm1 m).eval (E n) : ℝ) : ℂ) +
        ((E l - E n : ℝ) : ℂ) * coreMat η_core l n *
          (((commPolyB R0 R1 Rm1 m).eval (E n) : ℝ) : ℂ) +
        (if l = n then (((commPolyC R0 R1 Rm1 m).eval (E n) : ℝ) : ℂ) else 0) := by
  intro H_core
  rw [coreLiouvillePow_eq_commPoly htwocom m, coreMat_add, coreMat_add, aeval_diagCore,
    aeval_diagCore, aeval_diagCore, coreMat_comp_diagCore, coreMat_comp_diagCore,
    coreMat_liouville_diagCore, coreMat_diagCore]

/-- Exact simplified eigenbasis matrix elements of `ℒ^m η` for `m ≥ 1` under tridiagonal
double-commutator closure: zero on the diagonal (`B_n A_m(E_n) + C_m(E_n) = 0`) and outside the
tridiagonal, `off_n α₊(E_n)^m` at `(n + 1, n)`, and `off_n (-α₊(E_n))^m` at `(n, n + 1)`. -/
theorem coreMat_liouvillePow_simplified {η_core : Module.End ℂ (ℕ →₀ ℂ)}
    {E B off ap am : ℕ → ℝ} {R0 R1 Rm1 : ℝ[X]} (hη : IsTridiagCoreMat η_core B off)
    (hsum : ∀ n : ℕ, ap n + am n = R1.eval (E n))
    (hprod : ∀ n : ℕ, ap n * am n = -R0.eval (E n))
    (halp : ∀ n : ℕ, E (n + 1) - E n = ap n)
    (halm : ∀ n : ℕ, 1 ≤ n → E (n - 1) - E n = am n)
    (hshift : ∀ n : ℕ, am (n + 1) = -ap n)
    (hR_diag : ∀ n : ℕ, R0.eval (E n) * B n = -Rm1.eval (E n)) {m : ℕ} (hm : 1 ≤ m) :
    let H_core := diagCore fun k ↦ (E k : ℂ)
    (∀ n : ℕ, coreMat (coreLiouvillePow H_core m η_core) n n = 0) ∧
      (∀ n : ℕ, coreMat (coreLiouvillePow H_core m η_core) (n + 1) n =
        ((off n * ap n ^ m : ℝ) : ℂ)) ∧
      (∀ n : ℕ, coreMat (coreLiouvillePow H_core m η_core) n (n + 1) =
        ((off n * (-ap n) ^ m : ℝ) : ℂ)) ∧
      (∀ l n : ℕ, l ≠ n → l ≠ n + 1 → n ≠ l + 1 →
        coreMat (coreLiouvillePow H_core m η_core) l n = 0) := by
  intro H_core; have htwocom := core_twocom_of_tridiag hη hsum hprod halp halm hR_diag
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun l n h0 h1 h2 ↦ ?_⟩
  · rw [coreMat_liouvillePow_eq_commPoly htwocom m n n]
    simp only [sub_self, Complex.ofReal_zero, zero_mul, add_zero, ↓reduceIte, hη.1 n]
    obtain ⟨_, hA, hC⟩ := eval_commPoly_eq_geomSum (Rm1 := Rm1) (hsum n) (hprod n) m
    rw [hA hm, hC hm]; norm_cast; linear_combination geomSum (ap n) (am n) (m - 1) * hR_diag n
  · rw [coreMat_liouvillePow_eq_commPoly htwocom m (n + 1) n,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero, hη.2.1 n, halp n]
    have hplus := (eval_commPolyA_add_mul_commPolyB (Rm1 := Rm1) (hsum n) (hprod n) hm).1
    norm_cast; linear_combination off n * hplus
  · rw [coreMat_liouvillePow_eq_commPoly htwocom m n (n + 1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero, hη.2.2.1 n,
      show E n - E (n + 1) = -ap n by rw [← hshift n]; simpa using halm (n + 1) (by omega)]
    have hmin :=
      (eval_commPolyA_add_mul_commPolyB (Rm1 := Rm1) (hsum (n + 1)) (hprod (n + 1)) hm).2
    rw [hshift n] at hmin; norm_cast; linear_combination off n * hmin
  · rw [coreMat_liouvillePow_eq_commPoly htwocom m l n, hη.2.2.2 l n h0 h1 h2,
      ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]; simp

end CoreEigenbasisClosure

section WightmanTheorem61

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Wightman inner product on core operators `Module.End ℂ (ℕ →₀ ℂ)`. -/
def coreWightmanInner (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (X Y : Module.End ℂ (ℕ →₀ ℂ)) : ℂ :=
  ((Z⁻¹ : ℝ) : ℂ) * ∑' p : ℕ × ℕ, ((Real.exp (-β * (E p.1 + E p.2) / 2) : ℝ) : ℂ) *
    (starRingEnd ℂ (coreMat X p.1 p.2) * coreMat Y p.1 p.2)
lemma coreWightmanInner_def (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (X Y : Module.End ℂ (ℕ →₀ ℂ)) :
    coreWightmanInner β E Z X Y = ((Z⁻¹ : ℝ) : ℂ) * ∑' p : ℕ × ℕ,
      ((Real.exp (-β * (E p.1 + E p.2) / 2) : ℝ) : ℂ) *
        (starRingEnd ℂ (coreMat X p.1 p.2) * coreMat Y p.1 p.2) := by rfl
/-- Squared Wightman norm on core operators `Module.End ℂ (ℕ →₀ ℂ)`. -/
def coreWightmanNormSq (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (X : Module.End ℂ (ℕ →₀ ℂ)) : ℝ :=
  (coreWightmanInner β E Z X X).re
lemma coreWightmanNormSq_def (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (X : Module.End ℂ (ℕ →₀ ℂ)) :
    coreWightmanNormSq β E Z X = (coreWightmanInner β E Z X X).re := by rfl
/-- Wightman norm `‖X‖_β` on core operators `Module.End ℂ (ℕ →₀ ℂ)`. -/
def coreWightmanNorm (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (X : Module.End ℂ (ℕ →₀ ℂ)) : ℝ :=
  Real.sqrt (coreWightmanNormSq β E Z X)
lemma coreWightmanNorm_def (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (X : Module.End ℂ (ℕ →₀ ℂ)) :
    coreWightmanNorm β E Z X = Real.sqrt (coreWightmanNormSq β E Z X) := by rfl
/-- Core Wightman Krylov moment `μ_m = (O_0, ℒ^m O_0)_β` (`\eqref{mainthb}`). -/
def coreWightmanMoment (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (H_core X : Module.End ℂ (ℕ →₀ ℂ))
    (m : ℕ) : ℝ :=
  (coreWightmanInner β E Z ((((coreWightmanNorm β E Z X)⁻¹ : ℝ) : ℂ) • X)
    (coreLiouvillePow H_core m ((((coreWightmanNorm β E Z X)⁻¹ : ℝ) : ℂ) • X))).re
lemma coreWightmanMoment_def (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (H_core X : Module.End ℂ (ℕ →₀ ℂ))
    (m : ℕ) : coreWightmanMoment β E Z H_core X m =
      (coreWightmanInner β E Z ((((coreWightmanNorm β E Z X)⁻¹ : ℝ) : ℂ) • X)
        (coreLiouvillePow H_core m ((((coreWightmanNorm β E Z X)⁻¹ : ℝ) : ℂ) • X))).re := by rfl

private abbrev BoltzL2 (β : ℝ) (E : ℕ → ℝ) (X : Module.End ℂ (ℕ →₀ ℂ)) : Prop :=
  Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖coreMat X p.1 p.2‖ ^ 2
private abbrev BoltzPair (β : ℝ) (E : ℕ → ℝ) (X Y : Module.End ℂ (ℕ →₀ ℂ)) : Prop :=
  Summable fun p : ℕ × ℕ ↦ ((Real.exp (-β * (E p.1 + E p.2) / 2) : ℝ) : ℂ) *
    (starRingEnd ℂ (coreMat X p.1 p.2) * coreMat Y p.1 p.2)
private abbrev CoreLPow (E B off : ℕ → ℝ) (k : ℕ) : Module.End ℂ (ℕ →₀ ℂ) :=
  coreLiouvillePow (diagCore fun i ↦ (E i : ℂ)) k (tridiagCore B off)

private lemma hasSum_prod_of_inj {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (φ : ℕ → ℕ × ℕ) (hφ : Function.Injective φ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (g : ℕ × ℕ → ℕ) (hP : ∀ p, P p → ∃ n, φ n = p ∧ g p = n) (hφP : ∀ n, P (φ n) ∧ g (φ n) = n)
    {a : ℕ → α} {s : α} (ha : HasSum a s) :
    HasSum (fun p : ℕ × ℕ ↦ if P p then a (g p) else 0) s := by
  have hsupp : Function.support (fun p : ℕ × ℕ ↦ if P p then a (g p) else 0) ⊆ Set.range φ := by
    intro p hp; rw [Function.mem_support] at hp; by_cases hp' : P p
    · obtain ⟨n, hn, _⟩ := hP p hp'; exact ⟨n, hn⟩
    · simp [hp'] at hp
  rw [← hasSum_subtype_iff_of_support_subset hsupp, ← (Equiv.ofInjective φ hφ).hasSum_iff]
  exact ha.congr_fun fun n ↦ by simp [(hφP n).1, (hφP n).2]
private lemma hasSum_tridiag_fn {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    (f : ℕ → ℕ → α) (hf : ∀ l n : ℕ, l ≠ n → l ≠ n + 1 → n ≠ l + 1 → f l n = 0)
    (hdiag : Summable fun n ↦ f n n) (hsub : Summable fun n ↦ f (n + 1) n)
    (hsup : Summable fun n ↦ f n (n + 1)) :
    HasSum (fun p : ℕ × ℕ ↦ f p.1 p.2)
      ((∑' n : ℕ, f n n) + (∑' n : ℕ, f (n + 1) n) + (∑' n : ℕ, f n (n + 1))) := by
  have h0 := hasSum_prod_of_inj (fun n ↦ (n, n)) (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
    (fun p ↦ p.1 = p.2) Prod.fst (fun p hp ↦ ⟨p.1, Prod.ext rfl hp, rfl⟩)
    (fun _ ↦ ⟨rfl, rfl⟩) hdiag.hasSum
  have h1 := hasSum_prod_of_inj (fun n ↦ (n + 1, n)) (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
    (fun p ↦ p.1 = p.2 + 1) Prod.snd (fun p hp ↦ ⟨p.2, Prod.ext hp.symm rfl, rfl⟩)
    (fun _ ↦ ⟨rfl, rfl⟩) hsub.hasSum
  have h2 := hasSum_prod_of_inj (fun n ↦ (n, n + 1)) (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
    (fun p ↦ p.2 = p.1 + 1) Prod.fst (fun p hp ↦ ⟨p.1, Prod.ext rfl hp.symm, rfl⟩)
    (fun _ ↦ ⟨rfl, rfl⟩) hsup.hasSum
  refine ((h0.add h1).add h2).congr_fun fun p ↦ ?_
  by_cases c0 : p.1 = p.2; · simp [c0]
  by_cases c1 : p.1 = p.2 + 1; · simp [c1, show ¬ p.2 = p.2 + 1 + 1 by omega]
  by_cases c2 : p.2 = p.1 + 1; · simp [c2, show ¬ p.1 = p.1 + 1 + 1 by omega]
  simp [c0, c1, c2, hf p.1 p.2 c0 c1 c2]

theorem summable_boltzmannMatrix_tridiag {β : ℝ} {E : ℕ → ℝ} {T : Module.End ℂ (ℕ →₀ ℂ)}
    (hoff_zero : ∀ l n : ℕ, l ≠ n → l ≠ n + 1 → n ≠ l + 1 → coreMat T l n = 0)
    (hdiag : Summable fun n : ℕ ↦ Real.exp (-β * E n) * ‖coreMat T n n‖ ^ 2)
    (hsub : Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * ‖coreMat T (n + 1) n‖ ^ 2)
    (hsup : Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * ‖coreMat T n (n + 1)‖ ^ 2) :
    Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖coreMat T p.1 p.2‖ ^ 2 :=
  (hasSum_tridiag_fn (fun l n ↦ Real.exp (-β * (E l + E n) / 2) * ‖coreMat T l n‖ ^ 2)
    (fun l n a0 a1 a2 ↦ by simp [hoff_zero l n a0 a1 a2])
    (hdiag.congr fun n ↦ by congr 2; ring)
    (hsub.congr fun n ↦ by congr 2; ring) hsup).summable
theorem hasSum_tridiag_wightman_pair {β : ℝ} {E : ℕ → ℝ} {T₁ T₂ : Module.End ℂ (ℕ →₀ ℂ)}
    (hoff_zero : ∀ l n : ℕ, l ≠ n → l ≠ n + 1 → n ≠ l + 1 →
      coreMat T₁ l n = 0 ∨ coreMat T₂ l n = 0)
    (hdiag : Summable fun n : ℕ ↦
      ((Real.exp (-β * E n) : ℝ) : ℂ) * (starRingEnd ℂ (coreMat T₁ n n) * coreMat T₂ n n))
    (hsub : Summable fun n : ℕ ↦ ((Real.exp (-β * (E n + E (n + 1)) / 2) : ℝ) : ℂ) *
      (starRingEnd ℂ (coreMat T₁ (n + 1) n) * coreMat T₂ (n + 1) n))
    (hsup : Summable fun n : ℕ ↦ ((Real.exp (-β * (E n + E (n + 1)) / 2) : ℝ) : ℂ) *
      (starRingEnd ℂ (coreMat T₁ n (n + 1)) * coreMat T₂ n (n + 1))) :
    HasSum (fun p : ℕ × ℕ ↦ ((Real.exp (-β * (E p.1 + E p.2) / 2) : ℝ) : ℂ) *
        (starRingEnd ℂ (coreMat T₁ p.1 p.2) * coreMat T₂ p.1 p.2))
      ((∑' n : ℕ, ((Real.exp (-β * E n) : ℝ) : ℂ) *
          (starRingEnd ℂ (coreMat T₁ n n) * coreMat T₂ n n)) +
        (∑' n : ℕ, ((Real.exp (-β * (E n + E (n + 1)) / 2) : ℝ) : ℂ) *
          (starRingEnd ℂ (coreMat T₁ (n + 1) n) * coreMat T₂ (n + 1) n)) +
        (∑' n : ℕ, ((Real.exp (-β * (E n + E (n + 1)) / 2) : ℝ) : ℂ) *
          (starRingEnd ℂ (coreMat T₁ n (n + 1)) * coreMat T₂ n (n + 1)))) := by
  let f : ℕ → ℕ → ℂ := fun l n ↦ ((Real.exp (-β * (E l + E n) / 2) : ℝ) : ℂ) *
    (starRingEnd ℂ (coreMat T₁ l n) * coreMat T₂ l n)
  have h0 : (fun n : ℕ ↦ f n n) = fun n ↦
      ((Real.exp (-β * E n) : ℝ) : ℂ) * (starRingEnd ℂ (coreMat T₁ n n) * coreMat T₂ n n) :=
    funext fun n ↦ by dsimp [f]; congr 3; ring
  have h1 : (fun n : ℕ ↦ f (n + 1) n) = fun n ↦ ((Real.exp (-β * (E n + E (n + 1)) / 2) : ℝ) : ℂ)
      * (starRingEnd ℂ (coreMat T₁ (n + 1) n) * coreMat T₂ (n + 1) n) :=
    funext fun n ↦ by dsimp [f]; congr 3; ring
  simpa only [h0, h1] using hasSum_tridiag_fn f
    (fun l n a0 a1 a2 ↦ by rcases hoff_zero l n a0 a1 a2 with h | h <;> simp [f, h])
    (h0 ▸ hdiag) (h1 ▸ hsub) hsup
private lemma re_wightman_sum_tridiag {β : ℝ} {E : ℕ → ℝ} {T₁ T₂ : Module.End ℂ (ℕ →₀ ℂ)}
    (d s₁ s₂ : ℕ → ℝ)
    (hoff : ∀ l n : ℕ, l ≠ n → l ≠ n + 1 → n ≠ l + 1 → coreMat T₁ l n = 0 ∨ coreMat T₂ l n = 0)
    (hd : ∀ n : ℕ, starRingEnd ℂ (coreMat T₁ n n) * coreMat T₂ n n = (d n : ℂ))
    (hs1 : ∀ n : ℕ, starRingEnd ℂ (coreMat T₁ (n + 1) n) * coreMat T₂ (n + 1) n = (s₁ n : ℂ))
    (hs2 : ∀ n : ℕ, starRingEnd ℂ (coreMat T₁ n (n + 1)) * coreMat T₂ n (n + 1) = (s₂ n : ℂ))
    (hd_sum : Summable fun n : ℕ ↦ Real.exp (-β * E n) * d n)
    (hs1_sum : Summable fun n : ℕ ↦ Real.exp (-β * (E n + E (n + 1)) / 2) * s₁ n)
    (hs2_sum : Summable fun n : ℕ ↦ Real.exp (-β * (E n + E (n + 1)) / 2) * s₂ n) :
    (∑' p : ℕ × ℕ, ((Real.exp (-β * (E p.1 + E p.2) / 2) : ℝ) : ℂ) *
      (starRingEnd ℂ (coreMat T₁ p.1 p.2) * coreMat T₂ p.1 p.2)).re =
      (∑' n : ℕ, Real.exp (-β * E n) * d n) +
        (∑' n : ℕ, Real.exp (-β * (E n + E (n + 1)) / 2) * s₁ n) +
        (∑' n : ℕ, Real.exp (-β * (E n + E (n + 1)) / 2) * s₂ n) := by
  have hC {f : ℕ → ℝ} (hf : Summable f) := (Complex.ofRealCLM.hasSum hf.hasSum).summable
  rw [(hasSum_tridiag_wightman_pair (β := β) (E := E) hoff
    ((hC hd_sum).congr fun n ↦ by simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, hd n])
    ((hC hs1_sum).congr fun n ↦ by simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, hs1 n])
    ((hC hs2_sum).congr fun n ↦ by
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, hs2 n])).tsum_eq]
  simp_rw [hd, hs1, hs2, ← Complex.ofReal_mul]
  simp only [Complex.add_re, ← Complex.ofReal_tsum, Complex.ofReal_re]
theorem coreWightmanInner_eq_operatorTrace (e : HilbertBasis ℕ ℂ H) (β : ℝ) (E : ℕ → ℝ) (Z : ℝ)
    (X Y : Module.End ℂ (ℕ →₀ ℂ))
    (hX : Summable fun p : ℕ × ℕ ↦ Real.exp (-β * (E p.1 + E p.2) / 2) * ‖coreMat X p.1 p.2‖ ^ 2)
    (hY : Summable fun p : ℕ × ℕ ↦
      Real.exp (-β * (E p.1 + E p.2) / 2) * ‖coreMat Y p.1 p.2‖ ^ 2) :
    coreWightmanInner β E Z X Y = ((Z⁻¹ : ℝ) : ℂ) *
      (ContinuousLinearMap.adjoint (boltzmannMatrixHS e β E (coreMat X) hX) ∘L
        boltzmannMatrixHS e β E (coreMat Y) hY).operatorTrace := by
  rw [coreWightmanInner_def, operatorTrace_adjoint_boltzmannMatrixHS_comp_prod]

private lemma summable_abs_pow_of_summable_even {c a : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hc0 : Summable c) (m : ℕ) (hcm : Summable fun n : ℕ ↦ c n * a n ^ (2 * m)) :
    Summable fun n : ℕ ↦ c n * |a n| ^ m := by
  refine .of_nonneg_of_le (fun n ↦ mul_nonneg (hc n) (pow_nonneg (abs_nonneg _) _))
    (fun n ↦ ?_) (hc0.add hcm)
  have h2m : |a n| ^ (2 * m) = a n ^ (2 * m) := by rw [pow_mul, sq_abs, ← pow_mul]
  rcases le_or_gt |a n| 1 with hle | hgt
  · nlinarith [hc n, pow_le_one₀ (n := m) (abs_nonneg (a n)) hle,
      show 0 ≤ a n ^ (2 * m) by rw [← h2m]; positivity]
  · nlinarith [hc n, pow_le_pow_right₀ hgt.le (show m ≤ 2 * m by omega), h2m]
private lemma summable_coreMat_liouvillePow_of_tridiag {β : ℝ} {E B off : ℕ → ℝ}
    (hB_sum : Summable fun n : ℕ ↦ Real.exp (-β * E n) * B n ^ 2) (k : ℕ)
    (hoff_k : Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * off n ^ 2 * (E (n + 1) - E n) ^ (2 * k)) :
    BoltzL2 β E (CoreLPow E B off k) := by
  have hη := tridiagCore_isTridiagCoreMat B off
  have hpow (n : ℕ) : |E (n + 1) - E n| ^ (2 * k) = (E (n + 1) - E n) ^ (2 * k) := by
    rw [pow_mul, sq_abs, ← pow_mul]
  refine summable_boltzmannMatrix_tridiag
    (fun l n h0 h1 h2 ↦ by rw [coreMat_liouvillePow_diagCore, hη.2.2.2 l n h0 h1 h2, mul_zero])
    (match k with
      | 0 => hB_sum.congr fun n ↦ by simp [hη.1 n]
      | _ + 1 => summable_zero.congr fun n ↦ by rw [coreMat_liouvillePow_diagCore]; simp)
    (hoff_k.congr fun n ↦ by
      rw [coreMat_liouvillePow_diagCore, hη.2.1 n, norm_mul, norm_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul,
        mul_comm k 2, hpow n]; ring)
    (hoff_k.congr fun n ↦ by
      rw [coreMat_liouvillePow_diagCore, hη.2.2.1 n, norm_mul, norm_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        show E n - E (n + 1) = -(E (n + 1) - E n) by ring, abs_neg, mul_pow, sq_abs, ← pow_mul,
        mul_comm k 2, hpow n]; ring)
private lemma krylovMoment_normTrace_eq (e : HilbertBasis ℕ ℂ H) {β : ℝ} {E B off A C : ℕ → ℝ}
    (hoff_sq : ∀ n : ℕ, off n ^ 2 = A n * C (n + 1))
    (hB_sum : Summable fun n : ℕ ↦ Real.exp (-β * E n) * B n ^ 2)
    (hAC0 : Summable fun n : ℕ ↦ Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1)))
    (hM_eta : BoltzL2 β E (tridiagCore B off)) :
    let D_eta := boltzmannMatrixHS e β E (coreMat (tridiagCore B off)) hM_eta
    (ContinuousLinearMap.adjoint D_eta ∘L D_eta).operatorTrace.re =
      ∑' n : ℕ, (Real.exp (-β * E n) * B n ^ 2 +
        2 * Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1))) := by
  intro D_eta; have hη := tridiagCore_isTridiagCoreMat B off
  rw [operatorTrace_adjoint_boltzmannMatrixHS_comp_prod,
    re_wightman_sum_tridiag (fun n ↦ B n ^ 2) (fun n ↦ A n * C (n + 1))
      (fun n ↦ A n * C (n + 1)) (fun l n a0 a1 a2 ↦ Or.inl (hη.2.2.2 l n a0 a1 a2))
      (fun n ↦ by rw [hη.1 n, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq])
      (fun n ↦ by rw [hη.2.1 n, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, hoff_sq n])
      (fun n ↦ by rw [hη.2.2.1 n, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, hoff_sq n])
      hB_sum hAC0 hAC0, add_assoc, ← two_mul, ← hAC0.tsum_mul_left,
    ← hB_sum.tsum_add (hAC0.mul_left 2)]
  exact tsum_congr fun n ↦ by ring
private lemma coreWightmanMoment_eq_trace_div (e : HilbertBasis ℕ ℂ H) {β : ℝ} {E : ℕ → ℝ}
    {Z : ℝ} (hZ_pos : 0 < Z) {H_core η_core : Module.End ℂ (ℕ →₀ ℂ)}
    (hM_eta : BoltzL2 β E η_core) (k : ℕ) (hM_Lk : BoltzL2 β E (coreLiouvillePow H_core k η_core))
    (hnn_Z : 0 ≤ Z * coreWightmanNormSq β E Z η_core) :
    coreWightmanMoment β E Z H_core η_core k =
      (ContinuousLinearMap.adjoint (boltzmannMatrixHS e β E (coreMat η_core) hM_eta) ∘L
          boltzmannMatrixHS e β E (coreMat (coreLiouvillePow H_core k η_core))
            hM_Lk).operatorTrace.re / (Z * coreWightmanNormSq β E Z η_core) := by
  rw [coreWightmanMoment_def, coreWightmanInner_def]; set c := (coreWightmanNorm β E Z η_core)⁻¹
  simp_rw [show ∀ p : ℕ × ℕ, ((Real.exp (-β * (E p.1 + E p.2) / 2) : ℝ) : ℂ) *
      (starRingEnd ℂ (coreMat ((c : ℂ) • η_core) p.1 p.2) *
        coreMat (coreLiouvillePow H_core k ((c : ℂ) • η_core)) p.1 p.2) =
      ((c ^ 2 : ℝ) : ℂ) * (((Real.exp (-β * (E p.1 + E p.2) / 2) : ℝ) : ℂ) *
        (starRingEnd ℂ (coreMat η_core p.1 p.2) *
          coreMat (coreLiouvillePow H_core k η_core) p.1 p.2)) from fun p ↦ by
    rw [coreLiouvillePow_smul, coreMat_smul, coreMat_smul, map_mul, Complex.conj_ofReal]
    push_cast; ring]
  rw [tsum_mul_left, mul_left_comm ((Z⁻¹ : ℝ) : ℂ), ← coreWightmanInner_def,
    coreWightmanInner_eq_operatorTrace e β E Z η_core (coreLiouvillePow H_core k η_core)
      hM_eta hM_Lk, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  simp only [c, inv_pow, coreWightmanNorm_def,
    Real.sq_sqrt (nonneg_of_mul_nonneg_right hnn_Z hZ_pos)]
  by_cases hn0 : coreWightmanNormSq β E Z η_core = 0 <;> [simp [hn0]; field_simp [hZ_pos.ne', hn0]]
private lemma krylovMoment_trace_k (e : HilbertBasis ℕ ℂ H) {β : ℝ}
    {E B off A C ap : ℕ → ℝ} (hoff_sq : ∀ n : ℕ, off n ^ 2 = A n * C (n + 1))
    (hAC0 : Summable fun n : ℕ ↦ Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1)))
    {k : ℕ} (hsimp : (∀ n : ℕ, coreMat (CoreLPow E B off k) n n = 0) ∧
      (∀ n : ℕ, coreMat (CoreLPow E B off k) (n + 1) n = ((off n * ap n ^ k : ℝ) : ℂ)) ∧
      (∀ n : ℕ, coreMat (CoreLPow E B off k) n (n + 1) = ((off n * (-ap n) ^ k : ℝ) : ℂ)) ∧
      (∀ l n : ℕ, l ≠ n → l ≠ n + 1 → n ≠ l + 1 → coreMat (CoreLPow E B off k) l n = 0))
    (hACk : Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1)) * ap n ^ (2 * k))
    (hM_eta : BoltzL2 β E (tridiagCore B off)) (hM_Lk : BoltzL2 β E (CoreLPow E B off k)) :
    (ContinuousLinearMap.adjoint (boltzmannMatrixHS e β E (coreMat (tridiagCore B off)) hM_eta) ∘L
        boltzmannMatrixHS e β E (coreMat (CoreLPow E B off k)) hM_Lk).operatorTrace.re =
      ∑' n : ℕ, Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1)) *
        (ap n ^ k + (-ap n) ^ k) := by
  have hη := tridiagCore_isTridiagCoreMat B off
  have hc (n : ℕ) := mul_nonneg (Real.exp_pos (-β * (E n + E (n + 1)) / 2)).le
    (hoff_sq n ▸ sq_nonneg (off n))
  have hp : Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1)) * ap n ^ k :=
    .of_norm <| (summable_abs_pow_of_summable_even hc hAC0 k hACk).congr fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc n), abs_pow]
  have hpn : Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1)) * (-ap n) ^ k :=
    (hp.mul_left ((-1 : ℝ) ^ k)).congr fun n ↦ by rw [neg_eq_neg_one_mul (ap n), mul_pow]; ring
  rw [operatorTrace_adjoint_boltzmannMatrixHS_comp_prod,
    re_wightman_sum_tridiag (fun _ ↦ 0) (fun n ↦ A n * C (n + 1) * ap n ^ k)
      (fun n ↦ A n * C (n + 1) * (-ap n) ^ k)
      (fun l n a0 a1 a2 ↦ Or.inl (hη.2.2.2 l n a0 a1 a2))
      (fun n ↦ by rw [hsimp.1 n, mul_zero, Complex.ofReal_zero])
      (fun n ↦ by rw [hη.2.1 n, hsimp.2.1 n, Complex.conj_ofReal, ← Complex.ofReal_mul, ← hoff_sq n]
                  congr 1; ring)
      (fun n ↦ by rw [hη.2.2.1 n, hsimp.2.2.1 n, Complex.conj_ofReal, ← Complex.ofReal_mul,
                    ← hoff_sq n]; congr 1; ring)
      (by simp [summable_zero]) (hp.congr fun n ↦ by ring) (hpn.congr fun n ↦ by ring)]
  simp only [mul_zero, tsum_zero, zero_add]
  rw [← (hp.congr fun n ↦ by ring).tsum_add (hpn.congr fun n ↦ by ring)]
  exact tsum_congr fun n ↦ by ring

/-- Physical tridiagonal observable action `|eₙ⟩ ↦ offₙ |eₙ₊₁⟩ + Bₙ |eₙ⟩ + offₙ₋₁ |eₙ₋₁⟩`
on an orthonormal Hilbert basis `e : HilbertBasis ℕ ℂ H`. -/
def tridiagVec (e : HilbertBasis ℕ ℂ H) (B off : ℕ → ℝ) (n : ℕ) : H :=
  (off n : ℂ) • e (n + 1) + (B n : ℂ) • e n +
    if 1 ≤ n then (off (n - 1) : ℂ) • e (n - 1) else 0
omit [CompleteSpace H] in
lemma tridiagVec_def (e : HilbertBasis ℕ ℂ H) (B off : ℕ → ℝ) (n : ℕ) :
    tridiagVec e B off n = (off n : ℂ) • e (n + 1) + (B n : ℂ) • e n +
      if 1 ≤ n then (off (n - 1) : ℂ) • e (n - 1) else 0 := by rfl
omit [CompleteSpace H] in
theorem inner_basis_tridiagVec (e : HilbertBasis ℕ ℂ H) (B off : ℕ → ℝ) (l n : ℕ) :
    ⟪e l, tridiagVec e B off n⟫_ℂ = coreMat (tridiagCore B off) l n := by
  have he (k : ℕ) : ⟪e l, e k⟫_ℂ = if l = k then 1 else 0 :=
    orthonormal_iff_ite.mp e.orthonormal l k
  rw [tridiagVec_def, coreMat_def, tridiagCore_def, Finsupp.lift_apply,
    Finsupp.sum_single_index (by simp), one_smul, Finsupp.add_apply, Finsupp.add_apply]
  by_cases hn : 1 ≤ n <;> simp only [hn, ↓reduceIte, add_zero, inner_add_right, inner_smul_right,
    he, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
    eq_comm, mul_ite, mul_one, mul_zero] <;> ring

private lemma coreWightmanInner_self_eq_tsum (β : ℝ) (E : ℕ → ℝ) (Z : ℝ)
    (X : Module.End ℂ (ℕ →₀ ℂ)) :
    coreWightmanInner β E Z X X = (((Z⁻¹ * ∑' p : ℕ × ℕ,
      Real.exp (-β * (E p.1 + E p.2) / 2) * ‖coreMat X p.1 p.2‖ ^ 2 : ℝ) : ℂ)) := by
  rw [coreWightmanInner_def]
  simp_rw [show ∀ p : ℕ × ℕ, ((Real.exp (-β * (E p.1 + E p.2) / 2) : ℝ) : ℂ) *
      (starRingEnd ℂ (coreMat X p.1 p.2) * coreMat X p.1 p.2) =
      ((Real.exp (-β * (E p.1 + E p.2) / 2) * ‖coreMat X p.1 p.2‖ ^ 2 : ℝ) : ℂ) from
    fun p ↦ by rw [Complex.conj_mul']; push_cast; ring, ← Complex.ofReal_tsum, ← Complex.ofReal_mul]
private lemma coreWightmanNormSq_nonneg {β : ℝ} {E : ℕ → ℝ} {Z : ℝ} (hZ : 0 < Z)
    (X : Module.End ℂ (ℕ →₀ ℂ)) : 0 ≤ coreWightmanNormSq β E Z X := by
  rw [coreWightmanNormSq_def, coreWightmanInner_self_eq_tsum, Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr hZ.le)
    (tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
private lemma coreWightmanNorm_eq_zero_iff {β : ℝ} {E : ℕ → ℝ} {Z : ℝ} (hZ : 0 < Z)
    (X : Module.End ℂ (ℕ →₀ ℂ)) (hX : BoltzL2 β E X) :
    coreWightmanNorm β E Z X = 0 ↔ X = 0 := by
  refine ⟨fun h0 ↦ coreEnd_ext_coreMat fun l n ↦ ?_, fun h0 ↦ by
    subst h0; simp [coreWightmanNorm_def, coreWightmanNormSq_def, coreWightmanInner_def]⟩
  have hsq0 : coreWightmanNormSq β E Z X = 0 := by
    rwa [coreWightmanNorm_def, Real.sqrt_eq_zero (coreWightmanNormSq_nonneg hZ X)] at h0
  rw [coreWightmanNormSq_def, coreWightmanInner_self_eq_tsum, Complex.ofReal_re,
    mul_eq_zero] at hsq0
  have hnn (p : ℕ × ℕ) := mul_nonneg (Real.exp_pos (-β * (E p.1 + E p.2) / 2)).le
    (sq_nonneg ‖coreMat X p.1 p.2‖)
  have ht0 := le_antisymm ((hsq0.resolve_left (inv_ne_zero hZ.ne')) ▸
    hX.le_tsum (l, n) fun p _ ↦ hnn p) (hnn (l, n))
  simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp ht0).resolve_left (Real.exp_pos _).ne'))
private lemma coreWightmanNormSq_tridiag_pos {β : ℝ} {E B off : ℕ → ℝ} {Z : ℝ} (hZ : 0 < Z)
    (hη_nz : ∃ n : ℕ, B n ≠ 0 ∨ off n ≠ 0) (hM_0 : BoltzL2 β E (tridiagCore B off)) :
    0 < coreWightmanNormSq β E Z (tridiagCore B off) := by
  have hη := tridiagCore_isTridiagCoreMat B off
  refine lt_of_le_of_ne (coreWightmanNormSq_nonneg hZ _) fun heq ↦ ?_
  have hη0 := (coreWightmanNorm_eq_zero_iff hZ _ hM_0).mp
    (by rw [coreWightmanNorm_def, ← heq, Real.sqrt_zero])
  rcases hη_nz with ⟨n, hn | hn⟩ <;> exact hn <| Complex.ofReal_eq_zero.mp <| by
    first | rw [← hη.1 n, hη0, coreMat_zero] | rw [← hη.2.1 n, hη0, coreMat_zero]

/-- **Theorem 6.1 (`\label{theo:mainb}`, `\eqref{mainthb}`)**: exact Wightman trace norm,
even/odd moment numerators, and normalized Krylov moments from physical tridiagonal matrix elements,
eigenbasis core double-commutator closure, and Boltzmann-damped Hilbert–Schmidt operators. -/
theorem krylovMoment_wightman_exact (e : HilbertBasis ℕ ℂ H) (η_phys : ℕ → H)
    {β : ℝ} {E B off A C ap am : ℕ → ℝ} {R0 R1 Rm1 : ℝ[X]}
    (hη_phys : ∀ l n : ℕ, ⟪e l, η_phys n⟫_ℂ = coreMat (tridiagCore B off) l n)
    (hη_nz : ∃ n : ℕ, B n ≠ 0 ∨ off n ≠ 0) (hoff_sq : ∀ n : ℕ, off n ^ 2 = A n * C (n + 1))
    (hsum : ∀ n : ℕ, ap n + am n = R1.eval (E n)) (hprod : ∀ n : ℕ, ap n * am n = -R0.eval (E n))
    (halp : ∀ n : ℕ, E (n + 1) - E n = ap n) (halm : ∀ n : ℕ, 1 ≤ n → E (n - 1) - E n = am n)
    (hshift : ∀ n : ℕ, am (n + 1) = -ap n)
    (hR_diag : ∀ n : ℕ, R0.eval (E n) * B n = -Rm1.eval (E n))
    (hE_sum : Summable fun n : ℕ ↦ Real.exp (-β * E n))
    (hB_sum : Summable fun n : ℕ ↦ Real.exp (-β * E n) * B n ^ 2)
    (hAC_sum : ∀ k : ℕ, Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1)) * ap n ^ (2 * k)) :
    let H_core := diagCore fun k ↦ (E k : ℂ)
    let η_core := tridiagCore B off
    let Z := boltzmannZ β E
    ∃ (hM_eta : Summable fun p : ℕ × ℕ ↦
        Real.exp (-β * (E p.1 + E p.2) / 2) * ‖coreMat η_core p.1 p.2‖ ^ 2)
      (hM_L : ∀ k : ℕ, Summable fun p : ℕ × ℕ ↦
        Real.exp (-β * (E p.1 + E p.2) / 2) *
          ‖coreMat (coreLiouvillePow H_core k η_core) p.1 p.2‖ ^ 2),
      let D_eta := boltzmannMatrixHS e β E (coreMat η_core) hM_eta
      let D_L : ℕ → H →L[ℂ] H := fun k ↦
        boltzmannMatrixHS e β E (coreMat (coreLiouvillePow H_core k η_core)) (hM_L k)
      0 < Z ∧ 0 < Z * coreWightmanNormSq β E Z η_core ∧
      D_eta.IsHilbertSchmidt ∧ (∀ k : ℕ, (D_L k).IsHilbertSchmidt) ∧
      (∀ l n : ℕ, ⟪e l, D_eta (e n)⟫_ℂ =
        ((Real.exp (-β * (E l + E n) / 4) : ℝ) : ℂ) * ⟪e l, η_phys n⟫_ℂ) ∧
      (∀ k : ℕ, (ContinuousLinearMap.adjoint D_eta ∘L D_L k) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) ∧
      (∀ k : ℕ, coreLiouvillePow H_core k η_core =
        η_core ∘ₗ Polynomial.aeval H_core (commPolyA R0 R1 Rm1 k) +
          coreLiouville H_core η_core ∘ₗ Polynomial.aeval H_core (commPolyB R0 R1 Rm1 k) +
          Polynomial.aeval H_core (commPolyC R0 R1 Rm1 k)) ∧
      (Z * coreWightmanNormSq β E Z η_core =
          (ContinuousLinearMap.adjoint D_eta ∘L D_eta).operatorTrace.re ∧
        Z * coreWightmanNormSq β E Z η_core =
          ∑' n : ℕ, (Real.exp (-β * E n) * B n ^ 2 +
            2 * Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1)))) ∧
      (∀ m : ℕ, 1 ≤ m →
        (ContinuousLinearMap.adjoint D_eta ∘L D_L (2 * m)).operatorTrace.re =
          2 * ∑' n : ℕ, Real.exp (-β * (E n + E (n + 1)) / 2) *
            (A n * C (n + 1)) * ap n ^ (2 * m) ∧
        coreWightmanMoment β E Z H_core η_core (2 * m) =
          (2 / (Z * coreWightmanNormSq β E Z η_core)) *
            ∑' n : ℕ, Real.exp (-β * (E n + E (n + 1)) / 2) *
              (A n * C (n + 1)) * ap n ^ (2 * m) ∧
        (ContinuousLinearMap.adjoint D_eta ∘L D_L (2 * m - 1)).operatorTrace.re = 0 ∧
        coreWightmanMoment β E Z H_core η_core (2 * m - 1) = 0) := by
  intro H_core η_core Z; have hη := tridiagCore_isTridiagCoreMat B off
  have htwocom := core_twocom_of_tridiag hη hsum hprod halp halm hR_diag
  have hAC0 := hAC_sum 0; simp only [mul_zero, pow_zero, mul_one] at hAC0
  have hM_L (k : ℕ) : BoltzL2 β E (CoreLPow E B off k) :=
    summable_coreMat_liouvillePow_of_tridiag hB_sum k <|
      (hAC_sum k).congr fun n ↦ by rw [← hoff_sq n, ← halp n]
  have hM_eta : BoltzL2 β E η_core := by simpa using hM_L 0
  refine ⟨hM_eta, hM_L, ?_⟩; intro D_eta D_L
  have hZ_pos : 0 < Z := boltzmannZ_pos hE_sum
  have hZ_normSq : Z * coreWightmanNormSq β E Z η_core =
      (ContinuousLinearMap.adjoint D_eta ∘L D_eta).operatorTrace.re := by
    rw [coreWightmanNormSq_def, coreWightmanInner_eq_operatorTrace e β E Z η_core η_core hM_eta
      hM_eta, Complex.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hZ_pos.ne', one_mul]
  have hZ_normSq_pos : 0 < Z * coreWightmanNormSq β E Z η_core :=
    mul_pos hZ_pos (coreWightmanNormSq_tridiag_pos hZ_pos hη_nz hM_eta)
  refine ⟨hZ_pos, hZ_normSq_pos, isHilbertSchmidt_boltzmannMatrixHS e β E _ hM_eta,
    fun k ↦ isHilbertSchmidt_boltzmannMatrixHS e β E _ (hM_L k),
    fun l n ↦ by rw [inner_basis_boltzmannMatrixHS_apply_basis, hη_phys l n],
    fun k ↦ adjoint_boltzmannMatrixHS_comp_mem_traceClass e β E _ _ hM_eta (hM_L k),
    coreLiouvillePow_eq_commPoly htwocom,
    ⟨hZ_normSq, hZ_normSq.trans (krylovMoment_normTrace_eq e hoff_sq hB_sum hAC0 hM_eta)⟩,
    fun m hm ↦ ?_⟩
  have hsimp {k : ℕ} (hk : 1 ≤ k) :=
    coreMat_liouvillePow_simplified hη hsum hprod halp halm hshift hR_diag hk
  have hEven_tr : (ContinuousLinearMap.adjoint D_eta ∘L D_L (2 * m)).operatorTrace.re =
      2 * ∑' n : ℕ, Real.exp (-β * (E n + E (n + 1)) / 2) *
        (A n * C (n + 1)) * ap n ^ (2 * m) := by
    rw [krylovMoment_trace_k e hoff_sq hAC0 (hsimp (by omega)) (hAC_sum (2 * m)) hM_eta
      (hM_L (2 * m)), ← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [(even_two_mul m).neg_pow]; ring
  have hOdd_tr : (ContinuousLinearMap.adjoint D_eta ∘L D_L (2 * m - 1)).operatorTrace.re = 0 := by
    rw [krylovMoment_trace_k e hoff_sq hAC0 (hsimp (by omega)) (hAC_sum (2 * m - 1)) hM_eta
      (hM_L (2 * m - 1))]
    have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩; simp [hodd.neg_pow]
  refine ⟨hEven_tr, ?_, hOdd_tr, ?_⟩
  · rw [coreWightmanMoment_eq_trace_div e hZ_pos hM_eta (2 * m) (hM_L (2 * m)) hZ_normSq_pos.le,
      hEven_tr, div_eq_mul_inv, mul_comm, ← mul_assoc, div_eq_mul_inv]; ring
  · rw [coreWightmanMoment_eq_trace_div e hZ_pos hM_eta (2 * m - 1) (hM_L (2 * m - 1))
      hZ_normSq_pos.le, hOdd_tr, zero_div]

end WightmanTheorem61

section WightmanLanczosStopping

/-- Recursive Lanczos state `(O_n, W_n, b_{n+1})` for core operators under the Wightman inner
product (`\eqref{ozerodef}`--`\eqref{stepk}`). -/
def coreLanczosState (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (H_core η_core : Module.End ℂ (ℕ →₀ ℂ)) :
    ℕ → Module.End ℂ (ℕ →₀ ℂ) × Module.End ℂ (ℕ →₀ ℂ) × ℝ
  | 0 =>
      let O0 := (((coreWightmanNorm β E Z η_core)⁻¹ : ℝ) : ℂ) • η_core
      let W0 := coreLiouville H_core O0
      (O0, W0, coreWightmanNorm β E Z W0)
  | k + 1 =>
      let prev := coreLanczosState β E Z H_core η_core k
      if prev.2.2 = 0 then (0, 0, 0)
      else
        let Ok1 := ((prev.2.2⁻¹ : ℝ) : ℂ) • prev.2.1
        let Wk1 := coreLiouville H_core Ok1 - (prev.2.2 : ℂ) • prev.1
        (Ok1, Wk1, coreWightmanNorm β E Z Wk1)

/-- Orthonormal core Lanczos basis operator `O_n`. -/
def coreLanczosO (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (H_core η_core : Module.End ℂ (ℕ →₀ ℂ))
    (n : ℕ) : Module.End ℂ (ℕ →₀ ℂ) := (coreLanczosState β E Z H_core η_core n).1
/-- Unnormalized core Lanczos residual operator `W_n`. -/
def coreLanczosW (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (H_core η_core : Module.End ℂ (ℕ →₀ ℂ))
    (n : ℕ) : Module.End ℂ (ℕ →₀ ℂ) := (coreLanczosState β E Z H_core η_core n).2.1
/-- Core Wightman Lanczos coefficient `b_n` (`b_0 = 0`, `b_{k+1} = ‖W_k‖_β`). -/
def coreLanczosB (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (H_core η_core : Module.End ℂ (ℕ →₀ ℂ)) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (coreLanczosState β E Z H_core η_core k).2.2

lemma coreLanczosO_zero (β E Z H_core η_core) :
    coreLanczosO β E Z H_core η_core 0 =
      (((coreWightmanNorm β E Z η_core)⁻¹ : ℝ) : ℂ) • η_core := by rfl
lemma coreLanczosW_zero (β E Z H_core η_core) :
    coreLanczosW β E Z H_core η_core 0 =
      coreLiouville H_core (coreLanczosO β E Z H_core η_core 0) := by rfl
lemma coreLanczosB_zero (β E Z H_core η_core) : coreLanczosB β E Z H_core η_core 0 = 0 := by rfl
lemma coreLanczosB_succ (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (H_core η_core : Module.End ℂ (ℕ →₀ ℂ))
    (k : ℕ) : coreLanczosB β E Z H_core η_core (k + 1) =
      coreWightmanNorm β E Z (coreLanczosW β E Z H_core η_core k) := by
  cases k; · rfl
  simp only [coreLanczosB, coreLanczosW, coreLanczosState]
  split_ifs <;> simp [coreWightmanNorm_def, coreWightmanNormSq_def, coreWightmanInner_def]
lemma coreLanczosB_nonneg (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (H_core η_core : Module.End ℂ (ℕ →₀ ℂ))
    (n : ℕ) : 0 ≤ coreLanczosB β E Z H_core η_core n := by
  cases n <;> [simp [coreLanczosB_zero]; rw [coreLanczosB_succ, coreWightmanNorm_def]]
  exact Real.sqrt_nonneg _
lemma coreLanczosO_succ (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (H_core η_core : Module.End ℂ (ℕ →₀ ℂ))
    (k : ℕ) : coreLanczosO β E Z H_core η_core (k + 1) =
      if coreLanczosB β E Z H_core η_core (k + 1) = 0 then 0
      else (((coreLanczosB β E Z H_core η_core (k + 1))⁻¹ : ℝ) : ℂ) •
        coreLanczosW β E Z H_core η_core k := by
  dsimp only [coreLanczosO, coreLanczosB, coreLanczosW, coreLanczosState]
  split_ifs with h <;> simp [h]
lemma coreLanczosW_succ (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (H_core η_core : Module.End ℂ (ℕ →₀ ℂ))
    (k : ℕ) : coreLanczosW β E Z H_core η_core (k + 1) =
      if coreLanczosB β E Z H_core η_core (k + 1) = 0 then 0
      else coreLiouville H_core (coreLanczosO β E Z H_core η_core (k + 1)) -
        (coreLanczosB β E Z H_core η_core (k + 1) : ℂ) •
          coreLanczosO β E Z H_core η_core k := by
  dsimp only [coreLanczosW, coreLanczosB, coreLanczosO, coreLanczosState]; split_ifs <;> simp

private lemma coreWightmanInner_smul_right (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (c : ℂ)
    {X Y} (hXY : BoltzPair β E X Y) :
    coreWightmanInner β E Z X (c • Y) = c * coreWightmanInner β E Z X Y := by
  rw [coreWightmanInner_def, coreWightmanInner_def, mul_left_comm]; congr 1
  rw [← hXY.tsum_mul_left c]; exact tsum_congr fun p ↦ by simp; ring
private lemma coreWightmanInner_sub_right (β : ℝ) (E : ℕ → ℝ) (Z : ℝ)
    {X Y₁ Y₂} (h1 : BoltzPair β E X Y₁) (h2 : BoltzPair β E X Y₂) :
    coreWightmanInner β E Z X (Y₁ - Y₂) =
      coreWightmanInner β E Z X Y₁ - coreWightmanInner β E Z X Y₂ := by
  rw [coreWightmanInner_def, coreWightmanInner_def, coreWightmanInner_def, ← mul_sub,
    ← h1.tsum_sub h2]; congr 1; exact tsum_congr fun p ↦ by simp; ring
private lemma coreWightmanInner_liouville_right (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (X Y) :
    coreWightmanInner β E Z X (coreLiouville (diagCore fun k ↦ (E k : ℂ)) Y) =
      coreWightmanInner β E Z (coreLiouville (diagCore fun k ↦ (E k : ℂ)) X) Y := by
  rw [coreWightmanInner_def, coreWightmanInner_def]; congr 1; refine tsum_congr fun p ↦ ?_
  rw [coreMat_liouville_diagCore, coreMat_liouville_diagCore, map_mul, Complex.conj_ofReal]; ring
private lemma coreWightmanInner_conj_symm (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (X Y) :
    coreWightmanInner β E Z X Y = starRingEnd ℂ (coreWightmanInner β E Z Y X) := by
  rw [coreWightmanInner_def, coreWightmanInner_def, map_mul, Complex.conj_ofReal,
    ← Complex.star_def, tsum_star]; congr 1; refine tsum_congr fun p ↦ ?_
  rw [Complex.star_def, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
private lemma coreWightmanInner_liouvillePow_pair (β : ℝ) (E : ℕ → ℝ) (Z : ℝ) (X) (a b : ℕ) :
    let H := diagCore fun k ↦ (E k : ℂ)
    coreWightmanInner β E Z (coreLiouvillePow H a X) (coreLiouvillePow H b X) =
      coreWightmanInner β E Z X (coreLiouvillePow H (a + b) X) := by
  intro H; induction a generalizing b with
  | zero => simp
  | succ a ih => rw [coreLiouvillePow_succ, ← coreWightmanInner_liouville_right,
      ← coreLiouvillePow_succ, ih (b + 1), show a + (b + 1) = a + 1 + b by omega]
private lemma summable_boltzmann_smul {β : ℝ} {E : ℕ → ℝ} (c : ℂ) {X} (hX : BoltzL2 β E X) :
    BoltzL2 β E (c • X) :=
  (hX.mul_left (‖c‖ ^ 2)).congr fun p ↦ by rw [coreMat_smul, norm_mul, mul_pow]; ring
private lemma summable_boltzmann_sub {β : ℝ} {E : ℕ → ℝ} {X Y} (hX : BoltzL2 β E X)
    (hY : BoltzL2 β E Y) : BoltzL2 β E (X - Y) := by
  refine .of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (fun p ↦ ?_) ((hX.add hY).mul_left 2)
  have h1 := norm_sub_le (coreMat X p.1 p.2) (coreMat Y p.1 p.2)
  rw [coreMat_sub]; nlinarith [Real.exp_pos (-β * (E p.1 + E p.2) / 2),
    mul_self_le_mul_self (norm_nonneg _) h1, sq_nonneg (‖coreMat X p.1 p.2‖ - ‖coreMat Y p.1 p.2‖)]
private lemma coreWightmanInner_lin2 {β : ℝ} {E : ℕ → ℝ} {Z : ℝ} {X₁ X₂ Y₁ Y₂} (a b c d : ℝ)
    (hX₁ : BoltzL2 β E X₁) (hX₂ : BoltzL2 β E X₂) (hY₁ : BoltzL2 β E Y₁)
    (hY₂ : BoltzL2 β E Y₂) :
    coreWightmanInner β E Z ((a : ℂ) • X₁ - (b : ℂ) • X₂) ((c : ℂ) • Y₁ - (d : ℂ) • Y₂) =
      (a : ℂ) * (c : ℂ) * coreWightmanInner β E Z X₁ Y₁ -
        (a : ℂ) * (d : ℂ) * coreWightmanInner β E Z X₁ Y₂ -
        ((b : ℂ) * (c : ℂ) * coreWightmanInner β E Z X₂ Y₁ -
          (b : ℂ) * (d : ℂ) * coreWightmanInner β E Z X₂ Y₂) := by
  let hp {U V} (hU : BoltzL2 β E U) (hV : BoltzL2 β E V) :=
    summable_boltzmannMatrix_prod β E (coreMat U) (coreMat V) hU hV
  let hs {u : ℂ} {U} (hU : BoltzL2 β E U) := summable_boltzmann_smul u hU
  have hL := summable_boltzmann_sub (hs (u := (a : ℂ)) hX₁) (hs (u := (b : ℂ)) hX₂)
  have hleft (Y) (hY : BoltzL2 β E Y) :
      coreWightmanInner β E Z ((a : ℂ) • X₁ - (b : ℂ) • X₂) Y =
        (a : ℂ) * coreWightmanInner β E Z X₁ Y - (b : ℂ) * coreWightmanInner β E Z X₂ Y := by
    rw [coreWightmanInner_conj_symm,
      coreWightmanInner_sub_right _ _ _ (hp hY (hs hX₁)) (hp hY (hs hX₂)),
      coreWightmanInner_smul_right _ _ _ _ (hp hY hX₁),
      coreWightmanInner_smul_right _ _ _ _ (hp hY hX₂)]
    simp only [map_sub, map_mul, Complex.conj_ofReal, ← coreWightmanInner_conj_symm]
  rw [coreWightmanInner_sub_right _ _ _ (hp hL (hs hY₁)) (hp hL (hs hY₂)),
    coreWightmanInner_smul_right _ _ _ _ (hp hL hY₁),
    coreWightmanInner_smul_right _ _ _ _ (hp hL hY₂), hleft Y₁ hY₁, hleft Y₂ hY₂]; ring
private lemma coreWightmanInner_real_smul_pair {β : ℝ} {E : ℕ → ℝ} {Z : ℝ} (a b : ℝ) {X Y}
    (hX : BoltzL2 β E X) (hY : BoltzL2 β E Y) :
    coreWightmanInner β E Z ((a : ℂ) • X) ((b : ℂ) • Y) =
      ((a * b : ℝ) : ℂ) * coreWightmanInner β E Z X Y := by
  simpa [mul_assoc] using coreWightmanInner_lin2 (Z := Z) a 0 b 0 hX hX hY hY
private lemma coreWightmanInner_tridiag_im {β : ℝ} {E B off : ℕ → ℝ} {Z : ℝ} {η_core}
    (hη : IsTridiagCoreMat η_core B off) (c : ℝ) (k : ℕ) :
    (coreWightmanInner β E Z ((c : ℂ) • η_core)
      (coreLiouvillePow (diagCore fun i ↦ (E i : ℂ)) k ((c : ℂ) • η_core))).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← Complex.star_def, coreWightmanInner_def, star_mul, tsum_star, Complex.star_def,
    Complex.conj_ofReal, mul_comm]; congr 1; refine tsum_congr fun p ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r : ℝ, coreMat η_core p.1 p.2 = (r : ℂ) := by
    by_cases h0 : p.1 = p.2; · exact ⟨B p.1, by rw [← h0, hη.1 p.1]⟩
    by_cases h1 : p.1 = p.2 + 1; · exact ⟨off p.2, by rw [h1, hη.2.1 p.2]⟩
    by_cases h2 : p.2 = p.1 + 1; · exact ⟨off p.1, by rw [h2, hη.2.2.1 p.1]⟩
    exact ⟨0, by rw [hη.2.2.2 p.1 p.2 h0 h1 h2, Complex.ofReal_zero]⟩
  rw [coreLiouvillePow_smul, coreMat_smul, coreMat_smul, coreMat_liouvillePow_diagCore, hr]
  simp only [map_mul, map_pow, Complex.conj_ofReal]

lemma coreLanczos_zero_of_stop (β : ℝ) (E : ℕ → ℝ) (Z : ℝ)
    (H_core η_core : Module.End ℂ (ℕ →₀ ℂ)) {k : ℕ}
    (hstop : coreLanczosB β E Z H_core η_core (k + 1) = 0) :
    ∀ n ≥ k + 1, coreLanczosO β E Z H_core η_core n = 0 ∧
      coreLanczosW β E Z H_core η_core n = 0 ∧ coreLanczosB β E Z H_core η_core (n + 1) = 0 := by
  have step (m : ℕ) (hm : coreLanczosB β E Z H_core η_core (m + 1) = 0) :
      coreLanczosO β E Z H_core η_core (m + 1) = 0 ∧ coreLanczosW β E Z H_core η_core (m + 1) = 0 ∧
        coreLanczosB β E Z H_core η_core (m + 2) = 0 := by
    have hW : coreLanczosW β E Z H_core η_core (m + 1) = 0 := by simp [coreLanczosW_succ, hm]
    exact ⟨by simp [coreLanczosO_succ, hm], hW, by
      rw [coreLanczosB_succ, hW]
      simp [coreWightmanNorm_def, coreWightmanNormSq_def, coreWightmanInner_def]⟩
  intro n hn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; induction d with
  | zero => exact step k hstop
  | succ d ih =>
      rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega]; exact step _ (ih (by omega)).2.2

/-- Sharp infinite-dimensional geometric moment scaling and stopping theorem for the Wightman
inner product: when `\mu_{2m} = \lambda^{2(m-1)} \mu_2` (`m ≥ 1`, `\lambda > 0`) and
`\mu_{2m-1} = 0`:
- Case 1 (`0 < \mu_2 < \lambda^2`): `b_1^2 = \mu_2 > 0`, `b_2^2 = \lambda^2 - \mu_2 > 0`,
  `b_3 = 0`, `W_2 = 0`, and Lanczos stops at `\mathcal{O}_2` (Meixner, Charlier, Laguerre).
- Case 2 (`\mu_2 = \lambda^2`): `b_1^2 = \lambda^2 > 0`, `b_2 = 0`, `W_1 = 0`, `\mathcal{O}_2 = 0`,
  and Lanczos stops at `\mathcal{O}_1`, NOT `\mathcal{O}_2` (Hermite). -/
theorem wightman_geometric_stopping
    {β : ℝ} {E B off : ℕ → ℝ} {Z lam μ₂ : ℝ} (hZ : 0 < Z) (hlam : 0 < lam)
    (hB_sum : Summable fun n : ℕ ↦ Real.exp (-β * E n) * B n ^ 2)
    (hoff_sum : ∀ k ≤ 3, Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * off n ^ 2 * (E (n + 1) - E n) ^ (2 * k))
    (hmom_even : ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      coreWightmanMoment β E Z (diagCore fun k ↦ (E k : ℂ)) (tridiagCore B off) (2 * m) =
        lam ^ (2 * (m - 1)) * μ₂)
    (hmom_odd : ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      coreWightmanMoment β E Z (diagCore fun k ↦ (E k : ℂ)) (tridiagCore B off) (2 * m - 1) = 0)
    (hη_nz : ∃ n : ℕ, B n ≠ 0 ∨ off n ≠ 0) :
    let H_core := diagCore fun k ↦ (E k : ℂ)
    let η_core := tridiagCore B off
    let b := coreLanczosB β E Z H_core η_core
    let O := coreLanczosO β E Z H_core η_core
    let W := coreLanczosW β E Z H_core η_core
    b 1 ^ 2 = μ₂ ∧
      ((0 < μ₂ ∧ μ₂ < lam ^ 2) →
        0 < b 1 ^ 2 ∧ b 2 ^ 2 = lam ^ 2 - μ₂ ∧ 0 < b 2 ^ 2 ∧ b 3 = 0 ∧ b 3 ^ 2 = 0 ∧
          W 2 = 0 ∧
          (∀ n ≥ 3, O n = 0 ∧ W n = 0 ∧ b (n + 1) = 0) ∧
          (∀ k : ℕ, coreWightmanInner β E Z (O k) (coreLiouville H_core (O k)) = 0)) ∧
      (μ₂ = lam ^ 2 →
        b 1 ^ 2 = lam ^ 2 ∧ 0 < b 1 ^ 2 ∧ b 2 = 0 ∧ b 2 ^ 2 = 0 ∧
          W 1 = 0 ∧ O 2 = 0 ∧
          (∀ n ≥ 2, O n = 0 ∧ W n = 0 ∧ b (n + 1) = 0) ∧
          (∀ k : ℕ, coreWightmanInner β E Z (O k) (coreLiouville H_core (O k)) = 0)) := by
  intro H_core η_core b O W; have hη := tridiagCore_isTridiagCoreMat B off
  have hM_L (k) (hk : k ≤ 3) : BoltzL2 β E (coreLiouvillePow H_core k η_core) :=
    summable_coreMat_liouvillePow_of_tridiag hB_sum k (hoff_sum k hk)
  have hM_0 : BoltzL2 β E η_core := by simpa using hM_L 0 (by omega)
  have hM_LO (k) (hk : k ≤ 3) : BoltzL2 β E (coreLiouvillePow H_core k (O 0)) := by
    simpa only [O, coreLanczosO_zero, coreLiouvillePow_smul] using
      summable_boltzmann_smul _ (hM_L k hk)
  have hM_O0 : BoltzL2 β E (O 0) := by simpa using hM_LO 0 (by omega)
  have hη_sq_pos := coreWightmanNormSq_tridiag_pos hZ hη_nz hM_0
  have h00_inner : coreWightmanInner β E Z (O 0) (O 0) = 1 := by
    have hre : coreWightmanInner β E Z η_core η_core = (coreWightmanNormSq β E Z η_core : ℂ) :=
      Complex.ext rfl (by simpa [Complex.conj_eq_iff_im] using
        (coreWightmanInner_conj_symm β E Z η_core η_core).symm)
    dsimp only [O]; rw [coreLanczosO_zero, coreWightmanInner_real_smul_pair _ _ hM_0 hM_0, hre,
      coreWightmanNorm_def, ← sq, inv_pow, Real.sq_sqrt hη_sq_pos.le]
    exact_mod_cast inv_mul_cancel₀ hη_sq_pos.ne'
  let μ := coreWightmanMoment β E Z H_core η_core
  have hmom_pair (a b : ℕ) : coreWightmanInner β E Z (coreLiouvillePow H_core a (O 0))
      (coreLiouvillePow H_core b (O 0)) = (μ (a + b) : ℂ) := by
    dsimp only [μ, O]
    rw [coreWightmanInner_liouvillePow_pair, coreWightmanMoment_def, coreLanczosO_zero]
    exact Complex.ext rfl (coreWightmanInner_tridiag_im hη _ (a + b))
  have hnorm_sq (X) : coreWightmanNorm β E Z X ^ 2 = (coreWightmanInner β E Z X X).re := by
    rw [coreWightmanNorm_def, Real.sq_sqrt (coreWightmanNormSq_nonneg hZ X)]; rfl
  have hμ246 : μ 2 = μ₂ ∧ μ 4 = lam ^ 2 * μ₂ ∧ μ 6 = lam ^ 4 * μ₂ :=
    ⟨by simpa [μ] using hmom_even 1 le_rfl (by omega),
     by simpa [μ] using hmom_even 2 (by omega) (by omega),
     by simpa [μ] using hmom_even 3 (by omega) (by omega)⟩
  have hμ135 : μ 1 = 0 ∧ μ 3 = 0 ∧ μ 5 = 0 :=
    ⟨by simpa [μ] using hmom_odd 1 le_rfl (by omega),
     by simpa [μ] using hmom_odd 2 (by omega) (by omega),
     by simpa [μ] using hmom_odd 3 (by omega) (by omega)⟩
  have hne_sq {x : ℝ} (hx : 0 < x ^ 2) : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hO1_of (hb1 : b 1 ≠ 0) : O 1 = (((b 1)⁻¹ : ℝ) : ℂ) • coreLiouvillePow H_core 1 (O 0) := by
    dsimp only [O]; rw [coreLanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hb1,
      coreLanczosW_zero, coreLiouvillePow_succ, coreLiouvillePow_zero]
  have hb1_sq : b 1 ^ 2 = μ₂ := by
    have hW0 : coreLanczosW β E Z H_core η_core 0 = coreLiouvillePow H_core 1 (O 0) := by
      dsimp only [O]; rw [coreLanczosW_zero, coreLiouvillePow_succ, coreLiouvillePow_zero]
    dsimp only [b]; rw [coreLanczosB_succ _ _ _ _ _ 0, hnorm_sq, hW0, hmom_pair 1 1,
      show (1 + 1 : ℕ) = 2 by rfl, hμ246.1, Complex.ofReal_re]
  have hb2_formula (hμ_pos : 0 < μ₂) : ∃ hW1 : BoltzL2 β E (W 1), b 2 ^ 2 = lam ^ 2 - μ₂ ∧
      W 1 = (((b 1)⁻¹ : ℝ) : ℂ) • coreLiouvillePow H_core 2 (O 0) - (b 1 : ℂ) • O 0 := by
    have hb1_ne : b 1 ≠ 0 := hne_sq (hb1_sq.symm ▸ hμ_pos)
    have hW1 : W 1 = (((b 1)⁻¹ : ℝ) : ℂ) • coreLiouvillePow H_core 2 (O 0) - (b 1 : ℂ) • O 0 := by
      dsimp only [W, O, b]; rw [coreLanczosW_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hb1_ne]
      change coreLiouville H_core (O 1) - (b 1 : ℂ) • O 0 = _
      rw [hO1_of hb1_ne, ← coreLiouvilleLM_apply, map_smul, coreLiouvilleLM_apply,
        ← coreLiouvillePow_succ]
    have hW1_inner : coreWightmanInner β E Z (W 1) (W 1) = ((lam ^ 2 - μ₂ : ℝ) : ℂ) := by
      rw [hW1, coreWightmanInner_lin2 _ _ _ _ (hM_LO 2 (by omega)) hM_O0 (hM_LO 2 (by omega)) hM_O0,
        hmom_pair 2 2, show coreWightmanInner β E Z (coreLiouvillePow H_core 2 (O 0)) (O 0) =
          (μ 2 : ℂ) by simpa using hmom_pair 2 0,
        show coreWightmanInner β E Z (O 0) (coreLiouvillePow H_core 2 (O 0)) =
          (μ 2 : ℂ) by simpa using hmom_pair 0 2, h00_inner, hμ246.2.1, hμ246.1]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hb1_ne]
      rw [show (b 1 : ℂ) ^ 2 = μ₂ from by exact_mod_cast hb1_sq]; ring
    exact ⟨hW1 ▸ summable_boltzmann_sub (summable_boltzmann_smul _ (hM_LO 2 (by omega)))
        (summable_boltzmann_smul _ hM_O0),
      by dsimp only [b]; rw [coreLanczosB_succ _ _ _ _ _ 1, hnorm_sq, hW1_inner, Complex.ofReal_re],
      hW1⟩
  have ha01 (hb1_ne : b 1 ≠ 0) : coreWightmanInner β E Z (O 0) (coreLiouville H_core (O 0)) = 0 ∧
      coreWightmanInner β E Z (O 1) (coreLiouville H_core (O 1)) = 0 :=
    ⟨by simpa [hμ135.1] using hmom_pair 0 1, by
      rw [hO1_of hb1_ne, ← coreLiouvilleLM_apply, map_smul, coreLiouvilleLM_apply,
        ← coreLiouvillePow_succ, coreWightmanInner_real_smul_pair _ _ (hM_LO 1 (by omega))
          (hM_LO 2 (by omega)), hmom_pair 1 2, hμ135.2.1]; simp⟩
  refine ⟨hb1_sq, ?_, ?_⟩
  · rintro ⟨hμ_pos, _⟩; obtain ⟨_, hb2_sq, hW1⟩ := hb2_formula hμ_pos
    have hb1_pos : 0 < b 1 ^ 2 := hb1_sq.symm ▸ hμ_pos
    have hb2_pos : 0 < b 2 ^ 2 := by rw [hb2_sq]; linarith
    have hb1_ne := hne_sq hb1_pos; have hb2_ne := hne_sq hb2_pos
    have hO2 : O 2 = (((b 2 * b 1)⁻¹ : ℝ) : ℂ) • coreLiouvillePow H_core 2 (O 0) -
        (((b 1 / b 2 : ℝ) : ℂ) • O 0) := coreEnd_ext_coreMat fun l n ↦ by
      rw [show O 2 = (((b 2)⁻¹ : ℝ) : ℂ) • W 1 by dsimp only [O]; rw [coreLanczosO_succ,
          ite_eq_right_iff.mpr fun h ↦ absurd h hb2_ne], hW1]
      simp only [coreMat_sub, coreMat_smul]; push_cast; field_simp [hb1_ne, hb2_ne]
    have hLO2 : coreLiouville H_core (O 2) =
        (((b 2 * b 1)⁻¹ : ℝ) : ℂ) • coreLiouvillePow H_core 3 (O 0) -
          (((b 1 / b 2 : ℝ) : ℂ) • coreLiouvillePow H_core 1 (O 0)) :=
      coreEnd_ext_coreMat fun l n ↦ by
        dsimp only [H_core]
        rw [coreMat_liouville_diagCore, hO2, coreMat_sub, coreMat_smul, coreMat_smul,
          coreMat_sub, coreMat_smul, coreMat_smul, coreMat_liouvillePow_diagCore,
          coreMat_liouvillePow_diagCore, coreMat_liouvillePow_diagCore]; ring
    have hW2 : W 2 = (((b 2 * b 1)⁻¹ : ℝ) : ℂ) • coreLiouvillePow H_core 3 (O 0) -
        ((((b 1 / b 2 + b 2 / b 1 : ℝ) : ℂ)) • coreLiouvillePow H_core 1 (O 0)) :=
      coreEnd_ext_coreMat fun l n ↦ by
        rw [show W 2 = coreLiouville H_core (O 2) - (b 2 : ℂ) • O 1 by
            dsimp only [W, O, b]
            rw [coreLanczosW_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hb2_ne],
          hLO2, hO1_of hb1_ne]
        simp only [coreMat_sub, coreMat_smul]; push_cast; field_simp [hb1_ne]; ring
    have hW2_M : BoltzL2 β E (W 2) := hW2 ▸ summable_boltzmann_sub
      (summable_boltzmann_smul _ (hM_LO 3 (by omega)))
      (summable_boltzmann_smul _ (hM_LO 1 (by omega)))
    have hb3_sq : b 3 ^ 2 = 0 := by
      dsimp only [b]; rw [coreLanczosB_succ _ _ _ _ _ 2, hnorm_sq,
        show coreWightmanInner β E Z (W 2) (W 2) = 0 by
          rw [hW2, coreWightmanInner_lin2 _ _ _ _ (hM_LO 3 (by omega)) (hM_LO 1 (by omega))
              (hM_LO 3 (by omega)) (hM_LO 1 (by omega)), hmom_pair 3 3, hmom_pair 3 1,
            hmom_pair 1 3, hmom_pair 1 1, hμ246.2.2, hμ246.2.1, hμ246.1]
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hb1_ne,
            Complex.ofReal_ne_zero.mpr hb2_ne]
          rw [show (b 1 : ℂ) ^ 2 = μ₂ from by exact_mod_cast hb1_sq,
            show (b 2 : ℂ) ^ 2 = lam ^ 2 - μ₂ from by exact_mod_cast hb2_sq]; ring,
        Complex.zero_re]
    have hb3_zero : b 3 = 0 := sq_eq_zero_iff.mp hb3_sq
    have hstop3 := coreLanczos_zero_of_stop β E Z H_core η_core (k := 2) hb3_zero
    refine ⟨hb1_pos, hb2_sq, hb2_pos, hb3_zero, hb3_sq,
      (coreWightmanNorm_eq_zero_iff hZ (W 2) hW2_M).mp (by rwa [← coreLanczosB_succ]), hstop3,
      fun k ↦ ?_⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
    · exact (ha01 hb1_ne).1
    · exact (ha01 hb1_ne).2
    · rw [hLO2, hO2, coreWightmanInner_lin2 _ _ _ _ (hM_LO 2 (by omega)) hM_O0
        (hM_LO 3 (by omega)) (hM_LO 1 (by omega)), hmom_pair 2 3, hmom_pair 2 1,
        (show coreWightmanInner β E Z (O 0) (coreLiouvillePow H_core 3 (O 0)) = (μ 3 : ℂ) by
          simpa using hmom_pair 0 3),
        (show coreWightmanInner β E Z (O 0) (coreLiouvillePow H_core 1 (O 0)) = (μ 1 : ℂ) by
          simpa using hmom_pair 0 1),
        hμ135.2.2, hμ135.2.1, hμ135.1]; simp
    · dsimp only [O]; rw [(hstop3 k hk3).1]; simp [coreWightmanInner_def]
  · rintro rfl; have hlam_sq_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
    obtain ⟨hW1_M, hb2_sq, _⟩ := hb2_formula hlam_sq_pos; rw [sub_self] at hb2_sq
    have hb1_pos : 0 < b 1 ^ 2 := hb1_sq.symm ▸ hlam_sq_pos
    have hb2_zero : b 2 = 0 := sq_eq_zero_iff.mp hb2_sq
    have hstop2 := coreLanczos_zero_of_stop β E Z H_core η_core (k := 1) hb2_zero
    refine ⟨hb1_sq, hb1_pos, hb2_zero, hb2_sq,
      (coreWightmanNorm_eq_zero_iff hZ (W 1) hW1_M).mp (by rwa [← coreLanczosB_succ]),
      (hstop2 2 (by omega)).1, hstop2, fun k ↦ ?_⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · exact (ha01 (hne_sq hb1_pos)).1
    · exact (ha01 (hne_sq hb1_pos)).2
    · dsimp only [O]; rw [(hstop2 k hk2).1]; simp [coreWightmanInner_def]

end WightmanLanczosStopping

end

end Papers.arxiv_2403_06391
