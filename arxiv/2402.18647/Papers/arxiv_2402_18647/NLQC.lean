module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid R. Asadi, Eric Culf, Alex May, "Rank
   lower bounds on non-local quantum computation", arXiv:2402.18647,
   https://arxiv.org/abs/2402.18647. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18647.EntropyContinuity
public import CslibFrontier.Foundations.Quantum.Bell
import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance

/-!
# General non-local quantum computation (NLQC) protocols and $f$-routing definitions

Defines the shared one-round NLQC protocol carrier (`NLQCProtocol`), Definition 2
(`def:qubitfrouting`) of `(ε₀, ε₁)`-correct `f`-routing and its diamond-norm variant, entanglement
cost infima (`fRoutingCost`, `fRoutingCostZero`, `fRoutingCostOne`, `fRoutingCostPerfect`), and the
factoring lemmas for the mid-protocol reduced states across Alice and Bob (`arXiv:2402.18647`,
Sections 2–3).

## Main definitions

* `Papers.arxiv_2402_18647.NLQCProtocol`: general one-round non-local quantum computation protocol
  with pure bipartite resource state `|Ψ⟩_{L R_E}` and first-round channels `alice x`, `bob y`.
* `Papers.arxiv_2402_18647.IsFRoutingCorrect`: Definition 2 (`def:qubitfrouting`),
  `(ε₀, ε₁)`-correctness of an `f`-routing protocol in root fidelity against `|Ψ⁺⟩_{RQ}`.
* `Papers.arxiv_2402_18647.IsFRoutingDiamondCorrect`: diamond-norm variant of `(ε₀, ε₁)`-correct
  `f`-routing (used in Theorem 14).
* `Papers.arxiv_2402_18647.fRoutingCostZero`, `fRoutingCostOne`, `fRoutingCostPerfect`:
  minimal entanglement cost `FR_0(f)`, `FR_1(f)`, and `pFR(f)`.
-/

public section

namespace Papers.arxiv_2402_18647

open Matrix Cslib.Quantum Finset QuantumChannel
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Auxiliary fidelity, Hilbert–Schmidt, and binary-entropy lemmas -/

section Helpers

/-- Root fidelity against a normalized pure state equals `√⟨ψ|ρ|ψ⟩`. -/
theorem rootFidelity_pureState_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    rootFidelity ρ (pureState ψ) = Real.sqrt (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)).re := by
  let P : Matrix ι ι ℂ := pureState ψ
  have hP_pos : P.PosSemidef := posSemidef_pureState ψ
  have hP_dm : IsDensityMatrix P := isDensityMatrix_pureState hψ
  have hP_sq : P * P = P := by
    have hnorm : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
      have h1 : inner ℂ ψ ψ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hψ]; simp
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      exact h1
    ext i j
    simp only [P, Matrix.mul_apply, pureState_apply]
    calc
      ∑ k : ι, ψ.ofLp i * star (ψ.ofLp k) * (ψ.ofLp k * star (ψ.ofLp j))
          = ψ.ofLp i * (star ψ.ofLp ⬝ᵥ ψ.ofLp) * star (ψ.ofLp j) := by
            simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
            refine sum_congr rfl fun k _ => by ring
      _ = ψ.ofLp i * star (ψ.ofLp j) := by rw [hnorm, mul_one]
  have hsqrtP : CFC.sqrt P = P :=
    (CFC.sqrt_eq_iff P P hP_pos.nonneg hP_pos.nonneg).mpr hP_sq
  let S : Matrix ι ι ℂ := CFC.sqrt ρ
  have hS_pos : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hS_sq : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hquad_nn : 0 ≤ star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 ψ.ofLp
  set c : ℝ := (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)).re
  have hc_nn : 0 ≤ c := (Complex.nonneg_iff.mp hquad_nn).1
  have hc_eq : star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) = (c : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp hquad_nn).2.symm
  have hPρP : (S * P)ᴴ * (S * P) = (c : ℂ) • P := by
    calc
      (S * P)ᴴ * (S * P) = P * (S * S) * P := by
        rw [conjTranspose_mul, hP_pos.isHermitian.eq, hS_pos.isHermitian.eq]
        simp only [Matrix.mul_assoc]
      _ = P * ρ * P := by rw [hS_sq]
      _ = (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)) • P := by
        ext i j
        simp only [P, Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul,
          dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
      _ = (c : ℂ) • P := by rw [hc_eq]
  have hA_pos : (((Real.sqrt c : ℝ) : ℂ) • P).PosSemidef :=
    hP_pos.smul (Complex.nonneg_iff.mpr ⟨by simp [Real.sqrt_nonneg], rfl⟩)
  have hA_sq : (((Real.sqrt c : ℝ) : ℂ) • P) * (((Real.sqrt c : ℝ) : ℂ) • P) =
      (S * P)ᴴ * (S * P) := by
    rw [hPρP, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP_sq]
    congr 1
    exact_mod_cast Real.mul_self_sqrt hc_nn
  have hsqrtSP : CFC.sqrt ((S * P)ᴴ * (S * P)) = ((Real.sqrt c : ℝ) : ℂ) • P :=
    (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
      hA_pos.nonneg).mpr hA_sq
  unfold rootFidelity Matrix.traceNorm
  rw [hsqrtP]
  change (CFC.sqrt ((S * P)ᴴ * (S * P))).trace.re = Real.sqrt c
  rw [hsqrtSP, Matrix.trace_smul, hP_dm.trace_eq_one, smul_eq_mul, mul_one, Complex.ofReal_re]

/-- Root fidelity between a product state `(I / |Q|) ⊗ τ` and the maximally entangled state
`Ψ⁺_{QQ}` equals `1 / |Q|`. -/
theorem rootFidelity_maximallyMixed_kronecker_maxEntangled {Q : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {τ : Matrix Q Q ℂ} (hτ : IsDensityMatrix τ) :
    rootFidelity (((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)) ⊗ₖ τ)
        (pureState (maxEntangled Q)) = (Fintype.card Q : ℝ)⁻¹ := by
  have hQ_pos : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hmix_pos : ((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)).PosSemidef := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Matrix.PosSemidef.one.smul
      (Complex.nonneg_iff.mpr ⟨by simp [inv_nonneg.mpr hQ_pos.le], rfl⟩)
  rw [rootFidelity_pureState_right (hmix_pos.kronecker hτ.posSemidef) norm_maxEntangled,
    star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace]
  have htr : (((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ))ᵀ * τ).trace / Fintype.card Q =
      (((Fintype.card Q : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, hτ.trace_eq_one, smul_eq_mul, mul_one, div_eq_mul_inv]
    push_cast
    ring
  rw [htr, Complex.ofReal_re, Real.sqrt_sq (inv_nonneg.mpr hQ_pos.le)]

/-- For any Hermitian matrix `H`, `Tr(H * H).re = ∑ i, ∑ j, ‖H i j‖ ^ 2 ≥ 0` and vanishes iff
`H = 0`. -/
theorem trace_mul_self_re_eq_sum_norm_sq {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    (H * H).trace.re = ∑ i : ι, ∑ j : ι, ‖H i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hij : H j i = star (H i j) := by
    simpa only [conjTranspose_apply] using congrFun (congrFun hH.eq j) i |>.symm
  rw [hij, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem trace_mul_self_re_nonneg {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) : 0 ≤ (H * H).trace.re := by
  rw [trace_mul_self_re_eq_sum_norm_sq hH]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem trace_mul_self_re_eq_zero_iff {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) : (H * H).trace.re = 0 ↔ H = 0 := by
  rw [trace_mul_self_re_eq_sum_norm_sq hH]
  constructor
  · intro h0
    ext i j
    have hi : ∑ j' : ι, ‖H i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h0 i (Finset.mem_univ i)
    have hij : ‖H i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    have hnorm : ‖H i j‖ = 0 := by nlinarith [norm_nonneg (H i j)]
    exact norm_eq_zero.mp hnorm
  · intro h0; subst h0; simp

/-- The trace of a product of two Hermitian matrices is real: `Tr(A B) = (Tr(A B).re : ℂ)`. -/
theorem trace_mul_eq_ofReal_re_of_isHermitian {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = ((A * B).trace.re : ℂ) := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

/-- Operator-basis decomposition of the maximally entangled pure state `|Ψ⁺⟩⟨Ψ⁺|`. -/
theorem pureState_maxEntangled_decomp (ι : Type*) [Fintype ι] [DecidableEq ι] :
    pureState (maxEntangled ι) =
      ∑ p : ι × ι, ((Fintype.card ι : ℂ)⁻¹) • (single p.1 p.2 (1 : ℂ) ⊗ₖ single p.1 p.2 1) := by
  have hsq : ((Real.sqrt (Fintype.card ι) : ℂ)⁻¹) *
      ((Real.sqrt (Fintype.card ι) : ℂ)⁻¹) = (Fintype.card ι : ℂ)⁻¹ := by
    have h1 : (Real.sqrt (Fintype.card ι))⁻¹ * (Real.sqrt (Fintype.card ι))⁻¹ =
        (Fintype.card ι : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, h1, Complex.ofReal_inv, Complex.ofReal_natCast]
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  simp only [pureState_apply, maxEntangled_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, kroneckerMap_apply, single_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u₁]
  · rw [Finset.sum_eq_single u₂]
    · by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂
      · subst h1; subst h2
        simp [RCLike.star_def, Complex.conj_ofReal, hsq]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · intro x _ hx; simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x _ hx; simp [hx]
  · intro hm; exact (hm (Finset.mem_univ _)).elim


end Helpers

/-! ### General NLQC protocol and $f$-routing definitions -/

/-- A one-round **non-local quantum computation (NLQC) protocol** for classical inputs `(x, y)`
and quantum input `Q` (Figures 1–2 of `arXiv:2402.18647`).

Alice holds `(x, Q)` and half `L` of a pure entangled resource state `|Ψ⟩_{L R_E}`; Bob holds `y`
and `R_E`. In round 1, Alice applies `alice x : Q × L → M₀ × M₀'` (keeping `M₀` and sending `M₀'`
to Bob) and Bob applies `bob y : R_E → M₁ × M₁'` (sending `M₁` to Alice and keeping `M₁'`).
After the simultaneous exchange, Alice holds `M = M₀ × M₁` and Bob holds `M' = M₀' × M₁'`. -/
structure NLQCProtocol (X Y Q : Type*) [Fintype Q] [DecidableEq Q] where
  /-- Alice's half of the shared resource state. -/
  L : Type
  /-- Finiteness of Alice's resource register `L`. -/
  [instFintypeL : Fintype L]
  /-- Decidable equality on Alice's resource register `L`. -/
  [instDecEqL : DecidableEq L]
  /-- Bob's half of the shared resource state. -/
  R_E : Type
  /-- Finiteness of Bob's resource register `R_E`. -/
  [instFintypeR_E : Fintype R_E]
  /-- Decidable equality on Bob's resource register `R_E`. -/
  [instDecEqR_E : DecidableEq R_E]
  /-- System kept by Alice (`M_0`). -/
  M₀ : Type
  /-- Finiteness of Alice's kept register `M_0`. -/
  [instFintypeM₀ : Fintype M₀]
  /-- Decidable equality on Alice's kept register `M_0`. -/
  [instDecEqM₀ : DecidableEq M₀]
  /-- System sent by Alice to Bob (`M_0'`). -/
  M₀' : Type
  /-- Finiteness of Alice's sent register `M_0'`. -/
  [instFintypeM₀' : Fintype M₀']
  /-- Decidable equality on Alice's sent register `M_0'`. -/
  [instDecEqM₀' : DecidableEq M₀']
  /-- System sent by Bob to Alice (`M_1`). -/
  M₁ : Type
  /-- Finiteness of Bob's sent register `M_1`. -/
  [instFintypeM₁ : Fintype M₁]
  /-- Decidable equality on Bob's sent register `M_1`. -/
  [instDecEqM₁ : DecidableEq M₁]
  /-- System kept by Bob (`M_1'`). -/
  M₁' : Type
  /-- Finiteness of Bob's kept register `M_1'`. -/
  [instFintypeM₁' : Fintype M₁']
  /-- Decidable equality on Bob's kept register `M_1'`. -/
  [instDecEqM₁' : DecidableEq M₁']
  /-- Pure bipartite entangled resource state `|Ψ⟩_{L R_E}`. -/
  resource : EuclideanSpace ℂ (L × R_E)
  /-- Normalization `‖|Ψ⟩_{L R_E}‖ = 1`. -/
  resource_norm : ‖resource‖ = 1
  /-- Alice's first-round channel `N^x : Q × L → M₀ × M₀'`. -/
  alice : X → QuantumChannel (Q × L) (M₀ × M₀')
  /-- Bob's first-round channel `M^y : R_E → M₁ × M₁'`. -/
  bob : Y → QuantumChannel R_E (M₁ × M₁')

namespace NLQCProtocol

variable {X Y Q : Type*} [Fintype Q] [DecidableEq Q]

instance fintypeL (P : NLQCProtocol X Y Q) : Fintype P.L := P.instFintypeL
instance decEqL (P : NLQCProtocol X Y Q) : DecidableEq P.L := P.instDecEqL
instance fintypeR_E (P : NLQCProtocol X Y Q) : Fintype P.R_E := P.instFintypeR_E
instance decEqR_E (P : NLQCProtocol X Y Q) : DecidableEq P.R_E := P.instDecEqR_E
instance fintypeM₀ (P : NLQCProtocol X Y Q) : Fintype P.M₀ := P.instFintypeM₀
instance decEqM₀ (P : NLQCProtocol X Y Q) : DecidableEq P.M₀ := P.instDecEqM₀
instance fintypeM₀' (P : NLQCProtocol X Y Q) : Fintype P.M₀' := P.instFintypeM₀'
instance decEqM₀' (P : NLQCProtocol X Y Q) : DecidableEq P.M₀' := P.instDecEqM₀'
instance fintypeM₁ (P : NLQCProtocol X Y Q) : Fintype P.M₁ := P.instFintypeM₁
instance decEqM₁ (P : NLQCProtocol X Y Q) : DecidableEq P.M₁ := P.instDecEqM₁
instance fintypeM₁' (P : NLQCProtocol X Y Q) : Fintype P.M₁' := P.instFintypeM₁'
instance decEqM₁' (P : NLQCProtocol X Y Q) : DecidableEq P.M₁' := P.instDecEqM₁'

/-- Alice's combined mid-protocol register `M = M₀ × M₁`. -/
abbrev M (P : NLQCProtocol X Y Q) : Type := P.M₀ × P.M₁

/-- Bob's combined mid-protocol register `M' = M₀' × M₁'`. -/
abbrev M' (P : NLQCProtocol X Y Q) : Type := P.M₀' × P.M₁'

/-- Schmidt rank `d_E` of the shared resource state `|Ψ⟩_{L R_E}`. -/
noncomputable def resourceSchmidtRank (P : NLQCProtocol X Y Q) : ℕ :=
  schmidtRank P.resource

/-- Entanglement cost `log₂ d_E` of an NLQC protocol. -/
noncomputable def entanglementCost (P : NLQCProtocol X Y Q) : ℝ :=
  Real.logb 2 (P.resourceSchmidtRank : ℝ)

theorem resourceSchmidtRank_eq (P : NLQCProtocol X Y Q) :
    P.resourceSchmidtRank = schmidtRank P.resource := by rfl

theorem entanglementCost_eq (P : NLQCProtocol X Y Q) :
    P.entanglementCost = Real.logb 2 (P.resourceSchmidtRank : ℝ) := by rfl

theorem resourceSchmidtRank_pos (P : NLQCProtocol X Y Q) : 0 < P.resourceSchmidtRank :=
  schmidtRank_pos_of_norm_eq_one P.resource_norm

theorem entanglementCost_nonneg (P : NLQCProtocol X Y Q) : 0 ≤ P.entanglementCost :=
  Real.logb_nonneg one_lt_two (by exact_mod_cast P.resourceSchmidtRank_pos)

/-- Equivalence regrouping `(M₀ × M₀') × (M₁ × M₁')` into `M × M' = (M₀ × M₁) × (M₀' × M₁')`. -/
@[expose] def regroupEquiv (P : NLQCProtocol X Y Q) :
    (P.M₀ × P.M₀') × (P.M₁ × P.M₁') ≃ P.M × P.M' where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Channel appending the pure resource state `|Ψ⟩_{L R_E}` to `Q`:
`ρ_Q ↦ reindex (prodAssoc.symm) (ρ_Q ⊗ |Ψ⟩⟨Ψ|_{L R_E})`. -/
noncomputable def appendResourceChan (P : NLQCProtocol X Y Q) :
    QuantumChannel Q ((Q × P.L) × P.R_E) :=
  (ofEquiv (Equiv.prodAssoc Q P.L P.R_E).symm).comp
    (((constChan Unit (pureState P.resource)
      (isDensityMatrix_pureState P.resource_norm)).idTensor Q).comp
      (ofEquiv (Equiv.prodPUnit Q).symm))

theorem apply_appendResourceChan (P : NLQCProtocol X Y Q) (ρ : Matrix Q Q ℂ) :
    P.appendResourceChan.apply ρ =
      reindex (Equiv.prodAssoc Q P.L P.R_E).symm (Equiv.prodAssoc Q P.L P.R_E).symm
        (ρ ⊗ₖ pureState P.resource) := by
  rw [appendResourceChan, apply_comp, apply_comp, apply_ofEquiv, apply_idTensor_constChan,
    apply_ofEquiv]
  congr 1
  have hptr : Cslib.Quantum.partialTraceRight
      (reindex (Equiv.prodPUnit Q).symm (Equiv.prodPUnit Q).symm ρ) = ρ := by
    ext i j
    simp [Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply]
  rw [hptr]

/-- Combined first-round channel `N^{x,y}_{Q → M × M'}` (Definition 2). -/
noncomputable def firstRoundChannel (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    QuantumChannel Q (P.M × P.M') :=
  (ofEquiv P.regroupEquiv).comp (((P.alice x).tensor (P.bob y)).comp P.appendResourceChan)

/-- Alice's marginal first-round channel `tr_{M'} ∘ N^{x,y}_{Q → M × M'} : Q → M`. -/
noncomputable def firstRoundChannelAlice (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    QuantumChannel Q P.M :=
  (partialTraceRightChan P.M P.M').comp (P.firstRoundChannel x y)

/-- Bob's marginal first-round channel `tr_M ∘ N^{x,y}_{Q → M × M'} : Q → M'`. -/
noncomputable def firstRoundChannelBob (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    QuantumChannel Q P.M' :=
  (partialTraceLeftChan P.M P.M').comp (P.firstRoundChannel x y)

/-- Mid-protocol state `ρ_{R M M'}(x, y) = (id_R ⊗ N^{x,y})(Ψ⁺_{RQ})`. -/
noncomputable def midState (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    Matrix (Q × (P.M × P.M')) (Q × (P.M × P.M')) ℂ :=
  ((P.firstRoundChannel x y).idTensor Q).apply (pureState (maxEntangled Q))

/-- Alice's mid-protocol reduced state `ρ_{R M}(x, y) = (id_R ⊗ tr_{M'} ∘ N^{x,y})(Ψ⁺_{RQ})`. -/
noncomputable def midStateAlice (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    Matrix (Q × P.M) (Q × P.M) ℂ :=
  ((P.firstRoundChannelAlice x y).idTensor Q).apply (pureState (maxEntangled Q))

/-- Bob's mid-protocol reduced state `ρ_{R M'}(x, y) = (id_R ⊗ tr_M ∘ N^{x,y})(Ψ⁺_{RQ})`. -/
noncomputable def midStateBob (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    Matrix (Q × P.M') (Q × P.M') ℂ :=
  ((P.firstRoundChannelBob x y).idTensor Q).apply (pureState (maxEntangled Q))

theorem apply_firstRoundChannel (P : NLQCProtocol X Y Q) (x : X) (y : Y) (ρ : Matrix Q Q ℂ) :
    (P.firstRoundChannel x y).apply ρ =
      reindex P.regroupEquiv P.regroupEquiv
        (((P.alice x).tensor (P.bob y)).apply (P.appendResourceChan.apply ρ)) := by
  rw [firstRoundChannel, apply_comp, apply_comp, apply_ofEquiv]

theorem apply_firstRoundChannelAlice (P : NLQCProtocol X Y Q) (x : X) (y : Y) (ρ : Matrix Q Q ℂ) :
    (P.firstRoundChannelAlice x y).apply ρ =
      Cslib.Quantum.partialTraceRight ((P.firstRoundChannel x y).apply ρ) := by
  rw [firstRoundChannelAlice, apply_comp, apply_partialTraceRightChan]

theorem apply_firstRoundChannelBob (P : NLQCProtocol X Y Q) (x : X) (y : Y) (ρ : Matrix Q Q ℂ) :
    (P.firstRoundChannelBob x y).apply ρ =
      Cslib.Quantum.partialTraceLeft ((P.firstRoundChannel x y).apply ρ) := by
  rw [firstRoundChannelBob, apply_comp, apply_partialTraceLeftChan]

theorem midState_eq (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    P.midState x y = ((P.firstRoundChannel x y).idTensor Q).apply (pureState (maxEntangled Q)) := by
  rfl

theorem midStateAlice_eq (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    P.midStateAlice x y =
      ((P.firstRoundChannelAlice x y).idTensor Q).apply (pureState (maxEntangled Q)) := by rfl

theorem midStateBob_eq (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    P.midStateBob x y =
      ((P.firstRoundChannelBob x y).idTensor Q).apply (pureState (maxEntangled Q)) := by rfl

theorem isDensityMatrix_midState [Nonempty Q] (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    IsDensityMatrix (P.midState x y) :=
  ((P.firstRoundChannel x y).idTensor Q).isDensityMatrix_apply
    (isDensityMatrix_pureState norm_maxEntangled)

theorem isDensityMatrix_midStateAlice [Nonempty Q] (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    IsDensityMatrix (P.midStateAlice x y) :=
  ((P.firstRoundChannelAlice x y).idTensor Q).isDensityMatrix_apply
    (isDensityMatrix_pureState norm_maxEntangled)

theorem isDensityMatrix_midStateBob [Nonempty Q] (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    IsDensityMatrix (P.midStateBob x y) :=
  ((P.firstRoundChannelBob x y).idTensor Q).isDensityMatrix_apply
    (isDensityMatrix_pureState norm_maxEntangled)

theorem partialTraceRight_midState (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    Cslib.Quantum.partialTraceRight (P.midState x y) =
      (Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ) := by
  rw [midState, QuantumChannel.partialTraceRight_apply_idTensor,
    Cslib.Quantum.partialTraceRight_pureState_maxEntangled]

theorem partialTraceRight_midStateAlice (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    Cslib.Quantum.partialTraceRight (P.midStateAlice x y) =
      (Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ) := by
  rw [midStateAlice, QuantumChannel.partialTraceRight_apply_idTensor,
    Cslib.Quantum.partialTraceRight_pureState_maxEntangled]

theorem partialTraceRight_midStateBob (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    Cslib.Quantum.partialTraceRight (P.midStateBob x y) =
      (Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ) := by
  rw [midStateBob, QuantumChannel.partialTraceRight_apply_idTensor,
    Cslib.Quantum.partialTraceRight_pureState_maxEntangled]

theorem midStateAlice_eq_partialTraceRight_midState (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    P.midStateAlice x y =
      Cslib.Quantum.partialTraceRight
        (reindex (Equiv.prodAssoc Q P.M P.M').symm (Equiv.prodAssoc Q P.M P.M').symm
          (P.midState x y)) := by
  rw [midStateAlice, firstRoundChannelAlice, apply_idTensor_comp]
  change ((partialTraceRightChan P.M P.M').idTensor Q).apply (P.midState x y) = _
  have h1 : ∀ ρ : Matrix (Q × (P.M × P.M')) (Q × (P.M × P.M')) ℂ,
      ((partialTraceRightChan P.M P.M').idTensor Q).apply ρ =
      Cslib.Quantum.partialTraceRight
        (reindex (Equiv.prodAssoc Q P.M P.M').symm (Equiv.prodAssoc Q P.M P.M').symm ρ) := by
    intro ρ
    have hρ : ρ = ∑ r₁' : Q, ∑ r₂' : Q,
        single r₁' r₂' (1 : ℂ) ⊗ₖ Matrix.of fun p q => ρ (r₁', p) (r₂', q) := by
      ext ⟨r₁', p⟩ ⟨r₂', q⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
      rw [Finset.sum_eq_single r₁']
      · rw [Finset.sum_eq_single r₂']
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    conv_lhs => rw [hρ, map_sum]
    ext ⟨q₁, a₁⟩ ⟨q₂, a₂⟩
    rw [Matrix.sum_apply]
    simp_rw [map_sum, Matrix.sum_apply, apply_idTensor_kronecker, apply_partialTraceRightChan]
    rw [Finset.sum_eq_single q₁]
    · rw [Finset.sum_eq_single q₂]
      · simp [Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply]
      · intro y _ hy; simp [hy]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x _ hx; simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  exact h1 (P.midState x y)

theorem midStateBob_eq_partialTraceRight_midState (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    P.midStateBob x y =
      Cslib.Quantum.partialTraceRight
        (reindex (Equiv.prodAssoc Q P.M' P.M).symm (Equiv.prodAssoc Q P.M' P.M).symm
          (reindex (Equiv.prodCongr (Equiv.refl Q) (Equiv.prodComm P.M P.M'))
            (Equiv.prodCongr (Equiv.refl Q) (Equiv.prodComm P.M P.M')) (P.midState x y))) := by
  rw [midStateBob, firstRoundChannelBob, apply_idTensor_comp]
  have h1 : ∀ ρ : Matrix (Q × (P.M × P.M')) (Q × (P.M × P.M')) ℂ,
      ((partialTraceLeftChan P.M P.M').idTensor Q).apply ρ =
      Cslib.Quantum.partialTraceRight
        (reindex (Equiv.prodAssoc Q P.M' P.M).symm (Equiv.prodAssoc Q P.M' P.M).symm
          (reindex (Equiv.prodCongr (Equiv.refl Q) (Equiv.prodComm P.M P.M'))
            (Equiv.prodCongr (Equiv.refl Q) (Equiv.prodComm P.M P.M')) ρ)) := by
    intro ρ
    have hρ : ρ = ∑ r₁' : Q, ∑ r₂' : Q,
        single r₁' r₂' (1 : ℂ) ⊗ₖ Matrix.of fun p q => ρ (r₁', p) (r₂', q) := by
      ext ⟨r₁', p⟩ ⟨r₂', q⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
      rw [Finset.sum_eq_single r₁']
      · rw [Finset.sum_eq_single r₂']
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    conv_lhs => rw [hρ, map_sum]
    ext ⟨q₁, b₁⟩ ⟨q₂, b₂⟩
    rw [Matrix.sum_apply]
    simp_rw [map_sum, Matrix.sum_apply, apply_idTensor_kronecker, apply_partialTraceLeftChan]
    rw [Finset.sum_eq_single q₁]
    · rw [Finset.sum_eq_single q₂]
      · simp [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
          reindex_apply, submatrix_apply]
      · intro y _ hy; simp [hy]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x _ hx; simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  exact h1 (P.midState x y)

/-- Swap the roles of Alice's and Bob's mid-protocol outputs `M` and `M'` (keeps the exact same
resource state and Schmidt rank). -/
@[expose] noncomputable def swapOutputs (P : NLQCProtocol X Y Q) : NLQCProtocol X Y Q where
  L := P.L
  R_E := P.R_E
  M₀ := P.M₀'
  M₀' := P.M₀
  M₁ := P.M₁'
  M₁' := P.M₁
  resource := P.resource
  resource_norm := P.resource_norm
  alice x := (ofEquiv (Equiv.prodComm P.M₀ P.M₀')).comp (P.alice x)
  bob y := (ofEquiv (Equiv.prodComm P.M₁ P.M₁')).comp (P.bob y)

theorem resourceSchmidtRank_swapOutputs (P : NLQCProtocol X Y Q) :
    P.swapOutputs.resourceSchmidtRank = P.resourceSchmidtRank := by
  rfl

theorem firstRoundChannelAlice_swapOutputs (P : NLQCProtocol X Y Q) (x : X) (y : Y)
    (ρ : Matrix Q Q ℂ) :
    (P.swapOutputs.firstRoundChannelAlice x y).apply ρ =
      (P.firstRoundChannelBob x y).apply ρ := by
  have htensor : ∀ Z : Matrix ((Q × P.L) × P.R_E) ((Q × P.L) × P.R_E) ℂ,
      (((ofEquiv (Equiv.prodComm P.M₀ P.M₀')).comp (P.alice x)).tensor
        ((ofEquiv (Equiv.prodComm P.M₁ P.M₁')).comp (P.bob y))).apply Z =
      reindex (Equiv.prodCongr (Equiv.prodComm P.M₀ P.M₀') (Equiv.prodComm P.M₁ P.M₁'))
        (Equiv.prodCongr (Equiv.prodComm P.M₀ P.M₀') (Equiv.prodComm P.M₁ P.M₁'))
        (((P.alice x).tensor (P.bob y)).apply Z) := by
    intro Z
    have hZ : Z = ∑ a₁ : Q × P.L, ∑ a₂ : Q × P.L,
        single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.of fun b₁ b₂ => Z (a₁, b₁) (a₂, b₂) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single a₂]
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hZ, map_sum, map_sum]
    ext ⟨⟨p₀, p₁⟩, ⟨q₀, q₁⟩⟩ ⟨⟨p₀', p₁'⟩, ⟨q₀', q₁'⟩⟩
    simp only [reindex_apply, submatrix_apply, Matrix.sum_apply]
    refine sum_congr rfl fun a₁ _ => ?_
    simp_rw [map_sum, Matrix.sum_apply, apply_tensor_kronecker, apply_comp, apply_ofEquiv]
    refine sum_congr rfl fun a₂ _ => ?_
    simp [kroneckerMap_apply, reindex_apply, submatrix_apply]
  rw [firstRoundChannelAlice, firstRoundChannelBob, firstRoundChannel, firstRoundChannel,
    apply_comp, apply_comp, apply_comp, apply_comp, apply_comp, apply_comp,
    apply_partialTraceRightChan, apply_partialTraceLeftChan, apply_ofEquiv, apply_ofEquiv]
  let eSw : ((P.M₀' × P.M₀) × (P.M₁' × P.M₁)) ≃ ((P.M₀' × P.M₁') × (P.M₀ × P.M₁)) :=
    { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      invFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  change Cslib.Quantum.partialTraceRight
      (reindex eSw eSw
        ((((ofEquiv (Equiv.prodComm P.M₀ P.M₀')).comp (P.alice x)).tensor
          ((ofEquiv (Equiv.prodComm P.M₁ P.M₁')).comp (P.bob y))).apply
            (P.appendResourceChan.apply ρ))) = _
  rw [htensor]
  ext ⟨m₀', m₁'⟩ ⟨n₀', n₁'⟩
  rw [Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.partialTraceLeft_apply]
  simp [reindex_apply, eSw, regroupEquiv, Fintype.sum_prod_type]

theorem firstRoundChannelBob_swapOutputs (P : NLQCProtocol X Y Q) (x : X) (y : Y)
    (ρ : Matrix Q Q ℂ) :
    (P.swapOutputs.firstRoundChannelBob x y).apply ρ =
      (P.firstRoundChannelAlice x y).apply ρ := by
  have htensor : ∀ Z : Matrix ((Q × P.L) × P.R_E) ((Q × P.L) × P.R_E) ℂ,
      (((ofEquiv (Equiv.prodComm P.M₀ P.M₀')).comp (P.alice x)).tensor
        ((ofEquiv (Equiv.prodComm P.M₁ P.M₁')).comp (P.bob y))).apply Z =
      reindex (Equiv.prodCongr (Equiv.prodComm P.M₀ P.M₀') (Equiv.prodComm P.M₁ P.M₁'))
        (Equiv.prodCongr (Equiv.prodComm P.M₀ P.M₀') (Equiv.prodComm P.M₁ P.M₁'))
        (((P.alice x).tensor (P.bob y)).apply Z) := by
    intro Z
    have hZ : Z = ∑ a₁ : Q × P.L, ∑ a₂ : Q × P.L,
        single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.of fun b₁ b₂ => Z (a₁, b₁) (a₂, b₂) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single a₂]
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hZ, map_sum, map_sum]
    ext ⟨⟨p₀, p₁⟩, ⟨q₀, q₁⟩⟩ ⟨⟨p₀', p₁'⟩, ⟨q₀', q₁'⟩⟩
    simp only [reindex_apply, submatrix_apply, Matrix.sum_apply]
    refine sum_congr rfl fun a₁ _ => ?_
    simp_rw [map_sum, Matrix.sum_apply, apply_tensor_kronecker, apply_comp, apply_ofEquiv]
    refine sum_congr rfl fun a₂ _ => ?_
    simp [kroneckerMap_apply, reindex_apply, submatrix_apply]
  rw [firstRoundChannelBob, firstRoundChannelAlice, firstRoundChannel, firstRoundChannel,
    apply_comp, apply_comp, apply_comp, apply_comp, apply_comp, apply_comp,
    apply_partialTraceLeftChan, apply_partialTraceRightChan, apply_ofEquiv, apply_ofEquiv]
  let eSw : ((P.M₀' × P.M₀) × (P.M₁' × P.M₁)) ≃ ((P.M₀' × P.M₁') × (P.M₀ × P.M₁)) :=
    { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      invFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  change Cslib.Quantum.partialTraceLeft
      (reindex eSw eSw
        ((((ofEquiv (Equiv.prodComm P.M₀ P.M₀')).comp (P.alice x)).tensor
          ((ofEquiv (Equiv.prodComm P.M₁ P.M₁')).comp (P.bob y))).apply
            (P.appendResourceChan.apply ρ))) = _
  rw [htensor]
  ext ⟨m₀, m₁⟩ ⟨n₀, n₁⟩
  rw [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply]
  simp [reindex_apply, eSw, regroupEquiv, Fintype.sum_prod_type]

theorem midStateAlice_swapOutputs (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    P.swapOutputs.midStateAlice x y = P.midStateBob x y := by
  have hlifts : ∀ (Φ₁ Φ₂ : QuantumChannel Q P.M') (Z : Matrix (Q × Q) (Q × Q) ℂ),
      (∀ M, Φ₁.apply M = Φ₂.apply M) → (Φ₁.idTensor Q).apply Z = (Φ₂.idTensor Q).apply Z := by
    intro Φ₁ Φ₂ Z hEq
    have hZ : Z = ∑ r₁ : Q, ∑ r₂ : Q,
        single r₁ r₂ (1 : ℂ) ⊗ₖ Matrix.of fun q₁ q₂ => Z (r₁, q₁) (r₂, q₂) := by
      ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
      rw [Finset.sum_eq_single r₁]
      · rw [Finset.sum_eq_single r₂]
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hZ, map_sum, map_sum]
    refine sum_congr rfl fun r₁ _ => ?_
    rw [map_sum, map_sum]
    refine sum_congr rfl fun r₂ _ => ?_
    rw [apply_idTensor_kronecker, apply_idTensor_kronecker, hEq]
  exact hlifts _ _ _ (P.firstRoundChannelAlice_swapOutputs x y)

theorem midStateBob_swapOutputs (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    P.swapOutputs.midStateBob x y = P.midStateAlice x y := by
  have hlifts : ∀ (Φ₁ Φ₂ : QuantumChannel Q P.M) (Z : Matrix (Q × Q) (Q × Q) ℂ),
      (∀ M, Φ₁.apply M = Φ₂.apply M) → (Φ₁.idTensor Q).apply Z = (Φ₂.idTensor Q).apply Z := by
    intro Φ₁ Φ₂ Z hEq
    have hZ : Z = ∑ r₁ : Q, ∑ r₂ : Q,
        single r₁ r₂ (1 : ℂ) ⊗ₖ Matrix.of fun q₁ q₂ => Z (r₁, q₁) (r₂, q₂) := by
      ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
      rw [Finset.sum_eq_single r₁]
      · rw [Finset.sum_eq_single r₂]
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hZ, map_sum, map_sum]
    refine sum_congr rfl fun r₁ _ => ?_
    rw [map_sum, map_sum]
    refine sum_congr rfl fun r₂ _ => ?_
    rw [apply_idTensor_kronecker, apply_idTensor_kronecker, hEq]
  exact hlifts _ _ _ (P.firstRoundChannelBob_swapOutputs x y)

end NLQCProtocol

/-! ### Definition 2: $f$-routing correctness and entanglement cost -/

/-- **Definition 2 (`def:qubitfrouting`)**: an NLQC protocol `P` completes the `f`-routing task
`(ε₀, ε₁)`-correctly if Alice can recover `Q` with root fidelity `≥ 1 - ε₀` whenever `f (x, y) =
false`, and Bob can recover `Q` with root fidelity `≥ 1 - ε₁` whenever `f (x, y) = true`. -/
@[expose] def IsFRoutingCorrect {X Y Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : NLQCProtocol X Y Q) (f : X × Y → Bool) (ε₀ ε₁ : ℝ) : Prop :=
  (∀ x y, f (x, y) = false →
    ∃ D : QuantumChannel P.M Q,
      1 - ε₀ ≤ rootFidelity ((D.idTensor Q).apply (P.midStateAlice x y))
        (pureState (maxEntangled Q))) ∧
  (∀ x y, f (x, y) = true →
    ∃ D : QuantumChannel P.M' Q,
      1 - ε₁ ≤ rootFidelity ((D.idTensor Q).apply (P.midStateBob x y))
        (pureState (maxEntangled Q)))

/-- Diamond-norm `(ε₀, ε₁)`-correctness of an `f`-routing protocol (used in Theorem 14):
`‖D ∘ tr_{M'} ∘ N^{x,y} - id_Q‖_◇ ≤ ε₀` when `f (x, y) = false`, and
`‖D ∘ tr_M ∘ N^{x,y} - id_Q‖_◇ ≤ ε₁` when `f (x, y) = true`. -/
@[expose] def IsFRoutingDiamondCorrect {X Y Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : NLQCProtocol X Y Q) (f : X × Y → Bool) (ε₀ ε₁ : ℝ) : Prop :=
  (∀ x y, f (x, y) = false →
    ∃ D : QuantumChannel P.M Q,
      diamondNormDiff (D.comp (P.firstRoundChannelAlice x y)) (QuantumChannel.id Q) ≤ ε₀) ∧
  (∀ x y, f (x, y) = true →
    ∃ D : QuantumChannel P.M' Q,
      diamondNormDiff (D.comp (P.firstRoundChannelBob x y)) (QuantumChannel.id Q) ≤ ε₁)

/-- Diamond-norm `(ε₀, ε₁)`-correctness implies `(ε₀ / 2, ε₁ / 2)`-fidelity correctness (and hence
`(ε₀, ε₁)`-fidelity correctness for `ε₀, ε₁ ≥ 0`). -/
theorem isFRoutingCorrect_half_of_diamond {X Y Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {P : NLQCProtocol X Y Q} {f : X × Y → Bool} {ε₀ ε₁ : ℝ}
    (h : IsFRoutingDiamondCorrect P f ε₀ ε₁) :
    IsFRoutingCorrect P f (ε₀ / 2) (ε₁ / 2) := by
  have hbridge : ∀ {B : Type} [Fintype B] [DecidableEq B]
      (Φ : QuantumChannel Q B) (D : QuantumChannel B Q) (ε : ℝ),
      diamondNormDiff (D.comp Φ) (QuantumChannel.id Q) ≤ ε →
      1 - ε / 2 ≤ rootFidelity ((D.idTensor Q).apply ((Φ.idTensor Q).apply
        (pureState (maxEntangled Q)))) (pureState (maxEntangled Q)) := by
    intro B _ _ Φ D ε hbd
    let ψ := pureState (maxEntangled Q)
    let σ := (D.idTensor Q).apply ((Φ.idTensor Q).apply ψ)
    have hψ : IsDensityMatrix ψ := isDensityMatrix_pureState norm_maxEntangled
    have h1 : (σ - ψ).traceNorm ≤ ε := by
      have h0 := traceNorm_idTensor_sub_le_diamondNormDiff Q (D.comp Φ) (QuantumChannel.id Q) hψ
      rw [apply_idTensor_comp, apply_idTensor_id] at h0
      exact h0.trans hbd
    have hF : 1 - rootFidelity σ ψ ≤ (σ - ψ).traceNorm / 2 :=
      one_sub_rootFidelity_le_traceDistance
        ((D.idTensor Q).isDensityMatrix_apply ((Φ.idTensor Q).isDensityMatrix_apply hψ)) hψ
    linarith
  exact ⟨fun x y hxy => by
      obtain ⟨D, hD⟩ := h.1 x y hxy
      refine ⟨D, ?_⟩
      rw [NLQCProtocol.midStateAlice]
      exact hbridge (P.firstRoundChannelAlice x y) D ε₀ hD,
    fun x y hxy => by
      obtain ⟨D, hD⟩ := h.2 x y hxy
      refine ⟨D, ?_⟩
      rw [NLQCProtocol.midStateBob]
      exact hbridge (P.firstRoundChannelBob x y) D ε₁ hD⟩

theorem isFRoutingCorrect_of_diamond {X Y Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {P : NLQCProtocol X Y Q} {f : X × Y → Bool} {ε₀ ε₁ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (h : IsFRoutingDiamondCorrect P f ε₀ ε₁) :
    IsFRoutingCorrect P f ε₀ ε₁ := by
  have hh := isFRoutingCorrect_half_of_diamond h
  exact ⟨fun x y hxy => let ⟨D, hD⟩ := hh.1 x y hxy; ⟨D, by linarith⟩,
    fun x y hxy => let ⟨D, hD⟩ := hh.2 x y hxy; ⟨D, by linarith⟩⟩

/-- Swapping Alice's and Bob's outputs converts an `(ε₀, ε₁)`-correct `f`-routing protocol into an
`(ε₁, ε₀)`-correct `(¬f)`-routing protocol with identical entanglement cost. -/
theorem isFRoutingCorrect_swapOutputs {X Y Q : Type*} [Fintype Q] [DecidableEq Q]
    {P : NLQCProtocol X Y Q} {f : X × Y → Bool} {ε₀ ε₁ : ℝ}
    (h : IsFRoutingCorrect P f ε₀ ε₁) :
    IsFRoutingCorrect P.swapOutputs (fun p => !(f p)) ε₁ ε₀ := by
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
  · have hf : f (x, y) = true := by cases hf' : f (x, y) <;> simp [hf'] at hxy ⊢
    obtain ⟨D, hD⟩ := h.2 x y hf
    refine ⟨D, ?_⟩
    rwa [P.midStateAlice_swapOutputs]
  · have hf : f (x, y) = false := by cases hf' : f (x, y) <;> simp [hf'] at hxy ⊢
    obtain ⟨D, hD⟩ := h.1 x y hf
    refine ⟨D, ?_⟩
    rwa [P.midStateBob_swapOutputs]

/-- Minimal entanglement cost for `(ε₀, ε₁)`-correct qubit `f`-routing (`Q = Bool`). -/
@[expose] noncomputable def fRoutingCost {X Y : Type*} (f : X × Y → Bool) (ε₀ ε₁ : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ P : NLQCProtocol X Y Bool,
    IsFRoutingCorrect P f ε₀ ε₁ ∧ c = P.entanglementCost }

/-- `FR_0(f)`: minimal entanglement cost for qubit `f`-routing with `ε₀ = 0, ε₁ = 0.05`. -/
@[expose] noncomputable def fRoutingCostZero {X Y : Type*} (f : X × Y → Bool) : ℝ :=
  fRoutingCost f 0 (1 / 20)

/-- `FR_1(f)`: minimal entanglement cost for qubit `f`-routing with `ε₀ = 0.05, ε₁ = 0`. -/
@[expose] noncomputable def fRoutingCostOne {X Y : Type*} (f : X × Y → Bool) : ℝ :=
  fRoutingCost f (1 / 20) 0

/-- `pFR(f)`: minimal entanglement cost for perfectly correct qubit `f`-routing (`ε₀ = ε₁ = 0`). -/
@[expose] noncomputable def fRoutingCostPerfect {X Y : Type*} (f : X × Y → Bool) : ℝ :=
  fRoutingCost f 0 0

theorem fRoutingCost_le {X Y : Type*} {f : X × Y → Bool} {ε₀ ε₁ : ℝ}
    {P : NLQCProtocol X Y Bool} (hP : IsFRoutingCorrect P f ε₀ ε₁) :
    fRoutingCost f ε₀ ε₁ ≤ P.entanglementCost := by
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
  rintro c ⟨Q, _, rfl⟩
  exact Q.entanglementCost_nonneg

theorem fRoutingCost_mono {X Y : Type*} {f : X × Y → Bool} {ε₀ ε₁ ε₀' ε₁' : ℝ}
    (h0 : ε₀ ≤ ε₀') (h1 : ε₁ ≤ ε₁')
    (hne : ∃ P : NLQCProtocol X Y Bool, IsFRoutingCorrect P f ε₀ ε₁) :
    fRoutingCost f ε₀' ε₁' ≤ fRoutingCost f ε₀ ε₁ := by
  obtain ⟨P₀, hP₀⟩ := hne
  refine csInf_le_csInf ⟨0, by rintro c ⟨P, _, rfl⟩; exact P.entanglementCost_nonneg⟩
    ⟨P₀.entanglementCost, P₀, hP₀, rfl⟩ ?_
  rintro c ⟨P, hP, rfl⟩
  refine ⟨P, ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩, rfl⟩
  · obtain ⟨D, hD⟩ := hP.1 x y hxy; exact ⟨D, by linarith⟩
  · obtain ⟨D, hD⟩ := hP.2 x y hxy; exact ⟨D, by linarith⟩

theorem fRoutingCostZero_le_perfect {X Y : Type*} {f : X × Y → Bool}
    (hne : ∃ P : NLQCProtocol X Y Bool, IsFRoutingCorrect P f 0 0) :
    fRoutingCostZero f ≤ fRoutingCostPerfect f :=
  fRoutingCost_mono (le_refl 0) (by norm_num) hne

theorem fRoutingCostOne_le_perfect {X Y : Type*} {f : X × Y → Bool}
    (hne : ∃ P : NLQCProtocol X Y Bool, IsFRoutingCorrect P f 0 0) :
    fRoutingCostOne f ≤ fRoutingCostPerfect f :=
  fRoutingCost_mono (by norm_num) (le_refl 0) hne

/-! ### Factoring the mid-protocol reduced states across Alice and Bob -/

section MidStateFactoring

variable {X Y Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Tracing out `M' = M₀' × M₁'` after regrouping a tensor product `A ⊗ B` on
`(M₀ × M₀') × (M₁ × M₁')` factors into `(tr_{M₀'} A) ⊗ (tr_{M₁'} B)`. -/
theorem partialTraceRight_regroup_kronecker (P : NLQCProtocol X Y Q)
    (A : Matrix (P.M₀ × P.M₀') (P.M₀ × P.M₀') ℂ)
    (B : Matrix (P.M₁ × P.M₁') (P.M₁ × P.M₁') ℂ) :
    Cslib.Quantum.partialTraceRight
      (reindex P.regroupEquiv P.regroupEquiv (A ⊗ₖ B)) =
      Cslib.Quantum.partialTraceRight A ⊗ₖ Cslib.Quantum.partialTraceRight B := by
  ext ⟨m₀, m₁⟩ ⟨n₀, n₁⟩
  simp only [Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply,
    kroneckerMap_apply, NLQCProtocol.regroupEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun m₀' _ => ?_
  rw [Finset.mul_sum]

/-- Tracing out `M = M₀ × M₁` after regrouping a tensor product `A ⊗ B` on
`(M₀ × M₀') × (M₁ × M₁')` factors into `(tr_{M₀} A) ⊗ (tr_{M₁} B)`. -/
theorem partialTraceLeft_regroup_kronecker (P : NLQCProtocol X Y Q)
    (A : Matrix (P.M₀ × P.M₀') (P.M₀ × P.M₀') ℂ)
    (B : Matrix (P.M₁ × P.M₁') (P.M₁ × P.M₁') ℂ) :
    Cslib.Quantum.partialTraceLeft
      (reindex P.regroupEquiv P.regroupEquiv (A ⊗ₖ B)) =
      Cslib.Quantum.partialTraceLeft A ⊗ₖ Cslib.Quantum.partialTraceLeft B := by
  ext ⟨m₀', m₁'⟩ ⟨n₀', n₁'⟩
  simp only [Cslib.Quantum.partialTraceLeft_apply, reindex_apply, submatrix_apply,
    kroneckerMap_apply, NLQCProtocol.regroupEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun m₀ _ => ?_
  rw [Finset.mul_sum]

/-- Alice's reduced channel `tr_{M₀'} ∘ alice x : Q × L → M₀`. -/
noncomputable def NLQCProtocol.aliceToAlice (P : NLQCProtocol X Y Q) (x : X) :
    QuantumChannel (Q × P.L) P.M₀ :=
  (partialTraceRightChan P.M₀ P.M₀').comp (P.alice x)

/-- Alice's message channel `tr_{M₀} ∘ alice x : Q × L → M₀'`. -/
noncomputable def NLQCProtocol.aliceToBob (P : NLQCProtocol X Y Q) (x : X) :
    QuantumChannel (Q × P.L) P.M₀' :=
  (partialTraceLeftChan P.M₀ P.M₀').comp (P.alice x)

/-- Bob's message channel `tr_{M₁'} ∘ bob y : R_E → M₁`. -/
noncomputable def NLQCProtocol.bobToAlice (P : NLQCProtocol X Y Q) (y : Y) :
    QuantumChannel P.R_E P.M₁ :=
  (partialTraceRightChan P.M₁ P.M₁').comp (P.bob y)

/-- Bob's reduced channel `tr_{M₁} ∘ bob y : R_E → M₁'`. -/
noncomputable def NLQCProtocol.bobToBob (P : NLQCProtocol X Y Q) (y : Y) :
    QuantumChannel P.R_E P.M₁' :=
  (partialTraceLeftChan P.M₁ P.M₁').comp (P.bob y)

theorem NLQCProtocol.apply_aliceToAlice (P : NLQCProtocol X Y Q) (x : X)
    (ρ : Matrix (Q × P.L) (Q × P.L) ℂ) :
    (P.aliceToAlice x).apply ρ = Cslib.Quantum.partialTraceRight ((P.alice x).apply ρ) := by
  rw [NLQCProtocol.aliceToAlice, apply_comp, apply_partialTraceRightChan]

theorem NLQCProtocol.apply_aliceToBob (P : NLQCProtocol X Y Q) (x : X)
    (ρ : Matrix (Q × P.L) (Q × P.L) ℂ) :
    (P.aliceToBob x).apply ρ = Cslib.Quantum.partialTraceLeft ((P.alice x).apply ρ) := by
  rw [NLQCProtocol.aliceToBob, apply_comp, apply_partialTraceLeftChan]

theorem NLQCProtocol.apply_bobToAlice (P : NLQCProtocol X Y Q) (y : Y)
    (ρ : Matrix P.R_E P.R_E ℂ) :
    (P.bobToAlice y).apply ρ = Cslib.Quantum.partialTraceRight ((P.bob y).apply ρ) := by
  rw [NLQCProtocol.bobToAlice, apply_comp, apply_partialTraceRightChan]

theorem NLQCProtocol.apply_bobToBob (P : NLQCProtocol X Y Q) (y : Y)
    (ρ : Matrix P.R_E P.R_E ℂ) :
    (P.bobToBob y).apply ρ = Cslib.Quantum.partialTraceLeft ((P.bob y).apply ρ) := by
  rw [NLQCProtocol.bobToBob, apply_comp, apply_partialTraceLeftChan]

/-- On any tensor decomposition `pureState P.resource = ∑ α, c α • (HL α ⊗ₖ HR α)`,
`firstRoundChannelAlice` factors across Alice's and Bob's local channels. -/
theorem apply_firstRoundChannelAlice_of_decomp (P : NLQCProtocol X Y Q) (x : X) (y : Y)
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (HL : ι → Matrix P.L P.L ℂ)
    (HR : ι → Matrix P.R_E P.R_E ℂ)
    (hres : pureState P.resource = ∑ α : ι, c α • (HL α ⊗ₖ HR α)) (ρ : Matrix Q Q ℂ) :
    (P.firstRoundChannelAlice x y).apply ρ =
      ∑ α : ι, c α • ((P.aliceToAlice x).apply (ρ ⊗ₖ HL α) ⊗ₖ (P.bobToAlice y).apply (HR α)) := by
  rw [NLQCProtocol.firstRoundChannelAlice, NLQCProtocol.firstRoundChannel, apply_comp, apply_comp,
    apply_comp, NLQCProtocol.apply_appendResourceChan, hres]
  have hre : reindex (Equiv.prodAssoc Q P.L P.R_E).symm (Equiv.prodAssoc Q P.L P.R_E).symm
      (ρ ⊗ₖ ∑ α : ι, c α • (HL α ⊗ₖ HR α)) =
      ∑ α : ι, c α • ((ρ ⊗ₖ HL α) ⊗ₖ HR α) := by
    ext ⟨⟨q₁, l₁⟩, r₁⟩ ⟨⟨q₂, l₂⟩, r₂⟩
    simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
      kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine sum_congr rfl fun α _ => by ring
  rw [hre, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [map_smul, map_smul, map_smul, apply_tensor_kronecker, apply_ofEquiv,
    apply_partialTraceRightChan, partialTraceRight_regroup_kronecker,
    NLQCProtocol.aliceToAlice, NLQCProtocol.bobToAlice, apply_comp, apply_comp,
    apply_partialTraceRightChan, apply_partialTraceRightChan]

/-- On any tensor decomposition `pureState P.resource = ∑ α, c α • (HL α ⊗ₖ HR α)`,
`firstRoundChannelBob` factors across Alice's and Bob's local channels. -/
theorem apply_firstRoundChannelBob_of_decomp (P : NLQCProtocol X Y Q) (x : X) (y : Y)
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (HL : ι → Matrix P.L P.L ℂ)
    (HR : ι → Matrix P.R_E P.R_E ℂ)
    (hres : pureState P.resource = ∑ α : ι, c α • (HL α ⊗ₖ HR α)) (ρ : Matrix Q Q ℂ) :
    (P.firstRoundChannelBob x y).apply ρ =
      ∑ α : ι, c α • ((P.aliceToBob x).apply (ρ ⊗ₖ HL α) ⊗ₖ (P.bobToBob y).apply (HR α)) := by
  rw [NLQCProtocol.firstRoundChannelBob, NLQCProtocol.firstRoundChannel, apply_comp, apply_comp,
    apply_comp, NLQCProtocol.apply_appendResourceChan, hres]
  have hre : reindex (Equiv.prodAssoc Q P.L P.R_E).symm (Equiv.prodAssoc Q P.L P.R_E).symm
      (ρ ⊗ₖ ∑ α : ι, c α • (HL α ⊗ₖ HR α)) =
      ∑ α : ι, c α • ((ρ ⊗ₖ HL α) ⊗ₖ HR α) := by
    ext ⟨⟨q₁, l₁⟩, r₁⟩ ⟨⟨q₂, l₂⟩, r₂⟩
    simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
      kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine sum_congr rfl fun α _ => by ring
  rw [hre, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [map_smul, map_smul, map_smul, apply_tensor_kronecker, apply_ofEquiv,
    apply_partialTraceLeftChan, partialTraceLeft_regroup_kronecker,
    NLQCProtocol.aliceToBob, NLQCProtocol.bobToBob, apply_comp, apply_comp,
    apply_partialTraceLeftChan, apply_partialTraceLeftChan]

/-- Mid-protocol state `midStateBob P x y` decomposed using a real-weighted Hermitian tensor
expansion of `pureState P.resource`. -/
theorem midStateBob_of_hermitian_decomp (P : NLQCProtocol X Y Q) (x : X) (y : Y)
    {ι : Type*} [Fintype ι] (s : ι → ℝ) (HL : ι → Matrix P.L P.L ℂ)
    (HR : ι → Matrix P.R_E P.R_E ℂ)
    (hres : pureState P.resource = ∑ α : ι, (s α : ℂ) • (HL α ⊗ₖ HR α)) :
    let eR : (Q × P.M₀') × P.M₁' ≃ Q × P.M' := Equiv.prodAssoc Q P.M₀' P.M₁'
    let A : ι → Matrix (Q × P.M₀') (Q × P.M₀') ℂ := fun α =>
      ((P.aliceToBob x).idTensor Q).apply
        (reindex (Equiv.prodAssoc Q Q P.L) (Equiv.prodAssoc Q Q P.L)
          (pureState (maxEntangled Q) ⊗ₖ HL α))
    let B : ι → Matrix P.M₁' P.M₁' ℂ := fun α => (P.bobToBob y).apply (HR α)
    P.midStateBob x y = ∑ α : ι, (s α : ℂ) • reindex eR eR (A α ⊗ₖ B α) := by
  intro eR A B
  rw [NLQCProtocol.midStateBob]
  have hΨ : pureState (maxEntangled Q) = ∑ r₁ : Q, ∑ r₂ : Q,
      single r₁ r₂ (1 : ℂ) ⊗ₖ
        Matrix.of fun q₁ q₂ => (pureState (maxEntangled Q)) (r₁, q₁) (r₂, q₂) := by
    ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
    rw [Finset.sum_eq_single r₁]
    · rw [Finset.sum_eq_single r₂]
      · simp
      · intro y' _ hy'; simp [hy']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x' _ hx'; simp [hx']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hA_expand : ∀ α : ι, A α = ∑ r₁ : Q, ∑ r₂ : Q,
      single r₁ r₂ (1 : ℂ) ⊗ₖ (P.aliceToBob x).apply
        ((Matrix.of fun q₁ q₂ => (pureState (maxEntangled Q)) (r₁, q₁) (r₂, q₂)) ⊗ₖ HL α) := by
    intro α
    dsimp only [A]
    have hre : reindex (Equiv.prodAssoc Q Q P.L) (Equiv.prodAssoc Q Q P.L)
        (pureState (maxEntangled Q) ⊗ₖ HL α) =
        ∑ r₁ : Q, ∑ r₂ : Q,
          single r₁ r₂ (1 : ℂ) ⊗ₖ
            ((Matrix.of fun q₁ q₂ => (pureState (maxEntangled Q)) (r₁, q₁) (r₂, q₂)) ⊗ₖ HL α) := by
      ext ⟨r₁, ⟨q₁, l₁⟩⟩ ⟨r₂, ⟨q₂, l₂⟩⟩
      simp only [reindex_apply, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply,
        single_apply, of_apply]
      rw [Finset.sum_eq_single r₁]
      · rw [Finset.sum_eq_single r₂]
        · simp
        · intro y' _ hy'; simp [hy']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x' _ hx'; simp [hx']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hre, map_sum]
    refine sum_congr rfl fun r₁ _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun r₂ _ => apply_idTensor_kronecker _ _ _ _
  conv_lhs => rw [hΨ]
  rw [map_sum]
  simp_rw [map_sum, apply_idTensor_kronecker,
    apply_firstRoundChannelBob_of_decomp P x y (fun α => (s α : ℂ)) HL HR hres]
  ext ⟨r₁, ⟨m₀', m₁'⟩⟩ ⟨r₂, ⟨n₀', n₁'⟩⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, reindex_apply, submatrix_apply,
    kroneckerMap_apply, eR, Equiv.prodAssoc_symm_apply, hA_expand, B]
  have h11 : (single r₁ r₂ (1 : ℂ)) r₁ r₂ = 1 := by simp
  rw [Finset.sum_eq_single r₁]
  · rw [Finset.sum_eq_single r₂]
    · simp only [h11, one_mul, Finset.mul_sum]
      refine sum_congr rfl fun α _ => ?_
      rw [Finset.sum_eq_single r₁]
      · rw [Finset.sum_eq_single r₂]
        · simp only [h11, one_mul]
        · intro y' _ hy'; simp [hy']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x' _ hx'; simp [hx']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro y' _ hy'; simp [hy']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x' _ hx'; simp [hx']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

end MidStateFactoring

end Papers.arxiv_2402_18647
