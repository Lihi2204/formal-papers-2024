module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher L. Baldwin, "Sub-ballistic
   operator growth in spin chains with heavy-tailed random fields", arXiv:2409.17242 (v2),
   https://arxiv.org/abs/2409.17242, DOI: https://doi.org/10.1103/PhysRevB.111.184204. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17242.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fieldless Gauge Equivalence and Necessity of Bounded Interaction Derivatives

This module formalizes the concluding gauge-equivalence and counterexample argument in Section IV
(`main.tex:707–713`, `[Alexey_note]`) of Baldwin (`arXiv:2409.17242v2`), together with single-qubit
Pauli operators used both here and in `MainTheorem.lean`.

Given any fieldless `NearestNeighborChain` `C₀`, inverse interaction-picture unitary transformations
(`gaugeIntroduceFields`, `gaugeIntroduceFieldsRev`) produce chains with arbitrary static on-site
fields `h`, identical bond operator norms `‖C_h.bond m t‖ = ‖C₀.bond m t‖`, and identical
Heisenberg spread weights `lrWeight`. Coupling this gauge transformation to an explicit continuous
fieldless SWAP-tent protocol (`ballisticSwapChain`) proves unconditionally that no sub-ballistic
Lieb–Robinson bound can hold at strong fields if the bounded time-derivative hypothesis
$\lVert \partial_t H_{j,j+1}(t) \rVert \le \zeta J$ is omitted
(`no_subballistic_bound_without_deriv_bound`).

## Main declarations

- `Papers.«arxiv-2409.17242».pauliZLocal`, `Papers.«arxiv-2409.17242».pauliXLocal`: single-qubit
  Pauli-$Z$ and Pauli-$X$ operators on `LocalSpace 2`.
- `Papers.«arxiv-2409.17242».gaugeIntroduceFields`,
  `Papers.«arxiv-2409.17242».gaugeIntroduceFieldsRev`,
  `Papers.«arxiv-2409.17242».fieldless_gauge_equivalence`,
  `Papers.«arxiv-2409.17242».fieldless_gauge_equivalence_horizon`: unitary gauge equivalence
  between fieldless and arbitrary-field bounded-norm spin chains.
- `Papers.«arxiv-2409.17242».swapOp`, `Papers.«arxiv-2409.17242».ballisticSwapChain`,
  `Papers.«arxiv-2409.17242».lrWeight_ballisticSwapChain_eq_one`,
  `Papers.«arxiv-2409.17242».no_subballistic_bound_without_deriv_bound`: continuous fieldless
  SWAP-tent chain achieving exact ballistic transport $f_0(N - 1, \pi (N - 1)) = 1$, and
  impossibility of sub-ballistic Lieb–Robinson bounds without time-derivative bounds.

## Source correspondence

- `main.tex` (`arXiv:2409.17242v2`, Sec. IV, lines 707–713 &
  `[Alexey_note]`): `gaugeIntroduceFields`, `gaugeIntroduceFieldsRev`,
  `fieldless_gauge_equivalence`, `fieldless_gauge_equivalence_horizon`, `ballisticSwapChain`,
  `lrWeight_ballisticSwapChain_eq_one`, `no_subballistic_bound_without_deriv_bound`.
-/

public section

noncomputable section

open PaperLib.QuantumInformation MeasureTheory intervalIntegral
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2409_17242

section QubitPauliOperators

/-- Single-qubit Pauli-$Z$ operator $\mathrm{diag}(1, -1)$ on `LocalSpace 2`. -/
def pauliZLocal : LocalOp 2 :=
  mkBoundedOp (fun φ ↦ WithLp.toLp 2 (fun b : Fin 2 ↦ if b = 0 then φ.ofLp 0 else -φ.ofLp 1))
    (fun φ ψ ↦ by
      ext b
      fin_cases b <;> simp [add_comm])
    (fun c φ ↦ by
      ext b
      fin_cases b <;> simp)

/-- Definitional expansion of `pauliZLocal`. -/
lemma pauliZLocal_def : pauliZLocal =
    mkBoundedOp (fun φ ↦ WithLp.toLp 2 (fun b : Fin 2 ↦ if b = 0 then φ.ofLp 0 else -φ.ofLp 1))
      (fun φ ψ ↦ by
        ext b
        fin_cases b <;> simp [add_comm])
      (fun c φ ↦ by
        ext b
        fin_cases b <;> simp) := by rfl

/-- Single-qubit Pauli-$X$ operator on `LocalSpace 2`. -/
def pauliXLocal : LocalOp 2 :=
  mkBoundedOp (fun φ ↦ WithLp.toLp 2 (fun b : Fin 2 ↦ if b = 0 then φ.ofLp 1 else φ.ofLp 0))
    (fun φ ψ ↦ by
      ext b
      fin_cases b <;> simp)
    (fun c φ ↦ by
      ext b
      fin_cases b <;> simp)

/-- Definitional expansion of `pauliXLocal`. -/
lemma pauliXLocal_def : pauliXLocal =
    mkBoundedOp (fun φ ↦ WithLp.toLp 2 (fun b : Fin 2 ↦ if b = 0 then φ.ofLp 1 else φ.ofLp 0))
      (fun φ ψ ↦ by
        ext b
        fin_cases b <;> simp)
      (fun c φ ↦ by
        ext b
        fin_cases b <;> simp) := by rfl

/-- Self-adjointness of `pauliZLocal`. -/
@[simp]
lemma pauliZLocal_sa : pauliZLocal.adjoint = pauliZLocal := by
  apply ContinuousLinearMap.ext
  intro φ
  apply ext_inner_right ℂ
  intro ψ
  rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [pauliZLocal_def]

/-- Self-adjointness of `pauliXLocal`. -/
@[simp]
lemma pauliXLocal_sa : pauliXLocal.adjoint = pauliXLocal := by
  apply ContinuousLinearMap.ext
  intro φ
  apply ext_inner_right ℂ
  intro ψ
  rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [pauliXLocal_def]
  ring

/-- Unit operator norm `‖pauliZLocal‖ = 1`. -/
@[simp]
lemma norm_pauliZLocal_eq_one : ‖pauliZLocal‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_) ?_
  · rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    simp [EuclideanSpace.norm_sq_eq, pauliZLocal_def, Fin.sum_univ_two]
  · let e₀ : LocalSpace 2 := EuclideanSpace.single 0 1
    have hZe₀ : pauliZLocal e₀ = e₀ := by
      ext b
      fin_cases b <;> simp [pauliZLocal_def, e₀]
    simpa [hZe₀, e₀] using ContinuousLinearMap.le_opNorm pauliZLocal e₀

/-- Operator-norm bound `‖pauliXLocal‖ ≤ 1`. -/
lemma norm_pauliXLocal_le_one : ‖pauliXLocal‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp [EuclideanSpace.norm_sq_eq, pauliXLocal_def, Fin.sum_univ_two, add_comm]

/-- Involution `pauliZLocal (pauliZLocal φ) = φ`. -/
lemma pauliZLocal_sq_apply (φ : LocalSpace 2) : pauliZLocal (pauliZLocal φ) = φ := by
  ext b
  fin_cases b <;> simp [pauliZLocal_def]

/-- Involution `pauliXLocal * pauliXLocal = 1`. -/
lemma pauliXLocal_sq : pauliXLocal * pauliXLocal = 1 := by
  apply ContinuousLinearMap.ext
  intro φ
  ext b
  change (pauliXLocal (pauliXLocal φ)).ofLp b = φ.ofLp b
  fin_cases b <;> simp [pauliXLocal_def]

/-- Vanishing single-site trace $\mathrm{Tr}(\sigma^z) = 0$. -/
@[simp]
lemma localTrace_pauliZLocal : localTrace pauliZLocal = 0 := by
  rw [localTrace_def, Fin.sum_univ_two]
  have h0 : pauliZLocal (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
    ext b
    fin_cases b <;> simp [pauliZLocal_def]
  have h1 : pauliZLocal (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
      -EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
    ext b
    fin_cases b <;> simp [pauliZLocal_def]
  rw [h0, h1, inner_neg_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left]
  simp

/-- Spectral gap $\lvert e^a - e^c \rvert \ge 2$ of `pauliZLocal` for distinct indices $a \ne c$. -/
lemma pauliZLocal_gap (a c : Fin 2) (hac : a ≠ c) :
    (2 : ℝ) ≤ |localEigval pauliZLocal_sa a - localEigval pauliZLocal_sa c| := by
  have heig_sq : ∀ b : Fin 2, (localEigval pauliZLocal_sa b) ^ 2 = 1 := fun b ↦ by
    let v := localEigBasis pauliZLocal_sa b
    have hv1 := apply_localEigBasis pauliZLocal_sa b
    have hv2 : pauliZLocal (pauliZLocal v) =
        (((localEigval pauliZLocal_sa b) ^ 2 : ℝ) : ℂ) • v := by
      dsimp only [v]
      rw [hv1, map_smul, hv1, smul_smul]
      push_cast
      ring_nf
    rw [pauliZLocal_sq_apply] at hv2
    have hin := congrArg (fun w ↦ ⟪v, w⟫_ℂ) hv2
    have hvv : ⟪v, v⟫_ℂ = 1 := by simp [v]
    rw [inner_smul_right, hvv, mul_one] at hin
    exact_mod_cast hin.symm
  have hne : localEigval pauliZLocal_sa a ≠ localEigval pauliZLocal_sa c := fun heq ↦ by
    have hall : ∀ b : Fin 2, localEigval pauliZLocal_sa b = localEigval pauliZLocal_sa a := by
      intro b
      fin_cases a <;> fin_cases c
      · exact absurd rfl hac
      · fin_cases b <;> simp_all
      · fin_cases b <;> simp_all
      · exact absurd rfl hac
    have hZ_eq : pauliZLocal = (localEigval pauliZLocal_sa a : ℂ) • (1 : LocalOp 2) := by
      calc pauliZLocal
          = pauliZLocal * ∑ b : Fin 2, localEigproj pauliZLocal_sa b := by
              rw [sum_localEigproj, mul_one]
        _ = ∑ b : Fin 2, (localEigval pauliZLocal_sa a : ℂ) • localEigproj pauliZLocal_sa b := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ ↦ by rw [mul_localEigproj, hall b]
        _ = (localEigval pauliZLocal_sa a : ℂ) • (1 : LocalOp 2) := by
              rw [← Finset.smul_sum, sum_localEigproj]
    have h0 := congrArg (fun T : LocalOp 2 ↦ (T (EuclideanSpace.single 0 1)).ofLp 0) hZ_eq
    have h1 := congrArg (fun T : LocalOp 2 ↦ (T (EuclideanSpace.single 1 1)).ofLp 1) hZ_eq
    simp [pauliZLocal_def] at h0 h1
    have h1m1 : (1 : ℂ) = -1 := h0.trans h1.symm
    norm_num at h1m1
  rcases sq_eq_one_iff.mp (heig_sq a) with ha | ha <;>
    rcases sq_eq_one_iff.mp (heig_sq c) with hc | hc
  · exact absurd (ha.trans hc.symm) hne
  · rw [ha, hc]
    norm_num
  · rw [ha, hc]
    norm_num
  · exact absurd (ha.trans hc.symm) hne

end QubitPauliOperators

section FieldlessGaugeEquivalence

private lemma adjoint_one_op {N d : ℕ} : (1 : SpinChainOp N d).adjoint = 1 :=
  ContinuousLinearMap.adjoint_id

private lemma op_smul_mul {N d : ℕ} (c : ℂ) (A B : SpinChainOp N d) :
    (c • A) * B = c • (A * B) := by
  apply ContinuousLinearMap.ext
  intro ψ
  rfl

private lemma op_mul_smul {N d : ℕ} (c : ℂ) (A B : SpinChainOp N d) :
    A * (c • B) = c • (A * B) := by
  apply ContinuousLinearMap.ext
  intro ψ
  exact map_smul A c (B ψ)

private def fieldAuxChain {N d : ℕ} (C₀ : NearestNeighborChain N d)
    (localOp : Fin N → LocalOp d) (hlocal_sa : ∀ j, (localOp j).adjoint = localOp j)
    (h : Fin N → ℝ) : NearestNeighborChain N d :=
  { J := C₀.J, hJ := C₀.hJ, bond := C₀.bond, hbond_cont := C₀.hbond_cont
    hbond_sa := C₀.hbond_sa, hbond_supp := C₀.hbond_supp, hbond_norm := C₀.hbond_norm
    localOp := localOp, hlocal_sa := hlocal_sa, field := h }

private lemma fieldRemovalUnitary_adjoint_eq_neg {N d : ℕ} (C₀ : NearestNeighborChain N d)
    (localOp : Fin N → LocalOp d) (hlocal_sa : ∀ j, (localOp j).adjoint = localOp j)
    (h : Fin N → ℝ) (s : ℝ) :
    ((fieldAuxChain C₀ localOp hlocal_sa h).fieldRemovalUnitary s).adjoint =
      (fieldAuxChain C₀ localOp hlocal_sa (-h)).fieldRemovalUnitary s := by
  let Cp := fieldAuxChain C₀ localOp hlocal_sa h
  let Cn := fieldAuxChain C₀ localOp hlocal_sa (-h)
  have hHn : Cn.fieldHamiltonian = -Cp.fieldHamiltonian := by
    rw [NearestNeighborChain.fieldHamiltonian_def, NearestNeighborChain.fieldHamiltonian_def,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((-h j : ℝ) : ℂ) • embedSiteOp j (localOp j) =
      -((h j : ℂ) • embedSiteOp j (localOp j))
    rw [Complex.ofReal_neg, neg_smul]
  let U : ℝ → SpinChainOp N d := fun r ↦ (Cp.fieldRemovalUnitary r).adjoint
  have hU0 : U 0 = 1 := by
    dsimp only [U]
    rw [Cp.fieldRemovalUnitary_zero, adjoint_one_op]
  have hUderiv : ∀ r, HasDerivAt U ((Complex.I • Cn.fieldHamiltonian) * U r) r := fun r ↦ by
    have hWa := (hasDerivAt_adjoint (Cp.hasDerivAt_fieldRemovalUnitary r)).congr_deriv
      (adjoint_I_smul_mul Cp.adjoint_fieldHamiltonian)
    refine hWa.congr_deriv ?_
    have hc := congrArg ContinuousLinearMap.adjoint (Cp.fieldHamiltonian_comm_fieldRemovalUnitary r)
    rw [adjoint_mul_op, adjoint_mul_op, Cp.adjoint_fieldHamiltonian] at hc
    dsimp only [U]
    rw [hc, hHn, smul_neg, neg_mul, op_smul_mul]
  have heq := TauCeti.eq_dysonSeriesLeft_mul
    (continuous_const (y := Complex.I • Cn.fieldHamiltonian)) hUderiv s
  rw [hU0, mul_one, ← Cn.fieldRemovalUnitary_eq_dysonSeriesLeft s] at heq
  exact heq

private lemma fieldRemovalUnitary_eq_one_of_field_zero {N d : ℕ} (C₀ : NearestNeighborChain N d)
    (h₀ : C₀.field = 0) (s : ℝ) : C₀.fieldRemovalUnitary s = 1 := by
  have hH0 : C₀.fieldHamiltonian = 0 := by
    rw [NearestNeighborChain.fieldHamiltonian_def]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [h₀, Pi.zero_apply, Complex.ofReal_zero, zero_smul ℂ]
  have hderiv : ∀ r, HasDerivAt (fun _ : ℝ ↦ (1 : SpinChainOp N d))
      ((Complex.I • C₀.fieldHamiltonian) * 1) r := fun r ↦ by
    rw [hH0, smul_zero Complex.I, zero_mul]
    exact hasDerivAt_const r 1
  have heq := TauCeti.eq_dysonSeriesLeft_mul
    (continuous_const (y := Complex.I • C₀.fieldHamiltonian)) hderiv s
  rw [mul_one, ← C₀.fieldRemovalUnitary_eq_dysonSeriesLeft s] at heq
  exact heq.symm

private lemma fieldRemovalUnitary_conj_eq_of_comm {N d : ℕ} (C : NearestNeighborChain N d)
    (A : SpinChainOp N d) (hcomm : C.fieldHamiltonian * A = A * C.fieldHamiltonian) (t : ℝ) :
    (C.fieldRemovalUnitary t).adjoint * A * C.fieldRemovalUnitary t = A := by
  let F_A : ℝ → SpinChainOp N d := fun s ↦
    (C.fieldRemovalUnitary s).adjoint * A * C.fieldRemovalUnitary s
  have hFA0 : F_A 0 = A := by
    dsimp only [F_A]
    rw [C.fieldRemovalUnitary_zero, adjoint_one_op, one_mul, mul_one]
  have hFA_deriv : ∀ s, HasDerivAt F_A ((0 : SpinChainOp N d) * F_A s) s := fun s ↦ by
    have hW := C.hasDerivAt_fieldRemovalUnitary s
    have hWa := (hasDerivAt_adjoint hW).congr_deriv (adjoint_I_smul_mul C.adjoint_fieldHamiltonian)
    refine ((hWa.mul_const A).mul hW).congr_deriv ?_
    rw [zero_mul, neg_mul, neg_mul, op_smul_mul, op_smul_mul,
      op_smul_mul Complex.I C.fieldHamiltonian, op_mul_smul,
      mul_assoc (C.fieldRemovalUnitary s).adjoint C.fieldHamiltonian A, hcomm,
      ← mul_assoc (C.fieldRemovalUnitary s).adjoint A C.fieldHamiltonian,
      mul_assoc ((C.fieldRemovalUnitary s).adjoint * A)]
    abel
  have hFA_eq := TauCeti.eq_dysonSeriesLeft_mul
    (continuous_const (y := (0 : SpinChainOp N d))) hFA_deriv t
  have h0_eq : TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ (0 : SpinChainOp N d)) t = 1 := by
    have h1 : ∀ s, HasDerivAt (fun _ : ℝ ↦ (1 : SpinChainOp N d))
        ((0 : SpinChainOp N d) * 1) s := fun s ↦ by
      rw [zero_mul]
      exact hasDerivAt_const s 1
    simpa only [mul_one] using (TauCeti.eq_dysonSeriesLeft_mul
      (continuous_const (y := (0 : SpinChainOp N d))) h1 t).symm
  rw [h0_eq, one_mul, hFA0] at hFA_eq
  exact hFA_eq

/-- Forward interaction-picture gauge transformation introducing arbitrary on-site fields `h` and
self-adjoint local operators `localOp` into a fieldless nearest-neighbor spin chain `C₀`,
conjugating each bond by $W_h(t) H_{m,m+1}(t) W_h(t)^\dagger$. -/
def gaugeIntroduceFields {N d : ℕ} (C₀ : NearestNeighborChain N d)
    (localOp : Fin N → LocalOp d) (hlocal_sa : ∀ j, (localOp j).adjoint = localOp j)
    (h : Fin N → ℝ) : NearestNeighborChain N d where
  J := C₀.J
  hJ := C₀.hJ
  bond := fun m t ↦ (fieldAuxChain C₀ localOp hlocal_sa h).transformedBond m t t
  hbond_cont := fun m ↦ by
    let Cp := fieldAuxChain C₀ localOp hlocal_sa h
    simp_rw [NearestNeighborChain.transformedBond_def]
    exact continuous_mul_op (continuous_mul_op Cp.continuous_fieldRemovalUnitary (Cp.hbond_cont m))
      (continuous_adjoint_op Cp.continuous_fieldRemovalUnitary)
  hbond_sa := fun m t ↦ (fieldAuxChain C₀ localOp hlocal_sa h).adjoint_transformedBond m t t
  hbond_supp := fun m t ↦ (fieldAuxChain C₀ localOp hlocal_sa h).isSupportedOn_transformedBond m t t
  hbond_norm := fun m t ↦ (fieldAuxChain C₀ localOp hlocal_sa h).norm_transformedBond_le m t t
  localOp := localOp
  hlocal_sa := hlocal_sa
  field := h

/-- Bond norm bound of `gaugeIntroduceFields`. -/
@[simp] lemma gaugeIntroduceFields_J {N d : ℕ} (C₀ : NearestNeighborChain N d)
    (localOp : Fin N → LocalOp d) (hlocal_sa : ∀ j, (localOp j).adjoint = localOp j)
    (h : Fin N → ℝ) : (gaugeIntroduceFields C₀ localOp hlocal_sa h).J = C₀.J := by rfl

/-- Field profile of `gaugeIntroduceFields`. -/
@[simp] lemma gaugeIntroduceFields_field {N d : ℕ} (C₀ : NearestNeighborChain N d)
    (localOp : Fin N → LocalOp d) (hlocal_sa : ∀ j, (localOp j).adjoint = localOp j)
    (h : Fin N → ℝ) : (gaugeIntroduceFields C₀ localOp hlocal_sa h).field = h := by rfl

/-- Local operators of `gaugeIntroduceFields`. -/
@[simp] lemma gaugeIntroduceFields_localOp {N d : ℕ} (C₀ : NearestNeighborChain N d)
    (localOp : Fin N → LocalOp d) (hlocal_sa : ∀ j, (localOp j).adjoint = localOp j)
    (h : Fin N → ℝ) : (gaugeIntroduceFields C₀ localOp hlocal_sa h).localOp = localOp := by rfl

/-- Horizon-$T$ Heisenberg gauge transformation introducing arbitrary on-site fields `h` and
self-adjoint local operators `localOp` into a fieldless nearest-neighbor spin chain `C₀`,
conjugating each bond by $W_h(T - t)^\dagger H_{m,m+1}(t) W_h(T - t)$. -/
def gaugeIntroduceFieldsRev {N d : ℕ} (C₀ : NearestNeighborChain N d)
    (localOp : Fin N → LocalOp d) (hlocal_sa : ∀ j, (localOp j).adjoint = localOp j)
    (h : Fin N → ℝ) (T : ℝ) : NearestNeighborChain N d where
  J := C₀.J
  hJ := C₀.hJ
  bond := fun m t ↦ (fieldAuxChain C₀ localOp hlocal_sa (-h)).transformedBond m (T - t) t
  hbond_cont := fun m ↦ by
    let Cn := fieldAuxChain C₀ localOp hlocal_sa (-h)
    have hW : Continuous (fun t : ℝ ↦ Cn.fieldRemovalUnitary (T - t)) :=
      Cn.continuous_fieldRemovalUnitary.comp ((continuous_const (y := T)).sub continuous_id)
    simp_rw [NearestNeighborChain.transformedBond_def]
    exact continuous_mul_op (continuous_mul_op hW (Cn.hbond_cont m)) (continuous_adjoint_op hW)
  hbond_sa := fun m t ↦
    (fieldAuxChain C₀ localOp hlocal_sa (-h)).adjoint_transformedBond m (T - t) t
  hbond_supp := fun m t ↦
    (fieldAuxChain C₀ localOp hlocal_sa (-h)).isSupportedOn_transformedBond m (T - t) t
  hbond_norm := fun m t ↦
    (fieldAuxChain C₀ localOp hlocal_sa (-h)).norm_transformedBond_le m (T - t) t
  localOp := localOp
  hlocal_sa := hlocal_sa
  field := h

/-- Bond norm bound of `gaugeIntroduceFieldsRev`. -/
@[simp] lemma gaugeIntroduceFieldsRev_J {N d : ℕ} (C₀ : NearestNeighborChain N d)
    (localOp : Fin N → LocalOp d) (hlocal_sa : ∀ j, (localOp j).adjoint = localOp j)
    (h : Fin N → ℝ) (T : ℝ) :
    (gaugeIntroduceFieldsRev C₀ localOp hlocal_sa h T).J = C₀.J := by rfl

/-- Field profile of `gaugeIntroduceFieldsRev`. -/
@[simp] lemma gaugeIntroduceFieldsRev_field {N d : ℕ} (C₀ : NearestNeighborChain N d)
    (localOp : Fin N → LocalOp d) (hlocal_sa : ∀ j, (localOp j).adjoint = localOp j)
    (h : Fin N → ℝ) (T : ℝ) :
    (gaugeIntroduceFieldsRev C₀ localOp hlocal_sa h T).field = h := by rfl

/-- Local operators of `gaugeIntroduceFieldsRev`. -/
@[simp] lemma gaugeIntroduceFieldsRev_localOp {N d : ℕ} (C₀ : NearestNeighborChain N d)
    (localOp : Fin N → LocalOp d) (hlocal_sa : ∀ j, (localOp j).adjoint = localOp j)
    (h : Fin N → ℝ) (T : ℝ) :
    (gaugeIntroduceFieldsRev C₀ localOp hlocal_sa h T).localOp = localOp := by rfl

/-- **Fieldless Gauge Equivalence (Forward Unitary Form)**: any fieldless `NearestNeighborChain`
`C₀` (`C₀.field = 0`) is gauge-equivalent to `C_h := gaugeIntroduceFields C₀ localOp hlocal_sa h`
with arbitrary fields `h` and identical bond norms `‖C_h.bond m t‖ = ‖C₀.bond m t‖`: its
Schrödinger propagator satisfies $U_{C_h}(t) = W_h(t) U_{C_0}(t)$ for all $t \in \mathbb{R}$, and
every observable commuting with the field Hamiltonian (in particular $\iota_x(\hat{s}_x)$ for
arbitrary fields, or any single-site observable $A_x$ on $\{x\}$ when $h_x = 0$) has identical
Heisenberg spread weight `lrWeight` at all times $t$ and sites $k$. -/
theorem fieldless_gauge_equivalence {N d : ℕ} (C₀ : NearestNeighborChain N d)
    (hfield₀ : C₀.field = 0) (localOp : Fin N → LocalOp d)
    (hlocal_sa : ∀ j, (localOp j).adjoint = localOp j) (h : Fin N → ℝ) :
    let C_h := gaugeIntroduceFields C₀ localOp hlocal_sa h
    C_h.J = C₀.J ∧ C_h.field = h ∧ C_h.localOp = localOp ∧
    (∀ m t, ‖C_h.bond m t‖ = ‖C₀.bond m t‖) ∧
    (∀ t, schrodingerProp C_h.hamiltonian t =
      C_h.fieldRemovalUnitary t * schrodingerProp C₀.hamiltonian t) ∧
    (∀ (x : Fin N) (k : ℤ) (t : ℝ),
      lrWeight C_h.hamiltonian (embedSiteOp x (localOp x)) k t =
        lrWeight C₀.hamiltonian (embedSiteOp x (localOp x)) k t) ∧
    (∀ (x : Fin N) (A_x : SpinChainOp N d),
      h x = 0 → IsSupportedOn ({x} : Finset (Fin N)) A_x →
      ∀ (k : ℤ) (t : ℝ), lrWeight C_h.hamiltonian A_x k t = lrWeight C₀.hamiltonian A_x k t) := by
  intro C_h
  let Cp := fieldAuxChain C₀ localOp hlocal_sa h
  have hW_eq : ∀ t, C_h.fieldRemovalUnitary t = Cp.fieldRemovalUnitary t :=
    NearestNeighborChain.fieldRemovalUnitary_congr rfl rfl
  have hH₀_zero : C₀.fieldHamiltonian = 0 := by
    rw [NearestNeighborChain.fieldHamiltonian_def]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [hfield₀, Pi.zero_apply, Complex.ofReal_zero, zero_smul ℂ]
  have hprop : ∀ t, schrodingerProp C_h.hamiltonian t =
      C_h.fieldRemovalUnitary t * schrodingerProp C₀.hamiltonian t := fun t ↦ by
    let V : ℝ → SpinChainOp N d := fun s ↦
      C_h.fieldRemovalUnitary s * schrodingerProp C₀.hamiltonian s
    have hV0 : V 0 = 1 := by
      dsimp only [V]
      rw [C_h.fieldRemovalUnitary_zero, schrodingerProp_zero, mul_one]
    have hVderiv : ∀ s, HasDerivAt V (((-Complex.I) • C_h.hamiltonian s) * V s) s := fun s ↦ by
      refine ((C_h.hasDerivAt_fieldRemovalUnitary s).mul
        (hasDerivAt_schrodingerProp C₀.continuous_hamiltonian s)).congr_deriv ?_
      have hbond_sum : C_h.bondHamiltonian s = C_h.fieldRemovalUnitary s *
          C₀.bondHamiltonian s * (C_h.fieldRemovalUnitary s).adjoint := by
        rw [NearestNeighborChain.bondHamiltonian_def, NearestNeighborChain.bondHamiltonian_def,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        change Cp.transformedBond m s s = _
        rw [NearestNeighborChain.transformedBond_def, hW_eq s]
        rfl
      have hbond_mul : C_h.bondHamiltonian s * C_h.fieldRemovalUnitary s =
          C_h.fieldRemovalUnitary s * C₀.hamiltonian s := by
        rw [hbond_sum, mul_assoc, C_h.fieldRemovalUnitary_adjoint_mul_self s, mul_one,
          NearestNeighborChain.hamiltonian_def, hH₀_zero, sub_zero]
      dsimp only [V]
      rw [NearestNeighborChain.hamiltonian_def C_h s, smul_sub, sub_mul, neg_smul, neg_smul,
        neg_smul, neg_mul, neg_mul, neg_mul, sub_neg_eq_add, mul_neg,
        op_smul_mul Complex.I (C₀.hamiltonian s), op_mul_smul,
        op_smul_mul Complex.I (C_h.bondHamiltonian s),
        ← mul_assoc (C_h.bondHamiltonian s), hbond_mul, mul_assoc (C_h.fieldRemovalUnitary s),
        ← mul_assoc (Complex.I • C_h.fieldHamiltonian)]
      abel
    have heq := TauCeti.eq_dysonSeriesLeft_mul
      (continuous_const_smul_op (-Complex.I) C_h.continuous_hamiltonian) hVderiv t
    rw [hV0, mul_one, ← schrodingerProp_def] at heq
    exact heq.symm
  have hlr_of_comm : ∀ (B : SpinChainOp N d),
      C_h.fieldHamiltonian * B = B * C_h.fieldHamiltonian →
      ∀ (k : ℤ) (t : ℝ), lrWeight C_h.hamiltonian B k t = lrWeight C₀.hamiltonian B k t := by
    intro B hcomm k t
    have hconj := fieldRemovalUnitary_conj_eq_of_comm C_h B hcomm t
    have hheis : heisenbergEvol C_h.hamiltonian t B = heisenbergEvol C₀.hamiltonian t B := by
      rw [heisenbergEvol_def, heisenbergEvol_def, hprop t, adjoint_mul_op]
      calc ((schrodingerProp C₀.hamiltonian t).adjoint * (C_h.fieldRemovalUnitary t).adjoint) *
              B * (C_h.fieldRemovalUnitary t * schrodingerProp C₀.hamiltonian t)
          = (schrodingerProp C₀.hamiltonian t).adjoint *
              ((C_h.fieldRemovalUnitary t).adjoint * B * C_h.fieldRemovalUnitary t) *
              schrodingerProp C₀.hamiltonian t := by simp only [mul_assoc]
        _ = (schrodingerProp C₀.hamiltonian t).adjoint * B *
              schrodingerProp C₀.hamiltonian t := by rw [hconj]
    rw [lrWeight_def, lrWeight_def, hheis]
  refine ⟨rfl, rfl, rfl, fun m t ↦ ?_, hprop, fun x k t ↦ hlr_of_comm _ ?_ k t,
    fun x A_x hhx hAx k t ↦ hlr_of_comm _ ?_ k t⟩
  · change ‖Cp.transformedBond m t t‖ = ‖C₀.bond m t‖
    rw [NearestNeighborChain.transformedBond_def]
    exact opNorm_unitary_conj (Cp.fieldRemovalUnitary_adjoint_mul_self t)
      (Cp.fieldRemovalUnitary_mul_adjoint_self t)
  · rw [NearestNeighborChain.fieldHamiltonian_def, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [op_smul_mul, op_mul_smul]
    congr 1
    rcases eq_or_ne j x with rfl | hjx
    · rfl
    · exact (isSupportedOn_embedSiteOp j _).commute_of_disjoint
        (Finset.disjoint_singleton.mpr hjx) (isSupportedOn_embedSiteOp x _)
  · rw [NearestNeighborChain.fieldHamiltonian_def, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne j x with rfl | hjx
    · change ((C_h.field j : ℂ) • embedSiteOp j (C_h.localOp j)) * A_x =
        A_x * ((C_h.field j : ℂ) • embedSiteOp j (C_h.localOp j))
      rw [gaugeIntroduceFields_field, hhx, Complex.ofReal_zero, zero_smul ℂ, zero_mul, mul_zero]
    · rw [op_smul_mul, op_mul_smul]
      congr 1
      exact (isSupportedOn_embedSiteOp j _).commute_of_disjoint
        (Finset.disjoint_singleton.mpr hjx) hAx

/-- **Fieldless Gauge Equivalence (Horizon-$T$ Universal Form)**: for *any* fieldless
`NearestNeighborChain` `C₀`, *any* fields `h : Fin N → ℝ` (including $h_x \ne 0$), and *any*
target time $T \in \mathbb{R}$, the gauge-transformed chain
`C_h := gaugeIntroduceFieldsRev C₀ localOp hlocal_sa h T` has identical bond operator norms and
satisfies `lrWeight C_h.hamiltonian A k T = lrWeight C₀.hamiltonian A k T` for *every* observable
`A` and *every* site `k`. -/
theorem fieldless_gauge_equivalence_horizon {N d : ℕ} (C₀ : NearestNeighborChain N d)
    (hfield₀ : C₀.field = 0) (localOp : Fin N → LocalOp d)
    (hlocal_sa : ∀ j, (localOp j).adjoint = localOp j) (h : Fin N → ℝ) (T : ℝ) :
    let C_h := gaugeIntroduceFieldsRev C₀ localOp hlocal_sa h T
    C_h.J = C₀.J ∧ C_h.field = h ∧ C_h.localOp = localOp ∧
    (∀ m t, ‖C_h.bond m t‖ = ‖C₀.bond m t‖) ∧
    (∀ (A : SpinChainOp N d) (k : ℤ),
      lrWeight C_h.hamiltonian A k T = lrWeight C₀.hamiltonian A k T) := by
  intro C_h
  let Cp := fieldAuxChain C₀ localOp hlocal_sa h
  let Cn := fieldAuxChain C₀ localOp hlocal_sa (-h)
  refine ⟨rfl, rfl, rfl, fun m t ↦ ?_, fun A k ↦ ?_⟩
  · change ‖Cn.transformedBond m (T - t) t‖ = ‖C₀.bond m t‖
    rw [NearestNeighborChain.transformedBond_def]
    exact opNorm_unitary_conj (Cn.fieldRemovalUnitary_adjoint_mul_self (T - t))
      (Cn.fieldRemovalUnitary_mul_adjoint_self (T - t))
  · have hH_eq : C_h.transformedRevHamiltonian T = C₀.transformedRevHamiltonian T := by
      funext s
      rw [NearestNeighborChain.transformedRevHamiltonian_def,
        NearestNeighborChain.transformedRevHamiltonian_def]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [NearestNeighborChain.transformedBond_def, NearestNeighborChain.transformedBond_def]
      have hW_Ch : C_h.fieldRemovalUnitary s = Cp.fieldRemovalUnitary s :=
        NearestNeighborChain.fieldRemovalUnitary_congr rfl rfl s
      have hW_adj : (Cp.fieldRemovalUnitary s).adjoint = Cn.fieldRemovalUnitary s :=
        fieldRemovalUnitary_adjoint_eq_neg C₀ localOp hlocal_sa h s
      have hW_C₀ : C₀.fieldRemovalUnitary s = 1 :=
        fieldRemovalUnitary_eq_one_of_field_zero C₀ hfield₀ s
      change C_h.fieldRemovalUnitary s * Cn.transformedBond m (T - (T - s)) (T - s) *
          (C_h.fieldRemovalUnitary s).adjoint =
        C₀.fieldRemovalUnitary s * C₀.bond m (T - s) * (C₀.fieldRemovalUnitary s).adjoint
      rw [sub_sub_cancel, NearestNeighborChain.transformedBond_def, hW_Ch, ← hW_adj,
        ContinuousLinearMap.adjoint_adjoint, hW_C₀, adjoint_one_op, one_mul, mul_one]
      change Cp.fieldRemovalUnitary s *
          ((Cp.fieldRemovalUnitary s).adjoint * C₀.bond m (T - s) * Cp.fieldRemovalUnitary s) *
          (Cp.fieldRemovalUnitary s).adjoint = C₀.bond m (T - s)
      calc Cp.fieldRemovalUnitary s *
              ((Cp.fieldRemovalUnitary s).adjoint * C₀.bond m (T - s) * Cp.fieldRemovalUnitary s) *
              (Cp.fieldRemovalUnitary s).adjoint
          = (Cp.fieldRemovalUnitary s * (Cp.fieldRemovalUnitary s).adjoint) * C₀.bond m (T - s) *
              (Cp.fieldRemovalUnitary s * (Cp.fieldRemovalUnitary s).adjoint) := by
            simp only [mul_assoc]
        _ = C₀.bond m (T - s) := by
            rw [Cp.fieldRemovalUnitary_mul_adjoint_self s, one_mul, mul_one]
    rw [lrWeight_eq_lrRevWeight C_h.continuous_hamiltonian C_h.adjoint_hamiltonian T A k,
      lrWeight_eq_lrRevWeight C₀.continuous_hamiltonian C₀.adjoint_hamiltonian T A k,
      C_h.lrRevWeight_eq_transformed T A k T, C₀.lrRevWeight_eq_transformed T A k T, hH_eq]

end FieldlessGaugeEquivalence

section BallisticFieldlessCounterexample

/-- Two-site permutation (SWAP) operator exchanging spin configurations at sites `j₁` and `j₂`. -/
def swapOp {N d : ℕ} (j₁ j₂ : Fin N) : SpinChainOp N d :=
  mkBoundedOp
    (fun ψ ↦ WithLp.toLp 2 (fun x ↦ ψ.ofLp (x ∘ Equiv.swap j₁ j₂)))
    (fun _ _ ↦ by
      ext x
      simp)
    (fun _ _ ↦ by
      ext x
      simp)

/-- Definitional expansion of `swapOp`. -/
lemma swapOp_def {N d : ℕ} (j₁ j₂ : Fin N) :
    swapOp (d := d) j₁ j₂ =
      mkBoundedOp
        (fun ψ ↦ WithLp.toLp 2 (fun x ↦ ψ.ofLp (x ∘ Equiv.swap j₁ j₂)))
        (fun _ _ ↦ by ext x; simp)
        (fun _ _ ↦ by ext x; simp) := by rfl

private lemma comp_swap_eq_iff {N d : ℕ} (j₁ j₂ : Fin N) (x z : Fin N → Fin d) :
    x ∘ Equiv.swap j₁ j₂ = z ↔ x = z ∘ Equiv.swap j₁ j₂ := by
  constructor <;> intro h <;> funext i
  · have hi := congr_fun h (Equiv.swap j₁ j₂ i)
    simpa [Function.comp_apply] using hi
  · have hi := congr_fun h (Equiv.swap j₁ j₂ i)
    simpa [Function.comp_apply] using hi

/-- Action of `swapOp` on computational basis kets. -/
@[simp]
lemma swapOp_chainKet {N d : ℕ} (j₁ j₂ : Fin N) (z : Fin N → Fin d) :
    swapOp j₁ j₂ (chainKet z) = chainKet (z ∘ Equiv.swap j₁ j₂) := by
  ext x
  rw [swapOp_def, mkBoundedOp_apply, chainKet_apply, chainKet_apply]
  by_cases h : x ∘ Equiv.swap j₁ j₂ = z
  · rw [ite_eq_left h, ite_eq_left ((comp_swap_eq_iff j₁ j₂ x z).1 h)]
  · rw [ite_eq_right h, ite_eq_right (mt (comp_swap_eq_iff j₁ j₂ x z).2 h)]

/-- Self-adjointness of `swapOp j₁ j₂`. -/
@[simp]
lemma swapOp_adjoint {N d : ℕ} (j₁ j₂ : Fin N) :
    (swapOp (d := d) j₁ j₂).adjoint = swapOp j₁ j₂ := by
  apply ext_chainKet
  intro x z
  rw [matrixElem_adjoint, swapOp_chainKet, swapOp_chainKet,
    inner_chainKet_chainKet, inner_chainKet_chainKet]
  have hiff : (z = x ∘ Equiv.swap j₁ j₂) ↔ (x = z ∘ Equiv.swap j₁ j₂) :=
    eq_comm.trans (comp_swap_eq_iff j₁ j₂ x z)
  by_cases h : x = z ∘ Equiv.swap j₁ j₂
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h, map_one]
  · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h, map_zero]

/-- Involution `swapOp j₁ j₂ * swapOp j₁ j₂ = 1`. -/
@[simp]
lemma swapOp_mul_self {N d : ℕ} (j₁ j₂ : Fin N) :
    swapOp (d := d) j₁ j₂ * swapOp j₁ j₂ = 1 := by
  apply ext_chainKet
  intro x z
  change ⟪chainKet x, swapOp j₁ j₂ (swapOp j₁ j₂ (chainKet z))⟫_ℂ = ⟪chainKet x, chainKet z⟫_ℂ
  rw [swapOp_chainKet, swapOp_chainKet]
  have hcomp : (z ∘ Equiv.swap j₁ j₂) ∘ Equiv.swap j₁ j₂ = z := by
    funext i
    simp [Function.comp_apply]
  rw [hcomp]

/-- Operator-norm bound `‖swapOp j₁ j₂‖ ≤ 1`. -/
lemma norm_swapOp_le_one {N d : ℕ} (j₁ j₂ : Fin N) :
    ‖swapOp (d := d) j₁ j₂‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hbij : Function.Bijective (fun x : Fin N → Fin d ↦ x ∘ Equiv.swap j₁ j₂) := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨y ∘ Equiv.swap j₁ j₂, ?_⟩⟩
    · funext i
      simpa [Function.comp_apply] using congr_fun hxy (Equiv.swap j₁ j₂ i)
    · funext i
      simp [Function.comp_apply]
  rw [swapOp_def, mkBoundedOp_apply]
  exact (Fintype.sum_bijective _ hbij _ (fun x ↦ ‖ψ.ofLp x‖ ^ 2) (fun _ ↦ rfl)).le

/-- Two-site support `{j₁, j₂}` of `swapOp j₁ j₂`. -/
lemma isSupportedOn_swapOp {N d : ℕ} (j₁ j₂ : Fin N) :
    IsSupportedOn ({j₁, j₂} : Finset (Fin N)) (swapOp (d := d) j₁ j₂) := by
  rw [isSupportedOn_iff]
  refine ⟨fun x z hnot ↦ ?_, fun x z x' z' hx hz hxz hx'z' ↦ ?_⟩
  · rw [swapOp_chainKet, inner_chainKet_chainKet, ite_eq_right]
    intro hxz
    apply hnot
    intro i hi
    have hi1 : i ≠ j₁ := fun h ↦ hi (by simp [h])
    have hi2 : i ≠ j₂ := fun h ↦ hi (by simp [h])
    simpa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi1 hi2] using congr_fun hxz i
  · rw [swapOp_chainKet, swapOp_chainKet, inner_chainKet_chainKet, inner_chainKet_chainKet]
    have heq : (x' = z' ∘ Equiv.swap j₁ j₂) ↔ (x = z ∘ Equiv.swap j₁ j₂) := by
      simp only [funext_iff, Function.comp_apply]
      refine ⟨fun hall i ↦ ?_, fun hall i ↦ ?_⟩
      · by_cases hi : i ∈ ({j₁, j₂} : Finset (Fin N))
        · have hsw : Equiv.swap j₁ j₂ i ∈ ({j₁, j₂} : Finset (Fin N)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
            rcases hi with rfl | rfl <;> simp
          rw [← hx i hi, ← hz _ hsw, hall i]
        · have hi1 : i ≠ j₁ := fun h ↦ hi (by simp [h])
          have hi2 : i ≠ j₂ := fun h ↦ hi (by simp [h])
          rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2, hxz i hi]
      · by_cases hi : i ∈ ({j₁, j₂} : Finset (Fin N))
        · have hsw : Equiv.swap j₁ j₂ i ∈ ({j₁, j₂} : Finset (Fin N)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
            rcases hi with rfl | rfl <;> simp
          rw [hx i hi, hz _ hsw, hall i]
        · have hi1 : i ≠ j₁ := fun h ↦ hi (by simp [h])
          have hi2 : i ≠ j₂ := fun h ↦ hi (by simp [h])
          rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2, hx'z' i hi]
    by_cases h : x = z ∘ Equiv.swap j₁ j₂
    · rw [ite_eq_left (heq.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt heq.1 h), ite_eq_right h]

/-- Conjugating `embedSiteOp j₁ T` by `swapOp j₁ j₂` transports `T` to site `j₂`. -/
lemma swapOp_conj_embedSiteOp {N d : ℕ} (j₁ j₂ : Fin N) (T : LocalOp d) :
    swapOp (d := d) j₁ j₂ * embedSiteOp j₁ T * swapOp (d := d) j₁ j₂ = embedSiteOp j₂ T := by
  apply ext_chainKet
  intro x z
  have hinner :
      ⟪chainKet x, (swapOp (d := d) j₁ j₂ * embedSiteOp j₁ T *
        swapOp (d := d) j₁ j₂) (chainKet z)⟫_ℂ =
      ⟪chainKet (x ∘ Equiv.swap j₁ j₂),
        embedSiteOp j₁ T (chainKet (z ∘ Equiv.swap j₁ j₂))⟫_ℂ := by
    change ⟪chainKet x, swapOp (d := d) j₁ j₂
      (embedSiteOp j₁ T (swapOp (d := d) j₁ j₂ (chainKet z)))⟫_ℂ = _
    rw [swapOp_chainKet, ← ContinuousLinearMap.adjoint_inner_left, swapOp_adjoint, swapOp_chainKet]
  rw [hinner, matrixElem_embedSiteOp, matrixElem_embedSiteOp]
  simp only [Function.comp_apply, Equiv.swap_apply_left]
  have hcond : (∀ i ≠ j₁, x (Equiv.swap j₁ j₂ i) = z (Equiv.swap j₁ j₂ i)) ↔
      (∀ k ≠ j₂, x k = z k) := by
    refine ⟨fun h k hk ↦ ?_, fun h i hi ↦ h _ ?_⟩
    · have hsw : Equiv.swap j₁ j₂ k ≠ j₁ := by
        intro heq
        apply hk
        simpa using congrArg (Equiv.swap j₁ j₂) heq
      simpa using h (Equiv.swap j₁ j₂ k) hsw
    · intro heq
      apply hi
      simpa using congrArg (Equiv.swap j₁ j₂) heq
  by_cases hc : ∀ k ≠ j₂, x k = z k
  · rw [ite_eq_left (hcond.2 hc), ite_eq_left hc]
  · rw [ite_eq_right (mt hcond.1 hc), ite_eq_right hc]

private def tentPulse (k : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - |(2 / Real.pi) * (t - (k : ℝ) * Real.pi) - 1|)

private lemma continuous_tentPulse (k : ℕ) : Continuous (tentPulse k) :=
  continuous_const.max
    (continuous_const.sub
      ((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const).abs)

private lemma tentPulse_nonneg (k : ℕ) (t : ℝ) : 0 ≤ tentPulse k t := le_max_left 0 _

private lemma tentPulse_le_one (k : ℕ) (t : ℝ) : tentPulse k t ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (abs_nonneg _))

private lemma tentPulse_eq_zero_of_le (k : ℕ) {t : ℝ} (ht : t ≤ (k : ℝ) * Real.pi) :
    tentPulse k t = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnp : (2 / Real.pi) * (t - (k : ℝ) * Real.pi) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht)
  have habs : 1 ≤ |(2 / Real.pi) * (t - (k : ℝ) * Real.pi) - 1| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  exact max_eq_left (by linarith)

private lemma tentPulse_eq_zero_of_ge (k : ℕ) {t : ℝ} (ht : ((k + 1 : ℕ) : ℝ) * Real.pi ≤ t) :
    tentPulse k t = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsub : Real.pi ≤ t - (k : ℝ) * Real.pi := by
    push_cast at ht
    linarith
  have hge2 : 2 ≤ (2 / Real.pi) * (t - (k : ℝ) * Real.pi) := by
    calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp [hpi.ne']
      _ ≤ (2 / Real.pi) * (t - (k : ℝ) * Real.pi) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
  have habs : 1 ≤ |(2 / Real.pi) * (t - (k : ℝ) * Real.pi) - 1| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact max_eq_left (by linarith)

private lemma integral_tentPulse (k : ℕ) :
    ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), tentPulse k u = Real.pi / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let a : ℝ := (k : ℝ) * Real.pi
  let mid : ℝ := ((k : ℝ) + 1 / 2) * Real.pi
  let b : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi
  have ham : a ≤ mid := by dsimp only [a, mid]; nlinarith
  have hmb : mid ≤ b := by dsimp only [mid, b]; push_cast; nlinarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_tentPulse k).intervalIntegrable (μ := volume) a mid)
    ((continuous_tentPulse k).intervalIntegrable (μ := volume) mid b)
  have hint1 : ∫ u in a..mid, tentPulse k u = Real.pi / 4 := by
    have heq : Set.EqOn (tentPulse k) (fun u ↦ (2 / Real.pi) * (u - a)) (Set.uIcc a mid) := by
      rw [Set.uIcc_of_le ham]
      intro u hu
      have h0 : 0 ≤ (2 / Real.pi) * (u - a) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hu.1)
      have h1 : (2 / Real.pi) * (u - a) ≤ 1 := by
        have hum : u - a ≤ Real.pi / 2 := by dsimp only [a, mid] at hu ⊢; linarith [hu.2]
        calc (2 / Real.pi) * (u - a) ≤ (2 / Real.pi) * (Real.pi / 2) :=
              mul_le_mul_of_nonneg_left hum (by positivity)
          _ = 1 := by field_simp [hpi.ne']
      dsimp only [tentPulse, a]
      rw [abs_of_nonpos (by linarith), show 1 - -((2 / Real.pi) * (u - (k : ℝ) * Real.pi) - 1) =
        (2 / Real.pi) * (u - (k : ℝ) * Real.pi) by ring, max_eq_right h0]
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ u ∈ Set.uIcc a mid,
        HasDerivAt (fun r ↦ (1 / Real.pi) * (r - a) ^ 2) ((2 / Real.pi) * (u - a)) u := by
      intro u _
      refine (((hasDerivAt_id u).sub_const a).pow 2 |>.const_mul (1 / Real.pi)).congr_deriv ?_
      dsimp only [id]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a mid)]
    dsimp only [a, mid]
    field_simp [hpi.ne']
    ring
  have hint2 : ∫ u in mid..b, tentPulse k u = Real.pi / 4 := by
    have heq : Set.EqOn (tentPulse k) (fun u ↦ (2 / Real.pi) * (b - u)) (Set.uIcc mid b) := by
      rw [Set.uIcc_of_le hmb]
      intro u hu
      have hge1 : 1 ≤ (2 / Real.pi) * (u - a) := by
        have hum : Real.pi / 2 ≤ u - a := by dsimp only [a, mid] at hu ⊢; linarith [hu.1]
        calc (1 : ℝ) = (2 / Real.pi) * (Real.pi / 2) := by field_simp [hpi.ne']
          _ ≤ (2 / Real.pi) * (u - a) := mul_le_mul_of_nonneg_left hum (by positivity)
      have hle2 : (2 / Real.pi) * (u - a) ≤ 2 := by
        have hub : u - a ≤ Real.pi := by dsimp only [a, b] at hu ⊢; push_cast at hu; linarith [hu.2]
        calc (2 / Real.pi) * (u - a) ≤ (2 / Real.pi) * Real.pi :=
              mul_le_mul_of_nonneg_left hub (by positivity)
          _ = 2 := by field_simp [hpi.ne']
      have hval : 1 - ((2 / Real.pi) * (u - a) - 1) = (2 / Real.pi) * (b - u) := by
        dsimp only [a, b]
        push_cast
        field_simp [hpi.ne']
        ring
      dsimp only [tentPulse]
      change max 0 (1 - |(2 / Real.pi) * (u - a) - 1|) = (2 / Real.pi) * (b - u)
      rw [abs_of_nonneg (by linarith), hval, max_eq_right (by linarith)]
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ u ∈ Set.uIcc mid b,
        HasDerivAt (fun r ↦ -(1 / Real.pi) * (b - r) ^ 2) ((2 / Real.pi) * (b - u)) u := by
      intro u _
      refine (((hasDerivAt_id u).const_sub b).pow 2 |>.const_mul (-(1 / Real.pi))).congr_deriv ?_
      dsimp only [id]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable mid b)]
    dsimp only [mid, b]
    push_cast
    field_simp [hpi.ne']
    ring
  dsimp only [a, b] at hsplit
  rw [← hsplit, hint1, hint2]
  ring

/-- Fieldless continuous nearest-neighbor qubit chain (`J = 1`, `field = 0`) executing a sequential
reverse-ordered continuous SWAP-tent protocol across sites `0, …, N - 1`. -/
def ballisticSwapChain (N : ℕ) : NearestNeighborChain N 2 where
  J := 1
  hJ := zero_le_one
  bond := fun m t ↦
    (tentPulse (N - 2 - m.1) t : ℂ) • swapOp ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩
  hbond_cont := fun m ↦
    (Complex.continuous_ofReal.comp (continuous_tentPulse (N - 2 - m.1))).smul continuous_const
  hbond_sa := fun m t ↦ by
    rw [adjoint_smul_op, Complex.conj_ofReal, swapOp_adjoint]
  hbond_supp := fun m t ↦ (isSupportedOn_swapOp (d := 2) _ _).smul _
  hbond_norm := fun m t ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (tentPulse_nonneg _ _)]
    calc tentPulse (N - 2 - m.1) t * ‖swapOp (N := N) (d := 2) ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩‖
        ≤ 1 * 1 := mul_le_mul (tentPulse_le_one _ _) (norm_swapOp_le_one _ _)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  localOp := fun _ ↦ pauliZLocal
  hlocal_sa := fun _ ↦ pauliZLocal_sa
  field := 0

/-- Parameters of `ballisticSwapChain`. -/
@[simp] lemma ballisticSwapChain_J (N : ℕ) : (ballisticSwapChain N).J = 1 := by rfl
/-- Vanishing fields of `ballisticSwapChain`. -/
@[simp] lemma ballisticSwapChain_field (N : ℕ) : (ballisticSwapChain N).field = 0 := by rfl

private lemma ballisticSwapChain_hamiltonian_on_step {N : ℕ} {k : ℕ} (hk : k + 1 < N)
    {t : ℝ} (ht_lo : (k : ℝ) * Real.pi ≤ t) (ht_hi : t ≤ ((k + 1 : ℕ) : ℝ) * Real.pi) :
    (ballisticSwapChain N).hamiltonian t =
      (tentPulse k t : ℂ) • swapOp ⟨N - 2 - k, by omega⟩ ⟨N - 1 - k, by omega⟩ := by
  let m₀ : Fin (N - 1) := ⟨N - 2 - k, by omega⟩
  rw [NearestNeighborChain.hamiltonian_def, NearestNeighborChain.fieldHamiltonian_def,
    Finset.sum_eq_zero (fun j _ ↦ by simp [ballisticSwapChain]), sub_zero,
    NearestNeighborChain.bondHamiltonian_def, Finset.sum_eq_single m₀]
  · dsimp only [ballisticSwapChain, m₀]
    have hidx1 : N - 2 - (N - 2 - k) = k := by omega
    have hidx2 : (⟨N - 2 - k + 1, by omega⟩ : Fin N) = ⟨N - 1 - k, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx1, hidx2]
  · intro m _ hm
    have hne : N - 2 - m.1 ≠ k := by
      intro heq
      apply hm
      ext
      dsimp only [m₀]
      have hm_lt := m.isLt
      omega
    dsimp only [ballisticSwapChain]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hge : ((N - 2 - m.1 + 1 : ℕ) : ℝ) * Real.pi ≤ t := by
        have hle_k : (N - 2 - m.1 + 1 : ℕ) ≤ k := hlt
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle_k) Real.pi_pos.le).trans ht_lo
      rw [tentPulse_eq_zero_of_ge _ hge, Complex.ofReal_zero, zero_smul]
    · have hle : t ≤ ((N - 2 - m.1 : ℕ) : ℝ) * Real.pi := by
        have hge_k : k + 1 ≤ N - 2 - m.1 := hgt
        exact ht_hi.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hge_k) Real.pi_pos.le)
      rw [tentPulse_eq_zero_of_le _ hle, Complex.ofReal_zero, zero_smul]
  · intro hmem
    exact (hmem (Finset.mem_univ m₀)).elim

private lemma schrodingerProp_ballisticSwapChain_step {N k : ℕ} (hk : k + 1 < N) :
    schrodingerProp (ballisticSwapChain N).hamiltonian (((k + 1 : ℕ) : ℝ) * Real.pi) =
      ((-Complex.I) • swapOp ⟨N - 2 - k, by omega⟩ ⟨N - 1 - k, by omega⟩) *
        schrodingerProp (ballisticSwapChain N).hamiltonian ((k : ℝ) * Real.pi) := by
  let S : SpinChainOp N 2 := swapOp ⟨N - 2 - k, by omega⟩ ⟨N - 1 - k, by omega⟩
  have hS_sa : S.adjoint = S := swapOp_adjoint _ _
  have hS_sq : S * S = 1 := swapOp_mul_self _ _
  let a : ℝ := (k : ℝ) * Real.pi
  let b : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi
  have hab : a ≤ b := by
    dsimp only [a, b]
    push_cast
    nlinarith [Real.pi_pos]
  let θ : ℝ → ℝ := fun t ↦ ∫ u in a..t, tentPulse k u
  have hθ_deriv : ∀ t, HasDerivAt θ (tentPulse k t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_tentPulse k).intervalIntegrable a t)
      ((continuous_tentPulse k).stronglyMeasurableAtFilter _ _)
      (continuous_tentPulse k).continuousAt
  let W : ℝ → SpinChainOp N 2 := fun t ↦
    (Real.cos (θ t) : ℂ) • (1 : SpinChainOp N 2) - (Complex.I * (Real.sin (θ t) : ℂ)) • S
  have hWa : ∀ t, (W t).adjoint =
      (Real.cos (θ t) : ℂ) • (1 : SpinChainOp N 2) + (Complex.I * (Real.sin (θ t) : ℂ)) • S := by
    intro t
    dsimp only [W]
    rw [map_sub, adjoint_smul_op, adjoint_smul_op, adjoint_one_op, hS_sa,
      Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul,
      sub_neg_eq_add]
  have hW_unitary : ∀ t, W t * (W t).adjoint = 1 := by
    intro t
    rw [hWa t]
    dsimp only [W]
    have htrig :
        ((Real.cos (θ t) : ℂ) * (Real.cos (θ t) : ℂ) -
          (Complex.I * (Real.sin (θ t) : ℂ)) * (Complex.I * (Real.sin (θ t) : ℂ))) = 1 := by
      have hcs := Real.cos_sq_add_sin_sq (θ t)
      calc (Real.cos (θ t) : ℂ) * (Real.cos (θ t) : ℂ) -
              (Complex.I * (Real.sin (θ t) : ℂ)) * (Complex.I * (Real.sin (θ t) : ℂ))
          = (Real.cos (θ t) : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin (θ t) : ℂ) ^ 2 := by ring
        _ = (((Real.cos (θ t)) ^ 2 + (Real.sin (θ t)) ^ 2 : ℝ) : ℂ) := by
              rw [Complex.I_sq]
              push_cast
              ring
        _ = 1 := by rw [hcs, Complex.ofReal_one]
    have hcancel :
        ((Real.cos (θ t) : ℂ) • (1 : SpinChainOp N 2) -
            (Complex.I * (Real.sin (θ t) : ℂ)) • S) *
          ((Real.cos (θ t) : ℂ) • (1 : SpinChainOp N 2) +
            (Complex.I * (Real.sin (θ t) : ℂ)) • S) =
        ((Real.cos (θ t) : ℂ) * (Real.cos (θ t) : ℂ) -
          (Complex.I * (Real.sin (θ t) : ℂ)) * (Complex.I * (Real.sin (θ t) : ℂ))) •
          (1 : SpinChainOp N 2) := by
      rw [sub_mul, mul_add, mul_add]
      simp only [op_smul_mul, op_mul_smul, smul_smul, one_mul, mul_one, hS_sq, sub_smul]
      rw [mul_comm (Complex.I * (Real.sin (θ t) : ℂ)) (Real.cos (θ t) : ℂ)]
      abel
    rw [hcancel, htrig, one_smul]
  have hWa_deriv : ∀ t, HasDerivAt (fun r ↦ (W r).adjoint)
      ((Complex.I * (tentPulse k t : ℂ)) • ((W t).adjoint * S)) t := by
    intro t
    have hc : HasDerivAt (fun r ↦ (Real.cos (θ r) : ℂ))
        (((-Real.sin (θ t) * tentPulse k t : ℝ) : ℂ)) t := by
      refine (Complex.ofRealCLM.hasDerivAt.scomp t
        ((Real.hasDerivAt_cos (θ t)).comp t (hθ_deriv t))).congr_deriv ?_
      simp
    have hs : HasDerivAt (fun r ↦ Complex.I * (Real.sin (θ r) : ℂ))
        (Complex.I * ((Real.cos (θ t) * tentPulse k t : ℝ) : ℂ)) t := by
      refine ((Complex.ofRealCLM.hasDerivAt.scomp t
        ((Real.hasDerivAt_sin (θ t)).comp t (hθ_deriv t))).const_mul Complex.I).congr_deriv ?_
      simp
    have hsum := (hc.smul_const (1 : SpinChainOp N 2)).add (hs.smul_const S)
    rw [show (fun r ↦ (W r).adjoint) = fun r ↦
        (Real.cos (θ r) : ℂ) • (1 : SpinChainOp N 2) + (Complex.I * (Real.sin (θ r) : ℂ)) • S from
        funext hWa]
    refine hsum.congr_deriv ?_
    rw [hWa t, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hS_sq, smul_add,
      smul_smul, smul_smul]
    have h1 : ((-Real.sin (θ t) * tentPulse k t : ℝ) : ℂ) =
        (Complex.I * (tentPulse k t : ℂ)) * (Complex.I * (Real.sin (θ t) : ℂ)) := by
      calc ((-Real.sin (θ t) * tentPulse k t : ℝ) : ℂ)
          = Complex.I ^ 2 * ((Real.sin (θ t) : ℂ) * (tentPulse k t : ℂ)) := by
              rw [Complex.I_sq]
              push_cast
              ring
        _ = (Complex.I * (tentPulse k t : ℂ)) * (Complex.I * (Real.sin (θ t) : ℂ)) := by ring
    have h2 : Complex.I * ((Real.cos (θ t) * tentPulse k t : ℝ) : ℂ) =
        (Complex.I * (tentPulse k t : ℂ)) * (Real.cos (θ t) : ℂ) := by
      push_cast
      ring
    rw [h1, h2, add_comm]
  let U := schrodingerProp (ballisticSwapChain N).hamiltonian
  have hprod_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun r ↦ (W r).adjoint * U r) 0 t := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have hU := hasDerivAt_schrodingerProp (ballisticSwapChain N).continuous_hamiltonian t
    refine ((hWa_deriv t).mul hU).congr_deriv ?_
    rw [ballisticSwapChain_hamiltonian_on_step hk ht.1 ht.2]
    change ((Complex.I * (tentPulse k t : ℂ)) • ((W t).adjoint * S)) * U t +
        (W t).adjoint * (((-Complex.I) • ((tentPulse k t : ℂ) • S)) * U t) = 0
    rw [smul_smul, op_smul_mul, ← mul_assoc ((W t).adjoint) _ (U t),
      op_mul_smul, op_smul_mul, mul_assoc ((W t).adjoint) S (U t),
      neg_mul, neg_smul, add_neg_cancel]
  have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint0
  have heq_ab : (W b).adjoint * U b = (W a).adjoint * U a := (sub_eq_zero.mp hint0.symm)
  have hWa_eq_one : (W a).adjoint = 1 := by
    rw [hWa a]
    have hθa : θ a = 0 := intervalIntegral.integral_same
    simp [hθa]
  have hWb_eq : W b = (-Complex.I) • S := by
    dsimp only [W]
    have hθb : θ b = Real.pi / 2 := integral_tentPulse k
    rw [hθb, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [neg_smul]
  calc U b = 1 * U b := (one_mul _).symm
    _ = (W b * (W b).adjoint) * U b := by rw [hW_unitary b]
    _ = W b * ((W b).adjoint * U b) := by rw [mul_assoc]
    _ = W b * ((W a).adjoint * U a) := by rw [heq_ab]
    _ = ((-Complex.I) • S) * U a := by rw [hWa_eq_one, one_mul, hWb_eq]

/-- Exact ballistic Heisenberg transport in `ballisticSwapChain N`: at linear time
$T = (N - 1) \pi$, any single-site observable $\iota_0(T_{\mathrm{loc}})$ at site $0$ evolves to
$\iota_{N - 1}(T_{\mathrm{loc}})$ at site $N - 1$. -/
theorem heisenbergEvol_ballisticSwapChain {N : ℕ} (hN : 1 ≤ N) (T_loc : LocalOp 2) :
    heisenbergEvol (ballisticSwapChain N).hamiltonian (((N - 1 : ℕ) : ℝ) * Real.pi)
      (embedSiteOp ⟨0, hN⟩ T_loc) =
    embedSiteOp ⟨N - 1, by omega⟩ T_loc := by
  suffices ∀ k ≤ N - 1,
      heisenbergEvol (ballisticSwapChain N).hamiltonian ((k : ℝ) * Real.pi)
        (embedSiteOp ⟨N - 1 - k, by omega⟩ T_loc) =
      embedSiteOp ⟨N - 1, by omega⟩ T_loc by
    have hfin := this (N - 1) le_rfl
    have h0 : (⟨N - 1 - (N - 1), by omega⟩ : Fin N) = ⟨0, hN⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [h0] at hfin
  intro k hk
  induction k with
  | zero =>
    simp [heisenbergEvol_zero]
  | succ k ih =>
    have hk_lt : k + 1 < N := by omega
    let S : SpinChainOp N 2 := swapOp ⟨N - 2 - k, by omega⟩ ⟨N - 1 - k, by omega⟩
    let U_k : SpinChainOp N 2 :=
      schrodingerProp (ballisticSwapChain N).hamiltonian ((k : ℝ) * Real.pi)
    rw [heisenbergEvol_def, schrodingerProp_ballisticSwapChain_step hk_lt, adjoint_mul_op,
      adjoint_smul_op, swapOp_adjoint, map_neg, Complex.conj_I, neg_neg]
    have hidx : (⟨N - 1 - (k + 1), by omega⟩ : Fin N) = ⟨N - 2 - k, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
    change (U_k.adjoint * (Complex.I • S)) * embedSiteOp ⟨N - 2 - k, by omega⟩ T_loc *
        (((-Complex.I) • S) * U_k) = _
    have hmid : (Complex.I • S) * embedSiteOp ⟨N - 2 - k, by omega⟩ T_loc * ((-Complex.I) • S) =
        embedSiteOp ⟨N - 1 - k, by omega⟩ T_loc := by
      rw [op_smul_mul, op_smul_mul, op_mul_smul, smul_smul,
        show Complex.I * -Complex.I = (1 : ℂ) by simp, one_smul]
      exact swapOp_conj_embedSiteOp _ _ T_loc
    calc (U_k.adjoint * (Complex.I • S)) * embedSiteOp ⟨N - 2 - k, by omega⟩ T_loc *
            (((-Complex.I) • S) * U_k)
        = U_k.adjoint *
            ((Complex.I • S) * embedSiteOp ⟨N - 2 - k, by omega⟩ T_loc * ((-Complex.I) • S)) *
            U_k := by simp only [mul_assoc]
      _ = heisenbergEvol (ballisticSwapChain N).hamiltonian ((k : ℝ) * Real.pi)
            (embedSiteOp ⟨N - 1 - k, by omega⟩ T_loc) := by
          rw [hmid, heisenbergEvol_def]
      _ = embedSiteOp ⟨N - 1, by omega⟩ T_loc := ih (by omega)

private lemma embedSiteOp_eq_operatorString_ite {N d : ℕ} (j₀ : Fin N) (T : LocalOp d) :
    embedSiteOp j₀ T = operatorString (fun j ↦ if j = j₀ then T else 1) := by
  rw [operatorString_def]
  suffices ∀ (L : List (Fin N)), L.Nodup → j₀ ∈ L →
      ((L.map fun j ↦ embedSiteOp j (if j = j₀ then T else 1)).prod) = embedSiteOp j₀ T from
    (this (List.finRange N) (List.nodup_finRange N) (List.mem_finRange j₀)).symm
  intro L hnd hj₀
  induction L with
  | nil => cases hj₀
  | cons j L ih =>
    obtain ⟨hjL, hndL⟩ := List.nodup_cons.1 hnd
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 hj₀ with hj_eq | hj₀L
    · subst hj_eq
      rw [ite_eq_left rfl]
      have hrest : ((L.map fun k ↦ embedSiteOp k (if k = j₀ then T else 1)).prod) = 1 := by
        clear ih hnd hndL hj₀
        induction L with
        | nil => rfl
        | cons k L ihL =>
          have hkj : k ≠ j₀ := fun h ↦ hjL (h ▸ List.mem_cons_self)
          have hjL' : j₀ ∉ L := fun h ↦ hjL (List.mem_cons_of_mem k h)
          simp [hkj, embedSiteOp_one, ihL hjL']
      rw [hrest, mul_one]
    · have hne : j ≠ j₀ := fun h ↦ hjL (h ▸ hj₀L)
      rw [ite_eq_right hne, embedSiteOp_one, one_mul]
      exact ih hndL hj₀L

/-- Unit ballistic spread weight $f_0(N - 1, (N - 1)\pi) = 1$ for `ballisticSwapChain N`. -/
theorem lrWeight_ballisticSwapChain_eq_one {N : ℕ} (hN : 1 ≤ N) :
    lrWeight (ballisticSwapChain N).hamiltonian
      (embedSiteOp ⟨0, hN⟩ pauliZLocal) ((N - 1 : ℕ) : ℤ) (((N - 1 : ℕ) : ℝ) * Real.pi) = 1 := by
  rw [lrWeight_def, heisenbergEvol_ballisticSwapChain hN pauliZLocal]
  let j_end : Fin N := ⟨N - 1, by omega⟩
  let X : Fin N → Bool → LocalOp 2 := fun _ b ↦ if b then pauliZLocal else 1
  let ν : Fin N → Bool := fun j ↦ decide (j = j_end)
  have hstr : embedSiteOp j_end pauliZLocal = operatorString (fun j ↦ X j (ν j)) := by
    rw [embedSiteOp_eq_operatorString_ite]
    congr 1
    ext j
    by_cases hj : j = j_end <;> simp [X, ν, hj]
  have hproj := projSuperop_operatorString_eq X false (fun _ ↦ rfl)
    (fun _ μ hμ ↦ by cases μ <;> [exact (hμ rfl).elim; exact localTrace_pauliZLocal])
    (geSites N ((N - 1 : ℕ) : ℤ)) ν
  have hmem : j_end ∈ geSites N ((N - 1 : ℕ) : ℤ) := by
    rw [mem_geSites]
  have hprod0 : (∏ j ∈ geSites N ((N - 1 : ℕ) : ℤ), if ν j = false then (1 : ℂ) else 0) = 0 :=
    Finset.prod_eq_zero hmem (by simp [ν])
  rw [hprod0, sub_zero, one_smul, ← hstr] at hproj
  change ‖projSuperop (geSites N ((N - 1 : ℕ) : ℤ)) (embedSiteOp j_end pauliZLocal)‖ = 1
  rw [hproj, norm_embedSiteOp, norm_pauliZLocal_eq_one]

/-- **Necessity of Bounded Time Derivatives (`main.tex:707–713`, `[Alexey_note]`)**: for *every*
chain length $N \ge 2$ and *every* on-site field profile $h : \mathrm{Fin}\,N \to \mathbb{R}$
(however large or heavy-tailed), there exists a continuous nearest-neighbor spin chain
`C_h : NearestNeighborChain N 2` with `C_h.J = 1`, `C_h.localOp = fun _ ↦ pauliZLocal`
($b = 1$, spectral gap $\Delta = 2$), and `C_h.field = h` such that at linear (ballistic) time
$T = (N - 1)\pi$, the Heisenberg spread weight of $\iota_0(\sigma^z)$ at site $N - 1$ equals $1$.
Consequently, no sub-ballistic Lieb–Robinson bound can hold if the bounded-derivative assumption
$\lVert \partial_t H_{j,j+1}(t) \rVert \le \zeta J$ is omitted. -/
theorem no_subballistic_bound_without_deriv_bound {N : ℕ} (hN : 2 ≤ N) (h : Fin N → ℝ) :
    let T := ((N - 1 : ℕ) : ℝ) * Real.pi
    let C_h := gaugeIntroduceFieldsRev (ballisticSwapChain N)
      (fun _ ↦ pauliZLocal) (fun _ ↦ pauliZLocal_sa) h T
    let A₀ : SpinChainOp N 2 := embedSiteOp ⟨0, by omega⟩ pauliZLocal
    C_h.J = 1 ∧ C_h.field = h ∧ C_h.localOp = (fun _ ↦ pauliZLocal) ∧
    ‖A₀‖ = 1 ∧ IsSupportedOn ({⟨0, by omega⟩} : Finset (Fin N)) A₀ ∧
    (1 / Real.pi) * T = ((N - 1 : ℕ) : ℝ) ∧
    lrWeight C_h.hamiltonian A₀ ((N - 1 : ℕ) : ℤ) T = 1 := by
  intro T C_h A₀
  have hgauge := fieldless_gauge_equivalence_horizon (ballisticSwapChain N)
    (ballisticSwapChain_field N) (fun _ ↦ pauliZLocal) (fun _ ↦ pauliZLocal_sa) h T
  refine ⟨hgauge.1, hgauge.2.1, hgauge.2.2.1, ?_, isSupportedOn_embedSiteOp _ _, ?_, ?_⟩
  · dsimp only [A₀]
    rw [norm_embedSiteOp, norm_pauliZLocal_eq_one]
  · dsimp only [T]
    field_simp [Real.pi_pos.ne']
  · rw [hgauge.2.2.2.2 A₀ ((N - 1 : ℕ) : ℤ)]
    exact lrWeight_ballisticSwapChain_eq_one (by omega)

end BallisticFieldlessCounterexample

end Papers.arxiv_2409_17242
