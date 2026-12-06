module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, "Pauli quantum computing:
   $I$ as $|0\rangle$ and $X$ as $|1\rangle$", arXiv:2412.03109,
   https://arxiv.org/abs/2412.03109. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2412_03109.Gates
public import Papers.arxiv_2412_03109.Measurement
public import Papers.arxiv_2412_03109.QAE
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Amplitude Estimation $\langle +|^{\otimes n} U |0\rangle^{\otimes n}$ (Section 3.2, Theorem 2)

This module formalizes Section 3.2 (`\label{example2}`, `main.tex:207-240`) and **Theorem 2**
(`\label{ampesti}`, `main.tex:234-238`) of Zhong-Xia Shang, *"Pauli quantum computing: $I$ as
$|0\rangle$ and $X$ as $|1\rangle$"* (`arXiv:2412.03109`).

## Main definitions

* `pqcUniversalGateSet`: the universal gate set $\{H, S_g, T, \mathrm{CNOT}\}$ on
  `Cslib.Quantum.Circuit n`.
* `hadamardGateCount`: the number $k$ of Hadamard gates appearing in a circuit `U : Circuit n`.
* `compileGateChannel`, `compilePQCChannelSeq`, `compilePQCChannel`: gate-by-gate compilation of a
  circuit $U$ over $\{H, S_g, T, \mathrm{CNOT}\}$ into a sequence of `U.length` elementary local
  block-diagonal channels (each with at most $4$ Kraus operators on at most $2$ data wires) whose
  composition implements $V = H^{\otimes n} U H^{\otimes n}$ with $\eta = 2^{-k/2}$.
* `stinespringPurification`: explicit Stinespring purification $|P_S\rangle$ of a block-diagonal
  channel applied to a pure initial state.
* `pqcProjX`, `pqcProjNegY`: orthogonal projectors $I_e \otimes \frac{1}{2}(X \otimes Q_\alpha + I)$
  and $I_e \otimes \frac{1}{2}((-Y) \otimes Q_\alpha + I)$ for Eq. `\label{hle}`.
* `pqcAmpQueryCount`, `pqcAmpEstimate`: explicit BHMT query budget and amplitude estimator for
  Theorem 2.

## Main results

* `isPQCOp_compilePQCChannel`: `compilePQCChannel U` is a $2^{-k/2}$-PQC realization of
  $V = H^{\otimes n} U H^{\otimes n}$.
* `exists_local_unitary_dilation`: every $k$-qubit block-diagonal channel with `numKraus ≤ 4`
  admits a local $(k + 3)$-qubit Stinespring unitary dilation, showing that the purification
  circuit of `compilePQCChannel U` has elementary local gate count `U.length` (`main.tex:217, 237`).
* `bra_zero_hadamard_conj_plus`: $\langle 0|^{\otimes n} V |+\rangle^{\otimes n} =
  \langle +|^{\otimes n} U |0\rangle^{\otimes n}$ (`main.tex:231`).
* `theorem_amplitude_estimation` (**Theorem 2**, `main.tex:234-238`): for any $n$-qubit circuit $U$
  over $\{H, S_g, T, \mathrm{CNOT}\}$ with $k$ Hadamard gates and any $\epsilon > 0$, both the real
  and imaginary parts of $\langle +|^{\otimes n} U |0\rangle^{\otimes n}$ are estimated to additive
  error $\epsilon$ with probability at least $8 / \pi^2 > 4 / 5$ using
  $M \le 2\pi \cdot 2^{-(n-k)/2}\epsilon^{-1} + 1$ phase-estimation grid points on a channel
  sequence of length `U.length`.
* `theorem_amplitude_estimation_isBigO`: asymptotic $\mathcal{O}(2^{-(n-k)/2}\epsilon^{-1})$
  form of Theorem 2 (`main.tex:236`).
-/

public section

namespace Papers.arxiv_2412_03109

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

/-! ### Universal gate set $\{H, S_g, T, \mathrm{CNOT}\}$ and PQC circuit compilation -/

/-- The universal gate set $\{H, S_g, T, \mathrm{CNOT}\}$ (`main.tex:208, 227, 235`). -/
noncomputable def pqcUniversalGateSet : Set (Σ k, Gate k) :=
  {⟨1, gateH⟩, ⟨1, gateS⟩, ⟨1, gateT⟩, ⟨2, gateCNOT⟩}

theorem mem_pqcUniversalGateSet_iff (g : Σ k, Gate k) :
    g ∈ pqcUniversalGateSet ↔
      g = ⟨1, gateH⟩ ∨ g = ⟨1, gateS⟩ ∨ g = ⟨1, gateT⟩ ∨ g = ⟨2, gateCNOT⟩ := by
  simp [pqcUniversalGateSet]

/-- Number $k$ of Hadamard gates appearing in a quantum circuit `U : Circuit n`. -/
noncomputable def hadamardGateCount {n : ℕ} (U : Circuit n) : ℕ :=
  (U.filter fun g =>
    @decide ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, gateH⟩) (Classical.propDecidable _)).length

theorem hadamardGateCount_nil (n : ℕ) : hadamardGateCount ([] : Circuit n) = 0 := by
  simp [hadamardGateCount]

theorem hadamardGateCount_cons {n : ℕ} (g : PlacedGate n) (U : Circuit n) :
    hadamardGateCount (g :: U) =
      @ite ℕ ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, gateH⟩) (Classical.propDecidable _) 1 0 +
        hadamardGateCount U := by
  classical
  unfold hadamardGateCount
  rw [List.filter_cons]
  by_cases h : (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, gateH⟩
  · simp only [h, decide_true, ↓reduceIte, List.length_cons]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]

private theorem gateH_ne_gateS : gateH ≠ gateS := by
  intro h
  have h01 := congrFun (congrFun (congrArg Subtype.val h) (fun _ => false)) (fun _ => true)
  rw [Gate.hadamard_apply, gateS_apply] at h01
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ => true) := fun he => by
    have := congrFun he 0; simp at this
  simp only [hne, Bool.false_eq_true, Bool.false_and, ↓reduceIte, one_mul] at h01
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have h0 : ((Real.sqrt 2)⁻¹ : ℝ) = 0 := Complex.ofReal_eq_zero.mp h01
  linarith

private theorem gateH_ne_gateT : gateH ≠ gateT := by
  intro h
  have h01 := congrFun (congrFun (congrArg Subtype.val h) (fun _ => false)) (fun _ => true)
  rw [Gate.hadamard_apply, Gate.phaseT_apply] at h01
  simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, one_mul] at h01
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have h0 : ((Real.sqrt 2)⁻¹ : ℝ) = 0 := Complex.ofReal_eq_zero.mp h01
  linarith

private theorem gateS_ne_gateT : gateS ≠ gateT := by
  intro h
  have h11 := congrFun (congrFun (congrArg Subtype.val h) (fun _ => true)) (fun _ => true)
  rw [gateS_apply, Gate.phaseT_apply] at h11
  simp only [↓reduceIte] at h11
  have hre := congrArg Complex.re h11
  rw [Complex.I_re] at hre
  have hre_exp : (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))).re = Real.cos (Real.pi / 4) := by
    rw [mul_comm, show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  rw [hre_exp] at hre
  have hcos : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  linarith

/-- Compile an elementary gate `g` of `U` into its local Hadamard-conjugated PQC channel
acting on wires `g.wires` (`main.tex:217, 227`). -/
noncomputable def compileGateChannel {n : ℕ} (g : PlacedGate n) :
    BlockDiagChannel (Fin n → Bool) :=
  match g with
  | ⟨1, U, wires⟩ =>
    @ite _ (U = gateH) (Classical.propDecidable _)
      (placeBlockDiagChannel wires hadamardChannel)
      (@ite _ (U = gateS) (Classical.propDecidable _)
        (placeBlockDiagChannel wires hSHChannel)
        (@ite _ (U = gateT) (Classical.propDecidable _)
          (placeBlockDiagChannel wires hTHChannel)
          (BlockDiagChannel.id (Fin n → Bool))))
  | ⟨2, U, wires⟩ =>
    @ite _ (U = gateCNOT) (Classical.propDecidable _)
      (placeBlockDiagChannel wires hCnotHChannel)
      (BlockDiagChannel.id (Fin n → Bool))
  | ⟨_, _, _⟩ => BlockDiagChannel.id (Fin n → Bool)

theorem compileGateChannel_numKraus_le {n : ℕ} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ pqcUniversalGateSet) :
    (compileGateChannel g).numKraus ≤ 4 := by
  classical
  rcases g with ⟨a, U, wires⟩
  simp only [pqcUniversalGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with h | h | h | h
  · cases h
    simp [compileGateChannel, placeBlockDiagChannel_numKraus, hadamardChannel_numKraus]
  · cases h
    simp [compileGateChannel, gateH_ne_gateS.symm, placeBlockDiagChannel_numKraus,
      hSHChannel_numKraus]
  · cases h
    simp [compileGateChannel, gateH_ne_gateT.symm, gateS_ne_gateT.symm,
      placeBlockDiagChannel_numKraus, hTHChannel_numKraus]
  · cases h
    simp [compileGateChannel, placeBlockDiagChannel_numKraus, hCnotHChannel_numKraus]

theorem isPQCOp_compileGateChannel {n : ℕ} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ pqcUniversalGateSet) :
    IsPQCOp (compileGateChannel g)
      (hadamardN n * (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * hadamardN n)
      (@ite ℝ ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, gateH⟩) (Classical.propDecidable _)
        (Real.sqrt 2)⁻¹ 1) := by
  classical
  rcases g with ⟨a, U, wires⟩
  simp only [pqcUniversalGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  have hmat :
      (PlacedGate.mk a U wires |>.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        placeMatrix wires (U : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) := by
    rw [placeMatrix_coe_gate]; rfl
  rw [hmat, hadamardN_mul_placeMatrix_mul_hadamardN]
  rcases hg with h | h | h | h
  · cases h
    simp only [compileGateChannel, ↓reduceIte]
    have hHHH : hadamardN 1 * (gateH : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * hadamardN 1 =
        hadamardN 1 := by
      rw [← hadamardN_one_eq_gateH, hadamardN_mul_self, Matrix.one_mul]
    rw [hHHH]
    exact isPQCOp_hadamardChannel.place wires
  · cases h
    simp only [compileGateChannel, gateH_ne_gateS.symm, ↓reduceIte, Sigma.mk.inj_iff,
      heq_eq_eq, true_and]
    rw [← hSH_eq]
    exact isPQCOp_hSHChannel.place wires
  · cases h
    simp only [compileGateChannel, gateH_ne_gateT.symm, gateS_ne_gateT.symm, ↓reduceIte,
      Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rw [← hTH_eq]
    exact isPQCOp_hTHChannel.place wires
  · cases h
    simp only [compileGateChannel, ↓reduceIte, Sigma.mk.inj_iff, OfNat.ofNat_ne_one, false_and]
    rw [← hCnotH_eq]
    exact isPQCOp_hCnotHChannel.place wires

/-- The sequence of `U.length` elementary local block-diagonal channels compiled from `U`
(`main.tex:217`). -/
noncomputable def compilePQCChannelSeq {n : ℕ} (U : Circuit n) :
    List (BlockDiagChannel (Fin n → Bool)) :=
  U.map compileGateChannel

theorem compilePQCChannelSeq_length {n : ℕ} (U : Circuit n) :
    (compilePQCChannelSeq U).length = U.length := by
  simp [compilePQCChannelSeq]

theorem compilePQCChannelSeq_numKraus_le {n : ℕ} {U : Circuit n}
    (hU : U.IsOver pqcUniversalGateSet) :
    ∀ C ∈ compilePQCChannelSeq U, C.numKraus ≤ 4 := by
  intro C hC
  rw [compilePQCChannelSeq, List.mem_map] at hC
  obtain ⟨g, hg, rfl⟩ := hC
  exact compileGateChannel_numKraus_le (hU g hg)

/-- The composed block-diagonal channel $\mathcal{C}_V$ compiled gate-by-gate from `U : Circuit n`
for $V = H^{\otimes n} U H^{\otimes n}$ (`main.tex:217, 229-237`). -/
noncomputable def compilePQCChannel {n : ℕ} : Circuit n → BlockDiagChannel (Fin n → Bool)
  | [] => BlockDiagChannel.id (Fin n → Bool)
  | g :: U => (compilePQCChannel U).comp (compileGateChannel g)

theorem compilePQCChannel_apply_eq_foldl {n : ℕ} (U : Circuit n)
    (ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) :
    (compilePQCChannel U).apply ρ =
      (compilePQCChannelSeq U).foldl (fun acc C => C.apply acc) ρ := by
  induction U generalizing ρ with
  | nil => simp [compilePQCChannel, compilePQCChannelSeq, BlockDiagChannel.id_apply]
  | cons g U ih =>
    simp only [compilePQCChannel, compilePQCChannelSeq, List.map_cons, List.foldl_cons,
      BlockDiagChannel.comp_apply, ih]

theorem inv_sqrt_two_pow_eq_rpow (k : ℕ) :
    ((Real.sqrt 2)⁻¹ : ℝ) ^ k = (2 : ℝ) ^ (-((k : ℝ) / 2)) := by
  have h1 : ((Real.sqrt 2)⁻¹ : ℝ) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow]
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Gate-by-gate PQC channel compilation theorem (`main.tex:227-237`):
if `U` is a circuit over $\{H, S_g, T, \mathrm{CNOT}\}$ with $k = \mathrm{hadamardGateCount}(U)$
Hadamard gates, then `compilePQCChannel U` implements $V = H^{\otimes n} U H^{\otimes n}$ in PQC
with scaling factor $\eta = 2^{-k/2}$. -/
theorem isPQCOp_compilePQCChannel {n : ℕ} {U : Circuit n}
    (hU : U.IsOver pqcUniversalGateSet) :
    IsPQCOp (compilePQCChannel U)
      (hadamardN n * (U.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * hadamardN n)
      ((2 : ℝ) ^ (-((hadamardGateCount U : ℝ) / 2))) := by
  rw [← inv_sqrt_two_pow_eq_rpow]
  induction U with
  | nil =>
    simp only [compilePQCChannel, Circuit.matrix_nil, OneMemClass.coe_one, Matrix.mul_one,
      hadamardN_mul_self, hadamardGateCount_nil, pow_zero]
    exact isPQCOp_id n
  | cons g U ih =>
    have hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ pqcUniversalGateSet :=
      hU g (List.mem_cons_self ..)
    have hU' : Circuit.IsOver pqcUniversalGateSet U :=
      fun g' hg' => hU g' (List.mem_cons_of_mem g hg')
    have h1 := isPQCOp_compileGateChannel hg
    have h2 := ih hU'
    have hcomp := h2.comp h1
    have hV :
        (hadamardN n * (Circuit.matrix U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * hadamardN n) *
          (hadamardN n * (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * hadamardN n) =
        hadamardN n * (Circuit.matrix (g :: U) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          hadamardN n := by
      simp only [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (hadamardN n) (hadamardN n), hadamardN_mul_self, Matrix.one_mul]
    have hη :
        ((Real.sqrt 2)⁻¹ : ℝ) ^ hadamardGateCount U *
          @ite ℝ ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, gateH⟩) (Classical.propDecidable _)
            (Real.sqrt 2)⁻¹ 1 =
        ((Real.sqrt 2)⁻¹ : ℝ) ^ hadamardGateCount (g :: U) := by
      classical
      rw [hadamardGateCount_cons]
      split_ifs <;> simp [pow_add, pow_one, mul_comm]
    rw [hV, hη] at hcomp
    exact hcomp

/-! ### Stinespring purification and local unitary dilation (`main.tex:210-217, 237`) -/

/-- Explicit Stinespring purification $|P_S\rangle = \sum_i |i\rangle_e \otimes F_i |\psi_0\rangle$
of a block-diagonal channel `C` applied to a pure initial state `ψ₀`. -/
noncomputable def stinespringPurification {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : BlockDiagChannel ι) (ψ₀ : EuclideanSpace ℂ (Bool × ι)) :
    EuclideanSpace ℂ (Fin C.numKraus × (Bool × ι)) :=
  WithLp.toLp 2 fun p => (C.kraus p.1 *ᵥ ψ₀.ofLp) p.2

theorem partialTraceLeft_stinespringPurification {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : BlockDiagChannel ι) (ψ₀ : EuclideanSpace ℂ (Bool × ι)) :
    partialTraceLeft (pureState (stinespringPurification C ψ₀)) = C.apply (pureState ψ₀) := by
  ext x y
  rw [partialTraceLeft_apply, C.apply_eq_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pureState_apply, stinespringPurification, Matrix.mul_apply, mulVec, dotProduct,
    conjTranspose_apply]
  rw [star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [star_mul']
  ring

theorem norm_stinespringPurification {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : BlockDiagChannel ι) {ψ₀ : EuclideanSpace ℂ (Bool × ι)} (hψ₀ : ‖ψ₀‖ = 1) :
    ‖stinespringPurification C ψ₀‖ = 1 := by
  have htr : (pureState (stinespringPurification C ψ₀)).trace =
      (C.apply (pureState ψ₀)).trace := by
    rw [← partialTraceLeft_stinespringPurification, trace_partialTraceLeft]
  have hd : IsDensityMatrix (C.apply (pureState ψ₀)) :=
    C.isDensityMatrix_apply (isDensityMatrix_pureState hψ₀)
  rw [hd.trace_eq_one] at htr
  have hnorm_sq : ((‖stinespringPurification C ψ₀‖ ^ 2 : ℝ) : ℂ) =
      (pureState (stinespringPurification C ψ₀)).trace := by
    rw [EuclideanSpace.norm_sq_eq, Matrix.trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.diag_apply, pureState_apply, Complex.ofReal_pow]
    rw [mul_comm, Complex.star_def, Complex.conj_mul']
  have hsq : ‖stinespringPurification C ψ₀‖ ^ 2 = 1 :=
    Complex.ofReal_injective (hnorm_sq.trans htr)
  nlinarith [norm_nonneg (stinespringPurification C ψ₀)]

/-- **Local Stinespring unitary dilation (`main.tex:217, 237`)**:
every $k$-qubit block-diagonal channel `C` with at most $4$ Kraus operators admits a local
$(k + 3)$-qubit unitary dilation $U_C \in U(2^{k+3})$ acting on the $k$ data qubits, the single
PQC ancilla qubit, and a $2$-qubit environment (`Fin 4`), such that applying $U_C$ to
$|0\rangle_e \otimes |\psi\rangle$ realizes the Stinespring isometry of `C`. -/
theorem exists_local_unitary_dilation {k : ℕ} (C : BlockDiagChannel (Fin k → Bool))
    (hKraus : C.numKraus ≤ 4) :
    ∃ U : unitaryGroup (Fin 4 × (Bool × (Fin k → Bool))) ℂ,
      ∀ (ψ : EuclideanSpace ℂ (Bool × (Fin k → Bool))) (e : Fin 4)
        (x : Bool × (Fin k → Bool)),
        (U.val *ᵥ fun p : Fin 4 × (Bool × (Fin k → Bool)) =>
            if p.1 = 0 then ψ.ofLp p.2 else 0) (e, x) =
          if h : e.val < C.numKraus then (C.kraus ⟨e.val, h⟩ *ᵥ ψ.ofLp) x else 0 := by
  classical
  let H := Bool × (Fin k → Bool)
  let E := Fin 4 × H
  let V : EuclideanSpace ℂ H →ₗ[ℂ] EuclideanSpace ℂ E :=
    { toFun := fun ψ => WithLp.toLp 2 fun p =>
        if h : p.1.val < C.numKraus then (C.kraus ⟨p.1.val, h⟩ *ᵥ ψ.ofLp) p.2 else 0
      map_add' := fun ψ₁ ψ₂ => by
        ext ⟨e, x⟩
        by_cases h : e.val < C.numKraus
        · simp [h, mulVec_add]
        · simp [h]
      map_smul' := fun c ψ => by
        ext ⟨e, x⟩
        by_cases h : e.val < C.numKraus
        · simp [h, mulVec_smul]
        · simp [h] }
  have hV_norm : ∀ ψ : EuclideanSpace ℂ H, ‖V ψ‖ = ‖ψ‖ := by
    intro ψ
    have hsq : ‖V ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have hC_sum : ∑ i : Fin C.numKraus, (C.kraus i)ᴴ * C.kraus i = 1 := by
        ext ⟨a, y⟩ ⟨b, z⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
          conjTranspose_apply, C.kraus_eq_blockDiag, blockDiag_apply, Matrix.one_apply,
          Prod.mk.injEq]
        cases a <;> cases b
        · have h := congrFun (congrFun C.sum_K_mul y) z
          simpa [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h
        · simp
        · simp
        · have h := congrFun (congrFun C.sum_L_mul y) z
          simpa [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h
      have hdot :
          ((‖V ψ‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum,
          Complex.ofReal_sum, Fintype.sum_prod_type]
        have hsum4 :
            ∑ e : Fin 4, ∑ x : H, ((‖(V ψ).ofLp (e, x)‖ ^ 2 : ℝ) : ℂ) =
              ∑ i : Fin C.numKraus, ∑ x : H,
                star ((C.kraus i *ᵥ ψ.ofLp) x) * (C.kraus i *ᵥ ψ.ofLp) x := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun e : Fin 4 => e.val < C.numKraus)]
          have hzero :
              ∑ e ∈ Finset.univ.filter (fun e : Fin 4 => ¬e.val < C.numKraus),
                ∑ x : H, ((‖(V ψ).ofLp (e, x)‖ ^ 2 : ℝ) : ℂ) = 0 := by
            refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun x _ => ?_
            have hnot : ¬e.val < C.numKraus := (Finset.mem_filter.mp he).2
            change ((‖if h : e.val < C.numKraus then _ else 0‖ ^ 2 : ℝ) : ℂ) = 0
            simp [hnot]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun (e : Fin 4) he => ⟨e.val, (Finset.mem_filter.mp he).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun e₁ _ e₂ _ h => Fin.ext (congrArg (fun j : Fin C.numKraus => j.val) h))
            (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hKraus⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
            (fun e he => Finset.sum_congr rfl fun x _ => ?_)
          have hlt : e.val < C.numKraus := (Finset.mem_filter.mp he).2
          change ((‖if h : e.val < C.numKraus then (C.kraus ⟨e.val, h⟩ *ᵥ ψ.ofLp) x
            else 0‖ ^ 2 : ℝ) : ℂ) = _
          simp only [hlt, ↓reduceDIte, Complex.ofReal_pow]
          rw [Complex.star_def, Complex.conj_mul']
        rw [hsum4]
        have hterm (i : Fin C.numKraus) :
            ∑ x : H, star ((C.kraus i *ᵥ ψ.ofLp) x) * (C.kraus i *ᵥ ψ.ofLp) x =
              star ψ.ofLp ⬝ᵥ (((C.kraus i)ᴴ * C.kraus i) *ᵥ ψ.ofLp) := by
          change star (C.kraus i *ᵥ ψ.ofLp) ⬝ᵥ (C.kraus i *ᵥ ψ.ofLp) = _
          rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
        simp_rw [hterm, ← dotProduct_sum, ← sum_mulVec, hC_sum, one_mulVec, dotProduct]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Pi.star_apply, Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']
      exact Complex.ofReal_injective hdot
    nlinarith [norm_nonneg (V ψ), norm_nonneg ψ]
  let fV : EuclideanSpace ℂ H →ₗᵢ[ℂ] EuclideanSpace ℂ E := ⟨V, hV_norm⟩
  let f0 : EuclideanSpace ℂ H →ₗᵢ[ℂ] EuclideanSpace ℂ E :=
    { toLinearMap :=
        { toFun := fun ψ => WithLp.toLp 2 fun p => if p.1 = 0 then ψ.ofLp p.2 else 0
          map_add' := fun _ _ => by ext ⟨e, x⟩; by_cases h : e = 0 <;> simp [h]
          map_smul' := fun _ _ => by ext ⟨e, x⟩; by_cases h : e = 0 <;> simp [h] }
      norm_map' := fun ψ => by
        change ‖(WithLp.toLp 2 fun p : E => if p.1 = 0 then ψ.ofLp p.2 else 0)‖ = ‖ψ‖
        have hsq :
            ‖(WithLp.toLp 2 fun p : E => if p.1 = 0 then ψ.ofLp p.2 else 0)‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (0 : Fin 4) (fun e _ he => by simp [he]) (by simp)]
          simp
        nlinarith [norm_nonneg ψ,
          norm_nonneg (WithLp.toLp 2 fun p : E => if p.1 = 0 then ψ.ofLp p.2 else 0)] }
  let S0 : Submodule ℂ (EuclideanSpace ℂ E) := LinearMap.range f0.toLinearMap
  let SV : Submodule ℂ (EuclideanSpace ℂ E) := LinearMap.range fV.toLinearMap
  have hfin_eq : Module.finrank ℂ S0ᗮ = Module.finrank ℂ SVᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal S0
    have h2 := Submodule.finrank_add_finrank_orthogonal SV
    have h0 : Module.finrank ℂ S0 = Module.finrank ℂ (EuclideanSpace ℂ H) :=
      LinearEquiv.finrank_eq (LinearEquiv.ofInjective f0.toLinearMap f0.injective).symm
    have hV' : Module.finrank ℂ SV = Module.finrank ℂ (EuclideanSpace ℂ H) :=
      LinearEquiv.finrank_eq (LinearEquiv.ofInjective fV.toLinearMap fV.injective).symm
    omega
  let b0 := stdOrthonormalBasis ℂ S0ᗮ
  let bV := stdOrthonormalBasis ℂ SVᗮ
  let gOrth : S0ᗮ →ₗᵢ[ℂ] SVᗮ :=
    (b0.equiv bV (Fintype.equivOfCardEq (by simp [hfin_eq]))).toLinearIsometry
  let eIso : S0 ≃ₗᵢ[ℂ] SV :=
    (f0.equivRange).symm.trans (fV.equivRange)
  let T : EuclideanSpace ℂ E →ₗ[ℂ] EuclideanSpace ℂ E :=
    { toFun := fun v =>
        (eIso (S0.orthogonalProjectionOnto v) : EuclideanSpace ℂ E) +
          (gOrth (S0ᗮ.orthogonalProjectionOnto v) : EuclideanSpace ℂ E)
      map_add' := fun u v => by
        rw [map_add, map_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add]
        abel
      map_smul' := fun c v => by
        change (eIso (S0.orthogonalProjectionOnto (c • v)) : EuclideanSpace ℂ E) +
            (gOrth (S0ᗮ.orthogonalProjectionOnto (c • v)) : EuclideanSpace ℂ E) =
          c • ((eIso (S0.orthogonalProjectionOnto v) : EuclideanSpace ℂ E) +
            (gOrth (S0ᗮ.orthogonalProjectionOnto v) : EuclideanSpace ℂ E))
        rw [map_smul, map_smul, map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul,
          smul_add] }
  have hT_norm : ∀ v : EuclideanSpace ℂ E, ‖T v‖ = ‖v‖ := by
    intro v
    have horthT :
        @inner ℂ _ _ (eIso (S0.orthogonalProjectionOnto v) : EuclideanSpace ℂ E)
          (gOrth (S0ᗮ.orthogonalProjectionOnto v) : EuclideanSpace ℂ E) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (eIso (S0.orthogonalProjectionOnto v)).2
        (gOrth (S0ᗮ.orthogonalProjectionOnto v)).2
    have hsq1 : ‖T v‖ ^ 2 =
        ‖(eIso (S0.orthogonalProjectionOnto v) : EuclideanSpace ℂ E)‖ ^ 2 +
          ‖(gOrth (S0ᗮ.orthogonalProjectionOnto v) : EuclideanSpace ℂ E)‖ ^ 2 := by
      change ‖(eIso (S0.orthogonalProjectionOnto v) : EuclideanSpace ℂ E) +
          (gOrth (S0ᗮ.orthogonalProjectionOnto v) : EuclideanSpace ℂ E)‖ ^ 2 = _
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horthT
    have horthV :
        @inner ℂ _ _ (S0.orthogonalProjectionOnto v : EuclideanSpace ℂ E)
          (S0ᗮ.orthogonalProjectionOnto v : EuclideanSpace ℂ E) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (S0.orthogonalProjectionOnto v).2
        (S0ᗮ.orthogonalProjectionOnto v).2
    have hv_sum : (S0.orthogonalProjectionOnto v : EuclideanSpace ℂ E) +
        (S0ᗮ.orthogonalProjectionOnto v : EuclideanSpace ℂ E) = v := by
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.orthogonalProjectionOnto_orthogonal]
      simp
    have hsq2 : ‖v‖ ^ 2 =
        ‖(S0.orthogonalProjectionOnto v : EuclideanSpace ℂ E)‖ ^ 2 +
          ‖(S0ᗮ.orthogonalProjectionOnto v : EuclideanSpace ℂ E)‖ ^ 2 := by
      conv_lhs => rw [← hv_sum]
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horthV
    have hn1 : ‖(eIso (S0.orthogonalProjectionOnto v) : EuclideanSpace ℂ E)‖ =
        ‖(S0.orthogonalProjectionOnto v : EuclideanSpace ℂ E)‖ :=
      eIso.norm_map _
    have hn2 : ‖(gOrth (S0ᗮ.orthogonalProjectionOnto v) : EuclideanSpace ℂ E)‖ =
        ‖(S0ᗮ.orthogonalProjectionOnto v : EuclideanSpace ℂ E)‖ :=
      gOrth.norm_map _
    rw [hn1, hn2, ← hsq2] at hsq1
    nlinarith [norm_nonneg (T v), norm_nonneg v]
  let fT : EuclideanSpace ℂ E →ₗᵢ[ℂ] EuclideanSpace ℂ E := ⟨T, hT_norm⟩
  let bE := EuclideanSpace.basisFun E ℂ
  let Umat : Matrix E E ℂ := LinearMap.toMatrix bE.toBasis bE.toBasis T
  have hU_apply : ∀ v : EuclideanSpace ℂ E, Umat *ᵥ v.ofLp = (T v).ofLp := by
    intro v
    have h := LinearMap.toMatrix_mulVec_repr bE.toBasis bE.toBasis T v
    have hrepr (w : EuclideanSpace ℂ E) : ⇑(bE.toBasis.repr w) = w.ofLp := by
      funext i
      simp [bE]
    rw [hrepr, hrepr] at h
    exact h
  have hU_mem : Umat ∈ unitaryGroup E ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hinner : ∀ u v : EuclideanSpace ℂ E,
        star (Umat *ᵥ u.ofLp) ⬝ᵥ (Umat *ᵥ v.ofLp) = star u.ofLp ⬝ᵥ v.ofLp := by
      intro u v
      rw [hU_apply, hU_apply]
      have hTi : @inner ℂ _ _ (T u) (T v) = @inner ℂ _ _ u v := fT.inner_map_map u v
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hTi
    ext p q
    have h := hinner (ket p) (ket q)
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec] at h
    simpa [mulVec, dotProduct, ket_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose,
      eq_comm] using h
  refine ⟨⟨Umat, hU_mem⟩, fun ψ e x => ?_⟩
  have hmem : f0 ψ ∈ S0 := ⟨ψ, rfl⟩
  have hp1 : S0.orthogonalProjectionOnto (f0 ψ) = ⟨f0 ψ, hmem⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨f0 ψ, hmem⟩
  have hp2 : S0ᗮ.orthogonalProjectionOnto (f0 ψ) = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hmem
  have hTf0 : T (f0 ψ) = fV ψ := by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hp1, hp2, map_zero, Submodule.coe_zero,
      add_zero]
    change (fV.equivRange ((f0.equivRange).symm ⟨f0 ψ, hmem⟩) : EuclideanSpace ℂ E) = fV ψ
    have hsymm : (f0.equivRange).symm ⟨f0 ψ, hmem⟩ = ψ := by
      apply f0.equivRange.injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    rw [hsymm]
    rfl
  have hUψ := congrFun (hU_apply (f0 ψ)) (e, x)
  rw [hTf0] at hUψ
  exact hUψ

/-! ### Amplitude identity (`main.tex:231`) and Eq. `\label{hle}` projectors -/

/-- Amplitude rewriting identity (`main.tex:231`):
$\langle 0|^{\otimes n} (H^{\otimes n} U H^{\otimes n}) |+\rangle^{\otimes n} =
\langle +|^{\otimes n} U |0\rangle^{\otimes n}$. -/
theorem bra_zero_hadamard_conj_plus {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    star (ket (0 : Fin n → Bool)).ofLp ⬝ᵥ
        ((hadamardN n * U * hadamardN n) *ᵥ (plusState n).ofLp) =
      star (plusState n).ofLp ⬝ᵥ (U *ᵥ (ket (0 : Fin n → Bool)).ofLp) := by
  have h1 : hadamardN n *ᵥ (plusState n).ofLp = (ket (0 : Fin n → Bool)).ofLp :=
    hadamardN_mulVec_plusState n
  have h2 : star (ket (0 : Fin n → Bool)).ofLp ᵥ* hadamardN n = star (plusState n).ofLp := by
    have hH : hadamardN n *ᵥ (ket (0 : Fin n → Bool)).ofLp = (plusState n).ofLp := by
      rw [← h1, mulVec_mulVec, hadamardN_mul_self, one_mulVec]
    have hs := congrArg star hH
    rw [star_mulVec, (hadamardN_isHermitian n).eq] at hs
    exact hs
  calc
    star (ket (0 : Fin n → Bool)).ofLp ⬝ᵥ
        ((hadamardN n * U * hadamardN n) *ᵥ (plusState n).ofLp)
      = star (ket (0 : Fin n → Bool)).ofLp ⬝ᵥ
          (hadamardN n *ᵥ (U *ᵥ (hadamardN n *ᵥ (plusState n).ofLp))) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    _ = (star (ket (0 : Fin n → Bool)).ofLp ᵥ* hadamardN n) ⬝ᵥ
          (U *ᵥ (ket (0 : Fin n → Bool)).ofLp) := by
        rw [h1, dotProduct_mulVec]
    _ = star (plusState n).ofLp ⬝ᵥ (U *ᵥ (ket (0 : Fin n → Bool)).ofLp) := by
        rw [h2]

/-- Orthogonal projector $\Pi_X(\alpha) = I_e \otimes \frac{1}{2}(X \otimes Q_\alpha + I)$
for Eq. `\label{hle}` (`main.tex:212`). -/
noncomputable def pqcProjX (E : Type*) [DecidableEq E] (n : ℕ) (α : Fin n → Bool) :
    Matrix (E × (Bool × (Fin n → Bool))) (E × (Bool × (Fin n → Bool))) ℂ :=
  (1 : Matrix E E ℂ) ⊗ₖ ((2⁻¹ : ℂ) • (pauliX ⊗ₖ pauliXPow α + 1))

/-- Orthogonal projector $\Pi_{-Y}(\alpha) = I_e \otimes \frac{1}{2}((-Y) \otimes Q_\alpha + I)$
for the sharp sign-repaired Eq. `\label{hle}` (`main.tex:213`). -/
noncomputable def pqcProjNegY (E : Type*) [DecidableEq E] (n : ℕ) (α : Fin n → Bool) :
    Matrix (E × (Bool × (Fin n → Bool))) (E × (Bool × (Fin n → Bool))) ℂ :=
  (1 : Matrix E E ℂ) ⊗ₖ ((2⁻¹ : ℂ) • ((-pauliY) ⊗ₖ pauliXPow α + 1))

theorem pqcProjX_isHermitian (E : Type*) [DecidableEq E] (n : ℕ) (α : Fin n → Bool) :
    (pqcProjX E n α).IsHermitian := by
  rw [IsHermitian, pqcProjX, conjTranspose_kronecker, conjTranspose_one, conjTranspose_smul,
    conjTranspose_add, conjTranspose_kronecker, conjTranspose_one, pauliX_isHermitian.eq,
    (pauliXPow_isHermitian α).eq]
  have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
  rw [hstar]

theorem pqcProjX_mul_self (E : Type*) [Fintype E] [DecidableEq E] (n : ℕ) (α : Fin n → Bool) :
    pqcProjX E n α * pqcProjX E n α = pqcProjX E n α := by
  rw [pqcProjX, ← mul_kronecker_mul, Matrix.mul_one]
  congr 1
  have hsq : (pauliX ⊗ₖ pauliXPow α) * (pauliX ⊗ₖ pauliXPow α) = 1 := by
    rw [← mul_kronecker_mul, pauliX_mul_self, pauliXPow_mul_self, one_kronecker_one]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, hsq]
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem pqcProjNegY_isHermitian (E : Type*) [DecidableEq E] (n : ℕ) (α : Fin n → Bool) :
    (pqcProjNegY E n α).IsHermitian := by
  rw [IsHermitian, pqcProjNegY, conjTranspose_kronecker, conjTranspose_one, conjTranspose_smul,
    conjTranspose_add, conjTranspose_kronecker, conjTranspose_neg, conjTranspose_one,
    pauliY_isHermitian.eq, (pauliXPow_isHermitian α).eq]
  have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
  rw [hstar]

theorem pqcProjNegY_mul_self (E : Type*) [Fintype E] [DecidableEq E] (n : ℕ) (α : Fin n → Bool) :
    pqcProjNegY E n α * pqcProjNegY E n α = pqcProjNegY E n α := by
  rw [pqcProjNegY, ← mul_kronecker_mul, Matrix.mul_one]
  congr 1
  have hsq : ((-pauliY) ⊗ₖ pauliXPow α) * ((-pauliY) ⊗ₖ pauliXPow α) = 1 := by
    rw [← mul_kronecker_mul, neg_mul_neg, pauliY_mul_self, pauliXPow_mul_self, one_kronecker_one]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, hsq]
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private theorem amp_scale_factor (n k : ℕ) :
    2 * Real.sqrt (2 ^ n) * ((2⁻¹ : ℝ) * (2 : ℝ) ^ (-((k : ℝ) / 2))) =
      (2 : ℝ) ^ (((n : ℝ) - (k : ℝ)) / 2) := by
  have hsqrt : Real.sqrt (2 ^ n) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rw [hsqrt]
  calc
    2 * (2 : ℝ) ^ ((n : ℝ) / 2) * (2⁻¹ * (2 : ℝ) ^ (-((k : ℝ) / 2)))
      = (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-((k : ℝ) / 2)) := by ring
    _ = (2 : ℝ) ^ ((n : ℝ) / 2 + -((k : ℝ) / 2)) :=
        (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
    _ = (2 : ℝ) ^ (((n : ℝ) - (k : ℝ)) / 2) := by congr 1; ring

/-- Exact expectation values of `pqcProjX` and `pqcProjNegY` on the Stinespring purification of
`compilePQCChannel U` applied to $|+\rangle^{\otimes (n+1)}$ (`main.tex:212-213, 231`). -/
theorem pqc_purification_proj_expects {n : ℕ} {U : Circuit n}
    (hU : U.IsOver pqcUniversalGateSet) :
    let C := compilePQCChannel U
    let P_S := stinespringPurification C (plusStateAnc n)
    let k := hadamardGateCount U
    let c : ℂ := star (plusState n).ofLp ⬝ᵥ
      ((U.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ (ket (0 : Fin n → Bool)).ofLp)
    (star P_S.ofLp ⬝ᵥ (pqcProjX (Fin C.numKraus) n 0 *ᵥ P_S.ofLp)).re =
        (1 + (2 : ℝ) ^ (((n : ℝ) - (k : ℝ)) / 2) * c.re) / 2 ∧
      (star P_S.ofLp ⬝ᵥ (pqcProjNegY (Fin C.numKraus) n 0 *ᵥ P_S.ofLp)).re =
        (1 + (2 : ℝ) ^ (((n : ℝ) - (k : ℝ)) / 2) * c.im) / 2 := by
  intro C P_S k c
  let V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    hadamardN n * (U.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * hadamardN n
  have hC : IsPQCOp C V ((2 : ℝ) ^ (-((k : ℝ) / 2))) := isPQCOp_compilePQCChannel hU
  have hρ₀ : IsNDME (pureState (plusStateAnc n)) (pauliEncode (plusState n)) (2⁻¹ : ℝ) := by
    simpa [one_div] using isNDME_pureState_plusState n
  have hndme := hC.apply_pauliEncode hρ₀
  have hpur : partialTraceLeft (pureState P_S) = C.apply (pureState (plusStateAnc n)) :=
    partialTraceLeft_stinespringPurification C (plusStateAnc n)
  have hV0 : (WithLp.toLp 2 (V *ᵥ (plusState n).ofLp)).ofLp 0 = c := by
    have hket : (WithLp.toLp 2 (V *ᵥ (plusState n).ofLp)).ofLp 0 =
        star (ket (0 : Fin n → Bool)).ofLp ⬝ᵥ (V *ᵥ (plusState n).ofLp) := by
      simp [dotProduct, ket_apply]
    rw [hket]
    dsimp only [V, c]
    exact bra_zero_hadamard_conj_plus (U.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  have hX := (purification_expect_pauliX hpur hndme 0).1
  have hY := (purification_expect_neg_pauliY hpur hndme 0).1
  rw [hV0, amp_scale_factor] at hX hY
  have hprojX : pqcProjX (Fin C.numKraus) n 0 =
      (2⁻¹ : ℂ) • ((1 : Matrix (Fin C.numKraus) _ ℂ) ⊗ₖ
        (pauliX ⊗ₖ pauliXPow (0 : Fin n → Bool) + 1)) := by
    rw [pqcProjX, kronecker_smul]
  have hprojY : pqcProjNegY (Fin C.numKraus) n 0 =
      (2⁻¹ : ℂ) • ((1 : Matrix (Fin C.numKraus) _ ℂ) ⊗ₖ
        ((-pauliY) ⊗ₖ pauliXPow (0 : Fin n → Bool) + 1)) := by
    rw [pqcProjNegY, kronecker_smul]
  constructor
  · rw [hprojX, smul_mulVec, dotProduct_smul, hX, smul_eq_mul]
    have : ((2⁻¹ : ℂ) * ((1 + (2 : ℝ) ^ (((n : ℝ) - (k : ℝ)) / 2) * c.re : ℝ) : ℂ)).re =
        (1 + (2 : ℝ) ^ (((n : ℝ) - (k : ℝ)) / 2) * c.re) / 2 := by
      rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    exact this
  · rw [hprojY, smul_mulVec, dotProduct_smul, hY, smul_eq_mul]
    have : ((2⁻¹ : ℂ) * ((1 + (2 : ℝ) ^ (((n : ℝ) - (k : ℝ)) / 2) * c.im : ℝ) : ℂ)).re =
        (1 + (2 : ℝ) ^ (((n : ℝ) - (k : ℝ)) / 2) * c.im) / 2 := by
      rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    exact this

/-! ### Theorem 2: Estimating $\langle +|^{\otimes n} U |0\rangle^{\otimes n}$ -/

/-- Explicit QAE phase-grid size $M(n, k, \epsilon) = \max(1, \lceil 2\pi \cdot 2^{-(n-k)/2}
\epsilon^{-1} \rceil)$ for Theorem 2. -/
noncomputable def pqcAmpQueryCount (n k : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (2 * Real.pi * (2 : ℝ) ^ (-(((n : ℝ) - (k : ℝ)) / 2)) * ε⁻¹))

instance pqcAmpQueryCount_neZero (n k : ℕ) (ε : ℝ) : NeZero (pqcAmpQueryCount n k ε) :=
  ⟨by unfold pqcAmpQueryCount; omega⟩

/-- Amplitude estimator $\hat{c}(y) = (2\sin^2(\pi y / M) - 1) \cdot 2^{-(n-k)/2}$ extracted from
a QAE outcome `y : ZMod M`. -/
noncomputable def pqcAmpEstimate (n k M : ℕ) (y : ZMod M) : ℝ :=
  (2 * qaeEstimate M y - 1) * (2 : ℝ) ^ (-(((n : ℝ) - (k : ℝ)) / 2))

theorem pqcAmpQueryCount_le (n k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (pqcAmpQueryCount n k ε : ℝ) ≤
      2 * Real.pi * (2 : ℝ) ^ (-(((n : ℝ) - (k : ℝ)) / 2)) * ε⁻¹ + 1 := by
  unfold pqcAmpQueryCount
  set x : ℝ := 2 * Real.pi * (2 : ℝ) ^ (-(((n : ℝ) - (k : ℝ)) / 2)) * ε⁻¹
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hceil : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have h1 : (1 : ℝ) ≤ x + 1 := by linarith
  exact_mod_cast (max_le (by linarith : (1 : ℝ) ≤ x + 1) (le_of_lt hceil))

/-- **Theorem 2 (Estimating $\langle +|^{\otimes n} U |0\rangle^{\otimes n}$,
`main.tex:234-238`)**:
When $U$ is an $n$-qubit quantum circuit over $\{H, S_g, T, \mathrm{CNOT}\}$ with $k$ Hadamard
gates and $V = H^{\otimes n} U H^{\otimes n}$, for any $\epsilon > 0$:
1. PQC compiles $V$ into a sequence of `U.length` elementary local block-diagonal channels
   (each with at most $4$ Kraus operators on at most $2$ data wires, hence admitting a local
   Stinespring unitary dilation via `exists_local_unitary_dilation`).
2. Running BHMT quantum amplitude estimation on the purification $|P_S\rangle$ of
   `compilePQCChannel U` with $M = \mathrm{pqcAmpQueryCount}(n, k, \epsilon) \le
   2\pi \cdot 2^{-(n-k)/2}\epsilon^{-1} + 1$ grid points ($M - 1$ controlled Grover iterates)
   estimates both $\mathrm{Re}[\langle +|^{\otimes n} U |0\rangle^{\otimes n}]$ and
   $\mathrm{Im}[\langle +|^{\otimes n} U |0\rangle^{\otimes n}]$ to additive error $\le \epsilon$,
   each with success probability at least $8 / \pi^2 > 4 / 5$. -/
theorem theorem_amplitude_estimation {n : ℕ} {U : Circuit n}
    (hU : U.IsOver pqcUniversalGateSet) {ε : ℝ} (hε : 0 < ε) :
    let C := compilePQCChannel U
    let P_S := stinespringPurification C (plusStateAnc n)
    let k := hadamardGateCount U
    let M := pqcAmpQueryCount n k ε
    let c : ℂ := star (plusState n).ofLp ⬝ᵥ
      ((U.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ (ket (0 : Fin n → Bool)).ofLp)
    (compilePQCChannelSeq U).length = U.length ∧
      (∀ G ∈ compilePQCChannelSeq U, G.numKraus ≤ 4) ∧
      (M : ℝ) ≤ 2 * Real.pi * (2 : ℝ) ^ (-(((n : ℝ) - (k : ℝ)) / 2)) * ε⁻¹ + 1 ∧
      (4 / 5 : ℝ) < 8 / Real.pi ^ 2 ∧
      8 / Real.pi ^ 2 ≤
        ∑ y ∈ Finset.univ.filter (fun y : ZMod M => |pqcAmpEstimate n k M y - c.re| ≤ ε),
          qaeProb M P_S (pqcProjX (Fin C.numKraus) n 0) y ∧
      8 / Real.pi ^ 2 ≤
        ∑ y ∈ Finset.univ.filter (fun y : ZMod M => |pqcAmpEstimate n k M y - c.im| ≤ ε),
          qaeProb M P_S (pqcProjNegY (Fin C.numKraus) n 0) y := by
  intro C P_S k M c
  have hP_norm : ‖P_S‖ = 1 := norm_stinespringPurification C (norm_plusStateAnc n)
  obtain ⟨hExpX, hExpY⟩ := pqc_purification_proj_expects hU
  have hQAE_X := bhmt_amplitude_estimation M hP_norm
    (pqcProjX_isHermitian (Fin C.numKraus) n 0) (pqcProjX_mul_self (Fin C.numKraus) n 0)
  have hQAE_Y := bhmt_amplitude_estimation M hP_norm
    (pqcProjNegY_isHermitian (Fin C.numKraus) n 0) (pqcProjNegY_mul_self (Fin C.numKraus) n 0)
  let A : ℝ := (2 : ℝ) ^ (((n : ℝ) - (k : ℝ)) / 2)
  let Ainv : ℝ := (2 : ℝ) ^ (-(((n : ℝ) - (k : ℝ)) / 2))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hAinv_pos : 0 < Ainv := by dsimp [Ainv]; positivity
  have hAAinv : A * Ainv = 1 := by
    dsimp [A, Ainv]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  have hM_ge : 2 * Real.pi * Ainv * ε⁻¹ ≤ (M : ℝ) := by
    have h1 : 2 * Real.pi * Ainv * ε⁻¹ ≤ (Nat.ceil (2 * Real.pi * Ainv * ε⁻¹) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (2 * Real.pi * Ainv * ε⁻¹) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (2 * Real.pi * Ainv * ε⁻¹))
    exact le_trans h1 h2
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have herr_bound : 2 * Ainv * (Real.pi / (M : ℝ)) ≤ ε := by
    have h1 : 2 * Real.pi * Ainv ≤ (M : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right hM_ge (le_of_lt hε)
      rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hε), mul_one] at this
    rw [show 2 * Ainv * (Real.pi / (M : ℝ)) = (2 * Real.pi * Ainv) / (M : ℝ) by ring,
      div_le_iff₀ hM_pos]
    linarith
  have hsub (val : ℝ) (y : ZMod M)
      (hy : |qaeEstimate M y - (1 + A * val) / 2| ≤ Real.pi / (M : ℝ)) :
      |pqcAmpEstimate n k M y - val| ≤ ε := by
    have hid : pqcAmpEstimate n k M y - val = 2 * Ainv * (qaeEstimate M y - (1 + A * val) / 2) := by
      dsimp only [pqcAmpEstimate]
      change (2 * qaeEstimate M y - 1) * Ainv - val =
        2 * Ainv * (qaeEstimate M y - (1 + A * val) / 2)
      linear_combination -val * hAAinv.symm
    rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 2 * Ainv)]
    exact le_trans (mul_le_mul_of_nonneg_left hy (by positivity)) herr_bound
  refine ⟨compilePQCChannelSeq_length U, compilePQCChannelSeq_numKraus_le hU,
    pqcAmpQueryCount_le n k hε, hQAE_X.1, ?_, ?_⟩
  · refine le_trans hQAE_X.2 (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
      (fun y _ _ => qaeProb_nonneg M P_S (pqcProjX (Fin C.numKraus) n 0) y))
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, hsub c.re y ?_⟩
    dsimp only [A, C, P_S, k, c] at hy ⊢
    rw [← hExpX]
    exact hy.2
  · refine le_trans hQAE_Y.2 (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
      (fun y _ _ => qaeProb_nonneg M P_S (pqcProjNegY (Fin C.numKraus) n 0) y))
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, hsub c.im y ?_⟩
    dsimp only [A, C, P_S, k, c] at hy ⊢
    rw [← hExpY]
    exact hy.2

/-- Asymptotic $\mathcal{O}(2^{-(n-k)/2}\epsilon^{-1})$ query-complexity bound of Theorem 2
(`main.tex:236`) over any parameter family `(n, k, ε)` in the nontrivial query regime
$2^{-(n-k)/2}\epsilon^{-1} \ge 1$. -/
theorem theorem_amplitude_estimation_isBigO {ι : Type*} {l : Filter ι}
    (n k : ι → ℕ) (ε : ι → ℝ)
    (hε : ∀ᶠ i in l, 0 < ε i)
    (hnontriv : ∀ᶠ i in l, 1 ≤ (2 : ℝ) ^ (-(((n i : ℝ) - (k i : ℝ)) / 2)) * (ε i)⁻¹) :
    (fun i => (pqcAmpQueryCount (n i) (k i) (ε i) : ℝ)) =O[l]
      (fun i => (2 : ℝ) ^ (-(((n i : ℝ) - (k i : ℝ)) / 2)) * (ε i)⁻¹) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * Real.pi + 1, ?_⟩
  filter_upwards [hε, hnontriv] with i hεi hge
  have hle := pqcAmpQueryCount_le (n i) (k i) hεi
  have hnn_lhs : 0 ≤ (pqcAmpQueryCount (n i) (k i) (ε i) : ℝ) := Nat.cast_nonneg _
  have hnn_rhs : 0 ≤ (2 : ℝ) ^ (-(((n i : ℝ) - (k i : ℝ)) / 2)) * (ε i)⁻¹ := by positivity
  rw [Real.norm_of_nonneg hnn_lhs, Real.norm_of_nonneg hnn_rhs]
  nlinarith

end Papers.arxiv_2412_03109
