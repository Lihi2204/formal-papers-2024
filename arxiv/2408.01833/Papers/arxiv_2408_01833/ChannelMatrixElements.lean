module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Motta, Kevin J. Sung, James Shee,
   "Quantum algorithms for the variational optimization of correlated electronic states with
   stochastic reconfiguration and the linear method", arXiv:2408.01833,
   https://arxiv.org/abs/2408.01833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2408_01833.PauliChannels
public import Papers.arxiv_2408_01833.ShiftRules

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_01833.LUCJ

/-!
# Channel-Based Overlap and Hamiltonian Matrix Elements (Sections IV.B & IV.C)

This module formalizes the ancilla-free channel formulas for the overlap matrix elements
`⟨Ψ | Ψ^g⟩`, `⟨Ψ^g | Ψ^g⟩`, `⟨Ψ^h | Ψ^g⟩` (`main.tex`,
lines 444–464, Eq. `eq:s_matrix`) and the Hamiltonian matrix elements `⟨Ψ^h | Ĥ | Ψ^g⟩`
(`main.tex`, lines 493–520) of Motta, Sung, and Shee (`arXiv:2408.01833`).

## Main results

* `Papers.arxiv_2408_01833.inner_eq_trace_pureState`: trace representation
  `⟨φ | A | φ⟩ = Tr[A |φ⟩⟨φ|]` linking `EuclideanSpace` inner products to `Cslib.Quantum.pureState`.
* `Papers.arxiv_2408_01833.inner_circuitState_deriv`:
  `⟨Ψ | Ψ^g⟩ = i ⟨Φ_g | B_g | Φ_g⟩` (`main.tex:447`).
* `Papers.arxiv_2408_01833.inner_circuitDeriv_self`:
  `⟨Ψ^g | Ψ^g⟩ = ⟨Φ_g | B_g² | Φ_g⟩` (`main.tex:448`).
* `Papers.arxiv_2408_01833.inner_circuitDeriv_eq_trace`,
  `Papers.arxiv_2408_01833.inner_circuitDeriv_eq_channel_sum`: Eq. `eq:s_matrix`
  (`main.tex:449–464`), expressing `⟨Ψ^h | Ψ^g⟩` (`g ≤ h`) via `pauliChannel` and `leftMulCoeff`.
* `Papers.arxiv_2408_01833.hamiltonian_circuitDeriv_eq_trace`,
  `Papers.arxiv_2408_01833.hamiltonian_circuitDeriv_eq_channel_sum`: repaired Section IV.C
  identities (`main.tex:499–519`), using the correct slice `U_{g+1}^h` and double channel
  composition with `leftMulCoeff` and `rightMulCoeff`.
* `Papers.arxiv_2408_01833.source_hamiltonian_slice_index_counterexample`: explicit 2-qubit
  1-gate witness (`U₀ = gateXXYY (π / 8)`, `|Φ₀⟩ = |01⟩`, `Ĥ = Z ⊗ I`) proving that the literal
  `U_g^h` index in `main.tex:503, 513–515` differs from `⟨Ψ^0 | Ĥ | Ψ^0⟩`.
-/

public section

namespace Papers.arxiv_2408_01833

open Complex Matrix Finset
open Cslib.Quantum (pureState densityConj ket pauliZ)

section TraceBridges

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace identity `⟨φ | A | φ⟩ = Tr[A |φ⟩⟨φ|]` for any matrix `A` and vector `φ`. -/
theorem inner_eq_trace_pureState (A : Matrix ι ι ℂ) (φ : EuclideanSpace ℂ ι) :
    inner ℂ φ (A.toEuclideanLin φ) = (A * pureState φ).trace := by
  rw [PiLp.inner_apply, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, starRingEnd_apply, toEuclideanLin_ofLp, Matrix.diag_apply,
    Matrix.mul_apply, Cslib.Quantum.pureState_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma inner_toEuclideanLin_mul (M N : Matrix ι ι ℂ) (φ : EuclideanSpace ℂ ι) :
    inner ℂ (M.toEuclideanLin φ) (N.toEuclideanLin φ) =
      inner ℂ φ ((Mᴴ * N).toEuclideanLin φ) := by
  have hadj : M.toEuclideanLin.adjoint = Mᴴ.toEuclideanLin :=
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M).symm
  rw [← LinearMap.adjoint_inner_right, hadj, ← toEuclideanLin_mul]

private lemma circuitRange_conjTranspose_mul_self {G : ℕ} {B : Fin G → Matrix ι ι ℂ}
    (hB : ∀ g, (B g).IsHermitian) (α : Fin G → ℝ) (a b : ℕ) :
    (circuitRange (gateFamily B α) a b)ᴴ * circuitRange (gateFamily B α) a b = 1 := by
  have hm := circuitRange_mem_unitaryGroup
    (U := gateFamily B α)
    (fun k ↦ by rw [gateFamily_apply]; exact exp_I_smul_mem_unitaryGroup (hB k) (α k)) a b
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hm

end TraceBridges

section OverlapChannelFormulas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Section IV.B (`main.tex:447`): `⟨Ψ | Ψ^g⟩ = i ⟨Φ_g | B_g | Φ_g⟩`. -/
theorem inner_circuitState_deriv {G : ℕ} {B : Fin G → Matrix ι ι ℂ}
    (hB : ∀ g, (B g).IsHermitian) (α : Fin G → ℝ) (φ₀ : EuclideanSpace ℂ ι) (g : Fin G) :
    inner ℂ (circuitState B α φ₀) (circuitDerivState B α φ₀ g) =
      I * inner ℂ (circuitPrefixState B α φ₀ g)
        ((B g).toEuclideanLin (circuitPrefixState B α φ₀ g)) := by
  have hΨ : circuitState B α φ₀ =
      (circuitRange (gateFamily B α) (g.val + 1) G).toEuclideanLin
        (circuitPrefixState B α φ₀ g) := by
    rw [circuitState_eq, circuitUnitary_eq, circuitPrefixState_eq,
      circuitRange_split (gateFamily B α) (Nat.zero_le (g.val + 1)) g.isLt, toEuclideanLin_mul]
  rw [hΨ, circuitDerivState_eq, inner_toEuclideanLin_mul]
  have hmat : (circuitRange (gateFamily B α) (g.val + 1) G)ᴴ *
      (circuitRange (gateFamily B α) (g.val + 1) G * (I • B g)) = I • B g := by
    rw [← mul_assoc, circuitRange_conjTranspose_mul_self hB α (g.val + 1) G, one_mul]
  rw [hmat, map_smul, LinearMap.smul_apply, inner_smul_right]

/-- Section IV.B (`main.tex:448`): `⟨Ψ^g | Ψ^g⟩ = ⟨Φ_g | B_g² | Φ_g⟩`. -/
theorem inner_circuitDeriv_self {G : ℕ} {B : Fin G → Matrix ι ι ℂ}
    (hB : ∀ g, (B g).IsHermitian) (α : Fin G → ℝ) (φ₀ : EuclideanSpace ℂ ι) (g : Fin G) :
    inner ℂ (circuitDerivState B α φ₀ g) (circuitDerivState B α φ₀ g) =
      inner ℂ (circuitPrefixState B α φ₀ g)
        ((B g * B g).toEuclideanLin (circuitPrefixState B α φ₀ g)) := by
  rw [circuitDerivState_eq, inner_toEuclideanLin_mul]
  have hmat : (circuitRange (gateFamily B α) (g.val + 1) G * (I • B g))ᴴ *
      (circuitRange (gateFamily B α) (g.val + 1) G * (I • B g)) = B g * B g := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, (hB g).eq, star_def, Complex.conj_I]
    calc ((-I) • B g) * (circuitRange (gateFamily B α) (g.val + 1) G)ᴴ *
          (circuitRange (gateFamily B α) (g.val + 1) G * (I • B g))
        = ((-I) • B g) * (((circuitRange (gateFamily B α) (g.val + 1) G)ᴴ *
            circuitRange (gateFamily B α) (g.val + 1) G) * (I • B g)) := by
          simp only [mul_assoc]
      _ = ((-I) • B g) * (I • B g) := by
          rw [circuitRange_conjTranspose_mul_self hB α (g.val + 1) G, one_mul]
      _ = B g * B g := by
          simp only [smul_mul_smul_comm, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [hmat]

/-- Section IV.B (`main.tex:449`): for `g ≤ h`,
`⟨Ψ^h | Ψ^g⟩ = Tr[B_h U_{g+1}^h B_g |Φ_g⟩⟨Φ_g| (U_{g+1}^h)ᴴ]`. -/
theorem inner_circuitDeriv_eq_trace {G : ℕ} {B : Fin G → Matrix ι ι ℂ}
    (hB : ∀ g, (B g).IsHermitian) (α : Fin G → ℝ) (φ₀ : EuclideanSpace ℂ ι)
    {g h : Fin G} (hgh : g.val ≤ h.val) :
    inner ℂ (circuitDerivState B α φ₀ h) (circuitDerivState B α φ₀ g) =
      (B h * circuitRange (gateFamily B α) (g.val + 1) (h.val + 1) * B g *
        pureState (circuitPrefixState B α φ₀ g) *
        (circuitRange (gateFamily B α) (g.val + 1) (h.val + 1))ᴴ).trace := by
  let Umid := circuitRange (gateFamily B α) (g.val + 1) (h.val + 1)
  let Usuf := circuitRange (gateFamily B α) (h.val + 1) G
  have hΦh : circuitPrefixState B α φ₀ h =
      Umid.toEuclideanLin (circuitPrefixState B α φ₀ g) := by
    rw [circuitPrefixState_eq, circuitPrefixState_eq,
      circuitRange_split (gateFamily B α) (Nat.zero_le (g.val + 1)) (by omega), toEuclideanLin_mul]
  have hdΨh : circuitDerivState B α φ₀ h =
      (Usuf * (I • B h) * Umid).toEuclideanLin (circuitPrefixState B α φ₀ g) := by
    rw [circuitDerivState_eq, hΦh, ← toEuclideanLin_mul]
  have hdΨg : circuitDerivState B α φ₀ g =
      (Usuf * Umid * (I • B g)).toEuclideanLin (circuitPrefixState B α φ₀ g) := by
    rw [circuitDerivState_eq,
      circuitRange_split (gateFamily B α) (by omega : g.val + 1 ≤ h.val + 1) h.isLt]
  rw [hdΨh, hdΨg, inner_toEuclideanLin_mul, inner_eq_trace_pureState]
  have hmat : (Usuf * (I • B h) * Umid)ᴴ * (Usuf * Umid * (I • B g)) =
      Umidᴴ * B h * Umid * B g := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      (hB h).eq, star_def, Complex.conj_I]
    calc Umidᴴ * (((-I) • B h) * Usufᴴ) * (Usuf * Umid * (I • B g))
        = Umidᴴ * (((-I) • B h) * ((Usufᴴ * Usuf) * (Umid * (I • B g)))) := by
          simp only [mul_assoc]
      _ = Umidᴴ * (((-I) • B h) * (Umid * (I • B g))) := by
          rw [circuitRange_conjTranspose_mul_self hB α (h.val + 1) G, one_mul]
      _ = Umidᴴ * B h * Umid * B g := by
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
            one_smul, mul_assoc]
  rw [hmat, show Umidᴴ * B h * Umid * B g * pureState (circuitPrefixState B α φ₀ g) =
    Umidᴴ * (B h * Umid * B g * pureState (circuitPrefixState B α φ₀ g)) by simp only [mul_assoc],
    Matrix.trace_mul_comm]

/-- Section IV.B Eq. `eq:s_matrix` (`main.tex:460–464`): expanding `B_g = ∑_ℓ b^g_ℓ σ^g_ℓ` and
`B_h = ∑_m b^h_m σ^h_m` in Pauli involutions and applying Appendix A's left-multiplication
channel identity yields
`⟨Ψ^h | Ψ^g⟩ = ∑_{ℓ,m,d} b^g_ℓ b^h_m L_d Tr[σ^h_m U_{g+1}^h 𝒢_{σ^g_ℓ,d}[|Φ_g⟩⟨Φ_g|]
  (U_{g+1}^h)ᴴ]`. -/
theorem inner_circuitDeriv_eq_channel_sum {G m_g m_h : ℕ} {B : Fin G → Matrix ι ι ℂ}
    (hB : ∀ k, (B k).IsHermitian) (α : Fin G → ℝ) (φ₀ : EuclideanSpace ℂ ι)
    {g h : Fin G} (hgh : g.val ≤ h.val)
    {bg : Fin m_g → ℝ} {σg : Fin m_g → Matrix ι ι ℂ}
    {bh : Fin m_h → ℝ} {σh : Fin m_h → Matrix ι ι ℂ}
    (hBg : B g = ∑ ℓ : Fin m_g, (bg ℓ : ℂ) • σg ℓ)
    (hBh : B h = ∑ m : Fin m_h, (bh m : ℂ) • σh m)
    (hσg : ∀ ℓ, σg ℓ * σg ℓ = 1) :
    inner ℂ (circuitDerivState B α φ₀ h) (circuitDerivState B α φ₀ g) =
      ∑ ℓ : Fin m_g, ∑ m : Fin m_h, ∑ d : Fin 4,
        ((bg ℓ * bh m : ℝ) : ℂ) * leftMulCoeff d *
          (σh m * densityConj (circuitRange (gateFamily B α) (g.val + 1) (h.val + 1))
            (pauliChannel (σg ℓ) d (pureState (circuitPrefixState B α φ₀ g)))).trace := by
  let Umid := circuitRange (gateFamily B α) (g.val + 1) (h.val + 1)
  let ρ := pureState (circuitPrefixState B α φ₀ g)
  rw [inner_circuitDeriv_eq_trace hB α φ₀ hgh]
  change (B h * Umid * B g * ρ * Umidᴴ).trace = _
  have hexp : B h * Umid * B g * ρ * Umidᴴ =
      ∑ ℓ : Fin m_g, ∑ m : Fin m_h,
        ((bg ℓ * bh m : ℝ) : ℂ) • (σh m * Umid * σg ℓ * ρ * Umidᴴ) := by
    rw [hBg, hBh]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum,
      smul_smul, Complex.ofReal_mul]
  rw [hexp, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  have hmul : σh m * Umid * σg ℓ * ρ * Umidᴴ =
      ∑ d : Fin 4, leftMulCoeff d •
        (σh m * densityConj Umid (pauliChannel (σg ℓ) d ρ)) := by
    rw [show σh m * Umid * σg ℓ * ρ * Umidᴴ = σh m * Umid * (σg ℓ * ρ) * Umidᴴ by
      simp only [mul_assoc], left_mul_eq_sum_pauliChannel (hσg ℓ) ρ]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      Cslib.Quantum.densityConj_apply, mul_assoc]
  rw [hmul, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  ring

end OverlapChannelFormulas

section HamiltonianChannelFormulas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Repaired Section IV.C trace identity (`main.tex:499–504`, repairing `U_g^h` to `U_{g+1}^h`):
for `g ≤ h`,
`⟨Ψ^h | Ĥ | Ψ^g⟩ = Tr[Ĥ U_{h+1}^{G-1} (U_{g+1}^h B_g |Φ_g⟩⟨Φ_g| (U_{g+1}^h)ᴴ B_h)
  (U_{h+1}^{G-1})ᴴ]`. -/
theorem hamiltonian_circuitDeriv_eq_trace {G : ℕ} {B : Fin G → Matrix ι ι ℂ}
    (hB : ∀ k, (B k).IsHermitian) (H : Matrix ι ι ℂ) (α : Fin G → ℝ)
    (φ₀ : EuclideanSpace ℂ ι) {g h : Fin G} (hgh : g.val ≤ h.val) :
    inner ℂ (circuitDerivState B α φ₀ h) (H.toEuclideanLin (circuitDerivState B α φ₀ g)) =
      (H * densityConj (circuitRange (gateFamily B α) (h.val + 1) G)
        (circuitRange (gateFamily B α) (g.val + 1) (h.val + 1) * B g *
          pureState (circuitPrefixState B α φ₀ g) *
          (circuitRange (gateFamily B α) (g.val + 1) (h.val + 1))ᴴ * B h)).trace := by
  let Umid := circuitRange (gateFamily B α) (g.val + 1) (h.val + 1)
  let Usuf := circuitRange (gateFamily B α) (h.val + 1) G
  let ρ := pureState (circuitPrefixState B α φ₀ g)
  have hΦh : circuitPrefixState B α φ₀ h =
      Umid.toEuclideanLin (circuitPrefixState B α φ₀ g) := by
    rw [circuitPrefixState_eq, circuitPrefixState_eq,
      circuitRange_split (gateFamily B α) (Nat.zero_le (g.val + 1)) (by omega), toEuclideanLin_mul]
  have hdΨh : circuitDerivState B α φ₀ h =
      (Usuf * (I • B h) * Umid).toEuclideanLin (circuitPrefixState B α φ₀ g) := by
    rw [circuitDerivState_eq, hΦh, ← toEuclideanLin_mul]
  have hdΨg : H.toEuclideanLin (circuitDerivState B α φ₀ g) =
      (H * (Usuf * Umid * (I • B g))).toEuclideanLin (circuitPrefixState B α φ₀ g) := by
    rw [circuitDerivState_eq,
      circuitRange_split (gateFamily B α) (by omega : g.val + 1 ≤ h.val + 1) h.isLt,
      ← toEuclideanLin_mul]
  rw [hdΨh, hdΨg, inner_toEuclideanLin_mul, inner_eq_trace_pureState]
  have hmat : (Usuf * (I • B h) * Umid)ᴴ * (H * (Usuf * Umid * (I • B g))) =
      Umidᴴ * B h * Usufᴴ * H * Usuf * Umid * B g := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      (hB h).eq, star_def, Complex.conj_I]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul, mul_assoc]
  rw [hmat, Cslib.Quantum.densityConj_apply]
  calc (Umidᴴ * B h * Usufᴴ * H * Usuf * Umid * B g * ρ).trace
      = ((Umidᴴ * B h * Usufᴴ) * (H * Usuf * Umid * B g * ρ)).trace := by
        simp only [mul_assoc]
    _ = ((H * Usuf * Umid * B g * ρ) * (Umidᴴ * B h * Usufᴴ)).trace :=
        Matrix.trace_mul_comm _ _
    _ = (H * (Usuf * (Umid * B g * ρ * Umidᴴ * B h) * Usufᴴ)).trace := by
        simp only [mul_assoc]

/-- Repaired Section IV.C double-channel identity (`main.tex:509–519`, repairing `U_g^h` to
`U_{g+1}^h` and using repaired Appendix A coefficients `L_d, R_f`): for `g ≤ h`,
`⟨Ψ^h | Ĥ | Ψ^g⟩ = ∑_{ℓ,m,d,f} b^g_ℓ b^h_m L_d R_f Tr[Ĥ U_{h+1}^{G-1} 𝒢_{σ^h_m,f}[U_{g+1}^h
  𝒢_{σ^g_ℓ,d}[|Φ_g⟩⟨Φ_g|] (U_{g+1}^h)ᴴ] (U_{h+1}^{G-1})ᴴ]`. -/
theorem hamiltonian_circuitDeriv_eq_channel_sum {G m_g m_h : ℕ} {B : Fin G → Matrix ι ι ℂ}
    (hB : ∀ k, (B k).IsHermitian) (H : Matrix ι ι ℂ) (α : Fin G → ℝ)
    (φ₀ : EuclideanSpace ℂ ι) {g h : Fin G} (hgh : g.val ≤ h.val)
    {bg : Fin m_g → ℝ} {σg : Fin m_g → Matrix ι ι ℂ}
    {bh : Fin m_h → ℝ} {σh : Fin m_h → Matrix ι ι ℂ}
    (hBg : B g = ∑ ℓ : Fin m_g, (bg ℓ : ℂ) • σg ℓ)
    (hBh : B h = ∑ m : Fin m_h, (bh m : ℂ) • σh m)
    (hσg : ∀ ℓ, σg ℓ * σg ℓ = 1) (hσh : ∀ m, σh m * σh m = 1) :
    inner ℂ (circuitDerivState B α φ₀ h) (H.toEuclideanLin (circuitDerivState B α φ₀ g)) =
      ∑ ℓ : Fin m_g, ∑ m : Fin m_h, ∑ d : Fin 4, ∑ f : Fin 4,
        ((bg ℓ * bh m : ℝ) : ℂ) * leftMulCoeff d * rightMulCoeff f *
          (H * densityConj (circuitRange (gateFamily B α) (h.val + 1) G)
            (pauliChannel (σh m) f
              (densityConj (circuitRange (gateFamily B α) (g.val + 1) (h.val + 1))
                (pauliChannel (σg ℓ) d (pureState (circuitPrefixState B α φ₀ g)))))).trace := by
  let Umid := circuitRange (gateFamily B α) (g.val + 1) (h.val + 1)
  let Usuf := circuitRange (gateFamily B α) (h.val + 1) G
  let ρ := pureState (circuitPrefixState B α φ₀ g)
  rw [hamiltonian_circuitDeriv_eq_trace hB H α φ₀ hgh]
  change (H * densityConj Usuf (Umid * B g * ρ * Umidᴴ * B h)).trace = _
  have hexp : H * densityConj Usuf (Umid * B g * ρ * Umidᴴ * B h) =
      ∑ ℓ : Fin m_g, ∑ m : Fin m_h,
        ((bg ℓ * bh m : ℝ) : ℂ) •
          (H * densityConj Usuf (Umid * σg ℓ * ρ * Umidᴴ * σh m)) := by
    rw [hBg, hBh, Cslib.Quantum.densityConj_apply]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum,
      smul_smul, Cslib.Quantum.densityConj_apply, Complex.ofReal_mul, mul_comm (bh _ : ℂ)]
    exact Finset.sum_comm
  rw [hexp, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  have hinner : H * densityConj Usuf (Umid * σg ℓ * ρ * Umidᴴ * σh m) =
      ∑ d : Fin 4, ∑ f : Fin 4, (leftMulCoeff d * rightMulCoeff f) •
        (H * densityConj Usuf (pauliChannel (σh m) f
          (densityConj Umid (pauliChannel (σg ℓ) d ρ)))) := by
    have h1 : Umid * σg ℓ * ρ * Umidᴴ * σh m = (Umid * (σg ℓ * ρ) * Umidᴴ) * σh m := by
      simp only [mul_assoc]
    rw [h1, left_mul_eq_sum_pauliChannel (hσg ℓ) ρ]
    have h2 : Umid * (∑ d : Fin 4, leftMulCoeff d • pauliChannel (σg ℓ) d ρ) * Umidᴴ =
        ∑ d : Fin 4, leftMulCoeff d • densityConj Umid (pauliChannel (σg ℓ) d ρ) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        Cslib.Quantum.densityConj_apply]
    rw [h2, Finset.sum_mul]
    have h3 : ∑ d : Fin 4, (leftMulCoeff d • densityConj Umid (pauliChannel (σg ℓ) d ρ)) * σh m =
        ∑ d : Fin 4, ∑ f : Fin 4, (leftMulCoeff d * rightMulCoeff f) •
          pauliChannel (σh m) f (densityConj Umid (pauliChannel (σg ℓ) d ρ)) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [smul_mul_assoc, right_mul_eq_sum_pauliChannel (hσh m), Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ by rw [smul_smul]
    rw [h3, Cslib.Quantum.densityConj_apply]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      Cslib.Quantum.densityConj_apply]
  rw [hinner, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  ring

/-- Counterexample to the literal slice index `U_g^h` (instead of `U_{g+1}^h`) in Section IV.C
(`main.tex:503, 513–515`): for a 1-gate 2-qubit circuit `B₀ = genXXYY`, `α₀ = π/8`,
`|Φ₀⟩ = |01⟩`, `Ĥ = Z ⊗ I`, and `g = h = 0`, the true matrix element `⟨Ψ^0 | Ĥ | Ψ^0⟩` is
`-√2 / 2`, whereas substituting `U_g^h = U₀` evaluates to `0 ≠ -√2 / 2`. -/
theorem source_hamiltonian_slice_index_counterexample :
    ∃ (B : Fin 1 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (α : Fin 1 → ℝ)
      (φ₀ : EuclideanSpace ℂ (Fin 2 → Bool))
      (H : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ),
      (∀ k, (B k).IsHermitian) ∧ H.IsHermitian ∧ ‖φ₀‖ = 1 ∧
      inner ℂ (circuitDerivState B α φ₀ 0) (H.toEuclideanLin (circuitDerivState B α φ₀ 0)) =
        -((Real.sqrt 2 / 2 : ℝ) : ℂ) ∧
      (H * (circuitRange (gateFamily B α) 0 1 * B 0 *
        pureState (circuitPrefixState B α φ₀ 0) *
        (circuitRange (gateFamily B α) 0 1)ᴴ * B 0)).trace = 0 ∧
      inner ℂ (circuitDerivState B α φ₀ 0) (H.toEuclideanLin (circuitDerivState B α φ₀ 0)) ≠
        (H * (circuitRange (gateFamily B α) 0 1 * B 0 *
          pureState (circuitPrefixState B α φ₀ 0) *
          (circuitRange (gateFamily B α) 0 1)ᴴ * B 0)).trace := by
  let B : Fin 1 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := fun _ ↦ genXXYY
  let α : Fin 1 → ℝ := fun _ ↦ Real.pi / 8
  let φ₀ : EuclideanSpace ℂ (Fin 2 → Bool) := ket ![false, true]
  let H : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := twoQubitTensor pauliZ 1
  let ρ₀ := pureState (circuitPrefixState B α φ₀ 0)
  let Ugg := circuitRange (gateFamily B α) 0 1
  have hB : ∀ k : Fin 1, (B k).IsHermitian := fun _ ↦ genXXYY_isHermitian
  have hH : H.IsHermitian := by
    dsimp only [H]
    rw [Matrix.IsHermitian, twoQubitTensor_conjTranspose, Cslib.Quantum.pauliZ_isHermitian.eq,
      Matrix.conjTranspose_one]
  have hφ₀ : ‖φ₀‖ = 1 := Cslib.Quantum.norm_ket ![false, true]
  have hU0 : gateFamily B α 0 = gateXXYYMat (Real.pi / 8) := by
    rw [gateFamily_apply]
    exact exp_genXXYY_eq_gateXXYYMat (Real.pi / 8)
  have hUgg : Ugg = gateXXYYMat (Real.pi / 8) := by
    rw [show Ugg = circuitRange (gateFamily B α) (0 : Fin 1).val ((0 : Fin 1).val + 1) from rfl,
      circuitRange_single (gateFamily B α) 0, hU0]
  have hUgg_mul : Ugg * Ugg = gateXXYYMat (Real.pi / 4) := by
    rw [hUgg, ← exp_genXXYY_eq_gateXXYYMat, ← exp_genXXYY_eq_gateXXYYMat,
      ← Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy])]
    rw [← add_smul, ← mul_add, ← Complex.ofReal_add]
    have hpi : (Real.pi / 8 : ℝ) + Real.pi / 8 = Real.pi / 4 := by ring
    rw [hpi, exp_genXXYY_eq_gateXXYYMat]
  have hcomm_B : Ugg * B 0 = B 0 * Ugg := by
    rw [hUgg]
    have hsq : genXXYY * genXXYY * genXXYY = genXXYY := genXXYY_cube
    have h3 : genXXYY * (genXXYY * genXXYY) = genXXYY := by rw [← mul_assoc, hsq]
    simp only [B, gateXXYYMat_eq, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, hsq, h3]
  have hU_vec : ∀ θ : ℝ,
      ((gateXXYYMat θ * genXXYY).toEuclideanLin φ₀).ofLp =
        fun x : Fin 2 → Bool ↦
          if x = ![false, true] then I * Complex.sin θ
          else if x = ![true, false] then Complex.cos θ
          else 0 := fun θ ↦ by
    have hent := gateXXYYMat_entries θ
    ext x
    have hlin : ((gateXXYYMat θ * genXXYY).toEuclideanLin φ₀).ofLp x =
        (gateXXYYMat θ * genXXYY) x ![false, true] := by
      simp only [toEuclideanLin_ofLp, φ₀, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hlin, Matrix.mul_apply]
    have hsum : ∑ k : Fin 2 → Bool, gateXXYYMat θ x k * genXXYY k ![false, true] =
        gateXXYYMat θ x ![true, false] := by
      rw [Finset.sum_eq_single ![true, false]]
      · have hg1 : genXXYY ![true, false] ![false, true] = 1 := by
          rw [genXXYY_eq]
          simp [twoQubitTensor_apply, Cslib.Quantum.pauliX_apply, pauliY_apply]
          norm_num
        rw [hg1, mul_one]
      · intro k _ hk
        have hk0 : genXXYY k ![false, true] = 0 := by
          have hk' : k = ![k 0, k 1] := funext fun i ↦ by fin_cases i <;> rfl
          rw [hk'] at hk ⊢
          rw [genXXYY_eq]
          cases h0 : k 0 <;> cases h1 : k 1
          · simp [twoQubitTensor_apply, Cslib.Quantum.pauliX_apply, pauliY_apply]
          · simp [twoQubitTensor_apply, Cslib.Quantum.pauliX_apply, pauliY_apply]
          · exfalso; apply hk; ext i; fin_cases i <;> simp [h0, h1]
          · simp [twoQubitTensor_apply, Cslib.Quantum.pauliX_apply, pauliY_apply]
        rw [hk0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx]
    cases hx0 : x 0 <;> cases hx1 : x 1
    · have h00 : gateXXYYMat θ ![false, false] ![true, false] = 0 := by
        have hsq : (genXXYY * genXXYY) ![false, false] ![true, false] = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hk : k = ![k 0, k 1] := funext fun i ↦ by fin_cases i <;> rfl
          rw [hk, genXXYY_eq]
          cases k 0 <;> cases k 1 <;>
            simp [twoQubitTensor_apply, Cslib.Quantum.pauliX_apply, pauliY_apply]
        have hg : genXXYY ![false, false] ![true, false] = 0 := by
          rw [genXXYY_eq]
          simp [twoQubitTensor_apply, Cslib.Quantum.pauliX_apply, pauliY_apply]
        rw [gateXXYYMat_eq]
        simp [hsq, hg, funext_iff]
      simp [h00, funext_iff]
    · simp [hent.2.2.2.2.1]
    · simp [hent.2.2.2.1, funext_iff]
    · have h11 : gateXXYYMat θ ![true, true] ![true, false] = 0 := by
        have hsq : (genXXYY * genXXYY) ![true, true] ![true, false] = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hk : k = ![k 0, k 1] := funext fun i ↦ by fin_cases i <;> rfl
          rw [hk, genXXYY_eq]
          cases k 0 <;> cases k 1 <;>
            simp [twoQubitTensor_apply, Cslib.Quantum.pauliX_apply, pauliY_apply]
        have hg : genXXYY ![true, true] ![true, false] = 0 := by
          rw [genXXYY_eq]
          simp [twoQubitTensor_apply, Cslib.Quantum.pauliX_apply, pauliY_apply]
        rw [gateXXYYMat_eq]
        simp [hsq, hg, funext_iff]
      simp [h11, funext_iff]
  have heval_H : ∀ θ : ℝ,
      inner ℂ ((gateXXYYMat θ * genXXYY).toEuclideanLin φ₀)
        (H.toEuclideanLin ((gateXXYYMat θ * genXXYY).toEuclideanLin φ₀)) =
      -(Complex.cos (2 * (θ : ℂ))) := fun θ ↦ by
    rw [PiLp.inner_apply]
    have hHdiag : ∀ v : EuclideanSpace ℂ (Fin 2 → Bool), ∀ x : Fin 2 → Bool,
        (H.toEuclideanLin v).ofLp x = (if x 0 then (-1 : ℂ) else 1) * v.ofLp x := fun v x ↦ by
      simp only [toEuclideanLin_ofLp, H, twoQubitTensor_apply, Cslib.Quantum.pauliZ_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single x]
      · simp
      · intro k _ hk
        by_cases h0 : x 0 = k 0
        · have h1 : x 1 ≠ k 1 := fun h1 ↦ hk (funext fun i ↦ by
            fin_cases i
            · exact h0.symm
            · exact h1.symm)
          simp [h0, h1]
        · simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [RCLike.inner_apply, starRingEnd_apply, hHdiag, hU_vec θ]
    have hsum :
        ∑ x : Fin 2 → Bool,
          ((if x 0 then (-1 : ℂ) else 1) *
            (if x = ![false, true] then I * Complex.sin θ
              else if x = ![true, false] then Complex.cos θ else 0)) *
          star (if x = ![false, true] then I * Complex.sin θ
            else if x = ![true, false] then Complex.cos θ else 0) =
        (I * Complex.sin θ) * star (I * Complex.sin θ) -
          Complex.cos θ * star (Complex.cos θ) := by
      rw [Finset.sum_eq_add ![false, true] ![true, false]]
      · simp [funext_iff]; ring
      · decide
      · intro x _ hx; simp [hx.1, hx.2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hcs : star (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
      rw [← Complex.ofReal_cos, star_def, Complex.conj_ofReal]
    have hss : star (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
      rw [← Complex.ofReal_sin, star_def, Complex.conj_ofReal]
    rw [star_mul', hcs, hss, star_def, Complex.conj_I, Complex.cos_two_mul']
    have hI2 : I * (-I) = (1 : ℂ) := by
      calc I * (-I) = -(I * I) := by ring
        _ = 1 := by rw [Complex.I_mul_I]; norm_num
    linear_combination Complex.sin (θ : ℂ) ^ 2 * hI2
  have htrue :
      inner ℂ (circuitDerivState B α φ₀ 0) (H.toEuclideanLin (circuitDerivState B α φ₀ 0)) =
      -((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    have hd0 : circuitDerivState B α φ₀ 0 =
        I • (gateXXYYMat (Real.pi / 8) * genXXYY).toEuclideanLin φ₀ := by
      rw [circuitDerivState_eq, circuitPrefixState_eq]
      simp only [Fin.val_zero, zero_add]
      rw [circuitRange_of_le _ (le_refl 1), one_mul,
        show circuitRange (gateFamily B α) 0 1 = Ugg from rfl, hUgg]
      have hcomm' : (I • B 0) * gateXXYYMat (Real.pi / 8) =
          I • (gateXXYYMat (Real.pi / 8) * genXXYY) := by
        rw [smul_mul_assoc, ← hUgg, ← hcomm_B, hUgg]
      calc (I • B 0).toEuclideanLin ((gateXXYYMat (Real.pi / 8)).toEuclideanLin φ₀)
          = ((I • B 0) * gateXXYYMat (Real.pi / 8)).toEuclideanLin φ₀ :=
            (toEuclideanLin_mul _ _ _).symm
        _ = (I • (gateXXYYMat (Real.pi / 8) * genXXYY)).toEuclideanLin φ₀ := by rw [hcomm']
        _ = I • (gateXXYYMat (Real.pi / 8) * genXXYY).toEuclideanLin φ₀ := by simp
    rw [hd0, map_smul, inner_smul_left, inner_smul_right, Complex.conj_I, heval_H (Real.pi / 8)]
    have hI : (-I : ℂ) * (I * -(Complex.cos (2 * ((Real.pi / 8 : ℝ) : ℂ)))) =
        -(Complex.cos (((Real.pi / 4 : ℝ) : ℂ))) := by
      have h2 : (2 : ℂ) * ((Real.pi / 8 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h2]
      calc (-I : ℂ) * (I * -Complex.cos ↑(Real.pi / 4))
          = (I * I) * Complex.cos ↑(Real.pi / 4) := by ring
        _ = -Complex.cos ↑(Real.pi / 4) := by rw [Complex.I_mul_I]; ring
    rw [hI, ← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hwrong : (H * (Ugg * B 0 * ρ₀ * Uggᴴ * B 0)).trace = 0 := by
    have htr : (H * (Ugg * B 0 * ρ₀ * Uggᴴ * B 0)).trace =
        inner ℂ ((gateXXYYMat (Real.pi / 4) * genXXYY).toEuclideanLin φ₀)
          (H.toEuclideanLin ((gateXXYYMat (Real.pi / 4) * genXXYY).toEuclideanLin φ₀)) := by
      have hρ₀ : ρ₀ = pureState (Ugg.toEuclideanLin φ₀) := by
        rw [show ρ₀ = pureState (circuitPrefixState B α φ₀ 0) from rfl, circuitPrefixState_eq]
        rfl
      have hU2 : Ugg * B 0 * Ugg = gateXXYYMat (Real.pi / 4) * genXXYY := by
        rw [mul_assoc, ← hcomm_B, ← mul_assoc, hUgg_mul]
      have hB0H : (B 0)ᴴ = B 0 := (hB 0).eq
      rw [hρ₀, ← Cslib.Quantum.densityConj_pureState Ugg φ₀, Cslib.Quantum.densityConj_apply]
      calc (H * (Ugg * B 0 * (Ugg * pureState φ₀ * Uggᴴ) * Uggᴴ * B 0)).trace
          = (H * ((Ugg * B 0 * Ugg) * pureState φ₀ * (Ugg * B 0 * Ugg)ᴴ)).trace := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB0H]
            have hcommH : B 0 * Uggᴴ = Uggᴴ * B 0 := by
              have h := congrArg Matrix.conjTranspose hcomm_B
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB0H] at h
              exact h
            calc (H * (Ugg * B 0 * (Ugg * pureState φ₀ * Uggᴴ) * Uggᴴ * B 0)).trace
                = (H * (Ugg * B 0 * Ugg * pureState φ₀ * Uggᴴ * (Uggᴴ * B 0))).trace := by
                  simp only [mul_assoc]
              _ = (H * (Ugg * B 0 * Ugg * pureState φ₀ * Uggᴴ * (B 0 * Uggᴴ))).trace := by
                  rw [hcommH]
              _ = (H * (Ugg * B 0 * Ugg * pureState φ₀ * (Uggᴴ * (B 0 * Uggᴴ)))).trace := by
                  simp only [mul_assoc]
        _ = ((Ugg * B 0 * Ugg)ᴴ * H * (Ugg * B 0 * Ugg) * pureState φ₀).trace := by
            rw [show H * (Ugg * B 0 * Ugg * pureState φ₀ * (Ugg * B 0 * Ugg)ᴴ) =
              (H * (Ugg * B 0 * Ugg * pureState φ₀)) * (Ugg * B 0 * Ugg)ᴴ by simp only [mul_assoc],
              Matrix.trace_mul_comm]
            simp only [mul_assoc]
        _ = inner ℂ ((Ugg * B 0 * Ugg).toEuclideanLin φ₀)
              (H.toEuclideanLin ((Ugg * B 0 * Ugg).toEuclideanLin φ₀)) := by
            rw [← inner_eq_trace_pureState,
              show (Ugg * B 0 * Ugg)ᴴ * H * (Ugg * B 0 * Ugg) =
                (Ugg * B 0 * Ugg)ᴴ * (H * (Ugg * B 0 * Ugg)) by simp only [mul_assoc],
              ← inner_toEuclideanLin_mul, toEuclideanLin_mul H (Ugg * B 0 * Ugg)]
        _ = inner ℂ ((gateXXYYMat (Real.pi / 4) * genXXYY).toEuclideanLin φ₀)
              (H.toEuclideanLin ((gateXXYYMat (Real.pi / 4) * genXXYY).toEuclideanLin φ₀)) := by
            rw [hU2]
    rw [htr, heval_H (Real.pi / 4)]
    have h2 : (2 : ℂ) * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2, ← Complex.ofReal_cos, Real.cos_pi_div_two]
    simp
  refine ⟨B, α, φ₀, H, hB, hH, hφ₀, htrue, hwrong, ?_⟩
  rw [htrue, hwrong]
  intro h0
  have hre : -(Real.sqrt 2 / 2) = 0 := by exact_mod_cast congrArg Complex.re h0
  have hpos : 0 < Real.sqrt 2 / 2 := by positivity
  linarith

end HamiltonianChannelFormulas

end Papers.arxiv_2408_01833
