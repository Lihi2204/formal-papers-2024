module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2408_01913.MatrixTools
public import Papers.arxiv_2408_01913.Potential
public import Papers.arxiv_2408_01913.SobolevNorm

import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Quasi-Periodic Model Operators, Finite-Subset Matrix Bridge, and Initial Estimates

Connects the infinite-volume `ℓ²(ℤ^d; ℂ)` operator framework (`SobolevNorm.lean`), analytic
cosine-type potentials (`Potential.lean`), and finite-subset matrix tools (`MatrixTools.lean`) to
establish the quasi-periodic model operator, the exact finite-subset matrix–operator equivalence,
the resolvent and Poisson identities, the initial multiscale Green's function estimate, the
open-mapping strip neighborhood lemma, and a sharp counterexample to the paper's unadjusted
perturbation constant.

## Main declarations

- **Quasi-periodic model operator**: `hoppingKernel`, `hoppingOp`,
  `shiftOp`, `diagOp`, `qpHamiltonian`, `shiftedOp`,
  `isSelfAdjoint_qpHamiltonian`.
- **Finite-subset matrix–operator bridge**: `IsInvertibleOn`, `greenOp`,
  `toSubMatrix`, `ofSubMatrix`,
  `isInvertibleOn_of_leftInverse_finite`,
  `sobolevNorm_zero_restrictSub_eq_matZeroNorm`,
  `sobolevNorm_zero_ofSubMatrix_eq_matZeroNorm`,
  `isInvertibleOn_iff_isUnit_det`, `toSubMatrix_greenOp_eq_inv`,
  `sobolevNorm_zero_greenOp_eq_matZeroNorm_inv`.
- **Translation invariance, resolvent identity, and Poisson's identity**:
  `shiftToReal`, `shiftEquiv`, `liftHopping`,
  `toSubMatrix_shiftedOp_eq_submatrix_blockOpMat`,
  `det_toSubMatrix_shiftedOp_eq_det_blockOpMat`,
  `sobolevNorm_greenOp_translate_int`, `greenOp_resolvent_identity`,
  `greenOp_sub_entry_eq`, `poisson_identity_pointwise`.
- **Initial multiscale step (Lemma `\label{dt}`)**: `zeroGoodSet`,
  `zeroGoodConst`, `sobolevNorm_greenOp_zeroGood_le`.
- **Open-mapping strip neighborhood**: `exists_mem_image_complexStrip_of_dist_le`.
- **Perturbation constant counterexample**: `paperPertConst`,
  `perturbation_paperPertConst_counterexample`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v2`), Section 1 (`\eqref{model}`,
`\eqref{wphi}`), Section 3 (Lemma `\label{pa}`), Section 4 (`\eqref{T}`), Section 4.1
(Lemma `\label{dt}`), and the resolvent / Poisson identities (`\eqref{poi}`) used in Sections 4–5.

## Formalization notes

Theorem `perturbation_paperPertConst_counterexample` exhibits explicit shift operators
on `ℓ²(ℤ)` demonstrating that the unadjusted constant `paperPertConst` stated in Lemma `\label{pa}`
(line 534 of `ShiWen-manuscript.tex`) fails at `α = 2`; the corrected constant `pertConst` in
`SobolevNorm.lean` resolves this omission.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913
open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### 1. Quasi-Periodic Model Operator (`model`, `wphi`, `T`) -/

section ModelOperator
variable {d : ℕ}

@[simp, grind =] lemma opEntry_one (m n : Fin d → ℤ) :
    opEntry (1 : L2Op d) m n = if m = n then 1 else 0 := opEntry_id m n
@[simp] lemma sobolevNorm_one (α : ℝ) : sobolevNorm α (1 : L2Op d) = 1 := sobolevNorm_id α

/-- Toeplitz hopping kernel `(m, n) ↦ φ (m - n)` on `ℤ^d`. -/
def hoppingKernel (φ : (Fin d → ℤ) → ℂ) (m n : Fin d → ℤ) : ℂ := φ (m - n)
theorem hoppingKernel_def (φ : (Fin d → ℤ) → ℂ) (m n : Fin d → ℤ) :
    hoppingKernel φ m n = φ (m - n) := by rfl

/-- Bounded Toeplitz hopping operator `W_φ` on `ℓ²(ℤ^d; ℂ)`, totalized to `0` when `φ ∉ ℓ¹`. -/
def hoppingOp (φ : (Fin d → ℤ) → ℂ) : L2Op d :=
  if (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤ then ofKernel (hoppingKernel φ) else 0
theorem hoppingOp_def (φ : (Fin d → ℤ) → ℂ) :
    hoppingOp φ =
      if (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤ then ofKernel (hoppingKernel φ) else 0 := by rfl

private lemma hoppingKernel_diagSup_eq (φ : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    (⨆ l : Fin d → ℤ, (‖hoppingKernel φ (k + l) l‖₊ : ℝ≥0∞)) = (‖φ k‖₊ : ℝ≥0∞) := by
  have hc : (fun l : Fin d → ℤ ↦ (‖hoppingKernel φ (k + l) l‖₊ : ℝ≥0∞)) =
      fun _ ↦ (‖φ k‖₊ : ℝ≥0∞) := funext fun l ↦ by simp [hoppingKernel_def]
  rw [hc, ciSup_const]

/-- Matrix entries of `hoppingOp φ` equal `φ (m - n)` whenever `φ ∈ ℓ¹(ℤ^d)`. -/
theorem opEntry_hoppingOp {φ : (Fin d → ℤ) → ℂ}
    (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤) (m n : Fin d → ℤ) :
    opEntry (hoppingOp φ) m n = φ (m - n) := by
  simp only [hoppingOp_def, hφ, ↓reduceIte]
  exact opEntry_ofKernel (by simpa only [hoppingKernel_diagSup_eq] using hφ) m n

/-- Sobolev norm of `hoppingOp φ` equals `∑' k, ‖φ k‖ * (1 + ‖k‖)^α` whenever `φ ∈ ℓ¹(ℤ^d)`. -/
theorem sobolevNorm_hoppingOp (α : ℝ) {φ : (Fin d → ℤ) → ℂ}
    (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤) :
    sobolevNorm α (hoppingOp φ) =
      ∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖k‖) ^ α) := by
  simp only [hoppingOp_def, hφ, ↓reduceIte]
  rw [sobolevNorm_ofKernel (by simpa only [hoppingKernel_diagSup_eq] using hφ)]
  exact tsum_congr fun k ↦ by rw [hoppingKernel_diagSup_eq]

/-- Lattice shift operator `S_k` on `ℓ²(ℤ^d; ℂ)` with matrix entries `δ_{m - n, k}`. -/
def shiftOp (k : Fin d → ℤ) : L2Op d := hoppingOp fun m ↦ if m = k then 1 else 0
theorem shiftOp_def (k : Fin d → ℤ) :
    shiftOp k = hoppingOp fun m ↦ if m = k then 1 else 0 := by rfl

private lemma shiftOp_l1_lt_top (k : Fin d → ℤ) :
    (∑' m : Fin d → ℤ, (‖(if m = k then (1 : ℂ) else 0)‖₊ : ℝ≥0∞)) < ⊤ := by
  rw [tsum_eq_single k (fun m hm ↦ by simp [hm])]; simp

@[simp, grind =] theorem opEntry_shiftOp (k m n : Fin d → ℤ) :
    opEntry (shiftOp k) m n = if m - n = k then 1 else 0 :=
  opEntry_hoppingOp (shiftOp_l1_lt_top k) m n

theorem sobolevNorm_shiftOp (α : ℝ) (k : Fin d → ℤ) :
    sobolevNorm α (shiftOp k) = ENNReal.ofReal ((1 + ‖k‖) ^ α) := by
  rw [shiftOp_def, sobolevNorm_hoppingOp α (shiftOp_l1_lt_top k),
    tsum_eq_single k (fun m hm ↦ by simp [hm])]; simp

@[simp] theorem shiftOp_zero : shiftOp (0 : Fin d → ℤ) = 1 :=
  ext_opEntry fun m n ↦ by simp [sub_eq_zero]

theorem shiftOp_comp (k₁ k₂ : Fin d → ℤ) : shiftOp k₁ ∘L shiftOp k₂ = shiftOp (k₁ + k₂) :=
  ext_opEntry fun m n ↦ by
    rw [opEntry_comp, tsum_eq_single (m - k₁)]
    · simp only [opEntry_shiftOp, sub_sub_cancel, ↓reduceIte, one_mul]
      by_cases h : m - n = k₁ + k₂
      · simp [h, show m - k₁ - n = k₂ by rw [sub_right_comm, h]; abel]
      · simp [h, show m - k₁ - n ≠ k₂ from fun h' ↦ h (by rw [← h']; abel)]
    · intro l hl; simp [opEntry_shiftOp, show m - l ≠ k₁ from fun h ↦ hl (by rw [← h]; abel)]

theorem opEntry_conj_shiftOp (k : Fin d → ℤ) (M : L2Op d) (m n : Fin d → ℤ) :
    opEntry (shiftOp (-k) ∘L M ∘L shiftOp k) m n = opEntry M (m + k) (n + k) := by
  rw [opEntry_comp, tsum_eq_single (m + k)]
  · rw [opEntry_shiftOp, show m - (m + k) = -k by abel]
    simp only [↓reduceIte, one_mul]
    rw [opEntry_comp, tsum_eq_single (n + k)]
    · rw [opEntry_shiftOp, show n + k - n = k by abel]
      simp only [↓reduceIte, mul_one]
    · intro l hl; simp [opEntry_shiftOp, show l - n ≠ k from fun h ↦ hl (by rw [← h]; abel)]
  · intro l hl
    simp [opEntry_shiftOp, show m - l ≠ -k from fun h ↦ hl (by rw [← neg_neg k, ← h]; abel)]

theorem sobolevNorm_conj_shiftOp (α : ℝ) (k : Fin d → ℤ) (M : L2Op d) :
    sobolevNorm α (shiftOp (-k) ∘L M ∘L shiftOp k) = sobolevNorm α M := by
  rw [sobolevNorm_def, sobolevNorm_def]
  refine tsum_congr fun j ↦ congrArg (· * _) ?_
  have heq : (fun l : Fin d → ℤ ↦ (‖opEntry (shiftOp (-k) ∘L M ∘L shiftOp k) (j + l) l‖₊ : ℝ≥0∞)) =
      fun l ↦ (‖opEntry M (j + (l + k)) (l + k)‖₊ : ℝ≥0∞) :=
    funext fun l ↦ by rw [opEntry_conj_shiftOp, add_assoc]
  rw [heq]; exact (Equiv.addRight k).iSup_comp (g := fun l ↦ (‖opEntry M (j + l) l‖₊ : ℝ≥0∞))

/-- Bounded diagonal multiplication operator on `ℓ²(ℤ^d; ℂ)`, totalized to `0` when unbounded. -/
def diagOp (f : (Fin d → ℤ) → ℂ) : L2Op d :=
  let _ : Decidable (BddAbove (Set.range fun n ↦ ‖f n‖)) := Classical.dec _
  if BddAbove (Set.range fun n ↦ ‖f n‖) then ofKernel fun m n ↦ if m = n then f m else 0 else 0
theorem diagOp_def (f : (Fin d → ℤ) → ℂ) :
    diagOp f =
      let _ : Decidable (BddAbove (Set.range fun n ↦ ‖f n‖)) := Classical.dec _
      if BddAbove (Set.range fun n ↦ ‖f n‖) then
        ofKernel fun m n ↦ if m = n then f m else 0
      else 0 := by rfl

private lemma diagKernel_diagSup_lt_top {f : (Fin d → ℤ) → ℂ}
    (hf : BddAbove (Set.range fun n ↦ ‖f n‖)) :
    (∑' k : Fin d → ℤ, ⨆ l : Fin d → ℤ,
      (‖(if k + l = l then f (k + l) else 0)‖₊ : ℝ≥0∞)) < ⊤ := by
  obtain ⟨C, hC⟩ := hf
  rw [tsum_eq_single (0 : Fin d → ℤ)]
  · simp only [zero_add, ↓reduceIte]
    exact lt_of_le_of_lt (iSup_le fun l ↦ by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]; exact ENNReal.ofReal_le_ofReal (hC ⟨l, rfl⟩))
      ENNReal.ofReal_lt_top
  · intro k hk
    exact le_antisymm (iSup_le fun l ↦ by
      simp [show k + l ≠ l from fun h ↦ hk (by simpa using h)]) zero_le

/-- Matrix entries of `diagOp f` equal `if m = n then f m else 0` when `f` is bounded. -/
theorem opEntry_diagOp {f : (Fin d → ℤ) → ℂ} (hf : BddAbove (Set.range fun n ↦ ‖f n‖))
    (m n : Fin d → ℤ) : opEntry (diagOp f) m n = if m = n then f m else 0 := by
  rw [diagOp_def]; dsimp only; simp only [hf, ↓reduceIte]
  exact opEntry_ofKernel (diagKernel_diagSup_lt_top hf) m n

/-- Sobolev norm of a bounded diagonal operator equals `⨆ n, ‖f n‖₊` for every `α : ℝ`. -/
theorem sobolevNorm_diagOp (α : ℝ) {f : (Fin d → ℤ) → ℂ}
    (hf : BddAbove (Set.range fun n ↦ ‖f n‖)) :
    sobolevNorm α (diagOp f) = ⨆ n : Fin d → ℤ, (‖f n‖₊ : ℝ≥0∞) := by
  rw [diagOp_def]; dsimp only; simp only [hf, ↓reduceIte]
  rw [sobolevNorm_ofKernel (diagKernel_diagSup_lt_top hf), tsum_eq_single (0 : Fin d → ℤ)]
  · simp
  · intro k hk
    rw [le_antisymm (iSup_le fun l ↦ by
      simp [show k + l ≠ l from fun h ↦ hk (by simpa using h)]) zero_le, zero_mul]

/-- The quasi-periodic model Hamiltonian `H(θ) = ε W_φ + diag(n ↦ v(θ + n · ω))`
(`\eqref{model}`). -/
def qpHamiltonian (v : ℂ → ℂ) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ) (ε θ : ℂ) : L2Op d :=
  ε • hoppingOp φ + diagOp fun n ↦ v (θ + (dotOmega n ω : ℂ))
theorem qpHamiltonian_def (v : ℂ → ℂ) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ) (ε θ : ℂ) :
    qpHamiltonian v ω φ ε θ =
      ε • hoppingOp φ + diagOp fun n ↦ v (θ + (dotOmega n ω : ℂ)) := by rfl

/-- The energy-shifted operator `T(E; θ) = H(θ) - E` (`\eqref{T}`). -/
def shiftedOp (v : ℂ → ℂ) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ) (ε θ E : ℂ) : L2Op d :=
  qpHamiltonian v ω φ ε θ - E • (1 : L2Op d)
theorem shiftedOp_def (v : ℂ → ℂ) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ) (ε θ E : ℂ) :
    shiftedOp v ω φ ε θ E = qpHamiltonian v ω φ ε θ - E • (1 : L2Op d) := by rfl

theorem bddAbove_potential_sub_const {v : ℂ → ℂ} {ω : Fin d → ℝ} {θ : ℂ} (E : ℂ)
    (hv : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖)) :
    BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ)) - E‖) := by
  obtain ⟨C, hC⟩ := hv
  exact ⟨C + ‖E‖, by rintro _ ⟨n, rfl⟩; exact (norm_sub_le _ _).trans (by linarith [hC ⟨n, rfl⟩])⟩

theorem shiftedOp_eq_smul_hoppingOp_add_diagOp (v : ℂ → ℂ) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ)
    (ε θ E : ℂ) (hv : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖)) :
    shiftedOp v ω φ ε θ E =
      ε • hoppingOp φ + diagOp fun n ↦ v (θ + (dotOmega n ω : ℂ)) - E := by
  refine ext_opEntry fun m n ↦ ?_
  rw [shiftedOp_def, qpHamiltonian_def, opEntry_sub, opEntry_add, opEntry_add, opEntry_smul,
    opEntry_smul, opEntry_one, opEntry_diagOp hv,
    opEntry_diagOp (bddAbove_potential_sub_const E hv)]
  by_cases hmn : m = n <;> simp [hmn, sub_eq_add_neg, add_assoc]

/-- Matrix entries of `qpHamiltonian v ω φ ε θ`. -/
theorem opEntry_qpHamiltonian {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
    (ε θ : ℂ) (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hv : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖))
    (m n : Fin d → ℤ) :
    opEntry (qpHamiltonian v ω φ ε θ) m n =
      ε * φ (m - n) + if m = n then v (θ + (dotOmega m ω : ℂ)) else 0 := by
  rw [qpHamiltonian_def, opEntry_add, opEntry_smul, opEntry_hoppingOp hφ, opEntry_diagOp hv]

/-- Matrix entries of `shiftedOp v ω φ ε θ E`. -/
theorem opEntry_shiftedOp {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
    (ε θ E : ℂ) (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hv : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖))
    (m n : Fin d → ℤ) :
    opEntry (shiftedOp v ω φ ε θ E) m n =
      ε * φ (m - n) + if m = n then v (θ + (dotOmega m ω : ℂ)) - E else 0 := by
  rw [shiftedOp_eq_smul_hoppingOp_add_diagOp v ω φ ε θ E hv, opEntry_add, opEntry_smul,
    opEntry_hoppingOp hφ, opEntry_diagOp (bddAbove_potential_sub_const E hv)]

/-- Sobolev norm upper bound for `shiftedOp v ω φ ε θ E`. -/
theorem sobolevNorm_shiftedOp_le (α : ℝ) {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
    (ε θ E : ℂ) (hv : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖)) :
    sobolevNorm α (shiftedOp v ω φ ε θ E) ≤
      (‖ε‖₊ : ℝ≥0∞) * sobolevNorm α (hoppingOp φ) +
        ⨆ n : Fin d → ℤ, (‖v (θ + (dotOmega n ω : ℂ)) - E‖₊ : ℝ≥0∞) := by
  rw [shiftedOp_eq_smul_hoppingOp_add_diagOp v ω φ ε θ E hv]
  exact (sobolevNorm_add_le α _ _).trans <| by
    rw [sobolevNorm_smul, sobolevNorm_diagOp α (bddAbove_potential_sub_const E hv)]

/-- Matrix-entry characterization of self-adjointness on `L2Op d`. -/
theorem isSelfAdjoint_iff_opEntry (T : L2Op d) :
    IsSelfAdjoint T ↔ ∀ m n, opEntry T n m = star (opEntry T m n) := by
  have hadj (m n : Fin d → ℤ) : opEntry (star T) m n = star (opEntry T n m) := by
    rw [opEntry_def, opEntry_def, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]; rfl
  refine ⟨fun h m n ↦ ?_, fun h ↦ ext_opEntry fun m n ↦ ?_⟩
  · have h1 : opEntry (star T) n m = opEntry T n m := by rw [h.star_eq]
    rw [← h1, hadj]
  · rw [hadj, h m n, star_star]

/-- Self-adjointness criterion for `qpHamiltonian` at real phase `θ`. -/
theorem isSelfAdjoint_qpHamiltonian {v : ℂ → ℂ} (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ}
    {ε : ℂ} (θ : ℝ) (hφ : ∀ n, φ (-n) = star (φ n)) (hε : ε = star ε)
    (hv : ∀ x : ℝ, v (x : ℂ) = star (v (x : ℂ))) :
    IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ)) := by
  rw [isSelfAdjoint_iff_opEntry]; intro m n
  have hW : opEntry (hoppingOp φ) n m = star (opEntry (hoppingOp φ) m n) := by
    by_cases hsum : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤
    · rw [opEntry_hoppingOp hsum, opEntry_hoppingOp hsum, show n - m = -(m - n) by abel, hφ]
    · simp [hoppingOp_def, hsum]
  have hD : opEntry (diagOp fun k ↦ v ((θ : ℂ) + (dotOmega k ω : ℂ))) n m =
      star (opEntry (diagOp fun k ↦ v ((θ : ℂ) + (dotOmega k ω : ℂ))) m n) := by
    by_cases hbdd : BddAbove (Set.range fun k : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega k ω : ℂ))‖)
    · rw [opEntry_diagOp hbdd, opEntry_diagOp hbdd]
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte, ← Complex.ofReal_add]; exact hv (θ + dotOmega m ω)
      · simp [hmn, Ne.symm hmn]
    · simp [diagOp_def, hbdd]
  rw [qpHamiltonian_def, opEntry_add, opEntry_add, opEntry_smul, opEntry_smul,
    star_add, star_mul', hW, hD, ← hε]

end ModelOperator

/-! ### 2. Exact Finite-Subset Matrix–Operator Bridge -/

section MatrixOperatorBridge
variable {d : ℕ}

/-- Two-sided invertibility of `restrictSub T Λ` inside the block algebra `InBlockOp Λ Λ`. -/
def IsInvertibleOn (Λ : Set (Fin d → ℤ)) (T : L2Op d) : Prop :=
  ∃ G : L2Op d, InBlockOp Λ Λ G ∧ G ∘L restrictSub T Λ = restrictOp Λ ∧
    restrictSub T Λ ∘L G = restrictOp Λ
theorem isInvertibleOn_def (Λ : Set (Fin d → ℤ)) (T : L2Op d) :
    IsInvertibleOn Λ T ↔
      ∃ G : L2Op d, InBlockOp Λ Λ G ∧ G ∘L restrictSub T Λ = restrictOp Λ ∧
        restrictSub T Λ ∘L G = restrictOp Λ := by rfl

/-- The Green's function operator `(T_Λ)⁻¹` in `InBlockOp Λ Λ` (totalized to `0` when singular). -/
def greenOp (Λ : Set (Fin d → ℤ)) (T : L2Op d) : L2Op d :=
  let _ : Decidable (IsInvertibleOn Λ T) := Classical.dec _
  if h : IsInvertibleOn Λ T then Classical.choose ((isInvertibleOn_def Λ T).mp h) else 0
theorem greenOp_def (Λ : Set (Fin d → ℤ)) (T : L2Op d) :
    greenOp Λ T =
      let _ : Decidable (IsInvertibleOn Λ T) := Classical.dec _
      if h : IsInvertibleOn Λ T then Classical.choose ((isInvertibleOn_def Λ T).mp h)
      else 0 := by rfl

theorem greenOp_inBlockOp (Λ : Set (Fin d → ℤ)) (T : L2Op d) : InBlockOp Λ Λ (greenOp Λ T) := by
  rw [greenOp_def]; dsimp only; split_ifs with h
  · exact (Classical.choose_spec ((isInvertibleOn_def Λ T).mp h)).1
  · rw [inBlockOp_iff]; simp
theorem greenOp_comp_restrictSub {Λ : Set (Fin d → ℤ)} {T : L2Op d} (h : IsInvertibleOn Λ T) :
    greenOp Λ T ∘L restrictSub T Λ = restrictOp Λ := by
  simp only [greenOp_def, h, ↓reduceDIte]
  exact (Classical.choose_spec ((isInvertibleOn_def Λ T).mp h)).2.1
theorem restrictSub_comp_greenOp {Λ : Set (Fin d → ℤ)} {T : L2Op d} (h : IsInvertibleOn Λ T) :
    restrictSub T Λ ∘L greenOp Λ T = restrictOp Λ := by
  simp only [greenOp_def, h, ↓reduceDIte]
  exact (Classical.choose_spec ((isInvertibleOn_def Λ T).mp h)).2.2

/-- Uniqueness of the block inverse: any two-sided inverse of `restrictSub T Λ` in `InBlockOp Λ Λ`
equals `greenOp Λ T`. -/
theorem greenOp_unique {Λ : Set (Fin d → ℤ)} {T G : L2Op d} (hG : InBlockOp Λ Λ G)
    (hL : G ∘L restrictSub T Λ = restrictOp Λ) (hR : restrictSub T Λ ∘L G = restrictOp Λ) :
    G = greenOp Λ T := by
  have hinv : IsInvertibleOn Λ T := ⟨G, hG, hL, hR⟩
  calc G = G ∘L restrictOp Λ := (inBlockOp_comp_restrictOp_right hG).symm
    _ = G ∘L (restrictSub T Λ ∘L greenOp Λ T) := by rw [restrictSub_comp_greenOp hinv]
    _ = (G ∘L restrictSub T Λ) ∘L greenOp Λ T := (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = restrictOp Λ ∘L greenOp Λ T := by rw [hL]
    _ = greenOp Λ T := inBlockOp_comp_restrictOp_left (greenOp_inBlockOp Λ T)

/-- Extract the finite submatrix `(M(m, n))_{m, n ∈ Λ}` of a bounded operator on `ℓ²(ℤ^d; ℂ)`. -/
def toSubMatrix (M : L2Op d) (Λ : Finset (Fin d → ℤ)) : Matrix Λ Λ ℂ :=
  fun m n ↦ opEntry M m.1 n.1
theorem toSubMatrix_def (M : L2Op d) (Λ : Finset (Fin d → ℤ)) :
    toSubMatrix M Λ = fun m n ↦ opEntry M m.1 n.1 := by rfl
@[simp, grind =] theorem toSubMatrix_apply (M : L2Op d) (Λ : Finset (Fin d → ℤ)) (m n : Λ) :
    toSubMatrix M Λ m n = opEntry M m.1 n.1 := by rfl

/-- Embed a finite matrix `A : Matrix Λ Λ ℂ` as a block operator on `ℓ²(ℤ^d; ℂ)`. -/
def ofSubMatrix {Λ : Finset (Fin d → ℤ)} (A : Matrix Λ Λ ℂ) : L2Op d :=
  ofKernel fun m n ↦ if h : m ∈ Λ ∧ n ∈ Λ then A ⟨m, h.1⟩ ⟨n, h.2⟩ else 0
theorem ofSubMatrix_def {Λ : Finset (Fin d → ℤ)} (A : Matrix Λ Λ ℂ) :
    ofSubMatrix A = ofKernel fun m n ↦ if h : m ∈ Λ ∧ n ∈ Λ then A ⟨m, h.1⟩ ⟨n, h.2⟩ else 0 := by
  rfl

private lemma ofSubMatrix_diagSup_eq {Λ : Finset (Fin d → ℤ)} (A : Matrix Λ Λ ℂ) (k : Fin d → ℤ) :
    (⨆ l : Fin d → ℤ,
      (‖(if h : k + l ∈ Λ ∧ l ∈ Λ then A ⟨k + l, h.1⟩ ⟨l, h.2⟩ else 0)‖₊ : ℝ≥0∞)) =
      (rectMatDiagSup A k : ℝ≥0∞) := by
  have hle_top : (⨆ l : Fin d → ℤ,
      (‖(if h : k + l ∈ Λ ∧ l ∈ Λ then A ⟨k + l, h.1⟩ ⟨l, h.2⟩ else 0)‖₊ : ℝ≥0∞)) ≤
      (rectMatDiagSup A k : ℝ≥0∞) := iSup_le fun l ↦ by
    split_ifs with h
    · have hle := nnnorm_entry_le_rectMatDiagSup A ⟨k + l, h.1⟩ ⟨l, h.2⟩
      simp only [add_sub_cancel_right] at hle; exact_mod_cast hle
    · simp
  refine le_antisymm hle_top ?_
  rw [rectMatDiagSup_def]
  have hlt := lt_of_le_of_lt hle_top ENNReal.coe_lt_top
  refine (ENNReal.coe_le_coe.mpr (Finset.sup_le fun p _ ↦ ?_)).trans ENNReal.coe_toNNReal_le_self
  split_ifs with hp
  · have hkp : k + p.2.1 = p.1.1 := by rw [← hp]; abel
    have hmem : k + p.2.1 ∈ Λ ∧ p.2.1 ∈ Λ := ⟨hkp ▸ p.1.2, p.2.2⟩
    have hp1 : p.1 = ⟨k + p.2.1, hmem.1⟩ := Subtype.ext hkp.symm
    have hterm : (‖A p.1 p.2‖₊ : ℝ≥0∞) = (‖(if h : k + p.2.1 ∈ Λ ∧ p.2.1 ∈ Λ then
        A ⟨k + p.2.1, h.1⟩ ⟨p.2.1, h.2⟩ else 0)‖₊ : ℝ≥0∞) := by
      split_ifs
      rw [hp1]
    refine ENNReal.coe_le_coe.mp ?_
    rw [ENNReal.coe_toNNReal hlt.ne]
    exact hterm.trans_le (le_iSup (fun l : Fin d → ℤ ↦
      (‖(if h : k + l ∈ Λ ∧ l ∈ Λ then A ⟨k + l, h.1⟩ ⟨l, h.2⟩ else 0)‖₊ : ℝ≥0∞)) p.2.1)
  · exact bot_le

private lemma ofSubMatrix_kernel_lt_top {Λ : Finset (Fin d → ℤ)} (A : Matrix Λ Λ ℂ) :
    (∑' k : Fin d → ℤ, ⨆ l : Fin d → ℤ,
      (‖(if h : k + l ∈ Λ ∧ l ∈ Λ then A ⟨k + l, h.1⟩ ⟨l, h.2⟩ else 0)‖₊ : ℝ≥0∞)) < ⊤ := by
  simp_rw [ofSubMatrix_diagSup_eq A]
  rw [tsum_eq_sum (s := diffFinset Λ Λ) fun k hk ↦ by simp [rectMatDiagSup_eq_zero_of_not_mem A hk]]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.coe_lt_top

/-- Matrix entries of `ofSubMatrix A`. -/
theorem opEntry_ofSubMatrix {Λ : Finset (Fin d → ℤ)} (A : Matrix Λ Λ ℂ) (m n : Fin d → ℤ) :
    opEntry (ofSubMatrix A) m n = if h : m ∈ Λ ∧ n ∈ Λ then A ⟨m, h.1⟩ ⟨n, h.2⟩ else 0 :=
  opEntry_ofKernel (ofSubMatrix_kernel_lt_top A) m n

theorem inBlockOp_ofSubMatrix {Λ : Finset (Fin d → ℤ)} (A : Matrix Λ Λ ℂ) :
    InBlockOp (Λ : Set (Fin d → ℤ)) (Λ : Set (Fin d → ℤ)) (ofSubMatrix A) :=
  inBlockOp_iff_opEntry.mpr fun m n hmn ↦ by
    have hnot : ¬ (m ∈ Λ ∧ n ∈ Λ) := not_and_or.mpr hmn
    simp only [opEntry_ofSubMatrix, hnot, ↓reduceDIte]

@[simp] theorem toSubMatrix_ofSubMatrix {Λ : Finset (Fin d → ℤ)} (A : Matrix Λ Λ ℂ) :
    toSubMatrix (ofSubMatrix A) Λ = A := by
  ext m n; simp [toSubMatrix_apply, opEntry_ofSubMatrix, m.2, n.2]
@[simp] theorem ofSubMatrix_toSubMatrix (M : L2Op d) (Λ : Finset (Fin d → ℤ)) :
    ofSubMatrix (toSubMatrix M Λ) = restrictSub M (Λ : Set (Fin d → ℤ)) :=
  ext_opEntry fun m n ↦ by
    rw [opEntry_ofSubMatrix, opEntry_restrictSub]
    by_cases hm : m ∈ Λ <;> by_cases hn : n ∈ Λ <;> simp [hm, hn]
@[simp] theorem toSubMatrix_restrictSub (M : L2Op d) (Λ : Finset (Fin d → ℤ)) :
    toSubMatrix (restrictSub M (Λ : Set (Fin d → ℤ))) Λ = toSubMatrix M Λ := by
  ext m n; simp [toSubMatrix_apply, opEntry_restrictSub]
@[simp] theorem toSubMatrix_add (M N : L2Op d) (Λ : Finset (Fin d → ℤ)) :
    toSubMatrix (M + N) Λ = toSubMatrix M Λ + toSubMatrix N Λ := by
  ext m n; simp [toSubMatrix_apply]
@[simp] theorem toSubMatrix_smul (c : ℂ) (M : L2Op d) (Λ : Finset (Fin d → ℤ)) :
    toSubMatrix (c • M) Λ = c • toSubMatrix M Λ := by
  ext m n; simp [toSubMatrix_apply]
@[simp] theorem toSubMatrix_restrictOp (Λ : Finset (Fin d → ℤ)) :
    toSubMatrix (restrictOp (Λ : Set (Fin d → ℤ))) Λ = 1 := by
  ext m n
  rw [toSubMatrix_apply, opEntry_restrictOp, Set.indicator_of_mem (Finset.mem_coe.mpr m.2),
    Matrix.one_apply]
  by_cases h : m = n
  · subst h; simp
  · simp [h, Subtype.coe_ne_coe.mpr h]
theorem ofSubMatrix_one (Λ : Finset (Fin d → ℤ)) :
    ofSubMatrix (1 : Matrix Λ Λ ℂ) = restrictOp (Λ : Set (Fin d → ℤ)) := by
  rw [← toSubMatrix_restrictOp Λ, ofSubMatrix_toSubMatrix, restrictSub_def,
    restrictOp_comp_self, restrictOp_comp_self]

theorem toSubMatrix_comp {M N : L2Op d} {Λ : Finset (Fin d → ℤ)}
    (hM : InBlockOp (Λ : Set (Fin d → ℤ)) (Λ : Set (Fin d → ℤ)) M) :
    toSubMatrix (M ∘L N) Λ = toSubMatrix M Λ * toSubMatrix N Λ := by
  ext m n
  rw [toSubMatrix_apply, opEntry_comp, Matrix.mul_apply,
    tsum_eq_sum (s := Λ) fun k hk ↦ by rw [inBlockOp_iff_opEntry.mp hM m.1 k (Or.inr hk), zero_mul],
    ← Finset.sum_attach Λ]; rfl

theorem toSubMatrix_comp_right {M N : L2Op d} {Λ : Finset (Fin d → ℤ)}
    (hN : InBlockOp (Λ : Set (Fin d → ℤ)) (Λ : Set (Fin d → ℤ)) N) :
    toSubMatrix (M ∘L N) Λ = toSubMatrix M Λ * toSubMatrix N Λ := by
  ext m n
  rw [toSubMatrix_apply, opEntry_comp, Matrix.mul_apply,
    tsum_eq_sum (s := Λ) fun k hk ↦ by rw [inBlockOp_iff_opEntry.mp hN k n.1 (Or.inl hk), mul_zero],
    ← Finset.sum_attach Λ]; rfl

theorem ofSubMatrix_mul {Λ : Finset (Fin d → ℤ)} (A B : Matrix Λ Λ ℂ) :
    ofSubMatrix (A * B) = ofSubMatrix A ∘L ofSubMatrix B := by
  have h1 : toSubMatrix (ofSubMatrix A ∘L ofSubMatrix B) Λ = A * B := by
    rw [toSubMatrix_comp (inBlockOp_ofSubMatrix A), toSubMatrix_ofSubMatrix,
      toSubMatrix_ofSubMatrix]
  have hblk := inBlockOp_comp (inBlockOp_ofSubMatrix A) (inBlockOp_ofSubMatrix B)
  rw [← h1, ofSubMatrix_toSubMatrix, restrictSub_def, inBlockOp_iff.mp hblk]

/-- Exact equality `sobolevNorm 0 (ofSubMatrix A) = ENNReal.ofReal (matZeroNorm A)`. -/
theorem sobolevNorm_zero_ofSubMatrix_eq_matZeroNorm {Λ : Finset (Fin d → ℤ)} (A : Matrix Λ Λ ℂ) :
    sobolevNorm 0 (ofSubMatrix A) = ENNReal.ofReal (matZeroNorm A) := by
  have hdef : matZeroNorm A = ∑ k ∈ diffFinset Λ Λ, (rectMatDiagSup A k : ℝ) :=
    rectMatZeroNorm_def A
  rw [ofSubMatrix_def, sobolevNorm_ofKernel (ofSubMatrix_kernel_lt_top A) 0]
  simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one, ofSubMatrix_diagSup_eq A]
  rw [tsum_eq_sum (s := diffFinset Λ Λ) fun k hk ↦ by simp [rectMatDiagSup_eq_zero_of_not_mem A hk],
    hdef, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ NNReal.coe_nonneg _]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_coe_nnreal.symm

/-- Exact `0`-Sobolev norm identity for `restrictSub M Λ` via `toSubMatrix M Λ`. -/
theorem sobolevNorm_zero_restrictSub_eq_matZeroNorm (M : L2Op d) (Λ : Finset (Fin d → ℤ)) :
    sobolevNorm 0 (restrictSub M (Λ : Set (Fin d → ℤ))) =
      ENNReal.ofReal (matZeroNorm (toSubMatrix M Λ)) := by
  rw [← ofSubMatrix_toSubMatrix M Λ, sobolevNorm_zero_ofSubMatrix_eq_matZeroNorm]

/-- On a finite subset `Λ`, block invertibility of `T` is equivalent to
`IsUnit (toSubMatrix T Λ).det`. -/
theorem isInvertibleOn_iff_isUnit_det (Λ : Finset (Fin d → ℤ)) (T : L2Op d) :
    IsInvertibleOn (Λ : Set (Fin d → ℤ)) T ↔ IsUnit (toSubMatrix T Λ).det := by
  constructor
  · rintro ⟨G, hG, hL, _⟩
    have hmul : toSubMatrix G Λ * toSubMatrix T Λ = 1 := by
      have h1 := congrArg (fun X ↦ toSubMatrix X Λ) hL
      rwa [toSubMatrix_comp hG, toSubMatrix_restrictSub, toSubMatrix_restrictOp] at h1
    exact isUnit_iff_exists_inv.mpr
      ⟨(toSubMatrix G Λ).det, by rw [mul_comm, ← Matrix.det_mul, hmul, Matrix.det_one]⟩
  · intro hdet
    refine ⟨ofSubMatrix (toSubMatrix T Λ)⁻¹, inBlockOp_ofSubMatrix _, ?_, ?_⟩
    · rw [← ofSubMatrix_toSubMatrix T Λ, ← ofSubMatrix_mul, Matrix.nonsing_inv_mul _ hdet,
        ofSubMatrix_one]
    · rw [← ofSubMatrix_toSubMatrix T Λ, ← ofSubMatrix_mul, Matrix.mul_nonsing_inv _ hdet,
        ofSubMatrix_one]

/-- On a finite subset `Λ`, any left inverse of `restrictSub T Λ` is automatically a two-sided
inverse and equals `greenOp Λ T`. -/
theorem isInvertibleOn_of_leftInverse_finite {Λ : Finset (Fin d → ℤ)} {T N : L2Op d}
    (hN : IsLeftInverse (Λ : Set (Fin d → ℤ)) (Λ : Set (Fin d → ℤ))
      (restrictSub T (Λ : Set (Fin d → ℤ))) N) :
    IsInvertibleOn (Λ : Set (Fin d → ℤ)) T ∧ greenOp (Λ : Set (Fin d → ℤ)) T = N := by
  rcases isLeftInverse_iff.mp hN with ⟨_, hN_blk, hNM⟩
  have hmulL : toSubMatrix N Λ * toSubMatrix T Λ = 1 := by
    have h1 := congrArg (fun X ↦ toSubMatrix X Λ) hNM
    rwa [toSubMatrix_comp hN_blk, toSubMatrix_restrictSub, toSubMatrix_restrictOp] at h1
  have hdet : IsUnit (toSubMatrix T Λ).det :=
    isUnit_iff_exists_inv.mpr
      ⟨(toSubMatrix N Λ).det, by rw [mul_comm, ← Matrix.det_mul, hmulL, Matrix.det_one]⟩
  have hNeq_inv : toSubMatrix N Λ = (toSubMatrix T Λ)⁻¹ := by
    calc toSubMatrix N Λ = toSubMatrix N Λ * (toSubMatrix T Λ * (toSubMatrix T Λ)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = (toSubMatrix N Λ * toSubMatrix T Λ) * (toSubMatrix T Λ)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (toSubMatrix T Λ)⁻¹ := by rw [hmulL, Matrix.one_mul]
  have hR : restrictSub T (Λ : Set (Fin d → ℤ)) ∘L N = restrictOp (Λ : Set (Fin d → ℤ)) := by
    have hN_eq : ofSubMatrix (toSubMatrix N Λ) = N := by
      rw [ofSubMatrix_toSubMatrix, restrictSub_def, inBlockOp_iff.mp hN_blk]
    rw [← ofSubMatrix_toSubMatrix T Λ, ← hN_eq, ← ofSubMatrix_mul, hNeq_inv,
      Matrix.mul_nonsing_inv _ hdet, ofSubMatrix_one]
  exact ⟨⟨N, hN_blk, hNM, hR⟩, (greenOp_unique hN_blk hNM hR).symm⟩

/-- On a finite invertible subset `Λ`, `toSubMatrix (greenOp Λ T) Λ = (toSubMatrix T Λ)⁻¹`. -/
theorem toSubMatrix_greenOp_eq_inv {Λ : Finset (Fin d → ℤ)} {T : L2Op d}
    (h : IsInvertibleOn (Λ : Set (Fin d → ℤ)) T) :
    toSubMatrix (greenOp (Λ : Set (Fin d → ℤ)) T) Λ = (toSubMatrix T Λ)⁻¹ := by
  have hdet := (isInvertibleOn_iff_isUnit_det Λ T).mp h
  have hmul : toSubMatrix (greenOp (Λ : Set (Fin d → ℤ)) T) Λ * toSubMatrix T Λ = 1 := by
    have h1 := congrArg (fun X ↦ toSubMatrix X Λ) (greenOp_comp_restrictSub h)
    rwa [toSubMatrix_comp (greenOp_inBlockOp _ _), toSubMatrix_restrictSub,
      toSubMatrix_restrictOp] at h1
  calc toSubMatrix (greenOp (Λ : Set (Fin d → ℤ)) T) Λ
      = toSubMatrix (greenOp (Λ : Set (Fin d → ℤ)) T) Λ *
          (toSubMatrix T Λ * (toSubMatrix T Λ)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (toSubMatrix (greenOp (Λ : Set (Fin d → ℤ)) T) Λ * toSubMatrix T Λ) *
          (toSubMatrix T Λ)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = (toSubMatrix T Λ)⁻¹ := by rw [hmul, Matrix.one_mul]

/-- Exact `0`-Sobolev norm identity for `greenOp Λ T` via `(toSubMatrix T Λ)⁻¹`. -/
theorem sobolevNorm_zero_greenOp_eq_matZeroNorm_inv {Λ : Finset (Fin d → ℤ)} {T : L2Op d}
    (hdet : IsUnit (toSubMatrix T Λ).det) :
    sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) T) =
      ENNReal.ofReal (matZeroNorm (toSubMatrix T Λ)⁻¹) := by
  have hinv := (isInvertibleOn_iff_isUnit_det Λ T).mpr hdet
  have hsub : restrictSub (greenOp (Λ : Set (Fin d → ℤ)) T) (Λ : Set (Fin d → ℤ)) =
      greenOp (Λ : Set (Fin d → ℤ)) T := by
    rw [restrictSub_def, inBlockOp_iff.mp (greenOp_inBlockOp _ _)]
  rw [← hsub, sobolevNorm_zero_restrictSub_eq_matZeroNorm, toSubMatrix_greenOp_eq_inv hinv]

/-! #### Translation invariance for `shiftedOp` -/

/-- Real-coordinate shift map `n ↦ (n : ℝ^d) - k` embedding `ℤ^d` into `ℝ^d`. -/
def shiftToReal (k : Fin d → ℝ) (n : Fin d → ℤ) : Fin d → ℝ := (fun i ↦ (n i : ℝ)) - k
theorem shiftToReal_def (k : Fin d → ℝ) (n : Fin d → ℤ) :
    shiftToReal k n = (fun i ↦ (n i : ℝ)) - k := by rfl

theorem shiftToReal_injective (k : Fin d → ℝ) : Function.Injective (shiftToReal k) := by
  intro m n h; ext i; exact Int.cast_injective (sub_left_injective (congrFun h i))

/-- Bijection `↥Λ ≃ ↥(Λ.image (shiftToReal k))` induced by `n ↦ (n : ℝ^d) - k`. -/
def shiftEquiv [DecidableEq (Fin d → ℝ)] (k : Fin d → ℝ) (Λ : Finset (Fin d → ℤ)) :
    ↥Λ ≃ ↥(Λ.image (shiftToReal k)) :=
  Equiv.ofBijective
    (fun m ↦ ⟨shiftToReal k m.1, Finset.mem_image_of_mem _ m.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (shiftToReal_injective k (congrArg Subtype.val h)),
      fun r ↦ by obtain ⟨m, hm, hr⟩ := Finset.mem_image.mp r.2; exact ⟨⟨m, hm⟩, Subtype.ext hr⟩⟩
@[simp, grind =] theorem shiftEquiv_apply_val [DecidableEq (Fin d → ℝ)] (k : Fin d → ℝ)
    (Λ : Finset (Fin d → ℤ)) (m : Λ) : (shiftEquiv k Λ m).1 = shiftToReal k m.1 := by rfl

/-- Lift a hopping function `φ : (Fin d → ℤ) → ℂ` to `(Fin d → ℝ) → ℂ`, supported on `ℤ^d`. -/
def liftHopping (φ : (Fin d → ℤ) → ℂ) : (Fin d → ℝ) → ℂ :=
  Function.extend (fun (n : Fin d → ℤ) (i : Fin d) ↦ (n i : ℝ)) φ 0
theorem liftHopping_def (φ : (Fin d → ℤ) → ℂ) :
    liftHopping φ = Function.extend (fun (n : Fin d → ℤ) (i : Fin d) ↦ (n i : ℝ)) φ 0 := by rfl

@[simp] theorem liftHopping_intCast (φ : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    liftHopping φ (fun i ↦ (n i : ℝ)) = φ n := by
  rw [liftHopping_def]
  exact Function.Injective.extend_apply
    (fun (_ _ : Fin d → ℤ) h ↦ funext fun i ↦ Int.cast_injective (congrFun h i))
    φ (0 : (Fin d → ℝ) → ℂ) n

/-- Reindexing a matrix by `shiftEquiv k Λ` preserves `matZeroNorm` exactly. -/
theorem matZeroNorm_submatrix_shiftEquiv [DecidableEq (Fin d → ℝ)] (k : Fin d → ℝ)
    (Λ : Finset (Fin d → ℤ)) (A : Matrix ↥(Λ.image (shiftToReal k)) ↥(Λ.image (shiftToReal k)) ℂ) :
    matZeroNorm (A.submatrix (shiftEquiv k Λ) (shiftEquiv k Λ)) = matZeroNorm A := by
  let emb : (Fin d → ℤ) → (Fin d → ℝ) := fun u i ↦ (u i : ℝ)
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    funext fun i ↦ Int.cast_injective (congrFun h i)
  have hdiff_sub (m n : Λ) : (shiftEquiv k Λ m).1 - (shiftEquiv k Λ n).1 = emb (m.1 - n.1) := by
    ext i; simp [shiftEquiv_apply_val, shiftToReal_def, emb]
  have hdiff_eq : diffFinset (Λ.image (shiftToReal k)) (Λ.image (shiftToReal k)) =
      (diffFinset Λ Λ).image emb := by
    ext r; simp only [mem_diffFinset, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, _, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨m - n, ⟨m, hm, n, hn, rfl⟩, by ext i; simp [shiftToReal_def, emb]⟩
    · rintro ⟨_, ⟨m, hm, n, hn, rfl⟩, rfl⟩
      exact ⟨shiftToReal k m, ⟨m, hm, rfl⟩, shiftToReal k n, ⟨n, hn, rfl⟩,
        by ext i; simp [shiftToReal_def, emb]⟩
  have hdiag (u : Fin d → ℤ) :
      rectMatDiagSup (A.submatrix (shiftEquiv k Λ) (shiftEquiv k Λ)) u =
        rectMatDiagSup A (emb u) := by
    refine le_antisymm ?_ ?_
    · rw [rectMatDiagSup_def]; refine Finset.sup_le fun p _ ↦ ?_
      split_ifs with hp
      · rw [Matrix.submatrix_apply, ← hp, ← hdiff_sub]
        exact nnnorm_entry_le_rectMatDiagSup A (shiftEquiv k Λ p.1) (shiftEquiv k Λ p.2)
      · exact bot_le
    · rw [rectMatDiagSup_def]; refine Finset.sup_le fun q _ ↦ ?_
      split_ifs with hq
      · let m := (shiftEquiv k Λ).symm q.1; let n := (shiftEquiv k Λ).symm q.2
        have hq1 : shiftEquiv k Λ m = q.1 := (shiftEquiv k Λ).apply_symm_apply q.1
        have hq2 : shiftEquiv k Λ n = q.2 := (shiftEquiv k Λ).apply_symm_apply q.2
        have hmn : m.1 - n.1 = u := hemb_inj (by rw [← hdiff_sub m n, hq1, hq2, hq])
        simpa [Matrix.submatrix_apply, hq1, hq2, hmn] using
          nnnorm_entry_le_rectMatDiagSup (A.submatrix (shiftEquiv k Λ) (shiftEquiv k Λ)) m n
      · exact bot_le
  have h1 : matZeroNorm (A.submatrix (shiftEquiv k Λ) (shiftEquiv k Λ)) =
      ∑ u ∈ diffFinset Λ Λ,
        (rectMatDiagSup (A.submatrix (shiftEquiv k Λ) (shiftEquiv k Λ)) u : ℝ) :=
    rectMatZeroNorm_def _
  have h2 : matZeroNorm A = ∑ r ∈ diffFinset (Λ.image (shiftToReal k)) (Λ.image (shiftToReal k)),
      (rectMatDiagSup A r : ℝ) := rectMatZeroNorm_def A
  rw [h1, h2, hdiff_eq, Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [hdiag u]

/-- Real-shift translation bridge: `toSubMatrix (shiftedOp v ω φ ε θ E) Λ` equals the submatrix
of `blockOpMat (Λ.image (shiftToReal k)) v ω E ε (liftHopping φ) (θ + k · ω)` under
`shiftEquiv k Λ`. -/
theorem toSubMatrix_shiftedOp_eq_submatrix_blockOpMat [DecidableEq (Fin d → ℝ)]
    (k : Fin d → ℝ) (Λ : Finset (Fin d → ℤ)) (v : ℂ → ℂ) (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ}
    (ε θ E : ℂ) (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤)
    (hv : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖)) :
    toSubMatrix (shiftedOp v ω φ ε θ E) Λ =
      (blockOpMat (Λ.image (shiftToReal k)) v ω E ε (liftHopping φ)
        (θ + (realDotOmega k ω : ℂ))).submatrix (shiftEquiv k Λ) (shiftEquiv k Λ) := by
  ext m n
  rw [toSubMatrix_apply, opEntry_shiftedOp ε θ E hφ hv, Matrix.submatrix_apply, blockOpMat_apply]
  have hsub : (shiftEquiv k Λ m).1 - (shiftEquiv k Λ n).1 = fun i ↦ ((m.1 - n.1) i : ℝ) := by
    ext i; simp [shiftEquiv_apply_val, shiftToReal_def]
  rw [hsub, liftHopping_intCast]
  have hdot : (∑ i : Fin d, (shiftEquiv k Λ m).1 i * ω i : ℝ) =
      dotOmega m.1 ω - realDotOmega k ω := by
    simp only [shiftEquiv_apply_val, shiftToReal_def, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib, dotOmega_def, realDotOmega_def]
  have harg : θ + (realDotOmega k ω : ℂ) +
      ((∑ i : Fin d, (shiftEquiv k Λ m).1 i * ω i : ℝ) : ℂ) = θ + (dotOmega m.1 ω : ℂ) := by
    rw [hdot, Complex.ofReal_sub]; ring
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte, harg, add_comm]
  · simp [hmn, (shiftEquiv k Λ).injective.ne hmn]

/-- Translation invariance of the finite-volume determinant under real shifts `k : Fin d → ℝ`. -/
theorem det_toSubMatrix_shiftedOp_eq_det_blockOpMat [DecidableEq (Fin d → ℝ)]
    (k : Fin d → ℝ) (Λ : Finset (Fin d → ℤ)) (v : ℂ → ℂ) (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ}
    (ε θ E : ℂ) (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤)
    (hv : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖)) :
    (toSubMatrix (shiftedOp v ω φ ε θ E) Λ).det =
      (blockOpMat (Λ.image (shiftToReal k)) v ω E ε (liftHopping φ)
        (θ + (realDotOmega k ω : ℂ))).det := by
  rw [toSubMatrix_shiftedOp_eq_submatrix_blockOpMat k Λ v ω ε θ E hφ hv,
    Matrix.det_submatrix_equiv_self]

/-- Translation invariance of `matZeroNorm` for `shiftedOp` under real shifts `k : Fin d → ℝ`. -/
theorem matZeroNorm_toSubMatrix_shiftedOp_eq_blockOpMat [DecidableEq (Fin d → ℝ)]
    (k : Fin d → ℝ) (Λ : Finset (Fin d → ℤ)) (v : ℂ → ℂ) (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ}
    (ε θ E : ℂ) (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤)
    (hv : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖)) :
    matZeroNorm (toSubMatrix (shiftedOp v ω φ ε θ E) Λ) =
      matZeroNorm (blockOpMat (Λ.image (shiftToReal k)) v ω E ε (liftHopping φ)
        (θ + (realDotOmega k ω : ℂ))) := by
  rw [toSubMatrix_shiftedOp_eq_submatrix_blockOpMat k Λ v ω ε θ E hφ hv,
    matZeroNorm_submatrix_shiftEquiv]

/-- Translation invariance of `sobolevNorm 0 (greenOp Λ (shiftedOp ...))` via `blockOpMat`. -/
theorem sobolevNorm_zero_greenOp_shiftedOp_eq_blockOpMat [DecidableEq (Fin d → ℝ)]
    (k : Fin d → ℝ) (Λ : Finset (Fin d → ℤ)) (v : ℂ → ℂ) (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ}
    (ε θ E : ℂ) (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤)
    (hv : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖))
    (hdet : IsUnit (blockOpMat (Λ.image (shiftToReal k)) v ω E ε (liftHopping φ)
      (θ + (realDotOmega k ω : ℂ))).det) :
    sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε θ E)) =
      ENNReal.ofReal (matZeroNorm (blockOpMat (Λ.image (shiftToReal k)) v ω E ε (liftHopping φ)
        (θ + (realDotOmega k ω : ℂ)))⁻¹) := by
  have hdet' : IsUnit (toSubMatrix (shiftedOp v ω φ ε θ E) Λ).det := by
    rwa [det_toSubMatrix_shiftedOp_eq_det_blockOpMat k Λ v ω ε θ E hφ hv]
  rw [sobolevNorm_zero_greenOp_eq_matZeroNorm_inv hdet',
    toSubMatrix_shiftedOp_eq_submatrix_blockOpMat k Λ v ω ε θ E hφ hv,
    Matrix.inv_submatrix_equiv, matZeroNorm_submatrix_shiftEquiv]

/-- Integer-shift conjugation identity for `shiftedOp`: shifting by `k ∈ ℤ^d` shifts `θ` by
`k · ω`. -/
theorem conj_shiftOp_shiftedOp (k : Fin d → ℤ) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    {φ : (Fin d → ℤ) → ℂ} (ε θ E : ℂ) (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤)
    (hv : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖)) :
    shiftOp (-k) ∘L shiftedOp v ω φ ε θ E ∘L shiftOp k =
      shiftedOp v ω φ ε (θ + (dotOmega k ω : ℂ)) E := by
  have hv' : BddAbove (Set.range fun n : Fin d → ℤ ↦
      ‖v (θ + (dotOmega k ω : ℂ) + (dotOmega n ω : ℂ))‖) := by
    obtain ⟨C, hC⟩ := hv; refine ⟨C, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp only
    rw [add_assoc, ← Complex.ofReal_add, ← dotOmega_add]; exact hC ⟨k + n, rfl⟩
  refine ext_opEntry fun m n ↦ ?_
  rw [opEntry_conj_shiftOp, opEntry_shiftedOp ε θ E hφ hv,
    opEntry_shiftedOp ε (θ + (dotOmega k ω : ℂ)) E hφ hv']
  have h1 : m + k - (n + k) = m - n := by abel
  have h2 : θ + (dotOmega (m + k) ω : ℂ) = θ + (dotOmega k ω : ℂ) + (dotOmega m ω : ℂ) := by
    rw [dotOmega_add, Complex.ofReal_add]; ring
  rw [h1]
  by_cases hmn : m = n
  · subst hmn; rw [h2]; simp
  · simp [hmn, show m + k ≠ n + k from fun h ↦ hmn (add_right_cancel h)]

/-- Integer-shift invariance of `sobolevNorm α` for `greenOp` of `shiftedOp`. -/
theorem sobolevNorm_greenOp_translate_int (α : ℝ) (k : Fin d → ℤ) (Λ : Set (Fin d → ℤ))
    (v : ℂ → ℂ) (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ} (ε θ E : ℂ)
    (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤)
    (hv : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖)) :
    sobolevNorm α (greenOp Λ (shiftedOp v ω φ ε θ E)) =
      sobolevNorm α (greenOp ((· + k) ⁻¹' Λ) (shiftedOp v ω φ ε (θ + (dotOmega k ω : ℂ)) E)) := by
  set T := shiftedOp v ω φ ε θ E
  set T' := shiftedOp v ω φ ε (θ + (dotOmega k ω : ℂ)) E
  set Λ' := (· + k) ⁻¹' Λ
  have hR : shiftOp (-k) ∘L restrictOp Λ ∘L shiftOp k = restrictOp Λ' := ext_opEntry fun m n ↦ by
    rw [opEntry_conj_shiftOp, opEntry_restrictOp, opEntry_restrictOp]
    by_cases hmn : m = n
    · subst hmn; by_cases hm : m + k ∈ Λ <;> simp [Λ', hm]
    · by_cases hm : m + k ∈ Λ <;> simp [Λ', hm, hmn, add_left_inj]
  have hT' : shiftOp (-k) ∘L T ∘L shiftOp k = T' := conj_shiftOp_shiftedOp k v ω ε θ E hφ hv
  have hsub : shiftOp (-k) ∘L restrictSub T Λ ∘L shiftOp k = restrictSub T' Λ' :=
    ext_opEntry fun m n ↦ by
      have hTe := congrArg (fun X ↦ opEntry X m n) hT'; rw [opEntry_conj_shiftOp] at hTe
      rw [opEntry_conj_shiftOp, opEntry_restrictSub, opEntry_restrictSub]
      by_cases hm : m + k ∈ Λ <;> by_cases hn : n + k ∈ Λ <;> simp [Λ', hm, hn, hTe]
  have hconj_comp (u : Fin d → ℤ) (A B : L2Op d) :
      (shiftOp (-u) ∘L A ∘L shiftOp u) ∘L (shiftOp (-u) ∘L B ∘L shiftOp u) =
        shiftOp (-u) ∘L (A ∘L B) ∘L shiftOp u := ext_opEntry fun m n ↦ by
    rw [opEntry_conj_shiftOp, opEntry_comp, opEntry_comp]
    simp_rw [opEntry_conj_shiftOp]
    exact (Equiv.addRight u).tsum_eq fun l ↦ opEntry A (m + u) l * opEntry B l (n + u)
  have hconj_back (A : L2Op d) :
      shiftOp k ∘L (shiftOp (-k) ∘L A ∘L shiftOp k) ∘L shiftOp (-k) = A := ext_opEntry fun m n ↦ by
    have h1 := opEntry_conj_shiftOp (-k) (shiftOp (-k) ∘L A ∘L shiftOp k) m n
    rw [neg_neg, opEntry_conj_shiftOp, neg_add_cancel_right, neg_add_cancel_right] at h1; exact h1
  by_cases hinv : IsInvertibleOn Λ T
  · let G' := shiftOp (-k) ∘L greenOp Λ T ∘L shiftOp k
    have hG'_blk : InBlockOp Λ' Λ' G' := by
      rw [inBlockOp_iff, ← hR, hconj_comp, hconj_comp, inBlockOp_iff.mp (greenOp_inBlockOp Λ T)]
    have hG'_L : G' ∘L restrictSub T' Λ' = restrictOp Λ' := by
      rw [← hsub, hconj_comp, greenOp_comp_restrictSub hinv, hR]
    have hG'_R : restrictSub T' Λ' ∘L G' = restrictOp Λ' := by
      rw [← hsub, hconj_comp, restrictSub_comp_greenOp hinv, hR]
    rw [← greenOp_unique hG'_blk hG'_L hG'_R, sobolevNorm_conj_shiftOp]
  · have hinv' : ¬ IsInvertibleOn Λ' T' := by
      rintro ⟨G', hG'_blk, hG'_L, hG'_R⟩
      have hcc (A B : L2Op d) := by simpa only [neg_neg] using hconj_comp (-k) A B
      refine hinv ⟨shiftOp k ∘L G' ∘L shiftOp (-k), ?_, ?_, ?_⟩
      · rw [inBlockOp_iff, ← hconj_back (restrictOp Λ), hR, hcc, hcc, inBlockOp_iff.mp hG'_blk]
      · rw [← hconj_back (restrictSub T Λ), hsub, hcc, hG'_L, ← hR, hconj_back]
      · rw [← hconj_back (restrictSub T Λ), hsub, hcc, hG'_R, ← hR, hconj_back]
    simp only [greenOp_def, hinv, hinv', ↓reduceDIte]

/-! #### Resolvent identity and Poisson's identity -/

/-- Operator-level resolvent identity for invertible subsets `X ⊆ Y`. -/
theorem greenOp_resolvent_identity {X Y : Set (Fin d → ℤ)} {T : L2Op d} (hXY : X ⊆ Y)
    (hX : IsInvertibleOn X T) (hY : IsInvertibleOn Y T) :
    restrictOp X ∘L greenOp Y T - greenOp X T =
      -(greenOp X T ∘L T ∘L restrictOp (Y \ X) ∘L greenOp Y T) := by
  set GX := greenOp X T; set GY := greenOp Y T
  have hGX_blk := greenOp_inBlockOp X T
  have hRY : restrictOp Y = restrictOp X + restrictOp (Y \ X) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hXY]
    exact restrictOp_union_of_disjoint disjoint_sdiff_self_right
  have h1 : GX ∘L restrictOp Y = GX := by
    calc GX ∘L restrictOp Y = (GX ∘L restrictOp X) ∘L restrictOp Y := by
          rw [inBlockOp_comp_restrictOp_right hGX_blk]
      _ = GX ∘L (restrictOp X ∘L restrictOp Y) := ContinuousLinearMap.comp_assoc _ _ _
      _ = GX ∘L restrictOp X := by rw [restrictOp_comp_of_subset hXY]
      _ = GX := inBlockOp_comp_restrictOp_right hGX_blk
  have h2 : GX = restrictOp X ∘L GY + GX ∘L T ∘L restrictOp (Y \ X) ∘L GY := by
    calc GX = GX ∘L restrictOp Y := h1.symm
      _ = GX ∘L (restrictSub T Y ∘L GY) := by rw [restrictSub_comp_greenOp hY]
      _ = (GX ∘L restrictOp Y) ∘L T ∘L (restrictOp Y ∘L GY) := by
          simp only [restrictSub_def, ContinuousLinearMap.comp_assoc]
      _ = GX ∘L T ∘L (restrictOp Y ∘L GY) := by rw [h1]
      _ = GX ∘L T ∘L (restrictOp X ∘L GY + restrictOp (Y \ X) ∘L GY) := by
          rw [hRY, ContinuousLinearMap.add_comp]
      _ = (GX ∘L restrictSub T X) ∘L GY + GX ∘L T ∘L restrictOp (Y \ X) ∘L GY := by
          rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]; congr 1
          simp only [restrictSub_def, ← ContinuousLinearMap.comp_assoc]
          rw [inBlockOp_comp_restrictOp_right hGX_blk]
      _ = restrictOp X ∘L GY + GX ∘L T ∘L restrictOp (Y \ X) ∘L GY := by
          rw [greenOp_comp_restrictSub hX]
  rw [eq_sub_iff_add_eq.mpr h2.symm]; abel

/-- Entrywise resolvent identity for finite invertible subsets `X ⊆ Y`. -/
theorem greenOp_sub_entry_eq {X Y : Finset (Fin d → ℤ)} {T : L2Op d} (hXY : X ⊆ Y)
    (hX : IsInvertibleOn (X : Set (Fin d → ℤ)) T) (hY : IsInvertibleOn (Y : Set (Fin d → ℤ)) T)
    {m n : Fin d → ℤ} (hm : m ∈ X) :
    opEntry (greenOp (Y : Set (Fin d → ℤ)) T) m n -
        (if n ∈ X then opEntry (greenOp (X : Set (Fin d → ℤ)) T) m n else 0) =
      -∑ l ∈ X, ∑ l' ∈ Y \ X,
        opEntry (greenOp (X : Set (Fin d → ℤ)) T) m l * opEntry T l l' *
          opEntry (greenOp (Y : Set (Fin d → ℤ)) T) l' n := by
  have hop := congrArg (fun M ↦ opEntry M m n)
    (greenOp_resolvent_identity (Finset.coe_subset.mpr hXY) hX hY)
  have hGX_blk := greenOp_inBlockOp (X : Set (Fin d → ℤ)) T
  have hLHS : opEntry (restrictOp (X : Set (Fin d → ℤ)) ∘L greenOp (Y : Set (Fin d → ℤ)) T -
      greenOp (X : Set (Fin d → ℤ)) T) m n =
      opEntry (greenOp (Y : Set (Fin d → ℤ)) T) m n -
        (if n ∈ X then opEntry (greenOp (X : Set (Fin d → ℤ)) T) m n else 0) := by
    rw [opEntry_sub, opEntry_restrictOp_comp, Set.indicator_of_mem (Finset.mem_coe.mpr hm)]
    by_cases hn : n ∈ X
    · simp [hn]
    · simp [hn, inBlockOp_iff_opEntry.mp hGX_blk m n (Or.inr hn)]
  have hRHS : opEntry (-(greenOp (X : Set (Fin d → ℤ)) T ∘L T ∘L
      restrictOp ((Y : Set (Fin d → ℤ)) \ (X : Set (Fin d → ℤ))) ∘L
      greenOp (Y : Set (Fin d → ℤ)) T)) m n =
      -∑ l ∈ X, ∑ l' ∈ Y \ X,
        opEntry (greenOp (X : Set (Fin d → ℤ)) T) m l * opEntry T l l' *
          opEntry (greenOp (Y : Set (Fin d → ℤ)) T) l' n := by
    rw [opEntry_neg, opEntry_comp, tsum_eq_sum (s := X) fun l hl ↦ by
      rw [inBlockOp_iff_opEntry.mp hGX_blk m l (Or.inr hl), zero_mul]]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [opEntry_comp, tsum_eq_sum (s := Y \ X) fun l' hl' ↦ by
      have hnot : l' ∉ (Y : Set (Fin d → ℤ)) \ (X : Set (Fin d → ℤ)) := by
        simpa [Finset.mem_sdiff] using hl'
      rw [opEntry_restrictOp_comp, Set.indicator_of_notMem hnot, mul_zero]]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l' hl' ↦ ?_
    have hmem : l' ∈ (Y : Set (Fin d → ℤ)) \ (X : Set (Fin d → ℤ)) := by
      simpa [Finset.mem_sdiff] using hl'
    rw [opEntry_restrictOp_comp, Set.indicator_of_mem hmem, mul_assoc]
  rw [← hLHS, hop, hRHS]

/-- Pointwise Poisson's identity (`\eqref{poi}`): if `T ψ = 0` pointwise and `Λ` is finite and
invertible for `T`, then for every `n ∈ Λ`,
`ψ n = - ∑ n' ∈ Λ, ∑' n'' : {x // x ∉ Λ}, G_Λ(n, n') * T(n', n'') * ψ(n'')`. -/
theorem poisson_identity_pointwise {T : L2Op d} {ψ : (Fin d → ℤ) → ℂ}
    (hψ : ∀ n : Fin d → ℤ,
      Summable (fun k ↦ opEntry T n k * ψ k) ∧ ∑' k, opEntry T n k * ψ k = 0)
    {Λ : Finset (Fin d → ℤ)} (hΛ : IsInvertibleOn (Λ : Set (Fin d → ℤ)) T)
    {n : Fin d → ℤ} (hn : n ∈ Λ) :
    ψ n = -∑ n' ∈ Λ, ∑' n'' : {x : Fin d → ℤ // x ∉ Λ},
      opEntry (greenOp (Λ : Set (Fin d → ℤ)) T) n n' * opEntry T n' n''.1 * ψ n''.1 := by
  have hrow (n' : Fin d → ℤ) :
      ∑ k ∈ Λ, opEntry T n' k * ψ k =
        -∑' n'' : {x : Fin d → ℤ // x ∉ Λ}, opEntry T n' n''.1 * ψ n''.1 := by
    have hs := (hψ n').1
    have hsplit : ∑' k, opEntry T n' k * ψ k = (∑ k ∈ Λ, opEntry T n' k * ψ k) +
        ∑' n'' : {x : Fin d → ℤ // x ∉ Λ}, opEntry T n' n''.1 * ψ n''.1 := by
      rw [← (Equiv.sumCompl (· ∈ Λ)).tsum_eq,
        Summable.tsum_sum (hs.subtype _) (hs.subtype _), tsum_fintype, ← Finset.sum_attach Λ]; rfl
    rw [(hψ n').2] at hsplit; exact eq_neg_of_add_eq_zero_left hsplit.symm
  have hmul : toSubMatrix (greenOp (Λ : Set (Fin d → ℤ)) T) Λ * toSubMatrix T Λ = 1 := by
    have h1 := congrArg (fun X ↦ toSubMatrix X Λ) (greenOp_comp_restrictSub hΛ)
    rwa [toSubMatrix_comp (greenOp_inBlockOp _ _), toSubMatrix_restrictSub,
      toSubMatrix_restrictOp] at h1
  have hLHS : ∑ n' ∈ Λ, opEntry (greenOp (Λ : Set (Fin d → ℤ)) T) n n' *
      ∑ k ∈ Λ, opEntry T n' k * ψ k = ψ n := by
    calc ∑ n' ∈ Λ, opEntry (greenOp (Λ : Set (Fin d → ℤ)) T) n n' *
            ∑ k ∈ Λ, opEntry T n' k * ψ k
        = ∑ n' ∈ Λ, ∑ k ∈ Λ,
            opEntry (greenOp (Λ : Set (Fin d → ℤ)) T) n n' * opEntry T n' k * ψ k :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
      _ = ∑ k ∈ Λ, (∑ n' ∈ Λ, opEntry (greenOp (Λ : Set (Fin d → ℤ)) T) n n' * opEntry T n' k) *
            ψ k := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ k ∈ Λ, (if n = k then (1 : ℂ) else 0) * ψ k := by
          refine Finset.sum_congr rfl fun k hk ↦ congrArg (· * ψ k) ?_
          have hij := congrFun (congrFun hmul ⟨n, hn⟩) ⟨k, hk⟩
          rw [Matrix.mul_apply] at hij
          simp only [toSubMatrix_apply] at hij
          rw [Finset.sum_coe_sort Λ (fun n' ↦
            opEntry (greenOp (Λ : Set (Fin d → ℤ)) T) n n' * opEntry T n' k)] at hij
          rw [hij, Matrix.one_apply]
          by_cases hnk : n = k
          · subst hnk; simp
          · simp [hnk, Subtype.mk.injEq]
      _ = ψ n := by simp [hn]
  calc ψ n = ∑ n' ∈ Λ, opEntry (greenOp (Λ : Set (Fin d → ℤ)) T) n n' *
          ∑ k ∈ Λ, opEntry T n' k * ψ k := hLHS.symm
    _ = ∑ n' ∈ Λ, opEntry (greenOp (Λ : Set (Fin d → ℤ)) T) n n' *
          (-∑' n'' : {x : Fin d → ℤ // x ∉ Λ}, opEntry T n' n''.1 * ψ n''.1) :=
        Finset.sum_congr rfl fun n' _ ↦ by rw [hrow n']
    _ = -∑ n' ∈ Λ, ∑' n'' : {x : Fin d → ℤ // x ∉ Λ},
          opEntry (greenOp (Λ : Set (Fin d → ℤ)) T) n n' * opEntry T n' n''.1 * ψ n''.1 := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun n' _ ↦ ?_
        rw [mul_neg, ← tsum_mul_left]; congr 1; exact tsum_congr fun _ ↦ (mul_assoc _ _ _).symm

end MatrixOperatorBridge

/-! ### 3. Section 4.1 Initial Step — Lemma `\label{dt}` -/

section InitialStep
variable {d : ℕ}

/-- A set `Λ ⊆ ℤ^d` is `0`-good if `Λ ∩ Q_0 = ∅`, i.e. every `k ∈ Λ` satisfies
`δ₀ ≤ min (‖θ + k · ω + θ₀‖_𝕋) (‖θ + k · ω - θ₀‖_𝕋)`. -/
def zeroGoodSet (ω : Fin d → ℝ) (θ θ₀ : ℂ) (δ₀ : ℝ) (Λ : Set (Fin d → ℤ)) : Prop :=
  ∀ k ∈ Λ, δ₀ ≤ min (torusComplexNorm (θ + (dotOmega k ω : ℂ) + θ₀))
    (torusComplexNorm (θ + (dotOmega k ω : ℂ) - θ₀))
theorem zeroGoodSet_def (ω : Fin d → ℝ) (θ θ₀ : ℂ) (δ₀ : ℝ) (Λ : Set (Fin d → ℤ)) :
    zeroGoodSet ω θ θ₀ δ₀ Λ ↔
      ∀ k ∈ Λ, δ₀ ≤ min (torusComplexNorm (θ + (dotOmega k ω : ℂ) + θ₀))
        (torusComplexNorm (θ + (dotOmega k ω : ℂ) - θ₀)) := by rfl

/-- Explicit `α`-dependent constant for the initial `0`-good Green's function estimate. -/
def zeroGoodConst (α : ℝ) : ℝ := (pertConst α).toReal
theorem zeroGoodConst_def (α : ℝ) : zeroGoodConst α = (pertConst α).toReal := by rfl

theorem zeroGoodConst_pos (α : ℝ) : 0 < zeroGoodConst α := by
  rw [zeroGoodConst_def]
  refine ENNReal.toReal_pos ?_ (pertConst_lt_top α).ne
  rw [pertConst_def]
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (tameConst_pos (by omega) α)).ne' (by simp)).ne'

private lemma diagOp_inv_restrictSub {f : (Fin d → ℤ) → ℂ} {Λ : Set (Fin d → ℤ)}
    (hf : BddAbove (Set.range fun n ↦ ‖f n‖))
    (hg : BddAbove (Set.range fun n ↦ ‖Set.indicator Λ (fun k ↦ (f k)⁻¹) n‖))
    (hne : ∀ n ∈ Λ, f n ≠ 0) :
    let D := restrictSub (diagOp f) Λ
    let Dinv := diagOp (Set.indicator Λ fun n ↦ (f n)⁻¹)
    InBlockOp Λ Λ Dinv ∧ Dinv ∘L D = restrictOp Λ ∧ D ∘L Dinv = restrictOp Λ := by
  intro D Dinv
  refine ⟨inBlockOp_iff_opEntry.mpr fun m n hmn ↦ ?_, ext_opEntry fun m n ↦ ?_,
    ext_opEntry fun m n ↦ ?_⟩
  · rw [opEntry_diagOp hg]
    by_cases heq : m = n
    · subst heq; rcases hmn with hm | hm <;> simp [hm]
    · simp [heq]
  · rw [opEntry_comp, tsum_eq_single m (fun k hk ↦ by rw [opEntry_diagOp hg]; simp [Ne.symm hk]),
      opEntry_diagOp hg, opEntry_restrictSub, opEntry_restrictOp]
    simp only [↓reduceIte]
    by_cases hm : m ∈ Λ
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      by_cases hmn : m = n
      · subst hmn; rw [Set.indicator_of_mem hm, opEntry_diagOp hf]
        simp [inv_mul_cancel₀ (hne m hm)]
      · by_cases hn : n ∈ Λ
        · rw [Set.indicator_of_mem hn, opEntry_diagOp hf]; simp [hmn]
        · rw [Set.indicator_of_notMem hn]; simp [hmn]
    · simp [hm]
  · rw [opEntry_comp, tsum_eq_single n (fun k hk ↦ by rw [opEntry_diagOp hg]; simp [hk]),
      opEntry_diagOp hg, opEntry_restrictSub, opEntry_restrictOp]
    simp only [↓reduceIte]
    by_cases hn : n ∈ Λ
    · rw [Set.indicator_of_mem hn]
      by_cases hmn : m = n
      · subst hmn
        rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn, Set.indicator_of_mem hn,
          opEntry_diagOp hf]; simp [mul_inv_cancel₀ (hne m hn)]
      · by_cases hm : m ∈ Λ
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn, Set.indicator_of_mem hm,
            opEntry_diagOp hf]; simp [hmn]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul]
    · rw [Set.indicator_of_notMem hn, mul_zero]
      by_cases hm : m ∈ Λ
      · rw [Set.indicator_of_mem hm]; simp [show m ≠ n from fun h ↦ hn (h ▸ hm)]
      · rw [Set.indicator_of_notMem hm]

/-- **Lemma `\label{dt}`**: Initial step Green's function estimate on any `0`-good set `Λ`. -/
theorem sobolevNorm_greenOp_zeroGood_le {R κ₁ κ₂ α δ₀ W_norm : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hα : 0 ≤ α)
    {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε θ θ₀ : ℂ}
    (hθ : θ ∈ complexStrip (R / 2)) (hθ₀ : θ₀ ∈ complexStrip (R / 2))
    (hδ₀ : 0 < δ₀) (hW0 : 0 ≤ W_norm)
    (hW : sobolevNorm α (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hsmall : 2 * tameConst 2 α * ‖ε‖ * κ₁⁻¹ * δ₀⁻¹ ^ 2 * W_norm ≤ 1 / 2)
    {Λ : Set (Fin d → ℤ)} (hgood : zeroGoodSet ω θ θ₀ δ₀ Λ) :
    IsInvertibleOn Λ (shiftedOp v ω φ ε θ (v θ₀)) ∧
      sobolevNorm α (greenOp Λ (shiftedOp v ω φ ε θ (v θ₀))) ≤
        ENNReal.ofReal (zeroGoodConst α * κ₁⁻¹ * δ₀⁻¹ ^ 2) := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, hκ₁, _, hper, _, hbound⟩
  have hstrip_sub : complexStrip (R / 2) ⊆ complexStrip R := complexStrip_mono (by linarith)
  have hθn_mem (n : Fin d → ℤ) : θ + (dotOmega n ω : ℂ) ∈ complexStrip R :=
    hstrip_sub (mem_complexStrip.mpr (by simpa using mem_complexStrip.mp hθ))
  have hvbdd : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, by
      rintro _ ⟨n, rfl⟩; exact norm_le_stripSupNorm hper hv.continuousOn (hθn_mem n)⟩
  let f : (Fin d → ℤ) → ℂ := fun n ↦ v (θ + (dotOmega n ω : ℂ)) - v θ₀
  have hfbdd : BddAbove (Set.range fun n ↦ ‖f n‖) := bddAbove_potential_sub_const (v θ₀) hvbdd
  have hf_lb {n : Fin d → ℤ} (hn : n ∈ Λ) : κ₁ * δ₀ ^ 2 ≤ ‖f n‖ := by
    have hlow := (hbound (θ + (dotOmega n ω : ℂ)) (hθn_mem n) θ₀ (hstrip_sub hθ₀)).1
    have hmin := hgood n hn
    have hmul : δ₀ * δ₀ ≤ torusComplexNorm (θ + (dotOmega n ω : ℂ) - θ₀) *
        torusComplexNorm (θ + (dotOmega n ω : ℂ) + θ₀) :=
      mul_le_mul (hmin.trans (min_le_right _ _)) (hmin.trans (min_le_left _ _))
        hδ₀.le (torusComplexNorm_nonneg _)
    exact (by nlinarith : κ₁ * δ₀ ^ 2 ≤ _).trans hlow
  let g : (Fin d → ℤ) → ℂ := Set.indicator Λ fun n ↦ (f n)⁻¹
  have hg_norm (n : Fin d → ℤ) : ‖g n‖ ≤ κ₁⁻¹ * δ₀⁻¹ ^ 2 := by
    by_cases hn : n ∈ Λ
    · simp only [g, Set.indicator_of_mem hn, norm_inv]
      calc ‖f n‖⁻¹ ≤ (κ₁ * δ₀ ^ 2)⁻¹ := inv_anti₀ (by positivity) (hf_lb hn)
        _ = κ₁⁻¹ * δ₀⁻¹ ^ 2 := by rw [mul_inv, inv_pow]
    · simp only [g, Set.indicator_of_notMem hn, norm_zero]; positivity
  have hgbdd : BddAbove (Set.range fun n ↦ ‖g n‖) :=
    ⟨κ₁⁻¹ * δ₀⁻¹ ^ 2, by rintro _ ⟨n, rfl⟩; exact hg_norm n⟩
  let D : L2Op d := restrictSub (diagOp f) Λ
  let Dinv : L2Op d := diagOp g
  let W : L2Op d := restrictSub (ε • hoppingOp φ) Λ
  have hT_split : restrictSub (shiftedOp v ω φ ε θ (v θ₀)) Λ = D + W := by
    rw [shiftedOp_eq_smul_hoppingOp_add_diagOp v ω φ ε θ (v θ₀) hvbdd]
    simp only [D, W, restrictSub_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      add_comm]; rfl
  obtain ⟨hDinv_blk, hDinv_D, hD_Dinv⟩ := diagOp_inv_restrictSub hfbdd hgbdd
    fun n hn ↦ norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hf_lb hn))
  have hDinv_norm (β : ℝ) : sobolevNorm β Dinv ≤ ENNReal.ofReal (κ₁⁻¹ * δ₀⁻¹ ^ 2) := by
    rw [sobolevNorm_diagOp β hgbdd]
    exact iSup_le fun n ↦ by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]; exact ENNReal.ofReal_le_ofReal (hg_norm n)
  have hW_norm (β : ℝ) (hβ : β ≤ α) : sobolevNorm β W ≤ ENNReal.ofReal (‖ε‖ * W_norm) :=
    calc sobolevNorm β W ≤ sobolevNorm α W := sobolevNorm_mono hβ W
      _ ≤ sobolevNorm α (ε • hoppingOp φ) := sobolevNorm_restrictSub_le α _ Λ
      _ = (‖ε‖₊ : ℝ≥0∞) * sobolevNorm α (hoppingOp φ) := sobolevNorm_smul α ε _
      _ ≤ (‖ε‖₊ : ℝ≥0∞) * ENNReal.ofReal W_norm := by gcongr
      _ = ENNReal.ofReal (‖ε‖ * W_norm) := by
          rw [ENNReal.ofReal_mul (norm_nonneg ε), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  let K : L2Op d := Dinv ∘L W
  have hK_blk : InBlockOp Λ Λ K := inBlockOp_comp hDinv_blk (inBlockOp_restrictSub _ Λ)
  have hK0 : sobolevNorm 0 K ≤ ENNReal.ofReal (1 / 2) := by
    have h1 : 1 ≤ tameConst 2 α := one_le_tameConst (by omega) α
    have hmul_le : κ₁⁻¹ * δ₀⁻¹ ^ 2 * (‖ε‖ * W_norm) ≤ 1 / 2 := by
      have : 0 ≤ ‖ε‖ * κ₁⁻¹ * δ₀⁻¹ ^ 2 * W_norm := by positivity
      nlinarith
    calc sobolevNorm 0 K ≤ sobolevNorm 0 Dinv * sobolevNorm 0 W := sobolevNorm_zero_comp_le _ _
      _ ≤ ENNReal.ofReal (κ₁⁻¹ * δ₀⁻¹ ^ 2) * ENNReal.ofReal (‖ε‖ * W_norm) :=
          mul_le_mul' (hDinv_norm 0) (hW_norm 0 hα)
      _ = ENNReal.ofReal (κ₁⁻¹ * δ₀⁻¹ ^ 2 * (‖ε‖ * W_norm)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hmul_le
  have hKα : sobolevNorm α K ≤ ENNReal.ofReal (1 / 2) :=
    calc sobolevNorm α K
        ≤ ENNReal.ofReal (tameConst 2 α) *
            (sobolevNorm 0 W * sobolevNorm α Dinv + sobolevNorm 0 Dinv * sobolevNorm α W) :=
          sobolevNorm_comp_le hα Dinv W
      _ ≤ ENNReal.ofReal (tameConst 2 α) *
            (ENNReal.ofReal (‖ε‖ * W_norm) * ENNReal.ofReal (κ₁⁻¹ * δ₀⁻¹ ^ 2) +
              ENNReal.ofReal (κ₁⁻¹ * δ₀⁻¹ ^ 2) * ENNReal.ofReal (‖ε‖ * W_norm)) := by
          gcongr; exacts [hW_norm 0 hα, hDinv_norm α, hDinv_norm 0, hW_norm α le_rfl]
      _ = ENNReal.ofReal (2 * tameConst 2 α * ‖ε‖ * κ₁⁻¹ * δ₀⁻¹ ^ 2 * W_norm) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (tameConst_pos (by omega) α).le]; congr 1; ring
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hsmall
  obtain ⟨S, hS_blk, hS_L, hS_R, hS0, hSα⟩ := one_add_inv_sobolevNorm_le hK_blk hK0
  let G : L2Op d := S ∘L Dinv
  have hG_blk : InBlockOp Λ Λ G := inBlockOp_comp hS_blk hDinv_blk
  have hDW_eq : D + W = D ∘L (restrictOp Λ + K) := by
    rw [ContinuousLinearMap.comp_add, inBlockOp_comp_restrictOp_right (inBlockOp_restrictSub _ Λ),
      ← ContinuousLinearMap.comp_assoc, hD_Dinv,
      inBlockOp_comp_restrictOp_left (inBlockOp_restrictSub _ Λ)]
  have hG_L : G ∘L restrictSub (shiftedOp v ω φ ε θ (v θ₀)) Λ = restrictOp Λ := by
    rw [hT_split, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_add, hDinv_D, hS_L]
  have hG_R : restrictSub (shiftedOp v ω φ ε θ (v θ₀)) Λ ∘L G = restrictOp Λ := by
    rw [hT_split, hDW_eq, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (restrictOp Λ + K), hS_R,
      inBlockOp_comp_restrictOp_left hDinv_blk, hD_Dinv]
  refine ⟨⟨G, hG_blk, hG_L, hG_R⟩, ?_⟩
  rw [← greenOp_unique hG_blk hG_L hG_R]
  let C₁ : ℝ≥0∞ := ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α / 2 ^ i)
  have hSα' : sobolevNorm α S ≤ 1 + C₁ := by
    have hhalf : ENNReal.ofReal (1 / 2) ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    calc sobolevNorm α S ≤ 1 + C₁ * sobolevNorm α K := hSα α hα
      _ ≤ 1 + C₁ * 1 := by gcongr; exact hKα.trans hhalf
      _ = 1 + C₁ := by rw [mul_one]
  have hC₁_le : C₁ ≤
      ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (2 * (i + 1)) α / 2 ^ i) :=
    tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal <| by
      have h1 : tameConst (i + 1) α ≤ tameConst (2 * (i + 1)) α := by
        rw [tameConst_mul]
        exact le_mul_of_one_le_left (tameConst_pos (Nat.succ_pos i) α).le
          (one_le_tameConst (by omega) α)
      gcongr
  calc sobolevNorm α G
      ≤ ENNReal.ofReal (tameConst 2 α) *
          (sobolevNorm 0 Dinv * sobolevNorm α S + sobolevNorm 0 S * sobolevNorm α Dinv) :=
        sobolevNorm_comp_le hα S Dinv
    _ ≤ ENNReal.ofReal (tameConst 2 α) *
          (ENNReal.ofReal (κ₁⁻¹ * δ₀⁻¹ ^ 2) * (1 + C₁) +
            2 * ENNReal.ofReal (κ₁⁻¹ * δ₀⁻¹ ^ 2)) := by
        gcongr; exacts [hDinv_norm 0, hDinv_norm α]
    _ = ENNReal.ofReal (tameConst 2 α) * (3 + C₁) * ENNReal.ofReal (κ₁⁻¹ * δ₀⁻¹ ^ 2) := by ring
    _ ≤ pertConst α * ENNReal.ofReal (κ₁⁻¹ * δ₀⁻¹ ^ 2) := by rw [pertConst_def]; gcongr
    _ = ENNReal.ofReal (zeroGoodConst α * κ₁⁻¹ * δ₀⁻¹ ^ 2) := by
        rw [zeroGoodConst_def, mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (pertConst_lt_top α).ne]

end InitialStep

/-! ### 4. Open-Mapping Strip Neighborhood Lemma -/

section OpenMappingNeighborhood

/-- For any cosine-type potential `v ∈ mathscr{V}_R`, the image `v '' complexStrip (R / 2)`
contains a uniform `η_v`-neighborhood of the real range `v '' ℝ`. -/
theorem exists_mem_image_complexStrip_of_dist_le {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) :
    ∃ η_v > 0, ∀ E : ℂ, (∃ x : ℝ, ‖E - v (x : ℂ)‖ ≤ η_v) →
      ∃ θ₀ ∈ complexStrip (R / 2), v θ₀ = E := by
  classical
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, hκ₁, _, hper, hanal, hbound⟩
  let U : Set ℂ := {z : ℂ | |z.im| < R / 2}
  have hU_sub_half : U ⊆ complexStrip (R / 2) := fun _ hz ↦ mem_complexStrip.mpr (le_of_lt hz)
  have hU_sub : U ⊆ complexStrip R := hU_sub_half.trans (complexStrip_mono (by linarith))
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_conv : Convex ℝ U := fun z hz w hw a b ha hb hab ↦ by
    change |z.im| < R / 2 at hz; change |w.im| < R / 2 at hw
    change |(a • z + b • w).im| < R / 2
    rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.mul_im, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    calc |a * z.im + b * w.im| ≤ |a * z.im| + |b * w.im| := abs_add_le _ _
      _ = a * |z.im| + b * |w.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * (R / 2) + b * (R / 2) := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_add] at hab; subst hab; simpa using hw
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz ha')
              (mul_le_mul_of_nonneg_left (le_of_lt hw) hb)
      _ = R / 2 := by rw [← add_mul, hab, one_mul]
  have hnonconst : ¬ ∃ w, ∀ z ∈ U, v z = w := by
    rintro ⟨w, hw⟩
    have h0U : (0 : ℂ) ∈ U := by change |(0 : ℂ).im| < R / 2; simp [hR]
    have hhalfU : ((1 / 2 : ℝ) : ℂ) ∈ U := by change |((1 / 2 : ℝ) : ℂ).im| < R / 2; simp [hR]
    have heq : v ((1 / 2 : ℝ) : ℂ) = v 0 := (hw _ hhalfU).trans (hw 0 h0U).symm
    have hlow := (hbound ((1 / 2 : ℝ) : ℂ) (hU_sub hhalfU) 0 (hU_sub h0U)).1
    rw [heq, sub_self, norm_zero, sub_zero, add_zero, torusComplexNorm_ofReal,
      torusRealNorm_eq_abs_of_abs_le_half (by norm_num), abs_of_pos (by norm_num)] at hlow
    nlinarith
  have hvU_open : IsOpen (v '' U) :=
    ((hanal.mono hU_sub).is_constant_or_isOpen hU_conv.isPreconnected).resolve_left
      hnonconst U subset_rfl hU_open
  let K : Set ℂ := (fun x : ℝ ↦ v (x : ℂ)) '' Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.image_of_continuousOn <|
    hv.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x _ ↦
      ofReal_mem_complexStrip hR.le x
  have hK_sub : K ⊆ v '' U := by
    rintro _ ⟨x, _, rfl⟩; exact ⟨(x : ℂ), by change |(x : ℂ).im| < R / 2; simp [hR], rfl⟩
  have hrad : ∀ w : ℂ, ∃ r : ℝ, 0 < r ∧ (w ∈ K → Metric.ball w r ⊆ v '' U) := fun w ↦ by
    by_cases hw : w ∈ K
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hvU_open w (hK_sub hw)
      exact ⟨r, hr, fun _ ↦ hball⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hw⟩
  choose r hr_pos hr_ball using hrad
  obtain ⟨F, hFK, hFfin, hFcov⟩ := hK_compact.elim_finite_subcover_image
    (fun w _ ↦ Metric.isOpen_ball) (fun w hw ↦
      Set.mem_biUnion hw (Metric.mem_ball_self (half_pos (hr_pos w))))
  let Fs : Finset ℂ := hFfin.toFinset
  have hFne : Fs.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hv0 : v 0 ∈ K := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    obtain ⟨w, hwF, _⟩ := Set.mem_iUnion₂.mp (hFcov hv0)
    have : w ∈ Fs := hFfin.mem_toFinset.mpr hwF
    simp [hempty] at this
  let m : ℝ := Fs.inf' hFne r
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hFne).mpr fun w _ ↦ hr_pos w
  refine ⟨m / 4, by positivity, fun E ⟨x, hx⟩ ↦ ?_⟩
  have hper_int : ∀ z : ℂ, ∀ n : ℤ, v (z + (n : ℂ)) = v z := fun z n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
    | pred k ih =>
      have h1 := hper (z + (-(k : ℤ) - 1 : ℤ))
      rw [show z + (-(k : ℤ) - 1 : ℤ) + 1 = z + (-(k : ℤ) : ℤ) by push_cast; ring] at h1
      exact h1.symm.trans ih
  have hvxK : v (x : ℂ) ∈ K := ⟨x - ⌊x⌋,
    ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩, by
      dsimp only
      rw [Complex.ofReal_sub, Complex.ofReal_intCast, sub_eq_add_neg, ← Int.cast_neg, hper_int]⟩
  obtain ⟨w, hwF, hdist⟩ := Set.mem_iUnion₂.mp (hFcov hvxK)
  have hm_le : m ≤ r w := Finset.inf'_le r (hFfin.mem_toFinset.mpr hwF)
  have hEw : E ∈ Metric.ball w (r w) := by
    rw [Metric.mem_ball] at hdist ⊢
    calc dist E w ≤ dist E (v (x : ℂ)) + dist (v (x : ℂ)) w := dist_triangle _ _ _
      _ = ‖E - v (x : ℂ)‖ + dist (v (x : ℂ)) w := by rw [dist_eq_norm]
      _ < m / 4 + r w / 2 := add_lt_add_of_le_of_lt hx hdist
      _ < r w := by linarith
  obtain ⟨θ₀, hθ₀U, hθ₀E⟩ := hr_ball w (hFK hwF) hEw
  exact ⟨θ₀, hU_sub_half hθ₀U, hθ₀E⟩

end OpenMappingNeighborhood

/-! ### 5. Counterexample to the Unadjusted Constant in Lemma `\label{pa}` -/

section PerturbationCounterexample

/-- The unadjusted perturbation constant `B_2(α)` stated in line 534 of `ShiWen-manuscript.tex`
(omitting the multiplicity factor `i` from the `2i`-fold tame estimate). -/
def paperPertConst (α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (tameConst 2 α) *
    (3 + ∑' i : ℕ, ENNReal.ofReal (tameConst (2 * (i + 1)) α / 2 ^ i))
theorem paperPertConst_def (α : ℝ) :
    paperPertConst α =
      ENNReal.ofReal (tameConst 2 α) *
        (3 + ∑' i : ℕ, ENNReal.ofReal (tameConst (2 * (i + 1)) α / 2 ^ i)) := by rfl

private lemma summable_nat_succ_div_two_pow :
    Summable fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) / 2 ^ i := by
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := (1 / 2 : ℝ))
    (by norm_num)).comp_injective Nat.succ_injective
  refine (h1.mul_left (2 : ℝ)).congr fun i ↦ ?_
  simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ, one_div, inv_pow,
    Nat.cast_add, Nat.cast_one]
  ring

private lemma tsum_nat_succ_div_two_pow : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) / 2 ^ i) = 4 := by
  have hg : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ i :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hf := summable_nat_succ_div_two_pow
  have hshift : (∑' i : ℕ, ((i + 2 : ℕ) : ℝ) / 2 ^ (i + 1)) =
      (1 / 2 : ℝ) * ((∑' i : ℕ, ((i + 1 : ℕ) : ℝ) / 2 ^ i) + ∑' i : ℕ, (1 / 2 : ℝ) ^ i) := by
    rw [← hf.tsum_add hg, ← tsum_mul_left]
    exact tsum_congr fun i ↦ by rw [pow_succ, one_div, inv_pow]; push_cast; ring
  have hsplit := hf.tsum_eq_zero_add
  simp only [zero_add, Nat.cast_one, pow_zero, div_one] at hsplit
  have hgeom : (∑' i : ℕ, (1 / 2 : ℝ) ^ i) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hEq : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) / 2 ^ i) =
      1 + (1 / 2 : ℝ) * ((∑' i : ℕ, ((i + 1 : ℕ) : ℝ) / 2 ^ i) + 2) := by
    conv_lhs => rw [hsplit, hshift, hgeom]
  linarith

private lemma paperPertConst_two : paperPertConst 2 = ENNReal.ofReal 22 := by
  have htame (n : ℕ) : tameConst n 2 = (n : ℝ) := by
    rw [tameConst_of_one_le n (by norm_num)]; norm_num
  have hsum : (∑' i : ℕ, ENNReal.ofReal (tameConst (2 * (i + 1)) 2 / 2 ^ i)) =
      ENNReal.ofReal 8 := by
    have hfun (i : ℕ) : tameConst (2 * (i + 1)) 2 / 2 ^ i = 2 * (((i + 1 : ℕ) : ℝ) / 2 ^ i) := by
      rw [htame]; push_cast; ring
    simp_rw [hfun]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_nat_succ_div_two_pow.mul_left 2),
      tsum_mul_left, tsum_nat_succ_div_two_pow]; norm_num
  rw [paperPertConst_def, htame 2, hsum, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- **Counterexample to Lemma `\label{pa}` with unadjusted constant `paperPertConst`**: on `ℓ²(ℤ)`
(`d = 1`), the explicit shifts `M = S_{-40}`, `N = S_{40}`, `P = -(1/2) S_{60}` satisfy all
hypotheses of Lemma `\label{pa}`, yet every left inverse `N_P` of `M + P` strictly violates the
claimed `α = 2` bound `paperPertConst 2 * (‖N‖_2 + ‖N‖_0^2 * ‖P‖_2)`. -/
theorem perturbation_paperPertConst_counterexample :
    ∃ M N P : L2Op 1,
      IsLeftInverse Set.univ Set.univ M N ∧
      InBlockOp Set.univ Set.univ P ∧
      sobolevNorm 0 N * sobolevNorm 0 P ≤ ENNReal.ofReal (1 / 2) ∧
      ∀ N_P : L2Op 1, IsLeftInverse Set.univ Set.univ (M + P) N_P →
        paperPertConst 2 * (sobolevNorm 2 N + sobolevNorm 0 N ^ 2 * sobolevNorm 2 P) <
          sobolevNorm 2 N_P := by
  let vec : ℤ → (Fin 1 → ℤ) := fun k _ ↦ k
  have hvec_norm (k : ℤ) : ‖vec k‖ = |(k : ℝ)| := by
    rw [Pi.norm_def]; simp [vec, Finset.univ_unique, Fin.default_eq_zero, Int.norm_eq_abs]
  let M : L2Op 1 := shiftOp (vec (-40))
  let N : L2Op 1 := shiftOp (vec 40)
  let P : L2Op 1 := (-(1 / 2 : ℂ)) • shiftOp (vec 60)
  have hNM : N ∘L M = 1 := by
    dsimp only [N, M]; rw [shiftOp_comp]
    rw [show vec 40 + vec (-40) = 0 from funext fun _ ↦ by simp [vec], shiftOp_zero]
  have hN0 : sobolevNorm 0 N = 1 := by dsimp only [N]; rw [sobolevNorm_shiftOp]; simp
  have hP0 : sobolevNorm 0 P = ENNReal.ofReal (1 / 2) := by
    dsimp only [P]; rw [sobolevNorm_smul, sobolevNorm_shiftOp]; simp [← ENNReal.ofReal_coe_nnreal]
  have hN2 : sobolevNorm 2 N = ENNReal.ofReal 1681 := by
    dsimp only [N]; rw [sobolevNorm_shiftOp, hvec_norm]; norm_num
  have hP2 : sobolevNorm 2 P = ENNReal.ofReal (3721 / 2) := by
    dsimp only [P]
    rw [sobolevNorm_smul, sobolevNorm_shiftOp, hvec_norm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      ← ENNReal.ofReal_mul (norm_nonneg _)]; norm_num
  refine ⟨M, N, P,
    isLeftInverse_iff.mpr ⟨by rw [inBlockOp_iff, restrictOp_univ]; rfl,
      by rw [inBlockOp_iff, restrictOp_univ]; rfl, by rw [restrictOp_univ]; exact hNM⟩,
    by rw [inBlockOp_iff, restrictOp_univ]; rfl, by rw [hN0, one_mul, hP0], fun N_P hNP ↦ ?_⟩
  have hNP_comp : N_P ∘L (M + P) = 1 := by
    have h := (isLeftInverse_iff.mp hNP).2.2; rwa [restrictOp_univ] at h
  let term : ℕ → L2Op 1 := fun i ↦ ((1 / 2 : ℂ) ^ i) • shiftOp (vec (40 + 100 * (i : ℤ)))
  have hnorm_shift (k : ℤ) : ‖shiftOp (vec k)‖ ≤ 1 := by
    have hle := opNorm_le_sobolevNorm_zero (shiftOp (vec k))
    rw [sobolevNorm_shiftOp] at hle; simp only [Real.rpow_zero] at hle
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
  have hsum : Summable term :=
    Summable.of_norm_bounded (g := fun i : ℕ ↦ (1 / 2 : ℝ) ^ i)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun i ↦ by
      dsimp only [term]
      rw [norm_smul, norm_pow, one_div, norm_inv, Complex.norm_ofNat, ← one_div]
      exact mul_le_of_le_one_right (by positivity) (hnorm_shift _)
  let G : L2Op 1 := ∑' i : ℕ, term i
  have hMG : (M + P) ∘L G = 1 := by
    have h1 := hsum.hasSum.mul_left (M + P)
    have hM_term (i : ℕ) : M ∘L term i = ((1 / 2 : ℂ) ^ i) • shiftOp (vec (100 * (i : ℤ))) := by
      dsimp only [M, term]; rw [ContinuousLinearMap.comp_smul, shiftOp_comp]
      congr 2; ext _; simp [vec]
    have hP_term (i : ℕ) :
        P ∘L term i = -(((1 / 2 : ℂ) ^ (i + 1)) • shiftOp (vec (100 * ((i + 1 : ℕ) : ℤ)))) := by
      dsimp only [P, term]
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, shiftOp_comp,
        ← neg_smul, pow_succ']
      congr 1; · ring
      · congr 1; ext _; simp [vec]; ring
    have htele (i : ℕ) : (M + P) * term i =
        ((1 / 2 : ℂ) ^ i) • shiftOp (vec (100 * (i : ℤ))) -
          ((1 / 2 : ℂ) ^ (i + 1)) • shiftOp (vec (100 * ((i + 1 : ℕ) : ℤ))) := by
      change (M + P) ∘L term i = _
      rw [ContinuousLinearMap.add_comp, hM_term, hP_term, sub_eq_add_neg]
    have hpart (n : ℕ) : ∑ i ∈ Finset.range n, (M + P) * term i =
        1 - ((1 / 2 : ℂ) ^ n) • shiftOp (vec (100 * (n : ℤ))) := by
      rw [Finset.sum_congr rfl fun i _ ↦ htele i, Finset.sum_range_sub']
      simp [show vec 0 = 0 from funext fun _ ↦ rfl]
    have htend_tail : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℂ) ^ n) • shiftOp (vec (100 * (n : ℤ))))
        atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      rw [norm_smul, norm_pow, one_div, norm_inv, Complex.norm_ofNat, ← one_div]
      exact mul_le_of_le_one_right (by positivity) (hnorm_shift _)
    exact tendsto_nhds_unique h1.tendsto_sum_nat
      (by simpa [hpart] using tendsto_const_nhds.sub htend_tail)
  have hNP_eq : N_P = G := by
    calc N_P = N_P ∘L ((M + P) ∘L G) := by rw [hMG]; rfl
      _ = (N_P ∘L (M + P)) ∘L G := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = G := by rw [hNP_comp]; rfl
  have hG_entry (i : ℕ) : opEntry G (vec (40 + 100 * (i : ℤ))) 0 = (1 / 2 : ℂ) ^ i := by
    let φ : L2Op 1 →L[ℂ] ℂ :=
      (innerSL ℂ (deltaBasis (vec (40 + 100 * (i : ℤ))))).comp
        (ContinuousLinearMap.apply ℂ (L2Lattice 1) (deltaBasis 0))
    have hφ_eq (X : L2Op 1) : φ X = opEntry X (vec (40 + 100 * (i : ℤ))) 0 :=
      (opEntry_def X (vec (40 + 100 * (i : ℤ))) 0).symm
    have hEq : opEntry G (vec (40 + 100 * (i : ℤ))) 0 =
        ∑' j, opEntry (term j) (vec (40 + 100 * (i : ℤ))) 0 := by
      rw [← hφ_eq G]
      have hmap := (hsum.hasSum.map φ.toLinearMap.toAddMonoidHom φ.continuous).tsum_eq.symm
      exact hmap.trans (tsum_congr fun j ↦ hφ_eq (term j))
    rw [hEq, tsum_eq_single i]
    · simp [term, opEntry_smul, opEntry_shiftOp]
    · intro j hj
      have hne : vec (40 + 100 * (i : ℤ)) ≠ vec (40 + 100 * (j : ℤ)) := fun h ↦ by
        have := congrFun h 0; simp only [vec] at this; omega
      simp [term, opEntry_smul, opEntry_shiftOp, hne]
  have hLHS : paperPertConst 2 * (sobolevNorm 2 N + sobolevNorm 0 N ^ 2 * sobolevNorm 2 P) =
      ENNReal.ofReal 77913 := by
    rw [paperPertConst_two, hN2, hN0, one_pow, one_mul, hP2,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hRHS_lb :
      ENNReal.ofReal (∑ i ∈ Finset.range 11, (1 / 2 : ℝ) ^ i * (41 + 100 * (i : ℝ)) ^ 2) ≤
        sobolevNorm 2 N_P := by
    rw [hNP_eq, sobolevNorm_def]
    let f : ℕ → Fin 1 → ℤ := fun i ↦ vec (40 + 100 * (i : ℤ))
    have hf_inj : Function.Injective f := fun i j h ↦ by
      have := congrFun h 0; simp only [f, vec] at this; omega
    calc ENNReal.ofReal (∑ i ∈ Finset.range 11, (1 / 2 : ℝ) ^ i * (41 + 100 * (i : ℝ)) ^ 2)
        = ∑ i ∈ Finset.range 11, ENNReal.ofReal ((1 / 2 : ℝ) ^ i * (41 + 100 * (i : ℝ)) ^ 2) :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
      _ ≤ ∑ i ∈ Finset.range 11,
            (⨆ l : Fin 1 → ℤ, (‖opEntry G (f i + l) l‖₊ : ℝ≥0∞)) *
              ENNReal.ofReal ((1 + ‖f i‖) ^ (2 : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : ENNReal.ofReal ((1 / 2 : ℝ) ^ i) ≤
              ⨆ l : Fin 1 → ℤ, (‖opEntry G (f i + l) l‖₊ : ℝ≥0∞) := by
            refine le_trans ?_ (le_iSup (fun l : Fin 1 → ℤ ↦
              (‖opEntry G (f i + l) l‖₊ : ℝ≥0∞)) 0)
            rw [add_zero]; dsimp only [f]; rw [hG_entry i]
            simp [← ENNReal.ofReal_coe_nnreal]
          have h2 : (1 + ‖f i‖) ^ (2 : ℝ) = (41 + 100 * (i : ℝ)) ^ 2 := by
            rw [show f i = vec (40 + 100 * (i : ℤ)) from rfl, hvec_norm,
              abs_of_nonneg (by positivity), Real.rpow_two]; push_cast; ring
          rw [ENNReal.ofReal_mul (by positivity), h2]; exact mul_le_mul' h1 le_rfl
      _ = ∑ k ∈ (Finset.range 11).image f,
            (⨆ l : Fin 1 → ℤ, (‖opEntry G (k + l) l‖₊ : ℝ≥0∞)) *
              ENNReal.ofReal ((1 + ‖k‖) ^ (2 : ℝ)) :=
          (Finset.sum_image (f := fun k : Fin 1 → ℤ ↦
            (⨆ l : Fin 1 → ℤ, (‖opEntry G (k + l) l‖₊ : ℝ≥0∞)) *
              ENNReal.ofReal ((1 + ‖k‖) ^ (2 : ℝ))) fun _ _ _ _ h ↦ hf_inj h).symm
      _ ≤ ∑' k : Fin 1 → ℤ,
            (⨆ l : Fin 1 → ℤ, (‖opEntry G (k + l) l‖₊ : ℝ≥0∞)) *
              ENNReal.ofReal ((1 + ‖k‖) ^ (2 : ℝ)) :=
          sum_le_tsum _
  have hnum : (77913 : ℝ) < ∑ i ∈ Finset.range 11, (1 / 2 : ℝ) ^ i * (41 + 100 * (i : ℝ)) ^ 2 := by
    norm_num [Finset.sum_range_succ]
  rw [hLHS]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hnum) hRHS_lb

end PerturbationCounterexample

end Papers.arxiv_2408_01913
