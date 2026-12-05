module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bucci, Behnam Hashemi, "A
   sequential multilinear Nystr\"om algorithm for streaming low-rank approximation of tensors in
   Tucker format", arXiv:2407.03849 (v2), https://arxiv.org/abs/2407.03849v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03849.Streaming

/-!
# Partial Tucker3 Streaming Compression for Order-4 Tensors (Subsection 6.1)

This module formalizes Subsection 6.1 (`\label{video:sec}`, `Application to Tucker3 decomposition
of order-4 tensors`, `accepted_paper.tex` lines 430–445) of Bucci and Hashemi
(`arXiv:2407.03849v2`) inside `namespace Papers.arxiv_2407_03849`:

1. **Frame outer-product stream decomposition (`accepted_paper.tex` lines 432–435)**:
   - `frameOuterProd A_s v` (`A_s ∘ v`) and `timeFrameSlice A s` (`A_s = A(:, :, :, s)`).
   - `eq_sum_frameOuterProd_single`: `A = ∑_{s=1}^{n_4} (A_s ∘ e_s)`.
2. **Core-sketch factorization and mode-4 sketch localization (`accepted_paper.tex` lines 431–439,
   Section 4 lines 305–335)**:
   - `tucker3SketchFamily`, `frameSpatialSketchFamily`, and `tucker3YFamily` leave the third
     (color) mode uncompressed (`Y_3 = 1`, generalizing color size `3` to arbitrary `n_3 : ℕ`).
   - `tucker3_coreSketch_frameOuterProd`:
     `H_s ×_1 Y_1ᵀ ×_2 Y_2ᵀ ×_4 Y_4ᵀ = (A_s ×_1 Y_1ᵀ ×_2 Y_2ᵀ) ∘ y_sᵀ`.
   - `tucker3_coreSketch_sum_eq`: summation of frame core sketches recovers
     `smlnCoreSketch A (tucker3YFamily Y₁ Y₂ Y₄)`.
   - `tucker3_omega4_frameOuterProd_eq_zero_of_ne`: `Ω_4^{(s)} = 0` off temporal row `s`.
3. **Partial Tucker3 recovery (`accepted_paper.tex` line 437)**:
   - `tucker3_partialRecovery_eval_eq` and `tucker3_streaming_partialRecovery_eval_eq`:
     recovering `C ×_1 F_1 ×_2 F_2 ×_4 F_4` directly or from summed frame sketches equals
     `A ×_1 P_1 ×_2 P_2 ×_3 1 ×_4 P_4`.
4. **Skip-mode ordering `(p_1, p_2, p_3, p_4) = (1, 2, 4, 3)` bridge (`accepted_paper.tex` line 439,
   Algorithm 1 lines 277, 291)**:
   - `tucker3Perm := Equiv.swap 2 3` (0-indexed `(0, 1, 3, 2)`, 1-based `(1, 2, 4, 3)`),
     with coordinate lemmas (`tucker3Perm_zero`, `tucker3Perm_one`, `tucker3Perm_two`,
     `tucker3Perm_three`, `tucker3Perm_symm`) and sketch-column reindexing `tucker3ColIdxEquiv`.
   - `tucker3_alg1_partial_eq`: connects `smlnAlg1PartialTuckerPermuted tucker3Perm 3 (by decide)`
     to the identity mode-2 factor, the permuted `smlnAlg1PartialModeProj` contraction, and
     `multilinearContract (tucker3ProjFamily A Y₁ Y₂ Y₄ X) A`.
-/

public section

namespace Papers.arxiv_2407_03849

open Matrix
open scoped BigOperators Kronecker Matrix

section Tucker3Order4

/-- Outer product `A_s ∘ v` (`accepted_paper.tex` lines 432–435) of an order-3 tensor
`A_s : ((k : Fin 3) → Fin (n (Fin.castSucc k))) → ℝ` and a mode-4 vector `v : Fin (n 3) → ℝ`,
producing an order-4 tensor of shape `n : Fin 4 → ℕ`. -/
def frameOuterProd {n : Fin 4 → ℕ}
    (A_s : ((k : Fin 3) → Fin (n (Fin.castSucc k))) → ℝ) (v : Fin (n 3) → ℝ) :
    ((k : Fin 4) → Fin (n k)) → ℝ :=
  fun i ↦ A_s (fun k : Fin 3 ↦ i (Fin.castSucc k)) * v (i 3)

/-- Definitional expansion of `frameOuterProd`. -/
theorem frameOuterProd_def {n : Fin 4 → ℕ}
    (A_s : ((k : Fin 3) → Fin (n (Fin.castSucc k))) → ℝ) (v : Fin (n 3) → ℝ) :
    frameOuterProd A_s v = fun i ↦ A_s (fun k : Fin 3 ↦ i (Fin.castSucc k)) * v (i 3) := by rfl

/-- Coordinate evaluation of `frameOuterProd`. -/
@[simp, grind =] theorem frameOuterProd_apply {n : Fin 4 → ℕ}
    (A_s : ((k : Fin 3) → Fin (n (Fin.castSucc k))) → ℝ) (v : Fin (n 3) → ℝ)
    (i : (k : Fin 4) → Fin (n k)) :
    frameOuterProd A_s v i = A_s (fun k : Fin 3 ↦ i (Fin.castSucc k)) * v (i 3) := by rfl

/-- Time-slice extraction of the `s`-th order-3 frame `A(:,:,:,s)` from an order-4 tensor
`A : ((k : Fin 4) → Fin (n k)) → ℝ`. -/
def timeFrameSlice {n : Fin 4 → ℕ} (A : ((k : Fin 4) → Fin (n k)) → ℝ) (s : Fin (n 3)) :
    ((k : Fin 3) → Fin (n (Fin.castSucc k))) → ℝ :=
  fun i₃ ↦ A (Fin.snoc i₃ s)

/-- Definitional expansion of `timeFrameSlice`. -/
theorem timeFrameSlice_def {n : Fin 4 → ℕ} (A : ((k : Fin 4) → Fin (n k)) → ℝ) (s : Fin (n 3)) :
    timeFrameSlice A s = fun i₃ ↦ A (Fin.snoc i₃ s) := by rfl

/-- Coordinate evaluation of `timeFrameSlice`. -/
@[simp, grind =] theorem timeFrameSlice_apply {n : Fin 4 → ℕ}
    (A : ((k : Fin 4) → Fin (n k)) → ℝ) (s : Fin (n 3))
    (i₃ : (k : Fin 3) → Fin (n (Fin.castSucc k))) :
    timeFrameSlice A s i₃ = A (Fin.snoc i₃ s) := by rfl

/-- **Streaming frame outer-product decomposition of an order-4 video tensor**
(`accepted_paper.tex` lines 432–435): `A = ∑_{s=1}^{n_4} (A_s ∘ e_s)`, where `e_s = Pi.single s 1`
is the `s`-th column of the `n_4 × n_4` identity matrix. -/
theorem eq_sum_frameOuterProd_single {n : Fin 4 → ℕ} (A : ((k : Fin 4) → Fin (n k)) → ℝ) :
    A = ∑ s : Fin (n 3), frameOuterProd (timeFrameSlice A s) (Pi.single s (1 : ℝ)) := by
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single (i 3)]
  · simp only [frameOuterProd_apply, timeFrameSlice_apply, Pi.single_eq_same, mul_one]
    refine congr_arg A (funext fun k ↦ ?_)
    refine Fin.lastCases ?_ ?_ k
    · rfl
    · intro j
      simp
  · intro s _ hs
    simp [frameOuterProd_apply, Pi.single_eq_of_ne (Ne.symm hs)]
  · intro h
    exact False.elim (h (Finset.mem_univ (i 3)))

/-- Partial Tucker3 mode-matrix family (`accepted_paper.tex` lines 437–439) applying `Y₁ᵀ` on
mode `0`, `Y₂ᵀ` on mode `1`, the `n_3 × n_3` identity matrix `1` on the uncompressed color mode `2`,
and `Y₄ᵀ` on the temporal mode `3`. -/
def tucker3SketchFamily {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ) :
    (k : Fin 4) → Matrix (Fin (![s₁, s₂, n₃, s₄] k)) (Fin (![n₁, n₂, n₃, n₄] k)) ℝ
  | 0 => Y₁ᵀ
  | 1 => Y₂ᵀ
  | 2 => (1 : Matrix (Fin n₃) (Fin n₃) ℝ)
  | 3 => Y₄ᵀ

/-- Mode-0 entry of `tucker3SketchFamily` is `Y₁ᵀ`. -/
@[simp, grind =] theorem tucker3SketchFamily_zero {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ) :
    tucker3SketchFamily (n₃ := n₃) Y₁ Y₂ Y₄ 0 = Y₁ᵀ := by rfl

/-- Mode-1 entry of `tucker3SketchFamily` is `Y₂ᵀ`. -/
@[simp, grind =] theorem tucker3SketchFamily_one {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ) :
    tucker3SketchFamily (n₃ := n₃) Y₁ Y₂ Y₄ 1 = Y₂ᵀ := by rfl

/-- Mode-2 entry of `tucker3SketchFamily` is the `n₃ × n₃` identity matrix. -/
@[simp, grind =] theorem tucker3SketchFamily_two {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ) :
    tucker3SketchFamily (n₃ := n₃) Y₁ Y₂ Y₄ 2 = (1 : Matrix (Fin n₃) (Fin n₃) ℝ) := by rfl

/-- Mode-3 entry of `tucker3SketchFamily` is `Y₄ᵀ`. -/
@[simp, grind =] theorem tucker3SketchFamily_three {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ) :
    tucker3SketchFamily (n₃ := n₃) Y₁ Y₂ Y₄ 3 = Y₄ᵀ := by rfl

/-- Mode-1 and Mode-2 spatial sketch family on an order-3 frame tensor `A_s` of size
`n_1 × n_2 × n_3`, leaving the third (color) mode uncompressed (`accepted_paper.tex`
lines 431–439). -/
def frameSpatialSketchFamily {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ) :
    (k : Fin 3) →
      Matrix (Fin (![s₁, s₂, n₃, s₄] (Fin.castSucc k)))
        (Fin (![n₁, n₂, n₃, n₄] (Fin.castSucc k))) ℝ
  | 0 => Y₁ᵀ
  | 1 => Y₂ᵀ
  | 2 => (1 : Matrix (Fin n₃) (Fin n₃) ℝ)

/-- Mode-0 entry of `frameSpatialSketchFamily` is `Y₁ᵀ`. -/
@[simp, grind =] theorem frameSpatialSketchFamily_zero {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ) :
    frameSpatialSketchFamily (n₃ := n₃) (n₄ := n₄) (s₄ := s₄) Y₁ Y₂ 0 = Y₁ᵀ := by rfl

/-- Mode-1 entry of `frameSpatialSketchFamily` is `Y₂ᵀ`. -/
@[simp, grind =] theorem frameSpatialSketchFamily_one {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ) :
    frameSpatialSketchFamily (n₃ := n₃) (n₄ := n₄) (s₄ := s₄) Y₁ Y₂ 1 = Y₂ᵀ := by rfl

/-- Mode-2 entry of `frameSpatialSketchFamily` is the `n₃ × n₃` identity matrix. -/
@[simp, grind =] theorem frameSpatialSketchFamily_two {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ) :
    frameSpatialSketchFamily (n₃ := n₃) (n₄ := n₄) (s₄ := s₄) Y₁ Y₂ 2 =
      (1 : Matrix (Fin n₃) (Fin n₃) ℝ) := by rfl

/-- Right-sketching matrix family `![Y₁, Y₂, 1, Y₄]` for partial Tucker3 SMLN (`accepted_paper.tex`
lines 437–439), leaving the third mode uncompressed (`Y_3 = I_{n_3}`). -/
def tucker3YFamily {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ) :
    (k : Fin 4) → Matrix (Fin (![n₁, n₂, n₃, n₄] k)) (Fin (![s₁, s₂, n₃, s₄] k)) ℝ
  | 0 => Y₁
  | 1 => Y₂
  | 2 => (1 : Matrix (Fin n₃) (Fin n₃) ℝ)
  | 3 => Y₄

/-- Mode-0 entry of `tucker3YFamily` is `Y₁`. -/
@[simp, grind =] theorem tucker3YFamily_zero {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ) :
    tucker3YFamily (n₃ := n₃) Y₁ Y₂ Y₄ 0 = Y₁ := by rfl

/-- Mode-1 entry of `tucker3YFamily` is `Y₂`. -/
@[simp, grind =] theorem tucker3YFamily_one {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ) :
    tucker3YFamily (n₃ := n₃) Y₁ Y₂ Y₄ 1 = Y₂ := by rfl

/-- Mode-2 entry of `tucker3YFamily` is the `n₃ × n₃` identity matrix. -/
@[simp, grind =] theorem tucker3YFamily_two {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ) :
    tucker3YFamily (n₃ := n₃) Y₁ Y₂ Y₄ 2 = (1 : Matrix (Fin n₃) (Fin n₃) ℝ) := by rfl

/-- Mode-3 entry of `tucker3YFamily` is `Y₄`. -/
@[simp, grind =] theorem tucker3YFamily_three {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ) :
    tucker3YFamily (n₃ := n₃) Y₁ Y₂ Y₄ 3 = Y₄ := by rfl

/-- QR factor family `![Q₁, Q₂, 1, Q₄]` for partial Tucker3 recovery (`accepted_paper.tex`
line 437). -/
def tucker3QFamily {n₃ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (Q₁ : Matrix (Fin s₁) (Fin r₁) ℝ) (Q₂ : Matrix (Fin s₂) (Fin r₂) ℝ)
    (Q₄ : Matrix (Fin s₄) (Fin r₄) ℝ) :
    (k : Fin 4) → Matrix (Fin (![s₁, s₂, n₃, s₄] k)) (Fin (![r₁, r₂, n₃, r₄] k)) ℝ
  | 0 => Q₁
  | 1 => Q₂
  | 2 => (1 : Matrix (Fin n₃) (Fin n₃) ℝ)
  | 3 => Q₄

/-- Mode-0 entry of `tucker3QFamily` is `Q₁`. -/
@[simp, grind =] theorem tucker3QFamily_zero {n₃ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (Q₁ : Matrix (Fin s₁) (Fin r₁) ℝ) (Q₂ : Matrix (Fin s₂) (Fin r₂) ℝ)
    (Q₄ : Matrix (Fin s₄) (Fin r₄) ℝ) :
    tucker3QFamily (n₃ := n₃) Q₁ Q₂ Q₄ 0 = Q₁ := by rfl

/-- Mode-1 entry of `tucker3QFamily` is `Q₂`. -/
@[simp, grind =] theorem tucker3QFamily_one {n₃ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (Q₁ : Matrix (Fin s₁) (Fin r₁) ℝ) (Q₂ : Matrix (Fin s₂) (Fin r₂) ℝ)
    (Q₄ : Matrix (Fin s₄) (Fin r₄) ℝ) :
    tucker3QFamily (n₃ := n₃) Q₁ Q₂ Q₄ 1 = Q₂ := by rfl

/-- Mode-2 entry of `tucker3QFamily` is the `n₃ × n₃` identity matrix. -/
@[simp, grind =] theorem tucker3QFamily_two {n₃ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (Q₁ : Matrix (Fin s₁) (Fin r₁) ℝ) (Q₂ : Matrix (Fin s₂) (Fin r₂) ℝ)
    (Q₄ : Matrix (Fin s₄) (Fin r₄) ℝ) :
    tucker3QFamily (n₃ := n₃) Q₁ Q₂ Q₄ 2 = (1 : Matrix (Fin n₃) (Fin n₃) ℝ) := by rfl

/-- Mode-3 entry of `tucker3QFamily` is `Q₄`. -/
@[simp, grind =] theorem tucker3QFamily_three {n₃ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (Q₁ : Matrix (Fin s₁) (Fin r₁) ℝ) (Q₂ : Matrix (Fin s₂) (Fin r₂) ℝ)
    (Q₄ : Matrix (Fin s₄) (Fin r₄) ℝ) :
    tucker3QFamily (n₃ := n₃) Q₁ Q₂ Q₄ 3 = Q₄ := by rfl

/-- Partial Tucker3 mode factor family `![Ω_1 R_1⁺, Ω_2 R_2⁺, 1, Ω_4 R_4⁺]` leaving mode `2`
uncompressed (`accepted_paper.tex` line 437). -/
noncomputable def tucker3FactorFamily {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ)
    (R₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (R₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (R₄ : Matrix (Fin r₄) (Fin r₄) ℝ) :
    (k : Fin 4) → Matrix (Fin (![n₁, n₂, n₃, n₄] k)) (Fin (![r₁, r₂, n₃, r₄] k)) ℝ
  | 0 =>
      let Ω₀ : Matrix (Fin n₁) (Fin r₁) ℝ := smlnOmega A X (tucker3YFamily Y₁ Y₂ Y₄) 0
      Ω₀ * R₁.pinv
  | 1 =>
      let Ω₁ : Matrix (Fin n₂) (Fin r₂) ℝ := smlnOmega A X (tucker3YFamily Y₁ Y₂ Y₄) 1
      Ω₁ * R₂.pinv
  | 2 => (1 : Matrix (Fin n₃) (Fin n₃) ℝ)
  | 3 =>
      let Ω₃ : Matrix (Fin n₄) (Fin r₄) ℝ := smlnOmega A X (tucker3YFamily Y₁ Y₂ Y₄) 3
      Ω₃ * R₄.pinv

/-- Mode-0 entry of `tucker3FactorFamily` is `Ω₀ * R₁.pinv`. -/
@[simp, grind =] theorem tucker3FactorFamily_zero {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ)
    (R₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (R₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (R₄ : Matrix (Fin r₄) (Fin r₄) ℝ) :
    tucker3FactorFamily A Y₁ Y₂ Y₄ X R₁ R₂ R₄ 0 =
      let Ω₀ : Matrix (Fin n₁) (Fin r₁) ℝ := smlnOmega A X (tucker3YFamily Y₁ Y₂ Y₄) 0
      Ω₀ * R₁.pinv := by rfl

/-- Mode-1 entry of `tucker3FactorFamily` is `Ω₁ * R₂.pinv`. -/
@[simp, grind =] theorem tucker3FactorFamily_one {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ)
    (R₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (R₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (R₄ : Matrix (Fin r₄) (Fin r₄) ℝ) :
    tucker3FactorFamily A Y₁ Y₂ Y₄ X R₁ R₂ R₄ 1 =
      let Ω₁ : Matrix (Fin n₂) (Fin r₂) ℝ := smlnOmega A X (tucker3YFamily Y₁ Y₂ Y₄) 1
      Ω₁ * R₂.pinv := by rfl

/-- Mode-2 entry of `tucker3FactorFamily` is the `n₃ × n₃` identity matrix. -/
@[simp, grind =] theorem tucker3FactorFamily_two {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ)
    (R₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (R₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (R₄ : Matrix (Fin r₄) (Fin r₄) ℝ) :
    tucker3FactorFamily A Y₁ Y₂ Y₄ X R₁ R₂ R₄ 2 = (1 : Matrix (Fin n₃) (Fin n₃) ℝ) := by rfl

/-- Mode-3 entry of `tucker3FactorFamily` is `Ω₃ * R₄.pinv`. -/
@[simp, grind =] theorem tucker3FactorFamily_three {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ)
    (R₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (R₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (R₄ : Matrix (Fin r₄) (Fin r₄) ℝ) :
    tucker3FactorFamily A Y₁ Y₂ Y₄ X R₁ R₂ R₄ 3 =
      let Ω₃ : Matrix (Fin n₄) (Fin r₄) ℝ := smlnOmega A X (tucker3YFamily Y₁ Y₂ Y₄) 3
      Ω₃ * R₄.pinv := by rfl

/-- Partial Tucker3 oblique projector family `![P_1, P_2, 1, P_4]` leaving mode `2`
uncompressed (`accepted_paper.tex` line 437). -/
noncomputable def tucker3ProjFamily {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ) :
    (k : Fin 4) → Matrix (Fin (![n₁, n₂, n₃, n₄] k)) (Fin (![n₁, n₂, n₃, n₄] k)) ℝ
  | 0 => smlnModeProj A X (tucker3YFamily Y₁ Y₂ Y₄) 0
  | 1 => smlnModeProj A X (tucker3YFamily Y₁ Y₂ Y₄) 1
  | 2 => (1 : Matrix (Fin n₃) (Fin n₃) ℝ)
  | 3 => smlnModeProj A X (tucker3YFamily Y₁ Y₂ Y₄) 3

/-- Mode-0 entry of `tucker3ProjFamily` is `smlnModeProj A X (tucker3YFamily Y₁ Y₂ Y₄) 0`. -/
@[simp, grind =] theorem tucker3ProjFamily_zero {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ) :
    tucker3ProjFamily A Y₁ Y₂ Y₄ X 0 =
      smlnModeProj A X (tucker3YFamily Y₁ Y₂ Y₄) 0 := by rfl

/-- Mode-1 entry of `tucker3ProjFamily` is `smlnModeProj A X (tucker3YFamily Y₁ Y₂ Y₄) 1`. -/
@[simp, grind =] theorem tucker3ProjFamily_one {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ) :
    tucker3ProjFamily A Y₁ Y₂ Y₄ X 1 =
      smlnModeProj A X (tucker3YFamily Y₁ Y₂ Y₄) 1 := by rfl

/-- Mode-2 entry of `tucker3ProjFamily` is the `n₃ × n₃` identity matrix. -/
@[simp, grind =] theorem tucker3ProjFamily_two {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ) :
    tucker3ProjFamily A Y₁ Y₂ Y₄ X 2 = (1 : Matrix (Fin n₃) (Fin n₃) ℝ) := by rfl

/-- Mode-3 entry of `tucker3ProjFamily` is `smlnModeProj A X (tucker3YFamily Y₁ Y₂ Y₄) 3`. -/
@[simp, grind =] theorem tucker3ProjFamily_three {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ) :
    tucker3ProjFamily A Y₁ Y₂ Y₄ X 3 =
      smlnModeProj A X (tucker3YFamily Y₁ Y₂ Y₄) 3 := by rfl

/-- Contracting along `fun k ↦ (tucker3YFamily Y₁ Y₂ Y₄ k)ᵀ` equals contracting along
`tucker3SketchFamily Y₁ Y₂ Y₄`. -/
theorem multilinearContract_tucker3YFamily_eq {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (H : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ) :
    multilinearContract (fun k ↦ (tucker3YFamily Y₁ Y₂ Y₄ k)ᵀ) H =
      multilinearContract (tucker3SketchFamily Y₁ Y₂ Y₄) H := by
  congr 1; funext k; fin_cases k <;> simp [tucker3YFamily, tucker3SketchFamily]

/-- **Subsection 6.1 Tucker3 core-sketch outer-product factorization** (`accepted_paper.tex`
lines 431–439): for every frame `H_s = A_s ∘ e_s`,
`B_d^{(s)} = H_s ×_1 Y_1ᵀ ×_2 Y_2ᵀ ×_4 Y_4ᵀ = (A_s ×_1 Y_1ᵀ ×_2 Y_2ᵀ) ∘ y_sᵀ`, where
`y_sᵀ = Y_4ᵀ *ᵥ e_s = fun j ↦ Y₄ s j` is the `s`-th row of `Y_4`. -/
theorem tucker3_coreSketch_frameOuterProd {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (A_s : ((k : Fin 3) → Fin (![n₁, n₂, n₃, n₄] (Fin.castSucc k))) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ) (s : Fin n₄) :
    multilinearContract (tucker3SketchFamily Y₁ Y₂ Y₄)
        (frameOuterProd (n := ![n₁, n₂, n₃, n₄]) A_s (Pi.single s 1)) =
      frameOuterProd (n := ![s₁, s₂, n₃, s₄])
        (multilinearContract (frameSpatialSketchFamily (n₄ := n₄) (s₄ := s₄) Y₁ Y₂) A_s)
        (fun j : Fin s₄ ↦ Y₄ s j) := by
  have hcast : ∀ (θ₃ : (k : Fin 3) → Fin (![n₁, n₂, n₃, n₄] (Fin.castSucc k))) (t : Fin n₄)
      (j : Fin 3),
      Fin.snoc (α := fun k : Fin 4 ↦ Fin (![n₁, n₂, n₃, n₄] k)) θ₃ t j.castSucc = θ₃ j :=
    fun θ₃ t j ↦ Fin.snoc_castSucc (α := fun k : Fin 4 ↦ Fin (![n₁, n₂, n₃, n₄] k)) t θ₃ j
  have h0 : ∀ (θ₃ : (k : Fin 3) → Fin (![n₁, n₂, n₃, n₄] (Fin.castSucc k))) (t : Fin n₄),
      Fin.snoc (α := fun k : Fin 4 ↦ Fin (![n₁, n₂, n₃, n₄] k)) θ₃ t 0 = θ₃ 0 :=
    fun θ₃ t ↦ hcast θ₃ t 0
  have h1 : ∀ (θ₃ : (k : Fin 3) → Fin (![n₁, n₂, n₃, n₄] (Fin.castSucc k))) (t : Fin n₄),
      Fin.snoc (α := fun k : Fin 4 ↦ Fin (![n₁, n₂, n₃, n₄] k)) θ₃ t 1 = θ₃ 1 :=
    fun θ₃ t ↦ hcast θ₃ t 1
  have h2 : ∀ (θ₃ : (k : Fin 3) → Fin (![n₁, n₂, n₃, n₄] (Fin.castSucc k))) (t : Fin n₄),
      Fin.snoc (α := fun k : Fin 4 ↦ Fin (![n₁, n₂, n₃, n₄] k)) θ₃ t 2 = θ₃ 2 :=
    fun θ₃ t ↦ hcast θ₃ t 2
  have h3 : ∀ (θ₃ : (k : Fin 3) → Fin (![n₁, n₂, n₃, n₄] (Fin.castSucc k))) (t : Fin n₄),
      Fin.snoc (α := fun k : Fin 4 ↦ Fin (![n₁, n₂, n₃, n₄] k)) θ₃ t 3 = t :=
    fun θ₃ t ↦ Fin.snoc_last (α := fun k : Fin 4 ↦ Fin (![n₁, n₂, n₃, n₄] k)) t θ₃
  have hsingle_same :
      (Pi.single s (1 : ℝ) : Fin (![n₁, n₂, n₃, n₄] 3) → ℝ) s = 1 :=
    Pi.single_eq_same (M := fun _ : Fin n₄ ↦ ℝ) s (1 : ℝ)
  have hsingle_ne : ∀ (t : Fin n₄), t ≠ s →
      (Pi.single s (1 : ℝ) : Fin (![n₁, n₂, n₃, n₄] 3) → ℝ) t = 0 :=
    fun t hts ↦ Pi.single_eq_of_ne (M := fun _ : Fin n₄ ↦ ℝ) hts (1 : ℝ)
  ext ω
  dsimp only [frameOuterProd]
  rw [multilinearContract_apply, multilinearContract_apply, Finset.sum_mul]
  let e : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) ≃
      ((k : Fin 3) → Fin (![n₁, n₂, n₃, n₄] (Fin.castSucc k))) × Fin n₄ :=
    { toFun := fun θ ↦ (fun k ↦ θ (Fin.castSucc k), θ 3)
      invFun := fun p ↦ Fin.snoc (α := fun k : Fin 4 ↦ Fin (![n₁, n₂, n₃, n₄] k)) p.1 p.2
      left_inv := fun θ ↦ funext fun k ↦ by
        refine Fin.lastCases ?_ ?_ k
        · rfl
        · intro j; exact hcast _ _ j
      right_inv := fun p ↦ Prod.ext (funext fun j ↦ hcast p.1 p.2 j) rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ₃ _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · dsimp only [e, Equiv.coe_fn_symm_mk, frameOuterProd]
    rw [Fin.prod_univ_four, Fin.prod_univ_three, h0, h1, h2, h3,
      show (fun k : Fin 3 ↦
        Fin.snoc (α := fun k : Fin 4 ↦ Fin (![n₁, n₂, n₃, n₄] k)) θ₃ s k.castSucc) = θ₃ from
        funext (hcast θ₃ s),
      hsingle_same, mul_one]
    exact mul_right_comm _ _ _
  · intro t _ hts
    dsimp only [e, Equiv.coe_fn_symm_mk, frameOuterProd]
    rw [h3, hsingle_ne t hts, mul_zero, mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ s))

/-- **Subsection 6.1 streamed core-sketch sum** (`accepted_paper.tex` lines 431–439): summing the
frame core sketches `(A_s ×_1 Y_1ᵀ ×_2 Y_2ᵀ) ∘ y_sᵀ` over `s : Fin n₄` equals the partial Tucker3
core sketch `smlnCoreSketch A (tucker3YFamily Y₁ Y₂ Y₄)`. -/
theorem tucker3_coreSketch_sum_eq {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ) :
    smlnCoreSketch A (tucker3YFamily Y₁ Y₂ Y₄) =
      ∑ s : Fin n₄,
        frameOuterProd (n := ![s₁, s₂, n₃, s₄])
          (multilinearContract (frameSpatialSketchFamily (n₄ := n₄) (s₄ := s₄) Y₁ Y₂)
            (timeFrameSlice A s))
          (fun j : Fin s₄ ↦ Y₄ s j) := by
  rw [smlnCoreSketch_def, multilinearContract_tucker3YFamily_eq]
  conv_lhs => rw [eq_sum_frameOuterProd_single A]
  rw [multilinearContract_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact tucker3_coreSketch_frameOuterProd (timeFrameSlice A s) Y₁ Y₂ Y₄ s

private lemma smlnOmega_apply_eq {d : ℕ} {n r s : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d)
    (i : Fin (n k)) (j : Fin (r k)) :
    smlnOmega A X Y k i j =
      ∑ c : SMLNSketchColIdx n s k,
        (∑ r_idx : ModeComplIdx n k,
          modeUnfold k A i r_idx * prefixKronEmbed Y k r_idx c) * X k c j := by
  rw [smlnOmega_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.mul_apply]

private lemma modeUnfold_last_frameOuterProd_of_ne {n : Fin 4 → ℕ}
    (A_s : ((k : Fin 3) → Fin (n (Fin.castSucc k))) → ℝ) (v : Fin (n 3) → ℝ)
    (t : Fin (n 3)) (ht : v t = 0) (r_idx : ModeComplIdx n 3) :
    modeUnfold 3 (frameOuterProd A_s v) t r_idx = 0 := by
  rw [modeUnfold_apply, frameOuterProd_apply]
  simp only [↓reduceDIte, ht, mul_zero]

/-- **Subsection 6.1 mode-4 sketch localization** (`accepted_paper.tex` lines 431–439): when mode 3
is left uncompressed (`Y 2 = 1`), the mode-4 sketch `Ω_4^(s) = (H_s ×_1 Y_1ᵀ ×_2 Y_2ᵀ) ×_{-4} X_4`
on a single frame `H_s = A_s ∘ e_s` equals `smlnOmega H_s X (tucker3YFamily Y₁ Y₂ Y₄) 3`, and
vanishes on every temporal row `t ≠ s`. -/
theorem tucker3_omega4_frameOuterProd_eq_zero_of_ne {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A_s : ((k : Fin 3) → Fin (![n₁, n₂, n₃, n₄] (Fin.castSucc k))) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ)
    (s t : Fin n₄) (hts : t ≠ s) (j : Fin r₄) :
    smlnOmega (frameOuterProd (n := ![n₁, n₂, n₃, n₄]) A_s (Pi.single s 1))
      X (tucker3YFamily Y₁ Y₂ Y₄) 3 t j = 0 := by
  refine (smlnOmega_apply_eq
    (frameOuterProd (n := ![n₁, n₂, n₃, n₄]) A_s (Pi.single s 1))
    X (tucker3YFamily Y₁ Y₂ Y₄) 3 t j).trans (Finset.sum_eq_zero fun c _ ↦ ?_)
  refine mul_eq_zero_of_left (Finset.sum_eq_zero fun r_idx _ ↦ ?_) _
  refine mul_eq_zero_of_left ?_ _
  have hsingle : (Pi.single s (1 : ℝ) : Fin n₄ → ℝ) t = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Fin n₄ ↦ ℝ) hts 1
  exact modeUnfold_last_frameOuterProd_of_ne A_s (Pi.single s 1) t hsingle r_idx

/-- Streamed mode factor family extracted from `S : SMLNSketchOutput` for partial Tucker3
recovery (`accepted_paper.tex` lines 431–439, Section 4 lines 305–335), keeping mode `2` equal
to `1`. -/
noncomputable def tucker3StreamFactorFamily {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (S : SMLNSketchOutput 4 ![n₁, n₂, n₃, n₄] ![r₁, r₂, n₃, r₄] ![s₁, s₂, n₃, s₄])
    (R₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (R₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (R₄ : Matrix (Fin r₄) (Fin r₄) ℝ) :
    (k : Fin 4) → Matrix (Fin (![n₁, n₂, n₃, n₄] k)) (Fin (![r₁, r₂, n₃, r₄] k)) ℝ
  | 0 =>
      let Ω₀ : Matrix (Fin n₁) (Fin r₁) ℝ := S.Omega 0
      Ω₀ * R₁.pinv
  | 1 =>
      let Ω₁ : Matrix (Fin n₂) (Fin r₂) ℝ := S.Omega 1
      Ω₁ * R₂.pinv
  | 2 => (1 : Matrix (Fin n₃) (Fin n₃) ℝ)
  | 3 =>
      let Ω₃ : Matrix (Fin n₄) (Fin r₄) ℝ := S.Omega 3
      Ω₃ * R₄.pinv

/-- Mode-0 entry of `tucker3StreamFactorFamily` is `S.Omega 0 * R₁.pinv`. -/
@[simp, grind =] theorem tucker3StreamFactorFamily_zero {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (S : SMLNSketchOutput 4 ![n₁, n₂, n₃, n₄] ![r₁, r₂, n₃, r₄] ![s₁, s₂, n₃, s₄])
    (R₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (R₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (R₄ : Matrix (Fin r₄) (Fin r₄) ℝ) :
    tucker3StreamFactorFamily S R₁ R₂ R₄ 0 =
      let Ω₀ : Matrix (Fin n₁) (Fin r₁) ℝ := S.Omega 0
      Ω₀ * R₁.pinv := by rfl

/-- Mode-1 entry of `tucker3StreamFactorFamily` is `S.Omega 1 * R₂.pinv`. -/
@[simp, grind =] theorem tucker3StreamFactorFamily_one {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (S : SMLNSketchOutput 4 ![n₁, n₂, n₃, n₄] ![r₁, r₂, n₃, r₄] ![s₁, s₂, n₃, s₄])
    (R₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (R₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (R₄ : Matrix (Fin r₄) (Fin r₄) ℝ) :
    tucker3StreamFactorFamily S R₁ R₂ R₄ 1 =
      let Ω₁ : Matrix (Fin n₂) (Fin r₂) ℝ := S.Omega 1
      Ω₁ * R₂.pinv := by rfl

/-- Mode-2 entry of `tucker3StreamFactorFamily` is the `n₃ × n₃` identity matrix. -/
@[simp, grind =] theorem tucker3StreamFactorFamily_two {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (S : SMLNSketchOutput 4 ![n₁, n₂, n₃, n₄] ![r₁, r₂, n₃, r₄] ![s₁, s₂, n₃, s₄])
    (R₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (R₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (R₄ : Matrix (Fin r₄) (Fin r₄) ℝ) :
    tucker3StreamFactorFamily S R₁ R₂ R₄ 2 = (1 : Matrix (Fin n₃) (Fin n₃) ℝ) := by rfl

/-- Mode-3 entry of `tucker3StreamFactorFamily` is `S.Omega 3 * R₄.pinv`. -/
@[simp, grind =] theorem tucker3StreamFactorFamily_three {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (S : SMLNSketchOutput 4 ![n₁, n₂, n₃, n₄] ![r₁, r₂, n₃, r₄] ![s₁, s₂, n₃, s₄])
    (R₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (R₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (R₄ : Matrix (Fin r₄) (Fin r₄) ℝ) :
    tucker3StreamFactorFamily S R₁ R₂ R₄ 3 =
      let Ω₃ : Matrix (Fin n₄) (Fin r₄) ℝ := S.Omega 3
      Ω₃ * R₄.pinv := by rfl

private lemma tucker3_mode_proj_eq_of_qr {m₁ p q : ℕ}
    {Ω : Matrix (Fin m₁) (Fin p) ℝ} {Y : Matrix (Fin m₁) (Fin q) ℝ}
    {Q : Matrix (Fin q) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQR : Yᵀ * Ω = Q * R) (hQ : Q.IsOrthonormalCols)
    (hfull : Function.Injective (Yᵀ * Ω).mulVec) :
    (Ω * R.pinv) * Qᵀ * Yᵀ = Ω * (Yᵀ * Ω).pinv * Yᵀ := by
  obtain ⟨hU, hp⟩ := isUnit_and_pinv_of_qr_of_mulVec_injective hQR hQ hfull
  rw [hp, hU.pinv_eq_inv]
  simp only [Matrix.mul_assoc]

private lemma mul_pinv_congr {m₁ p : ℕ} {M₁ M₂ : Matrix (Fin m₁) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} (h : M₁ = M₂) :
    M₁ * R.pinv = M₂ * R.pinv :=
  congrArg (· * R.pinv) h

/-- **Subsection 6.1 partial Tucker3 reconstruction** (`accepted_paper.tex` line 437): leaving
mode 3 uncompressed (`factor_3 = 1` and `Q_3 = 1`), the Tucker3 factorization
`C ×_1 F_1 ×_2 F_2 ×_4 F_4` with `C = B_d ×_1 Q_1ᵀ ×_2 Q_2ᵀ ×_4 Q_4ᵀ` and `F_k = Ω_k R_k⁺`
(`k ∈ {1, 2, 4}`) equals `A ×_1 P_1 ×_2 P_2 ×_3 1 ×_4 P_4`. -/
theorem tucker3_partialRecovery_eval_eq {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ)
    (Q₁ : Matrix (Fin s₁) (Fin r₁) ℝ) (Q₂ : Matrix (Fin s₂) (Fin r₂) ℝ)
    (Q₄ : Matrix (Fin s₄) (Fin r₄) ℝ)
    (R₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (R₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (R₄ : Matrix (Fin r₄) (Fin r₄) ℝ)
    (hQ₁ : Q₁.IsOrthonormalCols) (hQ₂ : Q₂.IsOrthonormalCols) (hQ₄ : Q₄.IsOrthonormalCols)
    (hQR₁ : smlnPsi A X (tucker3YFamily Y₁ Y₂ Y₄) 0 = Q₁ * R₁)
    (hQR₂ : smlnPsi A X (tucker3YFamily Y₁ Y₂ Y₄) 1 = Q₂ * R₂)
    (hQR₄ : smlnPsi A X (tucker3YFamily Y₁ Y₂ Y₄) 3 = Q₄ * R₄)
    (hfull₁ : Function.Injective (smlnPsi A X (tucker3YFamily Y₁ Y₂ Y₄) 0).mulVec)
    (hfull₂ : Function.Injective (smlnPsi A X (tucker3YFamily Y₁ Y₂ Y₄) 1).mulVec)
    (hfull₄ : Function.Injective (smlnPsi A X (tucker3YFamily Y₁ Y₂ Y₄) 3).mulVec) :
    let Q := tucker3QFamily (n₃ := n₃) Q₁ Q₂ Q₄
    let F := tucker3FactorFamily A Y₁ Y₂ Y₄ X R₁ R₂ R₄
    let C := multilinearContract (fun k ↦ (Q k)ᵀ)
      (multilinearContract (tucker3SketchFamily Y₁ Y₂ Y₄) A)
    let P := tucker3ProjFamily A Y₁ Y₂ Y₄ X
    (TuckerDecomp.mk C F).eval = multilinearContract P A := by
  intro Q F C P
  rw [smlnPsi_def] at hQR₁ hQR₂ hQR₄ hfull₁ hfull₂ hfull₄
  rw [TuckerDecomp.eval_def]
  dsimp only [C]
  rw [← multilinearContract_tucker3YFamily_eq Y₁ Y₂ Y₄ A,
    multilinearContract_multilinearContract, multilinearContract_multilinearContract]
  congr 1
  funext k
  fin_cases k
  · dsimp only [F, Q, P, tucker3FactorFamily, tucker3QFamily, tucker3ProjFamily, tucker3YFamily]
    rw [smlnModeProj_eq_mul_transpose, smlnFactor_def, smlnPsi_def]
    exact tucker3_mode_proj_eq_of_qr hQR₁ hQ₁ hfull₁
  · dsimp only [F, Q, P, tucker3FactorFamily, tucker3QFamily, tucker3ProjFamily, tucker3YFamily]
    rw [smlnModeProj_eq_mul_transpose, smlnFactor_def, smlnPsi_def]
    exact tucker3_mode_proj_eq_of_qr hQR₂ hQ₂ hfull₂
  · change (1 : Matrix (Fin n₃) (Fin n₃) ℝ) * (1 : Matrix (Fin n₃) (Fin n₃) ℝ)ᵀ *
        (1 : Matrix (Fin n₃) (Fin n₃) ℝ)ᵀ = (1 : Matrix (Fin n₃) (Fin n₃) ℝ)
    simp
  · dsimp only [F, Q, P, tucker3FactorFamily, tucker3QFamily, tucker3ProjFamily, tucker3YFamily]
    rw [smlnModeProj_eq_mul_transpose, smlnFactor_def, smlnPsi_def]
    exact tucker3_mode_proj_eq_of_qr hQR₄ hQ₄ hfull₄

/-- **Subsection 6.1 streamed partial Tucker3 recovery** (`accepted_paper.tex` lines 431–439,
Section 4 lines 305–335): recovering via `smlnRecovery` from the frame-summed sketches
`∑ s : Fin n₄, smlnSketch (A_s ∘ e_s) X (tucker3YFamily Y₁ Y₂ Y₄)` using `(Q₁, Q₂, 1, Q₄)` and
`(R₁, R₂, 1, R₄)` equals `A ×_1 P_1 ×_2 P_2 ×_3 1 ×_4 P_4`. -/
theorem tucker3_streaming_partialRecovery_eval_eq {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ)
    (Q₁ : Matrix (Fin s₁) (Fin r₁) ℝ) (Q₂ : Matrix (Fin s₂) (Fin r₂) ℝ)
    (Q₄ : Matrix (Fin s₄) (Fin r₄) ℝ)
    (R₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (R₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (R₄ : Matrix (Fin r₄) (Fin r₄) ℝ)
    (hQ₁ : Q₁.IsOrthonormalCols) (hQ₂ : Q₂.IsOrthonormalCols) (hQ₄ : Q₄.IsOrthonormalCols)
    (hQR₁ : smlnPsi A X (tucker3YFamily Y₁ Y₂ Y₄) 0 = Q₁ * R₁)
    (hQR₂ : smlnPsi A X (tucker3YFamily Y₁ Y₂ Y₄) 1 = Q₂ * R₂)
    (hQR₄ : smlnPsi A X (tucker3YFamily Y₁ Y₂ Y₄) 3 = Q₄ * R₄)
    (hfull₁ : Function.Injective (smlnPsi A X (tucker3YFamily Y₁ Y₂ Y₄) 0).mulVec)
    (hfull₂ : Function.Injective (smlnPsi A X (tucker3YFamily Y₁ Y₂ Y₄) 1).mulVec)
    (hfull₄ : Function.Injective (smlnPsi A X (tucker3YFamily Y₁ Y₂ Y₄) 3).mulVec) :
    let S_sum := ∑ s : Fin n₄,
      smlnSketch (frameOuterProd (timeFrameSlice A s) (Pi.single s (1 : ℝ)))
        X (tucker3YFamily Y₁ Y₂ Y₄)
    let Q := tucker3QFamily (n₃ := n₃) Q₁ Q₂ Q₄
    let R_mat : (k : Fin 4) →
        Matrix (Fin (![r₁, r₂, n₃, r₄] k)) (Fin (![r₁, r₂, n₃, r₄] k)) ℝ
      | 0 => R₁
      | 1 => R₂
      | 2 => (1 : Matrix (Fin n₃) (Fin n₃) ℝ)
      | 3 => R₄
    (smlnRecovery S_sum Q R_mat).core =
      multilinearContract (fun k ↦ (Q k)ᵀ)
        (multilinearContract (tucker3SketchFamily Y₁ Y₂ Y₄) A) ∧
      (∀ k : Fin 4, k ≠ 2 →
        (smlnRecovery S_sum Q R_mat).factors k =
          tucker3FactorFamily A Y₁ Y₂ Y₄ X R₁ R₂ R₄ k) ∧
      (TuckerDecomp.mk
          (multilinearContract (fun k ↦ (Q k)ᵀ) S_sum.B_d)
          (tucker3StreamFactorFamily S_sum R₁ R₂ R₄)).eval =
        multilinearContract (tucker3ProjFamily A Y₁ Y₂ Y₄ X) A := by
  intro S_sum Q R_mat
  have hS_sum : S_sum = smlnSketch A X (tucker3YFamily Y₁ Y₂ Y₄) := by
    dsimp only [S_sum]
    conv_lhs =>
      arg 2; ext s
      rw [← one_smul ℝ (smlnSketch (frameOuterProd (timeFrameSlice A s) (Pi.single s (1 : ℝ)))
        X (tucker3YFamily Y₁ Y₂ Y₄))]
    rw [← smlnSketch_sum_smul]
    simp_rw [one_smul]
    have hA : (∑ s : Fin n₄, frameOuterProd (timeFrameSlice A s) (Pi.single s (1 : ℝ))) = A :=
      (eq_sum_frameOuterProd_single A).symm
    rw [hA]
  have hB_d : S_sum.B_d = multilinearContract (tucker3SketchFamily Y₁ Y₂ Y₄) A := by
    rw [hS_sum, smlnSketch_B_d, smlnCoreSketch_def, multilinearContract_tucker3YFamily_eq]
  have hOm : ∀ k : Fin 4, S_sum.Omega k = smlnOmega A X (tucker3YFamily Y₁ Y₂ Y₄) k := fun k ↦ by
    rw [hS_sum, smlnSketch_Omega]
  refine ⟨?_, ?_, ?_⟩
  · rw [smlnRecovery_core, hB_d]
  · intro k hk
    fin_cases k
    · rw [smlnRecovery_factors]; exact mul_pinv_congr (hOm 0)
    · rw [smlnRecovery_factors]; exact mul_pinv_congr (hOm 1)
    · exact False.elim (hk rfl)
    · rw [smlnRecovery_factors]; exact mul_pinv_congr (hOm 3)
  · have hF_eq : tucker3StreamFactorFamily S_sum R₁ R₂ R₄ =
        tucker3FactorFamily A Y₁ Y₂ Y₄ X R₁ R₂ R₄ := by
      funext k
      fin_cases k
      · exact mul_pinv_congr (hOm 0)
      · exact mul_pinv_congr (hOm 1)
      · rfl
      · exact mul_pinv_congr (hOm 3)
    rw [hB_d, hF_eq]
    exact tucker3_partialRecovery_eval_eq A Y₁ Y₂ Y₄ X Q₁ Q₂ Q₄ R₁ R₂ R₄
      hQ₁ hQ₂ hQ₄ hQR₁ hQR₂ hQR₄ hfull₁ hfull₂ hfull₄

end Tucker3Order4

section Tucker3SkipMode

/-- Skip-mode permutation `(0, 1, 3, 2)` on `Fin 4` corresponding to the 1-based processing
ordering `(p_1, p_2, p_3, p_4) = (1, 2, 4, 3)` (`accepted_paper.tex` line 439), placing the third
(color) mode `2` last as the skip mode (`k = 3`). -/
@[expose] def tucker3Perm : Fin 4 ≃ Fin 4 := Equiv.swap 2 3

/-- Definitional expansion of `tucker3Perm`. -/
theorem tucker3Perm_def : tucker3Perm = Equiv.swap (2 : Fin 4) 3 := by rfl

/-- `tucker3Perm` fixes mode `0`. -/
@[simp, grind =] theorem tucker3Perm_zero : tucker3Perm 0 = 0 := by decide

/-- `tucker3Perm` fixes mode `1`. -/
@[simp, grind =] theorem tucker3Perm_one : tucker3Perm 1 = 1 := by decide

/-- `tucker3Perm` sends step `2` to the temporal mode `3`. -/
@[simp, grind =] theorem tucker3Perm_two : tucker3Perm 2 = 3 := by decide

/-- `tucker3Perm` sends step `3` (the skip step) to the color mode `2`. -/
@[simp, grind =] theorem tucker3Perm_three : tucker3Perm 3 = 2 := by decide

/-- `tucker3Perm` is an involution: `tucker3Perm.symm = tucker3Perm`. -/
@[simp, grind =] theorem tucker3Perm_symm : tucker3Perm.symm = tucker3Perm :=
  Equiv.symm_swap 2 3

/-- Dimension agreement between the permuted partial-sketch profile and the natural profile on
compressed steps `k.1 < 3` under `tucker3Perm`. -/
theorem seqModeProdDim_tucker3Perm_eq (n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ)
    {k : Fin 4} (hk : k.1 < 3) (u : Fin 4) :
    seqModeProdDim (![n₁, n₂, n₃, n₄] ∘ tucker3Perm)
        (partialSketchDim ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] tucker3Perm 3)
        k.1 (tucker3Perm.symm u) =
      seqModeProdDim ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] (tucker3Perm k).1 u := by
  fin_cases k <;> dsimp <;>
    first
    | exact False.elim (Nat.not_lt_of_ge (le_refl 3) hk)
    | (fin_cases u <;> simp [seqModeProdDim_def])

/-- Inverse-oriented dimension agreement for `tucker3ColIdxEquiv`. -/
theorem seqModeProdDim_tucker3Perm_symm_eq (n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ)
    {k : Fin 4} (hk : k.1 < 3) (t : Fin 4) :
    seqModeProdDim ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] (tucker3Perm k).1 (tucker3Perm t) =
      seqModeProdDim (![n₁, n₂, n₃, n₄] ∘ tucker3Perm)
        (partialSketchDim ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] tucker3Perm 3) k.1 t := by
  simpa only [Equiv.symm_apply_apply] using
    (seqModeProdDim_tucker3Perm_eq n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk (tucker3Perm t)).symm

/-- Canonical reindexing of right-sketch column indices from permuted Algorithm 1 coordinates on
compressed step `k.1 < 3` to natural Tucker3 coordinates on mode `tucker3Perm k`. -/
def tucker3ColIdxEquiv (n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ) {k : Fin 4} (hk : k.1 < 3) :
    SMLNSketchColIdx (![n₁, n₂, n₃, n₄] ∘ tucker3Perm)
        (partialSketchDim ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] tucker3Perm 3) k ≃
      SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] (tucker3Perm k) where
  toFun c u :=
    Fin.cast (seqModeProdDim_tucker3Perm_eq n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk u.1)
      (c ⟨tucker3Perm.symm u.1, fun h ↦ u.2 (tucker3Perm.symm_apply_eq.mp h)⟩)
  invFun c' t :=
    Fin.cast (seqModeProdDim_tucker3Perm_symm_eq n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk t.1)
      (c' ⟨tucker3Perm t.1, fun h ↦ t.2 (tucker3Perm.injective h)⟩)
  left_inv c := funext fun t ↦ Fin.ext <| by
    simp only [Fin.val_cast]
    exact congrArg (fun x : {t : Fin 4 // t ≠ k} ↦ (c x).1)
      (Subtype.ext (tucker3Perm.symm_apply_apply t.1))
  right_inv c' := funext fun u ↦ Fin.ext <| by
    simp only [Fin.val_cast]
    exact congrArg (fun x : {u : Fin 4 // u ≠ tucker3Perm k} ↦ (c' x).1)
      (Subtype.ext (tucker3Perm.apply_symm_apply u.1))

/-- Evaluation of `tucker3ColIdxEquiv` on a column multi-index. -/
@[simp, grind =] theorem tucker3ColIdxEquiv_apply (n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ)
    {k : Fin 4} (hk : k.1 < 3)
    (c : SMLNSketchColIdx (![n₁, n₂, n₃, n₄] ∘ tucker3Perm)
      (partialSketchDim ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] tucker3Perm 3) k)
    (u : {u : Fin 4 // u ≠ tucker3Perm k}) :
    tucker3ColIdxEquiv n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk c u =
      Fin.cast (seqModeProdDim_tucker3Perm_eq n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk u.1)
        (c ⟨tucker3Perm.symm u.1, fun h ↦ u.2 (tucker3Perm.symm_apply_eq.mp h)⟩) := by
  rfl

/-- Evaluation of `(tucker3ColIdxEquiv ...).symm` on a natural column multi-index. -/
@[simp, grind =] theorem tucker3ColIdxEquiv_symm_apply (n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ)
    {k : Fin 4} (hk : k.1 < 3)
    (c' : SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] (tucker3Perm k))
    (t : {t : Fin 4 // t ≠ k}) :
    (tucker3ColIdxEquiv n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk).symm c' t =
      Fin.cast (seqModeProdDim_tucker3Perm_symm_eq n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk t.1)
        (c' ⟨tucker3Perm t.1, fun h ↦ t.2 (tucker3Perm.injective h)⟩) := by
  rfl

private lemma permuteModes_symm_multilinearContract_comp {d : ℕ} {n : Fin d → ℕ}
    (p : Fin d ≃ Fin d) (P : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (A : ((m : Fin d) → Fin (n m)) → ℝ) :
    (permuteModes ℝ p).symm
        (multilinearContract (fun k ↦ P (p k)) (permuteModes ℝ p A)) =
      multilinearContract P A := by
  ext i
  rw [permuteModes_symm_apply, multilinearContract_apply, multilinearContract_apply]
  let e : ((k : Fin d) → Fin (n (p k))) ≃ ((m : Fin d) → Fin (n m)) :=
    Equiv.piCongrLeft (fun m ↦ Fin (n m)) p
  refine Fintype.sum_equiv e _ _ fun θ' ↦ ?_
  rw [permuteModes_apply]
  congr 1
  conv_rhs => rw [← p.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [show e θ' (p k) = θ' k from Equiv.piCongrLeft_apply_apply (fun m ↦ Fin (n m)) p θ' k]

private lemma modeUnfold_permuteModes_tucker3Perm {n : Fin 4 → ℕ}
    (A : ((m : Fin 4) → Fin (n m)) → ℝ) (k : Fin 4) (i : Fin (n (tucker3Perm k)))
    (r_idx : ModeComplIdx (n ∘ tucker3Perm) k) :
    modeUnfold k (permuteModes ℝ tucker3Perm A) i r_idx =
      modeUnfold (tucker3Perm k) A i
        (fun u ↦ Fin.cast (congr_arg n (tucker3Perm.apply_symm_apply u.1))
          (r_idx ⟨tucker3Perm.symm u.1,
            fun h ↦ u.2 (tucker3Perm.symm_apply_eq.mp h)⟩)) := by
  rw [modeUnfold_apply, modeUnfold_apply, permuteModes_apply]
  refine congr_arg A (funext fun u ↦ Fin.ext ?_)
  have hval : ∀ (f : (t : Fin 4) → Fin (n (tucker3Perm t))) (v : Fin 4) (hv : tucker3Perm v = u),
      (Equiv.piCongrLeft (fun m ↦ Fin (n m)) tucker3Perm f u).1 = (f v).1 := by
    intro f v hv; subst hv; rw [Equiv.piCongrLeft_apply_apply]
  by_cases hu : u = tucker3Perm k
  · subst hu
    rw [hval _ k rfl]
    simp only [↓reduceDIte]
  · have h : tucker3Perm.symm u ≠ k :=
      fun heq ↦ hu (tucker3Perm.symm_apply_eq.mp heq)
    rw [hval _ (tucker3Perm.symm u) (tucker3Perm.apply_symm_apply u)]
    simp only [h, hu, ↓reduceDIte, Fin.val_cast]

private lemma tucker3Perm_lt_of_lt :
    ∀ (k t : Fin 4), k.1 < 3 → t.1 < k.1 → (tucker3Perm t).1 < (tucker3Perm k).1 := by
  decide

private lemma tucker3Perm_skip_eq_two :
    ∀ (k t : Fin 4), k.1 < 3 → ¬ t.1 < k.1 → t ≠ k →
      (tucker3Perm t).1 < (tucker3Perm k).1 → tucker3Perm t = 2 := by
  decide

private lemma prefixSketchMatrix_tucker3_factor {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (Y_p : (k : Fin 4) → k.1 < 3 →
      Matrix (Fin (![n₁, n₂, n₃, n₄] (tucker3Perm k)))
        (Fin (![s₁, s₂, n₃, s₄] (tucker3Perm k))) ℝ)
    (hY : ∀ (k : Fin 4) (hk : k.1 < 3), Y_p k hk = tucker3YFamily Y₁ Y₂ Y₄ (tucker3Perm k))
    {k : Fin 4} (hk : k.1 < 3)
    (r_idx : ModeComplIdx (![n₁, n₂, n₃, n₄] ∘ tucker3Perm) k)
    (c : SMLNSketchColIdx (![n₁, n₂, n₃, n₄] ∘ tucker3Perm)
      (partialSketchDim ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] tucker3Perm 3) k)
    (t : Fin 4) (htk : t ≠ k) :
    prefixSketchMatrix (partialYFamily Y_p) k.1 t (c ⟨t, htk⟩) (r_idx ⟨t, htk⟩) =
      prefixSketchMatrix (tucker3YFamily Y₁ Y₂ Y₄) (tucker3Perm k).1 (tucker3Perm t)
        (tucker3ColIdxEquiv n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk c
          ⟨tucker3Perm t, fun h ↦ htk (tucker3Perm.injective h)⟩)
        (Fin.cast (congr_arg ![n₁, n₂, n₃, n₄] (tucker3Perm.apply_symm_apply (tucker3Perm t)))
          (r_idx ⟨tucker3Perm.symm (tucker3Perm t),
            fun h ↦ htk (by rwa [tucker3Perm.symm_apply_apply] at h)⟩)) := by
  have hc_val :
      (tucker3ColIdxEquiv n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk c
        ⟨tucker3Perm t, fun h ↦ htk (tucker3Perm.injective h)⟩).1 = (c ⟨t, htk⟩).1 := by
    rw [tucker3ColIdxEquiv_apply, Fin.val_cast]
    exact congrArg (fun x : {x : Fin 4 // x ≠ k} ↦ (c x).1)
      (Subtype.ext (tucker3Perm.symm_apply_apply t))
  have hr_val :
      (r_idx ⟨tucker3Perm.symm (tucker3Perm t),
        fun h ↦ htk (by rwa [tucker3Perm.symm_apply_apply] at h)⟩).1 =
        (r_idx ⟨t, htk⟩).1 :=
    congrArg (fun x : {x : Fin 4 // x ≠ k} ↦ (r_idx x).1)
      (Subtype.ext (tucker3Perm.symm_apply_apply t))
  by_cases hlt : t.1 < k.1
  · have ht3 : t.1 < 3 := lt_trans hlt hk
    have hperm_lt : (tucker3Perm t).1 < (tucker3Perm k).1 :=
      tucker3Perm_lt_of_lt k t hk hlt
    rw [prefixSketchMatrix_def, prefixSketchMatrix_def]
    simp only [Matrix.of_apply, hlt, hperm_lt, ↓reduceDIte, transpose_apply,
      partialYFamily_of_lt _ ht3, submatrix_apply, id_eq, hY t ht3]
    exact congrArg₂ (tucker3YFamily Y₁ Y₂ Y₄ (tucker3Perm t))
      (Fin.ext (by simp only [Fin.val_cast]; exact hr_val.symm))
      (Fin.ext (by simp only [Fin.val_cast]; exact hc_val.symm))
  · by_cases hperm_lt : (tucker3Perm t).1 < (tucker3Perm k).1
    · have ht2 : tucker3Perm t = 2 := tucker3Perm_skip_eq_two k t hk hlt htk hperm_lt
      have hmat_eq : ∀ (m : Fin 4) (hm : m = 2)
          (a : Fin (![n₁, n₂, n₃, n₄] m)) (b : Fin (![s₁, s₂, n₃, s₄] m)),
          tucker3YFamily Y₁ Y₂ Y₄ m a b = if a.1 = b.1 then (1 : ℝ) else 0 := by
        intro m hm a b
        subst hm
        dsimp at a b
        change (1 : Matrix (Fin n₃) (Fin n₃) ℝ) a b = if a.1 = b.1 then (1 : ℝ) else 0
        rw [Matrix.one_apply]
        exact if_congr Fin.ext_iff rfl rfl
      rw [prefixSketchMatrix_def, prefixSketchMatrix_def]
      simp only [Matrix.of_apply, hlt, hperm_lt, ↓reduceDIte, transpose_apply]
      rw [hmat_eq (tucker3Perm t) ht2]
      simp only [Fin.val_cast, hr_val, hc_val, eq_comm]
    · rw [prefixSketchMatrix_def, prefixSketchMatrix_def]
      simp only [Matrix.of_apply, hlt, hperm_lt, ↓reduceDIte, Fin.val_cast, hc_val, hr_val]

private lemma prefixKronEmbed_partialYFamily_tucker3 {n₁ n₂ n₃ n₄ s₁ s₂ s₄ : ℕ}
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (Y_p : (k : Fin 4) → k.1 < 3 →
      Matrix (Fin (![n₁, n₂, n₃, n₄] (tucker3Perm k)))
        (Fin (![s₁, s₂, n₃, s₄] (tucker3Perm k))) ℝ)
    (hY : ∀ (k : Fin 4) (hk : k.1 < 3), Y_p k hk = tucker3YFamily Y₁ Y₂ Y₄ (tucker3Perm k))
    {k : Fin 4} (hk : k.1 < 3)
    (r_idx : ModeComplIdx (![n₁, n₂, n₃, n₄] ∘ tucker3Perm) k)
    (c : SMLNSketchColIdx (![n₁, n₂, n₃, n₄] ∘ tucker3Perm)
      (partialSketchDim ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] tucker3Perm 3) k) :
    prefixKronEmbed (n := ![n₁, n₂, n₃, n₄] ∘ tucker3Perm) (partialYFamily Y_p) k r_idx c =
      prefixKronEmbed (n := ![n₁, n₂, n₃, n₄]) (tucker3YFamily Y₁ Y₂ Y₄) (tucker3Perm k)
        (fun u ↦ Fin.cast (congr_arg ![n₁, n₂, n₃, n₄] (tucker3Perm.apply_symm_apply u.1))
          (r_idx ⟨tucker3Perm.symm u.1,
            fun h ↦ u.2 (tucker3Perm.symm_apply_eq.mp h)⟩))
        (tucker3ColIdxEquiv n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk c) := by
  rw [prefixKronEmbed_apply, prefixKronEmbed_apply]
  let e : {t : Fin 4 // t ≠ k} ≃ {u : Fin 4 // u ≠ tucker3Perm k} :=
    { toFun := fun t ↦ ⟨tucker3Perm t.1, fun h ↦ t.2 (tucker3Perm.injective h)⟩
      invFun := fun u ↦ ⟨tucker3Perm.symm u.1,
        fun h ↦ u.2 (tucker3Perm.symm_apply_eq.mp h)⟩
      left_inv := fun t ↦ Subtype.ext (tucker3Perm.symm_apply_apply t.1)
      right_inv := fun u ↦ Subtype.ext (tucker3Perm.apply_symm_apply u.1) }
  refine Fintype.prod_equiv e _ _ fun ⟨t, htk⟩ ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  exact prefixSketchMatrix_tucker3_factor Y₁ Y₂ Y₄ Y_p hY hk r_idx c t htk

private lemma smlnAlg1PartialOmega_tucker3_eq {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (X_p : (k : Fin 4) → k.1 < 3 →
      Matrix (SMLNSketchColIdx (![n₁, n₂, n₃, n₄] ∘ tucker3Perm)
        (partialSketchDim ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] tucker3Perm 3) k)
        (Fin (![r₁, r₂, n₃, r₄] (tucker3Perm k))) ℝ)
    (Y_p : (k : Fin 4) → k.1 < 3 →
      Matrix (Fin (![n₁, n₂, n₃, n₄] (tucker3Perm k)))
        (Fin (![s₁, s₂, n₃, s₄] (tucker3Perm k))) ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ)
    (hY : ∀ (k : Fin 4) (hk : k.1 < 3), Y_p k hk = tucker3YFamily Y₁ Y₂ Y₄ (tucker3Perm k))
    (hX : ∀ (k : Fin 4) (hk : k.1 < 3),
      X_p k hk = (X (tucker3Perm k)).submatrix
        (tucker3ColIdxEquiv n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk) id)
    {k : Fin 4} (hk : k.1 < 3) :
    smlnAlg1PartialOmega tucker3Perm 3 A X_p Y_p k hk =
      smlnOmega A X (tucker3YFamily Y₁ Y₂ Y₄) (tucker3Perm k) := by
  ext i j
  rw [smlnAlg1PartialOmega_eq_modeUnfold_mul, smlnOmega_def, Matrix.mul_apply, Matrix.mul_apply]
  let e_c := tucker3ColIdxEquiv n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk
  let e_r : ModeComplIdx (![n₁, n₂, n₃, n₄] ∘ tucker3Perm) k ≃
      ModeComplIdx ![n₁, n₂, n₃, n₄] (tucker3Perm k) :=
    { toFun := fun r_idx u ↦
        Fin.cast (congr_arg ![n₁, n₂, n₃, n₄] (tucker3Perm.apply_symm_apply u.1))
          (r_idx ⟨tucker3Perm.symm u.1,
            fun h ↦ u.2 (tucker3Perm.symm_apply_eq.mp h)⟩)
      invFun := fun r_idx' t ↦
        r_idx' ⟨tucker3Perm t.1, fun h ↦ t.2 (tucker3Perm.injective h)⟩
      left_inv := fun r_idx ↦ funext fun t ↦ Fin.ext <| by
        simp only [Fin.val_cast]
        exact congrArg (fun x : {t : Fin 4 // t ≠ k} ↦ (r_idx x).1)
          (Subtype.ext (tucker3Perm.symm_apply_apply t.1))
      right_inv := fun r_idx' ↦ funext fun u ↦ Fin.ext <| by
        simp only [Fin.val_cast]
        exact congrArg (fun x : {u : Fin 4 // u ≠ tucker3Perm k} ↦ (r_idx' x).1)
          (Subtype.ext (tucker3Perm.apply_symm_apply u.1)) }
  refine Fintype.sum_equiv e_c _ _ fun c ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, hX k hk, submatrix_apply, id_eq]
  congr 1
  refine Fintype.sum_equiv e_r _ _ fun r_idx ↦ ?_
  rw [modeUnfold_permuteModes_tucker3Perm,
    prefixKronEmbed_partialYFamily_tucker3 Y₁ Y₂ Y₄ Y_p hY hk r_idx c]
  rfl

/-- Unconditional projector bridge between `smlnAlg1PartialModeProj` under `tucker3Perm` and
`tucker3ProjFamily` (`accepted_paper.tex` lines 437–439). -/
theorem tucker3_alg1_partialModeProj_eval_eq {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (X_p : (k : Fin 4) → k.1 < 3 →
      Matrix (SMLNSketchColIdx (![n₁, n₂, n₃, n₄] ∘ tucker3Perm)
        (partialSketchDim ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] tucker3Perm 3) k)
        (Fin (![r₁, r₂, n₃, r₄] (tucker3Perm k))) ℝ)
    (Y_p : (k : Fin 4) → k.1 < 3 →
      Matrix (Fin (![n₁, n₂, n₃, n₄] (tucker3Perm k)))
        (Fin (![s₁, s₂, n₃, s₄] (tucker3Perm k))) ℝ)
    (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
    (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
    (X : (k : Fin 4) →
      Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
        (Fin (![r₁, r₂, n₃, r₄] k)) ℝ)
    (hY : ∀ (k : Fin 4) (hk : k.1 < 3), Y_p k hk = tucker3YFamily Y₁ Y₂ Y₄ (tucker3Perm k))
    (hX : ∀ (k : Fin 4) (hk : k.1 < 3),
      X_p k hk = (X (tucker3Perm k)).submatrix
        (tucker3ColIdxEquiv n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk) id) :
    (permuteModes ℝ tucker3Perm).symm
        (multilinearContract
          (smlnAlg1PartialModeProj (r := ![r₁, r₂, n₃, r₄]) (s := ![s₁, s₂, n₃, s₄])
            tucker3Perm 3 A X_p Y_p)
          (permuteModes ℝ tucker3Perm A)) =
      multilinearContract (tucker3ProjFamily A Y₁ Y₂ Y₄ X) A := by
  have hproj : smlnAlg1PartialModeProj (r := ![r₁, r₂, n₃, r₄]) (s := ![s₁, s₂, n₃, s₄])
      tucker3Perm 3 A X_p Y_p =
      fun k ↦ tucker3ProjFamily A Y₁ Y₂ Y₄ X (tucker3Perm k) := by
    funext k
    fin_cases k <;> dsimp
    · have hΩ := smlnAlg1PartialOmega_tucker3_eq A X_p Y_p Y₁ Y₂ Y₄ X hY hX (k := 0) (by decide)
      rw [smlnAlg1PartialModeProj_of_lt _ _ _ _ _ (by decide), smlnAlg1PartialPsi_def, hΩ,
        hY 0 (by decide), tucker3Perm_zero, tucker3ProjFamily_zero, smlnModeProj_eq_mul_transpose,
        smlnFactor_def, smlnPsi_def]
    · have hΩ := smlnAlg1PartialOmega_tucker3_eq A X_p Y_p Y₁ Y₂ Y₄ X hY hX (k := 1) (by decide)
      rw [smlnAlg1PartialModeProj_of_lt _ _ _ _ _ (by decide), smlnAlg1PartialPsi_def, hΩ,
        hY 1 (by decide), tucker3Perm_one, tucker3ProjFamily_one, smlnModeProj_eq_mul_transpose,
        smlnFactor_def, smlnPsi_def]
    · have hΩ := smlnAlg1PartialOmega_tucker3_eq A X_p Y_p Y₁ Y₂ Y₄ X hY hX (k := 2) (by decide)
      rw [smlnAlg1PartialModeProj_of_lt _ _ _ _ _ (by decide), smlnAlg1PartialPsi_def, hΩ,
        hY 2 (by decide), tucker3Perm_two, tucker3ProjFamily_three, smlnModeProj_eq_mul_transpose,
        smlnFactor_def, smlnPsi_def]
    · rw [smlnAlg1PartialModeProj_of_le _ _ _ _ _ (le_refl 3), tucker3Perm_three,
        tucker3ProjFamily_two]
      rfl
  rw [hproj]
  exact permuteModes_symm_multilinearContract_comp tucker3Perm
    (tucker3ProjFamily A Y₁ Y₂ Y₄ X) A

/-- **Subsection 6.1 skip-mode Algorithm 1 bridge** (`accepted_paper.tex` line 439, Algorithm 1
lines 277, 291): applying `smlnAlg1PartialTuckerPermuted` with `p = tucker3Perm = Equiv.swap 2 3`
(`(1, 2, 4, 3)` in 1-based indexing) and `j = 3` under economy QR and full column rank on
compressed steps `k.1 < 3` yields:
1. the mode-`2` (color) factor matrix equals the `n₃ × n₃` identity matrix cast along
   `partialRankOut_apply_of_le`;
2. the evaluated Tucker3 tensor equals `(permuteModes ℝ tucker3Perm).symm` applied to the
   multilinear contraction of `smlnAlg1PartialModeProj` onto `permuteModes ℝ tucker3Perm A`;
3. whenever `Y_p` matches `tucker3YFamily Y₁ Y₂ Y₄` and `X_p` matches a total family `X` along
   `tucker3ColIdxEquiv`, the evaluated Tucker3 tensor equals
   `multilinearContract (tucker3ProjFamily A Y₁ Y₂ Y₄ X) A`. -/
theorem tucker3_alg1_partial_eq {n₁ n₂ n₃ n₄ r₁ r₂ r₄ s₁ s₂ s₄ : ℕ}
    (A : ((k : Fin 4) → Fin (![n₁, n₂, n₃, n₄] k)) → ℝ)
    (X_p : (k : Fin 4) → k.1 < 3 →
      Matrix (SMLNSketchColIdx (![n₁, n₂, n₃, n₄] ∘ tucker3Perm)
        (partialSketchDim ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] tucker3Perm 3) k)
        (Fin (![r₁, r₂, n₃, r₄] (tucker3Perm k))) ℝ)
    (Y_p : (k : Fin 4) → k.1 < 3 →
      Matrix (Fin (![n₁, n₂, n₃, n₄] (tucker3Perm k)))
        (Fin (![s₁, s₂, n₃, s₄] (tucker3Perm k))) ℝ)
    (Q_p : (k : Fin 4) → k.1 < 3 →
      Matrix (Fin (![s₁, s₂, n₃, s₄] (tucker3Perm k)))
        (Fin (![r₁, r₂, n₃, r₄] (tucker3Perm k))) ℝ)
    (R_p : (k : Fin 4) → k.1 < 3 →
      Matrix (Fin (![r₁, r₂, n₃, r₄] (tucker3Perm k)))
        (Fin (![r₁, r₂, n₃, r₄] (tucker3Perm k))) ℝ)
    (hQR : ∀ (k : Fin 4) (hk : k.1 < 3),
      smlnAlg1PartialPsi (r := ![r₁, r₂, n₃, r₄]) (s := ![s₁, s₂, n₃, s₄])
        tucker3Perm 3 A X_p Y_p k hk = Q_p k hk * R_p k hk)
    (hQ : ∀ (k : Fin 4) (hk : k.1 < 3), (Q_p k hk).IsOrthonormalCols)
    (hfull : ∀ (k : Fin 4) (hk : k.1 < 3),
      Function.Injective (smlnAlg1PartialPsi (r := ![r₁, r₂, n₃, r₄]) (s := ![s₁, s₂, n₃, s₄])
        tucker3Perm 3 A X_p Y_p k hk).mulVec) :
    (smlnAlg1PartialTuckerPermuted (r := ![r₁, r₂, n₃, r₄]) (s := ![s₁, s₂, n₃, s₄])
        tucker3Perm 3 (by decide) A X_p Y_p Q_p R_p).factors 2 =
      (1 : Matrix (Fin n₃) (Fin n₃) ℝ).submatrix id
        (Fin.cast (partialRankOut_apply_of_le ![n₁, n₂, n₃, n₄] ![r₁, r₂, n₃, r₄]
          tucker3Perm (m := 2) (by decide))) ∧
    (smlnAlg1PartialTuckerPermuted (r := ![r₁, r₂, n₃, r₄]) (s := ![s₁, s₂, n₃, s₄])
        tucker3Perm 3 (by decide) A X_p Y_p Q_p R_p).eval =
      (permuteModes ℝ tucker3Perm).symm
        (multilinearContract
          (smlnAlg1PartialModeProj (r := ![r₁, r₂, n₃, r₄]) (s := ![s₁, s₂, n₃, s₄])
            tucker3Perm 3 A X_p Y_p)
          (permuteModes ℝ tucker3Perm A)) ∧
    (∀ (Y₁ : Matrix (Fin n₁) (Fin s₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin s₂) ℝ)
       (Y₄ : Matrix (Fin n₄) (Fin s₄) ℝ)
       (X : (k : Fin 4) →
         Matrix (SMLNSketchColIdx ![n₁, n₂, n₃, n₄] ![s₁, s₂, n₃, s₄] k)
           (Fin (![r₁, r₂, n₃, r₄] k)) ℝ),
       (∀ (k : Fin 4) (hk : k.1 < 3), Y_p k hk = tucker3YFamily Y₁ Y₂ Y₄ (tucker3Perm k)) →
       (∀ (k : Fin 4) (hk : k.1 < 3),
         X_p k hk = (X (tucker3Perm k)).submatrix
           (tucker3ColIdxEquiv n₁ n₂ n₃ n₄ s₁ s₂ s₄ hk) id) →
       (smlnAlg1PartialTuckerPermuted (r := ![r₁, r₂, n₃, r₄]) (s := ![s₁, s₂, n₃, s₄])
           tucker3Perm 3 (by decide) A X_p Y_p Q_p R_p).eval =
         multilinearContract (tucker3ProjFamily A Y₁ Y₂ Y₄ X) A) := by
  have heval := smlnAlg1PartialTuckerPermuted_eval_eq (r := ![r₁, r₂, n₃, r₄])
    (s := ![s₁, s₂, n₃, s₄]) tucker3Perm 3 (by decide) A X_p Y_p Q_p R_p hQR hQ hfull
  refine ⟨?_, heval, ?_⟩
  · exact smlnAlg1PartialTuckerPermuted_factors_of_le (r := ![r₁, r₂, n₃, r₄])
      (s := ![s₁, s₂, n₃, s₄]) tucker3Perm 3 (by decide) A X_p Y_p Q_p R_p (m := 2) (by decide)
  · intro Y₁ Y₂ Y₄ X hY hX
    exact heval.trans (tucker3_alg1_partialModeProj_eval_eq A X_p Y_p Y₁ Y₂ Y₄ X hY hX)

end Tucker3SkipMode

end Papers.arxiv_2407_03849
