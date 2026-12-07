module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing and hyperbolicity for linear delay difference equations", arXiv:2401.10767v2,
   https://arxiv.org/abs/2401.10767v1, DOI: https://doi.org/10.1017/prm.2024.124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10767.VolterraDefs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Variation of Constants, Formal Adjoint Duality, and Perron Necessity

Variation-of-constants representation (`\eqref{vcf}`), formal adjoint operator `T^♯`
(`\eqref{tsharpdef}`), bounded duality bilinear form `⟨·, ·⟩` (`\eqref{boudbil}`, `\eqref{dual}`),
the Perron-type property for forced Volterra equations (`Claim \ref{fc}`), and necessity of
hyperbolicity (`(i) ⇒ (ii)` of `Theorem \ref{mainresult2}`) in Section 3 of Backes, Dragičević,
and Pituk (`arXiv:2401.10767`).

## Main declarations

* `Papers.«arxiv-2401.10767».volterra_variation_of_constants`: phase-space variation-of-constants
  formula `\eqref{vcf}`.
* `Papers.«arxiv-2401.10767».adjointVolterraOp`: formal adjoint operator `T^♯` on
  `AdjointPhaseSpace d γt` (`\eqref{tsharpdef}`).
* `Papers.«arxiv-2401.10767».volterraDuality`, `Papers.«arxiv-2401.10767».volterraDuality_bounded`,
  `Papers.«arxiv-2401.10767».volterraDuality_adjoint`: bounded bilinear pairing (`\eqref{boudbil}`)
  and duality relation `⟨T^♯ ψ, φ⟩ = ⟨ψ, T φ⟩` (`\eqref{dual}`).
* `Papers.«arxiv-2401.10767».volterra_perron_exists`: `Claim \ref{fc}`.
* `Papers.«arxiv-2401.10767».not_det_charMatrix_eq_zero_of_isVolterraShadowable`: necessity
  `(i) ⇒ (ii)` of `Theorem \ref{mainresult2}`.

## Source correspondence

* `main.tex` (Section 3, `\label{veid}`):
  - Eq. `\eqref{tsharpdef}`: `adjointVolterraOp`.
  - Eq. `\eqref{boudbil}`, `\eqref{dual}`: `volterraDuality`, `volterraDuality_bounded`,
    `volterraDuality_adjoint`.
  - Eq. `\eqref{nvde}`, `\eqref{vcf}`: `volterra_variation_of_constants`.
  - Claim `\ref{fc}`: `volterra_perron_exists`.
  - Proof of `Theorem \ref{mainresult2}`, `(i) ⇒ (ii)`:
    `not_det_charMatrix_eq_zero_of_isVolterraShadowable`.
-/

public section

open Filter Set BoundedContinuousFunction
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2401_10767

section VariationOfConstants

variable {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ)
  (hA : HasExponentialKernelDecay A γ)

private lemma volterraHistory_zero (x : ℤ → VolterraVec d) (k : ℕ) :
    volterraHistory x 0 k = x (-(k : ℤ)) := by
  rw [volterraHistory_def]
  congr 1
  push_cast
  ring

private lemma volterraHistory_succ_zero (x : ℤ → VolterraVec d) (n : ℕ) :
    volterraHistory x (n + 1) 0 = x ((n : ℤ) + 1) := by
  rw [volterraHistory_def]
  congr 1

private lemma volterraHistory_succ_succ (x : ℤ → VolterraVec d) (n k : ℕ) :
    volterraHistory x (n + 1) (k + 1) = volterraHistory x n k := by
  rw [volterraHistory_def, volterraHistory_def]
  congr 1
  push_cast
  ring

private lemma volterraState_step (x : ℤ → VolterraVec d)
    (hxn : ∀ n : ℕ,
      BddAbove (Set.range fun k : ℕ => ‖volterraHistory x n k‖ * Real.exp (-γ * (k : ℝ))))
    (p : ℕ → VolterraVec d)
    (hx_eq : ∀ n : ℕ, x ((n : ℤ) + 1) =
      volterraFunctional A γ hA (VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n)) + p n)
    (n : ℕ) :
    VolterraPhaseSpace.ofSeq γ (volterraHistory x (n + 1)) (hxn (n + 1)) =
      volterraOp A γ hA (VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n)) +
        volterraGamma d γ (p n) := by
  apply VolterraPhaseSpace.ext_evalNeg γ
  intro k
  cases k with
  | zero =>
    rw [VolterraPhaseSpace.evalNeg_ofSeq, VolterraPhaseSpace.evalNeg_add,
      volterraOp_evalNeg_zero, volterraGamma_evalNeg_zero, volterraHistory_succ_zero, hx_eq]
  | succ k =>
    rw [VolterraPhaseSpace.evalNeg_ofSeq, VolterraPhaseSpace.evalNeg_add,
      volterraOp_evalNeg_succ, volterraGamma_evalNeg_succ, add_zero,
      VolterraPhaseSpace.evalNeg_ofSeq, volterraHistory_succ_succ]

/-- Variation of constants formula in `ℬ_γ`: if `x : ℤ → ℂ^d` has initial history
`x(-k) = φ(-k)` and satisfies `x(n + 1) = L(x_n) + p(n)` for all `n ≥ 0`, then
`x_n = T^n φ + ∑_{j=0}^{n-1} T^{n-1-j} Γ p(j)`. -/
theorem volterra_variation_of_constants (φ : VolterraPhaseSpace d γ) (x : ℤ → VolterraVec d)
    (hxn : ∀ n : ℕ,
      BddAbove (Set.range fun k : ℕ => ‖volterraHistory x n k‖ * Real.exp (-γ * (k : ℝ))))
    (p : ℕ → VolterraVec d)
    (hx0 : ∀ k : ℕ, x (-(k : ℤ)) = VolterraPhaseSpace.evalNeg γ φ k)
    (hx_eq : ∀ n : ℕ, x ((n : ℤ) + 1) =
      volterraFunctional A γ hA (VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n)) + p n)
    (n : ℕ) :
    VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n) =
      (volterraOp A γ hA ^ n) φ +
        ∑ j ∈ Finset.range n, (volterraOp A γ hA ^ (n - 1 - j)) (volterraGamma d γ (p j)) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Finset.range_zero,
      Finset.sum_empty, add_zero]
    apply VolterraPhaseSpace.ext_evalNeg γ
    intro k
    rw [VolterraPhaseSpace.evalNeg_ofSeq, volterraHistory_zero, hx0]
  | succ n ih =>
    rw [volterraState_step A γ hA x hxn p hx_eq n, ih, map_add, map_sum,
      ← mul_apply_eq_comp, ← pow_succ', Finset.sum_range_succ]
    have hsum : ∑ j ∈ Finset.range n,
        (volterraOp A γ hA) ((volterraOp A γ hA ^ (n - 1 - j)) (volterraGamma d γ (p j))) =
        ∑ j ∈ Finset.range n,
          (volterraOp A γ hA ^ (n + 1 - 1 - j)) (volterraGamma d γ (p j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      have hexp : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      rw [hexp, pow_succ', mul_apply_eq_comp]
    have hlast : n + 1 - 1 - n = 0 := by omega
    rw [hsum, hlast, pow_zero, one_apply_eq_self, add_assoc]

/-- Recursive phase-space trajectory `n ↦ x_n ∈ ℬ_γ` for `x(n + 1) = L(x_n) + p(n)` with
initial state `x_0 = φ`. -/
noncomputable def volterraNonhomState (φ : VolterraPhaseSpace d γ) (p : ℕ → VolterraVec d) :
    ℕ → VolterraPhaseSpace d γ
  | 0 => φ
  | n + 1 =>
    volterraOp A γ hA (volterraNonhomState φ p n) + volterraGamma d γ (p n)

private noncomputable def volterraNonhomSol (φ : VolterraPhaseSpace d γ)
    (p : ℕ → VolterraVec d) : ℤ → VolterraVec d
  | Int.ofNat n => VolterraPhaseSpace.evalNeg γ (volterraNonhomState A γ hA φ p n) 0
  | Int.negSucc k => VolterraPhaseSpace.evalNeg γ φ (k + 1)

private lemma volterraNonhomSol_neg (φ : VolterraPhaseSpace d γ) (p : ℕ → VolterraVec d)
    (k : ℕ) :
    volterraNonhomSol A γ hA φ p (-(k : ℤ)) = VolterraPhaseSpace.evalNeg γ φ k := by
  cases k with
  | zero => rfl
  | succ k => rfl

private lemma volterraNonhomState_evalNeg (φ : VolterraPhaseSpace d γ) (p : ℕ → VolterraVec d) :
    ∀ n k : ℕ,
      VolterraPhaseSpace.evalNeg γ (volterraNonhomState A γ hA φ p n) k =
        volterraHistory (volterraNonhomSol A γ hA φ p) n k
  | 0, k => by
    rw [volterraHistory_zero, volterraNonhomSol_neg]
    rfl
  | n + 1, 0 => by
    rw [volterraHistory_succ_zero]
    rfl
  | n + 1, k + 1 => by
    rw [volterraHistory_succ_succ, ← volterraNonhomState_evalNeg φ p n k]
    simp [volterraNonhomState]

/-- Existence of a global sequence `x : ℤ → ℂ^d` solving `x(n + 1) = L(x_n) + p(n)` with initial
history `x(-k) = φ(-k)` and history segments `x_n = volterraNonhomState A γ hA φ p n`. -/
theorem exists_volterraNonhomSol (φ : VolterraPhaseSpace d γ) (p : ℕ → VolterraVec d) :
    ∃ (x : ℤ → VolterraVec d)
      (hxn : ∀ n : ℕ,
        BddAbove (Set.range fun k : ℕ => ‖volterraHistory x n k‖ * Real.exp (-γ * (k : ℝ)))),
      (∀ k : ℕ, x (-(k : ℤ)) = VolterraPhaseSpace.evalNeg γ φ k) ∧
      (∀ n : ℕ,
        VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n) =
          volterraNonhomState A γ hA φ p n) ∧
      (∀ n : ℕ, x ((n : ℤ) + 1) =
        volterraFunctional A γ hA (VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n)) +
          p n) := by
  let x := volterraNonhomSol A γ hA φ p
  have hxn : ∀ n : ℕ,
      BddAbove (Set.range fun k : ℕ => ‖volterraHistory x n k‖ * Real.exp (-γ * (k : ℝ))) := by
    intro n
    refine ⟨‖volterraNonhomState A γ hA φ p n‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only [x]
    rw [← volterraNonhomState_evalNeg A γ hA φ p n k, VolterraPhaseSpace.norm_evalNeg_mul_exp_eq]
    exact BoundedContinuousFunction.norm_coe_le_norm _ k
  have hofSeq : ∀ n : ℕ,
      VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n) =
        volterraNonhomState A γ hA φ p n := by
    intro n
    apply VolterraPhaseSpace.ext_evalNeg γ
    intro k
    rw [VolterraPhaseSpace.evalNeg_ofSeq, volterraNonhomState_evalNeg]
  refine ⟨x, hxn, volterraNonhomSol_neg A γ hA φ p, hofSeq, fun n => ?_⟩
  rw [hofSeq n, ← volterraHistory_succ_zero x n, ← volterraNonhomState_evalNeg A γ hA φ p (n + 1) 0,
    volterraNonhomState, VolterraPhaseSpace.evalNeg_add,
    volterraOp_evalNeg_zero, volterraGamma_evalNeg_zero]

end VariationOfConstants

section AdjointAndDuality

private lemma norm_toEuclideanLin_conjTranspose_evalPos_le {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ γt : ℝ) (hγt : 0 < γt ∧ γt < γ)
    (ψ : AdjointPhaseSpace d γt) (j : ℕ) :
    ‖Matrix.toEuclideanLin (A j)ᴴ (AdjointPhaseSpace.evalPos γt ψ j)‖ ≤
      (matOpNorm (A j) * Real.exp (γ * (j : ℝ))) * ‖ψ‖ := by
  have hexp : Real.exp (γt * (j : ℝ)) ≤ Real.exp (γ * (j : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hγt.2.le (Nat.cast_nonneg j))
  calc ‖Matrix.toEuclideanLin (A j)ᴴ (AdjointPhaseSpace.evalPos γt ψ j)‖
      ≤ matOpNorm (A j)ᴴ * ‖AdjointPhaseSpace.evalPos γt ψ j‖ :=
        norm_toEuclideanLin_apply_le _ _
    _ = matOpNorm (A j) * ‖AdjointPhaseSpace.evalPos γt ψ j‖ := by
        rw [matOpNorm_conjTranspose]
    _ ≤ matOpNorm (A j) * (‖ψ‖ * Real.exp (γt * (j : ℝ))) :=
        mul_le_mul_of_nonneg_left (AdjointPhaseSpace.norm_evalPos_le γt ψ j) (matOpNorm_nonneg _)
    _ ≤ matOpNorm (A j) * (‖ψ‖ * Real.exp (γ * (j : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp (norm_nonneg ψ)) (matOpNorm_nonneg _)
    _ = (matOpNorm (A j) * Real.exp (γ * (j : ℝ))) * ‖ψ‖ := by ring

private lemma summable_toEuclideanLin_conjTranspose_evalPos {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ γt : ℝ) (hA : HasExponentialKernelDecay A γ)
    (hγt : 0 < γt ∧ γt < γ) (ψ : AdjointPhaseSpace d γt) :
    Summable (fun j : ℕ =>
      Matrix.toEuclideanLin (A j)ᴴ (AdjointPhaseSpace.evalPos γt ψ j)) :=
  Summable.of_norm_bounded (hA.summable.mul_right ‖ψ‖)
    (norm_toEuclideanLin_conjTranspose_evalPos_le A γ γt hγt ψ)

/-- Formal adjoint solution operator `T^♯ : ℬ_{γ̃}^♯ →L[ℂ] ℬ_{γ̃}^♯`. -/
noncomputable def adjointVolterraOp {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ γt : ℝ)
    (hA : HasExponentialKernelDecay A γ) (hγt : 0 < γt ∧ γt < γ) :
    AdjointPhaseSpace d γt →L[ℂ] AdjointPhaseSpace d γt :=
  LinearMap.mkContinuous
    { toFun := fun ψ => mkDiscreteBounded
        (fun ζ : ℕ => match ζ with
          | 0 => ∑' j : ℕ, Matrix.toEuclideanLin (A j)ᴴ (AdjointPhaseSpace.evalPos γt ψ j)
          | ζ + 1 => Real.exp (-γt) • ψ ζ)
        (max ‖∑' j : ℕ, Matrix.toEuclideanLin (A j)ᴴ (AdjointPhaseSpace.evalPos γt ψ j)‖
          (Real.exp (-γt) * ‖ψ‖))
        (fun ζ => by
          cases ζ with
          | zero => exact le_max_left _ _
          | succ ζ =>
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact (mul_le_mul_of_nonneg_left
              (BoundedContinuousFunction.norm_coe_le_norm ψ ζ)
              (Real.exp_nonneg _)).trans (le_max_right _ _))
      map_add' := fun ψ₁ ψ₂ => by
        ext ζ : 1
        cases ζ with
        | zero =>
          simp only [FunLike.coe_add, Pi.add_apply, mkDiscreteBounded_apply,
            AdjointPhaseSpace.evalPos_add, map_add]
          exact (summable_toEuclideanLin_conjTranspose_evalPos A γ γt hA hγt ψ₁).tsum_add
            (summable_toEuclideanLin_conjTranspose_evalPos A γ γt hA hγt ψ₂)
        | succ ζ =>
          simp [smul_add]
      map_smul' := fun c ψ => by
        ext ζ : 1
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, mkDiscreteBounded_apply]
        cases ζ with
        | zero =>
          have hpt : (fun j : ℕ =>
              Matrix.toEuclideanLin (A j)ᴴ (AdjointPhaseSpace.evalPos γt (c • ψ) j)) =
              (fun j : ℕ =>
                c • Matrix.toEuclideanLin (A j)ᴴ (AdjointPhaseSpace.evalPos γt ψ j)) := by
            ext j : 1
            rw [AdjointPhaseSpace.evalPos_smul, map_smul]
          rw [hpt]
          exact (summable_toEuclideanLin_conjTranspose_evalPos A γ γt hA hγt ψ).tsum_const_smul c
        | succ ζ =>
          change (Real.exp (-γt) : ℂ) • (c • ψ ζ) = c • ((Real.exp (-γt) : ℂ) • ψ ζ)
          rw [smul_smul, mul_comm, ← smul_smul] }
    (max (∑' j : ℕ, matOpNorm (A j) * Real.exp (γ * (j : ℝ))) (Real.exp (-γt)))
    (fun ψ => by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro ζ
      cases ζ with
      | zero =>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, mkDiscreteBounded_apply]
        have hs := summable_toEuclideanLin_conjTranspose_evalPos A γ γt hA hγt ψ
        calc ‖∑' j : ℕ, Matrix.toEuclideanLin (A j)ᴴ (AdjointPhaseSpace.evalPos γt ψ j)‖
            ≤ ∑' j : ℕ, ‖Matrix.toEuclideanLin (A j)ᴴ (AdjointPhaseSpace.evalPos γt ψ j)‖ :=
              norm_tsum_le_tsum_norm hs.norm
          _ ≤ ∑' j : ℕ, (matOpNorm (A j) * Real.exp (γ * (j : ℝ))) * ‖ψ‖ :=
              Summable.tsum_le_tsum
                (norm_toEuclideanLin_conjTranspose_evalPos_le A γ γt hγt ψ)
                hs.norm (hA.summable.mul_right ‖ψ‖)
          _ = (∑' j : ℕ, matOpNorm (A j) * Real.exp (γ * (j : ℝ))) * ‖ψ‖ := tsum_mul_right
          _ ≤ max (∑' j : ℕ, matOpNorm (A j) * Real.exp (γ * (j : ℝ))) (Real.exp (-γt)) * ‖ψ‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg ψ)
      | succ ζ =>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, mkDiscreteBounded_apply]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        calc Real.exp (-γt) * ‖ψ ζ‖
            ≤ Real.exp (-γt) * ‖ψ‖ :=
              mul_le_mul_of_nonneg_left
                (BoundedContinuousFunction.norm_coe_le_norm ψ ζ) (Real.exp_nonneg _)
          _ ≤ max (∑' j : ℕ, matOpNorm (A j) * Real.exp (γ * (j : ℝ))) (Real.exp (-γt)) * ‖ψ‖ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg ψ))

theorem adjointVolterraOp_evalPos_zero {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ γt : ℝ)
    (hA : HasExponentialKernelDecay A γ) (hγt : 0 < γt ∧ γt < γ)
    (ψ : AdjointPhaseSpace d γt) :
    AdjointPhaseSpace.evalPos γt (adjointVolterraOp A γ γt hA hγt ψ) 0 =
      ∑' j : ℕ, Matrix.toEuclideanLin (A j)ᴴ (AdjointPhaseSpace.evalPos γt ψ j) := by
  simp [AdjointPhaseSpace.evalPos_def, adjointVolterraOp]

@[simp]
theorem adjointVolterraOp_evalPos_succ {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ γt : ℝ)
    (hA : HasExponentialKernelDecay A γ) (hγt : 0 < γt ∧ γt < γ)
    (ψ : AdjointPhaseSpace d γt) (ζ : ℕ) :
    AdjointPhaseSpace.evalPos γt (adjointVolterraOp A γ γt hA hγt ψ) (ζ + 1) =
      AdjointPhaseSpace.evalPos γt ψ ζ := by
  simp only [AdjointPhaseSpace.evalPos_def, adjointVolterraOp,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, mkDiscreteBounded_apply]
  change (Real.exp (γt * ((ζ + 1 : ℕ) : ℝ)) : ℂ) •
      ((Real.exp (-γt) : ℂ) • ψ ζ) =
    (Real.exp (γt * (ζ : ℝ)) : ℂ) • ψ ζ
  rw [smul_smul]
  congr 1
  exact_mod_cast (by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring : Real.exp (γt * ((ζ + 1 : ℕ) : ℝ)) * Real.exp (-γt) = Real.exp (γt * (ζ : ℝ)))

/-- Duality pairing `⟨ψ, φ⟩` between `ℬ_{γ̃}^♯` and `ℬ_γ`. -/
noncomputable def volterraDuality {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ γt : ℝ)
    (_hA : HasExponentialKernelDecay A γ) (_hγt : 0 < γt ∧ γt < γ)
    (ψ : AdjointPhaseSpace d γt) (φ : VolterraPhaseSpace d γ) : ℂ :=
  ⟪AdjointPhaseSpace.evalPos γt ψ 0, VolterraPhaseSpace.evalNeg γ φ 0⟫_ℂ +
    ∑' j : ℕ, ∑ ζ ∈ Finset.range (j + 1),
      ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
        Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))⟫_ℂ

private noncomputable def dualityGeomConst (γ γt : ℝ) : ℝ :=
  ∑' ζ : ℕ, (Real.exp (-(γ - γt))) ^ (ζ + 1)

private lemma summable_dualityGeomConst (γ γt : ℝ) (hγt : 0 < γt ∧ γt < γ) :
    Summable (fun ζ : ℕ => (Real.exp (-(γ - γt))) ^ (ζ + 1)) := by
  have hlt : Real.exp (-(γ - γt)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hγt.2])
  simpa only [pow_succ'] using
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hlt).mul_left (Real.exp (-(γ - γt)))

private lemma dualityGeomConst_nonneg (γ γt : ℝ) : 0 ≤ dualityGeomConst γ γt :=
  tsum_nonneg fun _ => pow_nonneg (Real.exp_nonneg _) _

private lemma norm_volterraDuality_inner_le {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (γ γt : ℝ) (ψ : AdjointPhaseSpace d γt) (φ : VolterraPhaseSpace d γ)
    (j ζ : ℕ) (hζ : ζ ≤ j) :
    ‖⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
        Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))⟫_ℂ‖ ≤
      (‖ψ‖ * ‖φ‖ * Real.exp γ) * (matOpNorm (A (j + 1)) * Real.exp (γ * ((j + 1 : ℕ) : ℝ))) *
        (Real.exp (-(γ - γt))) ^ (ζ + 1) := by
  have hexp : Real.exp (γt * ((ζ + 1 : ℕ) : ℝ)) * Real.exp (γ * ((j + 1 - ζ : ℕ) : ℝ)) =
      Real.exp γ * Real.exp (γ * ((j + 1 : ℕ) : ℝ)) * (Real.exp (-(γ - γt))) ^ (ζ + 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsub : ((j + 1 - ζ : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) - ((ζ + 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsub]
    ring
  calc ‖⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
          Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))⟫_ℂ‖
      ≤ ‖AdjointPhaseSpace.evalPos γt ψ (ζ + 1)‖ *
          ‖Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))‖ :=
        norm_inner_le_norm _ _
    _ ≤ (‖ψ‖ * Real.exp (γt * ((ζ + 1 : ℕ) : ℝ))) *
          (matOpNorm (A (j + 1)) * (‖φ‖ * Real.exp (γ * ((j + 1 - ζ : ℕ) : ℝ)))) :=
        mul_le_mul (AdjointPhaseSpace.norm_evalPos_le γt ψ (ζ + 1))
          ((norm_toEuclideanLin_apply_le _ _).trans
            (mul_le_mul_of_nonneg_left (VolterraPhaseSpace.norm_evalNeg_le γ φ (j + 1 - ζ))
              (matOpNorm_nonneg _)))
          (norm_nonneg _) (by positivity)
    _ = ‖ψ‖ * ‖φ‖ * matOpNorm (A (j + 1)) *
          (Real.exp (γt * ((ζ + 1 : ℕ) : ℝ)) * Real.exp (γ * ((j + 1 - ζ : ℕ) : ℝ))) := by ring
    _ = (‖ψ‖ * ‖φ‖ * Real.exp γ) * (matOpNorm (A (j + 1)) * Real.exp (γ * ((j + 1 : ℕ) : ℝ))) *
          (Real.exp (-(γ - γt))) ^ (ζ + 1) := by
        rw [hexp]
        ring

private lemma norm_volterraDuality_term_le {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (γ γt : ℝ) (hγt : 0 < γt ∧ γt < γ) (ψ : AdjointPhaseSpace d γt)
    (φ : VolterraPhaseSpace d γ) (j : ℕ) :
    ‖∑ ζ ∈ Finset.range (j + 1),
        ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
          Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))⟫_ℂ‖ ≤
      (‖ψ‖ * ‖φ‖ * Real.exp γ * dualityGeomConst γ γt) *
        (matOpNorm (A (j + 1)) * Real.exp (γ * ((j + 1 : ℕ) : ℝ))) := by
  have hgeom : ∑ ζ ∈ Finset.range (j + 1), (Real.exp (-(γ - γt))) ^ (ζ + 1) ≤
      dualityGeomConst γ γt :=
    (summable_dualityGeomConst γ γt hγt).sum_le_tsum (Finset.range (j + 1))
      (fun _ _ => pow_nonneg (Real.exp_nonneg _) _)
  calc ‖∑ ζ ∈ Finset.range (j + 1),
          ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
            Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))⟫_ℂ‖
      ≤ ∑ ζ ∈ Finset.range (j + 1),
          ‖⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
            Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))⟫_ℂ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ζ ∈ Finset.range (j + 1),
          (‖ψ‖ * ‖φ‖ * Real.exp γ) *
            (matOpNorm (A (j + 1)) * Real.exp (γ * ((j + 1 : ℕ) : ℝ))) *
              (Real.exp (-(γ - γt))) ^ (ζ + 1) := by
        refine Finset.sum_le_sum fun ζ hζ => ?_
        exact norm_volterraDuality_inner_le A γ γt ψ φ j ζ
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hζ))
    _ = (‖ψ‖ * ‖φ‖ * Real.exp γ) *
          (matOpNorm (A (j + 1)) * Real.exp (γ * ((j + 1 : ℕ) : ℝ))) *
            ∑ ζ ∈ Finset.range (j + 1), (Real.exp (-(γ - γt))) ^ (ζ + 1) := by
        rw [← Finset.mul_sum]
    _ ≤ (‖ψ‖ * ‖φ‖ * Real.exp γ) *
          (matOpNorm (A (j + 1)) * Real.exp (γ * ((j + 1 : ℕ) : ℝ))) *
            dualityGeomConst γ γt :=
        mul_le_mul_of_nonneg_left hgeom (by positivity [matOpNorm_nonneg (A (j + 1))])
    _ = (‖ψ‖ * ‖φ‖ * Real.exp γ * dualityGeomConst γ γt) *
          (matOpNorm (A (j + 1)) * Real.exp (γ * ((j + 1 : ℕ) : ℝ))) := by ring

private lemma summable_volterraDuality_term {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (γ γt : ℝ) (hA : HasExponentialKernelDecay A γ) (hγt : 0 < γt ∧ γt < γ)
    (ψ : AdjointPhaseSpace d γt) (φ : VolterraPhaseSpace d γ) :
    Summable (fun j : ℕ => ∑ ζ ∈ Finset.range (j + 1),
      ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
        Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))⟫_ℂ) := by
  have hshift : Summable (fun j : ℕ =>
      matOpNorm (A (j + 1)) * Real.exp (γ * ((j + 1 : ℕ) : ℝ))) :=
    (summable_nat_add_iff 1).mpr hA.summable
  exact Summable.of_norm_bounded
    (hshift.mul_left (‖ψ‖ * ‖φ‖ * Real.exp γ * dualityGeomConst γ γt))
    (norm_volterraDuality_term_le A γ γt hγt ψ φ)

/-- Boundedness of the duality bilinear form `⟨·, ·⟩` on `ℬ_{γ̃}^♯ × ℬ_γ`. -/
theorem volterraDuality_bounded {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ γt : ℝ)
    (hA : HasExponentialKernelDecay A γ) (hγt : 0 < γt ∧ γt < γ) :
    ∃ K > 0, ∀ (ψ : AdjointPhaseSpace d γt) (φ : VolterraPhaseSpace d γ),
      ‖volterraDuality A γ γt hA hγt ψ φ‖ ≤ K * ‖ψ‖ * ‖φ‖ := by
  have hshift : Summable (fun j : ℕ =>
      matOpNorm (A (j + 1)) * Real.exp (γ * ((j + 1 : ℕ) : ℝ))) :=
    (summable_nat_add_iff 1).mpr hA.summable
  let S : ℝ := ∑' j : ℕ, matOpNorm (A (j + 1)) * Real.exp (γ * ((j + 1 : ℕ) : ℝ))
  have hS : 0 ≤ S := tsum_nonneg fun j => mul_nonneg (matOpNorm_nonneg _) (Real.exp_nonneg _)
  let K : ℝ := 1 + Real.exp γ * dualityGeomConst γ γt * S
  have hK : 0 < K := by
    have : 0 ≤ Real.exp γ * dualityGeomConst γ γt * S :=
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (dualityGeomConst_nonneg γ γt)) hS
    linarith
  refine ⟨K, hK, fun ψ φ => ?_⟩
  have h0 : ‖⟪AdjointPhaseSpace.evalPos γt ψ 0, VolterraPhaseSpace.evalNeg γ φ 0⟫_ℂ‖ ≤
      ‖ψ‖ * ‖φ‖ := by
    calc ‖⟪AdjointPhaseSpace.evalPos γt ψ 0, VolterraPhaseSpace.evalNeg γ φ 0⟫_ℂ‖
        ≤ ‖AdjointPhaseSpace.evalPos γt ψ 0‖ * ‖VolterraPhaseSpace.evalNeg γ φ 0‖ :=
          norm_inner_le_norm _ _
      _ ≤ (‖ψ‖ * Real.exp (γt * (0 : ℕ))) * (‖φ‖ * Real.exp (γ * (0 : ℕ))) :=
          mul_le_mul (AdjointPhaseSpace.norm_evalPos_le γt ψ 0)
            (VolterraPhaseSpace.norm_evalNeg_le γ φ 0) (norm_nonneg _) (by positivity)
      _ = ‖ψ‖ * ‖φ‖ := by simp
  have hs := summable_volterraDuality_term A γ γt hA hγt ψ φ
  have htail : ‖∑' j : ℕ, ∑ ζ ∈ Finset.range (j + 1),
        ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
          Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))⟫_ℂ‖ ≤
      (‖ψ‖ * ‖φ‖ * Real.exp γ * dualityGeomConst γ γt) * S := by
    calc ‖∑' j : ℕ, ∑ ζ ∈ Finset.range (j + 1),
            ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
              Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))⟫_ℂ‖
        ≤ ∑' j : ℕ, ‖∑ ζ ∈ Finset.range (j + 1),
            ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
              Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))⟫_ℂ‖ :=
          norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' j : ℕ, (‖ψ‖ * ‖φ‖ * Real.exp γ * dualityGeomConst γ γt) *
            (matOpNorm (A (j + 1)) * Real.exp (γ * ((j + 1 : ℕ) : ℝ))) :=
          Summable.tsum_le_tsum (norm_volterraDuality_term_le A γ γt hγt ψ φ) hs.norm
            (hshift.mul_left _)
      _ = (‖ψ‖ * ‖φ‖ * Real.exp γ * dualityGeomConst γ γt) * S := tsum_mul_left
  calc ‖volterraDuality A γ γt hA hγt ψ φ‖
      ≤ ‖⟪AdjointPhaseSpace.evalPos γt ψ 0, VolterraPhaseSpace.evalNeg γ φ 0⟫_ℂ‖ +
          ‖∑' j : ℕ, ∑ ζ ∈ Finset.range (j + 1),
            ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
              Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))⟫_ℂ‖ :=
        norm_add_le _ _
    _ ≤ ‖ψ‖ * ‖φ‖ + (‖ψ‖ * ‖φ‖ * Real.exp γ * dualityGeomConst γ γt) * S :=
        add_le_add h0 htail
    _ = K * ‖ψ‖ * ‖φ‖ := by
        dsimp only [K]
        ring

private lemma volterraDuality_add_right {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ γt : ℝ)
    (hA : HasExponentialKernelDecay A γ) (hγt : 0 < γt ∧ γt < γ)
    (ψ : AdjointPhaseSpace d γt) (φ₁ φ₂ : VolterraPhaseSpace d γ) :
    volterraDuality A γ γt hA hγt ψ (φ₁ + φ₂) =
      volterraDuality A γ γt hA hγt ψ φ₁ + volterraDuality A γ γt hA hγt ψ φ₂ := by
  have hs1 := summable_volterraDuality_term A γ γt hA hγt ψ φ₁
  have hs2 := summable_volterraDuality_term A γ γt hA hγt ψ φ₂
  have hpt : (fun j : ℕ => ∑ ζ ∈ Finset.range (j + 1),
      ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
        Matrix.toEuclideanLin (A (j + 1))
          (VolterraPhaseSpace.evalNeg γ (φ₁ + φ₂) (j + 1 - ζ))⟫_ℂ) =
      (fun j : ℕ =>
        (∑ ζ ∈ Finset.range (j + 1),
          ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
            Matrix.toEuclideanLin (A (j + 1))
              (VolterraPhaseSpace.evalNeg γ φ₁ (j + 1 - ζ))⟫_ℂ) +
        (∑ ζ ∈ Finset.range (j + 1),
          ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
            Matrix.toEuclideanLin (A (j + 1))
              (VolterraPhaseSpace.evalNeg γ φ₂ (j + 1 - ζ))⟫_ℂ)) := by
    ext j : 1
    simp only [VolterraPhaseSpace.evalNeg_add, map_add, inner_add_right, Finset.sum_add_distrib]
  rw [volterraDuality, volterraDuality, volterraDuality, VolterraPhaseSpace.evalNeg_add,
    inner_add_right, hpt, hs1.tsum_add hs2]
  ring

private lemma volterraDuality_smul_left {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ γt : ℝ)
    (hA : HasExponentialKernelDecay A γ) (hγt : 0 < γt ∧ γt < γ)
    (c : ℂ) (ψ : AdjointPhaseSpace d γt) (φ : VolterraPhaseSpace d γ) :
    volterraDuality A γ γt hA hγt (c • ψ) φ =
      star c * volterraDuality A γ γt hA hγt ψ φ := by
  have hs := summable_volterraDuality_term A γ γt hA hγt ψ φ
  have hpt : (fun j : ℕ => ∑ ζ ∈ Finset.range (j + 1),
      ⟪AdjointPhaseSpace.evalPos γt (c • ψ) (ζ + 1),
        Matrix.toEuclideanLin (A (j + 1))
          (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))⟫_ℂ) =
      (fun j : ℕ => star c * ∑ ζ ∈ Finset.range (j + 1),
        ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
          Matrix.toEuclideanLin (A (j + 1))
            (VolterraPhaseSpace.evalNeg γ φ (j + 1 - ζ))⟫_ℂ) := by
    ext j : 1
    simp only [AdjointPhaseSpace.evalPos_smul, inner_smul_left, Finset.mul_sum, ← RCLike.star_def]
  rw [volterraDuality, volterraDuality, AdjointPhaseSpace.evalPos_smul, inner_smul_left,
    ← RCLike.star_def, hpt, hs.tsum_mul_left]
  ring

private lemma volterraDuality_volterraGamma {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (γ γt : ℝ) (hA : HasExponentialKernelDecay A γ) (hγt : 0 < γt ∧ γt < γ)
    (ψ : AdjointPhaseSpace d γt) (x : VolterraVec d) :
    volterraDuality A γ γt hA hγt ψ (volterraGamma d γ x) =
      ⟪AdjointPhaseSpace.evalPos γt ψ 0, x⟫_ℂ := by
  have hzero : (fun j : ℕ => ∑ ζ ∈ Finset.range (j + 1),
      ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
        Matrix.toEuclideanLin (A (j + 1))
          (VolterraPhaseSpace.evalNeg γ (volterraGamma d γ x) (j + 1 - ζ))⟫_ℂ) =
      fun _ => 0 := by
    ext j : 1
    refine Finset.sum_eq_zero fun ζ hζ => ?_
    have hle : ζ ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hζ)
    have hsucc : j + 1 - ζ = (j - ζ) + 1 := by omega
    rw [hsucc, volterraGamma_evalNeg_succ, map_zero, inner_zero_right]
  rw [volterraDuality, hzero, tsum_zero, add_zero, volterraGamma_evalNeg_zero]

/-- Duality relation `⟨T^♯ ψ, φ⟩ = ⟨ψ, T φ⟩` between the Volterra operator and its formal
adjoint. -/
theorem volterraDuality_adjoint {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ γt : ℝ)
    (hA : HasExponentialKernelDecay A γ) (hγt : 0 < γt ∧ γt < γ)
    (ψ : AdjointPhaseSpace d γt) (φ : VolterraPhaseSpace d γ) :
    volterraDuality A γ γt hA hγt (adjointVolterraOp A γ γt hA hγt ψ) φ =
      volterraDuality A γ γt hA hγt ψ (volterraOp A γ hA φ) := by
  have hsumL_vec := summable_toEuclideanLin_conjTranspose_evalPos A γ γt hA hγt ψ
  let innerL : VolterraVec d →L[ℝ] ℂ :=
    (Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).comp
      ((innerSL ℂ (VolterraPhaseSpace.evalNeg γ φ 0)).restrictScalars ℝ)
  have hinnerL_apply : ∀ v : VolterraVec d,
      innerL v = ⟪v, VolterraPhaseSpace.evalNeg γ φ 0⟫_ℂ := fun v => by
    simp [innerL, inner_conj_symm]
  have hsumL_inner : Summable (fun j : ℕ =>
      ⟪AdjointPhaseSpace.evalPos γt ψ j,
        Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ 0)⟫_ℂ) := by
    have hmap := innerL.summable hsumL_vec
    refine hmap.congr fun j => ?_
    rw [hinnerL_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hsumR_vec : Summable (fun j : ℕ =>
      Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)) := by
    refine Summable.of_norm_bounded (hA.summable.mul_left ‖φ‖) fun j => ?_
    calc ‖Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)‖
        ≤ matOpNorm (A j) * ‖VolterraPhaseSpace.evalNeg γ φ j‖ := norm_toEuclideanLin_apply_le _ _
      _ ≤ matOpNorm (A j) * (‖φ‖ * Real.exp (γ * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left (VolterraPhaseSpace.norm_evalNeg_le γ φ j)
            (matOpNorm_nonneg _)
      _ = ‖φ‖ * (matOpNorm (A j) * Real.exp (γ * (j : ℝ))) := by ring
  have hsumR_inner : Summable (fun j : ℕ =>
      ⟪AdjointPhaseSpace.evalPos γt ψ 0,
        Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)⟫_ℂ) :=
    (innerSL ℂ (AdjointPhaseSpace.evalPos γt ψ 0)).summable hsumR_vec
  have hL0 : ⟪AdjointPhaseSpace.evalPos γt (adjointVolterraOp A γ γt hA hγt ψ) 0,
      VolterraPhaseSpace.evalNeg γ φ 0⟫_ℂ =
      ⟪AdjointPhaseSpace.evalPos γt ψ 0,
        Matrix.toEuclideanLin (A 0) (VolterraPhaseSpace.evalNeg γ φ 0)⟫_ℂ +
      ∑' j : ℕ, ⟪AdjointPhaseSpace.evalPos γt ψ (j + 1),
        Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ 0)⟫_ℂ := by
    rw [adjointVolterraOp_evalPos_zero, ← hinnerL_apply, innerL.map_tsum hsumL_vec]
    simp_rw [hinnerL_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
    exact hsumL_inner.tsum_eq_zero_add
  have hR0 : ⟪AdjointPhaseSpace.evalPos γt ψ 0,
      VolterraPhaseSpace.evalNeg γ (volterraOp A γ hA φ) 0⟫_ℂ =
      ⟪AdjointPhaseSpace.evalPos γt ψ 0,
        Matrix.toEuclideanLin (A 0) (VolterraPhaseSpace.evalNeg γ φ 0)⟫_ℂ +
      ∑' j : ℕ, ⟪AdjointPhaseSpace.evalPos γt ψ 0,
        Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1))⟫_ℂ := by
    have htsumR := (innerSL ℂ (AdjointPhaseSpace.evalPos γt ψ 0)).map_tsum hsumR_vec
    change ⟪AdjointPhaseSpace.evalPos γt ψ 0,
        ∑' j : ℕ, Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)⟫_ℂ =
      ∑' j : ℕ, ⟪AdjointPhaseSpace.evalPos γt ψ 0,
        Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)⟫_ℂ at htsumR
    rw [volterraOp_evalNeg_zero, volterraFunctional_apply, htsumR]
    exact hsumR_inner.tsum_eq_zero_add
  have hsumL1 : Summable (fun j : ℕ =>
      ⟪AdjointPhaseSpace.evalPos γt ψ (j + 1),
        Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ 0)⟫_ℂ) :=
    (summable_nat_add_iff 1).mpr hsumL_inner
  have hsumL2 := summable_volterraDuality_term A γ γt hA hγt (adjointVolterraOp A γ γt hA hγt ψ) φ
  have hsumR1 : Summable (fun j : ℕ =>
      ⟪AdjointPhaseSpace.evalPos γt ψ 0,
        Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1))⟫_ℂ) :=
    (summable_nat_add_iff 1).mpr hsumR_inner
  have hsumR2 := summable_volterraDuality_term A γ γt hA hγt ψ (volterraOp A γ hA φ)
  rw [volterraDuality, volterraDuality, hL0, hR0, add_assoc, add_assoc,
    ← hsumL1.tsum_add hsumL2, ← hsumR1.tsum_add hsumR2]
  congr 1
  refine tsum_congr fun j => ?_
  have hshiftR : ∑ ζ ∈ Finset.range (j + 1),
      ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
        Matrix.toEuclideanLin (A (j + 1))
          (VolterraPhaseSpace.evalNeg γ (volterraOp A γ hA φ) (j + 1 - ζ))⟫_ℂ =
      (∑ ζ ∈ Finset.range j,
        ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
          Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j - ζ))⟫_ℂ) +
      ⟪AdjointPhaseSpace.evalPos γt ψ (j + 1),
        Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ 0)⟫_ℂ := by
    rw [Finset.sum_range_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ζ hζ => ?_) ?_
    · have hle : ζ ≤ j := le_of_lt (Finset.mem_range.mp hζ)
      have hs : j + 1 - ζ = (j - ζ) + 1 := by omega
      rw [hs, volterraOp_evalNeg_succ]
    · have hs : j + 1 - j = 1 := by omega
      rw [hs, volterraOp_evalNeg_succ]
  rw [hshiftR]
  simp only [adjointVolterraOp_evalPos_succ, Finset.sum_range_succ', Nat.sub_zero]
  have hreidx : ∑ x ∈ Finset.range j,
      ⟪AdjointPhaseSpace.evalPos γt ψ (x + 1),
        Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j + 1 - (x + 1)))⟫_ℂ =
      ∑ ζ ∈ Finset.range j,
        ⟪AdjointPhaseSpace.evalPos γt ψ (ζ + 1),
          Matrix.toEuclideanLin (A (j + 1)) (VolterraPhaseSpace.evalNeg γ φ (j - ζ))⟫_ℂ :=
    Finset.sum_congr rfl fun ζ _ => by
      have hs : j + 1 - (ζ + 1) = j - ζ := by omega
      rw [hs]
  rw [hreidx]
  ring

end AdjointAndDuality

section PerronAndNecessity

variable {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ)
  (hA : HasExponentialKernelDecay A γ)

/-- Perron-type property: if the linear Volterra equation is shadowable on `ℤ⁺₀`, then for every
bounded forcing `p : ℕ → ℂ^d`, there exists a solution `x` of `x(n + 1) = L(x_n) + p(n)` whose
history segments `x_n` are uniformly bounded in `ℬ_γ`. -/
theorem volterra_perron_exists (hshad : IsVolterraShadowable A γ hA)
    (p : ℕ → VolterraVec d) (hp : BddAbove (Set.range fun n => ‖p n‖)) :
    ∃ (φ : VolterraPhaseSpace d γ) (x : ℤ → VolterraVec d)
      (hxn : ∀ n : ℕ,
        BddAbove (Set.range fun k : ℕ => ‖volterraHistory x n k‖ * Real.exp (-γ * (k : ℝ)))),
      (∀ k : ℕ, x (-(k : ℤ)) = VolterraPhaseSpace.evalNeg γ φ k) ∧
      (∀ n : ℕ, x ((n : ℤ) + 1) =
        volterraFunctional A γ hA (VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n)) +
          p n) ∧
      BddAbove (Set.range fun n : ℕ =>
        ‖VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n)‖) := by
  let M : ℝ := max (sSup (Set.range fun n => ‖p n‖)) 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hp_le : ∀ n : ℕ, ‖p n‖ ≤ M := fun n => (le_csSup hp ⟨n, rfl⟩).trans (le_max_left _ _)
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hMpos
  · have hp0 : ∀ n : ℕ, p n = 0 := fun n => norm_le_zero_iff.mp (hM0 ▸ hp_le n)
    have hxn0 : ∀ n : ℕ,
        BddAbove (Set.range fun k : ℕ =>
          ‖volterraHistory (fun _ : ℤ => (0 : VolterraVec d)) n k‖ * Real.exp (-γ * (k : ℝ))) :=
      fun _ => ⟨0, by rintro _ ⟨k, rfl⟩; simp [volterraHistory_def]⟩
    have hof0 : ∀ n : ℕ,
        VolterraPhaseSpace.ofSeq γ
          (volterraHistory (fun _ : ℤ => (0 : VolterraVec d)) n) (hxn0 n) = 0 := by
      intro n
      apply VolterraPhaseSpace.ext_evalNeg γ
      intro k
      simp [volterraHistory_def]
    refine ⟨0, fun _ => 0, hxn0, fun k => by simp, fun n => ?_, ⟨0, ?_⟩⟩
    · simp [hof0 n, hp0 n]
    · rintro _ ⟨n, rfl⟩
      simp [hof0 n]
  · obtain ⟨δ, hδpos, hδ⟩ := isVolterraShadowable_iff.mp hshad 1 zero_lt_one
    let pScaled : ℕ → VolterraVec d := fun n => ((δ / M : ℝ) : ℂ) • p n
    obtain ⟨y, hyn, hy0, _, hy_eq⟩ := exists_volterraNonhomSol A γ hA 0 pScaled
    have hy_pseudo : ∀ n : ℕ,
        ‖y ((n : ℤ) + 1) -
          volterraFunctional A γ hA (VolterraPhaseSpace.ofSeq γ (volterraHistory y n) (hyn n))‖ ≤
          δ := by
      intro n
      rw [hy_eq n, add_sub_cancel_left]
      dsimp only [pScaled]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hδpos.le hM_nonneg)]
      calc (δ / M) * ‖p n‖ ≤ (δ / M) * M := mul_le_mul_of_nonneg_left (hp_le n) (by positivity)
        _ = δ := div_mul_cancel₀ δ hMpos.ne'
    obtain ⟨φt, xt, hxtn, hxt0, hxt_eq, hxt_close⟩ := hδ y hyn hy_pseudo
    let c : ℂ := ((M / δ : ℝ) : ℂ)
    let φ : VolterraPhaseSpace d γ := (-c) • φt
    let x : ℤ → VolterraVec d := fun m => c • (y m - xt m)
    have hhist : ∀ n k : ℕ,
        volterraHistory x n k = c • (volterraHistory y n k - volterraHistory xt n k) := by
      intro n k
      simp [volterraHistory_def, x]
    have hxn : ∀ n : ℕ,
        BddAbove (Set.range fun k : ℕ => ‖volterraHistory x n k‖ * Real.exp (-γ * (k : ℝ))) := by
      intro n
      let y_n := VolterraPhaseSpace.ofSeq γ (volterraHistory y n) (hyn n)
      let xt_n := VolterraPhaseSpace.ofSeq γ (volterraHistory xt n) (hxtn n)
      refine ⟨‖c‖ * ‖y_n - xt_n‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [hhist n k, norm_smul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
      have heval : volterraHistory y n k - volterraHistory xt n k =
          VolterraPhaseSpace.evalNeg γ (y_n - xt_n) k := by
        simp [y_n, xt_n]
      rw [heval, VolterraPhaseSpace.norm_evalNeg_mul_exp_eq]
      exact BoundedContinuousFunction.norm_coe_le_norm _ k
    have hofSeq : ∀ n : ℕ,
        VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n) =
          c • (VolterraPhaseSpace.ofSeq γ (volterraHistory y n) (hyn n) -
            VolterraPhaseSpace.ofSeq γ (volterraHistory xt n) (hxtn n)) := by
      intro n
      apply VolterraPhaseSpace.ext_evalNeg γ
      intro k
      simp only [VolterraPhaseSpace.evalNeg_ofSeq, VolterraPhaseSpace.evalNeg_smul,
        VolterraPhaseSpace.evalNeg_sub, hhist n k]
    refine ⟨φ, x, hxn, fun k => ?_, fun n => ?_, ⟨(M / δ) * 1, ?_⟩⟩
    · dsimp only [x, φ]
      rw [hy0 k, hxt0 k, VolterraPhaseSpace.evalNeg_zero_vec, zero_sub,
        VolterraPhaseSpace.evalNeg_smul, smul_neg, neg_smul]
    · rw [hofSeq n, map_smul, map_sub]
      dsimp only [x]
      rw [hy_eq n, hxt_eq n]
      have hscale : c • pScaled n = p n := by
        dsimp only [c, pScaled]
        have hmul : (M / δ) * (δ / M) = 1 := by
          field_simp [hMpos.ne', hδpos.ne']
        rw [smul_smul, ← Complex.ofReal_mul, hmul, Complex.ofReal_one, one_smul]
      let fnY := volterraFunctional A γ hA
        (VolterraPhaseSpace.ofSeq γ (volterraHistory y n) (hyn n))
      let fnX := volterraFunctional A γ hA
        (VolterraPhaseSpace.ofSeq γ (volterraHistory xt n) (hxtn n))
      calc c • ((fnY + pScaled n) - fnX)
          = c • (fnY - fnX) + c • pScaled n := by rw [add_sub_right_comm, smul_add]
        _ = c • (fnY - fnX) + p n := by rw [hscale]
    · rintro _ ⟨n, rfl⟩
      dsimp only
      rw [hofSeq n, norm_smul]
      have hcnorm : ‖c‖ = M / δ := by
        dsimp only [c]
        rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hM_nonneg hδpos.le)]
      rw [hcnorm, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hxt_close n) (div_nonneg hM_nonneg hδpos.le)

private lemma norm_matrix_entry_le_matOpNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) : ‖M i j‖ ≤ matOpNorm M := by
  let ej : VolterraVec d := PiLp.single 2 j (1 : ℂ)
  have hej_norm : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
  have hval : Matrix.toEuclideanLin M ej i = M i j := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, ej, Pi.single_apply]
  calc ‖M i j‖ = ‖Matrix.toEuclideanLin M ej i‖ := by rw [hval]
    _ ≤ ‖Matrix.toEuclideanLin M ej‖ := PiLp.norm_apply_le _ i
    _ ≤ matOpNorm M * ‖ej‖ := norm_toEuclideanLin_apply_le M ej
    _ = matOpNorm M := by rw [hej_norm, mul_one]

private lemma summable_charMatrix_term (hA : HasExponentialKernelDecay A γ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    Summable (fun j : ℕ => z ^ (-(j : ℤ)) • A j) := by
  refine Pi.summable.mpr fun i => Pi.summable.mpr fun k => ?_
  refine Summable.of_norm_bounded hA.summable_matOpNorm fun j => ?_
  change ‖z ^ (-(j : ℤ)) * A j i k‖ ≤ matOpNorm (A j)
  rw [norm_mul, norm_zpow, hz, one_zpow, one_mul]
  exact norm_matrix_entry_le_matOpNorm (A j) i k

private lemma charMatrix_conjTranspose_apply (hA : HasExponentialKernelDecay A γ)
    {z : ℂ} (hz : ‖z‖ = 1) (w : VolterraVec d) :
    Matrix.toEuclideanLin (charMatrix A z)ᴴ w =
      star z • w - ∑' j : ℕ, (z ^ j) • Matrix.toEuclideanLin (A j)ᴴ w := by
  have hz_star : star z * z = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  have hz_pow : ∀ j : ℕ, star (z ^ (-(j : ℤ))) = z ^ j := by
    intro j
    have hinv : (star z)⁻¹ = z := inv_eq_of_mul_eq_one_right hz_star
    rw [zpow_neg, zpow_natCast, star_inv₀, star_pow, ← inv_pow, hinv]
  have hsumM := summable_charMatrix_term A γ hA hz
  have hconj_tsum : (∑' j : ℕ, z ^ (-(j : ℤ)) • A j)ᴴ =
      ∑' j : ℕ, (z ^ j) • (A j)ᴴ := by
    let conjCLM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
      { toFun := Matrix.conjTranspose
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r M => by
          simp only [RingHom.id_apply, Matrix.conjTranspose_smul, star_trivial]
        cont := continuous_pi fun i => continuous_pi fun j =>
          Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j)) }
    have hmap := conjCLM.map_tsum hsumM
    change (∑' j : ℕ, z ^ (-(j : ℤ)) • A j)ᴴ = ∑' j : ℕ, (z ^ (-(j : ℤ)) • A j)ᴴ at hmap
    rw [hmap]
    refine tsum_congr fun j => ?_
    rw [Matrix.conjTranspose_smul, hz_pow j]
  have hlin1 : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℂ) w = w := by
    ext i
    change (∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℂ) i j * w.ofLp j) = w.ofLp i
    simp [Matrix.one_apply]
  rw [charMatrix_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hconj_tsum, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, hlin1]
  congr 1
  let evalLM : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] VolterraVec d :=
    { toFun := fun M => Matrix.toEuclideanLin M w
      map_add' := fun M N => by simp [map_add]
      map_smul' := fun c M => by simp [map_smul] }
  let evalCLM : Matrix (Fin d) (Fin d) ℂ →L[ℂ] VolterraVec d :=
    ⟨evalLM, LinearMap.continuous_of_finiteDimensional evalLM⟩
  have hsumM_conj : Summable (fun j : ℕ => (z ^ j) • (A j)ᴴ) := by
    refine Pi.summable.mpr fun i => Pi.summable.mpr fun k => ?_
    refine Summable.of_norm_bounded hA.summable_matOpNorm fun j => ?_
    change ‖z ^ j * (A j)ᴴ i k‖ ≤ matOpNorm (A j)
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, ← matOpNorm_conjTranspose (A j)]
    exact norm_matrix_entry_le_matOpNorm (A j)ᴴ i k
  simpa [evalCLM, evalLM] using evalCLM.map_tsum hsumM_conj

/-- If the linear Volterra difference equation with infinite delay is shadowable on `ℤ⁺₀`, then
`det Δ(z) ≠ 0` for every `z ∈ ℂ` with `|z| = 1`. -/
theorem not_det_charMatrix_eq_zero_of_isVolterraShadowable
    (hshad : IsVolterraShadowable A γ hA) {z : ℂ} (hz : ‖z‖ = 1) :
    (charMatrix A z).det ≠ 0 := by
  intro hdet
  have hdetH : (charMatrix A z)ᴴ.det = 0 := by
    rw [Matrix.det_conjTranspose, hdet, star_zero]
  obtain ⟨w₀, hw₀_ne, hw₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetH
  let w : VolterraVec d := WithLp.toLp 2 w₀
  have hw_ne : w ≠ 0 := fun hw0 => hw₀_ne (congrArg WithLp.ofLp hw0)
  have hw_ker : Matrix.toEuclideanLin (charMatrix A z)ᴴ w = 0 := by
    ext i
    exact congrFun hw₀_ker i
  have heigen_w : star z • w = ∑' j : ℕ, (z ^ j) • Matrix.toEuclideanLin (A j)ᴴ w := by
    have h0 := hw_ker
    rw [charMatrix_conjTranspose_apply A γ hA hz w, sub_eq_zero] at h0
    exact h0
  let γt : ℝ := γ / 2
  have hγt : 0 < γt ∧ γt < γ := ⟨half_pos hA.pos, half_lt_self hA.pos⟩
  have hψ_bdd : BddAbove (Set.range fun ζ : ℕ => ‖(z ^ ζ) • w‖ * Real.exp (-γt * (ζ : ℝ))) := by
    refine ⟨‖w‖, ?_⟩
    rintro _ ⟨ζ, rfl⟩
    dsimp only
    rw [norm_smul, norm_pow, hz, one_pow, one_mul]
    have hexp : Real.exp (-γt * (ζ : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hγt.1, Nat.cast_nonneg (α := ℝ) ζ])
    nlinarith [norm_nonneg w]
  let ψ : AdjointPhaseSpace d γt := AdjointPhaseSpace.ofSeq γt (fun ζ : ℕ => (z ^ ζ) • w) hψ_bdd
  have hz_star : star z * z = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  have hadj_ψ : adjointVolterraOp A γ γt hA hγt ψ = star z • ψ := by
    apply AdjointPhaseSpace.ext_evalPos γt
    intro ζ
    cases ζ with
    | zero =>
      simp only [adjointVolterraOp_evalPos_zero, AdjointPhaseSpace.evalPos_smul,
        AdjointPhaseSpace.evalPos_ofSeq, ψ, pow_zero, one_smul]
      have hpt : (fun j : ℕ => Matrix.toEuclideanLin (A j)ᴴ ((z ^ j) • w)) =
          (fun j : ℕ => (z ^ j) • Matrix.toEuclideanLin (A j)ᴴ w) := by
        ext j : 1
        rw [map_smul]
      rw [hpt, ← heigen_w]
    | succ ζ =>
      simp only [adjointVolterraOp_evalPos_succ, AdjointPhaseSpace.evalPos_smul,
        AdjointPhaseSpace.evalPos_ofSeq, ψ]
      rw [pow_succ', smul_smul, ← mul_assoc, hz_star, one_mul]
  let p : ℕ → VolterraVec d := fun n => (z ^ (n + 1)) • w
  have hp_bdd : BddAbove (Set.range fun n => ‖p n‖) := by
    refine ⟨‖w‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [p]
    rw [norm_smul, norm_pow, hz, one_pow, one_mul]
  obtain ⟨φ, x, hxn, hx0, hx_eq, hx_bdd⟩ := volterra_perron_exists A γ hA hshad p hp_bdd
  let x_n : ℕ → VolterraPhaseSpace d γ := fun n =>
    VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n)
  let u : ℕ → ℂ := fun n => volterraDuality A γ γt hA hγt ψ (x_n n)
  let c : ℂ := ((‖w‖ ^ 2 : ℝ) : ℂ)
  have hu_step : ∀ n : ℕ, u (n + 1) = z * u n + c * z ^ (n + 1) := by
    intro n
    dsimp only [u, x_n]
    rw [volterraState_step A γ hA x hxn p hx_eq n,
      volterraDuality_add_right A γ γt hA hγt ψ,
      ← volterraDuality_adjoint A γ γt hA hγt ψ,
      hadj_ψ,
      volterraDuality_smul_left A γ γt hA hγt (star z) ψ,
      star_star,
      volterraDuality_volterraGamma A γ γt hA hγt ψ]
    congr 1
    simp only [ψ, AdjointPhaseSpace.evalPos_ofSeq, pow_zero, one_smul, p,
      inner_smul_right, inner_self_eq_norm_sq_to_K, c, Complex.ofReal_pow,
      Complex.coe_algebraMap]
    ring
  have hu_formula : ∀ n : ℕ, u n = z ^ n * (u 0 + c * (n : ℂ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hu_step n, ih, pow_succ', Nat.cast_add, Nat.cast_one]
      ring
  obtain ⟨K, hKpos, hK⟩ := volterraDuality_bounded A γ γt hA hγt
  let M : ℝ := max (sSup (Set.range fun n : ℕ => ‖x_n n‖)) 0
  have hx_le : ∀ n : ℕ, ‖x_n n‖ ≤ M := fun n => (le_csSup hx_bdd ⟨n, rfl⟩).trans (le_max_left _ _)
  have hu_bdd : ∀ n : ℕ, ‖u n‖ ≤ K * ‖ψ‖ * M := by
    intro n
    exact (hK ψ (x_n n)).trans
      (mul_le_mul_of_nonneg_left (hx_le n) (mul_nonneg hKpos.le (norm_nonneg ψ)))
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  obtain ⟨N, hN⟩ := exists_nat_gt ((K * ‖ψ‖ * M + ‖u 0‖) / ‖w‖ ^ 2)
  have hN_mul : K * ‖ψ‖ * M + ‖u 0‖ < ‖w‖ ^ 2 * (N : ℝ) :=
    (div_lt_iff₀' hw_sq_pos).mp hN
  have hlower : ‖w‖ ^ 2 * (N : ℝ) - ‖u 0‖ ≤ ‖u N‖ := by
    have hnormN : ‖u N‖ = ‖u 0 + c * (N : ℂ)‖ := by
      rw [hu_formula N, norm_mul, norm_pow, hz, one_pow, one_mul]
    have hcnorm : ‖c * (N : ℂ)‖ = ‖w‖ ^ 2 * (N : ℝ) := by
      dsimp only [c]
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg N)]
    rw [hnormN, ← hcnorm]
    have htri := norm_sub_norm_le (c * (N : ℂ)) (-u 0)
    simpa [sub_neg_eq_add, add_comm] using htri
  linarith [hu_bdd N]

end PerronAndNecessity

end Papers.arxiv_2401_10767
