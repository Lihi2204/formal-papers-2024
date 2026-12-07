module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12066.LoopMonodromy

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Counterexample to Literal Edge Action in Eq. (6) (`main.tex:222`)

Formalizes the counterexample demonstrating why `edgeTensorAction` applies `(Φ e)ᵀ.mulVecLin`
(so that `⟨j, e| ϕ_e |i, e⟩ = (Φ e)_{i, j}`) rather than `(Φ e).mulVecLin`: with the literal
non-transposed action `webTraceLiteralEq3`, an `SL_3(ℤ)` connection on the 6-cycle
`cycleRibbonGraph 3` yields `tr(Aᵀ Bᵀ Cᵀ) = 3` while `tr(mon(loop)) = tr(A B C) = 4`, so
`splitWebTraceLiteralEq3` (`±24`) disagrees in magnitude with `m₀.factorialProd * tr(⋀^1 mon(loop))`
(`±32`).

## Main declarations

- `Papers.arxiv_2408_12066.edgeTensorActionLiteralEq3`
- `Papers.arxiv_2408_12066.webTraceLiteralEq3`,
  `Papers.arxiv_2408_12066.splitWebTraceLiteralEq3`
- `Papers.arxiv_2408_12066.sl3CounterexampleConnection`
- `Papers.arxiv_2408_12066.splitWebTraceLiteralEq3_ne_unit_mul_factorialProd_mul_trace`
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv Module TauCeti
open scoped BigOperators ExteriorAlgebra Matrix

universe u v

section TransposeCounterexample

section GenericLiteral

variable {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} {R : Type v} [CommRing R]

/-- Edge tensor action using `(Φ e).mulVecLin` directly without transposition (literal Eq. (6)). -/
noncomputable def edgeTensorActionLiteralEq3 (Φ : GraphConnection Γ N R) :
    WebTensorSpace Γ N R →ₗ[R] WebTensorSpace Γ N R :=
  PiTensorProduct.map fun e ↦ (Φ e).mulVecLin

/-- Web trace evaluated with `edgeTensorActionLiteralEq3` (literal Eq. (6), `main.tex:222`). -/
noncomputable def webTraceLiteralEq3 (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) (Φ : GraphConnection Γ N R) : R :=
  globalBra hW cil (edgeTensorActionLiteralEq3 Φ (globalKet hB cil))

theorem webTraceLiteralEq3_def (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) (Φ : GraphConnection Γ N R) :
    webTraceLiteralEq3 hB hW cil Φ =
      globalBra hW cil (edgeTensorActionLiteralEq3 Φ (globalKet hB cil)) := by rfl

/-- Evaluating `webTraceLiteralEq3` on `Φ` equals `webTrace` on `e ↦ (Φ e)ᵀ`. -/
theorem webTraceLiteralEq3_eq_webTrace_transpose (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) (Φ : GraphConnection Γ N R) :
    webTraceLiteralEq3 hB hW cil Φ = webTrace hB hW cil (fun e ↦ (Φ e)ᵀ) := by
  rw [webTraceLiteralEq3_def, webTrace_def, edgeTensorAction_def, edgeTensorActionLiteralEq3]
  exact congrArg (globalBra hW cil) (congrArg (fun f ↦ PiTensorProduct.map f (globalKet hB cil))
    (funext fun e ↦ by simp))

/-- Split-web trace evaluated with literal Eq. (6). -/
noncomputable def splitWebTraceLiteralEq3 (m : Multiweb Γ N) (hN : 0 < N) (cil : Ciliation Γ)
    (Φ : GraphConnection Γ N R) : R :=
  webTraceLiteralEq3 (m.splitWeb_blackDegree cil hN) (m.splitWeb_whiteDegree cil hN)
    (m.splitCiliation cil hN) (m.splitConnection cil hN Φ)

theorem splitWebTraceLiteralEq3_def (m : Multiweb Γ N) (hN : 0 < N) (cil : Ciliation Γ)
    (Φ : GraphConnection Γ N R) :
    splitWebTraceLiteralEq3 m hN cil Φ =
      webTraceLiteralEq3 (m.splitWeb_blackDegree cil hN) (m.splitWeb_whiteDegree cil hN)
        (m.splitCiliation cil hN) (m.splitConnection cil hN Φ) := by rfl

end GenericLiteral

private def sl3MatA : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
private def sl3MatB : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]]
private def sl3MatC : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]]

private def glTr (g : Matrix.GeneralLinearGroup (Fin 3) ℤ) :
    Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  ⟨g.1ᵀ, (g⁻¹).1ᵀ, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩

/-- Explicit `SL_3(ℤ)` connection on `cycleRibbonGraph 3` witnessing `tr(A B C) = 4` vs
`tr(Aᵀ Bᵀ Cᵀ) = 3`. -/
def sl3CounterexampleConnection : GLConnection (cycleRibbonGraph 3 (by decide)) 3 ℤ :=
  Sum.elim
    ![⟨sl3MatA, Matrix.of ![![1, -1, 0], ![0, 1, 0], ![0, 0, 1]], by decide, by decide⟩,
      ⟨sl3MatB, Matrix.of ![![1, 0, 0], ![0, 1, -1], ![0, 0, 1]], by decide, by decide⟩,
      ⟨sl3MatC, Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 1]], by decide, by decide⟩]
    (fun _ ↦ 1)

private def sl3CounterexampleConnectionTr : GLConnection (cycleRibbonGraph 3 (by decide)) 3 ℤ :=
  fun e ↦ glTr (sl3CounterexampleConnection e)

/-- Every edge matrix of `sl3CounterexampleConnection` has determinant `1`. -/
theorem sl3CounterexampleConnection_det (e : (cycleRibbonGraph 3 (by decide)).E) :
    (sl3CounterexampleConnection e).1.det = 1 := by
  dsimp only [sl3CounterexampleConnection]
  rcases e with r | r
  · fin_cases r <;> decide
  · exact Matrix.det_one

/-- **Counterexample to literal Eq. (6) (`main.tex:222`)**: on `cycleRibbonGraph 3` (`N = 3, k = 1`)
with `sl3CounterexampleConnection ∈ SL_3(ℤ)`, `splitWebTraceLiteralEq3` evaluates to `±24` whereas
`m₀.factorialProd * tr(⋀^1 mon(loop)) = ±32`, so no sign `u : ℤˣ` reconciles literal Eq. (6) with
Eq. (11) / Eq. (15). -/
theorem splitWebTraceLiteralEq3_ne_unit_mul_factorialProd_mul_trace :
    let L := cycleLoop 3 (by decide)
    let cil := cycleCiliation 3 (by decide)
    let m₀ := L.loopMultiweb (cycleLoop_isSpanningSimple 3 (by decide)) (by decide : 1 ≤ 3)
    ∀ u : ℤˣ,
      splitWebTraceLiteralEq3 m₀ (by decide) cil sl3CounterexampleConnection.toGraphConnection ≠
        (u : ℤ) * (m₀.factorialProd : ℤ) *
          LinearMap.trace ℤ (⋀[ℤ]^1 (EdgeSpace 3 ℤ))
            (exteriorPower.map 1 (sl3CounterexampleConnection.monodromyMatrix L).mulVecLin) := by
  intro L cil m₀ u
  have htr_1 : ∀ M : Matrix (Fin 3) (Fin 3) ℤ,
      LinearMap.trace ℤ (⋀[ℤ]^1 (EdgeSpace 3 ℤ)) (exteriorPower.map 1 M.mulVecLin) = M.trace := by
    intro M
    rw [LinearMap.trace_eq_matrix_trace ℤ ((Pi.basisFun ℤ (Fin 3)).exteriorPower 1), Matrix.trace]
    simp_rw [Matrix.diag_apply, ← det_submatrix_eq_toMatrix_exteriorPower]
    let e1 : Fin 3 ≃ Set.powersetCard (Fin 3) 1 :=
      ⟨fun i ↦ ⟨{i}, Finset.card_singleton i⟩, fun s ↦ s.1.orderEmbOfFin s.2 0,
       fun i ↦ Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ 0),
       fun s ↦ Subtype.ext <| Finset.eq_of_subset_of_card_le
         (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact Finset.orderEmbOfFin_mem _ _ 0)
         (by rw [s.2, Finset.card_singleton])⟩
    rw [← Equiv.sum_comp e1, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.det_unique, Matrix.submatrix_apply, Matrix.diag_apply, Fin.default_eq_zero,
      show (e1 i).1.orderEmbOfFin (e1 i).2 0 = i from e1.left_inv i]
  have hmon_3 : ∀ Φ : GLConnection (cycleRibbonGraph 3 (by decide)) 3 ℤ,
      (∀ r, (Φ (Sum.inr r)).1 = 1) →
      Φ.monodromyMatrix L =
        (Φ (Sum.inl 0)).1 * (Φ (Sum.inl 1)).1 * (Φ (Sum.inl 2)).1 := fun Φ h1 ↦ by
    have hb : ∀ r, Φ (Sum.inr r) = 1 := fun r ↦ Units.ext (h1 r)
    rw [GLConnection.monodromyMatrix_def, GLConnection.monodromy_def]
    dsimp only [L]
    simp [List.ofFn_succ, hb, mul_assoc]
  have htr_mon : LinearMap.trace ℤ (⋀[ℤ]^1 (EdgeSpace 3 ℤ))
      (exteriorPower.map 1 (sl3CounterexampleConnection.monodromyMatrix L).mulVecLin) = 4 := by
    rw [htr_1, hmon_3 _ (fun _ ↦ rfl)]; dsimp [sl3CounterexampleConnection]; decide
  have htr_tr : LinearMap.trace ℤ (⋀[ℤ]^1 (EdgeSpace 3 ℤ))
      (exteriorPower.map 1 (sl3CounterexampleConnectionTr.monodromyMatrix L).mulVecLin) = 3 := by
    rw [htr_1, hmon_3 _ (fun _ ↦ Matrix.transpose_one)]
    dsimp [sl3CounterexampleConnectionTr, glTr, sl3CounterexampleConnection]; decide
  have hfac : m₀.factorialProd = 8 := by
    rw [m₀.factorialProd_def]
    change (∏ e : Fin 3 ⊕ Fin 3, (m₀.mult e).factorial) = 8
    rw [Fintype.prod_sum_type]
    have hf : ∀ r : Fin 3, m₀.mult (Sum.inl r) = 1 :=
      L.loopMultiweb_mult_forward (cycleLoop_isSpanningSimple 3 (by decide)) (by decide : 1 ≤ 3)
    have hb : ∀ r : Fin 3, m₀.mult (Sum.inr r) = 2 :=
      L.loopMultiweb_mult_backward (cycleLoop_isSpanningSimple 3 (by decide)) (by decide : 1 ≤ 3)
    simp_rw [hf, hb]; decide
  have hlit : splitWebTraceLiteralEq3 m₀ (by decide) cil
      sl3CounterexampleConnection.toGraphConnection =
      (L.loopSign cil 3 1 (by decide) : ℤ) * 24 := by
    rw [splitWebTraceLiteralEq3_def, webTraceLiteralEq3_eq_webTrace_transpose]
    have hconn : (fun p : (m₀.splitWeb cil (by decide)).E ↦
          (m₀.splitConnection cil (by decide) sl3CounterexampleConnection.toGraphConnection p)ᵀ) =
        m₀.splitConnection cil (by decide) sl3CounterexampleConnectionTr.toGraphConnection :=
      funext fun p ↦ by simp [sl3CounterexampleConnectionTr, glTr]
    rw [hconn, ← splitWebTrace_def, splitWebTrace_eq_factorialProd_mul_blowupMultiwebTrace,
      blowupMultiwebTrace_loopMultiweb_slN L (cycleLoop_isSpanningSimple 3 (by decide))
        (by decide : 1 ≤ 3) cil sl3CounterexampleConnectionTr
        (fun _ ↦ by
          dsimp [sl3CounterexampleConnectionTr, glTr, sl3CounterexampleConnection, L]
          rw [Matrix.transpose_one, Matrix.det_one]),
      hfac, htr_tr]; change (8 : ℤ) * ((L.loopSign cil 3 1 (by decide) : ℤ) * 3) = _; ring
  rw [hlit, hfac, htr_mon]
  rcases Int.units_eq_one_or (L.loopSign cil 3 1 (by decide)) with hs | hs <;>
    rcases Int.units_eq_one_or u with hu | hu <;> rw [hs, hu] <;> decide

end TransposeCounterexample

end Papers.arxiv_2408_12066
end
