module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.Defs

import PaperLib.Analysis.AnalyticOMinimality.CellDecomposition
import PaperLib.Analysis.AnalyticOMinimality.WilkieExponential

/-!
# Unconditional O-Minimality of `ℝ_exp` via Wilkie's Theorem

This module bridges `langExp` / `realExpStructure` from `Papers.arxiv_2410_13053.Defs` to
`Real.expOMinimalStructure` from `PaperLib.Analysis.AnalyticOMinimality.WilkieExponential` and
`Real.OMinimalStructure.exists_uniform_connectedComponent_bound` from
`PaperLib.Analysis.AnalyticOMinimality.CellDecomposition`, establishing unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that `ℝ_exp` is an o-minimal
expansion of `ℝ_0`.

## Main results

* `Papers.arxiv_2410_13053.isOMinimalExpansion_realExp`: unconditional witness that
  `realExpStructure` is an o-minimal expansion of `realORStructure` along `LHom.sumInl`.
-/

namespace Papers.arxiv_2410_13053

open FirstOrder FirstOrder.Language Set
open scoped Topology

public section

private theorem isTermFun_of_langExpTerm (n k : ℕ)
    (t : langExp.Term (((Set.univ : Set ℝ) ⊕ Fin n) ⊕ Fin k)) :
    FirstOrder.Language.IsTermFun Real.expFunctionFamily fun z : Fin (n + k) → ℝ ↦
      @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
        (Sum.elim (Sum.elim (↑) (fun i ↦ z (Fin.castAdd k i)))
          (fun j ↦ z (Fin.natAdd n j))) t := by
  induction t with
  | var v =>
    rcases v with (r | i) | j
    · simpa [realizeTermExp_var] using
        (FirstOrder.Language.IsTermFun.const (F := Real.expFunctionFamily) (n := n + k) r.1)
    · simpa [realizeTermExp_var] using
        (FirstOrder.Language.IsTermFun.proj (F := Real.expFunctionFamily) (Fin.castAdd k i))
    · simpa [realizeTermExp_var] using
        (FirstOrder.Language.IsTermFun.proj (F := Real.expFunctionFamily) (Fin.natAdd n j))
  | func f ts ih =>
    rcases f with (rf | orf) | ef
    · cases rf with
      | zero =>
        simpa [realizeTermExp_zero] using
          (FirstOrder.Language.IsTermFun.const (F := Real.expFunctionFamily) (n := n + k) 0)
      | one =>
        simpa [realizeTermExp_one] using
          (FirstOrder.Language.IsTermFun.const (F := Real.expFunctionFamily) (n := n + k) 1)
      | neg =>
        have h0 := ih 0
        have hneg : FirstOrder.Language.IsTermFun Real.expFunctionFamily fun z : Fin (n + k) → ℝ ↦
            (-1 : ℝ) * @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) (fun i ↦ z (Fin.castAdd k i)))
                (fun j ↦ z (Fin.natAdd n j))) (ts 0) :=
          (FirstOrder.Language.IsTermFun.const (F := Real.expFunctionFamily) (-1)).mul h0
        have heq : (fun z : Fin (n + k) → ℝ ↦
            @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) (fun i ↦ z (Fin.castAdd k i)))
                (fun j ↦ z (Fin.natAdd n j)))
              (Term.func (Sum.inl (Sum.inl FirstOrder.Ring.negFunc)) ts)) =
            (fun z : Fin (n + k) → ℝ ↦
              (-1 : ℝ) * @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) (fun i ↦ z (Fin.castAdd k i)))
                  (fun j ↦ z (Fin.natAdd n j))) (ts 0)) := by
          ext z; simp [realizeTermExp_neg]
        simpa [heq] using hneg
      | add =>
        simpa [realizeTermExp_add] using (ih 0).add (ih 1)
      | mul =>
        simpa [realizeTermExp_mul] using (ih 0).mul (ih 1)
    · exact Empty.elim orf
    · cases ef with
      | exp =>
        have h0 := ih 0
        have hexp := FirstOrder.Language.IsTermFun.apply Real.expUnaryFun
          Real.expUnaryFun_mem_expFunctionFamily (fun _ : Fin 1 ↦ _) (fun _ ↦ h0)
        simpa [realizeTermExp_exp, Real.expUnaryFun_apply] using hexp

private theorem isDefinable_expOMinimal_of_isQF {m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : FirstOrder.Language.IsQFDefinableIn Real.expFunctionFamily S) :
    Real.expOMinimalStructure.IsDefinable S := by
  rw [Real.expOMinimalStructure_isDefinable_iff]
  have hqf : (Set.univ : Set ℝ).IsQFDefinable
      (FirstOrder.Language.realExpansion Real.expFunctionFamily) S :=
    (FirstOrder.Language.realExpansion_isQFDefinable_iff_isQFDefinableIn Set.univ).mpr hS
  obtain ⟨φ, _, hφ⟩ := hqf
  exact ⟨φ, hφ⟩

private theorem isDefinable_expOMinimal_of_boundedFormula (n : ℕ) :
    ∀ {k : ℕ} (φ : langExp.BoundedFormula ((Set.univ : Set ℝ) ⊕ Fin n) k),
      Real.expOMinimalStructure.IsDefinable { z : Fin (n + k) → ℝ |
        @FirstOrder.Language.BoundedFormula.Realize langExp ℝ realExpStructure _ _ φ
          (Sum.elim (↑) (fun i ↦ z (Fin.castAdd k i))) (fun j ↦ z (Fin.natAdd n j)) }
  | _, .falsum => by
    simp [BoundedFormula.Realize]
  | k, .equal t₁ t₂ => by
    have hqf := FirstOrder.Language.IsQFDefinableIn.eqLocus
      (isTermFun_of_langExpTerm n k t₁) (isTermFun_of_langExpTerm n k t₂)
    exact (isDefinable_expOMinimal_of_isQF hqf).of_eq (by
      ext z; simp [BoundedFormula.Realize])
  | k, .rel r ts => by
    rcases r with (rr | orr) | er
    · exact Empty.elim rr
    · cases orr with
      | le =>
        have hqf := FirstOrder.Language.IsQFDefinableIn.sublevel
          (isTermFun_of_langExpTerm n k (ts 0)) (isTermFun_of_langExpTerm n k (ts 1))
        exact (isDefinable_expOMinimal_of_isQF hqf).of_eq (by
          ext z
          simp only [Set.mem_ofPred_eq, FirstOrder.Language.basicSublevelSet]
          exact (realizeBoundedExp_rel_le ts
            (Sum.elim (↑) (fun i ↦ z (Fin.castAdd k i)))
            (fun j ↦ z (Fin.natAdd n j))).symm)
    · exact Empty.elim er
  | _, .imp φ₁ φ₂ => by
    have ih₁ := isDefinable_expOMinimal_of_boundedFormula n φ₁
    have ih₂ := isDefinable_expOMinimal_of_boundedFormula n φ₂
    exact (ih₁.compl.union ih₂).of_eq (by
      ext z; simp [BoundedFormula.Realize, imp_iff_not_or])
  | k, .all φ => by
    have ih := isDefinable_expOMinimal_of_boundedFormula n (k := k + 1) φ
    have ih' : Real.expOMinimalStructure.IsDefinable { z : Fin (n + k + 1) → ℝ |
        @FirstOrder.Language.BoundedFormula.Realize langExp ℝ realExpStructure _ _ φ
          (Sum.elim (↑) (fun i ↦ z (Fin.cast (Nat.add_assoc n k 1) (Fin.castAdd (k + 1) i))))
          (fun j ↦ z (Fin.cast (Nat.add_assoc n k 1) (Fin.natAdd n j))) } := by
      have hcoord := ih.preimage_coord (fun j ↦ (finCongr (Nat.add_assoc n k 1).symm) j)
      refine hcoord.of_eq ?_
      ext z; rfl
    have hsnoc_cast : ∀ (w : Fin (n + k) → ℝ) (a : ℝ) (i : Fin n),
        Fin.snoc (α := fun _ ↦ ℝ) w a (Fin.cast (Nat.add_assoc n k 1) (Fin.castAdd (k + 1) i)) =
          w (Fin.castAdd k i) := by
      intro w a i
      have hidx : Fin.cast (Nat.add_assoc n k 1) (Fin.castAdd (k + 1) i) =
          (Fin.castAdd k i).castSucc := by
        apply Fin.ext; simp
      rw [hidx, Fin.snoc_castSucc]
    have hsnoc_nat : ∀ (w : Fin (n + k) → ℝ) (a : ℝ) (j : Fin (k + 1)),
        Fin.snoc (α := fun _ ↦ ℝ) w a (Fin.cast (Nat.add_assoc n k 1) (Fin.natAdd n j)) =
          Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ w (Fin.natAdd n i)) a j := by
      intro w a j
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · have hlast : Fin.cast (Nat.add_assoc n k 1) (Fin.natAdd n (Fin.last k)) =
            Fin.last (n + k) := by
          apply Fin.ext; dsimp
        rw [hlast, Fin.snoc_last, Fin.snoc_last]
      · have hidx : Fin.cast (Nat.add_assoc n k 1) (Fin.natAdd n j₀.castSucc) =
            (Fin.natAdd n j₀).castSucc := by
          apply Fin.ext; simp
        rw [hidx, Fin.snoc_castSucc, Fin.snoc_castSucc]
    refine (ih'.forall_snoc).of_eq ?_
    ext w
    simp only [Set.mem_ofPred_eq, BoundedFormula.realize_all]
    refine forall_congr' fun a ↦ iff_of_eq (congrArg₂ (fun u v ↦
        @FirstOrder.Language.BoundedFormula.Realize langExp ℝ realExpStructure _ _ φ u v)
      ?_ ?_)
    · ext idx; rcases idx with r | i
      · rfl
      · exact hsnoc_cast w a i
    · ext j; exact hsnoc_nat w a j

/-- **Unconditional O-Minimality of `ℝ_exp`**: `realExpStructure` is an o-minimal expansion of
`realORStructure` along `LHom.sumInl` under standard Lean axioms, proved via Wilkie's theorem
(`Real.wilkie_exponential_oMinimal`) and o-minimal cell decomposition in `PaperLib`. -/
theorem isOMinimalExpansion_realExp :
    @IsOMinimalExpansion langExp realExpStructure LHom.sumInl := by
  refine ⟨isExpansionOn_langExp_sumInl, fun d X hX ↦ ?_⟩
  let _ : langExp.Structure ℝ := realExpStructure
  rw [Set.definable_iff_exists_formula_sum] at hX
  obtain ⟨φ, rfl⟩ := hX
  have hdef : Real.expOMinimalStructure.IsDefinable
      { x : Fin d → ℝ | @FirstOrder.Language.Formula.Realize langExp ℝ realExpStructure _ φ
        (Sum.elim (↑) x) } := by
    have hbd := isDefinable_expOMinimal_of_boundedFormula d (k := 0) φ
    refine hbd.of_eq ?_
    ext x
    simp only [Set.mem_ofPred_eq, Formula.Realize]
    refine iff_of_eq (congrArg₂ (fun u v ↦
        @FirstOrder.Language.BoundedFormula.Realize langExp ℝ realExpStructure _ 0 φ u v) ?_ ?_)
    · ext idx; rcases idx with r | i <;> rfl
    · ext j; exact Fin.elim0 j
  let S₀ : Set (Fin d → ℝ) :=
    { x : Fin d → ℝ | @FirstOrder.Language.Formula.Realize langExp ℝ realExpStructure _ φ
      (Sum.elim (↑) x) }
  have hdef0 : Real.expOMinimalStructure.IsDefinable
      { z : Fin (0 + d) → ℝ | z ∘ (fun i : Fin d ↦ Fin.cast (Nat.zero_add d).symm i) ∈ S₀ } :=
    hdef.preimage_coord (fun i : Fin d ↦ Fin.cast (Nat.zero_add d).symm i)
  have hbdd := Real.OMinimalStructure.exists_uniform_connectedComponent_bound
    (D := Real.expOMinimalStructure) (p := 0) (n := d) hdef0
  obtain ⟨_, hfin⟩ := hbdd
  have hSw : { y : Fin d → ℝ | Fin.append (Fin.elim0 : Fin 0 → ℝ) y ∈
      { z : Fin (0 + d) → ℝ |
        z ∘ (fun i : Fin d ↦ Fin.cast (Nat.zero_add d).symm i) ∈ S₀ } } = S₀ := by
    ext y
    change φ.Realize (Sum.elim (↑) (fun i ↦
      Fin.append (Fin.elim0 : Fin 0 → ℝ) y (Fin.cast (Nat.zero_add d).symm i))) ↔
      φ.Realize (Sum.elim (↑) y)
    have hy : (fun i : Fin d ↦
        Fin.append (Fin.elim0 : Fin 0 → ℝ) y (Fin.cast (Nat.zero_add d).symm i)) = y := by
      ext i
      rw [show Fin.cast (Nat.zero_add d).symm i = Fin.natAdd 0 i from by apply Fin.ext; simp,
        Fin.append_right]
    rw [hy]
  have hcomp := (hfin Fin.elim0).1
  rw [hSw] at hcomp
  exact hcomp

end

end Papers.arxiv_2410_13053
