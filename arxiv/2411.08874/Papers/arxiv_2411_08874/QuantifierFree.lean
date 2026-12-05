module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Aurojit Panda, Mooly Sagiv,
   Scott Shenker, "A Decidable Case of Query Determinacy: Project-Select Views",
   arXiv:2411.08874v1, https://arxiv.org/abs/2411.08874v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_08874.FormulaReduction

/-!
# Quantifier-Free Negation and Existential Reduction (`arXiv:2411.08874`, Section 3)

This module formalizes the remark in Section 3 (`main.tex`,
lines 253–254): when all selection predicates are quantifier-free (`BoundedFormula.IsQF`),
the negation of $(\star)$ is equivalent over every nonempty structure to a purely existential
sentence `negDetSentence inst i = (negDetMatrix inst i).exs` with a quantifier-free matrix
`negDetMatrix inst i`, reducing determinacy to quantifier-free satisfiability.

## Main definitions

* `Papers.«arxiv-2411.08874».PSDetProblem.negDetMatrix`
* `Papers.«arxiv-2411.08874».PSDetProblem.negDetSentence`

## Main results

* `Papers.«arxiv-2411.08874».PSDetProblem.isQF_negDetMatrix`
* `Papers.«arxiv-2411.08874».PSDetProblem.not_realize_detSentenceFor_iff_realize_negDetSentence`
* `Papers.«arxiv-2411.08874».PSDetProblem.determinesInTheory_iff_forall_not_satisfiable_negDet`
-/

public section

namespace Papers.arxiv_2411_08874

open FirstOrder FirstOrder.Language

universe u v w

namespace PSDetProblem

variable {L : FirstOrder.Language.{u, v}}

/-! ### Quantifier-free negation and existential satisfiability reduction (`main.tex`, L253–254) -/

/-- Variable index of column `c` of the `j`-th replacement tuple `t'_{i,j}` in the flat negated
context `total + viewCount i * arities[i]`. -/
@[expose]
def negRepColIndex (inst : PSDetProblem L) (i : Fin inst.arities.length)
    (j : Fin (inst.viewCount i)) (c : Fin inst.arities[i]) :
    Fin (inst.arities.sum + inst.viewCount i * inst.arities[i]) :=
  ⟨inst.arities.sum + j.1 * inst.arities[i] + c.1, by
    have hmul : (j.1 + 1) * inst.arities[i] ≤ inst.viewCount i * inst.arities[i] :=
      Nat.mul_le_mul_right _ j.2
    have h1 : j.1 * inst.arities[i] + c.1 < (j.1 + 1) * inst.arities[i] := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left c.2 _
    omega⟩

/-- Variable remapping for `t EXCEPT i ↦ t'_{i,j}` in the flat negated context
`total + viewCount i * arities[i]`. -/
@[expose]
def negUpdateColIndex (inst : PSDetProblem L) (i : Fin inst.arities.length)
    (j : Fin (inst.viewCount i)) (k : Fin inst.arities.sum) :
    Fin (inst.arities.sum + inst.viewCount i * inst.arities[i]) :=
  if h : colOffset inst.arities i.1 ≤ k.1 ∧ k.1 < colOffset inst.arities i.1 + inst.arities[i] then
    inst.negRepColIndex i j ⟨k.1 - colOffset inst.arities i.1, by omega⟩
  else
    Fin.castAdd (inst.viewCount i * inst.arities[i]) k

/-- On relation `i`, `negUpdateColIndex` routes column `c` to `negRepColIndex i j c`. -/
@[simp]
theorem negUpdateColIndex_colIndex_self (inst : PSDetProblem L) (i : Fin inst.arities.length)
    (j : Fin (inst.viewCount i)) (c : Fin inst.arities[i]) :
    inst.negUpdateColIndex i j (colIndex inst.arities i c) = inst.negRepColIndex i j c := by
  have h : colOffset inst.arities i.1 ≤ colOffset inst.arities i.1 + c.1 ∧
      colOffset inst.arities i.1 + c.1 < colOffset inst.arities i.1 + inst.arities[i] :=
    ⟨Nat.le_add_right _ _, by have := c.2; omega⟩
  simp only [negUpdateColIndex, colIndex_val, h, and_self, ↓reduceDIte]
  apply Fin.ext
  simp only [negRepColIndex, Nat.add_sub_cancel_left]

/-- On relation `r ≠ i`, `negUpdateColIndex` keeps column `c` in the prefix block. -/
@[simp]
theorem negUpdateColIndex_colIndex_ne (inst : PSDetProblem L) {i r : Fin inst.arities.length}
    (hri : r ≠ i) (j : Fin (inst.viewCount i)) (c : Fin inst.arities[r]) :
    inst.negUpdateColIndex i j (colIndex inst.arities r c) =
      Fin.castAdd (inst.viewCount i * inst.arities[i]) (colIndex inst.arities r c) := by
  have hnot : ¬ (colOffset inst.arities i.1 ≤ colOffset inst.arities r.1 + c.1 ∧
      colOffset inst.arities r.1 + c.1 < colOffset inst.arities i.1 + inst.arities[i]) := by
    intro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hri with hlt | hgt
    · have hle := colOffset_add_arity_le hlt; have hc := c.2; omega
    · have hle := colOffset_add_arity_le hgt; omega
  simp only [negUpdateColIndex, colIndex_val, hnot, ↓reduceDIte]

/-- Pack `xs : Fin total → M` and `ys : Fin (viewCount i) → Fin (arities[i]) → M` into a single
flat assignment `Fin (total + viewCount i * arities[i]) → M`. -/
def packNegVars {M : Type w} (inst : PSDetProblem L) (i : Fin inst.arities.length)
    (xs : Fin inst.arities.sum → M)
    (ys : Fin (inst.viewCount i) → Fin inst.arities[i] → M) :
    Fin (inst.arities.sum + inst.viewCount i * inst.arities[i]) → M :=
  fun idx ↦
    if h : idx.1 < inst.arities.sum then
      xs ⟨idx.1, h⟩
    else
      have hpos : 0 < inst.arities[i] := by
        by_contra h0
        have ha0 : inst.arities[i] = 0 := by omega
        have hlt : idx.1 < inst.arities.sum + inst.viewCount i * inst.arities[i] := idx.2
        have hmul : inst.viewCount i * inst.arities[i] = 0 := by rw [ha0, Nat.mul_zero]
        omega
      let d := idx.1 - inst.arities.sum
      have hd : d < inst.viewCount i * inst.arities[i] := by
        have := idx.2; dsimp only [d]; omega
      ys ⟨d / inst.arities[i], (Nat.div_lt_iff_lt_mul hpos).2 hd⟩
        ⟨d % inst.arities[i], Nat.mod_lt d hpos⟩

/-- Reading `packNegVars` on the prefix block recovers `xs`. -/
theorem packNegVars_castAdd {M : Type w} (inst : PSDetProblem L) (i : Fin inst.arities.length)
    (xs : Fin inst.arities.sum → M) (ys : Fin (inst.viewCount i) → Fin inst.arities[i] → M)
    (k : Fin inst.arities.sum) :
    inst.packNegVars i xs ys (Fin.castAdd (inst.viewCount i * inst.arities[i]) k) = xs k := by
  simp only [packNegVars, Fin.val_castAdd, k.2, ↓reduceDIte, Fin.eta]

/-- Reading `packNegVars` on the `(j, c)` replacement slot recovers `ys j c`. -/
@[simp]
theorem packNegVars_negRepColIndex {M : Type w} (inst : PSDetProblem L)
    (i : Fin inst.arities.length)
    (xs : Fin inst.arities.sum → M) (ys : Fin (inst.viewCount i) → Fin inst.arities[i] → M)
    (j : Fin (inst.viewCount i)) (c : Fin inst.arities[i]) :
    inst.packNegVars i xs ys (inst.negRepColIndex i j c) = ys j c := by
  have hnot : ¬ (inst.arities.sum + j.1 * inst.arities[i] + c.1 < inst.arities.sum) := by omega
  have hpos : 0 < inst.arities[i] := Nat.pos_of_ne_zero fun h0 ↦ by have := c.2; omega
  have hsub : inst.arities.sum + j.1 * inst.arities[i] + c.1 - inst.arities.sum =
      j.1 * inst.arities[i] + c.1 := by omega
  have hdiv : (j.1 * inst.arities[i] + c.1) / inst.arities[i] = j.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt c.2, Nat.add_zero]
  have hmod : (j.1 * inst.arities[i] + c.1) % inst.arities[i] = c.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
  simp only [packNegVars, negRepColIndex, hnot, ↓reduceDIte]
  congr 1
  · apply Fin.ext
    change (inst.arities.sum + j.1 * inst.arities[i] + c.1 - inst.arities.sum) / inst.arities[i] =
      j.1
    rw [hsub, hdiv]
  · apply Fin.ext
    change (inst.arities.sum + j.1 * inst.arities[i] + c.1 - inst.arities.sum) % inst.arities[i] =
      c.1
    rw [hsub, hmod]

/-- Negated matrix for relation `i` in bound context `total + viewCount i * arities[i]`:
`θ(t) ∧ ⋀_j (θ_{i,j}(tᵢ) → (Φ_{i,j}(tᵢ, t'_{i,j}) ∧ ¬ Ψ_{i,j}(t, t'_{i,j})))`.
When all selection predicates are quantifier-free, this formula is quantifier-free. -/
@[expose]
def negDetMatrix (inst : PSDetProblem L) (i : Fin inst.arities.length) :
    L.BoundedFormula Empty (inst.arities.sum + inst.viewCount i * inst.arities[i]) :=
  relabelToBound (Fin.castAdd (inst.viewCount i * inst.arities[i]))
      inst.query.pred inst.query_pred_vars ⊓
    bigConj ((List.finRange (inst.viewCount i)).map fun (j : Fin (inst.viewCount i)) ↦
      let v := (inst.viewsAt i)[j]
      let hv : v ∈ inst.viewsAt i := List.getElem_mem j.2
      let phiJ :=
        relabelToBound (inst.negRepColIndex i j) v.pred (inst.view_pred_vars i hv) ⊓
          bigConj (v.proj.attach.map fun ⟨c, hc⟩ ↦
            let cf : Fin inst.arities[i] := ⟨c, inst.view_proj_lt i hv hc⟩
            boundVarEq (inst.negRepColIndex i j cf)
              (Fin.castAdd (inst.viewCount i * inst.arities[i]) (colIndex inst.arities i cf)))
      let psiJ :=
        relabelToBound (inst.negUpdateColIndex i j) inst.query.pred inst.query_pred_vars ⊓
          bigConj (inst.query.proj.attach.map fun ⟨p, hp⟩ ↦
            let hlt := inst.query_proj_lt hp
            let k := colIndex inst.arities ⟨p.1, hlt.1⟩ ⟨p.2, hlt.2⟩
            boundVarEq (inst.negUpdateColIndex i j k)
              (Fin.castAdd (inst.viewCount i * inst.arities[i]) k))
      (relabelToBound (Fin.castAdd (inst.viewCount i * inst.arities[i]) ∘ colIndex inst.arities i)
        v.pred (inst.view_pred_vars i hv)).imp (phiJ ⊓ psiJ.not))

/-- Purely existential sentence `∃ t, ∃ t'_{i,1}, …, ∃ t'_{i,nᵢ}, negDetMatrix inst i`. -/
@[expose]
def negDetSentence (inst : PSDetProblem L) (i : Fin inst.arities.length) : L.Sentence :=
  (inst.negDetMatrix i).exs

/-- **Quantifier-free matrix theorem** (`main.tex`, lines 253–254): if all selection predicates
in `inst` are quantifier-free (`inst.IsQF`), then `inst.negDetMatrix i` is quantifier-free. -/
theorem isQF_negDetMatrix (inst : PSDetProblem L) (hqf : inst.IsQF)
    (i : Fin inst.arities.length) :
    (inst.negDetMatrix i).IsQF := by
  obtain ⟨hqf_q, hqf_v⟩ := inst.isQF_iff.1 hqf
  refine BoundedFormula.IsQF.inf (isQF_relabelToBound _ _ hqf_q) (isQF_bigConj ?_)
  intro φ hφ
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hφ
  have hvqf : ((inst.viewsAt i)[j]).pred.IsQF := hqf_v i _ (List.getElem_mem j.2)
  refine BoundedFormula.IsQF.imp (isQF_relabelToBound _ _ hvqf) (BoundedFormula.IsQF.inf ?_ ?_)
  · refine BoundedFormula.IsQF.inf (isQF_relabelToBound _ _ hvqf) (isQF_bigConj ?_)
    intro ψ hψ
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hψ
    exact isQF_boundVarEq _ _
  · refine BoundedFormula.IsQF.not (BoundedFormula.IsQF.inf (isQF_relabelToBound _ _ hqf_q)
      (isQF_bigConj ?_))
    intro ψ hψ
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hψ
    exact isQF_boundVarEq _ _

/-- Semantics of `negUpdateColIndex` on any flat assignment `zs`. -/
private theorem zs_comp_negUpdateColIndex {M : Type w} (inst : PSDetProblem L)
    (i : Fin inst.arities.length) (j : Fin (inst.viewCount i))
    (zs : Fin (inst.arities.sum + inst.viewCount i * inst.arities[i]) → M) :
    zs ∘ inst.negUpdateColIndex i j =
      flattenTuple inst.arities
        (Function.update (unflattenTuple inst.arities
          (zs ∘ Fin.castAdd (inst.viewCount i * inst.arities[i]))) i
          (zs ∘ inst.negRepColIndex i j)) := by
  funext k
  obtain ⟨⟨r, c⟩, rfl⟩ := (colEquiv inst.arities).surjective k
  simp only [Function.comp_apply, colEquiv_apply]
  have hflat : flattenTuple inst.arities
      (Function.update (unflattenTuple inst.arities
        (zs ∘ Fin.castAdd (inst.viewCount i * inst.arities[i]))) i
        (zs ∘ inst.negRepColIndex i j))
      (colIndex inst.arities r c) =
      Function.update (unflattenTuple inst.arities
        (zs ∘ Fin.castAdd (inst.viewCount i * inst.arities[i]))) i
        (zs ∘ inst.negRepColIndex i j) r c := by
    have h := congrFun (congrFun (unflattenTuple_flattenTuple inst.arities
      (Function.update (unflattenTuple inst.arities
        (zs ∘ Fin.castAdd (inst.viewCount i * inst.arities[i]))) i
        (zs ∘ inst.negRepColIndex i j))) r) c
    rwa [unflattenTuple_apply] at h
  rw [hflat]
  by_cases hri : r = i
  · subst hri
    simp only [negUpdateColIndex_colIndex_self, Function.update_self, Function.comp_apply]
  · simp only [negUpdateColIndex_colIndex_ne inst hri, Function.update_of_ne hri,
      unflattenTuple_apply, Function.comp_apply]

/-- Helper evaluating the `j`-th conjunct of `negDetMatrix` on `zs`. -/
private theorem realize_negDetMatrix_iff {M : Type w} [L.Structure M]
    (inst : PSDetProblem L) (i : Fin inst.arities.length)
    (zs : Fin (inst.arities.sum + inst.viewCount i * inst.arities[i]) → M) :
    (inst.negDetMatrix i).Realize Empty.elim zs ↔
      let xs := zs ∘ Fin.castAdd (inst.viewCount i * inst.arities[i])
      let t := unflattenTuple inst.arities xs
      (inst.toQuery M).pred t ∧
      ∀ j : Fin (inst.viewCount i),
        (inst.toView M i j).pred (t i) →
          phi (inst.toView M i j) (t i) (zs ∘ inst.negRepColIndex i j) ∧
          ¬ psi (inst.toQuery M) i t (zs ∘ inst.negRepColIndex i j) := by
  dsimp only
  let xs : Fin inst.arities.sum → M := zs ∘ Fin.castAdd (inst.viewCount i * inst.arities[i])
  let t := unflattenTuple inst.arities xs
  rw [negDetMatrix, BoundedFormula.realize_inf, realize_relabelToBound_formula, realize_bigConj]
  have hq : realizeOnTuple inst.query.pred inst.query_pred_vars xs ↔ (inst.toQuery M).pred t := by
    simp only [toQuery_pred, t, flattenTuple_unflattenTuple]
  rw [hq]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hall j hpred_j
    have hj := hall _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
    rw [BoundedFormula.realize_imp, realize_relabelToBound_formula] at hj
    have hcomp_v : zs ∘ (Fin.castAdd (inst.viewCount i * inst.arities[i]) ∘
        colIndex inst.arities i) = t i := by
      funext c
      simp only [t, unflattenTuple_apply, xs, Function.comp_apply]
    rw [hcomp_v] at hj
    rw [toView_pred] at hpred_j
    have hbody := hj hpred_j
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_not] at hbody
    obtain ⟨hphi_raw, hpsi_raw⟩ := hbody
    refine ⟨?_, ?_⟩
    · rw [BoundedFormula.realize_inf, realize_relabelToBound_formula, realize_bigConj] at hphi_raw
      rw [phi_iff]
      refine ⟨by simpa only [toView_pred] using hphi_raw.1, fun c hc ↦ ?_⟩
      rw [toView_proj] at hc
      have hcmem : boundVarEq (L := L) (inst.negRepColIndex i j c)
          (Fin.castAdd (inst.viewCount i * inst.arities[i]) (colIndex inst.arities i c)) ∈
          (((inst.viewsAt i)[j]).proj.attach.map fun ⟨c', hc'⟩ ↦
            let cf : Fin inst.arities[i] :=
              ⟨c', inst.view_proj_lt i (List.getElem_mem j.2) hc'⟩
            boundVarEq (L := L) (inst.negRepColIndex i j cf)
              (Fin.castAdd (inst.viewCount i * inst.arities[i]) (colIndex inst.arities i cf))) :=
        List.mem_map.2 ⟨⟨c.1, hc⟩, List.mem_attach _ _, rfl⟩
      have heq := hphi_raw.2 _ hcmem
      rw [realize_boundVarEq] at heq
      simpa only [unflattenTuple_apply, Function.comp_apply] using heq
    · intro hpsi
      apply hpsi_raw
      rw [BoundedFormula.realize_inf, realize_relabelToBound_formula, realize_bigConj,
        zs_comp_negUpdateColIndex]
      rw [psi_iff, joinedSubtuple_eq_iff] at hpsi
      refine ⟨by simpa only [toQuery_pred] using hpsi.1, fun ψ hψ ↦ ?_⟩
      obtain ⟨⟨⟨r, c⟩, hrc⟩, _, rfl⟩ := List.mem_map.1 hψ
      rw [realize_boundVarEq]
      let rf : Fin inst.arities.length := ⟨r, (inst.query_proj_lt hrc).1⟩
      let cf : Fin inst.arities[rf] := ⟨c, (inst.query_proj_lt hrc).2⟩
      have hupd := congrFun (zs_comp_negUpdateColIndex inst i j zs) (colIndex inst.arities rf cf)
      simp only [Function.comp_apply] at hupd
      rw [hupd]
      have hflat : flattenTuple inst.arities
          (Function.update t i (zs ∘ inst.negRepColIndex i j))
          (colIndex inst.arities rf cf) =
          Function.update t i (zs ∘ inst.negRepColIndex i j) rf cf := by
        have h := congrFun (congrFun (unflattenTuple_flattenTuple inst.arities
          (Function.update t i (zs ∘ inst.negRepColIndex i j))) rf) cf
        rwa [unflattenTuple_apply] at h
      rw [hflat]
      have hrc' : Sigma.mk rf cf ∈ (inst.toQuery M).proj := by
        rw [toQuery_proj]
        exact hrc
      simpa only [t, xs, unflattenTuple_apply, Function.comp_apply] using hpsi.2 ⟨rf, cf⟩ hrc'
  · intro hall φ hφ
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hφ
    rw [BoundedFormula.realize_imp, realize_relabelToBound_formula]
    intro hpred_j
    have hcomp_v : zs ∘ (Fin.castAdd (inst.viewCount i * inst.arities[i]) ∘
        colIndex inst.arities i) = t i := by
      funext c
      simp only [t, unflattenTuple_apply, xs, Function.comp_apply]
    rw [hcomp_v, ← toView_pred] at hpred_j
    obtain ⟨hphi, hnpsi⟩ := hall j hpred_j
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_not]
    refine ⟨?_, ?_⟩
    · rw [BoundedFormula.realize_inf, realize_relabelToBound_formula, realize_bigConj]
      rw [phi_iff] at hphi
      refine ⟨by simpa only [toView_pred] using hphi.1, fun ψ hψ ↦ ?_⟩
      obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.1 hψ
      rw [realize_boundVarEq]
      let cf : Fin inst.arities[i] := ⟨c, inst.view_proj_lt i (List.getElem_mem j.2) hc⟩
      have hc' : cf ∈ (inst.toView M i j).proj := by
        rw [toView_proj]
        exact hc
      simpa only [t, xs, unflattenTuple_apply, Function.comp_apply] using hphi.2 cf hc'
    · intro hpsi_raw
      apply hnpsi
      rw [BoundedFormula.realize_inf, realize_relabelToBound_formula, realize_bigConj,
        zs_comp_negUpdateColIndex] at hpsi_raw
      rw [psi_iff, joinedSubtuple_eq_iff]
      refine ⟨by simpa only [toQuery_pred] using hpsi_raw.1, fun ⟨r, c⟩ hrc ↦ ?_⟩
      rw [toQuery_proj] at hrc
      have hcmem : boundVarEq (L := L)
          (inst.negUpdateColIndex i j (colIndex inst.arities r c))
          (Fin.castAdd (inst.viewCount i * inst.arities[i]) (colIndex inst.arities r c)) ∈
          (inst.query.proj.attach.map fun ⟨p, hp⟩ ↦
            let hlt := inst.query_proj_lt hp
            let k := colIndex inst.arities ⟨p.1, hlt.1⟩ ⟨p.2, hlt.2⟩
            boundVarEq (L := L) (inst.negUpdateColIndex i j k)
              (Fin.castAdd (inst.viewCount i * inst.arities[i]) k)) :=
        List.mem_map.2 ⟨⟨(r.1, c.1), hrc⟩, List.mem_attach _ _, rfl⟩
      have heq := hpsi_raw.2 _ hcmem
      rw [realize_boundVarEq] at heq
      have hupd := congrFun (zs_comp_negUpdateColIndex inst i j zs) (colIndex inst.arities r c)
      simp only [Function.comp_apply] at hupd
      rw [hupd] at heq
      have hflat : flattenTuple inst.arities
          (Function.update t i (zs ∘ inst.negRepColIndex i j))
          (colIndex inst.arities r c) =
          Function.update t i (zs ∘ inst.negRepColIndex i j) r c := by
        have h := congrFun (congrFun (unflattenTuple_flattenTuple inst.arities
          (Function.update t i (zs ∘ inst.negRepColIndex i j))) r) c
        rwa [unflattenTuple_apply] at h
      rw [hflat] at heq
      simpa only [t, xs, unflattenTuple_apply, Function.comp_apply] using heq

/-- **Existential negation theorem** (`main.tex`, lines 253–254): in any nonempty `L`-structure `M`,
the negation of `(⋆)` for relation `i` is equivalent to the purely existential sentence
`negDetSentence inst i = (negDetMatrix inst i).exs`. -/
theorem not_realize_detSentenceFor_iff_realize_negDetSentence {M : Type w} [L.Structure M]
    [Nonempty M] (inst : PSDetProblem L) (i : Fin inst.arities.length) :
    ¬ (M ⊨ inst.detSentenceFor i) ↔ M ⊨ inst.negDetSentence i := by
  classical
  rw [inst.realize_detSentenceFor_iff i, sentence_realize_iff_empty, negDetSentence,
    BoundedFormula.realize_exs, starCondition_iff]
  push Not
  constructor
  · rintro ⟨t, ht_pred, hfail⟩
    let ys : Fin (inst.viewCount i) → Fin inst.arities[i] → M := fun j ↦
      if hj : (inst.toView M i j).pred (t i) then
        (hfail j hj).choose
      else
        fun _ ↦ Classical.arbitrary M
    let zs := inst.packNegVars i (flattenTuple inst.arities t) ys
    refine ⟨zs, (inst.realize_negDetMatrix_iff i zs).2 ?_⟩
    dsimp only
    have hxs : zs ∘ Fin.castAdd (inst.viewCount i * inst.arities[i]) =
        flattenTuple inst.arities t := by
      funext k
      exact inst.packNegVars_castAdd i (flattenTuple inst.arities t) ys k
    have ht : unflattenTuple inst.arities
        (zs ∘ Fin.castAdd (inst.viewCount i * inst.arities[i])) = t := by
      rw [hxs, unflattenTuple_flattenTuple]
    rw [ht]
    refine ⟨ht_pred, fun j hj ↦ ?_⟩
    have hrep : zs ∘ inst.negRepColIndex i j = ys j := by
      funext c
      exact inst.packNegVars_negRepColIndex i (flattenTuple inst.arities t) ys j c
    rw [hrep]
    simp only [ys, hj, ↓reduceDIte]
    exact (hfail j hj).choose_spec
  · rintro ⟨zs, hmat⟩
    obtain ⟨ht_pred, hall⟩ := (inst.realize_negDetMatrix_iff i zs).1 hmat
    exact ⟨unflattenTuple inst.arities (zs ∘ Fin.castAdd (inst.viewCount i * inst.arities[i])),
      ht_pred, fun j hj ↦ ⟨zs ∘ inst.negRepColIndex i j, hall j hj⟩⟩

/-- Theory-level quantifier-free satisfiability characterization (`main.tex`, lines 253–254):
`inst` determines `Q` over all models of `T` iff for every relation `i`, the existential sentence
`negDetSentence inst i` (whose matrix `negDetMatrix inst i` is quantifier-free whenever `inst.IsQF`)
is unsatisfiable in `T`. -/
theorem determinesInTheory_iff_forall_not_satisfiable_negDet (T : L.Theory)
    (inst : PSDetProblem L) :
    inst.DeterminesInTheory T ↔
      ∀ i : Fin inst.arities.length, ¬ (T ∪ {inst.negDetSentence i}).IsSatisfiable := by
  rw [inst.determinesInTheory_iff_models_detSentence T]
  constructor
  · intro hvalid i hsat
    obtain ⟨M⟩ := hsat
    have hMT : M ⊨ T := Theory.Model.mono M.is_model Set.subset_union_left
    have hneg : M ⊨ inst.negDetSentence i :=
      ((Theory.model_iff (T ∪ {inst.negDetSentence i})).1 M.is_model) _
        (Set.mem_union_right _ (Set.mem_singleton _))
    have hdet : M ⊨ inst.detSentence := hvalid.realize_sentence M
    have hstar : starCondition (inst.toView M) (inst.toQuery M) i :=
      (determines_iff_forall_star _ _).1
        (inst.determinesInModel_iff.1 (inst.determinesInModel_iff_realize_detSentence.2 hdet)) i
    exact (inst.not_realize_detSentenceFor_iff_realize_negDetSentence i).2 hneg
      ((inst.realize_detSentenceFor_iff i).2 hstar)
  · intro hunsat
    rw [Theory.models_sentence_iff]
    intro M
    refine inst.determinesInModel_iff_realize_detSentence.1
      (inst.determinesInModel_iff.2 ((determines_iff_forall_star _ _).2 fun i ↦ ?_))
    by_contra hnot
    have hneg : M ⊨ inst.negDetSentence i :=
      (inst.not_realize_detSentenceFor_iff_realize_negDetSentence i).1
        (fun h ↦ hnot ((inst.realize_detSentenceFor_iff i).1 h))
    apply hunsat i
    have hMunion : M ⊨ T ∪ {inst.negDetSentence i} :=
      (Theory.model_iff (T ∪ {inst.negDetSentence i})).2 fun φ hφ ↦ by
        rcases hφ with hT | rfl
        · exact ((Theory.model_iff T).1 M.is_model) φ hT
        · exact hneg
    exact ⟨Theory.ModelType.of (T ∪ {inst.negDetSentence i}) M⟩

end PSDetProblem

end Papers.arxiv_2411_08874
