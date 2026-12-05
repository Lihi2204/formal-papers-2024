module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.StaticPathUpdates

/-!
# Static Temporal Path Data Structure (Section 2, Theorem 1)

This module formalizes **Theorem 1 (`\label{thm:static_path}`, `main.tex:202-204`)** of
*Temporal queries for dynamic temporal forests* (`arXiv:2409.18750`).

A static temporal path on `n` vertices is maintained via four symmetric copies of the single-copy
upward-EA structure (`P`, `P.rev`, `P.neg`, `P.neg.rev`).

## Main definitions

* `StaticPathOp`, `staticPathSpec`, `staticPathLowerSpec`, `staticPathLowerCharge`,
  `staticPathUpperCharge`, `staticPathSpace`.
* `staticPathRefinement`: verified 4-copy `Cslib.DataStructure.Refinement`.
* `buildStaticPath`, `buildStaticPathCost`: explicit `O(n + M log L)` construction.

## Main results

* `staticPath_chargeBound`: worst-case `O(log M)` `Module.ChargeBound`.
* `buildStaticPath_spec`: linear space and `O(n + M log L)` construction verification.
* `thm_static_path`: full Theorem 1 package including realized `Bound`.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

/-! ### Full 4-Copy Static Temporal Path Data Structure (`thm:static_path`) -/

/-- Operations of the static temporal path specification (`main.tex:202-204`). -/
inductive StaticPathOp (n : ℕ) where
  | eaQuery (i j : Fin n) (t : ExtInt)
  | ldQuery (i j : Fin n) (t : ExtInt)
  | reachQuery (i j : Fin n) (t_d t_a : ExtInt)
  | addLabel (i : Fin n) (ℓ : ℤ)
  | delLabel (i : Fin n) (ℓ : ℤ)

/-- Result type for each `StaticPathOp n`. -/
abbrev StaticPathOp.Result {n : ℕ} : StaticPathOp n → Type
  | .eaQuery _ _ _ => ExtInt
  | .ldQuery _ _ _ => ExtInt
  | .reachQuery _ _ _ _ => Bool
  | .addLabel _ _ => Unit
  | .delLabel _ _ => Unit

/-- Pure abstract transition function for `staticPathSpec n`. -/
@[expose] noncomputable def staticPathStep {n : ℕ} (P : TemporalPathState n) :
    (o : StaticPathOp n) → TemporalPathState n × o.Result
  | .eaQuery i j t => (P, EA P.toForwardForest i j t)
  | .ldQuery i j t => (P, LD P.toForwardForest i j t)
  | .reachQuery i j t_d t_a =>
    (P, @decide (TemporalReachable P.toForwardForest i j t_d t_a) (Classical.propDecidable _))
  | .addLabel i ℓ => (P.addLabel i ℓ, ())
  | .delLabel i ℓ => (P.delLabel i ℓ, ())

@[simp] theorem staticPathStep_eaQuery {n : ℕ} (P : TemporalPathState n) (i j : Fin n)
    (t : ExtInt) : staticPathStep P (.eaQuery i j t) = (P, EA P.toForwardForest i j t) := rfl

@[simp] theorem staticPathStep_ldQuery {n : ℕ} (P : TemporalPathState n) (i j : Fin n)
    (t : ExtInt) : staticPathStep P (.ldQuery i j t) = (P, LD P.toForwardForest i j t) := rfl

@[simp] theorem staticPathStep_reachQuery {n : ℕ} (P : TemporalPathState n) (i j : Fin n)
    (t_d t_a : ExtInt) :
    staticPathStep P (.reachQuery i j t_d t_a) =
      (P, @decide (TemporalReachable P.toForwardForest i j t_d t_a)
        (Classical.propDecidable _)) := rfl

@[simp] theorem staticPathStep_addLabel {n : ℕ} (P : TemporalPathState n) (i : Fin n) (ℓ : ℤ) :
    staticPathStep P (.addLabel i ℓ) = (P.addLabel i ℓ, ()) := rfl

@[simp] theorem staticPathStep_delLabel {n : ℕ} (P : TemporalPathState n) (i : Fin n) (ℓ : ℤ) :
    staticPathStep P (.delLabel i ℓ) = (P.delLabel i ℓ, ()) := rfl

/-- Admissibility precondition for `staticPathSpec n` (`main.tex:150-152, 203`). -/
@[expose] def staticPathValid {n : ℕ} (P : TemporalPathState n) : StaticPathOp n → Prop
  | .addLabel i ℓ => i.val + 1 < n ∧ ℓ ∉ P.labels i
  | .delLabel i ℓ => i.val + 1 < n ∧ ℓ ∈ P.labels i
  | _ => True

/-- Abstract `StateTransitionSpec` for Theorem 1. -/
noncomputable abbrev staticPathSpec (n : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := TemporalPathState n) (Op := StaticPathOp n)
    (Result := StaticPathOp.Result) staticPathStep staticPathValid

/-- 4-copy lower specification: `(forward P, backward P) × (forward -P, backward -P)`. -/
noncomputable abbrev staticPathLowerSpec (n : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  product (product (pathCopyLowerSpec n) (pathCopyLowerSpec n))
    (product (pathCopyLowerSpec n) (pathCopyLowerSpec n))

/-- Lower charge for the 4-copy static temporal path structure. -/
@[expose] noncomputable def staticPathLowerCharge (n : ℕ) :
    (staticPathLowerSpec n).State → (staticPathLowerSpec n).Op → ℕ :=
  productCharge (productCharge (pathCopyCharge n) (pathCopyCharge n))
    (productCharge (pathCopyCharge n) (pathCopyCharge n))

/-- Concrete 4-copy implementation via `productImpl`. -/
noncomputable def staticPathLowerImpl (n : ℕ) :=
  productImpl (productImpl (pathCopyImpl n) (pathCopyImpl n))
    (productImpl (pathCopyImpl n) (pathCopyImpl n))

theorem staticPathLowerImpl_bound (n : ℕ) :
    Bound (staticPathLowerImpl n) id (staticPathLowerCharge n) :=
  productBound (productBound (pathCopyImpl_bound n) (pathCopyImpl_bound n))
    (productBound (pathCopyImpl_bound n) (pathCopyImpl_bound n))

theorem staticPathLowerImpl_rep_iff (n : ℕ) {s c} : (staticPathLowerImpl n).rep s c ↔ s = c := by
  unfold staticPathLowerImpl
  rw [productImpl_rep_iff, productImpl_rep_iff, productImpl_rep_iff,
    pathCopyImpl_rep_iff, pathCopyImpl_rep_iff, pathCopyImpl_rep_iff, pathCopyImpl_rep_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4),
    fun h => h ▸ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

/-- Total linear space across all 4 copies (`≤ 8 * M` tree/forest nodes + `4 * n` dict heads). -/
@[expose] def staticPathSpace (n : ℕ) (e : (staticPathLowerSpec n).State) : ℕ :=
  pathCopySpace n e.1.1 + pathCopySpace n e.1.2 + pathCopySpace n e.2.1 + pathCopySpace n e.2.2


/-- Lift a single-copy client into each of the 4 product slots. -/
private noncomputable def liftC1 {n : ℕ} {α : Type} (p : (pathCopyLowerSpec n).Client α) :
    (staticPathLowerSpec n).Client α :=
  liftClient (fun o => Sum.inl (Sum.inl o)) (fun _ => rfl) p

private noncomputable def liftC2 {n : ℕ} {α : Type} (p : (pathCopyLowerSpec n).Client α) :
    (staticPathLowerSpec n).Client α :=
  liftClient (fun o => Sum.inl (Sum.inr o)) (fun _ => rfl) p

private noncomputable def liftC3 {n : ℕ} {α : Type} (p : (pathCopyLowerSpec n).Client α) :
    (staticPathLowerSpec n).Client α :=
  liftClient (fun o => Sum.inr (Sum.inl o)) (fun _ => rfl) p

private noncomputable def liftC4 {n : ℕ} {α : Type} (p : (pathCopyLowerSpec n).Client α) :
    (staticPathLowerSpec n).Client α :=
  liftClient (fun o => Sum.inr (Sum.inr o)) (fun _ => rfl) p

/-- Abstract state extraction from the first (forward `P`) copy's dictionary. -/
def staticPathAbs {n : ℕ} (e : (staticPathLowerSpec n).State) : TemporalPathState n where
  labels i := if i.val + 1 < n then e.1.1.2.setAt i else ∅
  labels_last_empty i hi := by simp [show ¬(i.val + 1 < n) by omega]

/-- Joint 4-copy invariant coupling `(P, P.rev, P.neg, P.neg.rev)`. -/
def staticPathInv (n : ℕ) (e : (staticPathLowerSpec n).State) : Prop :=
  let P := staticPathAbs e
  pathCopyInv n P e.1.1 ∧ pathCopyInv n P.rev e.1.2 ∧
  pathCopyInv n P.neg e.2.1 ∧ pathCopyInv n P.neg.rev e.2.2

/-- Methods implementing `staticPathSpec n` on `staticPathLowerSpec n` (`main.tex:207-209`). -/
noncomputable def staticPathMethods (n : ℕ) :
    Methods (staticPathSpec n) (staticPathLowerSpec n)
  | .eaQuery i j t =>
    if i = j then pure t
    else if i < j then liftC1 (pathCopyUpwardEA i j t)
    else liftC2 (pathCopyUpwardEA i.rev j.rev t)
  | .ldQuery i j t =>
    if i = j then pure t
    else if j < i then
      (liftC3 (pathCopyUpwardEA j i (negExtInt t))).bind fun ea => pure (negExtInt ea)
    else
      (liftC4 (pathCopyUpwardEA j.rev i.rev (negExtInt t))).bind fun ea => pure (negExtInt ea)
  | .reachQuery i j t_d t_a =>
    if i = j then pure (decide (t_d ≤ t_a))
    else if i < j then
      (liftC1 (pathCopyUpwardEA i j t_d)).bind fun ea => pure (decide (ea ≤ t_a ∧ ea ≠ ⊤))
    else
      (liftC2 (pathCopyUpwardEA i.rev j.rev t_d)).bind fun ea =>
        pure (decide (ea ≤ t_a ∧ ea ≠ ⊤))
  | .addLabel i ℓ =>
    if h : i.val + 1 < n then do
      liftC1 (pathCopyAddLabel i ℓ)
      liftC2 (pathCopyAddLabel ⟨n - 2 - i.val, by omega⟩ ℓ)
      liftC3 (pathCopyAddLabel i (-ℓ))
      liftC4 (pathCopyAddLabel ⟨n - 2 - i.val, by omega⟩ (-ℓ))
    else pure ()
  | .delLabel i ℓ =>
    if h : i.val + 1 < n then do
      liftC1 (pathCopyDelLabel i ℓ)
      liftC2 (pathCopyDelLabel ⟨n - 2 - i.val, by omega⟩ ℓ)
      liftC3 (pathCopyDelLabel i (-ℓ))
      liftC4 (pathCopyDelLabel ⟨n - 2 - i.val, by omega⟩ (-ℓ))
    else pure ()


private theorem liftC1_spec {n : ℕ} {α : Type} {pre : (pathCopyLowerSpec n).State → Prop}
    {post : α → (pathCopyLowerSpec n).State → Prop} {bud : (pathCopyLowerSpec n).State → ℕ}
    {p : (pathCopyLowerSpec n).Client α}
    (H : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n) pre p post bud)
    (e : (staticPathLowerSpec n).State) (hpre : pre e.1.1) :
    (staticPathLowerSpec n).ValidHistory e ((staticPathLowerSpec n).clientHistory e (liftC1 p)) ∧
    post ((staticPathLowerSpec n).clientResult e (liftC1 p))
      ((pathCopyLowerSpec n).clientState e.1.1 p) ∧
    (staticPathLowerSpec n).clientState e (liftC1 p) =
      ((((pathCopyLowerSpec n).clientState e.1.1 p), e.1.2), e.2) ∧
    (staticPathLowerSpec n).totalCost (staticPathLowerCharge n) e
      ((staticPathLowerSpec n).clientHistory e (liftC1 p)) ≤ bud e.1.1 :=
  liftClient_costHoare (E := staticPathLowerSpec n)
    (proj := fun (e : (staticPathLowerSpec n).State) => e.1.1)
    (upd := fun e d => ((d, e.1.2), e.2))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) H e hpre

private theorem liftC2_spec {n : ℕ} {α : Type} {pre : (pathCopyLowerSpec n).State → Prop}
    {post : α → (pathCopyLowerSpec n).State → Prop} {bud : (pathCopyLowerSpec n).State → ℕ}
    {p : (pathCopyLowerSpec n).Client α}
    (H : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n) pre p post bud)
    (e : (staticPathLowerSpec n).State) (hpre : pre e.1.2) :
    (staticPathLowerSpec n).ValidHistory e ((staticPathLowerSpec n).clientHistory e (liftC2 p)) ∧
    post ((staticPathLowerSpec n).clientResult e (liftC2 p))
      ((pathCopyLowerSpec n).clientState e.1.2 p) ∧
    (staticPathLowerSpec n).clientState e (liftC2 p) =
      ((e.1.1, ((pathCopyLowerSpec n).clientState e.1.2 p)), e.2) ∧
    (staticPathLowerSpec n).totalCost (staticPathLowerCharge n) e
      ((staticPathLowerSpec n).clientHistory e (liftC2 p)) ≤ bud e.1.2 :=
  liftClient_costHoare (E := staticPathLowerSpec n)
    (proj := fun (e : (staticPathLowerSpec n).State) => e.1.2)
    (upd := fun e d => ((e.1.1, d), e.2))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) H e hpre

private theorem liftC3_spec {n : ℕ} {α : Type} {pre : (pathCopyLowerSpec n).State → Prop}
    {post : α → (pathCopyLowerSpec n).State → Prop} {bud : (pathCopyLowerSpec n).State → ℕ}
    {p : (pathCopyLowerSpec n).Client α}
    (H : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n) pre p post bud)
    (e : (staticPathLowerSpec n).State) (hpre : pre e.2.1) :
    (staticPathLowerSpec n).ValidHistory e ((staticPathLowerSpec n).clientHistory e (liftC3 p)) ∧
    post ((staticPathLowerSpec n).clientResult e (liftC3 p))
      ((pathCopyLowerSpec n).clientState e.2.1 p) ∧
    (staticPathLowerSpec n).clientState e (liftC3 p) =
      (e.1, (((pathCopyLowerSpec n).clientState e.2.1 p), e.2.2)) ∧
    (staticPathLowerSpec n).totalCost (staticPathLowerCharge n) e
      ((staticPathLowerSpec n).clientHistory e (liftC3 p)) ≤ bud e.2.1 :=
  liftClient_costHoare (E := staticPathLowerSpec n)
    (proj := fun (e : (staticPathLowerSpec n).State) => e.2.1)
    (upd := fun e d => (e.1, (d, e.2.2)))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) H e hpre

private theorem liftC4_spec {n : ℕ} {α : Type} {pre : (pathCopyLowerSpec n).State → Prop}
    {post : α → (pathCopyLowerSpec n).State → Prop} {bud : (pathCopyLowerSpec n).State → ℕ}
    {p : (pathCopyLowerSpec n).Client α}
    (H : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n) pre p post bud)
    (e : (staticPathLowerSpec n).State) (hpre : pre e.2.2) :
    (staticPathLowerSpec n).ValidHistory e ((staticPathLowerSpec n).clientHistory e (liftC4 p)) ∧
    post ((staticPathLowerSpec n).clientResult e (liftC4 p))
      ((pathCopyLowerSpec n).clientState e.2.2 p) ∧
    (staticPathLowerSpec n).clientState e (liftC4 p) =
      (e.1, (e.2.1, ((pathCopyLowerSpec n).clientState e.2.2 p))) ∧
    (staticPathLowerSpec n).totalCost (staticPathLowerCharge n) e
      ((staticPathLowerSpec n).clientHistory e (liftC4 p)) ≤ bud e.2.2 :=
  liftClient_costHoare (E := staticPathLowerSpec n)
    (proj := fun (e : (staticPathLowerSpec n).State) => e.2.2)
    (upd := fun e d => (e.1, (e.2.1, d)))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) H e hpre

/-- Worst-case `O(log M)` upper operation charge for Theorem 1:
every query (`eaQuery`, `ldQuery`, `reachQuery`) and update (`addLabel`, `delLabel`) costs at most
`210 * logBound P.totalLabels`. -/
@[expose] def staticPathUpperCharge {n : ℕ} (P : TemporalPathState n) (_ : StaticPathOp n) : ℕ :=
  210 * logBound P.totalLabels

theorem staticPathUpperCharge_eq {n : ℕ} (P : TemporalPathState n) (o : StaticPathOp n) :
    staticPathUpperCharge P o = 210 * logBound P.totalLabels := rfl

private theorem staticPath_step_all {n : ℕ} {e : (staticPathLowerSpec n).State}
    (o : StaticPathOp n) (hi : staticPathInv n e)
      (hv : (staticPathSpec n).valid (staticPathAbs e) o) :
    (staticPathLowerSpec n).ValidHistory e
      ((staticPathLowerSpec n).clientHistory e (staticPathMethods n o)) ∧
    (staticPathSpec n).stepFn (staticPathAbs e) o =
      (staticPathAbs ((staticPathLowerSpec n).clientState e (staticPathMethods n o)),
        (staticPathLowerSpec n).clientResult e (staticPathMethods n o)) ∧
    staticPathInv n ((staticPathLowerSpec n).clientState e (staticPathMethods n o)) ∧
    (staticPathLowerSpec n).totalCost (staticPathLowerCharge n) e
      ((staticPathLowerSpec n).clientHistory e (staticPathMethods n o)) ≤
      staticPathUpperCharge (staticPathAbs e) o := by
  set P := staticPathAbs e
  obtain ⟨hi1, hi2, hi3, hi4⟩ := hi
  have hMrev : P.rev.totalLabels = P.totalLabels := P.totalLabels_rev
  have hMneg : P.neg.totalLabels = P.totalLabels := P.totalLabels_neg
  have hMnegrev : P.neg.rev.totalLabels = P.totalLabels := by
    rw [P.neg.totalLabels_rev, P.totalLabels_neg]
  have habs_of_c1 : ∀ (Q : TemporalPathState n) (e' : (staticPathLowerSpec n).State),
      pathCopyInv n Q e'.1.1 → staticPathAbs e' = Q := by
    intro Q e' h1
    ext k z; unfold staticPathAbs; dsimp only; rw [h1.2 k]
    by_cases hk : k.val + 1 < n
    · simp [hk]
    · simp [hk, Q.labels_last_empty k (by omega)]
  cases o with
  | eaQuery i j t =>
    simp only [staticPathMethods]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, client_simps]
      refine ⟨trivial, by simp [staticPathStep, P], ⟨hi1, hi2, hi3, hi4⟩,
        by simp [staticPathUpperCharge]⟩
    · by_cases hlt : i < j
      · simp only [hij, ↓reduceIte, hlt]
        obtain ⟨hvh, ⟨hres, h1'⟩, hst, hcost⟩ :=
          liftC1_spec (pathCopyUpwardEA_spec P hlt t) e hi1
        have habs' : staticPathAbs ((staticPathLowerSpec n).clientState e _) = P :=
          habs_of_c1 P _ (by rw [hst]; exact h1')
        refine ⟨hvh, ?_, ?_, hcost.trans (by unfold staticPathUpperCharge; omega)⟩
        · simp only [staticPathStep, habs', hres]
        · unfold staticPathInv; rw [habs', hst]; exact ⟨h1', hi2, hi3, hi4⟩
      · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
        have hrev_lt : i.rev < j.rev := by
          rw [Fin.lt_def, Fin.val_rev, Fin.val_rev]; have := Fin.lt_def.mp hgt; omega
        simp only [hij, ↓reduceIte, hlt]
        obtain ⟨hvh, ⟨hres, h2'⟩, hst, hcost⟩ :=
          liftC2_spec (pathCopyUpwardEA_spec P.rev hrev_lt t) e hi2
        have habs' : staticPathAbs ((staticPathLowerSpec n).clientState e _) = P :=
          habs_of_c1 P _ (by rw [hst]; exact hi1)
        refine ⟨hvh, ?_, ?_, ?_⟩
        · simp only [staticPathStep, habs', hres, P.EA_toForwardForest_rev i j t]
        · unfold staticPathInv; rw [habs', hst]; exact ⟨hi1, h2', hi3, hi4⟩
        · rw [hMrev] at hcost; exact hcost.trans (by unfold staticPathUpperCharge; omega)
  | ldQuery i j t =>
    simp only [staticPathMethods]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, client_simps]
      refine ⟨trivial, by simp [staticPathStep, P], ⟨hi1, hi2, hi3, hi4⟩,
        by simp [staticPathUpperCharge]⟩
    · by_cases hlt : j < i
      · simp only [hij, ↓reduceIte, hlt]
        obtain ⟨hvh, ⟨hres, h3'⟩, hst, hcost⟩ :=
          liftC3_spec (pathCopyUpwardEA_spec P.neg hlt (negExtInt t)) e hi3
        simp only [client_simps]
        have habs' : staticPathAbs ((staticPathLowerSpec n).clientState e _) = P :=
          habs_of_c1 P _ (by rw [hst]; exact hi1)
        refine ⟨⟨hvh, trivial⟩, ?_, ?_, ?_⟩
        · simp only [staticPathStep, habs', hres, P.toForwardForest_neg,
            lemma_LD_eq_minusEA P.toForwardForest i j t]
        · unfold staticPathInv; rw [habs', hst]; exact ⟨hi1, hi2, h3', hi4⟩
        · rw [hMneg] at hcost; exact hcost.trans (by unfold staticPathUpperCharge; omega)
      · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) hij
        have hrev_lt : j.rev < i.rev := by
          rw [Fin.lt_def, Fin.val_rev, Fin.val_rev]; have := Fin.lt_def.mp hgt; omega
        simp only [hij, ↓reduceIte, hlt]
        obtain ⟨hvh, ⟨hres, h4'⟩, hst, hcost⟩ :=
          liftC4_spec (pathCopyUpwardEA_spec P.neg.rev hrev_lt (negExtInt t)) e hi4
        simp only [client_simps]
        have habs' : staticPathAbs ((staticPathLowerSpec n).clientState e _) = P :=
          habs_of_c1 P _ (by rw [hst]; exact hi1)
        refine ⟨⟨hvh, trivial⟩, ?_, ?_, ?_⟩
        · simp only [staticPathStep, habs', hres, ← P.neg.EA_toForwardForest_rev j i (negExtInt t),
            P.toForwardForest_neg, lemma_LD_eq_minusEA P.toForwardForest i j t]
        · unfold staticPathInv; rw [habs', hst]; exact ⟨hi1, hi2, hi3, h4'⟩
        · rw [hMnegrev] at hcost; exact hcost.trans (by unfold staticPathUpperCharge; omega)
  | reachQuery i j t_d t_a =>
    simp only [staticPathMethods]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, client_simps]
      refine ⟨trivial, ?_, ⟨hi1, hi2, hi3, hi4⟩, by simp [staticPathUpperCharge]⟩
      simp only [staticPathStep, Prod.mk.injEq]
      refine ⟨rfl, Bool.eq_iff_iff.mpr ?_⟩
      simp [temporalReachable_iff_toLatency, latencyTemporalReachable_iff]
    · simp only [hij, ↓reduceIte]
      have hreach_iff : TemporalReachable P.toForwardForest i j t_d t_a ↔
          EA P.toForwardForest i j t_d ≤ t_a ∧ EA P.toForwardForest i j t_d ≠ ⊤ := by
        rw [temporalReachable_iff_toLatency,
          latTemporalReachable_iff_latEA_le P.toForwardForest.toLatency hij,
          EA_eq_latEA_toLatency]
      by_cases hlt : i < j
      · simp only [hlt, ↓reduceIte, client_simps]
        obtain ⟨hvh, ⟨hres, h1'⟩, hst, hcost⟩ :=
          liftC1_spec (pathCopyUpwardEA_spec P hlt t_d) e hi1
        have habs' : staticPathAbs ((staticPathLowerSpec n).clientState e _) = P :=
          habs_of_c1 P _ (by rw [hst]; exact h1')
        refine ⟨⟨hvh, trivial⟩, ?_, ?_, hcost.trans (by unfold staticPathUpperCharge; omega)⟩
        · simp only [staticPathStep, habs', hres, Prod.mk.injEq, true_and]
          exact Bool.eq_iff_iff.mpr (by simp [hreach_iff])
        · unfold staticPathInv; rw [habs', hst]; exact ⟨h1', hi2, hi3, hi4⟩
      · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
        have hrev_lt : i.rev < j.rev := by
          rw [Fin.lt_def, Fin.val_rev, Fin.val_rev]; have := Fin.lt_def.mp hgt; omega
        simp only [hlt, ↓reduceIte, client_simps]
        obtain ⟨hvh, ⟨hres, h2'⟩, hst, hcost⟩ :=
          liftC2_spec (pathCopyUpwardEA_spec P.rev hrev_lt t_d) e hi2
        have habs' : staticPathAbs ((staticPathLowerSpec n).clientState e _) = P :=
          habs_of_c1 P _ (by rw [hst]; exact hi1)
        refine ⟨⟨hvh, trivial⟩, ?_, ?_, ?_⟩
        · simp only [staticPathStep, habs', hres, ← P.EA_toForwardForest_rev i j t_d,
            Prod.mk.injEq, true_and]
          exact Bool.eq_iff_iff.mpr (by simp [hreach_iff])
        · unfold staticPathInv; rw [habs', hst]; exact ⟨hi1, h2', hi3, hi4⟩
        · rw [hMrev] at hcost; exact hcost.trans (by unfold staticPathUpperCharge; omega)
  | addLabel i ℓ =>
    obtain ⟨hi_lt, hnot⟩ := hv
    have hi_rev : (⟨n - 2 - i.val, by omega⟩ : Fin n).val + 1 < n := by dsimp only; omega
    have hnot_rev : ℓ ∉ P.rev.labels ⟨n - 2 - i.val, by omega⟩ := by
      rw [TemporalPathState.rev_labels]; simp only [hi_rev, ↓reduceDIte]
      have hidx : (⟨n - 2 - (n - 2 - i.val), by omega⟩ : Fin n) = i := by
        apply Fin.ext; dsimp only; omega
      simpa [hidx] using hnot
    have hnot_neg : -ℓ ∉ P.neg.labels i := by
      simp [hnot]
    have hnot_neg_rev : -ℓ ∉ P.neg.rev.labels ⟨n - 2 - i.val, by omega⟩ := by
      rw [TemporalPathState.rev_labels]; simp only [hi_rev, ↓reduceDIte]
      have hidx : (⟨n - 2 - (n - 2 - i.val), by omega⟩ : Fin n) = i := by
        apply Fin.ext; dsimp only; omega
      simpa [hidx] using hnot
    simp only [staticPathMethods, hi_lt, ↓reduceDIte]
    obtain ⟨hv1, hinv1, hst1, hc1⟩ := liftC1_spec (pathCopyAddLabel_spec P hi_lt ℓ hnot) e hi1
    let e1 := (staticPathLowerSpec n).clientState e (liftC1 (pathCopyAddLabel i ℓ))
    have he1_2 : e1.1.2 = e.1.2 := by dsimp only [e1]; rw [hst1]
    obtain ⟨hv2, hinv2, hst2, hc2⟩ :=
      liftC2_spec (pathCopyAddLabel_spec P.rev hi_rev ℓ hnot_rev) e1 (he1_2 ▸ hi2)
    let e2 := (staticPathLowerSpec n).clientState e1
      (liftC2 (pathCopyAddLabel ⟨n - 2 - i.val, by omega⟩ ℓ))
    have he2_3 : e2.2.1 = e.2.1 := by dsimp only [e2]; rw [hst2]; dsimp only [e1]; rw [hst1]
    obtain ⟨hv3, hinv3, hst3, hc3⟩ :=
      liftC3_spec (pathCopyAddLabel_spec P.neg hi_lt (-ℓ) hnot_neg) e2 (he2_3 ▸ hi3)
    let e3 := (staticPathLowerSpec n).clientState e2 (liftC3 (pathCopyAddLabel i (-ℓ)))
    have he3_4 : e3.2.2 = e.2.2 := by
      dsimp only [e3]; rw [hst3]; dsimp only [e2]; rw [hst2]; dsimp only [e1]; rw [hst1]
    obtain ⟨hv4, hinv4, hst4, hc4⟩ :=
      liftC4_spec (pathCopyAddLabel_spec P.neg.rev hi_rev (-ℓ) hnot_neg_rev) e3 (he3_4 ▸ hi4)
    have hst_all : (staticPathLowerSpec n).clientState e3
        (liftC4 (pathCopyAddLabel ⟨n - 2 - i.val, by omega⟩ (-ℓ))) =
        ((((pathCopyLowerSpec n).clientState e.1.1 (pathCopyAddLabel i ℓ),
           (pathCopyLowerSpec n).clientState e1.1.2
             (pathCopyAddLabel ⟨n - 2 - i.val, by omega⟩ ℓ)),
          ((pathCopyLowerSpec n).clientState e2.2.1 (pathCopyAddLabel i (-ℓ)),
           (pathCopyLowerSpec n).clientState e3.2.2
             (pathCopyAddLabel ⟨n - 2 - i.val, by omega⟩ (-ℓ))))) := by
      rw [hst4]; dsimp only [e3]; rw [hst3]; dsimp only [e2]; rw [hst2]; dsimp only [e1]; rw [hst1]
    have habs' : staticPathAbs ((staticPathLowerSpec n).clientState e3
        (liftC4 (pathCopyAddLabel ⟨n - 2 - i.val, by omega⟩ (-ℓ)))) = P.addLabel i ℓ :=
      habs_of_c1 (P.addLabel i ℓ) _ (by rw [hst_all]; exact hinv1)
    simp only [client_simps]
    change _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨hv1, hv2, hv3, hv4⟩, ?_, ?_, ?_⟩
    · simp only [staticPathStep, Prod.mk.injEq]
      exact ⟨habs'.symm, trivial⟩
    · unfold staticPathInv
      change pathCopyInv n (staticPathAbs ((staticPathLowerSpec n).clientState e3 _)) _ ∧ _
      rw [habs', hst_all]
      rw [P.rev_addLabel hi_lt ℓ, P.neg_addLabel i ℓ, P.neg.rev_addLabel hi_lt (-ℓ)]
      exact ⟨hinv1, by simpa [he1_2] using hinv2, by simpa [he2_3] using hinv3,
        by simpa [he3_4] using hinv4⟩
    · rw [hMrev] at hc2; rw [hMneg] at hc3; rw [hMnegrev] at hc4
      dsimp only [e1, e2, e3] at hc2 hc3 hc4
      have hlb := logBound_add_one_le P.totalLabels
      have h1 := one_le_logBound P.totalLabels
      unfold staticPathUpperCharge
      omega
  | delLabel i ℓ =>
    obtain ⟨hi_lt, hmem⟩ := hv
    have hi_rev : (⟨n - 2 - i.val, by omega⟩ : Fin n).val + 1 < n := by dsimp only; omega
    have hmem_rev : ℓ ∈ P.rev.labels ⟨n - 2 - i.val, by omega⟩ := by
      rw [TemporalPathState.rev_labels]; simp only [hi_rev, ↓reduceDIte]
      have hidx : (⟨n - 2 - (n - 2 - i.val), by omega⟩ : Fin n) = i := by
        apply Fin.ext; dsimp only; omega
      simpa [hidx] using hmem
    have hmem_neg : -ℓ ∈ P.neg.labels i := by
      rw [TemporalPathState.neg_labels]; exact Finset.mem_image.mpr ⟨ℓ, hmem, rfl⟩
    have hmem_neg_rev : -ℓ ∈ P.neg.rev.labels ⟨n - 2 - i.val, by omega⟩ := by
      rw [TemporalPathState.rev_labels]; simp only [hi_rev, ↓reduceDIte]
      have hidx : (⟨n - 2 - (n - 2 - i.val), by omega⟩ : Fin n) = i := by
        apply Fin.ext; dsimp only; omega
      rw [hidx, TemporalPathState.neg_labels]; exact Finset.mem_image.mpr ⟨ℓ, hmem, rfl⟩
    simp only [staticPathMethods, hi_lt, ↓reduceDIte]
    obtain ⟨hv1, hinv1, hst1, hc1⟩ := liftC1_spec (pathCopyDelLabel_spec P hi_lt ℓ hmem) e hi1
    let e1 := (staticPathLowerSpec n).clientState e (liftC1 (pathCopyDelLabel i ℓ))
    have he1_2 : e1.1.2 = e.1.2 := by dsimp only [e1]; rw [hst1]
    obtain ⟨hv2, hinv2, hst2, hc2⟩ :=
      liftC2_spec (pathCopyDelLabel_spec P.rev hi_rev ℓ hmem_rev) e1 (he1_2 ▸ hi2)
    let e2 := (staticPathLowerSpec n).clientState e1
      (liftC2 (pathCopyDelLabel ⟨n - 2 - i.val, by omega⟩ ℓ))
    have he2_3 : e2.2.1 = e.2.1 := by dsimp only [e2]; rw [hst2]; dsimp only [e1]; rw [hst1]
    obtain ⟨hv3, hinv3, hst3, hc3⟩ :=
      liftC3_spec (pathCopyDelLabel_spec P.neg hi_lt (-ℓ) hmem_neg) e2 (he2_3 ▸ hi3)
    let e3 := (staticPathLowerSpec n).clientState e2 (liftC3 (pathCopyDelLabel i (-ℓ)))
    have he3_4 : e3.2.2 = e.2.2 := by
      dsimp only [e3]; rw [hst3]; dsimp only [e2]; rw [hst2]; dsimp only [e1]; rw [hst1]
    obtain ⟨hv4, hinv4, hst4, hc4⟩ :=
      liftC4_spec (pathCopyDelLabel_spec P.neg.rev hi_rev (-ℓ) hmem_neg_rev) e3 (he3_4 ▸ hi4)
    have hst_all : (staticPathLowerSpec n).clientState e3
        (liftC4 (pathCopyDelLabel ⟨n - 2 - i.val, by omega⟩ (-ℓ))) =
        ((((pathCopyLowerSpec n).clientState e.1.1 (pathCopyDelLabel i ℓ),
           (pathCopyLowerSpec n).clientState e1.1.2
             (pathCopyDelLabel ⟨n - 2 - i.val, by omega⟩ ℓ)),
          ((pathCopyLowerSpec n).clientState e2.2.1 (pathCopyDelLabel i (-ℓ)),
           (pathCopyLowerSpec n).clientState e3.2.2
             (pathCopyDelLabel ⟨n - 2 - i.val, by omega⟩ (-ℓ))))) := by
      rw [hst4]; dsimp only [e3]; rw [hst3]; dsimp only [e2]; rw [hst2]; dsimp only [e1]; rw [hst1]
    have habs' : staticPathAbs ((staticPathLowerSpec n).clientState e3
        (liftC4 (pathCopyDelLabel ⟨n - 2 - i.val, by omega⟩ (-ℓ)))) = P.delLabel i ℓ :=
      habs_of_c1 (P.delLabel i ℓ) _ (by rw [hst_all]; exact hinv1)
    simp only [client_simps]
    refine ⟨⟨hv1, hv2, hv3, hv4⟩, ?_, ?_, ?_⟩
    · simp only [staticPathStep, Prod.mk.injEq]
      exact ⟨habs'.symm, trivial⟩
    · unfold staticPathInv
      change pathCopyInv n (staticPathAbs ((staticPathLowerSpec n).clientState e3 _)) _ ∧ _
      rw [habs', hst_all]
      rw [P.rev_delLabel hi_lt ℓ, P.neg_delLabel i ℓ, P.neg.rev_delLabel hi_lt (-ℓ)]
      exact ⟨hinv1, by simpa [he1_2] using hinv2, by simpa [he2_3] using hinv3,
        by simpa [he3_4] using hinv4⟩
    · rw [hMrev] at hc2; rw [hMneg] at hc3; rw [hMnegrev] at hc4
      dsimp only [e1, e2, e3] at hc2 hc3 hc4
      unfold staticPathUpperCharge; omega

/-- Verified 4-copy `Cslib.DataStructure.Refinement` for Theorem 1. -/
noncomputable def staticPathRefinement (n : ℕ) :
    Refinement (staticPathSpec n) (staticPathLowerSpec n) :=
  Refinement.ofFn (staticPathMethods n) (staticPathInv n) staticPathAbs
    (fun o hi hv => (staticPath_step_all o hi hv).1)
    (fun o hi hv => ⟨(staticPath_step_all o hi hv).2.1, (staticPath_step_all o hi hv).2.2.1⟩)

/-- Worst-case `O(log M)` `Module.ChargeBound` for `staticPathRefinement n`. -/
theorem staticPath_chargeBound (n : ℕ) :
    (staticPathRefinement n).toModule.ChargeBound
      (staticPathLowerCharge n) (staticPathUpperCharge (n := n)) :=
  (Refinement.Amortized.ofFn (M := staticPathRefinement n)
    (lower := staticPathLowerCharge n) (upper := staticPathUpperCharge (n := n))
    (potential := fun _ => 0) fun o hi hv => by
      dsimp only [staticPathRefinement, Refinement.ofFn] at hi hv ⊢
      simpa using (staticPath_step_all o hi hv).2.2.2).chargeBound

theorem staticPathRefinement_inv_iff {n : ℕ} {e} :
    (staticPathRefinement n).inv e ↔ staticPathInv n e := by
  unfold staticPathRefinement Refinement.ofFn; rfl

theorem staticPathRefinement_abs_eq {n : ℕ} {e} :
    (staticPathRefinement n).abs e = staticPathAbs e := by
  unfold staticPathRefinement Refinement.ofFn; rfl

/-! ### Explicit `O(n + M log L)` Construction (`main.tex:203, 256, 258`) -/

/-- Build a single copy's `AVLDictFamilyState` from `P : TemporalPathState n` using `avlOfList`. -/
noncomputable def buildPathCopyDict {n : ℕ} (P : TemporalPathState n) :
    AVLDictFamilyState (Fin n) ℤ where
  keys := Finset.univ
  trees i := avlOfList (P.labels i).toList
  valid _ := avlOfList_valid _
  empty_of_notMem i hi := (hi (Finset.mem_univ i)).elim
  cursor := .nil
  cursorValid := valid_nil

/-- Total construction cost for one copy (`n` slots + `M` Top Tree nodes + AVL build visits). -/
noncomputable def buildPathCopyCost {n : ℕ} (P : TemporalPathState n) : ℕ :=
  n + P.totalLabels + Finset.univ.sum (fun i : Fin n => avlOfListVisits (P.labels i).toList)

/-- Construct the full 4-copy initial state for `P : TemporalPathState n`. -/
noncomputable def buildStaticPath {n : ℕ} (P : TemporalPathState n) :
    (staticPathLowerSpec n).State :=
  (((WeightedRootedForest.ofAuxForest P.toForwardForest, buildPathCopyDict P),
    (WeightedRootedForest.ofAuxForest P.rev.toForwardForest, buildPathCopyDict P.rev)),
   ((WeightedRootedForest.ofAuxForest P.neg.toForwardForest, buildPathCopyDict P.neg),
    (WeightedRootedForest.ofAuxForest P.neg.rev.toForwardForest, buildPathCopyDict P.neg.rev)))

/-- Total 4-copy construction cost (`O(n + M log L)`). -/
noncomputable def buildStaticPathCost {n : ℕ} (P : TemporalPathState n) : ℕ :=
  buildPathCopyCost P + buildPathCopyCost P.rev +
    buildPathCopyCost P.neg + buildPathCopyCost P.neg.rev

theorem buildStaticPath_spec {n : ℕ} (P : TemporalPathState n) :
    staticPathInv n (buildStaticPath P) ∧
    staticPathAbs (buildStaticPath P) = P ∧
    staticPathSpace n (buildStaticPath P) ≤ 8 * P.totalLabels ∧
    buildStaticPathCost P ≤
      4 * n + 4 * P.totalLabels * (2 * Nat.log 2 (P.maxEdgeLabels + 1) + 1) := by
  have hcopy_inv : ∀ Q : TemporalPathState n,
      pathCopyInv n Q (WeightedRootedForest.ofAuxForest Q.toForwardForest,
        buildPathCopyDict Q) := by
    intro Q
    refine ⟨rfl, fun i => ?_⟩
    rw [AVLDictFamilyState.setAt_eq_elements]
    unfold buildPathCopyDict
    simp [avlOfList_elements]
  have habs : staticPathAbs (buildStaticPath P) = P := by
    ext i z
    unfold staticPathAbs buildStaticPath buildPathCopyDict
    simp only [AVLDictFamilyState.setAt_eq_elements, avlOfList_elements]
    by_cases hi : i.val + 1 < n
    · simp [hi]
    · simp [hi, P.labels_last_empty i (by omega)]
  have hinv : staticPathInv n (buildStaticPath P) := by
    unfold staticPathInv; rw [habs]
    exact ⟨hcopy_inv P, hcopy_inv P.rev, hcopy_inv P.neg, hcopy_inv P.neg.rev⟩
  have hspace : staticPathSpace n (buildStaticPath P) ≤ 8 * P.totalLabels := by
    dsimp only [staticPathSpace, buildStaticPath]
    have h1 := pathCopySpace_le n (hcopy_inv P)
    have h2 := pathCopySpace_le n (hcopy_inv P.rev)
    have h3 := pathCopySpace_le n (hcopy_inv P.neg)
    have h4 := pathCopySpace_le n (hcopy_inv P.neg.rev)
    rw [P.totalLabels_rev] at h2
    rw [P.totalLabels_neg] at h3
    rw [P.neg.totalLabels_rev, P.totalLabels_neg] at h4
    omega
  have hcopy_cost : ∀ Q : TemporalPathState n,
      buildPathCopyCost Q ≤ n + Q.totalLabels * (2 * Nat.log 2 (Q.maxEdgeLabels + 1) + 1) := by
    intro Q
    unfold buildPathCopyCost
    have hsum : Finset.univ.sum (fun i : Fin n => avlOfListVisits (Q.labels i).toList) ≤
        Q.totalLabels * (2 * Nat.log 2 (Q.maxEdgeLabels + 1)) := by
      rw [TemporalPathState.totalLabels_eq]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := avlOfListVisits_le (Q.labels i).toList
      rw [Finset.length_toList] at h1
      have h2 := Nat.log_mono_right (b := 2) (Nat.add_le_add_right (Q.card_le_maxEdgeLabels i) 1)
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2))
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hcost : buildStaticPathCost P ≤
      4 * n + 4 * P.totalLabels * (2 * Nat.log 2 (P.maxEdgeLabels + 1) + 1) := by
    unfold buildStaticPathCost
    have h1 := hcopy_cost P
    have h2 := hcopy_cost P.rev
    have h3 := hcopy_cost P.neg
    have h4 := hcopy_cost P.neg.rev
    rw [P.totalLabels_rev, P.maxEdgeLabels_rev] at h2
    rw [P.totalLabels_neg, P.maxEdgeLabels_neg] at h3
    rw [P.neg.totalLabels_rev, P.neg.maxEdgeLabels_rev, P.totalLabels_neg,
      P.maxEdgeLabels_neg] at h4
    rw [Nat.mul_assoc]
    omega
  exact ⟨hinv, habs, hspace, hcost⟩

/-- **Theorem 1 (`\label{thm:static_path}`, `main.tex:202-204`)**:
For any static temporal path on `n` vertices, `buildStaticPath` constructs in
`O(n + M log L)` time (`≤ 4n + 4M(2⌊log₂(L+1)⌋ + 1)`) a linear-space (`≤ 8M` tree/forest nodes)
data structure realizing `staticPathSpec n` on `staticPathLowerImpl n` with worst-case `O(log M)`
(`≤ 210 · (⌊log₂(M+1)⌋ + 1)`) time per EA query, LD query, reachability query, label insertion,
and label deletion. -/
theorem thm_static_path (n : ℕ) :
    (∀ P : TemporalPathState n,
      (staticPathRefinement n).toModule.rep P (buildStaticPath P) ∧
      staticPathSpace n (buildStaticPath P) ≤ 8 * P.totalLabels ∧
      buildStaticPathCost P ≤
        4 * n + 4 * P.totalLabels * (2 * Nat.log 2 (P.maxEdgeLabels + 1) + 1)) ∧
    (∀ e, staticPathInv n e → staticPathSpace n e ≤ 8 * (staticPathAbs e).totalLabels) ∧
    (staticPathRefinement n).toModule.ChargeBound
      (staticPathLowerCharge n) (staticPathUpperCharge (n := n)) ∧
    Bound ((staticPathRefinement n).toModule.realize (staticPathLowerImpl n))
      (total id) (staticPathUpperCharge (n := n)) := by
  refine ⟨fun P => ?_, fun e hi => ?_, staticPath_chargeBound n,
    Cslib.DataStructure.Module.ChargeBound.realize (staticPath_chargeBound n)
      (R := staticPathLowerImpl n) (staticPathLowerImpl_bound n)⟩
  · obtain ⟨hinv, habs, hspace, hcost⟩ := buildStaticPath_spec P
    exact ⟨⟨hinv, habs⟩, hspace, hcost⟩
  · unfold staticPathSpace
    obtain ⟨h1, h2, h3, h4⟩ := hi
    have hs1 := pathCopySpace_le n h1
    have hs2 := pathCopySpace_le n h2
    have hs3 := pathCopySpace_le n h3
    have hs4 := pathCopySpace_le n h4
    rw [(staticPathAbs e).totalLabels_rev] at hs2
    rw [(staticPathAbs e).totalLabels_neg] at hs3
    rw [(staticPathAbs e).neg.totalLabels_rev, (staticPathAbs e).totalLabels_neg] at hs4
    omega

end Papers.arxiv_2409_18750
