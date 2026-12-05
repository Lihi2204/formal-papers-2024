module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Mui, "Coalescence Probabilities of
   Cycle Products", arXiv:2409.01415, https://arxiv.org/abs/2409.01415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01415.BijectionCycle
public import Papers.arxiv_2409_01415.Defs
public import Mathlib.Data.Nat.Choose.Basic

import PaperLib.Combinatorics.Enumerative.Composition
import PaperLib.Combinatorics.LabeledTree.RootedPrufer
import PaperLib.GroupTheory.Perm.FirstReturn.Splicing
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Step 3 of the Cycle Bijection and Colored-Cycle Enumeration

This module completes the proof of Theorem 3.1 of Holden Mui,
*Coalescence Probabilities of Cycle Products* (`arXiv:2409.01415`), and deduces the exact counts of
$(s_1, \dots, s_r)$-colored and $r$-colored $n$-cycles:

- `lemma_bijectionstep3`: Prüfer-sequence and cycle-splicing bijection
  `WiredExitTreeStructure r s ≃ SeqAndCycle s`.
- `theorem_bijection`: the full three-step bijection
  `SeqColoredCycle (∑ i, s i) r s ≃ SeqAndCycle s`.
- `corollary_seqcoloredcycle_mul`, `corollary_seqcoloredcycle`: exact enumeration
  `Fintype.card (SeqColoredCycle n r s) = n! / (n - r + 1)`.
- `corollary_coloredcycle`: exact enumeration
  `Fintype.card (ColoredCycle n r) = Nat.choose (n - 1) (r - 1) * (n! / (n - r + 1))`.

## Main declarations

- `Papers.arxiv_2409_01415.lemma_bijectionstep3`: Step 3 bijection.
- `Papers.arxiv_2409_01415.theorem_bijection`: main bijection.
- `Papers.arxiv_2409_01415.corollary_seqcoloredcycle`: count of prescribed-multiplicity colored
  cycles.
- `Papers.arxiv_2409_01415.corollary_coloredcycle`: count of `r`-colored `n`-cycles.

## Source correspondence

- `main.tex`:
  - `\label{lemma:bijectionstep3}`: `lemma_bijectionstep3`.
  - `\label{theorem:bijection}`: `theorem_bijection`.
  - `\label{corollary:seqcoloredcycle}`: `corollary_seqcoloredcycle`.
  - `\label{corollary:coloredcycle}`: `corollary_coloredcycle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_01415

open Equiv Equiv.Perm Finset DirectedMultigraph

section Helpers

private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

private lemma finRotate_pow_zero {n : ℕ} [NeZero n] (k : Fin n) : (finRotate n ^ k.1) 0 = k := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero => exact Fin.ext rfl
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, ih (Nat.lt_of_succ_lt hm), finRotate_apply]
    exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hm])

private lemma permCongr_pow_apply {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (k : ℕ) (x : β) :
    ((e.permCongr σ) ^ k) x = e ((σ ^ k) (e.symm x)) := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; simp

end Helpers

section Step3

private def exitLabelEquiv {r : ℕ} {s : Fin r → ℕ} (D : DegreeDigraph r s)
    (π : D.graph.ExitOrdering) : ((i : Fin r) × Fin (s i)) ≃ Fin (∑ i, s i) where
  toFun x := (π x.1 (Fin.cast (D.outdeg_eq x.1).symm x.2)).1
  invFun e := ⟨D.graph.src e, Fin.cast (D.outdeg_eq (D.graph.src e))
    ((π (D.graph.src e)).symm ⟨e, (D.graph.mem_outEdges _ e).mpr rfl⟩)⟩
  left_inv x := by
    rcases x with ⟨u, j⟩
    have hsrc : D.graph.src (π u (Fin.cast (D.outdeg_eq u).symm j)).1 = u :=
      (D.graph.mem_outEdges u _).mp (π u _).2
    have hcongr : ∀ {u₁ u₂ : Fin r} (h : u₁ = u₂)
        (a : Fin (D.graph.outdeg u₁)) (b : Fin (D.graph.outdeg u₂)),
        (π u₁ a).1 = (π u₂ b).1 →
          (⟨u₁, Fin.cast (D.outdeg_eq u₁) a⟩ : (i : Fin r) × Fin (s i)) =
            ⟨u₂, Fin.cast (D.outdeg_eq u₂) b⟩ := by
      rintro u₁ _ rfl a b hab; have heq := (π u₁).injective (Subtype.ext hab); subst heq; rfl
    dsimp only
    exact (hcongr hsrc _ (Fin.cast (D.outdeg_eq u).symm j)
      (congrArg Subtype.val ((π _).apply_symm_apply _))).trans (by simp)
  right_inv e := by simp

private theorem exitLabelEquiv_relabel {r : ℕ} {s : Fin r → ℕ} (D : DegreeDigraph r s)
    (π : D.graph.ExitOrdering) (g : Equiv.Perm (Fin (∑ i, s i)))
    (x : (i : Fin r) × Fin (s i)) :
    exitLabelEquiv (relabelDigraph g D) (relabelExitOrder g π) x = g (exitLabelEquiv D π x) :=
  rfl

private noncomputable def finEquivSigma {r : ℕ} (s : Fin r → ℕ) :
    Fin (∑ i, s i) ≃ (i : Fin r) × Fin (s i) :=
  (finCastEquiv (by simp [Fintype.card_sigma])).trans
    (Fintype.equivFin ((i : Fin r) × Fin (s i))).symm

private def lastColorElem {r : ℕ} {s : Fin r → ℕ} (hs : ∀ i : Fin r, 1 ≤ s i) (u : Fin r) :
    (i : Fin r) × Fin (s i) :=
  ⟨u, ⟨s u - 1, Nat.sub_lt (hs u) Nat.one_pos⟩⟩

private theorem lastColorElem_injective {r : ℕ} {s : Fin r → ℕ} (hs : ∀ i : Fin r, 1 ≤ s i) :
    Function.Injective (lastColorElem hs) := fun _ _ h ↦ congrArg Sigma.fst h

private theorem exitLabelEquiv_lastColorElem {r : ℕ} {s : Fin r → ℕ} (hs : ∀ i : Fin r, 1 ≤ s i)
    (D : DegreeDigraph r s) (π : D.graph.ExitOrdering) (u : Fin r) :
    exitLabelEquiv D π (lastColorElem hs u) =
      D.graph.lastExit π u (D.outdeg_pos hs u) := by
  dsimp only [exitLabelEquiv, lastColorElem, lastExit_def, Equiv.coe_fn_mk]
  congr 2; refine Fin.ext ?_; simp only [Fin.val_cast, D.outdeg_eq u]

private noncomputable def seqAndCycleOfParentAndPerm {r : ℕ} {s : Fin r → ℕ}
    (hs : ∀ i : Fin r, 1 ≤ s i) (v : Fin r) (p : Fin r → Fin r)
    (hp : p v = v ∧ ∀ u : Fin r, ∃ k, p^[k] u = v)
    (σS : Equiv.Perm ((i : Fin r) × Fin (s i))) (hσS : TauCeti.orbitCount σS = 1)
    (hp_eq : ∀ u : Fin r, u ≠ v → p u = (σS (lastColorElem hs u)).1)
    (hacyc : ∀ x : (i : Fin r) × Fin (s i),
      ¬ Relation.TransGen (fun a b : (i : Fin r) × Fin (s i) ↦ a.1 ≠ v ∧ p a.1 = b.1) x x) :
    SeqAndCycle s := by
  classical
  have _ : Nonempty (Fin r) := ⟨v⟩
  let S := (i : Fin r) × Fin (s i)
  let Ttree := (SimpleGraph.rootedTreeEquivParentMap v).symm ⟨p, hp.1, hp.2⟩
  let peel : Fin (r - 1) ≃ {u : Fin r // u ≠ v} :=
    (finCastEquiv (by simp)).trans
      (SimpleGraph.rootedTreePeelLeafEquiv (Fin r) ⟨(v, Ttree.1), Ttree.2⟩)
  let domEmb : {u : Fin r // u ≠ v} ↪ S :=
    ⟨fun u ↦ lastColorElem hs u.1, fun _ _ h ↦ Subtype.ext (lastColorElem_injective hs h)⟩
  let seq : Fin (r - 1) ↪ S := (peel.toEmbedding.trans domEmb).trans σS.toEmbedding
  let Tset : Finset S := Finset.univ.image domEmb
  let Aset : Finset S := Finset.univ.image seq
  have hAset_eq : Aset = Tset.map σS.toEmbedding := by
    ext x; simp only [Aset, Tset, seq, domEmb, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨lastColorElem hs (peel k).1, ⟨peel k, rfl⟩, hk⟩,
      fun ⟨_, ⟨u, rfl⟩, hx⟩ ↦ ⟨peel.symm u, by simp [hx]⟩⟩
  let f : Tset ≃ Aset :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨σS x, by rw [hAset_eq]; exact Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨σS.symm y, by
        rw [hAset_eq, Finset.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; simpa using hx⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (σS.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (σS.apply_symm_apply y) }
  have hf_acyc : IsAcyclicPartialBij f := by
    have hstep : ∀ x y : S, PartialBijStep f x y → x.1 ≠ v ∧ p x.1 = y.1 := by
      rintro x y ⟨hx, rfl⟩; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨u.2, hp_eq u.1 u.2⟩
    intro x hcyc
    suffices ∀ y : S, Relation.TransGen (PartialBijStep f) x y →
        Relation.TransGen (fun a b : S ↦ a.1 ≠ v ∧ p a.1 = b.1) x y from
      hacyc x (this x hcyc)
    intro y h; induction h with
    | single hs => exact Relation.TransGen.single (hstep _ _ hs)
    | tail _ hs ih => exact Relation.TransGen.tail ih (hstep _ _ hs)
  let complEqv : {x : S // x ∉ Aset} ≃ {x : S // x ∉ Set.range seq} :=
    Equiv.subtypeEquivRight fun x ↦ not_congr (by simp [Aset])
  let cyc0 := splicingCycleEquiv f hf_acyc ⟨σS, fun _ ↦ rfl, hσS⟩
  exact ⟨seq, complEqv.permCongr cyc0.1, by rw [Equiv.orbitCount_permCongr]; exact cyc0.2⟩

private lemma wiredExitTree_parent_reaches {r : ℕ} {s : Fin r → ℕ}
    (W : LabeledWiredExitTree r s) (u : Fin r) :
    ∃ k, (fun w : Fin r ↦ if w = W.root then W.root else
      W.digraph.graph.tgt (W.digraph.graph.lastExit W.exitOrder w (W.outdeg_pos w)))^[k] u =
      W.root := by
  let p : Fin r → Fin r := fun w ↦ if w = W.root then W.root else
    W.digraph.graph.tgt (W.digraph.graph.lastExit W.exitOrder w (W.outdeg_pos w))
  suffices ∀ a b : Fin r,
      W.digraph.graph.ReachesIn (W.digraph.graph.lastExits W.outdeg_pos W.exitOrder W.root) a b →
      (∃ k, p^[k] b = W.root) → ∃ k, p^[k] a = W.root from
    this u W.root (W.isInArborescence_lastExits.2.2 u) ⟨0, rfl⟩
  intro a b h; induction h with
  | refl => exact fun h ↦ h
  | @tail c d _ hcd ih =>
    rintro ⟨k, hk⟩; obtain ⟨e, he, hsc, htd⟩ := hcd
    have hcv : c ≠ W.root := hsc ▸ W.isInArborescence_lastExits.1 e he
    have he_eq : e = W.digraph.graph.lastExit W.exitOrder c (W.outdeg_pos c) :=
      (W.isInArborescence_lastExits.2.1 c hcv).unique ⟨he, hsc⟩
        ⟨(W.digraph.graph.mem_lastExits W.outdeg_pos W.exitOrder W.root _).mpr ⟨c, hcv, rfl⟩,
          W.digraph.graph.src_lastExit _ _ _⟩
    have hpc : p c = d := by simp only [p, hcv, ↓reduceIte, ← he_eq, htd]
    exact ih ⟨k + 1, by rw [Function.iterate_succ_apply, hpc, hk]⟩

private noncomputable def wiredExitTreeToSeqAndCycle {r : ℕ} {s : Fin r → ℕ}
    (hs : ∀ i : Fin r, 1 ≤ s i) (W : LabeledWiredExitTree r s) : SeqAndCycle s :=
  let φ := exitLabelEquiv W.digraph W.exitOrder
  let σS := φ.symm.permCongr (W.digraph.graph.permOfWiring W.wiring)
  let v := W.root
  let p : Fin r → Fin r := fun u ↦ if u = v then v else
    W.digraph.graph.tgt (W.digraph.graph.lastExit W.exitOrder u (W.outdeg_pos u))
  have hp_eq : ∀ u : Fin r, u ≠ v → p u = (σS (lastColorElem hs u)).1 := fun u huv ↦ by
    simp only [p, huv, ↓reduceIte, σS, Equiv.permCongr_apply, Equiv.symm_symm]
    rw [exitLabelEquiv_lastColorElem hs W.digraph W.exitOrder u]
    exact W.digraph.graph.tgt_eq_src_permOfWiring W.wiring _
  have hacyc : ∀ x : (i : Fin r) × Fin (s i),
      ¬ Relation.TransGen (fun a b : (i : Fin r) × Fin (s i) ↦ a.1 ≠ v ∧ p a.1 = b.1) x x := by
    have hstep : ∀ a b : (i : Fin r) × Fin (s i), a.1 ≠ v ∧ p a.1 = b.1 →
        ∃ e ∈ W.digraph.graph.lastExits W.outdeg_pos W.exitOrder v,
          W.digraph.graph.src e = a.1 ∧ W.digraph.graph.tgt e = b.1 := by
      rintro a b ⟨hav, hpab⟩
      let e := W.digraph.graph.lastExit W.exitOrder a.1 (W.outdeg_pos a.1)
      refine ⟨e, (W.digraph.graph.mem_lastExits W.outdeg_pos W.exitOrder v e).mpr ⟨a.1, hav, rfl⟩,
        W.digraph.graph.src_lastExit _ _ _, ?_⟩
      rw [← hpab]; simp only [p, hav, ↓reduceIte]; rfl
    intro x hcyc
    suffices ∀ y : (i : Fin r) × Fin (s i),
        Relation.TransGen (fun a b : (i : Fin r) × Fin (s i) ↦ a.1 ≠ v ∧ p a.1 = b.1) x y →
        Relation.TransGen (fun a b ↦
          ∃ e ∈ W.digraph.graph.lastExits W.outdeg_pos W.exitOrder v,
            W.digraph.graph.src e = a ∧ W.digraph.graph.tgt e = b) x.1 y.1 from
      ((W.digraph.graph.isInArborescence_iff_no_cycle v _).mp
        W.isInArborescence_lastExits).2.2 x.1 (this x hcyc)
    intro y h; induction h with
    | single hs => exact Relation.TransGen.single (hstep _ _ hs)
    | tail _ hs ih => exact Relation.TransGen.tail ih (hstep _ _ hs)
  seqAndCycleOfParentAndPerm hs v p ⟨by simp [p], wiredExitTree_parent_reaches W⟩ σS
    (by rw [Equiv.orbitCount_permCongr]; exact W.isSingleCycle_wiring) hp_eq hacyc

private theorem wiredExitTreeToSeqAndCycle_invariant {r : ℕ} {s : Fin r → ℕ}
    (hs : ∀ i : Fin r, 1 ≤ s i) (g : Equiv.Perm (Fin (∑ i, s i)))
    (W : LabeledWiredExitTree r s) :
    wiredExitTreeToSeqAndCycle hs (relabelWiredExitTree g W) =
      wiredExitTreeToSeqAndCycle hs W := by
  let W' := relabelWiredExitTree g W
  let φ := exitLabelEquiv W.digraph W.exitOrder
  let φ' := exitLabelEquiv W'.digraph W'.exitOrder
  have hφ' : φ' = φ.trans g := Equiv.ext fun x ↦ exitLabelEquiv_relabel W.digraph W.exitOrder g x
  have hσS_eq : φ'.symm.permCongr (W'.digraph.graph.permOfWiring W'.wiring) =
      φ.symm.permCongr (W.digraph.graph.permOfWiring W.wiring) := by
    change φ'.symm.permCongr
      ((relabelGraph g W.digraph.graph).permOfWiring (relabelWiring g W.wiring)) = _
    rw [permOfWiring_relabelWiring]
    exact Equiv.ext fun x ↦ by simp [hφ', Equiv.permCongr_apply]
  have hp_eq : (fun u : Fin r ↦ if u = W'.root then W'.root else
        W'.digraph.graph.tgt (W'.digraph.graph.lastExit W'.exitOrder u (W'.outdeg_pos u))) =
      (fun u : Fin r ↦ if u = W.root then W.root else
        W.digraph.graph.tgt (W.digraph.graph.lastExit W.exitOrder u (W.outdeg_pos u))) := by
    funext u; by_cases hu : u = W.root
    · have h1 : (if u = W'.root then W'.root else
          W'.digraph.graph.tgt (W'.digraph.graph.lastExit W'.exitOrder u (W'.outdeg_pos u))) =
          W'.root := ite_eq_left_iff.mpr fun h ↦ absurd hu h
      have h2 : (if u = W.root then W.root else
          W.digraph.graph.tgt (W.digraph.graph.lastExit W.exitOrder u (W.outdeg_pos u))) =
          W.root := ite_eq_left_iff.mpr fun h ↦ absurd hu h
      exact h1.trans h2.symm
    · have hu' : u ≠ W'.root := hu
      simp only [hu, hu', ↓reduceIte]
      have hlast : W'.digraph.graph.lastExit W'.exitOrder u (W'.outdeg_pos u) =
          g (W.digraph.graph.lastExit W.exitOrder u (W.outdeg_pos u)) :=
        (exitLabelEquiv_lastColorElem hs (relabelDigraph g W.digraph)
          (relabelExitOrder g W.exitOrder) u).symm.trans
          ((exitLabelEquiv_relabel W.digraph W.exitOrder g (lastColorElem hs u)).trans
            (congrArg g (exitLabelEquiv_lastColorElem hs W.digraph W.exitOrder u)))
      rw [hlast]
      change W.digraph.graph.tgt
        (g.symm (g (W.digraph.graph.lastExit W.exitOrder u (W.outdeg_pos u)))) =
        W.digraph.graph.tgt (W.digraph.graph.lastExit W.exitOrder u (W.outdeg_pos u))
      rw [g.symm_apply_apply]
  dsimp only [wiredExitTreeToSeqAndCycle]
  congr 1

private noncomputable def seqAndCyclePruferTree {r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (X : SeqAndCycle s) : {p : Fin r × SimpleGraph (Fin r) // p.2.IsTree} :=
  have _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
  (SimpleGraph.rootedTreeEquivPruferSeq (Fin r)).symm
    (fun k : Fin (Fintype.card (Fin r) - 1) ↦ (X.seq (Fin.cast (by simp) k)).1)

private noncomputable def seqAndCycleSplicedPerm {r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) (X : SeqAndCycle s) :
    {σ : Equiv.Perm ((i : Fin r) × Fin (s i)) //
      (∀ u : {u : Fin r // u ≠ (seqAndCyclePruferTree hr X).1.1},
        σ (lastColorElem hs u.1) =
          X.seq (((finCastEquiv (by simp)).trans
            (SimpleGraph.rootedTreePeelLeafEquiv (Fin r) (seqAndCyclePruferTree hr X))).symm u)) ∧
      (∀ (x : (i : Fin r) × Fin (s i)) (hx : x ∉ Set.range X.seq)
          (hxA : x ∉ Finset.univ.image X.seq),
        (σ.firstReturn (· ∉ Finset.univ.image X.seq) ⟨x, hxA⟩).1 = (X.cyc ⟨x, hx⟩).1) ∧
      TauCeti.orbitCount σ = 1 ∧
      (∀ (σ' : Equiv.Perm ((i : Fin r) × Fin (s i))),
        (∀ u : {u : Fin r // u ≠ (seqAndCyclePruferTree hr X).1.1},
          σ' (lastColorElem hs u.1) =
            X.seq (((finCastEquiv (by simp)).trans
              (SimpleGraph.rootedTreePeelLeafEquiv (Fin r) (seqAndCyclePruferTree hr X))).symm u)) →
        (∀ (x : (i : Fin r) × Fin (s i)) (hx : x ∉ Set.range X.seq)
            (hxA : x ∉ Finset.univ.image X.seq),
          (σ'.firstReturn (· ∉ Finset.univ.image X.seq) ⟨x, hxA⟩).1 = (X.cyc ⟨x, hx⟩).1) →
        TauCeti.orbitCount σ' = 1 →
        σ' = σ)} := by
  classical
  have _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
  let S := (i : Fin r) × Fin (s i)
  let c' : Fin (Fintype.card (Fin r) - 1) → Fin r := fun k ↦ (X.seq (Fin.cast (by simp) k)).1
  let Ttree := seqAndCyclePruferTree hr X
  let v : Fin r := Ttree.1.1
  let peel' : Fin (r - 1) ≃ {u : Fin r // u ≠ v} :=
    (finCastEquiv (by simp)).trans (SimpleGraph.rootedTreePeelLeafEquiv (Fin r) Ttree)
  have hpeel'_par : ∀ k : Fin (r - 1), Ttree.2.rootParent v (peel' k).1 = (X.seq k).1 := fun k ↦
    (SimpleGraph.rootParent_rootedTreePeelLeafEquiv (Fin r) Ttree (Fin.cast (by simp) k)).trans
      (congrFun ((SimpleGraph.rootedTreeEquivPruferSeq (Fin r)).right_inv c')
        (Fin.cast (by simp) k))
  let domEmb : {u : Fin r // u ≠ v} ↪ S :=
    ⟨fun u ↦ lastColorElem hs u.1, fun _ _ h ↦ Subtype.ext (lastColorElem_injective hs h)⟩
  let Tset : Finset S := Finset.univ.image domEmb
  let Aset : Finset S := Finset.univ.image X.seq
  let toDom : {u : Fin r // u ≠ v} ≃ Tset :=
    { toFun := fun u ↦ ⟨domEmb u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
      invFun := fun x ↦ Classical.choose (Finset.mem_image.mp x.2)
      left_inv := fun u ↦ domEmb.injective
        (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩ : domEmb u ∈ Tset))).2
      right_inv := fun x ↦ Subtype.ext
        (Classical.choose_spec (Finset.mem_image.mp x.2)).2 }
  let toImg : Fin (r - 1) ≃ Aset :=
    { toFun := fun k ↦ ⟨X.seq k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
      invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.2)
      left_inv := fun k ↦ X.seq.injective
        (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩ : X.seq k ∈ Aset))).2
      right_inv := fun y ↦ Subtype.ext
        (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
  let f : Tset ≃ Aset := (toDom.symm.trans peel'.symm).trans toImg
  have hf_apply : ∀ u : {u : Fin r // u ≠ v},
      (f ⟨domEmb u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩).1 = X.seq (peel'.symm u) :=
    fun u ↦ congrArg (fun z ↦ (toImg (peel'.symm z)).1) (toDom.left_inv u)
  have hf_acyc : IsAcyclicPartialBij f := by
    have hstep : ∀ x y : S, PartialBijStep f x y →
        ∃ u : {u : Fin r // u ≠ v}, x.1 = u.1 ∧ y.1 = Ttree.2.rootParent v u.1 := by
      rintro x y ⟨hx, rfl⟩; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨u, rfl, ?_⟩
      rw [hf_apply u, ← hpeel'_par (peel'.symm u), peel'.apply_symm_apply]
    intro x hcyc
    suffices ∀ y : S, Relation.TransGen (PartialBijStep f) x y →
        ∃ k, 0 < k ∧ (Ttree.2.rootParent v)^[k] x.1 = y.1 ∧ x.1 ≠ v by
      obtain ⟨k, hk, hiter, hxv⟩ := this x hcyc
      have hdist : ∀ m, 0 < m →
          Ttree.1.2.dist ((Ttree.2.rootParent v)^[m] x.1) v + 1 ≤ Ttree.1.2.dist x.1 v := by
        intro m hm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        induction d with
        | zero =>
          rw [Function.iterate_one, Ttree.2.dist_rootParent_add_one hxv]
        | succ d ih =>
          have ih' := ih (Nat.succ_pos d)
          rw [Nat.succ_eq_add_one] at ih'
          rw [Function.iterate_succ_apply']
          by_cases hzv : (Ttree.2.rootParent v)^[d + 1] x.1 = v
          · rw [hzv, Ttree.2.rootParent_self, SimpleGraph.dist_self]
            omega
          · have hd := Ttree.2.dist_rootParent_add_one hzv
            omega
      have := hdist k hk
      rw [hiter] at this
      omega
    intro y h; induction h with
    | single hs =>
      obtain ⟨u, hxu, hyu⟩ := hstep _ _ hs
      exact ⟨1, Nat.one_pos, by simp [hxu, hyu], hxu ▸ u.2⟩
    | tail _ hs ih =>
      obtain ⟨k, hk, hiter, hxv⟩ := ih; obtain ⟨u, hxu, hyu⟩ := hstep _ _ hs
      exact ⟨k + 1, Nat.succ_pos k,
        by rw [Function.iterate_succ_apply', hiter, hxu, hyu], hxv⟩
  let complEqv : {x : S // x ∉ Aset} ≃ {x : S // x ∉ Set.range X.seq} :=
    Equiv.subtypeEquivRight fun x ↦ not_congr (by simp [Aset])
  let σS_sub := (splicingCycleEquiv f hf_acyc).symm
    ⟨complEqv.symm.permCongr X.cyc, by rw [Equiv.orbitCount_permCongr]; exact X.isSingleCycle⟩
  refine ⟨σS_sub.1, fun u ↦ ?_, fun x hx hxA ↦ ?_, σS_sub.2.2, fun σ' hσ_ext hσ_ret hσ_orb ↦ ?_⟩
  · have hmem : lastColorElem hs u.1 ∈ Tset := Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    exact (σS_sub.2.1 ⟨lastColorElem hs u.1, hmem⟩).trans (hf_apply u)
  · have hret : σS_sub.1.firstReturn (· ∉ Aset) = complEqv.symm.permCongr X.cyc :=
      Equiv.Perm.firstReturn_compl_splicingPerm f hf_acyc _
    exact congrArg (fun p : Equiv.Perm {a : S // a ∉ Aset} ↦ (p ⟨x, hxA⟩).1) hret
  · have hsub_ext : ∀ x : Tset, σ' x.1 = (f x).1 := by
      rintro ⟨x, hx⟩; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hσ_ext u).trans (hf_apply u).symm
    have hcyc_eq : (splicingCycleEquiv f hf_acyc) ⟨σ', hsub_ext, hσ_orb⟩ =
        ⟨complEqv.symm.permCongr X.cyc,
          by rw [Equiv.orbitCount_permCongr]; exact X.isSingleCycle⟩ := by
      refine Subtype.ext (Equiv.ext fun ⟨x, hxA⟩ ↦ Subtype.ext ?_)
      have hx : x ∉ Set.range X.seq := by simpa [Aset] using hxA
      exact hσ_ret x hx hxA
    exact congrArg (fun w ↦ w.1)
      (((splicingCycleEquiv f hf_acyc).symm_apply_apply
        ⟨σ', hsub_ext, hσ_orb⟩).symm.trans
        (congrArg (splicingCycleEquiv f hf_acyc).symm hcyc_eq))

private noncomputable def seqAndCycleToWiredExitTree {r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) (X : SeqAndCycle s) :
    LabeledWiredExitTree r s := by
  classical
  have _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
  let S := (i : Fin r) × Fin (s i)
  let Ttree := seqAndCyclePruferTree hr X
  let v : Fin r := Ttree.1.1
  let peel' : Fin (r - 1) ≃ {u : Fin r // u ≠ v} :=
    (finCastEquiv (by simp)).trans (SimpleGraph.rootedTreePeelLeafEquiv (Fin r) Ttree)
  have hpeel'_par : ∀ k : Fin (r - 1), Ttree.2.rootParent v (peel' k).1 = (X.seq k).1 := fun k ↦
    (SimpleGraph.rootParent_rootedTreePeelLeafEquiv (Fin r) Ttree (Fin.cast (by simp) k)).trans
      (congrFun ((SimpleGraph.rootedTreeEquivPruferSeq (Fin r)).right_inv _)
        (Fin.cast (by simp) k))
  let σS_pack := seqAndCycleSplicedPerm hr hs X
  let σS : Equiv.Perm S := σS_pack.1
  have hσS_f := σS_pack.2.1
  have hσS_orbit := σS_pack.2.2.2.1
  let e₀ := finEquivSigma s
  let σE : Equiv.Perm (Fin (∑ i, s i)) := e₀.symm.permCongr σS
  let G : DirectedMultigraph (Fin r) (Fin (∑ i, s i)) :=
    { src := fun e ↦ (e₀ e).1
      tgt := fun e ↦ (σS (e₀ e)).1 }
  have hsigma_eq : ∀ {a b : S}, a.1 = b.1 → a.2.1 = b.2.1 → a = b := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ rfl hj; exact congrArg (Sigma.mk i₁) (Fin.ext hj)
  have houtdeg : ∀ i : Fin r, G.outdeg i = s i := fun i ↦ by
    rw [G.outdeg_def]
    refine (Finset.card_bij
      (fun e he ↦ Fin.cast (congrArg s ((G.mem_outEdges i e).mp he)) (e₀ e).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun e₁ he₁ e₂ he₂ h ↦ e₀.injective (hsigma_eq
        (((G.mem_outEdges i e₁).mp he₁).trans ((G.mem_outEdges i e₂).mp he₂).symm)
        (congrArg Fin.val h)))
      (fun j _ ↦ ⟨e₀.symm ⟨i, j⟩, (G.mem_outEdges i _).mpr (by dsimp only [G]; simp),
        Fin.ext (congrArg (fun p : S ↦ p.2.1) (e₀.apply_symm_apply ⟨i, j⟩))⟩)).trans
      (Fintype.card_fin (s i))
  have hindeg : ∀ i : Fin r, G.indeg i = s i := fun i ↦ by
    rw [G.indeg_def]
    refine (Finset.card_bij
      (fun e he ↦ Fin.cast (congrArg s ((G.mem_inEdges i e).mp he)) (σS (e₀ e)).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun e₁ he₁ e₂ he₂ h ↦ e₀.injective (σS.injective (hsigma_eq
        (((G.mem_inEdges i e₁).mp he₁).trans ((G.mem_inEdges i e₂).mp he₂).symm)
        (congrArg Fin.val h))))
      (fun j _ ↦ ⟨e₀.symm (σS.symm ⟨i, j⟩),
        (G.mem_inEdges i _).mpr (by dsimp only [G]; simp),
        Fin.ext (congrArg (fun p : S ↦ p.2.1)
          ((congrArg σS (e₀.apply_symm_apply _)).trans (σS.apply_symm_apply ⟨i, j⟩)))⟩)).trans
      (Fintype.card_fin (s i))
  let D : DegreeDigraph r s := ⟨G, hindeg, houtdeg⟩
  let w : G.Wiring := (G.wiringEquivPerm).symm ⟨σE, fun e ↦ by simp [G, σE, Equiv.permCongr_apply]⟩
  have hw_perm : G.permOfWiring w = σE :=
    (G.wiringEquivPerm_apply_coe w).symm.trans
      (congrArg Subtype.val ((G.wiringEquivPerm).apply_symm_apply _))
  have hw_cyc : TauCeti.orbitCount (G.permOfWiring w) = 1 := by
    rw [hw_perm, Equiv.orbitCount_permCongr]; exact hσS_orbit
  let π : G.ExitOrdering := fun i ↦
    { toFun := fun j ↦ ⟨e₀.symm ⟨i, Fin.cast (D.outdeg_eq i) j⟩,
        (G.mem_outEdges i _).mpr (by dsimp only [G]; simp)⟩
      invFun := fun e ↦
        have hs' : (e₀ e.1).1 = i := (G.mem_outEdges i e.1).mp e.2
        Fin.cast (D.outdeg_eq i).symm (Fin.cast (congrArg s hs') (e₀ e.1).2)
      left_inv := fun j ↦
        Fin.ext (congrArg (fun p : S ↦ p.2.1) (e₀.apply_symm_apply ⟨i, Fin.cast (D.outdeg_eq i) j⟩))
      right_inv := fun e ↦ Subtype.ext <| by
        dsimp only
        have hs' : (e₀ e.1).1 = i := (G.mem_outEdges i e.1).mp e.2
        have heq : (⟨i, Fin.cast (D.outdeg_eq i)
            (Fin.cast (D.outdeg_eq i).symm (Fin.cast (congrArg s hs') (e₀ e.1).2))⟩ : S) =
            e₀ e.1 :=
          hsigma_eq hs'.symm (by simp)
        rw [heq, e₀.symm_apply_apply] }
  have hpos := D.outdeg_pos hs
  have harb : G.IsInArborescence v (G.lastExits hpos π v) := by
    rw [G.isInArborescence_iff_card_and_reaches]
    refine ⟨?_, fun u ↦ ?_⟩
    · rw [lastExits_def, Finset.card_image_of_injective _ (fun u₁ u₂ h ↦ by
        have hs1 := G.src_lastExit π u₁ (hpos u₁)
        have hs2 := G.src_lastExit π u₂ (hpos u₂)
        rw [h] at hs1; exact hs1.symm.trans hs2), Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ]
      have hrv : 1 ≤ Fintype.card (Fin r) := by simp [hr]
      omega
    · suffices ∀ k (w : Fin r), (Ttree.2.rootParent v)^[k] w = v →
          G.ReachesIn (G.lastExits hpos π v) w v from this _ u (Ttree.2.iterate_rootParent_dist v u)
      intro k; induction k with
      | zero => intro w hw; change w = v at hw; subst hw; exact ReachesIn.refl G _ _
      | succ k ih =>
        intro w hw; rw [Function.iterate_succ_apply] at hw
        by_cases hwv : w = v
        · subst hwv; exact ReachesIn.refl G _ _
        · have hp_par : Ttree.2.rootParent v w =
              G.tgt (G.lastExit π w (hpos w)) := by
            have hlast : G.lastExit π w (hpos w) = e₀.symm (lastColorElem hs w) := by
              rw [lastExit_def]; dsimp only [π, Equiv.coe_fn_mk, lastColorElem]
              congr 2; exact Fin.ext (by simp [houtdeg w])
            rw [hlast]; dsimp only [G]; rw [e₀.apply_symm_apply, hσS_f ⟨w, hwv⟩,
              ← hpeel'_par (peel'.symm ⟨w, hwv⟩), peel'.apply_symm_apply]
          have hreach1 : G.ReachesIn (G.lastExits hpos π v) w (Ttree.2.rootParent v w) :=
            Relation.ReflTransGen.single ⟨G.lastExit π w (hpos w),
              (G.mem_lastExits hpos π v _).mpr ⟨w, hwv, rfl⟩,
              G.src_lastExit π w (hpos w), hp_par.symm⟩
          exact ReachesIn.trans hreach1 (ih _ hw)
  exact ⟨D, v, w, π, hw_cyc, hpos, harb⟩

private theorem seqAndCycleToWiredExitTree_root {r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) (X : SeqAndCycle s) :
    (seqAndCycleToWiredExitTree hr hs X).root = (seqAndCyclePruferTree hr X).1.1 :=
  rfl

private theorem seqAndCycleToWiredExitTree_permOfWiring {r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) (X : SeqAndCycle s) :
    (finEquivSigma s).permCongr
      ((seqAndCycleToWiredExitTree hr hs X).digraph.graph.permOfWiring
        (seqAndCycleToWiredExitTree hr hs X).wiring) =
      (seqAndCycleSplicedPerm hr hs X).1 := by
  let W := seqAndCycleToWiredExitTree hr hs X
  have hw : W.digraph.graph.permOfWiring W.wiring =
      (finEquivSigma s).symm.permCongr (seqAndCycleSplicedPerm hr hs X).1 := by
    dsimp only [W, seqAndCycleToWiredExitTree]
    exact (W.digraph.graph.wiringEquivPerm_apply_coe _).symm.trans
      (congrArg Subtype.val ((W.digraph.graph.wiringEquivPerm).apply_symm_apply _))
  rw [hw]
  exact Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply]

private theorem seqAndCycleToWiredExitTree_exitOrder {r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) (X : SeqAndCycle s)
    (u : Fin r) (j : Fin ((seqAndCycleToWiredExitTree hr hs X).digraph.graph.outdeg u)) :
    ((seqAndCycleToWiredExitTree hr hs X).exitOrder u j).1 =
      (finEquivSigma s).symm
        ⟨u, Fin.cast ((seqAndCycleToWiredExitTree hr hs X).digraph.outdeg_eq u) j⟩ :=
  rfl

private theorem seqAndCycle_left_inv {r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) (W : LabeledWiredExitTree r s) :
    (wiredExitTreeSetoid r s).r
      (seqAndCycleToWiredExitTree hr hs (wiredExitTreeToSeqAndCycle hs W)) W := by
  classical
  let X := wiredExitTreeToSeqAndCycle hs W
  let W' := seqAndCycleToWiredExitTree hr hs X
  let φ := exitLabelEquiv W.digraph W.exitOrder
  let e₀ := finEquivSigma s
  let g : Equiv.Perm (Fin (∑ i, s i)) := e₀.trans φ
  have hp_eq : ∀ u : Fin r, u ≠ W.root →
      W.digraph.graph.tgt (W.digraph.graph.lastExit W.exitOrder u (W.outdeg_pos u)) =
        ((φ.symm.permCongr (W.digraph.graph.permOfWiring W.wiring)) (lastColorElem hs u)).1 := by
    intro u huv
    simp only [Equiv.permCongr_apply, Equiv.symm_symm]
    rw [exitLabelEquiv_lastColorElem hs W.digraph W.exitOrder u]
    exact W.digraph.graph.tgt_eq_src_permOfWiring W.wiring _
  have _ : Nonempty (Fin r) := ⟨W.root⟩
  let p : Fin r → Fin r := fun u ↦ if u = W.root then W.root else
    W.digraph.graph.tgt (W.digraph.graph.lastExit W.exitOrder u (W.outdeg_pos u))
  have hp : p W.root = W.root ∧ ∀ u : Fin r, ∃ k, p^[k] u = W.root :=
    ⟨by simp [p], wiredExitTree_parent_reaches W⟩
  let T0 := (SimpleGraph.rootedTreeEquivParentMap W.root).symm ⟨p, hp.1, hp.2⟩
  let c' : Fin (Fintype.card (Fin r) - 1) → Fin r := fun k ↦ (X.seq (Fin.cast (by simp) k)).1
  have hc'_eq : c' = SimpleGraph.rootedTreeEquivPruferSeq (Fin r) ⟨(W.root, T0.1), T0.2⟩ := by
    ext k
    have hk_par : T0.2.rootParent W.root
        ((SimpleGraph.rootedTreePeelLeafEquiv (Fin r) ⟨(W.root, T0.1), T0.2⟩) k).1 =
        p ((SimpleGraph.rootedTreePeelLeafEquiv (Fin r) ⟨(W.root, T0.1), T0.2⟩) k).1 := by
      have hpar_eq : T0.2.rootParent W.root = p := congrArg Subtype.val
        ((SimpleGraph.rootedTreeEquivParentMap W.root).apply_symm_apply ⟨p, hp.1, hp.2⟩)
      exact congrFun hpar_eq _
    have hne : ((SimpleGraph.rootedTreePeelLeafEquiv (Fin r) ⟨(W.root, T0.1), T0.2⟩) k).1 ≠
        W.root :=
      ((SimpleGraph.rootedTreePeelLeafEquiv (Fin r) ⟨(W.root, T0.1), T0.2⟩) k).2
    have hseqk : (X.seq (Fin.cast (by simp) k)).1 =
        ((φ.symm.permCongr (W.digraph.graph.permOfWiring W.wiring))
          (lastColorElem hs ((SimpleGraph.rootedTreePeelLeafEquiv (Fin r)
            ⟨(W.root, T0.1), T0.2⟩) k).1)).1 := rfl
    rw [← SimpleGraph.rootParent_rootedTreePeelLeafEquiv (Fin r) ⟨(W.root, T0.1), T0.2⟩ k,
      hk_par]
    simp only [p, hne, ↓reduceIte]
    rw [hp_eq _ hne]
    rfl
  have htree_eq : seqAndCyclePruferTree hr X = ⟨(W.root, T0.1), T0.2⟩ := by
    change (SimpleGraph.rootedTreeEquivPruferSeq (Fin r)).symm c' = ⟨(W.root, T0.1), T0.2⟩
    rw [hc'_eq, (SimpleGraph.rootedTreeEquivPruferSeq (Fin r)).symm_apply_apply]
  have hroot : W'.root = W.root := congrArg (fun q ↦ q.1.1) htree_eq
  have hσS_perm : φ.symm.permCongr (W.digraph.graph.permOfWiring W.wiring) =
      (seqAndCycleSplicedPerm hr hs X).1 := by
    refine (seqAndCycleSplicedPerm hr hs X).2.2.2.2 _ (fun u ↦ ?_) (fun _ _ _ ↦ rfl)
      (by rw [Equiv.orbitCount_permCongr]; exact W.isSingleCycle_wiring)
    let castEqv : Fin (r - 1) ≃ Fin (Fintype.card (Fin r) - 1) :=
      finCastEquiv (by simp)
    let peel1 := castEqv.trans
      (SimpleGraph.rootedTreePeelLeafEquiv (Fin r) (seqAndCyclePruferTree hr X))
    let peel2 := castEqv.trans
      (SimpleGraph.rootedTreePeelLeafEquiv (Fin r) ⟨(W.root, T0.1), T0.2⟩)
    have hpeel_u : (peel2 (peel1.symm u)).1 = u.1 := by
      have hcongr : ∀ {q₁ q₂ : {q : Fin r × SimpleGraph (Fin r) // q.2.IsTree}}
          (hq : q₁ = q₂) (w : {w : Fin r // w ≠ q₁.1.1}),
          ((castEqv.trans (SimpleGraph.rootedTreePeelLeafEquiv (Fin r) q₂))
            ((castEqv.trans
              (SimpleGraph.rootedTreePeelLeafEquiv (Fin r) q₁)).symm w)).1 = w.1 := by
        rintro _ _ rfl w
        exact congrArg Subtype.val ((castEqv.trans
          (SimpleGraph.rootedTreePeelLeafEquiv (Fin r) _)).apply_symm_apply w)
      exact hcongr htree_eq u
    change (φ.symm.permCongr (W.digraph.graph.permOfWiring W.wiring)) (lastColorElem hs u.1) =
      (φ.symm.permCongr (W.digraph.graph.permOfWiring W.wiring))
        (lastColorElem hs (peel2 (peel1.symm u)).1)
    rw [hpeel_u]
  have hσS_eq : W'.digraph.graph.permOfWiring W'.wiring =
      e₀.symm.permCongr (φ.symm.permCongr (W.digraph.graph.permOfWiring W.wiring)) := by
    have h1 := seqAndCycleToWiredExitTree_permOfWiring hr hs X
    rw [← hσS_perm] at h1
    ext x
    have hx := congrArg e₀.symm (congrFun (congrArg DFunLike.coe h1) (e₀ x))
    dsimp only [e₀] at hx ⊢
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.symm_apply_apply] at hx ⊢
    dsimp only [W']
    exact congrArg Fin.val hx
  have hrel_src : ∀ e, (relabelDigraph g W'.digraph).graph.src e =
      W'.digraph.graph.src (g.symm e) := fun _ ↦ rfl
  have hrel_tgt : ∀ e, (relabelDigraph g W'.digraph).graph.tgt e =
      W'.digraph.graph.tgt (g.symm e) := fun _ ↦ rfl
  have hD_eq : relabelDigraph g W'.digraph = W.digraph := by
    apply DegreeDigraph.ext; ext e
    · rw [hrel_src]
      have hsrc_w' : ∀ x, W'.digraph.graph.src x = (e₀ x).1 := fun _ ↦ rfl
      have he₀g : e₀ (g.symm e) = φ.symm e := by simp [g, Equiv.trans_apply]
      rw [hsrc_w', he₀g]
      rfl
    · rw [hrel_tgt]
      have he₀g : e₀ (g.symm e) = φ.symm e := by simp [g, Equiv.trans_apply]
      rw [W'.digraph.graph.tgt_eq_src_permOfWiring W'.wiring (g.symm e)]
      have hsrc_w' : ∀ x, W'.digraph.graph.src x = (e₀ x).1 := fun _ ↦ rfl
      rw [hsrc_w', hσS_eq]
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, e₀.apply_symm_apply, he₀g,
        φ.apply_symm_apply]
      dsimp only [φ, exitLabelEquiv]
      simp only [Equiv.coe_fn_symm_mk]
      exact congrArg Fin.val (W.digraph.graph.tgt_eq_src_permOfWiring W.wiring e).symm
  refine ⟨g, LabeledWiredExitTree.ext_of_eq hD_eq hroot ?_ ?_⟩
  · change (relabelGraph g W'.digraph.graph).permOfWiring (relabelWiring g W'.wiring) = _
    rw [permOfWiring_relabelWiring]
    have hg_conj : g.permCongr (W'.digraph.graph.permOfWiring W'.wiring) =
        φ.permCongr (e₀.permCongr (W'.digraph.graph.permOfWiring W'.wiring)) := by
      ext e; simp [g, Equiv.permCongr_apply]
    rw [hg_conj, hσS_eq]; ext e; simp [Equiv.permCongr_apply]
  · intro u i
    have hdeg1 : (relabelWiredExitTree g W').digraph.graph.outdeg u =
        W'.digraph.graph.outdeg u :=
      outdeg_relabelGraph g W'.digraph.graph u
    have hdeg2 : (relabelWiredExitTree g W').digraph.graph.outdeg u =
        W.digraph.graph.outdeg u :=
      congrArg (fun D : DegreeDigraph r s ↦ D.graph.outdeg u) hD_eq
    have h1 : (e₀.symm ⟨u, Fin.cast (W'.digraph.outdeg_eq u) (Fin.cast hdeg1 i)⟩) =
        e₀.symm (φ.symm (W.exitOrder u (Fin.cast hdeg2 i)).1) := by
      congr 1
      have hsrc : W.digraph.graph.src (W.exitOrder u (Fin.cast hdeg2 i)).1 = u :=
        (W.digraph.graph.mem_outEdges u _).mp (W.exitOrder u _).2
      have hcongr : ∀ {u₁ u₂ : Fin r} (h : u₁ = u₂)
          (a : Fin (W.digraph.graph.outdeg u₁)) (b : Fin (W.digraph.graph.outdeg u₂)),
          a.1 = b.1 →
            (⟨u₁, Fin.cast (W.digraph.outdeg_eq u₁) a⟩ : (i : Fin r) × Fin (s i)) =
              ⟨u₂, Fin.cast (W.digraph.outdeg_eq u₂) b⟩ := by
        rintro u₁ _ rfl a b hab; exact congrArg (Sigma.mk u₁) (congrArg _ (Fin.ext hab))
      have hidx :
          ((W.exitOrder (W.digraph.graph.src (W.exitOrder u (Fin.cast hdeg2 i)).1)).symm
            ⟨(W.exitOrder u (Fin.cast hdeg2 i)).1,
              (W.digraph.graph.mem_outEdges _ _).mpr rfl⟩).1 =
          (Fin.cast hdeg2 i).1 := by
        have hcongr' : ∀ {u₁ u₂ : Fin r} (h : u₁ = u₂) (e₁ e₂ : Fin (∑ i, s i))
            (he : e₁ = e₂) (h₁ : e₁ ∈ W.digraph.graph.outEdges u₁)
            (h₂ : e₂ ∈ W.digraph.graph.outEdges u₂),
            ((W.exitOrder u₁).symm ⟨e₁, h₁⟩).1 = ((W.exitOrder u₂).symm ⟨e₂, h₂⟩).1 := by
          rintro u₁ _ rfl e₁ _ rfl _ _; rfl
        rw [hcongr' hsrc _ _ rfl _ (W.exitOrder u (Fin.cast hdeg2 i)).2]
        exact congrArg Fin.val ((W.exitOrder u).symm_apply_apply _)
      exact (hcongr hsrc _ (Fin.cast hdeg2 i) hidx).symm
    change g (W'.exitOrder u (Fin.cast hdeg1 i)).1 = (W.exitOrder u (Fin.cast hdeg2 i)).1
    rw [seqAndCycleToWiredExitTree_exitOrder hr hs X u (Fin.cast hdeg1 i)]
    dsimp only [e₀] at h1
    rw [h1]
    simp [g, e₀]

private theorem seqAndCycle_right_inv {r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) (X : SeqAndCycle s) :
    wiredExitTreeToSeqAndCycle hs (seqAndCycleToWiredExitTree hr hs X) = X := by
  classical
  have _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
  let W := seqAndCycleToWiredExitTree hr hs X
  let φ := exitLabelEquiv W.digraph W.exitOrder
  let e₀ := finEquivSigma s
  have hφ_eq : φ = e₀.symm := by
    ext ⟨i, j⟩
    dsimp only [φ, exitLabelEquiv, W, seqAndCycleToWiredExitTree, e₀, Equiv.coe_fn_mk]
    exact congrArg Fin.val
      (congrArg (fun p : (k : Fin r) × Fin (s k) ↦ (finEquivSigma s).symm p)
        (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))))
  have hσS_eq : φ.symm.permCongr (W.digraph.graph.permOfWiring W.wiring) =
      (seqAndCycleSplicedPerm hr hs X).1 := by
    rw [hφ_eq]
    have h1 : e₀.symm.symm.permCongr (W.digraph.graph.permOfWiring W.wiring) =
        e₀.permCongr (W.digraph.graph.permOfWiring W.wiring) :=
      Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply]
    exact h1.trans (seqAndCycleToWiredExitTree_permOfWiring hr hs X)
  let T_prufer := seqAndCyclePruferTree hr X
  have hroot_eq : W.root = T_prufer.1.1 := seqAndCycleToWiredExitTree_root hr hs X
  let pW : Fin r → Fin r := fun u ↦ if u = W.root then W.root else
    W.digraph.graph.tgt (W.digraph.graph.lastExit W.exitOrder u (W.outdeg_pos u))
  have hpW_ret : pW W.root = W.root ∧ ∀ u : Fin r, ∃ k, pW^[k] u = W.root :=
    ⟨by simp [pW], wiredExitTree_parent_reaches W⟩
  have hpW_eq : pW = T_prufer.2.rootParent W.root := by
    funext u; by_cases hu : u = W.root
    · subst hu; simp [pW]
    · simp only [pW, hu, ↓reduceIte]
      rw [← exitLabelEquiv_lastColorElem hs W.digraph W.exitOrder u,
        W.digraph.graph.tgt_eq_src_permOfWiring W.wiring]
      have hval :
          (φ.symm (W.digraph.graph.permOfWiring W.wiring (φ (lastColorElem hs u)))).1 =
            ((φ.symm.permCongr (W.digraph.graph.permOfWiring W.wiring))
              (lastColorElem hs u)).1 := by
        simp [Equiv.permCongr_apply]
      change (φ.symm (W.digraph.graph.permOfWiring W.wiring (φ (lastColorElem hs u)))).1 = _
      rw [hval, hσS_eq]
      have hu' : u ≠ T_prufer.1.1 := hroot_eq ▸ hu
      rw [(seqAndCycleSplicedPerm hr hs X).2.1 ⟨u, hu'⟩]
      let peel' : Fin (r - 1) ≃ {w : Fin r // w ≠ T_prufer.1.1} :=
        (finCastEquiv (by simp)).trans (SimpleGraph.rootedTreePeelLeafEquiv (Fin r) T_prufer)
      have hpar := (SimpleGraph.rootParent_rootedTreePeelLeafEquiv (Fin r) T_prufer
        (Fin.cast (by simp) (peel'.symm ⟨u, hu'⟩))).trans
        (congrFun ((SimpleGraph.rootedTreeEquivPruferSeq (Fin r)).apply_symm_apply
          (fun k : Fin (Fintype.card (Fin r) - 1) ↦ (X.seq (Fin.cast (by simp) k)).1))
          (Fin.cast (by simp) (peel'.symm ⟨u, hu'⟩)))
      have hpeel_u : (peel' (peel'.symm ⟨u, hu'⟩)).1 = u :=
        congrArg Subtype.val (peel'.apply_symm_apply ⟨u, hu'⟩)
      have hr_congr : ∀ {r₁ r₂ : Fin r} (hr' : r₁ = r₂) (x₁ x₂ : Fin r) (hx' : x₁ = x₂),
          T_prufer.2.rootParent r₁ x₁ = T_prufer.2.rootParent r₂ x₂ := by
        rintro _ _ rfl _ _ rfl; rfl
      exact hpar.symm.trans (hr_congr hroot_eq.symm _ _ hpeel_u)
  have hTtree : (⟨(W.root, ((SimpleGraph.rootedTreeEquivParentMap W.root).symm ⟨pW, hpW_ret⟩).1),
      ((SimpleGraph.rootedTreeEquivParentMap W.root).symm ⟨pW, hpW_ret⟩).2⟩ :
      {p : Fin r × SimpleGraph (Fin r) // p.2.IsTree}) = T_prufer := by
    have hsub : (SimpleGraph.rootedTreeEquivParentMap W.root).symm ⟨pW, hpW_ret⟩ =
        (⟨T_prufer.1.2, T_prufer.2⟩ : {T : SimpleGraph (Fin r) // T.IsTree}) := by
      have hp_sub : (⟨pW, hpW_ret⟩ :
          {p : Fin r → Fin r // p W.root = W.root ∧ ∀ v, ∃ k, p^[k] v = W.root}) =
          ⟨T_prufer.2.rootParent W.root, T_prufer.2.rootParent_self W.root,
            fun v ↦ ⟨T_prufer.1.2.dist v W.root, T_prufer.2.iterate_rootParent_dist W.root v⟩⟩ :=
        Subtype.ext hpW_eq
      rw [hp_sub]
      exact (SimpleGraph.rootedTreeEquivParentMap W.root).left_inv ⟨T_prufer.1.2, T_prufer.2⟩
    exact Subtype.ext (Prod.ext hroot_eq (congrArg Subtype.val hsub))
  have hseq_eq : (wiredExitTreeToSeqAndCycle hs W).seq = X.seq := by
    refine Function.Embedding.ext fun k ↦ ?_
    dsimp only [wiredExitTreeToSeqAndCycle, seqAndCycleOfParentAndPerm]
    rw [hσS_eq]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    have hpeel_eq :
        ((SimpleGraph.rootedTreePeelLeafEquiv (Fin r)
            ⟨(W.root, ((SimpleGraph.rootedTreeEquivParentMap W.root).symm ⟨pW, hpW_ret⟩).1),
              ((SimpleGraph.rootedTreeEquivParentMap W.root).symm ⟨pW, hpW_ret⟩).2⟩)
          ((finCastEquiv (by simp)) k)).1 =
        ((SimpleGraph.rootedTreePeelLeafEquiv (Fin r) T_prufer)
          ((finCastEquiv (by simp)) k)).1 :=
      congrArg (fun p : {p : Fin r × SimpleGraph (Fin r) // p.2.IsTree} ↦
        ((SimpleGraph.rootedTreePeelLeafEquiv (Fin r) p) ((finCastEquiv (by simp)) k)).1) hTtree
    have hstep1 :
        (seqAndCycleSplicedPerm hr hs X).1
          ((⟨fun u : {u : Fin r // u ≠ W.root} ↦ lastColorElem hs u.1,
             fun _ _ h ↦ Subtype.ext (lastColorElem_injective hs h)⟩ :
             {u : Fin r // u ≠ W.root} ↪ (i : Fin r) × Fin (s i))
            (((finCastEquiv (by simp)).trans
              (SimpleGraph.rootedTreePeelLeafEquiv (Fin r)
                ⟨(W.root, ((SimpleGraph.rootedTreeEquivParentMap W.root).symm ⟨pW, hpW_ret⟩).1),
                  ((SimpleGraph.rootedTreeEquivParentMap W.root).symm ⟨pW, hpW_ret⟩).2⟩)) k)) =
        (seqAndCycleSplicedPerm hr hs X).1
          (lastColorElem hs ((SimpleGraph.rootedTreePeelLeafEquiv (Fin r) T_prufer)
            ((finCastEquiv (by simp)) k)).1) :=
      congrArg (fun v : Fin r ↦ (seqAndCycleSplicedPerm hr hs X).1 (lastColorElem hs v))
        hpeel_eq
    rw [hstep1]
    let peel' : Fin (r - 1) ≃ {w : Fin r // w ≠ T_prufer.1.1} :=
      (finCastEquiv (by simp)).trans (SimpleGraph.rootedTreePeelLeafEquiv (Fin r) T_prufer)
    have hlast := (seqAndCycleSplicedPerm hr hs X).2.1
      ((SimpleGraph.rootedTreePeelLeafEquiv (Fin r) T_prufer) ((finCastEquiv (by simp)) k))
    rw [hlast]
    have harg : peel'.symm ((SimpleGraph.rootedTreePeelLeafEquiv (Fin r) T_prufer)
        ((finCastEquiv (by simp)) k)) = k := by
      apply peel'.injective; rw [peel'.apply_symm_apply]; rfl
    dsimp only [peel', T_prufer] at harg
    exact congrArg X.seq harg
  have hmk_eq : ∀ {Y₁ Y₂ : SeqAndCycle s} (hs_eq : Y₁.seq = Y₂.seq),
      (∀ x : (i : Fin r) × Fin (s i), (hx₁ : x ∉ Set.range Y₁.seq) →
        (hx₂ : x ∉ Set.range Y₂.seq) →
        (Y₁.cyc ⟨x, hx₁⟩).1 = (Y₂.cyc ⟨x, hx₂⟩).1) → Y₁ = Y₂ := by
    rintro ⟨seq₁, cyc₁, h1⟩ ⟨seq₂, cyc₂, h2⟩ rfl hcyc
    have hc : cyc₁ = cyc₂ := Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (hcyc x hx hx)
    subst hc; rfl
  refine hmk_eq hseq_eq fun x hx₁ hx₂ ↦ ?_
  have hcyc_lhs : ((wiredExitTreeToSeqAndCycle hs W).cyc ⟨x, hx₁⟩).1 =
      (((φ.symm.permCongr (W.digraph.graph.permOfWiring W.wiring)).firstReturn
        (· ∉ Finset.univ.image (wiredExitTreeToSeqAndCycle hs W).seq))
        ⟨x, by simpa using hx₁⟩).1 := rfl
  rw [hcyc_lhs]
  have hret_congr : ∀ {σ₁ σ₂ : Equiv.Perm ((i : Fin r) × Fin (s i))}
      {A₁ A₂ : Finset ((i : Fin r) × Fin (s i))}
      (hσ : σ₁ = σ₂) (hA : A₁ = A₂) (h₁ : x ∉ A₁) (h₂ : x ∉ A₂),
      (σ₁.firstReturn (· ∉ A₁) ⟨x, h₁⟩).1 = (σ₂.firstReturn (· ∉ A₂) ⟨x, h₂⟩).1 := by
    rintro _ _ _ _ rfl rfl _ _; rfl
  have hA_eq : Finset.univ.image (wiredExitTreeToSeqAndCycle hs W).seq =
      Finset.univ.image X.seq :=
    congrArg (fun f : Fin (r - 1) ↪ (i : Fin r) × Fin (s i) ↦ Finset.univ.image f) hseq_eq
  rw [hret_congr hσS_eq hA_eq _ (by simpa using hx₂)]
  exact (seqAndCycleSplicedPerm hr hs X).2.2.1 x hx₂ (by simpa using hx₂)

/-- **Step 3**: bijection between edge-relabeling orbits of
`(v, wiring, exitOrdering)` structures and arrangements of `S = (i : Fin r) × Fin (s i)` into an
`(r - 1)`-term sequence and an `(n - r + 1)`-element cycle. -/
@[no_expose] noncomputable def lemma_bijectionstep3 {r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) :
    WiredExitTreeStructure r s ≃ SeqAndCycle s := by
  refine
    { toFun := Quotient.lift (wiredExitTreeToSeqAndCycle hs)
        (by rintro W₁ W₂ h; obtain ⟨g, rfl⟩ := h
            exact (wiredExitTreeToSeqAndCycle_invariant hs g W₁).symm)
      invFun := Quotient.mk (wiredExitTreeSetoid r s) ∘ seqAndCycleToWiredExitTree hr hs
      left_inv := Quotient.ind fun W ↦ Quotient.sound (seqAndCycle_left_inv hr hs W)
      right_inv := seqAndCycle_right_inv hr hs }

/-- **Main Bijection**: explicit bijection between
`(s₁, ..., sᵣ)`-colored `n`-cycles and ways to arrange `S = (i : Fin r) × Fin (s i)` into an
`(r - 1)`-term sequence and an `(n - r + 1)`-element cycle. -/
noncomputable def theorem_bijection {r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) :
    SeqColoredCycle (∑ i, s i) r s ≃ SeqAndCycle s :=
  (lemma_bijectionstep1 hr hs).trans
    ((lemma_bijectionstep2 hs).trans (lemma_bijectionstep3 hr hs))

end Step3

section EnumerationCorollaries

/-- Unwrapping the `(n - r + 1)`-cycle at a marked starting position gives an `(n - r + 1)`-to-`1`
correspondence with permutations of `S = (i : Fin r) × Fin (s i)`. -/
theorem corollary_seqcoloredcycle_mul {n r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) (hn : ∑ i, s i = n) :
    (n - r + 1) * Fintype.card (SeqColoredCycle n r s) = n.factorial := by
  classical
  subst hn
  let n := ∑ i, s i
  have hr_le_n : r ≤ n := by simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hs i
  have hm_eq : (r - 1) + (n - r + 1) = n := by omega
  have hm_pos : 0 < n - r + 1 := by omega
  let S := (i : Fin r) × Fin (s i)
  have hcardS : Fintype.card S = n := by simp [S, Fintype.card_sigma, n]
  have hcardR (seq : Fin (r - 1) ↪ S) : Fintype.card {x : S // x ∉ Set.range seq} = n - r + 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_range, hcardS, Fintype.card_fin]; omega
  let cyclePointEquiv (R : Type) [Fintype R] (hR : Fintype.card R = n - r + 1) :
      ({cyc : Equiv.Perm R // TauCeti.orbitCount cyc = 1} × Fin (n - r + 1)) ≃
        (Fin (n - r + 1) ≃ R) :=
    have _ : NeZero (Fintype.card R) := ⟨(hR ▸ hm_pos).ne'⟩
    let G0 : DirectedMultigraph (Fin 1) R := ⟨fun _ ↦ 0, fun _ ↦ 0⟩
    let eR : Fin (n - r + 1) ≃ R := Fintype.equivOfCardEq (by simp [hR])
    let hp1 (p : {cyc : Equiv.Perm R // TauCeti.orbitCount cyc = 1} × Fin (n - r + 1)) :
        G0.IsEulerianCycle p.1.1 := ⟨p.1.2, fun _ ↦ rfl⟩
    { toFun := fun p ↦ (finCastEquiv hR.symm).trans (tourEdgeEquiv (hp1 p) (eR p.2))
      invFun := fun f ↦
        let φ := (finCastEquiv hR).trans f
        have hcyc : TauCeti.orbitCount (φ.permCongr (finRotate (Fintype.card R))) = 1 := by
          rw [Equiv.orbitCount_permCongr, TauCeti.orbitCount_finRotate]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (hR ▸ hm_pos.ne')
        ⟨⟨_, hcyc⟩, eR.symm (f ⟨0, hm_pos⟩)⟩
      left_inv := fun p ↦ Prod.ext
        (Subtype.ext <| by
          have hφ : (finCastEquiv hR).trans ((finCastEquiv hR.symm).trans
              (tourEdgeEquiv (hp1 p) (eR p.2))) = tourEdgeEquiv (hp1 p) (eR p.2) := by ext i; rfl
          dsimp only; rw [hφ]; exact tourEdgeEquiv_permCongr_finRotate (hp1 p) (eR p.2))
        (by
          dsimp only
          change eR.symm (tourEdgeEquiv (hp1 p) (eR p.2) ⟨0, hR ▸ hm_pos⟩) = p.2
          rw [tourEdgeEquiv_zero, eR.symm_apply_apply])
      right_inv := fun f ↦ by
        ext j; dsimp only; rw [eR.apply_symm_apply]
        change ((((finCastEquiv hR).trans f).permCongr (finRotate (Fintype.card R))) ^ j.1)
          (f ⟨0, hm_pos⟩) = f j
        rw [permCongr_pow_apply]
        have h0 : ((finCastEquiv hR).trans f).symm (f ⟨0, hm_pos⟩) = ⟨0, hR ▸ hm_pos⟩ := by
          apply ((finCastEquiv hR).trans f).injective; simp [finCastEquiv]
        have hpow : (finRotate (Fintype.card R) ^ j.1) ⟨0, hR ▸ hm_pos⟩ = Fin.cast hR.symm j :=
          finRotate_pow_zero (Fin.cast hR.symm j)
        rw [h0, hpow]; simp [finCastEquiv] }
  let step1 : (SeqAndCycle s × Fin (n - r + 1)) ≃
      Σ seq : Fin (r - 1) ↪ S, (Fin (n - r + 1) ≃ {x : S // x ∉ Set.range seq}) :=
    { toFun := fun p ↦ ⟨p.1.seq, cyclePointEquiv _ (hcardR p.1.seq)
        (⟨p.1.cyc, p.1.isSingleCycle⟩, p.2)⟩
      invFun := fun q ↦
        let r0 := (cyclePointEquiv _ (hcardR q.1)).symm q.2
        ⟨⟨q.1, r0.1.1, r0.1.2⟩, r0.2⟩
      left_inv := fun p ↦ by
        dsimp only
        have h := (cyclePointEquiv _ (hcardR p.1.seq)).left_inv
          (⟨p.1.cyc, p.1.isSingleCycle⟩, p.2)
        exact Prod.ext (SeqAndCycle.ext rfl (heq_of_eq (congrArg Subtype.val (Prod.mk.inj h).1)))
          (Prod.mk.inj h).2
      right_inv := fun q ↦
        Sigma.ext rfl (heq_of_eq ((cyclePointEquiv _ (hcardR q.1)).right_inv q.2)) }
  let step2 : (Σ seq : Fin (r - 1) ↪ S, (Fin (n - r + 1) ≃ {x : S // x ∉ Set.range seq})) ≃
      ((Fin (r - 1) ⊕ Fin (n - r + 1)) ≃ S) :=
    { toFun := fun q ↦
        { toFun := Sum.elim q.1 (fun b ↦ (q.2 b).1)
          invFun := fun y ↦
            if h : y ∈ Set.range q.1 then Sum.inl (Classical.choose h)
            else Sum.inr (q.2.symm ⟨y, h⟩)
          left_inv := fun x ↦ by
            rcases x with a | b
            · simp [q.1.injective.eq_iff]
            · simp [(q.2 b).2]
          right_inv := fun y ↦ by
            by_cases h : y ∈ Set.range q.1
            · simp [h, Classical.choose_spec h]
            · simp [h] }
      invFun := fun g ↦
        let seq : Fin (r - 1) ↪ S := (Function.Embedding.inl).trans g.toEmbedding
        let invY (y : {x : S // x ∉ Set.range seq}) : Fin (n - r + 1) :=
          match h : g.symm y.1 with
          | Sum.inl a => False.elim (y.2 ⟨a, by simp [seq, ← h]⟩)
          | Sum.inr b => b
        ⟨seq,
          { toFun := fun b ↦ ⟨g (Sum.inr b), by
              rintro ⟨a, ha⟩; exact Sum.inl_ne_inr (g.injective ha)⟩
            invFun := invY
            left_inv := fun b ↦ by
              dsimp only [invY]; split
              · rename_i a h; rw [g.symm_apply_apply] at h; cases h
              · rename_i b' h; rw [g.symm_apply_apply] at h; exact (Sum.inr.inj h).symm
            right_inv := fun y ↦ Subtype.ext <| by
              dsimp only [invY]; split
              · rename_i a h; exact False.elim (y.2 ⟨a, by simp [seq, ← h]⟩)
              · rename_i b h; exact (g.symm_apply_eq.mp h).symm }⟩
      left_inv := fun q ↦ Sigma.ext (Function.Embedding.ext fun _ ↦ rfl)
        (heq_of_eq (Equiv.ext fun _ ↦ Subtype.ext rfl))
      right_inv := fun g ↦ Equiv.ext fun x ↦ by rcases x with a | b <;> rfl }
  have hsum_equiv : (Fin (r - 1) ⊕ Fin (n - r + 1)) ≃ Fin n :=
    finSumFinEquiv.trans (finCastEquiv hm_eq)
  have hS_equiv : Fin n ≃ S := Fintype.equivOfCardEq (by simp [hcardS])
  have hcard_total : Fintype.card (SeqAndCycle s × Fin (n - r + 1)) = n.factorial := by
    rw [Fintype.card_congr ((step1.trans step2).trans
      (Equiv.equivCongr hsum_equiv hS_equiv.symm)), Fintype.card_perm, Fintype.card_fin]
  rw [Fintype.card_congr (theorem_bijection hr hs), mul_comm, ← Fintype.card_fin (n - r + 1),
    ← Fintype.card_prod]
  exact hcard_total

/-- Exact count of prescribed-multiplicity colored cycles:
for positive integers `s₁, ..., sᵣ` summing to `n`, the number of `(s₁, ..., sᵣ)`-colored
`n`-cycles is `n! / (n - r + 1)`. -/
theorem corollary_seqcoloredcycle {n r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) (hn : ∑ i, s i = n) :
    Fintype.card (SeqColoredCycle n r s) = n.factorial / (n - r + 1) := by
  have hr_le_n : r ≤ n := by
    rw [← hn]; simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hs i
  exact Nat.eq_div_of_mul_eq_right (by omega) (corollary_seqcoloredcycle_mul hr hs hn)

/-- Exact count of `r`-colored `n`-cycles: for positive
integers `r` and `n`, the number of `r`-colored `n`-cycles is
`Nat.choose (n - 1) (r - 1) * (n! / (n - r + 1))`. -/
theorem corollary_coloredcycle {n r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    Fintype.card (ColoredCycle n r) =
      Nat.choose (n - 1) (r - 1) * (n.factorial / (n - r + 1)) := by
  classical
  let PosSeq := {s : Fin r → ℕ // (∀ i : Fin r, 1 ≤ s i) ∧ ∑ i : Fin r, s i = n}
  let toFin (x : PosSeq) (i : Fin r) : Fin (n + 1) :=
    ⟨x.1 i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans x.2.2.le)⟩
  let _ : Fintype PosSeq := Fintype.ofInjective toFin fun x y h ↦
    Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i))
  have hsigma_eq : ∀ {s₁ s₂ : PosSeq} {C₁ : SeqColoredCycle n r s₁.1}
      {C₂ : SeqColoredCycle n r s₂.1}, s₁ = s₂ → C₁.cycle = C₂.cycle →
      (⟨s₁, C₁⟩ : Σ s : PosSeq, SeqColoredCycle n r s.1) = ⟨s₂, C₂⟩ := by
    rintro s₁ s₂ C₁ C₂ rfl hc; exact congrArg (Sigma.mk s₁) (SeqColoredCycle.ext hc)
  let fiberEquiv : ColoredCycle n r ≃ Σ s : PosSeq, SeqColoredCycle n r s.1 :=
    { toFun := fun C ↦
        let s : Fin r → ℕ := fun i ↦ (Finset.univ.filter fun x ↦ C.color x = i).card
        have hs_pos : ∀ i : Fin r, 1 ≤ s i := fun i ↦ by
          obtain ⟨x, hx⟩ := C.surjective_color i
          exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        have hs_sum : ∑ i : Fin r, s i = n := by
          simp only [s]; rw [← Finset.card_eq_sum_card_fiberwise (f := C.color)
            (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        ⟨⟨s, hs_pos, hs_sum⟩, ⟨C, fun _ ↦ rfl⟩⟩
      invFun := fun p ↦ p.2.cycle
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, C⟩ ↦ hsigma_eq (Subtype.ext (funext C.color_card)) rfl }
  let compEquiv : PosSeq ≃ {c : Composition n // c.length = r} :=
    { toFun := fun ⟨s, hs_pos, hs_sum⟩ ↦
        ⟨{ blocks := List.ofFn s
           blocks_pos := fun hm ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm; exact hs_pos i
           blocks_sum := by rw [List.sum_ofFn]; exact hs_sum }, by simp [Composition.length]⟩
      invFun := fun ⟨c, hc⟩ ↦
        have hlen : c.blocks.length = r := by simpa [Composition.length] using hc
        ⟨fun i : Fin r ↦ c.blocks[Fin.cast hlen.symm i], fun i ↦ c.blocks_pos (List.getElem_mem _),
         (Finset.sum_equiv (finCastEquiv hlen.symm) (fun _ ↦ by simp) (fun _ _ ↦ rfl)).trans
           ((Fin.sum_univ_getElem c.blocks).trans c.blocks_sum)⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext <| funext fun _ ↦ by simp
      right_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| by
        ext1; have hlen : c.blocks.length = r := by simpa [Composition.length] using hc
        apply List.ext_getElem
        · simp [hlen]
        · intro k hk1 hk2; simp }
  rw [Fintype.card_congr fiberEquiv, Fintype.card_sigma]
  simp_rw [fun s : PosSeq ↦ corollary_seqcoloredcycle hr s.2.1 s.2.2,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_congr compEquiv,
    Fintype.card_subtype, Composition.card_filter_length_eq_choose hn hr]

end EnumerationCorollaries

end Papers.arxiv_2409_01415
