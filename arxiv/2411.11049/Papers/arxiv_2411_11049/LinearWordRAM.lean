module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11049.LinearWordRAMProg
import Papers.arxiv_2411_11049.LinearWordRAMBfs
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import Mathlib.Tactic.Linarith

/-!
# Linear-Time `O(n)` Word-RAM Algorithm for `FLCA(M, f)`

Formalization of Theorem 1(3) (first statement, `main.tex:195` & `main.tex:390`): given an
`n`-vertex rooted tree `(T, s)` in standard compressed sparse row (CSR) adjacency-list format,
an arbitrary unsorted duplicate-free marked list `M ≠ ∅`, and any fault parameter `f ≥ 1`, there
is a uniform deterministic width-blind standard-basis Word-RAM program (`Program .standard r`)
that computes `FLCA(M, f)` in `O(n)` instructions (independent of `f` and `|M|`).

## Main results

* `Papers.arxiv_2411_11049.exists_linear_flca_wordRAM_program`: existence of a uniform
  deterministic width-blind `Cslib.WordRAM.Program .standard r` computing a duplicate-free list
  encoding `algFLCA inst.hT inst.s inst.markedSet inst.markedSet_nonempty inst.f` within
  `K * (inst.n + 1)` instructions (`ExecutesList`).
-/

namespace Papers.arxiv_2411_11049

open SimpleGraph
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open LinearRAMInternal
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private lemma ite_pos' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by
  simp only [h, ↓reduceIte]

private lemma ite_neg' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  simp only [h, ↓reduceIte]

private lemma clientState_iterate_succ {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (d : δ) (n : ℕ) (a : σ) (s : Memory.State) :
    (Memory.spec 0).clientState s (iterate body d (n + 1) a) =
      (Memory.spec 0).clientState ((Memory.spec 0).clientState s (body (d, a)))
        (iterate body d n ((Memory.spec 0).clientResult s (body (d, a)))) :=
  clientState_bind (D := Memory.spec 0) (body (d, a)) (iterate body d n) s

private lemma clientResult_iterate_succ {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (d : δ) (n : ℕ) (a : σ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (iterate body d (n + 1) a) =
      (Memory.spec 0).clientResult ((Memory.spec 0).clientState s (body (d, a)))
        (iterate body d n ((Memory.spec 0).clientResult s (body (d, a)))) :=
  clientResult_bind (D := Memory.spec 0) (body (d, a)) (iterate body d n) s

private lemma memoryCost_iterate_zero {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (d : δ) (a : σ) (s : Memory.State) :
    memoryCost (iterate body d 0 a) s = 0 :=
  memoryCost_pure a s

private lemma memoryCost_iterate_succ {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (d : δ) (n : ℕ) (a : σ) (s : Memory.State) :
    memoryCost (iterate body d (n + 1) a) s =
      memoryCost (body (d, a)) s +
        memoryCost (iterate body d n ((Memory.spec 0).clientResult s (body (d, a))))
          ((Memory.spec 0).clientState s (body (d, a))) :=
  memoryCost_bind (body (d, a)) (iterate body d n) s

private lemma memoryCost_bind_eq {α β : Type} (p : Memory.Prog α) (f : α → Memory.Prog β)
    (s : Memory.State) :
    memoryCost (p >>= f) s =
      memoryCost p s +
        memoryCost (f ((Memory.spec 0).clientResult s p)) ((Memory.spec 0).clientState s p) :=
  memoryCost_bind p f s

private lemma bottomUp_spec (inst : FLCAInstance) {w base : ℕ}
    (q : Fin inst.n → Fin inst.n) (hq : IsTreeTopOrder inst q)
    (s_mark : Memory.State)
    (hfr : s_mark.frontier = base + (8 * inst.n + 1))
    (hfit_fr : Fits w (base + (8 * inst.n + 1)))
    (hfit1 : Fits w 1)
    (hq_mem : ∀ i : Fin inst.n, s_mark.mem (base + i.val) = (q i).val)
    (hpar_mem : ∀ v : Fin inst.n, s_mark.mem (base + inst.n + v.val) =
      (inst.hT.treeParent inst.s v).val)
    (hinM_mem : ∀ v : Fin inst.n, s_mark.mem (base + 3 * inst.n + v.val) =
      if v ∈ inst.markedSet then 1 else 0)
    (hact0 : ∀ v : Fin inst.n, s_mark.mem (base + 4 * inst.n + v.val) = 0)
    (hhas0 : ∀ v : Fin inst.n, s_mark.mem (base + 5 * inst.n + v.val) = 0) :
    let a : BottomUpArgs :=
      ⟨inst.n, inst.s.val, base, base + inst.n, base + 3 * inst.n,
        base + 4 * inst.n, base + 5 * inst.n⟩
    let prog := iterate bottomUpStep a inst.n 0
    let s_bu := (Memory.spec 0).clientState s_mark prog
    iterationSafe bottomUpStep BottomUpStepSafe w a inst.n 0 s_mark ∧
    (Memory.spec w).ValidHistory s_mark ((Memory.spec w).clientHistory s_mark prog) ∧
    memoryCost prog s_mark ≤ 7 * inst.n ∧
    s_bu.frontier = base + (8 * inst.n + 1) ∧
    (∀ x, x < base + 4 * inst.n ∨ base + 6 * inst.n ≤ x → s_bu.mem x = s_mark.mem x) ∧
    (∀ v : Fin inst.n, s_bu.mem (base + 4 * inst.n + v.val) =
      dpActiveCnt inst.hT inst.s inst.markedSet v) ∧
    (∀ v : Fin inst.n, s_bu.mem (base + 5 * inst.n + v.val) =
      @ite ℕ (dpHasM inst.hT inst.s inst.markedSet v) (Classical.propDecidable _) 1 0) := by
  classical
  let a : BottomUpArgs :=
    ⟨inst.n, inst.s.val, base, base + inst.n, base + 3 * inst.n,
      base + 4 * inst.n, base + 5 * inst.n⟩
  let qEquiv : Fin inst.n ≃ Fin inst.n := Equiv.ofBijective q hq.bijective
  have hpos_of_child : ∀ u c : Fin inst.n, inst.hT.IsChild inst.s u c →
      (qEquiv.symm u).val < (qEquiv.symm c).val := by
    intro u c huc
    have hne : q (qEquiv.symm c) ≠ inst.s := by
      have : q (qEquiv.symm c) = c := qEquiv.apply_symm_apply c
      rw [this]; exact huc.ne_root
    have hpar : q (qEquiv.symm u) = inst.hT.treeParent inst.s (q (qEquiv.symm c)) := by
      have h1 : q (qEquiv.symm u) = u := qEquiv.apply_symm_apply u
      have h2 : q (qEquiv.symm c) = c := qEquiv.apply_symm_apply c
      rw [h1, h2, inst.hT.isAncestor_treeParent_of_isChild huc]
    exact hq.parent_before (qEquiv.symm u) (qEquiv.symm c) hne hpar
  let partCnt (k : ℕ) (u : Fin inst.n) : ℕ :=
    ((activeChildren inst.hT inst.s inst.markedSet u).filter
      (fun c ↦ inst.n - k ≤ (qEquiv.symm c).val)).card
  have hloop : ∀ (rem k : ℕ) (t : Memory.State),
      k + rem = inst.n →
      t.frontier = base + (8 * inst.n + 1) →
      (∀ x, x < base + 4 * inst.n ∨ base + 6 * inst.n ≤ x → t.mem x = s_mark.mem x) →
      (∀ u : Fin inst.n, t.mem (base + 4 * inst.n + u.val) = partCnt k u) →
      (∀ i : Fin inst.n, t.mem (base + 5 * inst.n + (q i).val) =
        if inst.n - k ≤ i.val then
          @ite ℕ (dpHasM inst.hT inst.s inst.markedSet (q i)) (Classical.propDecidable _) 1 0
        else 0) →
      let prog := iterate bottomUpStep a rem k
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe bottomUpStep BottomUpStepSafe w a rem k t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 7 * rem ∧
      t'.frontier = base + (8 * inst.n + 1) ∧
      (∀ x, x < base + 4 * inst.n ∨ base + 6 * inst.n ≤ x → t'.mem x = s_mark.mem x) ∧
      (∀ u : Fin inst.n, t'.mem (base + 4 * inst.n + u.val) =
        dpActiveCnt inst.hT inst.s inst.markedSet u) ∧
      (∀ v : Fin inst.n, t'.mem (base + 5 * inst.n + v.val) =
        @ite ℕ (dpHasM inst.hT inst.s inst.markedSet v) (Classical.propDecidable _) 1 0) := by
    intro rem
    induction rem with
    | zero =>
      intro k t hkrem htfr hframe hact hhas
      have hkn : k = inst.n := by omega
      subst hkn
      refine ⟨trivial, validHistory_pure w t _, by rw [memoryCost_iterate_zero],
        htfr, hframe, fun u ↦ ?_, fun v ↦ ?_⟩
      · dsimp only [iterate]
        rw [clientState_pure, hact u, ← card_activeChildren]
        simp [partCnt]
      · dsimp only [iterate]
        rw [clientState_pure]
        obtain ⟨i, rfl⟩ := hq.bijective.2 v
        simpa using hhas i
    | succ rem' ih =>
      intro k t hkrem htfr hframe hact hhas
      let idx : Fin inst.n := ⟨inst.n - (k + 1), by omega⟩
      let v : Fin inst.n := q idx
      have hv_pos : qEquiv.symm v = idx := qEquiv.symm_apply_apply idx
      have hread_v : t.mem (base + (inst.n - (k + 1))) = v.val := by
        rw [hframe _ (Or.inl (by omega))]
        exact hq_mem idx
      have hread_im :
          t.mem (base + 3 * inst.n + v.val) = if v ∈ inst.markedSet then 1 else 0 := by
        rw [hframe _ (Or.inl (by have := v.isLt; omega))]
        exact hinM_mem v
      have hpart_v : partCnt k v = dpActiveCnt inst.hT inst.s inst.markedSet v := by
        rw [← card_activeChildren]
        dsimp only [partCnt]
        congr 1
        refine Finset.filter_true_of_mem fun c hc ↦ ?_
        have hvc := ((mem_activeChildren_iff inst.hT inst.s).mp hc).1
        have hlt := hpos_of_child v c hvc
        rw [hv_pos] at hlt
        dsimp only [idx] at hlt
        omega
      have hread_ac : t.mem (base + 4 * inst.n + v.val) =
          dpActiveCnt inst.hT inst.s inst.markedSet v := by
        rw [hact v, hpart_v]
      let p : Fin inst.n := inst.hT.treeParent inst.s v
      have hread_p : t.mem (base + inst.n + v.val) = p.val := by
        rw [hframe _ (Or.inl (by have := v.isLt; omega))]
        exact hpar_mem v
      have hcp_lt : t.mem (base + 4 * inst.n + p.val) < inst.n := by
        rw [hact p]
        have hp_not : p ∉ (activeChildren inst.hT inst.s inst.markedSet p).filter
            (fun c ↦ inst.n - k ≤ (qEquiv.symm c).val) := by
          intro hp
          exact ((mem_activeChildren_iff inst.hT inst.s).mp (Finset.mem_filter.mp hp).1).1.ne rfl
        have hlt : ((activeChildren inst.hT inst.s inst.markedSet p).filter
            (fun c ↦ inst.n - k ≤ (qEquiv.symm c).val)).card <
            (Finset.univ : Finset (Fin inst.n)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun h ↦ hp_not (by rw [h]; exact Finset.mem_univ p)⟩)
        simpa [partCnt] using hlt
      have hsafe : BottomUpStepSafe w (a, k) t := by
        dsimp only [BottomUpStepSafe, a]
        rw [hread_v, hread_p]
        exact ⟨by omega, hfit1, hfit_fr.of_le (by omega),
          hfit_fr.of_le (by have := v.isLt; omega),
          hfit_fr.of_le (by have := v.isLt; omega),
          hfit_fr.of_le (by have := v.isLt; omega),
          hfit_fr.of_le (by have := v.isLt; omega),
          hfit_fr.of_le (by have := p.isLt; omega),
          hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
          by have := v.isLt; omega, by have := v.isLt; have := p.isLt; omega⟩
      have hcond_iff : (t.mem (base + 3 * inst.n + v.val) = 1 ∨
          0 < t.mem (base + 4 * inst.n + v.val)) ↔ dpHasM inst.hT inst.s inst.markedSet v := by
        rw [hread_im, hread_ac, dpHasM_iff]
        by_cases hvM : v ∈ inst.markedSet <;> simp [hvM]
      have hpart_update : ∀ u : Fin inst.n,
          partCnt (k + 1) u =
            if dpHasM inst.hT inst.s inst.markedSet v ∧ v ≠ inst.s ∧ u = p then
              partCnt k u + 1
            else partCnt k u := by
        intro u
        dsimp only [partCnt]
        let S1 := (activeChildren inst.hT inst.s inst.markedSet u).filter
          (fun c ↦ inst.n - (k + 1) ≤ (qEquiv.symm c).val)
        let S0 := (activeChildren inst.hT inst.s inst.markedSet u).filter
          (fun c ↦ inst.n - k ≤ (qEquiv.symm c).val)
        by_cases hcond : dpHasM inst.hT inst.s inst.markedSet v ∧ v ≠ inst.s ∧ u = p
        · obtain ⟨hhas_v, hv_ne, rfl⟩ := hcond
          rw [ite_pos' ⟨hhas_v, hv_ne, rfl⟩]
          have hv_act : v ∈ activeChildren inst.hT inst.s inst.markedSet p :=
            (mem_activeChildren_iff_dpHasM inst.hT inst.s).mpr
              ⟨inst.hT.isChild_treeParent hv_ne, hhas_v⟩
          have hv_not0 : v ∉ S0 := by
            intro hv0
            have hle := (Finset.mem_filter.mp hv0).2
            rw [hv_pos] at hle; dsimp only [idx] at hle; omega
          have hS1_eq : S1 = insert v S0 := by
            ext c
            simp only [S1, S0, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hc, hle⟩
              by_cases hcv : c = v
              · exact Or.inl hcv
              · right; refine ⟨hc, ?_⟩
                have hne_idx : (qEquiv.symm c).val ≠ inst.n - (k + 1) := by
                  intro heq
                  apply hcv
                  have hqeq : qEquiv.symm c = idx := Fin.ext heq
                  have := congrArg qEquiv hqeq
                  simpa [qEquiv, v] using this
                omega
            · rintro (rfl | ⟨hc, hle⟩)
              · exact ⟨hv_act, by rw [hv_pos]⟩
              · exact ⟨hc, by omega⟩
          change S1.card = S0.card + 1
          rw [hS1_eq, Finset.card_insert_of_notMem hv_not0]
        · rw [ite_neg' hcond]
          congr 1
          ext c
          simp only [Finset.mem_filter]
          refine and_congr_right fun hc ↦ ⟨fun hle ↦ ?_, fun hle ↦ by omega⟩
          by_contra hlt
          have heq : (qEquiv.symm c).val = inst.n - (k + 1) := by omega
          have hcv : c = v := by
            have := congrArg qEquiv (Fin.ext heq : qEquiv.symm c = idx)
            simpa [qEquiv, v] using this
          subst hcv
          obtain ⟨huc, hhas_v⟩ := (mem_activeChildren_iff_dpHasM inst.hT inst.s).mp hc
          exact hcond ⟨hhas_v, huc.ne_root, (inst.hT.isAncestor_treeParent_of_isChild huc).symm⟩
      have hmc_step : memoryCost (bottomUpStep (a, k)) t ≤ 7 := by
        simp only [bottomUpStep, a]
        exact (memoryCost_read_bind_le fun _ _ ↦
          memoryCost_read_bind_le fun _ _ ↦
            memoryCost_read_bind_le fun _ _ ↦
              memoryCost_ite_le
                (memoryCost_write_bind_le fun _ _ ↦
                  memoryCost_ite_le
                    (memoryCost_read_bind_le fun _ _ ↦
                      memoryCost_read_bind_le fun _ _ ↦
                        memoryCost_write_bind_le fun _ _ ↦
                          by rw [memoryCost_pure])
                    (by rw [memoryCost_pure]; omega))
                (by rw [memoryCost_pure]; omega)).trans (by omega)
      have hres_step : (Memory.spec 0).clientResult t (bottomUpStep (a, k)) = k + 1 := by
        simp only [bottomUpStep, a]
        rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_write, clientResult_bind_read, clientResult_bind_read,
            clientResult_bind_write, clientResult_pure]
        · rw [clientResult_bind_write, clientResult_pure]
        · rw [clientResult_pure]
      by_cases hhas_v : dpHasM inst.hT inst.s inst.markedSet v
      · have hcond_pos : t.mem (base + 3 * inst.n + v.val) = 1 ∨
            0 < t.mem (base + 4 * inst.n + v.val) := hcond_iff.mpr hhas_v
        by_cases hv_ne : v ≠ inst.s
        · have hv_ne_val : v.val ≠ inst.s.val := fun h ↦ hv_ne (Fin.ext h)
          let t1 : Memory.State :=
            ⟨Function.update (Function.update t.mem (base + 5 * inst.n + v.val) 1)
              (base + 4 * inst.n + p.val) (t.mem (base + 4 * inst.n + p.val) + 1), t.frontier⟩
          have hvh_step : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (bottomUpStep (a, k))) := by
            simp only [bottomUpStep, a]
            refine validHistory_read_bind (by rw [htfr]; omega) ?_
            rw [hread_v]
            refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
            refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
            rw [ite_pos' hcond_pos]
            refine validHistory_write_bind (by rw [htfr]; have := v.isLt; omega) hfit1 ?_
            rw [ite_pos' hv_ne_val]
            have hrp : Function.update t.mem (base + 5 * inst.n + v.val) 1
                (base + inst.n + v.val) = p.val := by
              rw [Function.update_of_ne (by have := v.isLt; omega), hread_p]
            refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
            dsimp only
            rw [hrp]
            have hrcp : Function.update t.mem (base + 5 * inst.n + v.val) 1
                (base + 4 * inst.n + p.val) = t.mem (base + 4 * inst.n + p.val) :=
              Function.update_of_ne (by have := p.isLt; omega) _ _
            refine validHistory_read_bind (by rw [htfr]; have := p.isLt; omega) ?_
            dsimp only
            rw [hrcp]
            exact validHistory_write_bind (by rw [htfr]; have := p.isLt; omega)
              (hfit_fr.of_le (by omega)) (validHistory_pure w _ _)
          have hst_step : (Memory.spec 0).clientState t (bottomUpStep (a, k)) = t1 := by
            simp only [bottomUpStep, a]
            rw [clientState_bind_read, hread_v, clientState_bind_read, clientState_bind_read,
              ite_pos' hcond_pos, clientState_bind_write, ite_pos' hv_ne_val,
              clientState_bind_read]
            dsimp only
            rw [Function.update_of_ne (by have := v.isLt; omega), hread_p,
              clientState_bind_read]
            dsimp only
            rw [Function.update_of_ne (by have := p.isLt; omega),
              clientState_bind_write, clientState_pure]
          have hframe1 : ∀ x, x < base + 4 * inst.n ∨ base + 6 * inst.n ≤ x →
              t1.mem x = s_mark.mem x := fun x hx ↦ by
            dsimp only [t1]
            rw [Function.update_of_ne (by have := p.isLt; omega),
              Function.update_of_ne (by have := v.isLt; omega)]
            exact hframe x hx
          have hact1 : ∀ u : Fin inst.n,
              t1.mem (base + 4 * inst.n + u.val) = partCnt (k + 1) u := by
            intro u
            dsimp only [t1]
            rw [hpart_update u]
            by_cases hup : u = p
            · subst hup
              rw [ite_pos' ⟨hhas_v, hv_ne, rfl⟩, Function.update_self, hact p]
            · rw [ite_neg' (by tauto),
                Function.update_of_ne (by intro h; exact hup (Fin.ext (by omega))),
                Function.update_of_ne (by have := u.isLt; omega), hact u]
          have hhas1 : ∀ i : Fin inst.n, t1.mem (base + 5 * inst.n + (q i).val) =
              if inst.n - (k + 1) ≤ i.val then
                @ite ℕ (dpHasM inst.hT inst.s inst.markedSet (q i))
                  (Classical.propDecidable _) 1 0
              else 0 := by
            intro i
            dsimp only [t1]
            rw [Function.update_of_ne (by have := p.isLt; omega)]
            by_cases hi : i = idx
            · subst hi
              rw [Function.update_self, ite_pos' (by dsimp only [idx]; omega), ite_pos' hhas_v]
            · have hqne : q i ≠ v := fun h ↦ hi (hq.bijective.1 h)
              rw [Function.update_of_ne (by intro h; exact hqne (Fin.ext (by omega))), hhas i]
              have hne_val : i.val ≠ inst.n - (k + 1) := fun h ↦ hi (Fin.ext h)
              by_cases hle : inst.n - k ≤ i.val
              · simp only [hle, ↓reduceIte, show inst.n - (k + 1) ≤ i.val by omega]
              · simp only [hle, ↓reduceIte, show ¬ (inst.n - (k + 1) ≤ i.val) by omega]
          obtain ⟨hs_r, hvh_r, hmc_r, hfr_e, hframe_e, hact_e, hhas_e⟩ :=
            ih (k + 1) t1 (by omega) htfr hframe1 hact1 hhas1
          refine ⟨⟨hsafe, by rw [hst_step, hres_step]; exact hs_r⟩,
            validHistory_bind_step hvh_step (by rw [hst_step, hres_step]; exact hvh_r), ?_,
            by rw [clientState_iterate_succ, hst_step, hres_step]; exact hfr_e,
            by rw [clientState_iterate_succ, hst_step, hres_step]; exact hframe_e,
            by rw [clientState_iterate_succ, hst_step, hres_step]; exact hact_e,
            by rw [clientState_iterate_succ, hst_step, hres_step]; exact hhas_e⟩
          rw [memoryCost_iterate_succ, hst_step, hres_step]
          omega
        · push Not at hv_ne
          let t1 : Memory.State :=
            ⟨Function.update t.mem (base + 5 * inst.n + v.val) 1, t.frontier⟩
          have hvh_step : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (bottomUpStep (a, k))) := by
            simp only [bottomUpStep, a]
            refine validHistory_read_bind (by rw [htfr]; omega) ?_
            rw [hread_v]
            refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
            refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
            rw [ite_pos' hcond_pos]
            refine validHistory_write_bind (by rw [htfr]; have := v.isLt; omega) hfit1 ?_
            rw [ite_neg' (by simp [hv_ne])]
            exact validHistory_pure w _ _
          have hst_step : (Memory.spec 0).clientState t (bottomUpStep (a, k)) = t1 := by
            simp only [bottomUpStep, a]
            rw [clientState_bind_read, hread_v, clientState_bind_read, clientState_bind_read,
              ite_pos' hcond_pos, clientState_bind_write, ite_neg' (by simp [hv_ne]),
              clientState_pure]
          have hframe1 : ∀ x, x < base + 4 * inst.n ∨ base + 6 * inst.n ≤ x →
              t1.mem x = s_mark.mem x := fun x hx ↦ by
            dsimp only [t1]
            rw [Function.update_of_ne (by have := v.isLt; omega)]
            exact hframe x hx
          have hact1 : ∀ u : Fin inst.n,
              t1.mem (base + 4 * inst.n + u.val) = partCnt (k + 1) u := by
            intro u
            dsimp only [t1]
            rw [hpart_update u, ite_neg' (by tauto),
              Function.update_of_ne (by have := u.isLt; omega), hact u]
          have hhas1 : ∀ i : Fin inst.n, t1.mem (base + 5 * inst.n + (q i).val) =
              if inst.n - (k + 1) ≤ i.val then
                @ite ℕ (dpHasM inst.hT inst.s inst.markedSet (q i))
                  (Classical.propDecidable _) 1 0
              else 0 := by
            intro i
            dsimp only [t1]
            by_cases hi : i = idx
            · subst hi
              rw [Function.update_self, ite_pos' (by dsimp only [idx]; omega), ite_pos' hhas_v]
            · have hqne : q i ≠ v := fun h ↦ hi (hq.bijective.1 h)
              rw [Function.update_of_ne (by intro h; exact hqne (Fin.ext (by omega))), hhas i]
              have hne_val : i.val ≠ inst.n - (k + 1) := fun h ↦ hi (Fin.ext h)
              by_cases hle : inst.n - k ≤ i.val
              · simp only [hle, ↓reduceIte, show inst.n - (k + 1) ≤ i.val by omega]
              · simp only [hle, ↓reduceIte, show ¬ (inst.n - (k + 1) ≤ i.val) by omega]
          obtain ⟨hs_r, hvh_r, hmc_r, hfr_e, hframe_e, hact_e, hhas_e⟩ :=
            ih (k + 1) t1 (by omega) htfr hframe1 hact1 hhas1
          refine ⟨⟨hsafe, by rw [hst_step, hres_step]; exact hs_r⟩,
            validHistory_bind_step hvh_step (by rw [hst_step, hres_step]; exact hvh_r), ?_,
            by rw [clientState_iterate_succ, hst_step, hres_step]; exact hfr_e,
            by rw [clientState_iterate_succ, hst_step, hres_step]; exact hframe_e,
            by rw [clientState_iterate_succ, hst_step, hres_step]; exact hact_e,
            by rw [clientState_iterate_succ, hst_step, hres_step]; exact hhas_e⟩
          rw [memoryCost_iterate_succ, hst_step, hres_step]
          omega
      · have hcond_neg : ¬ (t.mem (base + 3 * inst.n + v.val) = 1 ∨
            0 < t.mem (base + 4 * inst.n + v.val)) := fun h ↦ hhas_v (hcond_iff.mp h)
        have hvh_step : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (bottomUpStep (a, k))) := by
          simp only [bottomUpStep, a]
          refine validHistory_read_bind (by rw [htfr]; omega) ?_
          rw [hread_v]
          refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
          refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
          rw [ite_neg' hcond_neg]
          exact validHistory_pure w _ _
        have hst_step : (Memory.spec 0).clientState t (bottomUpStep (a, k)) = t := by
          simp only [bottomUpStep, a]
          rw [clientState_bind_read, hread_v, clientState_bind_read, clientState_bind_read,
            ite_neg' hcond_neg, clientState_pure]
        have hact1 : ∀ u : Fin inst.n,
            t.mem (base + 4 * inst.n + u.val) = partCnt (k + 1) u := by
          intro u
          rw [hpart_update u, ite_neg' (by tauto), hact u]
        have hhas1 : ∀ i : Fin inst.n, t.mem (base + 5 * inst.n + (q i).val) =
            if inst.n - (k + 1) ≤ i.val then
              @ite ℕ (dpHasM inst.hT inst.s inst.markedSet (q i))
                (Classical.propDecidable _) 1 0
            else 0 := by
          intro i
          rw [hhas i]
          by_cases hi : i = idx
          · subst hi
            rw [ite_neg' (by dsimp only [idx]; omega), ite_pos' (by dsimp only [idx]; omega),
              ite_neg' hhas_v]
          · have hne_val : i.val ≠ inst.n - (k + 1) := fun h ↦ hi (Fin.ext h)
            by_cases hle : inst.n - k ≤ i.val
            · simp only [hle, ↓reduceIte, show inst.n - (k + 1) ≤ i.val by omega]
            · simp only [hle, ↓reduceIte, show ¬ (inst.n - (k + 1) ≤ i.val) by omega]
        obtain ⟨hs_r, hvh_r, hmc_r, hfr_e, hframe_e, hact_e, hhas_e⟩ :=
          ih (k + 1) t (by omega) htfr hframe hact1 hhas1
        refine ⟨⟨hsafe, by rw [hst_step, hres_step]; exact hs_r⟩,
          validHistory_bind_step hvh_step (by rw [hst_step, hres_step]; exact hvh_r), ?_,
          by rw [clientState_iterate_succ, hst_step, hres_step]; exact hfr_e,
          by rw [clientState_iterate_succ, hst_step, hres_step]; exact hframe_e,
          by rw [clientState_iterate_succ, hst_step, hres_step]; exact hact_e,
          by rw [clientState_iterate_succ, hst_step, hres_step]; exact hhas_e⟩
        rw [memoryCost_iterate_succ, hst_step, hres_step]
        omega
  exact hloop inst.n 0 s_mark (Nat.zero_add _) hfr (fun _ _ ↦ rfl)
    (fun u ↦ by
      rw [hact0 u]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _; have := (qEquiv.symm c).isLt; omega)
    (fun i ↦ by rw [hhas0 (q i), ite_neg' (by have := i.isLt; omega)])

private lemma dpPass_le_f (inst : FLCAInstance) (v : Fin inst.n) :
    dpBudget inst.hT inst.s inst.markedSet inst.f v ≤ inst.f ∧
    dpPass inst.hT inst.s inst.markedSet inst.f v ≤ inst.f := by
  suffices ∀ (d : ℕ) (v : Fin inst.n), inst.T.vertexLength inst.s v = d →
      dpBudget inst.hT inst.s inst.markedSet inst.f v ≤ inst.f ∧
      dpPass inst.hT inst.s inst.markedSet inst.f v ≤ inst.f from
    this (inst.T.vertexLength inst.s v) v rfl
  intro d
  induction d with
  | zero =>
    intro v hv
    have hvs : v = inst.s := (inst.hT.vertexLength_eq_zero_iff (o := inst.s)).mp hv
    subst hvs
    have hb : dpBudget inst.hT inst.s inst.markedSet inst.f inst.s = inst.f := dpBudget_root _ _ _ _
    exact ⟨hb.le, (dpPass_le_budget _ _ _ _ _).trans hb.le⟩
  | succ k ih =>
    intro v hv
    have hne : v ≠ inst.s := by
      intro h; subst h; rw [vertexLength_self] at hv; omega
    have hpar_len : inst.T.vertexLength inst.s (inst.hT.treeParent inst.s v) = k := by
      have := inst.hT.vertexLength_treeParent_add_one hne; omega
    have hpar := (ih _ hpar_len).2
    have hb : dpBudget inst.hT inst.s inst.markedSet inst.f v ≤ inst.f := by
      rw [dpBudget_ne_root _ _ _ _ hne]
      split_ifs
      · exact hpar
      · exact Nat.zero_le _
    exact ⟨hb, (dpPass_le_budget _ _ _ _ _).trans hb⟩

private lemma topDown_spec (inst : FLCAInstance) {w base : ℕ}
    (q : Fin inst.n → Fin inst.n) (hq : IsTreeTopOrder inst q)
    (s_bu : Memory.State)
    (hfr : s_bu.frontier = base + (8 * inst.n + 1))
    (hfit_fr : Fits w (base + (8 * inst.n + 1)))
    (hfit_f : Fits w inst.f)
    (hfit1 : Fits w 1)
    (hq_mem : ∀ i : Fin inst.n, s_bu.mem (base + i.val) = (q i).val)
    (hpar_mem : ∀ v : Fin inst.n, s_bu.mem (base + inst.n + v.val) =
      (inst.hT.treeParent inst.s v).val)
    (hinM_mem : ∀ v : Fin inst.n, s_bu.mem (base + 3 * inst.n + v.val) =
      if v ∈ inst.markedSet then 1 else 0)
    (hact_mem : ∀ v : Fin inst.n, s_bu.mem (base + 4 * inst.n + v.val) =
      dpActiveCnt inst.hT inst.s inst.markedSet v)
    (hhas_mem : ∀ v : Fin inst.n, s_bu.mem (base + 5 * inst.n + v.val) =
      @ite ℕ (dpHasM inst.hT inst.s inst.markedSet v) (Classical.propDecidable _) 1 0)
    (hpass0 : ∀ v : Fin inst.n, s_bu.mem (base + 6 * inst.n + v.val) = 0) :
    let a : TopDownArgs :=
      ⟨inst.s.val, inst.f, base, base + inst.n, base + 3 * inst.n,
        base + 4 * inst.n, base + 5 * inst.n, base + 6 * inst.n, base + 7 * inst.n⟩
    let prog := iterate topDownStep a inst.n (0, 0)
    let s_td := (Memory.spec 0).clientState s_bu prog
    let res := (Memory.spec 0).clientResult s_bu prog
    let outVerts : List (Fin inst.n) :=
      ((List.finRange inst.n).map q).filter
        (fun v ↦ @decide (dpEmits inst.hT inst.s inst.markedSet inst.f v)
          (Classical.propDecidable _))
    iterationSafe topDownStep TopDownStepSafe w a inst.n (0, 0) s_bu ∧
    (Memory.spec w).ValidHistory s_bu ((Memory.spec w).clientHistory s_bu prog) ∧
    memoryCost prog s_bu ≤ 8 * inst.n ∧
    s_td.frontier = base + (8 * inst.n + 1) ∧
    res.2 = outVerts.length ∧
    Block.HoldsList (base + 7 * inst.n + 1) (outVerts.map Fin.val) s_td.mem := by
  classical
  let a : TopDownArgs :=
    ⟨inst.s.val, inst.f, base, base + inst.n, base + 3 * inst.n,
      base + 4 * inst.n, base + 5 * inst.n, base + 6 * inst.n, base + 7 * inst.n⟩
  let qEquiv : Fin inst.n ≃ Fin inst.n := Equiv.ofBijective q hq.bijective
  let prefList (k : ℕ) : List (Fin inst.n) :=
    (((List.finRange inst.n).take k).map q).filter
      (fun v ↦ @decide (dpEmits inst.hT inst.s inst.markedSet inst.f v)
        (Classical.propDecidable _))
  have hpref_len_le : ∀ k, (prefList k).length ≤ k := fun k ↦
    (List.length_filter_le _ _).trans (by simp [List.length_take])
  have hloop : ∀ (rem k outLen : ℕ) (t : Memory.State),
      k + rem = inst.n →
      outLen = (prefList k).length →
      t.frontier = base + (8 * inst.n + 1) →
      (∀ x, x < base + 6 * inst.n → t.mem x = s_bu.mem x) →
      (∀ i : Fin inst.n, t.mem (base + 6 * inst.n + (q i).val) =
        if i.val < k then dpPass inst.hT inst.s inst.markedSet inst.f (q i) else 0) →
      Block.HoldsList (base + 7 * inst.n + 1) ((prefList k).map Fin.val) t.mem →
      let prog := iterate topDownStep a rem (k, outLen)
      let t' := (Memory.spec 0).clientState t prog
      let res := (Memory.spec 0).clientResult t prog
      iterationSafe topDownStep TopDownStepSafe w a rem (k, outLen) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 8 * rem ∧
      t'.frontier = base + (8 * inst.n + 1) ∧
      res.2 = (prefList inst.n).length ∧
      Block.HoldsList (base + 7 * inst.n + 1) ((prefList inst.n).map Fin.val) t'.mem := by
    intro rem
    induction rem with
    | zero =>
      intro k outLen t hkrem hout htfr _ _ hholds
      have hkn : k = inst.n := by omega
      subst hkn
      refine ⟨trivial, validHistory_pure w t _, by rw [memoryCost_iterate_zero],
        htfr, hout, hholds⟩
    | succ rem' ih =>
      intro k outLen t hkrem hout htfr hframe hpass hholds
      let idx : Fin inst.n := ⟨k, by omega⟩
      let v : Fin inst.n := q idx
      let p : Fin inst.n := inst.hT.treeParent inst.s v
      have hout_le_k : outLen ≤ k := hout ▸ hpref_len_le k
      have hread_v : t.mem (base + k) = v.val := by
        rw [hframe _ (by omega)]; exact hq_mem idx
      have hread_hm : t.mem (base + 5 * inst.n + v.val) =
          @ite ℕ (dpHasM inst.hT inst.s inst.markedSet v) (Classical.propDecidable _) 1 0 := by
        rw [hframe _ (by have := v.isLt; omega)]; exact hhas_mem v
      have hread_p : t.mem (base + inst.n + v.val) = p.val := by
        rw [hframe _ (by have := v.isLt; omega)]; exact hpar_mem v
      have hread_im :
          t.mem (base + 3 * inst.n + v.val) = if v ∈ inst.markedSet then 1 else 0 := by
        rw [hframe _ (by have := v.isLt; omega)]; exact hinM_mem v
      have hread_ac : t.mem (base + 4 * inst.n + v.val) =
          dpActiveCnt inst.hT inst.s inst.markedSet v := by
        rw [hframe _ (by have := v.isLt; omega)]; exact hact_mem v
      have hb_eq : (if v.val = inst.s.val then inst.f
          else if t.mem (base + 5 * inst.n + v.val) = 1 then t.mem (base + 6 * inst.n + p.val)
          else 0) = dpBudget inst.hT inst.s inst.markedSet inst.f v := by
        by_cases hvs : v = inst.s
        · rw [hvs, ite_pos' rfl, dpBudget_root]
        · have hvs_val : v.val ≠ inst.s.val := fun h ↦ hvs (Fin.ext h)
          rw [ite_neg' hvs_val, hread_hm, dpBudget_ne_root _ _ _ _ hvs]
          by_cases hhas : dpHasM inst.hT inst.s inst.markedSet v
          · simp only [hhas, ↓reduceIte]
            let ip := qEquiv.symm p
            have hip_eq : q ip = p := qEquiv.apply_symm_apply p
            have hip_lt : ip.val < k := hq.parent_before ip idx hvs hip_eq
            have hpass_p := hpass ip
            rw [hip_eq, ite_pos' hip_lt] at hpass_p
            exact hpass_p
          · simp only [hhas, ↓reduceIte, Nat.zero_ne_one]
      have hhas_of_b_pos : 0 < dpBudget inst.hT inst.s inst.markedSet inst.f v →
          dpHasM inst.hT inst.s inst.markedSet v := by
        intro hbpos
        by_cases hvs : v = inst.s
        · rw [hvs]
          obtain ⟨m, hm⟩ := inst.markedSet_nonempty
          exact (dpHasM_iff_exists_mem inst.hT inst.s inst.markedSet inst.s).mpr
            ⟨m, hm, inst.hT.isAncestor_root inst.s m⟩
        · by_contra hnot
          have := dpBudget_eq_zero_of_not_hasM inst.hT inst.s inst.markedSet inst.f hvs hnot
          omega
      have hsafe : TopDownStepSafe w (a, (k, outLen)) t := by
        dsimp only [TopDownStepSafe, a]
        rw [hread_v, hread_p, hb_eq, hread_ac, hread_im]
        refine ⟨hfit1, hfit_fr.of_le (by omega), hfit_fr.of_le (by have := v.isLt; omega),
          hfit_fr.of_le (by have := v.isLt; omega), hfit_fr.of_le (by have := p.isLt; omega),
          hfit_fr.of_le (by have := v.isLt; omega), hfit_fr.of_le (by have := v.isLt; omega),
          hfit_fr.of_le (by have := v.isLt; omega), hfit_fr.of_le (by omega),
          hfit_fr.of_le (by omega), hfit_fr.of_le (by omega), ?_⟩
        intro hbpos hvnotM hac1 hge
        have hhas := hhas_of_b_pos hbpos
        have hvnot : v ∉ inst.markedSet := by intro h; simp [h] at hvnotM
        have hac_pos : 0 < dpActiveCnt inst.hT inst.s inst.markedSet v := by
          rcases (dpHasM_iff inst.hT inst.s inst.markedSet v).mp hhas with h | h
          · exact (hvnot h).elim
          · exact h
        omega
      have hpref_succ : prefList (k + 1) =
          if dpEmits inst.hT inst.s inst.markedSet inst.f v then prefList k ++ [v]
          else prefList k := by
        dsimp only [prefList]
        have htake : (List.finRange inst.n).take (k + 1) =
            (List.finRange inst.n).take k ++ [idx] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp [idx]
        rw [htake, List.map_append, List.filter_append]
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, v]
        by_cases h : dpEmits inst.hT inst.s inst.markedSet inst.f (q idx) <;>
          simp [h]
      have hmc_step : memoryCost (topDownStep (a, (k, outLen))) t ≤ 8 := by
        simp only [topDownStep, a]
        have hcont_mc : ∀ (v' b' : ℕ) (s' : Memory.State),
            memoryCost
              (if 0 < b' then do
                let im ← Memory.read (base + 3 * inst.n + v')
                let ac ← Memory.read (base + 4 * inst.n + v')
                if im = 1 then do
                  Memory.write (base + 7 * inst.n + 1 + outLen) v'
                  pure (k + 1, outLen + 1)
                else if ac = 1 then do
                  Memory.write (base + 6 * inst.n + v') b'
                  pure (k + 1, outLen)
                else if b' < ac then do
                  Memory.write (base + 7 * inst.n + 1 + outLen) v'
                  pure (k + 1, outLen + 1)
                else do
                  Memory.write (base + 6 * inst.n + v') (b' - (ac - 1))
                  pure (k + 1, outLen)
              else pure (k + 1, outLen)) s' ≤ 3 := fun v' b' s' ↦
          (memoryCost_ite_le
            (memoryCost_read_bind_le fun _ _ ↦
              memoryCost_read_bind_le fun _ _ ↦
                memoryCost_ite_le
                  (memoryCost_write_bind_le fun _ _ ↦ by rw [memoryCost_pure])
                  (memoryCost_ite_le
                    (memoryCost_write_bind_le fun _ _ ↦ by rw [memoryCost_pure])
                    (memoryCost_ite_le
                      (memoryCost_write_bind_le fun _ _ ↦ by rw [memoryCost_pure])
                      (memoryCost_write_bind_le fun _ _ ↦ by rw [memoryCost_pure]))))
            (by rw [memoryCost_pure]; omega)).trans (by omega)
        refine (memoryCost_read_bind_le fun v' _ ↦
          memoryCost_read_bind_le fun _ _ ↦
            memoryCost_ite_le (k := 5)
              (by
                rw [memoryCost_bind_eq, memoryCost_pure, clientResult_pure, clientState_pure,
                  Nat.zero_add]
                exact (hcont_mc v' inst.f _).trans (by decide))
              (memoryCost_ite_le (k := 5)
                (memoryCost_read_bind_le fun _ _ ↦
                  memoryCost_read_bind_le fun b' s' ↦ (hcont_mc v' b' s').trans (by decide))
                (by
                  rw [memoryCost_bind_eq, memoryCost_pure, clientResult_pure, clientState_pure,
                    Nat.zero_add]
                  exact (hcont_mc v' 0 _).trans (by decide)))).trans (by omega)
      set b := dpBudget inst.hT inst.s inst.markedSet inst.f v
      let cont (b' : ℕ) : Memory.Prog (ℕ × ℕ) :=
        if 0 < b' then do
          let im ← Memory.read (base + 3 * inst.n + v.val)
          let ac ← Memory.read (base + 4 * inst.n + v.val)
          if im = 1 then do
            Memory.write (base + 7 * inst.n + 1 + outLen) v.val
            pure (k + 1, outLen + 1)
          else if ac = 1 then do
            Memory.write (base + 6 * inst.n + v.val) b'
            pure (k + 1, outLen)
          else if b' < ac then do
            Memory.write (base + 7 * inst.n + 1 + outLen) v.val
            pure (k + 1, outLen + 1)
          else do
            Memory.write (base + 6 * inst.n + v.val) (b' - (ac - 1))
            pure (k + 1, outLen)
        else pure (k + 1, outLen)
      have hstep_vh :
          (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (cont b)) →
          (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (topDownStep (a, (k, outLen)))) := by
        intro hcont
        simp only [topDownStep, a]
        refine validHistory_read_bind (by rw [htfr]; omega) ?_
        rw [hread_v]
        refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
        refine validHistory_ite (fun hvs ↦ ?_) (fun hvs ↦ ?_)
        · refine validHistory_bind_step (validHistory_pure w _ _) ?_
          have hb_val : inst.f = b := by rw [← hb_eq, ite_pos' hvs]
          rw [clientState_pure, clientResult_pure, hb_val]
          exact hcont
        · refine validHistory_ite (fun hhm ↦ ?_) (fun hhm ↦ ?_)
          · refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
            rw [hread_p]
            refine validHistory_read_bind (by rw [htfr]; have := p.isLt; omega) ?_
            have hb_val : t.mem (base + 6 * inst.n + p.val) = b := by
              rw [← hb_eq, ite_neg' hvs, ite_pos' hhm]
            rw [hb_val]
            exact hcont
          · refine validHistory_bind_step (validHistory_pure w _ _) ?_
            have hb_val : b = 0 := by rw [← hb_eq, ite_neg' hvs, ite_neg' hhm]
            rw [clientState_pure, clientResult_pure]
            rw [hb_val] at hcont
            exact hcont
      have hstep_st : (Memory.spec 0).clientState t (topDownStep (a, (k, outLen))) =
          (Memory.spec 0).clientState t (cont b) := by
        simp only [topDownStep, a]
        rw [clientState_bind_read, hread_v, clientState_bind_read]
        split_ifs with hvs hhm
        · rw [clientState_bind (D := Memory.spec 0), clientState_pure, clientResult_pure]
          have hb_val : b = inst.f := by rw [← hb_eq, ite_pos' hvs]
          rw [hb_val]
        · rw [clientState_bind_read, hread_p, clientState_bind_read]
          have hb_val : b = t.mem (base + 6 * inst.n + p.val) := by
            rw [← hb_eq, ite_neg' hvs, ite_pos' hhm]
          rw [hb_val]
        · rw [clientState_bind (D := Memory.spec 0), clientState_pure, clientResult_pure]
          have hb_val : b = 0 := by rw [← hb_eq, ite_neg' hvs, ite_neg' hhm]
          rw [hb_val]
      have hstep_res : (Memory.spec 0).clientResult t (topDownStep (a, (k, outLen))) =
          (Memory.spec 0).clientResult t (cont b) := by
        simp only [topDownStep, a]
        rw [clientResult_bind_read, hread_v, clientResult_bind_read]
        split_ifs with hvs hhm
        · rw [clientResult_bind (D := Memory.spec 0), clientState_pure, clientResult_pure]
          have hb_val : b = inst.f := by rw [← hb_eq, ite_pos' hvs]
          rw [hb_val]
        · rw [clientResult_bind_read, hread_p, clientResult_bind_read]
          have hb_val : b = t.mem (base + 6 * inst.n + p.val) := by
            rw [← hb_eq, ite_neg' hvs, ite_pos' hhm]
          rw [hb_val]
        · rw [clientResult_bind (D := Memory.spec 0), clientState_pure, clientResult_pure]
          have hb_val : b = 0 := by rw [← hb_eq, ite_neg' hvs, ite_neg' hhm]
          rw [hb_val]
      have hb_le_f : b ≤ inst.f := (dpPass_le_f inst v).1
      -- Helper to update `hpass` when `bPass + v` is untouched (`dpPass v = 0`):
      have hpass_unchanged : dpPass inst.hT inst.s inst.markedSet inst.f v = 0 →
          ∀ i : Fin inst.n, t.mem (base + 6 * inst.n + (q i).val) =
            if i.val < k + 1 then dpPass inst.hT inst.s inst.markedSet inst.f (q i) else 0 := by
        intro hdp0 i
        rw [hpass i]
        by_cases hi : i = idx
        · subst hi
          rw [ite_neg' (by dsimp only [idx]; omega), ite_pos' (by dsimp only [idx]; omega)]
          exact hdp0.symm
        · have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
          by_cases hlt : i.val < k
          · rw [ite_pos' hlt, ite_pos' (by omega)]
          · rw [ite_neg' hlt, ite_neg' (by omega)]
      -- Now split on `0 < b` and the 4 inner branches cleanly!
      by_cases hbpos : 0 < b
      · -- Helper for emit branch (`emits = true`, `dpPass v = 0`, write `v` to `bOut + 1 + outLen`)
        have hemit_finish :
            dpEmits inst.hT inst.s inst.markedSet inst.f v →
            dpPass inst.hT inst.s inst.markedSet inst.f v = 0 →
            (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (topDownStep (a, (k, outLen)))) →
            (Memory.spec 0).clientState t (topDownStep (a, (k, outLen))) =
              ⟨Function.update t.mem (base + 7 * inst.n + 1 + outLen) v.val, t.frontier⟩ →
            (Memory.spec 0).clientResult t (topDownStep (a, (k, outLen))) = (k + 1, outLen + 1) →
            iterationSafe topDownStep TopDownStepSafe w a (rem' + 1) (k, outLen) t ∧
            (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (iterate topDownStep a (rem' + 1) (k, outLen))) ∧
            memoryCost (iterate topDownStep a (rem' + 1) (k, outLen)) t ≤ 8 * (rem' + 1) ∧
            ((Memory.spec 0).clientState t
              (iterate topDownStep a (rem' + 1) (k, outLen))).frontier = base + (8 * inst.n + 1) ∧
            ((Memory.spec 0).clientResult t (iterate topDownStep a (rem' + 1) (k, outLen))).2 =
              (prefList inst.n).length ∧
            Block.HoldsList (base + 7 * inst.n + 1) ((prefList inst.n).map Fin.val)
              ((Memory.spec 0).clientState t
                (iterate topDownStep a (rem' + 1) (k, outLen))).mem := by
          intro hem hdp0 hvh_s hst_s hres_s
          let t1 : Memory.State :=
            ⟨Function.update t.mem (base + 7 * inst.n + 1 + outLen) v.val, t.frontier⟩
          have hholds1 :
              Block.HoldsList (base + 7 * inst.n + 1) ((prefList (k + 1)).map Fin.val) t1.mem := by
            rw [hpref_succ, ite_pos' hem, List.map_append, List.map_cons, List.map_nil]
            have h1 := hholds.append_one v.val
            simpa [t1, hout] using h1
          have hout1 : outLen + 1 = (prefList (k + 1)).length := by
            rw [hpref_succ, ite_pos' hem, List.length_append, List.length_singleton, hout]
          have hframe1 : ∀ x, x < base + 6 * inst.n → t1.mem x = s_bu.mem x := fun x hx ↦ by
            dsimp only [t1]
            rw [Function.update_of_ne (by omega)]
            exact hframe x hx
          have hpass1 : ∀ i : Fin inst.n, t1.mem (base + 6 * inst.n + (q i).val) =
              if i.val < k + 1 then dpPass inst.hT inst.s inst.markedSet inst.f (q i) else 0 := by
            intro i
            dsimp only [t1]
            rw [Function.update_of_ne (by have := (q i).isLt; omega)]
            exact hpass_unchanged hdp0 i
          obtain ⟨hs_r, hvh_r, hmc_r, hfr_e, hres_e, hholds_e⟩ :=
            ih (k + 1) (outLen + 1) t1 (by omega) hout1 htfr hframe1 hpass1 hholds1
          refine ⟨⟨hsafe, by rw [hst_s, hres_s]; exact hs_r⟩,
            validHistory_bind_step hvh_s (by rw [hst_s, hres_s]; exact hvh_r), ?_,
            by rw [clientState_iterate_succ, hst_s, hres_s]; exact hfr_e,
            by rw [clientResult_iterate_succ, hst_s, hres_s]; exact hres_e,
            by rw [clientState_iterate_succ, hst_s, hres_s]; exact hholds_e⟩
          rw [memoryCost_iterate_succ, hst_s, hres_s]
          dsimp only [t1] at hmc_r
          omega
        -- Helper for pass branch (`¬ emits`, write `dpPass v` to `bPass + v`):
        have hpass_finish :
            ¬ dpEmits inst.hT inst.s inst.markedSet inst.f v →
            (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (topDownStep (a, (k, outLen)))) →
            (Memory.spec 0).clientState t (topDownStep (a, (k, outLen))) =
              ⟨Function.update t.mem (base + 6 * inst.n + v.val)
                (dpPass inst.hT inst.s inst.markedSet inst.f v), t.frontier⟩ →
            (Memory.spec 0).clientResult t (topDownStep (a, (k, outLen))) = (k + 1, outLen) →
            iterationSafe topDownStep TopDownStepSafe w a (rem' + 1) (k, outLen) t ∧
            (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (iterate topDownStep a (rem' + 1) (k, outLen))) ∧
            memoryCost (iterate topDownStep a (rem' + 1) (k, outLen)) t ≤ 8 * (rem' + 1) ∧
            ((Memory.spec 0).clientState t
              (iterate topDownStep a (rem' + 1) (k, outLen))).frontier = base + (8 * inst.n + 1) ∧
            ((Memory.spec 0).clientResult t (iterate topDownStep a (rem' + 1) (k, outLen))).2 =
              (prefList inst.n).length ∧
            Block.HoldsList (base + 7 * inst.n + 1) ((prefList inst.n).map Fin.val)
              ((Memory.spec 0).clientState t
                (iterate topDownStep a (rem' + 1) (k, outLen))).mem := by
          intro hnem hvh_s hst_s hres_s
          let t1 : Memory.State :=
            ⟨Function.update t.mem (base + 6 * inst.n + v.val)
              (dpPass inst.hT inst.s inst.markedSet inst.f v), t.frontier⟩
          have hholds1 :
              Block.HoldsList (base + 7 * inst.n + 1) ((prefList (k + 1)).map Fin.val) t1.mem := by
            rw [hpref_succ, ite_neg' hnem]
            intro i
            dsimp only [t1, Block.read]
            rw [Function.update_of_ne (by have := v.isLt; omega)]
            exact hholds i
          have hout1 : outLen = (prefList (k + 1)).length := by
            rw [hpref_succ, ite_neg' hnem, hout]
          have hframe1 : ∀ x, x < base + 6 * inst.n → t1.mem x = s_bu.mem x := fun x hx ↦ by
            dsimp only [t1]
            rw [Function.update_of_ne (by omega)]
            exact hframe x hx
          have hpass1 : ∀ i : Fin inst.n, t1.mem (base + 6 * inst.n + (q i).val) =
              if i.val < k + 1 then dpPass inst.hT inst.s inst.markedSet inst.f (q i) else 0 := by
            intro i
            dsimp only [t1]
            by_cases hi : i = idx
            · subst hi
              rw [Function.update_self, ite_pos' (by dsimp only [idx]; omega)]
            · have hqne : q i ≠ v := fun h ↦ hi (hq.bijective.1 h)
              rw [Function.update_of_ne (by intro h; exact hqne (Fin.ext (by omega))), hpass i]
              have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
              by_cases hlt : i.val < k
              · rw [ite_pos' hlt, ite_pos' (by omega)]
              · rw [ite_neg' hlt, ite_neg' (by omega)]
          obtain ⟨hs_r, hvh_r, hmc_r, hfr_e, hres_e, hholds_e⟩ :=
            ih (k + 1) outLen t1 (by omega) hout1 htfr hframe1 hpass1 hholds1
          refine ⟨⟨hsafe, by rw [hst_s, hres_s]; exact hs_r⟩,
            validHistory_bind_step hvh_s (by rw [hst_s, hres_s]; exact hvh_r), ?_,
            by rw [clientState_iterate_succ, hst_s, hres_s]; exact hfr_e,
            by rw [clientResult_iterate_succ, hst_s, hres_s]; exact hres_e,
            by rw [clientState_iterate_succ, hst_s, hres_s]; exact hholds_e⟩
          rw [memoryCost_iterate_succ, hst_s, hres_s]
          dsimp only [t1] at hmc_r
          omega
        by_cases hvM : v ∈ inst.markedSet
        · refine hemit_finish ((dpEmits_iff _ _ _ _ _).mpr ⟨hbpos, Or.inl hvM⟩)
            (dpPass_eq_zero_of_mem _ _ _ _ hvM) ?_ ?_ ?_
          · refine hstep_vh ?_
            dsimp only [cont]; rw [ite_pos' hbpos]
            refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
            rw [hread_im, ite_pos' hvM]
            refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
            rw [ite_pos' rfl]
            exact validHistory_write_bind (by rw [htfr]; omega)
              (hfit_fr.of_le (by have := v.isLt; omega)) (validHistory_pure w _ _)
          · rw [hstep_st]; dsimp only [cont]
            rw [ite_pos' hbpos, clientState_bind_read, hread_im, ite_pos' hvM,
              clientState_bind_read, ite_pos' rfl, clientState_bind_write, clientState_pure]
          · rw [hstep_res]; dsimp only [cont]
            rw [ite_pos' hbpos, clientResult_bind_read, hread_im, ite_pos' hvM,
              clientResult_bind_read, ite_pos' rfl, clientResult_bind_write, clientResult_pure]
        · by_cases hac1 : dpActiveCnt inst.hT inst.s inst.markedSet v = 1
          · have hdp_eq : dpPass inst.hT inst.s inst.markedSet inst.f v = b :=
              dpPass_eq_budget_of_activeCnt_one _ _ _ _ hvM hac1
            have hnem : ¬ dpEmits inst.hT inst.s inst.markedSet inst.f v := by
              intro h
              rcases ((dpEmits_iff _ _ _ _ _).mp h).2 with h1 | ⟨h1, _⟩
              · exact hvM h1
              · exact h1 hac1
            refine hpass_finish hnem ?_ ?_ ?_
            · refine hstep_vh ?_
              dsimp only [cont]; rw [ite_pos' hbpos]
              refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
              rw [hread_im, ite_neg' hvM]
              refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
              rw [hread_ac, ite_neg' (by decide), ite_pos' hac1]
              exact validHistory_write_bind (by rw [htfr]; have := v.isLt; omega)
                (hfit_f.of_le hb_le_f) (validHistory_pure w _ _)
            · rw [hstep_st]; dsimp only [cont]
              rw [ite_pos' hbpos, clientState_bind_read, hread_im, ite_neg' hvM,
                clientState_bind_read, hread_ac, ite_neg' (by decide), ite_pos' hac1,
                clientState_bind_write, clientState_pure, hdp_eq]
            · rw [hstep_res]; dsimp only [cont]
              rw [ite_pos' hbpos, clientResult_bind_read, hread_im, ite_neg' hvM,
                clientResult_bind_read, hread_ac, ite_neg' (by decide), ite_pos' hac1,
                clientResult_bind_write, clientResult_pure]
          · by_cases hlt : b < dpActiveCnt inst.hT inst.s inst.markedSet v
            · have hdp0 : dpPass inst.hT inst.s inst.markedSet inst.f v = 0 :=
                dpPass_eq_zero_of_budget_lt _ _ _ _ hvM hac1 hlt
              refine hemit_finish ((dpEmits_iff _ _ _ _ _).mpr ⟨hbpos, Or.inr ⟨hac1, hlt⟩⟩)
                hdp0 ?_ ?_ ?_
              · refine hstep_vh ?_
                dsimp only [cont]; rw [ite_pos' hbpos]
                refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
                rw [hread_im, ite_neg' hvM]
                refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
                rw [hread_ac, ite_neg' (by decide), ite_neg' hac1, ite_pos' hlt]
                exact validHistory_write_bind (by rw [htfr]; omega)
                  (hfit_fr.of_le (by have := v.isLt; omega)) (validHistory_pure w _ _)
              · rw [hstep_st]; dsimp only [cont]
                rw [ite_pos' hbpos, clientState_bind_read, hread_im, ite_neg' hvM,
                  clientState_bind_read, hread_ac, ite_neg' (by decide), ite_neg' hac1,
                  ite_pos' hlt, clientState_bind_write, clientState_pure]
              · rw [hstep_res]; dsimp only [cont]
                rw [ite_pos' hbpos, clientResult_bind_read, hread_im, ite_neg' hvM,
                  clientResult_bind_read, hread_ac, ite_neg' (by decide), ite_neg' hac1,
                  ite_pos' hlt, clientResult_bind_write, clientResult_pure]
            · have hdp_eq : dpPass inst.hT inst.s inst.markedSet inst.f v =
                  b - (dpActiveCnt inst.hT inst.s inst.markedSet v - 1) :=
                dpPass_eq_sub _ _ _ _ (by omega) hvM hac1 (Nat.le_of_not_lt hlt)
              have hnem : ¬ dpEmits inst.hT inst.s inst.markedSet inst.f v := by
                intro h
                rcases ((dpEmits_iff _ _ _ _ _).mp h).2 with h1 | ⟨_, hlt'⟩
                · exact hvM h1
                · exact hlt hlt'
              refine hpass_finish hnem ?_ ?_ ?_
              · refine hstep_vh ?_
                dsimp only [cont]; rw [ite_pos' hbpos]
                refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
                rw [hread_im, ite_neg' hvM]
                refine validHistory_read_bind (by rw [htfr]; have := v.isLt; omega) ?_
                rw [hread_ac, ite_neg' (by decide), ite_neg' hac1, ite_neg' hlt]
                exact validHistory_write_bind (by rw [htfr]; have := v.isLt; omega)
                  (hfit_f.of_le (by omega)) (validHistory_pure w _ _)
              · rw [hstep_st]; dsimp only [cont]
                rw [ite_pos' hbpos, clientState_bind_read, hread_im, ite_neg' hvM,
                  clientState_bind_read, hread_ac, ite_neg' (by decide), ite_neg' hac1,
                  ite_neg' hlt, clientState_bind_write, clientState_pure, hdp_eq]
              · rw [hstep_res]; dsimp only [cont]
                rw [ite_pos' hbpos, clientResult_bind_read, hread_im, ite_neg' hvM,
                  clientResult_bind_read, hread_ac, ite_neg' (by decide), ite_neg' hac1,
                  ite_neg' hlt, clientResult_bind_write, clientResult_pure]
      · have hb0 : b = 0 := by omega
        have hdp0 : dpPass inst.hT inst.s inst.markedSet inst.f v = 0 :=
          dpPass_eq_zero_of_budget_zero _ _ _ _ hb0
        have hnem : ¬ dpEmits inst.hT inst.s inst.markedSet inst.f v :=
          fun h ↦ hbpos ((dpEmits_iff _ _ _ _ _).mp h).1
        have hvh_s : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (topDownStep (a, (k, outLen)))) := by
          refine hstep_vh ?_
          dsimp only [cont]; rw [ite_neg' hbpos]
          exact validHistory_pure w _ _
        have hst_s : (Memory.spec 0).clientState t (topDownStep (a, (k, outLen))) = t := by
          rw [hstep_st]; dsimp only [cont]; rw [ite_neg' hbpos, clientState_pure]
        have hres_s : (Memory.spec 0).clientResult t (topDownStep (a, (k, outLen))) =
            (k + 1, outLen) := by
          rw [hstep_res]; dsimp only [cont]; rw [ite_neg' hbpos, clientResult_pure]
        have hholds1 :
            Block.HoldsList (base + 7 * inst.n + 1) ((prefList (k + 1)).map Fin.val) t.mem := by
          rw [hpref_succ, ite_neg' hnem]; exact hholds
        have hout1 : outLen = (prefList (k + 1)).length := by
          rw [hpref_succ, ite_neg' hnem, hout]
        obtain ⟨hs_r, hvh_r, hmc_r, hfr_e, hres_e, hholds_e⟩ :=
          ih (k + 1) outLen t (by omega) hout1 htfr hframe (hpass_unchanged hdp0) hholds1
        refine ⟨⟨hsafe, by rw [hst_s, hres_s]; exact hs_r⟩,
          validHistory_bind_step hvh_s (by rw [hst_s, hres_s]; exact hvh_r), ?_,
          by rw [clientState_iterate_succ, hst_s, hres_s]; exact hfr_e,
          by rw [clientResult_iterate_succ, hst_s, hres_s]; exact hres_e,
          by rw [clientState_iterate_succ, hst_s, hres_s]; exact hholds_e⟩
        rw [memoryCost_iterate_succ, hst_s, hres_s]
        omega
  have hholds0 : Block.HoldsList (base + 7 * inst.n + 1) ((prefList 0).map Fin.val) s_bu.mem := by
    intro ⟨j, hj⟩; simp [prefList] at hj
  have hpref_n : prefList inst.n = ((List.finRange inst.n).map q).filter
      (fun v ↦ @decide (dpEmits inst.hT inst.s inst.markedSet inst.f v)
        (Classical.propDecidable _)) := by
    simp [prefList, List.take_of_length_le]
  have hres := hloop inst.n 0 0 s_bu (Nat.zero_add _) (by simp [prefList]) hfr
    (fun _ _ ↦ rfl) (fun i ↦ by rw [hpass0 (q i)]; simp) hholds0
  rw [hpref_n] at hres
  exact hres

private lemma flcaLinearProg_spec (inst : FLCAInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) :
    let a : MainArgs := ⟨inst.n, inst.s.val, inst.f, inst.markedList.length⟩
    let s₀ := Memory.State.init inst.encode
    let s_fin := (Memory.spec 0).clientState s₀ (flcaLinearProg a)
    let outAddr := (Memory.spec 0).clientResult s₀ (flcaLinearProg a)
    FlcaLinearSafe w a s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (flcaLinearProg a)) ∧
    memoryCost (flcaLinearProg a) s₀ + FlcaLinearWork a s₀ ≤ 46 * inst.n + 10 ∧
    Fits w (outAddr + (outputList s_fin.mem outAddr).length) ∧
    ∃ L : List (Fin inst.n),
      L.Nodup ∧
      L.toFinset = algFLCA inst.hT inst.s inst.markedSet inst.markedSet_nonempty inst.f ∧
      outputList s_fin.mem outAddr = L.map Fin.val := by
  classical
  let a : MainArgs := ⟨inst.n, inst.s.val, inst.f, inst.markedList.length⟩
  let s₀ := Memory.State.init inst.encode
  have hinit := init_mem_read inst
  obtain ⟨hs0_fr, -, -, -, -, hoff0, hedge0, hmarked0⟩ := hinit
  have hm_le := inst.markedList_length_le
  have htot := inst.csrOffset_total
  have hlen := inst.encode_length
  let base := s₀.frontier
  have hbase_eq : base = inst.encode.length + 1 := hs0_fr
  have hbase_le : base ≤ 4 * inst.n + 6 := by have := inst.hn; omega
  have hfit_fr : Fits w (base + (8 * inst.n + 1)) :=
    hw.of_le (le_trans (by omega) (le_max_right _ _))
  have hfit_f : Fits w inst.f := hw.of_le (le_max_left _ _)
  have hfit1 : Fits w 1 := hw.of_le (le_trans (by omega) (le_max_right _ _))
  have hfit8 : Fits w 8 := hw.of_le (le_trans (by omega) (le_max_right _ _))
  let s_alloc : Memory.State := ⟨clear s₀.mem base (8 * inst.n + 1), base + (8 * inst.n + 1)⟩
  let s_init : Memory.State :=
    ⟨Function.update (Function.update
      (Function.update s_alloc.mem (base + 2 * inst.n + inst.s.val) 1)
      (base + inst.n + inst.s.val) inst.s.val) base inst.s.val, s_alloc.frontier⟩
  have hs_init_lt : ∀ x < base, s_init.mem x = s₀.mem x := fun x hx ↦ by
    dsimp only [s_init, s_alloc]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact clear_of_not_owns (by simp [Block.Owns]; omega)
  have hs_init_zero : ∀ x, base + 3 * inst.n ≤ x → x < base + (8 * inst.n + 1) →
      s_init.mem x = 0 := fun x hx1 hx2 ↦ by
    dsimp only [s_init, s_alloc]
    rw [Function.update_of_ne (by have := inst.hn; omega),
      Function.update_of_ne (by have := inst.s.isLt; omega),
      Function.update_of_ne (by have := inst.s.isLt; omega)]
    exact clear_of_owns (by simp [Block.Owns]; omega)
  have hq0 : s_init.mem base = inst.s.val := Function.update_self _ _ _
  have hpar_s : s_init.mem (base + inst.n + inst.s.val) = inst.s.val := by
    dsimp only [s_init]
    rw [Function.update_of_ne (by have := inst.hn; omega), Function.update_self]
  have hvis0 : ∀ v : Fin inst.n, s_init.mem (base + 2 * inst.n + v.val) =
      if v = inst.s then 1 else 0 := by
    intro v
    dsimp only [s_init, s_alloc]
    rw [Function.update_of_ne (by have := inst.hn; omega),
      Function.update_of_ne (by have := inst.s.isLt; omega)]
    by_cases hvs : v = inst.s
    · subst hvs; rw [Function.update_self, ite_pos' rfl]
    · rw [Function.update_of_ne (by intro h; exact hvs (Fin.ext (by omega))), ite_neg' hvs]
      exact clear_of_owns (by simp [Block.Owns]; have := v.isLt; omega)
  obtain ⟨hbfs_safe, hbfs_vh, hbfs_mc, hbfs_wk, hbfs_fr, hbfs_frame, q, hq, hq_mem, hpar_mem⟩ :=
    bfs_spec inst s_init rfl (by omega) hfit_fr hfit1
      (fun i hi ↦ (hs_init_lt _ (by omega)).trans (hoff0 i hi))
      (fun u j hj ↦ (hs_init_lt _ (by
        have h1 := FLCAInstance.csrOffset_mono inst.adj (show u.val + 1 ≤ inst.n by omega)
        rw [FLCAInstance.csrOffset_succ inst.adj u.isLt] at h1
        simp only [Fin.eta] at h1
        omega)).trans (hedge0 u j hj))
      hq0 hpar_s hvis0
  let s_bfs := (Memory.spec 0).clientState s_init
    (iterate bfsNodeStep ⟨inst.n, 5, inst.n + 6, base, base + inst.n, base + 2 * inst.n⟩
      inst.n (0, 1))
  obtain ⟨hmark_safe, hmark_vh, hmark_mc, hmark_fr, hmark_frame, hinM_mem⟩ :=
    mark_spec inst s_bfs hbfs_fr (by omega) hfit_fr hfit1
      (fun j hj ↦ (hbfs_frame _ (Or.inl (by omega))).trans
        ((hs_init_lt _ (by omega)).trans (hmarked0 j hj)))
      (fun v ↦ (hbfs_frame _ (Or.inr (by omega))).trans
        (hs_init_zero _ (by omega) (by have := v.isLt; omega)))
  let s_mark := (Memory.spec 0).clientState s_bfs
    (iterate markStep ⟨inst.n + 6 + FLCAInstance.csrOffset inst.adj inst.n, base + 3 * inst.n⟩
      inst.markedList.length 0)
  obtain ⟨hbu_safe, hbu_vh, hbu_mc, hbu_fr, hbu_frame, hact_mem, hhas_mem⟩ :=
    bottomUp_spec inst q hq s_mark hmark_fr hfit_fr hfit1
      (fun i ↦ (hmark_frame _ (Or.inl (by have := i.isLt; omega))).trans (hq_mem i))
      (fun v ↦ (hmark_frame _ (Or.inl (by have := v.isLt; omega))).trans (hpar_mem v))
      hinM_mem
      (fun v ↦ (hmark_frame _ (Or.inr (by omega))).trans
        ((hbfs_frame _ (Or.inr (by omega))).trans
          (hs_init_zero _ (by omega) (by have := v.isLt; omega))))
      (fun v ↦ (hmark_frame _ (Or.inr (by omega))).trans
        ((hbfs_frame _ (Or.inr (by omega))).trans
          (hs_init_zero _ (by omega) (by have := v.isLt; omega))))
  let s_bu := (Memory.spec 0).clientState s_mark
    (iterate bottomUpStep
      ⟨inst.n, inst.s.val, base, base + inst.n, base + 3 * inst.n,
        base + 4 * inst.n, base + 5 * inst.n⟩
      inst.n 0)
  obtain ⟨htd_safe, htd_vh, htd_mc, htd_fr, htd_res, htd_holds⟩ :=
    topDown_spec inst q hq s_bu hbu_fr hfit_fr hfit_f hfit1
      (fun i ↦ (hbu_frame _ (Or.inl (by have := i.isLt; omega))).trans
        ((hmark_frame _ (Or.inl (by have := i.isLt; omega))).trans (hq_mem i)))
      (fun v ↦ (hbu_frame _ (Or.inl (by have := v.isLt; omega))).trans
        ((hmark_frame _ (Or.inl (by have := v.isLt; omega))).trans (hpar_mem v)))
      (fun v ↦ (hbu_frame _ (Or.inl (by have := v.isLt; omega))).trans (hinM_mem v))
      hact_mem hhas_mem
      (fun v ↦ (hbu_frame _ (Or.inr (by omega))).trans
        ((hmark_frame _ (Or.inr (by omega))).trans
          ((hbfs_frame _ (Or.inr (by omega))).trans
            (hs_init_zero _ (by omega) (by have := v.isLt; omega)))))
  let s_td := (Memory.spec 0).clientState s_bu
    (iterate topDownStep
      ⟨inst.s.val, inst.f, base, base + inst.n, base + 3 * inst.n, base + 4 * inst.n,
        base + 5 * inst.n, base + 6 * inst.n, base + 7 * inst.n⟩ inst.n (0, 0))
  let outVerts : List (Fin inst.n) :=
    ((List.finRange inst.n).map q).filter
      (fun v ↦ @decide (dpEmits inst.hT inst.s inst.markedSet inst.f v) (Classical.propDecidable _))
  have houtVerts_len_le : outVerts.length ≤ inst.n :=
    (List.length_filter_le _ _).trans (by simp)
  have hread_ec : s₀.mem (5 + inst.n) = FLCAInstance.csrOffset inst.adj inst.n :=
    hoff0 inst.n le_rfl
  have halloc_res : (Memory.spec 0).clientResult s₀ (Memory.alloc (8 * inst.n + 1)) = base := rfl
  have halloc_st : (Memory.spec 0).clientState s₀ (Memory.alloc (8 * inst.n + 1)) = s_alloc := rfl
  -- Check safety, validity, cost, and final output:
  have hsafe_all : FlcaLinearSafe w a s₀ := by
    dsimp only [FlcaLinearSafe, a]
    rw [hread_ec]
    exact ⟨hfit8, hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
      hfit_fr.of_le (by omega), hfit_fr, hfit_fr.of_le (by have := inst.s.isLt; omega),
      hfit_fr.of_le (by have := inst.s.isLt; omega), hbfs_safe, hmark_safe, hbu_safe, htd_safe⟩
  have hvh_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (flcaLinearProg a)) := by
    simp only [flcaLinearProg, a]
    refine validHistory_read_bind (by rw [hs0_fr]; omega) ?_
    rw [hread_ec]
    refine validHistory_bind_step (validHistory_alloc hfit_fr) ?_
    rw [halloc_st, halloc_res]
    refine validHistory_write_bind (by dsimp only [s_alloc]; have := inst.s.isLt; omega) hfit1 ?_
    refine validHistory_write_bind (by dsimp only [s_alloc]; have := inst.s.isLt; omega)
      (hfit_fr.of_le (by have := inst.s.isLt; omega)) ?_
    refine validHistory_write_bind (by dsimp only [s_alloc]; omega)
      (hfit_fr.of_le (by have := inst.s.isLt; omega)) ?_
    refine validHistory_bind_step hbfs_vh ?_
    refine validHistory_bind_step hmark_vh ?_
    refine validHistory_bind_step hbu_vh ?_
    refine validHistory_bind_step htd_vh ?_
    exact validHistory_write_bind (by rw [htd_fr]; omega)
      (hfit_fr.of_le (by rw [htd_res]; change outVerts.length ≤ _; omega)) (validHistory_pure w _ _)
  have hst_all : (Memory.spec 0).clientState s₀ (flcaLinearProg a) =
      ⟨Function.update s_td.mem (base + 7 * inst.n) outVerts.length, s_td.frontier⟩ := by
    simp only [flcaLinearProg, a]
    rw [clientState_bind_read, hread_ec, clientState_bind (D := Memory.spec 0),
      halloc_st, halloc_res, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind (D := Memory.spec 0),
      clientState_bind (D := Memory.spec 0), clientState_bind (D := Memory.spec 0),
      clientState_bind (D := Memory.spec 0), htd_res, clientState_bind_write, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (flcaLinearProg a) = base + 7 * inst.n := by
    simp only [flcaLinearProg, a]
    rw [clientResult_bind_read, hread_ec, clientResult_bind (D := Memory.spec 0),
      halloc_st, halloc_res, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind (D := Memory.spec 0),
      clientResult_bind (D := Memory.spec 0), clientResult_bind (D := Memory.spec 0),
      clientResult_bind (D := Memory.spec 0), clientResult_bind_write, clientResult_pure]
  have hmc_all : memoryCost (flcaLinearProg a) s₀ ≤ 40 * inst.n + 6 := by
    simp only [flcaLinearProg, a]
    rw [memoryCost_bind_eq, memoryCost_read, clientResult_read, clientState_read, hread_ec,
      memoryCost_bind_eq, memoryCost_alloc, halloc_st, halloc_res,
      memoryCost_bind_eq, memoryCost_write, clientState_write,
      memoryCost_bind_eq, memoryCost_write, clientState_write,
      memoryCost_bind_eq, memoryCost_write, clientState_write,
      memoryCost_bind_eq, memoryCost_bind_eq, memoryCost_bind_eq, memoryCost_bind_eq,
      memoryCost_bind_eq, memoryCost_write, memoryCost_pure]
    change 1 + ((8 * inst.n + 1 + 1) + (1 + (1 + (1 +
      (memoryCost _ s_init + (memoryCost _ s_bfs + (memoryCost _ s_mark +
        (memoryCost _ s_bu + (1 + 0))))))))) ≤ 40 * inst.n + 6
    omega
  have hout_list : outputList ((Memory.spec 0).clientState s₀ (flcaLinearProg a)).mem
      (base + 7 * inst.n) = outVerts.map Fin.val := by
    rw [hst_all, outputList_eq_iff]
    refine ⟨by simp [Function.update_self], fun i ↦ ?_⟩
    dsimp only [Block.read]
    rw [Function.update_of_ne (by omega)]
    exact htd_holds i
  have hnodup : outVerts.Nodup :=
    ((List.nodup_finRange inst.n).map hq.bijective.1).filter _
  have htoFinset : outVerts.toFinset =
      algFLCA inst.hT inst.s inst.markedSet inst.markedSet_nonempty inst.f := by
    ext v
    simp only [outVerts, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_finRange,
      true_and, decide_eq_true_eq]
    rw [← dpEmits_iff_mem_algFLCA inst.hT inst.s inst.markedSet_nonempty inst.hf v]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hq.bijective.2 v, h⟩⟩
  have hwk_eq : FlcaLinearWork a s₀ =
      iterationWork bfsNodeStep BfsNodeStepWork
        ⟨inst.n, 5, inst.n + 6, base, base + inst.n, base + 2 * inst.n⟩ inst.n (0, 1) s_init +
      inst.markedList.length + inst.n + inst.n := rfl
  refine ⟨hsafe_all, hvh_all, ?_, ?_, outVerts, hnodup, htoFinset,
    by rw [hres_all]; exact hout_list⟩
  · change memoryCost (flcaLinearProg a) s₀ + FlcaLinearWork a s₀ ≤ 46 * inst.n + 10
    rw [hwk_eq]
    omega
  · rw [hres_all, hout_list, List.length_map]
    exact hfit_fr.of_le (by omega)

public section

/-- Theorem 1(3) (first statement, `thm:FLCA` part 3, `main.tex:195` & `main.tex:390`):
there is a uniform deterministic width-blind standard-basis Word-RAM program
(`Program .standard r`, `¬ prog.ReadsWidth`, `prog.IsRandFree`) that, given any `n`-vertex
rooted tree `(T, s)`, nonempty unsorted marked set `M`, and `f ≥ 1` encoded by `inst.encode`
with `Fits w inst.wordBound` (`w = O(log n + log f)`), computes a duplicate-free list whose
finset is `FLCA(M, f)` within `K * (inst.n + 1)` instructions (`O(n)` time). -/
theorem exists_linear_flca_wordRAM_program :
    ∃ r K : ℕ, 0 < K ∧ ∃ prog : Program .standard r,
      ¬ prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {w : ℕ} (inst : FLCAInstance), Fits w inst.wordBound →
        ∃ (L : List (Fin inst.n)) (steps : ℕ),
          L.Nodup ∧
          L.toFinset = algFLCA inst.hT inst.s inst.markedSet inst.markedSet_nonempty inst.f ∧
          ExecutesList w prog (.init inst.encode) (L.map Fin.val) steps ∧
          steps ≤ K * (inst.n + 1) := by
  obtain ⟨r, C₁, pc, prog₀, hnw₀, frontier, _, he⟩ :=
    flcaLinearProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  let prog := stripRand prog₀
  refine ⟨r, 46 * C₁ + 11 * C₁ + 2, by omega, prog,
    not_readsWidth_stripRand hnw₀, isRandFree_stripRand prog₀, ?_⟩
  intro w inst hw
  let a : MainArgs := ⟨inst.n, inst.s.val, inst.f, inst.markedList.length⟩
  have hin := inst.inputFits_encode hw
  have hm_le := inst.markedList_length_le
  have hfit_len : Fits w (inst.encode.length + 1) :=
    hw.of_le (le_trans (by rw [inst.encode_length]; have := inst.hn; omega) (le_max_right _ _))
  have hlayout : ∀ j : Fin 4, inst.encode.getD j.val 0 = encMainArgs a j := by
    rintro ⟨_ | _ | _ | _ | _, hj⟩ <;> first | rfl | omega
  have hk : 4 ≤ inst.encode.length := by rw [inst.encode_length]; omega
  obtain ⟨hsafe, hv, hcost, hfit_out, L, hnodup, hfinset, hout⟩ := flcaLinearProg_spec inst hw
  obtain ⟨y, m, hruns₀, hhalt₀, hmem, _, hsteps⟩ :=
    he w a inst.encode hlayout hk hfit_len hin hsafe hv
  rw [clientState_width w] at hmem
  rw [clientResult_width w] at hhalt₀
  dsimp only [wordWords] at hhalt₀
  refine ⟨L, m + 1, hnodup, hfinset,
    ⟨⟨pc, y⟩, m, _, runs_stripRand hruns₀, step_stripRand_of_halt hhalt₀,
      (show y.mem = _ from congrArg Memory.State.mem hmem) ▸ hout,
      by simpa [hout] using hfit_out, rfl⟩, ?_⟩
  have hcost' : memoryCost (flcaLinearProg a) (Memory.State.init inst.encode) +
      FlcaLinearWork a (Memory.State.init inst.encode) + 1 ≤ 46 * inst.n + 11 :=
    Nat.add_le_add_right hcost 1
  have hmul := Nat.mul_le_mul_left C₁ hcost'
  nlinarith

end

end Papers.arxiv_2411_11049
