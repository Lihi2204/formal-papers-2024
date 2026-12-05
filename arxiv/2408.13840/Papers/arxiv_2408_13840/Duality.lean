module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13840.Defs
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace

/-!
# Principle of Duality (`lem:duality`)

Formalization of Section 2.1 ("The principle of duality", Lemma `lem:duality`,
`main.tex:193-206`) of `arXiv:2408.13840`.

A 1-pass finite-state streaming transducer (`dualTransducer`) transforms the prefix token encoding
of any positive equality-free sentence `s` into `s.dual` in logarithmic space (and hence polynomial
time). Combined with the semantic duality theorem `mem_MC_dual_iff`, this yields exact complexity
duality between $\mathrm{MC}(\mathcal{B})$ and $\mathrm{MC}(\overline{\mathcal{B}})$ for
$\mathrm{L}$, $\mathrm{NP}$ / $\mathrm{co\text{-}NP}$, and $\mathrm{PSPACE}$.

## Main results

* `Papers.arxiv_2408_13840.computableInLogSpace_dual`: sentence duality is computable in
  logarithmic space.
* `Papers.arxiv_2408_13840.mem_L_MC_dual_iff`: $\mathrm{MC}(\mathcal{B}) \in \mathrm{L} \iff
  \mathrm{MC}(\overline{\mathcal{B}}) \in \mathrm{L}$ (`lem:duality` bullet 1).
* `Papers.arxiv_2408_13840.mem_NP_MC_iff_mem_coNP_dual`:
  $\mathrm{MC}(\mathcal{B}) \in \mathrm{NP} \iff
  \mathrm{MC}(\overline{\mathcal{B}}) \in \mathrm{co\text{-}NP}$ (`lem:duality` bullet 2).
* `Papers.arxiv_2408_13840.npComplete_MC_iff_coNPComplete_dual`:
  $\mathrm{MC}(\mathcal{B})$ is $\mathrm{NP}$-complete $\iff$
  $\mathrm{MC}(\overline{\mathcal{B}})$ is $\mathrm{co\text{-}NP}$-complete
  (`lem:duality` bullet 3).
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing.MultiTapeTM

/-! ### Streaming transducer for sentence duality -/

private inductive DualState : Type where
  | h0 | h1 | h2 | b0
  | w0 (flag : Bool) | w1 (flag : Bool) | w2 (flag : Bool) | w3 (flag : Bool)
  | w4 (flag : Bool) | w5 (flag : Bool) | w6 (flag : Bool)
  | b2 (flag : Bool)
  | copyMark
  | copyBit
  deriving DecidableEq

private local instance instFiniteDualState : Finite DualState := by
  have : Fintype DualState :=
    ⟨{ .h0, .h1, .h2, .b0,
       .w0 false, .w0 true, .w1 false, .w1 true, .w2 false, .w2 true, .w3 false, .w3 true,
       .w4 false, .w4 true, .w5 false, .w5 true, .w6 false, .w6 true,
       .b2 false, .b2 true, .copyMark, .copyBit },
      fun q => by cases q with
        | w0 b | w1 b | w2 b | w3 b | w4 b | w5 b | w6 b | b2 b => cases b <;> simp
        | _ => simp⟩
  infer_instance

private def dualTransducer : Transducer Bool DualState where
  q₀ := .h0
  step
    | .h0, b => (.h1, [b])
    | .h1, b => (.h2, [b])
    | .h2, b => (.b0, [b])
    | .b0, b => (.w0 b, [b])
    | .w0 f, b => (.w1 f, [b])
    | .w1 f, b => (.w2 f, [b])
    | .w2 f, b => (.w3 f, [b])
    | .w3 f, b => (.w4 f, [b])
    | .w4 f, b => (.w5 f, [b])
    | .w5 f, b => (.w6 f, [b])
    | .w6 f, b => (.b2 f, [b])
    | .b2 f, b => (.copyMark, [if f then !b else b])
    | .copyMark, true => (.copyBit, [true])
    | .copyMark, false => (.h0, [false])
    | .copyBit, b => (.copyMark, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem dualTransducer_run_copyMark_frame (w rest : List Bool) :
    dualTransducer.run .copyMark (frame w ++ rest) =
      frame w ++ dualTransducer.run .h0 rest := by
  induction w with
  | nil =>
    simp [frame_nil, dualTransducer]
  | cons b w ih =>
    simp only [frame_cons, List.cons_append, Transducer.run_cons, dualTransducer]
    exact congrArg (fun l => true :: b :: l) ih

private theorem dualTransducer_run_token (t : PEFToken) (rest : List Bool) :
    dualTransducer.run .h0 (frame (encPEFToken t) ++ rest) =
      frame (encPEFToken (t.1.dual, t.2)) ++ dualTransducer.run .h0 rest := by
  rcases t with ⟨k, payload⟩
  have hpair : encPEFToken (k, payload) =
      frame (kindBits k) ++ encPair encNat (encList encNat) payload := rfl
  have hpair' : encPEFToken (k.dual, payload) =
      frame (kindBits k.dual) ++ encPair encNat (encList encNat) payload := rfl
  rw [hpair, hpair']
  cases k <;>
    simpa [frame_cons, frame_nil, List.cons_append,
      Transducer.run_cons, dualTransducer] using
      dualTransducer_run_copyMark_frame (encPair encNat (encList encNat) payload) rest

private theorem dualTransducer_run_tokens (ts : List PEFToken) :
    dualTransducer.run .h0 (encList encPEFToken ts) =
      encList encPEFToken (ts.map fun t => (t.1.dual, t.2)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [encList_cons, dualTransducer_run_token, ih, List.map_cons, encList_cons]

/-- Sentence duality is computable in deterministic logarithmic space. -/
theorem computableInLogSpace_dual {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInLogSpace (PEFSentence.dual (L := L)) (encPEFSentence v) (encPEFSentence v) :=
  dualTransducer.computableInLogSpace fun s => by
    change encList encPEFToken (s.formula.dual.tokens v) =
      dualTransducer.run .h0 (encList encPEFToken (s.formula.tokens v))
    rw [PEFFormula.tokens_dual, dualTransducer_run_tokens]

/-- Sentence duality is computable in polynomial time. -/
theorem computableInPolyTime_dual {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (PEFSentence.dual (L := L)) (encPEFSentence v) (encPEFSentence v) :=
  (computableInLogSpace_dual v).computableInPolyTime

/-! ### Principle of Duality (`lem:duality`, `main.tex:197-206`) -/

section Duality

variable {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
  {B : Type*} [Nonempty B] [S : L.Structure B]

/-- Logspace reduction from `MC(B)` to `(MC(dual B))ᶜ`. -/
theorem logSpaceReducible_MC_compl_dual :
    LogSpaceReducible (encPEFSentence v) (encPEFSentence v)
      (MC L B) (@MC L B (@dualStructure L _ B S))ᶜ :=
  ⟨PEFSentence.dual, computableInLogSpace_dual v, fun s => mem_MC_dual_iff s⟩

/-- Logspace reduction from `MC(dual B)` to `(MC(B))ᶜ`. -/
theorem logSpaceReducible_dual_compl_MC :
    LogSpaceReducible (encPEFSentence v) (encPEFSentence v)
      (@MC L B (@dualStructure L _ B S)) (MC L B)ᶜ := by
  refine ⟨PEFSentence.dual, computableInLogSpace_dual v, fun s => ?_⟩
  have h := mem_MC_dual_iff (B := B) s.dual
  rw [PEFSentence.dual_dual] at h
  exact (not_iff_comm.mp h.symm).symm

/-- `lem:duality` (bullet 1, `main.tex:200`): $\mathrm{MC}(\mathcal{B}) \in \mathrm{L}$ iff
$\mathrm{MC}(\overline{\mathcal{B}}) \in \mathrm{L}$. -/
theorem mem_L_MC_dual_iff :
    MC L B ∈ Cslib.Complexity.L (encPEFSentence v) ↔
      @MC L B (@dualStructure L _ B S) ∈ Cslib.Complexity.L (encPEFSentence v) := by
  constructor
  · intro h
    exact (logSpaceReducible_dual_compl_MC v).mem_L (compl_mem_L h)
  · intro h
    exact (logSpaceReducible_MC_compl_dual v).mem_L (compl_mem_L h)

/-- `lem:duality` (bullet 2, `main.tex:202`): $\mathrm{MC}(\mathcal{B}) \in \mathrm{NP}$ iff
$\mathrm{MC}(\overline{\mathcal{B}}) \in \mathrm{co\text{-}NP}$. -/
theorem mem_NP_MC_iff_mem_coNP_dual :
    MC L B ∈ NP (encPEFSentence v) ↔
      @MC L B (@dualStructure L _ B S) ∈ coNP (encPEFSentence v) := by
  constructor
  · intro h
    rw [mem_coNP]
    have hred : PolyTimeReducible (encPEFSentence v) (encPEFSentence v)
        (@MC L B (@dualStructure L _ B S))ᶜ (MC L B) := by
      have h' := (logSpaceReducible_dual_compl_MC (B := B) v).polyTimeReducible.compl
      simpa only [compl_compl] using h'
    exact hred.mem_NP h
  · intro h
    rw [mem_coNP] at h
    exact (logSpaceReducible_MC_compl_dual (B := B) v).polyTimeReducible.mem_NP h

/-- Dual NP-hardness corresponds to coNP-hardness on the dual structure. -/
theorem npHard_MC_iff_coNPHard_dual :
    NPHard (encPEFSentence v) (MC L B) ↔
      coNPHard (encPEFSentence v) (@MC L B (@dualStructure L _ B S)) := by
  constructor
  · intro h
    have h1 : coNPHard (encPEFSentence v) (MC L B)ᶜ := h.compl
    have hred : PolyTimeReducible (encPEFSentence v) (encPEFSentence v)
        (MC L B)ᶜ (@MC L B (@dualStructure L _ B S)) := by
      have h' := (logSpaceReducible_MC_compl_dual (B := B) v).polyTimeReducible.compl
      simpa only [compl_compl] using h'
    exact h1.trans hred
  · intro h
    have h1 : NPHard (encPEFSentence v) (@MC L B (@dualStructure L _ B S))ᶜ := h.compl
    have hred : PolyTimeReducible (encPEFSentence v) (encPEFSentence v)
        (@MC L B (@dualStructure L _ B S))ᶜ (MC L B) := by
      have h' := (logSpaceReducible_dual_compl_MC (B := B) v).polyTimeReducible.compl
      simpa only [compl_compl] using h'
    exact h1.trans hred

/-- `lem:duality` (bullet 3, `main.tex:203`): $\mathrm{MC}(\mathcal{B})$ is $\mathrm{NP}$-complete
iff $\mathrm{MC}(\overline{\mathcal{B}})$ is $\mathrm{co\text{-}NP}$-complete. -/
theorem npComplete_MC_iff_coNPComplete_dual :
    NPComplete (encPEFSentence v) (MC L B) ↔
      coNPComplete (encPEFSentence v) (@MC L B (@dualStructure L _ B S)) :=
  and_congr (mem_NP_MC_iff_mem_coNP_dual v) (npHard_MC_iff_coNPHard_dual v)

/-- Symmetric form: $\mathrm{MC}(\mathcal{B})$ is $\mathrm{co\text{-}NP}$-complete iff
$\mathrm{MC}(\overline{\mathcal{B}})$ is $\mathrm{NP}$-complete. -/
theorem coNPComplete_MC_iff_npComplete_dual :
    coNPComplete (encPEFSentence v) (MC L B) ↔
      NPComplete (encPEFSentence v) (@MC L B (@dualStructure L _ B S)) := by
  have h := @npComplete_MC_iff_coNPComplete_dual L _ v B _ (@dualStructure L _ B S)
  rw [dualStructure_dualStructure] at h
  exact h.symm

/-- `MC(B) ∈ PSPACE ↔ MC(dual B) ∈ PSPACE`. -/
theorem mem_PSPACE_MC_dual_iff :
    MC L B ∈ PSPACE (encPEFSentence v) ↔
      @MC L B (@dualStructure L _ B S) ∈ PSPACE (encPEFSentence v) := by
  constructor
  · intro h
    exact (logSpaceReducible_dual_compl_MC v).polyTimeReducible.mem_PSPACE (compl_mem_PSPACE h)
  · intro h
    exact (logSpaceReducible_MC_compl_dual v).polyTimeReducible.mem_PSPACE (compl_mem_PSPACE h)

end Duality

end Papers.arxiv_2408_13840
