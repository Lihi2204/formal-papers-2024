module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Allen Logan, Blane Worley,
   "Hyperformalism for Bunched Natural Deduction Systems", arXiv:2409.10418,
   https://arxiv.org/abs/2409.10418, DOI: https://doi.org/10.1007/s10992-025-09802-w. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Data.Nat.Pairing
public import Papers.arxiv_2409_10418.StrongVSP
public import Papers.arxiv_2409_10418.DepthHyperformalism
public import Papers.arxiv_2409_10418.RseqHyperformalism

/-!
# Depth-Sharing and $\mathsf{rseq}$-Sharing Corollaries via Hyperformalism

Variable-sharing consequences of depth hyperformalism and $\mathsf{rseq}$-hyperformalism from
Sections 2, 3, and 4 of Shay Allen Logan and Blaine Worley, *Hyperformalism for Bunched Natural
Deduction Systems* (`arXiv:2409.10418`), using atomic injective substitutions together with
Belnap's variable-sharing theorem for $\mathbf{hR}$ and the strong variable-sharing property for
$\mathbf{R}$.

## Main declarations

* `Papers.arxiv_2409_10418.depthSharesVar_of_isWeaklyDepthInvariantMinus`: any weakly
  depth-invariant subset of $\mathbf{hR}$ satisfies depth-sharing for all provable implications.
* `Papers.arxiv_2409_10418.not_converse_depthSharesVar_of_isWeaklyDepthInvariantMinus`:
  $\mathbf{hDR}$ witnesses that the converse of `\label{th:deth_inv_gives_depth_rel}` fails
  (Section 2, Footnote 1).
* `Papers.arxiv_2409_10418.HDRMinus.depthSharesVar_of_imp`: Brady's depth-sharing property for
  $\mathbf{hDR}^-$ derived from depth invariance and
  `\label{th:deth_inv_gives_depth_rel}`.
* `Papers.arxiv_2409_10418.BProves.depthSharesVar`,
  `Papers.arxiv_2409_10418.BProvable.depthSharesVar`: every consecution provable in
  $\mathbf{B}$ depth-shares a variable between antecedent and succedent.
* `Papers.arxiv_2409_10418.BProves.rseqSharesVar`,
  `Papers.arxiv_2409_10418.BProvable.rseqSharesVar`: every consecution provable in $\mathbf{B}$
  $\mathsf{rseq}$-shares a variable between antecedent and succedent (Section 4 analogue of
  `\label{cor:dep_share}`).
* `Papers.arxiv_2409_10418.FallsUnder.occursAtDepth`,
  `Papers.arxiv_2409_10418.Bunch.RSeqSharesVar.depthSharesVar`,
  `Papers.arxiv_2409_10418.DepthSubst.toRSeqSubst`,
  `Papers.arxiv_2409_10418.DepthSubst.applyBunch_toRSeqSubst`: depth projection of
  $\mathsf{rseq}$ positions showing that $\mathsf{rseq}$-sharing refines depth-sharing and that
  every depth substitution embeds into `RSeqSubst`.

## Source correspondence

* `main4.tex`, Section 2 (`lines 385–398`):
  `\label{th:deth_inv_gives_depth_rel}` (`depthSharesVar_of_isWeaklyDepthInvariantMinus`),
  Footnote 1 (`not_converse_depthSharesVar_of_isWeaklyDepthInvariantMinus`), and the derivation of
  depth-sharing for $\mathbf{hDR}^-$ (`HDRMinus.depthSharesVar_of_imp`).
* `main4.tex`, Section 3 (`lines 513–518`):
  `\label{cor:dep_share}` (`BProves.depthSharesVar`, `BProvable.depthSharesVar`).
* `main4.tex`, Section 4 (`lines 622–625`, `783–788`):
  embedding of `DepthSubst` into `RSeqSubst` (`DepthSubst.toRSeqSubst`,
  `DepthSubst.applyBunch_toRSeqSubst`) and analogue of `\label{cor:dep_share}`
  (`BProves.rseqSharesVar`, `BProvable.rseqSharesVar`).

## Formalization notes

Explicit base-6 and Cantor-pairing encodings (`encodeIntAtom`, `encodeRSeqAtom`) provide
constructive atomic injective depth and $\mathsf{rseq}$-substitutions on `Atom = ℕ+` without
requiring noncomputable cardinal-choice bijections.
-/

@[expose] public section

namespace Papers.arxiv_2409_10418

/-! ### Atomic Injective Encodings for Depth and $\mathsf{rseq}$ Substitutions -/

private def zToNat : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

private lemma zToNat_injective : Function.Injective zToNat := by
  intro a b hab
  cases a with
  | ofNat m => cases b with
    | ofNat n =>
      dsimp only [zToNat] at hab
      exact congrArg Int.ofNat (by omega)
    | negSucc n =>
      dsimp only [zToNat] at hab
      omega
  | negSucc m => cases b with
    | ofNat n =>
      dsimp only [zToNat] at hab
      omega
    | negSucc n =>
      dsimp only [zToNat] at hab
      exact congrArg Int.negSucc (by omega)

private def encodeIntAtom (n : ℤ) (p : Atom) : Atom :=
  ⟨Nat.pair (zToNat n) p.1 + 1, Nat.succ_pos _⟩

private lemma encodeIntAtom_inj {n₁ n₂ : ℤ} {p₁ p₂ : Atom}
    (h : encodeIntAtom n₁ p₁ = encodeIntAtom n₂ p₂) : n₁ = n₂ ∧ p₁ = p₂ := by
  have hv : (encodeIntAtom n₁ p₁).val = (encodeIntAtom n₂ p₂).val := congrArg PNat.val h
  dsimp only [encodeIntAtom] at hv
  have hp := Nat.pair_eq_pair.mp (Nat.succ.inj hv)
  exact ⟨zToNat_injective hp.1, PNat.eq hp.2⟩

private def atomicInjDepthSubstMinus : DepthSubstMinus := fun n p => .atom (encodeIntAtom n p)

private def atomicInjDepthSubst : DepthSubst := atomicInjDepthSubstMinus.toDepthSubst

private def symCode : SeqSym → ℕ
  | .l => 1 | .r => 2 | .lam => 3 | .rho => 4 | .n => 5

private lemma symCode_injective : Function.Injective symCode := by
  intro a b h
  match a, b with
  | .l, .l | .r, .r | .lam, .lam | .rho, .rho | .n, .n => rfl
  | .l, .r | .l, .lam | .l, .rho | .l, .n
  | .r, .l | .r, .lam | .r, .rho | .r, .n
  | .lam, .l | .lam, .r | .lam, .rho | .lam, .n
  | .rho, .l | .rho, .r | .rho, .lam | .rho, .n
  | .n, .l | .n, .r | .n, .lam | .n, .rho => nomatch h

private lemma symCode_pos (c : SeqSym) : 1 ≤ symCode c := by cases c <;> decide
private lemma symCode_lt (c : SeqSym) : symCode c < 6 := by cases c <;> decide

private def seqCode : Seq → ℕ
  | [] => 0
  | c :: s => symCode c + 6 * seqCode s

private lemma seqCode_injective : Function.Injective seqCode := by
  intro s₁
  induction s₁ with
  | nil =>
    intro s₂ h
    cases s₂ with
    | nil => rfl
    | cons c₂ t₂ =>
      have hc := symCode_pos c₂
      simp only [seqCode] at h
      omega
  | cons c₁ t₁ ih =>
    intro s₂ h
    cases s₂ with
    | nil =>
      have hc := symCode_pos c₁
      simp only [seqCode] at h
      omega
    | cons c₂ t₂ =>
      simp only [seqCode] at h
      have hc₁ := symCode_lt c₁
      have hc₂ := symCode_lt c₂
      have hMod : symCode c₁ = symCode c₂ := by omega
      have hDiv : seqCode t₁ = seqCode t₂ := by omega
      exact congrArg₂ List.cons (symCode_injective hMod) (ih hDiv)

private def encodeRSeqAtom (x : RSeq) (p : Atom) : Atom :=
  ⟨Nat.pair (seqCode x.1) p.1 + 1, Nat.succ_pos _⟩

private lemma encodeRSeqAtom_inj {x₁ x₂ : RSeq} {p₁ p₂ : Atom}
    (h : encodeRSeqAtom x₁ p₁ = encodeRSeqAtom x₂ p₂) : x₁ = x₂ ∧ p₁ = p₂ := by
  have hv : (encodeRSeqAtom x₁ p₁).val = (encodeRSeqAtom x₂ p₂).val := congrArg PNat.val h
  dsimp only [encodeRSeqAtom] at hv
  have hp := Nat.pair_eq_pair.mp (Nat.succ.inj hv)
  exact ⟨Subtype.ext (seqCode_injective hp.1), PNat.eq hp.2⟩

private def atomicInjRSeqSubst : RSeqSubst := fun x p => .atom (encodeRSeqAtom x p)

/-! ### Depth-Sharing from Weak Depth Invariance -/

/-- Any weakly depth-invariant set of formulas $X \subseteq \mathbf{hR}$ (in $\mathcal{L}^-$)
enforces depth-sharing on every conditional $A \to B \in X$. -/
theorem depthSharesVar_of_isWeaklyDepthInvariantMinus {X : Set FormulaMinus}
    (hSub : X ⊆ {F | HR F}) (hInv : IsWeaklyDepthInvariantMinus X)
    {A B : FormulaMinus} (hImp : FormulaMinus.imp A B ∈ X) :
    A.DepthSharesVar B := by
  have hSub0 : atomicInjDepthSubstMinus.apply 0 (.imp A B) ∈ X :=
    (isWeaklyDepthInvariantMinus_def X).1 hInv atomicInjDepthSubstMinus hImp
  have hHR :
      HR (.imp (atomicInjDepthSubstMinus.apply 1 A) (atomicInjDepthSubstMinus.apply 1 B)) := by
    simpa [DepthSubstMinus.apply_imp] using hSub hSub0
  obtain ⟨q, hqA, hqB⟩ := (FormulaMinus.sharesVar_def _ _).1 (belnap_sharesVar_of_hr_imp hHR)
  have hAtom : ∀ (m : ℤ) (p : Atom), ∃ r : Atom, atomicInjDepthSubstMinus m p = .atom r :=
    fun m p => ⟨encodeIntAtom m p, rfl⟩
  rw [DepthSubstMinus.occursVar_apply_iff_of_atomic atomicInjDepthSubstMinus hAtom] at hqA hqB
  rcases hqA with ⟨p₁, c₁, hp₁, hEq₁⟩
  rcases hqB with ⟨p₂, c₂, hp₂, hEq₂⟩
  have hEnc : encodeIntAtom (1 + c₁) p₁ = encodeIntAtom (1 + c₂) p₂ :=
    FormulaMinus.atom.inj (hEq₁.trans hEq₂.symm)
  obtain ⟨hc, rfl⟩ := encodeIntAtom_inj hEnc
  have hce : c₁ = c₂ := by omega
  subst hce
  exact (FormulaMinus.depthSharesVar_def A B).2 ⟨p₁, c₁, hp₁, hp₂⟩

/-- Counterexample showing that the converse of `depthSharesVar_of_isWeaklyDepthInvariantMinus`
is false: $\mathbf{hDR}$ is contained in $\mathbf{hR}$ and satisfies depth-sharing for all
provable conditionals, yet fails to be weakly invariant under depth substitutions. -/
theorem not_converse_depthSharesVar_of_isWeaklyDepthInvariantMinus :
    ¬ ∀ X : Set FormulaMinus, X ⊆ {F | HR F} →
      (∀ A B : FormulaMinus, FormulaMinus.imp A B ∈ X → A.DepthSharesVar B) →
      IsWeaklyDepthInvariantMinus X := fun hAll =>
  not_isWeaklyDepthInvariantMinus_hdr
    (hAll {F | HDR F} hdr_subset_hr (fun _ _ h => brady_depthSharesVar_of_hdr_imp h))

/-- Brady's depth-sharing property for $\mathbf{hDR}^-$ derived directly from weak depth
invariance of $\mathbf{hDR}^-$ and `depthSharesVar_of_isWeaklyDepthInvariantMinus`. -/
theorem HDRMinus.depthSharesVar_of_imp {A B : FormulaMinus} (h : HDRMinus (.imp A B)) :
    A.DepthSharesVar B :=
  depthSharesVar_of_isWeaklyDepthInvariantMinus
    (hdrMinus_subset_hdr.trans hdr_subset_hr) isWeaklyDepthInvariantMinus_hdrMinus h

/-! ### Depth-Sharing and $\mathsf{rseq}$-Sharing for Provable Consecutions of $\mathbf{B}$ -/

/-- Every consecution $X \vdash A$ provable in $\mathbf{B}$ depth-shares a propositional variable
between its antecedent bunch $X$ and succedent formula $A$. -/
theorem BProves.depthSharesVar {X : Bunch} {A : Formula} (h : BProves ⟨X, A⟩) :
    X.DepthSharesVar (.atomic A) := by
  have hB : BProves ⟨atomicInjDepthSubst.applyBunch 0 X, atomicInjDepthSubst.applyFormula 0 A⟩ :=
    h.apply_depthSubst atomicInjDepthSubst 0
  obtain ⟨q, hqX, hqA⟩ := (Bunch.sharesVar_def _ _).1 (sharesVar_of_rProves hB.toRProves)
  rw [Bunch.occursVar_atomic] at hqA
  have hAtom : ∀ (m : ℤ) (p : Atom), ∃ r : Atom, atomicInjDepthSubst m p = .atom r :=
    fun m p => ⟨encodeIntAtom m p, rfl⟩
  rw [DepthSubst.occursVar_applyBunch_iff_of_atomic atomicInjDepthSubst hAtom] at hqX
  rw [DepthSubst.occursVar_applyFormula_iff_of_atomic atomicInjDepthSubst hAtom] at hqA
  rcases hqX with ⟨p₁, c₁, hp₁, hEq₁⟩
  rcases hqA with ⟨p₂, c₂, hp₂, hEq₂⟩
  have hEnc : encodeIntAtom (0 + c₁) p₁ = encodeIntAtom (0 + c₂) p₂ :=
    Formula.atom.inj (hEq₁.trans hEq₂.symm)
  obtain ⟨hc, rfl⟩ := encodeIntAtom_inj hEnc
  have hce : c₁ = c₂ := by omega
  subst hce
  rw [Formula.occursAtDepth_iff] at hp₂
  exact (Bunch.depthSharesVar_def X (.atomic A)).2 ⟨p₁, c₁, hp₁, hp₂⟩

/-- Tree-based `BProvable` formulation of `\label{cor:dep_share}`: if `BProvable ⟨X, A⟩`, then
`X` and `.atomic A` depth-share a variable. -/
theorem BProvable.depthSharesVar {X : Bunch} {A : Formula} (h : BProvable ⟨X, A⟩) :
    X.DepthSharesVar (.atomic A) :=
  ((bProvable_iff_bProves ⟨X, A⟩).1 h).depthSharesVar

/-- Every consecution $X \vdash A$ provable in $\mathbf{B}$ $\mathsf{rseq}$-shares a propositional
variable between its antecedent bunch $X$ and succedent formula $A$ (Section 4 analogue of
`\label{cor:dep_share}`). -/
theorem BProves.rseqSharesVar {X : Bunch} {A : Formula} (h : BProves ⟨X, A⟩) :
    X.RSeqSharesVar (.atomic A) := by
  have hB : BProves
      ⟨atomicInjRSeqSubst.applyBunch epsRSeq X, atomicInjRSeqSubst.applyFormula epsRSeq A⟩ :=
    h.apply_rseqSubst_eps atomicInjRSeqSubst
  obtain ⟨q, hqX, hqA⟩ := (Bunch.sharesVar_def _ _).1 (sharesVar_of_rProves hB.toRProves)
  rw [Bunch.occursVar_atomic] at hqA
  have hAtom : ∀ (x : RSeq) (p : Atom), ∃ r : Atom, atomicInjRSeqSubst x p = .atom r :=
    fun x p => ⟨encodeRSeqAtom x p, rfl⟩
  rw [RSeqSubst.occursVar_applyBunch_iff hAtom] at hqX
  rw [RSeqSubst.occursVar_applyFormula_iff hAtom] at hqA
  rcases hqX with ⟨p₁, x₁, hx₁, hEq₁⟩
  rcases hqA with ⟨p₂, x₂, hx₂, hEq₂⟩
  have hRed₁ : red (x₁.1 ++ epsRSeq.1) = x₁ := by simp
  have hRed₂ : red (x₂.1 ++ epsRSeq.1) = x₂ := by simp
  rw [hRed₁] at hEq₁
  rw [hRed₂] at hEq₂
  have hEnc : encodeRSeqAtom x₁ p₁ = encodeRSeqAtom x₂ p₂ :=
    Formula.atom.inj (hEq₁.trans hEq₂.symm)
  obtain ⟨rfl, rfl⟩ := encodeRSeqAtom_inj hEnc
  exact (Bunch.rseqSharesVar_def X (.atomic A)).2 ⟨p₁, x₁, hx₁, hx₂⟩

/-- Tree-based `BProvable` formulation of the Section 4 $\mathsf{rseq}$-sharing theorem: if
`BProvable ⟨X, A⟩`, then `X` and `.atomic A` $\mathsf{rseq}$-share a variable. -/
theorem BProvable.rseqSharesVar {X : Bunch} {A : Formula} (h : BProvable ⟨X, A⟩) :
    X.RSeqSharesVar (.atomic A) :=
  ((bProvable_iff_bProves ⟨X, A⟩).1 h).rseqSharesVar

/-! ### Depth Projection: $\mathsf{rseq}$-Sharing Refines Depth-Sharing -/

/-- Integer depth contribution of a single symbol in `SeqSym`. -/
def symDepth : SeqSym → ℤ
  | .l | .r => 1 | .lam => -1 | .rho | .n => 0

/-- Net integer depth shift of a symbol sequence in $\mathsf{seq}$. -/
def seqDepth : Seq → ℤ
  | [] => 0 | c :: s => symDepth c + seqDepth s

theorem seqDepth_def (s : Seq) :
    seqDepth s = match s with | [] => 0 | c :: t => symDepth c + seqDepth t := by
  cases s <;> rfl

@[simp, grind =] theorem seqDepth_nil : seqDepth [] = 0 := rfl
@[simp, grind =] theorem seqDepth_cons (c : SeqSym) (s : Seq) :
    seqDepth (c :: s) = symDepth c + seqDepth s := rfl

@[simp, grind =] theorem seqDepth_append (s₁ s₂ : Seq) :
    seqDepth (s₁ ++ s₂) = seqDepth s₁ + seqDepth s₂ := by
  induction s₁ with
  | nil => simp
  | cons c t ih =>
    rw [List.cons_append, seqDepth_cons, seqDepth_cons, ih]
    omega

private lemma seqDepth_eq_of_immediateRed {x y : Seq} (h : ImmediateRed x y) :
    seqDepth x = seqDepth y := by
  cases h <;> simp [symDepth]

private lemma seqDepth_eq_of_reducesTo {x y : Seq} (h : ReducesTo x y) :
    seqDepth x = seqDepth y := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (seqDepth_eq_of_immediateRed hstep)

@[simp, grind =] theorem seqDepth_redSeq (s : Seq) : seqDepth (redSeq s) = seqDepth s :=
  (seqDepth_eq_of_reducesTo (reducesTo_redSeq s)).symm

/-- `seqDepth` is invariant under canonical reduction `red`. -/
theorem seqDepth_red (s : Seq) : seqDepth (red s).1 = seqDepth s :=
  seqDepth_redSeq s

/-- Every occurrence of `Y` falling under reduced sequence `x` in `X` occurs at integer depth
`seqDepth x.1` in `X`. -/
theorem FallsUnder.occursAtDepth {Y X : Bunch} {x : RSeq} (h : FallsUnder Y x X) :
    OccursAtDepth Y (seqDepth x.1) X := by
  induction h with
  | root X => simpa using OccursAtDepth.root X
  | @semiLeft Y₁ _ _ x _ ih =>
    have hEq : seqDepth (red ([.lam] ++ x.1)).1 = seqDepth x.1 - 1 := by
      rw [seqDepth_red, seqDepth_append, seqDepth_cons, seqDepth_nil, symDepth]
      omega
    exact hEq ▸ ih.semiLeft
  | @semiRight _ Y₂ _ x _ ih =>
    have hEq : seqDepth (red ([.rho] ++ x.1)).1 = seqDepth x.1 := by simp [symDepth]
    exact hEq ▸ ih.semiRight
  | commaLeft _ ih => exact ih.commaLeft
  | commaRight _ ih => exact ih.commaRight
  | conjLeft _ ih => exact ih.conjLeft
  | conjRight _ ih => exact ih.conjRight
  | @neg A _ x _ ih =>
    have hEq : seqDepth (red ([.n] ++ x.1)).1 = seqDepth x.1 := by simp [symDepth]
    exact hEq ▸ ih.neg
  | disjLeft _ ih => exact ih.disjLeft
  | disjRight _ ih => exact ih.disjRight
  | @impLeft A _ _ x _ ih =>
    have hEq : seqDepth (red ([.l] ++ x.1)).1 = seqDepth x.1 + 1 := by
      rw [seqDepth_red, seqDepth_append, seqDepth_cons, seqDepth_nil, symDepth]
      omega
    exact hEq ▸ ih.impLeft
  | @impRight _ B _ x _ ih =>
    have hEq : seqDepth (red ([.r] ++ x.1)).1 = seqDepth x.1 + 1 := by
      rw [seqDepth_red, seqDepth_append, seqDepth_cons, seqDepth_nil, symDepth]
      omega
    exact hEq ▸ ih.impRight
  | @fusionLeft A _ _ x _ ih =>
    have hEq : seqDepth (red ([.lam] ++ x.1)).1 = seqDepth x.1 - 1 := by
      rw [seqDepth_red, seqDepth_append, seqDepth_cons, seqDepth_nil, symDepth]
      omega
    exact hEq ▸ ih.fusionLeft
  | @fusionRight _ B _ x _ ih =>
    have hEq : seqDepth (red ([.rho] ++ x.1)).1 = seqDepth x.1 := by simp [symDepth]
    exact hEq ▸ ih.fusionRight

/-- Every $\mathsf{rseq}$-shared variable between two bunches is also depth-shared. -/
theorem Bunch.RSeqSharesVar.depthSharesVar {X Y : Bunch} (h : X.RSeqSharesVar Y) :
    X.DepthSharesVar Y := by
  rcases (Bunch.rseqSharesVar_def X Y).1 h with ⟨p, x, hX, hY⟩
  exact (Bunch.depthSharesVar_def X Y).2 ⟨p, seqDepth x.1, hX.occursAtDepth, hY.occursAtDepth⟩

/-- Canonical embedding of a depth substitution `d` at base depth `n` into `RSeqSubst` via
`seqDepth`. -/
def DepthSubst.toRSeqSubst (d : DepthSubst) (n : ℤ) : RSeqSubst :=
  fun x p => d (n + seqDepth x.1) p

@[simp, grind =] theorem DepthSubst.toRSeqSubst_apply (d : DepthSubst) (n : ℤ) (x : RSeq)
    (p : Atom) : d.toRSeqSubst n x p = d (n + seqDepth x.1) p := rfl

/-- Applying `d.toRSeqSubst n` at `x : RSeq` to a formula `A` coincides with `d.applyFormula` at
depth `n + seqDepth x.1`. -/
@[simp, grind =] theorem DepthSubst.applyFormula_toRSeqSubst (d : DepthSubst) (n : ℤ) (x : RSeq)
    (A : Formula) :
    (d.toRSeqSubst n).applyFormula x A = d.applyFormula (n + seqDepth x.1) A := by
  induction A generalizing x with
  | atom p => rfl
  | neg A ih =>
    rw [RSeqSubst.applyFormula_neg, DepthSubst.applyFormula_neg, ih]
    simp [symDepth]
  | conj A B ihA ihB =>
    rw [RSeqSubst.applyFormula_conj, DepthSubst.applyFormula_conj, ihA, ihB]
  | disj A B ihA ihB =>
    rw [RSeqSubst.applyFormula_disj, DepthSubst.applyFormula_disj, ihA, ihB]
  | imp A B ihA ihB =>
    rw [RSeqSubst.applyFormula_imp, DepthSubst.applyFormula_imp, ihA, ihB]
    have hL : n + seqDepth (red ([.l] ++ x.1)).1 = n + seqDepth x.1 + 1 := by
      rw [seqDepth_red, seqDepth_append, seqDepth_cons, seqDepth_nil, symDepth]
      omega
    have hR : n + seqDepth (red ([.r] ++ x.1)).1 = n + seqDepth x.1 + 1 := by
      rw [seqDepth_red, seqDepth_append, seqDepth_cons, seqDepth_nil, symDepth]
      omega
    rw [hL, hR]
  | fusion A B ihA ihB =>
    rw [RSeqSubst.applyFormula_fusion, DepthSubst.applyFormula_fusion, ihA, ihB]
    have hL : n + seqDepth (red ([.lam] ++ x.1)).1 = n + seqDepth x.1 - 1 := by
      rw [seqDepth_red, seqDepth_append, seqDepth_cons, seqDepth_nil, symDepth]
      omega
    have hR : n + seqDepth (red ([.rho] ++ x.1)).1 = n + seqDepth x.1 := by
      simp [symDepth]
    rw [hL, hR]

/-- Applying `d.toRSeqSubst n` at `x : RSeq` to a bunch `X` coincides with `d.applyBunch` at depth
`n + seqDepth x.1`, showing that every depth substitution is realized by an
$\mathsf{rseq}$-substitution. -/
@[simp, grind =] theorem DepthSubst.applyBunch_toRSeqSubst (d : DepthSubst) (n : ℤ) (x : RSeq)
    (X : Bunch) :
    (d.toRSeqSubst n).applyBunch x X = d.applyBunch (n + seqDepth x.1) X := by
  induction X generalizing x with
  | atomic A => simp
  | comma X₁ X₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | semi X₁ X₂ ih₁ ih₂ =>
    rw [RSeqSubst.applyBunch_semi, DepthSubst.applyBunch_semi, ih₁, ih₂]
    have hL : n + seqDepth (red ([.lam] ++ x.1)).1 = n + seqDepth x.1 - 1 := by
      rw [seqDepth_red, seqDepth_append, seqDepth_cons, seqDepth_nil, symDepth]
      omega
    have hR : n + seqDepth (red ([.rho] ++ x.1)).1 = n + seqDepth x.1 := by
      simp [symDepth]
    rw [hL, hR]

end Papers.arxiv_2409_10418
