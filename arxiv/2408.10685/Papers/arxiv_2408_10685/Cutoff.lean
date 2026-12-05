module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raz Lotan, Eden Frenkel, Sharon Shoham,
   "Proving Cutoff Bounds for Safety Properties in First-Order Logic", arXiv:2408.10685,
   https://arxiv.org/abs/2408.10685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10685.Defs

import Mathlib.Data.Nat.Find

/-!
# Cutoffs and Size-Reducing Simulations

This module formalizes Section 3.2 (`main.tex:423-526`) and the corresponding appendix proofs
(`main.tex:1038-1065`) of Raz Lotan, Eden Frenkel, and Sharon Shoham, *Proving Cutoff Bounds for
Safety Properties in First-Order Logic* (`arXiv:2408.10685`):

- Definition 1 (`def:cutoff`, `main.tex:431-438`): `IsCutoff`, plus `exists_cutoff`
  (`main.tex:442-443`).
- Definition 2 (`def:size_reducing_sim`, `main.tex:454-463`): `IsSizeReducingSimulation`.
- Theorem 1 (`theorem:soundness` / `theorem:soundness_app`, `main.tex:470-472, 1038-1052`):
  `isCutoff_of_isSizeReducingSimulation`.
- Definition 3 (`def:strong_size_reducing_sim`, `main.tex:498-513`):
  `IsStrongSizeReducingSimulation`.
- Lemma 1 (`lem:strong_is_weak` / `lem:strong_is_weak_app`, `main.tex:519-521, 1055-1065`):
  `IsStrongSizeReducingSimulation.toSizeReducingSimulation`, together with a concrete witness
  (`exists_sizeReducingSim_no_strongSim`) demonstrating that the converse fails (`main.tex:524`).
-/

public section

namespace Papers.arxiv_2408_10685

open FirstOrder FirstOrder.Language

universe u v w

variable {L : FirstOrder.Language.{u, v}} {U : Type w}

/-! ## Cutoffs (Definition 1, `def:cutoff`, `main.tex:431-443`) -/

/-- Definition 1 (`def:cutoff`, `main.tex:431-438`): a natural number `k` is a *cutoff* for
$T_{\mathrm{fin}}$ and $P$ if $T_{\mathrm{fin}} \models P$ holds if and only if
$T_{\mathcal{D}} \models P$ for every finite nonempty domain $\mathcal{D}$ with
$|\mathcal{D}| \le k$. -/
def IsCutoff (spec : FOSpec L) (U : Type w) (P : Set (FOState L U)) (k : ℕ) : Prop :=
  (spec.finTS U).IsSafe P ↔
    ∀ D : Set U, D.Nonempty → D.Finite → D.ncard ≤ k → (spec.domainTS U D).IsSafe P

/-- Characterization of `IsCutoff`. -/
theorem isCutoff_iff (spec : FOSpec L) (U : Type w) (P : Set (FOState L U)) (k : ℕ) :
    IsCutoff spec U P k ↔
      ((spec.finTS U).IsSafe P ↔
        ∀ D : Set U, D.Nonempty → D.Finite → D.ncard ≤ k → (spec.domainTS U D).IsSafe P) :=
  Iff.rfl

/-- Equivalence of the finite-cardinality guard `D.Finite ∧ D.ncard ≤ k` with the extended-natural
bound `D.encard ≤ k` in `IsCutoff`. -/
theorem isCutoff_iff_encard (spec : FOSpec L) (U : Type w) (P : Set (FOState L U)) (k : ℕ) :
    IsCutoff spec U P k ↔
      ((spec.finTS U).IsSafe P ↔
        ∀ D : Set U, D.Nonempty → D.encard ≤ k → (spec.domainTS U D).IsSafe P) := by
  rw [isCutoff_iff]
  refine iff_congr Iff.rfl ?_
  constructor
  · intro h D hne hle
    have hfin : D.Finite := Set.finite_of_encard_le_coe hle
    have hnc : D.ncard ≤ k := by
      have heq : (D.ncard : ℕ∞) = D.encard := hfin.cast_ncard_eq
      rw [← heq] at hle
      exact Nat.cast_le.1 hle
    exact h D hne hfin hnc
  · intro h D hne hfin hnc
    have hle : D.encard ≤ k := by
      rw [← hfin.cast_ncard_eq]
      exact Nat.cast_le.2 hnc
    exact h D hne hle

/-- Unnumbered remark (`main.tex:442-443`): for any fixed first-order specification and safety
property, a cutoff always exists. -/
theorem exists_cutoff (spec : FOSpec L) (U : Type w) (P : Set (FOState L U)) :
    ∃ k : ℕ, IsCutoff spec U P k := by
  classical
  by_cases hsafe : (spec.finTS U).IsSafe P
  · refine ⟨0, ?_⟩
    exact ⟨fun _ D _ hfin _ ↦ spec.isSafe_domainTS_of_isSafe_finTS hfin hsafe, fun _ ↦ hsafe⟩
  · rw [TransitionSystem.isSafe_iff, not_forall] at hsafe
    rcases hsafe with ⟨s, hs⟩
    rw [not_imp] at hs
    rcases hs with ⟨hsreach, hsnotP⟩
    have hfin : s.dom.Finite :=
      (spec.mem_finTS_states_iff.1 ((spec.finTS U).reachable_mem_states hsreach)).1
    refine ⟨s.dom.ncard, ?_⟩
    constructor
    · intro h D _ hDfin _
      exact spec.isSafe_domainTS_of_isSafe_finTS hDfin h
    · intro hbound
      exfalso
      have hsdom : (spec.domainTS U s.dom).Reachable s :=
        (spec.reachable_finTS_iff_domainTS.1 hsreach).2
      exact hsnotP ((TransitionSystem.isSafe_iff.1 (hbound s.dom s.dom_nonempty hfin le_rfl))
        s hsdom)

/-! ## Size-Reducing Simulations (Definition 2 & Theorem 1, `main.tex:454-476, 1038-1052`) -/

/-- Definition 2 (`def:size_reducing_sim`, `main.tex:454-463`): a *size-reducing simulation* for
$T_{\mathrm{fin}}$, $P$, and a bound $k$ is a relation $H \subseteq S_{\mathrm{fin}} \times
S_{\mathrm{fin}}$ satisfying size reduction, initiation, simulation (modulo
$R_{\mathrm{fin}}^\star$), and fault preservation. -/
structure IsSizeReducingSimulation (spec : FOSpec L) (U : Type w) (P : Set (FOState L U))
    (k : ℕ) (H : FOState L U → FOState L U → Prop) : Prop where
  /-- Left projection lies in $S_{\mathrm{fin}}$. -/
  mem_left : ∀ ⦃sh sl⦄, H sh sl → sh ∈ (spec.finTS U).states
  /-- Right projection lies in $S_{\mathrm{fin}}$. -/
  mem_right : ∀ ⦃sh sl⦄, H sh sl → sl ∈ (spec.finTS U).states
  /-- Item 1 (`item:size`): $|s^\ell| < |s^h|$ for every $(s^h, s^\ell) \in H$. -/
  size_reduction : ∀ ⦃sh sl⦄, H sh sl → sl.dom.ncard < sh.dom.ncard
  /-- Item 2 (`item:initation`): every initial $s^h \in I_{\mathrm{fin}}$ with $|s^h| > k$ is
  simulated by some initial $s^\ell \in I_{\mathrm{fin}}$. -/
  initiation : ∀ ⦃sh⦄, sh ∈ (spec.finTS U).init → k < sh.dom.ncard →
    ∃ sl ∈ (spec.finTS U).init, H sh sl
  /-- Item 3 (`item:simulation`): every step from $s^h$ is matched by a multi-step transition
  in $R_{\mathrm{fin}}^\star$ from $s^\ell$. -/
  simulation : ∀ ⦃sh sl sh'⦄, H sh sl → (spec.finTS U).step sh sh' →
    ∃ sl' ∈ (spec.finTS U).states, H sh' sl' ∧
      Relation.ReflTransGen (spec.finTS U).step sl sl'
  /-- Item 4 (`item:bad`): if $(s^h, s^\ell) \in H$ and $s^h \notin P$, then $s^\ell \notin P$. -/
  fault_preservation : ∀ ⦃sh sl⦄, H sh sl → sh ∉ P → sl ∉ P

/-- Theorem 1 (`theorem:soundness`, `main.tex:470-472`; `theorem:soundness_app`,
`main.tex:1038-1052`): if $H$ is a size-reducing simulation for $T_{\mathrm{fin}}$, $P$, and $k$,
then $k$ is a cutoff for $T_{\mathrm{fin}}$ and $P$. -/
theorem isCutoff_of_isSizeReducingSimulation {spec : FOSpec L} {U : Type w}
    {P : Set (FOState L U)} {k : ℕ} {H : FOState L U → FOState L U → Prop}
    (hH : IsSizeReducingSimulation spec U P k H) :
    IsCutoff spec U P k := by
  classical
  constructor
  · intro hsafe D _ hfin _
    exact spec.isSafe_domainTS_of_isSafe_finTS hfin hsafe
  · intro hbound
    by_contra hunsafe
    have hex : ∃ n : ℕ, ∃ s : FOState L U,
        (spec.finTS U).Reachable s ∧ s ∉ P ∧ s.dom.ncard = n := by
      rw [TransitionSystem.isSafe_iff, not_forall] at hunsafe
      rcases hunsafe with ⟨s, hs⟩
      rw [not_imp] at hs
      exact ⟨s.dom.ncard, s, hs.1, hs.2, rfl⟩
    let n : ℕ := Nat.find hex
    obtain ⟨sh, hreach, hsnotP, hcard⟩ := Nat.find_spec hex
    have hmin : ∀ s : FOState L U, (spec.finTS U).Reachable s → s ∉ P → n ≤ s.dom.ncard := by
      intro s hsr hsnp
      exact Nat.find_min' hex ⟨s, hsr, hsnp, rfl⟩
    by_cases hle : n ≤ k
    · have hfin : sh.dom.Finite :=
        (spec.mem_finTS_states_iff.1 ((spec.finTS U).reachable_mem_states hreach)).1
      have hdomReach : (spec.domainTS U sh.dom).Reachable sh :=
        (spec.reachable_finTS_iff_domainTS.1 hreach).2
      have hdomSafe := TransitionSystem.isSafe_iff.1
        (hbound sh.dom sh.dom_nonempty hfin (hcard ▸ hle))
      exact hsnotP (hdomSafe sh hdomReach)
    · have hgt : k < n := Nat.lt_of_not_ge hle
      rw [TransitionSystem.reachable_iff] at hreach
      rcases hreach with ⟨t, tr, htrace, hlast⟩
      rw [TransitionSystem.isTrace_iff] at htrace
      rcases htrace with ⟨hinit, htr⟩
      have hdom_eq : ∀ i : Fin (t + 1), (tr i).dom = (tr 0).dom := by
        intro i
        induction i using Fin.induction with
        | zero => rfl
        | succ j ih => exact (spec.dom_eq_of_finTS_step (htr j)).symm.trans ih
      have hcard0 : (tr 0).dom.ncard = n := by
        have hdomLast : sh.dom = (tr 0).dom := hlast ▸ hdom_eq (Fin.last t)
        rw [← hdomLast, hcard]
      have hsim_trace : ∀ i : Fin (t + 1),
          ∃ sl : FOState L U, (spec.finTS U).Reachable sl ∧ H (tr i) sl := by
        intro i
        induction i using Fin.induction with
        | zero =>
          obtain ⟨sl0, hsl0_init, hH0⟩ := hH.initiation hinit (hcard0.symm ▸ hgt)
          exact ⟨sl0, TransitionSystem.reachable_of_init hsl0_init, hH0⟩
        | succ j ih =>
          rcases ih with ⟨slj, hslj_reach, hHj⟩
          obtain ⟨sl', _, hH', hstar⟩ := hH.simulation hHj (htr j)
          exact ⟨sl', TransitionSystem.reachable_reflTransGen hslj_reach hstar, hH'⟩
      obtain ⟨sl, hsl_reach, hHlast⟩ := hsim_trace (Fin.last t)
      rw [hlast] at hHlast
      have hsl_notP : sl ∉ P := hH.fault_preservation hHlast hsnotP
      have hlt : sl.dom.ncard < n := by
        have hlt' := hH.size_reduction hHlast
        rw [hcard] at hlt'
        exact hlt'
      exact (not_lt_of_ge (hmin sl hsl_reach hsl_notP)) hlt

/-! ## Strong Size-Reducing Simulations (Definition 3 & Lemma 1, `main.tex:498-525, 1055-1065`) -/

/-- Definition 3 (`def:strong_size_reducing_sim`, `main.tex:498-513`): a *strong size-reducing
simulation* for $T_{\mathrm{fin}}$, $P$, and $k$ strengthens initiation and simulation to universal
properties paired with inductive totality. -/
structure IsStrongSizeReducingSimulation (spec : FOSpec L) (U : Type w) (P : Set (FOState L U))
    (k : ℕ) (H : FOState L U → FOState L U → Prop) : Prop where
  /-- Left projection lies in $S_{\mathrm{fin}}$. -/
  mem_left : ∀ ⦃sh sl⦄, H sh sl → sh ∈ (spec.finTS U).states
  /-- Right projection lies in $S_{\mathrm{fin}}$. -/
  mem_right : ∀ ⦃sh sl⦄, H sh sl → sl ∈ (spec.finTS U).states
  /-- Item 1 (`item:strong_size`): $|s^\ell| < |s^h|$. -/
  size_reduction : ∀ ⦃sh sl⦄, H sh sl → sl.dom.ncard < sh.dom.ncard
  /-- Item 2 (`item:strong_initation`): if $(s^h, s^\ell) \in H$ and $s^h \in I_{\mathrm{fin}}$,
  then $s^\ell \in I_{\mathrm{fin}}$. -/
  strong_initiation : ∀ ⦃sh sl⦄, H sh sl → sh ∈ (spec.finTS U).init → sl ∈ (spec.finTS U).init
  /-- Item 3 (`item:strong_simulation`): matching transitions on same-domain low states yield a
  single transition or stutter. -/
  strong_simulation : ∀ ⦃sh sl sh' sl'⦄, H sh sl → H sh' sl' →
    (spec.finTS U).step sh sh' → sl.dom = sl'.dom →
    (spec.finTS U).step sl sl' ∨ sl = sl'
  /-- Item 4 (`item:strong_bad`): fault preservation. -/
  fault_preservation : ∀ ⦃sh sl⦄, H sh sl → sh ∉ P → sl ∉ P
  /-- Item 5a (`item:strong_inductive_totality`, initial states): every initial state of size $> k$
  has a simulating state in $S_{\mathrm{fin}}$. -/
  totality_init : ∀ ⦃sh⦄, sh ∈ (spec.finTS U).init → k < sh.dom.ncard →
    ∃ sl ∈ (spec.finTS U).states, H sh sl
  /-- Item 5b (`item:strong_inductive_totality`, transitions): for every transition $(s^h, s^{h'})$
  and every $s^\ell$ simulating $s^h$, there exists $s^{\ell'} \in S_{\mathrm{fin}}$ simulating
  $s^{h'}$ with $\mathrm{dom}(s^\ell) = \mathrm{dom}(s^{\ell'})$. -/
  totality_step : ∀ ⦃sh sh' sl⦄, (spec.finTS U).step sh sh' → H sh sl →
    ∃ sl' ∈ (spec.finTS U).states, H sh' sl' ∧ sl.dom = sl'.dom

/-- Lemma 1 (`lem:strong_is_weak`, `main.tex:519-521`; `lem:strong_is_weak_app`,
`main.tex:1055-1065`): every strong size-reducing simulation is a size-reducing simulation. -/
theorem IsStrongSizeReducingSimulation.toSizeReducingSimulation {spec : FOSpec L} {U : Type w}
    {P : Set (FOState L U)} {k : ℕ} {H : FOState L U → FOState L U → Prop}
    (hH : IsStrongSizeReducingSimulation spec U P k H) :
    IsSizeReducingSimulation spec U P k H where
  mem_left := hH.mem_left
  mem_right := hH.mem_right
  size_reduction := hH.size_reduction
  initiation sh hinit hgt := by
    obtain ⟨sl, _, hRel⟩ := hH.totality_init hinit hgt
    exact ⟨sl, hH.strong_initiation hRel hinit, hRel⟩
  simulation sh sl sh' hRel hstep := by
    obtain ⟨sl', hsl', hRel', hdom⟩ := hH.totality_step hstep hRel
    refine ⟨sl', hsl', hRel', ?_⟩
    rcases hH.strong_simulation hRel hRel' hstep hdom with hst | rfl
    · exact Relation.ReflTransGen.single hst
    · exact Relation.ReflTransGen.refl
  fault_preservation := hH.fault_preservation

/-- Corollary of Theorem 1 and Lemma 1: if $H$ is a strong size-reducing simulation for
$T_{\mathrm{fin}}$, $P$, and $k$, then $k$ is a cutoff for $T_{\mathrm{fin}}$ and $P$. -/
theorem isCutoff_of_isStrongSizeReducingSimulation {spec : FOSpec L} {U : Type w}
    {P : Set (FOState L U)} {k : ℕ} {H : FOState L U → FOState L U → Prop}
    (hH : IsStrongSizeReducingSimulation spec U P k H) :
    IsCutoff spec U P k :=
  isCutoff_of_isSizeReducingSimulation hH.toSizeReducingSimulation

/-! ## Converse Separation for Lemma 1 (`main.tex:524`) -/

/-- A two-proposition vocabulary (two 0-ary relation symbols `false` and `true`) used to witness
that a transition system can admit a size-reducing simulation without admitting any strong
size-reducing simulation (`main.tex:524`). -/
private abbrev twoBoolLang : FirstOrder.Language.{0, 0} :=
  ⟨fun _ ↦ Empty, fun | 0 => Bool | _ + 1 => Empty⟩

/-- 0-ary atomic sentence for Boolean flag `flag` in `twoBoolLang`. -/
private def flagSent (flag : Bool) : twoBoolLang.Sentence :=
  Relations.formula (L := twoBoolLang) (n := 0) flag finZeroElim

/-- Two-step vs. one-step jump specification witnessing the strictness of Lemma 1 (`main.tex:524`):
on domains of size `≥ 2`, `(false, false)` jumps directly to `(true, true)` in one step;
on domains of size `1`, `(false, false)` transitions to `(true, false)` and then `(true, true)`
in two steps. -/
private def jumpSpec : FOSpec twoBoolLang where
  axiomFormula := ⊤
  initFormula := (flagSent false).not ⊓ (flagSent true).not
  transFormula :=
    let aPre := LHom.sumInl.onSentence (flagSent false)
    let bPre := LHom.sumInl.onSentence (flagSent true)
    let aPost := LHom.sumInr.onSentence (flagSent false)
    let bPost := LHom.sumInr.onSentence (flagSent true)
    let ge2 := Sentence.cardGe (twoBoolLang.sum twoBoolLang) 2
    (ge2 ⊓ aPre.not ⊓ bPre.not ⊓ aPost ⊓ bPost) ⊔
      (ge2.not ⊓ aPre.not ⊓ bPre.not ⊓ aPost ⊓ bPost.not) ⊔
      (ge2.not ⊓ aPre ⊓ bPre.not ⊓ aPost ⊓ bPost)

/-- Safety specification `¬ (a ∧ b)` for `jumpSpec`. -/
private def jumpSafety : twoBoolLang.Sentence :=
  (flagSent false ⊓ flagSent true).not

@[instance_reducible]
private noncomputable def mkTwoBoolStruct (D : Set ℕ) (a b : Bool) : twoBoolLang.Structure D where
  funMap {_} f := Empty.elim f
  RelMap {n} r _ :=
    match n, r with
    | 0, false => a = true
    | 0, true => b = true
    | _ + 1, r => Empty.elim r

private theorem realize_flagSent_mk (D : Set ℕ) (a b flag : Bool) :
    @Sentence.Realize twoBoolLang D (mkTwoBoolStruct D a b) (flagSent flag) ↔
      (if flag then b = true else a = true) := by
  cases flag <;> exact Iff.rfl

private theorem satisfies_jumpAx (s : FOState twoBoolLang ℕ) :
    s.Satisfies jumpSpec.axiomFormula :=
  (s.satisfies_iff _).2 (@Sentence.realize_top twoBoolLang s.dom s.interp)

private theorem realize_jumpSpec_trans_iff {D : Set ℕ} (hfin : D.Finite)
    (I₁ I₂ : twoBoolLang.Structure D) :
    @Sentence.Realize (twoBoolLang.sum twoBoolLang) D
      (@Language.sumStructure twoBoolLang twoBoolLang D I₁ I₂) jumpSpec.transFormula ↔
      (1 < D.ncard ∧ ¬ @Sentence.Realize twoBoolLang D I₁ (flagSent false) ∧
        ¬ @Sentence.Realize twoBoolLang D I₁ (flagSent true) ∧
        @Sentence.Realize twoBoolLang D I₂ (flagSent false) ∧
        @Sentence.Realize twoBoolLang D I₂ (flagSent true)) ∨
      (¬ 1 < D.ncard ∧ ¬ @Sentence.Realize twoBoolLang D I₁ (flagSent false) ∧
        ¬ @Sentence.Realize twoBoolLang D I₁ (flagSent true) ∧
        @Sentence.Realize twoBoolLang D I₂ (flagSent false) ∧
        ¬ @Sentence.Realize twoBoolLang D I₂ (flagSent true)) ∨
      (¬ 1 < D.ncard ∧ @Sentence.Realize twoBoolLang D I₁ (flagSent false) ∧
        ¬ @Sentence.Realize twoBoolLang D I₁ (flagSent true) ∧
        @Sentence.Realize twoBoolLang D I₂ (flagSent false) ∧
        @Sentence.Realize twoBoolLang D I₂ (flagSent true)) := by
  let _ : (twoBoolLang.sum twoBoolLang).Structure D :=
    @Language.sumStructure twoBoolLang twoBoolLang D I₁ I₂
  have : Finite D := hfin.to_subtype
  have hge : @Sentence.Realize (twoBoolLang.sum twoBoolLang) D
      (@Language.sumStructure twoBoolLang twoBoolLang D I₁ I₂)
      (Sentence.cardGe (twoBoolLang.sum twoBoolLang) 2) ↔ 1 < D.ncard := by
    rw [FOSpec.realize_sizeGt_iff 1, Nat.card_coe_set_eq]
  simp only [jumpSpec, Sentence.realize_sup, Sentence.realize_inf, Sentence.realize_not,
    realize_sumInl_onSentence, realize_sumInr_onSentence, hge]
  tauto

/-- Remark after Lemma 1 (`main.tex:524`): the converse of Lemma 1 fails — there exists a
first-order transition system specification (`jumpSpec`) and safety property (`jumpSafety`) that
admit a size-reducing simulation for `k = 1`, yet admit no strong size-reducing simulation for
`k = 1`. -/
theorem exists_sizeReducingSim_no_strongSim :
    ∃ (L : FirstOrder.Language.{0, 0}) (spec : FOSpec L) (φ : L.Sentence) (k : ℕ),
      (∃ H, IsSizeReducingSimulation spec ℕ (spec.safetyProp ℕ φ) k H) ∧
      (∀ H, ¬ IsStrongSizeReducingSimulation spec ℕ (spec.safetyProp ℕ φ) k H) := by
  classical
  refine ⟨twoBoolLang, jumpSpec, jumpSafety, 1, ?_, ?_⟩
  · let H : FOState twoBoolLang ℕ → FOState twoBoolLang ℕ → Prop := fun sh sl ↦
      sh.dom.Finite ∧ 1 < sh.dom.ncard ∧ sl.dom = {0} ∧
        (sh.Satisfies (flagSent false) ↔ sl.Satisfies (flagSent false)) ∧
        (sh.Satisfies (flagSent true) ↔ sl.Satisfies (flagSent true))
    refine ⟨H, ?_⟩
    refine
      { mem_left := fun sh _ h ↦
          jumpSpec.mem_finTS_states_iff.2 ⟨h.1, satisfies_jumpAx sh⟩
        mem_right := fun _ sl h ↦
          jumpSpec.mem_finTS_states_iff.2 ⟨h.2.2.1 ▸ Set.finite_singleton 0, satisfies_jumpAx sl⟩
        size_reduction := fun sh sl h ↦ by
          rw [h.2.2.1, Set.ncard_singleton]
          exact h.2.1
        initiation := fun sh hinit hgt ↦ by
          rw [jumpSpec.mem_finTS_init_iff] at hinit
          let sl : FOState twoBoolLang ℕ :=
            ⟨{0}, Set.singleton_nonempty 0, mkTwoBoolStruct {0} false false⟩
          have hinitF := (sh.satisfies_iff _).1 hinit.2.2
          simp only [jumpSpec, Sentence.realize_inf, Sentence.realize_not] at hinitF
          have ha : ¬ sh.Satisfies (flagSent false) := fun h ↦ hinitF.1 ((sh.satisfies_iff _).1 h)
          have hb : ¬ sh.Satisfies (flagSent true) := fun h ↦ hinitF.2 ((sh.satisfies_iff _).1 h)
          have hla : ¬ sl.Satisfies (flagSent false) := by
            rw [FOState.satisfies_iff]
            simp [sl, realize_flagSent_mk]
          have hlb : ¬ sl.Satisfies (flagSent true) := by
            rw [FOState.satisfies_iff]
            simp [sl, realize_flagSent_mk]
          have hslInit : sl ∈ (jumpSpec.finTS ℕ).init := by
            rw [jumpSpec.mem_finTS_init_iff]
            refine ⟨Set.finite_singleton 0, satisfies_jumpAx sl, ?_⟩
            rw [FOState.satisfies_iff]
            simp only [jumpSpec, Sentence.realize_inf, Sentence.realize_not]
            exact ⟨fun h ↦ hla ((sl.satisfies_iff _).2 h), fun h ↦ hlb ((sl.satisfies_iff _).2 h)⟩
          exact ⟨sl, hslInit, hinit.1, hgt, rfl, iff_of_false ha hla, iff_of_false hb hlb⟩
        simulation := fun sh sl sh' hRel hstep ↦ by
          rcases hRel with ⟨hfin, hgt, hdoml, hiffA, hiffB⟩
          rw [jumpSpec.finTS_step_iff] at hstep
          rcases hstep with ⟨_, _, _, htwo⟩
          rw [FOState.satisfiesTwo_iff] at htwo
          rcases htwo with ⟨hdomEq, htrans⟩
          rcases sh with ⟨D, hD, I⟩
          rcases sh' with ⟨D', hD', I'⟩
          dsimp only at hfin hgt hdomEq hiffA hiffB htrans
          subst hdomEq
          have htrans' := (realize_jumpSpec_trans_iff hfin I I').1 htrans
          have hab : ¬ @Sentence.Realize twoBoolLang D I (flagSent false) ∧
              ¬ @Sentence.Realize twoBoolLang D I (flagSent true) ∧
              @Sentence.Realize twoBoolLang D I' (flagSent false) ∧
              @Sentence.Realize twoBoolLang D I' (flagSent true) := by
            rcases htrans' with ⟨_, h1, h2, h3, h4⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
            · exact ⟨h1, h2, h3, h4⟩
            · exact absurd hgt hn
            · exact absurd hgt hn
          let sMid : FOState twoBoolLang ℕ :=
            ⟨{0}, Set.singleton_nonempty 0, mkTwoBoolStruct {0} true false⟩
          let sl' : FOState twoBoolLang ℕ :=
            ⟨{0}, Set.singleton_nonempty 0, mkTwoBoolStruct {0} true true⟩
          have hstep1 : (jumpSpec.finTS ℕ).step sl sMid := by
            rw [jumpSpec.finTS_step_iff]
            rcases sl with ⟨Dl, hDl, Il⟩
            dsimp only at hdoml hiffA hiffB
            subst hdoml
            refine ⟨Set.finite_singleton 0, satisfies_jumpAx _, satisfies_jumpAx _,
              (FOState.satisfiesTwo_mk_iff _ _ _ _).2 ?_⟩
            rw [realize_jumpSpec_trans_iff (Set.finite_singleton 0)]
            right; left
            refine ⟨by rw [Set.ncard_singleton]; omega,
              fun h ↦ hab.1 ((FOState.satisfies_iff _ _).1
                (hiffA.2 ((FOState.satisfies_iff _ _).2 h))),
              fun h ↦ hab.2.1 ((FOState.satisfies_iff _ _).1
                (hiffB.2 ((FOState.satisfies_iff _ _).2 h))),
              by simp [realize_flagSent_mk], by simp [realize_flagSent_mk]⟩
          have hstep2 : (jumpSpec.finTS ℕ).step sMid sl' := by
            rw [jumpSpec.finTS_step_iff]
            refine ⟨Set.finite_singleton 0, satisfies_jumpAx _, satisfies_jumpAx _,
              (FOState.satisfiesTwo_mk_iff _ _ _ _).2 ?_⟩
            rw [realize_jumpSpec_trans_iff (Set.finite_singleton 0)]
            right; right
            refine ⟨by rw [Set.ncard_singleton]; omega,
              by simp [realize_flagSent_mk], by simp [realize_flagSent_mk],
              by simp [realize_flagSent_mk], by simp [realize_flagSent_mk]⟩
          have hRel' : H ⟨D, hD', I'⟩ sl' := by
            refine ⟨hfin, hgt, rfl, ?_, ?_⟩
            · refine iff_of_true ((FOState.satisfies_iff _ _).2 hab.2.2.1) ?_
              rw [FOState.satisfies_iff]
              simp [sl', realize_flagSent_mk]
            · refine iff_of_true ((FOState.satisfies_iff _ _).2 hab.2.2.2) ?_
              rw [FOState.satisfies_iff]
              simp [sl', realize_flagSent_mk]
          exact ⟨sl', jumpSpec.mem_finTS_states_iff.2
            ⟨Set.finite_singleton 0, satisfies_jumpAx sl'⟩, hRel',
            (Relation.ReflTransGen.single hstep1).tail hstep2⟩
        fault_preservation := fun sh sl hRel hnotP hslP ↦ by
          apply hnotP
          rw [jumpSpec.mem_safetyProp_iff] at hslP ⊢
          refine ⟨satisfies_jumpAx sh, ?_⟩
          have hP := (sl.satisfies_iff _).1 hslP.2
          rw [FOState.satisfies_iff]
          simp only [jumpSafety, Sentence.realize_not, Sentence.realize_inf] at hP ⊢
          intro ⟨ha, hb⟩
          exact hP ⟨(sl.satisfies_iff _).1 (hRel.2.2.2.1.1 ((sh.satisfies_iff _).2 ha)),
            (sl.satisfies_iff _).1 (hRel.2.2.2.2.1 ((sh.satisfies_iff _).2 hb))⟩ }
  · intro H hH
    let D2 : Set ℕ := {0, 1}
    have hD2ne : D2.Nonempty := ⟨0, Set.mem_insert 0 {1}⟩
    have hD2fin : D2.Finite := (Set.finite_singleton 1).insert 0
    have hD2card : D2.ncard = 2 := Set.ncard_pair (by decide : (0 : ℕ) ≠ 1)
    let sh : FOState twoBoolLang ℕ := ⟨D2, hD2ne, mkTwoBoolStruct D2 false false⟩
    let sh' : FOState twoBoolLang ℕ := ⟨D2, hD2ne, mkTwoBoolStruct D2 true true⟩
    have hsh_init : sh ∈ (jumpSpec.finTS ℕ).init := by
      rw [jumpSpec.mem_finTS_init_iff]
      refine ⟨hD2fin, satisfies_jumpAx sh, ?_⟩
      rw [FOState.satisfies_iff]
      simp only [jumpSpec, Sentence.realize_inf, Sentence.realize_not]
      exact ⟨by simp [sh, realize_flagSent_mk], by simp [sh, realize_flagSent_mk]⟩
    have hsh_gt : 1 < sh.dom.ncard := by
      change 1 < D2.ncard
      omega
    obtain ⟨sl, hsl_st, hRel⟩ := hH.totality_init hsh_init hsh_gt
    have hsl_init : sl ∈ (jumpSpec.finTS ℕ).init := hH.strong_initiation hRel hsh_init
    have hsl_fin : sl.dom.Finite := (jumpSpec.mem_finTS_states_iff.1 hsl_st).1
    have hsl_card : sl.dom.ncard = 1 := by
      have hlt : sl.dom.ncard < 2 := hD2card ▸ hH.size_reduction hRel
      have hpos : 0 < sl.dom.ncard := (Set.ncard_pos hsl_fin).2 sl.dom_nonempty
      omega
    have hsteph : (jumpSpec.finTS ℕ).step sh sh' := by
      rw [jumpSpec.finTS_step_iff]
      refine ⟨hD2fin, satisfies_jumpAx sh, satisfies_jumpAx sh',
        (FOState.satisfiesTwo_mk_iff _ _ _ _).2 ?_⟩
      rw [realize_jumpSpec_trans_iff hD2fin]
      left
      exact ⟨by omega, by simp [realize_flagSent_mk], by simp [realize_flagSent_mk],
        by simp [realize_flagSent_mk], by simp [realize_flagSent_mk]⟩
    obtain ⟨sl', _, hRel', hdoml⟩ := hH.totality_step hsteph hRel
    have hsh'_notP : sh' ∉ jumpSpec.safetyProp ℕ jumpSafety := by
      intro hP
      rw [jumpSpec.mem_safetyProp_iff] at hP
      have h2 := (sh'.satisfies_iff _).1 hP.2
      simp only [jumpSafety, Sentence.realize_not, Sentence.realize_inf] at h2
      exact h2 ⟨by simp [sh', realize_flagSent_mk], by simp [sh', realize_flagSent_mk]⟩
    have hsl'_notP : sl' ∉ jumpSpec.safetyProp ℕ jumpSafety :=
      hH.fault_preservation hRel' hsh'_notP
    have hsl'_ab : sl'.Satisfies (flagSent false) ∧ sl'.Satisfies (flagSent true) := by
      by_contra hnab
      apply hsl'_notP
      rw [jumpSpec.mem_safetyProp_iff]
      refine ⟨satisfies_jumpAx sl', ?_⟩
      rw [FOState.satisfies_iff]
      simp only [jumpSafety, Sentence.realize_not, Sentence.realize_inf]
      intro ⟨ha, hb⟩
      exact hnab ⟨(sl'.satisfies_iff _).2 ha, (sl'.satisfies_iff _).2 hb⟩
    have hsl_na : ¬ sl.Satisfies (flagSent false) := by
      rw [jumpSpec.mem_finTS_init_iff] at hsl_init
      have h2 := (sl.satisfies_iff _).1 hsl_init.2.2
      simp only [jumpSpec, Sentence.realize_inf, Sentence.realize_not] at h2
      intro ha
      exact h2.1 ((sl.satisfies_iff _).1 ha)
    rcases hH.strong_simulation hRel hRel' hsteph hdoml with hstepl | heql
    · rw [jumpSpec.finTS_step_iff] at hstepl
      rcases hstepl with ⟨hfinl, _, _, htwo⟩
      rw [FOState.satisfiesTwo_iff] at htwo
      rcases htwo with ⟨hdl, htl⟩
      rcases sl with ⟨Dl, hDl, Il⟩
      rcases sl' with ⟨Dl', hDl', Il'⟩
      dsimp only at hdl hfinl hsl_card hsl_na hsl'_ab htl
      subst hdl
      have htl' := (realize_jumpSpec_trans_iff hfinl Il Il').1 htl
      rcases htl' with ⟨hgt1, _⟩ | ⟨_, _, _, _, hnb'⟩ | ⟨_, ha, _⟩
      · omega
      · exact hnb' ((FOState.satisfies_iff _ _).1 hsl'_ab.2)
      · exact hsl_na ((FOState.satisfies_iff _ _).2 ha)
    · rw [← heql] at hsl'_ab
      exact hsl_na hsl'_ab.1

end Papers.arxiv_2408_10685
