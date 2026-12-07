module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, Tsubasa Takagi, "Complete
   and Terminating Tableau Calculus for Undirected Graph", arXiv:2405.09162 (v3),
   https://arxiv.org/abs/2405.09162v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09162.TerminationIB
public import Papers.arxiv_2405_09162.UrfathersModel

/-!
# Completeness and Finite Model Property of `TAB_IB` (`IB(@)`)

Named-by-root predicate on branch states, impossibility of a reflexive branch-model world being
named by the root formula (`not_isNamedByRoot_of_refl`), invariance of quasi-subformula truth
across duplicated reflexive copies (`bulldozeModel_refl_iff`), preservation of satisfaction under
bulldozing (`bulldozeModel_satisfies_iff`), completeness and `SimpleGraph`-validity equivalence for
$\mathbf{TAB}_{\mathbf{IB}}$ (`completeness_IB`, `isOrthoValid_iff_isProvableIB`,
`isSimpleGraphValid_iff_isProvableIB`), and the finite orthomodel property with explicit size bound
$2 \cdot 2^{|\mathrm{QSub}(\neg \varphi)|}$ (`finite_model_property_IB`).

## Main declarations

- `Papers.arxiv_2405_09162.IsNamedByRoot`: predicate asserting that a nominal occurs in the true
  quasi-subformula set $T^\Theta(i)$.
- `Papers.arxiv_2405_09162.not_isNamedByRoot_of_refl`: reflexive worlds of `branchModel hinv` on
  an open `IB`-saturated reachable state cannot be named by the root formula.
- `Papers.arxiv_2405_09162.bulldozeModel_refl_iff`: duplicated copies `(u, false)` and
  `(u, true)` of a reflexive world satisfy the same quasi-subformulas of `s.rootFormula`.
- `Papers.arxiv_2405_09162.bulldozeModel_satisfies_iff`: bulldozing preserves satisfaction of
  every quasi-subformula of `s.rootFormula` at `u` and `toBulldoze u`.
- `Papers.arxiv_2405_09162.completeness_IB`,
  `Papers.arxiv_2405_09162.isOrthoValid_iff_isProvableIB`,
  `Papers.arxiv_2405_09162.isSimpleGraphValid_iff_isProvableIB`,
  `Papers.arxiv_2405_09162.finite_model_property_IB`: completeness, undirected-graph equivalence,
  and bounded finite orthomodel property for $\mathbf{TAB}_{\mathbf{IB}}$.

## Source correspondence

- `main.tex` (`\label{subseccomp}`, Definition after Example on
  lines 757–759 and Lemma `lemnotnamed` / Figure `tabnamedclose`, lines 761–784):
  `IsNamedByRoot`, `not_isNamedByRoot_of_refl`.
- `main.tex` (`\label{subseccomp}`, Lemma `lemwrequiv`,
  lines 786–802): `bulldozeModel_refl_iff`.
- `main.tex` (`\label{subseccomp}`, Lemma `lembulldozepreserve`,
  lines 804–844): `bulldozeModel_satisfies_iff`.
- `main.tex` (`\label{subseccomp}`, Theorem `thmcompleteIB`,
  lines 848–854): `completeness_IB`, `isOrthoValid_iff_isProvableIB`,
  `isSimpleGraphValid_iff_isProvableIB`, `finite_model_property_IB`.

## Formalization notes

None in this module. (The completeness theorem relies on the general `boxSym` rule of
`IBStep` via `branchModel_satisfies_of_mem`; see `Papers/arxiv_2405_09162/README.md`
(`## Formalization Notes`).)
-/

@[expose] public section

namespace Papers.arxiv_2405_09162

universe u v w

section BulldozingPreservation

variable {P : Type u} {N : Type v}

/-- Predicate asserting that nominal `i` is *named by the root formula* on branch state `s`:
some nominal `j` belongs to the true quasi-subformula set `trueSet s i`. -/
def IsNamedByRoot (s : BranchState P N) (i : N) : Prop :=
  ∃ j : N, HybridFormula.nom j ∈ trueSet s i

/-- Definitional expansion of `IsNamedByRoot`. -/
lemma isNamedByRoot_def (s : BranchState P N) (i : N) :
    IsNamedByRoot s i = (∃ j : N, HybridFormula.nom j ∈ trueSet s i) := rfl

/-- Unfolding characterization of `IsNamedByRoot`. -/
@[simp, grind =]
theorem isNamedByRoot_iff {s : BranchState P N} {i : N} :
    IsNamedByRoot s i ↔ ∃ j : N, HybridFormula.nom j ∈ trueSet s i := Iff.rfl

private theorem occursIn_of_isQuasiSubformula {j : N} {φ ψ : HybridFormula P N}
    (hq : HybridFormula.IsQuasiSubformula φ ψ) (hocc : HybridFormula.OccursIn j φ) :
    HybridFormula.OccursIn j ψ := by
  rw [HybridFormula.isQuasiSubformula_def] at hq
  rcases hq with hsub | ⟨χ, rfl, hsub⟩
  · exact HybridFormula.OccursIn.of_isSubformula hsub hocc
  · rw [HybridFormula.occursIn_neg] at hocc
    exact HybridFormula.OccursIn.of_isSubformula hsub hocc

/-- On any reachable, open, `IB`-saturated state `s`, no reflexive world of `branchModel hinv` is
named by the root formula. -/
theorem not_isNamedByRoot_of_refl {s : BranchState P N} (hinv : ReachableInv s)
    (hopen : IsOpenState s) (hsat : IsSaturatedIB s) {u : UrfatherWorld s}
    (hu : (u, u) ∈ (branchModel hinv).R) : ¬ IsNamedByRoot s u.1 := by
  intro hnamed
  rw [isNamedByRoot_iff] at hnamed
  obtain ⟨l, hl_true⟩ := hnamed
  obtain ⟨j, k, hj_dom, hk_dom, ⟨b, hd_jk⟩, hdir⟩ := (mem_branchModel_R_iff hinv).mp hu
  have hju : identityUrfather s j = u.1 := by
    rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact h2
  have hku : identityUrfather s k = u.1 := by
    rcases hdir with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact h1
  have htwin_uj : IsTwin s u.1 j := isTwin_of_identityUrfather_eq hj_dom hju
  have htwin_uk : IsTwin s u.1 k := isTwin_of_identityUrfather_eq hk_dom hku
  have hj_l : ⟨j, .nom l, false⟩ ∈ s.items :=
    (hinv.mem_trueSet_iff_false.mp ((isTwin_iff.mp htwin_uj) ▸ hl_true)).1
  have hk_l : ⟨k, .nom l, false⟩ ∈ s.items :=
    (hinv.mem_trueSet_iff_false.mp ((isTwin_iff.mp htwin_uk) ▸ hl_true)).1
  have hsat' := hsat
  rw [isSaturatedIB_def] at hsat'
  obtain ⟨hcom, href, hirest, _, _⟩ := hsat'
  rw [isSaturatedCommon_def] at hcom
  obtain ⟨_, _, _, hndia, _, _, hid⟩ := hcom
  have hj_irest : ⟨j, (HybridFormula.nom j).dia.neg, false⟩ ∈ s.items := hirest j hj_dom.1
  have hj_ref : ⟨j, .nom j, false⟩ ∈ s.items := href j hj_dom.1
  have hk_nj : ⟨k, (HybridFormula.nom j).neg, false⟩ ∈ s.items :=
    hndia j k (.nom j) false b hj_irest hd_jk
  have hl_j : ⟨l, .nom j, false⟩ ∈ s.items := hid j l (.nom j) false hj_ref hj_l
  have hl_nj : ⟨l, (HybridFormula.nom j).neg, false⟩ ∈ s.items :=
    hid k l (HybridFormula.nom j).neg false hk_nj hk_l
  exact isOpenState_iff.mp hopen (isClosedState_of_mem hl_j hl_nj)

/-- Duplicated copies `(u, false)` and `(u, true)` of any reflexive world `u` in
`bulldozeModel (branchModel hinv)` agree on all quasi-subformulas of `s.rootFormula`. -/
theorem bulldozeModel_refl_iff {s : BranchState P N} (hinv : ReachableInv s)
    (hopen : IsOpenState s) (hsat : IsSaturatedIB s) {u : UrfatherWorld s}
    (hu : (u, u) ∈ (branchModel hinv).R) (b₁ b₂ : Bool) {φ : HybridFormula P N}
    (hq : HybridFormula.IsQuasiSubformula φ s.rootFormula) :
    (bulldozeModel (branchModel hinv)).Satisfies (.refl u hu b₁) φ ↔
      (bulldozeModel (branchModel hinv)).Satisfies (.refl u hu b₂) φ := by
  have hnot_nom : ∀ (j : N) (b : Bool),
      HybridFormula.IsQuasiSubformula (.nom j) s.rootFormula →
      ¬ (bulldozeModel (branchModel hinv)).Satisfies (.refl u hu b) (.nom j) := by
    intro j b hqj hsat_j
    rw [HybridModel.satisfies_nom, bulldozeModel_nom] at hsat_j
    have hj_eq : u = (branchModel hinv).nom j := by
      simpa using congrArg bulldozeAlpha hsat_j
    have hj_dom : inUrfatherDom s j := inUrfatherDom_of_root hinv
      (Or.inr (occursIn_of_isQuasiSubformula hqj (HybridFormula.occursIn_nom j j |>.mpr rfl)))
    have hnom_eq : u.1 = identityUrfather s j := by
      have h1 := congrArg Subtype.val hj_eq
      rwa [branchModel_nom_of_inUrfatherDom hinv hj_dom] at h1
    have hsat' := hsat
    rw [isSaturatedIB_def] at hsat'
    have hj_ref : ⟨j, .nom j, false⟩ ∈ s.items := hsat'.2.1 j hj_dom.1
    have hu_j : ⟨u.1, .nom j, false⟩ ∈ s.items :=
      hnom_eq ▸ mem_items_identityUrfather_of_quasiSubformula hinv hj_dom hqj hj_ref
    have hnamed : IsNamedByRoot s u.1 :=
      isNamedByRoot_iff.mpr ⟨j, mem_trueSet_iff.mpr ⟨⟨false, hu_j⟩, hqj⟩⟩
    exact not_isNamedByRoot_of_refl hinv hopen hsat hu hnamed
  have hfwd : ∀ (c₁ c₂ : Bool) {ψ : HybridFormula P N},
      HybridFormula.IsQuasiSubformula ψ s.rootFormula →
      (bulldozeModel (branchModel hinv)).Satisfies (.refl u hu c₁) ψ →
      (bulldozeModel (branchModel hinv)).Satisfies (.refl u hu c₂) ψ := by
    intro c₁ c₂ ψ hqψ
    induction ψ generalizing c₁ c₂ with
    | var p =>
      simp only [HybridModel.satisfies_var, mem_bulldozeModel_val_iff, bulldozeAlpha_refl]
      exact id
    | nom j =>
      intro hs
      exact absurd hs (hnot_nom j c₁ hqψ)
    | neg χ ih =>
      simp only [HybridModel.satisfies_neg]
      intro hnot hsat_c₂
      exact hnot (ih c₂ c₁ hqψ.of_neg hsat_c₂)
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [HybridModel.satisfies_and]
      exact fun ⟨h₁, h₂⟩ ↦ ⟨ih₁ c₁ c₂ hqψ.and_left h₁, ih₂ c₁ c₂ hqψ.and_right h₂⟩
    | dia θ ih =>
      intro hdia
      rw [HybridModel.satisfies_dia] at hdia ⊢
      obtain ⟨w, hrw, hw⟩ := hdia
      rw [bulldozeModel_R, mem_bulldozeRel_iff, bulldozeAlpha_refl] at hrw
      by_cases hc : c₁ = c₂
      · subst hc
        exact ⟨w, (bulldozeModel_R _ ▸ mem_bulldozeRel_iff.mpr hrw), hw⟩
      · by_cases hw_eq : w = .refl u hu c₂
        · subst hw_eq
          refine ⟨.refl u hu c₁, bulldozeModel_R _ ▸ mem_bulldozeRel_iff.mpr ?_, ?_⟩
          · refine ⟨?_, by simp [hu]⟩
            intro heq
            exact hc (BulldozeWorld.refl.inj heq).2.symm
          · exact ih c₂ c₁ hqψ.of_dia hw
        · refine ⟨w, bulldozeModel_R _ ▸ mem_bulldozeRel_iff.mpr ?_, hw⟩
          exact ⟨fun heq ↦ hw_eq heq.symm, hrw.2⟩
    | «at» j θ _ =>
      simp only [HybridModel.satisfies_at]
      exact id
  exact ⟨hfwd b₁ b₂ hq, hfwd b₂ b₁ hq⟩

/-- **Bulldozing lemma**: satisfaction of every quasi-subformula `φ` of `s.rootFormula` at an
identity urfather `u` in `branchModel hinv` coincides with satisfaction at `toBulldoze u` in
`bulldozeModel (branchModel hinv)`. -/
theorem bulldozeModel_satisfies_iff {s : BranchState P N} (hinv : ReachableInv s)
    (hopen : IsOpenState s) (hsat : IsSaturatedIB s) {u : UrfatherWorld s}
    {φ : HybridFormula P N} (hq : HybridFormula.IsQuasiSubformula φ s.rootFormula) :
    (branchModel hinv).Satisfies u φ ↔
      (bulldozeModel (branchModel hinv)).Satisfies (toBulldoze u) φ := by
  induction φ generalizing u with
  | var p =>
    simp only [HybridModel.satisfies_var, mem_bulldozeModel_val_iff, bulldozeAlpha_toBulldoze]
  | nom j =>
    simp only [HybridModel.satisfies_nom, bulldozeModel_nom]
    exact toBulldoze_injective.eq_iff.symm
  | neg χ ih =>
    simp only [HybridModel.satisfies_neg]
    exact not_congr (ih hq.of_neg)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [HybridModel.satisfies_and]
    exact and_congr (ih₁ hq.and_left) (ih₂ hq.and_right)
  | dia ψ ih =>
    simp only [HybridModel.satisfies_dia, bulldozeModel_R, mem_bulldozeRel_iff,
      bulldozeAlpha_toBulldoze]
    constructor
    · rintro ⟨v, huv, hv⟩
      by_cases hvu : v = u
      · subst hvu
        refine ⟨.refl v huv true, ⟨?_, huv⟩, ?_⟩
        · rw [toBulldoze_of_mem_refl huv]
          intro heq
          cases (BulldozeWorld.refl.inj heq).2
        · refine (bulldozeModel_refl_iff hinv hopen hsat huv false true hq.of_dia).mp ?_
          simpa [toBulldoze_of_mem_refl huv] using (ih hq.of_dia).mp hv
      · refine ⟨toBulldoze v, ⟨?_, by simpa using huv⟩, (ih hq.of_dia).mp hv⟩
        intro heq
        exact hvu (toBulldoze_injective heq).symm
    · rintro ⟨w, ⟨_, hruw⟩, hw⟩
      let v : UrfatherWorld s := bulldozeAlpha w
      have hw_sat : (bulldozeModel (branchModel hinv)).Satisfies (toBulldoze v) ψ := by
        cases w with
        | irrefl x hx =>
          change (bulldozeModel (branchModel hinv)).Satisfies (toBulldoze x) ψ
          rwa [toBulldoze_of_not_mem_refl hx]
        | refl x hx b =>
          change (bulldozeModel (branchModel hinv)).Satisfies (toBulldoze x) ψ
          rw [toBulldoze_of_mem_refl hx]
          exact (bulldozeModel_refl_iff hinv hopen hsat hx false b hq.of_dia).mpr hw
      exact ⟨v, hruw, (ih hq.of_dia).mpr hw_sat⟩
  | «at» j ψ ih =>
    simp only [HybridModel.satisfies_at, bulldozeModel_nom]
    exact ih hq.of_at

end BulldozingPreservation

section CompletenessAndFMP

variable {P : Type u} {N : Type v}

private theorem exists_finite_orthomodel_of_not_isProvableIB [Infinite N]
    [DecidableEq P] [DecidableEq N] {φ : HybridFormula P N} (hnot : ¬ IsProvableIB φ) :
    ∃ (W : Type v) (_ : Nonempty W) (_ : Finite W) (M : HybridModel P N W) (w : W),
      IsOrthomodel M ∧ Nat.card W ≤ 2 * 2 ^ φ.neg.quasiSubformulas.card ∧ ¬ M.Satisfies w φ := by
  obtain ⟨i₀, hnotocc⟩ := HybridFormula.exists_fresh_nominal_formula φ.neg
  let T : Tableau P N IBStep := greedyTableau IBStep i₀ φ.neg hnotocc
  have hnot_closed : ¬ T.IsClosed := fun hcl ↦
    hnot (by rw [isProvableIB_def]; exact ⟨i₀, T, rfl, rfl, hcl⟩)
  rw [Tableau.isClosed_def] at hnot_closed
  push Not at hnot_closed
  obtain ⟨Θ, hopen_Θ⟩ := hnot_closed
  obtain ⟨_, s, _, hs, _, _, _, _, _, hclosed_iff, hhalt⟩ :=
    Θ.exists_terminal_of_finite (hasTermination_IB T Θ)
  have hopen_s : IsOpenState s := isOpenState_iff.mpr fun hcl ↦ hopen_Θ (hclosed_iff.mpr hcl)
  have hsat_s : IsSaturatedIB s :=
    (isSaturatedIB_iff_no_step s).mpr (hhalt.resolve_left (isOpenState_iff.mp hopen_s))
  have hinv : ReachableInv s := T.reachableInv_ib hs
  obtain ⟨_, _, _, _, _, hrf, _, _, _⟩ := T.prefix_spec List.nil_prefix hs
  let M₀ := branchModel hinv
  let MB := bulldozeModel M₀
  have hsat_root : M₀.Satisfies (rootUrfather hinv) s.rootFormula :=
    branchModel_satisfies_rootFormula hinv hopen_s hsat_s
  have hsat_bulldoze : MB.Satisfies (toBulldoze (rootUrfather hinv)) s.rootFormula :=
    (bulldozeModel_satisfies_iff hinv hopen_s hsat_s
      (HybridFormula.isSubformula_self s.rootFormula).isQuasiSubformula).mp hsat_root
  have hrf_T : T.rootFormula = φ.neg := rfl
  rw [hrf, hrf_T, HybridModel.satisfies_neg] at hsat_bulldoze
  let injPair : BulldozeWorld (UrfatherWorld s) M₀.R → UrfatherWorld s × Bool := fun x ↦
    match x with
    | .irrefl u _ => (u, false)
    | .refl u _ b => (u, b)
  have hinj : Function.Injective injPair := by
    intro x y heq
    cases x with
    | irrefl u₁ hu₁ =>
      cases y with
      | irrefl u₂ hu₂ =>
        obtain ⟨rfl, _⟩ := Prod.mk.inj heq
        rfl
      | refl u₂ hu₂ _ =>
        obtain ⟨rfl, _⟩ := Prod.mk.inj heq
        exact absurd hu₂ hu₁
    | refl u₁ hu₁ b₁ =>
      cases y with
      | irrefl u₂ hu₂ =>
        obtain ⟨rfl, _⟩ := Prod.mk.inj heq
        exact absurd hu₁ hu₂
      | refl u₂ hu₂ b₂ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rfl
  have hcard_urfather : Nat.card (UrfatherWorld s) ≤ 2 ^ φ.neg.quasiSubformulas.card := by
    simpa [hrf, hrf_T] using natCard_urfatherWorld_le s
  have hcard_bool : Nat.card Bool = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  have hcard_bulldoze :
      Nat.card (BulldozeWorld (UrfatherWorld s) M₀.R) ≤ 2 * 2 ^ φ.neg.quasiSubformulas.card := by
    calc
      Nat.card (BulldozeWorld (UrfatherWorld s) M₀.R)
        ≤ Nat.card (UrfatherWorld s × Bool) := Nat.card_le_card_of_injective injPair hinj
      _ = Nat.card (UrfatherWorld s) * Nat.card Bool := Nat.card_prod _ _
      _ = Nat.card (UrfatherWorld s) * 2 := by rw [hcard_bool]
      _ ≤ 2 ^ φ.neg.quasiSubformulas.card * 2 := Nat.mul_le_mul_right 2 hcard_urfather
      _ = 2 * 2 ^ φ.neg.quasiSubformulas.card := Nat.mul_comm _ _
  exact ⟨BulldozeWorld (UrfatherWorld s) M₀.R, ⟨toBulldoze (rootUrfather hinv)⟩,
    inferInstance, MB, toBulldoze (rootUrfather hinv),
    bulldozeModel_isOrthomodel (branchModel_isSymm hinv), hcard_bulldoze, hsat_bulldoze⟩

/-- **Completeness of $\mathbf{TAB}_{\mathbf{IB}}$ ($\mathbf{IB(@)}$)**: every hybrid formula
valid across all orthomodels in `Type w` is provable in $\mathbf{TAB}_{\mathbf{IB}}$. -/
theorem completeness_IB [Infinite N] {φ : HybridFormula P N}
    (hval : IsOrthoValid.{u, v, w} φ) : IsProvableIB φ := by
  classical
  by_contra hnot
  obtain ⟨W, _, _, M, w, hortho, _, hfalse⟩ :=
    exists_finite_orthomodel_of_not_isProvableIB hnot
  exact (not_isOrthoValid_of_finite_countermodel.{u, v, w} M hortho hfalse) hval

/-- **Soundness and Completeness of $\mathbf{TAB}_{\mathbf{IB}}$ ($\mathbf{IB(@)}$)**:
orthomodel validity coincides with provability in $\mathbf{TAB}_{\mathbf{IB}}$. -/
theorem isOrthoValid_iff_isProvableIB [Infinite N] (φ : HybridFormula P N) :
    IsOrthoValid.{u, v, w} φ ↔ IsProvableIB φ :=
  ⟨completeness_IB, soundness_IB⟩

/-- **Graph Completeness & Soundness of $\mathbf{TAB}_{\mathbf{IB}}$**: validity across all
undirected graphs (`SimpleGraph`) coincides with provability in $\mathbf{TAB}_{\mathbf{IB}}$. -/
theorem isSimpleGraphValid_iff_isProvableIB [Infinite N] (φ : HybridFormula P N) :
    IsSimpleGraphValid.{u, v, w} φ ↔ IsProvableIB φ :=
  (isOrthoValid_iff_isSimpleGraphValid φ).symm.trans (isOrthoValid_iff_isProvableIB φ)

/-- **Bounded Finite Orthomodel Property for $\mathbf{IB(@)}$**: any formula falsifiable on
some orthomodel is falsifiable on a finite orthomodel in `Type v` of size at most
$2 \cdot 2^{|\mathrm{QSub}(\neg \varphi)|}$. -/
theorem finite_model_property_IB [Infinite N] [DecidableEq P] [DecidableEq N]
    {φ : HybridFormula P N} (hnot : ¬ IsOrthoValid.{u, v, w} φ) :
    ∃ (W : Type v) (_ : Nonempty W) (_ : Finite W) (M : HybridModel P N W) (w : W),
      IsOrthomodel M ∧ Nat.card W ≤ 2 * 2 ^ φ.neg.quasiSubformulas.card ∧
        ¬ M.Satisfies w φ :=
  exists_finite_orthomodel_of_not_isProvableIB fun hp ↦ hnot (soundness_IB hp)

end CompletenessAndFMP

end Papers.arxiv_2405_09162
