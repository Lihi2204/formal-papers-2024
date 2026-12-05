module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Giang Trinh, Belaid Benhamou, "Static
   Analysis of Logic Programs via Boolean Networks", arXiv:2407.09015,
   https://arxiv.org/abs/2407.09015. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09015.CyclesAndStableModels

/-!
# Fixpoint Semantics, Negative Cycles, and Locally Stratified Logic Programs

This module formalizes the Dung–Kanchanasut fixpoint semantics and the negative-cycle and
local-stratification results of Section 3.2 of `arXiv:2407.09015` ("Static Analysis of Logic
Programs via Boolean Networks" by Van-Giang Trinh and Belaid Benhamou):

* The Dung–Kanchanasut quasi-interpretation operator `quasiStep` (`T_P`), its iterates `lfpIter`,
  and the resulting finite negative logic program `lfpProgram` (`P' = lfp(P)`).
* **Dung–Kanchanasut (1989), Theorem 4** (`stableModels_eq_lfpProgram_supportedModels`,
  `stableModels_eq_lfpProgram_stableModels`): `sm(P) = supp(P') = sm(P')`.
* **Fages (1994), Lemma 5.3** (`exists_neg_walk_of_lfpProgram_neg_adj`, `fages_lemma_5_3`):
  every negative arc (and every negative path) in `dg(P')` lifts to a negative walk in `dg(P)`.
* **Lemma `lemma:fixpoint-neg`** (`lemma_fixpoint_neg`): if `dg(P)` has no negative cycle, then
  `dg(P')` has no negative cycle.
* **Theorem `theorem:neg-model-existence`** (`theorem_neg_model_existence`): if `dg(P)` has no
  negative cycle, then `P` has at least one stable model.
* **Theorem `theorem:locally-stratified-lp`** (`theorem_locally_stratified_lp`): if `P` is locally
  stratified (`¬dg(P).HasNegArcCycle`), then `P` has a unique stable model.
-/

public section

namespace Papers.arxiv_2407_09015

namespace LogicProgram

variable {α : Type*}

/-! ### Dung–Kanchanasut quasi-interpretation operator and least fixpoint -/

/-- One step of the Dung–Kanchanasut transformation `T_P` on sets of negative rules
(quasi-interpretations): for each rule `r ∈ P` and each choice of negative rules `f q ∈ Q` with
head `q` for every `q ∈ b⁺(r)`, form the negative rule with head `h(r)` and negative body
`b⁻(r) ∪ ⋃_{q ∈ b⁺(r)} b⁻(f q)`. -/
def quasiStep [DecidableEq α] (P : LogicProgram α) (Q : Set (Rule α)) : Set (Rule α) :=
  {r' | ∃ r ∈ P.rules, ∃ f : {q // q ∈ r.posBody} → Rule α,
    (∀ q, f q ∈ Q ∧ (f q).head = q.1 ∧ (f q).posBody = ∅) ∧
    r' = ⟨r.head, ∅, r.negBody ∪ r.posBody.attach.biUnion (fun q ↦ (f q).negBody)⟩}

theorem mem_quasiStep_iff [DecidableEq α] {P : LogicProgram α} {Q : Set (Rule α)} {r' : Rule α} :
    r' ∈ P.quasiStep Q ↔
      ∃ r ∈ P.rules, ∃ f : {q // q ∈ r.posBody} → Rule α,
        (∀ q, f q ∈ Q ∧ (f q).head = q.1 ∧ (f q).posBody = ∅) ∧
        r' = ⟨r.head, ∅, r.negBody ∪ r.posBody.attach.biUnion (fun q ↦ (f q).negBody)⟩ :=
  Iff.rfl

theorem quasiStep_mono [DecidableEq α] (P : LogicProgram α) {Q₁ Q₂ : Set (Rule α)}
    (h : Q₁ ⊆ Q₂) : P.quasiStep Q₁ ⊆ P.quasiStep Q₂ := by
  rintro r' ⟨r, hr, f, hf, rfl⟩
  exact ⟨r, hr, f, fun q ↦ ⟨h (hf q).1, (hf q).2.1, (hf q).2.2⟩, rfl⟩

/-- The `i`-th iterate `lfp_i = T_P^i(∅)` of the Dung–Kanchanasut operator. -/
def lfpIter [DecidableEq α] (P : LogicProgram α) : ℕ → Set (Rule α)
  | 0 => ∅
  | i + 1 => P.quasiStep (P.lfpIter i)

@[simp] theorem lfpIter_zero [DecidableEq α] (P : LogicProgram α) :
    P.lfpIter 0 = ∅ := by rfl

@[simp] theorem lfpIter_succ [DecidableEq α] (P : LogicProgram α) (i : ℕ) :
    P.lfpIter (i + 1) = P.quasiStep (P.lfpIter i) := by rfl

theorem lfpIter_mono_step [DecidableEq α] (P : LogicProgram α) (i : ℕ) :
    P.lfpIter i ⊆ P.lfpIter (i + 1) := by
  induction i with
  | zero => exact Set.empty_subset _
  | succ i ih => exact P.quasiStep_mono ih

theorem lfpIter_mono [DecidableEq α] (P : LogicProgram α) {i j : ℕ} (hij : i ≤ j) :
    P.lfpIter i ⊆ P.lfpIter j := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | @step k _ ih => exact ih.trans (P.lfpIter_mono_step k)

theorem lfpIter_posBody_empty [DecidableEq α] (P : LogicProgram α) :
    ∀ {i : ℕ} {r' : Rule α}, r' ∈ P.lfpIter i → r'.posBody = ∅
  | 0, _, h => False.elim h
  | _ + 1, _, ⟨_, _, _, _, rfl⟩ => rfl

theorem lfpIter_head_and_negBody_subset [DecidableEq α] (P : LogicProgram α) :
    ∀ {i : ℕ} {r' : Rule α}, r' ∈ P.lfpIter i →
      r'.head ∈ P.atoms ∧ r'.negBody ⊆ P.atoms
  | 0, _, h => False.elim h
  | i + 1, _, ⟨r, hr, f, hf, rfl⟩ => by
    dsimp only
    refine ⟨P.head_mem_atoms hr, ?_⟩
    rw [Finset.union_subset_iff]
    refine ⟨P.negBody_subset_atoms hr, ?_⟩
    rw [Finset.biUnion_subset]
    intro q _
    exact (P.lfpIter_head_and_negBody_subset (hf q).1).2

/-- The rule set `lfp(P) = ⋃_{i ≥ 1} lfp_i` of the Dung–Kanchanasut least fixpoint of `P`.
Since `lfp_0 = ∅`, this equals `⋃ i : ℕ, lfp_i`. -/
def lfpRuleSet [DecidableEq α] (P : LogicProgram α) : Set (Rule α) :=
  ⋃ i : ℕ, P.lfpIter i

theorem mem_lfpRuleSet_iff [DecidableEq α] {P : LogicProgram α} {r' : Rule α} :
    r' ∈ P.lfpRuleSet ↔ ∃ i : ℕ, r' ∈ P.lfpIter i :=
  Set.mem_iUnion

theorem mem_lfpRuleSet_iff_pos [DecidableEq α] {P : LogicProgram α} {r' : Rule α} :
    r' ∈ P.lfpRuleSet ↔ ∃ i ≥ 1, r' ∈ P.lfpIter i := by
  rw [mem_lfpRuleSet_iff]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero => exact False.elim hi
    | succ k => exact ⟨k + 1, Nat.succ_pos k, hi⟩
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi⟩

theorem lfpRuleSet_isFixpoint [DecidableEq α] (P : LogicProgram α) :
    P.quasiStep P.lfpRuleSet = P.lfpRuleSet := by
  ext r'
  constructor
  · rintro ⟨r, hr, f, hf, rfl⟩
    have hidx : ∀ q : {q // q ∈ r.posBody}, ∃ k : ℕ, f q ∈ P.lfpIter k := fun q ↦
      (mem_lfpRuleSet_iff.mp (hf q).1)
    choose idx hidx using hidx
    let K : ℕ := r.posBody.attach.sup idx
    refine mem_lfpRuleSet_iff.mpr ⟨K + 1, r, hr, f, ?_, rfl⟩
    intro q
    have hle : idx q ≤ K := Finset.le_sup (Finset.mem_attach _ q)
    exact ⟨P.lfpIter_mono hle (hidx q), (hf q).2.1, (hf q).2.2⟩
  · intro hr'
    obtain ⟨i, hi⟩ := mem_lfpRuleSet_iff.mp hr'
    cases i with
    | zero => exact False.elim hi
    | succ k =>
      exact P.quasiStep_mono (fun _ hx ↦ mem_lfpRuleSet_iff.mpr ⟨k, hx⟩) hi

theorem lfpRuleSet_least [DecidableEq α] (P : LogicProgram α) {Q : Set (Rule α)}
    (hQ : P.quasiStep Q ⊆ Q) : P.lfpRuleSet ⊆ Q := by
  have hiter : ∀ i : ℕ, P.lfpIter i ⊆ Q := by
    intro i
    induction i with
    | zero => exact Set.empty_subset _
    | succ k ih => exact (P.quasiStep_mono ih).trans hQ
  intro r' hr'
  obtain ⟨i, hi⟩ := mem_lfpRuleSet_iff.mp hr'
  exact hiter i hi

theorem lfpRuleSet_finite [DecidableEq α] (P : LogicProgram α) : P.lfpRuleSet.Finite := by
  let U : Finset (Rule α) :=
    P.atoms.biUnion (fun h ↦ P.atoms.powerset.image (fun nb ↦ ⟨h, ∅, nb⟩))
  refine U.finite_toSet.subset ?_
  intro r' hr'
  obtain ⟨i, hi⟩ := mem_lfpRuleSet_iff.mp hr'
  have hpos : r'.posBody = ∅ := P.lfpIter_posBody_empty hi
  have ⟨hhead, hneg⟩ := P.lfpIter_head_and_negBody_subset hi
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨r'.head, hhead, Finset.mem_image.mpr ⟨r'.negBody, Finset.mem_powerset.mpr hneg, ?_⟩⟩
  cases r'
  simp_all

/-- The Dung–Kanchanasut least fixpoint `P' = lfp(P)` as a finite logic program. -/
noncomputable def lfpProgram [DecidableEq α] (P : LogicProgram α) : LogicProgram α where
  rules := P.lfpRuleSet_finite.toFinset

theorem mem_lfpProgram_rules_iff [DecidableEq α] {P : LogicProgram α} {r' : Rule α} :
    r' ∈ P.lfpProgram.rules ↔ r' ∈ P.lfpRuleSet :=
  Set.Finite.mem_toFinset _

theorem lfpProgram_posBody_empty [DecidableEq α] (P : LogicProgram α) {r' : Rule α}
    (hr' : r' ∈ P.lfpProgram.rules) : r'.posBody = ∅ := by
  obtain ⟨_, hi⟩ := mem_lfpRuleSet_iff.mp (mem_lfpProgram_rules_iff.mp hr')
  exact P.lfpIter_posBody_empty hi

theorem lfpProgram_atoms_subset [DecidableEq α] (P : LogicProgram α) :
    P.lfpProgram.atoms ⊆ P.atoms := by
  intro a ha
  obtain ⟨r', hr', ha'⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨_, hi⟩ := mem_lfpRuleSet_iff.mp (mem_lfpProgram_rules_iff.mp hr')
  have hpos : r'.posBody = ∅ := P.lfpIter_posBody_empty hi
  have ⟨hhead, hneg⟩ := P.lfpIter_head_and_negBody_subset hi
  rw [Rule.mem_atoms, hpos] at ha'
  simp only [Finset.notMem_empty, false_or] at ha'
  rcases ha' with rfl | hmem
  · exact hhead
  · exact hneg hmem

theorem lfpProgram_depGraph_pos_bot [DecidableEq α] (P : LogicProgram α)
    (u v : P.lfpProgram.Atom) : ¬P.lfpProgram.depGraph.Adj u v .pos := by
  rw [SignedDigraph.adj_pos, depGraph_pos_adj]
  rintro ⟨r', hr', _, hu⟩
  rw [P.lfpProgram_posBody_empty hr'] at hu
  exact Finset.notMem_empty _ hu

theorem lfpProgram_not_posHasCycle [DecidableEq α] (P : LogicProgram α) :
    ¬P.lfpProgram.depGraph.PosHasCycle := by
  rw [SignedDigraph.posHasCycle_iff, SignedDigraph.hasCycle_iff]
  rintro ⟨u, w, hw⟩
  cases w with
  | nil => exact Nat.lt_irrefl 0 (SignedDigraph.SignedWalk.isSimpleCycle_iff.mp hw).1
  | @cons _ v _ s h _ =>
    cases s with
    | pos =>
      have hpos : P.lfpProgram.depGraph.Adj u v .pos := h
      exact P.lfpProgram_depGraph_pos_bot u v hpos
    | neg => exact h

/-! ### Dung–Kanchanasut (1989), Theorem 4: `sm(P) = supp(P') = sm(P')` -/

/-- Exact iterative correspondence between `(P^I)` immediate consequence and `lfp_i(P)`. -/
private theorem mem_reduct_iter_iff_exists_lfpIter [DecidableEq α] (P : LogicProgram α)
    (I : Finset α) :
    ∀ (i : ℕ) (p : α),
      p ∈ ((P.reduct I).posImmediateConseq)^[i] ∅ ↔
        ∃ r' ∈ P.lfpIter i, r'.head = p ∧ Disjoint r'.negBody I
  | 0, p => by simp
  | i + 1, p => by
    rw [Function.iterate_succ_apply', mem_posImmediateConseq, lfpIter_succ]
    constructor
    · rintro ⟨r₀, hr₀, hr₀head, hbody⟩
      obtain ⟨r, hr, hdisj, rfl⟩ := mem_reduct_rules.mp hr₀
      have hsub : ∀ q : {q // q ∈ r.posBody},
          ∃ r_q ∈ P.lfpIter i, r_q.head = q.1 ∧ Disjoint r_q.negBody I := by
        intro q
        exact (mem_reduct_iter_iff_exists_lfpIter P I i q.1).mp (hbody q.2)
      choose f hf using hsub
      refine ⟨⟨r.head, ∅, r.negBody ∪ r.posBody.attach.biUnion (fun q ↦ (f q).negBody)⟩,
        ⟨r, hr, f, fun q ↦ ⟨(hf q).1, (hf q).2.1, P.lfpIter_posBody_empty (hf q).1⟩, rfl⟩,
        hr₀head, ?_⟩
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_left]
      exact ⟨hdisj, fun q _ ↦ (hf q).2.2⟩
    · rintro ⟨r', ⟨r, hr, f, hf, rfl⟩, hrhead, hdisj⟩
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_left] at hdisj
      refine ⟨⟨r.head, r.posBody, ∅⟩,
        mem_reduct_rules.mpr ⟨r, hr, hdisj.1, rfl⟩, hrhead, ?_⟩
      intro q hq
      have hq' := hdisj.2 ⟨q, hq⟩ (Finset.mem_attach _ ⟨q, hq⟩)
      exact (mem_reduct_iter_iff_exists_lfpIter P I i q).mpr
        ⟨f ⟨q, hq⟩, (hf ⟨q, hq⟩).1, (hf ⟨q, hq⟩).2.1, hq'⟩

theorem mem_reduct_leastModel_iff_exists_lfpProgram [DecidableEq α] (P : LogicProgram α)
    (I : Finset α) (p : α) :
    p ∈ (P.reduct I).leastModel ↔
      ∃ r' ∈ P.lfpProgram.rules, r'.head = p ∧ Disjoint r'.negBody I := by
  rw [mem_leastModel_iff, mem_leastModelSet_iff_exists_iter]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨r', hr', hrhead, hdisj⟩ := (mem_reduct_iter_iff_exists_lfpIter P I i p).mp hi
    exact ⟨r', mem_lfpProgram_rules_iff.mpr (mem_lfpRuleSet_iff.mpr ⟨i, hr'⟩), hrhead, hdisj⟩
  · rintro ⟨r', hr', hrhead, hdisj⟩
    obtain ⟨i, hi⟩ := mem_lfpRuleSet_iff.mp (mem_lfpProgram_rules_iff.mp hr')
    exact ⟨i, (mem_reduct_iter_iff_exists_lfpIter P I i p).mpr ⟨r', hi, hrhead, hdisj⟩⟩

/-- **Dung and Kanchanasut (1989), Theorem 4** (pointwise form): an interpretation `I` is a
stable model of `P` iff it is a supported model of the least fixpoint `P' = lfp(P)`. -/
theorem isStableModel_iff_lfpProgram_isSupportedModel [DecidableEq α] (P : LogicProgram α)
    (I : Finset α) :
    P.IsStableModel I ↔ P.lfpProgram.IsSupportedModel I := by
  rw [isStableModel_iff, isSupportedModel_iff, isHerbrandModel_iff]
  constructor
  · rintro ⟨_, hIeq⟩
    have hsub : I ⊆ P.lfpProgram.atoms := by
      intro a ha
      rw [hIeq, mem_reduct_leastModel_iff_exists_lfpProgram] at ha
      obtain ⟨r', hr', rfl, _⟩ := ha
      exact P.lfpProgram.head_mem_atoms hr'
    refine ⟨⟨hsub, ?_⟩, ?_⟩
    · intro r' hr' _ hneg
      rw [hIeq, mem_reduct_leastModel_iff_exists_lfpProgram]
      exact ⟨r', hr', rfl, hneg⟩
    · intro a ha
      rw [hIeq, mem_reduct_leastModel_iff_exists_lfpProgram] at ha
      obtain ⟨r', hr', hrhead, hneg⟩ := ha
      exact ⟨r', hr', hrhead, by rw [P.lfpProgram_posBody_empty hr']; exact Finset.empty_subset _,
        hneg⟩
  · rintro ⟨⟨hsub, hmod⟩, hsup⟩
    refine ⟨hsub.trans P.lfpProgram_atoms_subset, ?_⟩
    ext a
    rw [mem_reduct_leastModel_iff_exists_lfpProgram]
    constructor
    · intro ha
      obtain ⟨r', hr', hrhead, _, hneg⟩ := hsup a ha
      exact ⟨r', hr', hrhead, hneg⟩
    · rintro ⟨r', hr', rfl, hneg⟩
      exact hmod r' hr' (by rw [P.lfpProgram_posBody_empty hr']; exact Finset.empty_subset _) hneg

/-- **Dung and Kanchanasut (1989), Theorem 4**: `sm(P) = supp(P')`. -/
theorem stableModels_eq_lfpProgram_supportedModels [DecidableEq α] (P : LogicProgram α) :
    P.stableModels = P.lfpProgram.supportedModels := by
  ext I
  rw [mem_stableModels, mem_supportedModels]
  exact P.isStableModel_iff_lfpProgram_isSupportedModel I

/-- **Dung and Kanchanasut (1989), Theorem 4** combined with Fages' theorem: `sm(P) = sm(P')`. -/
theorem stableModels_eq_lfpProgram_stableModels [DecidableEq α] (P : LogicProgram α) :
    P.stableModels = P.lfpProgram.stableModels := by
  rw [P.stableModels_eq_lfpProgram_supportedModels,
    P.lfpProgram.theorem_fages P.lfpProgram_not_posHasCycle]

/-! ### Fages (1994), Lemma 5.3, and walk lifting from `dg(P')` to `dg(P)` -/

/-- Canonical embedding of atoms of `P' = lfp(P)` into atoms of `P`. -/
def lfpLiftAtom [DecidableEq α] (P : LogicProgram α) (v : P.lfpProgram.Atom) : P.Atom :=
  ⟨v.1, P.lfpProgram_atoms_subset v.2⟩

private theorem exists_negCount_one_walk_of_lfpIter [DecidableEq α] (P : LogicProgram α) :
    ∀ (i : ℕ) {r' : Rule α}, r' ∈ P.lfpIter i →
      ∀ (u v : P.Atom), r'.head = v.1 → u.1 ∈ r'.negBody →
        ∃ w : P.depGraph.SignedWalk u v, w.negCount = 1
  | 0, _, h, _, _, _, _ => False.elim h
  | i + 1, _, ⟨r, hr, f, hf, rfl⟩, u, v, hrhead, hu => by
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and] at hu
    rcases hu with hu_neg | ⟨q, hu_q⟩
    · have hadj : P.depGraph.Adj u v .neg := by
        rw [SignedDigraph.adj_neg, depGraph_neg_adj]
        exact ⟨r, hr, hrhead, hu_neg⟩
      exact ⟨.cons hadj .nil, rfl⟩
    · let qAtom : P.Atom := ⟨q.1, P.posBody_subset_atoms hr q.2⟩
      obtain ⟨w₁, hw₁⟩ :=
        exists_negCount_one_walk_of_lfpIter P i (hf q).1 u qAtom (hf q).2.1 hu_q
      have hpos : P.depGraph.Adj qAtom v .pos := by
        rw [SignedDigraph.adj_pos, depGraph_pos_adj]
        exact ⟨r, hr, hrhead, q.2⟩
      refine ⟨w₁.append (.cons hpos .nil), ?_⟩
      simp [SignedDigraph.SignedWalk.negCount_append, hw₁]

/-- Every negative arc `(u, v)` in `dg(P')` lifts to a walk from `u` to `v` in `dg(P)` with
exactly one negative arc (hence negative sign and positive length). -/
theorem exists_neg_walk_of_lfpProgram_neg_adj [DecidableEq α] (P : LogicProgram α)
    {u v : P.lfpProgram.Atom} (h : P.lfpProgram.depGraph.Adj u v .neg) :
    ∃ w : P.depGraph.SignedWalk (P.lfpLiftAtom u) (P.lfpLiftAtom v), w.negCount = 1 := by
  rw [SignedDigraph.adj_neg, depGraph_neg_adj] at h
  obtain ⟨r', hr', hrhead, hu⟩ := h
  obtain ⟨i, hi⟩ := mem_lfpRuleSet_iff.mp (mem_lfpProgram_rules_iff.mp hr')
  exact exists_negCount_one_walk_of_lfpIter P i hi (P.lfpLiftAtom u) (P.lfpLiftAtom v) hrhead hu

/-- Every walk `w'` in `dg(P')` lifts to a walk `w` in `dg(P)` with the same sign and with
`w.negCount = w'.negCount = w'.length`. -/
theorem liftWalk_of_lfpProgram [DecidableEq α] (P : LogicProgram α)
    {u v : P.lfpProgram.Atom} (w' : P.lfpProgram.depGraph.SignedWalk u v) :
    ∃ w : P.depGraph.SignedWalk (P.lfpLiftAtom u) (P.lfpLiftAtom v),
      w.negCount = w'.length ∧ w'.negCount = w'.length ∧ w.sign = w'.sign := by
  induction w' with
  | nil => exact ⟨.nil, rfl, rfl, rfl⟩
  | @cons a b c s h rest ih =>
    cases s with
    | pos => exact (P.lfpProgram_depGraph_pos_bot a b h).elim
    | neg =>
      obtain ⟨w₁, hw₁⟩ := P.exists_neg_walk_of_lfpProgram_neg_adj h
      obtain ⟨w₂, hw₂_neg, hrest_neg, hw₂_sign⟩ := ih
      refine ⟨w₁.append w₂, ?_, ?_, ?_⟩
      · simp [SignedDigraph.SignedWalk.negCount_append, hw₁, hw₂_neg]
        omega
      · simp [hrest_neg]
      · have hw₁_sign : w₁.sign = .neg :=
          (SignedDigraph.SignedWalk.sign_eq_neg_iff_odd_negCount w₁).mpr
            (by rw [hw₁]; exact odd_one)
        simp [SignedDigraph.SignedWalk.sign_append, hw₁_sign, hw₂_sign]

/-- **Fages (1994), Lemma 5.3**: if vertex `a` has a negative walk to vertex `b` in `dg(P')`,
then `a` also has a negative walk to `b` in `dg(P)`. -/
theorem fages_lemma_5_3 [DecidableEq α] (P : LogicProgram α)
    {u v : P.lfpProgram.Atom} (w' : P.lfpProgram.depGraph.SignedWalk u v)
    (hneg : w'.sign = .neg) :
    ∃ w : P.depGraph.SignedWalk (P.lfpLiftAtom u) (P.lfpLiftAtom v), w.sign = .neg := by
  obtain ⟨w, _, _, hsign⟩ := P.liftWalk_of_lfpProgram w'
  exact ⟨w, hsign.trans hneg⟩

/-! ### Lemma `lemma:fixpoint-neg` and Theorem `theorem:neg-model-existence` -/

/-- **Lemma `lemma:fixpoint-neg`** (`arXiv:2407.09015`, Section 3.2):
If `dg(P)` has no negative cycle, then `dg(P')` (for the least fixpoint `P' = lfp(P)`) has no
negative cycle. -/
theorem lemma_fixpoint_neg [DecidableEq α] {P : LogicProgram α}
    (hnoNeg : ¬P.depGraph.HasNegCycle) :
    ¬P.lfpProgram.depGraph.HasNegCycle := by
  intro hneg'
  rw [SignedDigraph.hasNegCycle_iff] at hneg'
  obtain ⟨u, w', _, hw'sign⟩ := hneg'
  obtain ⟨w, hwsign⟩ := P.fages_lemma_5_3 w' hw'sign
  obtain ⟨x, c, hc, hcsign, _⟩ :=
    SignedDigraph.SignedWalk.exists_neg_simpleCycle_of_closed_walk w hwsign
  exact hnoNeg (SignedDigraph.hasNegCycle_iff.mpr ⟨x, c, hc, hcsign⟩)

/-- **Theorem `theorem:neg-model-existence`** (`arXiv:2407.09015`, Section 3.2):
If `dg(P)` has no negative cycle, then `P` has at least one stable model. -/
theorem theorem_neg_model_existence [DecidableEq α] {P : LogicProgram α}
    (hnoNeg : ¬P.depGraph.HasNegCycle) :
    P.stableModels.Nonempty := by
  have hnoNeg' : ¬P.lfpProgram.depGraph.HasNegCycle := P.lemma_fixpoint_neg hnoNeg
  have hnoNegIG : ¬P.lfpProgram.bnEncoding.influenceGraph.HasNegCycle := fun hneg ↦
    hnoNeg' (hneg.mono P.lfpProgram.theorem_ig_dg)
  obtain ⟨x, hx⟩ := BooleanNetwork.exists_fixedPoint_of_not_hasNegCycle hnoNegIG
  have hsupp : P.lfpProgram.IsSupportedModel (P.lfpProgram.stateToInterp x) :=
    (P.lfpProgram.isSupportedModel_stateToInterp_iff x).mpr
      ((BooleanNetwork.mem_fixedPoints _ _).mp hx)
  refine ⟨P.lfpProgram.stateToInterp x, ?_⟩
  rw [P.stableModels_eq_lfpProgram_supportedModels, mem_supportedModels]
  exact hsupp

/-! ### Locally stratified logic programs and Theorem `theorem:locally-stratified-lp` -/

/-- A logic program `P` is *locally stratified* (Gelfond–Lifschitz 1988; `arXiv:2407.09015`,
Section 3.2) if every cycle of `dg(P)` contains no negative arc. -/
def IsLocallyStratified [DecidableEq α] (P : LogicProgram α) : Prop :=
  ¬P.depGraph.HasNegArcCycle

theorem isLocallyStratified_iff [DecidableEq α] {P : LogicProgram α} :
    P.IsLocallyStratified ↔ ¬P.depGraph.HasNegArcCycle := Iff.rfl

/-- If `P` is locally stratified, then the dependence graph of its least fixpoint `P' = lfp(P)`
is acyclic. -/
theorem lfpProgram_not_hasCycle_of_isLocallyStratified [DecidableEq α] {P : LogicProgram α}
    (hloc : P.IsLocallyStratified) :
    ¬P.lfpProgram.depGraph.HasCycle := by
  intro hcyc
  rw [SignedDigraph.hasCycle_iff] at hcyc
  obtain ⟨u, w', hw'⟩ := hcyc
  obtain ⟨w, hw_neg, _, _⟩ := P.liftWalk_of_lfpProgram w'
  have hpos : 0 < w.negCount := by
    rw [hw_neg]
    exact (SignedDigraph.SignedWalk.isSimpleCycle_iff.mp hw').1
  obtain ⟨x, c, hc, hcneg, _⟩ :=
    SignedDigraph.SignedWalk.exists_negArc_simpleCycle_of_closed_walk w hpos
  exact hloc (SignedDigraph.hasNegArcCycle_iff.mpr ⟨x, c, hc, hcneg⟩)

/-- **Theorem `theorem:locally-stratified-lp`** (`arXiv:2407.09015`, Section 3.2):
If `P` is locally stratified, then `P` has a unique stable model. -/
theorem theorem_locally_stratified_lp [DecidableEq α] {P : LogicProgram α}
    (hloc : P.IsLocallyStratified) :
    ∃! I : Finset α, P.IsStableModel I := by
  have hacyc : ¬P.lfpProgram.depGraph.HasCycle :=
    P.lfpProgram_not_hasCycle_of_isLocallyStratified hloc
  obtain ⟨I, hI, huniq⟩ := P.lfpProgram.proposition_acyclic_program hacyc
  have hI_mem : I ∈ P.stableModels := by
    rw [P.stableModels_eq_lfpProgram_stableModels]
    exact mem_stableModels.mpr hI
  refine ⟨I, mem_stableModels.mp hI_mem, fun J hJ ↦ huniq J ?_⟩
  have hJ_mem : J ∈ P.lfpProgram.stableModels := by
    rw [← P.stableModels_eq_lfpProgram_stableModels]
    exact mem_stableModels.mpr hJ
  exact mem_stableModels.mp hJ_mem

end LogicProgram

end Papers.arxiv_2407_09015
