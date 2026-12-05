module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Michał Zawidzki,
   "Definite Descriptions and Hybrid Tense Logic", arXiv:2412.01484 (v1),
   https://arxiv.org/abs/2412.01484v1, DOI: https://doi.org/10.1007/s11229-023-04319-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01484.BiasedHelpers

/-!
# Fresh-Atom and Fresh-Nominal One-Premise Biased Tableau Steps

This module proves the interpolant preservation steps for all one-premise tableau rules introducing
a fresh free object variable (`ex`, `iota1O`) or fresh nominal (`future`, `past`, `atIotaT`,
`negIotaT`) of $\mathscr{TC}'_\bot$ (`CalculusVariant.tchflkPrimeAtBot`).

## Main declarations

- `Papers.arxiv_2412_01484.biasedInterp_ex_left`, `biasedInterp_ex_right`,
  `biasedInterp_iota1O_left`, `biasedInterp_iota1O_right`: fresh-`FVAR` one-premise steps.
- `Papers.arxiv_2412_01484.biasedInterp_future_left`, `biasedInterp_future_right`,
  `biasedInterp_past_left`, `biasedInterp_past_right`,
  `biasedInterp_atIotaT_left`, `biasedInterp_atIotaT_right`,
  `biasedInterp_negIotaT_left`, `biasedInterp_negIotaT_right`: fresh-`NOM` one-premise steps.

## Source correspondence

- `main.tex`: inductive biased
  tableau interpolant steps for rules with freshness side conditions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

section FreshOnePremise

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

private lemma mem_branchFVars_substBVar_resolve {L R : Set (Form Pred Cons Nom)}
    {a : ℕ} (ha : a ∉ BranchFVars (L ∪ R)) {f : ℕ} (hfR : f ∈ BranchFVars R)
    {φ : Form Pred Cons Nom} (hφ : φ.fvars ⊆ BranchFVars L) {x : ℕ}
    (hf : f ∈ (φ.substBVar x (.fvar a)).fvars) : f ∈ BranchFVars L := by
  rcases Form.fvars_substBVar_subset x (.fvar a) φ hf with h | h
  · exact hφ h
  · simp only [ObjAtom.fvarSet_fvar, Set.mem_singleton_iff] at h
    subst h
    rcases mem_branchFVars_iff.mp hfR with ⟨δ, hδ, hfδ⟩
    exact absurd (mem_branchFVars_iff.mpr ⟨δ, Set.mem_union_right _ hδ, hfδ⟩) ha

private lemma mem_branchFVars_substBVar_resolve_right {L R : Set (Form Pred Cons Nom)}
    {a : ℕ} (ha : a ∉ BranchFVars (L ∪ R)) {f : ℕ} (hfL : f ∈ BranchFVars L)
    {φ : Form Pred Cons Nom} (hφ : φ.fvars ⊆ BranchFVars R) {x : ℕ}
    (hf : f ∈ (φ.substBVar x (.fvar a)).fvars) : f ∈ BranchFVars R := by
  rcases Form.fvars_substBVar_subset x (.fvar a) φ hf with h | h
  · exact hφ h
  · simp only [ObjAtom.fvarSet_fvar, Set.mem_singleton_iff] at h
    subst h
    rcases mem_branchFVars_iff.mp hfL with ⟨γ, hγ, hfγ⟩
    exact absurd (mem_branchFVars_iff.mpr ⟨γ, Set.mem_union_left _ hγ, hfγ⟩) ha

private lemma notMem_branchFVars_left {L R : Set (Form Pred Cons Nom)} {a : ℕ}
    (ha : a ∉ BranchFVars (L ∪ R)) : a ∉ BranchFVars L := by
  intro hm; rcases mem_branchFVars_iff.mp hm with ⟨γ, hγ, h⟩
  exact ha (mem_branchFVars_iff.mpr ⟨γ, Set.mem_union_left _ hγ, h⟩)

private lemma notMem_branchFVars_right {L R : Set (Form Pred Cons Nom)} {a : ℕ}
    (ha : a ∉ BranchFVars (L ∪ R)) : a ∉ BranchFVars R := by
  intro hm; rcases mem_branchFVars_iff.mp hm with ⟨δ, hδ, h⟩
  exact ha (mem_branchFVars_iff.mpr ⟨δ, Set.mem_union_right _ hδ, h⟩)

private lemma notMem_branchNoms_left {L R : Set (Form Pred Cons Nom)} {i : Nom}
    (hi : i ∉ BranchNoms (L ∪ R)) : i ∉ BranchNoms L := by
  intro hm; rcases mem_branchNoms_iff.mp hm with ⟨γ, hγ, h⟩
  exact hi (mem_branchNoms_iff.mpr ⟨γ, Set.mem_union_left _ hγ, h⟩)

private lemma notMem_branchNoms_right {L R : Set (Form Pred Cons Nom)} {i : Nom}
    (hi : i ∉ BranchNoms (L ∪ R)) : i ∉ BranchNoms R := by
  intro hm; rcases mem_branchNoms_iff.mp hm with ⟨δ, hδ, h⟩
  exact hi (mem_branchNoms_iff.mpr ⟨δ, Set.mem_union_right _ hδ, h⟩)

private lemma branchNoms_left_elim_fresh {L R C : Set (Form Pred Cons Nom)} {i : Nom}
    (hi : i ∉ BranchNoms (L ∪ R)) (hC : BranchNoms C ⊆ insert i (BranchNoms L))
    {χ : Form Pred Cons Nom} (hχ : χ.noms ⊆ BranchNoms (L ∪ C) ∩ BranchNoms R) :
    χ.noms ⊆ BranchNoms L ∩ BranchNoms R := by
  intro k hk
  have h0 := hχ hk
  refine ⟨?_, h0.2⟩
  rcases branchNoms_union_subset h0.1 with hL | hC'
  · exact hL
  · rcases hC hC' with rfl | hL
    · exact absurd (mem_branchNoms_union.mpr (.inr h0.2)) hi
    · exact hL

private lemma branchNoms_right_elim_fresh {L R C : Set (Form Pred Cons Nom)} {i : Nom}
    (hi : i ∉ BranchNoms (L ∪ R)) (hC : BranchNoms C ⊆ insert i (BranchNoms R))
    {χ : Form Pred Cons Nom} (hχ : χ.noms ⊆ BranchNoms L ∩ BranchNoms (R ∪ C)) :
    χ.noms ⊆ BranchNoms L ∩ BranchNoms R := by
  intro k hk
  have h0 := hχ hk
  refine ⟨h0.1, ?_⟩
  rcases branchNoms_union_subset h0.2 with hR | hC'
  · exact hR
  · rcases hC hC' with rfl | hR
    · exact absurd (mem_branchNoms_union.mpr (.inl h0.1)) hi
    · exact hR

private lemma eval_updateFVar_self {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    (v : Assignment M.frame) (a : ℕ) (o : M.frame.Obj) :
    evalObjAtom M (v.updateFVar a o) (.fvar a) = o := by
  rw [evalObjAtom_fvar, Assignment.updateFVar_fvarVal_self]

/-! ### Fresh-`FVAR` One-Premise Rules (`ex`, `iota1O`) -/

/-- Interpolant step for `ex` on the left side (`a ∉ BranchFVars (L ∪ R)`). -/
lemma biasedInterp_ex_left {L R : Set (Form Pred Cons Nom)} {j : Nom} {x a : ℕ}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.ex x φ) ∈ L)
    (ha : a ∉ BranchFVars (L ∪ R)) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      (L ∪ {.atNom j (φ.substBVar x (.fvar a))}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ where
  noFreeBinders := hχ.noFreeBinders
  preds_subset := hχ.preds_subset.trans (Set.inter_subset_inter_left _
    (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchPreds_of_mem hp (by simpa using h1))))
  consSet_subset := hχ.consSet_subset.trans (Set.inter_subset_inter_left _
    (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl, h1⟩
      rw [Form.consSet_atAtom] at h1
      have h2 := Form.consSet_substBVar_subset x (.fvar a) φ h1
      simp only [ObjAtom.consSet_fvar, Set.union_empty] at h2
      exact mem_branchCons_of_mem hp (by simpa using h2))))
  fvars_subset := fun f hf ↦ by
    have h0 := hχ.fvars_subset hf
    refine ⟨?_, h0.2⟩
    rcases branchFVars_union_subset h0.1 with hL | hC
    · exact hL
    · rcases mem_branchFVars_iff.mp hC with ⟨_, rfl, h1⟩
      rw [Form.fvars_atAtom] at h1
      exact mem_branchFVars_substBVar_resolve ha h0.2
        (fun _ hm ↦ mem_branchFVars_of_mem hp (by simpa using hm)) h1
  noms_subset := hχ.noms_subset.trans (Set.inter_subset_inter_left _
    (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchNoms_of_mem hp (by simpa using h1))))
  left_entails M t v hL := by
    have hex : ∃ o : M.frame.Obj, Sat M (M.interpNom j) (v.updateBVar x o) φ := by
      simpa [sat_atNom_iff, sat_ex] using hL _ hp
    rcases hex with ⟨o, ho⟩
    have haL := notMem_branchFVars_left ha
    have haR := notMem_branchFVars_right ha
    have haχ : a ∉ χ.fvars := fun hm ↦ haR (hχ.fvars_subset hm).2
    have haφ : a ∉ φ.fvars := fun hm ↦ haL (mem_branchFVars_of_mem hp (by simpa using hm))
    refine (sat_updateFVar_of_notMem haχ).mp (hχ.left_entails M t (v.updateFVar a o) ?_)
    intro γ hγ
    rcases hγ with hγ | rfl
    · exact (sat_updateFVar_of_notMem (notMem_fvars_of_notMem_branchFVars haL hγ)).mpr (hL γ hγ)
    · rw [sat_atNom_substBVar_iff (by simp), eval_updateFVar_self, Assignment.updateFVar_updateBVar]
      exact (sat_updateFVar_of_notMem haφ).mpr ho
  right_refutes := hχ.right_refutes

/-- Interpolant step for `ex` on the right side (`a ∉ BranchFVars (L ∪ R)`). -/
lemma biasedInterp_ex_right {L R : Set (Form Pred Cons Nom)} {j : Nom} {x a : ℕ}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.ex x φ) ∈ R)
    (ha : a ∉ BranchFVars (L ∪ R)) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      L (R ∪ {.atNom j (φ.substBVar x (.fvar a))}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ where
  noFreeBinders := hχ.noFreeBinders
  preds_subset := hχ.preds_subset.trans (Set.inter_subset_inter_right _
    (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchPreds_of_mem hp (by simpa using h1))))
  consSet_subset := hχ.consSet_subset.trans (Set.inter_subset_inter_right _
    (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl, h1⟩
      rw [Form.consSet_atAtom] at h1
      have h2 := Form.consSet_substBVar_subset x (.fvar a) φ h1
      simp only [ObjAtom.consSet_fvar, Set.union_empty] at h2
      exact mem_branchCons_of_mem hp (by simpa using h2))))
  fvars_subset := fun f hf ↦ by
    have h0 := hχ.fvars_subset hf
    refine ⟨h0.1, ?_⟩
    rcases branchFVars_union_subset h0.2 with hR | hC
    · exact hR
    · rcases mem_branchFVars_iff.mp hC with ⟨_, rfl, h1⟩
      rw [Form.fvars_atAtom] at h1
      exact mem_branchFVars_substBVar_resolve_right ha h0.1
        (fun _ hm ↦ mem_branchFVars_of_mem hp (by simpa using hm)) h1
  noms_subset := hχ.noms_subset.trans (Set.inter_subset_inter_right _
    (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchNoms_of_mem hp (by simpa using h1))))
  left_entails := hχ.left_entails
  right_refutes M t v hsat hR := by
    have hex : ∃ o : M.frame.Obj, Sat M (M.interpNom j) (v.updateBVar x o) φ := by
      simpa [sat_atNom_iff, sat_ex] using hR _ hp
    rcases hex with ⟨o, ho⟩
    have haL := notMem_branchFVars_left ha
    have haR := notMem_branchFVars_right ha
    have haχ : a ∉ χ.fvars := fun hm ↦ haL (hχ.fvars_subset hm).1
    have haφ : a ∉ φ.fvars := fun hm ↦ haR (mem_branchFVars_of_mem hp (by simpa using hm))
    refine hχ.right_refutes M t (v.updateFVar a o)
      ((sat_updateFVar_of_notMem haχ).mpr hsat) fun δ hδ ↦ ?_
    rcases hδ with hδ | rfl
    · exact (sat_updateFVar_of_notMem (notMem_fvars_of_notMem_branchFVars haR hδ)).mpr (hR δ hδ)
    · rw [sat_atNom_substBVar_iff (by simp), eval_updateFVar_self, Assignment.updateFVar_updateBVar]
      exact (sat_updateFVar_of_notMem haφ).mpr ho

/-- Interpolant step for `iota1O` on the left side (`a ∉ BranchFVars (L ∪ R)`). -/
lemma biasedInterp_iota1O_left {L R : Set (Form Pred Cons Nom)} {j : Nom} {x y a : ℕ}
    {ψ φ : Form Pred Cons Nom} (hp : .atNom j (.lambdaIota x ψ y φ) ∈ L)
    (ha : a ∉ BranchFVars (L ∪ R)) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      (L ∪ {.atNom j (φ.substBVar y (.fvar a)), .atNom j (ψ.substBVar x (.fvar a))}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ where
  noFreeBinders := hχ.noFreeBinders
  preds_subset := hχ.preds_subset.trans (Set.inter_subset_inter_left _
    (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchPreds_of_mem hp (by simp_all))))
  consSet_subset := hχ.consSet_subset.trans (Set.inter_subset_inter_left _
    (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · have h2 := Form.consSet_substBVar_subset y (.fvar a) φ (by simpa using h1)
        simp only [ObjAtom.consSet_fvar, Set.union_empty] at h2
        exact mem_branchCons_of_mem hp (by simp [h2])
      · have h2 := Form.consSet_substBVar_subset x (.fvar a) ψ (by simpa using h1)
        simp only [ObjAtom.consSet_fvar, Set.union_empty] at h2
        exact mem_branchCons_of_mem hp (by simp [h2]))))
  fvars_subset := fun f hf ↦ by
    have h0 := hχ.fvars_subset hf
    refine ⟨?_, h0.2⟩
    rcases branchFVars_union_subset h0.1 with hL | hC
    · exact hL
    · rcases mem_branchFVars_iff.mp hC with ⟨_, rfl | rfl, h1⟩
      · exact mem_branchFVars_substBVar_resolve ha h0.2
          (fun _ hm ↦ mem_branchFVars_of_mem hp
            (by rw [Form.fvars_atAtom, Form.fvars_lambdaIota]; exact Set.mem_union_right _ hm))
          (by simpa using h1)
      · exact mem_branchFVars_substBVar_resolve ha h0.2
          (fun _ hm ↦ mem_branchFVars_of_mem hp
            (by rw [Form.fvars_atAtom, Form.fvars_lambdaIota]; exact Set.mem_union_left _ hm))
          (by simpa using h1)
  noms_subset := hχ.noms_subset.trans (Set.inter_subset_inter_left _
    (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchNoms_of_mem hp (by simp at h1 ⊢; tauto))))
  left_entails M t v hL := by
    have hlam : ∃ o : M.frame.Obj, Sat M (M.interpNom j) (v.updateBVar y o) φ ∧
        Sat M (M.interpNom j) (v.updateBVar x o) ψ := by
      have h0 := hL _ hp
      rw [sat_atNom_iff, sat_lambdaIota] at h0
      rcases h0 with ⟨o, hφ, hψ, _⟩; exact ⟨o, hφ, hψ⟩
    rcases hlam with ⟨o, hoφ, hoψ⟩
    have haL := notMem_branchFVars_left ha
    have haR := notMem_branchFVars_right ha
    have haχ : a ∉ χ.fvars := fun hm ↦ haR (hχ.fvars_subset hm).2
    have haφ : a ∉ φ.fvars := fun hm ↦ haL (mem_branchFVars_of_mem hp (by simp [hm]))
    have haψ : a ∉ ψ.fvars := fun hm ↦ haL (mem_branchFVars_of_mem hp (by simp [hm]))
    refine (sat_updateFVar_of_notMem haχ).mp (hχ.left_entails M t (v.updateFVar a o) ?_)
    intro γ hγ
    rcases hγ with hγ | rfl | rfl
    · exact (sat_updateFVar_of_notMem (notMem_fvars_of_notMem_branchFVars haL hγ)).mpr (hL γ hγ)
    · rw [sat_atNom_substBVar_iff (by simp), eval_updateFVar_self, Assignment.updateFVar_updateBVar]
      exact (sat_updateFVar_of_notMem haφ).mpr hoφ
    · rw [sat_atNom_substBVar_iff (by simp), eval_updateFVar_self, Assignment.updateFVar_updateBVar]
      exact (sat_updateFVar_of_notMem haψ).mpr hoψ
  right_refutes := hχ.right_refutes

/-- Interpolant step for `iota1O` on the right side (`a ∉ BranchFVars (L ∪ R)`). -/
lemma biasedInterp_iota1O_right {L R : Set (Form Pred Cons Nom)} {j : Nom} {x y a : ℕ}
    {ψ φ : Form Pred Cons Nom} (hp : .atNom j (.lambdaIota x ψ y φ) ∈ R)
    (ha : a ∉ BranchFVars (L ∪ R)) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      L (R ∪ {.atNom j (φ.substBVar y (.fvar a)), .atNom j (ψ.substBVar x (.fvar a))}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ where
  noFreeBinders := hχ.noFreeBinders
  preds_subset := hχ.preds_subset.trans (Set.inter_subset_inter_right _
    (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchPreds_of_mem hp (by simp_all))))
  consSet_subset := hχ.consSet_subset.trans (Set.inter_subset_inter_right _
    (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · have h2 := Form.consSet_substBVar_subset y (.fvar a) φ (by simpa using h1)
        simp only [ObjAtom.consSet_fvar, Set.union_empty] at h2
        exact mem_branchCons_of_mem hp (by simp [h2])
      · have h2 := Form.consSet_substBVar_subset x (.fvar a) ψ (by simpa using h1)
        simp only [ObjAtom.consSet_fvar, Set.union_empty] at h2
        exact mem_branchCons_of_mem hp (by simp [h2]))))
  fvars_subset := fun f hf ↦ by
    have h0 := hχ.fvars_subset hf
    refine ⟨h0.1, ?_⟩
    rcases branchFVars_union_subset h0.2 with hR | hC
    · exact hR
    · rcases mem_branchFVars_iff.mp hC with ⟨_, rfl | rfl, h1⟩
      · exact mem_branchFVars_substBVar_resolve_right ha h0.1
          (fun _ hm ↦ mem_branchFVars_of_mem hp
            (by rw [Form.fvars_atAtom, Form.fvars_lambdaIota]; exact Set.mem_union_right _ hm))
          (by simpa using h1)
      · exact mem_branchFVars_substBVar_resolve_right ha h0.1
          (fun _ hm ↦ mem_branchFVars_of_mem hp
            (by rw [Form.fvars_atAtom, Form.fvars_lambdaIota]; exact Set.mem_union_left _ hm))
          (by simpa using h1)
  noms_subset := hχ.noms_subset.trans (Set.inter_subset_inter_right _
    (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchNoms_of_mem hp (by simp at h1 ⊢; tauto))))
  left_entails := hχ.left_entails
  right_refutes M t v hsat hR := by
    have hlam : ∃ o : M.frame.Obj, Sat M (M.interpNom j) (v.updateBVar y o) φ ∧
        Sat M (M.interpNom j) (v.updateBVar x o) ψ := by
      have h0 := hR _ hp
      rw [sat_atNom_iff, sat_lambdaIota] at h0
      rcases h0 with ⟨o, hφ, hψ, _⟩; exact ⟨o, hφ, hψ⟩
    rcases hlam with ⟨o, hoφ, hoψ⟩
    have haL := notMem_branchFVars_left ha
    have haR := notMem_branchFVars_right ha
    have haχ : a ∉ χ.fvars := fun hm ↦ haL (hχ.fvars_subset hm).1
    have haφ : a ∉ φ.fvars := fun hm ↦ haR (mem_branchFVars_of_mem hp (by simp [hm]))
    have haψ : a ∉ ψ.fvars := fun hm ↦ haR (mem_branchFVars_of_mem hp (by simp [hm]))
    refine hχ.right_refutes M t (v.updateFVar a o)
      ((sat_updateFVar_of_notMem haχ).mpr hsat) fun δ hδ ↦ ?_
    rcases hδ with hδ | rfl | rfl
    · exact (sat_updateFVar_of_notMem (notMem_fvars_of_notMem_branchFVars haR hδ)).mpr (hR δ hδ)
    · rw [sat_atNom_substBVar_iff (by simp), eval_updateFVar_self, Assignment.updateFVar_updateBVar]
      exact (sat_updateFVar_of_notMem haφ).mpr hoφ
    · rw [sat_atNom_substBVar_iff (by simp), eval_updateFVar_self, Assignment.updateFVar_updateBVar]
      exact (sat_updateFVar_of_notMem haψ).mpr hoψ

/-! ### Fresh-`NOM` One-Premise Rules (`future`, `past`, `atIotaT`, `negIotaT`) -/

private lemma sat_withNom_future_edge [DecidableEq Nom]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} (t : M.frame.Time) (v : Assignment M.frame)
    {j i : Nom} (hne : j ≠ i) {s : M.frame.Time} (hprec : (M.interpNom j, s) ∈ M.frame.prec) :
    Sat (M.withNom i s) t v (.atNom j (.future (.tenseAtom (.nom i)))) := by
  let t' : (M.withNom i s).frame.Time := t
  let v' : Assignment (M.withNom i s).frame := v
  let s' : (M.withNom i s).frame.Time := s
  change Sat (M.withNom i s) t' v' (.atNom j (.future (.tenseAtom (.nom i))))
  rw [sat_atNom_iff, sat_future, TenseModel.withNom_interpNom_of_ne M hne s]
  refine ⟨s', hprec, ?_⟩
  rw [sat_tenseNom_iff (M := M.withNom i s), TenseModel.withNom_interpNom_self]

private lemma sat_withNom_past_edge [DecidableEq Nom]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} (t : M.frame.Time) (v : Assignment M.frame)
    {j i : Nom} (hne : j ≠ i) {s : M.frame.Time} (hprec : (s, M.interpNom j) ∈ M.frame.prec) :
    Sat (M.withNom i s) t v (.atNom i (.future (.tenseAtom (.nom j)))) := by
  let t' : (M.withNom i s).frame.Time := t
  let v' : Assignment (M.withNom i s).frame := v
  let tj : (M.withNom i s).frame.Time := M.interpNom j
  change Sat (M.withNom i s) t' v' (.atNom i (.future (.tenseAtom (.nom j))))
  rw [sat_atNom_iff, sat_future, TenseModel.withNom_interpNom_self]
  refine ⟨tj, hprec, ?_⟩
  rw [sat_tenseNom_iff (M := M.withNom i s), TenseModel.withNom_interpNom_of_ne M hne s]

private lemma sat_withNom_atNom_self [DecidableEq Nom]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} (t : M.frame.Time) (v : Assignment M.frame)
    (i : Nom) (s : M.frame.Time) (φ : Form Pred Cons Nom)
    (h : Sat (M.withNom i s) s v φ) :
    Sat (M.withNom i s) t v (.atNom i φ) := by
  let t' : (M.withNom i s).frame.Time := t
  let v' : Assignment (M.withNom i s).frame := v
  change Sat (M.withNom i s) t' v' (.atNom i φ)
  rwa [sat_atNom_iff, TenseModel.withNom_interpNom_self]

private lemma sat_withNom_atNom_substTVar_nom [DecidableEq Nom]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time} {v : Assignment M.frame}
    {i j k : Nom} {s : M.frame.Time} {x : ℕ} {φ : Form Pred Cons Nom} :
    Sat (M.withNom i s) t v (.atNom j (φ.substTVar x (.nom k))) ↔
      Sat (M.withNom i s) ((M.withNom i s).interpNom j)
        (v.updateTVar x ((M.withNom i s).interpNom k)) φ := by
  let t' : (M.withNom i s).frame.Time := t
  let v' : Assignment (M.withNom i s).frame := v
  change Sat (M.withNom i s) t' v' (.atNom j (φ.substTVar x (.nom k))) ↔ _
  exact sat_atNom_substTVar_nom_iff

private lemma sat_withNom_neg_atNom_nom [DecidableEq Nom]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time} {v : Assignment M.frame}
    {i j k : Nom} {s : M.frame.Time} :
    Sat (M.withNom i s) t v (.neg (.atNom j (.tenseAtom (.nom k)))) ↔
      (M.withNom i s).interpNom j ≠ (M.withNom i s).interpNom k := by
  let t' : (M.withNom i s).frame.Time := t
  let v' : Assignment (M.withNom i s).frame := v
  change Sat (M.withNom i s) t' v' (.neg (.atNom j (.tenseAtom (.nom k)))) ↔ _
  rw [sat_neg, sat_atNom_iff, sat_tenseNom_iff]

private lemma branchNoms_future_edge_subset {B : Set (Form Pred Cons Nom)} {j i : Nom}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.future φ) ∈ B) :
    BranchNoms ({.atNom j (.future (.tenseAtom (.nom i))), .atNom i φ} :
      Set (Form Pred Cons Nom)) ⊆ insert i (BranchNoms B) := by
  intro k hk
  rcases mem_branchNoms_iff.mp hk with ⟨_, rfl | rfl, h1⟩
  · simp only [Form.noms_atAtom, TenseAtom.nomSet_nom, Form.noms_future, Form.noms_tenseAtom,
      Set.mem_union, Set.mem_singleton_iff] at h1
    rcases h1 with rfl | rfl
    · exact Set.mem_insert_of_mem _ (mem_branchNoms_of_mem hp (by simp))
    · exact Set.mem_insert _ _
  · simp only [Form.noms_atAtom, TenseAtom.nomSet_nom, Set.mem_union,
      Set.mem_singleton_iff] at h1
    rcases h1 with rfl | h1
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (mem_branchNoms_of_mem hp (by simp [h1]))

private lemma branchNoms_past_edge_subset {B : Set (Form Pred Cons Nom)} {j i : Nom}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.past φ) ∈ B) :
    BranchNoms ({.atNom i (.future (.tenseAtom (.nom j))), .atNom i φ} :
      Set (Form Pred Cons Nom)) ⊆ insert i (BranchNoms B) := by
  intro k hk
  rcases mem_branchNoms_iff.mp hk with ⟨_, rfl | rfl, h1⟩
  · simp only [Form.noms_atAtom, TenseAtom.nomSet_nom, Form.noms_future, Form.noms_tenseAtom,
      Set.mem_union, Set.mem_singleton_iff] at h1
    rcases h1 with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (mem_branchNoms_of_mem hp (by simp))
  · simp only [Form.noms_atAtom, TenseAtom.nomSet_nom, Set.mem_union,
      Set.mem_singleton_iff] at h1
    rcases h1 with rfl | h1
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (mem_branchNoms_of_mem hp (by simp [h1]))

private lemma branchNoms_atIotaT_subset {B : Set (Form Pred Cons Nom)} {j i : Nom} {x : ℕ}
    {φ ψ : Form Pred Cons Nom} (hp : .atNom j (.atIota x φ ψ) ∈ B) :
    BranchNoms ({.atNom i (.tenseIota x φ), .atNom i ψ} : Set (Form Pred Cons Nom)) ⊆
      insert i (BranchNoms B) := by
  intro k hk
  rcases mem_branchNoms_iff.mp hk with ⟨_, rfl | rfl, h1⟩ <;>
  · simp only [Form.noms_atAtom, TenseAtom.nomSet_nom, Form.noms_tenseIota, Set.mem_union,
      Set.mem_singleton_iff] at h1
    rcases h1 with rfl | h1
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (mem_branchNoms_of_mem hp (by simp [h1]))

private lemma branchNoms_negIotaT_second_subset {B : Set (Form Pred Cons Nom)} {j i : Nom} {x : ℕ}
    {φ : Form Pred Cons Nom} (hp : .neg (.atNom j (.tenseIota x φ)) ∈ B) :
    BranchNoms ({.atNom i (φ.substTVar x (.nom i)), .neg (.atNom j (.tenseAtom (.nom i)))} :
      Set (Form Pred Cons Nom)) ⊆ insert i (BranchNoms B) := by
  intro k hk
  rcases mem_branchNoms_iff.mp hk with ⟨_, rfl | rfl, hm⟩
  · rcases noms_substTVar_nom_atNom_subset hm with rfl | hm'
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (mem_branchNoms_of_mem hp (by simp [hm']))
  · simp only [Form.noms_neg, Form.noms_atAtom, TenseAtom.nomSet_nom, Form.noms_tenseAtom,
      Set.mem_union, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl
    · exact Set.mem_insert_of_mem _ (mem_branchNoms_of_mem hp (by simp))
    · exact Set.mem_insert _ _

/-- Interpolant step for `future` on the left side (`i ∉ BranchNoms (L ∪ R)`). -/
lemma biasedInterp_future_left {L R : Set (Form Pred Cons Nom)} {j i : Nom}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.future φ) ∈ L)
    (hi : i ∉ BranchNoms (L ∪ R)) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      (L ∪ {.atNom j (.future (.tenseAtom (.nom i))), .atNom i φ}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ where
  noFreeBinders := hχ.noFreeBinders
  preds_subset := hχ.preds_subset.trans (Set.inter_subset_inter_left _
    (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · simp at h1
      · exact mem_branchPreds_of_mem hp (by simpa using h1))))
  consSet_subset := hχ.consSet_subset.trans (Set.inter_subset_inter_left _
    (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · simp at h1
      · exact mem_branchCons_of_mem hp (by simpa using h1))))
  fvars_subset := hχ.fvars_subset.trans (Set.inter_subset_inter_left _
    (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · simp at h1
      · exact mem_branchFVars_of_mem hp (by simpa using h1))))
  noms_subset := branchNoms_left_elim_fresh hi (branchNoms_future_edge_subset hp) hχ.noms_subset
  left_entails M t v hL := by
    classical
    have hfut : ∃ s : M.frame.Time, (M.interpNom j, s) ∈ M.frame.prec ∧ Sat M s v φ := by
      simpa [sat_atNom_iff, sat_future] using hL _ hp
    rcases hfut with ⟨s, hprec, hs⟩
    have hiL := notMem_branchNoms_left hi
    have hiR := notMem_branchNoms_right hi
    have hne : j ≠ i := fun hje ↦ hiL (hje ▸ mem_branchNoms_of_mem hp (by simp))
    have hiφ : i ∉ φ.noms := fun hm ↦ hiL (mem_branchNoms_of_mem hp (by simp [hm]))
    have hiχ : i ∉ χ.noms := fun hm ↦ hiR (hχ.noms_subset hm).2
    refine (sat_withNom_of_notMem hiχ).mp (hχ.left_entails (M.withNom i s) t v ?_)
    intro γ hγ
    rcases hγ with hγ | rfl | rfl
    · exact (sat_withNom_of_notMem (notMem_noms_of_notMem_branchNoms hiL hγ)).mpr (hL γ hγ)
    · exact sat_withNom_future_edge t v hne hprec
    · exact sat_withNom_atNom_self t v i s φ ((sat_withNom_of_notMem hiφ).mpr hs)
  right_refutes := hχ.right_refutes

/-- Interpolant step for `future` on the right side (`i ∉ BranchNoms (L ∪ R)`). -/
lemma biasedInterp_future_right {L R : Set (Form Pred Cons Nom)} {j i : Nom}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.future φ) ∈ R)
    (hi : i ∉ BranchNoms (L ∪ R)) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      L (R ∪ {.atNom j (.future (.tenseAtom (.nom i))), .atNom i φ}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ where
  noFreeBinders := hχ.noFreeBinders
  preds_subset := hχ.preds_subset.trans (Set.inter_subset_inter_right _
    (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · simp at h1
      · exact mem_branchPreds_of_mem hp (by simpa using h1))))
  consSet_subset := hχ.consSet_subset.trans (Set.inter_subset_inter_right _
    (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · simp at h1
      · exact mem_branchCons_of_mem hp (by simpa using h1))))
  fvars_subset := hχ.fvars_subset.trans (Set.inter_subset_inter_right _
    (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · simp at h1
      · exact mem_branchFVars_of_mem hp (by simpa using h1))))
  noms_subset := branchNoms_right_elim_fresh hi (branchNoms_future_edge_subset hp) hχ.noms_subset
  left_entails := hχ.left_entails
  right_refutes M t v hsat hR := by
    classical
    have hfut : ∃ s : M.frame.Time, (M.interpNom j, s) ∈ M.frame.prec ∧ Sat M s v φ := by
      simpa [sat_atNom_iff, sat_future] using hR _ hp
    rcases hfut with ⟨s, hprec, hs⟩
    have hiL := notMem_branchNoms_left hi
    have hiR := notMem_branchNoms_right hi
    have hne : j ≠ i := fun hje ↦ hiR (hje ▸ mem_branchNoms_of_mem hp (by simp))
    have hiφ : i ∉ φ.noms := fun hm ↦ hiR (mem_branchNoms_of_mem hp (by simp [hm]))
    have hiχ : i ∉ χ.noms := fun hm ↦ hiL (hχ.noms_subset hm).1
    refine hχ.right_refutes (M.withNom i s) t v ((sat_withNom_of_notMem hiχ).mpr hsat) fun δ hδ ↦ ?_
    rcases hδ with hδ | rfl | rfl
    · exact (sat_withNom_of_notMem (notMem_noms_of_notMem_branchNoms hiR hδ)).mpr (hR δ hδ)
    · exact sat_withNom_future_edge t v hne hprec
    · exact sat_withNom_atNom_self t v i s φ ((sat_withNom_of_notMem hiφ).mpr hs)

/-- Interpolant step for `past` on the left side (`i ∉ BranchNoms (L ∪ R)`). -/
lemma biasedInterp_past_left {L R : Set (Form Pred Cons Nom)} {j i : Nom}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.past φ) ∈ L)
    (hi : i ∉ BranchNoms (L ∪ R)) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      (L ∪ {.atNom i (.future (.tenseAtom (.nom j))), .atNom i φ}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ where
  noFreeBinders := hχ.noFreeBinders
  preds_subset := hχ.preds_subset.trans (Set.inter_subset_inter_left _
    (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · simp at h1
      · exact mem_branchPreds_of_mem hp (by simpa using h1))))
  consSet_subset := hχ.consSet_subset.trans (Set.inter_subset_inter_left _
    (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · simp at h1
      · exact mem_branchCons_of_mem hp (by simpa using h1))))
  fvars_subset := hχ.fvars_subset.trans (Set.inter_subset_inter_left _
    (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · simp at h1
      · exact mem_branchFVars_of_mem hp (by simpa using h1))))
  noms_subset := branchNoms_left_elim_fresh hi (branchNoms_past_edge_subset hp) hχ.noms_subset
  left_entails M t v hL := by
    classical
    have hpast : ∃ s : M.frame.Time, (s, M.interpNom j) ∈ M.frame.prec ∧ Sat M s v φ := by
      simpa [sat_atNom_iff, sat_past] using hL _ hp
    rcases hpast with ⟨s, hprec, hs⟩
    have hiL := notMem_branchNoms_left hi
    have hiR := notMem_branchNoms_right hi
    have hne : j ≠ i := fun hje ↦ hiL (hje ▸ mem_branchNoms_of_mem hp (by simp))
    have hiφ : i ∉ φ.noms := fun hm ↦ hiL (mem_branchNoms_of_mem hp (by simp [hm]))
    have hiχ : i ∉ χ.noms := fun hm ↦ hiR (hχ.noms_subset hm).2
    refine (sat_withNom_of_notMem hiχ).mp (hχ.left_entails (M.withNom i s) t v ?_)
    intro γ hγ
    rcases hγ with hγ | rfl | rfl
    · exact (sat_withNom_of_notMem (notMem_noms_of_notMem_branchNoms hiL hγ)).mpr (hL γ hγ)
    · exact sat_withNom_past_edge t v hne hprec
    · exact sat_withNom_atNom_self t v i s φ ((sat_withNom_of_notMem hiφ).mpr hs)
  right_refutes := hχ.right_refutes

/-- Interpolant step for `past` on the right side (`i ∉ BranchNoms (L ∪ R)`). -/
lemma biasedInterp_past_right {L R : Set (Form Pred Cons Nom)} {j i : Nom}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.past φ) ∈ R)
    (hi : i ∉ BranchNoms (L ∪ R)) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      L (R ∪ {.atNom i (.future (.tenseAtom (.nom j))), .atNom i φ}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ where
  noFreeBinders := hχ.noFreeBinders
  preds_subset := hχ.preds_subset.trans (Set.inter_subset_inter_right _
    (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · simp at h1
      · exact mem_branchPreds_of_mem hp (by simpa using h1))))
  consSet_subset := hχ.consSet_subset.trans (Set.inter_subset_inter_right _
    (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · simp at h1
      · exact mem_branchCons_of_mem hp (by simpa using h1))))
  fvars_subset := hχ.fvars_subset.trans (Set.inter_subset_inter_right _
    (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl | rfl, h1⟩
      · simp at h1
      · exact mem_branchFVars_of_mem hp (by simpa using h1))))
  noms_subset := branchNoms_right_elim_fresh hi (branchNoms_past_edge_subset hp) hχ.noms_subset
  left_entails := hχ.left_entails
  right_refutes M t v hsat hR := by
    classical
    have hpast : ∃ s : M.frame.Time, (s, M.interpNom j) ∈ M.frame.prec ∧ Sat M s v φ := by
      simpa [sat_atNom_iff, sat_past] using hR _ hp
    rcases hpast with ⟨s, hprec, hs⟩
    have hiL := notMem_branchNoms_left hi
    have hiR := notMem_branchNoms_right hi
    have hne : j ≠ i := fun hje ↦ hiR (hje ▸ mem_branchNoms_of_mem hp (by simp))
    have hiφ : i ∉ φ.noms := fun hm ↦ hiR (mem_branchNoms_of_mem hp (by simp [hm]))
    have hiχ : i ∉ χ.noms := fun hm ↦ hiL (hχ.noms_subset hm).1
    refine hχ.right_refutes (M.withNom i s) t v ((sat_withNom_of_notMem hiχ).mpr hsat) fun δ hδ ↦ ?_
    rcases hδ with hδ | rfl | rfl
    · exact (sat_withNom_of_notMem (notMem_noms_of_notMem_branchNoms hiR hδ)).mpr (hR δ hδ)
    · exact sat_withNom_past_edge t v hne hprec
    · exact sat_withNom_atNom_self t v i s φ ((sat_withNom_of_notMem hiφ).mpr hs)

/-- Interpolant step for `atIotaT` on the left side (`i ∉ BranchNoms (L ∪ R)`). -/
lemma biasedInterp_atIotaT_left {L R : Set (Form Pred Cons Nom)} {j i : Nom} {x : ℕ}
    {φ ψ : Form Pred Cons Nom} (hp : .atNom j (.atIota x φ ψ) ∈ L)
    (hi : i ∉ BranchNoms (L ∪ R)) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      (L ∪ {.atNom i (.tenseIota x φ), .atNom i ψ}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ where
  noFreeBinders := hχ.noFreeBinders
  preds_subset := hχ.preds_subset.trans (Set.inter_subset_inter_left _
    (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchPreds_of_mem hp (by simp_all))))
  consSet_subset := hχ.consSet_subset.trans (Set.inter_subset_inter_left _
    (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchCons_of_mem hp (by simp_all))))
  fvars_subset := hχ.fvars_subset.trans (Set.inter_subset_inter_left _
    (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchFVars_of_mem hp (by simp_all))))
  noms_subset := branchNoms_left_elim_fresh hi (branchNoms_atIotaT_subset hp) hχ.noms_subset
  left_entails M t v hL := by
    classical
    have hat : ∃ s : M.frame.Time, Sat M s v (.tenseIota x φ) ∧ Sat M s v ψ := by
      simpa [sat_atNom_iff, sat_atIota] using hL _ hp
    rcases hat with ⟨s, hφ, hψ⟩
    have hiL := notMem_branchNoms_left hi
    have hiR := notMem_branchNoms_right hi
    have hiφ : i ∉ φ.noms := fun hm ↦ hiL (mem_branchNoms_of_mem hp (by simp [hm]))
    have hiψ : i ∉ ψ.noms := fun hm ↦ hiL (mem_branchNoms_of_mem hp (by simp [hm]))
    have hiχ : i ∉ χ.noms := fun hm ↦ hiR (hχ.noms_subset hm).2
    refine (sat_withNom_of_notMem hiχ).mp (hχ.left_entails (M.withNom i s) t v ?_)
    intro γ hγ
    rcases hγ with hγ | rfl | rfl
    · exact (sat_withNom_of_notMem (notMem_noms_of_notMem_branchNoms hiL hγ)).mpr (hL γ hγ)
    · exact sat_withNom_atNom_self t v i s (.tenseIota x φ)
        ((sat_withNom_of_notMem (φ := .tenseIota x φ) (by simpa using hiφ)).mpr hφ)
    · exact sat_withNom_atNom_self t v i s ψ ((sat_withNom_of_notMem hiψ).mpr hψ)
  right_refutes := hχ.right_refutes

/-- Interpolant step for `atIotaT` on the right side (`i ∉ BranchNoms (L ∪ R)`). -/
lemma biasedInterp_atIotaT_right {L R : Set (Form Pred Cons Nom)} {j i : Nom} {x : ℕ}
    {φ ψ : Form Pred Cons Nom} (hp : .atNom j (.atIota x φ ψ) ∈ R)
    (hi : i ∉ BranchNoms (L ∪ R)) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      L (R ∪ {.atNom i (.tenseIota x φ), .atNom i ψ}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ where
  noFreeBinders := hχ.noFreeBinders
  preds_subset := hχ.preds_subset.trans (Set.inter_subset_inter_right _
    (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchPreds_of_mem hp (by simp_all))))
  consSet_subset := hχ.consSet_subset.trans (Set.inter_subset_inter_right _
    (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchCons_of_mem hp (by simp_all))))
  fvars_subset := hχ.fvars_subset.trans (Set.inter_subset_inter_right _
    (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchFVars_of_mem hp (by simp_all))))
  noms_subset := branchNoms_right_elim_fresh hi (branchNoms_atIotaT_subset hp) hχ.noms_subset
  left_entails := hχ.left_entails
  right_refutes M t v hsat hR := by
    classical
    have hat : ∃ s : M.frame.Time, Sat M s v (.tenseIota x φ) ∧ Sat M s v ψ := by
      simpa [sat_atNom_iff, sat_atIota] using hR _ hp
    rcases hat with ⟨s, hφ, hψ⟩
    have hiL := notMem_branchNoms_left hi
    have hiR := notMem_branchNoms_right hi
    have hiφ : i ∉ φ.noms := fun hm ↦ hiR (mem_branchNoms_of_mem hp (by simp [hm]))
    have hiψ : i ∉ ψ.noms := fun hm ↦ hiR (mem_branchNoms_of_mem hp (by simp [hm]))
    have hiχ : i ∉ χ.noms := fun hm ↦ hiL (hχ.noms_subset hm).1
    refine hχ.right_refutes (M.withNom i s) t v ((sat_withNom_of_notMem hiχ).mpr hsat) fun δ hδ ↦ ?_
    rcases hδ with hδ | rfl | rfl
    · exact (sat_withNom_of_notMem (notMem_noms_of_notMem_branchNoms hiR hδ)).mpr (hR δ hδ)
    · exact sat_withNom_atNom_self t v i s (.tenseIota x φ)
        ((sat_withNom_of_notMem (φ := .tenseIota x φ) (by simpa using hiφ)).mpr hφ)
    · exact sat_withNom_atNom_self t v i s ψ ((sat_withNom_of_notMem hiψ).mpr hψ)

/-- Interpolant step for `negIotaT` on the left side (`i ∉ BranchNoms (L ∪ R)`). -/
lemma biasedInterp_negIotaT_left {L R : Set (Form Pred Cons Nom)} {j i : Nom} {x : ℕ}
    {φ : Form Pred Cons Nom} (hp : .neg (.atNom j (.tenseIota x φ)) ∈ L)
    (hi : i ∉ BranchNoms (L ∪ R)) {χ₁ χ₂ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j (φ.substTVar x (.nom j)))}) R χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂}
      (L ∪ {.atNom i (φ.substTVar x (.nom i)), .neg (.atNom j (.tenseAtom (.nom i)))}) R χ₂) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R (χ₁.or χ₂) where
  noFreeBinders := by
    have hn1 := (Form.noFreeBinders_iff _).mp h₁.noFreeBinders
    have hn2 := (Form.noFreeBinders_iff _).mp h₂.noFreeBinders
    rw [Form.noFreeBinders_iff, Form.freeBVars_or, Form.freeTVars_or, hn1.1, hn2.1, hn1.2, hn2.2]
    exact ⟨Set.empty_union _, Set.empty_union _⟩
  preds_subset := by
    rw [Form.preds_or]
    refine Set.union_subset
      (h₁.preds_subset.trans (Set.inter_subset_inter_left _
        (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
      (h₂.preds_subset.trans (Set.inter_subset_inter_left _
        (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
    · rcases mem_branchPreds_iff.mp h with ⟨_, rfl, h0⟩
      exact mem_branchPreds_of_mem hp (by simpa using h0)
    · rcases mem_branchPreds_iff.mp h with ⟨_, rfl | rfl, h0⟩
      · exact mem_branchPreds_of_mem hp (by simpa using h0)
      · simp at h0
  consSet_subset := by
    rw [Form.consSet_or]
    refine Set.union_subset
      (h₁.consSet_subset.trans (Set.inter_subset_inter_left _
        (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
      (h₂.consSet_subset.trans (Set.inter_subset_inter_left _
        (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
    · rcases mem_branchCons_iff.mp h with ⟨_, rfl, h0⟩
      exact mem_branchCons_of_mem hp (by simpa using h0)
    · rcases mem_branchCons_iff.mp h with ⟨_, rfl | rfl, h0⟩
      · exact mem_branchCons_of_mem hp (by simpa using h0)
      · simp at h0
  fvars_subset := by
    rw [Form.fvars_or]
    refine Set.union_subset
      (h₁.fvars_subset.trans (Set.inter_subset_inter_left _
        (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
      (h₂.fvars_subset.trans (Set.inter_subset_inter_left _
        (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
    · rcases mem_branchFVars_iff.mp h with ⟨_, rfl, h0⟩
      exact mem_branchFVars_of_mem hp (by simpa using h0)
    · rcases mem_branchFVars_iff.mp h with ⟨_, rfl | rfl, h0⟩
      · exact mem_branchFVars_of_mem hp (by simpa using h0)
      · simp at h0
  noms_subset := by
    rw [Form.noms_or]
    refine Set.union_subset
      (h₁.noms_subset.trans (Set.inter_subset_inter_left _
        (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
      (branchNoms_left_elim_fresh hi (branchNoms_negIotaT_second_subset hp) h₂.noms_subset)
    rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h0⟩
    rw [Form.noms_neg] at h0
    exact mem_branchNoms_of_mem hp (by simpa using noms_substTVar_nom_atNom_subset h0)
  left_entails M t v hL := by
    classical
    rw [sat_or]
    have hniota : ¬ (Sat M (M.interpNom j) (v.updateTVar x (M.interpNom j)) φ ∧
        ∀ s, Sat M s (v.updateTVar x s) φ → s = M.interpNom j) := by
      simpa [sat_neg, sat_atNom_iff, sat_tenseIota] using hL _ hp
    by_cases hj : Sat M (M.interpNom j) (v.updateTVar x (M.interpNom j)) φ
    · have hnot : ¬ ∀ s, Sat M s (v.updateTVar x s) φ → s = M.interpNom j :=
        fun huniq ↦ hniota ⟨hj, huniq⟩
      push Not at hnot
      rcases hnot with ⟨s, hs, hne⟩
      have hiL := notMem_branchNoms_left hi
      have hiR := notMem_branchNoms_right hi
      have hnji : j ≠ i := fun hje ↦ hiL (hje ▸ mem_branchNoms_of_mem hp (by simp))
      have hiφ : i ∉ φ.noms := fun hm ↦ hiL (mem_branchNoms_of_mem hp (by simp [hm]))
      have hiχ₂ : i ∉ χ₂.noms := fun hm ↦ hiR (h₂.noms_subset hm).2
      refine .inr ((sat_withNom_of_notMem hiχ₂).mp (h₂.left_entails (M.withNom i s) t v ?_))
      intro γ hγ
      rcases hγ with hγ | rfl | rfl
      · exact (sat_withNom_of_notMem (notMem_noms_of_notMem_branchNoms hiL hγ)).mpr (hL γ hγ)
      · rw [sat_withNom_atNom_substTVar_nom, TenseModel.withNom_interpNom_self]
        exact (sat_withNom_of_notMem hiφ).mpr hs
      · rw [sat_withNom_neg_atNom_nom,
          TenseModel.withNom_interpNom_of_ne M hnji s, TenseModel.withNom_interpNom_self]
        exact hne.symm
    · refine .inl (h₁.left_entails M t v fun γ hγ ↦ ?_)
      rcases hγ with hγ | rfl
      · exact hL γ hγ
      · rwa [sat_neg, sat_atNom_substTVar_nom_iff]
  right_refutes M t v hsat hR := by
    rw [sat_or] at hsat
    rcases hsat with hsat | hsat
    · exact h₁.right_refutes M t v hsat hR
    · exact h₂.right_refutes M t v hsat hR

/-- Interpolant step for `negIotaT` on the right side (`i ∉ BranchNoms (L ∪ R)`). -/
lemma biasedInterp_negIotaT_right {L R : Set (Form Pred Cons Nom)} {j i : Nom} {x : ℕ}
    {φ : Form Pred Cons Nom} (hp : .neg (.atNom j (.tenseIota x φ)) ∈ R)
    (hi : i ∉ BranchNoms (L ∪ R)) {χ₁ χ₂ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j (φ.substTVar x (.nom j)))}) χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂}
      L (R ∪ {.atNom i (φ.substTVar x (.nom i)), .neg (.atNom j (.tenseAtom (.nom i)))}) χ₂) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R (χ₁.and χ₂) where
  noFreeBinders := by
    have hn1 := (Form.noFreeBinders_iff _).mp h₁.noFreeBinders
    have hn2 := (Form.noFreeBinders_iff _).mp h₂.noFreeBinders
    rw [Form.noFreeBinders_iff, Form.freeBVars_and, Form.freeTVars_and, hn1.1, hn2.1, hn1.2, hn2.2]
    exact ⟨Set.empty_union _, Set.empty_union _⟩
  preds_subset := by
    rw [Form.preds_and]
    refine Set.union_subset
      (h₁.preds_subset.trans (Set.inter_subset_inter_right _
        (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
      (h₂.preds_subset.trans (Set.inter_subset_inter_right _
        (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
    · rcases mem_branchPreds_iff.mp h with ⟨_, rfl, h0⟩
      exact mem_branchPreds_of_mem hp (by simpa using h0)
    · rcases mem_branchPreds_iff.mp h with ⟨_, rfl | rfl, h0⟩
      · exact mem_branchPreds_of_mem hp (by simpa using h0)
      · simp at h0
  consSet_subset := by
    rw [Form.consSet_and]
    refine Set.union_subset
      (h₁.consSet_subset.trans (Set.inter_subset_inter_right _
        (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
      (h₂.consSet_subset.trans (Set.inter_subset_inter_right _
        (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
    · rcases mem_branchCons_iff.mp h with ⟨_, rfl, h0⟩
      exact mem_branchCons_of_mem hp (by simpa using h0)
    · rcases mem_branchCons_iff.mp h with ⟨_, rfl | rfl, h0⟩
      · exact mem_branchCons_of_mem hp (by simpa using h0)
      · simp at h0
  fvars_subset := by
    rw [Form.fvars_and]
    refine Set.union_subset
      (h₁.fvars_subset.trans (Set.inter_subset_inter_right _
        (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
      (h₂.fvars_subset.trans (Set.inter_subset_inter_right _
        (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
    · rcases mem_branchFVars_iff.mp h with ⟨_, rfl, h0⟩
      exact mem_branchFVars_of_mem hp (by simpa using h0)
    · rcases mem_branchFVars_iff.mp h with ⟨_, rfl | rfl, h0⟩
      · exact mem_branchFVars_of_mem hp (by simpa using h0)
      · simp at h0
  noms_subset := by
    rw [Form.noms_and]
    refine Set.union_subset
      (h₁.noms_subset.trans (Set.inter_subset_inter_right _
        (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ ?_))))
      (branchNoms_right_elim_fresh hi (branchNoms_negIotaT_second_subset hp) h₂.noms_subset)
    rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h0⟩
    rw [Form.noms_neg] at h0
    exact mem_branchNoms_of_mem hp (by simpa using noms_substTVar_nom_atNom_subset h0)
  left_entails M t v hL := by
    rw [sat_and]
    exact ⟨h₁.left_entails M t v hL, h₂.left_entails M t v hL⟩
  right_refutes M t v hsat hR := by
    classical
    rw [sat_and] at hsat
    have hniota : ¬ (Sat M (M.interpNom j) (v.updateTVar x (M.interpNom j)) φ ∧
        ∀ s, Sat M s (v.updateTVar x s) φ → s = M.interpNom j) := by
      simpa [sat_neg, sat_atNom_iff, sat_tenseIota] using hR _ hp
    by_cases hj : Sat M (M.interpNom j) (v.updateTVar x (M.interpNom j)) φ
    · have hnot : ¬ ∀ s, Sat M s (v.updateTVar x s) φ → s = M.interpNom j :=
        fun huniq ↦ hniota ⟨hj, huniq⟩
      push Not at hnot
      rcases hnot with ⟨s, hs, hne⟩
      have hiL := notMem_branchNoms_left hi
      have hiR := notMem_branchNoms_right hi
      have hnji : j ≠ i := fun hje ↦ hiR (hje ▸ mem_branchNoms_of_mem hp (by simp))
      have hiφ : i ∉ φ.noms := fun hm ↦ hiR (mem_branchNoms_of_mem hp (by simp [hm]))
      have hiχ₂ : i ∉ χ₂.noms := fun hm ↦ hiL (h₂.noms_subset hm).1
      refine h₂.right_refutes (M.withNom i s) t v ((sat_withNom_of_notMem hiχ₂).mpr hsat.2) ?_
      intro δ hδ
      rcases hδ with hδ | rfl | rfl
      · exact (sat_withNom_of_notMem (notMem_noms_of_notMem_branchNoms hiR hδ)).mpr (hR δ hδ)
      · rw [sat_withNom_atNom_substTVar_nom, TenseModel.withNom_interpNom_self]
        exact (sat_withNom_of_notMem hiφ).mpr hs
      · rw [sat_withNom_neg_atNom_nom,
          TenseModel.withNom_interpNom_of_ne M hnji s, TenseModel.withNom_interpNom_self]
        exact hne.symm
    · refine h₁.right_refutes M t v hsat.1 fun δ hδ ↦ ?_
      rcases hδ with hδ | rfl
      · exact hR δ hδ
      · rwa [sat_neg, sat_atNom_substTVar_nom_iff]

end FreshOnePremise

end Papers.arxiv_2412_01484
