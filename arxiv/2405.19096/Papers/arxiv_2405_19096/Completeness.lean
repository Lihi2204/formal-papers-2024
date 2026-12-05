module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Filippo De Bortoli,
   Patrick Koopmann, "The Precise Complexity of Reasoning in $\mathcal{ALC}$ with
   $\omega$-Admissible Concrete Domains (Extended Version)", arXiv:2405.19096,
   https://arxiv.org/abs/2405.19096. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19096.TypeElimDefs

/-!
# Completeness of Type Elimination for $\mathcal{ALC}(\mathfrak{D})$

This module formalizes the completeness proof of Algorithm 1 from Section 3 (`lem:completeness`,
Claims 3 and 4, `main.tex:591-661, 996-1034`) of Borgwardt, De Bortoli, and Koopmann
(`arXiv:2405.19096`).

## Main definitions

* `augOfModel`: the augmented type $\mathfrak{t}_{\mathcal{I}}(d)$ extracted from a domain element
  $d \in \Delta^{\mathcal{I}}$ (`main.tex:606-634`).
* `modelAugSet`: the set $\mathbb{T}_{\mathcal{I}} = \{\mathfrak{t}_{\mathcal{I}}(d) \mid
  d \in \Delta^{\mathcal{I}}\}$ (`main.tex:604`).
* `aboxOfModel`: the ABox type $\mathfrak{t}_{\mathcal{A}}^{\mathcal{I}}$ extracted from a model
  $\mathcal{I}$ (`main.tex:644-655`).

## Main results

* `claim_completeness_types`: every augmented type in $\mathbb{T}_{\mathcal{I}}$ is well-formed,
  locally realizable, and patched in $\mathbb{T}_{\mathcal{I}}$ (Claim 3, `main.tex:636-638,
  996-1009`).
* `claim_completeness_abox`: $\mathfrak{t}_{\mathcal{A}}^{\mathcal{I}}$ is a valid ABox type
  with all individual types in $\mathbb{T}_{\mathcal{I}}$ (Claim 4, `main.tex:656-658, 1011-1034`).
* `lemma_completeness`: if `O` is consistent over a concrete domain satisfying `IsConcreteDomainSig`
  and `IsJEPD`, then `TypeElimAccepts O D (O.nO v)` holds (`lem:completeness`, `main.tex:591-594`).
-/

open FirstOrder FirstOrder.Language Cslib.Logic

public section

namespace Papers.arxiv_2405_19096

/-! ### Extracting Successor Elements and Augmented Types from a Model -/

section ModelExtraction

variable {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) {D : Type*} [L.Structure D]

/-- Witnessing domain elements for the role-feature paths of an existential CD-restriction
satisfied at `d`. -/
private noncomputable def cdWitness (I : Interpretation D) (d : I.Dom) {k : ℕ}
    (P : L.Relations k) (ps : Fin k → FeaturePath) : Fin k → I.Dom := by
  classical
  exact if h : d ∈ evalConcept I (.existsCD k P ps) then
    let w := ((mem_evalConcept_existsCD I P ps d).mp h).choose
    let hw := ((mem_evalConcept_existsCD I P ps d).mp h).choose_spec
    fun m =>
      match hpm : ps m with
      | .feat _ => d
      | .roleFeat r f =>
        have hpath : w m ∈ evalPath I (.roleFeat r f) d := by
          rw [← hpm]
          exact hw.1 m
        ((mem_evalPath_roleFeat I r f d (w m)).mp hpath).choose
  else fun _ => d

/-- Select the `idx`-th successor element $d_{\mathsf{idx}}$ for `d` among the $n_{\mathcal{O}}$
slots (`main.tex:610-626`). -/
private noncomputable def succElem (I : Interpretation D) (d : I.Dom) (idx : Fin (O.nO v)) :
    I.Dom := by
  classical
  exact if h1 : idx.val < O.nEx v then
    match (O.exList v)[idx.val]'(by rw [← Ontology.nEx_eq v O]; exact h1) with
    | .existsRole r C =>
      if h : d ∈ evalConcept I (.existsRole r C) then
        ((mem_evalConcept_existsRole I r C d).mp h).choose
      else d
    | _ => d
  else
    if hAr : 0 < O.nAr v then
      let q := (idx.val - O.nEx v) / O.nAr v
      let j := (idx.val - O.nEx v) % O.nAr v
      if hq : q < (O.cdList v).length then
        match (O.cdList v)[q]'hq with
        | .existsCD k P ps =>
          if hj : j < k then cdWitness I d P ps ⟨j, hj⟩ else d
        | _ => d
      else d
    else d

/-- The domain element $d_j$ assigned to index $j \in \{0, \dots, n_{\mathcal{O}}\}$ (`d` for
`j = 0`, `succElem v O I d i` for `j = i.succ`). -/
private noncomputable def elemAt (I : Interpretation D) (d : I.Dom) : Fin (O.nO v + 1) → I.Dom :=
  Fin.cases d (succElem v O I d)

private theorem elemAt_zero (I : Interpretation D) (d : I.Dom) :
    elemAt v O I d 0 = d := by
  rfl

private theorem elemAt_succ (I : Interpretation D) (d : I.Dom) (i : Fin (O.nO v)) :
    elemAt v O I d i.succ = succElem v O I d i := by
  rfl

/-- Local constraint system $\mathfrak{C}_d$ induced by `elemAt v O I d` (`main.tex:630`). -/
private def csOfModel (I : Interpretation D) (d : I.Dom) :
    ConstraintSystem L (LocalVar (O.nO v)) :=
  {c | (∀ m, (c.args m).1 ∈ O.feats) ∧
    ∃ vs : Fin c.arity → D,
      (∀ m, I.interpFeat (c.args m).1 (elemAt v O I d (c.args m).2) = some (vs m)) ∧
      Structure.RelMap c.pred vs}

/-- Successor function $\mathsf{succ}_d$ induced by `succElem v O I d` (`main.tex:632`). -/
private def succOfModel (I : Interpretation D) (d : I.Dom) : SuccFun (O.nO v) :=
  fun r => {i | r ∈ O.roles ∧ I.interpRole r d (succElem v O I d i)}

/-- The augmented type $\mathfrak{t}_{\mathcal{I}}(d)$ extracted from a domain element `d`
(`main.tex:606-634`). -/
noncomputable def augOfModel (I : Interpretation D) (d : I.Dom) : AugmentedType L (O.nO v) where
  root := typeOf O I d
  succTypes := fun i => typeOf O I (succElem v O I d i)
  cs := csOfModel v O I d
  succ := succOfModel v O I d

/-- The set $\mathbb{T}_{\mathcal{I}} := \{\mathfrak{t}_{\mathcal{I}}(d) \mid d \in
\Delta^{\mathcal{I}}\}$ (`main.tex:604`). -/
noncomputable def modelAugSet (I : Interpretation D) : Set (AugmentedType L (O.nO v)) :=
  Set.range (augOfModel v O I)

/-- ABox constraint system $\mathfrak{C}_{\mathcal{A}}^{\mathcal{I}}$ induced by `I`
(`main.tex:651`). -/
private def csAOfModel (I : Interpretation D) : ConstraintSystem L (ABoxVar (O.nO v)) :=
  {c | (∀ m, (c.args m).1 ∈ O.aboxInds ∧ (c.args m).2.1 ∈ O.feats) ∧
    ∃ vs : Fin c.arity → D,
      (∀ m, I.interpFeat (c.args m).2.1
          (elemAt v O I (I.interpInd (c.args m).1) (c.args m).2.2) = some (vs m)) ∧
      Structure.RelMap c.pred vs}

/-- The ABox type $\mathfrak{t}_{\mathcal{A}}^{\mathcal{I}}$ extracted from a model `I`
(`main.tex:644-655`). -/
noncomputable def aboxOfModel (I : Interpretation D) : ABoxType L (O.nO v) where
  aug := fun a => augOfModel v O I (I.interpInd a)
  roleAssertions := {t | t.1 ∈ O.roles ∧ t.2.1 ∈ O.aboxInds ∧ t.2.2 ∈ O.aboxInds ∧
    I.interpRole t.1 (I.interpInd t.2.1) (I.interpInd t.2.2)}
  cs := csAOfModel v O I

/-! ### Variable-Set Characterizations and Claims 3–4 -/

private theorem mem_csOfModel_vars_iff (hsig : IsConcreteDomainSig L D) (hjepd : IsJEPD L D)
    (I : Interpretation D) (d : I.Dom) (f : ℕ) (j : Fin (O.nO v + 1)) :
    (f, j) ∈ (csOfModel v O I d).vars ↔
      f ∈ O.feats ∧ (I.interpFeat f (elemAt v O I d j)).isSome := by
  rw [ConstraintSystem.mem_vars_iff]
  constructor
  · rintro ⟨c, ⟨hfeats, vs, hvs, _⟩, m, hm⟩
    have hf : f ∈ O.feats := by
      have := hfeats m
      rw [hm] at this
      exact this
    have hsome : I.interpFeat f (elemAt v O I d j) = some (vs m) := by
      have := hvs m
      rw [hm] at this
      exact this
    exact ⟨hf, by simp [hsome]⟩
  · rintro ⟨hf, hsome⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨⟨k, P₀⟩⟩ := hsig.nonemptySig
    have hk : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      subst hk0
      exact hsig.noNullary.false P₀
    rcases (isJEPD_iff.mp hjepd) k hk with hempty | hpart
    · exact False.elim (hempty.false P₀)
    obtain ⟨P, hP, _⟩ := hpart (fun _ : Fin k => x)
    let c : Constraint L (LocalVar (O.nO v)) := ⟨k, P, fun _ => (f, j)⟩
    have hc : c ∈ csOfModel v O I d := ⟨fun _ => hf, fun _ => x, fun _ => hx, hP⟩
    exact ⟨c, hc, ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩, rfl⟩

private theorem mem_csAOfModel_vars_iff (hsig : IsConcreteDomainSig L D) (hjepd : IsJEPD L D)
    (I : Interpretation D) (a f : ℕ) (j : Fin (O.nO v + 1)) :
    (a, f, j) ∈ (csAOfModel v O I).vars ↔
      a ∈ O.aboxInds ∧ f ∈ O.feats ∧
        (I.interpFeat f (elemAt v O I (I.interpInd a) j)).isSome := by
  rw [ConstraintSystem.mem_vars_iff]
  constructor
  · rintro ⟨c, ⟨hdom, vs, hvs, _⟩, m, hm⟩
    have hdm := hdom m
    rw [hm] at hdm
    have hvm := hvs m
    rw [hm] at hvm
    exact ⟨hdm.1, hdm.2, by simp [hvm]⟩
  · rintro ⟨ha, hf, hsome⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨⟨k, P₀⟩⟩ := hsig.nonemptySig
    have hk : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      subst hk0
      exact hsig.noNullary.false P₀
    rcases (isJEPD_iff.mp hjepd) k hk with hempty | hpart
    · exact False.elim (hempty.false P₀)
    obtain ⟨P, hP, _⟩ := hpart (fun _ : Fin k => x)
    let c : Constraint L (ABoxVar (O.nO v)) := ⟨k, P, fun _ => (a, f, j)⟩
    have hc : c ∈ csAOfModel v O I := ⟨fun _ => ⟨ha, hf⟩, fun _ => x, fun _ => hx, hP⟩
    exact ⟨c, hc, ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩, rfl⟩

private theorem csOfModel_isComplete (hsig : IsConcreteDomainSig L D) (hjepd : IsJEPD L D)
    (I : Interpretation D) (d : I.Dom) : (csOfModel v O I d).IsComplete := by
  rw [ConstraintSystem.isComplete_iff]
  intro k
  by_cases hk : k = 0
  · subst hk
    exact Or.inl hsig.noNullary
  · rcases (isJEPD_iff.mp hjepd) k (Nat.pos_of_ne_zero hk) with hempty | hpart
    · exact Or.inl hempty
    · right
      intro args hargs
      have hinfo : ∀ m : Fin k, (args m).1 ∈ O.feats ∧
          ∃ x : D, I.interpFeat (args m).1 (elemAt v O I d (args m).2) = some x := by
        intro m
        have hm := (mem_csOfModel_vars_iff v O hsig hjepd I d (args m).1 (args m).2).mp (hargs m)
        exact ⟨hm.1, Option.isSome_iff_exists.mp hm.2⟩
      choose hfeats hx using fun m => hinfo m
      choose vs hvs using hx
      obtain ⟨P, hP, hPuniq⟩ := hpart vs
      refine ⟨P, ⟨hfeats, vs, hvs, hP⟩, ?_⟩
      rintro P' ⟨_, vs', hvs', hP'⟩
      have heq : vs' = vs := by
        funext m
        have h1 := hvs' m
        have h2 := hvs m
        rw [h1] at h2
        exact Option.some.inj h2
      subst heq
      exact hPuniq P' hP'

private theorem csOfModel_satisfiable (hsig : IsConcreteDomainSig L D)
    (I : Interpretation D) (d : I.Dom) : (csOfModel v O I d).Satisfiable D := by
  let d₀ : D := hsig.nonemptyDomain.some
  rw [ConstraintSystem.satisfiable_iff]
  refine ⟨fun u => (I.interpFeat u.1 (elemAt v O I d u.2)).getD d₀,
    ConstraintSystem.isSolution_iff.mpr ?_⟩
  rintro c ⟨_, vs, hvs, hrel⟩
  have heq : (fun u : LocalVar (O.nO v) => (I.interpFeat u.1 (elemAt v O I d u.2)).getD d₀) ∘
      c.args = vs := by
    funext m
    simp [Function.comp_apply, hvs m]
  simpa only [heq] using hrel

private theorem isLocalSystem_augOfModel (hsig : IsConcreteDomainSig L D) (hjepd : IsJEPD L D)
    (I : Interpretation D) (d : I.Dom) :
    IsLocalSystem O (O.nO v) (typeOf O I d) (csOfModel v O I d) (succOfModel v O I d) where
  complete := csOfModel_isComplete v O hsig hjepd I d
  feats_subset u hu := ((mem_csOfModel_vars_iff v O hsig hjepd I d u.1 u.2).mp hu).1
  roles_subset r hr := by
    ext i
    simp [succOfModel, hr]
  cd_iff k P ps hcl := by
    constructor
    · intro hmem
      have hd : d ∈ evalConcept I (.existsCD k P ps) := (mem_typeOf.mp hmem).2
      have hcd_mem : .existsCD k P ps ∈ O.cdList v := (O.mem_cdList_iff v).mpr hcl
      obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hcd_mem
      have hk_le : k ≤ O.nAr v := O.arity_le_nAr v hcl
      have hk_pos : 0 < k := by
        by_contra hle
        have hk0 : k = 0 := by omega
        subst hk0
        exact hsig.noNullary.false P
      have hAr_pos : 0 < O.nAr v := lt_of_lt_of_le hk_pos hk_le
      have hq_cd : q < O.nCD v := by
        rw [Ontology.nCD_eq v O]
        exact hq_lt
      let w := ((mem_evalConcept_existsCD I P ps d).mp hd).choose
      have hw := ((mem_evalConcept_existsCD I P ps d).mp hd).choose_spec
      let idxOf : Fin k → Fin (O.nO v) := fun m =>
        ⟨O.nEx v + q * O.nAr v + m.val, by
          have hmul : (q + 1) * O.nAr v ≤ O.nCD v * O.nAr v :=
            Nat.mul_le_mul_right (O.nAr v) (Nat.succ_le_of_lt hq_cd)
          have h1 : q * O.nAr v + m.val < (q + 1) * O.nAr v := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_lt_add_left (lt_of_lt_of_le m.isLt hk_le) _
          have h2 : q * O.nAr v + m.val < O.nCD v * O.nAr v := lt_of_lt_of_le h1 hmul
          rw [Ontology.nO_eq v O]
          omega⟩
      have hsucc_eq : ∀ m : Fin k, succElem v O I d (idxOf m) = cdWitness I d P ps m := by
        intro m
        have hnot1 : ¬ (idxOf m).val < O.nEx v := by
          simp only [idxOf]
          omega
        have hsub : (idxOf m).val - O.nEx v = q * O.nAr v + m.val := by
          simp only [idxOf]
          omega
        have hdiv : ((idxOf m).val - O.nEx v) / O.nAr v = q := by
          rw [hsub, Nat.mul_comm, Nat.mul_add_div hAr_pos,
            Nat.div_eq_of_lt (lt_of_lt_of_le m.isLt hk_le), Nat.add_zero]
        have hmod : ((idxOf m).val - O.nEx v) % O.nAr v = m.val := by
          rw [hsub, Nat.mul_comm, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (lt_of_lt_of_le m.isLt hk_le)]
        unfold succElem
        simp only [hnot1, ↓reduceDIte, hAr_pos, hdiv, hmod, hq_lt, hq_eq, m.isLt, Fin.eta]
      let vs : Fin k → LocalVar (O.nO v) := fun m =>
        match ps m with
        | .feat f => (f, 0)
        | .roleFeat _ f => (f, (idxOf m).succ)
      refine ⟨vs, ⟨?_, w, ?_, hw.2⟩, ?_⟩
      · intro m
        have hf := O.feat_mem_of_existsCD hcl m
        cases hpm : ps m with
        | feat f =>
          simp only [vs, hpm]
          simpa only [hpm, FeaturePath.featName_feat] using hf
        | roleFeat r f =>
          simp only [vs, hpm]
          simpa only [hpm, FeaturePath.featName_roleFeat] using hf
      · intro m
        cases hpm : ps m with
        | feat f =>
          simp only [vs, hpm, elemAt_zero]
          have hwm := hw.1 m
          rw [hpm, mem_evalPath_feat] at hwm
          exact hwm
        | roleFeat r f =>
          simp only [vs, hpm, elemAt_succ, hsucc_eq]
          unfold cdWitness
          simp only [hd, ↓reduceDIte]
          split
          next heq => rw [hpm] at heq; cases heq
          next r' f' heq =>
            rw [hpm] at heq
            cases heq
            exact ((mem_evalPath_roleFeat I r f d (w m)).mp
              (by rw [← hpm]; exact hw.1 m)).choose_spec.2
      · intro m
        cases hpm : ps m with
        | feat f => simp [vs, hpm]
        | roleFeat r f =>
          simp only [vs, hpm]
          refine ⟨idxOf m, ⟨O.role_mem_of_existsCD hcl hpm, ?_⟩, rfl⟩
          rw [hsucc_eq]
          unfold cdWitness
          simp only [hd, ↓reduceDIte]
          split
          next heq => rw [hpm] at heq; cases heq
          next r' f' heq =>
            rw [hpm] at heq
            cases heq
            exact ((mem_evalPath_roleFeat I r f d (w m)).mp
              (by rw [← hpm]; exact hw.1 m)).choose_spec.1
    · rintro ⟨vs, ⟨_, w, hw_feat, hw_rel⟩, hmatch⟩
      rw [mem_typeOf]
      refine ⟨hcl, ?_⟩
      rw [mem_evalConcept_existsCD]
      refine ⟨w, ?_, hw_rel⟩
      intro m
      have hm := hmatch m
      have hfm : I.interpFeat (vs m).1 (elemAt v O I d (vs m).2) = some (w m) := hw_feat m
      cases hpm : ps m with
      | feat f =>
        rw [hpm] at hm
        rw [hm] at hfm
        rw [mem_evalPath_feat]
        exact hfm
      | roleFeat r f =>
        rw [hpm] at hm
        rcases hm with ⟨j, hj_succ, hvs_eq⟩
        rw [hvs_eq] at hfm
        rw [mem_evalPath_roleFeat]
        exact ⟨succElem v O I d j, hj_succ.2, hfm⟩

/-- **Claim 3** (Section 3, `main.tex:636-638, 996-1009`): every augmented type in
$\mathbb{T}_{\mathcal{I}}$ is valid, locally realizable, and patched within
$\mathbb{T}_{\mathcal{I}}$. -/
theorem claim_completeness_types (hsig : IsConcreteDomainSig L D) (hjepd : IsJEPD L D)
    {I : Interpretation D} (hmod : ModelsOntology I O) :
    (∀ t ∈ modelAugSet v O I, IsAugmentedType O (O.nO v) t) ∧
    (∀ t ∈ modelAugSet v O I,
      IsLocallyRealizable O D t ∧ SetPatches D O (modelAugSet v O I) t) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨d, rfl⟩
    exact
      { root_isType := isType_typeOf hmod d
        succ_isType := fun i => isType_typeOf hmod (succElem v O I d i)
        localSystem := isLocalSystem_augOfModel v O hsig hjepd I d }
  · rintro _ ⟨d, rfl⟩
    refine ⟨⟨csOfModel_satisfiable v O hsig I d, ?_⟩, setPatches_iff.mpr ?_⟩
    · intro r C hcl
      constructor
      · intro hmem
        have hd : d ∈ evalConcept I (.existsRole r C) := (mem_typeOf.mp hmem).2
        have hex_mem : .existsRole r C ∈ O.exList v := (O.mem_exList_iff v).mpr hcl
        obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hex_mem
        have hq_nEx : q < O.nEx v := by
          rw [Ontology.nEx_eq v O]
          exact hq_lt
        let idx : Fin (O.nO v) := ⟨q, by rw [Ontology.nO_eq v O]; omega⟩
        have hsucc_eq :
            succElem v O I d idx = ((mem_evalConcept_existsRole I r C d).mp hd).choose := by
          unfold succElem
          simp only [idx, hq_nEx, ↓reduceDIte, hq_eq, hd]
        have hspec := ((mem_evalConcept_existsRole I r C d).mp hd).choose_spec
        refine ⟨idx, ⟨O.role_mem_of_existsRole hcl, ?_⟩, mem_typeOf.mpr
          ⟨O.mem_closureM_of_existsRole hcl, ?_⟩⟩
        · simpa only [hsucc_eq] using hspec.1
        · simpa only [hsucc_eq] using hspec.2
      · rintro ⟨i, hi_succ, hi_C⟩
        change _ ∈ typeOf O I d
        rw [mem_typeOf]
        refine ⟨hcl, ?_⟩
        rw [mem_evalConcept_existsRole]
        exact ⟨succElem v O I d i, hi_succ.2, (mem_typeOf.mp hi_C).2⟩
    · intro r _ i _
      refine ⟨augOfModel v O I (succElem v O I d i), ⟨succElem v O I d i, rfl⟩,
        patches_iff.mpr ⟨rfl, ?_, ?_⟩⟩
      · let d₀ : D := hsig.nonemptyDomain.some
        let h : LocalVar (O.nO v) ⊕ LocalVar (O.nO v) → D
          | .inl u => (I.interpFeat u.1 (elemAt v O I d u.2)).getD d₀
          | .inr u => (I.interpFeat u.1 (elemAt v O I (succElem v O I d i) u.2)).getD d₀
        rw [ConstraintSystem.satisfiable_iff]
        refine ⟨h, ConstraintSystem.isSolution_iff.mpr fun c hc => ?_⟩
        rw [mergeLocal_eq] at hc
        rcases hc with hcL | hcR
        · rw [ConstraintSystem.mem_mapVars_iff] at hcL
          rcases hcL with ⟨c', ⟨_, vs, hvs, hrel⟩, rfl⟩
          have heq : h ∘ (Sum.inl ∘ c'.args) = vs := by
            funext m
            simp [Function.comp_apply, h, hvs m]
          simpa only [heq] using hrel
        · rw [ConstraintSystem.mem_mapVars_iff] at hcR
          rcases hcR with ⟨c', ⟨_, vs, hvs, hrel⟩, rfl⟩
          have heq : h ∘ (mergeRightMap i ∘ c'.args) = vs := by
            funext m
            simp only [Function.comp_apply]
            have hvm := hvs m
            rcases harg : c'.args m with ⟨f, j⟩
            rw [harg] at hvm
            revert hvm
            refine Fin.cases ?_ ?_ j
            · intro hvm
              simp only [mergeRightMap_zero, h, elemAt_succ]
              simpa only [elemAt_zero, Option.getD_some] using congrArg (fun o => o.getD d₀) hvm
            · intro j' hvm
              simp only [mergeRightMap_succ, h]
              simpa using congrArg (fun o => o.getD d₀) hvm
          simpa only [heq] using hrel
      · intro f
        change (f, i.succ) ∈ (csOfModel v O I d).vars ↔
          (f, 0) ∈ (csOfModel v O I (succElem v O I d i)).vars
        rw [mem_csOfModel_vars_iff v O hsig hjepd I d f i.succ,
          mem_csOfModel_vars_iff v O hsig hjepd I (succElem v O I d i) f 0]
        rfl

/-- **Claim 4** (Section 3, `main.tex:656-658, 1011-1034`):
$\mathfrak{t}_{\mathcal{A}}^{\mathcal{I}}$ is a valid ABox type for `O` whose individual
augmented types all belong to $\mathbb{T}_{\mathcal{I}}$. -/
theorem claim_completeness_abox (hsig : IsConcreteDomainSig L D) (hjepd : IsJEPD L D)
    {I : Interpretation D} (hmod : ModelsOntology I O) :
    IsABoxType O D (O.nO v) (aboxOfModel v O I) ∧
    ∀ a ∈ O.aboxInds, (aboxOfModel v O I).aug a ∈ modelAugSet v O I := by
  have htypes := (claim_completeness_types v O hsig hjepd hmod).1
  refine ⟨?_, fun a _ => ⟨I.interpInd a, rfl⟩⟩
  refine
    { aug_valid := fun a _ => htypes _ ⟨I.interpInd a, rfl⟩
      roleAssertions_sig := fun r a b hrab => ⟨hrab.1, hrab.2.1, hrab.2.2.1⟩
      cs_complete := by
        rw [ConstraintSystem.isComplete_iff]
        intro k
        by_cases hk : k = 0
        · subst hk
          exact Or.inl hsig.noNullary
        · rcases (isJEPD_iff.mp hjepd) k (Nat.pos_of_ne_zero hk) with hempty | hpart
          · exact Or.inl hempty
          · right
            intro args hargs
            have hinfo : ∀ m : Fin k, ((args m).1 ∈ O.aboxInds ∧ (args m).2.1 ∈ O.feats) ∧
                ∃ x : D, I.interpFeat (args m).2.1
                  (elemAt v O I (I.interpInd (args m).1) (args m).2.2) = some x := by
              intro m
              have hm := (mem_csAOfModel_vars_iff v O hsig hjepd I
                (args m).1 (args m).2.1 (args m).2.2).mp (hargs m)
              exact ⟨⟨hm.1, hm.2.1⟩, Option.isSome_iff_exists.mp hm.2.2⟩
            choose hdom hx using fun m => hinfo m
            choose vs hvs using hx
            obtain ⟨P, hP, hPuniq⟩ := hpart vs
            refine ⟨P, ⟨hdom, vs, hvs, hP⟩, ?_⟩
            rintro P' ⟨_, vs', hvs', hP'⟩
            have heq : vs' = vs := by
              funext m
              have h1 := hvs' m
              have h2 := hvs m
              rw [h1] at h2
              exact Option.some.inj h2
            subst heq
            exact hPuniq P' hP'
      cs_sat := by
        let d₀ : D := hsig.nonemptyDomain.some
        rw [ConstraintSystem.satisfiable_iff]
        refine ⟨fun u =>
          (I.interpFeat u.2.1 (elemAt v O I (I.interpInd u.1) u.2.2)).getD d₀,
          ConstraintSystem.isSolution_iff.mpr ?_⟩
        rintro c ⟨_, vs, hvs, hrel⟩
        have heq : (fun u : ABoxVar (O.nO v) =>
            (I.interpFeat u.2.1 (elemAt v O I (I.interpInd u.1) u.2.2)).getD d₀) ∘
            c.args = vs := by
          funext m
          simp [Function.comp_apply, hvs m]
        simpa only [heq] using hrel
      concept_assertions := fun C a hα =>
        mem_typeOf.mpr
          ⟨Ontology.mem_closureM_iff.mpr (Or.inl (O.mem_subconcepts_of_abox hα)),
            (modelsABoxAssertion_concept I C a).mp (hmod.abox_models _ hα)⟩
      role_assertions := fun r a b hα =>
        ⟨O.mem_roles_of_abox_role hα, O.mem_aboxInds_of_role_left hα,
          O.mem_aboxInds_of_role_right hα,
          (modelsABoxAssertion_role I r a b).mp (hmod.abox_models _ hα)⟩
      neg_existsRole := fun a _ r C b hneg hrab hCb => by
        have hnot : I.interpInd a ∉ evalConcept I (.existsRole r C) := by
          simpa only [evalConcept_neg, Set.mem_compl_iff] using (mem_typeOf.mp hneg).2
        apply hnot
        rw [mem_evalConcept_existsRole]
        exact ⟨I.interpInd b, hrab.2.2.2, (mem_typeOf.mp hCb).2⟩
      embed_local := fun a ha k P vs ⟨hfeats, vals, hvals, hrel⟩ =>
        ⟨fun m => ⟨ha, hfeats m⟩, vals, hvals, hrel⟩
      neg_existsCD := fun a _ k P ps hneg vs hmatch hcs => by
        rcases hcs with ⟨_, vals, hvals, hrel⟩
        have hnot : I.interpInd a ∉ evalConcept I (.existsCD k P ps) := by
          simpa only [evalConcept_neg, Set.mem_compl_iff] using (mem_typeOf.mp hneg).2
        apply hnot
        rw [mem_evalConcept_existsCD]
        refine ⟨vals, ?_, hrel⟩
        intro m
        have hm := hmatch m
        have hvm : I.interpFeat (vs m).2.1
            (elemAt v O I (I.interpInd (vs m).1) (vs m).2.2) = some (vals m) := hvals m
        cases hpm : ps m with
        | feat f =>
          rw [hpm] at hm
          rw [hm] at hvm
          rw [mem_evalPath_feat]
          exact hvm
        | roleFeat r f =>
          rw [hpm] at hm
          rw [mem_evalPath_roleFeat]
          rcases hm with ⟨b, hrab, hvs_eq⟩ | ⟨j, hj_succ, hvs_eq⟩
          · rw [hvs_eq] at hvm
            exact ⟨I.interpInd b, hrab.2.2.2, hvm⟩
          · rw [hvs_eq] at hvm
            exact ⟨succElem v O I (I.interpInd a) j, hj_succ.2, hvm⟩
      vars_inds := fun u hu =>
        ((mem_csAOfModel_vars_iff v O hsig hjepd I u.1 u.2.1 u.2.2).mp hu).1
      vars_agree := fun a ha f j => by
        change (a, f, j) ∈ (csAOfModel v O I).vars ↔
          (f, j) ∈ (csOfModel v O I (I.interpInd a)).vars
        rw [mem_csAOfModel_vars_iff v O hsig hjepd I a f j,
          mem_csOfModel_vars_iff v O hsig hjepd I (I.interpInd a) f j]
        exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩ }

/-- **Lemma 2 (Completeness)** (`lem:completeness`, `main.tex:591-594`): if `O` is consistent
over a concrete domain `D` satisfying `IsConcreteDomainSig` and `IsJEPD`, then Algorithm 1
accepts `O` with successor bound `O.nO v`. -/
theorem lemma_completeness (hsig : IsConcreteDomainSig L D) (hjepd : IsJEPD L D)
    (hcons : O ∈ Consistent D) :
    TypeElimAccepts O D (O.nO v) := by
  obtain ⟨I, hmod⟩ := mem_consistent_iff.mp hcons
  obtain ⟨hvalid, hclosed⟩ := claim_completeness_types v O hsig hjepd hmod
  have hsub : modelAugSet v O I ⊆ elimResult O D (O.nO v) :=
    subset_elimResult hvalid hclosed
  obtain ⟨habox, habox_mem⟩ := claim_completeness_abox v O hsig hjepd hmod
  obtain ⟨d₀⟩ := I.nonemptyDom
  rw [typeElimAccepts_iff]
  exact ⟨⟨augOfModel v O I d₀, hsub ⟨d₀, rfl⟩⟩, aboxOfModel v O I, habox,
    fun a ha => hsub (habox_mem a ha)⟩

end ModelExtraction

end Papers.arxiv_2405_19096
