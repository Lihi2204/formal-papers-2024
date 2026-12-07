module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łyczak, "First-order Logic with
   Being a Thesis Modal Operator", arXiv:2406.16133, https://arxiv.org/abs/2406.16133. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16133.Lindenbaum
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Canonical World Structures, Finite Sublanguage Reduction, and Universal Canonical Accessibility

This module constructs the variable-equality quotient setoid and single-world canonical
first-order structure associated with a maximal $\mathsf{FOL}\Box$-consistent set, proves the
$\Box$-free truth lemma on $\exists$-saturated maximal consistent sets via bound-variable
alpha-renaming, reduces arbitrary first-order signatures to finite relational sublanguages to
establish that every $\Box$-free first-order thesis belongs to $\mathsf{FOL}\Box$ without
cardinality restrictions on the signature, and proves modal invariance across maximal consistent
sets together with universality of the canonical frame accessibility relation.

## Main declarations

- `Papers.arxiv_2406_16133.exists_alpha_substitutable`: bound-variable alpha-renaming yielding a
  provably and semantically equivalent formula of equal modal depth and syntactic size in which a
  given variable is $\forall\Box$-substitutable.
- `Papers.arxiv_2406_16133.mcSetoid`, `mcWorldStructure`, `mcSingleWorld`,
  `satisfies_mcSingleWorld_iff`, `satisfies_mcSingleWorld_MC_iff`: canonical equality setoid
  $\sim_\Gamma$, quotient structure, and $\Box$-free truth lemma for $\exists$-saturated maximal
  consistent sets and worlds in $\mathcal{MC}$.
- `Papers.arxiv_2406_16133.listSubLanguage`, `ModalFOFormula.relList`, `embedFormula`,
  `card_modalFOFormula_listSubLanguage_le`, `reductStruct`, `expandStruct`,
  `embedFormula_mem_FOL_iff`, `IsThesis.embedFormula`, `fol_subset_isThesis`: finite relational
  sublanguage reduction and provability of all $\Box$-free first-order theses.
- `Papers.arxiv_2406_16133.isMaxConsistent_box_iff_of_isBoxFree`,
  `mem_MC_box_iff_of_isBoxFree`, `isMaxConsistent_dia_iff_of_isBoxFree`,
  `mem_MC_dia_iff_of_isBoxFree`, `isMaxConsistent_box_iff_of_isElemDisj`,
  `mem_MC_box_iff_of_isElemDisj`: invariance of $\Box A$, $\Diamond A$ (for $\Box$-free $A$), and
  $\Box D$ (for elementary disjunctions $D$) across maximal consistent sets and $\mathcal{MC}$.
- `Papers.arxiv_2406_16133.canonicalRel`, `canonicalRel_universal`,
  `isMaxConsistent_rel_universal`, `mem_MC_box_iff`, `isMaxConsistent_box_iff`,
  `isThesis_box_or_neg_box`: universality of canonical accessibility, invariance of $\Box A$ for
  arbitrary formulas, and syntactic decidability of modalized formulas in $\mathsf{FOL}\Box$.

## Source correspondence

- `main.tex` (`arXiv:2406.16133v2`): Abstract (line 62, provability
  of all $\Box$-free first-order theses), Section 3 (line 127, $\Box A \in \mathsf{FOL}\Box$ or
  $\neg \Box A \in \mathsf{FOL}\Box$ for every formula $A$), and Section 4
  (Lemma 3 (i)–(iii), lines 199–213; Theorem 2, lines 234–240; Lemma 6, lines 243–245; canonical
  quotient construction $\sim_\Gamma$ and $\mathcal{D}_\Gamma$, line 246). Verified under standard
  Lean axioms.
-/

public section

namespace Papers.arxiv_2406_16133

open FirstOrder FirstOrder.Language IsThesis Cardinal

universe u v w₀ w d

section AlphaRenaming

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

/-- Modal nesting depth is preserved under $\forall\BOX$-free variable substitution. -/
@[simp]
theorem ModalFOFormula.boxDepth_substFree (y x : Var) (A : ModalFOFormula L Var) :
    (A.substFree y x).boxDepth = A.boxDepth := by
  classical
  induction A with
  | rel _ _ => simp
  | equal _ _ => simp
  | neg _ ih => simp [ih]
  | imp _ _ ihA ihB => simp [ihA, ihB]
  | all z A ih =>
    by_cases h : z = x
    · subst h
      rw [ModalFOFormula.substFree_all_of_eq]
    · rw [ModalFOFormula.substFree_all_of_ne h]
      simp [ih]
  | box _ => simp

private lemma exists_alpha_substitutable_aux [Infinite Var] (z x : Var) :
    ∀ (n : ℕ) (B : ModalFOFormula L Var), B.size = n →
      ∃ B' : ModalFOFormula L Var,
        B'.boxDepth = B.boxDepth ∧ B'.size = B.size ∧ B'.IsSubstitutable z x ∧
        IsThesis (B.iff B') ∧
        ∀ (M : VariableDomainStructure.{u, v, w, d} L) (val : M.Valuation Var) (w' : M.Worlds),
          M.Satisfies val w' B ↔ M.Satisfies val w' B' := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hBn
    cases B with
    | rel R xs =>
      exact ⟨.rel R xs, rfl, rfl, trivial, iff_refl _, fun _ _ _ ↦ Iff.rfl⟩
    | equal a b =>
      exact ⟨.equal a b, rfl, rfl, trivial, iff_refl _, fun _ _ _ ↦ Iff.rfl⟩
    | box C =>
      exact ⟨.box C, rfl, rfl, trivial, iff_refl _, fun _ _ _ ↦ Iff.rfl⟩
    | neg C =>
      have hlt : C.size < n := by
        rw [← hBn, ModalFOFormula.size_neg]
        omega
      obtain ⟨C', hbd, hsz, hsub, hiff, hsat⟩ := ih C.size hlt C rfl
      refine ⟨C'.neg, by simp [hbd], by simp [hsz], hsub, neg_congr hiff, ?_⟩
      intro M val w'
      exact not_congr (hsat M val w')
    | imp C D =>
      have hltC : C.size < n := by
        rw [← hBn, ModalFOFormula.size_imp]
        omega
      have hltD : D.size < n := by
        rw [← hBn, ModalFOFormula.size_imp]
        omega
      obtain ⟨C', hbdC, hszC, hsubC, hiffC, hsatC⟩ := ih C.size hltC C rfl
      obtain ⟨D', hbdD, hszD, hsubD, hiffD, hsatD⟩ := ih D.size hltD D rfl
      refine ⟨C'.imp D', by simp [hbdC, hbdD], by simp [hszC, hszD], ⟨hsubC, hsubD⟩,
        imp_congr hiffC hiffD, ?_⟩
      intro M val w'
      exact imp_congr (hsatC M val w') (hsatD M val w')
    | all y C =>
      by_cases hyx : y = x
      · refine ⟨C.all y, rfl, rfl, ?_, iff_refl _, fun _ _ _ ↦ Iff.rfl⟩
        rw [ModalFOFormula.isSubstitutable_all]
        intro hne
        exact False.elim (hne hyx)
      · by_cases hocc : C.hasFreeOcc x
        · let S : Finset Var := C.allVars ∪ {y, x, z}
          obtain ⟨y', hy'S⟩ := Infinite.exists_notMem_finset S
          have hy'C : ¬ C.occurs y' := fun ho ↦
            hy'S (Finset.mem_union_left _ ((ModalFOFormula.mem_allVars_iff y' C).mpr ho))
          have hy'Free : ¬ C.hasFreeOcc y' :=
            fun hf ↦ hy'C (ModalFOFormula.occurs_of_hasFreeOcc hf)
          have hy'z : y' ≠ z := fun heq ↦
            hy'S (Finset.mem_union_right _ (by simp [heq]))
          have hsub_y' : C.IsSubstitutable y' y :=
            ModalFOFormula.isSubstitutable_of_not_occurs hy'C
          let Cu := C.substFree y' y
          have hno_all : ¬ (C.all y).hasFreeOcc y' := by
            rw [ModalFOFormula.hasFreeOcc_all]
            exact fun ⟨_, hf⟩ ↦ hy'Free hf
          have himp_fwd : IsThesis ((C.all y).imp (Cu.all y')) :=
            (axAll2 hno_all).mp (all_gen y' (axAll1 hsub_y'))
          have himp_bwd : IsThesis ((Cu.all y').imp (C.all y)) :=
            all_substFree_imp_all hy'Free hsub_y'
          have hiff_u : IsThesis ((C.all y).iff (Cu.all y')) :=
            iff_intro himp_fwd himp_bwd
          have hsat_u : ∀ (M : VariableDomainStructure.{u, v, w, d} L)
              (val : M.Valuation Var) (w' : M.Worlds),
              M.Satisfies val w' (C.all y) ↔ M.Satisfies val w' (Cu.all y') := by
            intro M val w'
            simp only [VariableDomainStructure.satisfies_all]
            refine forall_congr' fun a ↦ ?_
            rw [satisfies_substFree_iff (val.update y' w' a) w' y' y hsub_y',
              VariableDomainStructure.Valuation.update_self]
            refine satisfies_congr_free fun t ht ↦ ?_
            by_cases hty : t = y
            · subst hty
              simp
            · have hty' : t ≠ y' := fun heq ↦ hy'Free (heq ▸ ht)
              simp [hty, hty']
          have hCu_sz : Cu.size = C.size := ModalFOFormula.size_substFree y' y C
          have hltCu : Cu.size < n := by
            rw [hCu_sz, ← hBn, ModalFOFormula.size_all]
            omega
          obtain ⟨C', hbdC', hszC', hsubC', hiffC', hsatC'⟩ := ih Cu.size hltCu Cu rfl
          have hbdCu : Cu.boxDepth = C.boxDepth := ModalFOFormula.boxDepth_substFree y' y C
          refine ⟨C'.all y', by simp [hbdC', hbdCu], by simp [hszC', hCu_sz], ?_,
            hiff_u.iff_trans (all_congr y' hiffC'), ?_⟩
          · rw [ModalFOFormula.isSubstitutable_all]
            exact fun _ _ ↦ ⟨hy'z, hsubC'⟩
          · intro M val w'
            exact (hsat_u M val w').trans
              (forall_congr' fun a ↦ hsatC' M (val.update y' w' a) w')
        · refine ⟨C.all y, rfl, rfl, ?_, iff_refl _, fun _ _ _ ↦ Iff.rfl⟩
          rw [ModalFOFormula.isSubstitutable_all]
          exact fun _ hf ↦ False.elim (hocc hf)

/-- Bound-variable alpha-renaming: for an infinite variable type `Var`, every formula `B` is
provably and semantically equivalent to a formula `B'` of the same modal depth and syntactic size
in which `z` is $\forall\BOX$-substitutable for `x`. -/
theorem exists_alpha_substitutable [Infinite Var] (z x : Var)
    (B : ModalFOFormula L Var) :
    ∃ B' : ModalFOFormula L Var,
      B'.boxDepth = B.boxDepth ∧ B'.size = B.size ∧ B'.IsSubstitutable z x ∧
      IsThesis (B.iff B') ∧
      ∀ (M : VariableDomainStructure.{u, v, w, d} L) (val : M.Valuation Var) (w' : M.Worlds),
        M.Satisfies val w' B ↔ M.Satisfies val w' B' :=
  exists_alpha_substitutable_aux z x B.size B rfl

end AlphaRenaming

section CanonicalWorldStructure

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

private lemma mem_equal_refl {Γ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ)
    (x : Var) : ModalFOFormula.equal x x ∈ Γ :=
  hΓ.mem_of_isThesis (axId x)

private lemma mem_equal_symm {Γ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ)
    {x y : Var} (hxy : ModalFOFormula.equal x y ∈ Γ) :
    ModalFOFormula.equal y x ∈ Γ := by
  have hsub : ModalFOFormula.IsPartialFreeSubst x y
      (ModalFOFormula.equal x x : ModalFOFormula L Var) (.equal y x) :=
    ModalFOFormula.IsPartialFreeSubst.equal x x y x (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
  have hax : (((ModalFOFormula.equal x y).and (.equal x x)).imp (.equal y x)) ∈ Γ :=
    hΓ.mem_of_isThesis (axEq trivial hsub)
  have hand : ((ModalFOFormula.equal x y).and (.equal x x)) ∈ Γ :=
    (hΓ.and_mem_iff _ _).mpr ⟨hxy, mem_equal_refl hΓ x⟩
  exact ((hΓ.imp_mem_iff _ _).mp hax).resolve_left (fun hn ↦ hn hand)

private lemma mem_equal_trans {Γ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ)
    {x y z : Var} (hxy : ModalFOFormula.equal x y ∈ Γ)
    (hyz : ModalFOFormula.equal y z ∈ Γ) :
    ModalFOFormula.equal x z ∈ Γ := by
  have hyx : ModalFOFormula.equal y x ∈ Γ := mem_equal_symm hΓ hxy
  have hsub : ModalFOFormula.IsPartialFreeSubst y x
      (ModalFOFormula.equal y z : ModalFOFormula L Var) (.equal x z) :=
    ModalFOFormula.IsPartialFreeSubst.equal y z x z (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
  have hax : (((ModalFOFormula.equal y x).and (.equal y z)).imp (.equal x z)) ∈ Γ :=
    hΓ.mem_of_isThesis (axEq trivial hsub)
  have hand : ((ModalFOFormula.equal y x).and (.equal y z)) ∈ Γ :=
    (hΓ.and_mem_iff _ _).mpr ⟨hyx, hyz⟩
  exact ((hΓ.imp_mem_iff _ _).mp hax).resolve_left (fun hn ↦ hn hand)

/-- Canonical variable-equality setoid $\sim_\Gamma$ induced by a maximal
$\mathsf{FOL\BOX}$-consistent set $\Gamma$, relating `x` and `y` iff `(x = y) ∈ Γ`. -/
def mcSetoid {Γ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ) : Setoid Var where
  r x y := ModalFOFormula.equal x y ∈ Γ
  iseqv := ⟨mem_equal_refl hΓ, mem_equal_symm hΓ, mem_equal_trans hΓ⟩

/-- Two variable classes in `Quotient (mcSetoid hΓ)` are equal iff `(x = y) ∈ Γ`. -/
@[simp]
theorem mcQuotient_mk_eq_iff {Γ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ)
    (x y : Var) :
    Quotient.mk (mcSetoid hΓ) x = Quotient.mk (mcSetoid hΓ) y ↔
      ModalFOFormula.equal x y ∈ Γ := by
  exact Quotient.eq (r := mcSetoid hΓ)

/-- Canonical first-order `L`-structure on `Quotient (mcSetoid hΓ)` for a maximal
$\mathsf{FOL\BOX}$-consistent set $\Gamma$. -/
@[instance_reducible]
noncomputable def mcWorldStructure [Nonempty Var] {Γ : Set (ModalFOFormula L Var)}
    (hΓ : IsMaxConsistent Γ) : L.Structure (Quotient (mcSetoid hΓ)) where
  funMap _ _ := Quotient.mk (mcSetoid hΓ) (Classical.arbitrary Var)
  RelMap {n} R as :=
    ∃ xs : Fin n → Var,
      (∀ i, Quotient.mk (mcSetoid hΓ) (xs i) = as i) ∧ ModalFOFormula.rel R xs ∈ Γ

/-- Characterization of relation interpretation in `mcWorldStructure`. -/
theorem mcWorldStructure_relMap_iff [Nonempty Var] {Γ : Set (ModalFOFormula L Var)}
    (hΓ : IsMaxConsistent Γ) {n : ℕ} (R : L.Relations n)
    (as : Fin n → Quotient (mcSetoid hΓ)) :
    @Structure.RelMap L (Quotient (mcSetoid hΓ)) (mcWorldStructure hΓ) n R as ↔
      ∃ xs : Fin n → Var,
        (∀ i, Quotient.mk (mcSetoid hΓ) (xs i) = as i) ∧ ModalFOFormula.rel R xs ∈ Γ := by
  rfl

private lemma mem_rel_congr {Γ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ)
    {n : ℕ} (R : L.Relations n) {ys xs : Fin n → Var}
    (heq : ∀ i : Fin n, ModalFOFormula.equal (ys i) (xs i) ∈ Γ)
    (hrel : ModalFOFormula.rel R ys ∈ Γ) :
    ModalFOFormula.rel R xs ∈ Γ := by
  let zs : ℕ → Fin n → Var := fun k i ↦ if i.1 < k then xs i else ys i
  suffices hstep : ∀ k : ℕ, k ≤ n → ModalFOFormula.rel R (zs k) ∈ Γ by
    have hzn : zs n = xs := by
      funext i
      simp [zs, i.2]
    exact hzn ▸ hstep n le_rfl
  intro k hk
  induction k with
  | zero =>
    have hz0 : zs 0 = ys := by
      funext i
      simp [zs]
    exact hz0 ▸ hrel
  | succ k ih =>
    have hlt : k < n := Nat.lt_of_succ_le hk
    have hprev : ModalFOFormula.rel R (zs k) ∈ Γ := ih (Nat.le_of_lt hlt)
    let i₀ : Fin n := ⟨k, hlt⟩
    have hsub : ModalFOFormula.IsPartialFreeSubst (ys i₀) (xs i₀)
        (.rel R (zs k)) (.rel R (zs (k + 1))) := by
      refine ModalFOFormula.IsPartialFreeSubst.rel R (zs k) (zs (k + 1)) fun i ↦ ?_
      by_cases hik : i.1 = k
      · have hi : i = i₀ := Fin.ext hik
        subst hi
        right
        simp [zs, i₀]
      · left
        have hiff : i.1 < k + 1 ↔ i.1 < k :=
          ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hik, Nat.lt_succ_of_lt⟩
        simp [zs, hiff]
    have hax : (((ModalFOFormula.equal (ys i₀) (xs i₀)).and (.rel R (zs k))).imp
        (.rel R (zs (k + 1)))) ∈ Γ :=
      hΓ.mem_of_isThesis (axEq trivial hsub)
    have hand : ((ModalFOFormula.equal (ys i₀) (xs i₀)).and (.rel R (zs k))) ∈ Γ :=
      (hΓ.and_mem_iff _ _).mpr ⟨heq i₀, hprev⟩
    exact ((hΓ.imp_mem_iff _ _).mp hax).resolve_left (fun hn ↦ hn hand)

/-- Congruence of relation interpretation in `mcWorldStructure`: a tuple of equivalence classes
satisfies `R` iff the atomic formula holds in $\Gamma$, independent of representatives. -/
@[simp]
theorem mcWorldStructure_relMap_mk_iff [Nonempty Var] {Γ : Set (ModalFOFormula L Var)}
    (hΓ : IsMaxConsistent Γ) {n : ℕ} (R : L.Relations n) (xs : Fin n → Var) :
    @Structure.RelMap L (Quotient (mcSetoid hΓ)) (mcWorldStructure hΓ) n R
      (fun i ↦ Quotient.mk (mcSetoid hΓ) (xs i)) ↔
      ModalFOFormula.rel R xs ∈ Γ := by
  rw [mcWorldStructure_relMap_iff]
  constructor
  · rintro ⟨ys, hys, hrel⟩
    refine mem_rel_congr hΓ R (fun i ↦ ?_) hrel
    exact (mcQuotient_mk_eq_iff hΓ (ys i) (xs i)).mp (hys i)
  · intro hrel
    exact ⟨xs, fun _ ↦ rfl, hrel⟩

/-- Single-world variable-domain structure induced by `mcWorldStructure hΓ`. -/
noncomputable abbrev mcSingleWorld [Nonempty Var] {Γ : Set (ModalFOFormula L Var)}
    (hΓ : IsMaxConsistent Γ) : VariableDomainStructure.{u, v, 0, w₀} L :=
  @VariableDomainStructure.ofStructure L (Quotient (mcSetoid hΓ))
    ⟨Quotient.mk (mcSetoid hΓ) (Classical.arbitrary Var)⟩
    (mcWorldStructure hΓ)

/-- Canonical valuation sending each variable `x` at the unique world to its `mcSetoid`
equivalence class. -/
abbrev mcSingleValuation [Nonempty Var] {Γ : Set (ModalFOFormula L Var)}
    (hΓ : IsMaxConsistent Γ) : (mcSingleWorld hΓ).Valuation Var :=
  fun x _ ↦ Quotient.mk (mcSetoid hΓ) x

private lemma satisfies_mcSingleWorld_aux [Infinite Var] {Γ : Set (ModalFOFormula L Var)}
    (hΓ : IsMaxConsistent Γ) (hsat : IsExistsSaturated Γ) :
    ∀ (n : ℕ) (A : ModalFOFormula L Var), A.size = n → A.IsBoxFree →
      ((mcSingleWorld hΓ).Satisfies (mcSingleValuation hΓ) PUnit.unit A ↔ A ∈ Γ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hAn hbf
    cases A with
    | rel R xs =>
      exact mcWorldStructure_relMap_mk_iff hΓ R xs
    | equal x y =>
      exact mcQuotient_mk_eq_iff hΓ x y
    | neg B =>
      have hlt : B.size < n := by
        rw [← hAn, ModalFOFormula.size_neg]
        omega
      change ¬ (mcSingleWorld hΓ).Satisfies (mcSingleValuation hΓ) PUnit.unit B ↔ B.neg ∈ Γ
      rw [ih B.size hlt B rfl hbf]
      have hmem := hΓ.mem_iff_neg_not_mem B
      tauto
    | imp B C =>
      have hltB : B.size < n := by
        rw [← hAn, ModalFOFormula.size_imp]
        omega
      have hltC : C.size < n := by
        rw [← hAn, ModalFOFormula.size_imp]
        omega
      change ((mcSingleWorld hΓ).Satisfies (mcSingleValuation hΓ) PUnit.unit B →
        (mcSingleWorld hΓ).Satisfies (mcSingleValuation hΓ) PUnit.unit C) ↔ B.imp C ∈ Γ
      rw [ih B.size hltB B rfl hbf.1, ih C.size hltC C rfl hbf.2, hΓ.imp_mem_iff]
      tauto
    | all x B =>
      let M₀ := mcSingleWorld hΓ
      let v₀ := mcSingleValuation hΓ
      change (∀ a : M₀.Dom PUnit.unit, M₀.Satisfies (v₀.update x PUnit.unit a) PUnit.unit B) ↔
        B.all x ∈ Γ
      constructor
      · intro hall
        by_contra hnall
        have hnegAll : (B.all x).neg ∈ Γ := by
          have hm := hΓ.mem_iff_neg_not_mem (B.all x)
          tauto
        have hsat' := hsat
        rw [isExistsSaturated_def] at hsat'
        obtain ⟨y, hsub, hnegSub⟩ := hsat' x B hnegAll
        have hnSub : B.substFree y x ∉ Γ :=
          fun hm ↦ ((hΓ.mem_iff_neg_not_mem _).mp hm) hnegSub
        have hltSub : (B.substFree y x).size < n := by
          rw [ModalFOFormula.size_substFree, ← hAn, ModalFOFormula.size_all]
          omega
        have hbfSub : (B.substFree y x).IsBoxFree :=
          (ModalFOFormula.isBoxFree_substFree y x B).mpr hbf
        have hnsat : ¬ M₀.Satisfies v₀ PUnit.unit (B.substFree y x) :=
          fun hs ↦ hnSub ((ih _ hltSub _ rfl hbfSub).mp hs)
        have hsatSub : M₀.Satisfies v₀ PUnit.unit (B.substFree y x) :=
          (satisfies_substFree_iff v₀ PUnit.unit y x hsub).mpr
            (hall (Quotient.mk (mcSetoid hΓ) y))
        exact hnsat hsatSub
      · intro hall a
        refine Quotient.inductionOn a fun z ↦ ?_
        obtain ⟨B', hbd', hsz', hsub', hiff', heqv⟩ :=
          exists_alpha_substitutable.{u, v, w₀, 0, w₀} z x B
        have hbf' : B'.IsBoxFree := by
          rw [← ModalFOFormula.boxDepth_eq_zero_iff, hbd', ModalFOFormula.boxDepth_eq_zero_iff]
          exact hbf
        have hall' : B'.all x ∈ Γ :=
          ((hΓ.iff_mem_iff _ _).mp (hΓ.mem_of_isThesis (all_congr x hiff'))).mp hall
        have hax1 : ((B'.all x).imp (B'.substFree z x)) ∈ Γ :=
          hΓ.mem_of_isThesis (axAll1 hsub')
        have hmemSub : B'.substFree z x ∈ Γ :=
          ((hΓ.imp_mem_iff _ _).mp hax1).resolve_left (fun hn ↦ hn hall')
        have hltSub : (B'.substFree z x).size < n := by
          rw [ModalFOFormula.size_substFree, hsz', ← hAn, ModalFOFormula.size_all]
          omega
        have hbfSub : (B'.substFree z x).IsBoxFree :=
          (ModalFOFormula.isBoxFree_substFree z x B').mpr hbf'
        have hsatSub : M₀.Satisfies v₀ PUnit.unit (B'.substFree z x) :=
          (ih _ hltSub _ rfl hbfSub).mpr hmemSub
        have hsatB' : M₀.Satisfies (v₀.update x PUnit.unit (v₀ z PUnit.unit)) PUnit.unit B' :=
          (satisfies_substFree_iff v₀ PUnit.unit z x hsub').mp hsatSub
        exact (heqv M₀ (v₀.update x PUnit.unit (v₀ z PUnit.unit)) PUnit.unit).mpr hsatB'
    | box _ =>
      exact False.elim hbf

/-- Single-world $\BOX$-free truth lemma: for an $\exists$-saturated maximal
$\mathsf{FOL\BOX}$-consistent set $\Gamma$ over an infinite variable type, a $\BOX$-free formula
holds in `mcSingleWorld hΓ` under `mcSingleValuation hΓ` iff it belongs to $\Gamma$. -/
theorem satisfies_mcSingleWorld_iff [Infinite Var] {Γ : Set (ModalFOFormula L Var)}
    (hΓ : IsMaxConsistent Γ) (hsat : IsExistsSaturated Γ)
    {A : ModalFOFormula L Var} (hbf : A.IsBoxFree) :
    (mcSingleWorld hΓ).Satisfies (mcSingleValuation hΓ) PUnit.unit A ↔ A ∈ Γ :=
  satisfies_mcSingleWorld_aux hΓ hsat A.size A rfl hbf

/-- Single-world $\BOX$-free truth lemma specialized to canonical worlds $\Gamma \in \mathcal{MC}$
over an infinite variable type. -/
theorem satisfies_mcSingleWorld_MC_iff [Infinite Var] (Γ : MC L Var)
    {A : ModalFOFormula L Var} (hbf : A.IsBoxFree) :
    (mcSingleWorld Γ.2.1).Satisfies (mcSingleValuation Γ.2.1) PUnit.unit A ↔ A ∈ Γ.1 :=
  satisfies_mcSingleWorld_iff Γ.2.1 Γ.2.2 hbf

end CanonicalWorldStructure

section SublanguageReduction

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

/-- Small relational first-order sublanguage indexed by a list `rs` of relation symbols of `L`,
living in `FirstOrder.Language.{0, 0}` with empty function signature. -/
abbrev listSubLanguage (rs : List (Σ n : ℕ, L.Relations n)) : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations n := { i : Fin rs.length // (rs.get i).1 = n }

/-- List of all `(arity, relation)` pairs occurring anywhere in a formula of
$\mathcal{L}(\forall, \BOX)$. -/
def ModalFOFormula.relList : ModalFOFormula L Var → List (Σ n : ℕ, L.Relations n)
  | @ModalFOFormula.rel _ _ n R _ => [⟨n, R⟩]
  | .equal _ _ => []
  | .neg A => A.relList
  | .imp A B => A.relList ++ B.relList
  | .all _ A => A.relList
  | .box A => A.relList

@[simp]
theorem ModalFOFormula.relList_rel {n : ℕ} (R : L.Relations n) (xs : Fin n → Var) :
    (ModalFOFormula.rel R xs : ModalFOFormula L Var).relList = [⟨n, R⟩] := by rfl

@[simp]
theorem ModalFOFormula.relList_equal (x y : Var) :
    (ModalFOFormula.equal x y : ModalFOFormula L Var).relList = [] := by rfl

@[simp]
theorem ModalFOFormula.relList_neg (A : ModalFOFormula L Var) :
    A.neg.relList = A.relList := by rfl

@[simp]
theorem ModalFOFormula.relList_imp (A B : ModalFOFormula L Var) :
    (A.imp B).relList = A.relList ++ B.relList := by rfl

@[simp]
theorem ModalFOFormula.relList_all (x : Var) (A : ModalFOFormula L Var) :
    (A.all x).relList = A.relList := by rfl

@[simp]
theorem ModalFOFormula.relList_box (A : ModalFOFormula L Var) :
    A.box.relList = A.relList := by rfl

/-- Syntactic embedding of formulas from `listSubLanguage rs` into `L`. -/
def embedFormula (rs : List (Σ n : ℕ, L.Relations n)) :
    ModalFOFormula (listSubLanguage rs) Var → ModalFOFormula L Var
  | .rel r xs => .rel (r.2 ▸ (rs.get r.1).2) xs
  | .equal x y => .equal x y
  | .neg A => (embedFormula rs A).neg
  | .imp A B => (embedFormula rs A).imp (embedFormula rs B)
  | .all x A => (embedFormula rs A).all x
  | .box A => (embedFormula rs A).box

@[simp]
theorem embedFormula_rel (rs : List (Σ n : ℕ, L.Relations n)) {n : ℕ}
    (r : (listSubLanguage rs).Relations n) (xs : Fin n → Var) :
    embedFormula rs (ModalFOFormula.rel r xs) = .rel (r.2 ▸ (rs.get r.1).2) xs := by rfl

@[simp]
theorem embedFormula_equal (rs : List (Σ n : ℕ, L.Relations n)) (x y : Var) :
    embedFormula rs (ModalFOFormula.equal x y : ModalFOFormula (listSubLanguage rs) Var) =
      .equal x y := by rfl

@[simp]
theorem embedFormula_neg (rs : List (Σ n : ℕ, L.Relations n))
    (A : ModalFOFormula (listSubLanguage rs) Var) :
    embedFormula rs A.neg = (embedFormula rs A).neg := by rfl

@[simp]
theorem embedFormula_imp (rs : List (Σ n : ℕ, L.Relations n))
    (A B : ModalFOFormula (listSubLanguage rs) Var) :
    embedFormula rs (A.imp B) = (embedFormula rs A).imp (embedFormula rs B) := by rfl

@[simp]
theorem embedFormula_all (rs : List (Σ n : ℕ, L.Relations n)) (x : Var)
    (A : ModalFOFormula (listSubLanguage rs) Var) :
    embedFormula rs (A.all x) = (embedFormula rs A).all x := by rfl

@[simp]
theorem embedFormula_box (rs : List (Σ n : ℕ, L.Relations n))
    (A : ModalFOFormula (listSubLanguage rs) Var) :
    embedFormula rs A.box = (embedFormula rs A).box := by rfl

@[simp]
theorem embedFormula_dia (rs : List (Σ n : ℕ, L.Relations n))
    (A : ModalFOFormula (listSubLanguage rs) Var) :
    embedFormula rs A.dia = (embedFormula rs A).dia := by
  rw [ModalFOFormula.dia_def, ModalFOFormula.dia_def]
  simp

@[simp]
theorem embedFormula_or (rs : List (Σ n : ℕ, L.Relations n))
    (A B : ModalFOFormula (listSubLanguage rs) Var) :
    embedFormula rs (A.or B) = (embedFormula rs A).or (embedFormula rs B) := by
  rw [ModalFOFormula.or_def, ModalFOFormula.or_def]
  simp

@[simp]
theorem embedFormula_and (rs : List (Σ n : ℕ, L.Relations n))
    (A B : ModalFOFormula (listSubLanguage rs) Var) :
    embedFormula rs (A.and B) = (embedFormula rs A).and (embedFormula rs B) := by
  rw [ModalFOFormula.and_def, ModalFOFormula.and_def]
  simp

@[simp]
theorem embedFormula_iff (rs : List (Σ n : ℕ, L.Relations n))
    (A B : ModalFOFormula (listSubLanguage rs) Var) :
    embedFormula rs (A.iff B) = (embedFormula rs A).iff (embedFormula rs B) := by
  rw [ModalFOFormula.iff_def, ModalFOFormula.iff_def]
  simp

@[simp]
theorem isBoxFree_embedFormula (rs : List (Σ n : ℕ, L.Relations n))
    (A : ModalFOFormula (listSubLanguage rs) Var) :
    (embedFormula rs A).IsBoxFree ↔ A.IsBoxFree := by
  induction A with
  | rel _ _ => simp
  | equal _ _ => simp
  | neg _ ih => exact ih
  | imp _ _ ih1 ih2 => simp [ih1, ih2]
  | all _ _ ih => exact ih
  | box _ => simp

@[simp]
theorem hasFreeOcc_embedFormula (rs : List (Σ n : ℕ, L.Relations n)) (x : Var)
    (A : ModalFOFormula (listSubLanguage rs) Var) :
    (embedFormula rs A).hasFreeOcc x ↔ A.hasFreeOcc x := by
  induction A with
  | rel _ _ => simp
  | equal _ _ => simp
  | neg _ ih => exact ih
  | imp _ _ ih1 ih2 => simp [ih1, ih2]
  | all _ _ ih => simp [ih]
  | box _ => simp

@[simp]
theorem isSubstitutable_embedFormula (rs : List (Σ n : ℕ, L.Relations n)) (y x : Var)
    (A : ModalFOFormula (listSubLanguage rs) Var) :
    (embedFormula rs A).IsSubstitutable y x ↔ A.IsSubstitutable y x := by
  induction A with
  | rel _ _ => simp
  | equal _ _ => simp
  | neg _ ih => exact ih
  | imp _ _ ih1 ih2 => simp [ih1, ih2]
  | all _ _ ih => simp [ih]
  | box _ => simp

theorem substFree_embedFormula (rs : List (Σ n : ℕ, L.Relations n)) (y x : Var)
    (A : ModalFOFormula (listSubLanguage rs) Var) :
    (embedFormula rs A).substFree y x = embedFormula rs (A.substFree y x) := by
  classical
  induction A with
  | rel _ _ => rfl
  | equal _ _ => rfl
  | neg _ ih => simp [ih]
  | imp _ _ ih1 ih2 => simp [ih1, ih2]
  | all z A ih =>
    by_cases h : z = x
    · subst h
      rw [ModalFOFormula.substFree_all_of_eq, embedFormula_all,
        ModalFOFormula.substFree_all_of_eq]
    · rw [ModalFOFormula.substFree_all_of_ne h, embedFormula_all,
        ModalFOFormula.substFree_all_of_ne h, embedFormula_all, ih]
  | box _ => rfl

private lemma sigma_rel_eq_of_cast_eq {n : ℕ} {p q : Σ m : ℕ, L.Relations m}
    (hp : p.1 = n) (hq : q.1 = n) (heq : (hp ▸ p.2 : L.Relations n) = hq ▸ q.2) :
    p = q := by
  rcases p with ⟨m₁, R₁⟩
  rcases q with ⟨m₂, R₂⟩
  cases hp
  cases hq
  dsimp only at heq
  rw [heq]

private lemma listSubLanguage_rel_inj {rs : List (Σ n : ℕ, L.Relations n)} (hrs : rs.Nodup)
    {n : ℕ} {r₁ r₂ : (listSubLanguage rs).Relations n}
    (heq : (r₁.2 ▸ (rs.get r₁.1).2 : L.Relations n) = r₂.2 ▸ (rs.get r₂.1).2) :
    r₁ = r₂ := by
  have hget : rs.get r₁.1 = rs.get r₂.1 := sigma_rel_eq_of_cast_eq r₁.2 r₂.2 heq
  exact Subtype.ext ((List.Nodup.get_inj_iff hrs).mp hget)

/-- When `rs` has no duplicate entries, `embedFormula rs` is injective. -/
theorem embedFormula_injective {rs : List (Σ n : ℕ, L.Relations n)} (hrs : rs.Nodup) :
    Function.Injective (embedFormula rs (Var := Var)) := by
  intro A B heq
  induction A generalizing B with
  | rel r₁ xs₁ =>
    cases B with
    | rel r₂ xs₂ =>
      simp only [embedFormula_rel, ModalFOFormula.rel.injEq] at heq
      rcases heq with ⟨hn, hR, hxs⟩
      subst hn
      have hr : r₁ = r₂ := listSubLanguage_rel_inj hrs (eq_of_heq hR)
      have hx : xs₁ = xs₂ := eq_of_heq hxs
      rw [hr, hx]
    | _ => simp at heq
  | equal x₁ y₁ =>
    cases B <;> simp_all
  | neg A ih =>
    cases B with
    | neg B =>
      simp only [embedFormula_neg, ModalFOFormula.neg.injEq] at heq
      rw [ih heq]
    | _ => simp at heq
  | imp A₁ A₂ ih1 ih2 =>
    cases B with
    | imp B₁ B₂ =>
      simp only [embedFormula_imp, ModalFOFormula.imp.injEq] at heq
      rw [ih1 heq.1, ih2 heq.2]
    | _ => simp at heq
  | all x₁ A ih =>
    cases B with
    | all x₂ B =>
      simp only [embedFormula_all, ModalFOFormula.all.injEq] at heq
      rw [heq.1, ih heq.2]
    | _ => simp at heq
  | box A ih =>
    cases B with
    | box B =>
      simp only [embedFormula_box, ModalFOFormula.box.injEq] at heq
      rw [ih heq]
    | _ => simp at heq

private lemma sigma_rel_snd_cast {n : ℕ} {p : Σ m : ℕ, L.Relations m} {R : L.Relations n}
    (hp : p = ⟨n, R⟩) (hfst : p.1 = n) :
    (hfst ▸ p.2 : L.Relations n) = R := by
  subst hp
  cases hfst
  rfl

/-- Every formula of `L` whose relation symbols all appear in `rs` has a preimage in
`listSubLanguage rs` under `embedFormula rs`. -/
theorem exists_preimage_embedFormula {rs : List (Σ n : ℕ, L.Relations n)}
    {A : ModalFOFormula L Var} (hA : ∀ p ∈ A.relList, p ∈ rs) :
    ∃ A₀ : ModalFOFormula (listSubLanguage rs) Var, embedFormula rs A₀ = A := by
  induction A with
  | @rel n R xs =>
    have hmem : (⟨n, R⟩ : Σ m : ℕ, L.Relations m) ∈ rs :=
      hA ⟨n, R⟩ (by simp)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have hfst : (rs.get i).1 = n := congrArg Sigma.fst hi
    refine ⟨.rel ⟨i, hfst⟩ xs, ?_⟩
    simp only [embedFormula_rel]
    rw [sigma_rel_snd_cast hi hfst]
  | equal x y =>
    exact ⟨.equal x y, rfl⟩
  | neg A ih =>
    obtain ⟨A₀, rfl⟩ := ih hA
    exact ⟨A₀.neg, rfl⟩
  | imp A B ihA ihB =>
    rw [ModalFOFormula.relList_imp] at hA
    obtain ⟨A₀, rfl⟩ := ihA (fun p hp ↦ hA p (List.mem_append_left _ hp))
    obtain ⟨B₀, rfl⟩ := ihB (fun p hp ↦ hA p (List.mem_append_right _ hp))
    exact ⟨A₀.imp B₀, rfl⟩
  | all x A ih =>
    obtain ⟨A₀, rfl⟩ := ih hA
    exact ⟨A₀.all x, rfl⟩
  | box A ih =>
    obtain ⟨A₀, rfl⟩ := ih hA
    exact ⟨A₀.box, rfl⟩

private def polishEncode (rs : List (Σ n : ℕ, L.Relations n)) :
    ModalFOFormula (listSubLanguage rs) Var → List (ℕ × Option Var)
  | .box A => (0, none) :: polishEncode rs A
  | .equal x y => [(1, some x), (1, some y)]
  | .neg A => (2, none) :: polishEncode rs A
  | .imp A B => (3, none) :: (polishEncode rs A ++ polishEncode rs B)
  | .all x A => (4, some x) :: polishEncode rs A
  | .rel r xs => (r.1.1 + 5, none) :: List.ofFn (fun i ↦ (0, some (xs i)))

private lemma polishEncode_append_inj (rs : List (Σ n : ℕ, L.Relations n)) :
    ∀ (A B : ModalFOFormula (listSubLanguage rs) Var)
      (rest₁ rest₂ : List (ℕ × Option Var)),
      polishEncode rs A ++ rest₁ = polishEncode rs B ++ rest₂ →
      A = B ∧ rest₁ = rest₂ := by
  intro A
  induction A with
  | box A ih =>
    intro B rest₁ rest₂ heq
    cases B with
    | box B =>
      simp only [polishEncode, List.cons_append, List.cons.injEq, true_and] at heq
      obtain ⟨rfl, rfl⟩ := ih B rest₁ rest₂ heq
      exact ⟨rfl, rfl⟩
    | _ => simp [polishEncode] at heq
  | equal x₁ y₁ =>
    intro B rest₁ rest₂ heq
    cases B with
    | equal x₂ y₂ =>
      simp only [polishEncode, List.cons_append, List.nil_append, List.cons.injEq,
        Prod.mk.injEq, Option.some.injEq, true_and] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | _ => simp [polishEncode] at heq
  | neg A ih =>
    intro B rest₁ rest₂ heq
    cases B with
    | neg B =>
      simp only [polishEncode, List.cons_append, List.cons.injEq, true_and] at heq
      obtain ⟨rfl, rfl⟩ := ih B rest₁ rest₂ heq
      exact ⟨rfl, rfl⟩
    | _ => simp [polishEncode] at heq
  | imp A₁ A₂ ih1 ih2 =>
    intro B rest₁ rest₂ heq
    cases B with
    | imp B₁ B₂ =>
      simp only [polishEncode, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at heq
      obtain ⟨rfl, htail⟩ := ih1 B₁ (polishEncode rs A₂ ++ rest₁)
        (polishEncode rs B₂ ++ rest₂) heq
      obtain ⟨rfl, rfl⟩ := ih2 B₂ rest₁ rest₂ htail
      exact ⟨rfl, rfl⟩
    | _ => simp [polishEncode] at heq
  | all x₁ A ih =>
    intro B rest₁ rest₂ heq
    cases B with
    | all x₂ B =>
      simp only [polishEncode, List.cons_append, List.cons.injEq, Prod.mk.injEq,
        Option.some.injEq, true_and] at heq
      rcases heq with ⟨rfl, htail⟩
      obtain ⟨rfl, rfl⟩ := ih B rest₁ rest₂ htail
      exact ⟨rfl, rfl⟩
    | _ => simp [polishEncode] at heq
  | @rel n₁ r₁ xs₁ =>
    intro B rest₁ rest₂ heq
    cases B with
    | @rel n₂ r₂ xs₂ =>
      simp only [polishEncode, List.cons_append, List.cons.injEq, Prod.mk.injEq,
        and_true] at heq
      rcases heq with ⟨hidx, htail⟩
      have hfin : r₁.1 = r₂.1 := Fin.ext (by omega)
      have hn : n₁ = n₂ :=
        r₁.2.symm.trans ((congrArg (fun idx ↦ (rs.get idx).1) hfin).trans r₂.2)
      subst hn
      have hr : r₁ = r₂ := Subtype.ext hfin
      subst hr
      have hlen : (List.ofFn fun i : Fin n₁ ↦ (0, some (xs₁ i))).length =
          (List.ofFn fun i : Fin n₁ ↦ (0, some (xs₂ i))).length := by
        simp
      obtain ⟨hfn, rfl⟩ := List.append_inj htail hlen
      have hxs : xs₁ = xs₂ := by
        funext i
        have hi := congrArg (fun f : Fin n₁ → ℕ × Option Var ↦ f i) (List.ofFn_inj.mp hfn)
        simpa using hi
      subst hxs
      exact ⟨rfl, rfl⟩
    | _ => simp [polishEncode] at heq

/-- Over an infinite variable type `Var`, the formula set of `listSubLanguage rs` has cardinality
at most `#Var`. -/
theorem card_modalFOFormula_listSubLanguage_le [Infinite Var]
    (rs : List (Σ n : ℕ, L.Relations n)) :
    #(ModalFOFormula (listSubLanguage rs) Var) ≤ Cardinal.lift.{0} (#Var) := by
  rw [Cardinal.lift_uzero]
  have hinj : Function.Injective (polishEncode rs (Var := Var)) := fun A B h ↦
    (polishEncode_append_inj rs A B [] [] (by simpa using h)).1
  have hle1 : #(ModalFOFormula (listSubLanguage rs) Var) ≤ #(List (ℕ × Option Var)) :=
    Cardinal.mk_le_of_injective hinj
  have hlist : #(List (ℕ × Option Var)) = #(ℕ × Option Var) :=
    Cardinal.mk_list_eq_mk (ℕ × Option Var)
  have hc : ℵ₀ ≤ #Var := Cardinal.aleph0_le_mk Var
  have hopt : #(Option Var) ≤ #Var := by
    rw [Cardinal.mk_option]
    exact Cardinal.add_le_of_le hc le_rfl (Cardinal.one_le_aleph0.trans hc)
  have hprod : #(ℕ × Option Var) ≤ #Var := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    exact Cardinal.mul_le_of_le hc hc hopt
  exact (hle1.trans_eq hlist).trans hprod

/-- Reduct of an `L`-structure on `M` to `listSubLanguage rs`. -/
@[instance_reducible]
def reductStruct (rs : List (Σ n : ℕ, L.Relations n)) (M : Type d) [L.Structure M] :
    (listSubLanguage rs).Structure M where
  funMap f := PEmpty.elim f
  RelMap r xs := @Structure.RelMap L M _ _ (r.2 ▸ (rs.get r.1).2) xs

/-- Characterization of relation interpretation in `reductStruct`. -/
@[simp]
theorem reductStruct_relMap_iff (rs : List (Σ n : ℕ, L.Relations n)) (M : Type d)
    [L.Structure M] {n : ℕ} (r : (listSubLanguage rs).Relations n) (xs : Fin n → M) :
    @Structure.RelMap (listSubLanguage rs) M (reductStruct rs M) n r xs ↔
      @Structure.RelMap L M _ n (r.2 ▸ (rs.get r.1).2) xs := by rfl

/-- Expansion of a `(listSubLanguage rs)`-structure on a nonempty carrier `M` to an
`L`-structure, interpreting relations outside `rs` as empty. -/
@[instance_reducible]
noncomputable def expandStruct (rs : List (Σ n : ℕ, L.Relations n)) (M : Type d) [Nonempty M]
    [(listSubLanguage rs).Structure M] : L.Structure M where
  funMap _ _ := Classical.arbitrary M
  RelMap {n} R xs :=
    ∃ r : (listSubLanguage rs).Relations n,
      r.2 ▸ (rs.get r.1).2 = R ∧ @Structure.RelMap (listSubLanguage rs) M _ n r xs

/-- Characterization of relation interpretation in `expandStruct`. -/
theorem expandStruct_relMap_iff (rs : List (Σ n : ℕ, L.Relations n)) (M : Type d) [Nonempty M]
    [(listSubLanguage rs).Structure M] {n : ℕ} (R : L.Relations n) (xs : Fin n → M) :
    @Structure.RelMap L M (expandStruct rs M) n R xs ↔
      ∃ r : (listSubLanguage rs).Relations n,
        r.2 ▸ (rs.get r.1).2 = R ∧ @Structure.RelMap (listSubLanguage rs) M _ n r xs := by rfl

/-- When `rs` is duplicate-free, `expandStruct` preserves every relation symbol in `rs`. -/
theorem expandStruct_relMap_embed_iff {rs : List (Σ n : ℕ, L.Relations n)} (hrs : rs.Nodup)
    (M : Type d) [Nonempty M] [(listSubLanguage rs).Structure M] {n : ℕ}
    (r : (listSubLanguage rs).Relations n) (xs : Fin n → M) :
    @Structure.RelMap L M (expandStruct rs M) n (r.2 ▸ (rs.get r.1).2) xs ↔
      @Structure.RelMap (listSubLanguage rs) M _ n r xs := by
  rw [expandStruct_relMap_iff]
  constructor
  · rintro ⟨r', heq, hrel⟩
    have hr : r' = r := listSubLanguage_rel_inj hrs heq
    exact hr ▸ hrel
  · intro hrel
    exact ⟨r, rfl, hrel⟩

/-- Worldwise reduct of a variable-domain `L`-structure to `listSubLanguage rs`. -/
abbrev reductVDS (rs : List (Σ n : ℕ, L.Relations n))
    (B : VariableDomainStructure.{u, v, w, d} L) :
    VariableDomainStructure.{0, 0, w, d} (listSubLanguage rs) where
  Worlds := B.Worlds
  worldsNonempty := B.worldsNonempty
  Dom := B.Dom
  domNonempty := B.domNonempty
  struct w' := @reductStruct L rs (B.Dom w') (B.struct w')

/-- Satisfaction in `reductVDS rs B` coincides with satisfaction of `embedFormula rs` in `B`. -/
@[simp]
theorem satisfies_reductVDS_iff (rs : List (Σ n : ℕ, L.Relations n))
    (B : VariableDomainStructure.{u, v, w, d} L) (val : B.Valuation Var) (w' : B.Worlds)
    (C₀ : ModalFOFormula (listSubLanguage rs) Var) :
    (reductVDS rs B).Satisfies val w' C₀ ↔ B.Satisfies val w' (embedFormula rs C₀) := by
  induction C₀ generalizing val w' with
  | rel r xs => rfl
  | equal x y => rfl
  | neg _ ih => simp [ih]
  | imp _ _ ih1 ih2 => simp [ih1, ih2]
  | all x _ ih =>
    simp only [VariableDomainStructure.satisfies_all, embedFormula_all]
    exact forall_congr' fun a ↦ ih _ w'
  | box _ ih =>
    simp only [VariableDomainStructure.satisfies_box, embedFormula_box]
    exact forall₂_congr fun val' w'' ↦ ih val' w''

/-- Worldwise expansion of a variable-domain `(listSubLanguage rs)`-structure to `L`. -/
noncomputable abbrev expandVDS (rs : List (Σ n : ℕ, L.Relations n))
    (B₀ : VariableDomainStructure.{0, 0, w, d} (listSubLanguage rs)) :
    VariableDomainStructure.{u, v, w, d} L where
  Worlds := B₀.Worlds
  worldsNonempty := B₀.worldsNonempty
  Dom := B₀.Dom
  domNonempty := B₀.domNonempty
  struct w' := @expandStruct L rs (B₀.Dom w') (B₀.domNonempty w') (B₀.struct w')

/-- When `rs` is duplicate-free, satisfaction of `embedFormula rs C₀` in `expandVDS rs B₀`
coincides with satisfaction of `C₀` in `B₀`. -/
theorem satisfies_expandVDS_embedFormula_iff {rs : List (Σ n : ℕ, L.Relations n)}
    (hrs : rs.Nodup) (B₀ : VariableDomainStructure.{0, 0, w, d} (listSubLanguage rs))
    (val : B₀.Valuation Var) (w' : B₀.Worlds)
    (C₀ : ModalFOFormula (listSubLanguage rs) Var) :
    (expandVDS rs B₀).Satisfies val w' (embedFormula rs C₀) ↔ B₀.Satisfies val w' C₀ := by
  induction C₀ generalizing val w' with
  | rel r xs =>
    let _ := B₀.domNonempty w'
    let _ := B₀.struct w'
    exact expandStruct_relMap_embed_iff hrs (B₀.Dom w') r (fun i ↦ val (xs i) w')
  | equal x y => rfl
  | neg _ ih => simp [ih]
  | imp _ _ ih1 ih2 => simp [ih1, ih2]
  | all x _ ih =>
    simp only [embedFormula_all, VariableDomainStructure.satisfies_all]
    exact forall_congr' fun a ↦ ih _ w'
  | box _ ih =>
    simp only [embedFormula_box, VariableDomainStructure.satisfies_box]
    exact forall₂_congr fun val' w'' ↦ ih val' w''

/-- First-order validity in `FOL` is preserved and reflected along `embedFormula rs` when `rs` is
duplicate-free. -/
theorem embedFormula_mem_FOL_iff {rs : List (Σ n : ℕ, L.Relations n)} (hrs : rs.Nodup)
    {C₀ : ModalFOFormula (listSubLanguage rs) Var} (hbf : C₀.IsBoxFree) :
    C₀ ∈ FOL (listSubLanguage rs) Var ↔ embedFormula rs C₀ ∈ FOL L Var := by
  have hbf' : (embedFormula rs C₀).IsBoxFree := (isBoxFree_embedFormula rs C₀).mpr hbf
  constructor
  · intro hfol₀
    refine mem_FOL_of_forall_validIn hbf' fun B val w' ↦ ?_
    exact (satisfies_reductVDS_iff rs B val w' C₀).mp
      (validIn_of_mem_FOL hfol₀ (reductVDS rs B) val w')
  · intro hfol
    refine mem_FOL_of_forall_validIn hbf fun B₀ val w' ↦ ?_
    exact (satisfies_expandVDS_embedFormula_iff hrs B₀ val w' C₀).mp
      (validIn_of_mem_FOL hfol (expandVDS rs B₀) val w')

private lemma propEval_embedFormula (rs : List (Σ n : ℕ, L.Relations n))
    (val : ModalFOFormula L Var → Bool) (C₀ : ModalFOFormula (listSubLanguage rs) Var) :
    ModalFOFormula.propEval val (embedFormula rs C₀) =
      ModalFOFormula.propEval (fun X ↦ val (embedFormula rs X)) C₀ := by
  induction C₀ with
  | rel _ _ => rfl
  | equal _ _ => rfl
  | neg _ ih => simp [ih]
  | imp _ _ ih1 ih2 => simp [ih1, ih2]
  | all _ _ => rfl
  | box _ => rfl

private lemma isPartialFreeSubst_embedFormula (rs : List (Σ n : ℕ, L.Relations n))
    {x y : Var} {A A' : ModalFOFormula (listSubLanguage rs) Var}
    (hsub : ModalFOFormula.IsPartialFreeSubst x y A A') :
    ModalFOFormula.IsPartialFreeSubst x y (embedFormula rs A) (embedFormula rs A') := by
  induction hsub with
  | refl _ => exact .refl _
  | rel _ xs ys h => exact .rel _ xs ys h
  | equal a b a' b' h1 h2 => exact .equal a b a' b' h1 h2
  | neg _ ih => exact .neg ih
  | imp _ _ ih1 ih2 => exact .imp ih1 ih2
  | all hzx hzy _ ih => exact .all hzx hzy ih

/-- Deductive functoriality: every thesis of $\mathsf{FOL\BOX}$ in `listSubLanguage rs` embeds to
a thesis of $\mathsf{FOL\BOX}$ in `L` when `rs` has no duplicates. -/
theorem IsThesis.embedFormula {rs : List (Σ n : ℕ, L.Relations n)} (hrs : rs.Nodup)
    {C₀ : ModalFOFormula (listSubLanguage rs) Var} (h : IsThesis C₀) :
    IsThesis (Papers.arxiv_2406_16133.embedFormula rs C₀) := by
  induction h with
  | axTaut ht =>
    refine IsThesis.axTaut fun val ↦ ?_
    rw [propEval_embedFormula]
    exact ht _
  | axK A B =>
    exact IsThesis.axK _ _
  | axT A =>
    exact IsThesis.axT _
  | ax5 A =>
    exact IsThesis.ax5 _
  | axAll1 hsub =>
    simp only [embedFormula_imp, embedFormula_all, ← substFree_embedFormula]
    exact IsThesis.axAll1 ((isSubstitutable_embedFormula rs _ _ _).mpr hsub)
  | axAll2 hno =>
    simp only [embedFormula_imp, embedFormula_all]
    exact IsThesis.axAll2 fun hf ↦ hno ((hasFreeOcc_embedFormula rs _ _).mp hf)
  | axId x =>
    exact IsThesis.axId x
  | axEq hbf hsub =>
    simp only [embedFormula_imp, embedFormula_and, embedFormula_equal]
    exact IsThesis.axEq ((isBoxFree_embedFormula rs _).mpr hbf)
      (isPartialFreeSubst_embedFormula rs hsub)
  | axMix x A =>
    exact IsThesis.axMix x _
  | axBang hbf hnfol =>
    simp only [embedFormula_neg, embedFormula_box]
    exact IsThesis.axBang ((isBoxFree_embedFormula rs _).mpr hbf)
      fun hfol ↦ hnfol ((embedFormula_mem_FOL_iff hrs hbf).mpr hfol)
  | mp _ _ ih1 ih2 =>
    exact ih1.mp ih2
  | rg _ ih =>
    exact IsThesis.rg ih

/-- Every $\BOX$-free first-order thesis in $\mathsf{FOL}$ is a provable thesis of
$\mathsf{FOL\BOX}$ over any infinite variable supply, with no cardinality restriction on `L`. -/
theorem fol_subset_isThesis [Infinite Var] {A : ModalFOFormula L Var}
    (h : A ∈ FOL L Var) : IsThesis A := by
  classical
  have hbf : A.IsBoxFree := isBoxFree_of_mem_FOL h
  let rs := A.relList.dedup
  have hrs : rs.Nodup := List.nodup_dedup A.relList
  obtain ⟨A₀, hA₀⟩ :=
    exists_preimage_embedFormula (rs := rs) fun p hp ↦ List.mem_dedup.mpr hp
  have hbf₀ : A₀.IsBoxFree := (isBoxFree_embedFormula rs A₀).mp (hA₀ ▸ hbf)
  have hfol₀ : A₀ ∈ FOL (listSubLanguage rs) Var :=
    (embedFormula_mem_FOL_iff hrs hbf₀).mpr (hA₀ ▸ h)
  suffices hth₀ : IsThesis A₀ by
    exact hA₀ ▸ hth₀.embedFormula hrs
  by_contra hn
  have hcons : Consistent ({A₀.neg} : Set (ModalFOFormula (listSubLanguage rs) Var)) := by
    have hins : ({A₀.neg} : Set (ModalFOFormula (listSubLanguage rs) Var)) = insert A₀.neg ∅ := by
      ext
      simp
    rw [hins, consistent_insert_neg_iff, derives_empty_iff]
    exact hn
  have hsubFree : freeVarsSet ({A₀.neg} : Set (ModalFOFormula (listSubLanguage rs) Var)) ⊆
      (A₀.neg.freeVars : Set Var) := by
    intro x hx
    rw [mem_freeVarsSet_iff] at hx
    obtain ⟨φ, hφ, hocc⟩ := hx
    rw [Set.mem_singleton_iff] at hφ
    subst hφ
    exact Finset.mem_coe.mpr ((ModalFOFormula.mem_freeVars_iff x A₀.neg).mpr hocc)
  have hfree : #(↥(freeVarsSet ({A₀.neg} : Set (ModalFOFormula (listSubLanguage rs) Var)))) <
      #Var :=
    (Cardinal.mk_subtype_mono hsubFree).trans_lt
      ((Cardinal.lt_aleph0_of_finite _).trans_le (Cardinal.aleph0_le_mk Var))
  obtain ⟨Γ, hsubΓ, hmaxΓ, hsatΓ⟩ :=
    exists_saturated_maxConsistent (card_modalFOFormula_listSubLanguage_le rs) hcons hfree
  have hnegMem : A₀.neg ∈ Γ := hsubΓ (Set.mem_singleton A₀.neg)
  have hnMem : A₀ ∉ Γ := fun hm ↦ ((hmaxΓ.mem_iff_neg_not_mem A₀).mp hm) hnegMem
  have hnsat : ¬ (mcSingleWorld hmaxΓ).Satisfies (mcSingleValuation hmaxΓ) PUnit.unit A₀ :=
    fun hs ↦ hnMem ((satisfies_mcSingleWorld_iff hmaxΓ hsatΓ hbf₀).mp hs)
  exact hnsat (validIn_of_mem_FOL hfol₀ (mcSingleWorld hmaxΓ) (mcSingleValuation hmaxΓ) PUnit.unit)

end SublanguageReduction

section UniversalCanonicalAccessibility

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

/-- For every $\BOX$-free formula `A` over an infinite variable supply, either $\BOX A$ or
$\neg \BOX A$ is a thesis of $\mathsf{FOL\BOX}$. -/
theorem isThesis_box_or_neg_box_of_isBoxFree [Infinite Var] {A : ModalFOFormula L Var}
    (hA : A.IsBoxFree) : IsThesis A.box ∨ IsThesis A.box.neg := by
  by_cases hfol : A ∈ FOL L Var
  · exact Or.inl (IsThesis.rg (fol_subset_isThesis hfol))
  · exact Or.inr (IsThesis.axBang hA hfol)

private lemma neg_box_imp_dia_neg (X : ModalFOFormula L Var) :
    IsThesis (X.box.neg.imp X.neg.dia) := by
  rw [ModalFOFormula.dia_def]
  exact contrapose (box_mono (dne X))

private lemma exists_maxConsistent_not_mem_of_not_box_mem
    {Δ : Set (ModalFOFormula L Var)} (hΔ : IsMaxConsistent Δ)
    {X : ModalFOFormula L Var} (hn : X.box ∉ Δ) :
    ∃ Δ₀ : Set (ModalFOFormula L Var), IsMaxConsistent Δ₀ ∧ X ∉ Δ₀ := by
  have hnegBox : X.box.neg ∈ Δ := by
    have hm := hΔ.mem_iff_neg_not_mem X.box
    tauto
  have hdiaImp : (X.box.neg.imp X.neg.dia) ∈ Δ :=
    hΔ.mem_of_isThesis (neg_box_imp_dia_neg X)
  have hdia : X.neg.dia ∈ Δ :=
    ((hΔ.imp_mem_iff _ _).mp hdiaImp).resolve_left (fun h ↦ h hnegBox)
  have hconsΔ : Consistent Δ := by
    have hΔ' := hΔ
    rw [isMaxConsistent_def] at hΔ'
    exact hΔ'.1
  obtain ⟨Δ₀, hsub, hmax₀⟩ := exists_maxConsistent (consistent_boxPreimage_insert hconsΔ hdia)
  have hnegX : X.neg ∈ Δ₀ := hsub (Or.inr (Set.mem_singleton X.neg))
  exact ⟨Δ₀, hmax₀, fun hm ↦ ((hmax₀.mem_iff_neg_not_mem X).mp hm) hnegX⟩

private lemma isMaxConsistent_box_imp_of_isBoxFree [Infinite Var]
    {Γ Δ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ) (hΔ : IsMaxConsistent Δ)
    {A : ModalFOFormula L Var} (hA : A.IsBoxFree) (hΓA : A.box ∈ Γ) : A.box ∈ Δ := by
  by_contra hΔA
  obtain ⟨Δ₀, hmax₀, hnA₀⟩ := exists_maxConsistent_not_mem_of_not_box_mem hΔ hΔA
  have hnThesis : ¬ IsThesis A := fun ht ↦ hnA₀ (hmax₀.mem_of_isThesis ht)
  have hnFOL : A ∉ FOL L Var := fun hfol ↦ hnThesis (fol_subset_isThesis hfol)
  have hbang : A.box.neg ∈ Γ := hΓ.mem_of_isThesis (axBang hA hnFOL)
  exact ((hΓ.mem_iff_neg_not_mem A.box).mp hΓA) hbang

/-- Invariance of $\BOX A$ across maximal $\mathsf{FOL\BOX}$-consistent sets for $\BOX$-free
formulas `A`. -/
theorem isMaxConsistent_box_iff_of_isBoxFree [Infinite Var]
    {Γ Δ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ) (hΔ : IsMaxConsistent Δ)
    {A : ModalFOFormula L Var} (hA : A.IsBoxFree) :
    A.box ∈ Γ ↔ A.box ∈ Δ :=
  ⟨isMaxConsistent_box_imp_of_isBoxFree hΓ hΔ hA,
    isMaxConsistent_box_imp_of_isBoxFree hΔ hΓ hA⟩

/-- Invariance of $\POS A$ across maximal $\mathsf{FOL\BOX}$-consistent sets for $\BOX$-free
formulas `A`. -/
theorem isMaxConsistent_dia_iff_of_isBoxFree [Infinite Var]
    {Γ Δ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ) (hΔ : IsMaxConsistent Δ)
    {A : ModalFOFormula L Var} (hA : A.IsBoxFree) :
    A.dia ∈ Γ ↔ A.dia ∈ Δ := by
  rw [ModalFOFormula.dia_def]
  have h1 := hΓ.mem_iff_neg_not_mem A.neg.box
  have h2 := hΔ.mem_iff_neg_not_mem A.neg.box
  have hbox := isMaxConsistent_box_iff_of_isBoxFree hΓ hΔ (A := A.neg) hA
  tauto

private lemma mem_foldOrBoxes_iff {M : Set (ModalFOFormula L Var)} (hM : IsMaxConsistent M)
    (base : ModalFOFormula L Var) (Cs : List (ModalFOFormula L Var)) :
    foldOrBoxes base Cs ∈ M ↔ base ∈ M ∨ ∃ C ∈ Cs, C.box ∈ M := by
  induction Cs generalizing base with
  | nil => simp
  | cons C Cs ih =>
    rw [foldOrBoxes_cons, ih, hM.or_mem_iff]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

private lemma foldOrBoxes_congr_local {b₁ b₂ : ModalFOFormula L Var}
    (hb : IsThesis (b₁.iff b₂)) (Cs : List (ModalFOFormula L Var)) :
    IsThesis ((foldOrBoxes b₁ Cs).iff (foldOrBoxes b₂ Cs)) := by
  induction Cs generalizing b₁ b₂ with
  | nil =>
    rw [foldOrBoxes_nil, foldOrBoxes_nil]
    exact hb
  | cons C Cs ih =>
    rw [foldOrBoxes_cons, foldOrBoxes_cons]
    exact ih (or_congr hb (iff_refl C.box))

private lemma box_foldOrBoxes_local (base : ModalFOFormula L Var)
    (Cs : List (ModalFOFormula L Var)) :
    IsThesis ((foldOrBoxes base Cs).box.iff (foldOrBoxes base.box Cs)) := by
  induction Cs generalizing base with
  | nil =>
    rw [foldOrBoxes_nil, foldOrBoxes_nil]
    exact iff_refl base.box
  | cons C Cs ih =>
    rw [foldOrBoxes_cons, foldOrBoxes_cons]
    exact (ih (base.or C.box)).iff_trans (foldOrBoxes_congr_local (isThesis_1a base C) Cs)

private lemma isMaxConsistent_box_imp_of_isElemDisj [Infinite Var]
    {Γ Δ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ) (hΔ : IsMaxConsistent Δ)
    {D : ModalFOFormula L Var} (hD : IsElemDisj D) (hΓD : D.box ∈ Γ) : D.box ∈ Δ := by
  by_contra hΔD
  obtain ⟨Δ₀, hmax₀, hnD₀⟩ := exists_maxConsistent_not_mem_of_not_box_mem hΔ hΔD
  rw [isElemDisj_def] at hD
  rcases hD with ⟨A, B, Cs, hA, hB, hCs, rfl⟩
  rw [mem_foldOrBoxes_iff hmax₀, hmax₀.or_mem_iff] at hnD₀
  push Not at hnD₀
  rcases hnD₀ with ⟨⟨hnA₀, hnB₀⟩, hnCs₀⟩
  have hnBΓ : B.dia ∉ Γ :=
    fun hm ↦ hnB₀ ((isMaxConsistent_dia_iff_of_isBoxFree hΓ hmax₀ hB).mp hm)
  have hnCsΓ : ∀ C ∈ Cs, C.box ∉ Γ := fun C hC hm ↦
    hnCs₀ C hC ((isMaxConsistent_box_iff_of_isBoxFree hΓ hmax₀ (hCs C hC)).mp hm)
  have heqv : IsThesis (((foldOrBoxes (A.or B.dia) Cs).box).iff
      (foldOrBoxes (A.box.or B.dia) Cs)) :=
    (box_foldOrBoxes_local (A.or B.dia) Cs).iff_trans
      (foldOrBoxes_congr_local (isThesis_1a_dia A B) Cs)
  have hmemΓ : foldOrBoxes (A.box.or B.dia) Cs ∈ Γ :=
    ((hΓ.iff_mem_iff _ _).mp (hΓ.mem_of_isThesis heqv)).mp hΓD
  rw [mem_foldOrBoxes_iff hΓ, hΓ.or_mem_iff] at hmemΓ
  have hboxAΓ : A.box ∈ Γ := by
    rcases hmemΓ with (hAΓ | hBΓ) | ⟨C, hC, hCΓ⟩
    · exact hAΓ
    · exact False.elim (hnBΓ hBΓ)
    · exact False.elim (hnCsΓ C hC hCΓ)
  have hboxA₀ : A.box ∈ Δ₀ :=
    (isMaxConsistent_box_iff_of_isBoxFree hΓ hmax₀ hA).mp hboxAΓ
  have hA₀ : A ∈ Δ₀ :=
    ((hmax₀.imp_mem_iff _ _).mp (hmax₀.mem_of_isThesis (axT A))).resolve_left
      (fun hn ↦ hn hboxA₀)
  exact hnA₀ hA₀

/-- Invariance of $\BOX D$ across maximal $\mathsf{FOL\BOX}$-consistent sets for every elementary
disjunction `D`. -/
theorem isMaxConsistent_box_iff_of_isElemDisj [Infinite Var]
    {Γ Δ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ) (hΔ : IsMaxConsistent Δ)
    {D : ModalFOFormula L Var} (hD : IsElemDisj D) :
    D.box ∈ Γ ↔ D.box ∈ Δ :=
  ⟨isMaxConsistent_box_imp_of_isElemDisj hΓ hΔ hD,
    isMaxConsistent_box_imp_of_isElemDisj hΔ hΓ hD⟩

/-- Universality of canonical accessibility across maximal $\mathsf{FOL\BOX}$-consistent sets:
if $\BOX A \in \Gamma$, then $A \in \Delta$ for every maximal consistent set $\Delta$. -/
theorem isMaxConsistent_rel_universal [Infinite Var]
    {Γ Δ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ) (hΔ : IsMaxConsistent Δ)
    {A : ModalFOFormula L Var} (h : A.box ∈ Γ) : A ∈ Δ := by
  obtain ⟨F, hF, heq⟩ := exists_conjForm A
  have hboxF : F.box ∈ Γ :=
    ((hΓ.iff_mem_iff _ _).mp (hΓ.mem_of_isThesis (box_congr heq))).mp h
  suffices hFΔ : F ∈ Δ by
    exact ((hΔ.iff_mem_iff _ _).mp (hΔ.mem_of_isThesis heq)).mpr hFΔ
  clear heq h
  induction hF with
  | @single D hD =>
    have hboxDΔ : D.box ∈ Δ := (isMaxConsistent_box_iff_of_isElemDisj hΓ hΔ hD).mp hboxF
    exact ((hΔ.imp_mem_iff _ _).mp (hΔ.mem_of_isThesis (axT D))).resolve_left
      (fun hn ↦ hn hboxDΔ)
  | @and D F₁ hD _ ih =>
    have handΓ : (D.box.and F₁.box) ∈ Γ :=
      ((hΓ.iff_mem_iff _ _).mp (hΓ.mem_of_isThesis (box_and_iff D F₁))).mp hboxF
    obtain ⟨hDΓ, hF₁Γ⟩ := (hΓ.and_mem_iff _ _).mp handΓ
    have hboxDΔ : D.box ∈ Δ := (isMaxConsistent_box_iff_of_isElemDisj hΓ hΔ hD).mp hDΓ
    have hDΔ : D ∈ Δ :=
      ((hΔ.imp_mem_iff _ _).mp (hΔ.mem_of_isThesis (axT D))).resolve_left
        (fun hn ↦ hn hboxDΔ)
    exact (hΔ.and_mem_iff _ _).mpr ⟨hDΔ, ih hF₁Γ⟩

/-- Invariance of $\BOX A$ across maximal $\mathsf{FOL\BOX}$-consistent sets for arbitrary
formulas `A`. -/
theorem isMaxConsistent_box_iff [Infinite Var]
    {Γ Δ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ) (hΔ : IsMaxConsistent Δ)
    (A : ModalFOFormula L Var) :
    A.box ∈ Γ ↔ A.box ∈ Δ := by
  have himp : ∀ {M₁ M₂ : Set (ModalFOFormula L Var)},
      IsMaxConsistent M₁ → IsMaxConsistent M₂ → A.box ∈ M₁ → A.box ∈ M₂ := by
    intro M₁ M₂ h1 h2 hbox
    have hbox2 : A.box.box ∈ M₁ :=
      ((h1.imp_mem_iff _ _).mp (h1.mem_of_isThesis (box_4 A))).resolve_left
        (fun hn ↦ hn hbox)
    exact isMaxConsistent_rel_universal h1 h2 hbox2
  exact ⟨himp hΓ hΔ, himp hΔ hΓ⟩

/-- Syntactic decidability of modalized formulas: for every formula `A` of
$\mathcal{L}(\forall, \BOX)$ over an infinite variable supply, either $\BOX A$ or $\neg \BOX A$ is
a thesis of $\mathsf{FOL\BOX}$. -/
theorem isThesis_box_or_neg_box [Infinite Var] (A : ModalFOFormula L Var) :
    IsThesis A.box ∨ IsThesis A.box.neg := by
  by_contra h
  push Not at h
  rcases h with ⟨hnBox, hnNegBox⟩
  have hconsBox : Consistent ({A.box} : Set (ModalFOFormula L Var)) := by
    have hins : ({A.box} : Set (ModalFOFormula L Var)) = insert A.box ∅ := by
      ext
      simp
    rw [hins, consistent_insert_iff, derives_empty_iff]
    exact hnNegBox
  have hnA : ¬ IsThesis A := fun hA ↦ hnBox (IsThesis.rg hA)
  have hconsNeg : Consistent ({A.neg} : Set (ModalFOFormula L Var)) := by
    have hins : ({A.neg} : Set (ModalFOFormula L Var)) = insert A.neg ∅ := by
      ext
      simp
    rw [hins, consistent_insert_neg_iff, derives_empty_iff]
    exact hnA
  obtain ⟨Γ, hsubΓ, hΓ⟩ := exists_maxConsistent hconsBox
  obtain ⟨Δ, hsubΔ, hΔ⟩ := exists_maxConsistent hconsNeg
  have hAΔ : A ∈ Δ := isMaxConsistent_rel_universal hΓ hΔ (hsubΓ (Set.mem_singleton A.box))
  have hnAΔ : A.neg ∈ Δ := hsubΔ (Set.mem_singleton A.neg)
  exact ((hΔ.mem_iff_neg_not_mem A).mp hAΔ) hnAΔ

/-- Invariance of $\BOX A$ across $\mathcal{MC}$ for $\BOX$-free formulas `A`. -/
theorem mem_MC_box_iff_of_isBoxFree [Infinite Var] {A : ModalFOFormula L Var}
    (hA : A.IsBoxFree) (Γ Δ : MC L Var) :
    A.box ∈ Γ.1 ↔ A.box ∈ Δ.1 :=
  isMaxConsistent_box_iff_of_isBoxFree Γ.2.1 Δ.2.1 hA

/-- Invariance of $\POS A$ across $\mathcal{MC}$ for $\BOX$-free formulas `A`. -/
theorem mem_MC_dia_iff_of_isBoxFree [Infinite Var] {A : ModalFOFormula L Var}
    (hA : A.IsBoxFree) (Γ Δ : MC L Var) :
    A.dia ∈ Γ.1 ↔ A.dia ∈ Δ.1 :=
  isMaxConsistent_dia_iff_of_isBoxFree Γ.2.1 Δ.2.1 hA

/-- Invariance of $\BOX D$ across $\mathcal{MC}$ for elementary disjunctions `D`. -/
theorem mem_MC_box_iff_of_isElemDisj [Infinite Var] {D : ModalFOFormula L Var}
    (hD : IsElemDisj D) (Γ Δ : MC L Var) :
    D.box ∈ Γ.1 ↔ D.box ∈ Δ.1 :=
  isMaxConsistent_box_iff_of_isElemDisj Γ.2.1 Δ.2.1 hD

/-- Accessibility relation $R$ on the canonical frame $\mathcal{MC}$, relating $\Gamma$ to
$\Delta$ iff $\BOX A \in \Gamma$ implies $A \in \Delta$ for every formula `A`. -/
def canonicalRel (Γ Δ : MC L Var) : Prop :=
  ∀ A : ModalFOFormula L Var, A.box ∈ Γ.1 → A ∈ Δ.1

/-- Definitional unfolding of `canonicalRel`. -/
theorem canonicalRel_def (Γ Δ : MC L Var) :
    canonicalRel Γ Δ = (∀ A : ModalFOFormula L Var, A.box ∈ Γ.1 → A ∈ Δ.1) := by rfl

/-- Universality of the canonical accessibility relation $R$ on $\mathcal{MC}$. -/
theorem canonicalRel_universal [Infinite Var] (Γ Δ : MC L Var) : canonicalRel Γ Δ := by
  rw [canonicalRel_def]
  exact fun _ h ↦ isMaxConsistent_rel_universal Γ.2.1 Δ.2.1 h

/-- Invariance of $\BOX A$ across $\mathcal{MC}$ for arbitrary formulas `A`. -/
theorem mem_MC_box_iff [Infinite Var] (A : ModalFOFormula L Var) (Γ Δ : MC L Var) :
    A.box ∈ Γ.1 ↔ A.box ∈ Δ.1 :=
  isMaxConsistent_box_iff Γ.2.1 Δ.2.1 A

end UniversalCanonicalAccessibility

end Papers.arxiv_2406_16133
