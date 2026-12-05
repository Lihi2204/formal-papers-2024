module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pietruszczak, "Different Theories
   of Parts", arXiv:2412.06663, https://arxiv.org/abs/2412.06663, DOI:
   https://doi.org/10.24425/pfns.2023.146786. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Sets.Closeds
public import Papers.arxiv_2412_06663.ExistentiallyNeutral

/-!
# Separation Models and Source Discrepancies for Existentially Neutral Theories

This module formalizes the strict separation of the three featured existentially neutral theories of
Section 4.5 of Andrzej Pietruszczak, *"Different Theories of Parts"* (`arXiv:2412.06663`), together
with the sharpness witnesses and Section 4 source-erratum counterexamples:
1. `fiveEltNonPPP` on `Fin 5`: satisfies `IsNeutralTheoryOne` while violating `SatisfiesPPP` (and
   hence `IsNeutralTheoryTwo`).
2. `cylinderPart` on `ClopensCantorNonzero` (`{x : TopologicalSpace.Clopens (ℕ → Bool) // x ≠ ⊥}`):
   modifies `<` by deleting `x ⊏ ⊤` when `(fun _ ↦ true) ∈ x`, satisfying `IsNeutralTheoryTwo`
   while violating `SatisfiesSSP` (and hence `IsNeutralTheoryThree`).
3. `nonemptyFinsetStrictSubset` on `NonemptyFinsetNat`: satisfies `SatisfiesSSP` and models
   `IsNeutralTheoryThree`.

## Main declarations

- Separating models and strict hierarchy (Section 4.5):
  `Papers.arxiv_2412_06663.fiveEltNonPPP`,
  `Papers.arxiv_2412_06663.isStrictOrder_fiveEltNonPPP`,
  `Papers.arxiv_2412_06663.fiveEltNonPPP_separates_one_and_two`,
  `Papers.arxiv_2412_06663.ClopensCantorNonzero`,
  `Papers.arxiv_2412_06663.cylinderPart`,
  `Papers.arxiv_2412_06663.cylinderPart_separates_two_and_three`,
  `Papers.arxiv_2412_06663.satisfiesSSP_nonemptyFinsetStrictSubset`,
  `Papers.arxiv_2412_06663.featured_neutral_theories_strictly_separated`.
- Sharpness witnesses and source-erratum counterexamples (Sections 4.1–4.3):
  `Papers.arxiv_2412_06663.ssp_requires_ingrediens_witness`,
  `Papers.arxiv_2412_06663.ppp_consequent_cannot_be_part`,
  `Papers.arxiv_2412_06663.erratum_wsp_not_implies_trans`,
  `Papers.arxiv_2412_06663.erratum_ppp_forall_parts_of_irrefl`,
  `Papers.arxiv_2412_06663.erratum_ppp_forall_parts_trivial_on_fiveEltNonPPP`.

## Source correspondence

- `main.tex` (`arXiv:2412.06663`, Section 4 `sec4`):
  - Section 4.1 (`\eqref{WSP}`, `main.tex:350`): `erratum_wsp_not_implies_trans`.
  - Section 4.2 (`main.tex:373`): `ssp_requires_ingrediens_witness`.
  - Section 4.3 (`\eqref{PPP}`, `main.tex:428–430`): `ppp_consequent_cannot_be_part`,
    `erratum_ppp_forall_parts_of_irrefl`, `erratum_ppp_forall_parts_trivial_on_fiveEltNonPPP`.
  - Section 4.5 (`4.5`, `main.tex:442–448`): `fiveEltNonPPP`, `fiveEltNonPPP_separates_one_and_two`,
    `ClopensCantorNonzero`, `cylinderPart`, `cylinderPart_separates_two_and_three`,
    `satisfiesSSP_nonemptyFinsetStrictSubset`, `featured_neutral_theories_strictly_separated`.

## Formalization Notes

- `main.tex:350` (Section 4.1): printed "`\eqref{WSP}` entails `\eqref{p-PP}`" (transitivity)
  instead of `\eqref{pz-PP}` (irreflexivity); disproved on `Fin 5` in
  `erratum_wsp_not_implies_trans`.
- `main.tex:428` (Section 4.3, `\eqref{PPP}`): printed `\Ko_{z\in U}\; z\PP x` instead of
  `\Ks_{z\in U}\; z\PP x`; proved vacuously true under `[Std.Irrefl P]` in
  `erratum_ppp_forall_parts_of_irrefl` and contrasted with `SatisfiesPPP` on `fiveEltNonPPP` in
  `erratum_ppp_forall_parts_trivial_on_fiveEltNonPPP`.
-/

public section

namespace Papers.arxiv_2412_06663

open PaperLib.Mereology

section SeparatingModels

/-! #### Separating Model 1: 5-element poset (`IsNeutralTheoryOne`, `¬ SatisfiesPPP`) -/

/-- A 5-element strict partial order on `Fin 5` with atoms `0, 1, 2`, element `3` having proper
parts `{0, 1}`, and element `4` having proper parts `{0, 1, 2}` (with `¬ P 3 4`). -/
def fiveEltNonPPP (x y : Fin 5) : Prop :=
  (y = 3 ∧ (x = 0 ∨ x = 1)) ∨ (y = 4 ∧ (x = 0 ∨ x = 1 ∨ x = 2))

@[simp, grind =]
theorem fiveEltNonPPP_iff (x y : Fin 5) :
    fiveEltNonPPP x y ↔ (y = 3 ∧ (x = 0 ∨ x = 1)) ∨ (y = 4 ∧ (x = 0 ∨ x = 1 ∨ x = 2)) :=
  Iff.rfl

private lemma fin5_cases (a : Fin 5) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
  rcases a with ⟨_ | _ | _ | _ | _ | n, hn⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr rfl))), by omega]

/-- `fiveEltNonPPP` is a strict partial order (`IsStrictOrder`) on `Fin 5`. -/
theorem isStrictOrder_fiveEltNonPPP : IsStrictOrder (Fin 5) fiveEltNonPPP := by
  refine { irrefl := fun x hx ↦ ?_, trans := fun x y z hxy hyz ↦ ?_ }
  · rw [fiveEltNonPPP_iff] at hx
    rcases hx with ⟨rfl, h | h⟩ | ⟨rfl, h | h | h⟩ <;> cases h
  · rw [fiveEltNonPPP_iff] at hxy hyz
    rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases hyz with ⟨rfl, h | h⟩ | ⟨rfl, h | h | h⟩ <;> cases h

private lemma overlaps_atom_fiveEltNonPPP {a : Fin 5} (ha : a = 0 ∨ a = 1 ∨ a = 2) (x : Fin 5) :
    overlaps fiveEltNonPPP a x ↔ ingrediens fiveEltNonPPP a x := by
  refine ⟨fun hov ↦ ?_, overlaps_of_ingrediens⟩
  rw [overlaps_part_def] at hov
  rcases hov with ⟨z, hza, hzx⟩
  have hz : z = a := by
    rw [ingrediens_def, fiveEltNonPPP_iff] at hza
    rcases hza with rfl | (⟨h, _⟩ | ⟨h, _⟩) <;>
      rcases ha with rfl | rfl | rfl <;> simp_all
  exact hz ▸ hzx

/-- `fiveEltNonPPP` models `IsNeutralTheoryOne` while violating `SatisfiesPPP` (and hence
`IsNeutralTheoryTwo`). -/
theorem fiveEltNonPPP_separates_one_and_two :
    IsNeutralTheoryOne fiveEltNonPPP ∧ ¬ SatisfiesPPP fiveEltNonPPP ∧
      ¬ IsNeutralTheoryTwo fiveEltNonPPP := by
  have hov_ext : HasOverlapExtensionality fiveEltNonPPP := by
    rw [hasOverlapExtensionality_def]
    intro x y hov
    have h0 := (overlaps_atom_fiveEltNonPPP (Or.inl rfl) x).symm.trans
      ((hov 0).trans (overlaps_atom_fiveEltNonPPP (Or.inl rfl) y))
    have h1 := (overlaps_atom_fiveEltNonPPP (Or.inr (Or.inl rfl)) x).symm.trans
      ((hov 1).trans (overlaps_atom_fiveEltNonPPP (Or.inr (Or.inl rfl)) y))
    have h2 := (overlaps_atom_fiveEltNonPPP (Or.inr (Or.inr rfl)) x).symm.trans
      ((hov 2).trans (overlaps_atom_fiveEltNonPPP (Or.inr (Or.inr rfl)) y))
    simp only [ingrediens_def, fiveEltNonPPP_iff] at h0 h1 h2
    rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;> simp_all
  have hone : IsNeutralTheoryOne fiveEltNonPPP :=
    ((neutralTheoryOne_equivalents fiveEltNonPPP).1).2
      ⟨isStrictOrder_fiveEltNonPPP, hov_ext⟩
  have hnppp : ¬ SatisfiesPPP fiveEltNonPPP := by
    rw [satisfiesPPP_def]
    intro hppp
    have h34 : ingrediens fiveEltNonPPP 3 4 := by
      refine hppp 3 4 ⟨0, (fiveEltNonPPP_iff 0 3).2 (Or.inl ⟨rfl, Or.inl rfl⟩)⟩ fun u hu ↦ ?_
      rw [fiveEltNonPPP_iff] at hu ⊢
      rcases hu with ⟨_, h01⟩ | ⟨h34, _⟩
      · exact Or.inr ⟨rfl, by tauto⟩
      · simp at h34
    rw [ingrediens_def, fiveEltNonPPP_iff] at h34
    rcases h34 with h | (⟨_, h⟩ | ⟨_, h⟩) <;> simp at h
  exact ⟨hone, hnppp, fun h2 ↦ hnppp ((isNeutralTheoryTwo_def _).1 h2).2.2⟩

/-! #### Separating Model 2: Cantor clopens with modified top edge (`IsNeutralTheoryTwo`,
`¬ SatisfiesSSP`) -/

/-- Nonzero clopen subsets of Cantor space `ℕ → Bool`. -/
abbrev ClopensCantorNonzero : Type :=
  {x : TopologicalSpace.Clopens (ℕ → Bool) // x ≠ ⊥}

/-- Strict parthood on `ClopensCantorNonzero` obtained from `<` on
`TopologicalSpace.Clopens (ℕ → Bool)` by removing parthood into `⊤` for clopens containing
`fun _ ↦ true`. -/
def cylinderPart (x y : ClopensCantorNonzero) : Prop :=
  x.1 < y.1 ∧ ¬ ((fun _ : ℕ ↦ true) ∈ (x.1 : Set (ℕ → Bool)) ∧ y.1 = ⊤)

@[simp, grind =]
theorem cylinderPart_iff (x y : ClopensCantorNonzero) :
    cylinderPart x y ↔ x.1 < y.1 ∧ ¬ ((fun _ : ℕ ↦ true) ∈ (x.1 : Set (ℕ → Bool)) ∧ y.1 = ⊤) :=
  Iff.rfl

private def bitClopen (k : ℕ) (b : Bool) : TopologicalSpace.Clopens (ℕ → Bool) :=
  ⟨{f | f k = b}, (isClopen_discrete {b}).preimage (continuous_apply k)⟩

private lemma mem_bitClopen_iff (k : ℕ) (b : Bool) (f : ℕ → Bool) :
    f ∈ (bitClopen k b : Set (ℕ → Bool)) ↔ f k = b :=
  Iff.rfl

private lemma mem_inf_bitClopen (I : Finset ℕ) (f g : ℕ → Bool) :
    g ∈ ((I.inf fun k ↦ bitClopen k (f k) : TopologicalSpace.Clopens (ℕ → Bool)) :
      Set (ℕ → Bool)) ↔ ∀ k ∈ I, g k = f k := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, TopologicalSpace.Clopens.coe_inf, Set.mem_inter_iff,
      mem_bitClopen_iff, ih, Finset.forall_mem_insert]

private def updBool (f : ℕ → Bool) (m : ℕ) (b : Bool) : ℕ → Bool :=
  fun k ↦ if k = m then b else f k

private lemma updBool_self (f : ℕ → Bool) (m : ℕ) (b : Bool) : updBool f m b m = b := by
  simp [updBool]

private lemma updBool_of_ne {f : ℕ → Bool} {m k : ℕ} (hk : k ≠ m) (b : Bool) :
    updBool f m b k = f k := by
  simp [updBool, hk]

private lemma exists_below_notMem_allTrue {z : TopologicalSpace.Clopens (ℕ → Bool)} (hz : z ≠ ⊥) :
    ∃ w : TopologicalSpace.Clopens (ℕ → Bool),
      w ≠ ⊥ ∧ w < z ∧ (fun _ : ℕ ↦ true) ∉ (w : Set (ℕ → Bool)) := by
  have hzne : (z : Set (ℕ → Bool)).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact hz (TopologicalSpace.Clopens.ext hne)
  rcases hzne with ⟨f, hfz⟩
  have hzopen := z.isOpen
  rw [isOpen_pi_iff] at hzopen
  rcases hzopen f hfz with ⟨I, t, ht_prop, htsub⟩
  let m : ℕ := I.sup id + 1
  have hmI : ∀ i ∈ I, i ≠ m := fun i hi ↦ by
    have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
    omega
  refine ⟨z ⊓ bitClopen m false, ?_, ?_, ?_⟩
  · intro hbot
    have hm1 : updBool f m false ∈ (z : Set (ℕ → Bool)) := htsub fun i hi ↦ by
      rw [updBool_of_ne (hmI i hi)]
      exact (ht_prop i hi).2
    have hm2 : updBool f m false ∈ (bitClopen m false : Set (ℕ → Bool)) := by
      rw [mem_bitClopen_iff, updBool_self]
    have hmem : updBool f m false ∈ ((z ⊓ bitClopen m false : TopologicalSpace.Clopens (ℕ → Bool)) :
        Set (ℕ → Bool)) := ⟨hm1, hm2⟩
    rw [hbot] at hmem
    exact Set.notMem_empty _ hmem
  · refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
    have hmemz : updBool f m true ∈ (z : Set (ℕ → Bool)) := htsub fun i hi ↦ by
      rw [updBool_of_ne (hmI i hi)]
      exact (ht_prop i hi).2
    rw [← heq] at hmemz
    have hmfalse : updBool f m true m = false := (mem_bitClopen_iff m false _).1 hmemz.2
    rw [updBool_self] at hmfalse
    exact Bool.false_ne_true hmfalse.symm
  · rintro ⟨_, hmfalse⟩
    have htf : (fun _ : ℕ ↦ true) m = false := (mem_bitClopen_iff m false _).1 hmfalse
    exact Bool.false_ne_true htf.symm

private lemma overlaps_cylinderPart_iff (u x : ClopensCantorNonzero) :
    overlaps cylinderPart u x ↔ u.1 ⊓ x.1 ≠ ⊥ := by
  rw [overlaps_part_def]
  constructor
  · rintro ⟨w, hwu, hwx⟩ hbot
    have hle_u : w.1 ≤ u.1 := by
      rcases (ingrediens_def _ w u).1 hwu with rfl | h
      exacts [le_rfl, ((cylinderPart_iff w u).1 h).1.le]
    have hle_x : w.1 ≤ x.1 := by
      rcases (ingrediens_def _ w x).1 hwx with rfl | h
      exacts [le_rfl, ((cylinderPart_iff w x).1 h).1.le]
    exact w.2 (le_bot_iff.1 ((le_inf hle_u hle_x).trans hbot.le))
  · intro hne
    rcases exists_below_notMem_allTrue hne with ⟨w, hw_ne, hw_lt, hw_all⟩
    have mk_ing : ∀ y : ClopensCantorNonzero, w ≤ y.1 → ingrediens cylinderPart ⟨w, hw_ne⟩ y :=
      fun y hwy ↦ by
        rcases eq_or_lt_of_le hwy with heq | hlt
        · exact Or.inl (Subtype.ext heq)
        · exact Or.inr ((cylinderPart_iff _ _).2 ⟨hlt, fun ⟨ht, _⟩ ↦ hw_all ht⟩)
    exact ⟨⟨w, hw_ne⟩, mk_ing u (hw_lt.le.trans inf_le_left),
      mk_ing x (hw_lt.le.trans inf_le_right)⟩

/-- `cylinderPart` models `IsNeutralTheoryTwo` while violating `SatisfiesSSP` (and hence
`IsNeutralTheoryThree`) (`main.tex:444–446`). -/
theorem cylinderPart_separates_two_and_three :
    IsNeutralTheoryTwo cylinderPart ∧ ¬ SatisfiesSSP cylinderPart ∧
      ¬ IsNeutralTheoryThree cylinderPart := by
  have hspo : IsStrictOrder ClopensCantorNonzero cylinderPart := by
    refine { irrefl := fun x hx ↦ lt_irrefl x.1 ((cylinderPart_iff x x).1 hx).1
             trans := fun x y z hxy hyz ↦ (cylinderPart_iff x z).2
               ⟨((cylinderPart_iff x y).1 hxy).1.trans ((cylinderPart_iff y z).1 hyz).1, ?_⟩ }
    rintro ⟨hx_true, hz_top⟩
    exact ((cylinderPart_iff y z).1 hyz).2
      ⟨((cylinderPart_iff x y).1 hxy).1.le hx_true, hz_top⟩
  have hov_ext : HasOverlapExtensionality cylinderPart := by
    rw [hasOverlapExtensionality_def]
    intro x y hov
    have hle : ∀ a b : ClopensCantorNonzero,
        (∀ u, overlaps cylinderPart u a ↔ overlaps cylinderPart u b) → a.1 ≤ b.1 := by
      intro a b hab
      by_contra hnot
      have hdiff : a.1 \ b.1 ≠ ⊥ := fun hbot ↦ hnot (sdiff_eq_bot_iff.1 hbot)
      let u : ClopensCantorNonzero := ⟨a.1 \ b.1, hdiff⟩
      have hua : overlaps cylinderPart u a := by
        rw [overlaps_cylinderPart_iff]
        intro hbot
        exact hdiff ((inf_of_le_left sdiff_le).symm.trans hbot)
      have hub : ¬ overlaps cylinderPart u b := by
        rw [overlaps_cylinderPart_iff]
        simp [u]
      exact hub ((hab u).1 hua)
    exact Subtype.ext (le_antisymm (hle x y hov) (hle y x fun u ↦ (hov u).symm))
  have hus : HasUniqueSum cylinderPart :=
    ((uniqueSum_iff_overlapExt_and_exteriorExt cylinderPart).2 hspo.toIsTrans).1.2 hov_ext
  have hppp : SatisfiesPPP cylinderPart := by
    rw [satisfiesPPP_def]
    intro x y _ hsub
    have hle : x.1 ≤ y.1 := by
      intro f hfx
      by_contra hfy
      have hopen : IsOpen ((x.1 : Set (ℕ → Bool)) ∩ (y.1 : Set (ℕ → Bool))ᶜ) :=
        x.1.isOpen.inter y.1.isClosed.isOpen_compl
      rw [isOpen_pi_iff] at hopen
      rcases hopen f ⟨hfx, hfy⟩ with ⟨I, t, ht_prop, htsub⟩
      let m : ℕ := I.sup id + 1
      have hmI : ∀ i ∈ I, i ≠ m := fun i hi ↦ by
        have hleI : i ≤ I.sup id := Finset.le_sup (f := id) hi
        omega
      let uClop : TopologicalSpace.Clopens (ℕ → Bool) :=
        (I.inf fun k ↦ bitClopen k (f k)) ⊓ bitClopen m false
      have hu_mem : ∀ g ∈ (uClop : Set (ℕ → Bool)), g ∈ (I : Set ℕ).pi t := by
        intro g hg k hk
        have hgk : g k = f k := (mem_inf_bitClopen I f g).1 hg.1 k hk
        rw [hgk]
        exact (ht_prop k hk).2
      have hupd_mem : updBool f m false ∈ (uClop : Set (ℕ → Bool)) :=
        ⟨(mem_inf_bitClopen I f _).2 fun k hk ↦ updBool_of_ne (hmI k hk) false,
          (mem_bitClopen_iff m false _).2 (updBool_self f m false)⟩
      have hu_ne : uClop ≠ ⊥ := fun hbot ↦ by
        have h1 := hupd_mem
        rw [hbot] at h1
        exact Set.notMem_empty _ h1
      have hu_lt : uClop < x.1 := by
        refine lt_of_le_of_ne (fun g hg ↦ (htsub (hu_mem g hg)).1) fun heq ↦ ?_
        have hmem_x : updBool f m true ∈ (x.1 : Set (ℕ → Bool)) :=
          (htsub fun k hk ↦ by rw [updBool_of_ne (hmI k hk)]; exact (ht_prop k hk).2).1
        rw [← heq] at hmem_x
        have hmfalse : updBool f m true m = false := (mem_bitClopen_iff m false _).1 hmem_x.2
        rw [updBool_self] at hmfalse
        exact Bool.false_ne_true hmfalse.symm
      have hux : cylinderPart ⟨uClop, hu_ne⟩ x :=
        (cylinderPart_iff _ _).2 ⟨hu_lt, fun ⟨ht, _⟩ ↦
          Bool.false_ne_true ((mem_bitClopen_iff m false _).1 ht.2).symm⟩
      have huy := hsub ⟨uClop, hu_ne⟩ hux
      have hle_uy : uClop ≤ y.1 := ((cylinderPart_iff _ _).1 huy).1.le
      have hmem_y : updBool f m false ∈ (y.1 : Set (ℕ → Bool)) := hle_uy hupd_mem
      have hmem_pi : updBool f m false ∈ (I : Set ℕ).pi t := fun k hk ↦ by
        rw [updBool_of_ne (hmI k hk)]; exact (ht_prop k hk).2
      exact (htsub hmem_pi).2 hmem_y
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inl (Subtype.ext heq)
    · refine (ingrediens_def _ _ _).2 (Or.inr ((cylinderPart_iff x y).2 ⟨hlt, ?_⟩))
      rintro ⟨hx_true, hy_top⟩
      have hxopen := x.1.isOpen
      rw [isOpen_pi_iff] at hxopen
      rcases hxopen (fun _ ↦ true) hx_true with ⟨I, t, ht_prop, htsub⟩
      let m : ℕ := I.sup id + 1
      have hmI : ∀ i ∈ I, i ≠ m := fun i hi ↦ by
        have hleI : i ≤ I.sup id := Finset.le_sup (f := id) hi
        omega
      let uClop : TopologicalSpace.Clopens (ℕ → Bool) := x.1 ⊓ bitClopen m true
      have hu_true : (fun _ : ℕ ↦ true) ∈ (uClop : Set (ℕ → Bool)) := ⟨hx_true, rfl⟩
      have hu_ne : uClop ≠ ⊥ := fun hbot ↦ by
        have h1 := hu_true; rw [hbot] at h1; exact Set.notMem_empty _ h1
      have hu_lt : uClop < x.1 := by
        refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
        have hmem_x : updBool (fun _ ↦ true) m false ∈ (x.1 : Set (ℕ → Bool)) :=
          htsub fun k hk ↦ by rw [updBool_of_ne (hmI k hk)]; exact (ht_prop k hk).2
        rw [← heq] at hmem_x
        have hmtrue : updBool (fun _ ↦ true) m false m = true :=
          (mem_bitClopen_iff m true _).1 hmem_x.2
        rw [updBool_self] at hmtrue
        exact Bool.false_ne_true hmtrue
      have hux : cylinderPart ⟨uClop, hu_ne⟩ x :=
        (cylinderPart_iff _ _).2 ⟨hu_lt, fun ⟨_, hxtop⟩ ↦ hlt.ne_top hxtop⟩
      exact ((cylinderPart_iff _ _).1 (hsub ⟨uClop, hu_ne⟩ hux)).2 ⟨hu_true, hy_top⟩
  have hnssp : ¬ SatisfiesSSP cylinderPart := by
    rw [satisfiesSSP_def]
    intro hssp
    have hx0_ne : bitClopen 0 true ≠ ⊥ := fun hbot ↦ by
      have hmem : (fun _ : ℕ ↦ true) ∈ (bitClopen 0 true : Set (ℕ → Bool)) := rfl
      rw [hbot] at hmem; exact Set.notMem_empty _ hmem
    have htop_ne : (⊤ : TopologicalSpace.Clopens (ℕ → Bool)) ≠ ⊥ := fun hbot ↦ by
      have hmem : (fun _ : ℕ ↦ false) ∈ (⊤ : TopologicalSpace.Clopens (ℕ → Bool)) := trivial
      rw [hbot] at hmem; exact Set.notMem_empty _ hmem
    let x₀ : ClopensCantorNonzero := ⟨bitClopen 0 true, hx0_ne⟩
    let uTop : ClopensCantorNonzero := ⟨⊤, htop_ne⟩
    have hnot_ing : ¬ ingrediens cylinderPart x₀ uTop := by
      rw [ingrediens_def, cylinderPart_iff]
      rintro (heq | ⟨_, hguard⟩)
      · have hmem : (fun _ : ℕ ↦ false) ∈ (uTop.1 : Set (ℕ → Bool)) := trivial
        rw [← heq] at hmem
        exact Bool.false_ne_true ((mem_bitClopen_iff 0 true _).1 hmem)
      · exact hguard ⟨rfl, rfl⟩
    rcases hssp x₀ uTop hnot_ing with ⟨z, hzx, hzext⟩
    rcases exists_below_notMem_allTrue z.2 with ⟨w, hw_ne, hw_lt, hw_all⟩
    have hwx : w < x₀.1 := lt_of_lt_of_le hw_lt (by
      rcases (ingrediens_def _ z x₀).1 hzx with rfl | h
      exacts [le_rfl, ((cylinderPart_iff z x₀).1 h).1.le])
    refine (not_overlaps_iff_exterior cylinderPart z uTop).2 hzext ((overlaps_part_def _ _ _).2
      ⟨⟨w, hw_ne⟩,
        (ingrediens_def _ _ _).2 (Or.inr ((cylinderPart_iff _ _).2
          ⟨hw_lt, fun ⟨ht, _⟩ ↦ hw_all ht⟩)),
        (ingrediens_def _ _ _).2 (Or.inr ((cylinderPart_iff _ _).2
          ⟨lt_of_lt_of_le hwx le_top, fun ⟨ht, _⟩ ↦ hw_all ht⟩))⟩)
  exact ⟨(isNeutralTheoryTwo_def _).2 ⟨hspo, hus, hppp⟩,
    hnssp, fun h3 ↦ hnssp ((isNeutralTheoryThree_def _).1 h3).2⟩

/-! #### Model 3 and strict separation summary (`IsNeutralTheoryThree` on `NonemptyFinsetNat`) -/

/-- `NonemptyFinsetNat` under strict subset inclusion satisfies Strong Supplementation
(`\eqref{SSP}`) and models `IsNeutralTheoryThree`. -/
theorem satisfiesSSP_nonemptyFinsetStrictSubset :
    SatisfiesSSP nonemptyFinsetStrictSubset ∧ IsNeutralTheoryThree nonemptyFinsetStrictSubset := by
  have hssp : SatisfiesSSP nonemptyFinsetStrictSubset := by
    rw [satisfiesSSP_def]
    intro x y hnxy
    rw [ingrediens_nonemptyFinsetStrictSubset_iff, Finset.not_subset] at hnxy
    rcases hnxy with ⟨a, hax, hay⟩
    refine ⟨⟨{a}, Finset.singleton_nonempty a⟩,
      (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 hax), ?_⟩
    rw [exterior_def]
    rintro ⟨w, hwz, hwy⟩
    rw [ingrediens_nonemptyFinsetStrictSubset_iff] at hwz hwy
    rcases w.2 with ⟨b, hbw⟩
    exact hay ((Finset.mem_singleton.1 (hwz hbw)) ▸ hwy hbw)
  exact ⟨hssp, (isNeutralTheoryThree_def _).2 ⟨isStrictOrder_nonemptyFinsetStrictSubset, hssp⟩⟩

/-- Strict separation of the three featured existentially neutral theories of Section 4.5
(`main.tex:443–447`). -/
theorem featured_neutral_theories_strictly_separated :
    (IsNeutralTheoryOne fiveEltNonPPP ∧ ¬ IsNeutralTheoryTwo fiveEltNonPPP) ∧
      (IsNeutralTheoryTwo cylinderPart ∧ ¬ IsNeutralTheoryThree cylinderPart) ∧
      IsNeutralTheoryThree nonemptyFinsetStrictSubset :=
  ⟨⟨fiveEltNonPPP_separates_one_and_two.1, fiveEltNonPPP_separates_one_and_two.2.2⟩,
    ⟨cylinderPart_separates_two_and_three.1, cylinderPart_separates_two_and_three.2.2⟩,
    satisfiesSSP_nonemptyFinsetStrictSubset.2⟩

end SeparatingModels

section SourceErrata

/-! ### Sharpness witnesses and counterexamples to Section 4 printed source typos -/

/-- Witness for `main.tex:373`: in `NonemptyFinsetNat`, `{0}` is not an ingrediens of `{1}` and
`SatisfiesSSP` holds, yet no proper part `z` of `{0}` is exterior to `{1}` because `{0}` is an
atom. -/
theorem ssp_requires_ingrediens_witness :
    let a₀ : NonemptyFinsetNat := ⟨{0}, Finset.singleton_nonempty 0⟩
    let a₁ : NonemptyFinsetNat := ⟨{1}, Finset.singleton_nonempty 1⟩
    SatisfiesSSP nonemptyFinsetStrictSubset ∧
      ¬ ingrediens nonemptyFinsetStrictSubset a₀ a₁ ∧
      ¬ ∃ z, nonemptyFinsetStrictSubset z a₀ ∧
        exterior nonemptyFinsetStrictSubset z a₁ := by
  intro a₀ a₁
  refine ⟨satisfiesSSP_nonemptyFinsetStrictSubset.1, ?_, ?_⟩
  · rw [ingrediens_nonemptyFinsetStrictSubset_iff]
    decide
  · rintro ⟨⟨z, hz⟩, hza, -⟩
    rw [nonemptyFinsetStrictSubset_iff, Finset.ssubset_singleton_iff] at hza
    exact hz.ne_empty hza

/-- Witness for `main.tex:430`: in `\eqref{PPP}`, the consequent `ingrediens P x y` cannot be
strengthened to `P x y`, because `{0, 1}` in `NonemptyFinsetNat` satisfies the antecedent with
`y = x` while `¬ P x x`. -/
theorem ppp_consequent_cannot_be_part :
    let x : NonemptyFinsetNat := ⟨{0, 1}, by simp⟩
    (∃ z, nonemptyFinsetStrictSubset z x) ∧
      (∀ u, nonemptyFinsetStrictSubset u x → nonemptyFinsetStrictSubset u x) ∧
      ¬ nonemptyFinsetStrictSubset x x := by
  intro x
  refine ⟨⟨⟨{0}, Finset.singleton_nonempty 0⟩, ?_⟩, fun _ h ↦ h, ?_⟩
  · rw [nonemptyFinsetStrictSubset_iff]
    decide
  · exact isStrictOrder_nonemptyFinsetStrictSubset.irrefl x

/-- Counterexample to `main.tex:350` ("`\eqref{WSP}` entails `\eqref{p-PP}`", where
`\eqref{pz-PP}` was intended): on `Fin 5`, `0 ⊏ 2`, `1 ⊏ 2`, `2 ⊏ 3`, `4 ⊏ 3` satisfies
`SatisfiesWSP`, irreflexivity, and asymmetry, yet violates transitivity (`\eqref{p-PP}`). -/
theorem erratum_wsp_not_implies_trans :
    let P : Fin 5 → Fin 5 → Prop := fun x y ↦
      (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 4 ∧ y = 3)
    SatisfiesWSP P ∧ Std.Irrefl P ∧ Std.Asymm P ∧ ¬ IsTrans (Fin 5) P := by
  intro P
  have hwsp : SatisfiesWSP P := by
    rw [satisfiesWSP_def]
    intro x y hyx
    have hext : ∀ a b : Fin 5, exterior P a b ↔
        ¬ ∃ w : Fin 5, (w = a ∨ P w a) ∧ (w = b ∨ P w b) := fun a b ↦ by
      simp [exterior_def, ingrediens_def]
    rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), (hext 1 0).2 (by dsimp only [P]; decide)⟩
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩, (hext 0 1).2 (by dsimp only [P]; decide)⟩
    · exact ⟨4, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), (hext 4 2).2 (by dsimp only [P]; decide)⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), (hext 2 4).2 (by dsimp only [P]; decide)⟩
  have hirr : Std.Irrefl P := ⟨fun x hx ↦ by
    rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩
  have hasym : Std.Asymm P := ⟨fun x y hxy hyx ↦ by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact absurd hyx (by dsimp only [P]; decide)⟩
  refine ⟨hwsp, hirr, hasym, fun htr ↦ ?_⟩
  have h03 := htr.trans 0 2 3 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  exact absurd h03 (by dsimp only [P]; decide)

/-- Under irreflexivity of `P`, the formula printed in `\eqref{PPP}` (`main.tex:428`) with
universal quantifier `∀ z, P z x` instead of `∃ z, P z x` holds vacuously for every `x` and `y`. -/
theorem erratum_ppp_forall_parts_of_irrefl {U : Type*} (P : U → U → Prop) [Std.Irrefl P] :
    ∀ x y : U, ((∀ z, P z x) ∧ (∀ u, P u x → P u y)) → ingrediens P x y := by
  intro x _ ⟨hz, _⟩
  exact (irrefl_of P x (hz x)).elim

/-- Counterexample to `main.tex:428` (`\eqref{PPP}`): `fiveEltNonPPP` models `IsNeutralTheoryOne`
and satisfies the printed universal-quantifier formula, yet violates Simons' Proper Parts Principle
(`SatisfiesPPP`). -/
theorem erratum_ppp_forall_parts_trivial_on_fiveEltNonPPP :
    IsNeutralTheoryOne fiveEltNonPPP ∧
      (∀ x y : Fin 5, ((∀ z, fiveEltNonPPP z x) ∧
        (∀ u, fiveEltNonPPP u x → fiveEltNonPPP u y)) → ingrediens fiveEltNonPPP x y) ∧
      ¬ SatisfiesPPP fiveEltNonPPP := by
  have _ : Std.Irrefl fiveEltNonPPP :=
    (isNeutralTheoryOne_def _).1 fiveEltNonPPP_separates_one_and_two.1 |>.1.toIrrefl
  exact ⟨fiveEltNonPPP_separates_one_and_two.1,
    erratum_ppp_forall_parts_of_irrefl fiveEltNonPPP, fiveEltNonPPP_separates_one_and_two.2.1⟩

end SourceErrata

end Papers.arxiv_2412_06663
