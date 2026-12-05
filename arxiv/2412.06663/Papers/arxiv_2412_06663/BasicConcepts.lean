module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pietruszczak, "Different Theories
   of Parts", arXiv:2412.06663, https://arxiv.org/abs/2412.06663, DOI:
   https://doi.org/10.18778/0138-0680.2024.12. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.PartialOrder.Mereology.Basic
public import Mathlib.Data.Finset.Card

/-!
# Basic Concepts of Mereology

This module formalizes Section 2 (`sec2`) of Andrzej Pietruszczak, *"Different Theories of Parts"*
(`arXiv:2412.06663`), developing the primitive proper parthood relation `P : U → U → Prop` and the
derived relations of improper parthood (`ingrediens`), exteriority (`exterior`), overlapping
(`overlaps`), and crossing (`crosses`), together with mereological zero (`IsZero`), mereological
unity (`IsUnity`), and concrete verification on nonempty finite sets of natural numbers
(`NonemptyFinsetNat`).

All declarations use shared `Mereology` primitives (`PaperLib.Order.Mereology.Basic`) together
with Mathlib's `IsStrictOrder` and `partialOrderOfSO`.

## Main declarations

- Order properties of proper parthood (Section 2.1):
  `Papers.arxiv_2412_06663.not_exists_part_self_iff_irrefl`,
  `Papers.arxiv_2412_06663.not_exists_ne_part_symm_iff_isAntisymmStrict`,
  `Papers.arxiv_2412_06663.not_exists_part_symm_iff_asymm`,
  `Papers.arxiv_2412_06663.irr_and_antis_iff_as`,
  `Papers.arxiv_2412_06663.acyclic_iff_no_cycle`,
  `Papers.arxiv_2412_06663.acyclic_one_two_iff_irrefl_and_asymm`.
- Improper parthood (`ingrediens`, Sections 2.2–2.3):
  `Papers.arxiv_2412_06663.part_iff_ingrediens_and_ne`,
  `Papers.arxiv_2412_06663.partialOrderOfSO_lt_iff`,
  `Papers.arxiv_2412_06663.ingrediens_partialOrder_properties`.
- Zero and unity elements (Section 2.4):
  `Papers.arxiv_2412_06663.isZero_and_isUnity_of_subsingleton`,
  `Papers.arxiv_2412_06663.subsingleton_iff_exists_isZero_of_noZero`,
  `Papers.arxiv_2412_06663.zero_and_unity_unique`.
- Exteriority, overlapping, and crossing (Sections 2.5–2.6):
  `Papers.arxiv_2412_06663.exterior_iff_not_part_and_no_common_part`,
  `Papers.arxiv_2412_06663.exterior_iff_not_ingrediens_and_no_common_part`,
  `Papers.arxiv_2412_06663.noZero_int_lt_and_not_hasExterior`,
  `Papers.arxiv_2412_06663.overlaps_iff_eq_or_part_or_common_part`,
  `Papers.arxiv_2412_06663.overlaps_iff_ingrediens_or_common_part`,
  `Papers.arxiv_2412_06663.crosses_symm`, `Papers.arxiv_2412_06663.crosses_irrefl`,
  `Papers.arxiv_2412_06663.crosses_iff_overlaps_and_not_ingrediens`,
  `Papers.arxiv_2412_06663.overlaps_iff_eq_or_part_or_crosses`,
  `Papers.arxiv_2412_06663.not_ingrediens_iff_exterior_or_crosses_or_part`,
  `Papers.arxiv_2412_06663.mereological_relations_pairwise_disjoint`.
- Concrete model and Section 2 counterexamples:
  `Papers.arxiv_2412_06663.NonemptyFinsetNat`,
  `Papers.arxiv_2412_06663.nonemptyFinsetStrictSubset`,
  `Papers.arxiv_2412_06663.isStrictOrder_nonemptyFinsetStrictSubset`,
  `Papers.arxiv_2412_06663.hasExterior_nonemptyFinsetStrictSubset`,
  `Papers.arxiv_2412_06663.noZero_nonemptyFinsetStrictSubset`,
  `Papers.arxiv_2412_06663.not_exists_isUnity_nonemptyFinsetStrictSubset`,
  `Papers.arxiv_2412_06663.nonemptyFinsetStrictSubset_relations_witness`,
  `Papers.arxiv_2412_06663.erratum_exterior_ne_not_part_self_false`,
  `Papers.arxiv_2412_06663.erratum_exterior_not_ingrediens_self_false`,
  `Papers.arxiv_2412_06663.erratum_exterior_not_refl`.

## Source correspondence

- `main.tex` (`arXiv:2412.06663`, Section 2 `sec2`):
  - Section 2.1 (`sec:czjk`), `\eqref{pz-PP}`, `\eqref{antys-PP}`, `\eqref{as-PP}`, `\eqref{p-PP}`,
    `\eqref{ac-PP}`: `not_exists_part_self_iff_irrefl`,
    `not_exists_ne_part_symm_iff_isAntisymmStrict`, `not_exists_part_symm_iff_asymm`,
    `irr_and_antis_iff_as`, `acyclic_iff_no_cycle`, `acyclic_one_two_iff_irrefl_and_asymm`
    (together with `Mereology.isAntisymmStrict_of_isStrictOrder`,
    `Mereology.isAcyclic_of_isStrictOrder`, `Mereology.IsAcyclic.irrefl`,
    `Mereology.IsAcyclic.asymm`).
  - Sections 2.2–2.3, `\eqref{def-Img}`, `\eqref{z-Ing}`, `\eqref{antys-Ing}`, `\eqref{p-Ing}`:
    `part_iff_ingrediens_and_ne`, `partialOrderOfSO_lt_iff`, `ingrediens_partialOrder_properties`
    (using `Mereology.ingrediens_refl`, `Mereology.ingrediens_antisymm`,
    `Mereology.ingrediens_trans`, `Mereology.part_iff_ingrediens_and_not_ingrediens`).
  - Section 2.4, `\eqref{nepe}`: `isZero_and_isUnity_of_subsingleton`,
    `subsingleton_iff_exists_isZero_of_noZero`, `zero_and_unity_unique`.
  - Section 2.5, `\eqref{def-Ext}`, `\eqref{EExt}`:
    `exterior_iff_not_part_and_no_common_part`, `exterior_iff_not_ingrediens_and_no_common_part`,
    `noZero_int_lt_and_not_hasExterior` (with `Mereology.exterior_symm`,
    `Mereology.exterior_irrefl`, `Mereology.HasExterior.noZero`).
  - Section 2.6, `\eqref{def-Ov}`, `\eqref{def-POv}`:
    `overlaps_iff_eq_or_part_or_common_part`, `overlaps_iff_ingrediens_or_common_part`,
    `crosses_symm`, `crosses_irrefl`, `crosses_iff_overlaps_and_not_ingrediens`,
    `overlaps_iff_eq_or_part_or_crosses`, `not_ingrediens_iff_exterior_or_crosses_or_part`,
    `mereological_relations_pairwise_disjoint` (with `Mereology.overlaps_symm`,
    `Mereology.overlaps_refl`, `Mereology.not_overlaps_iff_exterior`).
-/

public section

namespace Papers.arxiv_2412_06663

open PaperLib.Mereology

section PartsAsFragments

variable {U : Type*}

/-! ### Section 2.1: Parts as fragments (`sec:czjk`) -/

/-- Existential-negation formulation of irreflexivity (`\eqref{pz-PP}`): no object is a proper
part of itself. -/
theorem not_exists_part_self_iff_irrefl (P : U → U → Prop) :
    (¬ ∃ x, P x x) ↔ Std.Irrefl P :=
  ⟨fun h ↦ ⟨fun x hxx ↦ h ⟨x, hxx⟩⟩, fun h ⟨x, hxx⟩ ↦ h.irrefl x hxx⟩

/-- Existential-negation formulation of strict antisymmetry (`\eqref{antys-PP}`): there are no
two distinct objects each of which is a proper part of the other. -/
theorem not_exists_ne_part_symm_iff_isAntisymmStrict (P : U → U → Prop) :
    (¬ ∃ x y, x ≠ y ∧ P x y ∧ P y x) ↔ IsAntisymmStrict P := by
  rw [isAntisymmStrict_def]
  exact ⟨fun h x y hne hxy hyx ↦ h ⟨x, y, hne, hxy, hyx⟩,
    fun h ⟨x, y, hne, hxy, hyx⟩ ↦ h x y hne hxy hyx⟩

/-- Existential-negation formulation of asymmetry (`\eqref{as-PP}`): there are no objects `x`
and `y` such that `P x y` and `P y x`. -/
theorem not_exists_part_symm_iff_asymm (P : U → U → Prop) :
    (¬ ∃ x y, P x y ∧ P y x) ↔ Std.Asymm P :=
  ⟨fun h ↦ ⟨fun x y hxy hyx ↦ h ⟨x, y, hxy, hyx⟩⟩, fun h ⟨x, y, hxy, hyx⟩ ↦ h.asymm x y hxy hyx⟩

/-- The conjunction of irreflexivity (`\eqref{pz-PP}`) and strict antisymmetry (`\eqref{antys-PP}`)
is logically equivalent to asymmetry (`\eqref{as-PP}`). -/
theorem irr_and_antis_iff_as (P : U → U → Prop) :
    Std.Irrefl P ∧ IsAntisymmStrict P ↔ Std.Asymm P := by
  rw [isAntisymmStrict_def]
  constructor
  · rintro ⟨hirr, hant⟩
    refine ⟨fun x y hxy hyx ↦ ?_⟩
    by_cases h : x = y
    · subst h
      exact hirr.irrefl x hxy
    · exact hant x y h hxy hyx
  · intro hasym
    exact ⟨⟨fun x hx ↦ hasym.asymm x x hx hx⟩, fun x y _ hxy hyx ↦ hasym.asymm x y hxy hyx⟩

private lemma transGen_of_step_range {P : U → U → Prop} {g : ℕ → U}
    (hstep : ∀ k, P (g k) (g (k + 1))) :
    ∀ m : ℕ, Relation.TransGen P (g 0) (g (m + 1))
  | 0 => Relation.TransGen.single (hstep 0)
  | m + 1 => (transGen_of_step_range hstep m).tail (hstep (m + 1))

private lemma exists_list_chain_of_transGen {P : U → U → Prop} {x y : U}
    (h : Relation.TransGen P x y) :
    ∃ l : List U, List.IsChain P (x :: l ++ [y]) := by
  induction h with
  | single hxy => exact ⟨[], List.isChain_pair.2 hxy⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨l, hl⟩
    refine ⟨l ++ [b], ?_⟩
    have hsplit : x :: (l ++ [b]) ++ [c] = (x :: l ++ [b]) ++ [c] := by simp
    rw [hsplit]
    refine hl.append (List.isChain_singleton c) fun u hu v hv ↦ ?_
    have hlast : (x :: l ++ [b]).getLast? = some b := List.getLast?_concat
    rw [hlast] at hu
    have hub : u = b := Option.some.inj hu.symm
    have hvc : v = c := by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
      exact hv.symm
    subst hub hvc
    exact hbc

/-- Acyclicity of `P` is equivalent to the absence of closed positive-length `P`-cycles
`\eqref{ac-PP}`. -/
theorem acyclic_iff_no_cycle (P : U → U → Prop) :
    IsAcyclic P ↔
      ∀ (n : ℕ) (hn : 0 < n) (f : Fin n → U),
        ¬ ∀ i : Fin n, P (f i) (f ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩) := by
  rw [isAcyclic_def]
  constructor
  · intro hac n hn f hcyc
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    let g : ℕ → U := fun k ↦ f ⟨k % (m + 1), Nat.mod_lt _ hn⟩
    have hstep : ∀ k, P (g k) (g (k + 1)) := fun k ↦ by
      have hk := hcyc ⟨k % (m + 1), Nat.mod_lt _ hn⟩
      simpa [g, Nat.add_mod] using hk
    have htg : Relation.TransGen P (g 0) (g (m + 1)) := transGen_of_step_range hstep m
    have hg0 : g (m + 1) = g 0 := by simp [g]
    rw [hg0] at htg
    exact hac (g 0) htg
  · intro hnocyc x hxx
    rcases exists_list_chain_of_transGen hxx with ⟨l, hl⟩
    let c : List U := x :: l
    have hc_pos : 0 < c.length := by simp [c]
    let f : Fin c.length → U := fun i ↦ c[i.1]
    refine hnocyc c.length hc_pos f fun i ↦ ?_
    have hch_iff := List.isChain_iff_getElem.1 hl
    have hi_lt : i.1 + 1 < (c ++ [x]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hstep : P (c ++ [x])[i.1] (c ++ [x])[i.1 + 1] :=
      hch_iff i.1 (by simp [c] at hi_lt ⊢)
    have hleft : (c ++ [x])[i.1] = f i := by simp [f]
    by_cases hlt : i.1 + 1 < c.length
    · have hmod : (i.1 + 1) % c.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
      have hright : (c ++ [x])[i.1 + 1] = f ⟨(i.1 + 1) % c.length, Nat.mod_lt _ hc_pos⟩ := by
        simpa [f, hmod] using List.getElem_append_left (as := c) (bs := [x]) hlt (h' := hi_lt)
      rwa [hleft, hright] at hstep
    · have heq : i.1 + 1 = c.length := by omega
      have hfin0 : (⟨(i.1 + 1) % c.length, Nat.mod_lt _ hc_pos⟩ : Fin c.length) = ⟨0, hc_pos⟩ := by
        ext; simp [heq]
      have hright : (c ++ [x])[i.1 + 1] = f ⟨(i.1 + 1) % c.length, Nat.mod_lt _ hc_pos⟩ := by
        have happ : (c ++ [x])[i.1 + 1] = x := by simp [heq]
        have hf0 : f ⟨0, hc_pos⟩ = x := rfl
        rw [hfin0, happ, hf0]
      rwa [hleft, hright] at hstep

/-- The `n = 1` and `n = 2` specializations of `\eqref{ac-PP}` capture irreflexivity
`\eqref{pz-PP}` and asymmetry `\eqref{as-PP}`, respectively (`main.tex:151`). -/
theorem acyclic_one_two_iff_irrefl_and_asymm (P : U → U → Prop) :
    ((∀ f : Fin 1 → U, ¬ ∀ i : Fin 1, P (f i) (f ⟨(i.1 + 1) % 1, Nat.mod_lt _ Nat.one_pos⟩)) ↔
        Std.Irrefl P) ∧
      ((∀ f : Fin 2 → U, ¬ ∀ i : Fin 2, P (f i) (f ⟨(i.1 + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩)) ↔
        Std.Asymm P) := by
  refine ⟨⟨fun h ↦ ⟨fun x hxx ↦ h (fun _ ↦ x) fun _ ↦ hxx⟩,
      fun hirr f hcyc ↦ hirr.irrefl (f 0) (hcyc 0)⟩,
    ⟨fun h ↦ ⟨fun x y hxy hyx ↦ h (fun i ↦ if i = 0 then x else y)
        (fun i ↦ by rcases i with ⟨_ | _ | k, hk⟩ <;> [simpa using hxy; simpa using hyx; omega])⟩,
      fun hasym f hcyc ↦ hasym.asymm (f 0) (f 1) (hcyc 0) (hcyc 1)⟩⟩

end PartsAsFragments

section Ingrediens

variable {U : Type*}

/-! ### Sections 2.2–2.3: Improper parthood (`ingrediens`) -/

/-- Under irreflexivity of `P`, proper parthood `P x y` holds if and only if `x` is a distinct
ingrediens of `y` (`main.tex:174`). -/
theorem part_iff_ingrediens_and_ne {P : U → U → Prop} [Std.Irrefl P] {x y : U} :
    P x y ↔ ingrediens P x y ∧ x ≠ y := by
  rw [ingrediens_def]
  constructor
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro rfl
    exact irrefl_of P x h
  · rintro ⟨rfl | h, hne⟩
    · exact (hne rfl).elim
    · exact h

/-- In the partial order `partialOrderOfSO P` induced by a strict partial order `P`, strict
ordering `<` agrees with proper parthood `P`. -/
theorem partialOrderOfSO_lt_iff {P : U → U → Prop} [IsStrictOrder U P] (x y : U) :
    @LT.lt U (partialOrderOfSO P).toLT x y ↔ P x y := by
  let _ : PartialOrder U := partialOrderOfSO P
  rw [lt_iff_le_not_ge, partialOrderOfSO_le_iff, partialOrderOfSO_le_iff]
  exact part_iff_ingrediens_and_not_ingrediens.symm

/-- Summary of Section 2.2–2.3 properties for a strict partial order `P` (`\eqref{z-Ing}`,
`\eqref{antys-Ing}`, `\eqref{p-Ing}`): `ingrediens P` is reflexive, antisymmetric, and transitive,
`P x y ↔ ingrediens P x y ∧ ¬ ingrediens P y x`, and `partialOrderOfSO P` matches `ingrediens P`
and `P` on `≤` and `<`. -/
theorem ingrediens_partialOrder_properties {P : U → U → Prop} [IsStrictOrder U P] :
    Std.Refl (ingrediens P) ∧ Std.Antisymm (ingrediens P) ∧ IsTrans U (ingrediens P) ∧
      (∀ x y, P x y ↔ ingrediens P x y ∧ ¬ ingrediens P y x) ∧
      (∀ x y, @LE.le U (partialOrderOfSO P).toLE x y ↔ ingrediens P x y) ∧
      (∀ x y, @LT.lt U (partialOrderOfSO P).toLT x y ↔ P x y) :=
  ⟨⟨ingrediens_refl P⟩,
    ⟨fun _ _ ↦ ingrediens_antisymm isAntisymmStrict_of_isStrictOrder⟩,
    ⟨fun _ _ _ ↦ ingrediens_trans⟩,
    fun _ _ ↦ part_iff_ingrediens_and_not_ingrediens,
    partialOrderOfSO_le_iff,
    partialOrderOfSO_lt_iff⟩

end Ingrediens

section ZeroAndUnity

variable {U : Type*}

/-! ### Section 2.4: Absence of a zero element (`\eqref{nepe}`) -/

/-- In a degenerate one-element (`Subsingleton`) universe, every element is simultaneously
mereological zero and mereological unity (`main.tex:189`). -/
theorem isZero_and_isUnity_of_subsingleton (P : U → U → Prop) [Subsingleton U] (x : U) :
    IsZero P x ∧ IsUnity P x := by
  rw [isZero_def, isUnity_def]
  exact ⟨fun u ↦ (ingrediens_def P x u).2 (Or.inl (Subsingleton.elim x u)),
    fun u ↦ (ingrediens_def P u x).2 (Or.inl (Subsingleton.elim u x))⟩

/-- Under `NoZero P` in a nonempty universe, a mereological zero exists if and only if the
universe has exactly one element (`Subsingleton U`), in which case that element is both zero and
unity (`main.tex:189`). -/
theorem subsingleton_iff_exists_isZero_of_noZero {P : U → U → Prop}
    [Nonempty U] (hnz : NoZero P) :
    Subsingleton U ↔ ∃ x : U, IsZero P x := by
  refine ⟨fun _ ↦ let x := Classical.arbitrary U; ⟨x, (isZero_and_isUnity_of_subsingleton P x).1⟩,
    fun hex ↦ ?_⟩
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  exact (noZero_def P).1 hnz hns hex

/-- Under strict antisymmetry of `P`, both mereological unity and mereological zero are unique if
they exist (`main.tex:189–193`). -/
theorem zero_and_unity_unique {P : U → U → Prop} (hant : IsAntisymmStrict P) :
    (∀ x y, IsZero P x → IsZero P y → x = y) ∧
      (∀ x y, IsUnity P x → IsUnity P y → x = y) := by
  refine ⟨fun x y hx hy ↦ ?_, fun _ _ hx hy ↦ eq_of_isUnity hant hx hy⟩
  rw [isZero_def] at hx hy
  exact ingrediens_antisymm hant (hx y) (hy x)

end ZeroAndUnity

section ExteriorityOverlappingCrossing

variable {U : Type*}

/-! ### Section 2.5: Exteriority (`\eqref{def-Ext}`, `\eqref{EExt}`) -/

/-- Two objects are exterior if and only if they are distinct, neither is a proper part of the
other, and they share no common proper part (`main.tex:211`, repaired). -/
theorem exterior_iff_not_part_and_no_common_part (P : U → U → Prop) (x y : U) :
    exterior P x y ↔ x ≠ y ∧ ¬ P x y ∧ ¬ P y x ∧ ¬ ∃ z, P z x ∧ P z y := by
  rw [exterior_def]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      exact h ⟨x, ingrediens_refl P x, ingrediens_refl P x⟩
    · intro hxy
      exact h ⟨x, ingrediens_refl P x, ingrediens_of_part hxy⟩
    · intro hyx
      exact h ⟨y, ingrediens_of_part hyx, ingrediens_refl P y⟩
    · rintro ⟨z, hzx, hzy⟩
      exact h ⟨z, ingrediens_of_part hzx, ingrediens_of_part hzy⟩
  · rintro ⟨hne, hnxy, hnyx, hnoz⟩ ⟨z, hzx, hzy⟩
    rw [ingrediens_def] at hzx hzy
    rcases hzx with rfl | hzx <;> rcases hzy with rfl | hzy
    · exact hne rfl
    · exact hnxy hzy
    · exact hnyx hzx
    · exact hnoz ⟨z, hzx, hzy⟩

/-- Two objects are exterior if and only if neither is an ingrediens of the other and they share
no common proper part (`main.tex:212`, repaired). -/
theorem exterior_iff_not_ingrediens_and_no_common_part (P : U → U → Prop) (x y : U) :
    exterior P x y ↔ ¬ ingrediens P x y ∧ ¬ ingrediens P y x ∧ ¬ ∃ z, P z x ∧ P z y := by
  rw [exterior_iff_not_part_and_no_common_part]
  simp only [ingrediens_def, not_or]
  tauto

private lemma int_ingrediens_of_le {a b : ℤ} (h : a ≤ b) :
    ingrediens (fun x y : ℤ ↦ x < y) a b :=
  (ingrediens_def _ a b).2 ((lt_or_eq_of_le h).elim Or.inr Or.inl)

/-- On `ℤ` with `<`, `NoZero` holds while `HasExterior` fails (any two integers `x, y` share the
common lower bound `min x y`), confirming that `\eqref{EExt}` is strictly stronger than
`\eqref{nepe}` (`main.tex:215`). -/
theorem noZero_int_lt_and_not_hasExterior :
    NoZero (fun x y : ℤ ↦ x < y) ∧ ¬ HasExterior (fun x y : ℤ ↦ x < y) := by
  rw [noZero_def, hasExterior_def]
  refine ⟨fun _ ⟨x, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [isZero_def] at hx
    rcases (ingrediens_def _ x (x - 1)).1 (hx (x - 1)) with heq | hlt <;> omega
  · rcases h ⟨0, 1, by decide⟩ with ⟨x, y, hxy⟩
    rw [exterior_def] at hxy
    exact hxy ⟨min x y, int_ingrediens_of_le (min_le_left x y),
      int_ingrediens_of_le (min_le_right x y)⟩

/-! ### Section 2.6: Overlapping and crossing (`\eqref{def-Ov}`, `\eqref{def-POv}`) -/

/-- Two objects overlap if and only if they are identical, one is a proper part of the other, or
they share a common proper part (`main.tex:227`). -/
theorem overlaps_iff_eq_or_part_or_common_part (P : U → U → Prop) (x y : U) :
    overlaps P x y ↔ x = y ∨ P x y ∨ P y x ∨ ∃ z, P z x ∧ P z y := by
  rw [overlaps_part_def]
  constructor
  · rintro ⟨z, hzx, hzy⟩
    rw [ingrediens_def] at hzx hzy
    rcases hzx with rfl | hzx <;> rcases hzy with rfl | hzy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hzy)
    · exact Or.inr (Or.inr (Or.inl hzx))
    · exact Or.inr (Or.inr (Or.inr ⟨z, hzx, hzy⟩))
  · rintro (rfl | hxy | hyx | ⟨z, hzx, hzy⟩)
    · exact (overlaps_part_def P x x).1 (overlaps_refl P x)
    · exact ⟨x, ingrediens_refl P x, ingrediens_of_part hxy⟩
    · exact ⟨y, ingrediens_of_part hyx, ingrediens_refl P y⟩
    · exact ⟨z, ingrediens_of_part hzx, ingrediens_of_part hzy⟩

/-- Two objects overlap if and only if one is an ingrediens of the other or they share a common
proper part (`main.tex:228`). -/
theorem overlaps_iff_ingrediens_or_common_part (P : U → U → Prop) (x y : U) :
    overlaps P x y ↔ ingrediens P x y ∨ ingrediens P y x ∨ ∃ z, P z x ∧ P z y := by
  rw [overlaps_iff_eq_or_part_or_common_part, ingrediens_def, ingrediens_def]
  tauto

/-- Crossing (proper overlapping) is symmetric (`main.tex:235`). -/
theorem crosses_symm {P : U → U → Prop} {x y : U} (h : crosses P x y) : crosses P y x := by
  rw [crosses_def] at h ⊢
  exact ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.elim fun z hz ↦ ⟨z, hz.2, hz.1⟩⟩

/-- Crossing is irreflexive (`main.tex:235`). -/
theorem crosses_irrefl (P : U → U → Prop) (x : U) : ¬ crosses P x x :=
  fun h ↦ ((crosses_def P x x).1 h).1 rfl

/-- Two objects cross if and only if they overlap and neither is an ingrediens of the other
(`main.tex:237`). -/
theorem crosses_iff_overlaps_and_not_ingrediens (P : U → U → Prop) (x y : U) :
    crosses P x y ↔ overlaps P x y ∧ ¬ ingrediens P x y ∧ ¬ ingrediens P y x := by
  rw [crosses_def, overlaps_iff_ingrediens_or_common_part]
  simp only [ingrediens_def, not_or]
  tauto

/-- Two objects overlap if and only if they are identical, one is a proper part of the other, or
they cross (`main.tex:241`). -/
theorem overlaps_iff_eq_or_part_or_crosses (P : U → U → Prop) (x y : U) :
    overlaps P x y ↔ x = y ∨ P x y ∨ P y x ∨ crosses P x y := by
  rw [overlaps_iff_eq_or_part_or_common_part, crosses_def]
  by_cases h1 : x = y <;> by_cases h2 : P x y <;> by_cases h3 : P y x <;> tauto

/-- Under asymmetry of `P`, `x` is not an ingrediens of `y` if and only if `x` and `y` are
exterior, `x` and `y` cross, or `y` is a proper part of `x` (`main.tex:242`). -/
theorem not_ingrediens_iff_exterior_or_crosses_or_part {P : U → U → Prop} [Std.Asymm P]
    (x y : U) :
    ¬ ingrediens P x y ↔ exterior P x y ∨ crosses P x y ∨ P y x := by
  constructor
  · intro hnxy
    by_cases hov : overlaps P x y
    · rcases (overlaps_iff_eq_or_part_or_crosses P x y).1 hov with rfl | hxy | hyx | hcr
      · exact (hnxy (ingrediens_refl P x)).elim
      · exact (hnxy (ingrediens_of_part hxy)).elim
      · exact Or.inr (Or.inr hyx)
      · exact Or.inr (Or.inl hcr)
    · exact Or.inl ((not_overlaps_iff_exterior P x y).1 hov)
  · rintro (hext | hcr | hyx)
    · exact ((exterior_iff_not_ingrediens_and_no_common_part P x y).1 hext).1
    · exact ((crosses_iff_overlaps_and_not_ingrediens P x y).1 hcr).2.1
    · exact (part_iff_ingrediens_and_not_ingrediens.1 hyx).2

/-- Under asymmetry of `P`, the five basic mereological positions between `x` and `y`
(identity, proper parthood in either direction, crossing, and exteriority) are mutually
exclusive. -/
theorem mereological_relations_pairwise_disjoint {P : U → U → Prop} [Std.Asymm P] (x y : U) :
    (x = y → ¬ P x y ∧ ¬ P y x ∧ ¬ crosses P x y ∧ ¬ exterior P x y) ∧
      (P x y → ¬ P y x ∧ ¬ crosses P x y ∧ ¬ exterior P x y) ∧
      (crosses P x y → ¬ exterior P x y) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact ⟨irrefl_of P x, irrefl_of P x, crosses_irrefl P x, exterior_irrefl P x⟩
  · intro hxy
    refine ⟨asymm_of P hxy, ?_, ?_⟩
    · intro hcr
      exact ((crosses_iff_overlaps_and_not_ingrediens P x y).1 hcr).2.1 (ingrediens_of_part hxy)
    · intro hext
      exact ((exterior_iff_not_part_and_no_common_part P x y).1 hext).2.1 hxy
  · intro hcr hext
    exact (not_overlaps_iff_exterior P x y).2 hext
      ((crosses_iff_overlaps_and_not_ingrediens P x y).1 hcr).1

end ExteriorityOverlappingCrossing

section ConcreteModel

/-! ### Non-degenerate model verification on `NonemptyFinsetNat` -/

/-- The non-degenerate carrier `{s : Finset ℕ // s.Nonempty}` of nonempty finite subsets of `ℕ`. -/
abbrev NonemptyFinsetNat : Type :=
  {s : Finset ℕ // s.Nonempty}

/-- Strict subset parthood on nonempty finite subsets of `ℕ`. -/
def nonemptyFinsetStrictSubset (x y : NonemptyFinsetNat) : Prop :=
  x.1 ⊂ y.1

@[simp, grind =]
theorem nonemptyFinsetStrictSubset_iff (x y : NonemptyFinsetNat) :
    nonemptyFinsetStrictSubset x y ↔ x.1 ⊂ y.1 :=
  Iff.rfl

@[simp, grind =]
theorem ingrediens_nonemptyFinsetStrictSubset_iff (x y : NonemptyFinsetNat) :
    ingrediens nonemptyFinsetStrictSubset x y ↔ x.1 ⊆ y.1 := by
  rw [ingrediens_def, nonemptyFinsetStrictSubset_iff, Subtype.ext_iff,
    Finset.ssubset_iff_subset_ne]
  by_cases h : x.1 = y.1 <;> simp [h]

/-- `NonemptyFinsetNat` is nontrivial, witnessed by `{0}` and `{1}`. -/
theorem nontrivial_nonemptyFinsetNat : Nontrivial NonemptyFinsetNat :=
  ⟨⟨{0}, Finset.singleton_nonempty 0⟩, ⟨{1}, Finset.singleton_nonempty 1⟩, by decide⟩

/-- Strict subset on nonempty finite subsets of `ℕ` forms a strict partial order (`IsStrictOrder`).
-/
theorem isStrictOrder_nonemptyFinsetStrictSubset :
    IsStrictOrder NonemptyFinsetNat nonemptyFinsetStrictSubset :=
  { irrefl := fun x hx ↦ ssubset_irrefl x.1 hx
    trans := fun _ _ _ hxy hyz ↦ hxy.trans hyz }

/-- Disjoint singletons `{0}` and `{1}` witness `HasExterior` on `NonemptyFinsetNat`. -/
theorem hasExterior_nonemptyFinsetStrictSubset :
    HasExterior nonemptyFinsetStrictSubset := by
  rw [hasExterior_def]
  intro _
  refine ⟨⟨{0}, Finset.singleton_nonempty 0⟩, ⟨{1}, Finset.singleton_nonempty 1⟩, ?_⟩
  rw [exterior_def]
  rintro ⟨⟨z, hz⟩, h0, h1⟩
  rw [ingrediens_nonemptyFinsetStrictSubset_iff] at h0 h1
  rcases hz with ⟨a, ha⟩
  have ha0 : a = 0 := Finset.mem_singleton.1 (h0 ha)
  have ha1 : a = 1 := Finset.mem_singleton.1 (h1 ha)
  omega

/-- `NonemptyFinsetNat` under strict subset has no mereological zero (`\eqref{nepe}`). -/
theorem noZero_nonemptyFinsetStrictSubset : NoZero nonemptyFinsetStrictSubset :=
  hasExterior_nonemptyFinsetStrictSubset.noZero

private def natInitialFinset : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => insert (n + 1) (natInitialFinset n)

private lemma natInitialFinset_nonempty : ∀ n : ℕ, (natInitialFinset n).Nonempty
  | 0 => Finset.singleton_nonempty 0
  | n + 1 => Finset.insert_nonempty (n + 1) (natInitialFinset n)

private lemma mem_natInitialFinset_le : ∀ {n m : ℕ}, m ∈ natInitialFinset n → m ≤ n
  | 0, m, hm => by simp only [natInitialFinset, Finset.mem_singleton] at hm; omega
  | n + 1, m, hm => by
    simp only [natInitialFinset, Finset.mem_insert] at hm
    rcases hm with rfl | hm <;> [omega; exact Nat.le_succ_of_le (mem_natInitialFinset_le hm)]

private lemma card_natInitialFinset : ∀ n : ℕ, (natInitialFinset n).card = n + 1
  | 0 => Finset.card_singleton 0
  | n + 1 => by
    have hnotmem : n + 1 ∉ natInitialFinset n := fun h ↦ by
      have := mem_natInitialFinset_le h; omega
    simp only [natInitialFinset, Finset.card_insert_of_notMem hnotmem, card_natInitialFinset n]

/-- `NonemptyFinsetNat` under strict subset has no mereological unity, since every finite set
of natural numbers has strictly smaller cardinality than `{0, ..., card}`. -/
theorem not_exists_isUnity_nonemptyFinsetStrictSubset :
    ¬ ∃ x, IsUnity nonemptyFinsetStrictSubset x := by
  rintro ⟨x, hx⟩
  let y : NonemptyFinsetNat := ⟨natInitialFinset x.1.card, natInitialFinset_nonempty x.1.card⟩
  have hyx : ingrediens nonemptyFinsetStrictSubset y x := (isUnity_def _ x).1 hx y
  rw [ingrediens_nonemptyFinsetStrictSubset_iff] at hyx
  have hcard : y.1.card ≤ x.1.card := Finset.card_le_card hyx
  rw [card_natInitialFinset] at hcard
  omega

/-- Concrete witnesses in `NonemptyFinsetNat` demonstrating strict partial order, atomicity of
singletons, proper parthood, crossing, and exteriority on nonempty finite subsets of `ℕ`. -/
theorem nonemptyFinsetStrictSubset_relations_witness :
    IsStrictOrder NonemptyFinsetNat nonemptyFinsetStrictSubset ∧
      IsAtom nonemptyFinsetStrictSubset ⟨{0}, Finset.singleton_nonempty 0⟩ ∧
      nonemptyFinsetStrictSubset ⟨{0}, by simp⟩ ⟨{0, 1}, by simp⟩ ∧
      crosses nonemptyFinsetStrictSubset ⟨{0, 1}, by simp⟩ ⟨{1, 2}, by simp⟩ ∧
      exterior nonemptyFinsetStrictSubset ⟨{0, 1}, by simp⟩ ⟨{2, 3}, by simp⟩ := by
  refine ⟨isStrictOrder_nonemptyFinsetStrictSubset, ?_, ?_, ?_, ?_⟩
  · rw [isAtom_def]
    rintro ⟨⟨u, hu⟩, hu0⟩
    rw [nonemptyFinsetStrictSubset_iff, Finset.ssubset_singleton_iff] at hu0
    exact hu.ne_empty hu0
  · rw [nonemptyFinsetStrictSubset_iff]; decide
  · rw [crosses_def]
    refine ⟨by decide, ?_, ?_, ⟨{1}, by simp⟩, ?_, ?_⟩ <;>
      · rw [nonemptyFinsetStrictSubset_iff]; decide
  · rw [exterior_iff_not_part_and_no_common_part]
    refine ⟨by decide, ?_, ?_, ?_⟩
    · rw [nonemptyFinsetStrictSubset_iff]; decide
    · rw [nonemptyFinsetStrictSubset_iff]; decide
    · rintro ⟨⟨z, hz⟩, hzx, hzy⟩
      rw [nonemptyFinsetStrictSubset_iff] at hzx hzy
      rcases hz with ⟨a, ha⟩
      have ha01 : a ∈ ({0, 1} : Finset ℕ) := hzx.1 ha
      have ha23 : a ∈ ({2, 3} : Finset ℕ) := hzy.1 ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha01 ha23
      omega

end ConcreteModel

section SourceErrata

/-! ### Counterexamples to Section 2 printed source typos -/

/-- Counterexample to `main.tex:211`: under all standing assumptions on `NonemptyFinsetNat`
(`IsStrictOrder`, `HasExterior`, `NoZero`), taking `x = {0, 1}` and `y = {0}` satisfies the right
side of the printed equivalence (`x ≠ y ∧ ¬ P x y ∧ ¬ P y y ∧ ¬ ∃ z, P z x ∧ P z y`), yet
`¬ exterior P x y` since `{0}` is a common ingrediens. -/
theorem erratum_exterior_ne_not_part_self_false :
    let x : NonemptyFinsetNat := ⟨{0, 1}, by decide⟩
    let y : NonemptyFinsetNat := ⟨{0}, Finset.singleton_nonempty 0⟩
    IsStrictOrder NonemptyFinsetNat nonemptyFinsetStrictSubset ∧
      HasExterior nonemptyFinsetStrictSubset ∧
      NoZero nonemptyFinsetStrictSubset ∧
      ¬ (exterior nonemptyFinsetStrictSubset x y ↔
        x ≠ y ∧ ¬ nonemptyFinsetStrictSubset x y ∧ ¬ nonemptyFinsetStrictSubset y y ∧
          ¬ ∃ z, nonemptyFinsetStrictSubset z x ∧ nonemptyFinsetStrictSubset z y) := by
  intro x y
  refine ⟨isStrictOrder_nonemptyFinsetStrictSubset, hasExterior_nonemptyFinsetStrictSubset,
    noZero_nonemptyFinsetStrictSubset, fun hiff ↦ ?_⟩
  have hrhs : x ≠ y ∧ ¬ nonemptyFinsetStrictSubset x y ∧ ¬ nonemptyFinsetStrictSubset y y ∧
      ¬ ∃ z, nonemptyFinsetStrictSubset z x ∧ nonemptyFinsetStrictSubset z y := by
    refine ⟨by decide, ?_, ?_, ?_⟩
    · rw [nonemptyFinsetStrictSubset_iff]; decide
    · rw [nonemptyFinsetStrictSubset_iff]; decide
    · rintro ⟨⟨z, hz⟩, _, hzy⟩
      rw [nonemptyFinsetStrictSubset_iff, Finset.ssubset_singleton_iff] at hzy
      exact hz.ne_empty hzy
  have hext : exterior nonemptyFinsetStrictSubset x y := hiff.2 hrhs
  rw [exterior_def] at hext
  exact hext ⟨y, (ingrediens_nonemptyFinsetStrictSubset_iff y x).2 (by decide),
    ingrediens_refl nonemptyFinsetStrictSubset y⟩

/-- Counterexample to `main.tex:212`: with `y \nIng y` in place of `y \nIng x`, `x = {0}` and
`y = {1}` in `NonemptyFinsetNat` are exterior, yet `¬ ingrediens nonemptyFinsetStrictSubset y y` is
false by reflexivity of `ingrediens`. -/
theorem erratum_exterior_not_ingrediens_self_false :
    let x : NonemptyFinsetNat := ⟨{0}, Finset.singleton_nonempty 0⟩
    let y : NonemptyFinsetNat := ⟨{1}, Finset.singleton_nonempty 1⟩
    exterior nonemptyFinsetStrictSubset x y ∧
      ¬ (exterior nonemptyFinsetStrictSubset x y ↔
        ¬ ingrediens nonemptyFinsetStrictSubset x y ∧
        ¬ ingrediens nonemptyFinsetStrictSubset y y ∧
        ¬ ∃ z, nonemptyFinsetStrictSubset z x ∧ nonemptyFinsetStrictSubset z y) := by
  intro x y
  have hext : exterior nonemptyFinsetStrictSubset x y := by
    rw [exterior_iff_not_ingrediens_and_no_common_part]
    refine ⟨?_, ?_, ?_⟩
    · rw [ingrediens_nonemptyFinsetStrictSubset_iff]; decide
    · rw [ingrediens_nonemptyFinsetStrictSubset_iff]; decide
    · rintro ⟨⟨z, hz⟩, hzx, -⟩
      rw [nonemptyFinsetStrictSubset_iff, Finset.ssubset_singleton_iff] at hzx
      exact hz.ne_empty hzx
  refine ⟨hext, fun hiff ↦ ?_⟩
  exact (hiff.1 hext).2.1 (ingrediens_refl nonemptyFinsetStrictSubset y)

/-- Counterexample to `main.tex:224`: exteriority is never reflexive on any nonempty universe
(contradicting "`\Ext` is also reflexive", which refers to overlapping `\Ov`). -/
theorem erratum_exterior_not_refl {U : Type*} (P : U → U → Prop) [Nonempty U] :
    ¬ Std.Refl (exterior P) := fun h ↦
  exterior_irrefl P (Classical.arbitrary U) (h.refl (Classical.arbitrary U))

end SourceErrata

end Papers.arxiv_2412_06663
