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

public import Papers.arxiv_2412_01484.NominalRenaming
public import Papers.arxiv_2412_01484.WorldQuantifiers

import Mathlib.Data.Set.Finite.Lattice

/-!
# Example Derivations and Calculus Interderivability

This module formalizes:
- Example derivations in Example 2 (`main.tex:495`, Figure 3(a)–(c), `main.tex:387-492`):
  the Wedding / Brexit deduction (`wedding_closedTab`), the derivability of rule $(\mathsf{DD})$
  (`ddRule_derivable`), and the tableau proof of the Barcan formula (`barcan_tabProof`).
- Interderivability between $\mathscr{TC} + (\mathsf{cut})$ and $\mathscr{TC}'$, including the
  derivations of
  $(\imath_2^o)'$ and $(\imath_2^t)'$ in $\mathscr{TC} + (\mathsf{cut})$ and of $(\imath_2^o)$
  and $(\imath_2^t)$ in $\mathscr{TC}'$.

## Main declarations

- `Papers.arxiv_2412_01484.wedding_closedTab`: closed tableau for Example 2
  (Figure 3(a), `main.tex:387-426, 495-503`).
- `Papers.arxiv_2412_01484.ddRule_derivable`: derivability of rule $(\mathsf{DD})$
  (Figure 3(b), `main.tex:427-464, 505-509`).
- `Papers.arxiv_2412_01484.barcan_tabProof`: tableau proof of the Barcan formula
  (Figure 3(c), `main.tex:465-492, 511-514`).
- `Papers.arxiv_2412_01484.closedTab_tchflk_to_prime`,
  `Papers.arxiv_2412_01484.closedTab_tchflkPrime_to_cut`: simulation from $\mathscr{TC}$ to
  $\mathscr{TC}'$ and from $\mathscr{TC}'$ to $\mathscr{TC} + (\mathsf{cut})$.

## Source correspondence

- `main.tex`: example proofs, cut-based derivation of
  single-premise rules, and interderivability of $\mathscr{TC}$ and $\mathscr{TC}'$.

## Formalization Notes

- For `(a)` and `(b)` of Figure 3 (`main.tex:387-464`), the paper draws derivations starting from
  nominal-prefixed branches `@_{\bm{j}_1} ...`; `wedding_closedTab` and `ddRule_derivable`
  faithfully follow those trees (and yield `TabProof`s of the corresponding implications).
- In Figure 3(c) (`main.tex:465-492`, the Barcan proof), the figure draws the root without
  `@_{\bm{j}_1}` / fresh nominal choice, which we package into a full `TabProof .tchflk`.
- For Lemma 9 (`main.tex:745-747`): every closed tableau in $\mathscr{TC}$ simulates directly into
  $\mathscr{TC}'$ (`closedTab_tchflk_to_prime`), and every closed tableau in $\mathscr{TC}'$
  simulates into $\mathscr{TC} + (\mathsf{cut})$ (`closedTab_tchflkPrime_to_cut`); elimination of
  `cut` back to plain $\mathscr{TC}$ fails in general (formalized in `Completeness.lean`).
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w

/-! ### Example Derivations -/

section ExampleDerivations

/-- Predicates `W` (wedding), `M` (moved to), and `B` (Brexit) for Example 2 (`main.tex:495`). -/
inductive WeddingPred : ℕ → Type
  | W : WeddingPred 2
  | M : WeddingPred 3
  | B : WeddingPred 0
  deriving DecidableEq

/-- Individual constants `t` (Tricia), `j` (John), and `l` (London) for Example 2
(`main.tex:495`). -/
inductive WeddingCons : Type
  | t : WeddingCons
  | j : WeddingCons
  | l : WeddingCons
  deriving DecidableEq

/-- The Wedding / Brexit deduction (Example 2, `main.tex:495`, Figure 3(a), `main.tex:387-426`):
$@_{\bm{j}_1}@_{\imath x\,W(t,j)} M(t,j,l),\,
@_{\bm{j}_1}@_{\imath x\,W(t,j)}\imath y\,B,\,
\neg @_{\bm{j}_1}@_{\imath y\,B} M(t,j,l)$ closes in $\mathscr{TC}$. -/
theorem wedding_closedTab (j₁ : ℕ) :
    let Wtj : Form WeddingPred WeddingCons ℕ :=
      .pred .W (Fin.cases (.cons .t) (fun _ ↦ .cons .j))
    let Mtjl : Form WeddingPred WeddingCons ℕ :=
      .pred .M (Fin.cases (.cons .t) (Fin.cases (.cons .j) (fun _ ↦ .cons .l)))
    let Bb : Form WeddingPred WeddingCons ℕ := .pred .B Fin.elim0
    let ixW : TenseTerm WeddingPred WeddingCons ℕ := .iota 0 Wtj
    let iyB : TenseTerm WeddingPred WeddingCons ℕ := .iota 1 Bb
    ClosedTab .tchflk
      { .atNom j₁ (.atTerm ixW Mtjl),
        .atNom j₁ (.atTerm ixW (.ofTenseTerm iyB)),
        .neg (.atNom j₁ (.atTerm iyB Mtjl)) } := by
  intro Wtj Mtjl Bb ixW iyB
  let j₂ : ℕ := j₁ + 1
  let j₃ : ℕ := j₁ + 2
  have hj₂ : j₂ ∉ BranchNoms
      ({ Form.atNom j₁ (.atTerm ixW Mtjl),
         Form.atNom j₁ (.atTerm ixW (.ofTenseTerm iyB)),
         Form.neg (.atNom j₁ (.atTerm iyB Mtjl)) } : Set (Form WeddingPred WeddingCons ℕ)) := by
    intro hm
    rcases mem_branchNoms_iff.mp hm with ⟨φ, hφ, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl | rfl <;>
      · simp only [ixW, iyB, Wtj, Mtjl, Bb, Form.atTerm_iota, Form.ofTenseTerm_iota,
          Form.noms_neg, Form.noms_atAtom, Form.noms_atIota, Form.noms_tenseIota,
          TenseAtom.nomSet_nom, Form.noms_pred, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, or_false] at hj
        omega
  refine .step _ _ (RuleStep.atIotaT .tchflk _ j₁ j₂ 0 Wtj (.ofTenseTerm iyB)
    (by simp [ixW, iyB]) hj₂) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₁ : Set (Form WeddingPred WeddingCons ℕ) :=
    { .atNom j₁ (.atTerm ixW Mtjl),
      .atNom j₁ (.atTerm ixW (.ofTenseTerm iyB)),
      .neg (.atNom j₁ (.atTerm iyB Mtjl)) } ∪
      { .atNom j₂ (.tenseIota 0 Wtj), .atNom j₂ (.ofTenseTerm iyB) }
  have hj₃ : j₃ ∉ BranchNoms B₁ := by
    intro hm
    rcases mem_branchNoms_iff.mp hm with ⟨φ, hφ, hj⟩
    simp only [B₁, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with (rfl | rfl | rfl) | (rfl | rfl) <;>
      · simp only [ixW, iyB, Wtj, Mtjl, Bb, Form.atTerm_iota, Form.ofTenseTerm_iota,
          Form.noms_neg, Form.noms_atAtom, Form.noms_atIota, Form.noms_tenseIota,
          TenseAtom.nomSet_nom, Form.noms_pred, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, or_false] at hj
        omega
  refine .step _ _ (RuleStep.atIotaT .tchflk B₁ j₁ j₃ 0 Wtj Mtjl
    (by simp [B₁, ixW]) hj₃) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₂ := B₁ ∪ { .atNom j₃ (.tenseIota 0 Wtj), .atNom j₃ Mtjl }
  refine .step _ _ (RuleStep.negAtIotaT .tchflk B₂ j₁ j₃ 1 Bb Mtjl
    (by simp [B₂, B₁, iyB])
    (mem_branchNoms_iff.mpr ⟨.atNom j₃ (.tenseIota 0 Wtj), by simp [B₂], by simp⟩)) fun C hC ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · let B₃ := B₂ ∪ { .neg (.atNom j₃ (.tenseIota 1 Bb)) }
    refine .step _ _ (RuleStep.iota1T .tchflk B₃ j₃ 0 Wtj
      (by simp [B₃, B₂])) fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    let B₄ := B₃ ∪ { .atNom j₃ (Wtj.substTVar 0 (.nom j₃)) }
    have hW₃ : .atNom j₃ (Wtj.substTVar 0 (.nom j₃)) ∈ B₄ := by simp [B₄]
    refine .step _ _ (RuleStep.iota2T .tchflk B₄ j₂ j₃ 0 Wtj
      (by decide) (by simp [B₄, B₃, B₂, B₁]) hW₃
      (mem_branchNoms_iff.mpr ⟨.atNom j₃ (.tenseIota 0 Wtj), by simp [B₄, B₃, B₂], by simp⟩))
      fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    let B₅ := B₄ ∪ { .atNom j₂ (.tenseAtom (.nom j₃)) }
    refine .step _ _ (RuleStep.nomRule .tchflk B₅ j₂ j₃ (.ofTenseTerm iyB)
      (by simp [B₅]) (by simp [B₅, B₄, B₃, B₂, B₁])) fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    let B₆ := B₅ ∪ { .atNom j₃ (.ofTenseTerm iyB) }
    refine .step _ _ (RuleStep.close .tchflk B₆ (.atNom j₃ (.ofTenseTerm iyB))
      (by simp [B₆]) (by simp [B₆, B₅, B₄, B₃, iyB])) fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    exact .closed _ (by simp)
  · let B₃ := B₂ ∪ { .neg (.atNom j₃ Mtjl) }
    refine .step _ _ (RuleStep.close .tchflk B₃ (.atNom j₃ Mtjl)
      (by simp [B₃, B₂]) (by simp [B₃])) fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    exact .closed _ (by simp)

/-- Derivability of rule $(\mathsf{DD})$ (Figure 3(b), `main.tex:427-464`):
$@_{\bm{j}_1}@_{\imath x\,\varphi}\imath y\,\psi,\,
@_{\bm{j}_1}@_{\imath x\,\varphi}\chi,\,
\neg @_{\bm{j}_1}@_{\imath y\,\psi}\chi$ closes in $\mathscr{TC}$ whenever `Nom` is infinite. -/
theorem ddRule_derivable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w} [Infinite Nom]
    (j₁ : Nom) (x y : ℕ) (φ ψ χ : Form Pred Cons Nom) :
    ClosedTab .tchflk
      { .atNom j₁ (.atIota x φ (.tenseIota y ψ)),
        .atNom j₁ (.atIota x φ χ),
        .neg (.atNom j₁ (.atIota y ψ χ)) } := by
  classical
  let B₀ : Set (Form Pred Cons Nom) :=
    { .atNom j₁ (.atIota x φ (.tenseIota y ψ)),
      .atNom j₁ (.atIota x φ χ),
      .neg (.atNom j₁ (.atIota y ψ χ)) }
  have hFin₀ : (BranchNoms B₀).Finite :=
    finite_branchNoms_of_finite (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
  rcases Infinite.exists_notMem_finset hFin₀.toFinset with ⟨j₂, hj₂'⟩
  have hj₂ : j₂ ∉ BranchNoms B₀ := fun hm ↦ hj₂' (by simpa using hm)
  refine .step _ _ (RuleStep.atIotaT .tchflk B₀ j₁ j₂ x φ (.tenseIota y ψ)
    (by simp [B₀]) hj₂) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₁ := B₀ ∪ { .atNom j₂ (.tenseIota x φ), .atNom j₂ (.tenseIota y ψ) }
  have hFin₁ : (BranchNoms B₁).Finite := by
    rw [branchNoms_union]
    exact hFin₀.union (finite_branchNoms_of_finite (Set.Finite.insert _ (Set.finite_singleton _)))
  rcases Infinite.exists_notMem_finset hFin₁.toFinset with ⟨j₃, hj₃'⟩
  have hj₃ : j₃ ∉ BranchNoms B₁ := fun hm ↦ hj₃' (by simpa using hm)
  refine .step _ _ (RuleStep.atIotaT .tchflk B₁ j₁ j₃ x φ χ
    (by simp [B₁, B₀]) hj₃) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₂ := B₁ ∪ { .atNom j₃ (.tenseIota x φ), .atNom j₃ χ }
  refine .step _ _ (RuleStep.iota1T .tchflk B₂ j₃ x φ
    (by simp [B₂])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₃ := B₂ ∪ { .atNom j₃ (φ.substTVar x (.nom j₃)) }
  refine .step _ _ (RuleStep.iota2T .tchflk B₃ j₂ j₃ x φ
    (by decide) (by simp [B₃, B₂, B₁]) (by simp [B₃])
    (mem_branchNoms_iff.mpr ⟨.atNom j₃ (.tenseIota x φ), by simp [B₃, B₂], by simp⟩))
    fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₄ := B₃ ∪ { .atNom j₂ (.tenseAtom (.nom j₃)) }
  refine .step _ _ (RuleStep.refJ .tchflk B₄ j₂
    (mem_branchNoms_iff.mpr ⟨.atNom j₂ (.tenseIota x φ),
      by simp [B₄, B₃, B₂, B₁], by simp⟩)) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₄' := B₄ ∪ { .atNom j₂ (.tenseAtom (.nom j₂)) }
  refine .step _ _ (RuleStep.nomRule .tchflk B₄' j₂ j₃ (.tenseAtom (.nom j₂))
    (by simp [B₄', B₄]) (by simp [B₄'])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₄'' := B₄' ∪ { .atNom j₃ (.tenseAtom (.nom j₂)) }
  refine .step _ _ (RuleStep.nomRule .tchflk B₄'' j₃ j₂ χ
    (by simp [B₄'']) (by simp [B₄'', B₄', B₄, B₃, B₂])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₅ := B₄'' ∪ { .atNom j₂ χ }
  refine .step _ _ (RuleStep.negAtIotaT .tchflk B₅ j₁ j₂ y ψ χ
    (by simp [B₅, B₄'', B₄', B₄, B₃, B₂, B₁, B₀])
    (mem_branchNoms_iff.mpr
      ⟨.atNom j₂ (.tenseAtom (.nom j₃)), by simp [B₅, B₄'', B₄', B₄], by simp⟩))
    fun C hC ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · let B₆ := B₅ ∪ { .neg (.atNom j₂ (.tenseIota y ψ)) }
    refine .step _ _ (RuleStep.close .tchflk B₆ (.atNom j₂ (.tenseIota y ψ))
      (by simp [B₆, B₅, B₄'', B₄', B₄, B₃, B₂, B₁]) (by simp [B₆])) fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    exact .closed _ (by simp)
  · let B₆ := B₅ ∪ { .neg (.atNom j₂ χ) }
    refine .step _ _ (RuleStep.close .tchflk B₆ (.atNom j₂ χ)
      (by simp [B₆, B₅]) (by simp [B₆])) fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    exact .closed _ (by simp)

/-- Tableau proof of the Barcan formula
$\mathsf{F}(\exists x\,\varphi) \to \exists x\,\mathsf{F}\varphi$
in $\mathscr{TC}$ (Figure 3(c), `main.tex:465-492`). -/
theorem barcan_tabProof {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w} [Infinite Nom]
    (x : ℕ) (φ : Form Pred Cons Nom) :
    TabProof .tchflk ((Form.future (.ex x φ)).imp (.ex x (.future φ))) := by
  classical
  let barcan := (Form.future (.ex x φ)).imp (.ex x (.future φ))
  rcases Infinite.exists_notMem_finset φ.finite_noms.toFinset with ⟨j₁, hj₁'⟩
  have hj₁ : j₁ ∉ barcan.noms := fun hm ↦
    hj₁' (by simpa [barcan, Form.imp_def, Form.or_def] using hm)
  rw [tabProof_iff]
  refine ⟨j₁, hj₁, ?_⟩
  let B₀ : Set (Form Pred Cons Nom) := { .neg (.atNom j₁ barcan) }
  refine .step _ _ (RuleStep.negNeg .tchflk B₀ j₁ (.and (.neg (.neg (.future (.ex x φ))))
    (.neg (.ex x (.future φ)))) (by simp [B₀, barcan, Form.imp_def, Form.or_def])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₁ := B₀ ∪ { .atNom j₁ (.and (.neg (.neg (.future (.ex x φ)))) (.neg (.ex x (.future φ)))) }
  refine .step _ _ (RuleStep.conj .tchflk B₁ j₁ (.neg (.neg (.future (.ex x φ))))
    (.neg (.ex x (.future φ))) (by simp [B₁])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₂ := B₁ ∪ { .atNom j₁ (.neg (.neg (.future (.ex x φ)))),
    .atNom j₁ (.neg (.ex x (.future φ))) }
  refine .step _ _ (RuleStep.negElim .tchflk B₂ j₁ (.neg (.future (.ex x φ)))
    (by simp [B₂])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₃ := B₂ ∪ { .neg (.atNom j₁ (.neg (.future (.ex x φ)))) }
  refine .step _ _ (RuleStep.negNeg .tchflk B₃ j₁ (.future (.ex x φ))
    (by simp [B₃])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₄ := B₃ ∪ { .atNom j₁ (.future (.ex x φ)) }
  refine .step _ _ (RuleStep.negElim .tchflk B₄ j₁ (.ex x (.future φ))
    (by simp [B₄, B₃, B₂])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₅ := B₄ ∪ { .neg (.atNom j₁ (.ex x (.future φ))) }
  have hFin₅ : (BranchNoms B₅).Finite := by
    refine finite_branchNoms_of_finite ?_
    repeat first | apply Set.Finite.union | apply Set.Finite.insert | apply Set.finite_singleton
  rcases Infinite.exists_notMem_finset hFin₅.toFinset with ⟨j₂, hj₂'⟩
  have hj₂ : j₂ ∉ BranchNoms B₅ := fun hm ↦ hj₂' (by simpa using hm)
  refine .step _ _ (RuleStep.future .tchflk B₅ j₁ j₂ (.ex x φ)
    (by simp [B₅, B₄]) hj₂) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₆ := B₅ ∪ { .atNom j₁ (.future (.tenseAtom (.nom j₂))), .atNom j₂ (.ex x φ) }
  have hFinF₆ : (BranchFVars B₆).Finite := by
    refine finite_branchFVars_of_finite ?_
    repeat first | apply Set.Finite.union | apply Set.Finite.insert | apply Set.finite_singleton
  rcases hFinF₆.exists_notMem with ⟨a, ha⟩
  refine .step _ _ (RuleStep.ex .tchflk B₆ j₂ x a φ (by simp [B₆]) ha) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₇ := B₆ ∪ { .atNom j₂ (φ.substBVar x (.fvar a)) }
  by_cases hfx : x ∈ φ.freeBVars
  · have haB₇ : a ∈ BranchFVars B₇ :=
      mem_branchFVars_iff.mpr ⟨.atNom j₂ (φ.substBVar x (.fvar a)), by simp [B₇], by
        change a ∈ (Form.atAtom (.nom j₂) (φ.substBVar x (.fvar a))).fvars
        rw [Form.fvars_atAtom]
        exact Form.fvar_mem_fvars_substBVar hfx⟩
    refine .step _ _ (RuleStep.negEx .tchflk B₇ j₁ x (.fvar a) (.future φ)
      (by simp [B₇, B₆, B₅]) (mem_branchObjAtoms_fvar.mpr haB₇)) fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    let B₈ := B₇ ∪ { .neg (.atNom j₁ ((Form.future φ).substBVar x (.fvar a))) }
    have hneg : .neg (.atNom j₁ (.future (φ.substBVar x (.fvar a)))) ∈ B₈ := by
      have hm : Form.neg (.atNom j₁ ((Form.future φ).substBVar x (.fvar a))) ∈ B₈ := by simp [B₈]
      rwa [Form.substBVar_future] at hm
    refine .step _ _ (RuleStep.negFuture .tchflk B₈ j₁ j₂ (φ.substBVar x (.fvar a))
      hneg (by simp [B₈, B₇, B₆])) fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    let B₉ := B₈ ∪ { .neg (.atNom j₂ (φ.substBVar x (.fvar a))) }
    refine .step _ _ (RuleStep.close .tchflk B₉ (.atNom j₂ (φ.substBVar x (.fvar a)))
      (by simp [B₉, B₈, B₇]) (by simp [B₉])) fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    exact .closed _ (by simp)
  · have hFinF₇ : (BranchFVars B₇).Finite := by
      refine finite_branchFVars_of_finite ?_
      repeat first | apply Set.Finite.union | apply Set.Finite.insert | apply Set.finite_singleton
    rcases hFinF₇.exists_notMem with ⟨c, hc⟩
    refine .step _ _ (RuleStep.ned .tchflk B₇ c hc) fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    let B₈ := B₇ ∪ { .eq (.fvar c) (.fvar c) }
    have hcB₈ : c ∈ BranchFVars B₈ :=
      mem_branchFVars_iff.mpr ⟨.eq (.fvar c) (.fvar c), by simp [B₈], by simp⟩
    refine .step _ _ (RuleStep.negEx .tchflk B₈ j₁ x (.fvar c) (.future φ)
      (by simp [B₈, B₇, B₆, B₅]) (mem_branchObjAtoms_fvar.mpr hcB₈)) fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    let B₉ := B₈ ∪ { .neg (.atNom j₁ ((Form.future φ).substBVar x (.fvar c))) }
    have hsubEq : φ.substBVar x (.fvar c) = φ.substBVar x (.fvar a) :=
      Form.substBVar_of_notMem (.fvar c) (.fvar a) hfx
    have hneg : .neg (.atNom j₁ (.future (φ.substBVar x (.fvar a)))) ∈ B₉ := by
      have hm : Form.neg (.atNom j₁ ((Form.future φ).substBVar x (.fvar c))) ∈ B₉ := by simp [B₉]
      rwa [Form.substBVar_future, hsubEq] at hm
    refine .step _ _ (RuleStep.negFuture .tchflk B₉ j₁ j₂ (φ.substBVar x (.fvar a))
      hneg (by simp [B₉, B₈, B₇, B₆])) fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    let B₁₀ := B₉ ∪ { .neg (.atNom j₂ (φ.substBVar x (.fvar a))) }
    refine .step _ _ (RuleStep.close .tchflk B₁₀ (.atNom j₂ (φ.substBVar x (.fvar a)))
      (by simp [B₁₀, B₉, B₈, B₇]) (by simp [B₁₀])) fun C hC ↦ ?_
    rw [List.mem_singleton] at hC; subst hC
    exact .closed _ (by simp)

end ExampleDerivations

/-! ### Calculus Interderivability (Lemma 9, `main.tex:745`, and Figure 4, `main.tex:751`) -/

section Equivalence

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Every closed tableau in $\mathscr{TC}$ (or $\mathscr{TC}$ with `@_j ⊥ / ⊥`) can be simulated
in $\mathscr{TC}'$ (via Figure 4(b), `main.tex:751-803`, for $(\imath_2^o)$ and the corresponding
derivation for $(\imath_2^t)$) whenever the initial branch has finitely many free object variables
and nominals (Lemma 9, `main.tex:745-747`, forward direction). -/
theorem closedTab_to_prime {v : CalculusVariant} (hnc : v.allowsCut = false)
    {B : Set (Form Pred Cons Nom)}
    (hFinF : (BranchFVars B).Finite) (hFinN : (BranchNoms B).Finite)
    (h : ClosedTab v B) : ClosedTab v.toPrime B := by
  classical
  rcases closedTab_to_closedTabDepth h with ⟨n, hn⟩
  have haux : ∀ (n : ℕ) {B : Set (Form Pred Cons Nom)},
      (BranchFVars B).Finite → (BranchNoms B).Finite →
      ClosedTabDepth v n B → ClosedTab v.toPrime B := by
    intro n
    induction n with
    | zero =>
      intro B _ _ hn
      cases hn with
      | closed _ _ hbot => exact .closed B hbot
    | succ n ih =>
      intro B hFinF hFinN hn
      cases hn with
      | closed _ _ hbot => exact .closed B hbot
      | step _ _ cs hstep hch =>
        have hcs_fin := ruleStep_finite_conclusions hstep
        have childPrime (C : Set (Form Pred Cons Nom)) (hC : C ∈ cs) :
            ClosedTab v.toPrime (B ∪ C) := by
          have hFinFC : (BranchFVars (B ∪ C)).Finite := by
            rw [branchFVars_union]; exact hFinF.union (finite_branchFVars_of_finite (hcs_fin C hC))
          have hFinNC : (BranchNoms (B ∪ C)).Finite := by
            rw [branchNoms_union]; exact hFinN.union (finite_branchNoms_of_finite (hcs_fin C hC))
          exact ih hFinFC hFinNC (hch C hC)
        cases hstep with
        | close φ h₁ h₂ =>
          exact .step B _ (.close v.toPrime B φ h₁ h₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | closeAt j hat h₁ =>
          exact .step B _ (.closeAt v.toPrime B j (by simpa using hat) h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | negElim j φ h₁ =>
          exact .step B _ (.negElim v.toPrime B j φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | negNeg j φ h₁ =>
          exact .step B _ (.negNeg v.toPrime B j φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | conj j φ ψ h₁ =>
          exact .step B _ (.conj v.toPrime B j φ ψ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | negConj j φ ψ h₁ =>
          exact .step B _ (.negConj v.toPrime B j φ ψ h₁) fun C hC ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl <;> exact childPrime _ (by simp)
        | ex j x a φ h₁ ha =>
          exact .step B _ (.ex v.toPrime B j x a φ h₁ ha) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | negEx j x b φ h₁ hb =>
          exact .step B _ (.negEx v.toPrime B j x b φ h₁ hb) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | future j i φ h₁ hi =>
          exact .step B _ (.future v.toPrime B j i φ h₁ hi) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | negFuture j₁ j₂ φ h₁ h₂ =>
          exact .step B _ (.negFuture v.toPrime B j₁ j₂ φ h₁ h₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | past j i φ h₁ hi =>
          exact .step B _ (.past v.toPrime B j i φ h₁ hi) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | negPast j₁ j₂ φ h₁ h₂ =>
          exact .step B _ (.negPast v.toPrime B j₁ j₂ φ h₁ h₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | gl j₁ j₂ φ h₁ =>
          exact .step B _ (.gl v.toPrime B j₁ j₂ φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | negGl j₁ j₂ φ h₁ =>
          exact .step B _ (.negGl v.toPrime B j₁ j₂ φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | refJ j hj =>
          exact .step B _ (.refJ v.toPrime B j hj) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | nomRule j₁ j₂ φ h₁ h₂ =>
          exact .step B _ (.nomRule v.toPrime B j₁ j₂ φ h₁ h₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | bridge j₁ j₂ j₃ h₁ h₂ =>
          exact .step B _ (.bridge v.toPrime B j₁ j₂ j₃ h₁ h₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | down j x φ h₁ =>
          exact .step B _ (.down v.toPrime B j x φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | negDown j x φ h₁ =>
          exact .step B _ (.negDown v.toPrime B j x φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | eqRule j b₁ b₂ h₁ hb₁ hb₂ =>
          exact .step B _ (.eqRule v.toPrime B j b₁ b₂ h₁ hb₁ hb₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | negEq j b₁ b₂ h₁ hb₁ hb₂ =>
          exact .step B _ (.negEq v.toPrime B j b₁ b₂ h₁ hb₁ hb₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | iota1O j x y a ψ φ h₁ ha =>
          exact .step B _ (.iota1O v.toPrime B j x y a ψ φ h₁ ha) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | iota2O j x y b₁ b₂ ψ φ _ h₁ h₂ hb₁ h₃ hb₂ =>
          refine .step B _
            (.iota2OPrime v.toPrime B j x y b₁ b₂ ψ φ (by simp) h₁ hb₁ hb₂) fun C hC ↦ ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl | rfl
          · exact .step _ _ (.close v.toPrime _ (.atNom j (φ.substBVar y b₁))
              (Set.mem_union_left _ h₂) (by simp)) fun D hD ↦ by
              rw [List.mem_singleton] at hD; subst hD; exact .closed _ (by simp)
          · exact .step _ _ (.close v.toPrime _ (.atNom j (φ.substBVar y b₂))
              (Set.mem_union_left _ h₃) (by simp)) fun D hD ↦ by
              rw [List.mem_singleton] at hD; subst hD; exact .closed _ (by simp)
          · exact childPrime _ List.mem_cons_self
        | iota2OPrime j x y b₁ b₂ ψ φ _ h₁ hb₁ hb₂ =>
          exact .step B _
            (.iota2OPrime v.toPrime B j x y b₁ b₂ ψ φ (by simp) h₁ hb₁ hb₂) fun C hC ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl | rfl <;> exact childPrime _ (by simp)
        | negIotaO j x y a b ψ φ h₁ hb ha =>
          exact .step B _ (.negIotaO v.toPrime B j x y a b ψ φ h₁ hb ha) fun C hC ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl | rfl <;> exact childPrime _ (by simp)
        | iota1T j x φ h₁ =>
          exact .step B _ (.iota1T v.toPrime B j x φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | iota2T j₁ j₂ x φ _ h₁ h₂ hj₂ =>
          refine .step B _
            (.iota2TPrime v.toPrime B j₁ j₂ x φ (by simp) h₁ hj₂) fun C hC ↦ ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl
          · exact .step _ _ (.close v.toPrime _ (.atNom j₂ (φ.substTVar x (.nom j₂)))
              (Set.mem_union_left _ h₂) (by simp)) fun D hD ↦ by
              rw [List.mem_singleton] at hD; subst hD; exact .closed _ (by simp)
          · exact childPrime _ List.mem_cons_self
        | iota2TPrime j₁ j₂ x φ _ h₁ hj₂ =>
          exact .step B _ (.iota2TPrime v.toPrime B j₁ j₂ x φ (by simp) h₁ hj₂) fun C hC ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl <;> exact childPrime _ (by simp)
        | negIotaT j i x φ h₁ hi =>
          exact .step B _ (.negIotaT v.toPrime B j i x φ h₁ hi) fun C hC ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl <;> exact childPrime _ (by simp)
        | atIotaT j i x φ ψ h₁ hi =>
          exact .step B _ (.atIotaT v.toPrime B j i x φ ψ h₁ hi) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | negAtIotaT j₁ j₂ x φ ψ h₁ hj₂ =>
          exact .step B _ (.negAtIotaT v.toPrime B j₁ j₂ x φ ψ h₁ hj₂) fun C hC ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl <;> exact childPrime _ (by simp)
        | lambdaRule j x b ψ h₁ hb =>
          exact .step B _ (.lambdaRule v.toPrime B j x b ψ h₁ hb) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | negLambda j x b ψ h₁ hb =>
          exact .step B _ (.negLambda v.toPrime B j x b ψ h₁ hb) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | refObj b hb =>
          exact .step B _ (.refObj v.toPrime B b hb) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | replRule b₁ b₂ φ φ' h₁ h₂ hb₁ hb₂ hrepl =>
          exact .step B _ (.replRule v.toPrime B b₁ b₂ φ φ' h₁ h₂ hb₁ hb₂ hrepl)
            fun C hC ↦ by
              rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | ned a ha =>
          exact .step B _ (.ned v.toPrime B a ha) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childPrime _ List.mem_cons_self
        | cut _ hcut => exact absurd hcut (by rw [hnc]; decide)
  exact haux n hFinF hFinN hn

/-- Simulation from $\mathscr{TC}$ to $\mathscr{TC}'$. -/
theorem closedTab_tchflk_to_prime {B : Set (Form Pred Cons Nom)}
    (hFinF : (BranchFVars B).Finite) (hFinN : (BranchNoms B).Finite)
    (h : ClosedTab .tchflk B) : ClosedTab .tchflkPrime B :=
  closedTab_to_prime rfl hFinF hFinN h

/-- Simulation from $\mathscr{TC}$ with `@_j ⊥ / ⊥` to $\mathscr{TC}'$ with `@_j ⊥ / ⊥`. -/
theorem closedTab_tchflkAtBot_to_primeAtBot {B : Set (Form Pred Cons Nom)}
    (hFinF : (BranchFVars B).Finite) (hFinN : (BranchNoms B).Finite)
    (h : ClosedTab .tchflkAtBot B) : ClosedTab .tchflkPrimeAtBot B :=
  closedTab_to_prime rfl hFinF hFinN h

/-- Every closed tableau in $\mathscr{TC}'$ (or $\mathscr{TC}'$ with `@_j ⊥ / ⊥`) can be
simulated in $\mathscr{TC} + (\mathsf{cut})$ (preserving `allowsAtBot`), via
Figure 4(a) (`main.tex:751-803`) for $(\imath_2^o)'$ and the corresponding cut derivation for
$(\imath_2^t)'$. -/
theorem closedTab_to_cut [Infinite Nom] {v : CalculusVariant} {B : Set (Form Pred Cons Nom)}
    (hFinF : (BranchFVars B).Finite) (hFinN : (BranchNoms B).Finite)
    (h : ClosedTab v B) : ClosedTab v.toCut B := by
  classical
  rcases closedTab_to_closedTabDepth h with ⟨n, hn⟩
  have haux : ∀ (n : ℕ) {B : Set (Form Pred Cons Nom)},
      (BranchFVars B).Finite → (BranchNoms B).Finite →
      ClosedTabDepth v n B → ClosedTab v.toCut B := by
    intro n
    induction n with
    | zero =>
      intro B _ _ hn
      cases hn with
      | closed _ _ hbot => exact .closed B hbot
    | succ n ih =>
      intro B hFinF hFinN hn
      cases hn with
      | closed _ _ hbot => exact .closed B hbot
      | step _ _ cs hstep hch =>
        have hcs_fin := ruleStep_finite_conclusions hstep
        have childCut (C : Set (Form Pred Cons Nom)) (hC : C ∈ cs) :
            ClosedTab v.toCut (B ∪ C) := by
          have hFinFC : (BranchFVars (B ∪ C)).Finite := by
            rw [branchFVars_union]; exact hFinF.union (finite_branchFVars_of_finite (hcs_fin C hC))
          have hFinNC : (BranchNoms (B ∪ C)).Finite := by
            rw [branchNoms_union]; exact hFinN.union (finite_branchNoms_of_finite (hcs_fin C hC))
          exact ih hFinFC hFinNC (hch C hC)
        cases hstep with
        | close φ h₁ h₂ =>
          exact .step B _ (.close v.toCut B φ h₁ h₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | closeAt j hat h₁ =>
          exact .step B _ (.closeAt v.toCut B j (by simpa using hat) h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | negElim j φ h₁ =>
          exact .step B _ (.negElim v.toCut B j φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | negNeg j φ h₁ =>
          exact .step B _ (.negNeg v.toCut B j φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | conj j φ ψ h₁ =>
          exact .step B _ (.conj v.toCut B j φ ψ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | negConj j φ ψ h₁ =>
          exact .step B _ (.negConj v.toCut B j φ ψ h₁) fun C hC ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl <;> exact childCut _ (by simp)
        | ex j x a φ h₁ ha =>
          exact .step B _ (.ex v.toCut B j x a φ h₁ ha) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | negEx j x b φ h₁ hb =>
          exact .step B _ (.negEx v.toCut B j x b φ h₁ hb) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | future j i φ h₁ hi =>
          exact .step B _ (.future v.toCut B j i φ h₁ hi) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | negFuture j₁ j₂ φ h₁ h₂ =>
          exact .step B _ (.negFuture v.toCut B j₁ j₂ φ h₁ h₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | past j i φ h₁ hi =>
          exact .step B _ (.past v.toCut B j i φ h₁ hi) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | negPast j₁ j₂ φ h₁ h₂ =>
          exact .step B _ (.negPast v.toCut B j₁ j₂ φ h₁ h₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | gl j₁ j₂ φ h₁ =>
          exact .step B _ (.gl v.toCut B j₁ j₂ φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | negGl j₁ j₂ φ h₁ =>
          exact .step B _ (.negGl v.toCut B j₁ j₂ φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | refJ j hj =>
          exact .step B _ (.refJ v.toCut B j hj) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | nomRule j₁ j₂ φ h₁ h₂ =>
          exact .step B _ (.nomRule v.toCut B j₁ j₂ φ h₁ h₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | bridge j₁ j₂ j₃ h₁ h₂ =>
          exact .step B _ (.bridge v.toCut B j₁ j₂ j₃ h₁ h₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | down j x φ h₁ =>
          exact .step B _ (.down v.toCut B j x φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | negDown j x φ h₁ =>
          exact .step B _ (.negDown v.toCut B j x φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | eqRule j b₁ b₂ h₁ hb₁ hb₂ =>
          exact .step B _ (.eqRule v.toCut B j b₁ b₂ h₁ hb₁ hb₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | negEq j b₁ b₂ h₁ hb₁ hb₂ =>
          exact .step B _ (.negEq v.toCut B j b₁ b₂ h₁ hb₁ hb₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | iota1O j x y a ψ φ h₁ ha =>
          exact .step B _ (.iota1O v.toCut B j x y a ψ φ h₁ ha) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | iota2O j x y b₁ b₂ ψ φ _ h₁ h₂ hb₁ h₃ hb₂ =>
          exact .step B _ (.iota2O v.toCut B j x y b₁ b₂ ψ φ (by simp) h₁ h₂ hb₁ h₃ hb₂)
            fun C hC ↦ by
              rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | iota2OPrime j x y b₁ b₂ ψ φ _ h₁ hb₁ hb₂ =>
          let φ₁ := Form.atNom j (φ.substBVar y b₁)
          let φ₂ := Form.atNom j (φ.substBVar y b₂)
          refine .step B _ (.cut v.toCut B φ₁ (by simp)) fun C hC ↦ ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl
          · refine .step (B ∪ {φ₁}) _ (.cut v.toCut (B ∪ {φ₁}) φ₂ (by simp)) fun D hD ↦ ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
            rcases hD with rfl | rfl
            · have hB₁₂_F : (BranchFVars ((B ∪ {φ₁}) ∪ {φ₂})).Finite := by
                rw [branchFVars_union, branchFVars_union]
                exact (hFinF.union (finite_branchFVars_of_finite (Set.finite_singleton _))).union
                  (finite_branchFVars_of_finite (Set.finite_singleton _))
              have hB₁₂_N : (BranchNoms ((B ∪ {φ₁}) ∪ {φ₂})).Finite := by
                rw [branchNoms_union, branchNoms_union]
                exact (hFinN.union (finite_branchNoms_of_finite (Set.finite_singleton _))).union
                  (finite_branchNoms_of_finite (Set.finite_singleton _))
              have hb₁' : b₁ ∈ BranchObjAtoms ((B ∪ {φ₁}) ∪ {φ₂}) :=
                branchObjAtoms_mono (Set.subset_union_left.trans Set.subset_union_left) hb₁
              have hb₂' : b₂ ∈ BranchObjAtoms ((B ∪ {φ₁}) ∪ {φ₂}) :=
                branchObjAtoms_mono (Set.subset_union_left.trans Set.subset_union_left) hb₂
              refine .step _ _ (.iota2O v.toCut _ j x y b₁ b₂ ψ φ (by simp)
                (Set.mem_union_left _ (Set.mem_union_left _ h₁))
                (Set.mem_union_left _ (Set.mem_union_right _ rfl)) hb₁'
                (Set.mem_union_right _ rfl) hb₂') fun E hE ↦ ?_
              rw [List.mem_singleton] at hE; subst hE
              have hFinFE : (BranchFVars (((B ∪ {φ₁}) ∪ {φ₂}) ∪ {.eq b₁ b₂})).Finite := by
                rw [branchFVars_union]
                exact hB₁₂_F.union (finite_branchFVars_of_finite (Set.finite_singleton _))
              have hFinNE : (BranchNoms (((B ∪ {φ₁}) ∪ {φ₂}) ∪ {.eq b₁ b₂})).Finite := by
                rw [branchNoms_union]
                exact hB₁₂_N.union (finite_branchNoms_of_finite (Set.finite_singleton _))
              exact (childCut {.eq b₁ b₂} (by simp)).mono
                (fun χ hχ ↦ by
                  rcases hχ with hB | hEq
                  · exact .inl (.inl (.inl hB))
                  · exact .inr hEq)
                hFinFE hFinNE
            · have hFinF₂ : (BranchFVars ((B ∪ {φ₁}) ∪ {.neg φ₂})).Finite := by
                rw [branchFVars_union, branchFVars_union]
                exact (hFinF.union (finite_branchFVars_of_finite (Set.finite_singleton _))).union
                  (finite_branchFVars_of_finite (Set.finite_singleton _))
              have hFinN₂ : (BranchNoms ((B ∪ {φ₁}) ∪ {.neg φ₂})).Finite := by
                rw [branchNoms_union, branchNoms_union]
                exact (hFinN.union (finite_branchNoms_of_finite (Set.finite_singleton _))).union
                  (finite_branchNoms_of_finite (Set.finite_singleton _))
              exact (childCut {.neg φ₂} (by simp [φ₂])).mono
                (fun χ hχ ↦ by
                  rcases hχ with hB | hneg2
                  · exact .inl (.inl hB)
                  · exact .inr hneg2)
                hFinF₂ hFinN₂
          · exact childCut {.neg φ₁} (by simp [φ₁])
        | negIotaO j x y a b ψ φ h₁ hb ha =>
          exact .step B _ (.negIotaO v.toCut B j x y a b ψ φ h₁ hb ha) fun C hC ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl | rfl <;> exact childCut _ (by simp)
        | iota1T j x φ h₁ =>
          exact .step B _ (.iota1T v.toCut B j x φ h₁) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | iota2T j₁ j₂ x φ _ h₁ h₂ hj₂ =>
          exact .step B _ (.iota2T v.toCut B j₁ j₂ x φ (by simp) h₁ h₂ hj₂) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | iota2TPrime j₁ j₂ x φ _ h₁ hj₂ =>
          let φ₁ := Form.atNom j₂ (φ.substTVar x (.nom j₂))
          refine .step B _ (.cut v.toCut B φ₁ (by simp)) fun C hC ↦ ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl
          · have hj₂' : j₂ ∈ BranchNoms (B ∪ {φ₁}) :=
              branchNoms_mono Set.subset_union_left hj₂
            refine .step (B ∪ {φ₁}) _ (.iota2T v.toCut (B ∪ {φ₁}) j₁ j₂ x φ (by simp)
              (Set.mem_union_left _ h₁) (Set.mem_union_right _ rfl) hj₂') fun D hD ↦ ?_
            rw [List.mem_singleton] at hD; subst hD
            have hFinFD :
                (BranchFVars ((B ∪ {φ₁}) ∪ {.atNom j₁ (.tenseAtom (.nom j₂))})).Finite := by
              rw [branchFVars_union, branchFVars_union]
              exact (hFinF.union (finite_branchFVars_of_finite (Set.finite_singleton _))).union
                (finite_branchFVars_of_finite (Set.finite_singleton _))
            have hFinND :
                (BranchNoms ((B ∪ {φ₁}) ∪ {.atNom j₁ (.tenseAtom (.nom j₂))})).Finite := by
              rw [branchNoms_union, branchNoms_union]
              exact (hFinN.union (finite_branchNoms_of_finite (Set.finite_singleton _))).union
                (finite_branchNoms_of_finite (Set.finite_singleton _))
            exact (childCut {.atNom j₁ (.tenseAtom (.nom j₂))} (by simp)).mono
              (fun χ hχ ↦ by
                rcases hχ with hB | hJ
                · exact .inl (.inl hB)
                · exact .inr hJ)
              hFinFD hFinND
          · exact childCut {.neg φ₁} (by simp [φ₁])
        | negIotaT j i x φ h₁ hi =>
          exact .step B _ (.negIotaT v.toCut B j i x φ h₁ hi) fun C hC ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl <;> exact childCut _ (by simp)
        | atIotaT j i x φ ψ h₁ hi =>
          exact .step B _ (.atIotaT v.toCut B j i x φ ψ h₁ hi) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | negAtIotaT j₁ j₂ x φ ψ h₁ hj₂ =>
          exact .step B _ (.negAtIotaT v.toCut B j₁ j₂ x φ ψ h₁ hj₂) fun C hC ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl <;> exact childCut _ (by simp)
        | lambdaRule j x b ψ h₁ hb =>
          exact .step B _ (.lambdaRule v.toCut B j x b ψ h₁ hb) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | negLambda j x b ψ h₁ hb =>
          exact .step B _ (.negLambda v.toCut B j x b ψ h₁ hb) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | refObj b hb =>
          exact .step B _ (.refObj v.toCut B b hb) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | replRule b₁ b₂ φ φ' h₁ h₂ hb₁ hb₂ hrepl =>
          exact .step B _ (.replRule v.toCut B b₁ b₂ φ φ' h₁ h₂ hb₁ hb₂ hrepl)
            fun C hC ↦ by
              rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | ned a ha =>
          exact .step B _ (.ned v.toCut B a ha) fun C hC ↦ by
            rw [List.mem_singleton] at hC; subst hC; exact childCut _ List.mem_cons_self
        | cut φ _ =>
          exact .step B _ (.cut v.toCut B φ (by simp)) fun C hC ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl <;> exact childCut _ (by simp)
  exact haux n hFinF hFinN hn

/-- Simulation from $\mathscr{TC}'$ to $\mathscr{TC} + (\mathsf{cut})$.
-/
theorem closedTab_tchflkPrime_to_cut [Infinite Nom] {B : Set (Form Pred Cons Nom)}
    (hFinF : (BranchFVars B).Finite) (hFinN : (BranchNoms B).Finite)
    (h : ClosedTab .tchflkPrime B) : ClosedTab .tchflkCut B :=
  closedTab_to_cut hFinF hFinN h

/-- Simulation from $\mathscr{TC}'$ with `@_j ⊥ / ⊥` to $\mathscr{TC} + (\mathsf{cut})$ with
`@_j ⊥ / ⊥`. -/
theorem closedTab_tchflkPrimeAtBot_to_cutAtBot [Infinite Nom] {B : Set (Form Pred Cons Nom)}
    (hFinF : (BranchFVars B).Finite) (hFinN : (BranchNoms B).Finite)
    (h : ClosedTab .tchflkPrimeAtBot B) : ClosedTab .tchflkCutAtBot B :=
  closedTab_to_cut hFinF hFinN h

end Equivalence

end Papers.arxiv_2412_01484
