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

public import Papers.arxiv_2412_01484.Completeness
public import Papers.arxiv_2412_01484.Interpolation

/-!
# Non-Vacuity Witnesses for `IsHintikkaBranch` and `ClosedTabWithCut`

This module provides unconditional non-degenerate joint-hypothesis witnesses for:
- `IsHintikkaBranch`, `sim_equivalence`, `approx_equivalence`,
  `IsHintikkaBranch.objRepl_iff`, `IsHintikkaBranch.atNom_iff`, and `branchModel_sat_of_mem` /
  `branchModel_not_sat_of_neg_mem` on a non-trivial 2-world, 2-object saturated branch;
- `ClosedTabWithCut .tchflkPrimeAtBot` and `cut_admissible_tchflkPrimeAtBot` via an explicit
  `ClosedTabWithCut.cut` derivation.
-/

public section

namespace Papers.arxiv_2412_01484

/-- Unconditional non-degenerate joint-hypothesis witness for `IsHintikkaBranch`,
`sim_equivalence`, `approx_equivalence`, `IsHintikkaBranch.objRepl_iff`,
`IsHintikkaBranch.atNom_iff`, `branchModel_sat_of_mem`, `branchModel_not_sat_of_neg_mem`, and
`branchModel_sat_atNom_or_neg` on a 2-world, 2-object saturated branch. -/
theorem hintikkaBranch_nondegenerate_witness :
    ∃ (Pred₀ : ℕ → Type) (Cons₀ : Type) (B₀ : Set (Form Pred₀ Cons₀ ℕ))
      (hB₀ : IsHintikkaBranch B₀) (j₀ j₁ j₂ : ℕ) (c₀ c₁ c₂ : Cons₀)
      (ψ₀ ψ₁ : Form Pred₀ Cons₀ ℕ),
      Nontrivial (BranchTime hB₀) ∧
      Nontrivial (BranchObj hB₀) ∧
      Equivalence (SimRel B₀) ∧
      Equivalence (ApproxRel B₀) ∧
      ψ₀.NoFreeBinders ∧
      ψ₁.NoFreeBinders ∧
      j₀ ≠ j₁ ∧
      c₀ ≠ c₁ ∧
      j₀ ∈ BranchNoms B₀ ∧
      j₂ ∈ BranchNoms B₀ ∧
      (.cons c₀ : ObjAtom Cons₀) ∈ BranchObjAtoms B₀ ∧
      (.cons c₂ : ObjAtom Cons₀) ∈ BranchObjAtoms B₀ ∧
      .atNom j₀ ψ₀ ∈ B₀ ∧
      .neg (.atNom j₁ ψ₀) ∈ B₀ ∧
      .neg (.atNom j₀ ψ₁) ∈ B₀ ∧
      .atNom j₀ (.tenseAtom (.nom j₂)) ∈ B₀ ∧
      .eq (.cons c₀) (.cons c₂) ∈ B₀ ∧
      Sat (branchModel hB₀) ((branchModel hB₀).interpNom j₀) (branchAssign hB₀) ψ₀ ∧
      ¬ Sat (branchModel hB₀) ((branchModel hB₀).interpNom j₁) (branchAssign hB₀) ψ₀ ∧
      ¬ Sat (branchModel hB₀) ((branchModel hB₀).interpNom j₀) (branchAssign hB₀) ψ₁ := by
  let P0 : Form (fun _ : ℕ ↦ ℕ) ℕ ℕ := .pred (n := 1) 0 (fun _ ↦ .cons 0)
  let P1 : Form (fun _ : ℕ ↦ ℕ) ℕ ℕ := .pred (n := 1) 0 (fun _ ↦ .cons 1)
  let Γ : Set (Form (fun _ : ℕ ↦ ℕ) ℕ ℕ) :=
    { .atNom 0 P0, .neg (.atNom 1 P0), .neg (.atNom 0 P1),
      .atNom 0 (.tenseAtom (.nom 2)), .eq (.cons 0) (.cons 2) }
  have hFin : Γ.Finite := by
    refine (((((Set.finite_singleton _).insert _).insert _).insert _).insert _)
  have hNoms : (BranchNoms Γ).Nonempty :=
    ⟨0, mem_branchNoms_iff.mpr ⟨.atNom 0 P0, by simp [Γ], by simp [P0]⟩⟩
  have hSat : SetSatisfiable.{0, 0, 0, 0, 0} Γ := by
    let F2 : TenseFrame.{0, 0} :=
      { Time := Fin 2
        Obj := Fin 2
        prec := ∅
        nonemptyTime := ⟨0⟩
        nonemptyObj := ⟨0⟩ }
    let M2 : TenseModel.{0, 0, 0, 0, 0} (fun _ : ℕ ↦ ℕ) ℕ ℕ :=
      { frame := F2
        interpNom := fun n ↦ if n = 1 then 1 else 0
        interpCons := fun c ↦ if c = 1 then 1 else 0
        interpPred := fun {n} _ t ↦ { args : Fin n → Fin 2 | t = 0 ∧ ∀ i : Fin n, args i = 0 } }
    refine (setSatisfiable_iff _).mpr ⟨M2, 0, Assignment.default F2, fun θ hθ ↦ ?_⟩
    simp only [Γ, Set.mem_insert_iff, Set.mem_singleton_iff] at hθ
    rcases hθ with rfl | rfl | rfl | rfl | rfl
    · simp only [P0, sat_atAtom, sat_pred, evalTenseAtom_nom, evalObjAtom_cons, M2]
      decide
    · simp only [P0, sat_neg, sat_atAtom, sat_pred, evalTenseAtom_nom, evalObjAtom_cons, M2]
      decide
    · simp only [P1, sat_neg, sat_atAtom, sat_pred, evalTenseAtom_nom, evalObjAtom_cons, M2]
      decide
    · simp [sat_atAtom, sat_tenseAtom, evalTenseAtom_nom, M2]
    · simp [sat_eq, evalObjAtom_cons, M2]
  have hCons : ¬ ClosedTab .tchflkPrimeAtBot Γ := fun hc ↦ closedTab_unsat hc hSat
  rcases exists_hintikka_of_consistent_finite hFin hNoms hCons with
    ⟨Pred₀, Cons₀, fP, fC, fN, B₀, hB₀, hfP, hfC, hfN, hmem⟩
  rcases hmem (.atNom 0 P0) (by simp [Γ]) with ⟨φ₁, hφ₁B, hφ₁m⟩
  rcases Form.mapSymbols_eq_atNom fP fC fN hφ₁m with ⟨j₀, ψ₀, rfl, hj₀, hψ₀m⟩
  rcases Form.mapSymbols_eq_pred1 fP fC fN hψ₀m with ⟨p₀, c₀, rfl, hp₀, hc₀⟩
  rcases hmem (.neg (.atNom 1 P0)) (by simp [Γ]) with ⟨φ₂, hφ₂B, hφ₂m⟩
  rcases Form.mapSymbols_eq_neg_atNom fP fC fN hφ₂m with ⟨j₁, ψ₀', rfl, hj₁, hψ₀'m⟩
  have hψ₀eq : ψ₀' = .pred (n := 1) p₀ (fun _ ↦ .cons c₀) :=
    Form.mapSymbols_injective fP fC fN (@hfP) hfC hfN (hψ₀'m.trans hψ₀m.symm)
  rw [hψ₀eq] at hφ₂B
  rcases hmem (.neg (.atNom 0 P1)) (by simp [Γ]) with ⟨φ₃, hφ₃B, hφ₃m⟩
  rcases Form.mapSymbols_eq_neg_atNom fP fC fN hφ₃m with ⟨j₀', ψ₁, rfl, hj₀', hψ₁m⟩
  rcases Form.mapSymbols_eq_pred1 fP fC fN hψ₁m with ⟨p₁, c₁, rfl, hp₁, hc₁⟩
  have hj₀'eq : j₀' = j₀ := hfN (hj₀'.trans hj₀.symm)
  have hp₁eq : p₁ = p₀ := hfP (hp₁.trans hp₀.symm)
  rw [hj₀'eq, hp₁eq] at hφ₃B
  rcases hmem (.atNom 0 (.tenseAtom (.nom 2))) (by simp [Γ]) with ⟨φ₄, hφ₄B, hφ₄m⟩
  rcases Form.mapSymbols_eq_atNom fP fC fN hφ₄m with ⟨j₀'', χ₄, rfl, hj₀'', hχ₄m⟩
  rcases Form.mapSymbols_eq_tenseAtom_nom fP fC fN hχ₄m with ⟨j₂, rfl, _⟩
  have hj₀''eq : j₀'' = j₀ := hfN (hj₀''.trans hj₀.symm)
  rw [hj₀''eq] at hφ₄B
  rcases hmem (.eq (.cons 0) (.cons 2)) (by simp [Γ]) with ⟨φ₅, hφ₅B, hφ₅m⟩
  rcases Form.mapSymbols_eq_eq_cons fP fC fN hφ₅m with ⟨c₀', c₂, rfl, hc₀', hc₂⟩
  have hc₀'eq : c₀' = c₀ := hfC (hc₀'.trans hc₀.symm)
  rw [hc₀'eq] at hφ₅B
  have hnfb₀ : (.pred (n := 1) p₀ (fun _ ↦ .cons c₀) : Form Pred₀ Cons₀ ℕ).NoFreeBinders := by
    rw [Form.noFreeBinders_iff]; simp
  have hnfb₁ : (.pred (n := 1) p₀ (fun _ ↦ .cons c₁) : Form Pred₀ Cons₀ ℕ).NoFreeBinders := by
    rw [Form.noFreeBinders_iff]; simp
  have hsat₀ := branchModel_sat_of_mem hB₀ hnfb₀ hφ₁B
  have hnsat₁ := branchModel_not_sat_of_neg_mem hB₀ hnfb₀ hφ₂B
  have hnsatO := branchModel_not_sat_of_neg_mem hB₀ hnfb₁ hφ₃B
  have hneTime : (branchModel hB₀).interpNom j₀ ≠ (branchModel hB₀).interpNom j₁ := by
    intro heq
    rw [heq] at hsat₀
    exact hnsat₁ hsat₀
  have hneObj : evalObjAtom (branchModel hB₀) (branchAssign hB₀) (.cons c₀) ≠
      evalObjAtom (branchModel hB₀) (branchAssign hB₀) (.cons c₁) := by
    intro heq
    rw [sat_pred] at hsat₀ hnsatO
    have heqFun :
        (fun _ : Fin 1 ↦ evalObjAtom (branchModel hB₀) (branchAssign hB₀) (.cons c₀)) =
          (fun _ : Fin 1 ↦ evalObjAtom (branchModel hB₀) (branchAssign hB₀) (.cons c₁)) := by
      ext _; exact heq
    rw [heqFun] at hsat₀
    exact hnsatO hsat₀
  have hneJ : j₀ ≠ j₁ := fun h ↦ by
    subst h
    exact absurd (hj₀.symm.trans hj₁) (by decide)
  have hneC : c₀ ≠ c₁ := fun h ↦ by
    subst h
    exact absurd (hc₀.symm.trans hc₁) (by decide)
  exact ⟨Pred₀, Cons₀, B₀, hB₀, j₀, j₁, j₂, c₀, c₁, c₂,
    .pred (n := 1) p₀ (fun _ ↦ .cons c₀), .pred (n := 1) p₀ (fun _ ↦ .cons c₁),
    ⟨⟨_, _, hneTime⟩⟩, ⟨⟨_, _, hneObj⟩⟩, sim_equivalence hB₀, approx_equivalence hB₀,
    hnfb₀, hnfb₁, hneJ, hneC,
    mem_branchNoms_iff.mpr ⟨_, hφ₁B, by simp⟩,
    mem_branchNoms_iff.mpr ⟨_, hφ₄B, by simp⟩,
    mem_branchObjAtoms_cons.mpr (mem_branchCons_iff.mpr ⟨_, hφ₁B, by simp⟩),
    mem_branchObjAtoms_cons.mpr (mem_branchCons_iff.mpr ⟨_, hφ₅B, by simp⟩),
    hφ₁B, hφ₂B, hφ₃B, hφ₄B, hφ₅B, hsat₀, hnsat₁, hnsatO⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `cut_admissible_tchflkPrimeAtBot`:
constructs an explicit `ClosedTabWithCut .tchflkPrimeAtBot` derivation on `P(c₀) ∨ ¬P(c₀)` that
genuinely invokes `ClosedTabWithCut.cut` on `@_0 P(c₀)` and produces a cut-free `.tchflkPrimeAtBot`
proof. -/
theorem cut_admissible_tchflkPrimeAtBot_witness :
    let p₀ : Form (fun _ : ℕ ↦ ℕ) ℕ ℕ := .pred (n := 1) 0 (fun _ ↦ .cons 0)
    let lem : Form (fun _ : ℕ ↦ ℕ) ℕ ℕ := .or p₀ (.neg p₀)
    lem.IsSentence ∧
    (0 : ℕ) ∉ lem.noms ∧
    ClosedTabWithCut .tchflkPrimeAtBot {.neg (.atNom 0 lem)} ∧
    TabProof .tchflkPrimeAtBot lem := by
  intro p₀ lem
  have hsent : lem.IsSentence := by rw [Form.isSentence_iff]; simp [lem, p₀]
  have hj : (0 : ℕ) ∉ lem.noms := by simp [lem, p₀]
  have hcut : ClosedTabWithCut .tchflkPrimeAtBot {.neg (.atNom 0 lem)} := by
    let B₀ : Set (Form (fun _ : ℕ ↦ ℕ) ℕ ℕ) := {.neg (.atNom 0 lem)}
    refine .cut B₀ (.atNom 0 p₀) ?_ ?_
    · let B₁ := B₀ ∪ {.atNom 0 p₀}
      refine .step B₁ _ (.negNeg .tchflkPrimeAtBot B₁ 0 (.and (.neg p₀) (.neg (.neg p₀)))
        (by simp [B₁, B₀, lem, Form.or_def])) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      let B₂ := B₁ ∪ {.atNom 0 (.and (.neg p₀) (.neg (.neg p₀)))}
      refine .step B₂ _ (.conj .tchflkPrimeAtBot B₂ 0 (.neg p₀) (.neg (.neg p₀))
        (by simp [B₂])) fun D hD ↦ ?_
      rw [List.mem_singleton] at hD; subst hD
      let B₃ := B₂ ∪ {.atNom 0 (.neg p₀), .atNom 0 (.neg (.neg p₀))}
      refine .step B₃ _ (.negElim .tchflkPrimeAtBot B₃ 0 p₀ (by simp [B₃])) fun E hE ↦ ?_
      rw [List.mem_singleton] at hE; subst hE
      let B₄ := B₃ ∪ {.neg (.atNom 0 p₀)}
      refine .step B₄ _ (.close .tchflkPrimeAtBot B₄ (.atNom 0 p₀)
        (by simp [B₄, B₃, B₂, B₁]) (by simp [B₄])) fun F hF ↦ ?_
      rw [List.mem_singleton] at hF; subst hF
      exact .closed _ (by simp)
    · let R₁ := B₀ ∪ {.neg (.atNom 0 p₀)}
      refine .step R₁ _ (.negNeg .tchflkPrimeAtBot R₁ 0 (.and (.neg p₀) (.neg (.neg p₀)))
        (by simp [R₁, B₀, lem, Form.or_def])) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      let R₂ := R₁ ∪ {.atNom 0 (.and (.neg p₀) (.neg (.neg p₀)))}
      refine .step R₂ _ (.conj .tchflkPrimeAtBot R₂ 0 (.neg p₀) (.neg (.neg p₀))
        (by simp [R₂])) fun D hD ↦ ?_
      rw [List.mem_singleton] at hD; subst hD
      let R₃ := R₂ ∪ {.atNom 0 (.neg p₀), .atNom 0 (.neg (.neg p₀))}
      refine .step R₃ _ (.negElim .tchflkPrimeAtBot R₃ 0 (.neg p₀) (by simp [R₃])) fun E hE ↦ ?_
      rw [List.mem_singleton] at hE; subst hE
      let R₄ := R₃ ∪ {.neg (.atNom 0 (.neg p₀))}
      refine .step R₄ _ (.negNeg .tchflkPrimeAtBot R₄ 0 p₀ (by simp [R₄])) fun F hF ↦ ?_
      rw [List.mem_singleton] at hF; subst hF
      let R₅ := R₄ ∪ {.atNom 0 p₀}
      refine .step R₅ _ (.close .tchflkPrimeAtBot R₅ (.atNom 0 p₀)
        (by simp [R₅]) (by simp [R₅, R₄, R₃, R₂, R₁])) fun G hG ↦ ?_
      rw [List.mem_singleton] at hG; subst hG
      exact .closed _ (by simp)
  exact ⟨hsent, hj, hcut, cut_admissible_tchflkPrimeAtBot hsent.noFreeBinders ⟨0, hj, hcut⟩⟩

end Papers.arxiv_2412_01484
