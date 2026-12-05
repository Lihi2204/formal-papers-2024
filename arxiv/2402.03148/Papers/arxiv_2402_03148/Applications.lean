module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Kees van Berkel, "Proof Theory
   and Decision Procedures for Deontic STIT Logics", arXiv:2402.03148 (v1),
   https://arxiv.org/abs/2402.03148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03148.Calculus

/-!
# Applications to Automated Normative Reasoning

Formalizes Section 5 (`application.tex`) of Lyon and van Berkel, "Proof Theory and Decision
Procedures for Deontic STIT Logics" (`arXiv:2402.03148v1`), covering single-agent normative
reasoning in `DS_1^0` and `G3DS_1^0` under standard Lean axioms:

- **Duty Checking** (`application.tex`, Section 5.1, `fig:countermodel_1`): the stable sequent
  `dutyStableSequent`, the four-world countermodel `dutyCountermodel` refuting `dutyQueryFormula`,
  and `G3DS_1^0` derivations establishing obligation to go by foot under the strengthened
  condition `□(noon → foot)`.
- **Compliance Checking** (`application.tex`, Section 5.2): consistency witness
  `trafficViolationConsistent` showing that consistency does not imply compliance, and the
  three-world countermodel `complianceModel` showing that taking the car complies with the
  promise to return the hammer before noon.
- **Joint Fulfillment Checking** (`application.tex`, Section 5.3): `G3DS_1^0` derivations
  showing that mutually exclusive obligatory choices are jointly unsatisfiable in `DS_1^0`,
  covering both the core implication and the full seven-assumption formula (accounting for the
  contrapositive formulation in `application.tex:214` vs. `218`, where `\clean` expands to
  `\noon`).

## Main declarations
- `Papers.arxiv_2402_03148.dutyQueryFormula`, `dutyStableSequent`, `dutyCountermodel`,
  `dutyCountermodel_not_satisfies`, `dutyQueryFormula_not_valid`, `dutyQueryFormula_not_provable`.
- `Papers.arxiv_2402_03148.dutyStrengthenedBase_derives`, `dutyStrengthened_derives`,
  `dutyStrengthenedBase_derivable`, `dutyStrengthened_derivable`.
- `Papers.arxiv_2402_03148.trafficViolationConsistent`, `complianceQueryFormula`,
  `complianceModel`, `compliance_not_valid`, `compliance_not_provable`.
- `Papers.arxiv_2402_03148.jointFulfillmentCoreFormula`, `jointFulfillmentFullFormula`,
  `jointFulfillmentCore_derives`, `jointFulfillmentFull_derives`,
  `jointFulfillmentCore_derivable`, `jointFulfillmentFull_derivable`,
  `jointFulfillmentFull_unsatisfiable`.

## Source correspondence
- `application.tex`: Sections 5.1, 5.2, and 5.3, and `fig:countermodel_1`.
-/

namespace Papers.arxiv_2402_03148

public section

/-! ### Propositional Variables -/

/-- Propositional variable representing arriving at Kai's place before noon. -/
def noon : ℕ := 0

/-- Propositional variable representing going by foot. -/
def foot : ℕ := 1

/-- Propositional variable representing taking the car. -/
def car : ℕ := 2

/-- Propositional variable representing Jade driving on the left-hand side of the road. -/
def leftJade : ℕ := 3

/-- Propositional variable representing Jade driving on the right-hand side of the road. -/
def rightJade : ℕ := 4

/-- Propositional variable representing picking up the package at the post office. -/
def post : ℕ := 5

theorem noon_def : noon = 0 := by rfl
theorem foot_def : foot = 1 := by rfl
theorem car_def : car = 2 := by rfl
theorem leftJade_def : leftJade = 3 := by rfl
theorem rightJade_def : rightJade = 4 := by rfl
theorem post_def : post = 5 := by rfl

/-- Helper constructing a single-agent `DS_1^0`-frame over `Fin (m + 1)` with discrete choice
cells (identity equivalence relation) and a single obligatory world `i₀`. -/
private def discreteSingleAgentFrame (m : ℕ) (i₀ : Fin (m + 1)) : DSFrame (Fin (m + 1)) 1 0 where
  nonempty := ⟨0⟩
  rel _ := {p : Fin (m + 1) × Fin (m + 1) | p.1 = p.2}
  ideal _ := {w : Fin (m + 1) | w = i₀}
  c1 _ := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  c2 u := ⟨u 0, fun i ↦ by rw [Subsingleton.elim i 0]; rfl⟩
  c3 hk := by cases hk
  d2 _ := ⟨i₀, rfl⟩
  d3 _ {_ _} hw hrel := hrel.symm.trans hw

/-! ### Duty Checking -/

section DutyChecking

/-- Duty-checking query formula testing whether Yara is obliged to go by foot given that walking
suffices to arrive before noon. -/
def dutyQueryFormula : Formula 1 :=
  Formula.imp
    (.and (.ought 0 (.var noon))
      (.and (.dia (.agBox 0 (.nvar noon)))
        (.and (.dia (.agBox 0 (.var foot)))
          (.box (Formula.imp (.var foot) (.var noon))))))
    (.ought 0 (.var foot))

theorem dutyQueryFormula_def :
    dutyQueryFormula =
      Formula.imp
        (.and (.ought 0 (.var noon))
          (.and (.dia (.agBox 0 (.nvar noon)))
            (.and (.dia (.agBox 0 (.var foot)))
              (.box (Formula.imp (.var foot) (.var noon))))))
        (.ought 0 (.var foot)) := by rfl

/-- Stable sequent generated by proof search on `dutyQueryFormula`, with world labels
`w = 0`, `u = 1`, `v = 2`, and `z = 3`. -/
def dutyStableSequent : Sequent 1 where
  rel := {(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3)}
  ideal := {(0, 3)}
  gamma :=
    { (0, .perm 0 (.nvar noon)),
      (0, .box (.agDia 0 (.var noon))),
      (0, .box (.agDia 0 (.nvar foot))),
      (0, .dia (.and (.var foot) (.nvar noon))),
      (0, .and (.var foot) (.nvar noon)),
      (0, .var foot),
      (0, .ought 0 (.var foot)),
      (1, .agDia 0 (.var noon)),
      (1, .var noon),
      (1, .and (.var foot) (.nvar noon)),
      (1, .var foot),
      (2, .agDia 0 (.nvar foot)),
      (2, .nvar foot),
      (2, .and (.var foot) (.nvar noon)),
      (2, .nvar noon),
      (3, .var foot),
      (3, .and (.var foot) (.nvar noon)),
      (3, .nvar noon) }

/-- Four-world `DS_1^0` countermodel extracted from `dutyStableSequent`, with worlds
`w = 0`, `u = 1`, `v = 2`, `z = 3`, discrete choice cells, obligatory world `z = 3`,
`V(noon) = {0, 2, 3}`, and `V(foot) = {2}`. -/
def dutyCountermodel : DSModel (Fin 4) 1 0 where
  frame := discreteSingleAgentFrame 3 3
  val
    | 0 => {w : Fin 4 | w = 0 ∨ w = 2 ∨ w = 3}
    | 1 => {w : Fin 4 | w = 2}
    | _ => ∅

/-- `dutyCountermodel` falsifies `dutyStableSequent` under the canonical world assignment
mapping labels `0, 1, 2, 3` to worlds `0, 1, 2, 3`. -/
theorem dutyCountermodel_not_sat_stableSequent :
    ¬ SatSeq dutyCountermodel (fun k ↦ ⟨k % 4, Nat.mod_lt _ (by decide)⟩) dutyStableSequent := by
  rw [satSeq_iff]
  intro hsat
  have hrel : ∀ (i : Fin 1) (w u : ℕ), (i, w, u) ∈ dutyStableSequent.rel →
      ((⟨w % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4),
        ⟨u % 4, Nat.mod_lt _ (by decide)⟩) ∈ dutyCountermodel.frame.rel i := by
    intro i w u hmem
    simp only [dutyStableSequent, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rfl
  have hideal : ∀ (i : Fin 1) (w : ℕ), (i, w) ∈ dutyStableSequent.ideal →
      (⟨w % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ∈ dutyCountermodel.frame.ideal i := by
    intro i w hmem
    simp only [dutyStableSequent, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    rfl
  rcases hsat ⟨hrel, hideal⟩ with ⟨w, φ, hmem, hφ⟩
  simp only [dutyStableSequent, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · simp only [satisfies_perm, satisfies_nvar, dutyCountermodel, discreteSingleAgentFrame,
      noon] at hφ
    rcases hφ with ⟨u, hu, hnu⟩
    have hu3 : u = 3 := hu
    subst hu3
    exact hnu (Or.inr (Or.inr rfl))
  · simp only [satisfies_box, satisfies_agDia, satisfies_var, dutyCountermodel,
      discreteSingleAgentFrame, noon] at hφ
    rcases hφ 1 with ⟨u, hu, hnoon⟩
    have hu1 : u = 1 := hu.symm
    subst hu1
    rcases hnoon with h | h | h <;> exact absurd h (by decide)
  · simp only [satisfies_box, satisfies_agDia, satisfies_nvar, dutyCountermodel,
      discreteSingleAgentFrame, foot] at hφ
    rcases hφ 2 with ⟨u, hu, hnfoot⟩
    have hu2 : u = 2 := hu.symm
    subst hu2
    exact hnfoot rfl
  · simp only [satisfies_dia, satisfies_and, satisfies_var, satisfies_nvar, dutyCountermodel,
      foot, noon] at hφ
    rcases hφ with ⟨u, hfoot, hnoon⟩
    have hu2 : u = 2 := hfoot
    subst hu2
    exact hnoon (Or.inr (Or.inl rfl))
  · simp only [satisfies_and, satisfies_var, dutyCountermodel, foot] at hφ
    exact absurd hφ.1 (by decide)
  · simp only [satisfies_var, dutyCountermodel, foot] at hφ
    exact absurd hφ (by decide)
  · simp only [satisfies_ought, satisfies_var, dutyCountermodel, discreteSingleAgentFrame,
      foot] at hφ
    exact absurd (hφ 3 rfl) (by decide)
  · simp only [satisfies_agDia, satisfies_var, dutyCountermodel, discreteSingleAgentFrame,
      noon] at hφ
    rcases hφ with ⟨u, hu, hnoon⟩
    have hu1 : u = 1 := hu.symm
    subst hu1
    rcases hnoon with h | h | h <;> exact absurd h (by decide)
  · simp only [satisfies_var, dutyCountermodel, noon] at hφ
    rcases hφ with h | h | h <;> exact absurd h (by decide)
  · simp only [satisfies_and, satisfies_var, dutyCountermodel, foot] at hφ
    exact absurd hφ.1 (by decide)
  · simp only [satisfies_var, dutyCountermodel, foot] at hφ
    exact absurd hφ (by decide)
  · simp only [satisfies_agDia, satisfies_nvar, dutyCountermodel, discreteSingleAgentFrame,
      foot] at hφ
    rcases hφ with ⟨u, hu, hnfoot⟩
    have hu2 : u = 2 := hu.symm
    subst hu2
    exact hnfoot rfl
  · simp only [satisfies_nvar, dutyCountermodel, foot] at hφ
    exact hφ rfl
  · simp only [satisfies_and, satisfies_nvar, dutyCountermodel, noon] at hφ
    exact hφ.2 (Or.inr (Or.inl rfl))
  · simp only [satisfies_nvar, dutyCountermodel, noon] at hφ
    exact hφ (Or.inr (Or.inl rfl))
  · simp only [satisfies_var, dutyCountermodel, foot] at hφ
    exact absurd hφ (by decide)
  · simp only [satisfies_and, satisfies_var, dutyCountermodel, foot] at hφ
    exact absurd hφ.1 (by decide)
  · simp only [satisfies_nvar, dutyCountermodel, noon] at hφ
    exact hφ (Or.inr (Or.inr rfl))

/-- `dutyCountermodel` falsifies `dutyQueryFormula` at world `0`. -/
theorem dutyCountermodel_not_satisfies : ¬ Satisfies dutyCountermodel 0 dutyQueryFormula := by
  simp only [dutyQueryFormula, satisfies_imp, satisfies_and, satisfies_ought, satisfies_dia,
    satisfies_agBox, satisfies_box, satisfies_var, satisfies_nvar]
  intro himp
  have h1 : ∀ u : Fin 4, u ∈ dutyCountermodel.frame.ideal 0 → u ∈ dutyCountermodel.val noon := by
    intro u hu
    have hu3 : u = 3 := hu
    subst hu3
    exact Or.inr (Or.inr rfl)
  have h2 : ∃ u : Fin 4, ∀ v : Fin 4, (u, v) ∈ dutyCountermodel.frame.rel 0 →
      v ∉ dutyCountermodel.val noon := by
    refine ⟨1, fun v hv hmem ↦ ?_⟩
    have hv1 : v = 1 := hv.symm
    subst hv1
    rcases hmem with h | h | h <;> exact absurd h (by decide)
  have h3 : ∃ u : Fin 4, ∀ v : Fin 4, (u, v) ∈ dutyCountermodel.frame.rel 0 →
      v ∈ dutyCountermodel.val foot := by
    refine ⟨2, fun v hv ↦ ?_⟩
    exact hv.symm
  have h4 : ∀ u : Fin 4, u ∈ dutyCountermodel.val foot → u ∈ dutyCountermodel.val noon := by
    intro u hu
    have hu2 : u = 2 := hu
    subst hu2
    exact Or.inr (Or.inl rfl)
  have hfoot3 : (3 : Fin 4) ∈ dutyCountermodel.val foot := himp ⟨h1, h2, h3, h4⟩ 3 rfl
  simp only [dutyCountermodel, foot, Set.mem_ofPred_eq] at hfoot3
  exact absurd hfoot3 (by decide)

/-- `dutyQueryFormula` is not `DS_1^0`-valid. -/
theorem dutyQueryFormula_not_valid : ¬ DSValid.{0} 1 0 dutyQueryFormula := by
  rw [dsValid_iff]
  intro hvalid
  exact dutyCountermodel_not_satisfies (hvalid (Fin 4) dutyCountermodel 0)

/-- `dutyQueryFormula` is not derivable in `G3DS_1^0`. -/
theorem dutyQueryFormula_not_provable (x : ℕ) :
    ¬ Provable 1 0 (Sequent.singleton 1 x dutyQueryFormula) := by
  intro hp
  have hv : ValidSeq.{0} 1 0 (Sequent.singleton 1 x dutyQueryFormula) := provable_sound.{0} hp
  exact dutyQueryFormula_not_valid ((validSeq_singleton_iff.{0} x dutyQueryFormula).mp hv)

/-- Strengthened base duty-checking formula assuming `□(noon → foot)`. -/
def dutyStrengthenedBaseFormula : Formula 1 :=
  Formula.imp
    (.and (.ought 0 (.var noon)) (.box (Formula.imp (.var noon) (.var foot))))
    (.ought 0 (.var foot))

theorem dutyStrengthenedBaseFormula_def :
    dutyStrengthenedBaseFormula =
      Formula.imp
        (.and (.ought 0 (.var noon)) (.box (Formula.imp (.var noon) (.var foot))))
        (.ought 0 (.var foot)) := by rfl

/-- Full strengthened duty-checking formula adding Yara's choice assumptions to
`dutyStrengthenedBaseFormula`. -/
def dutyStrengthenedFormula : Formula 1 :=
  Formula.imp
    (.and (.ought 0 (.var noon))
      (.and (.dia (.agBox 0 (.nvar noon)))
        (.and (.dia (.agBox 0 (.var foot)))
          (.box (Formula.imp (.var noon) (.var foot))))))
    (.ought 0 (.var foot))

theorem dutyStrengthenedFormula_def :
    dutyStrengthenedFormula =
      Formula.imp
        (.and (.ought 0 (.var noon))
          (.and (.dia (.agBox 0 (.nvar noon)))
            (.and (.dia (.agBox 0 (.var foot)))
              (.box (Formula.imp (.var noon) (.var foot))))))
        (.ought 0 (.var foot)) := by rfl

/-- Core `G3DS_1^0` derivation shared by the base and weakened strengthened duty proofs. -/
private def derives_dutyStrengthenedCore (x : ℕ) :
    Derives 1 0
      ⟨∅, ∅,
        {(x, .perm 0 (.nvar noon)),
         (x, .dia (.and (.var noon) (.nvar foot))),
         (x, .ought 0 (.var foot))}⟩ 4 := by
  let u := x + 1
  have hu : u ∉ (Sequent.mk (n := 1) ∅ ∅
      {(x, .perm 0 (.nvar noon)),
       (x, .dia (.and (.var noon) (.nvar foot))),
       (x, .ought 0 (.var foot))}).labels := by
    rw [Sequent.mem_labels_iff]
    simp [u]
  let Γ₁ : Finset (ℕ × Formula 1) :=
    insert (u, .var foot)
      {(x, .perm 0 (.nvar noon)),
       (x, .dia (.and (.var noon) (.nvar foot))),
       (x, .ought 0 (.var foot))}
  let Γ₂ : Finset (ℕ × Formula 1) :=
    insert (u, .and (.var noon) (.nvar foot)) Γ₁
  have d_left_id : Derives 1 0
      ⟨∅, {(0, u)}, insert (u, .nvar noon) (insert (u, .var noon) Γ₂)⟩ 0 :=
    .id u noon (by simp) (by simp)
  have d_left : Derives 1 0 ⟨∅, {(0, u)}, insert (u, .var noon) Γ₂⟩ 1 :=
    .permR 0 x u (.nvar noon) (by simp) (by simp [Γ₂, Γ₁]) d_left_id
  have d_right : Derives 1 0 ⟨∅, {(0, u)}, insert (u, .nvar foot) Γ₂⟩ 0 :=
    .id u foot (by simp [Γ₂, Γ₁]) (by simp)
  have d_con : Derives 1 0 ⟨∅, {(0, u)}, Γ₂⟩ 2 :=
    (Derives.conR u (.var noon) (.nvar foot) (Finset.mem_insert_self _ _) d_left d_right).castHeight
      (by decide)
  have d_dia : Derives 1 0 ⟨∅, {(0, u)}, Γ₁⟩ 3 :=
    .diaR x u (.and (.var noon) (.nvar foot)) (by simp [Γ₁]) d_con
  exact .oughtR 0 x u (.var foot) (by simp) hu d_dia

/-- Explicit `G3DS_1^0` derivation of the strengthened base formula
`(⊗₀ noon ∧ □(noon → foot)) → ⊗₀ foot`. -/
def dutyStrengthenedBase_derives (x : ℕ) :
    Derives 1 0 (Sequent.singleton 1 x dutyStrengthenedBaseFormula) 6 := by
  let φ := dutyStrengthenedBaseFormula
  let φ₁ : Formula 1 := .or (.perm 0 (.nvar noon)) (.dia (.and (.var noon) (.nvar foot)))
  let Γ₁ : Finset (ℕ × Formula 1) := insert (x, φ₁) (insert (x, .ought 0 (.var foot)) {(x, φ)})
  let Γ₂ : Finset (ℕ × Formula 1) :=
    insert (x, .perm 0 (.nvar noon)) (insert (x, .dia (.and (.var noon) (.nvar foot))) Γ₁)
  have hsub : Sequent.mk (n := 1) ∅ ∅
      {(x, .perm 0 (.nvar noon)),
       (x, .dia (.and (.var noon) (.nvar foot))),
       (x, .ought 0 (.var foot))} ⊆ ⟨∅, ∅, Γ₂⟩ := by
    refine Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl ?_
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · simp [Γ₂]
    · simp [Γ₂]
    · simp [Γ₂, Γ₁]
  have d₁ := derives_wk_hp (derives_dutyStrengthenedCore x) hsub
  have d₂ : Derives 1 0 ⟨∅, ∅, Γ₁⟩ 5 :=
    .disR x (.perm 0 (.nvar noon)) (.dia (.and (.var noon) (.nvar foot))) (by simp [Γ₁, φ₁]) d₁
  have d₂' : Derives 1 0
      ⟨(Sequent.singleton 1 x φ).rel, (Sequent.singleton 1 x φ).ideal,
        insert (x, φ₁) (insert (x, .ought 0 (.var foot)) (Sequent.singleton 1 x φ).gamma)⟩ 5 :=
    derives_wk_hp d₂ (Sequent.subset_mk (by simp) (by simp) (by simp [Γ₁]))
  exact .disR x φ₁ (.ought 0 (.var foot))
    (by simp [φ₁, dutyStrengthenedBaseFormula, Formula.imp_def]) d₂'

/-- The strengthened base formula `(⊗₀ noon ∧ □(noon → foot)) → ⊗₀ foot` is derivable
in `G3DS_1^0`. -/
theorem dutyStrengthenedBase_derivable (x : ℕ) :
    ∃ h : ℕ, Nonempty (Derives 1 0 (Sequent.singleton 1 x dutyStrengthenedBaseFormula) h) :=
  ⟨6, ⟨dutyStrengthenedBase_derives x⟩⟩

/-- Explicit `G3DS_1^0` derivation of the full strengthened duty-checking formula obtained by
weakening the base derivation with Yara's additional choice assumptions. -/
def dutyStrengthened_derives (x : ℕ) :
    Derives 1 0 (Sequent.singleton 1 x dutyStrengthenedFormula) 8 := by
  let φ := dutyStrengthenedFormula
  let ψ₃ : Formula 1 := .dia (.and (.var noon) (.nvar foot))
  let ψ₂ : Formula 1 := .or (.box (.agDia 0 (.nvar foot))) ψ₃
  let ψ₁ : Formula 1 := .or (.box (.agDia 0 (.var noon))) ψ₂
  let ψ₀ : Formula 1 := .or (.perm 0 (.nvar noon)) ψ₁
  let Γ₁ : Finset (ℕ × Formula 1) := insert (x, ψ₀) (insert (x, .ought 0 (.var foot)) {(x, φ)})
  let Γ₂ : Finset (ℕ × Formula 1) := insert (x, .perm 0 (.nvar noon)) (insert (x, ψ₁) Γ₁)
  let Γ₃ : Finset (ℕ × Formula 1) := insert (x, .box (.agDia 0 (.var noon))) (insert (x, ψ₂) Γ₂)
  let Γ₄ : Finset (ℕ × Formula 1) := insert (x, .box (.agDia 0 (.nvar foot))) (insert (x, ψ₃) Γ₃)
  have hsub : Sequent.mk (n := 1) ∅ ∅
      {(x, .perm 0 (.nvar noon)), (x, ψ₃), (x, .ought 0 (.var foot))} ⊆ ⟨∅, ∅, Γ₄⟩ := by
    refine Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl ?_
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · simp [Γ₄, Γ₃, Γ₂]
    · simp [Γ₄]
    · simp [Γ₄, Γ₃, Γ₂, Γ₁]
  have d₀ := derives_wk_hp (derives_dutyStrengthenedCore x) hsub
  have d₁ : Derives 1 0 ⟨∅, ∅, Γ₃⟩ 5 :=
    .disR x (.box (.agDia 0 (.nvar foot))) ψ₃ (by simp [Γ₃, ψ₂]) d₀
  have d₂ : Derives 1 0 ⟨∅, ∅, Γ₂⟩ 6 :=
    .disR x (.box (.agDia 0 (.var noon))) ψ₂ (by simp [Γ₂, ψ₁]) d₁
  have d₃ : Derives 1 0 ⟨∅, ∅, Γ₁⟩ 7 :=
    .disR x (.perm 0 (.nvar noon)) ψ₁ (by simp [Γ₁, ψ₀]) d₂
  have d₃' : Derives 1 0
      ⟨(Sequent.singleton 1 x φ).rel, (Sequent.singleton 1 x φ).ideal,
        insert (x, ψ₀) (insert (x, .ought 0 (.var foot)) (Sequent.singleton 1 x φ).gamma)⟩ 7 :=
    derives_wk_hp d₃ (Sequent.subset_mk (by simp) (by simp) (by simp [Γ₁]))
  exact .disR x ψ₀ (.ought 0 (.var foot))
    (by simp [ψ₀, ψ₁, ψ₂, ψ₃, dutyStrengthenedFormula, Formula.imp_def]) d₃'

/-- The full strengthened duty-checking formula is derivable in `G3DS_1^0`. -/
theorem dutyStrengthened_derivable (x : ℕ) :
    ∃ h : ℕ, Nonempty (Derives 1 0 (Sequent.singleton 1 x dutyStrengthenedFormula) h) :=
  ⟨8, ⟨dutyStrengthened_derives x⟩⟩

/-- Soundness corollary: `dutyStrengthenedBaseFormula` is `DS_1^0`-valid. -/
theorem dutyStrengthenedBase_valid.{u} : DSValid.{u} 1 0 dutyStrengthenedBaseFormula :=
  (validSeq_singleton_iff.{u} 0 dutyStrengthenedBaseFormula).mp
    (derives_sound.{u} (dutyStrengthenedBase_derives 0))

/-- Soundness corollary: `dutyStrengthenedFormula` is `DS_1^0`-valid. -/
theorem dutyStrengthened_valid.{u} : DSValid.{u} 1 0 dutyStrengthenedFormula :=
  (validSeq_singleton_iff.{u} 0 dutyStrengthenedFormula).mp
    (derives_sound.{u} (dutyStrengthened_derives 0))

end DutyChecking

/-! ### Compliance Checking -/

section ComplianceChecking

/-- Traffic-violation scenario witnessing that consistency of conduct with a norm base does
not imply compliance: `⊗₀ leftJade ∧ [0]rightJade ∧ □(leftJade → ¬rightJade)`. -/
def trafficViolationFormula : Formula 1 :=
  .and (.ought 0 (.var leftJade))
    (.and (.agBox 0 (.var rightJade))
      (.box (Formula.imp (.var leftJade) (.nvar rightJade))))

theorem trafficViolationFormula_def :
    trafficViolationFormula =
      .and (.ought 0 (.var leftJade))
        (.and (.agBox 0 (.var rightJade))
          (.box (Formula.imp (.var leftJade) (.nvar rightJade)))) := by rfl

/-- Single-agent two-choice `DS_1^0`-model where world `1` is the obligatory choice (driving
left) and world `0` is the non-compliant choice (driving right). -/
def trafficViolationModel : DSModel (Fin 2) 1 0 where
  frame := discreteSingleAgentFrame 1 1
  val
    | 3 => {w : Fin 2 | w = 1}
    | 4 => {w : Fin 2 | w = 0}
    | _ => ∅

/-- At world `0`, `trafficViolationModel` satisfies `trafficViolationFormula` even though Jade
violates her obligation (`0 ∉ ideal 0`). -/
theorem trafficViolationModel_satisfies :
    Satisfies trafficViolationModel 0 trafficViolationFormula := by
  simp only [trafficViolationFormula, satisfies_and, satisfies_ought, satisfies_agBox,
    satisfies_box, satisfies_imp, satisfies_var, satisfies_nvar]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    exact hu
  · intro u hu
    exact hu.symm
  · intro u hu h0
    have h1 : u = 1 := hu
    have h2 : u = 0 := h0
    exact absurd (h1.symm.trans h2) (by decide)

/-- The traffic-violation scenario is `DS_1^0`-satisfiable, demonstrating that consistency
with the knowledge base does not establish compliance. -/
theorem trafficViolationConsistent :
    ∃ (M : DSModel (Fin 2) 1 0), Satisfies M 0 trafficViolationFormula :=
  ⟨trafficViolationModel, trafficViolationModel_satisfies⟩

/-- Compliance-checking query formula testing whether Yara has an implicit obligation not to
take the car given `⊗₀ noon ∧ ◇[0]foot ∧ ◇[0]car`. -/
def complianceQueryFormula : Formula 1 :=
  Formula.imp
    (.and (.ought 0 (.var noon))
      (.and (.dia (.agBox 0 (.var foot)))
        (.dia (.agBox 0 (.var car)))))
    (.ought 0 (.nvar car))

theorem complianceQueryFormula_def :
    complianceQueryFormula =
      Formula.imp
        (.and (.ought 0 (.var noon))
          (.and (.dia (.agBox 0 (.var foot)))
            (.dia (.agBox 0 (.var car)))))
        (.ought 0 (.nvar car)) := by rfl

/-- Three-world `DS_1^0` countermodel showing that taking the car complies with Yara's
promise to arrive before noon (`world 1` = foot, `world 2` = car & noon, `ideal = {2}`). -/
def complianceModel : DSModel (Fin 3) 1 0 where
  frame := discreteSingleAgentFrame 2 2
  val
    | 0 => {w : Fin 3 | w = 2}
    | 1 => {w : Fin 3 | w = 1}
    | 2 => {w : Fin 3 | w = 2}
    | _ => ∅

/-- `complianceModel` falsifies `complianceQueryFormula` at world `0`. -/
theorem complianceModel_not_satisfies : ¬ Satisfies complianceModel 0 complianceQueryFormula := by
  simp only [complianceQueryFormula, satisfies_imp, satisfies_and, satisfies_ought, satisfies_dia,
    satisfies_agBox, satisfies_var, satisfies_nvar]
  intro himp
  have h1 : ∀ u : Fin 3, u ∈ complianceModel.frame.ideal 0 → u ∈ complianceModel.val noon :=
    fun _ hu ↦ hu
  have h2 : ∃ u : Fin 3, ∀ v : Fin 3, (u, v) ∈ complianceModel.frame.rel 0 →
      v ∈ complianceModel.val foot :=
    ⟨1, fun _ hv ↦ hv.symm⟩
  have h3 : ∃ u : Fin 3, ∀ v : Fin 3, (u, v) ∈ complianceModel.frame.rel 0 →
      v ∈ complianceModel.val car :=
    ⟨2, fun _ hv ↦ hv.symm⟩
  exact himp ⟨h1, h2, h3⟩ 2 rfl rfl

/-- `complianceQueryFormula` is not `DS_1^0`-valid, confirming that taking the car complies
with the norm base. -/
theorem compliance_not_valid : ¬ DSValid.{0} 1 0 complianceQueryFormula := by
  rw [dsValid_iff]
  intro hvalid
  exact complianceModel_not_satisfies (hvalid (Fin 3) complianceModel 0)

/-- `complianceQueryFormula` is not derivable in `G3DS_1^0`. -/
theorem compliance_not_provable (x : ℕ) :
    ¬ Provable 1 0 (Sequent.singleton 1 x complianceQueryFormula) := by
  intro hp
  have hv : ValidSeq.{0} 1 0 (Sequent.singleton 1 x complianceQueryFormula) := provable_sound.{0} hp
  exact compliance_not_valid ((validSeq_singleton_iff.{0} x complianceQueryFormula).mp hv)

end ComplianceChecking

/-! ### Joint Fulfillment Checking -/

section JointFulfillmentChecking

/-- Core joint-fulfillment inconsistency formula stating that obligatory `noon` and `post`
cannot coexist with `□([0]post → ¬[0]noon)`. -/
def jointFulfillmentCoreFormula : Formula 1 :=
  Formula.imp
    (.and (.ought 0 (.var noon))
      (.and (.ought 0 (.var post))
        (.box (Formula.imp (.agBox 0 (.var post)) (Formula.agBox 0 (.var noon)).neg))))
    (.bot 1)

theorem jointFulfillmentCoreFormula_def :
    jointFulfillmentCoreFormula =
      Formula.imp
        (.and (.ought 0 (.var noon))
          (.and (.ought 0 (.var post))
            (.box (Formula.imp (.agBox 0 (.var post)) (Formula.agBox 0 (.var noon)).neg))))
        (.bot 1) := by rfl

/-- Full seven-assumption joint-fulfillment inconsistency formula combining Yara's choice
possibilities, mutual exclusivity `□([0]noon → ¬[0]post)`, and both obligations. -/
def jointFulfillmentFullFormula : Formula 1 :=
  Formula.imp
    (.and (.dia (.agBox 0 (.var noon)))
      (.and (.dia (.agBox 0 (.nvar noon)))
        (.and (.dia (.agBox 0 (.var post)))
          (.and (.dia (.agBox 0 (.nvar post)))
            (.and (.box (Formula.imp (.agBox 0 (.var noon)) (Formula.agBox 0 (.var post)).neg))
              (.and (.ought 0 (.var noon))
                (.ought 0 (.var post))))))))
    (.bot 1)

theorem jointFulfillmentFullFormula_def :
    jointFulfillmentFullFormula =
      Formula.imp
        (.and (.dia (.agBox 0 (.var noon)))
          (.and (.dia (.agBox 0 (.nvar noon)))
            (.and (.dia (.agBox 0 (.var post)))
              (.and (.dia (.agBox 0 (.nvar post)))
                (.and (.box (Formula.imp (.agBox 0 (.var noon)) (Formula.agBox 0 (.var post)).neg))
                  (.and (.ought 0 (.var noon))
                    (.ought 0 (.var post))))))))
        (.bot 1) := by rfl

/-- Parametric `G3DS_1^0` sub-derivation showing that `x : ⊖₀ ¬p`, `x : ⊖₀ ¬q`, and
`x : ◇([0]p ∧ [0]q)` yield a closed derivation via `D2`, `◇`, `∧`, `[0]`, `D3`, `⊖₀`, and `id`. -/
private def derives_jointConflictBranch (x p q : ℕ) :
    Derives 1 0
      ⟨∅, ∅,
        {(x, .perm 0 (.nvar p)),
         (x, .perm 0 (.nvar q)),
         (x, .dia (.and (.agBox 0 (.var p)) (.agBox 0 (.var q))))}⟩ 7 := by
  let v := x + 1
  let z := x + 2
  let Γ₀ : Finset (ℕ × Formula 1) :=
    {(x, .perm 0 (.nvar p)),
     (x, .perm 0 (.nvar q)),
     (x, .dia (.and (.agBox 0 (.var p)) (.agBox 0 (.var q))))}
  have hv : v ∉ (Sequent.mk (n := 1) ∅ ∅ Γ₀).labels := by
    rw [Sequent.mem_labels_iff]
    simp [v, Γ₀]
  let Γ₁ : Finset (ℕ × Formula 1) :=
    insert (v, .and (.agBox 0 (.var p)) (.agBox 0 (.var q))) Γ₀
  let ΓL : Finset (ℕ × Formula 1) := insert (v, .agBox 0 (.var p)) Γ₁
  let ΓR : Finset (ℕ × Formula 1) := insert (v, .agBox 0 (.var q)) Γ₁
  have hzL : z ∉ (Sequent.mk (n := 1) ∅ {(0, v)} ΓL).labels := by
    rw [Sequent.mem_labels_iff]
    simp [v, z, ΓL, Γ₁, Γ₀]
  have hzR : z ∉ (Sequent.mk (n := 1) ∅ {(0, v)} ΓR).labels := by
    rw [Sequent.mem_labels_iff]
    simp [v, z, ΓR, Γ₁, Γ₀]
  have dL_id : Derives 1 0
      ⟨{(0, v, z)}, insert (0, z) {(0, v)}, insert (z, .nvar p) (insert (z, .var p) ΓL)⟩ 0 :=
    .id z p (by simp) (by simp)
  have dL_perm : Derives 1 0
      ⟨{(0, v, z)}, insert (0, z) {(0, v)}, insert (z, .var p) ΓL⟩ 1 :=
    .permR 0 x z (.nvar p) (by simp) (by simp [ΓL, Γ₁, Γ₀]) dL_id
  have dL_d3 : Derives 1 0 ⟨{(0, v, z)}, {(0, v)}, insert (z, .var p) ΓL⟩ 2 :=
    .d3 0 v z (by simp) (by simp) dL_perm
  have dL : Derives 1 0 ⟨∅, {(0, v)}, ΓL⟩ 3 :=
    .agBoxR 0 v z (.var p) (by simp [ΓL]) hzL dL_d3
  have dR_id : Derives 1 0
      ⟨{(0, v, z)}, insert (0, z) {(0, v)}, insert (z, .nvar q) (insert (z, .var q) ΓR)⟩ 0 :=
    .id z q (by simp) (by simp)
  have dR_perm : Derives 1 0
      ⟨{(0, v, z)}, insert (0, z) {(0, v)}, insert (z, .var q) ΓR⟩ 1 :=
    .permR 0 x z (.nvar q) (by simp) (by simp [ΓR, Γ₁, Γ₀]) dR_id
  have dR_d3 : Derives 1 0 ⟨{(0, v, z)}, {(0, v)}, insert (z, .var q) ΓR⟩ 2 :=
    .d3 0 v z (by simp) (by simp) dR_perm
  have dR : Derives 1 0 ⟨∅, {(0, v)}, ΓR⟩ 3 :=
    .agBoxR 0 v z (.var q) (by simp [ΓR]) hzR dR_d3
  have d_con : Derives 1 0 ⟨∅, {(0, v)}, Γ₁⟩ 4 :=
    (Derives.conR v (.agBox 0 (.var p)) (.agBox 0 (.var q)) (Finset.mem_insert_self _ _)
      dL dR).castHeight (by decide)
  have d_dia : Derives 1 0 ⟨∅, {(0, v)}, Γ₀⟩ 5 :=
    .diaR x v (.and (.agBox 0 (.var p)) (.agBox 0 (.var q))) (by simp [Γ₀]) d_con
  have d_d2 : Derives 1 0 ⟨∅, ∅, Γ₀⟩ 6 := .d2 0 v hv d_dia
  exact .ref 0 x (derives_wk_hp d_d2 (Sequent.subset_mk (by simp) Finset.Subset.rfl
    Finset.Subset.rfl))

/-- Explicit `G3DS_1^0` derivation of the core joint-fulfillment inconsistency formula. -/
def jointFulfillmentCore_derives (x : ℕ) :
    Derives 1 0 (Sequent.singleton 1 x jointFulfillmentCoreFormula) 10 := by
  let φ := jointFulfillmentCoreFormula
  let ψ₂ : Formula 1 := .dia (.and (.agBox 0 (.var post)) (.agBox 0 (.var noon)))
  let ψ₁ : Formula 1 := .or (.perm 0 (.nvar post)) ψ₂
  let ψ₀ : Formula 1 := .or (.perm 0 (.nvar noon)) ψ₁
  let Γ₁ : Finset (ℕ × Formula 1) := insert (x, ψ₀) (insert (x, .bot 1) {(x, φ)})
  let Γ₂ : Finset (ℕ × Formula 1) := insert (x, .perm 0 (.nvar noon)) (insert (x, ψ₁) Γ₁)
  let Γ₃ : Finset (ℕ × Formula 1) := insert (x, .perm 0 (.nvar post)) (insert (x, ψ₂) Γ₂)
  have hsub : Sequent.mk (n := 1) ∅ ∅
      {(x, .perm 0 (.nvar post)), (x, .perm 0 (.nvar noon)), (x, ψ₂)} ⊆ ⟨∅, ∅, Γ₃⟩ := by
    refine Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl ?_
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · simp [Γ₃]
    · simp [Γ₃, Γ₂]
    · simp [Γ₃]
  have d₀ := derives_wk_hp (derives_jointConflictBranch x post noon) hsub
  have d₁ : Derives 1 0 ⟨∅, ∅, Γ₂⟩ 8 :=
    .disR x (.perm 0 (.nvar post)) ψ₂ (by simp [Γ₂, ψ₁]) d₀
  have d₂ : Derives 1 0 ⟨∅, ∅, Γ₁⟩ 9 :=
    .disR x (.perm 0 (.nvar noon)) ψ₁ (by simp [Γ₁, ψ₀]) d₁
  have d₂' : Derives 1 0
      ⟨(Sequent.singleton 1 x φ).rel, (Sequent.singleton 1 x φ).ideal,
        insert (x, ψ₀) (insert (x, .bot 1) (Sequent.singleton 1 x φ).gamma)⟩ 9 :=
    derives_wk_hp d₂ (Sequent.subset_mk (by simp) (by simp) (by simp [Γ₁]))
  exact .disR x ψ₀ (.bot 1)
    (by simp [ψ₀, ψ₁, ψ₂, jointFulfillmentCoreFormula, Formula.imp_def]) d₂'

/-- The core joint-fulfillment inconsistency formula is derivable in `G3DS_1^0`. -/
theorem jointFulfillmentCore_derivable (x : ℕ) :
    ∃ h : ℕ, Nonempty (Derives 1 0 (Sequent.singleton 1 x jointFulfillmentCoreFormula) h) :=
  ⟨10, ⟨jointFulfillmentCore_derives x⟩⟩

/-- Explicit `G3DS_1^0` derivation of the full seven-assumption joint-fulfillment inconsistency
formula obtained by weakening the conflict derivation with Yara's choice assumptions. -/
def jointFulfillmentFull_derives (x : ℕ) :
    Derives 1 0 (Sequent.singleton 1 x jointFulfillmentFullFormula) 14 := by
  let φ := jointFulfillmentFullFormula
  let ψ₆ : Formula 1 := .or (.perm 0 (.nvar noon)) (.perm 0 (.nvar post))
  let ψ₅ : Formula 1 := .or (.dia (.and (.agBox 0 (.var noon)) (.agBox 0 (.var post)))) ψ₆
  let ψ₄ : Formula 1 := .or (.box (.agDia 0 (.var post))) ψ₅
  let ψ₃ : Formula 1 := .or (.box (.agDia 0 (.nvar post))) ψ₄
  let ψ₂ : Formula 1 := .or (.box (.agDia 0 (.var noon))) ψ₃
  let ψ₁ : Formula 1 := .or (.box (.agDia 0 (.nvar noon))) ψ₂
  let Γ₁ : Finset (ℕ × Formula 1) := insert (x, ψ₁) (insert (x, .bot 1) {(x, φ)})
  let Γ₂ : Finset (ℕ × Formula 1) := insert (x, .box (.agDia 0 (.nvar noon))) (insert (x, ψ₂) Γ₁)
  let Γ₃ : Finset (ℕ × Formula 1) := insert (x, .box (.agDia 0 (.var noon))) (insert (x, ψ₃) Γ₂)
  let Γ₄ : Finset (ℕ × Formula 1) := insert (x, .box (.agDia 0 (.nvar post))) (insert (x, ψ₄) Γ₃)
  let Γ₅ : Finset (ℕ × Formula 1) := insert (x, .box (.agDia 0 (.var post))) (insert (x, ψ₅) Γ₄)
  let Γ₆ : Finset (ℕ × Formula 1) :=
    insert (x, .dia (.and (.agBox 0 (.var noon)) (.agBox 0 (.var post)))) (insert (x, ψ₆) Γ₅)
  let Γ₇ : Finset (ℕ × Formula 1) :=
    insert (x, .perm 0 (.nvar noon)) (insert (x, .perm 0 (.nvar post)) Γ₆)
  have hsub : Sequent.mk (n := 1) ∅ ∅
      {(x, .perm 0 (.nvar noon)),
       (x, .perm 0 (.nvar post)),
       (x, .dia (.and (.agBox 0 (.var noon)) (.agBox 0 (.var post))))} ⊆ ⟨∅, ∅, Γ₇⟩ := by
    refine Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl ?_
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · simp [Γ₇]
    · simp [Γ₇]
    · simp [Γ₇, Γ₆]
  have d₀ := derives_wk_hp (derives_jointConflictBranch x noon post) hsub
  have d₁ : Derives 1 0 ⟨∅, ∅, Γ₆⟩ 8 :=
    .disR x (.perm 0 (.nvar noon)) (.perm 0 (.nvar post)) (by simp [Γ₆, ψ₆]) d₀
  have d₂ : Derives 1 0 ⟨∅, ∅, Γ₅⟩ 9 :=
    .disR x (.dia (.and (.agBox 0 (.var noon)) (.agBox 0 (.var post)))) ψ₆ (by simp [Γ₅, ψ₅]) d₁
  have d₃ : Derives 1 0 ⟨∅, ∅, Γ₄⟩ 10 :=
    .disR x (.box (.agDia 0 (.var post))) ψ₅ (by simp [Γ₄, ψ₄]) d₂
  have d₄ : Derives 1 0 ⟨∅, ∅, Γ₃⟩ 11 :=
    .disR x (.box (.agDia 0 (.nvar post))) ψ₄ (by simp [Γ₃, ψ₃]) d₃
  have d₅ : Derives 1 0 ⟨∅, ∅, Γ₂⟩ 12 :=
    .disR x (.box (.agDia 0 (.var noon))) ψ₃ (by simp [Γ₂, ψ₂]) d₄
  have d₆ : Derives 1 0 ⟨∅, ∅, Γ₁⟩ 13 :=
    .disR x (.box (.agDia 0 (.nvar noon))) ψ₂ (by simp [Γ₁, ψ₁]) d₅
  have d₆' : Derives 1 0
      ⟨(Sequent.singleton 1 x φ).rel, (Sequent.singleton 1 x φ).ideal,
        insert (x, ψ₁) (insert (x, .bot 1) (Sequent.singleton 1 x φ).gamma)⟩ 13 :=
    derives_wk_hp d₆ (Sequent.subset_mk (by simp) (by simp) (by simp [Γ₁]))
  exact .disR x ψ₁ (.bot 1)
    (by simp [ψ₁, ψ₂, ψ₃, ψ₄, ψ₅, ψ₆, jointFulfillmentFullFormula, Formula.imp_def]) d₆'

/-- The full seven-assumption joint-fulfillment inconsistency formula is derivable
in `G3DS_1^0`. -/
theorem jointFulfillmentFull_derivable (x : ℕ) :
    ∃ h : ℕ, Nonempty (Derives 1 0 (Sequent.singleton 1 x jointFulfillmentFullFormula) h) :=
  ⟨14, ⟨jointFulfillmentFull_derives x⟩⟩

/-- Semantic corollary: no `DS_1^0`-model can jointly satisfy `⊗₀ noon`, `⊗₀ post`, and
`□([0]post → ¬[0]noon)` at any world. -/
theorem jointFulfillmentCore_unsatisfiable.{u} {W : Type u} (M : DSModel W 1 0) (w : W) :
    ¬ (Satisfies M w (.ought 0 (.var noon)) ∧
       Satisfies M w (.ought 0 (.var post)) ∧
       Satisfies M w (.box (Formula.imp (.agBox 0 (.var post))
         (Formula.agBox 0 (.var noon)).neg))) := by
  have hvalid : DSValid.{u} 1 0 jointFulfillmentCoreFormula :=
    (validSeq_singleton_iff.{u} 0 jointFulfillmentCoreFormula).mp
      (derives_sound.{u} (jointFulfillmentCore_derives 0))
  intro ⟨h₁, h₂, h₃⟩
  have hsat := (dsValid_iff.{u}.mp hvalid) W M w
  simp only [jointFulfillmentCoreFormula_def, satisfies_imp, satisfies_and] at hsat
  exact not_satisfies_bot M w (hsat ⟨h₁, h₂, h₃⟩)

/-- Semantic corollary: no `DS_1^0`-model can jointly satisfy all seven assumptions of the
joint-fulfillment scenario at any world. -/
theorem jointFulfillmentFull_unsatisfiable.{u} {W : Type u} (M : DSModel W 1 0) (w : W) :
    ¬ (Satisfies M w (.dia (.agBox 0 (.var noon))) ∧
       Satisfies M w (.dia (.agBox 0 (.nvar noon))) ∧
       Satisfies M w (.dia (.agBox 0 (.var post))) ∧
       Satisfies M w (.dia (.agBox 0 (.nvar post))) ∧
       Satisfies M w (.box (Formula.imp (.agBox 0 (.var noon))
         (Formula.agBox 0 (.var post)).neg)) ∧
       Satisfies M w (.ought 0 (.var noon)) ∧
       Satisfies M w (.ought 0 (.var post))) := by
  have hvalid : DSValid.{u} 1 0 jointFulfillmentFullFormula :=
    (validSeq_singleton_iff.{u} 0 jointFulfillmentFullFormula).mp
      (derives_sound.{u} (jointFulfillmentFull_derives 0))
  intro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  have hsat := (dsValid_iff.{u}.mp hvalid) W M w
  simp only [jointFulfillmentFullFormula_def, satisfies_imp, satisfies_and] at hsat
  exact not_satisfies_bot M w (hsat ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩)

end JointFulfillmentChecking

end

end Papers.arxiv_2402_03148
