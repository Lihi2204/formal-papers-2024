module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v2), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17263.JointOptimizationDefs

/-!
# Low-Complexity Design I: Greedy AP Mode Selection (`alg:Grreedy`)

Faithful formalization of the greedy access-point (AP) operation mode selection algorithm in
Section IV-B (`L1298–1329`) of the paper under standard Lean axioms, contrasting the literal
Algorithm 2 pseudocode with the repaired MASR-preserving and SINR-monotone formulation.

## Main declarations

- `Papers.arxiv_2404_17263.modeIndicator`, `Papers.arxiv_2404_17263.aSenSet`,
  `Papers.arxiv_2404_17263.IsGreedyCandidate`,
  `Papers.arxiv_2404_17263.greedyCandidates`,
  `Papers.arxiv_2404_17263.greedyCandidatePi`,
  `Papers.arxiv_2404_17263.greedyArgmax`: binary mode indicator, sensing complement,
  MASR-feasible candidate filter, and score argmax.
- `Papers.arxiv_2404_17263.greedyStepLiteral`,
  `Papers.arxiv_2404_17263.greedyStepLiteralSen`,
  `Papers.arxiv_2404_17263.greedyStepRepaired`,
  `Papers.arxiv_2404_17263.greedyLoopRepaired`: literal and repaired Algorithm 2 steps and
  loop trajectory.
- `Papers.arxiv_2404_17263.greedyLoopRepaired_preserves_masr`,
  `Papers.arxiv_2404_17263.greedyLoopRepaired_monotone_minSinr`,
  `Papers.arxiv_2404_17263.greedyLoopRepaired_terminates`: MASR preservation, minimum SINR
  monotonicity, and termination in at most `M` steps.
- `Papers.arxiv_2404_17263.exists_greedyLiteral_failures`: concrete `M = 2` genuine-carrier
  counterexample showing literal Algorithm 2 fails at `i = 0` (`max_{m ∈ ACom}` over `∅`) and
  at `i = 1` (`e ≥ emin` triggers an MASR-violating switch even after fixing `ACom` to `ASen`).

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v2`, Section IV-B, `L1298–1329`):
  - Algorithm 2: `greedyStepLiteral`, `greedyStepLiteralSen`,
    `greedyStepRepaired`, `greedyLoopRepaired`.

## Formalization Notes

- Algorithm 2 (`L1319`, `L1309`, `L1320–1323`): line 12 maximizes `Π_m` over `m ∈ ACom` (empty
  at `i = 0`), line 2 mixes `SE_k` at `i = 0` with `SINR_k` at `i ≥ 1`, line 13 sets
  `e = |Π⋆[i+1] - Π⋆[i]|`, and lines 14–16 switch on `e ≥ emin` without checking candidate
  feasibility or SINR improvement.
-/

public section

namespace Papers.arxiv_2404_17263

open scoped BigOperators

/-! ### Section 1: Binary Mode Indicator, Greedy Candidates, and Algorithm 2 -/

/-- Binary AP mode vector `a` induced by the communication AP subset `ACom`:
`1` for `m ∈ ACom` (C-AP) and `0` for `m ∉ ACom` (S-AP). -/
def modeIndicator {M : ℕ} (ACom : Finset (Fin M)) : Fin M → ℝ :=
  fun m ↦ if m ∈ ACom then 1 else 0

lemma modeIndicator_def {M : ℕ} (ACom : Finset (Fin M)) :
    modeIndicator ACom = fun m ↦ if m ∈ ACom then 1 else 0 :=
  (rfl)

@[simp]
lemma modeIndicator_apply {M : ℕ} (ACom : Finset (Fin M)) (m : Fin M) :
    modeIndicator ACom m = if m ∈ ACom then 1 else 0 :=
  (rfl)

lemma modeIndicator_binary {M : ℕ} (ACom : Finset (Fin M)) (m : Fin M) :
    modeIndicator ACom m = 0 ∨ modeIndicator ACom m = 1 := by
  by_cases hm : m ∈ ACom <;> simp [hm]

lemma modeIndicator_mem_Icc {M : ℕ} (ACom : Finset (Fin M)) (m : Fin M) :
    modeIndicator ACom m ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hm : m ∈ ACom <;> simp [hm]

/-- Sensing AP set `A_Sen := M \ A_Com` complementary to `ACom`. -/
def aSenSet {M : ℕ} (ACom : Finset (Fin M)) : Finset (Fin M) :=
  Finset.univ \ ACom

lemma aSenSet_def {M : ℕ} (ACom : Finset (Fin M)) :
    aSenSet ACom = Finset.univ \ ACom :=
  (rfl)

@[simp]
lemma mem_aSenSet_iff {M : ℕ} {ACom : Finset (Fin M)} {m : Fin M} :
    m ∈ aSenSet ACom ↔ m ∉ ACom := by
  simp [aSenSet_def]

/-- Predicate that AP `m ∈ A_Sen` can switch to communication mode while preserving
`MASR_l ≥ κ` for every sensing zone `l`. -/
def IsGreedyCandidate {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (γ : Fin M → Fin K → ℝ) (κ : ℝ) (ACom : Finset (Fin M)) (m : Fin M) : Prop :=
  m ∈ aSenSet ACom ∧
    ∀ l : Fin L, κ ≤ masrClosed d lam S W N θ (modeIndicator (insert m ACom)) ηc ηs γ l

lemma isGreedyCandidate_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (γ : Fin M → Fin K → ℝ) (κ : ℝ) (ACom : Finset (Fin M)) (m : Fin M) :
    IsGreedyCandidate d lam S W N θ ηc ηs γ κ ACom m ↔
      m ∈ aSenSet ACom ∧
        ∀ l : Fin L, κ ≤ masrClosed d lam S W N θ (modeIndicator (insert m ACom)) ηc ηs γ l :=
  (Iff.rfl)

/-- Finset of all greedy candidates in `aSenSet ACom`. -/
noncomputable def greedyCandidates {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K))
    (N : ℕ) (θ : Fin M → Fin L → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (γ : Fin M → Fin K → ℝ) (κ : ℝ) (ACom : Finset (Fin M)) : Finset (Fin M) :=
  @Finset.filter (Fin M) (IsGreedyCandidate d lam S W N θ ηc ηs γ κ ACom)
    (Classical.decPred _) (aSenSet ACom)

lemma greedyCandidates_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K))
    (N : ℕ) (θ : Fin M → Fin L → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (γ : Fin M → Fin K → ℝ) (κ : ℝ) (ACom : Finset (Fin M)) :
    greedyCandidates d lam S W N θ ηc ηs γ κ ACom =
      @Finset.filter (Fin M) (IsGreedyCandidate d lam S W N θ ηc ηs γ κ ACom)
        (Classical.decPred _) (aSenSet ACom) :=
  (rfl)

@[simp]
lemma mem_greedyCandidates_iff {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)}
    {N : ℕ} {θ : Fin M → Fin L → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ}
    {γ : Fin M → Fin K → ℝ} {κ : ℝ} {ACom : Finset (Fin M)} {m : Fin M} :
    m ∈ greedyCandidates d lam S W N θ ηc ηs γ κ ACom ↔
      IsGreedyCandidate d lam S W N θ ηc ηs γ κ ACom m := by
  rw [greedyCandidates_def, @Finset.mem_filter _ _ (Classical.decPred _) _, isGreedyCandidate_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Candidate score `Π_m` computed in lines 6–10 of Algorithm 2 (`0` when MASR fails). -/
noncomputable def greedyCandidatePi {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ : ℝ)
    (ACom : Finset (Fin M)) (m : Fin M) : ℝ :=
  @ite ℝ (IsGreedyCandidate d lam S W N θ ηc ηs γ κ ACom m) (Classical.propDecidable _)
    (p1Objective S W N ρ β γ ϱ (modeIndicator (insert m ACom)) ηc ηs) 0

lemma greedyCandidatePi_def {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ : ℝ)
    (ACom : Finset (Fin M)) (m : Fin M) :
    greedyCandidatePi d lam S W N ρ θ β γ ϱ ηc ηs κ ACom m =
      @ite ℝ (IsGreedyCandidate d lam S W N θ ηc ηs γ κ ACom m) (Classical.propDecidable _)
        (p1Objective S W N ρ β γ ϱ (modeIndicator (insert m ACom)) ηc ηs) 0 :=
  (rfl)

/-- Chosen maximizer of a real-valued score over a nonempty `Finset`. -/
noncomputable def greedyArgmax {α : Type*} (T : Finset α) (f : α → ℝ) (hT : T.Nonempty) : α :=
  Classical.choose (Finset.exists_max_image T f hT)

lemma greedyArgmax_def {α : Type*} (T : Finset α) (f : α → ℝ) (hT : T.Nonempty) :
    greedyArgmax T f hT = Classical.choose (Finset.exists_max_image T f hT) :=
  (rfl)

lemma greedyArgmax_mem {α : Type*} (T : Finset α) (f : α → ℝ) (hT : T.Nonempty) :
    greedyArgmax T f hT ∈ T :=
  (Classical.choose_spec (Finset.exists_max_image T f hT)).1

lemma greedyArgmax_max {α : Type*} (T : Finset α) (f : α → ℝ) (hT : T.Nonempty)
    {x : α} (hx : x ∈ T) : f x ≤ f (greedyArgmax T f hT) :=
  (Classical.choose_spec (Finset.exists_max_image T f hT)).2 x hx

/-- Literal lines 12–16 of Algorithm 2 (`alg:Grreedy`, `L1319–1323`), maximizing `Π_m`
over `ACom` and switching `m⋆` whenever `|Π⋆[i+1] - piCur| ≥ emin`. When `ACom = ∅`,
the maximization domain is empty (`0`) and no AP can be selected. -/
noncomputable def greedyStepLiteral {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ emin : ℝ)
    (ACom : Finset (Fin M)) (piCur : ℝ) : Finset (Fin M) :=
  @dite (Finset (Fin M)) ACom.Nonempty (Classical.propDecidable _)
    (fun hA ↦
      let f := greedyCandidatePi d lam S W N ρ θ β γ ϱ ηc ηs κ ACom
      let mStar := greedyArgmax ACom f hA
      let e := |f mStar - piCur|
      @ite (Finset (Fin M)) (emin ≤ e) (Classical.propDecidable _) (insert mStar ACom) ACom)
    (fun _ ↦ ACom)

lemma greedyStepLiteral_def {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ emin : ℝ)
    (ACom : Finset (Fin M)) (piCur : ℝ) :
    greedyStepLiteral d lam S W N ρ θ β γ ϱ ηc ηs κ emin ACom piCur =
      @dite (Finset (Fin M)) ACom.Nonempty (Classical.propDecidable _)
        (fun hA ↦
          let f := greedyCandidatePi d lam S W N ρ θ β γ ϱ ηc ηs κ ACom
          let mStar := greedyArgmax ACom f hA
          let e := |f mStar - piCur|
          @ite (Finset (Fin M)) (emin ≤ e) (Classical.propDecidable _) (insert mStar ACom) ACom)
        (fun _ ↦ ACom) :=
  (rfl)

/-- Literal lines 12–16 of Algorithm 2 after fixing line 12's typo `ACom` to `aSenSet ACom`:
maximizes `Π_m` over `aSenSet ACom` and switches `m⋆` whenever `|Π⋆[i+1] - piCur| ≥ emin`. -/
noncomputable def greedyStepLiteralSen {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ emin : ℝ)
    (ACom : Finset (Fin M)) (piCur : ℝ) : Finset (Fin M) :=
  @dite (Finset (Fin M)) (aSenSet ACom).Nonempty (Classical.propDecidable _)
    (fun hS ↦
      let f := greedyCandidatePi d lam S W N ρ θ β γ ϱ ηc ηs κ ACom
      let mStar := greedyArgmax (aSenSet ACom) f hS
      let e := |f mStar - piCur|
      @ite (Finset (Fin M)) (emin ≤ e) (Classical.propDecidable _) (insert mStar ACom) ACom)
    (fun _ ↦ ACom)

lemma greedyStepLiteralSen_def {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ emin : ℝ)
    (ACom : Finset (Fin M)) (piCur : ℝ) :
    greedyStepLiteralSen d lam S W N ρ θ β γ ϱ ηc ηs κ emin ACom piCur =
      @dite (Finset (Fin M)) (aSenSet ACom).Nonempty (Classical.propDecidable _)
        (fun hS ↦
          let f := greedyCandidatePi d lam S W N ρ θ β γ ϱ ηc ηs κ ACom
          let mStar := greedyArgmax (aSenSet ACom) f hS
          let e := |f mStar - piCur|
          @ite (Finset (Fin M)) (emin ≤ e) (Classical.propDecidable _) (insert mStar ACom) ACom)
        (fun _ ↦ ACom) :=
  (rfl)

/-- Repaired single iteration of Algorithm 2: searches feasible candidates
`C := greedyCandidates ... ACom ⊆ aSenSet ACom`, tracks `min_k SINR_k` consistently, and
switches `m⋆` only when `C.Nonempty ∧ emin ≤ Π_next - Π_cur ∧ Π_cur ≤ Π_next`. -/
noncomputable def greedyStepRepaired {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ emin : ℝ)
    (ACom : Finset (Fin M)) : Finset (Fin M) :=
  let C := greedyCandidates d lam S W N θ ηc ηs γ κ ACom
  @dite (Finset (Fin M)) C.Nonempty (Classical.propDecidable _)
    (fun hC ↦
      let score := fun m : Fin M ↦
        p1Objective S W N ρ β γ ϱ (modeIndicator (insert m ACom)) ηc ηs
      let mStar := greedyArgmax C score hC
      let piCur := p1Objective S W N ρ β γ ϱ (modeIndicator ACom) ηc ηs
      let piNext := score mStar
      @ite (Finset (Fin M)) (emin ≤ piNext - piCur ∧ piCur ≤ piNext)
        (Classical.propDecidable _) (insert mStar ACom) ACom)
    (fun _ ↦ ACom)

lemma greedyStepRepaired_def {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ emin : ℝ)
    (ACom : Finset (Fin M)) :
    greedyStepRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin ACom =
      let C := greedyCandidates d lam S W N θ ηc ηs γ κ ACom
      @dite (Finset (Fin M)) C.Nonempty (Classical.propDecidable _)
        (fun hC ↦
          let score := fun m : Fin M ↦
            p1Objective S W N ρ β γ ϱ (modeIndicator (insert m ACom)) ηc ηs
          let mStar := greedyArgmax C score hC
          let piCur := p1Objective S W N ρ β γ ϱ (modeIndicator ACom) ηc ηs
          let piNext := score mStar
          @ite (Finset (Fin M)) (emin ≤ piNext - piCur ∧ piCur ≤ piNext)
            (Classical.propDecidable _) (insert mStar ACom) ACom)
        (fun _ ↦ ACom) :=
  (rfl)

/-- Iterative repaired Algorithm 2 trajectory starting from `ACom = ∅` at `n = 0`. -/
noncomputable def greedyLoopRepaired {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ emin : ℝ) :
    ℕ → Finset (Fin M)
  | 0 => ∅
  | n + 1 =>
      greedyStepRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin
        (greedyLoopRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin n)

lemma greedyLoopRepaired_zero {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ emin : ℝ) :
    greedyLoopRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin 0 = ∅ :=
  (rfl)

lemma greedyLoopRepaired_succ {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ emin : ℝ) (n : ℕ) :
    greedyLoopRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin (n + 1) =
      greedyStepRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin
        (greedyLoopRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin n) :=
  (rfl)

/-- Literal `greedyStepLiteral` always returns `ACom` unchanged because maximizing over `ACom`
either finds no element (`ACom = ∅`) or picks `m⋆ ∈ ACom` so `insert m⋆ ACom = ACom`. -/
theorem greedyStepLiteral_eq_self {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ emin : ℝ)
    (ACom : Finset (Fin M)) (piCur : ℝ) :
    greedyStepLiteral d lam S W N ρ θ β γ ϱ ηc ηs κ emin ACom piCur = ACom := by
  classical
  rw [greedyStepLiteral_def]
  by_cases hA : ACom.Nonempty
  · simp only [hA, ↓reduceDIte]
    split_ifs
    · exact Finset.insert_eq_of_mem (greedyArgmax_mem ACom _ hA)
    · rfl
  · simp only [hA, ↓reduceDIte]

private lemma greedyStepRepaired_step_props {M K L : ℕ} [NeZero K] {d lam : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ}
    {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {κ emin : ℝ}
    (ACom : Finset (Fin M)) :
    let next := greedyStepRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin ACom
    ACom ⊆ next ∧
      (next = ACom ∨
        (next.card = ACom.card + 1 ∧
          ∀ l : Fin L, κ ≤ masrClosed d lam S W N θ (modeIndicator next) ηc ηs γ l)) ∧
      p1Objective S W N ρ β γ ϱ (modeIndicator ACom) ηc ηs ≤
        p1Objective S W N ρ β γ ϱ (modeIndicator next) ηc ηs := by
  classical
  dsimp only
  rw [greedyStepRepaired_def]
  dsimp only
  split_ifs with hC hguard
  · set score := fun m : Fin M ↦
      p1Objective S W N ρ β γ ϱ (modeIndicator (insert m ACom)) ηc ηs
    set mStar := greedyArgmax (greedyCandidates d lam S W N θ ηc ηs γ κ ACom) score hC
    have hmStar : IsGreedyCandidate d lam S W N θ ηc ηs γ κ ACom mStar :=
      mem_greedyCandidates_iff.mp (greedyArgmax_mem _ score hC)
    have hnot : mStar ∉ ACom := mem_aSenSet_iff.mp hmStar.1
    refine ⟨Finset.subset_insert mStar ACom, Or.inr ⟨Finset.card_insert_of_notMem hnot, hmStar.2⟩,
      hguard.2⟩
  · exact ⟨Finset.Subset.rfl, Or.inl rfl, le_rfl⟩
  · exact ⟨Finset.Subset.rfl, Or.inl rfl, le_rfl⟩

/-- `greedyLoopRepaired` preserves `MASR_l ≥ κ` for every sensing zone `l` at every step `n`,
assuming the initial all-sensing assignment `ACom = ∅` meets `MASR_l ≥ κ`. -/
theorem greedyLoopRepaired_preserves_masr {M K L : ℕ} [NeZero K] {d lam : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ}
    {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {κ emin : ℝ}
    (h0 : ∀ l : Fin L, κ ≤ masrClosed d lam S W N θ (modeIndicator (∅ : Finset (Fin M)))
      ηc ηs γ l) (n : ℕ) :
    ∀ l : Fin L, κ ≤ masrClosed d lam S W N θ
      (modeIndicator (greedyLoopRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin n))
      ηc ηs γ l := by
  induction n with
  | zero => simpa [greedyLoopRepaired_zero] using h0
  | succ n ih =>
      rw [greedyLoopRepaired_succ]
      obtain ⟨_, hstep | ⟨_, hmasr⟩, _⟩ :=
        greedyStepRepaired_step_props (d := d) (lam := lam) (S := S) (W := W) (N := N) (ρ := ρ)
          (θ := θ) (β := β) (γ := γ) (ϱ := ϱ) (ηc := ηc) (ηs := ηs) (κ := κ) (emin := emin)
          (greedyLoopRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin n)
      · rw [hstep]; exact ih
      · exact hmasr

/-- Monotonicity of the minimum UE SINR along `greedyLoopRepaired`. -/
theorem greedyLoopRepaired_monotone_minSinr {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ emin : ℝ) :
    Monotone (fun n : ℕ ↦
      p1Objective S W N ρ β γ ϱ
        (modeIndicator (greedyLoopRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin n)) ηc ηs) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [greedyLoopRepaired_succ]
  exact (greedyStepRepaired_step_props (d := d) (lam := lam) (S := S) (W := W) (N := N) (ρ := ρ)
    (θ := θ) (β := β) (γ := γ) (ϱ := ϱ) (ηc := ηc) (ηs := ηs) (κ := κ) (emin := emin)
    (greedyLoopRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin n)).2.2

/-- Finite termination of `greedyLoopRepaired` in at most `M` steps. -/
theorem greedyLoopRepaired_terminates {M K L : ℕ} [NeZero K] (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (κ emin : ℝ) :
    ∀ n : ℕ, M ≤ n →
      greedyLoopRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin n =
        greedyLoopRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin M := by
  let loop := greedyLoopRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin
  have hinv : ∀ k : ℕ, k ≤ (loop k).card ∨ loop (k + 1) = loop k := by
    intro k
    induction k with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ k ih =>
        rcases ih with hcard | hfix
        · obtain ⟨_, hstep | ⟨hinc, _⟩, _⟩ :=
            greedyStepRepaired_step_props (d := d) (lam := lam) (S := S) (W := W) (N := N)
              (ρ := ρ) (θ := θ) (β := β) (γ := γ) (ϱ := ϱ) (ηc := ηc) (ηs := ηs) (κ := κ)
              (emin := emin) (loop k)
          · right
            change greedyStepRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin (loop (k + 1)) =
              loop (k + 1)
            have hkp : loop (k + 1) = loop k := hstep
            rw [hkp]
            exact hstep
          · left
            have hinc' : (loop (k + 1)).card = (loop k).card + 1 := hinc
            omega
        · right
          change greedyStepRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin (loop (k + 1)) =
            loop (k + 1)
          rw [hfix]
          exact hfix
  have hM : loop (M + 1) = loop M := by
    rcases hinv M with hcard | hfix
    · obtain ⟨_, hstep | ⟨hinc, _⟩, _⟩ :=
        greedyStepRepaired_step_props (d := d) (lam := lam) (S := S) (W := W) (N := N)
          (ρ := ρ) (θ := θ) (β := β) (γ := γ) (ϱ := ϱ) (ηc := ηc) (ηs := ηs) (κ := κ)
          (emin := emin) (loop M)
      · exact hstep
      · exfalso
        have hle : (loop (M + 1)).card ≤ M := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (loop (M + 1))
        have hinc' : (loop (M + 1)).card = (loop M).card + 1 := hinc
        omega
    · exact hfix
  have hafter : ∀ k : ℕ, loop (M + k) = loop M := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        change greedyStepRepaired d lam S W N ρ θ β γ ϱ ηc ηs κ emin (loop (M + k)) = loop M
        rw [ih]
        exact hM
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hafter k

/-- Squared ULA cross-beam inner product at `d = 1, lam = 4, N = 2` between `0` and `π / 2`. -/
theorem ulaResponse_1_4_zero_pi_div_two_norm_sq :
    ‖star (ulaResponse 1 4 0 2) ⬝ᵥ ulaResponse 1 4 (Real.pi / 2) 2‖ ^ 2 = 2 := by
  have h0 : ulaResponse 1 4 0 2 0 = 1 := by simp [ulaResponse_apply]
  have h1 : ulaResponse 1 4 0 2 1 = 1 := by simp [ulaResponse_apply]
  have h2 : ulaResponse 1 4 (Real.pi / 2) 2 0 = 1 := by simp [ulaResponse_apply]
  have h3 : ulaResponse 1 4 (Real.pi / 2) 2 1 = Complex.I := by
    rw [ulaResponse_apply]
    have hexp :
        (2 * Real.pi * 1 / 4 * ((1 : Fin 2) : ℝ) * Real.sin (Real.pi / 2) : ℝ) =
          Real.pi / 2 := by
      simp only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_one, Real.sin_pi_div_two]
      ring
    rw [hexp, mul_comm Complex.I]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hdot :
      star (ulaResponse 1 4 0 2) ⬝ᵥ ulaResponse 1 4 (Real.pi / 2) 2 = 1 + Complex.I := by
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply, h0, h1, h2, h3]
    simp
  rw [hdot, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num

/-- Symmetric squared ULA cross-beam inner product between `π / 2` and `0`. -/
theorem ulaResponse_1_4_pi_div_two_zero_norm_sq :
    ‖star (ulaResponse 1 4 (Real.pi / 2) 2) ⬝ᵥ ulaResponse 1 4 0 2‖ ^ 2 = 2 := by
  have hconj :
      star (ulaResponse 1 4 (Real.pi / 2) 2) ⬝ᵥ ulaResponse 1 4 0 2 =
        star (star (ulaResponse 1 4 0 2) ⬝ᵥ ulaResponse 1 4 (Real.pi / 2) 2) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact mul_comm _ _
  rw [hconj, norm_star]
  exact ulaResponse_1_4_zero_pi_div_two_norm_sq

/-- Concrete `M = 2, K = 1, L = 2, N = 2` genuine-carrier counterexample demonstrating both
failures of literal Algorithm 2 (`alg:Grreedy`, `L1319–1323`):
1. At `i = 0` (`ACom = ∅`), `greedyStepLiteral` searches `ACom = ∅` and stays at `∅` (`SINR = 0`),
   whereas `greedyStepRepaired` selects an AP and achieves `SINR = 1 / 7` while preserving MASR;
2. At `i = 1` (`ACom = loop 1`, where `aSenSet ACom` has one AP that violates `MASR ≥ κ`),
   even after fixing line 12 to `aSenSet ACom`, `greedyStepLiteralSen` triggers `e ≥ emin` and
   switches to `{0, 1}` with `MASR_0 = 0 < 1 = κ`, while `greedyLoopRepaired` stops safely. -/
theorem exists_greedyLiteral_failures :
    ∃ (d lam ρ κ emin : ℝ) (S W : Fin 2 → Finset (Fin 1)) (θ : Fin 2 → Fin 2 → ℝ)
      (β γ : Fin 2 → Fin 1 → ℝ) (ηc : Fin 2 → Fin 1 → ℝ) (ηs : Fin 2 → Fin 2 → ℝ),
      0 < ρ ∧ 0 < κ ∧ 0 < emin ∧ (∀ m k, 0 < β m k) ∧
      (∀ m k, γ m k = mmseGain 1 (1 / 2) (β m k)) ∧
      IsUEPartition S W ∧ (∀ m, (S m).card < 2) ∧
      (∀ m, cAPPowerSum S W 2 ηc γ m ≤ 1) ∧
      (∀ m, sAPPowerSum ηs m ≤ 1 / 2) ∧
      (let ϱ := ϱTrueCoeff S W 2 β γ
       let A1 := greedyLoopRepaired d lam S W 2 ρ θ β γ ϱ ηc ηs κ emin 1
       let pi1 := p1Objective S W 2 ρ β γ ϱ (modeIndicator A1) ηc ηs
       let A1Lit := greedyStepLiteral d lam S W 2 ρ θ β γ ϱ ηc ηs κ emin ∅ 0
       let A2LitSen := greedyStepLiteralSen d lam S W 2 ρ θ β γ ϱ ηc ηs κ emin A1 pi1
       A1Lit = ∅ ∧
       p1Objective S W 2 ρ β γ ϱ (modeIndicator A1Lit) ηc ηs = 0 ∧
       A1.card = 1 ∧ 0 < pi1 ∧
       (∀ l : Fin 2, κ ≤ masrClosed d lam S W 2 θ (modeIndicator A1) ηc ηs γ l) ∧
       greedyLoopRepaired d lam S W 2 ρ θ β γ ϱ ηc ηs κ emin 2 = A1 ∧
       masrClosed d lam S W 2 θ (modeIndicator A2LitSen) ηc ηs γ 0 < κ) := by
  let S : Fin 2 → Finset (Fin 1) := fun _ ↦ {0}
  let W : Fin 2 → Finset (Fin 1) := fun _ ↦ ∅
  let θ : Fin 2 → Fin 2 → ℝ := fun _ l ↦ if l = 0 then 0 else Real.pi / 2
  let β : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 2
  let γ : Fin 2 → Fin 1 → ℝ := fun m k ↦ mmseGain 1 (1 / 2) (β m k)
  let ηc : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  let ηs : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  have hγval : ∀ m k, γ m k = 1 := by
    intro m k; simp [γ, β, mmseGain_def]; norm_num
  have hνval : ∀ m k, νCoeff S W 2 m k = 1 := by
    intro m k; fin_cases k; simp [νCoeff_def, S, W]; norm_num
  have hfval : ∀ m k, fCoeff S W 2 m k = 1 := by
    intro m k; fin_cases k; simp [fCoeff_def, S, W]
  have hϱval : ∀ m k₁ k₂, ϱTrueCoeff S W 2 β γ m k₁ k₂ = 1 := by
    intro m k₁ k₂; fin_cases k₁; fin_cases k₂; simp [ϱTrueCoeff_def, S, W, hγval, β]; norm_num
  have hmasr_singleton : ∀ (a0 : Fin 2) (l : Fin 2),
      masrClosed 1 4 S W 2 θ (modeIndicator {a0}) ηc ηs γ l = 1 := by
    intro a0 l
    rw [masrClosed_def]
    have hnum : ∑ m : Fin 2, (1 - modeIndicator {a0} m) * ((2 : ℕ) : ℝ) ^ 2 * ηs m l = 1 := by
      fin_cases a0 <;> simp [Fin.sum_univ_two, ηs] <;> norm_num
    have hden1 : ∑ m : Fin 2, ∑ k : Fin 1,
        modeIndicator {a0} m * ηc m k * γ m k * νCoeff S W 2 m k = 1 / 2 := by
      fin_cases a0 <;> simp [ηc, hγval, hνval]
    have hpair : ∀ m l : Fin 2,
        (∑ l' ∈ Finset.univ.erase l, (1 - modeIndicator {a0} m) * ηs m l' *
          ‖star (ulaResponse 1 4 (θ m l) 2) ⬝ᵥ ulaResponse 1 4 (θ m l') 2‖ ^ 2) =
          (1 - modeIndicator {a0} m) * (1 / 2) := by
      intro m l
      rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1) with rfl | rfl
      · rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.sum_singleton]
        simp only [θ, one_ne_zero, ↓reduceIte]
        rw [ulaResponse_1_4_zero_pi_div_two_norm_sq]
        simp only [ηs]; ring
      · rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.sum_singleton]
        simp only [θ, one_ne_zero, ↓reduceIte]
        rw [ulaResponse_1_4_pi_div_two_zero_norm_sq]
        simp only [ηs]; ring
    have hden2 : ∑ m : Fin 2, ∑ l' ∈ Finset.univ.erase l,
        (1 - modeIndicator {a0} m) * ηs m l' *
          ‖star (ulaResponse 1 4 (θ m l) 2) ⬝ᵥ ulaResponse 1 4 (θ m l') 2‖ ^ 2 = 1 / 2 := by
      simp_rw [hpair]
      fin_cases a0 <;> simp [Fin.sum_univ_two]
    rw [hnum, hden1, hden2]
    norm_num
  have hmasr_univ : ∀ l : Fin 2,
      masrClosed 1 4 S W 2 θ (modeIndicator Finset.univ) ηc ηs γ l = 0 := by
    intro l
    rw [masrClosed_def]
    have hnum : ∑ m : Fin 2, (1 - modeIndicator (Finset.univ : Finset (Fin 2)) m) *
        ((2 : ℕ) : ℝ) ^ 2 * ηs m l = 0 := by
      simp
    rw [hnum, zero_div]
  have hsinr_singleton : ∀ a0 : Fin 2,
      p1Objective S W 2 1 β γ (ϱTrueCoeff S W 2 β γ) (modeIndicator {a0}) ηc ηs = 1 / 7 := by
    intro a0
    rw [p1Objective_def]
    have h0 : sinrFromCoeff S W 2 1 β γ (ϱTrueCoeff S W 2 β γ) (modeIndicator {a0}) ηc ηs 0 =
        1 / 7 := by
      rw [sinrFromCoeff_def]
      fin_cases a0 <;> simp [Fin.sum_univ_two, ηc, ηs, hγval, hfval, hϱval, β] <;> norm_num
    simp [Finset.univ_unique, h0]
  have hsinr_empty :
      p1Objective S W 2 1 β γ (ϱTrueCoeff S W 2 β γ) (modeIndicator (∅ : Finset (Fin 2)))
        ηc ηs = 0 := by
    rw [p1Objective_def]
    simp [sinrFromCoeff_def]
  refine ⟨1, 4, 1, 1, 1 / 10, S, W, θ, β, γ, ηc, ηs, one_pos, one_pos, by norm_num,
    fun _ _ ↦ by norm_num [β], fun _ _ ↦ rfl, ?_, fun _ ↦ by decide, ?_, ?_, ?_⟩
  · rw [isUEPartition_iff]; intro m; constructor <;> decide
  · intro m; simp [cAPPowerSum_def, ηc, hγval, hνval]; norm_num
  · intro m; simp [sAPPowerSum_def, ηs]; norm_num
  · dsimp only
    let ϱ := ϱTrueCoeff S W 2 β γ
    have hCand0 : greedyCandidates 1 4 S W 2 θ ηc ηs γ 1 ∅ = Finset.univ := by
      ext m
      rw [mem_greedyCandidates_iff, isGreedyCandidate_def, mem_aSenSet_iff]
      simp only [Finset.mem_univ, iff_true]
      refine ⟨Finset.notMem_empty m, fun l ↦ ?_⟩
      simpa using (hmasr_singleton m l).ge
    have hA1ex : ∃ a0 : Fin 2,
        greedyLoopRepaired 1 4 S W 2 1 θ β γ ϱ ηc ηs 1 (1 / 10) 1 = {a0} := by
      rw [greedyLoopRepaired_succ, greedyLoopRepaired_zero, greedyStepRepaired_def]
      dsimp only
      have hC : (greedyCandidates 1 4 S W 2 θ ηc ηs γ 1 ∅).Nonempty := by
        rw [hCand0]; exact Finset.univ_nonempty
      set mStar := greedyArgmax (greedyCandidates 1 4 S W 2 θ ηc ηs γ 1 ∅)
        (fun m ↦ p1Objective S W 2 1 β γ ϱ (modeIndicator (insert m ∅)) ηc ηs) hC
      simp only [hC, ↓reduceDIte]
      split_ifs with hguard
      · exact ⟨mStar, rfl⟩
      · exfalso
        have hpiNext : p1Objective S W 2 1 β γ ϱ (modeIndicator (insert mStar ∅)) ηc ηs =
            1 / 7 := by
          simpa using hsinr_singleton mStar
        have hpiCur : p1Objective S W 2 1 β γ ϱ (modeIndicator (∅ : Finset (Fin 2))) ηc ηs =
            0 :=
          hsinr_empty
        apply hguard
        change (1 / 10 : ℝ) ≤
            p1Objective S W 2 1 β γ ϱ (modeIndicator (insert mStar ∅)) ηc ηs -
              p1Objective S W 2 1 β γ ϱ (modeIndicator (∅ : Finset (Fin 2))) ηc ηs ∧
          p1Objective S W 2 1 β γ ϱ (modeIndicator (∅ : Finset (Fin 2))) ηc ηs ≤
            p1Objective S W 2 1 β γ ϱ (modeIndicator (insert mStar ∅)) ηc ηs
        rw [hpiNext, hpiCur]
        norm_num
    obtain ⟨a0, hA1⟩ := hA1ex
    let other : Fin 2 := if a0 = 0 then 1 else 0
    have haSen1 : aSenSet {a0} = {other} := by
      ext m; fin_cases a0 <;> fin_cases m <;> simp [other]
    have hnotCand : ¬ IsGreedyCandidate 1 4 S W 2 θ ηc ηs γ 1 {a0} other := by
      intro hc
      have hins : insert other {a0} = Finset.univ := by fin_cases a0 <;> decide
      have h0 := hc.2 0
      rw [hins, hmasr_univ 0] at h0
      linarith
    have hCand1 : greedyCandidates 1 4 S W 2 θ ηc ηs γ 1 {a0} = ∅ := by
      ext m
      rw [mem_greedyCandidates_iff, isGreedyCandidate_def, mem_aSenSet_iff]
      simp only [Finset.notMem_empty, iff_false, not_and, not_forall, not_le]
      intro hm
      have hm_eq : m = other := by
        have : m ∈ aSenSet {a0} := mem_aSenSet_iff.mpr hm
        rw [haSen1, Finset.mem_singleton] at this
        exact this
      subst hm_eq
      refine ⟨0, ?_⟩
      have hins : insert other {a0} = Finset.univ := by fin_cases a0 <;> decide
      rw [hins, hmasr_univ 0]
      norm_num
    have hA1Lit : greedyStepLiteral 1 4 S W 2 1 θ β γ ϱ ηc ηs 1 (1 / 10) ∅ 0 = ∅ :=
      greedyStepLiteral_eq_self _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hpi1 : p1Objective S W 2 1 β γ ϱ (modeIndicator {a0}) ηc ηs = 1 / 7 :=
      hsinr_singleton a0
    have hA2Rep :
        greedyLoopRepaired 1 4 S W 2 1 θ β γ ϱ ηc ηs 1 (1 / 10) 2 = {a0} := by
      rw [greedyLoopRepaired_succ, hA1, greedyStepRepaired_def]
      dsimp only
      rw [hCand1]
      simp
    have hA2Lit :
        greedyStepLiteralSen 1 4 S W 2 1 θ β γ ϱ ηc ηs 1 (1 / 10) {a0} (1 / 7) = Finset.univ := by
      rw [greedyStepLiteralSen_def]
      dsimp only
      have hS : (aSenSet {a0}).Nonempty := by rw [haSen1]; exact Finset.singleton_nonempty other
      set mStar := greedyArgmax (aSenSet {a0})
        (greedyCandidatePi 1 4 S W 2 1 θ β γ ϱ ηc ηs 1 {a0}) hS
      have hmStar_eq : mStar = other := by
        have hmem : mStar ∈ aSenSet {a0} := greedyArgmax_mem (aSenSet {a0}) _ hS
        rw [haSen1, Finset.mem_singleton] at hmem
        exact hmem
      simp only [hS, ↓reduceDIte]
      split_ifs with hguard
      · change insert mStar {a0} = Finset.univ
        rw [hmStar_eq]
        fin_cases a0 <;> decide
      · exfalso
        have hf0 : greedyCandidatePi 1 4 S W 2 1 θ β γ ϱ ηc ηs 1 {a0} mStar = 0 := by
          rw [greedyCandidatePi_def, hmStar_eq]
          simp [hnotCand]
        apply hguard
        change (1 / 10 : ℝ) ≤ |greedyCandidatePi 1 4 S W 2 1 θ β γ ϱ ηc ηs 1 {a0} mStar - 1 / 7|
        rw [hf0]
        norm_num
    refine ⟨hA1Lit, by rw [hA1Lit]; exact hsinr_empty, by rw [hA1]; simp, ?_, ?_, ?_, ?_⟩
    · rw [hA1, hpi1]; norm_num
    · intro l; rw [hA1, hmasr_singleton a0 l]
    · rw [hA1, hA2Rep]
    · rw [hA1, hpi1, hA2Lit, hmasr_univ 0]
      norm_num

end Papers.arxiv_2404_17263
