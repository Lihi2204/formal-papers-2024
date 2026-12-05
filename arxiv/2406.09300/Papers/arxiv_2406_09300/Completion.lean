module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Marin, Paaras Padhiar, "Nested
   Sequents for Quasi-transitive Modal Logics", arXiv:2406.09300 (v1),
   https://arxiv.org/abs/2406.09300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09300.CutCompleteness

/-!
# System Completion and Admissibility of Modal Structural Rules (Propositions 2, 3, and 4)

This module formalizes Subsection 3.1 (`\label{sec:cutelim}`, lines 501–730) of Sonia Marin and
Paaras Padhiar, *"Nested Sequents for Quasi-transitive Modal Logics"* (`arXiv:2406.09300v1`):

- **Definition 10** (`\label{def:completion}`, lines 506–516): the completion stages
  `completionStage X p` (`\mathsf{X}_p`) and system completion `completion X` (`\hat{\mathsf{X}}`).
- **Proposition 2** (lines 519–524): closure of `completion X` under `(m, n) ↦ m + n - 1`
  (`prop_completion_closed`).
- **Figure 5** (`\label{fig:struct}`, lines 528–543): the modal structural rule `\boxtimes_{k n}`,
  plus the simplified depth-`n` structural rule `\boxtimes'_{k n}`.
- **Proposition 3** (`\label{prop:smallstrucadm}`, lines 545–703): cut-rank-preserving
  admissibility of `\boxtimes_{k n}` for `n ∈ X` in `\mathsf{nK} + \Diamond_{k \hat{\mathsf{X}}}
  + \mathsf{cut}` (`prop_smallstrucadm`).
- **Proposition 4** (`\label{prop:strucadm}`, lines 707–730): cut-rank-preserving admissibility
  of `\boxtimes_{k n}` for all `n ∈ \hat{\mathsf{X}}` in
  `\mathsf{nK} + \Diamond_{k \hat{\mathsf{X}}} + \mathsf{cut}` (`prop_strucadm`).

## Main declarations

- `completionStage`, `completion`, `subset_completion`, `completion_mono`, `completion_idem`.
- `prop_completion_closed` (Proposition 2).
- `small_struc_admissible` (`\boxtimes'_{k n}` admissibility).
- `prop_smallstrucadm` (Proposition 3).
- `prop_strucadm` (Proposition 4).

## Source correspondence

- `main.tex` (`\label{sec:cutelim}`, lines 501–730).

## Formalization Notes

- Definition 10 (`main.tex:512`) writes `\mathsf{X}_{p+1} := \mathsf{X}_p ∪
  { m + n - 1 : m, n ∈ \mathsf{X}_n }`, binding `n` inside the comprehension; as confirmed by
  the proof of Lemma 2 (`main.tex:951`), the intended stage index is `\mathsf{X}_p`.
- Figure 5 (`\label{fig:struct}`, `main.tex:536`) writes unbound `\Delta_j` in the premise
  `[\Delta_1, [\dots, [\Delta_{n-1}, [\Delta_j]] \dots]]` whereas the conclusion on line 533
  has `\Delta_n`; the intended innermost sequent is `\Delta_n`.
-/

namespace Papers.arxiv_2406_09300

universe u

public section

/-! ### Definition 10 & Proposition 2: System Completion (`main.tex:506-524`) -/

section Completion

/-- Stage `p` (`\mathsf{X}_p`) of the completion of an index set `X : Set ℕ`
(Definition 10, `main.tex:511-512`, repairing the typo `m, n ∈ X_n` to `m, n ∈ X_p`). -/
def completionStage (X : Set ℕ) : ℕ → Set ℕ
  | 0 => X
  | p + 1 =>
      completionStage X p ∪
        { k : ℕ | ∃ m ∈ completionStage X p, ∃ n ∈ completionStage X p, k = m + n - 1 }

@[simp] theorem completionStage_zero (X : Set ℕ) : completionStage X 0 = X := by
  rfl

theorem completionStage_succ (X : Set ℕ) (p : ℕ) :
    completionStage X (p + 1) =
      completionStage X p ∪
        { k : ℕ | ∃ m ∈ completionStage X p, ∃ n ∈ completionStage X p, k = m + n - 1 } := by
  rfl

/-- Monotonicity of completion stages in the stage index `p ≤ q`. -/
theorem completionStage_mono_step (X : Set ℕ) {p q : ℕ} (hpq : p ≤ q) :
    completionStage X p ⊆ completionStage X q := by
  induction hpq with
  | refl => exact Set.Subset.refl _
  | @step q _ ih => exact ih.trans Set.subset_union_left

/-- Monotonicity of completion stages in the base set `X ⊆ Y`. -/
theorem completionStage_mono_set {X Y : Set ℕ} (hXY : X ⊆ Y) :
    ∀ p : ℕ, completionStage X p ⊆ completionStage Y p
  | 0 => hXY
  | p + 1 => by
      intro k hk
      rcases hk with hp | ⟨m, hm, n, hn, rfl⟩
      · exact Or.inl (completionStage_mono_set hXY p hp)
      · exact Or.inr ⟨m, completionStage_mono_set hXY p hm,
          n, completionStage_mono_set hXY p hn, rfl⟩

/-- System completion `\hat{\mathsf{X}} = \bigcup_{p = 0}^\infty \mathsf{X}_p`
(Definition 10, `main.tex:514`). -/
def completion (X : Set ℕ) : Set ℕ :=
  ⋃ p : ℕ, completionStage X p

theorem mem_completion_iff {X : Set ℕ} {n : ℕ} :
    n ∈ completion X ↔ ∃ p : ℕ, n ∈ completionStage X p :=
  Set.mem_iUnion

/-- Every element of `X` belongs to its completion `\hat{\mathsf{X}}`. -/
theorem subset_completion (X : Set ℕ) : X ⊆ completion X := fun _ hn ↦
  mem_completion_iff.mpr ⟨0, hn⟩

/-- Monotonicity of `completion`: if `X ⊆ Y`, then `\hat{\mathsf{X}} ⊆ \hat{\mathsf{Y}}`. -/
theorem completion_mono {X Y : Set ℕ} (hXY : X ⊆ Y) : completion X ⊆ completion Y := by
  intro k hk
  rcases mem_completion_iff.mp hk with ⟨p, hp⟩
  exact mem_completion_iff.mpr ⟨p, completionStage_mono_set hXY p hp⟩

/-- If every element of `X` is `> 1`, then every element of `completionStage X p` is `> 1`. -/
theorem gt_one_of_mem_completionStage {X : Set ℕ} (hX : ∀ n ∈ X, 1 < n) :
    ∀ {p k : ℕ}, k ∈ completionStage X p → 1 < k
  | 0, _, hk => hX _ hk
  | p + 1, _, hk => by
      rcases hk with hp | ⟨m, hm, n, hn, rfl⟩
      · exact gt_one_of_mem_completionStage hX hp
      · have hm1 := gt_one_of_mem_completionStage hX hm
        have hn1 := gt_one_of_mem_completionStage hX hn
        omega

/-- If `X ⊆ { n : ℕ | n > 1 }`, then `completion X ⊆ { n : ℕ | n > 1 }`. -/
theorem gt_one_of_mem_completion {X : Set ℕ} (hX : ∀ n ∈ X, 1 < n) {k : ℕ}
    (hk : k ∈ completion X) : 1 < k := by
  rcases mem_completion_iff.mp hk with ⟨p, hp⟩
  exact gt_one_of_mem_completionStage hX hp

/-- **Proposition 2** (`main.tex:519-524`):
if `m, n ∈ \hat{\mathsf{X}}`, then `m + n - 1 ∈ \hat{\mathsf{X}}`. -/
theorem prop_completion_closed {X : Set ℕ} (_hX : ∀ k ∈ X, 1 < k) {m n : ℕ}
    (hm : m ∈ completion X) (hn : n ∈ completion X) :
    m + n - 1 ∈ completion X := by
  rcases mem_completion_iff.mp hm with ⟨p₁, hp₁⟩
  rcases mem_completion_iff.mp hn with ⟨p₂, hp₂⟩
  refine mem_completion_iff.mpr ⟨max p₁ p₂ + 1, Or.inr ⟨m, ?_, n, ?_, rfl⟩⟩
  · exact completionStage_mono_step X (Nat.le_max_left p₁ p₂) hp₁
  · exact completionStage_mono_step X (Nat.le_max_right p₁ p₂) hp₂

/-- Idempotence of system completion: `\widehat{\hat{\mathsf{X}}} = \hat{\mathsf{X}}`. -/
theorem completion_idem {X : Set ℕ} (hX : ∀ k ∈ X, 1 < k) :
    completion (completion X) = completion X := by
  apply Set.Subset.antisymm
  · intro k hk
    rcases mem_completion_iff.mp hk with ⟨p, hp⟩
    clear hk
    induction p generalizing k with
    | zero => exact hp
    | succ p ih =>
      rcases hp with hp' | ⟨m, hm, n, hn, rfl⟩
      · exact ih hp'
      · exact prop_completion_closed hX (ih hm) (ih hn)
  · exact subset_completion (completion X)

end Completion

/-! ### Propositions 3 & 4: Admissibility of Modal Structural Rules (`main.tex:528-730`) -/

section StructuralRules

variable {Atm : Type u}

private theorem mem_boxes_of_eq_box_add_s {P Δ_r Ξ M : NestedSequent Atm}
    (hP : P.boxes = 0) (h : P + Δ_r = Ξ + NestedSequent.box M) :
    M ∈ Δ_r.boxes := by
  have hb := congrArg NestedSequent.boxes h
  simp only [NestedSequent.boxes_add, hP, zero_add, NestedSequent.boxes_box] at hb
  have hm : M ∈ Ξ.boxes + {M} := by simp
  rwa [← hb] at hm

private theorem cancel_box_left_s {P Δ_r Δ_r' Ξ M : NestedSequent Atm}
    (hX₁ : P + Δ_r = Ξ + NestedSequent.box M)
    (hΔ_r' : Δ_r = NestedSequent.box M + Δ_r') :
    Ξ = P + Δ_r' := by
  apply NestedSequent.add_right_cancel (Δ := NestedSequent.box M)
  calc
    Ξ + NestedSequent.box M = P + Δ_r := hX₁.symm
    _ = P + (NestedSequent.box M + Δ_r') := by rw [hΔ_r']
    _ = (P + Δ_r') + NestedSequent.box M := by ac_rfl

private theorem split_box_free_one_box {P Δ₁ Δ_r Δ₂ X Δ : NestedSequent Atm}
    (hP : P.boxes = 0)
    (h : Δ₁ + (P + Δ_r) = Δ₂ + (NestedSequent.box X + Δ)) :
    ∃ Γ_rest : NestedSequent Atm,
      Δ₁ + Δ_r = NestedSequent.box X + Γ_rest ∧
      Γ_rest + P = Δ₂ + Δ := by
  have hm : X ∈ (Δ₁ + Δ_r).boxes := by
    have hb := congrArg NestedSequent.boxes h
    simp only [NestedSequent.boxes_add, hP, zero_add, NestedSequent.boxes_box] at hb
    have h0 : X ∈ Δ₂.boxes + ({X} + Δ.boxes) := by simp
    rw [NestedSequent.boxes_add]; rwa [← hb] at h0
  obtain ⟨Γ_rest, hΓ_rest⟩ := NestedSequent.mem_boxes_iff.mp hm
  refine ⟨Γ_rest, hΓ_rest, ?_⟩
  apply NestedSequent.add_left_cancel (Δ := NestedSequent.box X)
  calc
    NestedSequent.box X + (Γ_rest + P) = Δ₁ + (P + Δ_r) := by
      have h1 : Δ₁ + (P + Δ_r) = (Δ₁ + Δ_r) + P := by ac_rfl
      rw [h1, hΓ_rest]; ac_rfl
    _ = Δ₂ + (NestedSequent.box X + Δ) := h
    _ = NestedSequent.box X + (Δ₂ + Δ) := by ac_rfl

private theorem split_one_box_rightAbove {M X Ξ Δ : NestedSequent Atm}
    (h : NestedSequent.box X + Δ = Ξ + NestedSequent.box M) :
    (M = X ∧ Δ = Ξ) ∨
    (∃ Δ' : NestedSequent Atm, Δ = NestedSequent.box M + Δ' ∧ Ξ = NestedSequent.box X + Δ') := by
  have hm : M ∈ ({X} + Δ.boxes : Multiset (NestedSequent Atm)) := by
    have hb := congrArg NestedSequent.boxes h
    simp only [NestedSequent.boxes_add, NestedSequent.boxes_box] at hb
    have h0 : M ∈ Ξ.boxes + {M} := by simp
    rwa [← hb] at h0
  rcases Multiset.mem_add.mp hm with hX | hΔ
  · rw [Multiset.mem_singleton] at hX
    left
    refine ⟨hX, ?_⟩
    apply NestedSequent.add_left_cancel (Δ := NestedSequent.box M)
    calc
      NestedSequent.box M + Δ = NestedSequent.box X + Δ := by rw [hX]
      _ = Ξ + NestedSequent.box M := h
      _ = NestedSequent.box M + Ξ := by ac_rfl
  · right
    obtain ⟨Δ', hΔ'⟩ := NestedSequent.mem_boxes_iff.mp hΔ
    refine ⟨Δ', hΔ', ?_⟩
    apply NestedSequent.add_right_cancel (Δ := NestedSequent.box M)
    calc
      Ξ + NestedSequent.box M = NestedSequent.box X + Δ := h.symm
      _ = NestedSequent.box X + (NestedSequent.box M + Δ') := by rw [hΔ']
      _ = (NestedSequent.box X + Δ') + NestedSequent.box M := by ac_rfl

/-- Iterated empty-side chain `[0, ..., 0]` of length `k` applied to `box Δ` equals
`(emptyChain (k + 1)).fill Δ`. -/
theorem fill_chain_replicate_zero_box :
    ∀ (k : ℕ) (Δ : NestedSequent Atm),
      (Context.chain (List.replicate k (0 : NestedSequent Atm))).fill (NestedSequent.box Δ) =
        (Context.emptyChain (k + 1)).fill Δ
  | 0, Δ => by simp [Context.fill_emptyChain_succ, Context.fill_emptyChain_zero]
  | k + 1, Δ => by
      simp only [List.replicate_succ, Context.fill_chain_cons, zero_add,
        fill_chain_replicate_zero_box k Δ, Context.fill_emptyChain_succ]

private theorem sstruc_id_step {Krules : Set ℕ} {b : Option ℕ} (n : ℕ)
    (C_id : Context Atm) (p : Atm) (Δ_id : NestedSequent Atm)
    (C : Context Atm) (X Δ : NestedSequent Atm)
    (hΓ : C_id.fill (NestedSequent.singleton (.var p) +
      NestedSequent.singleton (.negVar p) + Δ_id) =
      C.fill (NestedSequent.box X + Δ)) :
    ∃ d' : Deriv Krules ∅ b (C.fill ((Context.emptyChain n).fill X + Δ)),
      d'.cutRank ≤ 0 := by
  let P := NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p)
  have hP : P.boxes = 0 := by simp [P]
  rcases Context.overlap C_id C (P + Δ_id) (NestedSequent.box X + Δ) hΓ with
    ⟨C₀, Δ₁, Δ₂, _, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, _, hC₂⟩ |
    ⟨B_ctx, _, hB₂⟩
  · obtain ⟨Γ_rest, _, hrest⟩ := split_box_free_one_box hP hnode
    have hconcl : C.fill ((Context.emptyChain n).fill X + Δ) =
        (C₀.addInner (Γ_rest + (Context.emptyChain n).fill X)).fill (P + 0) := by
      simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
      calc
        Δ₂ + ((Context.emptyChain n).fill X + Δ) =
            (Δ₂ + Δ) + (Context.emptyChain n).fill X := by ac_rfl
        _ = (Γ_rest + P) + (Context.emptyChain n).fill X := by rw [← hrest]
        _ = Γ_rest + (Context.emptyChain n).fill X + P := by ac_rfl
    exact ⟨castDeriv hconcl (.id (C₀.addInner (Γ_rest + (Context.emptyChain n).fill X)) p 0),
      by simp⟩
  · have hm := mem_boxes_of_eq_box_add_s hP hX₁
    obtain ⟨Δ_id', hΔ_id'⟩ := NestedSequent.mem_boxes_iff.mp hm
    have hΞ : Ξ = P + Δ_id' := cancel_box_left_s hX₁ hΔ_id'
    have hconcl : C.fill ((Context.emptyChain n).fill X + Δ) = C_id.fill
        (P + (Δ_id' + NestedSequent.box (C_in.fill ((Context.emptyChain n).fill X + Δ)))) := by
      rw [hC₂, hC₁, hΞ]; congr 1; ac_rfl
    exact ⟨castDeriv hconcl (.id C_id p
      (Δ_id' + NestedSequent.box (C_in.fill ((Context.emptyChain n).fill X + Δ)))), by simp⟩
  · rcases split_one_box_rightAbove hX₂ with ⟨hM, _⟩ | ⟨Δ', hΔ', _⟩
    · let C_new := C_out.compose (.addOuter (Δ_o + Δ) ((Context.emptyChain n).compose C_in))
      have hconcl : C.fill ((Context.emptyChain n).fill X + Δ) = C_new.fill (P + Δ_id) := by
        simp only [C_new, hC₂, ← hM, Context.fill_compose, Context.fill_addOuter]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl (.id C_new p Δ_id), by simp⟩
    · let C_new := C_out.compose
        (.addOuter (Δ_o + Δ' + (Context.emptyChain n).fill X) (Context.box 0 C_in))
      have hconcl : C.fill ((Context.emptyChain n).fill X + Δ) = C_new.fill (P + Δ_id) := by
        simp only [C_new, hC₂, hΔ', Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl (.id C_new p Δ_id), by simp⟩
  · have hconcl : C.fill ((Context.emptyChain n).fill X + Δ) =
        (B_ctx.leftContext ((Context.emptyChain n).fill X + Δ)).fill (P + Δ_id) := by
      rw [hB₂, BiContext.fill_leftContext]
    exact ⟨castDeriv hconcl (.id (B_ctx.leftContext ((Context.emptyChain n).fill X + Δ)) p Δ_id),
      by simp⟩

private theorem sstruc_boxfree_two_step {Krules : Set ℕ} {b : Option ℕ} (n : ℕ)
    (P K₁ K₂ : NestedSequent Atm) (hP : P.boxes = 0)
    (C_r : Context Atm) (Δ_r : NestedSequent Atm)
    {r₁ r₂ r_out : ℕ}
    (ih₁ : ∀ (C' : Context Atm) (Y Δ' : NestedSequent Atm),
      C_r.fill (K₁ + Δ_r) = C'.fill (NestedSequent.box Y + Δ') →
      ∃ d' : Deriv Krules ∅ b (C'.fill ((Context.emptyChain n).fill Y + Δ')),
        d'.cutRank ≤ r₁)
    (ih₂ : ∀ (C' : Context Atm) (Y Δ' : NestedSequent Atm),
      C_r.fill (K₂ + Δ_r) = C'.fill (NestedSequent.box Y + Δ') →
      ∃ d' : Deriv Krules ∅ b (C'.fill ((Context.emptyChain n).fill Y + Δ')),
        d'.cutRank ≤ r₂)
    (mk : ∀ (C_new : Context Atm) (Δ_new : NestedSequent Atm),
      Deriv Krules ∅ b (C_new.fill (K₁ + Δ_new)) →
      Deriv Krules ∅ b (C_new.fill (K₂ + Δ_new)) →
      Deriv Krules ∅ b (C_new.fill (P + Δ_new)))
    (hmk_r : ∀ C_new Δ_new d₁ d₂,
      d₁.cutRank ≤ r₁ → d₂.cutRank ≤ r₂ → (mk C_new Δ_new d₁ d₂).cutRank ≤ r_out)
    (C : Context Atm) (X Δ : NestedSequent Atm)
    (hΓ : C_r.fill (P + Δ_r) = C.fill (NestedSequent.box X + Δ)) :
    ∃ d' : Deriv Krules ∅ b (C.fill ((Context.emptyChain n).fill X + Δ)),
      d'.cutRank ≤ r_out := by
  have hwrap : ∀ (C_new : Context Atm) (Δ_new : NestedSequent Atm)
      {S₁ S₂ : NestedSequent Atm}
      (d₁' : Deriv Krules ∅ b S₁) (d₂' : Deriv Krules ∅ b S₂)
      (hr₁ : d₁'.cutRank ≤ r₁) (hr₂ : d₂'.cutRank ≤ r₂)
      (hp₁ : S₁ = C_new.fill (K₁ + Δ_new)) (hp₂ : S₂ = C_new.fill (K₂ + Δ_new))
      (hconcl : C.fill ((Context.emptyChain n).fill X + Δ) = C_new.fill (P + Δ_new)),
      ∃ d' : Deriv Krules ∅ b (C.fill ((Context.emptyChain n).fill X + Δ)),
        d'.cutRank ≤ r_out := by
    intro C_new Δ_new _ _ d₁' d₂' hr₁ hr₂ hp₁ hp₂ hconcl
    refine ⟨castDeriv hconcl
      (mk C_new Δ_new (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')), ?_⟩
    have h2 := hmk_r C_new Δ_new (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')
      (by simpa using hr₁) (by simpa using hr₂)
    simpa using h2
  rcases Context.overlap C_r C (P + Δ_r) (NestedSequent.box X + Δ) hΓ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B_ctx, hB₁, hB₂⟩
  · obtain ⟨Γ_rest, hboxes, hrest⟩ := split_box_free_one_box hP hnode
    have hprem : ∀ K, C_r.fill (K + Δ_r) = (C₀.addInner Γ_rest).fill
        (NestedSequent.box X + K) := by
      intro K; rw [hC₁, Context.fill_addInner]; congr 1
      calc
        Δ₁ + (K + Δ_r) = (Δ₁ + Δ_r) + K := by ac_rfl
        _ = (NestedSequent.box X + Γ_rest) + K := by rw [hboxes]
        _ = Γ_rest + (NestedSequent.box X + K) := by ac_rfl
    obtain ⟨d₁', hr₁⟩ := ih₁ (C₀.addInner Γ_rest) X K₁ (hprem K₁)
    obtain ⟨d₂', hr₂⟩ := ih₂ (C₀.addInner Γ_rest) X K₂ (hprem K₂)
    refine hwrap (C₀.addInner (Γ_rest + (Context.emptyChain n).fill X)) 0
      d₁' d₂' hr₁ hr₂ ?_ ?_ ?_
    · simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
    · simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
    · simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
      calc
        Δ₂ + ((Context.emptyChain n).fill X + Δ) =
            (Δ₂ + Δ) + (Context.emptyChain n).fill X := by ac_rfl
        _ = (Γ_rest + P) + (Context.emptyChain n).fill X := by rw [← hrest]
        _ = Γ_rest + (Context.emptyChain n).fill X + P := by ac_rfl
  · have hm := mem_boxes_of_eq_box_add_s hP hX₁
    obtain ⟨Δ_r', hΔ_r'⟩ := NestedSequent.mem_boxes_iff.mp hm
    have hΞ : Ξ = P + Δ_r' := cancel_box_left_s hX₁ hΔ_r'
    let C_pre := fun K ↦ C_out.compose (.addOuter (Δ_o + Δ_r' + K) (Context.box 0 C_in))
    have hprem : ∀ K, C_r.fill (K + Δ_r) = (C_pre K).fill (NestedSequent.box X + Δ) := by
      intro K
      simp only [C_pre, hC₁, hΔ_r', Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    obtain ⟨d₁', hr₁⟩ := ih₁ (C_pre K₁) X Δ (hprem K₁)
    obtain ⟨d₂', hr₂⟩ := ih₂ (C_pre K₂) X Δ (hprem K₂)
    let C_new := C_out.addInner
      (Δ_o + Δ_r' + NestedSequent.box (C_in.fill ((Context.emptyChain n).fill X + Δ)))
    refine hwrap C_new 0 d₁' d₂' hr₁ hr₂ ?_ ?_ ?_
    · simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
    · simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
    · simp only [C_new, hC₂, hΞ, Context.fill_addInner, add_zero]; congr 1; ac_rfl
  · rcases split_one_box_rightAbove hX₂ with ⟨hM, hΔ_Ξ⟩ | ⟨Δ', hΔ', hΞ⟩
    · have hprem : ∀ K, C_r.fill (K + Δ_r) = (C_out.addInner Δ_o).fill
          (NestedSequent.box (C_in.fill (K + Δ_r)) + Δ) := by
        intro K; simp only [hC₁, hΔ_Ξ, Context.fill_addInner]; congr 1; ac_rfl
      obtain ⟨d₁', hr₁⟩ := ih₁ (C_out.addInner Δ_o) _ Δ (hprem K₁)
      obtain ⟨d₂', hr₂⟩ := ih₂ (C_out.addInner Δ_o) _ Δ (hprem K₂)
      let C_new := C_out.compose (.addOuter (Δ_o + Δ) ((Context.emptyChain n).compose C_in))
      refine hwrap C_new Δ_r d₁' d₂' hr₁ hr₂ ?_ ?_ ?_
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter]
        congr 1; ac_rfl
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter]
        congr 1; ac_rfl
      · simp only [C_new, hC₂, ← hM, Context.fill_compose, Context.fill_addOuter]; congr 1; ac_rfl
    · have hprem : ∀ K, C_r.fill (K + Δ_r) = (C_out.addInner Δ_o).fill
          (NestedSequent.box X + (Δ' + NestedSequent.box (C_in.fill (K + Δ_r)))) := by
        intro K; simp only [hC₁, hΞ, Context.fill_addInner]; congr 1; ac_rfl
      obtain ⟨d₁', hr₁⟩ := ih₁ (C_out.addInner Δ_o) X _ (hprem K₁)
      obtain ⟨d₂', hr₂⟩ := ih₂ (C_out.addInner Δ_o) X _ (hprem K₂)
      let C_new := C_out.compose
        (.addOuter (Δ_o + Δ' + (Context.emptyChain n).fill X) (Context.box 0 C_in))
      refine hwrap C_new Δ_r d₁' d₂' hr₁ hr₂ ?_ ?_ ?_
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      · simp only [C_new, hC₂, hΔ', Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
  · have hprem : ∀ K, C_r.fill (K + Δ_r) = (B_ctx.rightContext (K + Δ_r)).fill
        (NestedSequent.box X + Δ) := by
      intro K; rw [hB₁, BiContext.fill_rightContext]
    obtain ⟨d₁', hr₁⟩ := ih₁ (B_ctx.rightContext (K₁ + Δ_r)) X Δ (hprem K₁)
    obtain ⟨d₂', hr₂⟩ := ih₂ (B_ctx.rightContext (K₂ + Δ_r)) X Δ (hprem K₂)
    refine hwrap (B_ctx.leftContext ((Context.emptyChain n).fill X + Δ)) Δ_r
      d₁' d₂' hr₁ hr₂ ?_ ?_ ?_
    · rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
    · rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
    · rw [hB₂, BiContext.fill_leftContext]

private theorem sstruc_chain_dia_step {Krules : Set ℕ} {b : Option ℕ} {n m k_off : ℕ}
    (hn_pos : 1 ≤ n)
    (hm_closed : ∀ {l : ℕ}, l + k_off = m → l + (n - 1) + 1 ∈ Krules)
    (A : Formula Atm) (C_r : Context Atm) (Δs : List (NestedSequent Atm))
    (Δ_last Ξ_r : NestedSequent Atm) (hlen : Δs.length + k_off = m)
    {r_ih : ℕ}
    (d_orig : Deriv Krules ∅ b (C_r.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r)))
    (hd_orig_r : d_orig.cutRank ≤ r_ih)
    (ih : ∀ (C' : Context Atm) (Y Δ' : NestedSequent Atm),
      C_r.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r) =
        C'.fill (NestedSequent.box Y + Δ') →
      ∃ d' : Deriv Krules ∅ b (C'.fill ((Context.emptyChain n).fill Y + Δ')),
        d'.cutRank ≤ r_ih)
    (mk : ∀ (C_new : Context Atm) (Δs_new : List (NestedSequent Atm))
      (Δ_last_new Ξ_new : NestedSequent Atm),
      Δs_new.length + k_off = m →
      Deriv Krules ∅ b (C_new.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs_new).fill
          (NestedSequent.box (NestedSequent.singleton A + Δ_last_new)) + Ξ_new)) →
      Deriv Krules ∅ b (C_new.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs_new).fill (NestedSequent.box Δ_last_new) + Ξ_new)))
    (hmk_r : ∀ C_new Δs_new Δ_last_new Ξ_new hlen' d_new,
      (mk C_new Δs_new Δ_last_new Ξ_new hlen' d_new).cutRank ≤ d_new.cutRank)
    (C : Context Atm) (X Δ : NestedSequent Atm)
    (hΓ : C_r.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) =
      C.fill (NestedSequent.box X + Δ)) :
    ∃ d' : Deriv Krules ∅ b (C.fill ((Context.emptyChain n).fill X + Δ)),
      d'.cutRank ≤ r_ih := by
  obtain ⟨k_n, rfl⟩ : ∃ k_n, n = k_n + 1 := ⟨n - 1, by omega⟩
  let B_chain := (Context.chain Δs).fill (NestedSequent.box Δ_last)
  obtain ⟨M_chain, hM_chain⟩ := chain_box_eq Δs Δ_last
  have hB_M : B_chain = NestedSequent.box M_chain := hM_chain
  have hwrap : ∀ (C_new : Context Atm) (Δs_new : List (NestedSequent Atm))
      (Δ_last_new Ξ_new : NestedSequent Atm) (hlen' : Δs_new.length + k_off = m)
      {S_prem : NestedSequent Atm} (d₁' : Deriv Krules ∅ b S_prem) (hr₁ : d₁'.cutRank ≤ r_ih)
      (hp : S_prem = C_new.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs_new).fill
          (NestedSequent.box (NestedSequent.singleton A + Δ_last_new)) + Ξ_new))
      (hconcl : C.fill ((Context.emptyChain (k_n + 1)).fill X + Δ) =
        C_new.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs_new).fill (NestedSequent.box Δ_last_new) + Ξ_new)),
      ∃ d' : Deriv Krules ∅ b (C.fill ((Context.emptyChain (k_n + 1)).fill X + Δ)),
        d'.cutRank ≤ r_ih := by
    intro C_new Δs_new Δ_last_new Ξ_new hlen' _ d₁' hr₁ hp hconcl
    refine ⟨castDeriv hconcl
      (mk C_new Δs_new Δ_last_new Ξ_new hlen' (castDeriv hp.symm d₁')), ?_⟩
    have h2 := hmk_r C_new Δs_new Δ_last_new Ξ_new hlen' (castDeriv hp.symm d₁')
    simp only [cutRank_castDeriv] at h2 ⊢; omega
  rcases Context.overlap C_r C
    (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) (NestedSequent.box X + Δ) hΓ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B_ctx, hB₁, hB₂⟩
  · have hhm : X ∈ ({M_chain} + (Δ₁ + Ξ_r).boxes : Multiset (NestedSequent Atm)) := by
      have hb := congrArg NestedSequent.boxes hnode
      simp only [NestedSequent.boxes_add, NestedSequent.boxes_singleton, zero_add, hB_M,
        NestedSequent.boxes_box] at hb
      have hm : X ∈ Δ₂.boxes + ({X} + Δ.boxes) := by simp
      rw [← hb] at hm
      simp only [NestedSequent.boxes_add, Multiset.mem_add, Multiset.mem_singleton] at hm ⊢
      tauto
    rcases Multiset.mem_add.mp hhm with hM | hS
    · -- Principal Case II / Case III at root of `B_chain`: `X = M_chain`
      rw [Multiset.mem_singleton] at hM
      have hrest : Δ₁ + Ξ_r + NestedSequent.singleton (.dia A) = Δ₂ + Δ := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.box X)
        calc
          NestedSequent.box X + (Δ₁ + Ξ_r + NestedSequent.singleton (.dia A)) =
              Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) := by
            rw [hB_M, hM]; ac_rfl
          _ = Δ₂ + (NestedSequent.box X + Δ) := hnode
          _ = NestedSequent.box X + (Δ₂ + Δ) := by ac_rfl
      obtain ⟨M_prem, hM_prem⟩ := chain_box_eq Δs (NestedSequent.singleton A + Δ_last)
      have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r) =
          (C₀.addInner (Δ₁ + Ξ_r + NestedSequent.singleton (.dia A))).fill
            (NestedSequent.box M_prem + 0) := by
        rw [hC₁, Context.fill_addInner, hM_prem, add_zero]; congr 1; ac_rfl
      obtain ⟨d₁', hr₁⟩ := ih (C₀.addInner (Δ₁ + Ξ_r + NestedSequent.singleton (.dia A)))
        M_prem 0 hprem
      let Δs_ext := List.replicate k_n (0 : NestedSequent Atm) ++ Δs
      have hlen_ext : Δs_ext.length + 1 = Δs.length + (k_n + 1 - 1) + 1 := by
        simp [Δs_ext]; omega
      have hmem_ext : Δs.length + (k_n + 1 - 1) + 1 ∈ Krules := hm_closed hlen
      have hchain_prem : (Context.emptyChain (k_n + 1)).fill M_prem =
          (Context.chain Δs_ext).fill
            (NestedSequent.box (NestedSequent.singleton A + Δ_last)) := by
        simp only [Δs_ext, fill_chain_append, hM_prem, fill_chain_replicate_zero_box]
      have hchain_concl : (Context.emptyChain (k_n + 1)).fill X =
          (Context.chain Δs_ext).fill (NestedSequent.box Δ_last) := by
        simp only [Δs_ext, fill_chain_append, hM_chain, fill_chain_replicate_zero_box, hM]
      have hp : (C₀.addInner (Δ₁ + Ξ_r + NestedSequent.singleton (.dia A))).fill
          ((Context.emptyChain (k_n + 1)).fill M_prem + 0) =
          (C₀.addInner (Δ₁ + Ξ_r)).fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs_ext).fill
              (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + 0) := by
        simp only [Context.fill_addInner, hchain_prem, add_zero]; congr 1; ac_rfl
      have hconcl : C.fill ((Context.emptyChain (k_n + 1)).fill X + Δ) =
          (C₀.addInner (Δ₁ + Ξ_r)).fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs_ext).fill (NestedSequent.box Δ_last) + 0) := by
        simp only [hC₂, Context.fill_addInner, hchain_concl, add_zero]; congr 1
        calc
          Δ₂ + ((Context.chain Δs_ext).fill (NestedSequent.box Δ_last) + Δ) =
              (Δ₂ + Δ) + (Context.chain Δs_ext).fill (NestedSequent.box Δ_last) := by ac_rfl
          _ = (Δ₁ + Ξ_r + NestedSequent.singleton (.dia A)) +
              (Context.chain Δs_ext).fill (NestedSequent.box Δ_last) := by rw [← hrest]
          _ = Δ₁ + Ξ_r + (NestedSequent.singleton (.dia A) +
              (Context.chain Δs_ext).fill (NestedSequent.box Δ_last)) := by ac_rfl
      exact ⟨castDeriv hconcl
        (.diak hmem_ext (C₀.addInner (Δ₁ + Ξ_r)) A Δs_ext Δ_last 0 hlen_ext
          (castDeriv hp.symm d₁')), by simpa using hr₁⟩
    · -- Non-principal same-node: `X ∈ (Δ₁ + Ξ_r).boxes`
      obtain ⟨Γ_s, hΓ_s⟩ := NestedSequent.mem_boxes_iff.mp hS
      have hrest : B_chain + Γ_s + NestedSequent.singleton (.dia A) = Δ₂ + Δ := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.box X)
        calc
          NestedSequent.box X + (B_chain + Γ_s + NestedSequent.singleton (.dia A)) =
              Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) := by
            have h1 : Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) =
                (Δ₁ + Ξ_r) + B_chain + NestedSequent.singleton (.dia A) := by ac_rfl
            rw [h1, hΓ_s]; ac_rfl
          _ = Δ₂ + (NestedSequent.box X + Δ) := hnode
          _ = NestedSequent.box X + (Δ₂ + Δ) := by ac_rfl
      have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r) =
          (C₀.addInner (Γ_s + NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton A + Δ_last)))).fill
            (NestedSequent.box X + 0) := by
        rw [hC₁, Context.fill_addInner, add_zero]; congr 1
        calc
          Δ₁ + (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r) =
              (Δ₁ + Ξ_r) + NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton A + Δ_last)) := by ac_rfl
          _ = (NestedSequent.box X + Γ_s) + NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton A + Δ_last)) := by rw [hΓ_s]
          _ = Γ_s + NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton A + Δ_last)) +
              NestedSequent.box X := by ac_rfl
      obtain ⟨d₁', hr₁⟩ := ih _ X 0 hprem
      refine hwrap (C₀.addInner (Γ_s + (Context.emptyChain (k_n + 1)).fill X)) Δs Δ_last 0 hlen
        d₁' hr₁ ?_ ?_
      · simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
      · simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
        calc
          Δ₂ + ((Context.emptyChain (k_n + 1)).fill X + Δ) =
              (Δ₂ + Δ) + (Context.emptyChain (k_n + 1)).fill X := by ac_rfl
          _ = (B_chain + Γ_s + NestedSequent.singleton (.dia A)) +
              (Context.emptyChain (k_n + 1)).fill X := by rw [← hrest]
          _ = Γ_s + (Context.emptyChain (k_n + 1)).fill X + (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill (NestedSequent.box Δ_last)) := by
            dsimp only [B_chain]; ac_rfl
  · -- `leftAbove`: hole of `C` is deeper inside a box of `C_r`
    have hX₁' : NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
        Ξ + NestedSequent.box (C_in.fill (NestedSequent.box X + Δ)) := by
      calc
        NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
            NestedSequent.singleton (.dia A) + B_chain + Ξ_r := by ac_rfl
        _ = Ξ + NestedSequent.box (C_in.fill (NestedSequent.box X + Δ)) := hX₁
    have hdia_mem : Formula.dia A ∈ Ξ.formulas := by
      have hf := congrArg NestedSequent.formulas hX₁'
      simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton,
        NestedSequent.formulas_box, add_zero] at hf
      have hm : Formula.dia A ∈ ({Formula.dia A} + (B_chain.formulas + Ξ_r.formulas) :
          Multiset (Formula Atm)) := by simp
      rwa [hf] at hm
    obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp hdia_mem
    have hrest : B_chain + Ξ_r = Ξ' +
        NestedSequent.box (C_in.fill (NestedSequent.box X + Δ)) := by
      apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.dia A))
      calc
        NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
            Ξ + NestedSequent.box (C_in.fill (NestedSequent.box X + Δ)) := hX₁'
        _ = NestedSequent.singleton (.dia A) +
            (Ξ' + NestedSequent.box (C_in.fill (NestedSequent.box X + Δ))) := by rw [hΞ']; ac_rfl
    have hm : C_in.fill (NestedSequent.box X + Δ) ∈
        ({M_chain} + Ξ_r.boxes : Multiset (NestedSequent Atm)) := by
      have hb := congrArg NestedSequent.boxes hrest
      simp only [NestedSequent.boxes_add, hB_M, NestedSequent.boxes_box] at hb
      have hmem : C_in.fill (NestedSequent.box X + Δ) ∈
          Ξ'.boxes + {C_in.fill (NestedSequent.box X + Δ)} := by simp
      rwa [← hb] at hmem
    rcases Multiset.mem_add.mp hm with hbox | hΞr
    · rw [Multiset.mem_singleton] at hbox
      have hB_eq : B_chain = (Context.box 0 C_in).fill (NestedSequent.box X + Δ) := by
        simp only [Context.fill_box, zero_add]; rw [hB_M, hbox]
      have hΞr' : Ξ_r = Ξ' := by
        apply NestedSequent.add_left_cancel (Δ := B_chain)
        calc
          B_chain + Ξ_r = Ξ' + NestedSequent.box (C_in.fill (NestedSequent.box X + Δ)) := hrest
          _ = B_chain + Ξ' := by rw [hB_M, hbox]; ac_rfl
      rcases chain_box_shift A Δs Δ_last (Context.box 0 C_in)
        (NestedSequent.box X + Δ) ((Context.emptyChain (k_n + 1)).fill X + Δ) hB_eq with
        ⟨hroot, _⟩ |
        ⟨Δ_out, h_out⟩ |
        ⟨Δs', Δ_last', C_pre_sub, hlen', hpreX, hpreY, hinY⟩ |
        ⟨Δs_pre, Δ_mid, Δs_t, Γ₁_i, X'_i, hΔs_eq, hΔ_mid, hX_i, hinY⟩
      · cases hroot
      · have h_out' : NestedSequent.box
            (C_in.fill ((Context.emptyChain (k_n + 1)).fill X + Δ)) + 0 =
            NestedSequent.box M_chain + Δ_out := by
          simpa [B_chain, hM_chain] using h_out
        rcases NestedSequent.box_add_eq_box_add h_out' with ⟨hsub, hΔout0⟩ | ⟨_, h0, _⟩
        · subst hΔout0
          have hconcl : C.fill ((Context.emptyChain (k_n + 1)).fill X + Δ) = C_r.fill
              (NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) := by
            rw [hC₁, hC₂, hΞ', hΞr', hM_chain, hsub]; congr 1; ac_rfl
          exact ⟨castDeriv hconcl d_orig, by simp only [cutRank_castDeriv]; exact hd_orig_r⟩
        · exfalso
          exact NestedSequent.box_ne_zero _ (NestedSequent.add_eq_zero_iff.mp h0.symm).1
      · let C_pre := C_out.compose
          (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia A)) C_pre_sub)
        have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r) =
            C_pre.fill (NestedSequent.box X + Δ) := by
          simp only [C_pre, hC₁, hΞr', hpreX, Context.fill_compose, Context.fill_addOuter]
          congr 1; ac_rfl
        obtain ⟨d₁', hr₁⟩ := ih C_pre X Δ hprem
        refine hwrap (C_out.addInner (Δ_o + Ξ')) Δs' Δ_last' 0 (by omega) d₁' hr₁ ?_ ?_
        · simp only [C_pre, hpreY, Context.fill_compose, Context.fill_addOuter,
            Context.fill_addInner, add_zero]; congr 1; ac_rfl
        · have hinY' : NestedSequent.box
              (C_in.fill ((Context.emptyChain (k_n + 1)).fill X + Δ)) =
              (Context.chain Δs').fill (NestedSequent.box Δ_last') := by simpa using hinY
          simp only [hC₂, hΞ', hinY', Context.fill_addInner, add_zero]; congr 1; ac_rfl
      · -- Swallow inside chain: `box X + Δ = X'_i + box M_t`
        obtain ⟨M_t, hM_t⟩ := chain_box_eq Δs_t Δ_last
        obtain ⟨M_tp, hM_tp⟩ := chain_box_eq Δs_t (NestedSequent.singleton A + Δ_last)
        have hX_i' : NestedSequent.box X + Δ = X'_i + NestedSequent.box M_t := by
          simpa [hM_t] using hX_i
        have hinY' : NestedSequent.box
            (C_in.fill ((Context.emptyChain (k_n + 1)).fill X + Δ)) =
            (Context.chain Δs_pre).fill
              (NestedSequent.box (Γ₁_i + ((Context.emptyChain (k_n + 1)).fill X + Δ))) := by
          simpa using hinY
        rcases split_one_box_rightAbove hX_i' with ⟨hM_eq, hΔ_eq⟩ | ⟨Δ', hΔ', hX'_eq⟩
        · -- Case III internal chain expansion (`main.tex:665-700`): `M_t = X` and `Δ = X'_i`,
          -- expanding the chain length by `n - 1` (`m + n - 1 ∈ \hat{X}`)!
          let C_pre := C_out.compose
            (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia A))
              ((Context.chain Δs_pre).compose (Context.box 0 (.hole (Γ₁_i + X'_i)))))
          have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r) =
              C_pre.fill (NestedSequent.box M_tp + 0) := by
            simp only [C_pre, hC₁, hΞr', hΔs_eq, hΔ_mid, fill_chain_append,
              Context.fill_chain_cons, Context.fill_compose, Context.fill_addOuter,
              Context.fill_box, Context.fill_hole, hM_tp, zero_add, add_zero]
            congr 1; ac_rfl
          obtain ⟨d₁', hr₁⟩ := ih C_pre M_tp 0 hprem
          let Δs_ext := Δs_pre ++ ((Γ₁_i + X'_i) ::
            (List.replicate k_n (0 : NestedSequent Atm) ++ Δs_t))
          have hlen_ext : Δs_ext.length + 1 = Δs.length + (k_n + 1 - 1) + 1 := by
            rw [hΔs_eq]; simp [Δs_ext]; omega
          have hmem_ext : Δs.length + (k_n + 1 - 1) + 1 ∈ Krules := hm_closed hlen
          have hchain_prem : (Context.emptyChain (k_n + 1)).fill M_tp =
              (Context.chain (List.replicate k_n (0 : NestedSequent Atm) ++ Δs_t)).fill
                (NestedSequent.box (NestedSequent.singleton A + Δ_last)) := by
            simp only [fill_chain_append, hM_tp, fill_chain_replicate_zero_box]
          have hchain_concl : (Context.emptyChain (k_n + 1)).fill X =
              (Context.chain (List.replicate k_n (0 : NestedSequent Atm) ++ Δs_t)).fill
                (NestedSequent.box Δ_last) := by
            simp only [fill_chain_append, hM_t, fill_chain_replicate_zero_box, hM_eq]
          let C_new := C_out.addInner (Δ_o + Ξ')
          have hp : C_pre.fill ((Context.emptyChain (k_n + 1)).fill M_tp + 0) =
              C_new.fill (NestedSequent.singleton (.dia A) +
                (Context.chain Δs_ext).fill
                  (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + 0) := by
            simp only [C_pre, C_new, Δs_ext, hchain_prem, fill_chain_append,
              Context.fill_chain_cons, Context.fill_compose, Context.fill_addOuter,
              Context.fill_box, Context.fill_hole, Context.fill_addInner, zero_add, add_zero]
            congr 1; ac_rfl
          have hconcl : C.fill ((Context.emptyChain (k_n + 1)).fill X + Δ) =
              C_new.fill (NestedSequent.singleton (.dia A) +
                (Context.chain Δs_ext).fill (NestedSequent.box Δ_last) + 0) := by
            simp only [C_new, Δs_ext, hC₂, hΞ', fill_chain_append, Context.fill_chain_cons,
              Context.fill_addInner, add_zero]
            rw [hinY', hΔ_eq, hchain_concl, fill_chain_append]; congr 1; ac_rfl
          exact ⟨castDeriv hconcl
            (.diak hmem_ext C_new A Δs_ext Δ_last 0 hlen_ext (castDeriv hp.symm d₁')),
            by simpa using hr₁⟩
        · -- `box X` is a side box inside `Δ_mid` disjoint from the active chain tail `box M_t`
          let C_pre := C_out.compose
            (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia A))
              ((Context.chain Δs_pre).compose (Context.box 0 (.hole Γ₁_i))))
          let Δ_prem := Δ' + (Context.chain Δs_t).fill
            (NestedSequent.box (NestedSequent.singleton A + Δ_last))
          have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r) =
              C_pre.fill (NestedSequent.box X + Δ_prem) := by
            simp only [C_pre, Δ_prem, hC₁, hΞr', hΔs_eq, hΔ_mid, hX'_eq, fill_chain_append,
              Context.fill_chain_cons, Context.fill_compose, Context.fill_addOuter,
              Context.fill_box, Context.fill_hole, zero_add]; congr 1; ac_rfl
          obtain ⟨d₁', hr₁⟩ := ih C_pre X Δ_prem hprem
          let Δs_new := Δs_pre ++ ((Γ₁_i + Δ' + (Context.emptyChain (k_n + 1)).fill X) :: Δs_t)
          refine hwrap (C_out.addInner (Δ_o + Ξ')) Δs_new Δ_last 0
            (by rw [← hlen, hΔs_eq]; simp [Δs_new]) d₁' hr₁ ?_ ?_
          · simp only [C_pre, Δs_new, Δ_prem, fill_chain_append, Context.fill_chain_cons,
              Context.fill_compose, Context.fill_addOuter, Context.fill_box, Context.fill_hole,
              Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
          · simp only [Δs_new, hC₂, hΞ', fill_chain_append, Context.fill_chain_cons,
              Context.fill_addInner, add_zero]
            rw [hinY', hΔ', ← hM_t]; congr 1; ac_rfl
    · obtain ⟨Ξ_r', hΞ_r'⟩ := NestedSequent.mem_boxes_iff.mp hΞr
      have hΞ'_eq : Ξ' = B_chain + Ξ_r' := cancel_box_left_s hrest hΞ_r'
      let C_pre := C_out.compose
        (.addOuter (Δ_o + Ξ_r' + NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton A + Δ_last)))
          (Context.box 0 C_in))
      have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r) =
          C_pre.fill (NestedSequent.box X + Δ) := by
        simp only [C_pre, hC₁, hΞ_r', Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      obtain ⟨d₁', hr₁⟩ := ih C_pre X Δ hprem
      let C_new := C_out.addInner
        (Δ_o + Ξ_r' + NestedSequent.box (C_in.fill ((Context.emptyChain (k_n + 1)).fill X + Δ)))
      refine hwrap C_new Δs Δ_last 0 hlen d₁' hr₁ ?_ ?_
      · simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
      · simp only [C_new, hC₂, hΞ', hΞ'_eq, B_chain, Context.fill_addInner, add_zero]
        congr 1; ac_rfl
  · -- `rightAbove`: rule `C_r` acts strictly inside `X` or inside a box of `Δ`
    rcases split_one_box_rightAbove hX₂ with ⟨hM, hΔ_Ξ⟩ | ⟨Δ', hΔ', hΞ⟩
    · have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r) =
          (C_out.addInner Δ_o).fill (NestedSequent.box (C_in.fill
            (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r)) + Δ) := by
        simp only [hC₁, hΔ_Ξ, Context.fill_addInner]; congr 1; ac_rfl
      obtain ⟨d₁', hr₁⟩ := ih (C_out.addInner Δ_o) _ Δ hprem
      let C_new := C_out.compose
        (.addOuter (Δ_o + Δ) ((Context.emptyChain (k_n + 1)).compose C_in))
      refine hwrap C_new Δs Δ_last Ξ_r hlen d₁' hr₁ ?_ ?_
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter]
        congr 1; ac_rfl
      · simp only [C_new, hC₂, ← hM, B_chain, Context.fill_compose, Context.fill_addOuter]
        congr 1; ac_rfl
    · have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r) =
          (C_out.addInner Δ_o).fill (NestedSequent.box X +
            (Δ' + NestedSequent.box (C_in.fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r)))) := by
        simp only [hC₁, hΞ, Context.fill_addInner]; congr 1; ac_rfl
      obtain ⟨d₁', hr₁⟩ := ih (C_out.addInner Δ_o) X _ hprem
      let C_new := C_out.compose
        (.addOuter (Δ_o + Δ' + (Context.emptyChain (k_n + 1)).fill X) (Context.box 0 C_in))
      refine hwrap C_new Δs Δ_last Ξ_r hlen d₁' hr₁ ?_ ?_
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      · simp only [C_new, hC₂, hΔ', B_chain, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
  · -- `disjoint`: `C_r` and `C` lie in parallel subtrees
    have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r) =
        (B_ctx.rightContext (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ_r)).fill
          (NestedSequent.box X + Δ) := by
      rw [hB₁, BiContext.fill_rightContext]
    obtain ⟨d₁', hr₁⟩ := ih _ X Δ hprem
    refine hwrap (B_ctx.leftContext ((Context.emptyChain (k_n + 1)).fill X + Δ))
      Δs Δ_last Ξ_r hlen d₁' hr₁ ?_ ?_
    · rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
    · rw [hB₂, BiContext.fill_leftContext]

/-- Cut-rank-preserving admissibility of the simplified depth-`n` structural rule `\boxtimes'_{k n}`
(`main.tex:549-701`): for any `n ∈ completion X` (with `X ⊆ { k | k > 1 }`), from a derivation of
`C { [Δ] }` in `nK + ◇_{k \hat{X}} + cut` (bounded by `b`), one obtains a derivation of
`C { (emptyChain n).fill Δ }` with at most the same cut-rank. -/
theorem small_struc_admissible {X : Set ℕ} (hX : ∀ k ∈ X, 1 < k) {b : Option ℕ}
    {n : ℕ} (hn : n ∈ completion X) :
    ∀ (h : ℕ) {Γ : NestedSequent Atm} (d : Deriv (completion X) ∅ b Γ),
      d.height ≤ h →
      ∀ (C : Context Atm) (Δ_in Δ_side : NestedSequent Atm),
        Γ = C.fill (NestedSequent.box Δ_in + Δ_side) →
        ∃ d' : Deriv (completion X) ∅ b
          (C.fill ((Context.emptyChain n).fill Δ_in + Δ_side)),
          d'.cutRank ≤ d.cutRank
  | 0, _, .id C_id p Δ_id, _, C, Δ_in, Δ_side, hΓ =>
      sstruc_id_step n C_id p Δ_id C Δ_in Δ_side hΓ
  | 0, _, .or _ _ _ _ _, hd, _, _, _, _ => by simp at hd
  | 0, _, .and _ _ _ _ _ _, hd, _, _, _, _ => by simp at hd
  | 0, _, .box _ _ _ _, hd, _, _, _, _ => by simp at hd
  | 0, _, .dia _ _ _ _ _, hd, _, _, _, _ => by simp at hd
  | 0, _, .diak _ _ _ _ _ _ _ _, hd, _, _, _, _ => by simp at hd
  | 0, _, .dia4 hn4 _ _ _ _ _ _ _, _, _, _, _, _ => absurd hn4 (Set.notMem_empty _)
  | 0, _, .cut _ _ _ _ _ _, hd, _, _, _, _ => by simp at hd
  | h + 1, _, .id C_id p Δ_id, _, C, Δ_in, Δ_side, hΓ =>
      sstruc_id_step n C_id p Δ_id C Δ_in Δ_side hΓ
  | h + 1, _, .or C_r A B Δ_r d₁, hd, C, Δ_in, Δ_side, hΓ => by
      simp only [Deriv.height_or] at hd
      have ih : ∀ (C' : Context Atm) (Y Δ' : NestedSequent Atm),
          C_r.fill (NestedSequent.singleton A + NestedSequent.singleton B + Δ_r) =
          C'.fill (NestedSequent.box Y + Δ') →
          ∃ d' : Deriv (completion X) ∅ b (C'.fill ((Context.emptyChain n).fill Y + Δ')),
            d'.cutRank ≤ d₁.cutRank :=
        fun C' Y Δ' h' ↦ small_struc_admissible hX hn h d₁ (by omega) C' Y Δ' h'
      rcases sstruc_boxfree_two_step n (NestedSequent.singleton (.or A B))
          (NestedSequent.singleton A + NestedSequent.singleton B)
          (NestedSequent.singleton A + NestedSequent.singleton B) (by simp) C_r Δ_r
          (r₁ := d₁.cutRank) (r₂ := d₁.cutRank) (r_out := d₁.cutRank)
          ih ih (fun C_new Δ_new d_new _ ↦ .or C_new A B Δ_new d_new)
          (fun _ _ _ _ h1 _ ↦ by simpa using h1) C Δ_in Δ_side hΓ with ⟨d', hr⟩
      exact ⟨d', by simpa using hr⟩
  | h + 1, _, .box C_r A Δ_r d₁, hd, C, Δ_in, Δ_side, hΓ => by
      simp only [Deriv.height_box] at hd
      have ih : ∀ (C' : Context Atm) (Y Δ' : NestedSequent Atm),
          C_r.fill (NestedSequent.box (NestedSequent.singleton A) + Δ_r) =
          C'.fill (NestedSequent.box Y + Δ') →
          ∃ d' : Deriv (completion X) ∅ b (C'.fill ((Context.emptyChain n).fill Y + Δ')),
            d'.cutRank ≤ d₁.cutRank :=
        fun C' Y Δ' h' ↦ small_struc_admissible hX hn h d₁ (by omega) C' Y Δ' h'
      rcases sstruc_boxfree_two_step n (NestedSequent.singleton (.box A))
          (NestedSequent.box (NestedSequent.singleton A))
          (NestedSequent.box (NestedSequent.singleton A)) (by simp) C_r Δ_r
          (r₁ := d₁.cutRank) (r₂ := d₁.cutRank) (r_out := d₁.cutRank)
          ih ih (fun C_new Δ_new d_new _ ↦ .box C_new A Δ_new d_new)
          (fun _ _ _ _ h1 _ ↦ by simpa using h1) C Δ_in Δ_side hΓ with ⟨d', hr⟩
      exact ⟨d', by simpa using hr⟩
  | h + 1, _, .and C_r A B Δ_r d₁ d₂, hd, C, Δ_in, Δ_side, hΓ => by
      simp only [Deriv.height_and] at hd
      rcases sstruc_boxfree_two_step n (NestedSequent.singleton (.and A B))
          (NestedSequent.singleton A) (NestedSequent.singleton B) (by simp) C_r Δ_r
          (r₁ := d₁.cutRank) (r₂ := d₂.cutRank) (r_out := max d₁.cutRank d₂.cutRank)
          (fun C' Y Δ' h' ↦ small_struc_admissible hX hn h d₁ (by omega) C' Y Δ' h')
          (fun C' Y Δ' h' ↦ small_struc_admissible hX hn h d₂ (by omega) C' Y Δ' h')
          (fun C_new Δ_new d₁' d₂' ↦ .and C_new A B Δ_new d₁' d₂')
          (fun _ _ _ _ h1 h2 ↦ by simp; omega) C Δ_in Δ_side hΓ with ⟨d', hr⟩
      exact ⟨d', by simpa using hr⟩
  | h + 1, _, .dia C_r A Δ_r Ξ_r d₁, hd, C, Δ_in, Δ_side, hΓ => by
      simp only [Deriv.height_dia] at hd
      have hn1 := gt_one_of_mem_completion hX hn
      have hΓ' : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain ([] : List (NestedSequent Atm))).fill (NestedSequent.box Δ_r) + Ξ_r) =
          C.fill (NestedSequent.box Δ_in + Δ_side) := by simpa using hΓ
      have h_eq_d : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain ([] : List (NestedSequent Atm))).fill (NestedSequent.box Δ_r) + Ξ_r) =
          C_r.fill (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + Ξ_r) := by simp
      rcases sstruc_chain_dia_step (m := 0) (k_off := 0) (by omega)
          (fun {l} hl ↦ by
            have heq : l + (n - 1) + 1 = n := by omega
            rwa [heq])
          A C_r [] Δ_r Ξ_r rfl (castDeriv h_eq_d (.dia C_r A Δ_r Ξ_r d₁)) (by simp)
          (fun C' Y Δ' h' ↦
            small_struc_admissible hX hn h d₁ (by omega) C' Y Δ' (by simpa using h'))
          (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦ by
            have hnil : Δs_new = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hnil
            have h1 : C_new.fill (NestedSequent.singleton (.dia A) +
                (Context.chain ([] : List (NestedSequent Atm))).fill
                  (NestedSequent.box Δ_last_new) + Ξ_new) =
                C_new.fill (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_last_new +
                  Ξ_new) := by simp
            have h2 : C_new.fill (NestedSequent.singleton (.dia A) +
                NestedSequent.box (NestedSequent.singleton A + Δ_last_new) + Ξ_new) =
                C_new.fill (NestedSequent.singleton (.dia A) +
                  (Context.chain ([] : List (NestedSequent Atm))).fill
                    (NestedSequent.box (NestedSequent.singleton A + Δ_last_new)) + Ξ_new) := by simp
            exact castDeriv h1 (.dia C_new A Δ_last_new Ξ_new (castDeriv h2 d_new)))
          (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦ by
            have hnil : Δs_new = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hnil; simp)
          C Δ_in Δ_side hΓ' with ⟨d', hr⟩
      exact ⟨d', by simpa using hr⟩
  | h + 1, _, .diak (n := m) hm C_r A Δs Δ_last Ξ_r hlen d₁, hd, C, Δ_in, Δ_side, hΓ => by
      simp only [Deriv.height_diak] at hd
      have hn1 := gt_one_of_mem_completion hX hn
      have hm1 := gt_one_of_mem_completion hX hm
      rcases sstruc_chain_dia_step (m := m) (k_off := 1) (by omega)
          (fun {l} hl ↦ by
            have heq : l + (n - 1) + 1 = m + n - 1 := by omega
            rw [heq]
            exact prop_completion_closed hX hm hn)
          A C_r Δs Δ_last Ξ_r hlen (.diak hm C_r A Δs Δ_last Ξ_r hlen d₁) (by simp)
          (fun C' Y Δ' h' ↦ small_struc_admissible hX hn h d₁ (by omega) C' Y Δ' h')
          (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦
            .diak hm C_new A Δs_new Δ_last_new Ξ_new hlen' d_new)
          (fun _ _ _ _ _ _ ↦ le_rfl) C Δ_in Δ_side hΓ with ⟨d', hr⟩
      exact ⟨d', by simpa using hr⟩
  | h + 1, _, .dia4 hn4 _ _ _ _ _ _ _, _, _, _, _, _ => absurd hn4 (Set.notMem_empty _)
  | h + 1, _, .cut C_r A Δ_r hbound d₁ d₂, hd, C, Δ_in, Δ_side, hΓ => by
      simp only [Deriv.height_cut] at hd
      have hΓ' : C_r.fill (0 + Δ_r) = C.fill (NestedSequent.box Δ_in + Δ_side) := by
        simpa using hΓ
      rcases sstruc_boxfree_two_step n (0 : NestedSequent Atm)
          (NestedSequent.singleton A) (NestedSequent.singleton A.neg) (by simp) C_r Δ_r
          (r₁ := d₁.cutRank) (r₂ := d₂.cutRank)
          (r_out := max A.degree (max d₁.cutRank d₂.cutRank))
          (fun C' Y Δ' h' ↦ small_struc_admissible hX hn h d₁ (by omega) C' Y Δ' h')
          (fun C' Y Δ' h' ↦ small_struc_admissible hX hn h d₂ (by omega) C' Y Δ' h')
          (fun C_new Δ_new d₁' d₂' ↦
            castDeriv (by simp) (.cut C_new A Δ_new hbound d₁' d₂'))
          (fun _ _ _ _ h1 h2 ↦ by simp; omega) C Δ_in Δ_side hΓ' with ⟨d', hr⟩
      exact ⟨d', by simpa using hr⟩

/-- Pairwise merging of `(emptyChain (Δs.length + 1)).fill Δ` with `(chain Δs).fill (box Δ_last)`
via `wk` and `cont` (`main.tex:702`), deriving `(chain Δs).fill (box (Δ_last + Δ))` while
preserving cut-rank. -/
private theorem merge_emptyChain_with_chain {Krules F4rules : Set ℕ} {b : Option ℕ} :
    ∀ (Δs : List (NestedSequent Atm)) (C : Context Atm)
      (Δ Δ_last Δ_side : NestedSequent Atm)
      (d : Deriv Krules F4rules b
        (C.fill ((Context.emptyChain (Δs.length + 1)).fill Δ +
          (Context.chain Δs).fill (NestedSequent.box Δ_last) + Δ_side))),
      ∃ d' : Deriv Krules F4rules b
        (C.fill ((Context.chain Δs).fill (NestedSequent.box (Δ_last + Δ)) + Δ_side)),
        d'.cutRank ≤ d.cutRank
  | [], C, Δ, Δ_last, Δ_side, d => by
      have hmed : C.fill ((Context.emptyChain 1).fill Δ +
          (Context.chain ([] : List (NestedSequent Atm))).fill (NestedSequent.box Δ_last) +
          Δ_side) =
          C.fill (NestedSequent.box Δ_last + NestedSequent.box Δ + Δ_side) := by
        simp only [Context.fill_emptyChain_succ, Context.fill_emptyChain_zero,
          Context.fill_chain_nil]; congr 1; ac_rfl
      obtain ⟨d', _, hr⟩ := medial_admissible d.height d le_rfl C Δ_last Δ Δ_side hmed
      exact ⟨castDeriv (by simp) d', by simpa using hr⟩
  | Δ₀ :: Δs, C, Δ, Δ_last, Δ_side, d => by
      have hmed : C.fill ((Context.emptyChain ((Δ₀ :: Δs).length + 1)).fill Δ +
          (Context.chain (Δ₀ :: Δs)).fill (NestedSequent.box Δ_last) + Δ_side) =
          C.fill (NestedSequent.box ((Context.emptyChain (Δs.length + 1)).fill Δ) +
            NestedSequent.box (Δ₀ + (Context.chain Δs).fill (NestedSequent.box Δ_last)) +
            Δ_side) := by
        simp only [List.length_cons, Context.fill_emptyChain_succ, Context.fill_chain_cons]
      obtain ⟨d₁, _, hr₁⟩ := medial_admissible d.height d le_rfl C
        ((Context.emptyChain (Δs.length + 1)).fill Δ)
        (Δ₀ + (Context.chain Δs).fill (NestedSequent.box Δ_last)) Δ_side hmed
      let C_in := C.compose (Context.box Δ_side (.hole Δ₀))
      have hin : C.fill (NestedSequent.box
          ((Context.emptyChain (Δs.length + 1)).fill Δ +
            (Δ₀ + (Context.chain Δs).fill (NestedSequent.box Δ_last))) + Δ_side) =
          C_in.fill ((Context.emptyChain (Δs.length + 1)).fill Δ +
            (Context.chain Δs).fill (NestedSequent.box Δ_last) + 0) := by
        simp only [C_in, Context.fill_compose, Context.fill_box, Context.fill_hole, add_zero]
        congr 1; ac_rfl
      obtain ⟨d₂, hr₂⟩ := merge_emptyChain_with_chain Δs C_in Δ Δ_last 0 (castDeriv hin.symm d₁)
      have hconcl : C.fill ((Context.chain (Δ₀ :: Δs)).fill
          (NestedSequent.box (Δ_last + Δ)) + Δ_side) =
          C_in.fill ((Context.chain Δs).fill (NestedSequent.box (Δ_last + Δ)) + 0) := by
        simp only [C_in, Context.fill_chain_cons, Context.fill_compose, Context.fill_box,
          Context.fill_hole, add_zero]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl d₂, by simp only [cutRank_castDeriv] at hr₂ ⊢; omega⟩

/-- **Proposition 4** (`\label{prop:strucadm}`, `main.tex:707-730`):
for any `X ⊆ { k : ℕ | k > 1 }` and `n ∈ \hat{\mathsf{X}}`, the modal structural rule
`\boxtimes_{k n}` (Figure 5, `main.tex:530-541`, with `\Delta_j` repaired to `\Delta_n`) is
cut-rank admissible in `\mathsf{nK} + \Diamond_{k \hat{\mathsf{X}}} + \mathsf{cut}`:
from a derivation of `Γ { [Δ], [Δ₁, [..., [Δ_{n-1}, [Δ_n]] ...]] }`, one obtains a derivation
of `Γ { [Δ₁, [..., [Δ_{n-1}, [Δ_n, Δ]] ...]] }` of at most the same cut-rank. -/
theorem prop_strucadm {X : Set ℕ} (hX : ∀ k ∈ X, 1 < k) {b : Option ℕ}
    {n : ℕ} (hn : n ∈ completion X)
    {C : Context Atm} {Δs : List (NestedSequent Atm)} {Δ_n Δ Δ_side : NestedSequent Atm}
    (hlen : Δs.length + 1 = n)
    (d : Deriv (completion X) ∅ b (C.fill (NestedSequent.box Δ +
      (Context.chain Δs).fill (NestedSequent.box Δ_n) + Δ_side))) :
    ∃ d' : Deriv (completion X) ∅ b
      (C.fill ((Context.chain Δs).fill (NestedSequent.box (Δ_n + Δ)) + Δ_side)),
      d'.cutRank ≤ d.cutRank := by
  have h1 : C.fill (NestedSequent.box Δ +
      (Context.chain Δs).fill (NestedSequent.box Δ_n) + Δ_side) =
      C.fill (NestedSequent.box Δ +
        ((Context.chain Δs).fill (NestedSequent.box Δ_n) + Δ_side)) := by
    congr 1; ac_rfl
  obtain ⟨d₁, hr₁⟩ := small_struc_admissible hX hn d.height d le_rfl C Δ
    ((Context.chain Δs).fill (NestedSequent.box Δ_n) + Δ_side) h1
  have h2 : C.fill ((Context.emptyChain (Δs.length + 1)).fill Δ +
      (Context.chain Δs).fill (NestedSequent.box Δ_n) + Δ_side) =
      C.fill ((Context.emptyChain n).fill Δ +
        ((Context.chain Δs).fill (NestedSequent.box Δ_n) + Δ_side)) := by
    rw [hlen]; congr 1; ac_rfl
  obtain ⟨d₂, hr₂⟩ := merge_emptyChain_with_chain Δs C Δ Δ_n Δ_side (castDeriv h2 d₁)
  exact ⟨d₂, by simp only [cutRank_castDeriv] at hr₂; exact hr₂.trans hr₁⟩

/-- **Proposition 3** (`\label{prop:smallstrucadm}`, `main.tex:545-703`):
for any `X ⊆ { k : ℕ | k > 1 }` and `n ∈ X`, the modal structural rule `\boxtimes_{k n}` is
cut-rank admissible in `\mathsf{nK} + \Diamond_{k \hat{\mathsf{X}}} + \mathsf{cut}`. -/
theorem prop_smallstrucadm {X : Set ℕ} (hX : ∀ k ∈ X, 1 < k) {b : Option ℕ}
    {n : ℕ} (hn : n ∈ X)
    {C : Context Atm} {Δs : List (NestedSequent Atm)} {Δ_n Δ Δ_side : NestedSequent Atm}
    (hlen : Δs.length + 1 = n)
    (d : Deriv (completion X) ∅ b (C.fill (NestedSequent.box Δ +
      (Context.chain Δs).fill (NestedSequent.box Δ_n) + Δ_side))) :
    ∃ d' : Deriv (completion X) ∅ b
      (C.fill ((Context.chain Δs).fill (NestedSequent.box (Δ_n + Δ)) + Δ_side)),
      d'.cutRank ≤ d.cutRank :=
  prop_strucadm hX (subset_completion X hn) hlen d

end StructuralRules

end

end Papers.arxiv_2406_09300
