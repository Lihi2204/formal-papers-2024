module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v1), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.BoundaryIsometries
public import Papers.arxiv_2402_19096.FoldedTransfer

import Mathlib.Tactic.FinCases

/-!
# Disjoint Wire Operators and Folded Layer Factorizations

Develops the multi-wire tensor-reindexing calculus (`kronReindex`), single-wire and two-wire
lifting operators (`lift1`, `lift2`, `liftTail`), wire-fixing predicates (`FixesWire`), disjoint
gate-layer products (`adjGateList`), and layer factorization/contraction bounds for
`foldedLayerV0`, `foldedLayerW0`, `foldedLayerVTau`, and `foldedLayerWTau` in
`arXiv:2402.19096v1` under standard Lean axioms.

## Main declarations
- `kronReindex`, `split1Equiv`, `split2Equiv`, `eq_of_sum_le_of_sum_eq`: reindexed Kronecker
  calculus and coordinate-splitting equivalences.
- `lift1`, `lift2`, `liftTail`, `FixesWire`, `liftTail_fixesWire`: lifted local operators and
  wire-fixing invariance.
- `adjGateList`, `adj_ne`, `foldedLayerV0_eq_list_prod`, `foldedLayerW0_eq_list_prod`,
  `foldedLayerVTau_eq_list_prod`, `foldedLayerWTau_eq_list_prod`: list-product decompositions,
  contraction bounds, and single-gate extractions (`foldedLayerV_extract_aux`,
  `foldedLayerW_extract_aux`).

## Source correspondence
- `arxiv_draft_1.tex` (`arXiv:2402.19096v1`), Sec. 5
  (`sec:discussion`, Eqs. 1332, 1424) and Appendix B (`app:proofBtau`, lines 1626–1699).
-/

public section

namespace Papers.arxiv_2402_19096

open Matrix Complex
open scoped Kronecker

private abbrev M4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
private abbrev M22 :=
  Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ
private abbrev Cfg (κ : Type*) := κ → Fin 2 × Fin 2
private abbrev Wire (κ : Type*) := Cfg κ → ℂ
private abbrev WireMat (κ : Type*) := Matrix (Cfg κ) (Cfg κ) ℂ

/-! ### Disjoint Wire Operators and Layer Factorizations -/

/-- Reindex the Kronecker product `A ⊗ₖ B` along an equivalence `e : ι ≃ α × β`. -/
def kronReindex {ι α β : Type*} (e : ι ≃ α × β)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix ι ι ℂ :=
  Matrix.reindex e.symm e.symm (A ⊗ₖ B)

lemma kronReindex_def {ι α β : Type*} (e : ι ≃ α × β)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    kronReindex e A B = Matrix.reindex e.symm e.symm (A ⊗ₖ B) := by rfl

lemma kronReindex_apply {ι α β : Type*} (e : ι ≃ α × β)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) (σ ρ : ι) :
    kronReindex e A B σ ρ = A (e σ).1 (e ρ).1 * B (e σ).2 (e ρ).2 := by rfl

lemma kronReindex_mul {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (e : ι ≃ α × β) (A₁ A₂ : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
    kronReindex e (A₁ * A₂) (B₁ * B₂) = kronReindex e A₁ B₁ * kronReindex e A₂ B₂ := by
  classical
  dsimp [kronReindex]; rw [Matrix.mul_kronecker_mul]
  exact (Matrix.reindexRingEquiv ℂ e.symm).map_mul (A₁ ⊗ₖ B₁) (A₂ ⊗ₖ B₂)

lemma kronReindex_one {ι α β : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β]
    (e : ι ≃ α × β) : kronReindex e (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) = 1 := by
  ext σ ρ; simp only [kronReindex_apply, Matrix.one_apply]
  by_cases h : σ = ρ
  · subst h; simp
  · have : (e σ).1 ≠ (e ρ).1 ∨ (e σ).2 ≠ (e ρ).2 := by
      by_contra hall; push Not at hall; exact h (e.injective (Prod.ext hall.1 hall.2))
    rcases this with h1 | h2 <;> simp [*]

lemma kronReindex_conjTranspose {ι α β : Type*} (e : ι ≃ α × β)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) : (kronReindex e A B)ᴴ = kronReindex e Aᴴ Bᴴ := by
  ext _ _; simp [kronReindex_apply, Matrix.conjTranspose_apply]

lemma kronReindex_one_left_mulVec {ι α β : Type*} [Fintype ι] [Fintype α] [Finite β]
    [DecidableEq β] (e : ι ≃ α × β) (A : Matrix α α ℂ) (w : ι → ℂ) (a : α) (b : β) :
    (kronReindex e A 1 *ᵥ w) (e.symm (a, b)) = (A *ᵥ fun a' ↦ w (e.symm (a', b))) a := by
  have : Fintype β := Fintype.ofFinite β
  rw [Matrix.mulVec, dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single b]
  · simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [kronReindex_apply, e.apply_symm_apply, e.apply_symm_apply]; simp
  · exact fun _ _ hb' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [kronReindex_apply, e.apply_symm_apply, hb'.symm]
  · exact fun hb ↦ absurd (Finset.mem_univ b) hb

lemma kronReindex_one_right_mulVec {ι α β : Type*} [Fintype ι] [Finite α]
    [DecidableEq α] [Fintype β] (e : ι ≃ α × β) (B : Matrix β β ℂ) (w : ι → ℂ) (a : α) (b : β) :
    (kronReindex e 1 B *ᵥ w) (e.symm (a, b)) = (B *ᵥ fun b' ↦ w (e.symm (a, b'))) b := by
  have : Fintype α := Fintype.ofFinite α
  rw [show kronReindex e 1 B = kronReindex (e.trans (Equiv.prodComm α β)) B 1 by
    ext _ _; rw [kronReindex_apply, kronReindex_apply, mul_comm]; rfl]
  exact kronReindex_one_left_mulVec (e.trans (Equiv.prodComm α β)) B w b a

lemma dotProduct_star_reindex_prod {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (e : ι ≃ α × β) (w : ι → ℂ) :
    normSq w = ∑ b : β, normSq (fun a ↦ w (e.symm (a, b))) := by
  simp only [normSq_def, dotProduct, Pi.star_apply, ← e.symm.sum_comp, Fintype.sum_prod_type,
    Complex.re_sum]
  exact Finset.sum_comm

private lemma kronReindex_one_left_norm_sq_le {ι α β : Type*} [Fintype ι] [Fintype α] [Finite β]
    [DecidableEq β] (e : ι ≃ α × β) {A : Matrix α α ℂ} (hA : IsContraction A) :
    IsContraction (kronReindex e A 1) := fun w ↦ by
  have : Fintype β := Fintype.ofFinite β
  rw [dotProduct_star_reindex_prod e, dotProduct_star_reindex_prod e w]
  exact Finset.sum_le_sum fun b _ ↦ by
    simpa only [kronReindex_one_left_mulVec] using hA (fun a ↦ w (e.symm (a, b)))

lemma eq_of_sum_le_of_sum_eq {β : Type*} [Fintype β] {f g : β → ℝ}
    (hle : ∀ b, f b ≤ g b) (heq : ∑ b, f b = ∑ b, g b) (b : β) : f b = g b := by
  have hsub : ∑ x, (g x - f x) = 0 := by rw [Finset.sum_sub_distrib, heq, sub_self]
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    sub_nonneg.mpr (hle x)).mp hsub b (Finset.mem_univ b))).symm

/-- Equivalence splitting wire configuration `κ → Fin 2 × Fin 2` at site `k` vs the rest. -/
def split1Equiv {κ : Type*} [DecidableEq κ] (k : κ) :
    (κ → Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) × ({j : κ // j ≠ k} → Fin 2 × Fin 2) where
  toFun σ := (σ k, fun j ↦ σ j.1)
  invFun p j := if h : j = k then p.1 else p.2 ⟨j, h⟩
  left_inv σ := funext fun j ↦ by by_cases h : j = k <;> simp [h]
  right_inv p := Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj])

@[simp]
lemma split1Equiv_apply {κ : Type*} [DecidableEq κ] (k : κ) (σ : κ → Fin 2 × Fin 2) :
    split1Equiv k σ = (σ k, fun j ↦ σ j.1) := by rfl

@[simp]
lemma split1Equiv_symm_apply {κ : Type*} [DecidableEq κ] (k : κ)
    (p : (Fin 2 × Fin 2) × ({j : κ // j ≠ k} → Fin 2 × Fin 2)) (j : κ) :
    (split1Equiv k).symm p j = if h : j = k then p.1 else p.2 ⟨j, h⟩ := by rfl

/-- Equivalence splitting wire configuration `κ → Fin 2 × Fin 2` at two distinct sites `k₁, k₂`. -/
def split2Equiv {κ : Type*} [DecidableEq κ] {k₁ k₂ : κ} (hk : k₁ ≠ k₂) :
    (κ → Fin 2 × Fin 2) ≃
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) × ({j : κ // j ≠ k₁ ∧ j ≠ k₂} → Fin 2 × Fin 2) where
  toFun σ := ((σ k₁, σ k₂), fun j ↦ σ j.1)
  invFun p j := if h1 : j = k₁ then p.1.1 else if h2 : j = k₂ then p.1.2 else p.2 ⟨j, h1, h2⟩
  left_inv σ := funext fun j ↦ by
    by_cases h1 : j = k₁
    · subst h1; simp
    · by_cases h2 : j = k₂ <;> simp [h1, h2, hk.symm]
  right_inv p := Prod.ext (Prod.ext (by simp) (by simp [hk.symm]))
    (funext fun ⟨j, h1, h2⟩ ↦ by simp [h1, h2])

@[simp]
lemma split2Equiv_apply {κ : Type*} [DecidableEq κ] {k₁ k₂ : κ} (hk : k₁ ≠ k₂)
    (σ : κ → Fin 2 × Fin 2) :
    split2Equiv hk σ = ((σ k₁, σ k₂), fun j ↦ σ j.1) := by rfl

@[simp]
lemma split2Equiv_symm_apply {κ : Type*} [DecidableEq κ] {k₁ k₂ : κ} (hk : k₁ ≠ k₂)
    (p : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ×
      ({j : κ // j ≠ k₁ ∧ j ≠ k₂} → Fin 2 × Fin 2))
    (j : κ) :
    (split2Equiv hk).symm p j =
      if h1 : j = k₁ then p.1.1 else if h2 : j = k₂ then p.1.2 else p.2 ⟨j, h1, h2⟩ := by rfl

private def splitTailEquiv (n τ : ℕ) :
    Cfg (Fin (2 * n - 1 + τ)) ≃ Cfg (Fin τ) × Cfg (Fin (2 * n - 1)) where
  toFun σ := (fun d ↦ σ ⟨2 * n - 1 + d.1, by omega⟩, fun i ↦ σ ⟨i.1, by omega⟩)
  invFun p j :=
    if hj : j.1 < 2 * n - 1 then p.2 ⟨j.1, hj⟩ else p.1 ⟨j.1 - (2 * n - 1), by omega⟩
  left_inv σ := funext fun ⟨j, hj⟩ ↦ by
    by_cases h : j < 2 * n - 1
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact congrArg σ (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext (funext fun d ↦ by
    have h : ¬ (2 * n - 1 + d.1 < 2 * n - 1) := by omega
    simp only [h, ↓reduceDIte]; exact congrArg p.1 (Fin.ext (by dsimp; omega)))
    (funext fun i ↦ by simp [i.2])

/-- Lift a single-wire operator `A` onto wire `s` of configuration space `κ → Fin 2 × Fin 2`. -/
def lift1 {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (κ → Fin 2 × Fin 2) (κ → Fin 2 × Fin 2) ℂ :=
  kronReindex (split1Equiv s) A 1

lemma lift1_def {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    lift1 s A = kronReindex (split1Equiv s) A 1 := by rfl

lemma lift1_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (σ ρ : κ → Fin 2 × Fin 2) :
    lift1 s A σ ρ = A (σ s) (ρ s) * if ∀ j, j ≠ s → σ j = ρ j then 1 else 0 := by
  simp only [lift1, kronReindex_apply, split1Equiv, Equiv.coe_fn_mk, Matrix.one_apply]
  congr 2; simp [Subtype.forall, funext_iff]

lemma lift1_norm_sq_le {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ)
    {A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hA : IsContraction A) :
    IsContraction (lift1 s A) :=
  kronReindex_one_left_norm_sq_le (split1Equiv s) hA

/-- Lift a two-wire operator `G` onto distinct wires `k₁, k₂` of `κ → Fin 2 × Fin 2`. -/
def lift2 {κ : Type*} [Fintype κ] [DecidableEq κ] {k₁ k₂ : κ} (hk : k₁ ≠ k₂)
    (G : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) :
    Matrix (κ → Fin 2 × Fin 2) (κ → Fin 2 × Fin 2) ℂ :=
  kronReindex (split2Equiv hk) G 1

lemma lift2_def {κ : Type*} [Fintype κ] [DecidableEq κ] {k₁ k₂ : κ} (hk : k₁ ≠ k₂)
    (G : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) :
    lift2 hk G = kronReindex (split2Equiv hk) G 1 := by rfl

lemma lift2_apply {κ : Type*} [Fintype κ] [DecidableEq κ] {k₁ k₂ : κ} (hk : k₁ ≠ k₂)
    (G : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ)
    (σ ρ : κ → Fin 2 × Fin 2) :
    lift2 hk G σ ρ =
      G (σ k₁, σ k₂) (ρ k₁, ρ k₂) * if ∀ j, j ≠ k₁ → j ≠ k₂ → σ j = ρ j then 1 else 0 := by
  simp only [lift2, kronReindex_apply, split2Equiv, Equiv.coe_fn_mk, Matrix.one_apply]
  congr 2; simp [Subtype.forall, funext_iff]

lemma lift2_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ] {k₁ k₂ : κ}
    (hk : k₁ ≠ k₂)
    {G : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ}
    (hG : G ∈ Matrix.unitaryGroup ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) :
    lift2 hk G ∈ Matrix.unitaryGroup (κ → Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; change lift2 hk G * (lift2 hk G)ᴴ = 1
  rw [lift2, kronReindex_conjTranspose, Matrix.conjTranspose_one, ← kronReindex_mul,
    Matrix.mul_one, unitary_mul_ct hG, kronReindex_one]

lemma lift2_norm_sq_le {κ : Type*} [Fintype κ] [DecidableEq κ] {k₁ k₂ : κ} (hk : k₁ ≠ k₂)
    {G : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ}
    (hG : IsContraction G) : IsContraction (lift2 hk G) :=
  kronReindex_one_left_norm_sq_le (split2Equiv hk) hG

/-- Lift `foldedShiftMat τ` onto the trailing `τ` wires of `Fin (2 * n - 1 + τ)`. -/
def liftTail (n τ : ℕ) [NeZero τ] :
    Matrix (Fin (2 * n - 1 + τ) → Fin 2 × Fin 2)
      (Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) ℂ :=
  kronReindex (splitTailEquiv n τ) (foldedShiftMat τ) 1

private lemma liftTail_apply (n τ : ℕ) [NeZero τ] (σ ρ : Cfg (Fin (2 * n - 1 + τ))) :
    liftTail n τ σ ρ = foldedShiftMat τ (fun d ↦ σ ⟨2 * n - 1 + d.1, by omega⟩)
        (fun d ↦ ρ ⟨2 * n - 1 + d.1, by omega⟩) *
      if ∀ j : Fin (2 * n - 1 + τ), j.1 < 2 * n - 1 → σ j = ρ j then 1 else 0 := by
  simp only [liftTail, kronReindex_apply, splitTailEquiv, Equiv.coe_fn_mk, Matrix.one_apply]
  congr 2; simp only [eq_iff_iff, funext_iff]
  exact ⟨fun h j hj ↦ h ⟨j.1, hj⟩, fun h i ↦ h ⟨i.1, by omega⟩ i.2⟩

lemma liftTail_mem_unitaryGroup (n τ : ℕ) [NeZero τ] :
    liftTail n τ ∈ Matrix.unitaryGroup (Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']; change (liftTail n τ)ᴴ * liftTail n τ = 1
  rw [liftTail, kronReindex_conjTranspose, Matrix.conjTranspose_one, ← kronReindex_mul,
    Matrix.one_mul, unitary_ct_mul (foldedShiftMat_mem_unitaryGroup τ), kronReindex_one]

private structure SupportedOn {κ : Type*} (S : κ → Prop) (M : WireMat κ)
    (val : Cfg κ → Cfg κ → ℂ) : Prop where
  eq_of : ∀ σ ρ, (∀ j, ¬ S j → σ j = ρ j) → M σ ρ = val σ ρ
  zero_of : ∀ σ ρ j, ¬ S j → σ j ≠ ρ j → M σ ρ = 0
  ext_val : ∀ σ₁ σ₂ ρ₁ ρ₂,
    (∀ j, S j → σ₁ j = σ₂ j) → (∀ j, S j → ρ₁ j = ρ₂ j) → val σ₁ ρ₁ = val σ₂ ρ₂

private lemma SupportedOn.mul {κ : Type*} [Fintype κ] [DecidableEq κ] {S T : κ → Prop}
    {M N : WireMat κ} {valM valN} (hM : SupportedOn S M valM) (hN : SupportedOn T N valN)
    (hST : ∀ j, ¬ (S j ∧ T j)) :
    SupportedOn (fun j ↦ S j ∨ T j) (M * N) (fun σ ρ ↦ valM σ ρ * valN σ ρ) := by
  refine ⟨fun σ ρ h_out ↦ ?_, fun σ ρ j hj hne ↦ ?_, fun _ _ _ _ hs hr ↦ congrArg₂ (· * ·)
    (hM.ext_val _ _ _ _ (fun j h ↦ hs j (.inl h)) (fun j h ↦ hr j (.inl h)))
    (hN.ext_val _ _ _ _ (fun j h ↦ hs j (.inr h)) (fun j h ↦ hr j (.inr h)))⟩
  · classical
    rw [Matrix.mul_apply]; let ω₀ : Cfg κ := fun j ↦ if S j then ρ j else σ j
    rw [Finset.sum_eq_single ω₀]
    · have h1 : ∀ j, ¬ S j → σ j = ω₀ j := fun j h ↦ by simp [ω₀, h]
      have h2 : ∀ j, ¬ T j → ω₀ j = ρ j := fun j h ↦ by
        by_cases hjS : S j
        · simp only [ω₀, hjS, ↓reduceIte]
        · simp only [ω₀, hjS, ↓reduceIte]; exact h_out j (not_or.mpr ⟨hjS, h⟩)
      rw [hM.eq_of σ ω₀ h1, hN.eq_of ω₀ ρ h2,
        hM.ext_val σ σ ω₀ ρ (fun _ _ ↦ rfl) (fun j h ↦ by simp [ω₀, h]),
        hN.ext_val ω₀ σ ρ ρ (fun j h ↦ by
          by_cases hS : S j <;> [exact absurd ⟨hS, h⟩ (hST j); simp [ω₀, hS]]) (fun _ _ ↦ rfl)]
    · intro ω _ hω; by_cases h1 : ∀ j, ¬ S j → σ j = ω j
      · by_cases h2 : ∀ j, ¬ T j → ω j = ρ j
        · exfalso; apply hω; ext1 j; by_cases hjS : S j
          · exact (h2 j (fun hT ↦ hST j ⟨hjS, hT⟩)).trans (by simp [ω₀, hjS])
          · exact (h1 j hjS).symm.trans (by simp [ω₀, hjS])
        · push Not at h2; rcases h2 with ⟨j, hT, hne⟩; rw [hN.zero_of ω ρ j hT hne, mul_zero]
      · push Not at h1; rcases h1 with ⟨j, hS, hne⟩; rw [hM.zero_of σ ω j hS hne, zero_mul]
    · exact fun hm ↦ absurd (Finset.mem_univ ω₀) hm
  · rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun ω _ ↦ by
      by_cases h1 : σ j = ω j
      · rw [hN.zero_of ω ρ j (fun hT ↦ hj (.inr hT)) (fun h ↦ hne (h1.trans h)), mul_zero]
      · rw [hM.zero_of σ ω j (fun hS ↦ hj (.inl hS)) h1, zero_mul]

private lemma SupportedOn.mul_comm {κ : Type*} [Fintype κ] [DecidableEq κ] {S T : κ → Prop}
    {M N : WireMat κ} {valM valN} (hM : SupportedOn S M valM) (hN : SupportedOn T N valN)
    (hST : ∀ j, ¬ (S j ∧ T j)) : M * N = N * M := by
  have h1 := hM.mul hN hST; have h2 := hN.mul hM (fun j h ↦ hST j ⟨h.2, h.1⟩)
  ext σ ρ; by_cases h : ∀ j, ¬ (S j ∨ T j) → σ j = ρ j
  · rw [h1.eq_of σ ρ h, h2.eq_of σ ρ fun j hj ↦ h j fun ho ↦ ho.elim (hj ∘ .inr) (hj ∘ .inl)]
    ring
  · push Not at h; rcases h with ⟨j, hj, hne⟩
    rw [h1.zero_of σ ρ j (not_or.mpr hj) hne, h2.zero_of σ ρ j (not_or.mpr ⟨hj.2, hj.1⟩) hne]

private lemma supportedOn_list_ofFn {κ : Type*} [Fintype κ] [DecidableEq κ] :
    ∀ {k : ℕ} (S : Fin k → κ → Prop) (M : Fin k → WireMat κ) (val : Fin k → Cfg κ → Cfg κ → ℂ),
      (∀ c₁ c₂, c₁ ≠ c₂ → ∀ j, ¬ (S c₁ j ∧ S c₂ j)) → (∀ c, SupportedOn (S c) (M c) (val c)) →
      SupportedOn (fun j ↦ ∃ c, S c j) (List.ofFn M).prod (fun σ ρ ↦ ∏ c, val c σ ρ)
  | 0, _, _, _, _, _ => ⟨fun σ ρ h ↦ by simp [funext fun j ↦ h j (by simp)],
      fun σ ρ j _ hne ↦ by simp [show σ ≠ ρ from fun e ↦ hne (congr_fun e j)],
      fun _ _ _ _ _ _ ↦ rfl⟩
  | k + 1, S, M, val, hdisj, hM =>
    have ih := supportedOn_list_ofFn (fun c ↦ S c.succ) (fun c ↦ M c.succ) (fun c ↦ val c.succ)
      (fun c₁ c₂ h ↦ hdisj c₁.succ c₂.succ (Fin.succ_injective _ |>.ne h)) (fun c ↦ hM c.succ)
    have hmul := SupportedOn.mul (T := fun j ↦ ∃ c, S c.succ j) (hM 0) ih
      (fun j ⟨h0, ⟨c, hc⟩⟩ ↦ hdisj 0 c.succ (Fin.succ_ne_zero c).symm j ⟨h0, hc⟩)
    ⟨fun σ ρ h ↦ by
        rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
        exact hmul.eq_of σ ρ fun j hj ↦ h j fun ⟨c, hc⟩ ↦ Fin.cases (fun hc ↦ hj (.inl hc))
          (fun c hc ↦ hj (.inr ⟨c, hc⟩)) c hc,
      fun σ ρ j hj hne ↦ by
        rw [List.ofFn_succ, List.prod_cons]
        exact hmul.zero_of σ ρ j
          (fun ho ↦ hj (ho.elim (fun hc ↦ ⟨0, hc⟩) fun ⟨c, hc⟩ ↦ ⟨c.succ, hc⟩)) hne,
      fun _ _ _ _ hs hr ↦ Finset.prod_congr rfl fun c _ ↦
        (hM c).ext_val _ _ _ _ (fun j h ↦ hs j ⟨c, h⟩) (fun j h ↦ hr j ⟨c, h⟩)⟩

private lemma supportedOn_lift1 {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ) (A : M4) :
    SupportedOn (fun j ↦ j = s) (lift1 s A) (fun σ ρ ↦ A (σ s) (ρ s)) :=
  ⟨fun _ _ h ↦ by rw [lift1_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), mul_one],
    fun _ _ j hj hne ↦ by
      rw [lift1_apply, ite_eq_right_iff.mpr (fun h ↦ absurd (h j hj) hne), mul_zero],
    fun _ _ _ _ hs hr ↦ by rw [hs s rfl, hr s rfl]⟩

private lemma supportedOn_lift2 {κ : Type*} [Fintype κ] [DecidableEq κ] {k₁ k₂ : κ} (hk : k₁ ≠ k₂)
    (G : M22) : SupportedOn (fun j ↦ j = k₁ ∨ j = k₂) (lift2 hk G)
      (fun σ ρ ↦ G (σ k₁, σ k₂) (ρ k₁, ρ k₂)) :=
  ⟨fun _ _ h ↦ by
      rw [lift2_apply, ite_eq_left_iff.mpr (fun hn ↦
        absurd (fun j h1 h2 ↦ h j (not_or.mpr ⟨h1, h2⟩)) hn), mul_one],
    fun _ _ j hj hne ↦ by
      rw [lift2_apply, ite_eq_right_iff.mpr (fun h ↦
        absurd (h j (fun e ↦ hj (.inl e)) (fun e ↦ hj (.inr e))) hne), mul_zero],
    fun _ _ _ _ hs hr ↦ by
      rw [hs k₁ (.inl rfl), hs k₂ (.inr rfl), hr k₁ (.inl rfl), hr k₂ (.inr rfl)]⟩

private lemma supportedOn_liftTail (n τ : ℕ) [NeZero τ] :
    SupportedOn (fun j : Fin (2 * n - 1 + τ) ↦ ¬ j.1 < 2 * n - 1) (liftTail n τ)
      (fun σ ρ ↦ foldedShiftMat τ (fun d ↦ σ ⟨2 * n - 1 + d.1, by omega⟩)
        (fun d ↦ ρ ⟨2 * n - 1 + d.1, by omega⟩)) :=
  ⟨fun _ _ h ↦ by rw [liftTail_apply, ite_eq_left_iff.mpr (fun hn ↦
      absurd (fun j hj ↦ h j (not_not.mpr hj)) hn), mul_one],
    fun _ _ j hj hne ↦ by rw [liftTail_apply, ite_eq_right_iff.mpr (fun h ↦
      absurd (h j (not_not.mp hj)) hne), mul_zero],
    fun _ _ _ _ h1 h2 ↦ congrArg₂ (foldedShiftMat τ)
      (funext fun d ↦ h1 ⟨2 * n - 1 + d.1, by omega⟩ (not_lt.mpr (Nat.le_add_right _ _)))
      (funext fun d ↦ h2 ⟨2 * n - 1 + d.1, by omega⟩ (not_lt.mpr (Nat.le_add_right _ _)))⟩

/-- Predicate asserting that operator `M` acts as the identity on wire `s`. -/
def FixesWire {κ : Type*} [DecidableEq κ]
    (M : Matrix (κ → Fin 2 × Fin 2) (κ → Fin 2 × Fin 2) ℂ) (s : κ) : Prop :=
  ∃ B : Matrix ({j : κ // j ≠ s} → Fin 2 × Fin 2) ({j : κ // j ≠ s} → Fin 2 × Fin 2) ℂ,
    M = kronReindex (split1Equiv s) 1 B

lemma fixesWire_def {κ : Type*} [DecidableEq κ]
    (M : Matrix (κ → Fin 2 × Fin 2) (κ → Fin 2 × Fin 2) ℂ) (s : κ) :
    FixesWire M s = (∃ B : Matrix ({j : κ // j ≠ s} → Fin 2 × Fin 2)
      ({j : κ // j ≠ s} → Fin 2 × Fin 2) ℂ,
      M = kronReindex (split1Equiv s) 1 B) := by rfl

@[simp]
lemma fixesWire_iff {κ : Type*} [DecidableEq κ]
    {M : Matrix (κ → Fin 2 × Fin 2) (κ → Fin 2 × Fin 2) ℂ} {s : κ} :
    FixesWire M s ↔ ∃ B : Matrix ({j : κ // j ≠ s} → Fin 2 × Fin 2)
      ({j : κ // j ≠ s} → Fin 2 × Fin 2) ℂ,
      M = kronReindex (split1Equiv s) 1 B := Iff.rfl

lemma fixesWire_one {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ) :
    FixesWire (1 : Matrix (κ → Fin 2 × Fin 2) (κ → Fin 2 × Fin 2) ℂ) s :=
  ⟨1, (kronReindex_one (split1Equiv s)).symm⟩

lemma fixesWire_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M N : Matrix (κ → Fin 2 × Fin 2) (κ → Fin 2 × Fin 2) ℂ} {s : κ}
    (hM : FixesWire M s) (hN : FixesWire N s) : FixesWire (M * N) s :=
  have ⟨B₁, h1⟩ := hM; have ⟨B₂, h2⟩ := hN
  ⟨B₁ * B₂, by rw [h1, h2, ← kronReindex_mul, Matrix.mul_one]⟩

private lemma list_ofFn_prop {α : Type*} [Monoid α] (P : α → Prop) (h1 : P 1)
    (hmul : ∀ {a b}, P a → P b → P (a * b)) :
    ∀ {m : ℕ} (f : Fin m → α), (∀ c, P (f c)) → P (List.ofFn f).prod
  | 0, _, _ => by simp [h1]
  | _ + 1, f, hf => by
    rw [List.ofFn_succ, List.prod_cons]
    exact hmul (hf 0) (list_ofFn_prop P h1 hmul (fun c ↦ f c.succ) (fun c ↦ hf c.succ))

private lemma list_ofFn_unitary {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ}
    (f : Fin m → WireMat κ) (hf : ∀ c, f c ∈ Matrix.unitaryGroup (Cfg κ) ℂ) :
    (List.ofFn f).prod ∈ Matrix.unitaryGroup (Cfg κ) ℂ :=
  list_ofFn_prop (· ∈ Matrix.unitaryGroup _ ℂ) (Submonoid.one_mem (Matrix.unitaryGroup _ ℂ))
    (fun ha hb ↦ (Matrix.unitaryGroup _ ℂ).mul_mem ha hb) f hf

private lemma list_ofFn_prod_extract {R : Type*} [Monoid R] :
    ∀ {m : ℕ} (f : Fin (m + 1) → R), (∀ i j, f i * f j = f j * f i) → ∀ c : Fin (m + 1),
      (List.ofFn f).prod = f c * (List.ofFn fun i : Fin m ↦ f (c.succAbove i)).prod
  | 0, _, _, c => by fin_cases c; simp [List.ofFn_succ]
  | m + 1, f, hcomm, c => by
    refine Fin.cases (by simp [List.ofFn_succ, Fin.succAbove]) (fun k ↦ ?_) c
    rw [List.ofFn_succ, List.prod_cons, list_ofFn_prod_extract (fun i ↦ f i.succ)
      (fun i j ↦ hcomm _ _) k, ← mul_assoc, hcomm 0 k.succ, mul_assoc]
    congr 1; rw [List.ofFn_succ, List.prod_cons]
    have h0 : k.succ.succAbove 0 = 0 := Fin.ext (by simp [Fin.succAbove])
    have hs (j : Fin m) : k.succ.succAbove j.succ = (k.succAbove j).succ :=
      Fin.ext (by simp [Fin.succAbove]; split_ifs <;> simp)
    simp only [h0, hs]

lemma list_ofFn_fixesWire {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ}
    (f : Fin m → Matrix (κ → Fin 2 × Fin 2) (κ → Fin 2 × Fin 2) ℂ) (s : κ)
    (hf : ∀ c, FixesWire (f c) s) : FixesWire (List.ofFn f).prod s :=
  list_ofFn_prop (FixesWire · s) (fixesWire_one s) fixesWire_mul f hf

private lemma SupportedOn.fixesWire {κ : Type*} [DecidableEq κ] {S : κ → Prop}
    {M : WireMat κ} {val} (hM : SupportedOn S M val) {s : κ} (hs : ¬ S s) : FixesWire M s := by
  let ext : Cfg {j : κ // j ≠ s} → Cfg κ := fun σ' ↦ (split1Equiv s).symm ((0, 0), σ')
  refine ⟨Matrix.of fun σ' ρ' ↦ M (ext σ') (ext ρ'), ?_⟩; ext σ ρ
  simp only [kronReindex_apply, split1Equiv, Equiv.coe_fn_mk, Matrix.one_apply, Matrix.of_apply]
  by_cases hss : σ s = ρ s
  · simp only [hss, ↓reduceIte, one_mul]
    by_cases hout : ∀ j, ¬ S j → σ j = ρ j
    · have hex (ω : Cfg κ) (j : κ) (hj : S j) : ext (fun i ↦ ω i.1) j = ω j := by
        simp [ext, split1Equiv, show j ≠ s from fun e ↦ hs (e ▸ hj)]
      have hout' (j : κ) (hj : ¬ S j) : ext (fun i ↦ σ i.1) j = ext (fun i ↦ ρ i.1) j := by
        by_cases hjs : j = s <;> simp [ext, split1Equiv, hjs, hout j hj]
      rw [hM.eq_of _ _ hout, hM.eq_of _ _ hout',
        hM.ext_val _ _ _ _ (fun j hj ↦ (hex σ j hj).symm) (fun j hj ↦ (hex ρ j hj).symm)]
    · push Not at hout; rcases hout with ⟨j, hjS, hne⟩; have hjs : j ≠ s := fun e ↦ hne (e ▸ hss)
      rw [hM.zero_of _ _ j hjS hne, hM.zero_of _ _ j hjS (by simpa [ext, split1Equiv, hjs])]
  · simp only [hss, ↓reduceIte, zero_mul]; exact hM.zero_of σ ρ s hs hss

lemma fixesWire_lift1 {κ : Type*} [Fintype κ] [DecidableEq κ] {s s' : κ} (hne : s ≠ s')
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : FixesWire (lift1 s' A) s :=
  (supportedOn_lift1 s' A).fixesWire hne

lemma fixesWire_lift2 {κ : Type*} [Fintype κ] [DecidableEq κ] {s k₁ k₂ : κ} (hk : k₁ ≠ k₂)
    (h1 : s ≠ k₁) (h2 : s ≠ k₂)
    (G : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) :
    FixesWire (lift2 hk G) s :=
  (supportedOn_lift2 hk G).fixesWire (not_or.mpr ⟨h1, h2⟩)

lemma liftTail_fixesWire (n τ : ℕ) [NeZero τ] {s : Fin (2 * n - 1 + τ)}
    (hs : s.1 < 2 * n - 1) : FixesWire (liftTail n τ) s :=
  (supportedOn_liftTail n τ).fixesWire (not_not.mpr hs)

lemma mulVec_contraction_mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : IsContraction A) (hB : IsContraction B) : IsContraction (A * B) := fun v ↦ by
  rw [← Matrix.mulVec_mulVec]; exact (hA _).trans (hB v)

private lemma lift2_list_prod_norm_sq_le {κ : Type*} [Fintype κ] [DecidableEq κ] :
    ∀ {m : ℕ} (p q : Fin m → κ) (hpq : ∀ c, p c ≠ q c) (G : Fin m → M22),
      (∀ c, IsContraction (G c)) → IsContraction (List.ofFn fun c ↦ lift2 (hpq c) (G c)).prod
  | 0, _, _, _, _, _ => fun x ↦ by rw [List.ofFn_zero, List.prod_nil, Matrix.one_mulVec]
  | _ + 1, p, q, hpq, G, hG => by
    rw [List.ofFn_succ, List.prod_cons]
    exact mulVec_contraction_mul (lift2_norm_sq_le _ (hG 0))
      (lift2_list_prod_norm_sq_le (fun c ↦ p c.succ) (fun c ↦ q c.succ)
        (fun c ↦ hpq c.succ) (fun c ↦ G c.succ) fun c ↦ hG c.succ)

lemma adj_ne (n : ℕ) {N : ℕ} (off : ℕ) (hN : off + 2 * (n - 1) ≤ N) (c : Fin (n - 1)) :
    (⟨2 * c.1 + off, by omega⟩ : Fin N) ≠ ⟨2 * c.1 + off + 1, by omega⟩ := by
  simp [Fin.ext_iff]

/-- Product of `n - 1` disjoint adjacent folded two-qubit gates starting at wire offset `off`. -/
def adjGateList (n : ℕ) {N : ℕ} (off : ℕ) (hN : off + 2 * (n - 1) ≤ N)
    (U : Fin (n - 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin N → Fin 2 × Fin 2) (Fin N → Fin 2 × Fin 2) ℂ :=
  (List.ofFn fun c : Fin (n - 1) ↦ lift2 (adj_ne n off hN c) (foldedTwoQubitGate (U c))).prod

lemma adjGateList_def (n : ℕ) {N : ℕ} (off : ℕ) (hN : off + 2 * (n - 1) ≤ N)
    (U : Fin (n - 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    adjGateList n off hN U =
      (List.ofFn fun c : Fin (n - 1) ↦
        lift2 (adj_ne n off hN c) (foldedTwoQubitGate (U c))).prod := by rfl

lemma adjGateList_unitary (n : ℕ) {N : ℕ} (off : ℕ) (hN : off + 2 * (n - 1) ≤ N)
    {U : Fin (n - 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    adjGateList n off hN U ∈ Matrix.unitaryGroup (Fin N → Fin 2 × Fin 2) ℂ :=
  list_ofFn_unitary _ fun c ↦ lift2_mem_unitaryGroup _ (foldedTwoQubitGate_mem_unitaryGroup (hU c))

lemma adjGateList_norm_sq_le (n : ℕ) {N : ℕ} (off : ℕ) (hN : off + 2 * (n - 1) ≤ N)
    {U : Fin (n - 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    IsContraction (adjGateList n off hN U) :=
  lift2_list_prod_norm_sq_le _ _ _ _ fun c y ↦
    (normSq_unitary (foldedTwoQubitGate_mem_unitaryGroup (hU c)) y).le

private lemma supportedOn_adjGateList (n : ℕ) {N : ℕ} (off : ℕ) (hN : off + 2 * (n - 1) ≤ N)
    (U : Fin (n - 1) → M4) : SupportedOn (fun j ↦ ∃ c : Fin (n - 1),
      j = ⟨2 * c.1 + off, by omega⟩ ∨ j = ⟨2 * c.1 + off + 1, by omega⟩) (adjGateList n off hN U)
      (fun σ ρ ↦ ∏ c, foldedTwoQubitGate (U c)
        (σ ⟨2 * c.1 + off, by omega⟩, σ ⟨2 * c.1 + off + 1, by omega⟩)
        (ρ ⟨2 * c.1 + off, by omega⟩, ρ ⟨2 * c.1 + off + 1, by omega⟩)) := by
  refine supportedOn_list_ofFn _ _ _ (fun c₁ c₂ h _ ⟨h1, h2⟩ ↦ ?_)
    (fun c ↦ supportedOn_lift2 (adj_ne n off hN c) (foldedTwoQubitGate (U c)))
  have : c₁.1 ≠ c₂.1 := Fin.val_ne_of_ne h
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp [Fin.ext_iff] at h2 <;> omega

private lemma mem_adjacent_range {n N off j : ℕ} (hN : off + 2 * (n - 1) ≤ N) (hjN : j < N)
    (hlo : off ≤ j) (hhi : j < off + 2 * (n - 1)) :
    ∃ c : Fin (n - 1), (⟨j, hjN⟩ : Fin N) = ⟨2 * c.1 + off, by omega⟩ ∨
      (⟨j, hjN⟩ : Fin N) = ⟨2 * c.1 + off + 1, by omega⟩ := by
  refine ⟨⟨(j - off) / 2, by omega⟩, ?_⟩
  by_cases hm : (j - off) % 2 = 0 <;> [left; right] <;> ext <;> simp <;> omega

lemma foldedLayerV0_eq_list_prod (n : ℕ) (hn : 0 < n)
    (V : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    foldedLayerV0 n hn V = lift1 ⟨0, by omega⟩ (leftBoundaryMat (V ⟨0, hn⟩)) *
      adjGateList n 1 (by omega) fun c ↦ V ⟨c.1 + 1, by omega⟩ := by
  have hM := (supportedOn_lift1 (⟨0, by omega⟩ : Fin (2 * n - 1))
      (leftBoundaryMat (V ⟨0, hn⟩))).mul (supportedOn_adjGateList n (N := 2 * n - 1) 1 (by omega)
      fun c ↦ V ⟨c.1 + 1, by omega⟩)
    (fun _ ⟨hj, ⟨c, hc⟩⟩ ↦ by subst hj; rcases hc with h | h <;> simp [Fin.ext_iff] at h)
  ext σ ρ; rw [foldedLayerV0_apply]
  exact (hM.eq_of σ ρ fun ⟨j, hj⟩ hn ↦ absurd (if hj0 : j = 0 then .inl (Fin.ext hj0)
    else .inr (mem_adjacent_range (n := n) (by omega) hj (by omega) (by omega))) hn).symm

lemma foldedLayerW0_eq_list_prod (n : ℕ) (hn : 0 < n)
    (W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    foldedLayerW0 n hn W = adjGateList n 0 (by omega) (fun c ↦ W ⟨c.1, by omega⟩) *
      lift1 ⟨2 * n - 2, by omega⟩ (rightBoundaryMat (W ⟨n - 1, by omega⟩)) := by
  have hM := (supportedOn_adjGateList n (N := 2 * n - 1) 0 (by omega)
      fun c ↦ W ⟨c.1, by omega⟩).mul
    (supportedOn_lift1 ⟨2 * n - 2, by omega⟩ (rightBoundaryMat (W ⟨n - 1, by omega⟩)))
    (fun _ ⟨⟨c, hc⟩, hj⟩ ↦ by subst hj; rcases hc with h | h <;> simp [Fin.ext_iff] at h <;> omega)
  ext σ ρ; rw [foldedLayerW0_apply]
  exact (hM.eq_of σ ρ fun ⟨j, hj⟩ hn ↦ absurd (if hjL : j = 2 * n - 2 then .inr (Fin.ext hjL)
    else .inl (mem_adjacent_range (n := n) (by omega) hj (by omega) (by omega))) hn).symm

lemma foldedLayerVTau_eq_list_prod (n τ : ℕ) [NeZero τ] (hn : 0 < n) (hτ : 0 < τ)
    (V : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    foldedLayerVTau n τ hn hτ V = lift1 ⟨0, by omega⟩ (leftBoundaryMat (V ⟨0, hn⟩)) *
      adjGateList n 1 (by omega) (fun c ↦ V ⟨c.1 + 1, by omega⟩) * liftTail n τ := by
  have hM := ((supportedOn_lift1 (⟨0, by omega⟩ : Fin (2 * n - 1 + τ))
      (leftBoundaryMat (V ⟨0, hn⟩))).mul (supportedOn_adjGateList n (N := 2 * n - 1 + τ) 1
      (by omega) fun c ↦ V ⟨c.1 + 1, by omega⟩)
    (fun _ ⟨hj, ⟨c, hc⟩⟩ ↦ by subst hj; rcases hc with h | h <;> simp [Fin.ext_iff] at h)).mul
    (supportedOn_liftTail n τ)
    (fun _ ⟨h1, h2⟩ ↦ h2 (by rcases h1 with rfl | ⟨c, rfl | rfl⟩ <;> dsimp <;> omega))
  ext σ ρ; rw [foldedLayerVTau_apply]
  exact (hM.eq_of σ ρ fun ⟨j, hj⟩ hn ↦ absurd (if hjlt : j < 2 * n - 1 then .inl (if hj0 : j = 0
    then .inl (Fin.ext hj0) else .inr (mem_adjacent_range (n := n) (by omega) hj (by omega)
    (by omega))) else .inr hjlt) hn).symm

lemma foldedLayerWTau_eq_list_prod (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    (W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    foldedLayerWTau n τ hn hτ W = adjGateList n 0 (by omega) (fun c ↦ W ⟨c.1, by omega⟩) *
      lift2 (show (⟨2 * n - 2, by omega⟩ : Fin (2 * n - 1 + τ)) ≠ ⟨2 * n - 1, by omega⟩ from by
        simp [Fin.ext_iff]; omega) (cornerBoundaryMat (W ⟨n - 1, by omega⟩)) := by
  have hcr : (⟨2 * n - 2, by omega⟩ : Fin (2 * n - 1 + τ)) ≠ ⟨2 * n - 1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  have hM := (supportedOn_adjGateList n (N := 2 * n - 1 + τ) 0 (by omega)
      fun c ↦ W ⟨c.1, by omega⟩).mul
    (supportedOn_lift2 hcr (cornerBoundaryMat (W ⟨n - 1, by omega⟩))) (fun _ ⟨⟨c, hc⟩, hj⟩ ↦ by
      rcases hc with rfl | rfl <;> rcases hj with hj | hj <;> simp [Fin.ext_iff] at hj <;> omega)
  ext σ ρ; rw [foldedLayerWTau_apply]
  by_cases htail : (fun d : Fin (τ - 1) ↦ σ ⟨2 * n + d.1, by omega⟩) =
      fun d : Fin (τ - 1) ↦ ρ ⟨2 * n + d.1, by omega⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd htail h), mul_one]
    refine (hM.eq_of σ ρ fun j hj ↦ ?_).symm
    have hge : 2 * n ≤ j.1 := Classical.byContradiction fun hlt ↦ hj (by
      by_cases h1 : j.1 = 2 * n - 1
      · exact .inr (.inr (Fin.ext h1))
      · by_cases h2 : j.1 = 2 * n - 2
        · exact .inr (.inl (Fin.ext h2))
        · obtain ⟨c, hc | hc⟩ :=
            mem_adjacent_range (n := n) (by omega) j.2 (Nat.zero_le _) (by omega)
          · exact .inl ⟨c, .inl (Fin.ext (by have := congrArg Fin.val hc; dsimp at this; omega))⟩
          · exact .inl ⟨c, .inr (Fin.ext (by have := congrArg Fin.val hc; dsimp at this; omega))⟩)
    convert congr_fun htail ⟨j.1 - 2 * n, by omega⟩ using 2 <;> ext <;> dsimp <;> omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htail), mul_zero]
    have hdiff : ∃ d : Fin (τ - 1), σ ⟨2 * n + d.1, by omega⟩ ≠ ρ ⟨2 * n + d.1, by omega⟩ := by
      by_contra h; push Not at h; exact htail (funext h)
    rcases hdiff with ⟨d, hd⟩
    refine (hM.zero_of σ ρ ⟨2 * n + d.1, by omega⟩ (fun h ↦ ?_) hd).symm
    rcases h with ⟨c, h | h⟩ | (h | h) <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

lemma foldedLayerV0_norm_sq_le (n : ℕ) (hn : 0 < n)
    {V : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    IsContraction (foldedLayerV0 n hn V) := by
  rw [foldedLayerV0_eq_list_prod]
  exact mulVec_contraction_mul (lift1_norm_sq_le _ (leftBoundaryMat_norm_sq_le (hV ⟨0, hn⟩)))
    (adjGateList_norm_sq_le n 1 (by omega) fun c ↦ hV _)

lemma foldedLayerW0_norm_sq_le (n : ℕ) (hn : 0 < n)
    {W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    IsContraction (foldedLayerW0 n hn W) := by
  rw [foldedLayerW0_eq_list_prod]
  exact mulVec_contraction_mul (adjGateList_norm_sq_le n 0 (by omega) fun c ↦ hW _)
    (lift1_norm_sq_le _ (rightBoundaryMat_norm_sq_le (hW ⟨n - 1, by omega⟩)))

lemma foldedLayerVTau_norm_sq_le (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    {V : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    IsContraction (foldedLayerVTau n τ hn hτ V) := by
  have : NeZero τ := ⟨hτ.ne'⟩; rw [foldedLayerVTau_eq_list_prod]
  exact mulVec_contraction_mul (mulVec_contraction_mul
    (lift1_norm_sq_le _ (leftBoundaryMat_norm_sq_le (hV ⟨0, hn⟩)))
    (adjGateList_norm_sq_le n 1 (by omega) fun c ↦ hV _))
    (fun x ↦ (normSq_unitary (liftTail_mem_unitaryGroup n τ) x).le)

lemma foldedLayerWTau_norm_sq_le (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    {W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    IsContraction (foldedLayerWTau n τ hn hτ W) := by
  rw [foldedLayerWTau_eq_list_prod]
  exact mulVec_contraction_mul (adjGateList_norm_sq_le n 0 (by omega) fun c ↦ hW _)
    (lift2_norm_sq_le _ (cornerBoundaryMat_norm_sq_le (hW ⟨n - 1, by omega⟩)))

lemma norm_eq_of_contraction_mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : IsContraction A) (hB : IsContraction B) {v : ι → ℂ}
    (heq : normSq ((A * B) *ᵥ v) = normSq v) :
    normSq (B *ᵥ v) = normSq v ∧ normSq (A *ᵥ (B *ᵥ v)) = normSq (B *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec] at heq; have h1 := hA (B *ᵥ v); have h2 := hB v
  exact ⟨by linarith, by linarith⟩

private lemma lift2_list_prod_extract {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ}
    (p q : Fin m → κ) (hpq : ∀ i, p i ≠ q i)
    (hdisj : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ p j ∧ q i ≠ q j)
    (G : Fin m → M22) (c : Fin m) : ∃ R : WireMat κ,
      (List.ofFn fun i ↦ lift2 (hpq i) (G i)).prod = lift2 (hpq c) (G c) * R ∧
      (∀ s, (∀ i, i ≠ c → s ≠ p i ∧ s ≠ q i) → FixesWire R s) ∧
      ((∀ i, IsContraction (G i)) → IsContraction R) := by
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero c.pos.ne'; subst hm'
  refine ⟨(List.ofFn fun i : Fin m' ↦ lift2 (hpq (c.succAbove i)) (G (c.succAbove i))).prod,
    list_ofFn_prod_extract _ (fun i j ↦ ?_) c, fun s hs ↦ list_ofFn_fixesWire _ s fun i ↦
      fixesWire_lift2 (hpq _) (hs _ (Fin.succAbove_ne c i)).1
        (hs _ (Fin.succAbove_ne c i)).2 _,
    fun hG ↦ lift2_list_prod_norm_sq_le _ _ _ _ fun i ↦ hG _⟩
  by_cases hij : i = j
  · subst hij; rfl
  · have h := hdisj i j hij
    exact (supportedOn_lift2 (hpq i) (G i)).mul_comm (supportedOn_lift2 (hpq j) (G j))
      (fun _ ⟨hA, hB⟩ ↦ hA.elim (fun e₁ ↦ hB.elim (fun e₂ ↦ h.1 (e₁ ▸ e₂))
        (fun e₂ ↦ h.2.1 (e₁ ▸ e₂))) (fun e₁ ↦ hB.elim (fun e₂ ↦ h.2.2.1 (e₁ ▸ e₂))
        (fun e₂ ↦ h.2.2.2 (e₁ ▸ e₂))))

lemma foldedLayerV_extract_aux {n N : ℕ} (hn : 0 < n) (hN : 2 * n - 1 ≤ N)
    {V : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (c : Fin (n - 1)) :
    ∃ R : Matrix (Fin N → Fin 2 × Fin 2) (Fin N → Fin 2 × Fin 2) ℂ,
      lift1 ⟨0, by omega⟩ (leftBoundaryMat (V ⟨0, hn⟩)) *
          adjGateList n 1 (by omega) (fun i ↦ V ⟨i.1 + 1, by omega⟩) =
        lift2 (adj_ne n 1 (by omega) c) (foldedTwoQubitGate (V ⟨c.1 + 1, by omega⟩)) * R ∧
      FixesWire R ⟨2 * c.1 + 1, by omega⟩ ∧ FixesWire R ⟨2 * c.1 + 2, by omega⟩ ∧
      IsContraction R := by
  let p : Fin (n - 1) → Fin N := fun i ↦ ⟨2 * i.1 + 1, by omega⟩
  let q : Fin (n - 1) → Fin N := fun i ↦ ⟨2 * i.1 + 2, by omega⟩
  obtain ⟨RV, hLV, hRV_fix, hRV_le⟩ := lift2_list_prod_extract p q (adj_ne n 1 (by omega))
    (fun i j h ↦ by have := Fin.val_ne_of_ne h; simp [p, q, Fin.ext_iff]; omega)
    (fun i ↦ foldedTwoQubitGate (V ⟨i.1 + 1, by omega⟩)) c
  have hcomm := (supportedOn_lift1 (⟨0, by omega⟩ : Fin N) (leftBoundaryMat (V ⟨0, hn⟩))).mul_comm
    (supportedOn_lift2 (adj_ne n 1 (by omega) c) (foldedTwoQubitGate (V ⟨c.1 + 1, by omega⟩)))
    (fun _ ⟨hs, ht⟩ ↦ by subst hs; rcases ht with h | h <;> simp [Fin.ext_iff] at h)
  refine ⟨lift1 (⟨0, by omega⟩ : Fin N) (leftBoundaryMat (V ⟨0, hn⟩)) * RV,
    by rw [adjGateList_def, hLV, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc],
    fixesWire_mul (fixesWire_lift1 (by simp [Fin.ext_iff]) _)
      (hRV_fix _ fun i hi ↦ by have := Fin.val_ne_of_ne hi; simp [p, q, Fin.ext_iff]; omega),
    fixesWire_mul (fixesWire_lift1 (by simp [Fin.ext_iff]) _)
      (hRV_fix _ fun i hi ↦ by have := Fin.val_ne_of_ne hi; simp [p, q, Fin.ext_iff]; omega),
    mulVec_contraction_mul (lift1_norm_sq_le _ (leftBoundaryMat_norm_sq_le (hV ⟨0, hn⟩)))
      (hRV_le fun i y ↦ (normSq_unitary (foldedTwoQubitGate_mem_unitaryGroup (hV _)) y).le)⟩

lemma foldedLayerW_extract_aux {n N : ℕ} (hN : 2 * n - 1 ≤ N)
    {W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (T : Matrix (Fin N → Fin 2 × Fin 2) (Fin N → Fin 2 × Fin 2) ℂ)
    (hT_fix : ∀ s : Fin N, s.1 < 2 * n - 2 → FixesWire T s) (hT_le : IsContraction T)
    (c : Fin (n - 1)) :
    ∃ R : Matrix (Fin N → Fin 2 × Fin 2) (Fin N → Fin 2 × Fin 2) ℂ,
      adjGateList n 0 (by omega) (fun i ↦ W ⟨i.1, by omega⟩) * T =
        lift2 (adj_ne n 0 (by omega) c) (foldedTwoQubitGate (W ⟨c.1, by omega⟩)) * R ∧
      FixesWire R ⟨2 * c.1, by omega⟩ ∧ FixesWire R ⟨2 * c.1 + 1, by omega⟩ ∧
      IsContraction R := by
  let p : Fin (n - 1) → Fin N := fun i ↦ ⟨2 * i.1, by omega⟩
  let q : Fin (n - 1) → Fin N := fun i ↦ ⟨2 * i.1 + 1, by omega⟩
  obtain ⟨RW, hLW, hRW_fix, hRW_le⟩ := lift2_list_prod_extract p q (adj_ne n 0 (by omega))
    (fun i j h ↦ by have := Fin.val_ne_of_ne h; simp [p, q, Fin.ext_iff]; omega)
    (fun i ↦ foldedTwoQubitGate (W ⟨i.1, by omega⟩)) c
  refine ⟨RW * T, by rw [adjGateList_def, hLW, Matrix.mul_assoc],
    fixesWire_mul (hRW_fix _ fun i hi ↦ by
      have := Fin.val_ne_of_ne hi; simp [p, q, Fin.ext_iff]; omega) (hT_fix _ (by dsimp; omega)),
    fixesWire_mul (hRW_fix _ fun i hi ↦ by
      have := Fin.val_ne_of_ne hi; simp [p, q, Fin.ext_iff]; omega) (hT_fix _ (by dsimp; omega)),
    mulVec_contraction_mul
      (hRW_le fun i y ↦ (normSq_unitary (foldedTwoQubitGate_mem_unitaryGroup (hW _)) y).le) hT_le⟩

end Papers.arxiv_2402_19096
