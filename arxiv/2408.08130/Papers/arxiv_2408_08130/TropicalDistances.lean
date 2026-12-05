module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, Stéphane Mussard, Paola
   Ravelojaona, "Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production
   Technologies", arXiv:2408.08130, https://arxiv.org/abs/2408.08130. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08130.TropicalProduction

/-!
# Closed-Form Distance Functions and Max-Plus / Min-Plus Duality

Formalization of the closed-form input and output translation distance functions and the
Max-Plus / Min-Plus duality formulas in Section 5.2 of Walter Briec, Stéphane Mussard, and
Paola Ravelojaona, *Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of
Production Technologies* (`arXiv:2408.08130`, CC BY 4.0), in Lean under standard Lean axioms.

## Main declarations

- `tropBeta`, `tropBetaConj`: pairwise input difference minimum $\beta_{\bar k, k}$ and output
  difference minimum $\beta^c_{\bar k, k}$.
- `tropVRSMaxInputVal`, `tropVRSMaxOutputVal`, `tropCRSMaxVal`, `tropVRSMinInputVal`,
  `tropVRSMinOutputVal`, `tropCRSMinVal`: closed-form minimax values for Max-Plus and Min-Plus
  VRS/CRS translation distance functions.
- `transInput_tropVRSHullMax_eq`, `transOutput_tropVRSHullMax_eq`, `transInput_tropCRSHullMax_eq`,
  `transOutput_tropCRSHullMax_eq` (and `tropVRSTechMax`/`tropCRSTechMax` counterparts): closed-form
  input and output distance formulas for Max-Plus technologies.
- `transOutput_tropVRSHullMax_eq_transInput_tropVRSHullMin_negSwap` et al.: Max-Plus / Min-Plus
  input-output duality on VRS and CRS hulls.
- `transInput_tropVRSHullMin_eq`, `transOutput_tropVRSHullMin_eq`, `transInput_tropCRSHullMin_eq`,
  `transOutput_tropCRSHullMin_eq` (and `tropVRSTechMin`/`tropCRSTechMin` counterparts): closed-form
  input and output distance formulas for Min-Plus technologies.
- `counterexample_crsMax_input_ne_output`, `counterexample_crsMin_input_ne_output`,
  `counterexample_vrs_formula_nonneg`: explicit witnesses demonstrating that CRS input distance on
  $\mathbb{R}_+^{m+n}$-truncated technologies is capped by $\min_i x_{\bar k, i}$ and that
  Max-Plus/Min-Plus duality holds on the untruncated hulls with negated swapped data
  `negSwapData A`.

## Source correspondence

- §5.2 (`GaugeMaxPolyVRS`): `transInput_tropVRSHullMax_eq`, `transOutput_tropVRSHullMax_eq`,
  `transInput_tropCRSHullMax_eq`, `transOutput_tropCRSHullMax_eq`,
  `transInput_tropVRSTechMax_eq`, `transOutput_tropVRSTechMax_eq`,
  `transOutput_tropCRSTechMax_eq`, `transInput_tropCRSTechMax_eq`.
- §5.2 (`Formula` and CRS corollary):
  `transOutput_tropVRSHullMax_eq_transInput_tropVRSHullMin_negSwap`,
  `transInput_tropVRSHullMax_eq_transOutput_tropVRSHullMin_negSwap`,
  `transOutput_tropVRSHullMin_eq_transInput_tropVRSHullMax_negSwap`,
  `transInput_tropVRSHullMin_eq_transOutput_tropVRSHullMax_negSwap`,
  `transOutput_tropCRSHullMax_eq_transInput_tropCRSHullMin_negSwap`,
  `transInput_tropCRSHullMax_eq_transOutput_tropCRSHullMin_negSwap`,
  `transOutput_tropCRSHullMin_eq_transInput_tropCRSHullMax_negSwap`,
  `transInput_tropCRSHullMin_eq_transOutput_tropCRSHullMax_negSwap`.
- §5.2 (`GaugeMinPolyVRS`): `transInput_tropVRSHullMin_eq`, `transOutput_tropVRSHullMin_eq`,
  `transInput_tropCRSHullMin_eq`, `transOutput_tropCRSHullMin_eq`,
  `transInput_tropVRSTechMin_eq`, `transOutput_tropVRSTechMin_eq`,
  `transOutput_tropCRSTechMin_eq`, `transInput_tropCRSTechMin_eq`.

## Formalization notes

- §5.2 asserts $\mathbb{D}_{\mathrm{in}}(x_{\bar k}, y_{\bar k}, T_{\mathbb{Q}_{\pm\infty}, C}(A))
  = \mathbb{D}_{\mathrm{out}}(x_{\bar k}, y_{\bar k}, T_{\mathbb{Q}_{\pm\infty}, C}(A))$ for
  the $\mathbb{R}_+^d$-truncated CRS technologies; nonnegativity truncation caps
  $\mathbb{D}_{\mathrm{in}}$ at $\min_i x_{\bar k, i}$ (strictly smaller than
  $\mathbb{D}_{\mathrm{out}}$ in `counterexample_crsMax_input_ne_output` and
  `counterexample_crsMin_input_ne_output`), whereas equality holds on the untruncated CRS hulls.
- §5.2 defines $A^c = \{(y_k, x_k) : k \in [\ell]\} \subset \mathbb{R}_+^d$ and states the
  input/output duality formulas using $(-y_{\bar k}, -x_{\bar k})$ inside
  $T_{\mathbb{Q}_{\pm\infty}, \cdot}(A^c)$; because $T$ is truncated to $\mathbb{R}_+^d$ while
  the proof uses negated swapped points `(-y_k, -x_k)`, the duality identities hold on the
  untruncated hulls with `negSwapData A` (`counterexample_vrs_formula_nonneg`).
- §5.2 contains minor typographical slips in the displayed Min-Plus VRS formula
  (`$T_{\mathbb{Q}_{-\infty}, C}$` printed for `$T_{\mathbb{Q}_{-\infty}, V}$` and
  `$+x_{\bar k, ji} - y_{k, j} + \beta_{\bar k, k}$` printed for
  `$x_{\bar k, i} - x_{k, i} + \beta^c_{\bar k, k}$`).
-/

@[expose] public section

namespace Papers.arxiv_2408_08130

section TropicalDualityAndBeta

private lemma mem_tropVRSHullMax_local {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropVRSHullMax A ↔ ∃ t : Fin l → WithBot ℝ, (⨆ k, t k = (0 : WithBot ℝ)) ∧
      (∀ i, (⨆ k, t k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
      (∀ j, (p.2 j : WithBot ℝ) ≤ ⨆ k, t k + ((A k).2 j : WithBot ℝ)) := Iff.rfl

private lemma mem_tropCRSHullMax_local' {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropCRSHullMax A ↔ ∃ t : Fin l → WithBot ℝ, (∃ k, t k ≠ ⊥) ∧
      (∀ i, (⨆ k, t k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
      (∀ j, (p.2 j : WithBot ℝ) ≤ ⨆ k, t k + ((A k).2 j : WithBot ℝ)) := Iff.rfl

private lemma mem_tropVRSHullMin_local {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropVRSHullMin A ↔ ∃ t : Fin l → WithTop ℝ, (⨅ k, t k = (0 : WithTop ℝ)) ∧
      (∀ i, (⨅ k, t k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
      (∀ j, (p.2 j : WithTop ℝ) ≤ ⨅ k, t k + ((A k).2 j : WithTop ℝ)) := Iff.rfl

private lemma mem_tropCRSHullMin_local' {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropCRSHullMin A ↔ ∃ t : Fin l → WithTop ℝ, (∃ k, t k ≠ ⊤) ∧
      (∀ i, (⨅ k, t k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
      (∀ j, (p.2 j : WithTop ℝ) ≤ ⨅ k, t k + ((A k).2 j : WithTop ℝ)) := Iff.rfl

private def negBotTop' : WithBot ℝ → WithTop ℝ
  | ⊥ => ⊤
  | (r : ℝ) => ((-r : ℝ) : WithTop ℝ)

private def negTopBot' : WithTop ℝ → WithBot ℝ
  | ⊤ => ⊥
  | (r : ℝ) => ((-r : ℝ) : WithBot ℝ)

private lemma negBotTop'_coe (r : ℝ) : negBotTop' (r : WithBot ℝ) = ((-r : ℝ) : WithTop ℝ) := rfl
private lemma negTopBot'_coe (r : ℝ) : negTopBot' (r : WithTop ℝ) = ((-r : ℝ) : WithBot ℝ) := rfl

private lemma negTopBot'_negBotTop' (w : WithBot ℝ) : negTopBot' (negBotTop' w) = w := by
  cases w using WithBot.recBotCoe with
  | bot => rfl | coe r => rw [negBotTop'_coe, negTopBot'_coe, neg_neg]

private lemma negBotTop'_negTopBot' (w : WithTop ℝ) : negBotTop' (negTopBot' w) = w := by
  cases w using WithTop.recTopCoe with
  | top => rfl | coe r => rw [negTopBot'_coe, negBotTop'_coe, neg_neg]

private lemma negBotTop'_le_iff {a b : WithBot ℝ} : negBotTop' b ≤ negBotTop' a ↔ a ≤ b := by
  cases a using WithBot.recBotCoe with
  | bot => cases b using WithBot.recBotCoe <;> simp [negBotTop']
  | coe r =>
    cases b using WithBot.recBotCoe with
    | bot => simp [negBotTop']
    | coe s => rw [negBotTop'_coe, negBotTop'_coe, WithTop.coe_le_coe, WithBot.coe_le_coe,
        neg_le_neg_iff]

private lemma negBotTop'_add_coe (t : WithBot ℝ) (a : ℝ) :
    negBotTop' (t + (a : WithBot ℝ)) = negBotTop' t + ((-a : ℝ) : WithTop ℝ) := by
  cases t using WithBot.recBotCoe with
  | bot => rfl
  | coe r =>
    rw [← WithBot.coe_add, negBotTop'_coe, negBotTop'_coe, ← WithTop.coe_add, neg_add_rev, add_comm]

private lemma negBotTop'_iSup_fin {l : ℕ} (hl : 0 < l) (f : Fin l → WithBot ℝ) :
    negBotTop' (⨆ k, f k) = ⨅ k, negBotTop' (f k) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := f)
  refine le_antisymm (le_ciInf fun k ↦ negBotTop'_le_iff.mpr
    (le_ciSup (Set.finite_range f).bddAbove k)) ?_
  rw [← hk₀]; exact ciInf_le (Set.finite_range fun k ↦ negBotTop' (f k)).bddBelow k₀

private lemma negTopBot'_ineqs_iff {l m n : ℕ} (hl : 0 < l)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (t : Fin l → WithTop ℝ) :
    ((∀ i, (⨅ k, t k + ((A k).1 i : WithTop ℝ)) ≤ (x i : WithTop ℝ)) ∧
      (∀ j, (y j : WithTop ℝ) ≤ ⨅ k, t k + ((A k).2 j : WithTop ℝ))) ↔
    ((∀ j, (⨆ k, negTopBot' (t k) + ((-(A k).2 j : ℝ) : WithBot ℝ)) ≤
        ((-y j : ℝ) : WithBot ℝ)) ∧
      (∀ i, ((-x i : ℝ) : WithBot ℝ) ≤
        ⨆ k, negTopBot' (t k) + ((-(A k).1 i : ℝ) : WithBot ℝ))) := by
  have h1 : ∀ (a : Fin l → ℝ) (z : ℝ), (z : WithTop ℝ) ≤ ⨅ k, t k + (a k : WithTop ℝ) ↔
      (⨆ k, negTopBot' (t k) + ((-a k : ℝ) : WithBot ℝ)) ≤ ((-z : ℝ) : WithBot ℝ) := fun a z ↦ by
    rw [← negBotTop'_le_iff, negBotTop'_iSup_fin hl]
    simp_rw [negBotTop'_add_coe, negBotTop'_negTopBot', neg_neg, negBotTop'_coe, neg_neg]
  have h2 : ∀ (a : Fin l → ℝ) (z : ℝ), (⨅ k, t k + (a k : WithTop ℝ)) ≤ (z : WithTop ℝ) ↔
      ((-z : ℝ) : WithBot ℝ) ≤ ⨆ k, negTopBot' (t k) + ((-a k : ℝ) : WithBot ℝ) := fun a z ↦ by
    rw [← negBotTop'_le_iff, negBotTop'_iSup_fin hl]
    simp_rw [negBotTop'_add_coe, negBotTop'_negTopBot', neg_neg, negBotTop'_coe, neg_neg]
  exact ⟨fun ⟨hle, hge⟩ ↦ ⟨fun j ↦ (h1 _ _).mp (hge j), fun i ↦ (h2 _ _).mp (hle i)⟩,
    fun ⟨hj, hi⟩ ↦ ⟨fun i ↦ (h2 _ _).mpr (hi i), fun j ↦ (h1 _ _).mpr (hj j)⟩⟩

@[simp, grind =] theorem negSwapData_negSwapData {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : negSwapData (negSwapData A) = A := by
  ext k <;> simp [negSwapData_apply]

private lemma mem_tropVRSTechMax_inter_local {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropVRSTechMax A ↔ p ∈ tropVRSHullMax A ∧ p.1 ∈ nonnegOrthant m ∧
      p.2 ∈ nonnegOrthant n := Iff.rfl

private lemma mem_tropCRSTechMax_inter_local {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropCRSTechMax A ↔ p ∈ tropCRSHullMax A ∧ p.1 ∈ nonnegOrthant m ∧
      p.2 ∈ nonnegOrthant n := Iff.rfl

private lemma mem_tropVRSTechMin_inter_local {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropVRSTechMin A ↔ p ∈ tropVRSHullMin A ∧ p.1 ∈ nonnegOrthant m ∧
      p.2 ∈ nonnegOrthant n := Iff.rfl

private lemma mem_tropCRSTechMin_inter_local {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropCRSTechMin A ↔ p ∈ tropCRSHullMin A ∧ p.1 ∈ nonnegOrthant m ∧
      p.2 ∈ nonnegOrthant n := Iff.rfl

/-- Max-Plus / Min-Plus VRS hull duality under `negSwapData`. -/
theorem mem_tropVRSHullMin_iff_mem_tropVRSHullMax_negSwap {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ} :
    (x, y) ∈ tropVRSHullMin A ↔ (-y, -x) ∈ tropVRSHullMax (negSwapData A) := by
  rw [mem_tropVRSHullMin_local, mem_tropVRSHullMax_local]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · constructor <;> rintro ⟨_, ht, _⟩ <;> simp at ht
  · constructor
    · rintro ⟨t, ht0, hle, hge⟩
      refine ⟨fun k ↦ negTopBot' (t k), ?_, ((negTopBot'_ineqs_iff hl t).mp ⟨hle, hge⟩).1,
        ((negTopBot'_ineqs_iff hl t).mp ⟨hle, hge⟩).2⟩
      have h0 : negBotTop' (⨆ k, negTopBot' (t k)) = 0 := by
        rw [negBotTop'_iSup_fin hl]; simp_rw [negBotTop'_negTopBot']; exact ht0
      cases hz : ⨆ k, negTopBot' (t k) using WithBot.recBotCoe with
      | bot => simp [hz, negBotTop'] at h0
      | coe r =>
        rw [hz, negBotTop'_coe, ← WithTop.coe_zero, WithTop.coe_eq_coe, neg_eq_zero] at h0
        simp [h0]
    · rintro ⟨t, ht0, hle, hge⟩
      have hin := (@negTopBot'_ineqs_iff l m n hl A x y (fun k ↦ negBotTop' (t k))).mpr
        ⟨fun j ↦ by simp_rw [negTopBot'_negBotTop']; exact hle j,
         fun i ↦ by simp_rw [negTopBot'_negBotTop']; exact hge i⟩
      refine ⟨fun k ↦ negBotTop' (t k), ?_, hin.1, hin.2⟩
      rw [← negBotTop'_iSup_fin hl, ht0, ← WithBot.coe_zero, negBotTop'_coe, neg_zero,
        WithTop.coe_zero]

/-- Max-Plus / Min-Plus CRS hull duality under `negSwapData`. -/
theorem mem_tropCRSHullMin_iff_mem_tropCRSHullMax_negSwap {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ} :
    (x, y) ∈ tropCRSHullMin A ↔ (-y, -x) ∈ tropCRSHullMax (negSwapData A) := by
  rw [mem_tropCRSHullMin_local', mem_tropCRSHullMax_local']
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · constructor <;> rintro ⟨_, ⟨k, _⟩, _⟩ <;> exact Fin.elim0 k
  · constructor
    · rintro ⟨t, ⟨k₀, hk₀⟩, hle, hge⟩
      refine ⟨fun k ↦ negTopBot' (t k), ⟨k₀, by cases h : t k₀ using WithTop.recTopCoe with
        | top => exact absurd h hk₀ | coe _ => simp [h, negTopBot'_coe]⟩,
        ((negTopBot'_ineqs_iff hl t).mp ⟨hle, hge⟩).1,
        ((negTopBot'_ineqs_iff hl t).mp ⟨hle, hge⟩).2⟩
    · rintro ⟨t, ⟨k₀, hk₀⟩, hle, hge⟩
      have hin := (@negTopBot'_ineqs_iff l m n hl A x y (fun k ↦ negBotTop' (t k))).mpr
        ⟨fun j ↦ by simp_rw [negTopBot'_negBotTop']; exact hle j,
         fun i ↦ by simp_rw [negTopBot'_negBotTop']; exact hge i⟩
      exact ⟨fun k ↦ negBotTop' (t k), ⟨k₀, by cases h : t k₀ using WithBot.recBotCoe with
        | bot => exact absurd h hk₀ | coe _ => simp [h, negBotTop'_coe]⟩, hin.1, hin.2⟩

theorem mem_tropVRSHullMax_iff_mem_tropVRSHullMin_negSwap {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ} :
    (x, y) ∈ tropVRSHullMax A ↔ (-y, -x) ∈ tropVRSHullMin (negSwapData A) := by
  simpa using (mem_tropVRSHullMin_iff_mem_tropVRSHullMax_negSwap
    (A := negSwapData A) (x := -y) (y := -x)).symm

theorem mem_tropCRSHullMax_iff_mem_tropCRSHullMin_negSwap {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ} :
    (x, y) ∈ tropCRSHullMax A ↔ (-y, -x) ∈ tropCRSHullMin (negSwapData A) := by
  simpa using (mem_tropCRSHullMin_iff_mem_tropCRSHullMax_negSwap
    (A := negSwapData A) (x := -y) (y := -x)).symm

/-- Pairwise input difference minimum $\beta_{\bar k, k} = \min_{i=1,\dots,m} (x_{\bar k, i} -
x_{k, i})$. -/
noncomputable def tropBeta {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (k₁ k₂ : Fin l) : ℝ := ⨅ i : Fin m, (A k₁).1 i - (A k₂).1 i
theorem tropBeta_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (k₁ k₂ : Fin l) :
    tropBeta A k₁ k₂ = ⨅ i : Fin m, (A k₁).1 i - (A k₂).1 i := rfl

/-- Pairwise output difference minimum $\beta^c_{\bar k, k} = \min_{j=1,\dots,n} (y_{k, j} -
y_{\bar k, j})$. -/
noncomputable def tropBetaConj {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (k₁ k₂ : Fin l) : ℝ := ⨅ j : Fin n, (A k₂).2 j - (A k₁).2 j
theorem tropBetaConj_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (k₁ k₂ : Fin l) :
    tropBetaConj A k₁ k₂ = ⨅ j : Fin n, (A k₂).2 j - (A k₁).2 j := rfl

@[simp, grind =] theorem tropBeta_self {l m n : ℕ} (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (k : Fin l) : tropBeta A k k = 0 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  simp [tropBeta]

@[simp, grind =] theorem tropBetaConj_self {l m n : ℕ} (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (k : Fin l) : tropBetaConj A k k = 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simp [tropBetaConj]

@[simp, grind =] theorem tropBeta_negSwapData {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (k₁ k₂ : Fin l) :
    tropBeta (negSwapData A) k₁ k₂ = tropBetaConj A k₁ k₂ := by
  simp only [tropBeta, tropBetaConj, negSwapData_apply, Pi.neg_apply]
  congr 1; ext j; ring

@[simp, grind =] theorem tropBetaConj_negSwapData {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (k₁ k₂ : Fin l) :
    tropBetaConj (negSwapData A) k₁ k₂ = tropBeta A k₁ k₂ := by
  simp only [tropBeta, tropBetaConj, negSwapData_apply, Pi.neg_apply]
  congr 1; ext i; ring

private lemma tropBeta_le_ciInf_fst {l m n : ℕ} (hm : 1 ≤ m)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} (hA : ∀ k, (A k).1 ∈ nonnegOrthant m)
    (kbar k : Fin l) : tropBeta A kbar k ≤ ⨅ i : Fin m, (A kbar).1 i := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine le_ciInf fun i ↦ (ciInf_le (Set.finite_range
    fun i' : Fin m ↦ (A kbar).1 i' - (A k).1 i').bddBelow i).trans ?_
  linarith [hA k i]

end TropicalDualityAndBeta

section ClosedFormDistanceFormulas

/-- Closed-form input distance value for Max-Plus VRS technologies at unit $\bar k$. -/
noncomputable def tropVRSMaxInputVal {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) : ℝ :=
  min (⨅ j : Fin n, ⨆ k : {k : Fin l // (A kbar).2 j ≤ (A k).2 j},
      -(A kbar).2 j + (A k.1).2 j + tropBeta A kbar k.1)
    (⨆ k : Fin l, tropBeta A kbar k)

theorem tropVRSMaxInputVal_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) :
    tropVRSMaxInputVal A kbar = min (⨅ j : Fin n, ⨆ k : {k : Fin l // (A kbar).2 j ≤ (A k).2 j},
      -(A kbar).2 j + (A k.1).2 j + tropBeta A kbar k.1)
      (⨆ k : Fin l, tropBeta A kbar k) := rfl

/-- Closed-form output distance value for Max-Plus VRS technologies at unit $\bar k$. -/
noncomputable def tropVRSMaxOutputVal {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) : ℝ :=
  ⨅ j : Fin n, ⨆ k : Fin l, -(A kbar).2 j + (A k).2 j + min (tropBeta A kbar k) 0

theorem tropVRSMaxOutputVal_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) :
    tropVRSMaxOutputVal A kbar = ⨅ j : Fin n, ⨆ k : Fin l,
      -(A kbar).2 j + (A k).2 j + min (tropBeta A kbar k) 0 := rfl

/-- Closed-form input/output distance value for Max-Plus CRS technologies at unit $\bar k$. -/
noncomputable def tropCRSMaxVal {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) : ℝ :=
  ⨅ j : Fin n, ⨆ k : Fin l, -(A kbar).2 j + (A k).2 j + tropBeta A kbar k

theorem tropCRSMaxVal_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    tropCRSMaxVal A kbar = ⨅ j : Fin n, ⨆ k : Fin l,
      -(A kbar).2 j + (A k).2 j + tropBeta A kbar k := rfl

/-- Closed-form input distance value for Min-Plus VRS technologies at unit $\bar k$. -/
noncomputable def tropVRSMinInputVal {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) : ℝ :=
  ⨅ i : Fin m, ⨆ k : Fin l, (A kbar).1 i - (A k).1 i + min (tropBetaConj A kbar k) 0

theorem tropVRSMinInputVal_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) :
    tropVRSMinInputVal A kbar = ⨅ i : Fin m, ⨆ k : Fin l,
      (A kbar).1 i - (A k).1 i + min (tropBetaConj A kbar k) 0 := rfl

/-- Closed-form output distance value for Min-Plus VRS technologies at unit $\bar k$. -/
noncomputable def tropVRSMinOutputVal {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) : ℝ :=
  min (⨅ i : Fin m, ⨆ k : {k : Fin l // (A k).1 i ≤ (A kbar).1 i},
      (A kbar).1 i - (A k.1).1 i + tropBetaConj A kbar k.1)
    (⨆ k : Fin l, tropBetaConj A kbar k)

theorem tropVRSMinOutputVal_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) :
    tropVRSMinOutputVal A kbar = min (⨅ i : Fin m,
      ⨆ k : {k : Fin l // (A k).1 i ≤ (A kbar).1 i},
        (A kbar).1 i - (A k.1).1 i + tropBetaConj A kbar k.1)
      (⨆ k : Fin l, tropBetaConj A kbar k) := rfl

/-- Closed-form input/output distance value for Min-Plus CRS technologies at unit $\bar k$. -/
noncomputable def tropCRSMinVal {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) : ℝ :=
  ⨅ i : Fin m, ⨆ k : Fin l, (A kbar).1 i - (A k).1 i + tropBetaConj A kbar k

theorem tropCRSMinVal_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    tropCRSMinVal A kbar = ⨅ i : Fin m, ⨆ k : Fin l,
      (A kbar).1 i - (A k).1 i + tropBetaConj A kbar k := rfl

theorem tropVRSMinInputVal_eq_tropVRSMaxOutputVal_negSwap {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    tropVRSMinInputVal A kbar = tropVRSMaxOutputVal (negSwapData A) kbar := by
  simp only [tropVRSMinInputVal, tropVRSMaxOutputVal, negSwapData_apply, Pi.neg_apply,
    tropBeta_negSwapData]
  congr 1; ext i; congr 1; ext k; ring

theorem tropVRSMinOutputVal_eq_tropVRSMaxInputVal_negSwap {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    tropVRSMinOutputVal A kbar = tropVRSMaxInputVal (negSwapData A) kbar := by
  simp only [tropVRSMinOutputVal, tropVRSMaxInputVal, negSwapData_apply, Pi.neg_apply,
    tropBeta_negSwapData]
  congr 1
  · congr 1; ext i
    have : Nonempty {k : Fin l // (A k).1 i ≤ (A kbar).1 i} := ⟨⟨kbar, le_rfl⟩⟩
    have : Nonempty {k : Fin l // -(A kbar).1 i ≤ -(A k).1 i} := ⟨⟨kbar, le_rfl⟩⟩
    refine le_antisymm (ciSup_le fun k ↦ ?_) (ciSup_le fun k ↦ ?_)
    · have hk' : -(A kbar).1 i ≤ -(A k.1).1 i := neg_le_neg k.2
      have hle := le_ciSup (Set.finite_range fun k' : {k : Fin l // -(A kbar).1 i ≤ -(A k).1 i} ↦
        -(-(A kbar).1 i) + -(A k'.1).1 i + tropBetaConj A kbar k'.1).bddAbove ⟨k.1, hk'⟩
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hle
    · have hk' : (A k.1).1 i ≤ (A kbar).1 i := neg_le_neg_iff.mp k.2
      have hle := le_ciSup (Set.finite_range fun k' : {k : Fin l // (A k).1 i ≤ (A kbar).1 i} ↦
        (A kbar).1 i - (A k'.1).1 i + tropBetaConj A kbar k'.1).bddAbove ⟨k.1, hk'⟩
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hle

theorem tropCRSMinVal_eq_tropCRSMaxVal_negSwap {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    tropCRSMinVal A kbar = tropCRSMaxVal (negSwapData A) kbar := by
  simp only [tropCRSMinVal, tropCRSMaxVal, negSwapData_apply, Pi.neg_apply, tropBeta_negSwapData]
  congr 1; ext i; congr 1; ext k; ring

private lemma ereal_sSup_eq_coe_of_le_iff {P : ℝ → Prop} {v : ℝ} (hiff : ∀ d : ℝ, P d ↔ d ≤ v) :
    sSup {x : EReal | ∃ d : ℝ, x = (d : EReal) ∧ P d} = (v : EReal) :=
  le_antisymm (sSup_le fun _ ⟨d, hx, hPd⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ((hiff d).mp hPd))
    (le_sSup ⟨v, rfl, (hiff v).mpr le_rfl⟩)

private lemma coe_ciSup_fin_withBot_dist {l : ℕ} (hl : 0 < l) (f : Fin l → ℝ) :
    ((⨆ k, f k : ℝ) : WithBot ℝ) = ⨆ k, (f k : WithBot ℝ) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := f)
  let g : Fin l → WithBot ℝ := fun k ↦ (f k : WithBot ℝ)
  exact le_antisymm (by rw [← hk₀]; exact le_ciSup (Set.finite_range g).bddAbove k₀)
    (ciSup_le fun k ↦ WithBot.coe_le_coe.mpr (le_ciSup (Set.finite_range f).bddAbove k))

private lemma mem_tropCRSHullMax_iff_real_dist {l m n : ℕ} (hl : 0 < l) (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    p ∈ tropCRSHullMax A ↔
      ∀ j : Fin n, p.2 j ≤ ⨆ k : Fin l, (⨅ i : Fin m, p.1 i - (A k).1 i) + (A k).2 j := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [mem_tropCRSHullMax_local']; constructor
  · rintro ⟨t, _, hle, hge⟩ j
    have htk_le : ∀ k, t k ≤ ((⨅ i : Fin m, p.1 i - (A k).1 i : ℝ) : WithBot ℝ) := fun k ↦ by
      cases hk : t k using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe r =>
        rw [WithBot.coe_le_coe]; refine le_ciInf fun i ↦ ?_
        have hi := (le_ciSup (Set.finite_range fun k' ↦ t k' + ((A k').1 i : WithBot ℝ)).bddAbove
          k).trans (hle i)
        rw [hk, ← WithBot.coe_add, WithBot.coe_le_coe] at hi; linarith
    have hgj : (p.2 j : WithBot ℝ) ≤
        ((⨆ k : Fin l, (⨅ i : Fin m, p.1 i - (A k).1 i) + (A k).2 j : ℝ) : WithBot ℝ) := by
      rw [coe_ciSup_fin_withBot_dist hl]
      refine (hge j).trans (ciSup_le fun k ↦ (add_le_add_left (htk_le k) _).trans ?_)
      rw [← WithBot.coe_add]
      exact le_ciSup (Set.finite_range fun k' : Fin l ↦
        (((⨅ i : Fin m, p.1 i - (A k').1 i) + (A k').2 j : ℝ) : WithBot ℝ)).bddAbove k
    exact WithBot.coe_le_coe.mp hgj
  · intro hge
    let t : Fin l → WithBot ℝ := fun k ↦ ((⨅ i : Fin m, p.1 i - (A k).1 i : ℝ) : WithBot ℝ)
    refine ⟨t, ⟨⟨0, hl⟩, WithBot.coe_ne_bot⟩, fun i ↦ ciSup_le fun k ↦ ?_, fun j ↦ ?_⟩
    · rw [← WithBot.coe_add, WithBot.coe_le_coe]
      linarith [ciInf_le (Set.finite_range fun i' : Fin m ↦ p.1 i' - (A k).1 i').bddBelow i]
    · simp_rw [t, ← WithBot.coe_add, ← coe_ciSup_fin_withBot_dist hl, WithBot.coe_le_coe]
      exact hge j

theorem tropVRSMaxInputVal_le_ciInf_fst {l m n : ℕ} (hm : 1 ≤ m)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} (hA : ∀ k, (A k).1 ∈ nonnegOrthant m)
    (kbar : Fin l) : tropVRSMaxInputVal A kbar ≤ ⨅ i : Fin m, (A kbar).1 i := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  exact (min_le_right _ _).trans (ciSup_le fun k ↦ tropBeta_le_ciInf_fst hm hA kbar k)

theorem tropVRSMinInputVal_le_ciInf_fst {l m n : ℕ} (hm : 1 ≤ m)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} (hA : ∀ k, (A k).1 ∈ nonnegOrthant m)
    (kbar : Fin l) : tropVRSMinInputVal A kbar ≤ ⨅ i : Fin m, (A kbar).1 i := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine le_ciInf fun i ↦ (ciInf_le (Set.finite_range fun i' : Fin m ↦
    ⨆ k : Fin l, (A kbar).1 i' - (A k).1 i' + min (tropBetaConj A kbar k) 0).bddBelow i).trans ?_
  refine ciSup_le fun k ↦ ?_
  linarith [hA k i, min_le_right (tropBetaConj A kbar k) 0]

theorem zero_le_tropVRSMaxOutputVal {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    0 ≤ tropVRSMaxOutputVal A kbar := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine le_ciInf fun j ↦ ?_
  have hk := le_ciSup (Set.finite_range
    fun k : Fin l ↦ -(A kbar).2 j + (A k).2 j + min (tropBeta A kbar k) 0).bddAbove kbar
  simpa [tropBeta_self hm] using hk

theorem zero_le_tropCRSMaxVal {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) : 0 ≤ tropCRSMaxVal A kbar := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine le_ciInf fun j ↦ ?_
  have hk := le_ciSup (Set.finite_range
    fun k : Fin l ↦ -(A kbar).2 j + (A k).2 j + tropBeta A kbar k).bddAbove kbar
  simpa [tropBeta_self hm] using hk

theorem zero_le_tropVRSMinOutputVal {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    0 ≤ tropVRSMinOutputVal A kbar := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine le_min (le_ciInf fun i ↦ ?_) ?_
  · let k₀ : {k : Fin l // (A k).1 i ≤ (A kbar).1 i} := ⟨kbar, le_rfl⟩
    have hk := le_ciSup (Set.finite_range
      fun k : {k : Fin l // (A k).1 i ≤ (A kbar).1 i} ↦
        (A kbar).1 i - (A k.1).1 i + tropBetaConj A kbar k.1).bddAbove k₀
    simpa [k₀, tropBetaConj_self hn] using hk
  · have hk := le_ciSup (Set.finite_range fun k : Fin l ↦ tropBetaConj A kbar k).bddAbove kbar
    simpa [tropBetaConj_self hn] using hk

theorem zero_le_tropCRSMinVal {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) : 0 ≤ tropCRSMinVal A kbar := by
  rw [tropCRSMinVal_eq_tropCRSMaxVal_negSwap]; exact zero_le_tropCRSMaxVal hn hm _ kbar

/-- Exact shift characterization for Max-Plus VRS input distance on the hull. -/
theorem mem_tropVRSHullMax_inputShift_iff {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) (delta : ℝ) :
    ((fun i ↦ (A kbar).1 i - delta), (A kbar).2) ∈ tropVRSHullMax A ↔
      delta ≤ tropVRSMaxInputVal A kbar := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [mem_tropVRSHullMax_local]; constructor
  · rintro ⟨t, ht0, hle, hge⟩
    have htle : ∀ k, t k ≤ (0 : WithBot ℝ) := fun k ↦
      ht0 ▸ le_ciSup (Set.finite_range t).bddAbove k
    refine le_min (le_ciInf fun j ↦ ?_) ?_
    · obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ t k + ((A k).2 j : WithBot ℝ))
      have hgej : ((A kbar).2 j : WithBot ℝ) ≤ t k₁ + ((A k₁).2 j : WithBot ℝ) :=
        (hge j).trans_eq hk₁.symm
      have htk₁ : t k₁ ≠ ⊥ := fun hb ↦ by simp [hb] at hgej
      lift t k₁ to ℝ using htk₁ with r hr
      have hr0 : r ≤ 0 := WithBot.coe_le_coe.mp (hr ▸ htle k₁)
      rw [← WithBot.coe_add, WithBot.coe_le_coe] at hgej
      have hsub : (A kbar).2 j ≤ (A k₁).2 j := by linarith
      have hr_delta : r + delta ≤ tropBeta A kbar k₁ := le_ciInf fun i ↦ by
        have hi := (le_ciSup (Set.finite_range
          fun k' ↦ t k' + ((A k').1 i : WithBot ℝ)).bddAbove k₁).trans (hle i)
        rw [← hr, ← WithBot.coe_add, WithBot.coe_le_coe] at hi; linarith
      have hbd : delta ≤ -(A kbar).2 j + (A k₁).2 j + tropBeta A kbar k₁ := by linarith
      exact hbd.trans (le_ciSup (Set.finite_range
        fun k : {k : Fin l // (A kbar).2 j ≤ (A k).2 j} ↦
          -(A kbar).2 j + (A k.1).2 j + tropBeta A kbar k.1).bddAbove ⟨k₁, hsub⟩)
    · obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := t)
      have htk₀ : t k₀ = 0 := hk₀.trans ht0
      have hbd : delta ≤ tropBeta A kbar k₀ := le_ciInf fun i ↦ by
        have hi := (le_ciSup (Set.finite_range
          fun k' ↦ t k' + ((A k').1 i : WithBot ℝ)).bddAbove k₀).trans (hle i)
        rw [htk₀, zero_add, WithBot.coe_le_coe] at hi; linarith
      exact hbd.trans (le_ciSup (Set.finite_range fun k ↦ tropBeta A kbar k).bddAbove k₀)
  · intro hdelta
    have h1 : ∀ j : Fin n, delta ≤ ⨆ k : {k : Fin l // (A kbar).2 j ≤ (A k).2 j},
        -(A kbar).2 j + (A k.1).2 j + tropBeta A kbar k.1 := fun j ↦
      (hdelta.trans (min_le_left _ _)).trans (ciInf_le (Set.finite_range fun j' : Fin n ↦
        ⨆ k : {k : Fin l // (A kbar).2 j' ≤ (A k).2 j'},
          -(A kbar).2 j' + (A k.1).2 j' + tropBeta A kbar k.1).bddBelow j)
    have h2 : delta ≤ ⨆ k : Fin l, tropBeta A kbar k := hdelta.trans (min_le_right _ _)
    let t : Fin l → WithBot ℝ := fun k ↦ ((min 0 (tropBeta A kbar k - delta) : ℝ) : WithBot ℝ)
    refine ⟨t, ?_, fun i ↦ ciSup_le fun k ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ tropBeta A kbar k)
      have htk₀ : t k₀ = (0 : WithBot ℝ) := by
        dsimp only [t]; rw [min_eq_left (sub_nonneg.mpr (h2.trans_eq hk₀.symm)), WithBot.coe_zero]
      exact le_antisymm (ciSup_le fun k ↦ WithBot.coe_le_coe.mpr (min_le_left _ _))
        (htk₀ ▸ le_ciSup (Set.finite_range t).bddAbove k₀)
    · rw [← WithBot.coe_add, WithBot.coe_le_coe]
      have hbi : tropBeta A kbar k ≤ (A kbar).1 i - (A k).1 i :=
        ciInf_le (Set.finite_range fun i' : Fin m ↦ (A kbar).1 i' - (A k).1 i').bddBelow i
      linarith [min_le_right 0 (tropBeta A kbar k - delta)]
    · have : Nonempty {k : Fin l // (A kbar).2 j ≤ (A k).2 j} := ⟨⟨kbar, le_rfl⟩⟩
      obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite (f := fun k : {k : Fin l // (A kbar).2 j ≤
        (A k).2 j} ↦ -(A kbar).2 j + (A k.1).2 j + tropBeta A kbar k.1)
      have hbd : delta ≤ -(A kbar).2 j + (A k₁.1).2 j + tropBeta A kbar k₁.1 :=
        (h1 j).trans_eq hk₁.symm
      have hle_k₁ : ((A kbar).2 j : WithBot ℝ) ≤ t k₁.1 + ((A k₁.1).2 j : WithBot ℝ) := by
        dsimp only [t]
        have hk12 : (A kbar).2 j ≤ (A k₁.1).2 j := k₁.2
        rcases min_cases (0 : ℝ) (tropBeta A kbar k₁.1 - delta) with ⟨hm0, _⟩ | ⟨hm0, _⟩
        · rw [hm0]; exact_mod_cast (by linarith : (A kbar).2 j ≤ 0 + (A k₁.1).2 j)
        · rw [hm0]; exact_mod_cast (by linarith :
            (A kbar).2 j ≤ (tropBeta A kbar k₁.1 - delta) + (A k₁.1).2 j)
      exact hle_k₁.trans (le_ciSup (Set.finite_range
        fun k ↦ t k + ((A k).2 j : WithBot ℝ)).bddAbove k₁.1)

/-- Exact shift characterization for Max-Plus VRS output distance on the hull. -/
theorem mem_tropVRSHullMax_outputShift_iff {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) (delta : ℝ) :
    ((A kbar).1, (fun j ↦ (A kbar).2 j + delta)) ∈ tropVRSHullMax A ↔
      delta ≤ tropVRSMaxOutputVal A kbar := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [mem_tropVRSHullMax_local]; constructor
  · rintro ⟨t, ht0, hle, hge⟩
    have htle : ∀ k, t k ≤ (0 : WithBot ℝ) := fun k ↦
      ht0 ▸ le_ciSup (Set.finite_range t).bddAbove k
    refine le_ciInf fun j ↦ ?_
    obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ t k + ((A k).2 j : WithBot ℝ))
    have hgej : ((A kbar).2 j + delta : WithBot ℝ) ≤ t k₁ + ((A k₁).2 j : WithBot ℝ) :=
      (hge j).trans_eq hk₁.symm
    have htk₁ : t k₁ ≠ ⊥ := fun hb ↦ by simp [hb] at hgej
    lift t k₁ to ℝ using htk₁ with r hr
    have hr0 : r ≤ 0 := WithBot.coe_le_coe.mp (hr ▸ htle k₁)
    have hrb : r ≤ tropBeta A kbar k₁ := le_ciInf fun i ↦ by
      have hi := (le_ciSup (Set.finite_range
        fun k' ↦ t k' + ((A k').1 i : WithBot ℝ)).bddAbove k₁).trans (hle i)
      rw [← hr] at hi
      have hi' : r + (A k₁).1 i ≤ (A kbar).1 i := by exact_mod_cast hi
      linarith
    have hgej' : (A kbar).2 j + delta ≤ r + (A k₁).2 j := by exact_mod_cast hgej
    have hbd : delta ≤ -(A kbar).2 j + (A k₁).2 j + min (tropBeta A kbar k₁) 0 := by
      linarith [le_min hrb hr0]
    exact hbd.trans (le_ciSup (Set.finite_range
      fun k : Fin l ↦ -(A kbar).2 j + (A k).2 j + min (tropBeta A kbar k) 0).bddAbove k₁)
  · intro hdelta
    let t : Fin l → WithBot ℝ := fun k ↦ ((min (tropBeta A kbar k) 0 : ℝ) : WithBot ℝ)
    refine ⟨t, ?_, fun i ↦ ciSup_le fun k ↦ ?_, fun j ↦ ?_⟩
    · have htkbar : t kbar = 0 := by dsimp only [t]; simp [tropBeta_self hm]
      exact le_antisymm (ciSup_le fun k ↦ WithBot.coe_le_coe.mpr (min_le_right _ _))
        (htkbar ▸ le_ciSup (Set.finite_range t).bddAbove kbar)
    · rw [← WithBot.coe_add, WithBot.coe_le_coe]
      have hbi : tropBeta A kbar k ≤ (A kbar).1 i - (A k).1 i :=
        ciInf_le (Set.finite_range fun i' : Fin m ↦ (A kbar).1 i' - (A k).1 i').bddBelow i
      linarith [min_le_left (tropBeta A kbar k) 0]
    · obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite
        (f := fun k : Fin l ↦ -(A kbar).2 j + (A k).2 j + min (tropBeta A kbar k) 0)
      have hbd : delta ≤ -(A kbar).2 j + (A k₁).2 j + min (tropBeta A kbar k₁) 0 :=
        (hdelta.trans (ciInf_le (Set.finite_range fun j' : Fin n ↦ ⨆ k : Fin l,
          -(A kbar).2 j' + (A k).2 j' + min (tropBeta A kbar k) 0).bddBelow j)).trans_eq hk₁.symm
      have hle_k₁ : ((A kbar).2 j + delta : WithBot ℝ) ≤ t k₁ + ((A k₁).2 j : WithBot ℝ) := by
        dsimp only [t]; exact_mod_cast (by linarith : (A kbar).2 j + delta ≤
          min (tropBeta A kbar k₁) 0 + (A k₁).2 j)
      exact hle_k₁.trans (le_ciSup (Set.finite_range
        fun k ↦ t k + ((A k).2 j : WithBot ℝ)).bddAbove k₁)

/-- Exact shift characterization for Max-Plus CRS output distance on the hull. -/
theorem mem_tropCRSHullMax_outputShift_iff {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) (delta : ℝ) :
    ((A kbar).1, (fun j ↦ (A kbar).2 j + delta)) ∈ tropCRSHullMax A ↔
      delta ≤ tropCRSMaxVal A kbar := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hl : 0 < l := Fin.pos_iff_nonempty.mpr ⟨kbar⟩
  rw [mem_tropCRSHullMax_iff_real_dist hl hm]
  constructor
  · intro h; refine le_ciInf fun j ↦ ?_
    obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite
      (f := fun k : Fin l ↦ tropBeta A kbar k + (A k).2 j)
    have hbd : (A kbar).2 j + delta ≤ tropBeta A kbar k₁ + (A k₁).2 j := (h j).trans_eq hk₁.symm
    exact (by linarith : delta ≤ -(A kbar).2 j + (A k₁).2 j + tropBeta A kbar k₁).trans
      (le_ciSup (Set.finite_range
        fun k : Fin l ↦ -(A kbar).2 j + (A k).2 j + tropBeta A kbar k).bddAbove k₁)
  · intro hdelta j
    obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite
      (f := fun k : Fin l ↦ -(A kbar).2 j + (A k).2 j + tropBeta A kbar k)
    have hbd : delta ≤ -(A kbar).2 j + (A k₁).2 j + tropBeta A kbar k₁ :=
      (hdelta.trans (ciInf_le (Set.finite_range fun j' : Fin n ↦ ⨆ k : Fin l,
        -(A kbar).2 j' + (A k).2 j' + tropBeta A kbar k).bddBelow j)).trans_eq hk₁.symm
    exact (by linarith : (A kbar).2 j + delta ≤ tropBeta A kbar k₁ + (A k₁).2 j).trans
      (le_ciSup (Set.finite_range fun k : Fin l ↦ tropBeta A kbar k + (A k).2 j).bddAbove k₁)

/-- Exact shift characterization for Max-Plus CRS input distance on the hull. -/
theorem mem_tropCRSHullMax_inputShift_iff {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) (delta : ℝ) :
    ((fun i ↦ (A kbar).1 i - delta), (A kbar).2) ∈ tropCRSHullMax A ↔
      delta ≤ tropCRSMaxVal A kbar := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hl : 0 < l := Fin.pos_iff_nonempty.mpr ⟨kbar⟩
  rw [mem_tropCRSHullMax_iff_real_dist hl hm]
  have hinf : ∀ k : Fin l, (⨅ i : Fin m, ((A kbar).1 i - delta) - (A k).1 i) =
      tropBeta A kbar k - delta := fun k ↦ le_antisymm
    (le_sub_iff_add_le.mpr (le_ciInf fun i ↦ by
      have hi := ciInf_le (Set.finite_range fun i' : Fin m ↦
        ((A kbar).1 i' - delta) - (A k).1 i').bddBelow i
      have hb : (⨅ i' : Fin m, ((A kbar).1 i' - delta) - (A k).1 i') ≤
          (A kbar).1 i - (A k).1 i - delta := by linarith
      linarith))
    (le_ciInf fun i ↦ by
      have hi : tropBeta A kbar k ≤ (A kbar).1 i - (A k).1 i :=
        ciInf_le (Set.finite_range fun i' : Fin m ↦ (A kbar).1 i' - (A k).1 i').bddBelow i
      linarith)
  simp_rw [hinf]
  constructor
  · intro h; refine le_ciInf fun j ↦ ?_
    obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite
      (f := fun k : Fin l ↦ (tropBeta A kbar k - delta) + (A k).2 j)
    have hbd : (A kbar).2 j ≤ (tropBeta A kbar k₁ - delta) + (A k₁).2 j := (h j).trans_eq hk₁.symm
    exact (by linarith : delta ≤ -(A kbar).2 j + (A k₁).2 j + tropBeta A kbar k₁).trans
      (le_ciSup (Set.finite_range
        fun k : Fin l ↦ -(A kbar).2 j + (A k).2 j + tropBeta A kbar k).bddAbove k₁)
  · intro hdelta j
    obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite
      (f := fun k : Fin l ↦ -(A kbar).2 j + (A k).2 j + tropBeta A kbar k)
    have hbd : delta ≤ -(A kbar).2 j + (A k₁).2 j + tropBeta A kbar k₁ :=
      (hdelta.trans (ciInf_le (Set.finite_range fun j' : Fin n ↦ ⨆ k : Fin l,
        -(A kbar).2 j' + (A k).2 j' + tropBeta A kbar k).bddBelow j)).trans_eq hk₁.symm
    exact (by linarith : (A kbar).2 j ≤ (tropBeta A kbar k₁ - delta) + (A k₁).2 j).trans
      (le_ciSup (Set.finite_range
        fun k : Fin l ↦ (tropBeta A kbar k - delta) + (A k).2 j).bddAbove k₁)

theorem transInput_tropVRSHullMax_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    transInput (A kbar).1 (A kbar).2 (tropVRSHullMax A) = (tropVRSMaxInputVal A kbar : EReal) :=
  ereal_sSup_eq_coe_of_le_iff (mem_tropVRSHullMax_inputShift_iff hm hn A kbar)

theorem transOutput_tropVRSHullMax_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    transOutput (A kbar).1 (A kbar).2 (tropVRSHullMax A) = (tropVRSMaxOutputVal A kbar : EReal) :=
  ereal_sSup_eq_coe_of_le_iff (mem_tropVRSHullMax_outputShift_iff hm hn A kbar)

theorem transInput_tropCRSHullMax_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    transInput (A kbar).1 (A kbar).2 (tropCRSHullMax A) = (tropCRSMaxVal A kbar : EReal) :=
  ereal_sSup_eq_coe_of_le_iff (mem_tropCRSHullMax_inputShift_iff hm hn A kbar)

theorem transOutput_tropCRSHullMax_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    transOutput (A kbar).1 (A kbar).2 (tropCRSHullMax A) = (tropCRSMaxVal A kbar : EReal) :=
  ereal_sSup_eq_coe_of_le_iff (mem_tropCRSHullMax_outputShift_iff hm hn A kbar)

/-- Closed-form input translation distance for $T_{\mathbb{Q}_\infty, V}(A)$ (§5.2). -/
theorem transInput_tropVRSTechMax_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (kbar : Fin l) :
    transInput (A kbar).1 (A kbar).2 (tropVRSTechMax A) = (tropVRSMaxInputVal A kbar : EReal) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine ereal_sSup_eq_coe_of_le_iff fun delta ↦ ?_
  rw [mem_tropVRSTechMax_inter_local, mem_tropVRSHullMax_inputShift_iff hm hn]
  refine ⟨fun h ↦ h.1, fun hdelta ↦ ⟨hdelta, fun i ↦ ?_, (hA kbar).2⟩⟩
  have hle : delta ≤ (A kbar).1 i := (hdelta.trans
    (tropVRSMaxInputVal_le_ciInf_fst hm (fun k ↦ (hA k).1) kbar)).trans
    (ciInf_le (Set.finite_range (A kbar).1).bddBelow i)
  exact sub_nonneg.mpr hle

/-- Closed-form output translation distance for $T_{\mathbb{Q}_\infty, V}(A)$ (§5.2). -/
theorem transOutput_tropVRSTechMax_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (kbar : Fin l) :
    transOutput (A kbar).1 (A kbar).2 (tropVRSTechMax A) =
      (tropVRSMaxOutputVal A kbar : EReal) := by
  refine le_antisymm ?_ (le_transOutput_of_mem ?_)
  · exact sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr
      ((mem_tropVRSHullMax_outputShift_iff hm hn A kbar delta).mp hmem.1)
  · refine ⟨(mem_tropVRSHullMax_outputShift_iff hm hn A kbar _).mpr le_rfl, (hA kbar).1,
      fun j ↦ add_nonneg ((hA kbar).2 j) (zero_le_tropVRSMaxOutputVal hm hn A kbar)⟩

/-- Closed-form output translation distance for $T_{\mathbb{Q}_\infty, C}(A)$ (§5.2). -/
theorem transOutput_tropCRSTechMax_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (kbar : Fin l) :
    transOutput (A kbar).1 (A kbar).2 (tropCRSTechMax A) = (tropCRSMaxVal A kbar : EReal) := by
  refine le_antisymm ?_ (le_transOutput_of_mem ?_)
  · exact sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr
      ((mem_tropCRSHullMax_outputShift_iff hm hn A kbar delta).mp hmem.1)
  · refine ⟨(mem_tropCRSHullMax_outputShift_iff hm hn A kbar _).mpr le_rfl, (hA kbar).1,
      fun j ↦ add_nonneg ((hA kbar).2 j) (zero_le_tropCRSMaxVal hm hn A kbar)⟩

/-- Exact closed-form input translation distance for $T_{\mathbb{Q}_\infty, C}(A)$, accounting for
the $\mathbb{R}_+^m$ truncation cap $\min_i x_{\bar k, i}$. -/
theorem transInput_tropCRSTechMax_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (kbar : Fin l) :
    transInput (A kbar).1 (A kbar).2 (tropCRSTechMax A) =
      ((min (⨅ i : Fin m, (A kbar).1 i) (tropCRSMaxVal A kbar) : ℝ) : EReal) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine ereal_sSup_eq_coe_of_le_iff fun delta ↦ ?_
  rw [mem_tropCRSTechMax_inter_local, mem_tropCRSHullMax_inputShift_iff hm hn]
  constructor
  · rintro ⟨hd, hx, _⟩
    exact le_min (le_ciInf fun i ↦ sub_nonneg.mp (hx i)) hd
  · intro hle
    exact ⟨hle.trans (min_le_right _ _), fun i ↦ sub_nonneg.mpr
      ((hle.trans (min_le_left _ _)).trans (ciInf_le (Set.finite_range (A kbar).1).bddBelow i)),
      (hA kbar).2⟩

theorem transInput_tropCRSTechMax_eq_of_le {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (kbar : Fin l)
    (hcap : tropCRSMaxVal A kbar ≤ ⨅ i : Fin m, (A kbar).1 i) :
    transInput (A kbar).1 (A kbar).2 (tropCRSTechMax A) = (tropCRSMaxVal A kbar : EReal) := by
  rw [transInput_tropCRSTechMax_eq hm hn hA kbar, min_eq_right hcap]

/-! ### Max-Plus / Min-Plus Input-Output Duality (§5.2) -/

private lemma sSup_dual_input_output_eq {m n : ℕ} {T₁ : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    {T₂ : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    (hdual : ∀ x y, (x, y) ∈ T₁ ↔ (-y, -x) ∈ T₂) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    transOutput x y T₁ = transInput (-y) (-x) T₂ := by
  rw [transOutput_def, transInput_def]; congr 1; ext e; constructor
  · rintro ⟨delta, rfl, hmem⟩
    refine ⟨delta, rfl, ?_⟩
    convert (hdual x (fun j ↦ y j + delta)).mp hmem using 2
    ext j; simp [Pi.neg_apply, sub_eq_add_neg, neg_add_rev, add_comm]
  · rintro ⟨delta, rfl, hmem⟩
    refine ⟨delta, rfl, (hdual x (fun j ↦ y j + delta)).mpr ?_⟩
    convert hmem using 2
    ext j; simp [Pi.neg_apply, sub_eq_add_neg, neg_add_rev, add_comm]

private lemma sSup_dual_output_input_eq {m n : ℕ} {T₁ : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    {T₂ : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    (hdual : ∀ x y, (x, y) ∈ T₁ ↔ (-y, -x) ∈ T₂) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    transInput x y T₁ = transOutput (-y) (-x) T₂ := by
  rw [transInput_def, transOutput_def]; congr 1; ext e; constructor
  · rintro ⟨delta, rfl, hmem⟩
    refine ⟨delta, rfl, ?_⟩
    convert (hdual (fun i ↦ x i - delta) y).mp hmem using 2
    ext i; simp [Pi.neg_apply, sub_eq_add_neg, neg_add_rev, add_comm]
  · rintro ⟨delta, rfl, hmem⟩
    refine ⟨delta, rfl, (hdual (fun i ↦ x i - delta) y).mpr ?_⟩
    convert hmem using 2
    ext i; simp [Pi.neg_apply, sub_eq_add_neg, neg_add_rev, add_comm]

/-- Duality (a): $\mathbb{D}_{\mathrm{out}}(x, y, Co^{\sigma_\infty}(A) + K) =
\mathbb{D}_{\mathrm{in}}(-y, -x, Co^{\sigma_{-\infty}}(A^-) + K)$. -/
theorem transOutput_tropVRSHullMax_eq_transInput_tropVRSHullMin_negSwap {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    transOutput x y (tropVRSHullMax A) = transInput (-y) (-x) (tropVRSHullMin (negSwapData A)) :=
  sSup_dual_input_output_eq (fun _ _ ↦ mem_tropVRSHullMax_iff_mem_tropVRSHullMin_negSwap) x y

/-- Duality (b): $\mathbb{D}_{\mathrm{in}}(x, y, Co^{\sigma_\infty}(A) + K) =
\mathbb{D}_{\mathrm{out}}(-y, -x, Co^{\sigma_{-\infty}}(A^-) + K)$. -/
theorem transInput_tropVRSHullMax_eq_transOutput_tropVRSHullMin_negSwap {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    transInput x y (tropVRSHullMax A) = transOutput (-y) (-x) (tropVRSHullMin (negSwapData A)) :=
  sSup_dual_output_input_eq (fun _ _ ↦ mem_tropVRSHullMax_iff_mem_tropVRSHullMin_negSwap) x y

/-- Duality (c): $\mathbb{D}_{\mathrm{out}}(x, y, Co^{\sigma_{-\infty}}(A) + K) =
\mathbb{D}_{\mathrm{in}}(-y, -x, Co^{\sigma_\infty}(A^-) + K)$. -/
theorem transOutput_tropVRSHullMin_eq_transInput_tropVRSHullMax_negSwap {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    transOutput x y (tropVRSHullMin A) = transInput (-y) (-x) (tropVRSHullMax (negSwapData A)) :=
  sSup_dual_input_output_eq (fun _ _ ↦ mem_tropVRSHullMin_iff_mem_tropVRSHullMax_negSwap) x y

/-- Duality (d): $\mathbb{D}_{\mathrm{in}}(x, y, Co^{\sigma_{-\infty}}(A) + K) =
\mathbb{D}_{\mathrm{out}}(-y, -x, Co^{\sigma_\infty}(A^-) + K)$. -/
theorem transInput_tropVRSHullMin_eq_transOutput_tropVRSHullMax_negSwap {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    transInput x y (tropVRSHullMin A) = transOutput (-y) (-x) (tropVRSHullMax (negSwapData A)) :=
  sSup_dual_output_input_eq (fun _ _ ↦ mem_tropVRSHullMin_iff_mem_tropVRSHullMax_negSwap) x y

/-- CRS Duality (a): $\mathbb{D}_{\mathrm{out}}(x, y, Cc^{\sigma_\infty}(A) + K) =
\mathbb{D}_{\mathrm{in}}(-y, -x, Cc^{\sigma_{-\infty}}(A^-) + K)$. -/
theorem transOutput_tropCRSHullMax_eq_transInput_tropCRSHullMin_negSwap {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    transOutput x y (tropCRSHullMax A) = transInput (-y) (-x) (tropCRSHullMin (negSwapData A)) :=
  sSup_dual_input_output_eq (fun _ _ ↦ mem_tropCRSHullMax_iff_mem_tropCRSHullMin_negSwap) x y

/-- CRS Duality (b): $\mathbb{D}_{\mathrm{in}}(x, y, Cc^{\sigma_\infty}(A) + K) =
\mathbb{D}_{\mathrm{out}}(-y, -x, Cc^{\sigma_{-\infty}}(A^-) + K)$. -/
theorem transInput_tropCRSHullMax_eq_transOutput_tropCRSHullMin_negSwap {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    transInput x y (tropCRSHullMax A) = transOutput (-y) (-x) (tropCRSHullMin (negSwapData A)) :=
  sSup_dual_output_input_eq (fun _ _ ↦ mem_tropCRSHullMax_iff_mem_tropCRSHullMin_negSwap) x y

/-- CRS Duality (c): $\mathbb{D}_{\mathrm{out}}(x, y, Cc^{\sigma_{-\infty}}(A) + K) =
\mathbb{D}_{\mathrm{in}}(-y, -x, Cc^{\sigma_\infty}(A^-) + K)$. -/
theorem transOutput_tropCRSHullMin_eq_transInput_tropCRSHullMax_negSwap {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    transOutput x y (tropCRSHullMin A) = transInput (-y) (-x) (tropCRSHullMax (negSwapData A)) :=
  sSup_dual_input_output_eq (fun _ _ ↦ mem_tropCRSHullMin_iff_mem_tropCRSHullMax_negSwap) x y

/-- CRS Duality (d): $\mathbb{D}_{\mathrm{in}}(x, y, Cc^{\sigma_{-\infty}}(A) + K) =
\mathbb{D}_{\mathrm{out}}(-y, -x, Cc^{\sigma_\infty}(A^-) + K)$. -/
theorem transInput_tropCRSHullMin_eq_transOutput_tropCRSHullMax_negSwap {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    transInput x y (tropCRSHullMin A) = transOutput (-y) (-x) (tropCRSHullMax (negSwapData A)) :=
  sSup_dual_output_input_eq (fun _ _ ↦ mem_tropCRSHullMin_iff_mem_tropCRSHullMax_negSwap) x y

/-! ### Min-Plus Closed-Form Distance Formulas (§5.2) -/

theorem mem_tropVRSHullMin_inputShift_iff {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) (delta : ℝ) :
    ((fun i ↦ (A kbar).1 i - delta), (A kbar).2) ∈ tropVRSHullMin A ↔
      delta ≤ tropVRSMinInputVal A kbar := by
  rw [mem_tropVRSHullMin_iff_mem_tropVRSHullMax_negSwap,
    tropVRSMinInputVal_eq_tropVRSMaxOutputVal_negSwap,
    show ((-(A kbar).2, -fun i ↦ (A kbar).1 i - delta) :
        (Fin n → ℝ) × (Fin m → ℝ)) =
      ((negSwapData A kbar).1, fun i ↦ (negSwapData A kbar).2 i + delta) by
      ext i <;> simp [negSwapData_apply, sub_eq_add_neg, add_comm]]
  exact mem_tropVRSHullMax_outputShift_iff hn hm (negSwapData A) kbar delta

theorem mem_tropVRSHullMin_outputShift_iff {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) (delta : ℝ) :
    ((A kbar).1, (fun j ↦ (A kbar).2 j + delta)) ∈ tropVRSHullMin A ↔
      delta ≤ tropVRSMinOutputVal A kbar := by
  rw [mem_tropVRSHullMin_iff_mem_tropVRSHullMax_negSwap,
    tropVRSMinOutputVal_eq_tropVRSMaxInputVal_negSwap,
    show ((-fun j ↦ (A kbar).2 j + delta, -(A kbar).1) :
        (Fin n → ℝ) × (Fin m → ℝ)) =
      (fun j ↦ (negSwapData A kbar).1 j - delta, (negSwapData A kbar).2) by
      ext j <;> simp [negSwapData_apply, sub_eq_add_neg, add_comm]]
  exact mem_tropVRSHullMax_inputShift_iff hn hm (negSwapData A) kbar delta

theorem mem_tropCRSHullMin_inputShift_iff {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) (delta : ℝ) :
    ((fun i ↦ (A kbar).1 i - delta), (A kbar).2) ∈ tropCRSHullMin A ↔
      delta ≤ tropCRSMinVal A kbar := by
  rw [mem_tropCRSHullMin_iff_mem_tropCRSHullMax_negSwap, tropCRSMinVal_eq_tropCRSMaxVal_negSwap,
    show ((-(A kbar).2, -fun i ↦ (A kbar).1 i - delta) :
        (Fin n → ℝ) × (Fin m → ℝ)) =
      ((negSwapData A kbar).1, fun i ↦ (negSwapData A kbar).2 i + delta) by
      ext i <;> simp [negSwapData_apply, sub_eq_add_neg, add_comm]]
  exact mem_tropCRSHullMax_outputShift_iff hn hm (negSwapData A) kbar delta

theorem mem_tropCRSHullMin_outputShift_iff {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) (delta : ℝ) :
    ((A kbar).1, (fun j ↦ (A kbar).2 j + delta)) ∈ tropCRSHullMin A ↔
      delta ≤ tropCRSMinVal A kbar := by
  rw [mem_tropCRSHullMin_iff_mem_tropCRSHullMax_negSwap, tropCRSMinVal_eq_tropCRSMaxVal_negSwap,
    show ((-fun j ↦ (A kbar).2 j + delta, -(A kbar).1) :
        (Fin n → ℝ) × (Fin m → ℝ)) =
      (fun j ↦ (negSwapData A kbar).1 j - delta, (negSwapData A kbar).2) by
      ext j <;> simp [negSwapData_apply, sub_eq_add_neg, add_comm]]
  exact mem_tropCRSHullMax_inputShift_iff hn hm (negSwapData A) kbar delta

theorem transInput_tropVRSHullMin_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    transInput (A kbar).1 (A kbar).2 (tropVRSHullMin A) = (tropVRSMinInputVal A kbar : EReal) :=
  ereal_sSup_eq_coe_of_le_iff (mem_tropVRSHullMin_inputShift_iff hm hn A kbar)

theorem transOutput_tropVRSHullMin_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    transOutput (A kbar).1 (A kbar).2 (tropVRSHullMin A) = (tropVRSMinOutputVal A kbar : EReal) :=
  ereal_sSup_eq_coe_of_le_iff (mem_tropVRSHullMin_outputShift_iff hm hn A kbar)

theorem transInput_tropCRSHullMin_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    transInput (A kbar).1 (A kbar).2 (tropCRSHullMin A) = (tropCRSMinVal A kbar : EReal) :=
  ereal_sSup_eq_coe_of_le_iff (mem_tropCRSHullMin_inputShift_iff hm hn A kbar)

theorem transOutput_tropCRSHullMin_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) :
    transOutput (A kbar).1 (A kbar).2 (tropCRSHullMin A) = (tropCRSMinVal A kbar : EReal) :=
  ereal_sSup_eq_coe_of_le_iff (mem_tropCRSHullMin_outputShift_iff hm hn A kbar)

/-- Closed-form input translation distance for $T_{\mathbb{Q}_{-\infty}, V}(A)$ (§5.2). -/
theorem transInput_tropVRSTechMin_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (kbar : Fin l) :
    transInput (A kbar).1 (A kbar).2 (tropVRSTechMin A) = (tropVRSMinInputVal A kbar : EReal) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine ereal_sSup_eq_coe_of_le_iff fun delta ↦ ?_
  rw [mem_tropVRSTechMin_inter_local, mem_tropVRSHullMin_inputShift_iff hm hn]
  refine ⟨fun h ↦ h.1, fun hdelta ↦ ⟨hdelta, fun i ↦ ?_, (hA kbar).2⟩⟩
  have hle : delta ≤ (A kbar).1 i := (hdelta.trans
    (tropVRSMinInputVal_le_ciInf_fst hm (fun k ↦ (hA k).1) kbar)).trans
    (ciInf_le (Set.finite_range (A kbar).1).bddBelow i)
  exact sub_nonneg.mpr hle

/-- Closed-form output translation distance for $T_{\mathbb{Q}_{-\infty}, V}(A)$ (§5.2). -/
theorem transOutput_tropVRSTechMin_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (kbar : Fin l) :
    transOutput (A kbar).1 (A kbar).2 (tropVRSTechMin A) =
      (tropVRSMinOutputVal A kbar : EReal) := by
  refine le_antisymm ?_ (le_transOutput_of_mem ?_)
  · exact sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr
      ((mem_tropVRSHullMin_outputShift_iff hm hn A kbar delta).mp hmem.1)
  · refine ⟨(mem_tropVRSHullMin_outputShift_iff hm hn A kbar _).mpr le_rfl, (hA kbar).1,
      fun j ↦ add_nonneg ((hA kbar).2 j) (zero_le_tropVRSMinOutputVal hm hn A kbar)⟩

/-- Closed-form output translation distance for $T_{\mathbb{Q}_{-\infty}, C}(A)$ (§5.2). -/
theorem transOutput_tropCRSTechMin_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (kbar : Fin l) :
    transOutput (A kbar).1 (A kbar).2 (tropCRSTechMin A) = (tropCRSMinVal A kbar : EReal) := by
  refine le_antisymm ?_ (le_transOutput_of_mem ?_)
  · exact sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr
      ((mem_tropCRSHullMin_outputShift_iff hm hn A kbar delta).mp hmem.1)
  · refine ⟨(mem_tropCRSHullMin_outputShift_iff hm hn A kbar _).mpr le_rfl, (hA kbar).1,
      fun j ↦ add_nonneg ((hA kbar).2 j) (zero_le_tropCRSMinVal hm hn A kbar)⟩

/-- Exact closed-form input translation distance for $T_{\mathbb{Q}_{-\infty}, C}(A)$, accounting
for the $\mathbb{R}_+^m$ truncation cap $\min_i x_{\bar k, i}$. -/
theorem transInput_tropCRSTechMin_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (kbar : Fin l) :
    transInput (A kbar).1 (A kbar).2 (tropCRSTechMin A) =
      ((min (⨅ i : Fin m, (A kbar).1 i) (tropCRSMinVal A kbar) : ℝ) : EReal) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine ereal_sSup_eq_coe_of_le_iff fun delta ↦ ?_
  rw [mem_tropCRSTechMin_inter_local, mem_tropCRSHullMin_inputShift_iff hm hn]
  constructor
  · rintro ⟨hd, hx, _⟩
    exact le_min (le_ciInf fun i ↦ sub_nonneg.mp (hx i)) hd
  · intro hle
    exact ⟨hle.trans (min_le_right _ _), fun i ↦ sub_nonneg.mpr
      ((hle.trans (min_le_left _ _)).trans (ciInf_le (Set.finite_range (A kbar).1).bddBelow i)),
      (hA kbar).2⟩

theorem transInput_tropCRSTechMin_eq_of_le {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (kbar : Fin l)
    (hcap : tropCRSMinVal A kbar ≤ ⨅ i : Fin m, (A kbar).1 i) :
    transInput (A kbar).1 (A kbar).2 (tropCRSTechMin A) = (tropCRSMinVal A kbar : EReal) := by
  rw [transInput_tropCRSTechMin_eq hm hn hA kbar, min_eq_right hcap]

end ClosedFormDistanceFormulas

section DistanceErrataCounterexamples

/-- Two-unit benchmark dataset witnessing CRS input truncation and nonnegativity gaps in §5.2. -/
def crsCounterData : Fin 2 → (Fin 1 → ℝ) × (Fin 1 → ℝ)
  | 0 => (![1], ![1])
  | 1 => (![2], ![10])

private lemma crsCounterData_nonneg (k : Fin 2) :
    (crsCounterData k).1 ∈ nonnegOrthant 1 ∧ (crsCounterData k).2 ∈ nonnegOrthant 1 := by
  fin_cases k <;> simp [crsCounterData, mem_nonnegOrthant_iff]

/-- Counterexample showing that on the $\mathbb{R}_+^d$-truncated Max-Plus CRS technology
$T_{\mathbb{Q}_\infty, C}(A)$, $\mathbb{D}_{\mathrm{in}}$ can be strictly smaller than
$\mathbb{D}_{\mathrm{out}}$ due to nonnegativity truncation (`1 ≠ 8`). -/
theorem counterexample_crsMax_input_ne_output :
    transInput (crsCounterData 0).1 (crsCounterData 0).2 (tropCRSTechMax crsCounterData) = 1 ∧
    transOutput (crsCounterData 0).1 (crsCounterData 0).2 (tropCRSTechMax crsCounterData) = 8 ∧
    transInput (crsCounterData 0).1 (crsCounterData 0).2 (tropCRSTechMax crsCounterData) ≠
      transOutput (crsCounterData 0).1 (crsCounterData 0).2 (tropCRSTechMax crsCounterData) := by
  have hin := transInput_tropCRSTechMax_eq (le_refl 1) (le_refl 1) crsCounterData_nonneg 0
  have hout := transOutput_tropCRSTechMax_eq (le_refl 1) (le_refl 1) crsCounterData_nonneg 0
  have hval : tropCRSMaxVal crsCounterData 0 = 8 := by
    simp only [tropCRSMaxVal, tropBeta, ciInf_unique, Fin.default_eq_zero, Fin.isValue]
    refine le_antisymm (ciSup_le fun k ↦ by
      fin_cases k
      · simp [crsCounterData]
      · simp [crsCounterData]; norm_num) ?_
    calc (8 : ℝ) = -(crsCounterData 0).2 0 + (crsCounterData 1).2 0 +
          ((crsCounterData 0).1 0 - (crsCounterData 1).1 0) := by
          simp [crsCounterData]; norm_num
      _ ≤ _ := le_ciSup (Set.finite_range fun k : Fin 2 ↦
          -(crsCounterData 0).2 0 + (crsCounterData k).2 0 +
            ((crsCounterData 0).1 0 - (crsCounterData k).1 0)).bddAbove 1
  have hinf1 : (⨅ i : Fin 1, (crsCounterData 0).1 i) = 1 := by simp [crsCounterData, ciInf_unique]
  rw [hval, hinf1] at hin
  rw [hval] at hout
  have hin1 : transInput (crsCounterData 0).1 (crsCounterData 0).2
      (tropCRSTechMax crsCounterData) = (1 : EReal) := by
    simpa [min_eq_left (by norm_num : (1 : ℝ) ≤ 8)] using hin
  have hout8 : transOutput (crsCounterData 0).1 (crsCounterData 0).2
      (tropCRSTechMax crsCounterData) = (8 : EReal) := hout.trans (by norm_cast)
  refine ⟨hin1, hout8, ?_⟩
  rw [hin1, hout8]; exact EReal.coe_ne_coe_iff.mpr (by norm_num)

/-- Counterexample showing that on the $\mathbb{R}_+^d$-truncated Min-Plus CRS technology
$T_{\mathbb{Q}_{-\infty}, C}(A)$, $\mathbb{D}_{\mathrm{in}}$ can be strictly smaller than
$\mathbb{D}_{\mathrm{out}}$ due to nonnegativity truncation (`1 ≠ 8`). -/
theorem counterexample_crsMin_input_ne_output :
    transInput (crsCounterData 0).1 (crsCounterData 0).2 (tropCRSTechMin crsCounterData) = 1 ∧
    transOutput (crsCounterData 0).1 (crsCounterData 0).2 (tropCRSTechMin crsCounterData) = 8 ∧
    transInput (crsCounterData 0).1 (crsCounterData 0).2 (tropCRSTechMin crsCounterData) ≠
      transOutput (crsCounterData 0).1 (crsCounterData 0).2 (tropCRSTechMin crsCounterData) := by
  have hin := transInput_tropCRSTechMin_eq (le_refl 1) (le_refl 1) crsCounterData_nonneg 0
  have hout := transOutput_tropCRSTechMin_eq (le_refl 1) (le_refl 1) crsCounterData_nonneg 0
  have hval : tropCRSMinVal crsCounterData 0 = 8 := by
    simp only [tropCRSMinVal, tropBetaConj, ciInf_unique, Fin.default_eq_zero, Fin.isValue]
    refine le_antisymm (ciSup_le fun k ↦ by
      fin_cases k
      · simp [crsCounterData]
      · simp [crsCounterData]; norm_num) ?_
    calc (8 : ℝ) = (crsCounterData 0).1 0 - (crsCounterData 1).1 0 +
          ((crsCounterData 1).2 0 - (crsCounterData 0).2 0) := by
          simp [crsCounterData]; norm_num
      _ ≤ _ := le_ciSup (Set.finite_range fun k : Fin 2 ↦
          (crsCounterData 0).1 0 - (crsCounterData k).1 0 +
            ((crsCounterData k).2 0 - (crsCounterData 0).2 0)).bddAbove 1
  have hinf1 : (⨅ i : Fin 1, (crsCounterData 0).1 i) = 1 := by simp [crsCounterData, ciInf_unique]
  rw [hval, hinf1] at hin
  rw [hval] at hout
  have hin1 : transInput (crsCounterData 0).1 (crsCounterData 0).2
      (tropCRSTechMin crsCounterData) = (1 : EReal) := by
    simpa [min_eq_left (by norm_num : (1 : ℝ) ≤ 8)] using hin
  have hout8 : transOutput (crsCounterData 0).1 (crsCounterData 0).2
      (tropCRSTechMin crsCounterData) = (8 : EReal) := hout.trans (by norm_cast)
  refine ⟨hin1, hout8, ?_⟩
  rw [hin1, hout8]; exact EReal.coe_ne_coe_iff.mpr (by norm_num)

/-- Counterexample showing why Max-Plus/Min-Plus duality holds on the untruncated hulls with
`negSwapData A` rather than on $\mathbb{R}_+^d$-truncated `tropVRSTechMin`: evaluating at
`(-y_0, -x_0)` lies outside $\mathbb{R}_+^d$, making the truncated distance `⊥`. -/
theorem counterexample_vrs_formula_nonneg :
    transOutput (crsCounterData 0).1 (crsCounterData 0).2 (tropVRSTechMax crsCounterData) = 8 ∧
    transInput (-(crsCounterData 0).2) (-(crsCounterData 0).1)
      (tropVRSTechMin (negSwapData crsCounterData)) = ⊥ := by
  have hout := transOutput_tropVRSTechMax_eq (le_refl 1) (le_refl 1) crsCounterData_nonneg 0
  have hval : tropVRSMaxOutputVal crsCounterData 0 = 8 := by
    simp only [tropVRSMaxOutputVal, tropBeta, ciInf_unique, Fin.default_eq_zero, Fin.isValue]
    refine le_antisymm (ciSup_le fun k ↦ by
      fin_cases k
      · simp [crsCounterData]
      · simp [crsCounterData]; norm_num) ?_
    calc (8 : ℝ) = -(crsCounterData 0).2 0 + (crsCounterData 1).2 0 +
          min ((crsCounterData 0).1 0 - (crsCounterData 1).1 0) 0 := by
          simp [crsCounterData]; norm_num
      _ ≤ _ := le_ciSup (Set.finite_range fun k : Fin 2 ↦
          -(crsCounterData 0).2 0 + (crsCounterData k).2 0 +
            min ((crsCounterData 0).1 0 - (crsCounterData k).1 0) 0).bddAbove 1
  rw [hval] at hout
  refine ⟨hout.trans (by norm_cast), ?_⟩
  have hempty : {x : EReal | ∃ delta : ℝ, x = (delta : EReal) ∧
      ((fun i ↦ (-(crsCounterData 0).2) i - delta), -(crsCounterData 0).1) ∈
        tropVRSTechMin (negSwapData crsCounterData)} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro delta _ hmem
    have hy0 := hmem.2.2 0
    simp [crsCounterData] at hy0
    linarith
  rw [transInput_def, hempty, sSup_empty]

end DistanceErrataCounterexamples

end Papers.arxiv_2408_08130
