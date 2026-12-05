module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Piccioni, Jacek Wesołowski,
   "Reversible Markov kernels and involutions on product spaces", arXiv:2408.08646,
   https://arxiv.org/abs/2408.08646v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08646.Burke1D
public import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Countable

import TauCeti.Probability.ProductMeasure

/-!
# Burke 2D Random Field on `ℕ × ℕ` and `ℤ × ℤ`

This module formalizes the 2D random field and whole-lattice `ℤ × ℤ` translation-invariant
extension from Section 3, Remark 2 of Mauro Piccioni and Jacek Wesołowski, *Reversible Markov
kernels and involutions on product spaces* (`arXiv:2408.08646`):

1. **Deterministic 2D field on `ℕ × ℕ`**: iterating
   `(X_n^{t+1}, U_{n+1}^t) = augmentationMap f (X_n^t, U_n^t)` from boundary sequences
   `X_n^0 = initRow n` and `U_0^t = initCol t`, with uniqueness (`fieldX_fieldU_unique`),
   horizontal/vertical shift identities, dual horizontal recursion (`fieldU_row_eq_burkeStepSeq`),
   and measurability (`measurable_burkeField2D`).
2. **Distributional properties on `ℕ × ℕ`**: under independent i.i.d. boundary sequences
   `initRow ~ μ^ℕ` and `initCol ~ ν^ℕ`, `burkeField2D` has law `burkeNatLaw f μ ν`, which is
   invariant under every `ℕ × ℕ` lattice shift (`map_shift_burkeNatLaw`). Consequently, columns
   `(X_n^t)_t` are stationary `randFunKernel f hf ν`-Markov chains (`hasLaw_fieldX_col`), columns
   `(U_n^t)_t` are i.i.d. `ν` (`iIndepFun_fieldU_col`), rows `(X_n^t)_n` are i.i.d. `μ`
   (`iIndepFun_fieldX_row`), and rows `(U_n^t)_n` are stationary Markov chains under the dual
   reversible kernel `burkeDualKernel` (`isReversible_burkeDualKernel`, `hasLaw_fieldU_row`).
3. **Whole-lattice `ℤ × ℤ` translation-invariant field**: transporting finite-dimensional
   marginals into `ℕ × ℕ` gives a consistent projective family `burkeZ2Family` on `Finset (ℤ × ℤ)`.
   Its Kolmogorov projective limit `burkeZ2Law`
   (`TauCeti.Measure.exists_isProjectiveLimit_of_countable`) is a `ℤ × ℤ`-translation-invariant
   probability measure (`map_shift_burkeZ2Law`) with single-site marginal `μ ⊗ ν`
   (`map_eval_burkeZ2Law`) almost surely satisfying the coupled recurrence simultaneously for all
   `(n, t) : ℤ × ℤ` (`ae_burkeZ2Law_rec`).

## Main declarations

* `Papers.arxiv_2408_08646.burkeColPair`, `Papers.arxiv_2408_08646.fieldU`,
  `Papers.arxiv_2408_08646.fieldX`, and `Papers.arxiv_2408_08646.burkeField2D`: deterministic
  2D lattice field on `ℕ × ℕ`.
* `Papers.arxiv_2408_08646.burkeNatLaw`, `Papers.arxiv_2408_08646.map_shift_burkeNatLaw`,
  `Papers.arxiv_2408_08646.hasLaw_burkeField2D_shift`,
  `Papers.arxiv_2408_08646.hasLaw_fieldX_col`, `Papers.arxiv_2408_08646.hasLaw_fieldU_col`,
  `Papers.arxiv_2408_08646.hasLaw_fieldX_row`, `Papers.arxiv_2408_08646.burkeDualKernel`,
  `Papers.arxiv_2408_08646.isReversible_burkeDualKernel`, and
  `Papers.arxiv_2408_08646.hasLaw_fieldU_row`: 2D field on `ℕ × ℕ`.
* `Papers.arxiv_2408_08646.burkeZ2Family`, `Papers.arxiv_2408_08646.burkeZ2Law`,
  `Papers.arxiv_2408_08646.map_shift_burkeZ2Law`,
  `Papers.arxiv_2408_08646.ae_burkeZ2Law_rec`,
  `Papers.arxiv_2408_08646.map_eval_burkeZ2Law`,
  `Papers.arxiv_2408_08646.burkeZ2CrosasLaw`,
  `Papers.arxiv_2408_08646.map_shift_burkeZ2CrosasLaw`, and
  `Papers.arxiv_2408_08646.ae_burkeZ2CrosasLaw_rec`: whole-lattice `ℤ × ℤ` field.

## Source correspondence

* Section 3, Remark 2 of `arXiv:2408.08646`: all declarations in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2408_08646

/-! ### Section 1: Deterministic 2D random field on `ℕ × ℕ` -/

section Deterministic2D

variable {𝒳 𝒰 : Type*}

/-- Column pair `(X_n, U_{n+1})` iterating the 1D recursion horizontally from column `0`. -/
noncomputable def burkeColPair (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) :
    ℕ → (ℕ → 𝒳) × (ℕ → 𝒰)
  | 0 => (burkeStepSeq f (initRow 0) initCol, burkeOutputSeq f (initRow 0) initCol)
  | n + 1 =>
    let prevU := (burkeColPair f initRow initCol n).2
    (burkeStepSeq f (initRow (n + 1)) prevU, burkeOutputSeq f (initRow (n + 1)) prevU)

/-- Driving column `U_n : ℕ → 𝒰` at horizontal index `n : ℕ`. -/
noncomputable def fieldU (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) : ℕ → ℕ → 𝒰
  | 0 => initCol
  | n + 1 => (burkeColPair f initRow initCol n).2

/-- State column `X_n : ℕ → 𝒳` at horizontal index `n : ℕ`. -/
noncomputable def fieldX (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (n : ℕ) : ℕ → 𝒳 :=
  (burkeColPair f initRow initCol n).1

/-- Combined 2D field `((n, t) ↦ (X_n^t, U_n^t))` on `ℕ × ℕ`. -/
noncomputable def burkeField2D (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰)
    (p : ℕ × ℕ) : 𝒳 × 𝒰 :=
  (fieldX f initRow initCol p.1 p.2, fieldU f initRow initCol p.1 p.2)

/-- Definitional expansion of `burkeField2D`. -/
theorem burkeField2D_def (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (p : ℕ × ℕ) :
    burkeField2D f initRow initCol p =
      (fieldX f initRow initCol p.1 p.2, fieldU f initRow initCol p.1 p.2) := rfl

/-- Application lemma for `burkeField2D`. -/
@[simp, grind =]
theorem burkeField2D_apply (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (n t : ℕ) :
    burkeField2D f initRow initCol (n, t) =
      (fieldX f initRow initCol n t, fieldU f initRow initCol n t) := rfl

/-- Left boundary column `U_0^t = initCol t`. -/
@[simp, grind =]
theorem fieldU_zero (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (t : ℕ) :
    fieldU f initRow initCol 0 t = initCol t := rfl

/-- Column `fieldX n` is the 1D state sequence driven by `initRow n` and `fieldU n`. -/
theorem fieldX_eq_burkeStepSeq (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (n : ℕ) :
    fieldX f initRow initCol n = burkeStepSeq f (initRow n) (fieldU f initRow initCol n) := by
  cases n <;> rfl

/-- Column `fieldU (n + 1)` is the 1D Burke output sequence driven by `initRow n` and `fieldU n`. -/
theorem fieldU_succ_eq_burkeOutputSeq (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰)
    (n : ℕ) :
    fieldU f initRow initCol (n + 1) =
      burkeOutputSeq f (initRow n) (fieldU f initRow initCol n) := by
  cases n <;> rfl

/-- Bottom boundary row `X_n^0 = initRow n`. -/
@[simp, grind =]
theorem fieldX_zero (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (n : ℕ) :
    fieldX f initRow initCol n 0 = initRow n := by
  rw [fieldX_eq_burkeStepSeq, burkeStepSeq_zero]

/-- Vertical step equation `X_n^{t+1} = f (X_n^t, U_n^t)`. -/
@[simp, grind =]
theorem fieldX_succ (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (n t : ℕ) :
    fieldX f initRow initCol n (t + 1) =
      f (fieldX f initRow initCol n t, fieldU f initRow initCol n t) := by
  rw [fieldX_eq_burkeStepSeq, burkeStepSeq_succ, ← fieldX_eq_burkeStepSeq]

/-- Horizontal step equation `U_{n+1}^t = augmentationFun f (X_n^t, U_n^t)`. -/
@[simp, grind =]
theorem fieldU_succ (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (n t : ℕ) :
    fieldU f initRow initCol (n + 1) t =
      augmentationFun f (fieldX f initRow initCol n t, fieldU f initRow initCol n t) := by
  rw [fieldU_succ_eq_burkeOutputSeq, burkeOutputSeq_apply, ← fieldX_eq_burkeStepSeq]

/-- Coupled 2D lattice evolution `(X_n^{t+1}, U_{n+1}^t) = augmentationMap f (X_n^t, U_n^t)`. -/
theorem burkeField2D_rec (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (n t : ℕ) :
    (fieldX f initRow initCol n (t + 1), fieldU f initRow initCol (n + 1) t) =
      augmentationMap f (fieldX f initRow initCol n t, fieldU f initRow initCol n t) := by
  rw [fieldX_succ, fieldU_succ, augmentationMap_apply]

/-- Uniqueness of solutions to the 2D coupled recurrence on `ℕ × ℕ` with prescribed boundary
values `(X_n^0, U_0^t)`. -/
theorem fieldX_fieldU_unique (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰)
    {X' : ℕ → ℕ → 𝒳} {U' : ℕ → ℕ → 𝒰}
    (hX0 : ∀ n, X' n 0 = initRow n) (hU0 : ∀ t, U' 0 t = initCol t)
    (hrec : ∀ n t, (X' n (t + 1), U' (n + 1) t) = augmentationMap f (X' n t, U' n t)) :
    (∀ n t, X' n t = fieldX f initRow initCol n t) ∧
      (∀ n t, U' n t = fieldU f initRow initCol n t) := by
  have hstep : ∀ n : ℕ, (∀ t, X' n t = fieldX f initRow initCol n t) ∧
      (∀ t, U' n t = fieldU f initRow initCol n t) := by
    intro n; induction n with
    | zero =>
      refine ⟨fun t ↦ ?_, hU0⟩
      induction t with
      | zero => simp [hX0 0]
      | succ t ih =>
        have h1 := congrArg Prod.fst (hrec 0 t); dsimp only at h1
        rw [augmentationMap_apply] at h1; dsimp only at h1
        rw [h1, ih, hU0 t, fieldX_succ, fieldU_zero]
    | succ n ihn =>
      have hU : ∀ t, U' (n + 1) t = fieldU f initRow initCol (n + 1) t := fun t ↦ by
        have h2 := congrArg Prod.snd (hrec n t); dsimp only at h2
        rw [augmentationMap_apply] at h2; dsimp only at h2
        rw [h2, ihn.1 t, ihn.2 t, fieldU_succ]
      refine ⟨fun t ↦ ?_, hU⟩
      induction t with
      | zero => simp [hX0 (n + 1)]
      | succ t iht =>
        have h1 := congrArg Prod.fst (hrec (n + 1) t); dsimp only at h1
        rw [augmentationMap_apply] at h1; dsimp only at h1
        rw [h1, iht, hU t, fieldX_succ]
  exact ⟨fun n t ↦ (hstep n).1 t, fun n t ↦ (hstep n).2 t⟩

private theorem field_shift_horiz (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (m : ℕ) :
    (∀ n t, fieldX f initRow initCol (m + n) t =
        fieldX f (fun k ↦ initRow (m + k)) (fieldU f initRow initCol m) n t) ∧
      (∀ n t, fieldU f initRow initCol (m + n) t =
        fieldU f (fun k ↦ initRow (m + k)) (fieldU f initRow initCol m) n t) :=
  fieldX_fieldU_unique f (fun k ↦ initRow (m + k)) (fieldU f initRow initCol m)
    (X' := fun n t ↦ fieldX f initRow initCol (m + n) t)
    (U' := fun n t ↦ fieldU f initRow initCol (m + n) t)
    (fun _ ↦ fieldX_zero _ _ _ _) (fun _ ↦ rfl)
    (fun n t ↦ burkeField2D_rec f initRow initCol (m + n) t)

private theorem field_shift_vert (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (s : ℕ) :
    (∀ n t, fieldX f initRow initCol n (s + t) =
        fieldX f (fun k ↦ fieldX f initRow initCol k s) (fun k ↦ initCol (s + k)) n t) ∧
      (∀ n t, fieldU f initRow initCol n (s + t) =
        fieldU f (fun k ↦ fieldX f initRow initCol k s) (fun k ↦ initCol (s + k)) n t) :=
  fieldX_fieldU_unique f (fun k ↦ fieldX f initRow initCol k s) (fun k ↦ initCol (s + k))
    (X' := fun n t ↦ fieldX f initRow initCol n (s + t))
    (U' := fun n t ↦ fieldU f initRow initCol n (s + t))
    (fun _ ↦ by simp) (fun _ ↦ fieldU_zero _ _ _ _)
    (fun n t ↦ by simpa only [Nat.add_assoc] using burkeField2D_rec f initRow initCol n (s + t))

/-- Horizontal shift identity for `fieldX`. -/
theorem fieldX_shift_horiz (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (m n t : ℕ) :
    fieldX f initRow initCol (m + n) t =
      fieldX f (fun k ↦ initRow (m + k)) (fieldU f initRow initCol m) n t :=
  (field_shift_horiz f initRow initCol m).1 n t

/-- Horizontal shift identity for `fieldU`. -/
theorem fieldU_shift_horiz (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (m n t : ℕ) :
    fieldU f initRow initCol (m + n) t =
      fieldU f (fun k ↦ initRow (m + k)) (fieldU f initRow initCol m) n t :=
  (field_shift_horiz f initRow initCol m).2 n t

/-- Vertical shift identity for `fieldX`. -/
theorem fieldX_shift_vert (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (s n t : ℕ) :
    fieldX f initRow initCol n (s + t) =
      fieldX f (fun k ↦ fieldX f initRow initCol k s) (fun k ↦ initCol (s + k)) n t :=
  (field_shift_vert f initRow initCol s).1 n t

/-- Vertical shift identity for `fieldU`. -/
theorem fieldU_shift_vert (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰) (s n t : ℕ) :
    fieldU f initRow initCol n (s + t) =
      fieldU f (fun k ↦ fieldX f initRow initCol k s) (fun k ↦ initCol (s + k)) n t :=
  (field_shift_vert f initRow initCol s).2 n t

/-- Row `t` of `fieldU` satisfies the dual 1D recursion driven by
`(u, x) ↦ augmentationFun f (x, u)` and row `t` of `fieldX`. -/
theorem fieldU_row_eq_burkeStepSeq (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰)
    (t n : ℕ) :
    fieldU f initRow initCol n t =
      burkeStepSeq (fun p : 𝒰 × 𝒳 ↦ augmentationFun f (p.2, p.1))
        (initCol t) (fun k ↦ fieldX f initRow initCol k t) n := by
  induction n with | zero => simp | succ n ih => rw [fieldU_succ, burkeStepSeq_succ, ih]

/-- Row `t + 1` of `fieldX` is the dual output `(u, x) ↦ f (x, u)` along row `t`. -/
theorem fieldX_row_succ_eq_burkeOutputSeqOf (f : 𝒳 × 𝒰 → 𝒳) (initRow : ℕ → 𝒳) (initCol : ℕ → 𝒰)
    (t n : ℕ) :
    fieldX f initRow initCol n (t + 1) =
      burkeOutputSeqOf (fun p : 𝒰 × 𝒳 ↦ f (p.2, p.1))
        (fun p : 𝒰 × 𝒳 ↦ augmentationFun f (p.2, p.1))
        (initCol t) (fun k ↦ fieldX f initRow initCol k t) n := by
  rw [fieldX_succ, burkeOutputSeqOf_apply, ← fieldU_row_eq_burkeStepSeq]

section Measurability2D

variable [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]

/-- Measurability of `burkeColPair` when `f` and `augmentationFun f` are measurable. -/
theorem measurable_burkeColPair_of_measurable {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hgf : Measurable (augmentationFun f)) (n : ℕ) :
    Measurable (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ burkeColPair f q.1 q.2 n) := by
  induction n with
  | zero =>
    have h0 : Measurable (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ (q.1 0, q.2)) :=
      ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
    exact ((measurable_burkeStepSeq hf).comp h0).prodMk
      ((measurable_burkeOutputSeqOf hf hgf).comp h0)
  | succ n ih =>
    have hprev : Measurable (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦
        (q.1 (n + 1), (burkeColPair f q.1 q.2 n).2)) :=
      ((measurable_pi_apply (n + 1)).comp measurable_fst).prodMk (measurable_snd.comp ih)
    exact ((measurable_burkeStepSeq hf).comp hprev).prodMk
      ((measurable_burkeOutputSeqOf hf hgf).comp hprev)

/-- Measurability of `fieldU · n` when `f` and `augmentationFun f` are measurable. -/
theorem measurable_fieldU_col_of_measurable {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hgf : Measurable (augmentationFun f)) (n : ℕ) :
    Measurable (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ fieldU f q.1 q.2 n) := by
  cases n with
  | zero => exact measurable_snd
  | succ n => exact measurable_snd.comp (measurable_burkeColPair_of_measurable hf hgf n)

/-- Measurability of `fieldX · n` when `f` and `augmentationFun f` are measurable. -/
theorem measurable_fieldX_col_of_measurable {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hgf : Measurable (augmentationFun f)) (n : ℕ) :
    Measurable (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ fieldX f q.1 q.2 n) :=
  measurable_fst.comp (measurable_burkeColPair_of_measurable hf hgf n)

/-- Measurability of `burkeField2D f` when `f` and `augmentationFun f` are measurable. -/
theorem measurable_burkeField2D_of_measurable {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hgf : Measurable (augmentationFun f)) :
    Measurable (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ burkeField2D f q.1 q.2) :=
  measurable_pi_iff.2 fun p ↦
    ((measurable_pi_apply p.2).comp (measurable_fieldX_col_of_measurable hf hgf p.1)).prodMk
      ((measurable_pi_apply p.2).comp (measurable_fieldU_col_of_measurable hf hgf p.1))

/-- Measurability of `burkeField2D f` on standard Borel spaces. -/
@[fun_prop]
theorem measurable_burkeField2D [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2}) :
    Measurable (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ burkeField2D f q.1 q.2) :=
  measurable_burkeField2D_of_measurable hf
    (measurable_augmentationFun_of_standardBorel hf hSymm hDiag)

end Measurability2D

end Deterministic2D

/-! ### Section 2: Distributional properties of the 2D field on `ℕ × ℕ` -/

section Burke2D

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]

/-- Canonical boundary product measure `(μ^ℕ) ⊗ (ν^ℕ)` on `(ℕ → 𝒳) × (ℕ → 𝒰)`. -/
noncomputable def burkeBoundaryMeasure (μ : Measure 𝒳) (ν : Measure 𝒰) :
    Measure ((ℕ → 𝒳) × (ℕ → 𝒰)) :=
  (Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)

/-- Definitional expansion of `burkeBoundaryMeasure`. -/
theorem burkeBoundaryMeasure_def (μ : Measure 𝒳) (ν : Measure 𝒰) :
    burkeBoundaryMeasure μ ν =
      (Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν) := rfl

instance isProbabilityMeasure_burkeBoundaryMeasure (μ : Measure 𝒳) (ν : Measure 𝒰)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (burkeBoundaryMeasure μ ν) := by
  rw [burkeBoundaryMeasure]; infer_instance

/-- Canonical law of the 2D random field `((X_n^t, U_n^t))_{(n,t) ∈ ℕ × ℕ}` on `ℕ × ℕ → 𝒳 × 𝒰`. -/
noncomputable def burkeNatLaw (f : 𝒳 × 𝒰 → 𝒳) (μ : Measure 𝒳) (ν : Measure 𝒰) :
    Measure (ℕ × ℕ → 𝒳 × 𝒰) :=
  (burkeBoundaryMeasure μ ν).map (fun q ↦ burkeField2D f q.1 q.2)

/-- Definitional expansion of `burkeNatLaw`. -/
theorem burkeNatLaw_def (f : 𝒳 × 𝒰 → 𝒳) (μ : Measure 𝒳) (ν : Measure 𝒰) :
    burkeNatLaw f μ ν = (burkeBoundaryMeasure μ ν).map (fun q ↦ burkeField2D f q.1 q.2) := rfl

/-- `burkeNatLaw` is a probability measure on standard Borel spaces. -/
theorem isProbabilityMeasure_burkeNatLaw [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    (μ : Measure 𝒳) (ν : Measure 𝒰) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (burkeNatLaw f μ ν) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_burkeField2D hf hSymm hDiag).aemeasurable).2 inferInstance

private theorem measurePreserving_shift_horiz_canon [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    MeasurePreserving
      (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ (fun k ↦ q.1 (k + 1), burkeOutputSeq f (q.1 0) q.2))
      (burkeBoundaryMeasure μ ν) (burkeBoundaryMeasure μ ν) := by
  have h1 := (measurePreserving_splitTail μ).prod
    (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ ↦ ν))
  have hΦ₁ : MeasurePreserving (fun z : (𝒳 × (ℕ → 𝒳)) × (ℕ → 𝒰) ↦ ((z.1.1, z.2), z.1.2))
      ((μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).prod (Measure.infinitePi fun _ : ℕ ↦ ν))
      ((μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).prod (Measure.infinitePi fun _ : ℕ ↦ μ)) :=
    ((measurePreserving_prodAssoc μ _ _).symm.comp
      ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap)).comp
      (measurePreserving_prodAssoc μ _ _)
  have hB_law : HasLaw (fun p : 𝒳 × (ℕ → 𝒰) ↦ burkeOutputSeq f p.1 p.2)
      (Measure.infinitePi fun _ : ℕ ↦ ν) (μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)) :=
    hasLaw_burkeOutputSeq hf hSymm hDiag hrev measurePreserving_fst.hasLaw
      measurePreserving_snd.hasLaw (indepFun_prod_fst_snd _ _)
  have h2 := (hB_law.measurePreserving (measurable_burkeOutputSeq hf hSymm hDiag)).prod
    (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ ↦ μ))
  exact ((Measure.measurePreserving_swap.comp h2).comp hΦ₁).comp h1

private theorem measurePreserving_dual_prod [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    (ν.prod μ).map (fun p : 𝒰 × 𝒳 ↦ (augmentationFun f (p.2, p.1), f (p.2, p.1))) =
      ν.prod μ := by
  have haug : Measurable (augmentationMap f) :=
    hf.prodMk (measurable_augmentationFun_of_standardBorel hf hSymm hDiag)
  have hmp_f : (μ.prod ν).map (augmentationMap f) = μ.prod ν := prop_twobasic hf hSymm hDiag hrev
  have hcomp : (fun p : 𝒰 × 𝒳 ↦ (augmentationFun f (p.2, p.1), f (p.2, p.1))) =
      (Prod.swap ∘ augmentationMap f) ∘ Prod.swap := by
    ext ⟨u, x⟩ <;> simp [augmentationMap_apply]
  calc (ν.prod μ).map (fun p : 𝒰 × 𝒳 ↦ (augmentationFun f (p.2, p.1), f (p.2, p.1)))
      = ((ν.prod μ).map Prod.swap).map (Prod.swap ∘ augmentationMap f) := by
        rw [hcomp, ← Measure.map_map (measurable_swap.comp haug) measurable_swap]
    _ = ((μ.prod ν).map (augmentationMap f)).map Prod.swap := by
        rw [Measure.prod_swap, Measure.map_map measurable_swap haug]
    _ = (μ.prod ν).map Prod.swap := by rw [hmp_f]
    _ = ν.prod μ := Measure.prod_swap

private theorem measurePreserving_shift_vert_canon [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    MeasurePreserving
      (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ (fun k ↦ fieldX f q.1 q.2 k 1, fun s ↦ q.2 (s + 1)))
      (burkeBoundaryMeasure μ ν) (burkeBoundaryMeasure μ ν) := by
  let fDual : 𝒰 × 𝒳 → 𝒰 := fun p ↦ augmentationFun f (p.2, p.1)
  let gDual : 𝒰 × 𝒳 → 𝒳 := fun p ↦ f (p.2, p.1)
  have hfDual : Measurable fDual :=
    (measurable_augmentationFun_of_standardBorel hf hSymm hDiag).comp measurable_swap
  have hgDual : Measurable gDual := hf.comp measurable_swap
  have h1 := (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ ↦ μ)).prod
    (measurePreserving_splitTail ν)
  have hΦ₁ : MeasurePreserving (fun z : (ℕ → 𝒳) × (𝒰 × (ℕ → 𝒰)) ↦ ((z.2.1, z.1), z.2.2))
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν)))
      ((ν.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) :=
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp
      (measurePreserving_prodAssoc (Measure.infinitePi fun _ : ℕ ↦ μ) ν _).symm
  have hO_law : HasLaw (fun p : 𝒰 × (ℕ → 𝒳) ↦ burkeOutputSeqOf gDual fDual p.1 p.2)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) :=
    hasLaw_burkeOutputSeqOf hfDual hgDual (measurePreserving_dual_prod hf hSymm hDiag hrev)
      measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw (indepFun_prod_fst_snd _ _)
  have h2 := (hO_law.measurePreserving (measurable_burkeOutputSeqOf hfDual hgDual)).prod
    (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ ↦ ν))
  have hcomp_eq : (fun z : (𝒰 × (ℕ → 𝒳)) × (ℕ → 𝒰) ↦
        (burkeOutputSeqOf gDual fDual z.1.1 z.1.2, z.2)) ∘
        (fun z : (ℕ → 𝒳) × (𝒰 × (ℕ → 𝒰)) ↦ ((z.2.1, z.1), z.2.2)) ∘
        Prod.map id splitTail =
      (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦
        (fun k ↦ fieldX f q.1 q.2 k 1, fun s ↦ q.2 (s + 1))) := by
    funext ⟨r, c⟩
    exact Prod.ext (funext fun k ↦ by
      change burkeOutputSeqOf (fun p ↦ f (p.2, p.1)) (fun p ↦ augmentationFun f (p.2, p.1))
        (c 0) r k = fieldX f r c k 1
      simpa only [fieldX_zero] using (fieldX_row_succ_eq_burkeOutputSeqOf f r c 0 k).symm) rfl
  exact hcomp_eq ▸ (h2.comp hΦ₁).comp h1

private theorem measurePreserving_shift_horiz_iter [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) (a : ℕ) :
    MeasurePreserving
      (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ (fun k ↦ q.1 (a + k), fieldU f q.1 q.2 a))
      (burkeBoundaryMeasure μ ν) (burkeBoundaryMeasure μ ν) := by
  have heq : ∀ k : ℕ, (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦
        (fun j ↦ q.1 (j + 1), burkeOutputSeq f (q.1 0) q.2))^[k] =
      fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ (fun j ↦ q.1 (k + j), fieldU f q.1 q.2 k) := by
    intro k; induction k with
    | zero => funext q; exact Prod.ext (funext fun j ↦ by simp) rfl
    | succ k ih =>
      funext q; rw [Function.iterate_succ_apply', ih]
      refine Prod.ext (funext fun j ↦ by simp [Nat.add_assoc, Nat.add_comm 1 j]) ?_
      simp only [Nat.add_zero]
      rw [← fieldU_succ_eq_burkeOutputSeq f q.1 q.2 k]
  exact heq a ▸ (measurePreserving_shift_horiz_canon hf hSymm hDiag hrev).iterate a

private theorem measurePreserving_shift_vert_iter [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) (b : ℕ) :
    MeasurePreserving
      (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ (fun k ↦ fieldX f q.1 q.2 k b, fun s ↦ q.2 (b + s)))
      (burkeBoundaryMeasure μ ν) (burkeBoundaryMeasure μ ν) := by
  have heq : ∀ m : ℕ, (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦
        (fun k ↦ fieldX f q.1 q.2 k 1, fun s ↦ q.2 (s + 1)))^[m] =
      fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ (fun k ↦ fieldX f q.1 q.2 k m, fun s ↦ q.2 (m + s)) := by
    intro m; induction m with
    | zero => funext q; simp
    | succ m ih =>
      funext q; rw [Function.iterate_succ_apply', ih]
      exact Prod.ext (funext fun k ↦ (fieldX_shift_vert f q.1 q.2 m k 1).symm)
        (funext fun s ↦ by simp [Nat.add_assoc, Nat.add_comm 1 s])
  exact heq b ▸ (measurePreserving_shift_vert_canon hf hSymm hDiag hrev).iterate b

/-- **Full 2D translation invariance of `burkeNatLaw`**: shifting `(n, t) ↦ (a + n, b + t)`
preserves `burkeNatLaw f μ ν`. -/
theorem map_shift_burkeNatLaw [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) (a b : ℕ) :
    (burkeNatLaw f μ ν).map (fun z (p : ℕ × ℕ) ↦ z (a + p.1, b + p.2)) = burkeNatLaw f μ ν := by
  have hm_shift : Measurable (fun (z : ℕ × ℕ → 𝒳 × 𝒰) (p : ℕ × ℕ) ↦ z (a + p.1, b + p.2)) :=
    measurable_pi_iff.2 fun p ↦ measurable_pi_apply (a + p.1, b + p.2)
  have hm_field := measurable_burkeField2D hf hSymm hDiag
  have hm_horiz := measurePreserving_shift_horiz_iter hf hSymm hDiag hrev a
  have hm_vert := measurePreserving_shift_vert_iter hf hSymm hDiag hrev b
  have hcomp : (fun (z : ℕ × ℕ → 𝒳 × 𝒰) (p : ℕ × ℕ) ↦ z (a + p.1, b + p.2)) ∘
        (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ burkeField2D f q.1 q.2) =
      (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ burkeField2D f q.1 q.2) ∘
        (fun q ↦ (fun k ↦ q.1 (a + k), fieldU f q.1 q.2 a)) ∘
        (fun q ↦ (fun k ↦ fieldX f q.1 q.2 k b, fun s ↦ q.2 (b + s))) := by
    funext ⟨r, c⟩ ⟨n, t⟩
    simp only [Function.comp_apply, burkeField2D_apply]
    rw [fieldX_shift_vert f r c b (a + n) t, fieldU_shift_vert f r c b (a + n) t,
      fieldX_shift_horiz f _ _ a n t, fieldU_shift_horiz f _ _ a n t]
  rw [burkeNatLaw, Measure.map_map hm_shift hm_field, hcomp,
    ← Measure.map_map hm_field (hm_horiz.measurable.comp hm_vert.measurable),
    ← Measure.map_map hm_horiz.measurable hm_vert.measurable, hm_vert.map_eq, hm_horiz.map_eq]

/-- **Translation invariance of the 2D field on any probability space**: shifting by `(a, b)`
preserves the joint law `burkeNatLaw f μ ν`. -/
theorem hasLaw_burkeField2D_shift [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ)
    {initRow : Ω → ℕ → 𝒳} {initCol : Ω → ℕ → 𝒰}
    (hRow : HasLaw initRow (Measure.infinitePi fun _ : ℕ ↦ μ) P)
    (hCol : HasLaw initCol (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : initRow ⟂ᵢ[P] initCol) (a b : ℕ) :
    HasLaw (fun ω (p : ℕ × ℕ) ↦ burkeField2D f (initRow ω) (initCol ω) (a + p.1, b + p.2))
      (burkeNatLaw f μ ν) P := by
  have := hRow.isProbabilityMeasure
  have hm_f := measurable_burkeField2D hf hSymm hDiag
  have hbase : HasLaw (fun ω ↦ burkeField2D f (initRow ω) (initCol ω)) (burkeNatLaw f μ ν) P :=
    ⟨hm_f.aemeasurable.comp_aemeasurable (hIndep.hasLaw_prod hRow hCol).aemeasurable, by
      change P.map ((fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ burkeField2D f q.1 q.2) ∘
        fun ω ↦ (initRow ω, initCol ω)) = burkeNatLaw f μ ν
      rw [← AEMeasurable.map_map_of_aemeasurable hm_f.aemeasurable
        (hIndep.hasLaw_prod hRow hCol).aemeasurable, (hIndep.hasLaw_prod hRow hCol).map_eq]
      rfl⟩
  have hm : Measurable (fun (z : ℕ × ℕ → 𝒳 × 𝒰) (p : ℕ × ℕ) ↦ z (a + p.1, b + p.2)) :=
    measurable_pi_iff.2 fun p ↦ measurable_pi_apply (a + p.1, b + p.2)
  exact (⟨hm, map_shift_burkeNatLaw hf hSymm hDiag hrev a b⟩ :
    MeasurePreserving _ (burkeNatLaw f μ ν) _).fun_comp_hasLaw hbase

/-- Distributional equality of the shifted 2D field and the unshifted 2D field on `ℕ × ℕ`. -/
theorem identDistrib_burkeField2D_shift [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ)
    {initRow : Ω → ℕ → 𝒳} {initCol : Ω → ℕ → 𝒰}
    (hRow : HasLaw initRow (Measure.infinitePi fun _ : ℕ ↦ μ) P)
    (hCol : HasLaw initCol (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : initRow ⟂ᵢ[P] initCol) (a b : ℕ) :
    IdentDistrib
      (fun ω (p : ℕ × ℕ) ↦ burkeField2D f (initRow ω) (initCol ω) (a + p.1, b + p.2))
      (fun ω (p : ℕ × ℕ) ↦ burkeField2D f (initRow ω) (initCol ω) p) P P :=
  (hasLaw_burkeField2D_shift hf hSymm hDiag hrev hRow hCol hIndep a b).identDistrib
    (by simpa only [Nat.zero_add] using
      hasLaw_burkeField2D_shift hf hSymm hDiag hrev hRow hCol hIndep 0 0)

/-- **Column Markov property**: for every `n : ℕ`, `(t ↦ X_n^t)` has law
`markovChainLaw μ (randFunKernel f hf ν)`. -/
theorem hasLaw_fieldX_col [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ)
    {initRow : Ω → ℕ → 𝒳} {initCol : Ω → ℕ → 𝒰}
    (hRow : HasLaw initRow (Measure.infinitePi fun _ : ℕ ↦ μ) P)
    (hCol : HasLaw initCol (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : initRow ⟂ᵢ[P] initCol) (n : ℕ) :
    HasLaw (fun ω t ↦ fieldX f (initRow ω) (initCol ω) n t)
      (markovChainLaw μ (randFunKernel f hf ν)) P := by
  have := hRow.isProbabilityMeasure
  have hp : Measurable (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ fun t ↦ (z (0, t)).1) :=
    measurable_pi_iff.2 fun t ↦ measurable_fst.comp (measurable_pi_apply (0, t))
  have h0_law : HasLaw (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ fun t ↦ (z (0, t)).1)
      (markovChainLaw μ (randFunKernel f hf ν)) (burkeNatLaw f μ ν) := by
    refine ⟨hp.aemeasurable, ?_⟩
    rw [burkeNatLaw, Measure.map_map hp (measurable_burkeField2D hf hSymm hDiag)]
    exact (hasLaw_burkeStepSeq hf
      ((measurePreserving_eval_infinitePi (fun _ ↦ μ) 0).comp measurePreserving_fst).hasLaw
      measurePreserving_snd.hasLaw
      ((indepFun_prod_fst_snd _ _).comp (measurable_pi_apply 0) measurable_id)).map_eq
  simpa only [Nat.add_zero, Nat.zero_add, burkeField2D_apply] using
    h0_law.fun_comp (hasLaw_burkeField2D_shift hf hSymm hDiag hrev hRow hCol hIndep n 0)

/-- **Column i.i.d. property**: for every `n : ℕ`, `(t ↦ U_n^t)` has law `ν^ℕ`. -/
theorem hasLaw_fieldU_col [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ)
    {initRow : Ω → ℕ → 𝒳} {initCol : Ω → ℕ → 𝒰}
    (hRow : HasLaw initRow (Measure.infinitePi fun _ : ℕ ↦ μ) P)
    (hCol : HasLaw initCol (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : initRow ⟂ᵢ[P] initCol) (n : ℕ) :
    HasLaw (fun ω t ↦ fieldU f (initRow ω) (initCol ω) n t)
      (Measure.infinitePi fun _ : ℕ ↦ ν) P := by
  have := hRow.isProbabilityMeasure
  have hp : Measurable (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ fun t ↦ (z (0, t)).2) :=
    measurable_pi_iff.2 fun t ↦ measurable_snd.comp (measurable_pi_apply (0, t))
  have h0_law : HasLaw (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ fun t ↦ (z (0, t)).2)
      (Measure.infinitePi fun _ : ℕ ↦ ν) (burkeNatLaw f μ ν) := by
    refine ⟨hp.aemeasurable, ?_⟩
    rw [burkeNatLaw, Measure.map_map hp (measurable_burkeField2D hf hSymm hDiag)]
    exact Measure.snd_prod
  simpa only [Nat.add_zero, Nat.zero_add, burkeField2D_apply] using
    h0_law.fun_comp (hasLaw_burkeField2D_shift hf hSymm hDiag hrev hRow hCol hIndep n 0)

/-- **Column i.i.d. independence**: for every `n : ℕ`, `(U_n^t)_{t ∈ ℕ}` are mutually
independent with common law `ν`. -/
theorem iIndepFun_fieldU_col [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ)
    {initRow : Ω → ℕ → 𝒳} {initCol : Ω → ℕ → 𝒰}
    (hRow : HasLaw initRow (Measure.infinitePi fun _ : ℕ ↦ μ) P)
    (hCol : HasLaw initCol (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : initRow ⟂ᵢ[P] initCol) (n : ℕ) :
    iIndepFun (fun t ω ↦ fieldU f (initRow ω) (initCol ω) n t) P := by
  have := hRow.isProbabilityMeasure
  have hlaw := hasLaw_fieldU_col hf hSymm hDiag hrev hRow hCol hIndep n
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi
    (fun t ↦ by simpa only [Measure.infinitePi_map_eval] using
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) t).fun_comp_hasLaw hlaw)
    hlaw.aemeasurable).2 hlaw

/-- **Row i.i.d. property**: for every `t : ℕ`, `(n ↦ X_n^t)` has law `μ^ℕ`. -/
theorem hasLaw_fieldX_row [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ)
    {initRow : Ω → ℕ → 𝒳} {initCol : Ω → ℕ → 𝒰}
    (hRow : HasLaw initRow (Measure.infinitePi fun _ : ℕ ↦ μ) P)
    (hCol : HasLaw initCol (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : initRow ⟂ᵢ[P] initCol) (t : ℕ) :
    HasLaw (fun ω n ↦ fieldX f (initRow ω) (initCol ω) n t)
      (Measure.infinitePi fun _ : ℕ ↦ μ) P := by
  have := hRow.isProbabilityMeasure
  have hp : Measurable (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ fun n ↦ (z (n, 0)).1) :=
    measurable_pi_iff.2 fun n ↦ measurable_fst.comp (measurable_pi_apply (n, 0))
  have h0_law : HasLaw (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ fun n ↦ (z (n, 0)).1)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (burkeNatLaw f μ ν) := by
    refine ⟨hp.aemeasurable, ?_⟩
    rw [burkeNatLaw, Measure.map_map hp (measurable_burkeField2D hf hSymm hDiag)]
    have hcomp : (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ fun n ↦ (z (n, 0)).1) ∘
          (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ burkeField2D f q.1 q.2) = Prod.fst := by
      funext ⟨r, c⟩ n; simp [burkeField2D_apply, fieldX_zero]
    rw [hcomp]; exact Measure.fst_prod
  simpa only [Nat.add_zero, Nat.zero_add, burkeField2D_apply] using
    h0_law.fun_comp (hasLaw_burkeField2D_shift hf hSymm hDiag hrev hRow hCol hIndep 0 t)

/-- **Row i.i.d. independence**: for every `t : ℕ`, `(X_n^t)_{n ∈ ℕ}` are mutually independent
with common law `μ`. -/
theorem iIndepFun_fieldX_row [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ)
    {initRow : Ω → ℕ → 𝒳} {initCol : Ω → ℕ → 𝒰}
    (hRow : HasLaw initRow (Measure.infinitePi fun _ : ℕ ↦ μ) P)
    (hCol : HasLaw initCol (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : initRow ⟂ᵢ[P] initCol) (t : ℕ) :
    iIndepFun (fun n ω ↦ fieldX f (initRow ω) (initCol ω) n t) P := by
  have := hRow.isProbabilityMeasure
  have hlaw := hasLaw_fieldX_row hf hSymm hDiag hrev hRow hCol hIndep t
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi
    (fun n ↦ by simpa only [Measure.infinitePi_map_eval] using
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) n).fun_comp_hasLaw hlaw)
    hlaw.aemeasurable).2 hlaw

/-- The dual random-function transition kernel on `𝒰` generated by
`(u, x) ↦ augmentationFun f (x, u)` with driving measure `μ`. -/
noncomputable def burkeDualKernel [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    (μ : Measure 𝒳) : Kernel 𝒰 𝒰 :=
  randFunKernel (fun p : 𝒰 × 𝒳 ↦ augmentationFun f (p.2, p.1))
    ((measurable_augmentationFun_of_standardBorel hf hSymm hDiag).comp measurable_swap) μ

/-- The dual transition kernel `burkeDualKernel` is `ν`-reversible (hence `ν`-invariant). -/
theorem isReversible_burkeDualKernel [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    (burkeDualKernel hf hSymm hDiag μ).IsReversible ν := by
  have hgf := measurable_augmentationFun_of_standardBorel hf hSymm hDiag
  have hinv := involutive_augmentationMap hSymm hDiag
  have hinv_dual : Function.Involutive
      (fun p : 𝒰 × 𝒳 ↦ (augmentationFun f (p.2, p.1), f (p.2, p.1))) := fun ⟨u, x⟩ ↦
    Prod.ext (congrArg Prod.snd (hinv (x, u))) (congrArg Prod.fst (hinv (x, u)))
  exact isReversible_randFunKernel_of_involutive_measurePreserving
    (hgf.comp measurable_swap) (hf.comp measurable_swap) hinv_dual
    (measurePreserving_dual_prod hf hSymm hDiag hrev)

/-- **Row Markov property**: for every `t : ℕ`, `(n ↦ U_n^t)` is a stationary Markov chain with
initial law `ν` and dual transition kernel `burkeDualKernel hf hSymm hDiag μ`. -/
theorem hasLaw_fieldU_row [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ)
    {initRow : Ω → ℕ → 𝒳} {initCol : Ω → ℕ → 𝒰}
    (hRow : HasLaw initRow (Measure.infinitePi fun _ : ℕ ↦ μ) P)
    (hCol : HasLaw initCol (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : initRow ⟂ᵢ[P] initCol) (t : ℕ) :
    have : IsMarkovKernel (burkeDualKernel hf hSymm hDiag μ) :=
      isMarkovKernel_randFunKernel _ _ _
    HasLaw (fun ω n ↦ fieldU f (initRow ω) (initCol ω) n t)
      (markovChainLaw ν (burkeDualKernel hf hSymm hDiag μ)) P := by
  have := hRow.isProbabilityMeasure
  have : IsMarkovKernel (burkeDualKernel hf hSymm hDiag μ) := isMarkovKernel_randFunKernel _ _ _
  have hp : Measurable (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ fun n ↦ (z (n, 0)).2) :=
    measurable_pi_iff.2 fun n ↦ measurable_snd.comp (measurable_pi_apply (n, 0))
  have h0_law : HasLaw (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ fun n ↦ (z (n, 0)).2)
      (markovChainLaw ν (burkeDualKernel hf hSymm hDiag μ)) (burkeNatLaw f μ ν) := by
    refine ⟨hp.aemeasurable, ?_⟩
    rw [burkeNatLaw, Measure.map_map hp (measurable_burkeField2D hf hSymm hDiag)]
    have hcomp : (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ fun n ↦ (z (n, 0)).2) ∘
          (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ burkeField2D f q.1 q.2) =
        (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦
          burkeStepSeq (fun p : 𝒰 × 𝒳 ↦ augmentationFun f (p.2, p.1)) (q.2 0) q.1) := by
      funext ⟨r, c⟩ n
      change fieldU f r c n 0 =
        burkeStepSeq (fun p : 𝒰 × 𝒳 ↦ augmentationFun f (p.2, p.1)) (c 0) r n
      simpa only [fieldX_zero] using fieldU_row_eq_burkeStepSeq f r c 0 n
    rw [hcomp]
    exact (hasLaw_burkeStepSeq
      ((measurable_augmentationFun_of_standardBorel hf hSymm hDiag).comp measurable_swap)
      ((measurePreserving_eval_infinitePi (fun _ ↦ ν) 0).comp measurePreserving_snd).hasLaw
      measurePreserving_fst.hasLaw
      ((indepFun_prod_fst_snd _ _).symm.comp (measurable_pi_apply 0) measurable_id)).map_eq
  simpa only [Nat.add_zero, Nat.zero_add, burkeField2D_apply] using
    h0_law.fun_comp (hasLaw_burkeField2D_shift hf hSymm hDiag hrev hRow hCol hIndep 0 t)

end Burke2D

/-! ### Section 3: Whole-lattice `ℤ × ℤ` translation-invariant random field -/

section BurkeZ2

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]

/-- First coordinate nonnegative shift offset sending `I : Finset (ℤ × ℤ)` into `ℕ × ℕ`. -/
def shiftNatOffset₁ (I : Finset (ℤ × ℤ)) : ℕ := I.sup (fun p ↦ (-p.1).toNat)

/-- Second coordinate nonnegative shift offset sending `I : Finset (ℤ × ℤ)` into `ℕ × ℕ`. -/
def shiftNatOffset₂ (I : Finset (ℤ × ℤ)) : ℕ := I.sup (fun p ↦ (-p.2).toNat)

private theorem shiftNatOffset_nonneg (I : Finset (ℤ × ℤ)) :
    ∀ p ∈ I, 0 ≤ p.1 + (shiftNatOffset₁ I : ℤ) ∧ 0 ≤ p.2 + (shiftNatOffset₂ I : ℤ) := by
  intro p hp
  have h1 : (-p.1).toNat ≤ shiftNatOffset₁ I := Finset.le_sup (f := fun q : ℤ × ℤ ↦ (-q.1).toNat) hp
  have h2 : (-p.2).toNat ≤ shiftNatOffset₂ I := Finset.le_sup (f := fun q : ℤ × ℤ ↦ (-q.2).toNat) hp
  omega

/-- Shifted projection from `ℕ × ℕ → 𝒳 × 𝒰` onto `∀ _ : I, 𝒳 × 𝒰`. -/
def shiftRestrict (I : Finset (ℤ × ℤ)) (k₁ k₂ : ℕ)
    (z : ℕ × ℕ → 𝒳 × 𝒰) (p : I) : 𝒳 × 𝒰 :=
  z ((p.1.1 + (k₁ : ℤ)).toNat, (p.1.2 + (k₂ : ℤ)).toNat)

private theorem measurable_shiftRestrict (I : Finset (ℤ × ℤ)) (k₁ k₂ : ℕ) :
    Measurable (shiftRestrict (𝒳 := 𝒳) (𝒰 := 𝒰) I k₁ k₂) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

private theorem map_shiftRestrict_eq [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ)
    (I : Finset (ℤ × ℤ)) {k₁ k₂ k₁' k₂' : ℕ}
    (hk : ∀ p ∈ I, 0 ≤ p.1 + (k₁ : ℤ) ∧ 0 ≤ p.2 + (k₂ : ℤ))
    (hk' : ∀ p ∈ I, 0 ≤ p.1 + (k₁' : ℤ) ∧ 0 ≤ p.2 + (k₂' : ℤ)) :
    (burkeNatLaw f μ ν).map (shiftRestrict I k₁ k₂) =
      (burkeNatLaw f μ ν).map (shiftRestrict I k₁' k₂') := by
  let M₁ := max k₁ k₁'; let M₂ := max k₂ k₂'
  have h_le : ∀ {a b d₁ d₂ : ℕ}, (∀ p ∈ I, 0 ≤ p.1 + (a : ℤ) ∧ 0 ≤ p.2 + (b : ℤ)) →
      (burkeNatLaw f μ ν).map (shiftRestrict I (a + d₁) (b + d₂)) =
        (burkeNatLaw f μ ν).map (shiftRestrict I a b) := by
    intro a b d₁ d₂ ha
    let S : (ℕ × ℕ → 𝒳 × 𝒰) → (ℕ × ℕ → 𝒳 × 𝒰) := fun z q ↦ z (d₁ + q.1, d₂ + q.2)
    have hS : Measurable S := measurable_pi_iff.2 fun q ↦ measurable_pi_apply (d₁ + q.1, d₂ + q.2)
    have hcomp : shiftRestrict (𝒳 := 𝒳) (𝒰 := 𝒰) I a b ∘ S =
        shiftRestrict I (a + d₁) (b + d₂) := by
      funext z ⟨p, hp⟩; obtain ⟨hp1, hp2⟩ := ha p hp
      simp only [Function.comp_apply, shiftRestrict, S]; congr 1; ext <;> omega
    rw [← hcomp, ← Measure.map_map (measurable_shiftRestrict I a b) hS,
      map_shift_burkeNatLaw hf hSymm hDiag hrev d₁ d₂]
  have h1 : (burkeNatLaw f μ ν).map (shiftRestrict I M₁ M₂) =
      (burkeNatLaw f μ ν).map (shiftRestrict I k₁ k₂) := by
    rw [show M₁ = k₁ + (M₁ - k₁) by omega, show M₂ = k₂ + (M₂ - k₂) by omega]; exact h_le hk
  have h2 : (burkeNatLaw f μ ν).map (shiftRestrict I M₁ M₂) =
      (burkeNatLaw f μ ν).map (shiftRestrict I k₁' k₂') := by
    rw [show M₁ = k₁' + (M₁ - k₁') by omega, show M₂ = k₂' + (M₂ - k₂') by omega]; exact h_le hk'
  exact h1.symm.trans h2

/-- Consistent projective family of finite-dimensional marginals on `Finset (ℤ × ℤ)`. -/
noncomputable def burkeZ2Family (f : 𝒳 × 𝒰 → 𝒳) (μ : Measure 𝒳) (ν : Measure 𝒰)
    (I : Finset (ℤ × ℤ)) : Measure (∀ _ : I, 𝒳 × 𝒰) :=
  (burkeNatLaw f μ ν).map (shiftRestrict I (shiftNatOffset₁ I) (shiftNatOffset₂ I))

/-- Definitional expansion of `burkeZ2Family`. -/
theorem burkeZ2Family_def (f : 𝒳 × 𝒰 → 𝒳) (μ : Measure 𝒳) (ν : Measure 𝒰)
    (I : Finset (ℤ × ℤ)) :
    burkeZ2Family f μ ν I =
      (burkeNatLaw f μ ν).map (shiftRestrict I (shiftNatOffset₁ I) (shiftNatOffset₂ I)) := rfl

/-- Each marginal `burkeZ2Family f μ ν I` is a probability measure. -/
theorem isProbabilityMeasure_burkeZ2Family [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    (μ : Measure 𝒳) (ν : Measure 𝒰) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (I : Finset (ℤ × ℤ)) :
    IsProbabilityMeasure (burkeZ2Family f μ ν I) :=
  have := isProbabilityMeasure_burkeNatLaw hf hSymm hDiag μ ν
  (Measure.isProbabilityMeasure_map_iff (measurable_shiftRestrict I _ _).aemeasurable).2
    inferInstance

/-- `burkeZ2Family f μ ν I` equals the pushforward by any valid nonnegative shift `(k₁, k₂)`. -/
theorem burkeZ2Family_eq_map_shift [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) (I : Finset (ℤ × ℤ)) {k₁ k₂ : ℕ}
    (hk : ∀ p ∈ I, 0 ≤ p.1 + (k₁ : ℤ) ∧ 0 ≤ p.2 + (k₂ : ℤ)) :
    burkeZ2Family f μ ν I = (burkeNatLaw f μ ν).map (shiftRestrict I k₁ k₂) :=
  map_shiftRestrict_eq hf hSymm hDiag hrev I (shiftNatOffset_nonneg I) hk

/-- The family `burkeZ2Family f μ ν` is projective on `Finset (ℤ × ℤ)`. -/
theorem isProjectiveMeasureFamily_burkeZ2Family [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    IsProjectiveMeasureFamily (α := fun _ ↦ 𝒳 × 𝒰) (burkeZ2Family f μ ν) := by
  intro I J hJI
  have hkJ : ∀ p ∈ J, 0 ≤ p.1 + (shiftNatOffset₁ I : ℤ) ∧ 0 ≤ p.2 + (shiftNatOffset₂ I : ℤ) :=
    fun p hp ↦ shiftNatOffset_nonneg I p (hJI hp)
  have hr : Measurable (Finset.restrict₂ (π := fun _ : ℤ × ℤ ↦ 𝒳 × 𝒰) hJI) :=
    measurable_pi_iff.2 fun j ↦ measurable_pi_apply (⟨j.1, hJI j.2⟩ : I)
  rw [burkeZ2Family_eq_map_shift hf hSymm hDiag hrev J hkJ, burkeZ2Family,
    Measure.map_map hr (measurable_shiftRestrict I _ _)]
  rfl

/-- **Whole-lattice `ℤ × ℤ` random field law**: Kolmogorov projective limit of `burkeZ2Family`
via `TauCeti.Measure.exists_isProjectiveLimit_of_countable`. -/
noncomputable def burkeZ2Law [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    Measure (ℤ × ℤ → 𝒳 × 𝒰) :=
  let _ : ∀ I : Finset (ℤ × ℤ), IsProbabilityMeasure (burkeZ2Family f μ ν I) :=
    isProbabilityMeasure_burkeZ2Family hf hSymm hDiag μ ν
  (TauCeti.Measure.exists_isProjectiveLimit_of_countable (X := fun _ : ℤ × ℤ ↦ 𝒳 × 𝒰)
    (burkeZ2Family f μ ν) (isProjectiveMeasureFamily_burkeZ2Family hf hSymm hDiag hrev)).choose

/-- `burkeZ2Law` is a probability measure on `ℤ × ℤ → 𝒳 × 𝒰`. -/
theorem isProbabilityMeasure_burkeZ2Law [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    IsProbabilityMeasure (burkeZ2Law hf hSymm hDiag hrev) :=
  let _ : ∀ I : Finset (ℤ × ℤ), IsProbabilityMeasure (burkeZ2Family f μ ν I) :=
    isProbabilityMeasure_burkeZ2Family hf hSymm hDiag μ ν
  (TauCeti.Measure.exists_isProjectiveLimit_of_countable (X := fun _ : ℤ × ℤ ↦ 𝒳 × 𝒰)
    (burkeZ2Family f μ ν)
    (isProjectiveMeasureFamily_burkeZ2Family hf hSymm hDiag hrev)).choose_spec.1

/-- `burkeZ2Law` is the projective limit of `burkeZ2Family`. -/
theorem isProjectiveLimit_burkeZ2Law [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    IsProjectiveLimit (burkeZ2Law hf hSymm hDiag hrev) (burkeZ2Family f μ ν) :=
  let _ : ∀ I : Finset (ℤ × ℤ), IsProbabilityMeasure (burkeZ2Family f μ ν I) :=
    isProbabilityMeasure_burkeZ2Family hf hSymm hDiag μ ν
  (TauCeti.Measure.exists_isProjectiveLimit_of_countable (X := fun _ : ℤ × ℤ ↦ 𝒳 × 𝒰)
    (burkeZ2Family f μ ν)
    (isProjectiveMeasureFamily_burkeZ2Family hf hSymm hDiag hrev)).choose_spec.2

/-- **Translation invariance on `ℤ × ℤ`**: `burkeZ2Law` is invariant under every lattice shift
`(n, t) ↦ (n + a, t + b)` for `(a, b) : ℤ × ℤ`. -/
theorem map_shift_burkeZ2Law [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) (a b : ℤ) :
    (burkeZ2Law hf hSymm hDiag hrev).map (fun z (p : ℤ × ℤ) ↦ z (p.1 + a, p.2 + b)) =
      burkeZ2Law hf hSymm hDiag hrev := by
  classical
  have _ : ∀ I : Finset (ℤ × ℤ), IsProbabilityMeasure (burkeZ2Family f μ ν I) :=
    isProbabilityMeasure_burkeZ2Family hf hSymm hDiag μ ν
  have hlim := isProjectiveLimit_burkeZ2Law hf hSymm hDiag hrev
  refine (hlim.unique (fun I ↦ ?_)).symm
  let S : (ℤ × ℤ → 𝒳 × 𝒰) → (ℤ × ℤ → 𝒳 × 𝒰) := fun z p ↦ z (p.1 + a, p.2 + b)
  have hS : Measurable S := measurable_pi_iff.2 fun p ↦ measurable_pi_apply (p.1 + a, p.2 + b)
  let I' : Finset (ℤ × ℤ) := I.image (fun p ↦ (p.1 + a, p.2 + b))
  let e : (∀ _ : I', 𝒳 × 𝒰) → (∀ _ : I, 𝒳 × 𝒰) :=
    fun y p ↦ y ⟨(p.1.1 + a, p.1.2 + b), Finset.mem_image_of_mem _ p.2⟩
  have he : Measurable e := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  have hcomp : I.restrict ∘ S = e ∘ I'.restrict := rfl
  rw [Measure.map_map (Finset.measurable_restrict I) hS, hcomp,
    ← Measure.map_map he (Finset.measurable_restrict I'), hlim I']
  let k₁ : ℕ := max (shiftNatOffset₁ I') (-a).toNat
  let k₂ : ℕ := max (shiftNatOffset₂ I') (-b).toNat
  have hk' : ∀ q ∈ I', 0 ≤ q.1 + (k₁ : ℤ) ∧ 0 ≤ q.2 + (k₂ : ℤ) := fun q hq ↦ by
    have h0 := shiftNatOffset_nonneg I' q hq; omega
  let m₁ : ℕ := (a + (k₁ : ℤ)).toNat; let m₂ : ℕ := (b + (k₂ : ℤ)).toNat
  have hm_valid : ∀ p ∈ I, 0 ≤ p.1 + (m₁ : ℤ) ∧ 0 ≤ p.2 + (m₂ : ℤ) := fun p hp ↦ by
    have hq := hk' (p.1 + a, p.2 + b) (Finset.mem_image_of_mem _ hp); omega
  rw [burkeZ2Family_eq_map_shift hf hSymm hDiag hrev I' hk',
    burkeZ2Family_eq_map_shift hf hSymm hDiag hrev I hm_valid,
    Measure.map_map he (measurable_shiftRestrict I' k₁ k₂)]
  congr 1; funext z ⟨p, hp⟩
  simp only [Function.comp_apply, e, shiftRestrict]; congr 1; ext <;> omega

/-- **Coupled lattice recurrence almost surely on `ℤ × ℤ`**: under `burkeZ2Law`, almost every
configuration `z : ℤ × ℤ → 𝒳 × 𝒰` satisfies
`((z (n, t + 1)).1, (z (n + 1, t)).2) = augmentationMap f (z (n, t))` simultaneously for all
`(n, t) : ℤ × ℤ`. -/
theorem ae_burkeZ2Law_rec [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    ∀ᵐ z ∂burkeZ2Law hf hSymm hDiag hrev,
      ∀ n t : ℤ, ((z (n, t + 1)).1, (z (n + 1, t)).2) = augmentationMap f (z (n, t)) := by
  classical
  have _ := isProbabilityMeasure_burkeZ2Law hf hSymm hDiag hrev
  rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro t
  let p₀ : ℤ × ℤ := (n, t); let p₁ : ℤ × ℤ := (n, t + 1); let p₂ : ℤ × ℤ := (n + 1, t)
  let I : Finset (ℤ × ℤ) := {p₀, p₁, p₂}
  have hp₀ : p₀ ∈ I := by simp [I]
  have hp₁ : p₁ ∈ I := by simp [I]
  have hp₂ : p₂ ∈ I := by simp [I]
  let E : Set (∀ _ : I, 𝒳 × 𝒰) :=
    {y | ((y ⟨p₁, hp₁⟩).1, (y ⟨p₂, hp₂⟩).2) = augmentationMap f (y ⟨p₀, hp₀⟩)}
  have haug : Measurable (augmentationMap f) :=
    hf.prodMk (measurable_augmentationFun_of_standardBorel hf hSymm hDiag)
  have hE_meas : MeasurableSet E := measurableSet_eq_fun
    ((measurable_fst.comp (measurable_pi_apply (⟨p₁, hp₁⟩ : I))).prodMk
      (measurable_snd.comp (measurable_pi_apply (⟨p₂, hp₂⟩ : I))))
    (haug.comp (measurable_pi_apply (⟨p₀, hp₀⟩ : I)))
  have hlim := isProjectiveLimit_burkeZ2Law hf hSymm hDiag hrev
  have hprob : burkeZ2Law hf hSymm hDiag hrev (I.restrict ⁻¹' E) = 1 := by
    rw [← Measure.map_apply (Finset.measurable_restrict I) hE_meas, hlim I, burkeZ2Family,
      Measure.map_apply (measurable_shiftRestrict I _ _) hE_meas, burkeNatLaw,
      Measure.map_apply (measurable_burkeField2D hf hSymm hDiag)
        (hE_meas.preimage (measurable_shiftRestrict I _ _))]
    have huniv : (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ burkeField2D f q.1 q.2) ⁻¹'
        (shiftRestrict I (shiftNatOffset₁ I) (shiftNatOffset₂ I) ⁻¹' E) = Set.univ := by
      ext ⟨r, c⟩
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, E]
      have h0 := shiftNatOffset_nonneg I p₀ hp₀
      let n' := (n + (shiftNatOffset₁ I : ℤ)).toNat
      let t' := (t + (shiftNatOffset₂ I : ℤ)).toNat
      have hn' : (n + 1 + (shiftNatOffset₁ I : ℤ)).toNat = n' + 1 := by
        dsimp [n', p₀] at h0 ⊢; omega
      have ht' : (t + 1 + (shiftNatOffset₂ I : ℤ)).toNat = t' + 1 := by
        dsimp [t', p₀] at h0 ⊢; omega
      change (fieldX f r c (n + (shiftNatOffset₁ I : ℤ)).toNat
            (t + 1 + (shiftNatOffset₂ I : ℤ)).toNat,
          fieldU f r c (n + 1 + (shiftNatOffset₁ I : ℤ)).toNat
            (t + (shiftNatOffset₂ I : ℤ)).toNat) =
        augmentationMap f (fieldX f r c n' t', fieldU f r c n' t')
      rw [hn', ht']; exact burkeField2D_rec f r c n' t'
    rw [huniv, measure_univ]
  rw [ae_iff]
  change (burkeZ2Law hf hSymm hDiag hrev) (I.restrict ⁻¹' E)ᶜ = 0
  rw [measure_compl ((Finset.measurable_restrict I) hE_meas) (measure_ne_top _ _), hprob,
    measure_univ, tsub_self]

/-- **Single-site marginal of `burkeZ2Law`**: at every `(n, t) : ℤ × ℤ`, `(X_n^t, U_n^t)` has
law `μ.prod ν`. -/
theorem map_eval_burkeZ2Law [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) (n t : ℤ) :
    (burkeZ2Law hf hSymm hDiag hrev).map (fun z ↦ z (n, t)) = μ.prod ν := by
  let I : Finset (ℤ × ℤ) := {(n, t)}
  have hmem : (n, t) ∈ I := Finset.mem_singleton_self _
  let π : (∀ _ : I, 𝒳 × 𝒰) → 𝒳 × 𝒰 := fun y ↦ y ⟨(n, t), hmem⟩
  have hπ : Measurable π := measurable_pi_apply (⟨(n, t), hmem⟩ : I)
  have hlim := isProjectiveLimit_burkeZ2Law hf hSymm hDiag hrev I
  let k₁ := shiftNatOffset₁ I; let k₂ := shiftNatOffset₂ I
  let a := (n + (k₁ : ℤ)).toNat; let b := (t + (k₂ : ℤ)).toNat
  let S : (ℕ × ℕ → 𝒳 × 𝒰) → (ℕ × ℕ → 𝒳 × 𝒰) := fun z p ↦ z (a + p.1, b + p.2)
  have hmS : Measurable S := measurable_pi_iff.2 fun p ↦ measurable_pi_apply (a + p.1, b + p.2)
  have hm0 : Measurable (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ z (0, 0)) := measurable_pi_apply (0, 0)
  have hmF := measurable_burkeField2D hf hSymm hDiag
  have h0_eval : (burkeNatLaw f μ ν).map (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ z (0, 0)) = μ.prod ν := by
    rw [burkeNatLaw, Measure.map_map hm0 hmF]
    have hcomp : (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ z (0, 0)) ∘
          (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ burkeField2D f q.1 q.2) =
        fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ (q.1 0, q.2 0) := by
      funext ⟨r, c⟩; simp [burkeField2D_apply, fieldX_zero, fieldU_zero]
    rw [hcomp]
    exact (Measure.map_prod_map (Measure.infinitePi fun _ : ℕ ↦ μ)
      (Measure.infinitePi fun _ : ℕ ↦ ν) (measurable_pi_apply 0) (measurable_pi_apply 0)).symm.trans
      (by simp [Measure.infinitePi_map_eval])
  have hcomp_eval : (π ∘ shiftRestrict I k₁ k₂) ∘
        (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ burkeField2D f q.1 q.2) =
      (fun z : ℕ × ℕ → 𝒳 × 𝒰 ↦ z (0, 0)) ∘
        (S ∘ (fun q : (ℕ → 𝒳) × (ℕ → 𝒰) ↦ burkeField2D f q.1 q.2)) := by
    funext ⟨r, c⟩; simp [π, shiftRestrict, S, a, b, k₁, k₂]
  rw [show (fun z : ℤ × ℤ → 𝒳 × 𝒰 ↦ z (n, t)) = π ∘ I.restrict from rfl,
    ← Measure.map_map hπ (Finset.measurable_restrict I), hlim, burkeZ2Family,
    Measure.map_map hπ (measurable_shiftRestrict I _ _), burkeNatLaw,
    Measure.map_map (hπ.comp (measurable_shiftRestrict I _ _)) hmF,
    hcomp_eval, ← Measure.map_map hm0 (hmS.comp hmF),
    ← Measure.map_map hmS hmF, ← burkeNatLaw,
    map_shift_burkeNatLaw hf hSymm hDiag hrev a b, h0_eval]

/-- Horizontal index relabeling `(X_n^t, U_n^t) := ((z (n - 1, t)).1, (z (n, t)).2)` converting
the `0`-based lattice field into the indexing `(X_n^{t+1}, U_n^t) = H(X_n^t, U_{n-1}^t)` of
equation `(6)` (`\eqref{crosas}`) in `RMK.tex`. -/
def crosasRelabel (z : ℤ × ℤ → 𝒳 × 𝒰) (p : ℤ × ℤ) : 𝒳 × 𝒰 :=
  ((z (p.1 - 1, p.2)).1, (z p).2)

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] in
/-- Definitional expansion of `crosasRelabel`. -/
theorem crosasRelabel_def (z : ℤ × ℤ → 𝒳 × 𝒰) (p : ℤ × ℤ) :
    crosasRelabel z p = ((z (p.1 - 1, p.2)).1, (z p).2) := rfl

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] in
/-- Application lemma for `crosasRelabel`. -/
@[simp, grind =]
theorem crosasRelabel_apply (z : ℤ × ℤ → 𝒳 × 𝒰) (n t : ℤ) :
    crosasRelabel z (n, t) = ((z (n - 1, t)).1, (z (n, t)).2) := rfl

private theorem measurable_crosasRelabel :
    Measurable (crosasRelabel (𝒳 := 𝒳) (𝒰 := 𝒰)) :=
  measurable_pi_iff.2 fun p ↦
    (measurable_fst.comp (measurable_pi_apply (p.1 - 1, p.2))).prodMk
      (measurable_snd.comp (measurable_pi_apply p))

/-- **Whole-lattice `ℤ × ℤ` random field law in `\eqref{crosas}` indexing**: pushforward of
`burkeZ2Law` under `crosasRelabel`, directly satisfying
`(X_n^{t+1}, U_n^t) = augmentationMap f (X_n^t, U_{n-1}^t)` for all `(n, t) : ℤ × ℤ`. -/
noncomputable def burkeZ2CrosasLaw [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    Measure (ℤ × ℤ → 𝒳 × 𝒰) :=
  (burkeZ2Law hf hSymm hDiag hrev).map crosasRelabel

/-- `burkeZ2CrosasLaw` is a probability measure on `ℤ × ℤ → 𝒳 × 𝒰`. -/
theorem isProbabilityMeasure_burkeZ2CrosasLaw [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    IsProbabilityMeasure (burkeZ2CrosasLaw hf hSymm hDiag hrev) := by
  have _ := isProbabilityMeasure_burkeZ2Law hf hSymm hDiag hrev
  exact (Measure.isProbabilityMeasure_map_iff measurable_crosasRelabel.aemeasurable).2 inferInstance

/-- **Translation invariance of `burkeZ2CrosasLaw` on `ℤ × ℤ`**: `burkeZ2CrosasLaw` is invariant
under every lattice shift `(n, t) ↦ (n + a, t + b)` for `(a, b) : ℤ × ℤ`. -/
theorem map_shift_burkeZ2CrosasLaw [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) (a b : ℤ) :
    (burkeZ2CrosasLaw hf hSymm hDiag hrev).map (fun z (p : ℤ × ℤ) ↦ z (p.1 + a, p.2 + b)) =
      burkeZ2CrosasLaw hf hSymm hDiag hrev := by
  let S : (ℤ × ℤ → 𝒳 × 𝒰) → (ℤ × ℤ → 𝒳 × 𝒰) := fun z p ↦ z (p.1 + a, p.2 + b)
  have hS : Measurable S := measurable_pi_iff.2 fun p ↦ measurable_pi_apply (p.1 + a, p.2 + b)
  have hcomm : S ∘ crosasRelabel = crosasRelabel ∘ S := by
    funext z ⟨n, t⟩
    simp only [Function.comp_apply, S, crosasRelabel_apply]
    have hn : n + a - 1 = n - 1 + a := by omega
    rw [hn]
  rw [burkeZ2CrosasLaw, Measure.map_map hS measurable_crosasRelabel, hcomm,
    ← Measure.map_map measurable_crosasRelabel hS, map_shift_burkeZ2Law hf hSymm hDiag hrev a b]

/-- **Equation `\eqref{crosas}` almost surely on `ℤ × ℤ`**: under `burkeZ2CrosasLaw`, almost every
configuration `w : ℤ × ℤ → 𝒳 × 𝒰` satisfies
`((w (n, t + 1)).1, (w (n, t)).2) = augmentationMap f ((w (n, t)).1, (w (n - 1, t)).2)`
simultaneously for all `(n, t) : ℤ × ℤ`. -/
theorem ae_burkeZ2CrosasLaw_rec [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    ∀ᵐ w ∂burkeZ2CrosasLaw hf hSymm hDiag hrev,
      ∀ n t : ℤ,
        ((w (n, t + 1)).1, (w (n, t)).2) =
          augmentationMap f ((w (n, t)).1, (w (n - 1, t)).2) := by
  have haug : Measurable (augmentationMap f) :=
    hf.prodMk (measurable_augmentationFun_of_standardBorel hf hSymm hDiag)
  have hmSet : MeasurableSet {w : ℤ × ℤ → 𝒳 × 𝒰 |
      ∀ n t : ℤ, ((w (n, t + 1)).1, (w (n, t)).2) =
        augmentationMap f ((w (n, t)).1, (w (n - 1, t)).2)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun t ↦ measurableSet_eq_fun ?_ ?_
    · exact (measurable_fst.comp (measurable_pi_apply (n, t + 1))).prodMk
        (measurable_snd.comp (measurable_pi_apply (n, t)))
    · exact haug.comp ((measurable_fst.comp (measurable_pi_apply (n, t))).prodMk
        (measurable_snd.comp (measurable_pi_apply (n - 1, t))))
  rw [burkeZ2CrosasLaw, ae_map_iff measurable_crosasRelabel.aemeasurable hmSet]
  filter_upwards [ae_burkeZ2Law_rec hf hSymm hDiag hrev] with z hz n t
  simpa [crosasRelabel_apply, sub_add_cancel] using hz (n - 1) t

/-- **Input-pair marginal of `burkeZ2CrosasLaw`**: at every `(n, t) : ℤ × ℤ`, `(X_n^t, U_{n-1}^t)`
has law `μ.prod ν`. -/
theorem map_inputPair_burkeZ2CrosasLaw [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) (n t : ℤ) :
    (burkeZ2CrosasLaw hf hSymm hDiag hrev).map
        (fun w ↦ ((w (n, t)).1, (w (n - 1, t)).2)) = μ.prod ν := by
  have hm : Measurable (fun w : ℤ × ℤ → 𝒳 × 𝒰 ↦ ((w (n, t)).1, (w (n - 1, t)).2)) :=
    (measurable_fst.comp (measurable_pi_apply (n, t))).prodMk
      (measurable_snd.comp (measurable_pi_apply (n - 1, t)))
  rw [burkeZ2CrosasLaw, Measure.map_map hm measurable_crosasRelabel]
  exact map_eval_burkeZ2Law hf hSymm hDiag hrev (n - 1) t

end BurkeZ2

end Papers.arxiv_2408_08646
