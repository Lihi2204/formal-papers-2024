module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, Armando Reyes, "Smooth
   geometry of skew PBW extensions over commutative polynomial rings I", arXiv:2409.18947,
   https://arxiv.org/abs/2409.18947v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18947.SingleVar

/-!
# Two-Generator Single-Variable Skew PBW Extensions (Section 3.1)

Formalizes Proposition 3.2 and Theorem 3.3 of
Andrés Rubiano and Armando Reyes, *Smooth geometry of skew PBW extensions over commutative
polynomial rings I* (`arXiv:2409.18947v1`):

- `IsSingleVar2Table1Valid`: cases `(a)–(e)`, `(g)`, `(i)` of Table 1 (`L601–630`), with
  `(g₂)` repaired from `c_{1,2} = a₁⁻¹` to `c_{1,2} = a₁`.
- `IsSingleVar2Invalid`: cases `(f)` and `(h)` of Table 1 (`L621, 627`), proved inconsistent in
  `singleVar2_invalid_no_solution`.
- `IsSingleVar2ExactAuto` and `singleVar2_auto_iff_exact`: exact necessary and sufficient
  criteria for simultaneous automorphism extension of `ν_t, ν_{x₁}, ν_{x₂}`.
- `singleVar2_table1_auto_and_comm` (Proposition 3.2) and `singleVar2_table1_isDifferentiallySmooth`
  (Theorem 3.3).

## Formalization Notes

See `Papers.arxiv_2409_18947.ErrataOneVar` and `Papers/arxiv_2409_18947/README.md` for Table 1
`(g₂)` (`c_{1,2} = a₁⁻¹` vs. `a₁`) and the branches omitted from Table 1 in Proposition 3.2.
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus Polynomial SkewPBW

section Prop32Thm33

/-- Valid cases `(a)–(e), (g), (i)` of Table 1 (`L601–630`) in Proposition 3.2
(`\ref{autoSkewPBW}`), with `(g₂)` corrected to `c_{1,2} = a₁` (Table 1 prints `a₁⁻¹`). -/
def IsSingleVar2Table1Valid {k : Type*} [Field k] (a : Fin 2 → kˣ) (b : Fin 2 → k)
    (p : Fin 2 → Polynomial k) (c : Fin 2 → Fin 2 → kˣ) (q0 : Fin 2 → Fin 2 → k)
    (qk : Fin 2 → Fin 2 → Fin 2 → k) : Prop :=
  qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
  ( ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧
      ((p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0) ∨ c 0 1 = 1))
  ∨ ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0 ∧
      (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
        (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
  ∨ ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧
      (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
        (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
  ∨ ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0 ∧
      (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
        (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
  ∨ ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧
      ((p 0 = 0 ∧ (∃ c1 : k, p 1 = C c1 * (X + C (b 1 / ((a 1 : k) - 1)))) ∧ c 0 1 = 1) ∨
        ((∃ c0 : k, p 0 = C c0) ∧ p 1 = 0 ∧ c 0 1 = (a 1)⁻¹) ∨
        (p 0 = 0 ∧ p 1 = 0 ∧ c 0 1 ≠ 1 ∧ c 0 1 ≠ (a 1)⁻¹)))
  ∨ ((a 0 : k) ≠ 1 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧ q0 0 1 = 0 ∧
      (((∃ c0 : k, p 0 = C c0 * (X + C (b 0 / ((a 0 : k) - 1)))) ∧ p 1 = 0 ∧ c 0 1 = 1) ∨
        (p 0 = 0 ∧ (∃ c1 : k, p 1 = C c1) ∧ c 0 1 = a 0) ∨
        (p 0 = 0 ∧ p 1 = 0 ∧ c 0 1 ≠ 1 ∧ c 0 1 ≠ a 0)))
  ∨ ((a 0 : k) ≠ 1 ∧ (a 1 : k) ≠ 1 ∧ b 0 = 0 ∧ b 1 = 0 ∧ q0 0 1 = 0 ∧ c 0 1 = 1 ∧
      ∃ c0 c1 : k, p 0 = C c0 * X ∧ p 1 = C c1 * X) )

theorem isSingleVar2Table1Valid_def {k : Type*} [Field k] (a : Fin 2 → kˣ) (b : Fin 2 → k)
    (p : Fin 2 → Polynomial k) (c : Fin 2 → Fin 2 → kˣ) (q0 : Fin 2 → Fin 2 → k)
    (qk : Fin 2 → Fin 2 → Fin 2 → k) :
    IsSingleVar2Table1Valid a b p c q0 qk =
      (qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
      ( ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧
          ((p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0) ∨ c 0 1 = 1))
      ∨ ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0 ∧
          (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
      ∨ ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧
          (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
      ∨ ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0 ∧
          (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
      ∨ ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧
          ((p 0 = 0 ∧ (∃ c1 : k, p 1 = C c1 * (X + C (b 1 / ((a 1 : k) - 1)))) ∧ c 0 1 = 1) ∨
            ((∃ c0 : k, p 0 = C c0) ∧ p 1 = 0 ∧ c 0 1 = (a 1)⁻¹) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ c 0 1 ≠ 1 ∧ c 0 1 ≠ (a 1)⁻¹)))
      ∨ ((a 0 : k) ≠ 1 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧ q0 0 1 = 0 ∧
          (((∃ c0 : k, p 0 = C c0 * (X + C (b 0 / ((a 0 : k) - 1)))) ∧ p 1 = 0 ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ (∃ c1 : k, p 1 = C c1) ∧ c 0 1 = a 0) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ c 0 1 ≠ 1 ∧ c 0 1 ≠ a 0)))
      ∨ ((a 0 : k) ≠ 1 ∧ (a 1 : k) ≠ 1 ∧ b 0 = 0 ∧ b 1 = 0 ∧ q0 0 1 = 0 ∧ c 0 1 = 1 ∧
          ∃ c0 c1 : k, p 0 = C c0 * X ∧ p 1 = C c1 * X) )) := by
  rfl

theorem isSingleVar2Table1Valid_iff {k : Type*} [Field k] (a : Fin 2 → kˣ) (b : Fin 2 → k)
    (p : Fin 2 → Polynomial k) (c : Fin 2 → Fin 2 → kˣ) (q0 : Fin 2 → Fin 2 → k)
    (qk : Fin 2 → Fin 2 → Fin 2 → k) :
    IsSingleVar2Table1Valid a b p c q0 qk ↔
      qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
      ( ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧
          ((p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0) ∨ c 0 1 = 1))
      ∨ ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0 ∧
          (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
      ∨ ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧
          (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
      ∨ ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0 ∧
          (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
      ∨ ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧
          ((p 0 = 0 ∧ (∃ c1 : k, p 1 = C c1 * (X + C (b 1 / ((a 1 : k) - 1)))) ∧ c 0 1 = 1) ∨
            ((∃ c0 : k, p 0 = C c0) ∧ p 1 = 0 ∧ c 0 1 = (a 1)⁻¹) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ c 0 1 ≠ 1 ∧ c 0 1 ≠ (a 1)⁻¹)))
      ∨ ((a 0 : k) ≠ 1 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧ q0 0 1 = 0 ∧
          (((∃ c0 : k, p 0 = C c0 * (X + C (b 0 / ((a 0 : k) - 1)))) ∧ p 1 = 0 ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ (∃ c1 : k, p 1 = C c1) ∧ c 0 1 = a 0) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ c 0 1 ≠ 1 ∧ c 0 1 ≠ a 0)))
      ∨ ((a 0 : k) ≠ 1 ∧ (a 1 : k) ≠ 1 ∧ b 0 = 0 ∧ b 1 = 0 ∧ q0 0 1 = 0 ∧ c 0 1 = 1 ∧
          ∃ c0 c1 : k, p 0 = C c0 * X ∧ p 1 = C c1 * X) ) := by
  exact Iff.rfl

/-- Cases `(f)` and `(h)` of Table 1 (`L621`, `L627`) where no simultaneous automorphism
extension exists. -/
def IsSingleVar2Invalid {k : Type*} [Field k] (a : Fin 2 → kˣ) (b : Fin 2 → k) : Prop :=
  ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) ≠ 1) ∨
    ((a 0 : k) ≠ 1 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0)

theorem isSingleVar2Invalid_def {k : Type*} [Field k] (a : Fin 2 → kˣ) (b : Fin 2 → k) :
    IsSingleVar2Invalid a b =
      (((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) ≠ 1) ∨
        ((a 0 : k) ≠ 1 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0)) := by
  rfl

theorem isSingleVar2Invalid_iff {k : Type*} [Field k] (a : Fin 2 → kˣ) (b : Fin 2 → k) :
    IsSingleVar2Invalid a b ↔
      ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) ≠ 1) ∨
        ((a 0 : k) ≠ 1 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0) := by
  exact Iff.rfl

/-- Exact necessary and sufficient condition for simultaneous extension of `ν_t, ν_{x₁}, ν_{x₂}` in
the 2-generator single-variable case. -/
def IsSingleVar2ExactAuto {k : Type*} [Field k] (a : Fin 2 → kˣ) (b : Fin 2 → k)
    (p : Fin 2 → Polynomial k) (c : Fin 2 → Fin 2 → kˣ) (q0 : Fin 2 → Fin 2 → k)
    (qk : Fin 2 → Fin 2 → Fin 2 → k) : Prop :=
  SingleVarNuTConds a b p c q0 qk ∧ SingleVarNuXConds a b p c q0 qk

theorem isSingleVar2ExactAuto_def {k : Type*} [Field k] (a : Fin 2 → kˣ) (b : Fin 2 → k)
    (p : Fin 2 → Polynomial k) (c : Fin 2 → Fin 2 → kˣ) (q0 : Fin 2 → Fin 2 → k)
    (qk : Fin 2 → Fin 2 → Fin 2 → k) :
    IsSingleVar2ExactAuto a b p c q0 qk =
      (SingleVarNuTConds a b p c q0 qk ∧ SingleVarNuXConds a b p c q0 qk) := by
  rfl

theorem isSingleVar2ExactAuto_iff {k : Type*} [Field k] (a : Fin 2 → kˣ) (b : Fin 2 → k)
    (p : Fin 2 → Polynomial k) (c : Fin 2 → Fin 2 → kˣ) (q0 : Fin 2 → Fin 2 → k)
    (qk : Fin 2 → Fin 2 → Fin 2 → k) :
    IsSingleVar2ExactAuto a b p c q0 qk ↔
      SingleVarNuTConds a b p c q0 qk ∧ SingleVarNuXConds a b p c q0 qk := by
  exact Iff.rfl

/-- Sharp 2-generator automorphism equivalence characterizing `ν_t, ν_{x₁}, ν_{x₂}` extension. -/
theorem singleVar2_auto_iff_exact {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {x : Fin 2 → A}
    {h : IsSkewPBWExtension ι.toRingHom 2 x} {a : Fin 2 → kˣ} {b : Fin 2 → k}
    {p : Fin 2 → Polynomial k} {c : Fin 2 → Fin 2 → kˣ} {q0 : Fin 2 → Fin 2 → k}
    {qk : Fin 2 → Fin 2 → Fin 2 → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk) :
    ((∃ νt : A ≃ₐ[k] A, (∀ f : Polynomial k, νt (ι f) = ι f) ∧
        ∀ i : Fin 2, νt (x i) = (a i : k) • x i + ι (derivative (p i))) ∧
      (∀ s : Fin 2, ∃ νx : A ≃ₐ[k] A,
        (∀ f : Polynomial k, νx (ι f) = ι ((polyAffineEquiv (a s) (b s)).symm f)) ∧
        νx (x s) = x s ∧
        (∀ j : Fin 2, s < j → νx (x j) = (c s j : k) • x j + algebraMap k A (qk s j s)) ∧
        (∀ i : Fin 2, i < s →
          νx (x i) = ((c i s)⁻¹ : kˣ) • x i +
            algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)))) ↔
      IsSingleVar2ExactAuto a b p c q0 qk := by
  rw [isSingleVar2ExactAuto_iff]
  exact and_congr (singleVar_nuT_extends_iff hs) (singleVar_nuX_extends_iff hs)

/-- Negative half of Proposition 3.2 (`\ref{autoSkewPBW}`): in cases `(f)` and `(h)` of Table 1,
`ν_t, ν_{x₁}, ν_{x₂}` cannot simultaneously extend to algebra automorphisms. -/
theorem singleVar2_invalid_no_solution {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {x : Fin 2 → A}
    {h : IsSkewPBWExtension ι.toRingHom 2 x} {a : Fin 2 → kˣ} {b : Fin 2 → k}
    {p : Fin 2 → Polynomial k} {c : Fin 2 → Fin 2 → kˣ} {q0 : Fin 2 → Fin 2 → k}
    {qk : Fin 2 → Fin 2 → Fin 2 → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (hinv : IsSingleVar2Invalid a b) :
    ¬ ((∃ νt : A ≃ₐ[k] A, (∀ f : Polynomial k, νt (ι f) = ι f) ∧
          ∀ i : Fin 2, νt (x i) = (a i : k) • x i + ι (derivative (p i))) ∧
        (∀ s : Fin 2, ∃ νx : A ≃ₐ[k] A,
          (∀ f : Polynomial k, νx (ι f) = ι ((polyAffineEquiv (a s) (b s)).symm f)) ∧
          νx (x s) = x s ∧
          (∀ j : Fin 2, s < j → νx (x j) = (c s j : k) • x j + algebraMap k A (qk s j s)) ∧
          (∀ i : Fin 2, i < s →
            νx (x i) = ((c i s)⁻¹ : kˣ) • x i +
              algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)))) := by
  rw [singleVar2_auto_iff_exact hs, isSingleVar2ExactAuto_iff, singleVarNuXConds_iff]
  rw [isSingleVar2Invalid_iff] at hinv
  rintro ⟨_, hX⟩
  have hbr := hX.2.1 0 1 (by decide)
  rcases hinv with ⟨ha0, hb0, ha1⟩ | ⟨ha0, ha1, hb1⟩
  · rw [ha0, sub_self, mul_zero] at hbr
    exact mul_ne_zero hb0 (sub_ne_zero.mpr ha1) hbr
  · rw [ha1, sub_self, mul_zero] at hbr
    exact mul_ne_zero hb1 (sub_ne_zero.mpr ha0) hbr.symm

private lemma singleVar2_table1_to_conds {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {x : Fin 2 → A}
    {h : IsSkewPBWExtension ι.toRingHom 2 x} {a : Fin 2 → kˣ} {b : Fin 2 → k}
    {p : Fin 2 → Polynomial k} {c : Fin 2 → Fin 2 → kˣ} {q0 : Fin 2 → Fin 2 → k}
    {qk : Fin 2 → Fin 2 → Fin 2 → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ht : IsSingleVar2Table1Valid a b p c q0 qk) :
    SingleVarNuTConds a b p c q0 qk ∧ SingleVarNuXConds a b p c q0 qk := by
  rw [isSingleVar2Table1Valid_iff] at ht
  rw [singleVarNuTConds_iff, singleVarNuXConds_iff]
  rcases ht with ⟨hq1, hq2, hcases⟩
  have hqk0 : ∀ l : Fin 2, qk 0 1 l = 0 := fun l ↦ by fin_cases l <;> assumption
  have hlt2 : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hvar_of : (∀ s : Fin 2, ((spbwVarU c s 1 : k) * (spbwVarU c s 0 : k) - 1) * q0 0 1 = 0) →
      SkewPBWVarAutoConds c q0 qk := fun hq0 ↦
    (skewPBWVarAutoConds_iff c q0 qk).mpr fun s i j hij ↦ by
      obtain ⟨rfl, rfl⟩ := hlt2 i j hij
      refine (skewPBWVarAutoSlice_iff c q0 qk s 0 1).mpr
        ⟨fun hs0 hs1 ↦ by fin_cases s <;> simp_all, ?_, ?_,
          fun l hls hl0 hl1 ↦ by fin_cases l <;> simp_all, ?_⟩
      · rw [hq1, mul_zero]; fin_cases s <;> simp [spbwVarW_of_lt, hq1]
      · rw [hq2, mul_zero]; fin_cases s <;> simp [spbwVarW_of_gt, hq2]
      · have hw : ∀ l : Fin 2, spbwVarW c qk s l = 0 := fun l ↦ by
          fin_cases s <;> fin_cases l <;> simp [spbwVarW_of_lt, spbwVarW_of_gt, hq1, hq2]
        simp [hq0 s, hw, hqk0]
  have hshift_ode : ∀ (u : kˣ) (v w : k), (u : k) ≠ 1 →
      (C ((u : k) - 1) * X + C v) * derivative (C w * (X + C (v / ((u : k) - 1)))) =
        C ((u : k) - 1) * (C w * (X + C (v / ((u : k) - 1)))) := fun u v w hu ↦ by
    have hu0 : (u : k) - 1 ≠ 0 := sub_ne_zero.mpr hu
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_add, derivative_X,
      mul_one, add_zero]
    calc (C ((u : k) - 1) * X + C v) * C w
        = C w * (C ((u : k) - 1) * X + C (((u : k) - 1) * (v / ((u : k) - 1)))) := by
          rw [mul_div_cancel₀ v hu0, mul_comm]
      _ = C ((u : k) - 1) * (C w * (X + C (v / ((u : k) - 1)))) := by
          simp only [map_mul, mul_add]; ring
  have hshift_self : ∀ (u : kˣ) (v w : k), (u : k) ≠ 1 →
      (polyAffineEquiv u v).symm (C w * (X + C (v / ((u : k) - 1)))) =
        (u⁻¹ : kˣ) • (C w * (X + C (v / ((u : k) - 1)))) := fun u v w hu ↦ by
    have hu0 : (u : k) - 1 ≠ 0 := sub_ne_zero.mpr hu
    have hconst : -(((u⁻¹ : kˣ) : k) * v) + v / ((u : k) - 1) =
        ((u⁻¹ : kˣ) : k) * (v / ((u : k) - 1)) := by
      rw [Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero, hu0]
      ring
    rw [map_mul, map_add, polyAffineEquiv_symm_X, ← Polynomial.algebraMap_eq, AlgEquiv.commutes,
      AlgEquiv.commutes, Polynomial.algebraMap_eq, Units.smul_def, Polynomial.smul_eq_C_mul]
    calc C w * (C ((u⁻¹ : kˣ) : k) * (X - C v) + C (v / ((u : k) - 1)))
        = C w * (C ((u⁻¹ : kˣ) : k) * X +
            C (-(((u⁻¹ : kˣ) : k) * v) + v / ((u : k) - 1))) := by
          simp only [map_add, map_neg, map_mul]; ring
      _ = C w * (C ((u⁻¹ : kˣ) : k) * X + C (((u⁻¹ : kˣ) : k) * (v / ((u : k) - 1)))) := by
          rw [hconst]
      _ = C ((u⁻¹ : kˣ) : k) * (C w * (X + C (v / ((u : k) - 1)))) := by
          simp only [map_mul]; ring
  have hAff1 : ∀ (v : k) (f : Polynomial k),
      (polyAffineEquiv (1 : kˣ) v).symm f = f.comp (X - C v) := fun v f ↦ by
    have heq : (polyAffineEquiv (1 : kˣ) v).symm.toAlgHom = polyAffineEndo (1 : k) (-v) :=
      Polynomial.algHom_ext (by simp [sub_eq_add_neg])
    change (polyAffineEquiv (1 : kˣ) v).symm.toAlgHom f = _
    rw [heq, polyAffineEndo_apply]
    simp [sub_eq_add_neg]
  have hAff1_zero : ∀ f : Polynomial k, (polyAffineEquiv (1 : kˣ) 0).symm f = f := fun f ↦ by
    simp [hAff1]
  have hC_symm : ∀ (u : kˣ) (v w : k), (polyAffineEquiv u v).symm (C w) = C w := fun u v w ↦ by
    rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_eq]
  have hu01 : spbwVarU c 0 1 = c 0 1 := spbwVarU_of_lt (by decide)
  have hw01 : spbwVarW c qk 0 1 = qk 0 1 0 := spbwVarW_of_lt (by decide)
  have hu10 : spbwVarU c 1 0 = (c 0 1)⁻¹ := spbwVarU_of_gt (by decide)
  have hw10 : spbwVarW c qk 1 0 = -(((c 0 1)⁻¹ : kˣ) : k) * qk 0 1 1 := spbwVarW_of_gt (by decide)
  rcases hcases with ⟨ha0, hb0, ha1, hb1, ⟨hp0, hp1, hq0⟩ | ⟨hc1⟩⟩ |
      ⟨ha0, hb0, ha1, hb1, ⟨⟨c0, c1, hp0, hp1⟩, hc1⟩ | ⟨hp0, hp1, hq0⟩⟩ |
      ⟨ha0, hb0, ha1, hb1, ⟨⟨c0, c1, hp0, hp1⟩, hc1⟩ | ⟨hp0, hp1, hq0⟩⟩ |
      ⟨ha0, hb0, ha1, hb1, ⟨⟨c0, c1, hp0, hp1⟩, hc1⟩ | ⟨hp0, hp1, hq0⟩⟩ |
      ⟨ha0, hb0, ha1, hq0, hEsub⟩ |
      ⟨ha0, ha1, hb1, hq0, hGsub⟩ |
      ⟨ha0, ha1, hb0, hb1, hq0, hc1, c0, c1, hp0, hp1⟩
  · refine ⟨⟨fun i ↦ by fin_cases i <;> simp [ha0, hb0, ha1, hb1, hp0, hp1],
        fun i j hij ↦ by
          obtain ⟨rfl, rfl⟩ := hlt2 i j hij
          simp [hp0, hp1, hq0, hq1, hq2, hqk0]⟩,
      ⟨fun s ↦ by fin_cases s <;> simp [hp0, hp1],
       fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha0, hb0, ha1, hb1],
       fun s r _ ↦ by
         fin_cases s <;> fin_cases r <;> simp [hp0, hp1, spbwVarW_of_lt, spbwVarW_of_gt,
           hq1, hq2, ha0, ha1, hb0, hb1],
       hvar_of (fun s ↦ by simp [hq0])⟩⟩
  · have ha0u : a 0 = 1 := Units.ext ha0
    have ha1u : a 1 = 1 := Units.ext ha1
    have hassoc := (singleVar_assoc_deriv_eq_of_one_zero hs (by decide : (0 : Fin 2) < 1)
      ha0 hb0 ha1 hb1 (congrArg Units.val hc1) hqk0).2
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp [ha0, hb0, ha1, hb1],
        fun i j hij ↦ by
          obtain ⟨rfl, rfl⟩ := hlt2 i j hij
          refine ⟨fun r hr0 hr1 ↦ by fin_cases r <;> simp at hr0 hr1, ?_, ?_, ?_⟩
          · simp [ha0, hb0, hc1, hq1, polyAffineEndo_one_zero]
          · simp [ha1, hb1, hc1, hq2, polyAffineEndo_one_zero]
          · rw [ha0, ha1, hb0, hb1, hc1, Units.val_one, mul_one, sub_self, zero_mul, map_zero,
              zero_add, polyDividedDiff_one_zero, polyDividedDiff_one_zero, Fin.sum_univ_two,
              hq1, hq2]
            simp only [C_1, one_mul, map_zero, zero_mul, add_zero, sub_zero, sub_self]
            exact sub_eq_zero.mpr hassoc⟩,
      ⟨fun s ↦ by fin_cases s <;> simp [ha0u, ha1u, hb0, hb1, hAff1],
       fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha0, hb0, ha1, hb1],
       fun s r _ ↦ by
         fin_cases s <;> fin_cases r <;> simp [spbwVarU_of_lt, spbwVarU_of_gt, spbwVarW_of_lt,
           spbwVarW_of_gt, hc1, hq1, hq2, ha0u, ha1u, hb0, hb1, hAff1],
       hvar_of (fun s ↦ by fin_cases s <;> simp [spbwVarU_of_lt, spbwVarU_of_gt, hc1])⟩⟩
  · have ha0u : a 0 = 1 := Units.ext ha0
    have ha1u : a 1 = 1 := Units.ext ha1
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp [ha0, ha1, hp0, hp1],
        fun i j hij ↦ by
          obtain ⟨rfl, rfl⟩ := hlt2 i j hij
          simp [ha0, ha1, hp0, hp1, hc1, hq1, hq2, hqk0]⟩,
      ⟨fun s ↦ by fin_cases s <;> simp [ha0u, ha1u, hp0, hp1, hC_symm],
       fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha0, ha1],
       fun s r _ ↦ by
         fin_cases s <;> fin_cases r <;> simp [ha0u, ha1u, spbwVarU_of_lt, spbwVarU_of_gt,
           spbwVarW_of_lt, spbwVarW_of_gt, hc1, hq1, hq2, hp0, hp1, hC_symm],
       hvar_of (fun s ↦ by fin_cases s <;> simp [spbwVarU_of_lt, spbwVarU_of_gt, hc1])⟩⟩
  · refine ⟨⟨fun i ↦ by fin_cases i <;> simp [ha0, ha1, hp0, hp1],
        fun i j hij ↦ by
          obtain ⟨rfl, rfl⟩ := hlt2 i j hij
          simp [hp0, hp1, hq0, hq1, hq2, hqk0]⟩,
      ⟨fun s ↦ by fin_cases s <;> simp [hp0, hp1],
       fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha0, ha1],
       fun s r _ ↦ by
         fin_cases s <;> fin_cases r <;> simp [hp0, hp1, spbwVarW_of_lt, spbwVarW_of_gt, hq1, hq2],
       hvar_of (fun s ↦ by simp [hq0])⟩⟩
  · have ha0u : a 0 = 1 := Units.ext ha0
    have ha1u : a 1 = 1 := Units.ext ha1
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp [ha0, ha1, hp0, hp1],
        fun i j hij ↦ by
          obtain ⟨rfl, rfl⟩ := hlt2 i j hij
          simp [ha0, ha1, hp0, hp1, hc1, hq1, hq2, hqk0]⟩,
      ⟨fun s ↦ by fin_cases s <;> simp [ha0u, ha1u, hp0, hp1, hC_symm],
       fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha0, ha1],
       fun s r _ ↦ by
         fin_cases s <;> fin_cases r <;> simp [ha0u, ha1u, spbwVarU_of_lt, spbwVarU_of_gt,
           spbwVarW_of_lt, spbwVarW_of_gt, hc1, hq1, hq2, hp0, hp1, hC_symm],
       hvar_of (fun s ↦ by fin_cases s <;> simp [spbwVarU_of_lt, spbwVarU_of_gt, hc1])⟩⟩
  · refine ⟨⟨fun i ↦ by fin_cases i <;> simp [hp0, hp1],
        fun i j hij ↦ by
          obtain ⟨rfl, rfl⟩ := hlt2 i j hij
          simp [hp0, hp1, hq0, hq1, hq2, hqk0]⟩,
      ⟨fun s ↦ by fin_cases s <;> simp [hp0, hp1],
       fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha0, ha1],
       fun s r _ ↦ by
         fin_cases s <;> fin_cases r <;> simp [hp0, hp1, spbwVarW_of_lt, spbwVarW_of_gt, hq1, hq2],
       hvar_of (fun s ↦ by simp [hq0])⟩⟩
  · have ha0u : a 0 = 1 := Units.ext ha0
    have ha1u : a 1 = 1 := Units.ext ha1
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp [ha0, ha1, hp0, hp1],
        fun i j hij ↦ by
          obtain ⟨rfl, rfl⟩ := hlt2 i j hij
          simp [ha0, ha1, hp0, hp1, hc1, hq1, hq2, hqk0]⟩,
      ⟨fun s ↦ by fin_cases s <;> simp [ha0u, ha1u, hp0, hp1, hC_symm],
       fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha0, ha1],
       fun s r _ ↦ by
         fin_cases s <;> fin_cases r <;> simp [ha0u, ha1u, spbwVarU_of_lt, spbwVarU_of_gt,
           spbwVarW_of_lt, spbwVarW_of_gt, hc1, hq1, hq2, hp0, hp1, hC_symm],
       hvar_of (fun s ↦ by fin_cases s <;> simp [spbwVarU_of_lt, spbwVarU_of_gt, hc1])⟩⟩
  · refine ⟨⟨fun i ↦ by fin_cases i <;> simp [hp0, hp1],
        fun i j hij ↦ by
          obtain ⟨rfl, rfl⟩ := hlt2 i j hij
          simp [hp0, hp1, hq0, hq1, hq2, hqk0]⟩,
      ⟨fun s ↦ by fin_cases s <;> simp [hp0, hp1],
       fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha0, ha1],
       fun s r _ ↦ by
         fin_cases s <;> fin_cases r <;> simp [hp0, hp1, spbwVarW_of_lt, spbwVarW_of_gt, hq1, hq2],
       hvar_of (fun s ↦ by simp [hq0])⟩⟩
  · have ha0u : a 0 = 1 := Units.ext ha0
    rcases hEsub with ⟨hp0, ⟨c1, hp1⟩, hc1⟩ | ⟨⟨c0, hp0⟩, hp1, hc1⟩ | ⟨hp0, hp1, _, _⟩
    · refine ⟨⟨fun i ↦ by
            fin_cases i <;> dsimp
            · simp [ha0, hp0]
            · rw [hp1]; exact hshift_ode (a 1) (b 1) c1 ha1,
          fun i j hij ↦ by
            obtain ⟨rfl, rfl⟩ := hlt2 i j hij
            refine ⟨fun r hr0 hr1 ↦ by fin_cases r <;> simp at hr0 hr1, ?_, ?_, ?_⟩
            · have hdp1 : derivative (p 1) = C c1 := by rw [hp1]; simp
              simp [ha0, hq1, hc1, hdp1]
            · simp [hp0, hq2]
            · have hdp1 : derivative (p 1) = C c1 := by rw [hp1]; simp
              simp [hp0, hq0, hqk0, hdp1]⟩,
        ⟨fun s ↦ by
            fin_cases s <;> dsimp
            · simp [hp0]
            · rw [hp1]; exact hshift_self (a 1) (b 1) c1 ha1,
         fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha0, hb0],
         fun s r hsr ↦ by
           fin_cases s <;> fin_cases r <;> dsimp <;> try exact absurd rfl hsr
           · rw [hu01, hw01, hc1, hq1, ha0u, hb0, inv_one, one_smul, hAff1_zero]
             simp
           · rw [hw10, hq2, hp0]
             simp,
         hvar_of (fun s ↦ by simp [hq0])⟩⟩
    · refine ⟨⟨fun i ↦ by
            fin_cases i <;> dsimp
            · simp [ha0, hp0]
            · simp [hp1],
          fun i j hij ↦ by
            obtain ⟨rfl, rfl⟩ := hlt2 i j hij
            refine ⟨fun r hr0 hr1 ↦ by fin_cases r <;> simp at hr0 hr1, ?_, ?_, ?_⟩
            · simp [hp1, hq1]
            · simp [ha0, hp0, hq2]
            · simp [hp0, hp1, hq0, hqk0]⟩,
        ⟨fun s ↦ by
            fin_cases s <;> dsimp
            · simp [ha0u, hp0, hC_symm]
            · simp [hp1],
         fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha0, hb0],
         fun s r hsr ↦ by
           fin_cases s <;> fin_cases r <;> dsimp <;> try exact absurd rfl hsr
           · rw [hw01, hq1, hp1]
             simp
           · rw [hu10, hw10, hc1, hq2, hp0, hC_symm, inv_inv, Units.smul_def,
               smul_smul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (a 1).ne_zero, one_smul]
             simp,
         hvar_of (fun s ↦ by simp [hq0])⟩⟩
    · refine ⟨⟨fun i ↦ by fin_cases i <;> simp [hp0, hp1],
          fun i j hij ↦ by
            obtain ⟨rfl, rfl⟩ := hlt2 i j hij
            simp [hp0, hp1, hq0, hq1, hq2, hqk0]⟩,
        ⟨fun s ↦ by fin_cases s <;> simp [hp0, hp1],
         fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha0, hb0],
         fun s r hsr ↦ by
           fin_cases s <;> fin_cases r <;> dsimp <;> try exact absurd rfl hsr
           · rw [hw01, hq1, hp1]; simp
           · rw [hw10, hq2, hp0]; simp,
         hvar_of (fun s ↦ by simp [hq0])⟩⟩
  · have ha1u : a 1 = 1 := Units.ext ha1
    rcases hGsub with ⟨⟨c0, hp0⟩, hp1, hc1⟩ | ⟨hp0, ⟨c1, hp1⟩, hc1⟩ | ⟨hp0, hp1, _, _⟩
    · refine ⟨⟨fun i ↦ by
            fin_cases i <;> dsimp
            · rw [hp0]; exact hshift_ode (a 0) (b 0) c0 ha0
            · simp [ha1, hp1],
          fun i j hij ↦ by
            obtain ⟨rfl, rfl⟩ := hlt2 i j hij
            refine ⟨fun r hr0 hr1 ↦ by fin_cases r <;> simp at hr0 hr1, ?_, ?_, ?_⟩
            · simp [hp1, hq1]
            · have hdp0 : derivative (p 0) = C c0 := by rw [hp0]; simp
              simp [ha1, hq2, hc1, hdp0]
            · have hdp0 : derivative (p 0) = C c0 := by rw [hp0]; simp
              simp [hp1, hq0, hqk0, hdp0]⟩,
        ⟨fun s ↦ by
            fin_cases s <;> dsimp
            · rw [hp0]; exact hshift_self (a 0) (b 0) c0 ha0
            · simp [hp1],
         fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha1, hb1],
         fun s r hsr ↦ by
           fin_cases s <;> fin_cases r <;> dsimp <;> try exact absurd rfl hsr
           · rw [hw01, hq1, hp1]
             simp
           · rw [hu10, hw10, hc1, hq2, ha1u, hb1, inv_one, one_smul, hAff1_zero]
             simp,
         hvar_of (fun s ↦ by simp [hq0])⟩⟩
    · refine ⟨⟨fun i ↦ by
            fin_cases i <;> dsimp
            · simp [hp0]
            · simp [ha1, hp1],
          fun i j hij ↦ by
            obtain ⟨rfl, rfl⟩ := hlt2 i j hij
            refine ⟨fun r hr0 hr1 ↦ by fin_cases r <;> simp at hr0 hr1, ?_, ?_, ?_⟩
            · simp [hp1, hq1, hc1]
            · simp [hp0, hq2]
            · simp [hp0, hp1, hq0, hqk0]⟩,
        ⟨fun s ↦ by
            fin_cases s <;> dsimp
            · simp [hp0]
            · simp [ha1u, hp1, hC_symm],
         fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha1, hb1],
         fun s r hsr ↦ by
           fin_cases s <;> fin_cases r <;> dsimp <;> try exact absurd rfl hsr
           · rw [hu01, hw01, hc1, hq1, hp1, hC_symm, Units.smul_def, smul_smul,
               Units.val_inv_eq_inv_val, mul_inv_cancel₀ (a 0).ne_zero, one_smul]
             simp
           · rw [hw10, hq2, hp0]
             simp,
         hvar_of (fun s ↦ by simp [hq0])⟩⟩
    · refine ⟨⟨fun i ↦ by fin_cases i <;> simp [hp0, hp1],
          fun i j hij ↦ by
            obtain ⟨rfl, rfl⟩ := hlt2 i j hij
            simp [hp0, hp1, hq0, hq1, hq2, hqk0]⟩,
        ⟨fun s ↦ by fin_cases s <;> simp [hp0, hp1],
         fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [ha1, hb1],
         fun s r hsr ↦ by
           fin_cases s <;> fin_cases r <;> dsimp <;> try exact absurd rfl hsr
           · rw [hw01, hq1, hp1]; simp
           · rw [hw10, hq2, hp0]; simp,
         hvar_of (fun s ↦ by simp [hq0])⟩⟩
  · refine ⟨⟨fun i ↦ by
          fin_cases i <;> dsimp
          · rw [hp0]; simpa [hb0] using hshift_ode (a 0) 0 c0 ha0
          · rw [hp1]; simpa [hb1] using hshift_ode (a 1) 0 c1 ha1,
        fun i j hij ↦ by
          obtain ⟨rfl, rfl⟩ := hlt2 i j hij
          refine ⟨fun r hr0 hr1 ↦ by fin_cases r <;> simp at hr0 hr1, ?_, ?_, ?_⟩
          · have hdp1 : derivative (p 1) = C c1 := by rw [hp1]; simp
            simp [hq1, hc1, hdp1]
          · have hdp0 : derivative (p 0) = C c0 := by rw [hp0]; simp
            simp [hq2, hc1, hdp0]
          · have hdp0 : derivative (p 0) = C c0 := by rw [hp0]; simp
            have hdp1 : derivative (p 1) = C c1 := by rw [hp1]; simp
            simp [hq0, hqk0, hc1, hdp0, hdp1]⟩,
      ⟨fun s ↦ by
          fin_cases s <;> dsimp
          · rw [hp0]; simpa [hb0] using hshift_self (a 0) 0 c0 ha0
          · rw [hp1]; simpa [hb1] using hshift_self (a 1) 0 c1 ha1,
       fun s r _ ↦ by fin_cases s <;> fin_cases r <;> simp [hb0, hb1],
       fun s r hsr ↦ by
         fin_cases s <;> fin_cases r <;> dsimp <;> try exact absurd rfl hsr
         · have h1 := hshift_self (a 0) 0 c1 ha0
           rw [zero_div, map_zero, add_zero] at h1
           rw [hu01, hw01, hc1, hq1, hb0, hp1, h1]
           simp
         · have h0 := hshift_self (a 1) 0 c0 ha1
           rw [zero_div, map_zero, add_zero] at h0
           rw [hu10, hw10, hc1, hq2, hb1, hp0, h0]
           simp,
       hvar_of (fun s ↦ by simp [hq0])⟩⟩

/-- Proposition 3.2 (`\ref{autoSkewPBW}`): in Table 1 cases `(a)–(e), (g), (i)` (with corrected
`(g₂)` scalar `c_{1,2} = a₁`), `ν_t, ν_{x₁}, ν_{x₂}` simultaneously extend to commuting
algebra automorphisms. -/
theorem singleVar2_table1_auto_and_comm {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {x : Fin 2 → A}
    {h : IsSkewPBWExtension ι.toRingHom 2 x} {a : Fin 2 → kˣ} {b : Fin 2 → k}
    {p : Fin 2 → Polynomial k} {c : Fin 2 → Fin 2 → kˣ} {q0 : Fin 2 → Fin 2 → k}
    {qk : Fin 2 → Fin 2 → Fin 2 → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ht : IsSingleVar2Table1Valid a b p c q0 qk) :
    ∃ (νt : A ≃ₐ[k] A) (νx : Fin 2 → (A ≃ₐ[k] A)),
      (∀ f : Polynomial k, νt (ι f) = ι f) ∧
      (∀ i : Fin 2, νt (x i) = (a i : k) • x i + ι (derivative (p i))) ∧
      (∀ (s : Fin 2) (f : Polynomial k),
        νx s (ι f) = ι ((polyAffineEquiv (a s) (b s)).symm f)) ∧
      (∀ s : Fin 2, νx s (x s) = x s) ∧
      (∀ s j : Fin 2, s < j → νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s)) ∧
      (∀ s i : Fin 2, i < s →
        νx s (x i) = ((c i s)⁻¹ : kˣ) • x i +
          algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)) ∧
      (∀ (s : Fin 2) (y : A), νt (νx s y) = νx s (νt y)) ∧
      (∀ (r s : Fin 2) (y : A), νx r (νx s y) = νx s (νx r y)) :=
  let ⟨hT, hX⟩ := singleVar2_table1_to_conds hs ht
  singleVar_auto_of_conds hs hT hX

/-- Theorem 3.3 (`\ref{smoothPBW2}`): any 2-generator single-variable skew PBW extension over
a characteristic-zero field satisfying one of the valid cases of Table 1 (with corrected `(g₂)`)
is differentially smooth. -/
theorem singleVar2_table1_isDifferentiallySmooth {k A : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] {ι : Polynomial k →ₐ[k] A} {x : Fin 2 → A}
    {h : IsSkewPBWExtension ι.toRingHom 2 x} {a : Fin 2 → kˣ} {b : Fin 2 → k}
    {p : Fin 2 → Polynomial k} {c : Fin 2 → Fin 2 → kˣ} {q0 : Fin 2 → Fin 2 → k}
    {qk : Fin 2 → Fin 2 → Fin 2 → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ht : IsSingleVar2Table1Valid a b p c q0 qk) :
    IsDifferentiallySmooth k A :=
  let ⟨hT, hX⟩ := singleVar2_table1_to_conds hs ht
  singleVar_isDifferentiallySmooth_of_conds hs hT hX
    (fun _ _ _ _ _ _ ↦ by omega)

end Prop32Thm33

end Papers.arxiv_2409_18947
