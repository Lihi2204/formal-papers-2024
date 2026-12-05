module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Borobia, Roberto Canogar, "A
   simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue
   Problem for integers", arXiv:2401.07857 (v1), https://arxiv.org/abs/2401.07857v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompensationRealizable

/-!
# Sign-Partitioned `C`-Realizability Rules and Integer Unit Reduction

Formalization of Section 2 (`main.tex`, lines 181--296) of Borobia and Canogar
(`arXiv:2401.07857v1`): sign-partitioned Guo compensation steps and closure equivalence to
unpartitioned Guo shifts, ordered-ring realizability preservation over `f : S →+* ℝ` and `ℝ`, `ℚ`,
`ℤ`, $C_{S,6}$- and $C_{S,3}$-realizability and equivalence to `Matrix.IsCRealizable`, and unit-step
$C_{\mathbb{Z},6}$- and $C_{\mathbb{Z},3}$-realizability over `ℤ` together with NIEP soundness.

## Main declarations

* `Papers.arxiv_2401_07857.PartitionedGuoStep`, `Papers.arxiv_2401_07857.UnpartitionedGuoStep`,
  `Papers.arxiv_2401_07857.guo_sub_of_nonpos`, `Papers.arxiv_2401_07857.guo_sub_of_le`,
  `Papers.arxiv_2401_07857.guo_add_of_neg_le_abs`, `Papers.arxiv_2401_07857.guo_add_of_nonneg`,
  `Papers.arxiv_2401_07857.reflTransGen_partitionedGuoStep_iff`
* `Papers.arxiv_2401_07857.PartitionedRulesBundle`,
  `Papers.arxiv_2401_07857.ordered_partitioned_rules_isNonnegSpectrumRealizable`,
  `Papers.arxiv_2401_07857.real_partitioned_rules_isNonnegSpectrumRealizable`,
  `Papers.arxiv_2401_07857.rat_partitioned_rules_isNonnegSpectrumRealizable`,
  `Papers.arxiv_2401_07857.int_partitioned_rules_isNonnegSpectrumRealizable`
* `Papers.arxiv_2401_07857.CS6Step`, `Papers.arxiv_2401_07857.IsCS6Realizable`,
  `Papers.arxiv_2401_07857.CS3Step`, `Papers.arxiv_2401_07857.IsCS3Realizable`,
  `Papers.arxiv_2401_07857.isCRealizable_iff_isCS6Realizable`,
  `Papers.arxiv_2401_07857.isCRealizable_real_iff_isCS6Realizable`
* `Papers.arxiv_2401_07857.int_unit_rules_isNonnegSpectrumRealizable`,
  `Papers.arxiv_2401_07857.UnitCZ6Step`, `Papers.arxiv_2401_07857.IsCZ6Realizable`,
  `Papers.arxiv_2401_07857.UnitCZ3Step`, `Papers.arxiv_2401_07857.IsCZ3Realizable`,
  `Papers.arxiv_2401_07857.isCS6Realizable_int_iff_isCZ6Realizable`,
  `Papers.arxiv_2401_07857.isCS3Realizable_int_iff_isCZ3Realizable`,
  `Papers.arxiv_2401_07857.IsCZ6Realizable.isNonnegSpectrumRealizable`,
  `Papers.arxiv_2401_07857.IsCZ3Realizable.isNonnegSpectrumRealizable`,
  `Papers.arxiv_2401_07857.isNonnegSpectrumRealizable_of_isCZ6Realizable_or_isCZ3Realizable`

## Source correspondence

* Section 1 (`main.tex:119-144`, , , ,
  , ): re-exported upstream via
  `Matrix.IsNonnegSpectrumRealizable.add`, `Matrix.IsNonnegSpectrumRealizable.perron_shift`,
  `Matrix.IsNonnegSpectrumRealizable.guo_add`, `Matrix.IsNonnegSpectrumRealizable.guo_sub`,
  `Matrix.IsCRealizable`, `Matrix.IsCRealizable.isNonnegSpectrumRealizable`.
* Section 2 (`main.tex:188-259`, , ,
  , ):
  `guo_sub_of_nonpos`, `guo_sub_of_le`, `guo_add_of_neg_le_abs`, `guo_add_of_nonneg`,
  `reflTransGen_partitionedGuoStep_iff`, `real_partitioned_rules_isNonnegSpectrumRealizable`,
  `rat_partitioned_rules_isNonnegSpectrumRealizable`,
  `int_partitioned_rules_isNonnegSpectrumRealizable`, `IsCS6Realizable`, `IsCS3Realizable`,
  `isCRealizable_real_iff_isCS6Realizable`.
* Subsection 2.1 (`main.tex:266-294`, , ,
  ): `int_unit_rules_isNonnegSpectrumRealizable`, `IsCZ6Realizable`,
  `IsCZ3Realizable`, `isCS6Realizable_int_iff_isCZ6Realizable`,
  `isCS3Realizable_int_iff_isCZ3Realizable`, `IsCZ6Realizable.isNonnegSpectrumRealizable`,
  `IsCZ3Realizable.isNonnegSpectrumRealizable`,
  `isNonnegSpectrumRealizable_of_isCZ6Realizable_or_isCZ3Realizable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07857

open Matrix

/-! ### 1. Sign-Partitioned Guo Compensation and Equivalence to Unpartitioned Guo Shifts -/

section PartitionedGuo

/-- Single-step sign-partitioned Guo compensation relation (Theorem 6, items 1--4). -/
inductive PartitionedGuoStep : Multiset ℂ → Multiset ℂ → Prop
  | sub_of_nonpos {r μ₂ ε : ℝ} {Δ} (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r)
      (hμ₂ : μ₂ ≤ 0) (hε : 0 < ε) : PartitionedGuoStep ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ)
        (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ - ε : ℝ) : ℂ) ::ₘ Δ)
  | sub_of_le {r μ₂ ε : ℝ} {Δ} (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r)
      (hμ₂ : ε ≤ μ₂) (hε : 0 < ε) : PartitionedGuoStep ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ)
        (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ - ε : ℝ) : ℂ) ::ₘ Δ)
  | add_of_neg_le_abs {r μ₂ ε : ℝ} {Δ} (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r)
      (hμ₂ : μ₂ < 0) (habs : ε ≤ |μ₂|) (hε : 0 < ε) : PartitionedGuoStep
        ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ + ε : ℝ) : ℂ) ::ₘ Δ)
  | add_of_nonneg {r μ₂ ε : ℝ} {Δ} (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r)
      (hμ₂ : 0 ≤ μ₂) (hε : 0 < ε) : PartitionedGuoStep ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ)
        (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ + ε : ℝ) : ℂ) ::ₘ Δ)

/-- Unpartitioned Guo `±ε` compensation step on complex multisets (Theorem 3). -/
inductive UnpartitionedGuoStep : Multiset ℂ → Multiset ℂ → Prop
  | add {r μ₂ ε : ℝ} {Δ} (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r)
      (hε : 0 < ε) : UnpartitionedGuoStep ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ)
        (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ + ε : ℝ) : ℂ) ::ₘ Δ)
  | sub {r μ₂ ε : ℝ} {Δ} (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r)
      (hε : 0 < ε) : UnpartitionedGuoStep ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ)
        (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ - ε : ℝ) : ℂ) ::ₘ Δ)

theorem PartitionedGuoStep.isNonnegSpectrumRealizable {Λ Λ'} (hstep : PartitionedGuoStep Λ Λ')
    (hΛ : IsNonnegSpectrumRealizable Λ) : IsNonnegSpectrumRealizable Λ' := by
  rcases hstep with ⟨hr, _, hε⟩ | ⟨hr, _, hε⟩ | ⟨hr, _, _, hε⟩ | ⟨hr, _, hε⟩
  exacts [hΛ.guo_sub hr hε, hΛ.guo_sub hr hε, hΛ.guo_add hr hε, hΛ.guo_add hr hε]
theorem UnpartitionedGuoStep.isNonnegSpectrumRealizable {Λ Λ'} (hstep : UnpartitionedGuoStep Λ Λ')
    (hΛ : IsNonnegSpectrumRealizable Λ) : IsNonnegSpectrumRealizable Λ' := by
  rcases hstep with ⟨hr, hε⟩ | ⟨hr, hε⟩; exacts [hΛ.guo_add hr hε, hΛ.guo_sub hr hε]

/-- Theorem 6, item 1: negative Guo shift when `μ₂ ≤ 0`. -/
theorem guo_sub_of_nonpos {r μ₂ ε : ℝ} {Δ} (hΛ : IsNonnegSpectrumRealizable ((r : ℂ) ::ₘ
    (μ₂ : ℂ) ::ₘ Δ)) (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r) (hμ₂ : μ₂ ≤ 0)
    (hε : 0 < ε) : IsNonnegSpectrumRealizable (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ - ε : ℝ) : ℂ) ::ₘ Δ) :=
  (PartitionedGuoStep.sub_of_nonpos hr hμ₂ hε).isNonnegSpectrumRealizable hΛ
/-- Theorem 6, item 2: negative Guo shift when `ε ≤ μ₂`. -/
theorem guo_sub_of_le {r μ₂ ε : ℝ} {Δ} (hΛ : IsNonnegSpectrumRealizable ((r : ℂ) ::ₘ
    (μ₂ : ℂ) ::ₘ Δ)) (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r) (hμ₂ : ε ≤ μ₂)
    (hε : 0 < ε) : IsNonnegSpectrumRealizable (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ - ε : ℝ) : ℂ) ::ₘ Δ) :=
  (PartitionedGuoStep.sub_of_le hr hμ₂ hε).isNonnegSpectrumRealizable hΛ
/-- Theorem 6, item 3: positive Guo shift when `μ₂ < 0` and `ε ≤ |μ₂|`. -/
theorem guo_add_of_neg_le_abs {r μ₂ ε : ℝ} {Δ} (hΛ : IsNonnegSpectrumRealizable ((r : ℂ) ::ₘ
    (μ₂ : ℂ) ::ₘ Δ)) (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r) (hμ₂ : μ₂ < 0)
    (habs : ε ≤ |μ₂|) (hε : 0 < ε) :
    IsNonnegSpectrumRealizable (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ + ε : ℝ) : ℂ) ::ₘ Δ) :=
  (PartitionedGuoStep.add_of_neg_le_abs hr hμ₂ habs hε).isNonnegSpectrumRealizable hΛ
/-- Theorem 6, item 4: positive Guo shift when `0 ≤ μ₂`. -/
theorem guo_add_of_nonneg {r μ₂ ε : ℝ} {Δ} (hΛ : IsNonnegSpectrumRealizable ((r : ℂ) ::ₘ
    (μ₂ : ℂ) ::ₘ Δ)) (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r) (hμ₂ : 0 ≤ μ₂)
    (hε : 0 < ε) : IsNonnegSpectrumRealizable (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ + ε : ℝ) : ℂ) ::ₘ Δ) :=
  (PartitionedGuoStep.add_of_nonneg hr hμ₂ hε).isNonnegSpectrumRealizable hΛ

private lemma perron_shift_zero_of_step {r d : ℝ} {Δ : Multiset ℂ} {μ₂ : ℂ}
    (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ μ₂ ::ₘ Δ) r) (hd : 0 ≤ d) :
    IsPerronRootMultiset (((r + d : ℝ) : ℂ) ::ₘ ((0 : ℝ) : ℂ) ::ₘ Δ) (r + d) := by
  rw [isPerronRootMultiset_cons_self_iff] at hr ⊢
  refine ⟨add_nonneg hr.1 hd, fun z hz ↦ ?_⟩
  rcases Multiset.mem_cons.mp hz with rfl | hzΔ
  exacts [by simp [add_nonneg hr.1 hd], (hr.2 z (by simp [hzΔ])).trans (le_add_of_nonneg_right hd)]

/-- Every unpartitioned negative Guo shift is realized in 1 or 2 `PartitionedGuoStep`s. -/
theorem PartitionedGuoStep.one_or_two_steps_of_guo_sub {r μ₂ ε : ℝ} {Δ}
    (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r) (hε : 0 < ε) :
    PartitionedGuoStep ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ)
        (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ - ε : ℝ) : ℂ) ::ₘ Δ) ∨
      ∃ Λ₁, PartitionedGuoStep ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) Λ₁ ∧
        PartitionedGuoStep Λ₁ (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ - ε : ℝ) : ℂ) ::ₘ Δ) := by
  rcases le_or_gt μ₂ 0 with hle | hpos; · exact Or.inl (.sub_of_nonpos hr hle hε)
  rcases le_or_gt ε μ₂ with hge | hlt; · exact Or.inl (.sub_of_le hr hge hε)
  refine Or.inr ⟨_, by simpa only [sub_self] using PartitionedGuoStep.sub_of_le hr le_rfl hpos, ?_⟩
  have h₂ := PartitionedGuoStep.sub_of_nonpos (perron_shift_zero_of_step hr hpos.le)
    (le_rfl : (0 : ℝ) ≤ 0) (sub_pos.mpr hlt)
  rwa [show r + μ₂ + (ε - μ₂) = r + ε by ring, show (0 : ℝ) - (ε - μ₂) = μ₂ - ε by ring] at h₂

/-- Every unpartitioned positive Guo shift is realized in 1 or 2 `PartitionedGuoStep`s. -/
theorem PartitionedGuoStep.one_or_two_steps_of_guo_add {r μ₂ ε : ℝ} {Δ}
    (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r) (hε : 0 < ε) :
    PartitionedGuoStep ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ)
        (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ + ε : ℝ) : ℂ) ::ₘ Δ) ∨
      ∃ Λ₁, PartitionedGuoStep ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) Λ₁ ∧
        PartitionedGuoStep Λ₁ (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ + ε : ℝ) : ℂ) ::ₘ Δ) := by
  rcases le_or_gt 0 μ₂ with hge | hneg; · exact Or.inl (.add_of_nonneg hr hge hε)
  rcases le_or_gt ε |μ₂| with habs | hlt; · exact Or.inl (.add_of_neg_le_abs hr hneg habs hε)
  have h₁ : PartitionedGuoStep ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ)
      (((r + -μ₂ : ℝ) : ℂ) ::ₘ ((0 : ℝ) : ℂ) ::ₘ Δ) := by
    simpa only [add_neg_cancel] using
      PartitionedGuoStep.add_of_neg_le_abs hr hneg (abs_of_neg hneg).symm.le (neg_pos.mpr hneg)
  have h₂ := PartitionedGuoStep.add_of_nonneg (perron_shift_zero_of_step hr
    (neg_nonneg.mpr hneg.le)) (le_rfl : (0 : ℝ) ≤ 0)
    (show 0 < ε + μ₂ by rw [abs_of_neg hneg] at hlt; linarith)
  refine Or.inr ⟨_, h₁, ?_⟩
  rwa [show r + -μ₂ + (ε + μ₂) = r + ε by ring, show (0 : ℝ) + (ε + μ₂) = μ₂ + ε by ring] at h₂

theorem PartitionedGuoStep.to_unpartitionedGuoStep {Λ Λ'} (h : PartitionedGuoStep Λ Λ') :
    UnpartitionedGuoStep Λ Λ' := by
  rcases h with ⟨hr, _, hε⟩ | ⟨hr, _, hε⟩ | ⟨hr, _, _, hε⟩ | ⟨hr, _, hε⟩
  exacts [.sub hr hε, .sub hr hε, .add hr hε, .add hr hε]

/-- Equivalence of closures of `PartitionedGuoStep` (Thm 6) and `UnpartitionedGuoStep` (Thm 3). -/
theorem reflTransGen_partitionedGuoStep_iff {Λ Λ'} :
    Relation.ReflTransGen PartitionedGuoStep Λ Λ' ↔
      Relation.ReflTransGen UnpartitionedGuoStep Λ Λ' := by
  refine ⟨fun h ↦ Relation.ReflTransGen.mono (fun _ _ h ↦ h.to_unpartitionedGuoStep) _ _ h,
    fun h ↦ Relation.reflTransGen_closed (fun _ _ hs ↦ ?_) _ _ h⟩
  rcases hs with ⟨hr, hε⟩ | ⟨hr, hε⟩
  · rcases PartitionedGuoStep.one_or_two_steps_of_guo_add hr hε with h1 | ⟨_, h1, h2⟩
    exacts [.single h1, .tail (.single h1) h2]
  · rcases PartitionedGuoStep.one_or_two_steps_of_guo_sub hr hε with h1 | ⟨_, h1, h2⟩
    exacts [.single h1, .tail (.single h1) h2]

end PartitionedGuo

/-! ### 2. Ordered-Ring Realizability Rules (Theorem 7) -/

section OrderedRingRules

/-- Six-rule partitioned NIEP-realizability bundle over a ring `S` via `g : S → ℂ`. -/
abbrev PartitionedRulesBundle (S : Type*) [Ring S] [LinearOrder S] (g : S → ℂ) : Prop :=
  (∀ {Λ Γ : Multiset S}, IsNonnegSpectrumRealizable (Λ.map g) →
    IsNonnegSpectrumRealizable (Γ.map g) → IsNonnegSpectrumRealizable ((Λ + Γ).map g)) ∧
  (∀ {r ε : S} {Δ}, IsNonnegSpectrumRealizable ((r ::ₘ Δ).map g) →
    IsOrderedPerronRoot (r ::ₘ Δ) r → 0 < ε → IsNonnegSpectrumRealizable (((r + ε) ::ₘ Δ).map g)) ∧
  (∀ {r a ε : S} {Δ}, IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map g) →
    IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r → a ≤ 0 → 0 < ε →
    IsNonnegSpectrumRealizable (((r + ε) ::ₘ (a - ε) ::ₘ Δ).map g)) ∧
  (∀ {r a ε : S} {Δ}, IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map g) →
    IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r → ε ≤ a → 0 < ε →
    IsNonnegSpectrumRealizable (((r + ε) ::ₘ (a - ε) ::ₘ Δ).map g)) ∧
  (∀ {r a ε : S} {Δ}, IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map g) →
    IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r → a < 0 → ε ≤ |a| → 0 < ε →
    IsNonnegSpectrumRealizable (((r + ε) ::ₘ (a + ε) ::ₘ Δ).map g)) ∧
  (∀ {r a ε : S} {Δ}, IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map g) →
    IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r → 0 ≤ a → 0 < ε →
    IsNonnegSpectrumRealizable (((r + ε) ::ₘ (a + ε) ::ₘ Δ).map g))

/-- Theorem 7(i) over any ring homomorphism `f : S →+* ℝ`. -/
theorem ordered_join_isNonnegSpectrumRealizable {S : Type*} [Ring S] {f : S →+* ℝ}
    {Λ Γ : Multiset S} (hΛ : IsNonnegSpectrumRealizable (Λ.map fun x ↦ (f x : ℂ)))
    (hΓ : IsNonnegSpectrumRealizable (Γ.map fun x ↦ (f x : ℂ))) :
    IsNonnegSpectrumRealizable ((Λ + Γ).map fun x ↦ (f x : ℂ)) := by
  rw [Multiset.map_add]; exact hΛ.add hΓ

section GenericEmbed
variable {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]

private lemma ordered_perron_map {f : S →+* ℝ} (hf : StrictMono f) {Λ : Multiset S} {r : S}
    (hr : IsOrderedPerronRoot Λ r) : IsPerronRootMultiset (Λ.map fun x ↦ (f x : ℂ)) (f r) := by
  simpa [Multiset.map_map] using isPerronRootMultiset_map_ofReal_iff.mpr (hr.map_of_strictMono hf)

private lemma ordered_guo_sub_realizable {f : S →+* ℝ} (hf : StrictMono f) {r a ε : S}
    {Δ : Multiset S} (hΛ : IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map fun x ↦ (f x : ℂ)))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (hε : 0 < ε) :
    IsNonnegSpectrumRealizable (((r + ε) ::ₘ (a - ε) ::ₘ Δ).map fun x ↦ (f x : ℂ)) := by
  have hrC := ordered_perron_map hf hr
  rw [Multiset.map_cons, Multiset.map_cons] at hΛ hrC ⊢; rw [map_add, map_sub]
  exact hΛ.guo_sub hrC (by simpa using hf hε)

private lemma ordered_guo_add_realizable {f : S →+* ℝ} (hf : StrictMono f) {r a ε : S}
    {Δ : Multiset S} (hΛ : IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map fun x ↦ (f x : ℂ)))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (hε : 0 < ε) :
    IsNonnegSpectrumRealizable (((r + ε) ::ₘ (a + ε) ::ₘ Δ).map fun x ↦ (f x : ℂ)) := by
  have hrC := ordered_perron_map hf hr
  rw [Multiset.map_cons, Multiset.map_cons] at hΛ hrC ⊢; rw [map_add, map_add]
  exact hΛ.guo_add hrC (by simpa using hf hε)

/-- Theorem 7(ii) over any strictly monotone embedding `f : S →+* ℝ`. -/
theorem ordered_perron_shift_isNonnegSpectrumRealizable {f : S →+* ℝ} (hf : StrictMono f)
    {r ε : S} {Δ} (hΛ : IsNonnegSpectrumRealizable ((r ::ₘ Δ).map fun x ↦ (f x : ℂ)))
    (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) (hε : 0 < ε) :
    IsNonnegSpectrumRealizable (((r + ε) ::ₘ Δ).map fun x ↦ (f x : ℂ)) := by
  have hrC := ordered_perron_map hf hr
  rw [Multiset.map_cons] at hΛ hrC ⊢; rw [map_add]
  exact hΛ.perron_shift hrC (by simpa using hf hε)
/-- Theorem 7(iii) over `f : S →+* ℝ` (`a ≤ 0`). -/
theorem ordered_guo_sub_of_nonpos_isNonnegSpectrumRealizable {f : S →+* ℝ} (hf : StrictMono f)
    {r a ε : S} {Δ} (hΛ : IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map fun x ↦ (f x : ℂ)))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (_ha : a ≤ 0) (hε : 0 < ε) :
    IsNonnegSpectrumRealizable (((r + ε) ::ₘ (a - ε) ::ₘ Δ).map fun x ↦ (f x : ℂ)) :=
  ordered_guo_sub_realizable hf hΛ hr hε
/-- Theorem 7(iv) over `f : S →+* ℝ` (`ε ≤ a`). -/
theorem ordered_guo_sub_of_le_isNonnegSpectrumRealizable {f : S →+* ℝ} (hf : StrictMono f)
    {r a ε : S} {Δ} (hΛ : IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map fun x ↦ (f x : ℂ)))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (_ha : ε ≤ a) (hε : 0 < ε) :
    IsNonnegSpectrumRealizable (((r + ε) ::ₘ (a - ε) ::ₘ Δ).map fun x ↦ (f x : ℂ)) :=
  ordered_guo_sub_realizable hf hΛ hr hε
/-- Theorem 7(v) over `f : S →+* ℝ` (`a < 0`, `ε ≤ |a|`). -/
theorem ordered_guo_add_of_neg_le_abs_isNonnegSpectrumRealizable {f : S →+* ℝ} (hf : StrictMono f)
    {r a ε : S} {Δ} (hΛ : IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map fun x ↦ (f x : ℂ)))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (_ha : a < 0) (_habs : ε ≤ |a|) (hε : 0 < ε) :
    IsNonnegSpectrumRealizable (((r + ε) ::ₘ (a + ε) ::ₘ Δ).map fun x ↦ (f x : ℂ)) :=
  ordered_guo_add_realizable hf hΛ hr hε
/-- Theorem 7(vi) over `f : S →+* ℝ` (`0 ≤ a`). -/
theorem ordered_guo_add_of_nonneg_isNonnegSpectrumRealizable {f : S →+* ℝ} (hf : StrictMono f)
    {r a ε : S} {Δ} (hΛ : IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map fun x ↦ (f x : ℂ)))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (_ha : 0 ≤ a) (hε : 0 < ε) :
    IsNonnegSpectrumRealizable (((r + ε) ::ₘ (a + ε) ::ₘ Δ).map fun x ↦ (f x : ℂ)) :=
  ordered_guo_add_realizable hf hΛ hr hε

/-- Theorem 7 over any strictly monotone ring embedding `f : S →+* ℝ`. -/
theorem ordered_partitioned_rules_isNonnegSpectrumRealizable {f : S →+* ℝ} (hf : StrictMono f) :
    PartitionedRulesBundle S (fun x ↦ (f x : ℂ)) :=
  ⟨ordered_join_isNonnegSpectrumRealizable, ordered_perron_shift_isNonnegSpectrumRealizable hf,
    ordered_guo_sub_of_nonpos_isNonnegSpectrumRealizable hf,
    ordered_guo_sub_of_le_isNonnegSpectrumRealizable hf,
    ordered_guo_add_of_neg_le_abs_isNonnegSpectrumRealizable hf,
    ordered_guo_add_of_nonneg_isNonnegSpectrumRealizable hf⟩

end GenericEmbed

private lemma strictMono_ratCast : StrictMono (Rat.castHom ℝ) := fun _ _ h ↦ Rat.cast_lt.mpr h
private lemma strictMono_intCast : StrictMono (Int.castRingHom ℝ) := fun _ _ h ↦ Int.cast_lt.mpr h
private lemma ratCast_fn : (fun x : ℚ ↦ ((Rat.castHom ℝ x : ℝ) : ℂ)) = (↑) :=
  funext fun _ ↦ by simp
private lemma intCast_fn : (fun x : ℤ ↦ ((Int.castRingHom ℝ x : ℝ) : ℂ)) = (↑) :=
  funext fun _ ↦ by simp

/-- Theorem 7 specialized to `ℝ` (items (i)--(vi)). -/
theorem real_partitioned_rules_isNonnegSpectrumRealizable :
    PartitionedRulesBundle ℝ Complex.ofReal :=
  ordered_partitioned_rules_isNonnegSpectrumRealizable (f := RingHom.id ℝ) fun _ _ h ↦ h
/-- Theorem 7 specialized to `ℚ` (items (i)--(vi)). -/
theorem rat_partitioned_rules_isNonnegSpectrumRealizable :
    PartitionedRulesBundle ℚ ((↑) : ℚ → ℂ) := by
  simp_rw [← ratCast_fn]
  exact ordered_partitioned_rules_isNonnegSpectrumRealizable strictMono_ratCast
/-- Theorem 7 specialized to `ℤ` (items (i)--(vi)). -/
theorem int_partitioned_rules_isNonnegSpectrumRealizable :
    PartitionedRulesBundle ℤ ((↑) : ℤ → ℂ) := by
  simp_rw [← intCast_fn]
  exact ordered_partitioned_rules_isNonnegSpectrumRealizable strictMono_intCast

end OrderedRingRules

/-! ### 3. Generic Collection-Step Helpers and Definitions 8 & 9 (`CS6`, `CS3`) -/

section GenericStepHelpers

private lemma generic_not_realizable_zero {α : Type*} [Zero α]
    {Step : Multiset (Multiset α) → Multiset (Multiset α) → Prop}
    (hne : ∀ {F F'}, Step F F' → F ≠ 0) :
    ¬ Relation.ReflTransGen Step (Multiset.replicate (0 : Multiset α).card {0}) {0} := by
  intro h; simp only [Multiset.card_zero, Multiset.replicate_zero] at h
  rcases Relation.ReflTransGen.cases_head h with heq | ⟨_, hs, _⟩
  exacts [Multiset.singleton_ne_zero _ heq.symm, hne hs rfl]

private lemma generic_of_reflTransGen {α : Type*} [Zero α]
    {Step : Multiset (Multiset α) → Multiset (Multiset α) → Prop}
    (hc : ∀ {F F'}, Step F F' → (F.map Multiset.card).sum = (F'.map Multiset.card).sum)
    {m : ℕ} {Λ : Multiset α} (h : Relation.ReflTransGen Step (Multiset.replicate m {(0 : α)}) {Λ}) :
    m = Λ.card ∧ Relation.ReflTransGen Step (Multiset.replicate Λ.card {0}) {Λ} := by
  have hm : m = Λ.card := by
    simpa using (show ∀ {F F'}, Relation.ReflTransGen Step F F' →
      (F.map Multiset.card).sum = (F'.map Multiset.card).sum from fun {F F'} hd ↦ by
      induction hd with | refl => rfl | tail _ hs ih => exact ih.trans (hc hs)) h
  subst hm; exact ⟨rfl, h⟩

private lemma generic_add_closure {α : Type*} [Zero α]
    {Step : Multiset (Multiset α) → Multiset (Multiset α) → Prop}
    (hjoin : ∀ Γ₁ Γ₂ R, Step (Γ₁ ::ₘ Γ₂ ::ₘ R) ((Γ₁ + Γ₂) ::ₘ R))
    (hadd : ∀ S {F F'}, Step F F' → Step (F + S) (F' + S)) {Λ₁ Λ₂ : Multiset α}
    (h₁ : Relation.ReflTransGen Step (Multiset.replicate Λ₁.card {0}) {Λ₁})
    (h₂ : Relation.ReflTransGen Step (Multiset.replicate Λ₂.card {0}) {Λ₂}) :
    Relation.ReflTransGen Step (Multiset.replicate (Λ₁ + Λ₂).card {0}) {Λ₁ + Λ₂} := by
  have liftR : ∀ S {F F'}, Relation.ReflTransGen Step F F' →
      Relation.ReflTransGen Step (F + S) (F' + S) := fun S _ _ hF ↦ by
    induction hF with | refl => exact .refl | tail _ hs ih => exact .tail ih (hadd S hs)
  rw [Multiset.card_add, Multiset.replicate_add]
  have s1 := liftR (Multiset.replicate Λ₂.card {(0 : α)}) h₁
  have s2 : Relation.ReflTransGen Step ({Λ₁} + Multiset.replicate Λ₂.card {(0 : α)})
      ({Λ₂} + {Λ₁}) := by rw [add_comm ({Λ₁} : Multiset (Multiset α))]; exact liftR {Λ₁} h₂
  exact .tail (s1.trans s2) (by
    rw [add_comm ({Λ₂} : Multiset (Multiset α)), Multiset.singleton_add]; exact hjoin Λ₁ Λ₂ 0)

private lemma generic_tail {α : Type*} [Zero α]
    {Step : Multiset (Multiset α) → Multiset (Multiset α) → Prop} {Λ Λ' : Multiset α}
    (hΛ : Relation.ReflTransGen Step (Multiset.replicate Λ.card {0}) {Λ}) (hs : Step {Λ} {Λ'})
    (hc : Λ'.card = Λ.card := by simp) :
    Relation.ReflTransGen Step (Multiset.replicate Λ'.card {0}) {Λ'} :=
  hc ▸ Relation.ReflTransGen.tail hΛ hs

private lemma generic_mem_invariant {α : Type*} [Zero α]
    {Step : Multiset (Multiset α) → Multiset (Multiset α) → Prop} {P : Multiset α → Prop} {n : ℕ}
    {F : Multiset (Multiset α)} (hd : Relation.ReflTransGen Step (Multiset.replicate n {(0 : α)}) F)
    (h0 : P {0}) (hs : ∀ {F₁ F₂}, (∀ Γ ∈ F₁, P Γ) → Step F₁ F₂ → ∀ Γ ∈ F₂, P Γ) :
    ∀ Γ ∈ F, P Γ := by
  induction hd with
  | refl => intro Γ hΓ; rw [Multiset.eq_of_mem_replicate hΓ]; exact h0
  | tail _ h ih => exact hs ih h

private lemma collection_induction {α : Type*} [Zero α]
    {Step : Multiset (Multiset α) → Multiset (Multiset α) → Prop}
    {Q : Multiset α → Prop} (P : Multiset α → Prop)
    {Λ : Multiset α} (hΛ : Relation.ReflTransGen Step (Multiset.replicate Λ.card {0}) {Λ})
    (h0 : Q {0}) (hp0 : P {0})
    (hs : ∀ {F₁ F₂}, (∀ Γ ∈ F₁, Q Γ ∧ P Γ) → Step F₁ F₂ → ∀ Γ ∈ F₂, Q Γ ∧ P Γ) : P Λ :=
  (generic_mem_invariant hΛ ⟨h0, hp0⟩ hs Λ (Multiset.mem_singleton_self Λ)).2

private lemma inv_join {α : Type*} {Q : Multiset α → Prop} {Γ₁ Γ₂ : Multiset α}
    {R : Multiset (Multiset α)} (ih : ∀ M ∈ Γ₁ ::ₘ Γ₂ ::ₘ R, Q M)
    (hjoin : Q Γ₁ → Q Γ₂ → Q (Γ₁ + Γ₂)) : ∀ M ∈ (Γ₁ + Γ₂) ::ₘ R, Q M := fun M hM ↦ by
  rcases Multiset.mem_cons.mp hM with rfl | hR
  exacts [hjoin (ih Γ₁ (by simp)) (ih Γ₂ (by simp)), ih M (by simp [hR])]

private lemma inv_cons {α : Type*} {Q : Multiset α → Prop} {Γ Γ' : Multiset α}
    {R : Multiset (Multiset α)} (ih : ∀ M ∈ Γ ::ₘ R, Q M) (hq' : Q Γ → Q Γ') :
    ∀ M ∈ Γ' ::ₘ R, Q M := fun M hM ↦ by
  rcases Multiset.mem_cons.mp hM with rfl | hR
  exacts [hq' (ih Γ (Multiset.mem_cons_self _ _)), ih M (Multiset.mem_cons_of_mem hR)]

private lemma generic_map_realizable {α β : Type*} [Zero α] [Zero β]
    {S₁ : Multiset (Multiset α) → Multiset (Multiset α) → Prop}
    {S₂ : Multiset (Multiset β) → Multiset (Multiset β) → Prop} (g : α → β) (hg0 : g 0 = 0)
    (hstep : ∀ {F F'}, S₁ F F' → S₂ (F.map (Multiset.map g)) (F'.map (Multiset.map g)))
    {Λ : Multiset α} (h : Relation.ReflTransGen S₁ (Multiset.replicate Λ.card {0}) {Λ}) :
    Relation.ReflTransGen S₂ (Multiset.replicate (Λ.map g).card {0}) {Λ.map g} := by
  suffices hall : ∀ {F₁ F₂}, Relation.ReflTransGen S₁ F₁ F₂ →
      Relation.ReflTransGen S₂ (F₁.map (Multiset.map g)) (F₂.map (Multiset.map g)) by
    simpa [hg0] using hall h
  intro _ _ hF; induction hF with | refl => exact .refl | tail _ hs ih => exact .tail ih (hstep hs)

private lemma generic_map_mul_pos_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {P : Multiset K → Prop}
    (hsmul : ∀ {c : K}, 0 < c → ∀ {Λ}, P Λ → P (Λ.map (c * ·)))
    {c : K} (hc : 0 < c) {Λ : Multiset K} : P (Λ.map (c * ·)) ↔ P Λ := by
  refine ⟨fun h ↦ ?_, hsmul hc⟩
  have h' := hsmul (inv_pos.mpr hc) h
  rwa [Multiset.map_map,
    show ((c⁻¹ * ·) ∘ (c * ·)) = id from funext fun x ↦ inv_mul_cancel_left₀ hc.ne' x,
    Multiset.map_id] at h'

private lemma isOrderedPerronRoot_map_addHom {S T : Type*}
    [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
    [CommRing T] [LinearOrder T] [IsStrictOrderedRing T]
    {g : S →+ T} (hg : StrictMono g) {Λ : Multiset S} {r : S}
    (h : IsOrderedPerronRoot Λ r) : IsOrderedPerronRoot (Λ.map g) (g r) := by
  rw [isOrderedPerronRoot_def] at h ⊢
  refine ⟨Multiset.mem_map_of_mem g h.1, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg (by simpa only [map_zero] using hg.monotone hx0)]
    exact hg.monotone (by simpa [abs_of_nonneg hx0] using h.2 x hx)
  · rw [abs_of_neg (by simpa only [map_zero] using hg hx0), ← map_neg]
    exact hg.monotone (by simpa [abs_of_neg hx0] using h.2 x hx)

end GenericStepHelpers

section PartitionedSixAndThreeDefs
variable {S : Type*} [Ring S] [LinearOrder S]

/-- Sign-partitioned six-rule collection transition `CS6Step` (rules (i)--(vi) of Theorem 7). -/
inductive CS6Step : Multiset (Multiset S) → Multiset (Multiset S) → Prop
  | join (Γ₁ Γ₂ : Multiset S) (R) : CS6Step (Γ₁ ::ₘ Γ₂ ::ₘ R) ((Γ₁ + Γ₂) ::ₘ R)
  | rule_ii {r ε : S} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) (hε : 0 < ε) :
      CS6Step ((r ::ₘ Δ) ::ₘ R) (((r + ε) ::ₘ Δ) ::ₘ R)
  | rule_iii {r a ε : S} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : a ≤ 0)
      (hε : 0 < ε) : CS6Step ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + ε) ::ₘ (a - ε) ::ₘ Δ) ::ₘ R)
  | rule_iv {r a ε : S} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : ε ≤ a)
      (hε : 0 < ε) : CS6Step ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + ε) ::ₘ (a - ε) ::ₘ Δ) ::ₘ R)
  | rule_v {r a ε : S} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : a < 0)
      (habs : ε ≤ |a|) (hε : 0 < ε) :
      CS6Step ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + ε) ::ₘ (a + ε) ::ₘ Δ) ::ₘ R)
  | rule_vi {r a ε : S} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : 0 ≤ a)
      (hε : 0 < ε) : CS6Step ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + ε) ::ₘ (a + ε) ::ₘ Δ) ::ₘ R)

/-- Definition 8 (`C_{S,6}`-realizability). -/
def IsCS6Realizable (Λ : Multiset S) : Prop :=
  Relation.ReflTransGen CS6Step (Multiset.replicate Λ.card {0}) {Λ}
theorem isCS6Realizable_def (Λ : Multiset S) :
    IsCS6Realizable Λ ↔ Relation.ReflTransGen CS6Step (Multiset.replicate Λ.card {0}) {Λ} := by rfl

/-- Sign-partitioned three-rule collection transition `CS3Step` (rules (i)--(iii) of Theorem 7). -/
inductive CS3Step : Multiset (Multiset S) → Multiset (Multiset S) → Prop
  | join (Γ₁ Γ₂ : Multiset S) (R) : CS3Step (Γ₁ ::ₘ Γ₂ ::ₘ R) ((Γ₁ + Γ₂) ::ₘ R)
  | rule_ii {r ε : S} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) (hε : 0 < ε) :
      CS3Step ((r ::ₘ Δ) ::ₘ R) (((r + ε) ::ₘ Δ) ::ₘ R)
  | rule_iii {r a ε : S} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : a ≤ 0)
      (hε : 0 < ε) : CS3Step ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + ε) ::ₘ (a - ε) ::ₘ Δ) ::ₘ R)

/-- Definition 9 (`C_{S,3}`-realizability). -/
def IsCS3Realizable (Λ : Multiset S) : Prop :=
  Relation.ReflTransGen CS3Step (Multiset.replicate Λ.card {0}) {Λ}
theorem isCS3Realizable_def (Λ : Multiset S) :
    IsCS3Realizable Λ ↔ Relation.ReflTransGen CS3Step (Multiset.replicate Λ.card {0}) {Λ} := by rfl

theorem CS6Step.add_right {F F'} (T : Multiset (Multiset S)) (h : CS6Step F F') :
    CS6Step (F + T) (F' + T) := by
  cases h <;> simp only [Multiset.cons_add]
  exacts [.join _ _ _, .rule_ii _ ‹_› ‹_›, .rule_iii _ ‹_› ‹_› ‹_›, .rule_iv _ ‹_› ‹_› ‹_›,
    .rule_v _ ‹_› ‹_› ‹_› ‹_›, .rule_vi _ ‹_› ‹_› ‹_›]
theorem CS3Step.add_right {F F'} (T : Multiset (Multiset S)) (h : CS3Step F F') :
    CS3Step (F + T) (F' + T) := by
  cases h <;> simp only [Multiset.cons_add]
  exacts [.join _ _ _, .rule_ii _ ‹_› ‹_›, .rule_iii _ ‹_› ‹_› ‹_›]
theorem CS3Step.cs6Step {F F' : Multiset (Multiset S)} (h : CS3Step F F') : CS6Step F F' := by
  cases h; exacts [.join _ _ _, .rule_ii _ ‹_› ‹_›, .rule_iii _ ‹_› ‹_› ‹_›]
theorem CS6Step.cRealizableStep {F F' : Multiset (Multiset S)} (h : CS6Step F F') :
    CRealizableStep F F' := by
  cases h
  exacts [.join _ _ _, .perron_shift _ ‹_› ‹_›, .guo_sub _ ‹_› ‹_›, .guo_sub _ ‹_› ‹_›,
    .guo_add _ ‹_› ‹_›, .guo_add _ ‹_› ‹_›]

@[simp] theorem not_isCS6Realizable_zero : ¬ IsCS6Realizable (0 : Multiset S) :=
  generic_not_realizable_zero fun h ↦ by cases h <;> exact Multiset.cons_ne_zero
@[simp] theorem not_isCS3Realizable_zero : ¬ IsCS3Realizable (0 : Multiset S) :=
  generic_not_realizable_zero fun h ↦ by cases h <;> exact Multiset.cons_ne_zero
@[simp] theorem isCS6Realizable_singleton_zero : IsCS6Realizable ({(0 : S)} : Multiset S) :=
  (isCS6Realizable_def _).mpr (by simpa using Relation.ReflTransGen.refl)
@[simp] theorem isCS3Realizable_singleton_zero : IsCS3Realizable ({(0 : S)} : Multiset S) :=
  (isCS3Realizable_def _).mpr (by simpa using Relation.ReflTransGen.refl)
theorem IsCS6Realizable.ne_zero {Λ : Multiset S} (h : IsCS6Realizable Λ) : Λ ≠ 0 :=
  fun h0 ↦ not_isCS6Realizable_zero (h0 ▸ h)
theorem IsCS3Realizable.ne_zero {Λ : Multiset S} (h : IsCS3Realizable Λ) : Λ ≠ 0 :=
  fun h0 ↦ not_isCS3Realizable_zero (h0 ▸ h)
theorem IsCS6Realizable.of_reflTransGen {m : ℕ} {Λ : Multiset S}
    (h : Relation.ReflTransGen CS6Step (Multiset.replicate m {(0 : S)}) {Λ}) :
    m = Λ.card ∧ IsCS6Realizable Λ :=
  generic_of_reflTransGen (fun hs ↦ by cases hs <;> simp [add_assoc]) h
theorem IsCS3Realizable.of_reflTransGen {m : ℕ} {Λ : Multiset S}
    (h : Relation.ReflTransGen CS3Step (Multiset.replicate m {(0 : S)}) {Λ}) :
    m = Λ.card ∧ IsCS3Realizable Λ :=
  generic_of_reflTransGen (fun hs ↦ by cases hs <;> simp [add_assoc]) h

theorem IsCS6Realizable.add {Λ₁ Λ₂ : Multiset S} (h₁ : IsCS6Realizable Λ₁)
    (h₂ : IsCS6Realizable Λ₂) : IsCS6Realizable (Λ₁ + Λ₂) :=
  generic_add_closure CS6Step.join (fun T {_ _} hs ↦ hs.add_right T) h₁ h₂
theorem IsCS6Realizable.rule_ii {r ε : S} {Δ} (hΛ : IsCS6Realizable (r ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) (hε : 0 < ε) : IsCS6Realizable ((r + ε) ::ₘ Δ) :=
  generic_tail hΛ (.rule_ii 0 hr hε)
theorem IsCS6Realizable.rule_iii {r a ε : S} {Δ} (hΛ : IsCS6Realizable (r ::ₘ a ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : a ≤ 0) (hε : 0 < ε) :
    IsCS6Realizable ((r + ε) ::ₘ (a - ε) ::ₘ Δ) := generic_tail hΛ (.rule_iii 0 hr ha hε)
theorem IsCS6Realizable.rule_iv {r a ε : S} {Δ} (hΛ : IsCS6Realizable (r ::ₘ a ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : ε ≤ a) (hε : 0 < ε) :
    IsCS6Realizable ((r + ε) ::ₘ (a - ε) ::ₘ Δ) := generic_tail hΛ (.rule_iv 0 hr ha hε)
theorem IsCS6Realizable.rule_v {r a ε : S} {Δ} (hΛ : IsCS6Realizable (r ::ₘ a ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : a < 0) (habs : ε ≤ |a|) (hε : 0 < ε) :
    IsCS6Realizable ((r + ε) ::ₘ (a + ε) ::ₘ Δ) := generic_tail hΛ (.rule_v 0 hr ha habs hε)
theorem IsCS6Realizable.rule_vi {r a ε : S} {Δ} (hΛ : IsCS6Realizable (r ::ₘ a ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : 0 ≤ a) (hε : 0 < ε) :
    IsCS6Realizable ((r + ε) ::ₘ (a + ε) ::ₘ Δ) := generic_tail hΛ (.rule_vi 0 hr ha hε)

theorem IsCS3Realizable.add {Λ₁ Λ₂ : Multiset S} (h₁ : IsCS3Realizable Λ₁)
    (h₂ : IsCS3Realizable Λ₂) : IsCS3Realizable (Λ₁ + Λ₂) :=
  generic_add_closure CS3Step.join (fun T {_ _} hs ↦ hs.add_right T) h₁ h₂
theorem IsCS3Realizable.rule_ii {r ε : S} {Δ} (hΛ : IsCS3Realizable (r ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) (hε : 0 < ε) : IsCS3Realizable ((r + ε) ::ₘ Δ) :=
  generic_tail hΛ (.rule_ii 0 hr hε)
theorem IsCS3Realizable.rule_iii {r a ε : S} {Δ} (hΛ : IsCS3Realizable (r ::ₘ a ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : a ≤ 0) (hε : 0 < ε) :
    IsCS3Realizable ((r + ε) ::ₘ (a - ε) ::ₘ Δ) := generic_tail hΛ (.rule_iii 0 hr ha hε)

/-- Structural induction principle for `IsCS6Realizable`. -/
theorem IsCS6Realizable.induction_on {P : Multiset S → Prop} {Λ : Multiset S}
    (hΛ : IsCS6Realizable Λ) (hzero : P {(0 : S)})
    (hjoin : ∀ {Γ₁ Γ₂}, IsCS6Realizable Γ₁ → IsCS6Realizable Γ₂ → P Γ₁ → P Γ₂ → P (Γ₁ + Γ₂))
    (hii : ∀ {r ε : S} {Δ}, IsCS6Realizable (r ::ₘ Δ) → IsOrderedPerronRoot (r ::ₘ Δ) r →
      0 < ε → P (r ::ₘ Δ) → P ((r + ε) ::ₘ Δ))
    (hiii : ∀ {r a ε} {Δ}, IsCS6Realizable (r ::ₘ a ::ₘ Δ) → IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r →
      a ≤ 0 → 0 < ε → P (r ::ₘ a ::ₘ Δ) → P ((r + ε) ::ₘ (a - ε) ::ₘ Δ))
    (hiv : ∀ {r a ε} {Δ}, IsCS6Realizable (r ::ₘ a ::ₘ Δ) → IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r →
      ε ≤ a → 0 < ε → P (r ::ₘ a ::ₘ Δ) → P ((r + ε) ::ₘ (a - ε) ::ₘ Δ))
    (hv : ∀ {r a ε} {Δ}, IsCS6Realizable (r ::ₘ a ::ₘ Δ) → IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r →
      a < 0 → ε ≤ |a| → 0 < ε → P (r ::ₘ a ::ₘ Δ) → P ((r + ε) ::ₘ (a + ε) ::ₘ Δ))
    (hvi : ∀ {r a ε} {Δ}, IsCS6Realizable (r ::ₘ a ::ₘ Δ) → IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r →
      0 ≤ a → 0 < ε → P (r ::ₘ a ::ₘ Δ) → P ((r + ε) ::ₘ (a + ε) ::ₘ Δ)) : P Λ :=
  collection_induction (Q := IsCS6Realizable) P hΛ isCS6Realizable_singleton_zero hzero
    fun ih hs ↦ by
    rcases hs with ⟨_, _, _⟩ | ⟨_, hr, hε⟩ | ⟨_, hr, ha, hε⟩ | ⟨_, hr, ha, hε⟩ |
        ⟨_, hr, ha, habs, hε⟩ | ⟨_, hr, ha, hε⟩
    · exact inv_join ih fun q₁ q₂ ↦ ⟨q₁.1.add q₂.1, hjoin q₁.1 q₂.1 q₁.2 q₂.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_ii hr hε, hii q.1 hr hε q.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_iii hr ha hε, hiii q.1 hr ha hε q.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_iv hr ha hε, hiv q.1 hr ha hε q.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_v hr ha habs hε, hv q.1 hr ha habs hε q.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_vi hr ha hε, hvi q.1 hr ha hε q.2⟩

/-- Structural induction principle for `IsCS3Realizable`. -/
theorem IsCS3Realizable.induction_on {P : Multiset S → Prop} {Λ : Multiset S}
    (hΛ : IsCS3Realizable Λ) (hzero : P {(0 : S)})
    (hjoin : ∀ {Γ₁ Γ₂}, IsCS3Realizable Γ₁ → IsCS3Realizable Γ₂ → P Γ₁ → P Γ₂ → P (Γ₁ + Γ₂))
    (hii : ∀ {r ε : S} {Δ}, IsCS3Realizable (r ::ₘ Δ) → IsOrderedPerronRoot (r ::ₘ Δ) r →
      0 < ε → P (r ::ₘ Δ) → P ((r + ε) ::ₘ Δ))
    (hiii : ∀ {r a ε} {Δ}, IsCS3Realizable (r ::ₘ a ::ₘ Δ) → IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r →
      a ≤ 0 → 0 < ε → P (r ::ₘ a ::ₘ Δ) → P ((r + ε) ::ₘ (a - ε) ::ₘ Δ)) : P Λ :=
  collection_induction (Q := IsCS3Realizable) P hΛ isCS3Realizable_singleton_zero hzero
    fun ih hs ↦ by
    rcases hs with ⟨_, _, _⟩ | ⟨_, hr, hε⟩ | ⟨_, hr, ha, hε⟩
    · exact inv_join ih fun q₁ q₂ ↦ ⟨q₁.1.add q₂.1, hjoin q₁.1 q₂.1 q₁.2 q₂.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_ii hr hε, hii q.1 hr hε q.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_iii hr ha hε, hiii q.1 hr ha hε q.2⟩

theorem IsCS3Realizable.isCS6Realizable {Λ : Multiset S} (h : IsCS3Realizable Λ) :
    IsCS6Realizable Λ := Relation.ReflTransGen.mono (fun _ _ ↦ CS3Step.cs6Step) _ _ h

end PartitionedSixAndThreeDefs

section OrderedCS6AndCS3API
variable {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]

private lemma cs6Step_map_addHom
    {T : Type*} [CommRing T] [LinearOrder T] [IsStrictOrderedRing T]
    {g : S →+ T} (hg : StrictMono g) {F F' : Multiset (Multiset S)} (h : CS6Step F F') :
    CS6Step (F.map (Multiset.map g)) (F'.map (Multiset.map g)) := by
  have pr {Λ : Multiset S} {r : S} (h : IsOrderedPerronRoot Λ r) :=
    isOrderedPerronRoot_map_addHom hg h
  cases h with
  | join Γ₁ Γ₂ R =>
    simpa [map_add] using CS6Step.join (Γ₁.map g) (Γ₂.map g) (R.map (Multiset.map g))
  | rule_ii R hr hε =>
    simpa [map_add] using CS6Step.rule_ii _ (by simpa using pr hr) (by simpa using hg hε)
  | rule_iii R hr ha hε =>
    simpa [map_add, map_sub] using CS6Step.rule_iii _
      (by simpa using pr hr) (by simpa using hg.monotone ha) (by simpa using hg hε)
  | rule_iv R hr ha hε =>
    simpa [map_add, map_sub] using
      CS6Step.rule_iv _ (by simpa using pr hr) (hg.monotone ha) (by simpa using hg hε)
  | @rule_v r a ε Δ R hr ha habs hε =>
    rw [abs_of_neg ha] at habs
    have hga : g a < 0 := by simpa only [map_zero] using hg ha
    simpa [map_add] using CS6Step.rule_v _ (by simpa using pr hr) hga
      (by rw [abs_of_neg hga, ← map_neg]; exact hg.monotone habs) (by simpa using hg hε)
  | rule_vi R hr ha hε =>
    simpa [map_add] using CS6Step.rule_vi _
      (by simpa using pr hr) (by simpa using hg.monotone ha) (by simpa using hg hε)

private lemma cs3Step_map_addHom
    {T : Type*} [CommRing T] [LinearOrder T] [IsStrictOrderedRing T]
    {g : S →+ T} (hg : StrictMono g) {F F' : Multiset (Multiset S)} (h : CS3Step F F') :
    CS3Step (F.map (Multiset.map g)) (F'.map (Multiset.map g)) := by
  have pr {Λ : Multiset S} {r : S} (h : IsOrderedPerronRoot Λ r) :=
    isOrderedPerronRoot_map_addHom hg h
  cases h with
  | join Γ₁ Γ₂ R =>
    simpa [map_add] using CS3Step.join (Γ₁.map g) (Γ₂.map g) (R.map (Multiset.map g))
  | rule_ii R hr hε =>
    simpa [map_add] using CS3Step.rule_ii _ (by simpa using pr hr) (by simpa using hg hε)
  | rule_iii R hr ha hε =>
    simpa [map_add, map_sub] using CS3Step.rule_iii _
      (by simpa using pr hr) (by simpa using hg.monotone ha) (by simpa using hg hε)

theorem IsCS6Realizable.map_of_strictMono
    {T : Type*} [CommRing T] [LinearOrder T] [IsStrictOrderedRing T]
    {f : S →+* T} (hf : StrictMono f) {Λ : Multiset S} (h : IsCS6Realizable Λ) :
    IsCS6Realizable (Λ.map f) :=
  generic_map_realizable f (map_zero f) (fun hs ↦ cs6Step_map_addHom (g := (f : S →+ T)) hf hs) h
theorem IsCS3Realizable.map_of_strictMono
    {T : Type*} [CommRing T] [LinearOrder T] [IsStrictOrderedRing T]
    {f : S →+* T} (hf : StrictMono f) {Λ : Multiset S} (h : IsCS3Realizable Λ) :
    IsCS3Realizable (Λ.map f) :=
  generic_map_realizable f (map_zero f) (fun hs ↦ cs3Step_map_addHom (g := (f : S →+ T)) hf hs) h

theorem IsCS6Realizable.smul_pos {c : S} (hc : 0 < c) {Λ : Multiset S} (h : IsCS6Realizable Λ) :
    IsCS6Realizable (Λ.map (c * ·)) :=
  generic_map_realizable (AddMonoidHom.mulLeft c) (mul_zero c)
    (fun hs ↦ cs6Step_map_addHom (g := AddMonoidHom.mulLeft c)
      (fun _ _ hxy ↦ mul_lt_mul_of_pos_left hxy hc) hs) h
theorem IsCS3Realizable.smul_pos {c : S} (hc : 0 < c) {Λ : Multiset S} (h : IsCS3Realizable Λ) :
    IsCS3Realizable (Λ.map (c * ·)) :=
  generic_map_realizable (AddMonoidHom.mulLeft c) (mul_zero c)
    (fun hs ↦ cs3Step_map_addHom (g := AddMonoidHom.mulLeft c)
      (fun _ _ hxy ↦ mul_lt_mul_of_pos_left hxy hc) hs) h

@[simp] theorem isCS6Realizable_map_mul_pos_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {c : K} (hc : 0 < c) {Λ : Multiset K} :
    IsCS6Realizable (Λ.map (c * ·)) ↔ IsCS6Realizable Λ :=
  generic_map_mul_pos_iff IsCS6Realizable.smul_pos hc
@[simp] theorem isCS3Realizable_map_mul_pos_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {c : K} (hc : 0 < c) {Λ : Multiset K} :
    IsCS3Realizable (Λ.map (c * ·)) ↔ IsCS3Realizable Λ :=
  generic_map_mul_pos_iff IsCS3Realizable.smul_pos hc

private lemma reflTransGen_cs6Step_of_cRealizableStep {F F' : Multiset (Multiset S)}
    (h : CRealizableStep F F') : Relation.ReflTransGen CS6Step F F' := by
  cases h with
  | join Γ₁ Γ₂ R => exact .single (.join Γ₁ Γ₂ R)
  | perron_shift R hr hε => exact .single (.rule_ii R hr hε)
  | @guo_add r a ε Δ R hr hε =>
    rcases le_or_gt 0 a with ha | ha; · exact .single (.rule_vi R hr ha hε)
    rcases le_or_gt ε |a| with habs | hlt; · exact .single (.rule_v R hr ha habs hε)
    have h₁ : CS6Step ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + -a) ::ₘ 0 ::ₘ Δ) ::ₘ R) := by
      simpa [add_neg_cancel] using CS6Step.rule_v R hr ha (abs_of_neg ha).ge (neg_pos.mpr ha)
    have hr₁ : IsOrderedPerronRoot ((r + -a) ::ₘ 0 ::ₘ Δ) (r + -a) := by
      simpa [add_neg_cancel] using hr.guo_shift (neg_pos.mpr ha) (.inl rfl)
    have h₂ := CS6Step.rule_vi R hr₁ le_rfl (show 0 < ε + a by rw [abs_of_neg ha] at hlt; linarith)
    rw [show r + -a + (ε + a) = r + ε by ring, show (0 : S) + (ε + a) = a + ε by ring] at h₂
    exact .tail (.single h₁) h₂
  | @guo_sub r a ε Δ R hr hε =>
    rcases le_or_gt a 0 with ha | ha; · exact .single (.rule_iii R hr ha hε)
    rcases le_or_gt ε a with ha' | hlt; · exact .single (.rule_iv R hr ha' hε)
    have h₁ : CS6Step ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + a) ::ₘ 0 ::ₘ Δ) ::ₘ R) := by
      simpa [sub_self] using CS6Step.rule_iv R hr le_rfl ha
    have hr₁ : IsOrderedPerronRoot ((r + a) ::ₘ 0 ::ₘ Δ) (r + a) := by
      simpa [sub_self, sub_eq_add_neg] using hr.guo_shift ha (.inr rfl)
    have h₂ := CS6Step.rule_iii R hr₁ le_rfl (sub_pos.mpr hlt)
    rw [show r + a + (ε - a) = r + ε by ring, show (0 : S) - (ε - a) = a - ε by ring] at h₂
    exact .tail (.single h₁) h₂

/-- Equivalence of `Matrix.IsCRealizable` and `IsCS6Realizable`. -/
theorem isCRealizable_iff_isCS6Realizable {Λ : Multiset S} :
    Matrix.IsCRealizable Λ ↔ IsCS6Realizable Λ := by
  rw [isCRealizable_def, isCS6Realizable_def]
  exact ⟨fun h ↦ Relation.reflTransGen_closed
      (fun _ _ ↦ reflTransGen_cs6Step_of_cRealizableStep) _ _ h,
    fun h ↦ Relation.ReflTransGen.mono (fun _ _ ↦ CS6Step.cRealizableStep) _ _ h⟩
/-- Over `ℝ`, Borobia--Moro--Soto `C`-realizability coincides with `C_{ℝ,6}`-realizability. -/
theorem isCRealizable_real_iff_isCS6Realizable {Λ : Multiset ℝ} :
    Matrix.IsCRealizable Λ ↔ IsCS6Realizable Λ := isCRealizable_iff_isCS6Realizable
theorem IsCS6Realizable.isNonnegSpectrumRealizable {Λ : Multiset ℝ} (h : IsCS6Realizable Λ) :
    IsNonnegSpectrumRealizable (Λ.map Complex.ofReal) :=
  (isCRealizable_iff_isCS6Realizable.mpr h).isNonnegSpectrumRealizable
theorem IsCS3Realizable.isNonnegSpectrumRealizable {Λ : Multiset ℝ} (h : IsCS3Realizable Λ) :
    IsNonnegSpectrumRealizable (Λ.map Complex.ofReal) :=
  h.isCS6Realizable.isNonnegSpectrumRealizable

end OrderedCS6AndCS3API

/-! ### 4. Subsection 2.1: Integer Unit-Step Rules, Equivalences, and Corollary 12 -/

section IntegerUnitRules

/-- Theorem 10(i)--(vi): unit-step realizability preservation over `ℤ`. -/
theorem int_unit_rules_isNonnegSpectrumRealizable :
    (∀ {Λ Γ : Multiset ℤ}, IsNonnegSpectrumRealizable (Λ.map ((↑) : ℤ → ℂ)) →
      IsNonnegSpectrumRealizable (Γ.map ((↑) : ℤ → ℂ)) →
      IsNonnegSpectrumRealizable ((Λ + Γ).map ((↑) : ℤ → ℂ))) ∧
    (∀ {r : ℤ} {Δ}, IsNonnegSpectrumRealizable ((r ::ₘ Δ).map ((↑) : ℤ → ℂ)) →
      IsOrderedPerronRoot (r ::ₘ Δ) r →
      IsNonnegSpectrumRealizable (((r + 1) ::ₘ Δ).map ((↑) : ℤ → ℂ))) ∧
    (∀ {r a : ℤ} {Δ}, IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map ((↑) : ℤ → ℂ)) →
      IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r → a ≤ 0 →
      IsNonnegSpectrumRealizable (((r + 1) ::ₘ (a - 1) ::ₘ Δ).map ((↑) : ℤ → ℂ))) ∧
    (∀ {r a : ℤ} {Δ}, IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map ((↑) : ℤ → ℂ)) →
      IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r → 0 < a →
      IsNonnegSpectrumRealizable (((r + 1) ::ₘ (a - 1) ::ₘ Δ).map ((↑) : ℤ → ℂ))) ∧
    (∀ {r a : ℤ} {Δ}, IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map ((↑) : ℤ → ℂ)) →
      IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r → a < 0 →
      IsNonnegSpectrumRealizable (((r + 1) ::ₘ (a + 1) ::ₘ Δ).map ((↑) : ℤ → ℂ))) ∧
    (∀ {r a : ℤ} {Δ}, IsNonnegSpectrumRealizable ((r ::ₘ a ::ₘ Δ).map ((↑) : ℤ → ℂ)) →
      IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r → 0 ≤ a →
      IsNonnegSpectrumRealizable (((r + 1) ::ₘ (a + 1) ::ₘ Δ).map ((↑) : ℤ → ℂ))) :=
  have H := int_partitioned_rules_isNonnegSpectrumRealizable
  ⟨H.1, fun h hr ↦ H.2.1 h hr Int.zero_lt_one, fun h hr ha ↦ H.2.2.1 h hr ha Int.zero_lt_one,
    fun h hr ha ↦ H.2.2.2.1 h hr (by omega) Int.zero_lt_one,
    fun h hr ha ↦ H.2.2.2.2.1 h hr ha (by rw [abs_of_neg ha]; omega) Int.zero_lt_one,
    fun h hr ha ↦ H.2.2.2.2.2 h hr ha Int.zero_lt_one⟩

/-- Unit-step six-rule integer collection transition (`ε = 1`, Theorem 10 / Definition 11). -/
inductive UnitCZ6Step : Multiset (Multiset ℤ) → Multiset (Multiset ℤ) → Prop
  | join (Γ₁ Γ₂ : Multiset ℤ) (R) : UnitCZ6Step (Γ₁ ::ₘ Γ₂ ::ₘ R) ((Γ₁ + Γ₂) ::ₘ R)
  | rule_ii {r : ℤ} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) :
      UnitCZ6Step ((r ::ₘ Δ) ::ₘ R) (((r + 1) ::ₘ Δ) ::ₘ R)
  | rule_iii {r a : ℤ} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : a ≤ 0) :
      UnitCZ6Step ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + 1) ::ₘ (a - 1) ::ₘ Δ) ::ₘ R)
  | rule_iv {r a : ℤ} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : 0 < a) :
      UnitCZ6Step ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + 1) ::ₘ (a - 1) ::ₘ Δ) ::ₘ R)
  | rule_v {r a : ℤ} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : a < 0) :
      UnitCZ6Step ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + 1) ::ₘ (a + 1) ::ₘ Δ) ::ₘ R)
  | rule_vi {r a : ℤ} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : 0 ≤ a) :
      UnitCZ6Step ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + 1) ::ₘ (a + 1) ::ₘ Δ) ::ₘ R)

/-- Definition 11 (`C_{ℤ,6}`-realizability via unit steps). -/
def IsCZ6Realizable (Λ : Multiset ℤ) : Prop :=
  Relation.ReflTransGen UnitCZ6Step (Multiset.replicate Λ.card {0}) {Λ}
theorem isCZ6Realizable_def (Λ : Multiset ℤ) : IsCZ6Realizable Λ ↔
    Relation.ReflTransGen UnitCZ6Step (Multiset.replicate Λ.card {0}) {Λ} := by rfl

/-- Unit-step three-rule integer collection transition (`ε = 1`, Definition 11). -/
inductive UnitCZ3Step : Multiset (Multiset ℤ) → Multiset (Multiset ℤ) → Prop
  | join (Γ₁ Γ₂ : Multiset ℤ) (R) : UnitCZ3Step (Γ₁ ::ₘ Γ₂ ::ₘ R) ((Γ₁ + Γ₂) ::ₘ R)
  | rule_ii {r : ℤ} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) :
      UnitCZ3Step ((r ::ₘ Δ) ::ₘ R) (((r + 1) ::ₘ Δ) ::ₘ R)
  | rule_iii {r a : ℤ} {Δ} (R) (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : a ≤ 0) :
      UnitCZ3Step ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + 1) ::ₘ (a - 1) ::ₘ Δ) ::ₘ R)

/-- Definition 11 (`C_{ℤ,3}`-realizability via unit steps). -/
def IsCZ3Realizable (Λ : Multiset ℤ) : Prop :=
  Relation.ReflTransGen UnitCZ3Step (Multiset.replicate Λ.card {0}) {Λ}
theorem isCZ3Realizable_def (Λ : Multiset ℤ) : IsCZ3Realizable Λ ↔
    Relation.ReflTransGen UnitCZ3Step (Multiset.replicate Λ.card {0}) {Λ} := by rfl

theorem UnitCZ6Step.add_right {F F'} (T : Multiset (Multiset ℤ)) (h : UnitCZ6Step F F') :
    UnitCZ6Step (F + T) (F' + T) := by
  cases h <;> simp only [Multiset.cons_add]
  exacts [.join _ _ _, .rule_ii _ ‹_›, .rule_iii _ ‹_› ‹_›, .rule_iv _ ‹_› ‹_›,
    .rule_v _ ‹_› ‹_›, .rule_vi _ ‹_› ‹_›]
theorem UnitCZ3Step.add_right {F F'} (T : Multiset (Multiset ℤ)) (h : UnitCZ3Step F F') :
    UnitCZ3Step (F + T) (F' + T) := by
  cases h <;> simp only [Multiset.cons_add]
  exacts [.join _ _ _, .rule_ii _ ‹_›, .rule_iii _ ‹_› ‹_›]
theorem UnitCZ3Step.unitCZ6Step {F F'} (h : UnitCZ3Step F F') : UnitCZ6Step F F' := by
  cases h; exacts [.join _ _ _, .rule_ii _ ‹_›, .rule_iii _ ‹_› ‹_›]
theorem UnitCZ6Step.cs6Step {F F'} (h : UnitCZ6Step F F') : CS6Step F F' := by
  rcases h with ⟨_, _, _⟩ | ⟨_, hr⟩ | ⟨_, hr, ha⟩ | ⟨_, hr, ha⟩ | ⟨_, hr, ha⟩ | ⟨_, hr, ha⟩
  exacts [.join _ _ _, .rule_ii _ hr Int.zero_lt_one, .rule_iii _ hr ha Int.zero_lt_one,
    .rule_iv _ hr (by omega) Int.zero_lt_one,
    .rule_v _ hr ha (by rw [abs_of_neg ha]; omega) Int.zero_lt_one,
    .rule_vi _ hr ha Int.zero_lt_one]
theorem UnitCZ3Step.cs3Step {F F'} (h : UnitCZ3Step F F') : CS3Step F F' := by
  cases h; exacts [.join _ _ _, .rule_ii _ ‹_› Int.zero_lt_one, .rule_iii _ ‹_› ‹_› Int.zero_lt_one]

@[simp] theorem not_isCZ6Realizable_zero : ¬ IsCZ6Realizable 0 :=
  generic_not_realizable_zero fun h ↦ by cases h <;> exact Multiset.cons_ne_zero
@[simp] theorem not_isCZ3Realizable_zero : ¬ IsCZ3Realizable 0 :=
  generic_not_realizable_zero fun h ↦ by cases h <;> exact Multiset.cons_ne_zero
@[simp] theorem isCZ6Realizable_singleton_zero : IsCZ6Realizable {0} :=
  (isCZ6Realizable_def _).mpr (by simpa using Relation.ReflTransGen.refl)
@[simp] theorem isCZ3Realizable_singleton_zero : IsCZ3Realizable {0} :=
  (isCZ3Realizable_def _).mpr (by simpa using Relation.ReflTransGen.refl)
theorem IsCZ6Realizable.ne_zero {Λ : Multiset ℤ} (h : IsCZ6Realizable Λ) : Λ ≠ 0 :=
  fun h0 ↦ not_isCZ6Realizable_zero (h0 ▸ h)
theorem IsCZ3Realizable.ne_zero {Λ : Multiset ℤ} (h : IsCZ3Realizable Λ) : Λ ≠ 0 :=
  fun h0 ↦ not_isCZ3Realizable_zero (h0 ▸ h)
theorem IsCZ6Realizable.of_reflTransGen {m : ℕ} {Λ : Multiset ℤ}
    (h : Relation.ReflTransGen UnitCZ6Step (Multiset.replicate m {0}) {Λ}) :
    m = Λ.card ∧ IsCZ6Realizable Λ :=
  generic_of_reflTransGen (fun hs ↦ by cases hs <;> simp [add_assoc]) h
theorem IsCZ3Realizable.of_reflTransGen {m : ℕ} {Λ : Multiset ℤ}
    (h : Relation.ReflTransGen UnitCZ3Step (Multiset.replicate m {0}) {Λ}) :
    m = Λ.card ∧ IsCZ3Realizable Λ :=
  generic_of_reflTransGen (fun hs ↦ by cases hs <;> simp [add_assoc]) h

theorem IsCZ6Realizable.add {Λ₁ Λ₂ : Multiset ℤ} (h₁ : IsCZ6Realizable Λ₁)
    (h₂ : IsCZ6Realizable Λ₂) : IsCZ6Realizable (Λ₁ + Λ₂) :=
  generic_add_closure UnitCZ6Step.join (fun T {_ _} hs ↦ hs.add_right T) h₁ h₂
theorem IsCZ6Realizable.rule_ii {r : ℤ} {Δ} (hΛ : IsCZ6Realizable (r ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) : IsCZ6Realizable ((r + 1) ::ₘ Δ) :=
  generic_tail hΛ (.rule_ii 0 hr)
theorem IsCZ6Realizable.rule_iii {r a : ℤ} {Δ} (hΛ : IsCZ6Realizable (r ::ₘ a ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : a ≤ 0) :
    IsCZ6Realizable ((r + 1) ::ₘ (a - 1) ::ₘ Δ) := generic_tail hΛ (.rule_iii 0 hr ha)
theorem IsCZ6Realizable.rule_iv {r a : ℤ} {Δ} (hΛ : IsCZ6Realizable (r ::ₘ a ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : 0 < a) :
    IsCZ6Realizable ((r + 1) ::ₘ (a - 1) ::ₘ Δ) := generic_tail hΛ (.rule_iv 0 hr ha)
theorem IsCZ6Realizable.rule_v {r a : ℤ} {Δ} (hΛ : IsCZ6Realizable (r ::ₘ a ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : a < 0) :
    IsCZ6Realizable ((r + 1) ::ₘ (a + 1) ::ₘ Δ) := generic_tail hΛ (.rule_v 0 hr ha)
theorem IsCZ6Realizable.rule_vi {r a : ℤ} {Δ} (hΛ : IsCZ6Realizable (r ::ₘ a ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : 0 ≤ a) :
    IsCZ6Realizable ((r + 1) ::ₘ (a + 1) ::ₘ Δ) := generic_tail hΛ (.rule_vi 0 hr ha)

theorem IsCZ3Realizable.add {Λ₁ Λ₂ : Multiset ℤ} (h₁ : IsCZ3Realizable Λ₁)
    (h₂ : IsCZ3Realizable Λ₂) : IsCZ3Realizable (Λ₁ + Λ₂) :=
  generic_add_closure UnitCZ3Step.join (fun T {_ _} hs ↦ hs.add_right T) h₁ h₂
theorem IsCZ3Realizable.rule_ii {r : ℤ} {Δ} (hΛ : IsCZ3Realizable (r ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) : IsCZ3Realizable ((r + 1) ::ₘ Δ) :=
  generic_tail hΛ (.rule_ii 0 hr)
theorem IsCZ3Realizable.rule_iii {r a : ℤ} {Δ} (hΛ : IsCZ3Realizable (r ::ₘ a ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : a ≤ 0) :
    IsCZ3Realizable ((r + 1) ::ₘ (a - 1) ::ₘ Δ) := generic_tail hΛ (.rule_iii 0 hr ha)

/-- Structural induction principle for `IsCZ6Realizable`. -/
theorem IsCZ6Realizable.induction_on {P : Multiset ℤ → Prop} {Λ : Multiset ℤ}
    (hΛ : IsCZ6Realizable Λ) (hzero : P {0})
    (hjoin : ∀ {Γ₁ Γ₂}, IsCZ6Realizable Γ₁ → IsCZ6Realizable Γ₂ → P Γ₁ → P Γ₂ → P (Γ₁ + Γ₂))
    (hii : ∀ {r : ℤ} {Δ}, IsCZ6Realizable (r ::ₘ Δ) → IsOrderedPerronRoot (r ::ₘ Δ) r →
      P (r ::ₘ Δ) → P ((r + 1) ::ₘ Δ))
    (hiii : ∀ {r a : ℤ} {Δ}, IsCZ6Realizable (r ::ₘ a ::ₘ Δ) → IsOrderedPerronRoot
      (r ::ₘ a ::ₘ Δ) r → a ≤ 0 → P (r ::ₘ a ::ₘ Δ) → P ((r + 1) ::ₘ (a - 1) ::ₘ Δ))
    (hiv : ∀ {r a : ℤ} {Δ}, IsCZ6Realizable (r ::ₘ a ::ₘ Δ) → IsOrderedPerronRoot
      (r ::ₘ a ::ₘ Δ) r → 0 < a → P (r ::ₘ a ::ₘ Δ) → P ((r + 1) ::ₘ (a - 1) ::ₘ Δ))
    (hv : ∀ {r a : ℤ} {Δ}, IsCZ6Realizable (r ::ₘ a ::ₘ Δ) → IsOrderedPerronRoot
      (r ::ₘ a ::ₘ Δ) r → a < 0 → P (r ::ₘ a ::ₘ Δ) → P ((r + 1) ::ₘ (a + 1) ::ₘ Δ))
    (hvi : ∀ {r a : ℤ} {Δ}, IsCZ6Realizable (r ::ₘ a ::ₘ Δ) → IsOrderedPerronRoot
      (r ::ₘ a ::ₘ Δ) r → 0 ≤ a → P (r ::ₘ a ::ₘ Δ) → P ((r + 1) ::ₘ (a + 1) ::ₘ Δ)) : P Λ :=
  collection_induction (Q := IsCZ6Realizable) P hΛ isCZ6Realizable_singleton_zero hzero
    fun ih hs ↦ by
    rcases hs with ⟨_, _, _⟩ | ⟨_, hr⟩ | ⟨_, hr, ha⟩ | ⟨_, hr, ha⟩ | ⟨_, hr, ha⟩ | ⟨_, hr, ha⟩
    · exact inv_join ih fun q₁ q₂ ↦ ⟨q₁.1.add q₂.1, hjoin q₁.1 q₂.1 q₁.2 q₂.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_ii hr, hii q.1 hr q.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_iii hr ha, hiii q.1 hr ha q.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_iv hr ha, hiv q.1 hr ha q.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_v hr ha, hv q.1 hr ha q.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_vi hr ha, hvi q.1 hr ha q.2⟩

/-- Structural induction principle for `IsCZ3Realizable`. -/
theorem IsCZ3Realizable.induction_on {P : Multiset ℤ → Prop} {Λ : Multiset ℤ}
    (hΛ : IsCZ3Realizable Λ) (hzero : P {0})
    (hjoin : ∀ {Γ₁ Γ₂}, IsCZ3Realizable Γ₁ → IsCZ3Realizable Γ₂ → P Γ₁ → P Γ₂ → P (Γ₁ + Γ₂))
    (hii : ∀ {r : ℤ} {Δ}, IsCZ3Realizable (r ::ₘ Δ) → IsOrderedPerronRoot (r ::ₘ Δ) r →
      P (r ::ₘ Δ) → P ((r + 1) ::ₘ Δ))
    (hiii : ∀ {r a : ℤ} {Δ}, IsCZ3Realizable (r ::ₘ a ::ₘ Δ) → IsOrderedPerronRoot
      (r ::ₘ a ::ₘ Δ) r → a ≤ 0 → P (r ::ₘ a ::ₘ Δ) → P ((r + 1) ::ₘ (a - 1) ::ₘ Δ)) : P Λ :=
  collection_induction (Q := IsCZ3Realizable) P hΛ isCZ3Realizable_singleton_zero hzero
    fun ih hs ↦ by
    rcases hs with ⟨_, _, _⟩ | ⟨_, hr⟩ | ⟨_, hr, ha⟩
    · exact inv_join ih fun q₁ q₂ ↦ ⟨q₁.1.add q₂.1, hjoin q₁.1 q₂.1 q₁.2 q₂.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_ii hr, hii q.1 hr q.2⟩
    · exact inv_cons ih fun q ↦ ⟨q.1.rule_iii hr ha, hiii q.1 hr ha q.2⟩

theorem IsCZ3Realizable.isCZ6Realizable {Λ : Multiset ℤ} (h : IsCZ3Realizable Λ) :
    IsCZ6Realizable Λ :=
  Relation.ReflTransGen.mono (fun _ _ ↦ UnitCZ3Step.unitCZ6Step) _ _ h

private lemma unitCZ_iter {Step : Multiset (Multiset ℤ) → Multiset (Multiset ℤ) → Prop}
    {f : ℕ → Multiset (Multiset ℤ)} {m : ℕ} (hs : ∀ k < m, Step (f k) (f (k + 1)))
    {F F' : Multiset (Multiset ℤ)} (h0 : f 0 = F) (hm : f m = F') :
    Relation.ReflTransGen Step F F' := by
  subst h0 hm; induction m with
  | zero => exact .refl
  | succ m ih => exact .tail (ih fun k hk ↦ hs k (Nat.lt_succ_of_lt hk)) (hs m (Nat.lt_succ_self m))

private lemma perron_shift_nat {r : ℤ} {Δ : Multiset ℤ} (hr : IsOrderedPerronRoot (r ::ₘ Δ) r)
    (k : ℕ) : IsOrderedPerronRoot ((r + k) ::ₘ Δ) (r + k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simpa using hr
  exact hr.perron_shift (Int.natCast_pos.mpr hk)

private lemma perron_guo_nat {r a : ℤ} {Δ : Multiset ℤ}
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (k : ℕ) :
    IsOrderedPerronRoot ((r + k) ::ₘ (a + k) ::ₘ Δ) (r + k) ∧
      IsOrderedPerronRoot ((r + k) ::ₘ (a - k) ::ₘ Δ) (r + k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · exact ⟨by simpa using hr, by simpa using hr⟩
  have hk' : (0 : ℤ) < k := Int.natCast_pos.mpr hk
  exact ⟨hr.guo_shift hk' (.inl rfl), by simpa [sub_eq_add_neg] using hr.guo_shift hk' (.inr rfl)⟩

private lemma reflTransGen_unitCZ3Step_of_cs3Step {F F' : Multiset (Multiset ℤ)}
    (h : CS3Step F F') : Relation.ReflTransGen UnitCZ3Step F F' := by
  cases h with
  | join Γ₁ Γ₂ R => exact .single (.join Γ₁ Γ₂ R)
  | @rule_ii r ε Δ R hr hε =>
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hε.le
    exact unitCZ_iter (f := fun k ↦ ((r + k) ::ₘ Δ) ::ₘ R) (m := m) (fun k _ ↦ by
      convert UnitCZ3Step.rule_ii R (perron_shift_nat hr k) using 2; push_cast; simp [add_assoc])
      (by simp) (by simp)
  | @rule_iii r a ε Δ R hr ha hε =>
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hε.le
    exact unitCZ_iter (f := fun k ↦ ((r + k) ::ₘ (a - k) ::ₘ Δ) ::ₘ R) (m := m) (fun k _ ↦ by
      convert UnitCZ3Step.rule_iii R (perron_guo_nat hr k).2 (by omega) using 2
      push_cast; simp [add_assoc, sub_sub]) (by simp) (by simp)

private lemma reflTransGen_unitCZ6Step_of_cs6Step {F F' : Multiset (Multiset ℤ)}
    (h : CS6Step F F') : Relation.ReflTransGen UnitCZ6Step F F' := by
  cases h with
  | join Γ₁ Γ₂ R => exact .single (.join Γ₁ Γ₂ R)
  | rule_ii R hr hε =>
    exact Relation.ReflTransGen.mono (fun _ _ ↦ UnitCZ3Step.unitCZ6Step) _ _
      (reflTransGen_unitCZ3Step_of_cs3Step (.rule_ii R hr hε))
  | rule_iii R hr ha hε =>
    exact Relation.ReflTransGen.mono (fun _ _ ↦ UnitCZ3Step.unitCZ6Step) _ _
      (reflTransGen_unitCZ3Step_of_cs3Step (.rule_iii R hr ha hε))
  | @rule_iv r a ε Δ R hr ha hε =>
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hε.le
    exact unitCZ_iter (f := fun k ↦ ((r + k) ::ₘ (a - k) ::ₘ Δ) ::ₘ R) (m := m) (fun k hk ↦ by
      convert UnitCZ6Step.rule_iv R (perron_guo_nat hr k).2 (by omega) using 2
      push_cast; simp [add_assoc, sub_sub]) (by simp) (by simp)
  | @rule_v r a ε Δ R hr ha habs hε =>
    have ha_le : a ≤ -ε := by rw [abs_of_neg ha] at habs; omega
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hε.le
    exact unitCZ_iter (f := fun k ↦ ((r + k) ::ₘ (a + k) ::ₘ Δ) ::ₘ R) (m := m) (fun k hk ↦ by
      convert UnitCZ6Step.rule_v R (perron_guo_nat hr k).1 (by omega) using 2
      push_cast; simp [add_assoc]) (by simp) (by simp)
  | @rule_vi r a ε Δ R hr ha hε =>
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hε.le
    exact unitCZ_iter (f := fun k ↦ ((r + k) ::ₘ (a + k) ::ₘ Δ) ::ₘ R) (m := m) (fun k _ ↦ by
      convert UnitCZ6Step.rule_vi R (perron_guo_nat hr k).1 (by omega) using 2
      push_cast; simp [add_assoc]) (by simp) (by simp)

/-- Splitting integer steps into unit steps gives `IsCS6Realizable Λ ↔ IsCZ6Realizable Λ`. -/
theorem isCS6Realizable_int_iff_isCZ6Realizable {Λ : Multiset ℤ} :
    IsCS6Realizable Λ ↔ IsCZ6Realizable Λ := by
  rw [isCS6Realizable_def, isCZ6Realizable_def]
  exact ⟨fun h ↦ Relation.reflTransGen_closed
      (fun _ _ ↦ reflTransGen_unitCZ6Step_of_cs6Step) _ _ h,
    fun h ↦ Relation.ReflTransGen.mono (fun _ _ ↦ UnitCZ6Step.cs6Step) _ _ h⟩
/-- Splitting integer steps into unit steps gives `IsCS3Realizable Λ ↔ IsCZ3Realizable Λ`. -/
theorem isCS3Realizable_int_iff_isCZ3Realizable {Λ : Multiset ℤ} :
    IsCS3Realizable Λ ↔ IsCZ3Realizable Λ := by
  rw [isCS3Realizable_def, isCZ3Realizable_def]
  exact ⟨fun h ↦ Relation.reflTransGen_closed
      (fun _ _ ↦ reflTransGen_unitCZ3Step_of_cs3Step) _ _ h,
    fun h ↦ Relation.ReflTransGen.mono (fun _ _ ↦ UnitCZ3Step.cs3Step) _ _ h⟩

theorem IsCZ3Realizable.int_smul_pos {m : ℤ} (hm : 0 < m) {Λ : Multiset ℤ}
    (h : IsCZ3Realizable Λ) : IsCZ3Realizable (Λ.map (m * ·)) :=
  isCS3Realizable_int_iff_isCZ3Realizable.mp
    ((isCS3Realizable_int_iff_isCZ3Realizable.mpr h).smul_pos hm)
theorem IsCZ6Realizable.int_smul_pos {m : ℤ} (hm : 0 < m) {Λ : Multiset ℤ}
    (h : IsCZ6Realizable Λ) : IsCZ6Realizable (Λ.map (m * ·)) :=
  isCS6Realizable_int_iff_isCZ6Realizable.mp
    ((isCS6Realizable_int_iff_isCZ6Realizable.mpr h).smul_pos hm)

/-- Corollary 12: every `C_{ℤ,6}`-realizable integer multiset is NIEP-realizable.
-/
theorem IsCZ6Realizable.isNonnegSpectrumRealizable {Λ : Multiset ℤ} (h : IsCZ6Realizable Λ) :
    IsNonnegSpectrumRealizable (Λ.map ((↑) : ℤ → ℂ)) := by
  have hR : IsCS6Realizable (Λ.map (Int.castRingHom ℝ)) :=
    (isCS6Realizable_int_iff_isCZ6Realizable.mpr h).map_of_strictMono strictMono_intCast
  simpa [Multiset.map_map] using hR.isNonnegSpectrumRealizable
/-- Corollary 12: every `C_{ℤ,3}`-realizable integer multiset is NIEP-realizable.
-/
theorem IsCZ3Realizable.isNonnegSpectrumRealizable {Λ : Multiset ℤ} (h : IsCZ3Realizable Λ) :
    IsNonnegSpectrumRealizable (Λ.map ((↑) : ℤ → ℂ)) := h.isCZ6Realizable.isNonnegSpectrumRealizable
/-- Corollary 12: every integer multiset that is either `C_{ℤ,6}`- or
`C_{ℤ,3}`-realizable is NIEP-realizable. -/
theorem isNonnegSpectrumRealizable_of_isCZ6Realizable_or_isCZ3Realizable {Λ : Multiset ℤ}
    (h : IsCZ6Realizable Λ ∨ IsCZ3Realizable Λ) :
    IsNonnegSpectrumRealizable (Λ.map ((↑) : ℤ → ℂ)) :=
  h.elim IsCZ6Realizable.isNonnegSpectrumRealizable IsCZ3Realizable.isNonnegSpectrumRealizable

end IntegerUnitRules

end Papers.arxiv_2401_07857
