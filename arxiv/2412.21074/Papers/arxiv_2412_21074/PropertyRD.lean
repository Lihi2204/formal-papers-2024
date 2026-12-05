module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "Relatively uniformly continuous semigroups on ordered vector spaces",
   arXiv:2412.21074, https://arxiv.org/abs/2412.21074v1, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130556. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SmoothMapOrder
public import PaperLib.Analysis.FunctionalSpaces.ContDiffIcc
public import Papers.arxiv_2412_21074.Localization

/-!
# Conditions `(R)` and `(D)` on Ordered Vector Spaces (`arXiv:2412.21074v1`, Section 3)

Formalization of Section 3 (`\label{R-property}` through `\label{Thm.5.7-KK2020}`) of E. Emelyanov,
N. Erkurşun-Özcan, and S. Gorokhova, *Relatively uniformly continuous semigroups on ordered vector
spaces* (`arXiv:2412.21074v1`):

- `HasPropertyR`: Vulikh's condition `(R)` (the Luxemburg–Zaanen
  `σ`-property) on ordered vector spaces, order-unit sufficiency (`HasPropertyR.of_isOrderUnit`),
  instances on `ℝ`, `X × Y`, `NormedSpace.ContDiffIcc a b n`, and
  `SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ`, and the negative witness
  `not_hasPropertyR_finsupp_nat_real` on `ℕ →₀ ℝ`.
- `hasPropertyR_tfae`: four-way equivalence characterizing condition `(R)` via
  common regulators for countable families of `ru`-convergent nets or sequences.
- `HasPropertyD` and `hasPropertyR_imp_hasPropertyD`: Kandić–Kaplin property `(D)` for positive
  semigroups on OVSs, the implication `(R) → (D)` under a generating cone, and instances on `ℝ`,
  `NormedSpace.ContDiffIcc a b n`, and `SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ`.
- `contDiffIcc_unit_hasPropertyR_not_isRuComplete`, `contDiffIcc_hasPropertyR_not_isRuComplete`, and
  `contDiffIcc_zero_isRuComplete`: `C^n[0, 1]` (and `C^n[a, b]` for
  `a < b`) satisfies `(R)` with generating cone and order unit `1` yet is not `ru`-complete for
  `1 ≤ n` (matching the source's positive-integer convention `ℕ = {1, 2, ...}`), whereas `C^0[a, b]`
  is `ru`-complete.
- `smoothMap_hasPropertyR_not_isRuComplete` and `smoothMap_dim_zero_isRuComplete`:
  `C^∞(ℝ^k, ℝ)` satisfies `(R)` with generating cone yet is not `ru`-complete for `1 ≤ k`,
  whereas `C^∞(ℝ^0, ℝ)` is `ru`-complete.
- `isRuc_iff_isRuDense_and_isOrderBoundedAtZero`: localization of
  `IsRuc` for positive semigroups under property `(D)`.

## Main declarations

- `Papers.arxiv_2412_21074.HasPropertyR`, `Papers.arxiv_2412_21074.hasPropertyR_tfae`,
  `Papers.arxiv_2412_21074.not_hasPropertyR_finsupp_nat_real`
- `Papers.arxiv_2412_21074.HasPropertyD`,
  `Papers.arxiv_2412_21074.hasPropertyR_imp_hasPropertyD`
- `Papers.arxiv_2412_21074.contDiffIcc_unit_hasPropertyR_not_isRuComplete`,
  `Papers.arxiv_2412_21074.contDiffIcc_hasPropertyR_not_isRuComplete`,
  `Papers.arxiv_2412_21074.contDiffIcc_zero_isRuComplete`
- `Papers.arxiv_2412_21074.smoothMap_hasPropertyR_not_isRuComplete`,
  `Papers.arxiv_2412_21074.smoothMap_dim_zero_isRuComplete`
- `Papers.arxiv_2412_21074.isRuc_iff_isRuDense_and_isOrderBoundedAtZero`

## Source correspondence (`main.tex`, `arXiv:2412.21074v1`)

- `\label{R-property}` (`main.tex:480`): `HasPropertyR`.
- `\label{C-prop}` (`main.tex:490`): `hasPropertyR_tfae`.
- `\label{Def.5.1-KK2020}` (`main.tex:546`): `HasPropertyD`.
- `\label{R implies D}` (`main.tex:565`): `hasPropertyR_imp_hasPropertyD`.
- `\label{OBS with (R)}` (`main.tex:615`): `contDiffIcc_unit_hasPropertyR_not_isRuComplete`,
  `contDiffIcc_hasPropertyR_not_isRuComplete`, `contDiffIcc_zero_isRuComplete`.
- `\label{OVS with (R)}` (`main.tex:622`): `smoothMap_hasPropertyR_not_isRuComplete`,
  `smoothMap_dim_zero_isRuComplete`.
- `\label{Thm.5.7-KK2020}` (`main.tex:631`): `isRuc_iff_isRuDense_and_isOrderBoundedAtZero`.

## Formalization Notes

None in Section 3 (the paper uses the positive-integer convention `ℕ = {1, 2, ...}`, made explicit
as `1 ≤ n` and `1 ≤ k` in `\label{OBS with (R)}` and `\label{OVS with (R)}`).
-/

public section

namespace Papers.arxiv_2412_21074

open NormedSpace OrderedVectorSpace PaperLib PaperLib.OrderedVectorSpace TopologicalSpace

/-! ### Condition `(R)` and Common Regulators -/

section ConditionR

universe u

private lemma nonneg_of_neg_le_self {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {w : X} (hw : -w ≤ w) : 0 ≤ w := by
  have h2 : 0 ≤ (2 : ℝ) • w := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    exact (neg_add_cancel w).symm.trans_le (add_le_add hw le_rfl)
  simpa [smul_smul] using smul_le_smul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)

private lemma smul_le_smul_right_of_nonneg {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {r s : ℝ} {u : X}
    (hrs : r ≤ s) (hu : 0 ≤ u) : r • u ≤ s • u :=
  sub_nonneg.mp (by rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hrs) hu)

private lemma nat_inv_add_one_le {n m : ℕ} (h : m ≤ n) :
    ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ :=
  (inv_le_inv₀ (Nat.cast_pos.mpr (Nat.succ_pos n))
    (Nat.cast_pos.mpr (Nat.succ_pos m))).mpr (Nat.cast_le.mpr (Nat.add_le_add_right h 1))

private lemma ruTendstoWith_ulift {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {x : ℕ → X} {a u : X} (h : RuTendstoWith x a u) :
    RuTendstoWith (fun m : ULift.{u} ℕ ↦ x m.down) a u := by
  obtain ⟨α₀, hmono, hα₀⟩ := h
  exact ⟨fun n ↦ ULift.up (α₀ n), fun _ _ hmn ↦ hmono hmn, fun n m hm ↦ hα₀ n m.down hm⟩

/-- An ordered real vector space `X` satisfies *condition `(R)`* (the `σ`-property) if every
sequence `(y_k)` in `X` can be rescaled by nonzero real scalars `λ_k ≠ 0` into a single symmetric
order interval `[-u, u]`. -/
class HasPropertyR (X : Type*) [AddCommGroup X] [PartialOrder X] [Module ℝ X] : Prop where
  /-- Every sequence admits nonzero scalar multipliers making it uniformly order bounded. -/
  exists_regulator : ∀ y : ℕ → X, ∃ u : X, ∃ lam : ℕ → ℝ,
    (∀ k, lam k ≠ 0) ∧ ∀ k, -u ≤ lam k • y k ∧ lam k • y k ≤ u

/-- Definitional equality for `HasPropertyR`. -/
lemma hasPropertyR_def (X : Type*) [AddCommGroup X] [PartialOrder X] [Module ℝ X] :
    HasPropertyR X =
      (∀ y : ℕ → X, ∃ u : X, ∃ lam : ℕ → ℝ,
        (∀ k, lam k ≠ 0) ∧ ∀ k, -u ≤ lam k • y k ∧ lam k • y k ≤ u) :=
  propext ⟨fun h ↦ h.exists_regulator, fun h ↦ ⟨h⟩⟩

@[simp]
lemma hasPropertyR_iff (X : Type*) [AddCommGroup X] [PartialOrder X] [Module ℝ X] :
    HasPropertyR X ↔
      ∀ y : ℕ → X, ∃ u : X, ∃ lam : ℕ → ℝ,
        (∀ k, lam k ≠ 0) ∧ ∀ k, -u ≤ lam k • y k ∧ lam k • y k ≤ u :=
  ⟨fun h ↦ h.exists_regulator, fun h ↦ ⟨h⟩⟩

/-- In an OVS with `HasPropertyR`, every sequence admits a nonnegative regulator `u ≥ 0` and
strictly positive rescaling factors `lam k > 0`. -/
theorem HasPropertyR.exists_pos_regulator {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [HasPropertyR X] (y : ℕ → X) :
    ∃ u : X, ∃ lam : ℕ → ℝ, 0 ≤ u ∧ (∀ k, 0 < lam k) ∧
      ∀ k, -u ≤ lam k • y k ∧ lam k • y k ≤ u := by
  obtain ⟨u, lam, hne, hbd⟩ := HasPropertyR.exists_regulator y
  refine ⟨u, fun k ↦ |lam k|, nonneg_of_neg_le_self ((hbd 0).1.trans (hbd 0).2),
    fun k ↦ abs_pos.mpr (hne k), fun k ↦ ?_⟩
  dsimp only
  rcases le_or_gt 0 (lam k) with hk | hk
  · rw [abs_of_nonneg hk]
    exact hbd k
  · rw [abs_of_neg hk, neg_smul]
    exact ⟨neg_le_neg (hbd k).2, neg_le.mp (hbd k).1⟩

/-- Every OVS possessing an order unit satisfies condition `(R)`. -/
theorem HasPropertyR.of_isOrderUnit {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {e : X} (he : Order.IsOrderUnit e) :
    HasPropertyR X := by
  obtain ⟨he0, hunit⟩ := Order.isOrderUnit_iff_exists_real_nonneg.mp he
  refine ⟨fun y ↦ ?_⟩
  choose r hr_nn hr_bd using fun k ↦ hunit (y k)
  refine ⟨e, fun k ↦ (r k + 1)⁻¹, fun k ↦ inv_ne_zero (by linarith [hr_nn k]), fun k ↦ ?_⟩
  have hpos : 0 < r k + 1 := by linarith [hr_nn k]
  have hdiv_le : (r k + 1)⁻¹ * r k ≤ 1 := by rw [inv_mul_le_iff₀ hpos, mul_one]; linarith
  have hsmul_le : ((r k + 1)⁻¹ * r k) • e ≤ e := by
    simpa only [one_smul] using smul_le_smul_right_of_nonneg hdiv_le he0
  have h1 := smul_le_smul_of_nonneg_left (hr_bd k).1 (inv_nonneg.mpr hpos.le)
  have h2 := smul_le_smul_of_nonneg_left (hr_bd k).2 (inv_nonneg.mpr hpos.le)
  rw [smul_neg, smul_smul] at h1
  rw [smul_smul] at h2
  exact ⟨(neg_le_neg hsmul_le).trans h1, h2.trans hsmul_le⟩

/-- Under condition `(R)`, any countable family of `ru`-convergent nets (in any index universe
`w`) shares a single common regulator `u ≥ 0`. -/
theorem HasPropertyR.exists_common_regulator_net.{u', w} {X : Type u'} [AddCommGroup X]
    [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [HasPropertyR X]
    {Γ : ℕ → Type w} [∀ k, Preorder (Γ k)] {x : ∀ k, Γ k → X} {a : ℕ → X}
    (hx : ∀ k, RuTendsto (x k) (a k)) :
    ∃ u : X, 0 ≤ u ∧ ∀ k, RuTendstoWith (x k) (a k) u := by
  choose y hy using hx
  obtain ⟨u, lam, hu0, hlam_pos, hbd⟩ := HasPropertyR.exists_pos_regulator y
  refine ⟨u, hu0, fun k ↦ ?_⟩
  obtain ⟨α₀, hmono, hα₀⟩ := hy k
  have hy_le : y k ≤ (lam k)⁻¹ • u := by
    have hsmul := smul_le_smul_of_nonneg_left (hbd k).2 (inv_nonneg.mpr (hlam_pos k).le)
    rwa [smul_smul, inv_mul_cancel₀ (hlam_pos k).ne', one_smul] at hsmul
  obtain ⟨m, hm⟩ := exists_nat_ge (lam k)⁻¹
  have hm_pos : 0 < m + 1 := Nat.succ_pos m
  refine ⟨fun n ↦ α₀ ((m + 1) * (n + 1)), fun _ _ hmn ↦
    hmono (Nat.mul_le_mul_left (m + 1) (Nat.add_le_add_right hmn 1)), fun n α hα ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hα₀ ((m + 1) * (n + 1)) α hα
  have hr_nn : 0 ≤ (((m + 1) * (n + 1) + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hmul_le : (((m + 1) * (n + 1) + 1 : ℕ) : ℝ)⁻¹ * (lam k)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
    have h1_le : (((m + 1) * (n + 1) + 1 : ℕ) : ℝ)⁻¹ ≤
        (((m + 1) * (n + 1) : ℕ) : ℝ)⁻¹ :=
      (inv_le_inv₀ (Nat.cast_pos.mpr (Nat.succ_pos _))
        (Nat.cast_pos.mpr (Nat.mul_pos hm_pos (Nat.succ_pos n)))).mpr
        (Nat.cast_le.mpr (Nat.le_succ _))
    have hm1 : (lam k)⁻¹ ≤ ((m + 1 : ℕ) : ℝ) := hm.trans (Nat.cast_le.mpr (Nat.le_succ m))
    calc (((m + 1) * (n + 1) + 1 : ℕ) : ℝ)⁻¹ * (lam k)⁻¹
        ≤ (((m + 1) * (n + 1) : ℕ) : ℝ)⁻¹ * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul h1_le hm1 (inv_nonneg.mpr (hlam_pos k).le)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ((n + 1 : ℕ) : ℝ)⁻¹ := by push_cast; field_simp
  have hreg : (((m + 1) * (n + 1) + 1 : ℕ) : ℝ)⁻¹ • y k ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u := by
    calc (((m + 1) * (n + 1) + 1 : ℕ) : ℝ)⁻¹ • y k
        ≤ (((m + 1) * (n + 1) + 1 : ℕ) : ℝ)⁻¹ • ((lam k)⁻¹ • u) :=
          smul_le_smul_of_nonneg_left hy_le hr_nn
      _ = ((((m + 1) * (n + 1) + 1 : ℕ) : ℝ)⁻¹ * (lam k)⁻¹) • u := by rw [smul_smul]
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u := smul_le_smul_right_of_nonneg hmul_le hu0
  exact ⟨(neg_le_neg hreg).trans h1, h2.trans hreg⟩

/-- **Four-way characterization of condition `(R)`**: in a real OVS with a generating cone,
`HasPropertyR X` is equivalent to positive-sequence domination and to the existence of a common
regulator for every countable family of `ru`-convergent nets or sequences. -/
theorem hasPropertyR_tfae {X : Type u} [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] (hgen : IsGeneratingCone X) :
    List.TFAE
      [ HasPropertyR X,
        ∀ y : ℕ → X, (∀ k, 0 ≤ y k) →
          ∃ u : X, ∃ lam : ℕ → ℝ, (∀ k, 0 < lam k) ∧ ∀ k, lam k • y k ≤ u,
        ∀ (Γ : ℕ → Type u) [∀ k, Preorder (Γ k)] [∀ k, Nonempty (Γ k)]
          [∀ k, IsDirectedOrder (Γ k)] (x : ∀ k, Γ k → X) (a : ℕ → X),
          (∀ k, RuTendsto (x k) (a k)) → ∃ u : X, ∀ k, RuTendstoWith (x k) (a k) u,
        ∀ (x : ℕ → ℕ → X) (a : ℕ → X),
          (∀ k, RuTendsto (x k) (a k)) → ∃ u : X, ∀ k, RuTendstoWith (x k) (a k) u ] := by
  have _ : IsDirectedOrder X := isDirectedOrder_iff_isGeneratingCone.mpr hgen
  tfae_have 1 → 2 := fun _ y _ ↦
    let ⟨u, lam, _, hlam, hbd⟩ := HasPropertyR.exists_pos_regulator y
    ⟨u, lam, hlam, fun k ↦ (hbd k).2⟩
  tfae_have 2 → 1 := fun h ↦ ⟨fun y ↦ by
    choose z hz_nn hz_lo hz_hi using fun k ↦ exists_nonneg_neg_le_le (y k)
    obtain ⟨u, lam, hlam, hbd⟩ := h z hz_nn
    refine ⟨u, lam, fun k ↦ (hlam k).ne', fun k ↦ ?_⟩
    have h1 := smul_le_smul_of_nonneg_left (hz_lo k) (hlam k).le
    have h2 := smul_le_smul_of_nonneg_left (hz_hi k) (hlam k).le
    rw [smul_neg] at h1
    exact ⟨(neg_le_neg (hbd k)).trans h1, h2.trans (hbd k)⟩⟩
  tfae_have 1 → 3 := fun _ Γ _ _ _ x a hx ↦
    let ⟨u, _, hu⟩ := HasPropertyR.exists_common_regulator_net hx
    ⟨u, hu⟩
  tfae_have 3 → 4 := fun h x a hx ↦ by
    have _ : IsDirectedOrder (ULift.{u} ℕ) :=
      ⟨fun m₁ m₂ ↦ ⟨ULift.up (max m₁.down m₂.down), le_max_left _ _, le_max_right _ _⟩⟩
    obtain ⟨u, hu⟩ := h (fun _ ↦ ULift.{u} ℕ) (fun k m ↦ x k m.down) a
      (fun k ↦ let ⟨v, hv⟩ := hx k; ⟨v, ruTendstoWith_ulift hv⟩)
    refine ⟨u, fun k ↦ ?_⟩
    obtain ⟨α₀, hmono, hα₀⟩ := hu k
    exact ⟨fun n ↦ (α₀ n).down, fun _ _ hmn ↦ hmono hmn, fun n m hm ↦ hα₀ n (ULift.up m) hm⟩
  tfae_have 4 → 1 := fun h ↦ ⟨fun y ↦ by
    choose z hz_nn hz_lo hz_hi using fun k ↦ exists_nonneg_neg_le_le (y k)
    let x : ℕ → ℕ → X := fun k n ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • z k
    have hx : ∀ k : ℕ, RuTendsto (x k) 0 := fun k ↦ ⟨z k, id, monotone_id, fun n m hmn ↦ by
      have hle : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := nat_inv_add_one_le hmn
      have hnn : 0 ≤ x k m := smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (m + 1))) (hz_nn k)
      have hnn' : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • z k :=
        smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (n + 1))) (hz_nn k)
      rw [sub_zero]
      exact ⟨(neg_nonpos.mpr hnn').trans hnn, smul_le_smul_right_of_nonneg hle (hz_nn k)⟩⟩
    obtain ⟨u, hu⟩ := h x 0 hx
    choose α₀ _ hα₀ using hu
    refine ⟨u, fun k ↦ ((α₀ k 0 + 1 : ℕ) : ℝ)⁻¹,
      fun k ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), fun k ↦ ?_⟩
    have hzk : ((α₀ k 0 + 1 : ℕ) : ℝ)⁻¹ • z k ≤ u := by
      simpa [x, sub_zero] using (hα₀ k 0 (α₀ k 0) le_rfl).2
    have hr_pos : 0 ≤ ((α₀ k 0 + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have h1 := smul_le_smul_of_nonneg_left (hz_lo k) hr_pos
    have h2 := smul_le_smul_of_nonneg_left (hz_hi k) hr_pos
    rw [smul_neg] at h1
    exact ⟨(neg_le_neg hzk).trans h1, h2.trans hzk⟩⟩
  tfae_finish

/-- `ℝ` satisfies condition `(R)`. -/
instance instHasPropertyRReal : HasPropertyR ℝ :=
  HasPropertyR.of_isOrderUnit (Order.isOrderUnit_iff_exists_real_nonneg.mpr
    ⟨zero_le_one, fun x ↦ ⟨|x|, abs_nonneg x, by simpa using neg_abs_le x,
      by simpa using le_abs_self x⟩⟩)

private lemma smul_min_abs_le {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {a b : ℝ} {x u : X}
    (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (hu : 0 ≤ u)
    (hbd : -u ≤ a • x ∧ a • x ≤ u) : -u ≤ b • x ∧ b • x ≤ u := by
  have hc : 0 ≤ b * a⁻¹ := mul_nonneg hb.le (inv_nonneg.mpr ha.le)
  have h1 : b * a⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one ha]; exact hba
  have hle : (b * a⁻¹) • u ≤ u := by
    simpa only [one_smul] using smul_le_smul_right_of_nonneg h1 hu
  refine ⟨(neg_le_neg hle).trans ?_, ?_⟩
  · have h := smul_le_smul_of_nonneg_left hbd.1 hc
    rwa [smul_neg, smul_smul, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one] at h
  · have h := smul_le_smul_of_nonneg_left hbd.2 hc
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one] at h
    exact h.trans hle

/-- Binary products of ordered vector spaces satisfying `(R)` satisfy `(R)`. -/
instance instHasPropertyRProd {X Y : Type*} [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] [HasPropertyR X] [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [HasPropertyR Y] :
    HasPropertyR (X × Y) where
  exists_regulator f := by
    obtain ⟨u₁, lam₁, hu₁, hlam₁, hbd₁⟩ := HasPropertyR.exists_pos_regulator fun k ↦ (f k).1
    obtain ⟨u₂, lam₂, hu₂, hlam₂, hbd₂⟩ := HasPropertyR.exists_pos_regulator fun k ↦ (f k).2
    refine ⟨(u₁, u₂), fun k ↦ min (lam₁ k) (lam₂ k),
      fun k ↦ (lt_min (hlam₁ k) (hlam₂ k)).ne', fun k ↦ ?_⟩
    have h1 := smul_min_abs_le (hlam₁ k) (lt_min (hlam₁ k) (hlam₂ k)) (min_le_left _ _) hu₁
      (hbd₁ k)
    have h2 := smul_min_abs_le (hlam₂ k) (lt_min (hlam₁ k) (hlam₂ k)) (min_le_right _ _) hu₂
      (hbd₂ k)
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `ContDiffIcc a b n` (`C^n[a, b]`) satisfies condition `(R)` via its order unit `1`. -/
instance instHasPropertyRContDiffIcc (a b : ℝ) (n : ℕ) : HasPropertyR (ContDiffIcc a b n) :=
  HasPropertyR.of_isOrderUnit ContDiffIcc.isOrderUnit_one

/-- `SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ` (`C^∞(ℝ^k, ℝ)`) satisfies condition `(R)`.
-/
instance instHasPropertyRSmoothMapTop (k : ℕ) :
    HasPropertyR (SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ) :=
  ⟨fun y ↦
    let ⟨u, lam, hlam, hbd⟩ := SmoothMap.exists_pos_smul_le_smoothMap_top y
    ⟨u, lam, fun m ↦ (hlam m).ne', fun m ↦ ⟨neg_le.mp (hbd m).1, (hbd m).2⟩⟩⟩

/-- Negative witness: `ℕ →₀ ℝ` fails condition `(R)` because no finitely supported sequence `u`
can dominate nonzero multiples of all basis vectors `Finsupp.single k 1`. -/
theorem not_hasPropertyR_finsupp_nat_real : ¬ HasPropertyR (ℕ →₀ ℝ) := by
  intro hR
  obtain ⟨u, lam, hne, hbd⟩ := hR.exists_regulator (fun k : ℕ ↦ Finsupp.single k (1 : ℝ))
  obtain ⟨k, _, hk⟩ := Set.infinite_univ.exists_notMem_finset u.support
  have huk : u k = 0 := Finsupp.notMem_support_iff.mp hk
  have h1 := (hbd k).1 k
  have h2 := (hbd k).2 k
  simp only [Finsupp.coe_neg, Pi.neg_apply, huk, neg_zero, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1 h2
  exact hne k (le_antisymm h2 h1)

end ConditionR

/-! ### Property `(D)` and `(R) → (D)` -/

section PropertyD

universe u

private lemma three_mul_nat_add_one_inv (n : ℕ) :
    3 * (((3 * n + 2 + 1 : ℕ) : ℝ)⁻¹) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  have h : ((3 * n + 2 + 1 : ℕ) : ℝ) = 3 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_mul]

private lemma exists_monotone_ge_Ioi_od (β : ℕ → (Set.Ioi (0 : ℝ))ᵒᵈ) :
    ∃ α₀ : ℕ → (Set.Ioi (0 : ℝ))ᵒᵈ, Monotone α₀ ∧ ∀ n : ℕ, β n ≤ α₀ n := by
  let g : ℕ → (Set.Ioi (0 : ℝ))ᵒᵈ := Nat.rec (β 0) fun k prev ↦
    OrderDual.toDual ⟨min (OrderDual.ofDual prev).1 (OrderDual.ofDual (β (k + 1))).1,
      lt_min (OrderDual.ofDual prev).2 (OrderDual.ofDual (β (k + 1))).2⟩
  refine ⟨g, monotone_nat_of_le_succ fun k ↦
    OrderDual.ofDual_le_ofDual.mp (Subtype.coe_le_coe.mp (min_le_left _ _)), fun k ↦ ?_⟩
  cases k with
  | zero => exact le_rfl
  | succ m => exact OrderDual.ofDual_le_ofDual.mp (Subtype.coe_le_coe.mp (min_le_right _ _))

/-- An ordered vector space `X` has *property `(D)`* if every positive semigroup `(T s)_{s ≥ 0}`
that is `ruc` at zero on an `ru`-dense subset `D ⊆ X` and maps `ru`-null sequences `(x_n)`
uniformly over `(0, ∞) × ℕ` (`T h x_n - x_n →^{ru} 0`) is `IsRuc`. -/
class HasPropertyD (X : Type u) [AddCommGroup X] [PartialOrder X] [Module ℝ X] : Prop where
  /-- Localization criterion for positive semigroups on `X`. -/
  isRuc_of_isRuDense : ∀ (T : ℝ → (X →ₗ[ℝ] X)),
    T 0 = LinearMap.id →
    (∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t)) →
    (∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T s x) →
    (∃ D : Set X, IsRuDense D ∧
      ∀ y ∈ D, RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (OrderDual.ofDual h).1 y) y) →
    (∀ x : ℕ → X, RuTendsto x 0 →
      RuTendsto (fun p : (Set.Ioi (0 : ℝ))ᵒᵈ × ℕ ↦
        T (OrderDual.ofDual p.1).1 (x p.2) - x p.2) 0) →
    IsRuc T

/-- Definitional equality for `HasPropertyD`. -/
lemma hasPropertyD_def (X : Type u) [AddCommGroup X] [PartialOrder X] [Module ℝ X] :
    HasPropertyD X =
      (∀ (T : ℝ → (X →ₗ[ℝ] X)),
        T 0 = LinearMap.id →
        (∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t)) →
        (∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T s x) →
        (∃ D : Set X, IsRuDense D ∧
          ∀ y ∈ D, RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (OrderDual.ofDual h).1 y) y) →
        (∀ x : ℕ → X, RuTendsto x 0 →
          RuTendsto (fun p : (Set.Ioi (0 : ℝ))ᵒᵈ × ℕ ↦
            T (OrderDual.ofDual p.1).1 (x p.2) - x p.2) 0) →
        IsRuc T) :=
  propext ⟨fun h ↦ h.isRuc_of_isRuDense, fun h ↦ ⟨h⟩⟩

@[simp]
lemma hasPropertyD_iff (X : Type u) [AddCommGroup X] [PartialOrder X] [Module ℝ X] :
    HasPropertyD X ↔
      ∀ (T : ℝ → (X →ₗ[ℝ] X)),
        T 0 = LinearMap.id →
        (∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t)) →
        (∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T s x) →
        (∃ D : Set X, IsRuDense D ∧
          ∀ y ∈ D, RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (OrderDual.ofDual h).1 y) y) →
        (∀ x : ℕ → X, RuTendsto x 0 →
          RuTendsto (fun p : (Set.Ioi (0 : ℝ))ᵒᵈ × ℕ ↦
            T (OrderDual.ofDual p.1).1 (x p.2) - x p.2) 0) →
        IsRuc T :=
  ⟨fun h ↦ h.isRuc_of_isRuDense, fun h ↦ ⟨h⟩⟩

/-- Every real OVS with a generating cone satisfying condition `(R)` has property `(D)`. -/
theorem hasPropertyR_imp_hasPropertyD {X : Type u} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] (hgen : IsGeneratingCone X)
    [HasPropertyR X] : HasPropertyD X := by
  refine ⟨fun T hT0 hTadd hTpos ⟨D, hD_dense, hD_ruc⟩ hnull ↦ ?_⟩
  refine isRuc_of_pos_at_cone hgen hT0 hTadd hTpos fun x _ ↦ ?_
  obtain ⟨y, hyD, u, N₀, hN₀_mono, hN₀⟩ := hD_dense.exists_seq_ruTendsto x
  have hu0 : 0 ≤ u := RuTendstoWith.nonneg ⟨N₀, hN₀_mono, hN₀⟩
  let z : ℕ → X := fun n ↦ y n - x
  have hz_seq : RuTendsto z 0 := ⟨u, N₀, hN₀_mono, fun k n hn ↦ by
    simpa [z, sub_zero] using hN₀ k n hn⟩
  have hz_net : RuTendstoWith (fun p : (Set.Ioi (0 : ℝ))ᵒᵈ × ℕ ↦ z p.2) 0 u := by
    refine ⟨fun k ↦ (OrderDual.toDual ⟨1, one_pos⟩, N₀ k),
      fun _ _ hmn ↦ ⟨le_rfl, hN₀_mono hmn⟩, fun k p hp ↦ ?_⟩
    simpa [z, sub_zero] using hN₀ k p.2 hp.2
  have _ : IsDirectedOrder (Set.Ioi (0 : ℝ))ᵒᵈ := ⟨fun a b ↦
    ⟨OrderDual.toDual ⟨min (OrderDual.ofDual a).1 (OrderDual.ofDual b).1,
      lt_min (OrderDual.ofDual a).2 (OrderDual.ofDual b).2⟩,
      show min _ _ ≤ _ from min_le_left _ _,
      show min _ _ ≤ _ from min_le_right _ _⟩⟩
  have hTz_null : RuTendsto (fun p : (Set.Ioi (0 : ℝ))ᵒᵈ × ℕ ↦
      T (OrderDual.ofDual p.1).1 (z p.2)) 0 := by
    have hsum := (hnull z hz_seq).add ⟨u, hz_net⟩
    simpa [sub_add_cancel] using hsum
  obtain ⟨v, p₁, _, hp₁⟩ := hTz_null
  have hv0 : 0 ≤ v := RuTendstoWith.nonneg ⟨p₁, ‹_›, hp₁⟩
  obtain ⟨w, hw0, hw_bd⟩ := HasPropertyR.exists_common_regulator_net
    (Γ := fun _ : ℕ ↦ (Set.Ioi (0 : ℝ))ᵒᵈ)
    (x := fun n h ↦ T (OrderDual.ofDual h).1 (y n)) (a := y) fun n ↦ hD_ruc (y n) (hyD n)
  choose α_y _ hα_y using hw_bd
  let n_seq : ℕ → ℕ := fun k ↦ max (N₀ (3 * k + 2)) (p₁ (3 * k + 2)).2
  let β_h : ℕ → (Set.Ioi (0 : ℝ))ᵒᵈ := fun k ↦ OrderDual.toDual
    ⟨min (OrderDual.ofDual (p₁ (3 * k + 2)).1).1
        (OrderDual.ofDual (α_y (n_seq k) (3 * k + 2))).1,
      lt_min (OrderDual.ofDual (p₁ (3 * k + 2)).1).2
        (OrderDual.ofDual (α_y (n_seq k) (3 * k + 2))).2⟩
  obtain ⟨h₀, h₀_mono, hh₀⟩ := exists_monotone_ge_Ioi_od β_h
  refine ⟨u + v + w, h₀, h₀_mono, fun k h hh ↦ ?_⟩
  have hβh : (OrderDual.ofDual h).1 ≤ (OrderDual.ofDual (β_h k)).1 := (hh₀ k).trans hh
  have hp1_fst : (p₁ (3 * k + 2)).1 ≤ h :=
    show (OrderDual.ofDual h).1 ≤ (OrderDual.ofDual (p₁ (3 * k + 2)).1).1 from
      hβh.trans (min_le_left _ _)
  have hα_y_le : α_y (n_seq k) (3 * k + 2) ≤ h :=
    show (OrderDual.ofDual h).1 ≤ (OrderDual.ofDual (α_y (n_seq k) (3 * k + 2))).1 from
      hβh.trans (min_le_right _ _)
  have h1 := hN₀ (3 * k + 2) (n_seq k) (le_max_left _ _)
  have h2 := hp₁ (3 * k + 2) (h, n_seq k) ⟨hp1_fst, le_max_right _ _⟩
  have h3 := hα_y (n_seq k) (3 * k + 2) h hα_y_le
  simp only [sub_zero] at h2
  have hEq : T (OrderDual.ofDual h).1 x - x =
      -(T (OrderDual.ofDual h).1 (z (n_seq k))) +
        (T (OrderDual.ofDual h).1 (y (n_seq k)) - y (n_seq k)) + z (n_seq k) := by
    simp only [z, map_sub]; abel
  let r : ℝ := ((3 * k + 2 + 1 : ℕ) : ℝ)⁻¹
  have hr_nn : 0 ≤ r := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h3_eq : r • (u + v + w) + r • (u + v + w) + r • (u + v + w) =
      ((k + 1 : ℕ) : ℝ)⁻¹ • (u + v + w) := by
    rw [← add_smul, ← add_smul, show r + r + r = 3 * r by ring]
    dsimp [r]
    rw [three_mul_nat_add_one_inv]
  have hle : r • v + r • w + r • u ≤ ((k + 1 : ℕ) : ℝ)⁻¹ • (u + v + w) := by
    rw [← h3_eq]
    have hv_le : v ≤ u + v + w :=
      le_add_of_le_of_nonneg (le_add_of_nonneg_left hu0) hw0
    have hw_le : w ≤ u + v + w := le_add_of_nonneg_left (add_nonneg hu0 hv0)
    have hu_le : u ≤ u + v + w :=
      le_add_of_le_of_nonneg (le_add_of_nonneg_right hv0) hw0
    exact add_le_add (add_le_add (smul_le_smul_of_nonneg_left hv_le hr_nn)
      (smul_le_smul_of_nonneg_left hw_le hr_nn)) (smul_le_smul_of_nonneg_left hu_le hr_nn)
  rw [hEq]
  refine ⟨(neg_le_neg hle).trans ?_, le_trans ?_ hle⟩
  · rw [neg_add, neg_add]
    exact add_le_add (add_le_add (neg_le_neg h2.2) h3.1) h1.1
  · exact add_le_add (add_le_add (neg_le.mp h2.1) h3.2) h1.2

/-- `ℝ` satisfies property `(D)`. -/
instance instHasPropertyDReal : HasPropertyD ℝ :=
  hasPropertyR_imp_hasPropertyD (isDirectedOrder_iff_isGeneratingCone.mp inferInstance)

/-- `ContDiffIcc a b n` (`C^n[a, b]`) satisfies property `(D)`. -/
instance instHasPropertyDContDiffIcc (a b : ℝ) (n : ℕ) : HasPropertyD (ContDiffIcc a b n) :=
  hasPropertyR_imp_hasPropertyD ContDiffIcc.isGeneratingCone

/-- `SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ` (`C^∞(ℝ^k, ℝ)`) satisfies property `(D)`.
-/
instance instHasPropertyDSmoothMapTop (k : ℕ) :
    HasPropertyD (SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ) :=
  hasPropertyR_imp_hasPropertyD SmoothMap.isGeneratingCone

end PropertyD

/-! ### Non-`ru`-Complete Spaces with `(R)` -/

section Examples35And36

private lemma forall_pos_of_isRuCauchyWith {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {f : ℕ → X} {u : X}
    (hcau : IsRuCauchyWith f u) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, -(ε • u) ≤ f m - f l ∧ f m - f l ≤ ε • u := by
  have hu0 : 0 ≤ u := hcau.nonneg
  obtain ⟨α₀, _, hα₀⟩ := isRuCauchyWith_iff.mp hcau
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hle : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ ε := by simpa [one_div] using hk.le
  have hsmul : ((k + 1 : ℕ) : ℝ)⁻¹ • u ≤ ε • u := smul_le_smul_right_of_nonneg hle hu0
  refine ⟨α₀ k, fun m hm l hl ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hα₀ k m hm l hl
  exact ⟨(neg_le_neg hsmul).trans hlo, hhi.trans hsmul⟩

private lemma isRuCauchyWith_of_forall_pos {X : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] {f : ℕ → X} {u : X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N,
      -(ε • u) ≤ f m - f l ∧ f m - f l ≤ ε • u) :
    IsRuCauchyWith f u := by
  choose β hβ using fun k : ℕ ↦
    h ((k + 1 : ℕ) : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k)))
  let α₀ : ℕ → ℕ := Nat.rec (β 0) fun k prev ↦ max prev (β (k + 1))
  have hmono : Monotone α₀ := monotone_nat_of_le_succ fun k ↦ le_max_left _ _
  have hge : ∀ k : ℕ, β k ≤ α₀ k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  exact isRuCauchyWith_iff.mpr ⟨α₀, hmono, fun k m hm l hl ↦
    hβ k m ((hge k).trans hm) l ((hge k).trans hl)⟩

private lemma not_isRuComplete_of_cauchy_not_limit {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {f : ℕ → X} {u : X}
    (hcau : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N,
      -(ε • u) ≤ f m - f l ∧ f m - f l ≤ ε • u)
    (hnolim : ¬ ∃ g w : X, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      -(ε • w) ≤ f m - g ∧ f m - g ≤ ε • w) :
    ¬ IsRuComplete (Set.univ : Set X) := by
  intro hcomp
  obtain ⟨g, _, w, hgw⟩ := isRuComplete_iff_seq.mp hcomp f u (fun _ ↦ Set.mem_univ _)
    (isRuCauchyWith_of_forall_pos hcau)
  exact hnolim ⟨g, w, (ruTendstoWith_iff_forall_pos.mp hgw).2⟩

private lemma isRuComplete_of_forall_cauchy_converges {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    (hconv : ∀ (f : ℕ → X) (u : X),
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, -(ε • u) ≤ f m - f l ∧ f m - f l ≤ ε • u) →
      ∃ g w : X, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, -(ε • w) ≤ f m - g ∧ f m - g ≤ ε • w) :
    IsRuComplete (Set.univ : Set X) := by
  rw [isRuComplete_iff_seq]
  intro f u _ hcau
  obtain ⟨g, w, hgw⟩ := hconv f u (forall_pos_of_isRuCauchyWith hcau)
  obtain ⟨N, hN⟩ := hgw 1 zero_lt_one
  obtain ⟨hlo, hhi⟩ := hN N le_rfl
  rw [one_smul] at hlo hhi
  exact ⟨g, Set.mem_univ _, w,
    ruTendstoWith_iff_forall_pos.mpr ⟨nonneg_of_neg_le_self (hlo.trans hhi), hgw⟩⟩

/-- For `1 ≤ n` and `a < b`, `ContDiffIcc a b n` (`C^n[a, b]`) has a generating cone, order unit
`1`, and condition `(R)`, yet fails `ru`-completeness. -/
theorem contDiffIcc_hasPropertyR_not_isRuComplete {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) (hab : a < b) :
    IsGeneratingCone (ContDiffIcc a b n) ∧
    Order.IsOrderUnit (1 : ContDiffIcc a b n) ∧
    HasPropertyR (ContDiffIcc a b n) ∧
    ¬ IsRuComplete (Set.univ : Set (ContDiffIcc a b n)) :=
  ⟨ContDiffIcc.isGeneratingCone, ContDiffIcc.isOrderUnit_one, inferInstance,
    not_isRuComplete_of_cauchy_not_limit
      (ContDiffIcc.absApprox_ruCauchy a b n)
      (ContDiffIcc.not_exists_ruLimit_absApprox hn hab)⟩

/-- Unit-interval specialization (`C^n[0, 1]`): for `1 ≤ n`, `ContDiffIcc (0 : ℝ) 1 n` has a
generating cone, order unit `1`, and condition `(R)`, yet fails `ru`-completeness. -/
theorem contDiffIcc_unit_hasPropertyR_not_isRuComplete {n : ℕ} (hn : 1 ≤ n) :
    IsGeneratingCone (ContDiffIcc (0 : ℝ) 1 n) ∧
    Order.IsOrderUnit (1 : ContDiffIcc (0 : ℝ) 1 n) ∧
    HasPropertyR (ContDiffIcc (0 : ℝ) 1 n) ∧
    ¬ IsRuComplete (Set.univ : Set (ContDiffIcc (0 : ℝ) 1 n)) :=
  contDiffIcc_hasPropertyR_not_isRuComplete hn zero_lt_one

/-- Boundary sharpness at `n = 0`: `ContDiffIcc a b 0` (`C^0[a, b]`) has a generating cone, order
unit `1`, condition `(R)`, and IS `ru`-complete. -/
theorem contDiffIcc_zero_isRuComplete (a b : ℝ) :
    IsGeneratingCone (ContDiffIcc a b 0) ∧
    Order.IsOrderUnit (1 : ContDiffIcc a b 0) ∧
    HasPropertyR (ContDiffIcc a b 0) ∧
    IsRuComplete (Set.univ : Set (ContDiffIcc a b 0)) :=
  ⟨ContDiffIcc.isGeneratingCone, ContDiffIcc.isOrderUnit_one, inferInstance,
    isRuComplete_of_forall_cauchy_converges ContDiffIcc.exists_limit_of_ruCauchy_zero⟩

/-- For `1 ≤ k`, `SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ` (`C^∞(ℝ^k, ℝ)`) has a
generating cone and satisfies condition `(R)` yet fails `ru`-completeness. -/
theorem smoothMap_hasPropertyR_not_isRuComplete {k : ℕ} (hk : 1 ≤ k) :
    IsGeneratingCone (SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ) ∧
    HasPropertyR (SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ) ∧
    ¬ IsRuComplete (Set.univ : Set (SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ)) :=
  ⟨SmoothMap.isGeneratingCone, inferInstance,
    not_isRuComplete_of_cauchy_not_limit
      (SmoothMap.absApproxTop_ruCauchy hk)
      (SmoothMap.not_exists_ruLimit_absApproxTop hk)⟩

/-- Boundary sharpness at `k = 0`: `C^∞(ℝ^0, ℝ)` has a generating cone, satisfies condition `(R)`,
and IS `ru`-complete. -/
theorem smoothMap_dim_zero_isRuComplete :
    IsGeneratingCone (SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) ℝ) ∧
    HasPropertyR (SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) ℝ) ∧
    IsRuComplete (Set.univ : Set (SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) ℝ)) :=
  ⟨SmoothMap.isGeneratingCone, inferInstance,
    isRuComplete_of_forall_cauchy_converges SmoothMap.ruCauchy_converges_dim_zero⟩

end Examples35And36

/-! ### Localization of `IsRuc` Under Property `(D)` -/

section Theorem37

universe u

/-- A positive semigroup `(T s)_{s ≥ 0}` on an ordered vector space with generating cone and
property `(D)` is `IsRuc` if and only if it is `ruc` at zero on an `ru`-dense subset `D` and is
order bounded at zero (`IsOrderBoundedAtZero`). -/
theorem isRuc_iff_isRuDense_and_isOrderBoundedAtZero {X : Type u} [AddCommGroup X]
    [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [HasPropertyD X]
    (hgen : IsGeneratingCone X) {T : ℝ → (X →ₗ[ℝ] X)} (hT0 : T 0 = LinearMap.id)
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (hTpos : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T s x) :
    IsRuc T ↔
      (∃ D : Set X, IsRuDense D ∧
        ∀ y ∈ D, RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (OrderDual.ofDual h).1 y) y) ∧
      IsOrderBoundedAtZero T := by
  have _ : IsDirectedOrder X := isDirectedOrder_iff_isGeneratingCone.mpr hgen
  refine ⟨fun hruc ↦ ⟨⟨Set.univ, isRuDense_iff_seq.mpr fun x ↦
      ⟨fun _ ↦ x, fun _ ↦ Set.mem_univ _, ruTendsto_const x⟩,
      fun y _ ↦ isRucAtZero_iff.mp (hruc.isRucAtZero hT0) y⟩,
    (hruc.isRucAtZero hT0).isOrderBoundedAtZero hT0⟩, fun ⟨hD, hobz⟩ ↦ ?_⟩
  refine HasPropertyD.isRuc_of_isRuDense T hT0 hTadd hTpos hD fun x hx ↦ ?_
  obtain ⟨y, k₀, hk₀_mono, hk₀⟩ := hx
  have hy0 : 0 ≤ y := RuTendstoWith.nonneg ⟨k₀, hk₀_mono, hk₀⟩
  obtain ⟨h₀, hh₀, _, ⟨z, hz⟩⟩ := isOrderBoundedAtZero_iff.mp hobz y
  have hzy : ∀ h ∈ Set.Icc 0 h₀, 0 ≤ T h y ∧ T h y ≤ z := fun h hh ↦
    ⟨hTpos hh.1 hy0, hz ⟨h, hh, rfl⟩⟩
  refine ⟨z + y, fun n ↦ (OrderDual.toDual ⟨h₀, hh₀⟩, k₀ n),
    fun _ _ hmn ↦ ⟨le_rfl, hk₀_mono hmn⟩, fun n p hp ↦ ?_⟩
  let h : ℝ := (OrderDual.ofDual p.1).1
  have hh_pos : 0 < h := (OrderDual.ofDual p.1).2
  have hh_le : h ≤ h₀ := hp.1
  have hk_le : k₀ n ≤ p.2 := hp.2
  let r : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hr0 : 0 ≤ r := inv_nonneg.mpr (Nat.cast_nonneg (n + 1))
  obtain ⟨hx_lo, hx_hi⟩ := hk₀ n p.2 hk_le
  rw [sub_zero] at hx_lo hx_hi ⊢
  have hmono_Th : Monotone (T h) := fun a b hab ↦
    sub_nonneg.mp (by rw [← map_sub]; exact hTpos hh_pos.le (sub_nonneg.mpr hab))
  have h1 := hmono_Th hx_lo
  have h2 := hmono_Th hx_hi
  rw [map_neg, map_smul] at h1
  rw [map_smul] at h2
  have hTz : T h y ≤ z := (hzy h ⟨hh_pos.le, hh_le⟩).2
  have hrTz : r • T h y ≤ r • z :=
    sub_nonneg.mp (by rw [← smul_sub]; exact smul_nonneg hr0 (sub_nonneg.mpr hTz))
  dsimp only at h1 h2 ⊢
  dsimp only [r] at hrTz
  rw [show T h (x p.2) - x p.2 = T h (x p.2) + (-x p.2) by abel, smul_add, neg_add]
  exact ⟨add_le_add ((neg_le_neg hrTz).trans h1) (neg_le_neg hx_hi),
    add_le_add (h2.trans hrTz) (neg_le.mp hx_lo)⟩

end Theorem37

end Papers.arxiv_2412_21074
