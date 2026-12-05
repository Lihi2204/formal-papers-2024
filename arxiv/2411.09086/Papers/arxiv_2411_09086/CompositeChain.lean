module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2411_09086.WaveSpeed

import all Papers.arxiv_2411_09086.ConservationLaw
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-!
# Composite Waves: Carrier Assignment, Chains, and Midpoint Bounds

Carrier/passenger assignment, lonely weak waves, light/heavy passenger classification,
balanced vs. unbalanced composite waves, composite wave chains, reference midpoints, and
$O(\zeta)$ distance estimates from Sections 4.7–4.8 of Manas Bhatnagar and Robin Young,
*Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`), formalized on
`EuclideanSpace ℝ (Fin N)` under standard Lean axioms.

## Main declarations

* Carrier assignment: `IsCarrierAssignment`, `IsLonelyWeakWave`, `IsLightPassenger`,
  `IsHeavyPassenger`, `IsBalancedComposite`, `IsUnbalancedComposite`, `carrier_of_base`,
  `carrier_preimage_ordConnected`, `exists_base_or_lonelyWeakWave`,
  `light_or_heavy_of_passenger`, `balanced_or_unbalanced_of_carrier`.
* Composite chains: `compositeStep`, `compositeStepDomain`, `compositeChain`, `compositePoint`,
  `compositeMidpoint`, `norm_compositeChain_sub_le`, `dist_compositeStep_and_point_le`,
  `dist_compositeStep_and_midpoint_le`.

## Source correspondence

* Carrier assignment (`\eqref{lh}`): `IsCarrierAssignment`, `IsLonelyWeakWave`,
  `IsLightPassenger`, `IsHeavyPassenger`, `IsBalancedComposite`, `IsUnbalancedComposite`,
  `exists_base_or_lonelyWeakWave`, `light_or_heavy_of_passenger`.
* Composite chain & midpoint (`\eqref{comp}`, `\eqref{oluk}`, `\eqref{midp}`): `compositeStep`,
  `compositeChain`, `compositePoint`, `compositeMidpoint`, `norm_compositeChain_sub_le`,
  `dist_compositeStep_and_point_le`, `dist_compositeStep_and_midpoint_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set MeasureTheory
open scoped InnerProductSpace

/-! ### 1. Carrier Assignment and Passenger Classification -/

section CarrierAssignment

/-- Admissible carrier assignment $j \mapsto b_j$ for emerging wave strengths $\zeta$ at base
threshold $\varepsilon_p$: every wave is no stronger than its carrier, every carrier carries itself,
every wave with $|\zeta_j| \ge \varepsilon_p$ is a base wave carrying itself, and no waves cross. -/
def IsCarrierAssignment {m : ℕ} (εp : ℝ) (ζ : Fin m → ℝ) (carrier : Fin m → Fin m) : Prop :=
  (∀ j : Fin m, |ζ j| ≤ |ζ (carrier j)|) ∧
  (∀ j : Fin m, carrier (carrier j) = carrier j) ∧
  (∀ j : Fin m, εp ≤ |ζ j| → carrier j = j) ∧
  (∀ j j' : Fin m, carrier j < j' → j' ≤ j → |ζ j'| < εp ∧ carrier j' = carrier j) ∧
  (∀ j j' : Fin m, j ≤ j' → j' < carrier j → |ζ j'| < εp ∧ carrier j' = carrier j)

theorem isCarrierAssignment_iff {m : ℕ} (εp : ℝ) (ζ : Fin m → ℝ) (carrier : Fin m → Fin m) :
    IsCarrierAssignment εp ζ carrier ↔
      (∀ j : Fin m, |ζ j| ≤ |ζ (carrier j)|) ∧ (∀ j : Fin m, carrier (carrier j) = carrier j) ∧
      (∀ j : Fin m, εp ≤ |ζ j| → carrier j = j) ∧
      (∀ j j' : Fin m, carrier j < j' → j' ≤ j → |ζ j'| < εp ∧ carrier j' = carrier j) ∧
      (∀ j j' : Fin m, j ≤ j' → j' < carrier j → |ζ j'| < εp ∧ carrier j' = carrier j) :=
  Iff.rfl

/-- Lonely weak wave: all emerging waves satisfy $|\zeta_j| < \varepsilon_p$, and every wave shares
a common carrier $b$ of maximal strength. -/
def IsLonelyWeakWave {m : ℕ} (εp : ℝ) (ζ : Fin m → ℝ) (carrier : Fin m → Fin m) : Prop :=
  (∀ j : Fin m, |ζ j| < εp) ∧ ∃ b : Fin m, ∀ j : Fin m, carrier j = b ∧ |ζ j| ≤ |ζ b|

theorem isLonelyWeakWave_iff {m : ℕ} (εp : ℝ) (ζ : Fin m → ℝ) (carrier : Fin m → Fin m) :
    IsLonelyWeakWave εp ζ carrier ↔ (∀ j : Fin m, |ζ j| < εp) ∧
      ∃ b : Fin m, ∀ j : Fin m, carrier j = b ∧ |ζ j| ≤ |ζ b| := Iff.rfl

/-- Light passenger: $\gamma_j$ is carried by another wave with $|\zeta_j| \le Q |\zeta_{b_j}|$. -/
def IsLightPassenger {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ) (carrier : Fin m → Fin m)
    (j : Fin m) : Prop := carrier j ≠ j ∧ |ζ j| ≤ Q * |ζ (carrier j)|

theorem isLightPassenger_iff {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ) (carrier : Fin m → Fin m)
    (j : Fin m) :
    IsLightPassenger Q ζ carrier j ↔ carrier j ≠ j ∧ |ζ j| ≤ Q * |ζ (carrier j)| := Iff.rfl

/-- Heavy passenger: $\gamma_j$ is carried by another wave with
$Q |\zeta_{b_j}| < |\zeta_j| \le |\zeta_{b_j}|$. -/
def IsHeavyPassenger {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ) (carrier : Fin m → Fin m)
    (j : Fin m) : Prop := carrier j ≠ j ∧ Q * |ζ (carrier j)| < |ζ j| ∧ |ζ j| ≤ |ζ (carrier j)|

theorem isHeavyPassenger_iff {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ) (carrier : Fin m → Fin m)
    (j : Fin m) : IsHeavyPassenger Q ζ carrier j ↔
      carrier j ≠ j ∧ Q * |ζ (carrier j)| < |ζ j| ∧ |ζ j| ≤ |ζ (carrier j)| := Iff.rfl

/-- Balanced composite wave centered at carrier $b$: $b$ carries at least one heavy passenger. -/
def IsBalancedComposite {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ) (carrier : Fin m → Fin m)
    (b : Fin m) : Prop :=
  carrier b = b ∧ ∃ j : Fin m, carrier j = b ∧ IsHeavyPassenger Q ζ carrier j

theorem isBalancedComposite_iff {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ) (carrier : Fin m → Fin m)
    (b : Fin m) : IsBalancedComposite Q ζ carrier b ↔
      carrier b = b ∧ ∃ j : Fin m, carrier j = b ∧ IsHeavyPassenger Q ζ carrier j := Iff.rfl

/-- Unbalanced composite wave centered at carrier $b$: every passenger of $b$ is light. -/
def IsUnbalancedComposite {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ) (carrier : Fin m → Fin m)
    (b : Fin m) : Prop :=
  carrier b = b ∧ ∀ j : Fin m, carrier j = b → j ≠ b → IsLightPassenger Q ζ carrier j

theorem isUnbalancedComposite_iff {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ) (carrier : Fin m → Fin m)
    (b : Fin m) : IsUnbalancedComposite Q ζ carrier b ↔
      carrier b = b ∧ ∀ j : Fin m, carrier j = b → j ≠ b → IsLightPassenger Q ζ carrier j :=
  Iff.rfl

/-- Any wave with strength $|\zeta_j| \ge \varepsilon_p$ is a base wave carrying itself. -/
theorem carrier_of_base {m : ℕ} {εp : ℝ} {ζ : Fin m → ℝ} {carrier : Fin m → Fin m}
    (hca : IsCarrierAssignment εp ζ carrier) {j : Fin m} (hj : εp ≤ |ζ j|) : carrier j = j :=
  hca.2.2.1 j hj

/-- Every passenger has strength strictly below $\varepsilon_p$. -/
theorem abs_lt_of_carrier_ne {m : ℕ} {εp : ℝ} {ζ : Fin m → ℝ} {carrier : Fin m → Fin m}
    (hca : IsCarrierAssignment εp ζ carrier) {j : Fin m} (hp : carrier j ≠ j) : |ζ j| < εp :=
  lt_of_not_ge fun h ↦ hp (carrier_of_base hca h)

/-- Because waves do not cross, the fiber of waves assigned to a given carrier $b$ forms an
order-connected block in $\mathrm{Fin}\,m$. -/
theorem carrier_preimage_ordConnected {m : ℕ} {εp : ℝ} {ζ : Fin m → ℝ} {carrier : Fin m → Fin m}
    (hca : IsCarrierAssignment εp ζ carrier) (b : Fin m) :
    {j : Fin m | carrier j = b}.OrdConnected := by
  refine ⟨fun j₁ hj₁ j₂ hj₂ j' hj' ↦ ?_⟩
  rcases lt_trichotomy j' b with hlt | rfl | hgt
  · exact (hca.2.2.2.2 j₁ j' hj'.1 (hj₁ ▸ hlt)).2.trans hj₁
  · exact hj₁ ▸ hca.2.1 j₁
  · exact (hca.2.2.2.1 j₂ j' (hj₂ ▸ hgt) hj'.2).2.trans hj₂

/-- Every passenger is either light or heavy with respect to any ratio threshold $Q$. -/
theorem light_or_heavy_of_passenger {m : ℕ} {εp Q : ℝ} {ζ : Fin m → ℝ}
    {carrier : Fin m → Fin m} (hca : IsCarrierAssignment εp ζ carrier) {j : Fin m}
    (hp : carrier j ≠ j) : IsLightPassenger Q ζ carrier j ∨ IsHeavyPassenger Q ζ carrier j := by
  rcases le_or_gt |ζ j| (Q * |ζ (carrier j)|) with h | h
  exacts [Or.inl ⟨hp, h⟩, Or.inr ⟨hp, h, hca.1 j⟩]

/-- No passenger can be simultaneously light and heavy. -/
theorem not_isLightPassenger_and_isHeavyPassenger {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ)
    (carrier : Fin m → Fin m) (j : Fin m) :
    ¬(IsLightPassenger Q ζ carrier j ∧ IsHeavyPassenger Q ζ carrier j) := fun ⟨hl, hh⟩ ↦
  not_le_of_gt hh.2.1 hl.2

/-- Every carrier is either balanced or unbalanced, and not both. -/
theorem balanced_or_unbalanced_of_carrier {m : ℕ} {εp Q : ℝ} {ζ : Fin m → ℝ}
    {carrier : Fin m → Fin m} (hca : IsCarrierAssignment εp ζ carrier) {b : Fin m}
    (hb : carrier b = b) :
    (IsBalancedComposite Q ζ carrier b ∨ IsUnbalancedComposite Q ζ carrier b) ∧
      ¬(IsBalancedComposite Q ζ carrier b ∧ IsUnbalancedComposite Q ζ carrier b) := by
  refine ⟨?_, fun ⟨⟨_, j, hjb, hh⟩, ⟨_, hu⟩⟩ ↦ not_isLightPassenger_and_isHeavyPassenger Q ζ
    carrier j ⟨hu j hjb (by rintro rfl; exact hh.1 hb), hh⟩⟩
  by_cases h : ∃ j : Fin m, carrier j = b ∧ IsHeavyPassenger Q ζ carrier j
  · exact Or.inl ⟨hb, h⟩
  · refine Or.inr ⟨hb, fun j hjb hne ↦ ?_⟩
    rcases light_or_heavy_of_passenger hca (by rw [hjb]; exact hne.symm) with hl | hh
    exacts [hl, absurd ⟨j, hjb, hh⟩ h]

/-- Existence of a valid non-crossing carrier assignment whenever $m > 0$, yielding either at
least one base wave ($|\zeta_b| \ge \varepsilon_p$) or a lonely weak wave carrying all components on
a strongest emerging wave. -/
theorem exists_base_or_lonelyWeakWave {m : ℕ} (hm : 0 < m) (εp : ℝ) (ζ : Fin m → ℝ) :
    ∃ carrier : Fin m → Fin m, IsCarrierAssignment εp ζ carrier ∧
      ((∃ b : Fin m, εp ≤ |ζ b| ∧ carrier b = b) ∨ IsLonelyWeakWave εp ζ carrier) := by
  classical
  by_cases hbase : ∃ i : Fin m, εp ≤ |ζ i|
  · rcases hbase with ⟨b₀, hb₀⟩
    let B : Finset (Fin m) := Finset.univ.filter fun i ↦ εp ≤ |ζ i|
    let BL (j : Fin m) : Finset (Fin m) := B.filter (· < j)
    let BR (j : Fin m) : Finset (Fin m) := B.filter (j < ·)
    let pick (L R : Finset (Fin m)) : Fin m :=
      if hL : L.Nonempty then if hR : R.Nonempty then
        if |ζ (R.min' hR)| ≤ |ζ (L.max' hL)| then L.max' hL else R.min' hR else L.max' hL
      else if hR : R.Nonempty then R.min' hR else b₀
    let assign (j : Fin m) : Fin m := if εp ≤ |ζ j| then j else pick (BL j) (BR j)
    have hmem_BL {j i} : i ∈ BL j ↔ εp ≤ |ζ i| ∧ i < j := by simp [BL, B]
    have hmem_BR {j i} : i ∈ BR j ↔ εp ≤ |ζ i| ∧ j < i := by simp [BR, B]
    have hbase_a : ∀ j, εp ≤ |ζ (assign j)| := fun j ↦ by
      by_cases hj : εp ≤ |ζ j|; · simp [assign, hj]
      dsimp only [assign]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      dsimp only [pick]; split_ifs with hL hR _ hR'
      exacts [(hmem_BL.mp (Finset.max'_mem _ hL)).1, (hmem_BR.mp (Finset.min'_mem _ hR)).1,
        (hmem_BL.mp (Finset.max'_mem _ hL)).1, (hmem_BR.mp (Finset.min'_mem _ hR')).1, hb₀]
    have h_of_base : ∀ j, εp ≤ |ζ j| → assign j = j := fun j hj ↦ by simp [assign, hj]
    have h_abs : ∀ j, |ζ j| ≤ |ζ (assign j)| := fun j ↦ by
      by_cases hj : εp ≤ |ζ j|; · rw [h_of_base j hj]
      exact (lt_of_not_ge hj).le.trans (hbase_a j)
    have hpick_mem {j} (hjw : ¬εp ≤ |ζ j|) :
        (∃ hL : (BL j).Nonempty, pick (BL j) (BR j) = (BL j).max' hL) ∨
        (∃ hR : (BR j).Nonempty, pick (BL j) (BR j) = (BR j).min' hR) := by
      dsimp only [pick]; split
      · split
        · split <;> [exact .inl ⟨‹_›, rfl⟩; exact .inr ⟨‹_›, rfl⟩]
        · exact .inl ⟨‹_›, rfl⟩
      · split
        · exact .inr ⟨‹_›, rfl⟩
        · rcases lt_or_gt_of_ne (fun (h : b₀ = j) ↦ hjw (h ▸ hb₀)) with h1 | h1
          · exact False.elim (‹¬(BL j).Nonempty› ⟨b₀, hmem_BL.mpr ⟨hb₀, h1⟩⟩)
          · exact False.elim (‹¬(BR j).Nonempty› ⟨b₀, hmem_BR.mpr ⟨hb₀, h1⟩⟩)
    have hstep {j j' : Fin m} (hjw : ¬εp ≤ |ζ j|)
        (hnoB : ∀ i, εp ≤ |ζ i| → (i < j' ↔ i < j) ∧ (j' < i ↔ j < i)) :
        |ζ j'| < εp ∧ assign j' = assign j := by
      have hj'w : |ζ j'| < εp := lt_of_not_ge fun hge ↦ by
        rcases lt_trichotomy j' j with hlt' | rfl | hgt'
        exacts [absurd ((hnoB j' hge).1.mpr hlt') (lt_irrefl _), hjw hge,
          absurd ((hnoB j' hge).2.mpr hgt') (lt_irrefl _)]
      have hBL : BL j' = BL j :=
        Finset.ext fun i ↦ by simp only [hmem_BL]; exact and_congr_right fun hi ↦ (hnoB i hi).1
      have hBR : BR j' = BR j :=
        Finset.ext fun i ↦ by simp only [hmem_BR]; exact and_congr_right fun hi ↦ (hnoB i hi).2
      refine ⟨hj'w, ?_⟩; dsimp only [assign]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hj'w),
        ite_eq_right_iff.mpr fun h ↦ absurd h hjw, hBL, hBR]
    have h_left : ∀ j j', assign j < j' → j' ≤ j → |ζ j'| < εp ∧ assign j' = assign j := by
      intro j j' hlt hle
      have hjw : ¬εp ≤ |ζ j| := fun h ↦ not_lt_of_ge hle (h_of_base j h ▸ hlt)
      have hpk0 : assign j = pick (BL j) (BR j) := ite_eq_right_iff.mpr fun h ↦ absurd h hjw
      rcases hpick_mem hjw with ⟨hL, hpk⟩ | ⟨hR, hpk⟩
      · refine hstep hjw fun i hi ↦ ?_
        have hnot : ¬(assign j < i ∧ i ≤ j) := fun ⟨h1, h2⟩ ↦ by
          rcases eq_or_lt_of_le h2 with rfl | hlt'; · exact hjw hi
          exact not_lt_of_ge (hpk0.trans hpk ▸ Finset.le_max' _ i (hmem_BL.mpr ⟨hi, hlt'⟩)) h1
        rcases (le_or_gt i (assign j)).imp (fun h1 ↦ lt_of_le_of_lt h1 hlt)
            (fun h1 ↦ lt_of_not_ge fun h2 ↦ hnot ⟨h1, h2⟩) with h1 | h1 <;>
          exact ⟨⟨fun _ ↦ by omega, fun _ ↦ by omega⟩, ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩⟩
      · exact absurd (lt_trans (hlt.trans_le hle)
          (hpk0.trans hpk ▸ (hmem_BR.mp (Finset.min'_mem _ hR)).2)) (lt_irrefl _)
    have h_right : ∀ j j', j ≤ j' → j' < assign j → |ζ j'| < εp ∧ assign j' = assign j := by
      intro j j' hle hlt
      have hjw : ¬εp ≤ |ζ j| := fun h ↦ not_lt_of_ge hle (h_of_base j h ▸ hlt)
      have hpk0 : assign j = pick (BL j) (BR j) := ite_eq_right_iff.mpr fun h ↦ absurd h hjw
      rcases hpick_mem hjw with ⟨hL, hpk⟩ | ⟨hR, hpk⟩
      · exact absurd (lt_trans (hpk0.trans hpk ▸ (hmem_BL.mp (Finset.max'_mem _ hL)).2)
          (hle.trans_lt hlt)) (lt_irrefl _)
      · refine hstep hjw fun i hi ↦ ?_
        have hnot : ¬(j ≤ i ∧ i < assign j) := fun ⟨h1, h2⟩ ↦ by
          rcases eq_or_lt_of_le h1 with rfl | hlt'; · exact hjw hi
          exact not_lt_of_ge (hpk0.trans hpk ▸ Finset.min'_le _ i (hmem_BR.mpr ⟨hi, hlt'⟩)) h2
        rcases (le_or_gt (assign j) i).symm.imp (fun h1 ↦ lt_of_not_ge fun h2 ↦ hnot ⟨h2, h1⟩)
            (fun h1 ↦ lt_of_lt_of_le hlt h1) with h1 | h1 <;>
          exact ⟨⟨fun _ ↦ by omega, fun _ ↦ by omega⟩, ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩⟩
    exact ⟨assign, ⟨h_abs, fun j ↦ h_of_base _ (hbase_a j), h_of_base, h_left, h_right⟩,
      Or.inl ⟨b₀, hb₀, h_of_base b₀ hb₀⟩⟩
  · have hlt : ∀ i : Fin m, |ζ i| < εp := fun i ↦ lt_of_not_ge fun hi ↦ hbase ⟨i, hi⟩
    obtain ⟨b, _, hb⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun i ↦ |ζ i|) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    exact ⟨fun _ ↦ b, ⟨fun j ↦ hb j (Finset.mem_univ j), fun _ ↦ rfl,
      fun j hj ↦ absurd hj (not_le_of_gt (hlt j)), fun _ j' _ _ ↦ ⟨hlt j', rfl⟩,
      fun _ j' _ _ ↦ ⟨hlt j', rfl⟩⟩, Or.inr ⟨hlt, b, fun j ↦ ⟨rfl, hb j (Finset.mem_univ j)⟩⟩⟩

end CarrierAssignment

/-! ### 2. Composite Wave Chain and Reference Midpoint -/

section CompositeChain

variable {N : ℕ} {L : ConservationLaw N}

/-- Single step along either the simple wave curve $W_k$ or elementary wave curve $E_k$. -/
noncomputable def compositeStep (W : WaveCurveFamily L) (isSimple : Bool) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) : EuclideanSpace ℝ (Fin N) :=
  if isSimple then W.simpleCurve k u ζ else W.elemCurve k u ζ

theorem compositeStep_def (W : WaveCurveFamily L) (isSimple : Bool) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) : compositeStep W isSimple k u ζ =
      if isSimple then W.simpleCurve k u ζ else W.elemCurve k u ζ := by rfl

@[simp] theorem compositeStep_true (W : WaveCurveFamily L) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) : compositeStep W true k u ζ =
      W.simpleCurve k u ζ := by simp [compositeStep]

@[simp] theorem compositeStep_false (W : WaveCurveFamily L) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) : compositeStep W false k u ζ =
      W.elemCurve k u ζ := by simp [compositeStep]

/-- Parameter domain for a single composite wave step. -/
def compositeStepDomain (W : WaveCurveFamily L) (isSimple : Bool) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) : Set ℝ :=
  if isSimple then W.simpleDomain k u else W.elemDomain k u

theorem compositeStepDomain_def (W : WaveCurveFamily L) (isSimple : Bool) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) : compositeStepDomain W isSimple k u =
      if isSimple then W.simpleDomain k u else W.elemDomain k u := by rfl

@[simp] theorem compositeStepDomain_true (W : WaveCurveFamily L) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) : compositeStepDomain W true k u =
      W.simpleDomain k u := by simp [compositeStepDomain]

@[simp] theorem compositeStepDomain_false (W : WaveCurveFamily L) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) : compositeStepDomain W false k u =
      W.elemDomain k u := by simp [compositeStepDomain]

theorem zero_mem_compositeStepDomain (W : WaveCurveFamily L) (isSimple : Bool) (k : Fin N)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) :
    (0 : ℝ) ∈ compositeStepDomain W isSimple k u := by
  cases isSimple <;> simp [W.zero_mem_elemDomain, W.zero_mem_simpleDomain, hu]

@[simp] theorem compositeStep_zero (W : WaveCurveFamily L) (isSimple : Bool) (k : Fin N)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) : compositeStep W isSimple k u 0 = u := by
  cases isSimple <;> simp [W.elemCurve_zero, W.simpleCurve_zero, hu]

theorem compositeStep_mem_domain (W : WaveCurveFamily L) (isSimple : Bool) (k : Fin N)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) {ζ : ℝ}
    (hζ : ζ ∈ compositeStepDomain W isSimple k u) :
    compositeStep W isSimple k u ζ ∈ L.domain := by
  cases isSimple
  exacts [W.elemCurve_mem_domain k u hu ζ (by simpa using hζ),
    W.simpleCurve_mem_domain k u hu ζ (by simpa using hζ)]

private noncomputable def compositeChainAux (W : WaveCurveFamily L) {m : ℕ}
    (isSimple : Fin m → Bool) (fam : Fin m → Fin N) (u₀ : EuclideanSpace ℝ (Fin N))
    (ζ : Fin m → ℝ) : ∀ n : ℕ, n ≤ m → EuclideanSpace ℝ (Fin N)
  | 0, _ => u₀
  | n + 1, hn => compositeStep W (isSimple ⟨n, hn⟩) (fam ⟨n, hn⟩)
      (compositeChainAux W isSimple fam u₀ ζ n (Nat.le_of_succ_le hn)) (ζ ⟨n, hn⟩)

/-- Inductive sequence $u_0, u_1, \dots, u_m$ of intermediate states across a composite wave
joining $u_0$ to $u_m$ through consecutive wave steps. -/
noncomputable def compositeChain (W : WaveCurveFamily L) {m : ℕ} (isSimple : Fin m → Bool)
    (fam : Fin m → Fin N) (u₀ : EuclideanSpace ℝ (Fin N)) (ζ : Fin m → ℝ)
    (i : Fin (m + 1)) : EuclideanSpace ℝ (Fin N) :=
  compositeChainAux W isSimple fam u₀ ζ i.val (Nat.le_of_lt_succ i.isLt)

@[simp] theorem compositeChain_zero (W : WaveCurveFamily L) {m : ℕ} (isSimple : Fin m → Bool)
    (fam : Fin m → Fin N) (u₀ : EuclideanSpace ℝ (Fin N)) (ζ : Fin m → ℝ) :
    compositeChain W isSimple fam u₀ ζ 0 = u₀ := by rw [compositeChain]; rfl

@[simp] theorem compositeChain_succ (W : WaveCurveFamily L) {m : ℕ} (isSimple : Fin m → Bool)
    (fam : Fin m → Fin N) (u₀ : EuclideanSpace ℝ (Fin N)) (ζ : Fin m → ℝ) (j : Fin m) :
    compositeChain W isSimple fam u₀ ζ j.succ = compositeStep W (isSimple j) (fam j)
      (compositeChain W isSimple fam u₀ ζ j.castSucc) (ζ j) := by
  rw [compositeChain, compositeChain]; rfl

theorem compositeChain_mem_domain (W : WaveCurveFamily L) {m : ℕ} (isSimple : Fin m → Bool)
    (fam : Fin m → Fin N) {u₀ : EuclideanSpace ℝ (Fin N)} (hu₀ : u₀ ∈ L.domain) {ζ : Fin m → ℝ}
    (hζ : ∀ j : Fin m, ζ j ∈ compositeStepDomain W (isSimple j) (fam j)
      (compositeChain W isSimple fam u₀ ζ j.castSucc))
    (i : Fin (m + 1)) : compositeChain W isSimple fam u₀ ζ i ∈ L.domain :=
  Fin.induction hu₀ (fun j ih ↦ by
    rw [compositeChain_succ]; exact compositeStep_mem_domain W (isSimple j) (fam j) ih (hζ j)) i

private lemma fin_sub_eq_sum_lt {E : Type*} [AddCommGroup E] {m : ℕ} (f : Fin (m + 1) → E)
    (i : Fin (m + 1)) :
    f i - f 0 = ∑ j : Fin m, if j.val < i.val then f j.succ - f j.castSucc else 0 := by
  refine Fin.induction (by simp) (fun j₀ ih ↦ ?_) i
  have hsub : (∑ j : Fin m, if j.val < j₀.succ.val then f j.succ - f j.castSucc else 0) -
      (∑ j : Fin m, if j.val < j₀.castSucc.val then f j.succ - f j.castSucc else 0) =
      f j₀.succ - f j₀.castSucc := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hne; have hne' : j.val ≠ j₀.val := fun h ↦ hne (Fin.ext h)
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_iff_lt_or_eq, hne',
        or_false, sub_self]
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  rw [eq_add_of_sub_eq hsub, ← ih]; exact (sub_add_sub_cancel _ _ _).symm

theorem compositeChain_last_eq_add_sum (W : WaveCurveFamily L) {m : ℕ} (isSimple : Fin m → Bool)
    (fam : Fin m → Fin N) (u₀ : EuclideanSpace ℝ (Fin N)) (ζ : Fin m → ℝ) :
    compositeChain W isSimple fam u₀ ζ (Fin.last m) = u₀ + ∑ j : Fin m,
      (compositeChain W isSimple fam u₀ ζ j.succ -
        compositeChain W isSimple fam u₀ ζ j.castSucc) := by
  have h := fin_sub_eq_sum_lt (compositeChain W isSimple fam u₀ ζ) (Fin.last m)
  simp only [Fin.val_last, Fin.isLt, ↓reduceIte, compositeChain_zero] at h
  rw [← h, add_sub_cancel]

/-- Generalized $\theta$-interpolated reference point inside the cube spanned by a composite wave
($\theta_j \in [0, 1]$). -/
noncomputable def compositePoint (W : WaveCurveFamily L) {m : ℕ} (isSimple : Fin m → Bool)
    (fam : Fin m → Fin N) (u₀ : EuclideanSpace ℝ (Fin N)) (θ ζ : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  compositeChain W isSimple fam u₀ (fun j ↦ θ j * ζ j) (Fin.last m)

theorem compositePoint_def (W : WaveCurveFamily L) {m : ℕ} (isSimple : Fin m → Bool)
    (fam : Fin m → Fin N) (u₀ : EuclideanSpace ℝ (Fin N)) (θ ζ : Fin m → ℝ) :
    compositePoint W isSimple fam u₀ θ ζ =
      compositeChain W isSimple fam u₀ (fun j ↦ θ j * ζ j) (Fin.last m) := by rfl

/-- Midpoint of the composite-wave cube ($\theta_j = 1/2$ for all components). -/
noncomputable def compositeMidpoint (W : WaveCurveFamily L) {m : ℕ} (isSimple : Fin m → Bool)
    (fam : Fin m → Fin N) (u₀ : EuclideanSpace ℝ (Fin N)) (ζ : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  compositeChain W isSimple fam u₀ (fun j ↦ (2⁻¹ : ℝ) * ζ j) (Fin.last m)

theorem compositeMidpoint_def (W : WaveCurveFamily L) {m : ℕ} (isSimple : Fin m → Bool)
    (fam : Fin m → Fin N) (u₀ : EuclideanSpace ℝ (Fin N)) (ζ : Fin m → ℝ) :
    compositeMidpoint W isSimple fam u₀ ζ =
      compositeChain W isSimple fam u₀ (fun j ↦ (2⁻¹ : ℝ) * ζ j) (Fin.last m) := by rfl

theorem compositeMidpoint_eq_compositePoint (W : WaveCurveFamily L) {m : ℕ}
    (isSimple : Fin m → Bool) (fam : Fin m → Fin N) (u₀ : EuclideanSpace ℝ (Fin N))
    (ζ : Fin m → ℝ) : compositeMidpoint W isSimple fam u₀ ζ =
      compositePoint W isSimple fam u₀ (fun _ ↦ (2⁻¹ : ℝ)) ζ := by rfl

theorem compositePoint_mem_domain (W : WaveCurveFamily L) {m : ℕ} (isSimple : Fin m → Bool)
    (fam : Fin m → Fin N) {u₀ : EuclideanSpace ℝ (Fin N)} (hu₀ : u₀ ∈ L.domain)
    {θ ζ : Fin m → ℝ}
    (hθζ : ∀ j : Fin m, θ j * ζ j ∈ compositeStepDomain W (isSimple j) (fam j)
      (compositeChain W isSimple fam u₀ (fun i ↦ θ i * ζ i) j.castSucc)) :
    compositePoint W isSimple fam u₀ θ ζ ∈ L.domain :=
  compositeChain_mem_domain W isSimple fam hu₀ hθζ (Fin.last m)

theorem compositeMidpoint_mem_domain (W : WaveCurveFamily L) {m : ℕ} (isSimple : Fin m → Bool)
    (fam : Fin m → Fin N) {u₀ : EuclideanSpace ℝ (Fin N)} (hu₀ : u₀ ∈ L.domain) {ζ : Fin m → ℝ}
    (hζ : ∀ j : Fin m, (2⁻¹ : ℝ) * ζ j ∈ compositeStepDomain W (isSimple j) (fam j)
      (compositeChain W isSimple fam u₀ (fun i ↦ (2⁻¹ : ℝ) * ζ i) j.castSucc)) :
    compositeMidpoint W isSimple fam u₀ ζ ∈ L.domain :=
  compositePoint_mem_domain W isSimple fam hu₀ hζ

end CompositeChain


section CompositeChainBounds

variable {N : ℕ}

theorem sum_abs_le_sqrt_mul_norm {m : ℕ} (ζ : Fin m → ℝ) :
    ∑ j : Fin m, |ζ j| ≤ Real.sqrt m * Real.sqrt (∑ j : Fin m, (ζ j) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |ζ j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  simpa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg m)] using Real.sqrt_le_sqrt hcs

theorem abs_le_sqrt_sum_sq {m : ℕ} (ζ : Fin m → ℝ) (j : Fin m) :
    |ζ j| ≤ Real.sqrt (∑ i : Fin m, (ζ i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm.trans_le
  (Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ζ i)) (Finset.mem_univ j)))

private lemma norm_sub_le_of_hasDerivAt_uIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g g' : ℝ → E} {a b C : ℝ} (hd : ∀ τ ∈ uIcc a b, HasDerivAt g (g' τ) τ)
    (hc : ContinuousOn g' (uIcc a b)) (hb : ∀ τ ∈ uIcc a b, ‖g' τ‖ ≤ C) :
    ‖g b - g a‖ ≤ C * |b - a| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ hb τ (uIoc_subset_uIcc hτ)

theorem simpleCurve_uIcc_zero_mem_of_midpoint {L : ConservationLaw N}
    (W : WaveCurveFamily L) {k : Fin N} {u : EuclideanSpace ℝ (Fin N)} {ξ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc (-ξ / 2) (ξ / 2), W.simpleCurve k u (ξ / 2 + τ) ∈ S)
    {τ : ℝ} (hτ : τ ∈ uIcc 0 ξ) : W.simpleCurve k u τ ∈ S := by
  have hτ' : τ - ξ / 2 ∈ uIcc (-ξ / 2) (ξ / 2) := by
    rcases mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [exact mem_uIcc.mpr (.inl ⟨by linarith, by linarith⟩);
       exact mem_uIcc.mpr (.inr ⟨by linarith, by linarith⟩)]
  simpa [add_sub_cancel] using hS (τ - ξ / 2) hτ'

private lemma norm_simpleCurve_sub_le {L : ConservationLaw N} (W : WaveCurveFamily L) {k : Fin N}
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) {ξ : ℝ} (hξ : ξ ∈ W.simpleDomain k u)
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc (-ξ / 2) (ξ / 2), W.simpleCurve k u (ξ / 2 + τ) ∈ S)
    {Mr : ℝ} (hMr : ∀ v ∈ S, ‖L.eigenvec k v‖ ≤ Mr) : ‖W.simpleCurve k u ξ - u‖ ≤ Mr * |ξ| := by
  rw [W.simpleCurve_eq_add_integral k hu hξ, add_sub_cancel_left]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦
    hMr _ (simpleCurve_uIcc_zero_mem_of_midpoint W hS (uIoc_subset_uIcc hτ))).trans_eq
    (by rw [sub_zero])

theorem norm_simpleCurve_sub_mid_le {L : ConservationLaw N} (W : WaveCurveFamily L)
    {k : Fin N} {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) {ξ : ℝ}
    (hξ : ξ ∈ W.simpleDomain k u) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc (-ξ / 2) (ξ / 2), W.simpleCurve k u (ξ / 2 + τ) ∈ S)
    {Mr : ℝ} (hMr0 : 0 ≤ Mr) (hMr : ∀ v ∈ S, ‖L.eigenvec k v‖ ≤ Mr)
    {τ : ℝ} (hτ : τ ∈ uIcc 0 ξ) :
    ‖W.simpleCurve k u τ - W.simpleCurve k u (ξ / 2)‖ ≤ Mr * (|ξ| / 2) := by
  have hsub0 := W.uIcc_zero_subset_simpleDomain hu hξ
  have hmid : ξ / 2 ∈ uIcc 0 ξ := mem_uIcc.mpr (by
    rcases le_total 0 ξ with h | h <;> [left; right] <;> exact ⟨by linarith, by linarith⟩)
  have hsubτ : uIcc (ξ / 2) τ ⊆ uIcc 0 ξ := ordConnected_uIcc.uIcc_subset hmid hτ
  have hd : ∀ s ∈ uIcc (ξ / 2) τ, HasDerivAt (W.simpleCurve k u)
      (L.eigenvec k (W.simpleCurve k u s)) s :=
    fun s hs ↦ W.hasDerivAt_simpleCurve k u hu s (hsub0 (hsubτ hs))
  have hc : ContinuousOn (fun s ↦ L.eigenvec k (W.simpleCurve k u s)) (uIcc (ξ / 2) τ) :=
    (L.contDiffOn_eigenvec k).continuousOn.comp
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      fun s hs ↦ W.simpleCurve_mem_domain k u hu s (hsub0 (hsubτ hs))
  have hlen : |τ - ξ / 2| ≤ |ξ| / 2 := abs_le.mpr (by
    rcases mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [rw [abs_of_nonneg (h1.trans h2)]; rw [abs_of_nonpos (h1.trans h2)]] <;>
      exact ⟨by linarith, by linarith⟩)
  exact (norm_sub_le_of_hasDerivAt_uIcc hd hc fun s hs ↦
    hMr _ (simpleCurve_uIcc_zero_mem_of_midpoint W hS (hsubτ hs))).trans
    (mul_le_mul_of_nonneg_left hlen hMr0)

theorem norm_compositeStep_sub_le {L : ConservationLaw N} (W : WaveCurveFamily L)
    (isSimple : Bool) {k : Fin N} {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) {ξ : ℝ}
    (hξ : ξ ∈ W.simpleDomain k u) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc (-ξ / 2) (ξ / 2), W.simpleCurve k u (ξ / 2 + τ) ∈ S)
    {Mr CE : ℝ} (hCE0 : 0 ≤ CE) (hMr : ∀ v ∈ S, ‖L.eigenvec k v‖ ≤ Mr)
    (hEW : isSimple = false → ‖W.elemCurve k u ξ - W.simpleCurve k u ξ‖ ≤ CE * |ξ| ^ 3) :
    ‖compositeStep W isSimple k u ξ - u‖ ≤ (Mr + CE * |ξ| ^ 2) * |ξ| := by
  have hW := norm_simpleCurve_sub_le W hu hξ hS hMr
  cases isSimple
  · simp only [compositeStep_false]; rw [← sub_add_sub_cancel _ (W.simpleCurve k u ξ) _]
    exact ((norm_add_le _ _).trans (add_le_add (hEW rfl) hW)).trans_eq (by ring)
  · simp only [compositeStep_true]
    exact hW.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hCE0 (sq_nonneg _))) (abs_nonneg _))

/-- Step-wise displacement bound along `compositeChain` relative to the initial state $u_0$. -/
theorem norm_compositeChain_sub_le {L : ConservationLaw N} (W : WaveCurveFamily L) {m : ℕ}
    (isSimple : Fin m → Bool) (fam : Fin m → Fin N) {u₀ : EuclideanSpace ℝ (Fin N)}
    (hu₀ : u₀ ∈ L.domain) {ξ : Fin m → ℝ}
    (hξ_dom : ∀ j : Fin m, ξ j ∈ compositeStepDomain W (isSimple j) (fam j)
      (compositeChain W isSimple fam u₀ ξ j.castSucc))
    (hξ_simple : ∀ j : Fin m, ξ j ∈ W.simpleDomain (fam j)
      (compositeChain W isSimple fam u₀ ξ j.castSucc))
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ j : Fin m, ∀ τ ∈ uIcc (-ξ j / 2) (ξ j / 2),
      W.simpleCurve (fam j) (compositeChain W isSimple fam u₀ ξ j.castSucc) (ξ j / 2 + τ) ∈ S)
    {Mr CE : ℝ} (hMr0 : 0 ≤ Mr) (hCE0 : 0 ≤ CE) (hMr : ∀ k, ∀ v ∈ S, ‖L.eigenvec k v‖ ≤ Mr)
    (hEW : ∀ j : Fin m, isSimple j = false →
      ‖W.elemCurve (fam j) (compositeChain W isSimple fam u₀ ξ j.castSucc) (ξ j) -
        W.simpleCurve (fam j) (compositeChain W isSimple fam u₀ ξ j.castSucc) (ξ j)‖ ≤
        CE * |ξ j| ^ 3)
    (i : Fin (m + 1)) :
    ‖compositeChain W isSimple fam u₀ ξ i - u₀‖ ≤
      (Mr + CE * (Real.sqrt (∑ j : Fin m, (ξ j) ^ 2)) ^ 2) * Real.sqrt m *
        Real.sqrt (∑ j : Fin m, (ξ j) ^ 2) := by
  let uChain := compositeChain W isSimple fam u₀ ξ; let ξNorm := Real.sqrt (∑ j : Fin m, (ξ j) ^ 2)
  have hstep : ∀ j : Fin m, ‖uChain j.succ - uChain j.castSucc‖ ≤ (Mr + CE * ξNorm ^ 2) * |ξ j| :=
    fun j ↦ by
    have h1 := norm_compositeStep_sub_le W (isSimple j)
      (compositeChain_mem_domain W isSimple fam hu₀ hξ_dom j.castSucc) (hξ_simple j) (hS j) hCE0
      (hMr (fam j)) (hEW j)
    have hsq := pow_le_pow_left₀ (abs_nonneg (ξ j)) (abs_le_sqrt_sum_sq ξ j) 2
    dsimp only [uChain]; rw [compositeChain_succ]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hCE0)) (abs_nonneg _))
  have h0 : uChain i - u₀ = ∑ j : Fin m,
      if j.val < i.val then uChain j.succ - uChain j.castSucc else 0 := by
    simpa [uChain, compositeChain_zero] using fin_sub_eq_sum_lt uChain i
  calc ‖uChain i - u₀‖
      ≤ ∑ j : Fin m, ‖if j.val < i.val then uChain j.succ - uChain j.castSucc else 0‖ := by
        rw [h0]; exact norm_sum_le _ _
    _ ≤ ∑ j : Fin m, (Mr + CE * ξNorm ^ 2) * |ξ j| := Finset.sum_le_sum fun j _ ↦ by
        split_ifs
        · exact hstep j
        · rw [norm_zero]; positivity
    _ = (Mr + CE * ξNorm ^ 2) * ∑ j : Fin m, |ξ j| := (Finset.mul_sum _ _ _).symm
    _ ≤ (Mr + CE * ξNorm ^ 2) * Real.sqrt m * ξNorm :=
        (mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_norm ξ) (by positivity)).trans_eq (by ring)

/-- Distance from any individual step midpoint $W_{k_j}(u_{j-1}, \zeta_j/2)$ to a $\theta$-point
$\bar{u} \in \mathrm{cube}$ ($\theta_j \in [0, 1]$) is $O(\zeta)$. -/
theorem dist_compositeStep_and_point_le {L : ConservationLaw N} (W : WaveCurveFamily L) {m : ℕ}
    (isSimple : Fin m → Bool) (fam : Fin m → Fin N) {u₀ : EuclideanSpace ℝ (Fin N)}
    (hu₀ : u₀ ∈ L.domain) {θ ζ : Fin m → ℝ} (hθ : ∀ j : Fin m, θ j ∈ Icc 0 1)
    (hζ_dom : ∀ j : Fin m, ζ j ∈ compositeStepDomain W (isSimple j) (fam j)
      (compositeChain W isSimple fam u₀ ζ j.castSucc))
    (hζ_simple : ∀ j : Fin m, ζ j ∈ W.simpleDomain (fam j)
      (compositeChain W isSimple fam u₀ ζ j.castSucc))
    (hθ_dom : ∀ j : Fin m, θ j * ζ j ∈ compositeStepDomain W (isSimple j) (fam j)
      (compositeChain W isSimple fam u₀ (fun i ↦ θ i * ζ i) j.castSucc))
    (hθ_simple : ∀ j : Fin m, θ j * ζ j ∈ W.simpleDomain (fam j)
      (compositeChain W isSimple fam u₀ (fun i ↦ θ i * ζ i) j.castSucc))
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ j : Fin m, ∀ τ ∈ uIcc (-ζ j / 2) (ζ j / 2),
      W.simpleCurve (fam j) (compositeChain W isSimple fam u₀ ζ j.castSucc) (ζ j / 2 + τ) ∈ S)
    (hSθ : ∀ j : Fin m, ∀ τ ∈ uIcc (-(θ j * ζ j) / 2) (θ j * ζ j / 2),
      W.simpleCurve (fam j) (compositeChain W isSimple fam u₀ (fun i ↦ θ i * ζ i) j.castSucc)
        (θ j * ζ j / 2 + τ) ∈ S)
    {Mr CE : ℝ} (hMr0 : 0 ≤ Mr) (hCE0 : 0 ≤ CE) (hMr : ∀ k, ∀ v ∈ S, ‖L.eigenvec k v‖ ≤ Mr)
    (hEW : ∀ j : Fin m, isSimple j = false →
      ‖W.elemCurve (fam j) (compositeChain W isSimple fam u₀ ζ j.castSucc) (ζ j) -
        W.simpleCurve (fam j) (compositeChain W isSimple fam u₀ ζ j.castSucc) (ζ j)‖ ≤
        CE * |ζ j| ^ 3)
    (hEWθ : ∀ j : Fin m, isSimple j = false →
      ‖W.elemCurve (fam j) (compositeChain W isSimple fam u₀ (fun i ↦ θ i * ζ i) j.castSucc)
          (θ j * ζ j) -
        W.simpleCurve (fam j) (compositeChain W isSimple fam u₀ (fun i ↦ θ i * ζ i) j.castSucc)
          (θ j * ζ j)‖ ≤ CE * |θ j * ζ j| ^ 3)
    (j : Fin m) :
    let uChain := compositeChain W isSimple fam u₀ ζ
    let uBar := compositePoint W isSimple fam u₀ θ ζ
    let ζNorm := Real.sqrt (∑ i : Fin m, (ζ i) ^ 2)
    ‖W.simpleCurve (fam j) (uChain j.castSucc) (ζ j / 2) - uBar‖ ≤
      (Mr / 2 + 2 * (Mr + CE * ζNorm ^ 2) * Real.sqrt m) * ζNorm := by
  intro uChain uBar ζNorm
  have huj := compositeChain_mem_domain W isSimple fam hu₀ hζ_dom j.castSucc
  have hmid : ‖W.simpleCurve (fam j) (uChain j.castSucc) (ζ j / 2) - uChain j.castSucc‖ ≤
      (Mr / 2) * ζNorm := by
    have h1 := norm_simpleCurve_sub_mid_le W huj (hζ_simple j) (hS j) hMr0 (hMr (fam j))
      left_mem_uIcc
    rw [W.simpleCurve_zero _ _ huj, norm_sub_rev] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (abs_le_sqrt_sum_sq ζ j) (by positivity)).trans_eq'
      (by ring))
  have hleft := norm_compositeChain_sub_le W isSimple fam hu₀ hζ_dom hζ_simple hS hMr0 hCE0 hMr
    hEW j.castSucc
  have hθ_norm : Real.sqrt (∑ i : Fin m, (θ i * ζ i) ^ 2) ≤ ζNorm :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [(hθ i).1, (hθ i).2]))
  have hθ_pt : ‖uBar - u₀‖ ≤ (Mr + CE * ζNorm ^ 2) * Real.sqrt m * ζNorm :=
    (norm_compositeChain_sub_le W isSimple fam hu₀ hθ_dom hθ_simple hSθ hMr0 hCE0 hMr hEWθ
      (Fin.last m)).trans (mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hθ_norm 2) hCE0))
      (Real.sqrt_nonneg m)) hθ_norm (Real.sqrt_nonneg _) (by positivity))
  calc ‖W.simpleCurve (fam j) (uChain j.castSucc) (ζ j / 2) - uBar‖
      ≤ ‖W.simpleCurve (fam j) (uChain j.castSucc) (ζ j / 2) - uChain j.castSucc‖ +
          (‖uChain j.castSucc - u₀‖ + ‖uBar - u₀‖) := by
        rw [← sub_add_sub_cancel _ (uChain j.castSucc) _]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [← sub_add_sub_cancel (uChain j.castSucc) u₀ uBar]
        exact (norm_add_le _ _).trans (by rw [norm_sub_rev u₀ uBar])
    _ ≤ (Mr / 2 + 2 * (Mr + CE * ζNorm ^ 2) * Real.sqrt m) * ζNorm :=
        (add_le_add hmid (add_le_add hleft hθ_pt)).trans_eq (by ring)

/-- Specialization of `dist_compositeStep_and_point_le` to `compositeMidpoint`
($\theta \equiv 1/2$). -/
theorem dist_compositeStep_and_midpoint_le {L : ConservationLaw N} (W : WaveCurveFamily L) {m : ℕ}
    (isSimple : Fin m → Bool) (fam : Fin m → Fin N) {u₀ : EuclideanSpace ℝ (Fin N)}
    (hu₀ : u₀ ∈ L.domain) {ζ : Fin m → ℝ}
    (hζ_dom : ∀ j : Fin m, ζ j ∈ compositeStepDomain W (isSimple j) (fam j)
      (compositeChain W isSimple fam u₀ ζ j.castSucc))
    (hζ_simple : ∀ j : Fin m, ζ j ∈ W.simpleDomain (fam j)
      (compositeChain W isSimple fam u₀ ζ j.castSucc))
    (h2_dom : ∀ j : Fin m, (2⁻¹ : ℝ) * ζ j ∈ compositeStepDomain W (isSimple j) (fam j)
      (compositeChain W isSimple fam u₀ (fun i ↦ (2⁻¹ : ℝ) * ζ i) j.castSucc))
    (h2_simple : ∀ j : Fin m, (2⁻¹ : ℝ) * ζ j ∈ W.simpleDomain (fam j)
      (compositeChain W isSimple fam u₀ (fun i ↦ (2⁻¹ : ℝ) * ζ i) j.castSucc))
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ j : Fin m, ∀ τ ∈ uIcc (-ζ j / 2) (ζ j / 2),
      W.simpleCurve (fam j) (compositeChain W isSimple fam u₀ ζ j.castSucc) (ζ j / 2 + τ) ∈ S)
    (hS2 : ∀ j : Fin m, ∀ τ ∈ uIcc (-((2⁻¹ : ℝ) * ζ j) / 2) ((2⁻¹ : ℝ) * ζ j / 2),
      W.simpleCurve (fam j)
        (compositeChain W isSimple fam u₀ (fun i ↦ (2⁻¹ : ℝ) * ζ i) j.castSucc)
        ((2⁻¹ : ℝ) * ζ j / 2 + τ) ∈ S)
    {Mr CE : ℝ} (hMr0 : 0 ≤ Mr) (hCE0 : 0 ≤ CE) (hMr : ∀ k, ∀ v ∈ S, ‖L.eigenvec k v‖ ≤ Mr)
    (hEW : ∀ j : Fin m, isSimple j = false →
      ‖W.elemCurve (fam j) (compositeChain W isSimple fam u₀ ζ j.castSucc) (ζ j) -
        W.simpleCurve (fam j) (compositeChain W isSimple fam u₀ ζ j.castSucc) (ζ j)‖ ≤
        CE * |ζ j| ^ 3)
    (hEW2 : ∀ j : Fin m, isSimple j = false →
      ‖W.elemCurve (fam j)
          (compositeChain W isSimple fam u₀ (fun i ↦ (2⁻¹ : ℝ) * ζ i) j.castSucc)
          ((2⁻¹ : ℝ) * ζ j) -
        W.simpleCurve (fam j)
          (compositeChain W isSimple fam u₀ (fun i ↦ (2⁻¹ : ℝ) * ζ i) j.castSucc)
          ((2⁻¹ : ℝ) * ζ j)‖ ≤ CE * |(2⁻¹ : ℝ) * ζ j| ^ 3)
    (j : Fin m) :
    let uChain := compositeChain W isSimple fam u₀ ζ
    let uMid := compositeMidpoint W isSimple fam u₀ ζ
    let ζNorm := Real.sqrt (∑ i : Fin m, (ζ i) ^ 2)
    ‖W.simpleCurve (fam j) (uChain j.castSucc) (ζ j / 2) - uMid‖ ≤
      (Mr / 2 + 2 * (Mr + CE * ζNorm ^ 2) * Real.sqrt m) * ζNorm :=
  dist_compositeStep_and_point_le W isSimple fam hu₀ (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    hζ_dom hζ_simple h2_dom h2_simple hS hS2 hMr0 hCE0 hMr hEW hEW2 j

end CompositeChainBounds

end Papers.arxiv_2411_09086
