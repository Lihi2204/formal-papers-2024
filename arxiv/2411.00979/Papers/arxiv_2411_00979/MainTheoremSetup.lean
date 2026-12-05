module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v1, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.GapAnalysis

import PaperLib.Optimization.FirstOrder.BregmanMartingale
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2411_00979.ConvergenceCaseOne

/-!
# Main Theorem Setup: Supremum Gap, Finite Histories, and Ghost Sequence (`arXiv:2411.00979`)

Shared setup for Theorem 1 Case 2 and random-index output bounds: `supGmviGap` and its upper
semicontinuity and compact attainment, finite two-stage history padding (`HistType`, `histMid`,
`padFin`, `padX`, `padFhat`, `padFtEntry`) and integrability/measurability lemmas, existence of
the adapted Bregman ghost mirror sequence (`exists_remGhostSeq`, `exists_remGhost_minOn_of_closed`),
and index-sum helper lemmas (`icc_one_succ`, `remA_pos_of_Icc`).

## Main declarations

- `supGmviGap`, `upperSemicontinuousOn_gmviGap`, `exists_isMaxOn_gmviGap`,
  `bddAbove_gmviGap_image`, `supGmviGap_nonneg`: supremum gap over `domG`, semicontinuity, and
  attainment on compact domains.
- `HistType`, `histMid`, `padFin`, `padX`, `padFhat`, `padFtEntry`, `remDet_padMid`,
  `integrable_comp_remX_prefix`, `integrable_comp_remAvgX`: finite-history factorization and
  Bochner integrability of stochastic iterates and ergodic averages.
- `exists_remGhostSeq`, `exists_remGhost_minOn_of_closed`: adapted ghost mirror sequence and
  minimum attainment on closed convex domains.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section SupremumGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Supremum of `gmviGap F g xBar` over `x ∈ domG`. -/
@[expose] noncomputable def supGmviGap (domG : Set E) (F : E → E) (g : E → ℝ) (xBar : E) : ℝ :=
  sSup ((gmviGap F g xBar) '' domG)

@[grind =] theorem supGmviGap_apply (domG : Set E) (F : E → E) (g : E → ℝ) (xBar : E) :
    supGmviGap domG F g xBar = sSup ((gmviGap F g xBar) '' domG) := rfl

theorem le_supGmviGap_of_mem {domG : Set E} {F : E → E} {g : E → ℝ} {xBar x : E}
    (hbdd : BddAbove ((gmviGap F g xBar) '' domG)) (hx : x ∈ domG) :
    gmviGap F g xBar x ≤ supGmviGap domG F g xBar := le_csSup hbdd ⟨x, hx, rfl⟩

theorem supGmviGap_le {domG : Set E} {F : E → E} {g : E → ℝ} {xBar : E} {b : ℝ}
    (hne : domG.Nonempty) (hb : ∀ x ∈ domG, gmviGap F g xBar x ≤ b) :
    supGmviGap domG F g xBar ≤ b :=
  csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hb x hx)

theorem upperSemicontinuousOn_gmviGap {domG : Set E} {F : E → E} {g : E → ℝ}
    (hF : ContinuousOn F domG) (hg : LowerSemicontinuousOn g domG) (xBar : E) :
    UpperSemicontinuousOn (gmviGap F g xBar) domG := by
  rw [show gmviGap F g xBar = fun x ↦ (⟪F x, xBar - x⟫_ℝ + g xBar) + -g x from
    funext fun x ↦ by simp [gmviGap_apply]; ring]
  exact ((hF.inner (continuous_const.sub continuous_id).continuousOn).add
    continuousOn_const).upperSemicontinuousOn.add
    (continuous_neg.comp_lowerSemicontinuousOn_antitone hg fun _ _ h ↦ neg_le_neg h)

theorem exists_isMaxOn_gmviGap {domG : Set E} {F : E → E} {g : E → ℝ} (hne : domG.Nonempty)
    (hcomp : IsCompact domG) (hF : ContinuousOn F domG) (hg : LowerSemicontinuousOn g domG)
    (xBar : E) : ∃ xStar ∈ domG, IsMaxOn (gmviGap F g xBar) domG xStar :=
  (upperSemicontinuousOn_gmviGap hF hg xBar).exists_isMaxOn hne hcomp

theorem bddAbove_gmviGap_image {domG : Set E} {F : E → E} {g : E → ℝ} (hcomp : IsCompact domG)
    (hF : ContinuousOn F domG) (hg : LowerSemicontinuousOn g domG) (xBar : E) :
    BddAbove ((gmviGap F g xBar) '' domG) :=
  (upperSemicontinuousOn_gmviGap hF hg xBar).bddAbove_of_isCompact hcomp

theorem supGmviGap_nonneg {domG : Set E} {F : E → E} {g : E → ℝ} (hcomp : IsCompact domG)
    (hF : ContinuousOn F domG) (hg : LowerSemicontinuousOn g domG) {xBar : E}
    (hxBar : xBar ∈ domG) : 0 ≤ supGmviGap domG F g xBar :=
  (show gmviGap F g xBar xBar = 0 by simp [gmviGap_apply]) ▸
    le_supGmviGap_of_mem (bddAbove_gmviGap_image hcomp hF hg xBar) hxBar

end SupremumGap

section FiniteHistoryAndMirrorHelpers

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite two-stage index-history space of length `k + 1` over `Fin m`. -/
abbrev HistType (m k : ℕ) := (Fin (k + 1) → Fin m) × (Fin (k + 1) → Fin m)

/-- Finite history projection of `(J, J')` up to step `k`. -/
@[expose] def histMid {m : ℕ} [NeZero m] (k : ℕ) (J J' : ℕ → Ω → Fin m) (ω : Ω) :
    HistType m k := (fun i ↦ J i.1 ω, fun i ↦ if i.1 < k then J' i.1 ω else 0)

/-- Pad a finite index vector of length `k + 1` with `0` beyond `k`. -/
@[expose] def padFin {m : ℕ} [NeZero m] (k : ℕ) (v : Fin (k + 1) → Fin m) (i : ℕ) : Fin m :=
  if h : i < k + 1 then v ⟨i, h⟩ else 0

/-- Deterministic iterate sequence evaluated on padded finite history `u`. -/
noncomputable abbrev padX {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (k : ℕ) (u : HistType m k) :=
  remXDet domG Fcomp g ψ x₀ p a (padFin k u.1) (padFin k u.2)

/-- Deterministic variance-reduced gradient estimator evaluated on padded finite history `u`. -/
noncomputable abbrev padFhat {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (k : ℕ) (u : HistType m k) :=
  remFhatDet domG Fcomp g ψ x₀ p a (padFin k u.1) (padFin k u.2)

/-- Deterministic table entry `remFtildeEntryDet` evaluated on padded finite history `u`. -/
noncomputable abbrev padFtEntry {m : ℕ} [NeZero m] (domG : Set E)
    (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (k : ℕ)
    (u : HistType m k) :=
  remFtildeEntryDet domG Fcomp g ψ x₀ p a (padFin k u.1) (padFin k u.2)

private lemma remDet_agree {m : ℕ} {domG : Set E} {Fcomp : Fin m → E → E} {g ψ : E → ℝ} {x₀ : E}
    {p : Fin m → ℝ} {a : ℕ → ℝ} {j₁ j'₁ j₂ j'₂ : ℕ → Fin m} (n : ℕ) :
    ((∀ i, 1 ≤ i → i ≤ n → j₁ i = j₂ i) → (∀ i, 1 ≤ i → i < n → j'₁ i = j'₂ i) →
      remXDet domG Fcomp g ψ x₀ p a j₁ j'₁ n = remXDet domG Fcomp g ψ x₀ p a j₂ j'₂ n ∧
      remFhatDet domG Fcomp g ψ x₀ p a j₁ j'₁ n = remFhatDet domG Fcomp g ψ x₀ p a j₂ j'₂ n ∧
      remZDet domG Fcomp g ψ x₀ p a j₁ j'₁ n = remZDet domG Fcomp g ψ x₀ p a j₂ j'₂ n) ∧
    ((∀ i, 1 ≤ i → i ≤ n → j₁ i = j₂ i) → (∀ i, 1 ≤ i → i ≤ n → j'₁ i = j'₂ i) →
      ∀ j, remFtildeEntryDet domG Fcomp g ψ x₀ p a j₁ j'₁ n j = remFtildeEntryDet domG Fcomp g ψ
        x₀ p a j₂ j'₂ n j ∧ remFtildeEntryDet domG Fcomp g ψ x₀ p a j₁ j'₁ (n - 1) j =
        remFtildeEntryDet domG Fcomp g ψ x₀ p a j₂ j'₂ (n - 1) j) := by
  induction n with | zero => exact ⟨fun _ _ ↦ by simp, fun _ _ j ↦ by simp⟩ | succ n ih =>
    have hs : (∀ i, 1 ≤ i → i ≤ n + 1 → j₁ i = j₂ i) → (∀ i, 1 ≤ i → i < n + 1 → j'₁ i = j'₂ i)
        → remXDet domG Fcomp g ψ x₀ p a j₁ j'₁ (n + 1) = remXDet domG Fcomp g ψ x₀ p a j₂ j'₂
          (n + 1) ∧ remFhatDet domG Fcomp g ψ x₀ p a j₁ j'₁ (n + 1) = remFhatDet domG Fcomp g ψ x₀
          p a j₂ j'₂ (n + 1) ∧ remZDet domG Fcomp g ψ x₀ p a j₁ j'₁ (n + 1) = remZDet domG Fcomp
          g ψ x₀ p a j₂ j'₂ (n + 1) := fun hj hj' ↦ by
      have hx := ih.1 (fun i h1 h2 ↦ hj i h1 (by omega)) (fun i h1 h2 ↦ hj' i h1 (by omega))
      have ht := ih.2 (fun i h1 h2 ↦ hj i h1 (by omega)) (fun i h1 h2 ↦ hj' i h1 (by omega))
      have hf : remFhatDet domG Fcomp g ψ x₀ p a j₁ j'₁ (n + 1) = remFhatDet domG Fcomp g ψ x₀ p a
          j₂ j'₂ (n + 1) := by simp only [remFhatDet_succ, remFtildeDet_apply, hj (n + 1)
          (by omega) le_rfl, hx.1, (ht _).2, Finset.sum_congr rfl fun j _ ↦ (ht j).1]
      have hz : remZDet domG Fcomp g ψ x₀ p a j₁ j'₁ (n + 1) =
          remZDet domG Fcomp g ψ x₀ p a j₂ j'₂ (n + 1) := by simp only [remZDet_succ, hx.2.2, hf]
      exact ⟨by simp only [remXDet_succ, hz], hf, hz⟩
    exact ⟨hs, fun hj hj' j ↦
      let ht := ih.2 (fun i h1 h2 ↦ hj i h1 (by omega)) (fun i h1 h2 ↦ hj' i h1 (by omega))
      ⟨by simp only [remFtildeEntryDet_succ, hj' (n + 1) (by omega) le_rfl,
        (hs hj fun i h1 h2 ↦ hj' i h1 (by omega)).1, (ht j).1],
        by simpa only [Nat.add_sub_cancel] using (ht j).1⟩⟩

lemma remDet_padMid {m : ℕ} [NeZero m] {domG : Set E} {Fcomp : Fin m → E → E}
    {g ψ : E → ℝ} {x₀ : E} {p : Fin m → ℝ} {a : ℕ → ℝ} {J J' : ℕ → Ω → Fin m} {l : ℕ}
    (k : ℕ) (ω : Ω) : (l ≤ k → remX domG Fcomp g ψ x₀ p a J J' l ω = padX domG Fcomp g ψ x₀ p a
      k (histMid k J J' ω) l ∧ remFhat domG Fcomp g ψ x₀ p a J J' l ω = padFhat domG Fcomp g ψ x₀
      p a k (histMid k J J' ω) l) ∧ (l < k → (∀ j, remFtildeEntry domG Fcomp g ψ x₀ p a J J' l j
      ω = padFtEntry domG Fcomp g ψ x₀ p a k (histMid k J J' ω) l j) ∧ remFtilde domG Fcomp g ψ
      x₀ p a J J' l ω = ∑ j : Fin m, padFtEntry domG Fcomp g ψ x₀ p a k (histMid k J J' ω) l j)
    := by
  have h := remDet_agree (domG := domG) (Fcomp := Fcomp) (g := g) (ψ := ψ) (x₀ := x₀) (p := p)
    (a := a) (j₁ := fun r ↦ J r ω) (j'₁ := fun r ↦ J' r ω)
    (j₂ := padFin k (histMid k J J' ω).1) (j'₂ := padFin k (histMid k J J' ω).2) l
  have hj (i) (hi : i ≤ k) : J i ω = padFin k (histMid k J J' ω).1 i := by
    simp [padFin, histMid, show i < k + 1 by omega]
  have hj' (i) (hi : i < k) : J' i ω = padFin k (histMid k J J' ω).2 i := by
    simp [padFin, histMid, show i < k + 1 by omega, hi]
  refine ⟨fun hlk ↦ ?_, fun hlk ↦ ?_⟩
  · have h1 := h.1 (fun i _ hi ↦ hj i (hi.trans hlk)) (fun i _ hi ↦ hj' i (hi.trans_le hlk))
    exact ⟨remX_apply (domG := domG) .. ▸ h1.1, remFhat_apply (domG := domG) .. ▸ h1.2.1⟩
  · have h2 (j) : remFtildeEntry domG Fcomp g ψ x₀ p a J J' l j ω = padFtEntry domG Fcomp g ψ x₀ p
        a k (histMid k J J' ω) l j := remFtildeEntry_apply (domG := domG) .. ▸ (h.2 (fun i _ hi ↦
        hj i (hi.trans hlk.le)) (fun i _ hi ↦ hj' i (hi.trans_lt hlk)) j).1
    refine ⟨h2, ?_⟩; rw [remFtilde_apply, remFtildeDet_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← remFtildeEntry_apply, h2 j]

lemma remMartingaleInc_factor {m : ℕ} [NeZero m] (domG : Set E) (F : E → E)
    (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) {i : ℕ} (hi : 1 ≤ i) : ∃ f : HistType m i → E, ∀ ω,
      remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω = f (histMid i J J' ω) := by
  rcases i with _ | n; · omega
  refine ⟨fun u ↦ a n • remCenteredSample F Fcomp p (padX domG Fcomp g ψ x₀ p a (n + 1) u n)
    (fun j ↦ padFtEntry domG Fcomp g ψ x₀ p a (n + 1) u (n - 1) j)
    (u.1 ⟨n + 1, Nat.lt_succ_self _⟩), fun ω ↦ ?_⟩
  rw [remMartingaleInc_apply, ite_eq_right (fun h ↦ absurd h (by omega)), Nat.add_sub_cancel,
    show n + 1 - 2 = n - 1 by omega, ((remDet_padMid (n + 1) ω).1 (Nat.le_succ n)).1]
  congr 2; ext j; exact ((remDet_padMid (n + 1) ω).2 (by omega)).1 j

lemma preStep_factor {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m) (r : ℕ)
    {G : Type*} (h : E → (Fin m → E) → G) : ∃ f : HistType m r → G, ∀ ω,
      h (remX domG Fcomp g ψ x₀ p a J J' r ω) (fun j ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J'
        (r - 1) j ω) = f (histMid r J J' ω) := by
  rcases r with _ | s
  · exact ⟨fun _ ↦ h x₀ (fun j ↦ Fcomp j x₀), fun _ ↦ by simp [remX_apply, remFtildeEntry_apply]⟩
  refine ⟨fun u ↦ h (padX domG Fcomp g ψ x₀ p a (s + 1) u (s + 1))
    (fun j ↦ padFtEntry domG Fcomp g ψ x₀ p a (s + 1) u s j), fun ω ↦ ?_⟩
  rw [Nat.add_sub_cancel, ((remDet_padMid (s + 1) ω).1 le_rfl).1]; congr 2; ext j
  exact ((remDet_padMid (s + 1) ω).2 (Nat.lt_succ_self s)).1 j

lemma remX_mem_domG {domG : Set E} {m : ℕ} (Fcomp : Fin m → E → E) {g ψ : E → ℝ}
    {x₀ : E} (hx₀ : x₀ ∈ domG) (p : Fin m → ℝ) {a : ℕ → ℝ} (ha_nn : ∀ l, 0 ≤ a l)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    (J J' : ℕ → Ω → Fin m) (l : ℕ) (ω : Ω) : remX domG Fcomp g ψ x₀ p a J J' l ω ∈ domG :=
  remX_apply (domG := domG) .. ▸ (remXDet_mem_and_isMinOn (Fcomp := Fcomp) (p := p) hx₀
    (fun r ↦ J r ω) (fun r ↦ J' r ω) hex ha_nn l).1

section

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
  {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')

omit [NeZero m] in lemma sum_law_eq_one [IsProbabilityMeasure μ] {J : Ω → Fin m}
    (hJ_m : Measurable J) {w : Fin m → ℝ} (hJ_law : ∀ j, μ.real (J ⁻¹' {j}) = w j) :
    ∑ j : Fin m, w j = 1 := by
  have hd : Pairwise fun j₁ j₂ : Fin m ↦ Disjoint (J ⁻¹' {j₁}) (J ⁻¹' {j₂}) := fun _ _ h ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h ((Set.mem_singleton_iff.mp h1).symm.trans h2)
  have h1 : ∑ j : Fin m, μ.real (J ⁻¹' {j}) = μ.real (⋃ j : Fin m, J ⁻¹' {j}) := by
    rw [Measure.real, measure_iUnion hd fun j ↦ hJ_m (measurableSet_singleton j), tsum_fintype,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]; rfl
  rw [← Finset.sum_congr rfl fun j _ ↦ hJ_law j, h1,
    show (⋃ j : Fin m, J ⁻¹' {j}) = Set.univ by ext ω; simp]; simp [Measure.real]

include hs

omit [NeZero m] in lemma q_le_one (j : Fin m) : q j ≤ 1 := by
  have := hs.isProbabilityMeasure
  have hnn (j') : 0 ≤ q j' := by rw [← hs.law_J' 0 j']; exact ENNReal.toReal_nonneg
  linarith [sum_law_eq_one ((hs.measurable_J' 0).mono (ℱ.le 1) le_rfl) (hs.law_J' 0),
    Finset.single_le_sum (fun j' _ ↦ hnn j') (Finset.mem_univ j)]

private lemma measurable_histMid (k : ℕ) : Measurable[ℱp k] (histMid k J J') :=
  Measurable.prodMk ((@measurable_pi_iff _ _ _ (ℱp k) _ _).mpr fun i ↦ (hs.measurable_J i.1).mono
    (ℱp.mono (Nat.le_of_lt_succ i.2)) le_rfl) ((@measurable_pi_iff _ _ _ (ℱp k) _ _).mpr fun i ↦
    by split_ifs with h
       · exact ((hs.measurable_J' i.1).mono (ℱ.mono h) le_rfl).mono (hs.le_plus k) le_rfl
       · exact measurable_const)

lemma sm_histMid {G : Type*} [NormedAddCommGroup G] {k : ℕ} {g : Ω → G}
    (f : HistType m k → G) (h : ∀ ω, g ω = f (histMid k J J' ω)) : StronglyMeasurable[ℱp k] g :=
  (funext h) ▸ stronglyMeasurable_of_comp_finite (ℱp k) (measurable_histMid hs k) f

lemma int_of_histMid {G : Type*} [NormedAddCommGroup G] {k : ℕ} (g : Ω → G)
    (f : HistType m k → G) (h : ∀ ω, g ω = f (histMid k J J' ω)) : Integrable g μ :=
  have := hs.isProbabilityMeasure
  (funext h) ▸ integrable_of_comp_finite ((measurable_histMid hs k).mono (ℱp.le k) le_rfl) f

lemma int_inner_histMid {k : ℕ} (g x : Ω → E) (f : HistType m k → E)
    (h : ∀ ω, g ω = f (histMid k J J' ω)) (hx : Integrable x μ) :
    Integrable (fun ω ↦ ⟪g ω, x ω⟫_ℝ) μ := by
  classical
  have := hs.isProbabilityMeasure
  exact (hx.norm.const_mul (Finset.univ.sup' Finset.univ_nonempty (fun u ↦ ‖f u‖))).mono'
    (((sm_histMid hs f h).mono (ℱp.le k)).aestronglyMeasurable.inner hx.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, h ω]; exact
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun u ↦ ‖f u‖) (Finset.mem_univ _)) (norm_nonneg _)))

lemma int_pairX {G : Type*} [NormedAddCommGroup G] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ) (k i l : ℕ) (hi : i ≤ k) (hl : l ≤ k) (f : E → E → G) :
    Integrable (fun ω ↦ f (remX domG Fcomp g ψ x₀ p a J J' i ω)
      (remX domG Fcomp g ψ x₀ p a J J' l ω)) μ :=
  int_of_histMid hs _ (fun u ↦ f (padX domG Fcomp g ψ x₀ p a k u i)
    (padX domG Fcomp g ψ x₀ p a k u l)) fun ω ↦ by
    rw [((remDet_padMid k ω).1 hi).1, ((remDet_padMid k ω).1 hl).1]

lemma sm_preStep {G : Type*} [NormedAddCommGroup G] (domG : Set E)
    (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ) (r : ℕ) (h : E → (Fin m → E) → G) :
    StronglyMeasurable[ℱ (r + 1)] (fun ω ↦ h (remX domG Fcomp g ψ x₀ p a J J' r ω)
      (fun j ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (r - 1) j ω)) := (sm_histMid hs _
  (preStep_factor domG Fcomp g ψ x₀ p a J J' r h).choose_spec).mono (hs.plus_le r)

lemma int_preStep {G : Type*} [NormedAddCommGroup G] (domG : Set E)
    (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ) (r : ℕ) (h : E → (Fin m → E) → G) :
    Integrable (fun ω ↦ h (remX domG Fcomp g ψ x₀ p a J J' r ω)
      (fun j ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (r - 1) j ω)) μ :=
  int_of_histMid hs _ _ (preStep_factor domG Fcomp g ψ x₀ p a J J' r h).choose_spec

lemma int_remErr (domG : Set E) (F : E → E) (Fcomp : Fin m → E → E) (pNorm g ψ : E → ℝ)
    (γ : ℝ) (x₀ : E) (a : ℕ → ℝ) {x : Ω → E} (hx_int : Integrable x μ) (i : ℕ) :
    Integrable (fun ω ↦ remErr domG F Fcomp pNorm g ψ γ x₀ p a J J' x i ω) μ := by
  let pX := padX domG Fcomp g ψ x₀ p a i; let pFh := padFhat domG Fcomp g ψ x₀ p a i
  have hi (ω) := (remDet_padMid (domG := domG) (Fcomp := Fcomp) (g := g) (ψ := ψ) (x₀ := x₀)
    (p := p) (a := a) (J := J) (J' := J') (l := i) i ω).1 le_rfl
  have h1 := (int_of_histMid hs (k := i) (fun ω ↦ a i * ⟪F (remX domG Fcomp g ψ x₀ p a J J' i ω) -
    remFhat domG Fcomp g ψ x₀ p a J J' i ω, remX domG Fcomp g ψ x₀ p a J J' i ω⟫_ℝ)
    (fun u ↦ a i * ⟪F (pX u i) - pFh u i, pX u i⟫_ℝ) fun ω ↦ by rw [(hi ω).1, (hi ω).2]).sub
    ((int_inner_histMid hs (k := i) (fun ω ↦ F (remX domG Fcomp g ψ x₀ p a J J' i ω) -
      remFhat domG Fcomp g ψ x₀ p a J J' i ω) x (fun u ↦ F (pX u i) - pFh u i)
      (fun ω ↦ by rw [(hi ω).1, (hi ω).2]) hx_int).const_mul (a i))
  exact (h1.sub (int_pairX hs domG Fcomp g ψ x₀ a i i (i - 1) le_rfl (Nat.sub_le i 1) fun u v ↦
    ((remA a (i - 1) * γ + 1) / 2) * pNorm (u - v) ^ 2)).congr (Eventually.of_forall fun ω ↦ by
      simp only [Pi.sub_apply, inner_sub_right, remErr_apply, remErrDet_apply]; ring)

/-- Any function of `(remX ... i ω)_{i ≤ k}` and `remAvgX ... k ω` is Bochner integrable under
`IsRemSampling`. -/
theorem integrable_comp_remX_prefix (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E)
    (a : ℕ → ℝ) (k : ℕ) {G : Type*} [NormedAddCommGroup G] (h : (Fin (k + 1) → E) → E → G) :
    Integrable (fun ω ↦ h (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i.1 ω)
      (remAvgX domG Fcomp g ψ x₀ p a J J' k ω)) μ := by
  refine int_of_histMid hs (k := k) _ (fun u ↦ h (fun i ↦ padX domG Fcomp g ψ x₀ p a k u i.1)
    ((remA a k)⁻¹ • ∑ i ∈ Finset.Icc 1 k, a i • padX domG Fcomp g ψ x₀ p a k u i)) fun ω ↦ ?_
  have h1 : (fun i : Fin (k + 1) ↦ remX domG Fcomp g ψ x₀ p a J J' i.1 ω) =
      fun i ↦ padX domG Fcomp g ψ x₀ p a k (histMid k J J' ω) i.1 :=
    funext fun i ↦ ((remDet_padMid k ω).1 (Nat.le_of_lt_succ i.2)).1
  have h2 : remAvgX domG Fcomp g ψ x₀ p a J J' k ω = (remA a k)⁻¹ • ∑ i ∈ Finset.Icc 1 k,
      a i • padX domG Fcomp g ψ x₀ p a k (histMid k J J' ω) i := by
    rw [remAvgX_apply, remAvgXDet_apply]
    exact congrArg ((remA a k)⁻¹ • ·) (Finset.sum_congr rfl fun i hi ↦ by
      rw [← remX_apply, ((remDet_padMid k ω).1 (Finset.mem_Icc.mp hi).2).1])
  rw [h1, h2]

/-- Any function of `remAvgX ... k ω` is Bochner integrable under `IsRemSampling`. -/
theorem integrable_comp_remAvgX (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E)
    (a : ℕ → ℝ) (k : ℕ) {G : Type*} [NormedAddCommGroup G] (h : E → G) :
    Integrable (fun ω ↦ h (remAvgX domG Fcomp g ψ x₀ p a J J' k ω)) μ :=
  integrable_comp_remX_prefix hs domG Fcomp g ψ x₀ a k (fun _ y ↦ h y)

lemma exists_remGhostSeq {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E}
    {g ψ : E → ℝ} {x₀ : E} (hx₀ : x₀ ∈ domG) (hdiff_x₀ : DifferentiableAt ℝ ψ x₀)
    (hdiff_prox : ∀ y ∈ domG, DifferentiableAt ℝ ψ y → ∀ v : E, ∀ w ∈ domG,
      IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) domG w → DifferentiableAt ℝ ψ w)
    (hex_ghost : ∀ y ∈ domG, DifferentiableAt ℝ ψ y → ∀ v : E,
      ∃ u ∈ domG, IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) domG u)
    (a : ℕ → ℝ) (η : ℝ) : ∃ w : ℕ → Ω → E, (∀ ω, w 1 ω = x₀) ∧ (∀ k, StronglyMeasurable[ℱ k]
      (w k)) ∧ (∀ k, MemLp (w k) 2 μ) ∧ (∀ k ω, w k ω ∈ domG) ∧ (∀ k ω, DifferentiableAt ℝ ψ
      (w k ω)) ∧ (∀ k, 1 ≤ k → ∀ ω, IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ (-η •
      remMartingaleInc domG F Fcomp g ψ x₀ p a J J' k ω)) 1 (w k ω)) domG (w (k + 1) ω)) := by
  have := hs.isProbabilityMeasure
  let w : ℕ → Ω → E := fun k ω ↦ Optimization.bregmanMirrorSeq domG ψ η
    (fun i ↦ remMartingaleInc domG F Fcomp g ψ x₀ p a J J' (i + 1) ω) x₀ (k - 1)
  have hw (k ω) : w k ω ∈ domG ∧ DifferentiableAt ℝ ψ (w k ω) := by
    suffices ∀ u (n : ℕ), Optimization.bregmanMirrorSeq domG ψ η u x₀ n ∈ domG ∧
        DifferentiableAt ℝ ψ (Optimization.bregmanMirrorSeq domG ψ η u x₀ n) from this _ (k - 1)
    intro u n; induction n with | zero => simpa using ⟨hx₀, hdiff_x₀⟩ | succ n ih =>
      have hexn := hex_ghost _ ih.1 ih.2 (-η • u n)
      exact ⟨Optimization.bregmanProx_mem_of_exists hexn,
        hdiff_prox _ ih.1 ih.2 (-η • u n) _ (Optimization.bregmanProx_mem_of_exists hexn)
          (Optimization.isMinOn_bregmanProx_of_exists hexn)⟩
  have hwf (n : ℕ) : ∃ f : HistType m n → E, ∀ ω, w (n + 1) ω = f (histMid n J J' ω) := by
    have hc {u₁ u₂ : ℕ → E} (r : ℕ) (h : ∀ i < r, u₁ i = u₂ i) : Optimization.bregmanMirrorSeq
        domG ψ η u₁ x₀ r = Optimization.bregmanMirrorSeq domG ψ η u₂ x₀ r := by induction r with
      | zero => rfl | succ r ih => simp only [Optimization.bregmanMirrorSeq_succ,
        h r (Nat.lt_succ_self r), ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]
    refine ⟨fun u ↦ Optimization.bregmanMirrorSeq domG ψ η (fun i ↦ if hi : i < n then
        a i • remCenteredSample F Fcomp p (padX domG Fcomp g ψ x₀ p a n u i)
          (fun j ↦ padFtEntry domG Fcomp g ψ x₀ p a n u (i - 1) j) (u.1 ⟨i + 1, by omega⟩)
      else 0) x₀ n, fun ω ↦ hc n fun i hi ↦ ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true hi), remMartingaleInc_apply, ite_eq_right (fun h ↦ absurd
      h (by omega)), Nat.add_sub_cancel, show i + 1 - 2 = i - 1 by omega,
      ((remDet_padMid n ω).1 hi.le).1]; congr 2; ext j
    exact ((remDet_padMid n ω).2 (by omega)).1 j
  refine ⟨w, fun _ ↦ rfl, ?_, ?_, fun k ω ↦ (hw k ω).1, fun k ω ↦ (hw k ω).2, fun k hk ω ↦ ?_⟩
  · rintro (_ | n); · exact stronglyMeasurable_const
    exact let ⟨f, hf⟩ := hwf n; (funext hf) ▸ stronglyMeasurable_of_comp_finite (ℱ (n + 1))
      ((measurable_histMid hs n).mono (hs.plus_le n) le_rfl) f
  · rintro (_ | n); · exact memLp_const x₀
    exact let ⟨f, hf⟩ := hwf n; (funext hf) ▸ memLp_of_comp_finite
      (((measurable_histMid hs n).mono (hs.plus_le n) le_rfl).mono (ℱ.le (n + 1)) le_rfl) f 2
  · rcases k with _ | n; · omega
    simpa only [w, Nat.add_sub_cancel, Optimization.bregmanMirrorSeq_succ] using
      Optimization.isMinOn_bregmanProx_of_exists (hex_ghost _ (hw (n + 1) ω).1 (hw (n + 1) ω).2 _)

end

end FiniteHistoryAndMirrorHelpers

section ClosedGhostProx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a nonempty closed convex domain `domG` in finite dimension, if `ψ` is continuous and
`1`-strongly convex wrt `pNorm`, then the unconstrained-linear Bregman ghost proximal objective
`Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y` attains a minimum on `domG`. -/
theorem exists_remGhost_minOn_of_closed [FiniteDimensional ℝ E] {domG : Set E}
    {pNorm qNorm ψ : E → ℝ} (hne : domG.Nonempty) (hclosed : IsClosed domG)
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    (hψ_cont : ContinuousOn ψ domG) (y v : E) :
    ∃ u ∈ domG, IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) domG u := by
  rw [show Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y = remProxObj (fun _ ↦ 0) ψ y v 0 from
    funext fun u ↦ by simp [Optimization.bregmanProxObj_def, remProxObj_apply]]
  exact exists_isMinOn_remProxObj_of_closed hne hclosed hd hψ_sc hψ_cont
    (convexOn_const 0 hψ_sc.1) lowerSemicontinuousOn_const le_rfl

end ClosedGhostProx

lemma icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

lemma remA_pos_of_Icc {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r) {K : ℕ} (hK : 1 ≤ K)
    (ha_pos : ∀ i ∈ Finset.Icc 1 K, 0 < a i) : 0 < remA a K :=
  (ha_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)).trans_le
    (by simpa [remA_succ, remA_zero] using remA_mono ha_nn hK)

end Papers.arxiv_2411_00979
