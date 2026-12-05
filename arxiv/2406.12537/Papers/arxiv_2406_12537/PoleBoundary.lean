module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.PoleContinuity
public import Mathlib.Analysis.Convex.Exposed

/-!
# Boundary Continuity and Extreme-Point Characterization of Pole Diameter

Formalizes Proposition 7 of Section 3 (*Dual approach to $\omega_K$*) of Mushkarov, Nikolov, and
Thomas (*Lipschitzness of the width and diameter functions of convex bodies in $\mathbb{R}^n$*,
`arXiv:2406.12537`):

* **Proposition 7** (`continuousAt_frontier_poleDiam_iff`, `extremePoint_of_frontier_poleDiam_eq`,
  `continuousAt_extremePoint_poleDiam`): $e_K$ is continuous at a boundary point
  $O \in \partial K$ if and only if there exists $O' \in \partial K$ with $e_K(O) = \|O - O'\|$,
  in which case $O'$ must be an extreme point of $K$; in particular, $e_K$ is continuous at every
  extreme point of $K$.

## Main declarations

* `Papers.arxiv_2406_12537.extremePoint_of_frontier_poleDiam_eq`
* `Papers.arxiv_2406_12537.continuousAt_frontier_poleDiam_iff`
* `Papers.arxiv_2406_12537.continuousAt_extremePoint_poleDiam`

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 3, lines 388–441):
  - Proposition 7 (lines 392–400): `extremePoint_of_frontier_poleDiam_eq`,
    `continuousAt_frontier_poleDiam_iff`, `continuousAt_extremePoint_poleDiam`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

/-! ### Private geometric helpers -/

private lemma combo_mem_interior_left_pb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {z w : E} (hz : z ∈ interior S) (hw : w ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • z + b • w ∈ interior S := by
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior z hz
  have hsub : Metric.ball (a • z + b • w) (a * r) ⊆ S := by
    intro y hy
    let z' : E := z + a⁻¹ • (y - (a • z + b • w))
    have hz'_mem : z' ∈ S := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul (a⁻¹ : ℝ),
        Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_lt_iff₀ ha, ← dist_eq_norm]
      exact Metric.mem_ball.mp hy))
    have hy_eq : y = a • z' + b • w := by
      dsimp only [z']
      rw [smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      abel
    rw [hy_eq]
    exact hS hz'_mem hw ha.le hb hab
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (mul_pos ha hr))

private lemma mem_segment_of_chord_through_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} {O x y : E} (hO : O ∈ K) (hx : x ∈ K) (hy : y ∈ K)
    (hxy : x ≠ y) {t : ℝ} (ht : O = (1 - t) • x + t • y) (hlen : ‖x - y‖ = poleDiam K O) :
    t ∈ Set.Icc (0 : ℝ) 1 := by
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hle := le_poleDiam_of_mem K (O := O) hO hy (t := (0 : ℝ)) (by simp)
    have hgt : ‖x - y‖ < ‖O - y‖ := by
      rw [show O - y = (1 - t) • (x - y) by rw [ht]; module,
        norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    linarith
  · by_contra hgt
    push Not at hgt
    have hle := le_poleDiam_of_mem K (O := O) hO hx (t := (0 : ℝ)) (by simp)
    have hgt' : ‖x - y‖ < ‖O - x‖ := by
      rw [show O - x = (-t) • (x - y) by rw [ht]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      nlinarith
    linarith

private lemma chord_le_max_dist_of_not_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} {P A B : E} (hP : P ∉ (K : Set E)) (hA : A ∈ K) (hB : B ∈ K)
    {t : ℝ} (ht : P = (1 - t) • A + t • B) :
    ‖A - B‖ ≤ max ‖P - A‖ ‖P - B‖ := by
  have ht_not : t ∉ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨h0, h1⟩
    exact hP (ht ▸ K.convex hA hB (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 t))
  rcases lt_or_ge t 0 with hlt | hge
  · have hPB : P - B = (1 - t) • (A - B) := by rw [ht]; module
    have hle : ‖A - B‖ ≤ ‖P - B‖ := by
      rw [hPB, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (A - B)]
    exact hle.trans (le_max_right _ _)
  · have hgt : 1 < t := lt_of_not_ge fun hle ↦ ht_not ⟨hge, hle⟩
    have hPA : P - A = t • (B - A) := by rw [ht]; module
    have hle : ‖A - B‖ ≤ ‖P - A‖ := by
      rw [norm_sub_rev, hPA, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (B - A)]
    exact hle.trans (le_max_left _ _)

/-! ### Proposition 7: Continuity at boundary points and extreme points -/

section Proposition7

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Proposition 7 (second assertion)**: if $O \in \partial K$ and $O' \in K$ satisfies
$e_K(O) = \|O - O'\|$, then $O'$ is an extreme point of $K$. -/
theorem extremePoint_of_frontier_poleDiam_eq {K : ConvexBody E} {O : E}
    (hO : O ∈ frontier (K : Set E)) {O' : E} (hO' : O' ∈ K)
    (heq : poleDiam K O = ‖O - O'‖) :
    O' ∈ (K : Set E).extremePoints ℝ := by
  have hO_mem : O ∈ (K : Set E) := K.isClosed.closure_eq ▸ hO.1
  rw [mem_extremePoints_iff_forall_segment]
  refine ⟨hO', fun x hx y hy hmem ↦ ?_⟩
  rcases hmem with ⟨a, b, ha, hb, hab, hcomb⟩
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_add] at hab
    subst hab
    simp only [zero_smul, one_smul, zero_add] at hcomb
    exact Or.inr hcomb
  · by_cases hb0 : b = 0
    · subst hb0
      simp only [add_zero] at hab
      subst hab
      simp only [zero_smul, one_smul, add_zero] at hcomb
      exact Or.inl hcomb
    · rcases eq_or_ne x y with rfl | hxy
      · rw [← add_smul, hab, one_smul] at hcomb
        exact Or.inl hcomb
      · exfalso
        have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hbx : O' + b • (x - y) = x := by
          calc O' + b • (x - y) = (a • x + b • y) + b • (x - y) := by rw [hcomb]
            _ = (a + b) • x := by module
            _ = x := by rw [hab, one_smul]
        have hay : O' + (-a) • (x - y) = y := by
          calc O' + (-a) • (x - y) = (a • x + b • y) + (-a) • (x - y) := by rw [hcomb]
            _ = (a + b) • y := by module
            _ = y := by rw [hab, one_smul]
        have hfx : ‖x - O‖ ^ 2 ≤ ‖O' - O‖ ^ 2 := by
          have h1 : ‖x - O‖ ≤ poleDiam K O := by
            rw [norm_sub_rev]
            exact le_poleDiam_of_mem K hO_mem hx (t := (0 : ℝ)) (by simp)
          rw [norm_sub_rev O' O, ← heq]
          nlinarith [norm_nonneg (x - O), poleDiam_nonneg K O]
        have hfy : ‖y - O‖ ^ 2 ≤ ‖O' - O‖ ^ 2 := by
          have h1 : ‖y - O‖ ≤ poleDiam K O := by
            rw [norm_sub_rev]
            exact le_poleDiam_of_mem K hO_mem hy (t := (0 : ℝ)) (by simp)
          rw [norm_sub_rev O' O, ← heq]
          nlinarith [norm_nonneg (y - O), poleDiam_nonneg K O]
        have hexp_x : ‖x - O‖ ^ 2 =
            ‖O' - O‖ ^ 2 + 2 * b * inner ℝ (O' - O) (x - y) + b ^ 2 * ‖x - y‖ ^ 2 := by
          conv_lhs => rw [← hbx]
          rw [show O' + b • (x - y) - O = (O' - O) + b • (x - y) by abel,
            norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hb_pos.le]
          ring
        have hexp_y : ‖y - O‖ ^ 2 =
            ‖O' - O‖ ^ 2 + 2 * (-a) * inner ℝ (O' - O) (x - y) + (-a) ^ 2 * ‖x - y‖ ^ 2 := by
          conv_lhs => rw [← hay]
          rw [show O' + (-a) • (x - y) - O = (O' - O) + (-a) • (x - y) by abel,
            norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_pos ha_pos]
          ring
        have h1 : 2 * inner ℝ (O' - O) (x - y) + b * ‖x - y‖ ^ 2 ≤ 0 := by
          have h1' : b * (2 * inner ℝ (O' - O) (x - y) + b * ‖x - y‖ ^ 2) ≤ 0 := by linarith
          exact nonpos_of_mul_nonpos_right h1' hb_pos
        have h2 : -2 * inner ℝ (O' - O) (x - y) + a * ‖x - y‖ ^ 2 ≤ 0 := by
          have h2' : a * (-2 * inner ℝ (O' - O) (x - y) + a * ‖x - y‖ ^ 2) ≤ 0 := by linarith
          exact nonpos_of_mul_nonpos_right h2' ha_pos
        have hsum : (a + b) * ‖x - y‖ ^ 2 ≤ 0 := by linarith
        rw [hab, one_mul] at hsum
        nlinarith

/-- **Proposition 7 (first assertion)**: at a boundary point $O \in \partial K$ of a convex body
$K$ with nonempty interior, $e_K$ is continuous at $O$ if and only if there exists
$O' \in \partial K$ such that $e_K(O) = \|O - O'\|$. -/
theorem continuousAt_frontier_poleDiam_iff {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {O : E} (hO : O ∈ frontier (K : Set E)) :
    ContinuousAt (poleDiam K) O ↔
      ∃ O' ∈ frontier (K : Set E), poleDiam K O = ‖O - O'‖ := by
  have hO_mem : O ∈ (K : Set E) := K.isClosed.closure_eq ▸ hO.1
  constructor
  · intro hcont
    obtain ⟨x, hx, y, hy, ⟨t, ht⟩, hlen⟩ := exists_chord_eq_poleDiam hK O
    rcases eq_or_ne x y with rfl | hxy
    · rw [sub_self, norm_zero] at hlen
      exact ⟨O, hO, by rw [← hlen, sub_self, norm_zero]⟩
    · have hpos : 0 < poleDiam K O := hlen ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      obtain ⟨hx_fr, hy_fr⟩ := endpoints_mem_frontier_of_chord_eq_poleDiam hx hy ht hlen hpos
      by_cases hOx : O = x
      · refine ⟨y, hy_fr, ?_⟩
        rw [hOx] at hlen ⊢
        exact hlen.symm
      · by_cases hOy : O = y
        · refine ⟨x, hx_fr, ?_⟩
          rw [hOy] at hlen ⊢
          rw [norm_sub_rev]
          exact hlen.symm
        · by_contra hno_end
          have hno_end' : ∀ O' ∈ frontier (K : Set E), poleDiam K O ≠ ‖O - O'‖ := by
            intro O' hO' heq
            exact hno_end ⟨O', hO', heq⟩
          let Qset : Set (ℝ × (E × E)) :=
            (Set.Icc (0 : ℝ) 1 ×ˢ ((K : Set E) ×ˢ (K : Set E))) ∩
              {q : ℝ × (E × E) | O = (1 - q.1) • q.2.1 + q.1 • q.2.2}
          have hQ_comp : IsCompact Qset := by
            refine (isCompact_Icc.prod (K.isCompact.prod K.isCompact)).inter_right ?_
            refine isClosed_eq continuous_const ?_
            exact ((continuous_const.sub continuous_fst).smul
              (continuous_fst.comp continuous_snd)).add
              (continuous_fst.smul (continuous_snd.comp continuous_snd))
          let M : Set (E × E) :=
            (Prod.snd '' Qset) ∩ {p : E × E | ‖p.1 - p.2‖ = poleDiam K O}
          have hM_ne : M.Nonempty := by
            have ht_icc := mem_segment_of_chord_through_mem hO_mem hx hy hxy ht hlen
            exact ⟨(x, y), ⟨⟨t, (x, y)⟩, ⟨⟨ht_icc, hx, hy⟩, ht⟩, rfl⟩, hlen⟩
          have hM_closed : IsClosed M :=
            (hQ_comp.image continuous_snd).isClosed.inter
              (isClosed_eq (continuous_fst.sub continuous_snd).norm continuous_const)
          have hM_sub : M ⊆ (K : Set E) ×ˢ (K : Set E) := by
            rintro p ⟨⟨q, ⟨⟨_, hqK⟩, _⟩, rfl⟩, _⟩
            exact hqK
          have hM_comp : IsCompact M :=
            (K.isCompact.prod K.isCompact).of_isClosed_subset hM_closed hM_sub
          let g : E × E → ℝ := fun p ↦ min ‖O - p.1‖ ‖O - p.2‖
          have hg_cont : Continuous g :=
            (continuous_const.sub continuous_fst).norm.min
              (continuous_const.sub continuous_snd).norm
          obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hM_comp.exists_isMinOn hM_ne hg_cont.continuousOn
          rcases hp₀_mem with ⟨⟨q₀, ⟨⟨hq₀_icc, hp₀1, hp₀2⟩, hq₀_eq⟩, rfl⟩, hp₀_len⟩
          obtain ⟨hp₀1_fr, hp₀2_fr⟩ :=
            endpoints_mem_frontier_of_chord_eq_poleDiam hp₀1 hp₀2 hq₀_eq hp₀_len hpos
          have hp₀_ne1 : O ≠ q₀.2.1 := fun h0 ↦
            hno_end' q₀.2.2 hp₀2_fr (by rw [h0] at hp₀_len ⊢; exact hp₀_len.symm)
          have hp₀_ne2 : O ≠ q₀.2.2 := fun h0 ↦
            hno_end' q₀.2.1 hp₀1_fr
              (by rw [h0] at hp₀_len ⊢; rw [norm_sub_rev]; exact hp₀_len.symm)
          have hg_pos : 0 < g q₀.2 :=
            lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hp₀_ne1))
              (norm_pos_iff.mpr (sub_ne_zero.mpr hp₀_ne2))
          let r : ℝ := g q₀.2 / 2
          have hr_pos : 0 < r := half_pos hg_pos
          have hr_bound : ∀ p ∈ M, 2 * r ≤ ‖O - p.1‖ ∧ 2 * r ≤ ‖O - p.2‖ := by
            intro p hp
            have hmin_le : g q₀.2 ≤ g p := hp₀_min hp
            have hle : 2 * r ≤ g p := by dsimp only [r]; linarith
            exact ⟨hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩
          let Kfar : Set E :=
            {A ∈ (K : Set E) | ∀ p ∈ M, r ≤ ‖A - p.1‖ ∧ r ≤ ‖A - p.2‖}
          have hKfar_eq : Kfar =
              (K : Set E) ∩ ⋂ p ∈ M, {A : E | r ≤ ‖A - p.1‖ ∧ r ≤ ‖A - p.2‖} := by
            ext A
            simp [Kfar]
          have hKfar_closed : IsClosed Kfar := by
            rw [hKfar_eq]
            refine K.isClosed.inter (isClosed_biInter fun p _ ↦ ?_)
            exact (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
              (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
          have hKfar_comp : IsCompact Kfar :=
            K.isCompact.of_isClosed_subset hKfar_closed fun _ h ↦ h.1
          have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ A ∈ Kfar, ‖O - A‖ ≤ poleDiam K O - δ := by
            by_cases hne : Kfar.Nonempty
            · obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := hKfar_comp.exists_isMaxOn hne
                (continuous_const.sub continuous_id).norm.continuousOn
              have hlt : ‖O - A₀‖ < poleDiam K O := by
                have hle : ‖O - A₀‖ ≤ poleDiam K O :=
                  le_poleDiam_of_mem K hO_mem hA₀_mem.1 (t := (0 : ℝ)) (by simp)
                refine lt_of_le_of_ne hle fun heq ↦ ?_
                have hOA₀_mem : (O, A₀) ∈ M :=
                  ⟨⟨⟨0, (O, A₀)⟩, ⟨⟨⟨le_rfl, zero_le_one⟩, hO_mem, hA₀_mem.1⟩, by simp⟩, rfl⟩, heq⟩
                have hr_le := (hA₀_mem.2 (O, A₀) hOA₀_mem).2
                simp at hr_le
                linarith
              refine ⟨(poleDiam K O - ‖O - A₀‖) / 2, half_pos (sub_pos.mpr hlt), fun A hA ↦ ?_⟩
              have hmax : ‖O - A‖ ≤ ‖O - A₀‖ := hA₀_max hA
              linarith
            · rw [not_nonempty_iff_eq_empty] at hne
              exact ⟨r, hr_pos, fun A hA ↦ by simp [hne] at hA⟩
          obtain ⟨δ, hδ_pos, hδ_far⟩ := hex_δ
          let η : ℝ := min (δ / 2) (r / 2)
          have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos hr_pos)
          have hball_not : ∀ ρ : ℝ, 0 < ρ → ∃ P ∈ Metric.ball O ρ, P ∉ (K : Set E) := by
            intro ρ hρ
            by_contra hall
            push Not at hall
            exact hO.2 (interior_maximal hall Metric.isOpen_ball (Metric.mem_ball_self hρ))
          have hnear_bound : ∀ ρ : ℝ, 0 < ρ → ρ ≤ η →
              ∃ P ∈ Metric.ball O ρ, poleDiam K P ≤ poleDiam K O - η := by
            intro ρ hρ hρη
            obtain ⟨P, hP_ball, hP_not⟩ := hball_not ρ hρ
            have hPO_lt : ‖P - O‖ < η := by
              rw [← dist_eq_norm]
              exact (Metric.mem_ball.mp hP_ball).trans_le hρη
            have hPC_le : ∀ C ∈ (K : Set E), ‖P - C‖ ≤ poleDiam K O - η := by
              intro C hC
              by_cases hC_far : C ∈ Kfar
              · have h1 := hδ_far C hC_far
                have htri : ‖P - C‖ ≤ ‖P - O‖ + ‖O - C‖ :=
                  norm_sub_le_norm_sub_add_norm_sub P O C
                have hη1 : η ≤ δ / 2 := min_le_left _ _
                linarith
              · have hnot_all : ¬ ∀ p ∈ M, r ≤ ‖C - p.1‖ ∧ r ≤ ‖C - p.2‖ :=
                  fun hall ↦ hC_far ⟨hC, hall⟩
                push Not at hnot_all
                obtain ⟨p, hp_mem, hp_lt⟩ := hnot_all
                have hpart_bound : ∀ p' ∈ M, ‖C - p'.1‖ < r → ‖P - C‖ ≤ poleDiam K O - η := by
                  intro p' hp' hCp'
                  rcases hp' with ⟨⟨q', ⟨⟨hq'_icc, hp'1, hp'2⟩, hq'_eq⟩, rfl⟩, hp'_len⟩
                  have hsum_eq : ‖O - q'.2.1‖ + ‖O - q'.2.2‖ = poleDiam K O := by
                    have h1 : O - q'.2.1 = q'.1 • (q'.2.2 - q'.2.1) := by rw [hq'_eq]; module
                    have h2 : O - q'.2.2 = (-(1 - q'.1)) • (q'.2.2 - q'.2.1) := by
                      rw [hq'_eq]; module
                    rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg hq'_icc.1,
                      Real.norm_eq_abs, abs_neg, abs_of_nonneg (sub_nonneg.mpr hq'_icc.2),
                      ← add_mul, add_sub_cancel, one_mul, norm_sub_rev, hp'_len]
                  have hr2 := (hr_bound q'.2
                    ⟨⟨q', ⟨⟨hq'_icc, hp'1, hp'2⟩, hq'_eq⟩, rfl⟩, hp'_len⟩).2
                  have hOC : ‖O - C‖ ≤ ‖O - q'.2.1‖ + ‖C - q'.2.1‖ := by
                    rw [norm_sub_rev C q'.2.1]
                    exact norm_sub_le_norm_sub_add_norm_sub O q'.2.1 C
                  have htri : ‖P - C‖ ≤ ‖P - O‖ + ‖O - C‖ :=
                    norm_sub_le_norm_sub_add_norm_sub P O C
                  have hη2 : η ≤ r / 2 := min_le_right _ _
                  linarith
                by_cases h1 : ‖C - p.1‖ < r
                · exact hpart_bound p hp_mem h1
                · have h2 : ‖C - p.2‖ < r := hp_lt (le_of_not_gt h1)
                  have hp_swap : (p.2, p.1) ∈ M := by
                    rcases hp_mem with ⟨⟨q, ⟨⟨hq_icc, hp1, hp2⟩, hq_eq⟩, rfl⟩, hp_len⟩
                    refine ⟨⟨⟨1 - q.1, (q.2.2, q.2.1)⟩,
                      ⟨⟨⟨sub_nonneg.mpr hq_icc.2, by linarith [hq_icc.1]⟩, hp2, hp1⟩, ?_⟩, rfl⟩, ?_⟩
                    · rw [hq_eq]; module
                    · change ‖q.2.2 - q.2.1‖ = poleDiam K O
                      rw [norm_sub_rev]
                      exact hp_len
                  exact hpart_bound (p.2, p.1) hp_swap h2
            refine ⟨P, hP_ball, ?_⟩
            have : Nontrivial E := ⟨⟨P, O, fun h ↦ hP_not (h ▸ hO_mem)⟩⟩
            obtain ⟨A, hA, B, hB, ⟨s, hs⟩, hlen_P⟩ := exists_chord_eq_poleDiam hK P
            rw [← hlen_P]
            exact (chord_le_max_dist_of_not_mem hP_not hA hB hs).trans
              (max_le (hPC_le A hA) (hPC_le B hB))
          have hev := (tendsto_order.mp hcont.tendsto).1 (poleDiam K O - η / 2) (by linarith)
          rw [Metric.eventually_nhds_iff] at hev
          obtain ⟨ρ, hρ_pos, hρ⟩ := hev
          obtain ⟨P, hP_ball, hP_le⟩ :=
            hnear_bound (min ρ η) (lt_min hρ_pos hη_pos) (min_le_right _ _)
          have hP_gt := hρ (Metric.mem_ball.mpr
            ((Metric.mem_ball.mp hP_ball).trans_le (min_le_left _ _)))
          linarith
  · rintro ⟨O', hO', heq⟩
    have hO'_mem : O' ∈ (K : Set E) := K.isClosed.closure_eq ▸ hO'.1
    rw [continuousAt_iff_lower_upperSemicontinuousAt]
    refine ⟨fun c hc ↦ ?_, upperSemicontinuousAt_poleDiam K O⟩
    rcases lt_or_ge c 0 with hc0 | hc0
    · exact Filter.Eventually.of_forall fun P ↦ hc0.trans_le (poleDiam_nonneg K P)
    · obtain ⟨z₀, hz₀⟩ := hK
      have hpos : 0 < poleDiam K O := hc0.trans_lt hc
      let ε : ℝ := poleDiam K O - c
      have hε : 0 < ε := sub_pos.mpr hc
      have hOO'_pos : 0 < ‖O - O'‖ := heq ▸ hpos
      let μ : ℝ := max (1 / 2 : ℝ) (1 - ε / (4 * (‖z₀ - O'‖ + 1)))
      have hμ_pos : 0 < μ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hμ_lt : μ < 1 := max_lt (by norm_num) (by
        rw [sub_lt_self_iff]; exact div_pos hε (by positivity))
      have h1mμ : 0 < 1 - μ := sub_pos.mpr hμ_lt
      let A₁ : E := (1 - μ) • z₀ + μ • O'
      have hA₁_int : A₁ ∈ interior (K : Set E) :=
        combo_mem_interior_left_pb K.convex hz₀ hO'_mem h1mμ hμ_pos.le (sub_add_cancel 1 μ)
      have hA₁_close : ‖A₁ - O'‖ < ε / 4 := by
        have hsub : A₁ - O' = (1 - μ) • (z₀ - O') := by dsimp only [A₁]; module
        have h1mμ_le : 1 - μ ≤ ε / (4 * (‖z₀ - O'‖ + 1)) :=
          sub_le_comm.mp (le_max_right _ _)
        rw [hsub, norm_smul, Real.norm_of_nonneg h1mμ.le]
        calc (1 - μ) * ‖z₀ - O'‖
            ≤ (ε / (4 * (‖z₀ - O'‖ + 1))) * ‖z₀ - O'‖ :=
              mul_le_mul_of_nonneg_right h1mμ_le (norm_nonneg _)
          _ < (ε / (4 * (‖z₀ - O'‖ + 1))) * (‖z₀ - O'‖ + 1) :=
              mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε (by positivity))
          _ = ε / 4 := by field_simp [(by positivity : ‖z₀ - O'‖ + 1 ≠ 0)]
      have hOA₁_gt : c + 3 * ε / 4 < ‖A₁ - O‖ := by
        have htri : ‖O - O'‖ ≤ ‖O - A₁‖ + ‖A₁ - O'‖ :=
          norm_sub_le_norm_sub_add_norm_sub O A₁ O'
        rw [norm_sub_rev O A₁] at htri
        linarith [show ‖O - O'‖ = c + ε by linarith]
      have hOA₁_pos : 0 < ‖A₁ - O‖ := lt_trans (by positivity) hOA₁_gt
      obtain ⟨r₁, hr₁, hball₁⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior A₁ hA₁_int
      let t : ℝ := min (1 / 2 : ℝ) (ε / (4 * ‖A₁ - O‖))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
      have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt
      let δ : ℝ := min (r₁ * t / (1 - t)) (ε / 4)
      have hδ_pos : 0 < δ := lt_min (div_pos (mul_pos hr₁ ht_pos) h1mt) (by positivity)
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ, hδ_pos, fun P hP ↦ ?_⟩
      have hPO_lt : ‖P - O‖ < δ := by rwa [← dist_eq_norm]
      let X : E := A₁ + ((1 - t) / t) • (P - O)
      have hX_mem : X ∈ (K : Set E) := interior_subset (hball₁ (by
        rw [Metric.mem_ball, dist_eq_norm, show X - A₁ = ((1 - t) / t) • (P - O) by simp [X],
          norm_smul, Real.norm_of_nonneg (div_nonneg h1mt.le ht_pos.le)]
        have h1 : ‖P - O‖ < r₁ * t / (1 - t) := lt_of_lt_of_le hPO_lt (min_le_left _ _)
        rw [lt_div_iff₀ h1mt] at h1
        rw [div_mul_eq_mul_div, div_lt_iff₀ ht_pos]
        linarith))
      let Q : E := (1 - t) • O + t • X
      have hQ_mem : Q ∈ (K : Set E) := K.convex hO_mem hX_mem h1mt.le ht_pos.le (sub_add_cancel 1 t)
      have hQ_eq : Q = (1 - t) • P + t • A₁ := by
        dsimp only [Q, X]
        have hc : t * ((1 - t) / t) = 1 - t := mul_div_cancel₀ _ ht_pos.ne'
        calc (1 - t) • O + t • (A₁ + ((1 - t) / t) • (P - O))
            = (1 - t) • O + t • A₁ + (t * ((1 - t) / t)) • (P - O) := by module
          _ = (1 - t) • O + t • A₁ + (1 - t) • (P - O) := by rw [hc]
          _ = (1 - t) • P + t • A₁ := by module
      have hP_line : P = (1 - (-t / (1 - t))) • Q + (-t / (1 - t)) • A₁ := by
        rw [hQ_eq]
        have h1 : (1 - (-t / (1 - t))) * (1 - t) = 1 := by field_simp [h1mt.ne']; ring
        have h2 : (1 - (-t / (1 - t))) * t + (-t / (1 - t)) = 0 := by field_simp [h1mt.ne']; ring
        calc P = (1 : ℝ) • P + (0 : ℝ) • A₁ := by simp
          _ = ((1 - (-t / (1 - t))) * (1 - t)) • P +
                ((1 - (-t / (1 - t))) * t + (-t / (1 - t))) • A₁ := by rw [h1, h2]
          _ = (1 - (-t / (1 - t))) • ((1 - t) • P + t • A₁) + (-t / (1 - t)) • A₁ := by module
      have hlen_gt : c < ‖Q - A₁‖ := by
        have hdiff : Q - A₁ = (1 - t) • (P - A₁) := by rw [hQ_eq]; module
        rw [hdiff, norm_smul, Real.norm_of_nonneg h1mt.le]
        have hPA₁ : ‖A₁ - O‖ - ‖P - O‖ ≤ ‖P - A₁‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub O P A₁
          rw [norm_sub_rev O A₁, norm_sub_rev O P] at this
          linarith
        have ht_bound : t * ‖A₁ - O‖ ≤ ε / 4 := by
          have := (le_div_iff₀ (by positivity)).mp (min_le_right (1 / 2 : ℝ) (ε / (4 * ‖A₁ - O‖)))
          linarith [show t * (4 * ‖A₁ - O‖) = 4 * (t * ‖A₁ - O‖) by ring]
        have hPO_quarter : ‖P - O‖ < ε / 4 := lt_of_lt_of_le hPO_lt (min_le_right _ _)
        nlinarith [show 0 < 1 - t from h1mt]
      exact hlen_gt.trans_le (le_poleDiam_of_mem K hQ_mem (interior_subset hA₁_int) hP_line)

/-- **Proposition 7 (corollary)**: $e_K$ is continuous at every extreme point of $K$. -/
theorem continuousAt_extremePoint_poleDiam {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {O : E}
    (hO : O ∈ (K : Set E).extremePoints ℝ) :
    ContinuousAt (poleDiam K) O := by
  have hO_mem : O ∈ (K : Set E) := hO.1
  by_cases hsub : Subsingleton E
  · have hconst : poleDiam K = fun _ ↦ (0 : ℝ) := by
      ext P
      have hdiam0 : maxDiam K = 0 := by
        rw [maxDiam_def]
        exact Metric.diam_subsingleton Set.subsingleton_of_subsingleton
      exact le_antisymm ((poleDiam_le_maxDiam K P).trans_eq hdiam0) (poleDiam_nonneg K P)
    rw [hconst]
    exact continuousAt_const
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hO_not_int : O ∉ interior (K : Set E) := by
      intro hO_int
      obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior O hO_int
      obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ))).mpr zero_le_one
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hx : O - (r / 2) • u ∈ (K : Set E) := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu_norm,
          mul_one, Real.norm_of_nonneg (by positivity)]
        linarith))
      have hy : O + (r / 2) • u ∈ (K : Set E) := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm,
          mul_one, Real.norm_of_nonneg (by positivity)]
        linarith))
      have hseg : O ∈ segment ℝ (O - (r / 2) • u) (O + (r / 2) • u) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
      rcases (mem_extremePoints_iff_forall_segment.mp hO).2 _ hx _ hy hseg with h1 | h2
      · have h0 : (r / 2) • u = 0 := sub_eq_self.mp h1
        have hnorm0 := congrArg norm h0
        rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by positivity), norm_zero] at hnorm0
        linarith
      · have h0 : (r / 2) • u = 0 := add_eq_left.mp h2
        have hnorm0 := congrArg norm h0
        rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by positivity), norm_zero] at hnorm0
        linarith
    have hO_fr : O ∈ frontier (K : Set E) := ⟨K.isClosed.closure_eq.symm ▸ hO_mem, hO_not_int⟩
    rw [continuousAt_frontier_poleDiam_iff hK hO_fr]
    obtain ⟨x, hx, y, hy, ⟨t, ht⟩, hlen⟩ := exists_chord_eq_poleDiam hK O
    rcases eq_or_ne x y with rfl | hxy
    · rw [sub_self, norm_zero] at hlen
      exact ⟨O, hO_fr, by rw [← hlen, sub_self, norm_zero]⟩
    · have hpos : 0 < poleDiam K O := hlen ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      obtain ⟨hx_fr, hy_fr⟩ := endpoints_mem_frontier_of_chord_eq_poleDiam hx hy ht hlen hpos
      have ht_icc := mem_segment_of_chord_through_mem hO_mem hx hy hxy ht hlen
      have hseg : O ∈ segment ℝ x y :=
        ⟨1 - t, t, sub_nonneg.mpr ht_icc.2, ht_icc.1, sub_add_cancel 1 t, ht.symm⟩
      rcases (mem_extremePoints_iff_forall_segment.mp hO).2 x hx y hy hseg with rfl | rfl
      · exact ⟨y, hy_fr, hlen.symm⟩
      · refine ⟨x, hx_fr, ?_⟩
        rw [norm_sub_rev]
        exact hlen.symm

end Proposition7

end Papers.arxiv_2406_12537
